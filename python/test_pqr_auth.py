"""Focused regression and adversarial checks for the reference component."""

import copy
import itertools
import json
from pathlib import Path
import unittest

from pqr_auth import (COEFFICIENT_COUNT, CONTROL, Context, DATA, FIELD_BYTES,
                      HEADER_BYTES, MAX_PAYLOAD, MAX_SEQUENCE, PRIME,
                      ProfileError, Record, Receiver, RollbackError, Sender,
                      SlotSecret, StateError, Status, authenticate, parse_wire,
                      sample_slot_secrets, serialize)


def context(direction=0, epoch=4):
    return Context(bytes(range(16)), direction, epoch)


def keys(n=4):
    # Public deterministic fixtures; never operational secrets.
    return tuple(SlotSecret(1009 + 2*i, 65537 + 3*i) for i in range(n))


class EncodingAndMacTests(unittest.TestCase):
    def test_canonical_header_layout(self):
        record = Record(context(), 0x0102030405060708, DATA, b"abc")
        header = record.header()
        self.assertEqual(len(header), 64)
        self.assertEqual(header[:8], b"PQR1\x01\x01\x00\x01")
        self.assertEqual(header[8:24], bytes(range(16)))
        self.assertEqual(header[24:32], (4).to_bytes(8, "big"))
        self.assertEqual(header[32:40], bytes(range(1, 9)))
        self.assertEqual(header[40:42], b"\0\x03")
        self.assertEqual(header[42:], bytes(22))

    def test_payload_zero_padding_is_unambiguous(self):
        records = [Record(context(), 0, DATA, payload) for payload in
                   (b"", b"\0", b"\0\0", b"abc", b"abc\0")]
        self.assertEqual(len({r.encoded() for r in records}), len(records))
        self.assertEqual(len({r.coefficients() for r in records}), len(records))
        for record in records:
            self.assertEqual(len(record.encoded()), 1088)
            self.assertEqual(len(record.coefficients()), 73)
            self.assertTrue(all(c < 2**120 < PRIME for c in record.coefficients()))

    def test_tag_matches_independent_power_sum(self):
        record = Record(context(), 19, CONTROL, bytes(range(256))*4)
        key = SlotSecret((1 << 100) + 12345, (1 << 126) + 79)
        coefficients = record.coefficients()
        expected = (sum(c * pow(key.a, 73-i, PRIME)
                        for i, c in enumerate(coefficients)) + key.b) % PRIME
        self.assertEqual(int.from_bytes(authenticate(record, key), "big"), expected)

    def test_record_data_has_no_constant_coefficient(self):
        original = Record(context(), 0, DATA, bytes(1024))
        changed = Record(context(), 0, DATA, bytes(1023) + b"\x01")
        key = SlotSecret(7, 19)
        coefficient_delta = changed.coefficients()[-1] - original.coefficients()[-1]
        self.assertNotEqual(coefficient_delta, 0)
        tag_delta = (int.from_bytes(authenticate(changed, key), "big") -
                     int.from_bytes(authenticate(original, key), "big")) % PRIME
        self.assertEqual(tag_delta, coefficient_delta * key.a % PRIME)
        self.assertNotEqual(tag_delta, coefficient_delta % PRIME)

    def test_zero_multiplier_is_in_the_uniform_key_space(self):
        # Security is probabilistic over keys.  Excluding a=0 would change the
        # specified uniform distribution and requires a different theorem.
        key = SlotSecret(0, 23)
        self.assertEqual(authenticate(Record(context(), 0, DATA, b"A"), key),
                         authenticate(Record(context(), 0, DATA, b"B"), key))

    def test_wire_round_trip_and_maximum_record(self):
        for payload in (b"", b"A", bytes(range(256))*4):
            record = Record(context(), 2, DATA, payload)
            tag = authenticate(record, keys(1)[0])
            wire = serialize(record, tag)
            self.assertEqual(parse_wire(wire), (record, tag))
            self.assertEqual(len(wire), 80 + len(payload))

    def test_rejects_noncanonical_wire(self):
        record = Record(context(), 0, DATA, b"abc")
        wire = serialize(record, authenticate(record, keys(1)[0]))
        cases = [wire + b"\0", wire[:-1], wire[:42] + b"\x01" + wire[43:],
                 wire[:4] + b"\x02" + wire[5:],
                 wire[:-16] + PRIME.to_bytes(16, "big")]
        for malformed in cases:
            with self.subTest(wire=malformed.hex()[:20]), self.assertRaises(ProfileError):
                parse_wire(malformed)

    def test_rejects_out_of_profile_inputs(self):
        for operation in [lambda: Record(context(), 0, DATA, bytes(1025)),
                          lambda: Record(context(), 2**64, DATA, b""),
                          lambda: Record(context(), 0, 99, b""),
                          lambda: Context(bytes(16), 2, 0),
                          lambda: SlotSecret(PRIME, 0),
                          lambda: SlotSecret(-1, 0),
                          lambda: SlotSecret.from_bytes(bytes(31))]:
            with self.assertRaises(ProfileError):
                operation()

    def test_sampler_uses_full_field_range_without_modulo_bias(self):
        calls = []
        def last_value(bound):
            calls.append(bound)
            return bound - 1
        self.assertEqual(sample_slot_secrets(2, last_value),
                         (SlotSecret(PRIME-1, PRIME-1),) * 2)
        self.assertEqual(calls, [PRIME] * 4)

    def test_published_deterministic_vectors(self):
        vectors = json.loads((Path(__file__).parent / "test_vectors.json").read_text())
        for vector in vectors["vectors"]:
            with self.subTest(name=vector["name"]):
                record = Record(Context(bytes.fromhex(vector["session"]),
                                        vector["direction"], vector["epoch"]),
                                vector["sequence"], vector["record_type"],
                                bytes.fromhex(vector["payload"]))
                key = SlotSecret(int(vector["a"]), int(vector["b"]))
                self.assertEqual(authenticate(record, key).hex(), vector["tag"])
                self.assertEqual(serialize(record, authenticate(record, key)).hex(), vector["wire"])
                self.assertEqual(list(record.coefficients()), [int(c) for c in vector["coefficients"]])


class ContinuationStateTests(unittest.TestCase):
    def setUp(self):
        self.sender = Sender(context(), keys())
        self.receiver = Receiver(context(), keys())

    def deliver(self, payload):
        wire = self.sender.prepare(payload)
        result = self.receiver.receive(wire)
        self.assertEqual(result.status, Status.ACCEPTED)
        self.sender.confirm_delivery_trusted(result.sequence)
        return wire, result

    def test_normal_continuation(self):
        for i in range(4):
            _, result = self.deliver(f"message {i}".encode())
            self.assertEqual(result.sequence, i)
            self.assertEqual(result.payload, f"message {i}".encode())
        self.assertEqual(self.receiver.verifications_used, 4)
        self.assertEqual(self.sender.remaining_secrets, 0)
        self.assertEqual(self.receiver.remaining_secrets, 0)

    def test_sender_retries_identical_bytes_and_never_reallocates_pending(self):
        wire = self.sender.prepare(b"payload")
        before = self.sender.snapshot()
        self.assertEqual(self.sender.retry(), wire)
        self.assertEqual(self.sender.snapshot(), before)
        with self.assertRaises(StateError):
            self.sender.prepare(b"different payload")
        self.assertEqual(self.sender.snapshot(), before)

    def test_duplicate_is_idempotent_and_does_not_redeliver(self):
        wire, _ = self.deliver(b"one delivery")
        before = self.receiver.snapshot()
        result = self.receiver.receive(wire)
        self.assertEqual(result.status, Status.DUPLICATE)
        self.assertFalse(result.delivered)
        self.assertIsNone(result.payload)
        self.assertEqual(self.receiver.snapshot(), before)

    def test_conflicting_replay_does_not_query_a_key(self):
        wire, _ = self.deliver(b"data")
        altered = wire[:HEADER_BYTES] + b"Data" + wire[-16:]
        before = self.receiver.snapshot()
        self.assertEqual(self.receiver.receive(altered).status, Status.CONFLICT)
        self.assertEqual(self.receiver.snapshot(), before)

    def test_replay_cache_is_bounded_to_last_record(self):
        first, _ = self.deliver(b"first")
        self.deliver(b"second")
        self.assertEqual(self.receiver.receive(first).status, Status.STALE)
        self.assertEqual(self.receiver.verifications_used, 2)

    def test_bad_eligible_tag_burns_one_slot_and_latches_suspension(self):
        good = self.sender.prepare(b"original")
        bad_value = (int.from_bytes(good[-16:], "big") + 1) % PRIME
        bad = good[:-16] + bad_value.to_bytes(16, "big")
        result = self.receiver.receive(bad)
        self.assertEqual(result.status, Status.AUTHENTICATION_FAILED)
        self.assertEqual(self.receiver.next_sequence, 0)
        self.assertEqual(self.receiver.verifications_used, 1)
        self.assertEqual(self.receiver.remaining_secrets, 3)
        self.assertTrue(self.receiver.suspended)
        before = self.receiver.snapshot()
        self.assertEqual(self.receiver.receive(good).status, Status.SUSPENDED)
        self.assertEqual(self.receiver.snapshot(), before)

    def test_wrong_session_direction_or_epoch_never_consumes_authentication(self):
        contexts = [
            Context(bytes(reversed(range(16))), 0, 4), context(1), context(epoch=5)]
        for ctx in contexts:
            record = Record(ctx, 0, DATA, b"data")
            wire = serialize(record, authenticate(record, keys(1)[0]))
            before = self.receiver.snapshot()
            self.assertEqual(self.receiver.receive(wire).status, Status.WRONG_CONTEXT)
            self.assertEqual(self.receiver.snapshot(), before)

    def test_public_malformed_and_future_records_do_not_advance_state(self):
        future = Record(context(), 1, DATA, b"future")
        wire = serialize(future, authenticate(future, keys(2)[1]))
        before = self.receiver.snapshot()
        self.assertEqual(self.receiver.receive(wire).status, Status.FUTURE)
        self.assertEqual(self.receiver.receive(wire + b"x").status, Status.MALFORMED)
        self.assertEqual(self.receiver.snapshot(), before)
        self.deliver(b"correct current record")

    def test_admitted_verification_limit_suspends_without_using_next_key(self):
        self.receiver = Receiver(context(), keys(), verification_limit=1)
        self.deliver(b"first")
        second = self.sender.prepare(b"second")
        self.assertEqual(self.receiver.receive(second).status, Status.ATTEMPT_EXHAUSTED)
        self.assertEqual(self.receiver.verifications_used, 1)
        self.assertEqual(self.receiver.remaining_secrets, 3)
        self.assertEqual(self.receiver.next_sequence, 1)
        self.assertTrue(self.receiver.suspended)

    def test_empty_secret_supply_suspends_without_verification(self):
        receiver = Receiver(context(), (), verification_limit=1)
        record = Record(context(), 0, DATA, b"anything")
        self.assertEqual(receiver.receive(serialize(record, bytes(16))).status, Status.SECRET_EXHAUSTED)
        self.assertEqual(receiver.verifications_used, 0)

    def test_trusted_confirmation_must_match_pending_sequence(self):
        with self.assertRaises(StateError):
            self.sender.confirm_delivery_trusted(0)
        self.sender.prepare(b"pending")
        before = self.sender.snapshot()
        with self.assertRaises(StateError):
            self.sender.confirm_delivery_trusted(1)
        self.assertEqual(self.sender.snapshot(), before)

    def test_sequence_boundary_never_wraps(self):
        sender = Sender(context(), keys(1), start_sequence=MAX_SEQUENCE)
        receiver = Receiver(context(), keys(1), start_sequence=MAX_SEQUENCE)
        result = receiver.receive(sender.prepare(b"last record"))
        self.assertEqual(result.status, Status.ACCEPTED)
        sender.confirm_delivery_trusted(MAX_SEQUENCE)
        self.assertEqual(sender.next_sequence, 2**64)
        self.assertEqual(receiver.next_sequence, 2**64)
        with self.assertRaises(StateError):
            sender.prepare(b"wrap attempt")
        with self.assertRaises(ProfileError):
            Sender(context(), keys(2), start_sequence=MAX_SEQUENCE)


class RestartTests(unittest.TestCase):
    def test_restore_pending_sender_keeps_identical_retry(self):
        sender = Sender(context(), keys())
        wire = sender.prepare(b"pending during restart")
        snapshot = json.loads(json.dumps(sender.snapshot()))
        restored = Sender.restore(snapshot, expected_context=context(), expected_generation=sender.generation)
        self.assertEqual(restored.retry(), wire)
        self.assertEqual(restored.remaining_secrets, 3)
        with self.assertRaises(StateError):
            restored.prepare(b"reused slot")

    def test_receiver_restore_preserves_replay_and_continuation(self):
        sender, receiver = Sender(context(), keys()), Receiver(context(), keys())
        first = sender.prepare(b"first")
        accepted = receiver.receive(first)
        sender.confirm_delivery_trusted(accepted.sequence)
        restored = Receiver.restore(json.loads(json.dumps(receiver.snapshot())),
                                    expected_context=context(), expected_generation=receiver.generation)
        self.assertEqual(restored.receive(first).status, Status.DUPLICATE)
        self.assertEqual(restored.receive(sender.prepare(b"second")).status, Status.ACCEPTED)

    def test_external_generation_guard_rejects_old_snapshot(self):
        sender, receiver = Sender(context(), keys()), Receiver(context(), keys())
        old = receiver.snapshot()
        receiver.receive(sender.prepare(b"advance"))
        with self.assertRaises(RollbackError):
            Receiver.restore(old, expected_context=context(), expected_generation=receiver.generation)

    def test_restore_refuses_cross_context_snapshot(self):
        receiver = Receiver(context(), keys())
        with self.assertRaises(ProfileError):
            Receiver.restore(receiver.snapshot(), expected_context=context(1), expected_generation=0)

    def test_suspension_survives_restore(self):
        sender, receiver = Sender(context(), keys()), Receiver(context(), keys())
        good = sender.prepare(b"message")
        forged_tag = ((int.from_bytes(good[-16:], "big") + 1) % PRIME).to_bytes(16, "big")
        receiver.receive(good[:-16] + forged_tag)
        restored = Receiver.restore(receiver.snapshot(), expected_context=context(),
                                    expected_generation=receiver.generation)
        self.assertEqual(restored.receive(good).status, Status.SUSPENDED)
        self.assertEqual(restored.next_sequence, 0)

    def test_inconsistent_consumption_snapshot_is_rejected(self):
        receiver = Receiver(context(), keys())
        bad = copy.deepcopy(receiver.snapshot())
        bad["ledger"]["used"] = 1
        with self.assertRaises(ProfileError):
            Receiver.restore(bad, expected_context=context(), expected_generation=0)


class FiniteExperimentTests(unittest.TestCase):
    def test_small_field_all_tag_dependent_attack_choices_obey_degree_bound(self):
        """Exhaustive finite counterpart, independent of the large-field code.

        For p=5 and degree2, inspect every legitimate two-coefficient message,
        every observed tag, and every different message/tag substitution.
        This checks the key-count inequality used by the theorem.  It is not a
        substitute for the Lean proof for arbitrary fields/adversaries.
        """
        p = 5
        messages = list(itertools.product(range(p), repeat=2))
        def polynomial(message, a):
            return (message[0]*a*a + message[1]*a) % p
        for original in messages:
            for observed_tag in range(p):
                # Each multiplier uniquely determines its compatible mask.
                compatible = [(a, (observed_tag-polynomial(original,a)) % p) for a in range(p)]
                for forged in messages:
                    if forged == original:
                        continue
                    for forged_tag in range(p):
                        successes = sum((polynomial(forged,a)+b) % p == forged_tag
                                        for a,b in compatible)
                        self.assertLessEqual(successes, 2)


if __name__ == "__main__":
    unittest.main(verbosity=2)
