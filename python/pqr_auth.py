"""PQR bounded continuation-authentication reference component.

This is executable research code, not a hardened transport implementation.
Its security premise is independently uniform, previously unexposed field-key
pairs supplied to matching sender and receiver slots.  It does not establish
that resource, perform encryption, authenticate a fresh peer, or persist keys
securely.  Python integer arithmetic and memory handling are not side-channel
or secure-erasure implementations.
"""

from __future__ import annotations

from dataclasses import dataclass
from enum import Enum
import hmac
import secrets
import struct
from typing import Any, Callable, Iterable, Mapping


PRIME = (1 << 127) - 1
FIELD_BYTES = 16
MAX_PAYLOAD = 1024
HEADER_BYTES = 64
ENCODED_BYTES = HEADER_BYTES + MAX_PAYLOAD
COEFFICIENT_BYTES = 15
COEFFICIENT_COUNT = (ENCODED_BYTES + COEFFICIENT_BYTES - 1) // COEFFICIENT_BYTES
MAX_SEQUENCE = (1 << 64) - 1
MAGIC = b"PQR1"
VERSION = 1
PROFILE = 1
DATA = 1
CONTROL = 2
_HEADER = struct.Struct(">4sBBBB16sQQH22s")
assert _HEADER.size == HEADER_BYTES
assert COEFFICIENT_COUNT == 73


class ProfileError(ValueError):
    """Input is outside the fixed continuation profile."""


class StateError(RuntimeError):
    """The requested action is unavailable in this protocol state."""


class RollbackError(StateError):
    """A snapshot does not match the external trusted generation."""


def _uint(value: int, upper: int, name: str) -> None:
    if type(value) is not int or not 0 <= value <= upper:
        raise ProfileError(f"{name} is outside its unsigned range")


@dataclass(frozen=True)
class Context:
    session: bytes
    direction: int
    epoch: int

    def __post_init__(self) -> None:
        if type(self.session) is not bytes or len(self.session) != 16:
            raise ProfileError("session must contain exactly 16 bytes")
        _uint(self.direction, 1, "direction")
        _uint(self.epoch, MAX_SEQUENCE, "epoch")

    def as_dict(self) -> dict[str, Any]:
        return {"session": self.session.hex(), "direction": self.direction, "epoch": self.epoch}

    @classmethod
    def from_dict(cls, value: Mapping[str, Any]) -> Context:
        try:
            return cls(bytes.fromhex(value["session"]), value["direction"], value["epoch"])
        except (KeyError, TypeError, ValueError) as error:
            raise ProfileError("invalid serialized context") from error


@dataclass(frozen=True)
class SlotSecret:
    a: int
    b: int

    def __post_init__(self) -> None:
        _uint(self.a, PRIME - 1, "a")
        _uint(self.b, PRIME - 1, "b")

    def to_bytes(self) -> bytes:
        return self.a.to_bytes(FIELD_BYTES, "big") + self.b.to_bytes(FIELD_BYTES, "big")

    @classmethod
    def from_bytes(cls, value: bytes) -> SlotSecret:
        if type(value) is not bytes or len(value) != 2 * FIELD_BYTES:
            raise ProfileError("a slot secret is exactly 32 bytes")
        return cls(int.from_bytes(value[:FIELD_BYTES], "big"),
                   int.from_bytes(value[FIELD_BYTES:], "big"))


def sample_slot_secrets(count: int, randbelow: Callable[[int], int] = secrets.randbelow
                        ) -> tuple[SlotSecret, ...]:
    """Sample a local demonstration supply using unbiased range sampling.

    This does not deliver those secrets to a peer.  Sharing and replenishing
    them is an explicit external resource requirement.  The supplied sampler
    must provide independent uniform values for the information-theoretic model.
    """
    _uint(count, MAX_SEQUENCE, "count")
    return tuple(SlotSecret(randbelow(PRIME), randbelow(PRIME)) for _ in range(count))


@dataclass(frozen=True)
class Record:
    context: Context
    sequence: int
    record_type: int
    payload: bytes

    def __post_init__(self) -> None:
        if not isinstance(self.context, Context):
            raise ProfileError("context must be a Context")
        _uint(self.sequence, MAX_SEQUENCE, "sequence")
        if type(self.record_type) is not int or self.record_type not in (DATA, CONTROL):
            raise ProfileError("unsupported record type")
        if type(self.payload) is not bytes or len(self.payload) > MAX_PAYLOAD:
            raise ProfileError("payload must be bytes of length at most 1024")

    def header(self) -> bytes:
        return _HEADER.pack(MAGIC, VERSION, PROFILE, self.context.direction,
                            self.record_type, self.context.session, self.context.epoch,
                            self.sequence, len(self.payload), bytes(22))

    def encoded(self) -> bytes:
        """Injective fixed-size authenticated encoding (1088 bytes)."""
        return self.header() + self.payload + bytes(MAX_PAYLOAD - len(self.payload))

    def coefficients(self) -> tuple[int, ...]:
        """73 field coefficients, in descending-power order.

        Seven fixed zero bytes complete the last 15-byte chunk.  Every chunk
        is below 2^120 and therefore below PRIME.  The payload-length header
        disambiguates payload suffix zeroes from fixed padding.
        """
        padded = self.encoded().ljust(COEFFICIENT_COUNT * COEFFICIENT_BYTES, b"\0")
        return tuple(int.from_bytes(padded[i:i + COEFFICIENT_BYTES], "big")
                     for i in range(0, len(padded), COEFFICIENT_BYTES))


def authenticate(record: Record, key: SlotSecret) -> bytes:
    """Return the canonical 16-byte tag a*Horner(record,a)+b modulo PRIME.

    The final multiplication is essential: record data occupies powers 73..1;
    b is the only constant coefficient.  This function is a primitive, not a
    safe key-allocation API.  A key pair must be allocated to one record only.
    """
    value = 0
    for coefficient in record.coefficients():
        value = (value * key.a + coefficient) % PRIME
    value = (value * key.a + key.b) % PRIME
    return value.to_bytes(FIELD_BYTES, "big")


def serialize(record: Record, tag: bytes) -> bytes:
    if type(tag) is not bytes or len(tag) != FIELD_BYTES or int.from_bytes(tag, "big") >= PRIME:
        raise ProfileError("noncanonical authentication tag")
    return record.header() + record.payload + tag


def parse_wire(wire: bytes) -> tuple[Record, bytes]:
    """Parse only public canonical conditions, without touching secret state."""
    if type(wire) is not bytes or not HEADER_BYTES + FIELD_BYTES <= len(wire) <= HEADER_BYTES + MAX_PAYLOAD + FIELD_BYTES:
        raise ProfileError("invalid wire length")
    magic, version, profile, direction, record_type, session, epoch, sequence, size, reserved = _HEADER.unpack(wire[:HEADER_BYTES])
    if magic != MAGIC or version != VERSION or profile != PROFILE or reserved != bytes(22):
        raise ProfileError("unsupported or noncanonical header")
    if size > MAX_PAYLOAD or len(wire) != HEADER_BYTES + size + FIELD_BYTES:
        raise ProfileError("payload length does not match the wire record")
    record = Record(Context(session, direction, epoch), sequence, record_type,
                    wire[HEADER_BYTES:HEADER_BYTES + size])
    tag = wire[-FIELD_BYTES:]
    if int.from_bytes(tag, "big") >= PRIME:
        raise ProfileError("noncanonical authentication tag")
    return record, tag


class Status(str, Enum):
    ACCEPTED = "accepted"
    DUPLICATE = "duplicate"
    MALFORMED = "malformed"
    WRONG_CONTEXT = "wrong_context"
    STALE = "stale"
    CONFLICT = "conflicting_replay"
    FUTURE = "future_sequence"
    AUTHENTICATION_FAILED = "authentication_failed"
    SUSPENDED = "suspended"
    SECRET_EXHAUSTED = "secret_exhausted"
    ATTEMPT_EXHAUSTED = "attempt_exhausted"


@dataclass(frozen=True)
class ReceiveResult:
    status: Status
    sequence: int | None = None
    payload: bytes | None = None
    record_type: int | None = None

    @property
    def delivered(self) -> bool:
        return self.status == Status.ACCEPTED


class _Ledger:
    def __init__(self, keys: Iterable[SlotSecret]):
        values = list(keys)
        if any(not isinstance(key, SlotSecret) for key in values):
            raise ProfileError("every allocation must be a SlotSecret")
        self.slots: list[SlotSecret | None] = values
        self.used = 0

    @property
    def remaining(self) -> int:
        return len(self.slots) - self.used

    def take(self) -> SlotSecret:
        if not self.remaining:
            raise StateError("secret allocation exhausted")
        key = self.slots[self.used]
        assert key is not None
        self.slots[self.used] = None
        self.used += 1
        # Dropping this reference is not a claim of secure erasure in Python.
        return key

    def export(self) -> dict[str, Any]:
        return {"used": self.used,
                "slots": [None if key is None else key.to_bytes().hex() for key in self.slots]}

    @classmethod
    def restore(cls, value: Mapping[str, Any]) -> _Ledger:
        try:
            slots = value["slots"]
            used = value["used"]
            if type(slots) is not list:
                raise ProfileError("invalid slot list")
            _uint(used, len(slots), "used")
            if any(item is not None for item in slots[:used]) or any(item is None for item in slots[used:]):
                raise ProfileError("invalid consumed-slot ledger")
            pending = [SlotSecret.from_bytes(bytes.fromhex(item)) for item in slots[used:]]
            obj = cls(pending)
            obj.slots = [None] * used + pending
            obj.used = used
            return obj
        except (KeyError, TypeError, ValueError) as error:
            raise ProfileError("invalid secret ledger") from error


class _State:
    def _initialise(self, context: Context, keys: Iterable[SlotSecret], start_sequence: int) -> None:
        if not isinstance(context, Context):
            raise ProfileError("invalid context")
        _uint(start_sequence, MAX_SEQUENCE, "start_sequence")
        self.context = context
        self._ledger = _Ledger(keys)
        if start_sequence + len(self._ledger.slots) > MAX_SEQUENCE + 1:
            raise ProfileError("allocation would wrap the sequence counter")
        self.start_sequence = start_sequence
        self.next_sequence = start_sequence
        self.generation = 0

    @property
    def remaining_secrets(self) -> int:
        return self._ledger.remaining

    def _snapshot(self, role: str) -> dict[str, Any]:
        return {"format": "PQR-REFERENCE-SNAPSHOT-1", "role": role,
                "context": self.context.as_dict(), "start_sequence": self.start_sequence,
                "next_sequence": self.next_sequence, "generation": self.generation,
                "ledger": self._ledger.export()}

    @staticmethod
    def _check_restore(value: Mapping[str, Any], role: str, expected_context: Context,
                       expected_generation: int) -> tuple[Context, _Ledger, int, int, int]:
        """Validate structure after the caller has authenticated its storage.

        expected_generation must come from independent trusted monotonic state.
        Reading it out of the same rollbackable snapshot provides no protection.
        """
        if value.get("format") != "PQR-REFERENCE-SNAPSHOT-1" or value.get("role") != role:
            raise ProfileError("unsupported snapshot")
        context = Context.from_dict(value["context"])
        if context != expected_context:
            raise ProfileError("snapshot belongs to a different context")
        generation = value["generation"]
        if type(generation) is not int or generation < 0 or generation != expected_generation:
            raise RollbackError("snapshot generation does not match the trusted guard")
        start, next_sequence = value["start_sequence"], value["next_sequence"]
        _uint(start, MAX_SEQUENCE, "start_sequence")
        _uint(next_sequence, MAX_SEQUENCE + 1, "next_sequence")
        ledger = _Ledger.restore(value["ledger"])
        if not start <= next_sequence <= start + len(ledger.slots) <= MAX_SEQUENCE + 1:
            raise ProfileError("inconsistent snapshot sequence range")
        return context, ledger, start, next_sequence, generation


class Sender(_State):
    """Stop-and-wait directional sender using one fresh key pair per record.

    `confirm_delivery_trusted` is a trusted harness/application operation.  It is
    deliberately not an unauthenticated network-ACK handler.  A complete PQR
    integration must provide authenticated delivery/transition confirmation.
    """
    def __init__(self, context: Context, keys: Iterable[SlotSecret], start_sequence: int = 0):
        self._initialise(context, keys, start_sequence)
        self._pending: bytes | None = None

    @property
    def pending(self) -> bool:
        return self._pending is not None

    def prepare(self, payload: bytes, record_type: int = DATA) -> bytes:
        if self._pending is not None:
            raise StateError("a record is already pending; retry its identical bytes")
        if not self.remaining_secrets:
            raise StateError("secret allocation exhausted")
        record = Record(self.context, self.next_sequence, record_type, payload)
        key = self._ledger.take()
        self._pending = serialize(record, authenticate(record, key))
        self.generation += 1
        return self._pending

    def retry(self) -> bytes:
        if self._pending is None:
            raise StateError("no record is pending")
        return self._pending

    def confirm_delivery_trusted(self, sequence: int) -> None:
        """Trusted local confirmation only; never call from an unchecked ACK."""
        if self._pending is None or sequence != self.next_sequence:
            raise StateError("confirmation does not match the pending record")
        self._pending = None
        self.next_sequence += 1
        self.generation += 1

    def snapshot(self) -> dict[str, Any]:
        """Export plaintext research state to an already trusted storage layer.

        The returned object contains secrets.  This module never writes it to
        disk, encrypts/authenticates it, or supplies its external rollback guard.
        """
        state = self._snapshot("sender")
        state["pending"] = None if self._pending is None else self._pending.hex()
        return state

    @classmethod
    def restore(cls, snapshot: Mapping[str, Any], *, expected_context: Context,
                expected_generation: int) -> Sender:
        context, ledger, start, next_sequence, generation = cls._check_restore(
            snapshot, "sender", expected_context, expected_generation)
        pending = None if snapshot["pending"] is None else bytes.fromhex(snapshot["pending"])
        if ledger.used != next_sequence - start + (pending is not None):
            raise ProfileError("sender allocation count disagrees with pending state")
        if pending is not None:
            record, _ = parse_wire(pending)
            if record.context != context or record.sequence != next_sequence:
                raise ProfileError("pending record does not match sender state")
        obj = cls.__new__(cls)
        obj.context, obj._ledger, obj.start_sequence = context, ledger, start
        obj.next_sequence, obj.generation, obj._pending = next_sequence, generation, pending
        return obj


class Receiver(_State):
    """One fresh verification per slot; a relevant bad tag suspends the session.

    Public format/context/order rejection uses no secret verification.  An
    eligible record consumes its key before tag verification.  A bad tag leaves
    the confirmed sequence unchanged and latches suspension.  Therefore a
    subsequent altered guess cannot probe the same key.  This intentionally
    allows denial of service and does not claim secure crash persistence.
    """
    def __init__(self, context: Context, keys: Iterable[SlotSecret], start_sequence: int = 0,
                 verification_limit: int | None = None):
        self._initialise(context, keys, start_sequence)
        self.verification_limit = len(self._ledger.slots) if verification_limit is None else verification_limit
        _uint(self.verification_limit, MAX_SEQUENCE + 1, "verification_limit")
        self.verifications_used = 0
        self.suspended = False
        self.suspension_reason: str | None = None
        self._last_accepted: bytes | None = None

    def _suspend(self, reason: Status, sequence: int) -> ReceiveResult:
        self.suspended = True
        self.suspension_reason = reason.value
        self.generation += 1
        return ReceiveResult(reason, sequence)

    def receive(self, wire: bytes) -> ReceiveResult:
        if self.suspended:
            return ReceiveResult(Status.SUSPENDED)
        try:
            record, supplied_tag = parse_wire(wire)
        except ProfileError:
            return ReceiveResult(Status.MALFORMED)
        if record.context != self.context:
            return ReceiveResult(Status.WRONG_CONTEXT, record.sequence)
        if record.sequence < self.next_sequence:
            if self._last_accepted is not None:
                last, _ = parse_wire(self._last_accepted)
                if record.sequence == last.sequence:
                    if hmac.compare_digest(wire, self._last_accepted):
                        return ReceiveResult(Status.DUPLICATE, record.sequence)
                    return ReceiveResult(Status.CONFLICT, record.sequence)
            return ReceiveResult(Status.STALE, record.sequence)
        if record.sequence > self.next_sequence:
            return ReceiveResult(Status.FUTURE, record.sequence)
        if self.verifications_used >= self.verification_limit:
            return self._suspend(Status.ATTEMPT_EXHAUSTED, record.sequence)
        if not self.remaining_secrets:
            return self._suspend(Status.SECRET_EXHAUSTED, record.sequence)

        key = self._ledger.take()
        self.verifications_used += 1
        expected_tag = authenticate(record, key)
        if not hmac.compare_digest(supplied_tag, expected_tag):
            return self._suspend(Status.AUTHENTICATION_FAILED, record.sequence)
        self._last_accepted = wire
        self.next_sequence += 1
        self.generation += 1
        return ReceiveResult(Status.ACCEPTED, record.sequence, record.payload, record.record_type)

    def snapshot(self) -> dict[str, Any]:
        """Export secret-bearing state; authenticated durable storage is external."""
        state = self._snapshot("receiver")
        state.update({"verification_limit": self.verification_limit,
                      "verifications_used": self.verifications_used,
                      "suspended": self.suspended,
                      "suspension_reason": self.suspension_reason,
                      "last_accepted": None if self._last_accepted is None else self._last_accepted.hex()})
        return state

    @classmethod
    def restore(cls, snapshot: Mapping[str, Any], *, expected_context: Context,
                expected_generation: int) -> Receiver:
        context, ledger, start, next_sequence, generation = cls._check_restore(
            snapshot, "receiver", expected_context, expected_generation)
        limit, used = snapshot["verification_limit"], snapshot["verifications_used"]
        _uint(limit, MAX_SEQUENCE + 1, "verification_limit")
        _uint(used, limit, "verifications_used")
        suspended, reason = snapshot["suspended"], snapshot["suspension_reason"]
        if type(suspended) is not bool or (suspended != (reason is not None)):
            raise ProfileError("invalid suspension state")
        if reason not in (None, Status.AUTHENTICATION_FAILED.value,
                          Status.ATTEMPT_EXHAUSTED.value, Status.SECRET_EXHAUSTED.value):
            raise ProfileError("unsupported suspension reason")
        burned_failure = reason == Status.AUTHENTICATION_FAILED.value
        if ledger.used != used or used != next_sequence - start + burned_failure:
            raise ProfileError("receiver verification ledger disagrees with confirmed sequence")
        if reason == Status.ATTEMPT_EXHAUSTED.value and used != limit:
            raise ProfileError("attempt suspension without an exhausted budget")
        if reason == Status.SECRET_EXHAUSTED.value and ledger.remaining:
            raise ProfileError("secret suspension with unconsumed allocations")
        last = None if snapshot["last_accepted"] is None else bytes.fromhex(snapshot["last_accepted"])
        if next_sequence == start:
            if last is not None:
                raise ProfileError("unadvanced receiver has a replay cache")
        else:
            if last is None:
                raise ProfileError("advanced receiver lacks its replay cache")
            record, _ = parse_wire(last)
            if record.context != context or record.sequence != next_sequence - 1:
                raise ProfileError("replay cache does not match receiver state")
        obj = cls.__new__(cls)
        obj.context, obj._ledger, obj.start_sequence = context, ledger, start
        obj.next_sequence, obj.generation = next_sequence, generation
        obj.verification_limit, obj.verifications_used = limit, used
        obj.suspended, obj.suspension_reason, obj._last_accepted = suspended, reason, last
        return obj
