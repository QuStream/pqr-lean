# PQR continuation-authentication reference prototype

This executable Python component authenticates continuation of an already
established relationship using a finite supply of shared secret material.
Its polynomial authentication and adaptive forgery experiments have been
checked in Lean. It is reference software for review and integration testing. It implements authentication, canonical records, key consumption,
replay handling, and explicit suspension. It does not encrypt payloads or
establish a new peer's identity.

**Operational choice:** the first applicable record with an invalid tag
consumes its slot and suspends the receiver. This keeps the one-verification
per-key model precise. An active attacker can therefore interrupt service
with one well-formed forged packet. Recovery requires a separately justified
procedure; there is no automatic reset or downgrade in this component.

## Run

Python 3.10 or later and the standard library are sufficient.

```sh
python3 demo.py
python3 -m unittest -v test_pqr_auth.py
```

The demonstration creates both endpoints in one process. It simulates a
previously established shared resource; it does not demonstrate secure delivery
of fresh secrets between separate devices. It prints no keys.

## Concrete authentication construction

The field is `F_p`, where `p = 2^127 - 1`. Each record slot receives its own fresh,
independent, uniform pair `(a,b)` in `F_p × F_p`. A pair is allocated to exactly
one canonical record. Exact retries reuse the cached complete wire record.

Let the canonical record's 73 coefficients be `c[0], ..., c[72]`. The tag is

\[
T = b + \sum_{i=0}^{72} c_i a^{73-i} \pmod p.
\]

The implementation computes Horner's rule and then **multiplies by `a` once
more** before adding `b`. This final multiplication is necessary: data occupies
only positive powers, and the fresh secret mask is the only constant term.
Without it, an attacker could modify a message's constant coefficient and
adjust the tag by the same known amount.

For distinct canonical records, the difference polynomial has a nonzero
positive-degree coefficient. After one legitimate tag is observed, a proposed
different-record/tag forgery succeeds at at most 73 multiplier values among
the `p` possible multipliers. The accompanying Lean proof establishes the one-slot bound `73/p`,
independent of the attacker's computation, including if P = NP. The probability
is over the fresh secret allocation; individual keys are not guaranteed safe.
In particular, `a=0` is included in the uniform field distribution.

The checked adaptive experiment also permits history-dependent choices of
pre-tag impersonation or post-tag substitution, with a fresh independent pair
in each slot. Its probability of any successful forgery in N slots is at most
`min(1, 73*N/p)`. For `N <= 2^20`, this is below `2^-100`. These are the ideal
secret-resource bounds; deployment source and implementation premises remain
explicit.

The supplied tests include an exhaustive small-field analogue and independent
power-sum checks. They are not substitutes for the accompanying Lean proof.
The full deployment claim additionally requires the actual supplied secret
resource, active state transitions, source-to-key extraction, and any later
leakage to match the stated model.

### Resource costs

| Resource | Per newly authenticated record |
| --- | --- |
| Fresh secret allocation | Two field elements, represented in 32 bytes |
| Ideal entropy of that allocation | `2 log2(p)`, approximately 254 bits |
| Wire tag | 16-byte encoding of a 127-bit field value |
| Canonical wire header | 64 bytes |
| Payload | 0 to 1024 bytes |

The internal fixed padding is not transmitted. A full 1024-byte payload uses
a 1104-byte wire record, an 80-byte header/tag overhead (7.8125% of payload).
Fresh secret material has a separate 32-byte representation cost per record.
No secret-state transport or entropy-replenishment cost is included in those
wire figures.

This version refreshes **both** `a` and `b` for each record. It intentionally
avoids the additional reused-hash-key/verification-feedback proof required by
a more economical reusable-hash construction. A small deterministic seed
does not establish the fresh uniform resource assumed here.

## Exact wire and authenticated encoding

All integer fields use unsigned big-endian representation.

| Offset | Bytes | Field |
| --- | ---: | --- |
| 0 | 4 | Magic `PQR1` |
| 4 | 1 | Version `1` |
| 5 | 1 | Profile `1` |
| 6 | 1 | Direction `0` or `1` |
| 7 | 1 | Record type: data `1`, control `2` |
| 8 | 16 | Session identifier |
| 24 | 8 | Epoch |
| 32 | 8 | Sequence |
| 40 | 2 | Payload byte length |
| 42 | 22 | Reserved bytes, all zero |
| 64 | variable | Payload, at most 1024 bytes |
| 64 + payload length | 16 | Canonical field tag, strictly below `p` |

The parser rejects unknown versions/profiles/types, nonzero reserved bytes,
noncanonical tags, inconsistent lengths, trailing bytes, and oversized records.

For authentication only, the header and actual payload are padded with zeros
to 1088 bytes. Seven additional fixed zero bytes give 1095 bytes, split into
73 consecutive 15-byte big-endian coefficients. Every coefficient is below
`2^120 < p`. Including the original payload length in the header prevents
confusion between payload zero bytes and padding. Consequently different
canonical records have different coefficient vectors.

## State-machine behaviour

`Sender.prepare(payload)` consumes one key pair and caches the complete wire
record. A second preparation while that record is pending is rejected.
`Sender.retry()` returns the identical cached bytes without allocating secrets.

`Sender.confirm_delivery_trusted(sequence)` is a **trusted local harness or
application operation**. It is not an unauthenticated wire-ACK handler. A full
PQR transport must separately authenticate its delivery and rekey controls.
Calling this method in response to an unchecked network message would violate
the intended integration boundary.

`Receiver.receive(wire)` applies these rules:

1. A suspended receiver rejects all later input.
2. Public canonical-format and context checks reject irrelevant input without
   accessing a key or consuming a cryptographic verification attempt.
3. A byte-identical retry of the last accepted record is idempotent and does
   not redeliver its payload. A conflicting record at that accepted sequence
   is rejected without another key query. Older records are rejected as stale.
4. Future sequence numbers are rejected and never advance confirmed state.
5. A current eligible record consumes one fresh key and one verification from
   the enforced budget. A valid tag advances the sequence and releases the
   payload once. An invalid tag preserves the confirmed sequence and latches
   suspension.
6. Exhausted verification or secret budgets require suspension. Counters never
   wrap. There is no automatic session replacement, key extension, or resume.

The verification budget counts every admitted secret verification, including
legitimate records and failures. It bounds adversarial attempts without trying
to identify which inputs came from an attacker. Malformed/context rejection
does not bound denial-of-service traffic or its CPU cost.

The standalone sender and receiver constructors accept a supplied allocation.
The caller must allocate distinct resource slots across all other sessions,
directions and epochs; matching sender/receiver copies are the only intended
sharing. Checking that sample values differ is not an entropy or independence
test, and genuine independent samples can occasionally coincide.

## Restart boundary

`snapshot()` exports a **secret-bearing plaintext Python object**. This module
does not write it to disk. `restore(...)` requires an expected context and an
expected generation from independent trusted monotonic state. The generation
must not be read from the same rollbackable snapshot.

The restoration code checks internal consumption, pending-record, sequence,
replay-cache, and suspension consistency. A secure deployment still needs
authenticated confidential storage and crash-atomic updates tied to a trusted
rollback guard. The tests demonstrate rejection when the external guard is
ahead of a restored snapshot; they do not implement hardware anti-rollback.

## Security and implementation scope

- The mathematical guarantee assumes the supplied field pairs have the stated
  joint secrecy and independence. Existing local state is useful, but does not
  automatically establish that supply under the attacker's complete view.
- The reference API demonstrates allocation and verification. Actual shared
  entropy establishment, extraction and replenishment remain external.
- Confirmation, rekeying, transport concurrency and recovery are integration
  obligations. A peer cannot be silently replaced through this component.
- A full copy of current secret state enables impersonation. No claim of
  clone detection or automatic recovery from complete state compromise is made.
- Python big-integer operations, garbage collection and snapshots are not
  constant-time arithmetic, secure erasure, or hardened key storage.
- Authentication preserves the specified record's integrity and continuity;
  it does not itself provide payload confidentiality.

`test_vectors.json` contains public deterministic fixtures, including the full
coefficient vectors, expected tags and wire bytes. They are never operational
secrets. Tests cover altered tags, idempotent replay, context separation,
counter limits, budget exhaustion, trusted restoration and the nonconstant
polynomial embedding.

## Background

- C. Portmann, *Key recycling in authentication* (2014):
  <https://arxiv.org/abs/1202.1229>.
- K. Bibak, B. M. Kapron and V. Srinivasan, *Authentication of variable length
  messages in quantum key distribution* (2022):
  <https://doi.org/10.1140/epjqt/s40507-022-00127-0>.

These references motivate universal-hash authentication and its resource
accounting. The exact fresh-pair profile above and its accompanying Lean
experiment must be assessed on their own definitions and proof scope.
