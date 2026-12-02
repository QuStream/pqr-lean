# PQR – Lean formalisation

[![Lean build](https://github.com/QuStream/pqr-lean/actions/workflows/build.yml/badge.svg)](https://github.com/QuStream/pqr-lean/actions/workflows/build.yml)

Machine-checked proofs accompanying the paper
**“PQR: The Post-Quantum Ratchet, and its Security in a Bounded-Capture Adversary Model”**
by Adrian Neal (Oxford Scientifica), 29 November 2026 – [`paper/PQR_Post-Quantum_Ratchet.pdf`](paper/PQR_Post-Quantum_Ratchet.pdf).

PQR is a software protocol that combines sequence-based packet-key derivation with an
accumulator of confirmed wire traffic. Keys are established with ML-KEM-1024 / ML-DSA-87;
afterwards each epoch's hardened state depends on the authenticated traffic both endpoints
actually exchanged. The research question is how much an adversary who later recovers the
establishment secret, but missed part of the traffic, can still reconstruct.

## What is in this repository

| File | Contents |
|---|---|
| [`PQR_Phase2J.lean`](PQR_Phase2J.lean) | Complete standalone Lean 4 source (Phase 2J), 276 theorem declarations and 219 `#print axioms` audits |
| [`paper/PQR_Post-Quantum_Ratchet.pdf`](paper/PQR_Post-Quantum_Ratchet.pdf) | The paper. Appendix A maps each claim to its Lean declaration or marks it open |
| [`python/`](python/) | Executable reference for the §7.5 continuation-authentication profile: `pqr_auth.py`, tests, public test vectors and a demo ([details](python/README.md)) |
| `lakefile.lean`, `lean-toolchain` | Pinned build: Lean 4.3.0, Mathlib v4.3.0 |

## What is checked

All results are finite, classical, ideal-function or information-theoretic experiments.
Main declarations (see Appendix A of the paper for the full register):

- **Ordered fold and collision alternatives** (Lemma 1) – `PQRPhase2GFold.fold_append`,
  `PQRPhase2GFold.distinct_equal_length_collision`, `PQRPhase2GFold.same_state_replay_cases`
- **Missing-final-packet reconstruction bound** (Theorem 1) – `PQRPhase2G.sequence_oracle_conditional_entropy_bound`:
  recovery probability ≤ min{1, q<sub>F</sub>·2<sup>−γ</sup> + (q<sub>I</sub>+1)·2<sup>−λ</sup>}
- **One gap followed by a known suffix** (Theorem 1a) – `PQRPhase2H.sequence_suffix_exact_concentration_bound`
- **Establishment-independent hidden-source experiment** (Theorem 2) – `PQRPhase2F.conditional_entropy_reconstruction_bound`
- **Bounded-information source recovery** (§6.3) – `PQRPhase2I.finite_leakage_q_guessing_bound`
- **Short-seed boundary** (§6.4) – `PQRPhase2I.support_distinguishing_gap`
- **Concrete continuation authentication** (§7.5, p = 2<sup>127</sup> − 1, primality proved by Lucas–Lehmer) –
  `PQRContinuation.concrete_polynomial_mac_forgery_bound`, `PQRContinuation.concrete_adaptive_forgery_bound`
- **Counterexamples and corrections** – epoch activation under asymmetric loss (`PQRPhase2HActivation.*`),
  detector conditioning, known-key tag filtering, unequal-length reconvergence (`PQRPhase2HClaims.*`)

No `sorry`, `admit`, custom `axiom` or `native_decide` is used. The axiom audits report only
Lean's standard `propext`, `Classical.choice` and `Quot.sound`, or no axioms at all. CI rebuilds
the file on every push and fails if any proof depends on `sorryAx`.

## What is *not* claimed

The paper is explicit about scope, and so is this repository:

- The deployed SHA-512 / HMAC-SHA-512 construction is **not** claimed to be information-theoretically secure.
- The ideal functions are not yet proved to correspond to concrete SHA-512 / HMAC, byte encodings or
  the full protocol state machine.
- Multi-epoch composition, active attacks, endpoint compromise horizons and quantum queries or
  quantum side information are open.
- Physical assumptions (capture exclusion, detector performance, noise, hopping) are stated
  hypotheses, not results.

Appendix A of the paper lists every claim as checked, conditional, externally cited or open.

## Building

Requires [elan](https://github.com/leanprover/elan).

```bash
git clone https://github.com/QuStream/pqr-lean.git
cd pqr-lean
lake update                 # fetch Mathlib v4.3.0
lake exe cache get          # download prebuilt Mathlib
lake build
lake env lean PQR_Phase2J.lean   # prints the axiom audits
```

### Python reference component

Python 3.10+ and the standard library only.

```bash
cd python
python3 demo.py
python3 -m unittest -v test_pqr_auth.py
```

It is reference software for review and integration testing. It authenticates records;
it does not encrypt payloads, deliver shared secrets between devices, or provide hardened
key storage. `test_vectors.json` holds public fixtures, never operational secrets.

## Authors

Adrian Neal, Oxford Scientifica – adrian.neal@oxfordscientifica.com.
Published by [QuStream](https://qustream.com).

Copyright © 2026 Adrian Neal / Oxford Scientifica. All rights reserved.
