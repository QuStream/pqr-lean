import Lake
open Lake DSL

package pqr

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.3.0"

@[default_target]
lean_lib PQR where
  roots := #[`«PQR_Phase2J»]
