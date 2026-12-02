import Mathlib.Tactic
import Mathlib.NumberTheory.LucasLehmer
import Mathlib.Data.Polynomial.RingDivision

/-
PQR Phase 2J: concrete continuation authentication and bounded-information results.
Complete standalone file. Replace the entire online editor contents; do not append.

This complete file includes the preceding Phase 2I development and the new
fresh-key polynomial authentication and adaptive forgery experiments.
Checked with Lean 4.3.0 and Mathlib v4.3.0; source is supplied separately from
the manuscript. Exact declaration/audit counts accompany the validation report.
No admitted proofs are used. The new construction makes no computational
hardness assumption; its stated finite secret-resource premises are essential.

Main result: PQRPhase2H.sequence_suffix_exact_concentration_bound.
One missing complete wire packet may occur at any fixed position, between
fixed known prefix and suffix lists. Every other packet has a sequence number
different from the target. All packet folds use the SAME ideal fold table.
Commitment and hardening have separate typed ideal domains.

The complete other-sequence table B is revealed. Source distributions and
attacker strategies may depend on B, but the remaining table slices are fresh
according to the experiment. Conditional point bounds average to 2^(-gamma).
For |A| = 2^lambda, the reconstruction probability is at most
  min 1 (qFold / 2^gamma + qInternal * E_B[mu(T_B)] + 1 / 2^lambda),
where mu(T) is the exact maximum fraction of accumulator inputs sent by T
to one output. No small-concentration assumption is hidden in that theorem.
Identity and constant suffixes, including a one-query constant-suffix attack,
are checked. The toy attack is not an attack on SHA-512.

The complete Phase 2F and Phase 2G foundations are included. Additional checks
cover no-alarm conditioning, Bernoulli error-word weights, complete-word XOR,
side-information and known-key-tag boundaries, and reconvergence examples.
The activation module checks a natural local interpretation of an unspecified
commit rule under asymmetric loss. It is not a deployed-protocol exploit or
a formalization of the general coordinated-attack impossibility theorem.

SCOPE: finite classical ideal-oracle and information-theoretic experiments.
The new PQRContinuation namespace proves a concrete polynomial authenticator,
its coefficient encoding/Horner correspondence, and an adaptive fresh-slot
forgery experiment for p = 2^127 - 1. Fresh independent field-element pairs
are supplied by the experiment; this is not a proof that a physical source
or deterministic KDF supplies them. Python byte parsing, persistent state,
transport acknowledgements, timing/erasure, concrete HMAC-SHA-512, full PQR
integration and quantum side information remain separate obligations.
The earlier ideal-fold results retain their own sampler/query hypotheses;
fixing an observed suffix does not prove generation correspondence.
Physical channel entropy and detector calibration remain explicit assumptions.

Standard mathematical dependencies (propext, Classical.choice, Quot.sound)
are compatible with completed Lean proofs. Axiom audits inspect dependencies;
they do not prove that the implemented protocol meets theorem hypotheses.
See the revised manuscript's claim register for proved, conditional, corrected,
externally cited, and still-open claims. Phase 2J adds concrete authentication.
-/

/- Complete Phase 2F and Phase 2G foundations -/

namespace PQRPhase2FProbability

structure FiniteDistribution (X : Type) [Fintype X] where
  weight : X → ℚ
  nonnegative : ∀ x, 0 ≤ weight x
  total : Finset.sum Finset.univ weight = 1

noncomputable def average {X : Type} [Fintype X]
    (D : FiniteDistribution X) (f : X → ℚ) : ℚ :=
  Finset.sum Finset.univ (fun x => D.weight x * f x)

theorem average_const {X : Type} [Fintype X]
    (D : FiniteDistribution X) (c : ℚ) :
    average D (fun _ => c) = c := by
  unfold average
  rw [← Finset.sum_mul, D.total, one_mul]

theorem average_add {X : Type} [Fintype X]
    (D : FiniteDistribution X) (f g : X → ℚ) :
    average D (fun x => f x + g x) = average D f + average D g := by
  simp only [average, mul_add, Finset.sum_add_distrib]

theorem average_mono {X : Type} [Fintype X]
    (D : FiniteDistribution X) (f g : X → ℚ)
    (h : ∀ x, f x ≤ g x) : average D f ≤ average D g := by
  apply Finset.sum_le_sum
  intro x _hx
  exact mul_le_mul_of_nonneg_left (h x) (D.nonnegative x)

noncomputable def indicator (P : Prop) : ℚ := by
  classical
  exact if P then 1 else 0

theorem indicator_nonnegative (P : Prop) : 0 ≤ indicator P := by
  classical
  by_cases h : P <;> simp [indicator, h]

theorem indicator_le_one (P : Prop) : indicator P ≤ 1 := by
  classical
  by_cases h : P <;> simp [indicator, h]

theorem indicator_mono (P Q : Prop) (h : P → Q) :
    indicator P ≤ indicator Q := by
  classical
  by_cases hp : P
  · simp [indicator, hp, h hp]
  · simpa [indicator, hp] using indicator_nonnegative Q

theorem indicator_or_le (P Q : Prop) :
    indicator (P ∨ Q) ≤ indicator P + indicator Q := by
  classical
  by_cases hp : P <;> by_cases hq : Q <;>
    norm_num [indicator, hp, hq]

theorem average_singleton {X : Type} [Fintype X]
    (D : FiniteDistribution X) (out : X) :
    average D (fun x => indicator (out = x)) = D.weight out := by
  classical
  simp [average, indicator, mul_ite]

theorem average_list_bound {X : Type} [Fintype X]
    (D : FiniteDistribution X) (pmax : ℚ)
    (hmax : ∀ x, D.weight x ≤ pmax) (xs : List X) :
    average D (fun x => indicator (x ∈ xs)) ≤ (xs.length : ℚ) * pmax := by
  classical
  induction xs with
  | nil => simp [average, indicator]
  | cons y ys ih =>
      calc
        average D (fun x => indicator (x ∈ y :: ys)) ≤
            average D (fun x => indicator (y = x) + indicator (x ∈ ys)) := by
          apply average_mono
          intro x
          simpa only [List.mem_cons, eq_comm] using
            indicator_or_le (y = x) (x ∈ ys)
        _ = D.weight y + average D (fun x => indicator (x ∈ ys)) := by
          rw [average_add, average_singleton]
        _ ≤ pmax + (ys.length : ℚ) * pmax := add_le_add (hmax y) ih
        _ = ((y :: ys).length : ℚ) * pmax := by
          simp only [List.length_cons, Nat.cast_succ]
          ring

noncomputable def uniform (X : Type) [Fintype X] [Nonempty X] :
    FiniteDistribution X where
  weight _ := 1 / (Fintype.card X : ℚ)
  nonnegative _ := div_nonneg (by norm_num) (Nat.cast_nonneg _)
  total := by
    have hn : (Fintype.card X : ℚ) ≠ 0 := by
      exact_mod_cast (Fintype.card_ne_zero (α := X))
    simp only [Finset.sum_const, nsmul_eq_mul]
    change (Fintype.card X : ℚ) * (1 / (Fintype.card X : ℚ)) = 1
    field_simp [hn]

theorem uniform_list_bound {X : Type} [Fintype X] [Nonempty X]
    (xs : List X) :
    average (uniform X) (fun x => indicator (x ∈ xs)) ≤
      (xs.length : ℚ) / (Fintype.card X : ℚ) := by
  have h := average_list_bound (uniform X) (1 / (Fintype.card X : ℚ))
    (fun _ => le_rfl) xs
  simpa only [mul_one_div] using h

theorem uniform_singleton {X : Type} [Fintype X] [Nonempty X] (out : X) :
    average (uniform X) (fun x => indicator (out = x)) =
      1 / (Fintype.card X : ℚ) := by
  exact average_singleton (uniform X) out

variable {X A S : Type} [Fintype X] [Fintype A] [Fintype S]

variable [Nonempty A] [Nonempty S]

noncomputable def productAverage (D : FiniteDistribution X)
    (f : X → A → S → ℚ) : ℚ :=
  average D (fun x => average (uniform A)
    (fun a => average (uniform S) (fun s => f x a s)))

theorem productAverage_const (D : FiniteDistribution X) (c : ℚ) :
    productAverage (A := A) (S := S) D (fun _ _ _ => c) = c := by
  simp only [productAverage, average_const]

theorem productAverage_add (D : FiniteDistribution X) (f g : X → A → S → ℚ) :
    productAverage D (fun x a s => f x a s + g x a s) =
      productAverage D f + productAverage D g := by
  simp only [productAverage, average_add]

theorem productAverage_mono (D : FiniteDistribution X) (f g : X → A → S → ℚ)
    (h : ∀ x a s, f x a s ≤ g x a s) :
    productAverage D f ≤ productAverage D g := by
  apply average_mono
  intro x
  apply average_mono
  intro a
  apply average_mono
  intro s
  exact h x a s

theorem productAverage_source (D : FiniteDistribution X) (f : X → ℚ) :
    productAverage (A := A) (S := S) D (fun x _ _ => f x) = average D f := by
  simp only [productAverage, average_const]

theorem productAverage_accumulator (D : FiniteDistribution X) (f : A → ℚ) :
    productAverage (S := S) D (fun _ a _ => f a) = average (uniform A) f := by
  simp only [productAverage, average_const]

theorem productAverage_state (D : FiniteDistribution X) (f : S → ℚ) :
    productAverage (A := A) D (fun _ _ s => f s) = average (uniform S) f := by
  simp only [productAverage, average_const]

noncomputable def eventMass (D : FiniteDistribution X)
    (E : X → A → S → Prop) : ℚ :=
  productAverage D (fun x a s => indicator (E x a s))

theorem eventMass_eq_sum (D : FiniteDistribution X) (E : X → A → S → Prop) :
    eventMass D E =
      Finset.sum Finset.univ (fun x =>
        Finset.sum Finset.univ (fun a =>
          Finset.sum Finset.univ (fun s =>
            (D.weight x * (1 / (Fintype.card A : ℚ)) *
              (1 / (Fintype.card S : ℚ))) * indicator (E x a s)))) := by
  simp only [eventMass, productAverage, average, uniform, Finset.mul_sum, mul_assoc]

theorem eventMass_true (D : FiniteDistribution X) :
    eventMass (A := A) (S := S) D (fun _ _ _ => True) = 1 := by
  simp only [eventMass, indicator, if_pos trivial]
  exact productAverage_const D 1

theorem eventMass_nonnegative (D : FiniteDistribution X) (E : X → A → S → Prop) :
    0 ≤ eventMass D E := by
  have h := productAverage_mono D (fun _ _ _ => 0)
    (fun x a s => indicator (E x a s)) (fun x a s => indicator_nonnegative (E x a s))
  simpa only [productAverage_const, eventMass] using h

theorem eventMass_le_one (D : FiniteDistribution X) (E : X → A → S → Prop) :
    eventMass D E ≤ 1 := by
  have h := productAverage_mono D (fun x a s => indicator (E x a s))
    (fun _ _ _ => 1) (fun x a s => indicator_le_one (E x a s))
  simpa only [productAverage_const, eventMass] using h

theorem covered_success_bound (D : FiniteDistribution X) (pmax : ℚ)
    (hmax : ∀ x, D.weight x ≤ pmax)
    (lx : List X) (la : List A) (out : S) (E : X → A → S → Prop)
    (hcover : ∀ x a s, E x a s → x ∈ lx ∨ a ∈ la ∨ out = s) :
    eventMass D E ≤ (lx.length : ℚ) * pmax +
      (la.length : ℚ) / (Fintype.card A : ℚ) +
      1 / (Fintype.card S : ℚ) := by
  have hpoint : ∀ x a s, indicator (E x a s) ≤
      indicator (x ∈ lx) + indicator (a ∈ la) + indicator (out = s) := by
    intro x a s
    calc
      indicator (E x a s) ≤ indicator (x ∈ lx ∨ a ∈ la ∨ out = s) :=
        indicator_mono _ _ (hcover x a s)
      _ ≤ indicator (x ∈ lx) + indicator (a ∈ la ∨ out = s) := indicator_or_le _ _
      _ ≤ indicator (x ∈ lx) + (indicator (a ∈ la) + indicator (out = s)) :=
        add_le_add_left (indicator_or_le _ _) _
      _ = indicator (x ∈ lx) + indicator (a ∈ la) + indicator (out = s) := by ring
  calc
    eventMass D E ≤ productAverage D
        (fun x a s => indicator (x ∈ lx) + indicator (a ∈ la) + indicator (out = s)) :=
      productAverage_mono D _ _ hpoint
    _ = average D (fun x => indicator (x ∈ lx)) +
        average (uniform A) (fun a => indicator (a ∈ la)) +
        average (uniform S) (fun s => indicator (out = s)) := by
      rw [productAverage_add, productAverage_add]
      rw [productAverage_source, productAverage_accumulator, productAverage_state]
    _ ≤ (lx.length : ℚ) * pmax +
        (la.length : ℚ) / (Fintype.card A : ℚ) +
        1 / (Fintype.card S : ℚ) :=
      add_le_add (add_le_add (average_list_bound D pmax hmax lx)
        (uniform_list_bound la)) (le_of_eq (uniform_singleton out))

end PQRPhase2FProbability

namespace PQRPhase2FPlanting

variable {X Y : Type} [DecidableEq X]

def overwrite (f : X → Y) (x : X) (y : Y) : X → Y :=
  fun z => if z = x then y else f z
@[simp] theorem overwrite_at (f : X → Y) (x : X) (y : Y) :
    overwrite f x y x = y := by
  simp [overwrite]

theorem overwrite_elsewhere (f : X → Y) (x z : X) (y : Y)
    (hz : z ≠ x) : overwrite f x y z = f z := by
  simp [overwrite, hz]

theorem overwrite_restore (f : X → Y) (x : X) (y : Y) :
    overwrite (overwrite f x y) x (f x) = f := by
  funext z
  by_cases hz : z = x
  · subst z
    simp [overwrite]
  · simp [overwrite, hz]

theorem planted_value_is_table_entry
    (f : X → Y) (x : X) (y : Y) :
    y = overwrite f x y x := by
  exact (overwrite_at f x y).symm

def swapCoordinate (x : X) (p : (X → Y) × Y) : (X → Y) × Y :=
  (overwrite p.1 x p.2, p.1 x)

theorem swapCoordinate_involutive (x : X) (p : (X → Y) × Y) :
    swapCoordinate x (swapCoordinate x p) = p := by
  rcases p with ⟨f, y⟩
  apply Prod.ext
  · exact overwrite_restore f x y
  · exact overwrite_at f x y

def plantingEquiv (x : X) : ((X → Y) × Y) ≃ ((X → Y) × Y) where
  toFun := swapCoordinate x
  invFun := swapCoordinate x
  left_inv := swapCoordinate_involutive x
  right_inv := swapCoordinate_involutive x

def plantedEventEquiv (x : X) (P : (X → Y) → Prop) :
    {p : (X → Y) × Y // P (overwrite p.1 x p.2)} ≃
      ({g : X → Y // P g} × Y) where
  toFun p := (⟨overwrite p.1.1 x p.1.2, p.2⟩, p.1.1 x)
  invFun q :=
    ⟨(overwrite q.1.1 x q.2, q.1.1 x), by
      rw [overwrite_restore]
      exact q.1.2⟩
  left_inv := by
    rintro ⟨⟨f, y⟩, hp⟩
    apply Subtype.ext
    apply Prod.ext
    · exact overwrite_restore f x y
    · exact overwrite_at f x y
  right_inv := by
    rintro ⟨⟨g, hg⟩, old⟩
    apply Prod.ext
    · apply Subtype.ext
      exact overwrite_restore g x old
    · exact overwrite_at g x old

theorem planted_event_count
    [Fintype X] [Fintype Y]
    (x : X) (P : (X → Y) → Prop) [DecidablePred P] :
    Fintype.card {p : (X → Y) × Y // P (overwrite p.1 x p.2)} =
      Fintype.card {g : X → Y // P g} * Fintype.card Y := by
  calc
    _ = Fintype.card ({g : X → Y // P g} × Y) :=
      Fintype.card_congr (plantedEventEquiv x P)
    _ = _ := by simp

theorem planted_event_probability
    [Fintype X] [Fintype Y] [Nonempty Y]
    (x : X) (P : (X → Y) → Prop) [DecidablePred P] :
    (Fintype.card {p : (X → Y) × Y //
      P (overwrite p.1 x p.2)} : ℚ) /
        (Fintype.card ((X → Y) × Y) : ℚ) =
    (Fintype.card {g : X → Y // P g} : ℚ) /
        (Fintype.card (X → Y) : ℚ) := by
  have hY : (Fintype.card Y : ℚ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card Y ≠ 0)
  have hF : (Fintype.card (X → Y) : ℚ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card (X → Y) ≠ 0)
  rw [planted_event_count x P, Fintype.card_prod]
  push_cast
  field_simp [hY, hF]
  ring

end PQRPhase2FPlanting

namespace PQRPhase2FGame

open PQRPhase2FPlanting PQRPhase2FProbability

inductive Query (X A : Type) where
  | fold : X → Query X A
  | commit : A → Query X A
  | harden : A → Query X A
  deriving DecidableEq

inductive Reply (A C S : Type) where
  | accumulator : A → Reply A C S
  | tag : C → Reply A C S
  | state : S → Reply A C S

inductive Program (X A C S : Type) where
  | done : S → Program X A C S
  | ask : Query X A →
      (Reply A C S → Program X A C S) → Program X A C S

variable {X A C S : Type}

def oracle (f : X → A) (g : A → C) (u : A → S) :
    Query X A → Reply A C S
  | Query.fold x => Reply.accumulator (f x)
  | Query.commit a => Reply.tag (g a)
  | Query.harden a => Reply.state (u a)

def run (o : Query X A → Reply A C S) : Program X A C S → S
  | Program.done s => s
  | Program.ask q k => run o (k (o q))

def trace (o : Query X A → Reply A C S) :
    Program X A C S → List (Query X A)
  | Program.done _ => []
  | Program.ask q k => q :: trace o (k (o q))

def gapInputs : List (Query X A) → List X
  | [] => []
  | Query.fold x :: qs => x :: gapInputs qs
  | Query.commit _ :: qs => gapInputs qs
  | Query.harden _ :: qs => gapInputs qs

def internalInputs : List (Query X A) → List A
  | [] => []
  | Query.fold _ :: qs => internalInputs qs
  | Query.commit a :: qs => a :: internalInputs qs
  | Query.harden a :: qs => a :: internalInputs qs

theorem gapInputs_mem (x : X) (qs : List (Query X A)) :
    x ∈ gapInputs qs ↔ Query.fold x ∈ qs := by
  induction qs with
  | nil => simp [gapInputs]
  | cons q qs ih =>
      cases q <;> simp [gapInputs, ih]

theorem internalInputs_mem (a : A) (qs : List (Query X A)) :
    a ∈ internalInputs qs ↔ Query.commit a ∈ qs ∨ Query.harden a ∈ qs := by
  induction qs with
  | nil => simp [internalInputs]
  | cons q qs ih =>
      cases q <;> simp [internalInputs, ih, or_assoc, or_comm, or_left_comm]

def WithinBudget (p : Program X A C S) (qGap qInternal : ℕ) : Prop :=
  ∀ o : Query X A → Reply A C S,
    (gapInputs (trace o p)).length ≤ qGap ∧
    (internalInputs (trace o p)).length ≤ qInternal

theorem done_within_budget (s : S) (qGap qInternal : ℕ) :
    WithinBudget (Program.done s : Program X A C S) qGap qInternal := by
  intro _o
  simp [trace, gapInputs, internalInputs]

theorem run_eq_of_agree_on_trace
    (p : Program X A C S) (baseline changed : Query X A → Reply A C S)
    (h : ∀ q ∈ trace baseline p, changed q = baseline q) :
    run changed p = run baseline p := by
  induction p with
  | done s => rfl
  | ask q k ih =>
      have hq : changed q = baseline q := h q (by simp [trace])
      change run changed (k (changed q)) = run baseline (k (baseline q))
      rw [hq]
      apply ih (baseline q)
      intro q' hq'
      exact h q' (List.mem_cons_of_mem q hq')

variable [DecidableEq X] [DecidableEq A]

def plantedOracle (f : X → A) (g : A → C) (u : A → S)
    (x : X) (a : A) (c : C) (s : S) : Query X A → Reply A C S :=
  oracle (overwrite f x a) (overwrite g a c) (overwrite u a s)

theorem planted_execution_agrees_until_hit
    (p : Program X A C S) (f : X → A) (g : A → C) (u : A → S)
    (x : X) (a : A) (c : C) (s : S)
    (hx : x ∉ gapInputs (trace (oracle f g u) p))
    (ha : a ∉ internalInputs (trace (oracle f g u) p)) :
    run (plantedOracle f g u x a c s) p = run (oracle f g u) p := by
  apply run_eq_of_agree_on_trace
  intro q hq
  cases q with
  | fold y =>
      have hy : y ≠ x := by
        intro heq
        subst y
        exact hx ((gapInputs_mem x _).2 hq)
      simp only [plantedOracle, oracle, overwrite, if_neg hy]
  | commit b =>
      have hb : b ≠ a := by
        intro heq
        subst b
        exact ha ((internalInputs_mem a _).2 (Or.inl hq))
      simp only [plantedOracle, oracle, overwrite, if_neg hb]
  | harden b =>
      have hb : b ≠ a := by
        intro heq
        subst b
        exact ha ((internalInputs_mem a _).2 (Or.inr hq))
      simp only [plantedOracle, oracle, overwrite, if_neg hb]

theorem planted_success_coverage
    (p : Program X A C S) (f : X → A) (g : A → C) (u : A → S)
    (x : X) (a : A) (c : C) (s : S)
    (hs : run (plantedOracle f g u x a c s) p = s) :
    x ∈ gapInputs (trace (oracle f g u) p) ∨
    a ∈ internalInputs (trace (oracle f g u) p) ∨
    run (oracle f g u) p = s := by
  classical
  by_cases hx : x ∈ gapInputs (trace (oracle f g u) p)
  · exact Or.inl hx
  · by_cases ha : a ∈ internalInputs (trace (oracle f g u) p)
    · exact Or.inr (Or.inl ha)
    · exact Or.inr (Or.inr
        ((planted_execution_agrees_until_hit p f g u x a c s hx ha).symm.trans hs))

variable [Fintype X] [Fintype A] [Fintype S]

variable [Nonempty A] [Nonempty S]

noncomputable def plantedSuccessProbability
    (D : FiniteDistribution X) (attacker : C → Program X A C S)
    (f : X → A) (g : A → C) (u : A → S) (c : C) : ℚ :=
  eventMass D (fun x a s =>
    run (plantedOracle f g u x a c s) (attacker c) = s)

theorem planted_success_bound
    (D : FiniteDistribution X) (pmax : ℚ)
    (hmax : ∀ x, D.weight x ≤ pmax) (hpmax : 0 ≤ pmax)
    (attacker : C → Program X A C S)
    (qGap qInternal : ℕ)
    (hbudget : ∀ c, WithinBudget (attacker c) qGap qInternal)
    (f : X → A) (g : A → C) (u : A → S) (c : C) :
    plantedSuccessProbability D attacker f g u c ≤
      (qGap : ℚ) * pmax + (qInternal : ℚ) / (Fintype.card A : ℚ) +
        1 / (Fintype.card S : ℚ) := by
  have hc := covered_success_bound D pmax hmax
    (gapInputs (trace (oracle f g u) (attacker c)))
    (internalInputs (trace (oracle f g u) (attacker c)))
    (run (oracle f g u) (attacker c))
    (fun x a s => run (plantedOracle f g u x a c s) (attacker c) = s)
    (fun x a s hs => planted_success_coverage (attacker c) f g u x a c s hs)
  obtain ⟨hbGap, hbInternal⟩ := hbudget c (oracle f g u)
  have hx : ((gapInputs (trace (oracle f g u) (attacker c))).length : ℚ) ≤
      (qGap : ℚ) := by exact_mod_cast hbGap
  have ha : ((internalInputs (trace (oracle f g u) (attacker c))).length : ℚ) ≤
      (qInternal : ℚ) := by exact_mod_cast hbInternal
  have hden : 0 ≤ (Fintype.card A : ℚ)⁻¹ :=
    inv_nonneg.mpr (Nat.cast_nonneg _)
  apply le_trans hc
  apply add_le_add_right
  apply add_le_add (mul_le_mul_of_nonneg_right hx hpmax)
  simpa only [div_eq_mul_inv] using mul_le_mul_of_nonneg_right ha hden

end PQRPhase2FGame

namespace PQRPhase2FPlanting

def uniformAverage {Ω : Type} [Fintype Ω] (payoff : Ω → ℚ) : ℚ :=
  Finset.sum Finset.univ payoff / (Fintype.card Ω : ℚ)

theorem uniformAverage_equiv
    {Ω Ξ : Type} [Fintype Ω] [Fintype Ξ]
    (e : Ω ≃ Ξ) (payoff : Ξ → ℚ) :
    uniformAverage (fun w => payoff (e w)) =
      uniformAverage payoff := by
  have hsum : Finset.sum Finset.univ (fun w => payoff (e w)) =
      Finset.sum Finset.univ payoff := by
    exact Equiv.sum_comp e payoff
  unfold uniformAverage
  rw [hsum, Fintype.card_congr e]

theorem planting_joint_average
    {X Y : Type} [DecidableEq X] [Fintype X] [Fintype Y]
    (x : X) (payoff : ((X → Y) × Y) → ℚ) :
    uniformAverage (fun p => payoff (swapCoordinate x p)) =
      uniformAverage payoff := by
  exact uniformAverage_equiv (plantingEquiv x) payoff
abbrev TripleSample (X A C S : Type) :=
  (X → A) × (A → C) × (A → S) × A × C × S

variable {X A C S : Type} [DecidableEq X] [DecidableEq A]

def triplePlant (x : X) : TripleSample X A C S → TripleSample X A C S
  | (f, g, h, a, c, s) =>
      (overwrite f x a, overwrite g a c, overwrite h a s,
       f x, g a, h a)

def tripleUnplant (x : X) : TripleSample X A C S → TripleSample X A C S
  | (f, g, h, oldA, oldC, oldS) =>
      let a := f x
      (overwrite f x oldA, overwrite g a oldC, overwrite h a oldS,
       a, g a, h a)

theorem tripleUnplant_plant (x : X) (p : TripleSample X A C S) :
    tripleUnplant x (triplePlant x p) = p := by
  rcases p with ⟨f, g, h, a, c, s⟩
  simp [triplePlant, tripleUnplant, overwrite_restore]

theorem triplePlant_unplant (x : X) (p : TripleSample X A C S) :
    triplePlant x (tripleUnplant x p) = p := by
  rcases p with ⟨f, g, h, oldA, oldC, oldS⟩
  simp [triplePlant, tripleUnplant, overwrite_restore]

def triplePlantingEquiv (x : X) :
    TripleSample X A C S ≃ TripleSample X A C S where
  toFun := triplePlant x
  invFun := tripleUnplant x
  left_inv := tripleUnplant_plant x
  right_inv := triplePlant_unplant x

theorem triple_planted_values (x : X)
    (f : X → A) (g : A → C) (h : A → S) (a : A) (c : C) (s : S) :
    (overwrite f x a) x = a ∧
    (overwrite g a c) ((overwrite f x a) x) = c ∧
    (overwrite h a s) ((overwrite f x a) x) = s := by
  simp

theorem triple_planting_joint_average
    [Fintype X] [Fintype A] [Fintype C] [Fintype S]
    (x : X) (payoff : TripleSample X A C S → ℚ) :
    uniformAverage (fun p => payoff (triplePlant x p)) =
      uniformAverage payoff := by
  exact uniformAverage_equiv (triplePlantingEquiv x) payoff

end PQRPhase2FPlanting

namespace PQRPhase2FAveraging

open PQRPhase2FProbability PQRPhase2FPlanting

theorem average_congr
    {X : Type} [Fintype X]
    (D : FiniteDistribution X) (f g : X → ℚ)
    (h : ∀ x, f x = g x) : average D f = average D g := by
  unfold average
  apply Finset.sum_congr rfl
  intro x _hx
  rw [h x]

theorem uniformAverage_congr
    {X : Type} [Fintype X] (f g : X → ℚ)
    (h : ∀ x, f x = g x) : uniformAverage f = uniformAverage g := by
  have hfg : f = g := funext h
  rw [hfg]

theorem average_commute
    {X Y : Type} [Fintype X] [Fintype Y]
    (D : FiniteDistribution X) (E : FiniteDistribution Y)
    (f : X → Y → ℚ) :
    average D (fun x => average E (fun y => f x y)) =
      average E (fun y => average D (fun x => f x y)) := by
  unfold average
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _hy
  apply Finset.sum_congr rfl
  intro x _hx
  ring

theorem uniformAverage_eq_average_uniform
    {X : Type} [Fintype X] [Nonempty X] (f : X → ℚ) :
    uniformAverage f = average (uniform X) f := by
  unfold uniformAverage average uniform
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro x _hx
  simp [div_eq_mul_inv, mul_comm]

theorem uniformAverage_const
    {X : Type} [Fintype X] [Nonempty X] (c : ℚ) :
    uniformAverage (fun _ : X => c) = c := by
  rw [uniformAverage_eq_average_uniform]
  exact average_const (uniform X) c

theorem average_uniformAverage_commute
    {X Y : Type} [Fintype X] [Fintype Y] [Nonempty Y]
    (D : FiniteDistribution X) (f : X → Y → ℚ) :
    average D (fun x => uniformAverage (fun y => f x y)) =
      uniformAverage (fun y => average D (fun x => f x y)) := by
  simp only [uniformAverage_eq_average_uniform]
  exact average_commute D (uniform Y) f

theorem uniformAverage_commute
    {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    (f : X → Y → ℚ) :
    uniformAverage (fun x => uniformAverage (fun y => f x y)) =
      uniformAverage (fun y => uniformAverage (fun x => f x y)) := by
  simp only [uniformAverage_eq_average_uniform]
  exact average_commute (uniform X) (uniform Y) f

theorem uniformAverage_prod
    {X Y : Type} [Fintype X] [Fintype Y]
    (f : X × Y → ℚ) :
    uniformAverage f =
      uniformAverage (fun x => uniformAverage (fun y => f (x, y))) := by
  classical
  unfold uniformAverage
  rw [Fintype.sum_prod_type, Fintype.card_prod]
  push_cast
  rw [← Finset.sum_div]
  rw [div_div]
  rw [mul_comm]

theorem uniformAverage_prod_left
    {X Y : Type} [Fintype X] [Fintype Y] [Nonempty Y]
    (f : X → ℚ) :
    uniformAverage (fun p : X × Y => f p.1) = uniformAverage f := by
  rw [uniformAverage_prod]
  simp only [uniformAverage_const]

theorem uniformAverage_prod_right
    {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X]
    (f : Y → ℚ) :
    uniformAverage (fun p : X × Y => f p.2) = uniformAverage f := by
  rw [uniformAverage_prod]
  exact uniformAverage_const (X := X) (uniformAverage f)

theorem reorder_source_tables_tag
    {X F G H A C S : Type}
    [Fintype X] [Fintype F] [Fintype G] [Fintype H]
    [Fintype A] [Fintype C] [Fintype S]
    [Nonempty F] [Nonempty G] [Nonempty H]
    [Nonempty A] [Nonempty C] [Nonempty S]
    (D : FiniteDistribution X)
    (payoff : X → F → G → H → A → C → S → ℚ) :
    average D (fun x =>
      uniformAverage (fun f =>
      uniformAverage (fun g =>
      uniformAverage (fun h =>
      uniformAverage (fun a =>
      uniformAverage (fun c =>
      uniformAverage (fun s => payoff x f g h a c s))))))) =
    uniformAverage (fun f =>
      uniformAverage (fun g =>
      uniformAverage (fun h =>
      uniformAverage (fun c =>
        productAverage D (fun x a s => payoff x f g h a c s))))) := by
  rw [average_uniformAverage_commute]
  apply uniformAverage_congr
  intro f
  rw [average_uniformAverage_commute]
  apply uniformAverage_congr
  intro g
  rw [average_uniformAverage_commute]
  apply uniformAverage_congr
  intro h
  calc
    average D (fun x =>
        uniformAverage (fun a => uniformAverage (fun c =>
          uniformAverage (fun s => payoff x f g h a c s)))) =
      average D (fun x =>
        uniformAverage (fun c => uniformAverage (fun a =>
          uniformAverage (fun s => payoff x f g h a c s)))) := by
        apply average_congr
        intro x
        exact uniformAverage_commute
          (fun a c => uniformAverage (fun s => payoff x f g h a c s))
    _ = uniformAverage (fun c => average D (fun x =>
          uniformAverage (fun a =>
            uniformAverage (fun s => payoff x f g h a c s)))) :=
        average_uniformAverage_commute D _
    _ = uniformAverage (fun c =>
          productAverage D (fun x a s => payoff x f g h a c s)) := by
        apply uniformAverage_congr
        intro c
        simp only [productAverage, uniformAverage_eq_average_uniform]

theorem uniformAverage_mono
    {X : Type} [Fintype X] [Nonempty X]
    (f g : X → ℚ) (h : ∀ x, f x ≤ g x) :
    uniformAverage f ≤ uniformAverage g := by
  rw [uniformAverage_eq_average_uniform, uniformAverage_eq_average_uniform]
  exact average_mono (uniform X) f g h

theorem uniformAverage_le_const
    {X : Type} [Fintype X] [Nonempty X]
    (f : X → ℚ) (b : ℚ) (h : ∀ x, f x ≤ b) :
    uniformAverage f ≤ b := by
  calc
    uniformAverage f ≤ uniformAverage (fun _ : X => b) :=
      uniformAverage_mono f (fun _ => b) h
    _ = b := uniformAverage_const b

theorem triple_planting_payoff_average
    {X A C S : Type}
    [DecidableEq X] [DecidableEq A]
    [Fintype X] [Fintype A] [Fintype C] [Fintype S]
    [Nonempty A] [Nonempty C] [Nonempty S]
    (x : X)
    (payoff : (X → A) → (A → C) → (A → S) → A → C → S → ℚ) :
    uniformAverage (fun f =>
      uniformAverage (fun g =>
      uniformAverage (fun h =>
      uniformAverage (fun a =>
      uniformAverage (fun c =>
      uniformAverage (fun s =>
        payoff (overwrite f x a) (overwrite g a c) (overwrite h a s)
          a c s)))))) =
    uniformAverage (fun f =>
      uniformAverage (fun g =>
      uniformAverage (fun h =>
        payoff f g h (f x) (g (f x)) (h (f x))))) := by
  classical
  let Q : TripleSample X A C S → ℚ := fun p =>
    payoff p.1 p.2.1 p.2.2.1 (p.1 x)
      (p.2.1 (p.1 x)) (p.2.2.1 (p.1 x))
  have hp := triple_planting_joint_average x Q
  simpa only [Q, TripleSample, uniformAverage_prod, triplePlant,
    overwrite_at, uniformAverage_const] using hp

theorem independent_oracles_eq_planted_average
    {X A C S : Type}
    [DecidableEq X] [DecidableEq A]
    [Fintype X] [Fintype A] [Fintype C] [Fintype S]
    [Nonempty A] [Nonempty C] [Nonempty S]
    (D : FiniteDistribution X)
    (payoff : X → (X → A) → (A → C) → (A → S) → A → C → S → ℚ) :
    average D (fun x =>
      uniformAverage (fun f =>
      uniformAverage (fun g =>
      uniformAverage (fun h =>
        payoff x f g h (f x) (g (f x)) (h (f x)))))) =
    uniformAverage (fun f =>
      uniformAverage (fun g =>
      uniformAverage (fun h =>
      uniformAverage (fun c =>
        productAverage D (fun x a s =>
          payoff x (overwrite f x a) (overwrite g a c)
            (overwrite h a s) a c s))))) := by
  calc
    _ = average D (fun x =>
        uniformAverage (fun f =>
        uniformAverage (fun g =>
        uniformAverage (fun h =>
        uniformAverage (fun a =>
        uniformAverage (fun c =>
        uniformAverage (fun s =>
          payoff x (overwrite f x a) (overwrite g a c)
            (overwrite h a s) a c s))))))) := by
      apply average_congr
      intro x
      exact (triple_planting_payoff_average x (payoff x)).symm
    _ = _ := reorder_source_tables_tag D
      (fun x f g h a c s =>
        payoff x (overwrite f x a) (overwrite g a c)
          (overwrite h a s) a c s)

end PQRPhase2FAveraging

namespace PQRPhase2F

open PQRPhase2FProbability PQRPhase2FPlanting PQRPhase2FAveraging PQRPhase2FGame

variable {X A C S : Type}

variable [DecidableEq X] [DecidableEq A]

variable [Fintype X] [Fintype A] [Fintype C] [Fintype S]

variable [Nonempty A] [Nonempty C] [Nonempty S]

noncomputable def ordinarySuccessProbability
    (D : FiniteDistribution X) (attacker : C → Program X A C S) : ℚ :=
  average D (fun x =>
    uniformAverage (fun f : X → A =>
    uniformAverage (fun g : A → C =>
    uniformAverage (fun u : A → S =>
      indicator (run (oracle f g u) (attacker (g (f x))) = u (f x))))))

noncomputable def averagedPlantedSuccessProbability
    (D : FiniteDistribution X) (attacker : C → Program X A C S) : ℚ :=
  uniformAverage (fun f : X → A =>
    uniformAverage (fun g : A → C =>
    uniformAverage (fun u : A → S =>
    uniformAverage (fun c : C =>
      plantedSuccessProbability D attacker f g u c))))

theorem ordinary_eq_planted
    (D : FiniteDistribution X) (attacker : C → Program X A C S) :
    ordinarySuccessProbability D attacker =
      averagedPlantedSuccessProbability D attacker := by
  exact independent_oracles_eq_planted_average D
    (fun _ f g u _ c s => indicator (run (oracle f g u) (attacker c) = s))

theorem ordinary_probability_le_one
    (D : FiniteDistribution X) (attacker : C → Program X A C S) :
    ordinarySuccessProbability D attacker ≤ 1 := by
  calc
    ordinarySuccessProbability D attacker ≤ average D (fun _ => 1) := by
      apply average_mono
      intro x
      apply uniformAverage_le_const
      intro f
      apply uniformAverage_le_const
      intro g
      apply uniformAverage_le_const
      intro u
      exact indicator_le_one _
    _ = 1 := average_const D 1

theorem ordinary_reconstruction_bound
    (D : FiniteDistribution X) (pmax : ℚ)
    (hmax : ∀ x, D.weight x ≤ pmax) (hpmax : 0 ≤ pmax)
    (attacker : C → Program X A C S) (qGap qInternal : ℕ)
    (hbudget : ∀ c, WithinBudget (attacker c) qGap qInternal) :
    ordinarySuccessProbability D attacker ≤
      (qGap : ℚ) * pmax + (qInternal : ℚ) / (Fintype.card A : ℚ) +
        1 / (Fintype.card S : ℚ) := by
  rw [ordinary_eq_planted]
  unfold averagedPlantedSuccessProbability
  apply uniformAverage_le_const
  intro f
  apply uniformAverage_le_const
  intro g
  apply uniformAverage_le_const
  intro u
  apply uniformAverage_le_const
  intro c
  exact planted_success_bound D pmax hmax hpmax attacker qGap qInternal
    hbudget f g u c

theorem ordinary_reconstruction_bound_capped
    (D : FiniteDistribution X) (pmax : ℚ)
    (hmax : ∀ x, D.weight x ≤ pmax) (hpmax : 0 ≤ pmax)
    (attacker : C → Program X A C S) (qGap qInternal : ℕ)
    (hbudget : ∀ c, WithinBudget (attacker c) qGap qInternal) :
    ordinarySuccessProbability D attacker ≤
      min 1 ((qGap : ℚ) * pmax +
        (qInternal : ℚ) / (Fintype.card A : ℚ) +
        1 / (Fintype.card S : ℚ)) := by
  exact le_min (ordinary_probability_le_one D attacker)
    (ordinary_reconstruction_bound D pmax hmax hpmax attacker qGap qInternal hbudget)

theorem entropy_reconstruction_bound
    (D : FiniteDistribution X) (gamma lambda kappa : ℕ)
    (hEntropy : ∀ x, D.weight x ≤ 1 / (2 : ℚ) ^ gamma)
    (hAcc : Fintype.card A = 2 ^ lambda)
    (hState : Fintype.card S = 2 ^ kappa)
    (attacker : C → Program X A C S) (qGap qInternal : ℕ)
    (hbudget : ∀ c, WithinBudget (attacker c) qGap qInternal) :
    ordinarySuccessProbability D attacker ≤
      min 1 ((qGap : ℚ) / (2 : ℚ) ^ gamma +
        (qInternal : ℚ) / (2 : ℚ) ^ lambda + 1 / (2 : ℚ) ^ kappa) := by
  have hp : (0 : ℚ) ≤ 1 / (2 : ℚ) ^ gamma :=
    div_nonneg (by norm_num) (pow_nonneg (by norm_num) gamma)
  have hb := ordinary_reconstruction_bound_capped D (1 / (2 : ℚ) ^ gamma)
    hEntropy hp attacker qGap qInternal hbudget
  simpa [hAcc, hState, mul_one_div] using hb

theorem constant_guess_probability
    (D : FiniteDistribution X) (guess : S) :
    ordinarySuccessProbability (A := A) (C := C) D (fun _ => Program.done guess) =
      1 / (Fintype.card S : ℚ) := by
  rw [ordinary_eq_planted]
  unfold averagedPlantedSuccessProbability plantedSuccessProbability eventMass
  simp only [run, productAverage, uniform_singleton, average_const,
    uniformAverage_const]

noncomputable def randomizedSuccessProbability
    {R : Type} [Fintype R] (coins : FiniteDistribution R)
    (D : FiniteDistribution X) (attacker : R → C → Program X A C S) : ℚ :=
  average coins (fun r => ordinarySuccessProbability D (attacker r))

theorem randomized_reconstruction_bound
    {R : Type} [Fintype R] (coins : FiniteDistribution R)
    (D : FiniteDistribution X) (pmax : ℚ)
    (hmax : ∀ x, D.weight x ≤ pmax) (hpmax : 0 ≤ pmax)
    (attacker : R → C → Program X A C S) (qGap qInternal : ℕ)
    (hbudget : ∀ r c, WithinBudget (attacker r c) qGap qInternal) :
    randomizedSuccessProbability coins D attacker ≤
      min 1 ((qGap : ℚ) * pmax +
        (qInternal : ℚ) / (Fintype.card A : ℚ) +
        1 / (Fintype.card S : ℚ)) := by
  calc
    randomizedSuccessProbability coins D attacker ≤
        average coins (fun _ => min 1 ((qGap : ℚ) * pmax +
          (qInternal : ℚ) / (Fintype.card A : ℚ) +
          1 / (Fintype.card S : ℚ))) := by
      apply average_mono
      intro r
      exact ordinary_reconstruction_bound_capped D pmax hmax hpmax
        (attacker r) qGap qInternal (hbudget r)
    _ = _ := average_const coins _

noncomputable def initialViewSuccessProbability
    {Z : Type} [Fintype Z] (view : FiniteDistribution Z)
    (sources : Z → FiniteDistribution X)
    (attacker : Z → C → Program X A C S) : ℚ :=
  average view (fun z => ordinarySuccessProbability (sources z) (attacker z))

theorem average_scale
    {Z : Type} [Fintype Z] (view : FiniteDistribution Z)
    (k : ℚ) (f : Z → ℚ) :
    average view (fun z => k * f z) = k * average view f := by
  unfold average
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _hz
  ring

theorem initial_view_reconstruction_bound
    {Z : Type} [Fintype Z] (view : FiniteDistribution Z)
    (sources : Z → FiniteDistribution X) (pmax : Z → ℚ)
    (hmax : ∀ z x, (sources z).weight x ≤ pmax z)
    (hpmax : ∀ z, 0 ≤ pmax z)
    (attacker : Z → C → Program X A C S) (qGap qInternal : ℕ)
    (hbudget : ∀ z c, WithinBudget (attacker z c) qGap qInternal) :
    initialViewSuccessProbability view sources attacker ≤
      (qGap : ℚ) * average view pmax +
        (qInternal : ℚ) / (Fintype.card A : ℚ) +
        1 / (Fintype.card S : ℚ) := by
  calc
    initialViewSuccessProbability view sources attacker ≤
        average view (fun z => (qGap : ℚ) * pmax z +
          (qInternal : ℚ) / (Fintype.card A : ℚ) +
          1 / (Fintype.card S : ℚ)) := by
      apply average_mono
      intro z
      exact ordinary_reconstruction_bound (sources z) (pmax z) (hmax z) (hpmax z)
        (attacker z) qGap qInternal (hbudget z)
    _ = _ := by
      rw [average_add, average_add, average_const, average_const, average_scale]

theorem conditional_entropy_reconstruction_bound
    {Z : Type} [Fintype Z] (view : FiniteDistribution Z)
    (sources : Z → FiniteDistribution X) (pmax : Z → ℚ)
    (hmax : ∀ z x, (sources z).weight x ≤ pmax z)
    (hpmax : ∀ z, 0 ≤ pmax z)
    (gamma lambda kappa : ℕ)
    (hEntropy : average view pmax ≤ 1 / (2 : ℚ) ^ gamma)
    (hAcc : Fintype.card A = 2 ^ lambda)
    (hState : Fintype.card S = 2 ^ kappa)
    (attacker : Z → C → Program X A C S) (qGap qInternal : ℕ)
    (hbudget : ∀ z c, WithinBudget (attacker z c) qGap qInternal) :
    initialViewSuccessProbability view sources attacker ≤
      min 1 ((qGap : ℚ) / (2 : ℚ) ^ gamma +
        (qInternal : ℚ) / (2 : ℚ) ^ lambda + 1 / (2 : ℚ) ^ kappa) := by
  apply le_min
  · calc
      initialViewSuccessProbability view sources attacker ≤
          average view (fun _ => 1) := by
        apply average_mono
        intro z
        exact ordinary_probability_le_one (sources z) (attacker z)
      _ = 1 := average_const view 1
  · have hb := initial_view_reconstruction_bound view sources pmax hmax hpmax
      attacker qGap qInternal hbudget
    have he : (qGap : ℚ) * average view pmax ≤
        (qGap : ℚ) * (1 / (2 : ℚ) ^ gamma) :=
      mul_le_mul_of_nonneg_left hEntropy (Nat.cast_nonneg _)
    have hsum := add_le_add_right
      (add_le_add_right he ((qInternal : ℚ) / (Fintype.card A : ℚ)))
      (1 / (Fintype.card S : ℚ))
    have hall := le_trans hb hsum
    simpa [hAcc, hState, mul_one_div] using hall

end PQRPhase2F

namespace PQRPhase2GFold

variable {A P I S : Type}

def fold (H : A × P → A) (a : A) : List P → A
  | [] => a
  | p :: ps => fold H (H (a, p)) ps

def foldTrace (H : A × P → A) (a : A) : List P → List (A × P)
  | [] => []
  | p :: ps => (a, p) :: foldTrace H (H (a, p)) ps

theorem fold_eq_foldl (H : A × P → A) (a : A) (wire : List P) :
    fold H a wire = wire.foldl (fun acc p => H (acc, p)) a := by
  induction wire generalizing a with
  | nil => rfl
  | cons p _ps ih =>
      exact ih (H (a, p))

theorem fold_append (H : A × P → A) (a : A) (before after : List P) :
    fold H a (before ++ after) = fold H (fold H a before) after := by
  induction before generalizing a with
  | nil => rfl
  | cons p _ps ih =>
      exact ih (H (a, p))

theorem one_gap_decomposition (H : A × P → A) (a : A)
    (before after : List P) (missing : P) :
    fold H a (before ++ missing :: after) =
      fold H (H (fold H a before, missing)) after := by
  rw [fold_append]
  rfl

theorem final_packet_decomposition (H : A × P → A) (a : A)
    (before : List P) (missing : P) :
    fold H a (before ++ [missing]) = H (fold H a before, missing) := by
  exact one_gap_decomposition H a before [] missing

theorem foldTrace_append (H : A × P → A) (a : A)
    (before after : List P) :
    foldTrace H a (before ++ after) =
      foldTrace H a before ++ foldTrace H (fold H a before) after := by
  induction before generalizing a with
  | nil => rfl
  | cons p ps ih =>
      exact congrArg (List.cons (a, p)) (ih (H (a, p)))

theorem exact_fold_call_count (H : A × P → A) (a : A) (wire : List P) :
    (foldTrace H a wire).length = wire.length := by
  induction wire generalizing a with
  | nil => rfl
  | cons p ps ih =>
      simp only [foldTrace, List.length_cons, ih]

theorem exact_one_gap_call_count (H : A × P → A) (a : A)
    (before after : List P) (missing : P) :
    (foldTrace H a (before ++ missing :: after)).length =
      before.length + (after.length + 1) := by
  rw [exact_fold_call_count]
  simp only [List.length_append, List.length_cons]

def TraceCollision (H : A × P → A) (a : A) (xs : List P)
    (b : A) (ys : List P) : Prop :=
  ∃ u, u ∈ foldTrace H a xs ∧
    ∃ v, v ∈ foldTrace H b ys ∧ u ≠ v ∧ H u = H v

theorem equal_fold_cases (H : A × P → A) (a : A) (xs : List P)
    (b : A) (ys : List P)
    (hlen : xs.length = ys.length) (hout : fold H a xs = fold H b ys) :
    (a = b ∧ xs = ys) ∨ TraceCollision H a xs b ys := by
  classical
  induction xs generalizing a b ys with
  | nil =>
      cases ys with
      | nil => exact Or.inl ⟨hout, rfl⟩
      | cons y ys => simp at hlen
  | cons x xs ih =>
      cases ys with
      | nil => simp at hlen
      | cons y ys =>
          have hlen' : xs.length = ys.length := Nat.succ.inj hlen
          have hout' : fold H (H (a, x)) xs = fold H (H (b, y)) ys := hout
          rcases ih (H (a, x)) (H (b, y)) ys hlen' hout' with hsame | hcollision
          · rcases hsame with ⟨hhead, htail⟩
            by_cases hp : (a, x) = (b, y)
            · have ha : a = b := congrArg (fun z : A × P => z.1) hp
              have hx : x = y := congrArg (fun z : A × P => z.2) hp
              exact Or.inl ⟨ha, by rw [hx, htail]⟩
            · exact Or.inr ⟨(a, x), by simp [foldTrace],
                (b, y), by simp [foldTrace], hp, hhead⟩
          · rcases hcollision with ⟨u, hu, v, hv, hne, heq⟩
            exact Or.inr ⟨u, List.mem_cons_of_mem (a, x) hu,
              v, List.mem_cons_of_mem (b, y) hv, hne, heq⟩

theorem distinct_equal_length_collision (H : A × P → A) (a : A)
    (actual trial : List P)
    (hlen : actual.length = trial.length) (hne : actual ≠ trial)
    (hout : fold H a actual = fold H a trial) :
    TraceCollision H a actual a trial := by
  rcases equal_fold_cases H a actual a trial hlen hout with hs | hc
  · exact False.elim (hne hs.2)
  · exact hc

theorem one_gap_lists_distinct (before after : List P) (x y : P)
    (hne : x ≠ y) : before ++ x :: after ≠ before ++ y :: after := by
  induction before with
  | nil =>
      intro heq
      exact hne (List.cons.inj heq).1
  | cons p ps ih =>
      intro heq
      exact ih (List.cons.inj heq).2

theorem one_gap_collision (H : A × P → A) (a : A)
    (before after : List P) (x y : P) (hne : x ≠ y)
    (hout : fold H a (before ++ x :: after) =
      fold H a (before ++ y :: after)) :
    TraceCollision H a (before ++ x :: after) a (before ++ y :: after) := by
  apply distinct_equal_length_collision H a _ _
  · simp only [List.length_append, List.length_cons]
  · exact one_gap_lists_distinct before after x y hne
  · exact hout

def encodedTrace (H : I → A) (enc : A × P → I) (a : A) (wire : List P) :
    List I := (foldTrace (fun z => H (enc z)) a wire).map enc

theorem encoded_collision_witness (H : I → A) (enc : A × P → I)
    (hinj : Function.Injective enc) (a b : A) (actual trial : List P)
    (hc : TraceCollision (fun z => H (enc z)) a actual b trial) :
    ∃ u, u ∈ encodedTrace H enc a actual ∧
      ∃ v, v ∈ encodedTrace H enc b trial ∧ u ≠ v ∧ H u = H v := by
  rcases hc with ⟨u, hu, v, hv, hne, heq⟩
  refine ⟨enc u, List.mem_map.mpr ⟨u, hu, rfl⟩,
    enc v, List.mem_map.mpr ⟨v, hv, rfl⟩, ?_, heq⟩
  intro he
  exact hne (hinj he)

theorem equal_fold_encoded_collision (H : I → A) (enc : A × P → I)
    (hinj : Function.Injective enc) (a : A) (actual trial : List P)
    (hlen : actual.length = trial.length) (hne : actual ≠ trial)
    (hout : fold (fun z => H (enc z)) a actual =
      fold (fun z => H (enc z)) a trial) :
    ∃ u, u ∈ encodedTrace H enc a actual ∧
      ∃ v, v ∈ encodedTrace H enc a trial ∧ u ≠ v ∧ H u = H v := by
  exact encoded_collision_witness H enc hinj a a actual trial
    (distinct_equal_length_collision (fun z => H (enc z)) a actual trial hlen hne hout)

theorem equal_hardened_state_collision (H : I → S) (enc : A → I)
    (hinj : Function.Injective enc) (a b : A) (hne : a ≠ b)
    (hout : H (enc a) = H (enc b)) :
    enc a ≠ enc b ∧ H (enc a) = H (enc b) := by
  exact ⟨fun heq => hne (hinj heq), hout⟩

theorem same_state_replay_cases (H : A × P → A) (harden : A → S)
    (a : A) (actual trial : List P)
    (hlen : actual.length = trial.length)
    (hout : harden (fold H a actual) = harden (fold H a trial)) :
    actual = trial ∨ TraceCollision H a actual a trial ∨
      (fold H a actual ≠ fold H a trial ∧
        harden (fold H a actual) = harden (fold H a trial)) := by
  classical
  by_cases hw : actual = trial
  · exact Or.inl hw
  · by_cases ha : fold H a actual = fold H a trial
    · exact Or.inr (Or.inl (distinct_equal_length_collision H a actual trial hlen hw ha))
    · exact Or.inr (Or.inr ⟨ha, hout⟩)

theorem target_separation_from_no_collision (H : A × P → A) (a : A)
    (actual trial : List P) (hlen : actual.length = trial.length)
    (hno : ¬ TraceCollision H a actual a trial) :
    fold H a actual = fold H a trial ↔ actual = trial := by
  constructor
  · intro hout
    rcases equal_fold_cases H a actual a trial hlen hout with hs | hc
    · exact hs.2
    · exact False.elim (hno hc)
  · intro hsame
    rw [hsame]

end PQRPhase2GFold

namespace PQRPhase2G

open PQRPhase2FProbability PQRPhase2FPlanting PQRPhase2FAveraging

open PQRPhase2FGame PQRPhase2F
abbrev HashDomain (X A : Type) := Sum X (Sum A A)
abbrev SliceTables (X A : Type) := (X → A) × (A → A) × (A → A)

def foldCode {X A : Type} (x : X) : HashDomain X A := Sum.inl x

def commitCode {X A : Type} (a : A) : HashDomain X A :=
  Sum.inr (Sum.inl a)

def hardenCode {X A : Type} (a : A) : HashDomain X A :=
  Sum.inr (Sum.inr a)

theorem foldCode_injective {X A : Type} :
    Function.Injective (foldCode (X := X) (A := A)) := by
  intro x y h
  simpa [foldCode] using h

theorem commitCode_injective {X A : Type} :
    Function.Injective (commitCode (X := X) (A := A)) := by
  intro x y h
  simpa [commitCode] using h

theorem hardenCode_injective {X A : Type} :
    Function.Injective (hardenCode (X := X) (A := A)) := by
  intro x y h
  simpa [hardenCode] using h

theorem fold_commit_disjoint {X A : Type} (x : X) (a : A) :
    foldCode x ≠ commitCode (X := X) a := by
  intro h
  cases h

theorem fold_harden_disjoint {X A : Type} (x : X) (a : A) :
    foldCode x ≠ hardenCode (X := X) a := by
  intro h
  cases h

theorem commit_harden_disjoint {X A : Type} (a b : A) :
    commitCode (X := X) a ≠ hardenCode b := by
  intro h
  cases h

def splitTable {X A : Type} (H : HashDomain X A → A) : SliceTables X A :=
  ((fun x => H (foldCode x)),
   (fun a => H (commitCode a)),
   (fun a => H (hardenCode a)))

def combineTable {X A : Type} (t : SliceTables X A) : HashDomain X A → A
  | Sum.inl x => t.1 x
  | Sum.inr (Sum.inl a) => t.2.1 a
  | Sum.inr (Sum.inr a) => t.2.2 a

theorem combine_split {X A : Type} (H : HashDomain X A → A) :
    combineTable (splitTable H) = H := by
  funext z
  cases z with
  | inl x => rfl
  | inr z => cases z <;> rfl

theorem split_combine {X A : Type} (t : SliceTables X A) :
    splitTable (combineTable t) = t := by
  rcases t with ⟨f, g, u⟩
  rfl

def sliceEquiv (X A : Type) : (HashDomain X A → A) ≃ SliceTables X A where
  toFun := splitTable
  invFun := combineTable
  left_inv := combine_split
  right_inv := split_combine

theorem uniform_three_slices
    {X A : Type} [Fintype X] [Fintype A] [DecidableEq X] [DecidableEq A]
    (payoff : (X → A) → (A → A) → (A → A) → ℚ) :
    uniformAverage (fun H : HashDomain X A → A =>
      payoff (fun x => H (foldCode x))
        (fun a => H (commitCode a)) (fun a => H (hardenCode a))) =
    uniformAverage (fun f : X → A =>
      uniformAverage (fun g : A → A =>
        uniformAverage (fun u : A → A => payoff f g u))) := by
  have h := uniformAverage_equiv (sliceEquiv X A)
    (fun t => payoff t.1 t.2.1 t.2.2)
  simpa only [sliceEquiv, splitTable, SliceTables, uniformAverage_prod] using h

def sumTableEquiv (L R B : Type) :
    (Sum L R → B) ≃ ((L → B) × (R → B)) where
  toFun H := (fun l => H (Sum.inl l), fun r => H (Sum.inr r))
  invFun t := fun z => match z with
    | Sum.inl l => t.1 l
    | Sum.inr r => t.2 r
  left_inv := by
    intro H
    funext z
    cases z <;> rfl
  right_inv := by
    rintro ⟨f, g⟩
    rfl

theorem uniform_two_slices
    {L R B : Type} [Fintype L] [Fintype R] [Fintype B]
    [DecidableEq L] [DecidableEq R]
    (payoff : (L → B) → (R → B) → ℚ) :
    uniformAverage (fun H : Sum L R → B =>
      payoff (fun l => H (Sum.inl l)) (fun r => H (Sum.inr r))) =
    uniformAverage (fun f : L → B =>
      uniformAverage (fun g : R → B => payoff f g)) := by
  have h := uniformAverage_equiv (sumTableEquiv L R B)
    (fun t => payoff t.1 t.2)
  simpa only [sumTableEquiv, uniformAverage_prod] using h

theorem uniform_four_slices
    {X A R : Type} [Fintype X] [Fintype A] [Fintype R]
    [DecidableEq X] [DecidableEq A] [DecidableEq R]
    (payoff : (X → A) → (A → A) → (A → A) → (R → A) → ℚ) :
    uniformAverage (fun H : Sum (HashDomain X A) R → A =>
      payoff (fun x => H (Sum.inl (foldCode x)))
        (fun a => H (Sum.inl (commitCode a)))
        (fun a => H (Sum.inl (hardenCode a)))
        (fun r => H (Sum.inr r))) =
    uniformAverage (fun f : X → A =>
      uniformAverage (fun g : A → A =>
      uniformAverage (fun u : A → A =>
      uniformAverage (fun r : R → A => payoff f g u r)))) := by
  calc
    _ = uniformAverage (fun H : HashDomain X A → A =>
        uniformAverage (fun r : R → A =>
          payoff (fun x => H (foldCode x))
            (fun a => H (commitCode a)) (fun a => H (hardenCode a)) r)) :=
      uniform_two_slices _
    _ = _ := uniform_three_slices
      (fun f g u => uniformAverage (fun r : R → A => payoff f g u r))

def reindexTableEquiv {D B A : Type} (e : D ≃ B) :
    (B → A) ≃ (D → A) where
  toFun H := fun d => H (e d)
  invFun H := fun b => H (e.symm b)
  left_inv := by
    intro H
    funext b
    simp
  right_inv := by
    intro H
    funext d
    simp

theorem uniform_encoding_reindex
    {D B A : Type} [Fintype D] [Fintype B] [Fintype A]
    [DecidableEq D] [DecidableEq B]
    (e : D ≃ B) (payoff : (D → A) → ℚ) :
    uniformAverage (fun H : B → A => payoff (fun d => H (e d))) =
      uniformAverage payoff := by
  exact uniformAverage_equiv (reindexTableEquiv (A := A) e) payoff

variable {X A : Type} [Fintype X] [Fintype A]

variable [DecidableEq X] [DecidableEq A] [Nonempty A]

noncomputable def sharedOracleSuccessProbability
    (D : FiniteDistribution X) (attacker : A → Program X A A A) : ℚ :=
  average D (fun x =>
    uniformAverage (fun H : HashDomain X A → A =>
      indicator (run (oracle (fun y => H (foldCode y))
          (fun a => H (commitCode a)) (fun a => H (hardenCode a)))
        (attacker (H (commitCode (H (foldCode x))))) =
          H (hardenCode (H (foldCode x))))))

theorem shared_oracle_eq_independent
    (D : FiniteDistribution X) (attacker : A → Program X A A A) :
    sharedOracleSuccessProbability D attacker =
      ordinarySuccessProbability D attacker := by
  apply average_congr
  intro x
  exact uniform_three_slices (fun f g u =>
    indicator (run (oracle f g u) (attacker (g (f x))) = u (f x)))

theorem shared_oracle_reconstruction_bound
    (D : FiniteDistribution X) (pmax : ℚ)
    (hmax : ∀ x, D.weight x ≤ pmax) (hpmax : 0 ≤ pmax)
    (attacker : A → Program X A A A) (qFold qInternal : ℕ)
    (hbudget : ∀ c, WithinBudget (attacker c) qFold qInternal) :
    sharedOracleSuccessProbability D attacker ≤
      min 1 ((qFold : ℚ) * pmax +
        (qInternal : ℚ) / (Fintype.card A : ℚ) +
        1 / (Fintype.card A : ℚ)) := by
  rw [shared_oracle_eq_independent]
  exact ordinary_reconstruction_bound_capped D pmax hmax hpmax
    attacker qFold qInternal hbudget

end PQRPhase2G

namespace PQRPhase2G

open PQRPhase2FProbability PQRPhase2FPlanting PQRPhase2FAveraging

open PQRPhase2FGame PQRPhase2F

variable {A P : Type} [Fintype A] [Fintype P]

variable [DecidableEq A] [DecidableEq P] [Nonempty A]

noncomputable def liftPacketSource (D : FiniteDistribution P) (b : A) :
    FiniteDistribution (A × P) where
  weight z := if z.1 = b then D.weight z.2 else 0
  nonnegative z := by
    by_cases hz : z.1 = b
    · simp only [if_pos hz]
      exact D.nonnegative z.2
    · simp only [if_neg hz]
      exact le_refl 0
  total := by
    classical
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simpa using D.total

theorem liftPacketSource_average
    (D : FiniteDistribution P) (b : A) (payoff : A × P → ℚ) :
    average (liftPacketSource D b) payoff =
      average D (fun p => payoff (b, p)) := by
  classical
  unfold average
  rw [Fintype.sum_prod_type]
  simp only [liftPacketSource, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp

theorem liftPacketSource_point_bound
    (D : FiniteDistribution P) (b : A) (pmax : ℚ)
    (hmax : ∀ p, D.weight p ≤ pmax) (hpmax : 0 ≤ pmax) :
    ∀ z, (liftPacketSource D b).weight z ≤ pmax := by
  intro z
  by_cases hz : z.1 = b
  · simpa only [liftPacketSource, if_pos hz] using hmax z.2
  · simpa only [liftPacketSource, if_neg hz] using hpmax

noncomputable def finalPacketSuccessProbability
    (D : FiniteDistribution P) (b : A)
    (attacker : A → Program (A × P) A A A) : ℚ :=
  average D (fun p =>
    uniformAverage (fun H : HashDomain (A × P) A → A =>
      indicator (run (oracle (fun z => H (foldCode z))
          (fun a => H (commitCode a)) (fun a => H (hardenCode a)))
        (attacker (H (commitCode (H (foldCode (b, p)))))) =
          H (hardenCode (H (foldCode (b, p)))))))

theorem final_packet_eq_lifted
    (D : FiniteDistribution P) (b : A)
    (attacker : A → Program (A × P) A A A) :
    finalPacketSuccessProbability D b attacker =
      sharedOracleSuccessProbability (liftPacketSource D b) attacker := by
  unfold finalPacketSuccessProbability sharedOracleSuccessProbability
  symm
  exact liftPacketSource_average D b _

theorem final_packet_eq_independent
    (D : FiniteDistribution P) (b : A)
    (attacker : A → Program (A × P) A A A) :
    finalPacketSuccessProbability D b attacker =
      ordinarySuccessProbability (liftPacketSource D b) attacker := by
  rw [final_packet_eq_lifted, shared_oracle_eq_independent]

theorem final_packet_reconstruction_bound
    (D : FiniteDistribution P) (b : A) (pmax : ℚ)
    (hmax : ∀ p, D.weight p ≤ pmax) (hpmax : 0 ≤ pmax)
    (attacker : A → Program (A × P) A A A) (qFold qInternal : ℕ)
    (hbudget : ∀ c, WithinBudget (attacker c) qFold qInternal) :
    finalPacketSuccessProbability D b attacker ≤
      min 1 ((qFold : ℚ) * pmax +
        ((qInternal : ℚ) + 1) / (Fintype.card A : ℚ)) := by
  rw [final_packet_eq_lifted]
  have hb := shared_oracle_reconstruction_bound (liftPacketSource D b) pmax
    (liftPacketSource_point_bound D b pmax hmax hpmax) hpmax
    attacker qFold qInternal hbudget
  simpa only [add_div, add_assoc] using hb

theorem fresh_final_packet_after_prefix_bound
    (D : FiniteDistribution P) (B : A × P → A)
    (initial : A) (before : List P) (pmax : ℚ)
    (hmax : ∀ p, D.weight p ≤ pmax) (hpmax : 0 ≤ pmax)
    (attacker : A → Program (A × P) A A A) (qFold qInternal : ℕ)
    (hbudget : ∀ c, WithinBudget (attacker c) qFold qInternal) :
    finalPacketSuccessProbability D
        (PQRPhase2GFold.fold B initial before) attacker ≤
      min 1 ((qFold : ℚ) * pmax +
        ((qInternal : ℚ) + 1) / (Fintype.card A : ℚ)) := by
  exact final_packet_reconstruction_bound D
    (PQRPhase2GFold.fold B initial before) pmax hmax hpmax
    attacker qFold qInternal hbudget

noncomputable def finalPacketInitialViewProbability
    {Z : Type} [Fintype Z] (view : FiniteDistribution Z)
    (sources : Z → FiniteDistribution P) (beforeAcc : Z → A)
    (attacker : Z → A → Program (A × P) A A A) : ℚ :=
  average view (fun z =>
    finalPacketSuccessProbability (sources z) (beforeAcc z) (attacker z))

theorem final_packet_view_eq_independent
    {Z : Type} [Fintype Z] (view : FiniteDistribution Z)
    (sources : Z → FiniteDistribution P) (beforeAcc : Z → A)
    (attacker : Z → A → Program (A × P) A A A) :
    finalPacketInitialViewProbability view sources beforeAcc attacker =
      initialViewSuccessProbability view
        (fun z => liftPacketSource (sources z) (beforeAcc z)) attacker := by
  apply average_congr
  intro z
  exact final_packet_eq_independent (sources z) (beforeAcc z) (attacker z)

theorem final_packet_view_reconstruction_bound
    {Z : Type} [Fintype Z] (view : FiniteDistribution Z)
    (sources : Z → FiniteDistribution P) (beforeAcc : Z → A)
    (pmax : Z → ℚ)
    (hmax : ∀ z p, (sources z).weight p ≤ pmax z)
    (hpmax : ∀ z, 0 ≤ pmax z)
    (attacker : Z → A → Program (A × P) A A A) (qFold qInternal : ℕ)
    (hbudget : ∀ z c, WithinBudget (attacker z c) qFold qInternal) :
    finalPacketInitialViewProbability view sources beforeAcc attacker ≤
      (qFold : ℚ) * average view pmax +
        ((qInternal : ℚ) + 1) / (Fintype.card A : ℚ) := by
  rw [final_packet_view_eq_independent]
  have hb := initial_view_reconstruction_bound view
    (fun z => liftPacketSource (sources z) (beforeAcc z)) pmax
    (fun z => liftPacketSource_point_bound (sources z) (beforeAcc z)
      (pmax z) (hmax z) (hpmax z)) hpmax attacker qFold qInternal hbudget
  simpa only [add_div, add_assoc] using hb

theorem final_packet_conditional_entropy_bound
    {Z : Type} [Fintype Z] (view : FiniteDistribution Z)
    (sources : Z → FiniteDistribution P) (beforeAcc : Z → A)
    (pmax : Z → ℚ)
    (hmax : ∀ z p, (sources z).weight p ≤ pmax z)
    (hpmax : ∀ z, 0 ≤ pmax z) (gamma lambda : ℕ)
    (hEntropy : average view pmax ≤ 1 / (2 : ℚ) ^ gamma)
    (hAcc : Fintype.card A = 2 ^ lambda)
    (attacker : Z → A → Program (A × P) A A A) (qFold qInternal : ℕ)
    (hbudget : ∀ z c, WithinBudget (attacker z c) qFold qInternal) :
    finalPacketInitialViewProbability view sources beforeAcc attacker ≤
      min 1 ((qFold : ℚ) / (2 : ℚ) ^ gamma +
        ((qInternal : ℚ) + 1) / (2 : ℚ) ^ lambda) := by
  rw [final_packet_view_eq_independent]
  have hb := conditional_entropy_reconstruction_bound view
    (fun z => liftPacketSource (sources z) (beforeAcc z)) pmax
    (fun z => liftPacketSource_point_bound (sources z) (beforeAcc z)
      (pmax z) (hmax z) (hpmax z)) hpmax gamma lambda lambda hEntropy hAcc hAcc
    attacker qFold qInternal hbudget
  simpa only [add_div, add_assoc] using hb

end PQRPhase2G

namespace PQRPhase2G

open PQRPhase2FProbability PQRPhase2FPlanting PQRPhase2FAveraging

open PQRPhase2FGame PQRPhase2F

variable {A P R : Type} [Fintype A] [Fintype P] [Fintype R]

variable [DecidableEq A] [DecidableEq P] [DecidableEq R] [Nonempty A]

noncomputable def finalPacketPayoff
    (core : HashDomain (A × P) A → A) (b : A)
    (attacker : A → Program (A × P) A A A) (p : P) : ℚ :=
  indicator (run (oracle (fun z => core (foldCode z))
      (fun a => core (commitCode a)) (fun a => core (hardenCode a)))
    (attacker (core (commitCode (core (foldCode (b, p)))))) =
      core (hardenCode (core (foldCode (b, p)))))

theorem final_packet_probability_payoff
    (D : FiniteDistribution P) (b : A)
    (attacker : A → Program (A × P) A A A) :
    finalPacketSuccessProbability D b attacker =
      average D (fun p => uniformAverage (fun core =>
        finalPacketPayoff core b attacker p)) := by
  rfl

noncomputable def prefixOracleSuccessProbability
    (sources : (R → A) → FiniteDistribution P)
    (preAcc : (R → A) → A)
    (attacker : (R → A) → A → Program (A × P) A A A) : ℚ :=
  uniformAverage (fun H : Sum R (HashDomain (A × P) A) → A =>
    average (sources (fun r => H (Sum.inl r))) (fun p =>
      finalPacketPayoff (fun z => H (Sum.inr z))
        (preAcc (fun r => H (Sum.inl r)))
        (attacker (fun r => H (Sum.inl r))) p))

theorem prefix_oracle_eq_conditioned
    (sources : (R → A) → FiniteDistribution P)
    (preAcc : (R → A) → A)
    (attacker : (R → A) → A → Program (A × P) A A A) :
    prefixOracleSuccessProbability sources preAcc attacker =
      uniformAverage (fun B : R → A =>
        finalPacketSuccessProbability (sources B) (preAcc B) (attacker B)) := by
  unfold prefixOracleSuccessProbability
  calc
    _ = uniformAverage (fun B : R → A =>
        uniformAverage (fun core : HashDomain (A × P) A → A =>
          average (sources B) (fun p =>
            finalPacketPayoff core (preAcc B) (attacker B) p))) :=
      uniform_two_slices _
    _ = _ := by
      apply uniformAverage_congr
      intro B
      exact (average_uniformAverage_commute (sources B)
        (fun p core => finalPacketPayoff core (preAcc B) (attacker B) p)).symm

theorem prefix_oracle_eq_initial_view
    (sources : (R → A) → FiniteDistribution P)
    (preAcc : (R → A) → A)
    (attacker : (R → A) → A → Program (A × P) A A A) :
    prefixOracleSuccessProbability sources preAcc attacker =
      finalPacketInitialViewProbability (uniform (R → A))
        sources preAcc attacker := by
  rw [prefix_oracle_eq_conditioned]
  exact uniformAverage_eq_average_uniform _

theorem prefix_oracle_reconstruction_bound
    (sources : (R → A) → FiniteDistribution P)
    (preAcc : (R → A) → A) (pmax : (R → A) → ℚ)
    (hmax : ∀ B p, (sources B).weight p ≤ pmax B)
    (hpmax : ∀ B, 0 ≤ pmax B)
    (attacker : (R → A) → A → Program (A × P) A A A)
    (qFold qInternal : ℕ)
    (hbudget : ∀ B c, WithinBudget (attacker B c) qFold qInternal) :
    prefixOracleSuccessProbability sources preAcc attacker ≤
      (qFold : ℚ) * uniformAverage pmax +
        ((qInternal : ℚ) + 1) / (Fintype.card A : ℚ) := by
  rw [prefix_oracle_eq_initial_view]
  have hb := final_packet_view_reconstruction_bound (uniform (R → A))
    sources preAcc pmax hmax hpmax attacker qFold qInternal hbudget
  simpa only [← uniformAverage_eq_average_uniform] using hb

theorem prefix_oracle_conditional_entropy_bound
    (sources : (R → A) → FiniteDistribution P)
    (preAcc : (R → A) → A) (pmax : (R → A) → ℚ)
    (hmax : ∀ B p, (sources B).weight p ≤ pmax B)
    (hpmax : ∀ B, 0 ≤ pmax B) (gamma lambda : ℕ)
    (hEntropy : uniformAverage pmax ≤ 1 / (2 : ℚ) ^ gamma)
    (hAcc : Fintype.card A = 2 ^ lambda)
    (attacker : (R → A) → A → Program (A × P) A A A)
    (qFold qInternal : ℕ)
    (hbudget : ∀ B c, WithinBudget (attacker B c) qFold qInternal) :
    prefixOracleSuccessProbability sources preAcc attacker ≤
      min 1 ((qFold : ℚ) / (2 : ℚ) ^ gamma +
        ((qInternal : ℚ) + 1) / (2 : ℚ) ^ lambda) := by
  rw [prefix_oracle_eq_initial_view]
  have hent : average (uniform (R → A)) pmax ≤ 1 / (2 : ℚ) ^ gamma := by
    rw [← uniformAverage_eq_average_uniform]
    exact hEntropy
  exact final_packet_conditional_entropy_bound (uniform (R → A))
    sources preAcc pmax hmax hpmax gamma lambda hent hAcc
    attacker qFold qInternal hbudget

theorem disjoint_prefix_fold_entropy_bound
    (sources : ((A × P) → A) → FiniteDistribution P)
    (initial : A) (before : List P) (pmax : ((A × P) → A) → ℚ)
    (hmax : ∀ B p, (sources B).weight p ≤ pmax B)
    (hpmax : ∀ B, 0 ≤ pmax B) (gamma lambda : ℕ)
    (hEntropy : uniformAverage pmax ≤ 1 / (2 : ℚ) ^ gamma)
    (hAcc : Fintype.card A = 2 ^ lambda)
    (attacker : ((A × P) → A) → A → Program (A × P) A A A)
    (qFold qInternal : ℕ)
    (hbudget : ∀ B c, WithinBudget (attacker B c) qFold qInternal) :
    prefixOracleSuccessProbability sources
        (fun B => PQRPhase2GFold.fold B initial before) attacker ≤
      min 1 ((qFold : ℚ) / (2 : ℚ) ^ gamma +
        ((qInternal : ℚ) + 1) / (2 : ℚ) ^ lambda) := by
  exact prefix_oracle_conditional_entropy_bound sources
    (fun B => PQRPhase2GFold.fold B initial before) pmax
    hmax hpmax gamma lambda hEntropy hAcc attacker qFold qInternal hbudget

end PQRPhase2G

namespace PQRPhase2G

open PQRPhase2FProbability PQRPhase2FPlanting PQRPhase2FAveraging

open PQRPhase2FGame PQRPhase2F
abbrev OtherPacket (Seq Payload : Type) (targetSeq : Seq) :=
  {p : Seq × Payload // p.1 ≠ targetSeq}

def joinSequenceInput {A Seq Payload : Type} (targetSeq : Seq) :
    Sum (A × OtherPacket Seq Payload targetSeq) (A × Payload) →
      A × (Seq × Payload)
  | Sum.inl z => (z.1, z.2.1)
  | Sum.inr z => (z.1, (targetSeq, z.2))

def splitSequenceInput {A Seq Payload : Type} [DecidableEq Seq]
    (targetSeq : Seq) (z : A × (Seq × Payload)) :
    Sum (A × OtherPacket Seq Payload targetSeq) (A × Payload) :=
  if h : z.2.1 = targetSeq then Sum.inr (z.1, z.2.2)
  else Sum.inl (z.1, ⟨z.2, h⟩)

theorem split_join_sequence_input {A Seq Payload : Type} [DecidableEq Seq]
    (targetSeq : Seq)
    (z : Sum (A × OtherPacket Seq Payload targetSeq) (A × Payload)) :
    splitSequenceInput targetSeq (joinSequenceInput targetSeq z) = z := by
  cases z with
  | inl z =>
      rcases z with ⟨a, ⟨⟨s, p⟩, hs⟩⟩
      change s ≠ targetSeq at hs
      simp [splitSequenceInput, joinSequenceInput, hs]
  | inr z =>
      rcases z with ⟨a, p⟩
      simp [splitSequenceInput, joinSequenceInput]

theorem join_split_sequence_input {A Seq Payload : Type} [DecidableEq Seq]
    (targetSeq : Seq) (z : A × (Seq × Payload)) :
    joinSequenceInput targetSeq (splitSequenceInput targetSeq z) = z := by
  rcases z with ⟨a, ⟨s, p⟩⟩
  by_cases hs : s = targetSeq
  · subst s
    simp [splitSequenceInput, joinSequenceInput]
  · simp [splitSequenceInput, joinSequenceInput, hs]

def sequenceInputEquiv {A Seq Payload : Type} [DecidableEq Seq]
    (targetSeq : Seq) :
    Sum (A × OtherPacket Seq Payload targetSeq) (A × Payload) ≃
      A × (Seq × Payload) where
  toFun := joinSequenceInput targetSeq
  invFun := splitSequenceInput targetSeq
  left_inv := split_join_sequence_input targetSeq
  right_inv := join_split_sequence_input targetSeq

def sequenceDomainEncode {A Seq Payload : Type} (targetSeq : Seq) :
    Sum (A × OtherPacket Seq Payload targetSeq)
        (HashDomain (A × Payload) A) →
      HashDomain (A × (Seq × Payload)) A
  | Sum.inl z => Sum.inl (z.1, z.2.1)
  | Sum.inr (Sum.inl z) => Sum.inl (z.1, (targetSeq, z.2))
  | Sum.inr (Sum.inr z) => Sum.inr z

def sequenceDomainDecode {A Seq Payload : Type} [DecidableEq Seq]
    (targetSeq : Seq) : HashDomain (A × (Seq × Payload)) A →
      Sum (A × OtherPacket Seq Payload targetSeq) (HashDomain (A × Payload) A)
  | Sum.inl z =>
      if h : z.2.1 = targetSeq then Sum.inr (Sum.inl (z.1, z.2.2))
      else Sum.inl (z.1, ⟨z.2, h⟩)
  | Sum.inr z => Sum.inr (Sum.inr z)

theorem decode_encode_sequence_domain
    {A Seq Payload : Type} [DecidableEq Seq] (targetSeq : Seq)
    (z : Sum (A × OtherPacket Seq Payload targetSeq) (HashDomain (A × Payload) A)) :
    sequenceDomainDecode targetSeq (sequenceDomainEncode targetSeq z) = z := by
  cases z with
  | inl z =>
      rcases z with ⟨a, ⟨⟨s, p⟩, hs⟩⟩
      change s ≠ targetSeq at hs
      simp [sequenceDomainDecode, sequenceDomainEncode, hs]
  | inr z =>
      cases z with
      | inl z =>
          rcases z with ⟨a, p⟩
          simp [sequenceDomainDecode, sequenceDomainEncode]
      | inr z => rfl

theorem encode_decode_sequence_domain
    {A Seq Payload : Type} [DecidableEq Seq] (targetSeq : Seq)
    (z : HashDomain (A × (Seq × Payload)) A) :
    sequenceDomainEncode targetSeq (sequenceDomainDecode targetSeq z) = z := by
  cases z with
  | inl z =>
      rcases z with ⟨a, ⟨s, p⟩⟩
      by_cases hs : s = targetSeq
      · subst s
        simp [sequenceDomainDecode, sequenceDomainEncode]
      · simp [sequenceDomainDecode, sequenceDomainEncode, hs]
  | inr z => rfl

def sequenceDomainEquiv {A Seq Payload : Type} [DecidableEq Seq]
    (targetSeq : Seq) :
    Sum (A × OtherPacket Seq Payload targetSeq) (HashDomain (A × Payload) A) ≃
      HashDomain (A × (Seq × Payload)) A where
  toFun := sequenceDomainEncode targetSeq
  invFun := sequenceDomainDecode targetSeq
  left_inv := decode_encode_sequence_domain targetSeq
  right_inv := encode_decode_sequence_domain targetSeq

theorem sequence_inputs_disjoint {A Seq Payload : Type}
    (targetSeq : Seq) (earlier : A × OtherPacket Seq Payload targetSeq)
    (lastInput : A × Payload) :
    (earlier.1, earlier.2.1) ≠ (lastInput.1, (targetSeq, lastInput.2)) := by
  intro h
  exact earlier.2.2 (congrArg (fun z : A × (Seq × Payload) => z.2.1) h)

def restrictOtherPacket {A Seq Payload : Type} (targetSeq : Seq)
    (F : A × (Seq × Payload) → A) :
    A × OtherPacket Seq Payload targetSeq → A :=
  fun z => F (z.1, z.2.1)

theorem fold_other_packet_map {A Seq Payload : Type} (targetSeq : Seq)
    (F : A × (Seq × Payload) → A) (initial : A)
    (before : List (OtherPacket Seq Payload targetSeq)) :
    PQRPhase2GFold.fold F initial (before.map Subtype.val) =
      PQRPhase2GFold.fold (restrictOtherPacket targetSeq F) initial before := by
  induction before generalizing initial with
  | nil => rfl
  | cons p _ps ih =>
      exact ih (F (initial, p.1))

theorem sequence_epoch_final_fold {A Seq Payload : Type} (targetSeq : Seq)
    (F : A × (Seq × Payload) → A) (initial : A)
    (before : List (OtherPacket Seq Payload targetSeq)) (missing : Payload) :
    PQRPhase2GFold.fold F initial
        (before.map Subtype.val ++ [(targetSeq, missing)]) =
      F (PQRPhase2GFold.fold (restrictOtherPacket targetSeq F) initial before,
        (targetSeq, missing)) := by
  rw [PQRPhase2GFold.final_packet_decomposition, fold_other_packet_map]

variable {A Seq Payload : Type}

variable [Fintype A] [Fintype Seq] [Fintype Payload]

variable [DecidableEq A] [DecidableEq Seq] [DecidableEq Payload] [Nonempty A]

theorem uniform_sequence_partition (targetSeq : Seq)
    (payoff :
      (Sum (A × OtherPacket Seq Payload targetSeq) (HashDomain (A × Payload) A) → A)
        → ℚ) :
    uniformAverage (fun H : HashDomain (A × (Seq × Payload)) A → A =>
      payoff (fun z => H (sequenceDomainEncode targetSeq z))) =
      uniformAverage payoff := by
  exact uniform_encoding_reindex (sequenceDomainEquiv targetSeq) payoff

def sequenceOtherTable (targetSeq : Seq)
    (H : HashDomain (A × (Seq × Payload)) A → A) :
    A × OtherPacket Seq Payload targetSeq → A :=
  restrictOtherPacket targetSeq (fun z => H (foldCode z))

def sequenceCoreTable (targetSeq : Seq)
    (H : HashDomain (A × (Seq × Payload)) A → A) :
    HashDomain (A × Payload) A → A :=
  fun z => H (sequenceDomainEncode targetSeq (Sum.inr z))

noncomputable def sequenceOracleSuccessProbability (targetSeq : Seq)
    (sources : (A × OtherPacket Seq Payload targetSeq → A) → FiniteDistribution Payload)
    (initial : A) (before : List (OtherPacket Seq Payload targetSeq))
    (attacker : (A × OtherPacket Seq Payload targetSeq → A) →
      A → Program (A × Payload) A A A) : ℚ :=
  uniformAverage (fun H : HashDomain (A × (Seq × Payload)) A → A =>
    average (sources (sequenceOtherTable targetSeq H)) (fun p =>
      finalPacketPayoff (sequenceCoreTable targetSeq H)
        (PQRPhase2GFold.fold (fun z => H (foldCode z)) initial
          (before.map Subtype.val))
        (attacker (sequenceOtherTable targetSeq H)) p))

theorem sequence_oracle_eq_prefix_experiment (targetSeq : Seq)
    (sources : (A × OtherPacket Seq Payload targetSeq → A) → FiniteDistribution Payload)
    (initial : A) (before : List (OtherPacket Seq Payload targetSeq))
    (attacker : (A × OtherPacket Seq Payload targetSeq → A) →
      A → Program (A × Payload) A A A) :
    sequenceOracleSuccessProbability targetSeq sources initial before attacker =
      prefixOracleSuccessProbability sources
        (fun B => PQRPhase2GFold.fold B initial before) attacker := by
  have he :
      uniformAverage (fun H : HashDomain (A × (Seq × Payload)) A → A =>
        average (sources (sequenceOtherTable targetSeq H)) (fun p =>
          finalPacketPayoff (sequenceCoreTable targetSeq H)
            (PQRPhase2GFold.fold (sequenceOtherTable targetSeq H) initial before)
            (attacker (sequenceOtherTable targetSeq H)) p)) =
      prefixOracleSuccessProbability sources
        (fun B => PQRPhase2GFold.fold B initial before) attacker := by
    exact uniform_sequence_partition (A := A) (Payload := Payload) targetSeq
      (fun K => average (sources (fun z => K (Sum.inl z))) (fun p =>
        finalPacketPayoff (fun z => K (Sum.inr z))
          (PQRPhase2GFold.fold (fun z => K (Sum.inl z)) initial before)
          (attacker (fun z => K (Sum.inl z))) p))
  calc
    _ = uniformAverage (fun H : HashDomain (A × (Seq × Payload)) A → A =>
        average (sources (sequenceOtherTable targetSeq H)) (fun p =>
          finalPacketPayoff (sequenceCoreTable targetSeq H)
            (PQRPhase2GFold.fold (sequenceOtherTable targetSeq H) initial before)
            (attacker (sequenceOtherTable targetSeq H)) p)) := by
      apply uniformAverage_congr
      intro H
      rw [fold_other_packet_map]
      rfl
    _ = _ := he

theorem sequence_oracle_conditional_entropy_bound (targetSeq : Seq)
    (sources : (A × OtherPacket Seq Payload targetSeq → A) → FiniteDistribution Payload)
    (initial : A) (before : List (OtherPacket Seq Payload targetSeq))
    (pmax : (A × OtherPacket Seq Payload targetSeq → A) → ℚ)
    (hmax : ∀ B p, (sources B).weight p ≤ pmax B)
    (hpmax : ∀ B, 0 ≤ pmax B) (gamma lambda : ℕ)
    (hEntropy : uniformAverage pmax ≤ 1 / (2 : ℚ) ^ gamma)
    (hAcc : Fintype.card A = 2 ^ lambda)
    (attacker : (A × OtherPacket Seq Payload targetSeq → A) →
      A → Program (A × Payload) A A A)
    (qFold qInternal : ℕ)
    (hbudget : ∀ B c, WithinBudget (attacker B c) qFold qInternal) :
    sequenceOracleSuccessProbability targetSeq sources initial before attacker ≤
      min 1 ((qFold : ℚ) / (2 : ℚ) ^ gamma +
        ((qInternal : ℚ) + 1) / (2 : ℚ) ^ lambda) := by
  rw [sequence_oracle_eq_prefix_experiment]
  exact prefix_oracle_conditional_entropy_bound sources
    (fun B => PQRPhase2GFold.fold B initial before) pmax
    hmax hpmax gamma lambda hEntropy hAcc attacker qFold qInternal hbudget

end PQRPhase2G

namespace PQRPhase2GCounterexample
abbrev BoolTable := Bool × Bool

def applyTable (t : BoolTable) (x : Bool) : Bool :=
  if x then t.2 else t.1

def boolFunctions : Finset BoolTable := Finset.univ

def boolFunctionPairs : Finset (BoolTable × BoolTable) :=
  Finset.univ

def composedCollisionPairs : Finset (BoolTable × BoolTable) :=
  boolFunctionPairs.filter (fun fg =>
    applyTable fg.2 (applyTable fg.1 false) =
      applyTable fg.2 (applyTable fg.1 true))

def directCollisionFunctions : Finset BoolTable :=
  boolFunctions.filter (fun f => applyTable f false = applyTable f true)

theorem bool_function_count : boolFunctions.card = 4 := by decide

theorem bool_function_pair_count : boolFunctionPairs.card = 16 := by decide

theorem composed_collision_count : composedCollisionPairs.card = 12 := by decide

theorem direct_collision_count : directCollisionFunctions.card = 2 := by decide

theorem composed_collision_probability :
    (composedCollisionPairs.card : ℚ) / boolFunctionPairs.card = 3 / 4 := by
  rw [composed_collision_count, bool_function_pair_count]
  norm_num

theorem direct_collision_probability :
    (directCollisionFunctions.card : ℚ) / boolFunctions.card = 1 / 2 := by
  rw [direct_collision_count, bool_function_count]
  norm_num

theorem composition_not_uniform :
    (composedCollisionPairs.card : ℚ) / boolFunctionPairs.card ≠
      (directCollisionFunctions.card : ℚ) / boolFunctions.card := by
  rw [composed_collision_probability, direct_collision_probability]
  norm_num

end PQRPhase2GCounterexample

namespace PQRPhase2GLengthCounterexample

open PQRPhase2GFold

def flipStep (q : Bool × Unit) : Bool := !q.1

theorem flipStep_injective : Function.Injective flipStep := by
  intro x y heq
  rcases x with ⟨xb, xu⟩
  rcases y with ⟨yb, yu⟩
  cases xu
  cases yu
  cases xb <;> cases yb <;> simp [flipStep] at heq ⊢

theorem flipStep_has_no_collision :
    ¬ ∃ u v : Bool × Unit, u ≠ v ∧ flipStep u = flipStep v := by
  rintro ⟨u, v, hne, heq⟩
  exact hne (flipStep_injective heq)

theorem empty_and_two_packets_same_fold :
    fold flipStep false [] = fold flipStep false [(), ()] := by
  rfl

theorem unequal_length_counterexample :
    ∃ (H : Bool × Unit → Bool) (left right : List Unit),
      Function.Injective H ∧ left ≠ right ∧ left.length ≠ right.length ∧
        fold H false left = fold H false right := by
  exact ⟨flipStep, [], [(), ()], flipStep_injective,
    by decide, by decide, empty_and_two_packets_same_fold⟩

end PQRPhase2GLengthCounterexample

/- Suffix planting and adaptive reconstruction bound -/

namespace PQRPhase2H

open PQRPhase2FProbability PQRPhase2FPlanting PQRPhase2FAveraging

open PQRPhase2FGame PQRPhase2F

variable {X A C S : Type} [DecidableEq X] [DecidableEq A]

def suffixPlant (T : A → A) (x : X) :
    TripleSample X A C S → TripleSample X A C S
  | (f, g, u, a, c, s) =>
      (overwrite f x a, overwrite g (T a) c, overwrite u (T a) s,
       f x, g (T a), u (T a))

def suffixUnplant (T : A → A) (x : X) :
    TripleSample X A C S → TripleSample X A C S
  | (f, g, u, oldA, oldC, oldS) =>
      let a := f x
      (overwrite f x oldA, overwrite g (T a) oldC,
       overwrite u (T a) oldS, a, g (T a), u (T a))

theorem suffixUnplant_plant (T : A → A) (x : X)
    (p : TripleSample X A C S) :
    suffixUnplant T x (suffixPlant T x p) = p := by
  rcases p with ⟨f, g, u, a, c, s⟩
  simp [suffixPlant, suffixUnplant, overwrite_restore]

theorem suffixPlant_unplant (T : A → A) (x : X)
    (p : TripleSample X A C S) :
    suffixPlant T x (suffixUnplant T x p) = p := by
  rcases p with ⟨f, g, u, oldA, oldC, oldS⟩
  simp [suffixPlant, suffixUnplant, overwrite_restore]

def suffixPlantingEquiv (T : A → A) (x : X) :
    TripleSample X A C S ≃ TripleSample X A C S where
  toFun := suffixPlant T x
  invFun := suffixUnplant T x
  left_inv := suffixUnplant_plant T x
  right_inv := suffixPlant_unplant T x

theorem suffix_planting_joint_average
    [Fintype X] [Fintype A] [Fintype C] [Fintype S]
    (T : A → A) (x : X) (payoff : TripleSample X A C S → ℚ) :
    uniformAverage (fun p => payoff (suffixPlant T x p)) =
      uniformAverage payoff := by
  exact uniformAverage_equiv (suffixPlantingEquiv T x) payoff

theorem suffix_planting_payoff_average
    [Fintype X] [Fintype A] [Fintype C] [Fintype S]
    [Nonempty A] [Nonempty C] [Nonempty S]
    (T : A → A) (x : X)
    (payoff : (X → A) → (A → C) → (A → S) → A → C → S → ℚ) :
    uniformAverage (fun f =>
      uniformAverage (fun g =>
      uniformAverage (fun u =>
      uniformAverage (fun a =>
      uniformAverage (fun c =>
      uniformAverage (fun s =>
        payoff (overwrite f x a) (overwrite g (T a) c)
          (overwrite u (T a) s) a c s)))))) =
    uniformAverage (fun f =>
      uniformAverage (fun g =>
      uniformAverage (fun u =>
        payoff f g u (f x) (g (T (f x))) (u (T (f x)))))) := by
  classical
  let Q : TripleSample X A C S → ℚ := fun p =>
    payoff p.1 p.2.1 p.2.2.1 (p.1 x)
      (p.2.1 (T (p.1 x))) (p.2.2.1 (T (p.1 x)))
  have hp := suffix_planting_joint_average T x Q
  simpa only [Q, TripleSample, uniformAverage_prod, suffixPlant,
    overwrite_at, uniformAverage_const] using hp

def suffixPlantedOracle (T : A → A)
    (f : X → A) (g : A → C) (u : A → S)
    (x : X) (a : A) (c : C) (s : S) : Query X A → Reply A C S :=
  oracle (overwrite f x a) (overwrite g (T a) c) (overwrite u (T a) s)

theorem suffix_execution_agrees_until_hit
    (T : A → A) (p : Program X A C S)
    (f : X → A) (g : A → C) (u : A → S)
    (x : X) (a : A) (c : C) (s : S)
    (hx : x ∉ gapInputs (trace (oracle f g u) p))
    (ha : T a ∉ internalInputs (trace (oracle f g u) p)) :
    run (suffixPlantedOracle T f g u x a c s) p = run (oracle f g u) p := by
  apply run_eq_of_agree_on_trace
  intro q hq
  cases q with
  | fold y =>
      have hy : y ≠ x := by
        intro heq
        subst y
        exact hx ((gapInputs_mem x _).2 hq)
      simp only [suffixPlantedOracle, oracle, overwrite, if_neg hy]
  | commit b =>
      have hb : b ≠ T a := by
        intro heq
        subst b
        exact ha ((internalInputs_mem (T a) _).2 (Or.inl hq))
      simp only [suffixPlantedOracle, oracle, overwrite, if_neg hb]
  | harden b =>
      have hb : b ≠ T a := by
        intro heq
        subst b
        exact ha ((internalInputs_mem (T a) _).2 (Or.inr hq))
      simp only [suffixPlantedOracle, oracle, overwrite, if_neg hb]

theorem suffix_success_coverage
    (T : A → A) (p : Program X A C S)
    (f : X → A) (g : A → C) (u : A → S)
    (x : X) (a : A) (c : C) (s : S)
    (hs : run (suffixPlantedOracle T f g u x a c s) p = s) :
    x ∈ gapInputs (trace (oracle f g u) p) ∨
    T a ∈ internalInputs (trace (oracle f g u) p) ∨
    run (oracle f g u) p = s := by
  classical
  by_cases hx : x ∈ gapInputs (trace (oracle f g u) p)
  · exact Or.inl hx
  · by_cases ha : T a ∈ internalInputs (trace (oracle f g u) p)
    · exact Or.inr (Or.inl ha)
    · exact Or.inr (Or.inr
        ((suffix_execution_agrees_until_hit T p f g u x a c s hx ha).symm.trans hs))

variable [Fintype A] [Nonempty A]

noncomputable def suffixPointMass (T : A → A) (b : A) : ℚ :=
  average (uniform A) (fun a => indicator (b = T a))

theorem suffix_point_nonnegative (T : A → A) (b : A) :
    0 ≤ suffixPointMass T b := by
  have h := average_mono (uniform A) (fun _ => 0)
    (fun a => indicator (b = T a)) (fun a => indicator_nonnegative _)
  simpa only [average_const, suffixPointMass] using h

theorem identity_suffix_point (b : A) :
    suffixPointMass (fun a : A => a) b = 1 / (Fintype.card A : ℚ) := by
  exact uniform_singleton b

theorem constant_suffix_point (b : A) :
    suffixPointMass (fun _ : A => b) b = 1 := by
  unfold suffixPointMass
  simp only [indicator, if_pos rfl]
  exact average_const (uniform A) 1

theorem suffix_list_bound (T : A → A) (mu : ℚ)
    (hmu : ∀ b, suffixPointMass T b ≤ mu) (bs : List A) :
    average (uniform A) (fun a => indicator (T a ∈ bs)) ≤
      (bs.length : ℚ) * mu := by
  classical
  induction bs with
  | nil => simp [average, indicator]
  | cons b bs ih =>
      calc
        average (uniform A) (fun a => indicator (T a ∈ b :: bs)) ≤
            average (uniform A) (fun a =>
              indicator (b = T a) + indicator (T a ∈ bs)) := by
          apply average_mono
          intro a
          simpa only [List.mem_cons, eq_comm] using
            indicator_or_le (b = T a) (T a ∈ bs)
        _ = suffixPointMass T b +
            average (uniform A) (fun a => indicator (T a ∈ bs)) := by
          rw [average_add]
          rfl
        _ ≤ mu + (bs.length : ℚ) * mu := add_le_add (hmu b) ih
        _ = ((b :: bs).length : ℚ) * mu := by
          simp only [List.length_cons, Nat.cast_succ]
          ring

variable [Fintype X] [Fintype C] [Fintype S]

variable [Nonempty C] [Nonempty S]

theorem suffix_covered_success_bound
    (D : FiniteDistribution X) (pmax mu : ℚ)
    (hmax : ∀ x, D.weight x ≤ pmax)
    (T : A → A) (hmu : ∀ b, suffixPointMass T b ≤ mu)
    (lx : List X) (la : List A) (out : S) (E : X → A → S → Prop)
    (hcover : ∀ x a s, E x a s → x ∈ lx ∨ T a ∈ la ∨ out = s) :
    eventMass D E ≤ (lx.length : ℚ) * pmax +
      (la.length : ℚ) * mu + 1 / (Fintype.card S : ℚ) := by
  have hpoint : ∀ x a s, indicator (E x a s) ≤
      indicator (x ∈ lx) + indicator (T a ∈ la) + indicator (out = s) := by
    intro x a s
    calc
      indicator (E x a s) ≤ indicator (x ∈ lx ∨ T a ∈ la ∨ out = s) :=
        indicator_mono _ _ (hcover x a s)
      _ ≤ indicator (x ∈ lx) + indicator (T a ∈ la ∨ out = s) := indicator_or_le _ _
      _ ≤ indicator (x ∈ lx) + (indicator (T a ∈ la) + indicator (out = s)) :=
        add_le_add_left (indicator_or_le _ _) _
      _ = indicator (x ∈ lx) + indicator (T a ∈ la) + indicator (out = s) := by ring
  calc
    eventMass D E ≤ productAverage D
        (fun x a s => indicator (x ∈ lx) + indicator (T a ∈ la) + indicator (out = s)) :=
      productAverage_mono D _ _ hpoint
    _ = average D (fun x => indicator (x ∈ lx)) +
        average (uniform A) (fun a => indicator (T a ∈ la)) +
        average (uniform S) (fun s => indicator (out = s)) := by
      rw [productAverage_add, productAverage_add]
      rw [productAverage_source, productAverage_accumulator, productAverage_state]
    _ ≤ (lx.length : ℚ) * pmax +
        (la.length : ℚ) * mu + 1 / (Fintype.card S : ℚ) :=
      add_le_add (add_le_add (average_list_bound D pmax hmax lx)
        (suffix_list_bound T mu hmu la)) (le_of_eq (uniform_singleton out))

noncomputable def suffixPlantedSuccessProbability
    (D : FiniteDistribution X) (T : A → A)
    (attacker : C → Program X A C S)
    (f : X → A) (g : A → C) (u : A → S) (c : C) : ℚ :=
  eventMass D (fun x a s =>
    run (suffixPlantedOracle T f g u x a c s) (attacker c) = s)

theorem suffix_planted_success_bound
    (D : FiniteDistribution X) (pmax mu : ℚ)
    (hmax : ∀ x, D.weight x ≤ pmax) (hpmax : 0 ≤ pmax)
    (T : A → A) (hmu : ∀ b, suffixPointMass T b ≤ mu) (hmu0 : 0 ≤ mu)
    (attacker : C → Program X A C S) (qGap qInternal : ℕ)
    (hbudget : ∀ c, WithinBudget (attacker c) qGap qInternal)
    (f : X → A) (g : A → C) (u : A → S) (c : C) :
    suffixPlantedSuccessProbability D T attacker f g u c ≤
      (qGap : ℚ) * pmax + (qInternal : ℚ) * mu +
        1 / (Fintype.card S : ℚ) := by
  have hc := suffix_covered_success_bound D pmax mu hmax T hmu
    (gapInputs (trace (oracle f g u) (attacker c)))
    (internalInputs (trace (oracle f g u) (attacker c)))
    (run (oracle f g u) (attacker c))
    (fun x a s => run (suffixPlantedOracle T f g u x a c s) (attacker c) = s)
    (fun x a s hs => suffix_success_coverage T (attacker c) f g u x a c s hs)
  obtain ⟨hbGap, hbInternal⟩ := hbudget c (oracle f g u)
  have hx : ((gapInputs (trace (oracle f g u) (attacker c))).length : ℚ) ≤
      (qGap : ℚ) := by exact_mod_cast hbGap
  have ha : ((internalInputs (trace (oracle f g u) (attacker c))).length : ℚ) ≤
      (qInternal : ℚ) := by exact_mod_cast hbInternal
  apply le_trans hc
  apply add_le_add_right
  exact add_le_add (mul_le_mul_of_nonneg_right hx hpmax)
    (mul_le_mul_of_nonneg_right ha hmu0)

noncomputable def suffixSuccessProbability
    (D : FiniteDistribution X) (T : A → A)
    (attacker : C → Program X A C S) : ℚ :=
  average D (fun x =>
    uniformAverage (fun f : X → A =>
    uniformAverage (fun g : A → C =>
    uniformAverage (fun u : A → S =>
      indicator (run (oracle f g u) (attacker (g (T (f x)))) = u (T (f x)))))))

noncomputable def suffixAveragedPlantedSuccessProbability
    (D : FiniteDistribution X) (T : A → A)
    (attacker : C → Program X A C S) : ℚ :=
  uniformAverage (fun f : X → A =>
    uniformAverage (fun g : A → C =>
    uniformAverage (fun u : A → S =>
    uniformAverage (fun c : C =>
      suffixPlantedSuccessProbability D T attacker f g u c))))

theorem suffix_ordinary_eq_planted
    (D : FiniteDistribution X) (T : A → A)
    (attacker : C → Program X A C S) :
    suffixSuccessProbability D T attacker =
      suffixAveragedPlantedSuccessProbability D T attacker := by
  calc
    _ = average D (fun x =>
        uniformAverage (fun f =>
        uniformAverage (fun g =>
        uniformAverage (fun u =>
        uniformAverage (fun a =>
        uniformAverage (fun c =>
        uniformAverage (fun s =>
          indicator (run (oracle (overwrite f x a) (overwrite g (T a) c)
            (overwrite u (T a) s)) (attacker c) = s)))))))) := by
      apply average_congr
      intro x
      exact (suffix_planting_payoff_average T x
        (fun f g u _ c s => indicator (run (oracle f g u) (attacker c) = s))).symm
    _ = _ := reorder_source_tables_tag D
      (fun x f g u a c s =>
        indicator (run (oracle (overwrite f x a) (overwrite g (T a) c)
          (overwrite u (T a) s)) (attacker c) = s))

theorem suffix_probability_le_one
    (D : FiniteDistribution X) (T : A → A)
    (attacker : C → Program X A C S) :
    suffixSuccessProbability D T attacker ≤ 1 := by
  calc
    suffixSuccessProbability D T attacker ≤ average D (fun _ => 1) := by
      apply average_mono
      intro x
      apply uniformAverage_le_const
      intro f
      apply uniformAverage_le_const
      intro g
      apply uniformAverage_le_const
      intro u
      exact indicator_le_one _
    _ = 1 := average_const D 1

theorem suffix_reconstruction_bound
    (D : FiniteDistribution X) (pmax mu : ℚ)
    (hmax : ∀ x, D.weight x ≤ pmax) (hpmax : 0 ≤ pmax)
    (T : A → A) (hmu : ∀ b, suffixPointMass T b ≤ mu) (hmu0 : 0 ≤ mu)
    (attacker : C → Program X A C S) (qGap qInternal : ℕ)
    (hbudget : ∀ c, WithinBudget (attacker c) qGap qInternal) :
    suffixSuccessProbability D T attacker ≤
      (qGap : ℚ) * pmax + (qInternal : ℚ) * mu + 1 / (Fintype.card S : ℚ) := by
  rw [suffix_ordinary_eq_planted]
  unfold suffixAveragedPlantedSuccessProbability
  apply uniformAverage_le_const
  intro f
  apply uniformAverage_le_const
  intro g
  apply uniformAverage_le_const
  intro u
  apply uniformAverage_le_const
  intro c
  exact suffix_planted_success_bound D pmax mu hmax hpmax T hmu hmu0
    attacker qGap qInternal hbudget f g u c

theorem suffix_reconstruction_bound_capped
    (D : FiniteDistribution X) (pmax mu : ℚ)
    (hmax : ∀ x, D.weight x ≤ pmax) (hpmax : 0 ≤ pmax)
    (T : A → A) (hmu : ∀ b, suffixPointMass T b ≤ mu) (hmu0 : 0 ≤ mu)
    (attacker : C → Program X A C S) (qGap qInternal : ℕ)
    (hbudget : ∀ c, WithinBudget (attacker c) qGap qInternal) :
    suffixSuccessProbability D T attacker ≤
      min 1 ((qGap : ℚ) * pmax + (qInternal : ℚ) * mu +
        1 / (Fintype.card S : ℚ)) := by
  exact le_min (suffix_probability_le_one D T attacker)
    (suffix_reconstruction_bound D pmax mu hmax hpmax T hmu hmu0
      attacker qGap qInternal hbudget)

end PQRPhase2H

/- Conditional sources and suffix fiber bounds -/

namespace PQRPhase2H

open PQRPhase2FProbability PQRPhase2FPlanting PQRPhase2FAveraging

open PQRPhase2FGame PQRPhase2F

theorem suffix_point_eq_fiber {A : Type} [Fintype A] [Nonempty A] [DecidableEq A]
    (T : A → A) (b : A) :
    suffixPointMass T b =
      ((Finset.univ.filter (fun a => b = T a)).card : ℚ) /
        (Fintype.card A : ℚ) := by
  classical
  calc
    suffixPointMass T b =
        Finset.sum (Finset.univ.filter (fun a => b = T a))
          (fun _ => 1 / (Fintype.card A : ℚ)) := by
      rw [Finset.sum_filter]
      unfold suffixPointMass average uniform indicator
      apply Finset.sum_congr rfl
      intro a _ha
      by_cases h : b = T a <;> simp [h]
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul, mul_one_div]

theorem suffix_point_bound_of_fiber {A : Type} [Fintype A] [Nonempty A] [DecidableEq A]
    (T : A → A) (m : ℕ)
    (h : ∀ b, (Finset.univ.filter (fun a => b = T a)).card ≤ m) :
    ∀ b, suffixPointMass T b ≤ (m : ℚ) / (Fintype.card A : ℚ) := by
  classical
  intro b
  rw [suffix_point_eq_fiber]
  have hc : ((Finset.univ.filter (fun a => b = T a)).card : ℚ) ≤ (m : ℚ) := by
    exact_mod_cast h b
  have hn : 0 ≤ (Fintype.card A : ℚ)⁻¹ :=
    inv_nonneg.mpr (Nat.cast_nonneg _)
  simpa only [div_eq_mul_inv] using mul_le_mul_of_nonneg_right hc hn

variable {X A C S : Type}

variable [DecidableEq X] [DecidableEq A]

variable [Fintype X] [Fintype A] [Fintype C] [Fintype S]

variable [Nonempty A] [Nonempty C] [Nonempty S]

theorem suffix_fiber_reconstruction_bound
    (D : FiniteDistribution X) (pmax : ℚ)
    (hmax : ∀ x, D.weight x ≤ pmax) (hpmax : 0 ≤ pmax)
    (T : A → A) (m : ℕ)
    (hFiber : ∀ b, (Finset.univ.filter (fun a => b = T a)).card ≤ m)
    (attacker : C → Program X A C S) (qGap qInternal : ℕ)
    (hbudget : ∀ c, WithinBudget (attacker c) qGap qInternal) :
    suffixSuccessProbability D T attacker ≤
      min 1 ((qGap : ℚ) * pmax +
        (qInternal : ℚ) * ((m : ℚ) / (Fintype.card A : ℚ)) +
        1 / (Fintype.card S : ℚ)) := by
  exact suffix_reconstruction_bound_capped D pmax
    ((m : ℚ) / (Fintype.card A : ℚ)) hmax hpmax T
    (suffix_point_bound_of_fiber T m hFiber)
    (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    attacker qGap qInternal hbudget

noncomputable def suffixInitialViewProbability
    {Z : Type} [Fintype Z] (view : FiniteDistribution Z)
    (sources : Z → FiniteDistribution X) (suffixes : Z → A → A)
    (attacker : Z → C → Program X A C S) : ℚ :=
  average view (fun z => suffixSuccessProbability (sources z) (suffixes z) (attacker z))

theorem suffix_initial_view_bound
    {Z : Type} [Fintype Z] (view : FiniteDistribution Z)
    (sources : Z → FiniteDistribution X) (suffixes : Z → A → A)
    (pmax mu : Z → ℚ)
    (hmax : ∀ z x, (sources z).weight x ≤ pmax z)
    (hpmax : ∀ z, 0 ≤ pmax z)
    (hmu : ∀ z b, suffixPointMass (suffixes z) b ≤ mu z)
    (hmu0 : ∀ z, 0 ≤ mu z)
    (attacker : Z → C → Program X A C S) (qGap qInternal : ℕ)
    (hbudget : ∀ z c, WithinBudget (attacker z c) qGap qInternal) :
    suffixInitialViewProbability view sources suffixes attacker ≤
      (qGap : ℚ) * average view pmax +
        (qInternal : ℚ) * average view mu + 1 / (Fintype.card S : ℚ) := by
  calc
    suffixInitialViewProbability view sources suffixes attacker ≤
        average view (fun z => (qGap : ℚ) * pmax z +
          (qInternal : ℚ) * mu z + 1 / (Fintype.card S : ℚ)) := by
      apply average_mono
      intro z
      exact suffix_reconstruction_bound (sources z) (pmax z) (mu z)
        (hmax z) (hpmax z) (suffixes z) (hmu z) (hmu0 z)
        (attacker z) qGap qInternal (hbudget z)
    _ = _ := by
      rw [average_add, average_add, average_scale, average_scale, average_const]

theorem suffix_initial_view_le_one
    {Z : Type} [Fintype Z] (view : FiniteDistribution Z)
    (sources : Z → FiniteDistribution X) (suffixes : Z → A → A)
    (attacker : Z → C → Program X A C S) :
    suffixInitialViewProbability view sources suffixes attacker ≤ 1 := by
  calc
    suffixInitialViewProbability view sources suffixes attacker ≤
        average view (fun _ => 1) := by
      apply average_mono
      intro z
      exact suffix_probability_le_one (sources z) (suffixes z) (attacker z)
    _ = 1 := average_const view 1

theorem suffix_conditional_entropy_bound
    {Z : Type} [Fintype Z] (view : FiniteDistribution Z)
    (sources : Z → FiniteDistribution X) (suffixes : Z → A → A)
    (pmax mu : Z → ℚ)
    (hmax : ∀ z x, (sources z).weight x ≤ pmax z)
    (hpmax : ∀ z, 0 ≤ pmax z)
    (hmu : ∀ z b, suffixPointMass (suffixes z) b ≤ mu z)
    (hmu0 : ∀ z, 0 ≤ mu z) (gamma kappa : ℕ) (rho : ℚ)
    (hEntropy : average view pmax ≤ 1 / (2 : ℚ) ^ gamma)
    (hConcentration : average view mu ≤ rho)
    (hState : Fintype.card S = 2 ^ kappa)
    (attacker : Z → C → Program X A C S) (qGap qInternal : ℕ)
    (hbudget : ∀ z c, WithinBudget (attacker z c) qGap qInternal) :
    suffixInitialViewProbability view sources suffixes attacker ≤
      min 1 ((qGap : ℚ) / (2 : ℚ) ^ gamma +
        (qInternal : ℚ) * rho + 1 / (2 : ℚ) ^ kappa) := by
  apply le_min (suffix_initial_view_le_one view sources suffixes attacker)
  have hb := suffix_initial_view_bound view sources suffixes pmax mu hmax hpmax
    hmu hmu0 attacker qGap qInternal hbudget
  have he : (qGap : ℚ) * average view pmax ≤
      (qGap : ℚ) * (1 / (2 : ℚ) ^ gamma) :=
    mul_le_mul_of_nonneg_left hEntropy (Nat.cast_nonneg _)
  have hm : (qInternal : ℚ) * average view mu ≤ (qInternal : ℚ) * rho :=
    mul_le_mul_of_nonneg_left hConcentration (Nat.cast_nonneg _)
  have hall := le_trans hb (add_le_add_right (add_le_add he hm)
    (1 / (Fintype.card S : ℚ)))
  simpa [hState, mul_one_div] using hall

end PQRPhase2H

/- One sequence-partitioned fold table with an interior gap -/

namespace PQRPhase2H

open PQRPhase2FProbability PQRPhase2FPlanting PQRPhase2FAveraging

open PQRPhase2FGame PQRPhase2F PQRPhase2G

theorem sequence_epoch_gap_fold {A Seq Payload : Type} (targetSeq : Seq)
    (F : A × (Seq × Payload) → A) (initial : A)
    (before after : List (OtherPacket Seq Payload targetSeq)) (missing : Payload) :
    PQRPhase2GFold.fold F initial
        (before.map Subtype.val ++ (targetSeq, missing) :: after.map Subtype.val) =
      PQRPhase2GFold.fold (restrictOtherPacket targetSeq F)
        (F (PQRPhase2GFold.fold (restrictOtherPacket targetSeq F) initial before,
          (targetSeq, missing))) after := by
  rw [PQRPhase2GFold.one_gap_decomposition, fold_other_packet_map,
    fold_other_packet_map]

section PublicTable

variable {A P R : Type} [Fintype A] [Fintype P] [Fintype R]

variable [DecidableEq A] [DecidableEq P] [DecidableEq R] [Nonempty A]

noncomputable def packetSuffixPayoff
    (core : HashDomain (A × P) A → A) (b : A) (T : A → A)
    (attacker : A → Program (A × P) A A A) (p : P) : ℚ :=
  indicator (run (oracle (fun z => core (foldCode z))
      (fun a => core (commitCode a)) (fun a => core (hardenCode a)))
    (attacker (core (commitCode (T (core (foldCode (b, p))))))) =
      core (hardenCode (T (core (foldCode (b, p))))))

theorem packet_suffix_average_eq_independent
    (D : FiniteDistribution P) (b : A) (T : A → A)
    (attacker : A → Program (A × P) A A A) :
    average D (fun p => uniformAverage (fun core =>
      packetSuffixPayoff core b T attacker p)) =
      suffixSuccessProbability (liftPacketSource D b) T attacker := by
  calc
    _ = average D (fun p =>
        uniformAverage (fun f : A × P → A =>
        uniformAverage (fun g : A → A =>
        uniformAverage (fun u : A → A =>
          indicator (run (oracle f g u) (attacker (g (T (f (b,p))))) =
            u (T (f (b,p)))))))) := by
      apply average_congr
      intro p
      exact uniform_three_slices (fun f g u =>
        indicator (run (oracle f g u) (attacker (g (T (f (b,p))))) =
          u (T (f (b,p)))))
    _ = _ := by
      unfold suffixSuccessProbability
      rw [liftPacketSource_average]

noncomputable def separatedSuffixSuccessProbability
    (sources : (R → A) → FiniteDistribution P)
    (preAcc : (R → A) → A) (suffixes : (R → A) → A → A)
    (attacker : (R → A) → A → Program (A × P) A A A) : ℚ :=
  uniformAverage (fun H : Sum R (HashDomain (A × P) A) → A =>
    average (sources (fun r => H (Sum.inl r))) (fun p =>
      packetSuffixPayoff (fun z => H (Sum.inr z))
        (preAcc (fun r => H (Sum.inl r)))
        (suffixes (fun r => H (Sum.inl r)))
        (attacker (fun r => H (Sum.inl r))) p))

theorem separated_suffix_eq_conditioned
    (sources : (R → A) → FiniteDistribution P)
    (preAcc : (R → A) → A) (suffixes : (R → A) → A → A)
    (attacker : (R → A) → A → Program (A × P) A A A) :
    separatedSuffixSuccessProbability sources preAcc suffixes attacker =
      uniformAverage (fun B : R → A =>
        suffixSuccessProbability (liftPacketSource (sources B) (preAcc B))
          (suffixes B) (attacker B)) := by
  unfold separatedSuffixSuccessProbability
  calc
    _ = uniformAverage (fun B : R → A =>
        uniformAverage (fun core : HashDomain (A × P) A → A =>
          average (sources B) (fun p =>
            packetSuffixPayoff core (preAcc B) (suffixes B) (attacker B) p))) :=
      uniform_two_slices _
    _ = _ := by
      apply uniformAverage_congr
      intro B
      rw [← average_uniformAverage_commute]
      exact packet_suffix_average_eq_independent (sources B) (preAcc B)
        (suffixes B) (attacker B)

theorem separated_suffix_eq_initial_view
    (sources : (R → A) → FiniteDistribution P)
    (preAcc : (R → A) → A) (suffixes : (R → A) → A → A)
    (attacker : (R → A) → A → Program (A × P) A A A) :
    separatedSuffixSuccessProbability sources preAcc suffixes attacker =
      suffixInitialViewProbability (uniform (R → A))
        (fun B => liftPacketSource (sources B) (preAcc B)) suffixes attacker := by
  rw [separated_suffix_eq_conditioned]
  exact uniformAverage_eq_average_uniform _

theorem separated_suffix_entropy_bound
    (sources : (R → A) → FiniteDistribution P)
    (preAcc : (R → A) → A) (suffixes : (R → A) → A → A)
    (pmax mu : (R → A) → ℚ)
    (hmax : ∀ B p, (sources B).weight p ≤ pmax B)
    (hpmax : ∀ B, 0 ≤ pmax B)
    (hmu : ∀ B b, suffixPointMass (suffixes B) b ≤ mu B)
    (hmu0 : ∀ B, 0 ≤ mu B) (gamma lambda : ℕ) (rho : ℚ)
    (hEntropy : uniformAverage pmax ≤ 1 / (2 : ℚ) ^ gamma)
    (hConcentration : uniformAverage mu ≤ rho)
    (hAcc : Fintype.card A = 2 ^ lambda)
    (attacker : (R → A) → A → Program (A × P) A A A)
    (qFold qInternal : ℕ)
    (hbudget : ∀ B c, WithinBudget (attacker B c) qFold qInternal) :
    separatedSuffixSuccessProbability sources preAcc suffixes attacker ≤
      min 1 ((qFold : ℚ) / (2 : ℚ) ^ gamma +
        (qInternal : ℚ) * rho + 1 / (2 : ℚ) ^ lambda) := by
  rw [separated_suffix_eq_initial_view]
  have he : average (uniform (R → A)) pmax ≤ 1 / (2 : ℚ) ^ gamma := by
    rw [← uniformAverage_eq_average_uniform]
    exact hEntropy
  have hm : average (uniform (R → A)) mu ≤ rho := by
    rw [← uniformAverage_eq_average_uniform]
    exact hConcentration
  exact suffix_conditional_entropy_bound (uniform (R → A))
    (fun B => liftPacketSource (sources B) (preAcc B)) suffixes pmax mu
    (fun B => liftPacketSource_point_bound (sources B) (preAcc B)
      (pmax B) (hmax B) (hpmax B)) hpmax hmu hmu0 gamma lambda rho he hm hAcc
    attacker qFold qInternal hbudget

end PublicTable

variable {A Seq Payload : Type}

variable [Fintype A] [Fintype Seq] [Fintype Payload]

variable [DecidableEq A] [DecidableEq Seq] [DecidableEq Payload] [Nonempty A]

noncomputable def sequenceSuffixSuccessProbability (targetSeq : Seq)
    (sources : (A × OtherPacket Seq Payload targetSeq → A) → FiniteDistribution Payload)
    (initial : A) (before after : List (OtherPacket Seq Payload targetSeq))
    (attacker : (A × OtherPacket Seq Payload targetSeq → A) →
      A → Program (A × Payload) A A A) : ℚ :=
  uniformAverage (fun H : HashDomain (A × (Seq × Payload)) A → A =>
    average (sources (sequenceOtherTable targetSeq H)) (fun p =>
      let acc := PQRPhase2GFold.fold (fun z => H (foldCode z)) initial
        (before.map Subtype.val ++ (targetSeq,p) :: after.map Subtype.val)
      indicator (run (oracle
          (fun z => sequenceCoreTable targetSeq H (foldCode z))
          (fun a => H (commitCode a)) (fun a => H (hardenCode a)))
        (attacker (sequenceOtherTable targetSeq H) (H (commitCode acc))) =
          H (hardenCode acc))))

theorem sequence_suffix_eq_separated (targetSeq : Seq)
    (sources : (A × OtherPacket Seq Payload targetSeq → A) → FiniteDistribution Payload)
    (initial : A) (before after : List (OtherPacket Seq Payload targetSeq))
    (attacker : (A × OtherPacket Seq Payload targetSeq → A) →
      A → Program (A × Payload) A A A) :
    sequenceSuffixSuccessProbability targetSeq sources initial before after attacker =
      separatedSuffixSuccessProbability sources
        (fun B => PQRPhase2GFold.fold B initial before)
        (fun B a => PQRPhase2GFold.fold B a after) attacker := by
  have he :
      uniformAverage (fun H : HashDomain (A × (Seq × Payload)) A → A =>
        average (sources (sequenceOtherTable targetSeq H)) (fun p =>
          packetSuffixPayoff (sequenceCoreTable targetSeq H)
            (PQRPhase2GFold.fold (sequenceOtherTable targetSeq H) initial before)
            (fun a => PQRPhase2GFold.fold (sequenceOtherTable targetSeq H) a after)
            (attacker (sequenceOtherTable targetSeq H)) p)) =
      separatedSuffixSuccessProbability sources
        (fun B => PQRPhase2GFold.fold B initial before)
        (fun B a => PQRPhase2GFold.fold B a after) attacker := by
    exact uniform_sequence_partition (A := A) (Payload := Payload) targetSeq
      (fun K => average (sources (fun z => K (Sum.inl z))) (fun p =>
        packetSuffixPayoff (fun z => K (Sum.inr z))
          (PQRPhase2GFold.fold (fun z => K (Sum.inl z)) initial before)
          (fun a => PQRPhase2GFold.fold (fun z => K (Sum.inl z)) a after)
          (attacker (fun z => K (Sum.inl z))) p))
  calc
    _ = uniformAverage (fun H : HashDomain (A × (Seq × Payload)) A → A =>
        average (sources (sequenceOtherTable targetSeq H)) (fun p =>
          packetSuffixPayoff (sequenceCoreTable targetSeq H)
            (PQRPhase2GFold.fold (sequenceOtherTable targetSeq H) initial before)
            (fun a => PQRPhase2GFold.fold (sequenceOtherTable targetSeq H) a after)
            (attacker (sequenceOtherTable targetSeq H)) p)) := by
      apply uniformAverage_congr
      intro H
      apply average_congr
      intro p
      simp only [sequence_epoch_gap_fold]
      rfl
    _ = _ := he

theorem sequence_suffix_conditional_entropy_bound (targetSeq : Seq)
    (sources : (A × OtherPacket Seq Payload targetSeq → A) → FiniteDistribution Payload)
    (initial : A) (before after : List (OtherPacket Seq Payload targetSeq))
    (pmax mu : (A × OtherPacket Seq Payload targetSeq → A) → ℚ)
    (hmax : ∀ B p, (sources B).weight p ≤ pmax B)
    (hpmax : ∀ B, 0 ≤ pmax B)
    (hmu : ∀ B b, suffixPointMass (fun a => PQRPhase2GFold.fold B a after) b ≤ mu B)
    (hmu0 : ∀ B, 0 ≤ mu B) (gamma lambda : ℕ) (rho : ℚ)
    (hEntropy : uniformAverage pmax ≤ 1 / (2 : ℚ) ^ gamma)
    (hConcentration : uniformAverage mu ≤ rho)
    (hAcc : Fintype.card A = 2 ^ lambda)
    (attacker : (A × OtherPacket Seq Payload targetSeq → A) →
      A → Program (A × Payload) A A A)
    (qFold qInternal : ℕ)
    (hbudget : ∀ B c, WithinBudget (attacker B c) qFold qInternal) :
    sequenceSuffixSuccessProbability targetSeq sources initial before after attacker ≤
      min 1 ((qFold : ℚ) / (2 : ℚ) ^ gamma +
        (qInternal : ℚ) * rho + 1 / (2 : ℚ) ^ lambda) := by
  rw [sequence_suffix_eq_separated]
  exact separated_suffix_entropy_bound sources
    (fun B => PQRPhase2GFold.fold B initial before)
    (fun B a => PQRPhase2GFold.fold B a after) pmax mu hmax hpmax hmu hmu0
    gamma lambda rho hEntropy hConcentration hAcc attacker qFold qInternal hbudget

end PQRPhase2H

/- Explicit constant-suffix boundary example -/

namespace PQRPhase2H

open PQRPhase2FProbability PQRPhase2FPlanting PQRPhase2FAveraging

open PQRPhase2FGame

variable {X A C S : Type}

def oneHardenQuery (b : A) (fallback : S) : Program X A C S :=
  Program.ask (Query.harden b) (fun reply => match reply with
    | Reply.state s => Program.done s
    | Reply.accumulator _ => Program.done fallback
    | Reply.tag _ => Program.done fallback)

theorem one_harden_query_budget (b : A) (fallback : S) :
    WithinBudget (oneHardenQuery (X := X) (C := C) b fallback) 0 1 := by
  intro o
  unfold oneHardenQuery
  cases h : o (Query.harden b) <;> simp [trace, gapInputs, internalInputs, h]

theorem one_harden_query_result
    (f : X → A) (g : A → C) (u : A → S) (b : A) (fallback : S) :
    run (oracle f g u) (oneHardenQuery b fallback) = u b := by
  rfl

variable [DecidableEq X] [DecidableEq A]

variable [Fintype X] [Fintype A] [Fintype C] [Fintype S]

variable [Nonempty A] [Nonempty C] [Nonempty S]

theorem constant_suffix_one_query_success
    (D : FiniteDistribution X) (b : A) (fallback : S) :
    suffixSuccessProbability D (fun _ : A => b)
      (fun _ : C => oneHardenQuery b fallback) = 1 := by
  unfold suffixSuccessProbability
  simp [one_harden_query_result, indicator, uniformAverage_const, average_const]

end PQRPhase2H

/- Exact suffix concentration and the main theorem -/

namespace PQRPhase2H

open PQRPhase2FProbability PQRPhase2FPlanting PQRPhase2FAveraging

open PQRPhase2FGame PQRPhase2F PQRPhase2G

def listMaximum {A : Type} (f : A → ℚ) : List A → ℚ
  | [] => 0
  | a :: xs => max (f a) (listMaximum f xs)

theorem list_maximum_nonnegative {A : Type} (f : A → ℚ) (xs : List A) :
    0 ≤ listMaximum f xs := by
  induction xs with
  | nil => exact le_refl 0
  | cons a xs ih => exact le_trans ih (le_max_right _ _)

theorem le_list_maximum {A : Type} (f : A → ℚ) (xs : List A) (a : A)
    (ha : a ∈ xs) : f a ≤ listMaximum f xs := by
  induction xs with
  | nil => cases ha
  | cons b xs ih =>
      rcases List.mem_cons.mp ha with h | h
      · subst a
        exact le_max_left _ _
      · exact le_trans (ih h) (le_max_right _ _)

theorem list_maximum_le {A : Type} (f : A → ℚ) (xs : List A) (c : ℚ)
    (hc : 0 ≤ c) (h : ∀ a ∈ xs, f a ≤ c) : listMaximum f xs ≤ c := by
  induction xs with
  | nil => exact hc
  | cons a xs ih =>
      exact max_le (h a (by simp))
        (ih (fun b hb => h b (List.mem_cons_of_mem a hb)))

variable {A : Type} [Fintype A] [Nonempty A] [DecidableEq A]

noncomputable def suffixConcentration (T : A → A) : ℚ :=
  listMaximum (suffixPointMass T) Finset.univ.toList

theorem suffix_concentration_nonnegative (T : A → A) :
    0 ≤ suffixConcentration T :=
  list_maximum_nonnegative _ _

theorem suffix_point_le_concentration (T : A → A) (b : A) :
    suffixPointMass T b ≤ suffixConcentration T := by
  apply le_list_maximum
  simp

theorem suffix_concentration_le (T : A → A) (c : ℚ) (hc : 0 ≤ c)
    (h : ∀ b, suffixPointMass T b ≤ c) : suffixConcentration T ≤ c := by
  exact list_maximum_le _ _ c hc (fun b _ => h b)

theorem suffix_point_le_one (T : A → A) (b : A) :
    suffixPointMass T b ≤ 1 := by
  have h := average_mono (uniform A) (fun a => indicator (b = T a))
    (fun _ => 1) (fun a => indicator_le_one _)
  simpa only [suffixPointMass, average_const] using h

theorem suffix_concentration_le_one (T : A → A) :
    suffixConcentration T ≤ 1 :=
  suffix_concentration_le T 1 (by norm_num) (suffix_point_le_one T)

theorem identity_suffix_concentration :
    suffixConcentration (fun a : A => a) = 1 / (Fintype.card A : ℚ) := by
  apply le_antisymm
  · apply suffix_concentration_le _ _
      (div_nonneg (by norm_num) (Nat.cast_nonneg _))
    intro b
    exact le_of_eq (identity_suffix_point b)
  · obtain ⟨b⟩ := ‹Nonempty A›
    have h := suffix_point_le_concentration (fun a : A => a) b
    rw [identity_suffix_point] at h
    exact h

theorem constant_suffix_concentration (b : A) :
    suffixConcentration (fun _ : A => b) = 1 := by
  apply le_antisymm (suffix_concentration_le_one _)
  have h := suffix_point_le_concentration (fun _ : A => b) b
  rw [constant_suffix_point] at h
  exact h

variable {X C S : Type} [Fintype X] [Fintype C] [Fintype S]

variable [DecidableEq X] [Nonempty C] [Nonempty S]

theorem suffix_exact_concentration_bound
    (D : FiniteDistribution X) (pmax : ℚ)
    (hmax : ∀ x, D.weight x ≤ pmax) (hpmax : 0 ≤ pmax)
    (T : A → A) (attacker : C → Program X A C S) (qGap qInternal : ℕ)
    (hbudget : ∀ c, WithinBudget (attacker c) qGap qInternal) :
    suffixSuccessProbability D T attacker ≤
      min 1 ((qGap : ℚ) * pmax +
        (qInternal : ℚ) * suffixConcentration T + 1 / (Fintype.card S : ℚ)) := by
  exact suffix_reconstruction_bound_capped D pmax (suffixConcentration T)
    hmax hpmax T (suffix_point_le_concentration T) (suffix_concentration_nonnegative T)
    attacker qGap qInternal hbudget

theorem suffix_view_exact_concentration_bound
    {Z : Type} [Fintype Z] (view : FiniteDistribution Z)
    (sources : Z → FiniteDistribution X) (suffixes : Z → A → A)
    (pmax : Z → ℚ)
    (hmax : ∀ z x, (sources z).weight x ≤ pmax z) (hpmax : ∀ z, 0 ≤ pmax z)
    (attacker : Z → C → Program X A C S) (qGap qInternal : ℕ)
    (hbudget : ∀ z c, WithinBudget (attacker z c) qGap qInternal) :
    suffixInitialViewProbability view sources suffixes attacker ≤
      min 1 ((qGap : ℚ) * average view pmax +
        (qInternal : ℚ) * average view (fun z => suffixConcentration (suffixes z)) +
        1 / (Fintype.card S : ℚ)) := by
  apply le_min (suffix_initial_view_le_one view sources suffixes attacker)
  exact suffix_initial_view_bound view sources suffixes pmax
    (fun z => suffixConcentration (suffixes z)) hmax hpmax
    (fun z => suffix_point_le_concentration (suffixes z))
    (fun z => suffix_concentration_nonnegative (suffixes z))
    attacker qGap qInternal hbudget

theorem sequence_suffix_exact_concentration_bound
    {Seq Payload : Type} [Fintype Seq] [Fintype Payload]
    [DecidableEq Seq] [DecidableEq Payload] (targetSeq : Seq)
    (sources : (A × OtherPacket Seq Payload targetSeq → A) → FiniteDistribution Payload)
    (initial : A) (before after : List (OtherPacket Seq Payload targetSeq))
    (pmax : (A × OtherPacket Seq Payload targetSeq → A) → ℚ)
    (hmax : ∀ B p, (sources B).weight p ≤ pmax B)
    (hpmax : ∀ B, 0 ≤ pmax B) (gamma lambda : ℕ)
    (hEntropy : uniformAverage pmax ≤ 1 / (2 : ℚ) ^ gamma)
    (hAcc : Fintype.card A = 2 ^ lambda)
    (attacker : (A × OtherPacket Seq Payload targetSeq → A) →
      A → Program (A × Payload) A A A) (qFold qInternal : ℕ)
    (hbudget : ∀ B c, WithinBudget (attacker B c) qFold qInternal) :
    sequenceSuffixSuccessProbability targetSeq sources initial before after attacker ≤
      min 1 ((qFold : ℚ) / (2 : ℚ) ^ gamma +
        (qInternal : ℚ) * uniformAverage (fun B : A × OtherPacket Seq Payload targetSeq → A =>
          suffixConcentration (fun a => PQRPhase2GFold.fold B a after)) +
        1 / (2 : ℚ) ^ lambda) := by
  exact sequence_suffix_conditional_entropy_bound targetSeq sources initial before after
    pmax (fun B => suffixConcentration (fun a => PQRPhase2GFold.fold B a after))
    hmax hpmax
    (fun B => suffix_point_le_concentration (fun a => PQRPhase2GFold.fold B a after))
    (fun B => suffix_concentration_nonnegative (fun a => PQRPhase2GFold.fold B a after))
    gamma lambda _ hEntropy (le_refl _) hAcc attacker qFold qInternal hbudget

end PQRPhase2H

/- Manuscript corrections and finite counterexamples -/

namespace PQRPhase2HClaims

theorem conditional_good_bad_bound
    (success good bad pass base epsilon : ℚ)
    (hpass : 0 < pass)
    (hcover : success ≤ good + bad)
    (hgood : good ≤ base * pass)
    (hbad : bad ≤ epsilon) :
    success / pass ≤ base + epsilon / pass := by
  have htotal : success ≤ base * pass + epsilon :=
    le_trans hcover (add_le_add hgood hbad)
  have hn : pass ≠ 0 := ne_of_gt hpass
  have hs : success / pass * pass = success := by
    field_simp [hn]
  have he : epsilon / pass * pass = epsilon := by
    field_simp [hn]
  by_contra h
  have hd : 0 < success / pass - base - epsilon / pass := by linarith
  have hproduct := mul_pos hd hpass
  nlinarith

noncomputable def finiteMass {X : Type} [Fintype X]
    (weight : X → ℚ) (event : X → Prop) : ℚ := by
  classical
  exact Finset.sum Finset.univ (fun x => if event x then weight x else 0)

theorem finite_mass_good_bad_cover {X : Type} [Fintype X]
    (weight : X → ℚ) (hnonneg : ∀ x, 0 ≤ weight x)
    (success bad noAlarm : X → Prop) :
    finiteMass weight (fun x => success x ∧ noAlarm x) ≤
      finiteMass weight (fun x => success x ∧ noAlarm x ∧ ¬ bad x) +
      finiteMass weight (fun x => bad x ∧ noAlarm x) := by
  classical
  unfold finiteMass
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x _hx
  by_cases hs : success x <;> by_cases hn : noAlarm x <;>
    by_cases hb : bad x <;> simp [hs, hn, hb, hnonneg x]

theorem conditional_no_alarm_bound {X : Type} [Fintype X]
    (weight : X → ℚ) (hnonneg : ∀ x, 0 ≤ weight x)
    (success bad noAlarm : X → Prop) (base epsilon : ℚ)
    (hpass : 0 < finiteMass weight noAlarm)
    (hgood : finiteMass weight (fun x => success x ∧ noAlarm x ∧ ¬ bad x) ≤
      base * finiteMass weight noAlarm)
    (hbad : finiteMass weight (fun x => bad x ∧ noAlarm x) ≤ epsilon) :
    finiteMass weight (fun x => success x ∧ noAlarm x) /
        finiteMass weight noAlarm ≤
      base + epsilon / finiteMass weight noAlarm := by
  exact conditional_good_bad_bound _ _ _ _ _ _ hpass
    (finite_mass_good_bad_cover weight hnonneg success bad noAlarm) hgood hbad

def detectionOutcomes : Finset Bool := Finset.univ

def noAlarmOutcomes : Finset Bool :=
  detectionOutcomes.filter (fun b => b = false)

def undetectedCaptureOutcomes : Finset Bool :=
  detectionOutcomes.filter (fun b => True ∧ b = false)

theorem detection_outcome_count : detectionOutcomes.card = 2 := by decide

theorem no_alarm_outcome_count : noAlarmOutcomes.card = 1 := by decide

theorem undetected_capture_outcome_count :
    undetectedCaptureOutcomes.card = 1 := by decide

theorem joint_undetected_capture_half :
    (undetectedCaptureOutcomes.card : ℚ) / detectionOutcomes.card = 1 / 2 := by
  rw [undetected_capture_outcome_count, detection_outcome_count]
  norm_num

theorem capture_given_no_alarm_one :
    (undetectedCaptureOutcomes.card : ℚ) / noAlarmOutcomes.card = 1 := by
  rw [undetected_capture_outcome_count, no_alarm_outcome_count]
  norm_num

theorem joint_evasion_bound_is_not_posterior_bound :
    (undetectedCaptureOutcomes.card : ℚ) / detectionOutcomes.card = 1 / 2 ∧
    ¬ (undetectedCaptureOutcomes.card : ℚ) / noAlarmOutcomes.card ≤ 1 / 2 := by
  constructor
  · exact joint_undetected_capture_half
  · rw [capture_given_no_alarm_one]
    norm_num

def bitWeight (delta : ℚ) (b : Bool) : ℚ :=
  if b then delta else 1 - delta

def errorWordWeight (delta : ℚ) : List Bool → ℚ
  | [] => 1
  | b :: bs => bitWeight delta b * errorWordWeight delta bs

theorem bit_weight_nonnegative (delta : ℚ)
    (hzero : 0 ≤ delta) (hone : delta ≤ 1) (b : Bool) :
    0 ≤ bitWeight delta b := by
  cases b
  · change 0 ≤ 1 - delta
    linarith
  · exact hzero

theorem bit_weight_le_peak (delta : ℚ) (b : Bool) :
    bitWeight delta b ≤ max delta (1 - delta) := by
  cases b
  · exact le_max_right delta (1 - delta)
  · exact le_max_left delta (1 - delta)

theorem error_word_nonnegative (delta : ℚ)
    (hzero : 0 ≤ delta) (hone : delta ≤ 1) (bs : List Bool) :
    0 ≤ errorWordWeight delta bs := by
  induction bs with
  | nil => norm_num [errorWordWeight]
  | cons b bs ih =>
      exact mul_nonneg (bit_weight_nonnegative delta hzero hone b) ih

theorem error_word_le_peak (delta : ℚ)
    (hzero : 0 ≤ delta) (hone : delta ≤ 1) (bs : List Bool) :
    errorWordWeight delta bs ≤ (max delta (1 - delta)) ^ bs.length := by
  have hpeak : 0 ≤ max delta (1 - delta) :=
    le_trans hzero (le_max_left delta (1 - delta))
  induction bs with
  | nil => simp [errorWordWeight]
  | cons b bs ih =>
      change bitWeight delta b * errorWordWeight delta bs ≤
        (max delta (1 - delta)) ^ (bs.length + 1)
      calc
        bitWeight delta b * errorWordWeight delta bs ≤
            max delta (1 - delta) * (max delta (1 - delta)) ^ bs.length :=
          mul_le_mul (bit_weight_le_peak delta b) ih
            (error_word_nonnegative delta hzero hone bs) hpeak
        _ = (max delta (1 - delta)) ^ (bs.length + 1) := by
          rw [pow_succ]

def modalErrorBit (delta : ℚ) : Bool :=
  if 1 - delta ≤ delta then true else false

theorem modal_bit_weight (delta : ℚ) :
    bitWeight delta (modalErrorBit delta) = max delta (1 - delta) := by
  by_cases h : 1 - delta ≤ delta
  · unfold modalErrorBit
    rw [if_pos h]
    change delta = max delta (1 - delta)
    exact (max_eq_left h).symm
  · have hother : delta ≤ 1 - delta := by linarith
    unfold modalErrorBit
    rw [if_neg h]
    change 1 - delta = max delta (1 - delta)
    exact (max_eq_right hother).symm

theorem modal_word_attains_peak (delta : ℚ) (n : ℕ) :
    errorWordWeight delta (List.replicate n (modalErrorBit delta)) =
      (max delta (1 - delta)) ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change bitWeight delta (modalErrorBit delta) *
        errorWordWeight delta (List.replicate n (modalErrorBit delta)) =
        (max delta (1 - delta)) ^ (n + 1)
      rw [modal_bit_weight, ih, pow_succ]

theorem small_rate_peak (delta : ℚ) (hhalf : delta ≤ 1 / 2) :
    max delta (1 - delta) = 1 - delta := by
  apply max_eq_right
  linarith

theorem error_word_small_rate_bound (delta : ℚ)
    (hzero : 0 ≤ delta) (hhalf : delta ≤ 1 / 2) (bs : List Bool) :
    errorWordWeight delta bs ≤ (1 - delta) ^ bs.length := by
  have hone : delta ≤ 1 := by linarith
  have h := error_word_le_peak delta hzero hone bs
  rwa [small_rate_peak delta hhalf] at h

theorem high_rate_formula_counterexample :
    errorWordWeight (3 / 4) [true] > (1 - (3 / 4 : ℚ)) ^ ([true].length) := by
  norm_num [errorWordWeight, bitWeight]

theorem fully_flipped_error_word_is_certain (n : ℕ) :
    errorWordWeight 1 (List.replicate n true) = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change bitWeight 1 true * errorWordWeight 1 (List.replicate n true) = 1
      simpa [bitWeight] using ih

def xorBit (a b : Bool) : Bool := if a then !b else b

theorem xorBit_involution (a b : Bool) : xorBit a (xorBit a b) = b := by
  cases a <;> cases b <;> rfl

def sourceErrorOutcomes : Finset (Bool × Bool) := Finset.univ

def sourceOutcomes (p : Bool) : Finset (Bool × Bool) :=
  sourceErrorOutcomes.filter (fun w => w.1 = p)

def errorOutcomes (e : Bool) : Finset (Bool × Bool) :=
  sourceErrorOutcomes.filter (fun w => w.2 = e)

def sourceAndErrorOutcomes (p e : Bool) : Finset (Bool × Bool) :=
  sourceErrorOutcomes.filter (fun w => w.1 = p ∧ w.2 = e)

theorem source_error_outcome_count : sourceErrorOutcomes.card = 4 := by decide

theorem source_outcome_count (p : Bool) : (sourceOutcomes p).card = 2 := by
  cases p <;> decide

theorem error_outcome_count (e : Bool) : (errorOutcomes e).card = 2 := by
  cases e <;> decide

theorem source_and_error_outcome_count (p e : Bool) :
    (sourceAndErrorOutcomes p e).card = 1 := by
  cases p <;> cases e <;> decide

theorem source_and_error_independent (p e : Bool) :
    ((sourceAndErrorOutcomes p e).card : ℚ) / sourceErrorOutcomes.card =
    (((sourceOutcomes p).card : ℚ) / sourceErrorOutcomes.card) *
      (((errorOutcomes e).card : ℚ) / sourceErrorOutcomes.card) := by
  rw [source_and_error_outcome_count, source_outcome_count,
    error_outcome_count, source_error_outcome_count]
  norm_num

def noisyView (w : Bool × Bool) : Bool × Bool :=
  (xorBit w.1 w.2, w.1)

def recoverSourceFromView (view : Bool × Bool) : Bool := view.2

theorem extra_view_recovers_source (w : Bool × Bool) :
    recoverSourceFromView (noisyView w) = w.1 := by rfl

theorem extra_view_recovers_error (w : Bool × Bool) :
    xorBit (noisyView w).2 (noisyView w).1 = w.2 := by
  exact xorBit_involution w.1 w.2

def recoverySuccessOutcomes : Finset (Bool × Bool) :=
  sourceErrorOutcomes.filter
    (fun w => recoverSourceFromView (noisyView w) = w.1)

theorem recovery_success_outcome_count : recoverySuccessOutcomes.card = 4 := by decide

theorem full_view_recovery_probability_one :
    (recoverySuccessOutcomes.card : ℚ) / sourceErrorOutcomes.card = 1 := by
  rw [recovery_success_outcome_count, source_error_outcome_count]
  norm_num

theorem known_key_permutation_tag_reveals {X : Type}
    (key : X ≃ X) (message : X) : key.symm (key message) = message :=
  key.symm_apply_apply message

def overwriteStep (q : Bool × Bool) : Bool := q.2

def foldHistory (H : Bool × Bool → Bool) (start : Bool) (ps : List Bool) : Bool :=
  ps.foldl (fun a p => H (a, p)) start

theorem branches_initially_diverge :
    foldHistory overwriteStep false [false] ≠
      foldHistory overwriteStep false [true] := by decide

theorem common_suffix_reconverges :
    foldHistory overwriteStep false [false, false] =
      foldHistory overwriteStep false [true, false] := by rfl

theorem reconvergence_has_explicit_collision :
    (false, false) ≠ (true, false) ∧
      overwriteStep (false, false) = overwriteStep (true, false) := by decide

end PQRPhase2HClaims

/- Capped conditional bounds and complete-word XOR -/

namespace PQRPhase2HClaims

theorem finite_mass_monotone {X : Type} [Fintype X]
    (weight : X → ℚ) (hnonneg : ∀ x, 0 ≤ weight x)
    (left right : X → Prop) (hsub : ∀ x, left x → right x) :
    finiteMass weight left ≤ finiteMass weight right := by
  classical
  unfold finiteMass
  apply Finset.sum_le_sum
  intro x _hx
  by_cases hl : left x
  · have hr := hsub x hl
    simp [hl, hr]
  · by_cases hr : right x
    · simp [hl, hr, hnonneg x]
    · simp [hl, hr]

theorem conditional_mass_le_one {X : Type} [Fintype X]
    (weight : X → ℚ) (hnonneg : ∀ x, 0 ≤ weight x)
    (success noAlarm : X → Prop)
    (hpass : 0 < finiteMass weight noAlarm) :
    finiteMass weight (fun x => success x ∧ noAlarm x) /
      finiteMass weight noAlarm ≤ 1 := by
  have hmass := finite_mass_monotone weight hnonneg
    (fun x => success x ∧ noAlarm x) noAlarm (fun _ hx => hx.2)
  have hn : finiteMass weight noAlarm ≠ 0 := ne_of_gt hpass
  have he :
      (finiteMass weight (fun x => success x ∧ noAlarm x) /
        finiteMass weight noAlarm) * finiteMass weight noAlarm =
      finiteMass weight (fun x => success x ∧ noAlarm x) := by
    field_simp [hn]
  by_contra h
  have hd : 0 <
      finiteMass weight (fun x => success x ∧ noAlarm x) /
        finiteMass weight noAlarm - 1 := by linarith
  have hproduct := mul_pos hd hpass
  nlinarith

theorem conditional_no_alarm_bound_capped {X : Type} [Fintype X]
    (weight : X → ℚ) (hnonneg : ∀ x, 0 ≤ weight x)
    (success bad noAlarm : X → Prop) (base epsilon : ℚ)
    (hpass : 0 < finiteMass weight noAlarm)
    (hgood : finiteMass weight (fun x => success x ∧ noAlarm x ∧ ¬ bad x) ≤
      base * finiteMass weight noAlarm)
    (hbad : finiteMass weight (fun x => bad x ∧ noAlarm x) ≤ epsilon) :
    finiteMass weight (fun x => success x ∧ noAlarm x) /
        finiteMass weight noAlarm ≤
      min 1 (base + epsilon / finiteMass weight noAlarm) := by
  exact le_min (conditional_mass_le_one weight hnonneg success noAlarm hpass)
    (conditional_no_alarm_bound weight hnonneg success bad noAlarm
      base epsilon hpass hgood hbad)

theorem direct_posterior_no_alarm_bound {X : Type} [Fintype X]
    (weight : X → ℚ) (hnonneg : ∀ x, 0 ≤ weight x)
    (success bad noAlarm : X → Prop) (base epsilon : ℚ)
    (hpass : 0 < finiteMass weight noAlarm)
    (hgood : finiteMass weight (fun x => success x ∧ noAlarm x ∧ ¬ bad x) ≤
      base * finiteMass weight noAlarm)
    (hbad : finiteMass weight (fun x => bad x ∧ noAlarm x) /
      finiteMass weight noAlarm ≤ epsilon) :
    finiteMass weight (fun x => success x ∧ noAlarm x) /
      finiteMass weight noAlarm ≤ min 1 (base + epsilon) := by
  apply le_min (conditional_mass_le_one weight hnonneg success noAlarm hpass)
  have h := conditional_no_alarm_bound weight hnonneg success bad noAlarm
    base (finiteMass weight (fun x => bad x ∧ noAlarm x)) hpass hgood le_rfl
  exact le_trans h (add_le_add_left hbad base)

def xorWord {n : ℕ} (mask word : Fin n → Bool) : Fin n → Bool :=
  fun i => xorBit (mask i) (word i)

theorem xor_word_involution {n : ℕ} (mask word : Fin n → Bool) :
    xorWord mask (xorWord mask word) = word := by
  funext i
  exact xorBit_involution (mask i) (word i)

def xorWordEquiv {n : ℕ} (mask : Fin n → Bool) :
    (Fin n → Bool) ≃ (Fin n → Bool) where
  toFun := xorWord mask
  invFun := xorWord mask
  left_inv := xor_word_involution mask
  right_inv := xor_word_involution mask

theorem xor_word_bijective {n : ℕ} (mask : Fin n → Bool) :
    Function.Bijective (xorWord mask) := (xorWordEquiv mask).bijective

end PQRPhase2HClaims

/- Asymmetric-delivery activation counterexample -/

namespace PQRPhase2HActivation

structure LocalView where
  sentCommit : Bool
  receivedMatchingCommit : Bool

structure NetworkState where
  alice : LocalView
  bob : LocalView
  pendingAliceToBob : Bool
  pendingBobToAlice : Bool

inductive Action
  | sendAlice
  | sendBob
  | deliverAliceToBob
  | deliverBobToAlice
  | loseAliceToBob
  | loseBobToAlice

def initial : NetworkState :=
  ⟨⟨false, false⟩, ⟨false, false⟩, false, false⟩

def activeNewEpoch (view : LocalView) : Bool :=
  view.sentCommit && view.receivedMatchingCommit

def step (s : NetworkState) (action : Action) : NetworkState :=
  match action with
  | .sendAlice =>
      ⟨⟨true, s.alice.receivedMatchingCommit⟩, s.bob,
        true, s.pendingBobToAlice⟩
  | .sendBob =>
      ⟨s.alice, ⟨true, s.bob.receivedMatchingCommit⟩,
        s.pendingAliceToBob, true⟩
  | .deliverAliceToBob =>
      if s.pendingAliceToBob then
        ⟨s.alice, ⟨s.bob.sentCommit, true⟩, false, s.pendingBobToAlice⟩
      else s
  | .deliverBobToAlice =>
      if s.pendingBobToAlice then
        ⟨⟨s.alice.sentCommit, true⟩, s.bob, s.pendingAliceToBob, false⟩
      else s
  | .loseAliceToBob => ⟨s.alice, s.bob, false, s.pendingBobToAlice⟩
  | .loseBobToAlice => ⟨s.alice, s.bob, s.pendingAliceToBob, false⟩

def run (actions : List Action) : NetworkState := actions.foldl step initial

def asymmetricTrace : List Action :=
  [.sendAlice, .sendBob, .deliverAliceToBob, .loseBobToAlice]

theorem local_activation_requires_both (view : LocalView) :
    activeNewEpoch view = true ↔
      view.sentCommit = true ∧ view.receivedMatchingCommit = true := by
  rcases view with ⟨sent, received⟩
  cases sent <;> cases received <;> decide

theorem both_sent_still_old :
    let s := run [.sendAlice, .sendBob]
    s.alice.sentCommit = true ∧ s.bob.sentCommit = true ∧
      activeNewEpoch s.alice = false ∧ activeNewEpoch s.bob = false := by
  decide

theorem asymmetric_delivery_trace :
    let s := run asymmetricTrace
    activeNewEpoch s.alice = false ∧ activeNewEpoch s.bob = true ∧
      s.pendingAliceToBob = false ∧ s.pendingBobToAlice = false := by
  decide

theorem reachable_epoch_disagreement :
    ∃ actions : List Action,
      activeNewEpoch (run actions).alice ≠ activeNewEpoch (run actions).bob := by
  exact ⟨asymmetricTrace, by decide⟩

end PQRPhase2HActivation

/- Dependency audits for all advertised results. -/

#print axioms PQRPhase2FProbability.eventMass_eq_sum
#print axioms PQRPhase2FProbability.eventMass_true
#print axioms PQRPhase2FProbability.eventMass_nonnegative
#print axioms PQRPhase2FProbability.eventMass_le_one
#print axioms PQRPhase2FProbability.covered_success_bound
#print axioms PQRPhase2FPlanting.overwrite_restore
#print axioms PQRPhase2FPlanting.planted_value_is_table_entry
#print axioms PQRPhase2FPlanting.swapCoordinate_involutive
#print axioms PQRPhase2FPlanting.planted_event_count
#print axioms PQRPhase2FPlanting.planted_event_probability
#print axioms PQRPhase2FGame.run_eq_of_agree_on_trace
#print axioms PQRPhase2FGame.planted_execution_agrees_until_hit
#print axioms PQRPhase2FGame.planted_success_coverage
#print axioms PQRPhase2FGame.planted_success_bound
#print axioms PQRPhase2FPlanting.uniformAverage_equiv
#print axioms PQRPhase2FPlanting.planting_joint_average
#print axioms PQRPhase2FPlanting.tripleUnplant_plant
#print axioms PQRPhase2FPlanting.triplePlant_unplant
#print axioms PQRPhase2FPlanting.triple_planted_values
#print axioms PQRPhase2FPlanting.triple_planting_joint_average
#print axioms PQRPhase2FAveraging.average_commute
#print axioms PQRPhase2FAveraging.uniformAverage_eq_average_uniform
#print axioms PQRPhase2FAveraging.uniformAverage_prod
#print axioms PQRPhase2FAveraging.reorder_source_tables_tag
#print axioms PQRPhase2FAveraging.triple_planting_payoff_average
#print axioms PQRPhase2FAveraging.independent_oracles_eq_planted_average
#print axioms PQRPhase2F.ordinary_eq_planted
#print axioms PQRPhase2F.ordinary_probability_le_one
#print axioms PQRPhase2F.ordinary_reconstruction_bound
#print axioms PQRPhase2F.ordinary_reconstruction_bound_capped
#print axioms PQRPhase2F.entropy_reconstruction_bound
#print axioms PQRPhase2F.constant_guess_probability
#print axioms PQRPhase2F.randomized_reconstruction_bound
#print axioms PQRPhase2F.initial_view_reconstruction_bound
#print axioms PQRPhase2F.conditional_entropy_reconstruction_bound
#print axioms PQRPhase2GFold.fold_eq_foldl
#print axioms PQRPhase2GFold.fold_append
#print axioms PQRPhase2GFold.one_gap_decomposition
#print axioms PQRPhase2GFold.final_packet_decomposition
#print axioms PQRPhase2GFold.foldTrace_append
#print axioms PQRPhase2GFold.exact_fold_call_count
#print axioms PQRPhase2GFold.exact_one_gap_call_count
#print axioms PQRPhase2GFold.equal_fold_cases
#print axioms PQRPhase2GFold.distinct_equal_length_collision
#print axioms PQRPhase2GFold.one_gap_lists_distinct
#print axioms PQRPhase2GFold.one_gap_collision
#print axioms PQRPhase2GFold.encoded_collision_witness
#print axioms PQRPhase2GFold.equal_fold_encoded_collision
#print axioms PQRPhase2GFold.equal_hardened_state_collision
#print axioms PQRPhase2GFold.same_state_replay_cases
#print axioms PQRPhase2GFold.target_separation_from_no_collision
#print axioms PQRPhase2G.foldCode_injective
#print axioms PQRPhase2G.fold_commit_disjoint
#print axioms PQRPhase2G.fold_harden_disjoint
#print axioms PQRPhase2G.commit_harden_disjoint
#print axioms PQRPhase2G.combine_split
#print axioms PQRPhase2G.split_combine
#print axioms PQRPhase2G.uniform_three_slices
#print axioms PQRPhase2G.uniform_four_slices
#print axioms PQRPhase2G.uniform_encoding_reindex
#print axioms PQRPhase2G.shared_oracle_eq_independent
#print axioms PQRPhase2G.shared_oracle_reconstruction_bound
#print axioms PQRPhase2G.liftPacketSource_average
#print axioms PQRPhase2G.liftPacketSource_point_bound
#print axioms PQRPhase2G.final_packet_eq_lifted
#print axioms PQRPhase2G.final_packet_eq_independent
#print axioms PQRPhase2G.final_packet_reconstruction_bound
#print axioms PQRPhase2G.fresh_final_packet_after_prefix_bound
#print axioms PQRPhase2G.final_packet_view_eq_independent
#print axioms PQRPhase2G.final_packet_view_reconstruction_bound
#print axioms PQRPhase2G.final_packet_conditional_entropy_bound
#print axioms PQRPhase2G.final_packet_probability_payoff
#print axioms PQRPhase2G.prefix_oracle_eq_conditioned
#print axioms PQRPhase2G.prefix_oracle_eq_initial_view
#print axioms PQRPhase2G.prefix_oracle_reconstruction_bound
#print axioms PQRPhase2G.prefix_oracle_conditional_entropy_bound
#print axioms PQRPhase2G.disjoint_prefix_fold_entropy_bound
#print axioms PQRPhase2G.split_join_sequence_input
#print axioms PQRPhase2G.join_split_sequence_input
#print axioms PQRPhase2G.decode_encode_sequence_domain
#print axioms PQRPhase2G.encode_decode_sequence_domain
#print axioms PQRPhase2G.sequence_inputs_disjoint
#print axioms PQRPhase2G.fold_other_packet_map
#print axioms PQRPhase2G.sequence_epoch_final_fold
#print axioms PQRPhase2G.uniform_sequence_partition
#print axioms PQRPhase2G.sequence_oracle_eq_prefix_experiment
#print axioms PQRPhase2G.sequence_oracle_conditional_entropy_bound
#print axioms PQRPhase2GCounterexample.bool_function_count
#print axioms PQRPhase2GCounterexample.bool_function_pair_count
#print axioms PQRPhase2GCounterexample.composed_collision_count
#print axioms PQRPhase2GCounterexample.direct_collision_count
#print axioms PQRPhase2GCounterexample.composed_collision_probability
#print axioms PQRPhase2GCounterexample.direct_collision_probability
#print axioms PQRPhase2GCounterexample.composition_not_uniform
#print axioms PQRPhase2GLengthCounterexample.flipStep_injective
#print axioms PQRPhase2GLengthCounterexample.flipStep_has_no_collision
#print axioms PQRPhase2GLengthCounterexample.empty_and_two_packets_same_fold
#print axioms PQRPhase2GLengthCounterexample.unequal_length_counterexample
#print axioms PQRPhase2H.suffixUnplant_plant
#print axioms PQRPhase2H.suffixPlant_unplant
#print axioms PQRPhase2H.suffix_planting_joint_average
#print axioms PQRPhase2H.suffix_planting_payoff_average
#print axioms PQRPhase2H.suffix_execution_agrees_until_hit
#print axioms PQRPhase2H.suffix_success_coverage
#print axioms PQRPhase2H.suffix_point_nonnegative
#print axioms PQRPhase2H.identity_suffix_point
#print axioms PQRPhase2H.constant_suffix_point
#print axioms PQRPhase2H.suffix_list_bound
#print axioms PQRPhase2H.suffix_covered_success_bound
#print axioms PQRPhase2H.suffix_planted_success_bound
#print axioms PQRPhase2H.suffix_ordinary_eq_planted
#print axioms PQRPhase2H.suffix_probability_le_one
#print axioms PQRPhase2H.suffix_reconstruction_bound
#print axioms PQRPhase2H.suffix_reconstruction_bound_capped
#print axioms PQRPhase2H.suffix_point_eq_fiber
#print axioms PQRPhase2H.suffix_point_bound_of_fiber
#print axioms PQRPhase2H.suffix_fiber_reconstruction_bound
#print axioms PQRPhase2H.suffix_initial_view_bound
#print axioms PQRPhase2H.suffix_initial_view_le_one
#print axioms PQRPhase2H.suffix_conditional_entropy_bound
#print axioms PQRPhase2H.sequence_epoch_gap_fold
#print axioms PQRPhase2H.packet_suffix_average_eq_independent
#print axioms PQRPhase2H.separated_suffix_eq_conditioned
#print axioms PQRPhase2H.separated_suffix_eq_initial_view
#print axioms PQRPhase2H.separated_suffix_entropy_bound
#print axioms PQRPhase2H.sequence_suffix_eq_separated
#print axioms PQRPhase2H.sequence_suffix_conditional_entropy_bound
#print axioms PQRPhase2H.one_harden_query_budget
#print axioms PQRPhase2H.one_harden_query_result
#print axioms PQRPhase2H.constant_suffix_one_query_success
#print axioms PQRPhase2H.suffix_point_le_concentration
#print axioms PQRPhase2H.suffix_concentration_nonnegative
#print axioms PQRPhase2H.suffix_concentration_le_one
#print axioms PQRPhase2H.identity_suffix_concentration
#print axioms PQRPhase2H.constant_suffix_concentration
#print axioms PQRPhase2H.suffix_exact_concentration_bound
#print axioms PQRPhase2H.suffix_view_exact_concentration_bound
#print axioms PQRPhase2H.sequence_suffix_exact_concentration_bound
#print axioms PQRPhase2HClaims.conditional_good_bad_bound
#print axioms PQRPhase2HClaims.finite_mass_good_bad_cover
#print axioms PQRPhase2HClaims.conditional_no_alarm_bound
#print axioms PQRPhase2HClaims.joint_evasion_bound_is_not_posterior_bound
#print axioms PQRPhase2HClaims.error_word_le_peak
#print axioms PQRPhase2HClaims.modal_word_attains_peak
#print axioms PQRPhase2HClaims.error_word_small_rate_bound
#print axioms PQRPhase2HClaims.high_rate_formula_counterexample
#print axioms PQRPhase2HClaims.fully_flipped_error_word_is_certain
#print axioms PQRPhase2HClaims.source_and_error_independent
#print axioms PQRPhase2HClaims.extra_view_recovers_source
#print axioms PQRPhase2HClaims.extra_view_recovers_error
#print axioms PQRPhase2HClaims.full_view_recovery_probability_one
#print axioms PQRPhase2HClaims.known_key_permutation_tag_reveals
#print axioms PQRPhase2HClaims.branches_initially_diverge
#print axioms PQRPhase2HClaims.common_suffix_reconverges
#print axioms PQRPhase2HClaims.reconvergence_has_explicit_collision
#print axioms PQRPhase2HClaims.finite_mass_monotone
#print axioms PQRPhase2HClaims.conditional_mass_le_one
#print axioms PQRPhase2HClaims.conditional_no_alarm_bound_capped
#print axioms PQRPhase2HClaims.direct_posterior_no_alarm_bound
#print axioms PQRPhase2HClaims.xor_word_involution
#print axioms PQRPhase2HClaims.xor_word_bijective
#print axioms PQRPhase2HActivation.local_activation_requires_both
#print axioms PQRPhase2HActivation.both_sent_still_old
#print axioms PQRPhase2HActivation.asymmetric_delivery_trace
#print axioms PQRPhase2HActivation.reachable_epoch_disagreement

/-
Phase 2I reference models and deployment boundaries.

Finite information-theoretic limits and reference models. All probabilities
below are exact rational finite averages; the adversary functions have no
computation or query bound. This is not a formal complexity-theoretic proof
about P=NP, nor a validation of PQR's deployed computational primitives.

The OTP and secret-table authentication constructions are reference models
only. They are not proposed as general-use PQR requirements. The useful
boundaries for that deployment are the short-seed support distinguisher,
the ambiguity of feasible openings, and exact key-resource accounting.

The authentication theorem uses a uniform secret function table, a concrete
strongly universal family. That baseline may use a very large key. It does
not establish security of an efficient hash-family implementation, a reused
Wegman-Carter hash key, verification feedback, or the complete PQR protocol.
The resource ledger proves length accounting, not an entropy estimate.
-/

namespace PQRPhase2I

open PQRPhase2FProbability PQRPhase2FPlanting PQRPhase2FAveraging
open PQRPhase2HClaims

theorem uniform_permutation_point
    {A : Type} [Fintype A] [Nonempty A] (e : A ≃ A) (c : A) :
    uniformAverage (fun k => indicator (c = e k)) =
      1 / (Fintype.card A : ℚ) := by
  calc
    uniformAverage (fun k => indicator (c = e k)) =
        uniformAverage (fun k : A => indicator (c = k)) :=
      uniformAverage_equiv e (fun k : A => indicator (c = k))
    _ = 1 / (Fintype.card A : ℚ) := by
      rw [uniformAverage_eq_average_uniform]
      exact uniform_singleton c

theorem xor_word_comm {n : ℕ} (a b : Fin n → Bool) :
    xorWord a b = xorWord b a := by
  funext i
  change xorBit (a i) (b i) = xorBit (b i) (a i)
  cases a i <;> cases b i <;> rfl

theorem otp_correct {n : ℕ} (message pad : Fin n → Bool) :
    xorWord pad (xorWord message pad) = message := by
  rw [xor_word_comm message pad]
  exact xor_word_involution pad message

theorem otp_uniform_payoff {n : ℕ} (message : Fin n → Bool)
    (payoff : (Fin n → Bool) → ℚ) :
    uniformAverage (fun pad => payoff (xorWord message pad)) =
      uniformAverage payoff :=
  uniformAverage_equiv (xorWordEquiv message) payoff

theorem otp_ciphertext_point {n : ℕ} (message ciphertext : Fin n → Bool) :
    uniformAverage (fun pad => indicator (ciphertext = xorWord message pad)) =
      1 / (Fintype.card (Fin n → Bool) : ℚ) :=
  uniform_permutation_point (xorWordEquiv message) ciphertext

theorem otp_message_independent {n : ℕ}
    (message0 message1 ciphertext : Fin n → Bool) :
    uniformAverage (fun pad => indicator (ciphertext = xorWord message0 pad)) =
      uniformAverage (fun pad => indicator (ciphertext = xorWord message1 pad)) := by
  rw [otp_ciphertext_point, otp_ciphertext_point]

-- The source distribution may be arbitrary. The pad is independently uniform
-- for each sample in this experiment, so the entire ciphertext law is uniform.
theorem otp_arbitrary_source {n : ℕ}
    (source : FiniteDistribution (Fin n → Bool))
    (payoff : (Fin n → Bool) → ℚ) :
    average source (fun message =>
      uniformAverage (fun pad => payoff (xorWord message pad))) =
      uniformAverage payoff := by
  simp only [otp_uniform_payoff, average_const]

-- Bounded-capture encoder: sample a fresh local uniform pad and transmit two
-- shares. No pre-shared pad is required. Either fixed single-share view is
-- private; both shares reconstruct. This does not authenticate either share
-- or prove a capture/delivery assumption. Value-dependent view selection is
-- outside the experiment; the observed index is fixed independently of pad.
def twoShareView {n : ℕ} (second : Bool)
    (message pad : Fin n → Bool) : Fin n → Bool :=
  if second then xorWord message pad else pad

theorem two_share_reconstruction {n : ℕ} (message pad : Fin n → Bool) :
    xorWord (twoShareView false message pad) (twoShareView true message pad) =
      message :=
  otp_correct message pad

theorem single_share_uniform_payoff {n : ℕ} (second : Bool)
    (message : Fin n → Bool) (payoff : (Fin n → Bool) → ℚ) :
    uniformAverage (fun pad => payoff (twoShareView second message pad)) =
      uniformAverage payoff := by
  cases second with
  | false => rfl
  | true => exact otp_uniform_payoff message payoff

-- A feasible opening is not necessarily the actual opening.
def oneBitCipher (opening : Bool × Bool) : Bool :=
  xorBit opening.1 opening.2

theorem two_compatible_openings (ciphertext : Bool) :
    oneBitCipher (false, ciphertext) = ciphertext ∧
      oneBitCipher (true, !ciphertext) = ciphertext ∧
      (false, ciphertext) ≠ (true, !ciphertext) := by
  cases ciphertext <;> decide

-- Support distinguishes deterministic expansion from uniform output whenever
-- the seed space is smaller. Efficiency of the range test is not asserted.
noncomputable def expansionSupport
    {S Y : Type} [Fintype S] [DecidableEq Y] (expand : S → Y) : Finset Y :=
  Finset.univ.image expand

theorem expansion_mem_support
    {S Y : Type} [Fintype S] [DecidableEq Y] (expand : S → Y) (seed : S) :
    expand seed ∈ expansionSupport expand := by
  simp [expansionSupport]

theorem expansion_support_card_le
    {S Y : Type} [Fintype S] [DecidableEq Y] (expand : S → Y) :
    (expansionSupport expand).card ≤ Fintype.card S := by
  unfold expansionSupport
  calc
    (Finset.univ.image expand).card ≤ (Finset.univ : Finset S).card :=
      Finset.card_image_le
    _ = Fintype.card S := Finset.card_univ

theorem generated_support_probability
    {S Y : Type} [Fintype S] [DecidableEq Y]
    (source : FiniteDistribution S) (expand : S → Y) :
    average source (fun seed => indicator (expand seed ∈ expansionSupport expand)) =
      1 := by
  calc
    average source (fun seed => indicator (expand seed ∈ expansionSupport expand)) =
        average source (fun _ => 1) := by
      apply average_congr
      intro seed
      simp [indicator, expansion_mem_support]
    _ = 1 := average_const source 1

theorem uniform_finset_probability
    {Y : Type} [Fintype Y] [DecidableEq Y] (set : Finset Y) :
    uniformAverage (fun y => indicator (y ∈ set)) =
      (set.card : ℚ) / (Fintype.card Y : ℚ) := by
  classical
  have hsum : Finset.sum Finset.univ (fun y => indicator (y ∈ set)) =
      (set.card : ℚ) := by
    calc
      Finset.sum Finset.univ (fun y => indicator (y ∈ set)) =
          Finset.sum set (fun y => indicator (y ∈ set)) := by
        symm
        apply Finset.sum_subset (Finset.subset_univ set)
        intro y _hy hnot
        simp [indicator, hnot]
      _ = Finset.sum set (fun _ => (1 : ℚ)) := by
        apply Finset.sum_congr rfl
        intro y hy
        simp [indicator, hy]
      _ = (set.card : ℚ) := by
        simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  unfold uniformAverage
  rw [hsum]

theorem uniform_support_probability_lt_one
    {S Y : Type} [Fintype S] [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (expand : S → Y) (hsmall : Fintype.card S < Fintype.card Y) :
    uniformAverage (fun y => indicator (y ∈ expansionSupport expand)) < 1 := by
  rw [uniform_finset_probability]
  have hc : (expansionSupport expand).card < Fintype.card Y :=
    lt_of_le_of_lt (expansion_support_card_le expand) hsmall
  have hcq : ((expansionSupport expand).card : ℚ) < (Fintype.card Y : ℚ) := by
    exact_mod_cast hc
  have hp : 0 < (Fintype.card Y : ℚ) := by
    exact_mod_cast (Nat.pos_of_ne_zero (Fintype.card_ne_zero (α := Y)))
  have hn : (Fintype.card Y : ℚ) ≠ 0 := ne_of_gt hp
  have he :
      (((expansionSupport expand).card : ℚ) / (Fintype.card Y : ℚ)) *
        (Fintype.card Y : ℚ) = (expansionSupport expand).card := by
    field_simp [hn]
  nlinarith

theorem short_seed_has_support_distinguisher
    {S Y : Type} [Fintype S] [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (source : FiniteDistribution S) (expand : S → Y)
    (hsmall : Fintype.card S < Fintype.card Y) :
    ∃ test : Y → Prop,
      average source (fun seed => indicator (test (expand seed))) = 1 ∧
      uniformAverage (fun y => indicator (test y)) < 1 := by
  exact ⟨fun y => y ∈ expansionSupport expand,
    generated_support_probability source expand,
    uniform_support_probability_lt_one expand hsmall⟩

-- Quantitative distinguishing gap; the range test is not claimed efficient.
theorem support_distinguishing_gap
    {S Y : Type} [Fintype S] [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (source : FiniteDistribution S) (expand : S → Y) :
    1 - (Fintype.card S : ℚ) / (Fintype.card Y : ℚ) ≤
      average source (fun seed => indicator (expand seed ∈ expansionSupport expand)) -
      uniformAverage (fun y => indicator (y ∈ expansionSupport expand)) := by
  rw [generated_support_probability, uniform_finset_probability]
  have hc : ((expansionSupport expand).card : ℚ) ≤ (Fintype.card S : ℚ) := by
    exact_mod_cast expansion_support_card_le expand
  have hnonneg : 0 ≤ (Fintype.card Y : ℚ)⁻¹ :=
    inv_nonneg.mpr (Nat.cast_nonneg _)
  have hbound : ((expansionSupport expand).card : ℚ) / (Fintype.card Y : ℚ) ≤
      (Fintype.card S : ℚ) / (Fintype.card Y : ℚ) := by
    simpa only [div_eq_mul_inv] using mul_le_mul_of_nonneg_right hc hnonneg
  linarith

-- Missing-source recovery with a finite leakage alphabet. This bounds recovery
-- of the source value itself, not secrecy of any compressed or later output.
theorem finite_candidate_cover_bound
    {W Index : Type} [Fintype W] [Fintype Index]
    (source : FiniteDistribution W) (delta : ℚ)
    (hmax : ∀ w, source.weight w ≤ delta)
    (event : W → Prop) (candidate : Index → W)
    (hcover : ∀ w, event w → ∃ i, candidate i = w) :
    average source (fun w => indicator (event w)) ≤
      (Fintype.card Index : ℚ) * delta := by
  classical
  let candidates : List W := (Finset.univ : Finset Index).toList.map candidate
  have hlength : candidates.length = Fintype.card Index := by
    simp [candidates, Finset.card_univ]
  calc
    average source (fun w => indicator (event w)) ≤
        average source (fun w => indicator (w ∈ candidates)) := by
      apply average_mono
      intro w
      apply indicator_mono
      intro hw
      obtain ⟨i, hi⟩ := hcover w hw
      exact List.mem_map.mpr ⟨i, by simp, hi⟩
    _ ≤ (candidates.length : ℚ) * delta :=
      average_list_bound source delta hmax candidates
    _ = (Fintype.card Index : ℚ) * delta := by rw [hlength]

theorem finite_leakage_guessing_bound
    {W Leakage : Type} [Fintype W] [Fintype Leakage]
    (source : FiniteDistribution W) (delta : ℚ)
    (hmax : ∀ w, source.weight w ≤ delta)
    (leak : W → Leakage) (guess : Leakage → W) :
    average source (fun w => indicator (guess (leak w) = w)) ≤
      (Fintype.card Leakage : ℚ) * delta := by
  exact finite_candidate_cover_bound source delta hmax
    (fun w => guess (leak w) = w) guess (fun w hw => ⟨leak w, hw⟩)

theorem finite_leakage_q_guessing_bound
    {W Leakage : Type} [Fintype W] [Fintype Leakage]
    (source : FiniteDistribution W) (delta : ℚ)
    (hmax : ∀ w, source.weight w ≤ delta)
    (leak : W → Leakage) (q : ℕ) (guesses : Leakage → Fin q → W) :
    average source (fun w => indicator (∃ i : Fin q, guesses (leak w) i = w)) ≤
      (Fintype.card Leakage : ℚ) * (q : ℚ) * delta := by
  have h := finite_candidate_cover_bound source delta hmax
    (fun w => ∃ i : Fin q, guesses (leak w) i = w)
    (fun p : Leakage × Fin q => guesses p.1 p.2)
    (fun w hw => by
      obtain ⟨i, hi⟩ := hw
      exact ⟨(leak w, i), hi⟩)
  simpa only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul] using h

-- Uniform function keys give exact one-time authentication against an arbitrary
-- attacker which sees one legitimate tag and chooses a different-message forgery.
theorem uniform_function_point
    {Message Tag : Type} [Fintype Message] [DecidableEq Message]
    [Fintype Tag] [Nonempty Tag] (message : Message) (tag : Tag) :
    uniformAverage (fun key : Message → Tag => indicator (tag = key message)) =
      1 / (Fintype.card Tag : ℚ) := by
  have hp := planting_joint_average message
    (fun p : (Message → Tag) × Tag => indicator (tag = p.1 message))
  have he :
      uniformAverage (fun key : Message → Tag => indicator (tag = key message)) =
        uniformAverage (fun fresh : Tag => indicator (tag = fresh)) := by
    simpa only [swapCoordinate, overwrite_at, uniformAverage_prod,
      uniformAverage_const] using hp.symm
  rw [he, uniformAverage_eq_average_uniform]
  exact uniform_singleton tag

noncomputable def oneTimeForgeryProbability
    {Message Tag : Type} [Fintype Message] [DecidableEq Message] [Fintype Tag]
    (message : Message) (attack : Tag → Message × Tag) : ℚ :=
  uniformAverage (fun key : Message → Tag =>
    indicator ((attack (key message)).2 = key (attack (key message)).1))

theorem one_time_random_function_authentication
    {Message Tag : Type} [Fintype Message] [DecidableEq Message]
    [Fintype Tag] [Nonempty Tag]
    (message : Message) (attack : Tag → Message × Tag)
    (hfresh : ∀ tag, (attack tag).1 ≠ message) :
    oneTimeForgeryProbability message attack = 1 / (Fintype.card Tag : ℚ) := by
  let outcome := fun key : Message → Tag =>
    indicator ((attack (key message)).2 = key (attack (key message)).1)
  change uniformAverage outcome = _
  calc
    uniformAverage outcome =
        uniformAverage (fun p : (Message → Tag) × Tag => outcome p.1) :=
      (uniformAverage_prod_left outcome).symm
    _ = uniformAverage (fun p : (Message → Tag) × Tag =>
        outcome (overwrite p.1 message p.2)) :=
      (planting_joint_average message (fun p => outcome p.1)).symm
    _ = uniformAverage (fun p : (Message → Tag) × Tag =>
        indicator ((attack p.2).2 = p.1 (attack p.2).1)) := by
      apply uniformAverage_congr
      intro p
      simp [outcome, overwrite, hfresh]
    _ = uniformAverage (fun tag : Tag =>
        uniformAverage (fun key : Message → Tag =>
          indicator ((attack tag).2 = key (attack tag).1))) := by
      rw [uniformAverage_prod]
      exact uniformAverage_commute _
    _ = 1 / (Fintype.card Tag : ℚ) := by
      simp only [uniform_function_point, uniformAverage_const]

-- A fresh uniform mask makes a fixed hash value's tag uniform, even if that
-- hash value is public. This alone is NOT a post-observation forgery theorem.
theorem fresh_tag_mask_uniform {n : ℕ}
    (hashValue claimedTag : Fin n → Bool) :
    uniformAverage (fun mask => indicator (claimedTag = xorWord hashValue mask)) =
      1 / (Fintype.card (Fin n → Bool) : ℚ) :=
  otp_ciphertext_point hashValue claimedTag

-- A successful allocation consumes exactly the requested number of key bits.
-- A request may represent payload pads, authentication material, or control reserve.
def consume : ℕ → List ℕ → Option ℕ
  | balance, [] => some balance
  | balance, amount :: rest =>
      if amount ≤ balance then consume (balance - amount) rest else none

theorem consumption_conservation (requests : List ℕ) (balance remaining : ℕ)
    (h : consume balance requests = some remaining) :
    remaining + requests.sum = balance := by
  induction requests generalizing balance remaining with
  | nil =>
      change some balance = some remaining at h
      have he : balance = remaining := Option.some.inj h
      simp [he]
  | cons amount rest ih =>
      by_cases ha : amount ≤ balance
      · rw [consume, if_pos ha] at h
        have hr := ih (balance - amount) remaining h
        simp only [List.sum_cons]
        calc
          remaining + (amount + rest.sum) = (remaining + rest.sum) + amount := by ring
          _ = (balance - amount) + amount := by rw [hr]
          _ = balance := Nat.sub_add_cancel ha
      · rw [consume, if_neg ha] at h
        cases h

theorem consumption_within_budget (requests : List ℕ) (balance remaining : ℕ)
    (h : consume balance requests = some remaining) :
    requests.sum ≤ balance := by
  calc
    requests.sum ≤ remaining + requests.sum := Nat.le_add_left _ _
    _ = balance := consumption_conservation requests balance remaining h

theorem insufficient_budget_rejects (balance amount : ℕ) (h : balance < amount) :
    consume balance [amount] = none := by
  simp [consume, Nat.not_le_of_gt h]

theorem no_overspending (requests : List ℕ) (balance remaining : ℕ)
    (hlarge : balance < requests.sum) :
    consume balance requests ≠ some remaining := by
  intro h
  exact (not_le_of_gt hlarge) (consumption_within_budget requests balance remaining h)

end PQRPhase2I

#print axioms PQRPhase2I.uniform_permutation_point
#print axioms PQRPhase2I.otp_correct
#print axioms PQRPhase2I.otp_uniform_payoff
#print axioms PQRPhase2I.otp_ciphertext_point
#print axioms PQRPhase2I.otp_message_independent
#print axioms PQRPhase2I.otp_arbitrary_source
#print axioms PQRPhase2I.two_share_reconstruction
#print axioms PQRPhase2I.single_share_uniform_payoff
#print axioms PQRPhase2I.two_compatible_openings
#print axioms PQRPhase2I.expansion_support_card_le
#print axioms PQRPhase2I.generated_support_probability
#print axioms PQRPhase2I.uniform_finset_probability
#print axioms PQRPhase2I.uniform_support_probability_lt_one
#print axioms PQRPhase2I.short_seed_has_support_distinguisher
#print axioms PQRPhase2I.support_distinguishing_gap
#print axioms PQRPhase2I.finite_candidate_cover_bound
#print axioms PQRPhase2I.finite_leakage_guessing_bound
#print axioms PQRPhase2I.finite_leakage_q_guessing_bound
#print axioms PQRPhase2I.uniform_function_point
#print axioms PQRPhase2I.one_time_random_function_authentication
#print axioms PQRPhase2I.fresh_tag_mask_uniform
#print axioms PQRPhase2I.consumption_conservation
#print axioms PQRPhase2I.consumption_within_budget
#print axioms PQRPhase2I.insufficient_budget_rejects
#print axioms PQRPhase2I.no_overspending

#eval Lean.versionString



/-
Concrete one-time polynomial authentication.

Append after PQR_Phase2I.lean. Both field elements of the key are fresh
and independently uniform for each record slot. The attacker is an
arbitrary function of one observed legitimate tag. Acceptance of a
different record is counted as a forgery; replay is not counted here.

This proof imposes no bound on the attacker's computation. Its one-time
key premise, injective record encoding and complete-view secret-resource
premise must match any deployment using the result.
-/

namespace PQRContinuation

open PQRPhase2FProbability PQRPhase2FPlanting PQRPhase2FAveraging
open PQRPhase2I

variable {F : Type} [Field F]

/-- A record polynomial has no message-controlled constant term. -/
def BoundedRecord (F : Type) [Field F] (d : ℕ) :=
  {p : Polynomial F // p.coeff 0 = 0 ∧ p.natDegree ≤ d}

/-- Coefficients listed from the coefficient of X upwards. The constant
    term is reserved for the fresh secret mask. -/
noncomputable def coefficientPolynomial : List F → Polynomial F
  | [] => 0
  | c :: rest => Polynomial.X * (Polynomial.C c + coefficientPolynomial rest)

theorem coefficient_polynomial_zero_constant (coeffs : List F) :
    (coefficientPolynomial coeffs).coeff 0 = 0 := by
  cases coeffs <;> simp [coefficientPolynomial]

theorem coefficient_polynomial_degree (coeffs : List F) :
    (coefficientPolynomial coeffs).natDegree ≤ coeffs.length := by
  induction coeffs with
  | nil => simp [coefficientPolynomial]
  | cons c rest ih =>
    simp only [coefficientPolynomial, List.length_cons]
    have hm := Polynomial.natDegree_mul_le
      (p := (Polynomial.X : Polynomial F))
      (q := Polynomial.C c + coefficientPolynomial rest)
    rw [Polynomial.natDegree_X, Polynomial.natDegree_C_add] at hm
    exact hm.trans (by simpa only [Nat.one_add] using Nat.succ_le_succ ih)

/-- Fixed-length coefficient lists have an injective polynomial encoding. -/
theorem coefficient_polynomial_injective_at_length
    (left right : List F) (hlen : left.length = right.length)
    (heq : coefficientPolynomial left = coefficientPolynomial right) :
    left = right := by
  induction left generalizing right with
  | nil =>
    cases right with
    | nil => rfl
    | cons y ys => cases hlen
  | cons x xs ih =>
    cases right with
    | nil => cases hlen
    | cons y ys =>
      have hinner : Polynomial.C x + coefficientPolynomial xs =
          Polynomial.C y + coefficientPolynomial ys := by
        apply Polynomial.isRegular_X.1
        exact heq
      have hxy : x = y := by
        have hc := congrArg (fun p : Polynomial F => p.coeff 0) hinner
        simpa only [Polynomial.coeff_add, Polynomial.coeff_C_zero,
          coefficient_polynomial_zero_constant, add_zero] using hc
      subst y
      have htail : coefficientPolynomial xs = coefficientPolynomial ys :=
        add_left_cancel hinner
      exact congrArg (List.cons x) (ih ys (Nat.succ.inj hlen) htail)

/-- High-order-first coefficients, matching a standard Horner loop followed
    by a final multiplication by the secret evaluation point. -/
noncomputable def encodeCoefficients {d : ℕ} (coeffs : List F) (hlen : coeffs.length = d) :
    BoundedRecord F d :=
  ⟨coefficientPolynomial coeffs.reverse,
    coefficient_polynomial_zero_constant _, by
      have h := coefficient_polynomial_degree (coeffs.reverse)
      simpa only [List.length_reverse, hlen] using h⟩

theorem encode_coefficients_injective {d : ℕ}
    (left right : List F) (hl : left.length = d) (hr : right.length = d)
    (heq : encodeCoefficients left hl = encodeCoefficients right hr) :
    left = right := by
  have hp : coefficientPolynomial left.reverse =
      coefficientPolynomial right.reverse := congrArg Subtype.val heq
  have hlen : left.reverse.length = right.reverse.length := by
    simp only [List.length_reverse, hl, hr]
  have hrev := coefficient_polynomial_injective_at_length _ _ hlen hp
  have h := congrArg List.reverse hrev
  simpa only [List.reverse_reverse] using h

theorem coefficient_polynomial_eval (coeffs : List F) (a : F) :
    (coefficientPolynomial coeffs).eval a =
      a * coeffs.foldr (fun c rest => c + a * rest) 0 := by
  induction coeffs with
  | nil => simp [coefficientPolynomial]
  | cons c rest ih =>
    simp only [coefficientPolynomial, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_add, Polynomial.eval_C, List.foldr_cons, ih]

theorem encode_coefficients_horner {d : ℕ}
    (coeffs : List F) (hlen : coeffs.length = d) (a : F) :
    (encodeCoefficients coeffs hlen).val.eval a =
      coeffs.foldl (fun acc c => acc * a + c) 0 * a := by
  change (coefficientPolynomial coeffs.reverse).eval a = _
  rw [coefficient_polynomial_eval, List.foldr_reverse]
  have heq : (fun acc c : F => c + a * acc) =
      (fun acc c : F => acc * a + c) := by
    funext acc c
    ring
  change a * coeffs.foldl (fun acc c : F => c + a * acc) 0 = _
  rw [heq, mul_comm]

/-- A fresh two-element key: evaluation point and additive tag mask. -/
def mac {d : ℕ} (record : BoundedRecord F d) (key : F × F) : F :=
  record.val.eval key.1 + key.2

theorem mac_correct {d : ℕ} (record : BoundedRecord F d) (key : F × F) :
    mac record key = record.val.eval key.1 + key.2 := rfl

def tagCoordinates (record : Polynomial F) : (F × F) ≃ (F × F) where
  toFun key := (key.1, record.eval key.1 + key.2)
  invFun view := (view.1, view.2 - record.eval view.1)
  left_inv key := by
    apply Prod.ext
    · rfl
    · dsimp
      ring
  right_inv view := by
    apply Prod.ext
    · rfl
    · dsimp
      ring

theorem observed_tag_in_coordinates {d : ℕ}
    (record : BoundedRecord F d) (view : F × F) :
    mac record ((tagCoordinates record.val).symm view) = view.2 := by
  dsimp [mac, tagCoordinates]
  ring

theorem different_records_difference_nonzero {d : ℕ}
    (original forged : BoundedRecord F d) (offset : F)
    (hfresh : forged ≠ original) :
    forged.val - original.val - Polynomial.C offset ≠ 0 := by
  intro hz
  have hc := congrArg (fun p : Polynomial F => p.coeff 0) hz
  have hoffset : offset = 0 := by
    simpa only [Polynomial.coeff_sub, Polynomial.coeff_C_zero,
      Polynomial.coeff_zero, original.property.1, forged.property.1,
      sub_self, zero_sub, neg_eq_zero] using hc
  have hp : forged.val = original.val := by
    simpa only [hoffset, Polynomial.C_0, sub_zero, sub_eq_zero] using hz
  exact hfresh (Subtype.ext hp)

theorem difference_degree_bound {d : ℕ}
    (original forged : BoundedRecord F d) (offset : F) :
    (forged.val - original.val - Polynomial.C offset).natDegree ≤ d := by
  rw [Polynomial.natDegree_sub_C]
  exact (Polynomial.natDegree_sub_le forged.val original.val).trans
    (max_le forged.property.2 original.property.2)

theorem polynomial_zero_probability_le [Fintype F]
    (p : Polynomial F) (hp : p ≠ 0) (d : ℕ) (hdegree : p.natDegree ≤ d) :
    uniformAverage (fun x : F => indicator (p.eval x = 0)) ≤
      (d : ℚ) / (Fintype.card F : ℚ) := by
  classical
  have hroots : p.roots.toFinset.card ≤ p.natDegree := by
    apply Polynomial.card_le_degree_of_subset_roots
    intro x hx
    exact Multiset.mem_toFinset.mp hx
  have hprob :
      uniformAverage (fun x : F => indicator (p.eval x = 0)) =
        uniformAverage (fun x : F => indicator (x ∈ p.roots.toFinset)) := by
    apply uniformAverage_congr
    intro x
    simp only [Multiset.mem_toFinset, Polynomial.mem_roots hp, Polynomial.IsRoot.def]
  rw [hprob, uniform_finset_probability]
  have hc : (p.roots.toFinset.card : ℚ) ≤ (d : ℚ) := by
    exact_mod_cast hroots.trans hdegree
  have hi : 0 ≤ (Fintype.card F : ℚ)⁻¹ :=
    inv_nonneg.mpr (Nat.cast_nonneg _)
  simpa only [div_eq_mul_inv] using mul_le_mul_of_nonneg_right hc hi

/-- Post-observation substitution with arbitrary, potentially unbounded,
    computation. A byte-for-byte replay is excluded from the success event. -/
def forgeryEvent {d : ℕ} (original : BoundedRecord F d)
    (attack : F → BoundedRecord F d × F) (key : F × F) : Prop :=
  let proposal := attack (mac original key)
  proposal.1 ≠ original ∧ proposal.2 = mac proposal.1 key

noncomputable def forgeryProbability [Fintype F] {d : ℕ}
    (original : BoundedRecord F d) (attack : F → BoundedRecord F d × F) : ℚ :=
  uniformAverage (fun key : F × F => indicator (forgeryEvent original attack key))

theorem forgery_event_in_coordinates {d : ℕ}
    (original : BoundedRecord F d) (attack : F → BoundedRecord F d × F)
    (view : F × F) :
    forgeryEvent original attack ((tagCoordinates original.val).symm view) ↔
      (attack view.2).1 ≠ original ∧
        ((attack view.2).1.val - original.val -
          Polynomial.C ((attack view.2).2 - view.2)).eval view.1 = 0 := by
  unfold forgeryEvent
  rw [observed_tag_in_coordinates]
  apply and_congr_right
  intro _
  have halgebra :
      ((attack view.2).1.val - original.val -
        Polynomial.C ((attack view.2).2 - view.2)).eval view.1 =
      mac (attack view.2).1 ((tagCoordinates original.val).symm view) -
        (attack view.2).2 := by
    simp only [Polynomial.eval_sub, Polynomial.eval_C]
    dsimp [mac, tagCoordinates]
    ring
  rw [halgebra, sub_eq_zero, eq_comm]

theorem polynomial_mac_forgery_bound [Fintype F] {d : ℕ}
    (original : BoundedRecord F d) (attack : F → BoundedRecord F d × F) :
    forgeryProbability original attack ≤
      (d : ℚ) / (Fintype.card F : ℚ) := by
  classical
  let outcome := fun key : F × F => indicator (forgeryEvent original attack key)
  change uniformAverage outcome ≤ _
  have hreindex : uniformAverage outcome =
      uniformAverage (fun view : F × F =>
        indicator ((attack view.2).1 ≠ original ∧
          ((attack view.2).1.val - original.val -
            Polynomial.C ((attack view.2).2 - view.2)).eval view.1 = 0)) := by
    calc
      uniformAverage outcome =
          uniformAverage (fun view : F × F =>
            outcome ((tagCoordinates original.val).symm view)) :=
        (uniformAverage_equiv (tagCoordinates original.val).symm outcome).symm
      _ = _ := by
        apply uniformAverage_congr
        intro view
        exact congrArg indicator (propext (forgery_event_in_coordinates original attack view))
  rw [hreindex, uniformAverage_prod, uniformAverage_commute]
  apply uniformAverage_le_const
  intro observed
  by_cases hfresh : (attack observed).1 ≠ original
  · have hpoint :
        uniformAverage (fun a : F =>
          indicator ((attack observed).1 ≠ original ∧
            ((attack observed).1.val - original.val -
              Polynomial.C ((attack observed).2 - observed)).eval a = 0)) =
        uniformAverage (fun a : F =>
          indicator (((attack observed).1.val - original.val -
            Polynomial.C ((attack observed).2 - observed)).eval a = 0)) := by
      apply uniformAverage_congr
      intro a
      exact congrArg indicator (propext (and_iff_right hfresh))
    rw [hpoint]
    exact polynomial_zero_probability_le _
      (different_records_difference_nonzero original (attack observed).1 _ hfresh) d
      (difference_degree_bound original (attack observed).1 _)
  · have hz :
        uniformAverage (fun a : F =>
          indicator ((attack observed).1 ≠ original ∧
            ((attack observed).1.val - original.val -
              Polynomial.C ((attack observed).2 - observed)).eval a = 0)) = 0 := by
      simp only [hfresh, false_and, indicator, if_false, uniformAverage_const]
    rw [hz]
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem polynomial_mac_forgery_bound_73 [Fintype F]
    (original : BoundedRecord F 73) (attack : F → BoundedRecord F 73 × F) :
    forgeryProbability original attack ≤
      73 / (Fintype.card F : ℚ) :=
  polynomial_mac_forgery_bound original attack

/-- An impersonation attempt that has not observed a tag for this fresh key
    succeeds with exactly one field element's uniform probability. -/
noncomputable def impersonationProbability [Fintype F] {d : ℕ}
    (record : BoundedRecord F d) (claimedTag : F) : ℚ :=
  uniformAverage (fun key : F × F => indicator (claimedTag = mac record key))

theorem polynomial_mac_impersonation [Fintype F] {d : ℕ}
    (record : BoundedRecord F d) (claimedTag : F) :
    impersonationProbability record claimedTag =
      1 / (Fintype.card F : ℚ) := by
  change uniformAverage (fun key : F × F =>
    indicator (claimedTag = (tagCoordinates record.val key).2)) = _
  rw [uniformAverage_equiv (tagCoordinates record.val)
    (fun view : F × F => indicator (claimedTag = view.2))]
  rw [uniformAverage_prod_right (X := F)
    (fun tag : F => indicator (claimedTag = tag)), uniformAverage_eq_average_uniform]
  exact uniform_singleton claimedTag

/-- The concrete 127-bit Mersenne prime used by the prototype. -/
def modulus : ℕ := 2 ^ 127 - 1

theorem modulus_prime : Nat.Prime modulus := by
  change (mersenne 127).Prime
  exact lucas_lehmer_sufficiency _ (by norm_num) (by norm_num)

instance modulusPrime : Fact (Nat.Prime modulus) := ⟨modulus_prime⟩

instance modulusNonzero : NeZero modulus := by
  constructor
  norm_num [modulus]

abbrev PrimeField := ZMod modulus

theorem prime_field_card : Fintype.card PrimeField = modulus := ZMod.card modulus

theorem fifteen_byte_chunk_fits : 2 ^ 120 < modulus := by
  norm_num [modulus]

def chunkToField (chunk : Fin (2 ^ 120)) : PrimeField := chunk.val

theorem chunk_to_field_injective : Function.Injective chunkToField := by
  intro left right heq
  have hleft : left.val < modulus := left.isLt.trans fifteen_byte_chunk_fits
  have hright : right.val < modulus := right.isLt.trans fifteen_byte_chunk_fits
  have h := congrArg ZMod.val heq
  change (left.val : ZMod modulus).val = (right.val : ZMod modulus).val at h
  rw [ZMod.val_nat_cast_of_lt hleft, ZMod.val_nat_cast_of_lt hright] at h
  exact Fin.ext h

theorem concrete_polynomial_mac_forgery_bound
    (original : BoundedRecord PrimeField 73)
    (attack : PrimeField → BoundedRecord PrimeField 73 × PrimeField) :
    forgeryProbability original attack ≤ 73 / (modulus : ℚ) := by
  simpa only [prime_field_card] using polynomial_mac_forgery_bound_73 original attack

theorem concrete_polynomial_mac_forgery_below_120_bits
    (original : BoundedRecord PrimeField 73)
    (attack : PrimeField → BoundedRecord PrimeField 73 × PrimeField) :
    forgeryProbability original attack < 1 / (2 ^ 120 : ℚ) := by
  apply lt_of_le_of_lt (concrete_polynomial_mac_forgery_bound original attack)
  norm_num [modulus]

end PQRContinuation

#print axioms PQRContinuation.coefficient_polynomial_zero_constant
#print axioms PQRContinuation.coefficient_polynomial_degree
#print axioms PQRContinuation.coefficient_polynomial_injective_at_length
#print axioms PQRContinuation.encode_coefficients_injective
#print axioms PQRContinuation.coefficient_polynomial_eval
#print axioms PQRContinuation.encode_coefficients_horner
#print axioms PQRContinuation.mac_correct
#print axioms PQRContinuation.observed_tag_in_coordinates
#print axioms PQRContinuation.different_records_difference_nonzero
#print axioms PQRContinuation.difference_degree_bound
#print axioms PQRContinuation.polynomial_zero_probability_le
#print axioms PQRContinuation.forgery_event_in_coordinates
#print axioms PQRContinuation.polynomial_mac_forgery_bound
#print axioms PQRContinuation.polynomial_mac_forgery_bound_73
#print axioms PQRContinuation.polynomial_mac_impersonation
#print axioms PQRContinuation.modulus_prime
#print axioms PQRContinuation.prime_field_card
#print axioms PQRContinuation.fifteen_byte_chunk_fits
#print axioms PQRContinuation.chunk_to_field_injective
#print axioms PQRContinuation.concrete_polynomial_mac_forgery_bound
#print axioms PQRContinuation.concrete_polynomial_mac_forgery_below_120_bits



/-
Adaptive fresh-slot continuation-authentication experiment.

Append after ContinuationCore.lean in the complete PQR development.
Each step draws a NEW independent uniform field-key pair. Before that draw,
the strategy chooses an attack mode from its accumulated state. In the
impersonation mode, the entire proposal is chosen before a tag is observed.
In the substitution mode, the legitimate record is chosen before that draw
and the forged proposal is chosen after its tag is observed. If no fresh forgery has yet
succeeded, next may incorporate the entire retired key as well as the tag.
Thus the experiment permits full disclosure of previous slot keys and
arbitrary adaptation, but never repeats an active slot key or discloses a
future key. The reference receiver's suspension after a failed relevant
verification restricts this more permissive experiment.

The following bounds are derived from polynomial_mac_forgery_bound, not
assumed as a per-round security hypothesis. There is no computation limit.
-/

namespace PQRContinuation

open PQRPhase2FProbability PQRPhase2FPlanting PQRPhase2FAveraging

variable {F : Type} [Field F] [Fintype F]

structure AdaptiveStrategy (F : Type) [Field F] (d : ℕ) (State : Type) where
  message : State → BoundedRecord F d
  attack : State → F → BoundedRecord F d × F
  impersonationProposal : State → Option (BoundedRecord F d × F) := fun _ => none
  next : State → F × F → F → State

/-- A history-selected mode: either impersonate before seeing a legitimate
    tag, or substitute a different record after observing its legitimate tag. -/
def adaptiveSlotEvent {d : ℕ} {State : Type}
    (strategy : AdaptiveStrategy F d State) (state : State) (key : F × F) : Prop :=
  match strategy.impersonationProposal state with
  | some proposal => proposal.2 = mac proposal.1 key
  | none => forgeryEvent (strategy.message state) (strategy.attack state) key

noncomputable def adaptiveSlotProbability {d : ℕ} {State : Type}
    (strategy : AdaptiveStrategy F d State) (state : State) : ℚ :=
  uniformAverage (fun key : F × F => indicator (adaptiveSlotEvent strategy state key))

theorem adaptive_slot_forgery_bound {d : ℕ} {State : Type} (hd : 1 ≤ d)
    (strategy : AdaptiveStrategy F d State) (state : State) :
    adaptiveSlotProbability strategy state ≤
      (d : ℚ) / (Fintype.card F : ℚ) := by
  classical
  cases hmode : strategy.impersonationProposal state with
  | none =>
      simpa only [adaptiveSlotProbability, adaptiveSlotEvent, hmode, forgeryProbability]
        using polynomial_mac_forgery_bound (strategy.message state) (strategy.attack state)
  | some proposal =>
      have heq : adaptiveSlotProbability strategy state =
          1 / (Fintype.card F : ℚ) := by
        simpa only [adaptiveSlotProbability, adaptiveSlotEvent, hmode,
          impersonationProbability] using polynomial_mac_impersonation proposal.1 proposal.2
      rw [heq]
      have hdq : (1 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd
      have hinv : 0 ≤ (Fintype.card F : ℚ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
      simpa only [div_eq_mul_inv, one_mul] using mul_le_mul_of_nonneg_right hdq hinv

/-- Probability of at least one fresh accepted forgery in n independent
    fresh-key slots, including tag-dependent proposals and adaptive histories. -/
noncomputable def adaptiveRisk {d : ℕ} {State : Type}
    (strategy : AdaptiveStrategy F d State) : ℕ → State → ℚ
  | 0, _ => 0
  | n + 1, state => by
      classical
      exact uniformAverage (fun key : F × F =>
        if adaptiveSlotEvent strategy state key then 1
        else adaptiveRisk strategy n
          (strategy.next state key (mac (strategy.message state) key)))

theorem adaptiveRisk_nonnegative {d : ℕ} {State : Type}
    (strategy : AdaptiveStrategy F d State) (n : ℕ) (state : State) :
    0 ≤ adaptiveRisk strategy n state := by
  classical
  induction n generalizing state with
  | zero => simp only [adaptiveRisk, le_refl]
  | succ n ih =>
      change 0 ≤ uniformAverage (fun key : F × F =>
        if adaptiveSlotEvent strategy state key then 1
        else adaptiveRisk strategy n
          (strategy.next state key (mac (strategy.message state) key)))
      have h := uniformAverage_mono (fun _ : F × F => (0 : ℚ))
        (fun key : F × F =>
          if adaptiveSlotEvent strategy state key then 1
          else adaptiveRisk strategy n
            (strategy.next state key (mac (strategy.message state) key))) (by
          intro key
          dsimp only
          split_ifs
          · norm_num
          · exact ih _)
      simpa only [uniformAverage_const] using h

theorem adaptiveRisk_le_one {d : ℕ} {State : Type}
    (strategy : AdaptiveStrategy F d State) (n : ℕ) (state : State) :
    adaptiveRisk strategy n state ≤ 1 := by
  classical
  induction n generalizing state with
  | zero => norm_num [adaptiveRisk]
  | succ n ih =>
      change uniformAverage (fun key : F × F =>
        if adaptiveSlotEvent strategy state key then 1
        else adaptiveRisk strategy n
          (strategy.next state key (mac (strategy.message state) key))) ≤ 1
      apply uniformAverage_le_const
      intro key
      split_ifs
      · exact le_refl 1
      · exact ih _

theorem adaptive_forgery_bound {d : ℕ} {State : Type} (hd : 1 ≤ d)
    (strategy : AdaptiveStrategy F d State) (n : ℕ) (state : State) :
    adaptiveRisk strategy n state ≤
      (n : ℚ) * ((d : ℚ) / (Fintype.card F : ℚ)) := by
  classical
  induction n generalizing state with
  | zero => simp only [adaptiveRisk, Nat.cast_zero, zero_mul, le_refl]
  | succ n ih =>
      let epsilon : ℚ := (d : ℚ) / (Fintype.card F : ℚ)
      have hepsilon : 0 ≤ epsilon :=
        div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      have hbudget : 0 ≤ (n : ℚ) * epsilon :=
        mul_nonneg (Nat.cast_nonneg _) hepsilon
      have hpoint (key : F × F) :
          (if adaptiveSlotEvent strategy state key then 1
          else adaptiveRisk strategy n
            (strategy.next state key (mac (strategy.message state) key))) ≤
          indicator (adaptiveSlotEvent strategy state key) +
            (n : ℚ) * epsilon := by
        by_cases h : adaptiveSlotEvent strategy state key
        · simpa only [h, if_true, indicator] using
            (le_add_of_nonneg_right hbudget : (1 : ℚ) ≤ 1 + (n : ℚ) * epsilon)
        · simpa only [h, if_false, indicator, zero_add] using
            ih (strategy.next state key (mac (strategy.message state) key))
      calc
        adaptiveRisk strategy (n + 1) state ≤
            uniformAverage (fun key : F × F =>
              indicator (adaptiveSlotEvent strategy state key) +
                (n : ℚ) * epsilon) := by
          exact uniformAverage_mono _ _ hpoint
        _ = adaptiveSlotProbability strategy state +
            (n : ℚ) * epsilon := by
          simp only [adaptiveSlotProbability, uniformAverage_eq_average_uniform,
            average_add, average_const]
        _ ≤ epsilon + (n : ℚ) * epsilon :=
          add_le_add_right
            (adaptive_slot_forgery_bound hd strategy state) _
        _ = ((n + 1 : ℕ) : ℚ) * ((d : ℚ) / (Fintype.card F : ℚ)) := by
          simp only [Nat.cast_add, Nat.cast_one]
          ring

theorem adaptive_forgery_bound_capped {d : ℕ} {State : Type} (hd : 1 ≤ d)
    (strategy : AdaptiveStrategy F d State) (n : ℕ) (state : State) :
    adaptiveRisk strategy n state ≤
      min 1 ((n : ℚ) * ((d : ℚ) / (Fintype.card F : ℚ))) := by
  exact le_min (adaptiveRisk_le_one strategy n state)
    (adaptive_forgery_bound hd strategy n state)

theorem adaptive_forgery_bound_73 {State : Type}
    (strategy : AdaptiveStrategy F 73 State) (n : ℕ) (state : State) :
    adaptiveRisk strategy n state ≤
      min 1 ((n : ℚ) * (73 / (Fintype.card F : ℚ))) :=
  adaptive_forgery_bound_capped (by norm_num) strategy n state

theorem concrete_adaptive_forgery_bound {State : Type}
    (strategy : AdaptiveStrategy PrimeField 73 State) (n : ℕ) (state : State) :
    adaptiveRisk strategy n state ≤
      min 1 ((n : ℚ) * (73 / (modulus : ℚ))) := by
  simpa only [prime_field_card] using adaptive_forgery_bound_73 strategy n state

/-- A rounded numerical corollary for at most 2^20 admitted fresh-key slots.
    This is the ideal-resource authentication term only. -/
theorem concrete_adaptive_forgery_below_100_bits {State : Type}
    (strategy : AdaptiveStrategy PrimeField 73 State) (n : ℕ) (state : State)
    (hbudget : n ≤ 2 ^ 20) :
    adaptiveRisk strategy n state < 1 / (2 ^ 100 : ℚ) := by
  have hbound : adaptiveRisk strategy n state ≤
      (n : ℚ) * (73 / (modulus : ℚ)) := by
    simpa only [prime_field_card] using
      adaptive_forgery_bound (by norm_num : 1 ≤ 73) strategy n state
  have hbudgetq : (n : ℚ) ≤ (2 ^ 20 : ℚ) := by exact_mod_cast hbudget
  have hnonnegative : 0 ≤ (73 : ℚ) / (modulus : ℚ) :=
    div_nonneg (by norm_num) (Nat.cast_nonneg _)
  apply lt_of_le_of_lt (hbound.trans
    (mul_le_mul_of_nonneg_right hbudgetq hnonnegative))
  norm_num [modulus]

end PQRContinuation

#print axioms PQRContinuation.adaptive_slot_forgery_bound
#print axioms PQRContinuation.adaptiveRisk_nonnegative
#print axioms PQRContinuation.adaptiveRisk_le_one
#print axioms PQRContinuation.adaptive_forgery_bound
#print axioms PQRContinuation.adaptive_forgery_bound_capped
#print axioms PQRContinuation.adaptive_forgery_bound_73

#print axioms PQRContinuation.concrete_adaptive_forgery_bound
#print axioms PQRContinuation.concrete_adaptive_forgery_below_100_bits
