import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Data.Fintype.BigOperators

/-! Definitions adapted from gokhanmergen/information-theory-problems,
    lean/InfoTheory/Core and lean/InfoTheory/Problems/ZeroErrorFeedbackVariableLength.lean.
    Result and proof archive: https://doi.org/10.5281/zenodo.24618303 -/

namespace OMA.S_itp_zero_error_feedback_variable_length

open scoped BigOperators

noncomputable def log2 (x : ℝ) : ℝ := Real.log x / Real.log 2

noncomputable def negPLogP (p : ℝ) : ℝ :=
  if p ≤ 0 then 0 else -p * log2 p

structure ProbDist (α : Type*) [Fintype α] where
  pmf : α → ℝ
  nonneg : ∀ a, 0 ≤ pmf a
  sum_one : ∑ a : α, pmf a = 1

namespace ProbDist

variable {α β : Type*} [Fintype α] [Fintype β]

def fst (P : ProbDist (α × β)) : ProbDist α where
  pmf := fun a => ∑ b : β, P.pmf (a, b)
  nonneg := fun a => Finset.sum_nonneg (fun b _ => P.nonneg (a, b))
  sum_one := by
    rw [← Fintype.sum_prod_type']
    exact P.sum_one

def snd (P : ProbDist (α × β)) : ProbDist β where
  pmf := fun b => ∑ a : α, P.pmf (a, b)
  nonneg := fun b => Finset.sum_nonneg (fun a _ => P.nonneg (a, b))
  sum_one := by
    rw [Finset.sum_comm, ← Fintype.sum_prod_type']
    exact P.sum_one

end ProbDist

noncomputable def shannonEntropy {α : Type*} [Fintype α] (P : ProbDist α) : ℝ :=
  ∑ a : α, negPLogP (P.pmf a)

noncomputable def mutualInfo {α β : Type*} [Fintype α] [Fintype β] (P : ProbDist (α × β)) : ℝ :=
  shannonEntropy P.fst + shannonEntropy P.snd - shannonEntropy P

structure DMC (α β : Type*) [Fintype α] [Fintype β] where
  trans : α → β → ℝ
  nonneg : ∀ x y, 0 ≤ trans x y
  sum_one : ∀ x, ∑ y : β, trans x y = 1

def DMC.joint {α β : Type*} [Fintype α] [Fintype β]
    (W : DMC α β) (P : ProbDist α) : ProbDist (α × β) where
  pmf := fun xy => P.pmf xy.1 * W.trans xy.1 xy.2
  nonneg := fun xy => mul_nonneg (P.nonneg xy.1) (W.nonneg xy.1 xy.2)
  sum_one := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, W.sum_one, mul_one, P.sum_one]

noncomputable def DMC.mutualInfo {α β : Type*} [Fintype α] [Fintype β]
    (W : DMC α β) (P : ProbDist α) : ℝ :=
  OMA.S_itp_zero_error_feedback_variable_length.mutualInfo (W.joint P)

noncomputable def DMC.capacity {α β : Type*} [Fintype α] [Fintype β] (W : DMC α β) : ℝ :=
  sSup { r : ℝ | ∃ P : ProbDist α, r = W.mutualInfo P }

/-- Predicate that `y : Fin t → β` is a first-stopping output trajectory under causal
    stopping rule `stop`: it stops at time `t` and at no earlier time `s < t`. -/
def IsStopPath {β : Type*} (stop : ∀ t : ℕ, (Fin t → β) → Bool)
    (t : ℕ) (y : Fin t → β) : Prop :=
  stop t y = true ∧
  ∀ s : Fin t, stop s.1 (fun j => y ⟨j.1, Nat.lt_trans j.2 s.2⟩) = false

/-- Transition probability of output prefix `y : Fin t → β` given message `m : Fin M`
    under causal feedback encoder `enc` over DMC `W`. -/
noncomputable def pathProb {α β : Type*} [Fintype α] [Fintype β]
    (W : DMC α β) {M : ℕ} (enc : ∀ t : ℕ, Fin M → (Fin t → β) → α)
    (m : Fin M) (t : ℕ) (y : Fin t → β) : ℝ :=
  ∏ i : Fin t, W.trans (enc i.1 m (fun j => y ⟨j.1, Nat.lt_trans j.2 i.2⟩)) (y i)

open Classical in
/-- A zero-error variable-length feedback (VLF) code for `M` messages over `W`:
    terminates almost surely with **finite expected stopping time** (`Summable`) for every
    message `m` (preventing infinite-`E[τ]` codes from getting `tsum = 0`), and decodes
    with zero error on every reachable stopping trajectory. -/
def IsZeroErrorVLFCode {α β : Type*} [Fintype α] [Fintype β]
    (W : DMC α β) (M : ℕ)
    (enc : ∀ t : ℕ, Fin M → (Fin t → β) → α)
    (stop : ∀ t : ℕ, (Fin t → β) → Bool)
    (dec : ∀ t : ℕ, (Fin t → β) → Fin M) : Prop :=
  (∀ m : Fin M,
    Summable (fun t : ℕ => ∑ y : Fin t → β,
      if IsStopPath stop t y then pathProb W enc m t y else 0)) ∧
  (∀ m : Fin M,
    ∑' t : ℕ, ∑ y : Fin t → β,
      (if IsStopPath stop t y then pathProb W enc m t y else 0) = 1) ∧
  (∀ m : Fin M,
    Summable (fun t : ℕ => (t : ℝ) * ∑ y : Fin t → β,
      if IsStopPath stop t y then pathProb W enc m t y else 0)) ∧
  (∀ (m : Fin M) (t : ℕ) (y : Fin t → β),
    IsStopPath stop t y → 0 < pathProb W enc m t y → dec t y = m)

open Classical in
/-- Expected stopping time `E[τ]` of a VLF code under equiprobable messages in `Fin M`. -/
noncomputable def expectedStopTime {α β : Type*} [Fintype α] [Fintype β]
    (W : DMC α β) (M : ℕ)
    (enc : ∀ t : ℕ, Fin M → (Fin t → β) → α)
    (stop : ∀ t : ℕ, (Fin t → β) → Bool) : ℝ :=
  ((1 : ℝ) / (M : ℝ)) * ∑ m : Fin M,
    ∑' t : ℕ, (t : ℝ) * ∑ y : Fin t → β,
      (if IsStopPath stop t y then pathProb W enc m t y else 0)

theorem main :
    ∀ (kX kY : ℕ), 0 < kX → 0 < kY →
    ∀ (W : DMC (Fin kX) (Fin kY)),
      0 < W.capacity →
      (∃ (x₁ x₂ : Fin kX) (y : Fin kY), 0 < W.trans x₁ y ∧ W.trans x₂ y = 0) →
      ∃ C₀ : ℝ, ∀ M : ℕ, 2 ≤ M →
        ∃ (enc : ∀ t : ℕ, Fin M → (Fin t → Fin kY) → Fin kX)
          (stop : ∀ t : ℕ, (Fin t → Fin kY) → Bool)
          (dec : ∀ t : ℕ, (Fin t → Fin kY) → Fin M),
          IsZeroErrorVLFCode W M enc stop dec ∧
          expectedStopTime W M enc stop ≤ log2 (M : ℝ) / W.capacity + C₀ := by sorry

end OMA.S_itp_zero_error_feedback_variable_length
