import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Data.Fintype.BigOperators

/-! Definitions adapted from gokhanmergen/information-theory-problems,
    lean/InfoTheory/Core and lean/InfoTheory/Problems/TwoWayChannelCapacity.lean.
    Result and proof archive: https://doi.org/10.5281/zenodo.24618292 -/

namespace OMA.S_itp_two_way_channel_capacity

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

noncomputable def map (f : α → β) (P : ProbDist α) : ProbDist β := by
  classical
  exact
    { pmf := fun b => ∑ a : α, if f a = b then P.pmf a else 0
      nonneg := fun b => Finset.sum_nonneg (fun a _ => by split_ifs; exact P.nonneg a; exact le_rfl)
      sum_one := by
        rw [Finset.sum_comm]
        simp [P.sum_one] }

end ProbDist

noncomputable def shannonEntropy {α : Type*} [Fintype α] (P : ProbDist α) : ℝ :=
  ∑ a : α, negPLogP (P.pmf a)

noncomputable def condMutualInfo {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (P : ProbDist (α × β × γ)) : ℝ :=
  let Pxz : ProbDist (α × γ) := P.map (fun t => (t.1, t.2.2))
  let Pyz : ProbDist (β × γ) := P.map (fun t => (t.2.1, t.2.2))
  let Pz : ProbDist γ := P.map (fun t => t.2.2)
  shannonEntropy Pxz + shannonEntropy Pyz - shannonEntropy P - shannonEntropy Pz

structure DMC (α β : Type*) [Fintype α] [Fintype β] where
  trans : α → β → ℝ
  nonneg : ∀ x y, 0 ≤ trans x y
  sum_one : ∀ x, ∑ y : β, trans x y = 1

abbrev TwoWayChannel (X₁ X₂ Y₁ Y₂ : Type*)
    [Fintype X₁] [Fintype X₂] [Fintype Y₁] [Fintype Y₂] :=
  DMC (X₁ × X₂) (Y₁ × Y₂)

def IsTWCAchievable {X₁ X₂ Y₁ Y₂ : Type*}
    [Fintype X₁] [Fintype X₂] [Fintype Y₁] [Fintype Y₂]
    (W : TwoWayChannel X₁ X₂ Y₁ Y₂) (R₁ R₂ : ℝ) : Prop :=
  0 ≤ R₁ ∧ 0 ≤ R₂ ∧
  ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N,
    let M₁ := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₁)))
    let M₂ := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₂)))
    ∃ (enc₁ : ∀ i : Fin n, Fin M₁ → (Fin i.1 → Y₁) → X₁)
      (enc₂ : ∀ i : Fin n, Fin M₂ → (Fin i.1 → Y₂) → X₂)
      (dec₁ : Fin M₁ → (Fin n → Y₁) → Fin M₂)
      (dec₂ : Fin M₂ → (Fin n → Y₂) → Fin M₁),
      let transSeq (m₁ : Fin M₁) (m₂ : Fin M₂) (y : Fin n → Y₁ × Y₂) : ℝ :=
        ∏ i : Fin n,
          W.trans
            (enc₁ i m₁ (fun j => (y ⟨j.1, Nat.lt_trans j.2 i.2⟩).1),
             enc₂ i m₂ (fun j => (y ⟨j.1, Nat.lt_trans j.2 i.2⟩).2))
            (y i)
      let err := ((1 : ℝ) / ((M₁ * M₂ : ℕ) : ℝ)) *
        ∑ m₁ : Fin M₁, ∑ m₂ : Fin M₂, ∑ y : Fin n → Y₁ × Y₂,
          if dec₁ m₁ (fun i => (y i).1) ≠ m₂ ∨ dec₂ m₂ (fun i => (y i).2) ≠ m₁
          then transSeq m₁ m₂ y else 0
      err ≤ ε

def twcCapacityRegion {X₁ X₂ Y₁ Y₂ : Type*}
    [Fintype X₁] [Fintype X₂] [Fintype Y₁] [Fintype Y₂]
    (W : TwoWayChannel X₁ X₂ Y₁ Y₂) : Set (ℝ × ℝ) :=
  closure { p | IsTWCAchievable W p.1 p.2 }

/-- A `k`-step causal adaptive encoding strategy mapping past outputs to the next input. -/
abbrev CausalStrat (k : ℕ) (X Y : Type*) :=
  ∀ i : Fin k, (Fin i.1 → Y) → X

open Classical in
/-- Shannon's `k`-block strategy inner bound `G_k(W)` for a discrete memoryless two-way
    channel `W` (Shannon 1961, Theorem 1). For `k = 1` this reduces to Shannon's
    single-letter inner bound; as `k → ∞` its closure equals `twcCapacityRegion W`. -/
def twcKLetterInnerBound {X₁ X₂ Y₁ Y₂ : Type*}
    [Fintype X₁] [Fintype X₂] [Fintype Y₁] [Fintype Y₂]
    (k : ℕ) (W : TwoWayChannel X₁ X₂ Y₁ Y₂) : Set (ℝ × ℝ) :=
  closure { r | 0 ≤ r.1 ∧ 0 ≤ r.2 ∧
    ∃ (kQ : ℕ) (Pq : ProbDist (Fin kQ))
      (Ps₁ : Fin kQ → ProbDist (CausalStrat k X₁ Y₁))
      (Ps₂ : Fin kQ → ProbDist (CausalStrat k X₂ Y₂))
      (J : ProbDist (Fin kQ × CausalStrat k X₁ Y₁ × CausalStrat k X₂ Y₂ ×
        (Fin k → Y₁ × Y₂))),
      (∀ q s₁ s₂ y,
        J.pmf (q, s₁, s₂, y) =
          Pq.pmf q * (Ps₁ q).pmf s₁ * (Ps₂ q).pmf s₂ *
          ∏ i : Fin k,
            W.trans
              (s₁ i (fun j => (y ⟨j.1, Nat.lt_trans j.2 i.2⟩).1),
               s₂ i (fun j => (y ⟨j.1, Nat.lt_trans j.2 i.2⟩).2))
              (y i)) ∧
      r.1 ≤ (1 / (k : ℝ)) *
        condMutualInfo (J.map (fun t => (t.2.1, (fun i => (t.2.2.2 i).2), (t.2.2.1, t.1)))) ∧
      r.2 ≤ (1 / (k : ℝ)) *
        condMutualInfo (J.map (fun t => (t.2.2.1, (fun i => (t.2.2.2 i).1), (t.2.1, t.1)))) }

theorem main :
    ∃ (W : TwoWayChannel (Fin 4) (Fin 4) (Fin 8) (Fin 8)) (δ : ℝ),
    0 < δ ∧ ((1 : ℝ), (1 : ℝ)) ∈ twcCapacityRegion W ∧
    ∀ k : ℕ, 0 < k → ∀ r ∈ twcKLetterInnerBound k W, r.1 + r.2 ≤ 2 - δ / (k : ℝ) := by sorry

end OMA.S_itp_two_way_channel_capacity
