import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Data.Fintype.BigOperators

/-! Definitions adapted from gokhanmergen/information-theory-problems,
    lean/InfoTheory/Core and lean/InfoTheory/Problems/HypercontractivityRibbonDiscrete.lean.
    Result and proof archive: https://doi.org/10.5281/zenodo.24618301 -/

namespace OMA.S_itp_hypercontractivity_ribbon_discrete_one_coordinate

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

noncomputable def uniform [Nonempty α] : ProbDist α where
  pmf := fun _ => (1 : ℝ) / (Fintype.card α : ℝ)
  nonneg := fun _ => by positivity
  sum_one := by
    have hcard : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp [hcard]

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

def AbsCont {α : Type*} [Fintype α] (P Q : ProbDist α) : Prop :=
  ∀ a : α, Q.pmf a = 0 → P.pmf a = 0

noncomputable def klDivergence {α : Type*} [Fintype α] (P Q : ProbDist α) : ℝ :=
  ∑ a : α, if P.pmf a ≤ 0 then 0 else P.pmf a * log2 (P.pmf a / Q.pmf a)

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

noncomputable def qarySC (q : ℕ) (hq : 2 ≤ q) (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    DMC (Fin q) (Fin q) where
  trans := fun x y => if y = x then 1 - α else α / ((q : ℝ) - 1)
  nonneg := fun x y => by
    split_ifs
    · linarith
    · apply div_nonneg h0
      have : (2 : ℝ) ≤ (q : ℝ) := Nat.ofNat_le_cast.mpr hq
      linarith
  sum_one := fun x => by
    have hq1 : (q : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ (q : ℝ) := Nat.ofNat_le_cast.mpr hq
      linarith
    have hsplit : ∑ y : Fin q, (if y = x then 1 - α else α / ((q : ℝ) - 1)) =
        (1 - α) + ∑ y ∈ Finset.univ.erase x, (α / ((q : ℝ) - 1)) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x)]
      congr 1
      · simp
      · refine Finset.sum_congr rfl (fun y hy => ?_)
        simp [Finset.ne_of_mem_erase hy]
    rw [hsplit, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ x),
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hcast : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
    rw [hcast, mul_div_cancel₀ _ hq1]; ring

def inFullHypercontractivityRibbon {X Y : Type*} [Fintype X] [Fintype Y]
    (P : ProbDist (X × Y)) (p q : ℝ) : Prop :=
  1 < p ∧ p ≤ q ∧
  ∀ (Q : ProbDist (X × Y)),
    AbsCont Q P →
    (1 / p) * klDivergence Q.fst P.fst + (1 - 1 / q) * klDivergence Q.snd P.snd ≤
      klDivergence Q P

noncomputable def uniformNorm {m : ℕ} [Nonempty (Fin m)] (p : ℝ) (f : Fin m → ℝ) : ℝ :=
  (∑ x, ProbDist.uniform.pmf x * (f x) ^ p) ^ (1 / p)

theorem main :
    ∀ (m : ℕ) [Nonempty (Fin m)] (hm : 3 ≤ m) (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1)
    (i : Fin m) (p q : ℝ), 1 < p → p ≤ q →
    let W := qarySC m (by omega) α h0 h1
    inFullHypercontractivityRibbon (W.joint ProbDist.uniform) p q ↔
      ∀ f : Fin m → ℝ, (∀ x, 0 ≤ f x) → (∀ j, j ≠ i → ∀ k, k ≠ i → f j = f k) →
        uniformNorm q (fun y => ∑ x, W.trans x y * f x) ≤ uniformNorm p f := by sorry

end OMA.S_itp_hypercontractivity_ribbon_discrete_one_coordinate
