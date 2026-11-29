import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Data.Fintype.BigOperators

/-! Definitions adapted from gokhanmergen/information-theory-problems,
    lean/InfoTheory/Core and lean/InfoTheory/Problems/MrsGerberGeneral.lean.
    Result and proof archive: https://doi.org/10.5281/zenodo.24618281 -/

namespace OMA.S_itp_mrs_gerber_general_prime_three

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

def prod (P : ProbDist α) (Q : ProbDist β) : ProbDist (α × β) where
  pmf := fun ab => P.pmf ab.1 * Q.pmf ab.2
  nonneg := fun ab => mul_nonneg (P.nonneg ab.1) (Q.nonneg ab.2)
  sum_one := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, Q.sum_one, mul_one, P.sum_one]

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

noncomputable def sumEntropy (admissible : ℝ → ℝ → Prop) (u v : ℝ) : ℝ :=
  sInf {r : ℝ | ∃ P Q : ProbDist (Fin 3),
    admissible u (shannonEntropy P) ∧ admissible v (shannonEntropy Q) ∧
    r = shannonEntropy ((P.prod Q).map (fun xy =>
      (⟨(xy.1.1 + xy.2.1) % 3, Nat.mod_lt _ (by decide : 0 < 3)⟩ : Fin 3)))}

theorem main :
    let h := log2 3
    let v := h - 1/3
    let t : ℝ := 1/1000000
    let fails := fun (a : ℝ → ℝ → Prop) =>
      t * sumEntropy a v v + (1-t) * sumEntropy a h v < sumEntropy a (t*v + (1-t)*h) v
    fails (· ≤ ·) ∧ fails (· = ·) := by sorry

end OMA.S_itp_mrs_gerber_general_prime_three
