import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Data.Fintype.BigOperators

/-! Definitions adapted from gokhanmergen/information-theory-problems,
    lean/InfoTheory/Core and lean/InfoTheory/Problems/PoissonChannelDiscreteCapacity.lean.
    Result and proof archive: https://doi.org/10.5281/zenodo.24618297 -/

namespace OMA.S_itp_poisson_channel_discrete_capacity_original_square_root

open scoped BigOperators

noncomputable def log2 (x : ℝ) : ℝ := Real.log x / Real.log 2

noncomputable def negPLogP (p : ℝ) : ℝ :=
  if p ≤ 0 then 0 else -p * log2 p

structure ProbDist (α : Type*) [Fintype α] where
  pmf : α → ℝ
  nonneg : ∀ a, 0 ≤ pmf a
  sum_one : ∑ a : α, pmf a = 1

/-- Elementary factorial helper `n!` (self-contained). -/
def fact : ℕ → ℕ
  | 0 => 1
  | n + 1 => (n + 1) * fact n

/-- Poisson transition PMF `W_{λ₀}(y | x) = e^{-(x + λ₀)} (x + λ₀)^y / y!` for `y : ℕ`. -/
noncomputable def poissonTrans (lam₀ x : ℝ) (y : ℕ) : ℝ :=
  Real.exp (-(x + lam₀)) * (x + lam₀) ^ y / (fact y : ℝ)

/-- Mutual information `I(X; Y)` (in bits) across the discrete-time Poisson channel with
    dark current `λ₀` for a `k`-point discrete input distribution with support points
    `pts : Fin k → ℝ` and probabilities `w : ProbDist (Fin k)`. -/
noncomputable def dtpcDiscreteMI (lam₀ : ℝ) (k : ℕ) (pts : Fin k → ℝ) (w : ProbDist (Fin k)) : ℝ :=
  let py (y : ℕ) : ℝ := ∑ i : Fin k, w.pmf i * poissonTrans lam₀ (pts i) y
  let hY : ℝ := ∑' y : ℕ, negPLogP (py y)
  let hYgivenX : ℝ := ∑ i : Fin k, w.pmf i *
    ∑' y : ℕ, negPLogP (poissonTrans lam₀ (pts i) y)
  hY - hYgivenX

/-- Capacity `C_DTPC(λ₀, A, μ)` of the peak- and average-power-constrained discrete-time
    Poisson channel over all finitely supported distributions on `[0, A]` with mean `≤ μ`
    (equals the full capacity over all Borel distributions on `[0, A]` by Shamai 1990). -/
noncomputable def dtpcCapacity (lam₀ A mu : ℝ) : ℝ :=
  sSup { r : ℝ | ∃ (k : ℕ) (pts : Fin k → ℝ) (w : ProbDist (Fin k)),
    (∀ i : Fin k, 0 ≤ pts i ∧ pts i ≤ A) ∧
    (∑ i : Fin k, w.pmf i * pts i) ≤ mu ∧
    r = dtpcDiscreteMI lam₀ k pts w }

open Filter

theorem main :
    ∀ B : ℝ, ∀ᶠ m : ℕ in atTop, ∀ (k : ℕ) (pts : Fin k → ℝ) (w : ProbDist (Fin k)),
    (∀ i, 0 ≤ pts i ∧ pts i ≤ (m : ℝ)^2) →
    dtpcDiscreteMI 0 k pts w = dtpcCapacity 0 ((m : ℝ)^2) ((m : ℝ)^2) →
    B * (2 * (m : ℝ)) < (k : ℝ) := by sorry

end OMA.S_itp_poisson_channel_discrete_capacity_original_square_root
