import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Matrix.Basic
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Matrix.Spectrum

/-! Definitions adapted from gokhanmergen/information-theory-problems,
    lean/InfoTheory/Core and lean/InfoTheory/Problems/QuantumSquashedEntanglementFaithfulness.lean.
    Result and proof archive: https://doi.org/10.5281/zenodo.24618305 -/

namespace OMA.S_itp_quantum_squashed_entanglement_faithfulness

open scoped BigOperators Matrix ComplexOrder

noncomputable def log2 (x : ℝ) : ℝ := Real.log x / Real.log 2

noncomputable def negPLogP (p : ℝ) : ℝ :=
  if p ≤ 0 then 0 else -p * log2 p

structure ProbDist (α : Type*) [Fintype α] where
  pmf : α → ℝ
  nonneg : ∀ a, 0 ≤ pmf a
  sum_one : ∑ a : α, pmf a = 1

structure DensityMatrix (d : ℕ) where
  mat : Matrix (Fin d) (Fin d) ℂ
  posSemidef : mat.PosSemidef
  trace_one : mat.trace = 1

noncomputable def vonNeumannEntropy {d : ℕ} (ρ : DensityMatrix d) : ℝ :=
  ∑ i : Fin d, negPLogP (ρ.posSemidef.isHermitian.eigenvalues i)

noncomputable def matEntropy {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) : ℝ := by
  classical
  exact if h : M.IsHermitian then ∑ i : Fin d, negPLogP (h.eigenvalues i) else 0

def kronMat {m₁ n₁ m₂ n₂ : ℕ}
    (A : Matrix (Fin m₁) (Fin n₁) ℂ) (B : Matrix (Fin m₂) (Fin n₂) ℂ) :
    Matrix (Fin (m₁ * m₂)) (Fin (n₁ * n₂)) ℂ :=
  Matrix.of fun i j =>
    let hm : 0 < m₂ := Nat.pos_of_ne_zero (fun h => by subst h; exact Nat.not_lt_zero _ i.2)
    let hn : 0 < n₂ := Nat.pos_of_ne_zero (fun h => by subst h; exact Nat.not_lt_zero _ j.2)
    A ⟨i.1 / m₂, Nat.div_lt_of_lt_mul (by have := i.2; nlinarith)⟩
      ⟨j.1 / n₂, Nat.div_lt_of_lt_mul (by have := j.2; nlinarith)⟩ *
    B ⟨i.1 % m₂, Nat.mod_lt _ hm⟩ ⟨j.1 % n₂, Nat.mod_lt _ hn⟩

def IsSeparable {dA dB : ℕ} (ρ : DensityMatrix (dA * dB)) : Prop :=
  ∃ (m : ℕ) (P : ProbDist (Fin m)) (σA : Fin m → DensityMatrix dA) (σB : Fin m → DensityMatrix dB),
    ρ.mat = ∑ k : Fin m, (P.pmf k : ℂ) • kronMat (σA k).mat (σB k).mat

def partialTraceB {dA dB : ℕ} (ρ : Matrix (Fin (dA * dB)) (Fin (dA * dB)) ℂ) :
    Matrix (Fin dA) (Fin dA) ℂ :=
  Matrix.of fun a₁ a₂ =>
    ∑ b : Fin dB,
      ρ ⟨a₁.1 * dB + b.1, by
          calc a₁.1 * dB + b.1 < a₁.1 * dB + dB := Nat.add_lt_add_left b.2 _
            _ = (a₁.1 + 1) * dB := by ring
            _ ≤ dA * dB := Nat.mul_le_mul_right dB a₁.2⟩
        ⟨a₂.1 * dB + b.1, by
          calc a₂.1 * dB + b.1 < a₂.1 * dB + dB := Nat.add_lt_add_left b.2 _
            _ = (a₂.1 + 1) * dB := by ring
            _ ≤ dA * dB := Nat.mul_le_mul_right dB a₂.2⟩

def partialTraceA {dA dB : ℕ} (ρ : Matrix (Fin (dA * dB)) (Fin (dA * dB)) ℂ) :
    Matrix (Fin dB) (Fin dB) ℂ :=
  Matrix.of fun b₁ b₂ =>
    ∑ a : Fin dA,
      ρ ⟨a.1 * dB + b₁.1, by
          calc a.1 * dB + b₁.1 < a.1 * dB + dB := Nat.add_lt_add_left b₁.2 _
            _ = (a.1 + 1) * dB := by ring
            _ ≤ dA * dB := Nat.mul_le_mul_right dB a.2⟩
        ⟨a.1 * dB + b₂.1, by
          calc a.1 * dB + b₂.1 < a.1 * dB + dB := Nat.add_lt_add_left b₂.2 _
            _ = (a.1 + 1) * dB := by ring
            _ ≤ dA * dB := Nat.mul_le_mul_right dB a.2⟩

noncomputable def squashedEntanglement {dA dB : ℕ} (ρ : DensityMatrix (dA * dB)) : ℝ :=
  (1 / 2 : ℝ) * sInf { r : ℝ | ∃ (dE : ℕ) (σ : DensityMatrix (dA * dB * dE)),
    partialTraceB σ.mat = ρ.mat ∧
    let σAE := partialTraceA (Matrix.of fun (i : Fin (dB * (dA * dE))) (j : Fin (dB * (dA * dE))) =>
      let b₁ := i.1 / (dA * dE); let ae₁ := i.1 % (dA * dE); let a₁ := ae₁ / dE; let e₁ := ae₁ % dE
      let b₂ := j.1 / (dA * dE); let ae₂ := j.1 % (dA * dE); let a₂ := ae₂ / dE; let e₂ := ae₂ % dE
      let idx₁ := (a₁ * dB + b₁) * dE + e₁
      let idx₂ := (a₂ * dB + b₂) * dE + e₂
      if h₁ : idx₁ < dA * dB * dE then
        if h₂ : idx₂ < dA * dB * dE then σ.mat ⟨idx₁, h₁⟩ ⟨idx₂, h₂⟩ else 0
      else 0)
    let σBE := partialTraceA (Matrix.of fun (i : Fin (dA * (dB * dE))) (j : Fin (dA * (dB * dE))) =>
      let h₁ : i.1 < dA * dB * dE := by simpa [mul_assoc] using i.2
      let h₂ : j.1 < dA * dB * dE := by simpa [mul_assoc] using j.2
      σ.mat ⟨i.1, h₁⟩ ⟨j.1, h₂⟩)
    let σE := partialTraceA σ.mat
    r = matEntropy σAE + matEntropy σBE - vonNeumannEntropy σ - matEntropy σE }

noncomputable def traceDistance {d : ℕ} (ρ σ : DensityMatrix d) : ℝ := by
  classical
  exact (1 / 2 : ℝ) *
    if h : (ρ.mat - σ.mat).IsHermitian then ∑ i : Fin d, |h.eigenvalues i| else 0

theorem main :
    ∀ (dA dB : ℕ) (ρ : DensityMatrix (dA * dB)),
      0 < dA → 0 < dB →
      ∃ (σ : DensityMatrix (dA * dB)),
        @IsSeparable dA dB σ ∧
        ((1 / (6 * Real.log 2)) / ((min dA dB : ℕ) : ℝ)) * (traceDistance ρ σ) ^ 2 ≤ @squashedEntanglement dA dB ρ := by sorry

end OMA.S_itp_quantum_squashed_entanglement_faithfulness
