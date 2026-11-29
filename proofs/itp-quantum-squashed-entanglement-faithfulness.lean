import OMAStatements.S_itp_quantum_squashed_entanglement_faithfulness
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Data.Set.Card
import Mathlib.Data.Matrix.Basis
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Data.Matrix.Block
import Mathlib.Topology.Sion
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Module
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

namespace Matrix
def reindexStarAlgEquiv (R A : Type*) {m n : Type*} [Semiring R] [Fintype n] [Fintype m]
    [DecidableEq m] [DecidableEq n] [NonUnitalNonAssocSemiring A] [Module R A] [Star A]
    (e : m ≃ n) : Matrix m m A ≃⋆ₐ[R] Matrix n n A where
  __ := reindexRingEquiv A e
  __ := reindexLinearEquiv R A e e
  map_star' _ := rfl
end Matrix

open OMA.S_itp_quantum_squashed_entanglement_faithfulness

namespace InfoTheory
noncomputable def UniversalBound (c : ℝ) : Prop :=
    ∀ (dA dB : ℕ) (ρ : DensityMatrix (dA * dB)),
      0 < dA → 0 < dB →
      ∃ (σ : DensityMatrix (dA * dB)),
        @IsSeparable dA dB σ ∧
        (c / ((min dA dB : ℕ) : ℝ)) * (traceDistance ρ σ) ^ 2 ≤ @squashedEntanglement dA dB ρ

noncomputable def ProbDist.uniform {α : Type*} [Fintype α] [Nonempty α] : OMA.S_itp_quantum_squashed_entanglement_faithfulness.ProbDist α where
  pmf := fun _ => (1 : ℝ) / (Fintype.card α : ℝ)
  nonneg := fun _ => by positivity
  sum_one := by
    have hcard : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp [hcard]
noncomputable def klDivergence {α : Type*} [Fintype α] (P Q : ProbDist α) : ℝ :=
  ∑ a : α, if P.pmf a ≤ 0 then 0 else P.pmf a * log2 (P.pmf a / Q.pmf a)

def AbsCont {α : Type*} [Fintype α] (P Q : ProbDist α) : Prop :=
  ∀ a : α, Q.pmf a = 0 → P.pmf a = 0

open Classical in
noncomputable def klDivergenceEReal {α : Type*} [Fintype α] (P Q : ProbDist α) : EReal :=
  if AbsCont P Q then (klDivergence P Q : EReal) else ⊤

end InfoTheory

-- Source: CompactSep.lean
section
open scoped BigOperators Matrix Kronecker ComplexOrder
open Set

namespace InfoTheory.QuantumFaithfulness

abbrev QMat (d : ℕ) := Matrix (Fin d) (Fin d) ℂ

/-- The set of unentangled product states, represented by their matrices. -/
def productMatrices (a b : ℕ) : Set (QMat (a * b)) :=
  {M | ∃ (A : DensityMatrix a) (B : DensityMatrix b), kronMat A.mat B.mat = M}

theorem isSeparable_iff_mem_hull {a b : ℕ} (ρ : DensityMatrix (a * b)) :
    @IsSeparable a b ρ ↔ ρ.mat ∈ convexHull ℝ (productMatrices a b) := by
  classical
  constructor
  · rintro ⟨m, p, A, B, h⟩
    exact mem_convexHull_of_exists_fintype p.pmf (fun i ↦ kronMat (A i).mat (B i).mat)
      p.nonneg p.sum_one (fun i ↦ ⟨A i, B i, rfl⟩) h.symm
  · intro h
    obtain ⟨ι, _, w, z, hw, hw', hz, hz'⟩ := mem_convexHull_iff_exists_fintype.mp h
    choose A B hAB using hz
    let e := (Fintype.equivFin ι).symm
    refine ⟨_, ⟨fun i ↦ w (e i), fun i ↦ hw _, (e.sum_comp w).trans hw'⟩,
      A ∘ e, B ∘ e, ?_⟩
    change ρ.mat = ∑ i, (w (e i)) • kronMat (A (e i)).mat (B (e i)).mat
    simp_rw [hAB]
    exact ((e.sum_comp fun i ↦ w i • z i).trans hz').symm

private def blends {E : Type} [AddCommGroup E] [Module ℝ E]
    (s : Set E) (n : ℕ) : Set E :=
  range (fun p : (stdSimplex ℝ (Fin n)) × (Fin n → s) ↦ ∑ i, p.1.val i • (p.2 i).val)

/-- Finite-dimensional Carathéodory reduction expressed using only finitely many
compact parameter spaces. -/
theorem isCompact_finiteDimensional_convexHull {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {s : Set E} (hs : IsCompact s) :
    IsCompact (convexHull ℝ s) := by
  classical
  have : CompactSpace s := isCompact_iff_compactSpace.mp hs
  let N := Module.finrank ℝ E + 2
  have h : convexHull ℝ s = ⋃ n : Fin N, blends s n.val := by
    ext x
    constructor
    · intro hx
      obtain ⟨ι, _, z, w, hz, hi, hw, hw', hx'⟩ := eq_pos_convex_span_of_mem_convexHull hx
      let e := (Fintype.equivFin ι).symm
      have hn := hi.card_le_finrank_succ.trans
        (Nat.add_le_add_right (Submodule.finrank_le (vectorSpan ℝ (range z))) 1)
      refine mem_iUnion.mpr ⟨⟨Fintype.card ι, by dsimp [N]; omega⟩, ?_⟩
      refine ⟨(⟨w ∘ e, fun i ↦ (hw _).le, (e.sum_comp w).trans hw'⟩,
        fun i ↦ ⟨z (e i), hz (mem_range_self _)⟩), ?_⟩
      exact (e.sum_comp fun i ↦ w i • z i).trans hx'
    · intro hx
      obtain ⟨n, ⟨p, rfl⟩⟩ := mem_iUnion.mp hx
      exact mem_convexHull_of_exists_fintype p.1.val (fun i ↦ (p.2 i).val)
        p.1.property.1 p.1.property.2 (fun i ↦ (p.2 i).property) rfl
  rw [h]
  apply isCompact_iUnion
  intro n
  apply isCompact_range
  refine continuous_finsetSum _ fun i _ ↦ ?_
  exact ((continuous_apply i).comp (continuous_subtype_val.comp continuous_fst)).smul
    (continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd))

private theorem kronMat_as_submatrix {a b : ℕ} (A : QMat a) (B : QMat b) :
    kronMat A B = (A ⊗ₖ B).submatrix finProdFinEquiv.symm finProdFinEquiv.symm := by
  rfl

theorem kronMat_density {a b : ℕ} (A : DensityMatrix a) (B : DensityMatrix b) :
    (kronMat A.mat B.mat).PosSemidef ∧ (kronMat A.mat B.mat).trace = 1 := by
  rw [kronMat_as_submatrix]
  constructor
  · exact (A.posSemidef.kronecker B.posSemidef).submatrix _
  · calc
      _ = (A.mat ⊗ₖ B.mat).trace :=
        finProdFinEquiv.symm.sum_comp (fun i ↦ (A.mat ⊗ₖ B.mat) i i)
      _ = 1 := by simp [Matrix.trace_kronecker, A.trace_one, B.trace_one]

end InfoTheory.QuantumFaithfulness
end

-- Source: CompactSepDensity.lean
section
open scoped BigOperators Matrix ComplexOrder
namespace InfoTheory.QuantumFaithfulness

/-- The matrices underlying the catalogue's density operators. -/
def densityMatrices (d : ℕ) : Set (Matrix (Fin d) (Fin d) ℂ) :=
  {A | A.PosSemidef ∧ A.trace = 1}

theorem densityMatrices_eq_range (d : ℕ) :
    densityMatrices d = Set.range (@DensityMatrix.mat d) := by
  ext A
  constructor
  · intro h
    exact ⟨⟨A, h.1, h.2⟩, rfl⟩
  · rintro ⟨ρ, rfl⟩
    exact ⟨ρ.posSemidef, ρ.trace_one⟩

theorem densityMatrices_nonempty {d : ℕ} (hd : 0 < d) :
    (densityMatrices d).Nonempty := by
  let i : Fin d := ⟨0, hd⟩
  let v : Fin d → ℂ := Pi.single i 1
  refine ⟨Matrix.diagonal v, Matrix.posSemidef_diagonal_iff.mpr ?_, ?_⟩
  · intro j
    by_cases h : j = i <;> simp [v, h]
  · simp [v, Matrix.trace, Pi.single_apply]

theorem isClosed_densityMatrices (d : ℕ) : IsClosed (densityMatrices d) := by
  have hclosed : IsClosed {A : Matrix (Fin d) (Fin d) ℂ | A.PosSemidef} := by
    simp only [Matrix.PosSemidef, Matrix.IsHermitian, Set.ofPred_and, Set.ofPred_forall]
    refine (isClosed_eq ?_ continuous_id).inter (isClosed_iInter fun x => isClosed_le continuous_const ?_)
    · fun_prop
    · fun_prop [Finsupp.sum]
  exact hclosed.inter
    (isClosed_eq (by fun_prop : Continuous (Matrix.trace (R := ℂ) (n := Fin d))) continuous_const)

open scoped Matrix.Norms.Elementwise in
theorem isCompact_densityMatrices (d : ℕ) : IsCompact (densityMatrices d) := by
  apply (isCompact_closedBall (0 : Matrix (Fin d) (Fin d) ℂ) 1).of_isClosed_subset
    (isClosed_densityMatrices d)
  rintro A ⟨hA, ht⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  rw [Matrix.norm_le_iff zero_le_one]
  intro i j
  have hsum : ∑ k, hA.isHermitian.eigenvalues k = 1 := by
    have h := hA.isHermitian.trace_eq_sum_eigenvalues
    rw [ht] at h
    change (1 : ℂ) = ∑ k, ((hA.isHermitian.eigenvalues k : ℝ) : ℂ) at h
    simpa only [Complex.re_sum, Complex.ofReal_re, Complex.one_re] using congrArg Complex.re h.symm
  let U := hA.isHermitian.eigenvectorUnitary
  have hentry : A i j = ∑ k, (U : Matrix _ _ ℂ) i k * (hA.isHermitian.eigenvalues k : ℂ) *
      star ((U : Matrix _ _ ℂ) j k) := by
    conv_lhs => rw [hA.isHermitian.spectral_theorem, Unitary.conjStarAlgAut_apply]
    simp [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.star_eq_conjTranspose, U]
  rw [hentry, ← hsum]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro k _
  rw [norm_mul, norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (hA.eigenvalues_nonneg k)]
  calc
    _ ≤ 1 * hA.isHermitian.eigenvalues k * 1 := by
      gcongr
      · simpa only [one_mul] using hA.eigenvalues_nonneg k
      · exact hA.eigenvalues_nonneg k
      · exact entry_norm_bound_of_unitary U.2 i k
      · exact entry_norm_bound_of_unitary U.2 j k
    _ = _ := by ring

end InfoTheory.QuantumFaithfulness
end

-- Source: CompactSepDistance.lean
section
open scoped ComplexOrder Matrix.Norms.L2Operator

namespace InfoTheory.QuantumFaithfulness

/-- The half trace norm of the difference, extended from Hermitian matrices by the
continuous functional calculus convention. -/
noncomputable def matrixTraceDistance {d : ℕ} (ρ : DensityMatrix d)
    (M : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  (1 / 2 : ℝ) * (cfc (fun t : ℝ => |t|) (ρ.mat - M)).trace.re

theorem matrixTraceDistance_eq {d : ℕ} (ρ σ : DensityMatrix d) :
    matrixTraceDistance ρ σ.mat = traceDistance ρ σ := by
  classical
  have h := ρ.posSemidef.isHermitian.sub σ.posSemidef.isHermitian
  rw [matrixTraceDistance, traceDistance, dif_pos h, h.cfc_eq, Matrix.IsHermitian.cfc,
    Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle]
  simp [Function.comp_def, Complex.re_sum]

theorem continuousOn_matrixTraceDistance {d : ℕ} (ρ : DensityMatrix d) :
    ContinuousOn (matrixTraceDistance ρ) {M | M.IsHermitian} := by
  have h : ContinuousOn (fun M : Matrix (Fin d) (Fin d) ℂ =>
      cfc (fun t : ℝ => |t|) (ρ.mat - M)) {M | M.IsHermitian} :=
    ContinuousOn.cfc_of_mem_nhdsSet (s := Set.univ) _ Filter.univ_mem
      (continuous_const.sub continuous_id).continuousOn
      (fun M hM => (ρ.posSemidef.isHermitian.sub hM).isSelfAdjoint)
      continuous_abs.continuousOn
  unfold matrixTraceDistance
  exact continuousOn_const.mul <|
    Complex.continuous_re.comp_continuousOn <|
      (continuous_id.matrix_trace).comp_continuousOn h

end InfoTheory.QuantumFaithfulness
end

-- Source: CompactSepMin.lean
section
open scoped BigOperators Matrix Matrix.Norms.Elementwise ComplexOrder
open Set

namespace InfoTheory.QuantumFaithfulness

theorem isCompact_productMatrices (a b : ℕ) : IsCompact (productMatrices a b) := by
  let f (p : QMat a × QMat b) := kronMat p.1 p.2
  have hf : Continuous f := by
    apply continuous_matrix
    intro i j
    exact (continuous_fst.matrix_elem i.divNat j.divNat).mul
      (continuous_snd.matrix_elem i.modNat j.modNat)
  have heq : productMatrices a b = f '' (densityMatrices a ×ˢ densityMatrices b) := by
    ext M
    constructor
    · rintro ⟨A, B, rfl⟩
      exact ⟨(A.mat,B.mat), ⟨⟨A.posSemidef,A.trace_one⟩, ⟨B.posSemidef,B.trace_one⟩⟩, rfl⟩
    · rintro ⟨⟨A,B⟩, ⟨hA,hB⟩, rfl⟩
      exact ⟨⟨A,hA.1,hA.2⟩, ⟨B,hB.1,hB.2⟩, rfl⟩
  rw [heq]
  exact ((isCompact_densityMatrices a).prod (isCompact_densityMatrices b)).image hf

/-- The actual matrices of separable density operators in the catalogue. -/
def separableMatrices (a b : ℕ) : Set (QMat (a * b)) :=
  {M | ∃ ρ : DensityMatrix (a * b), @IsSeparable a b ρ ∧ ρ.mat = M}

theorem separableMatrices_eq (a b : ℕ) :
    separableMatrices a b = convexHull ℝ (productMatrices a b) ∩ densityMatrices (a * b) := by
  ext M
  constructor
  · rintro ⟨ρ,h,rfl⟩
    exact ⟨(isSeparable_iff_mem_hull ρ).mp h, ρ.posSemidef, ρ.trace_one⟩
  · rintro ⟨h, hM⟩
    let ρ : DensityMatrix (a * b) := ⟨M,hM.1,hM.2⟩
    exact ⟨ρ, (isSeparable_iff_mem_hull ρ).mpr h, rfl⟩

theorem isCompact_separableMatrices (a b : ℕ) : IsCompact (separableMatrices a b) := by
  rw [separableMatrices_eq]
  exact (isCompact_finiteDimensional_convexHull (isCompact_productMatrices a b)).inter_right
    (isClosed_densityMatrices (a * b))

theorem separableMatrices_nonempty {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    (separableMatrices a b).Nonempty := by
  obtain ⟨X,hX⟩ := densityMatrices_nonempty ha
  obtain ⟨Y,hY⟩ := densityMatrices_nonempty hb
  let A : DensityMatrix a := ⟨X,hX.1,hX.2⟩
  let B : DensityMatrix b := ⟨Y,hY.1,hY.2⟩
  rw [separableMatrices_eq]
  exact ⟨kronMat A.mat B.mat, subset_convexHull ℝ _ ⟨A,B,rfl⟩, kronMat_density A B⟩

theorem exists_traceDistance_minimizer {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (ρ : DensityMatrix (a * b)) :
    ∃ σ : DensityMatrix (a * b), @IsSeparable a b σ ∧
      ∀ τ : DensityMatrix (a * b), @IsSeparable a b τ → traceDistance ρ σ ≤ traceDistance ρ τ := by
  have hc := (continuousOn_matrixTraceDistance ρ).mono (t := separableMatrices a b)
    (by rintro M ⟨τ, _, rfl⟩; exact τ.posSemidef.isHermitian)
  obtain ⟨M, ⟨σ, hσ, rfl⟩, h⟩ := (isCompact_separableMatrices a b).exists_isMinOn
    (separableMatrices_nonempty ha hb) hc
  refine ⟨σ, hσ, fun τ hτ ↦ ?_⟩
  simpa only [matrixTraceDistance_eq] using isMinOn_iff.mp h τ.mat (show τ.mat ∈ separableMatrices a b from ⟨τ,hτ,rfl⟩)

/-- The point-to-set half trace distance can be evaluated at a separable state. -/
theorem exists_traceDistance_eq_sepInf {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (ρ : DensityMatrix (a * b)) :
    ∃ σ : DensityMatrix (a * b), @IsSeparable a b σ ∧ traceDistance ρ σ =
      sInf {t : ℝ | ∃ τ : DensityMatrix (a * b), @IsSeparable a b τ ∧ traceDistance ρ τ = t} := by
  obtain ⟨σ, hσ, hmin⟩ := exists_traceDistance_minimizer ha hb ρ
  refine ⟨σ, hσ, Eq.symm ?_⟩
  apply IsLeast.csInf_eq
  refine ⟨⟨σ, hσ, rfl⟩, ?_⟩
  rintro _ ⟨τ, hτ, rfl⟩
  exact hmin τ hτ

end InfoTheory.QuantumFaithfulness
end

-- Source: Extensions.lean
section
open scoped BigOperators Matrix ComplexOrder
namespace InfoTheory.Solutions.QuantumSquashedEntanglementFaithfulness

/-- The four-entropy expression inside the catalogue infimum, in bits. -/
noncomputable def extensionCMI {dA dB dE : ℕ} (σ : DensityMatrix (dA * dB * dE)) : ℝ :=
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
    matEntropy σAE + matEntropy σBE - vonNeumannEntropy σ - matEntropy σE

def extensionValues {dA dB : ℕ} (ρ : DensityMatrix (dA * dB)) : Set ℝ :=
  {r | ∃ (dE : ℕ) (σ : DensityMatrix (dA * dB * dE)),
    partialTraceB σ.mat = ρ.mat ∧ r = extensionCMI σ}

theorem squashed_eq_half_sInf {dA dB : ℕ} (ρ : DensityMatrix (dA * dB)) :
    squashedEntanglement ρ = (1 / 2 : ℝ) * sInf (extensionValues ρ) := rfl

/-- Appending a one-dimensional register gives an extension of every density matrix. -/
theorem exists_trivial_extension {d : ℕ} (ρ : DensityMatrix d) :
    ∃ τ : DensityMatrix (d * 1), partialTraceB τ.mat = ρ.mat := by
  let e : Fin (d * 1) ≃ Fin d := finCongr (Nat.mul_one d)
  let τ : DensityMatrix (d * 1) :=
    { mat := ρ.mat.submatrix e e
      posSemidef := ρ.posSemidef.submatrix e
      trace_one := (e.sum_comp (fun i => ρ.mat i i)).trans ρ.trace_one }
  refine ⟨τ, ?_⟩
  ext i j
  simp [partialTraceB, τ, e, Matrix.submatrix, finCongr]

theorem extensionValues_nonempty {dA dB : ℕ} (ρ : DensityMatrix (dA * dB)) :
    (extensionValues ρ).Nonempty := by
  obtain ⟨τ, hτ⟩ := exists_trivial_extension ρ
  exact ⟨extensionCMI τ, 1, τ, hτ, rfl⟩

/-- A bound uniform in all extension dimensions passes through the frozen infimum. -/
theorem le_squashed_of_le_extensions {dA dB : ℕ} (ρ : DensityMatrix (dA * dB)) (L : ℝ)
    (h : ∀ (dE : ℕ) (σ : DensityMatrix (dA * dB * dE)),
      partialTraceB σ.mat = ρ.mat → 2 * L ≤ extensionCMI σ) :
    L ≤ squashedEntanglement ρ := by
  have hl : 2 * L ≤ sInf (extensionValues ρ) := by
    apply le_csInf (extensionValues_nonempty ρ)
    rintro r ⟨dE, σ, hσ, rfl⟩
    exact h dE σ hσ
  rw [squashed_eq_half_sInf]
  linarith

end InfoTheory.Solutions.QuantumSquashedEntanglementFaithfulness
end

-- Source: LiWinter.lean
section
/-!
# Spectral conventions for squashed-entanglement faithfulness

The catalogue uses bits and eigenvalue sums. Quantum-information results often use
natural logarithms and traces of matrix functions. The results here identify these
two representations. The entropy normalization matches the one used by Physlib's
`Sᵥₙ_eq_trace_cfc_negMulLog`.
-/

open scoped BigOperators Matrix ComplexOrder
open Unitary

namespace InfoTheory.Solutions.QuantumSquashedEntanglementFaithfulness

theorem trace_cfc_re_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : M.IsHermitian) (f : ℝ → ℝ) :
    (cfc f M).trace.re = ∑ i, f (hM.eigenvalues i) := by
  rw [hM.cfc_eq, Matrix.IsHermitian.cfc, conjStarAlgAut_apply, Matrix.trace_mul_cycle,
    coe_star_mul_self, Matrix.one_mul, Matrix.trace_diagonal]
  simp [Function.comp_def]

private theorem negPLogP_mul_log_two {x : ℝ} (hx : 0 ≤ x) :
    negPLogP x * Real.log 2 = Real.negMulLog x := by
  rcases hx.eq_or_lt with rfl | hx
  · simp [negPLogP, Real.negMulLog]
  · simp only [negPLogP, not_le.mpr hx, ite_false, log2, Real.negMulLog]
    field_simp

theorem matEntropy_mul_log_two {d : ℕ} {M : Matrix (Fin d) (Fin d) ℂ}
    (hM : M.PosSemidef) :
    matEntropy M * Real.log 2 = (cfc Real.negMulLog M).trace.re := by
  rw [trace_cfc_re_eq_sum hM.isHermitian, matEntropy, dif_pos hM.isHermitian, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => negPLogP_mul_log_two (hM.eigenvalues_nonneg i)

theorem vonNeumannEntropy_mul_log_two {d : ℕ} (ρ : DensityMatrix d) :
    vonNeumannEntropy ρ * Real.log 2 = (cfc Real.negMulLog ρ.mat).trace.re := by
  simpa [matEntropy, ρ.posSemidef.isHermitian, vonNeumannEntropy] using
    matEntropy_mul_log_two ρ.posSemidef

theorem twice_traceDistance_eq_trace_abs {d : ℕ} (ρ σ : DensityMatrix d) :
    2 * traceDistance ρ σ = (cfc (fun x : ℝ => |x|) (ρ.mat - σ.mat)).trace.re := by
  have h := ρ.posSemidef.isHermitian.sub σ.posSemidef.isHermitian
  rw [trace_cfc_re_eq_sum h, traceDistance, dif_pos h]
  ring


/-- Flatten a pair of basis coordinates in the order used by the catalogue. -/
private def bundle_LiWinter_pack {a b : ℕ} (i : Fin a) (j : Fin b) : Fin (a * b) :=
  ⟨i.val * b + j.val, calc
    _ < i.val * b + b := Nat.add_lt_add_left j.isLt _
    _ = (i.val + 1) * b := (Nat.succ_mul _ _).symm
    _ ≤ a * b := Nat.mul_le_mul_right b i.isLt⟩

/-- Change of coordinates from BAE to ABE, valid in every finite dimension. -/
def baeToAbe {a b e : ℕ} (i : Fin (b * (a * e))) : Fin (a * b * e) :=
  bundle_LiWinter_pack (bundle_LiWinter_pack i.modNat.divNat i.divNat) i.modNat.modNat

private theorem baeIndex_lt {a b e : ℕ} (i : Fin (b * (a * e))) :
    ((i.val % (a * e) / e) * b + i.val / (a * e)) * e + i.val % (a * e) % e <
      a * b * e := (baeToAbe i).isLt

theorem posSemidef_partialTraceA {a b : ℕ} {M : Matrix (Fin (a * b)) (Fin (a * b)) ℂ}
    (h : M.PosSemidef) : (partialTraceA M).PosSemidef := by
  have heq : partialTraceA M = ∑ i : Fin a, M.submatrix (bundle_LiWinter_pack i) (bundle_LiWinter_pack i) := by
    ext j k
    simp [partialTraceA, Matrix.sum_apply, Matrix.submatrix, bundle_LiWinter_pack]
  rw [heq]
  exact Matrix.posSemidef_sum _ (fun i _ => h.submatrix (bundle_LiWinter_pack i))

/-- Trace over B, following the catalogue's ABE basis order. -/
def extensionAE {a b e : ℕ} (σ : DensityMatrix (a * b * e)) :=
  partialTraceA (σ.mat.submatrix (baeToAbe (a := a) (b := b) (e := e)) baeToAbe)

/-- Trace over A with the BE basis ordered lexicographically. -/
def extensionBE {a b e : ℕ} (σ : DensityMatrix (a * b * e)) :=
  let idx : Fin (a * (b * e)) → Fin (a * b * e) := Fin.cast (Nat.mul_assoc _ _ _).symm
  partialTraceA (σ.mat.submatrix idx idx)

/-- Rewrite the guarded arithmetic in the frozen ABE formula as ordinary partial traces. -/
theorem extensionCMI_eq_marginals {a b e : ℕ} (σ : DensityMatrix (a * b * e)) :
    extensionCMI σ = matEntropy (extensionAE σ) + matEntropy (extensionBE σ) -
      vonNeumannEntropy σ - matEntropy (partialTraceA σ.mat) := by
  unfold extensionCMI extensionAE extensionBE
  simp only [dif_pos (baeIndex_lt _)]
  rfl

/-- The four matrix functions give the natural-log version of the catalogue CMI. -/
theorem extensionCMI_mul_log_two {a b e : ℕ} (σ : DensityMatrix (a * b * e)) :
    extensionCMI σ * Real.log 2 =
      (cfc Real.negMulLog (extensionAE σ)).trace.re +
      (cfc Real.negMulLog (extensionBE σ)).trace.re -
      (cfc Real.negMulLog σ.mat).trace.re -
      (cfc Real.negMulLog (partialTraceA σ.mat)).trace.re := by
  have hAE : (extensionAE σ).PosSemidef := posSemidef_partialTraceA (σ.posSemidef.submatrix _)
  have hBE : (extensionBE σ).PosSemidef := posSemidef_partialTraceA (σ.posSemidef.submatrix _)
  rw [extensionCMI_eq_marginals, sub_mul, sub_mul, add_mul,
    matEntropy_mul_log_two hAE, matEntropy_mul_log_two hBE,
    vonNeumannEntropy_mul_log_two, matEntropy_mul_log_two (posSemidef_partialTraceA σ.posSemidef)]

end InfoTheory.Solutions.QuantumSquashedEntanglementFaithfulness
end

-- Source: One.lean
section
open scoped BigOperators Matrix ComplexOrder
namespace InfoTheory.Solutions.QuantumSquashedEntanglementFaithfulness

private def castState {n m : ℕ} (h : n = m) (ρ : DensityMatrix n) : DensityMatrix m := h ▸ ρ

private theorem castState_entry {n m : ℕ} (h : n = m) (ρ : DensityMatrix n) (i j : Fin m) :
    (castState h ρ).mat i j = ρ.mat (i.cast h.symm) (j.cast h.symm) := by subst m; rfl

private def trivialState : DensityMatrix 1 :=
  ⟨1, Matrix.PosSemidef.one, by simp [Matrix.trace]⟩

private theorem trivial_entry (i j : Fin 1) : trivialState.mat i j = 1 := by
  have : i = j := Subsingleton.elim _ _
  simp [trivialState, this]

theorem separable_one_left (n : ℕ) (ρ : DensityMatrix (1 * n)) : @IsSeparable 1 n ρ := by
  refine ⟨1, ProbDist.uniform, fun _ => trivialState, fun _ => castState (one_mul n) ρ, ?_⟩
  ext i j
  simp [ProbDist.uniform, kronMat, trivial_entry, castState_entry,
    Nat.mod_eq_of_lt (show i.val < n by simpa using i.isLt),
    Nat.mod_eq_of_lt (show j.val < n by simpa using j.isLt)]

theorem separable_one_right (n : ℕ) (ρ : DensityMatrix (n * 1)) : @IsSeparable n 1 ρ := by
  refine ⟨1, ProbDist.uniform, fun _ => castState (mul_one n) ρ, fun _ => trivialState, ?_⟩
  ext i j
  simp [ProbDist.uniform, kronMat, trivial_entry, castState_entry]

theorem traceDistance_self (n : ℕ) (ρ : DensityMatrix n) : traceDistance ρ ρ = 0 := by
  classical
  unfold traceDistance
  split_ifs with h
  · rw [show h.eigenvalues = 0 from h.eigenvalues_eq_zero_iff.mpr (sub_self _)]
    simp
  · simp

private theorem entropy_congr {n m : ℕ} (h : n = m)
    {M : Matrix (Fin n) (Fin n) ℂ} {N : Matrix (Fin m) (Fin m) ℂ}
    (he : ∀ i j, M i j = N (i.cast h) (j.cast h)) :
    matEntropy M = matEntropy N := by
  subst m
  congr 1
  ext i j
  exact he i j

private theorem entropy_mat {n : ℕ} (σ : DensityMatrix n) :
    matEntropy σ.mat = vonNeumannEntropy σ := by
  simp [matEntropy, vonNeumannEntropy, σ.posSemidef.isHermitian]

private theorem zero_inf {s : Set ℝ} (hs : ∀ r ∈ s, r = 0) : sInf s = 0 := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨r, hr⟩
  · exact Real.sInf_empty
  · have h : s = {0} := by
      ext x
      constructor
      · exact fun hx => hs _ hx
      · intro hx
        obtain rfl : x = 0 := hx
        simpa only [hs r hr] using hr
    simp [h]

private theorem traceA_congr {a b c d : ℕ} (ha : a = c) (hb : b = d)
    {M : Matrix (Fin (a*b)) (Fin (a*b)) ℂ} {N : Matrix (Fin (c*d)) (Fin (c*d)) ℂ}
    (he : ∀ i j, M i j = N (i.cast (congrArg₂ (· * ·) ha hb)) (j.cast (congrArg₂ (· * ·) ha hb))) :
    matEntropy (@partialTraceA a b M) = matEntropy (@partialTraceA c d N) := by
  subst c; subst d
  have : M = N := Matrix.ext fun i j => he i j
  rw [this]

private theorem traceA_single {b d : ℕ} (hb : b = d)
    {M : Matrix (Fin (1*b)) (Fin (1*b)) ℂ} {N : Matrix (Fin d) (Fin d) ℂ}
    (he : ∀ i j, M i j = N (i.cast ((one_mul b).trans hb)) (j.cast ((one_mul b).trans hb))) :
    matEntropy (@partialTraceA 1 b M) = matEntropy N := by
  apply entropy_congr hb
  intro i j
  simp [partialTraceA]
  exact he ⟨i.val, by simp⟩ ⟨j.val, by simp⟩

private theorem leftIdx (x n k : ℕ) :
    (x % (1 * k) / k * n + x / (1 * k)) * k + x % (1 * k) % k = x := by
  simp [Nat.div_add_mod']

private theorem rightIdx (x n k : ℕ) (hx : x < n * k) :
    (x % (n * k) / k * 1 + x / (n * k)) * k + x % (n * k) % k = x := by
  simp [Nat.div_eq_of_lt hx, Nat.mod_eq_of_lt hx, Nat.div_add_mod']

theorem squashed_one_left (n : ℕ) (ρ : DensityMatrix (1 * n)) :
    @squashedEntanglement 1 n ρ = 0 := by
  unfold squashedEntanglement
  suffices hinf : sInf _ = (0 : ℝ) by rw [hinf, mul_zero]
  apply zero_inf
  rintro _ ⟨k, σ, _, rfl⟩
  dsimp only
  rw [← entropy_mat σ]
  apply (show ∀ a b c d : ℝ, a = d → b = c → a + b - c - d = 0 by intros; linarith)
  · apply traceA_congr (one_mul n).symm (one_mul k)
    intro i j
    have hi : i.val < 1 * n * k := by simpa using i.isLt
    have hj : j.val < 1 * n * k := by simpa using j.isLt
    simp only [Matrix.of_apply, leftIdx, dif_pos hi, dif_pos hj]
    rfl
  · apply traceA_single (by simp)
    intro i j
    rfl

theorem squashed_one_right (n : ℕ) (ρ : DensityMatrix (n * 1)) :
    @squashedEntanglement n 1 ρ = 0 := by
  unfold squashedEntanglement
  suffices hinf : sInf _ = (0 : ℝ) by rw [hinf, mul_zero]
  apply zero_inf
  rintro _ ⟨k, σ, _, rfl⟩
  dsimp only
  rw [← entropy_mat σ]
  apply (show ∀ a b c d : ℝ, a = c → b = d → a + b - c - d = 0 by intros; linarith)
  · apply traceA_single (by simp)
    intro i j
    have hi : i.val < n * k := by simpa using i.isLt
    have hj : j.val < n * k := by simpa using j.isLt
    have hi' : i.val < n * 1 * k := by simpa
    have hj' : j.val < n * 1 * k := by simpa
    simp only [Matrix.of_apply, rightIdx _ _ _ hi, rightIdx _ _ _ hj, dif_pos hi', dif_pos hj']
    rfl
  · apply traceA_congr (mul_one n).symm (one_mul k)
    intro i j
    rfl

/-- The frozen faithfulness bound for every coefficient when a local factor is one-dimensional. -/
theorem faithfulness_min_one (c : ℝ) (dA dB : ℕ) (ρ : DensityMatrix (dA * dB))
    (h : min dA dB = 1) :
    ∃ σ : DensityMatrix (dA * dB), @IsSeparable dA dB σ ∧
        (c / ((min dA dB : ℕ) : ℝ)) * traceDistance ρ σ ^ 2 ≤ @squashedEntanglement dA dB ρ := by
  refine ⟨ρ, ?_, ?_⟩
  · rcases le_total dA dB with hab | hba
    · rw [min_eq_left hab] at h
      subst dA
      exact separable_one_left _ _
    · rw [min_eq_right hba] at h
      subst dB
      exact separable_one_right _ _
  · rw [traceDistance_self]
    rcases le_total dA dB with hab | hba
    · rw [min_eq_left hab] at h
      subst dA
      simp [squashed_one_left]
    · rw [min_eq_right hba] at h
      subst dB
      simp [squashed_one_right]

end InfoTheory.Solutions.QuantumSquashedEntanglementFaithfulness
end

-- Source: Swap.lean
section
open scoped BigOperators Matrix ComplexOrder

namespace InfoTheory.Solutions.QuantumSquashedEntanglementFaithfulness

/-- Turn the catalogue's row-major `(A,B)` index into a row-major `(B,A)` index. -/
def swapIdx (a b : ℕ) : Fin (a*b) ≃ Fin (b*a) :=
  finProdFinEquiv.symm.trans ((Equiv.prodComm (Fin a) (Fin b)).trans finProdFinEquiv)

@[simp] theorem swapIdx_pair {a b : ℕ} (i : Fin a) (j : Fin b) :
    swapIdx a b (finProdFinEquiv (i,j)) = finProdFinEquiv (j,i) := by simp [swapIdx]

/-- Pull a density matrix back along a bijection of its basis indices. -/
def reindexDensity {m n : ℕ} (e : Fin n ≃ Fin m) (ρ : DensityMatrix m) : DensityMatrix n where
  mat := ρ.mat.submatrix e e
  posSemidef := ρ.posSemidef.submatrix e
  trace_one := (e.sum_comp (fun i => ρ.mat i i)).trans ρ.trace_one

def swapState {a b : ℕ} (ρ : DensityMatrix (a*b)) : DensityMatrix (b*a) :=
  reindexDensity (swapIdx b a) ρ

private theorem sum_eigenvalues_reindex {m n : ℕ}
    (e : Fin n ≃ Fin m) {M : Matrix (Fin m) (Fin m) ℂ} (h : M.IsHermitian) (f : ℝ → ℝ) :
    ∑ i, f ((h.submatrix e).eigenvalues i) = ∑ j, f (h.eigenvalues j) := by
  have hd : n = m := by simpa using Fintype.card_congr e
  subst n
  have he := ((h.submatrix e).eigenvalues_eq_eigenvalues_iff h).2
    (Matrix.charpoly_reindex e.symm M)
  rw [he]

theorem traceDistance_reindex {m n : ℕ} (e : Fin n ≃ Fin m) (ρ σ : DensityMatrix m) :
    traceDistance (reindexDensity e ρ) (reindexDensity e σ) = traceDistance ρ σ := by
  have h := ρ.posSemidef.isHermitian.sub σ.posSemidef.isHermitian
  have h' := (reindexDensity e ρ).posSemidef.isHermitian.sub (reindexDensity e σ).posSemidef.isHermitian
  unfold traceDistance
  rw [dif_pos h', dif_pos h]
  exact congrArg ((1 / 2 : ℝ) * ·) (sum_eigenvalues_reindex e h (fun x => |x|))

@[simp] theorem traceDistance_swap {a b : ℕ} (ρ σ : DensityMatrix (a*b)) :
    traceDistance (swapState ρ) (swapState σ) = traceDistance ρ σ :=
  traceDistance_reindex _ _ _

theorem entropy_reindex {m n : ℕ} (e : Fin n ≃ Fin m) (ρ : DensityMatrix m) :
    vonNeumannEntropy (reindexDensity e ρ) = vonNeumannEntropy ρ :=
  sum_eigenvalues_reindex e ρ.posSemidef.isHermitian negPLogP

theorem matEntropy_reindex {m n : ℕ} (e : Fin n ≃ Fin m) (M : Matrix (Fin m) (Fin m) ℂ) :
    matEntropy (M.submatrix e e) = matEntropy M := by
  classical
  by_cases h : M.IsHermitian
  · rw [matEntropy, dif_pos (h.submatrix e), matEntropy, dif_pos h]
    exact sum_eigenvalues_reindex e h negPLogP
  · have h' : ¬ (M.submatrix e e).IsHermitian := by
      intro H
      apply h
      simpa [Matrix.submatrix_submatrix] using H.submatrix e.symm
    simp [matEntropy, h, h']

private theorem kron_pair {a b : ℕ} (A : Matrix (Fin a) (Fin a) ℂ)
    (B : Matrix (Fin b) (Fin b) ℂ) (i i' : Fin a) (j j' : Fin b) :
    kronMat A B (finProdFinEquiv (i,j)) (finProdFinEquiv (i',j')) = A i i' * B j j' := by
  have h : 0 < b := Nat.zero_lt_of_lt j.isLt
  simp [kronMat, finProdFinEquiv, Nat.add_mul_div_left _ _ h, Nat.div_eq_of_lt j.isLt,
    Nat.div_eq_of_lt j'.isLt, Nat.mod_eq_of_lt j.isLt, Nat.mod_eq_of_lt j'.isLt]

@[simp] theorem swap_twice {a b : ℕ} (ρ : DensityMatrix (a*b)) :
    swapState (swapState ρ) = ρ := by
  cases ρ with
  | mk M h ht =>
    unfold swapState reindexDensity
    congr 1
    ext i j
    obtain ⟨⟨i,j'⟩, rfl⟩ := finProdFinEquiv.surjective i
    obtain ⟨⟨k,l⟩, rfl⟩ := finProdFinEquiv.surjective j
    simp [Matrix.submatrix]

theorem isSeparable_swap {a b : ℕ} {ρ : DensityMatrix (a*b)} (h : IsSeparable ρ) :
    IsSeparable (swapState ρ) := by
  obtain ⟨m, P, A, B, h⟩ := h
  refine ⟨m, P, B, A, ?_⟩
  ext i j
  obtain ⟨⟨i,j'⟩, rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨⟨k,l⟩, rfl⟩ := finProdFinEquiv.surjective j
  simp [swapState, reindexDensity, Matrix.submatrix, h, Matrix.sum_apply, kron_pair, mul_comm]

@[simp] theorem isSeparable_swap_iff {a b : ℕ} {ρ : DensityMatrix (a*b)} :
    IsSeparable (swapState ρ) ↔ IsSeparable ρ :=
  ⟨fun h => by simpa using isSeparable_swap h, isSeparable_swap⟩

end InfoTheory.Solutions.QuantumSquashedEntanglementFaithfulness
end

-- Source: SwapExtensions.lean
section
open scoped BigOperators Matrix ComplexOrder

namespace InfoTheory.Solutions.QuantumSquashedEntanglementFaithfulness

private abbrev bundle_SwapExtensions_pack {a b : ℕ} (i : Fin a) (j : Fin b) := finProdFinEquiv (i,j)

private theorem pack_val {a b : ℕ} (i : Fin a) (j : Fin b) :
    (bundle_SwapExtensions_pack i j).val = i.val * b + j.val := by simp [bundle_SwapExtensions_pack, finProdFinEquiv, Nat.mul_comm, Nat.add_comm]

private theorem pack_div {a b : ℕ} (i : Fin a) (j : Fin b) :
    (bundle_SwapExtensions_pack i j).val / b = i.val := by
  have h : 0 < b := Nat.zero_lt_of_lt j.isLt
  simp [bundle_SwapExtensions_pack, finProdFinEquiv, Nat.add_mul_div_left _ _ h, Nat.div_eq_of_lt j.isLt]

private theorem pack_mod {a b : ℕ} (i : Fin a) (j : Fin b) :
    (bundle_SwapExtensions_pack i j).val % b = j.val := by simp [bundle_SwapExtensions_pack, finProdFinEquiv, Nat.mod_eq_of_lt j.isLt]

private theorem partialTraceA_entries {a b : ℕ} (M : Matrix (Fin (a*b)) (Fin (a*b)) ℂ)
    (i j : Fin b) : partialTraceA M i j = ∑ k, M (bundle_SwapExtensions_pack k i) (bundle_SwapExtensions_pack k j) := by
  unfold partialTraceA
  dsimp only [Matrix.of_apply]
  apply Finset.sum_congr rfl
  intro k _
  congr 1 <;> apply Fin.ext <;> simp [Nat.add_comm, Nat.mul_comm]

private theorem partialTraceB_entries {a b : ℕ} (M : Matrix (Fin (a*b)) (Fin (a*b)) ℂ)
    (i j : Fin a) : partialTraceB M i j = ∑ k, M (bundle_SwapExtensions_pack i k) (bundle_SwapExtensions_pack j k) := by
  unfold partialTraceB
  dsimp only [Matrix.of_apply]
  apply Finset.sum_congr rfl
  intro k _
  congr 1 <;> apply Fin.ext <;> simp [Nat.add_comm, Nat.mul_comm]

def swapExtension {a b e : ℕ} (τ : DensityMatrix (a*b*e)) : DensityMatrix (b*a*e) :=
  reindexDensity (finProdFinEquiv.symm.trans (((swapIdx b a).prodCongr (Equiv.refl (Fin e))).trans
    finProdFinEquiv)) τ

private theorem swapExtension_pair {a b e : ℕ} (τ : DensityMatrix (a*b*e)) (i k : Fin (b*a))
    (j l : Fin e) :
    (swapExtension τ).mat (bundle_SwapExtensions_pack i j) (bundle_SwapExtensions_pack k l) =
      τ.mat (bundle_SwapExtensions_pack (swapIdx b a i) j) (bundle_SwapExtensions_pack (swapIdx b a k) l) := by
  simp only [swapExtension, reindexDensity, Matrix.submatrix_apply, Equiv.trans_apply, bundle_SwapExtensions_pack,
    Equiv.symm_apply_apply, Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply]

theorem swapExtension_extends {a b e : ℕ} (τ : DensityMatrix (a*b*e)) (ρ : DensityMatrix (a*b))
    (h : partialTraceB τ.mat = ρ.mat) :
    partialTraceB (swapExtension τ).mat = (swapState ρ).mat := by
  ext i j
  change _ = ρ.mat (swapIdx b a i) (swapIdx b a j)
  rw [← h, partialTraceB_entries, partialTraceB_entries]
  simp_rw [swapExtension_pair]

private def aeMat {a b e : ℕ} (τ : DensityMatrix (a*b*e)) : Matrix (Fin (a*e)) (Fin (a*e)) ℂ :=
  Matrix.of fun i j => ∑ k : Fin b, τ.mat (bundle_SwapExtensions_pack (bundle_SwapExtensions_pack i.divNat k) i.modNat) (bundle_SwapExtensions_pack (bundle_SwapExtensions_pack j.divNat k) j.modNat)

private def beMat {a b e : ℕ} (τ : DensityMatrix (a*b*e)) : Matrix (Fin (b*e)) (Fin (b*e)) ℂ :=
  Matrix.of fun i j => ∑ k : Fin a, τ.mat (bundle_SwapExtensions_pack (bundle_SwapExtensions_pack k i.divNat) i.modNat) (bundle_SwapExtensions_pack (bundle_SwapExtensions_pack k j.divNat) j.modNat)

private theorem extensionCMI_marginals {a b e : ℕ} (τ : DensityMatrix (a*b*e)) :
    extensionCMI τ = matEntropy (aeMat τ) + matEntropy (beMat τ) -
      vonNeumannEntropy τ - matEntropy (partialTraceA τ.mat) := by
  unfold extensionCMI
  apply congrArg (fun x : ℝ => x - vonNeumannEntropy τ - matEntropy (partialTraceA τ.mat))
  apply congrArg₂ (· + ·) <;> apply congrArg matEntropy <;> ext i j <;> rw [partialTraceA_entries]
  · apply Finset.sum_congr rfl
    intro k _
    dsimp only [Matrix.of_apply]
    simp only [pack_div, pack_mod]
    have hi := (bundle_SwapExtensions_pack (bundle_SwapExtensions_pack i.divNat k) i.modNat).isLt
    have hj := (bundle_SwapExtensions_pack (bundle_SwapExtensions_pack j.divNat k) j.modNat).isLt
    simp only [pack_val, Fin.divNat, Fin.modNat] at hi hj
    rw [dif_pos hi, dif_pos hj]
    congr 1 <;> apply Fin.ext <;> simp [Nat.add_comm, Nat.mul_comm]
  · apply Finset.sum_congr rfl
    intro k _
    dsimp only [Matrix.of_apply]
    congr 1 <;> apply Fin.ext <;> simp only [pack_val, Fin.divNat, Fin.modNat]
    · nlinarith [Nat.mod_add_div (i : ℕ) e]
    · nlinarith [Nat.mod_add_div (j : ℕ) e]

theorem extensionCMI_swap {a b e : ℕ} (τ : DensityMatrix (a*b*e)) :
    extensionCMI (swapExtension τ) = extensionCMI τ := by
  have hae : aeMat (swapExtension τ) = beMat τ := by
    ext i j
    simp [aeMat, beMat, swapExtension_pair, bundle_SwapExtensions_pack]
  have hbe : beMat (swapExtension τ) = aeMat τ := by
    ext i j
    simp [aeMat, beMat, swapExtension_pair, bundle_SwapExtensions_pack]
  have he : partialTraceA (swapExtension τ).mat = partialTraceA τ.mat := by
    ext i j
    simp only [partialTraceA_entries, swapExtension_pair]
    exact (swapIdx b a).sum_comp (fun k => τ.mat (bundle_SwapExtensions_pack k i) (bundle_SwapExtensions_pack k j))
  rw [extensionCMI_marginals, extensionCMI_marginals, hae, hbe, he, swapExtension, entropy_reindex]
  ring

theorem extensionValues_swap {a b : ℕ} (ρ : DensityMatrix (a*b)) :
    extensionValues (swapState ρ) = extensionValues ρ := by
  have hf {m n : ℕ} {σ : DensityMatrix (m*n)} {r : ℝ}
      (hr : r ∈ extensionValues σ) : r ∈ extensionValues (swapState σ) := by
    obtain ⟨e, τ, h, ht⟩ := hr
    exact ⟨e, swapExtension τ, swapExtension_extends τ σ h, ht.trans (extensionCMI_swap τ).symm⟩
  exact Set.Subset.antisymm (fun r hr => by simpa using hf hr) (fun _ hr => hf hr)

@[simp] theorem squashedEntanglement_swap {a b : ℕ} (ρ : DensityMatrix (a*b)) :
    squashedEntanglement (swapState ρ) = squashedEntanglement ρ := by
  simp only [squashed_eq_half_sInf, extensionValues_swap]

/-- A uniform bound with Alice as the smaller factor gives the exact frozen proposition. -/
theorem statement_of_smaller_left (c : ℝ) (hc : 0 < c)
    (h : ∀ a b : ℕ, 0 < a → a ≤ b → ∀ ρ : DensityMatrix (a*b),
      ∃ σ : DensityMatrix (a*b), IsSeparable σ ∧
        (c / (a : ℝ)) * traceDistance ρ σ ^ 2 ≤ squashedEntanglement ρ) :
    UniversalBound c := by
  intro a b ρ ha hb
  rcases le_total a b with hab | hba
  · simpa only [min_eq_left hab] using h a b ha hab ρ
  · obtain ⟨σ, hσ, hbound⟩ := h b a hb hba (swapState ρ)
    refine ⟨swapState σ, isSeparable_swap hσ, ?_⟩
    rw [min_eq_right hba, ← traceDistance_swap ρ (swapState σ), swap_twice]
    simpa only [squashedEntanglement_swap] using hbound

end InfoTheory.Solutions.QuantumSquashedEntanglementFaithfulness
end

-- Source: Regularize.lean
section
open scoped BigOperators Matrix ComplexOrder Matrix.Norms.L2Operator Topology
open Matrix Filter Set
open InfoTheory.QuantumFaithfulness

namespace InfoTheory.Solutions.QuantumSquashedEntanglementFaithfulness.Regularize

/-- Equip the catalogue state space with the topology of its underlying matrices. -/
noncomputable scoped instance stateTopology (d : ℕ) : TopologicalSpace (DensityMatrix d) :=
  TopologicalSpace.induced DensityMatrix.mat inferInstance

theorem continuous_mat (d : ℕ) : Continuous (@DensityMatrix.mat d) := continuous_induced_dom

theorem tendsto_state {ι : Type*} {l : Filter ι} {d : ℕ}
    {f : ι → DensityMatrix d} {ρ : DensityMatrix d} :
    Tendsto f l (𝓝 ρ) ↔ Tendsto (fun i => (f i).mat) l (𝓝 ρ.mat) :=
  (show Topology.IsInducing (@DensityMatrix.mat d) from ⟨rfl⟩).tendsto_nhds_iff

theorem dimension_pos {d : ℕ} (ρ : DensityMatrix d) : 0 < d := by
  by_contra! h
  obtain rfl : d = 0 := by omega
  simpa [Matrix.trace] using ρ.trace_one

noncomputable def noiseWeight (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)

private theorem noiseWeight_pos (n : ℕ) : 0 < noiseWeight n := by unfold noiseWeight; positivity
private theorem noiseWeight_le (n : ℕ) : noiseWeight n ≤ 1 := by
  apply (div_le_iff₀ (by positivity : (0:ℝ) < n+1)).mpr
  simp

noncomputable def mixed {d : ℕ} (hd : 0 < d) : DensityMatrix d where
  mat := (((d : ℝ)⁻¹ : ℝ) : ℂ) • 1
  posSemidef := Matrix.PosSemidef.one.smul (Complex.zero_le_real.mpr (by positivity : 0 ≤ (d:ℝ)⁻¹))
  trace_one := by
    have h : (d:ℂ) ≠ 0 := by exact_mod_cast hd.ne'
    simp [Matrix.trace_smul, Matrix.trace_one, h]

theorem mixed_posDef {d : ℕ} (hd : 0 < d) : (mixed hd).mat.PosDef :=
  Matrix.PosDef.one.smul (Complex.zero_lt_real.mpr (by positivity : 0 < (d:ℝ)⁻¹))

noncomputable def depolarize {d : ℕ} (ρ : DensityMatrix d) (n : ℕ) : DensityMatrix d where
  mat := ((1-noiseWeight n : ℝ) : ℂ) • ρ.mat +
    (noiseWeight n : ℂ) • (mixed (dimension_pos ρ)).mat
  posSemidef := (ρ.posSemidef.smul (Complex.zero_le_real.mpr (sub_nonneg.mpr (noiseWeight_le n)))).add
    ((mixed (dimension_pos ρ)).posSemidef.smul (Complex.zero_le_real.mpr (noiseWeight_pos n).le))
  trace_one := by simp [Matrix.trace_add, Matrix.trace_smul, ρ.trace_one, DensityMatrix.trace_one]

theorem depolarize_posDef {d : ℕ} (ρ : DensityMatrix d) (n : ℕ) : (depolarize ρ n).mat.PosDef :=
  Matrix.PosDef.posSemidef_add
    (ρ.posSemidef.smul (Complex.zero_le_real.mpr (sub_nonneg.mpr (noiseWeight_le n))))
    ((mixed_posDef (dimension_pos ρ)).smul (Complex.zero_lt_real.mpr (noiseWeight_pos n)))

theorem tendsto_depolarize {d : ℕ} (ρ : DensityMatrix d) :
    Tendsto (depolarize ρ) atTop (𝓝 ρ) := by
  apply tendsto_state.mpr
  have ht : Tendsto noiseWeight atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have h₁ := (Complex.continuous_ofReal.continuousAt.tendsto.comp ((tendsto_const_nhds (x := (1:ℝ))).sub ht)).smul
    (tendsto_const_nhds (x := ρ.mat))
  have h₂ := (Complex.continuous_ofReal.continuousAt.tendsto.comp ht).smul
    (tendsto_const_nhds (x := (mixed (dimension_pos ρ)).mat))
  simpa [depolarize, Function.comp_def] using (h₁.add h₂)

private theorem cfc_entropy_cont {T : Type*} [TopologicalSpace T] {d : ℕ}
    (f : T → Matrix (Fin d) (Fin d) ℂ) (hf : Continuous f) (hps : ∀ x, (f x).PosSemidef) :
    Continuous fun x => (cfc Real.negMulLog (f x)).trace.re := by
  have h : ContinuousOn (fun x => cfc Real.negMulLog (f x)) univ :=
    ContinuousOn.cfc_of_mem_nhdsSet (s := Set.univ) _ Filter.univ_mem hf.continuousOn
      (fun x _ => (hps x).isHermitian.isSelfAdjoint) Real.continuous_negMulLog.continuousOn
  exact Complex.continuous_re.comp (continuousOn_univ.mp h).matrix_trace

theorem continuous_partialTraceA {a b : ℕ} : Continuous (@partialTraceA a b) := by
  apply continuous_matrix
  intro i j
  dsimp [partialTraceA, partialTraceB]
  apply continuous_finsetSum
  intro k _
  apply continuous_id.matrix_elem

theorem continuous_partialTraceB {a b : ℕ} : Continuous (@partialTraceB a b) := by
  apply continuous_matrix
  intro i j
  dsimp [partialTraceA, partialTraceB]
  apply continuous_finsetSum
  intro k _
  apply continuous_id.matrix_elem

private theorem continuous_submatrix {d k : ℕ} (g : Fin k → Fin d) :
    Continuous fun M : Matrix (Fin d) (Fin d) ℂ => M.submatrix g g :=
  continuous_matrix fun i j => continuous_id.matrix_elem (g i) (g j)

theorem continuous_extensionCMI (a b e : ℕ) : Continuous (@extensionCMI a b e) := by
  have hAE : Continuous (@extensionAE a b e) :=
    continuous_partialTraceA.comp ((continuous_submatrix baeToAbe).comp (continuous_mat _))
  have hBE : Continuous (@extensionBE a b e) :=
    continuous_partialTraceA.comp ((continuous_submatrix _).comp (continuous_mat _))
  have hn (σ : DensityMatrix (a*b*e)) : extensionCMI σ =
      ((cfc Real.negMulLog (extensionAE σ)).trace.re +
      (cfc Real.negMulLog (extensionBE σ)).trace.re -
      (cfc Real.negMulLog σ.mat).trace.re -
      (cfc Real.negMulLog (partialTraceA σ.mat)).trace.re) / Real.log 2 :=
    (eq_div_iff (Real.log_pos (by norm_num : (1:ℝ)<2)).ne').mpr (extensionCMI_mul_log_two σ)
  simp_rw [funext hn]
  exact ((((cfc_entropy_cont _ hAE (fun σ => posSemidef_partialTraceA (σ.posSemidef.submatrix _))).add
    (cfc_entropy_cont _ hBE (fun σ => posSemidef_partialTraceA (σ.posSemidef.submatrix _)))).sub
    (cfc_entropy_cont _ (continuous_mat _) (fun σ => σ.posSemidef))).sub
    (cfc_entropy_cont _ (continuous_partialTraceA.comp (continuous_mat _))
      (fun σ => posSemidef_partialTraceA σ.posSemidef))).div_const _

theorem traceDistance_joint_cont (d : ℕ) :
    Continuous (fun p : DensityMatrix d × DensityMatrix d => traceDistance p.1 p.2) := by
  let A (p : DensityMatrix d × DensityMatrix d) := p.1.mat - p.2.mat
  have hA : Continuous A := ((continuous_mat _).comp continuous_fst).sub ((continuous_mat _).comp continuous_snd)
  have hh : ContinuousOn (fun p => cfc (fun t : ℝ => |t|) (A p)) univ :=
    ContinuousOn.cfc_of_mem_nhdsSet (s := Set.univ) _ Filter.univ_mem hA.continuousOn
      (fun p _ => (p.1.posSemidef.isHermitian.sub p.2.posSemidef.isHermitian).isSelfAdjoint)
      continuous_abs.continuousOn
  convert (continuous_const (y := (1/2:ℝ))).mul
    (Complex.continuous_re.comp (continuousOn_univ.mp hh).matrix_trace) using 1
  funext p
  exact (matrixTraceDistance_eq p.1 p.2).symm

/-- Point-to-set half trace distance using the catalogue's exact finite mixtures. -/
noncomputable def sepDistance {a b : ℕ} (ρ : DensityMatrix (a*b)) : ℝ :=
  sInf (traceDistance ρ '' {σ | @IsSeparable a b σ})

theorem continuous_sepDistance (a b : ℕ) : Continuous (@sepDistance a b) := by
  have hc : IsCompact {σ | @IsSeparable a b σ} :=
    (show Topology.IsInducing (@DensityMatrix.mat (a*b)) from ⟨rfl⟩).isCompact_iff.mpr
      (isCompact_separableMatrices a b)
  exact hc.continuous_sInf (traceDistance_joint_cont _)

private theorem ptrB_entry {a b : ℕ} (M : Matrix (Fin (a*b)) (Fin (a*b)) ℂ) (i j : Fin a) :
    partialTraceB M i j =
    ∑ k : Fin b, M (finProdFinEquiv (i,k)) (finProdFinEquiv (j,k)) := by
  simp only [partialTraceB, Matrix.of_apply]
  apply Finset.sum_congr rfl
  intro k _
  congr 1 <;> apply Fin.ext <;> simp [finProdFinEquiv, mul_comm, add_comm]

/-- Physical AB marginal of any state on ABE. -/
noncomputable def marginal {d e : ℕ} (τ : DensityMatrix (d*e)) : DensityMatrix d where
  mat := partialTraceB τ.mat
  posSemidef := by
    have h : partialTraceB τ.mat = ∑ j : Fin e,
        τ.mat.submatrix (fun i => finProdFinEquiv (i,j)) (fun i => finProdFinEquiv (i,j)) := by
      ext i k
      simp [ptrB_entry, Matrix.sum_apply, Matrix.submatrix]
    rw [h]
    exact Matrix.posSemidef_sum _ (fun j _ => τ.posSemidef.submatrix _)
  trace_one := by
    rw [Matrix.trace]
    simp only [Matrix.diag, ptrB_entry]
    rw [← Fintype.sum_prod_type (fun (p : Fin d × Fin e) => τ.mat (finProdFinEquiv p) (finProdFinEquiv p))]
    exact (finProdFinEquiv.sum_comp (fun i => τ.mat i i)).trans τ.trace_one

theorem continuous_marginal (d e : ℕ) : Continuous (@marginal d e) :=
  continuous_induced_rng.mpr (continuous_partialTraceB.comp (continuous_mat _))

/-- Any continuous pointwise lower bound on CMI extends from strictly positive
extensions to all extensions, at each fixed finite environment dimension. -/
theorem bound_of_fullRank {a b e : ℕ} (F : DensityMatrix (a*b) → ℝ) (hF : Continuous F)
    (h : ∀ τ : DensityMatrix (a*b*e), τ.mat.PosDef → F (marginal τ) ≤ extensionCMI τ)
    (τ : DensityMatrix (a*b*e)) : F (marginal τ) ≤ extensionCMI τ := by
  have ht := tendsto_depolarize τ
  exact le_of_tendsto_of_tendsto'
    (((hF.comp (continuous_marginal _ _)).tendsto _).comp ht)
    (((continuous_extensionCMI a b e).tendsto _).comp ht)
    (fun n => h _ (depolarize_posDef τ n))

theorem sepDistance_bound_of_fullRank {a b e : ℕ} (K : ℝ)
    (h : ∀ τ : DensityMatrix (a*b*e), τ.mat.PosDef →
      K * sepDistance (marginal τ)^2 ≤ extensionCMI τ)
    (ρ : DensityMatrix (a*b)) (τ : DensityMatrix (a*b*e)) (hρ : partialTraceB τ.mat = ρ.mat) :
    K * sepDistance ρ ^ 2 ≤ extensionCMI τ := by
  obtain rfl : ρ = marginal τ := by cases ρ; congr 1; exact hρ.symm
  exact bound_of_fullRank _ (continuous_const.mul ((continuous_sepDistance a b).pow 2)) h τ

private theorem state_ext {d : ℕ} {ρ σ : DensityMatrix d} (h : ρ.mat = σ.mat) : ρ = σ := by
  cases ρ
  cases σ
  congr 1

theorem marginal_depolarize {d e : ℕ} (τ : DensityMatrix (d*e)) (n : ℕ) :
    marginal (depolarize τ n) = depolarize (marginal τ) n := by
  have hd : 0 < d := dimension_pos (marginal τ)
  have he : 0 < e := Nat.pos_of_ne_zero (fun h => by simpa [h] using dimension_pos τ)
  apply state_ext
  ext i j
  change partialTraceB (depolarize τ n).mat i j = _
  rw [ptrB_entry]
  simp only [depolarize, mixed, marginal, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    ptrB_entry, Finset.sum_add_distrib, ← Finset.mul_sum]
  congr 1
  simp only [Matrix.one_apply, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq, and_true,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
  split_ifs <;> simp_all <;> field_simp <;> simp

theorem statement_of_fullRank_bound {c : ℝ} (hc : 0 < c)
    (h : ∀ (a b e : ℕ) (τ : DensityMatrix (a*b*e)), 1 < a → a ≤ b → τ.mat.PosDef →
      (2 * (c / (a:ℝ))) * sepDistance (marginal τ)^2 ≤ extensionCMI τ) :
    UniversalBound c := by
  apply statement_of_smaller_left c hc
  intro a b ha hab ρ
  by_cases ha1 : a = 1
  · simpa [min_eq_left hab] using faithfulness_min_one c a b ρ ((min_eq_left hab).trans ha1)
  obtain ⟨σ, hs, hm⟩ := exists_traceDistance_eq_sepInf ha (ha.trans_le hab) ρ
  change traceDistance ρ σ = sepDistance ρ at hm
  refine ⟨σ, hs, le_squashed_of_le_extensions ρ _ ?_⟩
  intro e τ hτ
  rw [hm, ← mul_assoc]
  exact sepDistance_bound_of_fullRank _ (fun τ' hp => h a b e τ' (by omega) hab hp) ρ τ hτ

end InfoTheory.Solutions.QuantumSquashedEntanglementFaithfulness.Regularize
end

-- Source: RegularizeMarginals.lean
section
open scoped Matrix BigOperators ComplexOrder

namespace InfoTheory.Solutions.QuantumSquashedEntanglementFaithfulness.Regularize

theorem posDef_partialTraceA {a b : ℕ} {M : Matrix (Fin (a*b)) (Fin (a*b)) ℂ}
    (ha : 0 < a) (h : M.PosDef) : (partialTraceA M).PosDef := by
  let : Nonempty (Fin a) := ⟨⟨0,ha⟩⟩
  have hp : partialTraceA M = ∑ i : Fin a,
      M.submatrix (fun j => finProdFinEquiv (i,j)) (fun j => finProdFinEquiv (i,j)) := by
    ext j k
    simp only [partialTraceA, Matrix.of_apply, Matrix.sum_apply, Matrix.submatrix_apply]
    apply Finset.sum_congr rfl
    intro i _
    congr 1 <;> apply Fin.ext <;> simp [finProdFinEquiv, Nat.add_comm, Nat.mul_comm]
  rw [hp]
  exact Matrix.posDef_sum Finset.univ_nonempty (fun i _ => h.submatrix (fun _ _ he =>
    congrArg Prod.snd (finProdFinEquiv.injective he)))

theorem posDef_partialTraceB {a b : ℕ} {M : Matrix (Fin (a*b)) (Fin (a*b)) ℂ}
    (hb : 0 < b) (h : M.PosDef) : (partialTraceB M).PosDef := by
  let : Nonempty (Fin b) := ⟨⟨0,hb⟩⟩
  have hp : partialTraceB M = ∑ j : Fin b,
      M.submatrix (fun i => finProdFinEquiv (i,j)) (fun i => finProdFinEquiv (i,j)) := by
    ext i k
    simp only [partialTraceB, Matrix.of_apply, Matrix.sum_apply, Matrix.submatrix_apply]
    apply Finset.sum_congr rfl
    intro j _
    congr 1 <;> apply Fin.ext <;> simp [finProdFinEquiv, Nat.add_comm, Nat.mul_comm]
  rw [hp]
  exact Matrix.posDef_sum Finset.univ_nonempty (fun j _ => h.submatrix (fun _ _ he =>
    congrArg Prod.fst (finProdFinEquiv.injective he)))

private lemma baeToAbe_asPair {a b e : ℕ} (i : Fin (b*(a*e))) :
    baeToAbe i = finProdFinEquiv (finProdFinEquiv (i.modNat.divNat, i.divNat), i.modNat.modNat) := by
  apply Fin.ext
  change (i.modNat.divNat.val * b + i.divNat.val) * e + i.modNat.modNat.val =
    i.modNat.modNat.val + e * (i.divNat.val + b * i.modNat.divNat.val)
  ac_rfl

theorem baeToAbe_injective (a b e : ℕ) : Function.Injective (@baeToAbe a b e) := by
  intro x y h
  simp only [baeToAbe_asPair, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq] at h
  apply finProdFinEquiv.symm.injective
  refine Prod.ext h.1.2 ?_
  apply finProdFinEquiv.symm.injective
  exact Prod.ext h.1.1 h.2

theorem extension_marginals_posDef {a b e : ℕ} (τ : DensityMatrix (a*b*e)) (hp : τ.mat.PosDef) :
    (extensionAE τ).PosDef ∧ (extensionBE τ).PosDef ∧ (partialTraceA τ.mat).PosDef ∧
      (marginal τ).mat.PosDef := by
  have hd := dimension_pos τ
  have ha : 0 < a := by cases a <;> simp_all
  have hb : 0 < b := by cases b <;> simp_all
  have he : 0 < e := by cases e <;> simp_all
  have hab : 0 < a*b := Nat.mul_pos ha hb
  exact ⟨posDef_partialTraceA hb (hp.submatrix (baeToAbe_injective a b e)),
    posDef_partialTraceA ha (hp.submatrix (Fin.cast_injective _)), posDef_partialTraceA hab hp,
    posDef_partialTraceB he hp⟩

end InfoTheory.Solutions.QuantumSquashedEntanglementFaithfulness.Regularize
end

-- Source: PositiveTest.lean
section
/-! Multiplicativity of the product-state upper bound for positive separable tests.
The two local input matrices may have arbitrary correlations between copies. -/
open scoped BigOperators Kronecker Matrix ComplexOrder MatrixOrder
open Matrix

namespace InfoTheory.Solutions.QuantumSquashedEntanglementFaithfulness.PositiveTest

abbrev Mat (α : Type*) := Matrix α α ℂ

variable {α β γ δ ι κ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
variable [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq δ]
variable [Fintype ι] [Fintype κ]

def leftMarginal (S : Mat (α × β)) : Mat α :=
  ∑ v : β, S.submatrix (fun i => (i,v)) (fun i => (i,v))

def rightMarginal (S : Mat (α × β)) : Mat β :=
  ∑ i : α, S.submatrix (fun v => (i,v)) (fun v => (i,v))

lemma leftMarginal_pos {S : Mat (α × β)} (hs : S.PosSemidef) : (leftMarginal S).PosSemidef :=
  Matrix.nonneg_iff_posSemidef.mp (Finset.sum_nonneg fun _ _ => (hs.submatrix _).nonneg)

lemma rightMarginal_pos {S : Mat (α × β)} (hs : S.PosSemidef) : (rightMarginal S).PosSemidef :=
  Matrix.nonneg_iff_posSemidef.mp (Finset.sum_nonneg fun _ _ => (hs.submatrix _).nonneg)

lemma trace_leftMarginal (S : Mat (α × β)) : (leftMarginal S).trace = S.trace := by
  simp only [leftMarginal, Matrix.trace, Matrix.diag, Matrix.sum_apply, Matrix.submatrix_apply, Fintype.sum_prod_type]

lemma trace_rightMarginal (S : Mat (α × β)) : (rightMarginal S).trace = S.trace := by
  simp only [rightMarginal, Matrix.trace, Matrix.diag, Matrix.sum_apply, Matrix.submatrix_apply, Fintype.sum_prod_type]
  exact Finset.sum_comm

lemma trace_kron_one (A : Mat α) (S : Mat (α × β)) :
    ((A ⊗ₖ (1 : Mat β)) * S).trace = (A * leftMarginal S).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.kronecker_apply, Matrix.one_apply, mul_ite, one_mul, mul_one, mul_zero,
    ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    leftMarginal, Matrix.sum_apply, Matrix.submatrix_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact Finset.sum_comm

lemma trace_one_kron (B : Mat β) (S : Mat (α × β)) :
    (((1 : Mat α) ⊗ₖ B) * S).trace = (B * rightMarginal S).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.kronecker_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_irrel, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    rightMarginal, Matrix.sum_apply, Matrix.submatrix_apply, Finset.mul_sum, Finset.sum_const_zero]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  exact Finset.sum_comm

/-- Residual state on the second subsystem after an outcome with Kraus operator C
on the first. The trace retains the probability of the outcome. -/
def condition (C : Mat α) (S : Mat (α × β)) : Mat β :=
  rightMarginal ((C ⊗ₖ (1 : Mat β)) * S * (C ⊗ₖ (1 : Mat β))ᴴ)

lemma condition_pos (C : Mat α) {S : Mat (α × β)} (hS : S.PosSemidef) :
    (condition C S).PosSemidef :=
  rightMarginal_pos (hS.mul_mul_conjTranspose_same _)

lemma trace_condition (C : Mat α) (S : Mat (α × β)) (B : Mat β) :
    (B * condition C S).trace = (((Cᴴ * C) ⊗ₖ B) * S).trace := by
  rw [condition, ← trace_one_kron, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    Matrix.trace_mul_comm _ (_ᴴ)]
  simp only [← Matrix.mul_assoc, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

lemma trace_condition_one (C : Mat α) (S : Mat (α × β)) :
    (condition C S).trace = ((Cᴴ * C) * leftMarginal S).trace := by
  simpa [trace_kron_one] using trace_condition C S (1 : Mat β)

def value (A S : Mat α) : ℝ := (A * S).trace.re

/-- A homogeneous form of an upper bound on the support function over SEP. -/
def Bounded (A : ι → Mat α) (B : ι → Mat β) (K : ℝ) : Prop :=
  ∀ S : Mat α, S.PosSemidef → ∀ T : Mat β, T.PosSemidef →
    ∑ i, value (A i) S * value (B i) T ≤ K * S.trace.re * T.trace.re

/-- Tensoring positive product tests preserves the product of their support bounds.
The residual test need only satisfy the asserted bound. -/
theorem tensor_bounded (A : ι → Mat α) (B : ι → Mat β)
    (C : κ → Mat γ) (D : κ → Mat δ) {K L : ℝ}
    (hA : ∀ i, (A i).PosSemidef) (hB : ∀ i, (B i).PosSemidef)
    (hK : Bounded A B K) (hL : Bounded C D L) (hLn : 0 ≤ L) :
    Bounded (fun x : ι × κ => A x.1 ⊗ₖ C x.2) (fun x : ι × κ => B x.1 ⊗ₖ D x.2) (K * L) := by
  intro S hS T hT
  choose a ha using fun i => CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (hA i).nonneg
  choose b hb using fun i => CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (hB i).nonneg
  change ∀ i, A i = (a i)ᴴ * a i at ha
  change ∀ i, B i = (b i)ᴴ * b i at hb
  rw [Fintype.sum_prod_type]
  calc
    _ ≤ ∑ i, L * (condition (a i) S).trace.re * (condition (b i) T).trace.re := by
      apply Finset.sum_le_sum
      intro i _
      simpa only [value, trace_condition, ← ha, ← hb] using hL
        (condition (a i) S) (condition_pos _ hS) (condition (b i) T) (condition_pos _ hT)
    _ = L * ∑ i, value (A i) (leftMarginal S) * value (B i) (leftMarginal T) := by
      simp only [trace_condition_one, ← ha, ← hb, value, Finset.mul_sum, mul_assoc]
    _ ≤ L * (K * (leftMarginal S).trace.re * (leftMarginal T).trace.re) :=
      mul_le_mul_of_nonneg_left (hK _ (leftMarginal_pos hS) _ (leftMarginal_pos hT)) hLn
    _ = _ := by rw [trace_leftMarginal, trace_leftMarginal]; ring

end InfoTheory.Solutions.QuantumSquashedEntanglementFaithfulness.PositiveTest
end

-- Source: RegularizeBasis.lean
section
/-! Exact changes of basis between the catalogue's flattened ABE indices and
ordinary tensor-product indices, with Bob as first party. -/

open scoped Matrix BigOperators Kronecker ComplexOrder
open Matrix

namespace InfoTheory.Solutions.QuantumSquashedEntanglementFaithfulness.Regularize

variable {a b e : ℕ}

abbrev pack {a b : ℕ} (i : Fin a) (j : Fin b) := finProdFinEquiv (i,j)

def layoutIdx (a b e : ℕ) : Fin b × (Fin a × Fin e) ≃ Fin (a*b*e) where
  toFun x := pack (pack x.2.1 x.1) x.2.2
  invFun i := let q := finProdFinEquiv.symm i
              let p := finProdFinEquiv.symm q.1
              (p.2, p.1, q.2)
  left_inv x := by simp [pack]
  right_inv i := by
    have hh {m n : ℕ} (v : Fin (m*n)) : pack v.divNat v.modNat = v := finProdFinEquiv.apply_symm_apply v
    change pack (pack i.divNat.divNat i.divNat.modNat) i.modNat = i
    rw [hh, hh]

def tensorState (τ : DensityMatrix (a*b*e)) :=
  τ.mat.submatrix (layoutIdx a b e) (layoutIdx a b e)

theorem tensorState_trace (τ : DensityMatrix (a*b*e)) : (tensorState τ).trace = 1 :=
  ((layoutIdx a b e).sum_comp (fun i => τ.mat i i)).trans τ.trace_one

theorem tensorState_posDef (τ : DensityMatrix (a*b*e)) (h : τ.mat.PosDef) : (tensorState τ).PosDef :=
  h.submatrix (layoutIdx a b e).injective

private lemma ptrA_entries {m n : ℕ} (M : Matrix (Fin (m*n)) (Fin (m*n)) ℂ) (i j : Fin n) :
    partialTraceA M i j = ∑ k : Fin m, M (pack k i) (pack k j) := by
  simp only [partialTraceA, Matrix.of_apply]
  apply Finset.sum_congr rfl
  intro k _
  congr 1 <;> apply Fin.ext <;> simp [pack, finProdFinEquiv, Nat.mul_comm, Nat.add_comm]

private lemma ptrB_entries {m n : ℕ} (M : Matrix (Fin (m*n)) (Fin (m*n)) ℂ) (i j : Fin m) :
    partialTraceB M i j = ∑ k : Fin n, M (pack i k) (pack j k) := by
  simp only [partialTraceB, Matrix.of_apply]
  apply Finset.sum_congr rfl
  intro k _
  congr 1 <;> apply Fin.ext <;> simp [pack, finProdFinEquiv, Nat.mul_comm, Nat.add_comm]

private lemma pack_split {m n : ℕ} (i : Fin m) (j : Fin n) :
    (pack i j).divNat = i ∧ (pack i j).modNat = j := by
  have h := finProdFinEquiv.symm_apply_apply (i,j)
  exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩

private lemma baeToAbe_on_pack (i : Fin a) (j : Fin b) (k : Fin e) :
    baeToAbe (pack j (pack i k)) = pack (pack i j) k := by
  have h : ∀ z : Fin (b*(a*e)), baeToAbe z = pack (pack z.modNat.divNat z.divNat) z.modNat.modNat := by
    intro z
    apply Fin.ext
    change (z.modNat.divNat.val * b + z.divNat.val) * e + z.modNat.modNat.val =
      z.modNat.modNat.val + e * (z.divNat.val + b * z.modNat.divNat.val)
    ac_rfl
  rw [h, (pack_split _ _).1, (pack_split _ _).2, (pack_split _ _).1, (pack_split _ _).2]

private lemma cast_assoc_on_pack (i : Fin a) (j : Fin b) (k : Fin e) :
    Fin.cast (Nat.mul_assoc a b e).symm (pack i (pack j k)) = pack (pack i j) k := by
  apply Fin.ext
  change k.val + e*j.val + (b*e)*i.val = k.val + e*(j.val + b*i.val)
  ring

theorem tensor_marginalAE (τ : DensityMatrix (a*b*e)) :
    PositiveTest.rightMarginal (tensorState τ) =
    (extensionAE τ).submatrix finProdFinEquiv finProdFinEquiv := by
  ext ⟨i,k⟩ ⟨i',k'⟩
  simp only [PositiveTest.rightMarginal, tensorState, Matrix.sum_apply, Matrix.submatrix_apply,
    extensionAE, ptrA_entries]
  apply Finset.sum_congr rfl
  intro j _
  simp only [baeToAbe_on_pack]
  rfl

def tensorABE (τ : DensityMatrix (a*b*e)) :=
  (tensorState τ).submatrix (fun x : Fin a × (Fin b × Fin e) => (x.2.1,x.1,x.2.2))
    (fun x : Fin a × (Fin b × Fin e) => (x.2.1,x.1,x.2.2))

theorem tensor_marginalBE (τ : DensityMatrix (a*b*e)) :
    PositiveTest.rightMarginal (tensorABE τ) =
    (extensionBE τ).submatrix finProdFinEquiv finProdFinEquiv := by
  ext ⟨j,k⟩ ⟨j',k'⟩
  simp only [PositiveTest.rightMarginal, tensorABE, tensorState, Matrix.sum_apply, Matrix.submatrix_apply,
    extensionBE, ptrA_entries]
  apply Finset.sum_congr rfl
  intro i _
  simp only [cast_assoc_on_pack]
  rfl

theorem tensor_marginalE (τ : DensityMatrix (a*b*e)) :
    PositiveTest.rightMarginal (PositiveTest.rightMarginal (tensorState τ)) = partialTraceA τ.mat := by
  ext k l
  simp only [PositiveTest.rightMarginal, tensorState, Matrix.sum_apply, Matrix.submatrix_apply, ptrA_entries]
  change (∑ i : Fin a, ∑ j : Fin b, τ.mat (pack (pack i j) k) (pack (pack i j) l)) = _
  rw [← Fintype.sum_prod_type (fun p : Fin a × Fin b =>
    τ.mat (pack (finProdFinEquiv p) k) (pack (finProdFinEquiv p) l))]
  exact finProdFinEquiv.sum_comp (fun i => τ.mat (pack i k) (pack i l))

private lemma kron_on_pack {m n : ℕ} (F : PositiveTest.Mat (Fin m)) (G : PositiveTest.Mat (Fin n))
    (i i' : Fin m) (j j' : Fin n) : kronMat F G (pack i j) (pack i' j') = F i i' * G j j' := by
  change F (pack i j).divNat (pack i' j').divNat * G (pack i j).modNat (pack i' j').modNat = _
  rw [(pack_split _ _).1, (pack_split _ _).1, (pack_split _ _).2, (pack_split _ _).2]

theorem trace_reindex_product {n m : Type*} [Fintype n] [Fintype m]
    (f : n ≃ m) (U V : PositiveTest.Mat m) :
    (U.submatrix f f * V.submatrix f f).trace = (U * V).trace := by
  rw [Matrix.submatrix_mul_equiv]
  exact f.sum_comp (fun i => (U * V) i i)

theorem trace_marginal_kron_one {d t : ℕ} (τ : DensityMatrix (d*t)) (W : PositiveTest.Mat (Fin d)) :
    (τ.mat * kronMat W (1 : PositiveTest.Mat (Fin t))).trace = ((marginal τ).mat * W).trace := by
  rw [← trace_reindex_product finProdFinEquiv]
  have hk : (kronMat W (1 : PositiveTest.Mat (Fin t))).submatrix finProdFinEquiv finProdFinEquiv =
      W ⊗ₖ (1 : PositiveTest.Mat (Fin t)) := by
    ext ⟨i,j⟩ ⟨k,l⟩
    exact kron_on_pack _ _ _ _ _ _
  rw [hk, Matrix.trace_mul_comm, PositiveTest.trace_kron_one, Matrix.trace_mul_comm]
  congr 2
  ext i j
  simp [PositiveTest.leftMarginal, Matrix.sum_apply, Matrix.submatrix_apply, marginal, ptrB_entries]

/-- One-copy expectation of the conditional product effect in ordinary BAE coordinates. -/
theorem trace_tensor_effect (τ : DensityMatrix (a*b*e))
    (F : PositiveTest.Mat (Fin a)) (G : PositiveTest.Mat (Fin b)) :
    ((tensorState τ) * (G ⊗ₖ (F ⊗ₖ (1 : PositiveTest.Mat (Fin e))))).trace =
      ((marginal τ).mat * kronMat F G).trace := by
  rw [← trace_marginal_kron_one]
  have h : G ⊗ₖ (F ⊗ₖ (1 : PositiveTest.Mat (Fin e))) =
      (kronMat (kronMat F G) (1 : PositiveTest.Mat (Fin e))).submatrix (layoutIdx a b e) (layoutIdx a b e) := by
    ext ⟨j,i,k⟩ ⟨j',i',k'⟩
    change G j j' * (F i i' * (1 : PositiveTest.Mat (Fin e)) k k') =
      kronMat _ _ (pack (pack i j) k) (pack (pack i' j') k')
    rw [kron_on_pack, kron_on_pack]
    ring
  rw [h]
  exact trace_reindex_product _ _ _

end InfoTheory.Solutions.QuantumSquashedEntanglementFaithfulness.Regularize
end

-- Source: DataProcessingCore.lean
section
open scoped MatrixOrder Matrix.Norms.L2Operator
namespace InfoTheory.Solutions.QuantumSquashedEntanglementFaithfulness

/-- Quantum relative entropy in nats for positive definite matrices. -/
noncomputable def relNat {n : Type*} [Fintype n] [DecidableEq n]
    (X Y : Matrix n n ℂ) : ℝ := (X * (CFC.log X - CFC.log Y)).trace.re

end InfoTheory.Solutions.QuantumSquashedEntanglementFaithfulness
end

-- Source: EntropicPinching.lean
section
/-!
# Pinching and logarithmic losses

The finite pinching inequality also appears as `pinching_bound` in Physlib's
`QuantumInfo/Channels/Pinching.lean` (Leonardo A. Lessa and Alex Meiburg).
Here it is proved for the catalogue's plain matrices by summing positive squares.
-/

open scoped Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator BigOperators
namespace InfoTheory.Solutions.QuantumSquashedEntanglementFaithfulness

variable {n κ : Type*} [Fintype n] [DecidableEq n] [Fintype κ]

def pinch (P : κ → Matrix n n ℂ) (X : Matrix n n ℂ) := ∑ i, P i * X * P i

theorem le_card_smul_pinch (P : κ → Matrix n n ℂ) (X : Matrix n n ℂ)
    (hP : ∀ i, (P i).IsHermitian) (hs : ∑ i, P i = 1) (hX : X.PosSemidef) :
    X ≤ (Fintype.card κ : ℝ) • pinch P X := by
  have hcross (i j : κ) :
      P i * X * P j + P j * X * P i ≤ P i * X * P i + P j * X * P j := by
    rw [← sub_nonneg]
    convert (hX.conjTranspose_mul_mul_same (P i - P j)).nonneg using 1
    rw [Matrix.conjTranspose_sub, (hP i).eq, (hP j).eq]
    noncomm_ring
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) (fun j _ => hcross i j))
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hs,
    Matrix.mul_one, Matrix.one_mul, Finset.sum_const, Finset.card_univ] at h
  apply (smul_le_smul_iff_of_pos_left (show (0 : ℝ) < 2 by norm_num)).mp
  simpa [two_smul, Nat.cast_smul_eq_nsmul, pinch, Matrix.mul_assoc, ← Finset.mul_sum] using h

/-- The loss in matrix logarithm from a pinching with `v` outcomes is at most `log v`. -/
theorem log_le_log_pinch_add (P : κ → Matrix n n ℂ) (X : Matrix n n ℂ)
    [Nonempty κ] (hP : ∀ i, (P i).IsHermitian) (hs : ∑ i, P i = 1) (hX : X.PosDef) :
    CFC.log X ≤ CFC.log (pinch P X) + Real.log (Fintype.card κ) • (1 : Matrix n n ℂ) := by
  have hv : 0 < (Fintype.card κ : ℝ) := by exact_mod_cast Fintype.card_pos
  have h := le_card_smul_pinch P X hP hs hX.posSemidef
  have hpos : IsStrictlyPositive ((Fintype.card κ : ℝ) • pinch P X) := hX.isStrictlyPositive.of_le h
  have hpinch : IsStrictlyPositive (pinch P X) := by
    have hi := (Matrix.isStrictlyPositive_iff_posDef.mp hpos).smul (inv_pos.mpr hv)
    simpa [smul_smul, hv.ne'] using hi.isStrictlyPositive
  simpa [CFC.log_smul' _ hv hpinch, Algebra.algebraMap_eq_smul_one, add_comm] using
    CFC.log_le_log h hX.isStrictlyPositive


/-- On commuting positive definite matrices, the logarithm splits the product. -/
theorem log_mul_of_commute {A B : Matrix n n ℂ} (hA : A.PosDef) (hB : B.PosDef)
    (h : Commute A B) : CFC.log (A * B) = CFC.log A + CFC.log B := by
  have hc : Commute (CFC.log A) (CFC.log B) :=
    ((h.cfc_real Real.log).symm.cfc_real Real.log).symm
  have he : NormedSpace.exp (CFC.log A + CFC.log B) = A * B := by
    rw [Matrix.exp_add_of_commute _ _ hc, CFC.exp_log A hA.isStrictlyPositive,
      CFC.exp_log B hB.isStrictlyPositive]
  rw [← he, CFC.log_exp _ (IsSelfAdjoint.log.add IsSelfAdjoint.log)]


noncomputable local instance (A : Matrix n n ℂ) : Fintype (spectrum ℝ A) := Fintype.ofFinite _

private noncomputable def indicator (z : ℝ) (x : ℝ) : ℝ := if x = z then 1 else 0

noncomputable def spectralProjector (A : Matrix n n ℂ) (z : spectrum ℝ A) : Matrix n n ℂ :=
  cfc (indicator z.val) A

noncomputable def spectralPinch (A X : Matrix n n ℂ) : Matrix n n ℂ :=
  pinch (spectralProjector A) X

theorem spectralProjector_hermitian (A : Matrix n n ℂ) (z : spectrum ℝ A) :
    (spectralProjector A z).IsHermitian := cfc_predicate _ A

theorem spectralProjector_sum (A : Matrix n n ℂ) (hA : A.IsHermitian) :
    ∑ z, spectralProjector A z = 1 := by
  classical
  unfold spectralProjector
  rw [← cfc_sum_univ _ A (fun _ => A.finite_real_spectrum.continuousOn _)]
  trans cfc (fun _ : ℝ => (1 : ℝ)) A
  · apply cfc_congr
    intro x hx
    simp only [Finset.sum_apply]
    exact (Finset.sum_eq_single (⟨x, hx⟩ : spectrum ℝ A)
      (fun j _ hj => if_neg (fun he => hj (Subtype.ext he.symm)))
      (fun h => False.elim (h (Finset.mem_univ _)))).trans (by simp)
  · exact cfc_const_one ℝ A hA

theorem spectralProjector_eigen (A : Matrix n n ℂ) (hA : A.IsHermitian)
    (z : spectrum ℝ A) : A * spectralProjector A z = (z.val : ℝ) • spectralProjector A z := by
  have hi := A.finite_real_spectrum.continuousOn (indicator z.val)
  unfold spectralProjector
  conv_lhs => lhs; rw [← cfc_id ℝ A hA.isSelfAdjoint]
  rw [← cfc_mul _ _ _ continuousOn_id hi, ← cfc_const_mul _ _ _ hi]
  apply cfc_congr
  intro x _
  by_cases hx : x = z.val <;> simp [indicator, hx]


theorem spectralProjector_idempotent (A : Matrix n n ℂ) (z : spectrum ℝ A) :
    spectralProjector A z * spectralProjector A z = spectralProjector A z := by
  have hi := A.finite_real_spectrum.continuousOn (indicator z.val)
  unfold spectralProjector
  rw [← cfc_mul _ _ _ hi hi]
  exact cfc_congr (fun x _ => by by_cases h : x = z.val <;> simp [indicator, h])

/-- A pinching preserves the trace pairing with every observable commuting with its center. -/
theorem trace_mul_spectralPinch (A X T : Matrix n n ℂ) (hA : A.IsHermitian) (h : Commute A T) :
    (T * spectralPinch A X).trace = (T * X).trace := by
  have hind (z : spectrum ℝ A) :
      (T * (spectralProjector A z * X * spectralProjector A z)).trace =
      (T * spectralProjector A z * X).trace := by
    let P := spectralProjector A z
    have hP : P * P = P := spectralProjector_idempotent A z
    have hc : Commute P T := h.cfc_real _
    change (T * (P * X * P)).trace = (T * P * X).trace
    calc
      _ = ((T * P) * X * P).trace := by simp [Matrix.mul_assoc]
      _ = (P * (T * P) * X).trace := Matrix.trace_mul_cycle _ _ _
      _ = _ := by rw [← Matrix.mul_assoc P T P, hc.eq, Matrix.mul_assoc T P P, hP]
  rw [spectralPinch, pinch, Finset.mul_sum, Matrix.trace_sum]
  simp_rw [hind]
  rw [← Matrix.trace_sum, ← Finset.sum_mul, ← Finset.mul_sum, spectralProjector_sum A hA,
    Matrix.mul_one]

theorem spectralPinch_commute (A X : Matrix n n ℂ) (hA : A.IsHermitian) :
    Commute A (spectralPinch A X) := by
  unfold spectralPinch pinch
  rw [commute_iff_eq, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro z _
  have h := spectralProjector_eigen A hA z
  have hc : Commute (spectralProjector A z) A := (Commute.refl A).cfc_real (indicator z.val)
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.mul_assoc (spectralProjector A z * X), hc.eq, h, Matrix.mul_smul]

private theorem nonempty_spectrum [Nonempty n] (A : Matrix n n ℂ) (hA : A.IsHermitian) :
    Nonempty (spectrum ℝ A) :=
  ⟨⟨_, hA.eigenvalues_mem_spectrum_real (Classical.arbitrary n)⟩⟩

theorem spectralPinch_posDef [Nonempty n] (A X : Matrix n n ℂ) (hA : A.IsHermitian)
    (hX : X.PosDef) : (spectralPinch A X).PosDef := by
  let _ := nonempty_spectrum A hA
  have hv : 0 < (Fintype.card (spectrum ℝ A) : ℝ) := by exact_mod_cast Fintype.card_pos
  have hb := le_card_smul_pinch _ X (spectralProjector_hermitian A) (spectralProjector_sum A hA)
    hX.posSemidef
  have hp := Matrix.isStrictlyPositive_iff_posDef.mp (hX.isStrictlyPositive.of_le hb)
  unfold spectralPinch
  convert! hp.smul (inv_pos.mpr hv) using 1
  rw [smul_smul, inv_mul_cancel₀ hv.ne', one_smul]

theorem log_le_log_spectralPinch [Nonempty n] (A X : Matrix n n ℂ) (hA : A.IsHermitian)
    (hX : X.PosDef) : CFC.log X ≤ CFC.log (spectralPinch A X) +
      Real.log (Nat.card (spectrum ℝ A)) • (1 : Matrix n n ℂ) := by
  let _ := nonempty_spectrum A hA
  simpa [Nat.card_eq_fintype_card, spectralPinch] using
    log_le_log_pinch_add _ X (spectralProjector_hermitian A) (spectralProjector_sum A hA) hX


private theorem posDef_mul_commute {A B : Matrix n n ℂ} (hA : A.PosDef) (hB : B.PosDef)
    (hc : Commute A B) : (A * B).PosDef :=
  Matrix.isStrictlyPositive_iff_posDef.mp
    ⟨hc.mul_nonneg hA.posSemidef.nonneg hB.posSemidef.nonneg, hA.isUnit.mul hB.isUnit⟩

private theorem commute_inv_left {A B : Matrix n n ℂ} (hA : A.PosDef) (h : Commute A B) :
    Commute A⁻¹ B := by
  let _ := hA.isUnit.invertible
  rw [← Matrix.invOf_eq_nonsing_inv]
  exact h.invOf_left

theorem log_matrix_inv {A : Matrix n n ℂ} (hA : A.PosDef) : CFC.log A⁻¹ = -CFC.log A := by
  have h := log_mul_of_commute hA.inv hA (commute_inv_left hA (Commute.refl A))
  rw [A.nonsing_inv_mul (Matrix.isUnit_iff_isUnit_det A |>.mp hA.isUnit), CFC.log_one] at h
  exact eq_neg_of_add_eq_zero_left h.symm

/-- A positive spectral tilt; because the two factors commute it is also a sandwich. -/
noncomputable def pinchTilt (G X : Matrix n n ℂ) : Matrix n n ℂ := G * spectralPinch G X

theorem pinchTilt_posDef [Nonempty n] {G X : Matrix n n ℂ} (hG : G.PosDef) (hX : X.PosDef) :
    (pinchTilt G X).PosDef := posDef_mul_commute hG
      (spectralPinch_posDef G X hG.isHermitian hX) (spectralPinch_commute G X hG.isHermitian)

theorem trace_pinchTilt {G X : Matrix n n ℂ} (hG : G.IsHermitian) :
    (pinchTilt G X).trace = (G * X).trace := trace_mul_spectralPinch G X G hG (.refl _)

theorem log_le_log_pinchTilt [Nonempty n] {G X : Matrix n n ℂ} (hG : G.PosDef) (hX : X.PosDef) :
    CFC.log G + CFC.log X ≤ CFC.log (pinchTilt G X) +
      Real.log (Nat.card (spectrum ℝ G)) • (1 : Matrix n n ℂ) := by
  rw [pinchTilt, log_mul_of_commute hG (spectralPinch_posDef G X hG.isHermitian hX)
    (spectralPinch_commute G X hG.isHermitian), add_assoc]
  gcongr
  exact log_le_log_spectralPinch G X hG.isHermitian hX

/-- Full-rank comparison operator obtained by first pinching on C and then on BC.
Both inputs are represented on the common amplified space. -/
noncomputable def twicePinchedComparison (B C W : Matrix n n ℂ) : Matrix n n ℂ :=
  pinchTilt B (C⁻¹ * spectralPinch C W)

theorem twicePinchedComparison_posDef [Nonempty n] {B C W : Matrix n n ℂ}
    (hB : B.PosDef) (hC : C.PosDef) (hW : W.PosDef) :
    (twicePinchedComparison B C W).PosDef :=
  pinchTilt_posDef hB (posDef_mul_commute hC.inv (spectralPinch_posDef C W hC.isHermitian hW)
    (commute_inv_left hC (spectralPinch_commute C W hC.isHermitian)))

theorem log_le_twicePinchedComparison [Nonempty n] {B C W : Matrix n n ℂ}
    (hB : B.PosDef) (hC : C.PosDef) (hW : W.PosDef) :
    CFC.log B + CFC.log W - CFC.log C ≤ CFC.log (twicePinchedComparison B C W) +
      (Real.log (Nat.card (spectrum ℝ C)) + Real.log (Nat.card (spectrum ℝ B))) •
        (1 : Matrix n n ℂ) := by
  let W' := spectralPinch C W
  let Z := C⁻¹ * W'
  have hW' : W'.PosDef := spectralPinch_posDef C W hC.isHermitian hW
  have hc : Commute C⁻¹ W' := commute_inv_left hC (spectralPinch_commute C W hC.isHermitian)
  have hZ : Z.PosDef := posDef_mul_commute hC.inv hW' hc
  have hs : CFC.log Z = -CFC.log C + CFC.log W' := by
    rw [show Z = C⁻¹ * W' from rfl, log_mul_of_commute hC.inv hW' hc, log_matrix_inv hC]
  have h1 := log_le_log_spectralPinch C W hC.isHermitian hW
  have h2 := log_le_log_pinchTilt hB hZ
  let c := Real.log (Nat.card (spectrum ℝ C))
  let b := Real.log (Nat.card (spectrum ℝ B))
  change CFC.log W ≤ CFC.log W' + c • 1 at h1
  change CFC.log B + CFC.log Z ≤ CFC.log (twicePinchedComparison B C W) + b • 1 at h2
  change _ ≤ _ + (c + b) • _
  calc
    _ ≤ CFC.log B + (CFC.log W' + c • 1) - CFC.log C := by gcongr
    _ = (CFC.log B + CFC.log Z) + c • 1 := by rw [hs]; abel
    _ ≤ (CFC.log (twicePinchedComparison B C W) + b • 1) + c • 1 := by gcongr
    _ = _ := by rw [add_smul]; abel


/-- Taking the trace against a positive matrix preserves a Löwner lower bound. -/
theorem re_trace_mul_mono {R X Y : Matrix n n ℂ} (hR : R.PosSemidef) (h : X ≤ Y) :
    (R * X).trace.re ≤ (R * Y).trace.re := by
  obtain ⟨K, hk⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hR.nonneg
  have hpos := (Matrix.le_iff.mp h).mul_mul_conjTranspose_same K
  have hre := (RCLike.nonneg_iff.mp hpos.trace_nonneg).1
  rw [Matrix.trace_mul_cycle] at hre
  change 0 ≤ ((Kᴴ * K) * (Y - X)).trace.re at hre
  have hR' : R = Kᴴ * K := hk
  rw [← hR', Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re] at hre
  exact sub_nonneg.mp hre

/-- Integrated two-pinching bound for a catalogue density matrix. -/
theorem trace_log_le_twicePinchedComparison {d : ℕ} [Nonempty (Fin d)]
    (ρ : DensityMatrix d) {B C W : Matrix (Fin d) (Fin d) ℂ}
    (hB : B.PosDef) (hC : C.PosDef) (hW : W.PosDef) :
    (ρ.mat * (CFC.log B + CFC.log W - CFC.log C)).trace.re ≤
      (ρ.mat * CFC.log (twicePinchedComparison B C W)).trace.re +
        Real.log (Nat.card (spectrum ℝ C)) + Real.log (Nat.card (spectrum ℝ B)) := by
  have hl := re_trace_mul_mono ρ.posSemidef (log_le_twicePinchedComparison hB hC hW)
  simpa only [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_add, Matrix.trace_smul,
    ρ.trace_one, Complex.real_smul, mul_one, Complex.ofReal_re, Complex.add_re, add_assoc] using hl

end InfoTheory.Solutions.QuantumSquashedEntanglementFaithfulness
end

-- Source: RecoveryLocal.lean
section
open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder
open Matrix

namespace InfoTheory.Solutions.QuantumSquashedEntanglementFaithfulness.RecoveryLocal

abbrev Mat (ι : Type*) := Matrix ι ι ℂ

variable {B E F A : Type*} [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]
  [Fintype F] [DecidableEq F] [Fintype A] [DecidableEq A]

/-- Finite sums of tensor products of positive semidefinite matrices. Any positive
weight can be absorbed into either factor. -/
def sepCone (B E : Type*) := AddSubmonoid.closure
  {X : Mat (B × E) | ∃ (P : Mat B) (Q : Mat E), P.PosSemidef ∧ Q.PosSemidef ∧ X = P ⊗ₖ Q}

theorem product_mem_sepCone {P : Mat B} {Q : Mat E} (hp : P.PosSemidef) (hq : Q.PosSemidef) :
    P ⊗ₖ Q ∈ sepCone B E := AddSubmonoid.subset_closure ⟨P,Q,hp,hq,rfl⟩

theorem sepCone_posSemidef {X : Mat (B × E)} (hx : X ∈ sepCone B E) : X.PosSemidef := by
  induction hx using AddSubmonoid.closure_induction with
  | mem x hx => obtain ⟨P,Q,hp,hq,rfl⟩ := hx; exact hp.kronecker hq
  | zero => exact PosSemidef.zero
  | add _ _ _ _ hx hy => exact hx.add hy

theorem local_congruence {X : Mat (B × E)} (hx : X ∈ sepCone B E) (K : Matrix F E ℂ) :
    ((1 : Mat B) ⊗ₖ K) * X * ((1 : Mat B) ⊗ₖ K)ᴴ ∈ sepCone B F := by
  induction hx using AddSubmonoid.closure_induction with
  | mem x hx =>
    obtain ⟨P,Q,hp,hq,rfl⟩ := hx
    rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, ← mul_kronecker_mul]
    simpa using product_mem_sepCone hp (hq.mul_mul_conjTranspose_same K)
  | zero => simpa using (sepCone B F).zero_mem
  | add _ _ _ _ hx hy =>
    simpa [Matrix.mul_add, Matrix.add_mul] using (sepCone B F).add_mem hx hy

theorem local_kraus {κ : Type*} [Fintype κ] {X : Mat (B × E)}
    (hx : X ∈ sepCone B E) (K : κ → Matrix F E ℂ) :
    ∑ i, ((1 : Mat B) ⊗ₖ K i) * X * ((1 : Mat B) ⊗ₖ K i)ᴴ ∈ sepCone B F :=
  (sepCone B F).sum_mem fun i _ => local_congruence hx (K i)

/-- Insert an identity factor between the two original parties. -/
def insertIdentity (A : Type*) [DecidableEq A] (X : Mat (B × E)) : Mat (B × (A × E)) :=
  Matrix.of fun i j ↦ if i.2.1 = j.2.1 then X (i.1,i.2.2) (j.1,j.2.2) else 0

theorem insertIdentity_product (P : Mat B) (Q : Mat E) :
    insertIdentity A (P ⊗ₖ Q) = P ⊗ₖ ((1 : Mat A) ⊗ₖ Q) := by
  ext ⟨b,i,e⟩ ⟨c,j,f⟩
  by_cases h : i = j <;> simp [insertIdentity, Matrix.one_apply, h]

theorem insertIdentity_add (X Y : Mat (B × E)) :
    insertIdentity A (X+Y) = insertIdentity A X + insertIdentity A Y := by
  ext ⟨b,i,e⟩ ⟨c,j,f⟩
  by_cases h : i = j <;> simp [insertIdentity, h]

@[simp] theorem insertIdentity_zero : insertIdentity A (0 : Mat (B × E)) = 0 := by
  ext ⟨b,i,e⟩ ⟨c,j,f⟩
  simp [insertIdentity]

theorem insertIdentity_mem_sepCone {X : Mat (B × E)} (hx : X ∈ sepCone B E) :
    insertIdentity A X ∈ sepCone B (A × E) := by
  induction hx using AddSubmonoid.closure_induction with
  | mem _ hx =>
    obtain ⟨P,Q,hp,hq,rfl⟩ := hx
    rw [insertIdentity_product]
    exact product_mem_sepCone hp (PosSemidef.one.kronecker hq)
  | zero => simpa using (sepCone B (A × E)).zero_mem
  | add _ _ _ _ hx hy => simpa [insertIdentity_add] using (sepCone B (A × E)).add_mem hx hy

/-- Tensoring a square matrix with an identity gives a unital star algebra homomorphism. -/
def lift (B : Type*) [Fintype B] [DecidableEq B] {E : Type*} [Fintype E] [DecidableEq E] :
    Mat E →⋆ₐ[ℝ] Mat (B × E) where
  toFun X := (1 : Mat B) ⊗ₖ X
  map_zero' := kronecker_zero _
  map_one' := one_kronecker_one
  map_add' := kronecker_add _
  map_mul' X Y := by rw [← mul_kronecker_mul, Matrix.one_mul]
  commutes' r := by rw [Algebra.algebraMap_eq_smul_one, kronecker_smul, one_kronecker_one,
    Algebra.algebraMap_eq_smul_one]
  map_star' X := by simp only [star_eq_conjTranspose, conjTranspose_kronecker, conjTranspose_one]

theorem lift_spectrum [Nonempty B] (Q : Mat E) : spectrum ℝ (lift B Q) = spectrum ℝ Q := by
  ext r
  rw [spectrum.mem_iff, spectrum.mem_iff, ← (lift B).commutes r]
  change (¬ IsUnit ((lift B) ((algebraMap ℝ (Mat E)) r) - (lift B) Q)) ↔ _
  rw [← map_sub,
    Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_iff_isUnit_det]
  change (¬IsUnit (((1 : Mat B) ⊗ₖ _).det)) ↔ _
  simp [det_kronecker, Fintype.card_ne_zero]

theorem lift_hermitian (Q : Mat E) (hQ : Q.IsHermitian) : (lift B Q).IsHermitian :=
  hQ.isSelfAdjoint.map _

theorem lift_cfc (Q : Mat E) (hQ : Q.IsHermitian) (f : ℝ → ℝ) :
    lift B (cfc f Q) = cfc f (lift B Q) := by
  exact (lift B).map_cfc f Q (Q.finite_real_spectrum.continuousOn _)
    (lift B).toLinearMap.continuous_of_finiteDimensional hQ (lift_hermitian _ hQ)

theorem lift_inverse {Q : Mat E} (hQ : IsUnit Q) : (lift B Q)⁻¹ = lift B (Q⁻¹) := by
  apply Matrix.inv_eq_right_inv
  rw [← map_mul, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det Q).mp hQ), map_one]

/-- Partial trace over the first factor, in product coordinates. -/
def traceFirst (G : Mat (A × E)) : Mat E := Matrix.of fun e f ↦ ∑ i : A, G (i,e) (i,f)

theorem trace_mul_lift (G : Mat (A × E)) (Q : Mat E) :
    (G * lift A Q).trace = (traceFirst G * Q).trace := by
  classical
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type, lift,
    StarAlgHom.coe_mk, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    Matrix.kronecker_apply, Matrix.one_apply, traceFirst, Matrix.of_apply]
  simp [ite_mul, mul_ite, Finset.sum_ite_irrel, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

end InfoTheory.Solutions.QuantumSquashedEntanglementFaithfulness.RecoveryLocal
end

-- Source: RecoveryEntropy.lean
section
/-! The trace cost of recovering AE locally from E, with B as the first index. -/

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator Kronecker ComplexOrder BigOperators
open Matrix
namespace InfoTheory.Solutions.QuantumSquashedEntanglementFaithfulness
namespace RecoveryEntropy

open RecoveryLocal

variable {B A E : Type*} [Fintype B] [Fintype A] [Fintype E]
    [DecidableEq B] [DecidableEq A] [DecidableEq E]

/-- Entropy in natural logarithms, allowing a singular first state with the usual zero convention. -/
noncomputable def entropy {n : Type*} [Fintype n] [DecidableEq n] (R : Mat n) : ℝ :=
  -(R * CFC.log R).trace.re

theorem entropy_eq_trace {n : Type*} [Fintype n] [DecidableEq n] (R : Mat n) (hR : R.IsHermitian) :
    entropy R = (cfc Real.negMulLog R).trace.re := by
  have h : cfc Real.negMulLog R = -(R * CFC.log R) := by
    unfold CFC.log
    conv_rhs => arg 1; lhs; rw [← cfc_id ℝ R hR.isSelfAdjoint]
    rw [← cfc_mul id Real.log R continuousOn_id (R.finite_real_spectrum.continuousOn _),
      ← cfc_neg]
    apply cfc_congr
    intro x _
    simp [Real.negMulLog]
  simp [entropy, h]

/-- The basis permutation which puts A first, retaining B and E together. -/
def swapAB : A × (B × E) ≃ B × (A × E) where
  toFun i := (i.2.1,i.1,i.2.2)
  invFun i := (i.2.1,i.1,i.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

def toABE (R : Mat (B × (A × E))) : Mat (A × (B × E)) :=
  R.submatrix swapAB swapAB

def marginalAE (R : Mat (B × (A × E))) : Mat (A × E) := PositiveTest.rightMarginal R
def marginalBE (R : Mat (B × (A × E))) : Mat (B × E) := PositiveTest.rightMarginal (toABE R)
def marginalE (R : Mat (B × (A × E))) : Mat E := PositiveTest.rightMarginal (marginalAE R)

noncomputable def cmiNat (R : Mat (B × (A × E))) : ℝ :=
  entropy (marginalAE R) + entropy (marginalBE R) - entropy R - entropy (marginalE R)

theorem insertIdentity_eq_reindex (X : Mat (B × E)) :
    insertIdentity A X = reindexStarAlgEquiv ℝ ℂ swapAB (lift A X) := by
  ext ⟨b,i,e⟩ ⟨c,j,f⟩
  change (if i = j then X (b,e) (c,f) else 0) = (1 : Mat A) i j * X (b,e) (c,f)
  simp [Matrix.one_apply, ite_mul]

theorem insertIdentity_posDef {X : Mat (B × E)} (h : X.PosDef) :
    (insertIdentity A X).PosDef := by
  rw [insertIdentity_eq_reindex]
  exact (PosDef.one.kronecker h).submatrix (swapAB.symm.injective)

theorem log_insertIdentity {X : Mat (B × E)} (h : X.IsHermitian) :
    CFC.log (insertIdentity A X) = insertIdentity A (CFC.log X) := by
  rw [insertIdentity_eq_reindex, insertIdentity_eq_reindex]
  let F := (reindexStarAlgEquiv ℝ ℂ (swapAB (A := A) (B := B) (E := E))).toStarAlgHom
  have hA : (lift A X).IsHermitian := lift_hermitian X h
  have hh := F.map_cfc Real.log (lift A X) ((lift A X).finite_real_spectrum.continuousOn _)
    F.toLinearMap.continuous_of_finiteDimensional hA (hA.isSelfAdjoint.map F)
  change cfc Real.log (F (lift A X)) = F (lift A (cfc Real.log X))
  rw [lift_cfc X h]
  exact hh.symm

private theorem trace_reindex_mul {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] (e : n ≃ m) (U V : Mat m) :
    (U.submatrix e e * V.submatrix e e).trace = (U * V).trace := by
  rw [Matrix.submatrix_mul_equiv]
  exact e.sum_comp (fun i => (U * V) i i)

theorem trace_mul_insertIdentity (R : Mat (B × (A × E))) (W : Mat (B × E)) :
    (R * insertIdentity A W).trace = (marginalBE R * W).trace := by
  rw [← trace_reindex_mul swapAB R (insertIdentity A W)]
  have heq : (insertIdentity A W).submatrix swapAB swapAB = lift A W := by
    rw [insertIdentity_eq_reindex]
    ext ⟨i,b,e⟩ ⟨j,c,f⟩
    rfl
  rw [heq, Matrix.trace_mul_comm]
  exact (PositiveTest.trace_one_kron W (toABE R)).trans (Matrix.trace_mul_comm _ _)

theorem trace_mul_lift {J K : Type*} [Fintype J] [Fintype K] [DecidableEq J] [DecidableEq K]
    (R : Mat (J × K)) (T : Mat K) :
    (R * lift J T).trace = (PositiveTest.rightMarginal R * T).trace := by
  rw [Matrix.trace_mul_comm]
  exact (PositiveTest.trace_one_kron T R).trans (Matrix.trace_mul_comm _ _)

/-- Recover an alternative on B:AE from a comparison state on B:E. -/
noncomputable def comparison (R : Mat (B × (A × E))) (W : Mat (B × E)) : Mat (B × (A × E)) :=
  twicePinchedComparison (lift B (marginalAE R)) (lift B (lift A (marginalE R))) (insertIdentity A W)

/-- The relative entropy cost of the double pinching is bounded by CMI and the two
log spectral counts, uniformly in the positive comparison state. -/
theorem relNat_comparison [Nonempty B] [Nonempty A] [Nonempty E]
    (R : Mat (B × (A × E))) (W : Mat (B × E)) (hR : R.PosSemidef) (hTr : R.trace = 1)
    (hAE : (marginalAE R).PosDef) (hE : (marginalE R).PosDef) (hW : W.PosDef) :
    relNat R (comparison R W) ≤ cmiNat R + relNat (marginalBE R) W +
      Real.log (Nat.card (spectrum ℝ (marginalE R))) + Real.log (Nat.card (spectrum ℝ (marginalAE R))) := by
  have hB' : (lift B (marginalAE R)).PosDef := PosDef.one.kronecker hAE
  have hC' : (lift B (lift A (marginalE R))).PosDef := PosDef.one.kronecker (PosDef.one.kronecker hE)
  have hl := re_trace_mul_mono hR (log_le_twicePinchedComparison hB' hC' (insertIdentity_posDef (A := A) hW))
  change (R * (CFC.log (lift B (marginalAE R)) + CFC.log (insertIdentity A W) -
    CFC.log (lift B (lift A (marginalE R))))).trace.re ≤
    (R * (CFC.log (comparison R W) +
      (Real.log (Nat.card (spectrum ℝ (lift B (lift A (marginalE R))))) +
       Real.log (Nat.card (spectrum ℝ (lift B (marginalAE R))))) • 1)).trace.re at hl
  have lAE := lift_cfc (B := B) _ hAE.isHermitian Real.log
  have lE := lift_cfc (B := A) _ hE.isHermitian Real.log
  have lE' := lift_cfc (B := B) _ (lift_hermitian (B := A) _ hE.isHermitian) Real.log
  change lift B (CFC.log _) = CFC.log _ at lAE lE'
  change lift A (CFC.log _) = CFC.log _ at lE
  rw [← lAE, ← lE', ← lE, log_insertIdentity hW.isHermitian] at hl
  simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.trace_add, Matrix.trace_sub,
    Complex.add_re, Complex.sub_re, Matrix.mul_smul, Matrix.trace_smul,
    hTr, Complex.real_smul, mul_one, Complex.ofReal_re, trace_mul_lift, trace_mul_insertIdentity,
    lift_spectrum] at hl
  change (marginalAE R * CFC.log (marginalAE R)).trace.re +
    (marginalBE R * CFC.log W).trace.re - (marginalE R * CFC.log (marginalE R)).trace.re ≤ _ at hl
  simp only [relNat, cmiNat, entropy, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]
  linarith

end RecoveryEntropy
end InfoTheory.Solutions.QuantumSquashedEntanglementFaithfulness
end

-- Source: RegularizeLayout.lean
section
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator BigOperators
open Matrix
namespace InfoTheory.Solutions.QuantumSquashedEntanglementFaithfulness.Regularize

variable {a b e : ℕ}

private theorem entropy_reindexed {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] (f : n ≃ m) (M : PositiveTest.Mat m) (hM : M.IsHermitian) :
    RecoveryEntropy.entropy (M.submatrix f f) = (cfc Real.negMulLog M).trace.re := by
  let F := (Matrix.reindexStarAlgEquiv ℝ ℂ f.symm).toStarAlgHom
  have hm := F.map_cfc Real.negMulLog M (M.finite_real_spectrum.continuousOn _)
    F.toLinearMap.continuous_of_finiteDimensional hM (hM.isSelfAdjoint.map F)
  rw [RecoveryEntropy.entropy_eq_trace _ (hM.submatrix f)]
  change (cfc Real.negMulLog (F M)).trace.re = _
  rw [← hm]
  exact congrArg Complex.re (f.sum_comp (fun i => (cfc Real.negMulLog M) i i))

theorem tensor_cmiNat (τ : DensityMatrix (a*b*e)) :
    RecoveryEntropy.cmiNat (tensorState τ) = extensionCMI τ * Real.log 2 := by
  have hae := tensor_marginalAE τ
  have hbe := tensor_marginalBE τ
  have he := tensor_marginalE τ
  change RecoveryEntropy.marginalAE (tensorState τ) = _ at hae
  change RecoveryEntropy.marginalBE (tensorState τ) = _ at hbe
  change RecoveryEntropy.marginalE (tensorState τ) = _ at he
  have hAE : (extensionAE τ).PosSemidef := posSemidef_partialTraceA (τ.posSemidef.submatrix _)
  have hBE : (extensionBE τ).PosSemidef := posSemidef_partialTraceA (τ.posSemidef.submatrix _)
  rw [RecoveryEntropy.cmiNat, hae, hbe, he, entropy_reindexed _ _ hAE.isHermitian,
    entropy_reindexed _ _ hBE.isHermitian, tensorState, entropy_reindexed _ _ τ.posSemidef.isHermitian,
    RecoveryEntropy.entropy_eq_trace _ (posSemidef_partialTraceA τ.posSemidef).isHermitian,
    extensionCMI_mul_log_two]

theorem tensor_marginals_posDef (τ : DensityMatrix (a*b*e)) (h : τ.mat.PosDef) :
    (RecoveryEntropy.marginalAE (tensorState τ)).PosDef ∧
    (RecoveryEntropy.marginalBE (tensorState τ)).PosDef ∧
    (RecoveryEntropy.marginalE (tensorState τ)).PosDef := by
  obtain ⟨hae,hbe,he,_⟩ := extension_marginals_posDef τ h
  change (PositiveTest.rightMarginal (tensorState τ)).PosDef ∧
    (PositiveTest.rightMarginal (tensorABE τ)).PosDef ∧
    (PositiveTest.rightMarginal (PositiveTest.rightMarginal (tensorState τ))).PosDef
  rw [tensor_marginalE, tensor_marginalBE, tensor_marginalAE]
  exact ⟨hae.submatrix finProdFinEquiv.injective, hbe.submatrix finProdFinEquiv.injective, he⟩

end InfoTheory.Solutions.QuantumSquashedEntanglementFaithfulness.Regularize
end

-- Source: PositiveTestPower.lean
section
open scoped BigOperators Kronecker Matrix ComplexOrder MatrixOrder
open Matrix
namespace InfoTheory.Solutions.QuantumSquashedEntanglementFaithfulness.PositiveTest

variable {α β γ δ ι κ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
variable [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq δ]
variable [Fintype ι] [Fintype κ]

lemma trace_pull (e : γ ≃ α) (S : Mat α) : (S.submatrix e e).trace = S.trace :=
  e.sum_comp (fun i => S i i)

lemma value_pull (e : γ ≃ α) (A S : Mat α) :
    value (A.submatrix e e) (S.submatrix e e) = value A S := by
  rw [value, Matrix.submatrix_mul_equiv, trace_pull, value]

lemma bounded_pull {A : ι → Mat α} {B : ι → Mat β} {K : ℝ}
    (h : Bounded A B K) (ea : γ ≃ α) (eb : δ ≃ β) (ei : κ ≃ ι) :
    Bounded (fun i => (A (ei i)).submatrix ea ea) (fun i => (B (ei i)).submatrix eb eb) K := by
  intro S hS T hT
  have main := h (S.submatrix ea.symm ea.symm) (hS.submatrix _)
    (T.submatrix eb.symm eb.symm) (hT.submatrix _)
  rw [trace_pull, trace_pull] at main
  rw [← ei.sum_comp (fun i => value (A i) (S.submatrix ea.symm ea.symm) *
      value (B i) (T.submatrix eb.symm eb.symm))] at main
  convert main using 1
  apply Finset.sum_congr rfl
  intro x _
  rw [← value_pull ea (A (ei x)), ← value_pull eb (B (ei x))]
  simp

/-- Factor at outcome string s, written in the ungrouped coordinate basis. -/
def powerFactor (A : ι → Mat α) (n : ℕ) (s : Fin n → ι) : Mat (Fin n → α) :=
  Matrix.of fun x y => ∏ k, A (s k) (x k) (y k)

private theorem powerFactor_zero {μ ν : Type*} (F : μ → Mat ν) (s : Fin 0 → μ) :
    powerFactor F 0 s = 1 := by
  classical
  ext x y
  simp [powerFactor, Matrix.one_apply, Subsingleton.elim x y]

private def splitCoords (X : Type*) (n : ℕ) := (Fin.consEquiv (fun _ : Fin (n+1) => X)).symm

private theorem powerFactor_succ {μ ν : Type*} (F : μ → Mat ν) (n : ℕ) (s : Fin (n+1) → μ) :
    powerFactor F (n+1) s =
      (F ((splitCoords μ n s).1) ⊗ₖ powerFactor F n ((splitCoords μ n s).2)).submatrix
        (splitCoords ν n) (splitCoords ν n) := by
  ext x y
  change ∏ k, F (s k) (x k) (y k) = F (s 0) (x 0) (y 0) *
    ∏ k : Fin n, F (s k.succ) (x k.succ) (y k.succ)
  exact Fin.prod_univ_succ _

lemma bounded_power (A : ι → Mat α) (B : ι → Mat β) {K : ℝ}
    (hA : ∀ i, (A i).PosSemidef) (hB : ∀ i, (B i).PosSemidef)
    (h : Bounded A B K) (h0 : 0 ≤ K) (n : ℕ) :
    Bounded (powerFactor A n) (powerFactor B n) (K ^ n) := by
  classical
  induction n with
  | zero =>
    intro S hS T hT
    simp only [powerFactor_zero, value, Matrix.one_mul, Finset.sum_const, Finset.card_univ,
      Fintype.card_fun, Fintype.card_fin, pow_zero, one_nsmul, pow_zero, one_mul,
      le_refl]
  | succ n ih =>
    have p := tensor_bounded A B _ _ hA hB h ih (pow_nonneg h0 n)
    have q := bounded_pull p (splitCoords α n) (splitCoords β n) (splitCoords ι n)
    simpa only [← powerFactor_succ, pow_succ'] using q

def testOperator (A : ι → Mat α) (B : ι → Mat β) : Mat (α × β) := ∑ i, A i ⊗ₖ B i

/-- Tensor power of W across A^n:B^n in the flat function coordinates. -/
def parallelOperator (W : Mat (α × β)) (n : ℕ) :
    Mat ((Fin n → α) × (Fin n → β)) :=
  Matrix.of fun x y => ∏ k, W (x.1 k, x.2 k) (y.1 k, y.2 k)

lemma testOperator_power (A : ι → Mat α) (B : ι → Mat β) (n : ℕ) :
    testOperator (powerFactor A n) (powerFactor B n) =
      parallelOperator (testOperator A B) n := by
  ext x y
  simp only [testOperator, parallelOperator, powerFactor, Matrix.sum_apply, Matrix.of_apply,
    Matrix.kroneckerMap_apply, Fintype.prod_sum, ← Finset.prod_mul_distrib]

lemma trace_product_im {A S : Mat α} (hA : A.IsHermitian) (hS : S.IsHermitian) :
    (A * S).trace.im = 0 := by
  have hh : star (A * S).trace = (A * S).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hA.eq, hS.eq, Matrix.trace_mul_comm]
  have hi := congrArg Complex.im hh
  change -(A * S).trace.im = _ at hi
  linarith

lemma product_input (A : ι → Mat α) (B : ι → Mat β) (S : Mat α) (T : Mat β)
    (hA : ∀ i, (A i).IsHermitian) (hS : S.IsHermitian) :
    value (testOperator A B) (S ⊗ₖ T) = ∑ i, value (A i) S * value (B i) T := by
  simp only [value, testOperator, Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum,
    ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker, Complex.mul_re,
    trace_product_im (hA _) hS, zero_mul, sub_zero]

lemma powerFactor_hermitian (A : ι → Mat α) (hA : ∀ i, (A i).IsHermitian)
    (n : ℕ) (s : Fin n → ι) : (powerFactor A n s).IsHermitian := by
  ext x y
  simp only [powerFactor, Matrix.conjTranspose_apply, Matrix.of_apply]
  change (starRingEnd ℂ) (∏ i, _) = _
  rw [map_prod]
  exact Finset.prod_congr rfl (fun i _ => (hA (s i)).apply ..)

theorem parallel_product_state (A : ι → Mat α) (B : ι → Mat β) {K : ℝ}
    (hA : ∀ i, (A i).PosSemidef) (hB : ∀ i, (B i).PosSemidef)
    (h : Bounded A B K) (h0 : 0 ≤ K) (n : ℕ)
    (S : Mat (Fin n → α)) (hS : S.PosSemidef)
    (T : Mat (Fin n → β)) (hT : T.PosSemidef) :
    value (parallelOperator (testOperator A B) n) (S ⊗ₖ T) ≤
      K ^ n * S.trace.re * T.trace.re := by
  rw [← testOperator_power, product_input _ _ _ _ (powerFactor_hermitian _ (fun i => (hA i).1) n) hS.1]
  exact bounded_power A B hA hB h h0 n S hS T hT

end InfoTheory.Solutions.QuantumSquashedEntanglementFaithfulness.PositiveTest
end

-- Source: PositiveTestSep.lean
section
open scoped BigOperators Kronecker Matrix ComplexOrder MatrixOrder
open Matrix
namespace InfoTheory.Solutions.QuantumSquashedEntanglementFaithfulness.PositiveTest

variable {α β ι κ : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
variable [Fintype ι] [Fintype κ]

lemma value_smul (A S : Mat α) (a : ℝ) : value A (a • S) = a * value A S := by
  simp [value, Matrix.mul_smul, Matrix.trace_smul, Complex.real_smul]

lemma trace_real {S : Mat α} (hS : S.PosSemidef) : (S.trace.re : ℂ) = S.trace :=
  Complex.ext rfl (Complex.nonneg_iff.mp hS.trace_nonneg).2

lemma normalize {S : Mat α} (hS : S.PosSemidef) (h : S.trace.re ≠ 0) :
    ∃ X : Mat α, X.PosSemidef ∧ X.trace = 1 ∧ S.trace.re • X = S := by
  let x := S.trace.re
  have hx : 0 ≤ x := (Complex.nonneg_iff.mp hS.trace_nonneg).1
  refine ⟨x⁻¹ • S, hS.smul (inv_nonneg.mpr hx), ?_, ?_⟩
  · rw [Matrix.trace_smul, Complex.real_smul, ← trace_real hS, Complex.ofReal_inv]
    exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr h)
  · simp [x, smul_smul, h]

/-- Only the one-copy expectation on trace-one local states needs to be estimated. -/
theorem bounded_of_product_states (A : ι → Mat α) (B : ι → Mat β) {K : ℝ}
    (hA : ∀ i, (A i).PosSemidef)
    (h : ∀ (S : Mat α) (T : Mat β), S.PosSemidef → S.trace = 1 →
      T.PosSemidef → T.trace = 1 → value (testOperator A B) (S ⊗ₖ T) ≤ K) :
    Bounded A B K := by
  intro S hS T hT
  by_cases h0 : S.trace.re = 0
  · have hz : S.trace = 0 := by rw [← trace_real hS, h0, Complex.ofReal_zero]
    rw [hS.trace_eq_zero_iff.mp hz]
    simp [value]
  by_cases h1 : T.trace.re = 0
  · have hz : T.trace = 0 := by rw [← trace_real hT, h1, Complex.ofReal_zero]
    rw [hT.trace_eq_zero_iff.mp hz]
    simp [value]
  obtain ⟨X,hX,tX,eX⟩ := normalize hS h0
  obtain ⟨Y,hY,tY,eY⟩ := normalize hT h1
  have hb := h X Y hX tX hY tY
  rw [product_input _ _ _ _ (fun i => (hA i).1) hX.1] at hb
  calc
    _ = (S.trace.re * T.trace.re) * ∑ i, value (A i) X * value (B i) Y := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      conv_lhs => rw [← eX, ← eY, value_smul, value_smul]
      ring
    _ ≤ (S.trace.re * T.trace.re) * K :=
      mul_le_mul_of_nonneg_left hb (mul_nonneg (Complex.nonneg_iff.mp hS.trace_nonneg).1
        (Complex.nonneg_iff.mp hT.trace_nonneg).1)
    _ = _ := by ring

/-- Every normalized separable input across the two grouped parties satisfies the
n-fold support bound, including product-mixture terms entangled within a party. -/
theorem parallel_separable (A : ι → Mat α) (B : ι → Mat β) {K : ℝ}
    (hA : ∀ i, (A i).PosSemidef) (hB : ∀ i, (B i).PosSemidef) (h0 : 0 ≤ K)
    (h : ∀ (S : Mat α) (T : Mat β), S.PosSemidef → S.trace = 1 →
      T.PosSemidef → T.trace = 1 → value (testOperator A B) (S ⊗ₖ T) ≤ K)
    (n : ℕ) (p : κ → ℝ) (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (S : κ → Mat (Fin n → α)) (T : κ → Mat (Fin n → β))
    (hS : ∀ i, (S i).PosSemidef) (hs1 : ∀ i, (S i).trace = 1)
    (hT : ∀ i, (T i).PosSemidef) (ht1 : ∀ i, (T i).trace = 1) :
    value (parallelOperator (testOperator A B) n) (∑ i, p i • (S i ⊗ₖ T i)) ≤ K ^ n := by
  have hb := bounded_of_product_states A B hA h
  have step i := parallel_product_state A B hA hB hb h0 n (S i) (hS i) (T i) (hT i)
  simp only [hs1, ht1, Complex.one_re, mul_one] at step
  calc
    _ = ∑ i, p i * value (parallelOperator (testOperator A B) n) (S i ⊗ₖ T i) := by
      simp [value, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum, Matrix.mul_smul,
        Matrix.trace_smul, Complex.real_smul]
    _ ≤ ∑ i, p i * K ^ n := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (step i) (hp i)
    _ = _ := by rw [← Finset.sum_mul, hp1, one_mul]

end InfoTheory.Solutions.QuantumSquashedEntanglementFaithfulness.PositiveTest
end

-- Source: TensorSpectrum.lean
section
/-! Spectral counting for finite tensor powers via histograms of local spectral values. -/

open scoped BigOperators Matrix ComplexOrder
namespace InfoTheory.Solutions.QuantumSquashedEntanglementFaithfulness

variable {D X I : Type*} [Fintype D] [DecidableEq D] [Fintype X] [Fintype I]

/-- Matrix of a tensor product in the product basis, indexed by basis words. -/
def tensorWord (M : I → Matrix D D ℂ) : Matrix (I → D) (I → D) ℂ :=
  Matrix.of fun p q => ∏ i, M i (p i) (q i)

omit [DecidableEq D] in
theorem tensorWord_mul [DecidableEq I] (A B : I → Matrix D D ℂ) :
    tensorWord (fun i => A i * B i) = tensorWord A * tensorWord B := by
  ext p q
  simp only [tensorWord, Matrix.of_apply, Matrix.mul_apply, Fintype.prod_sum, Finset.prod_mul_distrib]

omit [Fintype D] in
theorem tensorWord_diagonal (v : I → D → ℂ) :
    tensorWord (fun i => Matrix.diagonal (v i)) = Matrix.diagonal (fun x => ∏ i, v i (x i)) := by
  classical
  ext p q
  by_cases h : p = q
  · subst q
    simp [tensorWord]
  · obtain ⟨i, hi⟩ : ∃ i, p i ≠ q i := Function.ne_iff.mp h
    simp only [tensorWord, Matrix.of_apply, Matrix.diagonal_apply_ne _ h]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    exact Matrix.diagonal_apply_ne _ hi

omit [Fintype D] in
theorem tensorWord_one : tensorWord (fun _ : I => (1 : Matrix D D ℂ)) = 1 := by
  simpa only [Finset.prod_const_one, Matrix.diagonal_one] using
    tensorWord_diagonal (fun _ : I => fun _ : D => (1 : ℂ))

private theorem spectrum_conjugate_diagonal {J : Type*} [Fintype J] [DecidableEq J]
    (U V : Matrix J J ℂ) (v : J → ℂ) (hu : V * U = 1) :
    spectrum ℂ (U * Matrix.diagonal v * V) = Set.range v := by
  rw [← spectrum_diagonal]
  ext z
  simp only [Matrix.mem_spectrum_iff_isRoot_charpoly]
  rw [Matrix.charpoly_mul_comm (U * Matrix.diagonal v) V, ← Matrix.mul_assoc, hu, Matrix.one_mul]

private noncomputable def localU (M : X → Matrix D D ℂ) (h : ∀ x, (M x).IsHermitian) (x : X) :
    Matrix D D ℂ := (h x).eigenvectorUnitary

private noncomputable def localV (M : X → Matrix D D ℂ) (h : ∀ x, (M x).IsHermitian) (x : X) :
    Matrix D D ℂ := star ((h x).eigenvectorUnitary : Matrix D D ℂ)

private noncomputable def localVal (M : X → Matrix D D ℂ) (h : ∀ x, (M x).IsHermitian)
    (x : X) : D → ℂ := fun i => (h x).eigenvalues i

omit [Fintype X] in
private theorem local_decomp (M : X → Matrix D D ℂ) (h : ∀ x, (M x).IsHermitian) (x : X) :
    M x = localU M h x * Matrix.diagonal (localVal M h x) * localV M h x := by
  unfold localU localV localVal
  exact (h x).spectral_theorem

omit [Fintype X] in
private theorem local_inv (M : X → Matrix D D ℂ) (h : ∀ x, (M x).IsHermitian) (x : X) :
    localV M h x * localU M h x = 1 := by simp [localV, localU]

private theorem tensor_decomp [DecidableEq I] (M : X → Matrix D D ℂ) (h : ∀ x, (M x).IsHermitian)
    (w : I → X) :
    tensorWord (fun i => M (w i)) = tensorWord (fun i => localU M h (w i)) *
      Matrix.diagonal (fun p => ∏ i, localVal M h (w i) (p i)) * tensorWord (fun i => localV M h (w i)) := by
  conv_lhs => arg 1; ext i; rw [local_decomp M h]
  rw [tensorWord_mul, tensorWord_mul, tensorWord_diagonal]

omit [Fintype X] in
private theorem tensor_inv [DecidableEq I] (M : X → Matrix D D ℂ) (h : ∀ x, (M x).IsHermitian)
    (w : I → X) :
    tensorWord (fun i => localV M h (w i)) * tensorWord (fun i => localU M h (w i)) = 1 := by
  rw [← tensorWord_mul]
  simp only [local_inv, tensorWord_one]

/-- Tensor eigenvalues in the product eigenbasis. -/
theorem spectrum_tensorWord_eq [DecidableEq I] (M : I → Matrix D D ℂ) (h : ∀ i, (M i).IsHermitian) :
    spectrum ℂ (tensorWord M) = Set.range (fun p : I → D => ((∏ i, (h i).eigenvalues (p i) : ℝ) : ℂ)) := by
  classical
  rw [show tensorWord M = _ from tensor_decomp M h id,
    spectrum_conjugate_diagonal _ _ _ (tensor_inv M h id)]
  simp [localVal, Complex.ofReal_prod]

omit [Fintype D] [DecidableEq D] in
theorem tensorWord_conjTranspose (M : I → Matrix D D ℂ) :
    (tensorWord M)ᴴ = tensorWord (fun i => (M i)ᴴ) := by
  ext p q
  simp [tensorWord]

omit [Fintype D] [DecidableEq D] in
theorem isHermitian_tensorWord {M : I → Matrix D D ℂ} (h : ∀ i, (M i).IsHermitian) :
    (tensorWord M).IsHermitian := by
  rw [Matrix.IsHermitian, tensorWord_conjTranspose]
  simp only [funext (fun i => (h i).eq)]

omit [DecidableEq D] in
theorem trace_tensorWord [DecidableEq I] (M : I → Matrix D D ℂ) :
    (tensorWord M).trace = ∏ i, (M i).trace := by
  classical
  simp [Matrix.trace, Matrix.diag, tensorWord, Fintype.prod_sum]

theorem posSemidef_tensorWord [DecidableEq I] {M : I → Matrix D D ℂ} (h : ∀ i, (M i).PosSemidef) :
    (tensorWord M).PosSemidef := by
  classical
  let hm := fun i => (h i).isHermitian
  have ht := isHermitian_tensorWord hm
  apply ht.posSemidef_iff_eigenvalues_nonneg.mpr
  intro p
  have he := (spectrum.algebraMap_mem_iff ℂ).mpr (ht.eigenvalues_mem_spectrum_real p)
  rw [spectrum_tensorWord_eq M hm] at he
  obtain ⟨q,hq⟩ := he
  change (((∏ i, (hm i).eigenvalues (q i)) : ℝ) : ℂ) = ((ht.eigenvalues p : ℝ) : ℂ) at hq
  rw [← Complex.ofReal_inj.mp hq]
  exact Finset.prod_nonneg (fun i _ => (h i).eigenvalues_nonneg _)

theorem posDef_tensorWord [DecidableEq I] {M : I → Matrix D D ℂ} (h : ∀ i, (M i).PosDef) :
    (tensorWord M).PosDef := by
  classical
  let hm := fun i => (h i).isHermitian
  have ht := isHermitian_tensorWord hm
  apply ht.posDef_iff_eigenvalues_pos.mpr
  intro p
  have he := (spectrum.algebraMap_mem_iff ℂ).mpr (ht.eigenvalues_mem_spectrum_real p)
  rw [spectrum_tensorWord_eq M hm] at he
  obtain ⟨q,hq⟩ := he
  change (((∏ i, (hm i).eigenvalues (q i)) : ℝ) : ℂ) = ((ht.eigenvalues p : ℝ) : ℂ) at hq
  rw [← Complex.ofReal_inj.mp hq]
  exact Finset.prod_pos (fun i _ => (h i).eigenvalues_pos _)

/-- The finite set containing every length-`n` tensor eigenvalue obtained from one menu. -/
noncomputable def histogramValues {L : Type*} [Fintype L] (n : ℕ) (v : L → ℂ) : Set ℂ :=
  Set.range (fun h : L → Fin (n+1) => ∏ l, (v l) ^ (h l : ℕ))

theorem histogramValues_ncard {L : Type*} [Fintype L] (n : ℕ) (v : L → ℂ) :
    (histogramValues n v).ncard ≤ (n+1) ^ Fintype.card L := by
  classical
  unfold histogramValues
  rw [← Set.image_univ]
  exact (Set.ncard_image_le (Set.finite_univ)).trans (by simp [Nat.card_eq_fintype_card])

theorem word_product_mem_histogram {L : Type*} [Fintype L] (n : ℕ) (v : L → ℂ) (w : Fin n → L) :
    (∏ i, v (w i)) ∈ histogramValues n v := by
  classical
  let c (l : L) := (Finset.univ.filter (fun i => w i = l)).card
  have le_n (l : L) : c l ≤ n := by simpa [c] using (Finset.card_filter_le Finset.univ (fun i => w i = l))
  refine ⟨fun l => ⟨c l, Nat.lt_succ_of_le (le_n l)⟩, ?_⟩
  simpa [c] using Finset.prod_fiberwise' (Finset.univ : Finset (Fin n)) w v

/-- A heterogeneous tensor word drawn from `|X|` matrices of size `|D|` has at most
`(n+1)^(|X|*|D|)` distinct eigenvalues. One menu suffices for all words. -/
theorem spectrum_tensorWord_subset (n : ℕ) (M : X → Matrix D D ℂ)
    (h : ∀ x, (M x).IsHermitian) (w : Fin n → X) :
    spectrum ℂ (tensorWord (fun i => M (w i))) ⊆
      histogramValues n (fun p : X × D => (h p.1).eigenvalues p.2) := by
  rw [tensor_decomp M h w, spectrum_conjugate_diagonal _ _ _ (tensor_inv M h w)]
  rintro _ ⟨p, rfl⟩
  exact word_product_mem_histogram n (fun p : X × D => ((h p.1).eigenvalues p.2 : ℂ)) (fun i => (w i, p i))

theorem spectrum_tensorWord_ncard (n : ℕ) (M : X → Matrix D D ℂ) (h : ∀ x, (M x).IsHermitian)
    (w : Fin n → X) : (spectrum ℂ (tensorWord (fun i => M (w i)))).ncard ≤
      (n+1) ^ (Fintype.card X * Fintype.card D) := by
  refine (Set.ncard_le_ncard (spectrum_tensorWord_subset n M h w) (Set.finite_range _)).trans ?_
  simpa using histogramValues_ncard n (fun p : X × D => ((h p.1).eigenvalues p.2 : ℂ))

/-- The ordinary power of one matrix costs `(n+1)^dim` spectral blocks. -/
theorem spectrum_tensorPower_ncard (n : ℕ) (M : Matrix D D ℂ) (h : M.IsHermitian) :
    (spectrum ℂ (tensorWord (fun _ : Fin n => M))).ncard ≤ (n+1) ^ Fintype.card D := by
  simpa using spectrum_tensorWord_ncard n (fun _ : Unit => M) (fun _ => h) (fun _ => ())

/-- Classical blocks can select arbitrary words from the menu. Even jointly their
spectrum obeys the same polynomial bound, independent of the number of blocks. -/
theorem spectrum_blockTensor_ncard {K : Type*} [Fintype K] [DecidableEq K]
    (n : ℕ) (M : X → Matrix D D ℂ) (h : ∀ x, (M x).IsHermitian) (w : K → Fin n → X) :
    (spectrum ℂ (Matrix.blockDiagonal (fun k => tensorWord (fun i => M (w k i))))).ncard ≤
      (n+1) ^ (Fintype.card X * Fintype.card D) := by
  classical
  have hinv : Matrix.blockDiagonal (fun k => tensorWord (fun i => localV M h (w k i))) *
      Matrix.blockDiagonal (fun k => tensorWord (fun i => localU M h (w k i))) = 1 := by
    rw [← Matrix.blockDiagonal_mul]
    simp only [tensor_inv]
    exact Matrix.blockDiagonal_one
  simp_rw [tensor_decomp M h]
  rw [Matrix.blockDiagonal_mul, Matrix.blockDiagonal_mul, Matrix.blockDiagonal_diagonal,
    spectrum_conjugate_diagonal _ _ _ hinv]
  refine (Set.ncard_le_ncard (t := histogramValues n (fun p : X × D => ((h p.1).eigenvalues p.2 : ℂ)))
    ?_ (Set.finite_range _)).trans ?_
  · rintro _ ⟨⟨p,k⟩, rfl⟩
    exact word_product_mem_histogram n (fun p : X × D => ((h p.1).eigenvalues p.2 : ℂ)) (fun i => (w k i, p i))
  · simpa using histogramValues_ncard n (fun p : X × D => ((h p.1).eigenvalues p.2 : ℂ))

/-- Real spectral pinching uses at most the same number of classes. -/
theorem realSpectrum_ncard_le_complex (M : Matrix D D ℂ) :
    (spectrum ℝ M).ncard ≤ (spectrum ℂ M).ncard := by
  exact Set.ncard_le_ncard_of_injOn Complex.ofReal (fun _ h => spectrum.algebraMap_mem ℂ h)
    Complex.ofReal_injective.injOn (Matrix.finite_spectrum M)

end InfoTheory.Solutions.QuantumSquashedEntanglementFaithfulness
end

-- Source: PositiveTestCone.lean
section
open scoped BigOperators Kronecker Matrix ComplexOrder MatrixOrder
open Matrix
namespace InfoTheory.Solutions.QuantumSquashedEntanglementFaithfulness.PositiveTest

variable {α β ι : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] [Fintype ι]

/-- Trace-homogeneous bound on every point of the separable cone used by the recovery step. -/
theorem parallel_sepCone (A : ι → Mat α) (B : ι → Mat β) {K : ℝ}
    (hA : ∀ i, (A i).PosSemidef) (hB : ∀ i, (B i).PosSemidef)
    (hb : Bounded A B K) (h0 : 0 ≤ K) (n : ℕ)
    {X : Mat ((Fin n → α) × (Fin n → β))}
    (hx : X ∈ RecoveryLocal.sepCone (Fin n → α) (Fin n → β)) :
    value (parallelOperator (testOperator A B) n) X ≤ K ^ n * X.trace.re := by
  induction hx using AddSubmonoid.closure_induction with
  | mem X hX =>
    obtain ⟨S,T,hS,hT,rfl⟩ := hX
    rw [Matrix.trace_kronecker, Complex.mul_re, ← (Complex.nonneg_iff.mp hS.trace_nonneg).2,
      zero_mul, sub_zero, ← mul_assoc]
    exact parallel_product_state A B hA hB hb h0 n S hS T hT
  | zero => simp [value]
  | add X Y _ _ hX hY =>
    simpa [value, Matrix.mul_add, Matrix.trace_add, mul_add] using add_le_add hX hY

/-- Regroup a word of bipartite indices into a pair of local words. -/
def ungroup {J α β : Type*} : (J → α) × (J → β) ≃ (J → α × β) where
  toFun x j := (x.1 j,x.2 j)
  invFun x := (fun j => (x j).1, fun j => (x j).2)
  left_inv _ := rfl
  right_inv _ := rfl

theorem parallel_eq_tensorWord (W : Mat (α × β)) (n : ℕ) :
    parallelOperator W n =
      (tensorWord (fun _ : Fin n => W)).submatrix ungroup ungroup := rfl

/-- A bound on the exact catalogue's separable density matrices supplies the one-copy
input for the product theorem, including the catalogue's flattened basis convention. -/
theorem bounded_of_catalogue {a b : ℕ} (A : ι → Mat (Fin a)) (B : ι → Mat (Fin b)) {K : ℝ}
    (hA : ∀ i, (A i).PosSemidef)
    (h : ∀ σ : DensityMatrix (a*b), @IsSeparable a b σ →
      (σ.mat * ∑ i, kronMat (A i) (B i)).trace.re ≤ K) : Bounded A B K := by
  apply bounded_of_product_states A B hA
  intro S T hS tS hT tT
  let s : DensityMatrix a := ⟨S,hS,tS⟩
  let t : DensityMatrix b := ⟨T,hT,tT⟩
  have ht := InfoTheory.QuantumFaithfulness.kronMat_density s t
  let σ : DensityMatrix (a*b) := ⟨kronMat S T,ht.1,ht.2⟩
  have hsep : @IsSeparable a b σ := by
    apply (InfoTheory.QuantumFaithfulness.isSeparable_iff_mem_hull _).mpr
    exact subset_convexHull ℝ _ ⟨s,t,rfl⟩
  have he := h σ hsep
  rw [Matrix.trace_mul_comm] at he
  let e : Fin (a*b) ≃ Fin a × Fin b := finProdFinEquiv.symm
  have sumform : (∑ i, kronMat (A i) (B i)) = (testOperator A B).submatrix e e := by
    ext u v
    simp only [Matrix.sum_apply, testOperator, Matrix.submatrix_apply]
    rfl
  rw [sumform] at he
  change value ((testOperator A B).submatrix e e) ((S ⊗ₖ T).submatrix e e) ≤ K at he
  rwa [value_pull] at he

end InfoTheory.Solutions.QuantumSquashedEntanglementFaithfulness.PositiveTest
end

-- Source: PositiveTestReadout.lean
section
open scoped BigOperators Kronecker Matrix ComplexOrder MatrixOrder
open Matrix
namespace InfoTheory.Solutions.QuantumSquashedEntanglementFaithfulness.PositiveTest

variable {B A E J X : Type*} [Fintype B] [DecidableEq B] [Fintype A] [DecidableEq A]
  [Fintype E] [DecidableEq E] [Fintype J] [DecidableEq J] [Fintype X]

/-- Bob, Alice, then extension in the local basis. -/
def outcomeOperator (F : Mat A) (G : Mat B) (E : Type*) [DecidableEq E] :
    Mat (B × (A × E)) := G ⊗ₖ (F ⊗ₖ (1 : Mat E))

/-- Assembly of three local basis words into a word of triple indices. -/
def ungroupThree : (J → B) × ((J → A) × (J → E)) ≃ (J → B × (A × E)) :=
  (Equiv.prodCongr (Equiv.refl _) ungroup).trans ungroup

def groupedCopies (T : Mat (B × (A × E))) (J : Type*) [Fintype J] :
    Mat ((J → B) × ((J → A) × (J → E))) :=
  (tensorWord (fun _ : J => T)).submatrix ungroupThree ungroupThree

lemma sum_tensorWord (M : J → X → Mat A) :
    ∑ w : J → X, tensorWord (fun j => M j (w j)) = tensorWord (fun j => ∑ x, M j x) := by
  ext u v
  simp only [tensorWord, Matrix.of_apply, Matrix.sum_apply, Fintype.prod_sum]

theorem word_effects_sum (F : X → Mat A) (hF : ∑ x, F x = 1) :
    ∑ w : J → X, tensorWord (fun j => F (w j)) = 1 := by
  simpa only [hF, tensorWord_one] using sum_tensorWord (fun (_ : J) x => F x)

lemma outcome_tensor (F : J → Mat A) (G : J → Mat B) :
    outcomeOperator (tensorWord F) (tensorWord G) (J → E) =
      (tensorWord (fun j => outcomeOperator (F j) (G j) E)).submatrix ungroupThree ungroupThree := by
  rw [outcomeOperator, ← tensorWord_one (D := E) (I := J)]
  ext x y
  change (∏ j, G j (x.1 j) (y.1 j)) * ((∏ j, F j (x.2.1 j) (y.2.1 j)) *
    ∏ j, (1 : Mat E) (x.2.2 j) (y.2.2 j)) =
    ∏ j, (G j (x.1 j) (y.1 j)) * (F j (x.2.1 j) (y.2.1 j) * (1 : Mat E) (x.2.2 j) (y.2.2 j))
  simp only [Finset.prod_mul_distrib]

lemma outcome_sum_F (F : X → Mat A) (G : Mat B) :
    ∑ x, outcomeOperator (F x) G E = outcomeOperator (∑ x, F x) G E := by
  ext u v
  simp only [outcomeOperator, Matrix.kroneckerMap_apply, Matrix.sum_apply,
    Finset.sum_mul, Finset.mul_sum]

lemma outcome_sum_G (F : Mat A) (G : X → Mat B) :
    outcomeOperator F (∑ x, G x) E = ∑ x, outcomeOperator F (G x) E := by
  ext u v
  simp only [outcomeOperator, Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.sum_mul]

/-- Cap for the unnormalized B^n:(A^n E^n) separable null after reading the n local tilts. -/
theorem null_readout_bound (F : X → Mat A) (G : X → Mat B) {K : ℝ}
    (hF : ∀ i, (F i).PosSemidef) (hG : ∀ i, (G i).PosSemidef)
    (hb : Bounded F G K) (h0 : 0 ≤ K) (n : ℕ)
    {R : Mat ((Fin n → B) × ((Fin n → A) × (Fin n → E)))}
    (hR : R ∈ RecoveryLocal.sepCone (Fin n → B) ((Fin n → A) × (Fin n → E))) :
    value (∑ w : Fin n → X, outcomeOperator (tensorWord (fun j => F (w j)))
      (tensorWord (fun j => G (w j))) (Fin n → E)) R ≤ K ^ n * R.trace.re := by
  induction hR using AddSubmonoid.closure_induction with
  | mem R hx =>
    obtain ⟨S,T,hS,hT,rfl⟩ := hx
    change value (testOperator (powerFactor G n) (fun w => powerFactor F n w ⊗ₖ (1 : Mat (Fin n → E))))
      (S ⊗ₖ T) ≤ _
    rw [product_input _ _ _ _ (powerFactor_hermitian _ (fun i => (hG i).1) n) hS.1]
    have ht := bounded_power F G hF hG hb h0 n (leftMarginal T) (leftMarginal_pos hT) S hS
    simp only [value, trace_kron_one, trace_leftMarginal] at ht ⊢
    rw [Matrix.trace_kronecker, Complex.mul_re, ← (Complex.nonneg_iff.mp hS.trace_nonneg).2,
      zero_mul, sub_zero]
    simpa only [mul_left_comm, mul_assoc, mul_comm] using ht
  | zero => simp [value]
  | add U V _ _ hU hV =>
    simpa [value, Matrix.mul_add, Matrix.trace_add, mul_add] using add_le_add hU hV

end InfoTheory.Solutions.QuantumSquashedEntanglementFaithfulness.PositiveTest
end

-- Source: TensorSpectrumLog.lean
section
open scoped BigOperators Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open Unitary
namespace InfoTheory.Solutions.QuantumSquashedEntanglementFaithfulness

variable {D I : Type*} [Fintype D] [DecidableEq D] [Fintype I] [DecidableEq I]

/-- Insert a local matrix at the selected site, tensoring with identities elsewhere. -/
def tensorSite (i : I) (M : Matrix D D ℂ) : Matrix (I → D) (I → D) ℂ :=
  tensorWord (fun j => if j = i then M else 1)

private theorem log_conj_diag (U : Matrix.unitaryGroup D ℂ) (v : D → ℝ) (hv : ∀ j, 0 < v j) :
    CFC.log (U.val * Matrix.diagonal (fun j => ((v j : ℝ) : ℂ)) * star U.val) =
      U.val * Matrix.diagonal (fun j => ((Real.log (v j) : ℝ) : ℂ)) * star U.val := by
  let L := Matrix.diagonal (fun j => ((Real.log (v j) : ℝ) : ℂ))
  have hL : L.IsHermitian := Matrix.isHermitian_diagonal_of_self_adjoint _ (by ext j; simp)
  have hc : IsSelfAdjoint (U.val * L * star U.val) :=
    (Matrix.isHermitian_mul_mul_conjTranspose _ hL).isSelfAdjoint
  have he : NormedSpace.exp (U.val * L * star U.val) =
      U.val * Matrix.diagonal (fun j => ((v j : ℝ) : ℂ)) * star U.val := by
    change NormedSpace.exp ((Unitary.toUnits U : (Matrix D D ℂ)ˣ) * L * (Unitary.toUnits U)⁻¹) = _
    rw [Matrix.exp_units_conj, show L = _ from rfl, Matrix.exp_diagonal]
    congr 2
    apply congrArg Matrix.diagonal
    funext j
    simp only [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ, ← Complex.ofReal_exp, Real.exp_log (hv j)]
  rw [← he, CFC.log_exp _ hc]

private noncomputable def wordUnitary (M : I → Matrix D D ℂ) (h : ∀ i, (M i).IsHermitian) :
    Matrix.unitaryGroup (I → D) ℂ := by
  let U (i : I) := ((h i).eigenvectorUnitary : Matrix D D ℂ)
  refine ⟨tensorWord U, ?_⟩
  constructor
  · change (tensorWord U)ᴴ * tensorWord U = 1
    rw [tensorWord_conjTranspose, ← tensorWord_mul]
    change tensorWord (fun i => star (U i) * U i) = 1
    simp [U, tensorWord_one]
  · change tensorWord U * (tensorWord U)ᴴ = 1
    rw [tensorWord_conjTranspose, ← tensorWord_mul]
    change tensorWord (fun i => U i * star (U i)) = 1
    simp [U, tensorWord_one]

private theorem wordUnitary_val (M : I → Matrix D D ℂ) (h : ∀ i, (M i).IsHermitian) :
    (wordUnitary M h).val = tensorWord (fun i => ((h i).eigenvectorUnitary : Matrix D D ℂ)) := rfl

private theorem tensorWord_spectral (M : I → Matrix D D ℂ) (h : ∀ i, (M i).IsHermitian) :
    tensorWord M = (wordUnitary M h).val *
      Matrix.diagonal (fun p => (((∏ i, (h i).eigenvalues (p i)) : ℝ) : ℂ)) *
      star (wordUnitary M h).val := by
  let U (i : I) := ((h i).eigenvectorUnitary : Matrix D D ℂ)
  have H (i : I) : M i = U i * Matrix.diagonal (fun j => (((h i).eigenvalues j : ℝ) : ℂ)) * star (U i) :=
    (h i).spectral_theorem
  change tensorWord M = tensorWord U * _ * (tensorWord U)ᴴ
  rw [tensorWord_conjTranspose]
  conv_lhs => arg 1; ext i; rw [H i]
  rw [tensorWord_mul, tensorWord_mul, tensorWord_diagonal]
  simp [Complex.ofReal_prod, Matrix.star_eq_conjTranspose]

private theorem tensorSite_spectral (M : I → Matrix D D ℂ) (h : ∀ i, (M i).PosDef) (i : I) :
    tensorSite i (CFC.log (M i)) =
      (wordUnitary M (fun j => (h j).isHermitian)).val *
      Matrix.diagonal (fun p => (Real.log ((h i).isHermitian.eigenvalues (p i)) : ℂ)) *
      star (wordUnitary M (fun j => (h j).isHermitian)).val := by
  let U (j : I) := ((h j).isHermitian.eigenvectorUnitary : Matrix D D ℂ)
  let d (j : I) (k : D) : ℂ := if j = i then (Real.log ((h j).isHermitian.eigenvalues k) : ℂ) else 1
  have hk (j : I) : (if j = i then CFC.log (M i) else (1 : Matrix D D ℂ)) =
      U j * Matrix.diagonal (d j) * star (U j) := by
    by_cases e : j = i
    · subst j
      simp only [ite_true, d]
      have he := (h i).isHermitian.spectral_theorem
      exact (congrArg CFC.log he).trans (log_conj_diag _ _ (h i).eigenvalues_pos)
    · simp [e, d, U]
  rw [wordUnitary_val]
  unfold tensorSite
  have hfamily := funext hk
  rw [hfamily, tensorWord_mul, tensorWord_mul, tensorWord_diagonal, Matrix.star_eq_conjTranspose,
    tensorWord_conjTranspose]
  simp [d, U, Matrix.star_eq_conjTranspose]

theorem log_tensorWord (M : I → Matrix D D ℂ) (h : ∀ i, (M i).PosDef) :
    CFC.log (tensorWord M) = ∑ i, tensorSite i (CFC.log (M i)) := by
  let hm := fun i => (h i).isHermitian
  rw [tensorWord_spectral M hm, log_conj_diag _ _ (fun p => Finset.prod_pos fun i _ => (h i).eigenvalues_pos (p i))]
  simp_rw [tensorSite_spectral M h]
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  congr 2
  ext p q
  by_cases epq : p = q
  · subst q
    simp [Matrix.sum_apply, Real.log_prod (fun i _ => ((h i).eigenvalues_pos _).ne')]
  · simp [Matrix.sum_apply, Matrix.diagonal_apply_ne _ epq]

/-- Pairing with a normalized product state removes the untouched sites. -/
theorem trace_mul_tensorSite (R : I → Matrix D D ℂ) (hR : ∀ j, (R j).trace = 1)
    (i : I) (T : Matrix D D ℂ) :
    (tensorWord R * tensorSite i T).trace = (R i * T).trace := by
  unfold tensorSite
  rw [← tensorWord_mul, trace_tensorWord]
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hji
    simp [hji, hR]
  · simp

theorem trace_mul_log_tensorWord (R M : I → Matrix D D ℂ) (hR : ∀ i, (R i).trace = 1)
    (hM : ∀ i, (M i).PosDef) :
    (tensorWord R * CFC.log (tensorWord M)).trace = ∑ i, (R i * CFC.log (M i)).trace := by
  rw [log_tensorWord M hM, Finset.mul_sum, Matrix.trace_sum]
  exact Finset.sum_congr rfl (fun i _ => trace_mul_tensorSite R hR i _)

end InfoTheory.Solutions.QuantumSquashedEntanglementFaithfulness
end

-- Source: PositiveTestReadoutLog.lean
section
open scoped BigOperators Kronecker Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open Matrix

namespace InfoTheory.Solutions.QuantumSquashedEntanglementFaithfulness.PositiveTest

variable {B A E J X : Type*} [Fintype B] [DecidableEq B] [Fintype A] [DecidableEq A]
  [Fintype E] [DecidableEq E] [Fintype J] [DecidableEq J] [Fintype X]

private theorem local_sum (F : X → Mat A) (G : X → Mat B) (hF : ∑ x, F x = 1) (i j : J) :
    (∑ x, outcomeOperator (F x) (if j=i then G x else 1) E) =
      if j=i then ∑ x, outcomeOperator (F x) (G x) E else 1 := by
  split_ifs with h
  · rfl
  · rw [outcome_sum_F, hF]
    simp [outcomeOperator]

private theorem site_readout (F : X → Mat A) (G : X → Mat B) (hF : ∑ x, F x = 1) (i : J) :
    (∑ w : J → X, outcomeOperator (tensorWord (fun j => F (w j))) (tensorSite i (G (w i))) (J → E)) =
      (tensorSite i (∑ x, outcomeOperator (F x) (G x) E)).submatrix ungroupThree ungroupThree := by
  let L (j : J) (x : X) := outcomeOperator (F x) (if j=i then G x else 1) E
  have oneWord (w : J → X) :
      outcomeOperator (tensorWord (fun j => F (w j))) (tensorSite i (G (w i))) (J → E) =
        (tensorWord (fun j => L j (w j))).submatrix ungroupThree ungroupThree := by
    rw [tensorSite, outcome_tensor]
    congr 2
    funext j
    by_cases h : j=i <;> simp [L,h]
  simp_rw [oneWord]
  have hsum : ∑ w : J → X, tensorWord (fun j => L j (w j)) =
      tensorSite i (∑ x, outcomeOperator (F x) (G x) E) := by
    rw [sum_tensorWord]
    simp only [L, local_sum F G hF, tensorSite]
  rw [← hsum]
  ext u v
  simp [Matrix.sum_apply]

/-- On a tensor power of the source, the total expected log tilt is exactly
the number of copies times its one-copy expectation. -/
theorem log_readout_sum (F : X → Mat A) (G : X → Mat B) (hF : ∑ x, F x = 1)
    (hG : ∀ x, (G x).PosDef) (T : Mat (B × (A × E))) (ht : T.trace = 1) (n : ℕ) :
    (∑ w : Fin n → X, (groupedCopies T (Fin n) *
      outcomeOperator (tensorWord (fun j => F (w j))) (CFC.log (tensorWord (fun j => G (w j))))
        (Fin n → E)).trace) =
      n * ∑ x, (T * outcomeOperator (F x) (CFC.log (G x)) E).trace := by
  have hlog (w : Fin n → X) := log_tensorWord (fun j => G (w j)) (fun j => hG (w j))
  simp_rw [hlog, outcome_sum_G, Matrix.mul_sum, Matrix.trace_sum]
  rw [Finset.sum_comm]
  have hterm (i : Fin n) :
      (∑ w : Fin n → X, (groupedCopies T (Fin n) * outcomeOperator (tensorWord (fun j => F (w j)))
        (tensorSite i (CFC.log (G (w i)))) (Fin n → E)).trace) =
        ∑ x, (T * outcomeOperator (F x) (CFC.log (G x)) E).trace := by
    rw [← Matrix.trace_sum, ← Matrix.mul_sum, site_readout F (fun x => CFC.log (G x)) hF]
    simp only [groupedCopies, Matrix.submatrix_mul_equiv, trace_pull,
      trace_mul_tensorSite (fun _ => T) (fun _ => ht), Matrix.mul_sum, Matrix.trace_sum]
  simp_rw [hterm]
  simp

end InfoTheory.Solutions.QuantumSquashedEntanglementFaithfulness.PositiveTest
end

-- Source: RecoveryLocalPinch.lean
section
open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder
open Matrix

namespace InfoTheory.Solutions.QuantumSquashedEntanglementFaithfulness.RecoveryLocal

variable {B E A : Type*} [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]
  [Fintype A] [DecidableEq A]

noncomputable local instance {ι : Type*} [Fintype ι] [DecidableEq ι] (C : Mat ι) :
    Fintype (spectrum ℝ C) := Fintype.ofFinite _

theorem spectralPinch_lift_product [Nonempty B] (G Q : Mat E) (P : Mat B) (hG : G.IsHermitian) :
    spectralPinch (lift B G) (P ⊗ₖ Q) = P ⊗ₖ spectralPinch G Q := by
  classical
  let e : spectrum ℝ G ≃ spectrum ℝ (lift B G) := Equiv.subtypeEquivRight (fun x ↦ by change (x ∈ spectrum ℝ G) ↔ _; rw [lift_spectrum G])
  have hproj (z : spectrum ℝ G) :
      spectralProjector (lift B G) (e z) = lift B (spectralProjector G z) := by
    unfold spectralProjector
    exact (lift_cfc G hG _).symm
  unfold spectralPinch pinch
  rw [← e.sum_comp]
  change _ = (kroneckerBilinear (R := ℝ) (α := ℂ) P) _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro z _
  rw [hproj]
  change ((1 : Mat B) ⊗ₖ _) * (P ⊗ₖ Q) * ((1 : Mat B) ⊗ₖ _) = P ⊗ₖ _
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

theorem spectralPinch_add (G Q R : Mat E) :
    spectralPinch G (Q+R) = spectralPinch G Q + spectralPinch G R := by
  simp [spectralPinch, pinch, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]

theorem spectralPinch_zero (G : Mat E) : spectralPinch G 0 = 0 := by
  simp [spectralPinch, pinch]

theorem spectralPinch_psd {Q : Mat E} (G : Mat E) (hQ : Q.PosSemidef) :
    (spectralPinch G Q).PosSemidef := by
  apply Matrix.posSemidef_sum
  intro z _
  have h := hQ.mul_mul_conjTranspose_same (spectralProjector G z)
  simpa [(spectralProjector_hermitian G z).eq] using h

private theorem inv_commute {G Q : Mat E} (hg : G.PosDef) (h : Commute G Q) : Commute G⁻¹ Q := by
  let _ := hg.isUnit.invertible
  rw [← Matrix.invOf_eq_nonsing_inv]
  exact h.invOf_left

/-- The recovered operator on the right side of a single product input. -/
noncomputable def recoverRight (G : Mat (A × E)) (C Q : Mat E) : Mat (A × E) :=
  pinchTilt G (lift A (C⁻¹ * spectralPinch C Q))

/-- Recovery on the full bipartite system, in the same matrix coordinates as the
two-pinching logarithmic inequality. -/
noncomputable def recover (G : Mat (A × E)) (C : Mat E) (X : Mat (B × E)) : Mat (B × (A × E)) :=
  twicePinchedComparison (lift B G) (lift B (lift A C)) (insertIdentity A X)

theorem recover_product [Nonempty A] [Nonempty B] (G : Mat (A × E)) (C Q : Mat E) (P : Mat B)
    (hG : G.IsHermitian) (hC : C.PosDef) :
    recover G C (P ⊗ₖ Q) = P ⊗ₖ recoverRight G C Q := by
  have hLC : (lift A C).PosDef := Matrix.PosDef.one.kronecker hC
  have he : spectralPinch (lift A C) (lift A Q) = lift A (spectralPinch C Q) :=
    spectralPinch_lift_product C Q 1 hC.isHermitian
  unfold recover twicePinchedComparison recoverRight pinchTilt
  rw [insertIdentity_product, spectralPinch_lift_product _ _ P hLC.isHermitian,
    lift_inverse hLC.isUnit]
  change (lift B G) * spectralPinch (lift B G)
    (((1 : Mat B) ⊗ₖ (lift A C)⁻¹) * (P ⊗ₖ spectralPinch (lift A C) (lift A Q))) = _
  rw [he, lift_inverse hC.isUnit, ← mul_kronecker_mul, Matrix.one_mul, ← map_mul,
    spectralPinch_lift_product _ _ P hG]
  change ((1 : Mat B) ⊗ₖ G) * (P ⊗ₖ _) = _
  rw [← mul_kronecker_mul, Matrix.one_mul]

theorem recoverRight_psd (G : Mat (A × E)) (C Q : Mat E) (hg : G.PosSemidef)
    (hc : C.PosDef) (hq : Q.PosSemidef) : (recoverRight G C Q).PosSemidef := by
  have hq' := spectralPinch_psd C hq
  have hz := (inv_commute hc (spectralPinch_commute C Q hc.isHermitian)).mul_nonneg
    hc.inv.posSemidef.nonneg hq'.nonneg
  let Z := lift A (C⁻¹ * spectralPinch C Q)
  have hZ : Z.PosSemidef := PosSemidef.one.kronecker hz.posSemidef
  exact ((spectralPinch_commute G Z hg.isHermitian).mul_nonneg hg.nonneg
    (spectralPinch_psd G hZ).nonneg).posSemidef

theorem recover_add (G : Mat (A × E)) (C : Mat E) (X Y : Mat (B × E)) :
    recover G C (X+Y) = recover G C X + recover G C Y := by
  simp [recover, twicePinchedComparison, pinchTilt, insertIdentity_add, spectralPinch_add, Matrix.mul_add]

@[simp] theorem recover_zero (G : Mat (A × E)) (C : Mat E) : recover G C (0 : Mat (B × E)) = 0 := by
  simp [recover, twicePinchedComparison, pinchTilt, spectralPinch_zero]

theorem recover_preserves_sepCone [Nonempty A] [Nonempty B] (G : Mat (A × E)) (C : Mat E)
    (hg : G.PosSemidef) (hc : C.PosDef) {X : Mat (B × E)} (hx : X ∈ sepCone B E) :
    recover G C X ∈ sepCone B (A × E) := by
  induction hx using AddSubmonoid.closure_induction with
  | mem _ hx =>
    obtain ⟨P,Q,hp,hq,rfl⟩ := hx
    rw [recover_product _ _ _ _ hg.isHermitian hc]
    exact product_mem_sepCone hp (recoverRight_psd G C Q hg hc hq)
  | zero => simpa using (sepCone B (A × E)).zero_mem
  | add _ _ _ _ hx hy => simpa [recover_add] using (sepCone B (A × E)).add_mem hx hy

theorem trace_recoverRight (G : Mat (A × E)) (C Q : Mat E) (hg : G.IsHermitian)
    (hc : C.PosDef) (hmarg : traceFirst G = C) :
    (recoverRight G C Q).trace = Q.trace := by
  rw [recoverRight, trace_pinchTilt hg, trace_mul_lift, hmarg, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det C).mp hc.isUnit), Matrix.one_mul]
  simpa using trace_mul_spectralPinch C Q 1 hc.isHermitian (Commute.one_right C)

/-- Recovery is trace preserving on every input when its first reference operator has
the indicated full-rank marginal. -/
theorem trace_recover [Nonempty A] [Nonempty B] (G : Mat (A × E)) (C : Mat E) (X : Mat (B × E))
    (hg : G.IsHermitian) (hc : C.PosDef) (hmarg : traceFirst G = C) :
    (recover G C X).trace = X.trace := by
  classical
  induction X using Matrix.induction_on' with
  | h_zero => simp
  | h_add X Y hx hy => simp [recover_add, hx, hy]
  | h_std_basis i j z =>
    rcases i with ⟨b,e⟩
    rcases j with ⟨b',f⟩
    have hsingle := Matrix.single_kronecker_single b b' e f (1 : ℂ) z
    rw [one_mul] at hsingle
    rw [← hsingle, recover_product _ _ _ _ hg hc, trace_kronecker, trace_kronecker,
      trace_recoverRight _ _ _ hg hc hmarg]

end InfoTheory.Solutions.QuantumSquashedEntanglementFaithfulness.RecoveryLocal
end

-- Source: RecoveryEntropyPower.lean
section
/-! Additivity of the recovery CMI and the polynomial spectral costs on independent copies. -/

open scoped BigOperators Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open Matrix
namespace InfoTheory.Solutions.QuantumSquashedEntanglementFaithfulness.RecoveryEntropy
open RecoveryLocal
variable {J B A E : Type*} [Fintype J] [DecidableEq J] [Fintype B] [DecidableEq B]
    [Fintype A] [DecidableEq A] [Fintype E] [DecidableEq E]

def pairWord (J A E : Type*) : (J → A) × (J → E) ≃ (J → A × E) :=
  (Equiv.arrowProdEquivProdArrow J (fun _ => A) (fun _ => E)).symm

def tripleWord (J B A E : Type*) : (J → B) × ((J → A) × (J → E)) ≃ (J → B × (A × E)) :=
  (Equiv.prodCongr (Equiv.refl _) (pairWord J A E)).trans (pairWord J B (A × E))

def wordPower (J : Type*) [Fintype J] (R : Mat E) : Mat (J → E) := tensorWord (fun _ : J => R)
def pairPower (J : Type*) [Fintype J] (R : Mat (A × E)) : Mat ((J → A) × (J → E)) :=
  (wordPower J R).submatrix (pairWord J A E) (pairWord J A E)
def triplePower (J : Type*) [Fintype J] (R : Mat (B × (A × E))) :
    Mat ((J → B) × ((J → A) × (J → E))) :=
  (wordPower J R).submatrix (tripleWord J B A E) (tripleWord J B A E)

omit [DecidableEq A] [Fintype E] [DecidableEq E] in
theorem rightMarginal_pairPower (R : Mat (A × E)) :
    PositiveTest.rightMarginal (pairPower J R) = wordPower J (PositiveTest.rightMarginal R) := by
  ext p q
  simp only [PositiveTest.rightMarginal, pairPower, wordPower, tensorWord, Matrix.sum_apply,
    Matrix.of_apply, Matrix.submatrix_apply, Fintype.prod_sum]
  rfl

omit [DecidableEq B] [Fintype A] [DecidableEq A] [Fintype E] [DecidableEq E] in
theorem marginalAE_triplePower (R : Mat (B × (A × E))) :
    marginalAE (triplePower J R) = pairPower J (marginalAE R) := by
  ext ⟨a,e⟩ ⟨a',e'⟩
  simp only [marginalAE, PositiveTest.rightMarginal, triplePower, pairPower, wordPower,
    tensorWord, Matrix.sum_apply, Matrix.of_apply, Matrix.submatrix_apply, Fintype.prod_sum]
  rfl

omit [Fintype B] [DecidableEq B] [DecidableEq A] [Fintype E] [DecidableEq E] in
theorem marginalBE_triplePower (R : Mat (B × (A × E))) :
    marginalBE (triplePower J R) = pairPower J (marginalBE R) := by
  ext ⟨b,e⟩ ⟨b',e'⟩
  simp only [marginalBE, PositiveTest.rightMarginal, toABE, triplePower, pairPower, wordPower,
    tensorWord, Matrix.sum_apply, Matrix.of_apply, Matrix.submatrix_apply, Fintype.prod_sum]
  rfl

omit [DecidableEq B] [DecidableEq A] [Fintype E] [DecidableEq E] in
theorem marginalE_triplePower (R : Mat (B × (A × E))) :
    marginalE (triplePower J R) = wordPower J (marginalE R) := by
  rw [marginalE, marginalAE_triplePower, rightMarginal_pairPower]
  rfl

theorem entropy_reindex {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    (e : n ≃ m) (R : Mat m) (hR : R.IsHermitian) : entropy (R.submatrix e e) = entropy R := by
  let F := (reindexStarAlgEquiv ℝ ℂ e.symm).toStarAlgHom
  have hlog := F.map_cfc Real.log R (R.finite_real_spectrum.continuousOn _)
    F.toLinearMap.continuous_of_finiteDimensional hR (hR.isSelfAdjoint.map F)
  change -(F R * CFC.log (F R)).trace.re = -(R * CFC.log R).trace.re
  rw [show CFC.log (F R) = F (CFC.log R) from hlog.symm, ← map_mul]
  have ht : (F (R * CFC.log R)).trace = (R * CFC.log R).trace :=
    e.sum_comp (fun i => (R * CFC.log R) i i)
  rw [ht]

theorem entropy_wordPower (R : Mat E) (ht : R.trace = 1) (hp : R.PosDef) :
    entropy (wordPower J R) = (Fintype.card J : ℝ) * entropy R := by
  have hh := trace_mul_log_tensorWord (fun _ : J => R) (fun _ : J => R) (fun _ => ht) (fun _ => hp)
  change -((tensorWord (fun _ : J => R)) * CFC.log (tensorWord (fun _ : J => R))).trace.re = _
  rw [hh]
  simp [entropy, Complex.mul_re]

theorem entropy_pairPower (R : Mat (A × E)) (ht : R.trace = 1) (hp : R.PosDef) :
    entropy (pairPower J R) = (Fintype.card J : ℝ) * entropy R := by
  exact (entropy_reindex _ _ (isHermitian_tensorWord (fun _ => hp.isHermitian))).trans (entropy_wordPower R ht hp)

omit [DecidableEq B] [DecidableEq A] [DecidableEq E] in
theorem trace_triplePower (R : Mat (B × (A × E))) (ht : R.trace = 1) :
    (triplePower J R).trace = 1 := by
  have he : (triplePower J R).trace = (wordPower J R).trace :=
    (tripleWord J B A E).sum_comp (fun i => wordPower J R i i)
  rw [he, wordPower, trace_tensorWord]
  simp [ht]

theorem posDef_triplePower {R : Mat (B × (A × E))} (h : R.PosDef) : (triplePower J R).PosDef :=
  (posDef_tensorWord (fun _ => h)).submatrix (tripleWord J B A E).injective

theorem posDef_pairPower {R : Mat (A × E)} (h : R.PosDef) : (pairPower J R).PosDef :=
  (posDef_tensorWord (fun _ => h)).submatrix (pairWord J A E).injective

theorem cmiNat_triplePower (R : Mat (B × (A × E))) (ht : R.trace = 1) (hp : R.PosDef)
    (hAE : (marginalAE R).PosDef) (hBE : (marginalBE R).PosDef) (hE : (marginalE R).PosDef) :
    cmiNat (triplePower J R) = (Fintype.card J : ℝ) * cmiNat R := by
  have tAE : (marginalAE R).trace = 1 := (PositiveTest.trace_rightMarginal _).trans ht
  have tBE : (marginalBE R).trace = 1 := (PositiveTest.trace_rightMarginal _).trans
    ((swapAB.sum_comp (fun i => R i i)).trans ht)
  have tE : (marginalE R).trace = 1 := (PositiveTest.trace_rightMarginal _).trans tAE
  have hT : entropy (triplePower J R) = (Fintype.card J : ℝ) * entropy R :=
    (entropy_reindex _ _ (isHermitian_tensorWord (fun _ => hp.isHermitian))).trans (entropy_wordPower R ht hp)
  rw [cmiNat, marginalAE_triplePower, marginalBE_triplePower, marginalE_triplePower,
    entropy_pairPower _ tAE hAE, entropy_pairPower _ tBE hBE, entropy_wordPower _ tE hE, hT, cmiNat]
  ring


omit [DecidableEq A] [Fintype E] [DecidableEq E] in
theorem rightMarginal_posDef [Nonempty A] {R : Mat (A × E)} (hR : R.PosDef) :
    (PositiveTest.rightMarginal R).PosDef :=
  Matrix.posDef_sum Finset.univ_nonempty fun i _ =>
    hR.submatrix (show Function.Injective (fun e : E => (i,e)) from fun _ _ h => congrArg Prod.snd h)

theorem spectrum_pairPower (R : Mat (A × E)) :
    spectrum ℝ (pairPower J R) = spectrum ℝ (wordPower J R) :=
  AlgEquiv.spectrum_eq (Matrix.reindexStarAlgEquiv ℝ ℂ (pairWord J A E).symm) _

/-- The logarithmic cost is uniform over all outcome words in a fixed finite menu. -/
theorem log_card_spectrum_tensorWord {K : Type*} [Fintype K] [Nonempty E] (n : ℕ)
    (G : K → Mat E) (h : ∀ k, (G k).IsHermitian) (w : Fin n → K) :
    Real.log (Nat.card (spectrum ℝ (tensorWord (fun i => G (w i))))) ≤
      ((Fintype.card K * Fintype.card E : ℕ) : ℝ) * Real.log ((n : ℝ) + 1) := by
  let R := tensorWord (fun i => G (w i))
  have hR : R.IsHermitian := isHermitian_tensorWord (fun i => h (w i))
  let _ : Nonempty (spectrum ℝ R) :=
    ⟨⟨_, hR.eigenvalues_mem_spectrum_real (Classical.arbitrary (Fin n → E))⟩⟩
  have hn : Nat.card (spectrum ℝ R) ≤ (n + 1) ^ (Fintype.card K * Fintype.card E) :=
    (realSpectrum_ncard_le_complex _).trans (spectrum_tensorWord_ncard n G h w)
  have hp : 0 < (Nat.card (spectrum ℝ R) : ℝ) := by exact_mod_cast Nat.card_pos
  have hh := Real.log_le_log hp (Nat.cast_le (α := ℝ).mpr hn)
  simpa only [Nat.cast_pow, Nat.cast_add, Nat.cast_one, Real.log_pow] using hh

theorem log_card_spectrum_wordPower [Nonempty E] (n : ℕ) (R : Mat E) (h : R.IsHermitian) :
    Real.log (Nat.card (spectrum ℝ (wordPower (Fin n) R))) ≤
      (Fintype.card E : ℝ) * Real.log ((n : ℝ) + 1) := by
  simpa only [Fintype.card_unit, one_mul, wordPower] using
    log_card_spectrum_tensorWord n (fun _ : Unit => R) (fun _ => h) (fun _ => ())
  
/-- The comparison bound for n copies. The dimension-dependent logarithmic overhead
comes only from E and AE. The alternative on Bⁿ:Eⁿ may correlate the copies. -/
theorem relNat_comparison_triplePower [Nonempty B] [Nonempty A] [Nonempty E] (n : ℕ)
    (R : Mat (B × (A × E))) (W : Mat ((Fin n → B) × (Fin n → E)))
    (hp : R.PosDef) (ht : R.trace = 1) (hW : W.PosDef) :
    relNat (triplePower (Fin n) R) (comparison (triplePower (Fin n) R) W) ≤
      n * cmiNat R + relNat (pairPower (Fin n) (marginalBE R)) W +
      ((Fintype.card E : ℝ) + Fintype.card (A × E)) * Real.log ((n : ℝ) + 1) := by
  have hAE : (marginalAE R).PosDef := rightMarginal_posDef hp
  have hBE : (marginalBE R).PosDef := rightMarginal_posDef (hp.submatrix swapAB.injective)
  have hE : (marginalE R).PosDef := rightMarginal_posDef hAE
  have hpAE : (marginalAE (triplePower (Fin n) R)).PosDef := by
    rw [marginalAE_triplePower]
    exact posDef_pairPower hAE
  have hpE : (marginalE (triplePower (Fin n) R)).PosDef := by
    rw [marginalE_triplePower]
    exact posDef_tensorWord (fun _ => hE)
  have hcomp := relNat_comparison _ W (posDef_triplePower hp).posSemidef (trace_triplePower R ht)
    hpAE hpE hW
  rw [cmiNat_triplePower R ht hp hAE hBE hE, Fintype.card_fin, marginalBE_triplePower,
    marginalE_triplePower, marginalAE_triplePower, spectrum_pairPower] at hcomp
  have leE := log_card_spectrum_wordPower n _ hE.isHermitian
  have leAE := log_card_spectrum_wordPower n _ hAE.isHermitian
  linarith


/-- Recovery preserves the trace, separability, and strict positivity of a comparison alternative. -/
theorem comparison_properties [Nonempty B] [Nonempty A] [Nonempty E]
    (R : Mat (B × (A × E))) (W : Mat (B × E)) (hp : R.PosDef)
    (hW : W.PosDef) (hs : W ∈ sepCone B E) :
    (comparison R W).trace = W.trace ∧ (comparison R W).PosDef ∧
      comparison R W ∈ sepCone B (A × E) := by
  have hAE : (marginalAE R).PosDef := rightMarginal_posDef hp
  have hE : (marginalE R).PosDef := rightMarginal_posDef hAE
  have hm : traceFirst (marginalAE R) = marginalE R := by
    ext i j
    simp [traceFirst, marginalE, PositiveTest.rightMarginal, Matrix.sum_apply]
  refine ⟨trace_recover _ _ _ hAE.isHermitian hE hm, ?_,
    recover_preserves_sepCone _ _ hAE.posSemidef hE hs⟩
  exact twicePinchedComparison_posDef (PosDef.one.kronecker hAE) (PosDef.one.kronecker (PosDef.one.kronecker hE))
    (insertIdentity_posDef (A := A) hW)

end InfoTheory.Solutions.QuantumSquashedEntanglementFaithfulness.RecoveryEntropy
end

-- Source: DataProcessingKraus.lean
section
/-! A finite-dimensional resolvent proof of monotonicity for quantum relative entropy.
This module proves the variational comparison under a Kraus map. -/

open scoped Matrix MatrixOrder ComplexOrder BigOperators
namespace InfoTheory.Solutions.QuantumSquashedEntanglementFaithfulness.DPI

variable {ι n m : Type*} [Fintype ι] [Fintype n] [Fintype m]
variable [DecidableEq n] [DecidableEq m]
variable (K : ι → Matrix m n ℂ)

def forward (A : Matrix n n ℂ) : Matrix m m ℂ := ∑ i, K i * A * (K i)ᴴ
def adjoint (X : Matrix m m ℂ) : Matrix n n ℂ := ∑ i, (K i)ᴴ * X * K i

theorem trace_dual (A : Matrix n n ℂ) (X : Matrix m m ℂ) :
    (forward K A * X).trace = (A * adjoint K X).trace := by
  simp only [forward, adjoint, Matrix.sum_mul, Matrix.mul_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.mul_assoc, Matrix.trace_mul_cycle]
  simp only [← Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

theorem adjoint_star (X : Matrix m m ℂ) : adjoint K Xᴴ = (adjoint K X)ᴴ := by
  simp [adjoint, Matrix.conjTranspose_sum, Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- The Kadison–Schwarz difference is a sum of squares. -/
theorem adjoint_schwarz (hK : ∑ i, (K i)ᴴ * K i = 1) (X : Matrix m m ℂ) :
    (adjoint K X)ᴴ * adjoint K X ≤ adjoint K (Xᴴ * X) := by
  let T := adjoint K X
  have hgram : (∑ i, (X * K i - K i * T)ᴴ * (X * K i - K i * T)).PosSemidef :=
    Matrix.posSemidef_sum _ fun i _ => Matrix.posSemidef_conjTranspose_mul_self _
  rw [Matrix.le_iff]
  suffices hh : adjoint K (Xᴴ * X) - Tᴴ * T =
      ∑ i, (X * K i - K i * T)ᴴ * (X * K i - K i * T) by
    rw [show (adjoint K X)ᴴ * adjoint K X = Tᴴ * T from rfl, hh]
    exact hgram
  simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.sub_mul,
    Matrix.mul_sub, Finset.sum_sub_distrib]
  have h₁ : ∑ i, ((K i)ᴴ * Xᴴ) * (K i * T) = Tᴴ * T := by
    calc
      _ = adjoint K Xᴴ * T := by simp [adjoint, Matrix.sum_mul, Matrix.mul_assoc]
      _ = _ := by rw [adjoint_star]
  have h₂ : ∑ i, (Tᴴ * (K i)ᴴ) * (X * K i) = Tᴴ * T := by
    simp [T, adjoint, Matrix.mul_sum, Matrix.mul_assoc]
  have h₃ : ∑ i, (Tᴴ * (K i)ᴴ) * (K i * T) = Tᴴ * T := by
    calc
      _ = Tᴴ * (∑ i, (K i)ᴴ * K i) * T := by
        simp [Matrix.sum_mul, Matrix.mul_sum, Matrix.mul_assoc]
      _ = _ := by rw [hK, Matrix.mul_one]
  rw [h₁, h₂, h₃, sub_self, sub_zero]
  simp [T, adjoint, Matrix.mul_assoc]

theorem weighted_trace_mono {A X Y : Matrix n n ℂ} (hA : A.PosSemidef) (h : X ≤ Y) :
    (A * X).trace.re ≤ (A * Y).trace.re := by
  obtain ⟨S, hS⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg
  rw [Matrix.star_eq_conjTranspose] at hS
  have hp := ((Matrix.le_iff.mp h).mul_mul_conjTranspose_same S).trace_nonneg
  have hh := (Complex.nonneg_iff.mp hp).1
  rw [Matrix.trace_mul_cycle, ← hS, Matrix.mul_sub,
    Matrix.trace_sub, Complex.sub_re] at hh
  linarith

/-- Variational objective whose maximum is the scalar logarithm's resolvent integrand. -/
def objective (A B X : Matrix n n ℂ) (t : ℝ) : ℝ :=
  2 * ((A * X).trace.re - (B * X).trace.re) -
    t * (A * (Xᴴ * X)).trace.re - (1-t) * (B * (X * Xᴴ)).trace.re

theorem objective_le (hK : ∑ i, (K i)ᴴ * K i = 1) {A B : Matrix n n ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (X : Matrix m m ℂ) {t : ℝ}
    (ht : t ∈ Set.Icc 0 1) :
    objective (forward K A) (forward K B) X t ≤ objective A B (adjoint K X) t := by
  have h₁ := weighted_trace_mono hA (adjoint_schwarz K hK X)
  have hs : adjoint K X * (adjoint K X)ᴴ ≤ adjoint K (X * Xᴴ) := by
    simpa only [adjoint_star, Matrix.conjTranspose_conjTranspose] using adjoint_schwarz K hK Xᴴ
  have h₂ := weighted_trace_mono hB hs
  simp only [objective, trace_dual]
  linarith [mul_le_mul_of_nonneg_left h₁ ht.1,
    mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr ht.2)]

end InfoTheory.Solutions.QuantumSquashedEntanglementFaithfulness.DPI
end

-- Source: Instrument.lean
section
open Matrix
open scoped Matrix MatrixOrder Kronecker ComplexOrder BigOperators Matrix.Norms.L2Operator

namespace InfoTheory.Solutions.QuantumSquashedEntanglementFaithfulness.Instrument

abbrev Mat (n : Type*) := Matrix n n ℂ

variable {B A E ι : Type*} [Fintype B] [DecidableEq B] [Fintype A] [DecidableEq A]
  [Fintype E] [DecidableEq E] [Fintype ι]

/-- For a Kraus factor C on A, contraction with one output row after applying C. -/
def row (C : Mat A) (j : A) : Matrix E (A × E) ℂ :=
  Matrix.of fun e af => if e = af.2 then C j af.1 else 0

def kraus (C : Mat A) (j : A) : Matrix (B × E) (B × (A × E)) ℂ :=
  (1 : Mat B) ⊗ₖ row C j

def branch (C : Mat A) (R : Mat (B × (A × E))) : Mat (B × E) := DPI.forward (kraus C) R

def marginal (R : Mat (B × (A × E))) : Mat (B × E) :=
  ∑ a : A, R.submatrix (fun be => (be.1, (a, be.2))) (fun be => (be.1, (a, be.2)))

theorem adjoint_entry (C : Mat A) (X : Mat (B × E)) (b c : B) (a a' : A) (e f : E) :
    DPI.adjoint (kraus C) X (b,(a,e)) (c,(a',f)) = (Cᴴ*C) a a' * X (b,e) (c,f) := by
  simp only [DPI.adjoint, kraus, row, Matrix.sum_apply, Matrix.mul_apply,
    Fintype.sum_prod_type, Matrix.conjTranspose_apply, Matrix.kronecker_apply, Matrix.of_apply,
    Matrix.one_apply]
  classical
  simp only [ite_mul, one_mul, zero_mul, mul_zero, apply_ite, star_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem branch_entry (C : Mat A) (R : Mat (B × (A × E))) (b c : B) (e f : E) :
    branch C R (b,e) (c,f) =
      ∑ a : A, ∑ a' : A, (Cᴴ*C) a' a * R (b,(a,e)) (c,(a',f)) := by
  simp only [branch, DPI.forward, kraus, row, Matrix.sum_apply, Matrix.mul_apply,
    Fintype.sum_prod_type, Matrix.conjTranspose_apply, Matrix.kronecker_apply, Matrix.of_apply,
    Matrix.one_apply]
  classical
  simp only [ite_mul, one_mul, zero_mul, mul_zero, apply_ite, star_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_mul]
  conv_lhs =>
    rw [Finset.sum_comm]
    arg 2; ext x
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem adjoint_test (C : Mat A) (G : Mat B) :
    DPI.adjoint (kraus C) (G ⊗ₖ (1 : Mat E)) = G ⊗ₖ ((Cᴴ*C) ⊗ₖ (1 : Mat E)) := by
  ext ⟨b,a,e⟩ ⟨c,a',f⟩
  rw [adjoint_entry]
  simp only [Matrix.kronecker_apply]
  ring

theorem trace_branch (C : Mat A) (R : Mat (B × (A × E))) (G : Mat B) :
    (branch C R * (G ⊗ₖ (1 : Mat E))).trace = (R * (G ⊗ₖ ((Cᴴ*C) ⊗ₖ (1 : Mat E)))).trace := by
  rw [branch, DPI.trace_dual, adjoint_test]

theorem branch_sum (C : ι → Mat A) (h : ∑ x, (C x)ᴴ*C x = 1) (R : Mat (B × (A × E))) :
    ∑ x, branch (C x) R = marginal R := by
  ext ⟨b,e⟩ ⟨c,f⟩
  simp only [Matrix.sum_apply, branch_entry, marginal, Matrix.submatrix_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, ← Matrix.sum_apply, h, Matrix.one_apply, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem branch_sepCone (C : Mat A) {R : Mat (B × (A × E))} (h : R ∈ RecoveryLocal.sepCone B (A × E)) :
    branch C R ∈ RecoveryLocal.sepCone B E := RecoveryLocal.local_kraus h (row C)

theorem branch_posSemidef (C : Mat A) {R : Mat (B × (A × E))} (h : R.PosSemidef) :
    (branch C R).PosSemidef := Matrix.posSemidef_sum _ fun j _ => h.mul_mul_conjTranspose_same (kraus C j)

theorem branch_mono (C : Mat A) {R T : Mat (B × (A × E))} (h : R ≤ T) :
    branch C R ≤ branch C T := by
  have h' := branch_posSemidef C (Matrix.le_iff.mp h)
  simpa [Matrix.le_iff, branch, DPI.forward, Matrix.mul_sub, Matrix.sub_mul, Finset.sum_sub_distrib] using h'

theorem branch_smul (C : Mat A) (r : ℂ) (R : Mat (B × (A × E))) :
    branch C (r • R) = r • branch C R := by
  simp [branch, DPI.forward, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]

theorem branch_one (C : Mat A) :
    branch (B:=B) (E:=E) C 1 = (Cᴴ*C).trace • (1 : Mat (B × E)) := by
  ext ⟨b,e⟩ ⟨c,f⟩
  rw [branch_entry]
  by_cases hb : b = c <;> by_cases he : e = f <;>
    simp [Matrix.one_apply, hb, he, Matrix.trace, mul_ite]

theorem branch_posDef [Nonempty B] [Nonempty A] [Nonempty E] (C : Mat A) (hC : Cᴴ*C ≠ 0) {R : Mat (B × (A × E))} (hR : R.PosDef) :
    (branch C R).PosDef := by
  obtain ⟨r, hr, hrR⟩ := (CFC.exists_pos_algebraMap_le_iff hR.isHermitian.isSelfAdjoint).2 fun _ hx =>
    hR.isStrictlyPositive.spectrum_pos hx
  have hgram := Matrix.posSemidef_conjTranspose_mul_self C
  have htrace : 0 < (Cᴴ*C).trace := lt_of_le_of_ne hgram.trace_nonneg
    (Ne.symm (mt hgram.trace_eq_zero_iff.mp hC))
  have hsmall : (branch (B:=B) (E:=E) C ((algebraMap ℝ _) r)).PosDef := by
    rw [Algebra.algebraMap_eq_smul_one, ← Complex.coe_smul, branch_smul, branch_one, smul_smul]
    apply Matrix.PosDef.one.smul
    exact mul_pos (by exact_mod_cast hr) htrace
  exact Matrix.isStrictlyPositive_iff_posDef.mp (hsmall.isStrictlyPositive.of_le (branch_mono C hrR))

theorem kraus_complete (C : ι → Mat A) (h : ∑ x, (C x)ᴴ*C x = 1) :
    ∑ x, ∑ j, (kraus (B:=B) (E:=E) (C x) j)ᴴ * kraus (C x) j = 1 := by
  have hi (x : ι) : ∑ j, (kraus (B:=B) (E:=E) (C x) j)ᴴ * kraus (C x) j =
      (1 : Mat B) ⊗ₖ (((C x)ᴴ * C x) ⊗ₖ (1 : Mat E)) := by
    simpa [DPI.adjoint, Matrix.one_kronecker_one] using
      adjoint_test (B:=B) (E:=E) (C x) (1 : Mat B)
  simp only [hi]
  calc
    _ = (1 : Mat B) ⊗ₖ ((∑ x, (C x)ᴴ * C x) ⊗ₖ (1 : Mat E)) := by
      ext ⟨b,a,e⟩ ⟨c,a',f⟩
      simp only [Matrix.sum_apply, Matrix.kronecker_apply, Finset.sum_mul, Finset.mul_sum]
    _ = _ := by rw [h, Matrix.one_kronecker_one, Matrix.one_kronecker_one]

theorem marginal_eq_BE (R : Mat (B × (A × E))) :
    marginal R = RecoveryEntropy.marginalBE R := rfl

/-- The canonical positive square root factors a POVM effect. -/
theorem sqrt_factor {F : Mat A} (hF : F.PosSemidef) : (CFC.sqrt F)ᴴ * CFC.sqrt F = F := by
  rw [(Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg F)).isHermitian.eq,
    CFC.sqrt_mul_sqrt_self F hF.nonneg]

/-- Removing zero effects leaves every additive statistic that vanishes on them unchanged. -/
theorem sum_nonzero_effects {T : Type*} [AddCommMonoid T] (F : ι → Mat A) (g : ι → T)
    [DecidablePred (fun x => F x ≠ 0)] (hz : ∀ x, F x = 0 → g x = 0) :
    (∑ x : {x // F x ≠ 0}, g x) = ∑ x, g x := by
  classical
  have h := Fintype.sum_subtype_add_sum_subtype (fun x => F x ≠ 0) g
  have he (x : {x // ¬ F x ≠ 0}) : g x.val = 0 := hz x (not_not.mp x.property)
  simpa only [he, Finset.sum_const_zero, add_zero] using h

end InfoTheory.Solutions.QuantumSquashedEntanglementFaithfulness.Instrument
end

-- Source: RegularizeGainPower.lean
section
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker BigOperators
open Matrix

namespace InfoTheory.Solutions.QuantumSquashedEntanglementFaithfulness.Regularize
open PositiveTest RecoveryEntropy

variable {a b e : ℕ} {I : Type} [Fintype I] [DecidableEq I]

theorem readout_branch (τ : DensityMatrix (a*b*e)) (F : Mat (Fin a)) (hF : F.PosSemidef)
    (G : Mat (Fin b)) :
    (Instrument.branch (CFC.sqrt F) (tensorState τ) * (G ⊗ₖ (1 : Mat (Fin e)))).trace =
    ((marginal τ).mat * kronMat F G).trace := by
  rw [Instrument.trace_branch, Instrument.sqrt_factor hF, trace_tensor_effect]

def word {D : Type} [Fintype D] (F : I → Mat D) {n : ℕ} (w : Fin n → I) :=
  tensorWord (fun j => F (w j))

theorem word_ne_zero {D : Type} [Fintype D] [DecidableEq D] (F : I → Mat D)
    (hF : ∀ i, (F i).PosSemidef) (hn : ∀ i, F i ≠ 0) {n : ℕ} (w : Fin n → I) : word F w ≠ 0 := by
  intro h
  have he : (word F w).trace = 0 := by simp [h]
  rw [word, trace_tensorWord] at he
  exact (Finset.prod_ne_zero_iff.mpr (fun j _ hj => hn (w j) ((hF _).trace_eq_zero_iff.mp hj))) he

theorem word_log_count [Nonempty (Fin b)] (G : I → Mat (Fin b)) (hG : ∀ i, (G i).PosDef)
    {n : ℕ} (w : Fin n → I) :
    Real.log (Nat.card (spectrum ℝ (word G w))) ≤
      (((Fintype.card I * b:ℕ):ℝ) * Real.log ((n:ℝ) + 1)) := by
  have hpow := isHermitian_tensorWord (fun i : Fin n => (hG (w i)).isHermitian)
  let _ : Nonempty (spectrum ℝ (word G w)) :=
    ⟨⟨_, hpow.eigenvalues_mem_spectrum_real (Classical.arbitrary (Fin n → Fin b))⟩⟩
  have hcard : Nat.card (spectrum ℝ (word G w)) ≤ (n+1)^(Fintype.card I * b) := by
    simpa [word] using (realSpectrum_ncard_le_complex _).trans (spectrum_tensorWord_ncard n G (fun i => (hG i).1) w)
  have hp : 0 < (Nat.card (spectrum ℝ (word G w)) : ℝ) := by exact_mod_cast Nat.card_pos
  have hh := Real.log_le_log hp (Nat.cast_le (α := ℝ).mpr hcard)
  simpa [Nat.cast_pow, Real.log_pow] using hh

theorem word_cap (F : I → Mat (Fin a)) (G : I → Mat (Fin b)) (hF : ∀ i, (F i).PosSemidef)
    (hG : ∀ i, (G i).PosDef) {k : ℝ} (hk : 0 < k) (hc : Bounded F G k) (n : ℕ)
    (Y : Mat ((Fin n → Fin b) × ((Fin n → Fin a) × (Fin n → Fin e))))
    (hY : Y ∈ RecoveryLocal.sepCone _ _) (htr : Y.trace = 1) :
    (∑ w : Fin n → I, (Y * outcomeOperator (word F w) (word G w) (Fin n → Fin e)).trace.re) ≤ k ^ n := by
  rw [← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.mul_sum, Matrix.trace_mul_comm]
  simpa only [value, word, htr, Complex.one_re, mul_one] using
    null_readout_bound F G hF (fun i => (hG i).posSemidef) hc hk.le n hY

theorem word_mean (F : I → Mat (Fin a)) (G : I → Mat (Fin b)) (hs : ∑ i, F i = 1)
    (hG : ∀ i, (G i).PosDef) (τ : DensityMatrix (a*b*e)) (n : ℕ) :
    (∑ w : Fin n → I, ((triplePower (Fin n) (tensorState τ)) *
      outcomeOperator (word F w) (CFC.log (word G w)) (Fin n → Fin e)).trace.re) =
    (n:ℝ) * ((marginal τ).mat * ∑ i, kronMat (F i) (CFC.log (G i))).trace.re := by
  have hh := congrArg Complex.re (log_readout_sum F G hs hG (tensorState τ) (tensorState_trace τ) n)
  simp only [Complex.re_sum, Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero] at hh
  rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
  have heq : groupedCopies (tensorState τ) (Fin n) = triplePower (Fin n) (tensorState τ) := rfl
  simpa only [word, heq, outcomeOperator, trace_tensor_effect] using hh

end InfoTheory.Solutions.QuantumSquashedEntanglementFaithfulness.Regularize
end

-- Source: Potential.lean
section
open Filter Topology
namespace InfoTheory.Solutions.QuantumSquashedEntanglementFaithfulness

/-- An update which is available for every alternative cannot lower a bounded-below
potential by a strictly positive uniform amount. Attainment is unnecessary. -/
theorem potential_cancel {ι : Type*} [Nonempty ι] (F : ι → ℝ)
    (hb : BddBelow (Set.range F)) {cost gain : ℝ}
    (h : ∀ i, ∃ j, F j + gain ≤ F i + cost) : gain ≤ cost := by
  have low : sInf (Set.range F) + gain - cost ≤ sInf (Set.range F) := by
    apply le_csInf (Set.range_nonempty F)
    rintro _ ⟨i, rfl⟩
    obtain ⟨j, hj⟩ := h i
    have := csInf_le hb (Set.mem_range_self j)
    linarith
  linarith

/-- A fixed polynomial pinching loss vanishes in the per-copy inequality. -/
theorem gain_le_of_log_loss {gain cost k : ℝ}
    (h : ∀ n : ℕ, (n:ℝ) * gain ≤ n * cost + k * Real.log ((n:ℝ)+1)) :
    gain ≤ cost := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ) + 1) atTop atTop :=
    by simpa [Function.comp_def] using (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)
  have hl : Tendsto (fun n : ℕ => Real.log ((n:ℝ)+1) / (n:ℝ)) atTop (𝓝 0) := by
    have hh := (Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp ht
    simpa [Function.comp_def] using hh
  have hlim : Tendsto (fun n : ℕ => cost + k * (Real.log ((n:ℝ)+1) / n)) atTop (𝓝 cost) := by
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hl)
  apply ge_of_tendsto hlim
  filter_upwards [Filter.eventually_gt_atTop 0] with n hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  apply (mul_le_mul_iff_left₀ hn').mp
  rw [add_mul, mul_assoc k, div_mul_cancel₀ _ hn'.ne', mul_comm gain, mul_comm cost]
  exact h n

end InfoTheory.Solutions.QuantumSquashedEntanglementFaithfulness
end

-- Source: RegularizeGainLimit.lean
section
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker BigOperators

namespace InfoTheory.Solutions.QuantumSquashedEntanglementFaithfulness.Regularize
open RecoveryEntropy PositiveTest

variable {a b e : ℕ} {I : Type} [Fintype I] [DecidableEq I]

/-- Divide the n-copy source gain by n. The three spectral losses contribute
at most logarithmically in n, also when the tilts vary along the word. -/
theorem gain_limit [Nonempty (Fin a)] [Nonempty (Fin e)] (τ : DensityMatrix (a*b*e))
    (hp : τ.mat.PosDef) (F : I → PositiveTest.Mat (Fin a)) (G : I → PositiveTest.Mat (Fin b))
    (hs : ∑ i, F i = 1) (hG : ∀ i, (G i).PosDef) (k : ℝ)
    (hn : ∀ n : ℕ, let R := triplePower (Fin n) (tensorState τ)
      (∑ w : Fin n → I, (R * outcomeOperator (word F w) (CFC.log (word G w)) (Fin n → Fin e)).trace.re)
      ≤ cmiNat R + Real.log (k ^ n) + Real.log (Nat.card (spectrum ℝ (marginalE R))) +
          Real.log (Nat.card (spectrum ℝ (marginalAE R))) +
          ((Fintype.card I * b : ℕ) : ℝ) * Real.log ((n:ℝ)+1)) :
    ((marginal τ).mat * ∑ i, kronMat (F i) (CFC.log (G i))).trace.re - Real.log k ≤
      extensionCMI τ * Real.log 2 := by
  have hT := tensorState_posDef τ hp
  obtain ⟨hAE,hBE,hE⟩ := tensor_marginals_posDef τ hp
  apply gain_le_of_log_loss (k := ((e:ℝ) + (a:ℝ)*e + (Fintype.card I:ℝ)*b))
  intro n
  have h := hn n
  dsimp only at h
  rw [word_mean F G hs hG τ n, cmiNat_triplePower _ (tensorState_trace τ) hT hAE hBE hE,
    Fintype.card_fin, tensor_cmiNat, Real.log_pow, marginalE_triplePower, marginalAE_triplePower,
    spectrum_pairPower] at h
  have he := log_card_spectrum_wordPower n _ hE.isHermitian
  have hae := log_card_spectrum_wordPower n _ hAE.isHermitian
  simp only [Fintype.card_fin, Fintype.card_prod, Nat.cast_mul] at h he hae
  linarith only [h, he, hae]

end InfoTheory.Solutions.QuantumSquashedEntanglementFaithfulness.Regularize
end

-- Source: DataProcessingSpectral.lean
section
/-! Spectral variational representation of the resolvent in relative-entropy monotonicity. -/

open scoped Matrix ComplexOrder BigOperators
open Matrix
namespace InfoTheory.Solutions.QuantumSquashedEntanglementFaithfulness.DPI

variable {n : Type*} [Fintype n] [DecidableEq n]
variable {A B : Matrix n n ℂ}

noncomputable def overlap (hA : A.IsHermitian) (hB : B.IsHermitian) : Matrix n n ℂ :=
  (hB.eigenvectorUnitary : Matrix n n ℂ)ᴴ * (hA.eigenvectorUnitary : Matrix n n ℂ)

noncomputable def kernel (hA : A.IsHermitian) (hB : B.IsHermitian) (t : ℝ) : ℝ :=
  ∑ j, ∑ i, Complex.normSq (overlap hA hB j i) *
    (hA.eigenvalues i - hB.eigenvalues j)^2 / (t*hA.eigenvalues i + (1-t)*hB.eigenvalues j)

private theorem unitary_left (U : unitary (Matrix n n ℂ)) : (U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ) = 1 :=
  Unitary.coe_star_mul_self U

private theorem unitary_right (U : unitary (Matrix n n ℂ)) : (U : Matrix n n ℂ) * (U : Matrix n n ℂ)ᴴ = 1 :=
  Unitary.coe_mul_star_self U

private theorem cancel_left (U : unitary (Matrix n n ℂ)) (X : Matrix n n ℂ) : (U : Matrix n n ℂ)ᴴ * ((U : Matrix n n ℂ) * X) = X := by
  rw [← Matrix.mul_assoc, unitary_left, Matrix.one_mul]

private theorem cancel_right (U : unitary (Matrix n n ℂ)) (X : Matrix n n ℂ) : (U : Matrix n n ℂ) * ((U : Matrix n n ℂ)ᴴ * X) = X := by
  rw [← Matrix.mul_assoc, unitary_right, Matrix.one_mul]

theorem trace_spectral_left (hA : A.IsHermitian) (X : Matrix n n ℂ) :
    (A * X).trace.re = ∑ i, hA.eigenvalues i *
      (((hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ * X * (hA.eigenvectorUnitary : Matrix n n ℂ)) i i).re := by
  conv_lhs => rw [hA.spectral_theorem, Unitary.conjStarAlgAut_apply]
  rw [Matrix.mul_assoc, Matrix.trace_mul_cycle, Matrix.trace_mul_comm]
  simp [Matrix.trace, Matrix.diagonal_mul, Matrix.mul_assoc, Matrix.star_eq_conjTranspose, Function.comp_def]

private def term (a b t : ℝ) (w y : ℂ) :=
  2*(a-b)*(star w * y).re - (t*a + (1-t)*b)*Complex.normSq y

private theorem objective_rotated (hA : A.IsHermitian) (hB : B.IsHermitian) (Y : Matrix n n ℂ) (t : ℝ) :
    objective A B ((hB.eigenvectorUnitary : Matrix n n ℂ) * Y * (hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ) t =
    ∑ j, ∑ i, term (hA.eigenvalues i) (hB.eigenvalues j) t (overlap hA hB j i) (Y j i) := by
  let U : unitary (Matrix n n ℂ) := hA.eigenvectorUnitary
  let V : unitary (Matrix n n ℂ) := hB.eigenvectorUnitary
  let W := overlap hA hB
  let X := (V : Matrix n n ℂ) * Y * (U : Matrix n n ℂ)ᴴ
  have hw : Wᴴ = (U : Matrix n n ℂ)ᴴ * (V : Matrix n n ℂ) := by simp [W,overlap,U,V]
  have ha : (U : Matrix n n ℂ)ᴴ * X * (U : Matrix n n ℂ) = Wᴴ * Y := by
    simp only [X, hw, Matrix.mul_assoc, unitary_left, Matrix.mul_one]
  have hb : (V : Matrix n n ℂ)ᴴ * X * (V : Matrix n n ℂ) = Y * Wᴴ := by
    simp only [X, hw, Matrix.mul_assoc, cancel_left]
  have haa : (U : Matrix n n ℂ)ᴴ * (Xᴴ * X) * (U : Matrix n n ℂ) = Yᴴ * Y := by
    simp only [X, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc, unitary_left, Matrix.mul_one, cancel_left]
  have hbb : (V : Matrix n n ℂ)ᴴ * (X * Xᴴ) * (V : Matrix n n ℂ) = Y * Yᴴ := by
    simp only [X, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc, unitary_left, Matrix.mul_one, cancel_left]
  change objective A B X t = _
  unfold objective
  rw [trace_spectral_left hA, trace_spectral_left hB, trace_spectral_left hA,
    trace_spectral_left hB]
  change 2 * ((∑ i, _ * (((U : Matrix n n ℂ)ᴴ * X * (U : Matrix n n ℂ)) i i).re) -
      ∑ j, _ * (((V : Matrix n n ℂ)ᴴ * X * (V : Matrix n n ℂ)) j j).re) -
    t * (∑ i, _ * (((U : Matrix n n ℂ)ᴴ * (Xᴴ * X) * (U : Matrix n n ℂ)) i i).re) -
    (1-t) * (∑ j, _ * (((V : Matrix n n ℂ)ᴴ * (X * Xᴴ) * (V : Matrix n n ℂ)) j j).re) = _
  rw [ha, hb, haa, hbb]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum, Finset.mul_sum]
  have commA : (∑ i, ∑ j, hA.eigenvalues i * (star (W j i) * Y j i).re) =
      ∑ j, ∑ i, hA.eigenvalues i * (star (W j i) * Y j i).re := Finset.sum_comm
  have commAA : (∑ i, ∑ j, t * (hA.eigenvalues i * (star (Y j i) * Y j i).re)) =
      ∑ j, ∑ i, t * (hA.eigenvalues i * (star (Y j i) * Y j i).re) := Finset.sum_comm
  rw [commA, commAA]
  simp only [mul_sub, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  simp [term, W, Complex.mul_re, Complex.normSq_apply]
  ring

private theorem term_le (a b t : ℝ) (w y : ℂ) (hd : 0 < t*a + (1-t)*b) :
    term a b t w y ≤ Complex.normSq w * (a-b)^2 / (t*a + (1-t)*b) := by
  apply (le_div_iff₀ hd).mpr
  simp [term, Complex.mul_re, Complex.normSq_apply]
  nlinarith [sq_nonneg ((a-b)*w.re - (t*a+(1-t)*b)*y.re),
    sq_nonneg ((a-b)*w.im - (t*a+(1-t)*b)*y.im)]

private theorem term_attain (a b t : ℝ) (w : ℂ) (hd : 0 < t*a + (1-t)*b) :
    term a b t w (((a-b)/(t*a+(1-t)*b) : ℝ) * w) =
      Complex.normSq w * (a-b)^2 / (t*a + (1-t)*b) := by
  let s : ℝ := (a-b)/(t*a+(1-t)*b)
  change term a b t w ((s : ℂ)*w) = _
  simp [term, Complex.mul_re, Complex.mul_im, Complex.normSq_apply]
  dsimp only [s]
  field_simp [hd.ne']
  ring

private theorem bundle_DataProcessingSpectral_mix_pos {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : t ∈ Set.Icc 0 1) :
    0 < t*a+(1-t)*b := by
  by_cases h : t = 0
  · simpa [h] using hb
  · exact add_pos_of_pos_of_nonneg (mul_pos (lt_of_le_of_ne ht.1 (Ne.symm h)) ha)
      (mul_nonneg (sub_nonneg.mpr ht.2) hb.le)

theorem objective_le_kernel (hA : A.PosDef) (hB : B.PosDef) (X : Matrix n n ℂ) {t : ℝ}
    (ht : t ∈ Set.Icc 0 1) :
    objective A B X t ≤ kernel hA.isHermitian hB.isHermitian t := by
  let U : unitary (Matrix n n ℂ) := hA.isHermitian.eigenvectorUnitary
  let V : unitary (Matrix n n ℂ) := hB.isHermitian.eigenvectorUnitary
  let Y := (V : Matrix n n ℂ)ᴴ * X * (U : Matrix n n ℂ)
  have he : (V : Matrix n n ℂ) * Y * (U : Matrix n n ℂ)ᴴ = X := by
    simp [Y, Matrix.mul_assoc, unitary_right, cancel_right]
  calc
    _ = objective A B ((V : Matrix n n ℂ) * Y * (U : Matrix n n ℂ)ᴴ) t := congrArg (fun x => objective A B x t) he.symm
    _ = _ := objective_rotated hA.isHermitian hB.isHermitian Y t
    _ ≤ _ := Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ =>
      term_le _ _ _ _ _ (bundle_DataProcessingSpectral_mix_pos (hA.eigenvalues_pos i) (hB.eigenvalues_pos j) ht)

theorem exists_objective_eq_kernel (hA : A.PosDef) (hB : B.PosDef) {t : ℝ}
    (ht : t ∈ Set.Icc 0 1) :
    ∃ X : Matrix n n ℂ, objective A B X t = kernel hA.isHermitian hB.isHermitian t := by
  let a := hA.isHermitian.eigenvalues
  let b := hB.isHermitian.eigenvalues
  let W := overlap hA.isHermitian hB.isHermitian
  let Y : Matrix n n ℂ := fun j i => ((a i - b j)/(t*a i + (1-t)*b j) : ℝ) * W j i
  refine ⟨(hB.isHermitian.eigenvectorUnitary : Matrix n n ℂ) * Y * (hA.isHermitian.eigenvectorUnitary : Matrix n n ℂ)ᴴ, ?_⟩
  rw [objective_rotated hA.isHermitian hB.isHermitian]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  exact term_attain _ _ _ _ (bundle_DataProcessingSpectral_mix_pos (hA.eigenvalues_pos i) (hB.eigenvalues_pos j) ht)

end InfoTheory.Solutions.QuantumSquashedEntanglementFaithfulness.DPI
end

-- Source: DataProcessingIntegral.lean
section
/-! The scalar resolvent integral for quantum relative entropy in nats. -/

open MeasureTheory Set
open scoped Interval BigOperators

namespace InfoTheory.Solutions.QuantumSquashedEntanglementFaithfulness.DPI

theorem mix_pos {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : t ∈ Icc 0 1) :
    0 < t * a + (1-t)*b := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht'
  · simpa using hb
  · exact add_pos_of_pos_of_nonneg (mul_pos ht' ha) (mul_nonneg (sub_nonneg.mpr ht.2) hb.le)

theorem kernel_intervalIntegrable {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable (fun t : ℝ => (1-t)*((a-b)^2/(t*a+(1-t)*b))) volume 0 1 := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le zero_le_one]
  have hden : Continuous (fun t : ℝ => t*a+(1-t)*b) := continuous_id.mul continuous_const |>.add
    ((continuous_const.sub continuous_id).mul continuous_const)
  exact (continuous_const.sub continuous_id).continuousOn.mul
    (continuousOn_const.div hden.continuousOn (fun t ht => (mix_pos ha hb ht).ne'))

theorem integral_kernel {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∫ t in (0:ℝ)..1, (1-t)*((a-b)^2/(t*a+(1-t)*b))) =
      a*(Real.log a - Real.log b)-a+b := by
  let F : ℝ → ℝ := fun t => a*Real.log (t*a+(1-t)*b) - t*(a-b)
  have hder (t : ℝ) (ht : t ∈ uIcc (0:ℝ) 1) :
      HasDerivAt F ((1-t)*((a-b)^2/(t*a+(1-t)*b))) t := by
    rw [uIcc_of_le zero_le_one] at ht
    have hD := (mix_pos ha hb ht).ne'
    have hDen : HasDerivAt (fun t : ℝ => t*a+(1-t)*b) (a-b) t := by
      convert! ((hasDerivAt_id' t).mul_const a).add
        (((hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id' t)).mul_const b) using 1 <;> first | rfl | ring
    apply (((hDen.log hD).const_mul a).sub ((hasDerivAt_id' t).mul_const (a-b))).congr_deriv
    change a * ((a-b)/(t*a+(1-t)*b)) - 1*(a-b) = _
    apply mul_right_cancel₀ hD
    rw [sub_mul, mul_assoc a, div_mul_cancel₀ _ hD, mul_assoc (1 - t), div_mul_cancel₀ _ hD]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder (kernel_intervalIntegrable ha hb)]
  simp [F]
  ring

/-- Sum of the scalar resolvent kernels in mixed eigenbases. -/
noncomputable def resolventSum {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a : ι → ℝ) (b : κ → ℝ) (w : κ → ι → ℝ) (t : ℝ) : ℝ :=
  ∑ j, ∑ i, w j i * (a i - b j)^2 / (t*a i + (1-t)*b j)

noncomputable def entropySum {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a : ι → ℝ) (b : κ → ℝ) (w : κ → ι → ℝ) : ℝ :=
  ∑ j, ∑ i, w j i * (a i*(Real.log (a i)-Real.log (b j)) - a i + b j)

private theorem resolventSum_weighted {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a : ι → ℝ) (b : κ → ℝ) (w : κ → ι → ℝ) (t : ℝ) :
    (1-t) * resolventSum a b w t =
      ∑ j, ∑ i, w j i * ((1-t)*((a i-b j)^2/(t*a i+(1-t)*b j))) := by
  simp only [resolventSum, Finset.mul_sum, mul_div_assoc, mul_left_comm (1-t)]

private theorem integrable_finite_sum {ι : Type*} [Fintype ι] {f : ι → ℝ → ℝ}
    (h : ∀ i, IntervalIntegrable (f i) volume 0 1) :
    IntervalIntegrable (fun t => ∑ i, f i t) volume 0 1 := by
  have he : (∑ i, f i) = fun t => ∑ i, f i t := by
    ext t
    simp only [Finset.sum_apply]
  rw [← he]
  exact IntervalIntegrable.sum Finset.univ fun i _ => h i

theorem resolventSum_intervalIntegrable {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a : ι → ℝ) (b : κ → ℝ) (w : κ → ι → ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) :
    IntervalIntegrable (fun t => (1-t)*resolventSum a b w t) volume 0 1 := by
  simp_rw [resolventSum_weighted]
  apply integrable_finite_sum
  intro j
  apply integrable_finite_sum
  intro i
  exact (kernel_intervalIntegrable (ha i) (hb j)).const_mul (w j i)

theorem integral_resolventSum {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a : ι → ℝ) (b : κ → ℝ) (w : κ → ι → ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) :
    (∫ t in (0:ℝ)..1, (1-t)*resolventSum a b w t) = entropySum a b w := by
  simp_rw [resolventSum_weighted]
  let f (j : κ) (i : ι) (t : ℝ) := w j i * ((1-t)*((a i-b j)^2/(t*a i+(1-t)*b j)))
  have hf (j : κ) (i : ι) : IntervalIntegrable (f j i) volume 0 1 :=
    (kernel_intervalIntegrable (ha i) (hb j)).const_mul (w j i)
  change (∫ t in (0:ℝ)..1, ∑ j, ∑ i, f j i t) = _
  rw [intervalIntegral.integral_finsetSum]
  · unfold entropySum
    apply Finset.sum_congr rfl
    intro j _
    rw [intervalIntegral.integral_finsetSum fun i _ => hf j i]
    simp only [f, intervalIntegral.integral_const_mul, integral_kernel (ha _) (hb _)]
  · intro j _
    exact integrable_finite_sum (fun i => hf j i)

theorem entropySum_le_of_resolventSum_le
    {ι κ ι' κ' : Type*} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ']
    {a : ι → ℝ} {b : κ → ℝ} {w : κ → ι → ℝ}
    {a' : ι' → ℝ} {b' : κ' → ℝ} {w' : κ' → ι' → ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j)
    (ha' : ∀ i, 0 < a' i) (hb' : ∀ j, 0 < b' j)
    (h : ∀ t ∈ Icc (0:ℝ) 1, resolventSum a b w t ≤ resolventSum a' b' w' t) :
    entropySum a b w ≤ entropySum a' b' w' := by
  rw [← integral_resolventSum a b w ha hb, ← integral_resolventSum a' b' w' ha' hb']
  exact intervalIntegral.integral_mono_on zero_le_one
    (resolventSum_intervalIntegrable _ _ _ ha hb)
    (resolventSum_intervalIntegrable _ _ _ ha' hb') fun t ht =>
      mul_le_mul_of_nonneg_left (h t ht) (sub_nonneg.mpr ht.2)

end InfoTheory.Solutions.QuantumSquashedEntanglementFaithfulness.DPI
end

-- Source: DataProcessingTrace.lean
section
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder BigOperators
open Unitary
namespace InfoTheory.Solutions.QuantumSquashedEntanglementFaithfulness.DPI

variable {n : Type*} [Fintype n] [DecidableEq n]

private def specMat (U : Matrix.unitaryGroup n ℂ) (a : n → ℝ) : Matrix n n ℂ :=
  conjStarAlgAut ℂ _ U (Matrix.diagonal fun i => (a i : ℂ))

private theorem specMat_one (U : Matrix.unitaryGroup n ℂ) :
    specMat U (fun _ => 1) = 1 := by simp [specMat]

private theorem specMat_mul (U : Matrix.unitaryGroup n ℂ) (a b : n → ℝ) :
    specMat U a * specMat U b = specMat U (fun i => a i * b i) := by
  simp only [specMat, ← map_mul, Matrix.diagonal_mul_diagonal, Complex.ofReal_mul]

private theorem trace_diags (W : Matrix n n ℂ) (a b : n → ℝ) :
    (W * Matrix.diagonal (fun i => (a i : ℂ)) * Wᴴ *
        Matrix.diagonal (fun i => (b i : ℂ))).trace.re =
      ∑ j, ∑ i, Complex.normSq (W j i) * a i * b j := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Matrix.mul_apply, Finset.sum_mul, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
  simp [Complex.mul_re, Complex.mul_im, Complex.normSq_apply] <;> ring_nf <;> simp

private theorem trace_pair (U V : Matrix.unitaryGroup n ℂ) (a b : n → ℝ) :
    ((specMat U a) * (specMat V b)).trace.re =
      ∑ j, ∑ i, Complex.normSq (((V : Matrix n n ℂ)ᴴ * U) j i) * a i * b j := by
  rw [← trace_diags]
  apply congrArg Complex.re
  simp only [specMat, conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  rw [show ((U : Matrix n n ℂ) * _ * Uᴴ) * ((V : Matrix n n ℂ) * _ * Vᴴ) =
      ((U : Matrix n n ℂ) * Matrix.diagonal (fun i => (a i : ℂ)) * Uᴴ *
       (V : Matrix n n ℂ) * Matrix.diagonal (fun i => (b i : ℂ))) * Vᴴ by simp only [Matrix.mul_assoc]]
  rw [Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

private theorem specMat_eig {A : Matrix n n ℂ} (h : A.IsHermitian) :
    specMat h.eigenvectorUnitary h.eigenvalues = A := h.spectral_theorem.symm

private theorem specMat_log {A : Matrix n n ℂ} (h : A.IsHermitian) :
    specMat h.eigenvectorUnitary (fun i => Real.log (h.eigenvalues i)) = CFC.log A :=
  (h.cfc_eq Real.log).symm

/-- The quantum relative entropy with its trace correction is the classical
divergence of the two eigenvalue lists weighted by eigenbasis overlaps. -/
theorem corrected_relNat_eq {A B : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    relNat A B - A.trace.re + B.trace.re =
    ∑ j, ∑ i, Complex.normSq (((hB.eigenvectorUnitary : Matrix n n ℂ)ᴴ *
        hA.eigenvectorUnitary) j i) *
      (hA.eigenvalues i * (Real.log (hA.eigenvalues i) - Real.log (hB.eigenvalues j)) -
        hA.eigenvalues i + hB.eigenvalues j) := by
  let U := hA.eigenvectorUnitary
  let V := hB.eigenvectorUnitary
  let a := hA.eigenvalues
  let b := hB.eigenvalues
  have h₁ := trace_pair U V (fun i => a i * Real.log (a i)) (fun _ => 1)
  have h₂ := trace_pair U V a (fun j => Real.log (b j))
  have h₃ := trace_pair U V a (fun _ => 1)
  have h₄ := trace_pair U V (fun _ => 1) b
  rw [← specMat_mul U a (fun i => Real.log (a i)), specMat_one, Matrix.mul_one,
    specMat_eig hA, specMat_log hA] at h₁
  rw [specMat_eig hA, specMat_log hB] at h₂
  rw [specMat_eig hA, specMat_one, Matrix.mul_one] at h₃
  rw [specMat_eig hB, specMat_one, Matrix.one_mul] at h₄
  simp only [relNat, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re, h₁, h₂, h₃, h₄,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  dsimp only [U,V,a,b]
  ring

end InfoTheory.Solutions.QuantumSquashedEntanglementFaithfulness.DPI
end

-- Source: DataProcessing.lean
section
/-! Data processing for Umegaki relative entropy on positive definite matrices.
The proof compares the elementary logarithmic resolvents under the Kraus adjoint
and integrates the resulting pointwise inequalities. -/

open scoped BigOperators MatrixOrder Matrix.Norms.L2Operator Matrix ComplexOrder
namespace InfoTheory.Solutions.QuantumSquashedEntanglementFaithfulness.DPI

variable {ι n m : Type*} [Fintype ι] [Fintype n] [Fintype m]
variable [DecidableEq n] [DecidableEq m]

theorem trace_forward (K : ι → Matrix m n ℂ) (hK : ∑ i, (K i)ᴴ * K i = 1)
    (A : Matrix n n ℂ) : (forward K A).trace = A.trace := by
  simpa only [adjoint, Matrix.mul_one, Matrix.one_mul, hK] using trace_dual K A 1

theorem kernel_forward_le (K : ι → Matrix m n ℂ) (hK : ∑ i, (K i)ᴴ * K i = 1)
    {A B : Matrix n n ℂ} (hA : A.PosDef) (hB : B.PosDef)
    (hFA : (forward K A).PosDef) (hFB : (forward K B).PosDef)
    {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    kernel hFA.isHermitian hFB.isHermitian t ≤ kernel hA.isHermitian hB.isHermitian t := by
  obtain ⟨X, hX⟩ := exists_objective_eq_kernel hFA hFB ht
  rw [← hX]
  exact (objective_le K hK hA.posSemidef hB.posSemidef X ht).trans
    (objective_le_kernel hA hB _ ht)

private noncomputable def weights {A B : Matrix n n ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (j i : n) :=
  Complex.normSq (overlap hA hB j i)

/-- Umegaki data processing under any given finite trace-preserving Kraus family.
Trace-one hypotheses are unnecessary. -/
theorem relNat_forward_le (K : ι → Matrix m n ℂ) (hK : ∑ i, (K i)ᴴ * K i = 1)
    {A B : Matrix n n ℂ} (hA : A.PosDef) (hB : B.PosDef)
    (hFA : (forward K A).PosDef) (hFB : (forward K B).PosDef) :
    relNat (forward K A) (forward K B) ≤ relNat A B := by
  have h := entropySum_le_of_resolventSum_le
    (a := hFA.isHermitian.eigenvalues) (b := hFB.isHermitian.eigenvalues)
    (a' := hA.isHermitian.eigenvalues) (b' := hB.isHermitian.eigenvalues)
    (w := weights hFA.isHermitian hFB.isHermitian) (w' := weights hA.isHermitian hB.isHermitian)
    hFA.eigenvalues_pos hFB.eigenvalues_pos hA.eigenvalues_pos hB.eigenvalues_pos
    (fun t ht => by
      simpa only [resolventSum, weights, kernel, mul_div_assoc] using
        kernel_forward_le K hK hA hB hFA hFB ht)
  have hin := corrected_relNat_eq hA.isHermitian hB.isHermitian
  have hout := corrected_relNat_eq hFA.isHermitian hFB.isHermitian
  change relNat A B - A.trace.re + B.trace.re = entropySum _ _ (weights hA.isHermitian hB.isHermitian) at hin
  change relNat (forward K A) (forward K B) - _ + _ = entropySum _ _ (weights hFA.isHermitian hFB.isHermitian) at hout
  rw [← hin, ← hout, trace_forward K hK A, trace_forward K hK B] at h
  linarith

end InfoTheory.Solutions.QuantumSquashedEntanglementFaithfulness.DPI
end

-- Source: DataProcessingEmbed.lean
section
/-! Coordinate embeddings for a finite classical outcome register. -/

open scoped BigOperators Matrix
namespace InfoTheory.Solutions.QuantumSquashedEntanglementFaithfulness.DPI

variable {m ι : Type*} [Fintype m] [Fintype ι] [DecidableEq m] [DecidableEq ι]

/-- Insert a vector into classical outcome block `i`. -/
def outcomeEmbed (i : ι) : Matrix (m × ι) m ℂ :=
  Matrix.of fun p q => if p = (q,i) then 1 else 0

theorem mul_outcomeEmbed {n : Type*} (X : Matrix n (m × ι) ℂ) (i : ι) (r : n) (s : m) :
    (X * outcomeEmbed (m := m) i) r s = X r (s,i) := by
  simp [Matrix.mul_apply, outcomeEmbed, mul_ite]

theorem outcomeEmbed_star_mul {n : Type*} (X : Matrix (m × ι) n ℂ) (i : ι)
    (r : m) (s : n) : ((outcomeEmbed (m := m) i)ᴴ * X) r s = X (r,i) s := by
  simp [Matrix.mul_apply, outcomeEmbed, Matrix.conjTranspose_apply, apply_ite, ite_mul]

theorem outcomeEmbed_isometry (i : ι) : (outcomeEmbed (m := m) i)ᴴ * outcomeEmbed (m := m) i = 1 := by
  ext r s
  rw [outcomeEmbed_star_mul]
  simp [outcomeEmbed, Matrix.one_apply]

private theorem embed_block_entry (F : Matrix m m ℂ) (i j k : ι) (r s : m) :
    (outcomeEmbed (m := m) i * F * (outcomeEmbed (m := m) i)ᴴ) (r,j) (s,k) =
      if j = i then if k = i then F r s else 0 else 0 := by
  classical
  by_cases hj : j = i <;> by_cases hk : k = i <;>
    simp [Matrix.mul_apply, outcomeEmbed, Matrix.conjTranspose_apply, hj, hk,
      apply_ite, ite_mul, mul_ite]

theorem blockDiagonal_eq_sum_embed (F : ι → Matrix m m ℂ) :
    Matrix.blockDiagonal F = ∑ i, outcomeEmbed (m := m) i * F i * (outcomeEmbed (m := m) i)ᴴ := by
  classical
  ext ⟨r,j⟩ ⟨s,k⟩
  simp [Matrix.blockDiagonal_apply, Matrix.sum_apply, embed_block_entry, eq_comm]

theorem outcomeEmbed_complete : (∑ i : ι, outcomeEmbed (m := m) i * (outcomeEmbed (m := m) i)ᴴ) = 1 := by
  calc
    _ = Matrix.blockDiagonal (1 : ι → Matrix m m ℂ) := by
      simpa only [Pi.one_apply, Matrix.mul_one] using
        (blockDiagonal_eq_sum_embed (1 : ι → Matrix m m ℂ)).symm
    _ = _ := Matrix.blockDiagonal_one

theorem compress_blockDiagonal (F : ι → Matrix m m ℂ) (i : ι) :
    (outcomeEmbed (m := m) i)ᴴ * Matrix.blockDiagonal F * outcomeEmbed (m := m) i = F i := by
  ext r s
  simp [mul_outcomeEmbed, outcomeEmbed_star_mul, Matrix.blockDiagonal_apply]

end InfoTheory.Solutions.QuantumSquashedEntanglementFaithfulness.DPI
end

-- Source: DataProcessingBlocks.lean
section
/-! Positive definite block-diagonal matrices and direct sums of quantum relative entropy. -/

open scoped ComplexOrder Matrix MatrixOrder Matrix.Norms.L2Operator
open Matrix NormedSpace
namespace InfoTheory.Solutions.QuantumSquashedEntanglementFaithfulness.DPI

variable {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι] [DecidableEq ι]
variable (A B : ι → Matrix n n ℂ)

private theorem blockLog_selfAdjoint :
    IsSelfAdjoint (blockDiagonal fun i => CFC.log (A i)) := by
  change (blockDiagonal fun i => CFC.log (A i))ᴴ = _
  rw [blockDiagonal_conjTranspose]
  exact congrArg blockDiagonal (funext fun i => IsSelfAdjoint.log (a := A i))

private theorem exp_blockLog (hA : ∀ i, (A i).PosDef) :
    exp (blockDiagonal fun i => CFC.log (A i)) = blockDiagonal A := by
  letI : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℂ _
  rw [Matrix.exp_blockDiagonal]
  apply congrArg blockDiagonal
  funext i
  rw [Pi.coe_exp]
  exact CFC.exp_log _ (hA i).isStrictlyPositive

theorem posDef_blockDiagonal (hA : ∀ i, (A i).PosDef) : (blockDiagonal A).PosDef := by
  letI : NormedAlgebra ℚ (Matrix (n × ι) (n × ι) ℂ) := .restrictScalars ℚ ℂ _
  rw [← exp_blockLog A hA]
  exact ((NormedSpace.isUnit_exp _).isStrictlyPositive (blockLog_selfAdjoint A).exp_nonneg).posDef

theorem log_blockDiagonal (hA : ∀ i, (A i).PosDef) :
    CFC.log (blockDiagonal A) = blockDiagonal fun i => CFC.log (A i) := by
  rw [← exp_blockLog A hA, CFC.log_exp _ (blockLog_selfAdjoint A)]

theorem relNat_blockDiagonal (hA : ∀ i, (A i).PosDef) (hB : ∀ i, (B i).PosDef) :
    relNat (blockDiagonal A) (blockDiagonal B) = ∑ i, relNat (A i) (B i) := by
  simp only [relNat, log_blockDiagonal A hA, log_blockDiagonal B hB,
    ← blockDiagonal_sub, ← blockDiagonal_mul, trace_blockDiagonal, Complex.re_sum, Pi.sub_apply]

end InfoTheory.Solutions.QuantumSquashedEntanglementFaithfulness.DPI
end

-- Source: DataProcessingInstrument.lean
section
open scoped BigOperators MatrixOrder Matrix.Norms.L2Operator Matrix ComplexOrder
namespace InfoTheory.Solutions.QuantumSquashedEntanglementFaithfulness.DPI

variable {ι κ n m : Type*} [Fintype ι] [Fintype κ] [Fintype n] [Fintype m]
variable [DecidableEq n] [DecidableEq m]

/-- Forgetting a finite classical label gives the finite matrix log-sum inequality. -/
theorem relNat_sum_le [Nonempty ι] (A B : ι → Matrix n n ℂ)
    (hA : ∀ i, (A i).PosDef) (hB : ∀ i, (B i).PosDef) :
    relNat (∑ i, A i) (∑ i, B i) ≤ ∑ i, relNat (A i) (B i) := by
  classical
  let K (i : ι) := (outcomeEmbed (m := n) i)ᴴ
  have hK : ∑ i, (K i)ᴴ * K i = 1 := by
    simpa only [K, Matrix.conjTranspose_conjTranspose] using (outcomeEmbed_complete (m := n) (ι := ι))
  have hmap (F : ι → Matrix n n ℂ) : forward K (Matrix.blockDiagonal F) = ∑ i, F i := by
    simp only [forward, K, Matrix.conjTranspose_conjTranspose, compress_blockDiagonal]
  have hpos (F : ι → Matrix n n ℂ) (hF : ∀ i, (F i).PosDef) :
      (forward K (Matrix.blockDiagonal F)).PosDef := by
    rw [hmap]
    exact Matrix.posDef_sum Finset.univ_nonempty (fun i _ => hF i)
  have h := relNat_forward_le K hK (posDef_blockDiagonal A hA) (posDef_blockDiagonal B hB)
    (hpos A hA) (hpos B hB)
  simpa only [hmap, relNat_blockDiagonal A B hA hB] using h

/-- Applying a finite quantum instrument and keeping its outcome does not increase
Umegaki divergence. Blocks are unnormalized, so classical outcome probabilities
are already included in their relative entropies. -/
theorem relNat_instrument_le (K : ι → κ → Matrix m n ℂ)
    (hK : ∑ i, ∑ j, (K i j)ᴴ * K i j = 1)
    {A B : Matrix n n ℂ} (hA : A.PosDef) (hB : B.PosDef)
    (hFA : ∀ i, (forward (K i) A).PosDef) (hFB : ∀ i, (forward (K i) B).PosDef) :
    ∑ i, relNat (forward (K i) A) (forward (K i) B) ≤ relNat A B := by
  classical
  let L (p : ι × κ) := outcomeEmbed (m := m) p.1 * K p.1 p.2
  have hs (p : ι × κ) : (L p)ᴴ * L p = (K p.1 p.2)ᴴ * K p.1 p.2 := by
    simp only [L, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc ((outcomeEmbed _)ᴴ), outcomeEmbed_isometry, Matrix.one_mul]
  have hL : ∑ p, (L p)ᴴ * L p = 1 := by simp only [hs, Fintype.sum_prod_type, hK]
  have hmap (R : Matrix n n ℂ) : forward L R = Matrix.blockDiagonal (fun i => forward (K i) R) := by
    rw [blockDiagonal_eq_sum_embed]
    simp only [forward, Fintype.sum_prod_type, L, Matrix.conjTranspose_mul,
      Matrix.sum_mul, Matrix.mul_sum, Matrix.mul_assoc]
  have h := relNat_forward_le L hL hA hB
    ((hmap A).symm ▸ posDef_blockDiagonal _ hFA) ((hmap B).symm ▸ posDef_blockDiagonal _ hFB)
  simpa only [hmap, relNat_blockDiagonal _ _ hFA hFB] using h

end InfoTheory.Solutions.QuantumSquashedEntanglementFaithfulness.DPI
end

-- Source: DataProcessingKlein.lean
section
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator BigOperators
namespace InfoTheory.Solutions.QuantumSquashedEntanglementFaithfulness.DPI

private theorem scalar_klein {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 ≤ a * (Real.log a - Real.log b) - a + b := by
  have h := Real.log_le_sub_one_of_pos (div_pos hb ha)
  rw [Real.log_div hb.ne' ha.ne'] at h
  have hh := mul_le_mul_of_nonneg_right h ha.le
  simp only [sub_mul, div_mul_cancel₀ _ ha.ne', one_mul] at hh
  nlinarith

/-- Finite-dimensional Klein inequality, including the trace correction. -/
theorem relNat_trace_le {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} (hA : A.PosDef) (hB : B.PosDef) :
    A.trace.re - B.trace.re ≤ relNat A B := by
  have h := corrected_relNat_eq hA.isHermitian hB.isHermitian
  have hs : 0 ≤ relNat A B - A.trace.re + B.trace.re := by
    rw [h]
    exact Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ =>
      mul_nonneg (Complex.normSq_nonneg _) (scalar_klein (hA.eigenvalues_pos i) (hB.eigenvalues_pos j))
  linarith

theorem relNat_nonneg_of_trace_eq {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} (hA : A.PosDef) (hB : B.PosDef) (h : A.trace = B.trace) :
    0 ≤ relNat A B := by
  simpa [h] using relNat_trace_le hA hB

end InfoTheory.Solutions.QuantumSquashedEntanglementFaithfulness.DPI
end

-- Source: RecoveryLocalTilt.lean
section
open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Matrix.Norms.L2Operator
open Matrix

namespace InfoTheory.Solutions.QuantumSquashedEntanglementFaithfulness.RecoveryLocal

variable {B E : Type*} [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]

def liftLeft (E : Type*) [Fintype E] [DecidableEq E] {B : Type*} [Fintype B] [DecidableEq B] :
    Mat B →⋆ₐ[ℝ] Mat (B × E) where
  toFun X := X ⊗ₖ (1 : Mat E)
  map_zero' := zero_kronecker _
  map_one' := one_kronecker_one
  map_add' _ _ := add_kronecker _ _ _
  map_mul' X Y := by rw [← mul_kronecker_mul, Matrix.one_mul]
  commutes' r := by rw [Algebra.algebraMap_eq_smul_one, smul_kronecker, one_kronecker_one,
    Algebra.algebraMap_eq_smul_one]
  map_star' X := by simp only [star_eq_conjTranspose, conjTranspose_kronecker, conjTranspose_one]

theorem liftLeft_spectrum [Nonempty E] (G : Mat B) :
    spectrum ℝ (liftLeft E G) = spectrum ℝ G := by
  ext r
  rw [spectrum.mem_iff, spectrum.mem_iff, ← (liftLeft E).commutes r]
  change (¬ IsUnit ((liftLeft E) ((algebraMap ℝ (Mat B)) r) - (liftLeft E) G)) ↔ _
  rw [← map_sub, Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_iff_isUnit_det]
  change (¬IsUnit ((_ ⊗ₖ (1 : Mat E)).det)) ↔ _
  simp [det_kronecker, Fintype.card_ne_zero]

theorem log_liftLeft (G : Mat B) (hG : G.IsHermitian) :
    CFC.log (G ⊗ₖ (1 : Mat E)) = CFC.log G ⊗ₖ (1 : Mat E) := by
  exact ((liftLeft E).map_cfc Real.log G (G.finite_real_spectrum.continuousOn _)
    (liftLeft E).toLinearMap.continuous_of_finiteDimensional hG (hG.isSelfAdjoint.map _)).symm

noncomputable local instance {ι : Type*} [Fintype ι] [DecidableEq ι] (C : Mat ι) :
    Fintype (spectrum ℝ C) := Fintype.ofFinite _

theorem spectralPinch_product_lift [Nonempty E] (G P : Mat B) (Q : Mat E) (hG : G.IsHermitian) :
    spectralPinch (G ⊗ₖ (1 : Mat E)) (P ⊗ₖ Q) = spectralPinch G P ⊗ₖ Q := by
  classical
  let e : spectrum ℝ G ≃ spectrum ℝ (liftLeft E G) :=
    Equiv.subtypeEquivRight fun x ↦ by change (x ∈ spectrum ℝ G) ↔ _; rw [liftLeft_spectrum G]
  have hproj (z : spectrum ℝ G) :
      spectralProjector (liftLeft E G) (e z) = liftLeft E (spectralProjector G z) := by
    unfold spectralProjector
    exact ((liftLeft E).map_cfc _ G (G.finite_real_spectrum.continuousOn _)
      (liftLeft E).toLinearMap.continuous_of_finiteDimensional hG (hG.isSelfAdjoint.map _)).symm
  change spectralPinch (liftLeft E G) _ = _
  unfold spectralPinch pinch
  rw [← e.sum_comp]
  change _ = ((kroneckerBilinear (R := ℝ) (α := ℂ)).flip Q) _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro z _
  rw [hproj]
  change (_ ⊗ₖ (1 : Mat E)) * (P ⊗ₖ Q) * (_ ⊗ₖ (1 : Mat E)) = _ ⊗ₖ Q
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

theorem pinchTilt_product_left [Nonempty E] (G P : Mat B) (Q : Mat E) (hG : G.IsHermitian) :
    pinchTilt (G ⊗ₖ (1 : Mat E)) (P ⊗ₖ Q) = pinchTilt G P ⊗ₖ Q := by
  rw [pinchTilt, spectralPinch_product_lift _ _ _ hG, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  rfl

theorem pinchTilt_left_preserves_sepCone [Nonempty E] (G : Mat B) (hg : G.PosSemidef)
    {X : Mat (B × E)} (hx : X ∈ sepCone B E) :
    pinchTilt (G ⊗ₖ (1 : Mat E)) X ∈ sepCone B E := by
  induction hx using AddSubmonoid.closure_induction with
  | mem _ hx =>
    obtain ⟨P,Q,hp,hq,rfl⟩ := hx
    rw [pinchTilt_product_left _ _ _ hg.isHermitian]
    exact product_mem_sepCone ((spectralPinch_commute G P hg.isHermitian).mul_nonneg hg.nonneg
      (spectralPinch_psd G hp).nonneg).posSemidef hq
  | zero => simpa [pinchTilt, spectralPinch_zero] using (sepCone B E).zero_mem
  | add _ _ _ _ hx hy =>
    simpa [pinchTilt, spectralPinch_add, Matrix.mul_add] using (sepCone B E).add_mem hx hy

end InfoTheory.Solutions.QuantumSquashedEntanglementFaithfulness.RecoveryLocal
end

-- Source: RecoveryLocalCatalogue.lean
section
open scoped BigOperators Matrix ComplexOrder Kronecker
open Matrix InfoTheory.QuantumFaithfulness Set

namespace InfoTheory.Solutions.QuantumSquashedEntanglementFaithfulness.RecoveryLocal

theorem sepCone_smul {B E : Type*} [Fintype B] [Fintype E] {X : Mat (B × E)} (r : ℝ)
    (hr : 0 ≤ r) (hx : X ∈ sepCone B E) : r • X ∈ sepCone B E := by
  classical
  induction hx using AddSubmonoid.closure_induction with
  | mem _ hx =>
    obtain ⟨P,Q,hp,hq,rfl⟩ := hx
    rw [← Matrix.smul_kronecker]
    exact product_mem_sepCone (hp.smul hr) hq
  | zero => simpa using (sepCone B E).zero_mem
  | add _ _ _ _ hx hy => simpa [smul_add] using (sepCone B E).add_mem hx hy

theorem exists_posDef_sepCone_trace_one (B E : Type*) [Fintype B] [Fintype E]
    [DecidableEq B] [DecidableEq E] [Nonempty B] [Nonempty E] :
    ∃ X : Mat (B × E), X ∈ sepCone B E ∧ X.PosDef ∧ X.trace = 1 := by
  let n : ℝ := Fintype.card (B × E)
  have hn : 0 < n := by dsimp [n]; exact_mod_cast Fintype.card_pos (α := B × E)
  have hI : (1 : Mat (B × E)) ∈ sepCone B E := by
    rw [← Matrix.one_kronecker_one (m := B) (n := E)]
    exact product_mem_sepCone PosSemidef.one PosSemidef.one
  refine ⟨n⁻¹ • (1 : Mat (B × E)), sepCone_smul _ (inv_nonneg.mpr hn.le) hI,
    PosDef.one.smul (inv_pos.mpr hn), ?_⟩
  rw [Matrix.trace_smul, Matrix.trace_one, Complex.real_smul, Complex.ofReal_inv]
  change ((n : ℂ)⁻¹) * (Fintype.card (B × E) : ℂ) = 1
  rw [show (Fintype.card (B × E) : ℂ) = (n : ℂ) by dsimp [n]]
  exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hn.ne')

private def scaledSep {a b : ℕ} (M : Mat (Fin (a*b))) : Prop :=
  ∃ w : ℝ, 0 ≤ w ∧ ∃ X ∈ separableMatrices a b, M = w • X

private theorem scaledSep_zero {a b : ℕ} (ha : 0<a) (hb : 0<b) :
    @scaledSep a b 0 := by
  obtain ⟨S,hS⟩ := separableMatrices_nonempty ha hb
  exact ⟨0,le_rfl,S,hS,(zero_smul _ _).symm⟩

private theorem scaledSep_add {a b : ℕ} {M N : Mat (Fin (a*b))}
    (hM : @scaledSep a b M) (hN : @scaledSep a b N) : @scaledSep a b (M+N) := by
  obtain ⟨w,hw,U,hU,rfl⟩ := hM
  obtain ⟨v,hv,V,hV,rfl⟩ := hN
  by_cases hz : w+v=0
  · have hw' : w=0 := by linarith
    have hv' : v=0 := by linarith
    simp only [hw', hv', zero_smul, add_zero]
    exact ⟨0,le_rfl,U,hU,(zero_smul _ _).symm⟩
  let r := w / (w+v)
  let s := v / (w+v)
  have hr : 0 ≤ r := div_nonneg hw (add_nonneg hw hv)
  have hs : 0 ≤ s := div_nonneg hv (add_nonneg hw hv)
  have hrs : r+s=1 := by dsimp [r,s]; rw [← add_div, div_self hz]
  have hc : Convex ℝ (separableMatrices a b) := by
    rw [separableMatrices_eq]
    apply (convex_convexHull ℝ _).inter
    rintro A ⟨hA,htA⟩ B ⟨hB,htB⟩ x y hx hy hxy
    refine ⟨(hA.smul hx).add (hB.smul hy), ?_⟩
    simp [Matrix.trace_smul, htA, htB]
    exact_mod_cast hxy
  refine ⟨w+v,add_nonneg hw hv, r • U + s • V, hc hU hV hr hs hrs, ?_⟩
  rw [smul_add, smul_smul, smul_smul]
  simp [r,s, mul_div_cancel₀, hz]

private theorem scaledSep_product {a b : ℕ} (ha : 0<a) (hb : 0<b)
    {P : Mat (Fin a)} {Q : Mat (Fin b)} (hp : P.PosSemidef) (hq : Q.PosSemidef) :
    @scaledSep a b (kronMat P Q) := by
  let flat (Y : Mat (Fin a × Fin b)) := Y.submatrix finProdFinEquiv.symm finProdFinEquiv.symm
  change scaledSep (flat (P ⊗ₖ Q))
  by_cases h0 : P.trace.re = 0
  · have hneg := hp.trace_eq_zero_iff.mp (by rw [← PositiveTest.trace_real hp,h0,Complex.ofReal_zero])
    simpa [hneg,flat] using scaledSep_zero ha hb
  by_cases h1 : Q.trace.re = 0
  · have hneg := hq.trace_eq_zero_iff.mp (by rw [← PositiveTest.trace_real hq,h1,Complex.ofReal_zero])
    simpa [hneg,flat] using scaledSep_zero ha hb
  obtain ⟨U,hu,tu,eU⟩ := PositiveTest.normalize hp h0
  obtain ⟨V,hv,tv,eV⟩ := PositiveTest.normalize hq h1
  let A : DensityMatrix a := ⟨U,hu,tu⟩
  let B : DensityMatrix b := ⟨V,hv,tv⟩
  have hset : kronMat U V ∈ separableMatrices a b := by
    rw [separableMatrices_eq]
    exact ⟨subset_convexHull ℝ _ ⟨A,B,rfl⟩,kronMat_density A B⟩
  refine ⟨P.trace.re * Q.trace.re, mul_nonneg (Complex.nonneg_iff.mp hp.trace_nonneg).1
    (Complex.nonneg_iff.mp hq.trace_nonneg).1, kronMat U V,hset,?_⟩
  conv_lhs => rw [← eU, ← eV, Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul]
  rfl

private theorem scaledSep_flat_of_mem {a b : ℕ} (ha : 0<a) (hb : 0<b) {X : Mat (Fin a × Fin b)}
    (hx : X ∈ sepCone (Fin a) (Fin b)) :
    @scaledSep a b (X.submatrix finProdFinEquiv.symm finProdFinEquiv.symm) := by
  induction hx using AddSubmonoid.closure_induction with
  | mem _ hx =>
    obtain ⟨P,Q,hp,hq,rfl⟩ := hx
    exact scaledSep_product ha hb hp hq
  | zero => exact scaledSep_zero ha hb
  | add _ _ _ _ hx hy => exact scaledSep_add hx hy

/-- In the physical product basis, normalized cone membership is equivalent to
the frozen convex-combination predicate. -/
theorem isSeparable_iff_sepCone {a b : ℕ} (ha : 0<a) (hb : 0<b) (ρ : DensityMatrix (a*b)) :
    @IsSeparable a b ρ ↔ ρ.mat.submatrix finProdFinEquiv finProdFinEquiv ∈ sepCone (Fin a) (Fin b) := by
  constructor
  · intro hs
    have hc : Convex ℝ {M : Mat (Fin (a*b)) |
        M.submatrix finProdFinEquiv finProdFinEquiv ∈ sepCone (Fin a) (Fin b)} := by
      intro M hM N hN x y hx hy _
      exact (sepCone _ _).add_mem (sepCone_smul x hx hM) (sepCone_smul y hy hN)
    apply convexHull_min ?_ hc ((isSeparable_iff_mem_hull ρ).mp hs)
    rintro _ ⟨A,B,rfl⟩
    have he : (kronMat A.mat B.mat).submatrix finProdFinEquiv finProdFinEquiv =
        A.mat ⊗ₖ B.mat := by
      change (((A.mat ⊗ₖ B.mat).submatrix finProdFinEquiv.symm finProdFinEquiv.symm).submatrix
        finProdFinEquiv finProdFinEquiv) = _
      ext i j
      simp
    change _ ∈ sepCone (Fin a) (Fin b)
    rw [he]
    exact product_mem_sepCone A.posSemidef B.posSemidef
  · intro hx
    obtain ⟨w,_,M,⟨σ,hσ,rfl⟩,h⟩ := scaledSep_flat_of_mem ha hb hx
    have h' : ρ.mat = w • σ.mat := by simpa using h
    have ht := congrArg Matrix.trace h'
    rw [Matrix.trace_smul, ρ.trace_one, σ.trace_one, Complex.real_smul, mul_one] at ht
    have hw : w = 1 := by exact_mod_cast ht.symm
    rw [hw,one_smul] at h'
    exact (isSeparable_iff_mem_hull ρ).mpr (h' ▸ (isSeparable_iff_mem_hull σ).mp hσ)

end InfoTheory.Solutions.QuantumSquashedEntanglementFaithfulness.RecoveryLocal
end

-- Source: TiltEntropy.lean
section
open scoped MatrixOrder BigOperators ComplexOrder Matrix.Norms.L2Operator
open Matrix
namespace InfoTheory.Solutions.QuantumSquashedEntanglementFaithfulness

variable {N I : Type*} [Fintype N] [DecidableEq N] [Nonempty N] [Fintype I]

/-- Relative-entropy change under a local spectral tilt, for an unnormalized outcome block. -/
theorem relNat_pinchTilt (R S G : Matrix N N ℂ)
    (hR : R.PosSemidef) (hS : S.PosDef) (hG : G.PosDef) :
    relNat R (pinchTilt G S) + (R * CFC.log G).trace.re ≤ relNat R S +
      Real.log (Nat.card (spectrum ℝ G)) * R.trace.re := by
  have h := re_trace_mul_mono hR (log_le_log_pinchTilt hG hS)
  simp only [mul_add, Matrix.trace_add, Complex.add_re, Matrix.mul_smul,
    Matrix.mul_one, Matrix.trace_smul, Complex.real_smul, Complex.re_ofReal_mul] at h
  simp only [relNat, mul_sub, Matrix.trace_sub, Complex.sub_re]
  linarith

/-- With a trace-one first argument, normalizing the second argument costs its log mass. -/
theorem relNat_normalize (R S : Matrix N N ℂ) (hR : R.trace = 1)
    (hS : S.PosDef) (t : ℝ) (ht : 0 < t) :
    relNat R (t⁻¹ • S) = relNat R S + Real.log t := by
  rw [relNat, CFC.log_smul' S (inv_pos.mpr ht) hS.isStrictlyPositive,
    Algebra.algebraMap_eq_smul_one, Real.log_inv, relNat]
  simp only [mul_sub, mul_add, Matrix.trace_add, Matrix.trace_sub, Complex.sub_re, Complex.add_re,
    Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, hR]
  simp [Complex.real_smul, Complex.re_ofReal_mul]
  <;> ring

/-- Entropy accounting after forgetting the classical measurement record. -/
theorem tilt_blocks_bound (R S G : I → Matrix N N ℂ)
    (hR : ∀ i, (R i).PosSemidef) (hS : ∀ i, (S i).PosDef) (hG : ∀ i, (G i).PosDef)
    (htr : (∑ i, R i).trace = 1)
    (hT : (∑ i, pinchTilt (G i) (S i)).PosDef)
    {t L : ℝ} (ht : 0 < t) (hloss : ∀ i, Real.log (Nat.card (spectrum ℝ (G i))) ≤ L)
    (hforget : relNat (∑ i, R i) (∑ i, pinchTilt (G i) (S i)) ≤
      ∑ i, relNat (R i) (pinchTilt (G i) (S i))) :
    relNat (∑ i, R i) (t⁻¹ • ∑ i, pinchTilt (G i) (S i)) +
      ∑ i, (R i * CFC.log (G i)).trace.re ≤ (∑ i, relNat (R i) (S i)) + Real.log t + L := by
  have step (i : I) := (relNat_pinchTilt (R i) (S i) (G i) (hR i) (hS i) (hG i)).trans
    (add_le_add_right (mul_le_mul_of_nonneg_right (hloss i)
      (Complex.nonneg_iff.mp (hR i).trace_nonneg).1) _)
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => step i)
  have hmass : ∑ i, (R i).trace.re = 1 := by
    rw [← Complex.re_sum, ← Matrix.trace_sum, htr, Complex.one_re]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hmass, mul_one] at h
  rw [relNat_normalize _ _ htr hT t ht]
  linarith

end InfoTheory.Solutions.QuantumSquashedEntanglementFaithfulness
end

-- Source: EntropyStep.lean
section
open scoped Kronecker Matrix BigOperators MatrixOrder ComplexOrder Matrix.Norms.L2Operator
open Matrix
namespace InfoTheory.Solutions.QuantumSquashedEntanglementFaithfulness
open RecoveryLocal RecoveryEntropy

variable {B A E I : Type*} [Fintype B] [Fintype A] [Fintype E] [Fintype I]
variable [DecidableEq B] [DecidableEq A] [DecidableEq E]
variable [Nonempty B] [Nonempty A] [Nonempty E] [Nonempty I]

private def Alternatives (B E : Type*) [Fintype B] [Fintype E] [DecidableEq B] [DecidableEq E] :=
  {X : Mat (B × E) // X.PosDef ∧ X.trace = 1 ∧ X ∈ sepCone B E}

private noncomputable def normalAlt (X : Mat (B × E)) (hp : X.PosDef) (hs : X ∈ sepCone B E) :
    Alternatives B E := by
  have hpos : 0 < X.trace.re := (Complex.pos_iff.mp hp.trace_pos).1
  have hr : (X.trace.re : ℂ) = X.trace :=
    Complex.ext rfl (Complex.nonneg_iff.mp hp.posSemidef.trace_nonneg).2
  refine ⟨X.trace.re⁻¹ • X, hp.smul (inv_pos.mpr hpos), ?_, sepCone_smul _ (by positivity) hs⟩
  rw [Matrix.trace_smul, Complex.real_smul, ← hr, Complex.ofReal_inv]
  exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hpos.ne')

/-- One application of the recovery and local testing maps, with all three pinching losses. -/
theorem entropy_gain_step (R : Mat (B × (A × E))) (hR : R.PosDef) (ht : R.trace = 1)
    (hae : (marginalAE R).PosDef) (hbe : (marginalBE R).PosDef) (he : (marginalE R).PosDef)
    (F : I → Mat A) (G : I → Mat B) (hF : ∀ i, (F i).PosSemidef) (hn : ∀ i, F i ≠ 0)
    (hs : ∑ i, F i = 1) (hG : ∀ i, (G i).PosDef) (k L : ℝ) (hk : 0 < k)
    (hl : ∀ i, Real.log (Nat.card (spectrum ℝ (G i))) ≤ L)
    (hc : ∀ Y : Mat (B × (A × E)), Y ∈ sepCone B (A × E) → Y.trace = 1 →
      ∑ i, (Y * ((G i) ⊗ₖ ((F i) ⊗ₖ (1 : Mat E)))).trace.re ≤ k) :
    ∑ i, (R * (CFC.log (G i) ⊗ₖ ((F i) ⊗ₖ (1 : Mat E)))).trace.re ≤
      cmiNat R + Real.log k + Real.log (Nat.card (spectrum ℝ (marginalE R))) +
        Real.log (Nat.card (spectrum ℝ (marginalAE R))) + L := by
  classical
  let C (i : I) := CFC.sqrt (F i)
  have hfac (i : I) : (C i)ᴴ * C i = F i := Instrument.sqrt_factor (hF i)
  have hcs : ∑ i, (C i)ᴴ * C i = 1 := by simpa only [hfac] using hs
  let GX (i : I) : Mat (B × E) := G i ⊗ₖ 1
  have hGX i : (GX i).PosDef := (hG i).kronecker PosDef.one
  let r (i : I) := Instrument.branch (C i) R
  have hposR i : (r i).PosDef := Instrument.branch_posDef _ (hfac i ▸ hn i) hR
  have hrs : ∑ i, r i = marginalBE R := (Instrument.branch_sum C hcs R).trans (Instrument.marginal_eq_BE R)
  have htbe : (marginalBE R).trace = 1 := (PositiveTest.trace_rightMarginal _).trans
    (((swapAB (A:=A) (B:=B) (E:=E)).sum_comp (fun j => R j j)).trans ht)
  have hgain (i : I) : (r i * CFC.log (GX i)).trace.re =
      (R * (CFC.log (G i) ⊗ₖ (F i ⊗ₖ (1 : Mat E)))).trace.re := by
    change (_ * CFC.log (G i ⊗ₖ (1 : Mat E))).trace.re = _
    rw [log_liftLeft _ (hG i).isHermitian]
    change (Instrument.branch _ _ * (CFC.log (G i) ⊗ₖ (1 : Mat E))).trace.re = _
    rw [Instrument.trace_branch, hfac]
  have oneCone : (1 : Mat (B × E)) ∈ sepCone B E := by
    rw [← Matrix.one_kronecker_one]
    exact product_mem_sepCone PosSemidef.one PosSemidef.one
  letI : Nonempty (Alternatives B E) := ⟨normalAlt 1 PosDef.one oneCone⟩
  let pot (W : Alternatives B E) := relNat (marginalBE R) W.val
  have hb : BddBelow (Set.range pot) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨W,rfl⟩
    exact DPI.relNat_nonneg_of_trace_eq hbe W.property.1 (htbe.trans W.property.2.1.symm)
  apply potential_cancel pot hb
  intro W
  let Y := comparison R W.val
  obtain ⟨hYt0,hY,hYs⟩ := comparison_properties R W.val hR W.property.1 W.property.2.2
  have hYt : Y.trace = 1 := hYt0.trans W.property.2.1
  let s (i : I) := Instrument.branch (C i) Y
  let Z := ∑ i, pinchTilt (GX i) (s i)
  have hposS i : (s i).PosDef := Instrument.branch_posDef _ (hfac i ▸ hn i) hY
  have hZ : Z.PosDef := Matrix.posDef_sum Finset.univ_nonempty fun i _ =>
    pinchTilt_posDef (hGX i) (hposS i)
  have hZs : Z ∈ sepCone B E := (sepCone B E).sum_mem fun i _ =>
    pinchTilt_left_preserves_sepCone _ (hG i).posSemidef (Instrument.branch_sepCone _ hYs)
  have hmass : Z.trace.re ≤ k := by
    have hh (i : I) : (pinchTilt (GX i) (s i)).trace =
        (Y * (G i ⊗ₖ (F i ⊗ₖ (1 : Mat E)))).trace := by
      rw [trace_pinchTilt (hGX i).isHermitian, Matrix.trace_mul_comm]
      change (Instrument.branch _ _ * (G i ⊗ₖ (1 : Mat E))).trace = _
      rw [Instrument.trace_branch, hfac]
    simpa only [Z, Matrix.trace_sum, hh, Complex.re_sum] using hc Y hYs hYt
  have hstep := tilt_blocks_bound r s GX (fun i => (hposR i).posSemidef) hposS hGX
    (hrs ▸ htbe) hZ (Complex.pos_iff.mp hZ.trace_pos).1 (fun i => by
      change Real.log (Nat.card (spectrum ℝ (liftLeft E _))) ≤ _
      rw [liftLeft_spectrum]; exact hl i)
    (DPI.relNat_sum_le r _ hposR (fun i => pinchTilt_posDef (hGX i) (hposS i)))
  have hchannel := DPI.relNat_instrument_le (fun i => Instrument.kraus (B:=B) (E:=E) (C i))
    (Instrument.kraus_complete C hcs) hR hY hposR hposS
  have hupper := relNat_comparison R W.val hR.posSemidef ht hae he W.property.1
  have hlog := Real.log_le_log (Complex.pos_iff.mp hZ.trace_pos).1 hmass
  refine ⟨normalAlt Z hZ hZs, ?_⟩
  change relNat (marginalBE R) (Z.trace.re⁻¹ • Z) + _ ≤ relNat (marginalBE R) W.val + _
  change relNat (∑ i, r i) (Z.trace.re⁻¹ • Z) + _ ≤ _ at hstep
  change ∑ i, relNat (r i) (s i) ≤ relNat R Y at hchannel
  change relNat R Y ≤ _ at hupper
  simp only [hrs, hgain] at hstep
  linarith

end InfoTheory.Solutions.QuantumSquashedEntanglementFaithfulness
end

-- Source: Witness.lean
section
open scoped BigOperators Matrix ComplexOrder
open Matrix Unitary
namespace InfoTheory.Solutions.QuantumSquashedEntanglementFaithfulness

/-- A Hermitian unitary attaining the trace norm, with value +1 on the zero eigenspace. -/
theorem exists_sign_witness {n : ℕ} (ρ σ : DensityMatrix n) :
    ∃ H : Matrix (Fin n) (Fin n) ℂ, H.IsHermitian ∧ H * H = 1 ∧
      (H * (ρ.mat - σ.mat)).trace.re = 2 * traceDistance ρ σ := by
  classical
  let X := ρ.mat - σ.mat
  have hX : X.IsHermitian := ρ.posSemidef.isHermitian.sub σ.posSemidef.isHermitian
  let s (i : Fin n) : ℂ := if 0 ≤ hX.eigenvalues i then 1 else -1
  let U := conjStarAlgAut ℂ _ hX.eigenvectorUnitary
  let D := diagonal s
  have hD : D.IsHermitian := by
    apply isHermitian_diagonal_iff.mpr
    intro i
    dsimp [s]
    split <;> simp [IsSelfAdjoint]
  have hD2 : D * D = 1 := by
    rw [show D = diagonal s from rfl, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext i
    dsimp [s]
    split <;> simp
  refine ⟨U D, ?_, ?_, ?_⟩
  · exact hD.isSelfAdjoint.map U
  · rw [← map_mul, hD2, map_one]
  · change ((U D) * X).trace.re = 2 * traceDistance ρ σ
    conv_lhs => rw [hX.spectral_theorem]
    change ((U D) * U _).trace.re = _
    rw [← map_mul]
    simp only [U, conjStarAlgAut_apply, trace_mul_cycle, coe_star_mul_self, one_mul]
    rw [show D = diagonal s from rfl, diagonal_mul_diagonal, trace_diagonal]
    simp only [traceDistance, dif_pos (show (ρ.mat - σ.mat).IsHermitian from hX), Complex.re_sum]
    have he (i : Fin n) :
        ((s i) * (RCLike.ofReal (hX.eigenvalues i) : ℂ)).re = |hX.eigenvalues i| := by
      dsimp [s]
      split_ifs with h
      · simp [abs_of_nonneg h]
      · simp [abs_of_neg (lt_of_not_ge h)]
    simp only [Function.comp_apply, he]
    ring

end InfoTheory.Solutions.QuantumSquashedEntanglementFaithfulness
end

-- Source: DualWitness.lean
section
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder
open InfoTheory.QuantumFaithfulness Set

namespace InfoTheory.Solutions.QuantumSquashedEntanglementFaithfulness

private noncomputable def hermitianBall (n : ℕ) : Set (QMat n) :=
  Metric.closedBall 0 1 ∩ {H | H.IsHermitian}

private theorem hermitianBall_iff {n : ℕ} {H : QMat n} :
    H ∈ hermitianBall n ↔ H.IsHermitian ∧ Hᴴ * H ≤ 1 := by
  have hnorm : ‖Hᴴ * H‖ ≤ 1 ↔ Hᴴ * H ≤ 1 :=
    CStarAlgebra.norm_le_one_iff_of_nonneg _ (Matrix.posSemidef_conjTranspose_mul_self H).nonneg
  rw [Matrix.l2_opNorm_conjTranspose_mul_self] at hnorm
  change (H ∈ Metric.closedBall 0 1 ∧ H.IsHermitian) ↔ _
  rw [Metric.mem_closedBall, dist_zero_right, ← hnorm]
  constructor
  · rintro ⟨h, hh⟩
    exact ⟨hh, by nlinarith [norm_nonneg H, mul_nonneg (norm_nonneg H) (sub_nonneg.mpr h)]⟩
  · rintro ⟨hh, h⟩
    exact ⟨by nlinarith [sq_nonneg (‖H‖ - 1)], hh⟩

private theorem hermitianBall_convex (n : ℕ) : Convex ℝ (hermitianBall n) := by
  apply (convex_closedBall (0 : QMat n) 1).inter
  intro H hH K hK r s hr hs _
  exact (Matrix.IsHermitian.smul hH (.of_nonneg hr)).add (Matrix.IsHermitian.smul hK (.of_nonneg hs))

private theorem convex_separable (a b : ℕ) : Convex ℝ (separableMatrices a b) := by
  rw [separableMatrices_eq]
  apply (convex_convexHull ℝ _).inter
  rintro A ⟨hA,htA⟩ B ⟨hB,htB⟩ r s hr hs h
  refine ⟨(hA.smul hr).add (hB.smul hs), ?_⟩
  simp [Matrix.trace_smul, htA, htB]
  exact_mod_cast h

private def payoff {n : ℕ} (ρ : DensityMatrix n) (M H : QMat n) : ℝ :=
  (H * (ρ.mat - M)).trace.re

private theorem payoff_left {n : ℕ} (ρ : DensityMatrix n) (M N H : QMat n)
    (r s : ℝ) (hrs : r+s=1) : payoff ρ (r • M + s • N) H =
      r * payoff ρ M H + s * payoff ρ N H := by
  have hsplit : ρ.mat - (r • M + s • N) = r • (ρ.mat-M) + s • (ρ.mat-N) := by
    rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hrs, one_smul]
  simp [payoff, hsplit, Matrix.mul_add, mul_smul_comm, Matrix.trace_smul]

private theorem payoff_right {n : ℕ} (ρ : DensityMatrix n) (M H K : QMat n) (r s : ℝ) :
    payoff ρ M (r • H + s • K) = r * payoff ρ M H + s * payoff ρ M K := by
  simp [payoff, Matrix.add_mul, smul_mul_assoc, Matrix.trace_smul]

/-- A single Hermitian contraction separates the state from every separable matrix
by at least its minimum trace norm distance. -/
theorem exists_uniform_separating_witness {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (ρ : DensityMatrix (a*b)) :
    ∃ σ : DensityMatrix (a*b), @IsSeparable a b σ ∧
      (∀ τ : DensityMatrix (a*b), @IsSeparable a b τ → traceDistance ρ σ ≤ traceDistance ρ τ) ∧
      ∃ H : QMat (a*b), H.IsHermitian ∧ Hᴴ * H ≤ 1 ∧
        ∀ τ : DensityMatrix (a*b), @IsSeparable a b τ →
          2 * traceDistance ρ σ ≤ (H * (ρ.mat - τ.mat)).trace.re := by
  let X := separableMatrices a b
  let Y := hermitianBall (a*b)
  have hX : Convex ℝ X := convex_separable a b
  have hY : Convex ℝ Y := hermitianBall_convex _
  have hL H (_ : H ∈ Y) : LowerSemicontinuousOn (fun M ↦ payoff ρ M H) X := by
    apply ContinuousOn.lowerSemicontinuousOn
    exact (Complex.continuous_re.comp <|
      (continuous_const.mul (continuous_const.sub continuous_id)).matrix_trace).continuousOn
  have hLc H (_ : H ∈ Y) : QuasiconvexOn ℝ X (fun M ↦ payoff ρ M H) := by
    apply ConvexOn.quasiconvexOn
    refine ⟨hX, fun M _ N _ r s _ _ hrs ↦ ?_⟩
    exact (payoff_left ρ M N H r s hrs).le
  have hR M (_ : M ∈ X) : UpperSemicontinuousOn (fun H ↦ payoff ρ M H) Y := by
    apply ContinuousOn.upperSemicontinuousOn
    exact (Complex.continuous_re.comp <| (continuous_id.mul continuous_const).matrix_trace).continuousOn
  have hRc M (_ : M ∈ X) : QuasiconcaveOn ℝ Y (fun H ↦ payoff ρ M H) := by
    apply ConcaveOn.quasiconcaveOn
    refine ⟨hY, fun H _ K _ r s _ _ _ ↦ ?_⟩
    exact (payoff_right ρ M H K r s).ge
  have hnY : Y.Nonempty := ⟨0, by
    apply hermitianBall_iff.mpr
    simp [Matrix.isHermitian_zero]⟩
  have hcY : IsCompact Y :=
    (isCompact_closedBall (0 : QMat (a*b)) 1).inter_right (isClosed_eq (by fun_prop) continuous_id)
  obtain ⟨_, ⟨ω,hω,rfl⟩, H, hH, saddle⟩ :=
    Sion.exists_isSaddlePointOn (f := payoff ρ) (separableMatrices_nonempty ha hb) hX
      (isCompact_separableMatrices a b) hL hLc hY hnY hcY hR hRc
  obtain ⟨σ, hσ, hmin⟩ := exists_traceDistance_minimizer ha hb ρ
  obtain ⟨K, hK, hKK, hval⟩ := exists_sign_witness ρ ω
  have hkY : K ∈ Y := hermitianBall_iff.mpr ⟨hK, by rw [hK.eq, hKK]⟩
  obtain ⟨hHH, hbound⟩ := hermitianBall_iff.mp hH
  refine ⟨σ, hσ, hmin, H, hHH, hbound, fun τ hτ ↦ ?_⟩
  calc
    2 * traceDistance ρ σ ≤ 2 * traceDistance ρ ω := by linarith [hmin ω hω]
    _ = payoff ρ ω.mat K := hval.symm
    _ ≤ payoff ρ τ.mat H := saddle τ.mat ⟨τ, hτ, rfl⟩ K hkY

end InfoTheory.Solutions.QuantumSquashedEntanglementFaithfulness
end

-- Source: Readout.lean
section
/-! Spectral readout of a finite one-way measurement in the catalogue index convention. -/

open scoped BigOperators Matrix ComplexOrder Kronecker MatrixOrder
open Matrix

namespace InfoTheory.Solutions.QuantumSquashedEntanglementFaithfulness.Readout

variable {d a b : ℕ}

noncomputable def spectralEffect {B : Matrix (Fin b) (Fin b) ℂ}
    (h : B.IsHermitian) (j : Fin b) : Matrix (Fin b) (Fin b) ℂ :=
  Unitary.conjStarAlgAut ℂ _ h.eigenvectorUnitary (single j j 1)

theorem spectralEffect_psd {B : Matrix (Fin b) (Fin b) ℂ} (h : B.IsHermitian) (j : Fin b) :
    (spectralEffect h j).PosSemidef := by
  have hd : (single j j (1 : ℂ)).PosSemidef := by
    rw [← diagonal_single, posSemidef_diagonal_iff]
    intro k
    by_cases hk : k = j <;> simp [hk]
  exact hd.mul_mul_conjTranspose_same _

theorem spectralMoment {B : Matrix (Fin b) (Fin b) ℂ}
    (h : B.IsHermitian) (k : ℕ) :
    (∑ j, ((h.eigenvalues j : ℂ) ^ k) • spectralEffect h j) = B ^ k := by
  have hs (c : Fin b → ℂ) :
      (∑ j, c j • spectralEffect h j) =
        Unitary.conjStarAlgAut ℂ _ h.eigenvectorUnitary (diagonal c) := by
    simp_rw [spectralEffect, ← map_smul, ← map_sum, Matrix.smul_single, smul_eq_mul, mul_one,
      Matrix.sum_single_eq_diagonal]
  rw [hs]
  conv_rhs => rw [h.spectral_theorem, ← map_pow, Matrix.diagonal_pow]
  rfl

theorem kron_psd {A : Matrix (Fin a) (Fin a) ℂ} {B : Matrix (Fin b) (Fin b) ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : (kronMat A B).PosSemidef :=
  (hA.kronecker hB).submatrix finProdFinEquiv.symm

theorem expectation_nonneg (ρ : DensityMatrix d) {E : Matrix (Fin d) (Fin d) ℂ}
    (hE : E.PosSemidef) : 0 ≤ (ρ.mat * E).trace.re := by
  obtain ⟨S, hS⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hE.nonneg
  rw [hS, ← Matrix.mul_assoc, Matrix.trace_mul_cycle]
  exact (Complex.nonneg_iff.mp (ρ.posSemidef.mul_mul_conjTranspose_same S).trace_nonneg).1

variable {ι : Type*} [Fintype ι]

/-- Alice measures the effects and sends her outcome to Bob,
who measures the indicated Hermitian observable. -/
structure Protocol (ι : Type*) [Fintype ι] (a b : ℕ) where
  alice : ι → Matrix (Fin a) (Fin a) ℂ
  alice_pos : ∀ i, (alice i).PosSemidef
  alice_sum : ∑ i, alice i = 1
  bob : ι → Matrix (Fin b) (Fin b) ℂ
  bob_herm : ∀ i, (bob i).IsHermitian

namespace Protocol

variable (P : Protocol ι a b)

noncomputable def effect (x : ι × Fin b) : Matrix (Fin (a*b)) (Fin (a*b)) ℂ :=
  kronMat (P.alice x.1) (spectralEffect (P.bob_herm x.1) x.2)

noncomputable def score (x : ι × Fin b) : ℝ :=
  (P.bob_herm x.1).eigenvalues x.2

theorem effect_psd (x : ι × Fin b) : (P.effect x).PosSemidef :=
  kron_psd (P.alice_pos x.1) (spectralEffect_psd _ _)

theorem operatorMoment (k : ℕ) :
    ∑ x, ((P.score x : ℂ)^k) • P.effect x =
      ∑ i, kronMat (P.alice i) ((P.bob i)^k) := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [← spectralMoment (P.bob_herm i) k]
  ext u v
  simp only [effect, score, kronMat, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem effects_sum : ∑ x, P.effect x = 1 := by
  have h := P.operatorMoment 0
  simp only [pow_zero, one_smul] at h
  rw [h]
  have hleft : (∑ i, kronMat (P.alice i) (1 : Matrix (Fin b) (Fin b) ℂ)) =
      kronMat (∑ i, P.alice i) (1 : Matrix (Fin b) (Fin b) ℂ) := by
    ext u v
    simp [kronMat, Matrix.sum_apply, Finset.sum_mul]
  rw [hleft, P.alice_sum]
  change (((1 : Matrix (Fin a) (Fin a) ℂ) ⊗ₖ (1 : Matrix (Fin b) (Fin b) ℂ)).submatrix
    finProdFinEquiv.symm finProdFinEquiv.symm) = _
  simp

noncomputable def distribution (ρ : DensityMatrix (a*b)) : ProbDist (ι × Fin b) where
  pmf := fun x => (ρ.mat * P.effect x).trace.re
  nonneg := fun x => expectation_nonneg ρ (P.effect_psd x)
  sum_one := by
    rw [← Complex.re_sum, ← Matrix.trace_sum, ← Finset.mul_sum, P.effects_sum, mul_one,
      ρ.trace_one, Complex.one_re]

theorem moment (ρ : DensityMatrix (a*b)) (k : ℕ) :
    (∑ x, (P.distribution ρ).pmf x * P.score x ^ k) =
      (ρ.mat * ∑ i, kronMat (P.alice i) ((P.bob i)^k)).trace.re := by
  rw [← P.operatorMoment, Finset.mul_sum, Matrix.trace_sum, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro x _
  simp [distribution, Matrix.trace_smul, ← Complex.ofReal_pow, mul_comm]

theorem mean_gap (ρ σ : DensityMatrix (a*b)) {H : Matrix (Fin (a*b)) (Fin (a*b)) ℂ}
    (hmean : ∑ i, kronMat (P.alice i) (P.bob i) = H) :
    (∑ x, (P.distribution ρ).pmf x * P.score x) -
      (∑ x, (P.distribution σ).pmf x * P.score x) = ((ρ.mat - σ.mat) * H).trace.re := by
  have hρ := P.moment ρ 1
  have hσ := P.moment σ 1
  simp only [pow_one, hmean] at hρ hσ
  rw [hρ, hσ, sub_mul, Matrix.trace_sub, Complex.sub_re]

theorem moment_le (ρ : DensityMatrix (a*b)) (k : ℕ) {C : ℝ}
    (h : ∑ i, kronMat (P.alice i) ((P.bob i)^k) ≤
      (C : ℂ) • (1 : Matrix (Fin (a*b)) (Fin (a*b)) ℂ)) :
    (∑ x, (P.distribution ρ).pmf x * P.score x ^ k) ≤ C := by
  have ht := expectation_nonneg ρ (Matrix.le_iff.mp h)
  rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re, Matrix.mul_smul, mul_one,
    Matrix.trace_smul, ρ.trace_one, smul_eq_mul, mul_one, Complex.ofReal_re] at ht
  rw [P.moment]
  linarith

end Protocol
end InfoTheory.Solutions.QuantumSquashedEntanglementFaithfulness.Readout
end

-- Source: ReadoutBlocks.lean
section
/-! Coordinate rows for the catalogue's Alice-major, Bob-minor convention. -/

open scoped Matrix BigOperators
open Matrix

namespace InfoTheory.Solutions.QuantumSquashedEntanglementFaithfulness.Readout

def blockRow (a b : ℕ) (i : Fin a) : Matrix (Fin b) (Fin (a*b)) ℂ :=
  Matrix.of fun j u => if u = finProdFinEquiv (i,j) then 1 else 0

private def pair {a b : ℕ} (i : Fin a) (j : Fin b) : Fin (a*b) := finProdFinEquiv (i,j)

private theorem blockRow_apply {a b : ℕ} (i : Fin a) (j : Fin b) (i' : Fin a) (j' : Fin b) :
    blockRow a b i j (pair i' j') = if i' = i ∧ j' = j then 1 else 0 := by
  simp [blockRow, pair, Prod.ext_iff]

private theorem embed_apply {a b : ℕ} (X : Matrix (Fin b) (Fin b) ℂ)
    (i j u v : Fin a) (r s : Fin b) :
    ((blockRow a b i)ᴴ * X * blockRow a b j) (pair u r) (pair v s) =
      if u = i ∧ v = j then X r s else 0 := by
  by_cases h : u = i <;> by_cases h' : v = j <;>
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, blockRow_apply, h, h',
      mul_ite, ite_mul]

theorem blockRow_resolution (a b : ℕ) : ∑ i, (blockRow a b i)ᴴ * blockRow a b i = 1 := by
  ext u v
  obtain ⟨⟨i,r⟩, rfl⟩ := finProdFinEquiv.surjective u
  obtain ⟨⟨j,s⟩, rfl⟩ := finProdFinEquiv.surjective v
  have he (k : Fin a) := embed_apply (1 : Matrix (Fin b) (Fin b) ℂ) k k i j r s
  simp only [Matrix.mul_one] at he
  change (∑ k, (blockRow a b k)ᴴ * blockRow a b k) (pair i r) (pair j s) = _
  rw [Matrix.sum_apply]
  simp_rw [he]
  rw [Finset.sum_eq_single i]
  · by_cases hij : i = j <;> simp_all [Matrix.one_apply, Prod.ext_iff, eq_comm]
  · intro k _ hk
    simp [Ne.symm hk]
  · simp

theorem blockRow_orth (a b : ℕ) (i : Fin a) : blockRow a b i * (blockRow a b i)ᴴ = 1 := by
  ext r s
  rw [Matrix.mul_apply, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  change (∑ u : Fin a, ∑ v : Fin b, blockRow a b i r (pair u v) *
    star (blockRow a b i s (pair u v))) = _
  simp [blockRow_apply, Matrix.one_apply, ite_and, ite_mul, Finset.sum_ite_irrel]

theorem rankLift_sum_eq_kron {a b : ℕ} (z : Fin a → ℂ) (X : Matrix (Fin b) (Fin b) ℂ) :
    (∑ i, ∑ j, (z i * star (z j)) • ((blockRow a b i)ᴴ * X * blockRow a b j)) =
      kronMat (Matrix.vecMulVec z (star z)) X := by
  ext u v
  obtain ⟨⟨i,r⟩, rfl⟩ := finProdFinEquiv.surjective u
  obtain ⟨⟨j,s⟩, rfl⟩ := finProdFinEquiv.surjective v
  change (∑ k, ∑ l, (z k * star (z l)) • ((blockRow a b k)ᴴ * X * blockRow a b l))
    (pair i r) (pair j s) =
    (Matrix.vecMulVec z (star z) (finProdFinEquiv.symm (pair i r)).1
      (finProdFinEquiv.symm (pair j s)).1 *
      X (finProdFinEquiv.symm (pair i r)).2 (finProdFinEquiv.symm (pair j s)).2)
  simp only [Matrix.sum_apply, Matrix.smul_apply, embed_apply, smul_eq_mul]
  simp [pair, Matrix.vecMulVec_apply, ite_and, mul_ite, Finset.sum_ite_irrel]

end InfoTheory.Solutions.QuantumSquashedEntanglementFaithfulness.Readout
end

-- Source: MomentQuadrature.lean
section
/-! A finite positive quadrature for the complex Gaussian moments through bidegree (3,3).
The coordinates have squared radii 0, 1, 4 and fourth-root phases. No approximation
of a continuous-outcome measurement is needed for the first two score moments. -/

open scoped BigOperators Matrix
open ComplexConjugate

namespace InfoTheory.Squashed.FiniteGaussian

abbrev Atom := Fin 3 × Fin 4

def radius : Fin 3 → ℂ := ![0, 1, 2]

def phase : Fin 4 → ℂ := ![1, Complex.I, -1, -Complex.I]

noncomputable def mass (a : Atom) : ℝ := (![1/4, 2/3, 1/12] : Fin 3 → ℝ) a.1 / 4

def z (a : Atom) : ℂ := radius a.1 * phase a.2

lemma mass_nonneg (a : Atom) : 0 ≤ mass a := by
  obtain ⟨i,j⟩ := a
  fin_cases i <;> norm_num [mass, Matrix.cons_val_zero, Matrix.cons_val_succ]

lemma one_coordinate (p q : ℕ) (hp : p ≤ 3) (hq : q ≤ 3) :
    ∑ a : Atom, (mass a : ℂ) * (z a)^p * (conj (z a))^q =
      if p = q then (p.factorial : ℂ) else 0 := by
  interval_cases p <;> interval_cases q <;>
    norm_num [Fintype.sum_prod_type, Fin.sum_univ_succ, phase, radius, z, mass,
      Nat.factorial, map_mul, mul_pow, Complex.I_sq, pow_succ, Complex.ext_iff,
      Complex.mul_re, Complex.mul_im]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def weight (v : ι → Atom) : ℝ := ∏ i, mass (v i)

lemma weight_nonneg (v : ι → Atom) : 0 ≤ weight v :=
  Finset.prod_nonneg fun i _ => mass_nonneg (v i)

lemma mixed_moment (p q : ι → ℕ) (hp : ∀ i, p i ≤ 3) (hq : ∀ i, q i ≤ 3) :
    ∑ v : ι → Atom, (weight v : ℂ) * ∏ i, (z (v i))^(p i) * (conj (z (v i)))^(q i) =
    ∏ i, (if p i = q i then ((p i).factorial : ℂ) else 0) := by
  simp only [weight, Complex.ofReal_prod, ← Finset.prod_mul_distrib]
  calc
    _ = ∏ i, ∑ a : Atom, (mass a : ℂ) * ((z a)^(p i) * (conj (z a))^(q i)) :=
      (Fintype.prod_sum _).symm
    _ = _ := by simp_rw [← mul_assoc, one_coordinate _ _ (hp _) (hq _)]

lemma sum_weight : ∑ v : ι → Atom, weight v = 1 := by
  have h := mixed_moment (ι := ι) (fun _ => 0) (fun _ => 0) (by simp) (by simp)
  simpa using congrArg Complex.re h

end InfoTheory.Squashed.FiniteGaussian
end

-- Source: MomentWick.lean
section
open scoped BigOperators
open ComplexConjugate

namespace InfoTheory.Squashed.FiniteGaussian

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private def bundle_MomentWick_kernel (s t : List ι) : ℂ :=
  ∏ j, if s.count j = t.count j then ((s.count j).factorial : ℂ) else 0

private theorem list_prod_counts (s : List ι) (f : ι → ℂ) :
    (s.map f).prod = ∏ i, (f i)^(s.count i) := by
  induction s with
  | nil => simp
  | cons a s ih =>
    simp only [List.map_cons, List.prod_cons, ih]
    have h (i : ι) : f i ^ ((a :: s).count i) =
        (if a = i then f i else 1) * f i ^ s.count i := by
      by_cases hi : a = i
      · subst i; simp [pow_succ']
      · simp [hi]
    simp only [h, Finset.prod_mul_distrib, Fintype.prod_ite_eq]

private lemma moment_eq_kernel (s t : List ι) (hs : s.length ≤ 3) (ht : t.length ≤ 3) :
    ∑ v : ι → Atom, (weight v : ℂ) * (s.map (fun i => z (v i))).prod *
      (t.map (fun i => conj (z (v i)))).prod = bundle_MomentWick_kernel s t := by
  simp only [list_prod_counts, mul_assoc, ← Finset.prod_mul_distrib]
  exact mixed_moment _ _ (fun i => (List.count_le_length ..).trans hs)
    (fun i => (List.count_le_length ..).trans ht)

private lemma kernel_step (i : ι) (s t : List ι) :
    bundle_MomentWick_kernel (i::s) t = (t.count i : ℂ) * bundle_MomentWick_kernel s (t.erase i) := by
  let A := fun j => if (i :: s).count j = t.count j then (((i::s).count j).factorial : ℂ) else 0
  let B := fun j => if s.count j = (t.erase i).count j then ((s.count j).factorial : ℂ) else 0
  change ∏ j, A j = _ * ∏ j, B j
  rw [← Finset.mul_prod_erase _ A (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ B (Finset.mem_univ i), ← mul_assoc]
  congr 1
  · simp only [A,B,List.count_cons_self,List.count_erase_self]
    rcases n : t.count i with _ | k
    · simp
    · by_cases h : s.count i = k <;> simp [h, Nat.factorial_succ]
  · apply Finset.prod_congr rfl
    intro j hj
    have h := Finset.ne_of_mem_erase hj
    simp [A,B,h,h.symm]

private lemma kernel_nil : bundle_MomentWick_kernel ([] : List ι) [] = 1 := by simp [bundle_MomentWick_kernel]

def delta (a b : ι) : ℂ := if a = b then 1 else 0

private lemma kernel_one (i a : ι) : bundle_MomentWick_kernel [i] [a] = delta i a := by
  rw [kernel_step]
  by_cases h : i = a <;> simp [delta, h, Ne.symm, kernel_nil]

private lemma kernel_two_head (i : ι) (s : List ι) (a b : ι) :
    bundle_MomentWick_kernel (i::s) [a,b] = delta i a * bundle_MomentWick_kernel s [b] + delta i b * bundle_MomentWick_kernel s [a] := by
  rw [kernel_step]
  by_cases ha : a = i <;> by_cases hb : b = i <;>
    subst_vars <;> simp_all [delta, Ne.symm] <;> ring

private lemma kernel_swap (s : List ι) (a b : ι) : bundle_MomentWick_kernel s [a,b] = bundle_MomentWick_kernel s [b,a] := by
  unfold bundle_MomentWick_kernel
  apply Finset.prod_congr rfl
  intro j _
  simp [List.count_cons, add_comm]

private lemma kernel_three_head (i : ι) (s : List ι) (a b c : ι) :
    bundle_MomentWick_kernel (i::s) [a,b,c] =
      delta i a * bundle_MomentWick_kernel s [b,c] + delta i b * bundle_MomentWick_kernel s [a,c] + delta i c * bundle_MomentWick_kernel s [a,b] := by
  rw [kernel_step]
  by_cases ha : a = i <;> by_cases hb : b = i <;> by_cases hc : c = i <;>
    subst_vars <;> simp_all [delta, Ne.symm, kernel_swap] <;> ring



lemma delta_comm (a b : ι) : delta a b = delta b a := by simp [delta, eq_comm]

def coord (v : ι → Atom) (i : ι) : ℂ := z (v i)

noncomputable def avg (f : (ι → Atom) → ℂ) := ∑ v, (weight v : ℂ) * f v

lemma avg_sub (f g : (ι → Atom) → ℂ) : avg (fun v => f v - g v) = avg f - avg g := by
  simp [avg, mul_sub, Finset.sum_sub_distrib]

lemma avg_mul_const (f : (ι → Atom) → ℂ) (c : ℂ) :
    avg (fun v => f v * c) = avg f * c := by
  simp only [avg, Finset.sum_mul, mul_assoc]

lemma wick_two (a b : ι) :
    avg (fun v => coord v a * conj (coord v b)) = delta a b := by
  simpa [avg,coord,mul_assoc,kernel_one] using (moment_eq_kernel [a] [b] (by simp) (by simp))

lemma wick_four (a j b i : ι) :
    avg (fun v => coord v a * coord v j * (conj (coord v b) * conj (coord v i))) =
      delta a b * delta j i + delta a i * delta j b := by
  simpa [avg,coord,mul_assoc,kernel_two_head,kernel_one] using
    (moment_eq_kernel [a,j] [b,i] (by simp) (by simp))

lemma wick_six (a j l b i k : ι) :
    avg (fun v => coord v a * coord v j * coord v l *
      (conj (coord v b) * conj (coord v i) * conj (coord v k))) =
      delta a b * (delta j i * delta l k + delta j k * delta l i) +
      delta a i * (delta j b * delta l k + delta j k * delta l b) +
      delta a k * (delta j b * delta l i + delta j i * delta l b) := by
  simpa [avg,coord,mul_assoc,kernel_three_head,kernel_two_head,kernel_one] using
    (moment_eq_kernel [a,j,l] [b,i,k] (by simp) (by simp))

def entry (v : ι → Atom) (a b : ι) : ℂ := coord v a * conj (coord v b)

def center (v : ι → Atom) (i j : ι) : ℂ := conj (coord v i) * coord v j - delta i j

lemma first_score (a b i j : ι) :
    avg (fun v => entry v a b * center v i j) = delta a i * delta j b := by
  have e (v : ι → Atom) : entry v a b * center v i j =
      coord v a * coord v j * (conj (coord v b) * conj (coord v i)) -
      coord v a * conj (coord v b) * delta i j := by unfold entry center; ring
  simp_rw [e]
  rw [avg_sub, avg_mul_const, wick_four, wick_two, delta_comm i j]
  ring

lemma second_score (a b i j k l : ι) :
    avg (fun v => entry v a b * center v i j * center v k l) =
      delta a b * delta j k * delta l i +
      delta a i * delta j k * delta l b + delta a k * delta j b * delta l i := by
  have e (v : ι → Atom) : entry v a b * center v i j * center v k l =
      coord v a * coord v j * coord v l *
        (conj (coord v b) * conj (coord v i) * conj (coord v k)) -
      (coord v a * coord v j * (conj (coord v b) * conj (coord v i))) * delta k l -
      ((coord v a * coord v l * (conj (coord v b) * conj (coord v k))) * delta i j -
          (coord v a * conj (coord v b)) * (delta i j * delta k l)) := by unfold center entry; ring
  simp_rw [e]
  simp only [avg_sub, avg_mul_const, wick_six, wick_four, wick_two]
  rw [delta_comm i j, delta_comm k l]
  ring

end InfoTheory.Squashed.FiniteGaussian
end

-- Source: OperatorMoment.lean
section
/-! Bounds for the three operator terms in the centered complex Gaussian sixth moment.
The score is normalized for complex coordinates of variance one. -/

open scoped BigOperators Matrix ComplexOrder MatrixOrder

namespace InfoTheory.Solutions.QuantumSquashedEntanglementFaithfulness.Gaussian

variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
variable [DecidableEq α] [DecidableEq β] [DecidableEq γ]

/-- Congruence by an arbitrary rectangular matrix preserves Loewner order. -/
private theorem congr_le {A B : Matrix β β ℂ} (h : A ≤ B) (E : Matrix β γ ℂ) :
    Eᴴ * A * E ≤ Eᴴ * B * E := by
  rw [Matrix.le_iff] at *
  simpa only [Matrix.mul_sub, Matrix.sub_mul] using h.conjTranspose_mul_mul_same E

/-- Swapping two indices inside a Gram sum is bounded above by its unswapped Gram sum. -/
theorem swapGram_le (L : α → α → Matrix β γ ℂ) :
    ∑ i, ∑ j, (L i j)ᴴ * L j i ≤ ∑ i, ∑ j, (L i j)ᴴ * L i j := by
  classical
  let D := ∑ i, ∑ j, (L i j)ᴴ * L i j
  let C := ∑ i, ∑ j, (L i j)ᴴ * L j i
  have hn : 0 ≤ ∑ i, ∑ j, (L i j - L j i)ᴴ * (L i j - L j i) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      (Matrix.posSemidef_conjTranspose_mul_self _).nonneg
  have hd : ∑ i, ∑ j, (L j i)ᴴ * L j i = D := Finset.sum_comm
  have hc : ∑ i, ∑ j, (L j i)ᴴ * L i j = C := Finset.sum_comm
  simp only [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub,
    Finset.sum_sub_distrib, hc, hd] at hn
  change 0 ≤ D - C - (C - D) at hn
  have hps := (Matrix.nonneg_iff_posSemidef.mp hn).smul (show (0 : ℝ) ≤ 1 / 2 by norm_num)
  rw [Matrix.le_iff]
  convert hps using 1
  change D - C = (1 / 2 : ℝ) • (D - C - (C - D))
  module

variable (E : α → Matrix β γ ℂ) (H : Matrix γ γ ℂ)

/-- The (i,j) Bob block in a resolution of Alice's identity by row projections. -/
def block (i j : α) : Matrix β β ℂ := E i * H * (E j)ᴴ

private theorem block_column (resolution : ∑ i, (E i)ᴴ * E i = 1)
    (orth : ∀ i, E i * (E i)ᴴ = 1) (contract : Hᴴ * H ≤ 1) (k : α) :
    ∑ j, (block E H j k)ᴴ * block E H j k ≤ 1 := by
  calc
    _ = E k * (Hᴴ * (∑ j, (E j)ᴴ * E j) * H) * (E k)ᴴ := by
      simp only [Matrix.sum_mul, Matrix.mul_sum, block, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    _ ≤ 1 := by
      simpa [resolution, orth] using congr_le contract (E k)ᴴ

private def bundle_OperatorMoment_row (i j k : α) : Matrix β γ ℂ := block E H j k * E i

/-- The diagonal Wick term at a fixed column is bounded by the identity. -/
private theorem diag_le (resolution : ∑ i, (E i)ᴴ * E i = 1)
    (orth : ∀ i, E i * (E i)ᴴ = 1) (contract : Hᴴ * H ≤ 1) (k : α) :
    ∑ i, ∑ j, (bundle_OperatorMoment_row E H i j k)ᴴ * bundle_OperatorMoment_row E H i j k ≤ 1 := by
  calc
    _ = ∑ i, (E i)ᴴ * (∑ j, (block E H j k)ᴴ * block E H j k) * E i := by
      simp only [Matrix.sum_mul, Matrix.mul_sum, bundle_OperatorMoment_row, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ ≤ ∑ i, (E i)ᴴ * E i := Finset.sum_le_sum fun i _ => by
      simpa using congr_le (block_column E H resolution orth contract k) (E i)
    _ = _ := resolution

/-- The diagonal surviving Wick term plus the crossed term costs at most two
units of the identity per Alice column. The third surviving term costs one unit. -/
theorem wick_operator_bound (resolution : ∑ i, (E i)ᴴ * E i = 1)
    (orth : ∀ i, E i * (E i)ᴴ = 1) (contract : Hᴴ * H ≤ 1) :
    (∑ k, ∑ i, ∑ j, (block E H j k * E i)ᴴ * (block E H j k * E i)) +
    (∑ k, ∑ i, ∑ j, (block E H j k * E i)ᴴ * (block E H i k * E j)) + Hᴴ * H ≤
    (2 * Fintype.card α + 1) • (1 : Matrix γ γ ℂ) := by
  let D := ∑ k, ∑ i, ∑ j, (bundle_OperatorMoment_row E H i j k)ᴴ * bundle_OperatorMoment_row E H i j k
  let C := ∑ k, ∑ i, ∑ j, (bundle_OperatorMoment_row E H i j k)ᴴ * bundle_OperatorMoment_row E H j i k
  change D + C + Hᴴ * H ≤ _
  have hC : C ≤ D := Finset.sum_le_sum fun k _ => swapGram_le fun i j => bundle_OperatorMoment_row E H i j k
  have hD : D ≤ Fintype.card α • (1 : Matrix γ γ ℂ) := by
    simpa only [Finset.sum_const, Finset.card_univ, D] using
      (Finset.sum_le_sum (s := Finset.univ) fun k _ => diag_le E H resolution orth contract k)
  calc
    _ ≤ (Fintype.card α • (1 : Matrix γ γ ℂ)) + Fintype.card α • 1 + 1 :=
      add_le_add (add_le_add hD (hC.trans hD)) contract
    _ = _ := by simp [two_mul]

/-- Alice Kronecker delta, in the coefficient field. -/
def delta (i j : α) : ℂ := if i = j then 1 else 0

/- Applying Wick's three centered pairings to a noncommutative matrix word
requires only complex linearity in its scalar coefficient. -/
private theorem contract_delta
    (F : α → α → α → α → α → α → Matrix γ γ ℂ) :
    (∑ a, ∑ b, ∑ i, ∑ j, ∑ k, ∑ l,
      (delta a b * delta j k * delta l i + delta a i * delta j k * delta l b +
        delta a k * delta j b * delta l i) • F a b i j k l) =
    (∑ a, ∑ i, ∑ j, F a a i j j i) +
    (∑ a, ∑ b, ∑ j, F a b a j j b) +
    (∑ a, ∑ b, ∑ i, F a b i b a i) := by
  classical
  simp only [add_smul, Finset.sum_add_distrib]
  congr 2
  all_goals
    simp [delta, mul_ite, ite_smul, Finset.sum_ite_irrel, Finset.sum_ite_eq, eq_comm]

variable {Ω : Type*} [Fintype Ω]

/-- Matrix-valued finite expectation with quadrature weights. -/
def mean (w : Ω → ℂ) (X : Ω → Matrix γ γ ℂ) := ∑ ω, w ω • X ω

private theorem mean_sum (w : Ω → ℂ) (X : Ω → α → Matrix γ γ ℂ) :
    mean w (fun ω => ∑ i, X ω i) = ∑ i, mean w (fun ω => X ω i) := by
  simp only [mean, Finset.smul_sum]
  exact Finset.sum_comm

private theorem mean_smul (w f : Ω → ℂ) (X : Matrix γ γ ℂ) :
    mean w (fun ω => f ω • X) = (∑ ω, w ω * f ω) • X := by
  simp only [mean, smul_smul, Finset.sum_smul]

/-- Matrix word in the centered conditional observable. -/
def embed (a b : α) (X : Matrix β β ℂ) : Matrix γ γ ℂ := (E a)ᴴ * X * E b

def score (c : α → α → ℂ) : Matrix β β ℂ := ∑ i, ∑ j, c i j • block E H i j

/-- Lift Bob's observable against an Alice rank-one outcome. -/
def rankLift (z : α → ℂ) (X : Matrix β β ℂ) : Matrix γ γ ℂ :=
  ∑ a, ∑ b, (z a * star (z b)) • embed E a b X

theorem mean_second_expand (w : Ω → ℂ) (z : Ω → α → ℂ) (c : Ω → α → α → ℂ)
    (wick : ∀ a b i j k l, (∑ ω, w ω *
      ((z ω a * star (z ω b)) * (c ω i j * c ω k l))) =
      delta a b * delta j k * delta l i + delta a i * delta j k * delta l b +
        delta a k * delta j b * delta l i) :
    mean w (fun ω => rankLift E (z ω) (score E H (c ω) * score E H (c ω))) =
      (∑ a, ∑ i, ∑ j, embed E a a (block E H i j * block E H j i)) +
      (∑ a, ∑ b, ∑ j, embed E a b (block E H a j * block E H j b)) +
      (∑ a, ∑ b, ∑ i, embed E a b (block E H i b * block E H a i)) := by
  simp only [score, Matrix.sum_mul, Matrix.smul_mul]
  simp only [rankLift, embed, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul,
    Matrix.smul_mul, Finset.smul_sum, smul_smul, mean_sum, mean_smul, wick]
  exact contract_delta (fun a b i j k l => (E a)ᴴ * (block E H i j * block E H k l) * E b)

/-- Recover the original observable from its centered fourth moment. -/
theorem mean_first (w : Ω → ℂ) (z : Ω → α → ℂ) (c : Ω → α → α → ℂ)
    (wick : ∀ a b i j, (∑ ω, w ω * ((z ω a * star (z ω b)) * c ω i j)) =
      delta a i * delta j b)
    (resolve : ∑ i, (E i)ᴴ * E i = 1) :
    mean w (fun ω => rankLift E (z ω) (score E H (c ω))) = H := by
  simp only [rankLift, embed, score, Matrix.sum_mul, Matrix.mul_sum,
    Matrix.smul_mul, Matrix.mul_smul, Finset.smul_sum, smul_smul, mean_sum, mean_smul, wick]
  simp only [delta, mul_ite, mul_one, mul_zero, ite_smul, one_smul, zero_smul,
    Finset.sum_ite_eq, Finset.sum_ite_eq', ite_true, Finset.mem_univ]
  calc
    _ = (∑ a, (E a)ᴴ * E a) * (H * (∑ b, (E b)ᴴ * E b)) := by
      simp only [block, Matrix.sum_mul, Matrix.mul_sum, Matrix.mul_assoc]
      exact Finset.sum_comm
    _ = _ := by simp [resolve]

private theorem block_adjoint (hH : H.IsHermitian) (a b : α) :
    (block E H a b)ᴴ = block E H b a := by
  simp [block, Matrix.conjTranspose_mul, hH.eq, Matrix.mul_assoc]

private theorem diag_pairing (hH : H.IsHermitian) :
    (∑ a, ∑ i, ∑ j, embed E a a (block E H i j * block E H j i)) =
    ∑ i, ∑ a, ∑ j, (block E H j i * E a)ᴴ * (block E H j i * E a) := by
  rw [Finset.sum_comm]
  simp only [embed, Matrix.conjTranspose_mul, block_adjoint E H hH, Matrix.mul_assoc]

private theorem cross_pairing (hH : H.IsHermitian) :
    (∑ a, ∑ b, ∑ i, embed E a b (block E H i b * block E H a i)) =
    ∑ i, ∑ a, ∑ b, (block E H b i * E a)ᴴ * (block E H a i * E b) := by
  simp only [embed, Matrix.conjTranspose_mul, block_adjoint E H hH, Matrix.mul_assoc]
  conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
  exact Finset.sum_comm

private theorem direct_pairing (resolve : ∑ i, (E i)ᴴ * E i = 1) :
    (∑ a, ∑ b, ∑ j, embed E a b (block E H a j * block E H j b)) = H * H := by
  calc
    _ = ∑ a, ∑ b, (E a)ᴴ * E a * H * (∑ j, (E j)ᴴ * E j) * H * (E b)ᴴ * E b := by
      simp only [embed, block, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc]
    _ = ∑ a, ∑ b, ((E a)ᴴ * E a) * (H * H) * ((E b)ᴴ * E b) := by
      simp only [resolve, Matrix.mul_one, Matrix.mul_assoc]
    _ = (∑ a, (E a)ᴴ * E a) * ((H * H) * (∑ b, (E b)ᴴ * E b)) := by
      simp only [Matrix.sum_mul, Matrix.mul_sum, Matrix.mul_assoc]
      exact Finset.sum_comm
    _ = _ := by simp [resolve]

/-- A normalized finite Gaussian quadrature with the centered scalar sixth
moment estimates every Hermitian contraction with second moment at most 2d+1. -/
theorem mean_second_le (w : Ω → ℂ) (z : Ω → α → ℂ) (c : Ω → α → α → ℂ)
    (wick : ∀ a b i j k l, (∑ ω, w ω *
      ((z ω a * star (z ω b)) * (c ω i j * c ω k l))) =
      delta a b * delta j k * delta l i + delta a i * delta j k * delta l b +
        delta a k * delta j b * delta l i)
    (resolve : ∑ i, (E i)ᴴ * E i = 1) (orth : ∀ i, E i * (E i)ᴴ = 1)
    (hH : H.IsHermitian) (contract : Hᴴ * H ≤ 1) :
    mean w (fun ω => rankLift E (z ω) (score E H (c ω) * score E H (c ω))) ≤
      (2 * Fintype.card α + 1) • (1 : Matrix γ γ ℂ) := by
  rw [mean_second_expand E H w z c wick, diag_pairing E H hH, direct_pairing E H resolve,
    cross_pairing E H hH, add_right_comm]
  simpa only [hH.eq] using wick_operator_bound E H resolve orth contract

end InfoTheory.Solutions.QuantumSquashedEntanglementFaithfulness.Gaussian
end

-- Source: MomentProtocol.lean
section
/-! The finite complex Gaussian score defines a one-way measurement with a dimension-linear
second moment. Alice uses a fixed rank-one POVM. Bob's observable also uses the witness. -/

open scoped BigOperators Matrix ComplexOrder MatrixOrder
open ComplexConjugate
open InfoTheory.Squashed.FiniteGaussian

namespace InfoTheory.Solutions.QuantumSquashedEntanglementFaithfulness.Gaussian

variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
variable [DecidableEq α] [DecidableEq β] [DecidableEq γ]

noncomputable def aliceEffect (v : α → Atom) : Matrix α α ℂ :=
  (weight v : ℂ) • Matrix.vecMulVec (coord v) (star (coord v))

lemma aliceEffect_pos (v : α → Atom) : (aliceEffect v).PosSemidef :=
  (Matrix.posSemidef_vecMulVec_self_star (coord v)).smul
    (Complex.nonneg_iff.mpr ⟨weight_nonneg v, rfl⟩)

lemma aliceEffect_sum : ∑ v : α → Atom, aliceEffect v = 1 := by
  ext a b
  simpa [aliceEffect, avg, Matrix.vecMulVec_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.one_apply, InfoTheory.Squashed.FiniteGaussian.delta] using wick_two a b

lemma center_star (v : α → Atom) (i j : α) : star (center v i j) = center v j i := by
  change conj (center v i j) = center v j i
  simp [center, InfoTheory.Squashed.FiniteGaussian.delta, map_sub, mul_comm, eq_comm]

variable (E : α → Matrix β γ ℂ) (H : Matrix γ γ ℂ)

lemma score_hermitian (hH : H.IsHermitian) (v : α → Atom) :
    (score E H (center v)).IsHermitian := by
  change (score E H (center v))ᴴ = _
  simp only [score, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, center_star, block,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hH.eq, Matrix.mul_assoc]
  exact Finset.sum_comm

lemma finite_first (resolve : ∑ i, (E i)ᴴ * E i = 1) :
    mean (fun v : α → Atom => (weight v : ℂ))
      (fun v => rankLift E (coord v) (score E H (center v))) = H := by
  apply mean_first E H _ _ _ _ resolve
  intro a b i j
  exact first_score a b i j

lemma finite_second (resolve : ∑ i, (E i)ᴴ * E i = 1)
    (orth : ∀ i, E i * (E i)ᴴ = 1) (hH : H.IsHermitian) (contract : Hᴴ * H ≤ 1) :
    mean (fun v : α → Atom => (weight v : ℂ))
      (fun v => rankLift E (coord v) ((score E H (center v)) ^ 2)) ≤
      (2 * Fintype.card α + 1) • (1 : Matrix γ γ ℂ) := by
  rw [show (fun v : α → Atom => rankLift E (coord v) ((score E H (center v)) ^ 2)) =
    (fun v => rankLift E (coord v) (score E H (center v) * score E H (center v))) by
      simp only [pow_two]]
  apply mean_second_le E H _ _ _ _ resolve orth hH contract
  intro a b i j k l
  change avg (fun v => entry v a b * (center v i j * center v k l)) = _
  simp only [← mul_assoc]
  exact second_score a b i j k l

variable {a b : ℕ}

/-- Package the finite quadrature as a catalogue one-way measurement, for any choice
of the block embeddings. Standard coordinate projections give the desired moment bounds. -/
noncomputable def finiteProtocol (E : Fin a → Matrix (Fin b) γ ℂ)
    (H : Matrix γ γ ℂ) (hH : H.IsHermitian) : Readout.Protocol (Fin a → Atom) a b where
  alice := aliceEffect
  alice_pos := aliceEffect_pos
  alice_sum := aliceEffect_sum
  bob v := score E H (center v)
  bob_herm v := score_hermitian E H hH v

end InfoTheory.Solutions.QuantumSquashedEntanglementFaithfulness.Gaussian
end

-- Source: Score.lean
section
open scoped BigOperators

namespace InfoTheory.Solutions.QuantumSquashedEntanglementFaithfulness

variable {α : Type*} [Fintype α]

private theorem hellingerTerm {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hac : q = 0 → p = 0) :
    (Real.sqrt p - Real.sqrt q)^2 ≤
      (if p ≤ 0 then 0 else p * log2 (p/q)) * Real.log 2 + (q - p) := by
  by_cases hp0 : p = 0
  · subst p
    simp [Real.sq_sqrt hq]
  have hp' : 0 < p := lt_of_le_of_ne hp (Ne.symm hp0)
  have hq' : 0 < q := lt_of_le_of_ne hq (Ne.symm (mt hac hp0))
  have hsp := Real.sqrt_pos.2 hp'
  have hsq := Real.sqrt_pos.2 hq'
  have hlog := Real.log_le_sub_one_of_pos (div_pos hsq hsp)
  rw [Real.log_div hsq.ne' hsp.ne', Real.log_sqrt hq, Real.log_sqrt hp] at hlog
  have h : (Real.log q / 2 - Real.log p / 2 + 1) * Real.sqrt p ≤ Real.sqrt q :=
    (le_div_iff₀ hsp).1 (by linarith)
  have h' := mul_le_mul_of_nonneg_right h hsp.le
  rw [mul_assoc, ← sq, Real.sq_sqrt hp] at h'
  simp only [if_neg hp'.not_ge, log2, Real.log_div hp'.ne' hq'.ne']
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne'
  field_simp [hlog2]
  nlinarith [Real.sq_sqrt hp, Real.sq_sqrt hq]

/-- Squared Hellinger distance (without its customary half) controls the finite-KL
conversion in bits. The support assumption is exactly finiteness of relative entropy. -/
theorem hellingerSum_le_kl (P Q : ProbDist α) (hac : AbsCont P Q) :
    ∑ i, (Real.sqrt (P.pmf i) - Real.sqrt (Q.pmf i))^2 ≤
      klDivergence P Q * Real.log 2 := by
  have h := Finset.sum_le_sum (s := (Finset.univ : Finset α))
    (fun i _ => hellingerTerm (P.nonneg i) (Q.nonneg i) (hac i))
  simpa only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
    P.sum_one, Q.sum_one, sub_self, add_zero, klDivergence] using h

/-- A mean difference for a real score is controlled by its second moments and the
squared Hellinger distance. -/
theorem score_gap_sq_le_hellinger (P Q : ProbDist α) (f : α → ℝ) :
    (∑ i, f i * P.pmf i - ∑ i, f i * Q.pmf i)^2 ≤
      (∑ i, (Real.sqrt (P.pmf i) - Real.sqrt (Q.pmf i))^2) *
      (2 * (∑ i, f i ^ 2 * P.pmf i) + 2 * (∑ i, f i ^ 2 * Q.pmf i)) := by
  let u := fun i => Real.sqrt (P.pmf i) - Real.sqrt (Q.pmf i)
  let v := fun i => f i * (Real.sqrt (P.pmf i) + Real.sqrt (Q.pmf i))
  have huv (i : α) : u i * v i = f i * P.pmf i - f i * Q.pmf i := by
    dsimp [u, v]
    linear_combination f i * (Real.sq_sqrt (P.nonneg i)) - f i * (Real.sq_sqrt (Q.nonneg i))
  have hv (i : α) : v i ^ 2 ≤ 2 * (f i ^ 2 * P.pmf i) + 2 * (f i ^ 2 * Q.pmf i) := by
    have := sq_nonneg (Real.sqrt (P.pmf i) - Real.sqrt (Q.pmf i))
    have h : (Real.sqrt (P.pmf i) + Real.sqrt (Q.pmf i)) ^ 2 ≤ 2 * P.pmf i + 2 * Q.pmf i := by
      nlinarith [Real.sq_sqrt (P.nonneg i), Real.sq_sqrt (Q.nonneg i)]
    dsimp [v]
    rw [mul_pow]
    linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg (f i))]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
  rw [← Finset.sum_sub_distrib, ← Finset.sum_congr rfl (fun i _ => huv i)]
  apply hcs.trans
  apply mul_le_mul_of_nonneg_left _ (Finset.sum_nonneg (fun i _ => sq_nonneg (u i)))
  simpa only [Finset.sum_add_distrib, ← Finset.mul_sum] using
    (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hv i))

/-- A uniform second moment bound under both laws gives a relative entropy lower
bound for any finite measurement, including measurements with singular output laws. -/
theorem score_gap_le_klEReal (P Q : ProbDist α) (f : α → ℝ) {M : ℝ} (hM : 0 < M)
    (hp : ∑ i, f i ^ 2 * P.pmf i ≤ M) (hq : ∑ i, f i ^ 2 * Q.pmf i ≤ M) :
    (((∑ i, f i * P.pmf i - ∑ i, f i * Q.pmf i)^2 / (4 * M * Real.log 2) : ℝ) : EReal)
      ≤ klDivergenceEReal P Q := by
  classical
  by_cases hac : AbsCont P Q
  · simp only [klDivergenceEReal, if_pos hac, EReal.coe_le_coe_iff]
    have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
    apply (div_le_iff₀ (by positivity)).2
    have h₁ := score_gap_sq_le_hellinger P Q f
    have h₂ := hellingerSum_le_kl P Q hac
    have h₃ := mul_le_mul_of_nonneg_left (show
      2 * (∑ i, f i ^ 2 * P.pmf i) + 2 * (∑ i, f i ^ 2 * Q.pmf i) ≤ 4*M by linarith)
      (Finset.sum_nonneg (s := Finset.univ) (fun (i : α) _ =>
        sq_nonneg (Real.sqrt (P.pmf i) - Real.sqrt (Q.pmf i))))
    calc
      _ ≤ _ := h₁.trans h₃
      _ ≤ _ := (mul_le_mul_of_nonneg_right h₂ (show 0 ≤ 4*M by positivity)).trans_eq (by ring)
  · simp [klDivergenceEReal, hac]

end InfoTheory.Solutions.QuantumSquashedEntanglementFaithfulness
end

-- Source: ReadoutBound.lean
section
open scoped BigOperators MatrixOrder

namespace InfoTheory.Solutions.QuantumSquashedEntanglementFaithfulness.Readout.Protocol

variable {ι : Type*} [Fintype ι] {a b : ℕ}

theorem trace_gap_le_kl (P : Protocol ι a b) (ρ σ : DensityMatrix (a*b))
    {H : Matrix (Fin (a*b)) (Fin (a*b)) ℂ} {C : ℝ} (hC : 0 < C)
    (hmean : ∑ i, kronMat (P.alice i) (P.bob i) = H)
    (hsecond : ∑ i, kronMat (P.alice i) ((P.bob i)^2) ≤
      (C : ℂ) • (1 : Matrix (Fin (a*b)) (Fin (a*b)) ℂ)) :
    (((H * (ρ.mat - σ.mat)).trace.re ^ 2 / (4*C*Real.log 2) : ℝ) : EReal) ≤
      klDivergenceEReal (P.distribution ρ) (P.distribution σ) := by
  have mom (τ : DensityMatrix (a*b)) :
      ∑ x, P.score x ^ 2 * (P.distribution τ).pmf x ≤ C := by
    simpa only [mul_comm] using P.moment_le τ 2 hsecond
  have gap := P.mean_gap ρ σ hmean
  rw [Matrix.trace_mul_comm] at gap
  simp_rw [mul_comm ((P.distribution ρ).pmf _),
    mul_comm ((P.distribution σ).pmf _)] at gap
  rw [← gap]
  exact score_gap_le_klEReal _ _ _ hC (mom ρ) (mom σ)

/-- An observable attaining the trace norm together with an operator second-moment
bound gives the half-trace-distance estimate in bits, including singular laws. -/
theorem traceDistance_le_kl (P : Protocol ι a b) (ρ σ : DensityMatrix (a*b))
    {H : Matrix (Fin (a*b)) (Fin (a*b)) ℂ} {C : ℝ} (hC : 0 < C)
    (hmean : ∑ i, kronMat (P.alice i) (P.bob i) = H)
    (hsign : (H * (ρ.mat - σ.mat)).trace.re = 2 * traceDistance ρ σ)
    (hsecond : ∑ i, kronMat (P.alice i) ((P.bob i)^2) ≤
      (C : ℂ) • (1 : Matrix (Fin (a*b)) (Fin (a*b)) ℂ)) :
    ((traceDistance ρ σ ^ 2 / (C * Real.log 2) : ℝ) : EReal) ≤
      klDivergenceEReal (P.distribution ρ) (P.distribution σ) := by
  have h := P.trace_gap_le_kl ρ σ hC hmean hsecond
  rw [hsign] at h
  convert h using 2
  ring

end InfoTheory.Solutions.QuantumSquashedEntanglementFaithfulness.Readout.Protocol
end

-- Source: ReadoutGaussian.lean
section
open scoped BigOperators Matrix MatrixOrder
open InfoTheory.Squashed.FiniteGaussian

namespace InfoTheory.Solutions.QuantumSquashedEntanglementFaithfulness.Readout

variable {a b : ℕ}

theorem rankLift_eq_kron (z : Fin a → ℂ) (X : Matrix (Fin b) (Fin b) ℂ) :
    Gaussian.rankLift (blockRow a b) z X = kronMat (Matrix.vecMulVec z (star z)) X :=
  rankLift_sum_eq_kron z X

private theorem weighted_rankLift (v : Fin a → Atom) (X : Matrix (Fin b) (Fin b) ℂ) :
    (weight v : ℂ) • Gaussian.rankLift (blockRow a b) (coord v) X =
      kronMat (Gaussian.aliceEffect v) X := by
  rw [rankLift_eq_kron, Gaussian.aliceEffect]
  ext u y
  simp [kronMat, Matrix.smul_apply, smul_eq_mul, mul_assoc]

/-- A finite one-way protocol attaining the sign-witness mean with all-state
second moment at most twice the first party's dimension plus one. -/
theorem gaussian_protocol_moments (H : Matrix (Fin (a*b)) (Fin (a*b)) ℂ)
    (hH : H.IsHermitian) (hcontract : Hᴴ * H ≤ 1) :
    ∃ P : Protocol (Fin a → Atom) a b,
      (∑ v, kronMat (P.alice v) (P.bob v) = H) ∧
      (∑ v, kronMat (P.alice v) ((P.bob v)^2) ≤
        ((2*(a:ℝ)+1 : ℝ) : ℂ) • (1 : Matrix (Fin (a*b)) (Fin (a*b)) ℂ)) := by
  refine ⟨Gaussian.finiteProtocol (blockRow a b) H hH, ?_, ?_⟩
  · simpa only [Gaussian.mean, weighted_rankLift, Gaussian.finiteProtocol] using
      Gaussian.finite_first (blockRow a b) H (blockRow_resolution a b)
  · have h := Gaussian.finite_second (blockRow a b) H (blockRow_resolution a b)
      (blockRow_orth a b) hH hcontract
    simp only [Gaussian.mean, weighted_rankLift, Fintype.card_fin] at h
    rw [← Nat.cast_smul_eq_nsmul ℂ] at h
    simpa [Gaussian.finiteProtocol] using h

/-- Single-copy measured KL divergence in bits obeys the desired dimension dependence
for every pair of bipartite states, measured from the first party to the second. -/
theorem exists_protocol_traceDistance_kl (ρ σ : DensityMatrix (a*b)) :
    ∃ P : Protocol (Fin a → Atom) a b,
      ((traceDistance ρ σ ^ 2 / ((2*(a:ℝ)+1) * Real.log 2) : ℝ) : EReal) ≤
        klDivergenceEReal (P.distribution ρ) (P.distribution σ) := by
  obtain ⟨H, hH, hH₂, hsign⟩ := exists_sign_witness ρ σ
  obtain ⟨P, hmean, hsecond⟩ := gaussian_protocol_moments H hH (by rw [hH.eq, hH₂])
  exact ⟨P, P.traceDistance_le_kl ρ σ (by positivity) hmean hsign hsecond⟩

end InfoTheory.Solutions.QuantumSquashedEntanglementFaithfulness.Readout
end

-- Source: OneWayTest.lean
section
/-!
# A finite sequential test under conditional second-moment bounds

Each history can have its own conditional law. A logarithmic transformation gives
two exponential-moment bounds from a raw second moment, including for unbounded scores.
Histories are stored with the most recent outcome first.
-/

open scoped BigOperators

namespace InfoTheory.Solutions.QuantumSquashedEntanglementFaithfulness

namespace OneWayTest

variable {α : Type*} [Fintype α]

/-- Conditional probability that the next n scores sum to at least the threshold. -/
noncomputable def thresholdMass (P : List α → ProbDist α) (s : List α → α → ℝ) :
    ℕ → List α → ℝ → ℝ
  | 0, _, t => if t ≤ 0 then 1 else 0
  | n + 1, h, t => ∑ i, (P h).pmf i * thresholdMass P s n (i :: h) (t - s h i)

private theorem exp_tail (P : List α → ProbDist α) (s : List α → α → ℝ) (a : ℝ)
    (hm : ∀ h, ∑ i, (P h).pmf i * Real.exp (s h i) ≤ Real.exp a)
    (n : ℕ) (h : List α) (t : ℝ) :
    thresholdMass P s n h t ≤ Real.exp ((n : ℝ) * a - t) := by
  induction n generalizing h t with
  | zero =>
    simp only [thresholdMass, Nat.cast_zero, zero_mul, zero_sub]
    split_ifs with ht
    · exact Real.one_le_exp (by linarith)
    · exact (Real.exp_pos _).le
  | succ n ih =>
    calc
      _ ≤ ∑ i, (P h).pmf i * Real.exp ((n : ℝ) * a - (t - s h i)) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (ih _ _) ((P h).nonneg i)
      _ = (∑ i, (P h).pmf i * Real.exp (s h i)) * Real.exp ((n : ℝ) * a - t) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        ring
      _ ≤ Real.exp a * Real.exp ((n : ℝ) * a - t) :=
        mul_le_mul_of_nonneg_right (hm h) (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add, Nat.cast_succ]; congr 1; ring

private theorem complement_le (P : List α → ProbDist α) (s : List α → α → ℝ)
    (n : ℕ) (h : List α) (t : ℝ) :
    1 - thresholdMass P s n h t ≤ thresholdMass P (fun l i => -s l i) n h (-t) := by
  induction n generalizing h t with
  | zero => simp only [thresholdMass]; split_ifs <;> linarith
  | succ n ih =>
    simp only [thresholdMass]
    calc
      _ = ∑ i, (P h).pmf i * (1 - thresholdMass P s n (i :: h) (t - s h i)) := by
        simp [mul_sub, Finset.sum_sub_distrib, (P h).sum_one]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro i _
        apply mul_le_mul_of_nonneg_left _ ((P h).nonneg i)
        simpa only [neg_sub_neg, neg_sub] using ih (i :: h) (t - s h i)

private theorem quad_pos (x : ℝ) : 0 < 1 + x + x^2 / 2 := by
  nlinarith [sq_nonneg (x + 1)]

/-- Logarithmic score with quadratic envelopes for both exponential moments. -/
noncomputable def logScore (x : ℝ) : ℝ := Real.log (1 + x + x^2 / 2)

private theorem exp_logScore (x : ℝ) : Real.exp (logScore x) = 1 + x + x^2 / 2 :=
  Real.exp_log (quad_pos x)

private theorem exp_neg_logScore (x : ℝ) : Real.exp (-logScore x) ≤ 1 - x + x^2 / 2 := by
  rw [Real.exp_neg, exp_logScore, inv_eq_one_div, div_le_iff₀ (quad_pos x)]
  nlinarith [sq_nonneg (x^2)]

private theorem mgf_upper (p : ProbDist α) (f : α → ℝ) (b M rate : ℝ)
    (hRate : 0 ≤ rate) (hb : ∑ i, p.pmf i * f i ≤ b)
    (hm : ∑ i, p.pmf i * (f i)^2 ≤ M) :
    ∑ i, p.pmf i * Real.exp (logScore (rate * f i)) ≤ Real.exp (rate * b + rate^2 * M / 2) := by
  calc
    _ = 1 + rate * (∑ i, p.pmf i * f i) + rate^2 / 2 * (∑ i, p.pmf i * (f i)^2) := by
      rw [← p.sum_one, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [exp_logScore]
      ring
    _ ≤ 1 + rate * b + rate^2 * M / 2 := by
      linarith only [mul_le_mul_of_nonneg_left hb hRate,
        mul_le_mul_of_nonneg_left hm (show 0 ≤ rate^2 / 2 by positivity)]
    _ ≤ _ := by linarith only [Real.add_one_le_exp (rate * b + rate^2 * M / 2)]

private theorem mgf_lower (p : ProbDist α) (f : α → ℝ) (a M rate : ℝ)
    (hRate : 0 ≤ rate) (ha : a ≤ ∑ i, p.pmf i * f i)
    (hm : ∑ i, p.pmf i * (f i)^2 ≤ M) :
    ∑ i, p.pmf i * Real.exp (-logScore (rate * f i)) ≤ Real.exp (-rate * a + rate^2 * M / 2) := by
  calc
    _ ≤ ∑ i, p.pmf i * (1 - rate * f i + (rate * f i)^2 / 2) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (exp_neg_logScore _) (p.nonneg i)
    _ = 1 - rate * (∑ i, p.pmf i * f i) + rate^2 / 2 * (∑ i, p.pmf i * (f i)^2) := by
      conv_rhs =>
        rw [← p.sum_one, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
          ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ ≤ 1 - rate * a + rate^2 * M / 2 := by
      linarith only [mul_le_mul_of_nonneg_left ha hRate,
        mul_le_mul_of_nonneg_left hm (show 0 ≤ rate^2 / 2 by positivity)]
    _ ≤ _ := by linarith only [Real.add_one_le_exp (-rate * a + rate^2 * M / 2)]

/-- The same threshold test controls both errors with adaptive conditional laws.
A score with raw second moment at most M and a conditional mean gap Δ gives
error at most exp(-n Δ²/(8M)) under each hypothesis. -/
theorem adaptive_test (P Q : List α → ProbDist α) (f : List α → α → ℝ)
    (μ Δ M : ℝ) (hΔ : 0 ≤ Δ) (hM : 0 < M)
    (hp : ∀ h, μ + Δ ≤ ∑ i, (P h).pmf i * f h i)
    (hq : ∀ h, ∑ i, (Q h).pmf i * f h i ≤ μ)
    (hp2 : ∀ h, ∑ i, (P h).pmf i * (f h i)^2 ≤ M)
    (hq2 : ∀ h, ∑ i, (Q h).pmf i * (f h i)^2 ≤ M) (n : ℕ) :
    let rate := Δ / (2*M)
    let s := fun h i => logScore (rate * f h i)
    let t := (n : ℝ) * rate * (μ + Δ / 2)
    1 - thresholdMass P s n [] t ≤ Real.exp (-(n : ℝ) * Δ^2 / (8*M)) ∧
        thresholdMass Q s n [] t ≤ Real.exp (-(n : ℝ) * Δ^2 / (8*M)) := by
  dsimp only
  let rate := Δ / (2*M)
  have hRate : 0 ≤ rate := div_nonneg hΔ (by positivity)
  constructor
  · apply (complement_le P _ n [] _).trans
    apply (exp_tail P _ (-rate * (μ + Δ) + rate^2 * M / 2)
      (fun h => mgf_lower (P h) (f h) _ _ _ hRate (hp h) (hp2 h)) n [] _).trans_eq
    congr 1
    dsimp [rate]
    field_simp
    ring
  · apply (exp_tail Q _ (rate * μ + rate^2 * M / 2)
      (fun h => mgf_upper (Q h) (f h) _ _ _ hRate (hq h) (hq2 h)) n [] _).trans_eq
    congr 1
    dsimp [rate]
    field_simp
    ring

/-- The expected logarithmic score lies above the quadratic lower envelope. -/
theorem logScore_lower (x : ℝ) : x - x^2 / 2 ≤ logScore x := by
  linarith [Real.add_one_le_exp (-logScore x), exp_neg_logScore x]

/-- The normalizing mass after the quadratic tilt of a finite distribution. -/
noncomputable def tiltMass (q : ProbDist α) (f : α → ℝ) (rate : ℝ) : ℝ :=
  ∑ i, q.pmf i * (1 + rate * f i + (rate * f i)^2 / 2)

theorem tiltMass_eq (q : ProbDist α) (f : α → ℝ) (rate : ℝ) :
    tiltMass q f rate = 1 + rate * (∑ i, q.pmf i * f i) +
      (rate^2 / 2) * (∑ i, q.pmf i * (f i)^2) := by
  unfold tiltMass
  conv_rhs =>
    rw [← q.sum_one, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem tiltMass_pos (q : ProbDist α) (f : α → ℝ) (rate : ℝ) :
    0 < tiltMass q f rate := by
  calc
    0 < (1:ℝ)/2 := by norm_num
    _ = ∑ i, q.pmf i * (1/2) := by rw [← Finset.sum_mul, q.sum_one]; ring
    _ ≤ _ := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (show (1:ℝ)/2 ≤ 1 + rate * f i + (rate * f i)^2 / 2 by
        nlinarith [sq_nonneg (rate * f i + 1)]) (q.nonneg i)

/-- One-step natural-log gain of a quadratic tilt against an arbitrary nonempty
family of null laws. The scalar bound uses only the mean separation and the
uniform raw second moment. -/
theorem tilt_gain (p : ProbDist α) (S : Set (ProbDist α)) (hne : S.Nonempty)
    (f : α → ℝ) (μ Δ M : ℝ) (hΔ : 0 ≤ Δ) (hM : 0 < M)
    (hp : μ + Δ ≤ ∑ i, p.pmf i * f i) (hp2 : ∑ i, p.pmf i * (f i)^2 ≤ M)
    (hq : ∀ q ∈ S, ∑ i, q.pmf i * f i ≤ μ)
    (hq2 : ∀ q ∈ S, ∑ i, q.pmf i * (f i)^2 ≤ M) :
    let rate := Δ / (2*M)
    Δ^2 / (4*M) ≤ (∑ i, p.pmf i * logScore (rate * f i)) -
      Real.log (sSup ((fun q => tiltMass q f rate) '' S)) := by
  dsimp only
  let rate := Δ / (2*M)
  have hr : 0 ≤ rate := div_nonneg hΔ (by positivity)
  have hr2 : 0 ≤ rate^2 / 2 := by positivity
  let U := (fun q => tiltMass q f rate) '' S
  have hU : ∀ u ∈ U, u ≤ 1 + rate * μ + rate^2 / 2 * M := by
    rintro _ ⟨q, hqS, rfl⟩
    change tiltMass q f rate ≤ _
    rw [tiltMass_eq]
    linarith only [mul_le_mul_of_nonneg_left (hq q hqS) hr,
      mul_le_mul_of_nonneg_left (hq2 q hqS) hr2]
  obtain ⟨q, hqs⟩ := hne
  have hqu : tiltMass q f rate ∈ U := ⟨q, hqs, rfl⟩
  have hsup0 := lt_of_lt_of_le (tiltMass_pos q f rate) (le_csSup ⟨_, hU⟩ hqu)
  have hsup := csSup_le ⟨_, hqu⟩ hU
  have hlog := Real.log_le_sub_one_of_pos hsup0
  have hlow : rate * (∑ i, p.pmf i * f i) - rate^2 / 2 * (∑ i, p.pmf i * (f i)^2) ≤
      ∑ i, p.pmf i * logScore (rate * f i) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro i _
    convert mul_le_mul_of_nonneg_left (logScore_lower (rate * f i)) (p.nonneg i) using 1
    ring
  change Δ^2 / (4*M) ≤ _ - Real.log (sSup U)
  calc
    Δ^2 / (4*M) = rate * Δ - rate^2 * M := by dsimp [rate]; field_simp; ring
    _ ≤ _ := by
      linarith only [hlow, hsup, hlog, mul_le_mul_of_nonneg_left hp hr,
        mul_le_mul_of_nonneg_left hp2 hr2]

end OneWayTest
end InfoTheory.Solutions.QuantumSquashedEntanglementFaithfulness
end

-- Source: OneWayTestTilt.lean
section
open Matrix
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder BigOperators

namespace InfoTheory.Solutions.QuantumSquashedEntanglementFaithfulness
namespace OneWayTest

variable {ι : Type*} [Fintype ι] {a b : ℕ}

/-- Evaluate a scalar function in Bob's conditional observable, after Alice's POVM. -/
noncomputable def readoutOperator (P : Readout.Protocol ι a b) (g : ℝ → ℝ) :=
  ∑ i, kronMat (P.alice i) (cfc g (P.bob i))

theorem readoutOperator_effects (P : Readout.Protocol ι a b) (g : ℝ → ℝ) :
    readoutOperator P g = ∑ x, ((g (P.score x) : ℝ) : ℂ) • P.effect x := by
  have hs (i : ι) : cfc g (P.bob i) =
      ∑ j, ((g ((P.bob_herm i).eigenvalues j) : ℝ) : ℂ) • Readout.spectralEffect (P.bob_herm i) j := by
    rw [(P.bob_herm i).cfc_eq]
    simp_rw [Readout.spectralEffect, ← map_smul, ← map_sum, Matrix.smul_single, smul_eq_mul,
      mul_one, Matrix.sum_single_eq_diagonal]
    rfl
  rw [readoutOperator, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [hs]
  ext u v
  simp only [Readout.Protocol.effect, Readout.Protocol.score, kronMat, Matrix.of_apply,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem readoutOperator_expectation (P : Readout.Protocol ι a b) (g : ℝ → ℝ)
    (ρ : DensityMatrix (a*b)) :
    (ρ.mat * readoutOperator P g).trace.re = ∑ x, (P.distribution ρ).pmf x * g (P.score x) := by
  rw [readoutOperator_effects, Finset.mul_sum, Matrix.trace_sum, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro x _
  simp [Readout.Protocol.distribution, Matrix.trace_smul, mul_comm]

noncomputable def tiltPolynomial (rate x : ℝ) := 1 + rate*x + (rate*x)^2/2

private theorem tiltPolynomial_pos (rate x : ℝ) : 0 < tiltPolynomial rate x := by
  unfold tiltPolynomial
  nlinarith [sq_nonneg (rate*x+1)]

/-- Strictly positive local tilt for Bob's outcome conditioned on Alice's outcome. -/
noncomputable def bobTilt (P : Readout.Protocol ι a b) (rate : ℝ) (i : ι) :=
  cfc (tiltPolynomial rate) (P.bob i)

theorem bobTilt_posDef (P : Readout.Protocol ι a b) (rate : ℝ) (i : ι) :
    (bobTilt P rate i).PosDef := by
  apply Matrix.isStrictlyPositive_iff_posDef.mp
  apply (cfc_isStrictlyPositive_iff (tiltPolynomial rate) (P.bob i) ((P.bob i).finite_real_spectrum.continuousOn _)
    (P.bob_herm i).isSelfAdjoint).mpr
  exact fun x _ => tiltPolynomial_pos rate x

theorem bobTilt_eq (P : Readout.Protocol ι a b) (rate : ℝ) (i : ι) :
    bobTilt P rate i = 1 + rate • P.bob i + (1/2:ℝ) • (rate • P.bob i)^2 := by
  unfold bobTilt
  have he : tiltPolynomial rate = fun x => (1 + rate*x) + (1/2:ℝ) * (rate*x)^2 := by
    funext x
    dsimp [tiltPolynomial]
    ring
  have h := (P.bob_herm i).isSelfAdjoint
  have hc : ∀ f : ℝ → ℝ, ContinuousOn f (spectrum ℝ (P.bob i)) := (P.bob i).finite_real_spectrum.continuousOn
  rw [he, cfc_add _ _ _ (hc _) (hc _), cfc_const_add _ _ _ (hc _) h,
    map_one, cfc_const_mul_id rate _ h, cfc_const_mul (1/2:ℝ) _ _ (hc _),
    cfc_pow _ _ _ (hc _) h, cfc_const_mul_id rate _ h]

theorem log_bobTilt (P : Readout.Protocol ι a b) (rate : ℝ) (i : ι) :
    CFC.log (bobTilt P rate i) = cfc (fun x => logScore (rate*x)) (P.bob i) := by
  unfold CFC.log bobTilt
  apply (cfc_comp' Real.log (tiltPolynomial rate) (P.bob i) _ _
    (P.bob_herm i).isSelfAdjoint).symm
  · apply Real.continuousOn_log.mono
    rintro _ ⟨x, _, rfl⟩
    exact (tiltPolynomial_pos rate x).ne'
  · exact (P.bob i).finite_real_spectrum.continuousOn _

/-- Operator form of the gain in natural logarithms. The common normalizer k
dominates the tilted expectation of every separable alternative. -/
theorem exists_tilt_gain (P : Readout.Protocol ι a b) (ρ : DensityMatrix (a*b))
    (τ : DensityMatrix (a*b)) (hτ : @IsSeparable a b τ)
    (Δ M : ℝ) (hΔ : 0 ≤ Δ) (hM : 0 < M)
    (hsep : ∀ σ : DensityMatrix (a*b), @IsSeparable a b σ →
      Δ ≤ (∑ x, (P.distribution ρ).pmf x * P.score x) -
           ∑ x, (P.distribution σ).pmf x * P.score x)
    (hsecond : ∑ i, kronMat (P.alice i) ((P.bob i)^2) ≤
      (M : ℂ) • (1 : Matrix (Fin (a*b)) (Fin (a*b)) ℂ)) :
    let rate := Δ/(2*M)
    ∃ k : ℝ, 0 < k ∧
      (∀ σ : DensityMatrix (a*b), @IsSeparable a b σ →
        (σ.mat * ∑ i, kronMat (P.alice i) (bobTilt P rate i)).trace.re ≤ k) ∧
      Δ^2 / (4*M) ≤ (ρ.mat * ∑ i, kronMat (P.alice i) (CFC.log (bobTilt P rate i))).trace.re -
        Real.log k := by
  let rate := Δ/(2*M)
  let S := P.distribution '' {σ : DensityMatrix (a*b) | @IsSeparable a b σ}
  have hn : S.Nonempty := ⟨_, τ, hτ, rfl⟩
  let μ := (∑ x, (P.distribution ρ).pmf x * P.score x) - Δ
  have hq (q) (hqS : q ∈ S) : (∑ x, q.pmf x * P.score x) ≤ μ := by
    obtain ⟨σ, hσ, rfl⟩ := hqS
    dsimp only [μ]
    linarith only [hsep σ hσ]
  have hq2 (q) (hqS : q ∈ S) : (∑ x, q.pmf x * (P.score x)^2) ≤ M := by
    obtain ⟨σ, _, rfl⟩ := hqS
    exact P.moment_le σ 2 hsecond
  have hg := tilt_gain (P.distribution ρ) S hn P.score μ Δ M hΔ hM
    (by dsimp [μ]; linarith) (P.moment_le ρ 2 hsecond) hq hq2
  let k := sSup ((fun q => tiltMass q P.score rate) '' S)
  change ∃ k : ℝ, _ ∧ _ ∧ _
  have hcap (q) (hqS : q ∈ S) : tiltMass q P.score rate ≤
      1 + rate * μ + rate^2 / 2 * M := by
    rw [tiltMass_eq]
    have hr : 0 ≤ rate := div_nonneg hΔ (by positivity)
    linarith only [mul_le_mul_of_nonneg_left (hq q hqS) hr,
      mul_le_mul_of_nonneg_left (hq2 q hqS) (show 0 ≤ rate^2/2 by positivity)]
  have hk (q) (hqS : q ∈ S) : tiltMass q P.score rate ≤ k :=
    le_csSup ⟨_, by rintro _ ⟨q', hq', rfl⟩; exact hcap q' hq'⟩ ⟨q, hqS, rfl⟩
  refine ⟨k, (tiltMass_pos (P.distribution τ) P.score rate).trans_le
    (hk _ ⟨τ, hτ, rfl⟩), ?_, ?_⟩
  · intro σ hσ
    change (σ.mat * readoutOperator P (tiltPolynomial rate)).trace.re ≤ k
    rw [readoutOperator_expectation]
    exact hk _ ⟨σ, hσ, rfl⟩
  · simp_rw [log_bobTilt]
    change Δ^2/(4*M) ≤ (ρ.mat * readoutOperator P (fun x => logScore (rate*x))).trace.re - _
    rw [readoutOperator_expectation]
    exact hg

end OneWayTest
end InfoTheory.Solutions.QuantumSquashedEntanglementFaithfulness
end

-- Source: FaithfulnessTest.lean
section
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder BigOperators
namespace InfoTheory.Solutions.QuantumSquashedEntanglementFaithfulness

/-- Entropy gain for a finite first-party POVM, with a strictly positive local
tilt per outcome and a common separable-state expectation cap. -/
def EntropyGainBound : Prop := ∀ (a b e : ℕ) (τ : DensityMatrix (a*b*e)),
  1 < a → a ≤ b → τ.mat.PosDef →
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (F : ι → Matrix (Fin a) (Fin a) ℂ) (G : ι → Matrix (Fin b) (Fin b) ℂ),
    (∀ i, (F i).PosSemidef) → (∀ i, F i ≠ 0) → (∑ i, F i = 1) →
    (∀ i, (G i).PosDef) → ∀ (k : ℝ), 0 < k →
    (∀ σ : DensityMatrix (a*b), @IsSeparable a b σ →
      (σ.mat * ∑ i, kronMat (F i) (G i)).trace.re ≤ k) →
    ((Regularize.marginal τ).mat * ∑ i, kronMat (F i) (CFC.log (G i))).trace.re -
      Real.log k ≤ extensionCMI τ * Real.log 2

private theorem sum_on_support {ι M : Type*} [Fintype ι] [AddCommMonoid M]
    (p : ι → Prop) [DecidablePred p] (f : ι → M) (h : ∀ i, ¬p i → f i = 0) :
    (∑ i : {i // p i}, f i) = ∑ i, f i := by
  have he := Fintype.sum_subtype_add_sum_subtype p f
  have hz : (∑ i : {i // ¬p i}, f i) = 0 := Finset.sum_eq_zero fun i _ => h i i.property
  simpa only [hz, add_zero] using he

private theorem gain_for_protocol (gain : EntropyGainBound) {a b e : ℕ}
    (τ : DensityMatrix (a*b*e)) (ha : 1 < a) (hab : a ≤ b) (hτ : τ.mat.PosDef)
    {ι : Type} [Fintype ι] (P : Readout.Protocol ι a b) (G : ι → Matrix (Fin b) (Fin b) ℂ)
    (hG : ∀ i, (G i).PosDef) {k : ℝ} (hk : 0 < k)
    (hcap : ∀ σ : DensityMatrix (a*b), @IsSeparable a b σ →
      (σ.mat * ∑ i, kronMat (P.alice i) (G i)).trace.re ≤ k) :
    ((Regularize.marginal τ).mat * ∑ i, kronMat (P.alice i) (CFC.log (G i))).trace.re -
      Real.log k ≤ extensionCMI τ * Real.log 2 := by
  classical
  let I := {i : ι // P.alice i ≠ 0}
  letI : NeZero a := ⟨by omega⟩
  haveI : Nonempty I := by
    by_contra hn
    have hz (i : ι) : P.alice i = 0 := by
      by_contra h
      exact hn ⟨⟨i,h⟩⟩
    have he := P.alice_sum
    simp only [hz, Finset.sum_const_zero] at he
    exact zero_ne_one he
  have hsum : (∑ i : I, P.alice i.val) = 1 :=
    (sum_on_support (fun i => P.alice i ≠ 0) P.alice (fun i h => not_not.mp h)).trans P.alice_sum
  have htest (G' : ι → Matrix (Fin b) (Fin b) ℂ) :
      (∑ i : I, kronMat (P.alice i.val) (G' i.val)) = ∑ i, kronMat (P.alice i) (G' i) := by
    apply sum_on_support (fun i => P.alice i ≠ 0) (fun i => kronMat (P.alice i) (G' i))
    intro i hi
    rw [not_not.mp hi]
    ext u v
    simp [kronMat]
  have h := gain a b e τ ha hab hτ I (fun i => P.alice i.val) (fun i => G i.val)
    (fun i => P.alice_pos i.val) (fun i => i.property) hsum (fun i => hG i.val) k hk
    (by intro σ hs; rw [htest G]; exact hcap σ hs)
  simpa only [htest (fun i => CFC.log (G i))] using h

/-- An entropy-gain inequality for nonzero POVM elements implies the frozen
statement with universal constant 1/(6 log 2), including singular extensions. -/
theorem statement_of_gain_bound (gain : EntropyGainBound) :
    UniversalBound (1 / (6 * Real.log 2)) := by
  classical
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  apply Regularize.statement_of_fullRank_bound (c := 1/(6*Real.log 2)) (by positivity)
  intro a b e τ ha hab hτ
  let ρ := Regularize.marginal τ
  have ha' : 0 < a := by omega
  have har : 1 ≤ (a : ℝ) := by exact_mod_cast ha'
  have hap : 0 < (a : ℝ) := by positivity
  obtain ⟨σ, hs, hmin, H, hh, hcontract, hsep⟩ :=
    exists_uniform_separating_witness ha' (ha'.trans_le hab) ρ
  have hdist : Regularize.sepDistance ρ = traceDistance ρ σ :=
    IsLeast.csInf_eq ⟨⟨σ,hs,rfl⟩, fun _ ⟨σ',hs',he⟩ => he ▸ hmin σ' hs'⟩
  obtain ⟨P, hmean, hsecond⟩ := Readout.gaussian_protocol_moments H hh hcontract
  let D := traceDistance ρ σ
  let M : ℝ := 2*(a:ℝ)+1
  have hM : 0 < M := by dsimp [M]; positivity
  have hD : 0 ≤ D := by
    unfold D traceDistance
    split <;> positivity
  have hgap (σ' : DensityMatrix (a*b)) (hs' : @IsSeparable a b σ') :
      2*D ≤ (∑ x, (P.distribution ρ).pmf x * P.score x) -
        ∑ x, (P.distribution σ').pmf x * P.score x := by
    rw [P.mean_gap ρ σ' hmean, Matrix.trace_mul_comm]
    exact hsep σ' hs'
  let rate := (2*D)/(2*M)
  obtain ⟨k, hk, hcap, hscore⟩ :=
    OneWayTest.exists_tilt_gain P ρ σ hs (2*D) M (by positivity) hM hgap hsecond
  have hgain := gain_for_protocol gain τ ha hab hτ P (OneWayTest.bobTilt P rate)
    (OneWayTest.bobTilt_posDef P rate) hk hcap
  have hm : (2*D)^2/(4*M) ≤ extensionCMI τ * Real.log 2 := hscore.trans hgain
  change 2*((1/(6*Real.log 2))/(a:ℝ)) * Regularize.sepDistance ρ ^ 2 ≤ extensionCMI τ
  rw [hdist]
  apply (mul_le_mul_iff_of_pos_right hl).mp
  calc
    _ = D^2 / (3*(a:ℝ)) := by dsimp only [D]; field_simp; ring
    _ ≤ D^2 / M := div_le_div_of_nonneg_left (sq_nonneg _) hM (by dsimp [M]; linarith)
    _ = (2*D)^2/(4*M) := by ring
    _ ≤ _ := hm

end InfoTheory.Solutions.QuantumSquashedEntanglementFaithfulness
end

-- Source: RegularizeGain.lean
section
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker BigOperators

namespace InfoTheory.Solutions.QuantumSquashedEntanglementFaithfulness
open Regularize RecoveryEntropy

/-- A finite one-way measurement and a menu of strictly positive local tilts
have gain bounded by conditional mutual information in natural logarithms. -/
theorem entropyGainBound_proof : EntropyGainBound := by
  intro a b e τ ha hab hp I _ _ _ F G hF hn hs hG k hk hc
  have he : 0 < e := by
    have := dimension_pos τ
    cases e <;> simp_all
  let : Nonempty (Fin a) := ⟨⟨0,by omega⟩⟩
  let : Nonempty (Fin b) := ⟨⟨0,by omega⟩⟩
  let : Nonempty (Fin e) := ⟨⟨0,he⟩⟩
  have hT := tensorState_posDef τ hp
  obtain ⟨hAE,hBE,hE⟩ := tensor_marginals_posDef τ hp
  have hcap := PositiveTest.bounded_of_catalogue F G hF hc
  apply gain_limit τ hp F G hs hG k
  intro n
  let R := triplePower (Fin n) (tensorState τ)
  have pAE : (marginalAE R).PosDef := by
    dsimp only [R]
    rw [marginalAE_triplePower]
    exact posDef_pairPower hAE
  have pBE : (marginalBE R).PosDef := by
    dsimp only [R]
    rw [marginalBE_triplePower]
    exact posDef_pairPower hBE
  have pE : (marginalE R).PosDef := by
    dsimp only [R]
    rw [marginalE_triplePower]
    exact posDef_tensorWord (fun _ => hE)
  exact entropy_gain_step R (posDef_triplePower hT) (trace_triplePower _ (tensorState_trace τ))
    pAE pBE pE (fun w : Fin n → I => word F w) (fun w => word G w)
    (fun w => posSemidef_tensorWord (fun j => hF (w j))) (word_ne_zero F hF hn)
    (PositiveTest.word_effects_sum F hs) (fun w => posDef_tensorWord (fun j => hG (w j)))
    (k ^ n) _ (pow_pos hk n) (word_log_count G hG)
    (word_cap F G hF hG hk hcap n)

end InfoTheory.Solutions.QuantumSquashedEntanglementFaithfulness
end

theorem OMA.solution : type_of% @OMA.S_itp_quantum_squashed_entanglement_faithfulness.main :=
  InfoTheory.Solutions.QuantumSquashedEntanglementFaithfulness.statement_of_gain_bound
    InfoTheory.Solutions.QuantumSquashedEntanglementFaithfulness.entropyGainBound_proof
