import OMAStatements.S_itp_mrs_gerber_general_prime_three
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fin.VecNotation
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Ternary counterexample to the generalized Mrs. Gerber conjecture

At noise entropy `log₂ 3 - 1/3`, the input and noise law `(2/3, 1/6, 1/6)`
give a larger deficit slope than is possible close to the uniform input.
The two input entropies and the noise entropy are attained. The same chord
violates convexity for each of the two entropy constraints.

Proof adapted from https://doi.org/10.5281/zenodo.24618281.
-/

open scoped BigOperators
open OMA.S_itp_mrs_gerber_general_prime_three

namespace TernaryGerber

private theorem negPLogP_eq_negMulLog {p : ℝ} (hp : 0 ≤ p) :
    negPLogP p = Real.negMulLog p / Real.log 2 := by
  unfold negPLogP log2 Real.negMulLog
  split_ifs with h
  · simp [le_antisymm h hp]
  · ring

private theorem entropy_eq_sum_negMulLog {α : Type*} [Fintype α] (P : ProbDist α) :
    shannonEntropy P = (∑ a, Real.negMulLog (P.pmf a)) / Real.log 2 := by
  unfold shannonEntropy
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl (fun a _ => negPLogP_eq_negMulLog (P.nonneg a))

private theorem pmf_le_one {α : Type*} [Fintype α] (P : ProbDist α) (a : α) :
    P.pmf a ≤ 1 := by
  calc P.pmf a
    _ ≤ ∑ x : α, P.pmf x :=
      Finset.single_le_sum (fun x _ => P.nonneg x) (Finset.mem_univ a)
    _ = 1 := P.sum_one

private theorem entropy_nonneg {α : Type*} [Fintype α] (P : ProbDist α) :
    0 ≤ shannonEntropy P := by
  unfold shannonEntropy negPLogP log2
  refine Finset.sum_nonneg fun a _ => ?_
  split_ifs with h
  · exact le_rfl
  · exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (P.nonneg a))
      (div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos (P.nonneg a) (pmf_le_one P a))
        (Real.log_pos one_lt_two).le)

/-! ## The uniform law and a ternary witness -/

noncomputable section

def maxEntropy : ℝ := log2 3

def noiseEntropy : ℝ := maxEntropy - 1 / 3

def weight : ℝ := 1 / 1000000

def contraction : ℝ := (1003 / 997) / 4

def deficit (P : ProbDist (Fin 3)) : ℝ :=
  ∑ i, P.pmf i * Real.log (3 * P.pmf i)

theorem logTwoPos : 0 < Real.log 2 := Real.log_pos one_lt_two

theorem logTwoLtOne : Real.log 2 < 1 := by
  linarith [Real.log_lt_sub_one_of_pos (x := (2 : ℝ)) (by norm_num) (by norm_num)]

theorem maxEntropy_ge_one : 1 ≤ maxEntropy := by
  have h := Real.log_le_log (x := (2 : ℝ)) (y := 3) (by norm_num) (by norm_num)
  simpa [maxEntropy, log2, le_div_iff₀ logTwoPos] using h

theorem deficit_eq (P : ProbDist (Fin 3)) :
    deficit P = (maxEntropy - shannonEntropy P) * Real.log 2 := by
  have hlog (x : ℝ) (hx : 0 ≤ x) :
      x * Real.log (3 * x) = x * Real.log 3 - Real.negMulLog x := by
    rcases hx.eq_or_lt with hzero | hpos
    · simp [← hzero, Real.negMulLog]
    · rw [Real.log_mul (by norm_num) hpos.ne', Real.negMulLog]
      ring
  unfold deficit
  simp_rw [hlog _ (P.nonneg _)]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, P.sum_one, one_mul,
    entropy_eq_sum_negMulLog, maxEntropy, log2]
  field_simp [logTwoPos.ne']

/-- A line from the uniform law to the law concentrated at zero. -/
def ray (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : ProbDist (Fin 3) where
  pmf i := if i = 0 then (1 + 2 * t) / 3 else (1 - t) / 3
  nonneg i := by
    split_ifs <;> linarith [ht.1, ht.2]
  sum_one := by
    rw [Fin.sum_univ_three]
    norm_num [show (2 : Fin 3) ≠ 0 by decide]
    ring

def witness : ProbDist (Fin 3) := ray (1 / 2) ⟨by norm_num, by norm_num⟩

@[simp] theorem witness_pmf_zero : witness.pmf 0 = 2 / 3 := by norm_num [witness, ray]
@[simp] theorem witness_pmf_one : witness.pmf 1 = 1 / 6 := by norm_num [witness, ray]
@[simp] theorem witness_pmf_two : witness.pmf 2 = 1 / 6 := by
  norm_num [witness, ray, show (2 : Fin 3) ≠ 0 by decide]

private def rayEntropy (t : ℝ) : ℝ :=
  (Real.negMulLog ((1 + 2 * t) / 3) + 2 * Real.negMulLog ((1 - t) / 3)) / Real.log 2

private theorem rayEntropy_eq (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    shannonEntropy (ray t ht) = rayEntropy t := by
  rw [entropy_eq_sum_negMulLog, Fin.sum_univ_three]
  norm_num [ray, rayEntropy, show (2 : Fin 3) ≠ 0 by decide]
  ring

theorem witness_entropy : shannonEntropy witness = noiseEntropy := by
  have hd := deficit_eq witness
  rw [deficit, Fin.sum_univ_three, witness_pmf_zero, witness_pmf_one, witness_pmf_two] at hd
  have h₀ : (3 : ℝ) * (2 / 3) = 2 := by norm_num
  have h₁ : (3 : ℝ) * (1 / 6) = 2⁻¹ := by norm_num
  rw [h₀, h₁, Real.log_inv] at hd
  apply (mul_right_cancel₀ logTwoPos.ne' : _)
  unfold noiseEntropy
  linear_combination hd

def uniformLaw : ProbDist (Fin 3) where
  pmf _ := 3⁻¹
  nonneg _ := by norm_num
  sum_one := by norm_num [Fin.sum_univ_three]

@[simp] theorem uniformLaw_entropy : shannonEntropy uniformLaw = maxEntropy := by
  rw [entropy_eq_sum_negMulLog, Fin.sum_univ_three]
  change (Real.negMulLog (3 : ℝ)⁻¹ + Real.negMulLog (3 : ℝ)⁻¹ +
    Real.negMulLog (3 : ℝ)⁻¹) / Real.log 2 = Real.log 3 / Real.log 2
  rw [Real.negMulLog, Real.log_inv]
  ring

/-- Every entropy between zero and the maximum is attained on the ray. -/
theorem entropy_attained (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) maxEntropy) :
    ∃ P : ProbDist (Fin 3), shannonEntropy P = u := by
  have hc : Continuous rayEntropy := by
    unfold rayEntropy
    fun_prop
  have h₀ : rayEntropy 0 = maxEntropy := by
    unfold rayEntropy maxEntropy log2 Real.negMulLog
    rw [show ((1 + 2 * 0) / 3 : ℝ) = 3⁻¹ by norm_num,
      show ((1 - 0) / 3 : ℝ) = 3⁻¹ by norm_num, Real.log_inv]
    ring
  have h₁ : rayEntropy 1 = 0 := by norm_num [rayEntropy, Real.negMulLog]
  have hu' : u ∈ Set.Icc (rayEntropy 1) (rayEntropy 0) := by simpa [h₀, h₁] using hu
  obtain ⟨t, ht, htu⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1) hc.continuousOn hu'
  exact ⟨ray t ht, (rayEntropy_eq t ht).trans htu⟩

end

/-! ## Cyclic convolution -/

theorem pmf_sum_three (P : ProbDist (Fin 3)) : P.pmf 0 + P.pmf 1 + P.pmf 2 = 1 := by
  simpa only [Fin.sum_univ_three] using P.sum_one

/-- Cyclic convolution on the ternary alphabet, as a pushforward of the product law. -/
noncomputable def conv (P Q : ProbDist (Fin 3)) : ProbDist (Fin 3) :=
  (P.prod Q).map (fun xy =>
    (⟨(xy.1.1 + xy.2.1) % 3, Nat.mod_lt _ (by decide : 0 < 3)⟩ : Fin 3))

theorem conv_pmf_zero (P Q : ProbDist (Fin 3)) :
    (conv P Q).pmf 0 = P.pmf 0 * Q.pmf 0 + P.pmf 1 * Q.pmf 2 + P.pmf 2 * Q.pmf 1 := by
  simp only [conv, ProbDist.map, ProbDist.prod, Fintype.sum_prod_type]
  norm_num [Fin.sum_univ_three, Fin.ext_iff]

theorem conv_pmf_one (P Q : ProbDist (Fin 3)) :
    (conv P Q).pmf 1 = P.pmf 0 * Q.pmf 1 + P.pmf 1 * Q.pmf 0 + P.pmf 2 * Q.pmf 2 := by
  simp only [conv, ProbDist.map, ProbDist.prod, Fintype.sum_prod_type]
  norm_num [Fin.sum_univ_three, Fin.ext_iff]

theorem conv_pmf_two (P Q : ProbDist (Fin 3)) :
    (conv P Q).pmf 2 = P.pmf 0 * Q.pmf 2 + P.pmf 1 * Q.pmf 1 + P.pmf 2 * Q.pmf 0 := by
  simp only [conv, ProbDist.map, ProbDist.prod, Fintype.sum_prod_type]
  norm_num [Fin.sum_univ_three, Fin.ext_iff]

@[simp] theorem conv_uniform_left (Q : ProbDist (Fin 3)) :
    conv (uniformLaw : ProbDist (Fin 3)) Q = uniformLaw := by
  have hp : (conv (uniformLaw : ProbDist (Fin 3)) Q).pmf =
      (uniformLaw : ProbDist (Fin 3)).pmf := by
    funext i
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> decide
    rcases hi with rfl | rfl | rfl <;>
      norm_num [conv_pmf_zero, conv_pmf_one, conv_pmf_two, uniformLaw] <;>
      linarith [pmf_sum_three Q]
  generalize hu : (uniformLaw : ProbDist (Fin 3)) = U at hp ⊢
  generalize hc : conv U Q = C at hp ⊢
  cases C
  cases U
  congr

/-- Squared Euclidean deviation of the three masses scaled by the uniform mass. -/
noncomputable def sqDev (P : ProbDist (Fin 3)) : ℝ :=
  ∑ i, (3 * P.pmf i - 1) ^ 2

theorem sqDev_nonneg (P : ProbDist (Fin 3)) : 0 ≤ sqDev P :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

/-- Centered convolution scales squared norm by the squared magnitude of the
nontrivial Fourier eigenvalue, which is a function of collision probability. -/
theorem sqDev_conv (P Q : ProbDist (Fin 3)) :
    sqDev (conv P Q) =
      ((3 * (Q.pmf 0 ^ 2 + Q.pmf 1 ^ 2 + Q.pmf 2 ^ 2) - 1) / 2) * sqDev P := by
  have hP : P.pmf 2 = 1 - P.pmf 0 - P.pmf 1 := by linarith [pmf_sum_three P]
  have hQ : Q.pmf 2 = 1 - Q.pmf 0 - Q.pmf 1 := by linarith [pmf_sum_three Q]
  simp only [sqDev, Fin.sum_univ_three, conv_pmf_zero, conv_pmf_one, conv_pmf_two, hP, hQ]
  ring

theorem sqDev_conv_le (P Q : ProbDist (Fin 3))
    (hQ : Q.pmf 0 ^ 2 + Q.pmf 1 ^ 2 + Q.pmf 2 ^ 2 ≤ 1 / 2) :
    sqDev (conv P Q) ≤ (1 / 4) * sqDev P := by
  rw [sqDev_conv]
  exact mul_le_mul_of_nonneg_right (by linarith) (sqDev_nonneg P)

private theorem near_mix {a b c x y z : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hs : a + b + c = 1)
    (hx : |3 * x - 1| ≤ 3 / 1000)
    (hy : |3 * y - 1| ≤ 3 / 1000)
    (hz : |3 * z - 1| ≤ 3 / 1000) :
    |3 * (x * a + y * b + z * c) - 1| ≤ 3 / 1000 := by
  rw [show 3 * (x * a + y * b + z * c) - 1 =
    (3 * x - 1) * a + (3 * y - 1) * b + (3 * z - 1) * c by linear_combination hs]
  obtain ⟨hx₁, hx₂⟩ := abs_le.mp hx
  obtain ⟨hy₁, hy₂⟩ := abs_le.mp hy
  obtain ⟨hz₁, hz₂⟩ := abs_le.mp hz
  refine abs_le.mpr ⟨?_, ?_⟩
  · linarith [mul_le_mul_of_nonneg_right hx₁ ha, mul_le_mul_of_nonneg_right hy₁ hb,
      mul_le_mul_of_nonneg_right hz₁ hc]
  · linarith [mul_le_mul_of_nonneg_right hx₂ ha, mul_le_mul_of_nonneg_right hy₂ hb,
      mul_le_mul_of_nonneg_right hz₂ hc]

theorem conv_near (P Q : ProbDist (Fin 3)) (hP : ∀ i, |3 * P.pmf i - 1| ≤ 3 / 1000) :
    ∀ i, |3 * (conv P Q).pmf i - 1| ≤ 3 / 1000 := by
  intro i
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> decide
  rcases hi with rfl | rfl | rfl
  · rw [conv_pmf_zero]
    exact near_mix (Q.nonneg 0) (Q.nonneg 2) (Q.nonneg 1)
      (by linarith [pmf_sum_three Q]) (hP 0) (hP 1) (hP 2)
  · rw [conv_pmf_one]
    exact near_mix (Q.nonneg 1) (Q.nonneg 0) (Q.nonneg 2)
      (by linarith [pmf_sum_three Q]) (hP 0) (hP 1) (hP 2)
  · rw [conv_pmf_two]
    exact near_mix (Q.nonneg 2) (Q.nonneg 1) (Q.nonneg 0)
      (by linarith [pmf_sum_three Q]) (hP 0) (hP 1) (hP 2)

/-! ## Quadratic bounds on the entropy deficit -/

open Set

/-- The summand of the natural-log entropy deficit relative to uniform. -/
noncomputable def phi (x : ℝ) : ℝ := x * Real.log x - x + 1

private lemma hasDerivAt_phi {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt phi (Real.log x) x := by
  convert! ((Real.hasDerivAt_mul_log hx).sub (hasDerivAt_id x)).add_const 1 using 1
  ring

/-- Subtract a quadratic from a signed copy of `phi` and use its curvature
and stationary point at 1 to bound the resulting function below by zero. -/
private lemma quadraticGap_nonneg {a b k c x : ℝ}
    (ha : 0 ≤ a) (ha₁ : a < 1) (hb₁ : 1 < b) (hx : x ∈ Icc a b)
    (hcurv : ∀ y ∈ Ioo a b, 0 ≤ k * y⁻¹ - c) :
    0 ≤ k * phi x - c / 2 * (x - 1)^2 := by
  let f (y : ℝ) := k * phi y - c / 2 * (y - 1)^2
  let f' (y : ℝ) := k * Real.log y - c * (y - 1)
  have hf : Continuous f := by
    unfold f phi
    fun_prop
  have hd {y : ℝ} (hy : 0 < y) : HasDerivAt f (f' y) y := by
    unfold f f'
    convert! (((hasDerivAt_phi hy.ne').const_mul k).sub
      (((hasDerivAt_id y).sub_const 1).pow 2 |>.const_mul (c / 2))) using 1
    norm_num [id]
    ring
  have hdd {y : ℝ} (hy : 0 < y) : HasDerivAt f' (k * y⁻¹ - c) y := by
    unfold f'
    convert! (((Real.hasDerivAt_log hy.ne').const_mul k).sub
      (((hasDerivAt_id y).sub_const 1).const_mul c)) using 1
    ring
  have hconv : ConvexOn ℝ (Icc a b) f := by
    refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc a b) hf.continuousOn
      (f' := f') (f'' := fun y ↦ k * y⁻¹ - c) ?_ ?_ ?_
    · intro y hy
      rw [interior_Icc] at hy
      exact (hd (ha.trans_lt hy.1)).hasDerivWithinAt
    · intro y hy
      rw [interior_Icc] at hy
      exact (hdd (ha.trans_lt hy.1)).hasDerivWithinAt
    · simpa only [interior_Icc] using hcurv
  have h₁ : 1 ∈ interior (Icc a b) := by
    rw [interior_Icc]
    exact ⟨ha₁, hb₁⟩
  have hstat : HasDerivAt f 0 1 := by
    simpa [f'] using (hd (y := 1) zero_lt_one)
  have hmin := hconv.isMinOn_of_rightDeriv_eq_zero h₁
    (hstat.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi 1))
  simpa [f, phi] using hmin hx

lemma phi_global_lower {x : ℝ} (hx₀ : 0 ≤ x) (hx₃ : x ≤ 3) :
    (x - 1)^2 / 6 ≤ phi x := by
  have h := quadraticGap_nonneg (a := 0) (b := 3) (k := 1) (c := 1 / 3)
    (x := x) le_rfl (by norm_num) (by norm_num) ⟨hx₀, hx₃⟩ (by
      intro y hy
      have h₃ : (1 / 3 : ℝ) ≤ y⁻¹ := by
        rw [← one_div y]
        exact one_div_le_one_div_of_le hy.1 hy.2.le
      simpa using sub_nonneg.mpr h₃)
  linarith

lemma phi_near_bounds {x : ℝ} (hx : |x - 1| ≤ 3 / 1000) :
    (x - 1)^2 / (2 * (1003 / 1000)) ≤ phi x ∧
      phi x ≤ (x - 1)^2 / (2 * (997 / 1000)) := by
  have hmem : x ∈ Icc (997 / 1000 : ℝ) (1003 / 1000) :=
    ⟨by linarith [(abs_le.mp hx).1], by linarith [(abs_le.mp hx).2]⟩
  constructor
  · have h := quadraticGap_nonneg (k := 1) (c := 1 / (1003 / 1000)) (x := x)
      (by norm_num) (by norm_num) (by norm_num) hmem (by
        intro y hy
        have hy₀ : 0 < y := lt_trans (by norm_num) hy.1
        have h₃ : 1 / (1003 / 1000 : ℝ) ≤ y⁻¹ := by
          rw [← one_div y]
          exact one_div_le_one_div_of_le hy₀ hy.2.le
        simpa using sub_nonneg.mpr h₃)
    rw [div_eq_mul_inv ((x - 1)^2)]
    norm_num at h ⊢
    linarith
  · have h := quadraticGap_nonneg (k := -1) (c := -(1 / (997 / 1000))) (x := x)
      (by norm_num) (by norm_num) (by norm_num) hmem (by
        intro y hy
        have h₃ : y⁻¹ ≤ 1 / (997 / 1000 : ℝ) := by
          rw [← one_div y]
          exact one_div_le_one_div_of_le (by norm_num) hy.1.le
        simpa using sub_nonneg.mpr (neg_le_neg h₃))
    rw [div_eq_mul_inv ((x - 1)^2)]
    norm_num at h ⊢
    linarith

/-! ## An entropy bound for collision probability -/

open Set

/-- A positive interval version of Rolle's theorem, allowing its left endpoint to be zero. -/
private lemma rolle_zero {f f' : ℝ → ℝ} {u v : ℝ} (hu : 0 ≤ u) (huv : u < v)
    (hcont : ContinuousOn f (Icc u v)) (hderiv : ∀ z, 0 < z → HasDerivAt f (f' z) z)
    (hfu : f u = 0) (hfv : f v = 0) : ∃ z, u < z ∧ z < v ∧ f' z = 0 := by
  obtain ⟨z, hz, hzero⟩ := exists_hasDerivAt_eq_zero huv hcont (hfu.trans hfv.symm)
    (fun z hz => hderiv z (hu.trans_lt hz.1))
  exact ⟨z, hz.1, hz.2, hzero⟩

/-- The quadratic interpolating the value and slope at 1/2 and the value at 2. -/
private noncomputable def entropyQuadratic (x : ℝ) : ℝ :=
  -(Real.log 2) / 2 + (1 - Real.log 2) * (x - 1/2) +
    ((16 * Real.log 2 - 6) / 9) * (x - 1/2)^2

private lemma entropyQuadratic_le (x : ℝ) (hx : 0 ≤ x) (htwo : x ≤ 2) :
    entropyQuadratic x ≤ x * Real.log x := by
  have hlog : Real.log (1/2 : ℝ) = -Real.log 2 := by
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_one, zero_sub]
  rcases eq_or_ne x (1/2) with rfl | hhalf
  · rw [hlog]
    unfold entropyQuadratic
    ring_nf
    exact le_rfl
  rcases eq_or_lt_of_le htwo with rfl | htwo
  · unfold entropyQuadratic
    ring_nf
    exact le_rfl
  by_contra! hneg
  let t : ℝ := (x * Real.log x - entropyQuadratic x) / ((x - 1/2)^2 * (x - 2))
  have ht : 0 < t := by
    apply div_pos_of_neg_of_neg (sub_neg.mpr hneg)
    exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero (sub_ne_zero.mpr hhalf))
      (sub_neg.mpr htwo)
  let A : ℝ := (16 * Real.log 2 - 6) / 9
  let F : ℝ → ℝ := fun z =>
    z * Real.log z - entropyQuadratic z - t * ((z - 1/2)^2 * (z - 2))
  let F' : ℝ → ℝ := fun z =>
    Real.log z + 1 - (1 - Real.log 2 + 2 * A * (z - 1/2)) -
      t * (3 * z^2 - 6 * z + 9/4)
  let F'' : ℝ → ℝ := fun z => z⁻¹ - 2 * A - t * (6 * z - 6)
  have hF (z : ℝ) (hz : 0 < z) : HasDerivAt F (F' z) z := by
    have hid := (hasDerivAt_id z).sub_const (1/2 : ℝ)
    have hquad := (((hid.pow 2).const_mul A).const_add
      (-(Real.log 2) / 2)).add (hid.const_mul (1 - Real.log 2))
    have hcubic := ((hid.pow 2).mul ((hasDerivAt_id z).sub_const 2)).const_mul t
    convert! ((Real.hasDerivAt_mul_log hz.ne').sub hquad).sub hcubic using 1
    · ext w
      dsimp [F, entropyQuadratic, A, id]
      ring
    · dsimp [F', id]
      ring
  have hF' (z : ℝ) (hz : 0 < z) : HasDerivAt F' (F'' z) z := by
    have hid := hasDerivAt_id z
    have hlinear := ((hid.sub_const (1/2 : ℝ)).const_mul (2 * A)).const_add
      (1 - Real.log 2)
    have hquad := ((((hid.pow 2).const_mul (3 : ℝ)).sub (hid.const_mul 6)).add_const
      (9/4)).const_mul t
    convert! (((Real.hasDerivAt_log hz.ne').add_const 1).sub hlinear).sub hquad using 1
    dsimp [F'', id]
    ring
  have hF_cont : Continuous F := by
    unfold F entropyQuadratic
    fun_prop
  have hF'_cont {u v : ℝ} (hu : 0 < u) : ContinuousOn F' (Icc u v) :=
    fun z hz => (hF' z (hu.trans_le hz.1)).continuousAt.continuousWithinAt
  have hFa : F (1/2) = 0 := by
    dsimp [F, entropyQuadratic]
    rw [hlog]
    ring
  have hFb : F 2 = 0 := by
    dsimp [F, entropyQuadratic]
    ring
  have hFx : F x = 0 := by
    dsimp only [F, t]
    rw [div_mul_cancel₀ _ (mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr hhalf))
      (sub_ne_zero.mpr htwo.ne))]
    exact sub_self _
  have hF'a : F' (1/2) = 0 := by
    dsimp [F']
    rw [hlog]
    ring
  have firstRolle {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) (hFu : F u = 0)
      (hFv : F v = 0) : ∃ z, u < z ∧ z < v ∧ F' z = 0 :=
    rolle_zero hu huv hF_cont.continuousOn hF hFu hFv
  have secondRolle {u v : ℝ} (hu : 0 < u) (huv : u < v) (hF'u : F' u = 0)
      (hF'v : F' v = 0) : ∃ z, u < z ∧ z < v ∧ F'' z = 0 :=
    rolle_zero hu.le huv (hF'_cont hu) hF' hF'u hF'v
  obtain ⟨u, v, w, hu, huv, hvw, hFu, hFv, hFw⟩ :
      ∃ u v w, 0 < u ∧ u < v ∧ v < w ∧ F' u = 0 ∧ F' v = 0 ∧ F' w = 0 := by
    rcases lt_or_gt_of_ne hhalf with hsmall | hlarge
    · obtain ⟨u, hxu, hua, hFu⟩ := firstRolle hx hsmall hFx hFa
      obtain ⟨w, haw, _, hFw⟩ :=
        firstRolle (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num : (1/2 : ℝ) < 2) hFa hFb
      exact ⟨u, 1/2, w, hx.trans_lt hxu, hua, haw, hFu, hF'a, hFw⟩
    · obtain ⟨v, hav, hvx, hFv⟩ :=
        firstRolle (by norm_num : (0 : ℝ) ≤ 1/2) hlarge hFa hFx
      obtain ⟨w, hxw, _, hFw⟩ := firstRolle hx htwo hFx hFb
      exact ⟨1/2, v, w, by norm_num, hav, hvx.trans hxw, hF'a, hFv, hFw⟩
  obtain ⟨p, hup, hpv, hp⟩ := secondRolle hu huv hFu hFv
  obtain ⟨q, hvq, _, hq⟩ := secondRolle (hu.trans huv) hvw hFv hFw
  have hpq := hpv.trans hvq
  have hinv := (inv_lt_inv₀ ((hu.trans hup).trans hpq) (hu.trans hup)).2 hpq
  have hterm := mul_lt_mul_of_pos_left (show (6 * p - 6) < 6 * q - 6 by linarith) ht
  dsimp [F''] at hp hq
  linarith

private lemma scaled_balance_bound (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hs : x + y + z = 3) (hsq : x^2 + y^2 + z^2 = 9/2) :
    Real.log 2 ≤ x * Real.log x + y * Real.log y + z * Real.log z := by
  have hle (a b c : ℝ) (hs : a + b + c = 3) (hsq : a^2 + b^2 + c^2 = 9/2) : a ≤ 2 := by
    by_contra! ha
    have heq : a^2 + (3-a)^2 / 2 + (b-c)^2 / 2 = 9/2 := by
      rw [show 3-a = b+c by linarith]
      nlinarith
    nlinarith [sq_nonneg (b-c), mul_pos (sub_pos.mpr ha) (show 0 < a by linarith)]
  have h₁ := entropyQuadratic_le x hx (hle x y z hs hsq)
  have h₂ := entropyQuadratic_le y hy (hle y z x (by linarith) (by linarith))
  have h₃ := entropyQuadratic_le z hz (hle z x y (by linarith) (by linarith))
  have hq : entropyQuadratic x + entropyQuadratic y + entropyQuadratic z = Real.log 2 := by
    unfold entropyQuadratic
    have hlin : (x - 1/2) + (y - 1/2) + (z - 1/2) = 3/2 := by linarith
    have hquad : (x - 1/2)^2 + (y - 1/2)^2 + (z - 1/2)^2 = 9/4 := by nlinarith
    rw [show
      -(Real.log 2) / 2 + (1 - Real.log 2) * (x - 1/2) +
        ((16 * Real.log 2 - 6) / 9) * (x - 1/2)^2 +
      (-(Real.log 2) / 2 + (1 - Real.log 2) * (y - 1/2) +
        ((16 * Real.log 2 - 6) / 9) * (y - 1/2)^2) +
      (-(Real.log 2) / 2 + (1 - Real.log 2) * (z - 1/2) +
        ((16 * Real.log 2 - 6) / 9) * (z - 1/2)^2) =
      -3 * Real.log 2 / 2 + (1 - Real.log 2) * ((x - 1/2) + (y - 1/2) + (z - 1/2)) +
        ((16 * Real.log 2 - 6) / 9) *
          ((x - 1/2)^2 + (y - 1/2)^2 + (z - 1/2)^2) by ring, hlin, hquad]
    ring
  linarith

/-- Above the threshold log₂(3) − 1/3, ternary collision probability is at most 1/2. -/
theorem collision_of_entropy (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hs : a + b + c = 1)
    (h : a * Real.log (3*a) + b * Real.log (3*b) + c * Real.log (3*c) ≤ Real.log 2 / 3) :
    a^2 + b^2 + c^2 ≤ 1/2 := by
  by_contra! hsq
  let x : ℝ := 3*a
  let y : ℝ := 3*b
  let z : ℝ := 3*c
  have hsum : x + y + z = 3 := by dsimp [x, y, z]; linarith
  have hnorm : 3/2 < (x-1)^2 + (y-1)^2 + (z-1)^2 := by
    dsimp [x, y, z]
    nlinarith
  let s : ℝ := (x-1)^2 + (y-1)^2 + (z-1)^2
  let t : ℝ := Real.sqrt ((3/2) / s)
  have hp : 0 < (3/2) / s := div_pos (by norm_num) (by dsimp [s]; linarith)
  have hu : (3/2) / s < 1 := (div_lt_one (show 0 < s by dsimp [s]; linarith)).2 hnorm
  have ht0 : 0 < t := Real.sqrt_pos.2 hp
  have ht1 : t < 1 := by simpa [t] using Real.sqrt_lt_sqrt hp.le hu
  have hnorm' : t^2 * s = 3/2 := by
    dsimp only [t]
    rw [Real.sq_sqrt hp.le, div_mul_cancel₀ _ (show s ≠ 0 by dsimp [s]; linarith)]
  let mix : ℝ → ℝ := fun r => t*r + (1-t)
  have hmix_sum : mix x + mix y + mix z = 3 := by
    dsimp [mix]
    nlinarith [congrArg (fun r : ℝ => t*r) hsum]
  have hmix_norm : (mix x)^2 + (mix y)^2 + (mix z)^2 = 9/2 := by
    dsimp only [mix] at hmix_sum ⊢
    dsimp only [s] at hnorm'
    nlinarith [hnorm']
  have hmono (r : ℝ) (hr : 0 ≤ r) : 0 ≤ mix r := by
    dsimp [mix]
    exact add_nonneg (mul_nonneg ht0.le hr) (sub_nonneg.mpr ht1.le)
  have hbound := scaled_balance_bound (mix x) (mix y) (mix z)
    (hmono x (by dsimp [x]; positivity)) (hmono y (by dsimp [y]; positivity))
    (hmono z (by dsimp [z]; positivity)) hmix_sum hmix_norm
  have hconvex (r : ℝ) (hr : 0 ≤ r) : mix r * Real.log (mix r) ≤ t * (r * Real.log r) := by
    have hJ := Real.convexOn_mul_log.2 (show r ∈ Ici (0 : ℝ) from hr)
      (show (1 : ℝ) ∈ Ici 0 by simp) ht0.le (sub_nonneg.mpr ht1.le)
      (show t + (1-t) = 1 by ring)
    simpa [mix, smul_eq_mul] using hJ
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hy : 0 ≤ y := by dsimp [y]; positivity
  have hz : 0 ≤ z := by dsimp [z]; positivity
  have hscaled : x * Real.log x + y * Real.log y + z * Real.log z ≤ Real.log 2 := by
    dsimp [x, y, z]
    linarith
  have hscaled' := mul_le_mul_of_nonneg_left hscaled ht0.le
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hstrict := mul_lt_mul_of_pos_right ht1 hlog
  linarith [hconvex x hx, hconvex y hy, hconvex z hz]

/-! ## Contraction near the uniform law -/

private theorem sum_phi (P : ProbDist (Fin 3)) :
    ∑ i, phi (3 * P.pmf i) = 3 * deficit P := by
  unfold phi deficit
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum, ← Finset.mul_sum, P.sum_one]
  norm_num

private theorem sqDev_le_deficit (P : ProbDist (Fin 3)) :
    sqDev P ≤ 18 * deficit P := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    phi_global_lower (x := 3 * P.pmf i) (mul_nonneg (by norm_num) (P.nonneg i))
      (by linarith [pmf_le_one P i] : 3 * P.pmf i ≤ 3)
  rw [← Finset.sum_div, ← sqDev, sum_phi] at h
  linarith

private theorem near_of_small_deficit (P : ProbDist (Fin 3))
    (hP : deficit P ≤ Real.log 2 / 3000000) :
    ∀ i, |3 * P.pmf i - 1| ≤ 3 / 1000 := by
  intro i
  apply (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mp
  rw [sq_abs]
  have hsingle : (3 * P.pmf i - 1) ^ 2 ≤ sqDev P :=
    Finset.single_le_sum (f := fun j => (3 * P.pmf j - 1) ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  linarith [sqDev_le_deficit P, logTwoLtOne]

private theorem deficit_near_bounds (P : ProbDist (Fin 3))
    (hP : ∀ i, |3 * P.pmf i - 1| ≤ 3 / 1000) :
    sqDev P ≤ (6 * (1003 / 1000)) * deficit P ∧
      (6 * (997 / 1000)) * deficit P ≤ sqDev P := by
  have hl := Finset.sum_le_sum (s := Finset.univ) fun i _ => (phi_near_bounds (hP i)).1
  have hu := Finset.sum_le_sum (s := Finset.univ) fun i _ => (phi_near_bounds (hP i)).2
  rw [← Finset.sum_div, ← sqDev, sum_phi] at hl hu
  have hl' := (div_le_iff₀ (by norm_num : (0 : ℝ) < 2 * (1003 / 1000))).mp hl
  have hu' := (le_div_iff₀ (by norm_num : (0 : ℝ) < 2 * (997 / 1000))).mp hu
  constructor <;> linarith

/-- For inputs in the specified entropy range the bound holds uniformly over
all noise laws with at least the specified noise entropy. -/
theorem near_entropy_bound (P Q : ProbDist (Fin 3))
    (hP : maxEntropy - weight / 3 ≤ shannonEntropy P)
    (hQ : noiseEntropy ≤ shannonEntropy Q) :
    maxEntropy - contraction * (weight / 3) ≤ shannonEntropy (conv P Q) := by
  have hp : deficit P ≤ Real.log 2 / 3000000 := by
    rw [deficit_eq]
    unfold weight at hP
    linarith [mul_le_mul_of_nonneg_right
      (show maxEntropy - shannonEntropy P ≤ 1 / 3000000 by linarith) logTwoPos.le]
  have hq : deficit Q ≤ Real.log 2 / 3 := by
    rw [deficit_eq]
    unfold noiseEntropy at hQ
    linarith [mul_le_mul_of_nonneg_right
      (show maxEntropy - shannonEntropy Q ≤ 1 / 3 by linarith) logTwoPos.le]
  rw [deficit, Fin.sum_univ_three] at hq
  have hcollision := collision_of_entropy (Q.pmf 0) (Q.pmf 1) (Q.pmf 2)
    (Q.nonneg 0) (Q.nonneg 1) (Q.nonneg 2) (pmf_sum_three Q) hq
  have hnear := near_of_small_deficit P hp
  have ha := (deficit_near_bounds P hnear).1
  have hb := (deficit_near_bounds (conv P Q) (conv_near P Q hnear)).2
  have hsq := sqDev_conv_le P Q hcollision
  have hdef : deficit (conv P Q) ≤ contraction * deficit P := by
    unfold contraction
    linarith
  have hfinal : deficit (conv P Q) ≤ contraction * (weight / 3) * Real.log 2 := by
    refine hdef.trans ?_
    unfold weight
    have hm := mul_le_mul_of_nonneg_left hp (show 0 ≤ contraction by norm_num [contraction])
    linarith
  rw [deficit_eq] at hfinal
  linarith [le_of_mul_le_mul_right hfinal logTwoPos]

/-! ## The strict chord inequality -/

noncomputable section

private def sumEntropies (admissible : ℝ → ℝ → Prop) (u v : ℝ) : Set ℝ :=
  {r | ∃ P Q : ProbDist (Fin 3),
    admissible u (shannonEntropy P) ∧ admissible v (shannonEntropy Q) ∧
    r = shannonEntropy (conv P Q)}

private theorem sumEntropies_bddBelow (admissible : ℝ → ℝ → Prop) (u v : ℝ) :
    BddBelow (sumEntropies admissible u v) := by
  refine ⟨0, ?_⟩
  rintro r ⟨P, Q, _, _, rfl⟩
  exact entropy_nonneg (conv P Q)

private theorem far_deficit :
    deficit (conv witness witness) = Real.log (9 / 8) / 2 := by
  have h₀ : (conv witness witness).pmf 0 = 1 / 2 := by norm_num [conv_pmf_zero]
  have h₁ : (conv witness witness).pmf 1 = 1 / 4 := by norm_num [conv_pmf_one]
  have h₂ : (conv witness witness).pmf 2 = 1 / 4 := by norm_num [conv_pmf_two]
  rw [deficit, Fin.sum_univ_three, h₀, h₁, h₂]
  rw [show (3 : ℝ) * (1 / 2) = 3 / 2 by norm_num,
    show (3 : ℝ) * (1 / 4) = 3 / 4 by norm_num]
  rw [← show Real.log (3 / 2) + Real.log (3 / 4) = Real.log (9 / 8) by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num]
  ring

private theorem chord_deficit_gt :
    contraction / 3 * Real.log 2 < deficit (conv witness witness) := by
  -- A rational log bound with enough margin for the finite near-uniform estimate.
  have hpow : (2 : ℝ)^9 < (9 / 8)^53 := by norm_num
  have hlogs := Real.log_lt_log (by positivity : 0 < (2 : ℝ)^9) hpow
  rw [Real.log_pow, Real.log_pow] at hlogs
  have hratio := mul_lt_mul_of_pos_right
    (show contraction / 3 < (9 / 53 : ℝ) / 2 by norm_num [contraction]) logTwoPos
  rw [far_deficit]
  linarith

private theorem chord_entropy_lt :
    shannonEntropy (conv witness witness) < maxEntropy - contraction / 3 := by
  have h := chord_deficit_gt
  rw [deficit_eq] at h
  linarith [lt_of_mul_lt_mul_right h logTwoPos.le]

private theorem mixedEntropy_eq :
    weight * noiseEntropy + (1 - weight) * maxEntropy = maxEntropy - weight / 3 := by
  unfold noiseEntropy
  ring

private theorem mixedEntropy_mem : maxEntropy - weight / 3 ∈ Set.Icc (0 : ℝ) maxEntropy := by
  constructor <;> unfold weight <;> linarith [maxEntropy_ge_one]

theorem reverse_jensen (admissible : ℝ → ℝ → Prop)
    (hrefl : ∀ u, admissible u u)
    (hle : ∀ {u h}, admissible u h → u ≤ h) :
    weight * sInf (sumEntropies admissible noiseEntropy noiseEntropy) +
      (1 - weight) * sInf (sumEntropies admissible maxEntropy noiseEntropy) <
      sInf (sumEntropies admissible
        (weight * noiseEntropy + (1 - weight) * maxEntropy) noiseEntropy) := by
  have hfar : sInf (sumEntropies admissible noiseEntropy noiseEntropy) ≤
      shannonEntropy (conv witness witness) := by
    apply csInf_le (sumEntropies_bddBelow _ _ _)
    exact ⟨witness, witness, by rw [witness_entropy]; exact hrefl _,
      by rw [witness_entropy]; exact hrefl _, rfl⟩
  have hend : sInf (sumEntropies admissible maxEntropy noiseEntropy) ≤ maxEntropy := by
    apply csInf_le (sumEntropies_bddBelow _ _ _)
    have hconv : conv uniformLaw witness = uniformLaw := conv_uniform_left witness
    exact ⟨uniformLaw, witness, by rw [uniformLaw_entropy]; exact hrefl _,
      by rw [witness_entropy]; exact hrefl _, by rw [hconv, uniformLaw_entropy]⟩
  rw [mixedEntropy_eq]
  obtain ⟨P, hP⟩ := entropy_attained _ mixedEntropy_mem
  have hne : (sumEntropies admissible (maxEntropy - weight / 3) noiseEntropy).Nonempty :=
    ⟨_, P, witness, by rw [hP]; exact hrefl _, by rw [witness_entropy]; exact hrefl _, rfl⟩
  have hmid := le_csInf hne (fun _ ⟨A, B, hA, hB, hr⟩ =>
    hr ▸ near_entropy_bound A B (hle hA) (hle hB))
  have hw₀ : 0 < weight := by norm_num [weight]
  have hw₁ : 0 ≤ 1 - weight := by norm_num [weight]
  calc
    _ ≤ weight * shannonEntropy (conv witness witness) + (1 - weight) * maxEntropy :=
      add_le_add (mul_le_mul_of_nonneg_left hfar hw₀.le) (mul_le_mul_of_nonneg_left hend hw₁)
    _ < maxEntropy - contraction * (weight / 3) := by
      linarith [mul_lt_mul_of_pos_left chord_entropy_lt hw₀]
    _ ≤ _ := hmid

end

end TernaryGerber

open TernaryGerber

theorem OMA.solution : type_of% @OMA.S_itp_mrs_gerber_general_prime_three.main := by
  constructor
  · exact reverse_jensen (· ≤ ·) (fun _ => le_rfl) (fun h => h)
  · exact reverse_jensen (· = ·) (fun _ => rfl) (fun h => h.le)
