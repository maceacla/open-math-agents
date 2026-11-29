import OMAStatements.S_itp_poisson_channel_discrete_capacity_original_square_root
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.InformationTheory.KullbackLeibler.KLFun
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.Real

namespace OMA.S_itp_poisson_channel_discrete_capacity_original_square_root
variable {α : Type*} [Fintype α]
noncomputable def ProbDist.uniform [Nonempty α] : ProbDist α where
  pmf := fun _ => (1 : ℝ) / (Fintype.card α : ℝ)
  nonneg := fun _ => by positivity
  sum_one := by
    have hcard : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp [hcard]
end OMA.S_itp_poisson_channel_discrete_capacity_original_square_root

section
open scoped BigOperators Topology
open Filter Real Set

namespace PoissonCapacityLemmas

open OMA.S_itp_poisson_channel_discrete_capacity_original_square_root InformationTheory

lemma fact_eq_factorial (n : ℕ) : fact n = n.factorial := by
  induction n with
  | zero => rfl
  | succ n ih => simp [fact, Nat.factorial_succ, ih]

lemma poisson_formula (x : ℝ) (n : ℕ) :
    poissonTrans 0 x n = Real.exp (-x) * x ^ n / (n.factorial : ℝ) := by
  simp [poissonTrans, fact_eq_factorial]

lemma poisson_nonneg {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    0 ≤ poissonTrans 0 x n := by
  rw [poisson_formula]
  positivity

lemma poisson_pos {x : ℝ} (hx : 0 < x) (n : ℕ) :
    0 < poissonTrans 0 x n := by
  rw [poisson_formula]
  positivity

lemma poisson_hasSum_one {x : ℝ} (_hx : 0 ≤ x) :
    HasSum (poissonTrans 0 x) 1 := by
  have h := (NormedSpace.expSeries_div_hasSum_exp x).mul_left (Real.exp (-x))
  change HasSum (fun n : ℕ ↦ poissonTrans 0 x n) 1
  simpa [poisson_formula, mul_div_assoc, ← Real.exp_eq_exp_ℝ, ← Real.exp_add] using h

lemma poisson_hasSum_factorialMoment {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    HasSum (fun n : ℕ ↦ poissonTrans 0 x n * (n.descFactorial k : ℝ)) (x ^ k) := by
  have hzero : (∑ n ∈ Finset.range k, poissonTrans 0 x n * (n.descFactorial k : ℝ)) = 0 := by
    apply Finset.sum_eq_zero
    intro n hn
    simp [Nat.descFactorial_eq_zero_iff_lt.mpr (Finset.mem_range.mp hn)]
  apply (hasSum_nat_add_iff' k).mp
  rw [hzero, sub_zero]
  have hshift (n : ℕ) :
      poissonTrans 0 x (n + k) * ((n + k).descFactorial k : ℝ) =
        poissonTrans 0 x n * x ^ k := by
    have h := Nat.factorial_mul_descFactorial (Nat.le_add_left k n)
    rw [Nat.add_sub_cancel_right] at h
    rw [poisson_formula, poisson_formula, ← h, Nat.cast_mul, pow_add]
    have hfac : (n.factorial : ℝ) ≠ 0 := by positivity
    have hdesc : (((n + k).descFactorial k : ℕ) : ℝ) ≠ 0 := by
      exact_mod_cast Nat.ne_of_gt (Nat.descFactorial_pos.mpr (Nat.le_add_left k n))
    field_simp
  simpa only [hshift, one_mul] using (poisson_hasSum_one hx).mul_right (x ^ k)

lemma poisson_hasSum_mean {x : ℝ} (hx : 0 ≤ x) :
    HasSum (fun n : ℕ ↦ poissonTrans 0 x n * (n : ℝ)) x := by
  simpa using poisson_hasSum_factorialMoment hx 1

lemma poisson_hasSum_second {x : ℝ} (hx : 0 ≤ x) :
    HasSum (fun n : ℕ ↦ poissonTrans 0 x n * (n : ℝ) ^ 2) (x ^ 2 + x) := by
  have hp (n : ℕ) : (n : ℝ) ^ 2 = 1 * ((n.descFactorial 1 : ℕ) : ℝ) + 1 * ((n.descFactorial 2 : ℕ) : ℝ) := by
    rcases n with _ | n
    · norm_num [Nat.descFactorial]
    simp [Nat.descFactorial, Nat.cast_add_one]
    ring
  convert (((poisson_hasSum_factorialMoment hx 1).mul_left (1 : ℝ)).add ((poisson_hasSum_factorialMoment hx 2).mul_left (1 : ℝ))) using 1 <;> try rfl
  · funext n
    rw [hp]
    ring
  · ring

lemma poisson_hasSum_third {x : ℝ} (hx : 0 ≤ x) :
    HasSum (fun n : ℕ ↦ poissonTrans 0 x n * (n : ℝ) ^ 3) (x ^ 3 + 3 * x ^ 2 + x) := by
  have hp (n : ℕ) : (n : ℝ) ^ 3 = 1 * ((n.descFactorial 1 : ℕ) : ℝ) + 3 * ((n.descFactorial 2 : ℕ) : ℝ) + 1 * ((n.descFactorial 3 : ℕ) : ℝ) := by
    rcases n with _ | n
    · norm_num [Nat.descFactorial]
    rcases n with _ | n
    · norm_num [Nat.descFactorial]
    simp [Nat.descFactorial, Nat.cast_add_one]
    ring
  convert ((((poisson_hasSum_factorialMoment hx 1).mul_left (1 : ℝ)).add ((poisson_hasSum_factorialMoment hx 2).mul_left (3 : ℝ))).add ((poisson_hasSum_factorialMoment hx 3).mul_left (1 : ℝ))) using 1 <;> try rfl
  · funext n
    rw [hp]
    ring
  · ring

lemma poisson_hasSum_fourth {x : ℝ} (hx : 0 ≤ x) :
    HasSum (fun n : ℕ ↦ poissonTrans 0 x n * (n : ℝ) ^ 4) (x ^ 4 + 6 * x ^ 3 + 7 * x ^ 2 + x) := by
  have hp (n : ℕ) : (n : ℝ) ^ 4 = 1 * ((n.descFactorial 1 : ℕ) : ℝ) + 7 * ((n.descFactorial 2 : ℕ) : ℝ) + 6 * ((n.descFactorial 3 : ℕ) : ℝ) + 1 * ((n.descFactorial 4 : ℕ) : ℝ) := by
    rcases n with _ | n
    · norm_num [Nat.descFactorial]
    rcases n with _ | n
    · norm_num [Nat.descFactorial]
    rcases n with _ | n
    · norm_num [Nat.descFactorial]
    simp [Nat.descFactorial, Nat.cast_add_one]
    ring
  convert (((((poisson_hasSum_factorialMoment hx 1).mul_left (1 : ℝ)).add ((poisson_hasSum_factorialMoment hx 2).mul_left (7 : ℝ))).add ((poisson_hasSum_factorialMoment hx 3).mul_left (6 : ℝ))).add ((poisson_hasSum_factorialMoment hx 4).mul_left (1 : ℝ))) using 1 <;> try rfl
  · funext n
    rw [hp]
    ring
  · ring

lemma poisson_hasSum_variance {x : ℝ} (hx : 0 ≤ x) :
    HasSum (fun n : ℕ ↦ poissonTrans 0 x n * ((n : ℝ) - x) ^ 2) x := by
  have h := ((poisson_hasSum_second hx).sub
    ((poisson_hasSum_mean hx).mul_left (2 * x))).add
    ((poisson_hasSum_one hx).mul_left (x ^ 2))
  convert h using 1 <;> try rfl
  · ext n
    ring
  · ring

lemma poisson_hasSum_fourthCentral {x : ℝ} (hx : 0 ≤ x) :
    HasSum (fun n : ℕ ↦ poissonTrans 0 x n * ((n : ℝ) - x) ^ 4) (x + 3 * x ^ 2) := by
  have h := ((((poisson_hasSum_fourth hx).sub
    ((poisson_hasSum_third hx).mul_left (4 * x))).add
    ((poisson_hasSum_second hx).mul_left (6 * x ^ 2))).sub
    ((poisson_hasSum_mean hx).mul_left (4 * x ^ 3))).add
    ((poisson_hasSum_one hx).mul_left (x ^ 4))
  convert h using 1 <;> try rfl
  · ext n
    ring
  · ring

lemma poisson_log {x : ℝ} (hx : 0 < x) (n : ℕ) :
    Real.log (poissonTrans 0 x n) = -x + (n : ℝ) * Real.log x - Real.log n.factorial := by
  rw [poisson_formula, Real.log_div (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_exp, Real.log_pow]

private lemma log_factorial_nonneg (n : ℕ) :
    0 ≤ Real.log n.factorial := Real.log_nonneg (by exact_mod_cast n.factorial_pos)

private lemma log_factorial_le_sq (n : ℕ) :
    Real.log n.factorial ≤ (n : ℝ) ^ 2 := by
  rcases n.eq_zero_or_pos with rfl | hn
  · norm_num
  have hpos : 0 < (n : ℝ) := by exact_mod_cast hn
  calc
    Real.log n.factorial ≤ Real.log ((n : ℝ) ^ n) :=
      Real.log_le_log (by positivity) (by exact_mod_cast Nat.factorial_le_pow n)
    _ = (n : ℝ) * Real.log n := Real.log_pow _ _
    _ ≤ (n : ℝ) ^ 2 := by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_left (by linarith [Real.log_le_sub_one_of_pos hpos]) hpos.le

lemma poisson_entropy_summable {x : ℝ} (hx : 0 ≤ x) :
    Summable (fun n ↦ negPLogP (poissonTrans 0 x n)) := by
  rcases eq_or_lt_of_le hx with rfl | hpos
  · apply summable_zero.congr
    rintro (n | n)
    · simp [poisson_formula, negPLogP, log2]
    · simp [poisson_formula, negPLogP]
  have hfac : Summable (fun n ↦ poissonTrans 0 x n * Real.log n.factorial) :=
    (poisson_hasSum_second hx).summable.of_nonneg_of_le
      (fun n ↦ mul_nonneg (poisson_nonneg hx n) (log_factorial_nonneg n))
      (fun n ↦ mul_le_mul_of_nonneg_left (log_factorial_le_sq n) (poisson_nonneg hx n))
  have hs := ((poisson_hasSum_one hx).summable.mul_right x).sub
    ((poisson_hasSum_mean hx).summable.mul_right (Real.log x))
  apply ((hs.add hfac).mul_right (Real.log 2)⁻¹).congr
  intro n
  rw [negPLogP, if_neg (not_le.mpr (poisson_pos hpos n)), log2, poisson_log hpos]
  ring

lemma abs_log_le_mul_abs_sub_one {s : ℝ} (hs : 1 / 2 ≤ s) :
    |Real.log s| ≤ 2 * |s - 1| := by
  have hs0 : 0 < s := by linarith
  rcases le_total 1 s with h | h
  · rw [abs_of_nonneg (Real.log_nonneg h), abs_of_nonneg (sub_nonneg.mpr h)]
    linarith [Real.log_le_sub_one_of_pos hs0]
  · rw [abs_of_nonpos (Real.log_nonpos hs0.le h), abs_of_nonpos (sub_nonpos.mpr h)]
    have h₁ := Real.log_le_sub_one_of_pos (inv_pos.mpr hs0)
    rw [Real.log_inv] at h₁
    have h₂ : s⁻¹ - 1 ≤ 2 * -(s - 1) := by
      rw [inv_eq_one_div, sub_le_iff_le_add, div_le_iff₀ hs0]
      nlinarith [mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr h)]
    exact h₁.trans h₂

lemma abs_log_poisson_ratio_le {x : ℝ} (hx : 2 ≤ x) (n : ℕ) :
    |Real.log (max (n : ℝ) 1 / x)| ≤
      (1 + 8 * (((n : ℝ) - x) ^ 2 / x)) / Real.sqrt x := by
  have hx0 : 0 < x := by linarith
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.2 hx0
  have hsq : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx0.le
  have hpoly : 0 ≤ ((n : ℝ) - x) ^ 2 / x := by positivity
  by_cases hn : x / 2 ≤ (n : ℝ)
  · have hn1 : 1 ≤ (n : ℝ) := by linarith
    rw [max_eq_left hn1]
    calc
      |Real.log ((n : ℝ) / x)| ≤ 2 * |(n : ℝ) / x - 1| :=
        abs_log_le_mul_abs_sub_one (by rw [le_div_iff₀ hx0]; linarith)
      _ ≤ (1 + (((n : ℝ) - x) ^ 2 / x)) / Real.sqrt x := by
        rw [show (n : ℝ) / x - 1 = ((n : ℝ) - x) / x by field_simp, abs_div,
          abs_of_pos hx0, le_div_iff₀ hs]
        have hsquare := sq_nonneg (|(n : ℝ) - x| - Real.sqrt x)
        rw [sub_sq, sq_abs, hsq] at hsquare
        apply (mul_le_mul_iff_of_pos_right hx0).mp
        field_simp
        nlinarith
      _ ≤ _ := div_le_div_of_nonneg_right (by linarith) hs.le
  · have hratio : max (n : ℝ) 1 / x ≤ 1 := by
      rw [div_le_iff₀ hx0, one_mul]
      exact max_le (by linarith) (by linarith)
    have hm : 0 < max (n : ℝ) 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    rw [abs_of_nonpos (Real.log_nonpos (by positivity) hratio), Real.log_div hm.ne' hx0.ne']
    have hl : Real.log (max (n : ℝ) 1) ≥ 0 := Real.log_nonneg (le_max_right _ _)
    have hlog : Real.log x ≤ 2 * Real.sqrt x := by
      simpa [Real.sqrt_eq_rpow, div_eq_mul_inv, mul_comm] using
        Real.log_le_rpow_div hx0.le (show (0 : ℝ) < 1 / 2 by norm_num)
    have hdn : x ^ 2 ≤ 4 * ((n : ℝ) - x) ^ 2 := by
      have ha : 0 ≤ x - 2 * (n : ℝ) := by linarith
      have hb : 0 ≤ 3 * x - 2 * (n : ℝ) := by linarith
      nlinarith [mul_nonneg ha hb]
    have hscale : 2 * Real.sqrt x ≤ (1 + 8 * (((n : ℝ) - x) ^ 2 / x)) / Real.sqrt x := by
      rw [le_div_iff₀ hs]
      rw [mul_assoc, ← pow_two, hsq]
      apply (mul_le_mul_iff_of_pos_right hx0).mp
      field_simp
      nlinarith
    linarith

lemma poisson_abs_log_ratio_sum_le {x : ℝ} (hx : 2 ≤ x) :
    Summable (fun n : ℕ ↦ poissonTrans 0 x n * |Real.log (max (n : ℝ) 1 / x)|) ∧
    (∑' n : ℕ, poissonTrans 0 x n * |Real.log (max (n : ℝ) 1 / x)|) ≤ 9 / Real.sqrt x := by
  have hx0 : 0 < x := by linarith
  have hx' := hx0.le
  have h := ((poisson_hasSum_one hx').add
    ((poisson_hasSum_variance hx').mul_right (8 / x))).mul_right (Real.sqrt x)⁻¹
  have h' : HasSum (fun n : ℕ ↦ poissonTrans 0 x n *
      ((1 + 8 * (((n : ℝ) - x) ^ 2 / x)) / Real.sqrt x)) (9 / Real.sqrt x) := by
    convert h using 1 <;> try rfl
    · ext n
      ring
    · field_simp
      norm_num
  have hle (n : ℕ) := mul_le_mul_of_nonneg_left (abs_log_poisson_ratio_le hx n) (poisson_nonneg hx' n)
  have hs : Summable (fun n : ℕ ↦ poissonTrans 0 x n * |Real.log (max (n : ℝ) 1 / x)|) :=
    h'.summable.of_nonneg_of_le (fun n ↦ mul_nonneg (poisson_nonneg hx' n) (abs_nonneg _)) hle
  exact ⟨hs, h'.tsum_eq ▸ hs.tsum_le_tsum hle h'.summable⟩

lemma poisson_log_ratio_tendsto :
    Tendsto (fun x : ℝ ↦ ∑' n : ℕ, poissonTrans 0 x n *
      Real.log (max (n : ℝ) 1 / x)) atTop (𝓝 0) := by
  have hbound : Tendsto (fun x : ℝ ↦ 9 / Real.sqrt x) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using ((tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop).const_mul 9)
  rw [tendsto_zero_iff_abs_tendsto_zero]
  apply squeeze_zero' (Filter.Eventually.of_forall fun x ↦ abs_nonneg _) ?_ hbound
  filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with x hx
  have h := poisson_abs_log_ratio_sum_le hx
  have hx0 : 0 ≤ x := by linarith
  calc
    _ ≤ ∑' n : ℕ, |poissonTrans 0 x n * Real.log (max (n : ℝ) 1 / x)| := by
      have hs : Summable (fun n : ℕ ↦ ‖poissonTrans 0 x n * Real.log (max (n : ℝ) 1 / x)‖) := by
        simpa only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (poisson_nonneg hx0 _)] using h.1
      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hs
    _ ≤ _ := by simpa only [abs_mul, abs_of_nonneg (poisson_nonneg hx0 _)] using h.2

lemma abs_log_sub_sub_one_le {u : ℝ} (hu : 1 / 2 ≤ u) :
    |Real.log u - (u - 1)| ≤ 2 * (u - 1) ^ 2 := by
  have hpos : 0 < u := by linarith
  rw [abs_of_nonpos (sub_nonpos.mpr (Real.log_le_sub_one_of_pos hpos))]
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
  rw [Real.log_inv] at h
  calc
    -(Real.log u - (u - 1)) ≤ u - 2 + u⁻¹ := by linarith
    _ = (u - 1) ^ 2 / u := by field_simp; ring
    _ ≤ 2 * (u - 1) ^ 2 := by
      rw [div_le_iff₀ hpos]
      nlinarith [mul_nonneg (show 0 ≤ 2 * u - 1 by linarith) (sq_nonneg (u - 1))]

lemma abs_klFun_sub_quadratic_le {u : ℝ} (hu : 0 ≤ u) :
    |klFun u - (u - 1) ^ 2 / 2| ≤ 2 * |u - 1| ^ 3 := by
  by_cases hhalf : 1 / 2 ≤ u
  · let f (t : ℝ) : ℝ := klFun t - (t - 1) ^ 2 / 2
    let s : Set ℝ := Icc (min 1 u) (max 1 u)
    have hs (t : ℝ) (ht : t ∈ s) : 1 / 2 ≤ t :=
      le_trans (le_min (by norm_num) hhalf) ht.1
    have hderiv (t : ℝ) (ht : t ∈ s) :
        HasDerivWithinAt f (Real.log t - (t - 1)) s t := by
      apply HasDerivAt.hasDerivWithinAt
      have ht0 : 0 < t := by linarith [hs t ht]
      convert (hasDerivAt_klFun ht0.ne').sub
        ((((hasDerivAt_id t).sub_const 1).pow 2).div_const 2) using 1 <;> try rfl
      simp [id]
    have hbound (t : ℝ) (ht : t ∈ s) :
        ‖Real.log t - (t - 1)‖ ≤ 2 * |u - 1| ^ 2 := by
      rw [Real.norm_eq_abs]
      apply (abs_log_sub_sub_one_le (hs t ht)).trans
      rw [← sq_abs (t - 1)]
      have htu : |t - 1| ≤ |u - 1| := by
        rcases le_total 1 u with h | h
        · have ht₁ := ht.1
          have ht₂ := ht.2
          change min 1 u ≤ t at ht₁
          change t ≤ max 1 u at ht₂
          rw [min_eq_left h] at ht₁
          rw [max_eq_right h] at ht₂
          rw [abs_of_nonneg (sub_nonneg.mpr ht₁), abs_of_nonneg (sub_nonneg.mpr h)]
          linarith
        · have ht₁ := ht.1
          have ht₂ := ht.2
          change min 1 u ≤ t at ht₁
          change t ≤ max 1 u at ht₂
          rw [min_eq_right h] at ht₁
          rw [max_eq_left h] at ht₂
          rw [abs_of_nonpos (sub_nonpos.mpr ht₂), abs_of_nonpos (sub_nonpos.mpr h)]
          linarith
      gcongr
    have hmvt := (convex_Icc (min 1 u) (max 1 u)).norm_image_sub_le_of_norm_hasDerivWithin_le
      hderiv hbound (show (1 : ℝ) ∈ s from ⟨min_le_left _ _, le_max_left _ _⟩)
      (show u ∈ s from ⟨min_le_right _ _, le_max_right _ _⟩)
    simpa [f, klFun_one, Real.norm_eq_abs, pow_succ, mul_assoc] using hmvt
  · have hupper : klFun u ≤ (u - 1) ^ 2 := by
      rcases eq_or_lt_of_le hu with rfl | hupos
      · simp [klFun_zero]
      have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hupos) hu
      unfold klFun
      nlinarith
    have hlower := klFun_nonneg hu
    have habs : 1 / 2 ≤ |u - 1| := by
      rw [abs_of_nonpos (by linarith)]
      linarith
    calc
      _ ≤ (u - 1) ^ 2 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
      _ ≤ _ := by
        rw [← sq_abs (u - 1), pow_succ]
        nlinarith [mul_nonneg (show 0 ≤ 2 * |u - 1| - 1 / 2 by linarith)
          (sq_nonneg |u - 1|)]

private lemma poisson_compare {x c : ℝ} {f g : ℕ → ℝ} (hx : 0 ≤ x)
    (hfg : ∀ n, |f n| ≤ g n) (hg : HasSum (fun n ↦ poissonTrans 0 x n * g n) c) :
    Summable (fun n ↦ poissonTrans 0 x n * f n) ∧
      |∑' n : ℕ, poissonTrans 0 x n * f n| ≤ c := by
  have h (n : ℕ) : ‖poissonTrans 0 x n * f n‖ ≤ poissonTrans 0 x n * g n := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (poisson_nonneg hx n)]
    exact mul_le_mul_of_nonneg_left (hfg n) (poisson_nonneg hx n)
  exact ⟨hg.summable.of_norm_bounded h, by simpa only [Real.norm_eq_abs] using tsum_of_norm_bounded hg h⟩

/-- Poisson expectations reproduce the limit of each convergent real sequence. -/
lemma poisson_tendsto_tsum_of_tendsto {a : ℕ → ℝ} {L : ℝ} (ha : Tendsto a atTop (𝓝 L)) :
    Tendsto (fun x : ℝ ↦ ∑' n : ℕ, poissonTrans 0 x n * a n) atTop (𝓝 L) := by
  have hdiff : Tendsto (fun n ↦ a n - L) atTop (𝓝 0) := by
    simpa only [sub_self] using ha.sub (tendsto_const_nhds (x := L))
  obtain ⟨M, hM⟩ := (Metric.isBounded_range_of_tendsto _ hdiff).exists_norm_le
  have hM' (n : ℕ) : |a n - L| ≤ M := by
    simpa only [Real.norm_eq_abs] using hM (a n - L) (mem_range_self n)
  have hM0 : 0 ≤ M := (abs_nonneg (a 0 - L)).trans (hM' 0)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ha (ε / 2) (by positivity)
  have hdecay : Tendsto (fun x : ℝ ↦ 4 * M / x) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_inv_atTop_zero : Tendsto (fun x : ℝ ↦ x⁻¹) atTop (𝓝 0)).const_mul (4 * M)
  filter_upwards [Filter.eventually_ge_atTop (2 * (N : ℝ) + 2),
    hdecay.eventually_lt_const (show 0 < ε / 2 by positivity)] with x hx hsmall
  have hx0 : 0 < x := by linarith [Nat.cast_nonneg (α := ℝ) N]
  have hbound (n : ℕ) : |a n - L| ≤ ε / 2 + (4 * M / x ^ 2) * ((n : ℝ) - x) ^ 2 := by
    by_cases hn : N ≤ n
    · have habs : |a n - L| < ε / 2 := by simpa [Real.dist_eq] using hN n hn
      have hp : 0 ≤ (4 * M / x ^ 2) * ((n : ℝ) - x) ^ 2 := by positivity
      linarith
    · have hn' : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast (le_of_lt (lt_of_not_ge hn))
      have ha : 0 ≤ x - 2 * (n : ℝ) := by linarith
      have hb : 0 ≤ 3 * x - 2 * (n : ℝ) := by linarith
      have hsq : x ^ 2 ≤ 4 * ((n : ℝ) - x) ^ 2 := by
        nlinarith [mul_nonneg ha hb]
      calc
        |a n - L| ≤ M := hM' n
        _ ≤ (4 * M / x ^ 2) * ((n : ℝ) - x) ^ 2 := by
          rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < x ^ 2)]
          nlinarith [mul_le_mul_of_nonneg_left hsq hM0]
        _ ≤ _ := by linarith
  have hs := ((poisson_hasSum_one hx0.le).mul_right (ε / 2)).add
    ((poisson_hasSum_variance hx0.le).mul_right (4 * M / x ^ 2))
  have hmajor : HasSum (fun n ↦ poissonTrans 0 x n *
      (ε / 2 + (4 * M / x ^ 2) * ((n : ℝ) - x) ^ 2)) (ε / 2 + 4 * M / x) := by
    convert hs using 1 <;> try rfl
    · ext n
      ring
    · field_simp
  have hcomp := poisson_compare hx0.le hbound hmajor
  have hconst := (poisson_hasSum_one hx0.le).mul_right L
  have hsum : HasSum (fun n ↦ poissonTrans 0 x n * a n)
      ((∑' n : ℕ, poissonTrans 0 x n * (a n - L)) + L) := by
    convert hcomp.1.hasSum.add hconst using 1 <;> try rfl
    · ext n
      ring
    · ring
  rw [Real.dist_eq, hsum.tsum_eq, add_sub_cancel_right]
  linarith [hcomp.2]

noncomputable def poissonStirlingTerm (n : ℕ) : ℝ :=
  if n = 0 then -(Real.log 2) / 2 else Real.log (Stirling.stirlingSeq n)

lemma poisson_stirling_term_tendsto :
    Tendsto poissonStirlingTerm atTop (𝓝 (Real.log (Real.sqrt Real.pi))) := by
  have hp : 0 < Real.sqrt Real.pi := by positivity
  have h := (Real.continuousAt_log hp.ne').tendsto.comp Stirling.tendsto_stirlingSeq_sqrt_pi
  refine h.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with n hn
  simp [poissonStirlingTerm, Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one hn)]

lemma poisson_stirling_expectation_tendsto :
    Tendsto (fun x : ℝ ↦ ∑' n : ℕ, poissonTrans 0 x n * poissonStirlingTerm n) atTop
      (𝓝 (Real.log (Real.sqrt Real.pi))) :=
  poisson_tendsto_tsum_of_tendsto poisson_stirling_term_tendsto


private noncomputable def standardizedCount (x : ℝ) (n : ℕ) : ℝ :=
  ((n : ℝ) - x) / Real.sqrt x

private lemma poisson_hasSum_standardized_second {x : ℝ} (hx : 0 < x) :
    HasSum (fun n ↦ poissonTrans 0 x n * standardizedCount x n ^ 2) 1 := by
  have h := (poisson_hasSum_variance hx.le).mul_right (x⁻¹)
  have hs : (Real.sqrt x) ^ 2 = x := Real.sq_sqrt hx.le
  convert h using 1 <;> try rfl
  · ext n
    rw [standardizedCount, div_pow, hs, div_eq_mul_inv, ← mul_assoc]
  · exact (mul_inv_cancel₀ hx.ne').symm

private lemma poisson_hasSum_standardized_fourth {x : ℝ} (hx : 0 < x) :
    HasSum (fun n ↦ poissonTrans 0 x n * standardizedCount x n ^ 4) (3 + x⁻¹) := by
  have h := (poisson_hasSum_fourthCentral hx.le).mul_right ((x ^ 2)⁻¹)
  have hs : (Real.sqrt x) ^ 4 = x ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, Real.sq_sqrt hx.le]
  convert h using 1 <;> try rfl
  · ext n
    rw [standardizedCount, div_pow, hs, div_eq_mul_inv, ← mul_assoc]
  · field_simp
    ring

private lemma poisson_kl_quadratic_error_bound {x : ℝ} (hx : 0 < x) (n : ℕ) :
    |x * klFun ((n : ℝ) / x) - standardizedCount x n ^ 2 / 2| ≤
      (2 / Real.sqrt x) * (standardizedCount x n ^ 2 + standardizedCount x n ^ 4) := by
  let z := standardizedCount x n
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have hs2 : (Real.sqrt x) ^ 2 = x := Real.sq_sqrt hx.le
  have hz : (n : ℝ) / x - 1 = z / Real.sqrt x := by
    rw [show z = ((n : ℝ) - x) / Real.sqrt x by rfl, div_div, ← pow_two, hs2]
    field_simp
  have hz2 : z ^ 2 = x * ((n : ℝ) / x - 1) ^ 2 := by
    rw [hz, div_pow, hs2]
    field_simp
  have habs : x * |(n : ℝ) / x - 1| ^ 3 = |z| ^ 3 / Real.sqrt x := by
    rw [hz, abs_div, abs_of_nonneg hs.le, div_pow, pow_succ (Real.sqrt x) 2, hs2]
    field_simp
  change |x * klFun ((n : ℝ) / x) - z ^ 2 / 2| ≤
    (2 / Real.sqrt x) * (z ^ 2 + z ^ 4)
  calc
    _ = |x * (klFun ((n : ℝ) / x) - ((n : ℝ) / x - 1) ^ 2 / 2)| := by
      rw [hz2]
      congr 1
      ring
    _ = x * |klFun ((n : ℝ) / x) - ((n : ℝ) / x - 1) ^ 2 / 2| := by
      rw [abs_mul, abs_of_pos hx]
    _ ≤ x * (2 * |(n : ℝ) / x - 1| ^ 3) :=
      mul_le_mul_of_nonneg_left (abs_klFun_sub_quadratic_le (by positivity)) hx.le
    _ = (2 / Real.sqrt x) * |z| ^ 3 := by
      rw [← mul_left_comm, habs]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have h : |z| ≤ 1 + |z| ^ 2 := by
        nlinarith [sq_nonneg (|z| - 1 / 2)]
      have h' := mul_le_mul_of_nonneg_right h (sq_nonneg |z|)
      have h4 : |z| ^ 4 = z ^ 4 := by
        rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, pow_mul, sq_abs]
      nlinarith only [h', sq_abs z, h4]

private lemma poisson_kl_quadratic_error_sum {x : ℝ} (hx : 0 < x) :
    Summable (fun n : ℕ ↦ poissonTrans 0 x n *
      (x * klFun ((n : ℝ) / x) - standardizedCount x n ^ 2 / 2)) ∧
    |∑' n : ℕ, poissonTrans 0 x n *
      (x * klFun ((n : ℝ) / x) - standardizedCount x n ^ 2 / 2)| ≤
        (2 / Real.sqrt x) * (4 + x⁻¹) := by
  have h := ((poisson_hasSum_standardized_second hx).add
    (poisson_hasSum_standardized_fourth hx)).mul_left (2 / Real.sqrt x)
  have hm : HasSum (fun n ↦ poissonTrans 0 x n *
      ((2 / Real.sqrt x) * (standardizedCount x n ^ 2 + standardizedCount x n ^ 4)))
      ((2 / Real.sqrt x) * (4 + x⁻¹)) := by
    convert h using 1 <;> try rfl
    · ext n
      ring
    · ring
  exact poisson_compare hx.le (poisson_kl_quadratic_error_bound hx) hm

private lemma poisson_kl_hasSum {x : ℝ} (hx : 0 < x) :
    HasSum (fun n : ℕ ↦ poissonTrans 0 x n * (x * klFun ((n : ℝ) / x)))
      ((∑' n : ℕ, poissonTrans 0 x n *
        (x * klFun ((n : ℝ) / x) - standardizedCount x n ^ 2 / 2)) + 1 / 2) := by
  have h := (poisson_kl_quadratic_error_sum hx).1.hasSum.add
    ((poisson_hasSum_standardized_second hx).mul_right (1 / 2))
  convert h using 1 <;> try rfl
  · ext n
    ring
  · ring

lemma poisson_kl_expectation_tendsto :
    Tendsto (fun x : ℝ ↦ ∑' n : ℕ, poissonTrans 0 x n * (x * klFun ((n : ℝ) / x)))
      atTop (𝓝 (1 / 2)) := by
  have hl : Tendsto (fun x : ℝ ↦ (2 / Real.sqrt x) * (4 + x⁻¹)) atTop (𝓝 0) := by
    have h₁ : Tendsto (fun x : ℝ ↦ 2 / Real.sqrt x) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using
        (tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop).const_mul 2
    have h₂ : Tendsto (fun x : ℝ ↦ 4 + x⁻¹) atTop (𝓝 4) := by
      simpa using
        (tendsto_inv_atTop_zero : Tendsto (fun x : ℝ ↦ x⁻¹) atTop (𝓝 0)).const_add 4
    simpa using h₁.mul h₂
  have hErr : Tendsto (fun x : ℝ ↦ ∑' n : ℕ, poissonTrans 0 x n *
      (x * klFun ((n : ℝ) / x) - standardizedCount x n ^ 2 / 2)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    apply squeeze_zero' (Filter.Eventually.of_forall fun x ↦ abs_nonneg _) ?_ hl
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
    exact (poisson_kl_quadratic_error_sum hx).2
  have hLimit : Tendsto (fun x : ℝ ↦ (∑' n : ℕ, poissonTrans 0 x n *
      (x * klFun ((n : ℝ) / x) - standardizedCount x n ^ 2 / 2)) + 1 / 2) atTop (𝓝 (1 / 2)) := by
    simpa only [zero_add] using hErr.add_const (1 / 2 : ℝ)
  apply hLimit.congr'
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
  exact (poisson_kl_hasSum hx).tsum_eq.symm



private lemma poisson_entropy_summand_eq {x : ℝ} (hx : 0 < x) (n : ℕ) :
    -Real.log (poissonTrans 0 x n) - Real.log x / 2 =
      x * klFun ((n : ℝ) / x) + Real.log (max (n : ℝ) 1 / x) / 2 +
        Real.log 2 / 2 + poissonStirlingTerm n := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp [poisson_log hx, klFun_zero, poissonStirlingTerm, one_div, Real.log_inv]
    ring
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast hn
  have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  rw [poisson_log hx, klFun_apply, poissonStirlingTerm, if_neg hn.ne',
    max_eq_left hn1, Real.log_div hn0.ne' hx.ne', Stirling.log_stirlingSeq_formula,
    Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hn0.ne',
    Real.log_div hn0.ne' (Real.exp_ne_zero 1), Real.log_exp]
  field_simp
  ring

lemma poisson_entropy_nats_hasSum {x : ℝ} (hx : 0 < x) :
    HasSum (fun n : ℕ ↦ poissonTrans 0 x n * (-Real.log (poissonTrans 0 x n)))
      (Real.log 2 * (∑' n : ℕ, negPLogP (poissonTrans 0 x n))) := by
  have h := (poisson_entropy_summable hx.le).hasSum.mul_left (Real.log 2)
  convert h using 1 <;> try rfl
  ext n
  rw [negPLogP, if_neg (not_le.mpr (poisson_pos hx n)), log2]
  have hlog : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  field_simp

private lemma poisson_log_ratio_summable {x : ℝ} (hx : 2 ≤ x) :
    Summable (fun n : ℕ ↦ poissonTrans 0 x n * Real.log (max (n : ℝ) 1 / x)) := by
  apply Summable.of_norm
  simpa only [Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (poisson_nonneg (by linarith : 0 ≤ x) _)] using (poisson_abs_log_ratio_sum_le hx).1

private lemma poisson_stirling_summable {x : ℝ} (hx : 0 ≤ x) :
    Summable (fun n : ℕ ↦ poissonTrans 0 x n * poissonStirlingTerm n) := by
  obtain ⟨M, hM⟩ := (Metric.isBounded_range_of_tendsto _ poisson_stirling_term_tendsto).exists_norm_le
  exact (poisson_compare hx
    (fun n ↦ by simpa only [Real.norm_eq_abs] using hM _ (mem_range_self n))
    ((poisson_hasSum_one hx).mul_right M)).1

private lemma poisson_entropy_eq {x : ℝ} (hx : 2 ≤ x) :
    Real.log 2 * (∑' n : ℕ, negPLogP (poissonTrans 0 x n)) - Real.log x / 2 =
      (∑' n : ℕ, poissonTrans 0 x n * (x * klFun ((n : ℝ) / x))) +
      (∑' n : ℕ, poissonTrans 0 x n * Real.log (max (n : ℝ) 1 / x)) / 2 +
      Real.log 2 / 2 + (∑' n : ℕ, poissonTrans 0 x n * poissonStirlingTerm n) := by
  have hx0 : 0 < x := by linarith
  have h₁ := (poisson_entropy_nats_hasSum hx0).sub
    ((poisson_hasSum_one hx0.le).mul_right (Real.log x / 2))
  have h₂ := ((((poisson_kl_hasSum hx0).summable.hasSum).add
    ((poisson_log_ratio_summable hx).hasSum.mul_right (1 / 2))).add
    ((poisson_hasSum_one hx0.le).mul_right (Real.log 2 / 2))).add
    (poisson_stirling_summable hx0.le).hasSum
  have heq : (fun n : ℕ ↦ poissonTrans 0 x n * (-Real.log (poissonTrans 0 x n)) -
      poissonTrans 0 x n * (Real.log x / 2)) =
    fun n : ℕ ↦ poissonTrans 0 x n * (x * klFun ((n : ℝ) / x)) +
      poissonTrans 0 x n * Real.log (max (n : ℝ) 1 / x) * (1 / 2) +
      poissonTrans 0 x n * (Real.log 2 / 2) + poissonTrans 0 x n * poissonStirlingTerm n := by
    ext n
    rw [← mul_sub, poisson_entropy_summand_eq hx0 n]
    ring
  rw [heq] at h₁
  have h := h₁.unique h₂
  simp only [one_mul] at h
  rw [h]
  ring

/-- The conditional entropy in the frozen statement, converted to nats, has the
sharp Poisson asymptotic at zero dark current. -/
lemma poisson_entropy_tendsto :
    Tendsto (fun x : ℝ ↦ Real.log 2 * (∑' n : ℕ, negPLogP (poissonTrans 0 x n)) -
      Real.log x / 2) atTop (𝓝 ((Real.log (2 * Real.pi) + 1) / 2)) := by
  have h := ((poisson_kl_expectation_tendsto.add
    (poisson_log_ratio_tendsto.div_const 2)).add_const (Real.log 2 / 2)).add
    poisson_stirling_expectation_tendsto
  have hconst : 1 / 2 + 0 / 2 + Real.log 2 / 2 + Real.log (Real.sqrt Real.pi) =
      (Real.log (2 * Real.pi) + 1) / 2 := by
    rw [Real.log_sqrt Real.pi_pos.le, Real.log_mul (by norm_num) Real.pi_ne_zero]
    ring
  rw [hconst] at h
  apply h.congr'
  filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with x hx
  exact (poisson_entropy_eq hx).symm

end PoissonCapacityLemmas
end

section
namespace PoissonCapacityLemmas

open OMA.S_itp_poisson_channel_discrete_capacity_original_square_root

/-- The Poisson relative-entropy series has its usual closed form, including
when its source is concentrated at zero. -/
theorem poisson_relative_hasSum {x z : ℝ} (hx : 0 ≤ x) (hxz : x ≤ z) :
    HasSum (fun y : ℕ => poissonTrans 0 x y *
      (Real.log (poissonTrans 0 x y) - Real.log (poissonTrans 0 z y)))
      (z - x + x * Real.log (x / z)) := by
  rcases hx.eq_or_lt with rfl | hxpos
  · simp only [sub_zero, zero_mul, add_zero]
    have h := (poisson_hasSum_one (x := 0) le_rfl).mul_right z
    rw [one_mul] at h
    apply h.congr_fun
    rintro (y | y) <;> simp [poisson_formula]
  · have hzpos := hxpos.trans_le hxz
    have h := ((poisson_hasSum_one hx).mul_right (z - x)).add
      ((poisson_hasSum_mean hx).mul_right (Real.log (x / z)))
    rw [one_mul] at h
    apply h.congr_fun
    intro y
    rw [poisson_log hxpos, poisson_log hzpos, Real.log_div hxpos.ne' hzpos.ne']
    ring

/-- Relative entropy in the direction from the smaller mean to the larger one
is bounded by three times the squared distance in square-root coordinates. -/
theorem poisson_relative_tsum_le {x z : ℝ} (hx : 0 ≤ x) (hxz : x ≤ z) :
    (∑' y : ℕ, poissonTrans 0 x y *
      (Real.log (poissonTrans 0 x y) - Real.log (poissonTrans 0 z y))) ≤
      3 * (Real.sqrt z - Real.sqrt x) ^ 2 := by
  rw [(poisson_relative_hasSum hx hxz).tsum_eq]
  rcases hx.eq_or_lt with rfl | hxpos
  · simp only [sub_zero, zero_mul, add_zero, Real.sqrt_zero, Real.sq_sqrt hxz]
    linarith
  · have hzpos := hxpos.trans_le hxz
    let s := Real.sqrt x
    let t := Real.sqrt z
    change z - x + x * Real.log (x / z) ≤ 3 * (t - s) ^ 2
    have hs : 0 < s := Real.sqrt_pos.2 hxpos
    have ht : 0 < t := Real.sqrt_pos.2 hzpos
    have hss : s ^ 2 = x := Real.sq_sqrt hx
    have htt : t ^ 2 = z := Real.sq_sqrt hzpos.le
    have hst : s ≤ t := Real.sqrt_le_sqrt hxz
    have hratio : x / z = (s / t) ^ 2 := by rw [div_pow, hss, htt]
    have hlog := Real.log_le_sub_one_of_pos (div_pos hs ht)
    have hdiv : s / t ≤ 1 := (div_le_one ht).2 hst
    calc
      _ = z - x + x * (2 * Real.log (s / t)) := by rw [hratio, Real.log_pow]; norm_num
      _ ≤ z - x + x * (2 * (s / t - 1)) := by gcongr
      _ = (t - s) ^ 2 * (1 + 2 * (s / t)) := by
        rw [← hss, ← htt]
        field_simp [ht.ne']
        ring
      _ ≤ (t - s) ^ 2 * 3 := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        linarith
      _ = _ := mul_comm _ _

end PoissonCapacityLemmas
end

section
open scoped BigOperators Topology
open Filter

namespace PoissonCapacityLemmas

open OMA.S_itp_poisson_channel_discrete_capacity_original_square_root

/-- A single Shannon entropy summand in nats. -/
noncomputable def entropyTerm (p : ℝ) : ℝ := -p * Real.log p

theorem entropyTerm_nonneg {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) :
    0 ≤ entropyTerm p :=
  mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hp) (Real.log_nonpos hp hp')

theorem negPLogP_eq_entropyTerm_div {p : ℝ} (hp : 0 ≤ p) :
    negPLogP p = entropyTerm p / Real.log 2 := by
  rcases hp.eq_or_lt with rfl | hp
  · simp [negPLogP, entropyTerm]
  · simp [negPLogP, hp.not_ge, log2, entropyTerm]
    ring

/-- A nonnegative summand of relative entropy, extended continuously at (p=0). -/
noncomputable def relativeTerm (p q : ℝ) : ℝ :=
  p * (Real.log p - Real.log q) - p + q

theorem relativeTerm_nonneg {p q : ℝ} (hp : 0 ≤ p) (hq : 0 < q) :
    0 ≤ relativeTerm p q := by
  rcases hp.eq_or_lt with rfl | hp
  · simpa [relativeTerm] using hq.le
  have h := Real.log_le_sub_one_of_pos (div_pos hq hp)
  rw [Real.log_div hq.ne' hp.ne'] at h
  have h' := mul_le_mul_of_nonneg_left h hp.le
  rw [show p * (q / p - 1) = q - p by field_simp] at h'
  unfold relativeTerm
  linarith

theorem entropyTerm_le_crossEntropy {p q : ℝ} (hp : 0 ≤ p) (hq : 0 < q) :
    entropyTerm p ≤ -p * Real.log q - p + q := by
  have h := relativeTerm_nonneg hp hq
  unfold relativeTerm at h
  unfold entropyTerm
  linarith

theorem entropyTerm_le_geometric {p : ℝ} (hp : 0 ≤ p) (y : ℕ) :
    entropyTerm p ≤ ((1 / 2 : ℝ) ^ y) + Real.log 2 * ((y : ℝ) * p) := by
  have h := entropyTerm_le_crossEntropy hp (show 0 < (1 / 2 : ℝ) ^ y by positivity)
  rw [Real.log_pow, Real.log_div one_ne_zero (by norm_num : (2 : ℝ) ≠ 0),
    Real.log_one, zero_sub] at h
  nlinarith

/-- Relative entropy with unit-mass cancellation performed pointwise. -/
noncomputable def countableRelativeEntropy (p q : ℕ → ℝ) : ℝ :=
  ∑' y, relativeTerm (p y) (q y)

/-- Relative entropy is convex in the first argument for a fixed positive reference. -/
theorem convexOn_relativeTerm (q : ℝ) :
    ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun p => relativeTerm p q) := by
  have h₁ : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun p : ℝ => p * Real.log p) :=
    Real.convexOn_mul_log
  have h₂ : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun p : ℝ => -(Real.log q + 1) * p + q) := by
    refine ⟨convex_Ici _, ?_⟩
    intro p _ r _ a b _ _ hab
    simp only [smul_eq_mul]
    calc
      -(Real.log q + 1) * (a * p + b * r) + q =
          -(Real.log q + 1) * (a * p + b * r) + (a + b) * q := by rw [hab, one_mul]
      _ = a * (-(Real.log q + 1) * p + q) + b * (-(Real.log q + 1) * r + q) :=
        by ring
      _ ≤ _ := le_rfl
  convert h₁.add h₂ using 1 <;> try rfl
  ext p
  simp only [Pi.add_apply, relativeTerm]
  ring

theorem relativeTerm_self (p : ℝ) : relativeTerm p p = 0 := by
  simp [relativeTerm]

theorem relativeTerm_mix_le {p q t : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    relativeTerm ((1 - t) * q + t * p) q ≤ t * relativeTerm p q := by
  simpa [smul_eq_mul, relativeTerm_self] using
    (convexOn_relativeTerm q).2 hq hp (sub_nonneg.mpr ht') ht (by ring : 1 - t + t = 1)

/-- A probability mass function on the nonnegative integers. -/
structure CountableLaw where
  pmf : ℕ → ℝ
  nonneg : ∀ y, 0 ≤ pmf y
  hasSum : HasSum pmf 1
  firstMoment : Summable (fun y : ℕ => (y : ℝ) * pmf y)

theorem CountableLaw.le_one (p : CountableLaw) (y : ℕ) : p.pmf y ≤ 1 := by
  rw [← p.hasSum.tsum_eq]
  exact p.hasSum.summable.le_tsum y (fun j _ => p.nonneg j)

noncomputable def countableEntropy (p : CountableLaw) : ℝ :=
  ∑' y, entropyTerm (p.pmf y)

theorem CountableLaw.entropySummable (p : CountableLaw) :
    Summable (fun y => entropyTerm (p.pmf y)) := by
  have h₁ := summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  have h₂ := p.firstMoment.mul_left (Real.log 2)
  exact (h₁.add h₂).of_nonneg_of_le
    (fun y => entropyTerm_nonneg (p.nonneg y) (p.le_one y))
    (fun y => entropyTerm_le_geometric (p.nonneg y) y)

noncomputable def mixLaw {k : ℕ} (w : ProbDist (Fin k))
    (p : Fin k → CountableLaw) : CountableLaw where
  pmf := fun y => ∑ i, w.pmf i * (p i).pmf y
  nonneg := fun y => Finset.sum_nonneg (fun i _ => mul_nonneg (w.nonneg i) ((p i).nonneg y))
  hasSum := by
    have h := hasSum_sum (s := (Finset.univ : Finset (Fin k)))
      (fun i _ => (p i).hasSum.mul_left (w.pmf i))
    simpa only [mul_one, w.sum_one] using h
  firstMoment := by
    simpa only [Finset.mul_sum, mul_left_comm] using
      (summable_sum (s := (Finset.univ : Finset (Fin k)))
        (fun i _ => (p i).firstMoment.mul_left (w.pmf i)))

noncomputable def countableMI {k : ℕ} (w : ProbDist (Fin k)) (p : Fin k → CountableLaw) : ℝ :=
  countableEntropy (mixLaw w p) - ∑ i, w.pmf i * countableEntropy (p i)

theorem countableEntropy_le_geometric (p : CountableLaw) :
    countableEntropy p ≤ 2 + Real.log 2 * (∑' y : ℕ, (y : ℝ) * p.pmf y) := by
  have h₁ := summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  have h₂ := p.firstMoment.mul_left (Real.log 2)
  calc
    countableEntropy p ≤ (∑' y : ℕ, ((1 / 2 : ℝ) ^ y + Real.log 2 * ((y : ℝ) * p.pmf y))) :=
      p.entropySummable.tsum_le_tsum (fun y => entropyTerm_le_geometric (p.nonneg y) y) (h₁.add h₂)
    _ = 2 + Real.log 2 * (∑' y : ℕ, (y : ℝ) * p.pmf y) := by
      rw [h₁.tsum_add h₂, tsum_geometric_of_lt_one (by norm_num) (by norm_num), tsum_mul_left]
      norm_num

theorem countableMI_le_entropy {k : ℕ} (w : ProbDist (Fin k))
    (p : Fin k → CountableLaw) :
    countableMI w p ≤ countableEntropy (mixLaw w p) :=
  sub_le_self _ (Finset.sum_nonneg (fun i _ =>
    mul_nonneg (w.nonneg i) (tsum_nonneg (fun y => entropyTerm_nonneg
      ((p i).nonneg y) ((p i).le_one y)))))

theorem relativeTerm_summable (p q : CountableLaw)
    (hlog : Summable (fun y => p.pmf y * Real.log (q.pmf y))) :
    Summable (fun y => relativeTerm (p.pmf y) (q.pmf y)) := by
  have h := ((p.entropySummable.neg.sub hlog).sub p.hasSum.summable).add q.hasSum.summable
  simpa only [relativeTerm, entropyTerm, neg_mul, neg_neg, mul_sub] using h

theorem countableRelativeEntropy_eq (p q : CountableLaw)
    (hlog : Summable (fun y => p.pmf y * Real.log (q.pmf y))) :
    countableRelativeEntropy p.pmf q.pmf =
      -countableEntropy p - ∑' y, p.pmf y * Real.log (q.pmf y) := by
  have hp := p.hasSum.summable
  have hq := q.hasSum.summable
  have he := p.entropySummable.neg
  unfold countableRelativeEntropy countableEntropy
  have h (y : ℕ) : relativeTerm (p.pmf y) (q.pmf y) =
      -entropyTerm (p.pmf y) - p.pmf y * Real.log (q.pmf y) - p.pmf y + q.pmf y := by
    unfold relativeTerm entropyTerm
    ring
  simp_rw [h]
  rw [((he.sub hlog).sub hp).tsum_add hq, (he.sub hlog).tsum_sub hp,
    he.tsum_sub hlog, tsum_neg, p.hasSum.tsum_eq, q.hasSum.tsum_eq]
  ring

/-- Shannon's output-reference identity for finite input and countable output. -/
theorem countableMI_eq_average_relative {k : ℕ} (w : ProbDist (Fin k))
    (p : Fin k → CountableLaw) (q : CountableLaw)
    (hlog : ∀ i, Summable (fun y => (p i).pmf y * Real.log (q.pmf y))) :
    countableMI w p =
      (∑ i, w.pmf i * countableRelativeEntropy (p i).pmf q.pmf) -
        countableRelativeEntropy (mixLaw w p).pmf q.pmf := by
  have hh : ∀ i : Fin k, Summable (fun y => w.pmf i * ((p i).pmf y * Real.log (q.pmf y))) :=
    fun i => (hlog i).mul_left _
  have heq (y : ℕ) :
      (mixLaw w p).pmf y * Real.log (q.pmf y) =
        ∑ i, w.pmf i * ((p i).pmf y * Real.log (q.pmf y)) := by
    simp only [mixLaw, Finset.sum_mul, mul_assoc]
  have hm : Summable (fun y => (mixLaw w p).pmf y * Real.log (q.pmf y)) := by
    simp_rw [heq]
    exact summable_sum (fun i _ => hh i)
  have ht :
      (∑' y, (mixLaw w p).pmf y * Real.log (q.pmf y)) =
        ∑ i, w.pmf i * ∑' y, (p i).pmf y * Real.log (q.pmf y) := by
    simp_rw [heq]
    rw [Summable.tsum_finsetSum (fun i _ => hh i)]
    simp_rw [tsum_mul_left]
  unfold countableMI
  rw [countableRelativeEntropy_eq _ _ hm, ht]
  simp_rw [fun i => countableRelativeEntropy_eq (p i) q (hlog i),
    mul_sub, Finset.sum_sub_distrib, mul_neg, Finset.sum_neg_distrib]
  ring

theorem sq_sqrt_sub_le_relativeTerm {p q : ℝ} (hp : 0 ≤ p) (hq : 0 < q) :
    (Real.sqrt p - Real.sqrt q) ^ 2 ≤ relativeTerm p q := by
  rcases hp.eq_or_lt with rfl | hp
  · simp [relativeTerm, Real.sq_sqrt hq.le]
  have hs := Real.sq_sqrt hp.le
  have ht := Real.sq_sqrt hq.le
  have hsp := Real.sqrt_pos.2 hp
  have hsq := Real.sqrt_pos.2 hq
  have h := Real.log_le_sub_one_of_pos (div_pos hsq hsp)
  rw [Real.log_div hsq.ne' hsp.ne', Real.log_sqrt hq.le, Real.log_sqrt hp.le] at h
  have hd := mul_le_mul_of_nonneg_left h (show 0 ≤ 2 * p by positivity)
  have hquot : p / Real.sqrt p = Real.sqrt p := (div_eq_iff hsp.ne').2 (by nlinarith)
  have hmul : p * (Real.sqrt q / Real.sqrt p) = Real.sqrt q * Real.sqrt p := by
    calc
      p * (Real.sqrt q / Real.sqrt p) = Real.sqrt q * (p / Real.sqrt p) := by ring
      _ = _ := by rw [hquot]
  rw [show 2 * p * (Real.sqrt q / Real.sqrt p - 1) =
      2 * (Real.sqrt q * Real.sqrt p) - 2 * p by rw [mul_sub, mul_assoc 2, hmul, mul_one]] at hd
  unfold relativeTerm
  nlinarith

theorem abs_sub_le_relativeTerm {p q ε : ℝ} (hp : 0 ≤ p) (hq : 0 < q) (hε : 0 < ε) :
    |p - q| ≤ ε * (p + q) + relativeTerm p q / (2 * ε) := by
  have hs := Real.sq_sqrt hp
  have ht := Real.sq_sqrt hq.le
  have hsum : 0 ≤ Real.sqrt p + Real.sqrt q := by positivity
  have hprod : |p - q| = |Real.sqrt p - Real.sqrt q| * (Real.sqrt p + Real.sqrt q) := by
    conv_lhs => rw [← hs, ← ht, sq_sub_sq, abs_mul, abs_of_nonneg hsum, mul_comm]
  have hsq := sq_nonneg (|Real.sqrt p - Real.sqrt q| - ε * (Real.sqrt p + Real.sqrt q))
  have hcross := sq_nonneg (Real.sqrt p - Real.sqrt q)
  have ha := sq_abs (Real.sqrt p - Real.sqrt q)
  have hrel := sq_sqrt_sub_le_relativeTerm hp hq
  have hε' := sq_nonneg ε
  have hu : (Real.sqrt p + Real.sqrt q) ^ 2 ≤ 2 * (p + q) := by nlinarith
  have hv := mul_le_mul_of_nonneg_left hu hε'
  rw [hprod]
  suffices h : |Real.sqrt p - Real.sqrt q| * (Real.sqrt p + Real.sqrt q) -
      ε * (p + q) ≤ relativeTerm p q / (2 * ε) by linarith
  apply (le_div_iff₀ (show 0 < 2 * ε by positivity)).2
  nlinarith

/-- A convenient countable form of Pinsker's implication, with an adjustable parameter. -/
theorem countableL1_le_relativeEntropy (p q : CountableLaw)
    (hq : ∀ y, 0 < q.pmf y)
    (hlog : Summable (fun y => p.pmf y * Real.log (q.pmf y))) {ε : ℝ} (hε : 0 < ε) :
    (∑' y, |p.pmf y - q.pmf y|) ≤
      2 * ε + countableRelativeEntropy p.pmf q.pmf / (2 * ε) := by
  have hp := p.hasSum.summable
  have hq' := q.hasSum.summable
  have hr := relativeTerm_summable p q hlog
  have h := (hp.add hq').mul_left ε
  have h₁ := (hp.sub hq').norm
  calc
    (∑' y, |p.pmf y - q.pmf y|) ≤
        (∑' y, (ε * (p.pmf y + q.pmf y) + relativeTerm (p.pmf y) (q.pmf y) / (2 * ε))) :=
      (by simpa only [Real.norm_eq_abs] using h₁ : Summable _).tsum_le_tsum
        (fun y => abs_sub_le_relativeTerm (p.nonneg y) (hq y) hε)
        (h.add (hr.div_const _))
    _ = _ := by
      rw [h.tsum_add (hr.div_const _), tsum_mul_left, hp.tsum_add hq', tsum_div_const,
        p.hasSum.tsum_eq, q.hasSum.tsum_eq, countableRelativeEntropy]
      ring

theorem relativeTerm_mix_hasDerivAt {p q : ℝ} (hq : 0 < q) :
    HasDerivAt (fun t : ℝ => relativeTerm ((1 - t) * q + t * p) q) 0 0 := by
  have hm : HasDerivAt (fun t : ℝ => (1 - t) * q + t * p) (p - q) 0 := by
    convert (((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hasDerivAt_id 0)).mul_const q).add
      ((hasDerivAt_id (0 : ℝ)).mul_const p) using 1 <;> try rfl
    ring
  have he : HasDerivAt (fun r : ℝ => r * Real.log r) (Real.log q + 1) q :=
    Real.hasDerivAt_mul_log hq.ne'
  have ha : HasDerivAt (fun r : ℝ => -(Real.log q + 1) * r + q)
      (-(Real.log q + 1)) q := by
    simpa using ((hasDerivAt_id q).const_mul (-(Real.log q + 1))).add_const q
  have hb : HasDerivAt (fun r : ℝ => relativeTerm r q) 0 q := by
    convert he.add ha using 1 <;> try rfl
    · ext r
      simp only [relativeTerm, Pi.add_apply]
      ring
    · ring
  have hb' : HasDerivAt (fun r : ℝ => relativeTerm r q) 0 ((1 - (0 : ℝ)) * q + 0 * p) := by
    simpa using hb
  simpa [Function.comp_def] using hb'.comp (0 : ℝ) hm

theorem countableRelativeEntropy_mix_slope {p q : CountableLaw}
    (hq : ∀ y, 0 < q.pmf y)
    (hlog : Summable (fun y => p.pmf y * Real.log (q.pmf y))) :
    Tendsto
      (fun t : ℝ =>
        countableRelativeEntropy (fun y => (1 - t) * q.pmf y + t * p.pmf y) q.pmf / t)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hpoint (y : ℕ) : Tendsto
      (fun t : ℝ => relativeTerm ((1 - t) * q.pmf y + t * p.pmf y) (q.pmf y) / t)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa [relativeTerm_self, div_eq_inv_mul] using
      (relativeTerm_mix_hasDerivAt (p := p.pmf y) (hq y)).tendsto_slope_zero_right
  have hbound : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), ∀ y : ℕ,
      ‖relativeTerm ((1 - t) * q.pmf y + t * p.pmf y) (q.pmf y) / t‖ ≤
        relativeTerm (p.pmf y) (q.pmf y) := by
    have hi : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t ∈ Set.Ioc (0 : ℝ) 1 :=
      Ioc_mem_nhdsGT (by norm_num)
    filter_upwards [hi] with t ht y
    have hm := add_nonneg
      (mul_nonneg (sub_nonneg.mpr ht.2) (q.nonneg y)) (mul_nonneg ht.1.le (p.nonneg y))
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (relativeTerm_nonneg hm (hq y)) ht.1.le)]
    refine (div_le_iff₀ ht.1).2 ?_
    calc
      _ ≤ t * relativeTerm (p.pmf y) (q.pmf y) :=
        relativeTerm_mix_le (p.nonneg y) (q.nonneg y) ht.1.le ht.2
      _ = _ := mul_comm _ _
  simpa [countableRelativeEntropy, tsum_div_const] using
    (tendsto_tsum_of_dominated_convergence (relativeTerm_summable p q hlog) hpoint hbound)

noncomputable def appendLaw {k : ℕ} (w : ProbDist (Fin k)) (t : ℝ)
    (ht : 0 ≤ t) (ht' : t ≤ 1) : ProbDist (Fin (k + 1)) where
  pmf := Fin.lastCases t (fun i => (1 - t) * w.pmf i)
  nonneg := by
    intro j
    refine Fin.lastCases (motive := fun i : Fin (k+1) => (0 : ℝ) ≤
      Fin.lastCases (motive := fun _ => ℝ) t (fun a => (1 - t) * w.pmf a) i)
      ?_ (fun i => ?_) j
    · simpa using ht
    · simpa using mul_nonneg (sub_nonneg.mpr ht') (w.nonneg i)
  sum_one := by
    simp [Fin.sum_univ_castSucc, ← Finset.mul_sum, w.sum_one]

theorem mixLaw_appendLaw_pmf {k : ℕ} (w : ProbDist (Fin k)) (p : Fin k → CountableLaw)
    (r : CountableLaw) (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) (y : ℕ) :
    (mixLaw (appendLaw w t ht ht') (Fin.lastCases r p)).pmf y =
      (1 - t) * (mixLaw w p).pmf y + t * r.pmf y := by
  simp [mixLaw, appendLaw, Fin.sum_univ_castSucc, mul_assoc, Finset.mul_sum]

/-- An optimal finite input admits no improving one-point perturbation. -/
theorem relativeEntropy_le_of_optimal {k : ℕ} (w : ProbDist (Fin k))
    (p : Fin k → CountableLaw) (r : CountableLaw)
    (hq : ∀ y, 0 < (mixLaw w p).pmf y)
    (hlog : ∀ i, Summable (fun y => (p i).pmf y * Real.log ((mixLaw w p).pmf y)))
    (hr : Summable (fun y => r.pmf y * Real.log ((mixLaw w p).pmf y)))
    (hopt : ∀ (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1),
      countableMI (appendLaw w t ht ht') (Fin.lastCases r p) ≤ countableMI w p) :
    countableRelativeEntropy r.pmf (mixLaw w p).pmf ≤ countableMI w p := by
  let q := mixLaw w p
  have hc : countableMI w p = ∑ i, w.pmf i * countableRelativeEntropy (p i).pmf q.pmf := by
    rw [countableMI_eq_average_relative w p q hlog]
    simp [q, countableRelativeEntropy, relativeTerm_self]
  have hstep (t : ℝ) (ht : 0 < t) (ht' : t ≤ 1) :
      countableRelativeEntropy r.pmf q.pmf - countableMI w p ≤
        countableRelativeEntropy (fun y => (1 - t) * q.pmf y + t * r.pmf y) q.pmf / t := by
    have h := hopt t ht.le ht'
    have hs (i : Fin (k+1)) : Summable
        (fun y => (Fin.lastCases (motive := fun _ => CountableLaw) r p i).pmf y * Real.log (q.pmf y)) := by
      refine Fin.lastCases (motive := fun i => Summable
        (fun y => (Fin.lastCases (motive := fun _ => CountableLaw) r p i).pmf y * Real.log (q.pmf y))) ?_ (fun j => ?_) i
      · simpa using hr
      · simpa using hlog j
    rw [countableMI_eq_average_relative _ _ q hs] at h
    have hm : (mixLaw (appendLaw w t ht.le ht') (Fin.lastCases r p)).pmf =
        (fun y => (1 - t) * q.pmf y + t * r.pmf y) :=
      funext (mixLaw_appendLaw_pmf w p r t ht.le ht')
    rw [hm] at h
    simp only [Fin.sum_univ_castSucc, appendLaw, Fin.lastCases_castSucc, Fin.lastCases_last,
      mul_assoc, ← Finset.mul_sum] at h
    rw [← hc] at h
    apply (le_div_iff₀ ht).2
    linarith
  have he : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), countableRelativeEntropy r.pmf q.pmf - countableMI w p ≤
        countableRelativeEntropy (fun y => (1 - t) * q.pmf y + t * r.pmf y) q.pmf / t := by
    filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
    exact hstep t ht.1 ht.2
  have hh := ge_of_tendsto (countableRelativeEntropy_mix_slope (p := r) (q := q) hq hr) he
  linarith

end PoissonCapacityLemmas
end

section
open scoped BigOperators

namespace PoissonCapacityLemmas

open OMA.S_itp_poisson_channel_discrete_capacity_original_square_root

/-- The frozen zero-dark-current row, equipped with the countable-law hypotheses. -/
noncomputable def poissonLaw (x : ℝ) (hx : 0 ≤ x) : CountableLaw where
  pmf := poissonTrans 0 x
  nonneg := poisson_nonneg hx
  hasSum := poisson_hasSum_one hx
  firstMoment := by simpa only [mul_comm] using (poisson_hasSum_mean hx).summable

noncomputable def poissonRows {k : ℕ} (pts : Fin k → ℝ) (h : ∀ i, 0 ≤ pts i) :
    Fin k → CountableLaw := fun i => poissonLaw (pts i) (h i)

theorem countableMI_eq_frozen {k : ℕ} (pts : Fin k → ℝ) (h : ∀ i, 0 ≤ pts i)
    (w : ProbDist (Fin k)) :
    countableMI w (poissonRows pts h) = Real.log 2 * dtpcDiscreteMI 0 k pts w := by
  have hb : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  let p := poissonRows pts h
  let q := mixLaw w p
  change countableMI w p = Real.log 2 *
    ((∑' y, negPLogP (q.pmf y)) - ∑ i, w.pmf i * ∑' y, negPLogP ((p i).pmf y))
  simp_rw [fun y => negPLogP_eq_entropyTerm_div (q.nonneg y),
    fun (i : Fin k) y => negPLogP_eq_entropyTerm_div ((p i).nonneg y), tsum_div_const,
    ← mul_div_assoc, ← Finset.sum_div]
  unfold countableMI countableEntropy
  field_simp
  rfl

theorem poissonRows_mean_le {k : ℕ} (pts : Fin k → ℝ)
    (h : ∀ i, 0 ≤ pts i) (w : ProbDist (Fin k)) {A : ℝ} (hA : ∀ i, pts i ≤ A) :
    (∑' y : ℕ, (y : ℝ) * (mixLaw w (poissonRows pts h)).pmf y) ≤ A := by
  have hmean (i : Fin k) := (poisson_hasSum_mean (h i)).mul_left (w.pmf i)
  have hsum := hasSum_sum (s := (Finset.univ : Finset (Fin k))) (fun i _ => hmean i)
  have hm (y : ℕ) : (y : ℝ) * (mixLaw w (poissonRows pts h)).pmf y =
      ∑ i, w.pmf i * (poissonTrans 0 (pts i) y * (y : ℝ)) := by
    simp only [mixLaw, poissonRows, poissonLaw, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  simp_rw [hm]
  rw [hsum.tsum_eq]
  calc
    _ ≤ ∑ i, w.pmf i * A :=
      Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hA i) (w.nonneg i))
    _ = A := by rw [← Finset.sum_mul, w.sum_one, one_mul]

theorem poissonRows_peak_mean {k : ℕ} (pts : Fin k → ℝ) (w : ProbDist (Fin k))
    {A : ℝ} (hA : ∀ i, pts i ≤ A) : (∑ i, w.pmf i * pts i) ≤ A := by
  calc
    _ ≤ ∑ i, w.pmf i * A :=
      Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hA i) (w.nonneg i))
    _ = A := by rw [← Finset.sum_mul, w.sum_one, one_mul]

theorem frozenMI_le_bound {k : ℕ} (pts : Fin k → ℝ) (w : ProbDist (Fin k))
    {A : ℝ} (h : ∀ i, 0 ≤ pts i ∧ pts i ≤ A) :
    dtpcDiscreteMI 0 k pts w ≤ (2 + Real.log 2 * A) / Real.log 2 := by
  have hb := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  let hn : ∀ i, 0 ≤ pts i := fun i => (h i).1
  apply (le_div_iff₀ hb).2
  rw [mul_comm, ← countableMI_eq_frozen pts hn w]
  exact (countableMI_le_entropy _ _).trans <|
    (countableEntropy_le_geometric _).trans <|
      add_le_add_right (mul_le_mul_of_nonneg_left
        (poissonRows_mean_le pts hn w (fun i => (h i).2)) hb.le) 2

theorem frozen_feasible_le_capacity {k : ℕ} (pts : Fin k → ℝ) (w : ProbDist (Fin k))
    {A : ℝ} (h : ∀ i, 0 ≤ pts i ∧ pts i ≤ A) :
    dtpcDiscreteMI 0 k pts w ≤ dtpcCapacity 0 A A := by
  unfold dtpcCapacity
  apply le_csSup
  · refine ⟨(2 + Real.log 2 * A) / Real.log 2, ?_⟩
    rintro _ ⟨j, ps, v, hp, _, rfl⟩
    exact frozenMI_le_bound ps v hp
  · exact ⟨k, pts, w, h, poissonRows_peak_mean pts w (fun i => (h i).2), rfl⟩

/-- Conjectural optimizers specialize to positive square peaks with zero dark current. -/
theorem poissonOutput_pos {k : ℕ} (pts : Fin k → ℝ) (h : ∀ i, 0 ≤ pts i)
    (w : ProbDist (Fin k)) (j : Fin k) (hw : 0 < w.pmf j) (hx : 0 < pts j) :
    ∀ y, 0 < (mixLaw w (poissonRows pts h)).pmf y := by
  intro y
  change 0 < ∑ i, w.pmf i * poissonTrans 0 (pts i) y
  exact (mul_pos hw (poisson_pos hx y)).trans_le
    (Finset.single_le_sum (fun i _ => mul_nonneg (w.nonneg i) (poisson_nonneg (h i) y))
      (Finset.mem_univ j))

theorem poissonLog_factorial_le_sq (y : ℕ) : Real.log (y.factorial : ℝ) ≤ (y : ℝ)^2 := by
  rcases y.eq_zero_or_pos with rfl | hy
  · norm_num
  have hy' : 0 < (y : ℝ) := by exact_mod_cast hy
  calc
    _ ≤ Real.log ((y : ℝ)^y) := Real.log_le_log (by positivity)
      (by exact_mod_cast Nat.factorial_le_pow y)
    _ = (y : ℝ) * Real.log y := Real.log_pow _ _
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hy') hy'.le]

theorem poisson_crossEntropy_summable_of_log_bound {x C : ℝ} (hx : 0 ≤ x) {q : ℕ → ℝ}
    (hq : ∀ y : ℕ, |Real.log (q y)| ≤ C * (1 + (y : ℝ) + (y : ℝ)^2)) :
    Summable (fun y => poissonTrans 0 x y * Real.log (q y)) := by
  have h₀ := (poisson_hasSum_one hx).summable
  have h₁ := (poisson_hasSum_mean hx).summable
  have h₂ := (poisson_hasSum_second hx).summable
  refine (((h₀.add h₁).add h₂).mul_left C).of_norm_bounded ?_
  intro y
  have hp := poisson_nonneg hx y
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hp]
  have hh := mul_le_mul_of_nonneg_left (hq y) hp
  convert hh using 1 <;> try rfl
  ring

theorem poissonOutput_crossEntropy_summable {k : ℕ} (pts : Fin k → ℝ)
    (h : ∀ i, 0 ≤ pts i) (w : ProbDist (Fin k))
    (j : Fin k) (hw : 0 < w.pmf j) (hx : 0 < pts j) {x : ℝ} (hx' : 0 ≤ x) :
    Summable (fun y => poissonTrans 0 x y *
      Real.log ((mixLaw w (poissonRows pts h)).pmf y)) := by
  let q := mixLaw w (poissonRows pts h)
  have hq := poissonOutput_pos pts h w j hw hx
  apply poisson_crossEntropy_summable_of_log_bound
    (C := |pts j - Real.log (w.pmf j)| + |Real.log (pts j)| + 1) hx'
  intro y
  have hdom : w.pmf j * poissonTrans 0 (pts j) y ≤ q.pmf y :=
    Finset.single_le_sum (fun i _ => mul_nonneg (w.nonneg i) (poisson_nonneg (h i) y))
      (Finset.mem_univ j)
  have hlog := Real.log_le_log (mul_pos hw (poisson_pos hx y)) hdom
  rw [Real.log_mul hw.ne' (poisson_pos hx y).ne', poisson_log hx] at hlog
  rw [abs_of_nonpos (Real.log_nonpos (hq y).le (q.le_one y))]
  have hy : 0 ≤ (y : ℝ) := by positivity
  have ha : 0 ≤ |pts j - Real.log (w.pmf j)| := abs_nonneg _
  have hb : 0 ≤ |Real.log (pts j)| := abs_nonneg _
  nlinarith [poissonLog_factorial_le_sq y, le_abs_self (pts j - Real.log (w.pmf j)),
    mul_le_mul_of_nonneg_left (neg_le_abs (Real.log (pts j))) hy,
    mul_nonneg ha hy, mul_nonneg ha (sq_nonneg (y : ℝ)),
    mul_nonneg hb (sq_nonneg (y : ℝ))]

theorem exists_positive_atom_of_MI_pos {k : ℕ} (pts : Fin k → ℝ)
    (h : ∀ i, 0 ≤ pts i) (w : ProbDist (Fin k))
    (hMI : 0 < countableMI w (poissonRows pts h)) :
    ∃ i, 0 < w.pmf i ∧ 0 < pts i := by
  by_contra! hn
  have hzero (i : Fin k) (hi : w.pmf i ≠ 0) : pts i = 0 :=
    le_antisymm (hn i ((w.nonneg i).lt_of_ne' hi)) (h i)
  have hp (i : Fin k) (hi : w.pmf i ≠ 0) : poissonRows pts h i = poissonLaw 0 le_rfl := by
    unfold poissonRows
    congr 1
    exact hzero i hi
  have hmix : mixLaw w (poissonRows pts h) = poissonLaw 0 le_rfl := by
    have he : (mixLaw w (poissonRows pts h)).pmf = (poissonLaw 0 le_rfl).pmf := by
      funext y
      change (∑ i, w.pmf i * (poissonRows pts h i).pmf y) = _
      rw [show (∑ i, w.pmf i * (poissonRows pts h i).pmf y) =
          ∑ i, w.pmf i * (poissonLaw 0 le_rfl).pmf y from
        Finset.sum_congr rfl (fun i _ => by by_cases hi : w.pmf i = 0 <;> simp [hi, hp])]
      rw [← Finset.sum_mul, w.sum_one, one_mul]
    have law_ext (p q : CountableLaw) (hp : p.pmf = q.pmf) : p = q := by
      cases p
      cases q
      cases hp
      rfl
    exact law_ext _ _ he
  have he : (∑ i, w.pmf i * countableEntropy (poissonRows pts h i)) =
      countableEntropy (poissonLaw 0 le_rfl) := by
    rw [show (∑ i, w.pmf i * countableEntropy (poissonRows pts h i)) =
        ∑ i, w.pmf i * countableEntropy (poissonLaw 0 le_rfl) from
      Finset.sum_congr rfl (fun i _ => by by_cases hi : w.pmf i = 0 <;> simp [hi, hp])]
    rw [← Finset.sum_mul, w.sum_one, one_mul]
  simp only [countableMI, hmix, he, sub_self, lt_irrefl] at hMI

/-- Every peak-feasible row satisfies the information-radius inequality at an optimizer. -/
theorem poisson_relative_le_capacity_of_optimal {k : ℕ} (pts : Fin k → ℝ)
    (w : ProbDist (Fin k)) {A : ℝ} (h : ∀ i, 0 ≤ pts i ∧ pts i ≤ A)
    (hopt : dtpcDiscreteMI 0 k pts w = dtpcCapacity 0 A A)
    (hpos : 0 < dtpcCapacity 0 A A) {x : ℝ} (hx : 0 ≤ x) (hxA : x ≤ A) :
    countableRelativeEntropy (poissonTrans 0 x)
      (mixLaw w (poissonRows pts (fun i => (h i).1))).pmf ≤
      Real.log 2 * dtpcCapacity 0 A A := by
  let hp : ∀ i, 0 ≤ pts i := fun i => (h i).1
  have he : countableMI w (poissonRows pts hp) = Real.log 2 * dtpcCapacity 0 A A := by
    rw [countableMI_eq_frozen, hopt]
  obtain ⟨j, hw, hj⟩ := exists_positive_atom_of_MI_pos pts hp w
    (by rw [he]; exact mul_pos (Real.log_pos (by norm_num)) hpos)
  rw [← he]
  refine relativeEntropy_le_of_optimal w (poissonRows pts hp) (poissonLaw x hx)
    (poissonOutput_pos pts hp w j hw hj) (fun i => ?_) (?_) ?_
  · exact poissonOutput_crossEntropy_summable pts hp w j hw hj (hp i)
  · exact poissonOutput_crossEntropy_summable pts hp w j hw hj hx
  · intro t ht ht'
    let ps : Fin (k+1) → ℝ := Fin.lastCases x pts
    have hs (i : Fin (k+1)) : 0 ≤ ps i ∧ ps i ≤ A := by
      refine Fin.lastCases (motive := fun i => 0 ≤ ps i ∧ ps i ≤ A) ?_ (fun j => ?_) i
      · simpa [ps] using And.intro hx hxA
      · simpa [ps] using h j
    have hr : Fin.lastCases (poissonLaw x hx) (poissonRows pts hp) =
        poissonRows ps (fun i => (hs i).1) := by
      funext i
      refine Fin.lastCases (motive := fun i => Fin.lastCases
        (motive := fun _ => CountableLaw) (poissonLaw x hx) (poissonRows pts hp) i =
        poissonRows ps (fun i => (hs i).1) i) ?_ (fun j => ?_) i
      · simp [ps, poissonRows]
      · simp [ps, poissonRows]
    rw [hr, countableMI_eq_frozen, he]
    exact mul_le_mul_of_nonneg_left (frozen_feasible_le_capacity ps _ hs)
      (Real.log_pos (by norm_num)).le

end PoissonCapacityLemmas
end

section
open scoped BigOperators
open Finset

namespace PoissonCapacityLemmas

open OMA.S_itp_poisson_channel_discrete_capacity_original_square_root

private noncomputable def signedRelative (p q : CountableLaw) (y : ℕ) : ℝ :=
  p.pmf y * (Real.log (p.pmf y) - Real.log (q.pmf y))

private theorem signedRelative_summable (p q : CountableLaw)
    (hlog : Summable (fun y => p.pmf y * Real.log (q.pmf y))) :
    Summable (signedRelative p q) := by
  apply (p.entropySummable.neg.sub hlog).congr
  intro y
  unfold signedRelative entropyTerm
  ring

private theorem countableRelativeEntropy_eq_signed (p q : CountableLaw)
    (hs : Summable (signedRelative p q)) :
    countableRelativeEntropy p.pmf q.pmf = ∑' y, signedRelative p q y := by
  change (∑' y, (signedRelative p q y - p.pmf y + q.pmf y)) = _
  rw [(hs.sub p.hasSum.summable).tsum_add q.hasSum.summable,
    hs.tsum_sub p.hasSum.summable, p.hasSum.tsum_eq, q.hasSum.tsum_eq]
  ring

private theorem optimal_row_relative_eq {k : ℕ} (w : ProbDist (Fin k))
    (p : Fin k → CountableLaw) (i : Fin k) (hi : 0 < w.pmf i)
    (hlog : ∀ j, Summable (fun y => (p j).pmf y * Real.log ((mixLaw w p).pmf y)))
    (hrows : ∀ j, countableRelativeEntropy (p j).pmf (mixLaw w p).pmf ≤ countableMI w p) :
    countableRelativeEntropy (p i).pmf (mixLaw w p).pmf = countableMI w p := by
  let d := fun j => countableRelativeEntropy (p j).pmf (mixLaw w p).pmf
  let C := countableMI w p
  change d i = C
  have havg : C = ∑ j, w.pmf j * d j := by
    change countableMI w p = _
    rw [countableMI_eq_average_relative w p (mixLaw w p) hlog]
    simp only [d, countableRelativeEntropy, relativeTerm_self, tsum_zero, sub_zero]
  have hsum : (∑ j, w.pmf j * (C - d j)) = 0 := by
    simp_rw [mul_sub, sum_sub_distrib, ← sum_mul, w.sum_one, one_mul, ← havg, sub_self]
  have hnonneg (j : Fin k) : 0 ≤ w.pmf j * (C - d j) :=
    mul_nonneg (w.nonneg j) (sub_nonneg.mpr (hrows j))
  have h := (single_le_sum (f := fun j => w.pmf j * (C - d j))
    (fun j _ => hnonneg j) (mem_univ i)).trans_eq hsum
  have hzero : w.pmf i * (C - d i) = 0 := le_antisymm h (hnonneg i)
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left hi.ne')).symm

/-- Jensen's inequality applied to a finite weighted part of a positive output law. -/
private theorem relativeEntropy_le_submixture {ι : Type*} (p q : CountableLaw)
    (r : ι → CountableLaw) (s : Finset ι) (a : ι → ℝ) (b : ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) (ha₁ : ∑ i ∈ s, a i = 1) (hb : 0 < b)
    (hpos : ∀ i ∈ s, ∀ y, 0 < p.pmf y → 0 < (r i).pmf y)
    (hq : ∀ y, 0 < q.pmf y)
    (hge : ∀ y, (∑ i ∈ s, a i * (b * (r i).pmf y)) ≤ q.pmf y)
    (hpq : Summable (signedRelative p q))
    (hpr : ∀ i ∈ s, Summable (signedRelative p (r i))) :
    countableRelativeEntropy p.pmf q.pmf ≤
      (∑ i ∈ s, a i * ∑' y, signedRelative p (r i) y) - Real.log b := by
  have hrow (y : ℕ) : signedRelative p q y ≤
      (∑ i ∈ s, a i * signedRelative p (r i) y) - p.pmf y * Real.log b := by
    rcases (p.nonneg y).eq_or_lt with hy | hy
    · simp [signedRelative, ← hy]
    have hab : ∀ i ∈ s, 0 < b * (r i).pmf y := fun i hi => mul_pos hb (hpos i hi y hy)
    have hm : 0 < ∑ i ∈ s, a i * (b * (r i).pmf y) := by
      obtain ⟨i, hi, hia⟩ : ∃ i ∈ s, 0 < a i := by
        by_contra! h
        have hz := sum_eq_zero (s := s) (f := a) (fun i hi => le_antisymm (h i hi) (ha i hi))
        rw [ha₁] at hz
        norm_num at hz
      exact (mul_pos hia (hab i hi)).trans_le
        (single_le_sum (f := fun i => a i * (b * (r i).pmf y))
          (fun j hj => mul_nonneg (ha j hj) (hab j hj).le) hi)
    have hj := (strictConcaveOn_log_Ioi.concaveOn.le_map_sum (t := s) (w := a)
      (p := fun i => b * (r i).pmf y) ha ha₁ (fun i hi => hab i hi))
    simp only [smul_eq_mul] at hj
    have hjq := hj.trans ((Real.log_le_log_iff hm (hq y)).2 (hge y))
    have hexpand : (∑ i ∈ s, a i * Real.log (b * (r i).pmf y)) =
        Real.log b + ∑ i ∈ s, a i * Real.log ((r i).pmf y) := by
      calc
        _ = ∑ i ∈ s, (a i * Real.log b + a i * Real.log ((r i).pmf y)) := by
          refine sum_congr rfl fun i hi => ?_
          rw [Real.log_mul hb.ne' (hpos i hi y hy).ne', mul_add]
        _ = _ := by rw [sum_add_distrib, ← sum_mul, ha₁, one_mul]
    rw [hexpand] at hjq
    have havg : (∑ i ∈ s, a i * signedRelative p (r i) y) =
        p.pmf y * (Real.log (p.pmf y) - ∑ i ∈ s, a i * Real.log ((r i).pmf y)) := by
      calc
        _ = p.pmf y * ∑ i ∈ s, a i * (Real.log (p.pmf y) - Real.log ((r i).pmf y)) := by
          rw [mul_sum]
          exact sum_congr rfl fun _ _ => by unfold signedRelative; ring
        _ = _ := by
          simp_rw [mul_sub, sum_sub_distrib, ← sum_mul, ha₁, one_mul]
          rw [mul_sub]
    rw [havg]
    unfold signedRelative
    have h := mul_le_mul_of_nonneg_left hjq hy.le
    linarith
  have hs (i : ι) (hi : i ∈ s) := (hpr i hi).mul_left (a i)
  have hf := summable_sum (s := s) (fun i hi => hs i hi)
  have hb' := p.hasSum.summable.mul_right (Real.log b)
  rw [countableRelativeEntropy_eq_signed p q hpq]
  calc
    _ ≤ ∑' y, ((∑ i ∈ s, a i * signedRelative p (r i) y) - p.pmf y * Real.log b) :=
      hpq.tsum_le_tsum hrow (hf.sub hb')
    _ = _ := by
      rw [hf.tsum_sub hb', Summable.tsum_finsetSum (fun i hi => hs i hi), tsum_mul_right,
        p.hasSum.tsum_eq, one_mul]
      simp_rw [tsum_mul_left]

/-- Mass of a unit cell in the square-root coordinate `2√x`. -/
noncomputable def poissonRootCellMass {k : ℕ} (pts : Fin k → ℝ) (w : ProbDist (Fin k))
    (j : ℤ) : ℝ := ∑ i ∈ univ.filter (fun i => ⌊2 * Real.sqrt (pts i)⌋ = j), w.pmf i

/-- A unit cell of an optimal root-coordinate input has mass at most `exp(3/4 - I)`.
The hypothesis `hrows` is the optimal output's divergence bound against every listed row. -/
theorem poissonRootCellMass_le {k : ℕ} (pts : Fin k → ℝ) (h : ∀ i, 0 ≤ pts i)
    (w : ProbDist (Fin k))
    (hq : ∀ y, 0 < (mixLaw w (poissonRows pts h)).pmf y)
    (hlog : ∀ i, Summable (fun y => poissonTrans 0 (pts i) y *
      Real.log ((mixLaw w (poissonRows pts h)).pmf y)))
    (hrows : ∀ i, countableRelativeEntropy (poissonRows pts h i).pmf
      (mixLaw w (poissonRows pts h)).pmf ≤ countableMI w (poissonRows pts h))
    (j : ℤ) : poissonRootCellMass pts w j ≤
      Real.exp ((3 / 4 : ℝ) - countableMI w (poissonRows pts h)) := by
  let r := poissonRows pts h
  let q := mixLaw w r
  let s := univ.filter (fun i => ⌊2 * Real.sqrt (pts i)⌋ = j ∧ 0 < w.pmf i)
  let b := ∑ i ∈ s, w.pmf i
  have hmem (i : Fin k) (hi : i ∈ s) : ⌊2 * Real.sqrt (pts i)⌋ = j ∧ 0 < w.pmf i :=
    (mem_filter.mp hi).2
  have b_eq : b = poissonRootCellMass pts w j := by
    apply sum_subset
    · intro i hi
      exact mem_filter.mpr ⟨mem_univ i, (hmem i hi).1⟩
    · intro i hi hni
      refine le_antisymm ?_ (w.nonneg i)
      exact le_of_not_gt fun hp => hni (mem_filter.mpr ⟨mem_univ i, (mem_filter.mp hi).2, hp⟩)
  rw [← b_eq]
  have hb₀ : 0 ≤ b := sum_nonneg fun i _ => w.nonneg i
  rcases hb₀.eq_or_lt with hb₀ | hb
  · rw [← hb₀]
    exact (Real.exp_pos _).le
  have hs : s.Nonempty := by
    by_contra hn
    have hm : s = ∅ := not_nonempty_iff_eq_empty.mp hn
    simp [b, hm] at hb
  obtain ⟨i, hi, hmin⟩ := exists_min_image s pts hs
  have hopt := optimal_row_relative_eq w r i (hmem i hi).2 hlog hrows
  let a := fun i => w.pmf i / b
  have ha (t : Fin k) (ht : t ∈ s) : 0 ≤ a t := div_nonneg (w.nonneg t) hb.le
  have ha₁ : ∑ t ∈ s, a t = 1 := by
    change (∑ t ∈ s, w.pmf t / b) = 1
    rw [← sum_div]
    exact div_self hb.ne'
  have hsupport (t : Fin k) (ht : t ∈ s) (y : ℕ) (hy : 0 < (r i).pmf y) :
      0 < (r t).pmf y := by
    change 0 < poissonTrans 0 (pts t) y
    match y with
    | 0 => simp [poisson_formula, Real.exp_pos]
    | n + 1 =>
      have hpi : 0 < pts i := by
        by_contra! hnp
        have hz : pts i = 0 := le_antisymm hnp (h i)
        change 0 < poissonTrans 0 (pts i) (n + 1) at hy
        simp [hz, poisson_formula] at hy
      exact poisson_pos (hpi.trans_le (hmin t ht)) _
  have hsub (y : ℕ) : (∑ t ∈ s, a t * (b * (r t).pmf y)) ≤ q.pmf y := by
    calc
      _ = ∑ t ∈ s, w.pmf t * (r t).pmf y := by
        refine sum_congr rfl fun t _ => ?_
        dsimp [a]
        field_simp [hb.ne']
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _)
        (fun t _ _ => mul_nonneg (w.nonneg t) ((r t).nonneg y))
  have hsig (t : Fin k) (ht : t ∈ s) : Summable (signedRelative (r i) (r t)) :=
    (poisson_relative_hasSum (h i) (hmin t ht)).summable
  have hrel := relativeEntropy_le_submixture (r i) q r s a b ha ha₁ hb hsupport hq hsub
    (signedRelative_summable _ _ (hlog i)) hsig
  have hdiv (t : Fin k) (ht : t ∈ s) : (∑' y, signedRelative (r i) (r t) y) ≤ (3 / 4 : ℝ) := by
    have hi' : (j : ℝ) ≤ 2 * Real.sqrt (pts i) := by
      simpa only [(hmem i hi).1] using Int.floor_le (2 * Real.sqrt (pts i))
    have ht' : 2 * Real.sqrt (pts t) < (j : ℝ) + 1 := by
      simpa only [(hmem t ht).1] using Int.lt_floor_add_one (2 * Real.sqrt (pts t))
    have hd := poisson_relative_tsum_le (h i) (hmin t ht)
    have hs₀ : 0 ≤ Real.sqrt (pts t) - Real.sqrt (pts i) :=
      sub_nonneg.mpr (Real.sqrt_le_sqrt (hmin t ht))
    have hs₁ : Real.sqrt (pts t) - Real.sqrt (pts i) ≤ 1 / 2 := by linarith
    have hsq := pow_le_pow_left₀ hs₀ hs₁ 2
    exact hd.trans (by nlinarith)
  have htotal : (∑ t ∈ s, a t * ∑' y, signedRelative (r i) (r t) y) ≤ (3 / 4 : ℝ) := by
    calc
      _ ≤ ∑ t ∈ s, a t * (3 / 4 : ℝ) :=
        sum_le_sum fun t ht => mul_le_mul_of_nonneg_left (hdiv t ht) (ha t ht)
      _ = _ := by rw [← sum_mul, ha₁, one_mul]
  change countableRelativeEntropy (r i).pmf q.pmf = countableMI w r at hopt
  rw [hopt] at hrel
  apply (Real.log_le_iff_le_exp hb).mp
  linarith

/-- An information lower bound of the form `log L - D` gives the uniform
inverse-scale bound on floor-cell masses. -/
theorem poissonRootCellMass_le_div {k : ℕ} {pts : Fin k → ℝ} {w : ProbDist (Fin k)}
    {I D L : ℝ} (hL : 0 < L) (hI : Real.log L - D ≤ I)
    (hcell : ∀ j : ℤ, poissonRootCellMass pts w j ≤ Real.exp ((3 / 4 : ℝ) - I))
    (j : ℤ) : poissonRootCellMass pts w j ≤ Real.exp ((3 / 4 : ℝ) + D) / L := by
  calc
    _ ≤ Real.exp ((3 / 4 : ℝ) - I) := hcell j
    _ ≤ Real.exp ((3 / 4 : ℝ) + D - Real.log L) := Real.exp_le_exp.mpr (by linarith)
    _ = _ := by rw [Real.exp_sub, Real.exp_log hL]

end PoissonCapacityLemmas
end

section
open Filter
open scoped BigOperators Topology

namespace PoissonCapacityLemmas

/-- Left endpoint of the transformed output cell for count `y`. -/
noncomputable def dualCellStart (y : ℕ) : ℝ := 2 * Real.sqrt (y : ℝ)

/-- Length of the transformed output cell for count `y`. -/
noncomputable def dualCellWidth (y : ℕ) : ℝ := dualCellStart (y + 1) - dualCellStart y

theorem dualCellStart_nonneg (y : ℕ) : 0 ≤ dualCellStart y := by
  unfold dualCellStart
  positivity

theorem dualCellStart_mono : Monotone dualCellStart := by
  intro j k h
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Nat.cast_le.mpr h)) (by norm_num)

theorem dualCellWidth_pos (y : ℕ) : 0 < dualCellWidth y := by
  unfold dualCellWidth dualCellStart
  have h := Real.sqrt_lt_sqrt (Nat.cast_nonneg y : 0 ≤ (y : ℝ))
    (by exact_mod_cast Nat.lt_succ_self y : (y : ℝ) < ((y + 1 : ℕ) : ℝ))
  linarith

theorem dualCellWidth_le_two (y : ℕ) : dualCellWidth y ≤ 2 := by
  have h : Real.sqrt ((y + 1 : ℕ) : ℝ) ≤ Real.sqrt (y : ℝ) + 1 := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt (y : ℝ) + 1)]
    apply Real.sqrt_le_sqrt
    push_cast
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg y : 0 ≤ (y : ℝ)), Real.sqrt_nonneg (y : ℝ)]
  unfold dualCellWidth dualCellStart
  linarith

@[simp]
theorem sum_dualCellWidth (n : ℕ) :
    ∑ y ∈ Finset.range n, dualCellWidth y = dualCellStart n := by
  induction n with
  | zero => simp [dualCellStart]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    simp [dualCellWidth]

@[simp]
theorem dualCellStart_sq (m : ℕ) : dualCellStart (m ^ 2) = 2 * (m : ℝ) := by
  simp [dualCellStart, Nat.cast_pow, Real.sqrt_sq, Nat.cast_nonneg]

/-- Discrete exponential envelope starting at the cutoff count `a`. -/
noncomputable def dualTail (a : ℕ) (b : ℝ) (y : ℕ) : ℝ :=
  Real.exp (-(max (dualCellStart y - dualCellStart a) 0) / b)

theorem dualTail_pos (a : ℕ) (b : ℝ) (y : ℕ) : 0 < dualTail a b y :=
  Real.exp_pos _

theorem dualTail_le_one (a : ℕ) {b : ℝ} (hb : 0 < b) (y : ℕ) :
    dualTail a b y ≤ 1 := by
  unfold dualTail
  rw [Real.exp_le_one_iff]
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (le_max_right _ _)) hb.le

theorem dualTail_eq_one {a y : ℕ} (h : y ≤ a) (b : ℝ) : dualTail a b y = 1 := by
  simp [dualTail, max_eq_right (sub_nonpos.mpr (dualCellStart_mono h))]

theorem dualTail_eq_exp {a y : ℕ} (h : a ≤ y) (b : ℝ) :
    dualTail a b y = Real.exp ((dualCellStart a - dualCellStart y) / b) := by
  unfold dualTail
  rw [max_eq_left (sub_nonneg.mpr (dualCellStart_mono h)), neg_sub]

/-- Unnormalized flat reference with controlled exponential tail. -/
noncomputable def dualBase (a : ℕ) (b : ℝ) (y : ℕ) : ℝ :=
  dualCellWidth y * dualTail a b y

theorem dualBase_pos (a : ℕ) (b : ℝ) (y : ℕ) : 0 < dualBase a b y :=
  mul_pos (dualCellWidth_pos y) (dualTail_pos a b y)

private theorem dualBase_telescoping {a y : ℕ} (hay : a ≤ y) {b : ℝ} (hb : 0 < b) :
    dualBase a b y ≤
      b * Real.exp (2 / b) * (dualTail a b y - dualTail a b (y + 1)) := by
  let w := dualCellWidth y
  let z := dualTail a b (y + 1)
  have hw : 0 ≤ w := (dualCellWidth_pos y).le
  have hz : 0 < z := dualTail_pos a b (y + 1)
  have hstep : dualTail a b y = Real.exp (w / b) * z := by
    rw [dualTail_eq_exp hay, show z = _ from dualTail_eq_exp (by omega : a ≤ y + 1) b,
      ← Real.exp_add]
    congr 1
    unfold w dualCellWidth
    ring
  have h₁ : w ≤ b * (Real.exp (w / b) - 1) := by
    have h : w / b ≤ Real.exp (w / b) - 1 := by linarith [Real.add_one_le_exp (w / b)]
    simpa [mul_comm] using (div_le_iff₀ hb).mp h
  have h₂ : Real.exp (w / b) ≤ Real.exp (2 / b) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (dualCellWidth_le_two y) hb.le)
  change w * dualTail a b y ≤ _
  rw [hstep]
  calc
    w * (Real.exp (w / b) * z) ≤ w * (Real.exp (2 / b) * z) := by gcongr
    _ ≤ (b * (Real.exp (w / b) - 1)) * (Real.exp (2 / b) * z) := by gcongr
    _ = _ := by ring

private theorem dualBase_le_prefix_add_telescoping (a y : ℕ) {b : ℝ} (hb : 0 < b) :
    dualBase a b y ≤ (if y < a then dualCellWidth y else 0) +
      b * Real.exp (2 / b) * (dualTail a b y - dualTail a b (y + 1)) := by
  by_cases hy : y < a
  · simp [hy, dualBase, dualTail_eq_one hy.le, dualTail_eq_one (by omega : y + 1 ≤ a)]
  · simpa [hy] using dualBase_telescoping (Nat.le_of_not_gt hy) hb

theorem dualBase_partial_sum_le (a n : ℕ) {b : ℝ} (hb : 0 < b) :
    ∑ y ∈ Finset.range n, dualBase a b y ≤ dualCellStart a + b * Real.exp (2 / b) := by
  classical
  have hp : (∑ y ∈ Finset.range n, if y < a then dualCellWidth y else 0) ≤ dualCellStart a := by
    rw [← Finset.sum_filter, ← sum_dualCellWidth]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro k hk
      simpa using (Finset.mem_filter.mp hk).2
    · intro k _ _
      exact (dualCellWidth_pos k).le
  have ht : (∑ y ∈ Finset.range n, (dualTail a b y - dualTail a b (y + 1))) ≤ 1 := by
    calc
      _ = dualTail a b 0 - dualTail a b n := by
        clear hp
        induction n with
        | zero => simp
        | succ n ih =>
          rw [Finset.sum_range_succ, ih]
          simp
      _ ≤ 1 := by
        rw [dualTail_eq_one (Nat.zero_le a)]
        linarith [dualTail_pos a b n]
  calc
    _ ≤ ∑ y ∈ Finset.range n, ((if y < a then dualCellWidth y else 0) +
        b * Real.exp (2 / b) * (dualTail a b y - dualTail a b (y + 1))) :=
      Finset.sum_le_sum (fun y _ => dualBase_le_prefix_add_telescoping a y hb)
    _ = (∑ y ∈ Finset.range n, if y < a then dualCellWidth y else 0) +
        b * Real.exp (2 / b) *
          (∑ y ∈ Finset.range n, (dualTail a b y - dualTail a b (y + 1))) := by
      rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ _ := by
      linarith [mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ b * Real.exp (2 / b))]

theorem dualBase_summable (a : ℕ) {b : ℝ} (hb : 0 < b) : Summable (dualBase a b) :=
  summable_of_sum_range_le (fun y => (dualBase_pos a b y).le)
    (fun n => dualBase_partial_sum_le a n hb)

theorem dualBase_total_le (a : ℕ) {b : ℝ} (hb : 0 < b) :
    ∑' y, dualBase a b y ≤ dualCellStart a + b * Real.exp (2 / b) :=
  (dualBase_summable a hb).tsum_le_of_sum_range_le (fun n => dualBase_partial_sum_le a n hb)

theorem dualBase_total_ge (a : ℕ) {b : ℝ} (hb : 0 < b) :
    dualCellStart a ≤ ∑' y, dualBase a b y := by
  rw [← sum_dualCellWidth a]
  calc
    _ = ∑ y ∈ Finset.range a, dualBase a b y := by
      apply Finset.sum_congr rfl
      intro y hy
      simp [dualBase, dualTail_eq_one (Nat.le_of_lt (Finset.mem_range.mp hy))]
    _ ≤ _ := (dualBase_summable a hb).sum_le_tsum _ (fun y _ => (dualBase_pos a b y).le)

/-- Reference weights with a fixed boost on the lowest counts. -/
noncomputable def dualWeight (a : ℕ) (b c : ℝ) (B y : ℕ) : ℝ :=
  dualBase a b y * Real.exp (if y ≤ B then c else 0)

theorem dualWeight_pos (a : ℕ) (b c : ℝ) (B y : ℕ) : 0 < dualWeight a b c B y :=
  mul_pos (dualBase_pos a b y) (Real.exp_pos _)

theorem dualBase_le_dualWeight (a : ℕ) (b : ℝ) {c : ℝ} (hc : 0 ≤ c) (B y : ℕ) :
    dualBase a b y ≤ dualWeight a b c B y := by
  unfold dualWeight
  have h : 1 ≤ Real.exp (if y ≤ B then c else 0) := by
    rw [Real.one_le_exp_iff]
    split <;> positivity
  simpa using mul_le_mul_of_nonneg_left h (dualBase_pos a b y).le

theorem dualWeight_le_exp_mul_base (a : ℕ) (b : ℝ) {c : ℝ} (hc : 0 ≤ c) (B y : ℕ) :
    dualWeight a b c B y ≤ Real.exp c * dualBase a b y := by
  unfold dualWeight
  rw [mul_comm (Real.exp c)]
  apply mul_le_mul_of_nonneg_left _ (dualBase_pos a b y).le
  rw [Real.exp_le_exp]
  split <;> linarith

theorem dualWeight_summable (a : ℕ) {b c : ℝ} (hb : 0 < b) (hc : 0 ≤ c) (B : ℕ) :
    Summable (dualWeight a b c B) :=
  (dualBase_summable a hb).mul_left (Real.exp c) |>.of_nonneg_of_le
    (fun y => (dualWeight_pos a b c B y).le) (dualWeight_le_exp_mul_base a b hc B)

/-- Normalizing constant for the flat-root reference count law. -/
noncomputable def dualZ (a : ℕ) (b c : ℝ) (B : ℕ) : ℝ :=
  ∑' y, dualWeight a b c B y

theorem dualZ_pos (a : ℕ) {b c : ℝ} (hb : 0 < b) (hc : 0 ≤ c) (B : ℕ) :
    0 < dualZ a b c B :=
  (dualWeight_pos a b c B 0).trans_le
    ((dualWeight_summable a hb hc B).le_tsum 0 (fun y _ => (dualWeight_pos a b c B y).le))

theorem dualZ_ge (a : ℕ) {b c : ℝ} (hb : 0 < b) (hc : 0 ≤ c) (B : ℕ) :
    dualCellStart a ≤ dualZ a b c B :=
  (dualBase_total_ge a hb).trans ((dualBase_summable a hb).tsum_le_tsum
    (dualBase_le_dualWeight a b hc B) (dualWeight_summable a hb hc B))

noncomputable def dualPrefix (a y : ℕ) : ℝ :=
  if y < a then dualCellWidth y else 0

theorem dualPrefix_nonneg (a y : ℕ) : 0 ≤ dualPrefix a y := by
  unfold dualPrefix
  split
  · exact (dualCellWidth_pos y).le
  · exact le_rfl

theorem dualPrefix_le_dualWeight (a : ℕ) (b : ℝ) {c : ℝ} (hc : 0 ≤ c) (B y : ℕ) :
    dualPrefix a y ≤ dualWeight a b c B y := by
  apply le_trans _ (dualBase_le_dualWeight a b hc B y)
  unfold dualPrefix
  split
  · rename_i hy
    simp [dualBase, dualTail_eq_one hy.le]
  · exact (dualBase_pos a b y).le

theorem dualPrefix_summable (a : ℕ) : Summable (dualPrefix a) :=
  summable_of_ne_finset_zero (s := Finset.range a) (fun y hy => by
    simp [dualPrefix, show ¬ y < a by simpa using hy])

theorem dualPrefix_tsum (a : ℕ) : ∑' y, dualPrefix a y = dualCellStart a := by
  rw [tsum_eq_sum (s := Finset.range a) (by
      intro y hy
      simp [dualPrefix, show ¬ y < a by simpa using hy])]
  rw [← sum_dualCellWidth a]
  exact Finset.sum_congr rfl (fun y hy => by simp [dualPrefix, Finset.mem_range.mp hy])

theorem dualZ_le (a : ℕ) {b c : ℝ} (hb : 0 < b) (hc : 0 ≤ c) (B : ℕ) :
    dualZ a b c B ≤ dualCellStart a + b * Real.exp (2 / b) +
      Real.exp c * dualCellStart (B + 1) := by
  have hh (y : ℕ) :
      dualWeight a b c B y ≤ dualBase a b y + Real.exp c * dualPrefix (B + 1) y := by
    by_cases hy : y ≤ B
    · rw [dualWeight, if_pos hy, dualPrefix, if_pos (Nat.lt_succ_of_le hy)]
      have h₂ : dualBase a b y ≤ dualCellWidth y := by
        simpa [dualBase] using mul_le_mul_of_nonneg_left
          (dualTail_le_one a hb y) (dualCellWidth_pos y).le
      nlinarith [mul_le_mul_of_nonneg_right h₂ (Real.exp_pos c).le, dualBase_pos a b y]
    · simp [dualWeight, hy, dualPrefix, show ¬ y < B + 1 by omega]
  have hs := dualBase_summable a hb
  have hp := (dualPrefix_summable (B + 1)).mul_left (Real.exp c)
  calc
    _ ≤ ∑' y, (dualBase a b y + Real.exp c * dualPrefix (B + 1) y) :=
      (dualWeight_summable a hb hc B).tsum_le_tsum hh (hs.add hp)
    _ = (∑' y, dualBase a b y) + Real.exp c * dualCellStart (B + 1) := by
      rw [hs.tsum_add hp, tsum_mul_left, dualPrefix_tsum]
    _ ≤ _ := add_le_add_left (dualBase_total_le a hb) _

/-- Normalized reference count law with a strictly positive tail. -/
noncomputable def dualPmf (a : ℕ) (b c : ℝ) (B y : ℕ) : ℝ :=
  dualWeight a b c B y / dualZ a b c B

theorem dualPmf_pos (a : ℕ) {b c : ℝ} (hb : 0 < b) (hc : 0 ≤ c) (B y : ℕ) :
    0 < dualPmf a b c B y :=
  div_pos (dualWeight_pos a b c B y) (dualZ_pos a hb hc B)

theorem dualPmf_hasSum_one (a : ℕ) {b c : ℝ} (hb : 0 < b) (hc : 0 ≤ c) (B : ℕ) :
    HasSum (dualPmf a b c B) 1 := by
  have hs := (dualWeight_summable a hb hc B).hasSum.div_const (dualZ a b c B)
  change HasSum (dualPmf a b c B) (dualZ a b c B / dualZ a b c B) at hs
  rwa [div_self (dualZ_pos a hb hc B).ne'] at hs

/-- Count law induced by a uniform draw in the square-root coordinate. -/
noncomputable def dualFlatPmf (a y : ℕ) : ℝ := dualPrefix a y / dualCellStart a

theorem dualPmf_log (a : ℕ) {b c : ℝ} (hb : 0 < b) (hc : 0 ≤ c) (B y : ℕ) :
    Real.log (dualPmf a b c B y) = Real.log (dualCellWidth y) -
      max (dualCellStart y - dualCellStart a) 0 / b +
      (if y ≤ B then c else 0) - Real.log (dualZ a b c B) := by
  rw [dualPmf, Real.log_div (dualWeight_pos a b c B y).ne' (dualZ_pos a hb hc B).ne',
    dualWeight, Real.log_mul (dualBase_pos a b y).ne' (Real.exp_pos _).ne', Real.log_exp,
    dualBase, Real.log_mul (dualCellWidth_pos y).ne' (dualTail_pos a b y).ne', dualTail,
    Real.log_exp, neg_div]
  ring

/-- The reference weights have a finite first count moment. -/
theorem dualWeight_firstMoment (a : ℕ) {b c : ℝ} (hb : 0 < b) (hc : 0 ≤ c) (B : ℕ) :
    Summable (fun y : ℕ => (y : ℝ) * dualWeight a b c B y) := by
  have hb' : 0 < 2 * b := by positivity
  let C := Real.exp c * (2 * b ^ 2 * Real.exp (dualCellStart a / (2 * b)))
  have hC : 0 ≤ C := by unfold C; positivity
  apply ((dualBase_summable a hb').mul_left C).of_nonneg_of_le
  · intro y
    exact mul_nonneg (Nat.cast_nonneg y) (dualWeight_pos a b c B y).le
  · intro y
    have ht := Real.pow_div_factorial_le_exp (dualCellStart y / (2 * b))
      (div_nonneg (dualCellStart_nonneg y) hb'.le) 2
    have hs : (dualCellStart y / (2 * b)) ^ 2 / ((2 : ℕ).factorial : ℝ) =
        (y : ℝ) / (2 * b ^ 2) := by
      rw [div_pow]
      simp only [dualCellStart, mul_pow, Real.sq_sqrt (Nat.cast_nonneg y : 0 ≤ (y : ℝ))]
      norm_num
      ring
    rw [hs] at ht
    have hpoly : (y : ℝ) ≤ 2 * b ^ 2 * Real.exp (dualCellStart y / (2 * b)) := by
      simpa only [mul_comm] using (div_le_iff₀ (by positivity : 0 < 2 * b ^ 2)).mp ht
    have htail : dualTail a b y ≤ Real.exp (-dualCellStart y / (2 * b)) *
        Real.exp (dualCellStart a / (2 * b)) * dualTail a (2 * b) y := by
      simp only [dualTail, ← Real.exp_add, Real.exp_le_exp]
      have hh : dualCellStart y - dualCellStart a ≤ max (dualCellStart y - dualCellStart a) 0 :=
        le_max_left _ _
      let d := max (dualCellStart y - dualCellStart a) 0
      change -d / b ≤ -dualCellStart y / (2 * b) + dualCellStart a / (2 * b) + -d / (2 * b)
      calc
        -d / b = (-2 * d) / (2 * b) := by ring
        _ ≤ (-dualCellStart y + dualCellStart a - d) / (2 * b) :=
          div_le_div_of_nonneg_right (by linarith [show dualCellStart y - dualCellStart a ≤ d from hh]) hb'.le
        _ = _ := by ring
    calc
      (y : ℝ) * dualWeight a b c B y ≤ (y : ℝ) * (Real.exp c * dualBase a b y) :=
        mul_le_mul_of_nonneg_left (dualWeight_le_exp_mul_base a b hc B y) (Nat.cast_nonneg y)
      _ ≤ (2 * b ^ 2 * Real.exp (dualCellStart y / (2 * b))) *
          (Real.exp c * (dualCellWidth y * (Real.exp (-dualCellStart y / (2 * b)) *
            Real.exp (dualCellStart a / (2 * b)) * dualTail a (2 * b) y))) := by
        unfold dualBase
        apply mul_le_mul hpoly _ (mul_pos (Real.exp_pos c) (dualBase_pos a b y)).le
          (by positivity)
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left htail (dualCellWidth_pos y).le) (Real.exp_pos c).le
      _ = _ := by
        unfold C dualBase
        rw [neg_div, Real.exp_neg]
        field_simp [Real.exp_ne_zero]

theorem dualPmf_firstMoment (a : ℕ) {b c : ℝ} (hb : 0 < b) (hc : 0 ≤ c) (B : ℕ) :
    Summable (fun y : ℕ => (y : ℝ) * dualPmf a b c B y) := by
  simpa only [dualPmf, mul_div_assoc] using
    (dualWeight_firstMoment a hb hc B).div_const (dualZ a b c B)

theorem tendsto_dualZ_normalized {c : ℝ} (hc : 0 ≤ c) (B : ℕ) :
    Tendsto (fun m : ℕ => dualZ (m ^ 2) (Real.sqrt (2 * (m : ℝ))) c B / (2 * (m : ℝ)))
      atTop (𝓝 1) := by
  let L : ℕ → ℝ := fun m => 2 * (m : ℝ)
  let b : ℕ → ℝ := fun m => Real.sqrt (L m)
  have hL : Tendsto L atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2)
  have hb : Tendsto b atTop atTop := Real.tendsto_sqrt_atTop.comp hL
  have hx := (tendsto_const_div_atTop_nhds_zero_nat (Real.exp c * dualCellStart (B + 1) / 2))
  have hx' : Tendsto (fun m => Real.exp c * dualCellStart (B + 1) / L m) atTop (𝓝 0) :=
    hx.congr (fun m => by unfold L; ring)
  have hb' : Tendsto (fun m => 2 / b m) atTop (𝓝 (0 : ℝ)) := tendsto_const_nhds.div_atTop hb
  have hb'' : Tendsto (fun m => b m / L m) atTop (𝓝 0) := by
    refine ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hb).congr (fun m => ?_)
    symm
    exact (Real.sqrt_div_self' (x := L m))
  have he : Tendsto (fun m => Real.exp (2 / b m)) atTop (𝓝 1) := by
    simpa [Function.comp_def] using Real.continuous_exp.continuousAt.tendsto.comp hb'
  have hupper : Tendsto (fun m => 1 + (b m / L m) * Real.exp (2 / b m) +
      Real.exp c * dualCellStart (B + 1) / L m) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (hb''.mul he) |>.add hx'
  have hpos : ∀ᶠ m : ℕ in atTop, 0 < L m := hL.eventually_gt_atTop 0
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun _ => (1 : ℝ))
    (h := fun m => 1 + (b m / L m) * Real.exp (2 / b m) +
      Real.exp c * dualCellStart (B + 1) / L m) tendsto_const_nhds hupper
  · filter_upwards [hpos] with m hm
    have hbase := dualZ_ge (m ^ 2) (Real.sqrt_pos.2 hm) hc B
    rw [dualCellStart_sq] at hbase
    exact (le_div_iff₀ hm).2 (by simpa [L] using hbase)
  · filter_upwards [hpos] with m hm
    have hbase := dualZ_le (m ^ 2) (Real.sqrt_pos.2 hm) hc B
    rw [dualCellStart_sq] at hbase
    apply (div_le_iff₀ hm).2
    have hd : L m ≠ 0 := hm.ne'
    simpa only [L] using (show dualZ (m ^ 2) (b m) c B ≤
      (1 + (b m / L m) * Real.exp (2 / b m) +
        Real.exp c * dualCellStart (B + 1) / L m) * L m from by
      field_simp
      simpa [L, b, mul_comm, add_assoc] using hbase)

theorem dualFlatPmf_hasSum_one {a : ℕ} (ha : 0 < a) :
    HasSum (dualFlatPmf a) 1 := by
  have hpos : 0 < dualCellStart a := by
    unfold dualCellStart
    positivity
  have hs := (dualPrefix_summable a).hasSum.div_const (dualCellStart a)
  rw [dualPrefix_tsum, div_self hpos.ne'] at hs
  exact hs

/-- Distance from the normalized reference shape to the flat cell law. -/
theorem dualPmf_l1_le (a : ℕ) (ha : 0 < a) {b c : ℝ}
    (hb : 0 < b) (hc : 0 ≤ c) (B : ℕ) :
    (∑' y, |dualPmf a b c B y - dualFlatPmf a y|) ≤
      2 * (dualZ a b c B - dualCellStart a) / dualZ a b c B := by
  let Z := dualZ a b c B
  let L := dualCellStart a
  have hZ : 0 < Z := dualZ_pos a hb hc B
  have hL : 0 < L := by unfold L dualCellStart; positivity
  have hLZ : L ≤ Z := dualZ_ge a hb hc B
  have hs := (dualWeight_summable a hb hc B).sub (dualPrefix_summable a)
  have ht := ((dualPrefix_summable a).div_const L).sub ((dualPrefix_summable a).div_const Z)
  have hu := (hs.div_const Z).add ht
  have hp (y : ℕ) : dualPmf a b c B y - dualFlatPmf a y =
      (dualWeight a b c B y - dualPrefix a y) / Z -
        (dualPrefix a y / L - dualPrefix a y / Z) := by
    unfold dualPmf dualFlatPmf Z L
    ring
  have hl (y : ℕ) : (dualWeight a b c B y - dualPrefix a y) / Z ≥ 0 :=
    div_nonneg (sub_nonneg.mpr (dualPrefix_le_dualWeight a b hc B y)) hZ.le
  have hr (y : ℕ) : dualPrefix a y / L - dualPrefix a y / Z ≥ 0 :=
    sub_nonneg.mpr (div_le_div_of_nonneg_left (dualPrefix_nonneg a y) hL hLZ)
  have hnorm := ((dualPmf_hasSum_one a hb hc B).summable.sub
    (dualFlatPmf_hasSum_one ha).summable).norm
  have hn : Summable (fun y => |dualPmf a b c B y - dualFlatPmf a y|) := by
    simpa only [Real.norm_eq_abs] using hnorm
  calc
    _ ≤ ∑' y, ((dualWeight a b c B y - dualPrefix a y) / Z +
          (dualPrefix a y / L - dualPrefix a y / Z)) := hn.tsum_le_tsum (fun y => by
      rw [hp]
      have h := abs_add_le ((dualWeight a b c B y - dualPrefix a y) / Z)
        (-(dualPrefix a y / L - dualPrefix a y / Z))
      simpa only [← sub_eq_add_neg, abs_neg, abs_of_nonneg (hl y), abs_of_nonneg (hr y)] using h) hu
    _ = _ := by
      rw [(hs.div_const Z).tsum_add ht, tsum_div_const,
        (dualWeight_summable a hb hc B).tsum_sub (dualPrefix_summable a),
        ((dualPrefix_summable a).div_const L).tsum_sub ((dualPrefix_summable a).div_const Z),
        tsum_div_const, tsum_div_const, dualPrefix_tsum]
      change (Z - L) / Z + (L / L - L / Z) = 2 * (Z - L) / Z
      rw [div_self hL.ne']
      field_simp
      ring

theorem tendsto_dualPmf_l1 {c : ℝ} (hc : 0 ≤ c) (B : ℕ) :
    Tendsto (fun m : ℕ => ∑' y, |dualPmf (m ^ 2) (Real.sqrt (2 * (m : ℝ))) c B y -
      dualFlatPmf (m ^ 2) y|) atTop (𝓝 0) := by
  let r : ℕ → ℝ := fun m => dualZ (m ^ 2) (Real.sqrt (2 * (m : ℝ))) c B / (2 * (m : ℝ))
  have hr : Tendsto r atTop (𝓝 1) := tendsto_dualZ_normalized hc B
  have h := (tendsto_const_nhds (x := (2 : ℝ))).mul
    ((hr.sub (tendsto_const_nhds (x := (1 : ℝ)))).div hr one_ne_zero)
  have h₂ : Tendsto (fun m => 2 * ((r m - 1) / r m)) atTop (𝓝 0) := by
    simpa using h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun _ => (0 : ℝ)) tendsto_const_nhds h₂
  · exact Filter.Eventually.of_forall (fun _ => tsum_nonneg (fun _ => abs_nonneg _))
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
    have hm' : 0 < 2 * (m : ℝ) := by positivity
    have hb := Real.sqrt_pos.2 hm'
    have hZ := dualZ_pos (m ^ 2) hb hc B
    refine (dualPmf_l1_le (m ^ 2) (by positivity) hb hc B).trans_eq ?_
    rw [dualCellStart_sq]
    unfold r
    field_simp

theorem dualCellStart_le_add_one (y : ℕ) : dualCellStart y ≤ (y : ℝ) + 1 := by
  unfold dualCellStart
  nlinarith [Real.sq_sqrt (Nat.cast_nonneg y : 0 ≤ (y : ℝ)), sq_nonneg (Real.sqrt y - 1)]

theorem dualCellWidth_eq_div (y : ℕ) :
    dualCellWidth y = 2 / (Real.sqrt ((y : ℝ) + 1) + Real.sqrt y) := by
  have hp : 0 < Real.sqrt ((y : ℝ) + 1) + Real.sqrt y := by positivity
  apply (eq_div_iff hp.ne').2
  unfold dualCellWidth dualCellStart
  push_cast
  nlinarith [Real.sq_sqrt (Nat.cast_nonneg y : 0 ≤ (y : ℝ)),
    Real.sq_sqrt (show (0 : ℝ) ≤ (y : ℝ) + 1 by positivity)]

theorem dualCellWidth_log_ge (y : ℕ) : -(y : ℝ) / 2 ≤ Real.log (dualCellWidth y) := by
  have hy : 0 < (y : ℝ) + 1 := by positivity
  have hz : 0 < Real.sqrt ((y : ℝ) + 1) := Real.sqrt_pos.2 hy
  have h₁ : 1 / Real.sqrt ((y : ℝ) + 1) ≤ dualCellWidth y := by
    rw [dualCellWidth_eq_div, div_le_div_iff₀ hz (by positivity)]
    have h := Real.sqrt_le_sqrt (show (y : ℝ) ≤ (y : ℝ) + 1 by linarith)
    linarith
  have hl := Real.log_le_log (by positivity : 0 < 1 / Real.sqrt ((y : ℝ) + 1)) h₁
  rw [Real.log_div (by norm_num : (1 : ℝ) ≠ 0) hz.ne', Real.log_one,
    zero_sub, Real.log_sqrt hy.le] at hl
  linarith [Real.log_le_sub_one_of_pos hy]

theorem abs_log_dualCellWidth_le (y : ℕ) :
    |Real.log (dualCellWidth y)| ≤ Real.log 2 + (y : ℝ) / 2 := by
  have hy : 0 ≤ (y : ℝ) := Nat.cast_nonneg y
  have h₂ : 0 ≤ Real.log (2 : ℝ) := Real.log_nonneg (by norm_num)
  refine abs_le.2 ⟨?_, ?_⟩
  · linarith [dualCellWidth_log_ge y]
  · linarith [Real.log_le_log (dualCellWidth_pos y) (dualCellWidth_le_two y)]

theorem abs_log_dualPmf_le (a : ℕ) {b c : ℝ} (hb : 0 < b) (hc : 0 ≤ c) (B y : ℕ) :
    |Real.log (dualPmf a b c B y)| ≤ Real.log 2 + (y : ℝ) / 2 +
      ((y : ℝ) + 1) / b + c + |Real.log (dualZ a b c B)| := by
  have ht : 0 ≤ max (dualCellStart y - dualCellStart a) 0 / b :=
    div_nonneg (le_max_right _ _) hb.le
  have h₁ : max (dualCellStart y - dualCellStart a) 0 / b ≤ ((y : ℝ) + 1) / b := by
    apply div_le_div_of_nonneg_right _ hb.le
    refine max_le ?_ (by positivity)
    linarith [dualCellStart_le_add_one y, dualCellStart_nonneg a]
  have h₂ : |if y ≤ B then c else 0| ≤ c := by
    split <;> simp_all [abs_of_nonneg]
  rw [dualPmf_log a hb hc B y]
  calc
    _ ≤ |Real.log (dualCellWidth y) - max (dualCellStart y - dualCellStart a) 0 / b +
        (if y ≤ B then c else 0)| + |Real.log (dualZ a b c B)| := by
      simpa only [← sub_eq_add_neg, abs_neg] using abs_add_le
        (Real.log (dualCellWidth y) - max (dualCellStart y - dualCellStart a) 0 / b +
          (if y ≤ B then c else 0)) (-Real.log (dualZ a b c B))
    _ ≤ |Real.log (dualCellWidth y) - max (dualCellStart y - dualCellStart a) 0 / b| +
      |if y ≤ B then c else 0| + |Real.log (dualZ a b c B)| :=
      add_le_add_left (abs_add_le _ _) _
    _ ≤ |Real.log (dualCellWidth y)| + max (dualCellStart y - dualCellStart a) 0 / b +
      |if y ≤ B then c else 0| + |Real.log (dualZ a b c B)| := by
      gcongr
      simpa only [← sub_eq_add_neg, abs_neg, abs_of_nonneg ht] using
        abs_add_le (Real.log (dualCellWidth y)) (-(max (dualCellStart y - dualCellStart a) 0 / b))
    _ ≤ _ := by linarith [abs_log_dualCellWidth_le y]

/-- A count law with finite mean has finite cross entropy against the reference. -/
theorem dualPmf_log_summable (a : ℕ) {b c : ℝ} (hb : 0 < b) (hc : 0 ≤ c) (B : ℕ)
    (p : ℕ → ℝ) (hp : ∀ y, 0 ≤ p y) (hs : Summable p)
    (hm : Summable (fun y : ℕ => (y : ℝ) * p y)) :
    Summable (fun y => p y * Real.log (dualPmf a b c B y)) := by
  let C := Real.log 2 + 1 / b + c + |Real.log (dualZ a b c B)|
  let D : ℝ := 1 / 2 + 1 / b
  apply ((hs.mul_left C).add (hm.mul_left D)).of_norm_bounded
  intro y
  simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hp y)]
  calc
    _ ≤ p y * (Real.log 2 + (y : ℝ) / 2 + ((y : ℝ) + 1) / b +
          c + |Real.log (dualZ a b c B)|) := mul_le_mul_of_nonneg_left (abs_log_dualPmf_le a hb hc B y) (hp y)
    _ = _ := by unfold C D; ring

end PoissonCapacityLemmas
end

section
open Filter Function MeasureTheory Set
open scoped BigOperators Topology

namespace PoissonCapacityLemmas

/-- In the variance-stabilized coordinate the count `y` occupies this interval. -/
noncomputable def jitterCell (y : ℕ) : Set ℝ :=
  Ico (2 * Real.sqrt (y : ℝ)) (2 * Real.sqrt ((y : ℝ) + 1))

noncomputable def jitterWidth (y : ℕ) : ℝ :=
  2 * Real.sqrt ((y : ℝ) + 1) - 2 * Real.sqrt (y : ℝ)

theorem jitterWidth_pos (y : ℕ) : 0 < jitterWidth y := by
  unfold jitterWidth
  have h := Real.sqrt_lt_sqrt (show 0 ≤ (y : ℝ) by positivity)
    (show (y : ℝ) < (y : ℝ) + 1 by linarith)
  linarith

theorem measurableSet_jitterCell (y : ℕ) : MeasurableSet (jitterCell y) :=
  measurableSet_Ico

theorem volume_jitterCell (y : ℕ) : volume (jitterCell y) = ENNReal.ofReal (jitterWidth y) :=
  Real.volume_Ico

theorem volumeReal_jitterCell (y : ℕ) : volume.real (jitterCell y) = jitterWidth y := by
  rw [Measure.real, volume_jitterCell, ENNReal.toReal_ofReal (jitterWidth_pos y).le]

theorem mem_jitterCell_iff {t : ℝ} {y : ℕ} :
    t ∈ jitterCell y ↔ 0 ≤ t ∧ ⌊(t / 2) ^ 2⌋₊ = y := by
  have h₁ := Real.sq_sqrt (show 0 ≤ (y : ℝ) by positivity)
  have h₂ := Real.sq_sqrt (show 0 ≤ (y : ℝ) + 1 by positivity)
  have hl := Real.sqrt_nonneg (y : ℝ)
  have hr := Real.sqrt_nonneg ((y : ℝ) + 1)
  rw [Nat.floor_eq_iff (sq_nonneg _)]
  change (2 * Real.sqrt (y : ℝ) ≤ t ∧ t < 2 * Real.sqrt ((y : ℝ) + 1)) ↔ _
  constructor
  · rintro ⟨hlo, hhi⟩
    have ht : 0 ≤ t := by linarith
    have hlo' : Real.sqrt (y : ℝ) ≤ t / 2 := by linarith
    have hhi' : t / 2 < Real.sqrt ((y : ℝ) + 1) := by linarith
    refine ⟨ht, ?_, ?_⟩
    · rw [← h₁]
      exact pow_le_pow_left₀ hl hlo' 2
    · rw [← h₂]
      exact pow_lt_pow_left₀ hhi' (by positivity) (by decide)
  · rintro ⟨ht, hlo, hhi⟩
    rw [← h₁] at hlo
    rw [← h₂] at hhi
    have hlo' : Real.sqrt (y : ℝ) ≤ t / 2 := by
      by_contra! h
      exact (not_lt_of_ge hlo) (pow_lt_pow_left₀ h (by positivity) (by decide))
    have hhi' : t / 2 < Real.sqrt ((y : ℝ) + 1) := by
      by_contra! h
      exact (not_le_of_gt hhi) (pow_le_pow_left₀ hr h 2)
    constructor <;> linarith

theorem pairwiseDisjoint_jitterCell : Pairwise (Disjoint on jitterCell) := by
  intro i j hij
  refine Set.disjoint_left.2 ?_
  intro t hi hj
  exact hij ((mem_jitterCell_iff.1 hi).2.symm.trans (mem_jitterCell_iff.1 hj).2)

theorem iUnion_jitterCell : (⋃ y : ℕ, jitterCell y) = Ici (0 : ℝ) := by
  ext t
  constructor
  · intro ht
    obtain ⟨y, hy⟩ := mem_iUnion.1 ht
    exact (mem_jitterCell_iff.1 hy).1
  · intro ht
    exact mem_iUnion.2 ⟨⌊(t / 2) ^ 2⌋₊, mem_jitterCell_iff.2 ⟨ht, rfl⟩⟩

/-- The coefficient (c_y) extended as a step function on the stabilized coordinate. -/
noncomputable def jitterStep (c : ℕ → ℝ) (t : ℝ) : ℝ :=
  if 0 ≤ t then c ⌊(t / 2) ^ 2⌋₊ else 0

theorem jitterStep_eq_on (c : ℕ → ℝ) {t : ℝ} {y : ℕ} (hy : t ∈ jitterCell y) :
    jitterStep c t = c y := by
  obtain ⟨ht, hy⟩ := mem_jitterCell_iff.1 hy
  simp [jitterStep, ht, hy]

theorem jitterStep_eq_zero (c : ℕ → ℝ) {t : ℝ} (ht : t < 0) :
    jitterStep c t = 0 := by simp [jitterStep, not_le.mpr ht]

theorem integrate_eq_tsum_jitterCell {f : ℝ → ℝ}
    (hzero : ∀ t < 0, f t = 0)
    (hint : ∀ y, IntegrableOn f (jitterCell y))
    (hsum : Summable fun y => ∫ t in jitterCell y, ‖f t‖) :
    Integrable f ∧ HasSum (fun y => ∫ t in jitterCell y, f t) (∫ t, f t) := by
  have h := integrableOn_iUnion_of_summable_integral_norm hint hsum
  have hind : (Ici (0 : ℝ)).indicator f = f := by
    ext t
    by_cases ht : 0 ≤ t
    · exact indicator_of_mem ht _
    · rw [indicator_of_notMem (show t ∉ Ici (0 : ℝ) from ht), hzero t (lt_of_not_ge ht)]
  constructor
  · rw [← hind, integrable_indicator_iff measurableSet_Ici, ← iUnion_jitterCell]
    exact h
  · have hh := hasSum_integral_iUnion measurableSet_jitterCell pairwiseDisjoint_jitterCell h
    rwa [iUnion_jitterCell, ← integral_indicator measurableSet_Ici, hind] at hh

theorem jitterStep_integral_cell (c : ℕ → ℝ) (y : ℕ) :
    (∫ t in jitterCell y, jitterStep c t) = jitterWidth y * c y := by
  rw [setIntegral_congr_fun (measurableSet_jitterCell y) (fun _ ht => jitterStep_eq_on c ht),
    setIntegral_const, smul_eq_mul, volumeReal_jitterCell]

theorem jitterStep_integrable_hasSum (c : ℕ → ℝ)
    (h : Summable (fun y => jitterWidth y * c y)) :
    Integrable (jitterStep c) ∧ HasSum (fun y => jitterWidth y * c y) (∫ t, jitterStep c t) := by
  have hcell (y : ℕ) : IntegrableOn (jitterStep c) (jitterCell y) :=
    by
      have hc : IntegrableOn (fun _ : ℝ => c y) (jitterCell y) :=
        integrableOn_const (by rw [volume_jitterCell]; exact ENNReal.ofReal_ne_top)
      exact hc.congr_fun (fun _ ht => (jitterStep_eq_on c ht).symm) (measurableSet_jitterCell y)
  have hnorm (y : ℕ) :
      (∫ t in jitterCell y, ‖jitterStep c t‖) = ‖jitterWidth y * c y‖ := by
    rw [setIntegral_congr_fun (measurableSet_jitterCell y)
      (fun _ ht => congrArg norm (jitterStep_eq_on c ht)), setIntegral_const, volumeReal_jitterCell,
      smul_eq_mul, norm_mul, Real.norm_of_nonneg (jitterWidth_pos y).le]
  have hs := integrate_eq_tsum_jitterCell (fun _ ht => jitterStep_eq_zero c ht) hcell
    (by simpa only [hnorm] using h.norm)
  simpa only [jitterStep_integral_cell] using hs

/-- The count distribution `p` spread uniformly within its stabilized cells. -/
noncomputable def jitterDensity (p : ℕ → ℝ) : ℝ → ℝ :=
  jitterStep (fun y => p y / jitterWidth y)

theorem jitterDensity_nonneg {p : ℕ → ℝ} (hp : ∀ y, 0 ≤ p y) (t : ℝ) :
    0 ≤ jitterDensity p t := by
  by_cases ht : 0 ≤ t
  · simp only [jitterDensity, jitterStep, ite_true, ht]
    exact div_nonneg (hp _) (jitterWidth_pos _).le
  · simp [jitterDensity, jitterStep, ht]

theorem jitterDensity_eq_on (p : ℕ → ℝ) {t : ℝ} {y : ℕ} (hy : t ∈ jitterCell y) :
    jitterDensity p t = p y / jitterWidth y :=
  jitterStep_eq_on _ hy

theorem jitterDensity_integrable_integral {p : ℕ → ℝ} (hp : Summable p) :
    Integrable (jitterDensity p) ∧ (∫ t, jitterDensity p t) = ∑' y, p y := by
  have h (y : ℕ) : jitterWidth y * (p y / jitterWidth y) = p y := by
    rw [mul_div_cancel₀ _ (jitterWidth_pos y).ne']
  have hh := jitterStep_integrable_hasSum (fun y => p y / jitterWidth y)
    (by simpa only [h] using hp)
  rw [jitterDensity]
  exact ⟨hh.1, by simpa only [h] using hh.2.tsum_eq.symm⟩

theorem jitterDensity_integral_one {p : ℕ → ℝ} (hp : HasSum p 1) :
    (∫ t, jitterDensity p t) = 1 :=
  (jitterDensity_integrable_integral hp.summable).2.trans hp.tsum_eq

theorem jitterDensity_eq_zero (p : ℕ → ℝ) {t : ℝ} (ht : t < 0) :
    jitterDensity p t = 0 :=
  jitterStep_eq_zero _ ht

theorem jitterDensity_abs_sub (p q : ℕ → ℝ) (t : ℝ) :
    |jitterDensity p t - jitterDensity q t| =
      jitterDensity (fun y => |p y - q y|) t := by
  by_cases ht : 0 ≤ t
  · simp only [jitterDensity, jitterStep, ht, ite_true]
    rw [← sub_div, abs_div, abs_of_pos (jitterWidth_pos _)]
  · simp [jitterDensity, jitterStep, ht]

/-- Uniform jitter preserves the output (L^1) distance exactly. -/
theorem jitterDensity_integral_abs_sub {p q : ℕ → ℝ}
    (hp : Summable p) (hq : Summable q) :
    (∫ t, |jitterDensity p t - jitterDensity q t|) = ∑' y, |p y - q y| := by
  simp_rw [jitterDensity_abs_sub]
  exact (jitterDensity_integrable_integral (by simpa [Real.norm_eq_abs] using (hp.sub hq).norm)).2

theorem jitter_entropy_coefficient (p : ℝ) (y : ℕ) :
    jitterWidth y * (-(p / jitterWidth y) * Real.log (p / jitterWidth y)) =
      -p * Real.log p + p * Real.log (jitterWidth y) := by
  by_cases hp : p = 0
  · simp [hp]
  rw [Real.log_div hp (jitterWidth_pos y).ne']
  rw [show jitterWidth y * (-(p / jitterWidth y) *
      (Real.log p - Real.log (jitterWidth y))) =
      -(jitterWidth y * (p / jitterWidth y)) *
        (Real.log p - Real.log (jitterWidth y)) by ring]
  rw [mul_div_cancel₀ _ (jitterWidth_pos y).ne']
  ring

/-- The differential entropy of the jitter adds the expected log of the cell width
to the discrete entropy in nats. -/
theorem jitterDensity_entropy {p : ℕ → ℝ}
    (hp : Summable (fun y => -p y * Real.log (p y)))
    (hw : Summable (fun y => p y * Real.log (jitterWidth y))) :
    Integrable (fun t => -jitterDensity p t * Real.log (jitterDensity p t)) ∧
    (∫ t, -jitterDensity p t * Real.log (jitterDensity p t)) =
      (∑' y, -p y * Real.log (p y)) + ∑' y, p y * Real.log (jitterWidth y) := by
  let c (y : ℕ) := -(p y / jitterWidth y) * Real.log (p y / jitterWidth y)
  have heq (t : ℝ) : -jitterDensity p t * Real.log (jitterDensity p t) = jitterStep c t := by
    by_cases ht : 0 ≤ t <;> simp [jitterDensity, jitterStep, c, ht]
  have hcoeff (y : ℕ) : jitterWidth y * c y =
      -p y * Real.log (p y) + p y * Real.log (jitterWidth y) :=
    jitter_entropy_coefficient _ _
  have hs := jitterStep_integrable_hasSum c (by simpa only [hcoeff] using hp.add hw)
  simp_rw [heq]
  exact ⟨hs.1, by simpa only [hcoeff, hp.tsum_add hw] using hs.2.tsum_eq.symm⟩

theorem jitterDensity_finsetSum {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (p : ι → ℕ → ℝ) (t : ℝ) :
    jitterDensity (fun y => ∑ i ∈ s, w i * p i y) t =
      ∑ i ∈ s, w i * jitterDensity (p i) t := by
  by_cases ht : 0 ≤ t
  · simp only [jitterDensity, jitterStep, ht, ite_true, Finset.sum_div, mul_div_assoc]
  · simp [jitterDensity, jitterStep, ht]

theorem log_gaussianPDFReal_one (center t : ℝ) :
    Real.log (ProbabilityTheory.gaussianPDFReal center 1 t) =
      -Real.log (Real.sqrt (2 * Real.pi)) - (t - center) ^ 2 / 2 := by
  have hpi : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.2 (by positivity)
  rw [ProbabilityTheory.gaussianPDFReal_def]
  simp only [NNReal.coe_one, mul_one]
  rw [Real.log_mul (inv_ne_zero hpi.ne') (Real.exp_pos _).ne', Real.log_inv, Real.log_exp]
  ring

/-- Relative entropy to a variance-one Gaussian is determined by the differential
entropy and second moment around the Gaussian center. -/
theorem jitterDensity_relativeEntropy_gaussian {p : ℕ → ℝ} (hp : HasSum p 1)
    (he : Summable (fun y => -p y * Real.log (p y)))
    (hw : Summable (fun y => p y * Real.log (jitterWidth y)))
    (center : ℝ) (hm : Integrable (fun t => jitterDensity p t * (t - center) ^ 2)) :
    let f := jitterDensity p
    let g := ProbabilityTheory.gaussianPDFReal center 1
    Integrable (fun t => f t * (Real.log (f t) - Real.log (g t)) - f t + g t) ∧
      (∫ t, f t * (Real.log (f t) - Real.log (g t)) - f t + g t) =
        Real.log (Real.sqrt (2 * Real.pi)) + (∫ t, f t * (t - center) ^ 2) / 2 -
          ((∑' y, -p y * Real.log (p y)) + ∑' y, p y * Real.log (jitterWidth y)) := by
  dsimp only
  let f := jitterDensity p
  let g := ProbabilityTheory.gaussianPDFReal center 1
  let a := Real.log (Real.sqrt (2 * Real.pi))
  have hf : Integrable f := (jitterDensity_integrable_integral hp.summable).1
  have hf1 : (∫ t, f t) = 1 := jitterDensity_integral_one hp
  have hg : Integrable g := ProbabilityTheory.integrable_gaussianPDFReal center 1
  have hg1 : (∫ t, g t) = 1 :=
    ProbabilityTheory.integral_gaussianPDFReal_eq_one center one_ne_zero
  have hentropy := jitterDensity_entropy he hw
  have heq (t : ℝ) :
      f t * (Real.log (f t) - Real.log (g t)) - f t + g t =
        -(-f t * Real.log (f t)) + a * f t + (f t * (t - center) ^ 2) / 2 - f t + g t := by
    rw [log_gaussianPDFReal_one]
    dsimp only [a]
    ring
  change Integrable (fun t => f t * (Real.log (f t) - Real.log (g t)) - f t + g t) ∧
    (∫ t, f t * (Real.log (f t) - Real.log (g t)) - f t + g t) =
      a + (∫ t, f t * (t - center) ^ 2) / 2 -
        ((∑' y, -p y * Real.log (p y)) + ∑' y, p y * Real.log (jitterWidth y))
  simp_rw [heq]
  have ha : Integrable (fun t => a * f t) := hf.const_mul _
  have hm' : Integrable (fun t => f t * (t - center) ^ 2 / 2) := hm.div_const _
  have h₁ : Integrable (fun t => -(-f t * Real.log (f t))) := hentropy.1.neg
  have h₂ : Integrable (fun t => -(-f t * Real.log (f t)) + a * f t) := h₁.add ha
  have h₃ := h₂.add hm'
  have h₄ := h₃.sub hf
  refine ⟨h₄.add hg, ?_⟩
  have h_add := integral_add h₄ hg
  have h_sub := integral_sub h₃ hf
  have h_second := integral_add h₂ hm'
  have h_first := integral_add h₁ ha
  simp only [Pi.add_apply, Pi.sub_apply] at h_add h_sub h_second h_first
  rw [h_add, h_sub, h_second, h_first, integral_neg, integral_const_mul, integral_div, hf1, hg1]
  rw [show (∫ t, -f t * Real.log (f t)) = _ from hentropy.2]
  ring

theorem jitterWidth_sum_range (N : ℕ) :
    (∑ y ∈ Finset.range N, jitterWidth y) = 2 * Real.sqrt (N : ℝ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    unfold jitterWidth
    ring

/-- Count probabilities obtained by binning the uniform law at a cell boundary. -/
noncomputable def uniformJitterMass (N y : ℕ) : ℝ :=
  if y < N then jitterWidth y / (2 * Real.sqrt (N : ℝ)) else 0

theorem uniformJitterMass_hasSum {N : ℕ} (hN : 0 < N) : HasSum (uniformJitterMass N) 1 := by
  have hne : 2 * Real.sqrt (N : ℝ) ≠ 0 := by
    have h : (0 : ℝ) < N := by exact_mod_cast hN
    positivity
  have hsupport (y : ℕ) (hy : y ∉ Finset.range N) : uniformJitterMass N y = 0 :=
    ite_eq_right_iff.mpr fun h => False.elim (hy (Finset.mem_range.mpr h))
  have h : HasSum (uniformJitterMass N) (∑ y ∈ Finset.range N, uniformJitterMass N y) :=
    hasSum_sum_of_ne_finset_zero hsupport
  have hh : (∑ y ∈ Finset.range N, uniformJitterMass N y) = 1 := by
    calc
      _ = ∑ y ∈ Finset.range N, jitterWidth y / (2 * Real.sqrt (N : ℝ)) := by
        refine Finset.sum_congr rfl fun y hy => ?_
        simp [uniformJitterMass, Finset.mem_range.mp hy]
      _ = 1 := by rw [← Finset.sum_div, jitterWidth_sum_range, div_self hne]
  exact hh ▸ h

theorem jitterDensity_uniformJitterMass (N : ℕ) :
    jitterDensity (uniformJitterMass N) =
      (Ico 0 (2 * Real.sqrt (N : ℝ))).indicator (fun _ => (2 * Real.sqrt (N : ℝ))⁻¹) := by
  ext t
  by_cases ht : 0 ≤ t
  · have hfloor : ⌊(t / 2) ^ 2⌋₊ < N ↔ t < 2 * Real.sqrt (N : ℝ) := by
      rw [Nat.floor_lt (sq_nonneg _)]
      have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ N by positivity)
      have ht' : 0 ≤ t / 2 := by positivity
      have hs : 0 ≤ Real.sqrt (N : ℝ) := Real.sqrt_nonneg _
      constructor
      · intro h
        rw [← hsq] at h
        by_contra! h'
        have hl : Real.sqrt (N : ℝ) ≤ t / 2 := by linarith
        exact (not_lt_of_ge (pow_le_pow_left₀ hs hl 2)) h
      · intro h
        rw [← hsq]
        exact pow_lt_pow_left₀ (by linarith : t / 2 < Real.sqrt (N : ℝ)) ht' (by decide)
    by_cases hu : t < 2 * Real.sqrt (N : ℝ)
    · have hmem : t ∈ Ico 0 (2 * Real.sqrt (N : ℝ)) := ⟨ht, hu⟩
      simp only [jitterDensity, jitterStep, ht, ite_true, uniformJitterMass, hfloor.mpr hu,
        indicator_of_mem hmem]
      rw [div_right_comm, div_self (jitterWidth_pos _).ne', one_div]
    · have hmem : t ∉ Ico 0 (2 * Real.sqrt (N : ℝ)) := fun h => hu h.2
      simp [jitterDensity, jitterStep, uniformJitterMass, ht, hfloor, hu, hmem]
  · rw [jitterDensity_eq_zero _ (lt_of_not_ge ht)]
    symm
    have hn : t ∉ Ico 0 (2 * Real.sqrt (N : ℝ)) := fun h => ht h.1
    exact indicator_of_notMem hn _

/-- The (L^1) cost of replacing the components of a mixture is at most the
weight-averaged component cost. -/
theorem integral_abs_finsetSum_sub_le {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (f g : ι → ℝ → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hf : ∀ i ∈ s, Integrable (f i)) (hg : ∀ i ∈ s, Integrable (g i)) :
    (∫ t, |(∑ i ∈ s, w i * f i t) - ∑ i ∈ s, w i * g i t|) ≤
      ∑ i ∈ s, w i * ∫ t, |f i t - g i t| := by
  have hmeas₁ := integrable_finsetSum s (fun i hi => (hf i hi).const_mul (w i))
  have hmeas₂ := integrable_finsetSum s (fun i hi => (hg i hi).const_mul (w i))
  have hint (i : ι) (hi : i ∈ s) :
      Integrable (fun t => w i * |f i t - g i t|) :=
    ((hf i hi).sub (hg i hi)).abs.const_mul _
  have h (t : ℝ) : |(∑ i ∈ s, w i * f i t) - ∑ i ∈ s, w i * g i t| ≤
      ∑ i ∈ s, w i * |f i t - g i t| := by
    rw [← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ i ∈ s, |w i * f i t - w i * g i t| := Finset.abs_sum_le_sum_abs _ _
      _ = _ := Finset.sum_congr rfl fun i hi => by
        rw [← mul_sub, abs_mul, abs_of_nonneg (hw i hi)]
  calc
    _ ≤ ∫ t, ∑ i ∈ s, w i * |f i t - g i t| :=
      integral_mono (hmeas₁.sub hmeas₂).abs (integrable_finsetSum s hint) h
    _ = _ := by
      rw [integral_finsetSum s hint]
      simp_rw [integral_const_mul]

theorem integral_abs_sub_le_two {f g : ℝ → ℝ} (hf : Integrable f)
    (hg : Integrable g) (hf₀ : ∀ t, 0 ≤ f t) (hg₀ : ∀ t, 0 ≤ g t)
    (hf₁ : (∫ t, f t) = 1) (hg₁ : (∫ t, g t) = 1) :
    (∫ t, |f t - g t|) ≤ 2 := by
  calc
    _ ≤ ∫ t, f t + g t :=
      integral_mono (hf.sub hg).abs (hf.add hg) (fun t => by
        change |f t - g t| ≤ f t + g t
        rw [abs_le]
        constructor <;> linarith [hf₀ t, hg₀ t])
    _ = 2 := by rw [integral_add hf hg, hf₁, hg₁]; norm_num

theorem integral_abs_sub_triangle {f g h : ℝ → ℝ} (hf : Integrable f)
    (hg : Integrable g) (hh : Integrable h) :
    (∫ t, |f t - h t|) ≤ (∫ t, |f t - g t|) + (∫ t, |g t - h t|) := by
  have hfg : Integrable (fun t => |f t - g t|) := (hf.sub hg).abs
  have hgh : Integrable (fun t => |g t - h t|) := (hg.sub hh).abs
  calc
    _ ≤ ∫ t, |f t - g t| + |g t - h t| :=
      integral_mono (hf.sub hh).abs (hfg.add hgh) (fun t => abs_sub_le (f t) (g t) (h t))
    _ = _ := integral_add hfg hgh

/-- Large-intensity components can be approximated uniformly, and the total weight of
the remaining components controls their contribution. -/
theorem jitterDensity_gaussianMixture_l1_le {ι : Type*} [Fintype ι]
    (w : OMA.S_itp_poisson_channel_discrete_capacity_original_square_root.ProbDist ι) (p : ι → ℕ → ℝ)
    (hp : ∀ i, HasSum (p i) 1) (hp₀ : ∀ i y, 0 ≤ p i y)
    (center : ι → ℝ) (bad : Finset ι) {ε : ℝ} (hε : 0 ≤ ε)
    (hgood : ∀ i ∉ bad,
      (∫ t, |jitterDensity (p i) t - ProbabilityTheory.gaussianPDFReal (center i) 1 t|) ≤ ε) :
    (∫ t, |jitterDensity (fun y => ∑ i, w.pmf i * p i y) t -
      ∑ i, w.pmf i * ProbabilityTheory.gaussianPDFReal (center i) 1 t|) ≤
      ε + 2 * ∑ i ∈ bad, w.pmf i := by
  classical
  let f (i : ι) := jitterDensity (p i)
  let g (i : ι) := ProbabilityTheory.gaussianPDFReal (center i) 1
  have hf (i : ι) : Integrable (f i) := (jitterDensity_integrable_integral (hp i).summable).1
  have hg (i : ι) : Integrable (g i) := ProbabilityTheory.integrable_gaussianPDFReal _ _
  have hbad (i : ι) : (∫ t, |f i t - g i t|) ≤ 2 :=
    integral_abs_sub_le_two (hf i) (hg i) (jitterDensity_nonneg (hp₀ i))
      (ProbabilityTheory.gaussianPDFReal_nonneg _ _) (jitterDensity_integral_one (hp i))
      (ProbabilityTheory.integral_gaussianPDFReal_eq_one _ one_ne_zero)
  simp_rw [jitterDensity_finsetSum]
  calc
    _ ≤ ∑ i, w.pmf i * ∫ t, |f i t - g i t| :=
      integral_abs_finsetSum_sub_le Finset.univ w.pmf f g (fun i _ => w.nonneg i)
        (fun i _ => hf i) (fun i _ => hg i)
    _ ≤ ∑ i, w.pmf i * (ε + if i ∈ bad then 2 else 0) := by
      refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (w.nonneg i)
      by_cases hi : i ∈ bad
      · simpa [hi] using (hbad i).trans (le_add_of_nonneg_left hε)
      · simpa [hi] using hgood i hi
    _ = _ := by
      have heq (i : ι) : w.pmf i * (if i ∈ bad then (2 : ℝ) else 0) =
          if i ∈ bad then 2 * w.pmf i else 0 := by
        split <;> ring
      have hfilter : Finset.univ.filter (· ∈ bad) = bad := by ext i; simp
      simp only [mul_add, Finset.sum_add_distrib, heq]
      rw [← Finset.sum_mul, w.sum_one, one_mul, ← Finset.sum_filter, hfilter, Finset.mul_sum]

/-- A one-component limit implies the same approximation for mixtures whose mass
at bounded intensities tends to zero. -/
theorem tendsto_jitterDensity_gaussianMixture_l1
    (k : ℕ → ℕ) (w : ∀ m : ℕ, OMA.S_itp_poisson_channel_discrete_capacity_original_square_root.ProbDist (Fin (k m)))
    (x : ∀ m : ℕ, Fin (k m) → ℝ) (hx : ∀ m i, 0 ≤ x m i)
    (p : ℝ → ℕ → ℝ) (hp : ∀ x, 0 ≤ x → HasSum (p x) 1)
    (hp₀ : ∀ x, 0 ≤ x → ∀ y, 0 ≤ p x y) (center : ℝ → ℝ)
    (hrow : Tendsto (fun x : ℝ =>
      ∫ t, |jitterDensity (p x) t - ProbabilityTheory.gaussianPDFReal (center x) 1 t|)
      atTop (𝓝 0))
    (hsmall : ∀ R : ℝ, Tendsto (fun m : ℕ =>
      ∑ i ∈ Finset.univ.filter (fun i => x m i < R), (w m).pmf i) atTop (𝓝 0)) :
    Tendsto (fun m : ℕ =>
      ∫ t, |jitterDensity (fun y => ∑ i, (w m).pmf i * p (x m i) y) t -
        ∑ i, (w m).pmf i * ProbabilityTheory.gaussianPDFReal (center (x m i)) 1 t|)
      atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨R, hR⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 hrow (ε / 2) (by positivity))
  have hsmall' := Metric.tendsto_nhds.1 (hsmall R) (ε / 4) (by positivity)
  filter_upwards [hsmall'] with m hm
  let bad := Finset.univ.filter (fun i => x m i < R)
  have hgood : ∀ i ∉ bad,
      (∫ t, |jitterDensity (p (x m i)) t -
        ProbabilityTheory.gaussianPDFReal (center (x m i)) 1 t|) ≤ ε / 2 := by
    intro i hi
    have hi' : R ≤ x m i := by simpa [bad] using hi
    have hr := hR (x m i) hi'
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)] at hr
    exact hr.le
  have hbound := jitterDensity_gaussianMixture_l1_le (w m) (fun i => p (x m i))
    (fun i => hp _ (hx m i)) (fun i => hp₀ _ (hx m i)) (fun i => center (x m i))
    bad (show 0 ≤ ε / 2 by positivity) hgood
  change dist (∑ i ∈ bad, (w m).pmf i) 0 < ε / 4 at hm
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun i _ => (w m).nonneg i)] at hm
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
  linarith

end PoissonCapacityLemmas
end

section
namespace PoissonCapacityLemmas

open OMA.S_itp_poisson_channel_discrete_capacity_original_square_root
open Filter

/-- Changing coordinates to the square root changes the usual standardized residual by
a quadratic remainder. Here `a` and `b` are the square roots of the count and intensity. -/
private theorem sqrtResidual_square_error {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    let r := (a ^ 2 - b ^ 2) / b
    |(2 * (a - b)) ^ 2 - r ^ 2| ≤ (3 / b) * |r| ^ 3 := by
  dsimp
  set r := (a ^ 2 - b ^ 2) / b
  have hr : r = (a - b) * ((a + b) / b) := by
    dsimp [r]
    field_simp
    ring
  have hrsub : r - 2 * (a - b) = (a - b) ^ 2 / b := by
    dsimp [r]
    field_simp
    ring
  have hrabs : |a - b| ≤ |r| := by
    rw [hr, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (a + b) / b)]
    have h : 1 ≤ (a + b) / b := (le_div_iff₀ hb).2 (by linarith)
    simpa using mul_le_mul_of_nonneg_left h (abs_nonneg (a - b))
  have hrerr : |r - 2 * (a - b)| ≤ |r| ^ 2 / b := by
    rw [hrsub, abs_of_nonneg (by positivity : 0 ≤ (a - b) ^ 2 / b), ← sq_abs (a - b)]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hrabs 2) hb.le
  have hradd : |r + 2 * (a - b)| ≤ 3 * |r| := by
    calc
      _ ≤ |r| + |2 * (a - b)| := abs_add_le ..
      _ = |r| + 2 * |a - b| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ ≤ _ := by linarith
  calc
    _ = |r - 2 * (a - b)| * |r + 2 * (a - b)| := by
      rw [← abs_mul, ← abs_neg ((2 * (a - b)) ^ 2 - r ^ 2)]
      congr 1
      ring
    _ ≤ (|r| ^ 2 / b) * (3 * |r|) :=
      mul_le_mul hrerr hradd (abs_nonneg _) (by positivity)
    _ = _ := by ring

/-- A uniform pointwise error bound for any jitter in the unit count interval. -/
theorem poisson_jitter_square_error {x y u : ℝ} (hx : 1 ≤ x) (hy : 0 ≤ y)
    (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1) :
    let r := (y - x) / Real.sqrt x
    |(2 * Real.sqrt (y + u) - 2 * Real.sqrt x) ^ 2 - r ^ 2| ≤
      (16 / Real.sqrt x) * (1 + r ^ 2 + r ^ 4) := by
  dsimp
  set b := Real.sqrt x
  set a := Real.sqrt (y + u)
  set r := (y - x) / b
  set s := (y + u - x) / b
  have hx₀ : 0 < x := by linarith
  have hb : 0 < b := Real.sqrt_pos.2 hx₀
  have hb₁ : 1 ≤ b := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hx
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hbb : b ^ 2 = x := Real.sq_sqrt hx₀.le
  have haa : a ^ 2 = y + u := Real.sq_sqrt (add_nonneg hy hu₀)
  have hsr : s - r = u / b := by dsimp [s, r]; ring
  have hsrabs : |s - r| ≤ 1 / b := by
    rw [hsr, abs_of_nonneg (div_nonneg hu₀ hb.le)]
    exact div_le_div_of_nonneg_right hu₁ hb.le
  have hsabs : |s| ≤ |r| + 1 := by
    calc
      |s| = |r + (s - r)| := by congr 1; ring
      _ ≤ |r| + |s - r| := abs_add_le ..
      _ ≤ |r| + 1 := by
        have hsmall : 1 / b ≤ 1 := (div_le_iff₀ hb).2 (by linarith)
        linarith
  have hnear : |(2 * a - 2 * b) ^ 2 - s ^ 2| ≤ (3 / b) * |s| ^ 3 := by
    have h := sqrtResidual_square_error ha hb
    dsimp at h
    rw [haa, hbb] at h
    rw [show 2 * a - 2 * b = 2 * (a - b) by ring]
    exact h
  have hfar : |s ^ 2 - r ^ 2| ≤ (1 / b) * (2 * |r| + 1) := by
    rw [show s ^ 2 - r ^ 2 = (s - r) * (s + r) by ring, abs_mul]
    apply mul_le_mul hsrabs _ (abs_nonneg _) (by positivity)
    have hadd := abs_add_le s r
    linarith
  have hcubic : (|r| + 1) ^ 3 ≤ 4 * (|r| ^ 3 + 1) := by
    have hfactor := mul_nonneg (by positivity : 0 ≤ |r| + 1) (sq_nonneg (|r| - 1))
    nlinarith only [hfactor]
  have hcube_even : 2 * |r| ^ 3 ≤ r ^ 2 + r ^ 4 := by
    have hfour : |r| ^ 4 = r ^ 4 := by
      calc
        _ = (|r| ^ 2) ^ 2 := by ring
        _ = (r ^ 2) ^ 2 := by rw [sq_abs]
        _ = _ := by ring
    rw [← hfour, ← sq_abs r]
    have hfactor := mul_nonneg (sq_nonneg |r|) (sq_nonneg (|r| - 1))
    nlinarith only [hfactor]
  have habs_even : 2 * |r| ≤ 1 + r ^ 2 := by
    rw [← sq_abs r]
    nlinarith only [sq_nonneg (|r| - 1)]
  calc
    _ = |((2 * a - 2 * b) ^ 2 - s ^ 2) + (s ^ 2 - r ^ 2)| := by congr 1; ring
    _ ≤ |(2 * a - 2 * b) ^ 2 - s ^ 2| + |s ^ 2 - r ^ 2| := abs_add_le ..
    _ ≤ (3 / b) * |s| ^ 3 + (1 / b) * (2 * |r| + 1) := add_le_add hnear hfar
    _ ≤ (3 / b) * (4 * (|r| ^ 3 + 1)) + (1 / b) * (2 * |r| + 1) := by
      gcongr
      exact (pow_le_pow_left₀ (abs_nonneg _) hsabs 3).trans hcubic
    _ ≤ (16 / b) * (1 + r ^ 2 + r ^ 4) := by
      rw [← sub_nonneg]
      have h : 0 ≤ (16 * (1 + r ^ 2 + r ^ 4) - (12 * (|r| ^ 3 + 1) + (2 * |r| + 1))) / b :=
        div_nonneg (by nlinarith only [hcube_even, habs_even, sq_nonneg r, pow_nonneg (sq_nonneg r) 2]) hb.le
      convert h using 1 <;> try rfl
      ring


/-- An averaged square-root residual bound follows from a pointwise comparison
with the standardized raw residual and the second and fourth central moments. -/
theorem sqrt_weighted_second_error {x : ℝ} {p : ℕ → ℝ} (hx : 1 ≤ x)
    (hp : ∀ y, 0 ≤ p y) (hm₀ : HasSum p 1)
    (hm₂ : HasSum (fun y ↦ p y * ((y : ℝ) - x) ^ 2) x)
    (hm₄ : HasSum (fun y ↦ p y * ((y : ℝ) - x) ^ 4) (x + 3 * x ^ 2))
    (z : ℕ → ℝ) (hz : ∀ y : ℕ,
      let r := ((y : ℝ) - x) / Real.sqrt x
      |z y - r ^ 2| ≤ (16 / Real.sqrt x) * (1 + r ^ 2 + r ^ 4)) :
    let f := fun y : ℕ ↦ p y * z y
    Summable f ∧ |(∑' y, f y) - 1| ≤ 96 / Real.sqrt x := by
  dsimp
  set b := Real.sqrt x
  set f := fun y : ℕ ↦ p y * z y
  set r := fun y : ℕ ↦ ((y : ℝ) - x) / b
  have hx₀ : 0 < x := by linarith
  have hb : 0 < b := Real.sqrt_pos.2 hx₀
  have hbb : b ^ 2 = x := Real.sq_sqrt hx₀.le
  have hb₄ : b ^ 4 = x ^ 2 := by rw [← hbb]; ring
  have h₂ : HasSum (fun y ↦ p y * r y ^ 2) 1 := by
    convert hm₂.mul_right (b ^ 2)⁻¹ using 1 <;> try rfl
    · funext y
      dsimp [r]
      rw [div_pow, div_eq_mul_inv]
      ring
    · rw [hbb, mul_inv_cancel₀ hx₀.ne']
  have h₄ : HasSum (fun y ↦ p y * r y ^ 4) (3 + x⁻¹) := by
    convert hm₄.mul_right (b ^ 4)⁻¹ using 1 <;> try rfl
    · funext y
      dsimp [r]
      rw [div_pow, div_eq_mul_inv]
      ring
    · rw [hb₄]
      field_simp
      ring
  let err := fun y ↦ f y - p y * r y ^ 2
  let bound := fun y ↦ p y * ((16 / b) * (1 + r y ^ 2 + r y ^ 4))
  have hbound : HasSum bound ((16 / b) * (5 + x⁻¹)) := by
    convert ((hm₀.add h₂).add h₄).mul_left (16 / b) using 1 <;> try rfl
    · funext y
      dsimp [bound]
      ring
    · ring
  have hpoint (y : ℕ) : ‖err y‖ ≤ bound y := by
    rw [Real.norm_eq_abs]
    dsimp [err, f, bound]
    rw [← mul_sub, abs_mul, abs_of_nonneg (hp y)]
    exact mul_le_mul_of_nonneg_left (hz y) (hp y)
  have herr : Summable err := hbound.summable.of_norm_bounded hpoint
  have hsum : Summable f := by
    convert herr.add h₂.summable using 1 <;> try rfl
    funext y
    dsimp [err]
    ring
  refine ⟨hsum, ?_⟩
  have habs := norm_tsum_le_tsum_norm (hbound.summable.of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) hpoint)
  rw [← h₂.tsum_eq, ← hsum.tsum_sub h₂.summable]
  calc
    |∑' y, err y| = ‖∑' y, err y‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∑' y, ‖err y‖ := habs
    _ ≤ ∑' y, bound y := Summable.tsum_le_tsum hpoint
      (hbound.summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hpoint) hbound.summable
    _ = (16 / b) * (5 + x⁻¹) := hbound.tsum_eq
    _ ≤ 96 / b := by
      have hInv : x⁻¹ ≤ 1 := by rw [← one_div]; exact (div_le_iff₀ hx₀).2 (by linarith)
      calc
        _ ≤ (16 / b) * (5 + 1) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = _ := by ring


/-- The width of count cell `y` after the variance-stabilizing transformation. -/
noncomputable def sqrtCountWidth (y : ℕ) : ℝ :=
  2 * (Real.sqrt ((y : ℝ) + 1) - Real.sqrt (y : ℝ))

theorem sqrtCountWidth_eq_div (y : ℕ) :
    sqrtCountWidth y = 2 / (Real.sqrt ((y : ℝ) + 1) + Real.sqrt (y : ℝ)) := by
  have h₀ : 0 ≤ (y : ℝ) := Nat.cast_nonneg y
  have h₁ : 0 ≤ (y : ℝ) + 1 := by positivity
  have hd : 0 < Real.sqrt ((y : ℝ) + 1) + Real.sqrt (y : ℝ) :=
    add_pos_of_pos_of_nonneg (Real.sqrt_pos.2 (by positivity)) (Real.sqrt_nonneg _)
  apply (eq_div_iff hd.ne').2
  unfold sqrtCountWidth
  calc
    _ = 2 * ((Real.sqrt ((y : ℝ) + 1)) ^ 2 - (Real.sqrt (y : ℝ)) ^ 2) := by ring
    _ = 2 := by rw [Real.sq_sqrt h₀, Real.sq_sqrt h₁]; ring

theorem sqrtCountWidth_pos (y : ℕ) : 0 < sqrtCountWidth y := by
  rw [sqrtCountWidth_eq_div]
  exact div_pos (by norm_num)
    (add_pos_of_pos_of_nonneg (Real.sqrt_pos.2 (by positivity)) (Real.sqrt_nonneg _))

theorem sqrtCountWidth_le_two (y : ℕ) : sqrtCountWidth y ≤ 2 := by
  rw [sqrtCountWidth_eq_div]
  have h₁ : 1 ≤ Real.sqrt ((y : ℝ) + 1) := by
    calc
      1 = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ _ := Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) y])
  have hd : 0 < Real.sqrt ((y : ℝ) + 1) + Real.sqrt (y : ℝ) :=
    add_pos_of_pos_of_nonneg (Real.sqrt_pos.2 (by positivity)) (Real.sqrt_nonneg _)
  apply (div_le_iff₀ hd).2
  linarith [Real.sqrt_nonneg (y : ℝ)]

/-- The transformed cell width has logarithm `-log(y)/2` up to a summably
controlled correction, with the count-zero cell included. -/
theorem sqrtCountWidth_log_error (y : ℕ) :
    |Real.log (sqrtCountWidth y) + Real.log (max (y : ℝ) 1) / 2| ≤
      1 / max (y : ℝ) 1 := by
  by_cases hy : y = 0
  · subst y
    norm_num [sqrtCountWidth, abs_of_nonneg (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hy₁ : 1 ≤ (y : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hy
  have hy₀ : 0 < (y : ℝ) := by linarith
  rw [max_eq_left hy₁]
  set a := Real.sqrt (y : ℝ)
  set b := Real.sqrt ((y : ℝ) + 1)
  have ha : 0 < a := Real.sqrt_pos.2 hy₀
  have hab : a ≤ b := Real.sqrt_le_sqrt (by linarith)
  have hb : 0 < b := ha.trans_le hab
  have hs : 0 < b + a := by positivity
  have heq :
      Real.log (sqrtCountWidth y) + Real.log (y : ℝ) / 2 =
        -Real.log ((b + a) / (2 * a)) := by
    rw [sqrtCountWidth_eq_div]
    change Real.log (2 / (b + a)) + Real.log (y : ℝ) / 2 =
      -Real.log ((b + a) / (2 * a))
    rw [← Real.log_sqrt hy₀.le]
    change Real.log (2 / (b + a)) + Real.log a = _
    rw [Real.log_div (by norm_num : (2 : ℝ) ≠ 0) hs.ne',
      Real.log_div hs.ne' (by positivity : 2 * a ≠ 0),
      Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) ha.ne']
    ring
  have hge : 1 ≤ (b + a) / (2 * a) := (le_div_iff₀ (by positivity)).2 (by linarith)
  have hle : (b + a) / (2 * a) ≤ b / a := by
    rw [div_le_div_iff₀ (by positivity) ha]
    nlinarith only [mul_le_mul_of_nonneg_right hab ha.le]
  rw [heq, abs_neg, abs_of_nonneg (Real.log_nonneg hge)]
  calc
    _ ≤ Real.log (b / a) := Real.log_le_log (by positivity) hle
    _ = Real.log (((y : ℝ) + 1) / (y : ℝ)) / 2 := by
      rw [Real.log_div hb.ne' ha.ne']
      dsimp [b, a]
      rw [Real.log_sqrt (by positivity : (0 : ℝ) ≤ (y : ℝ) + 1),
        Real.log_sqrt hy₀.le, Real.log_div (by positivity : (y : ℝ) + 1 ≠ 0) hy₀.ne']
      ring
    _ ≤ ((((y : ℝ) + 1) / (y : ℝ)) - 1) / 2 := by
      gcongr
      exact Real.log_le_sub_one_of_pos (by positivity)
    _ ≤ 1 / (y : ℝ) := by
      have hinv : 0 ≤ 1 / (y : ℝ) := by positivity
      rw [add_div, div_self hy₀.ne']
      linarith


private theorem inv_max_count_le {x y : ℝ} (hx : 0 < x) :
    1 / max y 1 ≤ 2 / x + (4 / x ^ 2) * (y - x) ^ 2 := by
  have hm : 0 < max y 1 := (zero_lt_one' ℝ).trans_le (le_max_right y 1)
  by_cases h : x / 2 ≤ y
  · calc
      _ ≤ 1 / (x / 2) := one_div_le_one_div_of_le (by positivity) (h.trans (le_max_left y 1))
      _ = 2 / x := by ring
      _ ≤ _ := by
        have h₀ : 0 ≤ (4 / x ^ 2) * (y - x) ^ 2 := by positivity
        linarith
  · have hlt : y < x / 2 := lt_of_not_ge h
    calc
      _ ≤ 1 / 1 := one_div_le_one_div_of_le (by norm_num) (le_max_right y 1)
      _ ≤ (4 / x ^ 2) * (y - x) ^ 2 := by
        norm_num
        rw [show (4 / x ^ 2) * (y - x) ^ 2 = (4 * (y - x) ^ 2) / x ^ 2 by ring]
        apply (le_div_iff₀ (by positivity)).2
        have hsq := pow_le_pow_left₀ (show 0 ≤ x / 2 by positivity)
          (show x / 2 ≤ x - y by linarith) 2
        nlinarith only [hsq]
      _ ≤ _ := by
        have h₀ : 0 ≤ 2 / x := by positivity
        linarith

/-- Averaging the logarithmic width correction only requires normalization and
the central second moment, and includes the probability of count zero. -/
theorem sqrtCountWidth_weighted_log_error {x : ℝ} {p : ℕ → ℝ} (hx : 0 < x)
    (hp : ∀ y, 0 ≤ p y) (hm₀ : HasSum p 1)
    (hm₂ : HasSum (fun y ↦ p y * ((y : ℝ) - x) ^ 2) x) :
    let e := fun y : ℕ ↦ p y *
      (Real.log (sqrtCountWidth y) + Real.log (max (y : ℝ) 1) / 2)
    Summable e ∧ |∑' y, e y| ≤ 6 / x := by
  dsimp
  set e := fun y : ℕ ↦ p y *
    (Real.log (sqrtCountWidth y) + Real.log (max (y : ℝ) 1) / 2)
  let bound := fun y : ℕ ↦ (2 / x) * p y + (4 / x ^ 2) * (p y * ((y : ℝ) - x) ^ 2)
  have hsum : HasSum bound (6 / x) := by
    convert (hm₀.mul_left (2 / x)).add (hm₂.mul_left (4 / x ^ 2)) using 1 <;> try rfl
    field_simp
    ring
  have hpoint (y : ℕ) : ‖e y‖ ≤ bound y := by
    rw [Real.norm_eq_abs]
    dsimp [e, bound]
    rw [abs_mul, abs_of_nonneg (hp y)]
    calc
      _ ≤ p y * (1 / max (y : ℝ) 1) :=
        mul_le_mul_of_nonneg_left (sqrtCountWidth_log_error y) (hp y)
      _ ≤ p y * (2 / x + (4 / x ^ 2) * ((y : ℝ) - x) ^ 2) :=
        mul_le_mul_of_nonneg_left (inv_max_count_le hx) (hp y)
      _ = _ := by ring
  refine ⟨hsum.summable.of_norm_bounded hpoint, ?_⟩
  have he := hsum.summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hpoint
  calc
    |∑' y, e y| = ‖∑' y, e y‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∑' y, ‖e y‖ := norm_tsum_le_tsum_norm he
    _ ≤ ∑' y, bound y := Summable.tsum_le_tsum hpoint he hsum.summable
    _ = _ := hsum.tsum_eq


theorem poisson_jitter_second_error {x : ℝ} (hx : 1 ≤ x) (u : ℕ → ℝ)
    (hu₀ : ∀ y, 0 ≤ u y) (hu₁ : ∀ y, u y ≤ 1) :
    let f := fun y : ℕ ↦ poissonTrans 0 x y *
      (2 * Real.sqrt ((y : ℝ) + u y) - 2 * Real.sqrt x) ^ 2
    Summable f ∧ |(∑' y, f y) - 1| ≤ 96 / Real.sqrt x := by
  have h : 0 ≤ x := by linarith
  exact sqrt_weighted_second_error hx (poisson_nonneg h) (poisson_hasSum_one h)
    (poisson_hasSum_variance h) (poisson_hasSum_fourthCentral h) _
    (fun y ↦ poisson_jitter_square_error hx (Nat.cast_nonneg y) (hu₀ y) (hu₁ y))

/-- The second moment about `2 sqrt x` tends to one uniformly over per-cell
jitter choices. The jitter may also depend on the intensity. -/
theorem poisson_jitter_second_tendsto (u : ℝ → ℕ → ℝ)
    (hu₀ : ∀ x y, 0 ≤ u x y) (hu₁ : ∀ x y, u x y ≤ 1) :
    Tendsto (fun x : ℝ ↦ ∑' y : ℕ, poissonTrans 0 x y *
      (2 * Real.sqrt ((y : ℝ) + u x y) - 2 * Real.sqrt x) ^ 2) atTop (nhds 1) := by
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  have hl := Real.tendsto_sqrt_atTop.eventually_gt_atTop (96 / ε)
  filter_upwards [eventually_ge_atTop (1 : ℝ), hl] with x hx h
  rw [Real.dist_eq]
  exact (poisson_jitter_second_error hx (u x) (hu₀ x) (hu₁ x)).2.trans_lt
    ((div_lt_iff₀ (Real.sqrt_pos.2 (by linarith))).2
      (by simpa [mul_comm] using (div_lt_iff₀ hε).1 h))

theorem poisson_jitter_log_width_error {x : ℝ} (hx : 0 < x) :
    let e := fun y : ℕ ↦ poissonTrans 0 x y *
      (Real.log (sqrtCountWidth y) + Real.log (max (y : ℝ) 1) / 2)
    Summable e ∧ |∑' y, e y| ≤ 6 / x :=
  sqrtCountWidth_weighted_log_error hx (poisson_nonneg hx.le) (poisson_hasSum_one hx.le)
    (poisson_hasSum_variance hx.le)

theorem poisson_log_sqrtCountWidth_summable {x : ℝ} (hx : 0 ≤ x) :
    Summable (fun y : ℕ ↦ poissonTrans 0 x y * Real.log (sqrtCountWidth y)) := by
  let p := poissonTrans 0 x
  have hbound : Summable (fun y : ℕ ↦ p y + p y * (y : ℝ)) :=
    (poisson_hasSum_one hx).summable.add (poisson_hasSum_mean hx).summable
  apply hbound.of_norm_bounded
  intro y
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (poisson_nonneg hx y)]
  have hm : 1 ≤ max (y : ℝ) 1 := le_max_right _ _
  have hn : 0 ≤ (y : ℝ) := Nat.cast_nonneg y
  have hM : max (y : ℝ) 1 ≤ (y : ℝ) + 1 := max_le (by linarith) (by linarith)
  have hlog₀ : 0 ≤ Real.log (max (y : ℝ) 1) := Real.log_nonneg hm
  have hlog : Real.log (max (y : ℝ) 1) ≤ (y : ℝ) := by
    have h := Real.log_le_sub_one_of_pos (by linarith : 0 < max (y : ℝ) 1)
    linarith
  have hinv : 1 / max (y : ℝ) 1 ≤ 1 := (div_le_iff₀ (by linarith)).2 (by linarith)
  have herr := abs_le.1 (sqrtCountWidth_log_error y)
  have habs : |Real.log (sqrtCountWidth y)| ≤ 1 + (y : ℝ) := abs_le.2 ⟨by linarith, by linarith⟩
  calc
    _ ≤ p y * (1 + (y : ℝ)) := mul_le_mul_of_nonneg_left habs (poisson_nonneg hx y)
    _ = _ := by ring

/-- The logarithmic cell width cancels the growth of Poisson count entropy. -/
theorem poisson_cell_log_width_tendsto :
    Tendsto (fun x : ℝ ↦ (∑' y : ℕ, poissonTrans 0 x y *
      Real.log (sqrtCountWidth y)) + Real.log x / 2) atTop (nhds 0) := by
  let e := fun (x : ℝ) (y : ℕ) ↦ poissonTrans 0 x y *
    (Real.log (sqrtCountWidth y) + Real.log (max (y : ℝ) 1) / 2)
  let r := fun (x : ℝ) (y : ℕ) ↦ poissonTrans 0 x y * Real.log (max (y : ℝ) 1 / x)
  have he : Tendsto (fun x ↦ ∑' y, e x y) atTop (nhds 0) := by
    refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
    have hl : ∀ᶠ x : ℝ in atTop, 6 / ε < x := eventually_gt_atTop _
    filter_upwards [hl] with x hx
    have h₀ : 0 < x := (by positivity : 0 < 6 / ε).trans hx
    rw [Real.dist_eq, sub_zero]
    exact (poisson_jitter_log_width_error h₀).2.trans_lt
      ((div_lt_iff₀ h₀).2 (by simpa [mul_comm] using (div_lt_iff₀ hε).1 hx))
  have hr : Tendsto (fun x ↦ ∑' y, r x y) atTop (nhds 0) := poisson_log_ratio_tendsto
  have h := he.sub (hr.div_const 2)
  rw [zero_div, sub_zero] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
  have hx₀ : 0 < x := by linarith
  have he_sum := (poisson_jitter_log_width_error hx₀).1
  have hr_sum : Summable (r x) := ((poisson_abs_log_ratio_sum_le hx).1).of_norm_bounded
    (fun y ↦ by dsimp [r]; simp only [abs_mul, abs_of_nonneg (poisson_nonneg hx₀.le y), le_refl])
  have hw_sum := poisson_log_sqrtCountWidth_summable hx₀.le
  have hp_sum := (poisson_hasSum_one hx₀.le).mul_right (Real.log x / 2)
  change (∑' y, e x y) - (∑' y, r x y) / 2 =
    (∑' y, poissonTrans 0 x y * Real.log (sqrtCountWidth y)) + Real.log x / 2
  have hterm (y : ℕ) :
      poissonTrans 0 x y * Real.log (sqrtCountWidth y) + poissonTrans 0 x y * (Real.log x / 2) =
        e x y - r x y / 2 := by
    have hm : 0 < max (y : ℝ) 1 := (by norm_num : (0 : ℝ) < 1).trans_le (le_max_right _ _)
    dsimp [e, r]
    rw [Real.log_div hm.ne' hx₀.ne']
    ring
  simpa only [one_mul] using
    ((he_sum.hasSum.sub (hr_sum.hasSum.div_const 2)).congr_fun hterm).unique
      (hw_sum.hasSum.add hp_sum)

end PoissonCapacityLemmas
end

section
open Filter MeasureTheory Real
open scoped Topology

namespace PoissonCapacityLemmas

open OMA.S_itp_poisson_channel_discrete_capacity_original_square_root

lemma jitterWidth_eq_sqrtCountWidth (y : ℕ) : jitterWidth y = sqrtCountWidth y := by
  unfold jitterWidth sqrtCountWidth
  ring

/-- Conditional differential entropy in nats after spreading each count uniformly
over its variance-stabilized interval. -/
noncomputable def poissonJitterEntropy (x : ℝ) : ℝ :=
  Real.log 2 * (∑' y : ℕ, negPLogP (poissonTrans 0 x y)) +
    ∑' y : ℕ, poissonTrans 0 x y * Real.log (jitterWidth y)

lemma poisson_log_jitterWidth_summable {x : ℝ} (hx : 0 ≤ x) :
    Summable (fun y : ℕ ↦ poissonTrans 0 x y * Real.log (jitterWidth y)) := by
  simpa only [jitterWidth_eq_sqrtCountWidth] using poisson_log_sqrtCountWidth_summable hx

lemma poisson_jitter_entropy_tendsto :
    Tendsto poissonJitterEntropy atTop (𝓝 ((Real.log (2 * Real.pi) + 1) / 2)) := by
  have h := poisson_entropy_tendsto.add poisson_cell_log_width_tendsto
  rw [add_zero] at h
  refine h.congr' (Filter.Eventually.of_forall fun x ↦ ?_)
  unfold poissonJitterEntropy
  simp only [jitterWidth_eq_sqrtCountWidth]
  ring

lemma log_jitterWidth_lower (y : ℕ) : -(y : ℝ) / 2 ≤ Real.log (jitterWidth y) := by
  have h₁ : 0 < Real.sqrt ((y : ℝ) + 1) := by positivity
  have h₂ : 0 < Real.sqrt ((y : ℝ) + 1) + Real.sqrt (y : ℝ) := by positivity
  have hbound : 1 / Real.sqrt ((y : ℝ) + 1) ≤ jitterWidth y := by
    rw [jitterWidth_eq_sqrtCountWidth, sqrtCountWidth_eq_div, div_le_div_iff₀ h₁ h₂]
    have hle : Real.sqrt (y : ℝ) ≤ Real.sqrt ((y : ℝ) + 1) :=
      Real.sqrt_le_sqrt (by linarith)
    linarith
  have hlog := Real.log_le_log (by positivity) hbound
  rw [Real.log_div one_ne_zero h₁.ne', Real.log_one, zero_sub, Real.log_sqrt (by positivity)] at hlog
  have h := Real.log_le_sub_one_of_pos (show 0 < (y : ℝ) + 1 by positivity)
  linarith

private lemma log_jitterWidth_weighted_lower {x : ℝ} (hx : 0 ≤ x) :
    -x / 2 ≤ ∑' y : ℕ, poissonTrans 0 x y * Real.log (jitterWidth y) := by
  have hl : HasSum (fun y : ℕ ↦ poissonTrans 0 x y * (-(y : ℝ) / 2)) (-x / 2) := by
    convert (poisson_hasSum_mean hx).mul_right (-1 / 2) using 1 <;> try rfl
    · ext y
      ring
    · ring
  rw [← hl.tsum_eq]
  exact hl.summable.tsum_le_tsum (fun y ↦ mul_le_mul_of_nonneg_left (log_jitterWidth_lower y)
    (poisson_nonneg hx y)) (poisson_log_jitterWidth_summable hx)

lemma poisson_jitter_entropy_lower {x : ℝ} (hx : 0 ≤ x) :
    -x / 2 ≤ poissonJitterEntropy x := by
  unfold poissonJitterEntropy
  have hH : 0 ≤ Real.log 2 * (∑' y : ℕ, negPLogP (poissonTrans 0 x y)) := by
    apply mul_nonneg (Real.log_nonneg (by norm_num))
    apply tsum_nonneg
    intro y
    have hp : 0 ≤ poissonTrans 0 x y := poisson_nonneg hx y
    have hsum := poisson_hasSum_one hx
    have hle : poissonTrans 0 x y ≤ 1 := hsum.tsum_eq ▸ hsum.summable.le_tsum y (fun n _ ↦ poisson_nonneg hx n)
    by_cases h : poissonTrans 0 x y ≤ 0
    · simp [negPLogP, h]
    · simp only [negPLogP, if_neg h, log2, neg_mul]
      have hlog : Real.log (poissonTrans 0 x y) / Real.log 2 ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos hp hle) (Real.log_nonneg (by norm_num))
      exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hp hlog)
  linarith [log_jitterWidth_weighted_lower hx]

lemma poisson_entropy_nats_hasSum_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    HasSum (fun y : ℕ ↦ -poissonTrans 0 x y * Real.log (poissonTrans 0 x y))
      (Real.log 2 * (∑' y : ℕ, negPLogP (poissonTrans 0 x y))) := by
  rcases eq_or_lt_of_le hx with rfl | hpos
  · have hzero (y : ℕ) : -poissonTrans 0 0 y * Real.log (poissonTrans 0 0 y) = 0 := by
      cases y <;> simp [poisson_formula]
    have hzero' (y : ℕ) : negPLogP (poissonTrans 0 0 y) = 0 := by
      cases y <;> simp [poisson_formula, negPLogP, log2]
    simpa only [hzero, hzero', tsum_zero, mul_zero] using (hasSum_zero (α := ℝ) (β := ℕ))
  · simpa only [mul_neg, neg_mul] using poisson_entropy_nats_hasSum hpos

/-- The prepared expression is the differential entropy of the jittered Poisson law. -/
lemma poisson_jitterDensity_entropy {x : ℝ} (hx : 0 ≤ x) :
    Integrable (fun t ↦ -jitterDensity (poissonTrans 0 x) t *
      Real.log (jitterDensity (poissonTrans 0 x) t)) ∧
    (∫ t, -jitterDensity (poissonTrans 0 x) t *
      Real.log (jitterDensity (poissonTrans 0 x) t)) = poissonJitterEntropy x := by
  have h := poisson_entropy_nats_hasSum_of_nonneg hx
  simpa only [poissonJitterEntropy, h.tsum_eq] using
    jitterDensity_entropy h.summable (poisson_log_jitterWidth_summable hx)

end PoissonCapacityLemmas
end

section
open Filter
open scoped BigOperators Topology

namespace PoissonCapacityLemmas

open OMA.S_itp_poisson_channel_discrete_capacity_original_square_root

noncomputable def dualCountLaw (a : ℕ) (b c : ℝ) (B : ℕ) (hb : 0 < b) (hc : 0 ≤ c) :
    CountableLaw where
  pmf := dualPmf a b c B
  nonneg := fun y => (dualPmf_pos a hb hc B y).le
  hasSum := dualPmf_hasSum_one a hb hc B
  firstMoment := dualPmf_firstMoment a hb hc B

noncomputable def poissonDualTailMean (x : ℝ) (a : ℕ) : ℝ :=
  ∑' y, poissonTrans 0 x y * max (dualCellStart y - dualCellStart a) 0

noncomputable def poissonDualLowMass (x : ℝ) (B : ℕ) : ℝ :=
  ∑ y ∈ Finset.range (B + 1), poissonTrans 0 x y

theorem dualCellWidth_eq_jitterWidth (y : ℕ) : dualCellWidth y = jitterWidth y := by
  simp only [dualCellWidth, dualCellStart, jitterWidth, Nat.cast_add, Nat.cast_one]

private theorem poisson_dual_tail_summable {x : ℝ} (hx : 0 ≤ x) (a : ℕ) :
    Summable (fun y => poissonTrans 0 x y * max (dualCellStart y - dualCellStart a) 0) := by
  apply ((poisson_hasSum_mean hx).summable.add (poisson_hasSum_one hx).summable).of_nonneg_of_le
  · intro y
    exact mul_nonneg (poisson_nonneg hx y) (le_max_right _ _)
  · intro y
    have hh : max (dualCellStart y - dualCellStart a) 0 ≤ (y : ℝ) + 1 := by
      refine max_le ?_ (by positivity)
      linarith [dualCellStart_le_add_one y, dualCellStart_nonneg a]
    calc
      _ ≤ poissonTrans 0 x y * ((y : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left hh (poisson_nonneg hx y)
      _ = _ := by ring

theorem poissonDualTailMean_nonneg {x : ℝ} (hx : 0 ≤ x) (a : ℕ) :
    0 ≤ poissonDualTailMean x a :=
  tsum_nonneg (fun y => mul_nonneg (poisson_nonneg hx y) (le_max_right _ _))

theorem poissonDualTailMean_le_one {x : ℝ} (hx : 0 ≤ x) {a : ℕ} (ha : x ≤ (a : ℝ)) :
    poissonDualTailMean x a ≤ 1 := by
  rcases hx.eq_or_lt with rfl | hx
  · unfold poissonDualTailMean
    have hzero (y : ℕ) :
        poissonTrans 0 0 y * max (dualCellStart y - dualCellStart a) 0 = 0 := by
      cases y with
      | zero =>
        have hz : dualCellStart 0 = 0 := by simp [dualCellStart]
        rw [hz, zero_sub, max_eq_right (neg_nonpos.mpr (dualCellStart_nonneg a)), mul_zero]
      | succ y => simp [poisson_formula]
    simp [hzero]
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.2 hx
  have hs' := Real.sq_sqrt hx.le
  have ha' : 2 * Real.sqrt x ≤ dualCellStart a := by
    unfold dualCellStart
    gcongr
  have h (y : ℕ) :
      max (dualCellStart y - dualCellStart a) 0 ≤ (((y : ℝ) - x) ^ 2 / x + 1) / 2 := by
    have ht : dualCellStart y - dualCellStart a ≤ ((y : ℝ) - x) / Real.sqrt x := by
      apply (le_div_iff₀ hs).2
      have hh := sq_nonneg (Real.sqrt (y : ℝ) - Real.sqrt x)
      have hm := mul_le_mul_of_nonneg_right ha' hs.le
      unfold dualCellStart at *
      nlinarith [Real.sq_sqrt (Nat.cast_nonneg y : 0 ≤ (y : ℝ))]
    refine max_le (ht.trans ?_) (by positivity)
    have heq : (((y : ℝ) - x) / Real.sqrt x) ^ 2 = ((y : ℝ) - x) ^ 2 / x := by
      rw [div_pow, hs']
    nlinarith [sq_nonneg (((y : ℝ) - x) / Real.sqrt x - 1), heq]
  have hsum : HasSum (fun y : ℕ => poissonTrans 0 x y * ((((y : ℝ) - x) ^ 2 / x + 1) / 2)) 1 := by
    have hh := (((poisson_hasSum_variance hx.le).div_const x).add
      (poisson_hasSum_one hx.le)).div_const 2
    have hv (y : ℕ) :
        ((poissonTrans 0 x y * ((y : ℝ) - x) ^ 2 / x + poissonTrans 0 x y) / 2) =
          poissonTrans 0 x y * ((((y : ℝ) - x) ^ 2 / x + 1) / 2) := by ring
    simpa [hv, hx.ne'] using hh
  unfold poissonDualTailMean
  rw [← hsum.tsum_eq]
  exact (poisson_dual_tail_summable hx.le a).tsum_le_tsum
    (fun y => mul_le_mul_of_nonneg_left (h y) (poisson_nonneg hx.le y)) hsum.summable

theorem poissonDualLowMass_nonneg {x : ℝ} (hx : 0 ≤ x) (B : ℕ) :
    0 ≤ poissonDualLowMass x B := Finset.sum_nonneg (fun y _ => poisson_nonneg hx y)

theorem poissonDualLowMass_ge_half {x : ℝ} (hx : 0 ≤ x) (B : ℕ) (hB : 2 * x ≤ (B : ℝ) + 1) :
    1 / 2 ≤ poissonDualLowMass x B := by
  let p := poissonTrans 0 x
  let high : ℕ → ℝ := fun y => if B < y then p y else 0
  let low : ℕ → ℝ := fun y => if y ≤ B then p y else 0
  have hlow : Summable low := summable_of_ne_finset_zero (s := Finset.range (B+1))
    (fun y hy => by simp [low, show ¬ y ≤ B by simpa [Finset.mem_range, Nat.lt_succ_iff] using hy])
  have htlow : (∑' y, low y) = poissonDualLowMass x B := by
    rw [tsum_eq_sum (s := Finset.range (B+1)) (by
        intro y hy
        simp [low, show ¬ y ≤ B by simpa [Finset.mem_range, Nat.lt_succ_iff] using hy])]
    exact Finset.sum_congr rfl (fun y hy => by simp [low, p, Nat.lt_succ_iff.mp (Finset.mem_range.mp hy)])
  have hpos : 0 < (B : ℝ) + 1 := by positivity
  have hp : Summable p := (poisson_hasSum_one hx).summable
  have hsum := (poisson_hasSum_mean hx).div_const ((B : ℝ) + 1)
  have hdom (y : ℕ) : high y ≤ (p y * (y : ℝ)) / ((B : ℝ) + 1) := by
    unfold high
    split
    · rename_i hy
      apply (le_div_iff₀ hpos).2
      apply mul_le_mul_of_nonneg_left _ (poisson_nonneg hx y)
      exact_mod_cast Nat.succ_le_of_lt hy
    · exact div_nonneg (mul_nonneg (poisson_nonneg hx y) (Nat.cast_nonneg y)) hpos.le
  have hhigh : Summable high := hsum.summable.of_nonneg_of_le (fun y => by
    unfold high
    split <;> simp [p, poisson_nonneg hx]) hdom
  have ht := hhigh.tsum_le_tsum hdom hsum.summable
  rw [hsum.tsum_eq] at ht
  have h₁ : (∑' y, high y) + poissonDualLowMass x B = 1 := by
    rw [← htlow, ← hhigh.tsum_add hlow]
    have hpt (y : ℕ) : high y + low y = p y := by
      by_cases hy : B < y
      · simp [high, low, hy, Nat.not_le.mpr hy]
      · simp [high, low, hy, Nat.le_of_not_gt hy]
    simp_rw [hpt]
    exact (poisson_hasSum_one hx).tsum_eq
  have h₂ : x / ((B : ℝ) + 1) ≤ 1 / 2 := (div_le_iff₀ hpos).2 (by linarith)
  linarith

private theorem dual_mul_log_algebra (p w t b c C : ℝ) (h : Prop) [Decidable h] :
    p * (w - t / b + (if h then c else 0) - C) =
      p * w - p * t / b + c * (if h then p else 0) - p * C := by
  split <;> ring

theorem poisson_dual_relative_identity {x : ℝ} (hx : 0 ≤ x) (a : ℕ) {b c : ℝ}
    (hb : 0 < b) (hc : 0 ≤ c) (B : ℕ) :
    countableRelativeEntropy (poissonTrans 0 x) (dualPmf a b c B) =
      Real.log (dualZ a b c B) - poissonJitterEntropy x +
        poissonDualTailMean x a / b - c * poissonDualLowMass x B := by
  let p := poissonTrans 0 x
  have hp := (poisson_hasSum_one hx).summable
  let q := dualCountLaw a b c B hb hc
  let C := Real.log (dualZ a b c B)
  let w : ℕ → ℝ := fun y => p y * Real.log (jitterWidth y)
  let t : ℕ → ℝ := fun y => p y * max (dualCellStart y - dualCellStart a) 0
  let l : ℕ → ℝ := fun y => if y ≤ B then p y else 0
  have hl : Summable l := summable_of_ne_finset_zero (s := Finset.range (B+1))
    (fun y hy => by simp [l, show ¬ y ≤ B by simpa [Finset.mem_range, Nat.lt_succ_iff] using hy])
  have htl : (∑' y, l y) = poissonDualLowMass x B := by
    rw [tsum_eq_sum (s := Finset.range (B+1)) (by
        intro y hy
        simp [l, show ¬ y ≤ B by simpa [Finset.mem_range, Nat.lt_succ_iff] using hy])]
    exact Finset.sum_congr rfl (fun y hy => by simp [l, p, Nat.lt_succ_iff.mp (Finset.mem_range.mp hy)])
  have hw : Summable w := poisson_log_jitterWidth_summable hx
  have ht : Summable t := poisson_dual_tail_summable hx a
  have hlog := dualPmf_log_summable a hb hc B p (poisson_nonneg hx)
    hp (by simpa only [mul_comm] using (poisson_hasSum_mean hx).summable)
  have h₁ (y : ℕ) : p y * Real.log (dualPmf a b c B y) =
      w y - t y / b + c * l y - p y * C := by
    rw [dualPmf_log a hb hc B y, dualCellWidth_eq_jitterWidth]
    exact dual_mul_log_algebra _ _ _ _ _ _ (y ≤ B)
  let S := ∑' y, w y
  let T := ∑' y, t y
  have hsum : HasSum (fun y => p y * Real.log (dualPmf a b c B y))
      (S - T / b + c * poissonDualLowMass x B - C) := by
    have h₀ := ((hw.hasSum.sub (ht.hasSum.div_const b)).add (hl.hasSum.mul_left c)).sub
      ((poisson_hasSum_one hx).mul_right C)
    simp only [htl, one_mul] at h₀
    change HasSum (fun y => w y - t y / b + c * l y - p y * C)
      (S - T / b + c * poissonDualLowMass x B - C) at h₀
    simpa only [h₁] using h₀
  have hH : countableEntropy (poissonLaw x hx) =
      Real.log 2 * ∑' y, negPLogP (poissonTrans 0 x y) :=
    (poisson_entropy_nats_hasSum_of_nonneg hx).tsum_eq
  change countableRelativeEntropy (poissonLaw x hx).pmf q.pmf = _
  rw [countableRelativeEntropy_eq (poissonLaw x hx) q hlog]
  change -countableEntropy (poissonLaw x hx) - (∑' y, p y * Real.log (dualPmf a b c B y)) = _
  rw [hsum.tsum_eq, hH]
  change -(Real.log 2 * ∑' y, negPLogP (p y)) -
        (S - T / b + c * poissonDualLowMass x B - C) =
      C - (Real.log 2 * (∑' y, negPLogP (p y)) + S) + T / b -
        c * poissonDualLowMass x B
  abel

/-- Uniform information radius bound from the asymptotic entropy of the root-jittered row. -/
theorem poisson_dual_upper {ε : ℝ} (hε : 0 < ε) :
    ∃ (B : ℕ) (c : ℝ), 0 ≤ c ∧ ∀ᶠ m : ℕ in atTop,
      0 < m ∧ ∀ (x : ℝ), 0 ≤ x → x ≤ (m : ℝ) ^ 2 →
        countableRelativeEntropy (poissonTrans 0 x)
          (dualPmf (m ^ 2) (Real.sqrt (2 * (m : ℝ))) c B) ≤
            Real.log (2 * (m : ℝ)) - (Real.log (2 * Real.pi) + 1) / 2 + ε := by
  let hG := (Real.log (2 * Real.pi) + 1) / 2
  let δ := ε / 3
  have hδ : 0 < δ := by unfold δ; positivity
  have hT' : ∀ᶠ x in atTop, hG - δ < poissonJitterEntropy x :=
    poisson_jitter_entropy_tendsto.eventually (lt_mem_nhds (sub_lt_self hG hδ))
  obtain ⟨T, hT⟩ := eventually_atTop.1 hT'
  let U := max T 0
  let B := ⌈2 * U⌉₊
  let c := 2 * max (hG + U / 2) 0
  have hc : 0 ≤ c := mul_nonneg (by norm_num) (le_max_right _ _)
  have hB : 2 * U ≤ (B : ℝ) := Nat.le_ceil _
  have habsorb (x : ℝ) (hx : 0 ≤ x) :
      hG - δ ≤ poissonJitterEntropy x + c * poissonDualLowMass x B := by
    by_cases hTx : T ≤ x
    · linarith [hT x hTx, mul_nonneg hc (poissonDualLowMass_nonneg hx B)]
    · have hxU : x ≤ U := (le_of_lt (lt_of_not_ge hTx)).trans (le_max_left _ _)
      have hbB : 2 * x ≤ (B : ℝ) + 1 := by linarith
      have hm := mul_le_mul_of_nonneg_left (poissonDualLowMass_ge_half hx B hbB) hc
      have hmax : hG + U / 2 ≤ max (hG + U / 2) 0 := le_max_left _ _
      unfold c at hm
      linarith [poisson_jitter_entropy_lower hx]
  let L : ℕ → ℝ := fun m => 2 * (m : ℝ)
  let b : ℕ → ℝ := fun m => Real.sqrt (L m)
  let Z : ℕ → ℝ := fun m => dualZ (m ^ 2) (b m) c B
  have hL : Tendsto L atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2)
  have hb : Tendsto b atTop atTop := Real.tendsto_sqrt_atTop.comp hL
  have hb' : Tendsto (fun m => 1 / b m) atTop (𝓝 (0 : ℝ)) :=
    tendsto_const_nhds.div_atTop hb
  have hratio : Tendsto (fun m => Z m / L m) atTop (𝓝 1) := tendsto_dualZ_normalized hc B
  have hlog : Tendsto (fun m => Real.log (Z m / L m)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp hratio
  refine ⟨B, c, hc, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℕ), hb'.eventually (gt_mem_nhds hδ),
    hlog.eventually (gt_mem_nhds hδ)] with m hm hbδ hlδ
  refine ⟨hm, fun x hx hxm => ?_⟩
  have hLm : 0 < L m := by unfold L; positivity
  have hbm : 0 < b m := Real.sqrt_pos.2 hLm
  have hZm : 0 < Z m := dualZ_pos (m ^ 2) hbm hc B
  change Real.log (Z m / L m) < δ at hlδ
  rw [Real.log_div hZm.ne' hLm.ne'] at hlδ
  change 1 / b m < δ at hbδ
  change countableRelativeEntropy (poissonTrans 0 x) (dualPmf (m ^ 2) (b m) c B) ≤
    Real.log (L m) - hG + ε
  have htail := div_le_div_of_nonneg_right
    (poissonDualTailMean_le_one hx (show x ≤ ((m ^ 2 : ℕ) : ℝ) by exact_mod_cast hxm)) hbm.le
  rw [poisson_dual_relative_identity hx (m ^ 2) hbm hc B]
  change Real.log (Z m) - poissonJitterEntropy x + poissonDualTailMean x (m ^ 2) / b m -
    c * poissonDualLowMass x B ≤ _
  linarith [habsorb x hx, show 3 * δ = ε by unfold δ; ring]

end PoissonCapacityLemmas
end

section
open scoped BigOperators

namespace PoissonCapacityLemmas

/-- Bounds a variance-one Gaussian whose argument is the difference of two points
in unit cells with indices separated by `j`. -/
noncomputable def gaussianCellMajorant (j : ℤ) : ℝ :=
  Real.exp (-(max 0 (|(j : ℝ)| - 1)) ^ 2 / 2)

theorem gaussianCellMajorant_nonneg (j : ℤ) : 0 ≤ gaussianCellMajorant j :=
  (Real.exp_pos _).le

theorem summable_gaussianCellMajorant : Summable gaussianCellMajorant := by
  have hgeom : Summable (fun n : ℕ => Real.exp (-(n : ℝ) / 2)) := by
    have hg := summable_geometric_of_norm_lt_one (x := Real.exp (-(1 : ℝ) / 2)) (by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_lt_one_iff]
      norm_num)
    refine hg.congr fun n => ?_
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hint : Summable (fun j : ℤ => Real.exp (1 - |(j : ℝ)| / 2)) := by
    refine summable_int_iff_summable_nat_and_neg.mpr ⟨?_, ?_⟩
    · refine (hgeom.mul_left (Real.exp 1)).congr fun n => ?_
      simp only [Int.cast_natCast, abs_of_nonneg (show (0 : ℝ) ≤ (n : ℝ) by positivity), sub_eq_add_neg,
        Real.exp_add, neg_div]
    · refine (hgeom.mul_left (Real.exp 1)).congr fun n => ?_
      simp only [Int.cast_neg, Int.cast_natCast, abs_neg,
        abs_of_nonneg (show (0 : ℝ) ≤ (n : ℝ) by positivity), sub_eq_add_neg, Real.exp_add, neg_div]
  refine hint.of_nonneg_of_le gaussianCellMajorant_nonneg fun j => ?_
  apply Real.exp_le_exp.mpr
  change -(max 0 (|(j : ℝ)| - 1)) ^ 2 / 2 ≤ 1 - |(j : ℝ)| / 2
  by_cases hj : |(j : ℝ)| ≤ 2
  · nlinarith [sq_nonneg (max 0 (|(j : ℝ)| - 1))]
  · have hnonneg : 0 ≤ |(j : ℝ)| - 1 := by linarith
    rw [max_eq_right hnonneg]
    nlinarith [sq_nonneg (|(j : ℝ)| - 2)]

theorem gaussianCellMajorant_tsum_nonneg : 0 ≤ ∑' j : ℤ, gaussianCellMajorant j :=
  tsum_nonneg gaussianCellMajorant_nonneg

theorem gaussian_le_cellMajorant (t z : ℝ) :
    Real.exp (-(t - z) ^ 2 / 2) ≤ gaussianCellMajorant (⌊z⌋ - ⌊t⌋) := by
  let dt := Int.fract t
  let dz := Int.fract z
  have hdt : 0 ≤ dt ∧ dt < 1 := ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  have hdz : 0 ≤ dz ∧ dz < 1 := ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  have hdiff : |dt - dz| ≤ 1 := abs_le.mpr ⟨by linarith [hdt.1, hdz.2],
    by linarith [hdt.2, hdz.1]⟩
  have habs : |((⌊z⌋ - ⌊t⌋ : ℤ) : ℝ)| ≤ |t - z| + 1 := by
    have heq : (((⌊z⌋ - ⌊t⌋ : ℤ) : ℝ)) = -(t - z) + (dt - dz) := by
      simp only [dt, dz, Int.fract, Int.cast_sub]
      ring
    rw [heq]
    have h := abs_add_le (-(t - z)) (dt - dz)
    rw [abs_neg] at h
    linarith
  have hmax : max 0 (|((⌊z⌋ - ⌊t⌋ : ℤ) : ℝ)| - 1) ≤ |t - z| :=
    max_le (abs_nonneg _) (by linarith)
  have hsquare := pow_le_pow_left₀ (le_max_left 0 _) hmax 2
  rw [sq_abs] at hsquare
  exact Real.exp_le_exp.mpr (by linarith)

theorem summable_gaussian_lattice (L : ℕ) (hL : L ≠ 0) (t z : ℝ) :
    Summable (fun n : ℤ => Real.exp (-(t - (z + (n : ℝ) * (L : ℝ))) ^ 2 / 2)) := by
  let cell (n : ℤ) := ⌊z⌋ + n * (L : ℤ) - ⌊t⌋
  have hcell : Function.Injective cell := by
    intro a b hab
    have heq : a * (L : ℤ) = b * (L : ℤ) := by
      dsimp [cell] at hab
      omega
    exact mul_right_cancel₀ (by exact_mod_cast hL) heq
  refine (summable_gaussianCellMajorant.comp_injective hcell).of_nonneg_of_le
    (fun n => (Real.exp_pos _).le) fun n => ?_
  have hf : ⌊z + (n : ℝ) * (L : ℝ)⌋ = ⌊z⌋ + n * (L : ℤ) := by
    rw [← Int.cast_natCast, ← Int.cast_mul, Int.floor_add_intCast]
  simpa only [Function.comp_apply, cell, ← hf] using
    gaussian_le_cellMajorant t (z + (n : ℝ) * (L : ℝ))

set_option maxHeartbeats 1600000 in
/-- Pointwise bound for a wrapped Gaussian mixture in terms of its input masses in
the unit cells modulo its integral period. Centers at the period count in cell zero. -/
theorem gaussian_sum_bound_of_cell_mass {ι : Type*} [Fintype ι]
    (L : ℕ) (hL : L ≠ 0) (z w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (C : ℝ)
    (hcell : ∀ r : Fin L,
      (∑ i, if ⌊z i⌋ % (L : ℤ) = ((r : ℕ) : ℤ) then w i else 0) ≤ C) (t : ℝ) :
    (∑ i, w i * (∑' n : ℤ, Real.exp (-(t - (z i + (n : ℝ) * (L : ℝ))) ^ 2 / 2))) ≤
      C * (∑' j : ℤ, gaussianCellMajorant j) := by
  classical
  let : NeZero L := ⟨hL⟩
  let q (i : ι) := ((Int.divModEquiv L) ⌊z i⌋).1
  let r (i : ι) := ((Int.divModEquiv L) ⌊z i⌋).2
  have hdecomp (i : ι) : q i * (L : ℤ) + ((r i : ℕ) : ℤ) = ⌊z i⌋ := by
    simpa only [q, r, ← Int.divModEquiv_symm_apply] using
      (Int.divModEquiv L).symm_apply_apply ⌊z i⌋
  have hresidue (i : ι) : ⌊z i⌋ % (L : ℤ) = ((r i : ℕ) : ℤ) := by
    rw [← hdecomp i, add_comm, Int.add_mul_emod_self_right]
    exact Int.emod_eq_of_lt (by positivity) (by exact_mod_cast (r i).isLt)
  let e : Fin L × ℤ ≃ ℤ :=
    ((Equiv.prodComm (Fin L) ℤ).trans (Int.divModEquiv L).symm).trans (Equiv.subRight ⌊t⌋)
  let part (s : Fin L) (n : ℤ) := gaussianCellMajorant (e (s, n))
  have he (s : Fin L) (n : ℤ) : e (s, n) = n * (L : ℤ) + ((s : ℕ) : ℤ) - ⌊t⌋ := by
    simp [e, Int.divModEquiv_symm_apply]
  have hsprod : Summable (fun p : Fin L × ℤ => part p.1 p.2) :=
    e.summable_iff.mpr summable_gaussianCellMajorant
  have hspart (s : Fin L) : Summable (part s) :=
    hsprod.comp_injective (i := fun n => (s, n)) fun _ _ h => congrArg Prod.snd h
  have htotal : (∑ s : Fin L, ∑' n : ℤ, part s n) = ∑' j : ℤ, gaussianCellMajorant j := by
    calc
      _ = ∑' s : Fin L, ∑' n : ℤ, part s n := (tsum_fintype _).symm
      _ = ∑' p : Fin L × ℤ, part p.1 p.2 := (hsprod.tsum_prod' hspart).symm
      _ = _ := e.tsum_eq gaussianCellMajorant
  have hpos (s : Fin L) : 0 ≤ ∑' n : ℤ, part s n :=
    tsum_nonneg fun n => gaussianCellMajorant_nonneg _
  have hpoint (i : ι) (n : ℤ) :
      Real.exp (-(t - (z i + (n : ℝ) * (L : ℝ))) ^ 2 / 2) ≤ part (r i) (n + q i) := by
    have hf : ⌊z i + (n : ℝ) * (L : ℝ)⌋ = ⌊z i⌋ + n * (L : ℤ) := by
      rw [← Int.cast_natCast, ← Int.cast_mul, Int.floor_add_intCast]
    unfold part
    rw [he, add_mul, add_assoc, hdecomp i, add_comm (n * (L : ℤ)), ← hf]
    exact gaussian_le_cellMajorant t _
  have hinner (i : ι) :
      (∑' n : ℤ, Real.exp (-(t - (z i + (n : ℝ) * (L : ℝ))) ^ 2 / 2)) ≤
        ∑' n : ℤ, part (r i) n := by
    let ei := Equiv.addRight (q i)
    have hs := ei.summable_iff.mpr (hspart (r i))
    have hs' := summable_gaussian_lattice L hL t (z i)
    exact (hs'.tsum_le_tsum (hpoint i) hs).trans_eq (ei.tsum_eq (part (r i)))
  calc
    _ ≤ ∑ i, w i * ∑' n : ℤ, part (r i) n :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hinner i) (hw i)
    _ = ∑ s : Fin L, (∑ i, if r i = s then w i else 0) * ∑' n : ℤ, part s n := by
      simp only [Finset.sum_mul, ite_mul, zero_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp
    _ ≤ ∑ s : Fin L, C * ∑' n : ℤ, part s n := by
      refine Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_right ?_ (hpos s)
      simpa only [hresidue, Int.natCast_inj, Fin.val_inj] using hcell s
    _ = _ := by rw [← Finset.mul_sum, htotal]

/-- A modular unit cell in the closed peak interval contains at most two ordinary
unit cells. The extra contribution can occur at the right endpoint only. -/
theorem modular_cell_mass_le_twice {ι : Type*} [Fintype ι]
    (L : ℕ) (z w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hz : ∀ i, 0 ≤ z i ∧ z i ≤ (L : ℝ)) (C : ℝ)
    (hcell : ∀ j : ℤ, (∑ i, if ⌊z i⌋ = j then w i else 0) ≤ C) (r : Fin L) :
    (∑ i, if ⌊z i⌋ % (L : ℤ) = ((r : ℕ) : ℤ) then w i else 0) ≤ 2 * C := by
  classical
  have hfloor (i : ι) : 0 ≤ ⌊z i⌋ ∧ ⌊z i⌋ ≤ (L : ℤ) := by
    constructor
    · exact Int.le_floor.mpr (by simpa using (hz i).1)
    · exact (Int.floor_mono (hz i).2).trans (by simp)
  calc
    _ ≤ ∑ i, ((if ⌊z i⌋ = ((r : ℕ) : ℤ) then w i else 0) +
        (if ⌊z i⌋ = (L : ℤ) then w i else 0)) := by
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases hmod : ⌊z i⌋ % (L : ℤ) = ((r : ℕ) : ℤ)
      · rw [if_pos hmod]
        by_cases hlast : ⌊z i⌋ = (L : ℤ)
        · rw [if_pos hlast]
          have hhead : 0 ≤ (if ⌊z i⌋ = ((r : ℕ) : ℤ) then w i else 0) := by
            split <;> first | exact hw i | exact le_rfl
          linarith
        · have hlt : ⌊z i⌋ < (L : ℤ) := lt_of_le_of_ne (hfloor i).2 hlast
          have heq : ⌊z i⌋ = ((r : ℕ) : ℤ) :=
            (Int.emod_eq_of_lt (hfloor i).1 hlt).symm.trans hmod
          rw [if_pos heq, if_neg hlast, add_zero]
      · rw [if_neg hmod]
        exact add_nonneg (by split <;> first | exact hw i | exact le_rfl)
          (by split <;> first | exact hw i | exact le_rfl)
    _ ≤ C + C := by
      rw [Finset.sum_add_distrib]
      exact add_le_add (hcell _) (hcell _)
    _ = _ := by ring

end PoissonCapacityLemmas
end

section
/-! Finite Fourier obstruction for a positive atomic probability on the circle.
The proof uses the nonnegative Fejér kernel in its squared geometric-sum form. -/

open scoped BigOperators ComplexConjugate
open Finset

namespace PoissonCapacityLemmas

noncomputable def atomicMode {k : ℕ} (z : Fin k → ℂ) (w : Fin k → ℝ) (d : ℕ) : ℂ :=
  ∑ i, (w i : ℂ) * z i ^ d

private noncomputable def crossMode {k : ℕ} (z : Fin k → ℂ) (w : Fin k → ℝ)
    (r s : ℕ) : ℂ :=
  ∑ i, (w i : ℂ) * ((z i)^r * conj ((z i)^s))

private theorem conj_crossMode {k : ℕ} (z : Fin k → ℂ) (w : Fin k → ℝ) (r s : ℕ) :
    conj (crossMode z w r s) = crossMode z w s r := by
  simp only [crossMode, map_sum, map_mul, Complex.conj_ofReal, Complex.conj_conj]
  exact sum_congr rfl fun _ _ => by ring

private theorem crossMode_eq_atomicMode {k : ℕ} (z : Fin k → ℂ) (w : Fin k → ℝ)
    (hz : ∀ i, ‖z i‖ = 1) {r s : ℕ} (hs : s ≤ r) :
    crossMode z w r s = atomicMode z w (r - s) := by
  refine sum_congr rfl fun i _ => congrArg ((w i : ℂ) * ·) ?_
  have hunit : z i ^ s * conj (z i ^ s) = 1 := by
    rw [Complex.mul_conj', norm_pow, hz, one_pow]
    simp
  calc
    z i ^ r * conj (z i ^ s) = z i ^ ((r - s) + s) * conj (z i ^ s) := by
      rw [Nat.sub_add_cancel hs]
    _ = z i ^ (r - s) := by rw [pow_add, mul_assoc, hunit, mul_one]

private theorem atomicMode_zero {k : ℕ} (z : Fin k → ℂ) (w : Fin k → ℝ)
    (hw : ∑ i, w i = 1) : atomicMode z w 0 = 1 := by
  simp only [atomicMode, pow_zero, mul_one, ← Complex.ofReal_sum, hw, Complex.ofReal_one]

private theorem weighted_mul_conj {k : ℕ} (w : Fin k → ℝ) (v : Fin k → ℂ) :
    (∑ i, (w i : ℂ) * v i) * conj (∑ i, (w i : ℂ) * v i) =
      ∑ i, ∑ j, ((w i : ℂ) * (w j : ℂ)) * (v i * conj (v j)) := by
  rw [map_sum, sum_mul]
  simp only [mul_sum, map_mul, Complex.conj_ofReal]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

private theorem fejer_energy_identity {k : ℕ} (z : Fin k → ℂ) (w : Fin k → ℝ) (n : ℕ) :
    ∑ r ∈ range n, ∑ s ∈ range n, ‖crossMode z w r s‖ ^ 2 =
      ∑ i, ∑ j, w i * w j * ‖∑ r ∈ range n, z i ^ r * conj (z j ^ r)‖ ^ 2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow, ← Complex.mul_conj']
  simp_rw [crossMode, weighted_mul_conj]
  let a : ℕ → ℕ → Fin k → Fin k → ℂ := fun r s i j =>
    ((w i : ℂ) * (w j : ℂ)) * ((z i ^ r * conj (z i ^ s)) * conj (z j ^ r * conj (z j ^ s)))
  change (∑ r ∈ range n, ∑ s ∈ range n, ∑ i, ∑ j, a r s i j) = _
  calc
    _ = ∑ p ∈ (range n) ×ˢ (range n), ∑ q : Fin k × Fin k, a p.1 p.2 q.1 q.2 := by
      simp only [← univ_product_univ, sum_product]
    _ = ∑ q : Fin k × Fin k, ∑ p ∈ (range n) ×ˢ (range n), a p.1 p.2 q.1 q.2 := sum_comm
    _ = _ := by
      simp only [← univ_product_univ, sum_product]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      rw [map_sum, sum_mul, mul_sum]
      apply sum_congr rfl
      intro r _
      rw [mul_sum, mul_sum]
      exact sum_congr rfl fun s _ => by
        simp only [a, map_mul, Complex.conj_conj]
        ring

private theorem fejer_energy_lower {k : ℕ} (z : Fin k → ℂ) (w : Fin k → ℝ)
    (hz : ∀ i, ‖z i‖ = 1) (hw : ∀ i, 0 ≤ w i) (n : ℕ) :
    (n : ℝ) ^ 2 * (∑ i, w i ^ 2) ≤
      ∑ r ∈ range n, ∑ s ∈ range n, ‖crossMode z w r s‖ ^ 2 := by
  rw [fejer_energy_identity, mul_sum]
  apply sum_le_sum
  intro i _
  have hunit (r : ℕ) : z i ^ r * conj (z i ^ r) = 1 := by
    rw [Complex.mul_conj', norm_pow, hz, one_pow]
    simp
  have hn : (∑ r ∈ range n, z i ^ r * conj (z i ^ r)) = (n : ℂ) := by
    simp_rw [hunit]
    simp
  calc
    _ = w i * w i * ‖∑ r ∈ range n, z i ^ r * conj (z i ^ r)‖ ^ 2 := by
      rw [hn, Complex.norm_natCast]
      ring
    _ ≤ _ := single_le_sum (a := i)
      (f := fun j => w i * w j * ‖∑ r ∈ range n, z i ^ r * conj (z j ^ r)‖ ^ 2)
      (fun j _ => mul_nonneg (mul_nonneg (hw i) (hw j)) (sq_nonneg _)) (mem_univ i)

private theorem fejer_energy_succ {k : ℕ} (z : Fin k → ℂ) (w : Fin k → ℝ)
    (hz : ∀ i, ‖z i‖ = 1) (hw : ∑ i, w i = 1) (n : ℕ) :
    (∑ r ∈ range (n + 1), ∑ s ∈ range (n + 1), ‖crossMode z w r s‖ ^ 2) =
      (∑ r ∈ range n, ∑ s ∈ range n, ‖crossMode z w r s‖ ^ 2) + 1 +
        2 * (∑ j ∈ range n, ‖atomicMode z w (j + 1)‖ ^ 2) := by
  have hdiag : ‖crossMode z w n n‖ ^ 2 = 1 := by
    rw [crossMode_eq_atomicMode z w hz le_rfl, Nat.sub_self, atomicMode_zero z w hw, norm_one, one_pow]
  have hrow : (∑ s ∈ range n, ‖crossMode z w n s‖ ^ 2) =
      ∑ j ∈ range n, ‖atomicMode z w (j + 1)‖ ^ 2 := by
    rw [← sum_range_reflect (fun j => ‖atomicMode z w (j + 1)‖ ^ 2)]
    apply sum_congr rfl
    intro j hj
    have hj' : j < n := mem_range.mp hj
    rw [crossMode_eq_atomicMode z w hz hj'.le]
    congr 3
    omega
  have hcol : (∑ r ∈ range n, ‖crossMode z w r n‖ ^ 2) =
      ∑ j ∈ range n, ‖atomicMode z w (j + 1)‖ ^ 2 := by
    rw [← hrow]
    exact sum_congr rfl fun r _ => by rw [← conj_crossMode z w n r, Complex.norm_conj]
  rw [sum_range_succ]
  simp_rw [sum_range_succ (fun s => ‖crossMode z w _ s‖ ^ 2) n]
  rw [sum_add_distrib, hrow, hcol, hdiag]
  ring

private theorem fejer_energy_upper {k : ℕ} (z : Fin k → ℂ) (w : Fin k → ℝ)
    (hz : ∀ i, ‖z i‖ = 1) (hw : ∑ i, w i = 1) (n : ℕ) :
    (∑ r ∈ range n, ∑ s ∈ range n, ‖crossMode z w r s‖ ^ 2) ≤
      (n : ℝ) * (1 + 2 * (∑ j ∈ range n, ‖atomicMode z w (j + 1)‖ ^ 2)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [fejer_energy_succ z w hz hw, Nat.cast_succ]
    refine le_trans (add_le_add (add_le_add ih le_rfl) le_rfl) ?_
    rw [sum_range_succ]
    have h : 0 ≤ (n : ℝ) + 1 := by positivity
    nlinarith [mul_nonneg h (sq_nonneg ‖atomicMode z w (n + 1)‖)]

/-- A positive probability with at most `k` atoms has at least one unit of
Fourier energy in the modes `1, …, 3k`. Repeated atoms and zero weights are allowed. -/
theorem atomicMode_energy_lower {k : ℕ} (z : Fin k → ℂ) (w : Fin k → ℝ)
    (hz : ∀ i, ‖z i‖ = 1) (hw : ∀ i, 0 ≤ w i) (hw₁ : ∑ i, w i = 1) :
    1 ≤ ∑ j ∈ range (3 * k), ‖atomicMode z w (j + 1)‖ ^ 2 := by
  have hk : 0 < k := by
    by_contra! h
    have : k = 0 := by omega
    subst k
    simp at hw₁
  let n := 3 * k
  have hnp : (0 : ℝ) < (n : ℝ) := by dsimp [n]; positivity
  have hweight : 1 ≤ (k : ℝ) * ∑ i, w i ^ 2 := by
    have := sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin k)) (fun _ => (1 : ℝ)) w
    simpa [hw₁] using this
  have hmul : (n : ℝ) ^ 2 = (3 * (n : ℝ)) * (k : ℝ) := by
    dsimp [n]
    push_cast
    ring
  have hlow : 3 * (n : ℝ) ≤ (n : ℝ) ^ 2 * ∑ i, w i ^ 2 := by
    rw [hmul, mul_assoc]
    exact le_mul_of_one_le_right (by positivity) hweight
  have h := hlow.trans ((fejer_energy_lower z w hz hw n).trans (fejer_energy_upper z w hz hw₁ n))
  have h' := le_of_mul_le_mul_left
    (show (n : ℝ) * 3 ≤ _ by simpa only [mul_comm (n : ℝ) 3] using h) hnp
  dsimp [n] at h'
  linarith

/-- Damping by factors bounded below preserves a positive fraction of the finite energy. -/
theorem damped_atomicMode_energy_lower {k : ℕ} (z : Fin k → ℂ) (w : Fin k → ℝ)
    (hz : ∀ i, ‖z i‖ = 1) (hw : ∀ i, 0 ≤ w i) (hw₁ : ∑ i, w i = 1)
    (b : ℕ → ℝ) (c : ℝ) (hc : 0 ≤ c) (hb : ∀ j < 3 * k, c ≤ b (j + 1)) :
    c ^ 2 ≤ ∑ j ∈ range (3 * k), ‖(b (j + 1) : ℂ) * atomicMode z w (j + 1)‖ ^ 2 := by
  calc
    c ^ 2 ≤ c ^ 2 * (∑ j ∈ range (3 * k), ‖atomicMode z w (j + 1)‖ ^ 2) :=
      le_mul_of_one_le_right (sq_nonneg _) (atomicMode_energy_lower z w hz hw hw₁)
    _ ≤ _ := by
      rw [mul_sum]
      refine sum_le_sum fun j hj => ?_
      have hcb := hb j (mem_range.mp hj)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hc.trans hcb), mul_pow]
      exact mul_le_mul_of_nonneg_right (by gcongr) (sq_nonneg _)

/-- For a Gaussian damping factor, the lower bound depends only on the weight of the
quadratic exponent and on the ratio bound `k ≤ B * L`. -/
theorem gaussian_atomicMode_energy_lower {k : ℕ} (z : Fin k → ℂ) (w : Fin k → ℝ)
    (hz : ∀ i, ‖z i‖ = 1) (hw : ∀ i, 0 ≤ w i) (hw₁ : ∑ i, w i = 1)
    (a B L : ℝ) (ha : 0 ≤ a) (hL : 0 < L) (hk : (k : ℝ) ≤ B * L) :
    Real.exp (-a * (3 * B) ^ 2) ^ 2 ≤
      ∑ j ∈ range (3 * k),
        ‖(Real.exp (-a * (((j + 1 : ℕ) : ℝ) / L) ^ 2) : ℂ) * atomicMode z w (j + 1)‖ ^ 2 := by
  refine damped_atomicMode_energy_lower z w hz hw hw₁
    (fun d => Real.exp (-a * ((d : ℝ) / L) ^ 2)) _ (Real.exp_pos _).le ?_
  intro j hj
  have hj' : (((j + 1 : ℕ) : ℝ) / L) ≤ 3 * B := by
    apply (div_le_iff₀ hL).2
    have hjcast : ((j + 1 : ℕ) : ℝ) ≤ (3 : ℝ) * (k : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt hj
    calc
      _ ≤ 3 * (k : ℝ) := hjcast
      _ ≤ (3 * B) * L := by nlinarith
  apply Real.exp_le_exp.mpr
  have hq : 0 ≤ (((j + 1 : ℕ) : ℝ) / L) := by positivity
  have hq₂ : ((((j + 1 : ℕ) : ℝ) / L) ^ 2) ≤ (3 * B) ^ 2 := by gcongr
  exact mul_le_mul_of_nonpos_left hq₂ (neg_nonpos.mpr ha)

end PoissonCapacityLemmas
end

section
open Complex MeasureTheory TopologicalSpace Filter Asymptotics
open scoped BigOperators FourierTransform Real Topology

namespace PoissonCapacityLemmas

/-- Finite Bessel inequality for positive integer frequencies, with the mean removed. -/
theorem sum_pos_fourierCoeff_sq_le (f : C(UnitAddCircle, ℂ)) (N : ℕ) :
    (∑ j ∈ Finset.range N, ‖fourierCoeff f (j + 1 : ℕ)‖ ^ 2) ≤
      ∫ u : UnitAddCircle, ‖f u - 1‖ ^ 2 ∂AddCircle.haarAddCircle := by
  let g : C(UnitAddCircle, ℂ) := f - 1
  let G := ContinuousMap.toLp (E := ℂ) 2 AddCircle.haarAddCircle ℂ g
  have hsum := hasSum_sq_fourierCoeff G
  have hcoeff (j : ℕ) :
      fourierCoeff G (j + 1 : ℕ) = fourierCoeff f (j + 1 : ℕ) := by
    have h₁ : Integrable (g : UnitAddCircle → ℂ) AddCircle.haarAddCircle :=
      g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have h₂ : Integrable (fun _ : UnitAddCircle => (1 : ℂ)) AddCircle.haarAddCircle :=
      integrable_const _
    have hadd := congrFun (fourierCoeff.add h₁ h₂) ((j + 1 : ℕ) : ℤ)
    have hzero : fourierCoeff (fun _ : UnitAddCircle => (1 : ℂ)) (j + 1 : ℕ) = 0 := by
      rw [show (fun _ : UnitAddCircle => (1 : ℂ)) = ⇑(fourier (T := (1 : ℝ)) 0) by funext u; exact fourier_zero.symm, congrFun (fourierCoeff_fourier (T := (1 : ℝ)) 0) _]
      exact Pi.single_eq_of_ne (by exact_mod_cast (Nat.succ_ne_zero j)) _
    change fourierCoeff (ContinuousMap.toLp (E := ℂ) 2 AddCircle.haarAddCircle ℂ g) _ = _
    rw [fourierCoeff_toLp]
    change fourierCoeff ((g : UnitAddCircle → ℂ) + fun _ => (1 : ℂ)) _ = _ at hadd
    have hg : (⇑g + fun _ : UnitAddCircle => (1 : ℂ)) = ⇑f := by
      ext u
      simp [g]
    rw [hg, Pi.add_apply, hzero, add_zero] at hadd
    exact hadd.symm
  let idx : ℕ ↪ ℤ := ⟨fun j => (j + 1 : ℕ), by
    intro a b h
    exact Nat.succ.inj (Int.ofNat_inj.mp h)⟩
  calc
    _ = ∑ j ∈ (Finset.range N).map idx, ‖fourierCoeff G j‖ ^ 2 := by
      rw [Finset.sum_map]
      simp_rw [show ∀ j, idx j = ((j + 1 : ℕ) : ℤ) from fun _ => rfl, hcoeff]
    _ ≤ ∫ u : UnitAddCircle, ‖G u‖ ^ 2 ∂AddCircle.haarAddCircle := by
      rw [← hsum.tsum_eq]
      exact hsum.summable.sum_le_tsum _ (fun j _ => sq_nonneg _)
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [ContinuousMap.coeFn_toLp (E := ℂ) (p := 2) (𝕜 := ℂ) AddCircle.haarAddCircle g]
        with u hu
      change ‖((ContinuousMap.toLp (E := ℂ) 2 AddCircle.haarAddCircle ℂ g) u)‖ ^ 2 = _
      rw [hu]
      simp [g]

/-- Gaussian density at physical scale `L`, expressed in unit-circle coordinates. -/
noncomputable def scaledGaussian (L z : ℝ) : C(ℝ, ℂ) :=
  ⟨fun x => (↑(L / Real.sqrt (2 * Real.pi)) : ℂ) *
    Complex.exp (↑(-((L * x - z) ^ 2) / 2 : ℝ) : ℂ), by fun_prop⟩

private theorem fourier_scaledGaussian_zero {L : ℝ} (hL : 0 < L) (ξ : ℝ) :
    𝓕 (scaledGaussian L 0 : ℝ → ℂ) ξ =
      (Real.exp (-2 * Real.pi ^ 2 * (ξ / L) ^ 2) : ℂ) := by
  let b : ℝ := L ^ 2 / (2 * Real.pi)
  have hb : 0 < b := by dsimp [b]; positivity
  have hbC : 0 < (b : ℂ).re := by simpa using hb
  let f : ℝ → ℂ := fun x => Complex.exp (-Real.pi * (b : ℂ) * (x : ℂ) ^ 2)
  have hrepr : (scaledGaussian L 0 : ℝ → ℂ) =
      (↑(L / Real.sqrt (2 * Real.pi)) : ℂ) • f := by
    ext x
    simp only [scaledGaussian, ContinuousMap.coe_mk, sub_zero, Pi.smul_apply,
      smul_eq_mul, f]
    congr 2
    push_cast
    dsimp [b]
    push_cast
    field_simp [Real.pi_ne_zero]
  have htransform : ∀ g : ℝ → ℂ,
      (𝓕 g) = Fourier.fourierIntegral Real.fourierChar volume g := by
    intro g
    ext x
    rw [Real.fourier_real_eq, Fourier.fourierIntegral_def]
  rw [hrepr, htransform, Fourier.fourierIntegral_const_smul, ← htransform, fourier_gaussian_pi hbC]
  change (↑(L / Real.sqrt (2 * Real.pi)) : ℂ) *
      (1 / (b : ℂ) ^ (1 / 2 : ℂ) *
        Complex.exp (-Real.pi / (b : ℂ) * (ξ : ℂ) ^ 2)) = _
  have hpow : (b : ℂ) ^ (1 / 2 : ℂ) = (↑(L / Real.sqrt (2 * Real.pi)) : ℂ) := by
    have hr : b ^ (1 / 2 : ℝ) = L / Real.sqrt (2 * Real.pi) := by
      rw [← Real.sqrt_eq_rpow]
      dsimp [b]
      rw [Real.sqrt_div (sq_nonneg L), Real.sqrt_sq hL.le]
    simpa only [Complex.ofReal_cpow hb.le, Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_ofNat] using congrArg ((↑) : ℝ → ℂ) hr
  have hnorm : (↑(L / Real.sqrt (2 * Real.pi)) : ℂ) ≠ 0 := by
    exact Complex.ofReal_ne_zero.mpr (by positivity)
  rw [hpow, ← mul_assoc, one_div, mul_inv_cancel₀ hnorm, one_mul, Complex.ofReal_exp]
  congr 1
  push_cast
  dsimp [b]
  push_cast
  field_simp [hL.ne', Real.pi_ne_zero]

/-- Fourier transform of the translated Gaussian density in unit coordinates. -/
theorem fourier_scaledGaussian {L : ℝ} (hL : 0 < L) (z ξ : ℝ) :
    𝓕 (scaledGaussian L z : ℝ → ℂ) ξ =
      (Real.exp (-2 * Real.pi ^ 2 * (ξ / L) ^ 2) : ℂ) *
        Complex.exp (↑(-2 * Real.pi * (z / L) * ξ) * Complex.I) := by
  have hrepr : (scaledGaussian L z : ℝ → ℂ) =
      (scaledGaussian L 0 : ℝ → ℂ) ∘ (fun x : ℝ => x + -(z / L)) := by
    ext x
    simp only [scaledGaussian, ContinuousMap.coe_mk, Function.comp_apply, sub_zero]
    congr 4
    field_simp [hL.ne']
    ring
  have htransform (g : ℝ → ℂ) :
      (𝓕 g) = Fourier.fourierIntegral Real.fourierChar volume g := by
    ext x
    rw [Real.fourier_real_eq, Fourier.fourierIntegral_def]
  rw [hrepr, htransform, Fourier.fourierIntegral_comp_add_right, ← htransform]
  simp only [Real.fourierChar_apply, Circle.smul_def, smul_eq_mul]
  rw [fourier_scaledGaussian_zero hL, mul_comm (Complex.exp _)]
  congr 2
  push_cast
  ring

private theorem scaledGaussian_summable_restrict {L : ℝ} (hL : 0 < L) (z : ℝ)
    (K : Compacts ℝ) :
    Summable (fun n : ℤ => ‖((scaledGaussian L z).comp (ContinuousMap.addRight n)).restrict K‖) := by
  let a : ℂ := ↑(-L ^ 2 / 2 : ℝ)
  let b : ℂ := ↑(L * z : ℝ)
  let d : ℂ := ↑(-z ^ 2 / 2 : ℝ)
  have ha : a.re < 0 := by
    dsimp [a]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos (sq_pos_of_pos hL)) (by norm_num)
  have hform : (scaledGaussian L z : ℝ → ℂ) =
      fun x : ℝ => ((↑(L / Real.sqrt (2 * Real.pi)) : ℂ) * Complex.exp d) *
        Complex.exp (a * (x : ℂ) ^ 2 + b * (x : ℂ)) := by
    ext x
    simp only [scaledGaussian, ContinuousMap.coe_mk, mul_assoc, ← Complex.exp_add]
    congr 2
    dsimp [a, b, d]
    push_cast
    ring
  have hdecay : Asymptotics.IsBigO (cocompact ℝ) (scaledGaussian L z : ℝ → ℂ)
      (fun x : ℝ => |x| ^ (- (2 : ℝ))) := by
    rw [hform]
    exact (cexp_neg_quadratic_isLittleO_abs_rpow_cocompact ha b (-2)).isBigO.const_mul_left _
  have h := isBigO_norm_restrict_cocompact (scaledGaussian L z) (by norm_num : 0 < (2 : ℝ))
    hdecay K
  exact summable_of_isBigO (Real.summable_abs_int_rpow (by norm_num : 1 < (2 : ℝ)))
    (h.comp_tendsto Int.tendsto_coe_cofinite)

theorem scaledGaussian_lattice_summable {L : ℝ} (hL : 0 < L) (z u : ℝ) :
    Summable (fun n : ℤ => scaledGaussian L z (u + n)) := by
  have hS := ContinuousMap.summable_of_locally_summable_norm
    (scaledGaussian_summable_restrict hL z)
  exact (ContinuousMap.hasSum_apply hS.hasSum u).summable

/-- Wrapped Gaussian density relative to uniform measure in unit-circle coordinates. -/
noncomputable def wrappedGaussian (L z : ℝ) : C(UnitAddCircle, ℂ) :=
  ⟨((scaledGaussian L z).periodic_tsum_comp_add_zsmul 1).lift,
    continuous_coinduced_dom.mpr (map_continuous _)⟩

theorem wrappedGaussian_eq_tsum {L : ℝ} (hL : 0 < L) (z u : ℝ) :
    wrappedGaussian L z (u : UnitAddCircle) =
      ∑' n : ℤ, scaledGaussian L z (u + n) := by
  have hS := ContinuousMap.summable_of_locally_summable_norm
    (scaledGaussian_summable_restrict hL z)
  change (((scaledGaussian L z).periodic_tsum_comp_add_zsmul 1).lift) (u : UnitAddCircle) = _
  rw [Function.Periodic.lift_coe]
  simpa only [zsmul_one, ContinuousMap.comp_apply, ContinuousMap.coe_addRight]
    using (ContinuousMap.tsum_apply hS u).symm

theorem wrappedGaussian_apply {L : ℝ} (hL : 0 < L) (z u : ℝ) :
    wrappedGaussian L z (u : UnitAddCircle) =
      ↑((L / Real.sqrt (2 * Real.pi)) *
        ∑' n : ℤ, Real.exp (-((L * u - (z + (n : ℝ) * L)) ^ 2) / 2)) := by
  let f : ℤ → ℝ := fun n => Real.exp (-((L * u - (z + (n : ℝ) * L)) ^ 2) / 2)
  let c : ℝ := L / Real.sqrt (2 * Real.pi)
  have hpoint (n : ℤ) : scaledGaussian L z (u + n) = (↑(c * f (-n)) : ℂ) := by
    change (c : ℂ) * Complex.exp ↑(-((L * (u + (n : ℝ)) - z) ^ 2) / 2 : ℝ) = _
    rw [Complex.ofReal_mul]
    dsimp [f]
    rw [Complex.ofReal_exp, Int.cast_neg]
    congr 4
    ring
  rw [wrappedGaussian_eq_tsum hL]
  simp_rw [hpoint]
  rw [← Complex.ofReal_tsum, tsum_mul_left]
  exact congrArg (fun a : ℝ => (↑(c * a) : ℂ)) ((Equiv.neg ℤ).tsum_eq f)

/-- Fourier coefficients of a wrapped Gaussian with a center in physical coordinates. -/
theorem fourierCoeff_wrappedGaussian {L : ℝ} (hL : 0 < L) (z : ℝ) (j : ℤ) :
    fourierCoeff (wrappedGaussian L z : UnitAddCircle → ℂ) j =
      (Real.exp (-2 * Real.pi ^ 2 * ((j : ℝ) / L) ^ 2) : ℂ) *
        Complex.exp (↑(-2 * Real.pi * (z / L) * (j : ℝ)) * Complex.I) := by
  change fourierCoeff (((scaledGaussian L z).periodic_tsum_comp_add_zsmul 1).lift) j = _
  rw [Real.fourierCoeff_tsum_comp_add (scaledGaussian_summable_restrict hL z),
    fourier_scaledGaussian hL]

/-- The relative density of the wrapped Gaussian mixture on the unit circle. -/
noncomputable def wrappedGaussianMixture {k : ℕ} (L : ℝ) (z w : Fin k → ℝ) :
    C(UnitAddCircle, ℂ) :=
  ∑ i, (w i : ℂ) • wrappedGaussian L (z i)

theorem wrappedGaussianMixture_apply {k : ℕ} {L : ℝ} (hL : 0 < L)
    (z w : Fin k → ℝ) (u : ℝ) :
    wrappedGaussianMixture L z w (u : UnitAddCircle) =
      ↑((L / Real.sqrt (2 * Real.pi)) *
        ∑ i, w i * ∑' n : ℤ, Real.exp (-((L * u - (z i + (n : ℝ) * L)) ^ 2) / 2)) := by
  simp only [wrappedGaussianMixture, ContinuousMap.sum_apply, ContinuousMap.smul_apply,
    smul_eq_mul, wrappedGaussian_apply hL, Complex.ofReal_mul, Complex.ofReal_sum,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- The mixture coefficients factor into Gaussian damping and atomic circle modes. -/
theorem fourierCoeff_wrappedGaussianMixture {k : ℕ} {L : ℝ} (hL : 0 < L)
    (z w : Fin k → ℝ) (j : ℕ) :
    fourierCoeff (wrappedGaussianMixture L z w : UnitAddCircle → ℂ) (j : ℤ) =
      (Real.exp (-2 * Real.pi ^ 2 * ((j : ℝ) / L) ^ 2) : ℂ) *
        ∑ i, (w i : ℂ) * (Complex.exp (↑(-2 * Real.pi * (z i / L)) * Complex.I)) ^ j := by
  let f (i : Fin k) : UnitAddCircle → ℂ := fun u => (w i : ℂ) * wrappedGaussian L (z i) u
  have hform : (wrappedGaussianMixture L z w : UnitAddCircle → ℂ) = ∑ i, f i := by
    ext u
    simp only [wrappedGaussianMixture, ContinuousMap.sum_apply, ContinuousMap.smul_apply,
      smul_eq_mul, Finset.sum_apply, f]
  have hf (i : Fin k) : Integrable (f i) AddCircle.haarAddCircle := by
    apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
    exact continuous_const.mul (wrappedGaussian _ _).continuous
  rw [hform, fourierCoeff.sum _ _ (fun i _ => hf i), Finset.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  dsimp [f]
  rw [fourierCoeff.const_mul, fourierCoeff_wrappedGaussian hL, ← Complex.exp_nat_mul]
  push_cast
  rw [mul_left_comm]
  congr 3
  ring

/-- The wrapped relative density integrates to the mass of the mixing weights. -/
theorem integral_wrappedGaussianMixture {k : ℕ} {L : ℝ} (hL : 0 < L)
    (z w : Fin k → ℝ) :
    (∫ u : UnitAddCircle, wrappedGaussianMixture L z w u ∂AddCircle.haarAddCircle) =
      ∑ i, (w i : ℂ) := by
  simpa [fourierCoeff, fourier_zero, -fourier_apply] using
    fourierCoeff_wrappedGaussianMixture hL z w 0

/-- A bounded number of centers per unit of physical width forces positive squared error. -/
theorem wrappedGaussianMixture_l2_lower {k : ℕ} {L B : ℝ} (hL : 0 < L)
    (z w : Fin k → ℝ) (hw : ∀ i, 0 ≤ w i) (hw₁ : ∑ i, w i = 1)
    (hk : (k : ℝ) ≤ B * L) :
    Real.exp (-2 * Real.pi ^ 2 * (3 * B) ^ 2) ^ 2 ≤
      ∫ u : UnitAddCircle, ‖wrappedGaussianMixture L z w u - 1‖ ^ 2
        ∂AddCircle.haarAddCircle := by
  let phase (i : Fin k) : ℂ := Complex.exp (↑(-2 * Real.pi * (z i / L)) * Complex.I)
  have hphase (i : Fin k) : ‖phase i‖ = 1 := by
    simp [phase, Complex.norm_exp, Complex.mul_re]
  have hlower :=
    gaussian_atomicMode_energy_lower phase w hphase hw hw₁
      (2 * Real.pi ^ 2) B L (by positivity) hL hk
  refine le_trans ?_ (sum_pos_fourierCoeff_sq_le (wrappedGaussianMixture L z w) (3 * k))
  simpa only [fourierCoeff_wrappedGaussianMixture hL, atomicMode, phase, neg_mul] using hlower

/-- A uniform upper bound on the relative density controls squared error by absolute error. -/
theorem integral_sq_le_integral_norm_of_uniform_bound (f : C(UnitAddCircle, ℂ)) {M : ℝ}
    (hM : ∀ u, ‖f u‖ ≤ M) :
    (∫ u : UnitAddCircle, ‖f u - 1‖ ^ 2 ∂AddCircle.haarAddCircle) ≤
      (M + 1) * ∫ u : UnitAddCircle, ‖f u - 1‖ ∂AddCircle.haarAddCircle := by
  rw [← integral_const_mul]
  refine integral_mono ?_ ?_ (fun u => ?_)
  · apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
    fun_prop
  · apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
    fun_prop
  · rw [sq]
    have h := norm_sub_le (f u) (1 : ℂ)
    have h₁ : ‖(1 : ℂ)‖ ≤ 1 := by simp
    have hb : ‖f u - 1‖ ≤ M + 1 := h.trans (add_le_add (hM u) h₁)
    exact mul_le_mul_of_nonneg_right hb (norm_nonneg _)

end PoissonCapacityLemmas
end

section
open scoped BigOperators

namespace PoissonCapacityLemmas

/-- A bound of `C / L` on each unit cell gives a period-independent bound on
the wrapped mixture's density relative to uniform measure. -/
theorem wrappedGaussianMixture_uniform_bound {k : ℕ} (L : ℕ) (hL : 0 < L)
    (z w : Fin k → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hz : ∀ i, 0 ≤ z i ∧ z i ≤ (L : ℝ)) (C : ℝ)
    (hcell : ∀ j : ℤ, (∑ i, if ⌊z i⌋ = j then w i else 0) ≤ C / (L : ℝ))
    (u : UnitAddCircle) :
    ‖wrappedGaussianMixture (L : ℝ) z w u‖ ≤
      (2 * (∑' j : ℤ, gaussianCellMajorant j) / Real.sqrt (2 * Real.pi)) * C := by
  have hL' : 0 < (L : ℝ) := by exact_mod_cast hL
  have hnorm : 0 < Real.sqrt (2 * Real.pi) := by positivity
  obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective u
  rw [wrappedGaussianMixture_apply hL' z w, Complex.norm_real, Real.norm_of_nonneg]
  · calc
      _ ≤ ((L : ℝ) / Real.sqrt (2 * Real.pi)) *
          (2 * (C / (L : ℝ)) * (∑' j : ℤ, gaussianCellMajorant j)) := by
        exact mul_le_mul_of_nonneg_left
          (gaussian_sum_bound_of_cell_mass L hL.ne' z w hw _
            (modular_cell_mass_le_twice L z w hw hz _ hcell) ((L : ℝ) * r))
          (div_nonneg hL'.le hnorm.le)
      _ = _ := by
        field_simp [hL'.ne', hnorm.ne']
  · refine mul_nonneg (div_nonneg hL'.le hnorm.le) (Finset.sum_nonneg fun i _ => ?_)
    exact mul_nonneg (hw i) (tsum_nonneg fun _ => (Real.exp_pos _).le)

end PoissonCapacityLemmas
end

section
open MeasureTheory Filter Set ProbabilityTheory
open scoped ENNReal NNReal

namespace PoissonCapacityLemmas

private noncomputable def unitSegment : Measure ℝ :=
  volume.restrict (Ioc (0 : ℝ) 1)

/-- Periodization on the real line in unit-circle coordinates. -/
noncomputable def periodizeUnit {E : Type*} [NormedAddCommGroup E] (f : ℝ → E) (u : ℝ) : E :=
  ∑' n : ℤ, f (u + n)

private theorem lintegral_periodize_enorm {E : Type*} [NormedAddCommGroup E]
    (f : ℝ → E) (hf : Integrable f) :
    (∫⁻ u, ∑' n : ℤ, ‖f (u + n)‖ₑ ∂unitSegment) = ∫⁻ x, ‖f x‖ₑ := by
  have hmeas (n : ℤ) : AEMeasurable (fun u : ℝ ↦ ‖f (u + n)‖ₑ) unitSegment := by
    have h := (measurePreserving_add_right (volume : Measure ℝ) (n : ℝ)).quasiMeasurePreserving
    exact hf.aestronglyMeasurable.enorm.comp_quasiMeasurePreserving
      (h.mono_left Measure.restrict_le_self.absolutelyContinuous)
  rw [lintegral_tsum hmeas]
  let hdom := isAddFundamentalDomain_Ioc (by norm_num : 0 < (1 : ℝ)) 0 volume
  let fZ : ℤ → AddSubgroup.zmultiples (1 : ℝ) := fun n =>
    ⟨(n : ℝ), ⟨n, by simp⟩⟩
  have hfZ : Function.Bijective fZ := by
    constructor
    · intro i j h
      have hh : (i : ℝ) = (j : ℝ) := congrArg Subtype.val h
      exact_mod_cast hh
    · rintro ⟨x, n, hn⟩
      exact ⟨n, Subtype.ext (by simpa using hn)⟩
  let e := Equiv.ofBijective fZ hfZ
  rw [hdom.lintegral_eq_tsum'' (fun x ↦ ‖f x‖ₑ), ← e.tsum_eq]
  simp only [unitSegment, zero_add]
  apply tsum_congr
  intro n
  apply lintegral_congr
  intro x
  change ‖f (x + (n : ℝ))‖ₑ = ‖f (((e n : AddSubgroup.zmultiples (1 : ℝ)) : ℝ) + x)‖ₑ
  change ‖f (x + (n : ℝ))‖ₑ = ‖f ((n : ℝ) + x)‖ₑ
  rw [add_comm]

private theorem periodize_summable_ae {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    (f : ℝ → E) (hf : Integrable f) :
    ∀ᵐ u ∂unitSegment, Summable (fun n : ℤ ↦ f (u + n)) := by
  have hmeas (n : ℤ) : AEMeasurable (fun u : ℝ ↦ ‖f (u + n)‖ₑ) unitSegment := by
    have h := (measurePreserving_add_right (volume : Measure ℝ) (n : ℝ)).quasiMeasurePreserving
    exact hf.aestronglyMeasurable.enorm.comp_quasiMeasurePreserving
      (h.mono_left Measure.restrict_le_self.absolutelyContinuous)
  have hfin := (hasFiniteIntegral_iff_enorm.mp hf.hasFiniteIntegral).ne
  have hae := ae_lt_top' (AEMeasurable.tsum hmeas)
    ((lintegral_periodize_enorm f hf).trans_ne hfin)
  filter_upwards [hae] with u hu
  apply Summable.of_norm
  exact NNReal.summable_coe.mpr
    (ENNReal.tsum_coe_ne_top_iff_summable.mp hu.ne)

private theorem volume_unit_eq_haar :
    (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
  rw [AddCircle.volume_eq_smul_haarAddCircle]
  simp

/-- Wrapping decreases the L¹ distance. The real-line densities are in unit coordinates. -/
theorem wrappedL1_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f g : ℝ → E} (hf : Integrable f) (hg : Integrable g)
    {F G : UnitAddCircle → E} (hF : Integrable F AddCircle.haarAddCircle)
    (hG : Integrable G AddCircle.haarAddCircle)
    (hFw : ∀ u ∈ Ioc (0 : ℝ) 1, F (u : UnitAddCircle) = periodizeUnit f u)
    (hGw : ∀ u ∈ Ioc (0 : ℝ) 1, G (u : UnitAddCircle) = periodizeUnit g u) :
    (∫ u, ‖F u - G u‖ ∂AddCircle.haarAddCircle) ≤ ∫ x, ‖f x - g x‖ := by
  have hpoint : ∀ᵐ u : ℝ ∂unitSegment, ‖F (u : UnitAddCircle) - G (u : UnitAddCircle)‖ₑ ≤
      ∑' n : ℤ, ‖f (u + n) - g (u + n)‖ₑ := by
    filter_upwards [periodize_summable_ae f hf, periodize_summable_ae g hg,
      ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with u hu hv hmem
    rw [hFw u hmem, hGw u hmem, periodizeUnit, periodizeUnit, ← hu.tsum_sub hv]
    exact enorm_tsum_le_tsum_enorm
  have hle := lintegral_mono_ae hpoint
  rw [lintegral_periodize_enorm (fun x ↦ f x - g x) (hf.sub hg)] at hle
  have heq := UnitAddCircle.lintegral_preimage 0 (fun u ↦ ‖F u - G u‖ₑ)
  rw [zero_add] at heq
  change _ = _ at heq
  rw [show (∫⁻ u : ℝ, ‖F (u : UnitAddCircle) - G (u : UnitAddCircle)‖ₑ ∂unitSegment) =
      ∫⁻ u : UnitAddCircle, ‖F u - G u‖ₑ from heq,
    volume_unit_eq_haar] at hle
  have hnorm (x : E) : ENNReal.ofReal ‖x‖ = ‖x‖ₑ := by simp
  have hML : AEStronglyMeasurable (fun u : UnitAddCircle ↦ ‖F u - G u‖)
      AddCircle.haarAddCircle := (hF.sub hG).norm.1
  have hMR : AEStronglyMeasurable (fun x : ℝ ↦ ‖f x - g x‖) volume := (hf.sub hg).norm.1
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (fun x ↦ norm_nonneg _)) hML,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (fun x ↦ norm_nonneg _)) hMR]
  simp_rw [hnorm]
  exact ENNReal.toReal_mono (hasFiniteIntegral_iff_enorm.mp (hf.sub hg).hasFiniteIntegral).ne hle

/-- Scaling a real-line density to express mass in unit coordinates. -/
noncomputable def densityToUnit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : ℝ) (f : ℝ → E) (u : ℝ) : E :=
  L • f (L * u)

theorem integrable_densityToUnit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : ℝ} (hL : 0 < L) {f : ℝ → E} (hf : Integrable f) : Integrable (densityToUnit L f) := by
  exact ((integrable_comp_mul_left_iff f hL.ne').mpr hf).smul L

/-- Changing to unit coordinates preserves the L¹ distance between two densities. -/
theorem l1_densityToUnit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : ℝ} (hL : 0 < L) (f g : ℝ → E) :
    (∫ u, ‖densityToUnit L f u - densityToUnit L g u‖) = ∫ x, ‖f x - g x‖ := by
  simp only [densityToUnit, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hL]
  rw [integral_const_mul, Measure.integral_comp_mul_left (fun x ↦ ‖f x - g x‖) L]
  simp only [abs_of_pos (inv_pos.mpr hL), smul_eq_mul]
  rw [← mul_assoc, mul_inv_cancel₀ hL.ne', one_mul]

/-- Uniform density on one physical period, relative to Lebesgue measure. -/
noncomputable def uniformPeriodDensity {E : Type*} [Zero E] [One E] [SMul ℝ E]
    (L : ℝ) : ℝ → E :=
  (Ioc 0 L).indicator (fun _ ↦ L⁻¹ • (1 : E))

theorem integrable_uniformPeriodDensity {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [One E] (L : ℝ) : Integrable (uniformPeriodDensity (E := E) L) := by
  apply (integrableOn_const (show volume (Ioc (0 : ℝ) L) ≠ ∞ by simp)).integrable_indicator
  exact measurableSet_Ioc

theorem periodize_uniformPeriodDensity {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [One E] {L : ℝ} (hL : 0 < L) {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) 1) :
    periodizeUnit (densityToUnit L (uniformPeriodDensity (E := E) L)) u = 1 := by
  have hI (x : ℝ) : L * x ∈ Ioc (0 : ℝ) L ↔ x ∈ Ioc (0 : ℝ) 1 := by
    constructor
    · intro hx
      exact ⟨pos_of_mul_pos_right hx.1 hL.le,
        (mul_le_mul_iff_right₀ hL).mp (by simpa only [mul_one] using hx.2)⟩
    · intro hx
      exact ⟨mul_pos hL hx.1, by simpa only [mul_one] using mul_le_mul_of_nonneg_left hx.2 hL.le⟩
  rw [periodizeUnit, tsum_eq_single (0 : ℤ)]
  · have hmem := (hI u).2 hu
    simp only [Int.cast_zero, add_zero, densityToUnit, uniformPeriodDensity,
      indicator_of_mem hmem, smul_smul, mul_inv_cancel₀ hL.ne', one_smul]
  · intro n hn
    have hmem : ¬ L * (u + (n : ℝ)) ∈ Ioc (0 : ℝ) L := by
      rw [hI]
      intro hn'
      rcases lt_or_gt_of_ne hn with h | h
      · have hle : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
        linarith [hu.2, hn'.1]
      · have hle : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
        linarith [hu.1, hn'.2]
    simp only [densityToUnit, uniformPeriodDensity, indicator_of_notMem hmem, smul_zero]

/-- Comparing to the uniform law commutes with changing to unit coordinates and wrapping. -/
theorem wrappedL1_uniform_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [One E] {L : ℝ} (hL : 0 < L) {f : ℝ → E} (hf : Integrable f)
    {F : UnitAddCircle → E} (hF : Integrable F AddCircle.haarAddCircle)
    (hFw : ∀ u ∈ Ioc (0 : ℝ) 1, F (u : UnitAddCircle) =
      periodizeUnit (densityToUnit L f) u) :
    (∫ u, ‖F u - 1‖ ∂AddCircle.haarAddCircle) ≤ ∫ x, ‖f x - uniformPeriodDensity L x‖ := by
  have h := wrappedL1_le (integrable_densityToUnit hL hf)
    (integrable_densityToUnit hL (integrable_uniformPeriodDensity L))
    hF (integrable_const (1 : E)) hFw
    (fun _ hu ↦ (periodize_uniformPeriodDensity hL hu).symm)
  rw [l1_densityToUnit hL] at h
  exact h

/-- For a bounded deviation from the uniform relative density, the chi-square
integral is bounded by its L¹ counterpart times the uniform bound. -/
theorem chiSquared_le_mul_l1 {E : Type*} [NormedAddCommGroup E] [One E]
    {u : UnitAddCircle → E} {C : ℝ}
    (hu : Integrable (fun v ↦ ‖u v - 1‖) AddCircle.haarAddCircle)
    (hC : ∀ᵐ v ∂AddCircle.haarAddCircle, ‖u v - 1‖ ≤ C) :
    (∫ v, ‖u v - 1‖ ^ 2 ∂AddCircle.haarAddCircle) ≤
      C * ∫ v, ‖u v - 1‖ ∂AddCircle.haarAddCircle := by
  have hpoint : ∀ᵐ v ∂AddCircle.haarAddCircle, ‖u v - 1‖ ^ 2 ≤ C * ‖u v - 1‖ := by
    filter_upwards [hC] with v hv
    simpa only [pow_two] using mul_le_mul_of_nonneg_right hv (norm_nonneg _)
  have hsq : Integrable (fun v ↦ ‖u v - 1‖ ^ 2) AddCircle.haarAddCircle := by
    have hp : AEStronglyMeasurable (fun v ↦ ‖u v - 1‖ ^ 2) AddCircle.haarAddCircle := by
      exact (show Continuous (fun x : ℝ ↦ x ^ 2) by fun_prop).comp_aestronglyMeasurable hu.1
    refine (hu.const_mul C).mono' hp ?_
    filter_upwards [hpoint] with v hv
    change ‖‖u v - 1‖ ^ 2‖ ≤ C * ‖u v - 1‖
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hv
  rw [← integral_const_mul C]
  exact integral_mono_ae hsq (hu.const_mul C) hpoint

/-- The real-line variance-one Gaussian mixture. -/
noncomputable def gaussianMixtureDensity {k : ℕ} (z w : Fin k → ℝ) (t : ℝ) : ℝ :=
  ∑ i, w i * gaussianPDFReal (z i) 1 t

theorem integrable_gaussianMixtureDensity {k : ℕ} (z w : Fin k → ℝ) :
    Integrable (gaussianMixtureDensity z w) := by
  exact integrable_finsetSum _ (fun i _ ↦ (integrable_gaussianPDFReal (z i) 1).const_mul (w i))

private theorem scaledGaussian_eq_densityToUnit (L z u : ℝ) :
    scaledGaussian L z u = densityToUnit L (fun t ↦ (gaussianPDFReal z 1 t : ℂ)) u := by
  simp only [scaledGaussian, ContinuousMap.coe_mk, densityToUnit,
    Complex.real_smul, gaussianPDFReal_def, NNReal.coe_one, mul_one, Complex.ofReal_mul,
    Complex.ofReal_inv, Complex.ofReal_exp, div_eq_mul_inv, mul_assoc]

theorem wrappedGaussianMixture_eq_periodize {k : ℕ} {L : ℝ} (hL : 0 < L)
    (z w : Fin k → ℝ) (u : ℝ) :
    wrappedGaussianMixture L z w (u : UnitAddCircle) =
      periodizeUnit (densityToUnit L (fun t ↦ (gaussianMixtureDensity z w t : ℂ))) u := by
  have hs (i : Fin k) : Summable (fun n : ℤ ↦ (w i : ℂ) * scaledGaussian L (z i) (u + n)) :=
    (scaledGaussian_lattice_summable hL (z i) u).mul_left _
  calc
    _ = ∑ i, ∑' n : ℤ, (w i : ℂ) * scaledGaussian L (z i) (u + n) := by
      simp only [wrappedGaussianMixture, ContinuousMap.sum_apply, ContinuousMap.smul_apply,
        smul_eq_mul, wrappedGaussian_eq_tsum hL, tsum_mul_left]
    _ = ∑' n : ℤ, ∑ i, (w i : ℂ) * scaledGaussian L (z i) (u + n) := by
      rw [Summable.tsum_finsetSum (fun i _ ↦ hs i)]
    _ = _ := by
      apply tsum_congr
      intro n
      simp only [scaledGaussian_eq_densityToUnit, densityToUnit, Complex.real_smul,
        gaussianMixtureDensity, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ ↦ by ring)

private theorem uniformPeriodDensity_complex_eq (L x : ℝ) :
    uniformPeriodDensity (E := ℂ) L x = (uniformPeriodDensity (E := ℝ) L x : ℂ) := by
  by_cases hx : x ∈ Ioc (0 : ℝ) L
  · simp [uniformPeriodDensity, indicator_of_mem hx, Complex.real_smul]
  · simp [uniformPeriodDensity, indicator_of_notMem hx]

/-- The wrapped Gaussian mixture is within the real-line mixture's L¹ distance to the uniform law. -/
theorem wrappedGaussianMixture_l1_le {k : ℕ} {L : ℝ} (hL : 0 < L) (z w : Fin k → ℝ) :
    (∫ u, ‖wrappedGaussianMixture L z w u - 1‖ ∂AddCircle.haarAddCircle) ≤
      ∫ t, |gaussianMixtureDensity z w t - uniformPeriodDensity L t| := by
  have hf := (integrable_gaussianMixtureDensity z w).ofReal (𝕜 := ℂ)
  have hF : Integrable (wrappedGaussianMixture L z w : UnitAddCircle → ℂ)
      AddCircle.haarAddCircle :=
    (wrappedGaussianMixture L z w).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h := wrappedL1_uniform_le hL hf hF (fun u _ ↦ wrappedGaussianMixture_eq_periodize hL z w u)
  refine h.trans_eq ?_
  apply integral_congr_ae
  exact ae_of_all _ fun t ↦ by
    change ‖(gaussianMixtureDensity z w t : ℂ) - uniformPeriodDensity (E := ℂ) L t‖ = _
    rw [uniformPeriodDensity_complex_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]

/-- A uniform bound on the wrapped relative density converts physical L¹ convergence
to chi-square convergence on the circle. -/
theorem wrappedGaussianMixture_chiSquared_le {k : ℕ} {L B : ℝ} (hL : 0 < L)
    (z w : Fin k → ℝ) (hB : 0 ≤ B) (hBound : ∀ u, ‖wrappedGaussianMixture L z w u‖ ≤ B) :
    (∫ u, ‖wrappedGaussianMixture L z w u - 1‖ ^ 2 ∂AddCircle.haarAddCircle) ≤
      (B + 1) * ∫ t, |gaussianMixtureDensity z w t - uniformPeriodDensity L t| := by
  have hcont : Continuous (fun u ↦ ‖wrappedGaussianMixture L z w u - 1‖) :=
    ((wrappedGaussianMixture L z w).continuous.sub continuous_const).norm
  have hInt := hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      (μ := (AddCircle.haarAddCircle : Measure UnitAddCircle))
  have hdev (u : UnitAddCircle) : ‖wrappedGaussianMixture L z w u - 1‖ ≤ B + 1 := by
    exact (norm_sub_le _ _).trans (add_le_add (hBound u) (by simp))
  exact (chiSquared_le_mul_l1 hInt (ae_of_all _ hdev)).trans
    (mul_le_mul_of_nonneg_left (wrappedGaussianMixture_l1_le hL z w) (by linarith))

end PoissonCapacityLemmas
end

section
open scoped BigOperators Topology
open Filter MeasureTheory

namespace PoissonCapacityLemmas

/-- Uniformly bounded numbers of atoms per unit length are incompatible with
    flat output and a uniform bound on the atom weight in each unit cell. -/
theorem gaussianMixture_not_tendsto_uniform
    {k L : ℕ → ℕ} (z w : (n : ℕ) → Fin (k n) → ℝ)
    (B C : ℝ) (hC : 0 ≤ C)
    (hL : ∀ᶠ n in atTop, 0 < L n)
    (hK : ∀ᶠ n in atTop, ((k n : ℕ) : ℝ) ≤ B * (L n : ℝ))
    (hw : ∀ n i, 0 ≤ w n i) (hwt : ∀ n, ∑ i, w n i = 1)
    (hz : ∀ᶠ n in atTop, ∀ i, 0 ≤ z n i ∧ z n i ≤ (L n : ℝ))
    (hcell : ∀ᶠ n in atTop, ∀ j : ℤ,
      (∑ i, if ⌊z n i⌋ = j then w n i else 0) ≤ C / (L n : ℝ)) :
    ¬ Tendsto (fun n => ∫ t, |gaussianMixtureDensity (z n) (w n) t -
      uniformPeriodDensity (L n : ℝ) t|) atTop (𝓝 0) := by
  intro hclose
  let M : ℝ := (2 * (∑' j : ℤ, gaussianCellMajorant j) /
    Real.sqrt (2 * Real.pi)) * C
  have hM : 0 ≤ M := by
    dsimp [M]
    exact mul_nonneg (div_nonneg (mul_nonneg (by norm_num)
      gaussianCellMajorant_tsum_nonneg) (Real.sqrt_nonneg _)) hC
  have he : ∀ᶠ n in atTop, Real.exp (-2 * Real.pi ^ 2 * (3 * B) ^ 2) ^ 2 ≤
      (M + 1) * ∫ t, |gaussianMixtureDensity (z n) (w n) t -
        uniformPeriodDensity (L n : ℝ) t| := by
    filter_upwards [hL, hK, hz, hcell] with n hLn hKn hzn hcelln
    have hLf : 0 < (L n : ℝ) := by exact_mod_cast hLn
    exact (wrappedGaussianMixture_l2_lower hLf (z n) (w n) (hw n) (hwt n) hKn).trans
      (wrappedGaussianMixture_chiSquared_le hLf (z n) (w n) hM
        (wrappedGaussianMixture_uniform_bound (L n) hLn (z n) (w n) (hw n) hzn C hcelln))
  have hl := (tendsto_const_nhds (x := M + 1)).mul hclose
  have hzero : Real.exp (-2 * Real.pi ^ 2 * (3 * B) ^ 2) ^ 2 ≤ 0 := by
    apply ge_of_tendsto _ he
    simpa using hl
  exact (not_le_of_gt (by positivity : 0 <
     Real.exp (-2 * Real.pi ^ 2 * (3 * B) ^ 2) ^ 2)) hzero

end PoissonCapacityLemmas
end

section
open scoped BigOperators Topology
open Filter

namespace PoissonCapacityLemmas

open OMA.S_itp_poisson_channel_discrete_capacity_original_square_root

noncomputable def squareDualLaw (m : ℕ) (hm : 0 < m) (c : ℝ) (hc : 0 ≤ c)
    (N : ℕ) : CountableLaw where
  pmf := dualPmf (m ^ 2) (Real.sqrt (2 * (m : ℝ))) c N
  nonneg := fun y => (dualPmf_pos _ (by positivity) hc N y).le
  hasSum := dualPmf_hasSum_one _ (by positivity) hc N
  firstMoment := dualPmf_firstMoment _ (by positivity) hc N

theorem poissonLog_squareDual_summable (m : ℕ) (hm : 0 < m) (c : ℝ) (hc : 0 ≤ c)
    (N : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    Summable (fun y => poissonTrans 0 x y * Real.log ((squareDualLaw m hm c hc N).pmf y)) :=
  dualPmf_log_summable _ (by positivity) hc N _ (poisson_nonneg hx)
    (poisson_hasSum_one hx).summable (poissonLaw x hx).firstMoment

theorem optimalOutput_relative_le {k : ℕ} (x : Fin k → ℝ) (hx : ∀ i, 0 ≤ x i)
    (w : ProbDist (Fin k)) (q : CountableLaw)
    (hlog : ∀ i, Summable (fun y => poissonTrans 0 (x i) y * Real.log (q.pmf y)))
    (R : ℝ) (hrows : ∀ i, countableRelativeEntropy (poissonTrans 0 (x i)) q.pmf ≤ R) :
    countableRelativeEntropy (mixLaw w (poissonRows x hx)).pmf q.pmf ≤
      R - countableMI w (poissonRows x hx) := by
  have h := countableMI_eq_average_relative w (poissonRows x hx) q hlog
  have hs : (∑ i, w.pmf i * countableRelativeEntropy (poissonTrans 0 (x i)) q.pmf) ≤ R := by
    calc
      _ ≤ ∑ i, w.pmf i * R :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hrows i) (w.nonneg i)
      _ = R := by rw [← Finset.sum_mul, w.sum_one, one_mul]
  change countableMI w (poissonRows x hx) =
    (∑ i, w.pmf i * countableRelativeEntropy (poissonTrans 0 (x i)) q.pmf) -
    countableRelativeEntropy (mixLaw w (poissonRows x hx)).pmf q.pmf at h
  linarith

/-- A single output reference bounds the entire frozen finite-input supremum. -/
theorem frozen_capacity_le_of_dual {A : ℝ} (hA : 0 ≤ A) (q : CountableLaw)
    (hq : ∀ y, 0 < q.pmf y)
    (hlog : ∀ x, 0 ≤ x → Summable (fun y => poissonTrans 0 x y * Real.log (q.pmf y)))
    (R : ℝ) (hr : ∀ x, 0 ≤ x → x ≤ A → countableRelativeEntropy (poissonTrans 0 x) q.pmf ≤ R) :
    Real.log 2 * dtpcCapacity 0 A A ≤ R := by
  have hb := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  rw [mul_comm]
  apply (le_div_iff₀ hb).1
  unfold dtpcCapacity
  apply csSup_le
  · exact ⟨dtpcDiscreteMI 0 1 (fun _ => 0) ProbDist.uniform, 1,
      (fun _ => 0), ProbDist.uniform, (fun _ => ⟨le_rfl, hA⟩), by simp [hA], rfl⟩
  · rintro _ ⟨k, pts, w, hx, _, rfl⟩
    apply (le_div_iff₀ hb).2
    let h := fun i => (hx i).1
    rw [mul_comm, ← countableMI_eq_frozen pts h w]
    have hs := optimalOutput_relative_le pts h w q (fun i => hlog _ (h i)) R
      (fun i => hr _ (h i) (hx i).2)
    have hn : 0 ≤ countableRelativeEntropy (mixLaw w (poissonRows pts h)).pmf q.pmf :=
      tsum_nonneg (fun y => relativeTerm_nonneg ((mixLaw w (poissonRows pts h)).nonneg y) (hq y))
    linarith

theorem sumAbs_sub_le {p q r : ℕ → ℝ}
    (hp : Summable p) (hq : Summable q) (hr : Summable r) :
    (∑' y, |p y - r y|) ≤ (∑' y, |p y - q y|) + ∑' y, |q y - r y| := by
  have hpq : Summable (fun y => |p y - q y|) := by
    simpa only [Real.norm_eq_abs] using (hp.sub hq).norm
  have hqr : Summable (fun y => |q y - r y|) := by
    simpa only [Real.norm_eq_abs] using (hq.sub hr).norm
  have hpr : Summable (fun y => |p y - r y|) := by
    simpa only [Real.norm_eq_abs] using (hp.sub hr).norm
  rw [← hpq.tsum_add hqr]
  exact hpr.tsum_le_tsum
    (fun y => by simpa only [sub_add_sub_cancel] using abs_add_le (p y - q y) (q y - r y))
    (hpq.add hqr)

/-- A sharp lower bound on capacity and uniform dual upper bounds force flat output. -/
theorem tendsto_optimalOutput_flat_of_dual {k M : ℕ → ℕ} (hM : Tendsto M atTop atTop)
    (pts : (m : ℕ) → Fin (k m) → ℝ) (w : (m : ℕ) → ProbDist (Fin (k m)))
    (hx : ∀ m i, 0 ≤ pts m i)
    (hpeak : ∀ᶠ m : ℕ in atTop, ∀ i, pts m i ≤ (M m : ℝ)^2)
    (hopt : ∀ᶠ m : ℕ in atTop, dtpcDiscreteMI 0 (k m) (pts m) (w m) =
      dtpcCapacity 0 ((M m : ℝ)^2) ((M m : ℝ)^2))
    (H : ℝ)
    (hlower : ∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in atTop,
      Real.log (2 * (m : ℝ)) - H - ε ≤
        Real.log 2 * dtpcCapacity 0 ((m : ℝ)^2) ((m : ℝ)^2))
    (hupper : ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 ≤ c ∧ ∃ N : ℕ,
      ∀ᶠ m : ℕ in atTop, ∀ x : ℝ, 0 ≤ x → x ≤ (m : ℝ)^2 →
        countableRelativeEntropy (poissonTrans 0 x)
          (dualPmf (m^2) (Real.sqrt (2 * (m : ℝ))) c N) ≤
        Real.log (2 * (m : ℝ)) - H + ε) :
    Tendsto (fun m : ℕ => ∑' y,
      |(mixLaw (w m) (poissonRows (pts m) (hx m))).pmf y - dualFlatPmf ((M m)^2) y|)
      atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ := ε / 12
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨c, hc, N, hu⟩ := hupper (δ^2) (sq_pos_of_pos hδ)
  have hl := hlower (δ^2) (sq_pos_of_pos hδ)
  have hd := (Metric.tendsto_nhds.1 (tendsto_dualPmf_l1 hc N)) δ hδ
  filter_upwards [hM.eventually (eventually_gt_atTop (0 : ℕ)), hpeak, hopt,
    hM.eventually hl, hM.eventually hu, hM.eventually hd]
    with n hm hpm hom hlm hum hdm
  let m := M n
  let p := mixLaw (w n) (poissonRows (pts n) (hx n))
  let q := squareDualLaw m hm c hc N
  have hlog (i : Fin (k n)) : Summable
      (fun y => (poissonRows (pts n) (hx n) i).pmf y * Real.log (q.pmf y)) :=
    poissonLog_squareDual_summable m hm c hc N (pts n i) (hx n i)
  have hr := optimalOutput_relative_le (pts n) (hx n) (w n) q hlog
    (Real.log (2 * (m : ℝ)) - H + δ^2)
    (fun i => hum (pts n i) (hx n i) (hpm i))
  rw [countableMI_eq_frozen, hom] at hr
  have hrel : countableRelativeEntropy p.pmf q.pmf ≤ 2 * δ ^ 2 := by
    change countableRelativeEntropy p.pmf q.pmf ≤
      Real.log (2 * (m : ℝ)) - H + δ ^ 2 -
      Real.log 2 * dtpcCapacity 0 ((m : ℝ)^2) ((m : ℝ)^2) at hr
    change Real.log (2 * (m : ℝ)) - H - δ ^ 2 ≤ _ at hlm
    linarith
  have hlogmix : Summable (fun y => p.pmf y * Real.log (q.pmf y)) :=
    dualPmf_log_summable _ (by positivity) hc N _ p.nonneg p.hasSum.summable p.firstMoment
  have hpq := countableL1_le_relativeEntropy p q
    (dualPmf_pos _ (by positivity) hc N) hlogmix hδ
  have hpq' : (∑' y, |p.pmf y - q.pmf y|) ≤ 3 * δ := by
    calc
      _ ≤ 2 * δ + countableRelativeEntropy p.pmf q.pmf / (2 * δ) := hpq
      _ ≤ 2 * δ + δ := by
        have hratio : countableRelativeEntropy p.pmf q.pmf / (2 * δ) ≤ δ := by
          refine (div_le_iff₀ (show 0 < 2 * δ by positivity)).2 ?_
          convert hrel using 1 <;> try rfl
          ring
        exact add_le_add (le_refl _) hratio
      _ = _ := by ring
  have hrflat := (dualFlatPmf_hasSum_one (show 0 < m^2 by positivity)).summable
  have htri := sumAbs_sub_le p.hasSum.summable q.hasSum.summable hrflat
  have hq' : (∑' y, |q.pmf y - dualFlatPmf (m^2) y|) < δ := by
    refine (le_abs_self (∑' y, |q.pmf y - dualFlatPmf (m^2) y|)).trans_lt ?_
    change dist (∑' y, |q.pmf y - dualFlatPmf (m^2) y|) 0 < δ at hdm
    simpa only [Real.dist_eq, sub_zero] using hdm
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg (fun _ => abs_nonneg _))]
  change (∑' y, |p.pmf y - dualFlatPmf (m^2) y|) < ε
  have hbound := lt_of_le_of_lt htri (add_lt_add_of_le_of_lt hpq' hq')
  dsimp [δ] at hbound
  linarith

end PoissonCapacityLemmas
end

section
open Filter MeasureTheory Set
open scoped Topology

namespace PoissonCapacityLemmas

theorem jitterWidth_eq_dualCellWidth (y : ℕ) : jitterWidth y = dualCellWidth y := by
  simp only [jitterWidth, dualCellWidth, dualCellStart, Nat.cast_add, Nat.cast_one]

theorem dualFlatPmf_eq_uniformJitterMass (a : ℕ) : dualFlatPmf a = uniformJitterMass a := by
  ext y
  by_cases hy : y < a
  · simp [dualFlatPmf, dualPrefix, dualCellStart, uniformJitterMass, hy,
      jitterWidth_eq_dualCellWidth]
  · simp [dualFlatPmf, dualPrefix, uniformJitterMass, hy]

/-- The hard cutoff at (m^2) bin endpoints gives an exactly flat stabilized density. -/
theorem jitterDensity_dualFlatPmf (m : ℕ) :
    jitterDensity (dualFlatPmf (m ^ 2)) =
      (Ico 0 (2 * (m : ℝ))).indicator (fun _ => (2 * (m : ℝ))⁻¹) := by
  rw [dualFlatPmf_eq_uniformJitterMass, jitterDensity_uniformJitterMass]
  simp [Nat.cast_pow, Real.sqrt_sq, Nat.cast_nonneg]

/-- The exponentially extended dual reference has the same asymptotic jitter
as the flat cutoff reference in (L^1). -/
theorem tendsto_jitterDensity_dualPmf_l1 {c : ℝ} (hc : 0 ≤ c) (B : ℕ) :
    Tendsto (fun m : ℕ =>
      ∫ t, |jitterDensity (dualPmf (m ^ 2) (Real.sqrt (2 * (m : ℝ))) c B) t -
        (Ico 0 (2 * (m : ℝ))).indicator (fun _ => (2 * (m : ℝ))⁻¹) t|) atTop (𝓝 0) := by
  apply (tendsto_dualPmf_l1 hc B).congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
  have hmp : 0 < (m : ℝ) := by exact_mod_cast hm
  have hb : 0 < Real.sqrt (2 * (m : ℝ)) := Real.sqrt_pos.2 (by positivity)
  have ha : 0 < m ^ 2 := by positivity
  rw [← jitterDensity_dualFlatPmf,
    jitterDensity_integral_abs_sub (dualPmf_hasSum_one (m ^ 2) hb hc B).summable
      (dualFlatPmf_hasSum_one ha).summable]

end PoissonCapacityLemmas
end

section
open Filter MeasureTheory Set

namespace PoissonCapacityLemmas

open OMA.S_itp_poisson_channel_discrete_capacity_original_square_root

private theorem sqrtCountCell_as_shift (y : ℕ) {t : ℝ}
    (ht : t ∈ Icc (2 * Real.sqrt (y : ℝ)) (2 * Real.sqrt ((y : ℝ) + 1))) :
    ∃ u : ℝ, 0 ≤ u ∧ u ≤ 1 ∧ t = 2 * Real.sqrt ((y : ℝ) + u) := by
  have hy : 0 ≤ (y : ℝ) := Nat.cast_nonneg y
  have ht₀ : 0 ≤ t := (by positivity : 0 ≤ 2 * Real.sqrt (y : ℝ)).trans ht.1
  have hlo : Real.sqrt (y : ℝ) ≤ t / 2 := by linarith [ht.1]
  have hhi : t / 2 ≤ Real.sqrt ((y : ℝ) + 1) := by linarith [ht.2]
  have h₀ := pow_le_pow_left₀ (Real.sqrt_nonneg _) hlo 2
  have h₁ := pow_le_pow_left₀ (by positivity : 0 ≤ t / 2) hhi 2
  rw [Real.sq_sqrt hy] at h₀
  rw [Real.sq_sqrt (by positivity : 0 ≤ (y : ℝ) + 1)] at h₁
  refine ⟨(t / 2) ^ 2 - (y : ℝ), by linarith, by linarith, ?_⟩
  rw [show (y : ℝ) + ((t / 2) ^ 2 - (y : ℝ)) = (t / 2) ^ 2 by ring,
    Real.sqrt_sq (by positivity : 0 ≤ t / 2)]
  ring

/-- The second residual moment for a uniform draw inside the transformed count cell. -/
noncomputable def sqrtCountCellSecond (x : ℝ) (y : ℕ) : ℝ :=
  (∫ t in (2 * Real.sqrt (y : ℝ))..(2 * Real.sqrt ((y : ℝ) + 1)),
    (t - 2 * Real.sqrt x) ^ 2) / sqrtCountWidth y

theorem sqrtCountCellSecond_error {x : ℝ} (hx : 1 ≤ x) (y : ℕ) :
    let r := ((y : ℝ) - x) / Real.sqrt x
    |sqrtCountCellSecond x y - r ^ 2| ≤ (16 / Real.sqrt x) * (1 + r ^ 2 + r ^ 4) := by
  dsimp
  set a := 2 * Real.sqrt (y : ℝ)
  set b := 2 * Real.sqrt ((y : ℝ) + 1)
  set r := ((y : ℝ) - x) / Real.sqrt x
  set d := (16 / Real.sqrt x) * (1 + r ^ 2 + r ^ 4)
  let f := fun t : ℝ ↦ (t - 2 * Real.sqrt x) ^ 2
  have hw : 0 < sqrtCountWidth y := sqrtCountWidth_pos y
  have hab : b - a = sqrtCountWidth y := by unfold sqrtCountWidth; dsimp [a, b]; ring
  have hab₀ : a ≤ b := by linarith
  have hint : IntervalIntegrable f volume a b :=
    ((continuous_id.sub continuous_const).pow 2).intervalIntegrable _ _
  have hlo : ∀ t ∈ Icc a b, r ^ 2 - d ≤ f t := by
    intro t ht
    obtain ⟨u, hu₀, hu₁, rfl⟩ := sqrtCountCell_as_shift y ht
    have he := (abs_le.1 (poisson_jitter_square_error hx (Nat.cast_nonneg y) hu₀ hu₁)).1
    dsimp [f, r, d] at *
    linarith
  have hhi : ∀ t ∈ Icc a b, f t ≤ r ^ 2 + d := by
    intro t ht
    obtain ⟨u, hu₀, hu₁, rfl⟩ := sqrtCountCell_as_shift y ht
    have he := (abs_le.1 (poisson_jitter_square_error hx (Nat.cast_nonneg y) hu₀ hu₁)).2
    dsimp [f, r, d] at *
    linarith
  have hl := intervalIntegral.integral_mono_on hab₀
    (continuous_const.intervalIntegrable a b) hint hlo
  have hu := intervalIntegral.integral_mono_on hab₀ hint
    (continuous_const.intervalIntegrable a b) hhi
  rw [intervalIntegral.integral_const, hab, smul_eq_mul] at hl hu
  change |(∫ t in a..b, f t) / sqrtCountWidth y - r ^ 2| ≤ d
  have hl' : r ^ 2 - d ≤ (∫ t in a..b, f t) / sqrtCountWidth y :=
    (le_div_iff₀ hw).2 (by simpa only [mul_comm] using hl)
  have hu' : (∫ t in a..b, f t) / sqrtCountWidth y ≤ r ^ 2 + d :=
    (div_le_iff₀ hw).2 (by simpa only [mul_comm] using hu)
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem poisson_cellSecond_error {x : ℝ} (hx : 1 ≤ x) :
    Summable (fun y ↦ poissonTrans 0 x y * sqrtCountCellSecond x y) ∧
      |(∑' y, poissonTrans 0 x y * sqrtCountCellSecond x y) - 1| ≤ 96 / Real.sqrt x := by
  have h : 0 ≤ x := by linarith
  exact sqrt_weighted_second_error hx (poisson_nonneg h) (poisson_hasSum_one h)
    (poisson_hasSum_variance h) (poisson_hasSum_fourthCentral h) _ (sqrtCountCellSecond_error hx)

theorem poisson_cellSecond_tendsto :
    Tendsto (fun x : ℝ ↦ ∑' y : ℕ, poissonTrans 0 x y * sqrtCountCellSecond x y)
      atTop (nhds 1) := by
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  have hl := Real.tendsto_sqrt_atTop.eventually_gt_atTop (96 / ε)
  filter_upwards [eventually_ge_atTop (1 : ℝ), hl] with x hx h
  rw [Real.dist_eq]
  exact (poisson_cellSecond_error hx).2.trans_lt
    ((div_lt_iff₀ (Real.sqrt_pos.2 (by linarith))).2
      (by simpa [mul_comm] using (div_lt_iff₀ hε).1 h))

/-- A scalar KL summand with its linear correction controls the Hellinger summand. -/
theorem sqrt_sq_sub_le_relativeEntropy_term {p q : ℝ} (hp : 0 ≤ p) (hq : 0 < q) :
    (Real.sqrt p - Real.sqrt q) ^ 2 ≤ p * (Real.log p - Real.log q) + q - p := by
  rcases hp.eq_or_lt with rfl | hp
  · simpa using (Real.sq_sqrt hq.le).le
  set a := Real.sqrt p
  set b := Real.sqrt q
  have ha : 0 < a := Real.sqrt_pos.2 hp
  have hb : 0 < b := Real.sqrt_pos.2 hq
  have haa : a ^ 2 = p := Real.sq_sqrt hp.le
  have hbb : b ^ 2 = q := Real.sq_sqrt hq.le
  have hlog := Real.log_le_sub_one_of_pos (div_pos hb ha)
  rw [Real.log_div hb.ne' ha.ne'] at hlog
  change Real.log (Real.sqrt q) - Real.log (Real.sqrt p) ≤ b / a - 1 at hlog
  rw [Real.log_sqrt hq.le, Real.log_sqrt hp.le] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog (show 0 ≤ 2 * p by positivity)
  have hprod : p * (b / a) = a * b := by
    rw [← mul_div_assoc]
    apply (div_eq_iff ha.ne').2
    rw [← haa]
    ring
  have hmul' : p * (Real.log q - Real.log p) ≤ 2 * (a * b - p) := by
    calc
      _ = (2 * p) * (Real.log q / 2 - Real.log p / 2) := by ring
      _ ≤ (2 * p) * (b / a - 1) := hmul
      _ = _ := by rw [mul_sub, mul_assoc, hprod]; ring
  change (a - b) ^ 2 ≤ _
  nlinarith only [haa, hbb, hmul']

/-- A pointwise inequality that gives an L¹ bound from relative entropy after
integration. The parameter permits a limit argument without choosing a minimizer. -/
theorem abs_sub_le_relativeEntropy_term {p q c : ℝ} (hp : 0 ≤ p) (hq : 0 < q)
    (hc : 0 < c) :
    |p - q| ≤ c * (p * (Real.log p - Real.log q) + q - p) + (p + q) / (2 * c) := by
  set a := Real.sqrt p
  set b := Real.sqrt q
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have haa : a ^ 2 = p := Real.sq_sqrt hp
  have hbb : b ^ 2 = q := Real.sq_sqrt hq.le
  have hab : |p - q| = |a - b| * (a + b) := by
    rw [← haa, ← hbb, show a ^ 2 - b ^ 2 = (a - b) * (a + b) by ring,
      abs_mul, abs_of_nonneg (add_nonneg ha hb)]
  have hyoung : |a - b| * (a + b) ≤ c * (a - b) ^ 2 + (a + b) ^ 2 / (4 * c) := by
    have hsq := sq_nonneg (2 * c * |a - b| - (a + b))
    have h := div_nonneg hsq (show 0 ≤ 4 * c by positivity)
    have heq : (2 * c * |a - b| - (a + b)) ^ 2 / (4 * c) =
        c * (a - b) ^ 2 + (a + b) ^ 2 / (4 * c) - |a - b| * (a + b) := by
      rw [← sq_abs (a - b)]
      field_simp
      ring
    linarith only [heq, h]
  have hsum : (a + b) ^ 2 / (4 * c) ≤ (p + q) / (2 * c) := by
    have h := sq_nonneg (a - b)
    rw [show (p + q) / (2 * c) = (2 * (p + q)) / (4 * c) by ring]
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith only [h, haa, hbb]
  have hs := sqrt_sq_sub_le_relativeEntropy_term hp hq
  rw [hab]
  exact hyoung.trans (add_le_add (mul_le_mul_of_nonneg_left hs hc.le) hsum)

/-- Relative entropy controls the L¹ distance of two normalized densities. -/
theorem integral_abs_sub_le_relativeEntropy {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p q : α → ℝ} (hp : ∀ a, 0 ≤ p a) (hq : ∀ a, 0 < q a)
    (hp_int : Integrable p μ) (hq_int : Integrable q μ)
    (hp_sum : (∫ a, p a ∂μ) = 1) (hq_sum : (∫ a, q a ∂μ) = 1)
    (hkl : Integrable (fun a ↦ p a * (Real.log (p a) - Real.log (q a)) - p a + q a) μ)
    {c : ℝ} (hc : 0 < c) :
    (∫ a, |p a - q a| ∂μ) ≤
      c * (∫ a, p a * (Real.log (p a) - Real.log (q a)) - p a + q a ∂μ) + 1 / c := by
  let d := fun a ↦ p a * (Real.log (p a) - Real.log (q a)) - p a + q a
  let r := fun a ↦ (p a + q a) / (2 * c)
  have hr : Integrable r μ := (hp_int.add hq_int).div_const _
  have h : ∀ a, |p a - q a| ≤ c * d a + r a := by
    intro a
    have heq : d a = p a * (Real.log (p a) - Real.log (q a)) + q a - p a := by dsimp [d]; ring
    rw [heq]
    exact abs_sub_le_relativeEntropy_term (hp a) (hq a) hc
  have hr_eq : (∫ a, r a ∂μ) = 1 / c := by
    change (∫ a, (p + q) a / (2 * c) ∂μ) = _
    rw [integral_div]
    simp only [Pi.add_apply]
    rw [integral_add hp_int hq_int, hp_sum, hq_sum]
    ring
  calc
    _ ≤ ∫ a, c * d a + r a ∂μ :=
      integral_mono (hp_int.sub hq_int).abs ((hkl.const_mul c).add hr) h
    _ = _ := by
      simpa only [Pi.add_apply, integral_const_mul, hr_eq] using
        integral_add (hkl.const_mul c) hr

theorem poisson_jitterDensity_second_integral {x : ℝ} (hx : 1 ≤ x) :
    let f := fun t : ℝ ↦ jitterDensity (poissonTrans 0 x) t * (t - 2 * Real.sqrt x) ^ 2
    Integrable f ∧ (∫ t, f t) = ∑' y, poissonTrans 0 x y * sqrtCountCellSecond x y := by
  dsimp
  let p := poissonTrans 0 x
  let g := fun t : ℝ ↦ (t - 2 * Real.sqrt x) ^ 2
  let f := fun t : ℝ ↦ jitterDensity p t * g t
  have hx₀ : 0 ≤ x := by linarith
  have hg : Continuous g := (continuous_id.sub continuous_const).pow 2
  have hint (y : ℕ) : IntegrableOn f (jitterCell y) := by
    have hcg : Continuous (fun t ↦ (p y / jitterWidth y) * g t) := continuous_const.mul hg
    apply (hcg.integrableOn_Icc.mono_set Ico_subset_Icc_self).congr_fun _ (measurableSet_jitterCell y)
    intro t ht
    dsimp [f]
    rw [jitterDensity_eq_on p ht]
  have hcell (y : ℕ) : (∫ t in jitterCell y, f t) = p y * sqrtCountCellSecond x y := by
    have hab : 2 * Real.sqrt (y : ℝ) ≤ 2 * Real.sqrt ((y : ℝ) + 1) := by
      gcongr
      linarith
    calc
      _ = ∫ t in jitterCell y, (p y / jitterWidth y) * g t := by
        apply setIntegral_congr_fun (measurableSet_jitterCell y)
        intro t ht
        dsimp [f]
        rw [jitterDensity_eq_on p ht]
      _ = _ := by
        rw [integral_const_mul, jitterCell, integral_Ico_eq_integral_Ioc,
          ← intervalIntegral.integral_of_le hab, jitterWidth_eq_sqrtCountWidth]
        unfold sqrtCountCellSecond
        dsimp [g]
        ring
  have hnorm (y : ℕ) : (∫ t in jitterCell y, ‖f t‖) = p y * sqrtCountCellSecond x y := by
    rw [← hcell y]
    apply setIntegral_congr_fun (measurableSet_jitterCell y)
    intro t _
    change ‖f t‖ = f t
    exact Real.norm_of_nonneg
      (mul_nonneg (jitterDensity_nonneg (poisson_nonneg hx₀) t) (sq_nonneg _))
  have hzero (t : ℝ) (ht : t < 0) : f t = 0 := by
    dsimp [f]
    rw [jitterDensity_eq_zero p ht, zero_mul]
  have hsum : Summable (fun y ↦ ∫ t in jitterCell y, ‖f t‖) := by
    simpa only [hnorm] using (poisson_cellSecond_error hx).1
  have hr := integrate_eq_tsum_jitterCell hzero hint hsum
  exact ⟨hr.1, by simpa only [hcell] using hr.2.tsum_eq.symm⟩

theorem poisson_jitterDensity_second_tendsto :
    Tendsto (fun x : ℝ ↦ ∫ t, jitterDensity (poissonTrans 0 x) t * (t - 2 * Real.sqrt x) ^ 2)
      atTop (nhds 1) := by
  apply poisson_cellSecond_tendsto.congr'
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  exact (poisson_jitterDensity_second_integral hx).2.symm


/-- The centered variance-one comparison Gaussian for the jittered Poisson output. -/
noncomputable def poissonJitterGaussian (x : ℝ) : ℝ → ℝ :=
  ProbabilityTheory.gaussianPDFReal (2 * Real.sqrt x) 1

/-- Relative entropy between the jittered Poisson output and its comparison Gaussian. -/
noncomputable def poissonJitterRelativeEntropy (x : ℝ) : ℝ :=
  ∫ t, jitterDensity (poissonTrans 0 x) t *
    (Real.log (jitterDensity (poissonTrans 0 x) t) - Real.log (poissonJitterGaussian x t)) -
      jitterDensity (poissonTrans 0 x) t + poissonJitterGaussian x t

theorem poisson_jitterDensity_relativeEntropy_integrable_eq {x : ℝ} (hx : 1 ≤ x) :
    let p := jitterDensity (poissonTrans 0 x)
    let q := poissonJitterGaussian x
    Integrable (fun t ↦ p t * (Real.log (p t) - Real.log (q t)) - p t + q t) ∧
      poissonJitterRelativeEntropy x = Real.log (Real.sqrt (2 * Real.pi)) +
        (∫ t, p t * (t - 2 * Real.sqrt x) ^ 2) / 2 - poissonJitterEntropy x := by
  have hx₀ : 0 ≤ x := by linarith
  have hE := poisson_entropy_nats_hasSum_of_nonneg hx₀
  have h := jitterDensity_relativeEntropy_gaussian (poisson_hasSum_one hx₀)
    hE.summable (poisson_log_jitterWidth_summable hx₀) (2 * Real.sqrt x)
    (poisson_jitterDensity_second_integral hx).1
  exact ⟨h.1, by simpa only [poissonJitterRelativeEntropy, poissonJitterGaussian,
    poissonJitterEntropy, hE.tsum_eq] using h.2⟩

theorem poisson_jitterDensity_relativeEntropy_tendsto :
    Tendsto poissonJitterRelativeEntropy atTop (nhds 0) := by
  have h := ((poisson_jitterDensity_second_tendsto.div_const 2).const_add
    (Real.log (Real.sqrt (2 * Real.pi)))).sub poisson_jitter_entropy_tendsto
  have hzero : Real.log (Real.sqrt (2 * Real.pi)) + 1 / 2 -
      (Real.log (2 * Real.pi) + 1) / 2 = 0 := by
    rw [Real.log_sqrt (by positivity)]
    ring
  rw [hzero] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  exact (poisson_jitterDensity_relativeEntropy_integrable_eq hx).2.symm

/-- The transformed Poisson output approaches its centered unit Gaussian in L¹
as the intensity tends to infinity. -/
theorem poisson_jitterDensity_gaussian_tendsto :
    Tendsto (fun x : ℝ ↦ ∫ t, |jitterDensity (poissonTrans 0 x) t -
      poissonJitterGaussian x t|) atTop (nhds 0) := by
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  let c := 2 / ε
  have hc : 0 < c := by dsimp [c]; positivity
  have hc' : 1 / c = ε / 2 := by dsimp [c]; field_simp
  have hδ : 0 < ε / (2 * c) := by positivity
  have hrel := Metric.tendsto_nhds.1 poisson_jitterDensity_relativeEntropy_tendsto _ hδ
  filter_upwards [eventually_ge_atTop (1 : ℝ), hrel] with x hx hh
  have hx₀ : 0 ≤ x := by linarith
  let p := jitterDensity (poissonTrans 0 x)
  let q := poissonJitterGaussian x
  have hp := jitterDensity_integrable_integral (poisson_hasSum_one hx₀).summable
  have hL := integral_abs_sub_le_relativeEntropy (jitterDensity_nonneg (poisson_nonneg hx₀))
    (fun t ↦ ProbabilityTheory.gaussianPDFReal_pos (2 * Real.sqrt x) 1 t one_ne_zero)
    hp.1 (ProbabilityTheory.integrable_gaussianPDFReal _ _)
    (jitterDensity_integral_one (poisson_hasSum_one hx₀))
    (ProbabilityTheory.integral_gaussianPDFReal_eq_one _ one_ne_zero)
    (poisson_jitterDensity_relativeEntropy_integrable_eq hx).1 hc
  change dist (∫ t, |p t - q t|) 0 < ε
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun t ↦ abs_nonneg (p t - q t))]
  rw [Real.dist_eq, sub_zero] at hh
  have hh' : c * poissonJitterRelativeEntropy x < ε / 2 := by
    have ht : poissonJitterRelativeEntropy x < ε / (2 * c) := (le_abs_self _).trans_lt hh
    have he := mul_lt_mul_of_pos_left ht hc
    convert he using 1 <;> try rfl
    field_simp
  calc
    _ ≤ c * poissonJitterRelativeEntropy x + 1 / c := hL
    _ < ε := by rw [hc']; linarith

end PoissonCapacityLemmas
end

section
open Filter
open scoped BigOperators Topology

namespace PoissonCapacityLemmas

open OMA.S_itp_poisson_channel_discrete_capacity_original_square_root

/-- For `x ≤ B`, a Poisson row places at least half its mass on counts through `2 B`. -/
theorem poisson_prefix_mass_ge_half {x : ℝ} (hx : 0 ≤ x) (B : ℕ) (hxB : x ≤ (B : ℝ)) :
    1 / 2 ≤ ∑ y ∈ Finset.range (2 * B + 1), poissonTrans 0 x y := by
  let N := 2 * B + 1
  let p := poissonTrans 0 x
  let low (y : ℕ) := if y < N then p y else 0
  have hlow_def (y : ℕ) : low y = (if y < N then p y else 0) := rfl
  have hN : 0 < (N : ℝ) := by dsimp [N]; positivity
  have hlow_zero (y : ℕ) (hy : y ∉ Finset.range N) : low y = 0 := by
    rw [hlow_def, if_neg (fun h => hy (Finset.mem_range.mpr h))]
  have hlow : Summable low := summable_of_ne_finset_zero hlow_zero
  have hmoment := (poisson_hasSum_mean hx).div_const (N : ℝ)
  have hpoint (y : ℕ) : p y ≤ low y + p y * (y : ℝ) / (N : ℝ) := by
    by_cases hy : y < N
    · rw [hlow_def, if_pos hy]
      exact le_add_of_nonneg_right (div_nonneg
        (mul_nonneg (poisson_nonneg hx y) (Nat.cast_nonneg y)) hN.le)
    · rw [hlow_def, if_neg hy, zero_add, le_div_iff₀ hN]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_of_not_gt hy)
        (poisson_nonneg hx y)
  have h := (poisson_hasSum_one hx).summable.tsum_le_tsum hpoint
    (hlow.add hmoment.summable)
  rw [(poisson_hasSum_one hx).tsum_eq, hlow.tsum_add hmoment.summable, hmoment.tsum_eq,
    tsum_eq_sum hlow_zero] at h
  have hsum : ∑ y ∈ Finset.range N, low y = ∑ y ∈ Finset.range N, p y :=
    Finset.sum_congr rfl fun y hy => by rw [hlow_def, if_pos (Finset.mem_range.mp hy)]
  rw [hsum] at h
  have hhalf : x / (N : ℝ) ≤ 1 / 2 := by
    apply (div_le_iff₀ hN).2
    dsimp [N]
    push_cast
    linarith
  linarith

/-- Mass of a finite input whose intensities are at most `B`. -/
noncomputable def poissonSmallInputMass {k : ℕ} (pts : Fin k → ℝ)
    (w : ProbDist (Fin k)) (B : ℕ) : ℝ :=
  ∑ i, if pts i ≤ (B : ℝ) then w.pmf i else 0

theorem poissonSmallInputMass_nonneg {k : ℕ} (pts : Fin k → ℝ)
    (w : ProbDist (Fin k)) (B : ℕ) : 0 ≤ poissonSmallInputMass pts w B := by
  apply Finset.sum_nonneg
  intro i _
  split <;> first | exact w.nonneg i | exact le_rfl

theorem poissonSmallInputMass_le {k : ℕ} (pts : Fin k → ℝ) (w : ProbDist (Fin k))
    (hx : ∀ i, 0 ≤ pts i) (B : ℕ) (q : ℕ → ℝ) (hq : Summable q) :
    poissonSmallInputMass pts w B ≤
      2 * ((∑ y ∈ Finset.range (2 * B + 1), q y) +
        (∑' y : ℕ, |(mixLaw w (poissonRows pts hx)).pmf y - q y|)) := by
  classical
  let N := 2 * B + 1
  let out := mixLaw w (poissonRows pts hx)
  have hpref : poissonSmallInputMass pts w B ≤ 2 * ∑ y ∈ Finset.range N, out.pmf y := by
    unfold poissonSmallInputMass
    simp only [out, mixLaw, poissonRows, poissonLaw]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Finset.mul_sum, mul_left_comm]
    by_cases hB : pts i ≤ (B : ℝ)
    · rw [if_pos hB]
      have hi : (1 : ℝ) ≤ 2 * ∑ y ∈ Finset.range N, poissonTrans 0 (pts i) y := by
        linarith [poisson_prefix_mass_ge_half (hx i) B hB]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hi (w.nonneg i)
    · rw [if_neg hB]
      exact mul_nonneg (w.nonneg i) (mul_nonneg (by norm_num)
        (Finset.sum_nonneg fun y _ => poisson_nonneg (hx i) y))
  have habs : Summable (fun y => |out.pmf y - q y|) := (out.hasSum.summable.sub hq).abs
  have hclose : (∑ y ∈ Finset.range N, out.pmf y) ≤
      (∑ y ∈ Finset.range N, q y) + ∑' y : ℕ, |out.pmf y - q y| := calc
    _ ≤ ∑ y ∈ Finset.range N, (q y + |out.pmf y - q y|) := by
      refine Finset.sum_le_sum fun y _ => ?_
      linarith [le_abs_self (out.pmf y - q y)]
    _ = _ + ∑ y ∈ Finset.range N, |out.pmf y - q y| := Finset.sum_add_distrib
    _ ≤ _ := add_le_add_right (habs.sum_le_tsum _ (fun y _ => abs_nonneg _)) _
  exact hpref.trans (mul_le_mul_of_nonneg_left hclose (by norm_num))

theorem dualFlat_prefix_mass_le (a N : ℕ) :
    (∑ y ∈ Finset.range N, dualFlatPmf a y) ≤ dualCellStart N / dualCellStart a := by
  simp only [dualFlatPmf, ← Finset.sum_div]
  refine div_le_div_of_nonneg_right ?_ (dualCellStart_nonneg a)
  rw [← sum_dualCellWidth N]
  refine Finset.sum_le_sum fun y _ => ?_
  unfold dualPrefix
  split <;> first | exact le_rfl | exact (dualCellWidth_pos y).le

/-- Close agreement with the square-root-flat output forces the input mass on bounded
intensities to vanish along growing square peaks. -/
theorem tendsto_poissonSmallInputMass_zero_along {k : ℕ → ℕ}
    (M : ℕ → ℕ) (hM : Tendsto M atTop atTop)
    (pts : ∀ m, Fin (k m) → ℝ) (w : ∀ m, ProbDist (Fin (k m)))
    (hx : ∀ m i, 0 ≤ pts m i)
    (hclose : Tendsto (fun m : ℕ => ∑' y : ℕ,
      |(mixLaw (w m) (poissonRows (pts m) (hx m))).pmf y - dualFlatPmf (M m ^ 2) y|)
      atTop (𝓝 0)) (B : ℕ) :
    Tendsto (fun m : ℕ => poissonSmallInputMass (pts m) (w m) B) atTop (𝓝 0) := by
  let N := 2 * B + 1
  have hprelim : Tendsto (fun m : ℕ => dualCellStart N / (2 * (m : ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num))
  have ht := ((hprelim.comp hM).add hclose).const_mul (2 : ℝ)
  rw [add_zero, mul_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Filter.Eventually.of_forall fun m => poissonSmallInputMass_nonneg (pts m) (w m) B) ?_
  apply Filter.Eventually.of_forall
  intro m
  refine (poissonSmallInputMass_le (pts m) (w m) (hx m) B (dualFlatPmf (M m ^ 2))
    ((dualPrefix_summable _).div_const _)).trans ?_
  refine mul_le_mul_of_nonneg_left (add_le_add_left ?_ _) (by norm_num)
  change _ ≤ dualCellStart N / (2 * (M m : ℝ))
  rw [← dualCellStart_sq (M m)]
  exact dualFlat_prefix_mass_le (M m ^ 2) N

/-- The same escape statement with an arbitrary real threshold and strict inequality. -/
theorem tendsto_poissonSmallInputMass_lt_zero_along {k : ℕ → ℕ}
    (M : ℕ → ℕ) (hM : Tendsto M atTop atTop)
    (pts : ∀ m, Fin (k m) → ℝ) (w : ∀ m, ProbDist (Fin (k m)))
    (hx : ∀ m i, 0 ≤ pts m i)
    (hclose : Tendsto (fun m : ℕ => ∑' y : ℕ,
      |(mixLaw (w m) (poissonRows (pts m) (hx m))).pmf y - dualFlatPmf (M m ^ 2) y|)
      atTop (𝓝 0)) (R : ℝ) :
    Tendsto (fun m : ℕ => ∑ i ∈ Finset.univ.filter (fun i => pts m i < R), (w m).pmf i)
      atTop (𝓝 0) := by
  obtain ⟨B, hB⟩ := exists_nat_ge R
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_poissonSmallInputMass_zero_along M hM pts w hx hclose B)
    (Filter.Eventually.of_forall fun m => Finset.sum_nonneg (fun i _ => (w m).nonneg i)) ?_
  refine Filter.Eventually.of_forall fun m => ?_
  rw [Finset.sum_filter, poissonSmallInputMass]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hi : pts m i < R
  · rw [if_pos hi, if_pos (hi.le.trans hB)]
  · rw [if_neg hi]
    split <;> first | exact (w m).nonneg i | exact le_rfl

end PoissonCapacityLemmas
end

section
open Filter MeasureTheory Set
open scoped Topology

namespace PoissonCapacityLemmas

open OMA.S_itp_poisson_channel_discrete_capacity_original_square_root

/-- Jittering the flat count reference gives the uniform period density. -/
theorem jitterDensity_dualFlatPmf_ae_uniformPeriodDensity (m : ℕ) :
    jitterDensity (dualFlatPmf (m ^ 2)) =ᵐ[volume]
      uniformPeriodDensity (E := ℝ) (2 * (m : ℝ)) := by
  rw [jitterDensity_dualFlatPmf, uniformPeriodDensity]
  have hsets : Ico (0 : ℝ) (2 * (m : ℝ)) =ᵐ[volume] Ioc 0 (2 * (m : ℝ)) :=
    Ico_ae_eq_Ioc
  filter_upwards [hsets] with t ht
  have hh : (t ∈ Ico (0 : ℝ) (2 * (m : ℝ))) ↔ t ∈ Ioc (0 : ℝ) (2 * (m : ℝ)) := Iff.of_eq ht
  simp only [indicator_apply, hh, smul_eq_mul, mul_one]

theorem tendsto_jitterDensity_l1_flat_of_output_flat
    (M : ℕ → ℕ) (hM : Tendsto M atTop atTop) (p : ℕ → ℕ → ℝ)
    (hp : ∀ m, Summable (p m))
    (hclose : Tendsto (fun m : ℕ => ∑' y : ℕ, |p m y - dualFlatPmf (M m ^ 2) y|)
      atTop (𝓝 0)) :
    Tendsto (fun m : ℕ =>
      ∫ t, |jitterDensity (p m) t - uniformPeriodDensity (E := ℝ) (2 * (M m : ℝ)) t|)
      atTop (𝓝 0) := by
  apply hclose.congr'
  filter_upwards [hM.eventually (eventually_gt_atTop (0 : ℕ))] with m hm
  have hu : Summable (dualFlatPmf (M m ^ 2)) :=
    (dualFlatPmf_hasSum_one (show 0 < M m ^ 2 by positivity)).summable
  rw [← jitterDensity_integral_abs_sub (hp m) hu]
  apply integral_congr_ae
  filter_upwards [jitterDensity_dualFlatPmf_ae_uniformPeriodDensity (M m)] with t ht
  rw [ht]

/-- Count stability transfers to physical Gaussian-mixture stability after
jittering and replacing each large-mean Poisson output by its Gaussian comparison. -/
theorem poissonGaussMix_close_to_uniform_of_output_flat_of_row_limit {k : ℕ → ℕ}
    (M : ℕ → ℕ) (hM : Tendsto M atTop atTop)
    (pts : ∀ m, Fin (k m) → ℝ) (w : ∀ m, ProbDist (Fin (k m)))
    (hx : ∀ m i, 0 ≤ pts m i)
    (hclose : Tendsto (fun m : ℕ => ∑' y : ℕ,
      |(mixLaw (w m) (poissonRows (pts m) (hx m))).pmf y - dualFlatPmf (M m ^ 2) y|)
      atTop (𝓝 0))
    (hrow : Tendsto (fun x : ℝ => ∫ t, |jitterDensity (poissonTrans 0 x) t -
      ProbabilityTheory.gaussianPDFReal (2 * Real.sqrt x) 1 t|) atTop (𝓝 0)) :
    Tendsto (fun m : ℕ =>
      ∫ t, |gaussianMixtureDensity (fun i => 2 * Real.sqrt (pts m i)) (w m).pmf t -
        uniformPeriodDensity (E := ℝ) (2 * (M m : ℝ)) t|) atTop (𝓝 0) := by
  let out (m : ℕ) := (mixLaw (w m) (poissonRows (pts m) (hx m))).pmf
  let g (m : ℕ) := gaussianMixtureDensity (fun i => 2 * Real.sqrt (pts m i)) (w m).pmf
  let u (m : ℕ) := uniformPeriodDensity (E := ℝ) (2 * (M m : ℝ))
  have hout (m : ℕ) : Summable (out m) := (mixLaw (w m) (poissonRows (pts m) (hx m))).hasSum.summable
  have h0 : Tendsto (fun m : ℕ => ∫ t, |jitterDensity (out m) t - u m t|) atTop (𝓝 0) :=
    tendsto_jitterDensity_l1_flat_of_output_flat M hM out hout hclose
  have h1 : Tendsto (fun m : ℕ => ∫ t, |jitterDensity (out m) t - g m t|) atTop (𝓝 0) := by
    simpa only [out, g, mixLaw, poissonRows, poissonLaw, gaussianMixtureDensity] using
      tendsto_jitterDensity_gaussianMixture_l1 k w pts hx (poissonTrans 0)
        (fun _ h => poisson_hasSum_one h) (fun _ h => poisson_nonneg h)
        (fun x => 2 * Real.sqrt x) hrow (tendsto_poissonSmallInputMass_lt_zero_along M hM pts w hx hclose)
  have hbound : Tendsto (fun m : ℕ =>
      (∫ t, |jitterDensity (out m) t - g m t|) + (∫ t, |jitterDensity (out m) t - u m t|))
      atTop (𝓝 0) := by simpa only [add_zero] using h1.add h0
  change Tendsto (fun m : ℕ => ∫ t, |g m t - u m t|) atTop (𝓝 0)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound
    (Eventually.of_forall fun _ => integral_nonneg fun _ => abs_nonneg _) ?_
  apply Eventually.of_forall
  intro m
  have hg : Integrable (g m) := integrable_gaussianMixtureDensity _ _
  have hj : Integrable (jitterDensity (out m)) := (jitterDensity_integrable_integral (hout m)).1
  have hu : Integrable (u m) := integrable_uniformPeriodDensity _
  calc
    _ ≤ (∫ t, |g m t - jitterDensity (out m) t|) +
          (∫ t, |jitterDensity (out m) t - u m t|) := integral_abs_sub_triangle hg hj hu
    _ = _ := by
      congr 1
      apply integral_congr_ae
      exact Eventually.of_forall fun _ => abs_sub_comm _ _

theorem poissonGaussMix_close_to_uniform_of_output_flat {k : ℕ → ℕ}
    (M : ℕ → ℕ) (hM : Tendsto M atTop atTop)
    (pts : ∀ m, Fin (k m) → ℝ) (w : ∀ m, ProbDist (Fin (k m)))
    (hx : ∀ m i, 0 ≤ pts m i)
    (hclose : Tendsto (fun m : ℕ => ∑' y : ℕ,
      |(mixLaw (w m) (poissonRows (pts m) (hx m))).pmf y - dualFlatPmf (M m ^ 2) y|)
      atTop (𝓝 0)) :
    Tendsto (fun m : ℕ =>
      ∫ t, |gaussianMixtureDensity (fun i => 2 * Real.sqrt (pts m i)) (w m).pmf t -
        uniformPeriodDensity (E := ℝ) (2 * (M m : ℝ)) t|) atTop (𝓝 0) :=
  poissonGaussMix_close_to_uniform_of_output_flat_of_row_limit M hM pts w hx hclose
    (by simpa only [poissonJitterGaussian] using poisson_jitterDensity_gaussian_tendsto)

end PoissonCapacityLemmas
end

section
open MeasureTheory Set
open OMA.S_itp_poisson_channel_discrete_capacity_original_square_root

open scoped BigOperators

namespace PoissonCapacityLemmas

/-- The count output for a uniform input in the coordinate `√x ∈ [0,m]`. -/
noncomputable def rootReference (m : ℝ) (y : ℕ) : ℝ :=
  (∫ t in (0 : ℝ)..m, poissonTrans 0 (t ^ 2) y) / m

/-- Output interval length after the transformation `t = 2√x`. -/
noncomputable def rootCellLength (n : ℕ) : ℝ :=
  2 * (Real.sqrt ((n : ℝ) + 1) - Real.sqrt n)

private theorem rootRef_fact_eq_factorial (n : ℕ) : fact n = n.factorial := by
  induction n with
  | zero => rfl
  | succ n ih => simp [fact, Nat.factorial_succ, ih]

theorem rootCellLength_pos (n : ℕ) : 0 < rootCellLength n := by
  unfold rootCellLength
  have h := Real.sqrt_lt_sqrt (Nat.cast_nonneg n : 0 ≤ (n : ℝ))
    (lt_add_one (n : ℝ))
  linarith

theorem rootCellLength_eq_div (n : ℕ) :
    rootCellLength n = 2 / (Real.sqrt ((n : ℝ) + 1) + Real.sqrt n) := by
  have hpos : 0 < Real.sqrt ((n : ℝ) + 1) + Real.sqrt n := by positivity
  apply (eq_div_iff hpos.ne').2
  unfold rootCellLength
  nlinarith [Real.sq_sqrt (Nat.cast_nonneg n : 0 ≤ (n : ℝ)),
    Real.sq_sqrt (show (0 : ℝ) ≤ (n : ℝ) + 1 by positivity)]

theorem rootCellLength_le_two (n : ℕ) : rootCellLength n ≤ 2 := by
  rw [rootCellLength_eq_div]
  apply (div_le_iff₀ (by positivity : 0 < Real.sqrt ((n : ℝ) + 1) + Real.sqrt n)).2
  have h : 1 ≤ Real.sqrt ((n : ℝ) + 1) := by
    exact Real.one_le_sqrt.mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
  nlinarith [Real.sqrt_nonneg (n : ℝ)]

theorem rootReference_nonneg {m : ℝ} (hm : 0 ≤ m) (y : ℕ) : 0 ≤ rootReference m y := by
  apply div_nonneg (intervalIntegral.integral_nonneg hm ?_) hm
  intro t ht
  unfold poissonTrans
  positivity

/-- A finite uniform-root input integral is bounded by its integral over all positive roots. -/
theorem rootReference_le_gamma {m : ℝ} (hm : 0 < m) (n : ℕ) :
    rootReference m n ≤ Real.Gamma ((n : ℝ) + 1 / 2) / ((fact n : ℝ) * (2 * m)) := by
  let g : ℝ → ℝ := fun x => Real.exp (-x) * x ^ ((n : ℝ) + 1 / 2 - 1)
  have hgamma : (∫ x in Ioi (0 : ℝ), g x) = Real.Gamma ((n : ℝ) + 1 / 2) :=
    (Real.Gamma_eq_integral (by positivity : 0 < (n : ℝ) + 1 / 2)).symm
  have hsubst : (∫ t in (0 : ℝ)..m, g (t ^ 2) * (2 * t)) =
      ∫ x in (0 : ℝ)..m ^ 2, g x := by
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), Function.comp_apply] using
      (intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
        (f := fun t : ℝ => t ^ 2) (f' := fun t : ℝ => 2 * t) (g := g)
        (by fun_prop : ContinuousOn (fun t : ℝ => t ^ 2) (uIcc 0 m))
        (fun t _ => by
          have h : HasDerivAt (fun u : ℝ => u ^ 2) (2 * t) t := by
            simpa using (hasDerivAt_pow 2 t)
          exact h)
        (fun t ht => by
          rw [min_eq_left hm.le] at ht
          exact mul_nonneg (by norm_num) ht.1.le))
  have hcongr : (∫ t in (0 : ℝ)..m, g (t ^ 2) * (2 * t)) =
      ∫ t in (0 : ℝ)..m, (2 * (fact n : ℝ)) * poissonTrans 0 (t ^ 2) n := by
    rw [intervalIntegral.integral_of_le hm.le, intervalIntegral.integral_of_le hm.le]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    have ht0 : 0 < t := ht.1
    have ht2 : 0 < t ^ 2 := by positivity
    have hf : 0 < (fact n : ℝ) := by rw [rootRef_fact_eq_factorial]; positivity
    have hr : (t ^ 2) ^ ((n : ℝ) + 1 / 2 - 1) = (t ^ 2) ^ n / t := by
      rw [show (n : ℝ) + 1 / 2 - 1 = n - 1 / 2 by ring,
        Real.rpow_sub ht2, Real.rpow_natCast, ← Real.sqrt_eq_rpow, Real.sqrt_sq ht0.le]
    simp only [g, poissonTrans, add_zero, hr]
    field_simp
  have hg : IntegrableOn g (Ioi 0) := Real.GammaIntegral_convergent (by positivity)
  have hle : (∫ x in (0 : ℝ)..m ^ 2, g x) ≤ ∫ x in Ioi (0 : ℝ), g x := by
    rw [intervalIntegral.integral_of_le (sq_nonneg m)]
    apply setIntegral_mono_set hg ?_ (ae_of_all _ Ioc_subset_Ioi_self)
    exact ae_restrict_of_forall_mem measurableSet_Ioi
      (fun x hx => mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hx.le _))
  rw [← hsubst, hcongr, intervalIntegral.integral_const_mul, hgamma] at hle
  have hf : 0 < (fact n : ℝ) := by rw [rootRef_fact_eq_factorial]; positivity
  rw [rootReference, le_div_iff₀ (by positivity), div_mul_eq_mul_div, div_le_iff₀ hm]
  nlinarith

private theorem gamma_midpoint_le (s t : ℝ) (hs : 0 < s) (ht : 0 < t) :
    Real.Gamma ((s + t) / 2) ≤ Real.sqrt (Real.Gamma s) * Real.sqrt (Real.Gamma t) := by
  have h := Real.Gamma_mul_add_mul_le_rpow_Gamma_mul_rpow_Gamma hs ht
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  simpa only [← Real.sqrt_eq_rpow,
    show (1 / 2 : ℝ) * s + 1 / 2 * t = (s + t) / 2 by ring] using h

theorem gamma_coefficient_le_inv_sqrt {n : ℕ} (hn : 0 < n) :
    Real.Gamma ((n : ℝ) + 1 / 2) / (fact n : ℝ) ≤ 1 / Real.sqrt n := by
  have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hmid := gamma_midpoint_le n ((n : ℝ) + 1) hn0 (by positivity)
  rw [show ((n : ℝ) + ((n : ℝ) + 1)) / 2 = (n : ℝ) + 1 / 2 by ring,
    Real.Gamma_add_one hn0.ne', Real.sqrt_mul hn0.le] at hmid
  have hrearrange : Real.sqrt (Real.Gamma n) * (Real.sqrt n * Real.sqrt (Real.Gamma n)) =
      Real.sqrt n * Real.Gamma n := by
    rw [mul_left_comm, Real.mul_self_sqrt (Real.Gamma_pos_of_pos hn0).le]
  rw [hrearrange] at hmid
  have hnn : (fact n : ℝ) = n * Real.Gamma n := by
    rw [rootRef_fact_eq_factorial, ← Real.Gamma_nat_eq_factorial, Real.Gamma_add_one hn0.ne']
  rw [hnn]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  rw [one_mul]
  calc
    Real.Gamma ((n : ℝ) + 1 / 2) * Real.sqrt n
        ≤ (Real.sqrt n * Real.Gamma n) * Real.sqrt n :=
      mul_le_mul_of_nonneg_right hmid (Real.sqrt_nonneg _)
    _ = n * Real.Gamma n := by
      rw [mul_right_comm, Real.mul_self_sqrt hn0.le]

theorem rootReference_zero_le {m : ℝ} (hm : 0 < m) :
    rootReference m 0 ≤ 1 / m := by
  refine (rootReference_le_gamma hm 0).trans ?_
  norm_num [fact, Real.Gamma_one_half_eq]
  have hpi : Real.sqrt Real.pi ≤ 2 := by
    exact Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith [Real.pi_lt_four]⟩
  rw [← one_div]
  apply (div_le_div_iff₀ (by positivity) hm).2
  nlinarith

theorem rootReference_pos_index_le {m : ℝ} (hm : 0 < m) {n : ℕ} (hn : 0 < n) :
    rootReference m n ≤ (1 / Real.sqrt n) / (2 * m) := by
  refine (rootReference_le_gamma hm n).trans ?_
  rw [← div_div]
  exact div_le_div_of_nonneg_right (gamma_coefficient_le_inv_sqrt hn) (by positivity)

theorem inv_sqrt_le_cell_mul {n : ℕ} (hn : 0 < n) :
    1 / Real.sqrt n ≤ (1 + 1 / (n : ℝ)) * rootCellLength n := by
  have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hs : 0 < Real.sqrt (n : ℝ) := by positivity
  let r := Real.sqrt (n : ℝ)
  have hr : 0 < r := hs
  have hr₂ : r ^ 2 = n := Real.sq_sqrt hn0.le
  have hsq : Real.sqrt ((n : ℝ) + 1) ≤ r + r⁻¹ := by
    apply Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have hmul : r * r⁻¹ = 1 := mul_inv_cancel₀ hr.ne'
    nlinarith [sq_nonneg (r⁻¹)]
  rw [rootCellLength_eq_div, ← mul_div_assoc]
  apply (div_le_div_iff₀ hs (by positivity)).2
  change 1 * (Real.sqrt ((n : ℝ) + 1) + r) ≤ (1 + 1 / (n : ℝ)) * 2 * r
  have hn' : (1 / (n : ℝ)) * r = r⁻¹ := by
    rw [← hr₂]
    field_simp
  have hi : 0 ≤ r⁻¹ := by positivity
  nlinarith

/-- Relative upper bound for the reference output, with a vanishing excess at large counts. -/
theorem rootReference_le_cell {m : ℝ} (hm : 0 < m) {n : ℕ} (hn : 0 < n) :
    rootReference m n ≤ (1 + 1 / (n : ℝ)) * rootCellLength n / (2 * m) :=
  (rootReference_pos_index_le hm hn).trans
    (div_le_div_of_nonneg_right (inv_sqrt_le_cell_mul hn) (by positivity))

/-- The continuous reference output is a probability mass function. -/
theorem rootReference_hasSum_one {m : ℝ} (hm : 0 < m)
    (hpoi : ∀ x : ℝ, 0 ≤ x → HasSum (poissonTrans 0 x) 1) :
    HasSum (rootReference m) 1 := by
  let I := Ioc (0 : ℝ) m
  let f : ℕ → ℝ → ℝ := fun y t => poissonTrans 0 (t ^ 2) y
  have hmass (t : ℝ) : HasSum (fun y => f y t) 1 := hpoi _ (sq_nonneg _)
  have hnonneg (y : ℕ) (t : ℝ) : 0 ≤ f y t := by
    dsimp [f, poissonTrans]
    positivity
  have hmeas (y : ℕ) : AEStronglyMeasurable (f y) (volume.restrict I) := by
    apply Continuous.aestronglyMeasurable
    unfold f poissonTrans
    fun_prop
  have hI : volume I ≠ ⊤ := by simp [I, Real.volume_Ioc]
  have hint : Integrable (fun _ : ℝ => (1 : ℝ)) (volume.restrict I) := integrableOn_const hI
  have hbound : Integrable (fun t => ∑' y, f y t) (volume.restrict I) := by
    simpa only [(funext fun t => (hmass t).tsum_eq)] using hint
  have key := hasSum_integral_of_dominated_convergence (μ := volume.restrict I) f hmeas
    (fun y => ae_of_all _ (fun t => by rw [Real.norm_of_nonneg (hnonneg y t)]))
    (ae_of_all _ (fun t => (hmass t).summable)) hbound (ae_of_all _ hmass)
  have hv : (∫ _ in I, (1 : ℝ)) = m := by
    simp [I, MeasureTheory.measureReal_def, Real.volume_Ioc, ENNReal.toReal_ofReal hm.le]
  rw [hv] at key
  change HasSum (fun y => (∫ t in (0 : ℝ)..m, f y t) / m) 1
  simp_rw [intervalIntegral.integral_of_le hm.le]
  simpa only [div_self hm.ne'] using key.div_const m

/-- Every finite collection of continuous reference expectations can be approximated
by a single finite input supported in the square-root interval. -/
theorem exists_rootReference_finite_approx {m ε : ℝ} {d : ℕ} (hm : 0 < m) (hε : 0 < ε)
    (F : ℝ → Fin d → ℝ) (hF : ContinuousOn F (Icc 0 m)) :
    ∃ (k : ℕ) (t : Fin k → ℝ) (w : ProbDist (Fin k)),
      (∀ i, t i ∈ Icc 0 m) ∧
      ∀ j : Fin d, |(∑ i, w.pmf i * F (t i) j) - (∫ x in (0 : ℝ)..m, F x j) / m| < ε := by
  classical
  let I := Ioc (0 : ℝ) m
  let S := F '' (Icc (0 : ℝ) m)
  let B : Fin d → ℝ := ⨍ x in I, F x
  have hμ : volume I = ENNReal.ofReal m := by simp [I, Real.volume_Ioc]
  have hI : IntegrableOn F I := hF.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hB : B ∈ closure (convexHull ℝ S) :=
    (convex_convexHull ℝ S).set_average_mem_closure
      (by rw [hμ, ne_eq, ENNReal.ofReal_eq_zero]; exact not_le.mpr hm)
      (by rw [hμ]; exact ENNReal.ofReal_ne_top)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht =>
        subset_convexHull ℝ S ⟨t, Ioc_subset_Icc_self ht, rfl⟩)
      hI
  obtain ⟨f, hf, hdist⟩ := Metric.mem_closure_iff.mp hB ε hε
  obtain ⟨ι, instanceι, p, z, hp₀, hp₁, hz, hcomb⟩ :=
    mem_convexHull_iff_exists_fintype.mp hf
  choose t ht ht' using hz
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let w : ProbDist (Fin (Fintype.card ι)) :=
    ⟨p ∘ e, fun i => hp₀ (e i), (e.sum_comp p).trans hp₁⟩
  refine ⟨Fintype.card ι, t ∘ e, w, fun i => ht (e i), ?_⟩
  intro j
  have hcomb' : (∑ i : Fin (Fintype.card ι), w.pmf i * F (t (e i)) j) = f j := by
    change (∑ i : Fin (Fintype.card ι), p (e i) * F (t (e i)) j) = f j
    rw [e.sum_comp (fun i => p i * F (t i) j)]
    have h' := congrFun hcomb j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h'
    simpa only [ht'] using h'
  have hB' : B j = (∫ x in (0 : ℝ)..m, F x j) / m := by
    simp only [B, setAverage_eq, measureReal_def, hμ, ENNReal.toReal_ofReal hm.le,
      Pi.smul_apply, smul_eq_mul, intervalIntegral.integral_of_le hm.le, div_eq_inv_mul]
    congr 1
    exact ((ContinuousLinearMap.proj (R := ℝ) j).integral_comp_comm hI).symm
  change |(∑ i, w.pmf i * F (t (e i)) j) - (∫ x in (0 : ℝ)..m, F x j) / m| < ε
  rw [hcomb', ← hB']
  rw [dist_comm, dist_eq_norm] at hdist
  exact (norm_le_pi_norm (f - B) j).trans_lt hdist

end PoissonCapacityLemmas
end

section
open MeasureTheory Set Filter
open scoped BigOperators Topology
open OMA.S_itp_poisson_channel_discrete_capacity_original_square_root

namespace PoissonCapacityLemmas

private theorem poisson_le_one_ref {x : ℝ} (hx : 0 ≤ x) (y : ℕ) :
    poissonTrans 0 x y ≤ 1 := by
  rw [← (poisson_hasSum_one hx).tsum_eq]
  exact (poisson_hasSum_one hx).summable.le_tsum y (fun n _ => poisson_nonneg hx n)

theorem poisson_le_geometric_ref {x A : ℝ} (hx : 0 ≤ x) (hxA : x ≤ A) (y : ℕ) :
    poissonTrans 0 x y ≤ Real.exp A * (1 / 2 : ℝ) ^ y := by
  have heq : poissonTrans 0 x y =
      Real.exp x * (1 / 2 : ℝ) ^ y * poissonTrans 0 (2 * x) y := by
    rw [poisson_formula, poisson_formula, mul_pow]
    calc
      Real.exp (-x) * x ^ y / (y.factorial : ℝ) =
          Real.exp (-x) * (((1 / 2 : ℝ) * 2) ^ y * x ^ y) / (y.factorial : ℝ) := by norm_num
      _ = Real.exp x * (1 / 2 : ℝ) ^ y *
          (Real.exp (-(2 * x)) * (2 ^ y * x ^ y) / (y.factorial : ℝ)) := by
        rw [mul_pow, show -x = x + -(2 * x) by ring, Real.exp_add]
        ring
  rw [heq]
  calc
    Real.exp x * (1 / 2 : ℝ) ^ y * poissonTrans 0 (2 * x) y
        ≤ Real.exp x * (1 / 2 : ℝ) ^ y :=
      mul_le_of_le_one_right (by positivity) (poisson_le_one_ref (by positivity) y)
    _ ≤ Real.exp A * (1 / 2 : ℝ) ^ y :=
      mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hxA) (by positivity)

private theorem geometricMoment_summable_ref :
    Summable (fun y : ℕ => (y : ℝ) * (1 / 2 : ℝ) ^ y) := by
  simpa only [pow_one] using
    (summable_pow_mul_geometric_of_norm_lt_one 1 (r := (1 / 2 : ℝ)) (by norm_num))

theorem rootReference_le_geometric {m : ℝ} (hm : 0 < m) (y : ℕ) :
    rootReference m y ≤ Real.exp (m ^ 2) * (1 / 2 : ℝ) ^ y := by
  apply (div_le_iff₀ hm).2
  let b := Real.exp (m ^ 2) * (1 / 2 : ℝ) ^ y
  change (∫ t in (0 : ℝ)..m, poissonTrans 0 (t ^ 2) y) ≤ b * m
  have hcont : Continuous (fun t : ℝ => poissonTrans 0 (t ^ 2) y) := by
    unfold poissonTrans
    fun_prop
  calc
    (∫ t in (0 : ℝ)..m, poissonTrans 0 (t ^ 2) y) ≤ ∫ _ in (0 : ℝ)..m, b :=
      intervalIntegral.integral_mono_on hm.le (hcont.intervalIntegrable _ _)
        (intervalIntegrable_const (c := b)) (fun t ht => by
          have ht₂ : t ^ 2 ≤ m ^ 2 := pow_le_pow_left₀ ht.1 ht.2 2
          exact poisson_le_geometric_ref (sq_nonneg _) ht₂ y)
    _ = b * m := by simp [mul_comm]

/-- The reference count distribution, with its finite first moment. -/
noncomputable def rootReferenceLaw (m : ℝ) (hm : 0 < m) : CountableLaw where
  pmf := rootReference m
  nonneg := rootReference_nonneg hm.le
  hasSum := rootReference_hasSum_one hm (fun _ hx => poisson_hasSum_one hx)
  firstMoment := by
    apply (geometricMoment_summable_ref.mul_left (Real.exp (m ^ 2))).of_nonneg_of_le
    · intro y
      exact mul_nonneg (Nat.cast_nonneg y) (rootReference_nonneg hm.le y)
    · intro y
      simpa only [mul_left_comm] using
        mul_le_mul_of_nonneg_left (rootReference_le_geometric hm y) (Nat.cast_nonneg y)

private noncomputable def entropyEnvelope (A : ℝ) (y : ℕ) : ℝ :=
  (1 / 2 : ℝ) ^ y + (Real.log 2 * Real.exp A) * ((y : ℝ) * (1 / 2 : ℝ) ^ y)

private theorem entropyEnvelope_summable (A : ℝ) : Summable (entropyEnvelope A) :=
  (summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).add
    (geometricMoment_summable_ref.mul_left _)

private theorem norm_entropyTerm_le_envelope {p A : ℝ} {y : ℕ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hle : p ≤ Real.exp A * (1 / 2 : ℝ) ^ y) :
    ‖entropyTerm p‖ ≤ entropyEnvelope A y := by
  rw [Real.norm_of_nonneg (entropyTerm_nonneg hp hp')]
  refine (entropyTerm_le_geometric hp y).trans ?_
  unfold entropyEnvelope
  have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg y))
    (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
  apply add_le_add_right
  exact h.trans_eq (by ring)

private theorem continuous_entropyTerm_ref : Continuous entropyTerm := by
  exact Real.continuous_negMulLog

/-- The conditional count entropy as a function of the input's square root. -/
noncomputable def rootConditionalEntropy (t : ℝ) : ℝ :=
  ∑' y, entropyTerm (poissonTrans 0 (t ^ 2) y)

theorem continuousOn_rootConditionalEntropy (m : ℝ) :
    ContinuousOn rootConditionalEntropy (Icc 0 m) := by
  unfold rootConditionalEntropy
  refine continuousOn_tsum (u := entropyEnvelope (m ^ 2)) ?_
    (entropyEnvelope_summable (m ^ 2)) ?_
  · intro y
    have hp : Continuous (fun t : ℝ => poissonTrans 0 (t ^ 2) y) := by
      unfold poissonTrans
      fun_prop
    exact (continuous_entropyTerm_ref.comp hp).continuousOn
  · intro y t ht
    have ht₂ : t ^ 2 ≤ m ^ 2 := pow_le_pow_left₀ ht.1 ht.2 2
    exact norm_entropyTerm_le_envelope (poisson_nonneg (sq_nonneg t) y)
      (poisson_le_one_ref (sq_nonneg t) y) (poisson_le_geometric_ref (sq_nonneg t) ht₂ y)

private theorem finite_mix_le_geometric_ref {k : ℕ} {p : Fin k → ℝ} (w : ProbDist (Fin k))
    {A : ℝ} (hp : ∀ i, 0 ≤ p i ∧ p i ≤ A) (y : ℕ) :
    (∑ i, w.pmf i * poissonTrans 0 (p i) y) ≤ Real.exp A * (1 / 2 : ℝ) ^ y := by
  calc
    (∑ i, w.pmf i * poissonTrans 0 (p i) y)
        ≤ ∑ i, w.pmf i * (Real.exp A * (1 / 2 : ℝ) ^ y) :=
      Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left
        (poisson_le_geometric_ref (hp i).1 (hp i).2 y) (w.nonneg i))
    _ = _ := by rw [← Finset.sum_mul, w.sum_one, one_mul]

/-- The mutual information in nats of the continuous uniform-root reference input. -/
noncomputable def rootReferenceMI (m : ℝ) : ℝ :=
  (∑' y, entropyTerm (rootReference m y)) - (∫ t in (0 : ℝ)..m, rootConditionalEntropy t) / m

private theorem finite_approx_set {m : ℝ} (hm : 0 < m) (n : ℕ) :
    ∃ (k : ℕ) (t : Fin k → ℝ) (w : ProbDist (Fin k)),
      (∀ i, t i ∈ Icc 0 m) ∧
      |(∑ i, w.pmf i * rootConditionalEntropy (t i)) -
        (∫ t0 in (0 : ℝ)..m, rootConditionalEntropy t0) / m| < 1 / ((n : ℝ) + 1) ∧
      ∀ y : ℕ, y < n →
        |(∑ i, w.pmf i * poissonTrans 0 (t i ^ 2) y) - rootReference m y| <
          1 / ((n : ℝ) + 1) := by
  let F (t : ℝ) : Fin (n + 1) → ℝ :=
    Fin.lastCases (rootConditionalEntropy t) (fun j => poissonTrans 0 (t ^ 2) (j : ℕ))
  have hF : ContinuousOn F (Icc 0 m) := by
    rw [continuousOn_pi]
    intro j
    refine Fin.lastCases ?_ (fun j' => ?_) j
    · simpa [F] using continuousOn_rootConditionalEntropy m
    · simp only [F, Fin.lastCases_castSucc]
      unfold poissonTrans
      fun_prop
  obtain ⟨k, t, w, ht, happ⟩ := exists_rootReference_finite_approx hm
    (show 0 < 1 / ((n : ℝ) + 1) by positivity) F hF
  refine ⟨k, t, w, ht, ?_, ?_⟩
  · simpa only [F, Fin.lastCases_last] using happ (Fin.last n)
  · intro y hy
    simpa only [F, Fin.lastCases_castSucc, rootReference] using happ ((⟨y, hy⟩ : Fin n).castSucc)

private theorem tendsto_of_abs_sub_le_ref {u : ℕ → ℝ} {a : ℝ}
    (hu : ∀ᶠ n in atTop, |u n - a| ≤ 1 / ((n : ℝ) + 1)) :
    Tendsto u atTop (𝓝 a) := by
  rw [tendsto_iff_dist_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall (fun n => dist_nonneg))
  · simpa only [Real.dist_eq] using hu
  · exact tendsto_one_div_add_atTop_nhds_zero_nat

/-- The continuous reference lower-bounds the exact finite-input supremum in the catalogue. -/
theorem rootReferenceMI_le_capacity {m : ℝ} (hm : 0 < m) :
    rootReferenceMI m ≤ Real.log 2 * dtpcCapacity 0 (m ^ 2) (m ^ 2) := by
  classical
  choose k t w ht hcond hcounts using finite_approx_set hm
  have hpeak (n : ℕ) (i : Fin (k n)) : 0 ≤ t n i ^ 2 ∧ t n i ^ 2 ≤ m ^ 2 := by
    have h₁ := (ht n i).1
    have h₂ := (ht n i).2
    exact ⟨sq_nonneg _, pow_le_pow_left₀ h₁ h₂ 2⟩
  let p (n : ℕ) : Fin (k n) → CountableLaw :=
    poissonRows (fun i => t n i ^ 2) (fun i => (hpeak n i).1)
  have hpoint (y : ℕ) : Tendsto (fun n => (mixLaw (w n) (p n)).pmf y) atTop
      (𝓝 (rootReference m y)) := by
    apply tendsto_of_abs_sub_le_ref
    filter_upwards [eventually_gt_atTop y] with n hn
    exact (hcounts n y hn).le
  have hY : Tendsto (fun n => countableEntropy (mixLaw (w n) (p n))) atTop
      (𝓝 (∑' y, entropyTerm (rootReference m y))) := by
    apply tendsto_tsum_of_dominated_convergence (entropyEnvelope_summable (m ^ 2))
    · intro y
      exact continuous_entropyTerm_ref.continuousAt.tendsto.comp (hpoint y)
    · apply Eventually.of_forall
      intro n y
      exact norm_entropyTerm_le_envelope ((mixLaw (w n) (p n)).nonneg y)
        ((mixLaw (w n) (p n)).le_one y) (finite_mix_le_geometric_ref (w n) (hpeak n) y)
  have hX : Tendsto (fun n => ∑ i, (w n).pmf i * countableEntropy (p n i)) atTop
      (𝓝 ((∫ u in (0 : ℝ)..m, rootConditionalEntropy u) / m)) :=
    tendsto_of_abs_sub_le_ref (Eventually.of_forall (fun n => (hcond n).le))
  unfold rootReferenceMI
  apply le_of_tendsto' (hY.sub hX)
  intro n
  change countableMI (w n) (p n) ≤ _
  dsimp only [p]
  rw [countableMI_eq_frozen]
  exact mul_le_mul_of_nonneg_left
    (frozen_feasible_le_capacity (fun i => t n i ^ 2) (w n) (hpeak n))
    (Real.log_nonneg (by norm_num))

/-- Averaging a count statistic against the continuous input commutes with summation
when the statistic is summable against the fixed-peak geometric envelope. -/
theorem rootReference_expectation_exchange {m : ℝ} (hm : 0 < m) (c : ℕ → ℝ)
    (hc : Summable (fun y => (1 / 2 : ℝ) ^ y * |c y|)) :
    (∫ t in (0 : ℝ)..m, ∑' y, poissonTrans 0 (t ^ 2) y * c y) / m =
      ∑' y, rootReference m y * c y := by
  let I := Ioc (0 : ℝ) m
  let F (y : ℕ) (t : ℝ) := poissonTrans 0 (t ^ 2) y * c y
  let b (y : ℕ) := Real.exp (m ^ 2) * ((1 / 2 : ℝ) ^ y * |c y|)
  have hb : Summable b := hc.mul_left _
  have hbound (t : ℝ) (ht : t ∈ I) (y : ℕ) : ‖F y t‖ ≤ b y := by
    have ht₂ : t ^ 2 ≤ m ^ 2 := pow_le_pow_left₀ ht.1.le ht.2 2
    rw [Real.norm_eq_abs, show F y t = _ from rfl, abs_mul,
      abs_of_nonneg (poisson_nonneg (sq_nonneg t) y)]
    exact (mul_le_mul_of_nonneg_right (poisson_le_geometric_ref (sq_nonneg t) ht₂ y)
      (abs_nonneg (c y))).trans_eq (by unfold b; ring)
  have hbound' (y : ℕ) : ∀ᵐ t ∂volume.restrict I, ‖F y t‖ ≤ b y :=
    ae_restrict_of_forall_mem measurableSet_Ioc (fun t ht => hbound t ht y)
  have hmeas (y : ℕ) : AEStronglyMeasurable (F y) (volume.restrict I) := by
    apply Continuous.aestronglyMeasurable
    unfold F poissonTrans
    fun_prop
  have hI : volume I ≠ ⊤ := by simp [I, Real.volume_Ioc]
  have hs : ∀ᵐ t ∂volume.restrict I, HasSum (fun y => F y t) (∑' y, F y t) :=
    ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => (hb.of_norm_bounded (hbound t ht)).hasSum
  have key := hasSum_integral_of_dominated_convergence (μ := volume.restrict I)
    (fun y _ => b y) hmeas hbound' (ae_of_all _ fun _ => hb) (integrableOn_const hI) hs
  rw [intervalIntegral.integral_of_le hm.le, ← key.tsum_eq, ← tsum_div_const]
  congr 1
  funext y
  rw [rootReference, intervalIntegral.integral_of_le hm.le]
  change (∫ t in I, poissonTrans 0 (t ^ 2) y * c y) / m =
    ((∫ t in I, poissonTrans 0 (t ^ 2) y) / m) * c y
  rw [integral_mul_const]
  ring

/-- A convenient geometric-statistic hypothesis for functions of at most linear growth. -/
theorem geometric_statistic_summable {c : ℕ → ℝ} {C : ℝ}
    (hc : ∀ y, |c y| ≤ C * ((y : ℝ) + 1)) :
    Summable (fun y => (1 / 2 : ℝ) ^ y * |c y|) := by
  have hgeo := summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  apply ((geometricMoment_summable_ref.add hgeo).mul_left C).of_nonneg_of_le
    (fun y => by positivity)
  intro y
  have h := mul_le_mul_of_nonneg_left (hc y) (by positivity : 0 ≤ (1 / 2 : ℝ) ^ y)
  convert h using 1 <;> try rfl
  ring

theorem rootReference_statistic_summable {m : ℝ} (hm : 0 < m) (c : ℕ → ℝ)
    (hc : Summable (fun y => (1 / 2 : ℝ) ^ y * |c y|)) :
    Summable (fun y => rootReference m y * c y) := by
  apply (hc.mul_left (Real.exp (m ^ 2))).of_norm_bounded
  intro y
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (rootReference_nonneg hm.le y)]
  exact (mul_le_mul_of_nonneg_right (rootReference_le_geometric hm y)
    (abs_nonneg (c y))).trans_eq (by ring)

theorem continuousOn_root_expectation (m : ℝ) (c : ℕ → ℝ)
    (hc : Summable (fun y => (1 / 2 : ℝ) ^ y * |c y|)) :
    ContinuousOn (fun t => ∑' y, poissonTrans 0 (t ^ 2) y * c y) (Icc 0 m) := by
  refine continuousOn_tsum (u := fun y => Real.exp (m ^ 2) * ((1 / 2 : ℝ) ^ y * |c y|)) ?_ ?_ ?_
  · intro y
    have hh : Continuous (fun t : ℝ => poissonTrans 0 (t ^ 2) y * c y) := by
      unfold poissonTrans
      fun_prop
    exact hh.continuousOn
  · exact hc.mul_left _
  · intro y t ht
    have ht₂ := pow_le_pow_left₀ ht.1 ht.2 2
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (poisson_nonneg (sq_nonneg t) y)]
    exact (mul_le_mul_of_nonneg_right (poisson_le_geometric_ref (sq_nonneg t) ht₂ y)
      (abs_nonneg (c y))).trans_eq (by ring)

end PoissonCapacityLemmas
end

section
open MeasureTheory Set Filter
open scoped BigOperators Topology
open OMA.S_itp_poisson_channel_discrete_capacity_original_square_root

namespace PoissonCapacityLemmas

private theorem abs_log_rootCellLength_le (n : ℕ) :
    |Real.log (rootCellLength n)| ≤ (n : ℝ) + 1 := by
  have hb : 0 < rootCellLength n := rootCellLength_pos n
  have hlog := Real.log_le_sub_one_of_pos hb
  have hinvlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hb)
  rw [Real.log_inv] at hinvlog
  have hinv : (rootCellLength n)⁻¹ ≤ (n : ℝ) + 1 := by
    rw [rootCellLength_eq_div, inv_div]
    have h₁ : Real.sqrt ((n : ℝ) + 1) ≤ n + 1 := by
      apply Real.sqrt_le_iff.mpr
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      exact ⟨by positivity, by nlinarith⟩
    have h₂ : Real.sqrt (n : ℝ) ≤ n + 1 :=
      (Real.sqrt_le_sqrt (le_add_of_nonneg_right zero_le_one)).trans h₁
    linarith
  rw [abs_le]
  constructor
  · linarith
  · linarith [rootCellLength_le_two n, Nat.cast_nonneg (α := ℝ) n]

theorem log_rootCellLength_geometric_summable :
    Summable (fun y => (1 / 2 : ℝ) ^ y * |Real.log (rootCellLength y)|) := by
  refine geometric_statistic_summable (C := 1) ?_
  simpa only [one_mul] using abs_log_rootCellLength_le

private theorem rootReference_le_defect {m : ℝ} (hm : 0 < m) (y : ℕ) :
    rootReference m y ≤ (1 + (y : ℝ)⁻¹) * rootCellLength y / (2 * m) := by
  cases y with
  | zero =>
      have h := rootReference_zero_le hm
      have heq : (1 + ((0 : ℕ) : ℝ)⁻¹) * rootCellLength 0 / (2 * m) = 1 / m := by
        norm_num [rootCellLength]
        field_simp
      exact h.trans_eq heq.symm
  | succ y =>
      simpa only [one_div] using rootReference_le_cell hm (Nat.succ_pos y)

private theorem geometric_inv_nat_summable :
    Summable (fun y : ℕ => (1 / 2 : ℝ) ^ y * |(y : ℝ)⁻¹|) := by
  apply geometric_statistic_summable (C := 1)
  intro y
  cases y with
  | zero => norm_num
  | succ y =>
      have hy : (1 : ℝ) ≤ (y.succ : ℝ) := by exact_mod_cast Nat.succ_pos y
      rw [abs_of_nonneg (by positivity)]
      have h : ((y.succ : ℕ) : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hy
      linarith

/-- A finite absolute constant controlling the reference output entropy defect. -/
noncomputable def rootReferenceDefectConstant : ℝ :=
  (∑' y : ℕ, (y : ℝ) ^ (-3 / 2 : ℝ)) / 2

private theorem rootReference_inv_expect_le {m : ℝ} (hm : 0 < m) :
    (∑' y : ℕ, rootReference m y * (y : ℝ)⁻¹) ≤ rootReferenceDefectConstant / m := by
  have hsum : Summable (fun y : ℕ => (y : ℝ) ^ (-3 / 2 : ℝ)) :=
    Real.summable_nat_rpow.mpr (by norm_num)
  rw [rootReferenceDefectConstant, div_div, ← tsum_div_const]
  apply (rootReference_statistic_summable hm _ geometric_inv_nat_summable).tsum_le_tsum _
    (hsum.div_const _)
  intro y
  cases y with
  | zero => norm_num
  | succ y =>
      have hy : (0 : ℝ) < (y.succ : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos y)
      calc
        rootReference m y.succ * ((y.succ : ℕ) : ℝ)⁻¹
            ≤ ((1 / Real.sqrt (y.succ : ℝ)) / (2 * m)) * ((y.succ : ℕ) : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_right (rootReference_pos_index_le hm (Nat.succ_pos y))
            (by positivity)
        _ = _ := by
          let r : ℝ := (y.succ : ℝ)
          change (1 / Real.sqrt r / (2 * m)) * r⁻¹ = r ^ (-3 / 2 : ℝ) / (2 * m)
          have hr : 0 < r := hy
          rw [div_mul_eq_mul_div, Real.sqrt_eq_rpow, one_div,
            ← Real.rpow_neg hr.le, ← Real.rpow_neg_one, ← Real.rpow_add hr]
          norm_num

theorem rootReference_entropy_height {m : ℝ} (hm : 0 < m) :
    Real.log (2 * m) - rootReferenceDefectConstant / m ≤
      (∑' y, entropyTerm (rootReference m y)) +
        (∑' y, rootReference m y * Real.log (rootCellLength y)) := by
  let p := rootReferenceLaw m hm
  have he : Summable (fun y => entropyTerm (rootReference m y)) :=
    p.entropySummable
  have hlogwidth := rootReference_statistic_summable hm _ log_rootCellLength_geometric_summable
  have hinv := rootReference_statistic_summable hm _ geometric_inv_nat_summable
  have hm2 : 0 < 2 * m := by positivity
  have hpoint (y : ℕ) :
      Real.log (2 * m) * rootReference m y ≤ entropyTerm (rootReference m y) +
        rootReference m y * Real.log (rootCellLength y) + rootReference m y * (y : ℝ)⁻¹ := by
    let r := rootReference m y
    have hr : 0 ≤ r := rootReference_nonneg hm.le y
    rcases hr.eq_or_lt with h | h
    · simp [show rootReference m y = 0 from h.symm, entropyTerm]
    · have hy : 0 < 1 + (y : ℝ)⁻¹ := by positivity
      have hw := rootCellLength_pos y
      have hlog := Real.log_le_log h (rootReference_le_defect hm y)
      rw [Real.log_div (mul_pos hy hw).ne' hm2.ne', Real.log_mul hy.ne' hw.ne'] at hlog
      have hlog' := Real.log_le_sub_one_of_pos hy
      have hh : Real.log r ≤ Real.log (rootCellLength y) + (y : ℝ)⁻¹ - Real.log (2 * m) := by
        linarith
      have hk := mul_le_mul_of_nonneg_left hh h.le
      change Real.log (2 * m) * r ≤ entropyTerm r + r * Real.log (rootCellLength y) + r * (y : ℝ)⁻¹
      unfold entropyTerm
      nlinarith
  have hsum := (p.hasSum.summable.mul_left (Real.log (2 * m))).tsum_le_tsum hpoint
    ((he.add hlogwidth).add hinv)
  change (∑' y, Real.log (2 * m) * rootReference m y) ≤ _ at hsum
  rw [tsum_mul_left, (rootReference_hasSum_one hm (fun _ hx => poisson_hasSum_one hx)).tsum_eq,
    mul_one, (he.add hlogwidth).tsum_add hinv,
    he.tsum_add hlogwidth] at hsum
  have hdef := rootReference_inv_expect_le hm
  change _ ≤ (∑' y, entropyTerm (rootReference m y)) +
    (∑' y, rootReference m y * Real.log (rootCellLength y)) +
    (∑' y, rootReference m y * (y : ℝ)⁻¹) at hsum
  linarith

private theorem eventually_interval_average_le_of_tendsto {f : ℝ → ℝ} {L : ℝ}
    (hcont : ∀ m : ℝ, ContinuousOn f (Icc 0 m)) (hlim : Tendsto f atTop (𝓝 L))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : ℝ in atTop, (∫ t in (0 : ℝ)..m, f t) / m ≤ L + ε := by
  obtain ⟨B₀, hB₀⟩ := eventually_atTop.mp
    (hlim.eventually (gt_mem_nhds (show L < L + ε / 2 by linarith)))
  let B := max B₀ 1
  have hB : 0 < B := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) (le_max_right _ _)
  have hBf : ∀ t ≥ B, f t ≤ L + ε / 2 := fun t ht =>
    (hB₀ t ((le_max_left _ _).trans ht)).le
  let C := (∫ t in (0 : ℝ)..B, f t) - (L + ε / 2) * B
  have hC : Tendsto (fun m : ℝ => C / m) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using (tendsto_inv_atTop_zero.const_mul C)
  filter_upwards [eventually_ge_atTop B,
    hC.eventually (gt_mem_nhds (show (0 : ℝ) < ε / 2 by positivity))] with m hm hCm
  have hm' : 0 < m := hB.trans_le hm
  have hi₁ : IntervalIntegrable f volume 0 B :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hB.le).2 (hcont B).integrableOn_Icc
  have hi₂ : IntervalIntegrable f volume B m :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hm).2
      (((hcont m).mono (Icc_subset_Icc_left hB.le)).integrableOn_Icc)
  have hi : (∫ t in B..m, f t) ≤ (L + ε / 2) * (m - B) := by
    calc
      _ ≤ ∫ _ in B..m, L + ε / 2 :=
        intervalIntegral.integral_mono_on hm hi₂ intervalIntegrable_const
          (fun t ht => hBf t ht.1)
      _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  rw [← intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂]
  calc
    _ ≤ ((∫ t in (0 : ℝ)..B, f t) + (L + ε / 2) * (m - B)) / m :=
      div_le_div_of_nonneg_right (add_le_add_right hi _) hm'.le
    _ = L + ε / 2 + C / m := by unfold C; field_simp; ring
    _ ≤ L + ε := by linarith

noncomputable def rootCenteredConditionalEntropy (t : ℝ) : ℝ :=
  rootConditionalEntropy t + ∑' y, poissonTrans 0 (t ^ 2) y * Real.log (rootCellLength y)

theorem continuousOn_rootCenteredConditionalEntropy (m : ℝ) :
    ContinuousOn rootCenteredConditionalEntropy (Icc 0 m) :=
  (continuousOn_rootConditionalEntropy m).add
    (continuousOn_root_expectation m _ log_rootCellLength_geometric_summable)

theorem rootCenteredConditionalEntropy_average_eq {m : ℝ} (hm : 0 < m) :
    (∫ t in (0 : ℝ)..m, rootCenteredConditionalEntropy t) / m =
      (∫ t in (0 : ℝ)..m, rootConditionalEntropy t) / m +
        (∑' y, rootReference m y * Real.log (rootCellLength y)) := by
  have h₁ : IntervalIntegrable rootConditionalEntropy volume 0 m :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hm.le).2
      (continuousOn_rootConditionalEntropy m).integrableOn_Icc
  have h₂ : IntervalIntegrable
      (fun t => ∑' y, poissonTrans 0 (t ^ 2) y * Real.log (rootCellLength y)) volume 0 m :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hm.le).2
      (continuousOn_root_expectation m _ log_rootCellLength_geometric_summable).integrableOn_Icc
  unfold rootCenteredConditionalEntropy
  rw [intervalIntegral.integral_add h₁ h₂, add_div,
    rootReference_expectation_exchange hm _ log_rootCellLength_geometric_summable]

/-- Conditional width-entropy convergence gives a sharp lower bound for the reference input. -/
theorem rootReferenceMI_sharp_lower_of_limit {L : ℝ}
    (hlim : Tendsto rootCenteredConditionalEntropy atTop (𝓝 L))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : ℝ in atTop,
      Real.log (2 * m) - L - ε ≤ rootReferenceMI m := by
  have hdef : Tendsto (fun m : ℝ => rootReferenceDefectConstant / m) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using
      (tendsto_inv_atTop_zero.const_mul rootReferenceDefectConstant)
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    eventually_interval_average_le_of_tendsto continuousOn_rootCenteredConditionalEntropy hlim
      (show 0 < ε / 2 by positivity),
    hdef.eventually (gt_mem_nhds (show (0 : ℝ) < ε / 2 by positivity))] with m hm havg herror
  rw [rootCenteredConditionalEntropy_average_eq hm] at havg
  have hheight := rootReference_entropy_height hm
  unfold rootReferenceMI
  linarith

/-- The sharp reference bound transfers to the frozen finite-input supremum. -/
theorem rootReference_sharp_lower_of_limit {L : ℝ}
    (hlim : Tendsto rootCenteredConditionalEntropy atTop (𝓝 L))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : ℝ in atTop,
      Real.log (2 * m) - L - ε ≤ Real.log 2 * dtpcCapacity 0 (m ^ 2) (m ^ 2) := by
  filter_upwards [eventually_gt_atTop (0 : ℝ), rootReferenceMI_sharp_lower_of_limit hlim hε]
    with m hm h
  exact h.trans (rootReferenceMI_le_capacity hm)

theorem rootCenteredConditionalEntropy_eq_jitter (t : ℝ) :
    rootCenteredConditionalEntropy t = poissonJitterEntropy (t ^ 2) := by
  have hwidth (y : ℕ) : rootCellLength y = jitterWidth y := by
    rw [jitterWidth_eq_sqrtCountWidth]
    rfl
  unfold rootCenteredConditionalEntropy rootConditionalEntropy poissonJitterEntropy
  simp only [hwidth]
  rw [show (∑' y, entropyTerm (poissonTrans 0 (t ^ 2) y)) =
      Real.log 2 * ∑' y, negPLogP (poissonTrans 0 (t ^ 2) y) from
    (poisson_entropy_nats_hasSum_of_nonneg (sq_nonneg t)).tsum_eq]

theorem rootCenteredConditionalEntropy_tendsto :
    Tendsto rootCenteredConditionalEntropy atTop (𝓝 ((Real.log (2 * Real.pi) + 1) / 2)) := by
  simpa only [Function.comp_def, ← rootCenteredConditionalEntropy_eq_jitter] using
    poisson_jitter_entropy_tendsto.comp (tendsto_pow_atTop (n := 2) (by decide))

/-- The finite-input peak-only Poisson capacity has the sharp uniform-root lower bound. -/
theorem frozen_capacity_sharp_lower {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : ℝ in atTop,
      Real.log (2 * m) - (Real.log (2 * Real.pi) + 1) / 2 - ε ≤
        Real.log 2 * dtpcCapacity 0 (m ^ 2) (m ^ 2) :=
  rootReference_sharp_lower_of_limit rootCenteredConditionalEntropy_tendsto hε

end PoissonCapacityLemmas
end

section
open scoped BigOperators Topology
open Filter

namespace PoissonCapacityLemmas

open OMA.S_itp_poisson_channel_discrete_capacity_original_square_root

/-- The number of slots in every finite optimizer, divided by the square-root
    peak, diverges along positive integer square-root peaks. -/
theorem eventually_optimizer_support_gt (B : ℝ) :
    ∀ᶠ m : ℕ in atTop, ∀ (k : ℕ) (pts : Fin k → ℝ) (w : ProbDist (Fin k)),
      (∀ i, 0 ≤ pts i ∧ pts i ≤ (m : ℝ)^2) →
      dtpcDiscreteMI 0 k pts w = dtpcCapacity 0 ((m : ℝ)^2) ((m : ℝ)^2) →
      B * (2 * (m : ℝ)) < (k : ℝ) := by
  classical
  by_contra! hbad
  rw [frequently_atTop'] at hbad
  choose M hM k pts w hpts hopt hk using hbad
  have hMtop : Tendsto M atTop atTop := tendsto_atTop_mono (fun n => (hM n).le) tendsto_id
  have hm (n : ℕ) : 0 < M n := (Nat.zero_le n).trans_lt (hM n)
  let H : ℝ := (Real.log (2 * Real.pi) + 1) / 2
  have hlower (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ m : ℕ in atTop, Real.log (2 * (m : ℝ)) - H - ε ≤
        Real.log 2 * dtpcCapacity 0 ((m : ℝ)^2) ((m : ℝ)^2) :=
    tendsto_natCast_atTop_atTop.eventually (frozen_capacity_sharp_lower hε)
  let hx (n : ℕ) (i : Fin (k n)) : 0 ≤ pts n i := (hpts n i).1
  have hflat := tendsto_optimalOutput_flat_of_dual hMtop pts w hx
    (Eventually.of_forall fun n i => (hpts n i).2) (Eventually.of_forall hopt)
    H hlower (fun ε hε => by
      obtain ⟨N, c, hc, h⟩ := poisson_dual_upper hε
      exact ⟨c, hc, N, h.mono fun m h => h.2⟩)
  have hgauss := poissonGaussMix_close_to_uniform_of_output_flat M hMtop pts w hx hflat
  let L : ℕ → ℕ := fun n => 2 * M n
  let z (n : ℕ) (i : Fin (k n)) : ℝ := 2 * Real.sqrt (pts n i)
  have hL_simp (n : ℕ) : (L n : ℝ) = 2 * (M n : ℝ) := by simp [L]
  have hLpos (n : ℕ) : 0 < L n := Nat.mul_pos (by decide) (hm n)
  have hz (n : ℕ) (i : Fin (k n)) : 0 ≤ z n i ∧ z n i ≤ (L n : ℝ) := by
    have ht := Real.sqrt_le_sqrt (hpts n i).2
    rw [Real.sqrt_sq (by positivity : 0 ≤ (M n : ℝ))] at ht
    rw [hL_simp]
    exact ⟨by dsimp [z]; positivity, by dsimp [z]; linarith⟩
  let C : ℝ := Real.exp ((3 / 4 : ℝ) + (H + 1))
  have hl := hMtop.eventually (hlower 1 one_pos)
  have hgrow : ∀ᶠ n in atTop, H + 1 < Real.log (2 * (M n : ℝ)) := by
    have ht : Tendsto (fun n => (M n : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp hMtop
    exact (Real.tendsto_log_atTop.comp (ht.const_mul_atTop (by norm_num))).eventually
      (eventually_gt_atTop (H + 1))
  have hcell : ∀ᶠ n in atTop, ∀ j : ℤ,
      (∑ i, if ⌊z n i⌋ = j then (w n).pmf i else 0) ≤ C / (L n : ℝ) := by
    filter_upwards [hl, hgrow] with n hln hgn j
    let p := poissonRows (pts n) (hx n)
    let A : ℝ := (M n : ℝ)^2
    have hb := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    have hI : countableMI (w n) p = Real.log 2 * dtpcCapacity 0 A A := by
      rw [countableMI_eq_frozen, hopt n]
    have hIpos : 0 < countableMI (w n) p := by
      rw [hI]
      change Real.log (2 * (M n : ℝ)) - H - 1 ≤ Real.log 2 * dtpcCapacity 0 A A at hln
      linarith
    have hCpos : 0 < dtpcCapacity 0 A A := by
      rw [hI] at hIpos
      exact pos_of_mul_pos_right hIpos hb.le
    obtain ⟨j₀, hw₀, hx₀⟩ := exists_positive_atom_of_MI_pos (pts n) (hx n) (w n) hIpos
    have hrow (i : Fin (k n)) :
        countableRelativeEntropy (p i).pmf (mixLaw (w n) p).pmf ≤ countableMI (w n) p := by
      rw [hI]
      exact poisson_relative_le_capacity_of_optimal (pts n) (w n) (hpts n) (hopt n)
        hCpos (hx n i) (hpts n i).2
    have hbound := poissonRootCellMass_le (pts n) (hx n) (w n)
      (poissonOutput_pos (pts n) (hx n) (w n) j₀ hw₀ hx₀)
      (fun i => poissonOutput_crossEntropy_summable (pts n) (hx n) (w n) j₀ hw₀ hx₀ (hx n i))
      hrow
    have hlog : Real.log (L n : ℝ) - (H + 1) ≤ countableMI (w n) p := by
      rw [hL_simp, hI]
      change Real.log (2 * (M n : ℝ)) - H - 1 ≤ Real.log 2 * dtpcCapacity 0 A A at hln
      linarith
    have hLreal : 0 < (L n : ℝ) := by exact_mod_cast hLpos n
    simpa only [C, z, poissonRootCellMass, Finset.sum_filter] using
      poissonRootCellMass_le_div hLreal hlog hbound j
  apply (gaussianMixture_not_tendsto_uniform z (fun n => (w n).pmf) B C (by positivity)
    (Eventually.of_forall hLpos)
    (Eventually.of_forall fun n => by simpa only [hL_simp] using hk n)
    (fun n => (w n).nonneg) (fun n => (w n).sum_one) (Eventually.of_forall hz) hcell)
  simpa only [z, hL_simp] using hgauss


end PoissonCapacityLemmas
end

theorem OMA.solution : type_of% @OMA.S_itp_poisson_channel_discrete_capacity_original_square_root.main :=
  PoissonCapacityLemmas.eventually_optimizer_support_gt
