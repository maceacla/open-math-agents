import OMAStatements.S_itp_finite_state_channel_capacity
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.OfFn
import Mathlib.InformationTheory.KullbackLeibler.Basic
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.Probability.ProbabilityMassFunction.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-! Finite-order Markov inputs for a two-state channel. Adapted from Leonard MacEachern, https://doi.org/10.5281/zenodo.24618290, and from the finite probability lemmas in gokhanmergen/information-theory-problems at revision 36fb580be8e2d1f941e799bd0fb7614e5e044b97. -/

namespace OMA.S_itp_finite_state_channel_capacity

open scoped BigOperators

namespace ProbDist
variable {α β : Type*} [Fintype α] [Fintype β]

noncomputable def uniform [Nonempty α] : ProbDist α where
  pmf := fun _ => (1 : ℝ) / (Fintype.card α : ℝ)
  nonneg := fun _ => by positivity
  sum_one := by
    have hcard : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp [hcard]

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

noncomputable def klDivergence {α : Type*} [Fintype α] (P Q : ProbDist α) : ℝ :=
  ∑ a : α, if P.pmf a ≤ 0 then 0 else P.pmf a * log2 (P.pmf a / Q.pmf a)

def AbsCont {α : Type*} [Fintype α] (P Q : ProbDist α) : Prop :=
  ∀ a : α, Q.pmf a = 0 → P.pmf a = 0

noncomputable def tvDistance {α : Type*} [Fintype α] (P Q : ProbDist α) : ℝ :=
  (1 / 2 : ℝ) * ∑ a : α, |P.pmf a - Q.pmf a|

namespace Known

theorem negPLogP_eq_negMulLog {p : ℝ} (hp : 0 ≤ p) :
    negPLogP p = Real.negMulLog p / Real.log 2 := by
  unfold negPLogP log2 Real.negMulLog
  split_ifs with h
  · have : p = 0 := le_antisymm h hp
    simp [this]
  · ring

/-- Shannon entropy in bits is the natural-log entropy divided by `log 2`. -/
theorem shannonEntropy_eq_sum_negMulLog {α : Type*} [Fintype α] (P : ProbDist α) :
    shannonEntropy P = (∑ a, Real.negMulLog (P.pmf a)) / Real.log 2 := by
  unfold shannonEntropy
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl (fun a _ => negPLogP_eq_negMulLog (P.nonneg a))


theorem klDivergence_self {α : Type*} [Fintype α] (P : ProbDist α) : klDivergence P P = 0 := by
  unfold klDivergence
  refine Finset.sum_eq_zero (fun a _ => ?_)
  split_ifs with h
  · rfl
  · rw [div_self (ne_of_gt (lt_of_not_ge h)), log2, Real.log_one, zero_div, mul_zero]

theorem shannonEntropy_uniform {α : Type*} [Fintype α] [Nonempty α] :
    shannonEntropy (ProbDist.uniform : ProbDist α) = log2 (Fintype.card α) := by
  have hn : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr Fintype.card_pos
  rw [shannonEntropy_eq_sum_negMulLog]
  simp only [ProbDist.uniform, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Real.negMulLog, log2, one_div, Real.log_inv]
  field_simp

end Known

namespace Bridge

section
open scoped ENNReal NNReal
open MeasureTheory ProbabilityTheory
variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]

noncomputable def toPMF (P : ProbDist α) : PMF α :=
  ⟨fun a => ENNReal.ofReal (P.pmf a), by
    convert hasSum_fintype (fun a => ENNReal.ofReal (P.pmf a))
    rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => P.nonneg a), P.sum_one, ENNReal.ofReal_one]⟩

@[simp]
lemma toPMF_apply (P : ProbDist α) (a : α) : toPMF P a = ENNReal.ofReal (P.pmf a) := rfl

noncomputable def toMeasure [MeasurableSpace α] (P : ProbDist α) : Measure α :=
  (toPMF P).toMeasure

instance isProbabilityMeasure_toMeasure [MeasurableSpace α] (P : ProbDist α) :
    IsProbabilityMeasure (toMeasure P) :=
  PMF.toMeasure.isProbabilityMeasure (toPMF P)

@[simp]
lemma toMeasure_singleton [MeasurableSpace α] [MeasurableSingletonClass α]
    (P : ProbDist α) (a : α) :
    toMeasure P {a} = ENNReal.ofReal (P.pmf a) := by
  simp [toMeasure, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton a)]

lemma toMeasure_eq_iff [MeasurableSpace α] [MeasurableSingletonClass α]
    (P Q : ProbDist α) :
    toMeasure P = toMeasure Q ↔ P = Q := by
  constructor
  · intro h
    cases P with | mk pmfP hP0 hP1 =>
    cases Q with | mk pmfQ hQ0 hQ1 =>
    congr
    funext a
    have hsing : ENNReal.ofReal (pmfP a) = ENNReal.ofReal (pmfQ a) := by
      have := congrArg (fun μ : Measure α => μ {a}) h
      simpa [toMeasure_singleton] using this
    exact (ENNReal.ofReal_eq_ofReal_iff (hP0 a) (hQ0 a)).mp hsing
  · intro h; subst h; rfl

lemma toMeasure_absCont_iff [MeasurableSpace α] [DiscreteMeasurableSpace α]
    (P Q : ProbDist α) :
    toMeasure P ≪ toMeasure Q ↔ AbsCont P Q := by
  constructor
  · intro hac a hQ0
    have hQa : toMeasure Q {a} = 0 := by simp [hQ0]
    have hPa : toMeasure P {a} = 0 := hac hQa
    simp only [toMeasure_singleton, ENNReal.ofReal_eq_zero] at hPa
    exact le_antisymm hPa (P.nonneg a)
  · intro hac s hQs
    rw [toMeasure, PMF.toMeasure_apply _ MeasurableSet.of_discrete] at hQs ⊢
    rw [ENNReal.tsum_eq_zero] at hQs ⊢
    intro a
    have hQa := hQs a
    by_cases ha : a ∈ s
    · simp only [Set.indicator_of_mem ha, toPMF_apply, ENNReal.ofReal_eq_zero] at hQa ⊢
      have hQ0 : Q.pmf a = 0 := le_antisymm hQa (Q.nonneg a)
      rw [hac a hQ0]
    · simp [Set.indicator_of_notMem ha]

lemma toMeasure_map [MeasurableSpace α] [DiscreteMeasurableSpace α]
    [MeasurableSpace β] [DiscreteMeasurableSpace β]
    (f : α → β) (P : ProbDist α) :
    toMeasure (P.map f) = (toMeasure P).map f := by
  classical
  ext s _
  rw [Measure.map_apply (measurable_of_countable f) MeasurableSet.of_discrete]
  rw [toMeasure, toMeasure,
    PMF.toMeasure_apply _ MeasurableSet.of_discrete,
    PMF.toMeasure_apply _ MeasurableSet.of_discrete]
  rw [tsum_fintype, tsum_fintype]
  have h1 : ∀ b : β, s.indicator (toPMF (P.map f)) b =
      ∑ a : α, if b ∈ s ∧ f a = b then ENNReal.ofReal (P.pmf a) else 0 := by
    intro b
    by_cases hb : b ∈ s
    · simp only [Set.indicator_of_mem hb, toPMF_apply, ProbDist.map, hb, true_and]
      rw [ENNReal.ofReal_sum_of_nonneg (fun a _ => by split_ifs; exact P.nonneg a; exact le_rfl)]
      refine Finset.sum_congr rfl fun a _ => ?_
      split_ifs <;> simp
    · simp [hb]
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases hfa : f a ∈ s
  · have hmem : a ∈ f ⁻¹' s := hfa
    rw [Set.indicator_of_mem hmem, toPMF_apply, Finset.sum_eq_single (f a)]
    · simp [hfa]
    · intro b _ hne; simp [hne.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  · have hnotmem : a ∉ f ⁻¹' s := hfa
    have hzero : ∀ b : β, ¬ (b ∈ s ∧ f a = b) := fun b ⟨hb, heq⟩ => hfa (heq ▸ hb)
    rw [Set.indicator_of_notMem hnotmem]
    simp [hzero]

lemma klDivergence_eq_toReal_klDiv [MeasurableSpace α] [DiscreteMeasurableSpace α]
    (P Q : ProbDist α) (hac : AbsCont P Q) :
    Real.log 2 * klDivergence P Q =
      (InformationTheory.klDiv (toMeasure P) (toMeasure Q)).toReal := by
  have hμν : toMeasure P ≪ toMeasure Q := (toMeasure_absCont_iff P Q).mpr hac
  have heq_univ : toMeasure P Set.univ = toMeasure Q Set.univ := by simp
  rw [InformationTheory.toReal_klDiv_of_measure_eq hμν heq_univ]
  rw [integral_fintype Integrable.of_finite]
  unfold klDivergence log2
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  have hreal : (toMeasure P).real {a} = P.pmf a := by
    simp [Measure.real, toMeasure_singleton, ENNReal.toReal_ofReal (P.nonneg a)]
  rw [smul_eq_mul, hreal]
  by_cases hPa : P.pmf a ≤ 0
  · have hP0 : P.pmf a = 0 := le_antisymm hPa (P.nonneg a)
    simp [hP0]
  · have hPpos : 0 < P.pmf a := lt_of_not_ge hPa
    have hQpos : 0 < Q.pmf a := lt_of_le_of_ne (Q.nonneg a) (fun h => by
      have := hac a h.symm; linarith)
    simp only [ite_eq_right_iff.mpr (fun h => absurd h hPa)]
    have hrn : ((toMeasure P).rnDeriv (toMeasure Q) a).toReal = P.pmf a / Q.pmf a := by
      have h1 : (toMeasure P).rnDeriv (toMeasure Q) a =
          (toMeasure P {a}) / (toMeasure Q {a}) := by
        have hcount : toMeasure P {a} = (toMeasure P).rnDeriv (toMeasure Q) a * toMeasure Q {a} := by
          have := Measure.setLIntegral_rnDeriv hμν {a}
          rw [lintegral_singleton] at this
          exact this.symm
        have hQne0 : toMeasure Q {a} ≠ 0 := by
          simp [toMeasure_singleton, ENNReal.ofReal_pos.mpr hQpos |>.ne']
        have hQneTop : toMeasure Q {a} ≠ ⊤ := measure_ne_top _ _
        exact (ENNReal.eq_div_iff hQne0 hQneTop).mpr (by rw [mul_comm]; exact hcount.symm)
      rw [h1, toMeasure_singleton, toMeasure_singleton, ENNReal.toReal_div,
        ENNReal.toReal_ofReal (P.nonneg a), ENNReal.toReal_ofReal (Q.nonneg a)]
    have hllr : MeasureTheory.llr (toMeasure P) (toMeasure Q) a =
        Real.log (P.pmf a / Q.pmf a) := by
      rw [MeasureTheory.llr_def]; dsimp only; rw [hrn]
    rw [hllr]
    field_simp [hlog2]

theorem klDivergence_nonneg (P Q : ProbDist α) (hac : AbsCont P Q) :
    0 ≤ klDivergence P Q := by
  let _ : MeasurableSpace α := ⊤
  have _ : DiscreteMeasurableSpace α := ⟨fun _ => trivial⟩
  have h := klDivergence_eq_toReal_klDiv P Q hac
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hnonneg : 0 ≤ Real.log 2 * klDivergence P Q := by
    rw [h]; exact ENNReal.toReal_nonneg
  exact nonneg_of_mul_nonneg_right hnonneg hlog2

theorem klDivergence_eq_zero_iff (P Q : ProbDist α) (hac : AbsCont P Q) :
    klDivergence P Q = 0 ↔ P = Q := by
  let _ : MeasurableSpace α := ⊤
  have _ : DiscreteMeasurableSpace α := ⟨fun _ => trivial⟩
  have hμν : toMeasure P ≪ toMeasure Q := (toMeasure_absCont_iff P Q).mpr hac
  have hfin : InformationTheory.klDiv (toMeasure P) (toMeasure Q) ≠ ⊤ :=
    InformationTheory.klDiv_ne_top hμν (Integrable.of_finite)
  have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  rw [← mul_eq_zero_iff_left hlog2, klDivergence_eq_toReal_klDiv P Q hac,
    ENNReal.toReal_eq_zero_iff]
  simp only [hfin, or_false]
  rw [InformationTheory.klDiv_eq_zero_iff, toMeasure_eq_iff]

theorem klDivergence_map_le (f : α → β) (P Q : ProbDist α) (hac : AbsCont P Q) :
    klDivergence (P.map f) (Q.map f) ≤ klDivergence P Q := by
  let _ : MeasurableSpace α := ⊤
  have _ : DiscreteMeasurableSpace α := ⟨fun _ => trivial⟩
  let _ : MeasurableSpace β := ⊤
  have _ : DiscreteMeasurableSpace β := ⟨fun _ => trivial⟩
  have hμν : toMeasure P ≪ toMeasure Q := (toMeasure_absCont_iff P Q).mpr hac
  have hac_map : AbsCont (P.map f) (Q.map f) := by
    rw [← toMeasure_absCont_iff, toMeasure_map, toMeasure_map]
    exact hμν.map (measurable_of_countable f)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine le_of_mul_le_mul_left ?_ hlog2
  rw [klDivergence_eq_toReal_klDiv _ _ hac_map, klDivergence_eq_toReal_klDiv _ _ hac,
    toMeasure_map, toMeasure_map]
  exact ENNReal.toReal_mono (InformationTheory.klDiv_ne_top hμν Integrable.of_finite)
    (InformationTheory.klDiv_map_le (toMeasure P) (toMeasure Q) (measurable_of_countable f))

lemma absCont_uniform [Nonempty α] (P : ProbDist α) : AbsCont P ProbDist.uniform := by
  intro a h0
  exfalso
  simp [ProbDist.uniform] at h0

lemma klDivergence_uniform [Nonempty α] (P : ProbDist α) :
    klDivergence P ProbDist.uniform = log2 (Fintype.card α : ℝ) - shannonEntropy P := by
  have hcard : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hcard_ne : (Fintype.card α : ℝ) ≠ 0 := ne_of_gt hcard
  have hterm : ∀ a : α,
      (if P.pmf a ≤ 0 then (0 : ℝ) else P.pmf a * log2 (P.pmf a / ProbDist.uniform.pmf a)) =
        P.pmf a * log2 (Fintype.card α : ℝ) - negPLogP (P.pmf a) := by
    intro a
    by_cases hp : P.pmf a ≤ 0
    · have hp0 : P.pmf a = 0 := le_antisymm hp (P.nonneg a)
      simp [hp0, negPLogP]
    · have hpos : 0 < P.pmf a := lt_of_not_ge hp
      simp only [ite_eq_right_iff.mpr (fun h => absurd h hp), negPLogP, ProbDist.uniform, log2]
      rw [one_div, div_inv_eq_mul, Real.log_mul (ne_of_gt hpos) hcard_ne]
      ring
  unfold klDivergence shannonEntropy
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, P.sum_one, one_mul]

theorem shannonEntropy_le_log2_card [Nonempty α] (P : ProbDist α) :
    shannonEntropy P ≤ log2 (Fintype.card α : ℝ) := by
  have h := klDivergence_nonneg P ProbDist.uniform (absCont_uniform P)
  rw [klDivergence_uniform] at h
  linarith

end

lemma log2_mul_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    log2 (x * y) = log2 x + log2 y := by
  unfold log2; rw [Real.log_mul (ne_of_gt hx) (ne_of_gt hy), add_div]

lemma log2_div_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    log2 (x / y) = log2 x - log2 y := by
  unfold log2; rw [Real.log_div (ne_of_gt hx) (ne_of_gt hy), sub_div]

lemma negPLogP_zero : negPLogP 0 = 0 := by simp [negPLogP]

lemma negPLogP_mul {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    negPLogP (p * q) = p * negPLogP q + q * negPLogP p := by
  by_cases hp0 : p ≤ 0
  · have : p = 0 := le_antisymm hp0 hp
    simp [this, negPLogP]
  · by_cases hq0 : q ≤ 0
    · have : q = 0 := le_antisymm hq0 hq
      simp [this, negPLogP]
    · have hppos : 0 < p := lt_of_not_ge hp0
      have hqpos : 0 < q := lt_of_not_ge hq0
      have hpqpos : 0 < p * q := mul_pos hppos hqpos
      simp only [negPLogP, ite_eq_right_iff.mpr (fun h => absurd h (not_le.mpr hpqpos)),
        ite_eq_right_iff.mpr (fun h => absurd h hq0),
        ite_eq_right_iff.mpr (fun h => absurd h hp0)]
      rw [log2_mul_pos hppos hqpos]
      ring



private lemma pinsker_zero_left {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    2 * q ^ 2 ≤ -Real.log (1 - q) := by
  rcases eq_or_lt_of_le hq0 with rfl | hqpos
  · simp
  · let g : ℝ → ℝ := fun t => -Real.log (1 - t) - 2 * t ^ 2
    have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) q,
        HasDerivAt g (1 / (1 - t) - 4 * t) t := by
      intro t ht
      have h1mt : 1 - t ≠ 0 := by linarith [ht.2]
      have h1 : HasDerivAt (fun s : ℝ => 1 - s) (-1 : ℝ) t := by
        simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)
      have h2 : HasDerivAt (fun s : ℝ => Real.log (1 - s)) (-1 / (1 - t)) t := by
        simpa [div_eq_mul_inv, mul_comm] using h1.log h1mt
      have h3 : HasDerivAt (fun s : ℝ => -Real.log (1 - s)) (1 / (1 - t)) t := by
        simpa [neg_div] using h2.fun_neg
      have h4 : HasDerivAt (fun s : ℝ => 2 * s ^ 2) (4 * t) t := by
        have hp : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t ^ 1) t := hasDerivAt_pow 2 t
        have hm := hp.const_mul (2 : ℝ)
        convert hm using 1 <;> first | rfl | ring
      exact h3.fun_sub h4
    have hcont : ContinuousOn g (Set.Icc 0 q) := fun t ht =>
      (hderiv t ht).continuousAt.continuousWithinAt
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g (fun t => 1 / (1 - t) - 4 * t) hqpos
      hcont (fun t ht => hderiv t ⟨le_of_lt ht.1, le_of_lt ht.2⟩)
    have h1mc : 0 < 1 - c := by linarith [hc.2]
    have hge : 0 ≤ 1 / (1 - c) - 4 * c := by
      have hsq : 0 ≤ (1 - 2 * c) ^ 2 := sq_nonneg _
      have heq : 1 / (1 - c) - 4 * c = (1 - 2 * c) ^ 2 / (1 - c) := by
        field_simp [ne_of_gt h1mc]
        ring
      rw [heq]
      exact div_nonneg hsq (le_of_lt h1mc)
    rw [hslope] at hge
    have hdiff : 0 ≤ g q - g 0 := by
      have hqsub : 0 < q - 0 := by linarith
      have hmul := mul_nonneg hge (le_of_lt hqsub)
      rwa [div_mul_cancel₀ _ (ne_of_gt hqsub)] at hmul
    have hg0 : g 0 = 0 := by simp [g]
    dsimp only [g] at hdiff hg0
    linarith


private lemma pinsker_binary_inner {p q : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1) :
    2 * (p - q) ^ 2 ≤
      p * Real.log (p / q) + (1 - p) * Real.log ((1 - p) / (1 - q)) := by
  let f : ℝ → ℝ := fun t =>
    p * (Real.log p - Real.log t) + (1 - p) * (Real.log (1 - p) - Real.log (1 - t)) -
      2 * (p - t) ^ 2
  have hf_eq : ∀ t : ℝ, 0 < t → t < 1 →
      f t = p * Real.log (p / t) + (1 - p) * Real.log ((1 - p) / (1 - t)) - 2 * (p - t) ^ 2 := by
    intro t ht0 ht1
    dsimp only [f]
    rw [Real.log_div (ne_of_gt hp0) (ne_of_gt ht0),
      Real.log_div (ne_of_gt (by linarith)) (ne_of_gt (by linarith))]
  have hfp : f p = 0 := by simp [f]
  have hderiv : ∀ t : ℝ, 0 < t → t < 1 →
      HasDerivAt f ((t - p) * (1 / (t * (1 - t)) - 4)) t := by
    intro t ht0 ht1
    have htne : t ≠ 0 := ne_of_gt ht0
    have h1mtne : 1 - t ≠ 0 := by linarith
    have hlogt : HasDerivAt (fun s : ℝ => Real.log s) t⁻¹ t := Real.hasDerivAt_log htne
    have hterm1 : HasDerivAt (fun s : ℝ => p * (Real.log p - Real.log s)) (p * (0 - t⁻¹)) t :=
      ((hasDerivAt_const t (Real.log p)).fun_sub hlogt).const_mul p
    have h1ms : HasDerivAt (fun s : ℝ => 1 - s) (-1 : ℝ) t := by
      simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)
    have hlog1mt : HasDerivAt (fun s : ℝ => Real.log (1 - s)) (-1 / (1 - t)) t := by
      simpa [div_eq_mul_inv, mul_comm] using h1ms.log h1mtne
    have hterm2 : HasDerivAt (fun s : ℝ => (1 - p) * (Real.log (1 - p) - Real.log (1 - s)))
        ((1 - p) * (0 - (-1 / (1 - t)))) t :=
      ((hasDerivAt_const t (Real.log (1 - p))).fun_sub hlog1mt).const_mul (1 - p)
    have hpms : HasDerivAt (fun s : ℝ => p - s) (-1 : ℝ) t := by
      simpa using (hasDerivAt_const t p).fun_sub (hasDerivAt_id t)
    have hsq : HasDerivAt (fun s : ℝ => (p - s) ^ 2) (2 * (p - t) ^ 1 * (-1)) t :=
      hpms.pow 2
    have hterm3 : HasDerivAt (fun s : ℝ => 2 * (p - s) ^ 2) (2 * (2 * (p - t) ^ 1 * (-1))) t :=
      hsq.const_mul 2
    have hcomb := (hterm1.fun_add hterm2).fun_sub hterm3
    convert hcomb using 1 <;> first | rfl | (field_simp [htne, h1mtne] <;> ring)
  have hfactor_nonneg : ∀ t : ℝ, 0 < t → t < 1 → 0 ≤ 1 / (t * (1 - t)) - 4 := by
    intro t ht0 ht1
    have hprod : 0 < t * (1 - t) := mul_pos ht0 (by linarith)
    have hle : 4 * (t * (1 - t)) ≤ 1 := by nlinarith [sq_nonneg (1 - 2 * t)]
    have h4 : 4 ≤ 1 / (t * (1 - t)) := by
      rw [le_div_iff₀ hprod]
      linarith
    linarith
  have hfq_nonneg : 0 ≤ f q := by
    rcases lt_trichotomy p q with hpq | rfl | hqp
    · have hcont : ContinuousOn f (Set.Icc p q) := fun t ht =>
        (hderiv t (lt_of_lt_of_le hp0 ht.1) (lt_of_le_of_lt ht.2 hq1)).continuousAt.continuousWithinAt
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f
        (fun t => (t - p) * (1 / (t * (1 - t)) - 4)) hpq hcont
        (fun t ht => hderiv t (lt_trans hp0 ht.1) (lt_trans ht.2 hq1))
      have hc0 : 0 < c := lt_trans hp0 hc.1
      have hc1 : c < 1 := lt_trans hc.2 hq1
      have hnonneg : 0 ≤ (c - p) * (1 / (c * (1 - c)) - 4) :=
        mul_nonneg (by linarith [hc.1]) (hfactor_nonneg c hc0 hc1)
      rw [hslope, hfp, sub_zero] at hnonneg
      have hqp_pos : 0 < q - p := by linarith
      have hmul := mul_nonneg hnonneg (le_of_lt hqp_pos)
      rwa [div_mul_cancel₀ _ (ne_of_gt hqp_pos)] at hmul
    · rw [hfp]
    · have hcont : ContinuousOn f (Set.Icc q p) := fun t ht =>
        (hderiv t (lt_of_lt_of_le hq0 ht.1) (lt_of_le_of_lt ht.2 hp1)).continuousAt.continuousWithinAt
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f
        (fun t => (t - p) * (1 / (t * (1 - t)) - 4)) hqp hcont
        (fun t ht => hderiv t (lt_trans hq0 ht.1) (lt_trans ht.2 hp1))
      have hc0 : 0 < c := lt_trans hq0 hc.1
      have hc1 : c < 1 := lt_trans hc.2 hp1
      have hnonpos : (c - p) * (1 / (c * (1 - c)) - 4) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith [hc.2]) (hfactor_nonneg c hc0 hc1)
      rw [hslope, hfp, zero_sub] at hnonpos
      have hpq_pos : 0 < p - q := by linarith
      have hmul := mul_nonpos_of_nonpos_of_nonneg hnonpos (le_of_lt hpq_pos)
      rw [div_mul_cancel₀ _ (ne_of_gt hpq_pos)] at hmul
      linarith
  rw [hf_eq q hq0 hq1] at hfq_nonneg
  linarith


theorem pinsker_bool (P Q : ProbDist Bool) (hac : AbsCont P Q) :
    2 * (P.pmf true - Q.pmf true) ^ 2 ≤ Real.log 2 * klDivergence P Q := by
  set p := P.pmf true
  set q := Q.pmf true
  have hp_false : P.pmf false = 1 - p := by
    have hsum := P.sum_one
    rw [Fintype.sum_bool] at hsum
    linarith
  have hq_false : Q.pmf false = 1 - q := by
    have hsum := Q.sum_one
    rw [Fintype.sum_bool] at hsum
    linarith
  have hp0 : 0 ≤ p := P.nonneg true
  have hp1 : p ≤ 1 := by linarith [P.nonneg false]
  have hq0 : 0 ≤ q := Q.nonneg true
  have hq1 : q ≤ 1 := by linarith [Q.nonneg false]
  have hlog2ne : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  have hkl : Real.log 2 * klDivergence P Q =
      (if p ≤ 0 then 0 else p * Real.log (p / q)) +
      (if 1 - p ≤ 0 then 0 else (1 - p) * Real.log ((1 - p) / (1 - q))) := by
    unfold klDivergence log2
    rw [Fintype.sum_bool, hp_false, hq_false, mul_add]
    congr 1
    · split_ifs
      · ring
      · field_simp [hlog2ne]; rfl
    · split_ifs
      · ring
      · field_simp [hlog2ne]
  rw [hkl]
  rcases eq_or_lt_of_le hp0 with hp_zero | hp_pos
  · -- Case p = 0
    have hq_lt1 : q < 1 := by
      rcases eq_or_lt_of_le hq1 with hq_eq1 | hlt
      · exfalso
        have hQf0 : Q.pmf false = 0 := by linarith
        have hPf0 : P.pmf false = 0 := hac false hQf0
        linarith
      · exact hlt
    rw [← hp_zero]
    simp only [le_refl, ↓reduceIte, sub_zero, zero_add]
    have h1not : ¬ ((1 : ℝ) ≤ 0) := by norm_num
    rw [ite_eq_right_iff.mpr (fun h => absurd h h1not), one_mul,
      Real.log_div one_ne_zero (ne_of_gt (by linarith)), Real.log_one, zero_sub]
    have := pinsker_zero_left hq0 hq_lt1
    linarith [show (0 - q) ^ 2 = q ^ 2 by ring]
  · rcases eq_or_lt_of_le hp1 with hp_one | hp_lt1
    · -- Case p = 1
      have hq_pos : 0 < q := by
        rcases eq_or_lt_of_le hq0 with hq_eq0 | hgt
        · exfalso
          have hPt0 : P.pmf true = 0 := hac true hq_eq0.symm
          linarith
        · exact hgt
      rw [hp_one]
      simp only [sub_self, le_refl, ↓reduceIte, add_zero]
      have h1not : ¬ ((1 : ℝ) ≤ 0) := by norm_num
      rw [ite_eq_right_iff.mpr (fun h => absurd h h1not), one_mul,
        Real.log_div one_ne_zero (ne_of_gt hq_pos), Real.log_one, zero_sub]
      have h := pinsker_zero_left (q := 1 - q) (by linarith) (by linarith)
      have h1m : 1 - (1 - q) = q := by ring
      rw [h1m] at h
      exact h
    · -- Interior case 0 < p < 1
      have hq_pos : 0 < q := by
        rcases eq_or_lt_of_le hq0 with hq_eq0 | hgt
        · exfalso
          have hPt0 : P.pmf true = 0 := hac true hq_eq0.symm
          linarith
        · exact hgt
      have hq_lt1 : q < 1 := by
        rcases eq_or_lt_of_le hq1 with hq_eq1 | hlt
        · exfalso
          have hQf0 : Q.pmf false = 0 := by linarith
          have hPf0 : P.pmf false = 0 := hac false hQf0
          linarith
        · exact hlt
      rw [ite_eq_right_iff.mpr (fun h => absurd h (not_le.mpr hp_pos)),
        ite_eq_right_iff.mpr (fun h => absurd h (not_le.mpr (by linarith)))]
      exact pinsker_binary_inner hp_pos hp_lt1 hq_pos hq_lt1


lemma tvDistance_eq_scheffe_diff {α : Type*} [Fintype α] (P Q : ProbDist α) :
    let f : α → Bool := fun a => decide (Q.pmf a ≤ P.pmf a)
    tvDistance P Q = (P.map f).pmf true - (Q.map f).pmf true := by
  classical
  intro f
  have hPmap : (P.map f).pmf true = ∑ a : α, if Q.pmf a ≤ P.pmf a then P.pmf a else 0 := by
    unfold ProbDist.map
    refine Finset.sum_congr rfl fun a _ => ?_
    simp [f]
  have hQmap : (Q.map f).pmf true = ∑ a : α, if Q.pmf a ≤ P.pmf a then Q.pmf a else 0 := by
    unfold ProbDist.map
    refine Finset.sum_congr rfl fun a _ => ?_
    simp [f]
  have hdiff_zero : ∑ a : α, (P.pmf a - Q.pmf a) = 0 := by
    rw [Finset.sum_sub_distrib, P.sum_one, Q.sum_one, sub_self]
  have hident : ∀ a : α, |P.pmf a - Q.pmf a| + (P.pmf a - Q.pmf a) =
      2 * (if Q.pmf a ≤ P.pmf a then P.pmf a - Q.pmf a else 0) := by
    intro a
    by_cases h : Q.pmf a ≤ P.pmf a
    · simp only [h, ↓reduceIte]
      rw [abs_of_nonneg (by linarith)]
      ring
    · simp only [h, ↓reduceIte]
      rw [abs_of_neg (by linarith)]
      ring
  have hsum : (∑ a : α, |P.pmf a - Q.pmf a|) + ∑ a : α, (P.pmf a - Q.pmf a) =
      2 * ((P.map f).pmf true - (Q.map f).pmf true) := by
    rw [← Finset.sum_add_distrib]
    simp_rw [hident]
    rw [← Finset.mul_sum, hPmap, hQmap, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    split_ifs <;> ring
  rw [hdiff_zero, add_zero] at hsum
  unfold tvDistance
  linarith


lemma absCont_map {α β : Type*} [Fintype α] [Fintype β] (f : α → β)
    (P Q : ProbDist α) (hac : AbsCont P Q) :
    AbsCont (P.map f) (Q.map f) := by
  classical
  intro b hQb
  unfold ProbDist.map at hQb ⊢
  dsimp only at hQb ⊢
  have hall : ∀ a ∈ (Finset.univ : Finset α),
      (if f a = b then Q.pmf a else 0) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => by
      split_ifs; exact Q.nonneg a; exact le_rfl)).mp hQb
  refine Finset.sum_eq_zero fun a ha => ?_
  have hQa := hall a ha
  split_ifs with hfab
  · simp only [hfab, ↓reduceIte] at hQa
    exact hac a hQa
  · rfl


theorem pinsker_inequality {α : Type*} [Fintype α] (P Q : ProbDist α) (hac : AbsCont P Q) :
    2 * (tvDistance P Q) ^ 2 ≤ Real.log 2 * klDivergence P Q := by
  let f : α → Bool := fun a => decide (Q.pmf a ≤ P.pmf a)
  have htv : tvDistance P Q = (P.map f).pmf true - (Q.map f).pmf true :=
    tvDistance_eq_scheffe_diff P Q
  have hbool : 2 * ((P.map f).pmf true - (Q.map f).pmf true) ^ 2 ≤
      Real.log 2 * klDivergence (P.map f) (Q.map f) :=
    pinsker_bool (P.map f) (Q.map f) (absCont_map f P Q hac)
  have hdpi : klDivergence (P.map f) (Q.map f) ≤ klDivergence P Q :=
    klDivergence_map_le f P Q hac
  have hlog2 : 0 ≤ Real.log 2 := le_of_lt (Real.log_pos (by norm_num))
  rw [htv]
  exact le_trans hbool (mul_le_mul_of_nonneg_left hdpi hlog2)



end Bridge

end OMA.S_itp_finite_state_channel_capacity


/-! The rational two-state reset/erasure channel of Leonard MacEachern.
The channel discloses its control bit and discloses or erases its payload bit.
Its state transition and the reveal coin given the new state are factored so
that the erasure-mask law depends only on the controls. -/

open scoped BigOperators

namespace OMA.S_itp_finite_state_channel_capacity.FSC

/-- The four input letters in the order `00`, `01`, `10`, `11`. -/
def input : Bool → Bool → Fin 4
  | false, false => 0
  | false, true => 1
  | true, false => 2
  | true, true => 3

def control (x : Fin 4) : Bool := decide (2 ≤ x.val)

def payload (x : Fin 4) : Bool := decide (x.val % 2 = 1)

@[simp] theorem control_input (a d : Bool) : control (input a d) = a := by
  cases a <;> cases d <;> rfl

@[simp] theorem payload_input (a d : Bool) : payload (input a d) = d := by
  cases a <;> cases d <;> rfl

@[simp] theorem input_control_payload (x : Fin 4) : input (control x) (payload x) = x := by
  fin_cases x <;> rfl

def inputEquiv : (Bool × Bool) ≃ Fin 4 where
  toFun ad := input ad.1 ad.2
  invFun x := (control x, payload x)
  left_inv := by intro ⟨a, d⟩; simp
  right_inv := input_control_payload

/-- For each control, the three output letters are erasure, zero, one. -/
def output : Bool → Option Bool → Fin 6
  | false, none => 0
  | false, some false => 1
  | false, some true => 2
  | true, none => 3
  | true, some false => 4
  | true, some true => 5

def outputControl (y : Fin 6) : Bool := decide (3 ≤ y.val)

def outputPayload (y : Fin 6) : Option Bool :=
  if y.val % 3 = 0 then none else some (decide (y.val % 3 = 2))

def outputMask (y : Fin 6) : Bool := (outputPayload y).isSome

@[simp] theorem outputControl_output (a : Bool) (z : Option Bool) : outputControl (output a z) = a := by
  cases z with
  | none => cases a <;> rfl
  | some d => cases a <;> cases d <;> rfl

@[simp] theorem outputPayload_output (a : Bool) (z : Option Bool) : outputPayload (output a z) = z := by
  cases z with
  | none => cases a <;> rfl
  | some d => cases a <;> cases d <;> rfl

@[simp] theorem outputMask_output (a : Bool) (z : Option Bool) : outputMask (output a z) = z.isSome := by
  simp [outputMask]

@[simp] theorem output_control_payload (y : Fin 6) : output (outputControl y) (outputPayload y) = y := by
  fin_cases y <;> rfl

def outputEquiv : (Bool × Option Bool) ≃ Fin 6 where
  toFun az := output az.1 az.2
  invFun y := (outputControl y, outputPayload y)
  left_inv := by intro ⟨a, z⟩; simp
  right_inv := output_control_payload

/-- `e = true` reveals the payload. -/
def maskSymbol (a d e : Bool) : Fin 6 := output a (if e then some d else none)

@[simp] theorem outputMask_maskSymbol (a d e : Bool) : outputMask (maskSymbol a d e) = e := by
  cases e <;> simp [maskSymbol]

@[simp] theorem outputControl_maskSymbol (a d e : Bool) : outputControl (maskSymbol a d e) = a := by
  simp [maskSymbol]

@[simp] theorem outputPayload_maskSymbol (a d e : Bool) :
    outputPayload (maskSymbol a d e) = (if e then some d else none) := by
  simp [maskSymbol]

theorem maskSymbol_injective (a d : Bool) : Function.Injective (maskSymbol a d) := by
  intro e f h
  simpa using congrArg outputMask h

/-- Transition mass of the next physical state `t` from `s`, given control `a`. -/
noncomputable def stateWeight (a : Bool) (s t : Fin 2) : ℝ :=
  if a then (if t = 1 then 1 else 0)
  else if s = 1 then 1 / 2 else if t = 0 then 1 else 0

/-- Conditional mass of a reveal flag `e` given the new physical state `t`. -/
noncomputable def revealWeight (t : Fin 2) (e : Bool) : ℝ :=
  if t = 1 then (if e then 1 else 0) else 1 / 2

theorem stateWeight_nonneg (a : Bool) (s t : Fin 2) : 0 ≤ stateWeight a s t := by
  cases a <;> fin_cases s <;> fin_cases t <;> norm_num [stateWeight]

theorem revealWeight_nonneg (t : Fin 2) (e : Bool) : 0 ≤ revealWeight t e := by
  fin_cases t <;> cases e <;> norm_num [revealWeight]

@[simp] theorem stateWeight_sum (a : Bool) (s : Fin 2) : ∑ t, stateWeight a s t = 1 := by
  cases a <;> fin_cases s <;> norm_num [Fin.sum_univ_two, stateWeight]

@[simp] theorem revealWeight_sum (t : Fin 2) : ∑ e, revealWeight t e = 1 := by
  fin_cases t <;> norm_num [Fintype.sum_bool, revealWeight]

/-- Conditional distribution of the output symbol given both input bits and the new state. -/
noncomputable def emissionWeight (a d : Bool) (t : Fin 2) (y : Fin 6) : ℝ :=
  ∑ e : Bool, if maskSymbol a d e = y then revealWeight t e else 0

theorem emissionWeight_nonneg (a d : Bool) (t : Fin 2) (y : Fin 6) : 0 ≤ emissionWeight a d t y := by
  exact Finset.sum_nonneg fun e _ => by split <;> first | exact revealWeight_nonneg t e | exact le_rfl

@[simp] theorem emissionWeight_sum (a d : Bool) (t : Fin 2) : ∑ y, emissionWeight a d t y = 1 := by
  unfold emissionWeight
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, revealWeight_sum]

@[simp] theorem emissionWeight_maskSymbol (a d e : Bool) (t : Fin 2) :
    emissionWeight a d t (maskSymbol a d e) = revealWeight t e := by
  simp [emissionWeight, (maskSymbol_injective a d).eq_iff]

theorem emissionWeight_as_mask (a d : Bool) (t : Fin 2) (y : Fin 6) :
    emissionWeight a d t y = if maskSymbol a d (outputMask y) = y then revealWeight t (outputMask y) else 0 := by
  split
  · rename_i h
    conv_lhs => rw [← h]
    exact emissionWeight_maskSymbol a d (outputMask y) t
  · rename_i h
    apply Finset.sum_eq_zero
    intro e _
    apply if_neg
    intro he
    have hmask : e = outputMask y := by simpa using congrArg outputMask he
    exact h (hmask ▸ he)

/-- The explicit catalogue channel, with input/output/state alphabets of size 4/6/2. -/
noncomputable def channel : FiniteStateChannel 4 6 2 where
  step x s := {
    pmf := fun yt => stateWeight (control x) s yt.2 * emissionWeight (control x) (payload x) yt.2 yt.1
    nonneg := fun yt => mul_nonneg (stateWeight_nonneg _ _ _) (emissionWeight_nonneg _ _ _ _)
    sum_one := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      simp_rw [← Finset.mul_sum, emissionWeight_sum, mul_one]
      exact stateWeight_sum _ _ }

theorem step_as_mask (x : Fin 4) (s t : Fin 2) (y : Fin 6) :
    (channel.step x s).pmf (y, t) = if maskSymbol (control x) (payload x) (outputMask y) = y then
      stateWeight (control x) s t * revealWeight t (outputMask y) else 0 := by
  change _ * emissionWeight _ _ _ _ = _
  rw [emissionWeight_as_mask, mul_ite, mul_zero]

@[simp] theorem step_maskSymbol (a d e : Bool) (s t : Fin 2) :
    (channel.step (input a d) s).pmf (maskSymbol a d e, t) = stateWeight a s t * revealWeight t e := by
  simp [step_as_mask]

/-- The entries in the rational transition table on compatible output letters. -/
theorem step_table (a d e : Bool) (s t : Fin 2) :
    (channel.step (input a d) s).pmf (maskSymbol a d e, t) =
      if a then (if t = 1 ∧ e = true then 1 else 0)
      else if s = 0 then (if t = 0 then 1 / 2 else 0)
      else if t = 0 then 1 / 4 else if e then 1 / 2 else 0 := by
  rw [step_maskSymbol]
  cases a <;> cases e <;> fin_cases s <;> fin_cases t <;> norm_num [stateWeight, revealWeight]

@[simp] theorem step_stateMarginal (x : Fin 4) (s t : Fin 2) :
    (channel.step x s).snd.pmf t = stateWeight (control x) s t := by
  change ∑ y, stateWeight (control x) s t * emissionWeight _ _ t y = _
  rw [← Finset.mul_sum, emissionWeight_sum, mul_one]

@[simp] theorem stateReachProb_one (x : Fin 1 → Fin 4) (s t : Fin 2) :
    stateReachProb channel 1 x s t = stateWeight (control (x 0)) s t := by
  simp [stateReachProb, mul_ite]

theorem channel_indecomposable : IsIndecomposable channel := by
  refine ⟨1, by decide, ?_⟩
  intro x
  cases ha : control (x 0) with
  | false =>
    refine ⟨0, ?_⟩
    intro s
    fin_cases s <;> norm_num [ha, stateWeight]
  | true =>
    refine ⟨1, ?_⟩
    intro s
    simp [ha, stateWeight]

/-- Conditional probability of a complete reveal mask, given the controls and initial state. -/
noncomputable def maskTrans : (n : ℕ) → (Fin n → Bool) → (Fin n → Bool) → Fin 2 → ℝ
  | 0, _, _, _ => 1
  | n + 1, a, e, s =>
    ∑ t, stateWeight (a 0) s t * revealWeight t (e 0) * maskTrans n (fun i => a i.succ) (fun i => e i.succ) t

theorem maskTrans_nonneg (n : ℕ) (a e : Fin n → Bool) (s : Fin 2) : 0 ≤ maskTrans n a e s := by
  induction n generalizing s with
  | zero => simp [maskTrans]
  | succ n ih =>
    exact Finset.sum_nonneg fun t _ => mul_nonneg (mul_nonneg (stateWeight_nonneg _ _ _) (revealWeight_nonneg _ _)) (ih _ _ t)

/-- A compatible output has the probability of its reveal mask. Incompatible outputs have mass zero. -/
theorem blockTrans_as_mask (n : ℕ) (x : Fin n → Fin 4) (y : Fin n → Fin 6) (s : Fin 2) :
    blockTrans channel n x y s = if ∀ i, maskSymbol (control (x i)) (payload (x i)) (outputMask (y i)) = y i then
      maskTrans n (fun i => control (x i)) (fun i => outputMask (y i)) s else 0 := by
  classical
  induction n generalizing s with
  | zero => simp [blockTrans, maskTrans]
  | succ n ih =>
    simp only [Fin.forall_fin_succ]
    by_cases h : maskSymbol (control (x 0)) (payload (x 0)) (outputMask (y 0)) = y 0
    · by_cases ht : ∀ i : Fin n, maskSymbol (control (x i.succ)) (payload (x i.succ)) (outputMask (y i.succ)) = y i.succ
      · simp [blockTrans, step_as_mask, ih, maskTrans, h, ht]
      · simp [blockTrans, step_as_mask, ih, h, ht]
    · simp [blockTrans, step_as_mask, h]

/-- In particular, the payloads never enter the law of a specified mask. -/
theorem blockTrans_maskSymbol (n : ℕ) (a d e : Fin n → Bool) (s : Fin 2) :
    blockTrans channel n (fun i => input (a i) (d i)) (fun i => maskSymbol (a i) (d i) (e i)) s = maskTrans n a e s := by
  simp [blockTrans_as_mask]

end OMA.S_itp_finite_state_channel_capacity.FSC



/-! Finite words for the reset/erasure channel. An output word consists of its
control word, its reveal mask, and precisely the payload bits on that mask. -/

open scoped BigOperators

namespace OMA.S_itp_finite_state_channel_capacity.FSC

abbrev Bits (n : ℕ) := Fin n → Bool

/-- Payload assignments on the revealed positions of a fixed mask. -/
abbrev MaskValues {n : ℕ} (e : Bits n) := {i : Fin n // e i = true} → Bool

private abbrev HiddenValues {n : ℕ} (e : Bits n) := {i : Fin n // e i = false} → Bool

def restrictWord {n : ℕ} (e d : Bits n) : MaskValues e := fun i => d i.1

def inputWordEquiv (n : ℕ) : (Fin n → Fin 4) ≃ Bits n × Bits n where
  toFun x := (fun i => control (x i), fun i => payload (x i))
  invFun ad := fun i => input (ad.1 i) (ad.2 i)
  left_inv x := by funext i; simp
  right_inv := by intro ⟨a, d⟩; simp

theorem sum_input_words {n : ℕ} (f : (Fin n → Fin 4) → ℝ) :
    (∑ x, f x) = ∑ a : Bits n, ∑ d : Bits n, f (fun i => input (a i) (d i)) := by
  classical
  calc
    _ = ∑ p : Bits n × Bits n, f (fun i => input (p.1 i) (p.2 i)) :=
      (Fintype.sum_equiv (inputWordEquiv n).symm _ _ (fun _ => rfl)).symm
    _ = _ := Fintype.sum_prod_type _

private def visibleAt {n : ℕ} (e : Bits n) (v : MaskValues e) (i : Fin n) : Option Bool :=
  if h : e i = true then some (v ⟨i, h⟩) else none

def encodeOutput {n : ℕ} (a e : Bits n) (v : MaskValues e) (i : Fin n) : Fin 6 :=
  output (a i) (visibleAt e v i)

@[simp] theorem outputControl_encodeOutput {n : ℕ} (a e : Bits n) (v : MaskValues e) (i : Fin n) :
    outputControl (encodeOutput a e v i) = a i := by simp [encodeOutput]

@[simp] theorem outputMask_encodeOutput {n : ℕ} (a e : Bits n) (v : MaskValues e) (i : Fin n) :
    outputMask (encodeOutput a e v i) = e i := by
  cases hi : e i <;> simp [encodeOutput, visibleAt, hi]

private theorem encodeOutput_bijective (n : ℕ) : Function.Bijective
    (fun w : Σ _ : Bits n, Σ e : Bits n, MaskValues e => encodeOutput w.1 w.2.1 w.2.2) := by
  constructor
  · intro ⟨a, e, v⟩ ⟨b, f, w⟩ h
    change encodeOutput a e v = encodeOutput b f w at h
    have hab : a = b := funext fun i => by
      simpa using congrArg outputControl (congrFun h i)
    subst b
    have hef : e = f := funext fun i => by
      simpa using congrArg outputMask (congrFun h i)
    subst f
    have hvw : v = w := funext fun i => by
      simpa [encodeOutput, visibleAt, i.property] using congrArg outputPayload (congrFun h i.1)
    subst w
    rfl
  · intro y
    refine ⟨⟨fun i => outputControl (y i), fun i => outputMask (y i),
      fun i => (outputPayload (y i.1)).getD false⟩, ?_⟩
    funext i
    refine Eq.trans ?_ (output_control_payload (y i))
    change output (outputControl (y i))
      (if _h : outputMask (y i) = true then some ((outputPayload (y i)).getD false) else none) = _
    congr 1
    cases hy : outputPayload (y i) <;> simp [outputMask, hy]

noncomputable def outputWordEquiv (n : ℕ) :
    (Fin n → Fin 6) ≃ (Σ _ : Bits n, Σ e : Bits n, MaskValues e) :=
  (Equiv.ofBijective _ (encodeOutput_bijective n)).symm

theorem sum_output_words {n : ℕ} (f : (Fin n → Fin 6) → ℝ) :
    (∑ y, f y) = ∑ a : Bits n, ∑ e : Bits n, ∑ v : MaskValues e, f (encodeOutput a e v) := by
  classical
  calc
    (∑ y, f y) =
        ∑ w : (Σ _ : Bits n, Σ e : Bits n, MaskValues e), f (encodeOutput w.1 w.2.1 w.2.2) :=
      (Fintype.sum_equiv (outputWordEquiv n).symm _ _ (fun _ => rfl)).symm
    _ = _ := by simp only [Fintype.sum_sigma]

theorem blockTrans_encode {n : ℕ} (a' d a e : Bits n) (v : MaskValues e) (s : Fin 2) :
    blockTrans channel n (fun i => input (a' i) (d i)) (encodeOutput a e v) s =
      if a' = a then (if restrictWord e d = v then maskTrans n a e s else 0) else 0 := by
  classical
  have hm : (∀ i, maskSymbol (a' i) (d i) (e i) = encodeOutput a e v i) ↔
      a' = a ∧ restrictWord e d = v := by
    constructor
    · intro h
      refine ⟨funext fun i => ?_, funext fun i => ?_⟩
      · simpa using congrArg outputControl (h i)
      · simpa [encodeOutput, visibleAt, restrictWord, i.property] using congrArg outputPayload (h i.1)
    · rintro ⟨rfl, rfl⟩ i
      cases hi : e i <;> simp [maskSymbol, encodeOutput, visibleAt, restrictWord, hi]
  rw [blockTrans_as_mask]
  simp only [control_input, payload_input, outputMask_encodeOutput, hm]
  by_cases ha : a' = a <;> simp [ha]

theorem card_maskValues {n : ℕ} (e : Bits n) :
    Fintype.card (MaskValues e) = 2 ^ Fintype.card {i : Fin n // e i = true} := by
  simp [MaskValues]

private def splitPayload {n : ℕ} (e : Bits n) : Bits n ≃ MaskValues e × HiddenValues e where
  toFun d := (restrictWord e d, fun i => d i.1)
  invFun p i := if h : e i = true then p.1 ⟨i, h⟩ else p.2 ⟨i, by
    cases he : e i <;> simp_all⟩
  left_inv d := by
    funext i
    by_cases h : e i = true <;> simp [restrictWord, h]
  right_inv := by
    intro ⟨v, w⟩
    apply Prod.ext
    · funext i
      simp [restrictWord, i.property]
    · funext i
      simp [i.property]

/-- The restriction of independent fair bits to a fixed mask is uniform. -/
theorem sum_uniform_restrict {n : ℕ} (e : Bits n) (v : MaskValues e) :
    (∑ d : Bits n, if restrictWord e d = v then (1 : ℝ) / Fintype.card (Bits n) else 0) =
      1 / Fintype.card (MaskValues e) := by
  classical
  have hcard : Fintype.card (Bits n) = Fintype.card (MaskValues e) * Fintype.card (HiddenValues e) := by
    simpa only [Fintype.card_prod] using Fintype.card_congr (splitPayload e)
  calc
    _ = ∑ p : MaskValues e × HiddenValues e, if p.1 = v then
        (1 : ℝ) / Fintype.card (Bits n) else 0 :=
      Fintype.sum_equiv (splitPayload e) _ _ (fun _ => rfl)
    _ = _ := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul]
      rw [hcard, Nat.cast_mul]
      have hv : (Fintype.card (MaskValues e) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      have hh : (Fintype.card (HiddenValues e) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      field_simp

end OMA.S_itp_finite_state_channel_capacity.FSC




/-! Finite entropy identities for the reset/erasure channel. All logarithms are in bits.
The slice formulae allow zero total mass. The reference laws in the divergence formulae
need only dominate the support of the first law. -/

namespace OMA.S_itp_finite_state_channel_capacity.FSC

open scoped BigOperators

variable {V A B : Type*} [Fintype V] [Fintype A] [Fintype B]

/-- Entropy contributions of a row with mass `w` and conditional law `P`. -/
theorem entropy_slice_mul (w : ℝ) (hw : 0 ≤ w) (P : ProbDist V) :
    ∑ v, negPLogP (w * P.pmf v) = negPLogP w + w * shannonEntropy P := by
  unfold shannonEntropy
  simp_rw [Bridge.negPLogP_mul hw (P.nonneg _)]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, P.sum_one, one_mul, add_comm]

/-- Among unnormalized nonnegative rows with prescribed sum, the uniform row
maximizes the sum of their entropy contributions. -/
theorem entropy_slice_le [Nonempty V] (q : V → ℝ) (hq : ∀ v, 0 ≤ q v) :
    ∑ v, negPLogP (q v) ≤ negPLogP (∑ v, q v) + (∑ v, q v) * log2 (Fintype.card V) := by
  let w := ∑ v, q v
  have hw : 0 ≤ w := Finset.sum_nonneg fun v _ => hq v
  change _ ≤ negPLogP w + w * _
  rcases hw.eq_or_lt with hw0 | hpos
  · have hz (v : V) : q v = 0 :=
      le_antisymm ((Finset.single_le_sum (f := q) (fun i _ => hq i) (Finset.mem_univ v)).trans
        (le_of_eq hw0.symm)) (hq v)
    simp [hz, ← hw0, Bridge.negPLogP_zero]
  · let P : ProbDist V := {
      pmf := fun v => q v / w
      nonneg := fun v => div_nonneg (hq v) hw
      sum_one := by rw [← Finset.sum_div]; exact div_self hpos.ne' }
    have hfactor (v : V) : w * P.pmf v = q v := by
      change w * (q v / w) = q v
      field_simp [hpos.ne']
    calc
      ∑ v, negPLogP (q v) = ∑ v, negPLogP (w * P.pmf v) := by simp_rw [hfactor]
      _ = negPLogP w + w * shannonEntropy P := entropy_slice_mul w hw P
      _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_left
        (Bridge.shannonEntropy_le_log2_card P) hw) _

/-- A uniform row attains the slice entropy bound even when its total mass is zero. -/
theorem entropy_slice_uniform [Nonempty V] (w : ℝ) (hw : 0 ≤ w) :
    ∑ _v : V, negPLogP (w / (Fintype.card V : ℝ)) =
      negPLogP w + w * log2 (Fintype.card V) := by
  have h := entropy_slice_mul w hw (ProbDist.uniform : ProbDist V)
  rw [Known.shannonEntropy_uniform] at h
  simpa only [ProbDist.uniform, mul_one_div] using h

/-- Excess cross entropy is the catalogue's (support-qualified) KL divergence. -/
theorem klDivergence_eq_crossEntropy_sub (P Q : ProbDist V) (hac : AbsCont P Q) :
    klDivergence P Q = (∑ v, P.pmf v * (-log2 (Q.pmf v))) - shannonEntropy P := by
  unfold klDivergence shannonEntropy
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases hp : P.pmf v ≤ 0
  · have hp0 := le_antisymm hp (P.nonneg v)
    simp [hp0, Bridge.negPLogP_zero]
  · have hp' := lt_of_not_ge hp
    have hq : 0 < Q.pmf v := lt_of_le_of_ne (Q.nonneg v)
      (fun h => hp'.ne' (hac v h.symm))
    simp only [negPLogP, ite_eq_right_iff.mpr (fun h => (hp h).elim),
      Bridge.log2_div_pos hp' hq]
    ring

theorem shannonEntropy_le_crossEntropy (P Q : ProbDist V) (hac : AbsCont P Q) :
    shannonEntropy P ≤ ∑ v, P.pmf v * (-log2 (Q.pmf v)) := by
  exact sub_nonneg.mp ((klDivergence_eq_crossEntropy_sub P Q hac) ▸
    (Bridge.klDivergence_nonneg P Q hac))

theorem shannonEntropy_eq_crossEntropy_iff (P Q : ProbDist V) (hac : AbsCont P Q) :
    shannonEntropy P = ∑ v, P.pmf v * (-log2 (Q.pmf v)) ↔ P = Q := by
  rw [← Bridge.klDivergence_eq_zero_iff P Q hac,
    klDivergence_eq_crossEntropy_sub P Q hac, sub_eq_zero, eq_comm]

theorem shannonEntropy_lt_crossEntropy (P Q : ProbDist V) (hac : AbsCont P Q) (h : P ≠ Q) :
    shannonEntropy P < ∑ v, P.pmf v * (-log2 (Q.pmf v)) :=
  lt_of_le_of_ne (shannonEntropy_le_crossEntropy P Q hac)
    (fun heq => h ((shannonEntropy_eq_crossEntropy_iff P Q hac).mp heq))

/-- Law of a prefix and a conditioned next block. -/
def jointLaw (P : ProbDist A) (K : A → ProbDist B) : ProbDist (A × B) where
  pmf ab := P.pmf ab.1 * (K ab.1).pmf ab.2
  nonneg ab := mul_nonneg (P.nonneg _) ((K _).nonneg _)
  sum_one := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, (K _).sum_one, mul_one, P.sum_one]

theorem shannonEntropy_jointLaw (P : ProbDist A) (K : A → ProbDist B) :
    shannonEntropy (jointLaw P K) =
      shannonEntropy P + ∑ a, P.pmf a * shannonEntropy (K a) := by
  change (∑ ab : A × B, negPLogP (P.pmf ab.1 * (K ab.1).pmf ab.2)) = _
  rw [Fintype.sum_prod_type]
  simp_rw [entropy_slice_mul _ (P.nonneg _) _, Finset.sum_add_distrib]
  rfl

/-- KL chain rule. Conditional rows after a zero-probability prefix may be arbitrary. -/
theorem klDivergence_jointLaw (P Q : ProbDist A) (K L : A → ProbDist B)
    (hPQ : AbsCont P Q) (hKL : ∀ a, P.pmf a ≠ 0 → AbsCont (K a) (L a)) :
    klDivergence (jointLaw P K) (jointLaw Q L) =
      klDivergence P Q + ∑ a, P.pmf a * klDivergence (K a) (L a) := by
  have hac : AbsCont (jointLaw P K) (jointLaw Q L) := by
    intro ⟨a, b⟩ h
    change Q.pmf a * (L a).pmf b = 0 at h
    change P.pmf a * (K a).pmf b = 0
    by_cases ha : P.pmf a = 0
    · simp [ha]
    · rcases mul_eq_zero.mp h with hq | hl
      · exact (ha (hPQ a hq)).elim
      · rw [hKL a ha b hl, mul_zero]
  have hlog (a : A) (b : B) :
      P.pmf a * (K a).pmf b * (-log2 (Q.pmf a * (L a).pmf b)) =
        (K a).pmf b * (P.pmf a * (-log2 (Q.pmf a))) +
        P.pmf a * ((K a).pmf b * (-log2 ((L a).pmf b))) := by
    by_cases ha : P.pmf a = 0
    · simp [ha]
    by_cases hb : (K a).pmf b = 0
    · simp [hb]
    have hq : 0 < Q.pmf a := lt_of_le_of_ne (Q.nonneg _) (fun h => ha (hPQ a h.symm))
    have hl : 0 < (L a).pmf b := lt_of_le_of_ne ((L a).nonneg _)
      (fun h => hb (hKL a ha b h.symm))
    rw [Bridge.log2_mul_pos hq hl]
    ring
  have hs (a : A) :
      ∑ b, P.pmf a * (K a).pmf b * (-log2 (Q.pmf a * (L a).pmf b)) =
        P.pmf a * (-log2 (Q.pmf a)) +
        P.pmf a * ∑ b, (K a).pmf b * (-log2 ((L a).pmf b)) := by
    simp_rw [hlog a]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, (K a).sum_one, one_mul]
  have hrow (a : A) :
      P.pmf a * klDivergence (K a) (L a) =
        P.pmf a * (∑ b, (K a).pmf b * (-log2 ((L a).pmf b))) -
        P.pmf a * shannonEntropy (K a) := by
    by_cases ha : P.pmf a = 0
    · simp [ha]
    · rw [klDivergence_eq_crossEntropy_sub _ _ (hKL a ha), mul_sub]
  rw [klDivergence_eq_crossEntropy_sub _ _ hac, shannonEntropy_jointLaw,
    klDivergence_eq_crossEntropy_sub _ _ hPQ]
  simp only [jointLaw, Fintype.sum_prod_type, hrow, hs, Finset.sum_add_distrib,
    Finset.sum_sub_distrib]
  ring

end OMA.S_itp_finite_state_channel_capacity.FSC



/-!
# Renewal potential for the rational reset/erasure channel

The posterior `x` is the probability that the preceding physical state was
one, conditional on the input controls. Its values include both deterministic
initial states. All logarithms in this file are natural unless stated otherwise.
-/

noncomputable section
open scoped BigOperators
open Set

namespace OMA.S_itp_finite_state_channel_capacity.FSC.Renewal

/-- The posterior after the next control. -/
def next (x : ℝ) (u : Bool) : ℝ := if u then 1 else x / 2

/-- The expected number of disclosed payload bits on the next use. -/
def reward (x : ℝ) (u : Bool) : ℝ := if u then 1 else 1 / 2 + x / 4

theorem next_mem {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (u : Bool) :
    next x u ∈ Icc (0 : ℝ) 1 := by
  cases u
  · change 0 ≤ x / 2 ∧ x / 2 ≤ 1
    constructor <;> linarith [hx.1, hx.2]
  · exact ⟨zero_le_one, le_rfl⟩

def c : ℝ := Real.log 2 / 2

theorem c_pos : 0 < c := div_pos (Real.log_pos (by norm_num)) (by norm_num)

private def term (t x : ℝ) (j : ℕ) : ℝ :=
  t ^ j * Real.exp (c * x * (1 - (1 / 2 : ℝ) ^ j))

private theorem term_zero (t x : ℝ) : term t x 0 = 1 := by simp [term]

private theorem term_nonneg {t : ℝ} (ht : 0 ≤ t) (x : ℝ) (j : ℕ) : 0 ≤ term t x j :=
  mul_nonneg (pow_nonneg ht j) (Real.exp_pos _).le

theorem half_pow_mem (j : ℕ) : (1 / 2 : ℝ) ^ j ∈ Icc (0 : ℝ) 1 :=
  ⟨pow_nonneg (by norm_num) _, pow_le_one₀ (by norm_num) (by norm_num)⟩

private theorem mul_mem_unit {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    x * y ∈ Icc (0 : ℝ) 1 := by
  refine ⟨mul_nonneg hx.1 hy.1, ?_⟩
  calc x * y ≤ 1 * y := mul_le_mul_of_nonneg_right hx.2 hy.1
    _ ≤ 1 := by simpa using hy.2

private def bound (j : ℕ) : ℝ := (3 / 4 : ℝ) ^ j * Real.exp c

private theorem bound_summable : Summable bound :=
  (summable_geometric_of_lt_one (show (0 : ℝ) ≤ 3 / 4 by norm_num)
    (by norm_num)).mul_right (Real.exp c)

private theorem term_bound {t x : ℝ} (ht : t ∈ Icc (0 : ℝ) (3 / 4)) (hx : x ∈ Icc (0 : ℝ) 1)
    (j : ℕ) : ‖term t x j‖ ≤ bound j := by
  rw [Real.norm_eq_abs, abs_of_nonneg (term_nonneg ht.1 x j)]
  apply mul_le_mul (pow_le_pow_left₀ ht.1 ht.2 j) _ (Real.exp_pos _).le (by positivity)
  apply Real.exp_le_exp.mpr
  have hprod : x * (1 - (1 / 2 : ℝ) ^ j) ≤ 1 := by
    exact (mul_mem_unit hx ⟨sub_nonneg.mpr (half_pow_mem j).2, by linarith [(half_pow_mem j).1]⟩).2
  calc
    c * x * (1 - (1 / 2 : ℝ) ^ j) = c * (x * (1 - (1 / 2 : ℝ) ^ j)) := mul_assoc _ _ _
    _ ≤ c * 1 := mul_le_mul_of_nonneg_left hprod c_pos.le
    _ = c := mul_one _

private theorem term_summable {t x : ℝ} (ht : t ∈ Icc (0 : ℝ) (3 / 4)) (hx : x ∈ Icc (0 : ℝ) 1) :
    Summable (term t x) :=
  bound_summable.of_norm_bounded (term_bound ht hx)

private def normalization (t : ℝ) : ℝ := Real.exp c * t * ∑' j, term t 1 j

private theorem normalization_continuous : ContinuousOn normalization (Icc (0 : ℝ) (3 / 4)) := by
  have ht : ContinuousOn (fun t : ℝ => ∑' j, term t 1 j) (Icc (0 : ℝ) (3 / 4)) :=
    continuousOn_tsum (fun j => by unfold term; fun_prop) bound_summable
      (fun j t ht => term_bound ht ⟨zero_le_one, le_rfl⟩ j)
  exact (continuousOn_const.mul continuousOn_id).mul ht

private theorem one_le_normalization_three_quarters : 1 ≤ normalization (3 / 4) := by
  have ht : (3 / 4 : ℝ) ∈ Icc (0 : ℝ) (3 / 4) := ⟨by norm_num, le_rfl⟩
  have hge : ∀ j : ℕ, (3 / 4 : ℝ) ^ j ≤ term (3 / 4) 1 j := by
    intro j
    have h : 0 ≤ c * 1 * (1 - (1 / 2 : ℝ) ^ j) :=
      mul_nonneg (by simpa using c_pos.le) (sub_nonneg.mpr (half_pow_mem j).2)
    exact le_mul_of_one_le_right (by positivity) (by simpa using (Real.exp_le_exp.mpr h))
  have hs := (summable_geometric_of_lt_one ht.1 (by norm_num : (3 / 4 : ℝ) < 1)).tsum_le_tsum
    hge (term_summable ht ⟨zero_le_one, le_rfl⟩)
  rw [tsum_geometric_of_lt_one ht.1 (by norm_num)] at hs
  norm_num at hs
  have he : 1 ≤ Real.exp c := by simpa using (Real.exp_le_exp.mpr c_pos.le)
  unfold normalization
  calc 1 ≤ (1 : ℝ) * (3 / 4) * 4 := by norm_num
    _ ≤ Real.exp c * (3 / 4) * ∑' j, term (3 / 4) 1 j :=
      mul_le_mul (mul_le_mul_of_nonneg_right he (by norm_num)) hs (by norm_num) (by positivity)

private theorem exists_root : ∃ t : ℝ, 0 < t ∧ t ≤ 3 / 4 ∧ normalization t = 1 := by
  have hz : normalization 0 = 0 := by simp [normalization]
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc (show (0 : ℝ) ≤ 3 / 4 by norm_num)
    normalization_continuous (show 1 ∈ Icc (normalization 0) (normalization (3 / 4)) from
      ⟨by rw [hz]; norm_num, one_le_normalization_three_quarters⟩)
  refine ⟨t, lt_of_le_of_ne ht.1 ?_, ht.2, he⟩
  rintro rfl
  linarith

/-- A normalized geometric weight for continuations. -/
def a : ℝ := Classical.choose exists_root

theorem a_pos : 0 < a := (Classical.choose_spec exists_root).1

theorem a_le_three_quarters : a ≤ 3 / 4 := (Classical.choose_spec exists_root).2.1

theorem a_lt_one : a < 1 := lt_of_le_of_lt a_le_three_quarters (by norm_num)

private theorem a_mem : a ∈ Icc (0 : ℝ) (3 / 4) := ⟨a_pos.le, a_le_three_quarters⟩

/-- Weight of a reset, which discloses the payload with certainty. -/
def b : ℝ := Real.exp c * a

theorem b_pos : 0 < b := mul_pos (Real.exp_pos _) a_pos

/-- The rate constant in nats per use. -/
def capacityNat : ℝ := c - Real.log a

theorem capacityNat_pos : 0 < capacityNat := sub_pos.mpr
  (lt_trans (Real.log_neg a_pos a_lt_one) c_pos)

/-- The eigenfunction, normalized to one at a reset. -/
def potential (x : ℝ) : ℝ := b * ∑' j, term a x j

@[simp] theorem potential_one : potential 1 = 1 := (Classical.choose_spec exists_root).2.2

theorem continuousOn_potential : ContinuousOn potential (Icc (0 : ℝ) 1) := by
  apply continuousOn_const.mul
  exact continuousOn_tsum (fun j => by unfold term; fun_prop) bound_summable
    (fun j x hx => term_bound a_mem hx j)

theorem b_le_potential {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : b ≤ potential x := by
  have h := (term_summable a_mem hx).le_tsum 0 (fun j _ => term_nonneg a_pos.le x j)
  rw [term_zero] at h
  exact le_mul_of_one_le_right b_pos.le h

theorem potential_pos {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : 0 < potential x :=
  lt_of_lt_of_le b_pos (b_le_potential hx)

theorem potential_le_one {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : potential x ≤ 1 := by
  rw [← potential_one]
  apply mul_le_mul_of_nonneg_left _ b_pos.le
  apply (term_summable a_mem hx).tsum_le_tsum _ (term_summable a_mem ⟨zero_le_one, le_rfl⟩)
  intro j
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg a_pos.le j)
  exact Real.exp_le_exp.mpr <| mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hx.2 c_pos.le) (sub_nonneg.mpr (half_pow_mem j).2)

theorem abs_log_potential_le {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |Real.log (potential x)| ≤ -Real.log b := by
  rw [abs_of_nonpos (Real.log_nonpos (potential_pos hx).le (potential_le_one hx))]
  exact neg_le_neg (Real.log_le_log b_pos (b_le_potential hx))

private theorem term_succ (t x : ℝ) (j : ℕ) :
    term t x (j + 1) = (t * Real.exp (c * x / 2)) * term t (x / 2) j := by
  unfold term
  rw [pow_succ, pow_succ]
  have he : c * x * (1 - (1 / 2 : ℝ) ^ j * (1 / 2)) =
      c * x / 2 + c * (x / 2) * (1 - (1 / 2 : ℝ) ^ j) := by ring
  rw [he, Real.exp_add]
  ring

/-- The first term of the series is a reset. All subsequent terms start with a zero. -/
theorem potential_rec {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    potential x = b + a * Real.exp (c * x / 2) * potential (x / 2) := by
  have h : HasSum (fun j => term a x (j + 1))
      ((a * Real.exp (c * x / 2)) * ∑' j, term a (x / 2) j) := by
    simpa only [term_succ] using
      (term_summable a_mem (show x / 2 ∈ Icc (0 : ℝ) 1 from next_mem hx false)).hasSum.mul_left
        (a * Real.exp (c * x / 2))
  have hh := (HasSum.zero_add (f := term a x) h).tsum_eq
  unfold potential
  rw [hh, term_zero]
  ring

/-- The Gibbs conditional probabilities for the two controls. -/
def prob (x : ℝ) (u : Bool) : ℝ :=
  if u then b / potential x
  else a * Real.exp (c * x / 2) * potential (x / 2) / potential x

theorem prob_pos {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (u : Bool) : 0 < prob x u := by
  cases u
  · exact div_pos (mul_pos (mul_pos a_pos (Real.exp_pos _)) (potential_pos (next_mem hx false)))
      (potential_pos hx)
  · exact div_pos b_pos (potential_pos hx)

theorem prob_add {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : prob x false + prob x true = 1 := by
  simp only [prob, Bool.false_eq_true, ↓reduceIte]
  rw [← add_div, add_comm, ← potential_rec hx, div_self (potential_pos hx).ne']

theorem sum_prob {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : ∑ u : Bool, prob x u = 1 := by
  simpa only [Fintype.sum_bool, add_comm] using prob_add hx

theorem b_le_prob_true {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : b ≤ prob x true := by
  apply (le_div_iff₀ (potential_pos hx)).mpr
  simpa using mul_le_mul_of_nonneg_left (potential_le_one hx) b_pos.le

theorem continuousOn_prob (u : Bool) :
    ContinuousOn (fun x => prob x u) (Icc (0 : ℝ) 1) := by
  cases u
  · have hv : ContinuousOn (fun x => potential (x / 2)) (Icc (0 : ℝ) 1) :=
      continuousOn_potential.comp (by fun_prop) (fun _ hx => next_mem hx false)
    apply ContinuousOn.div _ continuousOn_potential (fun _ hx => (potential_pos hx).ne')
    exact (show ContinuousOn (fun x : ℝ => a * Real.exp (c * x / 2)) _ by fun_prop).mul hv
  · exact continuousOn_const.div continuousOn_potential (fun _ hx => (potential_pos hx).ne')

/-- The logarithmic Bellman equation on each positive branch. -/
theorem log_prob {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (u : Bool) :
    Real.log (prob x u) = Real.log 2 * reward x u - capacityNat +
      Real.log (potential (next x u)) - Real.log (potential x) := by
  cases u
  · have ha := a_pos.ne'
    have he := (Real.exp_pos (c * x / 2)).ne'
    have hv : potential (x / 2) ≠ 0 := (potential_pos (next_mem hx false)).ne'
    change Real.log (a * Real.exp (c * x / 2) * potential (x / 2) / potential x) = _
    rw [Real.log_div (mul_ne_zero (mul_ne_zero ha he) hv) (potential_pos hx).ne',
      Real.log_mul (mul_ne_zero ha he) hv, Real.log_mul ha he, Real.log_exp]
    simp only [reward, next, Bool.false_eq_true, ↓reduceIte, capacityNat, c]
    ring
  · change Real.log (b / potential x) = _
    rw [Real.log_div b_pos.ne' (potential_pos hx).ne']
    rw [show Real.log b = c + Real.log a by unfold b; rw [Real.log_mul (Real.exp_pos c).ne' a_pos.ne', Real.log_exp]]
    simp only [reward, next,
      ↓reduceIte, potential_one, Real.log_one, capacityNat, c]
    ring

/-- Starting immediately after a reset, `q n` is the probability of exactly
`n` zeros before the next reset. Thus the inter-renewal distance is `n+1`. -/
def q (n : ℕ) : ℝ :=
  (b * Real.exp c) * a ^ n * Real.exp (-c * (1 / 2 : ℝ) ^ n)

private theorem q_eq_term (n : ℕ) : q n = b * term a 1 n := by
  unfold q term
  simp only [mul_one]
  rw [show c * (1 - (1 / 2 : ℝ) ^ n) = c + (-c * (1 / 2 : ℝ) ^ n) by ring,
    Real.exp_add]
  ring

theorem hasSum_q : HasSum q 1 := by
  have h := (term_summable a_mem (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 from
    ⟨zero_le_one, le_rfl⟩)).hasSum.mul_left b
  change HasSum (fun n => b * term a 1 n) (potential 1) at h
  rw [potential_one] at h
  simpa only [funext q_eq_term] using h

theorem q_pos (n : ℕ) : 0 < q n :=
  mul_pos (mul_pos (mul_pos b_pos (Real.exp_pos _)) (pow_pos a_pos _)) (Real.exp_pos _)

/-- The return weights have the paper's exponent, with distance `n+1`. -/
theorem log_q (n : ℕ) : Real.log (q n) =
    Real.log 2 * (((n : ℝ) + 1) / 2 + 1 - (1 / 2 : ℝ) ^ (n + 1)) -
      ((n : ℝ) + 1) * capacityNat := by
  unfold q
  have he := (Real.exp_pos c).ne'
  have hbe := mul_ne_zero b_pos.ne' he
  have hp := pow_ne_zero n a_pos.ne'
  rw [Real.log_mul (mul_ne_zero hbe hp) (Real.exp_pos _).ne', Real.log_mul hbe hp,
    Real.log_mul b_pos.ne' he, Real.log_pow, Real.log_exp, Real.log_exp]
  unfold b
  rw [Real.log_mul he a_pos.ne', Real.log_exp, pow_succ]
  unfold capacityNat c
  ring

theorem hasSum_cycle_weights : HasSum
    (fun n : ℕ => Real.exp (Real.log 2 * (((n : ℝ) + 1) / 2 + 1 - (1 / 2 : ℝ) ^ (n + 1)) -
      ((n : ℝ) + 1) * capacityNat)) 1 := by
  simpa only [← log_q, Real.exp_log (q_pos _)] using hasSum_q

theorem scaled_half_pow_mem {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (n : ℕ) :
    x * (1 / 2 : ℝ) ^ n ∈ Icc (0 : ℝ) 1 :=
  mul_mem_unit hx (half_pow_mem n)

private theorem cancel_middle (A V D B : ℝ) (hV : V ≠ 0) :
    A * V / D * (B / V) = A * B / D := by
  simp only [div_eq_mul_inv]
  calc A * V * D⁻¹ * (B * V⁻¹) = A * B * D⁻¹ * (V * V⁻¹) := by ring
    _ = A * B * D⁻¹ := by rw [mul_inv_cancel₀ hV, mul_one]

private theorem term_succ_last (t x : ℝ) (n : ℕ) :
    term t x (n + 1) =
      term t x n * (t * Real.exp (c * (x * (1 / 2 : ℝ) ^ n) / 2)) := by
  unfold term
  rw [pow_succ, pow_succ]
  have he : c * x * (1 - (1 / 2 : ℝ) ^ n * (1 / 2)) =
      c * x * (1 - (1 / 2 : ℝ) ^ n) + c * (x * (1 / 2 : ℝ) ^ n) / 2 := by ring
  rw [he, Real.exp_add]
  ring

/-- The intermediate values of the potential cancel along any all-zero word. -/
theorem zero_product {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (n : ℕ) :
    ∏ i ∈ Finset.range n, prob (x * (1 / 2 : ℝ) ^ i) false =
      a ^ n * Real.exp (c * x * (1 - (1 / 2 : ℝ) ^ n)) *
        potential (x * (1 / 2 : ℝ) ^ n) / potential x := by
  change _ = term a x n * potential (x * (1 / 2 : ℝ) ^ n) / potential x
  induction n with
  | zero => simp [term_zero, (potential_pos hx).ne']
  | succ n ih =>
    rw [Finset.prod_range_succ, ih, term_succ_last]
    have hpost : x * (1 / 2 : ℝ) ^ (n + 1) = (x * (1 / 2 : ℝ) ^ n) / 2 := by
      rw [pow_succ]
      ring
    rw [hpost]
    simp only [prob, Bool.false_eq_true, ↓reduceIte]
    rw [cancel_middle _ _ _ _ (potential_pos (scaled_half_pow_mem hx n)).ne']
    ring

/-- Finite-product form of the return probability, including immediate returns. -/
theorem firstReturn_product (n : ℕ) :
    (∏ i ∈ Finset.range n, prob ((1 / 2 : ℝ) ^ i) false) *
      prob ((1 / 2 : ℝ) ^ n) true = q n := by
  have h := zero_product (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 from ⟨zero_le_one, le_rfl⟩) n
  simp only [one_mul, potential_one, div_one] at h
  rw [h, q_eq_term]
  change term a 1 n * potential ((1 / 2 : ℝ) ^ n) * (b / potential ((1 / 2 : ℝ) ^ n)) =
    b * term a 1 n
  rw [mul_comm b (term a 1 n)]
  simpa only [div_one] using
    cancel_middle (term a 1 n) (potential ((1 / 2 : ℝ) ^ n)) 1 b (potential_pos (half_pow_mem n)).ne'

end OMA.S_itp_finite_state_channel_capacity.FSC.Renewal



/-! For a fixed control block, the expected number of revealed payload bits is
the sum of the one-step rewards computed from the physical state posterior.
The calculation starts from either state, or any mixture of the two. -/

noncomputable section
open scoped BigOperators

namespace OMA.S_itp_finite_state_channel_capacity.FSC

/-- Number of revealed bits in the mask. -/
def revealCount (n : ℕ) (e : Fin n → Bool) : ℝ :=
  ∑ i, if e i then 1 else 0

@[simp] theorem revealCount_cons {n : ℕ} (b : Bool) (e : Fin n → Bool) :
    revealCount (n + 1) (Fin.cons b e) = (if b then 1 else 0) + revealCount n e := by
  simp only [revealCount, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]

/-- Total reward inferred from the controls, starting with state-one probability `x`. -/
def rewardSum : (n : ℕ) → ℝ → (Fin n → Bool) → ℝ
  | 0, _, _ => 0
  | n + 1, x, a =>
    Renewal.reward x (a 0) + rewardSum n (Renewal.next x (a 0)) (fun i => a i.succ)

private theorem sum_masks_cons {n : ℕ} (f : (Fin (n + 1) → Bool) → ℝ) :
    ∑ e, f e = ∑ b : Bool, ∑ t : Fin n → Bool, f (Fin.cons b t) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.consEquiv fun _ => Bool) _ _ (fun _ => rfl)).symm

/-- The channel's mask law is normalized under each initial state. -/
@[simp] theorem maskTrans_sum (n : ℕ) (a : Fin n → Bool) (s : Fin 2) :
    ∑ e, maskTrans n a e s = 1 := by
  induction n generalizing s with
  | zero => simp [maskTrans]
  | succ n ih =>
    rw [sum_masks_cons, Fintype.sum_bool]
    simp only [maskTrans, Fin.cons_zero, Fin.cons_succ, Fin.sum_univ_two,
      Finset.sum_add_distrib, ← Finset.mul_sum, ih, mul_one]
    cases ha : a 0 <;> fin_cases s <;> norm_num [stateWeight, revealWeight]

/-- The expected count evaluated directly using the physical channel. -/
def maskExpected (n : ℕ) (a : Fin n → Bool) (s : Fin 2) : ℝ :=
  ∑ e, maskTrans n a e s * revealCount n e

private theorem sum_weighted_count (n : ℕ) (a : Fin n → Bool) (s : Fin 2) (c d : ℝ) :
    (∑ e, (c * maskTrans n a e s) * (d + revealCount n e)) =
      c * (d + maskExpected n a s) := by
  calc
    _ = ∑ e, (c * d * maskTrans n a e s + c * (maskTrans n a e s * revealCount n e)) := by
      apply Finset.sum_congr rfl
      intro e _
      ring
    _ = _ := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, maskTrans_sum, mul_one, maskExpected]
      ring

private theorem maskExpected_succ (n : ℕ) (a : Fin (n + 1) → Bool) (s : Fin 2) :
    maskExpected (n + 1) a s = ∑ t, stateWeight (a 0) s t *
      (revealWeight t true + maskExpected n (fun i => a i.succ) t) := by
  change (∑ e, maskTrans (n + 1) a e s * revealCount (n + 1) e) = _
  rw [sum_masks_cons, Fintype.sum_bool]
  simp only [maskTrans, Fin.cons_zero, Fin.cons_succ, revealCount_cons, Fin.sum_univ_two,
    add_mul, Finset.sum_add_distrib, sum_weighted_count]
  norm_num [revealWeight]
  ring

/-- Mixing over initial states is equivalent to initializing the posterior
with their state-one probability. The affine identity holds for all real `x`. -/
theorem expected_reveals_mix (n : ℕ) (x : ℝ) (a : Fin n → Bool) :
    (1 - x) * maskExpected n a 0 + x * maskExpected n a 1 = rewardSum n x a := by
  induction n generalizing x with
  | zero => simp [maskExpected, revealCount, rewardSum]
  | succ n ih =>
    simp only [maskExpected_succ, rewardSum]
    rw [← ih (x := Renewal.next x (a 0)) (a := fun i => a i.succ)]
    cases ha : a 0 <;>
      norm_num [stateWeight, revealWeight, Fin.sum_univ_two, Renewal.reward, Renewal.next] <;>
      ring

/-- Expected payload bits in the physical channel from each deterministic initial state. -/
theorem expected_reveals (n : ℕ) (a : Fin n → Bool) (s : Fin 2) :
    (∑ e, maskTrans n a e s * revealCount n e) =
      rewardSum n (if s = 1 then 1 else 0) a := by
  fin_cases s
  · simpa [maskExpected] using (expected_reveals_mix n 0 a)
  · simpa [maskExpected] using (expected_reveals_mix n 1 a)

/-- Increasing the initial posterior can increase the total disclosure by at
most half the increase in the posterior, uniformly in the word's length. -/
private theorem rewardSum_bounds (n : ℕ) (a : Fin n → Bool) {x y : ℝ} (hxy : x ≤ y) :
    0 ≤ rewardSum n y a - rewardSum n x a ∧
      rewardSum n y a - rewardSum n x a ≤ (y - x) / 2 := by
  induction n generalizing x y with
  | zero =>
    simp only [rewardSum, sub_self, le_refl, true_and]
    linarith
  | succ n ih =>
    cases ha : a 0 with
    | false =>
      have ht := ih (a := fun i => a i.succ) (x := x / 2) (y := y / 2) (by linarith)
      simp [rewardSum, ha, Renewal.reward, Renewal.next]
      constructor <;> linarith [ht.1, ht.2]
    | true =>
      simp only [rewardSum, ha, Renewal.reward, Renewal.next, ↓reduceIte, sub_self,
        le_refl, true_and]
      linarith

theorem rewardSum_mono (n : ℕ) (a : Fin n → Bool) {x y : ℝ} (hxy : x ≤ y) :
    rewardSum n x a ≤ rewardSum n y a :=
  sub_nonneg.mp (rewardSum_bounds n a hxy).1

theorem rewardSum_sub_le (n : ℕ) (a : Fin n → Bool) {x y : ℝ} (hxy : x ≤ y) :
    rewardSum n y a - rewardSum n x a ≤ (y - x) / 2 :=
  (rewardSum_bounds n a hxy).2

end OMA.S_itp_finite_state_channel_capacity.FSC



/-!
# Block mutual information of the reset/erasure channel

At fixed controls and reveal mask, the output specifies the payload on exactly the
revealed coordinates.  Summation on these fibres separates the information in
the controls from the entropy of the disclosed payload.  Taking all payloads
independently fair attains the cardinality bound on each fibre simultaneously.
-/

open scoped BigOperators

namespace OMA.S_itp_finite_state_channel_capacity.FSC

variable {n : ℕ}

/-- The law of a block of controls after projecting out the payload bits. -/
noncomputable def inputControlLaw (P : ProbDist (Fin n → Fin 4)) : ProbDist (Bits n) :=
  P.map (fun x i => control (x i))

theorem inputControlLaw_pmf (P : ProbDist (Fin n → Fin 4)) (a : Bits n) :
    (inputControlLaw P).pmf a = ∑ d : Bits n, P.pmf (fun i => input (a i) (d i)) := by
  classical
  unfold inputControlLaw ProbDist.map
  dsimp only
  rw [sum_input_words]
  simp only [control_input]
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hba
    simp [hba]
  · simp

private theorem sum_fair_payload_mass (n : ℕ) (w : ℝ) :
    (∑ _d : Bits n, w / Fintype.card (Bits n)) = w := by
  classical
  have hc : (Fintype.card (Bits n) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

/-- Attach an independent block of fair payload bits to the control distribution. -/
noncomputable def fairPayloadInput (A : ProbDist (Bits n)) : ProbDist (Fin n → Fin 4) where
  pmf x := A.pmf (fun i => control (x i)) / Fintype.card (Bits n)
  nonneg x := div_nonneg (A.nonneg _) (Nat.cast_nonneg _)
  sum_one := by
    classical
    rw [sum_input_words]
    simpa only [control_input, sum_fair_payload_mass] using A.sum_one

@[simp] theorem fairPayloadInput_pmf (A : ProbDist (Bits n)) (a d : Bits n) :
    (fairPayloadInput A).pmf (fun i => input (a i) (d i)) =
      A.pmf a / Fintype.card (Bits n) := by simp [fairPayloadInput]

@[simp] theorem inputControlLaw_fairPayloadInput (A : ProbDist (Bits n)) :
    inputControlLaw (fairPayloadInput A) = A := by
  classical
  have hpmf : (inputControlLaw (fairPayloadInput A)).pmf = A.pmf := by
    funext a
    rw [inputControlLaw_pmf]
    simp only [fairPayloadInput_pmf, sum_fair_payload_mass]
  have hext (P Q : ProbDist (Bits n)) (h : P.pmf = Q.pmf) : P = Q := by
    cases P with
    | mk p hp hs =>
      cases Q with
      | mk q hq ht =>
        change p = q at h
        subst q
        rfl
  exact hext _ _ hpmf

/-- Joint mass of a control block and a specified restriction of its payload. -/
private noncomputable def disclosedMass (P : ProbDist (Fin n → Fin 4))
    (a e : Bits n) (v : MaskValues e) : ℝ :=
  ∑ d : Bits n, if restrictWord e d = v then P.pmf (fun i => input (a i) (d i)) else 0

private theorem disclosedMass_nonneg (P : ProbDist (Fin n → Fin 4)) (a e : Bits n)
    (v : MaskValues e) : 0 ≤ disclosedMass P a e v :=
  Finset.sum_nonneg (fun d _ => by split_ifs <;> first | exact P.nonneg _ | exact le_rfl)

private theorem disclosedMass_sum (P : ProbDist (Fin n → Fin 4)) (a e : Bits n) :
    (∑ v : MaskValues e, disclosedMass P a e v) = (inputControlLaw P).pmf a := by
  classical
  unfold disclosedMass
  rw [Finset.sum_comm, inputControlLaw_pmf]
  simp

private theorem disclosedMass_fair (A : ProbDist (Bits n)) (a e : Bits n)
    (v : MaskValues e) :
    disclosedMass (fairPayloadInput A) a e v = A.pmf a / Fintype.card (MaskValues e) := by
  classical
  unfold disclosedMass
  simp_rw [fairPayloadInput_pmf]
  calc
    _ = ∑ d : Bits n, A.pmf a * (if restrictWord e d = v then
          (1 : ℝ) / Fintype.card (Bits n) else 0) := by
      apply Finset.sum_congr rfl
      intro d _
      split_ifs <;> ring
    _ = _ := by rw [← Finset.mul_sum, sum_uniform_restrict]; ring

private theorem block_output_mass (P : ProbDist (Fin n → Fin 4)) (s : Fin 2)
    (a e : Bits n) (v : MaskValues e) :
    (∑ x, P.pmf x * blockTrans channel n x (encodeOutput a e v) s) =
      maskTrans n a e s * disclosedMass P a e v := by
  classical
  rw [sum_input_words]
  simp_rw [blockTrans_encode]
  rw [Finset.sum_eq_single a]
  · simp only
    unfold disclosedMass
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d _
    by_cases h : restrictWord e d = v <;> simp [h, mul_comm]
  · intro b _ hba
    simp [hba]
  · simp

private theorem conditional_output_entropy (s : Fin 2) (a d : Bits n) :
    (∑ y, negPLogP (blockTrans channel n (fun i => input (a i) (d i)) y s)) =
      ∑ e, negPLogP (maskTrans n a e s) := by
  classical
  rw [sum_output_words]
  simp_rw [blockTrans_encode]
  rw [Finset.sum_eq_single a]
  · simp [apply_ite negPLogP, Bridge.negPLogP_zero]
  · intro b _ hba
    simp [Ne.symm hba, Bridge.negPLogP_zero]
  · simp

/-- Cancellation of the mask entropy.  Each inner entropy is that of the
unnormalized distribution of disclosed payloads at control block `a`. -/
private theorem blockMI_as_disclosed (P : ProbDist (Fin n → Fin 4)) (s : Fin 2) :
    fscBlockMI channel n s P =
      ∑ a : Bits n, ∑ e : Bits n, maskTrans n a e s *
        ∑ v : MaskValues e, negPLogP (disclosedMass P a e v) := by
  classical
  have hk (a e : Bits n) :
      (∑ v : MaskValues e, negPLogP (maskTrans n a e s * disclosedMass P a e v)) =
        maskTrans n a e s * (∑ v : MaskValues e, negPLogP (disclosedMass P a e v)) +
        (inputControlLaw P).pmf a * negPLogP (maskTrans n a e s) := by
    simp_rw [Bridge.negPLogP_mul (maskTrans_nonneg n a e s) (disclosedMass_nonneg P a e _)]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, disclosedMass_sum]
  unfold fscBlockMI
  dsimp only
  rw [sum_output_words, sum_input_words (fun x =>
      P.pmf x * ∑ y, negPLogP (blockTrans channel n x y s))]
  simp_rw [block_output_mass, conditional_output_entropy, hk, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.sum_mul, ← inputControlLaw_pmf]
  ring

private theorem log2_card_maskValues (e : Bits n) :
    log2 (Fintype.card (MaskValues e) : ℝ) = revealCount n e := by
  classical
  have hc : (Fintype.card {i : Fin n // e i = true} : ℝ) = revealCount n e := by
    rw [revealCount, Fintype.card_subtype, Finset.card_filter, Nat.cast_sum]
    simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [card_maskValues, Nat.cast_pow, log2, Real.log_pow]
  have hlog : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  push_cast
  rw [mul_div_cancel_right₀ _ hlog]
  exact hc

private theorem sum_entropy_reward (A : ProbDist (Bits n)) (s : Fin 2) :
    (∑ a : Bits n, ∑ e : Bits n, maskTrans n a e s *
      (negPLogP (A.pmf a) + A.pmf a * log2 (Fintype.card (MaskValues e) : ℝ))) =
      shannonEntropy A +
        ∑ a : Bits n, A.pmf a * rewardSum n (if s = 1 then 1 else 0) a := by
  classical
  have hs (a : Bits n) :
      (∑ e : Bits n, maskTrans n a e s *
        (negPLogP (A.pmf a) + A.pmf a * log2 (Fintype.card (MaskValues e) : ℝ))) =
        negPLogP (A.pmf a) + A.pmf a * rewardSum n (if s = 1 then 1 else 0) a := by
    calc
      _ = ∑ e : Bits n, (maskTrans n a e s * negPLogP (A.pmf a) +
          A.pmf a * (maskTrans n a e s * revealCount n e)) := by
        apply Finset.sum_congr rfl
        intro e _
        rw [log2_card_maskValues]
        ring
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
          maskTrans_sum, one_mul, expected_reveals]
  simp_rw [hs, Finset.sum_add_distrib, shannonEntropy]

/-- Block information is bounded by control entropy plus expected payload reveals,
for every joint law of the controls and payloads and either physical initial state. -/
theorem fscBlockMI_le_entropy_reward (n : ℕ) (s : Fin 2) (P : ProbDist (Fin n → Fin 4)) :
    fscBlockMI channel n s P ≤ shannonEntropy (inputControlLaw P) +
      ∑ a : Bits n, (inputControlLaw P).pmf a *
        rewardSum n (if s = 1 then 1 else 0) a := by
  classical
  rw [blockMI_as_disclosed, ← sum_entropy_reward]
  apply Finset.sum_le_sum
  intro a _
  apply Finset.sum_le_sum
  intro e _
  apply mul_le_mul_of_nonneg_left _ (maskTrans_nonneg _ _ _ _)
  simpa only [disclosedMass_sum] using
    entropy_slice_le (disclosedMass P a e) (disclosedMass_nonneg P a e)

/-- For any control distribution, equiprobable independent payloads attain the
block bound for both physical initial states simultaneously. -/
theorem fscBlockMI_fairPayloadInput (n : ℕ) (s : Fin 2) (A : ProbDist (Bits n)) :
    fscBlockMI channel n s (fairPayloadInput A) = shannonEntropy A +
      ∑ a : Bits n, A.pmf a * rewardSum n (if s = 1 then 1 else 0) a := by
  classical
  rw [blockMI_as_disclosed, ← sum_entropy_reward]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro e _
  rw [show (∑ v : MaskValues e, negPLogP (disclosedMass (fairPayloadInput A) a e v)) =
      negPLogP (A.pmf a) + A.pmf a * log2 (Fintype.card (MaskValues e)) by
    simpa only [disclosedMass_fair] using
      entropy_slice_uniform (V := MaskValues e) (A.pmf a) (A.nonneg a)]

end OMA.S_itp_finite_state_channel_capacity.FSC



/-!
# Accumulating a conditional KL loss over consecutive blocks

All divergences are in bits. The prefix distribution may be arbitrary and may have
zero-mass words. A lower bound on the conditional divergence is only needed after
prefixes with positive probability.
-/

namespace OMA.S_itp_finite_state_channel_capacity.FSC

open scoped BigOperators

variable {A B : Type*} [Fintype A] [Fintype B]

/-- Relabeling the two pmfs by the same bijection preserves their divergence. -/
theorem klDivergence_reindex (e : A ≃ B) (P Q : ProbDist A) (P' Q' : ProbDist B)
    (hp : ∀ a, P'.pmf (e a) = P.pmf a) (hq : ∀ a, Q'.pmf (e a) = Q.pmf a) :
    klDivergence P Q = klDivergence P' Q' := by
  unfold klDivergence
  exact Fintype.sum_equiv e _ _ fun a => by rw [hp, hq]

/-- On concatenated words the KL chain rule splits off the last block. -/
theorem klDivergence_append {n L : ℕ}
    (P Q : ProbDist (Fin n → A))
    (K J : (Fin n → A) → ProbDist (Fin L → A))
    (P' Q' : ProbDist (Fin (n + L) → A))
    (hp : ∀ a b, P'.pmf (Fin.append a b) = P.pmf a * (K a).pmf b)
    (hq : ∀ a b, Q'.pmf (Fin.append a b) = Q.pmf a * (J a).pmf b)
    (hac : AbsCont P Q)
    (hrows : ∀ a, P.pmf a ≠ 0 → AbsCont (K a) (J a)) :
    klDivergence P' Q' =
      klDivergence P Q + ∑ a, P.pmf a * klDivergence (K a) (J a) := by
  have h := klDivergence_reindex (Fin.appendEquiv n L)
    (jointLaw P K) (jointLaw Q J) P' Q' (fun ab => hp ab.1 ab.2) (fun ab => hq ab.1 ab.2)
  exact h.symm.trans (klDivergence_jointLaw P Q K J hac hrows)

/-- A loss of `δ` after each positive-mass prefix contributes at least `δ` in
the unconditional divergence of the enlarged block. -/
theorem klDivergence_append_ge {n L : ℕ} {δ : ℝ}
    (P Q : ProbDist (Fin n → A))
    (K J : (Fin n → A) → ProbDist (Fin L → A))
    (P' Q' : ProbDist (Fin (n + L) → A))
    (hp : ∀ a b, P'.pmf (Fin.append a b) = P.pmf a * (K a).pmf b)
    (hq : ∀ a b, Q'.pmf (Fin.append a b) = Q.pmf a * (J a).pmf b)
    (hQ : ∀ a, 0 < Q.pmf a)
    (hQ' : ∀ v, 0 < Q'.pmf v)
    (hgap : ∀ a, 0 < P.pmf a → δ ≤ klDivergence (K a) (J a)) :
    klDivergence P Q + δ ≤ klDivergence P' Q' := by
  have hac : AbsCont P Q := fun a ha => False.elim ((hQ a).ne' ha)
  have hrow : ∀ a, P.pmf a ≠ 0 → AbsCont (K a) (J a) := by
    intro a _ b hb
    have hpos := hQ' (Fin.append a b)
    rw [hq, hb, mul_zero] at hpos
    exact (lt_irrefl _ hpos).elim
  rw [klDivergence_append P Q K J P' Q' hp hq hac hrow]
  refine add_le_add le_rfl ?_
  calc
    δ = ∑ a, P.pmf a * δ := by rw [← Finset.sum_mul, P.sum_one, one_mul]
    _ ≤ ∑ a, P.pmf a * klDivergence (K a) (J a) := by
      refine Finset.sum_le_sum fun a _ => ?_
      rcases (P.nonneg a).eq_or_lt with ha | ha
      · rw [← ha, zero_mul, zero_mul]
      · exact mul_le_mul_of_nonneg_left (hgap a ha) ha.le

/-- Lower bound along blocklengths `M+j*L`, for a process specified only from
an arbitrary initial window of length `M`. The reference law has full support. -/
theorem klDivergence_blocks_ge (M L : ℕ) (δ : ℝ)
    (P : (n : ℕ) → M ≤ n → ProbDist (Fin n → A))
    (Q : (n : ℕ) → ProbDist (Fin n → A))
    (hQ : ∀ n a, 0 < (Q n).pmf a)
    (hstep : ∀ n (hn : M ≤ n), ∃ K J : (Fin n → A) → ProbDist (Fin L → A),
      (∀ a b, (P (n + L) (by omega)).pmf (Fin.append a b) = (P n hn).pmf a * (K a).pmf b) ∧
      (∀ a b, (Q (n + L)).pmf (Fin.append a b) = (Q n).pmf a * (J a).pmf b) ∧
      ∀ a, 0 < (P n hn).pmf a → δ ≤ klDivergence (K a) (J a)) :
    ∀ j : ℕ, (j : ℝ) * δ ≤ klDivergence (P (M + j * L) (by omega)) (Q (M + j * L)) := by
  let cost (n : ℕ) : ℝ := if hn : M ≤ n then klDivergence (P n hn) (Q n) else 0
  have hcost (n : ℕ) (hn : M ≤ n) : cost n = klDivergence (P n hn) (Q n) := dif_pos hn
  intro j
  rw [← hcost _ (by omega)]
  induction j with
  | zero =>
    rw [Nat.zero_mul, Nat.add_zero, Nat.cast_zero, zero_mul, hcost M le_rfl]
    exact Bridge.klDivergence_nonneg (P M (by omega)) (Q M)
      (fun a ha => False.elim ((hQ M a).ne' ha))
  | succ j ih =>
    let n := M + j * L
    have hn : M ≤ n := by dsimp [n]; omega
    obtain ⟨K, J, hp, hq, hgap⟩ := hstep n hn
    have h := klDivergence_append_ge (P n hn) (Q n) K J (P (n + L) (by omega))
      (Q (n + L)) hp hq (hQ n) (hQ _) hgap
    rw [← hcost n hn, ← hcost (n + L) (by omega)] at h
    simpa only [Nat.succ_mul, ← Nat.add_assoc, Nat.cast_succ, add_mul, one_mul, n] using
      (add_le_add ih (le_refl δ)).trans h

/-- A finite hidden generator produces a mixture of rows after each prefix. The
incoming hidden-state distribution may depend arbitrarily on that prefix. -/
theorem klDivergence_mixture_blocks_ge {S : Type*} [Fintype S] (M L : ℕ) (δ : ℝ)
    (P : (n : ℕ) → M ≤ n → ProbDist (Fin n → A))
    (Q : (n : ℕ) → ProbDist (Fin n → A))
    (row : S → ProbDist (Fin L → A))
    (J : (n : ℕ) → (Fin n → A) → ProbDist (Fin L → A))
    (hQ : ∀ n a, 0 < (Q n).pmf a)
    (hPappend : ∀ n (hn : M ≤ n) a, ∃ ρ : ProbDist S, ∀ b,
      (P (n + L) (by omega)).pmf (Fin.append a b) =
        (P n hn).pmf a * ∑ s, ρ.pmf s * (row s).pmf b)
    (hQappend : ∀ n a b, (Q (n + L)).pmf (Fin.append a b) = (Q n).pmf a * (J n a).pmf b)
    (hgap : ∀ n a (ρ : ProbDist S) (D : ProbDist (Fin L → A)),
      (∀ b, D.pmf b = ∑ s, ρ.pmf s * (row s).pmf b) → δ ≤ klDivergence D (J n a)) :
    ∀ j : ℕ, (j : ℝ) * δ ≤ klDivergence (P (M + j * L) (by omega)) (Q (M + j * L)) := by
  refine klDivergence_blocks_ge M L δ P Q hQ ?_
  intro n hn
  choose ρ hρ using hPappend n hn
  let K (a : Fin n → A) := (jointLaw (ρ a) row).snd
  exact ⟨K, J n, hρ, hQappend n, fun a _ => hgap n a (ρ a) (K a) (fun _ => rfl)⟩

end OMA.S_itp_finite_state_channel_capacity.FSC



/-! Finite words from a sequential law on a deterministic state update. -/

noncomputable section

open scoped BigOperators

namespace OMA.S_itp_finite_state_channel_capacity.FSC

variable {X B Ω : Type*}

/-- State reached at the end of a word. -/
def wordEnd (T : X → B → X) (x : X) (w : List B) : X := w.foldl T x

/-- Probability of a word, with each factor evaluated at the current state. -/
def wordWeight (p : X → B → ℝ) (T : X → B → X) (x : X) : List B → ℝ
  | [] => 1
  | b :: w => p x b * wordWeight p T (T x b) w

@[simp] theorem wordEnd_nil (T : X → B → X) (x : X) : wordEnd T x [] = x := rfl

@[simp] theorem wordEnd_cons (T : X → B → X) (x : X) (a : B) (w : List B) :
    wordEnd T x (a :: w) = wordEnd T (T x a) w := rfl

@[simp] theorem wordWeight_nil (p : X → B → ℝ) (T : X → B → X) (x : X) :
    wordWeight p T x [] = 1 := rfl

@[simp] theorem wordWeight_cons (p : X → B → ℝ) (T : X → B → X) (x : X) (a : B) (w : List B) :
    wordWeight p T x (a :: w) = p x a * wordWeight p T (T x a) w := rfl

@[simp] theorem wordEnd_append (T : X → B → X) (x : X) (u v : List B) :
    wordEnd T x (u ++ v) = wordEnd T (wordEnd T x u) v := by
  simp [wordEnd, List.foldl_append]

theorem wordWeight_append (p : X → B → ℝ) (T : X → B → X) (x : X) (u v : List B) :
    wordWeight p T x (u ++ v) = wordWeight p T x u * wordWeight p T (wordEnd T x u) v := by
  induction u generalizing x with
  | nil => simp
  | cons a u ih => simp [ih, mul_assoc]

theorem wordEnd_mem {Good : X → Prop} {T : X → B → X}
    (closed : ∀ x, Good x → ∀ b, Good (T x b)) {x : X} (hx : Good x) (w : List B) :
    Good (wordEnd T x w) := by
  induction w generalizing x with
  | nil => exact hx
  | cons a w ih => exact ih (closed x hx a)

theorem wordWeight_nonneg {Good : X → Prop} {p : X → B → ℝ} {T : X → B → X}
    (closed : ∀ x, Good x → ∀ b, Good (T x b)) (nonneg : ∀ x, Good x → ∀ b, 0 ≤ p x b)
    {x : X} (hx : Good x) (w : List B) : 0 ≤ wordWeight p T x w := by
  induction w generalizing x with
  | nil => exact zero_le_one
  | cons a w ih => exact mul_nonneg (nonneg x hx a) (ih (closed x hx a))

theorem wordWeight_pos {Good : X → Prop} {p : X → B → ℝ} {T : X → B → X}
    (closed : ∀ x, Good x → ∀ b, Good (T x b)) (pos : ∀ x, Good x → ∀ b, 0 < p x b)
    {x : X} (hx : Good x) (w : List B) : 0 < wordWeight p T x w := by
  induction w generalizing x with
  | nil => exact zero_lt_one
  | cons a w ih => exact mul_pos (pos x hx a) (ih (closed x hx a))

variable [Fintype B]

theorem wordWeight_consistent {Good : X → Prop} {p : X → B → ℝ} {T : X → B → X}
    (closed : ∀ x, Good x → ∀ b, Good (T x b)) (normalized : ∀ x, Good x → ∑ b, p x b = 1)
    {x : X} (hx : Good x) (w : List B) :
    ∑ b, wordWeight p T x (w ++ [b]) = wordWeight p T x w := by
  simp_rw [wordWeight_append, wordWeight_cons, wordWeight_nil, mul_one]
  rw [← Finset.mul_sum, normalized _ (wordEnd_mem closed hx w), mul_one]

/-- Sum over all possible continuations of a fixed prefix. -/
theorem sum_extensions_eq (F : List B → ℝ) (consistent : ∀ w, ∑ b, F (w ++ [b]) = F w)
    (u : List B) (n : ℕ) : (∑ v : Fin n → B, F (u ++ List.ofFn v)) = F u := by
  induction n generalizing u with
  | zero => simp
  | succ n ih =>
    rw [← (Fin.consEquiv fun _ : Fin (n + 1) => B).sum_comp, Fintype.sum_prod_type]
    calc
      _ = ∑ b : B, ∑ v : Fin n → B, F ((u ++ [b]) ++ List.ofFn v) := by
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun v _ => ?_
        change F (u ++ List.ofFn (Fin.cons b v)) = _
        rw [List.ofFn_cons]; simp [List.append_assoc]
      _ = F u := by simp_rw [ih]; exact consistent u

theorem wordWeight_sum {Good : X → Prop} {p : X → B → ℝ} {T : X → B → X}
    (closed : ∀ x, Good x → ∀ b, Good (T x b)) (normalized : ∀ x, Good x → ∑ b, p x b = 1)
    {x : X} (hx : Good x) (n : ℕ) : ∑ v : Fin n → B, wordWeight p T x (List.ofFn v) = 1 := by
  simpa using sum_extensions_eq (wordWeight p T x) (wordWeight_consistent closed normalized hx) [] n

/-- The catalogue's finite distribution induced on a fixed-length word. -/
noncomputable def wordDist {Good : X → Prop} (p : X → B → ℝ) (T : X → B → X)
    (closed : ∀ x, Good x → ∀ b, Good (T x b)) (nonneg : ∀ x, Good x → ∀ b, 0 ≤ p x b)
    (normalized : ∀ x, Good x → ∑ b, p x b = 1) (x : X) (hx : Good x) (n : ℕ) :
    ProbDist (Fin n → B) where
  pmf v := wordWeight p T x (List.ofFn v)
  nonneg v := wordWeight_nonneg closed nonneg hx (List.ofFn v)
  sum_one := wordWeight_sum closed normalized hx n

/-- The first `u.length` letters of `v` spell `u`. -/
def prefixEvent {n : ℕ} (u : List B) (v : Fin n → B) : Prop := (List.ofFn v).take u.length = u

/-- Mass of an event in a finite discrete law. -/
noncomputable def eventMass [Fintype Ω] (P : ProbDist Ω) (E : Ω → Prop) : ℝ := by
  classical
  exact ∑ w, if E w then P.pmf w else 0

open Classical in
/-- Summing a consistent word law over a prefix event recovers its cylinder weight. -/
theorem sum_prefix_eq (F : List B → ℝ) (consistent : ∀ w, ∑ b, F (w ++ [b]) = F w)
    (u : List B) (n : ℕ) (hu : u.length ≤ n) :
    (∑ v : Fin n → B, if prefixEvent u v then F (List.ofFn v) else 0) = F u := by
  induction u generalizing F n with
  | nil =>
    simpa [prefixEvent] using sum_extensions_eq F consistent [] n
  | cons a u ih =>
    cases n with
    | zero => simp at hu
    | succ n =>
      rw [← (Fin.consEquiv fun _ : Fin (n + 1) => B).sum_comp, Fintype.sum_prod_type]
      calc
        _ = ∑ b : B, if b = a then
              ∑ v : Fin n → B, if prefixEvent u v then F (a :: List.ofFn v) else 0
            else 0 := by
          refine Finset.sum_congr rfl fun b _ => ?_
          by_cases hb : b = a
          · subst b
            simp only
            refine Finset.sum_congr rfl fun v _ => ?_
            change (if prefixEvent (a :: u) (Fin.cons a v) then F (List.ofFn (Fin.cons a v)) else 0) = _
            simp only [prefixEvent, List.ofFn_cons, List.length_cons, List.take_succ_cons, List.cons.injEq, eq_self, true_and]
            by_cases h : (List.ofFn v).take u.length = u <;> simp [h]
          · simp only [hb, ite_false]
            refine Finset.sum_eq_zero fun v _ => ?_
            change (if prefixEvent (a :: u) (Fin.cons b v) then F (List.ofFn (Fin.cons b v)) else 0) = 0
            simp only [prefixEvent, List.ofFn_cons, List.length_cons, List.take_succ_cons, List.cons.injEq, hb, false_and, ite_false]
        _ = F (a :: u) := by
          classical
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
          apply ih (fun w => F (a :: w)) (fun w => ?_) n (by simpa using hu)
          simpa using consistent (a :: w)

theorem wordDist_prefix_mass {Good : X → Prop} (p : X → B → ℝ) (T : X → B → X)
    (closed : ∀ x, Good x → ∀ b, Good (T x b)) (nonneg : ∀ x, Good x → ∀ b, 0 ≤ p x b)
    (normalized : ∀ x, Good x → ∑ b, p x b = 1) (x : X) (hx : Good x)
    (u : List B) (n : ℕ) (hu : u.length ≤ n) :
    eventMass (wordDist p T closed nonneg normalized x hx n) (prefixEvent u) = wordWeight p T x u :=
  sum_prefix_eq _ (wordWeight_consistent closed normalized hx) u n hu

/-- Cylinder weights for a mixture of consistent word laws. -/
theorem prefix_mass_of_mixture {S : Type*} [Fintype S] {n : ℕ} (P : ProbDist (Fin n → B))
    (α : S → ℝ) (F : S → List B → ℝ)
    (consistent : ∀ z u, ∑ b, F z (u ++ [b]) = F z u)
    (hP : ∀ v, P.pmf v = ∑ z, α z * F z (List.ofFn v)) (u : List B) (hu : u.length ≤ n) :
    eventMass P (prefixEvent u) = ∑ z, α z * F z u := by
  classical
  calc
    eventMass P (prefixEvent u) = ∑ v : Fin n → B, ∑ z, α z * (if prefixEvent u v then F z (List.ofFn v) else 0) := by
      unfold eventMass
      apply Finset.sum_congr rfl
      intro v _
      by_cases hv : prefixEvent u v <;> simp [hv, hP]
    _ = ∑ z, α z * F z u := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [← Finset.mul_sum, sum_prefix_eq (F z) (consistent z) u n hu]

end OMA.S_itp_finite_state_channel_capacity.FSC



/-!
# Exact finite-block deficit for the renewal controls

The renewal probabilities assign a positive mass to every control word. Taking
the logarithm of that mass telescopes the one-step potential equation. Its
expectation expresses the entropy plus the expected payload reward as capacity
times block length, a bounded endpoint correction, and a KL loss.
-/

noncomputable section
open scoped BigOperators

namespace OMA.S_itp_finite_state_channel_capacity.FSC

/-- The renewal normalization in bits per channel use. -/
def capacityBits : ℝ := Renewal.capacityNat / Real.log 2

theorem capacityBits_pos : 0 < capacityBits :=
  div_pos Renewal.capacityNat_pos (Real.log_pos one_lt_two)

/-- A blocklength-independent bound on the endpoint correction, in bits. -/
def boundaryBits : ℝ := -log2 Renewal.b

/-- Control-block law generated by the optimal renewal kernel from posterior `x`. -/
def optimalLaw (n : ℕ) (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) : ProbDist (Fin n → Bool) :=
  wordDist (Good := fun t => t ∈ Set.Icc (0 : ℝ) 1) Renewal.prob Renewal.next
    (fun _ h u => Renewal.next_mem h u) (fun _ h u => (Renewal.prob_pos h u).le)
    (fun _ h => Renewal.sum_prob h) x hx n

theorem optimalLaw_pmf (n : ℕ) (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) (a : Fin n → Bool) :
    (optimalLaw n x hx).pmf a = wordWeight Renewal.prob Renewal.next x (List.ofFn a) := rfl

/-- A prefix event under the length-`n` law has its sequential word probability. -/
theorem optimalLaw_prefix_mass (n : ℕ) (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (u : List Bool) (hu : u.length ≤ n) :
    eventMass (optimalLaw n x hx) (prefixEvent u) = wordWeight Renewal.prob Renewal.next x u :=
  wordDist_prefix_mass (Good := fun t => t ∈ Set.Icc (0 : ℝ) 1) Renewal.prob Renewal.next
    (fun _ h b => Renewal.next_mem h b) (fun _ h b => (Renewal.prob_pos h b).le)
    (fun _ h => Renewal.sum_prob h) x hx u n hu

private theorem optimalWeight_pos (n : ℕ) (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (a : Fin n → Bool) : 0 < wordWeight Renewal.prob Renewal.next x (List.ofFn a) :=
  wordWeight_pos (Good := fun t => t ∈ Set.Icc (0 : ℝ) 1)
    (fun _ h u => Renewal.next_mem h u) (fun _ h u => Renewal.prob_pos h u) hx _

theorem optimalLaw_pos (n : ℕ) (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) (a : Fin n → Bool) :
    0 < (optimalLaw n x hx).pmf a := optimalWeight_pos n x hx a

theorem absCont_optimalLaw {n : ℕ} (P : ProbDist (Fin n → Bool))
    (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) : AbsCont P (optimalLaw n x hx) :=
  fun a ha => ((optimalLaw_pos n x hx a).ne' ha).elim

private theorem log2_prob {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (u : Bool) :
    log2 (Renewal.prob x u) =
      Renewal.reward x u - capacityBits
        + log2 (Renewal.potential (Renewal.next x u)) - log2 (Renewal.potential x) := by
  unfold log2 capacityBits
  rw [Renewal.log_prob hx u]
  field_simp [ne_of_gt (Real.log_pos (one_lt_two : (1 : ℝ) < 2))]

/-- A posterior remains a probability after any word of controls. -/
theorem posteriorEnd_mem (w : List Bool) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    wordEnd Renewal.next x w ∈ Set.Icc (0 : ℝ) 1 :=
  wordEnd_mem (Good := fun t => t ∈ Set.Icc (0 : ℝ) 1) (fun _ h u => Renewal.next_mem h u) hx w

/-- The second block restarts at the posterior reached by the first block. -/
theorem optimalLaw_append_pmf {n m : ℕ} (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (a : Fin n → Bool) (d : Fin m → Bool) :
    (optimalLaw (n + m) x hx).pmf (Fin.append a d) =
      (optimalLaw n x hx).pmf a *
        (optimalLaw m (wordEnd Renewal.next x (List.ofFn a)) (posteriorEnd_mem (List.ofFn a) hx)).pmf d := by
  simp only [optimalLaw_pmf, List.ofFn_fin_append, wordWeight_append]

/-- Log probability of an individual control word, including both endpoints. -/
theorem log2_optimalLaw_pmf (n : ℕ) (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) (a : Fin n → Bool) :
    log2 ((optimalLaw n x hx).pmf a) =
      rewardSum n x a - (n : ℝ) * capacityBits
        + log2 (Renewal.potential (wordEnd Renewal.next x (List.ofFn a)))
        - log2 (Renewal.potential x) := by
  rw [optimalLaw_pmf]
  induction n generalizing x with
  | zero => simp [wordEnd, rewardSum, log2]
  | succ n ih =>
    rw [List.ofFn_succ]
    change log2 (Renewal.prob x (a 0) *
      wordWeight Renewal.prob Renewal.next (Renewal.next x (a 0)) (List.ofFn (fun i => a i.succ))) = _
    rw [Bridge.log2_mul_pos (Renewal.prob_pos hx _) (optimalWeight_pos n _ (Renewal.next_mem hx _) _),
      log2_prob hx, ih _ (Renewal.next_mem hx _) _]
    simp only [rewardSum, wordEnd, List.foldl_cons, Nat.cast_succ]
    ring

/-- Exact entropy, reward and KL balance for any control-block distribution. -/
theorem blockDeficit_exact (n : ℕ) (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (P : ProbDist (Fin n → Bool)) :
    shannonEntropy P + (∑ a, P.pmf a * rewardSum n x a) =
      (n : ℝ) * capacityBits + log2 (Renewal.potential x)
        - (∑ a, P.pmf a * log2 (Renewal.potential (wordEnd Renewal.next x (List.ofFn a))))
        - klDivergence P (optimalLaw n x hx) := by
  have hsum :
      (∑ a, P.pmf a * (-log2 ((optimalLaw n x hx).pmf a))) =
        (n : ℝ) * capacityBits + log2 (Renewal.potential x)
          - (∑ a, P.pmf a * rewardSum n x a)
          - (∑ a, P.pmf a * log2 (Renewal.potential (wordEnd Renewal.next x (List.ofFn a)))) := by
    calc
      _ = ∑ a, (P.pmf a * ((n : ℝ) * capacityBits) + P.pmf a * log2 (Renewal.potential x)
          - P.pmf a * rewardSum n x a
          - P.pmf a * log2 (Renewal.potential (wordEnd Renewal.next x (List.ofFn a)))) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [log2_optimalLaw_pmf]
        ring
      _ = _ := by
        simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
          P.sum_one, one_mul]
  rw [klDivergence_eq_crossEntropy_sub P _ (absCont_optimalLaw P x hx), hsum]
  ring

private theorem logPotential_bounds {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    -boundaryBits ≤ log2 (Renewal.potential x) ∧ log2 (Renewal.potential x) ≤ 0 := by
  have hb := Renewal.b_pos
  have hlo := Renewal.b_le_potential hx
  have hhi := Renewal.potential_le_one hx
  have h2 := (Real.log_pos (one_lt_two : (1 : ℝ) < 2)).le
  constructor
  · unfold boundaryBits log2
    rw [neg_neg]
    exact div_le_div_of_nonneg_right (Real.log_le_log hb hlo) h2
  · exact div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos (hb.le.trans hlo) hhi) h2

theorem boundaryBits_nonneg : 0 ≤ boundaryBits := by
  have h := logPotential_bounds (x := (0 : ℝ)) (by simp)
  linarith [h.1, h.2]

private theorem expectedLogPotential_bounds (n : ℕ) (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (P : ProbDist (Fin n → Bool)) :
    -boundaryBits ≤ (∑ a, P.pmf a * log2 (Renewal.potential (wordEnd Renewal.next x (List.ofFn a)))) ∧
      (∑ a, P.pmf a * log2 (Renewal.potential (wordEnd Renewal.next x (List.ofFn a)))) ≤ 0 := by
  constructor
  · calc
      -boundaryBits = ∑ a, P.pmf a * (-boundaryBits) := by rw [← Finset.sum_mul, P.sum_one, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun a _ =>
        mul_le_mul_of_nonneg_left (logPotential_bounds (posteriorEnd_mem (List.ofFn a) hx)).1 (P.nonneg a)
  · exact Finset.sum_nonpos fun a _ => mul_nonpos_of_nonneg_of_nonpos (P.nonneg a)
      (logPotential_bounds (posteriorEnd_mem (List.ofFn a) hx)).2

/-- A loss in the control distribution lowers the information bound by that KL, in bits. -/
theorem blockDeficit_upper (n : ℕ) (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (P : ProbDist (Fin n → Bool)) :
    shannonEntropy P + (∑ a, P.pmf a * rewardSum n x a) ≤
      (n : ℝ) * capacityBits + boundaryBits - klDivergence P (optimalLaw n x hx) := by
  rw [blockDeficit_exact n x hx P]
  linarith [(logPotential_bounds hx).2, (expectedLogPotential_bounds n x hx P).1]

/-- The renewal distribution gives the matching lower bound for every finite block. -/
theorem blockDeficit_optimal_lower (n : ℕ) (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (n : ℝ) * capacityBits - boundaryBits ≤
      shannonEntropy (optimalLaw n x hx) +
        (∑ a, (optimalLaw n x hx).pmf a * rewardSum n x a) := by
  rw [blockDeficit_exact n x hx, Known.klDivergence_self, sub_zero]
  linarith [(logPotential_bounds hx).1, (expectedLogPotential_bounds n x hx (optimalLaw n x hx)).2]

end OMA.S_itp_finite_state_channel_capacity.FSC



/-!
# Finite-window Markov sources

After the first `M` input symbols, the catalogue's source evolves on its
finite set of length-`M` windows. These formulas include the unique empty
window when `M = 0`. The initial distribution can be arbitrary.
-/

namespace OMA.S_itp_finite_state_channel_capacity.FSC

open scoped BigOperators

noncomputable section

variable {kX M : ℕ}

/-- The next window after reading a symbol, including the empty-window case. -/
def advanceWindow (w : Fin M → Fin kX) (a : Fin kX) : Fin M → Fin kX :=
  fun i => if h : i.val + 1 < M then w ⟨i.val + 1, h⟩ else a

/-- The probability of an input word from a given current window. -/
def pathProb (Q : MarkovInput kX M) :
    {n : ℕ} → (Fin M → Fin kX) → (Fin n → Fin kX) → ℝ
  | 0, _, _ => 1
  | _n + 1, w, x => (Q.trans w).pmf (x 0) * pathProb Q (advanceWindow w (x 0)) (Fin.tail x)

private lemma sum_word_succ {α : Type*} [Fintype α] {n : ℕ}
    (f : (Fin (n+1) → α) → ℝ) :
    ∑ x, f x = ∑ a, ∑ y : Fin n → α, f (Fin.cons a y) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.consEquiv fun _ => α) _ _ (fun _ => rfl)).symm

lemma pathProb_nonneg (Q : MarkovInput kX M) {n : ℕ} (w : Fin M → Fin kX)
    (x : Fin n → Fin kX) : 0 ≤ pathProb Q w x := by
  induction n generalizing w with
  | zero => simp [pathProb]
  | succ n ih => exact mul_nonneg ((Q.trans w).nonneg _) (ih _ _)

lemma pathProb_sum_one (Q : MarkovInput kX M) (n : ℕ) (w : Fin M → Fin kX) :
    ∑ x : Fin n → Fin kX, pathProb Q w x = 1 := by
  induction n generalizing w with
  | zero => simp [pathProb]
  | succ n ih =>
    rw [sum_word_succ]
    simp only [pathProb, Fin.cons_zero, Fin.tail_cons, ← Finset.mul_sum, ih, mul_one]
    exact (Q.trans w).sum_one

/-- The weight of one symbol when only its projected bit has been specified. -/
def projectedWeight (Q : MarkovInput kX M) (proj : Fin kX → Bool) (b : Bool)
    (w : Fin M → Fin kX) (a : Fin kX) : ℝ :=
  if proj a = b then (Q.trans w).pmf a else 0

/-- Backward action of a symbol matrix on a column of continuation values. -/
def controlOp (Q : MarkovInput kX M) (proj : Fin kX → Bool) (b : Bool) :
    Module.End ℝ ((Fin M → Fin kX) → ℝ) where
  toFun v w := ∑ a, projectedWeight Q proj b w a * v (advanceWindow w a)
  map_add' f g := by
    funext w
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' c f := by
    funext w
    simp [Finset.mul_sum, mul_left_comm]

/-- Entry `(w,u)` is the mass of projected symbol `b` and next window `u`. -/
def controlMatrix (Q : MarkovInput kX M) (proj : Fin kX → Bool) (b : Bool) :
    Matrix (Fin M → Fin kX) (Fin M → Fin kX) ℝ :=
  fun w u => ∑ a, if advanceWindow w a = u then projectedWeight Q proj b w a else 0

lemma controlOp_eq_mulVec (Q : MarkovInput kX M) (proj : Fin kX → Bool) (b : Bool)
    (v : (Fin M → Fin kX) → ℝ) :
    controlOp Q proj b v = (controlMatrix Q proj b).mulVec v := by
  classical
  funext w
  change _ = ∑ u, (∑ a, if advanceWindow w a = u then projectedWeight Q proj b w a else 0) * v u
  simp_rw [Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp [controlOp]

/-- Probability of observing this projected word from an incoming window. -/
def controlValue (Q : MarkovInput kX M) (proj : Fin kX → Bool) :
    List Bool → (Fin M → Fin kX) → ℝ
  | [] => fun _ => 1
  | b :: bs => controlOp Q proj b (controlValue Q proj bs)

/-- Finite matrix product for an entire projected cylinder. -/
def controlWordMatrix (Q : MarkovInput kX M) (proj : Fin kX → Bool) :
    List Bool → Matrix (Fin M → Fin kX) (Fin M → Fin kX) ℝ
  | [] => 1
  | b :: bs => controlMatrix Q proj b * controlWordMatrix Q proj bs

lemma controlValue_eq_wordMatrix (Q : MarkovInput kX M) (proj : Fin kX → Bool)
    (bs : List Bool) :
    controlValue Q proj bs = (controlWordMatrix Q proj bs).mulVec (fun _ => 1) := by
  induction bs with
  | nil => simp [controlWordMatrix, controlValue]
  | cons b bs ih =>
    rw [controlValue, controlOp_eq_mulVec, ih, controlWordMatrix, Matrix.mulVec_mulVec]

lemma controlValue_nonneg (Q : MarkovInput kX M) (proj : Fin kX → Bool)
    (bs : List Bool) (w : Fin M → Fin kX) : 0 ≤ controlValue Q proj bs w := by
  induction bs generalizing w with
  | nil => simp [controlValue]
  | cons b bs ih =>
    change 0 ≤ ∑ a, projectedWeight Q proj b w a * controlValue Q proj bs (advanceWindow w a)
    apply Finset.sum_nonneg
    intro a _
    exact mul_nonneg (by unfold projectedWeight; split <;> simp [ProbDist.nonneg]) (ih _)

lemma controlValue_consistent (Q : MarkovInput kX M) (proj : Fin kX → Bool)
    (w : Fin M → Fin kX) (bs : List Bool) :
    ∑ b : Bool, controlValue Q proj (bs ++ [b]) w = controlValue Q proj bs w := by
  induction bs generalizing w with
  | nil =>
    change (∑ b : Bool, ∑ a, projectedWeight Q proj b w a * 1) = 1
    rw [Finset.sum_comm]
    simpa [projectedWeight] using (Q.trans w).sum_one
  | cons b bs ih =>
    change (∑ c : Bool, ∑ a, projectedWeight Q proj b w a *
          controlValue Q proj (bs ++ [c]) (advanceWindow w a)) =
        ∑ a, projectedWeight Q proj b w a * controlValue Q proj bs (advanceWindow w a)
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, ih]

private lemma projectCons_eq {n : ℕ} (proj : Fin kX → Bool) (a : Fin kX)
    (y : Fin n → Fin kX) (b : Fin (n+1) → Bool) :
    (fun i => proj ((Fin.cons a y : Fin (n+1) → Fin kX) i)) = b ↔
      proj a = b 0 ∧ (fun i => proj (y i)) = Fin.tail b := by
  constructor
  · intro h
    exact ⟨by simpa using congrFun h 0, funext fun i => by simpa [Fin.tail] using congrFun h i.succ⟩
  · rintro ⟨ha, hy⟩
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using ha
    · simpa [Fin.tail] using congrFun hy j

lemma controlValue_ofFn_eq_sum (Q : MarkovInput kX M) (proj : Fin kX → Bool)
    {n : ℕ} (b : Fin n → Bool) (w : Fin M → Fin kX) :
    controlValue Q proj (List.ofFn b) w = ∑ x : Fin n → Fin kX,
      if (fun i => proj (x i)) = b then pathProb Q w x else 0 := by
  classical
  induction n generalizing w with
  | zero =>
    have eqall (x : Fin 0 → Fin kX) : (fun i => proj (x i)) = b := Subsingleton.elim _ _
    simp [controlValue, pathProb, eqall]
  | succ n ih =>
    rw [sum_word_succ, List.ofFn_succ]
    change (∑ a, projectedWeight Q proj (b 0) w a *
      controlValue Q proj (List.ofFn (Fin.tail b)) (advanceWindow w a)) = _
    apply Finset.sum_congr rfl
    intro a _
    rw [ih, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    simp only [projectCons_eq, pathProb, Fin.cons_zero, Fin.tail_cons, projectedWeight]
    split_ifs <;> simp_all

lemma controlValue_sum_one (Q : MarkovInput kX M) (proj : Fin kX → Bool)
    (w : Fin M → Fin kX) (L : ℕ) :
    ∑ b : Fin L → Bool, controlValue Q proj (List.ofFn b) w = 1 := by
  classical
  simp_rw [controlValue_ofFn_eq_sum]
  rw [Finset.sum_comm]
  simpa using pathProb_sum_one Q L w

/-- Projected law of a fixed number of symbols from a specified current window. -/
def controlDist (Q : MarkovInput kX M) (proj : Fin kX → Bool)
    (w : Fin M → Fin kX) (L : ℕ) : ProbDist (Fin L → Bool) where
  pmf b := controlValue Q proj (List.ofFn b) w
  nonneg _ := controlValue_nonneg Q proj _ w
  sum_one := controlValue_sum_one Q proj w L

/-- A single nonzero linear relation holds for *every* incoming window.
It therefore holds after every past history and after arbitrary mixing. -/
theorem exists_returnWord_annihilator (Q : MarkovInput kX M) (proj : Fin kX → Bool) :
    ∃ m : ℕ, ∃ u : Fin m → ℝ, (∃ i, u i ≠ 0) ∧ ∀ n (w : Fin M → Fin kX),
      ∑ i, u i * controlValue Q proj (true :: (List.replicate (n+i.val) false ++ [true])) w = 0 := by
  classical
  let V := (Fin M → Fin kX) → ℝ
  let m := Module.finrank ℝ V + 1
  let g (n : ℕ) : V := controlValue Q proj (List.replicate n false ++ [true])
  have hg (n : ℕ) : g (n+1) = controlOp Q proj false (g n) := by
    simp [g, List.replicate_succ, controlValue]
  have hd : ¬ LinearIndependent ℝ (fun i : Fin m => g i.val) := by
    intro hi
    have h := hi.fintype_card_le_finrank
    simp [m] at h
  obtain ⟨u, hzero, hu⟩ := Fintype.not_linearIndependent_iff.mp hd
  refine ⟨m, u, hu, ?_⟩
  have hrel (n : ℕ) : ∑ i : Fin m, u i • g (n+i.val) = 0 := by
    induction n with
    | zero => simpa using hzero
    | succ n ih =>
      have h := congrArg (controlOp Q proj false) ih
      simpa only [map_sum, map_smul, map_zero, Nat.succ_add, hg] using h
  intro n w
  have h := congrArg (controlOp Q proj true) (hrel n)
  simp only [map_sum, map_smul, map_zero] at h
  simpa only [controlValue, g, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using congrFun h w

/-- The last `M` input symbols of a block of length at least `M`. -/
def markovTail {n : ℕ} (hn : M ≤ n) (x : Fin n → Fin kX) : Fin M → Fin kX :=
  fun j => x ⟨n - M + j.val, by omega⟩

private def segment (v : ℕ → Fin kX) (t n : ℕ) : Fin n → Fin kX := fun i => v (t+i.val)

private def stepWeight (Q : MarkovInput kX M) (v : ℕ → Fin kX) (t : ℕ) : ℝ :=
  (Q.trans (segment v t M)).pmf (v (t+M))

private lemma advance_segment (v : ℕ → Fin kX) (t : ℕ) :
    advanceWindow (segment v t M) (v (t+M)) = segment v (t+1) M := by
  funext j
  unfold advanceWindow segment
  split <;> congr 1 <;> (try dsimp) <;> omega

private lemma pathProb_segment (Q : MarkovInput kX M) (v : ℕ → Fin kX) (t n : ℕ) :
    pathProb Q (segment v t M) (segment v (t+M) n) =
      ∏ i : Fin n, stepWeight Q v (t+i.val) := by
  induction n generalizing t with
  | zero => simp [pathProb]
  | succ n ih =>
    have htail : Fin.tail (segment v (t+M) (n+1)) = segment v ((t+1)+M) n := by
      funext i
      change v ((t+M)+(i.val+1)) = v (((t+1)+M)+i.val)
      congr 1
      omega
    have hzero : segment v (t+M) (n+1) 0 = v (t+M) := by simp [segment]
    rw [pathProb, hzero, advance_segment, htail, ih, Fin.prod_univ_succ]
    simp [stepWeight, Nat.add_comm, Nat.add_left_comm]

private lemma markovBlockProb_segment (Q : MarkovInput kX M) (v : ℕ → Fin kX)
    {n : ℕ} (hn : M ≤ n) :
    markovBlockProb Q n hn (segment v 0 n) =
      Q.init.pmf (segment v 0 M) * ∏ i : Fin (n-M), stepWeight Q v i.val := by
  unfold markovBlockProb stepWeight segment
  simp

private lemma markovBlockProb_split_segment (Q : MarkovInput kX M) (v : ℕ → Fin kX)
    {n : ℕ} (hn : M ≤ n) (L : ℕ) :
    markovBlockProb Q (n+L) (by omega) (segment v 0 (n+L)) =
      markovBlockProb Q n hn (segment v 0 n) *
      pathProb Q (segment v (n-M) M) (segment v n L) := by
  have hp := pathProb_segment Q v (n-M) L
  rw [Nat.sub_add_cancel hn] at hp
  rw [hp, markovBlockProb_segment, markovBlockProb_segment, mul_assoc]
  have he : n + L - M = (n - M) + L := by omega
  rw [he, Fin.prod_univ_add]
  rfl

private lemma dist_has_point {α : Type*} [Fintype α] (P : ProbDist α) : ∃ a, P.pmf a ≠ 0 := by
  by_contra! h
  have hs := P.sum_one
  simp [h] at hs

private def markovFiller (Q : MarkovInput kX M) : Fin kX :=
  (dist_has_point (Q.trans (dist_has_point Q.init).choose)).choose

/-- Exact factorization of the catalogue's distribution into a full prefix
and future path from its last window. No stationarity or nonsingularity is needed. -/
theorem markovBlockProb_append (Q : MarkovInput kX M) {n L : ℕ} (hn : M ≤ n)
    (x : Fin n → Fin kX) (y : Fin L → Fin kX) :
    markovBlockProb Q (n+L) (by omega) (Fin.append x y) =
      markovBlockProb Q n hn x * pathProb Q (markovTail hn x) y := by
  let v (j : ℕ) := if h : j < n+L then Fin.append x y ⟨j,h⟩ else markovFiller Q
  have hv : segment v 0 (n+L) = Fin.append x y := by
    funext i
    simp [segment, v, i.isLt]
  have hx : segment v 0 n = x := by
    funext i
    have hi : i.val < n+L := by omega
    simp only [segment, v, Nat.zero_add, dif_pos hi]
    exact Fin.append_left x y i
  have hy : segment v n L = y := by
    funext i
    have hi : n+i.val < n+L := by omega
    simp only [segment, v, dif_pos hi]
    exact Fin.append_right x y i
  have hw : segment v (n-M) M = markovTail hn x := by
    funext i
    have hi : n-M+i.val < n := by omega
    have hij : n-M+i.val < n+L := by omega
    simpa [segment, v, markovTail, hij] using
      Fin.append_left x y (⟨n-M+i.val,hi⟩ : Fin n)
  simpa only [hv,hx,hy,hw] using markovBlockProb_split_segment Q v hn L

private lemma sum_word_append {α : Type*} [Fintype α] (n L : ℕ)
    (f : (Fin (n+L) → α) → ℝ) :
    ∑ z, f z = ∑ x : Fin n → α, ∑ y : Fin L → α, f (Fin.append x y) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.appendEquiv (α := α) n L) _ _ (fun _ => rfl)).symm

lemma markovBlockProb_nonneg (Q : MarkovInput kX M) {n : ℕ} (hn : M ≤ n)
    (x : Fin n → Fin kX) : 0 ≤ markovBlockProb Q n hn x :=
  mul_nonneg (Q.init.nonneg _) (Finset.prod_nonneg (fun _ _ => (Q.trans _).nonneg _))

lemma markovBlockProb_sum_one (Q : MarkovInput kX M) (n : ℕ) (hn : M ≤ n) :
    ∑ x : Fin n → Fin kX, markovBlockProb Q n hn x = 1 := by
  obtain ⟨L, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [sum_word_append]
  simp_rw [markovBlockProb_append Q (le_refl M), ← Finset.mul_sum, pathProb_sum_one, mul_one]
  have : IsEmpty (Fin (M - M)) := by rw [Nat.sub_self]; infer_instance
  simpa [markovBlockProb] using Q.init.sum_one

/-- The catalogue's block mass, with normalization proved for its exact formula. -/
def markovDist (Q : MarkovInput kX M) (n : ℕ) (hn : M ≤ n) : ProbDist (Fin n → Fin kX) where
  pmf := markovBlockProb Q n hn
  nonneg := markovBlockProb_nonneg Q hn
  sum_one := markovBlockProb_sum_one Q n hn

/-- The projected block probability for the actual, arbitrarily initialized source. -/
def markovControlDist (Q : MarkovInput kX M) (proj : Fin kX → Bool)
    (n : ℕ) (hn : M ≤ n) : ProbDist (Fin n → Bool) :=
  (markovDist Q n hn).map (fun x i => proj (x i))

private lemma projectAppend_eq {n L : ℕ} (proj : Fin kX → Bool) (x : Fin n → Fin kX)
    (y : Fin L → Fin kX) (a : Fin n → Bool) (b : Fin L → Bool) :
    (fun i => proj (Fin.append x y i)) = Fin.append a b ↔
      (fun i => proj (x i)) = a ∧ (fun i => proj (y i)) = b := by
  constructor
  · intro h
    exact ⟨funext fun i => by simpa using congrFun h (Fin.castAdd L i),
      funext fun j => by simpa using congrFun h (Fin.natAdd n j)⟩
  · rintro ⟨rfl, rfl⟩
    funext i
    exact Fin.addCases (fun j => by simp) (fun j => by simp) i

private def prefixWeight (Q : MarkovInput kX M) (proj : Fin kX → Bool) {n : ℕ}
    (hn : M ≤ n) (a : Fin n → Bool) (x : Fin n → Fin kX) : ℝ :=
  if (fun i => proj (x i)) = a then markovBlockProb Q n hn x else 0

private lemma markovControlDist_pmf (Q : MarkovInput kX M) (proj : Fin kX → Bool)
    {n : ℕ} (hn : M ≤ n) (a : Fin n → Bool) :
    (markovControlDist Q proj n hn).pmf a = ∑ x, prefixWeight Q proj hn a x := by
  classical
  unfold markovControlDist markovDist ProbDist.map prefixWeight
  dsimp only
  apply Finset.sum_congr rfl
  intro x _
  split_ifs <;> rfl

private def windowWeight (Q : MarkovInput kX M) (proj : Fin kX → Bool) {n : ℕ}
    (hn : M ≤ n) (a : Fin n → Bool) (w : Fin M → Fin kX) : ℝ :=
  ∑ x : Fin n → Fin kX, if markovTail hn x = w then prefixWeight Q proj hn a x else 0

private lemma windowWeight_nonneg (Q : MarkovInput kX M) (proj : Fin kX → Bool)
    {n : ℕ} (hn : M ≤ n) (a : Fin n → Bool) (w : Fin M → Fin kX) :
    0 ≤ windowWeight Q proj hn a w := by
  apply Finset.sum_nonneg
  intro x _
  unfold prefixWeight
  split_ifs <;> simp_all [markovBlockProb_nonneg]

private lemma sum_windowWeight (Q : MarkovInput kX M) (proj : Fin kX → Bool)
    {n : ℕ} (hn : M ≤ n) (a : Fin n → Bool) (f : (Fin M → Fin kX) → ℝ) :
    ∑ w, windowWeight Q proj hn a w * f w =
      ∑ x, prefixWeight Q proj hn a x * f (markovTail hn x) := by
  classical
  simp_rw [windowWeight, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp

private lemma sum_windowWeight_eq (Q : MarkovInput kX M) (proj : Fin kX → Bool)
    {n : ℕ} (hn : M ≤ n) (a : Fin n → Bool) :
    ∑ w, windowWeight Q proj hn a w = (markovControlDist Q proj n hn).pmf a := by
  rw [markovControlDist_pmf]
  simpa using sum_windowWeight Q proj hn a (fun _ => 1)

private lemma markovControlDist_append (Q : MarkovInput kX M) (proj : Fin kX → Bool)
    {n L : ℕ} (hn : M ≤ n) (a : Fin n → Bool) (b : Fin L → Bool) :
    (markovControlDist Q proj (n+L) (by omega)).pmf (Fin.append a b) =
      ∑ w, windowWeight Q proj hn a w * controlValue Q proj (List.ofFn b) w := by
  classical
  rw [sum_windowWeight, markovControlDist_pmf, sum_word_append]
  apply Finset.sum_congr rfl
  intro x _
  rw [controlValue_ofFn_eq_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  unfold prefixWeight
  simp only [projectAppend_eq, markovBlockProb_append Q hn x y]
  split_ifs <;> simp_all

/-- Every projected past has a single posterior over the finite input windows,
valid for all future lengths. A zero-probability past may use any posterior. -/
theorem exists_window_posterior (Q : MarkovInput kX M) (proj : Fin kX → Bool)
    {n : ℕ} (hn : M ≤ n) (a : Fin n → Bool) :
    ∃ row : ProbDist (Fin M → Fin kX), ∀ (L : ℕ) (b : Fin L → Bool),
      (markovControlDist Q proj (n+L) (by omega)).pmf (Fin.append a b) =
      (markovControlDist Q proj n hn).pmf a *
        ∑ w, row.pmf w * controlValue Q proj (List.ofFn b) w := by
  classical
  let s := (markovControlDist Q proj n hn).pmf a
  let p := windowWeight Q proj hn a
  have hsum : ∑ w, p w = s := sum_windowWeight_eq Q proj hn a
  have hp w : 0 ≤ p w := windowWeight_nonneg Q proj hn a w
  by_cases hs : s = 0
  · have hz w : p w = 0 := by
      have hle := Finset.single_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin M → Fin kX))) => hp j)
        (Finset.mem_univ w)
      exact le_antisymm (by simpa [hsum, hs] using hle) (hp w)
    refine ⟨Q.init, fun L b => ?_⟩
    rw [markovControlDist_append]
    change (∑ w, p w * _) = s * _
    simp [hz, hs]
  · let row : ProbDist (Fin M → Fin kX) :=
      { pmf := fun w => p w / s
        nonneg := fun w => div_nonneg (hp w) ((markovControlDist Q proj n hn).nonneg a)
        sum_one := by rw [← Finset.sum_div, hsum, div_self hs] }
    refine ⟨row, fun L b => ?_⟩
    rw [markovControlDist_append, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro w _
    change p w * _ = s * (p w / s * _)
    field_simp [hs]

end

end OMA.S_itp_finite_state_channel_capacity.FSC



/-! A dyadic exponential return law cannot satisfy an eventual linear recurrence.

For a fixed finite coefficient vector the dyadic exponents are commensurate. The
recurrence therefore gives a polynomial with infinitely many different real roots.
Its monomials have distinct degrees, so all the original coefficients vanish. -/

namespace OMA.S_itp_finite_state_channel_capacity.FSC

open scoped BigOperators Polynomial

private theorem dyadic_exp_shift (c : ℝ) (n m i : ℕ) (hi : i ≤ m) :
    Real.exp (-c * (1 / 2 : ℝ) ^ (n + m)) ^ (2 ^ (m - i)) =
      Real.exp (-c * (1 / 2 : ℝ) ^ (n + i)) := by
  rw [← Real.exp_nat_mul]
  congr 1
  have hnm : n + m = (n + i) + (m - i) := by omega
  rw [hnm, pow_add _ (n + i) (m - i)]
  push_cast
  have hcancel : (2 : ℝ) ^ (m - i) * (1 / 2 : ℝ) ^ (m - i) = 1 := by
    rw [← mul_pow]
    norm_num
  calc
    _ = (-c * (1 / 2 : ℝ) ^ (n + i)) *
        ((2 : ℝ) ^ (m - i) * (1 / 2 : ℝ) ^ (m - i)) := by ring
    _ = _ := by rw [hcancel, mul_one]

/-- Every constant-coefficient real recurrence, even one valid only after `N`,
has zero coefficients for the sequence `K * a^n * exp (-c * (1/2)^n)`. -/
theorem nonrecurrence {m : ℕ} {K a c : ℝ} (hK : 0 < K) (ha : 0 < a) (hc : 0 < c)
    (u : Fin m → ℝ) (N : ℕ)
    (h : ∀ n, N ≤ n → ∑ i : Fin m, u i *
      (K * a ^ (n + i.val) * Real.exp (-c * (1 / 2 : ℝ) ^ (n + i.val))) = 0) :
    ∀ i, u i = 0 := by
  classical
  let d (i : Fin m) : ℕ := 2 ^ (m - i.val)
  let p : ℝ[X] := ∑ i : Fin m, Polynomial.monomial (d i) (u i * a ^ i.val)
  let t (k : ℕ) : ℝ := Real.exp (-c * (1 / 2 : ℝ) ^ (N + k + m))
  have ht : StrictMono t := by
    intro k l hkl
    apply Real.exp_strictMono
    apply mul_lt_mul_of_neg_left _ (neg_lt_zero.mpr hc)
    exact pow_right_strictAnti₀ (by norm_num) (by norm_num)
      (show N + k + m < N + l + m by omega)
  have hroot (k : ℕ) : p.IsRoot (t k) := by
    have hmul : (K * a ^ (N + k)) * (p.eval (t k)) = 0 := by
      simp only [p, Polynomial.eval_finsetSum, Polynomial.eval_monomial, Finset.mul_sum]
      calc
        _ = ∑ i : Fin m, u i * (K * a ^ ((N + k) + i.val) *
          Real.exp (-c * (1 / 2 : ℝ) ^ ((N + k) + i.val))) := by
            apply Finset.sum_congr rfl
            intro i _
            dsimp only [t, d]
            rw [dyadic_exp_shift c (N + k) m i.val i.isLt.le, pow_add a (N + k) i.val]
            ring
        _ = 0 := h (N + k) (by omega)
    exact (mul_eq_zero.mp hmul).resolve_left (by positivity)
  have hp : p = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply (Set.infinite_range_of_injective ht.injective).mono
    rintro _ ⟨k, rfl⟩
    exact hroot k
  have hpow : StrictMono (fun n : ℕ => (2 : ℕ) ^ n) := pow_right_strictMono₀ (by decide)
  have hd : Function.Injective d := by
    intro i j hij
    have he : m - i.val = m - j.val := hpow.injective hij
    have hi := i.isLt
    have hj := j.isLt
    apply Fin.ext
    omega
  intro i
  have hcoeff : p.coeff (d i) = u i * a ^ i.val := by
    simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, hd.eq_iff]
    simp
  rw [hp, Polynomial.coeff_zero] at hcoeff
  exact (mul_eq_zero.mp hcoeff.symm).resolve_right (by positivity)

end OMA.S_itp_finite_state_channel_capacity.FSC



/-!
A common finite recurrence for return-word probabilities separates every possible
incoming hidden-state law from a reference with a nonrecurrent return law. The
separation holds on one finite block. Pinsker's inequality turns it into a
uniform lower bound for the divergence on that block.
-/

open scoped BigOperators

namespace OMA.S_itp_finite_state_channel_capacity.FSC.Gap

variable {Ω S : Type*} [Fintype Ω] [Fintype S]

/-- A reset, `k` zeros, and a reset. -/
def returnWord (k : ℕ) : List Bool := true :: (List.replicate k false ++ [true])

@[simp] theorem length_returnWord (k : ℕ) : (returnWord k).length = k + 2 := by
  simp [returnWord]

theorem event_difference (P R : ProbDist Ω) (E : Ω → Prop) :
    |eventMass R E - eventMass P E| ≤ 2 * tvDistance P R := by
  classical
  have heq : eventMass R E - eventMass P E = ∑ w : Ω, if E w then R.pmf w - P.pmf w else 0 := by
    unfold eventMass
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases hw : E w <;> simp [hw]
  rw [heq]
  calc
    _ ≤ ∑ w : Ω, |if E w then R.pmf w - P.pmf w else 0| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ w : Ω, |P.pmf w - R.pmf w| := by
      apply Finset.sum_le_sum
      intro w _
      by_cases hw : E w
      · simp [hw, abs_sub_comm]
      · simp [hw]
    _ = 2 * tvDistance P R := by unfold tvDistance; ring

/-- Difference of any signed finite linear combination of event masses. -/
theorem moment_difference {m : ℕ} (P R : ProbDist Ω) (u : Fin m → ℝ) (E : Fin m → Ω → Prop) :
    |(∑ i, u i * eventMass R (E i)) - (∑ i, u i * eventMass P (E i))| ≤
      (∑ i, |u i|) * (2 * tvDistance P R) := by
  have heq : (∑ i, u i * eventMass R (E i)) - (∑ i, u i * eventMass P (E i)) =
      ∑ i, u i * (eventMass R (E i) - eventMass P (E i)) := by
    simp_rw [mul_sub]; rw [Finset.sum_sub_distrib]
  rw [heq]
  calc
    _ ≤ ∑ i, |u i * (eventMass R (E i) - eventMass P (E i))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, |u i| * (2 * tvDistance P R) := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (event_difference P R (E i)) (abs_nonneg _)
    _ = _ := by rw [Finset.sum_mul]

/-- The probability-law gap forced by a particular nonzero return moment. -/
noncomputable def variationGap {m : ℕ} (b s : ℝ) (u : Fin m → ℝ) : ℝ :=
  b * |s| / (2 * (1 + ∑ i, |u i|))

theorem variationGap_pos {m : ℕ} {b s : ℝ} (hb : 0 < b) (hs : s ≠ 0) (u : Fin m → ℝ) :
    0 < variationGap b s u := by
  unfold variationGap
  have : 0 < |s| := abs_pos.mpr hs
  positivity

/-- A law whose tested moment vanishes is a fixed positive KL distance from a
reference having that moment `r*s`, provided `r` has a common positive lower bound. -/
theorem uniformKL {m : ℕ} (P R : ProbDist Ω) (u : Fin m → ℝ) (E : Fin m → Ω → Prop)
    {b r s : ℝ} (hb : 0 < b) (hr : b ≤ r) (hs : s ≠ 0) (hac : AbsCont P R)
    (hP : ∑ i, u i * eventMass P (E i) = 0)
    (hR : ∑ i, u i * eventMass R (E i) = r * s) :
    2 * (variationGap b s u) ^ 2 / Real.log 2 ≤ klDivergence P R := by
  have htv := moment_difference P R u E
  have hr0 : 0 ≤ r := hb.le.trans hr
  rw [hR, hP, sub_zero, abs_mul, abs_of_nonneg hr0] at htv
  have hsum : 0 ≤ ∑ i, |u i| := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hden : 0 < 2 * (1 + ∑ i, |u i|) := by linarith
  have htv0 : 0 ≤ tvDistance P R := by unfold tvDistance; positivity
  have hgap : variationGap b s u ≤ tvDistance P R := by
    apply (div_le_iff₀ hden).mpr
    calc
      b * |s| ≤ r * |s| := mul_le_mul_of_nonneg_right hr (abs_nonneg _)
      _ ≤ _ := htv
      _ ≤ tvDistance P R * (2 * (1 + ∑ i, |u i|)) := by nlinarith
  have hsq := pow_le_pow_left₀ (variationGap_pos hb hs u).le hgap 2
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  apply (div_le_iff₀ hlog).mpr
  rw [mul_comm (klDivergence P R)]
  exact (mul_le_mul_of_nonneg_left hsq (by norm_num)).trans (Bridge.pinsker_inequality P R hac)

/-- A recurrence holding at every hidden state also holds for each mixture of
initial hidden states, including a conditional law after an observed prefix. -/
theorem annihilates_mixture {m : ℕ} (u : Fin m → ℝ) (g : Fin m → S → ℝ) (α : S → ℝ)
    (h : ∀ z, ∑ i, u i * g i z = 0) :
    ∑ i, u i * (∑ z, α z * g i z) = 0 := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun z _ => ?_
  calc
    _ = α z * ∑ i, u i * g i z := by rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring
    _ = 0 := by rw [h, mul_zero]

/-- One finite testing length and one positive bit divergence work for all
incoming mixtures and all reference states with the same return law. -/
theorem fixedBlockGap (F : S → List Bool → ℝ) (q : ℕ → ℝ) {b : ℝ} (hb : 0 < b)
    (hrec : ∃ (m : ℕ) (u : Fin m → ℝ), (∃ i, u i ≠ 0) ∧
      ∀ n z, ∑ i, u i * F z (returnWord (n + i.val)) = 0)
    (hnonrec : ∀ (m : ℕ) (u : Fin m → ℝ), (∃ i, u i ≠ 0) → ∃ n, ∑ i, u i * q (n + i.val) ≠ 0) :
    ∃ L : ℕ, 0 < L ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ (P R : ProbDist (Fin L → Bool)) (α : S → ℝ) (r : ℝ),
      b ≤ r → AbsCont P R →
      (∀ k, k + 2 ≤ L → eventMass P (prefixEvent (returnWord k)) = ∑ z, α z * F z (returnWord k)) →
      (∀ k, k + 2 ≤ L → eventMass R (prefixEvent (returnWord k)) = r * q k) →
      δ ≤ klDivergence P R := by
  obtain ⟨m, u, hu, hann⟩ := hrec
  obtain ⟨n, hn⟩ := hnonrec m u hu
  let s := ∑ i, u i * q (n + i.val)
  let L := n + m + 2
  have hlen (i : Fin m) : n + i.val + 2 ≤ L := by dsimp [L]; omega
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpos := variationGap_pos hb hn u
  refine ⟨L, by dsimp [L]; omega, 2 * (variationGap b s u)^2 / Real.log 2, ?_, ?_⟩
  · exact div_pos (mul_pos (by norm_num) (pow_pos hpos 2)) hlog
  intro P R α r hr hac hP hR
  let E : Fin m → (Fin L → Bool) → Prop := fun i => prefixEvent (returnWord (n + i.val))
  apply uniformKL P R u E hb hr hn hac
  · calc
      _ = ∑ i, u i * (∑ z, α z * F z (returnWord (n + i.val))) := by
        exact Finset.sum_congr rfl fun i _ => congrArg (u i * ·) (hP _ (hlen i))
      _ = 0 := annihilates_mixture u _ α (hann n)
  · calc
      _ = ∑ i, u i * (r * q (n + i.val)) := by
        exact Finset.sum_congr rfl fun i _ => congrArg (u i * ·) (hR _ (hlen i))
      _ = r * s := by dsimp [s]; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring

private theorem end_zeros (k : ℕ) :
    wordEnd Renewal.next 1 (List.replicate k false) = (1 / 2 : ℝ)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ', wordEnd_append, ih]
    simp [Renewal.next, pow_succ, div_eq_mul_inv]

private theorem weight_zeros (k : ℕ) :
    wordWeight Renewal.prob Renewal.next 1 (List.replicate k false) =
      ∏ i ∈ Finset.range k, Renewal.prob ((1 / 2 : ℝ)^i) false := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ', wordWeight_append, ih, end_zeros, Finset.prod_range_succ]
    simp

/-- The probability of a reset, `k` zeros and another reset given the incoming
posterior equals the first reset probability times the fixed return law. -/
theorem optimalLaw_return {L k : ℕ} (hk : k + 2 ≤ L) (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    eventMass (optimalLaw L x hx) (prefixEvent (returnWord k)) = Renewal.prob x true * Renewal.q k := by
  rw [optimalLaw_prefix_mass L x hx (returnWord k) (by simpa using hk)]
  have ht : Renewal.next x true = 1 := rfl
  rw [returnWord, wordWeight_cons, ht, wordWeight_append, weight_zeros, end_zeros,
    wordWeight_cons, wordWeight_nil, mul_one, Renewal.firstReturn_product]

/-- Uniform finite-block divergence for every distribution of the current
Markov input window and every incoming physical-state posterior. -/
theorem markovBlockGap {kX M : ℕ} (Q : MarkovInput kX M) (proj : Fin kX → Bool) :
    ∃ L : ℕ, 0 < L ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) (μ : ProbDist (Fin M → Fin kX))
        (P : ProbDist (Fin L → Bool)),
        (∀ v, P.pmf v = ∑ z, μ.pmf z * controlValue Q proj (List.ofFn v) z) →
        δ ≤ klDivergence P (optimalLaw L x hx) := by
  let F (z : Fin M → Fin kX) (u : List Bool) := controlValue Q proj u z
  have hrec : ∃ (m : ℕ) (u : Fin m → ℝ), (∃ i, u i ≠ 0) ∧
      ∀ n z, ∑ i, u i * F z (returnWord (n + i.val)) = 0 := exists_returnWord_annihilator Q proj
  have hnonrec : ∀ (m : ℕ) (u : Fin m → ℝ), (∃ i, u i ≠ 0) → ∃ n, ∑ i, u i * Renewal.q (n + i.val) ≠ 0 := by
    intro m u ⟨i, hi⟩
    by_contra! h
    apply hi
    exact nonrecurrence (mul_pos Renewal.b_pos (Real.exp_pos Renewal.c)) Renewal.a_pos Renewal.c_pos u 0 (fun n _ => h n) i
  obtain ⟨L, hL, δ, hδ, h⟩ := fixedBlockGap F Renewal.q Renewal.b_pos hrec hnonrec
  refine ⟨L, hL, δ, hδ, ?_⟩
  intro x hx μ P hP
  apply h P (optimalLaw L x hx) μ.pmf (Renewal.prob x true) (Renewal.b_le_prob_true hx) (absCont_optimalLaw P x hx)
  · intro k hk
    exact prefix_mass_of_mixture P μ.pmf F (fun z u => controlValue_consistent Q proj z u) hP _ (by simpa using hk)
  · intro k hk
    exact optimalLaw_return hk x hx

end OMA.S_itp_finite_state_channel_capacity.FSC.Gap



/-!
# Linear KL loss for the control projection of a catalogue Markov input

Conditioning on past control symbols produces an arbitrary distribution over
the input windows of the generator. A single block length and positive loss
apply to every such distribution and to every physical initial posterior.
-/

namespace OMA.S_itp_finite_state_channel_capacity.FSC


theorem markov_control_kl_linear {M : ℕ} (Q : MarkovInput 4 M) (proj : Fin 4 → Bool) :
    ∃ L : ℕ, 0 < L ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) (j : ℕ),
        (j : ℝ) * δ ≤ klDivergence (markovControlDist Q proj (M + j * L) (by omega))
          (optimalLaw (M + j * L) x hx) := by
  obtain ⟨L, hL, δ, hδ, hgap⟩ := Gap.markovBlockGap Q proj
  refine ⟨L, hL, δ, hδ, ?_⟩
  intro x hx
  let J (n : ℕ) (a : Fin n → Bool) : ProbDist (Fin L → Bool) :=
    optimalLaw L (wordEnd Renewal.next x (List.ofFn a)) (posteriorEnd_mem (List.ofFn a) hx)
  refine klDivergence_mixture_blocks_ge M L δ (markovControlDist Q proj)
    (fun n => optimalLaw n x hx) (fun w => controlDist Q proj w L) J ?_ ?_ ?_ ?_
  · exact fun n => optimalLaw_pos n x hx
  · intro n hn a
    obtain ⟨ρ, hρ⟩ := exists_window_posterior Q proj hn a
    exact ⟨ρ, hρ L⟩
  · exact fun _ a b => optimalLaw_append_pmf x hx a b
  · intro n a ρ D hD
    exact hgap _ (posteriorEnd_mem (List.ofFn a) hx) ρ D hD

end OMA.S_itp_finite_state_channel_capacity.FSC



/-! Finite-block estimates for the two suprema defining the catalogue's rates. -/

namespace OMA.S_itp_finite_state_channel_capacity.FSC


private theorem eventually_intercept_lt (B : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n → B < ε * (n : ℝ) := by
  obtain ⟨k, hk⟩ := exists_nat_gt (B / ε)
  refine ⟨k + 1, by omega, fun n hn => ?_⟩
  have hkn : (k : ℝ) ≤ n := by exact_mod_cast (show k ≤ n by omega)
  have h := (div_lt_iff₀ hε).mp (lt_of_lt_of_le hk hkn)
  simpa [mul_comm] using h

/-- The bounds use a common input law for the lower estimate at all physical states.
For the upper estimate it suffices to test one fixed initial state. -/
theorem capacity_eq_of_block_bounds {kX kY kS : ℕ} (W : FiniteStateChannel kX kY kS)
    (s : Fin kS) (C B : ℝ)
    (lower : ∀ n : ℕ, ∃ P : ProbDist (Fin n → Fin kX),
      ∀ t : Fin kS, (n : ℝ) * C - B ≤ fscBlockMI W n t P)
    (upper : ∀ (n : ℕ) (P : ProbDist (Fin n → Fin kX)),
      fscBlockMI W n s P ≤ (n : ℝ) * C + B) :
    fscCapacity W = C := by
  have block (n : ℕ) : (n : ℝ) * C - B ≤ fscMaxMinMI W n ∧
      fscMaxMinMI W n ≤ (n : ℝ) * C + B := by
    obtain ⟨P, hP⟩ := lower n
    let S := {m : ℝ | ∃ P : ProbDist (Fin n → Fin kX), ∀ t : Fin kS, m ≤ fscBlockMI W n t P}
    have mem : (n : ℝ) * C - B ∈ S := ⟨P, hP⟩
    have ub : ∀ m ∈ S, m ≤ (n : ℝ) * C + B := fun _ ⟨Q, hQ⟩ => (hQ s).trans (upper n Q)
    exact ⟨le_csSup ⟨_, ub⟩ mem, csSup_le ⟨_, mem⟩ ub⟩
  let S := {r : ℝ | ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n →
      r - ε ≤ fscMaxMinMI W n / (n : ℝ)}
  change sSup S = C
  have hmem : C ∈ S := by
    intro ε hε
    obtain ⟨N, hN, hB⟩ := eventually_intercept_lt B hε
    refine ⟨N, hN, fun n hn => ?_⟩
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hN.trans_le hn
    apply (le_div_iff₀ hn').mpr
    have hb := hB n hn
    have hl := (block n).1
    linarith only [hb, hl]
  have ub : ∀ r ∈ S, r ≤ C := by
    intro r hr
    by_contra! h
    let ε := (r - C) / 2
    have hε : 0 < ε := by dsimp [ε]; linarith
    obtain ⟨k, hk, hrate⟩ := hr ε hε
    obtain ⟨l, _, hB⟩ := eventually_intercept_lt B hε
    let n := max k l
    have hkn : k ≤ n := le_max_left _ _
    have hln : l ≤ n := le_max_right _ _
    have hn : 0 < (n : ℝ) := by exact_mod_cast hk.trans_le hkn
    have hrn := (le_div_iff₀ hn).mp (hrate n hkn)
    have hb := hB n hln
    have hu := (block n).2
    dsimp [ε] at hrn hb
    linarith only [hrn, hb, hu]
  exact le_antisymm (csSup_le ⟨_, hmem⟩ ub) (le_csSup ⟨C, ub⟩ hmem)

/-- The catalogue's liminf quantifiers only require an upper bound along an
unbounded subsequence. The prefix of `M` symbols may have any initial law. -/
theorem markovRate_lt_of_block_loss {kX kY kS M : ℕ}
    (W : FiniteStateChannel kX kY kS) (Q : MarkovInput kX M)
    (D : ∀ (n : ℕ), M ≤ n → ProbDist (Fin n → Fin kX))
    (hD : ∀ (n : ℕ) (h : M ≤ n), (D n h).pmf = markovBlockProb Q n h)
    (s : Fin kS) {C B δ : ℝ} (hC : 0 < C) (hδ : 0 < δ) {L : ℕ} (hL : 0 < L)
    (upper : ∀ j : ℕ, fscBlockMI W (M + j * L) s (D _ (Nat.le_add_right _ _)) ≤
      ((M + j * L : ℕ) : ℝ) * C + B - (j : ℝ) * δ) :
    fscMarkovRate W Q < C := by
  let S := {r : ℝ | ∀ ε : ℝ, 0 < ε → ∃ (N : ℕ) (hMN : M ≤ N),
    ∀ (n : ℕ) (hn : N ≤ n) (t : Fin kS),
      r - ε ≤ fscBlockMI W n t (D n (hMN.trans hn)) / (n : ℝ)}
  have hS : fscMarkovRate W Q = sSup S := by
    simp only [S, fscMarkovRate, fscBlockMI, hD]
  rw [hS]
  rcases S.eq_empty_or_nonempty with hempty | hne
  · simpa [hempty, Real.sSup_empty] using hC
  have hL' : 0 < (L : ℝ) := by exact_mod_cast hL
  let R := C - δ / (L : ℝ)
  have hR : R < C := sub_lt_self _ (div_pos hδ hL')
  refine lt_of_le_of_lt (csSup_le hne ?_) hR
  intro r hr
  by_contra! h
  let ε := (r - R) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  obtain ⟨N, _, hrate⟩ := hr ε hε
  obtain ⟨k, hk, hint⟩ := eventually_intercept_lt (B + (M : ℝ) * (δ / L)) hε
  let j := max N k
  let n := M + j * L
  have hjn : j ≤ n := by
    have hj : j * 1 ≤ j * L := Nat.mul_le_mul_left j hL
    dsimp [n]; omega
  have hNn : N ≤ n := (le_max_left _ _).trans hjn
  have hkn : k ≤ n := (le_max_right _ _).trans hjn
  have hn : 0 < (n : ℝ) := by exact_mod_cast hk.trans_le hkn
  have hrn := (le_div_iff₀ hn).mp (hrate n hNn s)
  have hBn := hint n hkn
  have hu := upper j
  change fscBlockMI W n s _ ≤ (n : ℝ) * C + B - (j : ℝ) * δ at hu
  have hcross : ((j : ℝ) * (L : ℝ)) * (δ / L) = (j : ℝ) * δ := by
    rw [mul_assoc, mul_div_cancel₀ _ hL'.ne']
  have hform : (n : ℝ) * C + B - (j : ℝ) * δ =
      (n : ℝ) * R + (B + (M : ℝ) * (δ / L)) := by
    dsimp [n, R]
    push_cast
    linarith only [hcross]
  rw [hform] at hu
  dsimp [ε] at hrn hBn
  linarith only [hrn, hBn, hu]

end OMA.S_itp_finite_state_channel_capacity.FSC



/-!
# Leonard MacEachern's two-state reset/erasure counterexample

The receiver sees the control and the revealed payload bits. Independent fair
payloads attain the resulting entropy bound at every blocklength. A bounded
potential identifies the optimal control law. The probabilities of its return
words violate every finite linear recurrence, whereas a fixed Markov kernel on
input windows obeys such a recurrence under every initialization. Applying a
finite-block divergence bound repeatedly gives strict loss in the catalogue's
asymptotic rate.
-/

open scoped BigOperators

namespace OMA.S_itp_finite_state_channel_capacity.FSC


/-- The optimizer with initial state zero and fair payloads supplies a common
lower bound for both physical initial states. -/
theorem channel_capacity : fscCapacity channel = capacityBits := by
  have hx : (0 : ℝ) ∈ Set.Icc 0 1 := by simp
  apply capacity_eq_of_block_bounds channel 0 capacityBits boundaryBits
  · intro n
    let A := optimalLaw n 0 hx
    refine ⟨fairPayloadInput A, fun s => ?_⟩
    rw [fscBlockMI_fairPayloadInput]
    apply (blockDeficit_optimal_lower n 0 hx).trans
    apply add_le_add le_rfl
    refine Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ (A.nonneg a)
    apply rewardSum_mono
    split <;> norm_num
  · intro n P
    have hb := fscBlockMI_le_entropy_reward n 0 P
    have hd := blockDeficit_upper n 0 hx (inputControlLaw P)
    have hk := Bridge.klDivergence_nonneg (inputControlLaw P) (optimalLaw n 0 hx)
      (absCont_optimalLaw (inputControlLaw P) 0 hx)
    simp only [show (0 : Fin 2) ≠ 1 by decide, ite_false] at hb
    exact hb.trans (hd.trans (sub_le_self _ hk))

/-- Every catalogue input kernel, with any distribution on its initial window,
has a strict asymptotic rate loss on the concrete rational channel. -/
theorem channel_markovRate_lt {M : ℕ} (Q : MarkovInput 4 M) :
    fscMarkovRate channel Q < capacityBits := by
  have hx : (0 : ℝ) ∈ Set.Icc 0 1 := by simp
  obtain ⟨L, hL, δ, hδ, hgap⟩ := markov_control_kl_linear Q control
  apply markovRate_lt_of_block_loss channel Q (markovDist Q) (fun _ _ => rfl) 0 capacityBits_pos hδ hL (B := boundaryBits)
  intro j
  let n := M + j * L
  let P := markovDist Q n (Nat.le_add_right _ _)
  have hb := fscBlockMI_le_entropy_reward n 0 P
  have hd := blockDeficit_upper n 0 hx (inputControlLaw P)
  have hk : (j : ℝ) * δ ≤ klDivergence (inputControlLaw P) (optimalLaw n 0 hx) := hgap 0 hx j
  simp only [show (0 : Fin 2) ≠ 1 by decide, ite_false] at hb
  exact hb.trans (hd.trans (sub_le_sub_left hk _))

end OMA.S_itp_finite_state_channel_capacity.FSC



open OMA.S_itp_finite_state_channel_capacity

theorem OMA.solution : type_of% @OMA.S_itp_finite_state_channel_capacity.main := by
  exact ⟨FSC.channel, FSC.channel_indecomposable, fun _ Q => FSC.channel_capacity ▸ FSC.channel_markovRate_lt Q⟩
