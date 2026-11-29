import OMAStatements.S_itp_two_way_channel_capacity
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.InformationTheory.KullbackLeibler.ChainRule
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.Probability.ProbabilityMassFunction.Basic
import Mathlib.Tactic

/-!
# A two-way channel with strict loss at every finite strategy horizon

Adapted from the certified information-theory-problems proof and its finite entropy lemmas.
The retuned Dueck channel uses the transmission scheme of Weng, Alajaji and Linder, Example 4.
Proof archive: https://doi.org/10.5281/zenodo.24618292
-/

/-
MIT License

Copyright (c) 2026 Leonard MacEachern

Permission is hereby granted, free of charge, to any person obtaining a copy of this software and
associated documentation files (the "Software"), to deal in the Software without restriction, including
without limitation the rights to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is furnished to do so, subject to the
following conditions:

The above copyright notice and this permission notice shall be included in all copies or substantial
portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR IMPLIED, INCLUDING BUT NOT
LIMITED TO THE WARRANTIES OF MERCHANTABILITY, FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO
EVENT SHALL THE AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER LIABILITY, WHETHER
IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM, OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE
USE OR OTHER DEALINGS IN THE SOFTWARE.
-/

section
open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory
namespace OMA.S_itp_two_way_channel_capacity
variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]

/-- The binary entropy function `h(p) = -p log₂ p - (1 - p) log₂ (1 - p)`. -/
noncomputable def binaryEntropy (p : ℝ) : ℝ :=
  negPLogP p + negPLogP (1 - p)

namespace ProbDist
/-- Uniform distribution on a nonempty finite type. -/
noncomputable def uniform [Nonempty α] : ProbDist α where
  pmf := fun _ => (1 : ℝ) / (Fintype.card α : ℝ)
  nonneg := fun _ => by positivity
  sum_one := by
    have hcard : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp [hcard]
end ProbDist

namespace ProbDist
/-- Bernoulli distribution `Bern(p)` on `Bool` for `0 ≤ p ≤ 1`. -/
def bernoulli (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : ProbDist Bool where
  pmf := fun b => if b then p else 1 - p
  nonneg := fun b => by cases b <;> simp <;> linarith
  sum_one := by simp
end ProbDist

namespace ProbDist
/-- First marginal of a joint distribution on `α × β`. -/
def fst (P : ProbDist (α × β)) : ProbDist α where
  pmf := fun a => ∑ b : β, P.pmf (a, b)
  nonneg := fun a => Finset.sum_nonneg (fun b _ => P.nonneg (a, b))
  sum_one := by
    rw [← Fintype.sum_prod_type']
    exact P.sum_one
end ProbDist

namespace ProbDist
/-- Second marginal of a joint distribution on `α × β`. -/
def snd (P : ProbDist (α × β)) : ProbDist β where
  pmf := fun b => ∑ a : α, P.pmf (a, b)
  nonneg := fun b => Finset.sum_nonneg (fun a _ => P.nonneg (a, b))
  sum_one := by
    rw [Finset.sum_comm, ← Fintype.sum_prod_type']
    exact P.sum_one
end ProbDist

namespace ProbDist
/-- Independent product of two distributions. -/
def prod (P : ProbDist α) (Q : ProbDist β) : ProbDist (α × β) where
  pmf := fun ab => P.pmf ab.1 * Q.pmf ab.2
  nonneg := fun ab => mul_nonneg (P.nonneg ab.1) (Q.nonneg ab.2)
  sum_one := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, Q.sum_one, mul_one, P.sum_one]
end ProbDist

/-- Conditional entropy `H(X | Y) = H(X, Y) - H(Y)` in bits. -/
noncomputable def condEntropy {α β : Type*} [Fintype α] [Fintype β] (P : ProbDist (α × β)) : ℝ :=
  shannonEntropy P - shannonEntropy P.snd

/-- Mutual information `I(X; Y) = H(X) + H(Y) - H(X, Y)` in bits. -/
noncomputable def mutualInfo {α β : Type*} [Fintype α] [Fintype β] (P : ProbDist (α × β)) : ℝ :=
  shannonEntropy P.fst + shannonEntropy P.snd - shannonEntropy P

/-- Kullback-Leibler divergence `D(P ‖ Q)` in bits (returns `0` on zero-mass support,
    assuming `P ≪ Q` when finite). -/
noncomputable def klDivergence {α : Type*} [Fintype α] (P Q : ProbDist α) : ℝ :=
  ∑ a : α, if P.pmf a ≤ 0 then 0 else P.pmf a * log2 (P.pmf a / Q.pmf a)

/-- Absolute continuity predicate `P ≪ Q` for finite distributions. -/
def AbsCont {α : Type*} [Fintype α] (P Q : ProbDist α) : Prop :=
  ∀ a : α, Q.pmf a = 0 → P.pmf a = 0

end OMA.S_itp_two_way_channel_capacity
end

section
open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory
namespace OMA.S_itp_two_way_channel_capacity.Bridge
variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]

/-- Convert a finite distribution `P : ProbDist α` into a Mathlib `PMF α`. -/
noncomputable def toPMF (P : ProbDist α) : PMF α :=
  ⟨fun a => ENNReal.ofReal (P.pmf a), by
    convert hasSum_fintype (fun a => ENNReal.ofReal (P.pmf a))
    rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => P.nonneg a), P.sum_one, ENNReal.ofReal_one]⟩

@[simp]
lemma toPMF_apply (P : ProbDist α) (a : α) : toPMF P a = ENNReal.ofReal (P.pmf a) := rfl

/-- Convert a finite distribution `P : ProbDist α` into a Mathlib probability measure. -/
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

/-- **Gibbs' Inequality** (Cover & Thomas, Theorem 2.6.3), inherited directly from Mathlib's
    `InformationTheory.klDiv`: `D(P ‖ Q) ≥ 0` whenever `P ≪ Q`. -/
theorem klDivergence_nonneg (P Q : ProbDist α) (hac : AbsCont P Q) :
    0 ≤ klDivergence P Q := by
  let _ : MeasurableSpace α := ⊤
  have _ : DiscreteMeasurableSpace α := ⟨fun _ => trivial⟩
  have h := klDivergence_eq_toReal_klDiv P Q hac
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hnonneg : 0 ≤ Real.log 2 * klDivergence P Q := by
    rw [h]; exact ENNReal.toReal_nonneg
  exact nonneg_of_mul_nonneg_right hnonneg hlog2

/-- **KL Divergence Equality Case** (Cover & Thomas, Theorem 2.6.3), inherited directly from
    Mathlib's `InformationTheory.klDiv_eq_zero_iff`: `D(P ‖ Q) = 0 ↔ P = Q` whenever `P ≪ Q`. -/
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

/-- **Data Processing Inequality for Deterministic Maps** (Cover & Thomas, §2.8),
    inherited directly from Mathlib's `InformationTheory.klDiv_map_le`. -/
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

lemma pmf_le_one (P : ProbDist α) (a : α) : P.pmf a ≤ 1 := by
  calc P.pmf a
    _ ≤ ∑ x : α, P.pmf x :=
        Finset.single_le_sum (fun x _ => P.nonneg x) (Finset.mem_univ a)
    _ = 1 := P.sum_one

/-- Any distribution on a nonempty finite type is absolutely continuous w.r.t. the uniform distribution. -/
lemma absCont_uniform [Nonempty α] (P : ProbDist α) : AbsCont P ProbDist.uniform := by
  intro a h0
  exfalso
  simp [ProbDist.uniform] at h0

/-- Identity `D(P ‖ Unif) = log₂ |α| - H(P)` (Cover & Thomas, Theorem 2.6.4 proof). -/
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

/-- **Maximum Entropy Bound** (Cover & Thomas, Theorem 2.6.4): `H(X) ≤ log₂ |α|`. -/
theorem shannonEntropy_le_log2_card [Nonempty α] (P : ProbDist α) :
    shannonEntropy P ≤ log2 (Fintype.card α : ℝ) := by
  have h := klDivergence_nonneg P ProbDist.uniform (absCont_uniform P)
  rw [klDivergence_uniform] at h
  linarith

/-- Every joint distribution `P_{XY}` is absolutely continuous w.r.t. the product of its marginals `P_X × P_Y`. -/
lemma absCont_prod_marginals (P : ProbDist (α × β)) : AbsCont P (P.fst.prod P.snd) := by
  intro ⟨a, b⟩ h0
  simp only [ProbDist.prod, mul_eq_zero] at h0
  rcases h0 with hfst | hsnd
  · have hle : P.pmf (a, b) ≤ P.fst.pmf a :=
      Finset.single_le_sum (fun b' _ => P.nonneg (a, b')) (Finset.mem_univ b)
    linarith [P.nonneg (a, b)]
  · have hle : P.pmf (a, b) ≤ P.snd.pmf b :=
      Finset.single_le_sum (fun a' _ => P.nonneg (a', b)) (Finset.mem_univ a)
    linarith [P.nonneg (a, b)]

/-- **Mutual Information as KL Divergence** (Cover & Thomas, Eq. 2.28):
    `I(X; Y) = D(P_{XY} ‖ P_X × P_Y)`. -/
theorem mutualInfo_eq_klDivergence (P : ProbDist (α × β)) :
    mutualInfo P = klDivergence P (P.fst.prod P.snd) := by
  have hlog2_mul : ∀ x y : ℝ, 0 < x → 0 < y → log2 (x * y) = log2 x + log2 y := fun x y hx hy => by
    unfold log2; rw [Real.log_mul (ne_of_gt hx) (ne_of_gt hy), add_div]
  have hlog2_div : ∀ x y : ℝ, 0 < x → 0 < y → log2 (x / y) = log2 x - log2 y := fun x y hx hy => by
    unfold log2; rw [Real.log_div (ne_of_gt hx) (ne_of_gt hy), sub_div]
  have hterm : ∀ ab : α × β,
      (if P.pmf ab ≤ 0 then (0 : ℝ) else P.pmf ab * log2 (P.pmf ab / (P.fst.prod P.snd).pmf ab)) =
        -negPLogP (P.pmf ab) - P.pmf ab * log2 (P.fst.pmf ab.1) - P.pmf ab * log2 (P.snd.pmf ab.2) := by
    intro ⟨a, b⟩
    by_cases hp : P.pmf (a, b) ≤ 0
    · have hp0 : P.pmf (a, b) = 0 := le_antisymm hp (P.nonneg (a, b))
      simp [hp0, negPLogP]
    · have hpos : 0 < P.pmf (a, b) := lt_of_not_ge hp
      have hfst : 0 < P.fst.pmf a := lt_of_lt_of_le hpos
        (Finset.single_le_sum (fun b' _ => P.nonneg (a, b')) (Finset.mem_univ b))
      have hsnd : 0 < P.snd.pmf b := lt_of_lt_of_le hpos
        (Finset.single_le_sum (fun a' _ => P.nonneg (a', b)) (Finset.mem_univ a))
      simp only [ite_eq_right_iff.mpr (fun h => absurd h hp), negPLogP, ProbDist.prod]
      rw [hlog2_div _ _ hpos (mul_pos hfst hsnd), hlog2_mul _ _ hfst hsnd]
      ring
  have hsum_fst : ∑ ab : α × β, P.pmf ab * log2 (P.fst.pmf ab.1) = -shannonEntropy P.fst := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.sum_mul]
    unfold shannonEntropy
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    change P.fst.pmf a * log2 (P.fst.pmf a) = -negPLogP (P.fst.pmf a)
    by_cases hfa : P.fst.pmf a ≤ 0
    · have h0 : P.fst.pmf a = 0 := le_antisymm hfa (P.fst.nonneg a)
      simp [h0, negPLogP]
    · simp [negPLogP, hfa]
  have hsum_snd : ∑ ab : α × β, P.pmf ab * log2 (P.snd.pmf ab.2) = -shannonEntropy P.snd := by
    rw [Fintype.sum_prod_type_right]
    simp_rw [← Finset.sum_mul]
    unfold shannonEntropy
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    change P.snd.pmf b * log2 (P.snd.pmf b) = -negPLogP (P.snd.pmf b)
    by_cases hsb : P.snd.pmf b ≤ 0
    · have h0 : P.snd.pmf b = 0 := le_antisymm hsb (P.snd.nonneg b)
      simp [h0, negPLogP]
    · simp [negPLogP, hsb]
  unfold klDivergence mutualInfo
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  change shannonEntropy P.fst + shannonEntropy P.snd - shannonEntropy P =
    -shannonEntropy P - (∑ ab : α × β, P.pmf ab * log2 (P.fst.pmf ab.1)) -
      (∑ ab : α × β, P.pmf ab * log2 (P.snd.pmf ab.2))
  rw [hsum_fst, hsum_snd]
  ring

/-- **Non-negativity of Mutual Information** (Cover & Thomas, Eq. 2.90): `I(X; Y) ≥ 0`. -/
theorem mutualInfo_nonneg (P : ProbDist (α × β)) : 0 ≤ mutualInfo P := by
  rw [mutualInfo_eq_klDivergence]
  exact klDivergence_nonneg P (P.fst.prod P.snd) (absCont_prod_marginals P)

/-- **Mutual Information Equality Case** (Cover & Thomas, Eq. 2.90):
    `I(X; Y) = 0 ↔ P_{XY} = P_X × P_Y`. -/
theorem mutualInfo_eq_zero_iff_indep (P : ProbDist (α × β)) :
    mutualInfo P = 0 ↔ P = P.fst.prod P.snd := by
  rw [mutualInfo_eq_klDivergence]
  exact klDivergence_eq_zero_iff P (P.fst.prod P.snd) (absCont_prod_marginals P)

/-- **Conditioning Reduces Entropy** (Cover & Thomas, Theorem 2.6.5): `H(X | Y) ≤ H(X)`. -/
theorem condEntropy_le_shannonEntropy (P : ProbDist (α × β)) :
    condEntropy P ≤ shannonEntropy P.fst := by
  have h := mutualInfo_nonneg P
  unfold mutualInfo at h
  unfold condEntropy
  linarith

/-- **Data Processing Inequality for Deterministic Post-Processing** (Cover & Thomas, Theorem 2.8.1):
    `I(X; f(Y)) ≤ I(X; Y)`. -/
theorem mutualInfo_map_right_le (P : ProbDist (α × β)) (f : β → γ) :
    mutualInfo (P.map (Prod.map id f)) ≤ mutualInfo P := by
  classical
  have hfst : (P.map (Prod.map id f)).fst = P.fst := by
    cases P with | mk pmf h0 h1 =>
    unfold ProbDist.fst ProbDist.map
    congr
    funext a
    simp only [Prod.map, id_eq]
    rw [Finset.sum_comm]
    rw [Fintype.sum_prod_type]
    have hinner : ∀ a' : α, ∑ b' : β, ∑ c : γ,
        (if (a', f b') = (a, c) then pmf (a', b') else 0) =
        if a' = a then ∑ b' : β, pmf (a', b') else 0 := by
      intro a'
      by_cases ha : a' = a
      · subst ha
        simp only [↓reduceIte, Prod.mk.injEq, true_and]
        refine Finset.sum_congr rfl fun b' _ => by simp
      · simp [ha]
    simp_rw [hinner]
    simp
  have hsnd : (P.map (Prod.map id f)).snd = P.snd.map f := by
    cases P with | mk pmf h0 h1 =>
    unfold ProbDist.snd ProbDist.map
    congr
    funext c
    simp only [Prod.map, id_eq]
    rw [Finset.sum_comm]
    rw [Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hfb : f b = c
    · subst hfb
      simp only [↓reduceIte, Prod.mk.injEq, and_true]
      refine Finset.sum_congr rfl fun a' _ => by simp
    · simp [hfb]
  have hprod : (P.fst.prod P.snd).map (Prod.map id f) =
      (P.map (Prod.map id f)).fst.prod (P.map (Prod.map id f)).snd := by
    rw [hfst, hsnd]
    unfold ProbDist.prod ProbDist.map
    congr
    funext ⟨a, c⟩
    simp only [Prod.map, id_eq]
    rw [Fintype.sum_prod_type]
    have hinner : ∀ a' : α, ∑ b' : β,
        (if (a', f b') = (a, c) then P.fst.pmf a' * P.snd.pmf b' else 0) =
        if a' = a then P.fst.pmf a * ∑ b' : β, (if f b' = c then P.snd.pmf b' else 0) else 0 := by
      intro a'
      by_cases ha : a' = a
      · subst ha
        simp only [↓reduceIte, Prod.mk.injEq, true_and, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b' _ => by split_ifs <;> ring
      · simp [ha]
    simp_rw [hinner]
    simp
  rw [mutualInfo_eq_klDivergence, mutualInfo_eq_klDivergence, ← hprod]
  exact klDivergence_map_le (Prod.map id f) P (P.fst.prod P.snd) (absCont_prod_marginals P)

end OMA.S_itp_two_way_channel_capacity.Bridge
end

section
open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory
namespace OMA.S_itp_two_way_channel_capacity.Bridge
variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]

lemma log2_mul_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    log2 (x * y) = log2 x + log2 y := by
  unfold log2; rw [Real.log_mul (ne_of_gt hx) (ne_of_gt hy), add_div]

lemma negPLogP_zero : negPLogP 0 = 0 := by simp [negPLogP]

/-- Bijections preserve Shannon entropy: `H(e(X)) = H(X)`. -/
theorem shannonEntropy_map_equiv (e : α ≃ β) (P : ProbDist α) :
    shannonEntropy (P.map e) = shannonEntropy P := by
  classical
  have hpmf : ∀ b : β, (P.map e).pmf b = P.pmf (e.symm b) := by
    intro b
    unfold ProbDist.map
    dsimp only
    rw [Finset.sum_eq_single (e.symm b)]
    · simp
    · intro a _ hne
      have : e a ≠ b := fun h => hne (e.symm_apply_eq.mpr h.symm).symm
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  unfold shannonEntropy
  simp_rw [hpmf]
  exact Fintype.sum_equiv e.symm _ _ (fun _ => rfl)

/-- **Additivity for Independent Variables**: `H(P × Q) = H(P) + H(Q)`. -/
theorem shannonEntropy_prod (P : ProbDist α) (Q : ProbDist β) :
    shannonEntropy (P.prod Q) = shannonEntropy P + shannonEntropy Q := by
  have hfst : (P.prod Q).fst = P := by
    unfold ProbDist.fst ProbDist.prod
    congr; funext a; simp [← Finset.mul_sum, Q.sum_one]
  have hsnd : (P.prod Q).snd = Q := by
    unfold ProbDist.snd ProbDist.prod
    congr; funext b; simp [← Finset.sum_mul, P.sum_one]
  have hmi : mutualInfo (P.prod Q) = 0 := by
    rw [mutualInfo_eq_zero_iff_indep, hfst, hsnd]
  unfold mutualInfo at hmi
  rw [hfst, hsnd] at hmi
  linarith

/-- **Non-negativity of Conditional Entropy** (Cover & Thomas, §2.2): `H(X | Y) ≥ 0`. -/
theorem condEntropy_nonneg (P : ProbDist (α × β)) : 0 ≤ condEntropy P := by
  unfold condEntropy shannonEntropy
  rw [Fintype.sum_prod_type_right, ← Finset.sum_sub_distrib]
  refine Finset.sum_nonneg fun b _ => ?_
  have hterm : ∀ a : α, P.pmf (a, b) ≤ P.snd.pmf b := fun a =>
    Finset.single_le_sum (fun a' _ => P.nonneg (a', b)) (Finset.mem_univ a)
  by_cases hb : P.snd.pmf b ≤ 0
  · have hb0 : P.snd.pmf b = 0 := le_antisymm hb (P.snd.nonneg b)
    have hall : ∀ a : α, P.pmf (a, b) = 0 := fun a => le_antisymm (by linarith [hterm a]) (P.nonneg (a, b))
    simp [hb0, hall, negPLogP]
  · have hbpos : 0 < P.snd.pmf b := lt_of_not_ge hb
    have hle : ∀ a : α, -P.pmf (a, b) * log2 (P.snd.pmf b) ≤ negPLogP (P.pmf (a, b)) := by
      intro a
      by_cases ha : P.pmf (a, b) ≤ 0
      · have ha0 : P.pmf (a, b) = 0 := le_antisymm ha (P.nonneg (a, b))
        simp [ha0, negPLogP]
      · have hapos : 0 < P.pmf (a, b) := lt_of_not_ge ha
        simp only [negPLogP, ite_eq_right_iff.mpr (fun h => absurd h ha)]
        have hlog : log2 (P.pmf (a, b)) ≤ log2 (P.snd.pmf b) := by
          unfold log2
          have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
          exact div_le_div_of_nonneg_right (Real.log_le_log hapos (hterm a)) (le_of_lt hlog2)
        nlinarith
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun a _ => hle a)
    have hlhs : ∑ a : α, (-P.pmf (a, b) * log2 (P.snd.pmf b)) = negPLogP (P.snd.pmf b) := by
      simp_rw [neg_mul, Finset.sum_neg_distrib, ← Finset.sum_mul]
      change -(P.snd.pmf b * log2 (P.snd.pmf b)) = negPLogP (P.snd.pmf b)
      simp only [negPLogP, ite_eq_right_iff.mpr (fun h => absurd h hb)]
      ring
    linarith

/-- Upper bound on conditional entropy: `H(X | Y) ≤ log₂ |α|`. -/
theorem condEntropy_le_log2_card [Nonempty α] (P : ProbDist (α × β)) :
    condEntropy P ≤ log2 (Fintype.card α : ℝ) :=
  le_trans (condEntropy_le_shannonEntropy P) (shannonEntropy_le_log2_card P.fst)

/-- **Deterministic Functions Reduce Entropy**: `H(f(X)) ≤ H(X)`. -/
theorem shannonEntropy_map_le (f : α → β) (P : ProbDist α) :
    shannonEntropy (P.map f) ≤ shannonEntropy P := by
  classical
  let Q : ProbDist (α × β) := P.map (fun a => (a, f a))
  have hQ_snd : Q.snd = P.map f := by
    unfold Q ProbDist.snd ProbDist.map
    congr; funext b
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single a]
    · simp
    · intro a' _ hne; simp [hne.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hQ_ent : shannonEntropy Q = shannonEntropy P := by
    unfold Q shannonEntropy ProbDist.map
    dsimp only
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single (f a)]
    · congr 1
      rw [Finset.sum_eq_single a]
      · simp
      · intro a' _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro b _ hne
      rw [Finset.sum_eq_zero fun a' _ => by
        split_ifs with h
        · exact absurd ((Prod.mk.inj h).1 ▸ (Prod.mk.inj h).2) hne.symm
        · rfl, negPLogP_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hce := condEntropy_nonneg Q
  unfold condEntropy at hce
  rw [hQ_snd, hQ_ent] at hce
  linarith

lemma map_comp_eq {δ : Type*} [Fintype δ] (P : ProbDist α) (f : α → β) (g : β → δ) :
    (P.map f).map g = P.map (g ∘ f) := by
  classical
  unfold ProbDist.map
  congr
  funext d
  simp only [Function.comp_apply]
  trans (∑ b : β, ∑ a : α, if g b = d ∧ f a = b then P.pmf a else 0)
  · refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hgb : g b = d
    · simp [hgb]
    · simp [hgb]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single (f a)]
    · simp
    · intro b _ hne; simp [hne.symm]
    · intro h; exact absurd (Finset.mem_univ _) h

end OMA.S_itp_two_way_channel_capacity.Bridge
end

section
open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory
open Real
namespace OMA.S_itp_two_way_channel_capacity.Known
open OMA.S_itp_two_way_channel_capacity.Bridge
variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]

private lemma log_two_pos' : 0 < Real.log 2 := Real.log_pos one_lt_two

/-- `negPLogP` agrees with Mathlib's `Real.negMulLog` (in nats) divided by `log 2`
on `[0, ∞)`. -/
theorem negPLogP_eq_negMulLog {p : ℝ} (hp : 0 ≤ p) :
    negPLogP p = Real.negMulLog p / Real.log 2 := by
  unfold negPLogP log2 Real.negMulLog
  split_ifs with h
  · have : p = 0 := le_antisymm h hp
    simp [this]
  · ring

/-- The project's `binaryEntropy` (bits) is Mathlib's `Real.binEntropy` (nats) divided by
`log 2`, on `[0,1]` (Cover–Thomas eq. (2.5)). -/
theorem binaryEntropy_eq_binEntropy {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    binaryEntropy p = Real.binEntropy p / Real.log 2 := by
  rw [binaryEntropy, negPLogP_eq_negMulLog hp0, negPLogP_eq_negMulLog (sub_nonneg.2 hp1),
    Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, add_div]

/-- Binary entropy is at most one bit, `h(p) ≤ 1` on `[0,1]` (Cover–Thomas Example 2.1.1). -/
theorem binaryEntropy_le_one {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : binaryEntropy p ≤ 1 := by
  rw [binaryEntropy_eq_binEntropy hp0 hp1, div_le_one log_two_pos']
  exact Real.binEntropy_le_log_two

/-- `h(1/2) = 1` bit (Cover–Thomas Example 2.1.1). -/
theorem binaryEntropy_half : binaryEntropy (1 / 2) = 1 := by
  rw [binaryEntropy_eq_binEntropy (by norm_num) (by norm_num), one_div, Real.binEntropy_two_inv,
    div_self log_two_pos'.ne']

end OMA.S_itp_two_way_channel_capacity.Known
end

section
open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory
namespace OMA.S_itp_two_way_channel_capacity.Known.Operational
open OMA.S_itp_two_way_channel_capacity.Bridge
variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]

/-- Two finite distributions with the same pmf are equal (Cover–Thomas §2.1). -/
theorem probDist_eq_of_pmf {P Q : ProbDist α} (h : ∀ a, P.pmf a = Q.pmf a) : P = Q := by
  cases P; cases Q
  congr
  funext a
  exact h a

/-- Entropy is invariant under injective relabelling (Cover–Thomas §2.1, Problem 2.4). -/
theorem shannonEntropy_map_of_injective (f : α → β) (hf : Function.Injective f)
    (P : ProbDist α) : shannonEntropy (P.map f) = shannonEntropy P := by
  classical
  have himg : ∀ a, (P.map f).pmf (f a) = P.pmf a := by
    intro a
    simp only [ProbDist.map]
    rw [Finset.sum_eq_single a]
    · simp
    · intro a' _ hne
      simp [hf.ne hne]
    · simp
  have hout : ∀ b ∉ Finset.univ.image f, (P.map f).pmf b = 0 := by
    intro b hb
    simp only [ProbDist.map]
    refine Finset.sum_eq_zero fun a _ => ?_
    have hne : f a ≠ b := fun h => hb (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, h⟩)
    simp [hne]
  unfold shannonEntropy
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f))
    (fun b _ hb => by rw [hout b hb, negPLogP_zero])]
  rw [Finset.sum_image (fun a _ a' _ h => hf h)]
  simp only [himg]

/-- The pushforward along `Prod.fst` is the first marginal (Cover–Thomas §2.2). -/
theorem map_fst_eq_fst (R : ProbDist (α × β)) : R.map Prod.fst = R.fst := by
  classical
  refine probDist_eq_of_pmf fun a => ?_
  simp only [ProbDist.map, ProbDist.fst]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single a]
  · simp
  · intro a' _ h; simp [h]
  · simp

/-- The pushforward along `Prod.snd` is the second marginal (Cover–Thomas §2.2). -/
theorem map_snd_eq_snd (R : ProbDist (α × β)) : R.map Prod.snd = R.snd := by
  classical
  refine probDist_eq_of_pmf fun b => ?_
  simp only [ProbDist.map, ProbDist.snd]
  rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single b]
  · simp
  · intro b' _ h; simp [h]
  · simp

/-- Pushforwards along maps that agree on the support coincide. -/
theorem map_congr_of_support (P : ProbDist α) {f g : α → β}
    (h : ∀ a, P.pmf a ≠ 0 → f a = g a) : P.map f = P.map g := by
  classical
  refine probDist_eq_of_pmf fun b => ?_
  simp only [ProbDist.map]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : P.pmf a = 0
  · simp [ha]
  · rw [h a ha]

end OMA.S_itp_two_way_channel_capacity.Known.Operational
end

/-! ## Channel and objective function -/

section ChannelModel

namespace OMA.S_itp_two_way_channel_capacity.Solutions.TwoWayChannelCapacity


abbrev BitPair := Bool × Bool
abbrev Out := Bool × Bool × Bool

noncomputable def inBits : Fin 4 ≃ BitPair :=
  Fintype.equivOfCardEq (by simp [Fintype.card_prod])

noncomputable def outBits : Fin 8 ≃ Out :=
  Fintype.equivOfCardEq (by simp [Fintype.card_prod])

def emit (x₁ x₂ n : BitPair) : Out × Out :=
  ((x₁.1 && x₂.1, xor x₂.2 n.1, n.2), (x₁.1 && x₂.1, xor x₁.2 n.2, n.1))

noncomputable def emitFin (x : Fin 4 × Fin 4) (n : BitPair) : Fin 8 × Fin 8 :=
  let y := emit (inBits x.1) (inBits x.2) n
  (outBits.symm y.1, outBits.symm y.2)

noncomputable def channel (N : ProbDist BitPair) : TwoWayChannel (Fin 4) (Fin 4) (Fin 8) (Fin 8) where
  trans x := (N.map (emitFin x)).pmf
  nonneg x := (N.map (emitFin x)).nonneg
  sum_one x := (N.map (emitFin x)).sum_one

theorem channel_support {N : ProbDist BitPair} {x : Fin 4 × Fin 4} {y : Fin 8 × Fin 8}
    (h : (channel N).trans x y ≠ 0) :
    ∃ z, N.pmf z ≠ 0 ∧ emit (inBits x.1) (inBits x.2) z = (outBits y.1, outBits y.2) := by
  classical
  by_contra hn
  apply h
  change (N.map (emitFin x)).pmf y = 0
  unfold ProbDist.map
  dsimp only
  apply Finset.sum_eq_zero
  intro z _
  split_ifs with hzy
  · apply Classical.not_not.mp
    intro hz
    apply hn
    refine ⟨z, hz, ?_⟩
    have hh := congrArg (fun t => (outBits t.1, outBits t.2)) hzy
    simpa [emitFin] using hh
  · rfl

noncomputable def f (P : ProbDist BitPair) : ℝ :=
  condEntropy (P.map (fun z => (z.1 && z.2, z.1))) +
    condEntropy (P.map (fun z => (z.1 && z.2, z.2)))

end OMA.S_itp_two_way_channel_capacity.Solutions.TwoWayChannelCapacity

end ChannelModel

/-! ## Causal laws and the initial product distribution -/

section CausalLaw

open scoped BigOperators

namespace OMA.S_itp_two_way_channel_capacity.Solutions.TwoWayChannelCapacity

variable {Y T Ω : Type*}

/-- The trace before channel use `i`. -/
def causal_past {n : ℕ} (i : Fin n) (y : Fin n → Y) : Fin i.val → Y :=
  fun j => y ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩

/-- The causal trace likelihood for a family of stochastic kernels. -/
def causal_likelihood {n : ℕ} (g : ∀ i : Fin n, (Fin i.val → Y) → Y → ℝ)
    (y : Fin n → Y) : ℝ :=
  ∏ i, g i (causal_past i y) (y i)

private theorem past_snoc_castSucc {n : ℕ} (i : Fin n) (y : Fin n → Y) (b : Y) :
    causal_past i.castSucc (Fin.snoc y b) = causal_past i y := by
  funext j
  exact Fin.snoc_castSucc (α := fun _ => Y) b y ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩

private theorem past_snoc_last {n : ℕ} (y : Fin n → Y) (b : Y) :
    causal_past (Fin.last n) (Fin.snoc y b) = y := by
  funext j
  exact Fin.snoc_castSucc (α := fun _ => Y) b y j

private theorem likelihood_snoc {n : ℕ} (g : ∀ i : Fin (n + 1), (Fin i.val → Y) → Y → ℝ)
    (y : Fin n → Y) (c : Y) :
    causal_likelihood g (Fin.snoc y c) =
      causal_likelihood (fun i h b => g i.castSucc h b) y * g (Fin.last n) y c := by
  simp [causal_likelihood, Fin.prod_univ_castSucc, past_snoc_last, past_snoc_castSucc]

variable [Fintype Y]

private theorem snocEquiv_pair {n : ℕ} (family : Fin (n + 1) → Type*)
    (pair : family (Fin.last n) × ∀ i, family (Fin.castSucc i)) :
    Fin.snocEquiv family pair = Fin.snoc pair.2 pair.1 := rfl

private theorem sum_likelihood {n : ℕ} (g : ∀ i : Fin n, (Fin i.val → Y) → Y → ℝ)
    (hg : ∀ i h, ∑ c, g i h c = 1) : ∑ y, causal_likelihood g y = 1 := by
  classical
  induction n with
  | zero => simp [causal_likelihood]
  | succ n ih =>
    rw [← (Fin.snocEquiv fun _ : Fin (n + 1) => Y).sum_comp, Fintype.sum_prod_type,
      Finset.sum_comm]
    simp only [snocEquiv_pair, likelihood_snoc, ← Finset.mul_sum, hg, mul_one]
    exact ih (fun i h c => g i.castSucc h c) (fun i h => hg i.castSucc h)

open Classical in
private theorem sum_causal_next {n : ℕ} (g : ∀ i : Fin n, (Fin i.val → Y) → Y → ℝ)
    (hg : ∀ i h, ∑ c, g i h c = 1) (i : Fin n) (h : Fin i.val → Y) (b : Y) :
    (∑ y : Fin n → Y, if causal_past i y = h ∧ y i = b then causal_likelihood g y else 0) =
      (∑ y : Fin n → Y, if causal_past i y = h then causal_likelihood g y else 0) * g i h b := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [← (Fin.snocEquiv fun _ : Fin (n + 1) => Y).sum_comp,
      ← (Fin.snocEquiv fun _ : Fin (n + 1) => Y).sum_comp]
    simp only [Fintype.sum_prod_type, snocEquiv_pair, likelihood_snoc]
    simp only [Finset.sum_comm (s := (Finset.univ : Finset Y))]
    let g' : ∀ j : Fin n, (Fin j.val → Y) → Y → ℝ := fun j h c => g j.castSucc h c
    have hg' : ∀ j h, ∑ c, g' j h c = 1 := fun j h => hg j.castSucc h
    refine Fin.lastCases ?_ (fun j => ?_) i h
    · intro h
      simp only [past_snoc_last, Fin.snoc_last]
      have h₁ (y : Fin n → Y) :
          (∑ c : Y, if y = h ∧ c = b then causal_likelihood g' y * g (Fin.last n) y c else 0) =
          (if y = h then causal_likelihood g' y * g (Fin.last n) y b else 0) := by
        by_cases hy : y = h <;> simp [hy]
      have h₂ (y : Fin n → Y) :
          (∑ c : Y, if y = h then causal_likelihood g' y * g (Fin.last n) y c else 0) =
          (if y = h then causal_likelihood g' y else 0) := by
        by_cases hy : y = h
        · simp [hy, ← Finset.mul_sum, hg]
        · simp [hy]
      simp only [show (fun j h c => g j.castSucc h c) = g' from rfl, h₁, h₂]
      simp
    · intro h
      simp only [past_snoc_castSucc, Fin.snoc_castSucc]
      have hs (p : Prop) [Decidable p] (y : Fin n → Y) :
          (∑ c : Y, if p then causal_likelihood g' y * g (Fin.last n) y c else 0) =
            if p then causal_likelihood g' y else 0 := by
        by_cases hp : p
        · simp [hp, ← Finset.mul_sum, hg]
        · simp [hp]
      change (∑ y : Fin n → Y, ∑ c : Y,
        if causal_past j y = h ∧ y j = b then causal_likelihood g' y * g (Fin.last n) y c else 0) =
        (∑ y : Fin n → Y, ∑ c : Y,
          if causal_past j y = h then causal_likelihood g' y * g (Fin.last n) y c else 0) * g j.castSucc h b
      simp_rw [hs]
      exact ih g' hg' j h

variable [Fintype T] [Fintype Ω]

/-- The parameter law of a distribution with a causal likelihood. -/
theorem causal_parameter_pmf {n : ℕ} (e : Ω ≃ T × (Fin n → Y)) (J : ProbDist Ω)
    (w : T → ℝ) (g : T → ∀ i : Fin n, (Fin i.val → Y) → Y → ℝ)
    (hg : ∀ t i h, ∑ c, g t i h c = 1)
    (hJ : ∀ t y, J.pmf (e.symm (t, y)) = w t * causal_likelihood (g t) y) (t : T) :
    (J.map fun v => (e v).1).pmf t = w t := by
  classical
  unfold ProbDist.map
  dsimp only
  rw [← e.symm.sum_comp]
  simp only [Equiv.apply_symm_apply, Fintype.sum_prod_type, hJ]
  have hn (s : T) : ∑ y, causal_likelihood (g s) y = 1 :=
    sum_likelihood (g s) (hg s)
  have hs (s : T) :
      (∑ y, if s = t then w s * causal_likelihood (g s) y else 0) =
        if s = t then w s else 0 := by
    by_cases h : s = t <;> simp [h, ← Finset.mul_sum, hn]
  simp [hs]

/-- Conditioned on both histories and the strategies, the present output uses its channel row. -/
theorem causal_next_pmf {n : ℕ} (e : Ω ≃ T × (Fin n → Y)) (J : ProbDist Ω)
    (w : T → ℝ) (g : T → ∀ i : Fin n, (Fin i.val → Y) → Y → ℝ)
    (hg : ∀ t i h, ∑ c, g t i h c = 1)
    (hJ : ∀ t y, J.pmf (e.symm (t, y)) = w t * causal_likelihood (g t) y)
    (i : Fin n) (t : T) (h : Fin i.val → Y) (b : Y) :
    (J.map fun v => ((e v).2 i, ((e v).1, causal_past i (e v).2))).pmf (b, t, h) =
      (J.map fun v => ((e v).1, causal_past i (e v).2)).pmf (t, h) * g t i h b := by
  classical
  unfold ProbDist.map
  dsimp only
  rw [← e.symm.sum_comp, ← e.symm.sum_comp]
  simp only [Equiv.apply_symm_apply, Fintype.sum_prod_type, hJ, Prod.mk.injEq]
  have hs₁ (s : T) :
      (∑ y : Fin n → Y, if y i = b ∧ s = t ∧ causal_past i y = h then
        w s * causal_likelihood (g s) y else 0) =
        if s = t then w s * (∑ y : Fin n → Y,
          if causal_past i y = h ∧ y i = b then causal_likelihood (g s) y else 0) else 0 := by
    by_cases hh : s = t
    · rw [if_pos hh, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hy : causal_past i y = h <;> by_cases hb : y i = b <;> simp [hh, hy, hb]
    · simp [hh]
  have hs₂ (s : T) :
      (∑ y : Fin n → Y, if s = t ∧ causal_past i y = h then
        w s * causal_likelihood (g s) y else 0) =
        if s = t then w s * (∑ y : Fin n → Y,
          if causal_past i y = h then causal_likelihood (g s) y else 0) else 0 := by
    by_cases hh : s = t
    · rw [if_pos hh, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hy : causal_past i y = h <;> simp [hh, hy]
    · simp [hh]
  simp only [hs₁, hs₂, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [sum_causal_next (g t) (hg t)]
  exact (mul_assoc _ _ _).symm

/-- Separate transformations preserve conditional independence of the strategies. -/
theorem map_conditional_product_pmf {Q S₁ S₂ A₁ A₂ : Type*}
    [Fintype Q] [Fintype S₁] [Fintype S₂] [Fintype A₁] [Fintype A₂]
    (P : ProbDist Q) (P₁ : Q → ProbDist S₁) (P₂ : Q → ProbDist S₂)
    (R : ProbDist (Q × S₁ × S₂))
    (hR : ∀ q s₁ s₂, R.pmf (q, s₁, s₂) = P.pmf q * (P₁ q).pmf s₁ * (P₂ q).pmf s₂)
    (a₁ : S₁ → A₁) (a₂ : S₂ → A₂) (x₁ : A₁) (x₂ : A₂) (q : Q) :
    (R.map fun t => ((a₁ t.2.1, a₂ t.2.2), t.1)).pmf ((x₁, x₂), q) =
      P.pmf q * (((P₁ q).map a₁).prod ((P₂ q).map a₂)).pmf (x₁, x₂) := by
  classical
  simp only [ProbDist.map, Fintype.sum_prod_type, Prod.mk.injEq, hR, ProbDist.prod]
  rw [Finset.sum_eq_single q]
  · simp only [and_true]
    rw [Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s₂ _ => ?_
    by_cases h₁ : a₁ s₁ = x₁ <;> by_cases h₂ : a₂ s₂ = x₂ <;> simp [h₁, h₂, mul_assoc]
  · intro r _ h
    simp [h]
  · simp

end OMA.S_itp_two_way_channel_capacity.Solutions.TwoWayChannelCapacity

end CausalLaw

/-! ## Entropy chain rules, conditioning and time sharing -/

section EntropyCalculus

open scoped BigOperators

namespace OMA.S_itp_two_way_channel_capacity.Solutions.TwoWayChannelCapacity

open OMA.S_itp_two_way_channel_capacity.Bridge

variable {Ω A B C D : Type*} [Fintype Ω] [Fintype A] [Fintype B] [Fintype C] [Fintype D]

private lemma map_prod_fst (P : ProbDist (A × B)) : P.map Prod.fst = P.fst := by
  classical
  unfold ProbDist.fst ProbDist.map
  congr
  funext a
  rw [Fintype.sum_prod_type, Finset.sum_eq_single a]
  · simp
  · intro a' _ ha'
    simp [ha']
  · simp

private lemma map_prod_snd (P : ProbDist (A × B)) : P.map Prod.snd = P.snd := by
  classical
  unfold ProbDist.snd ProbDist.map
  congr
  funext b
  rw [Fintype.sum_prod_type_right, Finset.sum_eq_single b]
  · simp
  · intro b' _ hb'
    simp [hb']
  · simp

/-- Conditional entropy of two observations of the same finite experiment. -/
noncomputable def ce (P : ProbDist Ω) (a : Ω → A) (b : Ω → B) : ℝ :=
  condEntropy (P.map fun w => (a w, b w))

theorem ce_map_both (P : ProbDist Ω) (g : Ω → D) (a : D → A) (b : D → B) :
    ce (P.map g) a b = ce P (a ∘ g) (b ∘ g) := by
  unfold ce
  rw [map_comp_eq]
  rfl

theorem ce_eq_entropy_sub (P : ProbDist Ω) (a : Ω → A) (b : Ω → B) :
    ce P a b = shannonEntropy (P.map fun w => (a w, b w)) - shannonEntropy (P.map b) := by
  unfold ce condEntropy
  rw [← map_prod_snd, map_comp_eq]
  rfl

theorem ce_self_le_log2_card [Nonempty A] (P : ProbDist Ω) (a : Ω → A) (b : Ω → B) :
    ce P a b ≤ log2 (Fintype.card A) :=
  condEntropy_le_log2_card _

theorem ce_le_entropy (P : ProbDist Ω) (a : Ω → A) (b : Ω → B) :
    ce P a b ≤ shannonEntropy (P.map a) := by
  unfold ce
  have h := condEntropy_le_shannonEntropy (P.map (fun w => (a w, b w)))
  rw [← map_prod_fst, map_comp_eq] at h
  exact h

theorem ce_chain (P : ProbDist Ω) (a : Ω → A) (b : Ω → B) (c : Ω → C) :
    ce P (fun w => (a w, b w)) c =
      ce P a (fun w => (b w, c w)) + ce P b c := by
  simp only [ce_eq_entropy_sub]
  have h := shannonEntropy_map_equiv (Equiv.prodAssoc A B C) (P.map fun w => ((a w, b w), c w))
  rw [map_comp_eq] at h
  change shannonEntropy (P.map fun w => (a w, b w, c w)) =
    shannonEntropy (P.map fun w => ((a w, b w), c w)) at h
  rw [h]
  ring

theorem ce_map_right_le (P : ProbDist Ω) (a : Ω → A) (b : Ω → B) (g : B → C) :
    ce P a b ≤ ce P a (fun w => g (b w)) := by
  let Q := P.map (fun w => (a w, b w))
  have h := mutualInfo_map_right_le Q g
  have hfst : (Q.map (Prod.map id g)).fst = Q.fst := by
    rw [← map_prod_fst, ← map_prod_fst, map_comp_eq]
    rfl
  have hp : Q.map (Prod.map id g) = P.map (fun w => (a w, g (b w))) := by
    rw [map_comp_eq]
    rfl
  unfold mutualInfo at h
  rw [hfst] at h
  unfold ce condEntropy
  rw [← hp]
  change shannonEntropy Q - shannonEntropy Q.snd ≤ _
  linarith

theorem ce_map_right_equiv (P : ProbDist Ω) (a : Ω → A) (b : Ω → B) (g : B ≃ C) :
    ce P a (fun w => g (b w)) = ce P a b := by
  apply le_antisymm _ (ce_map_right_le P a b g)
  simpa only [Equiv.symm_apply_apply] using ce_map_right_le P a (fun w => g (b w)) g.symm

theorem ce_map_left_equiv (P : ProbDist Ω) (a : Ω → A) (b : Ω → B) (g : A ≃ C) :
    ce P (fun w => g (a w)) b = ce P a b := by
  simp only [ce_eq_entropy_sub]
  congr 1
  rw [← shannonEntropy_map_equiv (Equiv.prodCongr g (Equiv.refl B))
    (P.map fun w => (a w, b w)), map_comp_eq]
  rfl

theorem cmi_eq_ce_sub (P : ProbDist Ω) (a : Ω → A) (b : Ω → B) (c : Ω → C) :
    condMutualInfo (P.map fun w => (a w, b w, c w)) =
      ce P b c - ce P b (fun w => (a w, c w)) := by
  simp only [condMutualInfo, map_comp_eq, Function.comp_def, ce_eq_entropy_sub]
  let e : A × B × C ≃ B × A × C :=
    (Equiv.prodAssoc A B C).symm.trans
      ((Equiv.prodCongr (Equiv.prodComm A B) (Equiv.refl C)).trans (Equiv.prodAssoc B A C))
  have h := shannonEntropy_map_equiv e (P.map fun w => (a w, b w, c w))
  rw [map_comp_eq] at h
  change shannonEntropy (P.map fun w => (b w, a w, c w)) =
    shannonEntropy (P.map fun w => (a w, b w, c w)) at h
  rw [h]
  ring

/-- Expand entropy of a transcript from the last symbol to the first. -/
theorem ce_pi_chain {n : ℕ} (P : ProbDist Ω) (y : Ω → Fin n → A) (c : Ω → C) :
    ce P y c = ∑ i : Fin n, ce P (fun w => y w i)
      (fun w => (c w, fun j : Fin i.val => y w ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩)) := by
  induction n with
  | zero =>
    rw [Finset.univ_eq_empty, Finset.sum_empty]
    apply le_antisymm
    · simpa [Fintype.card_unique, log2] using ce_self_le_log2_card P y c
    · exact condEntropy_nonneg _
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    let e := Fin.snocEquiv (fun _ : Fin (n + 1) => A)
    have hsplit : ce P y c =
      ce P (fun w => (y w (Fin.last n), fun i : Fin n => y w i.castSucc)) c :=
      (ce_map_left_equiv P y c e.symm).symm
    rw [hsplit, ce_chain, ih (fun w i => y w i.castSucc)]
    have hlast := ce_map_right_equiv P (fun w => y w (Fin.last n))
      (fun w => (c w, fun j : Fin n => y w j.castSucc)) (Equiv.prodComm _ _)
    change ce P (fun w => y w (Fin.last n))
      (fun w => ((fun j : Fin n => y w j.castSucc), c w)) = _ at hlast
    rw [hlast, add_comm]
    rfl

private lemma negPLogP_mul {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    negPLogP (p * q) = p * negPLogP q + q * negPLogP p := by
  rcases hp.eq_or_lt with rfl | hp
  · simp [negPLogP]
  rcases hq.eq_or_lt with rfl | hq
  · simp [negPLogP]
  simp only [negPLogP, not_le.mpr hp, not_le.mpr hq, not_le.mpr (mul_pos hp hq), ↓reduceIte]
  rw [log2_mul_pos hp hq]
  ring

/-- Conditional entropy as the expectation of the entropies of the fiber laws. -/
theorem condEntropy_eq_sum (P : ProbDist (A × B)) (K : B → ProbDist A)
    (h : ∀ a b, P.pmf (a, b) = P.snd.pmf b * (K b).pmf a) :
    condEntropy P = ∑ b, P.snd.pmf b * shannonEntropy (K b) := by
  unfold condEntropy shannonEntropy
  rw [Fintype.sum_prod_type_right, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro b _
  simp_rw [h, negPLogP_mul (P.snd.nonneg b) ((K b).nonneg _), Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.sum_mul, (K b).sum_one, one_mul, add_sub_cancel_right]

/-- Push each conditional law forward by the map chosen for that fiber. -/
theorem map_conditional_pmf (P : ProbDist (A × B)) (K : B → ProbDist A)
    (h : ∀ a b, P.pmf (a, b) = P.snd.pmf b * (K b).pmf a)
    (g : B → A → C) (c : C) (b : B) :
    (P.map (fun w => (g w.2 w.1, w.2))).pmf (c, b) =
      P.snd.pmf b * ((K b).map (g b)).pmf c := by
  classical
  simp only [ProbDist.map]
  rw [Fintype.sum_prod_type_right, Finset.sum_eq_single b]
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    by_cases ha : g b a = c <;> simp [ha, h]
  · intro b' _ hb'
    simp [hb']
  · simp

theorem ce_conditional_map (P : ProbDist (A × B)) (K : B → ProbDist A)
    (h : ∀ a b, P.pmf (a, b) = P.snd.pmf b * (K b).pmf a)
    (g : B → A → C) :
    ce P (fun w => g w.2 w.1) Prod.snd =
      ∑ b, P.snd.pmf b * shannonEntropy ((K b).map (g b)) := by
  unfold ce
  have hsnd : (P.map (fun w => (g w.2 w.1, w.2))).snd = P.snd := by
    rw [← map_prod_snd, map_comp_eq]
    exact map_prod_snd P
  rw [condEntropy_eq_sum _ (fun b => (K b).map (g b)), hsnd]
  intro c b
  rw [hsnd]
  exact map_conditional_pmf P K h g c b

/-- The conditional entropy within each fiber averages over the fiber label. -/
theorem ce_fiber_condition (P : ProbDist (A × C)) (K : C → ProbDist A)
    (h : ∀ a c, P.pmf (a, c) = P.snd.pmf c * (K c).pmf a)
    (g : C → A → B) (f : C → A → D) :
    ce P (fun w => g w.2 w.1) (fun w => (f w.2 w.1, w.2)) =
      ∑ c, P.snd.pmf c * ce (K c) (g c) (f c) := by
  have hchain := ce_chain P (fun w => g w.2 w.1) (fun w => f w.2 w.1) Prod.snd
  rw [ce_conditional_map P K h (fun c a => (g c a, f c a)),
    ce_conditional_map P K h f] at hchain
  have heq : ce P (fun w => g w.2 w.1) (fun w => (f w.2 w.1, w.2)) =
      (∑ c, P.snd.pmf c * shannonEntropy ((K c).map fun a => (g c a, f c a))) -
      ∑ c, P.snd.pmf c * shannonEntropy ((K c).map (f c)) := by
    linarith
  rw [heq, ← Finset.sum_sub_distrib]
  simp only [ce_eq_entropy_sub, mul_sub]

end OMA.S_itp_two_way_channel_capacity.Solutions.TwoWayChannelCapacity

end EntropyCalculus

/-! ## Entropy estimates for a single use -/

section SingleUse

namespace OMA.S_itp_two_way_channel_capacity.Solutions.TwoWayChannelCapacity

open OMA.S_itp_two_way_channel_capacity.Bridge OMA.S_itp_two_way_channel_capacity.Known.Operational

variable {A C : Type*} [Fintype A] [Fintype C]

/-- A family of deterministic images of an independent noise draw. -/
theorem map_independent_kernel (R : ProbDist (A × C)) (P : ProbDist C)
    (N : ProbDist BitPair) (g : C → BitPair → A)
    (h : ∀ a c, R.pmf (a, c) = P.pmf c * (N.map (g c)).pmf a) :
    R = (P.prod N).map (fun cn => (g cn.1 cn.2, cn.1)) := by
  classical
  apply probDist_eq_of_pmf
  rintro ⟨a, c⟩
  rw [h]
  simp only [ProbDist.map, ProbDist.prod]
  conv_rhs => rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single c]
  · simp only [Prod.mk.injEq, and_true]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n _
    split_ifs <;> simp [*]
  · intro c' _ hc
    simp [hc]
  · simp

theorem map_prod_left (P : ProbDist A) (Q : ProbDist C) :
    (P.prod Q).map Prod.fst = P := by
  rw [map_fst_eq_fst]
  apply probDist_eq_of_pmf
  intro a
  simp [ProbDist.fst, ProbDist.prod, ← Finset.mul_sum, Q.sum_one]

theorem map_prod_right (P : ProbDist A) (Q : ProbDist C) :
    (P.prod Q).map Prod.snd = Q := by
  rw [map_snd_eq_snd]
  apply probDist_eq_of_pmf
  intro c
  simp [ProbDist.snd, ProbDist.prod, ← Finset.sum_mul, P.sum_one]

theorem ce_emit_given_state (P : ProbDist C) (N : ProbDist BitPair)
    (m b : C → Bool) (mask side : BitPair → Bool)
    (hinj : Function.Injective (fun n => (mask n, side n))) :
    ce (P.prod N)
        (fun t => (m t.1, xor (b t.1) (mask t.2), side t.2)) Prod.fst =
      shannonEntropy N := by
  unfold ce condEntropy
  rw [← map_snd_eq_snd, map_comp_eq]
  change shannonEntropy
      ((P.prod N).map (fun t => ((m t.1, xor (b t.1) (mask t.2), side t.2), t.1))) -
      shannonEntropy ((P.prod N).map Prod.fst) = _
  rw [map_prod_left, shannonEntropy_map_of_injective, shannonEntropy_prod]
  · ring
  · rintro ⟨c, n⟩ ⟨c', n'⟩ h
    have hc : c = c' := congrArg Prod.snd h
    subst c'
    have hx : xor (b c) (mask n) = xor (b c) (mask n') := congrArg (fun z => z.1.2.1) h
    have hs : side n = side n' := congrArg (fun z => z.1.2.2) h
    have hm : mask n = mask n' := by
      cases b c <;> simpa using hx
    exact Prod.ext rfl (hinj (Prod.ext hm hs))

theorem ce_emit_upper {B : Type*} [Fintype B] (P : ProbDist C) (N : ProbDist BitPair)
    (m b : C → Bool) (mask side : BitPair → Bool) (context : C → B) :
    ce (P.prod N)
        (fun t => (m t.1, xor (b t.1) (mask t.2), side t.2)) (fun t => context t.1) ≤
      ce P m context + 1 + shannonEntropy (N.map side) := by
  let D := P.prod N
  let aa : C × BitPair → Bool := fun t => m t.1
  let bb : C × BitPair → Bool := fun t => xor (b t.1) (mask t.2)
  let zz : C × BitPair → Bool := fun t => side t.2
  let ctx : C × BitPair → B := fun t => context t.1
  change ce D (fun t => (aa t, bb t, zz t)) ctx ≤ _
  rw [ce_chain D aa (fun t => (bb t, zz t)) ctx, ce_chain D bb zz ctx]
  have h₁ := ce_map_right_le D aa (fun t => ((bb t, zz t), ctx t)) Prod.snd
  have h₂ : ce D bb (fun t => (zz t, ctx t)) ≤ 1 := by
    have h := condEntropy_le_log2_card (D.map (fun t => (bb t, zz t, ctx t)))
    simpa [ce, log2, (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']
      using h
  have h₃ : ce D zz ctx ≤ shannonEntropy (N.map side) := by
    have h := ce_le_entropy D zz ctx
    have hmap : D.map zz = N.map side := by
      rw [← map_prod_right P N, map_comp_eq]
      rfl
    exact h.trans (le_of_eq (congrArg shannonEntropy hmap))
  have h₄ : ce D aa ctx = ce P m context := by
    rw [← map_prod_left P N, ce_map_both]
    rfl
  change ce D aa (fun t => ((bb t, zz t), ctx t)) ≤ ce D aa ctx at h₁
  linarith

/-- With 00 absent, the AND and either noise bit determine the noise pair on its support. -/
theorem f_missing_zero (N : ProbDist BitPair) (hzero : N.pmf (false, false) = 0) :
    f N = 2 * shannonEntropy N -
      shannonEntropy (N.map Prod.fst) - shannonEntropy (N.map Prod.snd) := by
  have idmap : N.map id = N := by
    classical
    apply probDist_eq_of_pmf
    intro a
    simp only [ProbDist.map, id_eq]
    rw [Finset.sum_eq_single a]
    · simp
    · intro x _ hx
      simp [hx]
    · simp
  let g₁ : BitPair → BitPair := fun z => (z.1 && z.2, z.1)
  let g₂ : BitPair → BitPair := fun z => (z.1 && z.2, z.2)
  have hg₁ : shannonEntropy (N.map g₁) = shannonEntropy N := by
    let inv : BitPair → BitPair := fun t => (t.2, if t.2 then t.1 else true)
    have hinv : (N.map g₁).map inv = N := by
      rw [map_comp_eq]
      refine (map_congr_of_support N (g := id) ?_).trans idmap
      rintro ⟨a, b⟩ h
      cases a <;> cases b <;> try rfl
      exact (h hzero).elim
    apply le_antisymm (shannonEntropy_map_le _ _)
    have h := shannonEntropy_map_le inv (N.map g₁)
    simpa only [hinv] using h
  have hg₂ : shannonEntropy (N.map g₂) = shannonEntropy N := by
    let inv : BitPair → BitPair := fun t => (if t.2 then t.1 else true, t.2)
    have hinv : (N.map g₂).map inv = N := by
      rw [map_comp_eq]
      refine (map_congr_of_support N (g := id) ?_).trans idmap
      rintro ⟨a, b⟩ h
      cases a <;> cases b <;> try rfl
      exact (h hzero).elim
    apply le_antisymm (shannonEntropy_map_le _ _)
    have h := shannonEntropy_map_le inv (N.map g₂)
    simpa only [hinv] using h
  change condEntropy (N.map g₁) + condEntropy (N.map g₂) = _
  unfold condEntropy
  rw [← map_snd_eq_snd, ← map_snd_eq_snd, map_comp_eq, map_comp_eq, hg₁, hg₂]
  change shannonEntropy N - shannonEntropy (N.map Prod.fst) +
      (shannonEntropy N - shannonEntropy (N.map Prod.snd)) = _
  ring

end OMA.S_itp_two_way_channel_capacity.Solutions.TwoWayChannelCapacity

end SingleUse

/-! ## Strategy-induced joint laws -/

section CausalStrategies

open scoped BigOperators
open Classical

namespace OMA.S_itp_two_way_channel_capacity.Solutions.TwoWayChannelCapacity

open OMA.S_itp_two_way_channel_capacity
open OMA.S_itp_two_way_channel_capacity.Bridge

abbrev Strategy (k : ℕ) := CausalStrat k (Fin 4) (Fin 8)

-- The frozen region synthesizes this enumeration with abstract alphabet types.
-- Specialize that enumeration so the distributions can be used directly.
private noncomputable abbrev strategyFintype (k : ℕ) (X Y : Type*)
    [Fintype X] [Fintype Y] : Fintype (CausalStrat k X Y) := inferInstance

noncomputable scoped instance (priority := high) instStrategyFintype (k : ℕ) : Fintype (Strategy k) :=
  strategyFintype k (Fin 4) (Fin 8)
abbrev Parameters (k q : ℕ) := Fin q × Strategy k × Strategy k
abbrev Outputs (k : ℕ) := Fin k → Fin 8 × Fin 8
abbrev Experiment (k q : ℕ) := Fin q × Strategy k × Strategy k × Outputs k

def unpack (k q : ℕ) : Experiment k q ≃ Parameters k q × Outputs k where
  toFun w := ((w.1, w.2.1, w.2.2.1), w.2.2.2)
  invFun w := (w.1.1, w.1.2.1, w.1.2.2, w.2)
  left_inv := by rintro ⟨_, _, _, _⟩; rfl
  right_inv := by rintro ⟨⟨_, _, _⟩, _⟩; rfl

def choose {A : Type*} (r : Bool) (a : A × A) : A := if r then a.1 else a.2

abbrev State {k : ℕ} (q : ℕ) (i : Fin k) := Parameters k q × (Fin i.val → Fin 8 × Fin 8)

def state {k q : ℕ} (i : Fin k) (w : Experiment k q) : State q i :=
  ((unpack k q w).1, causal_past i w.2.2.2)

def input {k q : ℕ} (i : Fin k) (c : State q i) : Fin 4 × Fin 4 :=
  (c.1.2.1 i (fun j => (c.2 j).1), c.1.2.2 i (fun j => (c.2 j).2))

noncomputable def actions {k q : ℕ} (i : Fin k) (c : State q i) : BitPair :=
  ((inBits (input i c).1).1, (inBits (input i c).2).1)

noncomputable def mulBit {k q : ℕ} (i : Fin k) (c : State q i) : Bool :=
  (actions i c).1 && (actions i c).2

noncomputable def sendBit {k q : ℕ} (r : Bool) (i : Fin k) (c : State q i) : Bool :=
  (inBits (choose (!r) (input i c))).2

def observe {k q : ℕ} (r : Bool) (i : Fin k) (c : State q i) :
    (Strategy k × Fin q) × (Fin i.val → Fin 8) :=
  ((choose r c.1.2, c.1.1), fun j => choose r (c.2 j))

noncomputable def localAction {k q : ℕ} (i : Fin k)
    (obs : (Strategy k × Fin q) × (Fin i.val → Fin 8)) : Bool × Fin q :=
  ((inBits (obs.1.1 i obs.2)).1, obs.1.2)

theorem observe_action {k q : ℕ} (r : Bool) (i : Fin k) (c : State q i) :
    localAction i (observe r i c) = (choose r (actions i c), c.1.1) := by
  cases r <;> rfl

theorem choose_emit {k q : ℕ} (r : Bool) (i : Fin k) (c : State q i) (n : BitPair) :
    outBits (choose r (emitFin (input i c) n)) =
      (mulBit i c, xor (sendBit r i c) (choose r n), choose (!r) n) := by
  cases r <;> simp [choose, emitFin, emit, mulBit, actions, sendBit]

def weight {k q : ℕ} (Pq : ProbDist (Fin q)) (P₁ P₂ : Fin q → ProbDist (Strategy k))
    (t : Parameters k q) : ℝ :=
  Pq.pmf t.1 * (P₁ t.1).pmf t.2.1 * (P₂ t.1).pmf t.2.2

noncomputable def kernel {k q : ℕ} (N : ProbDist BitPair) (t : Parameters k q)
    (i : Fin k) (h : Fin i.val → Fin 8 × Fin 8) (b : Fin 8 × Fin 8) : ℝ :=
  (channel N).trans (input i (t, h)) b

theorem kernel_sum_one {k q : ℕ} (N : ProbDist BitPair) :
    ∀ (t : Parameters k q) (i : Fin k) (h : Fin i.val → Fin 8 × Fin 8),
      ∑ b, kernel N t i h b = 1 :=
  fun t i h => (channel N).sum_one (input i (t, h))

theorem next_law {k q : ℕ} (N : ProbDist BitPair)
    (Pq : ProbDist (Fin q)) (P₁ P₂ : Fin q → ProbDist (Strategy k))
    (J : ProbDist (Experiment k q))
    (hJ : ∀ t y, J.pmf ((unpack k q).symm (t, y)) =
      weight Pq P₁ P₂ t * causal_likelihood (kernel N t) y) (i : Fin k) :
    (J.map fun w => (w.2.2.2 i, state i w)) =
      ((J.map (state i)).prod N).map (fun cn => (emitFin (input i cn.1) cn.2, cn.1)) := by
  refine map_independent_kernel _ _ N (fun c => emitFin (input i c)) ?_
  rintro b ⟨t, h⟩
  exact causal_next_pmf (unpack k q) J (weight Pq P₁ P₂) (kernel N)
    (kernel_sum_one N) hJ i t h b

/-- The first actions depend only on their respective strategies. -/
noncomputable def initialAction {k : ℕ} (hk : 0 < k) (s : Strategy k) : Bool :=
  (inBits (s ⟨0, hk⟩ (fun j => Fin.elim0 j))).1

theorem initial_actions {k q : ℕ} (hk : 0 < k) (w : Experiment k q) :
    actions ⟨0, hk⟩ (state ⟨0, hk⟩ w) = (initialAction hk w.2.1, initialAction hk w.2.2.1) := by
  let i : Fin k := ⟨0, hk⟩
  have h₁ : (fun j : Fin 0 => (causal_past i w.2.2.2 j).1) = Fin.elim0 (α := Fin 8) :=
    Subsingleton.elim _ _
  have h₂ : (fun j : Fin 0 => (causal_past i w.2.2.2 j).2) = Fin.elim0 (α := Fin 8) :=
    Subsingleton.elim _ _
  change ((inBits (w.2.1 i (fun j => (causal_past i w.2.2.2 j).1))).1,
    (inBits (w.2.2.1 i (fun j => (causal_past i w.2.2.2 j).2))).1) = _
  rw [h₁, h₂]
  rfl

theorem initial_action_law {k q : ℕ} (N : ProbDist BitPair) (hk : 0 < k)
    (Pq : ProbDist (Fin q)) (P₁ P₂ : Fin q → ProbDist (Strategy k))
    (J : ProbDist (Experiment k q))
    (hJ : ∀ t y, J.pmf ((unpack k q).symm (t, y)) =
      weight Pq P₁ P₂ t * causal_likelihood (kernel N t) y) :
    ∀ a u, (J.map fun w => (actions ⟨0, hk⟩ (state ⟨0, hk⟩ w), w.1)).pmf (a, u)
      = Pq.pmf u * (((P₁ u).map (initialAction hk)).prod ((P₂ u).map (initialAction hk))).pmf a := by
  classical
  have hm (t : Parameters k q) : (J.map (fun w => (unpack k q w).1)).pmf t = weight Pq P₁ P₂ t :=
    causal_parameter_pmf (unpack k q) J (weight Pq P₁ P₂) (kernel N) (kernel_sum_one N) hJ t
  have heq :
      (J.map fun w => (actions ⟨0, hk⟩ (state ⟨0, hk⟩ w), w.1)) =
        (J.map fun w => (unpack k q w).1).map
          (fun t => ((initialAction hk t.2.1, initialAction hk t.2.2), t.1)) := by
    rw [map_comp_eq]
    congr 1
    funext w
    rw [initial_actions]
    rfl
  rintro ⟨a, b⟩ u
  rw [heq]
  exact map_conditional_product_pmf Pq P₁ P₂ (J.map fun w => (unpack k q w).1)
    (fun u s t => hm (u, s, t)) (initialAction hk) (initialAction hk) a b u

end OMA.S_itp_two_way_channel_capacity.Solutions.TwoWayChannelCapacity

end CausalStrategies

/-! ## The finite-horizon sum-rate bound -/

section FiniteHorizon

open scoped BigOperators
open Classical

namespace OMA.S_itp_two_way_channel_capacity.Solutions.TwoWayChannelCapacity

open OMA.S_itp_two_way_channel_capacity

private def receive {k q : ℕ} (r : Bool) (w : Experiment k q) (i : Fin k) : Fin 8 :=
  choose r (w.2.2.2 i)

private def strategies {k q : ℕ} (w : Experiment k q) : Strategy k × Strategy k :=
  (w.2.1, w.2.2.1)

private def sideInfo {k q : ℕ} (r : Bool) (w : Experiment k q) : Strategy k × Fin q :=
  (choose r (strategies w), w.1)

private noncomputable def actionInfo {k q : ℕ} (r : Bool) (i : Fin k)
    (w : Experiment k q) : Bool × Fin q :=
  (choose r (actions i (state i w)), w.1)

private noncomputable def switchBit {k q : ℕ} (i : Fin k) (w : Experiment k q) : Bool :=
  mulBit i (state i w)

private theorem push_ce_eq {Ω U C B A : Type*}
    [Fintype Ω] [Fintype U] [Fintype C] [Fintype B] [Fintype A]
    (J : ProbDist Ω) (P : ProbDist U) (w : Ω → C) (u : U → C)
    (h : J.map w = P.map u) (a : C → A) (b : C → B) :
    ce J (fun v => a (w v)) (fun v => b (w v)) =
      ce P (fun t => a (u t)) (fun t => b (u t)) := by
  simpa only [ce_map_both, Function.comp_def] using
    congrArg (fun D => ce D a b) h

private theorem step_upper {k q : ℕ} (N : ProbDist BitPair)
    (J : ProbDist (Experiment k q)) (i : Fin k) (r : Bool)
    (h : (J.map fun w => (w.2.2.2 i, state i w)) =
      ((J.map (state i)).prod N).map (fun cn => (emitFin (input i cn.1) cn.2, cn.1))) :
    ce J (fun w => receive r w i) (fun w => (sideInfo r w, causal_past i (receive r w))) ≤
      ce J (switchBit i) (actionInfo r i) + 1 + shannonEntropy (N.map (choose (!r))) := by
  let ctx : State q i → Bool × Fin q := fun c => (choose r (actions i c), c.1.1)
  have ht := ce_map_right_le J (fun w => receive r w i) (fun w => (sideInfo r w, causal_past i (receive r w)))
    (localAction i)
  change ce J (fun w => receive r w i) _ ≤
    ce J (fun w => receive r w i) (fun w => localAction i (observe r i (state i w))) at ht
  simp only [observe_action] at ht
  refine ht.trans ?_
  change ce J (fun w => receive r w i) (fun w => ctx (state i w)) ≤ _
  rw [← ce_map_left_equiv J (fun w => receive r w i) (fun w => ctx (state i w)) outBits]
  have hv := push_ce_eq J ((J.map (state i)).prod N) _ _ h
    (fun yz => outBits (choose r yz.1)) (fun yz => ctx yz.2)
  change ce J (fun w => outBits (receive r w i)) (fun w => ctx (state i w)) =
    ce ((J.map (state i)).prod N) (fun cn => outBits (choose r (emitFin (input i cn.1) cn.2)))
      (fun cn => ctx cn.1) at hv
  simp only [choose_emit] at hv
  rw [hv]
  have hb := ce_emit_upper (J.map (state i)) N (mulBit i) (sendBit r i) (choose r) (choose (!r)) ctx
  rw [ce_map_both] at hb
  exact hb

private theorem step_lower {k q : ℕ} (N : ProbDist BitPair)
    (J : ProbDist (Experiment k q)) (i : Fin k) (r : Bool)
    (h : (J.map fun w => (w.2.2.2 i, state i w)) =
      ((J.map (state i)).prod N).map (fun cn => (emitFin (input i cn.1) cn.2, cn.1))) :
    shannonEntropy N ≤ ce J (fun w => receive r w i)
      (fun w => ((choose (!r) (strategies w), sideInfo r w), causal_past i (receive r w))) := by
  have hv := push_ce_eq J ((J.map (state i)).prod N) _ _ h
    (fun yz => outBits (choose r yz.1)) Prod.snd
  change ce J (fun w => outBits (receive r w i)) (state i) =
    ce ((J.map (state i)).prod N) (fun cn => outBits (choose r (emitFin (input i cn.1) cn.2)))
      Prod.fst at hv
  simp only [choose_emit] at hv
  rw [ce_map_left_equiv] at hv
  have hinj : Function.Injective (fun z : BitPair => (choose r z, choose (!r) z)) := by
    cases r
    · exact (Equiv.prodComm Bool Bool).injective
    · exact Function.injective_id
  rw [ce_emit_given_state _ _ _ _ _ _ hinj] at hv
  rw [← hv]
  exact ce_map_right_le J (fun w => receive r w i) (state i)
    (fun c => ((choose (!r) c.1.2, (choose r c.1.2, c.1.1)), fun j => choose r (c.2 j)))

private theorem sum_mutual_bound {k q : ℕ} (N : ProbDist BitPair)
    (hzero : N.pmf (false,false) = 0) (Pq : ProbDist (Fin q))
    (P₁ P₂ : Fin q → ProbDist (Strategy k)) (J : ProbDist (Experiment k q))
    (hJ : ∀ t y, J.pmf ((unpack k q).symm (t, y)) =
      weight Pq P₁ P₂ t * causal_likelihood (kernel N t) y) :
    condMutualInfo (J.map (fun w => (w.2.1, (fun i => (w.2.2.2 i).2), (w.2.2.1, w.1)))) +
      condMutualInfo (J.map (fun w => (w.2.2.1, (fun i => (w.2.2.2 i).1), (w.2.1, w.1)))) ≤
        ∑ i : Fin k, (ce J (switchBit i) (actionInfo false i) +
          ce J (switchBit i) (actionInfo true i) + 2 - f N) := by
  have bound (r : Bool) :
      condMutualInfo (J.map (fun w => (choose (!r) (strategies w), receive r w, sideInfo r w))) ≤
        ∑ i : Fin k, (ce J (switchBit i) (actionInfo r i) + 1 +
          shannonEntropy (N.map (choose (!r))) - shannonEntropy N) := by
    rw [cmi_eq_ce_sub, ce_pi_chain, ce_pi_chain, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have hu := step_upper N J i r (next_law N Pq P₁ P₂ J hJ i)
    have hl := step_lower N J i r (next_law N Pq P₁ P₂ J hJ i)
    exact sub_le_sub hu hl
  have h := add_le_add (bound false) (bound true)
  refine h.trans (le_of_eq ?_)
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [f_missing_zero N hzero]
  change _ + 1 + shannonEntropy (N.map Prod.fst) - shannonEntropy N +
    (_ + 1 + shannonEntropy (N.map Prod.snd) - shannonEntropy N) = _
  ring

private theorem first_step_gap {k q : ℕ} (N : ProbDist BitPair) (δ : ℝ) (hk : 0 < k)
    (Pq : ProbDist (Fin q)) (P₁ P₂ : Fin q → ProbDist (Strategy k))
    (J : ProbDist (Experiment k q))
    (hJ : ∀ t y, J.pmf ((unpack k q).symm (t, y)) =
      weight Pq P₁ P₂ t * causal_likelihood (kernel N t) y)
    (hgap : ∀ P Q : ProbDist Bool, f (P.prod Q) ≤ f N - δ) :
    ce J (switchBit ⟨0,hk⟩) (actionInfo false ⟨0,hk⟩) +
      ce J (switchBit ⟨0,hk⟩) (actionInfo true ⟨0,hk⟩) ≤ f N - δ := by
  let i : Fin k := ⟨0, hk⟩
  let D := J.map (fun w => (actions i (state i w), w.1))
  let K (u : Fin q) := ((P₁ u).map (initialAction hk)).prod ((P₂ u).map (initialAction hk))
  have hpmf : ∀ a u, D.pmf (a,u) = Pq.pmf u * (K u).pmf a :=
    initial_action_law N hk Pq P₁ P₂ J hJ
  have hm (u : Fin q) : D.snd.pmf u = Pq.pmf u := by
    simp only [ProbDist.snd, hpmf, ← Finset.mul_sum, ProbDist.sum_one, mul_one]
  have hD (a : BitPair) (u : Fin q) : D.pmf (a,u) = D.snd.pmf u * (K u).pmf a := by
    rw [hm, hpmf]
  let u : BitPair → Bool := fun a => a.1 && a.2
  have hce (r : Bool) : ce J (switchBit i) (actionInfo r i) =
      ∑ z, D.snd.pmf z * ce (K z) u (choose r) := by
    rw [← ce_fiber_condition D K hD (fun _ => u) (fun _ => choose r), ce_map_both]
    rfl
  rw [hce, hce, ← Finset.sum_add_distrib]
  calc
    _ = ∑ z, D.snd.pmf z * f (K z) := by
      apply Finset.sum_congr rfl
      intro z _
      change _ + _ = D.snd.pmf z *
        (ce (K z) u (choose true) + ce (K z) u (choose false))
      ring
    _ ≤ ∑ z, D.snd.pmf z * (f N - δ) :=
      Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hgap _ _) (D.snd.nonneg z)
    _ = _ := by rw [← Finset.sum_mul, ProbDist.sum_one, one_mul]

private theorem all_step_bound {k q : ℕ} (N : ProbDist BitPair)
    (hmax : ∀ P : ProbDist BitPair, f P ≤ f N)
    (J : ProbDist (Experiment k q)) (i : Fin k) :
    ce J (switchBit i) (actionInfo false i) +
      ce J (switchBit i) (actionInfo true i) ≤ f N := by
  let dist := J.map (fun w => actions i (state i w))
  let u : BitPair → Bool := fun a => a.1 && a.2
  have h (r : Bool) : ce J (switchBit i) (actionInfo r i) ≤ ce dist u (choose r) := by
    have h' := ce_map_right_le J (switchBit i) (actionInfo r i) Prod.fst
    rw [ce_map_both]
    exact h'
  exact (add_le_add (h false) (h true)).trans (by
    rw [add_comm]
    exact hmax dist)

private theorem sum_with_first_deficit {k : ℕ} (i₀ : Fin k) (a : Fin k → ℝ) (δ : ℝ)
    (hfirst : a i₀ ≤ 2 - δ) (hall : ∀ i, a i ≤ 2) :
    (∑ i, a i) ≤ (k : ℝ) * 2 - δ := by
  have hb (i : Fin k) : a i ≤ (2 : ℝ) - if i = i₀ then δ else 0 := by
    by_cases hi : i = i₀
    · subst i
      rw [if_pos rfl]
      exact hfirst
    · simpa only [if_neg hi, sub_zero] using hall i
  refine (Finset.sum_le_sum fun i _ => hb i).trans (le_of_eq ?_)
  simp [Finset.sum_sub_distrib, nsmul_eq_mul]

private theorem strategy_sum_le {k q : ℕ} (N : ProbDist BitPair) (δ : ℝ)
    (hzero : N.pmf (false,false) = 0) (hk : 0 < k)
    (hmax : ∀ P : ProbDist BitPair, f P ≤ f N)
    (hgap : ∀ P Q : ProbDist Bool, f (P.prod Q) ≤ f N - δ)
    (Pq : ProbDist (Fin q)) (P₁ P₂ : Fin q → ProbDist (Strategy k))
    (J : ProbDist (Experiment k q))
    (hJ : ∀ t y, J.pmf ((unpack k q).symm (t, y)) =
      weight Pq P₁ P₂ t * causal_likelihood (kernel N t) y) :
    condMutualInfo (J.map (fun w => (w.2.1, (fun i => (w.2.2.2 i).2), (w.2.2.1, w.1)))) +
      condMutualInfo (J.map (fun w => (w.2.2.1, (fun i => (w.2.2.2 i).1), (w.2.1, w.1)))) ≤
        (k : ℝ) * 2 - δ := by
  refine (sum_mutual_bound N hzero Pq P₁ P₂ J hJ).trans ?_
  apply sum_with_first_deficit (⟨0, hk⟩ : Fin k)
  · linarith only [first_step_gap N δ hk Pq P₁ P₂ J hJ hgap]
  · intro i
    linarith only [all_step_bound N hmax J i]

private theorem scaled_rates {k : ℕ} (hk : 0 < k) (δ a b r₁ r₂ : ℝ)
    (h₁ : r₁ ≤ (1 / (k : ℝ)) * a) (h₂ : r₂ ≤ (1 / (k : ℝ)) * b)
    (hab : a + b ≤ (k : ℝ) * 2 - δ) : r₁ + r₂ ≤ 2 - δ / (k : ℝ) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  refine (add_le_add h₁ h₂).trans ?_
  rw [← mul_add]
  refine (mul_le_mul_of_nonneg_left hab (by positivity)).trans (le_of_eq ?_)
  field_simp

/-- The first-use deficit persists uniformly after taking the closure of the strategy region. -/
theorem innerBound_sum_le (N : ProbDist BitPair) (δ : ℝ)
    (hzero : N.pmf (false,false) = 0)
    (hmax : ∀ P : ProbDist BitPair, f P ≤ f N)
    (hgap : ∀ P Q : ProbDist Bool, f (P.prod Q) ≤ f N - δ)
    (k : ℕ) (hk : 0 < k) :
    twcKLetterInnerBound k (channel N) ⊆ {r | r.1 + r.2 ≤ 2 - δ / (k : ℝ)} := by
  unfold twcKLetterInnerBound
  refine closure_minimal (fun r hr => ?_) (isClosed_le (continuous_fst.add continuous_snd) continuous_const)
  obtain ⟨_, _, q, Pq, P₁, P₂, J, hJ, hr₁, hr₂⟩ := hr
  have hJ' (t : Parameters k q) (y : Outputs k) :
      J.pmf ((unpack k q).symm (t, y)) = weight Pq P₁ P₂ t * causal_likelihood (kernel N t) y :=
    hJ t.1 t.2.1 t.2.2 y
  exact scaled_rates hk δ _ _ _ _ hr₁ hr₂
    (strategy_sum_le N δ hzero hk hmax hgap Pq P₁ P₂ J hJ')

end OMA.S_itp_two_way_channel_capacity.Solutions.TwoWayChannelCapacity

end FiniteHorizon

/-! ## Choosing the noise law by compactness -/

section NoiseOptimizer

open scoped BigOperators

namespace OMA.S_itp_two_way_channel_capacity.Solutions.TwoWayChannelCapacity

/-- The bit entropy contributed by a conditioned cell split into masses `x` and `y`. -/
private noncomputable def splitEntropy (x y : ℝ) : ℝ :=
  (Real.negMulLog x + Real.negMulLog y - Real.negMulLog (x + y)) / Real.log 2

private theorem splitEntropy_eq {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    splitEntropy x y = negPLogP x + negPLogP y - negPLogP (x + y) := by
  simp only [splitEntropy, Known.negPLogP_eq_negMulLog hx, Known.negPLogP_eq_negMulLog hy,
    Known.negPLogP_eq_negMulLog (add_nonneg hx hy), add_div, sub_div]

private theorem splitEntropy_zero_left (y : ℝ) : splitEntropy 0 y = 0 := by
  simp [splitEntropy]

private theorem splitEntropy_smul (s x y : ℝ) :
    splitEntropy (s * x) (s * y) = s * splitEntropy x y := by
  unfold splitEntropy
  rw [← mul_add]
  simp_rw [Real.negMulLog_mul]
  ring

private theorem splitEntropy_eq_bin {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hm : x + y = 1) :
    splitEntropy x y = binaryEntropy x := by
  rw [splitEntropy_eq hx hy, hm, show y = 1 - x by linarith]
  simp [binaryEntropy, negPLogP, log2]

/-- Conditioning on a false multiplier makes the output constant, so the 00 mass cancels. -/
private theorem f_eq_mass (P : ProbDist BitPair) :
    f P = splitEntropy (P.pmf (false, true)) (P.pmf (true, true)) +
      splitEntropy (P.pmf (true, false)) (P.pmf (true, true)) := by
  classical
  rw [splitEntropy_eq (P.nonneg _) (P.nonneg _), splitEntropy_eq (P.nonneg _) (P.nonneg _)]
  simp [f, condEntropy, shannonEntropy, ProbDist.map, ProbDist.snd, Fintype.sum_prod_type,
    show negPLogP 0 = 0 by simp [negPLogP]]
  ring_nf

private noncomputable def massValue (p : BitPair → ℝ) : ℝ :=
  splitEntropy (p (false, true)) (p (true, true)) +
    splitEntropy (p (true, false)) (p (true, true))

private theorem continuous_massValue : Continuous massValue := by
  unfold massValue splitEntropy
  fun_prop

private def massSimplex : Set (BitPair → ℝ) :=
  Set.pi Set.univ (fun _ => Set.Icc (0 : ℝ) 1) ∩ {p | ∑ a, p a = 1}

private theorem pmf_mem_simplex (P : ProbDist BitPair) : P.pmf ∈ massSimplex :=
  ⟨fun a _ => ⟨P.nonneg a, Bridge.pmf_le_one P a⟩, P.sum_one⟩

private theorem massSimplex_isCompact : IsCompact massSimplex := by
  refine (isCompact_univ_pi (fun _ : BitPair => isCompact_Icc)).inter_right ?_
  apply isClosed_eq (f := fun p : BitPair → ℝ => ∑ a, p a) (g := fun _ => 1)
  · fun_prop
  · exact continuous_const

private def faceMass (x y z : ℝ) (b : BitPair) : ℝ :=
  match b with
  | (false, false) => 0
  | (false, true) => x
  | (true, false) => y
  | (true, true) => z

private def faceDist (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (h : x + y + z = 1) : ProbDist BitPair where
  pmf := faceMass x y z
  nonneg := by
    rintro ⟨a, b⟩
    cases a <;> cases b <;> simp [faceMass, hx, hy, hz]
  sum_one := by
    simp [Fintype.sum_prod_type, faceMass]
    linarith

private noncomputable def uniformFace : ProbDist BitPair :=
  faceDist (1 / 3) (1 / 3) (1 / 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem f_uniformFace : f uniformFace = 4 / 3 := by
  rw [f_eq_mass]
  change splitEntropy (1 / 3) (1 / 3) + splitEntropy (1 / 3) (1 / 3) = 4 / 3
  have h : splitEntropy (1 / 3) (1 / 3) = 2 / 3 := by
    have hs := splitEntropy_smul (2 / 3) (1 / 2) (1 / 2)
    have hone : splitEntropy (1 / 2) (1 / 2) = 1 := by
      rw [splitEntropy_eq_bin (by norm_num) (by norm_num) (by norm_num), Known.binaryEntropy_half]
    rw [hone] at hs
    norm_num at hs ⊢
    exact hs
  rw [h]
  norm_num

private theorem bool_pmf_sum (P : ProbDist Bool) : P.pmf true + P.pmf false = 1 := by
  rw [← Fintype.sum_bool]
  exact P.sum_one

private theorem f_prod_zero_cell_le (P Q : ProbDist Bool)
    (h : (P.prod Q).pmf (false, false) = 0) : f (P.prod Q) ≤ 1 := by
  change P.pmf false * Q.pmf false = 0 at h
  rw [f_eq_mass]
  simp only [ProbDist.prod]
  rcases mul_eq_zero.mp h with hp | hq
  · have hp' : P.pmf true = 1 := by linarith [bool_pmf_sum P]
    rw [hp, hp', zero_mul, one_mul, one_mul, splitEntropy_zero_left, zero_add,
      splitEntropy_eq_bin (Q.nonneg _) (Q.nonneg _) (by linarith [bool_pmf_sum Q])]
    exact Known.binaryEntropy_le_one (Q.nonneg _) (Bridge.pmf_le_one Q _)
  · have hq' : Q.pmf true = 1 := by linarith [bool_pmf_sum Q]
    rw [hq, hq', mul_one, mul_one, mul_zero, splitEntropy_zero_left, add_zero,
      splitEntropy_eq_bin (P.nonneg _) (P.nonneg _) (by linarith [bool_pmf_sum P])]
    exact Known.binaryEntropy_le_one (P.nonneg _) (Bridge.pmf_le_one P _)

/-- Every maximizer has zero mass at `(false, false)`. -/
private theorem maximizing_zero_cell (N : ProbDist BitPair) (hmax : ∀ P, f P ≤ f N) :
    N.pmf (false, false) = 0 := by
  let x := N.pmf (false, true)
  let y := N.pmf (true, false)
  let z := N.pmf (true, true)
  let s := x + y + z
  have hx : 0 ≤ x := N.nonneg _
  have hy : 0 ≤ y := N.nonneg _
  have hz : 0 ≤ z := N.nonneg _
  have hs_sum : s + N.pmf (false, false) = 1 := by
    have h := N.sum_one
    simp only [BitPair, Fintype.sum_prod_type, Fintype.sum_bool] at h
    dsimp [s, x, y, z]
    linarith
  have hpos : 0 < f N := by linarith [hmax uniformFace, f_uniformFace]
  have hs : 0 < s := by
    by_contra! h
    have ex : x = 0 := by dsimp [s] at h; linarith
    have ey : y = 0 := by dsimp [s] at h; linarith
    have ez : z = 0 := by dsimp [s] at h; linarith
    rw [f_eq_mass] at hpos
    change 0 < splitEntropy x z + splitEntropy y z at hpos
    simp [ex, ey, ez, splitEntropy_zero_left] at hpos
  by_contra h
  have hlt : s < 1 := by
    have := lt_of_le_of_ne (N.nonneg (false, false)) (Ne.symm h)
    linarith
  let R := faceDist (x / s) (y / s) (z / s)
    (div_nonneg hx hs.le) (div_nonneg hy hs.le) (div_nonneg hz hs.le)
    (by rw [← add_div, ← add_div]; exact div_self hs.ne')
  have hscale : f N = s * f R := by
    rw [f_eq_mass N, f_eq_mass R]
    change splitEntropy x z + splitEntropy y z =
      s * (splitEntropy (x / s) (z / s) + splitEntropy (y / s) (z / s))
    rw [mul_add, ← splitEntropy_smul, ← splitEntropy_smul]
    simp [hs.ne', mul_comm s]
  have hle := mul_le_mul_of_nonneg_left (hmax R) hs.le
  have hstrict := mul_lt_of_lt_one_left hpos hlt
  linarith

private noncomputable def productValue (p : ℝ × ℝ) : ℝ :=
  splitEntropy ((1 - p.1) * p.2) (p.1 * p.2) +
    splitEntropy (p.1 * (1 - p.2)) (p.1 * p.2)

private theorem continuous_productValue : Continuous productValue := by
  unfold productValue splitEntropy
  fun_prop

private theorem productValue_eq (P Q : ProbDist Bool) :
    productValue (P.pmf true, Q.pmf true) = f (P.prod Q) := by
  have hp : 1 - P.pmf true = P.pmf false := by linarith [bool_pmf_sum P]
  have hq : 1 - Q.pmf true = Q.pmf false := by linarith [bool_pmf_sum Q]
  rw [f_eq_mass]
  simp [productValue, hp, hq, ProbDist.prod]

/-- A joint noise optimizer on the missing-00 face strictly beats all product laws,
with a single positive gap uniform over the two input marginal laws. -/
theorem noise_optimizer :
    ∃ (N : ProbDist BitPair) (δ : ℝ), N.pmf (false, false) = 0 ∧ 0 < δ ∧
      (∀ P : ProbDist BitPair, f P ≤ f N) ∧ ∀ P Q : ProbDist Bool, f (P.prod Q) ≤ f N - δ := by
  obtain ⟨p, hp, hpmax⟩ := massSimplex_isCompact.exists_isMaxOn
    ⟨uniformFace.pmf, pmf_mem_simplex uniformFace⟩ continuous_massValue.continuousOn
  let N : ProbDist BitPair := ⟨p, fun a => (hp.1 a (Set.mem_univ _)).1, hp.2⟩
  have hN (P : ProbDist BitPair) : f P ≤ f N := by
    rw [f_eq_mass P, f_eq_mass N]
    exact hpmax (pmf_mem_simplex P)
  let square : Set (ℝ × ℝ) := Set.Icc 0 1 ×ˢ Set.Icc 0 1
  have hs : IsCompact square := isCompact_Icc.prod isCompact_Icc
  have hne : square.Nonempty := ⟨(0, 0), by norm_num [square]⟩
  obtain ⟨b, hb, hmax⟩ := hs.exists_isMaxOn hne continuous_productValue.continuousOn
  let P := ProbDist.bernoulli b.1 hb.1.1 hb.1.2
  let Q := ProbDist.bernoulli b.2 hb.2.1 hb.2.2
  have heq : productValue b = f (P.prod Q) := by
    simpa [P, Q, ProbDist.bernoulli] using productValue_eq P Q
  have hlt : f (P.prod Q) < f N := by
    apply lt_of_le_of_ne (hN _)
    intro he
    have hz := maximizing_zero_cell (P.prod Q) (fun R => (hN R).trans_eq he.symm)
    have hle := f_prod_zero_cell_le P Q hz
    linarith [hN uniformFace, f_uniformFace]
  refine ⟨N, f N - f (P.prod Q), maximizing_zero_cell N hN, sub_pos.mpr hlt, hN, ?_⟩
  intro P' Q'
  rw [sub_sub_cancel, ← heq, ← productValue_eq]
  exact hmax ⟨⟨P'.nonneg _, Bridge.pmf_le_one P' _⟩, ⟨Q'.nonneg _, Bridge.pmf_le_one Q' _⟩⟩

end OMA.S_itp_two_way_channel_capacity.Solutions.TwoWayChannelCapacity

end NoiseOptimizer

/-! ## Operational achievability -/

section ZeroErrorPipeline

/-!
The missing-`00` feedback pipeline from Weng, Alajaji and Linder, Example 4.
Each terminal forwards the noise bit that its previous output disclosed.
-/

namespace OMA.S_itp_two_way_channel_capacity.Solutions.TwoWayChannelCapacity

open scoped BigOperators
open OMA.S_itp_two_way_channel_capacity

private noncomputable def previousNoise {n : ℕ} (i : Fin n) (past : Fin i.val → Fin 8) : Bool :=
  if hi : 0 < i.val then (outBits (past ⟨i.val - 1, Nat.sub_lt hi Nat.one_pos⟩)).2.2 else false

private def payload {n : ℕ} (bits : Fin (n - 1) → Bool) (i : Fin n) : Bool :=
  if hi : i.val < n - 1 then bits ⟨i.val, hi⟩ else false

private noncomputable def encode {n : ℕ} (bits : Fin (n - 1) → Bool)
    (i : Fin n) (past : Fin i.val → Fin 8) : Fin 4 :=
  inBits.symm (previousNoise i past, payload bits i)

private def recover (current : Out) (nextAnd : Bool) : Bool :=
  Bool.xor current.2.1 (if current.2.2 then nextAnd else true)

private lemma recover_slot (a b own known : Bool)
    (h : (own, known) ≠ (false, false)) :
    recover (a, Bool.xor b own, known) (known && own) = b := by
  cases b <;> cases own <;> cases known <;> simp_all [recover]

private def payloadIndex {n : ℕ} (j : Fin (n - 1)) : Fin n :=
  j.castLE (Nat.sub_le n 1)

private def revealIndex {n : ℕ} (j : Fin (n - 1)) : Fin n :=
  ⟨j.val.succ, by omega⟩

private lemma previousNoise_reveal {n : ℕ} (j : Fin (n - 1)) (y : Fin n → Fin 8) :
    previousNoise (revealIndex j)
      (fun i => y ⟨i.val, Nat.lt_trans i.isLt (revealIndex j).isLt⟩) =
        (outBits (y (payloadIndex j))).2.2 := by
  have hpos : 0 < (revealIndex j).val := Nat.succ_pos _
  rw [previousNoise, dif_pos hpos]
  apply congrArg (fun i : Fin n => (outBits (y i)).2.2)
  exact Fin.ext (Nat.succ_sub_one j.val)

private lemma payload_at_index {n : ℕ} (bits : Fin (n - 1) → Bool) (j : Fin (n - 1)) :
    payload bits (payloadIndex j) = bits j := by
  have hj : (payloadIndex j).val < n - 1 := j.isLt
  rw [payload, dif_pos hj]
  rfl

private noncomputable def readPayload {n : ℕ} (y : Fin n → Fin 8) (j : Fin (n - 1)) : Bool :=
  recover (outBits (y (payloadIndex j))) (outBits (y (revealIndex j))).1

private lemma pipeline_reads {n : ℕ} (N : ProbDist BitPair)
    (h00 : N.pmf (false, false) = 0) (b₁ b₂ : Fin (n - 1) → Bool)
    (y : Fin n → Fin 8 × Fin 8)
    (h : ∀ i : Fin n, (channel N).trans
      (encode b₁ i (fun j => (y ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩).1),
       encode b₂ i (fun j => (y ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩).2)) (y i) ≠ 0) :
    (fun j => readPayload (fun i => (y i).1) j) = b₂ ∧
    (fun j => readPayload (fun i => (y i).2) j) = b₁ := by
  classical
  let a₁ (i : Fin n) := previousNoise i (fun j => (y ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩).1)
  let a₂ (i : Fin n) := previousNoise i (fun j => (y ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩).2)
  have hNoise (i : Fin n) : ∃ z : BitPair, N.pmf z ≠ 0 ∧
      emit (a₁ i, payload b₁ i) (a₂ i, payload b₂ i) z =
        (outBits (y i).1, outBits (y i).2) := by
    obtain ⟨z, hz, he⟩ := channel_support (h i)
    exact ⟨z, hz, by simpa only [encode, Equiv.apply_symm_apply] using he⟩
  choose z hz hey using hNoise
  have hy₁ (i : Fin n) : outBits (y i).1 =
      (a₁ i && a₂ i, Bool.xor (payload b₂ i) (z i).1, (z i).2) :=
    (congrArg Prod.fst (hey i)).symm
  have hy₂ (i : Fin n) : outBits (y i).2 =
      (a₁ i && a₂ i, Bool.xor (payload b₁ i) (z i).2, (z i).1) :=
    (congrArg Prod.snd (hey i)).symm
  have hnz (i : Fin n) : z i ≠ (false, false) := by
    intro he
    exact hz i (he ▸ h00)
  have hprev (j : Fin (n - 1)) :
      a₁ (revealIndex j) = (z (payloadIndex j)).2 ∧
      a₂ (revealIndex j) = (z (payloadIndex j)).1 := by
    constructor
    · dsimp only [a₁]
      rw [previousNoise_reveal j (fun i => (y i).1), hy₁]
    · dsimp only [a₂]
      rw [previousNoise_reveal j (fun i => (y i).2), hy₂]
  constructor
  · funext j
    have hslot := recover_slot (a₁ (payloadIndex j) && a₂ (payloadIndex j)) (b₂ j)
      (z (payloadIndex j)).1 (z (payloadIndex j)).2 (hnz (payloadIndex j))
    simpa only [readPayload, hy₁, payload_at_index, (hprev j).1, (hprev j).2] using hslot
  · funext j
    have hswap : ((z (payloadIndex j)).2, (z (payloadIndex j)).1) ≠ (false, false) := by
      intro h
      exact hnz (payloadIndex j) (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
    have hslot := recover_slot (a₁ (payloadIndex j) && a₂ (payloadIndex j)) (b₁ j)
      (z (payloadIndex j)).2 (z (payloadIndex j)).1 hswap
    rw [Bool.and_comm (z (payloadIndex j)).1 (z (payloadIndex j)).2] at hslot
    simpa only [readPayload, hy₂, payload_at_index, (hprev j).1, (hprev j).2] using hslot

private theorem pipeline_achievable (N : ProbDist BitPair)
    (h00 : N.pmf (false, false) = 0) {R : ℝ} (hR0 : 0 ≤ R) (hR1 : R < 1) :
    IsTWCAchievable (channel N) R R := by
  classical
  have hgap : 0 < 1 - R := sub_pos.mpr hR1
  obtain ⟨n₀, hn₀⟩ := exists_nat_gt (1 / (1 - R))
  refine ⟨hR0, hR0, fun ε hε => ⟨n₀, fun n hn => ?_⟩⟩
  dsimp only
  let M := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R)))
  change ∃ (enc₁ : ∀ i : Fin n, Fin M → (Fin i.val → Fin 8) → Fin 4)
    (enc₂ : ∀ i : Fin n, Fin M → (Fin i.val → Fin 8) → Fin 4)
    (dec₁ : Fin M → (Fin n → Fin 8) → Fin M)
    (dec₂ : Fin M → (Fin n → Fin 8) → Fin M),
    ((1 : ℝ) / ((M * M : ℕ) : ℝ)) *
      ∑ m₁ : Fin M, ∑ m₂ : Fin M, ∑ y : Fin n → Fin 8 × Fin 8,
        (if dec₁ m₁ (fun i => (y i).1) ≠ m₂ ∨ dec₂ m₂ (fun i => (y i).2) ≠ m₁
         then ∏ i : Fin n, (channel N).trans
          (enc₁ i m₁ (fun j => (y ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩).1),
           enc₂ i m₂ (fun j => (y ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩).2)) (y i)
         else 0) ≤ ε
  have : Nonempty (Fin M) := ⟨⟨0, lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)⟩⟩
  have hngap : 1 < (n : ℝ) * (1 - R) :=
    (div_lt_iff₀ hgap).mp (hn₀.trans_le (by exact_mod_cast hn))
  have hnpos : 0 < n := by
    by_contra! hn
    have : n = 0 := Nat.eq_zero_of_le_zero hn
    norm_num [this] at hngap
  have hexp : (n : ℝ) * R ≤ ((n - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    nlinarith
  have hcard : Fintype.card (Fin M) ≤ Fintype.card (Fin (n - 1) → Bool) := by
    rw [Fintype.card_fin, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
    apply max_le Nat.one_le_two_pow
    apply Nat.floor_le_of_le
    push_cast
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
  obtain ⟨bits⟩ := Function.Embedding.nonempty_of_card_le hcard
  let dec : (Fin n → Fin 8) → Fin M :=
    fun y => Function.invFun bits (readPayload y)
  refine ⟨fun i m y => encode (bits m) i y, fun i m y => encode (bits m) i y,
    fun _ => dec, fun _ => dec, ?_⟩
  have hzero (m₁ m₂ : Fin M) (y : Fin n → Fin 8 × Fin 8) :
      (if dec (fun i => (y i).1) ≠ m₂ ∨ dec (fun i => (y i).2) ≠ m₁
       then ∏ i : Fin n, (channel N).trans
        (encode (bits m₁) i (fun j => (y ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩).1),
         encode (bits m₂) i (fun j => (y ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩).2)) (y i)
       else 0) = 0 := by
    split_ifs with herr
    swap
    · rfl
    by_contra hprod
    have hs := pipeline_reads N h00 (bits m₁) (bits m₂) y
      (fun i hi => hprod (Finset.prod_eq_zero (Finset.mem_univ i) hi))
    apply herr.elim <;> intro hbad <;> apply hbad
    · unfold dec
      rw [show readPayload (fun i => (y i).1) = bits m₂ from hs.1]
      exact Function.leftInverse_invFun bits.injective _
    · unfold dec
      rw [show readPayload (fun i => (y i).2) = bits m₁ from hs.2]
      exact Function.leftInverse_invFun bits.injective _
  simpa only [hzero, Finset.sum_const_zero, mul_zero] using hε.le

/-- The zero-error pipeline exchanges one bit in each direction per use up to one
    final use to reveal the last payload noise bits. -/
theorem corner_mem_capacity (N : ProbDist BitPair) (h00 : N.pmf (false, false) = 0) :
    ((1 : ℝ), (1 : ℝ)) ∈ twcCapacityRegion (channel N) := by
  have he : (1 : ℝ) ∈ closure (Set.Ico 0 1) := by
    rw [closure_Ico (by norm_num : (0 : ℝ) ≠ 1)]
    exact ⟨zero_le_one, le_rfl⟩
  have hd : Continuous (fun R : ℝ => (R, R)) := continuous_id.prodMk continuous_id
  have hlim : ((1 : ℝ), (1 : ℝ)) ∈ closure ((fun R : ℝ => (R, R)) '' Set.Ico 0 1) :=
    mem_closure_image hd.continuousAt he
  refine closure_mono ?_ hlim
  rintro _ ⟨R, hR, rfl⟩
  exact pipeline_achievable N h00 hR.1 hR.2

end OMA.S_itp_two_way_channel_capacity.Solutions.TwoWayChannelCapacity

end ZeroErrorPipeline


open OMA.S_itp_two_way_channel_capacity.Solutions.TwoWayChannelCapacity in
theorem OMA.solution : type_of% @OMA.S_itp_two_way_channel_capacity.main := by
  obtain ⟨N, δ, hzero, hδ, hmax, hgap⟩ := noise_optimizer
  refine ⟨channel N, δ, hδ, corner_mem_capacity N hzero, ?_⟩
  intro k hk r hr
  exact innerBound_sum_le N δ hzero hmax hgap k hk hr
