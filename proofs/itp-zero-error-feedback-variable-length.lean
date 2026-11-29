import OMAStatements.S_itp_zero_error_feedback_variable_length
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Constructions

/-! Native port of the finite disprover-channel proof from the catalogue archive.
    https://doi.org/10.5281/zenodo.24618303 -/

open scoped BigOperators
open OMA.S_itp_zero_error_feedback_variable_length


namespace ZeroErrorFeedbackProof

private noncomputable def uniform {α : Type*} [Fintype α] [Nonempty α] : ProbDist α where
  pmf := fun _ => (1 : ℝ) / (Fintype.card α : ℝ)
  nonneg := fun _ => by positivity
  sum_one := by
    have hcard : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp [hcard]

end ZeroErrorFeedbackProof

namespace ZeroErrorFeedbackProof

noncomputable section

variable {α β : Type*} [Fintype α] [Fintype β]

/-- The output law induced by one independent input draw. -/
def outputLaw (W : DMC α β) (P : ProbDist α) : ProbDist β :=
  (W.joint P).snd

theorem outputLaw_pmf (W : DMC α β) (P : ProbDist α) (y : β) :
    (outputLaw W P).pmf y = ∑ x, P.pmf x * W.trans x y :=
  rfl

theorem outputLaw_pos (W : DMC α β) (P : ProbDist α) {x : α} {y : β}
    (hP : 0 < P.pmf x) (hW : 0 < W.trans x y) : 0 < (outputLaw W P).pmf y := by
  classical
  rw [outputLaw_pmf]
  calc
    0 < P.pmf x * W.trans x y := mul_pos hP hW
    _ ≤ ∑ z, P.pmf z * W.trans z y :=
      Finset.single_le_sum (fun z _ => mul_nonneg (P.nonneg z) (W.nonneg z y))
        (Finset.mem_univ x)

/-- The false-codeword likelihood has unit conditional mean on the output support. -/
theorem expected_likelihoodRatio (W : DMC α β) (P : ProbDist α) (y : β)
    (h : 0 < (outputLaw W P).pmf y) :
    ∑ x, P.pmf x * (W.trans x y / (outputLaw W P).pmf y) = 1 := by
  simp_rw [← mul_div_assoc]
  rw [← Finset.sum_div, ← outputLaw_pmf, div_self h.ne']

theorem expected_likelihoodRatio_le_one (W : DMC α β) (P : ProbDist α) (y : β) :
    ∑ x, P.pmf x * (W.trans x y / (outputLaw W P).pmf y) ≤ 1 := by
  rcases ((outputLaw W P).nonneg y).eq_or_lt with h | h
  · simp [← h]
  · rw [expected_likelihoodRatio W P y h]

private theorem joint_fst_pmf (W : DMC α β) (P : ProbDist α) (x : α) :
    (W.joint P).fst.pmf x = P.pmf x := by
  change (∑ y, P.pmf x * W.trans x y) = P.pmf x
  rw [← Finset.mul_sum, W.sum_one, mul_one]

theorem log2_mul_of_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    log2 (a * b) = log2 a + log2 b := by
  simp only [log2, Real.log_mul ha.ne' hb.ne', add_div]

theorem log2_mono_of_pos {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    log2 a ≤ log2 b := by
  exact div_le_div_of_nonneg_right (Real.log_le_log ha hab) (Real.log_nonneg (by norm_num))

private theorem log2_div_of_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    log2 (a / b) = log2 a - log2 b := by
  simp only [log2, Real.log_div ha.ne' hb.ne', sub_div]

/-- One base-two log-likelihood increment, using the induced output law as reference. -/
def logIncrement (W : DMC α β) (P : ProbDist α) (x : α) (y : β) : ℝ :=
  log2 (W.trans x y / (outputLaw W P).pmf y)

theorem exists_logIncrement_bound (W : DMC α β) (P : ProbDist α) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x y, logIncrement W P x y ≤ B := by
  classical
  refine ⟨∑ x : α, ∑ y : β, |logIncrement W P x y|, ?_, ?_⟩
  · exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  · intro x y
    calc
      logIncrement W P x y ≤ |logIncrement W P x y| := le_abs_self _
      _ ≤ ∑ z : β, |logIncrement W P x z| :=
        Finset.single_le_sum (f := fun z : β => |logIncrement W P x z|)
          (fun _ _ => abs_nonneg _) (Finset.mem_univ y)
      _ ≤ ∑ w : α, ∑ z : β, |logIncrement W P w z| :=
        Finset.single_le_sum (f := fun w : α => ∑ z : β, |logIncrement W P w z|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ x)

private theorem negPLogP_eq {a : ℝ} (ha : 0 ≤ a) : negPLogP a = -(a * log2 a) := by
  rcases ha.eq_or_lt with rfl | h
  · simp [negPLogP]
  · rw [negPLogP, if_neg h.not_ge, neg_mul]

private theorem shannonEntropy_eq_sum {γ : Type*} [Fintype γ] (P : ProbDist γ) :
    shannonEntropy P = -∑ x, P.pmf x * log2 (P.pmf x) := by
  simp only [shannonEntropy, negPLogP_eq (P.nonneg _), Finset.sum_neg_distrib]

/-- The drift of the true message's log likelihood is the channel mutual information. -/
theorem expected_logIncrement (W : DMC α β) (P : ProbDist α) :
    ∑ x, ∑ y, P.pmf x * W.trans x y * logIncrement W P x y = W.mutualInfo P := by
  let Q := outputLaw W P
  have point (x : α) (y : β) :
      P.pmf x * W.trans x y * logIncrement W P x y =
        P.pmf x * W.trans x y * log2 (P.pmf x * W.trans x y) -
          P.pmf x * W.trans x y * log2 (P.pmf x) -
          P.pmf x * W.trans x y * log2 (Q.pmf y) := by
    rcases (P.nonneg x).eq_or_lt with hp | hp
    · simp [← hp]
    rcases (W.nonneg x y).eq_or_lt with hw | hw
    · simp [← hw]
    rw [logIncrement, ← show Q.pmf y = (outputLaw W P).pmf y from rfl,
      log2_div_of_pos hw (outputLaw_pos W P hp hw), log2_mul_of_pos hp hw]
    ring
  have sumInput :
      (∑ x, ∑ y, P.pmf x * W.trans x y * log2 (P.pmf x)) =
        ∑ x, P.pmf x * log2 (P.pmf x) := by
    apply Finset.sum_congr rfl
    intro x _
    calc
      (∑ y, P.pmf x * W.trans x y * log2 (P.pmf x)) =
          ∑ y, W.trans x y * (P.pmf x * log2 (P.pmf x)) := by
        apply Finset.sum_congr rfl
        intro y _
        ring
      _ = _ := by rw [← Finset.sum_mul, W.sum_one, one_mul]
  have sumOutput :
      (∑ x, ∑ y, P.pmf x * W.trans x y * log2 (Q.pmf y)) =
        ∑ y, Q.pmf y * log2 (Q.pmf y) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    rw [← Finset.sum_mul, show Q.pmf y = ∑ x, P.pmf x * W.trans x y from rfl]
  simp_rw [point, Finset.sum_sub_distrib]
  rw [sumInput, sumOutput]
  unfold DMC.mutualInfo mutualInfo
  simp only [shannonEntropy_eq_sum, joint_fst_pmf, Fintype.sum_prod_type]
  change _ = -(∑ x, P.pmf x * log2 (P.pmf x)) + -(∑ y, Q.pmf y * log2 (Q.pmf y)) -
    -(∑ x, ∑ y, P.pmf x * W.trans x y * log2 (P.pmf x * W.trans x y))
  ring

private def entropyTerm (a : ℝ) : ℝ := -(a * log2 a)

private theorem continuous_entropyTerm : Continuous entropyTerm := by
  unfold entropyTerm
  simp only [log2, ← mul_div_assoc]
  exact (Real.continuous_mul_log.div_const (Real.log 2)).fun_neg

private def miExtension (W : DMC α β) (p : α → ℝ) : ℝ :=
  (∑ x, entropyTerm (p x)) +
    (∑ y, entropyTerm (∑ x, p x * W.trans x y)) -
    (∑ x, ∑ y, entropyTerm (p x * W.trans x y))

private theorem continuous_miExtension (W : DMC α β) : Continuous (miExtension W) := by
  unfold miExtension
  have h (x : α) (y : β) : Continuous (fun p : α → ℝ => p x * W.trans x y) :=
    (continuous_apply x).mul continuous_const
  exact (continuous_finsetSum _ fun x _ => continuous_entropyTerm.comp (continuous_apply x)).add
    (continuous_finsetSum _ fun y _ =>
      continuous_entropyTerm.comp (continuous_finsetSum _ fun x _ => h x y)) |>.sub
    (continuous_finsetSum _ fun x _ =>
      continuous_finsetSum _ fun y _ => continuous_entropyTerm.comp (h x y))

private theorem miExtension_pmf (W : DMC α β) (P : ProbDist α) :
    miExtension W P.pmf = W.mutualInfo P := by
  unfold DMC.mutualInfo mutualInfo shannonEntropy miExtension entropyTerm
  simp only [joint_fst_pmf, Fintype.sum_prod_type]
  change _ = (∑ x, negPLogP (P.pmf x)) +
    (∑ y, negPLogP ((outputLaw W P).pmf y)) -
    (∑ x, ∑ y, negPLogP ((W.joint P).pmf (x, y)))
  simp_rw [negPLogP_eq (P.nonneg _), negPLogP_eq ((outputLaw W P).nonneg _),
    negPLogP_eq ((W.joint P).nonneg _)]
  rfl

/-- The finite input simplex is compact, and mutual information attains its maximum there. -/
theorem exists_capacity_achieving [Nonempty α] (W : DMC α β) :
    ∃ P : ProbDist α, W.mutualInfo P = W.capacity := by
  classical
  let S : Set (α → ℝ) := {p | (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1}
  have hClosed : IsClosed S := by
    have hS : S = (⋂ x : α, {p : α → ℝ | 0 ≤ p x}) ∩ {p | ∑ x, p x = 1} := by
      ext p
      simp [S]
    rw [hS]
    exact (isClosed_iInter fun x => isClosed_le continuous_const (continuous_apply x)).inter
      (isClosed_eq (continuous_finsetSum _ fun x _ => continuous_apply x) continuous_const)
  have hSubset : S ⊆ Set.Icc 0 1 := by
    intro p hp
    change (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1 at hp
    refine ⟨hp.1, fun x => ?_⟩
    calc
      p x ≤ ∑ z, p z := Finset.single_le_sum (fun z _ => hp.1 z) (Finset.mem_univ x)
      _ = 1 := hp.2
  have hNonempty : S.Nonempty := ⟨uniform.pmf, uniform.nonneg,
    uniform.sum_one⟩
  obtain ⟨p, hp, hMax⟩ :=
    (isCompact_Icc.of_isClosed_subset hClosed hSubset).exists_isMaxOn hNonempty
      (continuous_miExtension W).continuousOn
  let P : ProbDist α := ⟨p, hp.1, hp.2⟩
  have hBound (R : ProbDist α) : W.mutualInfo R ≤ W.mutualInfo P := by
    rw [← miExtension_pmf W R, ← miExtension_pmf W P]
    exact hMax (show R.pmf ∈ S from ⟨R.nonneg, R.sum_one⟩)
  refine ⟨P, ?_⟩
  unfold DMC.capacity
  symm
  apply csSup_eq_of_forall_le_of_forall_lt_exists_gt
  · exact ⟨_, P, rfl⟩
  · rintro _ ⟨R, rfl⟩
    exact hBound R
  · exact fun _ h => ⟨_, ⟨P, rfl⟩, h⟩

end

end ZeroErrorFeedbackProof

namespace ZeroErrorFeedbackProof

variable {α β ι : Type*} [Fintype α] [Fintype β] [Fintype ι] [DecidableEq ι]

/-- One independent input sample for every message. -/
noncomputable def columnLaw (ι : Type*) [Fintype ι] [DecidableEq ι]
    (P : ProbDist α) : ProbDist (ι → α) where
  pmf := fun c => ∏ i, P.pmf (c i)
  nonneg := fun _ => Finset.prod_nonneg (fun i _ => P.nonneg _)
  sum_one := by rw [← Fintype.prod_sum (κ := fun _ : ι => α) (fun _ x => P.pmf x)]; simp [P.sum_one]

@[simp] theorem columnLaw_pmf (P : ProbDist α) (c : ι → α) :
    (columnLaw ι P).pmf c = ∏ i, P.pmf (c i) := rfl

private theorem column_mean_prod (P : ProbDist α) (g : ι → α → ℝ) :
    (∑ c : ι → α, (columnLaw ι P).pmf c * (∏ i, g i (c i))) =
      ∏ i, ∑ x, P.pmf x * g i x := by
  simp only [columnLaw_pmf, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (κ := fun _ : ι => α) (fun i x => P.pmf x * g i x)).symm

private theorem prod_one_coord (m : ι) (f : ι → ℝ) :
    (∏ i, if i = m then f i else 1) = f m := by
  rw [Finset.prod_eq_single_of_mem m (Finset.mem_univ m)]
  · simp
  · intro i _ hi
    simp [hi]

private theorem column_mean_one (P : ProbDist α) (m : ι) (f : α → ℝ) :
    (∑ c : ι → α, (columnLaw ι P).pmf c * f (c m)) = ∑ x, P.pmf x * f x := by
  calc
    _ = ∑ c : ι → α, (columnLaw ι P).pmf c * (∏ i, if i = m then f (c i) else 1) := by
      simp_rw [prod_one_coord]
    _ = ∏ i, ∑ x, P.pmf x * (if i = m then f x else 1) :=
      column_mean_prod P (fun i x => if i = m then f x else 1)
    _ = ∏ i, if i = m then (∑ x, P.pmf x * f x) else 1 := by
      apply Finset.prod_congr rfl
      intro i _
      by_cases hi : i = m <;> simp [hi, P.sum_one]
    _ = _ := prod_one_coord m _

private theorem column_mean_two (P : ProbDist α) (m j : ι) (h : m ≠ j) (f g : α → ℝ) :
    (∑ c : ι → α, (columnLaw ι P).pmf c * (f (c m) * g (c j))) =
      (∑ x, P.pmf x * f x) * (∑ x, P.pmf x * g x) := by
  let a (i : ι) (x : α) := if i = m then f x else 1
  let b (i : ι) (x : α) := if i = j then g x else 1
  have hcol (c : ι → α) : (∏ i, a i (c i) * b i (c i)) = f (c m) * g (c j) := by
    rw [Finset.prod_mul_distrib]
    exact congrArg₂ (· * ·) (prod_one_coord m (fun i => f (c i)))
      (prod_one_coord j (fun i => g (c i)))
  have hmean (i : ι) : (∑ x, P.pmf x * (a i x * b i x)) =
      (if i = m then (∑ x, P.pmf x * f x) else 1) *
      (if i = j then (∑ x, P.pmf x * g x) else 1) := by
    by_cases hi : i = m
    · subst i
      simp [a, b, h]
    · by_cases hj : i = j
      · subst i
        simp [a, b, h.symm]
      · simp [a, b, hi, hj, P.sum_one]
  calc
    _ = ∑ c : ι → α, (columnLaw ι P).pmf c * (∏ i, a i (c i) * b i (c i)) := by
      simp_rw [hcol]
    _ = ∏ i, ∑ x, P.pmf x * (a i x * b i x) :=
      column_mean_prod P (fun i x => a i x * b i x)
    _ = _ := by simp_rw [hmean, Finset.prod_mul_distrib, prod_one_coord]

/-- Redirect mass-zero letters to a designated supported input. -/
noncomputable def supportedLetter (P : ProbDist α) (x₀ x : α) : α :=
  if 0 < P.pmf x then x else x₀

theorem supportedLetter_pos (P : ProbDist α) (x₀ x : α) (h₀ : 0 < P.pmf x₀) :
    0 < P.pmf (supportedLetter P x₀ x) := by
  by_cases h : 0 < P.pmf x <;> simp [supportedLetter, h, h₀]

private theorem supportedLetter_weighted (P : ProbDist α) (x₀ x : α) (f : α → ℝ) :
    P.pmf x * f (supportedLetter P x₀ x) = P.pmf x * f x := by
  by_cases h : 0 < P.pmf x
  · simp [supportedLetter, h]
  · simp [le_antisymm (le_of_not_gt h) (P.nonneg x)]

/-- The true message's single-step expected log-score increment is the mutual information. -/
theorem mean_log_increment (W : DMC α β) (P : ProbDist α) (x₀ : α) (m : ι) :
    (∑ c : ι → α, (columnLaw ι P).pmf c *
      (∑ y : β, W.trans (supportedLetter P x₀ (c m)) y *
        logIncrement W P (supportedLetter P x₀ (c m)) y)) = W.mutualInfo P := by
  rw [column_mean_one P m (fun x => ∑ y : β,
    W.trans (supportedLetter P x₀ x) y * logIncrement W P (supportedLetter P x₀ x) y)]
  simp_rw [supportedLetter_weighted P x₀ _ (fun x => ∑ y : β,
    W.trans x y * logIncrement W P x y), Finset.mul_sum, ← mul_assoc]
  exact expected_logIncrement W P

/-- Independently sampled false and true letters are averaged against the same output law. -/
theorem mean_false_ratio_le (W : DMC α β) (P : ProbDist α) (x₀ : α) (m j : ι) (h : m ≠ j) :
    (∑ c : ι → α, (columnLaw ι P).pmf c *
      (∑ y : β, W.trans (supportedLetter P x₀ (c m)) y *
        (W.trans (supportedLetter P x₀ (c j)) y / (outputLaw W P).pmf y))) ≤ 1 := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have houtput (y : β) :
      (∑ x : α, P.pmf x * W.trans (supportedLetter P x₀ x) y) = (outputLaw W P).pmf y := by
    rw [outputLaw_pmf]
    simp_rw [supportedLetter_weighted P x₀ _ (fun x => W.trans x y)]
  calc
    _ = ∑ y : β, (outputLaw W P).pmf y *
        ((outputLaw W P).pmf y / (outputLaw W P).pmf y) := by
      apply Finset.sum_congr rfl
      intro y _
      have hdiv : (∑ x : α, P.pmf x *
          (W.trans (supportedLetter P x₀ x) y / (outputLaw W P).pmf y)) =
          (outputLaw W P).pmf y / (outputLaw W P).pmf y := by
        simp_rw [← mul_div_assoc]
        rw [← Finset.sum_div, houtput]
      rw [column_mean_two P m j h (fun x => W.trans (supportedLetter P x₀ x) y)
        (fun x => W.trans (supportedLetter P x₀ x) y / (outputLaw W P).pmf y), houtput, hdiv]
    _ ≤ 1 := le_of_eq (by
      have hcancel (y : β) : (outputLaw W P).pmf y *
          ((outputLaw W P).pmf y / (outputLaw W P).pmf y) = (outputLaw W P).pmf y := by
        by_cases hy : (outputLaw W P).pmf y = 0 <;> simp [hy]
      simp_rw [hcancel]
      exact (outputLaw W P).sum_one)

end ZeroErrorFeedbackProof

namespace ZeroErrorFeedbackProof


structure Machine (α β σ ι : Type*) where
  input : σ → ι → α
  step : σ → β → σ
  done : σ → Bool

/-- Number of channel uses in the first `n` steps, in expectation for a fixed message. -/
noncomputable def truncCost {α β σ ι : Type*} [Fintype α] [Fintype β]
    (W : DMC α β) (A : Machine α β σ ι) (m : ι) : ℕ → σ → ℝ
  | 0, _ => 0
  | n + 1, s =>
    if A.done s then 0 else 1 + ∑ y : β, W.trans (A.input s m) y *
      truncCost W A m n (A.step s y)

section Paths

variable {α β σ ι : Type*}

/-- The state is a causal function of the observed prefix. -/
def Machine.run (A : Machine α β σ ι) : (t : ℕ) → σ → (Fin t → β) → σ
  | 0, s, _ => s
  | t + 1, s, y => A.run t (A.step s (y 0)) (Fin.tail y)

variable {M : ℕ}

def Machine.encoder (A : Machine α β σ (Fin M)) (s : σ)
    (t : ℕ) (m : Fin M) (y : Fin t → β) : α :=
  A.input (A.run t s y) m

def Machine.stop (A : Machine α β σ (Fin M)) (s : σ)
    (t : ℕ) (y : Fin t → β) : Bool :=
  A.done (A.run t s y)

def Machine.decoder (A : Machine α β σ (Fin M)) (s : σ) (read : σ → Fin M)
    (t : ℕ) (y : Fin t → β) : Fin M :=
  read (A.run t s y)

private theorem isStopPath_zero (A : Machine α β σ (Fin M)) (s : σ)
    (y : Fin 0 → β) : IsStopPath (A.stop s) 0 y ↔ A.done s = true := by
  simp [IsStopPath, Machine.stop, Machine.run]

private theorem isStopPath_succ (A : Machine α β σ (Fin M)) (s : σ)
    (t : ℕ) (y : Fin (t + 1) → β) :
    IsStopPath (A.stop s) (t + 1) y ↔
      A.done s = false ∧ IsStopPath (A.stop (A.step s (y 0))) t (Fin.tail y) := by
  unfold IsStopPath
  constructor
  · rintro ⟨hfinal, hearly⟩
    exact ⟨hearly 0, hfinal, fun i => hearly i.succ⟩
  · rintro ⟨hinit, hfinal, hearly⟩
    refine ⟨hfinal, fun i => ?_⟩
    refine Fin.cases ?_ (fun j => ?_) i
    · exact hinit
    · exact hearly j

variable [Fintype α] [Fintype β]

private theorem pathProb_zero (W : DMC α β) (A : Machine α β σ (Fin M))
    (s : σ) (m : Fin M) (y : Fin 0 → β) :
    pathProb W (A.encoder s) m 0 y = 1 := by
  simp [pathProb]

private theorem pathProb_succ (W : DMC α β) (A : Machine α β σ (Fin M))
    (s : σ) (m : Fin M) (t : ℕ) (y : Fin (t + 1) → β) :
    pathProb W (A.encoder s) m (t + 1) y =
      W.trans (A.input s m) (y 0) *
        pathProb W (A.encoder (A.step s (y 0))) m t (Fin.tail y) := by
  rw [pathProb, Fin.prod_univ_succ, pathProb]
  congr 1

private theorem run_invariant (W : DMC α β) (A : Machine α β σ (Fin M))
    (I : Fin M → σ → Prop)
    (hstep : ∀ m s y, I m s → 0 < W.trans (A.input s m) y → I m (A.step s y))
    (m : Fin M) (t : ℕ) (s : σ) (y : Fin t → β)
    (hi : I m s) (hp : 0 < pathProb W (A.encoder s) m t y) :
    I m (A.run t s y) := by
  induction t generalizing s with
  | zero => exact hi
  | succ t ih =>
    rw [pathProb_succ] at hp
    rcases (mul_pos_iff.mp hp).resolve_right
      (fun hn => (not_lt_of_ge (W.nonneg _ _)) hn.1) with ⟨htrans, htail⟩
    exact ih _ _ (hstep _ _ _ hi htrans) htail

/-- Probability of a first stop after exactly the indicated number of channel uses. -/
private noncomputable def stopMass (W : DMC α β) (A : Machine α β σ ι) (m : ι) :
    ℕ → σ → ℝ
  | 0, s => if A.done s then 1 else 0
  | n + 1, s =>
    if A.done s then 0 else
      ∑ y : β, W.trans (A.input s m) y * stopMass W A m n (A.step s y)

open Classical in
private theorem stopMass_eq (W : DMC α β) (A : Machine α β σ (Fin M))
    (m : Fin M) (t : ℕ) (s : σ) :
    stopMass W A m t s = ∑ y : Fin t → β,
      if IsStopPath (A.stop s) t y then pathProb W (A.encoder s) m t y else 0 := by
  induction t generalizing s with
  | zero =>
    simp [stopMass, isStopPath_zero, pathProb_zero]
  | succ t ih =>
    let e := Fin.consEquiv (n := t) (fun _ => β)
    rw [← e.sum_comp, Fintype.sum_prod_type]
    simp only [e, Fin.consEquiv, Equiv.coe_fn_mk, isStopPath_succ, pathProb_succ, Fin.cons_zero,
      Fin.tail_cons, stopMass]
    cases hd : A.done s with
    | true => simp
    | false =>
      simp only [true_and]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [ih, Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      split <;> simp_all

end Paths

section Costs

variable {α β σ ι : Type*} [Fintype α] [Fintype β]

/-- Probability of still awaiting the stop after the indicated number of uses. -/
private noncomputable def survival (W : DMC α β) (A : Machine α β σ ι) (m : ι) :
    ℕ → σ → ℝ
  | 0, s => if A.done s then 0 else 1
  | n + 1, s =>
    if A.done s then 0 else
      ∑ y : β, W.trans (A.input s m) y * survival W A m n (A.step s y)

private theorem survival_nonneg (W : DMC α β) (A : Machine α β σ ι)
    (m : ι) (n : ℕ) (s : σ) : 0 ≤ survival W A m n s := by
  induction n generalizing s with
  | zero => simp only [survival]; split <;> norm_num
  | succ n ih =>
    simp only [survival]
    split
    · exact le_rfl
    · exact Finset.sum_nonneg fun y _ => mul_nonneg (W.nonneg _ _) (ih _)

theorem truncCost_nonneg (W : DMC α β) (A : Machine α β σ ι)
    (m : ι) (n : ℕ) (s : σ) : 0 ≤ truncCost W A m n s := by
  induction n generalizing s with
  | zero => exact le_rfl
  | succ n ih =>
    simp only [truncCost]
    split
    · exact le_rfl
    · exact add_nonneg zero_le_one
        (Finset.sum_nonneg fun y _ => mul_nonneg (W.nonneg _ _) (ih _))

private theorem truncCost_succ_eq_add_survival (W : DMC α β) (A : Machine α β σ ι)
    (m : ι) (n : ℕ) (s : σ) :
    truncCost W A m (n + 1) s = truncCost W A m n s + survival W A m n s := by
  induction n generalizing s with
  | zero => cases h : A.done s <;> simp [truncCost, survival, h]
  | succ n ih =>
    cases h : A.done s with
    | true => simp [truncCost, survival, h]
    | false =>
      have hcost (k : ℕ) : truncCost W A m (k + 1) s =
          1 + ∑ y : β, W.trans (A.input s m) y * truncCost W A m k (A.step s y) := by
        simp only [truncCost, h, Bool.false_eq_true, ite_false]
      have hsurv : survival W A m (n + 1) s =
          ∑ y : β, W.trans (A.input s m) y * survival W A m n (A.step s y) := by
        simp only [survival, h, Bool.false_eq_true, ite_false]
      rw [hcost (n + 1), hcost n, hsurv]
      simp_rw [ih, mul_add, Finset.sum_add_distrib]
      ring

theorem truncCost_mono (W : DMC α β) (A : Machine α β σ ι)
    (m : ι) (s : σ) : Monotone (fun n => truncCost W A m n s) :=
  monotone_nat_of_le_succ fun n => by
    rw [truncCost_succ_eq_add_survival]
    exact le_add_of_nonneg_right (survival_nonneg W A m n s)

private theorem truncCost_eq_sum_survival (W : DMC α β) (A : Machine α β σ ι)
    (m : ι) (n : ℕ) (s : σ) :
    truncCost W A m n s = ∑ k ∈ Finset.range n, survival W A m k s := by
  induction n with
  | zero => simp [truncCost]
  | succ n ih => rw [truncCost_succ_eq_add_survival, Finset.sum_range_succ, ih]

private theorem stopMass_nonneg (W : DMC α β) (A : Machine α β σ ι)
    (m : ι) (n : ℕ) (s : σ) : 0 ≤ stopMass W A m n s := by
  induction n generalizing s with
  | zero => simp only [stopMass]; split <;> norm_num
  | succ n ih =>
    simp only [stopMass]
    split
    · exact le_rfl
    · exact Finset.sum_nonneg fun y _ => mul_nonneg (W.nonneg _ _) (ih _)

private theorem stopMass_zero_eq_sub (W : DMC α β) (A : Machine α β σ ι)
    (m : ι) (s : σ) : stopMass W A m 0 s = 1 - survival W A m 0 s := by
  cases h : A.done s <;> simp [stopMass, survival, h]

private theorem stopMass_succ_eq_sub (W : DMC α β) (A : Machine α β σ ι)
    (m : ι) (n : ℕ) (s : σ) :
    stopMass W A m (n + 1) s = survival W A m n s - survival W A m (n + 1) s := by
  induction n generalizing s with
  | zero =>
    cases h : A.done s with
    | true => simp [stopMass, survival, h]
    | false =>
      rw [stopMass, survival, survival]
      simp only [h, Bool.false_eq_true, ite_false]
      simp_rw [stopMass_zero_eq_sub, mul_sub, mul_one, Finset.sum_sub_distrib, W.sum_one]
  | succ n ih =>
    cases h : A.done s with
    | true => simp [stopMass, survival, h]
    | false =>
      have hsurv (k : ℕ) : survival W A m (k + 1) s =
          ∑ y : β, W.trans (A.input s m) y * survival W A m k (A.step s y) := by
        simp only [survival, h, Bool.false_eq_true, ite_false]
      rw [hsurv n, hsurv (n + 1), stopMass]
      simp only [h, Bool.false_eq_true, ite_false]
      simp_rw [ih, mul_sub, Finset.sum_sub_distrib]

private theorem sum_stopMass (W : DMC α β) (A : Machine α β σ ι)
    (m : ι) (n : ℕ) (s : σ) :
    (∑ k ∈ Finset.range (n + 1), stopMass W A m k s) = 1 - survival W A m n s := by
  induction n with
  | zero => simpa using stopMass_zero_eq_sub W A m s
  | succ n ih => rw [Finset.sum_range_succ, ih, stopMass_succ_eq_sub]; ring

private theorem truncCost_eq_weighted (W : DMC α β) (A : Machine α β σ ι)
    (m : ι) (n : ℕ) (s : σ) :
    truncCost W A m n s =
      (∑ k ∈ Finset.range (n + 1), (k : ℝ) * stopMass W A m k s) +
        (n : ℝ) * survival W A m n s := by
  induction n with
  | zero => simp [truncCost]
  | succ n ih =>
    rw [truncCost_succ_eq_add_survival, ih,
      Finset.sum_range_succ _ (n + 1), stopMass_succ_eq_sub]
    push_cast
    ring

private theorem weighted_le_cost (W : DMC α β) (A : Machine α β σ ι)
    (m : ι) (n : ℕ) (s : σ) :
    (∑ k ∈ Finset.range n, (k : ℝ) * stopMass W A m k s) ≤ truncCost W A m n s := by
  rw [truncCost_eq_weighted, Finset.sum_range_succ]
  have hs := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (survival_nonneg W A m n s)
  have hm := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (stopMass_nonneg W A m n s)
  linarith

private theorem summable_stopMass (W : DMC α β) (A : Machine α β σ ι) (m : ι) (s : σ) :
    Summable (fun n => stopMass W A m n s) := by
  refine summable_of_sum_range_le (fun n => stopMass_nonneg W A m n s) (c := 1) ?_
  intro n
  cases n with
  | zero => simp
  | succ n => rw [sum_stopMass]; exact sub_le_self _ (survival_nonneg W A m n s)

private theorem tsum_stopMass (W : DMC α β) (A : Machine α β σ ι)
    (m : ι) (s : σ) {K : ℝ} (h : ∀ n, truncCost W A m n s ≤ K) :
    ∑' n, stopMass W A m n s = 1 := by
  have hsurv : Summable (fun n => survival W A m n s) := by
    refine summable_of_sum_range_le (fun n => survival_nonneg W A m n s) (c := K) ?_
    intro n
    rw [← truncCost_eq_sum_survival]
    exact h n
  have hleft := (summable_stopMass W A m s).hasSum.tendsto_sum_nat.comp
    (Filter.tendsto_add_atTop_nat 1)
  have hright : Filter.Tendsto
      (fun n => (∑ k ∈ Finset.range (n + 1), stopMass W A m k s))
      Filter.atTop (nhds 1) := by
    simp_rw [sum_stopMass]
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hsurv.tendsto_atTop_zero
  exact tendsto_nhds_unique hleft hright

end Costs

/-- A uniform bound on truncated costs gives the catalogue's stopping-time guarantee. -/
theorem Machine.achieves {α β σ : Type*} [Fintype α] [Fintype β] {M : ℕ}
    (W : DMC α β) (A : Machine α β σ (Fin M)) (s : σ) (read : σ → Fin M)
    (I : Fin M → σ → Prop) (hinit : ∀ m, I m s)
    (hstep : ∀ m s y, I m s → 0 < W.trans (A.input s m) y → I m (A.step s y))
    (hread : ∀ m s, I m s → A.done s = true → read s = m)
    (hM : 0 < M) {K : ℝ}
    (hbound : ∀ n, ((1 : ℝ) / (M : ℝ)) * ∑ m, truncCost W A m n s ≤ K) :
    ∃ (enc : ∀ t : ℕ, Fin M → (Fin t → β) → α)
      (stop : ∀ t : ℕ, (Fin t → β) → Bool)
      (dec : ∀ t : ℕ, (Fin t → β) → Fin M),
      IsZeroErrorVLFCode W M enc stop dec ∧ expectedStopTime W M enc stop ≤ K := by
  classical
  have hMreal : 0 < (M : ℝ) := by exact_mod_cast hM
  have htotal n : ∑ m, truncCost W A m n s ≤ K * (M : ℝ) := by
    apply (div_le_iff₀ hMreal).mp
    simpa [div_eq_mul_inv, mul_comm] using hbound n
  have hper m n : truncCost W A m n s ≤ K * (M : ℝ) :=
    (Finset.single_le_sum (fun q _ => truncCost_nonneg W A q n s)
      (Finset.mem_univ m)).trans (htotal n)
  let f (m : Fin M) (t : ℕ) : ℝ := (t : ℝ) * stopMass W A m t s
  have hf m n : 0 ≤ f m n := mul_nonneg (Nat.cast_nonneg _) (stopMass_nonneg W A m n s)
  have hfin m : Summable (f m) :=
    summable_of_sum_range_le (hf m) (fun n => (weighted_le_cost W A m n s).trans (hper m n))
  have hsum : (∑' n, ∑ m, f m n) ≤ K * (M : ℝ) := by
    apply Real.tsum_le_of_sum_range_le (fun n => Finset.sum_nonneg fun m _ => hf m n)
    intro n
    rw [Finset.sum_comm]
    exact (Finset.sum_le_sum fun m _ => weighted_le_cost W A m n s).trans (htotal n)
  have hswap : (∑' n, ∑ m, f m n) = ∑ m, ∑' n, f m n :=
    Summable.tsum_finsetSum (fun m _ => hfin m)
  refine ⟨A.encoder s, A.stop s, A.decoder s read, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro m
    simp_rw [← stopMass_eq]
    exact summable_stopMass W A m s
  · intro m
    simp_rw [← stopMass_eq]
    exact tsum_stopMass W A m s (hper m)
  · intro m
    simp_rw [← stopMass_eq]
    exact hfin m
  · intro m t y hstop hprob
    exact hread m _ (run_invariant W A I hstep m t s y (hinit m) hprob) hstop.1
  · simp only [expectedStopTime, ← stopMass_eq]
    change ((1 : ℝ) / (M : ℝ)) * (∑ m, ∑' n, f m n) ≤ K
    rw [← hswap, div_mul_eq_mul_div, one_mul]
    exact (div_le_iff₀ hMreal).mpr hsum

end ZeroErrorFeedbackProof

namespace ZeroErrorFeedbackProof

/-- A strategy that draws one fresh code column in designated states only. -/
structure ColumnMachine (α β σ ι V : Type*) where
  useColumn : σ → Bool
  input : Option V → σ → ι → α
  step : Option V → σ → β → σ
  done : σ → Bool

namespace ColumnMachine

variable {α β σ ι V : Type*} (A : ColumnMachine α β σ ι V)

/-- Realize the strategy as a deterministic machine once its code columns are fixed. -/
def fixed (c : ℕ → V) : Machine α β (ℕ × σ) ι where
  input z m := A.input (if A.useColumn z.2 then some (c z.1) else none) z.2 m
  step z y :=
    if A.useColumn z.2 then (z.1 + 1, A.step (some (c z.1)) z.2 y)
    else (z.1, A.step none z.2 y)
  done z := A.done z.2

@[simp] theorem fixed_done (c : ℕ → V) (i : ℕ) (s : σ) :
    (A.fixed c).done (i, s) = A.done s := rfl

theorem fixed_input_data (c : ℕ → V) (i : ℕ) (s : σ) (m : ι)
    (h : A.useColumn s = true) : (A.fixed c).input (i, s) m = A.input (some (c i)) s m := by
  simp [fixed, h]

theorem fixed_input_control (c : ℕ → V) (i : ℕ) (s : σ) (m : ι)
    (h : A.useColumn s ≠ true) : (A.fixed c).input (i, s) m = A.input none s m := by
  simp [fixed, h]

theorem fixed_step_data (c : ℕ → V) (i : ℕ) (s : σ) (y : β)
    (h : A.useColumn s = true) :
    (A.fixed c).step (i, s) y = (i + 1, A.step (some (c i)) s y) := by
  simp [fixed, h]

theorem fixed_step_control (c : ℕ → V) (i : ℕ) (s : σ) (y : β)
    (h : A.useColumn s ≠ true) : (A.fixed c).step (i, s) y = (i, A.step none s y) := by
  simp [fixed, h]

variable [Fintype α] [Fintype β] [Fintype V]
variable (W : DMC α β) (P : ProbDist V)

/-- Expectation after one use, including a fresh independent column at a data use. -/
noncomputable def nextMean (m : ι) (s : σ) (f : σ → ℝ) : ℝ :=
  if A.useColumn s then
    ∑ v : V, P.pmf v *
      ∑ y : β, W.trans (A.input (some v) s m) y * f (A.step (some v) s y)
  else
    ∑ y : β, W.trans (A.input none s m) y * f (A.step none s y)

/-- Expected bounded lifetime when the code columns are independently distributed as `P`. -/
noncomputable def meanCost (m : ι) : ℕ → σ → ℝ
  | 0, _ => 0
  | n + 1, s => if A.done s then 0 else 1 + A.nextMean W P m s (meanCost m n)

private theorem sum_weighted_le {T : Type*} [Fintype T] (w f g : T → ℝ)
    (hw : ∀ t, 0 ≤ w t) (hfg : ∀ t, 0 < w t → f t ≤ g t) :
    (∑ t, w t * f t) ≤ ∑ t, w t * g t := by
  refine Finset.sum_le_sum fun t _ => ?_
  by_cases ht : 0 < w t
  · exact mul_le_mul_of_nonneg_left (hfg t ht) (hw t)
  · have hz : w t = 0 := le_antisymm (le_of_not_gt ht) (hw t)
    simp [hz]

/-- A nonnegative potential with expected decrease at least one bounds the
mean bounded lifetime on the invariant states. -/
theorem meanCost_le_potential (m : ι) (potential : σ → ℝ) (invariant : σ → Prop)
    (h0 : ∀ s, invariant s → 0 ≤ potential s)
    (hdata : ∀ s, invariant s → A.done s ≠ true → A.useColumn s = true →
      ∀ v y, 0 < P.pmf v → 0 < W.trans (A.input (some v) s m) y →
        invariant (A.step (some v) s y))
    (hcontrol : ∀ s, invariant s → A.done s ≠ true → A.useColumn s ≠ true →
      ∀ y, 0 < W.trans (A.input none s m) y → invariant (A.step none s y))
    (hdrift : ∀ s, invariant s → A.done s ≠ true →
      1 + A.nextMean W P m s potential ≤ potential s)
    (n : ℕ) (s : σ) (hs : invariant s) :
    A.meanCost W P m n s ≤ potential s := by
  induction n generalizing s with
  | zero => exact h0 s hs
  | succ n ih =>
    by_cases hd : A.done s = true
    · rw [meanCost, if_pos hd]
      exact h0 s hs
    rw [meanCost, if_neg hd]
    refine le_trans (add_le_add (le_refl (1 : ℝ)) ?_) (hdrift s hs hd)
    by_cases hu : A.useColumn s = true
    · simp only [nextMean, if_pos hu]
      refine sum_weighted_le _ _ _ P.nonneg fun v hv => ?_
      exact sum_weighted_le _ _ _ (W.nonneg _) fun y hy =>
        ih _ (hdata s hs hd hu v y hv hy)
    · simp only [nextMean, if_neg hu]
      exact sum_weighted_le _ _ _ (W.nonneg _) fun y hy =>
        ih _ (hcontrol s hs hd hu y hy)

omit [Fintype V] in
private theorem cost_agree (m : ι) (n : ℕ) (i j : ℕ) (s : σ)
    (c d : ℕ → V) (h : ∀ k < n, c (i + k) = d (j + k)) :
    truncCost W (A.fixed c) m n (i, s) = truncCost W (A.fixed d) m n (j, s) := by
  induction n generalizing i j s with
  | zero => simp [truncCost]
  | succ n ih =>
    have h0 : c i = d j := by simpa using h 0 (Nat.zero_lt_succ n)
    by_cases hd : A.done s = true
    · simp [truncCost, fixed, hd]
    by_cases hu : A.useColumn s = true
    · simp only [truncCost, fixed_done, if_neg hd,
        A.fixed_input_data _ _ _ _ hu, A.fixed_step_data _ _ _ _ hu, h0]
      apply congrArg (fun z : ℝ => 1 + z)
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [ih (i + 1) (j + 1) _ (fun k hk => by
        simpa only [Nat.add_assoc, Nat.add_comm 1 k] using h (k + 1) (by omega))]
    · simp only [truncCost, fixed_done, if_neg hd,
        A.fixed_input_control _ _ _ _ hu, A.fixed_step_control _ _ _ _ hu]
      apply congrArg (fun z : ℝ => 1 + z)
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [ih i j _ (fun k hk => h k (by omega))]

private def extendCode (fallback : V) {L : ℕ} (c : Fin L → V) (i : ℕ) : V :=
  if h : i < L then c ⟨i, h⟩ else fallback

omit [Fintype V] in
private theorem extendCode_zero (fallback v : V) {L : ℕ} (c : Fin L → V) :
    extendCode fallback (Fin.cons v c) 0 = v := by
  simp [extendCode]

omit [Fintype V] in
private theorem extendCode_succ (fallback v : V) {L : ℕ} (c : Fin L → V) (i : ℕ) :
    extendCode fallback (Fin.cons v c) (i + 1) = extendCode fallback c i := by
  by_cases h : i < L
  · have hs : i + 1 < L + 1 := by omega
    rw [extendCode, dif_pos hs, extendCode, dif_pos h]
    exact Fin.cons_succ (α := fun _ : Fin (L + 1) => V) v c ⟨i, h⟩
  · simp [extendCode, h]

private theorem weight_sum (L : ℕ) : (∑ c : Fin L → V, ∏ i, P.pmf (c i)) = 1 := by
  rw [← Fintype.prod_sum]
  simp [P.sum_one]

private theorem sum_weighted_step {T : Type*} [Fintype T]
    (w : T → ℝ) (a : β → ℝ) (g : β → T → ℝ) (hw : ∑ u, w u = 1) :
    (∑ u, w u * (1 + ∑ y, a y * g y u)) = 1 + ∑ y, a y * ∑ u, w u * g y u := by
  simp_rw [mul_add, mul_one, Finset.sum_add_distrib, hw, Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  simp_rw [mul_left_comm]

/-- Integrating the bounded cost over a long enough independent code prefix gives
the recursively defined cost of drawing a fresh column only at data steps. -/
private theorem average_eq_meanCost (fallback : V) (m : ι) (n L : ℕ) (hn : n ≤ L) (s : σ) :
    (∑ c : Fin L → V, (∏ i, P.pmf (c i)) *
      truncCost W (A.fixed (extendCode fallback c)) m n (0, s)) = A.meanCost W P m n s := by
  classical
  induction n generalizing L s with
  | zero => simp [truncCost, meanCost]
  | succ n ih =>
    by_cases hd : A.done s = true
    · simp [truncCost, meanCost, fixed, hd]
    rw [meanCost, if_neg hd, nextMean]
    by_cases hu : A.useColumn s = true
    · obtain ⟨L, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : L ≠ 0)
      have hn' : n ≤ L := Nat.le_of_succ_le_succ hn
      rw [if_pos hu, ← (Fin.consEquiv (fun _ : Fin (L + 1) => V)).sum_comp,
        Fintype.sum_prod_type]
      simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
        truncCost, fixed_done, if_neg hd, A.fixed_input_data _ _ _ _ hu,
        A.fixed_step_data _ _ _ _ hu, extendCode_zero, zero_add]
      calc
        _ = ∑ v : V, P.pmf v *
            (1 + ∑ y : β, W.trans (A.input (some v) s m) y *
              A.meanCost W P m n (A.step (some v) s y)) := by
          refine Finset.sum_congr rfl fun v _ => ?_
          have htail (c : Fin L → V) (y : β) :
              truncCost W (A.fixed (extendCode fallback (Fin.cons v c))) m n
                  (1, A.step (some v) s y) =
                truncCost W (A.fixed (extendCode fallback c)) m n (0, A.step (some v) s y) := by
            apply A.cost_agree
            intro k _
            simpa only [zero_add, Nat.add_comm 1 k] using extendCode_succ fallback v c k
          calc
            _ = P.pmf v * ∑ c : Fin L → V, (∏ i, P.pmf (c i)) *
                (1 + ∑ y : β, W.trans (A.input (some v) s m) y *
                  truncCost W (A.fixed (extendCode fallback c)) m n (0, A.step (some v) s y)) := by
              rw [Finset.mul_sum]
              simp_rw [mul_assoc, htail]
            _ = _ := by
              rw [sum_weighted_step _ _ _ (weight_sum P L)]
              simp_rw [ih L hn']
        _ = _ := by simp_rw [mul_add, mul_one, Finset.sum_add_distrib, P.sum_one]
    · rw [if_neg hu]
      simp only [truncCost, fixed_done, if_neg hd, A.fixed_input_control _ _ _ _ hu,
        A.fixed_step_control _ _ _ _ hu]
      rw [sum_weighted_step _ _ _ (weight_sum P L)]
      simp_rw [ih L (by omega : n ≤ L)]

omit [Fintype V] in
private theorem continuous_fixed_cost [TopologicalSpace V] [DiscreteTopology V]
    (fallback : V) (m : ι) (n : ℕ) (s : σ) :
    Continuous (fun c : ℕ → V => truncCost W (A.fixed c) m n (0, s)) := by
  have heq : (fun c : ℕ → V => truncCost W (A.fixed c) m n (0, s)) =
      (fun p : Fin n → V => truncCost W (A.fixed (extendCode fallback p)) m n (0, s)) ∘
        (fun (c : ℕ → V) (i : Fin n) => c i) := by
    funext c
    apply A.cost_agree
    intro k hk
    simp [extendCode, hk]
  rw [heq]
  exact continuous_of_discreteTopology.comp (continuous_pi fun i => continuous_apply (i : ℕ))

/-- A uniform horizon bound in the independent-column ensemble yields one fixed
codebook meeting that bound at every horizon simultaneously. -/
theorem exists_fixed_of_meanCost {M : ℕ} (A : ColumnMachine α β σ (Fin M) V)
    (s : σ) (K : ℝ)
    (h : ∀ n, (1 / (M : ℝ)) * ∑ m, A.meanCost W P m n s ≤ K) :
    ∃ c : ℕ → V, ∀ n, (1 / (M : ℝ)) *
      ∑ m, truncCost W (A.fixed c) m n (0, s) ≤ K := by
  classical
  have hV : Nonempty V := by
    by_contra hn
    have : IsEmpty V := not_nonempty_iff.mp hn
    simpa using P.sum_one
  let fallback := Classical.choice hV
  let : TopologicalSpace V := ⊥
  let : DiscreteTopology V := ⟨rfl⟩
  let f (n : ℕ) (c : ℕ → V) : ℝ :=
    (1 / (M : ℝ)) * ∑ m, truncCost W (A.fixed c) m n (0, s)
  let F (n : ℕ) : Set (ℕ → V) := {c | f n c ≤ K}
  have hclosed (n : ℕ) : IsClosed (F n) := by
    apply isClosed_le _ continuous_const
    exact continuous_const.mul (continuous_finsetSum (Finset.univ : Finset (Fin M)) fun m _ =>
      A.continuous_fixed_cost W fallback m n s)
  have hdecr (n : ℕ) : F (n + 1) ⊆ F n := by
    intro c hc
    exact le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ =>
      truncCost_mono W (A.fixed c) m (0, s) (Nat.le_succ n)) (by positivity)) hc
  have hfeasible (n : ℕ) : (F n).Nonempty := by
    let w (c : Fin n → V) := ∏ i, P.pmf (c i)
    have hw : (∑ c, w c) = 1 := weight_sum P n
    have hw0 (c : Fin n → V) : 0 ≤ w c := Finset.prod_nonneg fun i _ => P.nonneg (c i)
    have hf : (∑ c, w c * f n (extendCode fallback c)) =
        (1 / (M : ℝ)) * ∑ m, A.meanCost W P m n s := by
      let g (c : Fin n → V) (m : Fin M) := truncCost W (A.fixed (extendCode fallback c)) m n (0, s)
      calc
        _ = (1 / (M : ℝ)) * ∑ c, ∑ m, w c * g c m := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun c _ => ?_
          dsimp [f]
          rw [← Finset.mul_sum]
          exact mul_left_comm _ _ _
        _ = (1 / (M : ℝ)) * ∑ m, ∑ c, w c * g c m := by rw [Finset.sum_comm]
        _ = _ := by
          apply congrArg (fun r : ℝ => (1 / (M : ℝ)) * r)
          refine Finset.sum_congr rfl fun m _ => ?_
          exact A.average_eq_meanCost W P fallback m n n le_rfl s
    obtain ⟨c, hc⟩ : ∃ c : Fin n → V, f n (extendCode fallback c) ≤ K := by
      by_contra! hn
      have hne : (∑ c, w c) ≠ 0 := by simp [hw]
      obtain ⟨c, hc, hc0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      have hs : (∑ x, w x * K) < ∑ x, w x * f n (extendCode fallback x) :=
        Finset.sum_lt_sum (fun x _ => mul_le_mul_of_nonneg_left (hn x).le (hw0 x))
          ⟨c, hc, mul_lt_mul_of_pos_left (hn c) (lt_of_le_of_ne (hw0 c) (Ne.symm hc0))⟩
      rw [← Finset.sum_mul, hw, one_mul, hf] at hs
      exact not_lt_of_ge (h n) hs
    exact ⟨extendCode fallback c, hc⟩
  obtain ⟨c, hc⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    F hdecr hfeasible (hclosed 0).isCompact hclosed
  refine ⟨c, fun n => ?_⟩
  have hn : c ∈ F n := (Set.mem_iInter.mp hc) n
  exact hn

end ColumnMachine

end ZeroErrorFeedbackProof

namespace ZeroErrorFeedbackProof

noncomputable section

variable {α β : Type*} [Fintype α] [Fintype β]

/-- Parameters used by the same protocol at every message count. -/
structure Scheme (α β : Type*) [Fintype α] [Fintype β] where
  W : DMC α β
  P : ProbDist α
  xPlus : α
  xZero : α
  mark : β
  defaultLetter : α
  p_pos : 0 < W.trans xPlus mark
  p_zero : W.trans xZero mark = 0
  default_pos : 0 < P.pmf defaultLetter
  C_pos : 0 < W.capacity
  optimal : W.mutualInfo P = W.capacity
  B : ℝ
  B_nonneg : 0 ≤ B
  inc_le : ∀ x y, logIncrement W P x y ≤ B

namespace Scheme

abbrev p (G : Scheme α β) : ℝ := G.W.trans G.xPlus G.mark

def reserve (G : Scheme α β) : ℝ := 2 / G.p

variable (G : Scheme α β) {M : ℕ}

theorem p_le_one : G.p ≤ 1 := by
  classical
  calc
    G.p ≤ ∑ y, G.W.trans G.xPlus y :=
      Finset.single_le_sum (fun y _ => G.W.nonneg G.xPlus y) (Finset.mem_univ G.mark)
    _ = 1 := G.W.sum_one G.xPlus

theorem two_le_reserve : 2 ≤ G.reserve := by
  apply (le_div_iff₀ G.p_pos).2
  linarith [G.p_le_one]

theorem p_mul_reserve : G.p * G.reserve = 2 := by
  unfold reserve
  field_simp [ne_of_gt G.p_pos]

/-- The inactive candidates have score zero. A live confirmation freezes all scores. -/
structure State (M : ℕ) where
  score : Fin M → ℝ
  second : Bool
  accepted : Option (Fin M)

def initial (M : ℕ) : State M := ⟨fun _ => 1, false, none⟩

open Classical in
private def eligible (r : Fin M → ℝ) : Finset (Fin M) :=
  Finset.univ.filter (fun j => (M : ℝ) ≤ r j)

open Classical in
/-- Pick the first untested threshold crossing in the public order. During a
confirmation this uses the unchanged scores, so the candidate remains fixed. -/
def pick (r : Fin M → ℝ) : Option (Fin M) :=
  if h : (eligible r).Nonempty then some ((eligible r).min' h) else none

theorem pick_none_lt {r : Fin M → ℝ} (h : pick r = none) (m : Fin M) :
    r m < (M : ℝ) := by
  classical
  unfold pick at h
  split at h
  · contradiction
  · next hne =>
    exact lt_of_not_ge (fun hm => hne ⟨m, by simp [eligible, hm]⟩)

theorem pick_ge {r : Fin M → ℝ} {m : Fin M} (h : pick r = some m) :
    (M : ℝ) ≤ r m := by
  classical
  unfold pick at h
  split at h
  · next he =>
    cases h
    simpa [eligible] using Finset.min'_mem _ he
  · contradiction

def letter (c : Option (Fin M → α)) (m : Fin M) : α :=
  supportedLetter G.P G.defaultLetter ((c.map (fun f => f m)).getD G.defaultLetter)

theorem letter_pos (c : Option (Fin M → α)) (m : Fin M) :
    0 < G.P.pmf (G.letter c m) := by
  unfold letter
  exact supportedLetter_pos G.P _ _ G.default_pos

def ratio (x : α) (y : β) : ℝ := G.W.trans x y / (outputLaw G.W G.P).pmf y

theorem ratio_nonneg (x : α) (y : β) : 0 ≤ G.ratio x y :=
  div_nonneg (G.W.nonneg x y) ((outputLaw G.W G.P).nonneg y)

theorem ratio_pos {x : α} {y : β} (hx : 0 < G.P.pmf x) (hy : 0 < G.W.trans x y) :
    0 < G.ratio x y := div_pos hy (outputLaw_pos G.W G.P hx hy)

def onData (c : Option (Fin M → α)) (s : State M) (y : β) : State M :=
  ⟨fun j => s.score j * G.ratio (G.letter c j) y, false, none⟩

/-- On the first slot the matching message sends the disprover's positive input.
On the second slot the order is reversed. -/
def confirmInput (s : State M) (j m : Fin M) : α :=
  if s.second then (if j = m then G.xZero else G.xPlus)
  else (if j = m then G.xPlus else G.xZero)

open Classical in
def onConfirm (s : State M) (j : Fin M) (y : β) : State M :=
  if y = G.mark then
    if s.second then ⟨Function.update s.score j 0, false, none⟩
    else {s with accepted := some j}
  else {s with second := !s.second}

def protocol : ColumnMachine α β (State M) (Fin M) (Fin M → α) where
  useColumn s := (pick s.score).isNone
  input c s m := match pick s.score with
    | none => G.letter c m
    | some j => G.confirmInput s j m
  step c s y := if s.accepted.isSome then s else
    match pick s.score with
    | none => G.onData c s y
    | some j => G.onConfirm s j y
  done s := s.accepted.isSome

def IsValid (m : Fin M) (s : State M) : Prop :=
  (∀ j, 0 ≤ s.score j) ∧ 0 < s.score m ∧
    log2 (s.score m) ≤ log2 (M : ℝ) + G.B ∧
    ∀ j, s.accepted = some j → j = m

theorem valid_initial (hM : 2 ≤ M) (m : Fin M) : G.IsValid m (initial M) := by
  have hcast : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show 1 ≤ M by omega)
  have hlog : 0 ≤ log2 (M : ℝ) := by
    simpa [log2] using log2_mono_of_pos (by norm_num : (0 : ℝ) < 1) hcast
  refine ⟨fun _ => zero_le_one, zero_lt_one, ?_, ?_⟩
  · change log2 (1 : ℝ) ≤ log2 (M : ℝ) + G.B
    rw [show log2 (1 : ℝ) = 0 by simp [log2]]
    exact add_nonneg hlog G.B_nonneg
  · simp [initial]

theorem data_valid {m : Fin M} {s : State M} (hs : G.IsValid m s)
    (hn : pick s.score = none) (c : Option (Fin M → α)) (y : β)
    (hy : 0 < G.W.trans (G.letter c m) y) : G.IsValid m (G.onData c s y) := by
  have hr := G.ratio_pos (G.letter_pos c m) hy
  refine ⟨fun j => mul_nonneg (hs.1 j) (G.ratio_nonneg _ _), mul_pos hs.2.1 hr, ?_, ?_⟩
  · change log2 (s.score m * G.ratio (G.letter c m) y) ≤ log2 (M : ℝ) + G.B
    rw [log2_mul_of_pos hs.2.1 hr]
    exact add_le_add (log2_mono_of_pos hs.2.1 (pick_none_lt hn m).le) (G.inc_le _ _)
  · simp [onData]

theorem confirm_valid {m j : Fin M} {s : State M} (hs : G.IsValid m s) (y : β)
    (hy : 0 < G.W.trans (G.confirmInput s j m) y) :
    G.IsValid m (G.onConfirm s j y) := by
  classical
  by_cases hy' : y = G.mark
  · subst y
    cases hb : s.second
    · have hj : j = m := by
        by_contra hj
        simp [confirmInput, hb, hj, G.p_zero] at hy
      simp only [onConfirm, hb, Bool.false_eq_true, ite_false]
      refine ⟨hs.1, hs.2.1, hs.2.2.1, ?_⟩
      intro i hi
      exact (Option.some.inj hi).symm.trans hj
    · have hj : m ≠ j := by
        intro hm
        subst j
        simp [confirmInput, hb, G.p_zero] at hy
      have hscore : Function.update s.score j 0 m = s.score m :=
        Function.update_of_ne hj _ _
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro i
        by_cases hi : i = j
        · subst i
          simp [onConfirm, hb]
        · simpa [onConfirm, hb, Function.update_of_ne hi] using hs.1 i
      · simpa [onConfirm, hb, hscore] using hs.2.1
      · simpa [onConfirm, hb, hscore] using hs.2.2.1
      · simp [onConfirm, hb]
  · simpa [onConfirm, hy', IsValid] using hs

theorem valid_step {m : Fin M} {s : State M} (hs : G.IsValid m s)
    (c : Option (Fin M → α)) (y : β) (hy : 0 < G.W.trans (G.protocol.input c s m) y) :
    G.IsValid m (G.protocol.step c s y) := by
  cases ha : s.accepted with
  | some j => simpa [protocol, ha] using hs
  | none =>
    cases hp : pick s.score with
    | none =>
      simp only [protocol, ha, Option.isSome_none, Bool.false_eq_true, ite_false, hp]
      apply G.data_valid hs hp c y
      simpa [protocol, hp] using hy
    | some j =>
      simp only [protocol, ha, Option.isSome_none, Bool.false_eq_true, ite_false, hp]
      apply G.confirm_valid hs y
      simpa [protocol, hp] using hy

def dataBudget (m : Fin M) (s : State M) : ℝ :=
  (log2 (M : ℝ) + G.B - log2 (s.score m)) / G.W.capacity

def falseBudget (m : Fin M) (s : State M) : ℝ :=
  G.reserve / (M : ℝ) * ∑ j ∈ Finset.univ.erase m, s.score j

def base (m : Fin M) (s : State M) : ℝ :=
  G.dataBudget m s + G.reserve + G.falseBudget m s

def correction (m : Fin M) (s : State M) : ℝ :=
  if s.second then
    match pick s.score with
    | none => 0
    | some j => if j = m then 1 else -1
  else 0

def potential (m : Fin M) (s : State M) : ℝ :=
  if s.accepted.isSome then 0 else G.base m s + correction m s

theorem reserve_le_base {m : Fin M} {s : State M} (hs : G.IsValid m s) :
    G.reserve ≤ G.base m s := by
  have hb : 0 ≤ G.dataBudget m s := div_nonneg (sub_nonneg.mpr hs.2.2.1) G.C_pos.le
  have hf : 0 ≤ G.falseBudget m s := by
    apply mul_nonneg
    · exact div_nonneg (by linarith [G.two_le_reserve]) (Nat.cast_nonneg _)
    · exact Finset.sum_nonneg (fun j _ => hs.1 j)
  unfold base
  linarith

theorem correction_ge_neg_one (m : Fin M) (s : State M) : -1 ≤ correction m s := by
  unfold correction
  split
  · split
    · norm_num
    · split <;> norm_num
  · norm_num

theorem potential_nonneg {m : Fin M} {s : State M} (hs : G.IsValid m s) :
    0 ≤ G.potential m s := by
  unfold potential
  split
  · exact le_rfl
  · linarith [G.reserve_le_base hs, G.two_le_reserve, correction_ge_neg_one m s]

theorem initial_potential_le {M : ℕ} (hM : 2 ≤ M) (m : Fin M) :
    G.potential m (initial M) ≤ log2 (M : ℝ) / G.W.capacity +
      (G.B / G.W.capacity + 4 / G.p) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hcard : ((Finset.univ.erase m).card : ℝ) ≤ (M : ℝ) := by
    exact_mod_cast (show (Finset.univ.erase m).card ≤ M by simp)
  have hf : G.reserve / (M : ℝ) * ((Finset.univ.erase m).card : ℝ) ≤ G.reserve := by
    calc
      _ ≤ G.reserve / (M : ℝ) * (M : ℝ) :=
        mul_le_mul_of_nonneg_left hcard (div_nonneg (by linarith [G.two_le_reserve]) hMpos.le)
      _ = G.reserve := div_mul_cancel₀ _ hMpos.ne'
  have hlog : log2 (1 : ℝ) = 0 := by simp [log2]
  have hreserve : G.reserve + G.reserve = 4 / G.p := by
    unfold reserve
    ring
  simp only [potential, initial, Option.isSome_none, Bool.false_eq_true, ite_false,
    correction, add_zero, base, dataBudget, hlog, sub_zero, add_div, falseBudget,
    Finset.sum_const, nsmul_eq_mul, mul_one]
  linarith

end Scheme

end

end ZeroErrorFeedbackProof

namespace ZeroErrorFeedbackProof.Scheme

noncomputable section

variable {α β : Type*} [Fintype α] [Fintype β] (G : Scheme α β)
variable {M : ℕ} {m j : Fin M} {s : State M}

private theorem sum_mark (x : α) (f : β → ℝ) (b : ℝ)
    (h : ∀ y, y ≠ G.mark → f y = b) :
    (∑ y, G.W.trans x y * f y) =
      G.W.trans x G.mark * f G.mark + (1 - G.W.trans x G.mark) * b := by
  classical
  have hrest : (∑ y ∈ Finset.univ.erase G.mark, G.W.trans x y) =
      1 - G.W.trans x G.mark := by
    have hsum := Finset.add_sum_erase Finset.univ (G.W.trans x) (Finset.mem_univ G.mark)
    rw [G.W.sum_one] at hsum
    linarith
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ G.mark)]
  congr 1
  rw [← hrest, Finset.sum_mul]
  refine Finset.sum_congr rfl fun y hy => ?_
  rw [h y (Finset.ne_of_mem_erase hy)]

private theorem reject_potential
    (hj : j ≠ m) (hp : pick s.score = some j)
    (hb : s.second = true) :
    G.potential m (G.onConfirm s j G.mark) ≤ G.base m s - G.reserve := by
  classical
  have hM : (0 : ℝ) < (M : ℝ) := by
    exact_mod_cast (show 0 < M from Nat.zero_lt_of_lt j.isLt)
  let other := Finset.univ.erase m
  have hjmem : j ∈ other := Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩
  have hupd : (∑ i ∈ other, Function.update s.score j 0 i) =
      ∑ i ∈ other.erase j, s.score i := by
    rw [← Finset.add_sum_erase other _ hjmem, Function.update_self, zero_add]
    refine Finset.sum_congr rfl fun i hi => ?_
    exact Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _
  have hremove : (∑ i ∈ other, s.score i) =
      s.score j + ∑ i ∈ other.erase j, s.score i :=
    (Finset.add_sum_erase other _ hjmem).symm
  have hcharge : G.reserve ≤ G.reserve / (M : ℝ) * s.score j := by
    calc
      G.reserve = G.reserve / (M : ℝ) * (M : ℝ) :=
        (div_mul_cancel₀ _ hM.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (pick_ge hp)
        (div_nonneg (by linarith [G.two_le_reserve]) hM.le)
  have htrue : Function.update s.score j 0 m = s.score m :=
    Function.update_of_ne (Ne.symm hj) _ _
  have hstate : G.onConfirm s j G.mark = ⟨Function.update s.score j 0, false, none⟩ := by
    simp [onConfirm, hb]
  rw [hstate]
  simp only [potential, Option.isSome_none, ite_false, correction, Bool.false_eq_true, add_zero,
    base, dataBudget, htrue, falseBudget]
  change G.dataBudget m s + G.reserve +
      G.reserve / (M : ℝ) * (∑ i ∈ other, Function.update s.score j 0 i) ≤
    G.dataBudget m s + G.reserve + G.reserve / (M : ℝ) * (∑ i ∈ other, s.score i) -
      G.reserve
  rw [hupd, hremove, mul_add]
  linarith

/-- The reserve and parity correction bound the expected remaining confirmation time. -/
theorem confirm_potential_step
    (hs : G.IsValid m s) (ha : s.accepted = none) (hp : pick s.score = some j) :
    1 + ∑ y, G.W.trans (G.confirmInput s j m) y * G.potential m (G.onConfirm s j y) ≤
      G.potential m s := by
  classical
  have hbase : G.reserve ≤ G.base m s := G.reserve_le_base hs
  have hpR : G.p * G.reserve = 2 := G.p_mul_reserve
  have hpBase : 2 ≤ G.p * G.base m s := by
    rw [← hpR]
    exact mul_le_mul_of_nonneg_left hbase G.p_pos.le
  have htrueHit (hb : s.second = false) :
      G.potential m (G.onConfirm s j G.mark) = 0 := by
    simp [onConfirm, hb, potential]
  have hnoHitFalse (hb : s.second = false) (y : β) (hy : y ≠ G.mark) :
      G.potential m (G.onConfirm s j y) = G.base m s + (if j = m then 1 else -1) := by
    simp [onConfirm, hy, potential, ha, base, falseBudget, dataBudget, correction, hb, hp]
  have hnoHitTrue (hb : s.second = true) (y : β) (hy : y ≠ G.mark) :
      G.potential m (G.onConfirm s j y) = G.base m s := by
    simp [onConfirm, hy, potential, ha, base, falseBudget, dataBudget, correction, hb]
  cases hb : s.second
  · rw [G.sum_mark (G.confirmInput s j m) _ _ (hnoHitFalse hb), htrueHit hb]
    by_cases hj : j = m
    · simp [confirmInput, hb, hj, potential, ha, correction]
      change 1 + ((1 - G.p) * (G.base m s + 1)) ≤ G.base m s
      nlinarith [G.p_pos]
    · simp [confirmInput, hb, hj, potential, ha, correction, G.p_zero]
  · rw [G.sum_mark (G.confirmInput s j m) _ _ (hnoHitTrue hb)]
    by_cases hj : j = m
    · simp [confirmInput, hb, hj, potential, ha, correction, hp, G.p_zero]
      linarith
    · have hrejection := G.reject_potential hj hp hb
      have hcurrent : G.potential m s = G.base m s + (-1) := by
        simp [potential, ha, correction, hb, hp, hj]
      have hin : G.confirmInput s j m = G.xPlus := by simp [confirmInput, hb, hj]
      rw [hin, hcurrent]
      change 1 + (G.p * G.potential m (G.onConfirm s j G.mark) +
        (1 - G.p) * G.base m s) ≤ G.base m s + -1
      have hpaid := mul_le_mul_of_nonneg_left hrejection G.p_pos.le
      nlinarith

end

end ZeroErrorFeedbackProof.Scheme

namespace ZeroErrorFeedbackProof.Scheme

noncomputable section

variable {α β : Type*} [Fintype α] [Fintype β] (G : Scheme α β)
variable {M : ℕ} {m : Fin M} {s : State M}

private def dataWeight (m : Fin M) (z : (Fin M → α) × β) : ℝ :=
  (columnLaw (Fin M) G.P).pmf z.1 * G.W.trans (G.letter (some z.1) m) z.2

private theorem dataWeight_sum (m : Fin M) :
    (∑ z : (Fin M → α) × β, G.dataWeight m z) = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [dataWeight, ← Finset.mul_sum, G.W.sum_one, mul_one, (columnLaw (Fin M) G.P).sum_one]

private theorem mean_info (m : Fin M) :
    (∑ z : (Fin M → α) × β, G.dataWeight m z *
      logIncrement G.W G.P (G.letter (some z.1) m) z.2) = G.W.capacity := by
  rw [Fintype.sum_prod_type]
  simp only [dataWeight, mul_assoc, ← Finset.mul_sum]
  exact (mean_log_increment G.W G.P G.defaultLetter m).trans G.optimal

private theorem data_budget_step (hs : G.IsValid m s) :
    (∑ z : (Fin M → α) × β, G.dataWeight m z *
      G.dataBudget m (G.onData (some z.1) s z.2)) = G.dataBudget m s - 1 := by
  classical
  calc
    _ = ∑ z : (Fin M → α) × β,
        (G.dataWeight m z * G.dataBudget m s -
        (G.dataWeight m z * logIncrement G.W G.P (G.letter (some z.1) m) z.2) /
          G.W.capacity) := by
      refine Finset.sum_congr rfl fun z _ => ?_
      by_cases hz : 0 < G.W.trans (G.letter (some z.1) m) z.2
      · have hratio := G.ratio_pos (G.letter_pos (some z.1) m) hz
        simp only [dataBudget, onData, log2_mul_of_pos hs.2.1 hratio]
        change G.dataWeight m z *
            ((log2 (M : ℝ) + G.B -
              (log2 (s.score m) + logIncrement G.W G.P (G.letter (some z.1) m) z.2)) /
              G.W.capacity) = _
        ring
      · have hz0 := le_antisymm (le_of_not_gt hz) (G.W.nonneg (G.letter (some z.1) m) z.2)
        simp [dataWeight, hz0]
    _ = _ := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_div, G.dataWeight_sum,
        G.mean_info, div_self G.C_pos.ne', one_mul]

private theorem mean_false_score (m j : Fin M) (hj : j ≠ m) :
    (∑ z : (Fin M → α) × β, G.dataWeight m z * G.ratio (G.letter (some z.1) j) z.2) ≤ 1 := by
  rw [Fintype.sum_prod_type]
  simp only [dataWeight, mul_assoc, ← Finset.mul_sum]
  exact mean_false_ratio_le G.W G.P G.defaultLetter m j (Ne.symm hj)

private theorem false_budget_step (hs : G.IsValid m s) :
    (∑ z : (Fin M → α) × β, G.dataWeight m z *
      G.falseBudget m (G.onData (some z.1) s z.2)) ≤ G.falseBudget m s := by
  have hcoef : 0 ≤ G.reserve / (M : ℝ) :=
    div_nonneg (by linarith [G.two_le_reserve]) (Nat.cast_nonneg _)
  let scale := G.reserve / (M : ℝ)
  let others := Finset.univ.erase m
  let changeScore (j : Fin M) (z : (Fin M → α) × β) :=
    G.dataWeight m z * G.ratio (G.letter (some z.1) j) z.2
  calc
    _ = ∑ z : (Fin M → α) × β, scale * (∑ j ∈ others, s.score j * changeScore j z) := by
      refine Finset.sum_congr rfl fun z _ => ?_
      change G.dataWeight m z *
        (scale * ∑ j ∈ others, s.score j * G.ratio (G.letter (some z.1) j) z.2) = _
      simp only [changeScore, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    _ = scale * ∑ j ∈ others, s.score j * (∑ z, changeScore j z) := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      congr 1
      simp_rw [Finset.mul_sum]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hcoef
      refine Finset.sum_le_sum fun j hj => ?_
      simpa using mul_le_mul_of_nonneg_left (G.mean_false_score m j (Finset.ne_of_mem_erase hj))
        (hs.1 j)

/-- The true log-score spends one unit of expected time at each data use.
The total false likelihood budget is a supermartingale until a rejection pays
for confirmation. -/
theorem data_potential_step (hs : G.IsValid m s) (ha : s.accepted = none)
    (hp : pick s.score = none) :
    1 + (∑ c : Fin M → α, (columnLaw (Fin M) G.P).pmf c *
      ∑ y : β, G.W.trans (G.letter (some c) m) y *
        G.potential m (G.onData (some c) s y)) ≤ G.potential m s := by
  have hcurrent : G.potential m s = G.base m s := by
    simp [potential, ha, correction, hp]
  have hnext (z : (Fin M → α) × β) :
      G.potential m (G.onData (some z.1) s z.2) = G.base m (G.onData (some z.1) s z.2) := by
    simp [potential, onData, correction]
  rw [hcurrent]
  have hflatten :
      (∑ c : Fin M → α, (columnLaw (Fin M) G.P).pmf c *
        ∑ y : β, G.W.trans (G.letter (some c) m) y *
          G.potential m (G.onData (some c) s y)) =
      ∑ z : (Fin M → α) × β, G.dataWeight m z *
        G.potential m (G.onData (some z.1) s z.2) := by
    rw [Fintype.sum_prod_type]
    simp only [dataWeight, mul_assoc, ← Finset.mul_sum]
  rw [hflatten]
  simp_rw [hnext, base, mul_add, Finset.sum_add_distrib]
  rw [G.data_budget_step hs, ← Finset.sum_mul, G.dataWeight_sum, one_mul]
  linarith [G.false_budget_step hs]

end

end ZeroErrorFeedbackProof.Scheme

namespace ZeroErrorFeedbackProof

noncomputable section

namespace Scheme

variable {α β : Type*} [Fintype α] [Fintype β] (G : Scheme α β)
variable {M : ℕ}

private theorem nextMean_potential {m : Fin M} {s : State M}
    (hs : G.IsValid m s) (hd : G.protocol.done s ≠ true) :
    1 + G.protocol.nextMean G.W (columnLaw (Fin M) G.P) m s (G.potential m) ≤
      G.potential m s := by
  have ha : s.accepted = none := by
    cases h : s.accepted <;> simp_all [protocol]
  cases hp : pick s.score with
  | none =>
    simpa [ColumnMachine.nextMean, protocol, ha, hp] using G.data_potential_step hs ha hp
  | some j =>
    simpa [ColumnMachine.nextMean, protocol, ha, hp] using G.confirm_potential_step hs ha hp

private theorem meanCost_bound (hM : 2 ≤ M) (m : Fin M) (n : ℕ) :
    G.protocol.meanCost G.W (columnLaw (Fin M) G.P) m n (initial M) ≤
      log2 (M : ℝ) / G.W.capacity + (G.B / G.W.capacity + 4 / G.p) := by
  apply le_trans _ (G.initial_potential_le hM m)
  apply G.protocol.meanCost_le_potential G.W (columnLaw (Fin M) G.P) m
    (G.potential m) (G.IsValid m)
  · exact fun _ hs => G.potential_nonneg hs
  · exact fun _ hs _ _ c y _ hy => G.valid_step hs (some c) y hy
  · exact fun _ hs _ _ y hy => G.valid_step hs none y hy
  · exact fun _ hs hd => G.nextMean_potential hs hd
  · exact G.valid_initial hM m

private theorem scheme_achieves (hM : 2 ≤ M) :
    ∃ (enc : ∀ t : ℕ, Fin M → (Fin t → β) → α)
      (stop : ∀ t : ℕ, (Fin t → β) → Bool)
      (dec : ∀ t : ℕ, (Fin t → β) → Fin M),
      OMA.S_itp_zero_error_feedback_variable_length.IsZeroErrorVLFCode G.W M enc stop dec ∧
      OMA.S_itp_zero_error_feedback_variable_length.expectedStopTime G.W M enc stop ≤
        log2 (M : ℝ) / G.W.capacity + (G.B / G.W.capacity + 4 / G.p) := by
  classical
  have hM' : 0 < M := by omega
  have hMreal : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM'
  let K := log2 (M : ℝ) / G.W.capacity + (G.B / G.W.capacity + 4 / G.p)
  let A : ColumnMachine α β (State M) (Fin M) (Fin M → α) := G.protocol
  obtain ⟨c, hc⟩ := A.exists_fixed_of_meanCost G.W (columnLaw (Fin M) G.P) (initial M) K
    (fun n => by
      calc
        _ ≤ (1 / (M : ℝ)) * ∑ _ : Fin M, K :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum (fun m _ => G.meanCost_bound hM m n))
            (by positivity)
        _ = K := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
            div_mul_cancel₀ _ hMreal.ne', one_mul])
  let read : ℕ × State M → Fin M := fun z => z.2.accepted.getD ⟨0, hM'⟩
  let I : Fin M → ℕ × State M → Prop := fun m z => G.IsValid m z.2
  apply Machine.achieves G.W (A.fixed c) (0, initial M) read I
  · exact G.valid_initial hM
  · rintro m ⟨i, s⟩ y hs hy
    change G.IsValid m ((A.fixed c).step (i, s) y).2
    by_cases hu : A.useColumn s = true
    · simpa [ColumnMachine.fixed, hu] using G.valid_step hs (some (c i)) y
        (by simpa [ColumnMachine.fixed, hu] using hy)
    · simpa [ColumnMachine.fixed, hu] using G.valid_step hs none y
        (by simpa [ColumnMachine.fixed, hu] using hy)
  · intro m z hz hd
    cases ha : z.2.accepted with
    | none => simp [A, protocol, ColumnMachine.fixed, ha] at hd
    | some j =>
      simpa [read, ha] using hz.2.2.2 j ha
  · exact hM'
  · exact hc

end Scheme

end

end ZeroErrorFeedbackProof

open ZeroErrorFeedbackProof in
/-- A capacity-achieving likelihood protocol on every finite disprover DMC,
with a channel-dependent constant additive expected-length bound. -/
theorem OMA.solution : type_of% @OMA.S_itp_zero_error_feedback_variable_length.main := by
  intro kX kY _ _ W hC hdisprover
  obtain ⟨xPlus, xZero, mark, hp, hzero⟩ := hdisprover
  let : Nonempty (Fin kX) := ⟨xPlus⟩
  obtain ⟨P, hP⟩ := exists_capacity_achieving W
  obtain ⟨x₀, hx₀⟩ : ∃ x, 0 < P.pmf x := by
    by_contra! h
    have hzero' : ∀ x, P.pmf x = 0 := fun x => le_antisymm (h x) (P.nonneg x)
    have hsum := P.sum_one
    simp [hzero'] at hsum
  obtain ⟨B, hB, hinc⟩ := exists_logIncrement_bound W P
  let G : Scheme (Fin kX) (Fin kY) :=
    ⟨W, P, xPlus, xZero, mark, x₀, hp, hzero, hx₀, hC, hP, B, hB, hinc⟩
  refine ⟨B / W.capacity + 4 / W.trans xPlus mark, ?_⟩
  intro M hM
  exact G.scheme_achieves hM

