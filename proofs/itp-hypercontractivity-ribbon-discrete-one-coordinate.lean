import OMAStatements.S_itp_hypercontractivity_ribbon_discrete_one_coordinate
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open OMA.S_itp_hypercontractivity_ribbon_discrete_one_coordinate

namespace HyperProof

def IsTwoValued {α : Type*} (f : α → ℝ) : Prop :=
  ∃ (a b : ℝ), ∀ (x : α), f x = a ∨ f x = b

/-- Two-valued functional hypercontractivity test for `(p, q)` with `1 < p ≤ q`
    (with dual exponent `q' = q / (q - 1)`). -/
def passesTwoValuedHCTest {X Y : Type*} [Fintype X] [Fintype Y]
    (P : ProbDist (X × Y)) (p q : ℝ) : Prop :=
  let q' := q / (q - 1)
  ∀ (f : X → ℝ) (g : Y → ℝ),
    (∀ (x : X), 0 ≤ f x) → (∀ (y : Y), 0 ≤ g y) →
    IsTwoValued f → IsTwoValued g →
    ∑ xy : X × Y, P.pmf xy * f xy.1 * g xy.2 ≤
      (∑ x : X, P.fst.pmf x * (f x) ^ p) ^ (1 / p) *
      (∑ y : Y, P.snd.pmf y * (g y) ^ q') ^ (1 / q')


end HyperProof

open scoped BigOperators

namespace HyperProof.Convex

private theorem sum_le_convex_of_sum_mem {A : Type*} {s : Finset A}
    {R : ℝ} (hR : 0 ≤ R) (C : ℝ → ℝ) (hC : C 0 = 0)
    (hConv : ConvexOn ℝ (Set.Icc 0 R) C)
    (v : A → ℝ) (hv : ∀ i ∈ s, 0 ≤ v i) (hvr : ∑ i ∈ s, v i ≤ R) :
    ∑ i ∈ s, C (v i) ≤ C (∑ i ∈ s, v i) := by
  let T := ∑ i ∈ s, v i
  have hT : 0 ≤ T := Finset.sum_nonneg hv
  by_cases hzero : T = 0
  · have heq (i : A) (hi : i ∈ s) : v i = 0 := by
      have hle : v i ≤ T := Finset.single_le_sum hv hi
      exact le_antisymm (hzero ▸ hle) (hv i hi)
    change ∑ i ∈ s, C (v i) ≤ C T
    rw [hzero, hC]
    exact Finset.sum_nonpos (fun i hi => by rw [heq i hi, hC])
  · have hTpos : 0 < T := lt_of_le_of_ne hT (Ne.symm hzero)
    have hpt (i : A) (hi : i ∈ s) : C (v i) ≤ (v i / T) * C T := by
      have hratio : v i / T ≤ 1 := (div_le_one hTpos).2 (Finset.single_le_sum hv hi)
      obtain ⟨_, hcv⟩ := hConv
      have h := @hcv T ⟨hT, hvr⟩ 0 ⟨le_rfl, hR⟩
        (v i / T) (1 - v i / T) (div_nonneg (hv i hi) hT)
        (sub_nonneg.mpr hratio) (by ring)
      simpa only [smul_eq_mul, mul_zero, add_zero, hC, div_mul_cancel₀ _ hzero] using h
    calc
      _ ≤ ∑ i ∈ s, (v i / T) * C T := Finset.sum_le_sum hpt
      _ = C T := by rw [← Finset.sum_mul, ← Finset.sum_div, div_self hzero, one_mul]

/-- A one-sided convexity and a single-negative-coordinate benchmark suffice
to bound a separable objective on a zero-sum vector. -/
theorem one_sided_sum_nonpos {m : ℕ} (hm : 2 ≤ m)
    (z : Fin m → ℝ) (hz : ∑ i, z i = 0) (V : ℝ → ℝ) (hV : V 0 = 0)
    {R : ℝ} (hR : 0 ≤ R) (hConv : ConvexOn ℝ (Set.Icc 0 R) (fun t => -V t))
    (hbound : ∀ i, 0 ≤ z i → z i ≤ R)
    (hbench : ∀ i, z i < 0 →
      V (z i) + ((m : ℝ) - 1) * V (-z i / ((m : ℝ) - 1)) ≤ 0) :
    ∑ i, V (z i) ≤ 0 := by
  classical
  by_cases hneg : ∃ j, z j < 0
  · obtain ⟨j, hj⟩ := hneg
    let n : ℝ := (m : ℝ) - 1
    have hn : 0 < n := by
      have hm' : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      dsimp [n]
      linarith
    let s := (Finset.univ : Finset (Fin m)).erase j
    have hcard : (s.card : ℝ) = n := by
      dsimp only [s, n]
      rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin,
        Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
    let u (i : Fin m) := max 0 (z i)
    let v (i : Fin m) := max 0 (-z i)
    let C (t : ℝ) := -V t
    have hC : C 0 = 0 := by simp [C, hV]
    have hu (i : Fin m) : 0 ≤ u i := le_max_left _ _
    have hv (i : Fin m) : 0 ≤ v i := le_max_left _ _
    have hur (i : Fin m) : u i ≤ R := by
      by_cases hi : 0 ≤ z i
      · simpa only [u, max_eq_right hi] using hbound i hi
      · simpa only [u, max_eq_left (le_of_not_ge hi)] using hR
    have huj : u j = 0 := max_eq_left hj.le
    have hs : ∑ i ∈ s, u i = ∑ i, u i := by
      have h := Finset.sum_erase_add (Finset.univ : Finset (Fin m)) u (Finset.mem_univ j)
      simpa only [s, huj, add_zero] using h
    have huv : ∑ i, u i = ∑ i, v i := by
      have hpoint (i : Fin m) : u i - v i = z i := by
        by_cases hi : 0 ≤ z i
        · simp [u, v, max_eq_right hi, max_eq_left (neg_nonpos.mpr hi)]
        · have hi' : z i ≤ 0 := le_of_not_ge hi
          simp [u, v, max_eq_left hi', max_eq_right (neg_nonneg.mpr hi')]
      have h : (∑ i, u i) - (∑ i, v i) = 0 := by
        rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl (fun i _ => hpoint i), hz]
      exact sub_eq_zero.mp h
    let T := (∑ i ∈ s, u i) / n
    have hTr : T ≤ R := by
      apply (div_le_iff₀ hn).2
      calc
        ∑ i ∈ s, u i ≤ ∑ _i ∈ s, R := Finset.sum_le_sum (fun i _ => hur i)
        _ = R * n := by simp [hcard, mul_comm]
    have hT : T = ∑ i, v i / n := by rw [← Finset.sum_div, ← huv, ← hs]
    have hJ : n * C T ≤ ∑ i, C (u i) := by
      have hjensen := hConv.map_sum_le (t := s) (w := fun _ => (1 : ℝ) / n) (p := u)
        (fun _ _ => one_div_nonneg.mpr hn.le)
        (by simp [hcard, hn.ne'])
        (fun i _ => ⟨hu i, hur i⟩)
      change C (∑ i ∈ s, (1 / n) • u i) ≤ ∑ i ∈ s, (1 / n) • C (u i) at hjensen
      simp only [smul_eq_mul, ← Finset.mul_sum] at hjensen
      have heq (x : ℝ) : 1 / n * x = x / n := by ring
      rw [heq, heq, ← show T = (∑ i ∈ s, u i) / n from rfl] at hjensen
      have h := (le_div_iff₀ hn).1 hjensen
      have hsu : ∑ i ∈ s, C (u i) = ∑ i, C (u i) := by
        have h' := Finset.sum_erase_add (Finset.univ : Finset (Fin m))
          (fun i => C (u i)) (Finset.mem_univ j)
        simpa only [s, huj, hC, add_zero] using h'
      rwa [hsu, mul_comm] at h
    have hsuper : (∑ i, C (v i / n)) ≤ C T := by
      rw [hT]
      exact sum_le_convex_of_sum_mem hR C hC hConv _ (fun i _ => div_nonneg (hv i) hn.le)
        (hT ▸ hTr)
    have hb (i : Fin m) : V (z i) ≤ -C (u i) + n * C (v i / n) := by
      by_cases hi : z i < 0
      · have h := hbench i hi
        have hvi : v i = -z i := max_eq_right (neg_nonneg.mpr hi.le)
        have hUi : u i = 0 := max_eq_left hi.le
        rw [hvi, hUi, hC, neg_zero, zero_add]
        change _ ≤ n * (-V (-z i / n))
        linarith
      · have hi' : 0 ≤ z i := le_of_not_gt hi
        have hUi : u i = z i := max_eq_right hi'
        have hvi : v i = 0 := max_eq_left (neg_nonpos.mpr hi')
        rw [hUi, hvi, zero_div, hC, mul_zero, add_zero]
        simp [C]
    calc
      ∑ i, V (z i) ≤ ∑ i, (-C (u i) + n * C (v i / n)) :=
        Finset.sum_le_sum (fun i _ => hb i)
      _ = -(∑ i, C (u i)) + n * (∑ i, C (v i / n)) := by
        rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.mul_sum]
      _ ≤ 0 := by linarith [mul_le_mul_of_nonneg_left hsuper hn.le]
  · have hn (i : Fin m) : 0 ≤ z i := le_of_not_gt (fun hi => hneg ⟨i, hi⟩)
    have heq (i : Fin m) : z i = 0 := by
      have hi : z i ≤ ∑ j, z j := Finset.single_le_sum (fun j _ => hn j) (Finset.mem_univ i)
      exact le_antisymm (hz ▸ hi) (hn i)
    simp [heq, hV]

end HyperProof.Convex

namespace HyperProof

noncomputable def inputGap (p z : ℝ) : ℝ := (1 + z) ^ p - 1 - p * z

noncomputable def outputGap (q ρ z : ℝ) : ℝ := (1 + ρ * z) ^ q - 1 - q * ρ * z

private noncomputable def affineGap (p c t : ℝ) : ℝ := (1 + c * t) ^ p - 1 - p * c * t

private lemma hasDerivAt_affineGap {p c t : ℝ} (hp : 1 ≤ p) :
    HasDerivAt (affineGap p c) (p * c * ((1 + c * t) ^ (p - 1) - 1)) t := by
  have h := ((hasDerivAt_id t).const_mul c).const_add (1 : ℝ)
  have hd := (((h.rpow_const (p := p) (Or.inr hp)).sub (hasDerivAt_const t (1 : ℝ))).sub
    ((hasDerivAt_id t).const_mul (p * c)))
  convert hd using 1 <;> first | rfl | (simp only [id_eq]; ring)

private lemma hasDerivAt_deriv_affineGap {p c t : ℝ} (hp : 1 ≤ p) (ht : 0 < 1 + c * t) :
    HasDerivAt (deriv (affineGap p c)) (p * (p - 1) * c ^ 2 * (1 + c * t) ^ (p - 2)) t := by
  have h := ((hasDerivAt_id t).const_mul c).const_add (1 : ℝ)
  have hd := ((h.rpow_const (p := p - 1) (Or.inl ht.ne')).sub (hasDerivAt_const t (1 : ℝ))).const_mul (p * c)
  have heq : deriv (affineGap p c) = fun s => p * c * ((1 + c * s) ^ (p - 1) - 1) :=
    funext fun _ => (hasDerivAt_affineGap hp).deriv
  rw [heq]
  convert hd using 1 <;> first | rfl | (simp only [id_eq, show p - 1 - 1 = p - 2 by ring]; ring)

private lemma convex_affineGap {p q ρ L R s : ℝ}
    (hp : 1 < p) (hpq : p ≤ q) (hL : q / p ≤ L)
    (hcurv : ρ ^ 2 * (q - 1) ≤ p - 1)
    (ht : ∀ t ∈ Set.Ioo 0 R, 0 < 1 + s * t ∧ 0 < 1 + (ρ * s) * t ∧
      (1 + s * t) ^ (2 - p) * (1 + (ρ * s) * t) ^ (q - 2) ≤ 1) :
    ConvexOn ℝ (Set.Icc 0 R) (fun t => L * affineGap p s t - affineGap q (ρ * s) t) := by
  let G := fun t => L * affineGap p s t - affineGap q (ρ * s) t
  have hq := hp.trans_le hpq
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have hcont (r c : ℝ) (hr : 0 ≤ r) : Continuous (affineGap r c) := by
    unfold affineGap
    have h_aff : Continuous (fun t : ℝ => 1 + c * t) := by fun_prop
    have h_power : Continuous (fun t : ℝ => (1 + c * t) ^ r) :=
      (Real.continuous_rpow_const hr).comp h_aff
    fun_prop
  have hd (t : ℝ) :
      HasDerivAt G (L * deriv (affineGap p s) t - deriv (affineGap q (ρ * s)) t) t := by
    rw [(hasDerivAt_affineGap (c := s) (t := t) hp.le).deriv,
      (hasDerivAt_affineGap (c := ρ * s) (t := t) hq.le).deriv]
    exact ((hasDerivAt_affineGap hp.le).const_mul L).sub (hasDerivAt_affineGap hq.le)
  have hdd (t : ℝ) (hx : 0 < 1 + s * t) (hy : 0 < 1 + (ρ * s) * t) :
      HasDerivAt (deriv G)
        (L * (p * (p - 1) * s ^ 2 * (1 + s * t) ^ (p - 2)) -
          q * (q - 1) * (ρ * s) ^ 2 * (1 + (ρ * s) * t) ^ (q - 2)) t := by
    rw [show deriv G = fun u => L * deriv (affineGap p s) u - deriv (affineGap q (ρ * s)) u
      from funext fun u => (hd u).deriv]
    exact ((hasDerivAt_deriv_affineGap hp.le hx).const_mul L).sub
      (hasDerivAt_deriv_affineGap hq.le hy)
  apply convexOn_of_deriv2_nonneg (convex_Icc _ _)
  · exact (((hcont p s hp0.le).const_mul L).sub (hcont q (ρ * s) hq0.le)).continuousOn
  · intro t _
    exact (hd t).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro t hm
    obtain ⟨hx, hy, _⟩ := ht t hm
    exact (hdd t hx hy).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro t hm
    obtain ⟨hx, hy, hxy⟩ := ht t hm
    change 0 ≤ deriv (deriv G) t
    rw [(hdd t hx hy).deriv]
    have hpow : (1 + (ρ * s) * t) ^ (q - 2) ≤ (1 + s * t) ^ (p - 2) := by
      have hpneg : 2 - p = -(p - 2) := by ring
      rw [hpneg, Real.rpow_neg hx.le, inv_mul_eq_div] at hxy
      exact (div_le_iff₀ (Real.rpow_pos_of_pos hx _)).mp hxy |>.trans_eq (one_mul _)
    have hcoef : q * ((q - 1) * ρ ^ 2) ≤ L * (p * (p - 1)) := by
      have hLp : q ≤ L * p := (div_le_iff₀ hp0).mp hL
      calc
        q * ((q - 1) * ρ ^ 2) ≤ q * (p - 1) := by
          apply mul_le_mul_of_nonneg_left _ hq0.le
          rwa [mul_comm]
        _ ≤ (L * p) * (p - 1) := mul_le_mul_of_nonneg_right hLp (by linarith)
        _ = L * (p * (p - 1)) := by ring
    have hc := mul_le_mul_of_nonneg_right hcoef (sq_nonneg s)
    have hn : 0 ≤ q * (q - 1) * (ρ * s) ^ 2 := by
      exact mul_nonneg (mul_nonneg hq0.le (sub_nonneg.mpr hq.le)) (sq_nonneg _)
    apply sub_nonneg.mpr
    calc
      q * (q - 1) * (ρ * s) ^ 2 * (1 + (ρ * s) * t) ^ (q - 2)
        ≤ q * (q - 1) * (ρ * s) ^ 2 * (1 + s * t) ^ (p - 2) :=
          mul_le_mul_of_nonneg_left hpow hn
      _ = q * ((q - 1) * ρ ^ 2) * s ^ 2 * (1 + s * t) ^ (p - 2) := by ring
      _ ≤ L * (p * (p - 1)) * s ^ 2 * (1 + s * t) ^ (p - 2) :=
        mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg hx.le _)
      _ = L * (p * (p - 1) * s ^ 2 * (1 + s * t) ^ (p - 2)) := by ring

private lemma product_le_one {x y a b : ℝ}
    (hy : 0 < y) (ha : x ^ a ≤ 1) (hb : y ^ b ≤ 1) :
    x ^ a * y ^ b ≤ 1 := by
  calc
    _ ≤ 1 * (y ^ b) := mul_le_mul_of_nonneg_right ha (Real.rpow_nonneg hy.le _)
    _ ≤ 1 := by simpa only [one_mul] using hb

private lemma product_rpow_le_one_log {x y a b : ℝ}
    (hx : 0 < x) (hy : 0 < y) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a * (x - 1) + b * (y - 1) ≤ 0) : x ^ a * y ^ b ≤ 1 := by
  rw [Real.rpow_def_of_pos hx, Real.rpow_def_of_pos hy, ← Real.exp_add, Real.exp_le_one_iff]
  linarith [mul_le_mul_of_nonneg_right (Real.log_le_sub_one_of_pos hx) ha,
    mul_le_mul_of_nonneg_right (Real.log_le_sub_one_of_pos hy) hb]

/-- The centered power defect is convex on at least one side of the mean. -/
theorem one_sided_convex {p q M ρ L : ℝ} (hp : 1 < p) (hpq : p ≤ q) (hM : 1 ≤ M)
    (hl : -1 / M ≤ ρ) (hu : ρ ≤ 1) (hcurv : ρ ^ 2 * (q - 1) ≤ p - 1)
    (hL : q / p ≤ L) (hd : ρ ≤ 0 ∨ p ≤ 2) :
    ConvexOn ℝ (Set.Icc 0 M) (fun t => L * inputGap p t - outputGap q ρ t) ∨
      ConvexOn ℝ (Set.Icc 0 1) (fun t => L * inputGap p (-t) - outputGap q ρ (-t)) := by
  have hM0 : 0 < M := by linarith
  have hpos (t : ℝ) (ht : t ∈ Set.Ioo 0 M) : 0 < 1 + ρ * t := by
    have ht0 := ht.1
    have htM := ht.2
    have hρ : -1 ≤ ρ * M := (div_le_iff₀ hM0).mp hl
    by_cases hρ0 : 0 ≤ ρ
    · nlinarith [mul_nonneg hρ0 ht0.le]
    · nlinarith [mul_pos_of_neg_of_neg (lt_of_not_ge hρ0) (sub_neg.mpr htM)]
  have hneg (t : ℝ) (ht : t ∈ Set.Ioo 0 1) : 0 < 1 + ρ * (-t) := by
    have ht0 := ht.1
    have ht1 := ht.2
    nlinarith [mul_nonneg (sub_nonneg.mpr hu) ht0.le]
  have hplus (hb : ∀ t ∈ Set.Ioo 0 M, (1 + t) ^ (2 - p) * (1 + ρ * t) ^ (q - 2) ≤ 1) :
      ConvexOn ℝ (Set.Icc 0 M) (fun t => L * inputGap p t - outputGap q ρ t) := by
    have h' := convex_affineGap (s := 1) hp hpq hL hcurv
      (R := M) (fun t ht => by
        simp only [one_mul, mul_one]
        exact ⟨by linarith [ht.1], hpos t ht, hb t ht⟩)
    simpa only [affineGap, inputGap, outputGap, one_mul, mul_one] using h'
  have hminus (hb : ∀ t ∈ Set.Ioo 0 1, (1 + -t) ^ (2 - p) * (1 + ρ * (-t)) ^ (q - 2) ≤ 1) :
      ConvexOn ℝ (Set.Icc 0 1) (fun t => L * inputGap p (-t) - outputGap q ρ (-t)) := by
    have h' := convex_affineGap (s := -1) hp hpq hL hcurv
      (R := 1) (fun t ht => by
        simp only [neg_mul, one_mul, mul_neg, mul_one]
        exact ⟨by linarith [ht.2], by simpa only [mul_neg] using hneg t ht,
          by simpa only [mul_neg] using hb t ht⟩)
    simpa only [affineGap, inputGap, outputGap, neg_mul, one_mul, mul_neg, mul_one] using h'
  by_cases hρ0 : ρ = 0
  · subst ρ
    by_cases hP : p ≤ 2
    · right
      apply hminus
      intro t ht
      have hx : 0 < 1 + -t := by linarith [ht.2]
      simpa using Real.rpow_le_one hx.le (by linarith [ht.1]) (sub_nonneg.mpr hP)
    · left
      apply hplus
      intro t ht
      simpa using Real.rpow_le_one_of_one_le_of_nonpos
        (x := 1 + t) (by linarith [ht.1]) (show 2 - p ≤ 0 by linarith)
  by_cases hρ : 0 ≤ ρ
  · have hP : p ≤ 2 := hd.resolve_left (not_le.mpr (lt_of_le_of_ne hρ (Ne.symm hρ0)))
    right
    apply hminus
    intro t ht
    have hx : 0 < 1 + -t := by linarith [ht.2]
    have hy := hneg t ht
    have hxy : 1 + -t ≤ 1 + ρ * (-t) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hu) ht.1.le]
    have hy1 : 1 + ρ * (-t) ≤ 1 := by nlinarith [mul_nonneg hρ ht.1.le]
    by_cases hQ : 2 ≤ q
    · exact product_le_one hy
        (Real.rpow_le_one hx.le (by linarith [ht.1]) (sub_nonneg.mpr hP))
        (Real.rpow_le_one hy.le hy1 (sub_nonneg.mpr hQ))
    · calc
        _ ≤ (1 + -t) ^ (2 - p) * (1 + -t) ^ (q - 2) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hx hxy (by linarith))
            (Real.rpow_nonneg hx.le _)
        _ = (1 + -t) ^ (q - p) := by rw [← Real.rpow_add hx]; congr 1; ring
        _ ≤ 1 := Real.rpow_le_one hx.le (by linarith [ht.1]) (sub_nonneg.mpr hpq)
  · have hρ' : ρ ≤ 0 := le_of_not_ge hρ
    by_cases hQ : q ≤ 2
    · right
      apply hminus
      intro t ht
      have hx : 0 < 1 + -t := by linarith [ht.2]
      have hy := hneg t ht
      exact product_le_one hy
        (Real.rpow_le_one hx.le (by linarith [ht.1]) (by linarith))
        (Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith [mul_nonpos_of_nonpos_of_nonneg hρ' ht.1.le])
          (sub_nonpos.mpr hQ))
    · by_cases hP : 2 ≤ p
      · left
        apply hplus
        intro t ht
        have hy := hpos t ht
        exact product_le_one hy
          (Real.rpow_le_one_of_one_le_of_nonpos (by linarith [ht.1]) (sub_nonpos.mpr hP))
          (Real.rpow_le_one hy.le (by nlinarith [mul_nonpos_of_nonpos_of_nonneg hρ' ht.1.le])
            (by linarith))
      · by_cases hs : 2 - p + ρ * (q - 2) ≤ 0
        · left
          apply hplus
          intro t ht
          have hx : 0 < 1 + t := by linarith [ht.1]
          apply product_rpow_le_one_log hx (hpos t ht) (by linarith) (by linarith)
          convert mul_nonpos_of_nonpos_of_nonneg hs ht.1.le using 1 <;> first | rfl | ring
        · right
          apply hminus
          intro t ht
          have hx : 0 < 1 + -t := by linarith [ht.2]
          apply product_rpow_le_one_log hx (hneg t ht) (by linarith) (by linarith)
          convert mul_nonpos_of_nonneg_of_nonpos (le_of_not_ge hs) (neg_nonpos.mpr ht.1.le)
            using 1 <;> first | rfl | ring

end HyperProof

open scoped BigOperators
open OMA.S_itp_hypercontractivity_ribbon_discrete_one_coordinate

namespace HyperProof

variable {m : ℕ}
variable (hm : 2 ≤ m) {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1)

noncomputable def qscJoint [Nonempty (Fin m)] : ProbDist (Fin m × Fin m) :=
  (qarySC m hm α h0 h1).joint ProbDist.uniform

noncomputable def qscApply (f : Fin m → ℝ) (y : Fin m) : ℝ :=
  ∑ x : Fin m, (qarySC m hm α h0 h1).trans x y * f x

theorem qsc_symm (x y : Fin m) :
    (qarySC m hm α h0 h1).trans x y = (qarySC m hm α h0 h1).trans y x := by
  by_cases h : x = y
  · subst y
    rfl
  · simp [qarySC, h, Ne.symm h]

variable [Nonempty (Fin m)]

theorem qscJoint_fst (x : Fin m) :
    (qscJoint hm h0 h1).fst.pmf x = ((ProbDist.uniform : ProbDist (Fin m))).pmf x := by
  change ∑ y, ProbDist.uniform.pmf x * (qarySC m hm α h0 h1).trans x y = _
  rw [← Finset.mul_sum, DMC.sum_one, mul_one]

theorem qscJoint_snd (y : Fin m) :
    (qscJoint hm h0 h1).snd.pmf y = ((ProbDist.uniform : ProbDist (Fin m))).pmf y := by
  change ∑ x, ProbDist.uniform.pmf x * (qarySC m hm α h0 h1).trans x y = _
  simp only [ProbDist.uniform]
  simp_rw [qsc_symm hm h0 h1 _ y]
  rw [← Finset.mul_sum, DMC.sum_one, mul_one]

omit [Nonempty (Fin m)] in
theorem qscApply_nonneg (f : Fin m → ℝ) (hf : ∀ x, 0 ≤ f x) (y : Fin m) :
    0 ≤ qscApply hm h0 h1 f y :=
  Finset.sum_nonneg fun x _ => mul_nonneg ((qarySC m hm α h0 h1).nonneg x y) (hf x)

omit [Nonempty (Fin m)] in
theorem qscApply_eq (f : Fin m → ℝ) (y : Fin m) :
    qscApply hm h0 h1 f y =
      α / ((m : ℝ) - 1) * (∑ x, f x) + (1 - α - α / ((m : ℝ) - 1)) * f y := by
  classical
  unfold qscApply
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ y)]
  rw [Finset.mul_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ y)]
  have hy : (qarySC m hm α h0 h1).trans y y = 1 - α := by simp [qarySC]
  rw [hy]
  have hs : ∑ x ∈ Finset.univ.erase y, (qarySC m hm α h0 h1).trans x y * f x =
      ∑ x ∈ Finset.univ.erase y, α / ((m : ℝ) - 1) * f x := by
    apply Finset.sum_congr rfl
    intro x hx
    simp [qarySC, Ne.symm (Finset.ne_of_mem_erase hx)]
  rw [hs]
  ring

omit [Nonempty (Fin m)] in
theorem qscApply_twoValued (f : Fin m → ℝ) (hf : IsTwoValued f) :
    IsTwoValued (qscApply hm h0 h1 f) := by
  rcases hf with ⟨a, b, hab⟩
  let c := α / ((m : ℝ) - 1)
  let d := 1 - α - c
  refine ⟨c * (∑ x, f x) + d * a, c * (∑ x, f x) + d * b, ?_⟩
  intro x
  rcases hab x with ha | hb
  · exact Or.inl (by rw [qscApply_eq hm h0 h1, ha])
  · exact Or.inr (by rw [qscApply_eq hm h0 h1, hb])

theorem qscJoint_bilinear (f g : Fin m → ℝ) :
    (∑ xy : Fin m × Fin m, (qscJoint hm h0 h1).pmf xy * f xy.1 * g xy.2) =
      ∑ y, ProbDist.uniform.pmf y * qscApply hm h0 h1 f y * g y := by
  rw [Fintype.sum_prod_type_right]
  apply Finset.sum_congr rfl
  intro y _
  unfold qscApply
  rw [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  change ProbDist.uniform.pmf x * (qarySC m hm α h0 h1).trans x y * f x * g y =
    ProbDist.uniform.pmf y * ((qarySC m hm α h0 h1).trans x y * f x) * g y
  simp only [ProbDist.uniform]
  ring

noncomputable def finiteUniformNorm (p : ℝ) (f : Fin m → ℝ) : ℝ :=
  (∑ x, ProbDist.uniform.pmf x * (f x) ^ p) ^ (1 / p)

private theorem weightedHolder {ι : Type*} [Fintype ι]
    (w f g : ι → ℝ) {q r : ℝ} (hqr : q.HolderConjugate r)
    (hw : ∀ i, 0 ≤ w i) (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i) :
    ∑ i, w i * f i * g i ≤
      (∑ i, w i * (f i) ^ q) ^ (1 / q) * (∑ i, w i * (g i) ^ r) ^ (1 / r) := by
  let F i := (w i) ^ (1 / q) * f i
  let G i := (w i) ^ (1 / r) * g i
  have hi := Real.inner_le_Lp_mul_Lq_of_nonneg Finset.univ (f := F) (g := G) hqr
    (fun i _ => mul_nonneg (Real.rpow_nonneg (hw i) _) (hf i))
    (fun i _ => mul_nonneg (Real.rpow_nonneg (hw i) _) (hg i))
  have hq : 1 < q := hqr.lt
  have hr : 1 < r := hqr.symm.lt
  have hsum : 1 / q + 1 / r = 1 := by simpa only [one_div] using hqr.inv_add_inv_eq_one
  have heq (i : ι) : F i * G i = w i * f i * g i := by
    dsimp [F, G]
    by_cases h : w i = 0
    · rw [h, Real.zero_rpow (div_ne_zero one_ne_zero (ne_of_gt (lt_trans zero_lt_one hq)))]
      simp
    · calc
        _ = ((w i) ^ (1 / q) * (w i) ^ (1 / r)) * f i * g i := by ring
        _ = _ := by rw [← Real.rpow_add (lt_of_le_of_ne (hw i) (Ne.symm h)), hsum, Real.rpow_one]
  have hF (i : ι) : (F i) ^ q = w i * (f i) ^ q := by
    dsimp [F]
    rw [Real.mul_rpow (Real.rpow_nonneg (hw i) _) (hf i), ← Real.rpow_mul (hw i),
      div_mul_cancel₀ _ (ne_of_gt (lt_trans zero_lt_one hq)), Real.rpow_one]
  have hG (i : ι) : (G i) ^ r = w i * (g i) ^ r := by
    dsimp [G]
    rw [Real.mul_rpow (Real.rpow_nonneg (hw i) _) (hg i), ← Real.rpow_mul (hw i),
      div_mul_cancel₀ _ (ne_of_gt (lt_trans zero_lt_one hr)), Real.rpow_one]
  simpa only [heq, hF, hG] using hi

theorem bilinear_iff (p q : ℝ) (hq : 1 < q)
    (F G : (Fin m → ℝ) → Prop)
    (hDual : ∀ f, F f → G (fun y => (qscApply hm h0 h1 f y) ^ (q - 1))) :
    (∀ f g : Fin m → ℝ, (∀ x, 0 ≤ f x) → (∀ y, 0 ≤ g y) → F f → G g →
      (∑ xy : Fin m × Fin m, (qscJoint hm h0 h1).pmf xy * f xy.1 * g xy.2) ≤
        (∑ x, (qscJoint hm h0 h1).fst.pmf x * (f x) ^ p) ^ (1 / p) *
        (∑ y, (qscJoint hm h0 h1).snd.pmf y * (g y) ^ (q / (q - 1))) ^
          (1 / (q / (q - 1)))) ↔
      ∀ f : Fin m → ℝ, (∀ x, 0 ≤ f x) → F f →
        finiteUniformNorm q (qscApply hm h0 h1 f) ≤ finiteUniformNorm p f := by
  let r := q / (q - 1)
  have hqr : q.HolderConjugate r := (Real.holderConjugate_iff_eq_conjExponent hq).mpr rfl
  have hq0 : 0 < q := lt_trans zero_lt_one hq
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  have hrq : (q - 1) * r = q := by dsimp [r]; field_simp
  have hinv : 1 / q + 1 / r = 1 := by simpa only [one_div] using hqr.inv_add_inv_eq_one
  constructor
  · intro h f hf htwo
    let v := qscApply hm h0 h1 f
    let g y := (v y) ^ (q - 1)
    have hv : ∀ y, 0 ≤ v y := qscApply_nonneg hm h0 h1 f hf
    have hg : ∀ y, 0 ≤ g y := fun y => Real.rpow_nonneg (hv y) _
    have hgtwo : G g := hDual f htwo
    let A := ∑ y, ProbDist.uniform.pmf y * (v y) ^ q
    have hA : 0 ≤ A := Finset.sum_nonneg fun y _ =>
      mul_nonneg (ProbDist.uniform.nonneg y) (Real.rpow_nonneg (hv y) _)
    change A ^ (1 / q) ≤ finiteUniformNorm p f
    rcases hA.eq_or_lt with hzero | hpos
    · rw [← hzero, Real.zero_rpow (div_ne_zero one_ne_zero hq0.ne')]
      exact Real.rpow_nonneg (Finset.sum_nonneg fun x _ =>
        mul_nonneg (ProbDist.uniform.nonneg x) (Real.rpow_nonneg (hf x) _)) _
    have ht := h f g hf hg htwo hgtwo
    have hprod (y : Fin m) :
        ProbDist.uniform.pmf y * (v y) * g y = ProbDist.uniform.pmf y * (v y) ^ q := by
      dsimp [g]
      rw [mul_assoc]
      by_cases hy : v y = 0
      · simp [hy, Real.zero_rpow hq0.ne']
      · congr 1
        conv_lhs => lhs; rw [← Real.rpow_one (v y)]
        rw [← Real.rpow_add (lt_of_le_of_ne (hv y) (Ne.symm hy)), show 1 + (q - 1) = q by ring]
    have hpower (y : Fin m) : (g y) ^ r = (v y) ^ q := by
      dsimp [g]
      rw [← Real.rpow_mul (hv y), hrq]
    change (∑ xy : Fin m × Fin m, (qscJoint hm h0 h1).pmf xy * f xy.1 * g xy.2) ≤
      _ * (∑ y, (qscJoint hm h0 h1).snd.pmf y * (g y) ^ r) ^ (1 / r) at ht
    simp only [qscJoint_bilinear, qscJoint_fst, qscJoint_snd] at ht
    change (∑ y, ProbDist.uniform.pmf y * v y * g y) ≤
      finiteUniformNorm p f * (∑ y, ProbDist.uniform.pmf y * (g y) ^ r) ^ (1 / r) at ht
    simp only [hprod, hpower] at ht
    change A ≤ finiteUniformNorm p f * A ^ (1 / r) at ht
    apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hpos (1 / r))
    rwa [← Real.rpow_add hpos, hinv, Real.rpow_one]
  · intro h f g hf hg htwo _
    change (∑ xy : Fin m × Fin m, (qscJoint hm h0 h1).pmf xy * f xy.1 * g xy.2) ≤
      _ * (∑ y, (qscJoint hm h0 h1).snd.pmf y * (g y) ^ r) ^ (1 / r)
    simp only [qscJoint_bilinear, qscJoint_fst, qscJoint_snd]
    exact (weightedHolder _ _ _ hqr ProbDist.uniform.nonneg
      (qscApply_nonneg hm h0 h1 f hf) hg).trans <|
      mul_le_mul_of_nonneg_right (h f hf htwo) <|
        Real.rpow_nonneg (Finset.sum_nonneg fun y _ =>
          mul_nonneg (ProbDist.uniform.nonneg y) (Real.rpow_nonneg (hg y) _)) _

/-- Restricted bilinear tests are exactly contraction on the restricted inputs. -/
theorem twoValuedTest_iff (p q : ℝ) (hq : 1 < q) :
    passesTwoValuedHCTest (qscJoint hm h0 h1) p q ↔
      ∀ f : Fin m → ℝ, (∀ x, 0 ≤ f x) → IsTwoValued f →
        finiteUniformNorm q (qscApply hm h0 h1 f) ≤ finiteUniformNorm p f := by
  refine bilinear_iff hm h0 h1 p q hq IsTwoValued IsTwoValued ?_
  intro f hf
  rcases qscApply_twoValued hm h0 h1 f hf with ⟨a, b, hab⟩
  exact ⟨a ^ (q - 1), b ^ (q - 1),
    fun y => (hab y).imp (congrArg fun t : ℝ => t ^ (q - 1))
      (congrArg fun t : ℝ => t ^ (q - 1))⟩

/-- Unrestricted bilinear tests are exactly the nonnegative operator norm bound. -/
theorem fullTest_iff (p q : ℝ) (hq : 1 < q) :
    (∀ f g : Fin m → ℝ, (∀ x, 0 ≤ f x) → (∀ y, 0 ≤ g y) →
      (∑ xy : Fin m × Fin m, (qscJoint hm h0 h1).pmf xy * f xy.1 * g xy.2) ≤
        (∑ x, (qscJoint hm h0 h1).fst.pmf x * (f x) ^ p) ^ (1 / p) *
        (∑ y, (qscJoint hm h0 h1).snd.pmf y * (g y) ^ (q / (q - 1))) ^
          (1 / (q / (q - 1)))) ↔
      ∀ f : Fin m → ℝ, (∀ x, 0 ≤ f x) →
        finiteUniformNorm q (qscApply hm h0 h1 f) ≤ finiteUniformNorm p f := by
  simpa only [true_implies] using
    (bilinear_iff hm h0 h1 p q hq (fun _ => True) (fun _ => True) (by simp))

end HyperProof

open Filter Set
open scoped Topology

namespace HyperProof

/-- Moment of a mean-one vector with one exceptional entry and weight `w` on the rest. -/
noncomputable def oneOutlierMoment (w r k t : ℝ) : ℝ :=
  ((1 + k * t) ^ r + w * (1 + (-k / w) * t) ^ r) / (1 + w)

private noncomputable def oneOutlierMomentDeriv (w r k t : ℝ) : ℝ :=
  (k * r * (1 + k * t) ^ (r - 1) +
    w * ((-k / w) * r * (1 + (-k / w) * t) ^ (r - 1))) / (1 + w)

private theorem affineDeriv (k t : ℝ) :
    HasDerivAt (fun s : ℝ => 1 + k * s) k t := by
  simpa using ((hasDerivAt_id t).const_mul k).const_add 1

private theorem hasDerivAt_oneOutlierMoment {w r k t : ℝ} (hr : 1 ≤ r) :
    HasDerivAt (oneOutlierMoment w r k) (oneOutlierMomentDeriv w r k t) t := by
  have h := (affineDeriv k t).rpow_const (p := r) (Or.inr hr)
  have h' := (affineDeriv (-k / w) t).rpow_const (p := r) (Or.inr hr)
  exact (h.add (h'.const_mul w)).div_const (1 + w)

private theorem oneOutlierMoment_zero {w r k : ℝ} (hw : 0 < w) :
    oneOutlierMoment w r k 0 = 1 := by
  simp [oneOutlierMoment, (by linarith : 1 + w ≠ 0)]

private theorem oneOutlierMomentDeriv_zero {w r k : ℝ} (hw : 0 < w) :
    oneOutlierMomentDeriv w r k 0 = 0 := by
  simp only [oneOutlierMomentDeriv, mul_zero, add_zero, Real.one_rpow, mul_one]
  field_simp [hw.ne']
  ring

private theorem hasDerivAt_oneOutlierMomentDeriv_zero {w r k : ℝ} (hw : 0 < w) :
    HasDerivAt (oneOutlierMomentDeriv w r k) (k ^ 2 * r * (r - 1) / w) 0 := by
  have h := (affineDeriv k 0).rpow_const (p := r - 1) (Or.inl (by simp))
  have h' := (affineDeriv (-k / w) 0).rpow_const (p := r - 1) (Or.inl (by simp))
  have hder := ((h.const_mul (k * r)).add
    ((h'.const_mul ((-k / w) * r)).const_mul w)).div_const (1 + w)
  change HasDerivAt (oneOutlierMomentDeriv w r k) _ 0 at hder
  convert hder using 1
  simp only [mul_zero, add_zero, Real.one_rpow, mul_one]
  field_simp
  ring

private theorem secondDeriv_nonneg_of_localMin {f g : ℝ → ℝ} {d : ℝ}
    (hf : ∀ t, HasDerivAt f (g t) t) (hg : HasDerivAt g d 0) (hg0 : g 0 = 0)
    (hmin : ∀ᶠ t in 𝓝 (0 : ℝ), f 0 ≤ f t) :
    0 ≤ d := by
  by_contra! hd
  have hsign : ∀ᶠ t in 𝓝[>] (0 : ℝ), t⁻¹ * g t < 0 := by
    have h := hg.tendsto_slope_zero_right.eventually (gt_mem_nhds hd)
    simpa only [gt_iff_lt, zero_add, hg0, sub_zero, smul_eq_mul] using h
  obtain ⟨b, hb, hsmall⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (hsign.and (hmin.filter_mono nhdsWithin_le_nhds))
  have hb0 : 0 < b := hb
  have ht : b / 2 ∈ Ioo (0 : ℝ) b := ⟨by linarith, by linarith⟩
  obtain ⟨c, hc, heq⟩ := exists_hasDerivAt_eq_slope f g ht.1
    (fun x _ => (hf x).continuousAt.continuousWithinAt) (fun x _ => hf x)
  have hc' : c ∈ Ioo (0 : ℝ) b := ⟨hc.1, hc.2.trans ht.2⟩
  have hgc : g c < 0 := neg_of_mul_neg_right (hsmall hc').1 (inv_nonneg.mpr hc.1.le)
  have hnonneg : 0 ≤ (f (b / 2) - f 0) / (b / 2 - 0) :=
    div_nonneg (sub_nonneg.mpr (hsmall ht).2) (by linarith)
  exact hgc.not_ge (heq ▸ hnonneg)

/-- One-outlier contraction near constants forces the quadratic correlation bound. -/
theorem localBound_of_oneOutlier {w p q lam : ℝ} (hw : 0 < w) (hp : 1 < p)
    (hpq : p ≤ q)
    (htest : ∀ᶠ t in 𝓝 (0 : ℝ),
      oneOutlierMoment w q lam t ≤ (oneOutlierMoment w p 1 t) ^ (q / p)) :
    lam ^ 2 * (q - 1) ≤ p - 1 := by
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := hp0.trans_le hpq
  have hpq' : 1 ≤ q / p := (le_div_iff₀ hp0).mpr (by simpa using hpq)
  let f t := (oneOutlierMoment w p 1 t) ^ (q / p) - oneOutlierMoment w q lam t
  let g t := oneOutlierMomentDeriv w p 1 t * (q / p) *
    (oneOutlierMoment w p 1 t) ^ (q / p - 1) - oneOutlierMomentDeriv w q lam t
  have hf t : HasDerivAt f (g t) t := by
    exact (((hasDerivAt_oneOutlierMoment hp.le).rpow_const (p := q / p) (Or.inr hpq'))).sub
      (hasDerivAt_oneOutlierMoment (hp.le.trans hpq))
  have hg0 : g 0 = 0 := by simp [g, oneOutlierMomentDeriv_zero hw]
  have hf0 : f 0 = 0 := by simp [f, oneOutlierMoment_zero hw]
  have hinner : (oneOutlierMoment w p 1 0) ≠ 0 := by simp [oneOutlierMoment_zero hw]
  have hpow := (hasDerivAt_oneOutlierMoment (w := w) (k := 1) (t := 0) hp.le).rpow_const
    (p := q / p - 1) (Or.inl hinner)
  have hprod := ((hasDerivAt_oneOutlierMomentDeriv_zero (k := 1) (r := p) hw).mul_const
    (q / p)).mul hpow
  have hdiff := hprod.sub (hasDerivAt_oneOutlierMomentDeriv_zero (k := lam) (r := q) hw)
  have hg : HasDerivAt g (q / w * ((p - 1) - lam ^ 2 * (q - 1))) 0 := by
    change HasDerivAt g _ 0 at hdiff
    convert hdiff using 1
    simp only [oneOutlierMomentDeriv_zero hw, oneOutlierMoment_zero hw, Real.one_rpow,
      one_pow, zero_mul, mul_zero, mul_one, add_zero]
    field_simp
  have hmin : ∀ᶠ t in 𝓝 (0 : ℝ), f 0 ≤ f t := by
    filter_upwards [htest] with t ht
    simpa [hf0, f] using sub_nonneg.mpr ht
  have hn := secondDeriv_nonneg_of_localMin hf hg hg0 hmin
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hn (div_pos hq0 hw))

end HyperProof

open scoped BigOperators
open Filter
open OMA.S_itp_hypercontractivity_ribbon_discrete_one_coordinate

namespace HyperProof

variable {m : ℕ}

noncomputable def atomMean (f : Fin m → ℝ) : ℝ := (∑ i, f i) / (m : ℝ)

noncomputable def atomMoment (p : ℝ) (f : Fin m → ℝ) : ℝ := atomMean (fun i => (f i) ^ p)

theorem atomMoment_nonneg (p : ℝ) (f : Fin m → ℝ) (hf : ∀ i, 0 ≤ f i) :
    0 ≤ atomMoment p f :=
  div_nonneg (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hf i) _) (Nat.cast_nonneg m)

theorem finiteUniformNorm_eq [Nonempty (Fin m)] (p : ℝ) (f : Fin m → ℝ) :
    finiteUniformNorm p f = (atomMoment p f) ^ (1 / p) := by
  simp only [finiteUniformNorm, atomMoment, atomMean, ProbDist.uniform, Fintype.card_fin]
  rw [← Finset.mul_sum]
  congr 1
  ring

theorem root_le_iff {A B p q : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hp : 0 < p) (hq : 0 < q) :
    B ^ (1 / q) ≤ A ^ (1 / p) ↔ B ≤ A ^ (q / p) := by
  constructor
  · intro h
    have h' := Real.rpow_le_rpow (Real.rpow_nonneg hB (1 / q)) h hq.le
    rwa [← Real.rpow_mul hB, ← Real.rpow_mul hA, div_mul_cancel₀ _ hq.ne',
      Real.rpow_one, show (1 / p) * q = q / p by ring] at h'
  · intro h
    have h' := Real.rpow_le_rpow hB h (by positivity : 0 ≤ 1 / q)
    rwa [← Real.rpow_mul hA, show q / p * (1 / q) = 1 / p by field_simp] at h'

noncomputable def eigenvalue (m : ℕ) (α : ℝ) : ℝ := 1 - α - α / ((m : ℝ) - 1)

theorem alphabetSize_pos (hm : 2 ≤ m) : 0 < (m : ℝ) := by
  exact_mod_cast (show 0 < m by omega)

theorem restSize_pos (hm : 2 ≤ m) : 0 < (m : ℝ) - 1 := by
  exact sub_pos.mpr (by exact_mod_cast (show 1 < m by omega))

theorem eigenvalue_bounds (hm : 2 ≤ m) (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    -1 / ((m : ℝ) - 1) ≤ eigenvalue m α ∧ eigenvalue m α ≤ 1 := by
  have hM := restSize_pos hm
  constructor
  · unfold eigenvalue
    rw [neg_div]
    linarith [div_le_div_of_nonneg_right h1 hM.le]
  · unfold eigenvalue
    linarith [div_nonneg h0 hM.le]

theorem qscApply_affine (hm : 2 ≤ m) {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1)
    (f : Fin m → ℝ) (i : Fin m) :
    qscApply hm h0 h1 f i = atomMean f + eigenvalue m α * (f i - atomMean f) := by
  rw [qscApply_eq]
  unfold atomMean eigenvalue
  have hm0 := (alphabetSize_pos hm).ne'
  have hM0 := (restSize_pos hm).ne'
  field_simp
  ring

theorem output_nonneg {M lam z : ℝ} (hM : 0 < M)
    (hl : -1 / M ≤ lam) (hu : lam ≤ 1) (hzl : -1 ≤ z) (hzu : z ≤ M) :
    0 ≤ 1 + lam * z := by
  by_cases hz : 0 ≤ z
  · have hb : -(1 : ℝ) ≤ (-1 / M) * z := by
      calc
        _ = (-1 / M) * M := (div_mul_cancel₀ (-1 : ℝ) hM.ne').symm
        _ ≤ _ := mul_le_mul_of_nonpos_left hzu (div_nonpos_of_nonpos_of_nonneg (by norm_num) hM.le)
    linarith [mul_le_mul_of_nonneg_right hl hz]
  · have hb := mul_le_mul_of_nonpos_right hu (le_of_not_ge hz)
    linarith

noncomputable def singletonInput (i : Fin m) (t : ℝ) : Fin m → ℝ :=
  fun j => if j = i then 1 + t else 1 + (-1 / ((m : ℝ) - 1)) * t

theorem fin_sum_singleton (hm : 2 ≤ m) (i : Fin m) (a b : ℝ) :
    (∑ j : Fin m, if j = i then a else b) = a + ((m : ℝ) - 1) * b := by
  classical
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
  simp only [ite_true]
  have hrest : (∑ j ∈ Finset.univ.erase i, if j = i then a else b) =
      ∑ _ ∈ Finset.univ.erase i, b :=
    Finset.sum_congr rfl fun j hj => by simp only [Finset.ne_of_mem_erase hj, ite_false]
  rw [hrest]
  rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (show 1 ≤ m by omega), Nat.cast_one]

theorem singletonInput_nonneg (hm : 2 ≤ m) (i : Fin m) {t : ℝ}
    (htl : -1 ≤ t) (htu : t ≤ (m : ℝ) - 1) : ∀ j, 0 ≤ singletonInput i t j := by
  intro j
  unfold singletonInput
  split
  · linarith
  · have hm0 := restSize_pos hm
    have hle : -1 / ((m : ℝ) - 1) ≤ 1 :=
      (div_nonpos_of_nonpos_of_nonneg (by norm_num) hm0.le).trans zero_le_one
    exact output_nonneg hm0 le_rfl hle htl htu

theorem singletonInput_twoValued (i : Fin m) (t : ℝ) : IsTwoValued (singletonInput i t) := by
  refine ⟨1 + t, 1 + (-1 / ((m : ℝ) - 1)) * t, ?_⟩
  intro j
  unfold singletonInput
  split
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem singletonInput_mean (hm : 2 ≤ m) (i : Fin m) (t : ℝ) :
    atomMean (singletonInput i t) = 1 := by
  unfold atomMean singletonInput
  rw [fin_sum_singleton hm, div_eq_iff (alphabetSize_pos hm).ne']
  field_simp [(restSize_pos hm).ne']
  ring

theorem singletonInput_affine_moment (hm : 2 ≤ m) (i : Fin m) (p lam t : ℝ) :
    atomMoment p (fun j => 1 + lam * (singletonInput i t j - 1)) =
      oneOutlierMoment ((m : ℝ) - 1) p lam t := by
  have hpoint (j : Fin m) :
      (1 + lam * (singletonInput i t j - 1)) ^ p =
        if j = i then (1 + lam * t) ^ p
        else (1 + (-lam / ((m : ℝ) - 1)) * t) ^ p := by
    by_cases h : j = i
    · simp only [singletonInput, h, ite_true]
      congr 1
      ring
    · simp only [singletonInput, h, ite_false]
      congr 1
      ring
  unfold atomMoment atomMean oneOutlierMoment
  simp_rw [hpoint]
  rw [fin_sum_singleton hm, show (1 : ℝ) + ((m : ℝ) - 1) = (m : ℝ) by ring]

/-- The normalized singleton norm comparison is independent of the exceptional symbol. -/
theorem singleton_contraction_iff [Nonempty (Fin m)] (hm : 2 ≤ m) {α : ℝ}
    (h0 : 0 ≤ α) (h1 : α ≤ 1) (i : Fin m) {p q t : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hl : -1 ≤ t) (hu : t ≤ (m : ℝ) - 1) :
    finiteUniformNorm q (qscApply hm h0 h1 (singletonInput i t)) ≤ finiteUniformNorm p (singletonInput i t) ↔
      oneOutlierMoment ((m : ℝ) - 1) q (eigenvalue m α) t ≤
        (oneOutlierMoment ((m : ℝ) - 1) p 1 t) ^ (q / p) := by
  let f := singletonInput i t
  have hf := singletonInput_nonneg hm i hl hu
  have hout : qscApply hm h0 h1 f = fun j => 1 + eigenvalue m α * (f j - 1) := by
    funext j
    rw [qscApply_affine, singletonInput_mean hm i t]
  have hin : f = fun j => 1 + (1 : ℝ) * (singletonInput i t j - 1) := by
    funext j
    dsimp [f]
    ring
  change finiteUniformNorm q (qscApply hm h0 h1 f) ≤ finiteUniformNorm p f ↔ _
  rw [finiteUniformNorm_eq, finiteUniformNorm_eq, root_le_iff (atomMoment_nonneg p f hf)
    (atomMoment_nonneg q _ (qscApply_nonneg hm h0 h1 f hf)) hp hq,
    hout, singletonInput_affine_moment hm, hin, singletonInput_affine_moment hm]

theorem spectral_of_singleton [Nonempty (Fin m)] (hm : 2 ≤ m) {α : ℝ}
    (h0 : 0 ≤ α) (h1 : α ≤ 1) {p q : ℝ} (hp : 1 < p) (hpq : p ≤ q)
    (htest : ∀ (i : Fin m) (t : ℝ), -1 ≤ t → t ≤ (m : ℝ) - 1 →
      finiteUniformNorm q (qscApply hm h0 h1 (singletonInput i t)) ≤ finiteUniformNorm p (singletonInput i t)) :
    (eigenvalue m α)^2 * (q - 1) ≤ p - 1 := by
  let i : Fin m := ⟨0, by omega⟩
  have hm' := restSize_pos hm
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq0 : 0 < q := hp0.trans_le hpq
  apply localBound_of_oneOutlier hm' hp hpq
  filter_upwards [Ioo_mem_nhds (show (-1 : ℝ) < 0 by norm_num) hm'] with t ht
  exact (singleton_contraction_iff hm h0 h1 i hp0 hq0 ht.1.le ht.2.le).mp (htest i t ht.1.le ht.2.le)

theorem spectral_of_twoValued [Nonempty (Fin m)] (hm : 2 ≤ m) {α : ℝ}
    (h0 : 0 ≤ α) (h1 : α ≤ 1) {p q : ℝ} (hp : 1 < p) (hpq : p ≤ q)
    (htest : ∀ f : Fin m → ℝ, (∀ i, 0 ≤ f i) → IsTwoValued f →
        finiteUniformNorm q (qscApply hm h0 h1 f) ≤ finiteUniformNorm p f) :
    (eigenvalue m α)^2 * (q - 1) ≤ p - 1 := by
  apply spectral_of_singleton hm h0 h1 hp hpq
  exact fun i t hl hu => htest _ (singletonInput_nonneg hm i hl hu) (singletonInput_twoValued i t)

end HyperProof

open scoped BigOperators
open OMA.S_itp_hypercontractivity_ribbon_discrete_one_coordinate
open HyperProof.Convex

namespace HyperProof

variable {m : ℕ}

private theorem singletonMoment_le (hm : 2 ≤ m) {p : ℝ} (hp : 1 ≤ p)
    (f : Fin m → ℝ) (hf : ∀ i, 0 ≤ f i) (hmean : atomMean f = 1) (i : Fin m) :
    atomMoment p (singletonInput i (f i - 1)) ≤ atomMoment p f := by
  classical
  let M := (m : ℝ) - 1
  have hM : 0 < M := restSize_pos hm
  let s : Finset (Fin m) := Finset.univ.erase i
  have hcard : (s.card : ℝ) = M := by
    simp [s, M, Nat.cast_sub (show 1 ≤ m by omega)]
  have hsum : (∑ j : Fin m, f j) = (m : ℝ) := by
    have he := (div_eq_iff (alphabetSize_pos hm).ne').mp hmean
    simpa only [one_mul] using he
  have hsplit : f i + ∑ j ∈ s, f j = (m : ℝ) := by
    rw [show f i + (∑ j ∈ s, f j) = ∑ j, f j from
      Finset.add_sum_erase Finset.univ f (Finset.mem_univ i), hsum]
  have hj := (convexOn_rpow hp).map_sum_le (t := s) (w := fun _ => 1 / M) (p := f)
    (fun _ _ => by positivity)
    (by rw [Finset.sum_const, nsmul_eq_mul, hcard]; field_simp)
    (fun j _ => hf j)
  simp only [smul_eq_mul, ← Finset.mul_sum] at hj
  have haver : 1 / M * (∑ j ∈ s, f j) = 1 + (-1 / M) * (f i - 1) := by
    rw [show (∑ j ∈ s, f j) = (m : ℝ) - f i by linarith]
    dsimp [M]
    field_simp [(restSize_pos hm).ne']
    ring
  rw [haver] at hj
  have hrest : M * (1 + (-1 / M) * (f i - 1)) ^ p ≤ ∑ j ∈ s, (f j) ^ p := by
    calc
      _ ≤ M * (1 / M * ∑ j ∈ s, (f j) ^ p) := mul_le_mul_of_nonneg_left hj hM.le
      _ = _ := by field_simp
  unfold atomMoment atomMean
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg m)
  have hpoint (j : Fin m) : (singletonInput i (f i - 1) j) ^ p =
      if j = i then (f i) ^ p else (1 + (-1 / M) * (f i - 1)) ^ p := by
    by_cases h : j = i
    · subst j
      simp [singletonInput]
    · simp [singletonInput, h, M]
  simp_rw [hpoint]
  rw [fin_sum_singleton hm]
  rw [← (Finset.add_sum_erase Finset.univ (fun j => (f j) ^ p) (Finset.mem_univ i))]
  exact add_le_add_right hrest _

private theorem centered_sum {f : Fin m → ℝ} (hm : 2 ≤ m) (hmean : atomMean f = 1) :
    ∑ i, (f i - 1) = 0 := by
  unfold atomMean at hmean
  have hs := (div_eq_iff (alphabetSize_pos hm).ne').mp hmean
  simp [Finset.sum_sub_distrib, hs]

private theorem centered_upper {f : Fin m → ℝ} (hm : 2 ≤ m) (hmean : atomMean f = 1)
    (hf : ∀ i, 0 ≤ f i) (i : Fin m) : f i - 1 ≤ (m : ℝ) - 1 := by
  unfold atomMean at hmean
  have hs := (div_eq_iff (alphabetSize_pos hm).ne').mp hmean
  have hi : f i ≤ ∑ j : Fin m, f j :=
    Finset.single_le_sum (fun j _ => hf j) (Finset.mem_univ i)
  linarith

private theorem input_moment_eq {f : Fin m → ℝ} (hm : 2 ≤ m) (hmean : atomMean f = 1)
    (p : ℝ) : atomMoment p f = 1 + (∑ i, inputGap p (f i - 1)) / (m : ℝ) := by
  have hs := centered_sum hm hmean
  unfold atomMoment atomMean inputGap
  simp_rw [show ∀ x : ℝ, 1 + (x - 1) = x by intro x; ring]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hs]
  simp only [mul_zero, sub_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]
  field_simp [(alphabetSize_pos hm).ne']
  ring

private theorem output_moment_eq (hm : 2 ≤ m) {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1)
    {f : Fin m → ℝ} (hmean : atomMean f = 1) (q : ℝ) :
    atomMoment q (qscApply hm h0 h1 f) =
      1 + (∑ i, outputGap q (eigenvalue m α) (f i - 1)) / (m : ℝ) := by
  have hs := centered_sum hm hmean
  have ha (i : Fin m) : qscApply hm h0 h1 f i = 1 + eigenvalue m α * (f i - 1) := by
    rw [qscApply_affine, hmean]
  unfold atomMoment atomMean outputGap
  simp_rw [ha]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hs]
  simp only [mul_zero, sub_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]
  field_simp [(alphabetSize_pos hm).ne']
  ring

/-- Convexity on either side, combined with the single-outlier tests, controls the whole sum. -/
theorem centered_contraction_of_singleton [Nonempty (Fin m)] (hm' : 3 ≤ m) {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1)
    {p q : ℝ} (hp : 1 < p) (hpq : p ≤ q) (hdir : eigenvalue m α ≤ 0 ∨ p ≤ 2)
    (htest : ∀ (i : Fin m) (t : ℝ), -1 ≤ t → t ≤ (m : ℝ) - 1 →
      finiteUniformNorm q (qscApply (show 2 ≤ m by omega) h0 h1 (singletonInput i t)) ≤ finiteUniformNorm p (singletonInput i t))
    (f : Fin m → ℝ) (hf : ∀ i, 0 ≤ f i) (hmean : atomMean f = 1) :
    finiteUniformNorm q (qscApply (show 2 ≤ m by omega) h0 h1 f) ≤ finiteUniformNorm p f := by
  let hm : 2 ≤ m := by omega
  let M := (m : ℝ) - 1
  have hm0 : 0 < (m : ℝ) := alphabetSize_pos hm
  have hM0 : 0 < M := restSize_pos hm
  have hM1 : 1 ≤ M := by
    dsimp [M]
    have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  let lam := eigenvalue m α
  obtain ⟨hlo, hhi⟩ := eigenvalue_bounds hm α h0 h1
  have hcurv := spectral_of_singleton hm h0 h1 hp hpq htest
  let r := q / p
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq0 : 0 < q := hp0.trans_le hpq
  have hr : 1 ≤ r := (le_div_iff₀ hp0).mpr (by simpa using hpq)
  let z i := f i - 1
  have hz : ∑ i, z i = 0 := centered_sum hm hmean
  have hzl (i : Fin m) : -1 ≤ z i := by dsimp [z]; linarith [hf i]
  have hzu (i : Fin m) : z i ≤ M := centered_upper hm hmean hf i
  let H := ∑ i, inputGap p (z i)
  let K := ∑ i, outputGap q lam (z i)
  have hins : atomMoment p f = 1 + H / (m : ℝ) := input_moment_eq hm hmean p
  have houts : atomMoment q (qscApply hm h0 h1 f) = 1 + K / (m : ℝ) :=
    output_moment_eq hm h0 h1 hmean q
  rw [finiteUniformNorm_eq, finiteUniformNorm_eq, root_le_iff (atomMoment_nonneg p f hf)
    (atomMoment_nonneg q _ (qscApply_nonneg hm h0 h1 f hf)) hp0 hq0, hins, houts]
  change 1 + K / (m : ℝ) ≤ (1 + H / (m : ℝ)) ^ r
  by_cases hfconst : ∀ i, z i = 0
  · have hH : H = 0 := by simp [H, hfconst, inputGap]
    have hK : K = 0 := by simp [K, hfconst, outputGap]
    simp [hH, hK]
  obtain ⟨i, hi⟩ := not_forall.mp hfconst
  have hhn (i : Fin m) : 0 ≤ inputGap p (z i) := by
    unfold inputGap
    linarith [one_add_mul_self_le_rpow_one_add (hzl i) hp.le]
  have hhpos : 0 < H := by
    have hstrict := one_add_mul_self_lt_rpow_one_add (hzl i) hi hp
    have hle : inputGap p (z i) ≤ H :=
      Finset.single_le_sum (fun j _ => hhn j) (Finset.mem_univ i)
    unfold inputGap at hle
    linarith
  let A := H / (m : ℝ)
  have hA : 0 < A := div_pos hhpos hm0
  let L := ((1 + A) ^ r - 1) / A
  have hL : r ≤ L := by
    apply (le_div_iff₀ hA).mpr
    linarith [one_add_mul_self_le_rpow_one_add (by linarith : -1 ≤ A) hr]
  have hsecant {B : ℝ} (hB0 : 0 ≤ B) (hBA : B ≤ A) : (1 + B) ^ r ≤ 1 + L * B := by
    let t := B / A
    have ht0 : 0 ≤ t := div_nonneg hB0 hA.le
    have ht1 : t ≤ 1 := (div_le_iff₀ hA).mpr (by simpa using hBA)
    have htA : t * A = B := div_mul_cancel₀ _ hA.ne'
    have hj := (convexOn_rpow hr).2 (show (1 : ℝ) ∈ Set.Ici 0 by norm_num)
      (show 1 + A ∈ Set.Ici 0 by dsimp [Set.Ici]; positivity)
      (sub_nonneg.mpr ht1) ht0 (show 1 - t + t = 1 by ring)
    simp only [smul_eq_mul, Real.one_rpow, mul_one] at hj
    rw [show (1 - t) + t * (1 + A) = 1 + B by nlinarith only [htA]] at hj
    calc
      _ ≤ (1 - t) + t * (1 + A) ^ r := hj
      _ = _ := by
        dsimp [t, L]
        ring
  let V t := outputGap q lam t - L * inputGap p t
  have hV0 : V 0 = 0 := by simp [V, outputGap, inputGap]
  have hbench (i : Fin m) : V (z i) + M * V (-z i / M) ≤ 0 := by
    let g := singletonInput i (z i)
    have hg := singletonInput_nonneg hm i (hzl i) (hzu i)
    have hgm := singletonInput_mean hm i (z i)
    have hcon := htest i (z i) (hzl i) (hzu i)
    rw [finiteUniformNorm_eq, finiteUniformNorm_eq, root_le_iff (atomMoment_nonneg p g hg)
      (atomMoment_nonneg q _ (qscApply_nonneg hm h0 h1 g hg)) hp0 hq0] at hcon
    let B := (∑ j, inputGap p (g j - 1)) / (m : ℝ)
    let D := (∑ j, outputGap q lam (g j - 1)) / (m : ℝ)
    have hiB : atomMoment p g = 1 + B := input_moment_eq hm hgm p
    have hoD : atomMoment q (qscApply hm h0 h1 g) = 1 + D :=
      output_moment_eq hm h0 h1 hgm q
    rw [hiB, hoD] at hcon
    have hB0 : 0 ≤ B := by
      apply div_nonneg _ hm0.le
      apply Finset.sum_nonneg
      intro j _
      have hgj : -1 ≤ g j - 1 := by linarith [hg j]
      unfold inputGap
      linarith [one_add_mul_self_le_rpow_one_add hgj hp.le]
    have hBA : B ≤ A := by
      have hle := singletonMoment_le hm hp.le f hf hmean i
      change atomMoment p g ≤ atomMoment p f at hle
      rw [hiB, hins] at hle
      dsimp only [A]
      linarith
    have hDB : D ≤ L * B := by linarith [hcon.trans (hsecant hB0 hBA)]
    have hpoint (j : Fin m) : g j - 1 = if j = i then z i else -z i / M := by
      by_cases h : j = i
      · simp [g, singletonInput, h]
      · simp only [g, singletonInput, h, ite_false]
        dsimp [M]
        ring
    have hsum (v : ℝ → ℝ) : (∑ j, v (g j - 1)) = v (z i) + M * v (-z i / M) := by
      simp_rw [hpoint, apply_ite v]
      exact fin_sum_singleton hm i _ _
    unfold D B at hDB
    rw [hsum, hsum] at hDB
    have hmul := mul_le_mul_of_nonneg_right hDB hm0.le
    rw [div_mul_cancel₀ _ hm0.ne', mul_assoc, div_mul_cancel₀ _ hm0.ne'] at hmul
    dsimp only [V]
    linarith
  have htot : ∑ i, V (z i) ≤ 0 := by
    rcases one_sided_convex hp hpq hM1 hlo hhi hcurv hL hdir with hc | hc
    · apply one_sided_sum_nonpos hm z hz V hV0 hM0.le _ (fun i _ => hzu i) (fun i _ => hbench i)
      convert hc using 1
      funext t
      dsimp only [V]
      ring
    · let zr i := -z i
      let Vr t := V (-t)
      have hzr : ∑ i, zr i = 0 := by simp [zr, hz]
      have hr0 : Vr 0 = 0 := by simpa [Vr] using hV0
      have hrc : ConvexOn ℝ (Set.Icc 0 1) (fun t => -Vr t) := by
        convert hc using 1
        funext t
        dsimp only [Vr, V]
        ring
      have hrd (i : Fin m) (_ : 0 ≤ zr i) : zr i ≤ 1 := by dsimp [zr]; linarith [hzl i]
      have hrb (i : Fin m) (_ : zr i < 0) : Vr (zr i) + M * Vr (-zr i / M) ≤ 0 := by
        simpa only [Vr, zr, neg_neg, neg_div] using hbench i
      have h := one_sided_sum_nonpos hm zr hzr Vr hr0 zero_le_one hrc hrd hrb
      simpa only [Vr, zr, neg_neg] using h
  have hKH : K ≤ L * H := by
    simp only [V, Finset.sum_sub_distrib, ← Finset.mul_sum] at htot
    dsimp only [K, H]
    linarith
  calc
    _ ≤ 1 + (L * H) / (m : ℝ) := by
      linarith [div_le_div_of_nonneg_right hKH hm0.le]
    _ = _ := by
      rw [mul_div_assoc]
      change 1 + (((1 + A) ^ r - 1) / A) * A = (1 + A) ^ r
      rw [div_mul_cancel₀ _ hA.ne']
      ring

theorem centered_contraction [Nonempty (Fin m)] (hm' : 3 ≤ m) {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1)
    {p q : ℝ} (hp : 1 < p) (hpq : p ≤ q) (hdir : eigenvalue m α ≤ 0 ∨ p ≤ 2)
    (htest : ∀ f : Fin m → ℝ, (∀ i, 0 ≤ f i) → IsTwoValued f →
      finiteUniformNorm q (qscApply (show 2 ≤ m by omega) h0 h1 f) ≤ finiteUniformNorm p f)
    (f : Fin m → ℝ) (hf : ∀ i, 0 ≤ f i) (hmean : atomMean f = 1) :
    finiteUniformNorm q (qscApply (show 2 ≤ m by omega) h0 h1 f) ≤ finiteUniformNorm p f := by
  apply centered_contraction_of_singleton hm' h0 h1 hp hpq hdir _ f hf hmean
  intro i t hl hu
  exact htest _ (singletonInput_nonneg (by omega) i hl hu) (singletonInput_twoValued i t)

end HyperProof

open scoped BigOperators

namespace HyperProof

variable {m : ℕ} [Nonempty (Fin m)]

private theorem finiteUniformNorm_scale {r c : ℝ} (hr : 0 < r) (hc : 0 ≤ c)
    (f : Fin m → ℝ) (hf : ∀ i, 0 ≤ f i) :
    finiteUniformNorm r (fun i => c * f i) = c * finiteUniformNorm r f := by
  simp only [finiteUniformNorm]
  have hpoint (i : Fin m) : ProbDist.uniform.pmf i * (c * f i) ^ r =
      c ^ r * (ProbDist.uniform.pmf i * (f i) ^ r) := by
    rw [Real.mul_rpow hc (hf i)]
    ring
  simp_rw [hpoint, ← Finset.mul_sum]
  rw [Real.mul_rpow (Real.rpow_nonneg hc _) (Finset.sum_nonneg fun i _ =>
    mul_nonneg (ProbDist.uniform.nonneg i) (Real.rpow_nonneg (hf i) _)),
    ← Real.rpow_mul hc, mul_one_div_cancel hr.ne', Real.rpow_one]

/-- Normalization by the mean preserves every class closed under positive scaling. -/
theorem restricted_contraction_of_centered (hm : 2 ≤ m) {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1)
    {p q : ℝ} (hp : 1 < p) (hpq : p ≤ q)
    (F : (Fin m → ℝ) → Prop)
    (hrescale : ∀ f c, F f → 0 < c → F (fun i => f i / c))
    (hcenter : ∀ f : Fin m → ℝ, (∀ i, 0 ≤ f i) → F f → atomMean f = 1 →
      finiteUniformNorm q (qscApply hm h0 h1 f) ≤ finiteUniformNorm p f) :
    ∀ f : Fin m → ℝ, (∀ i, 0 ≤ f i) → F f →
      finiteUniformNorm q (qscApply hm h0 h1 f) ≤ finiteUniformNorm p f := by
  intro f hf hF
  have hp₀ : 0 < p := by linarith
  have hq₀ : 0 < q := lt_of_lt_of_le hp₀ hpq
  let c := atomMean f
  have hcn : 0 ≤ c :=
    div_nonneg (Finset.sum_nonneg fun i _ => hf i) (alphabetSize_pos hm).le
  have hscale (g : Fin m → ℝ) (i : Fin m) :
      qscApply hm h0 h1 (fun j => c * g j) i = c * qscApply hm h0 h1 g i := by
    unfold qscApply
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rcases hcn.eq_or_lt with hzero | hpos
  · have hsum : ∑ i, f i = 0 := by
      have h : (∑ i, f i) / (m : ℝ) = 0 := hzero.symm
      exact (div_eq_zero_iff.mp h).resolve_right (alphabetSize_pos hm).ne'
    have hf0 : f = fun i => c * f i := by
      funext i
      have hi : f i ≤ ∑ j, f j :=
        Finset.single_le_sum (fun j _ => hf j) (Finset.mem_univ i)
      rw [hsum] at hi
      simp [← hzero, le_antisymm hi (hf i)]
    conv_lhs =>
      rw [hf0, show qscApply hm h0 h1 (fun i => c * f i) =
        (fun i => c * qscApply hm h0 h1 f i) from funext (hscale f)]
    conv_rhs => rw [hf0]
    rw [finiteUniformNorm_scale hq₀ hcn _ (qscApply_nonneg hm h0 h1 f hf),
      finiteUniformNorm_scale hp₀ hcn _ hf, ← hzero]
    simp
  · let g (i : Fin m) := f i / c
    have hg (i : Fin m) : 0 ≤ g i := div_nonneg (hf i) hcn
    have hmean : atomMean g = 1 := by
      change (∑ i, f i / c) / (m : ℝ) = 1
      rw [← Finset.sum_div, div_right_comm]
      change c / c = 1
      exact div_self hpos.ne'
    have hfscale : f = fun i => c * g i := by
      funext i
      dsimp [g]
      rw [mul_div_cancel₀ _ hpos.ne']
    have himage : qscApply hm h0 h1 f = fun i => c * qscApply hm h0 h1 g i := by
      rw [hfscale]
      exact funext (hscale g)
    rw [himage, hfscale, finiteUniformNorm_scale hq₀ hcn _ (qscApply_nonneg hm h0 h1 g hg),
      finiteUniformNorm_scale hp₀ hcn _ hg]
    exact mul_le_mul_of_nonneg_left (hcenter g hg (hrescale f c hF hpos) hmean) hcn

/-- A contraction checked on mean-one nonnegative inputs extends by homogeneity. -/
theorem contraction_of_centered (hm : 2 ≤ m) {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1)
    {p q : ℝ} (hp : 1 < p) (hpq : p ≤ q)
    (hcenter : ∀ f : Fin m → ℝ, (∀ i, 0 ≤ f i) → atomMean f = 1 →
      finiteUniformNorm q (qscApply hm h0 h1 f) ≤ finiteUniformNorm p f) :
    ∀ f : Fin m → ℝ, (∀ i, 0 ≤ f i) →
      finiteUniformNorm q (qscApply hm h0 h1 f) ≤ finiteUniformNorm p f := by
  intro f hf
  exact restricted_contraction_of_centered hm h0 h1 hp hpq (fun _ => True)
    (by simp) (fun g hg _ => hcenter g hg) f hf trivial

end HyperProof

open scoped BigOperators

namespace HyperProof.Convex

open OMA.S_itp_hypercontractivity_ribbon_discrete_one_coordinate

variable {A X Y : Type*} [Fintype A] [Fintype X] [Fintype Y]

/-- The finite Gibbs bound, allowing a zero weight outside the support of the test law. -/
theorem gibbs_bound (P Q : ProbDist A) (hQP : AbsCont Q P) (w : A → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∀ i, 0 < Q.pmf i → 0 < w i)
    (Z : ℝ) (hZ : Z = ∑ i, P.pmf i * w i) (hZpos : 0 < Z) :
    (∑ i, Q.pmf i * Real.log (w i)) - Real.log Z ≤
      Real.log 2 * klDivergence Q P := by
  have hpoint (i : A) :
      Q.pmf i * Real.log (w i) - Q.pmf i * Real.log Z -
        Real.log 2 * (if Q.pmf i ≤ 0 then 0 else Q.pmf i * log2 (Q.pmf i / P.pmf i)) ≤
        P.pmf i * w i / Z - Q.pmf i := by
    by_cases hz : Q.pmf i = 0
    · simpa [hz] using div_nonneg (mul_nonneg (P.nonneg i) (hw i)) hZpos.le
    · have hQi : 0 < Q.pmf i := lt_of_le_of_ne (Q.nonneg i) (Ne.symm hz)
      have hPi : 0 < P.pmf i := lt_of_le_of_ne (P.nonneg i)
        (Ne.symm (fun hi => hz (hQP i hi)))
      have hwi := hs i hQi
      have hratio : 0 < P.pmf i * w i / (Z * Q.pmf i) :=
        div_pos (mul_pos hPi hwi) (mul_pos hZpos hQi)
      have hlog := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hratio) hQi.le
      rw [Real.log_div (mul_pos hPi hwi).ne' (mul_pos hZpos hQi).ne',
          Real.log_mul hPi.ne' hwi.ne', Real.log_mul hZpos.ne' hQi.ne'] at hlog
      have hright :
          Q.pmf i * (P.pmf i * w i / (Z * Q.pmf i) - 1) =
            P.pmf i * w i / Z - Q.pmf i := by
        field_simp
      rw [hright] at hlog
      rw [if_neg (not_le.mpr hQi), log2, Real.log_div hQi.ne' hPi.ne']
      have hbase : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
      have hleft :
          Real.log 2 * (Q.pmf i * ((Real.log (Q.pmf i) - Real.log (P.pmf i)) / Real.log 2)) =
            Q.pmf i * (Real.log (Q.pmf i) - Real.log (P.pmf i)) := by
        field_simp
      rw [hleft]
      linarith
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hpoint i
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, Q.sum_one,
      one_mul, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_div,
      ← hZ, div_self hZpos.ne', Q.sum_one, sub_self] at hsum
  unfold klDivergence
  linarith

private theorem absCont_fst {P Q : ProbDist (X × Y)} (hQP : AbsCont Q P) :
    AbsCont Q.fst P.fst := by
  intro x hx
  change (∑ y, P.pmf (x, y)) = 0 at hx
  change (∑ y, Q.pmf (x, y)) = 0
  apply Finset.sum_eq_zero
  intro y _
  apply hQP
  apply le_antisymm _ (P.nonneg (x, y))
  calc
    P.pmf (x, y) ≤ ∑ y, P.pmf (x, y) :=
      Finset.single_le_sum (fun y _ => P.nonneg (x, y)) (Finset.mem_univ y)
    _ = 0 := hx

private theorem absCont_snd {P Q : ProbDist (X × Y)} (hQP : AbsCont Q P) :
    AbsCont Q.snd P.snd := by
  intro y hy
  change (∑ x, P.pmf (x, y)) = 0 at hy
  change (∑ x, Q.pmf (x, y)) = 0
  apply Finset.sum_eq_zero
  intro x _
  apply hQP
  apply le_antisymm _ (P.nonneg (x, y))
  calc
    P.pmf (x, y) ≤ ∑ x, P.pmf (x, y) :=
      Finset.single_le_sum (fun x _ => P.nonneg (x, y)) (Finset.mem_univ x)
    _ = 0 := hy

private theorem fst_pos_of_pos (Q : ProbDist (X × Y)) (xy : X × Y) (h : 0 < Q.pmf xy) :
    0 < Q.fst.pmf xy.1 := by
  apply lt_of_lt_of_le h
  change Q.pmf (xy.1, xy.2) ≤ ∑ y, Q.pmf (xy.1, y)
  exact Finset.single_le_sum (fun y _ => Q.nonneg (xy.1, y)) (Finset.mem_univ xy.2)

private theorem snd_pos_of_pos (Q : ProbDist (X × Y)) (xy : X × Y) (h : 0 < Q.pmf xy) :
    0 < Q.snd.pmf xy.2 := by
  apply lt_of_lt_of_le h
  change Q.pmf (xy.1, xy.2) ≤ ∑ x, Q.pmf (x, xy.2)
  exact Finset.single_le_sum (fun x _ => Q.nonneg (x, xy.2)) (Finset.mem_univ xy.1)

private noncomputable def densityTest (R S : ProbDist A) (r : ℝ) (i : A) : ℝ :=
  (R.pmf i / S.pmf i) ^ (1 / r)

private theorem densityTest_nonneg (R S : ProbDist A) (r : ℝ) (i : A) :
    0 ≤ densityTest R S r i := Real.rpow_nonneg (div_nonneg (R.nonneg i) (S.nonneg i)) _

private theorem densityTest_pos {R S : ProbDist A} (hRS : AbsCont R S) (r : ℝ) {i : A}
    (hi : 0 < R.pmf i) : 0 < densityTest R S r i :=
  Real.rpow_pos_of_pos (div_pos hi (lt_of_le_of_ne (S.nonneg i)
    (Ne.symm (fun h => hi.ne' (hRS i h))))) _

private theorem densityTest_normalized {R S : ProbDist A} (hRS : AbsCont R S) {r : ℝ}
    (hr : r ≠ 0) : (∑ i, S.pmf i * (densityTest R S r i) ^ r) = 1 := by
  rw [← R.sum_one]
  apply Finset.sum_congr rfl
  intro i _
  rw [densityTest, ← Real.rpow_mul (div_nonneg (R.nonneg i) (S.nonneg i)),
    one_div_mul_cancel hr, Real.rpow_one]
  by_cases h : S.pmf i = 0
  · rw [h, zero_mul, hRS i h]
  · field_simp

private theorem densityTest_log {R S : ProbDist A} (hRS : AbsCont R S) (r : ℝ) :
    (∑ i, R.pmf i * Real.log (densityTest R S r i)) =
      Real.log 2 * ((1 / r) * klDivergence R S) := by
  unfold klDivergence
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : R.pmf i = 0
  · simp [hi]
  · have hRi : 0 < R.pmf i := lt_of_le_of_ne (R.nonneg i) (Ne.symm hi)
    have hSi : 0 < S.pmf i := lt_of_le_of_ne (S.nonneg i) (Ne.symm (fun h => hi (hRS i h)))
    rw [densityTest, Real.log_rpow (div_pos hRi hSi), if_neg (not_le.mpr hRi), log2]
    have hbase : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    field_simp

private theorem sum_log_prod (Q : ProbDist (X × Y)) (f : X → ℝ) (g : Y → ℝ)
    (hf : ∀ xy : X × Y, 0 < Q.pmf xy → 0 < f xy.1)
    (hg : ∀ xy : X × Y, 0 < Q.pmf xy → 0 < g xy.2) :
    (∑ xy : X × Y, Q.pmf xy * Real.log (f xy.1 * g xy.2)) =
      (∑ x, Q.fst.pmf x * Real.log (f x)) + (∑ y, Q.snd.pmf y * Real.log (g y)) := by
  calc
    _ = ∑ xy : X × Y, (Q.pmf xy * Real.log (f xy.1) + Q.pmf xy * Real.log (g xy.2)) := by
      apply Finset.sum_congr rfl
      intro xy _
      by_cases hi : Q.pmf xy = 0
      · simp [hi]
      · have hp : 0 < Q.pmf xy := lt_of_le_of_ne (Q.nonneg xy) (Ne.symm hi)
        rw [Real.log_mul (hf xy hp).ne' (hg xy hp).ne', mul_add]
    _ = _ := by
      rw [Finset.sum_add_distrib]
      congr 1
      · rw [Fintype.sum_prod_type]
        simp only [ProbDist.fst, Finset.sum_mul]
      · rw [Fintype.sum_prod_type_right]
        simp only [ProbDist.snd, Finset.sum_mul]

/-- The full nonnegative bilinear test implies the catalogue's KL ribbon, including
when the joint law or either marginal vanishes on some atoms. -/
theorem full_test_implies_ribbon (P : ProbDist (X × Y)) (p q : ℝ)
    (hp : 1 < p) (hpq : p ≤ q)
    (hfull : let q' := q / (q - 1)
      ∀ (f : X → ℝ) (g : Y → ℝ), (∀ x, 0 ≤ f x) → (∀ y, 0 ≤ g y) →
        ∑ xy : X × Y, P.pmf xy * f xy.1 * g xy.2 ≤
          (∑ x, P.fst.pmf x * (f x) ^ p) ^ (1 / p) *
          (∑ y, P.snd.pmf y * (g y) ^ q') ^ (1 / q')) :
    inFullHypercontractivityRibbon P p q := by
  refine ⟨hp, hpq, ?_⟩
  intro Q hQP
  let r := q / (q - 1)
  have hq : 1 < q := lt_of_lt_of_le hp hpq
  have hr : 0 < r := div_pos (by linarith) (by linarith)
  let f := densityTest Q.fst P.fst p
  let g := densityTest Q.snd P.snd r
  let w (xy : X × Y) := f xy.1 * g xy.2
  let Z := ∑ xy : X × Y, P.pmf xy * w xy
  have hfst := absCont_fst hQP
  have hsnd := absCont_snd hQP
  have hf : ∀ x, 0 ≤ f x := densityTest_nonneg _ _ _
  have hg : ∀ y, 0 ≤ g y := densityTest_nonneg _ _ _
  have hw : ∀ xy, 0 ≤ w xy := fun xy => mul_nonneg (hf xy.1) (hg xy.2)
  have hws : ∀ xy, 0 < Q.pmf xy → 0 < w xy := fun xy h =>
    mul_pos (densityTest_pos hfst p (fst_pos_of_pos Q xy h))
      (densityTest_pos hsnd r (snd_pos_of_pos Q xy h))
  have hZpos : 0 < Z := by
    obtain ⟨xy, hxy⟩ : ∃ xy, 0 < Q.pmf xy := by
      by_contra! h
      have hz : (∑ xy, Q.pmf xy) = 0 :=
        Finset.sum_eq_zero (fun i _ => le_antisymm (h i) (Q.nonneg i))
      rw [Q.sum_one] at hz
      norm_num at hz
    have hPxy : 0 < P.pmf xy := lt_of_le_of_ne (P.nonneg xy)
      (Ne.symm (fun h => hxy.ne' (hQP xy h)))
    calc
      0 < P.pmf xy * w xy := mul_pos hPxy (hws xy hxy)
      _ ≤ Z := Finset.single_le_sum (fun i _ => mul_nonneg (P.nonneg i) (hw i))
        (Finset.mem_univ xy)
  have hZone : Z ≤ 1 := by
    have h := hfull f g hf hg
    change _ ≤ (∑ x, P.fst.pmf x * (f x) ^ p) ^ (1 / p) *
      (∑ y, P.snd.pmf y * (g y) ^ r) ^ (1 / r) at h
    change Z ≤ 1
    simpa only [Z, w, mul_assoc, f, g, densityTest_normalized hfst (by linarith : p ≠ 0),
        densityTest_normalized hsnd hr.ne', Real.one_rpow, mul_one] using h
  have hgibbs := gibbs_bound P Q hQP w hw hws Z rfl hZpos
  have hlog := sum_log_prod Q f g (fun xy hi =>
    densityTest_pos hfst p (fst_pos_of_pos Q xy hi)) (fun xy hi =>
    densityTest_pos hsnd r (snd_pos_of_pos Q xy hi))
  rw [hlog, show f = densityTest Q.fst P.fst p from rfl,
    show g = densityTest Q.snd P.snd r from rfl,
    densityTest_log hfst, densityTest_log hsnd] at hgibbs
  have hbase : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hZlog := Real.log_nonpos hZpos.le hZone
  have hcoeff : 1 / r = 1 - 1 / q := by
    dsimp [r]
    have hq' : q ≠ 0 := by linarith
    have hqm : q - 1 ≠ 0 := by linarith
    field_simp
  rw [← hcoeff]
  apply le_of_mul_le_mul_left _ hbase
  linarith

private noncomputable def tilt (P : ProbDist A) (w : A → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hZ : 0 < ∑ i, P.pmf i * w i) : ProbDist A where
  pmf i := P.pmf i * w i / (∑ j, P.pmf j * w j)
  nonneg i := div_nonneg (mul_nonneg (P.nonneg i) (hw i)) hZ.le
  sum_one := by rw [← Finset.sum_div, div_self hZ.ne']

private theorem tilt_absCont (P : ProbDist A) (w : A → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hZ : 0 < ∑ i, P.pmf i * w i) : AbsCont (tilt P w hw hZ) P := by
  intro i hi
  simp [tilt, hi]

private theorem tilt_pos (P : ProbDist A) (w : A → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hZ : 0 < ∑ i, P.pmf i * w i)
    {i : A} (hi : 0 < (tilt P w hw hZ).pmf i) : 0 < w i := by
  by_contra! h
  have hz : w i = 0 := le_antisymm h (hw i)
  simp [tilt, hz] at hi

private theorem tilt_log (P : ProbDist A) (w : A → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hZ : 0 < ∑ i, P.pmf i * w i) :
    let Q := tilt P w hw hZ
    Real.log 2 * klDivergence Q P =
      (∑ i, Q.pmf i * Real.log (w i)) - Real.log (∑ i, P.pmf i * w i) := by
  let Q := tilt P w hw hZ
  let Z := ∑ i, P.pmf i * w i
  change Real.log 2 * klDivergence Q P = (∑ i, Q.pmf i * Real.log (w i)) - Real.log Z
  unfold klDivergence
  rw [Finset.mul_sum, ← one_mul (Real.log Z), ← Q.sum_one, Finset.sum_mul, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : Q.pmf i = 0
  · simp [hi]
  · have hQi : 0 < Q.pmf i := lt_of_le_of_ne (Q.nonneg i) (Ne.symm hi)
    have hPi : 0 < P.pmf i := lt_of_le_of_ne (P.nonneg i)
      (Ne.symm (fun h => hi (tilt_absCont P w hw hZ i h)))
    have hwi : 0 < w i := tilt_pos P w hw hZ hQi
    have hr : Q.pmf i / P.pmf i = w i / Z := by
      change P.pmf i * w i / Z / P.pmf i = w i / Z
      field_simp
    rw [if_neg (not_le.mpr hQi), hr, log2, Real.log_div hwi.ne' hZ.ne']
    have hbase : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    field_simp
    rfl

private theorem exists_positive_mass (P : ProbDist A) : ∃ i, 0 < P.pmf i := by
  by_contra! h
  have hz : (∑ i, P.pmf i) = 0 :=
    Finset.sum_eq_zero (fun i _ => le_antisymm (h i) (P.nonneg i))
  rw [P.sum_one] at hz
  norm_num at hz

private theorem power_gibbs_bound (P Q : ProbDist A) (hQP : AbsCont Q P)
    (f : A → ℝ) (hf : ∀ i, 0 ≤ f i) (hs : ∀ i, 0 < Q.pmf i → 0 < f i)
    (r : ℝ) (hr : 0 < r) :
    let Z := ∑ i, P.pmf i * (f i) ^ r
    0 < Z ∧ (∑ i, Q.pmf i * Real.log (f i)) - (1 / r) * Real.log Z ≤
      (1 / r) * (Real.log 2 * klDivergence Q P) := by
  let w (i : A) := (f i) ^ r
  let Z := ∑ i, P.pmf i * w i
  have hw : ∀ i, 0 ≤ w i := fun i => Real.rpow_nonneg (hf i) r
  have hws : ∀ i, 0 < Q.pmf i → 0 < w i :=
    fun i hi => Real.rpow_pos_of_pos (hs i hi) r
  have hZ : 0 < Z := by
    obtain ⟨i, hi⟩ := exists_positive_mass Q
    have hPi : 0 < P.pmf i := lt_of_le_of_ne (P.nonneg i)
      (Ne.symm (fun h => hi.ne' (hQP i h)))
    calc
      0 < P.pmf i * w i := mul_pos hPi (hws i hi)
      _ ≤ Z := Finset.single_le_sum (fun j _ => mul_nonneg (P.nonneg j) (hw j))
        (Finset.mem_univ i)
  change 0 < Z ∧ _
  refine ⟨hZ, ?_⟩
  have hlog : (∑ i, Q.pmf i * Real.log (w i)) = r * ∑ i, Q.pmf i * Real.log (f i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : Q.pmf i = 0
    · simp [hi]
    · have hQi : 0 < Q.pmf i := lt_of_le_of_ne (Q.nonneg i) (Ne.symm hi)
      change Q.pmf i * Real.log ((f i) ^ r) = _
      rw [Real.log_rpow (hs i hQi)]
      ring
  have hb := gibbs_bound P Q hQP w hw hws Z rfl hZ
  rw [hlog] at hb
  apply le_of_mul_le_mul_left _ hr
  convert hb using 1 <;> first | rfl | (field_simp [hr.ne'] <;> ring)

/-- The catalogue's KL ribbon implies the full nonnegative bilinear test. -/
theorem ribbon_implies_full_test (P : ProbDist (X × Y)) (p q : ℝ)
    (hR : inFullHypercontractivityRibbon P p q) :
    let q' := q / (q - 1)
    ∀ (f : X → ℝ) (g : Y → ℝ), (∀ x, 0 ≤ f x) → (∀ y, 0 ≤ g y) →
      ∑ xy : X × Y, P.pmf xy * f xy.1 * g xy.2 ≤
        (∑ x, P.fst.pmf x * (f x) ^ p) ^ (1 / p) *
        (∑ y, P.snd.pmf y * (g y) ^ q') ^ (1 / q') := by
  rcases hR with ⟨hp, hpq, hR⟩
  let r := q / (q - 1)
  have hq : 1 < q := lt_of_lt_of_le hp hpq
  have hr : 0 < r := div_pos (by linarith) (by linarith)
  have hcoeff : 1 / r = 1 - 1 / q := by
    dsimp [r]
    have hq' : q ≠ 0 := by linarith
    have hqm : q - 1 ≠ 0 := by linarith
    field_simp
  dsimp only
  intro f g hf hg
  let w (xy : X × Y) := f xy.1 * g xy.2
  let Z := ∑ xy : X × Y, P.pmf xy * w xy
  let Zx := ∑ x, P.fst.pmf x * (f x) ^ p
  let Zy := ∑ y, P.snd.pmf y * (g y) ^ r
  have hw (xy : X × Y) : 0 ≤ w xy := mul_nonneg (hf xy.1) (hg xy.2)
  simp only [mul_assoc]
  change Z ≤ Zx ^ (1 / p) * Zy ^ (1 / r)
  by_cases hZ : 0 < Z
  · let Q := tilt P w hw hZ
    have hQP : AbsCont Q P := tilt_absCont P w hw hZ
    have hxy (xy : X × Y) (hi : 0 < Q.pmf xy) : 0 < f xy.1 ∧ 0 < g xy.2 :=
      ⟨pos_of_mul_pos_left (tilt_pos P w hw hZ hi) (hg xy.2),
        pos_of_mul_pos_right (tilt_pos P w hw hZ hi) (hf xy.1)⟩
    have hx (x : X) (hi : 0 < Q.fst.pmf x) : 0 < f x := by
      by_contra! h
      have hzero : ∀ y : Y, Q.pmf (x, y) = 0 := by
        intro y
        by_contra hn
        exact (not_lt_of_ge h) (hxy (x, y)
          (lt_of_le_of_ne (Q.nonneg (x, y)) (Ne.symm hn))).1
      apply hi.ne'
      change (∑ y, Q.pmf (x, y)) = 0
      simp [hzero]
    have hy (y : Y) (hi : 0 < Q.snd.pmf y) : 0 < g y := by
      by_contra! h
      have hzero : ∀ x : X, Q.pmf (x, y) = 0 := by
        intro x
        by_contra hn
        exact (not_lt_of_ge h) (hxy (x, y)
          (lt_of_le_of_ne (Q.nonneg (x, y)) (Ne.symm hn))).2
      apply hi.ne'
      change (∑ x, Q.pmf (x, y)) = 0
      simp [hzero]
    obtain ⟨hZx, hGx⟩ := power_gibbs_bound P.fst Q.fst (absCont_fst hQP) f hf hx p (by linarith)
    obtain ⟨hZy, hGy⟩ := power_gibbs_bound P.snd Q.snd (absCont_snd hQP) g hg hy r hr
    have ht := tilt_log P w hw hZ
    dsimp only at ht
    change Real.log 2 * klDivergence Q P =
      (∑ xy : X × Y, Q.pmf xy * Real.log (f xy.1 * g xy.2)) - Real.log Z at ht
    rw [sum_log_prod Q f g (fun xy hi => (hxy xy hi).1) (fun xy hi => (hxy xy hi).2)] at ht
    have hK := hR Q hQP
    rw [← hcoeff] at hK
    have hKbits := mul_le_mul_of_nonneg_left hK (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
    apply (Real.log_le_log_iff hZ
      (mul_pos (Real.rpow_pos_of_pos hZx _) (Real.rpow_pos_of_pos hZy _))).mp
    rw [Real.log_mul (Real.rpow_pos_of_pos hZx _).ne' (Real.rpow_pos_of_pos hZy _).ne',
      Real.log_rpow hZx, Real.log_rpow hZy]
    change (∑ x, Q.fst.pmf x * Real.log (f x)) - (1 / p) * Real.log Zx ≤ _ at hGx
    change (∑ y, Q.snd.pmf y * Real.log (g y)) - (1 / r) * Real.log Zy ≤ _ at hGy
    nlinarith only [ht, hKbits, hGx, hGy]
  · apply le_trans (le_of_not_gt hZ)
    exact mul_nonneg (Real.rpow_nonneg (Finset.sum_nonneg fun x _ =>
      mul_nonneg (P.fst.nonneg x) (Real.rpow_nonneg (hf x) p)) _) (Real.rpow_nonneg
        (Finset.sum_nonneg fun y _ => mul_nonneg (P.snd.nonneg y) (Real.rpow_nonneg (hg y) r)) _)

end HyperProof.Convex

open scoped BigOperators
open OMA.S_itp_hypercontractivity_ribbon_discrete_one_coordinate
open HyperProof.Convex
  (full_test_implies_ribbon ribbon_implies_full_test)

namespace HyperProof

theorem dualExponent_gt_one {p : ℝ} (hp : 1 < p) : 1 < p / (p - 1) := by
  apply (lt_div_iff₀ (sub_pos.mpr hp)).2
  linarith

theorem dualExponent_antitone {p q : ℝ} (hp : 1 < p) (hpq : p ≤ q) :
    q / (q - 1) ≤ p / (p - 1) := by
  have hq : 1 < q := lt_of_lt_of_le hp hpq
  apply (div_le_div_iff₀ (sub_pos.mpr hq) (sub_pos.mpr hp)).2
  linarith

theorem dualExponent_le_two {p : ℝ} (hp : 2 ≤ p) : p / (p - 1) ≤ 2 := by
  apply (div_le_iff₀ (by linarith : 0 < p - 1)).2
  linarith

private theorem dualExponent_involutive {p : ℝ} (hp : 1 < p) :
    (p / (p - 1)) / (p / (p - 1) - 1) = p := by
  have hd : 1 < p / (p - 1) := dualExponent_gt_one hp
  have hp₁ : p - 1 ≠ 0 := (sub_pos.mpr hp).ne'
  have hd₁ : p / (p - 1) - 1 ≠ 0 := (sub_pos.mpr hd).ne'
  field_simp
  ring

variable {m : ℕ} [Nonempty (Fin m)]
variable (hm : 2 ≤ m) {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1)

private theorem bilinear_swap (f g : Fin m → ℝ) :
    (∑ xy : Fin m × Fin m, (qscJoint hm h0 h1).pmf xy * g xy.1 * f xy.2) =
      ∑ xy : Fin m × Fin m, (qscJoint hm h0 h1).pmf xy * f xy.1 * g xy.2 := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type_right]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro x _
  change (ProbDist.uniform : ProbDist (Fin m)).pmf y *
      (qarySC m hm α h0 h1).trans y x * g y * f x =
    ProbDist.uniform.pmf x * (qarySC m hm α h0 h1).trans x y * f x * g y
  simp only [ProbDist.uniform, qsc_symm hm h0 h1 y x]
  ring

/-- Duality for a symmetric channel's bilinear test with the same
restriction on each factor. -/
theorem restricted_test_dual_iff {p q : ℝ} (hp : 1 < p) (_hq : 1 < q)
    (F : (Fin m → ℝ) → Prop) :
    (∀ f g : Fin m → ℝ, (∀ x, 0 ≤ f x) → (∀ y, 0 ≤ g y) → F f → F g →
      (∑ xy : Fin m × Fin m, (qscJoint hm h0 h1).pmf xy * f xy.1 * g xy.2) ≤
        finiteUniformNorm p f * finiteUniformNorm (q / (q - 1)) g) ↔
    (∀ f g : Fin m → ℝ, (∀ x, 0 ≤ f x) → (∀ y, 0 ≤ g y) → F f → F g →
      (∑ xy : Fin m × Fin m, (qscJoint hm h0 h1).pmf xy * f xy.1 * g xy.2) ≤
        finiteUniformNorm (q / (q - 1)) f *
          finiteUniformNorm ((p / (p - 1)) / (p / (p - 1) - 1)) g) := by
  rw [dualExponent_involutive hp]
  constructor <;> intro H f g hf hg hFf hFg
  · rw [← bilinear_swap hm h0 h1 f g, mul_comm]
    exact H g f hg hf hFg hFf
  · rw [← bilinear_swap hm h0 h1 f g, mul_comm]
    exact H g f hg hf hFg hFf

theorem twoValuedTest_dual_iff {p q : ℝ} (hp : 1 < p) (hpq : p ≤ q) :
    passesTwoValuedHCTest (qscJoint hm h0 h1) p q ↔
      passesTwoValuedHCTest (qscJoint hm h0 h1) (q / (q - 1)) (p / (p - 1)) := by
  simpa only [passesTwoValuedHCTest, qscJoint_fst, qscJoint_snd, finiteUniformNorm] using
    restricted_test_dual_iff hm h0 h1 hp (lt_of_lt_of_le hp hpq) IsTwoValued

theorem ribbon_dual_iff {p q : ℝ} (hp : 1 < p) (hpq : p ≤ q) :
    inFullHypercontractivityRibbon (qscJoint hm h0 h1) p q ↔
      inFullHypercontractivityRibbon (qscJoint hm h0 h1) (q / (q - 1)) (p / (p - 1)) := by
  let P := qscJoint hm h0 h1
  have hq : 1 < q := lt_of_lt_of_le hp hpq
  have hd := restricted_test_dual_iff hm h0 h1 hp hq (fun _ => True)
  constructor
  · intro h
    apply full_test_implies_ribbon P _ _ (dualExponent_gt_one hq) (dualExponent_antitone hp hpq)
    dsimp only
    intro f g hf hg
    have hfull := ribbon_implies_full_test P p q h
    have hfun := hd.mp (fun f g hf hg _ _ => by
      simpa only [P, finiteUniformNorm, qscJoint_fst, qscJoint_snd] using hfull f g hf hg)
    simpa only [P, finiteUniformNorm, qscJoint_fst, qscJoint_snd] using hfun f g hf hg trivial trivial
  · intro h
    apply full_test_implies_ribbon P _ _ hp hpq
    dsimp only
    intro f g hf hg
    have hfull := ribbon_implies_full_test P _ _ h
    have hfun := hd.mpr (fun f g hf hg _ _ => by
      simpa only [P, finiteUniformNorm, qscJoint_fst, qscJoint_snd] using hfull f g hf hg)
    simpa only [P, finiteUniformNorm, qscJoint_fst, qscJoint_snd] using hfun f g hf hg trivial trivial

end HyperProof

open scoped BigOperators

namespace HyperProof

variable {m : ℕ}

/-- A function is constant away from the distinguished symbol. -/
def OneCoordinateAt (i : Fin m) (f : Fin m → ℝ) : Prop :=
  ∀ j, j ≠ i → ∀ k, k ≠ i → f j = f k

variable (hm : 2 ≤ m) {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1)
variable [Nonempty (Fin m)]

/-- Operator norm test on inputs constant away from one fixed symbol. -/
def OneCoordinateTest (i : Fin m) (p q : ℝ) : Prop :=
  ∀ f : Fin m → ℝ, (∀ x, 0 ≤ f x) → OneCoordinateAt i f →
    finiteUniformNorm q (qscApply hm h0 h1 f) ≤ finiteUniformNorm p f

/-- Bilinear form of the fixed-coordinate norm test. Both factors may be
restricted to the same distinguished symbol. -/
theorem oneCoordinate_bilinear_iff (i : Fin m) (p q : ℝ) (hq : 1 < q) :
    (∀ f g : Fin m → ℝ, (∀ x, 0 ≤ f x) → (∀ y, 0 ≤ g y) →
      OneCoordinateAt i f → OneCoordinateAt i g →
      (∑ xy : Fin m × Fin m, (qscJoint hm h0 h1).pmf xy * f xy.1 * g xy.2) ≤
        finiteUniformNorm p f * finiteUniformNorm (q / (q - 1)) g) ↔
      OneCoordinateTest hm h0 h1 i p q := by
  have hDual (f : Fin m → ℝ) (hf : OneCoordinateAt i f) :
      OneCoordinateAt i (fun y => (qscApply hm h0 h1 f y) ^ (q - 1)) := by
    intro j hj k hk
    change (qscApply hm h0 h1 f j) ^ (q - 1) = (qscApply hm h0 h1 f k) ^ (q - 1)
    rw [qscApply_eq hm h0 h1 f j, qscApply_eq hm h0 h1 f k, hf j hj k hk]
  simpa only [OneCoordinateTest, finiteUniformNorm, qscJoint_fst, qscJoint_snd] using
    bilinear_iff hm h0 h1 p q hq (OneCoordinateAt i) (OneCoordinateAt i) hDual

/-- Self-adjoint duality preserves the fixed distinguished symbol. -/
theorem oneCoordinateTest_dual_iff (i : Fin m) {p q : ℝ} (hp : 1 < p) (hpq : p ≤ q) :
    OneCoordinateTest hm h0 h1 i p q ↔
      OneCoordinateTest hm h0 h1 i (q / (q - 1)) (p / (p - 1)) := by
  have hq := lt_of_lt_of_le hp hpq
  exact (oneCoordinate_bilinear_iff hm h0 h1 i p q hq).symm.trans
    ((restricted_test_dual_iff hm h0 h1 hp hq (OneCoordinateAt i)).trans
      (oneCoordinate_bilinear_iff hm h0 h1 i _ _ (dualExponent_gt_one hp)))

end HyperProof

open scoped BigOperators

namespace HyperProof

variable {m : ℕ}

/-- Nonnegative mean-one inputs with a fixed exceptional symbol run through
exactly the normalized singleton family. -/
private theorem normalized_singleton (hm : 2 ≤ m) (i : Fin m) (f : Fin m → ℝ)
    (hf : ∀ j, 0 ≤ f j) (hF : OneCoordinateAt i f) (hmean : atomMean f = 1) :
    ∃ t, -1 ≤ t ∧ t ≤ (m : ℝ) - 1 ∧ f = singletonInput i t := by
  have hsum : (∑ j, f j) = (m : ℝ) := by
    simpa only [one_mul] using (div_eq_iff (alphabetSize_pos hm).ne').mp hmean
  have hupper : f i ≤ (m : ℝ) := hsum ▸
    Finset.single_le_sum (fun j _ => hf j) (Finset.mem_univ i)
  refine ⟨f i - 1, by linarith [hf i], by linarith, ?_⟩
  funext j
  by_cases hji : j = i
  · subst j
    simp [singletonInput]
  · have hrepr : f = fun k => if k = i then f i else f j := by
      funext k
      by_cases hk : k = i
      · simp [hk]
      · simpa only [hk, ite_false] using hF k hk j hji
    have heq := fin_sum_singleton hm i (f i) (f j)
    conv_lhs at heq => arg 2; change (fun k => if k = i then f i else f j); rw [← hrepr]
    rw [hsum] at heq
    simp only [singletonInput, hji, ite_false]
    field_simp [(restSize_pos hm).ne']
    nlinarith

variable [Nonempty (Fin m)]

/-- The fixed-coordinate operator test is equivalent to a scalar moment
inequality on the entire closed feasible interval. -/
theorem oneCoordinateTest_iff_scalar (hm : 2 ≤ m) {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1)
    (i : Fin m) {p q : ℝ} (hp : 1 < p) (hpq : p ≤ q) :
    OneCoordinateTest hm h0 h1 i p q ↔
      ∀ t : ℝ, -1 ≤ t → t ≤ (m : ℝ) - 1 →
        oneOutlierMoment ((m : ℝ) - 1) q (eigenvalue m α) t ≤
          (oneOutlierMoment ((m : ℝ) - 1) p 1 t) ^ (q / p) := by
  have hp0 := zero_lt_one.trans hp
  have hq0 := hp0.trans_le hpq
  constructor
  · intro H t hl hu
    apply (singleton_contraction_iff hm h0 h1 i hp0 hq0 hl hu).mp
    apply H _ (singletonInput_nonneg hm i hl hu)
    intro j hj k hk
    simp [singletonInput, hj, hk]
  · intro H
    apply restricted_contraction_of_centered hm h0 h1 hp hpq (OneCoordinateAt i)
    · intro f c hF _ j hj k hk
      exact congrArg (fun s : ℝ => s / c) (hF j hj k hk)
    · intro f hf hF hmean
      obtain ⟨t, hl, hu, rfl⟩ := normalized_singleton hm i f hf hF hmean
      exact (singleton_contraction_iff hm h0 h1 i hp0 hq0 hl hu).mpr (H t hl hu)

end HyperProof

open scoped BigOperators

namespace HyperProof

open OMA.S_itp_hypercontractivity_ribbon_discrete_one_coordinate
open HyperProof.Convex

variable {m : ℕ} [Nonempty (Fin m)]
variable (hm : 2 ≤ m) {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1)

/-- The exact catalogue KL definition is equivalent to the full nonnegative norm test. -/
theorem ribbon_iff_norm (p q : ℝ) (hp : 1 < p) (hpq : p ≤ q) :
    inFullHypercontractivityRibbon (qscJoint hm h0 h1) p q ↔
      ∀ f : Fin m → ℝ, (∀ x, 0 ≤ f x) →
        finiteUniformNorm q (qscApply hm h0 h1 f) ≤ finiteUniformNorm p f := by
  rw [← fullTest_iff hm h0 h1 p q (hp.trans_le hpq)]
  exact ⟨ribbon_implies_full_test _ p q, full_test_implies_ribbon _ p q hp hpq⟩

end HyperProof

namespace HyperProof

open OMA.S_itp_hypercontractivity_ribbon_discrete_one_coordinate
open HyperProof

private theorem ribbon_of_oneCoordinate_on_convex_side {m : ℕ} [Nonempty (Fin m)]
    (hm : 3 ≤ m) {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1)
    (i : Fin m) {p q : ℝ} (hp : 1 < p) (hpq : p ≤ q)
    (hdir : eigenvalue m α ≤ 0 ∨ p ≤ 2)
    (htest : OneCoordinateTest (show 2 ≤ m by omega) h0 h1 i p q) :
    inFullHypercontractivityRibbon (qscJoint (show 2 ≤ m by omega) h0 h1) p q := by
  let h2 : 2 ≤ m := by omega
  apply (ribbon_iff_norm h2 h0 h1 p q hp hpq).mpr
  apply contraction_of_centered h2 h0 h1 hp hpq
  apply centered_contraction_of_singleton hm h0 h1 hp hpq hdir
  intro j t hl hu
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq0 := hp0.trans_le hpq
  apply (singleton_contraction_iff h2 h0 h1 j hp0 hq0 hl hu).mpr
  apply (singleton_contraction_iff h2 h0 h1 i hp0 hq0 hl hu).mp
  apply htest _ (singletonInput_nonneg h2 i hl hu)
  intro j hj k hk
  simp [singletonInput, hj, hk]

/-- For any single fixed symbol, the full KL ribbon equals the norm test on
nonnegative inputs constant away from that symbol. -/
theorem ribbon_iff_oneCoordinate {m : ℕ} [Nonempty (Fin m)] (hm : 3 ≤ m)
    {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) (i : Fin m)
    {p q : ℝ} (hp : 1 < p) (hpq : p ≤ q) :
    inFullHypercontractivityRibbon (qscJoint (show 2 ≤ m by omega) h0 h1) p q ↔
      OneCoordinateTest (show 2 ≤ m by omega) h0 h1 i p q := by
  let h2 : 2 ≤ m := by omega
  constructor
  · intro h f hf _
    exact (ribbon_iff_norm h2 h0 h1 p q hp hpq).mp h f hf
  · intro htest
    by_cases hdir : eigenvalue m α ≤ 0 ∨ p ≤ 2
    · exact ribbon_of_oneCoordinate_on_convex_side hm h0 h1 i hp hpq hdir htest
    · have hp2 : 2 ≤ p := (lt_of_not_ge fun h => hdir (Or.inr h)).le
      apply (ribbon_dual_iff h2 h0 h1 hp hpq).mpr
      exact ribbon_of_oneCoordinate_on_convex_side hm h0 h1 i
        (dualExponent_gt_one (hp.trans_le hpq)) (dualExponent_antitone hp hpq)
        (Or.inr (dualExponent_le_two (hp2.trans hpq)))
        ((oneCoordinateTest_dual_iff h2 h0 h1 i hp hpq).mp htest)

end HyperProof

theorem OMA.solution : type_of% @OMA.S_itp_hypercontractivity_ribbon_discrete_one_coordinate.main := by
  intro m inst hm α h0 h1 i p q hp hpq
  exact HyperProof.ribbon_iff_oneCoordinate hm h0 h1 i hp hpq
