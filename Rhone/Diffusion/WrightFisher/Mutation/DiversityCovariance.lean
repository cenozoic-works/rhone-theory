/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Rhone.Diffusion.WrightFisher.Mutation.Diversity
public import Rhone.Diffusion.WrightFisher.Mutation.Covariance

/-!
# Stationary covariance of allele diversity -/

@[expose] public section
namespace Rhone.Diffusion
open MeasureTheory Filter Topology Set Probability
open scoped NNReal

theorem wfMutation_initialLaw_histMoment_diversity_relaxation
    {theta1 theta2 : ℝ} (h1 : 0 ≤ theta1) (h2 : 0 ≤ theta2)
    {mu0 : Measure ℝ} {P : Measure C(ℝ≥0, ℝ)}
    (hP : IsWrightFisherSelectionMutationInitialLaw 0 theta1 theta2 mu0 P)
    (S : Finset ℝ≥0) (e : ℝ≥0 → ℕ) {a : ℝ≥0}
    (hS : ∀ u ∈ S, u ≤ a) {t : ℝ} (ht : (a : ℝ) ≤ t) :
    let T := theta1 + theta2
    let mu := theta1 / T
    let H := theta1 * theta2 / (T * (1 + T))
    let E1 := Real.exp (-T * (t - a) / 2)
    let E2 := Real.exp (-(1 + T) * (t - a))
    wfHistMoment P S e 1 t - wfHistMoment P S e 2 t =
      H * wfHistMoment P S e 0 a +
        (wfHistMoment P S e 1 a - wfHistMoment P S e 2 a -
          H * wfHistMoment P S e 0 a) * E2 +
        (theta2 - theta1) *
          (wfHistMoment P S e 1 a - mu * wfHistMoment P S e 0 a) / (T + 2) *
          (E1 - E2) := by
  intro T mu H E1 E2
  have := hP.1
  let M : ℕ → ℝ → ℝ := wfHistMoment P S e
  let c : ℝ := M 0 a
  let B : ℝ := 1 + T
  let L : ℝ := T / 2
  let d : ℝ := (theta2 - theta1) / 2
  let q : ℝ := mu * c
  let K : ℝ := H * c
  let D : ℝ → ℝ := fun u => M 1 u - M 2 u
  let k : ℝ := (theta2 - theta1) * (M 1 a - q) / (T + 2)
  have hT : 0 ≤ T := add_nonneg h1 h2
  have hB : 0 < B := by dsimp [B]; linarith
  have hden : T + 2 ≠ 0 := ne_of_gt (by linarith)
  have hzero (u : ℝ) : M 0 u = c := by simp only [M, c, wfHistMoment, pow_zero, one_mul]
  have hK : B * K = theta1 / 2 * c + d * q := by
    by_cases hz : T = 0
    · have hz1 : theta1 = 0 := by change theta1 + theta2 = 0 at hz; linarith
      have hz2 : theta2 = 0 := by change theta1 + theta2 = 0 at hz; linarith
      simp [B, K, H, d, q, mu, hz1, hz2]
    · dsimp [B, K, H, d, q, mu]
      field_simp [hz, ne_of_gt hB]
      dsimp [T]
      ring
  have hk : (B - L) * k = d * (M 1 a - q) := by
    dsimp [B, L, k, d]
    field_simp [hden]
    ring
  have hMc (n : ℕ) : Continuous (M n) := continuous_wfHistMoment P S e n
  let F : ℕ → ℝ → ℝ := fun n u =>
    (wfMomentRate n + (n : ℝ) * theta1 / 2) * (M (n - 1) u - M n u) -
      (n : ℝ) * theta2 / 2 * M n u
  have hFc (n : ℕ) : Continuous (F n) := by dsimp [F]; fun_prop
  have hint (n : ℕ) (u : ℝ) (hu : (a : ℝ) ≤ u) :
      M n u = M n a + ∫ v in (a : ℝ)..u, F n v := by
    simpa [M, F] using wfHistMoment_integral_eq_initialLaw hP S e hS n hu
  have hderiv (n : ℕ) (u : ℝ) (hu : (a : ℝ) ≤ u) :
      HasDerivWithinAt (M n) (F n u) (Ici u) u := by
    have hd : HasDerivWithinAt (fun z => M n a + ∫ v in (a : ℝ)..z, F n v)
        (F n u) (Ici u) u :=
      (((hFc n).integral_hasStrictDerivAt a u).hasDerivAt.const_add
        (M n a)).hasDerivWithinAt
    exact hd.congr_of_mem (fun z hz => hint n z (hu.trans hz)) self_mem_Ici
  have hDderiv (u : ℝ) (hu : (a : ℝ) ≤ u) :
      HasDerivWithinAt D (theta1 / 2 * c + d * M 1 u - B * D u) (Ici u) u := by
    convert (hderiv 1 u hu).sub (hderiv 2 u hu) using 1
    simp only [F, wfMomentRate, Nat.cast_one, Nat.cast_ofNat, Nat.reduceSub,
      sub_self, mul_zero, zero_div, zero_add, one_mul, hzero]
    dsimp [D, B, d, T]
    ring
  have hmean (u : ℝ) (hu : (a : ℝ) ≤ u) :
      M 1 u = q + (M 1 a - q) * Real.exp (-L * (u - a)) := by
    have hm := wfMutation_initialLaw_histMoment_relaxation h1 h2 hP S e hS hu
    convert hm using 1
    dsimp [q, L, T, mu, c, M]
    ring_nf
  let g : ℝ → ℝ := fun u => K + (D a - K) * Real.exp (-B * (u - a)) +
    k * (Real.exp (-L * (u - a)) - Real.exp (-B * (u - a)))
  have hg : Continuous g := by dsimp [g]; fun_prop
  have hgderiv (u : ℝ) (hu : (a : ℝ) ≤ u) :
      HasDerivAt g (theta1 / 2 * c + d * M 1 u - B * g u) u := by
    have hE1 := (((hasDerivAt_id u).sub_const (a : ℝ)).const_mul (-L)).exp
    have hE2 := (((hasDerivAt_id u).sub_const (a : ℝ)).const_mul (-B)).exp
    convert ((hE2.const_mul (D a - K)).const_add K).add
      ((hE1.sub hE2).const_mul k) using 1
    · rfl
    · rw [hmean u hu]
      dsimp [g]
      nlinarith [hK, congrArg (fun z : ℝ => z * Real.exp (-L * (u - a))) hk]
  let f : ℝ → ℝ := fun u => D u - g u
  have hf : Continuous f := ((hMc 1).sub (hMc 2)).sub hg
  have hfderiv (u : ℝ) (hu : u ∈ Ico (a : ℝ) t) :
      HasDerivWithinAt f (-B * f u) (Ici u) u := by
    convert (hDderiv u hu.1).sub (hgderiv u hu.1).hasDerivWithinAt using 1
    dsimp [f]
    ring
  have hfzero : f a = 0 := by simp [f, g]
  have hbound (u : ℝ) (_hu : u ∈ Ico (a : ℝ) t) :
      ‖-B * f u‖ ≤ |B| * ‖f u‖ := by
    simp only [norm_mul, norm_neg, Real.norm_eq_abs]
    exact le_rfl
  have heq := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
    hf.continuousOn hfderiv hfzero hbound t ⟨ht, le_rfl⟩
  have hfinal : D t = g t := sub_eq_zero.mp heq
  convert hfinal using 1
  dsimp [D, g, K, k, q, B, L, E1, E2, c, M]
  ring_nf

theorem IsWrightFisherSelectionMutationInitialLaw.mutation_stationary_moment_recurrence
    {theta1 theta2 : ℝ} {mu0 : Measure ℝ} {P : Measure C(ℝ≥0, ℝ)}
    (hP : IsWrightFisherSelectionMutationInitialLaw 0 theta1 theta2 mu0 P)
    (hstat : ∀ u : ℝ≥0, P.map (fun w => w u) = mu0) (n : ℕ) (u : ℝ≥0) :
    ((n : ℝ) + theta1 + theta2) * wfHistMoment P ∅ (fun _ => 0) (n + 1) u =
      ((n : ℝ) + theta1) * wfHistMoment P ∅ (fun _ => 0) n u := by
  have := hP.1
  let M : ℕ → ℝ → ℝ := wfHistMoment P ∅ (fun _ => 0)
  have hmarg (n : ℕ) (u : ℝ) :
      M n u = ∫ z, clampUnit z ^ n ∂mu0 := by
    dsimp [M, wfHistMoment]
    simp only [mul_one]
    rw [← hstat u.toNNReal, integral_map (f := fun z : ℝ => clampUnit z ^ n)
      (continuous_eval_const u.toNNReal).aemeasurable
      (continuous_clampUnit.pow n).aestronglyMeasurable]
  have hmoment (n : ℕ) (u : ℝ) : M n u = M n 0 := (hmarg n u).trans (hmarg n 0).symm
  have hrec (n : ℕ) :
      (wfMomentRate n + (n : ℝ) * theta1 / 2) * (M (n - 1) 0 - M n 0) -
        (n : ℝ) * theta2 / 2 * M n 0 = 0 := by
    have hr := wfHistMoment_integral_eq_initialLaw hP ∅ (fun _ => 0)
      (u0 := 0) (by simp) n (t := 1) (by norm_num)
    change M n 1 = M n 0 + ∫ u in (0 : ℝ)..1,
      (wfMomentRate n + (n : ℝ) * theta1 / 2) * (M (n - 1) u - M n u) +
        (-0) * (n : ℝ) * (M (n + 1) u - M n u) -
        (n : ℝ) * theta2 / 2 * M n u at hr
    simp only [hmoment, neg_zero, zero_mul, add_zero,
      intervalIntegral.integral_const, sub_zero, one_smul] at hr
    linarith
  change ((n : ℝ) + theta1 + theta2) * M (n + 1) u =
    ((n : ℝ) + theta1) * M n u
  simp only [hmoment]
  have hr := hrec (n + 1)
  have hfactor : ((n : ℝ) + 1) / 2 *
      (((n : ℝ) + theta1) * (M n 0 - M (n + 1) 0) - theta2 * M (n + 1) 0) = 0 := by
    convert hr using 1
    simp only [wfMomentRate, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
    ring
  have hn : (n : ℝ) + 1 ≠ 0 := ne_of_gt (by positivity)
  have hh := (mul_eq_zero.mp hfactor).resolve_left (div_ne_zero hn (by norm_num))
  nlinarith [hh]

theorem IsWrightFisherSelectionMutationInitialLaw.mutation_stationary_diversity_covariance
    {theta1 theta2 : ℝ} (h1 : 0 < theta1) (h2 : 0 < theta2)
    {mu0 : Measure ℝ} {P : Measure C(ℝ≥0, ℝ)}
    (hP : IsWrightFisherSelectionMutationInitialLaw 0 theta1 theta2 mu0 P)
    (hstat : ∀ u : ℝ≥0, P.map (fun w => w u) = mu0)
    (s t : ℝ≥0) (hst : s ≤ t) :
    let T := theta1 + theta2
    let H := theta1 * theta2 / (T * (1 + T))
    let A := theta1 * theta2 * (theta1 - theta2) ^ 2 /
      (T ^ 2 * (1 + T) * (T + 2) ^ 2)
    let B := 2 * theta1 * theta2 * (theta1 + 1) * (theta2 + 1) /
      (T * (1 + T) ^ 2 * (T + 2) ^ 2 * (T + 3))
    (∫ w, (w s * (1 - w s) - H) * (w t * (1 - w t) - H) ∂P) =
      A * Real.exp (-T * ((t : ℝ) - s) / 2) +
        B * Real.exp (-(1 + T) * ((t : ℝ) - s)) := by
  intro T H A B
  have := hP.1
  let mu : ℝ := theta1 / T
  let M : ℕ → ℝ → ℝ := wfHistMoment P ∅ (fun _ => 0)
  let m : ℕ → ℝ := fun n => M n s
  let E1 : ℝ := Real.exp (-T * ((t : ℝ) - s) / 2)
  let E2 : ℝ := Real.exp (-(1 + T) * ((t : ℝ) - s))
  have hT : 0 < T := add_pos h1 h2
  have hn (n : ℕ) : 0 < (n : ℝ) + T := add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) hT
  have hmarg (n : ℕ) (u : ℝ) : M n u = ∫ z, clampUnit z ^ n ∂mu0 := by
    dsimp [M, wfHistMoment]
    simp only [mul_one]
    rw [← hstat u.toNNReal, integral_map (f := fun z : ℝ => clampUnit z ^ n)
      (continuous_eval_const u.toNNReal).aemeasurable
      (continuous_clampUnit.pow n).aestronglyMeasurable]
  have hmoment (n : ℕ) (u : ℝ) : M n u = m n := (hmarg n u).trans (hmarg n s).symm
  have hzero : m 0 = 1 := by simp [m, M, wfHistMoment]
  have hstep (n : ℕ) : m (n + 1) = ((n : ℝ) + theta1) * m n / ((n : ℝ) + T) := by
    apply (eq_div_iff (ne_of_gt (hn n))).mpr
    have hr := hP.mutation_stationary_moment_recurrence hstat n s
    change ((n : ℝ) + theta1 + theta2) * m (n + 1) = ((n : ℝ) + theta1) * m n at hr
    dsimp [T]
    nlinarith [hr]
  have hm1 : m 1 = theta1 / T := by simpa [hzero] using hstep 0
  have hm2 : m 2 = theta1 * (theta1 + 1) / (T * (T + 1)) := by
    rw [show m 2 = (1 + theta1) * m 1 / (1 + T) by simpa using hstep 1, hm1]
    field_simp [ne_of_gt hT, ne_of_gt (hn 1)]
    ring
  have hm3 : m 3 = theta1 * (theta1 + 1) * (theta1 + 2) /
      (T * (T + 1) * (T + 2)) := by
    rw [show m 3 = (2 + theta1) * m 2 / (2 + T) by simpa using hstep 2, hm2]
    field_simp [ne_of_gt hT, ne_of_gt (hn 1), ne_of_gt (hn 2)]
    ring
  have hm4 : m 4 = theta1 * (theta1 + 1) * (theta1 + 2) * (theta1 + 3) /
      (T * (T + 1) * (T + 2) * (T + 3)) := by
    rw [show m 4 = (3 + theta1) * m 3 / (3 + T) by simpa using hstep 3, hm3]
    field_simp [ne_of_gt hT, ne_of_gt (hn 1), ne_of_gt (hn 2), ne_of_gt (hn 3)]
    ring
  have hH : m 1 - m 2 = H := by
    rw [hm1, hm2]
    dsimp [H]
    field_simp [ne_of_gt hT, ne_of_gt (hn 1)]
    dsimp [T]
    ring
  have hslow : (theta2 - theta1) * (m 2 - m 3 - mu * H) / (T + 2) = A := by
    rw [hm2, hm3]
    dsimp [mu, H, A]
    field_simp [ne_of_gt hT, ne_of_gt (hn 1), ne_of_gt (hn 2)]
    dsimp [T]
    ring
  have hvar : m 2 - 2 * m 3 + m 4 - H ^ 2 = A + B := by
    rw [hm2, hm3, hm4]
    dsimp [H, A, B]
    field_simp [ne_of_gt hT, ne_of_gt (hn 1), ne_of_gt (hn 2), ne_of_gt (hn 3)]
    dsimp [T]
    ring
  let X : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ := fun u w => clampUnit (w u)
  let Y : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ := fun u w => X u w * (1 - X u w)
  have hi (u v : ℝ≥0) (n k : ℕ) :
      Integrable (fun w : C(ℝ≥0, ℝ) => X u w ^ n * X v w ^ k) P := by
    refine Integrable.of_bound (C := 1)
      ((((continuous_clampUnit.comp (continuous_eval_const u)).pow n).mul
        ((continuous_clampUnit.comp (continuous_eval_const v)).pow k)).aestronglyMeasurable)
      (Eventually.of_forall fun w => ?_)
    have hp (u : ℝ≥0) (j : ℕ) : X u w ^ j ∈ Icc (0 : ℝ) 1 :=
      ⟨pow_nonneg (clampUnit_mem _).1 _,
        pow_le_one₀ (clampUnit_mem _).1 (clampUnit_mem _).2⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hp u n).1 (hp v k).1)]
    calc X u w ^ n * X v w ^ k ≤ 1 * 1 :=
        mul_le_mul (hp u n).2 (hp v k).2 (hp v k).1 zero_le_one
      _ = 1 := one_mul 1
  have hiY (u : ℝ≥0) : Integrable (Y u) P := by
    have hh := (hi u u 1 0).sub (hi u u 2 0)
    convert hh using 1
    funext w; dsimp [Y]; ring
  have hiYP (k : ℕ) : Integrable (fun w => Y t w * X s w ^ k) P := by
    convert (hi t s 1 k).sub (hi t s 2 k) using 1
    funext w; dsimp [Y]; ring
  have hstart (k n : ℕ) : wfHistMoment P {s} (fun _ => k) n s = m (n + k) := by
    change _ = M (n + k) s
    simp only [M, wfHistMoment, Finset.prod_singleton, Finset.prod_empty, mul_one,
      Real.toNNReal_coe, pow_add]
  have hhist (k : ℕ) : wfHistMoment P {s} (fun _ => k) 1 t -
      wfHistMoment P {s} (fun _ => k) 2 t = ∫ w, Y t w * X s w ^ k ∂P := by
    simp only [wfHistMoment, Finset.prod_singleton, Real.toNNReal_coe]
    rw [← integral_sub (f := fun w : C(ℝ≥0, ℝ) => X t w ^ 1 * X s w ^ k)
      (g := fun w : C(ℝ≥0, ℝ) => X t w ^ 2 * X s w ^ k) (hi t s 1 k) (hi t s 2 k)]
    congr 1; funext w; dsimp [Y, X]; ring
  have hcross (k : ℕ) : (∫ w, Y t w * X s w ^ k ∂P) = H * m k +
      (m (1 + k) - m (2 + k) - H * m k) * E2 +
        (theta2 - theta1) * (m (1 + k) - mu * m k) / (T + 2) * (E1 - E2) := by
    have hr := wfMutation_initialLaw_histMoment_diversity_relaxation h1.le h2.le hP
      {s} (fun _ => k) (a := s) (by simp) (t := (t : ℝ)) (NNReal.coe_le_coe.mpr hst)
    change wfHistMoment P {s} (fun _ => k) 1 t -
      wfHistMoment P {s} (fun _ => k) 2 t = _ at hr
    rw [hhist, hstart, hstart, hstart] at hr
    convert hr using 1
    dsimp [H, E1, E2, mu, T]
    ring_nf
  have hiYY : Integrable (fun w => Y t w * Y s w) P := by
    convert (hiYP 1).sub (hiYP 2) using 1
    funext w; dsimp [Y]; ring
  have hYY : (∫ w, Y t w * Y s w ∂P) =
      (∫ w, Y t w * X s w ^ 1 ∂P) - ∫ w, Y t w * X s w ^ 2 ∂P := by
    rw [← integral_sub (μ := P) (f := fun w : C(ℝ≥0, ℝ) => Y t w * X s w ^ 1)
      (g := fun w : C(ℝ≥0, ℝ) => Y t w * X s w ^ 2) (hiYP 1) (hiYP 2)]
    congr 1; funext w; dsimp [Y]; ring
  have hYmean (u : ℝ≥0) : (∫ w, Y u w ∂P) = H := by
    have he : (fun w => Y u w) = fun w => X u w ^ 1 - X u w ^ 2 := by
      funext w; dsimp [Y]; ring
    rw [he, integral_sub]
    · have e1 : (∫ w, X u w ^ 1 ∂P) = M 1 u := by simp [M, wfHistMoment, X]
      have e2 : (∫ w, X u w ^ 2 ∂P) = M 2 u := by simp [M, wfHistMoment, X]
      rw [e1, e2]
      simp only [hmoment]
      exact hH
    · simpa using hi u u 1 0
    · simpa using hi u u 2 0
  have hcenter : (∫ w, (w s * (1 - w s) - H) *
      (w t * (1 - w t) - H) ∂P) = (∫ w, Y t w * Y s w ∂P) - H ^ 2 := by
    have hae : ∀ᵐ w ∂P, (w s * (1 - w s) - H) * (w t * (1 - w t) - H) =
        Y t w * Y s w - H * Y s w - H * Y t w + H ^ 2 := by
      filter_upwards [hP.2.2.1] with w hw
      dsimp [Y, X]
      rw [clampUnit_of_mem (hw s), clampUnit_of_mem (hw t)]
      ring
    have hsi : Integrable (fun w => H * Y s w) P := (hiY s).const_mul H
    have hti : Integrable (fun w => H * Y t w) P := (hiY t).const_mul H
    have hsubi : Integrable (fun w => Y t w * Y s w - H * Y s w) P := hiYY.sub hsi
    have hdifi : Integrable (fun w => Y t w * Y s w - H * Y s w - H * Y t w) P :=
      hsubi.sub hti
    rw [integral_congr_ae hae, integral_add (μ := P)
      (f := fun w : C(ℝ≥0, ℝ) => Y t w * Y s w - H * Y s w - H * Y t w)
      (g := fun _ : C(ℝ≥0, ℝ) => H ^ 2) hdifi (integrable_const (μ := P) (H ^ 2)),
      integral_sub (μ := P) (f := fun w : C(ℝ≥0, ℝ) => Y t w * Y s w - H * Y s w)
        (g := fun w : C(ℝ≥0, ℝ) => H * Y t w) hsubi hti,
      integral_sub (μ := P) (f := fun w : C(ℝ≥0, ℝ) => Y t w * Y s w)
        (g := fun w : C(ℝ≥0, ℝ) => H * Y s w) hiYY hsi,
      integral_const_mul, integral_const_mul, hYmean, hYmean]
    simp only [integral_const, probReal_univ, one_smul]
    ring
  rw [hcenter, hYY, hcross 1, hcross 2]
  norm_num only [Nat.reduceAdd]
  calc
    H * m 1 + (m 2 - m 3 - H * m 1) * E2 +
        (theta2 - theta1) * (m 2 - mu * m 1) / (T + 2) * (E1 - E2) -
        (H * m 2 + (m 3 - m 4 - H * m 2) * E2 +
          (theta2 - theta1) * (m 3 - mu * m 2) / (T + 2) * (E1 - E2)) - H ^ 2 =
      (m 2 - 2 * m 3 + m 4 - H ^ 2) * E2 +
        (theta2 - theta1) * (m 2 - m 3 - mu * H) / (T + 2) * (E1 - E2) := by
          rw [← hH]
          ring
    _ = (A + B) * E2 + A * (E1 - E2) := by rw [hvar, hslow]
    _ = _ := by dsimp [E1, E2]; ring

theorem wrightFisherMutation_stationaryDiversityCovarianceLaw_exists
    {theta1 theta2 : ℝ} (h1 : 0 < theta1) (h2 : 0 < theta2) :
    let T := theta1 + theta2
    let mu := theta1 / T
    let H := theta1 * theta2 / (T * (1 + T))
    let A := theta1 * theta2 * (theta1 - theta2) ^ 2 /
      (T ^ 2 * (1 + T) * (T + 2) ^ 2)
    let B := 2 * theta1 * theta2 * (theta1 + 1) * (theta2 + 1) /
      (T * (1 + T) ^ 2 * (T + 2) ^ 2 * (T + 3))
    ∃ P : Measure C(ℝ≥0, ℝ),
      IsWrightFisherSelectionMutationInitialLaw 0 theta1 theta2
        (ProbabilityTheory.betaMeasure theta1 theta2) P ∧
      (∀ u : ℝ≥0, P.map (fun w => w u) =
        ProbabilityTheory.betaMeasure theta1 theta2) ∧
      (∀ a : ℝ≥0, P.map (wfSMShiftPath a) = P) ∧
      (∀ s t : ℝ≥0, s ≤ t →
        (∫ w, (w s - mu) * (w t - mu) ∂P) =
          theta1 * theta2 / (T ^ 2 * (1 + T)) *
            Real.exp (-T * ((t : ℝ) - s) / 2)) ∧
      ∀ s t : ℝ≥0, s ≤ t →
        (∫ w, (w s * (1 - w s) - H) * (w t * (1 - w t) - H) ∂P) =
          A * Real.exp (-T * ((t : ℝ) - s) / 2) +
            B * Real.exp (-(1 + T) * ((t : ℝ) - s)) := by
  intro T mu H A B
  obtain ⟨P, hP, hmarg, hshift, hcov⟩ := wrightFisherMutation_stationaryCovarianceLaw_exists h1 h2
  refine ⟨P, hP, hmarg, hshift, ?_, ?_⟩
  · intro s t hst
    simpa [T, mu, add_assoc] using hcov s t hst
  · intro s t hst
    exact hP.mutation_stationary_diversity_covariance h1 h2 hmarg s t hst

end Rhone.Diffusion
