/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Rhone.Diffusion.WrightFisher.Mutation.Relaxation

/-!
# Exact mutation relaxation of expected allele diversity

Source: durrett2008, 7.5, eq. (7.3), p. 254. -/

@[expose] public section
namespace Rhone.Diffusion
open MeasureTheory Filter Topology Set Probability
open scoped NNReal

theorem wfMutation_histMoment_diversity_relaxation
    {theta1 theta2 x : ℝ} (h1 : 0 ≤ theta1) (h2 : 0 ≤ theta2)
    {P : Measure C(ℝ≥0, ℝ)}
    (hP : IsWrightFisherSelectionMutationDiffusionLaw 0 theta1 theta2 x P)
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
  have := hP.isProbabilityMeasure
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
    simpa [M, F] using wfHistMoment_integral_eq_selectionMutation hP S e hS n hu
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
    have hm := wfMutation_histMoment_relaxation h1 h2 hP S e hS hu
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

theorem IsWrightFisherSelectionMutationDiffusionLaw.mutation_diversity
    {theta1 theta2 x : ℝ} (h1 : 0 ≤ theta1) (h2 : 0 ≤ theta2)
    {P : Measure C(ℝ≥0, ℝ)}
    (hP : IsWrightFisherSelectionMutationDiffusionLaw 0 theta1 theta2 x P)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (t : ℝ≥0) :
    let T := theta1 + theta2
    let mu := theta1 / T
    let H := theta1 * theta2 / (T * (1 + T))
    let E1 := Real.exp (-T * t / 2)
    let E2 := Real.exp (-(1 + T) * t)
    (∫ w, w t * (1 - w t) ∂P) =
      H + (x * (1 - x) - H) * E2 +
        (theta2 - theta1) * (x - mu) / (T + 2) * (E1 - E2) := by
  intro T mu H E1 E2
  have := hP.isProbabilityMeasure
  let M : ℕ → ℝ → ℝ := wfHistMoment P ∅ (fun _ => 0)
  have h := wfMutation_histMoment_diversity_relaxation h1 h2 hP ∅ (fun _ => 0)
    (a := 0) (by simp) (t := (t : ℝ)) t.2
  have hstart (n : ℕ) : M n 0 = x ^ n := by
    simp only [M, wfHistMoment, Finset.prod_empty, mul_one, Real.toNNReal_zero]
    rw [integral_congr_ae (g := fun _ => x ^ n) (hP.start.mono fun w hw => by
      rw [hw, clampUnit_of_mem hx])]
    simp
  have hi (n : ℕ) : Integrable (fun w : C(ℝ≥0, ℝ) => clampUnit (w t) ^ n) P := by
    refine Integrable.of_bound (C := 1)
      ((continuous_clampUnit.comp (continuous_eval_const t)).pow n).aestronglyMeasurable
      (Eventually.of_forall fun w => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (clampUnit_mem _).1 _)]
    exact pow_le_one₀ (clampUnit_mem _).1 (clampUnit_mem _).2
  have htime : M 1 t - M 2 t = ∫ w, w t * (1 - w t) ∂P := by
    simp only [M, wfHistMoment, Finset.prod_empty, mul_one, Real.toNNReal_coe]
    rw [← integral_sub (hi 1) (hi 2)]
    exact integral_congr_ae (hP.mem.mono fun w hw => by
      change clampUnit (w t) ^ 1 - clampUnit (w t) ^ 2 = w t * (1 - w t)
      rw [clampUnit_of_mem (hw t)]
      ring)
  simp only [NNReal.coe_zero, sub_zero] at h
  change M 1 t - M 2 t = H * M 0 0 + (M 1 0 - M 2 0 - H * M 0 0) * E2 +
    (theta2 - theta1) * (M 1 0 - mu * M 0 0) / (T + 2) * (E1 - E2) at h
  rw [htime, hstart, hstart, hstart] at h
  convert h using 1
  ring

end Rhone.Diffusion
