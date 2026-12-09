/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Rhone.Diffusion.WrightFisher.Selection.MutationMoments

/-!
# Exact mutation relaxation of Wright–Fisher histories

Source: durrett2008, 7.5, eq. (7.3), p. 254. -/

@[expose] public section

namespace Rhone.Diffusion

open MeasureTheory Filter Topology Set Probability
open scoped NNReal

theorem wfMutation_histMoment_relaxation
    {theta1 theta2 x : ℝ} (h1 : 0 ≤ theta1) (h2 : 0 ≤ theta2)
    {P : Measure C(ℝ≥0, ℝ)}
    (hP : IsWrightFisherSelectionMutationDiffusionLaw 0 theta1 theta2 x P)
    (S : Finset ℝ≥0) (e : ℝ≥0 → ℕ) {a : ℝ≥0}
    (hS : ∀ u ∈ S, u ≤ a) {t : ℝ} (ht : (a : ℝ) ≤ t) :
    wfHistMoment P S e 1 t =
      wfHistMoment P S e 1 a * Real.exp (-(theta1 + theta2) * (t - a) / 2) +
        theta1 / (theta1 + theta2) * wfHistMoment P S e 0 a *
          (1 - Real.exp (-(theta1 + theta2) * (t - a) / 2)) := by
  have := hP.isProbabilityMeasure
  let M : ℝ → ℝ := wfHistMoment P S e 1
  let c : ℝ := wfHistMoment P S e 0 a
  let B : ℝ := (theta1 + theta2) / 2
  let q : ℝ := theta1 / (theta1 + theta2) * c
  have hM : Continuous M := continuous_wfHistMoment P S e 1
  have hzero (u : ℝ) : wfHistMoment P S e 0 u = c := by
    simp only [wfHistMoment, pow_zero, one_mul, c]
  have hq : B * q = theta1 / 2 * c := by
    by_cases hz : theta1 + theta2 = 0
    · have hz1 : theta1 = 0 := by linarith
      simp [B, q, hz1]
    · dsimp [B, q]
      field_simp
  let G : ℝ → ℝ := fun u => theta1 / 2 * (c - M u) - theta2 / 2 * M u
  have hGc : Continuous G := by dsimp [G]; fun_prop
  have hint (u : ℝ) (hu : (a : ℝ) ≤ u) : M u = M a + ∫ v in (a : ℝ)..u, G v := by
    simpa [M, G, hzero, wfMomentRate] using
      wfHistMoment_integral_eq_selectionMutation hP S e hS 1 hu
  have hderiv (u : ℝ) (hu : (a : ℝ) ≤ u) :
      HasDerivWithinAt M (B * (q - M u)) (Ici u) u := by
    have hd : HasDerivWithinAt (fun z => M a + ∫ v in (a : ℝ)..z, G v)
        (G u) (Ici u) u :=
      ((hGc.integral_hasStrictDerivAt a u).hasDerivAt.const_add (M a)).hasDerivWithinAt
    have he : G u = B * (q - M u) := by dsimp [G, B] at *; nlinarith [hq]
    rw [← he]
    exact hd.congr_of_mem (fun z hz => hint z (hu.trans hz)) self_mem_Ici
  let g : ℝ → ℝ := fun u =>
    M a * Real.exp (-B * (u - a)) + q * (1 - Real.exp (-B * (u - a)))
  have hg : Continuous g := by dsimp [g]; fun_prop
  have hgderiv (u : ℝ) : HasDerivAt g (B * (q - g u)) u := by
    have hd := (((hasDerivAt_id u).sub_const (a : ℝ)).const_mul (-B)).exp
    convert (hd.const_mul (M a)).add ((hd.const_sub 1).const_mul q) using 1
    · rfl
    · dsimp [g]; ring_nf
  let f : ℝ → ℝ := fun u => M u - g u
  have hf : Continuous f := hM.sub hg
  have hfderiv (u : ℝ) (hu : u ∈ Ico (a : ℝ) t) :
      HasDerivWithinAt f (-B * f u) (Ici u) u := by
    convert (hderiv u hu.1).sub (hgderiv u).hasDerivWithinAt using 1
    dsimp [f]
    ring_nf
  have hfzero : f a = 0 := by simp [f, g]
  have hbound (u : ℝ) (_hu : u ∈ Ico (a : ℝ) t) :
      ‖-B * f u‖ ≤ |B| * ‖f u‖ := by
    simp only [norm_mul, norm_neg, Real.norm_eq_abs]
    exact le_rfl
  have heq := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
    hf.continuousOn hfderiv hfzero hbound t ⟨ht, le_rfl⟩
  have hfinal : M t = g t := sub_eq_zero.mp heq
  convert hfinal using 1
  dsimp [M, g, B, q, c]
  ring_nf

theorem IsWrightFisherSelectionMutationDiffusionLaw.mutation_mean
    {theta1 theta2 x : ℝ} (h1 : 0 ≤ theta1) (h2 : 0 ≤ theta2)
    {P : Measure C(ℝ≥0, ℝ)}
    (hP : IsWrightFisherSelectionMutationDiffusionLaw 0 theta1 theta2 x P)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (t : ℝ≥0) :
    (∫ w, w t ∂P) = x * Real.exp (-(theta1 + theta2) * t / 2) +
      theta1 / (theta1 + theta2) *
        (1 - Real.exp (-(theta1 + theta2) * t / 2)) := by
  have := hP.isProbabilityMeasure
  have h := wfMutation_histMoment_relaxation h1 h2 hP ∅ (fun _ => 0)
    (a := 0) (by simp) (t := (t : ℝ)) t.2
  have htime : wfHistMoment P ∅ (fun _ => 0) 1 t = ∫ w, w t ∂P := by
    simp only [wfHistMoment, Finset.prod_empty, mul_one, pow_one, Real.toNNReal_coe]
    exact integral_congr_ae (hP.mem.mono fun w hw => clampUnit_of_mem (hw t))
  have hstart : wfHistMoment P ∅ (fun _ => 0) 1 0 = x := by
    simp only [wfHistMoment, Finset.prod_empty, mul_one, pow_one, Real.toNNReal_zero]
    rw [integral_congr_ae (g := fun _ => x) (hP.start.mono fun w hw => by
      rw [hw, clampUnit_of_mem hx])]
    simp
  have hzero : wfHistMoment P ∅ (fun _ => 0) 0 0 = 1 := by simp [wfHistMoment]
  simpa only [htime, NNReal.coe_zero, hstart, hzero, sub_zero, mul_one] using h

end Rhone.Diffusion
