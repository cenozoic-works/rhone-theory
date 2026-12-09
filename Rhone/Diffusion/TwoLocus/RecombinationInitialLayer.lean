/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Rhone.Diffusion.TwoLocus.RecombinationInitialLayerBound
public import Rhone.Diffusion.TwoLocus.LinkageEquilibrium
public import Rhone.Diffusion.PathSpace.TerminalObservableWeakConvergence

/-! # Actual neutral rapid-recombination initial layer. -/

@[expose] public section
namespace Rhone.Diffusion
open MeasureTheory MvPolynomial Filter Topology Set Finset
open scoped NNReal BoundedContinuousFunction Matrix

/-- Source: durrett2008, Thm 8.8, pp. 324–325; durrett2008, Thm 8.9, eq. (8.9), pp. 326–327. -/
theorem twoLocus_neutral_recombination_initialLayer_kernel_exists :
    let Phi : ℝ≥0 → (Fin 2 × Fin 2 → ℝ) → Fin 2 × Fin 2 → ℝ :=
      fun s z g => Real.exp (-(s : ℝ)) * z g +
        (1 - Real.exp (-(s : ℝ))) * (∑ b, z (g.1, b)) * (∑ a, z (a, g.2))
    ∃ K : ProbabilityTheory.Kernel (ℝ≥0 × gameteSimplex 2 2)
        C(ℝ≥0, Fin 2 × Fin 2 → ℝ),
      (∀ rho : ℝ≥0, ∀ z0 : gameteSimplex 2 2,
        IsProbabilityMeasure (K (rho, z0)) ∧
        (∀ᵐ w ∂K (rho, z0), w 0 = (z0 : Fin 2 × Fin 2 → ℝ)) ∧
        (∀ᵐ w ∂K (rho, z0), ∀ u : ℝ≥0, w u ∈ gameteSimplex 2 2) ∧
        (∀ f : MvPolynomial (Fin 2 × Fin 2) ℝ,
          ∀ s t : ℝ≥0, s ≤ t →
          ∀ (k : ℕ) (r : Fin k → ℝ≥0), (∀ l, r l ≤ s) →
          ∀ h : (Fin k → Fin 2 × Fin 2 → ℝ) →ᵇ ℝ,
            (∫ w, (MvPolynomial.eval (w t) f - MvPolynomial.eval (w s) f -
              ∫ u in (s : ℝ)..t, MvPolynomial.eval (w u.toNNReal)
                (twoLocusGenerator 0 0 (rho : ℝ) (fun _ => (1 / 2 : ℝ))
                  (fun _ => (1 / 2 : ℝ)) (0 : Fin 2) 0 f)) *
                h (fun l => w (r l)) ∂K (rho, z0)) = 0)) ∧
      (∀ rho : ℝ≥0, 0 < rho → ∀ z0 : gameteSimplex 2 2, ∀ s : ℝ≥0,
        Integrable (fun w => ∑ g : Fin 2 × Fin 2,
          (w (((s : ℝ) / (rho : ℝ)).toNNReal) g -
            Phi s (z0 : Fin 2 × Fin 2 → ℝ) g) ^ 2) (K (rho, z0)) ∧
        (∫ w, (∑ g : Fin 2 × Fin 2,
          (w (((s : ℝ) / (rho : ℝ)).toNNReal) g -
            Phi s (z0 : Fin 2 × Fin 2 → ℝ) g) ^ 2) ∂K (rho, z0)) ≤
              23 * (s : ℝ) / (rho : ℝ)) ∧
      (∀ U : ℝ≥0, ∀ eps : ℝ, 0 < eps →
        ∀ᶠ rho : ℝ≥0 in Filter.atTop, ∀ z0 : gameteSimplex 2 2,
          ∀ s : ℝ≥0, s ≤ U →
            (∫ w, (∑ g : Fin 2 × Fin 2,
              (w (((s : ℝ) / (rho : ℝ)).toNNReal) g -
                Phi s (z0 : Fin 2 × Fin 2 → ℝ) g) ^ 2) ∂K (rho, z0)) < eps) ∧
      (∀ z0 : gameteSimplex 2 2, ∀ k : ℕ, ∀ r : Fin k → ℝ≥0,
        ∀ F : (Fin k → Fin 2 × Fin 2 → ℝ) →ᵇ ℝ,
          Filter.Tendsto
            (fun rho : ℝ≥0 => ∫ w,
              F (fun l => w (((r l : ℝ) / (rho : ℝ)).toNNReal)) ∂K (rho, z0))
            Filter.atTop (𝓝 (F (fun l => Phi (r l) (z0 : Fin 2 × Fin 2 → ℝ))))) := by
  classical
  let G := Fin 2 × Fin 2
  let E := C(ℝ≥0, G → ℝ)
  let Phi : ℝ≥0 → (G → ℝ) → G → ℝ := fun s z g =>
    Real.exp (-(s : ℝ)) * z g + (1 - Real.exp (-(s : ℝ))) *
      (∑ b, z (g.1, b)) * (∑ a, z (a, g.2))
  obtain ⟨K, hK, _, _⟩ := twoLocus_neutral_linkage_equilibrium_kernel_exists
  have hBound (rho : ℝ≥0) (hrho : 0 < rho) (z0 : gameteSimplex 2 2) (s : ℝ≥0) :=
    twoLocus_recombination_initialLayer_meanSquare_le
      (show 0 < (rho : ℝ) from hrho) (0 : Fin 2) (hK rho z0) s
  have hr : Tendsto (fun rho : ℝ≥0 => (rho : ℝ)) atTop atTop :=
    NNReal.tendsto_coe_atTop.mpr tendsto_id
  have hPositive : ∀ᶠ rho : ℝ≥0 in atTop, 0 < rho := eventually_gt_atTop 0
  have hUniform (U : ℝ≥0) (eps : ℝ) (heps : 0 < eps) :
      ∀ᶠ rho : ℝ≥0 in atTop, ∀ z0 : gameteSimplex 2 2, ∀ s : ℝ≥0, s ≤ U →
        (∫ w : E, (∑ g : G, (w (((s : ℝ) / (rho : ℝ)).toNNReal) g -
          Phi s (z0 : G → ℝ) g) ^ 2) ∂K (rho, z0)) < eps := by
    have hh : Tendsto (fun rho : ℝ≥0 => 23 * (U : ℝ) / (rho : ℝ)) atTop (𝓝 0) := by
      convert! (tendsto_inv_atTop_zero.comp hr).const_mul (23 * (U : ℝ)) using 1
      simp only [mul_zero]
    have hSmall := hh.eventually (eventually_lt_nhds heps)
    filter_upwards [hPositive, hSmall] with rho hp hs
    intro z0 s hsu
    have hb := (hBound rho hp z0 s).2
    have hle : 23 * (s : ℝ) / (rho : ℝ) ≤ 23 * (U : ℝ) / (rho : ℝ) := by
      apply div_le_div_of_nonneg_right _ rho.property
      exact mul_le_mul_of_nonneg_left (show (s : ℝ) ≤ (U : ℝ) from hsu) (by norm_num)
    exact hb.trans_lt (hle.trans_lt hs)
  have hFDD (z0 : gameteSimplex 2 2) (k : ℕ) (r : Fin k → ℝ≥0)
      (F : (Fin k → G → ℝ) →ᵇ ℝ) :
      Tendsto (fun rho : ℝ≥0 => ∫ w : E,
        F (fun l => w (((r l : ℝ) / (rho : ℝ)).toNNReal)) ∂K (rho, z0)) atTop
          (𝓝 (F (fun l => Phi (r l) (z0 : G → ℝ)))) := by
    let V := Fin k → G → ℝ
    let target : V := fun l => Phi (r l) (z0 : G → ℝ)
    let Y : ℝ≥0 → E → V := fun rho w l => w (((r l : ℝ) / (rho : ℝ)).toNNReal)
    let Sq : V → ℝ := fun y => ∑ l : Fin k, ∑ g : G, (y l g - target l g) ^ 2
    have hSq0 (y : V) : 0 ≤ Sq y :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hSqI (rho : ℝ≥0) (hp : 0 < rho) :
        Integrable (fun w : E => Sq (Y rho w)) (K (rho, z0)) := by
      apply integrable_finsetSum
      intro l _
      exact (hBound rho hp z0 (r l)).1
    have hSqBound (rho : ℝ≥0) (hp : 0 < rho) :
        (∫ w : E, Sq (Y rho w) ∂K (rho, z0)) ≤
          (23 * ∑ l : Fin k, (r l : ℝ)) / (rho : ℝ) := by
      have hi : (∫ w : E, Sq (Y rho w) ∂K (rho, z0)) =
          ∑ l : Fin k, ∫ w : E, (∑ g : G, (w (((r l : ℝ) / (rho : ℝ)).toNNReal) g -
            Phi (r l) (z0 : G → ℝ) g) ^ 2) ∂K (rho, z0) :=
        integral_finsetSum _ (fun l _ => (hBound rho hp z0 (r l)).1)
      rw [hi]
      calc
        _ ≤ ∑ l : Fin k, 23 * (r l : ℝ) / (rho : ℝ) :=
          Finset.sum_le_sum fun l _ => (hBound rho hp z0 (r l)).2
        _ = _ := by rw [← Finset.sum_div, ← Finset.mul_sum]
    have hSqLim : Tendsto (fun rho : ℝ≥0 => ∫ w : E, Sq (Y rho w) ∂K (rho, z0))
        atTop (𝓝 0) := by
      have hh : Tendsto (fun rho : ℝ≥0 => (23 * ∑ l : Fin k, (r l : ℝ)) / (rho : ℝ))
          atTop (𝓝 0) := by
        convert! (tendsto_inv_atTop_zero.comp hr).const_mul
          (23 * ∑ l : Fin k, (r l : ℝ)) using 1
        simp only [mul_zero]
      exact squeeze_zero' (Eventually.of_forall fun rho => integral_nonneg fun w => hSq0 _)
        (hPositive.mono fun rho hp => hSqBound rho hp) hh
    have hNorm (a v : V) : ‖a - v‖ ^ 2 ≤ ∑ l : Fin k, ∑ g : G, (a l g - v l g) ^ 2 := by
      let N : ℝ := ∑ l : Fin k, ∑ g : G, (a l g - v l g) ^ 2
      have hN : 0 ≤ N :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hCoord (l : Fin k) (g : G) : (a l g - v l g) ^ 2 ≤ N := by
        have hg := Finset.single_le_sum
          (f := fun g : G => (a l g - v l g) ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ g)
        have hl := Finset.single_le_sum
          (f := fun l : Fin k => ∑ g : G, (a l g - v l g) ^ 2)
          (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ l)
        exact hg.trans hl
      have hC (l : Fin k) (g : G) : ‖a l g - v l g‖ ≤ Real.sqrt N := by
        have hs := hCoord l g
        have hr := Real.sq_sqrt hN
        have hh := Real.sqrt_nonneg N
        rw [Real.norm_eq_abs]
        nlinarith only [hs, hr, hh, sq_abs (a l g - v l g), abs_nonneg (a l g - v l g)]
      have hh : ‖a - v‖ ≤ Real.sqrt N := by
        apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg N)).2
        intro l
        apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg N)).2
        intro g
        convert! hC l g using 1
      have hs := (sq_le_sq₀ (norm_nonneg (a - v)) (Real.sqrt_nonneg N)).mpr hh
      rw [Real.sq_sqrt hN] at hs
      exact hs
    have hYc (rho : ℝ≥0) : Continuous (Y rho) :=
      continuous_pi fun l => continuous_eval_const _
    have hFInt (rho : ℝ≥0) : Integrable (fun w : E => F (Y rho w)) (K (rho, z0)) := by
      have : IsProbabilityMeasure (K (rho, z0)) := (hK rho z0).1
      exact Integrable.of_bound (F.continuous.comp (hYc rho)).aestronglyMeasurable ‖F‖
        (Eventually.of_forall fun w => F.norm_coe_le_norm _)
    apply Metric.tendsto_nhds.mpr
    intro eps heps
    obtain ⟨delta, hd, hclose⟩ := Metric.continuousAt_iff.mp
      (F.continuous.continuousAt (x := target)) (eps / 2) (half_pos heps)
    let C : ℝ := 2 * ‖F‖ / delta ^ 2
    have hC0 : 0 ≤ C := div_nonneg (by positivity) (sq_nonneg _)
    have hPoint (y : V) : |F y - F target| ≤ eps / 2 + C * Sq y := by
      by_cases hy : ‖y - target‖ < delta
      · have hh := hclose (by
          convert! hy using 1)
        rw [Real.dist_eq] at hh
        have hb := mul_nonneg hC0 (hSq0 y)
        linarith only [hh, hb]
      · have hy' : delta ≤ ‖y - target‖ := le_of_not_gt hy
        have hs : delta ^ 2 ≤ Sq y :=
          ((sq_le_sq₀ hd.le (norm_nonneg _)).mpr hy').trans (hNorm y target)
        have hc : C * delta ^ 2 = 2 * ‖F‖ := by dsimp [C]; field_simp
        have hm := mul_le_mul_of_nonneg_left hs hC0
        have hb : |F y - F target| ≤ 2 * ‖F‖ := by
          simpa only [Real.dist_eq] using F.dist_le_two_norm y target
        linarith only [hm, hc, hb, half_pos heps]
    have hLimit : Tendsto (fun rho : ℝ≥0 =>
        eps / 2 + C * (∫ w : E, Sq (Y rho w) ∂K (rho, z0))) atTop (𝓝 (eps / 2)) := by
      simpa only [mul_zero, add_zero] using (hSqLim.const_mul C).const_add (eps / 2)
    have hSmall : ∀ᶠ rho : ℝ≥0 in atTop,
        eps / 2 + C * (∫ w : E, Sq (Y rho w) ∂K (rho, z0)) < eps :=
      hLimit.eventually (eventually_lt_nhds (half_lt_self heps))
    filter_upwards [hPositive, hSmall] with rho hp hs
    have : IsProbabilityMeasure (K (rho, z0)) := (hK rho z0).1
    have hDiffI := (hFInt rho).sub (integrable_const (F target))
    have hDomI : Integrable (fun w : E => eps / 2 + C * Sq (Y rho w)) (K (rho, z0)) :=
      (integrable_const _).add ((hSqI rho hp).const_mul C)
    have hMono := integral_mono_ae hDiffI.abs hDomI
      (Eventually.of_forall fun w : E => hPoint (Y rho w))
    rw [integral_add (f := fun _ : E => eps / 2) (g := fun w : E => C * Sq (Y rho w))
        (integrable_const _) ((hSqI rho hp).const_mul C), integral_const_mul] at hMono
    simp only [integral_const, probReal_univ, one_smul] at hMono
    have hEq : (∫ w : E, F (Y rho w) ∂K (rho, z0)) - F target =
        ∫ w : E, F (Y rho w) - F target ∂K (rho, z0) := by
      rw [integral_sub (hFInt rho) (integrable_const _)]
      simp
    rw [Real.dist_eq, hEq]
    exact (abs_integral_le_integral_abs.trans hMono).trans_lt hs
  refine ⟨K, hK, ?_, hUniform, hFDD⟩
  intro rho hp z0 s
  exact hBound rho hp z0 s

end Rhone.Diffusion
