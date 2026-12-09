/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Rhone.Diffusion.TwoLocus.LinkageEquilibrium
public import Rhone.Diffusion.ChainPathLimit

/-! # Initial-layer obstruction to continuous-path convergence. -/

@[expose] public section
namespace Rhone.Diffusion
open MeasureTheory MvPolynomial Filter Topology Set Finset
open Rhone.Probability
open scoped NNReal BoundedContinuousFunction Matrix

local instance twoLocusInitialLayerProbabilityTopology : TopologicalSpace
    {μ : Measure C(ℝ≥0, Fin 2 × Fin 2 → ℝ) // IsProbabilityMeasure μ} :=
  inferInstanceAs (TopologicalSpace (ProbabilityMeasure C(ℝ≥0, Fin 2 × Fin 2 → ℝ)))

/--
Source: durrett2008, Thm 8.9, eq.
(8.9), pp. 326–327. -/
theorem twoLocus_nonLE_no_continuous_path_limit :
    let D : (Fin 2 × Fin 2 → ℝ) → ℝ := fun z =>
      z (0, 0) - (∑ b, z (0, b)) * (∑ a, z (a, 0))
    ∀ K : ProbabilityTheory.Kernel (ℝ≥0 × gameteSimplex 2 2)
        C(ℝ≥0, Fin 2 × Fin 2 → ℝ),
    ∀ hK : (
      ∀ rho : ℝ≥0, ∀ z0 : gameteSimplex 2 2,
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
                h (fun l => w (r l)) ∂K (rho, z0)) = 0)),
      ∀ z0 : gameteSimplex 2 2, D (z0 : Fin 2 × Fin 2 → ℝ) ≠ 0 →
        ∀ rho : ℕ → ℝ≥0, Filter.Tendsto rho Filter.atTop Filter.atTop →
        ∀ Q : ProbabilityMeasure C(ℝ≥0, Fin 2 × Fin 2 → ℝ),
          ¬Filter.Tendsto
            (fun n => (⟨K (rho n, z0), (hK (rho n) z0).1⟩ :
              ProbabilityMeasure C(ℝ≥0, Fin 2 × Fin 2 → ℝ)))
            Filter.atTop (𝓝 Q) := by
  classical
  let G := Fin 2 × Fin 2
  let E := C(ℝ≥0, G → ℝ)
  let D : (G → ℝ) → ℝ := fun z => z (0, 0) - (∑ b, z (0, b)) * (∑ a, z (a, 0))
  intro D₀ K hK z0 hD rho hrho Q hconv
  let P : ℕ → Measure E := fun n => K (rho n, z0)
  have hProb (n : ℕ) : IsProbabilityMeasure (P n) := (hK (rho n) z0).1
  let F : (G → ℝ) → ℝ := fun z =>
    (clampUnit (z (0, 0)) * clampUnit (z (1, 1)) -
      clampUnit (z (0, 1)) * clampUnit (z (1, 0))) ^ 2
  have hFc : Continuous F := by
    have hc (g : G) : Continuous (fun z : G → ℝ => clampUnit (z g)) :=
      continuous_clampUnit.comp (continuous_apply g)
    exact (((hc (0, 0)).mul (hc (1, 1))).sub
      ((hc (0, 1)).mul (hc (1, 0)))).pow 2
  have hFb (z : G → ℝ) : ‖F z‖ ≤ 1 := by
    have ha := clampUnit_mem (z (0, 0))
    have hb := clampUnit_mem (z (1, 1))
    have hc := clampUnit_mem (z (0, 1))
    have hd := clampUnit_mem (z (1, 0))
    have hab0 := mul_nonneg ha.1 hb.1
    have hcd0 := mul_nonneg hc.1 hd.1
    have hab1 : clampUnit (z (0, 0)) * clampUnit (z (1, 1)) ≤ 1 :=
      (mul_le_mul ha.2 hb.2 hb.1 zero_le_one).trans_eq (one_mul 1)
    have hcd1 : clampUnit (z (0, 1)) * clampUnit (z (1, 0)) ≤ 1 :=
      (mul_le_mul hc.2 hd.2 hd.1 zero_le_one).trans_eq (one_mul 1)
    dsimp only [F]
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    apply (sq_le_one_iff_abs_le_one _).mpr
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hFeq (z : G → ℝ) (hz : z ∈ gameteSimplex 2 2) : F z = D z ^ 2 := by
    have hsum : z (0, 0) + z (0, 1) + z (1, 0) + z (1, 1) = 1 := by
      simpa only [Fintype.sum_prod_type, Fin.sum_univ_two, add_assoc] using hz.2
    have h00 := hz.1 (0, 0)
    have h01 := hz.1 (0, 1)
    have h10 := hz.1 (1, 0)
    have h11 := hz.1 (1, 1)
    have hdet : D z = z (0, 0) * z (1, 1) - z (0, 1) * z (1, 0) := by
      have hh : z (1, 1) = 1 - z (0, 0) - z (0, 1) - z (1, 0) := by linarith
      dsimp [D]
      simp only [Fin.sum_univ_two]
      rw [hh]
      ring
    dsimp only [F]
    rw [clampUnit_of_mem ⟨h00, by linarith⟩, clampUnit_of_mem ⟨h11, by linarith⟩,
      clampUnit_of_mem ⟨h01, by linarith⟩, clampUnit_of_mem ⟨h10, by linarith⟩, hdet]
  let B : ℝ≥0 → E →ᵇ ℝ := fun t =>
    (BoundedContinuousFunction.ofNormedAddCommGroup F hFc 1 hFb).compContinuous
      ⟨fun w => w t, continuous_eval_const t⟩
  have hBval (t : ℝ≥0) (w : E) : B t w = F (w t) := rfl
  have hInt (t : ℝ≥0) (n : ℕ) :
      (∫ w, B t w ∂P n) = ∫ w, D (w t) ^ 2 ∂P n := by
    apply integral_congr_ae
    filter_upwards [(hK (rho n) z0).2.2.1] with w hw
    exact hFeq (w t) (hw t)
  have hWeak (t : ℝ≥0) : Tendsto (fun n => ∫ w, B t w ∂P n) atTop
      (𝓝 (∫ w, B t w ∂(Q : Measure E))) :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hconv (B t)
  have hZero (t : ℝ≥0) (ht : 0 < t) : (∫ w, B t w ∂(Q : Measure E)) = 0 := by
    have ht' : 0 < (t : ℝ) := ht
    have hr : Tendsto (fun n => (rho n : ℝ)) atTop atTop :=
      (NNReal.tendsto_coe_atTop.mpr tendsto_id).comp hrho
    have hl : Tendsto (fun n => 6 + 2 * (rho n : ℝ)) atTop atTop :=
      tendsto_atTop_add_const_left atTop 6 (hr.const_mul_atTop (by norm_num))
    have he : Tendsto (fun n => Real.exp (-(6 + 2 * (rho n : ℝ)) * (t : ℝ)))
        atTop (𝓝 0) := by
      have hh := Real.tendsto_exp_neg_atTop_nhds_zero.comp (hl.atTop_mul_const ht')
      convert! hh using 1
      ext n
      simp only [Function.comp_def, neg_mul]
    have hi : Tendsto (fun n => (5 / 8 : ℝ) / (6 + 2 * (rho n : ℝ))) atTop (𝓝 0) := by
      convert! (tendsto_inv_atTop_zero.comp hl).const_mul (5 / 8 : ℝ) using 1
      simp only [div_eq_mul_inv, mul_zero]
    have hUpper : Tendsto (fun n =>
        Real.exp (-(6 + 2 * (rho n : ℝ)) * (t : ℝ)) * D (z0 : G → ℝ) ^ 2 +
          (5 / 8 : ℝ) / (6 + 2 * (rho n : ℝ))) atTop (𝓝 0) := by
      simpa only [zero_mul, add_zero] using (he.mul_const (D (z0 : G → ℝ) ^ 2)).add hi
    have hlim : Tendsto (fun n => ∫ w, D (w t) ^ 2 ∂P n) atTop (𝓝 0) := by
      apply squeeze_zero (fun n => integral_nonneg fun w => sq_nonneg _) _ hUpper
      intro n
      have hb := (twoLocus_ld_secondMoment_recombination_bound (rho n).property
        (0 : Fin 2) (hK (rho n) z0) t).2
      apply hb.trans
      have hf : ((5 / 8 : ℝ) / (6 + 2 * (rho n : ℝ))) *
          (1 - Real.exp (-(6 + 2 * (rho n : ℝ)) * (t : ℝ))) ≤
            (5 / 8 : ℝ) / (6 + 2 * (rho n : ℝ)) :=
        mul_le_of_le_one_right (by positivity) (sub_le_self _ (Real.exp_pos _).le)
      convert! add_le_add
        (le_refl (Real.exp (-(6 + 2 * (rho n : ℝ)) * (t : ℝ)) *
          D (z0 : G → ℝ) ^ 2)) hf using 1
    have hh : Tendsto (fun n => ∫ w, B t w ∂P n) atTop (𝓝 0) := by
      simpa only [hInt] using hlim
    exact tendsto_nhds_unique (hWeak t) hh
  let J : ℝ≥0 → ℝ := fun t => ∫ w, B t w ∂(Q : Measure E)
  have hJc : Continuous J := by
    apply continuous_of_dominated (μ := (Q : Measure E))
      (bound := fun _ => (1 : ℝ))
    · intro t
      exact (B t).continuous.aestronglyMeasurable
    · intro t
      exact Eventually.of_forall fun w => hFb (w t)
    · exact integrable_const 1
    · exact Eventually.of_forall fun w => hFc.comp w.continuous
  have hJ0 : J 0 = 0 := by
    have hc : IsClosed {t : ℝ≥0 | J t = 0} := isClosed_eq hJc continuous_const
    have hs : Ioi (0 : ℝ≥0) ⊆ {t : ℝ≥0 | J t = 0} := fun t ht => hZero t ht
    apply closure_minimal hs hc
    rw [closure_Ioi]
    exact le_rfl
  have hAt0 (n : ℕ) : (∫ w, B 0 w ∂P n) = D (z0 : G → ℝ) ^ 2 := by
    have : IsProbabilityMeasure (P n) := hProb n
    have he : (fun w => B 0 w) =ᵐ[P n] fun _ => D (z0 : G → ℝ) ^ 2 := by
      filter_upwards [(hK (rho n) z0).2.1] with w hw
      rw [hBval, hw, hFeq _ z0.property]
    rw [integral_congr_ae he]
    simp
  have hInit : J 0 = D (z0 : G → ℝ) ^ 2 := by
    have hh : Tendsto (fun n => ∫ w, B 0 w ∂P n) atTop (𝓝 (D (z0 : G → ℝ) ^ 2)) := by
      simpa only [hAt0] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => D (z0 : G → ℝ) ^ 2) atTop
          (𝓝 (D (z0 : G → ℝ) ^ 2)))
    exact tendsto_nhds_unique (hWeak 0) hh
  exact (pow_ne_zero 2 hD) (hInit.symm.trans hJ0)

end Rhone.Diffusion
