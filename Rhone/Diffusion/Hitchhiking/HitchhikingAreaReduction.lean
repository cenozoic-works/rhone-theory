/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/

module

public import Rhone.Diffusion.Hitchhiking.TerminalDiversityRecombinationAreaLimit
public import Rhone.Diffusion.Hitchhiking.MaynardSmithHaighDiversityProfile
public import Rhone.Diffusion.Hitchhiking.MaynardSmithHaighDiversityLossArea

/-! # Strict stochastic reduction of linked neutral diversity under strong selection. -/

@[expose] public section
namespace Rhone.Diffusion
open MeasureTheory ProbabilityTheory Set Filter Topology MvPolynomial
open scoped NNReal BoundedContinuousFunction ENNReal

set_option linter.unusedVariables false in
theorem twoLocus_successful_hitchhiking_area_eventually_pos
    (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) (1 / 2))
    :
    ∃ P : ℝ → Fin 2 → ProbabilityTheory.Kernel (ℝ × ℝ) C(ℝ≥0, Fin 2 × Fin 2 → ℝ),
      (∀ sigma : ℝ, ∀ i : Fin 2, ProbabilityTheory.IsMarkovKernel (P sigma i)) ∧
      (∀ sigma : ℝ, 1 ≤ sigma → ∀ c : ℝ, 0 ≤ c → ∀ q : ℝ, q ∈ Set.Icc p (1 - p) →
      let background : Fin 2 → ℝ := fun i =>
        if i = 0 then q / (1 - p) else (1 - q) / (1 - p)
      ∀ i : Fin 2,
      IsProbabilityMeasure (P sigma i (c, q)) ∧
      (∀ᵐ w ∂P sigma i (c, q), w 0 = fun g : Fin 2 × Fin 2 =>
        ![![p, 0], ![(1 - p) * (1 - background i), (1 - p) * background i]] g.1 g.2) ∧
      (∀ᵐ w ∂P sigma i (c, q), ∀ t : ℝ≥0, w t ∈ gameteSimplex 2 2) ∧
      (∀ f : MvPolynomial (Fin 2 × Fin 2) ℝ,
        ∀ s t : ℝ≥0, s ≤ t →
        ∀ (k : ℕ) (r : Fin k → ℝ≥0), (∀ j, r j ≤ s) →
        ∀ h : (Fin k → Fin 2 × Fin 2 → ℝ) →ᵇ ℝ,
          (∫ w, (MvPolynomial.eval (w t) f - MvPolynomial.eval (w s) f -
            ∫ u in (s : ℝ)..t, MvPolynomial.eval (w u.toNNReal)
              (twoLocusGenerator 0 0 (c * sigma)
                (fun _ : Fin 2 => (1 / 2 : ℝ)) (fun _ : Fin 2 => (1 / 2 : ℝ))
                (0 : Fin 2) sigma f)) * h (fun j => w (r j)) ∂P sigma i (c, q)) = 0)) ∧
      let I : ℝ → ℝ := fun c => ∫ t in (0 : ℝ)..1,
        Real.rpow (p * (1 - t) / (p + (1 - p) * t)) c
      let D : ℝ := (1 : ℝ) / 3 - 2 * p ^ 2 + (4 / 3 : ℝ) * p ^ 3
      let B : (Fin 2 × Fin 2 → ℝ) → ℝ := fun z => ∑ i : Fin 2, z (i, 1)
      let tau : C(ℝ≥0, Fin 2 × Fin 2 → ℝ) → ℝ≥0∞ := fun w =>
        wfFirstBoundaryTime (twoLocusFavoredHalfPath (0 : Fin 2) w) / (2 : ℝ≥0∞)
      let Q : ℝ → Fin 2 → ℝ → ℝ → Measure C(ℝ≥0, Fin 2 × Fin 2 → ℝ) :=
        fun sigma i c q => ProbabilityTheory.cond (P sigma i (c, q))
          ((twoLocusFavoredHalfPath (KB := 2) (0 : Fin 2)) ⁻¹' wfFirstOneBeforeZero)
      let Hterminal := fun w : C(ℝ≥0, Fin 2 × Fin 2 → ℝ) =>
        2 * B (w (tau w).toNNReal) * (1 - B (w (tau w).toNNReal))
      let average : ℝ → ℝ → ℝ → ℝ := fun sigma c q =>
        (1 - q) * (∫ w, Hterminal w ∂Q sigma 0 c q) +
          q * (∫ w, Hterminal w ∂Q sigma 1 c q)
      let loss : ℝ → ℝ → ℝ := fun sigma c =>
        D - ∫ q in p..(1 - p), average sigma c q
      ∀ C : ℝ, 0 < C →
        (∀ sigma : ℝ, 1 ≤ sigma →
          StronglyMeasurable (loss sigma) ∧ IntervalIntegrable (loss sigma) volume 0 C) ∧
        ∀ᶠ sigma : ℝ in Filter.atTop, 0 < ∫ c in (0 : ℝ)..C, loss sigma c := by
  obtain ⟨P, hMarkov, hLaw, hLimit⟩ :=
    twoLocus_successful_terminal_diversity_recombination_area_tendsto p hp
  refine ⟨P, hMarkov, hLaw, ?_⟩
  intro D B tau Q Hterminal average loss C hC
  let I : ℝ → ℝ := fun c => ∫ t in (0:ℝ)..1,
    Real.rpow (p*(1-t)/(p+(1-p)*t)) c
  have h := hLimit C hC.le
  refine ⟨h.1, ?_⟩
  have hp0 : 0 < p := hp.1
  have hpm : 0 < 1-p := by linarith [hp.2]
  have hlen : 0 < 1-2*p := by linarith [hp.2]
  have hD : 0 < D := by
    have heq : D = ((1-2*p)/3)*(1+2*p*(1-p)) := by dsimp only [D]; ring
    rw [heq]
    positivity
  have hBase (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      0 ≤ p*(1-t)/(p+(1-p)*t) :=
    div_nonneg (mul_nonneg hp0.le (sub_nonneg.mpr ht.2))
      (add_pos_of_pos_of_nonneg hp0 (mul_nonneg hpm.le ht.1)).le
  have hIpos (c : ℝ) (hc : 0 ≤ c) : 0 < I c := by
    have hcont : ContinuousOn (fun t : ℝ =>
        Real.rpow (p*(1-t)/(p+(1-p)*t)) c) (Icc (0:ℝ) 1) := by
      apply ContinuousOn.rpow_const
      · exact (continuousOn_const.mul (continuousOn_const.sub continuousOn_id)).div
          (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
          (fun t ht => (add_pos_of_pos_of_nonneg hp0 (mul_nonneg hpm.le ht.1)).ne')
      · exact fun _ _ => Or.inr hc
    apply intervalIntegral.integral_pos zero_lt_one hcont
      (fun t ht => Real.rpow_nonneg (hBase t ⟨ht.1.le, ht.2⟩) c)
    refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
    simp [hp0.ne']
  have hInt : IntervalIntegrable (fun c : ℝ => (I c)^2) volume 0 C := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hC.le).mpr
    exact (maynardSmithHaigh_diversity_loss_area_rare_founder.1 p hp).mono_set
      (fun c hc => hc.1)
  have hArea : 0 < ∫ c in (0:ℝ)..C, (I c)^2 :=
    intervalIntegral.intervalIntegral_pos_of_pos_on hInt
      (fun c hc => sq_pos_of_pos (hIpos c hc.1.le)) hC
  exact h.2.eventually (lt_mem_nhds (mul_pos hD hArea))

end Rhone.Diffusion
