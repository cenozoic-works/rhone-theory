/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/

module

public import Rhone.Diffusion.Hitchhiking.TerminalDiversityRecombinationAreaLimit
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! # Ordered rare-founder comparison for actual hitchhiking loss areas. -/

@[expose] public section
namespace Rhone.Diffusion
open MeasureTheory ProbabilityTheory Set Filter Topology MvPolynomial
open scoped NNReal BoundedContinuousFunction ENNReal

theorem twoLocus_successful_hitchhiking_area_ordered_rare_founder :
    ∃ P : ℝ → ℝ → Fin 2 → ProbabilityTheory.Kernel (ℝ × ℝ)
        C(ℝ≥0, Fin 2 × Fin 2 → ℝ),
      (∀ p : ℝ, p ∈ Set.Ioo (0 : ℝ) (1 / 2) →
      (∀ sigma : ℝ, ∀ i : Fin 2, ProbabilityTheory.IsMarkovKernel (P p sigma i)) ∧
      (∀ sigma : ℝ, 1 ≤ sigma → ∀ c : ℝ, 0 ≤ c → ∀ q : ℝ, q ∈ Set.Icc p (1 - p) →
      let background : Fin 2 → ℝ := fun i =>
        if i = 0 then q / (1 - p) else (1 - q) / (1 - p)
      ∀ i : Fin 2,
      IsProbabilityMeasure (P p sigma i (c, q)) ∧
      (∀ᵐ w ∂P p sigma i (c, q), w 0 = fun g : Fin 2 × Fin 2 =>
        ![![p, 0], ![(1 - p) * (1 - background i), (1 - p) * background i]] g.1 g.2) ∧
      (∀ᵐ w ∂P p sigma i (c, q), ∀ t : ℝ≥0, w t ∈ gameteSimplex 2 2) ∧
      (∀ f : MvPolynomial (Fin 2 × Fin 2) ℝ,
        ∀ s t : ℝ≥0, s ≤ t →
        ∀ (k : ℕ) (r : Fin k → ℝ≥0), (∀ j, r j ≤ s) →
        ∀ h : (Fin k → Fin 2 × Fin 2 → ℝ) →ᵇ ℝ,
          (∫ w, (MvPolynomial.eval (w t) f - MvPolynomial.eval (w s) f -
            ∫ u in (s : ℝ)..t, MvPolynomial.eval (w u.toNNReal)
              (twoLocusGenerator 0 0 (c * sigma)
                (fun _ : Fin 2 => (1 / 2 : ℝ)) (fun _ : Fin 2 => (1 / 2 : ℝ))
                (0 : Fin 2) sigma f)) * h (fun j => w (r j)) ∂P p sigma i (c, q)) = 0))) ∧
      let D : ℝ → ℝ := fun p => (1 : ℝ) / 3 - 2 * p ^ 2 + (4 / 3 : ℝ) * p ^ 3
      let B : (Fin 2 × Fin 2 → ℝ) → ℝ := fun z => ∑ i : Fin 2, z (i, 1)
      let tau : C(ℝ≥0, Fin 2 × Fin 2 → ℝ) → ℝ≥0∞ := fun w =>
        wfFirstBoundaryTime (twoLocusFavoredHalfPath (0 : Fin 2) w) / (2 : ℝ≥0∞)
      let Q : ℝ → ℝ → Fin 2 → ℝ → ℝ → Measure C(ℝ≥0, Fin 2 × Fin 2 → ℝ) :=
        fun p sigma i c q => ProbabilityTheory.cond (P p sigma i (c, q))
          ((twoLocusFavoredHalfPath (KB := 2) (0 : Fin 2)) ⁻¹' wfFirstOneBeforeZero)
      let Hterminal := fun w : C(ℝ≥0, Fin 2 × Fin 2 → ℝ) =>
        2 * B (w (tau w).toNNReal) * (1 - B (w (tau w).toNNReal))
      let average : ℝ → ℝ → ℝ → ℝ → ℝ := fun p sigma c q =>
        (1 - q) * (∫ w, Hterminal w ∂Q p sigma 0 c q) +
          q * (∫ w, Hterminal w ∂Q p sigma 1 c q)
      let loss : ℝ → ℝ → ℝ → ℝ := fun p sigma c =>
        D p - ∫ q in p..(1 - p), average p sigma c q
      ∀ epsilon : ℝ, 0 < epsilon →
        ∀ᶠ p : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ)),
          p ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧
          ∀ᶠ C : ℝ in Filter.atTop, 0 < C ∧
            ∀ᶠ sigma : ℝ in Filter.atTop,
              1 ≤ sigma ∧ StronglyMeasurable (loss p sigma) ∧
                IntervalIntegrable (loss p sigma) volume 0 C ∧
                |Real.log (1 / p) * (∫ c in (0 : ℝ)..C, loss p sigma c) -
                  (1 : ℝ) / 6| < epsilon := by
  classical
  let P : ℝ → ℝ → Fin 2 → Kernel (ℝ × ℝ) C(ℝ≥0, Fin 2 × Fin 2 → ℝ) :=
    fun p => if hp : p ∈ Ioo (0 : ℝ) (1/2) then
      (twoLocus_successful_terminal_diversity_recombination_area_tendsto p hp).choose else 0
  have hPeq (p : ℝ) (hp : p ∈ Ioo (0 : ℝ) (1/2)) :
      P p = (twoLocus_successful_terminal_diversity_recombination_area_tendsto p hp).choose := by
    simp only [P, dite_eq_left hp]
  refine ⟨P, ?_, ?_⟩
  · intro p hp
    have h := (twoLocus_successful_terminal_diversity_recombination_area_tendsto p hp).choose_spec
    rw [← hPeq p hp] at h
    exact ⟨h.1, h.2.1⟩
  · intro D B tau Q Hterminal average loss epsilon hepsilon
    let I : ℝ → ℝ → ℝ := fun p c => ∫ t in (0 : ℝ)..1,
      Real.rpow (p*(1-t)/(p+(1-p)*t)) c
    let J : ℝ → ℝ := fun p => ∫ c : ℝ in Ioi (0 : ℝ), (I p c)^2
    let V : ℝ → ℝ := fun p => Real.log (1/p)*(D p*J p)
    let F : ℝ → ℝ → ℝ := fun p C =>
      Real.log (1/p)*(D p*(∫ c in (0 : ℝ)..C, (I p c)^2))
    let l := nhdsWithin (0 : ℝ) (Ioi (0 : ℝ))
    have hPLim : Tendsto (fun p : ℝ => p) l (nhds (0 : ℝ)) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have hD : Tendsto D l (nhds ((1 : ℝ)/3)) := by
      convert (tendsto_const_nhds.sub (tendsto_const_nhds.mul (hPLim.pow 2))).add
        (tendsto_const_nhds.mul (hPLim.pow 3)) using 1
      norm_num [D]
    have hRare : Tendsto V l (nhds ((1 : ℝ)/6)) := by
      have h := hD.mul maynardSmithHaigh_diversity_loss_area_rare_founder.2
      convert h using 1
      · funext p
        dsimp [V, J, I]
        ring
      · norm_num
    have near {f : ℝ → ℝ} {filt : Filter ℝ} {a delta : ℝ}
        (hf : Tendsto f filt (nhds a)) (hd : 0 < delta) :
        ∀ᶠ x : ℝ in filt, |f x-a| < delta := by
      simpa only [Real.dist_eq] using (Metric.tendsto_nhds.mp hf) delta hd
    have hthird : 0 < epsilon/3 := by positivity
    have hpPositive : ∀ᶠ p : ℝ in l, 0 < p := self_mem_nhdsWithin
    have hpSmall : ∀ᶠ p : ℝ in l, p < 1/2 :=
      hPLim.eventually (gt_mem_nhds (by norm_num))
    filter_upwards [hpPositive.and hpSmall, near hRare hthird] with p hp hRareBound
    refine ⟨hp, ?_⟩
    have hWindow : Tendsto (F p) atTop (nhds (V p)) :=
      ((intervalIntegral_tendsto_integral_Ioi (0 : ℝ)
        (maynardSmithHaigh_diversity_loss_area_rare_founder.1 p hp) tendsto_id).const_mul
          (D p)).const_mul (Real.log (1/p))
    filter_upwards [eventually_gt_atTop (0 : ℝ), near hWindow hthird] with C hC hWindowBound
    refine ⟨hC, ?_⟩
    have h := (twoLocus_successful_terminal_diversity_recombination_area_tendsto p hp).choose_spec
    rw [← hPeq p hp] at h
    have hSelection : Tendsto
        (fun sigma : ℝ => Real.log (1/p)*(∫ c in (0 : ℝ)..C, loss p sigma c))
        atTop (nhds (F p C)) :=
      (h.2.2 C hC.le).2.const_mul (Real.log (1/p))
    filter_upwards [eventually_ge_atTop (1 : ℝ), near hSelection hthird] with sigma hs hSelBound
    have hRegularity := (h.2.2 C hC.le).1 sigma hs
    refine ⟨hs, hRegularity.1, hRegularity.2, ?_⟩
    calc
      |Real.log (1/p)*(∫ c in (0 : ℝ)..C, loss p sigma c) - (1 : ℝ)/6| ≤
          |Real.log (1/p)*(∫ c in (0 : ℝ)..C, loss p sigma c) - F p C| +
            |F p C - (1 : ℝ)/6| := abs_sub_le _ _ _
      _ ≤ |Real.log (1/p)*(∫ c in (0 : ℝ)..C, loss p sigma c) - F p C| +
          (|F p C - V p| + |V p - (1 : ℝ)/6|) :=
        add_le_add le_rfl (abs_sub_le _ _ _)
      _ < epsilon := by linarith

end Rhone.Diffusion
