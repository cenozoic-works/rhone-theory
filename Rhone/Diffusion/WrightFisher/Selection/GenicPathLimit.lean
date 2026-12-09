/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.WrightFisher.Selection.WeakSelectionTightness
public import Rhone.Diffusion.WrightFisher.ClassicalPathLimit

/-! # Exponential genic fitness and its Wright–Fisher path limit -/

@[expose] public section
namespace Rhone.Diffusion

open MeasureTheory Filter Topology Set MarkovChain
open scoped NNReal BoundedContinuousFunction

private theorem genic_shift (σ : ℝ) (N : ℕ) {x : ℝ} (hx : x ∈ Icc 0 1) :
    |wfSelectedFrequency (σ/N) x - x| ≤ |σ|/N := by
  simpa only [abs_div, abs_of_nonneg (Nat.cast_nonneg N : 0 ≤ (N:ℝ))] using
    wfSelectedFrequency_move hx (σ/N)

theorem wfGenic_generatorLimit (σ : ℝ) :
    GeneratorLimit (fun N => wfSelectedChain N (σ/N)) (fun N => (N:ℝ))
      (fun N j => ((j:ℕ):ℝ)/N) (wfSelectionMutationGenerator σ 0 0) polynomialFunctions := by
  apply binomialChain_generatorLimit_polynomial _ (fun N => wfSelectedFrequency (σ/N))
    (fun _ _ hx => wfSelectedFrequency_mem _ hx) (fun _ _ _ => rfl)
    |σ| (abs_nonneg _) (Eventually.of_forall fun N _ hx => genic_shift σ N hx)
    σ 0 0 (fun N => σ^2/N) (tendsto_const_div_atTop_nhds_zero_nat _)
  filter_upwards [eventually_ge_atTop 1] with N hN x hx
  have hn : (0:ℝ)<N := by exact_mod_cast hN
  have he : (N:ℝ)*(wfSelectedFrequency (σ/N) x-x)-wfSMDrift σ 0 0 x =
      N*(wfSelectedFrequency (σ/N) x-x-(σ/N)*(x*(1-x))) := by
    unfold wfSMDrift
    field_simp
    ring
  rw [he,abs_mul,abs_of_pos hn]
  calc
    _ ≤ N * |σ/N|^2 := mul_le_mul_of_nonneg_left (wfSelectedFrequency_linear_error hx _) hn.le
    _ = σ^2/N := by rw [sq_abs]; field_simp

/-- The full interpolated count law under exponential fitness converges on the diffusion clock. -/
theorem wfGenic_interpolatedPathLaw_tendsto (σ : ℝ) (i : ∀ N : ℕ, Fin (N+1)) {x : ℝ}
    (hx : Tendsto (fun N : ℕ => ((i N : ℕ):ℝ)/N) atTop (𝓝 x))
    {P : Measure C(ℝ≥0,ℝ)} (hP : IsWrightFisherSelectionMutationDiffusionLaw σ 0 0 x P) :
    Tendsto (fun N => chainPathLaw (wfSelectedChain N (σ/N)) (fun j => ((j:ℕ):ℝ)/N)
      (N:ℝ) (i N)) atTop (𝓝 (⟨P,hP.isProbabilityMeasure⟩ : ProbabilityMeasure _)) := by
  let C N := wfSelectedChain N (σ/N)
  let y (N : ℕ) (j : Fin (N+1)) := ((j:ℕ):ℝ)/N
  let C4 := 3/2 + 8 * |σ|^4
  let e (N : ℕ) := C4/N
  obtain ⟨_,_,hq⟩ := binomialChain_moment_bounds C (fun N => wfSelectedFrequency (σ/N))
    (fun _ _ h => wfSelectedFrequency_mem _ h) (fun _ _ _ => rfl)
    |σ| (abs_nonneg _) (Eventually.of_forall fun N _ h => genic_shift σ N h)
  have h4 : ∀ᶠ N : ℕ in atTop, ∀ z : Fin (N+1),
      (C N).expect (fun j => (y N j-y N z)^4) z ≤ e N / N := by
    filter_upwards [hq] with N hN z
    simpa only [e,C4,y,div_div,sq] using hN z
  have hD : ∀ f ∈ polynomialFunctions, Continuous f ∧ Continuous (wfSelectionMutationGenerator σ 0 0 f) := by
    rintro _ ⟨p,rfl⟩
    refine ⟨p.continuous,?_⟩
    have h : wfSelectionMutationGenerator σ 0 0 (fun z => p.eval z) =
        fun z => z*(1-z)/2*p.derivative.derivative.eval z + σ*z*(1-z)*p.derivative.eval z := by
      funext z
      rw [wfSelectionMutationGenerator,wfGenerator_eval,Polynomial.deriv]
      ring
    rw [h]
    fun_prop
  let F N := chainPathLaw (C N) (y N) (N:ℝ) (i N)
  have ht : IsTightMeasureSet ((fun μ : ProbabilityMeasure C(ℝ≥0,ℝ) => (μ : Measure C(ℝ≥0,ℝ))) '' range F) := by
    have he : (fun μ : ProbabilityMeasure C(ℝ≥0,ℝ) => (μ : Measure C(ℝ≥0,ℝ))) '' range F =
        range (fun N => (F N : Measure C(ℝ≥0,ℝ))) := by
      ext μ
      constructor
      · rintro ⟨_,⟨N,rfl⟩,rfl⟩
        exact ⟨N,rfl⟩
      · rintro ⟨N,rfl⟩
        exact ⟨_,⟨N,rfl⟩,rfl⟩
    rw [he]
    exact wfWeak_interpolated_tight σ i
  apply (isCompact_closure_of_isTightMeasureSet ht).tendsto_nhds_of_unique_mapClusterPt
    (Eventually.of_forall fun n => subset_closure ⟨n,rfl⟩)
  intro Q _ hQ
  apply Subtype.ext
  exact IsWrightFisherSelectionMutationDiffusionLaw.unique (le_refl 0) (le_refl 0)
    (isMartingaleSolution_of_mapClusterPt C y (fun N => (N:ℝ)) i freq_mem_Icc'
      tendsto_natCast_atTop_atTop e h4 (tendsto_const_div_atTop_nhds_zero_nat C4)
      (wfGenic_generatorLimit σ) hD hx hQ) hP

end Rhone.Diffusion
