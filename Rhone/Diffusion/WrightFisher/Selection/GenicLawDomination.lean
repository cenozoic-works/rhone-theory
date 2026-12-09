/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.WrightFisher.Selection.GenicPathLimit
public import Rhone.Probability.WeakConvergence.WeakLimitDomination

/-! # Full-path domination for the genic Wright–Fisher diffusion -/

@[expose] public section

namespace Rhone.Diffusion
open MeasureTheory Filter Topology Set MarkovChain
open scoped ENNReal NNReal BoundedContinuousFunction

private theorem dominated_weak_limit {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    [HasOuterApproxClosed E] {P Q : ProbabilityMeasure E} [Measure.WeaklyRegular (P : Measure E)]
    (Ps Qs : ℕ → ProbabilityMeasure E) (k : ℕ → ℝ≥0∞) {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (hk : Tendsto k atTop (𝓝 c)) (hP : Tendsto Ps atTop (𝓝 P)) (hQ : Tendsto Qs atTop (𝓝 Q))
    (h : ∀ᶠ n in atTop, (Ps n : Measure E) ≤ k n • (Qs n : Measure E)) :
    (P : Measure E) ≤ c • (Q : Measure E) := by
  have hi (f : E →ᵇ ℝ≥0) : (∫⁻ a, f a ∂(P:Measure E)) ≤ c*(∫⁻ a, f a ∂(Q:Measure E)) := by
    have hp := (ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto.mp hP) f
    have hq := (ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto.mp hQ) f
    apply le_of_tendsto_of_tendsto hp (ENNReal.Tendsto.mul hk
      (Or.inr (BoundedContinuousFunction.lintegral_lt_top_of_nnreal (Q:Measure E) f).ne) hq (Or.inr hc))
    filter_upwards [h] with n hn
    simpa only [lintegral_smul_measure,smul_eq_mul] using
      (lintegral_mono' hn (le_refl (fun a => (f a : ℝ≥0∞))))
  have hf {A : Set E} (hA : IsClosed A) : (P : Measure E) A ≤ c*(Q : Measure E) A := by
    apply le_of_tendsto_of_tendsto' (HasOuterApproxClosed.tendsto_lintegral_apprSeq hA (P:Measure E))
      (ENNReal.Tendsto.const_mul (HasOuterApproxClosed.tendsto_lintegral_apprSeq hA (Q:Measure E)) (Or.inr hc))
    exact fun n => hi (hA.apprSeq n)
  apply Measure.le_iff.mpr
  intro A hA
  rw [Measure.smul_apply,smul_eq_mul,hA.measure_eq_iSup_isClosed_of_ne_top (measure_ne_top (P:Measure E) A)]
  exact iSup_le fun B => iSup_le fun hb => iSup_le fun hclosed =>
    (hf hclosed).trans (mul_le_mul_right (measure_mono hb) _)

theorem wfGenic_diffusionLaw_le_neutral {x : ℝ} (hx : x ∈ Icc 0 1) (σ : ℝ)
    {P Q : ProbabilityMeasure C(ℝ≥0,ℝ)}
    (hs : IsWrightFisherSelectionMutationDiffusionLaw σ 0 0 x P) (hn : IsWrightFisherDiffusionLaw x Q) :
    (P : Measure C(ℝ≥0,ℝ)) ≤ ENNReal.ofReal (Real.exp (max σ 0-σ*x)) • (Q : Measure C(ℝ≥0,ℝ)) := by
  have hle : ∀ N : ℕ, ⌊x * N⌋₊ < N + 1 := fun N => by
    have h1 : x * N ≤ N := by nlinarith [hx.2, (Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
    exact Nat.lt_succ_of_le (Nat.floor_le_of_le h1 |>.trans (by simp))
  let i : ∀ N : ℕ, Fin (N + 1) := fun N => ⟨⌊x * N⌋₊, hle N⟩
  have hi : Tendsto (fun N : ℕ => ((i N : ℕ) : ℝ) / N) atTop (𝓝 x) := by
    have hb : Tendsto (fun N : ℕ => x - 1 / (N : ℝ)) atTop (𝓝 x) := by
      simpa using (tendsto_const_nhds (x := x)).sub tendsto_one_div_atTop_nhds_zero_nat
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hb tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with N hN
      have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
      have h1 : x * N - 1 < ⌊x * N⌋₊ := by
        have := Nat.lt_floor_add_one (x * N)
        linarith
      have e : x - 1 / (N : ℝ) = (x * N - 1) / N := by field_simp
      rw [e]
      exact div_le_div_of_nonneg_right h1.le hNpos.le
    · filter_upwards [eventually_ge_atTop 1] with N hN
      have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
      rw [div_le_iff₀ hNpos]
      exact Nat.floor_le (by have := hx.1; positivity)
  let Ps (N : ℕ) := chainPathLaw (wfSelectedChain N (σ/N)) (fun j => wfGridShare j) (N:ℝ) (i N)
  let Qs (N : ℕ) := chainPathLaw (wfChain N) (fun j => wfGridShare j) (N:ℝ) (i N)
  let c (N : ℕ) := ENNReal.ofReal (Real.exp (max σ 0-σ*wfGridShare (i N)))
  have hk : Tendsto c atTop (𝓝 (ENNReal.ofReal (Real.exp (max σ 0-σ*x)))) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (Real.continuous_exp.continuousAt.tendsto.comp (tendsto_const_nhds.sub (hi.const_mul σ)))
  refine dominated_weak_limit (P:=P) (Q:=Q) Ps Qs c ENNReal.ofReal_ne_top hk
    (wfGenic_interpolatedPathLaw_tendsto σ i hi hs) ?_ ?_
  · apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
    intro F
    exact (wfChain_pathLaw_tendsto_wrightFisherDiffusion i hi hn F).congr
      (fun N => (integral_chainPathLaw _ _ _ _ F.continuous).symm)
  · filter_upwards [eventually_ge_atTop 1] with N hN
    let f := fun ω : ℕ → Fin (N+1) => rescaledPath (N:ℝ) (fun t => wfGridShare (ω t))
    have hm : Measurable f := measurable_rescaledPath (fun j : Fin (N+1) => wfGridShare j) (N:ℝ)
    change ((wfSelectedChain N (σ/N)).pathLaw (i N)).map f ≤ c N • ((wfChain N).pathLaw (i N)).map f
    rw [← Measure.map_smul _ hm.aemeasurable]
    exact Measure.map_mono (wfWeak_pathLaw_le_from_start hN σ (i N)) hm

end Rhone.Diffusion
