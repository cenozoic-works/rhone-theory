/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.PathSpace.HalfLineNeutralWeakLimit

/-! # Borel half-line J1 weak limit of the neutral Wright–Fisher chain -/

@[expose] public section

namespace Rhone.Diffusion
open Filter Topology MeasureTheory Rhone.MarkovChain
open scoped NNReal ENNReal BoundedContinuousFunction

noncomputable local instance : MetricSpace (HalfLineCadlag ℝ) := averagedHalfLineMetric ℝ
noncomputable local instance : TopologicalSpace (HalfLineCadlag ℝ) :=
  (averagedHalfLineMetric ℝ).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
noncomputable local instance : MeasurableSpace (HalfLineCadlag ℝ) :=
  @borel _ (averagedHalfLineTopology ℝ)
local instance : BorelSpace (HalfLineCadlag ℝ) :=
  ⟨congrArg (@borel (HalfLineCadlag ℝ)) (averagedHalfLineMetric_topology ℝ).symm⟩

private theorem tendsto_integral_coupled_of_close_in_probability {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (X Y : ∀ n, Ω n → E) (hX : ∀ n, Measurable (X n)) (hY : ∀ n, Measurable (Y n))
    (hclose : ∀ ε η : ℝ, 0 < ε → 0 < η → ∀ᶠ n in atTop,
      μ n {ω | ε < dist (X n ω) (Y n ω)} ≤ ENNReal.ofReal η)
    (F : E →ᵇ ℝ) {L : ℝ≥0} (hF : LipschitzWith L F) :
    Tendsto (fun n => dist (∫ ω, F (X n ω) ∂μ n) (∫ ω, F (Y n ω) ∂μ n)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ζ hζ
  let C := max 0 F.map_bounded'.choose
  have hC : (0 : ℝ) ≤ C := le_max_left _ _
  let ε : ℝ := ζ / (4 * ((L : ℝ) + 1))
  let η : ℝ := ζ / (4 * (C + 1))
  have he : 0 < ε := by dsimp [ε]; positivity
  have hη : 0 < η := by dsimp [η]; positivity
  filter_upwards [hclose ε η he hη] with n hn
  let u (ω : Ω n) := F (X n ω)
  let v (ω : Ω n) := F (Y n ω)
  let B : Set (Ω n) := {ω | (L : ℝ) * ε < dist (u ω) (v ω)}
  have huM : Measurable u := F.continuous.measurable.comp (hX n)
  have hvM : Measurable v := F.continuous.measurable.comp (hY n)
  have hB : MeasurableSet B := measurableSet_lt measurable_const (huM.dist hvM)
  have hBbound : μ n B ≤ ENNReal.ofReal η := by
    apply (measure_mono ?_).trans hn
    intro ω hω
    change ε < dist (X n ω) (Y n ω)
    apply lt_of_not_ge
    intro h
    exact (not_lt_of_ge ((hF.dist_le_mul _ _).trans
      (mul_le_mul_of_nonneg_left h (show (0 : ℝ) ≤ (L : ℝ) from L.property)))) hω
  have hu : Integrable u (μ n) :=
    Integrable.of_bound (F.continuous.measurable.comp (hX n)).aestronglyMeasurable ‖F‖
      (ae_of_all _ fun _ => F.norm_coe_le_norm _)
  have hv : Integrable v (μ n) :=
    Integrable.of_bound (F.continuous.measurable.comp (hY n)).aestronglyMeasurable ‖F‖
      (ae_of_all _ fun _ => F.norm_coe_le_norm _)
  have hBd : ∀ ω, ‖u ω - v ω‖ ≤ (L : ℝ) * ε + B.indicator (fun _ => C) ω := by
    intro ω
    rw [Real.norm_eq_abs, ← Real.dist_eq]
    by_cases hω : ω ∈ B
    · rw [Set.indicator_of_mem hω]
      exact (F.map_bounded'.choose_spec _ _).trans ((le_max_right _ _).trans
        (le_add_of_nonneg_left (mul_nonneg (show (0 : ℝ) ≤ (L : ℝ) from L.property) he.le)))
    · rw [Set.indicator_of_notMem hω, add_zero]
      exact le_of_not_gt hω
  have hBi : Integrable (B.indicator (fun _ => C)) (μ n) :=
    (integrable_const C).indicator hB
  have hmain : dist (∫ ω, u ω ∂μ n) (∫ ω, v ω ∂μ n) ≤ (L : ℝ) * ε + C * η := by
    rw [Real.dist_eq, ← integral_sub hu hv, ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    refine (integral_mono_ae (hu.sub hv).norm ((integrable_const _).add hBi)
      (ae_of_all _ hBd)).trans ?_
    change (∫ ω, (L : ℝ) * ε + B.indicator (fun _ => C) ω ∂μ n) ≤ (L : ℝ) * ε + C * η
    rw [integral_add (integrable_const _) hBi, integral_const, integral_indicator_const _ hB]
    have hm : (μ n).real B ≤ η := (ENNReal.toReal_mono ENNReal.ofReal_ne_top hBbound).trans_eq
      (ENNReal.toReal_ofReal hη.le)
    simp only [probReal_univ, smul_eq_mul, one_mul]
    rw [mul_comm C η]
    exact add_le_add_right (mul_le_mul_of_nonneg_right hm hC) _
  have hL0 : 0 ≤ (L : ℝ) := L.property
  have h1 : (L : ℝ) * ε ≤ ζ / 4 := by
    dsimp [ε]
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < 4 * ((L : ℝ) + 1))).mpr
    calc
      (L : ℝ) * ζ ≤ ((L : ℝ) + 1) * ζ :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hζ.le
      _ = _ := by ring
  have h2 : C * η ≤ ζ / 4 := by
    dsimp [η]
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < 4 * (C + 1))).mpr
    calc
      C * ζ ≤ (C + 1) * ζ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hζ.le
      _ = _ := by ring
  rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]
  exact hmain.trans_lt (by linarith)

noncomputable def positiveWFStep (N : ℕ) : ℝ :=
  if 0 < N then 1 / (N : ℝ) else 1

theorem positiveWFStep_pos (N : ℕ) : 0 < positiveWFStep N := by
  unfold positiveWFStep
  split
  · positivity
  · exact one_pos

noncomputable def countChain_halfLineJ1_pathLaw (N : ℕ) (C : FinChain (Fin (N+1))) (i : Fin (N + 1)) :
    @ProbabilityMeasure (HalfLineCadlag ℝ) (@borel _ (averagedHalfLineTopology ℝ)) := by
  exact ⟨C.observedGridBorelLaw (positiveWFStep_pos N) i
    (fun j : Fin (N + 1) => ((j : ℕ) : ℝ) / N),
    C.isProbabilityMeasure_observedGridBorelLaw _ _ _⟩

theorem countChain_halfLineJ1_of_interpolated
    (C : ∀ N : ℕ, FinChain (Fin (N+1))) (i : ∀ N : ℕ, Fin (N+1))
    {P : ProbabilityMeasure C(ℝ≥0,ℝ)}
    (hjump : ∀ {T ε η : ℝ}, 0 ≤ T → 0 < ε → 0 < η → ∀ᶠ N : ℕ in atTop,
      (C N).pathLaw (i N) {ω | ∃ k ≤ ⌊(N:ℝ)*T⌋₊,
        ε ≤ |((ω (k+1):ℕ):ℝ)/N-((ω k:ℕ):ℝ)/N|} ≤ ENNReal.ofReal η)
    (hweak : ∀ G : C(ℝ≥0,ℝ) →ᵇ ℝ, Tendsto (fun N : ℕ =>
      ∫ ω, G (rescaledPath (N:ℝ) (fun k => ((ω k:ℕ):ℝ)/N)) ∂(C N).pathLaw (i N))
      atTop (𝓝 (∫ w, G w ∂P))) :
    Tendsto (fun N => countChain_halfLineJ1_pathLaw N (C N) (i N)) atTop
      (𝓝 (continuousLaw_halfLineJ1 P)) := by
  apply tendsto_iff_forall_lipschitz_integral_tendsto.mpr
  intro F hbound ⟨L,hL⟩
  let F' : HalfLineCadlag ℝ →ᵇ ℝ := ⟨⟨F,hL.continuous⟩,hbound⟩
  have hcont : Continuous (HalfLineCadlag.ofContinuous (E := ℝ)) := by
    change @Continuous _ _ _
      (averagedHalfLineMetric ℝ).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace _
    rw [averagedHalfLineMetric_topology]
    exact continuous_halfLineOfContinuous
  let G : C(ℝ≥0, ℝ) →ᵇ ℝ :=
    ⟨⟨fun p => F (HalfLineCadlag.ofContinuous p),hL.continuous.comp hcont⟩,
      ⟨hbound.choose, fun p q => hbound.choose_spec _ _⟩⟩
  let Ω (N : ℕ) := ℕ → Fin (N + 1)
  let μ (N : ℕ) : Measure (Ω N) := (C N).pathLaw (i N)
  let a (N : ℕ) (ω : Ω N) (k : ℕ) := ((ω k : ℕ) : ℝ) / N
  let X (N : ℕ) (ω : Ω N) := HalfLineCadlag.grid (positiveWFStep_pos N) (a N ω)
  let Y (N : ℕ) (ω : Ω N) :=
    HalfLineCadlag.ofContinuous (rescaledPath (N : ℝ) (a N ω))
  have hX (N : ℕ) : Measurable (X N) := FinChain.measurable_observed_grid_borel
    (positiveWFStep_pos N) (fun j : Fin (N+1) => ((j : ℕ) : ℝ) / N)
  have hY (N : ℕ) : Measurable (Y N) :=
    hcont.measurable.comp (measurable_rescaledPath (fun j : Fin (N+1) => ((j : ℕ) : ℝ) / N) _)
  let : ∀ N, IsProbabilityMeasure (μ N) := fun _ => inferInstance
  have hclose (ε η : ℝ) (hε : 0 < ε) (hη : 0 < η) :
      ∀ᶠ N in atTop, μ N {ω | ε < dist (X N ω) (Y N ω)} ≤ ENNReal.ofReal η := by
    obtain ⟨H,_,δ,hδ,hbridge⟩ := exists_horizon_for_averagedHalfLineMetric (E := ℝ) hε
    filter_upwards [eventually_ge_atTop 1, hjump H.property hδ hη]
      with N hN hn
    refine (measure_mono ?_).trans hn
    intro ω hw
    change ∃ k ≤ ⌊(N : ℝ) * (H : ℝ)⌋₊, δ ≤ |a N ω (k+1) - a N ω k|
    by_contra! hbad
    have hNr : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    have heq : positiveWFStep N = 1 / (N : ℝ) := by
      simp [positiveWFStep, show 0 < N by omega]
    have hall : ∀ k ≤ ⌊(N : ℝ) * (H : ℝ)⌋₊, |a N ω (k+1) - a N ω k| ≤ δ := by
      intro k hk
      exact (hbad k hk).le
    apply (not_lt_of_ge (hbridge (X N ω) (Y N ω) ?_).le) hw
    intro t ht
    change dist (a N ω ⌊(t : ℝ) / positiveWFStep N⌋₊)
      (rescaledPath (N : ℝ) (a N ω) t) ≤ δ
    rw [heq]
    exact dist_grid_rescaled_value_le_on_horizon hNr H (a N ω) hall t ht
  have hD := tendsto_integral_coupled_of_close_in_probability μ X Y hX hY hclose F' hL
  have hG := hweak G
  have hR (N : ℕ) : (∫ u, F u ∂countChain_halfLineJ1_pathLaw N (C N) (i N)) = ∫ ω, F (X N ω) ∂μ N :=
    integral_map (hX N).aemeasurable hL.continuous.measurable.aestronglyMeasurable
  have hLmt : (∫ u, F u ∂continuousLaw_halfLineJ1 P) = ∫ w, G w ∂P :=
    integral_map hcont.measurable.aemeasurable hL.continuous.measurable.aestronglyMeasurable
  simp_rw [hR,hLmt]
  apply tendsto_iff_dist_tendsto_zero.mpr
  let f (N : ℕ) := ∫ ω, F (X N ω) ∂μ N
  let g (N : ℕ) := ∫ ω, F (Y N ω) ∂μ N
  let l := ∫ w, G w ∂P
  have hd : Tendsto (fun N => dist (f N) (g N)) atTop (𝓝 0) := hD
  have hg : Tendsto (fun N => dist (g N) l) atTop (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mp hG
  exact squeeze_zero (fun _ => dist_nonneg) (fun N => dist_triangle (f N) (g N) l)
    (by simpa only [zero_add] using hd.add hg)

noncomputable def wfChain_halfLineJ1_pathLaw (N : ℕ) (i : Fin (N + 1)) :
    @ProbabilityMeasure (HalfLineCadlag ℝ) (@borel _ (averagedHalfLineTopology ℝ)) := by
  exact ⟨(wfChain N).observedGridBorelLaw (positiveWFStep_pos N) i
    (fun j : Fin (N + 1) => ((j : ℕ) : ℝ) / N),
    (wfChain N).isProbabilityMeasure_observedGridBorelLaw _ _ _⟩

theorem wfChain_halfLineJ1_pathLaw_tendsto_wrightFisherDiffusion
    (i : ∀ N : ℕ, Fin (N + 1)) {x : ℝ}
    (hx : Tendsto (fun N : ℕ => ((i N : ℕ) : ℝ) / N) atTop (𝓝 x))
    {P : ProbabilityMeasure C(ℝ≥0, ℝ)} (hP : IsWrightFisherDiffusionLaw x P) :
    Tendsto (fun N => wfChain_halfLineJ1_pathLaw N (i N)) atTop
      (𝓝 (continuousLaw_halfLineJ1 P)) := by
  exact countChain_halfLineJ1_of_interpolated wfChain i
    (fun hT hε hη => wfChain_eventually_small_maxJump i hT hε hη)
    (wfChain_pathLaw_tendsto_wrightFisherDiffusion i hx hP)

end Rhone.Diffusion
