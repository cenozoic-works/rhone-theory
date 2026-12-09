/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.PathSpace.CompactStepTightness
public import Rhone.MarkovChain.PathConvergence.HalfLineBorelLaw
public import Rhone.MarkovChain.PathConvergence.HalfLineJ1Metric

/-! # Borel half-line J1 weak limits of neutral chains -/

@[expose] public section

namespace Rhone.Diffusion
open Filter Topology MeasureTheory Rhone.MarkovChain
open scoped NNReal ENNReal BoundedContinuousFunction

theorem continuous_halfLineOfContinuous :
    @Continuous _ _ _ (averagedHalfLineTopology ℝ)
      (HalfLineCadlag.ofContinuous (E := ℝ)) := by
  let : TopologicalSpace (HalfLineCadlag ℝ) := averagedHalfLineTopology ℝ
  apply continuous_iff_continuousAt.mpr
  intro p
  apply averagedHalfLine_iff_compact_continuityCuts.mpr
  intro T hT _
  exact (continuous_restrictContinuousJ1 hT.le).tendsto p

theorem dist_grid_rescaled_value_le_on_horizon {τ d : ℝ} (hτ : 0 < τ)
    (H : ℝ≥0) (a : ℕ → ℝ) (hd : ∀ k ≤ ⌊τ * (H : ℝ)⌋₊, |a (k + 1) - a k| ≤ d) :
    ∀ t ≤ H, dist ((HalfLineCadlag.grid (show 0 < 1 / τ by positivity) a).val t)
      (rescaledPath τ a t) ≤ d := by
  intro t ht
  have hu : 0 ≤ τ * (t : ℝ) := mul_nonneg hτ.le t.property
  change dist (a ⌊(t : ℝ) / (1 / τ)⌋₊) (interpolate a (τ * (t : ℝ))) ≤ d
  rw [one_div, div_inv_eq_mul, mul_comm (t : ℝ), interpolate_eq_floor a hu, Real.dist_eq]
  let q := τ * (t : ℝ) - (⌊τ * (t : ℝ)⌋₊ : ℝ)
  have hq₀ : 0 ≤ q := sub_nonneg.mpr (Nat.floor_le hu)
  have hq₁ : q ≤ 1 := by
    dsimp [q]
    linarith [Nat.lt_floor_add_one (τ * (t : ℝ))]
  let b := a (⌊τ * (t : ℝ)⌋₊ + 1) - a ⌊τ * (t : ℝ)⌋₊
  have hb : a ⌊τ * (t : ℝ)⌋₊ - (a ⌊τ * (t : ℝ)⌋₊ + q * b) = -(q*b) := by ring
  rw [hb, abs_neg, abs_mul, abs_of_nonneg hq₀]
  exact (mul_le_of_le_one_left (abs_nonneg b) hq₁).trans
    (hd _ (Nat.floor_mono (mul_le_mul_of_nonneg_left ht hτ.le)))

private theorem tendsto_integral_coupled_of_uniform_close {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (X Y : ∀ n, Ω n → E) (hX : ∀ n, Measurable (X n)) (hY : ∀ n, Measurable (Y n))
    (hclose : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ᵐ ω ∂μ n, dist (X n ω) (Y n ω) ≤ ε)
    (F : E →ᵇ ℝ) {L : ℝ≥0} (hF : LipschitzWith L F) :
    Tendsto (fun n => dist (∫ ω, F (X n ω) ∂μ n) (∫ ω, F (Y n ω) ∂μ n)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro η hη
  let ε : ℝ := η / (2 * ((L : ℝ) + 1))
  have he : 0 < ε := by dsimp [ε]; positivity
  filter_upwards [hclose ε he] with n hn
  have hXi : Integrable (fun ω => F (X n ω)) (μ n) :=
    Integrable.of_bound (F.continuous.measurable.comp (hX n)).aestronglyMeasurable ‖F‖
      (ae_of_all _ fun _ => F.norm_coe_le_norm _)
  have hYi : Integrable (fun ω => F (Y n ω)) (μ n) :=
    Integrable.of_bound (F.continuous.measurable.comp (hY n)).aestronglyMeasurable ‖F‖
      (ae_of_all _ fun _ => F.norm_coe_le_norm _)
  have hbound : dist (∫ ω, F (X n ω) ∂μ n) (∫ ω, F (Y n ω) ∂μ n) ≤ (L : ℝ) * ε := by
    rw [Real.dist_eq, ← integral_sub hXi hYi, ← Real.norm_eq_abs]
    apply (norm_integral_le_of_norm_le_const (C := (L : ℝ) * ε) ?_).trans_eq
      (by simp)
    filter_upwards [hn] with ω hω
    rw [Real.norm_eq_abs, ← Real.dist_eq]
    exact (hF.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left hω L.property)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]
  exact hbound.trans_lt (by
    dsimp [ε]
    rw [← mul_div_assoc]
    apply (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * ((L : ℝ) + 1))).mpr
    calc
      (L : ℝ) * η < (2 * ((L : ℝ) + 1)) * η :=
        mul_lt_mul_of_pos_right (by linarith [show (0 : ℝ) ≤ (L : ℝ) from L.property]) hη
      _ = _ := mul_comm _ _)

noncomputable local instance : MetricSpace (HalfLineCadlag ℝ) := averagedHalfLineMetric ℝ
noncomputable local instance : TopologicalSpace (HalfLineCadlag ℝ) :=
  (averagedHalfLineMetric ℝ).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
noncomputable local instance : MeasurableSpace (HalfLineCadlag ℝ) :=
  @borel _ (averagedHalfLineTopology ℝ)
local instance : BorelSpace (HalfLineCadlag ℝ) :=
  ⟨congrArg (@borel (HalfLineCadlag ℝ)) (averagedHalfLineMetric_topology ℝ).symm⟩

noncomputable def positiveMoranStep (N : ℕ) : ℝ :=
  if 0 < N then 1 / ((N : ℝ)^2 / 2) else 1

theorem positiveMoranStep_pos (N : ℕ) : 0 < positiveMoranStep N := by
  unfold positiveMoranStep
  split
  · positivity
  · exact one_pos

noncomputable def moranChain_halfLineJ1_pathLaw (N : ℕ) (i : Fin (N + 1)) :
    @ProbabilityMeasure (HalfLineCadlag ℝ) (@borel _ (averagedHalfLineTopology ℝ)) := by
  exact ⟨(moranChain N 1 one_pos).observedGridBorelLaw (positiveMoranStep_pos N) i
    (fun j : Fin (N + 1) => ((j : ℕ) : ℝ) / N),
    (moranChain N 1 one_pos).isProbabilityMeasure_observedGridBorelLaw _ _ _⟩

noncomputable def continuousLaw_halfLineJ1 (P : ProbabilityMeasure C(ℝ≥0, ℝ)) :
    @ProbabilityMeasure (HalfLineCadlag ℝ) (@borel _ (averagedHalfLineTopology ℝ)) := by
  exact P.map HalfLineCadlag.ofContinuous

theorem moranChain_halfLineJ1_pathLaw_tendsto_wrightFisherDiffusion
    (i : ∀ N : ℕ, Fin (N + 1)) {x : ℝ}
    (hx : Tendsto (fun N : ℕ => ((i N : ℕ) : ℝ) / N) atTop (𝓝 x))
    {P : ProbabilityMeasure C(ℝ≥0, ℝ)} (hP : IsWrightFisherDiffusionLaw x P) :
    Tendsto (fun N => moranChain_halfLineJ1_pathLaw N (i N)) atTop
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
  let μ (N : ℕ) : Measure (Ω N) := (moranChain N 1 one_pos).pathLaw (i N)
  let a (N : ℕ) (ω : Ω N) (k : ℕ) := ((ω k : ℕ) : ℝ) / N
  let X (N : ℕ) (ω : Ω N) := HalfLineCadlag.grid (positiveMoranStep_pos N) (a N ω)
  let Y (N : ℕ) (ω : Ω N) :=
    HalfLineCadlag.ofContinuous (rescaledPath ((N : ℝ)^2/2) (a N ω))
  have hX (N : ℕ) : Measurable (X N) := FinChain.measurable_observed_grid_borel
    (positiveMoranStep_pos N) (fun j : Fin (N+1) => ((j : ℕ) : ℝ) / N)
  have hY (N : ℕ) : Measurable (Y N) :=
    hcont.measurable.comp (measurable_rescaledPath (fun j : Fin (N+1) => ((j : ℕ) : ℝ) / N) _)
  let : ∀ N, IsProbabilityMeasure (μ N) := fun _ => inferInstance
  have hclose (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ N in atTop, ∀ᵐ ω ∂μ N, dist (X N ω) (Y N ω) ≤ ε := by
    obtain ⟨H,_,δ,hδ,hbridge⟩ := exists_horizon_for_averagedHalfLineMetric (E := ℝ) hε
    have htail := (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).eventually_lt_const hδ
    filter_upwards [eventually_ge_atTop 1,htail] with N hN hn
    have hNr : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    filter_upwards [(moranChain N 1 one_pos).ae_pathLaw_step_ne_zero (i N)] with ω hω
    apply (hbridge (X N ω) (Y N ω) ?_).le
    have heq : positiveMoranStep N = 1 / ((N : ℝ)^2 / 2) := by
      simp [positiveMoranStep, show 0 < N by omega]
    intro t ht
    change dist (a N ω ⌊(t : ℝ) / positiveMoranStep N⌋₊)
      (rescaledPath ((N : ℝ)^2/2) (a N ω) t) ≤ δ
    rw [heq]
    exact (dist_grid_rescaled_value_le_on_horizon (by positivity : 0 < (N : ℝ)^2/2) H
      (a N ω) (fun k _ => moranChain_abs_freq_change_le_of_ne_zero hN (hω k)) t ht).trans hn.le
  have hD := tendsto_integral_coupled_of_uniform_close μ X Y hX hY hclose F' hL
  have hG := moranChain_pathLaw_tendsto_wrightFisherDiffusion i hx hP G
  have hR (N : ℕ) : (∫ u, F u ∂moranChain_halfLineJ1_pathLaw N (i N)) = ∫ ω, F (X N ω) ∂μ N :=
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

end Rhone.Diffusion
