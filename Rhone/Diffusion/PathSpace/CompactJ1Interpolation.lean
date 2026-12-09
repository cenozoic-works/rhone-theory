/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.PathSpace.NeutralChainPathTightness
public import Rhone.MarkovChain.PathConvergence.IntegerGridPath
public import Rhone.MarkovChain.JumpProcesses.CoarseningJumpBound
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.Topology.ContinuousMap.Compact

/-! # Compact J1 comparison of grid paths with continuous interpolation -/

@[expose] public section

namespace Rhone.Diffusion

open Filter Topology MeasureTheory Rhone.MarkovChain
open Rhone.MarkovChain.External.RandomTrees.Skorokhod
open scoped NNReal BoundedContinuousFunction

def compactJ1OfContinuousMap {T : ℝ} {E : Type*} [TopologicalSpace E]
    (w : C(Set.Icc (0 : ℝ) T, E)) : D T E :=
  ⟨w, w.continuous.isCadlag⟩

theorem continuous_compactJ1OfContinuousMap {T : ℝ} {E : Type*} [MetricSpace E]
    (hT : 0 ≤ T) : Continuous (compactJ1OfContinuousMap : C(Set.Icc (0 : ℝ) T, E) → D T E) := by
  let : Nonempty (Set.Icc (0 : ℝ) T) := ⟨⟨0, le_rfl, hT⟩⟩
  apply LipschitzWith.continuous (K := 1)
  apply LipschitzWith.of_dist_le_mul
  intro f g
  simp only [NNReal.coe_one, one_mul]
  refine (dist_le_iSup_dist _ _).trans (ciSup_le fun t => ?_)
  exact ContinuousMap.dist_apply_le_dist t

def restrictContinuousJ1 (T : ℝ) {E : Type*} [TopologicalSpace E]
    (w : C(ℝ≥0, E)) : D T E :=
  compactJ1OfContinuousMap (w.comp ⟨fun t => ⟨(t : ℝ), t.property.1⟩, by fun_prop⟩)

theorem continuous_restrictContinuousJ1 {T : ℝ} {E : Type*} [MetricSpace E] (hT : 0 ≤ T) :
    Continuous (restrictContinuousJ1 T : C(ℝ≥0, E) → D T E) := by
  exact (continuous_compactJ1OfContinuousMap (E := E) hT).comp (ContinuousMap.continuous_precomp _)

theorem dist_grid_rescaledPath_le_on_horizon {T τ d : ℝ} (hT : 0 < T) (hτ : 0 < τ)
    (a : ℕ → ℝ) (hd : ∀ k ≤ ⌊τ*T⌋₊, |a (k+1) - a k| ≤ d) :
    dist (integerGridPath (1 / τ) hT a) (restrictContinuousJ1 T (rescaledPath τ a)) ≤ d := by
  let : Nonempty (Set.Icc (0 : ℝ) T) := ⟨⟨0, le_rfl, hT.le⟩⟩
  refine (dist_le_iSup_dist _ _).trans (ciSup_le fun t => ?_)
  have hu : 0 ≤ τ * (t : ℝ) := mul_nonneg hτ.le t.property.1
  rw [integerGridPath_apply (by positivity) hT]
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
    (hd _ (Nat.floor_mono (mul_le_mul_of_nonneg_left t.2.2 hτ.le)))

theorem dist_grid_rescaledPath_le {T τ d : ℝ} (hT : 0 < T) (hτ : 0 < τ)
    (a : ℕ → ℝ) (hd : ∀ k, |a (k+1) - a k| ≤ d) :
    dist (integerGridPath (1 / τ) hT a) (restrictContinuousJ1 T (rescaledPath τ a)) ≤ d :=
  dist_grid_rescaledPath_le_on_horizon hT hτ a (fun k _ => hd k)

theorem ae_moran_dist_grid_rescaledPath_le {T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 1 ≤ N)
    (x : Fin (N + 1)) :
    ∀ᵐ ω ∂(moranChain N 1 one_pos).pathLaw x,
      dist (integerGridPath (1 / ((N : ℝ)^2 / 2)) hT
          (fun m => ((ω m : ℕ) : ℝ) / N))
        (restrictContinuousJ1 T
          (rescaledPath ((N : ℝ)^2 / 2) (fun m => ((ω m : ℕ) : ℝ) / N))) ≤ 1 / (N : ℝ) := by
  filter_upwards [(moranChain N 1 one_pos).ae_pathLaw_step_ne_zero x] with ω hω
  have hNr : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  exact dist_grid_rescaledPath_le hT (by positivity) _ fun k =>
    moranChain_abs_freq_change_le_of_ne_zero hN (hω k)

noncomputable def moranGrid {T : ℝ} (hT : 0 < T) (N : ℕ)
    (ω : ℕ → Fin (N + 1)) : D T ℝ :=
  integerGridPath (1 / ((N : ℝ)^2 / 2)) hT (fun m => ((ω m : ℕ) : ℝ) / N)

theorem measurable_moranGrid {T : ℝ} (hT : 0 < T) (N : ℕ)
    [MeasurableSpace (D T ℝ)] [BorelSpace (D T ℝ)] :
    Measurable (moranGrid hT N) :=
  (measurable_integerGridPath _ hT).comp
    (Measurable.of_eval fun j =>
      (Measurable.of_discrete (f := fun a : Fin (N + 1) => ((a : ℕ) : ℝ) / N)).comp
        (measurable_pi_apply j))

noncomputable def moranChain_compactJ1_pathLaw {T : ℝ} (hT : 0 < T) (N : ℕ)
    (i : Fin (N + 1)) [MeasurableSpace (D T ℝ)] [BorelSpace (D T ℝ)] :
    ProbabilityMeasure (D T ℝ) :=
  ProbabilityMeasure.map
    (⟨(moranChain N 1 one_pos).pathLaw i, inferInstance⟩ :
      ProbabilityMeasure (ℕ → Fin (N + 1)))
    (moranGrid hT N)

set_option maxHeartbeats 1200000 in
theorem moranChain_compactJ1_pathLaw_tendsto_wrightFisherDiffusion
    {T : ℝ} (hT : 0 < T) [MeasurableSpace (D T ℝ)] [BorelSpace (D T ℝ)]
    (i : ∀ N : ℕ, Fin (N + 1)) {x : ℝ}
    (hx : Tendsto (fun N : ℕ => ((i N : ℕ) : ℝ) / N) atTop (𝓝 x))
    {P : ProbabilityMeasure C(ℝ≥0, ℝ)} (hP : IsWrightFisherDiffusionLaw x P) :
    Tendsto (fun N => moranChain_compactJ1_pathLaw hT N (i N)) atTop
      (𝓝 (P.map (restrictContinuousJ1 T))) := by
  apply tendsto_iff_forall_lipschitz_integral_tendsto.2
  intro F hF ⟨L, hL⟩
  let G : C(ℝ≥0, ℝ) →ᵇ ℝ :=
    ⟨⟨fun w => F (restrictContinuousJ1 T w),
      hL.continuous.comp (continuous_restrictContinuousJ1 hT.le)⟩,
      ⟨hF.choose, fun a b => hF.choose_spec _ _⟩⟩
  let f (N : ℕ) := ∫ ω, F (moranGrid hT N ω) ∂(moranChain N 1 one_pos).pathLaw (i N)
  let g (N : ℕ) :=
    ∫ ω, G (rescaledPath ((N : ℝ)^2 / 2) (fun m => ((ω m : ℕ) : ℝ) / N))
      ∂(moranChain N 1 one_pos).pathLaw (i N)
  have hfm (N : ℕ) :
      (∫ u, F u ∂moranChain_compactJ1_pathLaw hT N (i N)) = f N := by
    change (∫ u, F u ∂((moranChain N 1 one_pos).pathLaw (i N)).map (moranGrid hT N)) = f N
    exact integral_map (measurable_moranGrid hT N).aemeasurable
      hL.continuous.measurable.aestronglyMeasurable
  have hpm : (∫ u, F u ∂(P.map (restrictContinuousJ1 T) : Measure (D T ℝ))) =
      ∫ w, G w ∂P := by
    change (∫ u, F u ∂(P : Measure C(ℝ≥0, ℝ)).map (restrictContinuousJ1 T)) = _
    exact integral_map
      (continuous_restrictContinuousJ1 (E := ℝ) hT.le).measurable.aemeasurable
      hL.continuous.measurable.aestronglyMeasurable
  simp_rw [hfm, hpm]
  have hg : Tendsto g atTop (𝓝 (∫ w, G w ∂P)) :=
    moranChain_pathLaw_tendsto_wrightFisherDiffusion i hx hP G
  have hdist : Tendsto (fun N => dist (f N) (g N)) atTop (𝓝 0) := by
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ => dist_nonneg) ?_
      (tendsto_const_div_atTop_nhds_zero_nat (L : ℝ))
    filter_upwards [eventually_ge_atTop 1] with N hN
    let μ := (moranChain N 1 one_pos).pathLaw (i N)
    let u := fun ω : ℕ → Fin (N + 1) => F (moranGrid hT N ω)
    let v := fun ω : ℕ → Fin (N + 1) =>
      G (rescaledPath ((N : ℝ)^2 / 2) (fun m => ((ω m : ℕ) : ℝ) / N))
    let F' : D T ℝ →ᵇ ℝ :=
      ⟨⟨F, hL.continuous⟩, hF⟩
    have hu : Integrable u μ :=
      Integrable.of_bound
        (hL.continuous.measurable.comp (measurable_moranGrid hT N)).aestronglyMeasurable ‖F'‖
        (ae_of_all _ fun ω => F'.norm_coe_le_norm (moranGrid hT N ω))
    have hv : Integrable v μ :=
      Integrable.of_bound (G.continuous.measurable.comp
        (measurable_rescaledPath (fun j : Fin (N + 1) => ((j : ℕ) : ℝ) / N)
          ((N : ℝ)^2 / 2))).aestronglyMeasurable ‖G‖
        (ae_of_all _ fun _ => G.norm_coe_le_norm _)
    change dist (∫ ω, u ω ∂μ) (∫ ω, v ω ∂μ) ≤ (L : ℝ) / N
    rw [Real.dist_eq, ← integral_sub hu hv, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C := (L : ℝ) / N) ?_).trans_eq (by simp [μ])
    filter_upwards [ae_moran_dist_grid_rescaledPath_le hT hN (i N)] with ω hω
    rw [Real.norm_eq_abs, ← Real.dist_eq]
    change dist (F (moranGrid hT N ω)) (F (restrictContinuousJ1 T
      (rescaledPath ((N : ℝ)^2 / 2) (fun m => ((ω m : ℕ) : ℝ) / N)))) ≤ _
    refine (hL.dist_le_mul _ _).trans ?_
    calc
      _ ≤ (L : ℝ) * (1 / (N : ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ L.property
        exact hω
      _ = _ := by ring
  exact hg.congr_dist (by simpa only [dist_comm] using hdist)

theorem isTightMeasureSet_map_restrictContinuousJ1 {T : ℝ} (hT : 0 ≤ T)
    [MeasurableSpace (D T ℝ)] [BorelSpace (D T ℝ)] (M : ℕ → ProbabilityMeasure C(ℝ≥0, ℝ))
    (h : IsTightMeasureSet (Set.range fun N => (M N : Measure C(ℝ≥0, ℝ)))) :
    IsTightMeasureSet (Set.range fun N => ((M N).map (restrictContinuousJ1 T) : Measure (D T ℝ))) := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at h ⊢
  intro ε hε
  obtain ⟨K, hK, hM⟩ := h ε hε
  have hR := continuous_restrictContinuousJ1 (E := ℝ) hT
  have hK' := hK.image hR
  refine ⟨restrictContinuousJ1 T '' K, hK', ?_⟩
  rintro μ ⟨N, rfl⟩
  change ((M N : Measure C(ℝ≥0, ℝ)).map (restrictContinuousJ1 T))
    (restrictContinuousJ1 T '' K)ᶜ ≤ ε
  rw [Measure.map_apply hR.measurable hK'.isClosed.measurableSet.compl]
  refine (measure_mono ?_).trans (hM _ (Set.mem_range_self N))
  intro w hw hmem
  exact hw ⟨w, hmem, rfl⟩

theorem wfChain_compactJ1_interpolatedPathLaw_tight {T : ℝ} (hT : 0 ≤ T)
    [MeasurableSpace (D T ℝ)] [BorelSpace (D T ℝ)] (i : ∀ N : ℕ, Fin (N + 1)) :
    IsTightMeasureSet (Set.range fun N =>
      ((chainPathLaw (wfChain N) (fun j => ((j : ℕ) : ℝ) / N) (N : ℝ) (i N)).map
        (restrictContinuousJ1 T) : Measure (D T ℝ))) := by
  apply isTightMeasureSet_map_restrictContinuousJ1 hT
  convert wfChain_interpolatedPathLaw_tight i using 1
  ext μ
  simp

theorem moranChain_compactJ1_interpolatedPathLaw_tight {T : ℝ} (hT : 0 ≤ T)
    [MeasurableSpace (D T ℝ)] [BorelSpace (D T ℝ)] (i : ∀ N : ℕ, Fin (N + 1)) :
    IsTightMeasureSet (Set.range fun N =>
      ((chainPathLaw (moranChain N 1 one_pos) (fun j => ((j : ℕ) : ℝ) / N)
          ((N : ℝ)^2 / 2) (i N)).map (restrictContinuousJ1 T) : Measure (D T ℝ))) := by
  apply isTightMeasureSet_map_restrictContinuousJ1 hT
  convert moranChain_interpolatedPathLaw_tight i using 1
  ext μ
  simp

end Rhone.Diffusion
