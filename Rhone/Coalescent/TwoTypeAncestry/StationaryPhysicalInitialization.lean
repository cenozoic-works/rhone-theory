/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.TwoTypeAncestry.PhysicalBackwardChain
public import Rhone.Coalescent.KingmanRestriction
public import Rhone.MarkovChain.LumpingTrajectory

/-! # Stationary samples and the projected genealogy law -/

@[expose] public section

noncomputable section

namespace Rhone.MarkovChain.TwoTypeAugmented

open Finset MeasureTheory ProbabilityTheory Matrix Filter
open Rhone.Coalescent
open scoped ENNReal Topology

variable {N : ℕ} {α : Type*} [Fintype α] [DecidableEq α]

def uniformInjectiveSample (hα : Fintype.card α ≤ N) : Measure (α → Fin N) := by
  classical
  let S := univ.filter (fun f : α → Fin N => Function.Injective f)
  have hne : S.Nonempty := by
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
      (α := α) (β := Fin N) (by simpa using hα)
    exact ⟨e, by simp [S, e.injective]⟩
  exact (PMF.uniformOfFinset S hne).toMeasure

instance (hα : Fintype.card α ≤ N) : IsProbabilityMeasure (uniformInjectiveSample hα) := by
  unfold uniformInjectiveSample
  infer_instance

theorem uniformInjectiveSample_injective (hα : Fintype.card α ≤ N) :
    uniformInjectiveSample hα {f | Function.Injective f} = 1 := by
  classical
  unfold uniformInjectiveSample
  rw [PMF.toMeasure_uniformOfFinset_apply _ _ MeasurableSet.of_discrete]
  have hs : (univ.filter (fun f : α → Fin N => Function.Injective f)).Nonempty := by
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
      (α := α) (β := Fin N) (by simpa using hα)
    exact ⟨e, by simp [e.injective]⟩
  have hne : ((univ.filter (fun f : α → Fin N => Function.Injective f)).card : ℝ≥0∞) ≠ 0 :=
    by exact_mod_cast (Finset.card_pos.mpr hs).ne'
  rw [filter_filter]
  simp only [Set.mem_ofPred_eq, and_self]
  exact ENNReal.div_self hne (by simp)

def twoTypeStationaryRosterLaw (π : Fin (N + 1) → ℝ) (hπ₀ : ∀ j, 0 ≤ π j)
    (hπsum : ∑ j, π j = 1) : Measure (Fin N → Bool) :=
  (PMF.ofFintype (fun r => ENNReal.ofReal (twoTypeStationaryRosterWeight N π r)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun r _ => twoTypeStationaryRosterWeight_nonneg N π hπ₀ r),
      twoTypeStationaryRosterWeight_sum N π hπsum, ENNReal.ofReal_one])).toMeasure

instance (π : Fin (N + 1) → ℝ) (hπ₀ : ∀ j, 0 ≤ π j) (hπsum : ∑ j, π j = 1) :
    IsProbabilityMeasure (twoTypeStationaryRosterLaw π hπ₀ hπsum) := by
  unfold twoTypeStationaryRosterLaw
  infer_instance

theorem twoTypeStationaryRosterLaw_singleton (π : Fin (N + 1) → ℝ) (hπ₀ : ∀ j, 0 ≤ π j)
    (hπsum : ∑ j, π j = 1) (r : Fin N → Bool) :
    twoTypeStationaryRosterLaw π hπ₀ hπsum {r} =
      ENNReal.ofReal (twoTypeStationaryRosterWeight N π r) := by
  unfold twoTypeStationaryRosterLaw
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton r)]
  rfl

theorem twoTypeStationaryRosterLaw_count (π : Fin (N + 1) → ℝ) (hπ₀ : ∀ j, 0 ≤ π j)
    (hπsum : ∑ j, π j = 1) (j : Fin (N + 1)) :
    twoTypeStationaryRosterLaw π hπ₀ hπsum {r | twoTypeRosterCountIndex r = j} =
      ENNReal.ofReal (π j) := by
  have he : {r : Fin N → Bool | twoTypeRosterCountIndex r = j} =
      ((univ.filter fun r : Fin N → Bool => twoTypeRosterCountIndex r = j) : Set _) := by
    ext r
    simp
  rw [he, ← sum_measure_singleton]
  simp_rw [twoTypeStationaryRosterLaw_singleton]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun r _ => twoTypeStationaryRosterWeight_nonneg N π hπ₀ r),
    twoTypeStationaryRosterWeight_count]

def stationaryPhysicalInitialLaw (hα : Fintype.card α ≤ N) (π : Fin (N + 1) → ℝ)
    (hπ₀ : ∀ j, 0 ≤ π j) (hπsum : ∑ j, π j = 1) : Measure (PhysicalState N α) :=
  (twoTypeStationaryRosterLaw π hπ₀ hπsum).prod (uniformInjectiveSample hα)

instance (hα : Fintype.card α ≤ N) (π : Fin (N + 1) → ℝ) (hπ₀ : ∀ j, 0 ≤ π j)
    (hπsum : ∑ j, π j = 1) :
    IsProbabilityMeasure (stationaryPhysicalInitialLaw hα π hπ₀ hπsum) := by
  unfold stationaryPhysicalInitialLaw
  infer_instance

theorem projectPhysicalLineages_quiet_bot (r : Fin N → Bool) (f : α → Fin N)
    (hr : twoTypeRosterCountIndex r = 0) (hf : Function.Injective f) :
    projectPhysicalLineages r f = TwoTypeLineageState.quiet ⊥ := by
  have hpart : (projectPhysicalLineages r f).partition = ⊥ := by
    rw [projectPhysicalLineages_partition]
    apply finpartition_eq_of_mem_part_iff
    intro i k
    rw [mem_part_kerPartition, part_bot, mem_singleton, hf.eq_iff, eq_comm]
  rw [TwoTypeLineageState.eq_quiet_of_count_eq_zero (projectPhysicalLineages r f) hr, hpart]

theorem stationaryPhysicalInitialLaw_project_quiet (hα : Fintype.card α ≤ N)
    (π : Fin (N + 1) → ℝ) (hπ₀ : ∀ j, 0 ≤ π j) (hπsum : ∑ j, π j = 1) :
    ((stationaryPhysicalInitialLaw hα π hπ₀ hπsum).map
      (fun z => projectPhysicalLineages z.1 z.2)) {TwoTypeLineageState.quiet ⊥} =
      ENNReal.ofReal (π 0) := by
  let C : Set (Fin N → Bool) := {r | twoTypeRosterCountIndex r = 0}
  let I : Set (α → Fin N) := {f | Function.Injective f}
  let F := fun z : PhysicalState N α => projectPhysicalLineages z.1 z.2
  let μ := stationaryPhysicalInitialLaw hα π hπ₀ hπsum
  let E := F ⁻¹' {TwoTypeLineageState.quiet ⊥}
  have hl : C ×ˢ I ⊆ E := by
    intro z hz
    exact projectPhysicalLineages_quiet_bot z.1 z.2 hz.1 hz.2
  have hu : E ⊆ C ×ˢ Set.univ := by
    intro z hz
    exact ⟨congrArg TwoTypeLineageState.count (Set.mem_singleton_iff.mp hz), Set.mem_univ _⟩
  have hC : twoTypeStationaryRosterLaw π hπ₀ hπsum C = ENNReal.ofReal (π 0) :=
    twoTypeStationaryRosterLaw_count π hπ₀ hπsum 0
  have hμl : μ (C ×ˢ I) = ENNReal.ofReal (π 0) := by
    unfold μ stationaryPhysicalInitialLaw
    rw [Measure.prod_prod, hC, uniformInjectiveSample_injective, mul_one]
  have hμu : μ (C ×ˢ Set.univ) = ENNReal.ofReal (π 0) := by
    unfold μ stationaryPhysicalInitialLaw
    rw [Measure.prod_prod, hC, measure_univ, mul_one]
  change μ.map F {TwoTypeLineageState.quiet ⊥} = _
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
  exact le_antisymm ((measure_mono hu).trans_eq hμu) (hμl.symm.trans_le (measure_mono hl))

theorem map_law_of_finChain_lumps {S T : Type*} [Fintype S] [Fintype T]
    [DecidableEq T]
    [MeasurableSpace S] [MeasurableSpace T] [DiscreteMeasurableSpace S]
    [DiscreteMeasurableSpace T] (C : FinChain S) (D : FinChain T) (f : S → T)
    (hL : C.Lumps f D) (μ : Measure S) :
    (C.toProcess.law μ).map (fun p t => f (p t)) = D.toProcess.law (μ.map f) := by
  classical
  have hf : Measurable f := Measurable.of_discrete
  have hp : Measurable (fun (p : ℕ → S) t => f (p t)) :=
    Measurable.of_eval fun t => hf.comp (measurable_pi_apply t)
  ext E hE
  rw [Measure.map_apply hp hE, DiscreteProcess.law, DiscreteProcess.law,
    Measure.bind_apply (hp hE) (Kernel.aemeasurable _),
    Measure.bind_apply hE (Kernel.aemeasurable _),
    lintegral_map (Kernel.measurable_coe _ hE) hf]
  apply lintegral_congr
  intro x
  have hx := congrArg (fun ν : Measure (ℕ → T) => ν E) (hL.map_pathLaw x)
  rw [Measure.map_apply hp hE] at hx
  exact hx

theorem map_law_fdd_of_finChain_lumps {S T J U : Type*} [Fintype S] [Fintype T]
    [DecidableEq T] [MeasurableSpace S] [MeasurableSpace T] [MeasurableSpace U]
    [DiscreteMeasurableSpace S] [DiscreteMeasurableSpace T]
    (C : FinChain S) (D : FinChain T) (f : S → T) (hL : C.Lumps f D) (μ : Measure S)
    (times : J → ℕ) (obs : T → U) :
    (C.toProcess.law μ).map (fun p j => obs (f (p (times j)))) =
      (D.toProcess.law (μ.map f)).map (fun p j => obs (p (times j))) := by
  let G := fun (p : ℕ → T) j => obs (p (times j))
  let F := fun (p : ℕ → S) t => f (p t)
  have hG : Measurable G := Measurable.of_eval fun j =>
    Measurable.of_discrete.comp (measurable_pi_apply (times j))
  have hF : Measurable F := Measurable.of_eval fun t =>
    Measurable.of_discrete.comp (measurable_pi_apply t)
  change (C.toProcess.law μ).map (G ∘ F) = (D.toProcess.law (μ.map f)).map G
  rw [← Measure.map_map hG hF, map_law_of_finChain_lumps C D f hL μ]

theorem stationaryPhysical_pathLaw_map_lineages (hN : 0 < N) (hα : Fintype.card α ≤ N)
    (w : ℝ) (hw : 0 ≤ w) (ρ ε : unitInterval) (π : Fin (N + 1) → ℝ)
    (hπpos : ∀ j, 0 < π j) (hπsum : ∑ j, π j = 1)
    (hπ : π ᵥ* (twoTypeCountChain N w ρ ε hw ρ.property ε.property).P = π) :
    let Q := twoTypeCountChain N w ρ ε hw ρ.property ε.property
    let R := (twoTypeRosterChain N w hw ρ ε).stationaryReverse (twoTypeStationaryRosterWeight N π)
      (twoTypeStationaryRosterWeight_nonneg N π (fun j => (hπpos j).le))
      (twoTypeStationaryRosterWeight_stationary N w hw ρ ε π hπ)
    let μ := stationaryPhysicalInitialLaw hα π (fun j => (hπpos j).le) hπsum
    let A := chain (α := α) hN w ρ ε hw ρ.property ε.property
      (Q.stationaryReverse π (fun j => (hπpos j).le) hπ)
    ((physicalBackwardChain hN w hw ρ ε R).toProcess.law μ).map
        (fun ω t => projectPhysicalLineages (ω t).1 (ω t).2) =
      A.toProcess.law (μ.map (fun x => projectPhysicalLineages x.1 x.2)) := by
  classical
  dsimp
  refine map_law_of_finChain_lumps _ _
    (fun x : PhysicalState N α => projectPhysicalLineages x.1 x.2) ?_ _
  exact stationaryPhysicalBackwardChain_lumps hN w hw ρ ε π hπpos hπ

theorem stationaryPhysicalInitialLaw_cond_quiet (hα : Fintype.card α ≤ N)
    (π : Fin (N + 1) → ℝ) (hπ₀ : ∀ j, 0 ≤ π j) (hπsum : ∑ j, π j = 1)
    (hπpos : 0 < π 0) :
    (ProbabilityTheory.cond (stationaryPhysicalInitialLaw hα π hπ₀ hπsum)
      {x | twoTypeRosterCountIndex x.1 = 0}).map
        (fun x => projectPhysicalLineages x.1 x.2) =
      Measure.dirac (TwoTypeLineageState.quiet (⊥ : Finpartition (univ : Finset α))) := by
  classical
  let A : Set (Fin N → Bool) := {r | twoTypeRosterCountIndex r = 0}
  let I : Set (α → Fin N) := {f | Function.Injective f}
  let V := A ×ˢ (Set.univ : Set (α → Fin N))
  let μ := stationaryPhysicalInitialLaw hα π hπ₀ hπsum
  let F := fun x : PhysicalState N α => projectPhysicalLineages x.1 x.2
  let q := TwoTypeLineageState.quiet (N := N) (⊥ : Finpartition (univ : Finset α))
  have hV : {x : PhysicalState N α | twoTypeRosterCountIndex x.1 = 0} = V := by ext x; simp [V, A]
  have hV₁ : μ V = ENNReal.ofReal (π 0) := by
    unfold μ stationaryPhysicalInitialLaw V
    rw [Measure.prod_prod, twoTypeStationaryRosterLaw_count π hπ₀ hπsum 0, measure_univ, mul_one]
  have hVI : μ (A ×ˢ I) = μ V := by
    unfold μ stationaryPhysicalInitialLaw V
    rw [Measure.prod_prod, Measure.prod_prod, uniformInjectiveSample_injective, measure_univ]
  have hVIc : μ (A ×ˢ Iᶜ) = 0 := by
    unfold μ stationaryPhysicalInitialLaw
    rw [Measure.prod_prod, measure_compl MeasurableSet.of_discrete (measure_ne_top _ _),
      uniformInjectiveSample_injective, measure_univ, tsub_self, mul_zero]
  rw [hV]
  change (ProbabilityTheory.cond μ V).map F = Measure.dirac q
  ext E hE
  rw [Measure.map_apply (measurable_of_countable _) hE,
    ProbabilityTheory.cond_apply MeasurableSet.of_discrete, Measure.dirac_apply' _ hE]
  by_cases he : q ∈ E
  · have hlo : A ×ˢ I ⊆ V ∩ F ⁻¹' E := by
      intro x hx
      refine ⟨⟨hx.1, Set.mem_univ _⟩, ?_⟩
      change F x ∈ E
      rwa [show F x = q from projectPhysicalLineages_quiet_bot x.1 x.2 hx.1 hx.2]
    have hmass : μ (V ∩ F ⁻¹' E) = μ V :=
      le_antisymm (measure_mono Set.inter_subset_left) (hVI ▸ measure_mono hlo)
    rw [hmass, Set.indicator_of_mem he, Pi.one_apply, hV₁]
    exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hπpos).ne' ENNReal.ofReal_ne_top
  · have hsub : V ∩ F ⁻¹' E ⊆ A ×ˢ Iᶜ := by
      intro x hx
      refine ⟨hx.1.1, fun hI => he ?_⟩
      have hh : F x ∈ E := hx.2
      rwa [show F x = q from projectPhysicalLineages_quiet_bot x.1 x.2 hx.1.1 hI] at hh
    have hmass : μ (V ∩ F ⁻¹' E) = 0 := nonpos_iff_eq_zero.mp ((measure_mono hsub).trans_eq hVIc)
    rw [hmass, mul_zero, Set.indicator_of_notMem he]

theorem stationaryPhysical_pathLaw_from_quiet (hN : 0 < N) (hα : Fintype.card α ≤ N)
    (w : ℝ) (hw : 0 ≤ w) (ρ ε : unitInterval) (π : Fin (N + 1) → ℝ)
    (hπpos : ∀ j, 0 < π j) (hπsum : ∑ j, π j = 1)
    (hπ : π ᵥ* (twoTypeCountChain N w ρ ε hw ρ.property ε.property).P = π) :
    let Q := twoTypeCountChain N w ρ ε hw ρ.property ε.property
    let R := (twoTypeRosterChain N w hw ρ ε).stationaryReverse (twoTypeStationaryRosterWeight N π)
      (twoTypeStationaryRosterWeight_nonneg N π (fun j => (hπpos j).le))
      (twoTypeStationaryRosterWeight_stationary N w hw ρ ε π hπ)
    let μ := stationaryPhysicalInitialLaw hα π (fun j => (hπpos j).le) hπsum
    let A := chain (α := α) hN w ρ ε hw ρ.property ε.property
      (Q.stationaryReverse π (fun j => (hπpos j).le) hπ)
    ((physicalBackwardChain hN w hw ρ ε R).toProcess.law
      (ProbabilityTheory.cond μ {x | twoTypeRosterCountIndex x.1 = 0})).map
        (fun ω t => projectPhysicalLineages (ω t).1 (ω t).2) =
      A.pathLaw (TwoTypeLineageState.quiet ⊥) := by
  classical
  dsimp
  rw [map_law_of_finChain_lumps _ _ (fun x : PhysicalState N α => projectPhysicalLineages x.1 x.2)
    (stationaryPhysicalBackwardChain_lumps hN w hw ρ ε π hπpos hπ),
    stationaryPhysicalInitialLaw_cond_quiet hα π (fun j => (hπpos j).le) hπsum (hπpos 0),
    DiscreteProcess.law_dirac]
  rfl

private theorem tendsto_parameter_zero_of_scaled {u : ℕ → ℝ} {a : ℝ}
    (hu : Tendsto (fun N : ℕ => (N : ℝ) * u N) atTop (𝓝 a)) :
    Tendsto u atTop (𝓝 0) := by
  have h := hu.mul (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  rw [mul_zero] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  field_simp

theorem eventually_physicalParameters_admissible (w ρ ε : ℕ → ℝ) (n : ℕ) {φ r : ℝ}
    (hφ : 0 < φ)
    (hw : Tendsto (fun N : ℕ => w N / N) atTop (𝓝 φ))
    (hρ : Tendsto (fun N : ℕ => (N : ℝ) * ρ N) atTop (𝓝 r))
    (hε : Tendsto (fun N : ℕ => (N : ℝ) * ε N) atTop (𝓝 0))
    (hεpos : ∀ᶠ N in atTop, 0 < ε N) :
    ∀ᶠ N : ℕ in atTop, 0 < N ∧ n ≤ N ∧ 0 < w N ∧
      0 < ε N ∧ ε N < 1 ∧ ρ N < 1 := by
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop n,
    hw.eventually (Ioi_mem_nhds hφ), hεpos,
    (tendsto_parameter_zero_of_scaled hε).eventually (Iio_mem_nhds zero_lt_one),
    (tendsto_parameter_zero_of_scaled hρ).eventually (Iio_mem_nhds zero_lt_one)]
    with N hN hn hwN hεN hε₁ hρ₁
  have hN' : (0 : ℝ) < N := by exact_mod_cast (show 0 < N from hN)
  have hw' : 0 < w N := (div_pos_iff_of_pos_right hN').mp hwN
  exact ⟨hN, hn, hw', hεN, hε₁, hρ₁⟩

end Rhone.MarkovChain.TwoTypeAugmented
