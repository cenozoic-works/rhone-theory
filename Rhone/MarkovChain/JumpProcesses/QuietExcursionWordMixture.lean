/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.MarkovChain.JumpProcesses.ExcursionDepartureLaw
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! # The quiet return law as a mixture over count excursion words -/

@[expose] public section

namespace Rhone.MarkovChain.DiscreteProcess

open MeasureTheory ProbabilityTheory
open scoped ENNReal

variable {S : Type*} [MeasurableSpace S] [MeasurableSingletonClass S]

def shiftedCount (count : S → ℕ) (ω : ℕ → S) : ℕ → ℕ := fun i => count (ω (i + 1))

omit [MeasurableSingletonClass S] in
theorem measurable_shiftedCount {count : S → ℕ} (hc : Measurable count) :
    Measurable (shiftedCount count) := measurable_pi_iff.2 fun i =>
  hc.comp (measurable_pi_apply (i + 1))

omit [MeasurableSpace S] [MeasurableSingletonClass S] in
theorem quietReturnTime_of_shiftedCount_event {count : S → ℕ} {v : ExcursionWord}
    {ω : ℕ → S} (hω : shiftedCount count ω ∈ v.event) :
    quietReturnTime {s | count s = 0} ω = ((v.length + 1 : ℕ) : WithTop ℕ) := by
  have hend : ω (v.length + 1) ∈ ({s | count s = 0} : Set S) := by
    simpa [shiftedCount, ExcursionWord.trajectory] using hω v.length le_rfl
  have hle : quietReturnTime {s | count s = 0} ω ≤ ((v.length + 1 : ℕ) : WithTop ℕ) :=
    hittingAfter_le_of_mem (Nat.succ_le_succ (Nat.zero_le _)) hend
  have htop : quietReturnTime {s | count s = 0} ω ≠ ⊤ := ne_top_of_le_ne_top (by simp) hle
  have hk : (1 : WithTop ℕ) ≤ quietReturnTime {s | count s = 0} ω := le_hittingAfter ω
  rcases WithTop.ne_top_iff_exists.mp htop with ⟨k, hk_eq⟩
  have hlen : k ≤ v.length + 1 := by
    rw [← hk_eq] at hle
    exact WithTop.coe_le_coe.mp hle
  have hpos : 1 ≤ k := by
    rw [← hk_eq] at hk
    exact WithTop.coe_le_coe.mp hk
  have hzero := mem_quiet_of_quietReturnTime_eq hk_eq.symm
  have heq : k = v.length + 1 := by
    by_contra hn
    have hlt : k - 1 < v.length := by omega
    have hv := hω (k - 1) hlt.le
    rw [ExcursionWord.trajectory, dite_eq_left hlt] at hv
    change count (ω (k - 1 + 1)) = (v.2 ⟨k - 1, hlt⟩).val at hv
    rw [Nat.sub_add_cancel hpos] at hv
    exact (v.2 ⟨k - 1, hlt⟩).property (hv.symm.trans hzero)
  exact hk_eq.symm.trans (congrArg (fun n : ℕ => (n : WithTop ℕ)) heq)

omit [MeasurableSpace S] [MeasurableSingletonClass S] in
theorem quietExcursionReturnEvent_eq_iUnion (count : S → ℕ) {y : S} (hy : count y = 0) :
    {ω : ℕ → S | count (ω 1) ≠ 0} ∩ quietReturnEvent {s | count s = 0} y =
      ⋃ v : ExcursionWord, shiftedCount count ⁻¹' v.event ∩ {ω | ω (v.length + 1) = y} := by
  ext ω
  constructor
  · rintro ⟨hdepart, n, htime, hlast⟩
    have hn' : (1 : WithTop ℕ) ≤ n := htime ▸ le_hittingAfter ω
    have hn : 1 ≤ n := by exact_mod_cast hn'
    have hu : shiftedCount count ω ∈ ⋃ v : ExcursionWord, v.event := by
      rw [ExcursionWord.iUnion_event]
      exact ⟨hdepart, n - 1, by simpa [shiftedCount, Nat.sub_add_cancel hn, hlast] using hy⟩
    obtain ⟨v, hv⟩ := Set.mem_iUnion.mp hu
    have hlen : n = v.length + 1 :=
      WithTop.coe_injective (htime.symm.trans (quietReturnTime_of_shiftedCount_event hv))
    rw [hlen] at hlast
    exact Set.mem_iUnion.mpr ⟨v, hv, hlast⟩
  · intro h
    obtain ⟨v, hv, hlast⟩ := Set.mem_iUnion.mp h
    have hdep : count (ω 1) ≠ 0 := fun hz =>
      v.trajectory_zero_pos ((hv 0 (Nat.zero_le _)).symm.trans hz)
    exact ⟨hdep, v.length + 1, quietReturnTime_of_shiftedCount_event hv, hlast⟩

noncomputable def excursionWordEntry (μ : Measure (ℕ → S)) (count : S → ℕ)
    (y : S) (v : ExcursionWord) : ℝ :=
  μ.real (shiftedCount count ⁻¹' v.event ∩ {ω | ω (v.length + 1) = y}) /
    μ.real (shiftedCount count ⁻¹' v.event)

omit [MeasurableSingletonClass S] in
theorem excursionWordEntry_mem_Icc (μ : Measure (ℕ → S)) [IsFiniteMeasure μ]
    (count : S → ℕ) (y : S) (v : ExcursionWord) : excursionWordEntry μ count y v ∈ Set.Icc 0 1 := by
  refine ⟨div_nonneg measureReal_nonneg measureReal_nonneg, ?_⟩
  unfold excursionWordEntry
  rcases eq_or_lt_of_le (measureReal_nonneg (μ := μ) (s := shiftedCount count ⁻¹' v.event)) with
    hzero | hpos
  · simp [← hzero]
  · rw [div_le_one hpos]
    exact measureReal_mono Set.inter_subset_left

theorem integral_excursionWordEntry (μ : Measure (ℕ → S)) [IsFiniteMeasure μ]
    {count : S → ℕ} (hc : Measurable count) {y : S} (hy : count y = 0) :
    let ν := ExcursionWord.law (μ.map (shiftedCount count))
    ∫ v, excursionWordEntry μ count y v ∂ν =
      μ.real ({ω : ℕ → S | count (ω 1) ≠ 0} ∩ quietReturnEvent {s | count s = 0} y) := by
  intro ν
  have hatom (v : ExcursionWord) : ν {v} = μ (shiftedCount count ⁻¹' v.event) := by
    dsimp [ν]
    rw [ExcursionWord.law_apply_singleton, Measure.map_apply (measurable_shiftedCount hc)
      v.measurableSet_event]
  have : IsFiniteMeasure ν := by
    constructor
    dsimp [ν]
    rw [ExcursionWord.law_apply_univ]
    exact measure_lt_top _ _
  have hint : Integrable (excursionWordEntry μ count y) ν :=
    Integrable.of_bound (Measurable.of_discrete.aestronglyMeasurable) 1
      (Filter.Eventually.of_forall fun v => by
        have h := excursionWordEntry_mem_Icc μ count y v
        rw [Real.norm_eq_abs, abs_of_nonneg h.1]
        exact h.2)
  let event (v : ExcursionWord) := shiftedCount count ⁻¹' v.event ∩ {ω | ω (v.length + 1) = y}
  have hm (v : ExcursionWord) : MeasurableSet (event v) :=
    (v.measurableSet_event.preimage (measurable_shiftedCount hc)).inter
      ((measurableSet_singleton y).preimage (measurable_pi_apply (v.length + 1)))
  have hd : Pairwise (Function.onFun Disjoint event) := fun v u hne =>
    Set.disjoint_left.2 fun _ hv hu =>
      Set.disjoint_left.1 (ExcursionWord.pairwise_disjoint_event hne) hv.1 hu.1
  rw [integral_countable hint, quietExcursionReturnEvent_eq_iUnion count hy, measureReal_def,
    measure_iUnion hd hm, ENNReal.tsum_toReal_eq fun _ => measure_ne_top _ _]
  congr 1
  funext v
  have hatomReal : ν.real {v} = μ.real (shiftedCount count ⁻¹' v.event) :=
    congrArg ENNReal.toReal (hatom v)
  rw [smul_eq_mul, hatomReal, excursionWordEntry, mul_comm]
  by_cases hz : μ.real (shiftedCount count ⁻¹' v.event) = 0
  · have he : μ.real (event v) = 0 := le_antisymm
      ((measureReal_mono (μ := μ) (show event v ⊆ shiftedCount count ⁻¹' v.event from
        Set.inter_subset_left)).trans_eq hz) measureReal_nonneg
    rw [show (μ (event v)).toReal = μ.real (event v) from rfl, he]
    simp
  · exact div_mul_cancel₀ _ hz

private theorem cond_real_apply_of_subset {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {A B : Set Ω} (hB : MeasurableSet B) (hBA : B ⊆ A) :
    (ProbabilityTheory.cond μ A).real B = (μ.real A)⁻¹ * μ.real B := by
  simp only [measureReal_def, cond_apply' hB, Set.inter_eq_right.mpr hBA,
    ENNReal.toReal_mul, ENNReal.toReal_inv]

private theorem excursionWordEntry_cond_departure (μ : Measure (ℕ → S))
    {count : S → ℕ} (hc : Measurable count) (y : S) (v : ExcursionWord)
    (hA : μ.real {ω | count (ω 1) ≠ 0} ≠ 0) :
    excursionWordEntry (ProbabilityTheory.cond μ {ω | count (ω 1) ≠ 0}) count y v =
      excursionWordEntry μ count y v := by
  have hB := v.measurableSet_event.preimage (measurable_shiftedCount hc)
  have hE : MeasurableSet {ω : ℕ → S | ω (v.length + 1) = y} :=
    (measurableSet_singleton y).preimage (measurable_pi_apply _)
  have hBA : shiftedCount count ⁻¹' v.event ⊆ {ω | count (ω 1) ≠ 0} := fun ω hω hz =>
    v.trajectory_zero_pos ((hω 0 (Nat.zero_le _)).symm.trans hz)
  simp only [excursionWordEntry, cond_real_apply_of_subset μ (hB.inter hE)
    (Set.inter_subset_left.trans hBA), cond_real_apply_of_subset μ hB hBA]
  exact mul_div_mul_left _ _ (inv_ne_zero hA)

set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
theorem quietExcursionProb_eq_integral_wordEntry
    (P : DiscreteProcess S) (D : DiscreteProcess ℕ) {count : S → ℕ} (hc : Measurable count)
    [DecidableEq {s : S // count s = 0}] (x y : {s : S // count s = 0})
    (hmap : (P.pathLaw x).map (fun ω i => count (ω i)) = D.pathLaw 0)
    (hdepart : (P.step x).real ({s | count s = 0} : Set S)ᶜ ≠ 0) :
    P.quietExcursionProb {s | count s = 0} x y =
      ∫ v, excursionWordEntry (P.pathLaw x) count y v ∂D.departureWordLaw := by
  let A : Set (ℕ → S) := {ω | count (ω 1) ≠ 0}
  let μ := ProbabilityTheory.cond (P.pathLaw x) A
  let F : (ℕ → S) → (ℕ → ℕ) := fun ω i => count (ω i)
  have hF : Measurable F := measurable_pi_iff.2 fun i => hc.comp (measurable_pi_apply i)
  have hA : MeasurableSet A := (hc.comp (measurable_pi_apply 1))
    (measurableSet_singleton (0 : ℕ)).compl
  have hD : MeasurableSet departure := (measurableSet_singleton (0 : ℕ)).compl.preimage
    (measurable_pi_apply 1)
  have hpush : μ.map F = ProbabilityTheory.cond (D.pathLaw 0) departure := by
    ext B hB
    rw [Measure.map_apply hF hB, cond_apply' (hF hB), cond_apply' hB]
    have hAmap : (P.pathLaw x) A = (D.pathLaw 0) departure := by
      rw [← hmap, Measure.map_apply hF hD]
      rfl
    rw [hAmap, ← hmap, Measure.map_apply hF (hD.inter hB)]
    rfl
  have hm : μ.map (shiftedCount count) =
      (ProbabilityTheory.cond (D.pathLaw 0) departure).map shiftOne := by
    have hshift : Measurable shiftOne := measurable_pi_iff.2 fun i => measurable_pi_apply (i + 1)
    rw [← hpush, Measure.map_map hshift hF]
    rfl
  have hQ : MeasurableSet ({s | count s = 0} : Set S) := hc (measurableSet_singleton (0 : ℕ))
  have hR : (P.pathLaw x).real A = (P.step x).real ({s | count s = 0} : Set S)ᶜ :=
    P.pathLaw_real_eval_one_preimage x hQ.compl
  have hnon : (P.pathLaw x).real A ≠ 0 := hR.symm ▸ hdepart
  have hentry (v : ExcursionWord) : excursionWordEntry μ count y v =
      excursionWordEntry (P.pathLaw x) count y v :=
    excursionWordEntry_cond_departure (P.pathLaw x) hc y.val v hnon
  have hi := integral_excursionWordEntry μ hc y.property
  dsimp only at hi
  rw [hm, ← departureWordLaw] at hi
  simp_rw [hentry] at hi
  rw [hi, quietExcursionProb, ite_eq_right hdepart]
  have hQA : MeasurableSet (quietReturnEvent {s | count s = 0} y.val) :=
    measurableSet_quietReturnEvent hQ y.val
  change (P.pathLaw x).real (A ∩ quietReturnEvent {s | count s = 0} y.val) /
    (P.step x).real {s | count s = 0}ᶜ = _
  rw [← hR, cond_real_apply_of_subset (P.pathLaw x) (hA.inter hQA) Set.inter_subset_left,
    div_eq_mul_inv, mul_comm]

end Rhone.MarkovChain.DiscreteProcess
