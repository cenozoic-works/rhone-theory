/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.Xi.PoissonCommonClock
public import Rhone.Coalescent.Xi.InfiniteSkorokhodPath

/-! # A càdlàg modification of the common Poisson clock -/

@[expose] public section

noncomputable section

namespace Rhone.Coalescent.ExchangeablePartition

open Finset Filter MeasureTheory ProbabilityTheory Rhone.MarkovChain Set Topology
open scoped ENNReal NNReal

/-- Source: schweinsberg2000, sec. 3, eq. (15)–(18), pp. 10–11. -/
def poissonRationalTime (q : ℚ) : ℝ≥0 := Real.toNNReal (q : ℝ)

private theorem poissonRationalTime_lt_between {s t : ℝ≥0} (h : s < t) :
    ∃ q : ℚ, s < poissonRationalTime q ∧ poissonRationalTime q < t := by
  obtain ⟨q, h₁, h₂⟩ := exists_rat_btwn (show (s : ℝ) < t from h)
  refine ⟨q, ?_, ?_⟩
  · change (s : ℝ) < (Real.toNNReal (q : ℝ) : ℝ)
    rwa [Real.coe_toNNReal _ (s.coe_nonneg.trans h₁.le)]
  · change (Real.toNNReal (q : ℝ) : ℝ) < (t : ℝ)
    rwa [Real.coe_toNNReal _ (s.coe_nonneg.trans h₁.le)]

/-- Source: schweinsberg2000, sec. 3, eq. (15)–(18), pp. 10–11. -/
def poissonRationalMonotone (z : ℝ≥0 → ℕ) : Prop :=
  ∀ q q' : ℚ, poissonRationalTime q ≤ poissonRationalTime q' →
    z (poissonRationalTime q) ≤ z (poissonRationalTime q')

private theorem measurableSet_poissonRationalMonotone :
    MeasurableSet {z | poissonRationalMonotone z} := by
  classical
  rw [show {z | poissonRationalMonotone z} = ⋂ q : ℚ, ⋂ q' : ℚ,
      {z | poissonRationalTime q ≤ poissonRationalTime q' →
        z (poissonRationalTime q) ≤ z (poissonRationalTime q')} by
    ext z
    simp [poissonRationalMonotone]]
  refine MeasurableSet.iInter fun q => MeasurableSet.iInter fun q' => ?_
  by_cases h : poissonRationalTime q ≤ poissonRationalTime q'
  · simp only [h, true_implies]
    exact measurableSet_le (measurable_pi_apply _) (measurable_pi_apply _)
  · simp [h]

/-- Source: schweinsberg2000, sec. 3, eq. (15)–(18), pp. 10–11. -/
def poissonClockRightValue (z : ℝ≥0 → ℕ) (t : ℝ≥0) : ℕ :=
  sInf {n | ∃ q : ℚ, t < poissonRationalTime q ∧ z (poissonRationalTime q) = n}

private theorem poissonClockRightValue_exists (z : ℝ≥0 → ℕ) (t : ℝ≥0) :
    ∃ q : ℚ, t < poissonRationalTime q ∧
      z (poissonRationalTime q) = poissonClockRightValue z t := by
  apply Nat.sInf_mem (s := {n | ∃ q : ℚ,
      t < poissonRationalTime q ∧ z (poissonRationalTime q) = n})
  obtain ⟨q, hq, _⟩ := poissonRationalTime_lt_between (lt_add_one t)
  exact ⟨_, q, hq, rfl⟩

private theorem poissonClockRightValue_le (z : ℝ≥0 → ℕ) {t : ℝ≥0} {q : ℚ}
    (hq : t < poissonRationalTime q) :
    poissonClockRightValue z t ≤ z (poissonRationalTime q) :=
  Nat.sInf_le ⟨q, hq, rfl⟩

private theorem measurable_poissonClockRightValue (t : ℝ≥0) :
    Measurable fun z => poissonClockRightValue z t := by
  classical
  apply measurable_to_countable'
  intro n
  let B (m : ℕ) : Set (ℝ≥0 → ℕ) := {z | ∃ q : ℚ,
    t < poissonRationalTime q ∧ z (poissonRationalTime q) = m}
  have hB (m : ℕ) : MeasurableSet (B m) := by
    rw [show B m = ⋃ q : ℚ, {z : ℝ≥0 → ℕ | t < poissonRationalTime q ∧
          z (poissonRationalTime q) = m} by ext z; simp [B]]
    refine MeasurableSet.iUnion fun q => ?_
    by_cases hq : t < poissonRationalTime q
    · simp only [hq, true_and]
      exact measurableSet_eq_fun (measurable_pi_apply (poissonRationalTime q)) measurable_const
    · simp [hq]
  rw [show (fun z => poissonClockRightValue z t) ⁻¹' {n} =
      B n ∩ ⋂ m : ℕ, if m < n then (B m)ᶜ else univ by
    ext z
    simp only [Set.mem_preimage, Set.mem_singleton_iff, mem_inter_iff, mem_iInter]
    constructor
    · intro h
      refine ⟨h ▸ poissonClockRightValue_exists z t, fun m => ?_⟩
      split_ifs with hm
      · exact fun hb => (not_lt_of_ge (h ▸ Nat.sInf_le hb)) hm
      · exact mem_univ _
    · rintro ⟨hn, hall⟩
      apply le_antisymm (Nat.sInf_le hn)
      by_contra! h
      have hh := hall (poissonClockRightValue z t)
      change poissonClockRightValue z t < n at h
      rw [ite_eq_left h] at hh
      exact hh (poissonClockRightValue_exists z t)]
  exact (hB n).inter (MeasurableSet.iInter fun m => by split_ifs <;> simp_all)

/-- Source: schweinsberg2000, sec. 3, eq. (15)–(18), pp. 10–11. -/
def poissonClockRightContinuous (z : ℝ≥0 → ℕ) (t : ℝ≥0) : ℕ := by
  classical
  exact if poissonRationalMonotone z then poissonClockRightValue z t else 0

/-- Source: schweinsberg2000, sec. 3, eq. (15)–(18), pp. 10–11. -/
theorem measurable_poissonClockRightContinuous : Measurable poissonClockRightContinuous := by
  apply Measurable.of_eval
  intro t
  exact Measurable.ite measurableSet_poissonRationalMonotone
    (measurable_poissonClockRightValue t) measurable_const

/-- Source: schweinsberg2000, sec. 3, eq. (15)–(18), pp. 10–11. -/
theorem poissonClockRightContinuous_mono (z : ℝ≥0 → ℕ) :
    Monotone (poissonClockRightContinuous z) := by
  classical
  intro s t hst
  by_cases hz : poissonRationalMonotone z
  · obtain ⟨q, hq, he⟩ := poissonClockRightValue_exists z t
    simpa only [poissonClockRightContinuous, ite_eq_left hz, he] using
      poissonClockRightValue_le z (hst.trans_lt hq)
  · simp [poissonClockRightContinuous, hz]

/-- Source: schweinsberg2000, sec. 3, eq. (15)–(18), pp. 10–11. -/
theorem poissonClockRightContinuous_const_right (z : ℝ≥0 → ℕ) (t : ℝ≥0) :
    ∃ u > t, ∀ s ∈ Ico t u, poissonClockRightContinuous z s = poissonClockRightContinuous z t := by
  classical
  by_cases hz : poissonRationalMonotone z
  · obtain ⟨q, hq, he⟩ := poissonClockRightValue_exists z t
    refine ⟨_, hq, fun s hs => le_antisymm ?_ (poissonClockRightContinuous_mono z hs.1)⟩
    simpa only [poissonClockRightContinuous, ite_eq_left hz, he] using
      poissonClockRightValue_le z hs.2
  · exact ⟨t+1, lt_add_one _, fun s _ => by simp [poissonClockRightContinuous, hz]⟩

/-- Source: schweinsberg2000, sec. 3, eq. (15)–(18), pp. 10–11. -/
theorem poissonClockRightContinuous_const_left (z : ℝ≥0 → ℕ) {t : ℝ≥0} (ht : 0 < t) :
    ∃ l < t, ∃ n : ℕ, ∀ s ∈ Ioo l t, poissonClockRightContinuous z s = n := by
  let B : Set ℕ := {n | ∃ s : ℝ≥0, s < t ∧ poissonClockRightContinuous z s = n}
  have hne : B.Nonempty := ⟨_, 0, ht, rfl⟩
  have hb : BddAbove B := ⟨poissonClockRightContinuous z t, by
    rintro _ ⟨s, hs, rfl⟩
    exact poissonClockRightContinuous_mono z hs.le⟩
  obtain ⟨l, hl, he⟩ := Nat.sSup_mem hne hb
  exact ⟨l, hl, sSup B, fun s hs => le_antisymm
    (le_csSup hb ⟨s, hs.2, rfl⟩)
    (he ▸ poissonClockRightContinuous_mono z hs.1.le)⟩

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem continuousWithinAt_poissonClockRightContinuous (z : ℝ≥0 → ℕ) (t : ℝ≥0) :
    ContinuousWithinAt (poissonClockRightContinuous z) (Ici t) t := by
  obtain ⟨u, hu, he⟩ := poissonClockRightContinuous_const_right z t
  apply tendsto_const_nhds.congr'
  filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hu),
    self_mem_nhdsWithin (s := Ici t) (a := t)] with s hs hts
  exact (he s ⟨hts, hs⟩).symm

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem exists_tendsto_poissonClockRightContinuous_left (z : ℝ≥0 → ℕ) {t : ℝ≥0}
    (ht : 0 < t) : ∃ n : ℕ, Tendsto (poissonClockRightContinuous z) (𝓝[<] t) (𝓝 n) := by
  obtain ⟨l, hl, n, he⟩ := poissonClockRightContinuous_const_left z ht
  refine ⟨n, tendsto_const_nhds.congr' ?_⟩
  filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hl),
    self_mem_nhdsWithin (s := Iio t) (a := t)] with s hs hst
  exact (he s ⟨hs, hst⟩).symm

private theorem cappedPoissonGenerator_eq_zero_of_not_le (r : ℝ≥0) (n : ℕ)
    (x y : Fin (n + 1)) (hxy : ¬x ≤ y) : (cappedPoissonGenerator r n).Q x y = 0 := by
  have hne : x ≠ y := fun h => hxy (h.le)
  have hnext : y ≠ poissonCountCap n (x.val + 1) := by
    intro h
    apply hxy
    rw [h]
    change x.val ≤ min (x.val + 1) n
    exact le_min (Nat.le_succ _) (Nat.lt_succ_iff.mp x.isLt)
  change ((r : ℝ) • ((cappedPoissonJumpChain n).P - 1)) x y = 0
  rw [Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply_ne hne]
  simp [cappedPoissonJumpChain, hnext]

/-- Source: schweinsberg2000, sec. 3, eq. (15)–(18), pp. 10–11. -/
theorem poissonCommonClockLaw_hasFDD_cap (r : ℝ≥0) (hr : 0 < r) (n : ℕ) :
    (cappedPoissonGenerator r n).HasFDD 0 (poissonCommonClockLaw r)
      (fun t z => poissonCountCap n (z t)) := by
  refine ⟨fun t => (Measurable.of_discrete (f := poissonCountCap n)).comp
    (measurable_pi_apply t), ?_⟩
  intro k t ht
  have he : Measurable (fun (z : ℝ≥0 → ℕ) (i : Fin k) => z (t i)) :=
    Measurable.of_eval fun i => measurable_pi_apply (t i)
  let f (u : Fin k → ℕ) (i : Fin k) := poissonCountCap n (u i)
  change (poissonCommonClockLaw r).map (f ∘ fun z i => z (t i)) = _
  rw [← Measure.map_map (measurable_of_countable f) he, poissonCommonClockLaw_fdd r hr t ht]
  exact poissonCountFDD_map_cap r hr t ht n

/-- Source: schweinsberg2000, sec. 3, eq. (15)–(18), pp. 10–11. -/
theorem poissonCommonClockLaw_ae_le (r : ℝ≥0) (hr : 0 < r) {s t : ℝ≥0} (hst : s ≤ t) :
    ∀ᵐ z ∂poissonCommonClockLaw r, z s ≤ z t := by
  have hc (n : ℕ) : ∀ᵐ z ∂poissonCommonClockLaw r,
      poissonCountCap n (z s) ≤ poissonCountCap n (z t) :=
    finiteChain_hasFDD_ae_le (cappedPoissonGenerator_eq_zero_of_not_le r n)
      (poissonCommonClockLaw_hasFDD_cap r hr n) s t hst
  filter_upwards [ae_all_iff.mpr hc] with z hz
  have hn := hz (max (z s) (z t))
  change min (z s) (max (z s) (z t)) ≤ min (z t) (max (z s) (z t)) at hn
  simpa only [min_eq_left (le_max_left _ _), min_eq_left (le_max_right _ _)] using hn

private theorem poissonCommonClockLaw_ae_rationalMonotone (r : ℝ≥0) (hr : 0 < r) :
    ∀ᵐ z ∂poissonCommonClockLaw r, poissonRationalMonotone z := by
  simp only [poissonRationalMonotone, ae_all_iff]
  exact fun _ _ h => poissonCommonClockLaw_ae_le r hr h

private theorem poissonCommonClockLaw_ae_le_rightValue (r : ℝ≥0) (hr : 0 < r) (t : ℝ≥0) :
    ∀ᵐ z ∂poissonCommonClockLaw r, z t ≤ poissonClockRightValue z t := by
  have h (q : ℚ) : ∀ᵐ z ∂poissonCommonClockLaw r, t < poissonRationalTime q →
      z t ≤ z (poissonRationalTime q) := by
    by_cases hq : t < poissonRationalTime q
    · exact (poissonCommonClockLaw_ae_le r hr hq.le).mono fun _ h _ => h
    · exact Eventually.of_forall fun _ h => False.elim (hq h)
  filter_upwards [ae_all_iff.mpr h] with z hz
  obtain ⟨q, hq, he⟩ := poissonClockRightValue_exists z t
  exact he ▸ hz q hq

private theorem poissonCommonClockLaw_ae_rightValue_le (r : ℝ≥0) (hr : 0 < r) (t : ℝ≥0) :
    ∀ᵐ z ∂poissonCommonClockLaw r, poissonClockRightValue z t ≤ z t := by
  have hc (n : ℕ) : ∀ᵐ z ∂poissonCommonClockLaw r,
      poissonCountCap n (poissonClockRightValue z t) ≤ poissonCountCap n (z t) := by
    let A : Set (ℝ≥0 → ℕ) := {z | poissonCountCap n (z t) <
      poissonCountCap n (poissonClockRightValue z t)}
    have hzero : poissonCommonClockLaw r A = 0 := by
      by_contra hn
      obtain ⟨q, hq, hsmall⟩ := finiteChain_hasFDD_exists_rat_small_event
        (poissonCommonClockLaw_hasFDD_cap r hr n) t (· < ·) (fun x => lt_irrefl x)
        (poissonCommonClockLaw r A) (bot_lt_iff_ne_bot.mpr hn)
      have hq' : t < poissonRationalTime q := by
        change (t : ℝ) < (Real.toNNReal (q : ℝ) : ℝ)
        rwa [Real.coe_toNNReal _ (t.coe_nonneg.trans hq.le)]
      have hle : poissonCommonClockLaw r A ≤ poissonCommonClockLaw r
          {z | poissonCountCap n (z t) < poissonCountCap n (z (poissonRationalTime q))} := by
        apply measure_mono
        intro z hz
        exact hz.trans_le (min_le_min_right n (poissonClockRightValue_le z hq'))
      exact not_lt_of_ge hle hsmall
    rw [ae_iff]
    convert hzero using 2
    ext z
    simp [A, not_le]
  filter_upwards [ae_all_iff.mpr hc] with z hz
  have hn := hz (max (poissonClockRightValue z t) (z t))
  change min (poissonClockRightValue z t) (max (poissonClockRightValue z t) (z t)) ≤
    min (z t) (max (poissonClockRightValue z t) (z t)) at hn
  simpa only [min_eq_left (le_max_left _ _), min_eq_left (le_max_right _ _)] using hn

/-- Source: schweinsberg2000, sec. 3, eq. (15)–(18), pp. 10–11. -/
theorem poissonCommonClockLaw_ae_rightContinuous (r : ℝ≥0) (hr : 0 < r) (t : ℝ≥0) :
    (fun z => poissonClockRightContinuous z t) =ᵐ[poissonCommonClockLaw r] fun z => z t := by
  classical
  filter_upwards [poissonCommonClockLaw_ae_rationalMonotone r hr,
    poissonCommonClockLaw_ae_le_rightValue r hr t, poissonCommonClockLaw_ae_rightValue_le r hr t]
      with z hz hl hu
  simp only [poissonClockRightContinuous, ite_eq_left hz, le_antisymm hu hl]

/-- Source: schweinsberg2000, sec. 3, eq. (15)–(18), pp. 10–11. -/
theorem poissonCommonClockLaw_map_rightContinuous (r : ℝ≥0) (hr : 0 < r) :
    (poissonCommonClockLaw r).map poissonClockRightContinuous = poissonCommonClockLaw r := by
  refine (map_eq_of_forall_ae_eq
    (X := fun t z => poissonClockRightContinuous z t) (Y := fun t (z : ℝ≥0 → ℕ) => z t)
    (P := poissonCommonClockLaw r) measurable_poissonClockRightContinuous.aemeasurable
    measurable_id.aemeasurable (poissonCommonClockLaw_ae_rightContinuous r hr)).trans Measure.map_id

private theorem xiGenerationInfinitePath_restrict (z : ℕ → ℕ → ℕ) (n k : ℕ) :
    restrictInf n (xiGenerationInfinitePath z k) =
      finpartitionSetoid (xiGenerationPrefix n z k) := by
  have h := congrFun (observe_xiGenerationInfinitePath z) (n,k)
  change finitePartitionOfSetoid (restrictInf n (xiGenerationInfinitePath z k)) =
    xiGenerationPrefix n z k at h
  rw [← h, finpartitionSetoid_finitePartitionOfSetoid]

private theorem xiGenerationInfinitePath_succ_mono (z : ℕ → ℕ → ℕ) (k : ℕ) :
    xiGenerationInfinitePath z k ≤ xiGenerationInfinitePath z (k+1) := by
  classical
  intro i j h
  let n := max i j + 1
  let a : Fin n := ⟨i, Nat.lt_succ_of_le (le_max_left _ _)⟩
  let b : Fin n := ⟨j, Nat.lt_succ_of_le (le_max_right _ _)⟩
  have h₀ : (restrictInf n (xiGenerationInfinitePath z k)).r a b := h
  have h₁ : (restrictInf n (xiGenerationInfinitePath z (k+1))).r a b := by
    rw [xiGenerationInfinitePath_restrict] at h₀ ⊢
    change (xiGenerationPrefix n z k).part a = (xiGenerationPrefix n z k).part b at h₀
    rw [xiGenerationPrefix]
    change (xiLeastCoagulate (xiGenerationPrefix n z k) (z k)).part a =
      (xiLeastCoagulate (xiGenerationPrefix n z k) (z k)).part b
    have hb : b ∈ (xiLeastCoagulate (xiGenerationPrefix n z k) (z k)).part a := by
      rw [xiLeastCoagulate, Finpartition.mem_part_ofSetoid_iff_rel]
      change (paintboxRel (z k)).r (xiLeastRepresentative (xiGenerationPrefix n z k) a).val
        (xiLeastRepresentative (xiGenerationPrefix n z k) b).val
      have hre : xiLeastRepresentative (xiGenerationPrefix n z k) a =
          xiLeastRepresentative (xiGenerationPrefix n z k) b := by
        unfold xiLeastRepresentative
        congr 1
      rw [hre]
    exact (((xiLeastCoagulate (xiGenerationPrefix n z k) (z k)).mem_part_iff_part_eq_part
      (mem_univ b) (mem_univ a)).mp hb).symm
  exact h₁

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem xiGenerationInfinitePath_mono (z : ℕ → ℕ → ℕ) :
    Monotone (xiGenerationInfinitePath z) :=
  monotone_nat_of_le_succ (xiGenerationInfinitePath_succ_mono z)

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
@[instance_reducible]
def xiCadlagPoissonPaintboxPath (u : (ℝ≥0 → ℕ) × (ℕ → ℕ → ℕ)) :
    ℝ≥0 → EInf :=
  xiPoissonPaintboxPath (poissonClockRightContinuous u.1, u.2)

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem measurable_xiCadlagPoissonPaintboxPath : Measurable xiCadlagPoissonPaintboxPath :=
  measurable_xiPoissonPaintboxPath.comp
    (measurable_poissonClockRightContinuous.prodMap measurable_id)

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem xiCadlagPoissonPaintboxPath_fixed (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    (u : (ℝ≥0 → ℕ) × (ℕ → ℕ → ℕ)) (t : ℝ≥0) :
    xiProcess Ξ t (xiCadlagPoissonPaintboxPath u) = xiCadlagPoissonPaintboxPath u t := by
  let p := xiCadlagPoissonPaintboxPath u
  have hp : Monotone p :=
    (xiGenerationInfinitePath_mono u.2).comp (poissonClockRightContinuous_mono u.1)
  change rationalRightEnvelope p t = p t
  apply le_antisymm
  · obtain ⟨b, hb, he⟩ := poissonClockRightContinuous_const_right u.1 t
    obtain ⟨q, hq, hqb⟩ := poissonRationalTime_lt_between hb
    have hreal : (t : ℝ) < (q : ℝ) := by
      change (t : ℝ) < (Real.toNNReal (q : ℝ) : ℝ) at hq
      by_contra! hn
      have hle : Real.toNNReal (q : ℝ) ≤ t := Real.toNNReal_le_iff_le_coe.mpr hn
      exact (not_lt_of_ge hle) hq
    have hpeq : p (poissonRationalTime q) = p t :=
      congrArg (xiGenerationInfinitePath u.2) (he _ ⟨hq.le,hqb⟩)
    simpa only [poissonRationalTime] using
      (hpeq ▸ rationalRightEnvelope_le p t q hreal)
  · intro i j hij q hq
    have htq : t ≤ poissonRationalTime q := by
      change (t : ℝ) ≤ (Real.toNNReal (q : ℝ) : ℝ)
      rw [Real.coe_toNNReal _ (t.coe_nonneg.trans hq.le)]
      exact hq.le
    exact hp htq hij

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem xiCadlagPoissonPaintboxPathLaw_eq (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    (h₀ : xiEventIntensityMeasure Ξ Set.univ ≠ 0) (hfin : xiEventIntensityMeasure Ξ Set.univ ≠ ∞) :
    ((poissonCommonClockLaw (xiPaintboxEventRate Ξ)).prod
      (xiGenerationColourStream Ξ (xiPaintboxEventRate Ξ)⁻¹)).map xiCadlagPoissonPaintboxPath =
      xiProcessLaw Ξ := by
  let r := xiPaintboxEventRate Ξ
  let κ := poissonCommonClockLaw r
  let μ := xiGenerationColourStream Ξ r⁻¹
  have hr := xiPaintboxEventRate_pos Ξ h₀ hfin
  have hc := (xiPaintboxEventRate_inv_mul_intensity Ξ h₀ hfin).le
  let _ := xiGenerationColourLaw_isProbabilityMeasure Ξ r⁻¹ hc
  let _ : IsProbabilityMeasure μ := by
    change IsProbabilityMeasure (Measure.infinitePi (fun _ : ℕ => xiGenerationColourLaw Ξ r⁻¹))
    infer_instance
  change (κ.prod μ).map (xiPoissonPaintboxPath ∘ Prod.map poissonClockRightContinuous id) =
    xiProcessLaw Ξ
  rw [← Measure.map_map measurable_xiPoissonPaintboxPath
      (measurable_poissonClockRightContinuous.prodMap measurable_id),
    ← Measure.map_prod_map κ μ measurable_poissonClockRightContinuous measurable_id,
    poissonCommonClockLaw_map_rightContinuous r hr, Measure.map_id]
  exact xiCommonPoissonPaintboxPathLaw_eq Ξ h₀ hfin

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
def xiCadlagPoissonPaintboxPathFamily [∀ n, MetricSpace (XiPrefixState n)]
    (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ] (u : (ℝ≥0 → ℕ) × (ℕ → ℕ → ℕ)) :
    XiInfinitePathSpace :=
  xiInfinitePartitionPathFamily Ξ (xiCadlagPoissonPaintboxPath u)

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem xiCadlagPoissonPaintboxPathFamily_apply [∀ n, MetricSpace (XiPrefixState n)]
    (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ] (u : (ℝ≥0 → ℕ) × (ℕ → ℕ → ℕ))
    (h : ℕ) (t : Icc (0 : ℝ) (xiIntegerHorizon h)) :
    xiCadlagPoissonPaintboxPathFamily Ξ u h t =
      xiCadlagPoissonPaintboxPath u ⟨t.val, t.property.1⟩ :=
  xiCadlagPoissonPaintboxPath_fixed Ξ u _

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem xiCadlagPoissonPaintboxPathFamily_law [∀ n, MetricSpace (XiPrefixState n)]
    (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    (h₀ : xiEventIntensityMeasure Ξ Set.univ ≠ 0) (hfin : xiEventIntensityMeasure Ξ Set.univ ≠ ∞) :
    let : MeasurableSpace XiInfinitePathSpace := borel _
    ((poissonCommonClockLaw (xiPaintboxEventRate Ξ)).prod
      (xiGenerationColourStream Ξ (xiPaintboxEventRate Ξ)⁻¹)).map
        (xiCadlagPoissonPaintboxPathFamily Ξ) = xiInfinitePartitionPathLaw Ξ := by
  let : MeasurableSpace XiInfinitePathSpace := borel _
  change _ = (xiProcessLaw Ξ).map (xiInfinitePartitionPathFamily Ξ)
  rw [← xiCadlagPoissonPaintboxPathLaw_eq Ξ h₀ hfin,
    Measure.map_map (measurable_xiInfinitePartitionPathFamily Ξ)
      measurable_xiCadlagPoissonPaintboxPath]
  rfl

end Rhone.Coalescent.ExchangeablePartition
