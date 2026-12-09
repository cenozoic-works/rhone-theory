/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.Xi.PartitionGenerator
public import Rhone.Coalescent.KingmanRestriction
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity

/-! # Admissibility of a positive-clock Xi transition at every sample size -/

@[expose] public section

noncomputable section

namespace Rhone.Coalescent.ExchangeablePartition

open Finset Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-- Source: schweinsberg2000, sec. 3, eq. (16)–(18), p. 11. -/
def disjointPaintboxPairAvoidance (n : ℕ) : Set (ℕ → ℕ) :=
  {z | ∀ i < n, ¬ (z (2 * i) = z (2 * i + 1) ∧ 1 ≤ z (2 * i))}

private theorem measurableSet_pair_collision (i j : ℕ) :
    MeasurableSet {z : ℕ → ℕ | z i = z j ∧ 1 ≤ z i} := by
  let T : Set (ℕ × ℕ) := {v | v.1 = v.2 ∧ 1 ≤ v.1}
  change MeasurableSet ((fun z : ℕ → ℕ => (z i, z j)) ⁻¹' T)
  exact ((measurable_pi_apply i).prodMk (measurable_pi_apply j)) MeasurableSet.of_discrete

private theorem complementPair_factor (p : RankedMass) (n : ℕ) :
    iidColourMeasure p.1
        ({z | z (2*n) = z (2*n+1) ∧ 1 ≤ z (2*n)}ᶜ ∩ disjointPaintboxPairAvoidance n) =
      (1 - paintboxCollisionMass p) * iidColourMeasure p.1 (disjointPaintboxPairAvoidance n) := by
  let A : Finset ℕ := {2*n, 2*n+1}
  let B := Finset.range (2*n)
  have hab : Disjoint A B := by
    simp [A, B]
  let i : A := ⟨2*n, by simp [A]⟩
  let j : A := ⟨2*n+1, by simp [A]⟩
  let P : Set (A → ℕ) := {v | v i = v j ∧ 1 ≤ v i}ᶜ
  let T : Set (B → ℕ) :=
    {v | ∀ k (hk : k < n), ¬ (v ⟨2*k, by simp [B]; omega⟩ =
      v ⟨2*k+1, by simp [B]; omega⟩ ∧ 1 ≤ v ⟨2*k, by simp [B]; omega⟩)}
  have hP : MeasurableSet P := MeasurableSet.of_discrete
  have hT : MeasurableSet T := MeasurableSet.of_discrete
  have hind := (iidColourMeasure_iIndepFun p.1).indepFun_finset A B hab measurable_pi_apply
  have h := hind.measure_inter_preimage_eq_mul P T hP hT
  change iidColourMeasure p.1
      ({z | z (2*n) = z (2*n+1) ∧ 1 ≤ z (2*n)}ᶜ ∩ disjointPaintboxPairAvoidance n) =
    iidColourMeasure p.1 {z | z (2*n) = z (2*n+1) ∧ 1 ≤ z (2*n)}ᶜ *
      iidColourMeasure p.1 (disjointPaintboxPairAvoidance n) at h
  have hm : MeasurableSet {z : ℕ → ℕ | z (2*n) = z (2*n+1) ∧ 1 ≤ z (2*n)} :=
    measurableSet_pair_collision _ _
  rw [prob_compl_eq_one_sub hm, iidColourMeasure_pair_collision p _ _ (by omega)] at h
  exact h

/-- Source: schweinsberg2000, sec. 3, eq. (16)–(18), p. 11. -/
theorem iidColourMeasure_disjointPairAvoidance (p : RankedMass) (n : ℕ) :
    iidColourMeasure p.1 (disjointPaintboxPairAvoidance n) = (1 - paintboxCollisionMass p) ^ n := by
  induction n with
  | zero =>
    have hz : disjointPaintboxPairAvoidance 0 = Set.univ := by
      ext z
      simp [disjointPaintboxPairAvoidance]
    rw [hz, measure_univ, pow_zero]
  | succ n ih =>
    have hset : disjointPaintboxPairAvoidance (n+1) =
        {z | z (2*n) = z (2*n+1) ∧ 1 ≤ z (2*n)}ᶜ ∩ disjointPaintboxPairAvoidance n := by
      ext z
      change (∀ i < n+1, ¬ (z (2*i) = z (2*i+1) ∧ 1 ≤ z (2*i))) ↔
        (¬ (z (2*n) = z (2*n+1) ∧ 1 ≤ z (2*n))) ∧
        (∀ i < n, ¬ (z (2*i) = z (2*i+1) ∧ 1 ≤ z (2*i)))
      exact Nat.forall_lt_succ_right.trans and_comm
    rw [hset, complementPair_factor, ih, pow_succ']

/-- Source: schweinsberg2000, sec. 3, eq. (16)–(18), p. 11. -/
theorem finitePaintboxCollision_mono : Monotone finitePaintboxCollision := by
  intro m n h z hz
  obtain ⟨i, j, hij, he, hp⟩ := hz
  exact ⟨i.castLE h, j.castLE h,
    fun he' => hij (Fin.ext (congrArg (fun a : Fin n => a.val) he')), he, hp⟩

/-- Source: schweinsberg2000, sec. 3, eq. (16)–(18), p. 11. -/
theorem measurableSet_finitePaintboxCollision (n : ℕ) :
    MeasurableSet (finitePaintboxCollision n) := by
  have he : finitePaintboxCollision n = ⋃ i : Fin n, ⋃ j : Fin n, ⋃ (_ : i ≠ j),
      {z | z i.val = z j.val ∧ 1 ≤ z i.val} := by
    ext z
    simp only [finitePaintboxCollision, Set.mem_ofPred_eq, Set.mem_iUnion]
    exact ⟨fun ⟨i,j,h,he,hp⟩ => ⟨i,j,h,he,hp⟩, fun ⟨i,j,h,he,hp⟩ => ⟨i,j,h,he,hp⟩⟩
  rw [he]
  exact MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ =>
    measurableSet_pair_collision _ _

/-- Source: schweinsberg2000, sec. 3, eq. (16)–(18), p. 11. -/
theorem iSup_iidColourMeasure_finitePaintboxCollision (p : RankedMass)
    (hp : paintboxCollisionMass p ≠ 0) :
    (⨆ n : ℕ, iidColourMeasure p.1 (finitePaintboxCollision n)) = 1 := by
  let c := ⨆ n : ℕ, iidColourMeasure p.1 (finitePaintboxCollision n)
  have hc : c ≤ 1 := iSup_le (fun n => prob_le_one)
  have hlow (n : ℕ) : 1 - (1 - paintboxCollisionMass p) ^ n ≤ c := by
    have hsub : (finitePaintboxCollision (2*n))ᶜ ⊆ disjointPaintboxPairAvoidance n := by
      intro z hz i hi hpair
      exact hz ⟨⟨2*i, by omega⟩, ⟨2*i+1, by omega⟩,
        fun h => by have := congrArg Fin.val h; dsimp at this; omega, hpair.1, hpair.2⟩
    have hle := measure_mono (μ := iidColourMeasure p.1) hsub
    rw [iidColourMeasure_disjointPairAvoidance,
      prob_compl_eq_one_sub (measurableSet_finitePaintboxCollision _)] at hle
    have hlo := tsub_le_tsub_left hle (1 : ℝ≥0∞)
    rw [ENNReal.sub_sub_cancel ENNReal.one_ne_top prob_le_one] at hlo
    exact hlo.trans (le_iSup (fun n => iidColourMeasure p.1 (finitePaintboxCollision n)) (2*n))
  have hlt : 1 - paintboxCollisionMass p < 1 :=
    ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hp
  have hpow := ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hlt
  have hlim : Tendsto (fun n : ℕ => 1 - (1 - paintboxCollisionMass p) ^ n) atTop (𝓝 1) := by
    simpa only [tsub_zero] using
      ENNReal.Tendsto.sub tendsto_const_nhds hpow (Or.inl ENNReal.one_ne_top)
  exact le_antisymm hc (le_of_tendsto hlim (Eventually.of_forall hlow))


open Rhone.MarkovChain

attribute [local instance] xiPartitionMeasurableSpace xiPartitionDiscreteMeasurableSpace

local notation "Parts" n => Finpartition (Finset.univ : Finset (Fin n))

/-- Source: schweinsberg2000, Thm. 2, eq. (11), p. 6. -/
theorem ofReal_xiPaintboxChain_rate (p : RankedMass)
    {α : Type*} [Fintype α] [DecidableEq α] (π : Finpartition (Finset.univ : Finset α))
    (hp : paintboxCollisionMass p ≠ 0) :
    ENNReal.ofReal ((xiPaintboxChain p).rate π) =
      xiPaintboxLaw p π {σ | σ ≠ π} / paintboxCollisionMass p := by
  have he : (xiPaintboxLaw p π {σ | σ ≠ π}).toReal =
      1 - (xiPaintboxLaw p π {π}).toReal :=
    probReal_compl_eq_one_sub (measurableSet_singleton π)
  have hrate : (xiPaintboxChain p).rate π =
      (xiPaintboxLaw p π {σ | σ ≠ π}).toReal / (paintboxCollisionMass p).toReal := by
    change -xiPaintboxQ p π π = _
    rw [xiPaintboxQ, ite_eq_right hp, ite_eq_left rfl, he]
    ring
  rw [hrate, ← ENNReal.toReal_div, ENNReal.ofReal_toReal]
  exact ne_top_of_le_ne_top (ENNReal.natCast_ne_top _) (xiPaintboxLaw_normalized_exit_bound p π hp)

/-- Source: schweinsberg2000, Thm. 2, eq. (11), p. 6. -/
theorem ofReal_xiPaintboxChain_discrete_rate (p : RankedMass) (n : ℕ) :
    ENNReal.ofReal ((xiPaintboxChain p).rate (⊥ : Parts n)) =
      if paintboxCollisionMass p = 0 then (n.choose 2 : ℝ≥0∞)
      else iidColourMeasure p.1 (finitePaintboxCollision n) / paintboxCollisionMass p := by
  have hs : (⊥ : Parts n).parts.card = n := by
    rw [Finpartition.card_bot, card_univ, Fintype.card_fin]
  split_ifs with hp
  · change ENNReal.ofReal (-xiPaintboxQ p (⊥ : Parts n) ⊥) = _
    rw [xiPaintboxQ, ite_eq_left hp]
    change ENNReal.ofReal ((Rhone.Coalescent.partitionChain (Fin n)).rate ⊥) = _
    rw [Rhone.Coalescent.partitionChain_rate, Rhone.Coalescent.coalRate_cast_eq_choose, hs]
    exact ENNReal.ofReal_natCast _
  · rw [ofReal_xiPaintboxChain_rate p _ hp, xiPaintboxLaw_exit_mass, Fintype.card_coe, hs]

/-- Source: schweinsberg2000, Thm. 2, eq. (11), p. 6. -/
theorem iSup_ofReal_xiPaintboxChain_discrete_rate (p : RankedMass) :
    (⨆ n, ENNReal.ofReal ((xiPaintboxChain p).rate (⊥ : Parts n))) =
      (paintboxCollisionMass p)⁻¹ := by
  simp_rw [ofReal_xiPaintboxChain_discrete_rate]
  by_cases hp : paintboxCollisionMass p = 0
  · simp only [hp, ite_true, ENNReal.inv_zero]
    apply top_unique
    rw [← ENNReal.iSup_natCast]
    apply iSup_le
    intro n
    refine le_trans ?_ (le_iSup (fun k : ℕ => (k.choose 2 : ℝ≥0∞)) (n + 2))
    exact_mod_cast (show n ≤ (n + 2).choose 2 by
      rw [show n + 2 = (n + 1) + 1 from rfl, Nat.choose_succ_succ', Nat.choose_one_right]
      omega)
  · simp only [hp, ite_false, ENNReal.div_eq_inv_mul]
    rw [← ENNReal.mul_iSup, iSup_iidColourMeasure_finitePaintboxCollision p hp, mul_one]

/-- Source: schweinsberg2000, Thm. 2, eq. (11), p. 6. -/
theorem monotone_ofReal_xiPaintboxChain_discrete_rate (p : RankedMass) :
    Monotone (fun n => ENNReal.ofReal ((xiPaintboxChain p).rate (⊥ : Parts n))) := by
  intro m n hm
  simp_rw [ofReal_xiPaintboxChain_discrete_rate]
  split_ifs
  · exact_mod_cast Nat.choose_mono 2 hm
  · exact ENNReal.div_le_div_right (measure_mono (finitePaintboxCollision_mono hm)) _

/-- Source: schweinsberg2000, Thm. 2, eq. (11), p. 6. -/
theorem ofReal_xiPartitionChain_rate_eq_lintegral (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    {α : Type*} [Fintype α] [DecidableEq α] (π : Finpartition (Finset.univ : Finset α)) :
    ENNReal.ofReal ((xiPartitionChain Ξ).rate π) =
      ∫⁻ p, ENNReal.ofReal ((xiPaintboxChain p).rate π) ∂Ξ := by
  change ENNReal.ofReal (-(∫ p, xiPaintboxQ p π π ∂Ξ)) =
    ∫⁻ p, ENNReal.ofReal (-xiPaintboxQ p π π) ∂Ξ
  rw [← integral_neg]
  exact ofReal_integral_eq_lintegral_ofReal
    (f := -(fun p => xiPaintboxQ p π π)) (integrable_xiPaintboxQ Ξ π π).neg
    (ae_of_all Ξ (fun p => (xiPaintboxChain p).rate_nonneg π))

/-- Source: schweinsberg2000, Thm. 2, eq. (11), p. 6. -/
theorem iSup_ofReal_xiPartitionChain_discrete_rate (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ] :
    (⨆ n, ENNReal.ofReal ((xiPartitionChain Ξ).rate (⊥ : Parts n))) =
      ∫⁻ p, (paintboxCollisionMass p)⁻¹ ∂Ξ := by
  simp_rw [ofReal_xiPartitionChain_rate_eq_lintegral]
  let f := fun n p => ENNReal.ofReal ((xiPaintboxChain p).rate (⊥ : Parts n))
  have hf (n : ℕ) : Measurable (f n) := (measurable_xiPaintboxQ (⊥ : Parts n) ⊥).neg.ennreal_ofReal
  change (⨆ n, ∫⁻ p, f n p ∂Ξ) = _
  rw [← lintegral_iSup hf (fun m n hm p => monotone_ofReal_xiPaintboxChain_discrete_rate p hm)]
  exact lintegral_congr (iSup_ofReal_xiPaintboxChain_discrete_rate)


/-- Source: schweinsberg2000, Thm. 2, eq. (11), p. 6. -/
def xiEventIntensityMeasure (Ξ : Measure RankedMass) : Measure RankedMass :=
  Ξ.withDensity (fun p => (paintboxCollisionMass p)⁻¹)

/-- Source: schweinsberg2000, Thm. 2, eq. (11), p. 6. -/
theorem xiEventIntensityMeasure_total (Ξ : Measure RankedMass) :
    xiEventIntensityMeasure Ξ Set.univ = ∫⁻ p, (paintboxCollisionMass p)⁻¹ ∂Ξ := by
  rw [xiEventIntensityMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]

private theorem measurableSet_kingmanMass :
    MeasurableSet {p | paintboxCollisionMass p = 0} :=
  measurableSet_eq_fun measurable_paintboxCollisionMass measurable_const

/-- Source: schweinsberg2000, Thm. 2, eq. (11), p. 6. -/
theorem zero_kingmanMass_of_finite_xiEventIntensity (Ξ : Measure RankedMass)
    (h : xiEventIntensityMeasure Ξ Set.univ ≠ ∞) : Ξ {p | paintboxCollisionMass p = 0} = 0 := by
  let S : Set RankedMass := {p | paintboxCollisionMass p = 0}
  have hs : (∫⁻ p, S.indicator (fun _ => (∞ : ℝ≥0∞)) p ∂Ξ) ≤
      xiEventIntensityMeasure Ξ Set.univ := by
    rw [xiEventIntensityMeasure_total]
    apply lintegral_mono
    intro p
    by_cases hp : p ∈ S
    · have hz : paintboxCollisionMass p = 0 := hp
      rw [indicator_of_mem hp]
      change ∞ ≤ (paintboxCollisionMass p)⁻¹
      rw [hz, ENNReal.inv_zero]
    · rw [indicator_of_notMem hp]
      exact bot_le
  rw [lintegral_indicator_const measurableSet_kingmanMass] at hs
  by_contra hne
  rw [ENNReal.top_mul hne] at hs
  exact h (top_unique hs)

private theorem ae_collision_ne_zero (Ξ : Measure RankedMass)
    (h : Ξ {p | paintboxCollisionMass p = 0} = 0) :
    ∀ᵐ p ∂Ξ, paintboxCollisionMass p ≠ 0 := by
  rw [ae_iff]
  simpa using h

/-- Source: schweinsberg2000, Thm. 2, eq. (11), p. 6. -/
theorem xiEventIntensityMeasure_total_eq_nonzero_lintegral (Ξ : Measure RankedMass)
    (h : Ξ {p | paintboxCollisionMass p = 0} = 0) :
    xiEventIntensityMeasure Ξ Set.univ =
      ∫⁻ p in {p | paintboxCollisionMass p ≠ 0}, (paintboxCollisionMass p)⁻¹ ∂Ξ := by
  let S : Set RankedMass := {p | paintboxCollisionMass p ≠ 0}
  have hs : ∀ᵐ p ∂Ξ, p ∈ S := ae_collision_ne_zero Ξ h
  have he : Ξ.restrict S = Ξ := Measure.restrict_eq_self_of_ae_mem hs
  change xiEventIntensityMeasure Ξ Set.univ = ∫⁻ p in S, (paintboxCollisionMass p)⁻¹ ∂Ξ
  rw [xiEventIntensityMeasure_total, he]

/-- Source: schweinsberg2000, Thm. 2, eq. (11), p. 6. -/
theorem xiEventIntensity_bound_of_discrete_diag (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    (a : ℝ≥0)
    (h : ∀ n : ℕ, 0 ≤ 1 + (a : ℝ) * (xiPartitionChain Ξ).Q (⊥ : Parts n) ⊥) :
    (a : ℝ≥0∞) * xiEventIntensityMeasure Ξ Set.univ ≤ 1 := by
  rw [xiEventIntensityMeasure_total, ← iSup_ofReal_xiPartitionChain_discrete_rate Ξ,
    ENNReal.mul_iSup]
  refine iSup_le fun n => ?_
  have hn := h n
  have he : (xiPartitionChain Ξ).Q (⊥ : Parts n) ⊥ =
      - (xiPartitionChain Ξ).rate (⊥ : Parts n) := (neg_neg _).symm
  rw [he] at hn
  have hl : (a : ℝ) * (xiPartitionChain Ξ).rate (⊥ : Parts n) ≤ 1 := by linarith
  simpa only [ENNReal.ofReal_mul (show 0 ≤ (a : ℝ) from a.property), ENNReal.ofReal_coe_nnreal,
    ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hl

/-- Source: schweinsberg2000, Thm. 2, eq. (11), p. 6. -/
theorem xiEventIntensity_finite_of_scaled_le_one (Ξ : Measure RankedMass)
    (a : ℝ≥0) (ha : 0 < a) (h : (a : ℝ≥0∞) * xiEventIntensityMeasure Ξ Set.univ ≤ 1) :
    xiEventIntensityMeasure Ξ Set.univ ≠ ∞ := by
  intro ht
  rw [ht, ENNReal.mul_top (ENNReal.coe_ne_zero.mpr ha.ne')] at h
  exact (not_le_of_gt ENNReal.one_lt_top) h

/-- Source: schweinsberg2000, Thm. 2, eq. (11), p. 6. -/
theorem xiPartitionChain_diag_of_scaled_intensity (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    {α : Type*} [Fintype α] [DecidableEq α] (π : Finpartition (Finset.univ : Finset α))
    (a : ℝ≥0) (ha : 0 < a) (h : (a : ℝ≥0∞) * xiEventIntensityMeasure Ξ Set.univ ≤ 1) :
    0 ≤ 1 + (a : ℝ) * (xiPartitionChain Ξ).Q π π := by
  have hfinite := xiEventIntensity_finite_of_scaled_le_one Ξ a ha h
  have hp : ∀ᵐ p ∂Ξ, paintboxCollisionMass p ≠ 0 :=
    ae_collision_ne_zero Ξ (zero_kingmanMass_of_finite_xiEventIntensity Ξ hfinite)
  have hr : ENNReal.ofReal ((xiPartitionChain Ξ).rate π) ≤ xiEventIntensityMeasure Ξ Set.univ := by
    rw [ofReal_xiPartitionChain_rate_eq_lintegral, xiEventIntensityMeasure_total]
    apply lintegral_mono_ae
    filter_upwards [hp] with p hne
    rw [ofReal_xiPaintboxChain_rate p π hne, ENNReal.div_eq_inv_mul]
    exact mul_le_of_le_one_right bot_le prob_le_one
  have hc : (a : ℝ≥0∞) * ENNReal.ofReal ((xiPartitionChain Ξ).rate π) ≤ 1 :=
    le_trans (by gcongr) h
  have hreal := ENNReal.toReal_mono ENNReal.one_ne_top hc
  rw [ENNReal.toReal_mul, ENNReal.coe_toReal,
    ENNReal.toReal_ofReal ((xiPartitionChain Ξ).rate_nonneg π), ENNReal.toReal_one] at hreal
  rw [show (xiPartitionChain Ξ).Q π π = - (xiPartitionChain Ξ).rate π from (neg_neg _).symm]
  linarith

/-- Source: schweinsberg2000, Thm. 2, eq. (11), p. 6. -/
theorem xiPartitionChain_discrete_diag_iff (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    (a : ℝ≥0) (ha : 0 < a) :
    (∀ n : ℕ, 0 ≤ 1 + (a : ℝ) * (xiPartitionChain Ξ).Q (⊥ : Parts n) ⊥) ↔
      Ξ {p | paintboxCollisionMass p = 0} = 0 ∧
      (∫⁻ p in {p | paintboxCollisionMass p ≠ 0}, (paintboxCollisionMass p)⁻¹ ∂Ξ) ≠ ∞ ∧
      (a : ℝ≥0∞) *
        (∫⁻ p in {p | paintboxCollisionMass p ≠ 0}, (paintboxCollisionMass p)⁻¹ ∂Ξ) ≤ 1 := by
  constructor
  · intro h
    have hb := xiEventIntensity_bound_of_discrete_diag Ξ a h
    have hf := xiEventIntensity_finite_of_scaled_le_one Ξ a ha hb
    have hz := zero_kingmanMass_of_finite_xiEventIntensity Ξ hf
    rw [xiEventIntensityMeasure_total_eq_nonzero_lintegral Ξ hz] at hb hf
    exact ⟨hz, hf, hb⟩
  · rintro ⟨hz, _, hb⟩ n
    rw [← xiEventIntensityMeasure_total_eq_nonzero_lintegral Ξ hz] at hb
    exact xiPartitionChain_diag_of_scaled_intensity Ξ ⊥ a ha hb


/-- Source: schweinsberg2000, Thm. 2, eq. (11), p. 6. -/
def xiPositiveClockLaw (Ξ : Measure RankedMass) (a : ℝ≥0)
    {α : Type*} [Fintype α] [DecidableEq α] (π : Finpartition (Finset.univ : Finset α)) :
    Measure (Finpartition (Finset.univ : Finset α)) :=
  let ν := xiEventIntensityMeasure Ξ
  (1 - (a : ℝ≥0∞) * ν Set.univ) • Measure.dirac π +
    (a : ℝ≥0∞) • (ν.bind (xiPaintboxKernel π))

/-- Source: schweinsberg2000, Thm. 2, eq. (11), p. 6. -/
theorem xiPositiveClockLaw_isProbabilityMeasure (Ξ : Measure RankedMass) (a : ℝ≥0)
    {α : Type*} [Fintype α] [DecidableEq α] (π : Finpartition (Finset.univ : Finset α))
    (h : (a : ℝ≥0∞) * xiEventIntensityMeasure Ξ Set.univ ≤ 1) :
    IsProbabilityMeasure (xiPositiveClockLaw Ξ a π) := by
  have hb : ((xiEventIntensityMeasure Ξ).bind (xiPaintboxKernel π)) Set.univ =
      xiEventIntensityMeasure Ξ Set.univ := by
    rw [Measure.bind_apply MeasurableSet.univ (Kernel.aemeasurable _)]
    simp
  constructor
  simp only [xiPositiveClockLaw, Measure.add_apply, Measure.smul_apply, smul_eq_mul,
    measure_univ, mul_one, hb]
  exact tsub_add_cancel_of_le h

/-- Source: schweinsberg2000, Thm. 2, eq. (11), p. 6. -/
theorem xiEventIntensity_bind_real_singleton_of_ne (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    {α : Type*} [Fintype α] [DecidableEq α] (π σ : Finpartition (Finset.univ : Finset α))
    (hπσ : σ ≠ π) (hfinite : xiEventIntensityMeasure Ξ Set.univ ≠ ∞) :
    ((xiEventIntensityMeasure Ξ).bind (xiPaintboxKernel π)).real {σ} =
      (xiPartitionChain Ξ).Q π σ := by
  let c := fun p => (paintboxCollisionMass p)⁻¹
  let g := fun p => xiPaintboxLaw p π {σ}
  have hc : Measurable c := measurable_paintboxCollisionMass.inv
  have hg : Measurable g :=
    (Measure.measurable_coe (measurableSet_singleton σ)).comp (measurable_xiPaintboxLaw π)
  have hp : ∀ᵐ p ∂Ξ, paintboxCollisionMass p ≠ 0 :=
    ae_collision_ne_zero Ξ (zero_kingmanMass_of_finite_xiEventIntensity Ξ hfinite)
  have hfin : ∀ᵐ p ∂Ξ, c p * g p < ∞ := by
    filter_upwards [hp] with p hne
    exact ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr (ENNReal.inv_ne_top.mpr hne))
      (measure_lt_top _ _)
  rw [measureReal_def, Measure.bind_apply (measurableSet_singleton σ) (Kernel.aemeasurable _)]
  change (∫⁻ p, g p ∂Ξ.withDensity c).toReal = ∫ p, xiPaintboxQ p π σ ∂Ξ
  rw [lintegral_withDensity_eq_lintegral_mul _ hc hg,
    ← integral_toReal (hc.mul hg).aemeasurable hfin]
  apply integral_congr_ae
  filter_upwards [hp] with p hne
  rw [xiPaintboxQ, ite_eq_right hne, ite_eq_right hπσ, sub_zero]
  change ((paintboxCollisionMass p)⁻¹ * xiPaintboxLaw p π {σ}).toReal =
    (xiPaintboxLaw p π {σ}).toReal / (paintboxCollisionMass p).toReal
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv, div_eq_inv_mul]

/-- Source: schweinsberg2000, Thm. 2, eq. (11), p. 6. -/
theorem xiPositiveClockLaw_real_singleton (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    (a : ℝ≥0) (ha : 0 < a) (h : (a : ℝ≥0∞) * xiEventIntensityMeasure Ξ Set.univ ≤ 1)
    {α : Type*} [Fintype α] [DecidableEq α] (π σ : Finpartition (Finset.univ : Finset α)) :
    (xiPositiveClockLaw Ξ a π).real {σ} =
      (if σ = π then 1 else 0) + (a : ℝ) * (xiPartitionChain Ξ).Q π σ := by
  have hfinite := xiEventIntensity_finite_of_scaled_le_one Ξ a ha h
  have hoff (τ : Finpartition (Finset.univ : Finset α)) (hτ : τ ≠ π) :
      (xiPositiveClockLaw Ξ a π).real {τ} = (a : ℝ) * (xiPartitionChain Ξ).Q π τ := by
    have hd : Measure.dirac π {τ} = 0 := by
      rw [Measure.dirac_apply' _ (measurableSet_singleton τ)]
      exact indicator_of_notMem (fun hmem => hτ (Set.mem_singleton_iff.mp hmem).symm) _
    rw [measureReal_def, xiPositiveClockLaw, Measure.add_apply, Measure.smul_apply,
      Measure.smul_apply, smul_eq_mul, smul_eq_mul, hd, mul_zero, zero_add, ENNReal.toReal_mul,
      ENNReal.coe_toReal, ← measureReal_def,
      xiEventIntensity_bind_real_singleton_of_ne Ξ π τ hτ hfinite]
  by_cases hσ : σ = π
  · subst σ
    let _ := xiPositiveClockLaw_isProbabilityMeasure Ξ a π h
    have hmass : ∑ τ, (xiPositiveClockLaw Ξ a π).real {τ} = 1 := by
      rw [sum_measureReal_singleton, Finset.coe_univ, probReal_univ]
    have hQ : ∑ τ, (a : ℝ) * (xiPartitionChain Ξ).Q π τ = 0 := by
      rw [← mul_sum, (xiPartitionChain Ξ).row_sum, mul_zero]
    have hcomp : ∑ τ ∈ Finset.univ.erase π, (xiPositiveClockLaw Ξ a π).real {τ} =
        ∑ τ ∈ Finset.univ.erase π, (a : ℝ) * (xiPartitionChain Ξ).Q π τ :=
      sum_congr rfl (fun τ hτ => hoff τ (Finset.ne_of_mem_erase hτ))
    rw [← sum_erase_add _ _ (mem_univ π), hcomp] at hmass
    rw [← sum_erase_add _ _ (mem_univ π)] at hQ
    simp only [eq_self, ↓reduceIte]
    linarith
  · rw [hoff _ hσ, ite_eq_right hσ, zero_add]

/-- Source: schweinsberg2000, Thm. 2, eq. (11), p. 6. -/
theorem xiPositiveClockLaw_matrix (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    (a : ℝ≥0) (ha : 0 < a) (h : (a : ℝ≥0∞) * xiEventIntensityMeasure Ξ Set.univ ≤ 1)
    {α : Type*} [Fintype α] [DecidableEq α] (π σ : Finpartition (Finset.univ : Finset α)) :
    (xiPositiveClockLaw Ξ a π).real {σ} =
      (1 + (a : ℝ) • (xiPartitionChain Ξ).Q) π σ := by
  rw [xiPositiveClockLaw_real_singleton Ξ a ha h, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.one_apply]
  by_cases hσ : σ = π
  · subst σ
    rfl
  · rw [ite_eq_right hσ, ite_eq_right (Ne.symm hσ)]


/-- Source: schweinsberg2000, Thm. 2, eq. (11), p. 6. -/
theorem paintboxCollisionMass_zero_fibre (p₀ : RankedMass) (hp₀ : paintboxCollisionMass p₀ = 0) :
    {p | paintboxCollisionMass p = 0} = {p₀} := by
  ext p
  constructor
  · intro hp
    have he : p.1 = p₀.1 :=
      (paintboxCollisionMass_zero_pmf p hp).trans (paintboxCollisionMass_zero_pmf p₀ hp₀).symm
    exact Set.mem_singleton_iff.mpr (Subtype.ext he)
  · intro hp
    exact (Set.mem_singleton_iff.mp hp).symm ▸ hp₀

/-- Source: schweinsberg2000, Thm. 2, eq. (11), p. 6. -/
theorem xiPartitionChain_positiveClock_rowStochastic (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    (a : ℝ≥0) (ha : 0 < a) (h : (a : ℝ≥0∞) * xiEventIntensityMeasure Ξ Set.univ ≤ 1)
    {α : Type*} [Fintype α] [DecidableEq α] :
    (1 + (a : ℝ) • (xiPartitionChain (α := α) Ξ).Q) ∈
      Matrix.rowStochastic ℝ (Finpartition (Finset.univ : Finset α)) := by
  apply Matrix.mem_rowStochastic_iff_sum.mpr
  constructor
  · intro π σ
    rw [← xiPositiveClockLaw_matrix Ξ a ha h π σ]
    exact measureReal_nonneg
  · intro π
    let _ := xiPositiveClockLaw_isProbabilityMeasure Ξ a π h
    simp_rw [← xiPositiveClockLaw_matrix Ξ a ha h π]
    rw [sum_measureReal_singleton, Finset.coe_univ, probReal_univ]

/-- Source: schweinsberg2000, Thm. 2, eq. (11), p. 6. -/
theorem xiPartitionChain_positiveClock_iff (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    (a : ℝ≥0) (ha : 0 < a) (p₀ : RankedMass) (hp₀ : paintboxCollisionMass p₀ = 0) :
    (∀ n : ℕ, (1 + (a : ℝ) • (xiPartitionChain (α := Fin n) Ξ).Q) ∈
      Matrix.rowStochastic ℝ (Parts n)) ↔
      Ξ {p₀} = 0 ∧
      (∫⁻ p in {p | paintboxCollisionMass p ≠ 0}, (paintboxCollisionMass p)⁻¹ ∂Ξ) ≠ ∞ ∧
      (a : ℝ≥0∞) *
        (∫⁻ p in {p | paintboxCollisionMass p ≠ 0}, (paintboxCollisionMass p)⁻¹ ∂Ξ) ≤ 1 := by
  constructor
  · intro h
    have hd (n : ℕ) : 0 ≤ 1 + (a : ℝ) * (xiPartitionChain Ξ).Q (⊥ : Parts n) ⊥ := by
      have hn := (Matrix.mem_rowStochastic_iff_sum.mp (h n)).1 (⊥ : Parts n) ⊥
      simpa only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.smul_apply, smul_eq_mul] using hn
    rw [← paintboxCollisionMass_zero_fibre p₀ hp₀]
    exact (xiPartitionChain_discrete_diag_iff Ξ a ha).mp hd
  · rintro ⟨hz, _, h⟩ n
    rw [← paintboxCollisionMass_zero_fibre p₀ hp₀] at hz
    rw [← xiEventIntensityMeasure_total_eq_nonzero_lintegral Ξ hz] at h
    exact xiPartitionChain_positiveClock_rowStochastic Ξ a ha h

end Rhone.Coalescent.ExchangeablePartition
