/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.MarkovChain.JumpProcesses.PhaseTypeRewardMoments
public import Rhone.Coalescent.Xi.PositiveClock

/-! # The block-counting chain of a Ξ-coalescent and its height and length moments -/

@[expose] public section

namespace Rhone.Coalescent

open MeasureTheory ProbabilityTheory Set Finset Matrix MarkovChain MarkovChain.PhaseType
  Rhone.Coalescent.ExchangeablePartition
open scoped ENNReal
attribute [local instance] xiPartitionMeasurableSpace xiPartitionDiscreteMeasurableSpace

variable {Ξ : Measure RankedMass} [IsFiniteMeasure Ξ]

private theorem card_parts_lt_of_lt {n : ℕ} {s : Finset (Fin n)} {π σ : Finpartition s} (h : π ≤ σ)
    (hne : π ≠ σ) : σ.parts.card < π.parts.card := by
  classical
  refine lt_of_le_of_ne (Finpartition.card_mono h) fun hc => hne ?_
  have hex : ∀ b ∈ σ.parts, ∃ c ∈ π.parts, c ≤ b := fun b => Finpartition.exists_le_of_le h
  choose f hf hfb using hex
  have hsurj := Finset.surj_on_of_inj_on_of_card_le (s := σ.parts) (t := π.parts) f hf
    (fun b₁ b₂ h₁ h₂ heq => by
      obtain ⟨x, hx⟩ := π.nonempty_of_mem_parts (hf b₁ h₁)
      exact σ.eq_of_mem_parts h₁ h₂ (hfb b₁ h₁ hx) (hfb b₂ h₂ (heq ▸ hx))) hc.ge
  have hsub : σ.parts ⊆ π.parts := by
    intro b hb
    have hfe : f b hb = b := by
      refine Finset.Subset.antisymm (hfb b hb) fun y hy => ?_
      have hys : y ∈ s := σ.le hb hy
      obtain ⟨b'', hb'', hbeq⟩ := hsurj _ (π.part_mem.2 hys)
      have hyb'' : y ∈ b'' := hfb b'' hb'' (hbeq ▸ π.mem_part hys)
      have hbb : b'' = b := σ.eq_of_mem_parts hb'' hb hyb'' hy
      subst hbb
      exact hbeq ▸ π.mem_part hys
    exact hfe ▸ hf b hb
  exact Finpartition.ext (Finset.eq_of_subset_of_card_le hsub hc.ge).symm

private theorem one_le_ofReal_xiPaintboxChain_rate (p : RankedMass) {n : ℕ}
    (π : Finpartition (Finset.univ : Finset (Fin n))) (hπ : 2 ≤ π.parts.card) :
    1 ≤ ENNReal.ofReal ((xiPaintboxChain p).rate π) := by
  by_cases hp : paintboxCollisionMass p = 0
  · change 1 ≤ ENNReal.ofReal (-xiPaintboxQ p π π)
    rw [xiPaintboxQ, ite_eq_left hp]
    change 1 ≤ ENNReal.ofReal ((Rhone.Coalescent.partitionChain (Fin n)).rate π)
    rw [Rhone.Coalescent.partitionChain_rate, Rhone.Coalescent.coalRate_cast_eq_choose]
    have : 1 ≤ π.parts.card.choose 2 := Nat.choose_pos hπ
    calc (1 : ℝ≥0∞) = ENNReal.ofReal ((1 : ℕ) : ℝ) := by simp
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by exact_mod_cast this)
  · rw [ofReal_xiPaintboxChain_rate p π hp, xiPaintboxLaw_exit_mass]
    have hk : 2 ≤ Fintype.card π.parts := by rwa [Fintype.card_coe]
    rw [ENNReal.le_div_iff_mul_le (Or.inl hp)
      (Or.inl (ne_top_of_le_ne_top ENNReal.one_ne_top (paintboxCollisionMass_le_one p))), one_mul]
    set k := Fintype.card π.parts
    let i : Fin k := ⟨0, by omega⟩
    let j : Fin k := ⟨1, by omega⟩
    have hij : i ≠ j := fun h => by simpa [i, j] using congrArg Fin.val h
    have hs : ({i, j} : Finset (Fin k)).card = 2 := Finset.card_pair hij
    calc paintboxCollisionMass p
        = iidColourMeasure p.1 (pairSetPaintboxCollision ({i, j} : Finset (Fin k))) :=
          (iidColourMeasure_pairSet_collision p _ hs).symm
      _ ≤ _ := by
        refine measure_mono ?_
        rw [finitePaintboxCollision_eq_biUnion]
        exact Set.subset_biUnion_of_mem (u := fun s => pairSetPaintboxCollision s)
          (Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hs⟩)

private theorem xiPartitionChain_rate_pos (hne : Ξ ≠ 0) {n : ℕ}
    (π : Finpartition (Finset.univ : Finset (Fin n))) (hπ : 2 ≤ π.parts.card) :
    0 < (xiPartitionChain Ξ).rate π := by
  have hΞ : 0 < Ξ Set.univ := by
    rw [pos_iff_ne_zero, Ne, Measure.measure_univ_eq_zero]
    exact hne
  have h : Ξ Set.univ ≤ ENNReal.ofReal ((xiPartitionChain Ξ).rate π) := by
    rw [ofReal_xiPartitionChain_rate_eq_lintegral]
    calc Ξ Set.univ = ∫⁻ _, 1 ∂Ξ := by simp
      _ ≤ _ := lintegral_mono fun p => one_le_ofReal_xiPaintboxChain_rate p π hπ
  exact ENNReal.ofReal_pos.1 (lt_of_lt_of_le hΞ h)

/-- Source: schweinsberg2000, sec. 3, pp. 10–11. -/
noncomputable def xiColourCount (k : ℕ) (z : ℕ → ℕ) : ℕ :=
  (Finset.univ.image (fun i : Fin k => xiColourTag (fun j : Fin k => z j.val) i)).card

theorem card_parts_ofSetoid_ker {β γ : Type*} [Fintype β] [DecidableEq β] [DecidableEq γ]
    (f : β → γ) [DecidableRel (Setoid.ker f).r] :
    (Finpartition.ofSetoid (Setoid.ker f)).parts.card = (Finset.univ.image f).card := by
  have hparts : (Finpartition.ofSetoid (Setoid.ker f)).parts =
      (Finset.univ.image f).image (fun t => Finset.univ.filter fun b => f b = t) := by
    rw [Finset.image_image]
    unfold Finpartition.ofSetoid
    rw [Finpartition.ofSetSetoid_parts]
    refine Finset.image_congr fun a _ => ?_
    ext b
    simp [eq_comm]
  rw [hparts]
  refine Finset.card_image_of_injOn fun t ht t' ht' h => ?_
  obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 ht
  have ha : a ∈ Finset.univ.filter fun b => f b = f a := by simp
  rw [Finset.mem_coe] at ht'
  have h' : (Finset.univ.filter fun b => f b = f a) = Finset.univ.filter fun b => f b = t' := by
    convert h
  rw [h'] at ha
  simpa using ha

theorem card_parts_xiCoagulate {α : Type*} [Fintype α] [DecidableEq α]
    (π : Finpartition (Finset.univ : Finset α)) (z : ℕ → ℕ) :
    (xiCoagulate π z).parts.card = xiColourCount (Fintype.card π.parts) z := by
  classical
  unfold xiCoagulate xiCoagulateWithColours xiColourCount
  rw [card_parts_ofSetoid_ker]
  congr 1
  ext t
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨_, rfl⟩
  · rintro ⟨i, rfl⟩
    obtain ⟨a, rfl⟩ := xiBlockIndex_surjective π i
    exact ⟨a, rfl⟩

theorem xiColourCount_le (k : ℕ) (z : ℕ → ℕ) : xiColourCount k z ≤ k := by
  unfold xiColourCount
  simpa using Finset.card_image_le (s := (Finset.univ : Finset (Fin k)))
    (f := fun i : Fin k => xiColourTag (fun j : Fin k => z j.val) i)

theorem measurable_xiColourCount (k : ℕ) : Measurable (xiColourCount k) := by
  have hf : Measurable (fun x : Fin k → ℕ =>
      (Finset.univ.image (fun i : Fin k => xiColourTag x i)).card) := Measurable.of_discrete
  exact hf.comp (Measurable.of_eval (fun i => measurable_pi_apply i.val))

theorem xiColourCount_eq_self_iff (k : ℕ) (z : ℕ → ℕ) :
    xiColourCount k z = k ↔ z ∉ finitePaintboxCollision k := by
  classical
  have h1 : xiColourCount k z = k ↔
      Function.Injective (xiColourTag (fun i : Fin k => z i.val)) := by
    have h := Finset.card_image_iff (s := (Finset.univ : Finset (Fin k)))
      (f := xiColourTag (fun i : Fin k => z i.val))
    rw [Finset.card_univ, Fintype.card_fin] at h
    unfold xiColourCount
    rw [h]
    simp [Set.InjOn, Function.Injective]
  rw [h1]
  constructor
  · intro hinj ⟨i, j, hne, heq, hpos⟩
    exact hne (hinj ((xiColourTag_eq_iff _ i j).mpr (Or.inr ⟨heq, hpos⟩)))
  · intro h i j hij
    rcases (xiColourTag_eq_iff _ i j).mp hij with heq | hc
    · exact heq
    · by_contra hne
      exact h ⟨i, j, hne, hc⟩

theorem xiColourCount_eq_self_of_le_one {k : ℕ} (hk : k ≤ 1) (z : ℕ → ℕ) :
    xiColourCount k z = k := by
  rw [xiColourCount_eq_self_iff]
  rintro ⟨i, j, hne, -⟩
  exact hne (Fin.ext (by omega))

theorem xiPaintboxLaw_card_parts {α : Type*} [Fintype α] [DecidableEq α] (p : RankedMass)
    (π : Finpartition (Finset.univ : Finset α)) (j : ℕ) :
    xiPaintboxLaw p π {σ | σ.parts.card = j} =
      iidColourMeasure p.1 {z | xiColourCount π.parts.card z = j} := by
  rw [xiPaintboxLaw, Measure.map_apply (measurable_xiCoagulate π) (MeasurableSet.of_discrete)]
  congr 1
  ext z
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, card_parts_xiCoagulate, Fintype.card_coe]

theorem measurableSet_xiColourCount_eq (k j : ℕ) :
    MeasurableSet {z : ℕ → ℕ | xiColourCount k z = j} :=
  measurable_xiColourCount k (measurableSet_singleton j)

theorem measurable_iidColourMeasure_xiColourCount (k j : ℕ) :
    Measurable (fun p : RankedMass => iidColourMeasure p.1 {z | xiColourCount k z = j}) :=
  (Measure.measurable_coe (measurableSet_xiColourCount_eq k j)).comp
    (measurable_iidColourMeasure (fun p : RankedMass => p.1) measurable_rankedMass_apply)

theorem sum_iidColourMeasure_xiColourCount (p : RankedMass) {n : ℕ} (k : Fin (n + 1)) :
    ∑ j : Fin (n + 1), (iidColourMeasure p.1 {z | xiColourCount k z = j}).toReal = 1 := by
  rw [← ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)]
  have hU : (⋃ j ∈ (Finset.univ : Finset (Fin (n + 1))),
      {z : ℕ → ℕ | xiColourCount k z = j}) = Set.univ := by
    ext z
    simp only [Finset.mem_univ, Set.iUnion_true, Set.mem_iUnion, Set.mem_ofPred_eq,
      Set.mem_univ, iff_true]
    exact ⟨⟨xiColourCount k z, by have := xiColourCount_le k z; omega⟩, rfl⟩
  have h := measure_biUnion_finset (μ := iidColourMeasure p.1)
    (s := (Finset.univ : Finset (Fin (n + 1))))
    (f := fun j : Fin (n + 1) => {z : ℕ → ℕ | xiColourCount k z = j})
    (fun a _ b _ hab => Set.disjoint_left.2 fun z ha hb =>
      hab (Fin.ext (ha.symm.trans hb)))
    (fun j _ => measurableSet_xiColourCount_eq k j)
  rw [hU, measure_univ] at h
  rw [← h]
  rfl

open Classical in
/-- Source: schweinsberg2000, sec. 3, pp. 10–11. -/
noncomputable def xiBlockQ (p : RankedMass) {n : ℕ} (k j : Fin (n + 1)) : ℝ :=
  if paintboxCollisionMass p = 0 then blockQ n k j else
    ((iidColourMeasure p.1 {z | xiColourCount k z = j}).toReal - if j = k then 1 else 0) /
      (paintboxCollisionMass p).toReal

theorem measurable_xiBlockQ {n : ℕ} (k j : Fin (n + 1)) :
    Measurable (fun p => xiBlockQ p k j) := by
  classical
  change Measurable (fun p => if paintboxCollisionMass p = 0 then blockQ n k j else
    ((iidColourMeasure p.1 {z | xiColourCount k z = j}).toReal - if j = k then 1 else 0) /
      (paintboxCollisionMass p).toReal)
  exact Measurable.ite (measurableSet_eq_fun measurable_paintboxCollisionMass measurable_const)
    measurable_const
    (((measurable_iidColourMeasure_xiColourCount k j).ennreal_toReal.sub measurable_const).div
      measurable_paintboxCollisionMass.ennreal_toReal)

theorem xiBlockQ_off_diag_nonneg (p : RankedMass) {n : ℕ} (k j : Fin (n + 1)) (hkj : k ≠ j) :
    0 ≤ xiBlockQ p k j := by
  classical
  by_cases hp : paintboxCollisionMass p = 0
  · have h := (blockChain n).off_diag_nonneg k j hkj
    rw [blockChain_Q] at h
    simpa only [xiBlockQ, ite_eq_left hp] using h
  · simp only [xiBlockQ, ite_eq_right hp, ite_eq_right (Ne.symm hkj), sub_zero]
    exact div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

theorem xiBlockQ_row_sum (p : RankedMass) {n : ℕ} (k : Fin (n + 1)) :
    ∑ j, xiBlockQ p k j = 0 := by
  classical
  by_cases hp : paintboxCollisionMass p = 0
  · have h := (blockChain n).row_sum k
    simp only [blockChain_Q] at h
    simpa only [xiBlockQ, ite_eq_left hp] using h
  · simp only [xiBlockQ, ite_eq_right hp]
    rw [← Finset.sum_div, Finset.sum_sub_distrib, sum_iidColourMeasure_xiColourCount]
    simp

/-- Source: schweinsberg2000, sec. 3, pp. 10–11. -/
noncomputable def xiBlockPaintboxChain (p : RankedMass) (n : ℕ) : RateChain (Fin (n + 1)) where
  Q := xiBlockQ p
  off_diag_nonneg := xiBlockQ_off_diag_nonneg p
  row_sum := xiBlockQ_row_sum p

theorem xiBlockPaintboxChain_Q (p : RankedMass) (n : ℕ) :
    (xiBlockPaintboxChain p n).Q = xiBlockQ p := rfl

theorem xiBlockPaintboxChain_rate_bound (p : RankedMass) {n : ℕ} (k : Fin (n + 1)) :
    (xiBlockPaintboxChain p n).rate k ≤ ((k : ℕ).choose 2 : ℝ) := by
  classical
  by_cases hp : paintboxCollisionMass p = 0
  · change -xiBlockQ p k k ≤ _
    rw [xiBlockQ, ite_eq_left hp]
    change (blockChain n).rate k ≤ _
    rw [blockChain_rate, coalRate_cast_eq_choose]
  · have hm : 0 < (paintboxCollisionMass p).toReal :=
      ENNReal.toReal_pos hp
        (ne_top_of_le_ne_top ENNReal.one_ne_top (paintboxCollisionMass_le_one p))
    have hS : {z : ℕ → ℕ | xiColourCount k z = (k : ℕ)} = (finitePaintboxCollision k)ᶜ := by
      ext z
      exact xiColourCount_eq_self_iff k z
    have hb := ENNReal.toReal_mono
      (ENNReal.mul_ne_top (by simp) (ne_top_of_le_ne_top ENNReal.one_ne_top
        (paintboxCollisionMass_le_one p)))
      (iidColourMeasure_finite_collision_bound p k)
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast] at hb
    have hc := probReal_compl_eq_one_sub (μ := iidColourMeasure p.1)
      (measurableSet_finitePaintboxCollision k)
    change -xiBlockQ p k k ≤ _
    rw [xiBlockQ, ite_eq_right hp, ite_eq_left rfl, hS]
    have hc' : (iidColourMeasure p.1 (finitePaintboxCollision k)ᶜ).toReal =
        1 - (iidColourMeasure p.1 (finitePaintboxCollision k)).toReal := hc
    rw [hc']
    generalize (iidColourMeasure p.1 (finitePaintboxCollision k)).toReal = C at hb ⊢
    rw [show -((1 - C - 1) / (paintboxCollisionMass p).toReal) =
      C / (paintboxCollisionMass p).toReal by ring, div_le_iff₀ hm]
    linarith

theorem xiBlockQ_abs_bound (p : RankedMass) {n : ℕ} (k j : Fin (n + 1)) :
    |xiBlockQ p k j| ≤ ((k : ℕ).choose 2 : ℝ) :=
  (xiRateChain_entry_bound (xiBlockPaintboxChain p n) k j).trans
    (xiBlockPaintboxChain_rate_bound p k)

theorem integrable_xiBlockQ (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ] {n : ℕ}
    (k j : Fin (n + 1)) : Integrable (fun p => xiBlockQ p k j) Ξ := by
  apply Integrable.of_bound (measurable_xiBlockQ k j).aestronglyMeasurable
    ((k : ℕ).choose 2 : ℝ)
  exact ae_of_all _ (fun p => by simpa only [Real.norm_eq_abs] using xiBlockQ_abs_bound p k j)

/-- Source: schweinsberg2000, sec. 3, pp. 10–11. -/
noncomputable def xiBlockRate (Ξ : Measure RankedMass) {n : ℕ} (k j : Fin (n + 1)) : ℝ :=
  ∫ p, xiBlockQ p k j ∂Ξ

/-- Source: schweinsberg2000, sec. 3, pp. 10–11. -/
noncomputable def xiBlockChain (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ] (n : ℕ) :
    RateChain (Fin (n + 1)) where
  Q := xiBlockRate Ξ
  off_diag_nonneg k j h := integral_nonneg (fun p => xiBlockQ_off_diag_nonneg p k j h)
  row_sum k := by
    unfold xiBlockRate
    rw [← integral_finsetSum _ (fun j _ => integrable_xiBlockQ Ξ k j)]
    simp_rw [xiBlockQ_row_sum]
    simp

theorem xiBlockChain_pair_rate {n : ℕ} (k : Fin (n + 1)) (hk : (k : ℕ) = 2) :
    (xiBlockChain Ξ n).rate k = Ξ.real Set.univ := by
  classical
  have hrate (p : RankedMass) : -xiBlockQ p k k = 1 := by
    by_cases hp : paintboxCollisionMass p = 0
    · rw [xiBlockQ, ite_eq_left hp]
      change (blockChain n).rate k = 1
      rw [blockChain_rate, coalRate_cast_eq_choose, hk]
      norm_num
    · have hS : {z : ℕ → ℕ | xiColourCount k z = (k : ℕ)} = (finitePaintboxCollision k)ᶜ := by
        ext z
        exact xiColourCount_eq_self_iff k z
      have hpair : finitePaintboxCollision 2 =
          pairSetPaintboxCollision (Finset.univ : Finset (Fin 2)) := by
        have hU : (Finset.univ : Finset (Fin 2)).powersetCard 2 = {Finset.univ} := by
          ext t
          simp only [Finset.mem_powersetCard, Finset.mem_singleton]
          constructor
          · rintro ⟨ht, hc⟩
            exact Finset.eq_of_subset_of_card_le ht (by simp [hc])
          · rintro rfl
            simp
        rw [finitePaintboxCollision_eq_biUnion, hU]
        simp
      have hmass : iidColourMeasure p.1 (finitePaintboxCollision (k : ℕ)) =
          paintboxCollisionMass p := by
        rw [hk, hpair]
        exact iidColourMeasure_pairSet_collision p _ (by simp)
      have hc : (iidColourMeasure p.1 (finitePaintboxCollision k)ᶜ).toReal =
          1 - (iidColourMeasure p.1 (finitePaintboxCollision k)).toReal :=
        probReal_compl_eq_one_sub (measurableSet_finitePaintboxCollision k)
      rw [xiBlockQ, ite_eq_right hp, ite_eq_left rfl, hS, hc, hmass]
      have hpos : 0 < (paintboxCollisionMass p).toReal := ENNReal.toReal_pos hp
        (ne_top_of_le_ne_top ENNReal.one_ne_top (paintboxCollisionMass_le_one p))
      field_simp
      ring
  change -(∫ p, xiBlockQ p k k ∂Ξ) = _
  rw [← integral_neg]
  simp_rw [hrate]
  simp

theorem xiBlockChain_Q (n : ℕ) : (xiBlockChain Ξ n).Q = xiBlockRate Ξ := rfl

/-- Source: schweinsberg2000, sec. 3, pp. 10–11. -/
def xiBlockCount {n : ℕ} (π : Finpartition (Finset.univ : Finset (Fin n))) : Fin (n + 1) :=
  ⟨π.parts.card, Nat.lt_succ_of_le (by simpa using π.card_parts_le_card)⟩

@[simp]
theorem coe_xiBlockCount {n : ℕ} (π : Finpartition (Finset.univ : Finset (Fin n))) :
    (xiBlockCount π : ℕ) = π.parts.card := rfl

theorem sum_xiPaintboxQ_fibre (p : RankedMass) {n : ℕ}
    (π : Finpartition (Finset.univ : Finset (Fin n))) (j : Fin (n + 1)) :
    ∑ σ with xiBlockCount σ = j, xiPaintboxQ p π σ = xiBlockQ p (xiBlockCount π) j := by
  classical
  by_cases hp : paintboxCollisionMass p = 0
  · simp only [xiPaintboxQ, xiBlockQ, ite_eq_left hp]
    have h := partitionChain_lumps (α := Fin n) π
      ⟨j, by rw [Fintype.card_fin]; exact j.2⟩
    have hfil : (Finset.univ.filter fun σ => blockCount σ =
        (⟨j, by rw [Fintype.card_fin]; exact j.2⟩ : Fin (Fintype.card (Fin n) + 1))) =
        Finset.univ.filter fun σ => xiBlockCount σ = j :=
      Finset.filter_congr fun σ _ => by simp [blockCount, Fin.ext_iff]
    rw [hfil] at h
    refine h.trans ?_
    simp only [blockChain_Q, blockQ, blockCount, xiBlockCount, Fin.ext_iff]
    congr
  · simp only [xiPaintboxQ, xiBlockQ, ite_eq_right hp]
    have hA : ∑ σ with xiBlockCount σ = j, (xiPaintboxLaw p π {σ}).toReal =
        (iidColourMeasure p.1 {z | xiColourCount (xiBlockCount π : ℕ) z = j}).toReal := by
      rw [← ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _), sum_measure_singleton]
      have hset : (↑(Finset.univ.filter fun σ => xiBlockCount σ = j) :
          Set (Finpartition (Finset.univ : Finset (Fin n)))) = {σ | σ.parts.card = (j : ℕ)} := by
        ext σ
        simp [Fin.ext_iff]
      rw [hset, xiPaintboxLaw_card_parts]
      rfl
    have hB : ∑ σ with xiBlockCount σ = j, (if σ = π then (1 : ℝ) else 0) =
        if j = xiBlockCount π then 1 else 0 := by
      rw [Finset.sum_filter, Finset.sum_eq_single π (fun σ _ hσ => by simp [hσ]) (by simp)]
      simp [eq_comm]
    rw [← Finset.sum_div, Finset.sum_sub_distrib, hA, hB]

/-- Source: schweinsberg2000, sec. 3, pp. 10–11. -/
theorem xiPartitionChain_lumps_xiBlockChain (n : ℕ) :
    (xiPartitionChain (α := Fin n) Ξ).Lumps xiBlockCount (xiBlockChain Ξ n) := by
  intro π t
  change ∑ σ with xiBlockCount σ = t, ∫ p, xiPaintboxQ p π σ ∂Ξ =
    ∫ p, xiBlockQ p (xiBlockCount π) t ∂Ξ
  rw [← integral_finsetSum _ (fun σ _ => integrable_xiPaintboxQ Ξ π σ)]
  exact integral_congr_ae (ae_of_all _ fun p => sum_xiPaintboxQ_fibre p π t)

theorem xiBlockQ_self_of_le_one (p : RankedMass) {n : ℕ} (k : Fin (n + 1)) (hk : (k : ℕ) ≤ 1) :
    xiBlockQ p k k = 0 := by
  classical
  by_cases hp : paintboxCollisionMass p = 0
  · simp [xiBlockQ, hp, blockQ, coalRate_eq_zero hk]
  · have hS : {z : ℕ → ℕ | xiColourCount k z = (k : ℕ)} = Set.univ :=
      Set.eq_univ_of_forall fun z => xiColourCount_eq_self_of_le_one hk z
    simp [xiBlockQ, hp, hS]

theorem xiBlockChain_rate_of_le_one (n : ℕ) (k : Fin (n + 1)) (hk : (k : ℕ) ≤ 1) :
    (xiBlockChain Ξ n).rate k = 0 := by
  change -xiBlockRate Ξ k k = 0
  unfold xiBlockRate
  simp_rw [xiBlockQ_self_of_le_one _ k hk]
  simp

theorem xiBlockChain_isAbsorbingSet (n : ℕ) :
    (xiBlockChain Ξ n).jumpChain.IsAbsorbingSet (coalesced n) :=
  RateChain.jumpChain_isAbsorbingSet fun k hk =>
    xiBlockChain_rate_of_le_one n k (mem_coalesced.1 hk)

theorem exists_partition_card_parts {n k : ℕ} (h1 : 1 ≤ k) (hk : k ≤ n) :
    ∃ π : Finpartition (Finset.univ : Finset (Fin n)), π.parts.card = k := by
  classical
  refine ⟨Finpartition.ofSetoid (Setoid.ker fun a : Fin n => min a.val (k - 1)), ?_⟩
  rw [card_parts_ofSetoid_ker]
  have him : Finset.univ.image (fun a : Fin n => min a.val (k - 1)) = Finset.range k := by
    ext m
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_range]
    constructor
    · rintro ⟨a, rfl⟩
      omega
    · intro hm
      exact ⟨⟨m, by omega⟩, by simp only; omega⟩
  rw [him, Finset.card_range]

theorem xiPartitionChain_Q_eq_zero_of_xiBlockCount_eq {n : ℕ}
    (x y : Finpartition (Finset.univ : Finset (Fin n))) (hxy : x ≠ y)
    (h : xiBlockCount x = xiBlockCount y) : (xiPartitionChain Ξ).Q x y = 0 := by
  by_contra hQ
  have hle : x ≤ y := by
    by_contra hnle
    exact hQ (xiPartitionChain_Q_zero_of_not_le Ξ x y hnle)
  have := card_parts_lt_of_lt hle hxy
  have h' := congrArg Fin.val h
  simp only [coe_xiBlockCount] at h'
  omega

theorem xiBlockChain_rate_eq {n : ℕ} (π : Finpartition (Finset.univ : Finset (Fin n))) :
    (xiBlockChain Ξ n).rate (xiBlockCount π) = (xiPartitionChain Ξ).rate π :=
  ((xiPartitionChain_lumps_xiBlockChain (Ξ := Ξ) n).rate_eq
    (fun x y hxy h => xiPartitionChain_Q_eq_zero_of_xiBlockCount_eq x y hxy h) π).symm

theorem xiBlockChain_rate_pos (hne : Ξ ≠ 0) {n : ℕ} {k : Fin (n + 1)} (hk : k ∉ coalesced n) :
    0 < (xiBlockChain Ξ n).rate k := by
  have hk2 : 2 ≤ (k : ℕ) := by
    rw [mem_coalesced, not_le] at hk
    exact hk
  obtain ⟨π, hπ⟩ := exists_partition_card_parts (n := n) (k := k) (by omega) (by omega)
  have hπk : xiBlockCount π = k := Fin.ext (by simpa using hπ)
  rw [← hπk, xiBlockChain_rate_eq]
  exact xiPartitionChain_rate_pos hne π (by omega)

theorem xiBlockChain_reaches (hne : Ξ ≠ 0) (n : ℕ) :
    (xiBlockChain Ξ n).jumpChain.Reaches (coalesced n) := by
  refine FinChain.reaches_of_rank _ _ (fun k => (k : ℕ)) fun k hk => ?_
  have hk2 : 2 ≤ (k : ℕ) := by
    rw [mem_coalesced, not_le] at hk
    exact hk
  have hpos : 0 < (xiBlockChain Ξ n).rate k := xiBlockChain_rate_pos hne hk
  obtain ⟨j, hjk, hj⟩ : ∃ j, j ≠ k ∧ 0 < (xiBlockChain Ξ n).Q k j := by
    by_contra h
    simp only [not_exists, not_and, not_lt] at h
    have hs := (xiBlockChain Ξ n).rate_eq_sum k
    have hle : ∑ y ∈ univ.erase k, (xiBlockChain Ξ n).Q k y ≤ 0 :=
      Finset.sum_nonpos fun y hy => h y (Finset.ne_of_mem_erase hy)
    linarith
  refine ⟨j, ?_, ?_⟩
  · rw [RateChain.jumpChain_P_of_ne hpos.ne' (Ne.symm hjk)]
    exact div_pos hj hpos
  · obtain ⟨π, hπ⟩ := exists_partition_card_parts (n := n) (k := k) (by omega) (by omega)
    have hπk : xiBlockCount π = k := Fin.ext (by simpa using hπ)
    have hL := xiPartitionChain_lumps_xiBlockChain (Ξ := Ξ) n π j
    rw [hπk] at hL
    rw [← hL] at hj
    obtain ⟨σ, hσ, hσ0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hj.ne'
    have hσj : xiBlockCount σ = j := (Finset.mem_filter.1 hσ).2
    have hle : π ≤ σ := by
      by_contra hnle
      exact hσ0 (xiPartitionChain_Q_zero_of_not_le Ξ π σ hnle)
    have hc := Finpartition.card_mono hle
    have hjv := congrArg Fin.val hσj
    simp only [coe_xiBlockCount] at hjv
    have hjne : (j : ℕ) ≠ k := fun h => hjk (Fin.ext h)
    omega

/-- Source: hobolth_siri_jegousse_bladt2018, sec. 2.4, Thm 2.5, eq. 7–11, p. 11. -/
theorem coalescent_tree_height_moments_xi_block_neutral (hne : Ξ ≠ 0) (n : ℕ)
    (α : Tr (coalesced n) → ℝ) (hα : ∀ x, 0 ≤ α x) :
    (∑ x : Tr (coalesced n), ENNReal.ofReal (α x) *
        ∫⁻ p, (xiBlockChain Ξ n).timeBefore (coalesced n) p
          ∂(xiBlockChain Ξ n).jumpHoldLaw x.1 =
      ENNReal.ofReal (α ⬝ᵥ (occ (xiBlockChain Ξ n) (coalesced n) *ᵥ fun _ => 1))) ∧
    (∑ x : Tr (coalesced n), ENNReal.ofReal (α x) *
        ∫⁻ p, (xiBlockChain Ξ n).timeBefore (coalesced n) p ^ 2
          ∂(xiBlockChain Ξ n).jumpHoldLaw x.1 =
      ENNReal.ofReal (2 * (α ⬝ᵥ (occ (xiBlockChain Ξ n) (coalesced n) *ᵥ
        (diagonal (fun _ => 1) *ᵥ (occ (xiBlockChain Ξ n) (coalesced n) *ᵥ
          fun _ => 1)))))) := by
  have hA := xiBlockChain_isAbsorbingSet (Ξ := Ξ) n
  have hR := xiBlockChain_reaches hne n
  have h1 := phaseType_moment hA hR (r := fun _ => 1) (fun _ => zero_le_one) 1 α hα
  have h2 := phaseType_moment hA hR (r := fun _ => 1) (fun _ => zero_le_one) 2 α hα
  simp only [pow_one] at h1
  rw [momentVec_one] at h1
  rw [momentVec_two, dotProduct_smul, smul_eq_mul] at h2
  exact ⟨h1, h2⟩

/-- Source: hobolth_siri_jegousse_bladt2018, sec. 2.4, Thm 2.5, eq. 7–11, p. 11. -/
theorem coalescent_tree_length_moments_xi_block_neutral (hne : Ξ ≠ 0) (n : ℕ)
    (α : Tr (coalesced n) → ℝ) (hα : ∀ x, 0 ≤ α x) :
    (∑ x : Tr (coalesced n), ENNReal.ofReal (α x) *
        ∫⁻ p, (xiBlockChain Ξ n).costBefore (coalesced n) (fun b => ((b : ℕ) : ℝ)) p
          ∂(xiBlockChain Ξ n).jumpHoldLaw x.1 =
      ENNReal.ofReal (α ⬝ᵥ (occ (xiBlockChain Ξ n) (coalesced n) *ᵥ
        fun b => ((b.1 : ℕ) : ℝ)))) ∧
    (∑ x : Tr (coalesced n), ENNReal.ofReal (α x) *
        ∫⁻ p, (xiBlockChain Ξ n).costBefore (coalesced n) (fun b => ((b : ℕ) : ℝ)) p ^ 2
          ∂(xiBlockChain Ξ n).jumpHoldLaw x.1 =
      ENNReal.ofReal (2 * (α ⬝ᵥ (occ (xiBlockChain Ξ n) (coalesced n) *ᵥ
        (diagonal (fun b => ((b.1 : ℕ) : ℝ)) *ᵥ (occ (xiBlockChain Ξ n) (coalesced n) *ᵥ
          fun b => ((b.1 : ℕ) : ℝ))))))) := by
  have hA := xiBlockChain_isAbsorbingSet (Ξ := Ξ) n
  have hR := xiBlockChain_reaches hne n
  have hr : ∀ b : Fin (n + 1), 0 ≤ ((b : ℕ) : ℝ) := fun b => Nat.cast_nonneg _
  have h1 := phaseType_moment hA hR hr 1 α hα
  have h2 := phaseType_moment hA hR hr 2 α hα
  simp only [pow_one] at h1
  rw [momentVec_one] at h1
  rw [momentVec_two, dotProduct_smul, smul_eq_mul] at h2
  exact ⟨h1, h2⟩

/-- Source: hobolth_siri_jegousse_bladt2018, sec. 2.4, Thm 2.5, eq. 7–11, p. 11. -/
theorem coalescent_tree_height_length_cross_moment_xi_block_neutral (hne : Ξ ≠ 0)
    (n : ℕ) (x : Tr (coalesced n)) :
    ∫⁻ p, (xiBlockChain Ξ n).timeBefore (coalesced n) p *
        (xiBlockChain Ξ n).costBefore (coalesced n) (fun b => ((b : ℕ) : ℝ)) p
        ∂(xiBlockChain Ξ n).jumpHoldLaw x.1 =
      ENNReal.ofReal
        ((occ (xiBlockChain Ξ n) (coalesced n) *ᵥ (diagonal (fun _ => 1) *ᵥ
            (occ (xiBlockChain Ξ n) (coalesced n) *ᵥ fun b => ((b.1 : ℕ) : ℝ)))) x +
         (occ (xiBlockChain Ξ n) (coalesced n) *ᵥ (diagonal (fun b => ((b.1 : ℕ) : ℝ)) *ᵥ
            (occ (xiBlockChain Ξ n) (coalesced n) *ᵥ fun _ => 1))) x) :=
  phaseType_cross_moment (xiBlockChain_isAbsorbingSet n) (xiBlockChain_reaches hne n)
    (fun _ => zero_le_one) (fun b => Nat.cast_nonneg (b : ℕ)) x

def xiBlockFullSample (n : ℕ) (hn : 2 ≤ n) : Tr (coalesced n) :=
  ⟨Fin.last n, fun h => by have := mem_coalesced.1 h; simp at this; omega⟩

/-- Source: hobolth_siri_jegousse_bladt2018, sec. 2.4, Thm 2.5, eq. 7–11, p. 11. -/
theorem xi_block_moment_from_full_sample (hunit : Ξ Set.univ = 1) {n : ℕ} (hn : 2 ≤ n)
    {r : Fin (n + 1) → ℝ} (hr : ∀ b, 0 ≤ r b) (m : ℕ) :
    ∫⁻ p, (xiBlockChain Ξ n).costBefore (coalesced n) r p ^ m
        ∂(xiBlockChain Ξ n).jumpHoldLaw (xiBlockFullSample n hn).1 =
      ENNReal.ofReal (momentVec (xiBlockChain Ξ n) (coalesced n) r m (xiBlockFullSample n hn)) := by
  have hne : Ξ ≠ 0 := by
    intro h
    simp [h] at hunit
  exact lintegral_costBefore_pow (xiBlockChain_isAbsorbingSet n) (xiBlockChain_reaches hne n)
    hr m (xiBlockFullSample n hn)

end Rhone.Coalescent
