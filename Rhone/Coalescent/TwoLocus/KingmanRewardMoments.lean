/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.TwoLocus.CalendarTreeMoments
public import Rhone.Coalescent.PartitionCarryingChain.Phi
public import Rhone.MarkovChain.JumpProcesses.PhaseTypeRewardMoments
public import Rhone.MarkovChain.RateReach

/-! # Joint tree rewards on the labelled, trimmed two-locus Kingman ARG -/

@[expose] public section
noncomputable section

namespace Rhone.Coalescent.TwoLocusKingmanRewardMoments

open Finset MeasureTheory MarkovChain MarkovChain.PhaseType
open TwoLocusGenealogy ArgLumping TwoLocusCalendarTreeMoments
open scoped NNReal ENNReal Matrix

local instance (n : ℕ) : MeasurableSpace (Sts n) := ⊤
local instance (n : ℕ) : DiscreteMeasurableSpace (Sts n) := ⟨fun _ => trivial⟩

/-- A trimmed locus has either no material or at least two nonempty carriers. -/
theorem carrierCount_ne_one {n : ℕ} (L : Sts n) :
    na L.val ≠ 1 ∧ nb L.val ≠ 1 := by
  constructor
  · simpa only [na, carA, Finset.nonempty_iff_ne_empty] using card_filter_ne_one L.property.sideA
  · simpa only [nb, carB, Finset.nonempty_iff_ne_empty] using card_filter_ne_one L.property.sideB

private theorem stateCard_ne_one {n : ℕ} (L : Sts n) : L.val.card ≠ 1 := by
  intro h
  obtain ⟨p, hp⟩ := Finset.card_eq_one.mp h
  have hmem : p ∈ L.val := by simp [hp]
  obtain hA | hB := L.property.wf.carries p hmem
  · exact (carrierCount_ne_one L).1 (by simp [na, carA, hp, filter_singleton, hA])
  · exact (carrierCount_ne_one L).2 (by simp [nb, carB, hp, filter_singleton, hB])

theorem jointEnd_absorbs (n : ℕ) (ρ : ℝ) (hρ : 0 ≤ ρ) :
    (trimmedChain n ρ hρ).jumpChain.IsAbsorbingSet (jointEnd n) := by
  apply RateChain.jumpChain_isAbsorbingSet
  intro L hL
  have h : L = emptyState n := mem_singleton.mp hL
  subst L
  simp [RateChain.rate, trimmedChain, Qlit, qOff, emptyState, recLins]

private theorem coalT_card_lt {n : ℕ} {L : Sts n} {p q : Lin n}
    (hp : p ∈ L.val) (hq : q ∈ L.val) (hpq : p ≠ q) :
    (coalT L.val p q).card < L.val.card := by
  have htrim : (trim (coalL L.val p q)).card ≤ (coalL L.val p q).card :=
    (card_le_card (erase_subset _ _)).trans card_image_le
  exact htrim.trans_lt
    (PartitionCarryingChain.card_coalL_lt hp (mem_erase.mpr ⟨hpq.symm, hq⟩))

private theorem coalT_adj {n : ℕ} (ρ : ℝ) (hρ : 0 ≤ ρ)
    {L : Sts n} {p q : Lin n} (hp : p ∈ L.val) (hq : q ∈ L.val) (hpq : p ≠ q) :
    (trimmedChain n ρ hρ).Adj L ⟨coalT L.val p q, inv_coalT L.property hp hq hpq⟩ := by
  let M : Sts n := ⟨coalT L.val p q, inv_coalT L.property hp hq hpq⟩
  have hcard : M.val.card < L.val.card := coalT_card_lt hp hq hpq
  have hne : L ≠ M := by intro e; exact hcard.ne (congrArg (fun w : Sts n => w.val.card) e).symm
  refine ⟨hne, ?_⟩
  change 0 < Qlit ρ L M
  rw [Qlit, ite_eq_right hne, qOff]
  have hpos : 0 < (L.val.offDiag.filter fun z => coalT L.val z.1 z.2 = M.val).card :=
    Finset.card_pos.mpr ⟨(p, q), mem_filter.mpr ⟨mem_offDiag.mpr ⟨hp, hq, hpq⟩, rfl⟩⟩
  have hpositive : (0 : ℝ) <
      ((L.val.offDiag.filter fun z => coalT L.val z.1 z.2 = M.val).card : ℝ) := by
    exact_mod_cast hpos
  positivity

/-- Successive positive-rate pair mergers reach the empty state from every trimmed state. -/
theorem jointEnd_reaches (n : ℕ) (ρ : ℝ) (hρ : 0 ≤ ρ) :
    (trimmedChain n ρ hρ).jumpChain.Reaches (jointEnd n) := by
  apply RateChain.reaches_of_reflTransGen
  intro L
  induction hcard : L.val.card using Nat.strong_induction_on generalizing L with
  | h m ih =>
      by_cases h0 : L.val = ∅
      · have hL : L = emptyState n := Subtype.ext h0
        exact ⟨L, mem_singleton.mpr hL, Relation.ReflTransGen.refl⟩
      · have hlarge : 1 < L.val.card := by
          have hpos : 0 < L.val.card := card_pos.mpr (nonempty_iff_ne_empty.mpr h0)
          have hne := stateCard_ne_one L
          omega
        obtain ⟨p, q, hp, hq, hpq⟩ := one_lt_card_iff.mp hlarge
        let M : Sts n := ⟨coalT L.val p q, inv_coalT L.property hp hq hpq⟩
        have hlt : M.val.card < L.val.card := coalT_card_lt hp hq hpq
        obtain ⟨K, hK, hMK⟩ := ih _ (hcard ▸ hlt) M rfl
        exact ⟨K, hK, (Relation.ReflTransGen.single (coalT_adj ρ hρ hp hq hpq)).trans hMK⟩

private theorem localEnd_closed {n : ℕ} (ρ : ℝ) (hρ : 0 ≤ ρ)
    (f : Lin n → Finset (Fin n))
    (hside : ∀ p, f p = p.1 ∨ f p = p.2)
    (hmerge : ∀ p q, f p = ∅ → f q = ∅ → f (coalNew p q) = ∅) :
    (trimmedChain n ρ hρ).jumpChain.IsClosedSet
      (univ.filter (fun L : Sts n => ∀ p ∈ L.val, f p = ∅)) := by
  classical
  apply RateChain.isClosedSet_jumpChain
  intro L hL M hM
  have hne : L ≠ M := fun h => hM (h ▸ hL)
  have hL' : ∀ p ∈ L.val, f p = ∅ := (mem_filter.mp hL).2
  have hrec : recLins L.val = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p hp
    have hp' : p ∈ L.val ∧ p.1 ≠ ∅ ∧ p.2 ≠ ∅ := mem_filter.mp hp
    obtain hA | hB := hside p
    · exact hp'.2.1 (hA.symm.trans (hL' p hp'.1))
    · exact hp'.2.2 (hB.symm.trans (hL' p hp'.1))
  have hcoal : (L.val.offDiag.filter (fun z => coalT L.val z.1 z.2 = M.val)) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro z hz
    obtain ⟨hz, hzM⟩ := mem_filter.mp hz
    obtain ⟨hp, hq, _⟩ := mem_offDiag.mp hz
    apply hM (mem_filter.mpr ⟨mem_univ _, ?_⟩)
    intro l hl
    rw [← hzM] at hl
    obtain ⟨rfl, _⟩ | he := mem_coalT L.property z.1 z.2 hl
    · exact hmerge z.1 z.2 (hL' z.1 hp) (hL' z.2 hq)
    · exact hL' l (mem_of_mem_erase (mem_of_mem_erase he))
  change Qlit ρ L M = 0
  rw [Qlit, ite_eq_right hne]
  simp [qOff, hcoal, hrec]

/-- Once the first locus has reached its MRCA and its material is dropped, it stays absent. -/
theorem localEndA_closed (n : ℕ) (ρ : ℝ) (hρ : 0 ≤ ρ) :
    (trimmedChain n ρ hρ).jumpChain.IsClosedSet
      (univ.filter (fun L : Sts n => ∀ p ∈ L.val, p.1 = ∅)) := by
  apply localEnd_closed ρ hρ Prod.fst (fun _ => Or.inl rfl)
  intro p q hp hq
  simp [coalNew, trimLin, hp, hq]

/-- Once the second locus has reached its MRCA and its material is dropped, it stays absent. -/
theorem localEndB_closed (n : ℕ) (ρ : ℝ) (hρ : 0 ≤ ρ) :
    (trimmedChain n ρ hρ).jumpChain.IsClosedSet
      (univ.filter (fun L : Sts n => ∀ p ∈ L.val, p.2 = ∅)) := by
  apply localEnd_closed ρ hρ Prod.snd (fun _ => Or.inr rfl)
  intro p q hp hq
  simp [coalNew, trimLin, hp, hq]

/-- The two marginal trees and the whole trimmed ARG have distinct rewards. -/
inductive TreeReward
  | heightA | heightB | heightAny | lengthA | lengthB | lengthAny

/-- A height accrues at speed one while its ancestral material remains. Branch length
accrues at the number of carriers, counting a double carrier once for the whole ARG. -/
def reward {n : ℕ} (kind : TreeReward) (L : Sts n) : ℝ :=
  match kind with
  | .heightA => if na L.val = 0 then 0 else 1
  | .heightB => if nb L.val = 0 then 0 else 1
  | .heightAny => if L.val.card = 0 then 0 else 1
  | .lengthA => na L.val
  | .lengthB => nb L.val
  | .lengthAny => L.val.card

theorem reward_nonneg {n : ℕ} (kind : TreeReward) (L : Sts n) :
    0 ≤ reward kind L := by
  cases kind <;> simp only [reward]
  all_goals positivity

/-- The cost is accrued along the labelled physical ARG's holding path. -/
def treeCost {n : ℕ} (ρ : ℝ) (hρ : 0 ≤ ρ) (kind : TreeReward)
    (p : (ℕ → Sts n) × (ℕ → ℝ)) : ℝ≥0∞ :=
  (trimmedChain n ρ hρ).costBefore (jointEnd n) (reward kind) p

theorem whole_height_eq_timeBefore {n : ℕ} (ρ : ℝ) (hρ : 0 ≤ ρ)
    (p : (ℕ → Sts n) × (ℕ → ℝ)) :
    treeCost ρ hρ .heightAny p = (trimmedChain n ρ hρ).timeBefore (jointEnd n) p := by
  unfold treeCost RateChain.timeBefore RateChain.costBefore
  apply tsum_congr
  intro k
  by_cases hk : p.1 k ∈ jointEnd n
  · simp [hk]
  · have hn : (p.1 k).val.card ≠ 0 := by
      intro he
      exact hk (mem_singleton.mpr (Subtype.ext (card_eq_zero.mp he)))
    simp [hk, reward, hn]

/-- First moments for each physical tree reward from the labelled sample, with
the initial row concentrated at sampleStart. -/
theorem mean_treeReward {n : ℕ} (hn : 2 ≤ n) (ρ : ℝ) (hρ : 0 ≤ ρ) (kind : TreeReward) :
    let R := trimmedChain n ρ hρ
    let A := jointEnd n
    let x := sampleStart n hn
    lintegral (R.jumpHoldLaw x.val) (treeCost ρ hρ kind) =
      ENNReal.ofReal ((occ R A *ᵥ rew A (reward kind)) x) := by
  exact phaseType_first_moment (jointEnd_absorbs n ρ hρ) (jointEnd_reaches n ρ hρ)
    (reward_nonneg kind) (sampleStart n hn)

/-- All joint second moments on the same physical ARG, including cross-locus and
height–length pairs. Both possible reward orders appear in the occupation formula. -/
theorem cross_treeReward {n : ℕ} (hn : 2 ≤ n) (ρ : ℝ) (hρ : 0 ≤ ρ) (a b : TreeReward) :
    let R := trimmedChain n ρ hρ
    let A := jointEnd n
    let x := sampleStart n hn
    let ra := rew A (reward a)
    let rb := rew A (reward b)
    lintegral (R.jumpHoldLaw x.val) (fun p => treeCost ρ hρ a p * treeCost ρ hρ b p) =
      ENNReal.ofReal ((occ R A *ᵥ (Matrix.diagonal ra *ᵥ (occ R A *ᵥ rb))) x +
        (occ R A *ᵥ (Matrix.diagonal rb *ᵥ (occ R A *ᵥ ra))) x) := by
  exact phaseType_cross_moment (jointEnd_absorbs n ρ hρ) (jointEnd_reaches n ρ hρ)
    (reward_nonneg a) (reward_nonneg b) (sampleStart n hn)

private theorem potential_nonneg {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S]
    [DiscreteMeasurableSpace S] {R : RateChain S} {A : Finset S} (ha : R.jumpChain.IsAbsorbingSet A)
    (hr : R.jumpChain.Reaches A) {v : Tr A → ℝ} (hv : ∀ x, 0 ≤ v x) (x : Tr A) :
    0 ≤ (occ R A *ᵥ v) x := by
  let r (s : S) : ℝ := if h : s ∈ A then 0 else v ⟨s,h⟩
  have hn : ∀ s, 0 ≤ r s := by intro s; dsimp [r]; split_ifs <;> [exact le_rfl; exact hv _]
  have he : rew A r = v := by funext z; simp [rew,r,z.2]
  rw [← he, ← momentVec_one]
  exact momentVec_nonneg ha hr hn 1 x

/-- Choose a labelled transient configuration before drawing the holding path. -/
def initialMixture {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S]
    [DiscreteMeasurableSpace S]
    (R : RateChain S) (A : Finset S) (α : Tr A → ℝ≥0) : Measure ((ℕ → S) × (ℕ → ℝ)) :=
  Measure.sum fun x : Tr A => (α x : ℝ≥0∞) • R.jumpHoldLaw x.1

theorem initialMixture_probability {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S]
    [DiscreteMeasurableSpace S] (R : RateChain S) (A : Finset S) (α : Tr A → ℝ≥0)
    (hα : ∑ x, α x = 1) : IsProbabilityMeasure (initialMixture R A α) := by
  constructor
  simp [initialMixture, ← ENNReal.ofNNReal_finsetSum, hα]

private theorem mixture_row {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S]
    [DiscreteMeasurableSpace S] {R : RateChain S} {A : Finset S} (α : Tr A → ℝ≥0)
    (f : ((ℕ → S) × (ℕ → ℝ)) → ℝ≥0∞) {v : Tr A → ℝ} (hv : ∀ x, 0 ≤ v x)
    (rows : ∀ x : Tr A, ∫⁻ p, f p ∂(R.jumpHoldLaw x.1) = ENNReal.ofReal (v x)) :
    ∫⁻ p, f p ∂(initialMixture R A α) = ENNReal.ofReal ((fun x => (α x : ℝ)) ⬝ᵥ v) := by
  rw [initialMixture, lintegral_sum_measure, tsum_fintype]
  simp_rw [lintegral_smul_measure, rows, smul_eq_mul]
  unfold dotProduct
  rw [ENNReal.ofReal_sum_of_nonneg (s := univ) (f := fun i => (α i : ℝ) * v i)
    (fun i _ => mul_nonneg (α i).2 (hv i))]
  apply Finset.sum_congr rfl
  intro i _
  simpa only [ENNReal.ofReal_coe_nnreal] using
    (ENNReal.ofReal_mul (p := (α i : ℝ)) (q := v i) (α i).2).symm

/-- First and mixed second moments for every normalized distribution on the
transient labelled configurations, including incomplete material at either locus.
Source: hobolth_siri_jegousse_bladt2018, §2.4, Theorem 2.5. -/
theorem mixed_initial_tree_moments {n : ℕ} (ρ : ℝ) (hρ : 0 ≤ ρ)
    (α : Tr (jointEnd n) → ℝ≥0) (hα : ∑ x, α x = 1) (i j : TreeReward) :
    let R := trimmedChain n ρ hρ
    let A := jointEnd n
    let U := occ R A
    let v := rew A (reward i)
    let w := rew A (reward j)
    let a := fun x => (α x : ℝ)
    let law := initialMixture R A α
    IsProbabilityMeasure law ∧
    (∫⁻ p, treeCost ρ hρ i p ∂law) = ENNReal.ofReal (a ⬝ᵥ (U *ᵥ v)) ∧
    (∫⁻ p, treeCost ρ hρ i p * treeCost ρ hρ j p ∂law) =
      ENNReal.ofReal (a ⬝ᵥ (U *ᵥ (Matrix.diagonal v *ᵥ (U *ᵥ w))) +
                      a ⬝ᵥ (U *ᵥ (Matrix.diagonal w *ᵥ (U *ᵥ v)))) := by
  let R := trimmedChain n ρ hρ
  let A := jointEnd n
  let U := occ R A
  let v := rew A (reward i)
  let w := rew A (reward j)
  have ha := jointEnd_absorbs n ρ hρ
  have hr := jointEnd_reaches n ρ hρ
  have hi : ∀ x : Tr A, 0 ≤ v x := fun x => reward_nonneg i x.1
  have hj : ∀ x : Tr A, 0 ≤ w x := fun x => reward_nonneg j x.1
  have pos (v w : Tr A → ℝ) (hv : ∀ x, 0 ≤ v x) (hw : ∀ x, 0 ≤ w x) (x : Tr A) :
      0 ≤ (U *ᵥ (Matrix.diagonal v *ᵥ (U *ᵥ w))) x := by
    apply potential_nonneg ha hr _ x
    intro z
    rw [Matrix.mulVec_diagonal]
    exact mul_nonneg (hv z) (potential_nonneg ha hr hw z)
  refine ⟨initialMixture_probability R A α hα, ?_, ?_⟩
  · apply mixture_row α _ (potential_nonneg ha hr hi)
    exact fun x => phaseType_first_moment ha hr (reward_nonneg i) x
  · let p := U *ᵥ (Matrix.diagonal v *ᵥ (U *ᵥ w))
    let q := U *ᵥ (Matrix.diagonal w *ᵥ (U *ᵥ v))
    have hx : ∀ x, 0 ≤ (p+q) x := fun x => add_nonneg (pos v w hi hj x) (pos w v hj hi x)
    have hm := mixture_row α _ hx
      (fun x => phaseType_cross_moment ha hr (reward_nonneg i) (reward_nonneg j) x)
    rw [dotProduct_add] at hm
    exact hm

end Rhone.Coalescent.TwoLocusKingmanRewardMoments
