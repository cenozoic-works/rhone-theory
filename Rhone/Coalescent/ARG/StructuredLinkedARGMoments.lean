/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.ARG.StructuredLinkedARG
public import Rhone.Coalescent.TwoLocus.KingmanRewardMoments
public import Rhone.MarkovChain.JumpProcesses.RateFundamentalReward

/-!
# Height and branch length moments of the structured two-locus ARG

Source: hobolth_siri_jegousse_bladt2018, sec. 2.4, Thm. 2.5, eqs. (7)–(11), p. 11. -/

@[expose] public section
noncomputable section

namespace Rhone.Coalescent.StructuredLinkedARGMoments

open Finset MeasureTheory Matrix MarkovChain MarkovChain.PhaseType
open TwoLocusGenealogy ArgLumping StructuredLinkedARG
open scoped ENNReal NNReal Matrix

local instance instDecidableEqSts (n : ℕ) : DecidableEq (Sts n) := Subtype.instDecidableEq
local instance instDecidableEqState (n : ℕ) : DecidableEq (State n) := Subtype.instDecidableEq
local instance instMeasurableSpaceState (n : ℕ) : MeasurableSpace (State n) := ⊤
local instance instDiscreteMeasurableSpaceState (n : ℕ) :
    DiscreteMeasurableSpace (State n) := ⟨fun _ => trivial⟩

private theorem material_card_ne_one {n : ℕ} (x : State n) : (material x).card ≠ 1 := by
  intro h
  change x.val.1.val.card = 1 at h
  obtain ⟨p, hp⟩ := Finset.card_eq_one.mp h
  have hmem : p ∈ x.val.1.val := by simp [hp]
  obtain hA | hB := x.val.1.property.wf.carries p hmem
  · exact (TwoLocusKingmanRewardMoments.carrierCount_ne_one x.val.1).1
      (by simp [na, carA, hp, filter_singleton, hA])
  · exact (TwoLocusKingmanRewardMoments.carrierCount_ne_one x.val.1).2
      (by simp [nb, carB, hp, filter_singleton, hB])

/-- Source: hobolth_siri_jegousse_bladt2018, sec. 2.4, p. 11. -/
theorem terminal_isAbsorbingSet (n : ℕ) (m ρ : ℝ) (hm : 0 ≤ m) (hρ : 0 ≤ ρ) :
    (chain n m ρ hm hρ).jumpChain.IsAbsorbingSet (terminal n) := by
  apply RateChain.jumpChain_isAbsorbingSet
  intro x hx
  have hEq : x = StructuredLinkedARG.empty n := mem_singleton.mp hx
  subst x
  have hmat : material (StructuredLinkedARG.empty n) = ∅ := rfl
  have hEv : ∀ y, eventRate m ρ (StructuredLinkedARG.empty n) y = 0 := by
    intro y
    have hmig : migrationRate m (StructuredLinkedARG.empty n) y = 0 := by
      unfold migrationRate
      apply Finset.sum_eq_zero
      intro p _
      exact (Finset.notMem_empty p.val (hmat ▸ p.property)).elim
    have hcoal : coalescenceRate (StructuredLinkedARG.empty n) y = 0 := by
      unfold coalescenceRate
      apply Finset.sum_eq_zero
      intro pq _
      have hmem : pq.val ∈ (∅ : Finset (Lin n)).offDiag := hmat ▸ pq.property
      rw [Finset.offDiag_empty] at hmem
      exact (Finset.notMem_empty pq.val hmem).elim
    have hsplit : splitRate ρ (StructuredLinkedARG.empty n) y = 0 := by
      unfold splitRate
      apply Finset.sum_eq_zero
      intro p _
      have hmem : p.val ∈ recLins (∅ : Finset (Lin n)) := hmat ▸ p.property
      simp [recLins] at hmem
    simp [eventRate, hmig, hcoal, hsplit]
  simp [RateChain.rate, chain, hEv]

private theorem coal_card_lt {n : ℕ} {x : State n} {p q : Lin n}
    (hp : p ∈ material x) (hq : q ∈ material x) (hpq : p ≠ q) :
    (material (coal x p q hp hq hpq)).card < (material x).card := by
  change (coalT (material x) p q).card < (material x).card
  have htrim : (trim (coalL (material x) p q)).card ≤ (coalL (material x) p q).card :=
    (card_le_card (erase_subset _ _)).trans card_image_le
  exact htrim.trans_lt
    (PartitionCarryingChain.card_coalL_lt hp (mem_erase.mpr ⟨hpq.symm, hq⟩))

private theorem adj_coal {n : ℕ} {m ρ : ℝ} (hm : 0 ≤ m) (hρ : 0 ≤ ρ)
    {x : State n} {p q : Lin n} (hp : p ∈ material x) (hq : q ∈ material x) (hpq : p ≠ q)
    (hdeme : (p ∈ inDemeOne x) ↔ (q ∈ inDemeOne x)) :
    (chain n m ρ hm hρ).Adj x (coal x p q hp hq hpq) := by
  let y : State n := coal x p q hp hq hpq
  have hcard : (material y).card < (material x).card := coal_card_lt hp hq hpq
  have hne : x ≠ y := fun h => hcard.ne (congrArg (fun z => (material z).card) h).symm
  refine ⟨hne, ?_⟩
  rw [Q_of_ne m ρ hm hρ hne, eventRate]
  let pq : ↥(material x).offDiag := ⟨(p, q), mem_offDiag.mpr ⟨hp, hq, hpq⟩⟩
  have hle : (if ((pq.val.1 ∈ inDemeOne x) ↔ (pq.val.2 ∈ inDemeOne x)) ∧ coalEvent x pq = y
      then (1 / 2 : ℝ) else 0) ≤ coalescenceRate x y :=
    Finset.single_le_sum
      (f := fun z : ↥(material x).offDiag =>
        if ((z.val.1 ∈ inDemeOne x) ↔ (z.val.2 ∈ inDemeOne x)) ∧ coalEvent x z = y
        then (1 / 2 : ℝ) else 0)
      (fun z _ => by split_ifs <;> norm_num) (mem_univ pq)
  have hcond : ((pq.val.1 ∈ inDemeOne x) ↔ (pq.val.2 ∈ inDemeOne x)) ∧ coalEvent x pq = y :=
    ⟨hdeme, rfl⟩
  rw [ite_eq_left hcond] at hle
  linarith [migrationRate_nonneg hm x y, splitRate_nonneg hρ x y]

private theorem adj_migrate {n : ℕ} {m ρ : ℝ} (hm : 0 < m) (hρ : 0 ≤ ρ)
    {x : State n} (p : ↥(material x)) :
    (chain n m ρ hm.le hρ).Adj x (migrate x p) := by
  let y : State n := migrate x p
  have hne : x ≠ y := by
    intro h
    have hin := congrArg inDemeOne h
    rw [inDemeOne_migrate] at hin
    by_cases hp : p.val ∈ inDemeOne x
    · rw [ite_eq_left hp] at hin
      exact Finset.notMem_erase p.val (inDemeOne x) (hin ▸ hp)
    · rw [ite_eq_right hp] at hin
      exact hp (hin.symm ▸ Finset.mem_insert_self p.val (inDemeOne x))
  refine ⟨hne, ?_⟩
  rw [Q_of_ne m ρ hm.le hρ hne, eventRate]
  have hle : (if migrate x p = y then m else 0) ≤ migrationRate m x y :=
    Finset.single_le_sum
      (f := fun q : ↥(material x) => if migrate x q = y then m else 0)
      (fun q _ => by
        split_ifs
        · exact hm.le
        · exact le_rfl)
      (mem_univ p)
  rw [ite_eq_left (rfl : migrate x p = y)] at hle
  linarith [coalescenceRate_nonneg x y, splitRate_nonneg hρ x y]

/-- Source: hobolth_siri_jegousse_bladt2018, sec. 2.4, p. 11; notohara1990, sec. 3, Lemma 5. -/
theorem reaches_terminal (n : ℕ) {m ρ : ℝ} (hm : 0 < m) (hρ : 0 ≤ ρ) :
    (chain n m ρ hm.le hρ).jumpChain.Reaches (terminal n) := by
  apply RateChain.reaches_of_reflTransGen
  intro x
  induction hcard : (material x).card using Nat.strong_induction_on generalizing x with
  | h k ih =>
    by_cases h0 : material x = ∅
    · exact ⟨x, mem_singleton.mpr (eq_empty_of_material_eq_empty h0), Relation.ReflTransGen.refl⟩
    · have hlarge : 1 < (material x).card := by
        have hpos : 0 < (material x).card := card_pos.mpr (nonempty_iff_ne_empty.mpr h0)
        have hne := material_card_ne_one x
        omega
      obtain ⟨p, q, hp, hq, hpq⟩ := one_lt_card_iff.mp hlarge
      by_cases hd : (p ∈ inDemeOne x) ↔ (q ∈ inDemeOne x)
      · let y : State n := coal x p q hp hq hpq
        have hlt : (material y).card < (material x).card := coal_card_lt hp hq hpq
        obtain ⟨a, ha, hya⟩ := ih _ (hcard ▸ hlt) y rfl
        exact ⟨a, ha, (Relation.ReflTransGen.single (adj_coal hm.le hρ hp hq hpq hd)).trans hya⟩
      · let x' : State n := migrate x ⟨p, hp⟩
        have hp' : p ∈ material x' := hp
        have hq' : q ∈ material x' := hq
        have hd' : (p ∈ inDemeOne x') ↔ (q ∈ inDemeOne x') := by
          rw [inDemeOne_migrate]
          by_cases hpin : p ∈ inDemeOne x
          · rw [ite_eq_left hpin]
            have hqin : q ∉ inDemeOne x := fun hq0 => hd (iff_of_true hpin hq0)
            exact iff_of_false (Finset.notMem_erase p _)
              (fun hmem => hqin (Finset.mem_of_mem_erase hmem))
          · rw [ite_eq_right hpin]
            have hqin : q ∈ inDemeOne x := by
              by_contra hq0
              exact hd (iff_of_false hpin hq0)
            exact iff_of_true (Finset.mem_insert_self p _) (Finset.mem_insert_of_mem hqin)
        let y : State n := coal x' p q hp' hq' hpq
        have hlt : (material y).card < (material x).card := coal_card_lt hp' hq' hpq
        obtain ⟨a, ha, hya⟩ := ih _ (hcard ▸ hlt) y rfl
        exact ⟨a, ha, (Relation.ReflTransGen.single (adj_migrate hm hρ ⟨p, hp⟩)).trans
          ((Relation.ReflTransGen.single (adj_coal hm.le hρ hp' hq' hpq hd')).trans hya)⟩

/-- Source: hobolth_siri_jegousse_bladt2018, sec. 2.4, p. 11. -/
theorem rate_pos_of_not_terminal (n : ℕ) {m ρ : ℝ} (hm : 0 < m) (hρ : 0 ≤ ρ)
    {x : State n} (hx : x ∉ terminal n) :
    0 < (chain n m ρ hm.le hρ).rate x := by
  have hmat : material x ≠ ∅ := fun h =>
    hx (mem_singleton.mpr (eq_empty_of_material_eq_empty h))
  obtain ⟨p, hp⟩ := Finset.nonempty_iff_ne_empty.mpr hmat
  exact RateChain.rate_pos_of_adj (adj_migrate hm hρ ⟨p, hp⟩)

/-- Source: hobolth_siri_jegousse_bladt2018, sec. 2.4, Thm. 2.5, p. 11. -/
theorem isUnit_neg_transientGenerator (n : ℕ) {m ρ : ℝ} (hm : 0 < m) (hρ : 0 ≤ ρ) :
    IsUnit (-(chain n m ρ hm.le hρ).transientGenerator (terminal n)) :=
  RateChain.isUnit_neg_transientGenerator
    (terminal_isAbsorbingSet n m ρ hm.le hρ)
    (reaches_terminal n hm hρ)
    (fun _ hx => (rate_pos_of_not_terminal n hm hρ hx).ne')

def sampleStartTr {n : ℕ} (hn : 2 ≤ n) (d : Fin n → Fin 2) : Tr (terminal n) := by
  refine ⟨sampleStart hn d, ?_⟩
  intro h
  have hmat : material (sampleStart hn d) = ∅ :=
    congrArg material (mem_singleton.mp h)
  let i : Fin n := ⟨0, by omega⟩
  have hi : ({i}, {i}) ∈ x0 n := mem_x0.mpr ⟨i, rfl⟩
  change x0 n = ∅ at hmat
  rw [hmat] at hi
  exact Finset.notMem_empty _ hi

private theorem potential_nonneg {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S]
    [DiscreteMeasurableSpace S] {R : RateChain S} {A : Finset S}
    (ha : R.jumpChain.IsAbsorbingSet A) (hr : R.jumpChain.Reaches A)
    {v : Tr A → ℝ} (hv : ∀ x, 0 ≤ v x) (x : Tr A) :
    0 ≤ (occ R A *ᵥ v) x := by
  let r (s : S) : ℝ := if h : s ∈ A then 0 else v ⟨s, h⟩
  have hn : ∀ s, 0 ≤ r s := by
    intro s
    dsimp [r]
    split_ifs
    · exact le_rfl
    · exact hv _
  have he : rew A r = v := by
    funext z
    simp [rew, r, z.2]
  rw [← he, ← momentVec_one]
  exact momentVec_nonneg ha hr hn 1 x

private theorem mixture_row {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S]
    [DiscreteMeasurableSpace S] {R : RateChain S} {A : Finset S} (α : Tr A → ℝ≥0)
    (f : ((ℕ → S) × (ℕ → ℝ)) → ℝ≥0∞) {v : Tr A → ℝ} (hv : ∀ x, 0 ≤ v x)
    (rows : ∀ x : Tr A, ∫⁻ p, f p ∂(R.jumpHoldLaw x.1) = ENNReal.ofReal (v x)) :
    ∫⁻ p, f p ∂TwoLocusKingmanRewardMoments.initialMixture R A α =
      ENNReal.ofReal ((fun x => (α x : ℝ)) ⬝ᵥ v) := by
  rw [TwoLocusKingmanRewardMoments.initialMixture, lintegral_sum_measure, tsum_fintype]
  simp_rw [lintegral_smul_measure, rows, smul_eq_mul]
  unfold dotProduct
  rw [ENNReal.ofReal_sum_of_nonneg (s := univ) (f := fun i => (α i : ℝ) * v i)
    (fun i _ => mul_nonneg (α i).2 (hv i))]
  refine Finset.sum_congr rfl fun i _ => ?_
  simpa only [ENNReal.ofReal_coe_nnreal] using
    (ENNReal.ofReal_mul (p := (α i : ℝ)) (q := v i) (α i).2).symm

/-- Height reward selector for the structured two-locus ARG. -/
inductive HeightKind | locusA | locusB | whole
  deriving DecidableEq

/-- Length reward selector for the structured two-locus ARG. -/
inductive LengthKind | locusA | locusB | whole
  deriving DecidableEq

def heightReward {n : ℕ} (k : HeightKind) (x : State n) : ℝ :=
  match k with
  | .locusA => if na (material x) = 0 then 0 else 1
  | .locusB => if nb (material x) = 0 then 0 else 1
  | .whole => if (material x).card = 0 then 0 else 1

def lengthReward {n : ℕ} (k : LengthKind) (x : State n) : ℝ :=
  match k with
  | .locusA => na (material x)
  | .locusB => nb (material x)
  | .whole => (material x).card

theorem heightReward_nonneg {n : ℕ} (k : HeightKind) (x : State n) :
    0 ≤ heightReward k x := by
  cases k <;> simp only [heightReward] <;> split_ifs <;> norm_num

theorem lengthReward_nonneg {n : ℕ} (k : LengthKind) (x : State n) :
    0 ≤ lengthReward k x := by
  cases k <;> simp only [lengthReward] <;> positivity

theorem wholeHeight_eq_timeBefore {n : ℕ} {m ρ : ℝ} (hm : 0 ≤ m) (hρ : 0 ≤ ρ)
    (p : (ℕ → State n) × (ℕ → ℝ)) :
    (chain n m ρ hm hρ).costBefore (terminal n) (heightReward .whole) p =
      (chain n m ρ hm hρ).timeBefore (terminal n) p := by
  unfold RateChain.timeBefore RateChain.costBefore
  refine tsum_congr fun k => ?_
  by_cases hk : p.1 k ∈ terminal n
  · simp [hk]
  · have hn : (material (p.1 k)).card ≠ 0 := by
      intro he
      exact hk (mem_singleton.mpr (eq_empty_of_material_eq_empty (card_eq_zero.mp he)))
    simp [hk, heightReward, hn]

/-- Source: hobolth_siri_jegousse_bladt2018, sec. 2.4, Thm. 2.5, eqs. (8)–(9), p. 11. -/
theorem height_expectedCost_unique {n : ℕ} {m ρ : ℝ} (hm : 0 < m) (hρ : 0 ≤ ρ)
    (k : HeightKind) :
    let R := chain n m ρ hm.le hρ
    let A := terminal n
    ∃! u : State n → ℝ, u (StructuredLinkedARG.empty n) = 0 ∧
      (∀ x, x ∉ A → ∑ y, R.Q x y * u y = -heightReward k x) ∧
      (fun x : Tr A => u x.1) = (-R.transientGenerator A)⁻¹ *ᵥ rew A (heightReward k) := by
  let R := chain n m ρ hm.le hρ
  let A := terminal n
  have ha := terminal_isAbsorbingSet n m ρ hm.le hρ
  have hr := reaches_terminal n hm hρ
  have hpos : ∀ x, x ∉ A → R.rate x ≠ 0 := fun _ hx => (rate_pos_of_not_terminal n hm hρ hx).ne'
  refine ⟨R.expectedCost A (heightReward k), ⟨?_, ?_, ?_⟩, ?_⟩
  · exact R.expectedCost_of_mem ha (mem_singleton_self _) _
  · intro x hx
    exact R.expectedCost_generator ha hr _ hx (hpos x hx)
  · exact R.expectedCost_eq_inverse_transientGenerator ha hr hpos (heightReward k)
  · rintro u ⟨hu0, hgen, -⟩
    exact R.eq_expectedCost_of_generator ha hr hpos
      (fun a ha' => (mem_singleton.mp ha') ▸ hu0) hgen

/-- Source: hobolth_siri_jegousse_bladt2018, sec. 2.4, Thm. 2.5, eqs. (8)–(9), p. 11. -/
theorem height_first_moment {n : ℕ} {m ρ : ℝ} (hm : 0 < m) (hρ : 0 ≤ ρ)
    (k : HeightKind) (x : Tr (terminal n)) :
    let R := chain n m ρ hm.le hρ
    let A := terminal n
    ∫⁻ p, R.costBefore A (heightReward k) p ∂(R.jumpHoldLaw x.1) =
      ENNReal.ofReal ((occ R A *ᵥ rew A (heightReward k)) x) :=
  phaseType_first_moment (terminal_isAbsorbingSet n m ρ hm.le hρ)
    (reaches_terminal n hm hρ) (heightReward_nonneg k) x

/-- Source: hobolth_siri_jegousse_bladt2018, sec. 2.4, Thm. 2.5, eqs. (8)–(9), p. 11. -/
theorem height_second_moment {n : ℕ} {m ρ : ℝ} (hm : 0 < m) (hρ : 0 ≤ ρ)
    (k : HeightKind) (x : Tr (terminal n)) :
    let R := chain n m ρ hm.le hρ
    let A := terminal n
    let U := occ R A
    let v := rew A (heightReward k)
    ∫⁻ p, R.costBefore A (heightReward k) p ^ 2 ∂(R.jumpHoldLaw x.1) =
      ENNReal.ofReal (2 * (U *ᵥ (diagonal v *ᵥ (U *ᵥ v))) x) :=
  phaseType_second_moment (terminal_isAbsorbingSet n m ρ hm.le hρ)
    (reaches_terminal n hm hρ) (heightReward_nonneg k) x

/-- Source: hobolth_siri_jegousse_bladt2018, sec. 2.4, Thm. 2.5, eqs. (8)–(9), p. 11. -/
theorem height_cross_moment {n : ℕ} {m ρ : ℝ} (hm : 0 < m) (hρ : 0 ≤ ρ)
    (i j : HeightKind) (x : Tr (terminal n)) :
    let R := chain n m ρ hm.le hρ
    let A := terminal n
    let U := occ R A
    let v := rew A (heightReward i)
    let w := rew A (heightReward j)
    ∫⁻ p, R.costBefore A (heightReward i) p * R.costBefore A (heightReward j) p
        ∂(R.jumpHoldLaw x.1) =
      ENNReal.ofReal ((U *ᵥ (diagonal v *ᵥ (U *ᵥ w))) x +
        (U *ᵥ (diagonal w *ᵥ (U *ᵥ v))) x) :=
  phaseType_cross_moment (terminal_isAbsorbingSet n m ρ hm.le hρ)
    (reaches_terminal n hm hρ) (heightReward_nonneg i) (heightReward_nonneg j) x

/-- Source: hobolth_siri_jegousse_bladt2018, sec. 2.4, Thm. 2.5, eqs. (8)–(9), p. 11. -/
theorem mixed_height_moments {n : ℕ} {m ρ : ℝ} (hm : 0 < m) (hρ : 0 ≤ ρ)
    (α : Tr (terminal n) → ℝ≥0) (hα : ∑ x, α x = 1) (i j : HeightKind) :
    let R := chain n m ρ hm.le hρ
    let A := terminal n
    let U := occ R A
    let v := rew A (heightReward i)
    let w := rew A (heightReward j)
    let a := fun x => (α x : ℝ)
    let law := TwoLocusKingmanRewardMoments.initialMixture R A α
    IsProbabilityMeasure law ∧
    (∫⁻ p, R.costBefore A (heightReward i) p ∂law) = ENNReal.ofReal (a ⬝ᵥ (U *ᵥ v)) ∧
    (∫⁻ p, R.costBefore A (heightReward i) p * R.costBefore A (heightReward j) p ∂law) =
      ENNReal.ofReal (a ⬝ᵥ (U *ᵥ (diagonal v *ᵥ (U *ᵥ w))) +
                      a ⬝ᵥ (U *ᵥ (diagonal w *ᵥ (U *ᵥ v)))) := by
  let R := chain n m ρ hm.le hρ
  let A := terminal n
  let U := occ R A
  let v := rew A (heightReward i)
  let w := rew A (heightReward j)
  have ha := terminal_isAbsorbingSet n m ρ hm.le hρ
  have hr := reaches_terminal n hm hρ
  have hi : ∀ x : Tr A, 0 ≤ v x := fun x => heightReward_nonneg i x.1
  have hj : ∀ x : Tr A, 0 ≤ w x := fun x => heightReward_nonneg j x.1
  have pos : ∀ (u₁ u₂ : Tr A → ℝ), (∀ x, 0 ≤ u₁ x) → (∀ x, 0 ≤ u₂ x) → ∀ x : Tr A,
      0 ≤ (U *ᵥ (diagonal u₁ *ᵥ (U *ᵥ u₂))) x := fun u₁ u₂ hu₁ hu₂ x =>
    potential_nonneg ha hr (fun z => by
      rw [Matrix.mulVec_diagonal]
      exact mul_nonneg (hu₁ z) (potential_nonneg ha hr hu₂ z)) x
  refine ⟨TwoLocusKingmanRewardMoments.initialMixture_probability R A α hα, ?_, ?_⟩
  · exact mixture_row α _ (potential_nonneg ha hr hi) fun x => height_first_moment hm hρ i x
  · let p := U *ᵥ (diagonal v *ᵥ (U *ᵥ w))
    let q := U *ᵥ (diagonal w *ᵥ (U *ᵥ v))
    have hx : ∀ x, 0 ≤ (p + q) x := fun x => add_nonneg (pos v w hi hj x) (pos w v hj hi x)
    simpa only [dotProduct_add] using
      mixture_row α _ hx fun x => height_cross_moment hm hρ i j x

/-- Source: hobolth_siri_jegousse_bladt2018, sec. 2.4, Thm. 2.5, eqs. (8)–(9), p. 11. -/
theorem sampleStart_height_moments {n : ℕ} (hn : 2 ≤ n) (d : Fin n → Fin 2)
    {m ρ : ℝ} (hm : 0 < m) (hρ : 0 ≤ ρ) (i j : HeightKind) :
    let R := chain n m ρ hm.le hρ
    let A := terminal n
    let U := occ R A
    let x := sampleStartTr hn d
    let v := rew A (heightReward i)
    let w := rew A (heightReward j)
    (∫⁻ p, R.costBefore A (heightReward i) p ∂(R.jumpHoldLaw x.1)) =
      ENNReal.ofReal ((U *ᵥ v) x) ∧
    (∫⁻ p, R.costBefore A (heightReward i) p * R.costBefore A (heightReward j) p
        ∂(R.jumpHoldLaw x.1)) =
      ENNReal.ofReal ((U *ᵥ (diagonal v *ᵥ (U *ᵥ w))) x +
        (U *ᵥ (diagonal w *ᵥ (U *ᵥ v))) x) :=
  ⟨height_first_moment hm hρ i (sampleStartTr hn d),
    height_cross_moment hm hρ i j (sampleStartTr hn d)⟩

/-- Source: hobolth_siri_jegousse_bladt2018, sec. 2.4, Thm. 2.5, eqs. (8)–(9), p. 11. -/
theorem length_expectedCost_unique {n : ℕ} {m ρ : ℝ} (hm : 0 < m) (hρ : 0 ≤ ρ)
    (k : LengthKind) :
    let R := chain n m ρ hm.le hρ
    let A := terminal n
    ∃! u : State n → ℝ, u (StructuredLinkedARG.empty n) = 0 ∧
      (∀ x, x ∉ A → ∑ y, R.Q x y * u y = -lengthReward k x) ∧
      (fun x : Tr A => u x.1) = (-R.transientGenerator A)⁻¹ *ᵥ rew A (lengthReward k) := by
  let R := chain n m ρ hm.le hρ
  let A := terminal n
  have ha := terminal_isAbsorbingSet n m ρ hm.le hρ
  have hr := reaches_terminal n hm hρ
  have hpos : ∀ x, x ∉ A → R.rate x ≠ 0 := fun _ hx => (rate_pos_of_not_terminal n hm hρ hx).ne'
  refine ⟨R.expectedCost A (lengthReward k), ⟨?_, ?_, ?_⟩, ?_⟩
  · exact R.expectedCost_of_mem ha (mem_singleton_self _) _
  · intro x hx
    exact R.expectedCost_generator ha hr _ hx (hpos x hx)
  · exact R.expectedCost_eq_inverse_transientGenerator ha hr hpos (lengthReward k)
  · rintro u ⟨hu0, hgen, -⟩
    exact R.eq_expectedCost_of_generator ha hr hpos
      (fun a ha' => (mem_singleton.mp ha') ▸ hu0) hgen

/-- Source: hobolth_siri_jegousse_bladt2018, sec. 2.4, Thm. 2.5, eqs. (8)–(9), p. 11. -/
theorem length_first_moment {n : ℕ} {m ρ : ℝ} (hm : 0 < m) (hρ : 0 ≤ ρ)
    (k : LengthKind) (x : Tr (terminal n)) :
    let R := chain n m ρ hm.le hρ
    let A := terminal n
    ∫⁻ p, R.costBefore A (lengthReward k) p ∂(R.jumpHoldLaw x.1) =
      ENNReal.ofReal ((occ R A *ᵥ rew A (lengthReward k)) x) :=
  phaseType_first_moment (terminal_isAbsorbingSet n m ρ hm.le hρ)
    (reaches_terminal n hm hρ) (lengthReward_nonneg k) x

/-- Source: hobolth_siri_jegousse_bladt2018, sec. 2.4, Thm. 2.5, eqs. (8)–(9), p. 11. -/
theorem length_second_moment {n : ℕ} {m ρ : ℝ} (hm : 0 < m) (hρ : 0 ≤ ρ)
    (k : LengthKind) (x : Tr (terminal n)) :
    let R := chain n m ρ hm.le hρ
    let A := terminal n
    let U := occ R A
    let v := rew A (lengthReward k)
    ∫⁻ p, R.costBefore A (lengthReward k) p ^ 2 ∂(R.jumpHoldLaw x.1) =
      ENNReal.ofReal (2 * (U *ᵥ (diagonal v *ᵥ (U *ᵥ v))) x) :=
  phaseType_second_moment (terminal_isAbsorbingSet n m ρ hm.le hρ)
    (reaches_terminal n hm hρ) (lengthReward_nonneg k) x

/-- Source: hobolth_siri_jegousse_bladt2018, sec. 2.4, Thm. 2.5, eqs. (8)–(9), p. 11. -/
theorem length_cross_moment {n : ℕ} {m ρ : ℝ} (hm : 0 < m) (hρ : 0 ≤ ρ)
    (i j : LengthKind) (x : Tr (terminal n)) :
    let R := chain n m ρ hm.le hρ
    let A := terminal n
    let U := occ R A
    let v := rew A (lengthReward i)
    let w := rew A (lengthReward j)
    ∫⁻ p, R.costBefore A (lengthReward i) p * R.costBefore A (lengthReward j) p
        ∂(R.jumpHoldLaw x.1) =
      ENNReal.ofReal ((U *ᵥ (diagonal v *ᵥ (U *ᵥ w))) x +
        (U *ᵥ (diagonal w *ᵥ (U *ᵥ v))) x) :=
  phaseType_cross_moment (terminal_isAbsorbingSet n m ρ hm.le hρ)
    (reaches_terminal n hm hρ) (lengthReward_nonneg i) (lengthReward_nonneg j) x

/-- Source: hobolth_siri_jegousse_bladt2018, sec. 2.4, Thm. 2.5, eqs. (8)–(9), p. 11. -/
theorem height_length_cross_moment {n : ℕ} {m ρ : ℝ} (hm : 0 < m) (hρ : 0 ≤ ρ)
    (i : HeightKind) (j : LengthKind) (x : Tr (terminal n)) :
    let R := chain n m ρ hm.le hρ
    let A := terminal n
    let U := occ R A
    let v := rew A (heightReward i)
    let w := rew A (lengthReward j)
    ∫⁻ p, R.costBefore A (heightReward i) p * R.costBefore A (lengthReward j) p
        ∂(R.jumpHoldLaw x.1) =
      ENNReal.ofReal ((U *ᵥ (diagonal v *ᵥ (U *ᵥ w))) x +
        (U *ᵥ (diagonal w *ᵥ (U *ᵥ v))) x) :=
  phaseType_cross_moment (terminal_isAbsorbingSet n m ρ hm.le hρ)
    (reaches_terminal n hm hρ) (heightReward_nonneg i) (lengthReward_nonneg j) x

/-- Source: hobolth_siri_jegousse_bladt2018, sec. 2.4, Thm. 2.5, eqs. (8)–(9), p. 11. -/
theorem mixed_length_moments {n : ℕ} {m ρ : ℝ} (hm : 0 < m) (hρ : 0 ≤ ρ)
    (α : Tr (terminal n) → ℝ≥0) (hα : ∑ x, α x = 1) (i j : LengthKind) :
    let R := chain n m ρ hm.le hρ
    let A := terminal n
    let U := occ R A
    let v := rew A (lengthReward i)
    let w := rew A (lengthReward j)
    let a := fun x => (α x : ℝ)
    let law := TwoLocusKingmanRewardMoments.initialMixture R A α
    IsProbabilityMeasure law ∧
    (∫⁻ p, R.costBefore A (lengthReward i) p ∂law) = ENNReal.ofReal (a ⬝ᵥ (U *ᵥ v)) ∧
    (∫⁻ p, R.costBefore A (lengthReward i) p * R.costBefore A (lengthReward j) p ∂law) =
      ENNReal.ofReal (a ⬝ᵥ (U *ᵥ (diagonal v *ᵥ (U *ᵥ w))) +
                      a ⬝ᵥ (U *ᵥ (diagonal w *ᵥ (U *ᵥ v)))) := by
  let R := chain n m ρ hm.le hρ
  let A := terminal n
  let U := occ R A
  let v := rew A (lengthReward i)
  let w := rew A (lengthReward j)
  have ha := terminal_isAbsorbingSet n m ρ hm.le hρ
  have hr := reaches_terminal n hm hρ
  have hi : ∀ x : Tr A, 0 ≤ v x := fun x => lengthReward_nonneg i x.1
  have hj : ∀ x : Tr A, 0 ≤ w x := fun x => lengthReward_nonneg j x.1
  have pos : ∀ (u₁ u₂ : Tr A → ℝ), (∀ x, 0 ≤ u₁ x) → (∀ x, 0 ≤ u₂ x) → ∀ x : Tr A,
      0 ≤ (U *ᵥ (diagonal u₁ *ᵥ (U *ᵥ u₂))) x := fun u₁ u₂ hu₁ hu₂ x =>
    potential_nonneg ha hr (fun z => by
      rw [Matrix.mulVec_diagonal]
      exact mul_nonneg (hu₁ z) (potential_nonneg ha hr hu₂ z)) x
  refine ⟨TwoLocusKingmanRewardMoments.initialMixture_probability R A α hα, ?_, ?_⟩
  · exact mixture_row α _ (potential_nonneg ha hr hi) fun x => length_first_moment hm hρ i x
  · let p := U *ᵥ (diagonal v *ᵥ (U *ᵥ w))
    let q := U *ᵥ (diagonal w *ᵥ (U *ᵥ v))
    have hx : ∀ x, 0 ≤ (p + q) x := fun x => add_nonneg (pos v w hi hj x) (pos w v hj hi x)
    simpa only [dotProduct_add] using
      mixture_row α _ hx fun x => length_cross_moment hm hρ i j x

/-- Source: hobolth_siri_jegousse_bladt2018, sec. 2.4, Thm. 2.5, eqs. (8)–(9), p. 11. -/
theorem sampleStart_length_moments {n : ℕ} (hn : 2 ≤ n) (d : Fin n → Fin 2)
    {m ρ : ℝ} (hm : 0 < m) (hρ : 0 ≤ ρ) (i j : LengthKind) :
    let R := chain n m ρ hm.le hρ
    let A := terminal n
    let U := occ R A
    let x := sampleStartTr hn d
    let v := rew A (lengthReward i)
    let w := rew A (lengthReward j)
    (∫⁻ p, R.costBefore A (lengthReward i) p ∂(R.jumpHoldLaw x.1)) =
      ENNReal.ofReal ((U *ᵥ v) x) ∧
    (∫⁻ p, R.costBefore A (lengthReward i) p * R.costBefore A (lengthReward j) p
        ∂(R.jumpHoldLaw x.1)) =
      ENNReal.ofReal ((U *ᵥ (diagonal v *ᵥ (U *ᵥ w))) x +
        (U *ᵥ (diagonal w *ᵥ (U *ᵥ v))) x) :=
  ⟨length_first_moment hm hρ i (sampleStartTr hn d),
    length_cross_moment hm hρ i j (sampleStartTr hn d)⟩

/-! ### Exact rational quotient chains for two-deme two-locus ARG examples -/

def sparseRate {S : Type*} [DecidableEq S] (edges : S → List (S × ℝ)) (x y : S) : ℝ :=
  ((edges x).map fun e => if e.1 = y then e.2 else 0).sum

theorem sparseRate_nonneg {S : Type*} [DecidableEq S] (edges : S → List (S × ℝ))
    (hnn : ∀ x, ∀ e ∈ edges x, 0 ≤ e.2) (x y : S) : 0 ≤ sparseRate edges x y := by
  apply List.sum_nonneg
  intro r hr
  rcases List.mem_map.mp hr with ⟨e, he, rfl⟩
  split_ifs
  · exact hnn x e he
  · exact le_rfl

def sparseChain {S : Type*} [Fintype S] [DecidableEq S]
    (edges : S → List (S × ℝ)) (hnn : ∀ x, ∀ e ∈ edges x, 0 ≤ e.2) : RateChain S where
  Q x y := sparseRate edges x y - if y = x then ∑ z, sparseRate edges x z else 0
  off_diag_nonneg x y h := by
    rw [ite_eq_right h.symm, sub_zero]
    exact sparseRate_nonneg edges hnn x y
  row_sum x := by simp [Finset.sum_sub_distrib, Finset.sum_ite_eq']

private theorem list_sum_map_mul {α : Type*} (l : List α) (f : α → ℝ) (c : ℝ) :
    (l.map f).sum * c = (l.map fun e => f e * c).sum := by
  induction l with
  | nil => simp
  | cons hd tl ih => simp only [List.map_cons, List.sum_cons, add_mul, ih]

private theorem list_sum_finset_sum {S : Type*} [Fintype S]
    (l : List (S × ℝ)) (g : S × ℝ → S → ℝ) :
    ∑ y : S, (l.map fun e => g e y).sum = (l.map fun e => ∑ y : S, g e y).sum := by
  induction l with
  | nil => simp
  | cons hd tl ih => simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]

private theorem list_le_sum_of_mem {l : List ℝ} (hnn : ∀ v ∈ l, 0 ≤ v) {a : ℝ} (ha : a ∈ l) :
    a ≤ l.sum := by
  induction l with
  | nil => cases ha
  | cons hd tl ih =>
    simp only [List.sum_cons]
    have hhd : 0 ≤ hd := hnn hd (List.mem_cons_self ..)
    have htl : 0 ≤ tl.sum := List.sum_nonneg fun v hv => hnn v (List.mem_cons_of_mem _ hv)
    rcases List.mem_cons.mp ha with rfl | hmem
    · linarith
    · have := ih (fun v hv => hnn v (List.mem_cons_of_mem _ hv)) hmem
      linarith

private theorem sparseChain_generator_apply {S : Type*} [Fintype S] [DecidableEq S]
    (edges : S → List (S × ℝ)) (hnn : ∀ x, ∀ e ∈ edges x, 0 ≤ e.2)
    (x : S) (u : S → ℝ) :
    ∑ y : S, (sparseChain edges hnn).Q x y * u y =
      ((edges x).map fun e => e.2 * (u e.1 - u x)).sum := by
  have h1 : ∀ y : S, (sparseChain edges hnn).Q x y * u y =
      sparseRate edges x y * u y -
        (if y = x then (∑ z, sparseRate edges x z) * u x else 0) := by
    intro y
    change (sparseRate edges x y - if y = x then ∑ z, sparseRate edges x z else 0) * u y = _
    by_cases h : y = x
    · subst h
      simp [sub_mul]
    · simp [h]
  simp_rw [h1]
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq', ite_eq_left (mem_univ x),
    Finset.sum_mul, ← Finset.sum_sub_distrib]
  have h2 : ∀ y : S, sparseRate edges x y * u y - sparseRate edges x y * u x =
      ((edges x).map fun e => if e.1 = y then e.2 * (u y - u x) else 0).sum := by
    intro y
    rw [← mul_sub, sparseRate, list_sum_map_mul]
    congr 1
    refine List.map_congr_left fun e _ => ?_
    split_ifs <;> ring
  simp_rw [h2]
  rw [list_sum_finset_sum]
  congr 1
  refine List.map_congr_left fun e _ => ?_
  rw [Finset.sum_ite_eq, ite_eq_left (mem_univ e.1)]

private theorem sparseChain_adj {S : Type*} [Fintype S] [DecidableEq S]
    (edges : S → List (S × ℝ)) (hnn : ∀ x, ∀ e ∈ edges x, 0 ≤ e.2)
    {x y : S} (hne : x ≠ y) {r : ℝ} (hr : 0 < r) (hmem : (y, r) ∈ edges x) :
    (sparseChain edges hnn).Adj x y := by
  refine ⟨hne, ?_⟩
  change 0 < sparseRate edges x y - if y = x then ∑ z, sparseRate edges x z else 0
  rw [ite_eq_right hne.symm, sub_zero, sparseRate]
  have hin : r ∈ (edges x).map (fun e => if e.1 = y then e.2 else 0) :=
    List.mem_map.mpr ⟨(y, r), hmem, by simp⟩
  have hle := list_le_sum_of_mem (fun v hv => by
    rcases List.mem_map.mp hv with ⟨e, he, rfl⟩
    split_ifs
    · exact hnn x e he
    · exact le_rfl) hin
  exact lt_of_lt_of_le hr hle

private theorem sparseChain_none_absorbing {α : Type*} [Fintype α] [DecidableEq α]
    (edges : Option α → List (Option α × ℝ)) (hnn : ∀ x, ∀ e ∈ edges x, 0 ≤ e.2)
    (hnone : edges none = []) :
    (sparseChain edges hnn).jumpChain.IsAbsorbingSet {none} := by
  apply RateChain.jumpChain_isAbsorbingSet
  intro x hx
  have hx0 : x = none := mem_singleton.mp hx
  subst x
  have hz : ∀ y, sparseRate edges none y = 0 := fun y => by simp [sparseRate, hnone]
  simp [RateChain.rate, sparseChain, hz]

/-- Canonical 15-state two-deme two-locus ARG quotient at `n = 2`, `m = 1`, `ρ = 1`. -/
def quotient15Edges : Option (Fin 15) → List (Option (Fin 15) × ℝ)
  | none => []
  | some i =>
    match i.val with
    | 0 => [(none, 1), (some 1, 2)]
    | 1 => [(some 0, 2)]
    | 2 => [(none, 1), (some 3, 2)]
    | 3 => [(some 2, 2)]
    | 4 => [(none, 1), (some 5, 2), (some 6, 1)]
    | 5 => [(some 4, 2), (some 7, 1)]
    | 6 => [(some 0, 1), (some 2, 1), (some 4, 1), (some 7, 1), (some 8, 1),
            (some 9, 1), (some 10, 1 / 2)]
    | 7 => [(some 5, 1), (some 6, 1), (some 8, 1), (some 9, 1), (some 14, 1 / 2)]
    | 8 => [(some 1, 1), (some 6, 1), (some 7, 1), (some 9, 1), (some 11, 1 / 2)]
    | 9 => [(some 3, 1), (some 6, 1), (some 7, 1), (some 8, 1), (some 13, 1 / 2)]
    | 10 => [(some 0, 1), (some 2, 1), (some 6, 4), (some 11, 2), (some 13, 2)]
    | 11 => [(some 1, 1), (some 8, 2), (some 10, 1), (some 12, 1), (some 14, 2)]
    | 12 => [(some 0, 1), (some 2, 1), (some 11, 2), (some 13, 2)]
    | 13 => [(some 3, 1), (some 9, 2), (some 10, 1), (some 12, 1), (some 14, 2)]
    | _ => [(some 7, 2), (some 11, 2), (some 13, 2)]

theorem quotient15Edges_nonneg (x : Option (Fin 15)) :
    ∀ e ∈ quotient15Edges x, 0 ≤ e.2 := by
  cases x with
  | none => intro e he; cases he
  | some i =>
    fin_cases i <;>
      simp only [quotient15Edges, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq] <;> norm_num

def quotient15Chain : RateChain (Option (Fin 15)) :=
  sparseChain quotient15Edges quotient15Edges_nonneg

theorem quotient15_absorbing :
    quotient15Chain.jumpChain.IsAbsorbingSet {none} :=
  sparseChain_none_absorbing quotient15Edges quotient15Edges_nonneg rfl

private theorem quotient15_path_none (x : Option (Fin 15)) :
    Relation.ReflTransGen quotient15Chain.Adj x none := by
  have step : ∀ (a b : Option (Fin 15)) (r : ℝ),
      a ≠ b → 0 < r → (b, r) ∈ quotient15Edges a → quotient15Chain.Adj a b :=
    fun _ _ _ hne hr hm => sparseChain_adj quotient15Edges quotient15Edges_nonneg hne hr hm
  have h0 : Relation.ReflTransGen quotient15Chain.Adj (some 0) none :=
    .single (step _ _ 1 (by decide) (by norm_num) (by simp [quotient15Edges]))
  have h1 : Relation.ReflTransGen quotient15Chain.Adj (some 1) none :=
    .head (step _ _ 2 (by decide) (by norm_num) (by simp [quotient15Edges])) h0
  have h2 : Relation.ReflTransGen quotient15Chain.Adj (some 2) none :=
    .single (step _ _ 1 (by decide) (by norm_num) (by simp [quotient15Edges]))
  have h3 : Relation.ReflTransGen quotient15Chain.Adj (some 3) none :=
    .head (step _ _ 2 (by decide) (by norm_num) (by simp [quotient15Edges])) h2
  have h4 : Relation.ReflTransGen quotient15Chain.Adj (some 4) none :=
    .single (step _ _ 1 (by decide) (by norm_num) (by simp [quotient15Edges]))
  have h5 : Relation.ReflTransGen quotient15Chain.Adj (some 5) none :=
    .head (step _ _ 2 (by decide) (by norm_num) (by simp [quotient15Edges])) h4
  have h7 : Relation.ReflTransGen quotient15Chain.Adj (some 7) none :=
    .head (step _ _ 1 (by decide) (by norm_num) (by simp [quotient15Edges])) h5
  cases x with
  | none => exact .refl
  | some i =>
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5
    · exact .head (step _ _ 1 (by decide) (by norm_num) (by simp [quotient15Edges])) h0
    · exact h7
    · exact .head (step _ _ 1 (by decide) (by norm_num) (by simp [quotient15Edges])) h1
    · exact .head (step _ _ 1 (by decide) (by norm_num) (by simp [quotient15Edges])) h3
    · exact .head (step _ _ 1 (by decide) (by norm_num) (by simp [quotient15Edges])) h0
    · exact .head (step _ _ 1 (by decide) (by norm_num) (by simp [quotient15Edges])) h1
    · exact .head (step _ _ 1 (by decide) (by norm_num) (by simp [quotient15Edges])) h0
    · exact .head (step _ _ 1 (by decide) (by norm_num) (by simp [quotient15Edges])) h3
    · exact .head (step _ _ 2 (by decide) (by norm_num) (by simp [quotient15Edges])) h7

theorem quotient15_reaches :
    quotient15Chain.jumpChain.Reaches {none} :=
  RateChain.reaches_of_reflTransGen fun x => ⟨none, mem_singleton_self _, quotient15_path_none x⟩

theorem quotient15_rate_pos {x : Option (Fin 15)} (hx : x ∉ ({none} : Finset _)) :
    0 < quotient15Chain.rate x :=
  RateChain.rate_pos_of_reflTransGen_of_ne (quotient15_path_none x)
    (fun h => hx (mem_singleton.mpr h))

def quotient15H1Reward : Option (Fin 15) → ℝ
  | none => 0
  | some i => if i.val < 2 then 0 else 1

def quotient15H2Reward : Option (Fin 15) → ℝ
  | none => 0
  | some i => if i.val = 2 ∨ i.val = 3 then 0 else 1

def quotient15HanyReward : Option (Fin 15) → ℝ
  | none => 0
  | some _ => 1

def quotient15L1Reward : Option (Fin 15) → ℝ
  | none => 0
  | some i => if i.val < 2 then 0 else 2

def quotient15LanyReward : Option (Fin 15) → ℝ
  | none => 0
  | some i => if i.val < 6 then 2 else if i.val < 10 then 3 else 4

def quotient15HanySol : Option (Fin 15) → ℝ
  | none => 0
  | some i =>
    match i.val with
    | 0 => 2
    | 1 => 5 / 2
    | 2 => 2
    | 3 => 5 / 2
    | 4 => 173691 / 67024
    | 5 => 1721439 / 536192
    | 6 => 789521 / 268096
    | 7 => 1849069 / 536192
    | 8 => 442373 / 134048
    | 9 => 442373 / 134048
    | 10 => 853 / 284
    | 11 => 888439 / 268096
    | 12 => 407853 / 134048
    | 13 => 888439 / 268096
    | _ => 1890307 / 536192

def quotient15LanySol : Option (Fin 15) → ℝ
  | none => 0
  | some i =>
    match i.val with
    | 0 => 4
    | 1 => 5
    | 2 => 4
    | 3 => 5
    | 4 => 97875 / 16756
    | 5 => 977755 / 134048
    | 6 => 454197 / 67024
    | 7 => 1099169 / 134048
    | 8 => 258657 / 33512
    | 9 => 258657 / 33512
    | 10 => 507 / 71
    | 11 => 541251 / 67024
    | 12 => 247441 / 33512
    | 13 => 541251 / 67024
    | _ => 1177423 / 134048

def quotient15H1Sol : Option (Fin 15) → ℝ
  | none => 0
  | some i =>
    match i.val with
    | 0 => 0
    | 1 => 0
    | 2 => 2
    | 3 => 5 / 2
    | 4 => 2
    | 5 => 5 / 2
    | 6 => 2
    | 7 => 5 / 2
    | 8 => 2
    | 9 => 5 / 2
    | 10 => 2
    | 11 => 2
    | 12 => 2
    | 13 => 5 / 2
    | _ => 5 / 2

def quotient15H2Sol : Option (Fin 15) → ℝ
  | none => 0
  | some i =>
    match i.val with
    | 0 => 2
    | 1 => 5 / 2
    | 2 => 0
    | 3 => 0
    | 4 => 2
    | 5 => 5 / 2
    | 6 => 2
    | 7 => 5 / 2
    | 8 => 5 / 2
    | 9 => 2
    | 10 => 2
    | 11 => 5 / 2
    | 12 => 2
    | 13 => 2
    | _ => 5 / 2

def quotient15H1H2Sol : Option (Fin 15) → ℝ
  | none => 0
  | some i =>
    match i.val with
    | 0 => 0
    | 1 => 0
    | 2 => 0
    | 3 => 0
    | 4 => 422877 / 67024
    | 5 => 4431285 / 536192
    | 6 => 1262363 / 268096
    | 7 => 3846863 / 536192
    | 8 => 730711 / 134048
    | 9 => 730711 / 134048
    | 10 => 1261 / 284
    | 11 => 1445501 / 268096
    | 12 => 571199 / 134048
    | 13 => 1445501 / 268096
    | _ => 3656449 / 536192

/-- Source: hobolth_siri_jegousse_bladt2018, sec. 2.4, eq. (8), p. 11. -/
theorem quotient15_expected_Hany :
    quotient15Chain.expectedCost {none} quotient15HanyReward = quotient15HanySol := by
  symm
  refine quotient15Chain.eq_expectedCost_of_generator quotient15_absorbing quotient15_reaches
    (fun _ hx => (quotient15_rate_pos hx).ne') (fun a ha => by rw [mem_singleton.mp ha]; rfl) ?_
  intro x hx
  cases x with
  | none => exact (hx (mem_singleton_self _)).elim
  | some i =>
    rw [quotient15Chain, sparseChain_generator_apply]
    fin_cases i <;>
      norm_num [quotient15Edges, quotient15HanySol, quotient15HanyReward, List.map_cons,
        List.map_nil, List.sum_cons, List.sum_nil]

/-- Source: hobolth_siri_jegousse_bladt2018, sec. 2.4, eq. (8), p. 11. -/
theorem quotient15_expected_Hany_starts :
    quotient15Chain.expectedCost {none} quotient15HanyReward (some 4) = 173691 / 67024 ∧
    quotient15Chain.expectedCost {none} quotient15HanyReward (some 5) = 1721439 / 536192 := by
  rw [quotient15_expected_Hany]
  exact ⟨by norm_num [quotient15HanySol], by norm_num [quotient15HanySol]⟩

/-- Source: hobolth_siri_jegousse_bladt2018, sec. 2.4, eq. (8), p. 11. -/
theorem quotient15_expected_H1 :
    quotient15Chain.expectedCost {none} quotient15H1Reward = quotient15H1Sol := by
  symm
  refine quotient15Chain.eq_expectedCost_of_generator quotient15_absorbing quotient15_reaches
    (fun _ hx => (quotient15_rate_pos hx).ne') (fun a ha => by rw [mem_singleton.mp ha]; rfl) ?_
  intro x hx
  cases x with
  | none => exact (hx (mem_singleton_self _)).elim
  | some i =>
    rw [quotient15Chain, sparseChain_generator_apply]
    fin_cases i <;>
      norm_num [quotient15Edges, quotient15H1Sol, quotient15H1Reward, List.map_cons,
        List.map_nil, List.sum_cons, List.sum_nil]

/-- Source: hobolth_siri_jegousse_bladt2018, sec. 2.4, eq. (8), p. 11. -/
theorem quotient15_expected_H1H2 :
    quotient15Chain.expectedCost {none}
      (fun x => quotient15H1Reward x * quotient15H2Sol x +
        quotient15H2Reward x * quotient15H1Sol x) = quotient15H1H2Sol := by
  symm
  refine quotient15Chain.eq_expectedCost_of_generator quotient15_absorbing quotient15_reaches
    (fun _ hx => (quotient15_rate_pos hx).ne') (fun a ha => by rw [mem_singleton.mp ha]; rfl) ?_
  intro x hx
  cases x with
  | none => exact (hx (mem_singleton_self _)).elim
  | some i =>
    rw [quotient15Chain, sparseChain_generator_apply]
    fin_cases i <;>
      norm_num [quotient15Edges, quotient15H1H2Sol, quotient15H1Reward, quotient15H2Reward,
        quotient15H1Sol, quotient15H2Sol, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil]

/-- Source: hobolth_siri_jegousse_bladt2018, sec. 2.4, eq. (9), p. 11. -/
theorem quotient15_expected_H1H2_starts :
    quotient15Chain.expectedCost {none}
      (fun x => quotient15H1Reward x * quotient15H2Sol x +
        quotient15H2Reward x * quotient15H1Sol x) (some 4) = 422877 / 67024 ∧
    quotient15Chain.expectedCost {none}
      (fun x => quotient15H1Reward x * quotient15H2Sol x +
        quotient15H2Reward x * quotient15H1Sol x) (some 5) = 4431285 / 536192 := by
  rw [quotient15_expected_H1H2]
  exact ⟨by norm_num [quotient15H1H2Sol], by norm_num [quotient15H1H2Sol]⟩

/-- Source: hobolth_siri_jegousse_bladt2018, sec. 2.4, eq. (8), p. 11. -/
theorem quotient15_expected_Lany :
    quotient15Chain.expectedCost {none} quotient15LanyReward = quotient15LanySol := by
  symm
  refine quotient15Chain.eq_expectedCost_of_generator quotient15_absorbing quotient15_reaches
    (fun _ hx => (quotient15_rate_pos hx).ne') (fun a ha => by rw [mem_singleton.mp ha]; rfl) ?_
  intro x hx
  cases x with
  | none => exact (hx (mem_singleton_self _)).elim
  | some i =>
    rw [quotient15Chain, sparseChain_generator_apply]
    fin_cases i <;>
      norm_num [quotient15Edges, quotient15LanySol, quotient15LanyReward, List.map_cons,
        List.map_nil, List.sum_cons, List.sum_nil]

/-- Source: hobolth_siri_jegousse_bladt2018, sec. 2.4, eq. (8), p. 11. -/
theorem quotient15_expected_Lany_starts :
    quotient15Chain.expectedCost {none} quotient15LanyReward (some 4) = 97875 / 16756 ∧
    quotient15Chain.expectedCost {none} quotient15LanyReward (some 5) = 977755 / 134048 := by
  rw [quotient15_expected_Lany]
  exact ⟨by norm_num [quotient15LanySol], by norm_num [quotient15LanySol]⟩

/-- Marginal 3-tip two-deme coalescent quotient at `m = 1`: `(3,0), (2,1), (2,0), (1,1)`. -/
def marginal3Edges : Option (Fin 4) → List (Option (Fin 4) × ℝ)
  | none => []
  | some i =>
    match i.val with
    | 0 => [(some 1, 3), (some 2, 3)]
    | 1 => [(some 0, 1), (some 3, 1)]
    | 2 => [(none, 1), (some 3, 2)]
    | _ => [(some 2, 2)]

theorem marginal3Edges_nonneg (x : Option (Fin 4)) :
    ∀ e ∈ marginal3Edges x, 0 ≤ e.2 := by
  cases x with
  | none => intro e he; cases he
  | some i =>
    fin_cases i <;>
      simp only [marginal3Edges, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq] <;> norm_num

def marginal3Chain : RateChain (Option (Fin 4)) :=
  sparseChain marginal3Edges marginal3Edges_nonneg

theorem marginal3_absorbing : marginal3Chain.jumpChain.IsAbsorbingSet {none} :=
  sparseChain_none_absorbing marginal3Edges marginal3Edges_nonneg rfl

private theorem marginal3_path_none (x : Option (Fin 4)) :
    Relation.ReflTransGen marginal3Chain.Adj x none := by
  have step : ∀ (a b : Option (Fin 4)) (r : ℝ),
      a ≠ b → 0 < r → (b, r) ∈ marginal3Edges a → marginal3Chain.Adj a b :=
    fun _ _ _ hne hr hm => sparseChain_adj marginal3Edges marginal3Edges_nonneg hne hr hm
  have h2 : Relation.ReflTransGen marginal3Chain.Adj (some 2) none :=
    .single (step _ _ 1 (by decide) (by norm_num) (by simp [marginal3Edges]))
  have h3 : Relation.ReflTransGen marginal3Chain.Adj (some 3) none :=
    .head (step _ _ 2 (by decide) (by norm_num) (by simp [marginal3Edges])) h2
  cases x with
  | none => exact .refl
  | some i =>
    fin_cases i
    · exact .head (step _ _ 3 (by decide) (by norm_num) (by simp [marginal3Edges])) h2
    · exact .head (step _ _ 1 (by decide) (by norm_num) (by simp [marginal3Edges])) h3
    · exact h2
    · exact h3

theorem marginal3_reaches : marginal3Chain.jumpChain.Reaches {none} :=
  RateChain.reaches_of_reflTransGen fun x => ⟨none, mem_singleton_self _, marginal3_path_none x⟩

theorem marginal3_rate_pos {x : Option (Fin 4)} (hx : x ∉ ({none} : Finset _)) :
    0 < marginal3Chain.rate x :=
  RateChain.rate_pos_of_reflTransGen_of_ne (marginal3_path_none x)
    (fun h => hx (mem_singleton.mpr h))

def marginal3HeightReward : Option (Fin 4) → ℝ
  | none => 0
  | some _ => 1

def marginal3LengthReward : Option (Fin 4) → ℝ
  | none => 0
  | some i => if i.val < 2 then 3 else 2

def marginal3HeightSol : Option (Fin 4) → ℝ
  | none => 0
  | some i =>
    match i.val with
    | 0 => 49 / 18
    | 1 => 28 / 9
    | 2 => 2
    | _ => 5 / 2

def marginal3LengthSol : Option (Fin 4) → ℝ
  | none => 0
  | some i =>
    match i.val with
    | 0 => 6
    | 1 => 7
    | 2 => 4
    | _ => 5

def marginal3HeightSqSol : Option (Fin 4) → ℝ
  | none => 0
  | some i =>
    match i.val with
    | 0 => 2125 / 162
    | 1 => 1249 / 81
    | 2 => 9
    | _ => 23 / 2

def marginal3LengthSqSol : Option (Fin 4) → ℝ
  | none => 0
  | some i =>
    match i.val with
    | 0 => 184 / 3
    | 1 => 224 / 3
    | 2 => 36
    | _ => 46

/-- Source: hobolth_siri_jegousse_bladt2018, sec. 2.4, eqs. (8)–(9), p. 11. -/
theorem marginal3_expected_height :
    marginal3Chain.expectedCost {none} marginal3HeightReward = marginal3HeightSol := by
  symm
  refine marginal3Chain.eq_expectedCost_of_generator marginal3_absorbing marginal3_reaches
    (fun _ hx => (marginal3_rate_pos hx).ne') (fun a ha => by rw [mem_singleton.mp ha]; rfl) ?_
  intro x hx
  cases x with
  | none => exact (hx (mem_singleton_self _)).elim
  | some i =>
    rw [marginal3Chain, sparseChain_generator_apply]
    fin_cases i <;>
      norm_num [marginal3Edges, marginal3HeightSol, marginal3HeightReward, List.map_cons,
        List.map_nil, List.sum_cons, List.sum_nil]

/-- Source: hobolth_siri_jegousse_bladt2018, sec. 2.4, eqs. (8)–(9), p. 11. -/
theorem marginal3_expected_height_sq :
    marginal3Chain.expectedCost {none} (fun x => 2 * marginal3HeightSol x) =
      marginal3HeightSqSol := by
  symm
  refine marginal3Chain.eq_expectedCost_of_generator marginal3_absorbing marginal3_reaches
    (fun _ hx => (marginal3_rate_pos hx).ne') (fun a ha => by rw [mem_singleton.mp ha]; rfl) ?_
  intro x hx
  cases x with
  | none => exact (hx (mem_singleton_self _)).elim
  | some i =>
    rw [marginal3Chain, sparseChain_generator_apply]
    fin_cases i <;>
      norm_num [marginal3Edges, marginal3HeightSol, marginal3HeightSqSol, List.map_cons,
        List.map_nil, List.sum_cons, List.sum_nil]

/-- Source: hobolth_siri_jegousse_bladt2018, sec. 2.4, eqs. (8)–(9), p. 11. -/
theorem marginal3_expected_length :
    marginal3Chain.expectedCost {none} marginal3LengthReward = marginal3LengthSol := by
  symm
  refine marginal3Chain.eq_expectedCost_of_generator marginal3_absorbing marginal3_reaches
    (fun _ hx => (marginal3_rate_pos hx).ne') (fun a ha => by rw [mem_singleton.mp ha]; rfl) ?_
  intro x hx
  cases x with
  | none => exact (hx (mem_singleton_self _)).elim
  | some i =>
    rw [marginal3Chain, sparseChain_generator_apply]
    fin_cases i <;>
      norm_num [marginal3Edges, marginal3LengthSol, marginal3LengthReward, List.map_cons,
        List.map_nil, List.sum_cons, List.sum_nil]

/-- Source: hobolth_siri_jegousse_bladt2018, sec. 2.4, eqs. (8)–(9), p. 11. -/
theorem marginal3_expected_length_sq :
    marginal3Chain.expectedCost {none}
      (fun x => 2 * marginal3LengthReward x * marginal3LengthSol x) =
      marginal3LengthSqSol := by
  symm
  refine marginal3Chain.eq_expectedCost_of_generator marginal3_absorbing marginal3_reaches
    (fun _ hx => (marginal3_rate_pos hx).ne') (fun a ha => by rw [mem_singleton.mp ha]; rfl) ?_
  intro x hx
  cases x with
  | none => exact (hx (mem_singleton_self _)).elim
  | some i =>
    rw [marginal3Chain, sparseChain_generator_apply]
    fin_cases i <;>
      norm_num [marginal3Edges, marginal3LengthSol, marginal3LengthSqSol, marginal3LengthReward,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]

end Rhone.Coalescent.StructuredLinkedARGMoments
