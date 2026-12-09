/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.TypedSampling.ThreeSamplePIMContrast

/-! # The joint three-leaf sampling contrast under complete linkage -/

@[expose] public section
namespace Rhone.Coalescent.TypedAncestralChain

open Finset TwoLocusGenealogy

private abbrev FullClade := (univ : Finset (Fin 3))

private theorem fullClade_nonempty : (FullClade : Finset (Fin 3)).Nonempty := by decide

private theorem empty_iterate (θA θB : ℝ) (k : ℕ) :
    triplePIMContrastIterate θA θB 0 k ∅ = 1 := by
  cases k <;> simp [triplePIMContrastIterate, dtot_empty]

private theorem left_root_iterate {θA θB : ℝ} (ha : 0 < θA) (k : ℕ) :
    triplePIMContrastIterate θA θB 0 (k + 1) {(FullClade, ∅)} = 1 := by
  have hd : dtot θA θB 0 ({(FullClade, ∅)} : Finset (Lin 3)) = θA := by
    simp [dtot, na, nb, carA, carB, Finset.filter_singleton]
  rw [triplePIMContrastIterate, hd, ite_eq_left ha]
  simp [triplePIMContrastStep, stepArg, carA, carB, mutAL, Finset.filter_singleton,
    empty_iterate, ha.ne']

private theorem right_root_iterate {θA θB : ℝ} (hb : 0 < θB) (k : ℕ) :
    triplePIMContrastIterate θA θB 0 (k + 1) {(∅, FullClade)} = 1 := by
  have hd : dtot θA θB 0 ({(∅, FullClade)} : Finset (Lin 3)) = θB := by
    simp [dtot, na, nb, carA, carB, Finset.filter_singleton]
  rw [triplePIMContrastIterate, hd, ite_eq_left hb]
  simp [triplePIMContrastStep, stepArg, carA, carB, mutBL, Finset.filter_singleton,
    empty_iterate, hb.ne']

private theorem linked_root_iterate {θA θB : ℝ} (ha : 0 < θA) (hb : 0 < θB) (k : ℕ) :
    triplePIMContrastIterate θA θB 0 (k + 2) {(FullClade, FullClade)} = 1 := by
  have hd : dtot θA θB 0 ({(FullClade, FullClade)} : Finset (Lin 3)) = θA + θB := by
    simp [dtot, na, nb, carA, carB, Finset.filter_singleton]
  change triplePIMContrastIterate θA θB 0 ((k + 1) + 1) _ = _
  rw [triplePIMContrastIterate, hd, ite_eq_left (add_pos ha hb)]
  simp [triplePIMContrastStep, stepArg, carA, carB, mutAL, mutBL, Finset.filter_singleton,
    fullClade_nonempty.ne_empty, left_root_iterate ha, right_root_iterate hb, (add_pos ha hb).ne']

private def LinkedFull (L : Finset (Lin 3)) : Prop :=
  WF L ∧ coverA L = univ ∧ ∀ p ∈ L, p.1 = p.2

private theorem LinkedFull.carA_eq {L : Finset (Lin 3)} (h : LinkedFull L) : carA L = L := by
  ext p
  refine ⟨fun hp => (mem_carA.mp hp).1, fun hp => mem_carA.mpr ⟨hp,?_⟩⟩
  rcases h.1.carries p hp with hn | hn
  · exact hn
  · exact (h.2.2 p hp).symm ▸ hn

private theorem LinkedFull.carB_eq {L : Finset (Lin 3)} (h : LinkedFull L) : carB L = L := by
  ext p
  refine ⟨fun hp => (mem_carB.mp hp).1, fun hp => mem_carB.mpr ⟨hp,?_⟩⟩
  rw [← h.2.2 p hp]
  exact (mem_carA.mp (h.carA_eq.symm ▸ hp)).2

private theorem LinkedFull.coal {L : Finset (Lin 3)} (h : LinkedFull L)
    {p q : Lin 3} (hp : p ∈ L) (hq : q ∈ L.erase p) : LinkedFull (coalL L p q) := by
  refine ⟨h.1.coal hp (mem_of_mem_erase hq), (coverA_coal hp hq).trans h.2.1, ?_⟩
  intro r hr
  rw [coalL, mem_insert] at hr
  rcases hr with rfl | hr
  · change p.1 ∪ q.1 = p.2 ∪ q.2
    rw [h.2.2 p hp, h.2.2 q (mem_of_mem_erase hq)]
  · exact h.2.2 r (mem_of_mem_erase (mem_of_mem_erase hr))

private theorem linkedCoal_card {L : Finset (Lin 3)} (h : LinkedFull L)
    {p q : Lin 3} (hp : p ∈ L) (hq : q ∈ L.erase p) : (coalL L p q).card = L.card - 1 := by
  have hn : ((L.erase p).erase q).card + 1 = (L.erase p).card :=
    Finset.card_erase_add_one hq
  rw [coalL, card_insert_of_notMem (coal_not_mem h.1 hp (mem_of_mem_erase hq)), hn,
    card_erase_of_mem hp]

private theorem linked_singleton {L : Finset (Lin 3)} (h : LinkedFull L)
    (hc : L.card = 1) : L = {(FullClade, FullClade)} := by
  obtain ⟨p,rfl⟩ := card_eq_one.mp hc
  have hpA : p.1 = FullClade := by simpa [coverA] using h.2.1
  have hpB := (h.2.2 p (mem_singleton_self p)).symm.trans hpA
  rw [show p = (FullClade, FullClade) from Prod.ext hpA hpB]

private theorem linkedLarge_step_constant {θA θB : ℝ} (ha : 0 < θA) (hb : 0 < θB) (k : ℕ)
    {L : Finset (Lin 3)} (h : LinkedFull L) (hc : 2 ≤ L.card) (v : ℝ)
    (hv : ∀ p ∈ L, ∀ q ∈ L.erase p, triplePIMContrastIterate θA θB 0 k (coalL L p q) = v) :
    triplePIMContrastIterate θA θB 0 (k + 1) L =
      ((L.card : ℝ) - 1) / (((L.card : ℝ) - 1) + (θA + θB)) * v := by
  have hA : na L = L.card := congrArg Finset.card h.carA_eq
  have hB : nb L = L.card := congrArg Finset.card h.carB_eq
  have hp : 0 < (L.card : ℝ) := by exact_mod_cast (by omega : 0 < L.card)
  have hp' : 0 < (L.card : ℝ) - 1 := by
    exact sub_pos.mpr (by exact_mod_cast (by omega : 1 < L.card))
  have hden : dtot θA θB 0 L = (L.card : ℝ) * (((L.card : ℝ) - 1) + (θA + θB)) := by
    rw [dtot, hA, hB, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ L.card)]
    push_cast
    ring
  have hd : 0 < dtot θA θB 0 L := by rw [hden]; positivity
  have hx : (∑ p ∈ L, ∑ q ∈ L.erase p, triplePIMContrastIterate θA θB 0 k (coalL L p q)) =
      ((L.card * (L.card - 1) : ℕ) : ℝ) * v := by
    rw [sum_congr rfl fun p hp => sum_congr rfl (hv p hp), sum_pairs_const]
  rw [triplePIMContrastIterate, ite_eq_left hd,
    triplePIMContrastStep_eq_stepArg_of_active _ _ _ _ h.1 (by omega) (by omega)]
  simp only [stepArg, zero_mul, add_zero, hx, hden, Nat.cast_mul,
    Nat.cast_sub (by omega : 1 ≤ L.card), Nat.cast_one]
  field_simp

private theorem linkedTwo_iterate {θA θB : ℝ} (ha : 0 < θA) (hb : 0 < θB) (k : ℕ)
    {L : Finset (Lin 3)} (h : LinkedFull L) (hc : L.card = 2) :
    triplePIMContrastIterate θA θB 0 (k + 3) L = (1 + θA + θB)⁻¹ := by
  change triplePIMContrastIterate θA θB 0 ((k + 2) + 1) L = _
  rw [linkedLarge_step_constant ha hb (k + 2) h (by omega) 1]
  · rw [hc]
    norm_num
    rw [show 1 + (θA + θB) = 1 + θA + θB by ring]
  · intro p hp q hq
    rw [linked_singleton (h.coal hp hq) (by rw [linkedCoal_card h hp hq, hc])]
    exact linked_root_iterate ha hb k

private theorem fullState_linkedFull : LinkedFull (fullState 3) := by
  refine ⟨fullState_wf, ?_, ?_⟩
  · ext i
    refine ⟨fun _ => mem_univ _, fun _ => mem_coverA.mpr ⟨({i},{i}),?_,mem_singleton_self _⟩⟩
    exact mem_fullState.mpr ⟨i,rfl⟩
  · intro p hp
    obtain ⟨i,rfl⟩ := mem_fullState.mp hp
    rfl

theorem triplePIMContrastIterate_completeLinkage {θA θB : ℝ}
    (ha : 0 < θA) (hb : 0 < θB) (k : ℕ) :
    triplePIMContrastIterate θA θB 0 (k + 4) (fullState 3) =
      2 / ((2 + θA + θB) * (1 + θA + θB)) := by
  have hc : (fullState 3).card = 3 := by decide
  change triplePIMContrastIterate θA θB 0 ((k + 3) + 1) _ = _
  rw [linkedLarge_step_constant ha hb (k + 3) fullState_linkedFull (by omega) ((1 + θA + θB)⁻¹)]
  · rw [hc]
    norm_num
    field_simp
    ring
  · intro p hp q hq
    exact linkedTwo_iterate ha hb k (fullState_linkedFull.coal hp hq)
      (by rw [linkedCoal_card fullState_linkedFull hp hq, hc])

open Filter Topology in
theorem weighted_qProb_triplePIM_completeLinkage {θA θB : ℝ}
    (ha : 0 < θA) (hb : 0 < θB) :
    (∑ w, tripleContrastWeight w * qProb θA θB 0 (fun _ => 1 / 4)
        (fun _ => 1 / 4) (cSample w.1 w.2)) =
      2 / ((2 + θA + θB) * (1 + θA + θB)) := by
  apply tendsto_nhds_unique (triplePIMContrastIterate_tendsto_weighted_qProb ha hb le_rfl)
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop (4 : ℕ)] with k hk
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_comm 4 j, triplePIMContrastIterate_completeLinkage ha hb]

end Rhone.Coalescent.TypedAncestralChain
