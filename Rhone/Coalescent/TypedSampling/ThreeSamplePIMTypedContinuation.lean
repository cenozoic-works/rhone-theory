/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.TypedSampling.ThreeSamplePIMContrast
public import Rhone.Coalescent.TypedSampling.ThreeSamplePIMContinuation

/-! # Matching the typed contribution at the first marginal MRCA -/

@[expose] public section
namespace Rhone.Coalescent.TypedAncestralChain

open Finset TwoLocusGenealogy IntervalCounts

private theorem nb_mutAL {n : ℕ} {L : Finset (Lin n)} (hL : WF L) {p : Lin n} (hp : p ∈ L) :
    nb (mutAL L p) = nb L := by
  classical
  by_cases h : p.2 = ∅
  · simp [mutAL, h, nb, carB, filter_erase]
  · have hn := Finset.nonempty_iff_ne_empty.mpr h
    have hnot : (∅,p.2) ∉ (carB L).erase p := by
      rw [carB, ← filter_erase]
      exact fun hh => mutA_not_mem hL hp hn (mem_filter.mp hh).1
    simp only [mutAL, h, ↓reduceIte, nb, carB, filter_insert, filter_erase, hn]
    exact (card_insert_of_notMem hnot).trans (card_erase_add_one (mem_carB.mpr ⟨hp,hn⟩))

private theorem nb_eq_zero_of_cover_empty {n : ℕ} {L : Finset (Lin n)}
    (h : coverB L = ∅) : nb L = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro p hp
  obtain ⟨j,hj⟩ := (mem_carB.mp hp).2
  have hm := mem_coverB.mpr ⟨p,(mem_carB.mp hp).1,hj⟩
  rw [h] at hm
  exact Finset.notMem_empty _ hm

private theorem right_full_iff {n : ℕ} {L : Finset (Lin n)} (hL : WF L)
    (hB : coverB L = univ ∨ carB L = ∅) {p : Lin n} (hp : p ∈ carB L) :
    p.2 = univ ↔ nb L ≤ 1 := by
  constructor
  · intro hf
    apply card_le_one_iff.mpr
    have huniq (q : Lin n) (hq : q ∈ carB L) : q = p := by
      by_contra hne
      obtain ⟨i,hi⟩ := (mem_carB.mp hq).2
      exact (Finset.disjoint_left.mp (hL.disjB q (mem_carB.mp hq).1 p (mem_carB.mp hp).1 hne))
        hi (hf.symm ▸ mem_univ i)
    exact fun _ _ h1 h2 => (huniq _ h1).trans (huniq _ h2).symm
  · intro h
    rcases hB with he | he
    · apply eq_univ_of_forall
      intro j
      have hj : j ∈ coverB L := he.symm ▸ mem_univ j
      obtain ⟨q,hq,hj⟩ := mem_coverB.mp hj
      have hqp := card_le_one_iff.mp h (mem_carB.mpr ⟨hq,⟨j,hj⟩⟩) hp
      exact hqp ▸ hj
    · rw [he] at hp
      exact (Finset.notMem_empty _ hp).elim

theorem triplePIMContrast_after_left_MRCA {θA θB ρ : ℝ} (hρ : 0 ≤ ρ) (hθB : 0 ≤ θB)
    {L : Finset (Lin 3)} (hL : WF L)
    (hA : ∀ p ∈ carA L, p.1 = univ) (hB : coverB L = univ ∨ carB L = ∅)
    (hm : nb L ≤ 3) :
    triplePIMContrastStep θA θB ρ (fun M => marginalContrastContinuation θB (nb M)) L =
      dtot θA θB ρ L * marginalContrastContinuation θB (nb L) := by
  classical
  let g := marginalContrastContinuation θB
  have hstep :
      stepArg ρ (fun M => g (nb M)) L / 2 - dtot 0 0 ρ L / 2 * g (nb L) =
        marginalContrastCost θB (nb L) * g (nb L) := by
    simp_rw [nb_eq_astCounts]
    have h := argRateChain_generator ρ hρ hL
      (fun s => g (s.2.1 + s.2.2))
    rw [argRateChain_generator_stepU ρ hρ L (fun M => g ((astCounts M).2.1 + (astCounts M).2.2))]
      at h
    have hm' : (astCounts L).2.1 + (astCounts L).2.2 ≤ 3 := by rwa [← nb_eq_astCounts]
    have hg := countGen_marginalB_contrastContinuation ρ hθB
      (astCounts L).1 (astCounts L).2.1 (astCounts L).2.2 hm'
    rw [show ((astCounts L).1, (astCounts L).2.1, (astCounts L).2.2) = astCounts L from rfl] at hg
    rw [hg] at h
    simpa [stepArg, stepU] using h
  have hAs : (∑ p ∈ carA L with p.1 = univ, g (nb (mutAL L p))) = na L * g (nb L) := by
    rw [Finset.filter_true_of_mem hA]
    rw [sum_congr rfl (fun p hp => congrArg g (nb_mutAL hL (mem_carA.mp hp).1))]
    simp [na]
  have hBs : (∑ p ∈ carB L with p.2 = univ, g (nb (mutBL L p))) =
      if nb L ≤ 1 then nb L * g (nb L) else 0 := by
    by_cases hn : nb L ≤ 1
    · rw [ite_eq_left hn, Finset.filter_true_of_mem (fun p hp => (right_full_iff hL hB hp).2 hn)]
      have hh (p : Lin 3) (hp : p ∈ carB L) : g (nb (mutBL L p)) = g (nb L) := by
        have he := (right_full_iff hL hB hp).2 hn
        have hz : nb (mutBL L p) = 0 := nb_eq_zero_of_cover_empty (by
          rw [coverB_mutB hL (mem_carB.mp hp).1, he]
          exact sdiff_eq_empty_iff_subset.mpr (subset_univ _))
        simp [g, hz, marginalContrastContinuation, hn]
      rw [sum_congr rfl hh]
      simp [nb]
    · rw [ite_eq_right hn,
        Finset.filter_eq_empty_iff.mpr (fun _ hp h => hn ((right_full_iff hL hB hp).1 h)),
        sum_empty]
  change stepArg ρ (fun M => g (nb M)) L + θA * _ + θB * _ = _
  rw [hAs,hBs]
  have hd : dtot θA θB ρ L = dtot 0 0 ρ L + θA * na L + θB * nb L := by
    simp [dtot]
    ring
  rw [hd]
  by_cases hn : nb L ≤ 1
  · rw [ite_eq_left hn]
    have hc : marginalContrastCost θB (nb L) = 0 := ite_eq_right (by omega)
    rw [hc, zero_mul] at hstep
    linear_combination 2 * hstep
  · rw [ite_eq_right hn]
    have hc : marginalContrastCost θB (nb L) = θB * nb L / 2 := ite_eq_left (by omega)
    rw [hc] at hstep
    linear_combination 2 * hstep

open MarkovChain in
theorem triplePIMContrast_after_left_MRCA_eq_countLaplace {θA θB ρ : ℝ}
    (hρ : 0 ≤ ρ) (hθB : 0 < θB)
    {L : Finset (Lin 3)} (hL : WF L)
    (hA : ∀ p ∈ carA L, p.1 = univ) (hB : coverB L = univ ∨ carB L = ∅)
    (x : CountBox 3) (hx : boxVal x = astCounts L) (hm : nb L ≤ 3) :
    let cost := fun y => marginalContrastCost θB ((boxVal y).2.1 + (boxVal y).2.2)
    triplePIMContrastStep θA θB ρ (fun M => marginalContrastContinuation θB (nb M)) L =
      dtot θA θB ρ L * (countChain ρ hρ 3).laplace cost x := by
  have ha : na L ≤ 1 := by
    apply card_le_one_iff.mpr
    intro p q hp hq
    by_contra hn
    have hd := Finset.disjoint_left.mp (hL.disjA p (mem_carA.mp hp).1 q (mem_carA.mp hq).1 hn)
    exact hd ((hA p hp).symm ▸ mem_univ (0 : Fin 3)) ((hA q hq).symm ▸ mem_univ (0 : Fin 3))
  have ha' : (boxVal x).1 + (boxVal x).2.2 ≤ 3 := by
    rw [hx, ← na_eq_astCounts]
    omega
  have hb' : (boxVal x).2.1 + (boxVal x).2.2 ≤ 3 := by rwa [hx, ← nb_eq_astCounts]
  dsimp only
  rw [countChain_laplace_marginalB_contrast ρ hρ hθB x ha' hb' hb', hx, ← nb_eq_astCounts]
  exact triplePIMContrast_after_left_MRCA hρ hθB.le hL hA hB hm

end Rhone.Coalescent.TypedAncestralChain
