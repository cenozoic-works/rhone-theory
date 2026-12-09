/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.TypedSampling.ThreeSamplePIMCountPotential

/-! # Locus exchange and the right-MRCA exposure continuation -/

@[expose] public section
namespace Rhone.Coalescent.IntervalCounts

open Finset MarkovChain

def swapCounts (s : Counts) : Counts := (s.2.1,s.1,s.2.2)

def swapCountBox {N : ℕ} (s : CountBox N) : CountBox N := (s.2.1,s.1,s.2.2)

theorem countGen_swapCounts (ρ : ℝ) (f : Counts → ℝ) (s : Counts) :
    countGen ρ (fun t => f (swapCounts t)) s = countGen ρ f (swapCounts s) := by
  rcases s with ⟨i,j,k⟩
  simp only [countGen, swapCounts, recCounts]
  ring

private theorem countChain_closed_valid (ρ : ℝ) (hρ : 0 ≤ ρ) (N : ℕ) :
    (countChain ρ hρ N).jumpChain.IsClosedSet
      (univ.filter (fun x : CountBox N => (boxVal x).1 + (boxVal x).2.2 ≤ N ∧
        (boxVal x).2.1 + (boxVal x).2.2 ≤ N)) := by
  classical
  apply (countChain ρ hρ N).isClosedSet_jumpChain
  intro x hx y hy
  have hne : x ≠ y := fun e => hy (e ▸ hx)
  simp only [mem_filter, mem_univ, true_and] at hx hy
  change (if x = y then _ else countRate ρ x y) = _
  rw [ite_eq_right hne, countRate, countGen_eq_sum,
    ite_eq_right (fun e => hne (boxVal_injective e))]
  apply sum_eq_zero
  intro i _
  by_cases hi : coef ρ (boxVal x) i = 0
  · rw [hi, zero_mul]
  · have he : tgt (boxVal x) i ≠ boxVal y := by
      intro h
      obtain ⟨h1,h2⟩ := tgt_sum_le hi
      rw [h] at h1 h2
      exact hy ⟨h1.trans hx.1,h2.trans hx.2⟩
    simp [he]

theorem branchExposurePotential_swap (ρ : ℝ) (hρ : 0 ≤ ρ) {N : ℕ}
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x : CountBox N)
    (hx : (boxVal x).1 + (boxVal x).2.2 ≤ N)
    (hy : (boxVal x).2.1 + (boxVal x).2.2 ≤ N) :
    branchExposurePotential ρ hρ N a b (boxVal x) =
      branchExposurePotential ρ hρ N b a (swapCounts (boxVal x)) := by
  classical
  let C := countChain ρ hρ N
  let c := fun x : CountBox N => branchExposureCost a b (boxVal x)
  let U := branchExposurePotential ρ hρ N a b
  let V := branchExposurePotential ρ hρ N b a
  let u := fun x : CountBox N => U (boxVal x)
  let v := fun x : CountBox N => V (swapCounts (boxVal x))
  let W := univ.filter (fun x : CountBox N => (boxVal x).1 + (boxVal x).2.2 ≤ N ∧
    (boxVal x).2.1 + (boxVal x).2.2 ≤ N)
  have hC : ∀ x, 0 ≤ c x := fun _ => branchExposureCost_nonneg ha.le hb.le _
  have hswap (s : Counts) : branchExposureCost b a (swapCounts s) = branchExposureCost a b s := by
    simp [branchExposureCost, swapCounts, add_comm]
  have hv (k : CountBox N) (hk : k ∈ W) :
      c k * v k = ∑ y, C.Q k y * v y := by
    simp only [W, mem_filter, mem_univ, true_and] at hk
    change c k * v k = ∑ y, (countChain ρ hρ N).Q k y * (fun t => V (swapCounts t)) (boxVal y)
    rw [sum_countChain_Q_mul ρ hρ hk.1 hk.2 (fun t => V (swapCounts t)), countGen_swapCounts]
    have e := branchExposurePotential_equation ρ hρ hb.le ha.le (swapCountBox k) hk.2 hk.1
    change countGen ρ V (swapCounts (boxVal k)) =
      branchExposureCost b a (swapCounts (boxVal k)) * v k at e
    rw [e, hswap]
  have hu (k : CountBox N) (hk : k ∈ W) :
      c k * u k = ∑ y, C.Q k y * u y := by
    simp only [W, mem_filter, mem_univ, true_and] at hk
    change _ = ∑ y, (countChain ρ hρ N).Q k y * U (boxVal y)
    rw [sum_countChain_Q_mul ρ hρ hk.1 hk.2 U]
    exact (branchExposurePotential_equation ρ hρ ha.le hb.le k hk.1 hk.2).symm
  have hz (k : CountBox N) (hk : k ∈ W) (hh : c k = 0) :
      (boxVal k).1 + (boxVal k).2.2 ≤ 1 ∧ (boxVal k).2.1 + (boxVal k).2.2 ≤ 1 := by
    change branchExposureCost a b (boxVal k) = 0 at hh
    unfold branchExposureCost marginalContrastCost at hh
    split_ifs at hh with h1 h2
    · have h1' : 0 < ((boxVal k).1 + (boxVal k).2.2 : ℕ) := by omega
      have h2' : 0 < ((boxVal k).2.1 + (boxVal k).2.2 : ℕ) := by omega
      exact (ne_of_gt (by positivity : 0 < a * ↑((boxVal k).1 + (boxVal k).2.2) / 2 +
        b * ↑((boxVal k).2.1 + (boxVal k).2.2) / 2) hh).elim
    · have h1' : 0 < ((boxVal k).1 + (boxVal k).2.2 : ℕ) := by omega
      exact (ne_of_gt (by positivity : 0 < a * ↑((boxVal k).1 + (boxVal k).2.2) / 2 + 0) hh).elim
    · have h2' : 0 < ((boxVal k).2.1 + (boxVal k).2.2 : ℕ) := by omega
      exact (ne_of_gt (by positivity : 0 < 0 + b * ↑((boxVal k).2.1 + (boxVal k).2.2) / 2) hh).elim
    · omega
  have hrate (k : CountBox N) (hk : k ∈ W) (hh : c k ≠ 0) : C.rate k ≠ 0 := by
    simp only [W, mem_filter, mem_univ, true_and] at hk
    intro h
    have he := (countCost_eq_zero_of_rate_eq_zero ρ hρ 1 1 hk.1 hk.2 h).1
    unfold countCost at he
    change branchExposureCost a b (boxVal k) ≠ 0 at hh
    unfold branchExposureCost marginalContrastCost at hh
    split_ifs at he hh <;> norm_num at *
  change u x = v x
  apply C.eqOn_of_holdFactor_fixed hC (countChain_closed_valid ρ hρ N) hrate
    (fun k hk => C.eq_holdFactor_mul_of_generator (hC k) (fun _ => hu k hk))
    (fun k hk => C.eq_holdFactor_mul_of_generator (hC k) (fun _ => hv k hk)) _ x
    (mem_filter.mpr ⟨mem_univ _,hx,hy⟩)
  intro k hk hh
  obtain ⟨h1,h2⟩ := hz k hk hh
  change U (boxVal k) = V (boxVal (swapCountBox k))
  exact (branchExposurePotential_eq_one ρ hρ ha.le hb.le h1 h2).trans
    (branchExposurePotential_eq_one ρ hρ hb.le ha.le (j := swapCountBox k) h2 h1).symm

end Rhone.Coalescent.IntervalCounts

namespace Rhone.Coalescent.TypedAncestralChain

open Finset TwoLocusGenealogy IntervalCounts

def swapLin (n : ℕ) : Lin n ≃ Lin n := Equiv.prodComm _ _

def swapLoci {n : ℕ} (L : Finset (Lin n)) : Finset (Lin n) := L.map (swapLin n).toEmbedding

theorem swapLoci_coal {n : ℕ} (L : Finset (Lin n)) (p q : Lin n) :
    swapLoci (coalL L p q) = coalL (swapLoci L) (p.2,p.1) (q.2,q.1) := by
  simp [swapLoci, swapLin, coalL, Finset.map_erase, Prod.swap]

theorem swapLoci_mutA {n : ℕ} (L : Finset (Lin n)) (p : Lin n) :
    swapLoci (mutAL L p) = mutBL (swapLoci L) (p.2,p.1) := by
  unfold mutAL mutBL
  split_ifs <;> simp [swapLoci, swapLin, Finset.map_erase, Prod.swap]

theorem swapLoci_mutB {n : ℕ} (L : Finset (Lin n)) (p : Lin n) :
    swapLoci (mutBL L p) = mutAL (swapLoci L) (p.2,p.1) := by
  unfold mutAL mutBL
  split_ifs <;> simp [swapLoci, swapLin, Finset.map_erase, Prod.swap]

theorem swapLoci_rec {n : ℕ} (L : Finset (Lin n)) (p : Lin n) :
    swapLoci (recL L p) = recL (swapLoci L) (p.2,p.1) := by
  simp [recL, swapLoci, swapLin, Finset.map_erase, insert_comm, Prod.swap]

theorem carA_swapLoci {n : ℕ} (L : Finset (Lin n)) :
    carA (swapLoci L) = swapLoci (carB L) := by
  simp only [carA, carB, swapLoci, Finset.filter_map]
  rfl

theorem carB_swapLoci {n : ℕ} (L : Finset (Lin n)) :
    carB (swapLoci L) = swapLoci (carA L) := by
  simp only [carA, carB, swapLoci, Finset.filter_map]
  rfl

theorem carC_swapLoci {n : ℕ} (L : Finset (Lin n)) :
    carC (swapLoci L) = swapLoci (carC L) := by
  simp [carC, swapLoci, Finset.filter_map, swapLin, Function.comp_def, and_comm]

theorem nb_swapLoci {n : ℕ} (L : Finset (Lin n)) : nb (swapLoci L) = na L := by
  rw [nb,carB_swapLoci,swapLoci,card_map]
  rfl

private theorem dtot_swapLoci {n : ℕ} (a b ρ : ℝ) (L : Finset (Lin n)) :
    dtot b a ρ (swapLoci L) = dtot a b ρ L := by
  unfold dtot na nb tt
  rw [carA_swapLoci,carB_swapLoci,carC_swapLoci]
  simp only [swapLoci,card_map]
  ring

theorem WF_swapLoci {n : ℕ} {L : Finset (Lin n)} (h : WF L) : WF (swapLoci L) := by
  classical
  constructor
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := mem_map.mp hp
    exact (h.carries q hq).symm
  · intro p hp q hq hne
    obtain ⟨p',hp',rfl⟩ := mem_map.mp hp
    obtain ⟨q',hq',rfl⟩ := mem_map.mp hq
    exact h.disjB p' hp' q' hq' (fun he => hne (congrArg _ he))
  · intro p hp q hq hne
    obtain ⟨p',hp',rfl⟩ := mem_map.mp hp
    obtain ⟨q',hq',rfl⟩ := mem_map.mp hq
    exact h.disjA p' hp' q' hq' (fun he => hne (congrArg _ he))

private theorem astCounts_swapLoci {n : ℕ} (L : Finset (Lin n)) :
    astCounts (swapLoci L) = swapCounts (astCounts L) := by
  unfold astCounts swapCounts linCount
  simp only [swapLoci, Finset.sum_map, swapLin, Equiv.toEmbedding_apply, Equiv.prodComm_apply]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    apply sum_congr rfl <;>
    intro p _ <;>
    simp [linType, Prod.swap, and_comm]

private theorem coverB_swapLoci {n : ℕ} (L : Finset (Lin n)) :
    coverB (swapLoci L) = coverA L := by
  classical
  ext i
  rw [mem_coverB,mem_coverA]
  constructor
  · rintro ⟨p,hp,hi⟩
    obtain ⟨q,hq,rfl⟩ := mem_map.mp hp
    exact ⟨q,hq,hi⟩
  · rintro ⟨p,hp,hi⟩
    exact ⟨(swapLin n) p,mem_map.mpr ⟨p,hp,rfl⟩,hi⟩

private theorem triplePIMContrastStep_swap (a b ρ : ℝ) (L : Finset (Lin 3))
    (f : Finset (Lin 3) → ℝ) :
    triplePIMContrastStep b a ρ f (swapLoci L) =
      triplePIMContrastStep a b ρ (fun M => f (swapLoci M)) L := by
  classical
  unfold triplePIMContrastStep stepArg
  simp only [carA_swapLoci, carB_swapLoci, carC_swapLoci]
  simp only [swapLoci, Finset.filter_map, Function.comp_def, Finset.sum_map]
  simp only [← Finset.map_erase, Finset.sum_map]
  simp only [swapLin, Equiv.toEmbedding_apply, Equiv.prodComm_apply]
  change _ = (∑ p ∈ L, ∑ q ∈ L.erase p, f (swapLoci (coalL L p q))) +
    ρ * (∑ p ∈ carC L, f (swapLoci (recL L p))) +
    a * ∑ p ∈ carA L with p.1 = univ, f (swapLoci (mutAL L p)) +
    b * ∑ p ∈ carB L with p.2 = univ, f (swapLoci (mutBL L p))
  simp only [swapLoci_coal, swapLoci_rec, swapLoci_mutA, swapLoci_mutB]
  simp only [swapLoci,swapLin,Prod.swap]
  ac_rfl

theorem triplePIMContrast_after_right_MRCA_eq_countPotential {θA θB ρ : ℝ}
    (hρ : 0 ≤ ρ) (hθA : 0 < θA) (hθB : 0 < θB) {L : Finset (Lin 3)} (hL : WF L)
    (hB : ∀ p ∈ carB L, p.2 = univ) (hA : coverA L = univ ∨ carA L = ∅)
    (x : CountBox 3) (hx : boxVal x = astCounts L) (ha : na L ≤ 3) (hb : nb L ≤ 1) :
    triplePIMContrastStep θA θB ρ (fun M => marginalContrastContinuation θA (na M)) L =
      dtot θA θB ρ L * branchExposurePotential ρ hρ 3 θA θB (astCounts L) := by
  classical
  have hA' : ∀ p ∈ carA (swapLoci L), p.1 = univ := by
    intro p hp
    rw [carA_swapLoci] at hp
    obtain ⟨q,hq,rfl⟩ := mem_map.mp hp
    exact hB q hq
  have hB' : coverB (swapLoci L) = univ ∨ carB (swapLoci L) = ∅ := by
    rw [coverB_swapLoci, carB_swapLoci]
    exact hA.imp id (fun he => by simp [he,swapLoci])
  have hx' : boxVal (swapCountBox x) = astCounts (swapLoci L) := by
    rw [astCounts_swapLoci L, ← hx]
    rfl
  have hh := triplePIMContrast_after_left_MRCA_eq_countPotential hρ hθB.le hθA
    (WF_swapLoci hL) hA' hB' (swapCountBox x) hx'
    (by rw [na,carA_swapLoci,swapLoci,card_map]; exact hb)
    (by rwa [nb_swapLoci])
  rw [triplePIMContrastStep_swap, dtot_swapLoci, astCounts_swapLoci L, ← hx,
    ← branchExposurePotential_swap ρ hρ hθA hθB x (by rwa [hx, ← na_eq_astCounts])
      (by rw [hx, ← nb_eq_astCounts]; omega), hx] at hh
  simpa only [nb_swapLoci] using hh

end Rhone.Coalescent.TypedAncestralChain
