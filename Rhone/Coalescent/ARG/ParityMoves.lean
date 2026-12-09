/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.ARG.TwoLocusParityProjection
public import Rhone.Coalescent.ARG.ParityExposure
public import Rhone.Coalescent.ARG.SelectedCrossRates

/-! # Exact parity updates under the interval ARG event markers -/

@[expose] public section

namespace Rhone.Coalescent.IntervalProcess

open Finset FiniteLaminarParity ParityCount MeasureTheory SmcSupport
open scoped ENNReal

theorem oddFiberValues_ancestorStep_coal (s : State) (hv : Valid s)
    (q : GenomicProbe) (i j : Fin s.2.2.1) (hij : i.val < j.val)
    (S : Finset ℕ) (hS : ∀ a ∈ S, ancestorCarried s (q.val : ℝ) a) :
    oddFiberValues S (ancestorStep s (.inr (.inl (i.val,j.val))) q) =
      mergeOddIds S (s.2.2.2 i).1 (s.2.2.2 j).1 s.2.1 := by
  have hi : (s.2.2.2 i).1 ≠ (s.2.2.2 j).1 := fun h =>
    hij.ne (congrArg Fin.val (hv.2.2.2 h))
  have hc : s.2.1 ∉ S := by
    intro h
    obtain ⟨k, hk, _⟩ := hS s.2.1 h
    exact (hv.2.2.1 k).ne hk
  have he : ancestorStep s (.inr (.inl (i.val,j.val))) q =
      mergeIds (s.2.2.2 i).1 (s.2.2.2 j).1 s.2.1 :=
    funext (ancestorStep_coal s q i j hij)
  rw [he]
  exact oddFiberValues_mergeIds S hi hc

theorem oddFiberValues_ancestorStep_split (s : State) (hv : Valid s)
    (q : GenomicProbe) (i : Fin s.2.2.1) (c : ℝ)
    (S : Finset ℕ) (hS : ∀ a ∈ S, ancestorCarried s (q.val : ℝ) a) :
    let u := (s.2.2.2 i).1
    let v := if (q.val : ℝ) < c then s.2.1 else s.2.1 + 1
    oddFiberValues S (ancestorStep s (.inr (.inr (i.val,c))) q) =
      if u ∈ S then insert v (S.erase u) else S := by
  dsimp only
  have hfresh : (if (q.val : ℝ) < c then s.2.1 else s.2.1 + 1) ∉ S := by
    intro h
    obtain ⟨k, hk, _⟩ := hS _ h
    have hlt := hv.2.2.1 k
    split_ifs at hk <;> omega
  have he : ancestorStep s (.inr (.inr (i.val,c))) q =
      splitIds (s.2.2.2 i).1 (if (q.val : ℝ) < c then s.2.1 else s.2.1 + 1) :=
    funext (ancestorStep_split s q i c)
  rw [he]
  exact oddFiberValues_splitIds S hfresh

theorem oddParityCount_ancestorStep_coal (s : State) (hv : Valid s)
    (x y : GenomicProbe) (i j : Fin s.2.2.1) (hij : i.val < j.val)
    (A B : Finset ℕ)
    (hA : ∀ a ∈ A, ancestorCarried s (x.val : ℝ) a)
    (hB : ∀ b ∈ B, ancestorCarried s (y.val : ℝ) b) :
    let u := (s.2.2.2 i).1
    let v := (s.2.2.2 j).1
    let E : Event := .inr (.inl (i.val,j.val))
    fromOddIds (oddFiberValues A (ancestorStep s E x))
        (oddFiberValues B (ancestorStep s E y)) =
      (coalitionClass (carrierTag A B u) (carrierTag A B v)).elim (fromOddIds A B)
        (transitions (fromOddIds A B)) := by
  dsimp only
  rw [oddFiberValues_ancestorStep_coal s hv x i j hij A hA,
    oddFiberValues_ancestorStep_coal s hv y i j hij B hB]
  apply fromOddIds_merge
  · exact fun h => hij.ne (congrArg Fin.val (hv.2.2.2 h))
  · intro h
    obtain ⟨k,hk,_⟩ := hA _ h
    exact (hv.2.2.1 k).ne hk
  · intro h
    obtain ⟨k,hk,_⟩ := hB _ h
    exact (hv.2.2.1 k).ne hk

theorem oddParityCount_ancestorStep_split (s : State) (hv : Valid s)
    (x y : GenomicProbe) (hxy : x < y) (i : Fin s.2.2.1) (cut : ℝ) (A B : Finset ℕ)
    (hA : ∀ a ∈ A, ancestorCarried s (x.val : ℝ) a)
    (hB : ∀ b ∈ B, ancestorCarried s (y.val : ℝ) b) :
    let u := (s.2.2.2 i).1
    let E : Event := .inr (.inr (i.val,cut))
    fromOddIds (oddFiberValues A (ancestorStep s E x))
        (oddFiberValues B (ancestorStep s E y)) =
      if u ∈ A ∩ B ∧ (x.val : ℝ) < cut ∧ cut ≤ (y.val : ℝ) then
        transitions (fromOddIds A B) 6 else fromOddIds A B := by
  dsimp only
  let u := (s.2.2.2 i).1
  let child (q : GenomicProbe) := if (q.val : ℝ) < cut then s.2.1 else s.2.1 + 1
  have he (q : GenomicProbe) : ancestorStep s (.inr (.inr (i.val,cut))) q =
      splitIds u (child q) :=
    funext (ancestorStep_split s q i cut)
  rw [he x, he y]
  have hFresh (q : GenomicProbe) (D : Finset ℕ)
      (hD : ∀ a ∈ D, ancestorCarried s (q.val : ℝ) a) (p : GenomicProbe) :
      child p ∉ D := by
    intro h
    obtain ⟨j,hj,_⟩ := hD _ h
    have hj' := hv.2.2.1 j
    unfold child at hj
    split_ifs at hj <;> omega
  rw [fromOddIds_splitMove A B (hFresh x A hA x) (hFresh x A hA y) (hFresh y B hB x)
    (hFresh y B hB y)]
  have hxy' : (x.val : ℝ) < (y.val : ℝ) := Rat.cast_lt.mpr hxy
  have hChild : child x ≠ child y ↔ (x.val : ℝ) < cut ∧ cut ≤ (y.val : ℝ) := by
    unfold child
    by_cases hx : (x.val : ℝ) < cut <;> by_cases hy : (y.val : ℝ) < cut
    · simp [hx,hy,not_le_of_gt hy]
    · simp [hx,hy,le_of_not_gt hy]
    · exact False.elim (hx (hxy'.trans hy))
    · simp [hx,hy]
  simp only [hChild, u]

def oddCarrierProbe (x y : GenomicProbe) (A : Finset ℕ) (a : ℕ) : GenomicProbe :=
  if a ∈ A then x else y

theorem oddCarrierProbe_carried (x y : GenomicProbe) (s : State) (A B : Finset ℕ)
    (hA : ∀ a ∈ A, ancestorCarried s (x.val : ℝ) a)
    (hB : ∀ b ∈ B, ancestorCarried s (y.val : ℝ) b) {a : ℕ} (ha : a ∈ A ∪ B) :
    ancestorCarried s ((oddCarrierProbe x y A a).val : ℝ) a := by
  unfold oddCarrierProbe
  split_ifs with h
  · exact hA a h
  · exact hB a ((mem_union.mp ha).resolve_left h)

theorem eventKernel_oddPairClass_rate (R : ℝ) (x y : GenomicProbe) (z : AugmentedState)
    (hv : Valid z.1) (A B : Finset ℕ)
    (hA : ∀ a ∈ A, ancestorCarried z.1 (x.val : ℝ) a)
    (hB : ∀ b ∈ B, ancestorCarried z.1 (y.val : ℝ) b)
    (P : Finset (ℕ × ℕ)) (hP : ∀ p ∈ P, p.1 ∈ A ∪ B ∧ p.2 ∈ A ∪ B ∧ p.1 ≠ p.2) :
    (∫⁻ w, ∑ p ∈ P, crossJoinMarker (oddCarrierProbe x y A p.1)
      (oddCarrierProbe x y A p.2) z w p.1 p.2 ∂eventKernel false R z) =
      (P.card : ℝ≥0∞) * ENNReal.ofReal (1 / (totalRate false R z.1 : ℝ)) := by
  rw [lintegral_finsetSum P (fun p _ => crossJoinMarker_measurable _ _ z p.1 p.2)]
  have he (p) (hp : p ∈ P) := eventKernel_crossJoinMarker R _ _ z hv
    (oddCarrierProbe_carried x y z.1 A B hA hB (hP p hp).1)
    (oddCarrierProbe_carried x y z.1 A B hA hB (hP p hp).2.1) (hP p hp).2.2
  rw [sum_congr rfl he, sum_const, nsmul_eq_mul]

theorem eventKernel_oddSharedSplit_rate (R : ℝ) (hR : 0 ≤ R) (x y : GenomicProbe)
    (hxy : x < y) (z : AugmentedState) (hv : Valid z.1) (hm : 2 ≤ z.1.2.2.1)
    (A B : Finset ℕ) (hA : ∀ a ∈ A, ancestorCarried z.1 (x.val : ℝ) a)
    (hB : ∀ b ∈ B, ancestorCarried z.1 (y.val : ℝ) b) :
    (∫⁻ w, ∑ p ∈ A ∩ B, crossSeparateMarker x y z w p ∂eventKernel false R z) =
      ((A ∩ B).card : ℝ≥0∞) *
        ENNReal.ofReal (R * ((y.val : ℝ) - (x.val : ℝ)) / 2 / (totalRate false R z.1 : ℝ)) := by
  rw [lintegral_finsetSum (A ∩ B) (fun p _ => crossSeparateMarker_measurable x y z p)]
  have he (p) (hp : p ∈ A ∩ B) := eventKernel_crossSeparateMarker R hR x y hxy z hv hm
    (hA p (mem_inter.mp hp).1) (hB p (mem_inter.mp hp).2)
  rw [sum_congr rfl he, sum_const, nsmul_eq_mul]

def sameOddPairs (A : Finset ℕ) : Finset (ℕ × ℕ) := (A ×ˢ A).filter (fun p => p.1 < p.2)

def oddCoalClassPairs (A B : Finset ℕ) : Fin 7 → Finset (ℕ × ℕ)
  | 0 => sameOddPairs (A \ B)
  | 1 => sameOddPairs (B \ A)
  | 2 => sameOddPairs (A ∩ B)
  | 3 => mixedPairs (A \ B) (B \ A)
  | 4 => mixedPairs (A \ B) (A ∩ B)
  | 5 => mixedPairs (B \ A) (A ∩ B)
  | 6 => ∅

theorem oddCoalClassPairs_carried {A B : Finset ℕ} {j : Fin 7} {p : ℕ × ℕ}
    (hp : p ∈ oddCoalClassPairs A B j) : p.1 ∈ A ∪ B ∧ p.2 ∈ A ∪ B ∧ p.1 < p.2 := by
  fin_cases j <;>
    simp only [oddCoalClassPairs, sameOddPairs, mixedPairs, mem_filter, mem_product,
      mem_sdiff, mem_inter, mem_union, Finset.notMem_empty] at hp ⊢ <;> tauto

theorem oddCoalClassPairs_card (A B : Finset ℕ) (ρ : ℝ) {j : Fin 7} (hj : j ≠ 6) :
    ((oddCoalClassPairs A B j).card : ℝ) = rate ρ (fromOddIds A B) j := by
  have hAB : Disjoint (A \ B) (B \ A) := by
    apply disjoint_left.mpr
    intro k hk hk'
    exact (mem_sdiff.mp hk).2 (mem_sdiff.mp hk').1
  have hAC : Disjoint (A \ B) (A ∩ B) := by
    apply disjoint_left.mpr
    intro k hk hk'
    exact (mem_sdiff.mp hk).2 (mem_inter.mp hk').2
  have hBC : Disjoint (B \ A) (A ∩ B) := by
    apply disjoint_left.mpr
    intro k hk hk'
    exact (mem_sdiff.mp hk).2 (mem_inter.mp hk').1
  fin_cases j
  all_goals
    first
    | exact (hj rfl).elim
    | norm_num [oddCoalClassPairs, sameOddPairs, card_product_filter_lt, mixedPairs_card,
        hAB, hAC, hBC, rate, fromOddIds]

noncomputable def oddParityMarker (x y : GenomicProbe) (z w : AugmentedState)
    (A B : Finset ℕ) (j : Fin 7) : ℝ≥0∞ :=
  if j = 6 then ∑ p ∈ A ∩ B, crossSeparateMarker x y z w p else
    ∑ p ∈ oddCoalClassPairs A B j, crossJoinMarker (oddCarrierProbe x y A p.1)
      (oddCarrierProbe x y A p.2) z w p.1 p.2

theorem eventKernel_oddParityMarker (R : ℝ) (hR : 0 ≤ R) (x y : GenomicProbe)
    (hxy : x < y) (z : AugmentedState) (hv : Valid z.1) (hm : 2 ≤ z.1.2.2.1)
    (A B : Finset ℕ) (hA : ∀ a ∈ A, ancestorCarried z.1 (x.val : ℝ) a)
    (hB : ∀ b ∈ B, ancestorCarried z.1 (y.val : ℝ) b) (j : Fin 7) :
    (∫⁻ w, oddParityMarker x y z w A B j ∂eventKernel false R z) =
      ENNReal.ofReal (rate (R * ((y.val : ℝ) - (x.val : ℝ))) (fromOddIds A B) j /
        (totalRate false R z.1 : ℝ)) := by
  let lam : ℝ := totalRate false R z.1
  by_cases h : j = 6
  · subst j
    simp only [oddParityMarker, ite_true]
    rw [eventKernel_oddSharedSplit_rate R hR x y hxy z hv hm A B hA hB,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    congr 1
    change ((A ∩ B).card : ℝ) * (R * ((y.val : ℝ) - (x.val : ℝ)) / 2 / lam) =
      R * ((y.val : ℝ) - (x.val : ℝ)) * ((A ∩ B).card : ℝ) / 2 / lam
    ring
  · simp only [oddParityMarker, h, ite_false]
    have hP (p : ℕ × ℕ) (hp : p ∈ oddCoalClassPairs A B j) :
        p.1 ∈ A ∪ B ∧ p.2 ∈ A ∪ B ∧ p.1 ≠ p.2 :=
      ⟨(oddCoalClassPairs_carried hp).1, (oddCoalClassPairs_carried hp).2.1,
        (oddCoalClassPairs_carried hp).2.2.ne⟩
    rw [eventKernel_oddPairClass_rate R x y z hv A B hA hB _ hP, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg (oddCoalClassPairs A B j).card)]
    have hc := oddCoalClassPairs_card A B (R * ((y.val : ℝ) - (x.val : ℝ))) h
    rw [hc]
    congr 1
    ring

end Rhone.Coalescent.IntervalProcess
