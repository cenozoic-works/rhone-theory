/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.TypedSampling.TypedParityMoves
public import Rhone.Coalescent.ARG.TwoLocusParityPairClasses

/-! # Centred typed ancestral generator on the signed parity payoff -/

@[expose] public section

namespace Rhone.Coalescent.BiallelicObservation

open Finset TwoLocusGenealogy TypedAncestralChain ParityCount

variable {n : ℕ}

def typedParityPayoff (S T : Finset (Fin n)) (f : State → ℝ) (s : TSt n 2 2) : ℝ :=
  typedResolvedWeight S T s * f (typedParityState S T s.1)

theorem typedParityPayoff_mutA (S T : Finset (Fin n)) (f : State → ℝ) (s : TSt n 2 2)
    (hw : WF s.1) {p : Lin n} (hp : p ∈ s.1) :
    (∑ a : Fin 2, (1/2 : ℝ) *
      (typedParityPayoff S T f (mutAL s.1 p, setT s.2.1 p.1 a, s.2.2) -
        typedParityPayoff S T f s)) =
      if Odd (S ∩ p.1).card then -typedParityPayoff S T f s else 0 := by
  simp_rw [mul_sub, sum_sub_distrib]
  have hs : (∑ _a : Fin 2, (1/2 : ℝ) * typedParityPayoff S T f s) =
      typedParityPayoff S T f s := by
    rw [Fin.sum_univ_two]
    ring
  rw [hs]
  simp only [typedParityPayoff, ← mul_assoc, ← sum_mul]
  rw [typedResolvedWeight_mutA _ _ _ hw hp]
  by_cases h : Even (S ∩ p.1).card
  · rw [ite_eq_left h, typedParityState_mutA_even _ _ hw hp h,
      ite_eq_right (Nat.not_odd_iff_even.mpr h), sub_self]
  · rw [ite_eq_right h, zero_mul, zero_sub, ite_eq_left (Nat.not_even_iff_odd.mp h)]

theorem typedParityPayoff_mutB (S T : Finset (Fin n)) (f : State → ℝ) (s : TSt n 2 2)
    (hw : WF s.1) {p : Lin n} (hp : p ∈ s.1) :
    (∑ b : Fin 2, (1/2 : ℝ) *
      (typedParityPayoff S T f (mutBL s.1 p, s.2.1, setT s.2.2 p.2 b) -
        typedParityPayoff S T f s)) =
      if Odd (T ∩ p.2).card then -typedParityPayoff S T f s else 0 := by
  simp_rw [mul_sub, sum_sub_distrib]
  have hs : (∑ _b : Fin 2, (1/2 : ℝ) * typedParityPayoff S T f s) =
      typedParityPayoff S T f s := by
    rw [Fin.sum_univ_two]
    ring
  rw [hs]
  simp only [typedParityPayoff, ← mul_assoc, ← sum_mul]
  rw [typedResolvedWeight_mutB _ _ _ hw hp]
  by_cases h : Even (T ∩ p.2).card
  · rw [ite_eq_left h, typedParityState_mutB_even _ _ hw hp h,
      ite_eq_right (Nat.not_odd_iff_even.mpr h), sub_self]
  · rw [ite_eq_right h, zero_mul, zero_sub, ite_eq_left (Nat.not_even_iff_odd.mp h)]

private theorem typedOddA_subset_carA (S : Finset (Fin n)) (L : Finset (Lin n)) :
    typedOddA S L ⊆ carA L := by
  intro p hp
  obtain ⟨hp,ho⟩ := mem_filter.mp hp
  refine mem_carA.mpr ⟨hp, nonempty_iff_ne_empty.mpr ?_⟩
  intro h
  simp [h] at ho

private theorem typedOddB_subset_carB (S : Finset (Fin n)) (L : Finset (Lin n)) :
    typedOddB S L ⊆ carB L := by
  intro p hp
  obtain ⟨hp,ho⟩ := mem_filter.mp hp
  refine mem_carB.mpr ⟨hp, nonempty_iff_ne_empty.mpr ?_⟩
  intro h
  simp [h] at ho

private theorem sum_const_on_subset {α : Type*} [DecidableEq α] {U L : Finset α}
    (h : U ⊆ L) (v : ℝ) :
    (∑ p ∈ L, if p ∈ U then v else 0) = U.card * v := by
  rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr h, sum_const, nsmul_eq_mul]

theorem centered_stepT_typedParityPayoff (a b ρ : ℝ) (S T : Finset (Fin n))
    (f : State → ℝ) (s : TSt n 2 2) (hw : WF s.1) :
    stepT a b ρ (fun _ => 1/2) (fun _ => 1/2)
      (fun t => typedParityPayoff S T f t - typedParityPayoff S T f s) s =
      2 * typedResolvedWeight S T s *
        (generator ρ f (typedParityState S T s.1) -
          cost a b (typedParityState S T s.1) * f (typedParityState S T s.1)) := by
  classical
  let L := s.1
  let A := typedOddA S L
  let B := typedOddB T L
  let C := typedParityState S T L
  let w := typedResolvedWeight S T s
  let g := fun j : Fin 7 => f (transitions C j) - f C
  have hA := typedOddA_subset_carA S L
  have hB := typedOddB_subset_carB T L
  have hAL : A ⊆ L := hA.trans (carA_subset _)
  have hBL : B ⊆ L := hB.trans (carB_subset _)
  have hC : A ∩ B ⊆ carC L := by
    intro p hp
    obtain ⟨hpA,hpB⟩ := mem_inter.mp hp
    exact mem_carC.mpr ⟨hAL hpA, (mem_carA.mp (hA hpA)).2, (mem_carB.mp (hB hpB)).2⟩
  have hcoal :
      (∑ p ∈ L, ∑ q ∈ L.erase p, (typedParityPayoff S T f (coalL L p q,s.2) -
        typedParityPayoff S T f s)) =
      w * ∑ j : Fin 7, 2 * rate 0 C j * g j := by
    have hproj : C = fromOddIds A B := rfl
    rw [hproj]
    rw [← sum_ordered_coalitionWeight L A B hAL hBL g, mul_sum]
    apply sum_congr rfl
    intro p hp
    rw [mul_sum]
    apply sum_congr rfl
    intro q hq
    unfold typedParityPayoff
    rw [typedResolvedWeight_coal S T s hp hq, typedParityState_coal S T hw hp hq]
    change w * f ((coalitionClass (carrierTag A B p) (carrierTag A B q)).elim C
      (transitions C)) - w * f C =
      w * (coalitionClass (carrierTag A B p) (carrierTag A B q)).elim 0 g
    cases h : coalitionClass (carrierTag A B p) (carrierTag A B q) <;> simp [g, mul_sub]
  have hrec :
      (∑ p ∈ carC L, (typedParityPayoff S T f (recL L p,s.2) - typedParityPayoff S T f s)) =
      (A ∩ B).card * (w * g 6) := by
    rw [← sum_const_on_subset hC]
    apply sum_congr rfl
    intro p hp
    unfold typedParityPayoff
    rw [typedResolvedWeight_rec S T s hw (carC_subset _ hp), typedParityState_rec S T hw hp]
    change w * f (if p ∈ A ∩ B then transitions C 6 else C) - w * f C =
      if p ∈ A ∩ B then w * g 6 else 0
    split_ifs <;> simp [g, mul_sub]
  have hmutA :
      (∑ p ∈ carA L, ∑ i : Fin 2, (1/2 : ℝ) *
        (typedParityPayoff S T f (mutAL L p,setT s.2.1 p.1 i,s.2.2) -
          typedParityPayoff S T f s)) = A.card * -(w * f C) := by
    rw [← sum_const_on_subset hA]
    apply sum_congr rfl
    intro p hp
    rw [typedParityPayoff_mutA S T f s hw (carA_subset _ hp)]
    simp [typedOddA, carA_subset _ hp, typedParityPayoff, w, C, L]
  have hmutB :
      (∑ p ∈ carB L, ∑ i : Fin 2, (1/2 : ℝ) *
        (typedParityPayoff S T f (mutBL L p,s.2.1,setT s.2.2 p.2 i) -
          typedParityPayoff S T f s)) = B.card * -(w * f C) := by
    rw [← sum_const_on_subset hB]
    apply sum_congr rfl
    intro p hp
    rw [typedParityPayoff_mutB S T f s hw (carB_subset _ hp)]
    simp [typedOddB, carB_subset _ hp, typedParityPayoff, w, C, L]
  unfold stepT
  rw [hcoal, hmutA, hmutB, hrec]
  change _ = 2 * w * (generator ρ f C - cost a b C * f C)
  have hcA : leftCount C = A.card := fromOddIds_leftCount _ _
  have hcB : rightCount C = B.card := fromOddIds_rightCount _ _
  unfold generator cost
  rw [hcA, hcB]
  repeat rw [Fin.sum_univ_succ]
  simp [g, rate, C, typedParityState, fromOddIds]
  ring

end Rhone.Coalescent.BiallelicObservation
