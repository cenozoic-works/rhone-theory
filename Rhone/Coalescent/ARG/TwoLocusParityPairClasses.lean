/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.ARG.TwoLocusParityProjection
public import Mathlib.Data.Nat.Choose.Cast

/-! # Ordered coalescence class counts for the two-locus parity generator -/

@[expose] public section

namespace Rhone.Coalescent.ParityCount

open Finset

variable {α : Type*} [DecidableEq α]

private theorem sum_ordered_indicator (L : Finset α) (P Q : α → Prop)
    [DecidablePred P] [DecidablePred Q] :
    (∑ p ∈ L, ∑ q ∈ L.erase p, if P p ∧ Q q then (1 : ℝ) else 0) =
      ∑ p ∈ L.filter P, (((L.filter Q).erase p).card : ℝ) := by
  rw [sum_filter]
  apply sum_congr rfl
  intro p _
  by_cases hp : P p
  · simp only [hp, true_and, ite_true]
    rw [← filter_erase, card_eq_sum_ones, Nat.cast_sum]
    simp
  · simp [hp]

private theorem sum_ordered_indicator_diag (L : Finset α) (P : α → Prop)
    [DecidablePred P] :
    (∑ p ∈ L, ∑ q ∈ L.erase p, if P p ∧ P q then (1 : ℝ) else 0) =
      2 * ((L.filter P).card.choose 2 : ℝ) := by
  rw [sum_ordered_indicator]
  calc
    (∑ p ∈ L.filter P, (((L.filter P).erase p).card : ℝ)) =
        (L.filter P).card * (((L.filter P).card - 1 : ℕ) : ℝ) := by
      calc
        _ = (∑ _p ∈ L.filter P, ((((L.filter P).card - 1 : ℕ)) : ℝ)) := by
          apply sum_congr rfl
          intro p hp
          rw [card_erase_of_mem hp]
        _ = _ := by rw [sum_const, nsmul_eq_mul]
    _ = _ := by
      rw [Nat.cast_choose_two]
      cases h : (L.filter P).card with
      | zero => simp
      | succ k => simp [Nat.cast_add]; ring

private theorem sum_ordered_indicator_off (L : Finset α) (P Q : α → Prop)
    [DecidablePred P] [DecidablePred Q] (h : ∀ x, P x → ¬ Q x) :
    (∑ p ∈ L, ∑ q ∈ L.erase p, if P p ∧ Q q then (1 : ℝ) else 0) =
      (L.filter P).card * (L.filter Q).card := by
  rw [sum_ordered_indicator]
  calc
    (∑ p ∈ L.filter P, (((L.filter Q).erase p).card : ℝ)) =
        ∑ _p ∈ L.filter P, ((L.filter Q).card : ℝ) := by
      apply sum_congr rfl
      intro p hp
      rw [erase_eq_of_notMem (fun hq => h p (mem_filter.mp hp).2 (mem_filter.mp hq).2)]
    _ = _ := by rw [sum_const, nsmul_eq_mul]

private theorem sum_mixed_class (L : Finset α) (τ : α → CarrierTag)
    (u v : CarrierTag) (huv : u ≠ v) :
    (∑ p ∈ L, ∑ q ∈ L.erase p,
      if (τ p = u ∧ τ q = v) ∨ (τ p = v ∧ τ q = u) then (1 : ℝ) else 0) =
      2 * (L.filter (fun p => τ p = u)).card * (L.filter (fun p => τ p = v)).card := by
  calc
    _ = (∑ p ∈ L, ∑ q ∈ L.erase p, if τ p = u ∧ τ q = v then (1 : ℝ) else 0) +
        (∑ p ∈ L, ∑ q ∈ L.erase p, if τ p = v ∧ τ q = u then (1 : ℝ) else 0) := by
      simp_rw [← sum_add_distrib]
      apply sum_congr rfl
      intro p _
      apply sum_congr rfl
      intro q _
      by_cases h₁ : τ p = u ∧ τ q = v
      · simp [h₁.1, h₁.2, huv]
      · by_cases h₂ : τ p = v ∧ τ q = u
        · simp [h₂.1, h₂.2, huv]
        · simp only [h₁, h₂, or_self, ite_false, add_zero]
    _ = _ := by
      rw [sum_ordered_indicator_off L _ _ (fun x h₁ h₂ => huv (h₁.symm.trans h₂)),
        sum_ordered_indicator_off L _ _ (fun x h₁ h₂ => huv (h₂.symm.trans h₁))]
      ring

private theorem class_indicator (τ σ : CarrierTag) (j : Fin 7) :
    (coalitionClass τ σ = some j) ↔
      match j with
      | 0 => τ = (true, false) ∧ σ = (true, false)
      | 1 => τ = (false, true) ∧ σ = (false, true)
      | 2 => τ = (true, true) ∧ σ = (true, true)
      | 3 => (τ = (true, false) ∧ σ = (false, true)) ∨
          (τ = (false, true) ∧ σ = (true, false))
      | 4 => (τ = (true, false) ∧ σ = (true, true)) ∨
          (τ = (true, true) ∧ σ = (true, false))
      | 5 => (τ = (false, true) ∧ σ = (true, true)) ∨
          (τ = (true, true) ∧ σ = (false, true))
      | 6 => False := by
  obtain ⟨a,b⟩ := τ
  obtain ⟨c,d⟩ := σ
  cases a <;> cases b <;> cases c <;> cases d <;> fin_cases j <;> decide

theorem sum_ordered_coalitionClass (L A B : Finset α) (hA : A ⊆ L) (hB : B ⊆ L)
    (j : Fin 7) :
    (∑ p ∈ L, ∑ q ∈ L.erase p,
      if coalitionClass (carrierTag A B p) (carrierTag A B q) = some j then (1 : ℝ) else 0) =
      2 * rate 0 (fromOddIds A B) j := by
  have filter_class (t : CarrierTag) (ht : t ≠ (false, false)) :
      L.filter (fun p => carrierTag A B p = t) = carriersOfTag A B t := by
    ext p
    rw [mem_filter, mem_carriersOfTag_iff ht]
    refine ⟨And.right, fun h => ⟨?_,h⟩⟩
    by_contra hn
    apply ht
    have hna : p ∉ A := fun ha => hn (hA ha)
    have hnb : p ∉ B := fun hb => hn (hB hb)
    simpa [carrierTag, hna, hnb] using h.symm
  fin_cases j
  · simp only [class_indicator]
    rw [sum_ordered_indicator_diag, filter_class _ (by decide), carriersOfTag_left]
    rfl
  · simp only [class_indicator]
    rw [sum_ordered_indicator_diag, filter_class _ (by decide), carriersOfTag_right]
    rfl
  · simp only [class_indicator]
    rw [sum_ordered_indicator_diag, filter_class _ (by decide), carriersOfTag_shared]
    rfl
  · simp only [class_indicator]
    rw [sum_mixed_class L _ _ _ (by decide), filter_class _ (by decide),
      filter_class _ (by decide), carriersOfTag_left, carriersOfTag_right]
    simp only [rate, fromOddIds]
    ring
  · simp only [class_indicator]
    rw [sum_mixed_class L _ _ _ (by decide), filter_class _ (by decide),
      filter_class _ (by decide), carriersOfTag_left, carriersOfTag_shared]
    simp only [rate, fromOddIds]
    ring
  · simp only [class_indicator]
    rw [sum_mixed_class L _ _ _ (by decide), filter_class _ (by decide),
      filter_class _ (by decide), carriersOfTag_right, carriersOfTag_shared]
    simp only [rate, fromOddIds]
    ring
  · simp [class_indicator, rate]

theorem sum_ordered_coalitionWeight (L A B : Finset α) (hA : A ⊆ L) (hB : B ⊆ L)
    (g : Fin 7 → ℝ) :
    (∑ p ∈ L, ∑ q ∈ L.erase p,
      (coalitionClass (carrierTag A B p) (carrierTag A B q)).elim 0 g) =
      ∑ j : Fin 7, (2 * rate 0 (fromOddIds A B) j) * g j := by
  calc
    _ = ∑ p ∈ L, ∑ q ∈ L.erase p, ∑ j : Fin 7,
        (if coalitionClass (carrierTag A B p) (carrierTag A B q) = some j then
          (1 : ℝ) else 0) * g j := by
      apply sum_congr rfl
      intro p _
      apply sum_congr rfl
      intro q _
      cases h : coalitionClass (carrierTag A B p) (carrierTag A B q) with
      | none => simp
      | some j =>
        simp [ite_mul, eq_comm (a := j)]
    _ = _ := by
      conv_lhs =>
        enter [2, p]
        rw [sum_comm]
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      simp_rw [← sum_mul]
      rw [sum_ordered_coalitionClass L A B hA hB]

end Rhone.Coalescent.ParityCount
