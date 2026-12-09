/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Statistics.SamplingFormulas.AllelicRichnessRarefaction
public import Mathlib.Algebra.Polynomial.Taylor

/-!
# Identification from a complete allelic rarefaction curve

Source: hurlbert1971, p. 581; el_mousadik_petit1996. -/

@[expose] public section

namespace Rhone.Statistics.AllelicRichnessRarefaction

open Finset Polynomial

variable {A B I J : Type*} [Fintype A] [Fintype B] [Fintype I] [Fintype J]
  [DecidableEq I] [DecidableEq J] [DecidableEq A] [DecidableEq B]

private theorem miss_binomials (s : Finset I) (t : Finset J) (y : I → A) (z : J → B)
    (hN : s.card = t.card) (hK : Fintype.card A = Fintype.card B)
    (he : ∀ m (hs : m ≤ s.card) (ht : m ≤ t.card),
      subsetMean s m hs (fun u => ((u.image y).card : ℝ)) =
      subsetMean t m ht (fun v => ((v.image z).card : ℝ))) (m : ℕ) :
    (∑ a : A, ((s.card-alleleCount s y a).choose m : ℝ)) =
      ∑ b : B, ((t.card-alleleCount t z b).choose m : ℝ) := by
  by_cases hs : m ≤ s.card
  · have h := he m hs (hN ▸ hs)
    simp only [expected_allelic_richness,sum_sub_distrib, div_eq_mul_inv, ← sum_mul,sum_const,card_univ,nsmul_eq_mul,
      mul_one,hK,hN,sub_right_inj] at h
    have hn : (t.card.choose m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (hN ▸ hs)).ne'
    rw [hN]
    apply (div_left_inj' hn).mp
    simpa only [div_eq_mul_inv] using h
  · have h' : ¬m ≤ t.card := hN ▸ hs
    have h1 (a : A) : (s.card-alleleCount s y a).choose m = 0 := Nat.choose_eq_zero_of_lt (by omega)
    have h2 (b : B) : (t.card-alleleCount t z b).choose m = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [h1,h2]

omit [DecidableEq A] [DecidableEq B] in
private theorem finite_binomial_moments_identify (p : A → ℕ) (q : B → ℕ)
    (h : ∀ m, (∑ a : A, ((p a).choose m : ℝ)) = ∑ b : B, ((q b).choose m : ℝ)) (k : ℕ) :
    (univ.filter (fun a => p a = k)).card = (univ.filter (fun b => q b = k)).card := by
  classical
  let P := ∑ a : A, (X : ℝ[X]) ^ p a
  let Q := ∑ b : B, (X : ℝ[X]) ^ q b
  have trans : taylor 1 P = taylor 1 Q := by
    ext m
    simpa only [P,Q,map_sum,taylor_X_pow,C_1,finsetSum_coeff,coeff_X_add_one_pow] using h m
  have eq : P = Q := by
    have back := congrArg (taylor (-1 : ℝ)) trans
    simpa using back
  have e := congrArg (fun f : ℝ[X] => f.coeff k) eq
  simp only [P,Q,finsetSum_coeff,coeff_X_pow,Finset.sum_boole] at e
  simp_rw [eq_comm (a := k)] at e
  exact_mod_cast e

theorem curve_identifies_count_histogram (s : Finset I) (t : Finset J) (y : I → A) (z : J → B)
    (hN : s.card = t.card) (hK : Fintype.card A = Fintype.card B)
    (he : ∀ m (hs : m ≤ s.card) (ht : m ≤ t.card),
      subsetMean s m hs (fun u => ((u.image y).card : ℝ)) =
      subsetMean t m ht (fun v => ((v.image z).card : ℝ))) (k : ℕ) :
    (univ.filter (fun a => alleleCount s y a = k)).card =
    (univ.filter (fun b => alleleCount t z b = k)).card := by
  have ha (a : A) : alleleCount s y a ≤ s.card := card_filter_le _ _
  have hb (b : B) : alleleCount t z b ≤ t.card := card_filter_le _ _
  by_cases hk : k ≤ s.card
  · have e := finite_binomial_moments_identify _ _
      (miss_binomials s t y z hN hK he) (s.card-k)
    have ea (a : A) : (s.card-alleleCount s y a = s.card-k) ↔ alleleCount s y a = k := by
      have := ha a; omega
    have eb (b : B) : (t.card-alleleCount t z b = s.card-k) ↔ alleleCount t z b = k := by
      have := hb b; omega
    simpa only [ea,eb] using e
  · have ea (a : A) : alleleCount s y a ≠ k := by have := ha a; omega
    have eb (b : B) : alleleCount t z b ≠ k := by have := hb b; omega
    simp [ea,eb]

theorem curve_identifies_positive_count_histogram (s : Finset I) (t : Finset J)
    (y : I → A) (z : J → B) (hN : s.card = t.card)
    (he : ∀ m (hs : m ≤ s.card) (ht : m ≤ t.card),
      subsetMean s m hs (fun u => ((u.image y).card : ℝ)) =
      subsetMean t m ht (fun v => ((v.image z).card : ℝ))) {k : ℕ} (hk : 0 < k) :
    (univ.filter (fun a => alleleCount s y a = k)).card =
    (univ.filter (fun b => alleleCount t z b = k)).card := by
  classical
  let Y := fun i => (Sum.inl (y i) : A ⊕ B)
  let Z := fun i => (Sum.inr (z i) : A ⊕ B)
  have hY (u : Finset I) : (u.image Y).card = (u.image y).card := by
    rw [show u.image Y = (u.image y).image (Sum.inl : A → A ⊕ B) by rw [image_image]; rfl]
    apply card_image_of_injective
    intro _ _ e; exact Sum.inl.inj e
  have hZ (v : Finset J) : (v.image Z).card = (v.image z).card := by
    rw [show v.image Z = (v.image z).image (Sum.inr : B → A ⊕ B) by rw [image_image]; rfl]
    apply card_image_of_injective
    intro _ _ e; exact Sum.inr.inj e
  have ee := curve_identifies_count_histogram s t Y Z hN rfl (by
    intro m hs ht
    simpa only [hY,hZ] using he m hs ht) k
  have el : (univ.filter fun i : A ⊕ B => alleleCount s Y i = k) =
      (univ.filter fun a => alleleCount s y a = k).map Function.Embedding.inl := by
    ext ab; cases ab <;> simp [alleleCount,Y,mem_map,hk.ne]
    exact ⟨fun h => mem_filter.mpr ⟨mem_univ _,h⟩,fun h => (mem_filter.mp h).2⟩
  have er : (univ.filter fun i : A ⊕ B => alleleCount t Z i = k) =
      (univ.filter fun b => alleleCount t z b = k).map Function.Embedding.inr := by
    ext ab; cases ab <;> simp [alleleCount,Z,mem_map,hk.ne]
    exact ⟨fun h => mem_filter.mpr ⟨mem_univ _,h⟩,fun h => (mem_filter.mp h).2⟩
  simpa only [el,er,card_map] using ee

end Rhone.Statistics.AllelicRichnessRarefaction
