/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.MarkovChain.Structured.StructuredIbd

/-! # Identity by descent with one uniformly replaced copy in each deme -/

@[expose] public section

namespace Rhone.MarkovChain.IslandReplacementIbd

open Finset StructuredIbd

variable {D A : Type} [Fintype D] [DecidableEq D] [DecidableEq A]

def predecessor {n : D → ℕ} (d : D) (victim x : Fin (n d)) (parent : Slot n) : Slot n :=
  if x = victim then parent else ⟨d,x⟩

noncomputable def newbornOldAgreement {n : D → ℕ} (a : D → D → ℝ) (g : Slot n → A)
    (d : D) (p : Slot n) : ℝ :=
  ∑ t, parentMass a (uniformWithin n) d t * labelAgreement g t p

noncomputable def sameDemeIbd {n : D → ℕ} (a : D → D → ℝ) (g : Slot n → A)
    (d : D) (x y : Fin (n d)) : ℝ :=
  (∑ victim : Fin (n d), ∑ parent : Slot n, parentMass a (uniformWithin n) d parent *
    labelAgreement g (predecessor d victim x parent) (predecessor d victim y parent)) / n d

omit [DecidableEq D] in
theorem same_deme_replacement_recursion {n : D → ℕ} (hn : ∀ d, 0 < n d)
    (a : D → D → ℝ) (ha : ∀ d, ∑ j, a d j = 1) (g : Slot n → A)
    (d : D) {x y : Fin (n d)} (hxy : x ≠ y) :
    sameDemeIbd a g d x y =
      ((n d : ℝ) - 2) / (n d : ℝ) * labelAgreement g ⟨d,x⟩ ⟨d,y⟩ +
        newbornOldAgreement a g d ⟨d,y⟩ / (n d : ℝ) + newbornOldAgreement a g d ⟨d,x⟩ / (n d : ℝ) := by
  let w : Slot n → ℝ := parentMass a (uniformWithin n) d
  have hw : ∑ t, w t = 1 := parent_mass_normalized a ha _ (uniform_within_normalized hn) d
  have hTerm (i : Fin (n d)) (p : Slot n) :
      labelAgreement g (predecessor d i x p) (predecessor d i y p) =
        labelAgreement g ⟨d,x⟩ ⟨d,y⟩ +
          (if i = x then labelAgreement g p ⟨d,y⟩ - labelAgreement g ⟨d,x⟩ ⟨d,y⟩ else 0) +
          (if i = y then labelAgreement g p ⟨d,x⟩ - labelAgreement g ⟨d,x⟩ ⟨d,y⟩ else 0) := by
    by_cases hx : i = x
    · subst i
      simp [predecessor, hxy, Ne.symm hxy]
    · by_cases hy : i = y
      · subst i
        simp [predecessor, hxy, labelAgreement, eq_comm]
      · simp [predecessor, hx, hy, Ne.symm hx, Ne.symm hy]
  have hVictims (p : Slot n) :
      (∑ i, labelAgreement g (predecessor d i x p) (predecessor d i y p)) =
        (n d : ℝ) * labelAgreement g ⟨d,x⟩ ⟨d,y⟩ +
          (labelAgreement g p ⟨d,y⟩ - labelAgreement g ⟨d,x⟩ ⟨d,y⟩) +
          (labelAgreement g p ⟨d,x⟩ - labelAgreement g ⟨d,x⟩ ⟨d,y⟩) := by
    simp only [hTerm, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      sum_ite_eq', mem_univ, ite_true]
  unfold sameDemeIbd newbornOldAgreement
  change (∑ v, ∑ p, w p * labelAgreement g (predecessor d v x p)
    (predecessor d v y p)) / (n d : ℝ) = _
  rw [sum_comm]
  simp_rw [← mul_sum, hVictims, mul_add, mul_sub, sum_add_distrib, sum_sub_distrib]
  have hsum (c : ℝ) : (∑ p, w p * c) = c := by rw [← sum_mul, hw, one_mul]
  simp only [hsum]
  change _ = ((n d : ℝ) - 2) / (n d : ℝ) * labelAgreement g ⟨d,x⟩ ⟨d,y⟩ +
    ((∑ p, w p * labelAgreement g p ⟨d,y⟩) / (n d : ℝ)) +
    ((∑ p, w p * labelAgreement g p ⟨d,x⟩) / (n d : ℝ))
  ring

noncomputable def copySourceMass {n : D → ℕ} (a : D → D → ℝ)
    (d : D) (x : Fin (n d)) (s : Slot n) : ℝ :=
  (∑ victim : Fin (n d), ∑ parent : Slot n,
     if predecessor d victim x parent = s then parentMass a (uniformWithin n) d parent else 0) / n d

theorem copy_source_mass {n : D → ℕ} (hn : ∀ d, 0 < n d)
    (a : D → D → ℝ) (ha : ∀ d, ∑ j, a d j = 1) (d : D) (x : Fin (n d)) (s : Slot n) :
    copySourceMass a d x s =
      (1 - 1 / (n d : ℝ)) * (if (⟨d,x⟩ : Slot n) = s then 1 else 0) +
        parentMass a (uniformWithin n) d s / (n d : ℝ) := by
  have hw := parent_mass_normalized a ha _ (uniform_within_normalized hn) d
  have hnd : (n d : ℝ) ≠ 0 := by exact_mod_cast (hn d).ne'
  have h (v : Fin (n d)) :
      (∑ parent : Slot n, if predecessor d v x parent = s
        then parentMass a (uniformWithin n) d parent else 0) =
        if v = x then parentMass a (uniformWithin n) d s
        else if (⟨d,x⟩ : Slot n) = s then 1 else 0 := by
    by_cases hv : v = x
    · subst v
      simp [predecessor]
    · by_cases hs : (⟨d,x⟩ : Slot n) = s <;> simp [predecessor, hv, Ne.symm hv, hs, hw]
  unfold copySourceMass
  simp_rw [h]
  rw [← add_sum_erase _ _ (mem_univ x)]
  simp only [ite_true]
  have hsum : (∑ v ∈ univ.erase x, if v = x then parentMass a (uniformWithin n) d s
      else if (⟨d,x⟩ : Slot n) = s then 1 else 0) =
      (n d - 1 : ℕ) * (if (⟨d,x⟩ : Slot n) = s then (1 : ℝ) else 0) := by
    calc
      _ = ∑ _v ∈ univ.erase x, if (⟨d,x⟩ : Slot n) = s then (1 : ℝ) else 0 :=
        sum_congr rfl fun v hv => ite_eq_right (mem_erase.mp hv).1
      _ = _ := by simp [card_erase_of_mem]
  rw [hsum, Nat.cast_sub (hn d), Nat.cast_one]
  field_simp
  ring

theorem copy_source_integral {n : D → ℕ} (hn : ∀ d, 0 < n d)
    (a : D → D → ℝ) (ha : ∀ d, ∑ j, a d j = 1) (d : D) (x : Fin (n d))
    (f : Slot n → ℝ) :
    (∑ s, copySourceMass a d x s * f s) =
      (1 - 1 / (n d : ℝ)) * f ⟨d,x⟩ +
        (∑ s, parentMass a (uniformWithin n) d s * f s) / (n d : ℝ) := by
  simp_rw [copy_source_mass hn a ha d x, add_mul, mul_assoc, ite_mul, one_mul, zero_mul,
    sum_add_distrib, ← mul_sum, sum_ite_eq, mem_univ, ite_true, div_eq_mul_inv]
  congr 1
  rw [sum_mul]
  exact sum_congr rfl fun p _ => by ring

noncomputable def differentDemeIbd {n : D → ℕ} (a : D → D → ℝ) (g : Slot n → A)
    (d e : D) (x : Fin (n d)) (y : Fin (n e)) : ℝ :=
  ∑ s, ∑ t, copySourceMass a d x s * copySourceMass a e y t * labelAgreement g s t

theorem cross_deme_replacement_recursion {n : D → ℕ} (hn : ∀ d, 0 < n d)
    (a : D → D → ℝ) (ha : ∀ d, ∑ j, a d j = 1) (g : Slot n → A)
    (d e : D) (_hde : d ≠ e) (x : Fin (n d)) (y : Fin (n e)) :
    differentDemeIbd a g d e x y =
      (1 - 1 / (n d : ℝ)) * (1 - 1 / (n e : ℝ)) * labelAgreement g ⟨d,x⟩ ⟨e,y⟩ +
        (1 / (n d : ℝ)) * (1 - 1 / (n e : ℝ)) * newbornOldAgreement a g d ⟨e,y⟩ +
        (1 - 1 / (n d : ℝ)) * (1 / (n e : ℝ)) * newbornOldAgreement a g e ⟨d,x⟩ +
        (1 / (n d : ℝ)) * (1 / (n e : ℝ)) * pairIbd a (uniformWithin n) g d e := by
  have hSym (s t : Slot n) : labelAgreement g s t = labelAgreement g t s := by
    by_cases h : g s = g t <;> simp [labelAgreement, h, eq_comm]
  unfold differentDemeIbd
  simp_rw [mul_assoc, ← mul_sum]
  rw [copy_source_integral hn a ha d x]
  simp_rw [copy_source_integral hn a ha e y]
  simp_rw [mul_add, sum_add_distrib]
  have hs (c : ℝ) :
      (∑ s, parentMass a (uniformWithin n) d s * (c * labelAgreement g s ⟨e,y⟩)) =
        c * newbornOldAgreement a g d ⟨e,y⟩ := by
    unfold newbornOldAgreement
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  have hP :
      (∑ s, parentMass a (uniformWithin n) d s *
        ((∑ t, parentMass a (uniformWithin n) e t * labelAgreement g s t) / (n e : ℝ))) =
      pairIbd a (uniformWithin n) g d e / (n e : ℝ) := by
    unfold pairIbd
    simp_rw [mul_assoc, ← mul_sum, div_eq_mul_inv]
    rw [sum_mul]
    exact sum_congr rfl fun _ _ => by ring
  rw [hs, hP]
  have hG : (∑ t, parentMass a (uniformWithin n) e t * labelAgreement g ⟨d,x⟩ t) =
      newbornOldAgreement a g e ⟨d,x⟩ := by
    unfold newbornOldAgreement
    exact sum_congr rfl fun t _ => by rw [hSym ⟨d,x⟩ t]
  rw [hG]
  ring

end Rhone.MarkovChain.IslandReplacementIbd
