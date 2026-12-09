/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.MarkovChain.InbreedingEffectiveSampling

/-! # One-generation identity by descent across finite deme classes -/

@[expose] public section

namespace Rhone.MarkovChain.StructuredIbd

open Finset EffectiveSize

variable {D A : Type} [Fintype D] [DecidableEq D] [DecidableEq A]

abbrev Slot (n : D → ℕ) := Σ d, Fin (n d)

noncomputable def symmetricMigration (m : ℝ) (i j : D) : ℝ :=
  if i = j then 1 - m else m / (Fintype.card D - 1 : ℕ)

theorem symmetric_migration_probability (hd : 2 ≤ Fintype.card D) {m : ℝ}
    (h0 : 0 ≤ m) (h1 : m ≤ 1) (i : D) :
    (∀ j, 0 ≤ symmetricMigration m i j) ∧ ∑ j, symmetricMigration m i j = 1 := by
  constructor
  · intro j
    unfold symmetricMigration
    split_ifs
    · exact sub_nonneg.mpr h1
    · positivity
  · have hd' : ((Fintype.card D - 1 : ℕ) : ℝ) ≠ 0 := by
      exact_mod_cast (show Fintype.card D - 1 ≠ 0 by omega)
    rw [← add_sum_erase _ _ (mem_univ i)]
    unfold symmetricMigration
    simp only [ite_true]
    have hsum : (∑ j ∈ univ.erase i,
        if i = j then 1 - m else m / (Fintype.card D - 1 : ℕ)) =
        (Fintype.card D - 1 : ℕ) * (m / ((Fintype.card D - 1 : ℕ) : ℝ)) := by
      calc
        _ = ∑ _j ∈ univ.erase i, m / ((Fintype.card D - 1 : ℕ) : ℝ) :=
          sum_congr rfl fun j hj => ite_eq_right (Ne.symm (mem_erase.mp hj).1)
        _ = _ := by simp [card_erase_of_mem]
    rw [hsum]
    field_simp
    ring

noncomputable def parentMass {n : D → ℕ} (a : D → D → ℝ)
    (w : ∀ d, Fin (n d) → ℝ) (i : D) (p : Slot n) : ℝ := a i p.1 * w p.1 p.2

omit [DecidableEq D] in
theorem parent_mass_normalized {n : D → ℕ} (a : D → D → ℝ)
    (ha : ∀ i, ∑ j, a i j = 1) (w : ∀ d, Fin (n d) → ℝ)
    (hw : ∀ d, ∑ j, w d j = 1) (i : D) :
    ∑ p, parentMass a w i p = 1 := by
  rw [Fintype.sum_sigma]
  simp [parentMass, ← mul_sum, hw, ha]

omit [Fintype D] [DecidableEq D] in
theorem parent_mass_nonnegative {n : D → ℕ} {a : D → D → ℝ}
    (ha : ∀ i j, 0 ≤ a i j) {w : ∀ d, Fin (n d) → ℝ} (hw : ∀ d j, 0 ≤ w d j)
    (i : D) (p : Slot n) : 0 ≤ parentMass a w i p :=
  mul_nonneg (ha _ _) (hw _ _)

noncomputable def labelAgreement {n : D → ℕ} (g : Slot n → A) (p q : Slot n) : ℝ :=
  if g p = g q then 1 else 0

noncomputable def pairIbd {n : D → ℕ} (a : D → D → ℝ)
    (w : ∀ d, Fin (n d) → ℝ) (g : Slot n → A) (i j : D) : ℝ :=
  ∑ p, ∑ q, parentMass a w i p * parentMass a w j q * labelAgreement g p q

noncomputable def sameParentMass {n : D → ℕ} (a : D → D → ℝ)
    (w : ∀ d, Fin (n d) → ℝ) (i j : D) : ℝ :=
  ∑ p, parentMass a w i p * parentMass a w j p

noncomputable def distinctParentIbd {n : D → ℕ} (a : D → D → ℝ)
    (w : ∀ d, Fin (n d) → ℝ) (g : Slot n → A) (i j : D) : ℝ :=
  ∑ p, ∑ q, if p ≠ q then parentMass a w i p * parentMass a w j q * labelAgreement g p q else 0

theorem split_parent_identity {n : D → ℕ} (a : D → D → ℝ)
    (w : ∀ d, Fin (n d) → ℝ) (g : Slot n → A) (i j : D) :
    pairIbd a w g i j = sameParentMass a w i j + distinctParentIbd a w g i j := by
  unfold pairIbd sameParentMass distinctParentIbd
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  rw [show parentMass a w i p * parentMass a w j p =
      ∑ q : Slot n, if p = q then parentMass a w i p * parentMass a w j q else 0 by simp]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun q _ => by
    by_cases hpq : p = q
    · subst q
      simp [labelAgreement]
    · simp [hpq]

noncomputable def uniformWithin (n : D → ℕ) (d : D) (_ : Fin (n d)) : ℝ :=
  1 / n d

omit [Fintype D] [DecidableEq D] in
theorem uniform_within_normalized {n : D → ℕ} (hn : ∀ d, 0 < n d) (d : D) :
    ∑ p, uniformWithin n d p = 1 := by
  unfold uniformWithin
  have hn' : (n d : ℝ) ≠ 0 := by exact_mod_cast (hn d).ne'
  simp [hn']

noncomputable def selectedWithin {n : D → ℕ} (fitness : Slot n → ℝ) (d : D)
    (p : Fin (n d)) : ℝ :=
  fitness ⟨d,p⟩ / ∑ q : Fin (n d), fitness ⟨d,q⟩

omit [Fintype D] [DecidableEq D] in
theorem selected_within_probability {n : D → ℕ} (hn : ∀ d, 0 < n d) (fitness : Slot n → ℝ)
    (hf : ∀ p, 0 < fitness p) (d : D) :
    (∀ p, 0 ≤ selectedWithin fitness d p) ∧ ∑ p, selectedWithin fitness d p = 1 := by
  let p : Fin (n d) := ⟨0, hn d⟩
  have hden : 0 < ∑ q : Fin (n d), fitness ⟨d,q⟩ := by
    exact (hf ⟨d,p⟩).trans_le
      (Finset.single_le_sum (fun q _ => (hf ⟨d,q⟩).le) (mem_univ p))
  unfold selectedWithin
  refine ⟨fun q => div_nonneg (hf _).le hden.le, ?_⟩
  simp_rw [div_eq_mul_inv]
  rw [← sum_mul, mul_inv_cancel₀ hden.ne']

noncomputable def sourceIbd {n : D → ℕ} (w : ∀ d, Fin (n d) → ℝ) (g : Slot n → A)
    (u v : D) : ℝ :=
  ∑ p : Fin (n u), ∑ q : Fin (n v), w u p * w v q * labelAgreement g ⟨u,p⟩ ⟨v,q⟩

omit [DecidableEq D] in
theorem source_class_expansion {n : D → ℕ} (a : D → D → ℝ)
    (w : ∀ d, Fin (n d) → ℝ) (g : Slot n → A) (i j : D) :
    pairIbd a w g i j = ∑ u, ∑ v, a i u * a j v * sourceIbd w g u v := by
  unfold pairIbd sourceIbd
  simp_rw [Fintype.sum_sigma, parentMass]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  simp only [mul_sum]
  exact sum_congr rfl fun p _ => sum_congr rfl fun q _ => by ring

private theorem offspring_size_one (N : ℕ) (hN : N = 1) (g : Fin N → A) :
    offspringCopyIbd N g = 1 := by
  subst N
  have h (ab : Fin 1 × Fin 1) : ab.1 = ab.2 := Subsingleton.elim _ _
  simp [offspringCopyIbd, uniformCopyPairMass, h]

omit [Fintype D] [DecidableEq D] in
theorem same_source_uniform {n : D → ℕ} (g : Slot n → A) (u : D) (hn : 0 < n u) :
    sourceIbd (uniformWithin n) g u u =
      1 / (n u : ℝ) + (1 - 1 / (n u : ℝ)) * distinctCopyIbd (n u) (fun p => g ⟨u,p⟩) := by
  have hEq : sourceIbd (uniformWithin n) g u u =
      offspringCopyIbd (n u) (fun p => g ⟨u,p⟩) := by
    unfold sourceIbd offspringCopyIbd
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
    by_cases h : g ⟨u,p⟩ = g ⟨u,q⟩
    · simp [h, uniformWithin, labelAgreement, uniformCopyPairMass, div_eq_mul_inv, pow_two]
    · simp [h, labelAgreement]
  rw [hEq]
  by_cases h : 2 ≤ n u
  · exact offspring_copy_ibd_recursion (n u) h _
  · have h1 : n u = 1 := by omega
    have hdiv : (1 : ℝ) / n u = 1 := by simp [h1]
    rw [offspring_size_one _ h1 _, hdiv, sub_self, zero_mul, add_zero]

noncomputable def distinctSourceIbd {n : D → ℕ} (g : Slot n → A) (u v : D) : ℝ :=
  if u = v then distinctCopyIbd (n u) (fun p => g ⟨u,p⟩)
  else sourceIbd (uniformWithin n) g u v

noncomputable def sourceCoincidence (n : D → ℕ) (u v : D) : ℝ :=
  if u = v then 1 / n u else 0

omit [Fintype D] in
theorem uniform_source_identity {n : D → ℕ} (hn : ∀ u, 0 < n u) (g : Slot n → A) (u v : D) :
    sourceIbd (uniformWithin n) g u v =
      sourceCoincidence n u v + (1 - sourceCoincidence n u v) * distinctSourceIbd g u v := by
  by_cases h : u = v
  · subst v
    simpa [sourceCoincidence, distinctSourceIbd] using same_source_uniform g u (hn u)
  · simp [sourceCoincidence, distinctSourceIbd, h]

noncomputable def newbornPairIbd {n children : D → ℕ} (a : D → D → ℝ)
    (w : ∀ d, Fin (n d) → ℝ) (g : Slot n → A) (x y : Slot children) : ℝ :=
  pairIbd a w g x.1 y.1

theorem resized_class_recursion {n children : D → ℕ} (hn : ∀ u, 0 < n u) (a : D → D → ℝ)
    (g : Slot n → A) (x y : Slot children) :
    newbornPairIbd a (uniformWithin n) g x y =
      ∑ u, ∑ v, a x.1 u * a y.1 v *
        (sourceCoincidence n u v + (1 - sourceCoincidence n u v) * distinctSourceIbd g u v) := by
  rw [newbornPairIbd, source_class_expansion]
  simp_rw [uniform_source_identity hn]

theorem resized_island_recursion {n children : D → ℕ} (hn : ∀ u, 0 < n u)
    (m : ℝ) (g : Slot n → A) (x y : Slot children) :
    newbornPairIbd (symmetricMigration m) (uniformWithin n) g x y =
      ∑ u, ∑ v, symmetricMigration m x.1 u * symmetricMigration m y.1 v *
        (sourceCoincidence n u v + (1 - sourceCoincidence n u v) * distinctSourceIbd g u v) :=
  resized_class_recursion hn _ g x y

theorem selected_newborn_recursion {n children : D → ℕ} (a : D → D → ℝ)
    (fitness : Slot n → ℝ) (g : Slot n → A) (x y : Slot children) :
    newbornPairIbd a (selectedWithin fitness) g x y =
      sameParentMass a (selectedWithin fitness) x.1 y.1 +
        distinctParentIbd a (selectedWithin fitness) g x.1 y.1 :=
  split_parent_identity a _ g _ _

abbrev DistinctPair (children : D → ℕ) :=
  {xy : Slot children × Slot children // xy.1 ≠ xy.2}

noncomputable def meanNewbornIbd {n children : D → ℕ} (a : D → D → ℝ)
    (w : ∀ d, Fin (n d) → ℝ) (g : Slot n → A) : ℝ :=
  (∑ xy : DistinctPair children, newbornPairIbd a w g xy.val.1 xy.val.2) /
    Fintype.card (DistinctPair children)

theorem selected_frame_recursion {n children : D → ℕ} (a : D → D → ℝ)
    (fitness : Slot n → ℝ) (g : Slot n → A) :
    meanNewbornIbd (children := children) a (selectedWithin fitness) g =
      (∑ xy : DistinctPair children, (sameParentMass a (selectedWithin fitness) xy.val.1.1 xy.val.2.1 +
        distinctParentIbd a (selectedWithin fitness) g xy.val.1.1 xy.val.2.1)) /
        Fintype.card (DistinctPair children) := by
  simp only [meanNewbornIbd, selected_newborn_recursion]

noncomputable def freshLabel {n children : D → ℕ} (g : Slot n → A) (x : Slot children)
    (p : Slot n) (mutated : Bool) : Sum A (Slot children) :=
  if mutated then Sum.inr x else Sum.inl (g p)

noncomputable def mutationMass (u : ℝ) (b : Bool) : ℝ := if b then u else 1 - u

theorem mutation_mass_probability {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) :
    (∀ b, 0 ≤ mutationMass u b) ∧ (∑ b, mutationMass u b) = 1 := by
  constructor
  · intro b
    cases b <;> simp [mutationMass, h0, sub_nonneg.mpr h1]
  · simp [mutationMass]

noncomputable def mutationNewbornIbd {n children : D → ℕ} (a : D → D → ℝ)
    (g : Slot n → A) (u : ℝ) (x y : Slot children) : ℝ :=
  ∑ p, ∑ q, parentMass a (uniformWithin n) x.1 p * parentMass a (uniformWithin n) y.1 q *
    (∑ b : Bool, ∑ c : Bool, mutationMass u b * mutationMass u c *
      (if freshLabel g x p b = freshLabel g y q c then 1 else 0))

theorem mutated_class_recursion {n children : D → ℕ} (a : D → D → ℝ)
    (g : Slot n → A) (u : ℝ) {x y : Slot children} (hxy : x ≠ y) :
    mutationNewbornIbd a g u x y = (1 - u)^2 * newbornPairIbd a (uniformWithin n) g x y := by
  have h (p q : Slot n) :
      (∑ b : Bool, ∑ c : Bool, mutationMass u b * mutationMass u c *
        (if freshLabel g x p b = freshLabel g y q c then 1 else 0)) =
        (1 - u)^2 * labelAgreement g p q := by
    by_cases hpq : g p = g q <;>
      simp [freshLabel, mutationMass, labelAgreement, hpq, hxy, pow_two]
  simp only [mutationNewbornIbd, newbornPairIbd, pairIbd, h, mul_sum]
  exact sum_congr rfl fun p _ => sum_congr rfl fun q _ => by ring

theorem mutated_frame_recursion {n children : D → ℕ} (a : D → D → ℝ)
    (g : Slot n → A) (u : ℝ) :
    (∑ xy : DistinctPair children, mutationNewbornIbd a g u xy.val.1 xy.val.2) /
        Fintype.card (DistinctPair children) =
      (1 - u)^2 * meanNewbornIbd (children := children) a (uniformWithin n) g := by
  rw [meanNewbornIbd, ← mul_div_assoc, mul_sum]
  congr 1
  exact sum_congr rfl fun xy _ => mutated_class_recursion a g u xy.property

noncomputable def markerParentMass {L : Type} [Fintype L] [DecidableEq L] {n : D → ℕ}
    (a : D → D → ℝ) (w : ∀ d, Fin (n d) → ℝ) (ρ : Finset L → ℝ)
    (k : D) (l : L) (p : Slot n) : ℝ :=
  ∑ mask, ρ mask * ∑ p₁ : Slot n, ∑ p₂ : Slot n,
    parentMass a w k p₁ * parentMass a w k p₂ *
      (if (if l ∈ mask then p₁ else p₂) = p then 1 else 0)

theorem marker_parent_marginal {L : Type} [Fintype L] [DecidableEq L] {n : D → ℕ}
    (a : D → D → ℝ) (ha : ∀ i, ∑ j, a i j = 1) (w : ∀ d, Fin (n d) → ℝ)
    (hw : ∀ i, ∑ j, w i j = 1) (ρ : Finset L → ℝ) (hρ : ∑ mask, ρ mask = 1)
    (k : D) (l : L) (p : Slot n) :
    markerParentMass a w ρ k l p = parentMass a w k p := by
  have hmass := parent_mass_normalized a ha w hw k
  have hterm (mask : Finset L) :
      (∑ p₁ : Slot n, ∑ p₂ : Slot n, parentMass a w k p₁ * parentMass a w k p₂ *
        (if (if l ∈ mask then p₁ else p₂) = p then 1 else 0)) = parentMass a w k p := by
    by_cases hl : l ∈ mask
    · simp only [hl, ite_true]
      rw [sum_comm]
      simp [mul_ite, ← mul_sum, hmass]
    · simp [hl, mul_ite, ← sum_mul, hmass]
  simp only [markerParentMass, hterm, ← sum_mul, hρ, one_mul]

noncomputable def linkedNewbornMarkerIbd {L : Type} [Fintype L] [DecidableEq L]
    {n children : D → ℕ} (a : D → D → ℝ) (g : Slot n → A) (ρ : Finset L → ℝ)
    (l : L) (x y : Slot children) : ℝ :=
  ∑ p, ∑ q, markerParentMass a (uniformWithin n) ρ x.1 l p *
    markerParentMass a (uniformWithin n) ρ y.1 l q * labelAgreement g p q

theorem linked_marker_recursion {L : Type} [Fintype L] [DecidableEq L] {n children : D → ℕ}
    (a : D → D → ℝ) (ha : ∀ i, ∑ j, a i j = 1) (hn : ∀ i, 0 < n i)
    (g : Slot n → A) (ρ : Finset L → ℝ) (hρ : ∑ mask, ρ mask = 1)
    (l : L) (x y : Slot children) :
    linkedNewbornMarkerIbd a g ρ l x y = newbornPairIbd a (uniformWithin n) g x y := by
  simp only [linkedNewbornMarkerIbd, newbornPairIbd, pairIbd,
    marker_parent_marginal a ha _ (uniform_within_normalized hn) ρ hρ]

theorem two_marker_recursion {n children : D → ℕ}
    (a : D → D → ℝ) (ha : ∀ i, ∑ j, a i j = 1) (hn : ∀ i, 0 < n i)
    (g : Slot n → A) (ρ : Finset (Fin 2) → ℝ) (hρ : ∑ mask, ρ mask = 1)
    (l : Fin 2) (x y : Slot children) :
    linkedNewbornMarkerIbd a g ρ l x y = newbornPairIbd a (uniformWithin n) g x y :=
  linked_marker_recursion a ha hn g ρ hρ l x y

theorem multi_marker_recursion {K : ℕ} {n children : D → ℕ}
    (a : D → D → ℝ) (ha : ∀ i, ∑ j, a i j = 1) (hn : ∀ i, 0 < n i)
    (g : Slot n → A) (ρ : Finset (Fin (K + 3)) → ℝ) (hρ : ∑ mask, ρ mask = 1)
    (l : Fin (K + 3)) (x y : Slot children) :
    linkedNewbornMarkerIbd a g ρ l x y = newbornPairIbd a (uniformWithin n) g x y :=
  linked_marker_recursion a ha hn g ρ hρ l x y

end Rhone.MarkovChain.StructuredIbd
