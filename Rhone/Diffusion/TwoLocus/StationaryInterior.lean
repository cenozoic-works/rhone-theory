/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.TwoLocusMoran
public import Rhone.Diffusion.TwoLocusStationary

/-! # Positive stationary mass in the two-locus simplex interior -/

@[expose] public section

namespace Rhone.Diffusion

open Finset MeasureTheory MvPolynomial Set Filter

variable {KA KB : ℕ}

private theorem pderiv_prod_X {G : Type*} [DecidableEq G] (S : Finset G) (g : G) :
    pderiv g (∏ h ∈ S, (X h : MvPolynomial G ℝ)) =
      if g ∈ S then ∏ h ∈ S.erase g, X h else 0 := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [prod_insert ha, Derivation.leibniz, ih]
    by_cases hga : g = a
    · subst g
      simp [ha]
    · simp only [pderiv_X_of_ne (Ne.symm hga), smul_eq_mul, mul_zero, add_zero]
      by_cases hg : g ∈ S
      · have ha' : a ∉ S.erase g := fun h => ha (mem_of_mem_erase h)
        simp [hg, hga, erase_insert_of_ne (Ne.symm hga), prod_insert ha']
      · simp [hg, hga]

private theorem eval_pderiv_prod_X {G : Type*} [DecidableEq G] (S : Finset G)
    (x : G → ℝ) (g : G) :
    eval x (pderiv g (∏ h ∈ S, X h)) = if g ∈ S then ∏ h ∈ S.erase g, x h else 0 := by
  rw [pderiv_prod_X]
  split_ifs <;> simp

private theorem eval_pderiv_pderiv_prod_X_self {G : Type*} (S : Finset G)
    (x : G → ℝ) (g : G) :
    eval x (pderiv g (pderiv g (∏ h ∈ S, X h))) = 0 := by
  classical
  rw [pderiv_prod_X]
  split_ifs with hg
  · simp [eval_pderiv_prod_X]
  · simp

private theorem eval_pderiv_pderiv_prod_X_mul_eq_zero {G : Type*} (S : Finset G)
    (x : G → ℝ) (hp : ∏ h ∈ S, x h = 0) (g h : G) :
    x g * (x h * eval x (pderiv g (pderiv h (∏ r ∈ S, X r)))) = 0 := by
  classical
  rw [pderiv_prod_X]
  split_ifs with hh
  · rw [eval_pderiv_prod_X]
    split_ifs with hg
    · calc
        _ = x h * (x g * ∏ r ∈ (S.erase h).erase g, x r) := by ring
        _ = x h * ∏ r ∈ S.erase h, x r :=
          congrArg (x h * ·) (Finset.mul_prod_erase _ _ hg)
        _ = _ := (Finset.mul_prod_erase _ _ hh).trans hp
    · simp
  · simp

private theorem eval_drift_pos_of_adjacent
    {θA θB ρ : ℝ} (hA : 0 < θA) (hB : 0 < θB) (hρ : 0 ≤ ρ)
    (πA : Fin KA → ℝ) (πB : Fin KB → ℝ)
    (i₀ : Fin KA) (σ : ℝ) (x : gameteSimplex KA KB) (g h : Fin KA × Fin KB)
    (hπAg : 0 < πA g.1) (hπBg : 0 < πB g.2)
    (hg : x.val g = 0) (hh : 0 < x.val h) (hnear : g.1 = h.1 ∨ g.2 = h.2) :
    0 < eval x.val (twoLocusDrift θA θB ρ πA πB i₀ σ g) := by
  have hXA : 0 ≤ ∑ j, x.val (g.1, j) := sum_nonneg fun j _ => x.property.1 _
  have hXB : 0 ≤ ∑ i, x.val (i, g.2) := sum_nonneg fun i _ => x.property.1 _
  have he : eval x.val (twoLocusDrift θA θB ρ πA πB i₀ σ g) =
      θA * (πA g.1 * ∑ i, x.val (i, g.2)) +
      θB * (πB g.2 * ∑ j, x.val (g.1, j)) +
      ρ * ((∑ j, x.val (g.1, j)) * ∑ i, x.val (i, g.2)) := by
    rcases g with ⟨i, j⟩
    simp only [twoLocusDrift, map_add, map_mul, eval_neutralDrift, eval_C, eval_X, hg,
      sub_zero, zero_mul, mul_zero, add_zero, margA, margB, map_sum]
  rw [he]
  have hr : 0 ≤ ρ * ((∑ j, x.val (g.1, j)) * ∑ i, x.val (i, g.2)) := by positivity
  rcases hnear with hnearA | hnearB
  · have hge : x.val h ≤ ∑ j, x.val (g.1, j) := by
      rw [hnearA]
      exact single_le_sum (f := fun j => x.val (h.1, j)) (fun j _ =>
        x.property.1 (h.1, j)) (mem_univ h.2)
    have hpos := hh.trans_le hge
    positivity
  · have hge : x.val h ≤ ∑ i, x.val (i, g.2) := by
      rw [hnearB]
      exact single_le_sum (f := fun i => x.val (i, h.2)) (fun i _ =>
        x.property.1 (i, h.2)) (mem_univ h.1)
    have hpos := hh.trans_le hge
    positivity

private theorem eval_generator_prod_X_at_zero
    (θA θB ρ : ℝ) (πA : Fin KA → ℝ) (πB : Fin KB → ℝ) (i₀ : Fin KA) (σ : ℝ)
    (x : Fin KA × Fin KB → ℝ) (S : Finset (Fin KA × Fin KB)) (hp : ∏ g ∈ S, x g = 0) :
    eval x (twoLocusGenerator θA θB ρ πA πB i₀ σ (∏ g ∈ S, X g)) =
      ∑ h, eval x (twoLocusDrift θA θB ρ πA πB i₀ σ h) *
        (if h ∈ S then ∏ g ∈ S.erase h, x g else 0) := by
  rw [eval_twoLocusGenerator_eq_sum]
  simp only [eval_pderiv_prod_X, eval_pderiv_pderiv_prod_X_self, mul_zero, sum_const_zero,
    mul_sum, eval_pderiv_pderiv_prod_X_mul_eq_zero S x hp, sub_zero, add_zero]

private theorem generator_prod_term_nonneg_at_zero
    {θA θB ρ : ℝ} (hA : 0 ≤ θA) (hB : 0 ≤ θB) (hρ : 0 ≤ ρ)
    {πA : Fin KA → ℝ} {πB : Fin KB → ℝ} (hπA : ∀ i, 0 ≤ πA i) (hπB : ∀ j, 0 ≤ πB j)
    (i₀ : Fin KA) (σ : ℝ) (x : gameteSimplex KA KB) (S : Finset (Fin KA × Fin KB))
    (hp : ∏ g ∈ S, x.val g = 0) (h : Fin KA × Fin KB) :
    0 ≤ eval x.val (twoLocusDrift θA θB ρ πA πB i₀ σ h) *
      (if h ∈ S then ∏ g ∈ S.erase h, x.val g else 0) := by
  by_cases hS : h ∈ S
  · rw [ite_eq_left hS]
    by_cases hh : x.val h = 0
    · apply mul_nonneg (eval_twoLocusDrift_nonneg hA hB hρ hπA hπB i₀ σ x.property.1 h hh)
      exact prod_nonneg fun g _ => x.property.1 g
    · have he := (Finset.mul_prod_erase S x.val hS).trans hp
      simp only [(mul_eq_zero.mp he).resolve_left hh, mul_zero, le_refl]
  · simp only [ite_eq_right hS, mul_zero, le_refl]

private def allPresent (S : Finset (Fin KA × Fin KB)) : Set (gameteSimplex KA KB) :=
  {x | ∀ g ∈ S, 0 < x.val g}

private theorem allPresent_prod_eq_zero_of_not_mem
    (S : Finset (Fin KA × Fin KB)) (x : gameteSimplex KA KB) (hx : x ∉ allPresent S) :
    ∏ g ∈ S, x.val g = 0 := by
  change ¬ ∀ g ∈ S, 0 < x.val g at hx
  push Not at hx
  obtain ⟨g, hg, hneg⟩ := hx
  exact prod_eq_zero hg (le_antisymm hneg (x.property.1 g))

private theorem IsStationaryLaw.allPresent_insert_of_adjacent
    {θA θB ρ : ℝ} (hθA : 0 < θA) (hθB : 0 < θB) (hρ : 0 ≤ ρ)
    {πA : Fin KA → ℝ} {πB : Fin KB → ℝ} (hπA : ∀ i, 0 ≤ πA i) (hπB : ∀ j, 0 ≤ πB j)
    {i₀ : Fin KA} {σ : ℝ} {π : Measure (gameteSimplex KA KB)}
    (hπ : IsStationaryLaw θA θB ρ πA πB i₀ σ π)
    (S : Finset (Fin KA × Fin KB)) {g h : Fin KA × Fin KB}
    (hπAg : 0 < πA g.1) (hπBg : 0 < πB g.2)
    (hg : g ∉ S) (hh : h ∈ S) (hnear : g.1 = h.1 ∨ g.2 = h.2)
    (hz : π (allPresent S) ≠ 0) : π (allPresent (insert g S)) ≠ 0 := by
  classical
  intro hzero
  let Z := insert g S
  let p : MvPolynomial (Fin KA × Fin KB) ℝ := ∏ h ∈ Z, X h
  let Y (x : gameteSimplex KA KB) :=
    eval x.val (twoLocusGenerator θA θB ρ πA πB i₀ σ p)
  let : IsProbabilityMeasure π := hπ.1
  have ha : ∀ᵐ x ∂π, ∏ j ∈ Z, x.val j = 0 := by
    have hh' : ∀ᵐ x ∂π, x ∉ allPresent Z := by
      apply ae_iff.mpr
      simpa only [not_not, ofPred_mem_eq] using hzero
    exact hh'.mono (allPresent_prod_eq_zero_of_not_mem Z)
  have hterm (x : gameteSimplex KA KB) (hx : ∏ j ∈ Z, x.val j = 0)
      (j : Fin KA × Fin KB) :
      0 ≤ eval x.val (twoLocusDrift θA θB ρ πA πB i₀ σ j) *
        (if j ∈ Z then ∏ i ∈ Z.erase j, x.val i else 0) :=
    generator_prod_term_nonneg_at_zero hθA.le hθB.le hρ hπA hπB i₀ σ x Z hx j
  have hy0 : 0 ≤ᵐ[π] Y := by
    filter_upwards [ha] with x hx
    change 0 ≤ eval x.val (twoLocusGenerator θA θB ρ πA πB i₀ σ p)
    dsimp only [p]
    rw [eval_generator_prod_X_at_zero _ _ _ _ _ _ _ _ _ hx]
    exact sum_nonneg fun j _ => hterm x hx j
  have hyint : Integrable Y π :=
    ((MvPolynomial.continuous_eval _).comp continuous_subtype_val).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hy : Y =ᵐ[π] 0 := (integral_eq_zero_iff_of_nonneg_ae hy0 hyint).1 (hπ.2 p)
  have hnot : ∀ᵐ x ∂π, x ∉ allPresent S := by
    filter_upwards [ha, hy] with x hx hY hS
    have hprod : 0 < ∏ j ∈ S, x.val j := prod_pos hS
    have hg0 : x.val g = 0 := by
      have h' : x.val g * ∏ j ∈ S, x.val j = 0 := by simpa only [Z, prod_insert hg] using hx
      exact (mul_eq_zero.mp h').resolve_right hprod.ne'
    have hD := eval_drift_pos_of_adjacent hθA hθB hρ πA πB i₀ σ x g h hπAg hπBg hg0 (hS h hh) hnear
    have hsum :
        eval x.val (twoLocusDrift θA θB ρ πA πB i₀ σ g) *
          (if g ∈ Z then ∏ i ∈ Z.erase g, x.val i else 0) ≤ Y x := by
      change _ ≤ eval x.val (twoLocusGenerator θA θB ρ πA πB i₀ σ p)
      dsimp only [p]
      rw [eval_generator_prod_X_at_zero _ _ _ _ _ _ _ _ _ hx]
      exact single_le_sum (fun j _ => hterm x hx j) (mem_univ g)
    simp only [Z, mem_insert_self, ↓reduceIte, erase_insert hg] at hsum
    have hpos := (mul_pos hD hprod).trans_le hsum
    exact hpos.ne' hY
  exact hz (by simpa only [not_not, ofPred_mem_eq] using ae_iff.mp hnot)

theorem IsStationaryLaw.interior_measure_ne_zero
    {θA θB ρ : ℝ} (hθA : 0 < θA) (hθB : 0 < θB) (hρ : 0 ≤ ρ)
    {πA : Fin KA → ℝ} {πB : Fin KB → ℝ} (hπA : ∀ i, 0 < πA i) (hπB : ∀ j, 0 < πB j)
    {i₀ : Fin KA} {σ : ℝ} {π : Measure (gameteSimplex KA KB)}
    (hπ : IsStationaryLaw θA θB ρ πA πB i₀ σ π) :
    π {x | ∀ g, 0 < x.val g} ≠ 0 := by
  classical
  let : IsProbabilityMeasure π := hπ.1
  have hseed : ∃ g : Fin KA × Fin KB, π (allPresent {g}) ≠ 0 := by
    by_contra! h
    have hae (g : Fin KA × Fin KB) : ∀ᵐ x ∂π, x ∉ allPresent {g} := by
      apply ae_iff.mpr
      simpa only [not_not, ofPred_mem_eq] using h g
    have hall : ∀ᵐ x ∂π, ∀ g, x.val g = 0 := by
      filter_upwards [eventually_all.mpr hae] with x hx g
      have hg : ¬ 0 < x.val g := by simpa [allPresent] using hx g
      exact le_antisymm (le_of_not_gt hg) (x.property.1 g)
    obtain ⟨x, hx⟩ := hall.exists
    have hsum := x.property.2
    simp [hx] at hsum
  let candidates : Finset (Finset (Fin KA × Fin KB)) :=
    Finset.univ.filter fun S => S.Nonempty ∧ π (allPresent S) ≠ 0
  obtain ⟨g₀, hg₀⟩ := hseed
  have hc : candidates.Nonempty :=
    ⟨{g₀}, mem_filter.mpr ⟨mem_univ _, singleton_nonempty _, hg₀⟩⟩
  obtain ⟨S, hS, hmax⟩ := exists_max_image candidates Finset.card hc
  obtain ⟨hS0, hSpos⟩ := (mem_filter.mp hS).2
  have hfull : S = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro g
    by_contra hg
    obtain ⟨h, hh⟩ := hS0
    let m := (g.1, h.2)
    have hcase : ∃ a b : Fin KA × Fin KB, a ∉ S ∧ b ∈ S ∧ (a.1 = b.1 ∨ a.2 = b.2) := by
      by_cases hm : m ∈ S
      · exact ⟨g, m, hg, hm, Or.inl rfl⟩
      · exact ⟨m, h, hm, hh, Or.inr rfl⟩
    obtain ⟨a, b, ha, hb, hab⟩ := hcase
    have hpos := hπ.allPresent_insert_of_adjacent hθA hθB hρ (fun i => (hπA i).le)
      (fun j => (hπB j).le) S (hπA a.1) (hπB a.2) ha hb hab hSpos
    have hmem : insert a S ∈ candidates := mem_filter.mpr
      ⟨mem_univ _, ⟨a, mem_insert_self _ _⟩, hpos⟩
    have hle := hmax _ hmem
    rw [card_insert_of_notMem ha] at hle
    omega
  simpa only [hfull, allPresent, Finset.mem_univ, true_implies] using hSpos

theorem IsStationaryLaw.exists_uniformly_positive_measure
    {θA θB ρ : ℝ} (hθA : 0 < θA) (hθB : 0 < θB) (hρ : 0 ≤ ρ)
    {πA : Fin KA → ℝ} {πB : Fin KB → ℝ} (hπA : ∀ i, 0 < πA i) (hπB : ∀ j, 0 < πB j)
    {i₀ : Fin KA} {σ : ℝ} {π : Measure (gameteSimplex KA KB)}
    (hπ : IsStationaryLaw θA θB ρ πA πB i₀ σ π) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ 0 < π {x | ∀ g, ε ≤ x.val g} := by
  let E (n : ℕ) : Set (gameteSimplex KA KB) := {x | ∀ g, 1 / ((n : ℝ) + 1) ≤ x.val g}
  have hs : {x : gameteSimplex KA KB | ∀ g, 0 < x.val g} ⊆ ⋃ n, E n := by
    intro x hx
    apply mem_iUnion.mpr
    have he (g : Fin KA × Fin KB) : ∀ᶠ n : ℕ in atTop, 1 / ((n : ℝ) + 1) ≤ x.val g := by
      obtain ⟨m, hm⟩ := exists_nat_gt (1 / x.val g)
      filter_upwards [eventually_ge_atTop m] with n hn
      have hng : 1 / x.val g ≤ (n : ℝ) + 1 := by
        have hn' : (m : ℝ) ≤ n := by exact_mod_cast hn
        linarith
      have hxg : 0 < x.val g := hx g
      have hp := (div_le_iff₀ hxg).1 hng
      apply (div_le_iff₀ (by positivity : 0 < (n : ℝ) + 1)).2
      simpa only [mul_comm] using hp
    exact (eventually_all.mpr he).exists
  by_contra! hh
  have hzero (n : ℕ) : π (E n) = 0 := by
    have h := hh (1 / ((n : ℝ) + 1)) (by positivity)
      ((div_le_iff₀ (by positivity)).2 (by simp))
    exact le_antisymm h bot_le
  exact hπ.interior_measure_ne_zero hθA hθB hρ hπA hπB
    (measure_mono_null hs (measure_iUnion_null hzero))

theorem IsStationaryLaw.active_interior_measure_ne_zero
    {θA θB ρ : ℝ} (hθA : 0 < θA) (hθB : 0 < θB) (hρ : 0 ≤ ρ)
    {πA : Fin KA → ℝ} {πB : Fin KB → ℝ} (hπA : ∀ i, 0 ≤ πA i) (hπB : ∀ j, 0 ≤ πB j)
    {i₀ : Fin KA} {σ : ℝ} {π : Measure (gameteSimplex KA KB)}
    (hπ : IsStationaryLaw θA θB ρ πA πB i₀ σ π)
    (hSupport : ∀ᵐ x ∂π, ∀ g, πA g.1 = 0 ∨ πB g.2 = 0 → x.val g = 0) :
    π {x | ∀ g, 0 < πA g.1 → 0 < πB g.2 → 0 < x.val g} ≠ 0 := by
  classical
  let : IsProbabilityMeasure π := hπ.1
  let R : Finset (Fin KA × Fin KB) :=
    Finset.univ.filter (fun g => 0 < πA g.1 ∧ 0 < πB g.2)
  have hR (g : Fin KA × Fin KB) : g ∈ R ↔ 0 < πA g.1 ∧ 0 < πB g.2 := by simp [R]
  have hseed : ∃ g ∈ R, π (allPresent {g}) ≠ 0 := by
    by_contra! h
    have hae (g : Fin KA × Fin KB) : ∀ᵐ x ∂π, x.val g = 0 := by
      by_cases hg : g ∈ R
      · have hh : ∀ᵐ x ∂π, x ∉ allPresent {g} := by
          apply ae_iff.mpr
          simpa only [not_not, ofPred_mem_eq] using h g hg
        filter_upwards [hh] with x hx
        have hp : ¬ 0 < x.val g := by simpa [allPresent] using hx
        exact le_antisymm (le_of_not_gt hp) (x.property.1 g)
      · have hh : πA g.1 = 0 ∨ πB g.2 = 0 := by
          rw [hR] at hg
          by_cases ha : 0 < πA g.1
          · exact Or.inr (le_antisymm (le_of_not_gt (fun hb => hg ⟨ha, hb⟩)) (hπB _))
          · exact Or.inl (le_antisymm (le_of_not_gt ha) (hπA _))
        exact hSupport.mono fun x hx => hx g hh
    obtain ⟨x, hx⟩ := (eventually_all.mpr hae).exists
    have hsum := x.property.2
    simp [hx] at hsum
  let candidates : Finset (Finset (Fin KA × Fin KB)) :=
    Finset.univ.filter fun S => S ⊆ R ∧ S.Nonempty ∧ π (allPresent S) ≠ 0
  obtain ⟨g₀, hg₀, hg₁⟩ := hseed
  have hc : candidates.Nonempty :=
    ⟨{g₀}, mem_filter.mpr ⟨mem_univ _, singleton_subset_iff.mpr hg₀, singleton_nonempty _, hg₁⟩⟩
  obtain ⟨S, hS, hmax⟩ := exists_max_image candidates Finset.card hc
  obtain ⟨hSR, hS0, hSpos⟩ := (mem_filter.mp hS).2
  have hfull : S = R := by
    apply Finset.Subset.antisymm hSR
    intro g hg
    by_contra hgs
    obtain ⟨h, hh⟩ := hS0
    let m := (g.1, h.2)
    have hmR : m ∈ R := (hR _).2 ⟨((hR _).1 hg).1, ((hR _).1 (hSR hh)).2⟩
    have hcase : ∃ a b : Fin KA × Fin KB, a ∈ R ∧ a ∉ S ∧ b ∈ S ∧ (a.1 = b.1 ∨ a.2 = b.2) := by
      by_cases hm : m ∈ S
      · exact ⟨g, m, hg, hgs, hm, Or.inl rfl⟩
      · exact ⟨m, h, hmR, hm, hh, Or.inr rfl⟩
    obtain ⟨a, b, haR, ha, hb, hab⟩ := hcase
    have hpos := hπ.allPresent_insert_of_adjacent hθA hθB hρ hπA hπB S
      ((hR _).1 haR).1 ((hR _).1 haR).2 ha hb hab hSpos
    have hmem : insert a S ∈ candidates := mem_filter.mpr
      ⟨mem_univ _, insert_subset_iff.mpr ⟨haR, hSR⟩, ⟨a, mem_insert_self _ _⟩, hpos⟩
    have hle := hmax _ hmem
    rw [card_insert_of_notMem ha] at hle
    omega
  simpa only [hfull, allPresent, hR, and_imp] using hSpos

theorem IsStationaryLaw.exists_active_uniformly_positive_measure
    {θA θB ρ : ℝ} (hθA : 0 < θA) (hθB : 0 < θB) (hρ : 0 ≤ ρ)
    {πA : Fin KA → ℝ} {πB : Fin KB → ℝ} (hπA : ∀ i, 0 ≤ πA i) (hπB : ∀ j, 0 ≤ πB j)
    {i₀ : Fin KA} {σ : ℝ} {π : Measure (gameteSimplex KA KB)}
    (hπ : IsStationaryLaw θA θB ρ πA πB i₀ σ π)
    (hSupport : ∀ᵐ x ∂π, ∀ g, πA g.1 = 0 ∨ πB g.2 = 0 → x.val g = 0) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ 0 < π {x | ∀ g, 0 < πA g.1 → 0 < πB g.2 → ε ≤ x.val g} := by
  let E (n : ℕ) : Set (gameteSimplex KA KB) :=
    {x | ∀ g, 0 < πA g.1 → 0 < πB g.2 → 1 / ((n : ℝ) + 1) ≤ x.val g}
  have hs : {x : gameteSimplex KA KB | ∀ g, 0 < πA g.1 → 0 < πB g.2 → 0 < x.val g} ⊆
      ⋃ n, E n := by
    intro x hx
    apply mem_iUnion.mpr
    have he (g : Fin KA × Fin KB) : ∀ᶠ n : ℕ in atTop,
        0 < πA g.1 → 0 < πB g.2 → 1 / ((n : ℝ) + 1) ≤ x.val g := by
      by_cases hPosA : 0 < πA g.1
      swap
      · exact Eventually.of_forall fun _ h => (hPosA h).elim
      by_cases hPosB : 0 < πB g.2
      swap
      · exact Eventually.of_forall fun _ _ h => (hPosB h).elim
      obtain ⟨m, hm⟩ := exists_nat_gt (1 / x.val g)
      filter_upwards [eventually_ge_atTop m] with n hn _ _
      have hng : 1 / x.val g ≤ (n : ℝ) + 1 := by
        have hn' : (m : ℝ) ≤ n := by exact_mod_cast hn
        linarith
      have hxg : 0 < x.val g := hx g hPosA hPosB
      have hp := (div_le_iff₀ hxg).1 hng
      apply (div_le_iff₀ (by positivity : 0 < (n : ℝ) + 1)).2
      simpa only [mul_comm] using hp
    exact (eventually_all.mpr he).exists
  by_contra! hh
  have hzero (n : ℕ) : π (E n) = 0 := by
    have h := hh (1 / ((n : ℝ) + 1)) (by positivity)
      ((div_le_iff₀ (by positivity)).2 (by simp))
    exact le_antisymm h bot_le
  exact hπ.active_interior_measure_ne_zero hθA hθB hρ hπA hπB hSupport
    (measure_mono_null hs (measure_iUnion_null hzero))

end Rhone.Diffusion
