/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.MohleSagitov.ProfileIntegralExpansion
public import Rhone.Coalescent.MohleSagitov.XiGenerator.WeightedCoordinate
public import Rhone.Coalescent.Xi.PaintboxRestriction
public import Rhone.Coalescent.Xi.PartitionGenerator
public import Rhone.Coalescent.ScalingLimits.CanningsSamplingConsistency

/-! # Xi-coalescent generator entries as singleton-elimination expansions -/

@[expose] public section

noncomputable section
namespace Rhone.Coalescent.MohleSagitov.XiExpansion

open MeasureTheory Finset Filter
open Rhone.Coalescent Rhone.Coalescent.ExchangeablePartition
open scoped ENNReal

/-- Source: mohle_sagitov1999_preprint, eq. (11)--(14), pp. 3--4. -/
def expansionWith (leaf : (ℕ →₀ ℕ) → ℝ) : ℕ → (ℕ →₀ ℕ) → ℝ
  | 0, k => leaf k
  | n + 1, k =>
    if h : (profileSingletons k).Nonempty then
      let a := (profileSingletons k).min' h
      let q := k.erase a
      expansionWith leaf n q - ∑ i ∈ q.support, expansionWith leaf n (q + Finsupp.single i 1)
    else leaf k

/-- Source: mohle_sagitov1999_preprint, eq. (11)--(14), pp. 3--4. -/
theorem profileIntegralExpansion_eq_expansionWith
    (F : (r : ℕ) → FiniteMeasure (FiniteCoalescentSimplex r)) (n : ℕ) :
    ∀ k, IntegralRates.profileIntegralExpansion F n k =
      expansionWith (IntegralRates.centralProfileIntegral F) n k := by
  induction n with
  | zero => intro k; rfl
  | succ n ih =>
    intro k
    rw [IntegralRates.profileIntegralExpansion, expansionWith]
    by_cases h : (profileSingletons k).Nonempty
    · simp only [h, ↓reduceDIte, ih]
    · simp only [h, ↓reduceDIte]

/-- Source: mohle_sagitov1999_preprint, eq. (11)--(14), pp. 3--4. -/
theorem expansionWith_congr (l₁ l₂ : (ℕ →₀ ℕ) → ℝ)
    (h : ∀ k, (profileSingletons k).card = 0 → l₁ k = l₂ k) (n : ℕ) :
    ∀ k, (profileSingletons k).card ≤ n → expansionWith l₁ n k = expansionWith l₂ n k := by
  induction n with
  | zero =>
    intro k hk
    exact h k (by omega)
  | succ n ih =>
    intro k hk
    rw [expansionWith, expansionWith]
    by_cases hne : (profileSingletons k).Nonempty
    · simp only [hne, ↓reduceDIte]
      have ha := min'_mem (profileSingletons k) hne
      generalize (profileSingletons k).min' hne = a at ha ⊢
      have hq : (profileSingletons (k.erase a)).card ≤ n := by
        have h1 := Finset.card_erase_add_one ha
        rw [← profileSingletons_erase] at h1
        omega
      have hka : k a = 1 := (mem_profileSingletons k a).mp ha
      rw [ih _ hq]
      congr 1
      apply sum_congr rfl
      intro i hi
      apply ih
      have hi0 : (k.erase a) i ≠ 0 := Finsupp.mem_support_iff.mp hi
      exact (card_le_card (profileSingletons_add_single_subset _ i hi0)).trans hq
    · simp only [hne, ↓reduceDIte]
      apply h
      rw [Finset.card_eq_zero]
      exact Finset.not_nonempty_iff_eq_empty.mp hne

/-- Source: mohle_sagitov1999_preprint, eq. (11)--(14), pp. 3--4. -/
theorem integrable_expansionWith {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (leaf : X → (ℕ →₀ ℕ) → ℝ) (hint : ∀ k, Integrable (fun x => leaf x k) μ) (n : ℕ) :
    ∀ k, Integrable (fun x => expansionWith (leaf x) n k) μ := by
  induction n with
  | zero => intro k; exact hint k
  | succ n ih =>
    intro k
    simp only [expansionWith]
    by_cases hne : (profileSingletons k).Nonempty
    · simp only [hne, ↓reduceDIte]
      exact (ih _).sub (integrable_finsetSum _ fun i _ => ih _)
    · simp only [hne, ↓reduceDIte]
      exact hint k

/-- Source: mohle_sagitov1999_preprint, eq. (11)--(14), pp. 3--4. -/
theorem integral_expansionWith {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (leaf : X → (ℕ →₀ ℕ) → ℝ) (hint : ∀ k, Integrable (fun x => leaf x k) μ) (n : ℕ) :
    ∀ k, ∫ x, expansionWith (leaf x) n k ∂μ =
      expansionWith (fun k => ∫ x, leaf x k ∂μ) n k := by
  induction n with
  | zero => intro k; rfl
  | succ n ih =>
    intro k
    simp only [expansionWith]
    by_cases hne : (profileSingletons k).Nonempty
    · simp only [hne, ↓reduceDIte]
      rw [integral_sub (integrable_expansionWith μ leaf hint n _)
        (integrable_finsetSum _ fun i _ => integrable_expansionWith μ leaf hint n _),
        integral_finsetSum _ fun i _ => integrable_expansionWith μ leaf hint n _]
      simp only [ih]
    · simp only [hne, ↓reduceDIte]

section Lineages

variable {L : Type} [Fintype L] [DecidableEq L]

/-- Source: schweinsberg2000, sec. 3, pp. 10--11. -/
def xiLaw (p : RankedMass) (γ : L → ℕ) : ℝ :=
  (xiPaintboxLaw p (⊥ : Finpartition (univ : Finset L)) {kerPartition γ}).toReal

/-- Source: schweinsberg2000, sec. 3, p. 11. -/
theorem partition_eq_of_rel {P Q : Finpartition (univ : Finset L)}
    (h : ∀ a b, P.part a = P.part b ↔ Q.part a = Q.part b) : P = Q := by
  apply finpartition_eq_of_mem_part_iff
  intro a b
  rw [mem_part_iff_part_eq, mem_part_iff_part_eq]
  exact h b a

/-- Source: schweinsberg2000, sec. 3, p. 11. -/
theorem ker_part_eq_iff (g : L → ℕ) (a b : L) :
    (kerPartition g).part a = (kerPartition g).part b ↔ g a = g b := by
  rw [eq_comm, ← mem_part_iff_part_eq, mem_part_kerPartition]

/-- Source: schweinsberg2000, sec. 3, p. 11. -/
theorem restrictAlong_part_eq_iff {α : Type} [Fintype α] [DecidableEq α] (f : α → L)
    (π : Finpartition (univ : Finset L)) (a b : α) :
    (restrictAlong f π).part a = (restrictAlong f π).part b ↔ π.part (f a) = π.part (f b) := by
  rw [part_restrictAlong, part_restrictAlong]
  constructor
  · intro h
    exact part_eq_of_pullBlock_eq h
  · intro h
    rw [h]

/-- Source: schweinsberg2000, sec. 3, p. 11. -/
theorem fiber_sum_decomp (γ : L → ℕ) (x : L) (hx : ∀ y, y ≠ x → γ y ≠ γ x)
    (Φ : Finpartition (univ : Finset L) → ℝ) :
    ∑ σ with restrictAlong (Subtype.val : {y : L // y ≠ x} → L) σ =
        kerPartition (fun y : {y : L // y ≠ x} => γ y.1), Φ σ =
      Φ (kerPartition γ) + ∑ i ∈ univ.image (fun y : {y : L // y ≠ x} => γ y.1),
        Φ (kerPartition (Function.update γ x i)) := by
  classical
  let f : {y : L // y ≠ x} → L := Subtype.val
  have hfi : Function.Injective f := Subtype.val_injective
  let γ' : {y : L // y ≠ x} → ℕ := fun y => γ y.1
  have hrestr : ∀ g : L → ℕ, restrictAlong f (kerPartition g) = kerPartition (g ∘ f) :=
    fun g => Rhone.MarkovChain.CanningsModel.restrictAlong_kerPartition f g
  have hupd : ∀ i, kerPartition (Function.update γ x i ∘ f) = kerPartition γ' := by
    intro i
    congr 1
    funext y
    simp [f, γ', Function.update_of_ne y.2]
  have hset : univ.filter (fun σ => restrictAlong f σ = kerPartition γ') =
      insert (kerPartition γ)
        ((univ.image γ').image fun i => kerPartition (Function.update γ x i)) := by
    ext σ
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_image]
    constructor
    · intro h
      have hrel : ∀ a b : L, a ≠ x → b ≠ x → (σ.part a = σ.part b ↔ γ a = γ b) := by
        intro a b ha hb
        have := restrictAlong_part_eq_iff f σ ⟨a, ha⟩ ⟨b, hb⟩
        rw [h, ker_part_eq_iff] at this
        exact this.symm
      by_cases hex : ∃ y, y ≠ x ∧ σ.part x = σ.part y
      · obtain ⟨y, hyx, hxy⟩ := hex
        right
        refine ⟨γ y, ⟨⟨y, hyx⟩, rfl⟩, ?_⟩
        apply Eq.symm
        apply partition_eq_of_rel
        intro a b
        rw [ker_part_eq_iff]
        by_cases ha : a = x <;> by_cases hb : b = x
        · subst ha; subst hb; simp
        · subst ha
          simp only [Function.update_self, Function.update_of_ne hb]
          rw [hxy, hrel y b hyx hb]
        · subst hb
          simp only [Function.update_self, Function.update_of_ne ha]
          rw [hxy]
          exact hrel a y ha hyx
        · simp only [Function.update_of_ne ha, Function.update_of_ne hb]
          exact (hrel a b ha hb)
      · left
        push Not at hex
        apply partition_eq_of_rel
        intro a b
        rw [ker_part_eq_iff]
        by_cases ha : a = x <;> by_cases hb : b = x
        · subst ha; subst hb; simp
        · subst ha
          have h1 := hex b hb
          have h2 := hx b hb
          constructor
          · intro h; exact absurd h h1
          · intro h; exact absurd h.symm h2
        · subst hb
          have h1 := hex a ha
          have h2 := hx a ha
          constructor
          · intro h; exact absurd h.symm h1
          · intro h; exact absurd h h2
        · exact (hrel a b ha hb)
    · rintro (h | ⟨i, ⟨y, rfl⟩, rfl⟩)
      · rw [h, hrestr]
        rfl
      · rw [hrestr, hupd]
  have hnotmem : kerPartition γ ∉ (univ.image γ').image
      fun i => kerPartition (Function.update γ x i) := by
    intro hmem
    obtain ⟨i, hi, hik⟩ := mem_image.mp hmem
    obtain ⟨y, _, rfl⟩ := mem_image.mp hi
    have h1 := (ker_part_eq_iff (Function.update γ x (γ' y)) x y.1).mpr (by
      simp [Function.update_of_ne y.2, γ'])
    rw [hik, ker_part_eq_iff] at h1
    exact hx y.1 y.2 h1.symm
  have hinj : Set.InjOn (fun i => kerPartition (Function.update γ x i))
      (↑(univ.image γ') : Set ℕ) := by
    intro i hi j hj hij
    simp only [coe_image, coe_univ, Set.image_univ, Set.mem_range] at hi
    obtain ⟨y, rfl⟩ := hi
    have h1 := (ker_part_eq_iff (Function.update γ x (γ' y)) x y.1).mpr (by
      simp [Function.update_of_ne y.2, γ'])
    have h2 := h1
    simp only at hij
    rw [hij, ker_part_eq_iff] at h2
    simp [Function.update_of_ne y.2] at h2
    exact h2.symm
  rw [hset, sum_insert hnotmem, sum_image hinj]

/-- Source: schweinsberg2000, sec. 3, p. 11. -/
theorem xiLaw_restrict (p : RankedMass) (γ : L → ℕ) (x : L) (hx : ∀ y, y ≠ x → γ y ≠ γ x) :
    xiLaw p (fun y : {y : L // y ≠ x} => γ y.1) =
      xiLaw p γ + ∑ i ∈ univ.image (fun y : {y : L // y ≠ x} => γ y.1),
        xiLaw p (Function.update γ x i) := by
  classical
  have hfib := xiPaintboxLaw_fiber_toReal p (Subtype.val : {y : L // y ≠ x} → L)
    (⊥ : Finpartition (univ : Finset L))
    (kerPartition (fun y : {y : L // y ≠ x} => γ y.1))
  rw [restrictAlong_bot Subtype.val_injective] at hfib
  have := fiber_sum_decomp γ x hx (fun σ => (xiPaintboxLaw p (⊥ : Finpartition (univ : Finset L))
    {σ}).toReal)
  rw [hfib] at this
  exact this

omit [DecidableEq L] in
theorem parentMultiplicity_eq_sum (γ : L → ℕ) (j : ℕ) :
    parentMultiplicity γ j = ∑ y, if γ y = j then 1 else 0 := by
  rw [parentMultiplicity, Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]

theorem sum_erase_ite (γ : L → ℕ) (x : L) (j : ℕ) :
    ∑ y : {y : L // y ≠ x}, (if γ y.1 = j then 1 else 0) =
      (∑ y, if γ y = j then 1 else 0) - (if γ x = j then 1 else 0) := by
  have h1 := Finset.add_sum_erase (univ : Finset L) (fun y => if γ y = j then 1 else 0)
    (mem_univ x)
  have h2 : ∑ y : {y : L // y ≠ x}, (if γ y.1 = j then 1 else 0) =
      ∑ y ∈ univ.erase x, (if γ y = j then 1 else 0) := by
    rw [← Finset.sum_coe_sort (univ.erase x) (fun y => if γ y = j then 1 else 0)]
    exact Fintype.sum_equiv (Equiv.subtypeEquivRight (fun y => by simp)) _ _ (fun _ => rfl)
  rw [h2]
  omega

omit [Fintype L] [DecidableEq L] in
theorem parentMapProfile_restrict [Finite L] (γ : L → ℕ) (x : L)
    (hx : parentMultiplicity γ (γ x) = 1) :
    parentMapProfile (fun y : {y : L // y ≠ x} => γ y.1) = (parentMapProfile γ).erase (γ x) := by
  classical
  let _ : Fintype L := Fintype.ofFinite L
  ext j
  rw [Finsupp.erase_apply, parentMapProfile_apply, parentMapProfile_apply,
    parentMultiplicity_eq_sum, sum_erase_ite, ← parentMultiplicity_eq_sum]
  by_cases h : γ x = j
  · subst h; simp [hx]
  · simp [h, Ne.symm h]

omit [Fintype L] in
theorem parentMapProfile_update [Finite L] (γ : L → ℕ) (x : L)
    (hx : parentMultiplicity γ (γ x) = 1) (i : ℕ) :
    parentMapProfile (Function.update γ x i) =
      (parentMapProfile γ).erase (γ x) + Finsupp.single i 1 := by
  let _ : Fintype L := Fintype.ofFinite L
  ext j
  have hT1 : parentMultiplicity γ j = (if γ x = j then 1 else 0) +
      ∑ y ∈ univ.erase x, (if γ y = j then 1 else 0) := by
    rw [parentMultiplicity_eq_sum, ← Finset.add_sum_erase _ _ (mem_univ x)]
  have hT2 : parentMultiplicity (Function.update γ x i) j = (if i = j then 1 else 0) +
      ∑ y ∈ univ.erase x, (if γ y = j then 1 else 0) := by
    rw [parentMultiplicity_eq_sum, ← Finset.add_sum_erase _ _ (mem_univ x),
      Function.update_self]
    congr 1
    exact sum_congr rfl fun y hy => by rw [Function.update_of_ne (mem_erase.mp hy).1]
  rw [Finsupp.add_apply, Finsupp.erase_apply, parentMapProfile_apply, parentMapProfile_apply,
    Finsupp.single_apply, hT2, hT1]
  have hx' : parentMultiplicity γ (γ x) = (if γ x = γ x then 1 else 0) +
      ∑ y ∈ univ.erase x, (if γ y = γ x then 1 else 0) := by
    rw [parentMultiplicity_eq_sum, ← Finset.add_sum_erase _ _ (mem_univ x)]
  by_cases h : γ x = j
  · subst h
    simp only [ite_true, hx'] at hx ⊢
    split_ifs <;> omega
  · have : j ≠ γ x := Ne.symm h
    simp only [h, this, ite_false]
    split_ifs <;> omega

end Lineages

/-- Source: schweinsberg2000, sec. 3, eq. (14)--(18), pp. 10--11. -/
def xiInjPower (p : RankedMass) (k : ℕ →₀ ℕ) : ℝ≥0∞ :=
  ∑' c : {c : k.support → ℕ // Function.Injective c},
    ∏ j : k.support, (p.1 (c.1 j + 1)) ^ (k j)

/-- Source: schweinsberg2000, sec. 3, eq. (14)--(18), pp. 10--11. -/
def xiInjLeaf (p : RankedMass) (k : ℕ →₀ ℕ) : ℝ := (xiInjPower p k).toReal

/-- Source: mohle_sagitov1999_preprint, eq. (11)--(14), pp. 3--4. -/
theorem expansionWith_no_singleton (leaf : (ℕ →₀ ℕ) → ℝ) (n : ℕ) (k : ℕ →₀ ℕ)
    (hk : (profileSingletons k).card = 0) : expansionWith leaf n k = leaf k := by
  have hne : ¬ (profileSingletons k).Nonempty := by
    rw [Finset.not_nonempty_iff_eq_empty]
    exact Finset.card_eq_zero.mp hk
  cases n with
  | zero => rfl
  | succ n => rw [expansionWith]; simp only [hne, ↓reduceDIte]

section Lineages2

/-- Source: schweinsberg2000, sec. 3, eq. (14)--(18), pp. 10--11. -/
theorem law_eq_expansion (Φ : ∀ (L : Type) [Fintype L] [DecidableEq L], (L → ℕ) → ℝ)
    (leaf : (ℕ →₀ ℕ) → ℝ)
    (hrec : ∀ (L : Type) [Fintype L] [DecidableEq L] (γ : L → ℕ) (x : L),
      (∀ y, y ≠ x → γ y ≠ γ x) →
      Φ {y : L // y ≠ x} (fun y => γ y.1) =
        Φ L γ + ∑ i ∈ univ.image (fun y : {y : L // y ≠ x} => γ y.1),
          Φ L (Function.update γ x i))
    (hleaf : ∀ (L : Type) [Fintype L] [DecidableEq L] (γ : L → ℕ),
      (∀ i, parentMapProfile γ i ≠ 1) → (∃ i, 2 ≤ parentMapProfile γ i) →
      Φ L γ = leaf (parentMapProfile γ)) :
    ∀ (m n : ℕ), m ≤ n → ∀ (L : Type) [Fintype L] [DecidableEq L] (γ : L → ℕ),
      (profileSingletons (parentMapProfile γ)).card ≤ m → (∃ i, 2 ≤ parentMapProfile γ i) →
      Φ L γ = expansionWith leaf n (parentMapProfile γ) := by
  intro m
  induction m with
  | zero =>
    intro n _ L _ _ γ hc hh
    have h0 : (profileSingletons (parentMapProfile γ)).card = 0 := by omega
    rw [expansionWith_no_singleton leaf _ _ h0]
    apply hleaf L γ _ hh
    intro i hi
    have : i ∈ profileSingletons (parentMapProfile γ) := (mem_profileSingletons _ i).mpr hi
    have := card_pos.mpr ⟨i, this⟩
    omega
  | succ m ih =>
    intro n hn L _ _ γ hc hh
    by_cases h0 : (profileSingletons (parentMapProfile γ)).card = 0
    · rw [expansionWith_no_singleton leaf _ _ h0]
      apply hleaf L γ _ hh
      intro i hi
      have : i ∈ profileSingletons (parentMapProfile γ) := (mem_profileSingletons _ i).mpr hi
      have := card_pos.mpr ⟨i, this⟩
      omega
    · obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      have hne : (profileSingletons (parentMapProfile γ)).Nonempty :=
        card_pos.mp (Nat.pos_of_ne_zero h0)
      rw [expansionWith]
      simp only [hne, ↓reduceDIte]
      have ha := min'_mem (profileSingletons (parentMapProfile γ)) hne
      generalize (profileSingletons (parentMapProfile γ)).min' hne = a at ha ⊢
      have hka : parentMapProfile γ a = 1 := (mem_profileSingletons _ a).mp ha
      have hmult : parentMultiplicity γ a = 1 := by rwa [parentMapProfile_apply] at hka
      obtain ⟨x, hxa⟩ : ∃ x, γ x = a := by
        have hpos : 0 < parentMultiplicity γ a := by omega
        rw [parentMultiplicity, Nat.card_eq_fintype_card, Fintype.card_pos_iff] at hpos
        obtain ⟨⟨x, hx⟩⟩ := hpos
        exact ⟨x, hx⟩
      subst hxa
      have hx : parentMultiplicity γ (γ x) = 1 := hmult
      have hx' : ∀ y, y ≠ x → γ y ≠ γ x := by
        intro y hy hyx
        have h2 : 1 < Fintype.card {z : L // γ z = γ x} :=
          Fintype.one_lt_card_iff.mpr
            ⟨⟨x, rfl⟩, ⟨y, hyx⟩, fun h => hy (congrArg Subtype.val h).symm⟩
        rw [parentMultiplicity, Nat.card_eq_fintype_card] at hx
        omega
      have hprof := parentMapProfile_restrict γ x hx
      have hqc : (profileSingletons ((parentMapProfile γ).erase (γ x))).card ≤ m := by
        have h1 := Finset.card_erase_add_one ha
        rw [← profileSingletons_erase] at h1
        omega
      have hqh : ∃ i, 2 ≤ ((parentMapProfile γ).erase (γ x)) i := by
        obtain ⟨i, hi⟩ := hh
        have hia : i ≠ γ x := by intro h; subst h; omega
        exact ⟨i, by rw [Finsupp.erase_ne hia]; exact hi⟩
      have h1 := ih n (by omega) {y : L // y ≠ x} (fun y => γ y.1) (hprof ▸ hqc) (hprof ▸ hqh)
      rw [hprof] at h1
      have hrec' := hrec L γ x hx'
      have hsupp : univ.image (fun y : {y : L // y ≠ x} => γ y.1) =
          ((parentMapProfile γ).erase (γ x)).support := by
        rw [← hprof, support_parentMapProfile]
      have hsum : ∑ i ∈ univ.image (fun y : {y : L // y ≠ x} => γ y.1),
          Φ L (Function.update γ x i) =
          ∑ i ∈ ((parentMapProfile γ).erase (γ x)).support,
            expansionWith leaf n (((parentMapProfile γ).erase (γ x)) + Finsupp.single i 1) := by
        rw [hsupp]
        apply sum_congr rfl
        intro i hi
        have hi0 : ((parentMapProfile γ).erase (γ x)) i ≠ 0 := Finsupp.mem_support_iff.mp hi
        have hp := parentMapProfile_update γ x hx i
        have hc' : (profileSingletons (parentMapProfile (Function.update γ x i))).card ≤ m := by
          rw [hp]
          exact (card_le_card (profileSingletons_add_single_subset _ i hi0)).trans hqc
        have hh' : ∃ j, 2 ≤ parentMapProfile (Function.update γ x i) j := by
          rw [hp]
          obtain ⟨j, hj⟩ := hqh
          exact ⟨j, by
            change 2 ≤ ((parentMapProfile γ).erase (γ x)) j + (Finsupp.single i 1 : ℕ →₀ ℕ) j
            omega⟩
        have := ih n (by omega) L (Function.update γ x i) hc' hh'
        rw [this, hp]
      linarith

end Lineages2

end Rhone.Coalescent.MohleSagitov.XiExpansion
