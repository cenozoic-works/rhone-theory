/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.MohleSagitov.XiGenerator.ProfileExpansion

/-! # Paintbox probabilities of leaf profiles under the coagulation of singletons -/

@[expose] public section

noncomputable section
namespace Rhone.Coalescent.MohleSagitov.XiExpansion

open MeasureTheory Finset Filter
open Rhone.Coalescent Rhone.Coalescent.ExchangeablePartition
open scoped ENNReal

theorem iidColourMeasure_cylinder {L : Type} [Fintype L] (p : PMF ℕ)
    (τ : L → ℕ) (hτ : Function.Injective τ) (w : L → ℕ) :
    iidColourMeasure p {z | ∀ a, z (τ a) = w a} = ∏ a, p (w a) := by
  classical
  let I : Finset ℕ := univ.image τ
  let W : ℕ → ℕ := fun n => if h : ∃ a, τ a = n then w h.choose else 0
  have hW : ∀ a, W (τ a) = w a := by
    intro a
    have h : ∃ b, τ b = τ a := ⟨a, rfl⟩
    simp only [W, h, ↓reduceDIte]
    rw [hτ h.choose_spec]
  have hset : {z : ℕ → ℕ | ∀ a, z (τ a) = w a} = Set.pi (I : Set ℕ) (fun n => {W n}) := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_pi, mem_coe, I, mem_image, mem_univ, true_and,
      Set.mem_singleton_iff, forall_exists_index, forall_apply_eq_imp_iff]
    constructor
    · intro h a; rw [hW, h]
    · intro h a; rw [← hW, h]
  rw [hset, iidColourMeasure,
    Measure.infinitePi_pi (μ := fun _ : ℕ => p.toMeasure) (s := I) (t := fun n => {W n})
      (fun n _ => MeasurableSet.singleton _)]
  simp only [PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _)]
  rw [Finset.prod_image (fun a _ b _ h => hτ h)]
  exact Finset.prod_congr rfl (fun a _ => by rw [hW])

section Event

variable {L : Type} [Fintype L] [DecidableEq L]

/-- Source: schweinsberg2000, sec. 3, pp. 10--11. -/
def xiTau (L : Type) [Fintype L] [DecidableEq L] : L → ℕ :=
  fun a => (xiBlockIndex (⊥ : Finpartition (univ : Finset L)) a).val

/-- Source: schweinsberg2000, sec. 3, pp. 10--11. -/
theorem xiTau_eq_iff (a b : L) : xiTau L a = xiTau L b ↔ a = b := by
  unfold xiTau
  rw [Fin.val_inj, xiBlockIndex_eq_iff, part_bot, part_bot, Finset.singleton_inj]

/-- Source: schweinsberg2000, sec. 3, pp. 10--11. -/
theorem xiTau_injective : Function.Injective (xiTau L) := fun _ _ h => (xiTau_eq_iff _ _).mp h

/-- Source: schweinsberg2000, sec. 3, pp. 10--11. -/
theorem xiCoagulate_bot_part_eq_iff (z : ℕ → ℕ) (a b : L) :
    (xiCoagulate (⊥ : Finpartition (univ : Finset L)) z).part a =
      (xiCoagulate (⊥ : Finpartition (univ : Finset L)) z).part b ↔
    (a = b ∨ (z (xiTau L a) = z (xiTau L b) ∧ 1 ≤ z (xiTau L a))) := by
  rw [xiCoagulate_part_eq_iff, xiColourTag_eq_iff]
  have : (xiBlockIndex (⊥ : Finpartition (univ : Finset L)) a =
      xiBlockIndex (⊥ : Finpartition (univ : Finset L)) b) ↔ a = b := by
    rw [xiBlockIndex_eq_iff, part_bot, part_bot, Finset.singleton_inj]
  rw [this]
  rfl

/-- Source: schweinsberg2000, sec. 3, pp. 10--11. -/
theorem xiCoagulate_bot_eq_iff (z : ℕ → ℕ) (σ : Finpartition (univ : Finset L)) :
    xiCoagulate (⊥ : Finpartition (univ : Finset L)) z = σ ↔
      ∀ a b, σ.part a = σ.part b ↔
        (a = b ∨ (z (xiTau L a) = z (xiTau L b) ∧ 1 ≤ z (xiTau L a))) := by
  constructor
  · rintro rfl a b
    exact xiCoagulate_bot_part_eq_iff z a b
  · intro h
    apply partition_eq_of_rel
    intro a b
    rw [xiCoagulate_bot_part_eq_iff, h]

end Event

section Leaf

variable {L : Type} [Fintype L] [DecidableEq L]

omit [Fintype L] [DecidableEq L] in
theorem gamma_mem_support [Finite L] (γ : L → ℕ) (a : L) :
    γ a ∈ (parentMapProfile γ).support := by
  let _ : Fintype L := Fintype.ofFinite L
  classical
  rw [support_parentMapProfile]
  exact mem_image.mpr ⟨a, mem_univ _, rfl⟩

omit [Fintype L] [DecidableEq L] in
theorem exists_other [Finite L] (γ : L → ℕ) (hk : ∀ i, parentMapProfile γ i ≠ 1) (a : L) :
    ∃ b, b ≠ a ∧ γ b = γ a := by
  let _ : Fintype L := Fintype.ofFinite L
  have hpos : parentMapProfile γ (γ a) ≠ 0 := Finsupp.mem_support_iff.mp (gamma_mem_support γ a)
  have h1 := hk (γ a)
  have h2 : 1 < parentMultiplicity γ (γ a) := by
    rw [← parentMapProfile_apply]; omega
  rw [parentMultiplicity, Nat.card_eq_fintype_card] at h2
  obtain ⟨u, v, huv⟩ := Fintype.one_lt_card_iff.mp h2
  by_cases hu : u.1 = a
  · exact ⟨v.1, fun h => huv (Subtype.ext (hu.trans h.symm)), v.2.trans (hu ▸ u.2).symm⟩
  · exact ⟨u.1, hu, u.2⟩

def xiCols (γ : L → ℕ) (c : (parentMapProfile γ).support → ℕ) : L → ℕ :=
  fun a => c ⟨γ a, gamma_mem_support γ a⟩ + 1

/-- Source: schweinsberg2000, sec. 3, pp. 10--11. -/
theorem xiCoagulate_bot_eq_ker_iff (γ : L → ℕ) (hk : ∀ i, parentMapProfile γ i ≠ 1)
    (z : ℕ → ℕ) :
    xiCoagulate (⊥ : Finpartition (univ : Finset L)) z = kerPartition γ ↔
      ∃ c : (parentMapProfile γ).support → ℕ, Function.Injective c ∧
        ∀ a, z (xiTau L a) = xiCols γ c a := by
  rw [xiCoagulate_bot_eq_iff]
  simp only [ker_part_eq_iff]
  constructor
  · intro h
    have hpos : ∀ a, 1 ≤ z (xiTau L a) := by
      intro a
      obtain ⟨b, hba, hγ⟩ := exists_other γ hk a
      rcases (h a b).mp hγ.symm with hab | ⟨_, h1⟩
      · exact absurd hab.symm hba
      · exact h1
    have hsame : ∀ a b, γ a = γ b → z (xiTau L a) = z (xiTau L b) := by
      intro a b hab
      rcases (h a b).mp hab with h1 | ⟨h1, _⟩
      · rw [h1]
      · exact h1
    have hrep : ∀ j : (parentMapProfile γ).support, ∃ a, γ a = j.1 := by
      intro j
      have : j.1 ∈ univ.image γ := by rw [← support_parentMapProfile]; exact j.2
      obtain ⟨a, _, ha⟩ := mem_image.mp this
      exact ⟨a, ha⟩
    choose rep hrep using hrep
    refine ⟨fun j => z (xiTau L (rep j)) - 1, ?_, ?_⟩
    · intro j j' hjj
      have h1 := hpos (rep j)
      have h2 := hpos (rep j')
      have h3 : z (xiTau L (rep j)) = z (xiTau L (rep j')) := by
        simp only at hjj
        omega
      have := (h (rep j) (rep j')).mpr (Or.inr ⟨h3, h1⟩)
      exact Subtype.ext ((hrep j).symm.trans (this.trans (hrep j')))
    · intro a
      simp only [xiCols]
      have := hsame a (rep ⟨γ a, gamma_mem_support γ a⟩) (by rw [hrep])
      have h1 := hpos a
      omega
  · rintro ⟨c, hc, hcol⟩ a b
    have hcol' : ∀ a, z (xiTau L a) = c ⟨γ a, gamma_mem_support γ a⟩ + 1 := hcol
    constructor
    · intro hab
      by_cases hba : a = b
      · exact Or.inl hba
      · right
        rw [hcol', hcol']
        have : (⟨γ a, gamma_mem_support γ a⟩ : (parentMapProfile γ).support) =
            ⟨γ b, gamma_mem_support γ b⟩ := Subtype.ext hab
        rw [this]
        exact ⟨rfl, by omega⟩
    · rintro (rfl | ⟨h1, _⟩)
      · rfl
      · rw [hcol', hcol'] at h1
        have := hc (by omega : c ⟨γ a, gamma_mem_support γ a⟩ = c ⟨γ b, gamma_mem_support γ b⟩)
        exact congrArg Subtype.val this

end Leaf

section Leaf2

variable {L : Type} [Fintype L] [DecidableEq L]

omit [DecidableEq L] in
theorem xiCols_prod (p : RankedMass) (γ : L → ℕ) (c : (parentMapProfile γ).support → ℕ) :
    ∏ a, p.1 (xiCols γ c a) = ∏ j : (parentMapProfile γ).support,
      (p.1 (c j + 1)) ^ (parentMapProfile γ j) := by
  classical
  let g : L → (parentMapProfile γ).support := fun a => ⟨γ a, gamma_mem_support γ a⟩
  have h1 : ∏ a, p.1 (xiCols γ c a) = ∏ a, (fun j => p.1 (c j + 1)) (g a) := rfl
  rw [h1, Finset.prod_comp (fun j => p.1 (c j + 1)) g]
  have himg : univ.image g = univ := by
    ext j
    simp only [mem_image, mem_univ, true_and, iff_true]
    have : j.1 ∈ univ.image γ := by rw [← support_parentMapProfile]; exact j.2
    obtain ⟨a, _, ha⟩ := mem_image.mp this
    exact ⟨a, Subtype.ext ha⟩
  rw [himg]
  apply Finset.prod_congr rfl
  intro j _
  congr 1
  rw [parentMapProfile_apply, parentMultiplicity, Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1
  ext a
  simp [g, Subtype.ext_iff]

/-- Source: schweinsberg2000, sec. 3, eq. (14)--(18), pp. 10--11. -/
theorem xiPaintboxLaw_bot_leaf (p : RankedMass) (γ : L → ℕ)
    (hk : ∀ i, parentMapProfile γ i ≠ 1) :
    xiPaintboxLaw p (⊥ : Finpartition (univ : Finset L)) {kerPartition γ} =
      xiInjPower p (parentMapProfile γ) := by
  classical
  rw [xiPaintboxLaw, Measure.map_apply (measurable_xiCoagulate _) (MeasurableSet.singleton _)]
  let cyl : {c : (parentMapProfile γ).support → ℕ // Function.Injective c} → Set (ℕ → ℕ) :=
    fun c => {z | ∀ a, z (xiTau L a) = xiCols γ c.1 a}
  have hpre : xiCoagulate (⊥ : Finpartition (univ : Finset L)) ⁻¹' {kerPartition γ} =
      ⋃ c, cyl c := by
    ext z
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, cyl, Set.mem_ofPred_eq]
    rw [xiCoagulate_bot_eq_ker_iff γ hk]
    constructor
    · rintro ⟨c, hc, h⟩; exact ⟨⟨c, hc⟩, h⟩
    · rintro ⟨⟨c, hc⟩, h⟩; exact ⟨c, hc, h⟩
  have hmeas : ∀ c, MeasurableSet (cyl c) := by
    intro c
    have : cyl c = ⋂ a, {z : ℕ → ℕ | z (xiTau L a) = xiCols γ c.1 a} := by
      ext z; simp [cyl]
    rw [this]
    exact MeasurableSet.iInter fun a =>
      measurableSet_eq_fun (measurable_pi_apply _) measurable_const
  have hdisj : Pairwise (Function.onFun Disjoint cyl) := by
    intro c c' hcc'
    rw [Function.onFun, Set.disjoint_left]
    intro z hz hz'
    apply hcc'
    apply Subtype.ext
    funext j
    have : j.1 ∈ univ.image γ := by rw [← support_parentMapProfile]; exact j.2
    obtain ⟨a, _, ha⟩ := mem_image.mp this
    have e1 := hz a
    have e2 := hz' a
    rw [e1] at e2
    simp only [xiCols] at e2
    have hj : (⟨γ a, gamma_mem_support γ a⟩ : (parentMapProfile γ).support) = j :=
      Subtype.ext ha
    rw [hj] at e2
    omega
  rw [hpre, measure_iUnion hdisj hmeas, xiInjPower]
  apply tsum_congr
  intro c
  change iidColourMeasure p.1 {z | ∀ a, z (xiTau L a) = xiCols γ c.1 a} = _
  rw [iidColourMeasure_cylinder p.1 (xiTau L) xiTau_injective, xiCols_prod]

end Leaf2

end Rhone.Coalescent.MohleSagitov.XiExpansion
