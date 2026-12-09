/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.TwoLocusGenerator
public import Rhone.LinearAlgebra.Recursion.Block
public import Rhone.LinearAlgebra.Recursion.Finite

/-! # The neutral two-locus generator on separately bounded locus counts -/

@[expose] public section

noncomputable section
namespace Rhone.Diffusion

open Finset MvPolynomial Rhone.LinearAlgebra.Recursion
variable {KA KB A B : ℕ}

def WithinLocusBudget (A B : ℕ) (ξ : Config KA KB) : Prop :=
  ξ.nA ≤ A ∧ ξ.nB ≤ B

abbrev LocusBudgetConfig (KA KB A B : ℕ) :=
  {ξ : Config KA KB // WithinLocusBudget A B ξ}

instance locusBudgetConfigFintype : Fintype (LocusBudgetConfig KA KB A B) :=
  ((Config.finite_le (KA := KA) (KB := KB) (A + B)).subset
    (fun _ (h : WithinLocusBudget A B _) => Nat.add_le_add h.1 h.2)).fintype

theorem rhs_eq_on_locusBudget (θA θB ρ : ℝ) (πA : Fin KA → ℝ) (πB : Fin KB → ℝ)
    (ξ : LocusBudgetConfig KA KB A B) {q q' : Config KA KB → ℝ}
    (h : ∀ (η : Config KA KB), WithinLocusBudget A B η → q η = q' η) :
    rhs θA θB ρ πA πB q ξ.val = rhs θA θB ρ πA πB q' ξ.val := by
  let k := ξ.val
  have hA : k.nA ≤ A := ξ.property.1
  have hB : k.nB ≤ B := ξ.property.2
  have inside (η : Config KA KB) (ha : η.nA ≤ k.nA) (hb : η.nB ≤ k.nB) :
      WithinLocusBudget A B η :=
    ⟨ha.trans hA, hb.trans hB⟩
  have term {η : Config KA KB} {w : ℕ} (hw : w ≠ 0 → WithinLocusBudget A B η) :
      (w : ℝ) * q η = (w : ℝ) * q' η := by
    by_cases hz : w = 0
    · simp [hz]
    · rw [h η (hw hz)]
  have dropA (i : Fin KA) (hi : k.a i ≠ 0) : WithinLocusBudget A B (k.dropA i) :=
    inside _ (k.dropA_lt hi).1.le (k.dropA_lt hi).2.le
  have dropB (j : Fin KB) (hj : k.b j ≠ 0) : WithinLocusBudget A B (k.dropB j) :=
    inside _ (k.dropB_lt hj).1.le (k.dropB_lt hj).2.le
  have coA (i : Fin KA) := term (w := k.coalA i) (η := k.dropA i)
    (fun hw => dropA i (fun hz => hw (k.coalA_eq_zero_of hz)))
  have coB (j : Fin KB) := term (w := k.coalB j) (η := k.dropB j)
    (fun hw => dropB j (fun hz => hw (k.coalB_eq_zero_of hz)))
  have coC (i : Fin KA) (j : Fin KB) := term (w := k.coalC i j) (η := k.dropC i j) (by
    intro hw
    have hc : k.c i j ≠ 0 := fun hz => hw (k.coalC_eq_zero_of hz)
    exact inside _ (k.dropC_lt hc).1.le (k.dropC_lt hc).2.le)
  have coAB (i : Fin KA) (j : Fin KB) := term (w := k.coalAB i j) (η := k.mergeAB i j) (by
    intro hw
    have ha : k.a i ≠ 0 := fun hz => hw (k.coalAB_eq_zero_left j hz)
    have hb : k.b j ≠ 0 := fun hz => hw (k.coalAB_eq_zero_right i hz)
    exact inside _ (k.mergeAB_same ha hb).1.le (k.mergeAB_same ha hb).2.le)
  have muA (i : Fin KA) := term (w := k.a i) (η := k.dropA i) (dropA i)
  have muB (j : Fin KB) := term (w := k.b j) (η := k.dropB j) (dropB j)
  have killA (i : Fin KA) (j : Fin KB) := term (w := k.c i j) (η := k.killA i j)
    (fun hc => inside _ (k.killA_lt hc).1.le (k.killA_lt hc).2.le)
  have killB (i : Fin KA) (j : Fin KB) := term (w := k.c i j) (η := k.killB i j)
    (fun hc => inside _ (k.killB_lt hc).1.le (k.killB_lt hc).2.le)
  have splitWeight (i : Fin KA) (j : Fin KB) := term (w := k.c i j) (η := k.split i j)
    (fun hc => inside _ (k.split_same hc).1.le (k.split_same hc).2.le)
  change rhs θA θB ρ πA πB q k = rhs θA θB ρ πA πB q' k
  simp only [rhs, coA, coB, coC, coAB, muA, muB, killA, killB, splitWeight]

open Classical in
def locusBudgetIndicator (ζ η : Config KA KB) : ℝ :=
  if η = ζ then 1 else 0

def locusBudgetGain (θA θB ρ : ℝ) (πA : Fin KA → ℝ) (πB : Fin KB → ℝ) :
    Matrix (LocusBudgetConfig KA KB A B) (LocusBudgetConfig KA KB A B) ℝ :=
  fun ξ ζ => rhs θA θB ρ πA πB (locusBudgetIndicator ζ.val) ξ.val

theorem locusBudgetGain_nonneg (θA θB ρ : ℝ) (hθA : 0 ≤ θA) (hθB : 0 ≤ θB)
    (hρ : 0 ≤ ρ) (πA : Fin KA → ℝ) (πB : Fin KB → ℝ)
    (hπA : ∀ i, 0 ≤ πA i) (hπB : ∀ j, 0 ≤ πB j)
    (ξ ζ : LocusBudgetConfig KA KB A B) : 0 ≤ locusBudgetGain θA θB ρ πA πB ξ ζ := by
  have hδ (η : Config KA KB) : 0 ≤ locusBudgetIndicator ζ.val η := by
    classical
    unfold locusBudgetIndicator
    split_ifs <;> norm_num
  unfold locusBudgetGain rhs
  repeat' (first
    | apply add_nonneg
    | apply mul_nonneg
    | apply Finset.sum_nonneg; intro _ _
    | exact hδ _
    | exact hπA _
    | exact hπB _
    | positivity)

private def rhsLinear (θA θB ρ : ℝ) (πA : Fin KA → ℝ) (πB : Fin KB → ℝ)
    (ξ : Config KA KB) : (Config KA KB → ℝ) →ₗ[ℝ] ℝ where
  toFun q := rhs θA θB ρ πA πB q ξ
  map_add' q q' := rhs_add θA θB ρ πA πB q q' ξ
  map_smul' r q := by
    change rhs θA θB ρ πA πB (fun η => r * q η) ξ = r * rhs θA θB ρ πA πB q ξ
    exact rhs_smul θA θB ρ πA πB r q ξ

theorem rhs_eq_sum_locusBudgetGain (θA θB ρ : ℝ) (πA : Fin KA → ℝ) (πB : Fin KB → ℝ)
    (ξ : LocusBudgetConfig KA KB A B) (q : Config KA KB → ℝ) :
    rhs θA θB ρ πA πB q ξ.val =
      ∑ ζ, locusBudgetGain θA θB ρ πA πB ξ ζ * q ζ.val := by
  classical
  let f : LocusBudgetConfig KA KB A B → Config KA KB → ℝ :=
    fun ζ => q ζ.val • locusBudgetIndicator ζ.val
  have hagree (η : Config KA KB) (hη : WithinLocusBudget A B η) : q η = (∑ ζ, f ζ) η := by
    rw [Finset.sum_apply, Finset.sum_eq_single ⟨η, hη⟩]
    · simp [f, locusBudgetIndicator]
    · intro ζ _ hζ
      have hne : η ≠ ζ.val := fun e => hζ (Subtype.ext e.symm)
      simp [f, locusBudgetIndicator, hne]
    · simp
  rw [rhs_eq_on_locusBudget θA θB ρ πA πB ξ hagree]
  change rhsLinear θA θB ρ πA πB ξ.val (∑ ζ, f ζ) = _
  rw [map_sum]
  simp only [f, map_smul, smul_eq_mul]
  exact sum_congr rfl fun ζ _ => mul_comm (q ζ.val) (locusBudgetGain θA θB ρ πA πB ξ ζ)

theorem eval_neutralGenerator_locusBudget (θA θB ρ : ℝ) {πA : Fin KA → ℝ}
    {πB : Fin KB → ℝ} (hπA : ∑ i, πA i = 1) (hπB : ∑ j, πB j = 1)
    {x : Fin KA × Fin KB → ℝ} (hx : ∑ g, x g = 1) (ξ : LocusBudgetConfig KA KB A B) :
    eval x (neutralGenerator θA θB ρ πA πB (sampleMonomial ξ.val)) =
      (∑ ζ, locusBudgetGain θA θB ρ πA πB ξ ζ * eval x (sampleMonomial ζ.val)) -
        diag θA θB ρ ξ.val * eval x (sampleMonomial ξ.val) := by
  rw [eval_neutralGenerator_sampleMonomial θA θB ρ hπA hπB hx,
    rhs_eq_sum_locusBudgetGain θA θB ρ πA πB ξ]

end Rhone.Diffusion
