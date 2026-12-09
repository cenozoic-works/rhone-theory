/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.TwoLocus.MoranRecombiningCoupling

/-! # Two-candidate birth and ancestral dependencies for selected Moran updates -/

@[expose] public section

namespace Rhone.Diffusion

open Finset MvPolynomial MarkovChain

variable {N KA KB : ℕ}

def preferSecond {G : Type*} (preferred : G → Bool) (g h : G) : G :=
  if !preferred g && preferred h then h else g

theorem sum_preferSecond {G : Type*} [Fintype G] (preferred : G → Bool)
    (x F : G → ℝ) (hx : ∑ g, x g = 1) :
    let p := ∑ g, x g * (if preferred g then 1 else 0)
    (∑ g, x g * ∑ h, x h * F (preferSecond preferred g h)) =
      ∑ g, x g * (1 + (if preferred g then 1 else 0) - p) * F g := by
  intro p
  let b (g : G) : ℝ := if preferred g then 1 else 0
  let M := ∑ g, x g * F g
  let Q := ∑ g, x g * b g * F g
  have h1 (g h : G) : F (preferSecond preferred g h) =
      F g + (1 - b g) * b h * (F h - F g) := by
    cases hg : preferred g <;> cases hh : preferred h <;>
      simp [preferSecond, b, hg, hh]
  have h2 (g : G) : (∑ h, x h * F (preferSecond preferred g h)) =
      F g + (1 - b g) * (Q - p * F g) := by
    calc
      _ = ∑ h, (x h * F g + (1 - b g) * (x h * b h * F h - (x h * b h) * F g)) := by
        apply sum_congr rfl
        intro h _
        rw [h1]
        ring
      _ = _ := by
        simp only [sum_add_distrib, ← mul_sum, sum_sub_distrib, ← sum_mul, hx, one_mul, Q, p, b]
  have hb : (∑ g, x g * (1 - b g)) = 1 - p := by
    simp only [mul_sub, mul_one, sum_sub_distrib, p, b, hx]
  have hbF : (∑ g, x g * (1 - b g) * F g) = M - Q := by
    simp only [mul_sub, sub_mul, mul_one, sum_sub_distrib, M, Q]
  calc
    _ = ∑ g, (x g * F g + (x g * (1 - b g)) * Q - (x g * (1 - b g) * F g) * p) := by
      apply sum_congr rfl
      intro g _
      rw [h2]
      ring
    _ = M + (1 - p) * Q - (M - Q) * p := by
      simp only [sum_sub_distrib, sum_add_distrib, ← sum_mul, hb, hbF, M]
    _ = M + Q - M * p := by ring
    _ = ∑ g, (x g * F g + x g * b g * F g - p * (x g * F g)) := by
      simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, M, Q]
      ring
    _ = _ := by
      apply sum_congr rfl
      intro g _
      change _ = x g * (1 + b g - p) * F g
      ring

def moranPreferred (i₀ : Fin KA) (σ : ℝ) [Decidable (0 ≤ σ)] (g : Fin KA × Fin KB) : Bool :=
  if 0 ≤ σ then decide (g.1 = i₀) else decide (g.1 ≠ i₀)

noncomputable def moranSelectedUpdate (i₀ : Fin KA) (σ : ℝ)
    (ω : MoranPopulation N KA KB) (k l r : Fin N) : MoranPopulation N KA KB :=
  Function.update ω k (preferSecond (moranPreferred i₀ σ) (ω l) (ω r))

theorem moranPreferred_selectionTilt (i₀ : Fin KA) (σ : ℝ) [Decidable (0 ≤ σ)]
    (x : Fin KA × Fin KB → ℝ) (hx : ∑ g, x g = 1) (g : Fin KA × Fin KB) :
    |σ| * ((if moranPreferred i₀ σ g then 1 else 0) -
      ∑ h, x h * (if moranPreferred i₀ σ h then 1 else 0)) =
    σ * ((if g.1 = i₀ then 1 else 0) - ∑ h, x h * (if h.1 = i₀ then 1 else 0)) := by
  by_cases hs : 0 ≤ σ
  · simp [moranPreferred, hs, abs_of_nonneg hs]
  · have hmark (h : Fin KA × Fin KB) :
        (if moranPreferred i₀ σ h then (1 : ℝ) else 0) = 1 - (if h.1 = i₀ then 1 else 0) := by
      by_cases hi : h.1 = i₀ <;> simp [moranPreferred, hs, hi]
    simp only [hmark, mul_sub, mul_one, sum_sub_distrib, hx, abs_of_neg (lt_of_not_ge hs)]
    ring

theorem sum_preferSecond_empirical (i₀ : Fin KA) (σ : ℝ)
    (ω : MoranPopulation N KA KB) (F : Fin KA × Fin KB → ℝ) (hN : 0 < N) :
    let x := moranFreq N ω
    let p := ∑ h, x h * (if h.1 = i₀ then 1 else 0)
    |σ| * (∑ l : Fin N, (N : ℝ)⁻¹ * ∑ r : Fin N, (N : ℝ)⁻¹ *
      F (preferSecond (moranPreferred i₀ σ) (ω l) (ω r))) =
      ∑ g, x g * (|σ| + σ * ((if g.1 = i₀ then 1 else 0) - p)) * F g := by
  classical
  intro x p
  have hx : ∑ g, x g = 1 := (moranFreq_mem_gameteSimplex hN ω).2
  let G (g : Fin KA × Fin KB) :=
    ∑ h, x h * F (preferSecond (moranPreferred i₀ σ) g h)
  have hInner (l : Fin N) :
      (∑ r : Fin N, (N : ℝ)⁻¹ * F (preferSecond (moranPreferred i₀ σ) (ω l) (ω r))) =
        G (ω l) :=
    sum_inv_mul_comp_eq_sum_moranFreq ω (fun h => F (preferSecond (moranPreferred i₀ σ) (ω l) h))
  simp_rw [hInner]
  rw [sum_inv_mul_comp_eq_sum_moranFreq ω G]
  change |σ| * (∑ g, x g * ∑ h, x h * F (preferSecond (moranPreferred i₀ σ) g h)) = _
  rw [sum_preferSecond _ _ _ hx]
  simp only [mul_sum]
  apply sum_congr rfl
  intro g _
  have h := moranPreferred_selectionTilt i₀ σ x hx g
  dsimp only [p]
  linear_combination x g * F g * h

def moranSelectedPredecessorsA (sA sB : Finset (Fin N)) (k l r : Fin N) : Finset (Fin N) :=
  if k ∈ sA ∪ sB then insert l (insert r (sA.erase k)) else sA

def moranSelectedPredecessorsB (sB : Finset (Fin N)) (k l r : Fin N) : Finset (Fin N) :=
  if k ∈ sB then insert l (insert r (sB.erase k)) else sB

theorem moranSelectedPredecessors_card_add_le (sA sB : Finset (Fin N)) (k l r : Fin N) :
    (moranSelectedPredecessorsA sA sB k l r).card +
      (moranSelectedPredecessorsB sB k l r).card ≤ sA.card + sB.card + 3 := by
  have hcard (s : Finset (Fin N)) :
      (insert l (insert r (s.erase k))).card ≤ (s.erase k).card + 2 := by
    have hl := card_insert_le l (insert r (s.erase k))
    have hr := card_insert_le r (s.erase k)
    omega
  by_cases hB : k ∈ sB
  · have hU : k ∈ sA ∪ sB := mem_union_right _ hB
    simp only [moranSelectedPredecessorsA, moranSelectedPredecessorsB,
      ite_eq_left hU, ite_eq_left hB]
    have hcA := hcard sA
    have hcB := hcard sB
    have heA := card_erase_le (s := sA) (a := k)
    have heB := card_erase_add_one hB
    omega
  · by_cases hA : k ∈ sA
    · have hU : k ∈ sA ∪ sB := mem_union_left _ hA
      simp only [moranSelectedPredecessorsA, moranSelectedPredecessorsB,
        ite_eq_left hU, ite_eq_right hB]
      have hcA := hcard sA
      have heA := card_erase_add_one hA
      omega
    · have hU : k ∉ sA ∪ sB := by simp [hA, hB]
      simp only [moranSelectedPredecessorsA, moranSelectedPredecessorsB,
        ite_eq_right hU, ite_eq_right hB, Nat.le_add_right]

private theorem mem_moranSelectedPredecessorsA_of_ne {sA sB : Finset (Fin N)}
    {j k l r : Fin N} (hj : j ∈ sA) (hjk : j ≠ k) :
    j ∈ moranSelectedPredecessorsA sA sB k l r := by
  unfold moranSelectedPredecessorsA
  split
  · exact mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨hjk, hj⟩))
  · exact hj

private theorem mem_moranSelectedPredecessorsB_of_ne {sB : Finset (Fin N)}
    {j k l r : Fin N} (hj : j ∈ sB) (hjk : j ≠ k) :
    j ∈ moranSelectedPredecessorsB sB k l r := by
  unfold moranSelectedPredecessorsB
  split
  · exact mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨hjk, hj⟩))
  · exact hj

theorem moranSelectedUpdate_agrees_on (i₀ : Fin KA) (σ : ℝ)
    {x y : MoranPopulation N KA KB} {sA sB : Finset (Fin N)} {k l r : Fin N}
    (hA : ∀ j ∈ moranSelectedPredecessorsA sA sB k l r, (x j).1 = (y j).1)
    (hB : ∀ j ∈ moranSelectedPredecessorsB sB k l r, (x j).2 = (y j).2) :
    (∀ j ∈ sA, (moranSelectedUpdate i₀ σ x k l r j).1 = (moranSelectedUpdate i₀ σ y k l r j).1) ∧
    (∀ j ∈ sB,
      (moranSelectedUpdate i₀ σ x k l r j).2 = (moranSelectedUpdate i₀ σ y k l r j).2) := by
  classical
  have hParentsA (hk : k ∈ sA ∪ sB) : (x l).1 = (y l).1 ∧ (x r).1 = (y r).1 := by
    constructor
    · exact hA l (by simp [moranSelectedPredecessorsA, hk])
    · exact hA r (by simp [moranSelectedPredecessorsA, hk])
  have hParentsB (hk : k ∈ sB) : (x l).2 = (y l).2 ∧ (x r).2 = (y r).2 := by
    constructor
    · exact hB l (by simp [moranSelectedPredecessorsB, hk])
    · exact hB r (by simp [moranSelectedPredecessorsB, hk])
  have hChoice (hk : k ∈ sA ∪ sB) :
      ((!moranPreferred i₀ σ (x l)) && moranPreferred i₀ σ (x r)) =
        ((!moranPreferred i₀ σ (y l)) && moranPreferred i₀ σ (y r)) := by
    simp only [moranPreferred, (hParentsA hk).1, (hParentsA hk).2]
  constructor
  · intro j hj
    by_cases he : j = k
    · subst j
      have hk : k ∈ sA ∪ sB := mem_union_left _ hj
      simp only [moranSelectedUpdate, Function.update_self, preferSecond, hChoice hk]
      split
      · exact (hParentsA hk).2
      · exact (hParentsA hk).1
    · simp only [moranSelectedUpdate, Function.update_of_ne he]
      exact hA j (mem_moranSelectedPredecessorsA_of_ne hj he)
  · intro j hj
    by_cases he : j = k
    · subst j
      have hk : k ∈ sA ∪ sB := mem_union_right _ hj
      simp only [moranSelectedUpdate, Function.update_self, preferSecond, hChoice hk]
      split
      · exact (hParentsB hj).2
      · exact (hParentsB hj).1
    · simp only [moranSelectedUpdate, Function.update_of_ne he]
      exact hB j (mem_moranSelectedPredecessorsB_of_ne hj he)

noncomputable def moranSelectedTracePrepend (i₀ : Fin KA) (σ : ℝ)
    (a : MoranAncestryTrace N KA KB) (k l r : Fin N) : MoranAncestryTrace N KA KB where
  output := fun x => moranSelectedUpdate i₀ σ x k l r |> a.output
  activeA := moranSelectedPredecessorsA a.activeA a.activeB k l r
  activeB := moranSelectedPredecessorsB a.activeB k l r
  isDetermined := by
    intro x y ha hb
    have ⟨hA, hB⟩ := moranSelectedUpdate_agrees_on i₀ σ ha hb
    exact a.isDetermined _ _ hA hB

theorem moranRate_selected_decomposition (θA θB ρ : ℝ) (πA : Fin KA → ℝ)
    (πB : Fin KB → ℝ) (i₀ : Fin KA) (σ : ℝ) (ω : MoranPopulation N KA KB)
    (F : Fin KA × Fin KB → ℝ) (hN : 0 < N) :
    let x := moranFreq N ω
    (∑ g, moranRate θA θB ρ πA πB i₀ σ N x g * F g) =
    (∑ g, moranRate θA θB ρ πA πB i₀ 0 N x g * F g) -
      (|σ| / (N : ℝ)) * (∑ l : Fin N, (N : ℝ)⁻¹ * F (ω l)) +
      (|σ| / (N : ℝ)) * (∑ l : Fin N, (N : ℝ)⁻¹ * ∑ r : Fin N, (N : ℝ)⁻¹ *
        F (preferSecond (moranPreferred i₀ σ) (ω l) (ω r))) := by
  classical
  intro x
  let p := ∑ h, x h * (if h.1 = i₀ then 1 else 0)
  have hp : p = eval x (margA i₀) := by
    simp only [p, Fintype.sum_prod_type, margA, map_sum, eval_X, mul_ite, mul_one, mul_zero]
    simp_rw [sum_ite_irrel]
    simp only [sum_const_zero, sum_ite_eq', mem_univ, ↓reduceIte]
  have hRate (g : Fin KA × Fin KB) :
      moranRate θA θB ρ πA πB i₀ σ N x g =
        moranRate θA θB ρ πA πB i₀ 0 N x g +
          (N : ℝ)⁻¹ * σ * ((if g.1 = i₀ then 1 else 0) - p) * x g := by
    simp only [hp, moranRate, twoLocusDrift, map_add, map_mul, eval_C, map_sub, eval_X,
      zero_mul, add_zero]
    ring
  let E := ∑ l : Fin N, (N : ℝ)⁻¹ * ∑ r : Fin N, (N : ℝ)⁻¹ *
    F (preferSecond (moranPreferred i₀ σ) (ω l) (ω r))
  have he : |σ| * E =
      ∑ g, x g * (|σ| + σ * ((if g.1 = i₀ then 1 else 0) - p)) * F g :=
    sum_preferSecond_empirical i₀ σ ω F hN
  change _ = _ - (|σ| / (N : ℝ)) * _ + (|σ| / (N : ℝ)) * E
  rw [div_eq_inv_mul, mul_assoc (N : ℝ)⁻¹ |σ| E, he,
    sum_inv_mul_comp_eq_sum_moranFreq ω F, sub_add_eq_add_sub, add_sub_assoc]
  simp only [hRate, add_mul, sum_add_distrib, mul_sum, x]
  congr 1
  rw [← Finset.sum_sub_distrib]
  apply sum_congr rfl
  intro g _
  ring

end Rhone.Diffusion
