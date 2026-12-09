/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.TwoLocus.MoranSelectionCoupling
public import Rhone.Diffusion.TwoLocus.MoranRecombiningTrace

/-! # Shared update weights and ancestry for the selected two-locus Moran chain -/

@[expose] public section

namespace Rhone.Diffusion

open Finset MarkovChain

variable {N KA KB : ℕ}

abbrev MoranSelectedLabel (N KA KB : ℕ) :=
  MoranRecombiningLabel N KA KB ⊕ (Fin N × Fin N × Fin N)

def moranOrdinaryCopy : MoranRecombiningLabel N KA KB → Bool
  | .inl (_, _, none) => true
  | _ => false

noncomputable def moranSelectedBranchWeight (N : ℕ) (σ : ℝ) : ℝ :=
  (N : ℝ)⁻¹ * (N : ℝ)⁻¹ * (N : ℝ)⁻¹ * (|σ| / N)

noncomputable def moranSelectedLabelWeight (N : ℕ) (θA θB ρ σ : ℝ)
    (πA : Fin KA → ℝ) (πB : Fin KB → ℝ) : MoranSelectedLabel N KA KB → ℝ
  | .inl e => moranRecombiningWeight N θA θB ρ πA πB e -
      if moranOrdinaryCopy e then (N : ℝ)⁻¹ * (N : ℝ)⁻¹ * (|σ| / N) else 0
  | .inr _ => moranSelectedBranchWeight N σ

noncomputable def moranSelectedLabelUpdate (i₀ : Fin KA) (σ : ℝ)
    (x : MoranPopulation N KA KB) : MoranSelectedLabel N KA KB → MoranPopulation N KA KB
  | .inl e => moranRecombiningUpdate x e
  | .inr (k, l, r) => moranSelectedUpdate i₀ σ x k l r

noncomputable def moranSelectedLabelTrace (i₀ : Fin KA) (σ : ℝ)
    (a : MoranAncestryTrace N KA KB) : MoranSelectedLabel N KA KB → MoranAncestryTrace N KA KB
  | .inl e => moranRecombiningTracePrepend a e
  | .inr (k, l, r) => moranSelectedTracePrepend i₀ σ a k l r

theorem moranSelectedLabelWeight_nonneg (hN : 0 < N)
    {θA θB ρ σ : ℝ} (hθA : 0 ≤ θA) (hθB : 0 ≤ θB) (hρ : 0 ≤ ρ)
    (hNθ : θA + θB + ρ + |σ| ≤ N) {πA : Fin KA → ℝ} {πB : Fin KB → ℝ}
    (hπA0 : ∀ i, 0 ≤ πA i) (hπB0 : ∀ j, 0 ≤ πB j)
    (e : MoranSelectedLabel N KA KB) : 0 ≤ moranSelectedLabelWeight N θA θB ρ σ πA πB e := by
  have hNr : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hBase : θA + θB + ρ ≤ N := (le_add_of_nonneg_right (abs_nonneg σ)).trans hNθ
  rcases e with (⟨k, l, _ | m⟩ | ⟨k, l, r⟩) | ⟨k, l, r⟩
  · simp only [moranSelectedLabelWeight, moranOrdinaryCopy, ↓reduceIte,
      moranRecombiningWeight, moranMutationWeight, ← mul_sub]
    apply mul_nonneg (by positivity)
    rw [sub_sub, sub_sub, sub_sub, ← add_div, ← add_div, ← add_div, sub_nonneg, div_le_iff₀ hNr]
    simpa only [← add_assoc, one_mul] using hNθ
  · simpa only [moranSelectedLabelWeight, moranOrdinaryCopy, Bool.false_eq_true,
      ↓reduceIte, sub_zero] using
      moranRecombiningWeight_nonneg hN hθA hθB hρ hBase hπA0 hπB0 (.inl (k, l, some m))
  · simpa only [moranSelectedLabelWeight, moranOrdinaryCopy, Bool.false_eq_true,
      ↓reduceIte, sub_zero] using
      moranRecombiningWeight_nonneg hN hθA hθB hρ hBase hπA0 hπB0 (.inr (k, l, r))
  · simp only [moranSelectedLabelWeight, moranSelectedBranchWeight]
    positivity

theorem sum_moranSelectedBranchWeight_death (hN : 0 < N) (σ : ℝ) (F : Fin N → ℝ) :
    (∑ k : Fin N, ∑ _l : Fin N, ∑ _r : Fin N, moranSelectedBranchWeight N σ * F k) =
      ∑ k : Fin N, (N : ℝ)⁻¹ * (|σ| / N) * F k := by
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  apply sum_congr rfl
  intro k _
  simp only [moranSelectedBranchWeight, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

theorem sum_moranSelectedWeight_neutral_part (θA θB ρ σ : ℝ)
    (πA : Fin KA → ℝ) (πB : Fin KB → ℝ) (F : MoranRecombiningLabel N KA KB → ℝ) :
    (∑ e, moranSelectedLabelWeight N θA θB ρ σ πA πB (.inl e) * F e) =
      (∑ e, moranRecombiningWeight N θA θB ρ πA πB e * F e) -
        ∑ k : Fin N, ∑ l : Fin N, (N : ℝ)⁻¹ * (N : ℝ)⁻¹ * (|σ| / N) *
          F (.inl (k, l, none)) := by
  simp only [moranSelectedLabelWeight, sub_mul, sum_sub_distrib, Fintype.sum_sum_type,
    Fintype.sum_prod_type, moranOrdinaryCopy, Bool.false_eq_true, ↓reduceIte, zero_mul,
    sum_const_zero, add_zero, Fintype.sum_option]

theorem sum_moranSelectedLabelWeight (hN : 0 < N) (θA θB ρ σ : ℝ)
    {πA : Fin KA → ℝ} {πB : Fin KB → ℝ}
    (hπA : ∑ i, πA i = 1) (hπB : ∑ j, πB j = 1) :
    ∑ e, moranSelectedLabelWeight N θA θB ρ σ πA πB e = 1 := by
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hBase := sum_moranSelectedWeight_neutral_part (N := N) θA θB ρ σ πA πB (fun _ => 1)
  simp only [mul_one] at hBase
  have hAdd := sum_moranSelectedBranchWeight_death hN σ (fun _ => 1)
  simp only [mul_one] at hAdd
  rw [Fintype.sum_sum_type, hBase, sum_moranRecombiningWeight hN θA θB ρ hπA hπB]
  simp only [moranSelectedLabelWeight, Fintype.sum_prod_type]
  rw [hAdd]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

noncomputable def moranSelectedTraceChain (hN : 0 < N)
    {θA θB ρ : ℝ} (σ : ℝ) (hθA : 0 ≤ θA) (hθB : 0 ≤ θB) (hρ : 0 ≤ ρ)
    (hNθ : θA + θB + ρ + |σ| ≤ N) {πA : Fin KA → ℝ} {πB : Fin KB → ℝ}
    (hπA0 : ∀ i, 0 ≤ πA i) (hπB0 : ∀ j, 0 ≤ πB j)
    (hπA : ∑ i, πA i = 1) (hπB : ∑ j, πB j = 1) (i₀ : Fin KA) :
    FinChain (MoranAncestryTrace N KA KB) :=
  FinChain.ofWeightedUpdate (moranSelectedLabelWeight N θA θB ρ σ πA πB)
    (moranSelectedLabelWeight_nonneg hN hθA hθB hρ hNθ hπA0 hπB0)
    (sum_moranSelectedLabelWeight hN θA θB ρ σ hπA hπB) (moranSelectedLabelTrace i₀ σ)

theorem moranChain_expect_selectedUpdate {θA θB ρ : ℝ}
    (hθA : 0 ≤ θA) (hθB : 0 ≤ θB) (hρ : 0 ≤ ρ)
    {πA : Fin KA → ℝ} {πB : Fin KB → ℝ} (hπA0 : ∀ i, 0 ≤ πA i) (hπB0 : ∀ j, 0 ≤ πB j)
    (hπA : ∑ i, πA i = 1) (hπB : ∑ j, πB j = 1) (i₀ : Fin KA) (σ : ℝ) (n : ℕ)
    (F : MoranPopulation (n + moranOffset θA θB ρ σ) KA KB → ℝ)
    (ω : MoranPopulation (n + moranOffset θA θB ρ σ) KA KB) :
    let N := n + moranOffset θA θB ρ σ
    (moranChain hθA hθB hρ hπA0 hπB0 hπA hπB i₀ σ n).expect F ω =
      ∑ e, moranSelectedLabelWeight N θA θB ρ σ πA πB e *
        F (moranSelectedLabelUpdate i₀ σ ω e) := by
  classical
  intro N
  have hN : 0 < N := moranOffset_pos θA θB ρ σ n
  let T (k : Fin N) (g : Fin KA × Fin KB) := F (Function.update ω k g)
  have hRate (k : Fin N) :
      (∑ g, moranRate θA θB ρ πA πB i₀ σ N (moranFreq N ω) g * T k g) =
      (∑ g, moranRate θA θB ρ πA πB i₀ 0 N (moranFreq N ω) g * T k g) -
        (|σ| / (N : ℝ)) * (∑ l : Fin N, (N : ℝ)⁻¹ * T k (ω l)) +
        (|σ| / (N : ℝ)) * (∑ l : Fin N, (N : ℝ)⁻¹ * ∑ r : Fin N, (N : ℝ)⁻¹ *
          T k (preferSecond (moranPreferred i₀ σ) (ω l) (ω r))) :=
    moranRate_selected_decomposition θA θB ρ πA πB i₀ σ ω (T k) hN
  rw [moranChain_expect]
  have hFactor :
      (∑ k : Fin N, ∑ g, (N : ℝ)⁻¹ *
        moranRate θA θB ρ πA πB i₀ σ N (moranFreq N ω) g * T k g) =
      ∑ k : Fin N, (N : ℝ)⁻¹ * ∑ g, moranRate θA θB ρ πA πB i₀ σ N (moranFreq N ω) g * T k g := by
    simp only [mul_sum, mul_assoc]
  change (∑ k : Fin N, ∑ g, (N : ℝ)⁻¹ *
    moranRate θA θB ρ πA πB i₀ σ N (moranFreq N ω) g * T k g) = _
  rw [hFactor]
  have hNeutral (k : Fin N) :
      (∑ g, moranRate θA θB ρ πA πB i₀ 0 N (moranFreq N ω) g * T k g) =
      (∑ l : Fin N, ∑ m, (N : ℝ)⁻¹ *
        (moranMutationWeight N θA θB πA πB m - (if m = none then ρ / N else 0)) *
          T k (moranMutate (ω l) m)) +
      ∑ l : Fin N, ∑ r : Fin N, (N : ℝ)⁻¹ * (N : ℝ)⁻¹ * (ρ / N) *
        T k ((ω l).1, (ω r).2) :=
    sum_moranRate_recombining_neutral θA θB ρ πA πB i₀ ω (T k)
  simp_rw [hRate, hNeutral]
  rw [Fintype.sum_sum_type]
  simp only [moranSelectedLabelUpdate]
  rw [sum_moranSelectedWeight_neutral_part θA θB ρ σ πA πB
    (fun e => F (moranRecombiningUpdate ω e))]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, moranSelectedLabelWeight,
    moranRecombiningWeight, moranRecombiningUpdate, moranSelectedBranchWeight, moranSelectedUpdate,
    moranSharedUpdate, moranMutate, T, mul_add, mul_sub, mul_sum, ← mul_assoc,
    sum_add_distrib, sum_sub_distrib]
  dsimp only [N]
  ring_nf

theorem moranSelectedTraceChain_expectN_output
    {θA θB ρ : ℝ} (hθA : 0 ≤ θA) (hθB : 0 ≤ θB) (hρ : 0 ≤ ρ)
    {πA : Fin KA → ℝ} {πB : Fin KB → ℝ} (hπA0 : ∀ i, 0 ≤ πA i) (hπB0 : ∀ j, 0 ≤ πB j)
    (hπA : ∑ i, πA i = 1) (hπB : ∑ j, πB j = 1) (i₀ : Fin KA) (σ : ℝ) (n m : ℕ)
    (f : MoranPopulation (n + moranOffset θA θB ρ σ) KA KB → ℝ)
    (x : MoranPopulation (n + moranOffset θA θB ρ σ) KA KB) :
    let N := n + moranOffset θA θB ρ σ
    let hN0 : 0 < N := moranOffset_pos θA θB ρ σ n
    let hNθ : θA + θB + ρ + |σ| ≤ (N : ℝ) := le_moranOffset θA θB ρ σ n
    (moranSelectedTraceChain hN0 σ hθA hθB hρ hNθ hπA0 hπB0 hπA hπB i₀).expectN m
      (fun a => f (a.output x)) moranTraceInitial =
    (moranChain hθA hθB hρ hπA0 hπB0 hπA hπB i₀ σ n).expectN m f x := by
  intro N hN0 hNθ
  let T := moranSelectedTraceChain hN0 σ hθA hθB hρ hNθ hπA0 hπB0 hπA hπB i₀
  let C := moranChain hθA hθB hρ hπA0 hπB0 hπA hπB i₀ σ n
  change T.expectN m (fun a => f (a.output x)) moranTraceInitial = C.expectN m f x
  induction m generalizing x with
  | zero => simp [FinChain.expectN_zero, moranTraceInitial]
  | succ m ih =>
      have h (a : MoranAncestryTrace N KA KB) :
          T.expect (fun b => f (b.output x)) a =
            ∑ e, moranSelectedLabelWeight N θA θB ρ σ πA πB e *
              f (a.output (moranSelectedLabelUpdate i₀ σ x e)) := by
        dsimp only [T]
        rw [moranSelectedTraceChain, FinChain.expect_ofWeightedUpdate]
        apply sum_congr rfl
        intro e _
        rcases e with e | ⟨k, l, r⟩ <;> rfl
      have h' (g : MoranPopulation N KA KB → ℝ) : C.expect g x =
          ∑ e : MoranSelectedLabel N KA KB, moranSelectedLabelWeight N θA θB ρ σ πA πB e *
            g (moranSelectedLabelUpdate i₀ σ x e) :=
        moranChain_expect_selectedUpdate hθA hθB hρ hπA0 hπB0 hπA hπB i₀ σ n g x
      rw [T.expectN_succ', show T.expect (fun a => f (a.output x)) = _ from funext h,
        T.expectN_sum_mul]
      calc
        _ = ∑ e : MoranSelectedLabel N KA KB, moranSelectedLabelWeight N θA θB ρ σ πA πB e *
            C.expectN m f (moranSelectedLabelUpdate i₀ σ x e) := by
          apply Finset.sum_congr rfl
          intro e _
          exact congrArg (_ * ·) (ih (moranSelectedLabelUpdate i₀ σ x e))
        _ = _ := by rw [C.expectN_succ, h']

end Rhone.Diffusion
