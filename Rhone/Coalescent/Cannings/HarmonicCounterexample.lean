/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.VariableSize.VariableCanningsIbd

/-! # A census-only harmonic mean fails for varying Cannings census -/

@[expose] public section
noncomputable section

namespace Rhone.Coalescent.VariableCanningsIbd

open Finset Rhone.MarkovChain.EffectiveSize

private def permuteRosterIndex {P : ℕ} (τ : Equiv.Perm (Fin P)) :
    Equiv.Perm (Fin P) ≃ Equiv.Perm (Fin P) where
  toFun σ := τ.trans σ
  invFun σ := τ.symm.trans σ
  left_inv σ := by ext a; simp
  right_inv σ := by ext a; simp

def symmetrizedLaw {P C : ℕ} {Ω : Type*} [Fintype Ω]
    (w : Ω → ℝ) (ν : Ω → Fin P → ℕ) (hw : ∀ ω, 0 ≤ w ω)
    (hs : ∑ ω, w ω = 1) (hν : ∀ ω, ∑ a, ν ω a = C) :
    OffspringLaw P C (Ω × Equiv.Perm (Fin P)) where
  w x := w x.1 / Fintype.card (Equiv.Perm (Fin P))
  ν x a := ν x.1 (x.2 a)
  w_nonneg x := div_nonneg (hw _) (Nat.cast_nonneg _)
  sum_w := by
    have hcard : (Fintype.card (Equiv.Perm (Fin P)) : ℝ) ≠ 0 := by
      exact_mod_cast (Fintype.card_pos (α := Equiv.Perm (Fin P))).ne'
    rw [Fintype.sum_prod_type]
    simp only [sum_const, card_univ, nsmul_eq_mul]
    simp_rw [mul_div_cancel₀ (w _) hcard]
    exact hs
  sum_ν x := (Equiv.sum_comp x.2 (ν x.1)).trans (hν _)
  exchangeable τ f := by
    apply Fintype.sum_equiv ((Equiv.refl Ω).prodCongr (permuteRosterIndex τ))
    intro x
    rfl

theorem symmetrizedLaw_pairCoal {P C : ℕ} {Ω : Type*} [Fintype Ω]
    (w : Ω → ℝ) (ν : Ω → Fin P → ℕ) (hw : ∀ ω, 0 ≤ w ω)
    (hs : ∑ ω, w ω = 1) (hν : ∀ ω, ∑ a, ν ω a = C) :
    (symmetrizedLaw w ν hw hs hν).pairCoal =
      (∑ ω, w ω * ∑ a, (ν ω a : ℝ) * ((ν ω a : ℝ) - 1)) / pairDen C := by
  rw [pairCoal_factorial]
  congr 1
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro ω _
  have e (σ : Equiv.Perm (Fin P)) :
      (∑ a, ((symmetrizedLaw w ν hw hs hν).ν (ω, σ) a : ℝ) *
        (((symmetrizedLaw w ν hw hs hν).ν (ω, σ) a : ℝ) - 1)) =
      ∑ a, (ν ω a : ℝ) * ((ν ω a : ℝ) - 1) :=
    Equiv.sum_comp σ (fun a => (ν ω a : ℝ) * ((ν ω a : ℝ) - 1))
  simp_rw [e]
  have hcard : (Fintype.card (Equiv.Perm (Fin P)) : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos (α := Equiv.Perm (Fin P))).ne'
  simp only [symmetrizedLaw, sum_const, card_univ, nsmul_eq_mul]
  rw [← mul_assoc, mul_div_cancel₀ _ hcard]

def composedNonidentity {P C D : ℕ} {Ω Ψ A : Type*}
    [Fintype Ω] [Fintype Ψ] [DecidableEq A]
    (U : OffspringLaw P C Ω) (V : OffspringLaw C D Ψ) (g : Fin P → A) : ℝ :=
  ∑ ω, U.w ω * (1 - V.childIbd (childLabels U g ω))

theorem composedNonidentity_eq {P C D : ℕ} {Ω Ψ A : Type*}
    [Fintype Ω] [Fintype Ψ] [DecidableEq A]
    (U : OffspringLaw P C Ω) (V : OffspringLaw C D Ψ)
    (hP : 2 ≤ P) (hC : 2 ≤ C) (hD : 2 ≤ D) (g : Fin P → A) :
    composedNonidentity U V g =
      (1 - V.pairCoal) * (1 - U.pairCoal) * (1 - distinctCopyIbd P g) := by
  unfold composedNonidentity
  simp_rw [childIbd_recursion V hC hD]
  calc
    _ = (1 - V.pairCoal) * (∑ ω, U.w ω -
        ∑ ω, U.w ω * distinctCopyIbd C (childLabels U g ω)) := by
      rw [← sum_sub_distrib, mul_sum]
      apply sum_congr rfl
      intro ω _
      ring
    _ = _ := by
      rw [U.sum_w, ← childIbd_eq_sample_expectation, childIbd_recursion U hP hC]
      ring

def equalExpansion : OffspringLaw 2 4 (Unit × Equiv.Perm (Fin 2)) :=
  symmetrizedLaw (fun _ : Unit => 1) (fun _ _ => 2) (by simp) (by simp) (by simp)

def binomialExpansionWeight (k : Fin 5) : ℝ := (Nat.choose 4 k.val : ℝ) / 16

def binomialExpansionRoster (k : Fin 5) (a : Fin 2) : ℕ :=
  if a = 0 then k.val else 4 - k.val

def binomialExpansion : OffspringLaw 2 4 (Fin 5 × Equiv.Perm (Fin 2)) :=
  symmetrizedLaw binomialExpansionWeight binomialExpansionRoster (by intro k; unfold binomialExpansionWeight; positivity)
    (by
      have hc : Nat.choose 4 2 = 6 := by decide
      norm_num [binomialExpansionWeight, Fin.sum_univ_succ, hc]) (by
      intro k
      rw [Fin.sum_univ_two]
      simp [binomialExpansionRoster]
      omega)

def uniformContraction : OffspringLaw 4 2 (Unit × Equiv.Perm (Fin 4)) :=
  symmetrizedLaw (fun _ : Unit => 1) (fun _ => ![1, 1, 0, 0])
    (by simp) (by simp) (by norm_num [Fin.sum_univ_succ])

theorem equalExpansion_pairCoal : equalExpansion.pairCoal = 1 / 3 := by
  unfold equalExpansion
  rw [symmetrizedLaw_pairCoal]
  norm_num [pairDen, Fin.sum_univ_succ]

theorem binomialExpansion_pairCoal : binomialExpansion.pairCoal = 1 / 2 := by
  unfold binomialExpansion
  rw [symmetrizedLaw_pairCoal]
  have hc : Nat.choose 4 2 = 6 := by decide
  norm_num [pairDen, binomialExpansionRoster, binomialExpansionWeight, Fin.sum_univ_succ, hc]

theorem uniformContraction_pairCoal : uniformContraction.pairCoal = 0 := by
  unfold uniformContraction
  rw [symmetrizedLaw_pairCoal]
  norm_num [pairDen, Fin.sum_univ_succ]

theorem harmonicMean_cannings_two_four_counterexample :
    (2 : ℝ) / (1 / 2 + 1 / 4) = 8 / 3 ∧
    composedNonidentity equalExpansion uniformContraction (id : Fin 2 → Fin 2) = 2 / 3 ∧
    composedNonidentity binomialExpansion uniformContraction (id : Fin 2 → Fin 2) = 1 / 2 := by
  have hF : distinctCopyIbd 2 (id : Fin 2 → Fin 2) = 0 := by
    rw [Rhone.Coalescent.EffectiveSize.distinctCopyIbd_eq_sum_sub]
    norm_num [Fin.sum_univ_succ]
  rw [composedNonidentity_eq _ _ (by decide) (by decide) (by decide),
    composedNonidentity_eq _ _ (by decide) (by decide) (by decide),
    equalExpansion_pairCoal, binomialExpansion_pairCoal, uniformContraction_pairCoal, hF]
  norm_num

theorem no_harmonicMeanOnly_cannings_two_four_cycle :
    ¬ ∃ f : ℝ → ℝ, ∀ (Ω Ψ : Type) [Fintype Ω] [Fintype Ψ]
      (U : OffspringLaw 2 4 Ω) (V : OffspringLaw 4 2 Ψ),
      composedNonidentity U V (id : Fin 2 → Fin 2) = f (2 / (1 / 2 + 1 / 4)) := by
  rintro ⟨f, hf⟩
  have ha := hf _ _ equalExpansion uniformContraction
  have hb := hf _ _ binomialExpansion uniformContraction
  have h := ha.trans hb.symm
  rw [harmonicMean_cannings_two_four_counterexample.2.1,
    harmonicMean_cannings_two_four_counterexample.2.2] at h
  norm_num at h

end Rhone.Coalescent.VariableCanningsIbd
