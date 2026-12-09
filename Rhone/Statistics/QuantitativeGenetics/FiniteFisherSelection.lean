/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Statistics.Fisher
public import Rhone.Statistics.Price

/-! # Additive Fisher partial change and finite diploid sampling -/

@[expose] public section
noncomputable section
namespace Rhone.Statistics

open Finset Rhone.Dynamics
open scoped BigOperators

/-- Source: frank2012_price, pp. 1009–1013; ewens_lessard2015, p. 61, eq. (11)–(13). -/
theorem fisher_fundamental_theorem_wf_diploid_selection
    {G L : Type*} [Fintype G] [Fintype L] [Nonempty L]
    {A : L → Type*} [∀ l, Fintype (A l)]
    {N : ℕ} (_hN : 0 < N) (offspring : Fin N → G) (P W : G → ℝ)
    (X : G → (Σ l, A l) → ℝ) (β : (Σ l, A l) → ℝ)
    (hp0 : ∀ g, 0 ≤ P g) (hp1 : ∑ g, P g = 1)
    (hW0 : ∀ g, 0 ≤ W g) (hbar : 0 < wMean P W)
    (hX0 : ∀ g k, 0 ≤ X g k) (hcopies : ∀ g l, ∑ a, X g ⟨l, a⟩ = 2)
    (hfit : IsFisherLeastSquares P W X β) :
    let score := fisherScore X β
    let selected := wMean (haploidStep P W) score
    let observed := popMean (score ∘ offspring)
    fisherPartial P W X β = fisherAdditiveVar P W X β / wMean P W ∧
    observed - wMean P score =
      fisherAdditiveVar P W X β / wMean P W + (observed - selected) := by
  dsimp only
  have h := fisher_fundamental_theorem P W X β hp0 hp1 hW0 hbar hX0 hcopies hfit
  have houtput (Q : G → ℝ) :
      2 * (∑ k, fisherAlleleFreq Q X k * β k) = wMean Q (fisherScore X β) := by
    unfold fisherAlleleFreq wMean fisherScore
    calc
      _ = ∑ k, ∑ g, Q g * (X g k * β k) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        have hm : (∑ g, Q g * (X g k * β k)) =
            (∑ g, Q g * X g k) * β k := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro g _
          ring
        rw [hm]
        ring
      _ = _ := by rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum]
  have hpartial : fisherPartial P W X β =
      wMean (haploidStep P W) (fisherScore X β) - wMean P (fisherScore X β) := by
    unfold fisherPartial fisherSelectedAlleleFreq
    simp only [sub_mul, Finset.sum_sub_distrib, mul_sub]
    rw [houtput, houtput]
  refine ⟨h, ?_⟩
  rw [hpartial] at h
  linarith

def selectedGenotypeRosterWeight {G : Type*} [Fintype G] {N : ℕ}
    (P W : G → ℝ) (offspring : Fin N → G) : ℝ :=
  ∏ j, haploidStep P W (offspring j)

private theorem roster_coordinate_mean {G : Type*} [Fintype G] {N : ℕ}
    (q z : G → ℝ) (hq : ∑ g, q g = 1) (j : Fin N) :
    (∑ a : Fin N → G, (∏ i, q (a i)) * z (a j)) = wMean q z := by
  let f (i : Fin N) (g : G) := q g * (if i = j then z g else 1)
  calc
    _ = ∑ a : Fin N → G, ∏ i, f i (a i) := by
      apply sum_congr rfl
      intro a _
      simp only [f, prod_mul_distrib, Fintype.prod_ite_eq']
    _ = ∏ i, ∑ g, f i g := (Fintype.prod_sum f).symm
    _ = wMean q z := by
      have hs (i : Fin N) : (∑ g, f i g) = if i = j then wMean q z else 1 := by
        by_cases hi : i = j
        · simp [f, hi, wMean]
        · simp [f, hi, hq]
      simp only [hs, Fintype.prod_ite_eq']

theorem selected_genotype_roster_unbiased {G : Type*} [Fintype G]
    {N : ℕ} (hN : 0 < N) (P W score : G → ℝ)
    (hp0 : ∀ g, 0 ≤ P g) (hW0 : ∀ g, 0 ≤ W g) (hbar : 0 < wMean P W) :
    (∀ a : Fin N → G, 0 ≤ selectedGenotypeRosterWeight P W a) ∧
    (∑ a : Fin N → G, selectedGenotypeRosterWeight P W a) = 1 ∧
    (∑ a : Fin N → G, selectedGenotypeRosterWeight P W a *
      (popMean (score ∘ a) - wMean (haploidStep P W) score)) = 0 := by
  let q := haploidStep P W
  have hq : ∑ g, q g = 1 := haploidStep_sum_eq_one P W hbar.ne'
  have hmass : (∑ a : Fin N → G, selectedGenotypeRosterWeight P W a) = 1 := by
    unfold selectedGenotypeRosterWeight
    change (∑ a : Fin N → G, ∏ j, q (a j)) = 1
    rw [← Fintype.prod_sum (fun (_ : Fin N) (g : G) => q g)]
    simp only [hq, prod_const_one]
  refine ⟨fun a => prod_nonneg fun j _ => haploidStep_nonneg P W hp0 hW0 hbar _,
    hmass, ?_⟩
  have hmean : (∑ a : Fin N → G, selectedGenotypeRosterWeight P W a *
      popMean (score ∘ a)) = wMean q score := by
    unfold popMean
    simp only [Fintype.card_fin, Function.comp_apply, mul_div_assoc', ← sum_div, mul_sum]
    rw [sum_comm]
    change (∑ j : Fin N, ∑ a : Fin N → G, (∏ i, q (a i)) * score (a j)) / N = _
    simp only [roster_coordinate_mean q score hq, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hN.ne')
  simp only [mul_sub, sum_sub_distrib, hmean, ← sum_mul, hmass, one_mul, sub_self, q]

end Rhone.Statistics
