/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.MohleSagitov.XiGenerator.ProfileExpansion

/-! # Quantitative stability of the singleton-elimination expansion -/

@[expose] public section

namespace Rhone.Coalescent.MohleSagitov.XiExpansion

open Finset

theorem abs_expansionWith_sub_le (l₁ l₂ : (ℕ →₀ ℕ) → ℝ)
    {ε : ℝ} (hε : 0 ≤ ε) (hl : ∀ k, |l₁ k - l₂ k| ≤ ε)
    (s d : ℕ) (k : ℕ →₀ ℕ) (hk : k.support.card ≤ s) :
    |expansionWith l₁ d k - expansionWith l₂ d k| ≤ ((s : ℝ) + 1) ^ d * ε := by
  classical
  induction d generalizing k with
  | zero => simpa only [expansionWith, pow_zero, one_mul] using hl k
  | succ d ih =>
    by_cases hn : (profileSingletons k).Nonempty
    · let a := (profileSingletons k).min' hn
      let q := k.erase a
      have hq : q.support.card ≤ s := by
        rw [show q.support = k.support.erase a from Finsupp.support_erase]
        exact card_erase_le.trans hk
      have hq' (i : ℕ) (hi : i ∈ q.support) : (q + Finsupp.single i 1).support.card ≤ s := by
        apply le_trans _ hq
        apply card_le_card
        refine Finsupp.support_add.trans (union_subset Subset.rfl ?_)
        exact Finsupp.support_single_subset.trans (singleton_subset_iff.mpr hi)
      have he :
          expansionWith l₁ (d + 1) k - expansionWith l₂ (d + 1) k =
            (expansionWith l₁ d q - expansionWith l₂ d q) -
              ∑ i ∈ q.support,
                (expansionWith l₁ d (q + Finsupp.single i 1) -
                  expansionWith l₂ d (q + Finsupp.single i 1)) := by
        simp only [expansionWith, dite_eq_left hn, q, a, sum_sub_distrib]
        ring
      rw [he]
      let c := ((s : ℝ) + 1) ^ d * ε
      have hc : 0 ≤ c := mul_nonneg (pow_nonneg (by positivity) _) hε
      have hl' (i : ℕ) (hi : i ∈ q.support) :
          |expansionWith l₁ d (q + Finsupp.single i 1) -
            expansionWith l₂ d (q + Finsupp.single i 1)| ≤ c := ih _ (hq' i hi)
      have hcast : (q.support.card : ℝ) ≤ (s : ℝ) := by exact_mod_cast hq
      calc
        _ ≤ |expansionWith l₁ d q - expansionWith l₂ d q| +
              ∑ i ∈ q.support,
                |expansionWith l₁ d (q + Finsupp.single i 1) -
                  expansionWith l₂ d (q + Finsupp.single i 1)| := by
          apply (abs_sub _ _).trans
          gcongr
          exact abs_sum_le_sum_abs _ _
        _ ≤ c + q.support.card * c := by
          rw [← nsmul_eq_mul, ← sum_const]
          exact add_le_add (ih q hq) (sum_le_sum hl')
        _ ≤ c + (s : ℝ) * c :=
          add_le_add (le_refl _) (mul_le_mul_of_nonneg_right hcast hc)
        _ = _ := by rw [pow_succ]; dsimp [c]; ring
    · simp only [expansionWith, dite_eq_right hn]
      refine (hl k).trans ?_
      simpa only [one_mul] using mul_le_mul_of_nonneg_right
        (one_le_pow₀ (show 1 ≤ (s : ℝ) + 1 from le_add_of_nonneg_left (Nat.cast_nonneg s))) hε

end Rhone.Coalescent.MohleSagitov.XiExpansion
