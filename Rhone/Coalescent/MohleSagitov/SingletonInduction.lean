/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Tactic

/-! # Singleton-profile reduction for asymptotic factorial moments -/

@[expose] public section

namespace Rhone.Coalescent
open Filter Finset
open scoped Topology

def profileSingletons (k : ℕ →₀ ℕ) : Finset ℕ := k.support.filter (fun i => k i = 1)

theorem mem_profileSingletons (k : ℕ →₀ ℕ) (i : ℕ) :
    i ∈ profileSingletons k ↔ k i = 1 := by
  simp only [profileSingletons, Finset.mem_filter, Finsupp.mem_support_iff]
  exact ⟨And.right, fun h => ⟨by omega, h⟩⟩

theorem profileSingletons_erase (k : ℕ →₀ ℕ) (a : ℕ) :
    profileSingletons (k.erase a) = (profileSingletons k).erase a := by
  ext i
  simp only [mem_profileSingletons, Finset.mem_erase, Finsupp.erase_apply]
  by_cases hi : i = a
  · subst i
    simp
  · simp [hi]

theorem profileSingletons_add_single_subset (k : ℕ →₀ ℕ) (a : ℕ) (ha : k a ≠ 0) :
    profileSingletons (k + Finsupp.single a 1) ⊆ profileSingletons k := by
  intro i hi
  rw [mem_profileSingletons] at hi ⊢
  by_cases hia : i = a
  · subst i
    simp only [Finsupp.add_apply, Finsupp.single_eq_same] at hi
    omega
  · simpa only [Finsupp.add_apply, Finsupp.single_eq_of_ne hia, add_zero] using hi

theorem normalized_profile_limit_of_central
    (p : ℕ → (ℕ →₀ ℕ) → ℝ) (c : ℕ → ℝ)
    (hrec : ∀ (k : ℕ →₀ ℕ) (a : ℕ), k a = 0 →
      ∀ᶠ N in atTop, p N k =
        (∑ i ∈ k.support, p N (k + Finsupp.single i 1)) +
          p N (k + Finsupp.single a 1))
    (hcentral : ∀ k : ℕ →₀ ℕ, (∃ i : ℕ, 2 ≤ k i) → (∀ i : ℕ, k i ≠ 1) →
      ∃ L : ℝ, Tendsto (fun N => p N k / c N) atTop (𝓝 L))
    (k : ℕ →₀ ℕ) (hk : ∃ i : ℕ, 2 ≤ k i) :
    ∃ L : ℝ, Tendsto (fun N => p N k / c N) atTop (𝓝 L) := by
  classical
  have hclaim : ∀ n : ℕ, ∀ k : ℕ →₀ ℕ, (profileSingletons k).card = n →
      (∃ i : ℕ, 2 ≤ k i) →
      ∃ L : ℝ, Tendsto (fun N => p N k / c N) atTop (𝓝 L) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro q hqn hheavy
      by_cases hsingle : (profileSingletons q).Nonempty
      · obtain ⟨a, ha⟩ := hsingle
        have hqa : q a = 1 := (mem_profileSingletons q a).mp ha
        let r := q.erase a
        have hra : r a = 0 := by simp [r]
        have hrestore : r + Finsupp.single a 1 = q := by
          ext i
          by_cases hi : i = a
          · subst i
            simp [hra, hqa]
          · simp [r, hi, Finsupp.single_eq_of_ne hi]
        have hcount : (profileSingletons r).card < n := by
          have h := Finset.card_erase_add_one ha
          rw [← profileSingletons_erase] at h
          dsimp only [r]
          omega
        have hrheavy : ∃ i : ℕ, 2 ≤ r i := by
          obtain ⟨i, hi⟩ := hheavy
          have hia : i ≠ a := by intro he; subst i; omega
          exact ⟨i, by simpa only [r, Finsupp.erase_ne hia] using hi⟩
        obtain ⟨Lr, hLr⟩ := ih (profileSingletons r).card hcount r rfl hrheavy
        have hinc (i : r.support) : ∃ L : ℝ,
            Tendsto (fun N => p N (r + Finsupp.single i.val 1) / c N) atTop (𝓝 L) := by
          have hi0 : r i.val ≠ 0 := Finsupp.mem_support_iff.mp i.property
          have hiCount : (profileSingletons (r + Finsupp.single i.val 1)).card < n :=
            lt_of_le_of_lt (Finset.card_le_card (profileSingletons_add_single_subset r i.val hi0))
              hcount
          have hiHeavy : ∃ j : ℕ, 2 ≤ (r + Finsupp.single i.val 1 : ℕ →₀ ℕ) j := by
            obtain ⟨j, hj⟩ := hrheavy
            refine ⟨j, ?_⟩
            change 2 ≤ r j + (Finsupp.single i.val 1 : ℕ →₀ ℕ) j
            omega
          exact ih _ hiCount _ rfl hiHeavy
        let L : r.support → ℝ := fun i => Classical.choose (hinc i)
        have hL (i : r.support) :
            Tendsto (fun N => p N (r + Finsupp.single i.val 1) / c N) atTop (𝓝 (L i)) :=
          Classical.choose_spec (hinc i)
        have hsum := tendsto_finsetSum Finset.univ (fun i _ => hL i)
        refine ⟨Lr - ∑ i : r.support, L i, (hLr.sub hsum).congr' ?_⟩
        filter_upwards [hrec r a hra] with N hN
        rw [hrestore] at hN
        change p N r / c N - ∑ i : r.support,
          p N (r + Finsupp.single i.val 1) / c N = p N q / c N
        rw [← Finset.sum_div]
        have hco := Finset.sum_coe_sort r.support (fun i => p N (r + Finsupp.single i 1))
        rw [hco, ← sub_div]
        congr 1
        linarith
      · apply hcentral q hheavy
        intro i hi
        apply hsingle
        exact ⟨i, (mem_profileSingletons q i).mpr hi⟩
  exact hclaim (profileSingletons k).card k rfl hk

end Rhone.Coalescent
