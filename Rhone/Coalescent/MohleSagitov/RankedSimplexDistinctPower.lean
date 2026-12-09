/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.MohleSagitov.RankedSimplexCentralPowers

/-! # The distinct-index power functional on the ranked simplex -/

@[expose] public section

noncomputable section
namespace Rhone.Coalescent

open Set Finset Filter Topology

theorem summable_mul_nonneg_aux {κ : Type} (g : κ → ℝ) (a : ℕ → ℝ) (ha : Summable a)
    (hb : Summable g) (h0 : 0 ≤ a) (h1 : 0 ≤ g) :
    Summable (fun p : ℕ × κ => a p.1 * g p.2) :=
  Summable.mul_of_nonneg ha hb h0 h1

theorem hasSum_pi_prod_nat (r : ℕ) : ∀ (f : Fin r → ℕ → ℝ), (∀ j n, 0 ≤ f j n) →
    (∀ j, Summable (f j)) →
    HasSum (fun i : Fin r → ℕ => ∏ j, f j (i j)) (∏ j, ∑' n, f j n) := by
  induction r with
  | zero =>
    intro f _ _
    simp
  | succ r ih =>
    intro f hf0 hf
    obtain ⟨a, ha⟩ : ∃ a : ℕ → ℝ, a = f 0 := ⟨_, rfl⟩
    obtain ⟨g, hg⟩ : ∃ g : (Fin r → ℕ) → ℝ, g = fun i => ∏ j, f j.succ (i j) := ⟨_, rfl⟩
    have ih' : HasSum g (∏ j : Fin r, ∑' n, f j.succ n) := by
      rw [hg]
      exact ih (fun j => f j.succ) (fun j n => hf0 _ n) (fun j => hf _)
    have ha0 : 0 ≤ a := by
      rw [ha]
      exact fun n => hf0 0 n
    have hg0 : 0 ≤ g := by
      rw [hg]
      exact fun i => Finset.prod_nonneg fun j _ => hf0 _ _
    have has : Summable a := by
      rw [ha]
      exact hf 0
    have hs : Summable (fun p : ℕ × (Fin r → ℕ) => a p.1 * g p.2) :=
      summable_mul_nonneg_aux g a has ih'.summable ha0 hg0
    have hp := HasSum.mul has.hasSum ih' hs
    rw [← Equiv.hasSum_iff (Fin.consEquiv (fun _ : Fin (r + 1) => ℕ)), Fin.prod_univ_succ]
    rw [ha, hg] at hp
    refine hp.congr_fun ?_
    intro p
    simp only [Function.comp, Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero,
      Fin.cons_succ]

section Distinct

variable {r : ℕ}

open Classical in
/-- Source: schweinsberg2000, sec. 3, eq. (14)--(18), pp. 10--11. -/
def rankedSimplexDistinctPower (k : Fin r → ℕ) (x : RankedSimplex) : ℝ :=
  ∑' i : Fin r → ℕ, if Function.Injective i then ∏ j, x.val (i j) ^ k j else 0

theorem summable_majorant_pi (r : ℕ) :
    Summable (fun i : Fin r → ℕ => ∏ j : Fin r, 1 / (((i j + 1 : ℕ) : ℝ) ^ 2)) :=
  (hasSum_pi_prod_nat r (fun _ n => 1 / (((n + 1 : ℕ) : ℝ) ^ 2)) (fun _ _ => by positivity)
    (fun _ => summable_rankedSimplex_power_majorant)).summable

theorem distinct_term_bound (k : Fin r → ℕ) (hk : ∀ j, 2 ≤ k j) (x : RankedSimplex)
    (i : Fin r → ℕ) :
    ‖(if Function.Injective i then ∏ j, x.val (i j) ^ k j else 0 : ℝ)‖ ≤
      ∏ j : Fin r, 1 / (((i j + 1 : ℕ) : ℝ) ^ 2) := by
  classical
  have hpos : 0 ≤ ∏ j : Fin r, 1 / (((i j + 1 : ℕ) : ℝ) ^ 2) :=
    Finset.prod_nonneg fun j _ => by positivity
  by_cases h : Function.Injective i
  · simp only [h, ↓reduceIte]
    rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun j _ =>
      pow_nonneg (x.property.1 _) _)]
    exact Finset.prod_le_prod₀ (fun j _ => pow_nonneg (x.property.1 _) _) fun j _ => by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (x.property.1 _) _)]
        using rankedSimplex_power_bound x (hk j) (i j)
  · simpa only [h, ↓reduceIte, norm_zero] using hpos

theorem summable_distinct_terms (k : Fin r → ℕ) (hk : ∀ j, 2 ≤ k j) (x : RankedSimplex) :
    Summable (fun i : Fin r → ℕ => if Function.Injective i then ∏ j, x.val (i j) ^ k j else 0) :=
  Summable.of_norm_bounded (summable_majorant_pi r) (distinct_term_bound k hk x)

theorem rankedSimplexDistinctPower_nonneg (k : Fin r → ℕ) (x : RankedSimplex) :
    0 ≤ rankedSimplexDistinctPower k x := by
  classical
  refine tsum_nonneg fun i => ?_
  split_ifs
  · exact Finset.prod_nonneg fun j _ => pow_nonneg (x.property.1 _) _
  · exact le_rfl

theorem continuous_rankedSimplexDistinctPower (k : Fin r → ℕ) (hk : ∀ j, 2 ≤ k j) :
    Continuous (rankedSimplexDistinctPower (r := r) k) := by
  classical
  refine continuous_tsum (fun i => ?_) (summable_majorant_pi r)
    (fun i x => distinct_term_bound k hk x i)
  by_cases h : Function.Injective i
  · simp only [h, ↓reduceIte]
    exact continuous_finsetProd _ fun j _ =>
      ((continuous_apply (i j)).comp continuous_subtype_val).pow _
  · simp only [h, ↓reduceIte]
    exact continuous_const

theorem rankedSimplexDistinctPower_le_prod (k : Fin r → ℕ) (hk : ∀ j, 2 ≤ k j)
    (x : RankedSimplex) :
    rankedSimplexDistinctPower k x ≤ ∏ j, rankedSimplexPowerSum (k j) x := by
  classical
  have h := (hasSum_pi_prod_nat r (fun j n => x.val n ^ k j)
    (fun j n => pow_nonneg (x.property.1 n) _)
    (fun j => summable_rankedSimplex_power x (hk j))).tsum_eq
  unfold rankedSimplexDistinctPower rankedSimplexPowerSum
  rw [← h]
  refine (summable_distinct_terms k hk x).tsum_le_tsum (fun i => ?_)
    (hasSum_pi_prod_nat r (fun j n => x.val n ^ k j)
      (fun j n => pow_nonneg (x.property.1 n) _)
      (fun j => summable_rankedSimplex_power x (hk j))).summable
  split_ifs
  · exact le_rfl
  · exact Finset.prod_nonneg fun j _ => pow_nonneg (x.property.1 _) _

theorem rankedSimplexPowerSum_le_two {k : ℕ} (hk : 2 ≤ k) (x : RankedSimplex) :
    rankedSimplexPowerSum k x ≤ rankedSimplexPowerSum 2 x :=
  (summable_rankedSimplex_power x hk).tsum_le_tsum
    (fun n => pow_le_pow_of_le_one (x.property.1 n) (rankedSimplex_coord_mem_Icc x n).2 hk)
    (summable_rankedSimplex_power x le_rfl)

theorem rankedSimplexDistinctPower_le_pow (k : Fin r → ℕ) (hk : ∀ j, 2 ≤ k j)
    (x : RankedSimplex) :
    rankedSimplexDistinctPower k x ≤ rankedSimplexPowerSum 2 x ^ r := by
  refine (rankedSimplexDistinctPower_le_prod k hk x).trans ?_
  calc ∏ j, rankedSimplexPowerSum (k j) x ≤ ∏ _j : Fin r, rankedSimplexPowerSum 2 x :=
        Finset.prod_le_prod₀ (fun j _ => rankedSimplexPowerSum_nonneg _ x) fun j _ =>
          rankedSimplexPowerSum_le_two (hk j) x
    _ = rankedSimplexPowerSum 2 x ^ r := by simp

end Distinct

section Central

variable {r : ℕ}

open Classical in
/-- Source: schweinsberg2000, sec. 3, eq. (14)--(18), pp. 10--11.
-/
def rankedSimplexDistinctCentral (k : Fin r → ℕ) (x : RankedSimplex) : ℝ :=
  if rankedSimplexPowerSum 2 x = 0 then (if r = 1 ∧ ∀ j, k j = 2 then 1 else 0)
  else rankedSimplexDistinctPower k x / rankedSimplexPowerSum 2 x

theorem rankedSimplexDistinctCentral_zero (k : Fin r → ℕ) (x : RankedSimplex)
    (hx : ∀ n, x.val n = 0) :
    rankedSimplexDistinctCentral k x = if r = 1 ∧ ∀ j, k j = 2 then 1 else 0 := by
  classical
  have h : rankedSimplexPowerSum 2 x = 0 := (rankedSimplexPowerSum_two_eq_zero_iff x).mpr hx
  simp only [rankedSimplexDistinctCentral, h, ↓reduceIte]

theorem rankedSimplexDistinctCentral_nonneg (k : Fin r → ℕ) (x : RankedSimplex) :
    0 ≤ rankedSimplexDistinctCentral k x := by
  classical
  unfold rankedSimplexDistinctCentral
  by_cases h : rankedSimplexPowerSum 2 x = 0
  · simp only [h, ↓reduceIte]
    split_ifs <;> norm_num
  · simp only [h, ↓reduceIte]
    exact div_nonneg (rankedSimplexDistinctPower_nonneg k x) (rankedSimplexPowerSum_nonneg 2 x)

theorem rankedSimplexDistinctCentral_le (k : Fin r → ℕ) (hk : ∀ j, 2 ≤ k j) (hr : 1 ≤ r)
    (x : RankedSimplex) :
    rankedSimplexDistinctCentral k x ≤ rankedSimplexPowerSum 2 x ^ (r - 1) := by
  classical
  unfold rankedSimplexDistinctCentral
  by_cases h : rankedSimplexPowerSum 2 x = 0
  · simp only [h, ↓reduceIte]
    by_cases hr1 : r = 1
    · subst hr1
      simp only [true_and]
      split_ifs <;> norm_num
    · have : r - 1 ≠ 0 := by omega
      simp [hr1, this]
  · simp only [h, ↓reduceIte]
    have hs : 0 < rankedSimplexPowerSum 2 x :=
      lt_of_le_of_ne (rankedSimplexPowerSum_nonneg 2 x) (Ne.symm h)
    rw [div_le_iff₀ hs, ← pow_succ, Nat.sub_add_cancel hr]
    exact rankedSimplexDistinctPower_le_pow k hk x

theorem rankedSimplexDistinctCentral_one (k : Fin 1 → ℕ) (x : RankedSimplex) :
    rankedSimplexDistinctCentral k x = rankedSimplexCentralPower (k 0) x := by
  classical
  have hP : rankedSimplexDistinctPower k x = rankedSimplexPowerSum (k 0) x := by
    unfold rankedSimplexDistinctPower rankedSimplexPowerSum
    rw [← (Equiv.funUnique (Fin 1) ℕ).symm.tsum_eq]
    refine tsum_congr fun n => ?_
    have hinj : Function.Injective ((Equiv.funUnique (Fin 1) ℕ).symm n) :=
      fun a b _ => Subsingleton.elim a b
    simp only [hinj, ↓reduceIte, Finset.univ_unique, Finset.prod_singleton]
    rfl
  unfold rankedSimplexDistinctCentral rankedSimplexCentralPower
  rw [hP]
  simp only [true_and, Fin.forall_fin_one]

theorem continuous_rankedSimplexDistinctCentral (k : Fin r → ℕ) (hk : ∀ j, 2 ≤ k j)
    (hr : 1 ≤ r) : Continuous (rankedSimplexDistinctCentral (r := r) k) := by
  classical
  by_cases hr1 : r = 1
  · subst hr1
    have heq : rankedSimplexDistinctCentral (r := 1) k =
        rankedSimplexCentralPower (k 0) :=
      funext (rankedSimplexDistinctCentral_one k)
    rw [heq]
    exact continuous_rankedSimplexCentralPower (hk 0)
  have hS := continuous_rankedSimplexPowerSum (k := 2) le_rfl
  have hP := continuous_rankedSimplexDistinctPower k hk
  refine continuous_iff_continuousAt.mpr fun x => ?_
  by_cases hq : rankedSimplexPowerSum 2 x = 0
  · have hz : rankedSimplexDistinctCentral k x = 0 := by
      simp [rankedSimplexDistinctCentral, hq, hr1]
    rw [ContinuousAt, hz]
    refine squeeze_zero (fun y => rankedSimplexDistinctCentral_nonneg k y)
      (fun y => rankedSimplexDistinctCentral_le k hk hr y) ?_
    have h1 : Tendsto (fun y => rankedSimplexPowerSum 2 y ^ (r - 1)) (𝓝 x) (𝓝 0) := by
      have h2 : Continuous fun y => rankedSimplexPowerSum 2 y ^ (r - 1) := hS.pow (r - 1)
      have := h2.continuousAt (x := x)
      simpa only [ContinuousAt, hq, zero_pow (show r - 1 ≠ 0 by omega)] using this
    exact h1
  · have hev : ∀ᶠ y in 𝓝 x, rankedSimplexPowerSum 2 y ≠ 0 := hS.continuousAt.eventually_ne hq
    refine ContinuousAt.congr ((hP.continuousAt.div hS.continuousAt hq)) ?_
    filter_upwards [hev] with y hy
    simp [rankedSimplexDistinctCentral, hy]

end Central

end Rhone.Coalescent
