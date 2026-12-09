/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! # Uniqueness of a stationary probability for a positive countable kernel -/

@[expose] public section
noncomputable section

namespace Rhone.MarkovChain

theorem stationary_countKernel_unique {I : Type*} [Nonempty I] (K : I → I → ℝ)
    (hK : ∀ i j, 0 < K i j) (hs : ∀ i, Summable (K i)) (hrow : ∀ i, ∑' j, K i j = 1)
    (p q : I → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hps : Summable p) (hqs : Summable q) (hp1 : ∑' i, p i = 1) (hq1 : ∑' i, q i = 1)
    (hpt : ∀ j, (∑' i, p i * K i j) = p j)
    (hqt : ∀ j, (∑' i, q i * K i j) = q j) :
    p = q := by
  classical
  by_contra hne
  have hdiff : ∃ i, p i ≠ q i := by
    by_contra! he
    exact hne (funext he)
  have hpos : ∃ i, q i < p i := by
    by_contra! hle
    obtain ⟨i, hi⟩ := hdiff
    have h := Summable.tsum_lt_tsum hle (lt_of_le_of_ne (hle i) hi) hps hqs
    linarith
  have hneg : ∃ i, p i < q i := by
    by_contra! hle
    obtain ⟨i, hi⟩ := hdiff
    have h := Summable.tsum_lt_tsum hle (lt_of_le_of_ne (hle i) hi.symm) hqs hps
    linarith
  obtain ⟨i, hi⟩ := hpos
  obtain ⟨k, hk⟩ := hneg
  let a (i : I) := max (p i - q i) 0
  let b (i : I) := max (q i - p i) 0
  let A (j : I) := ∑' i, a i * K i j
  let B (j : I) := ∑' i, b i * K i j
  have ha (i : I) : 0 ≤ a i := le_max_right _ _
  have hb (i : I) : 0 ≤ b i := le_max_right _ _
  have haS : Summable a := Summable.of_nonneg_of_le ha
    (fun i => max_le (sub_le_self (p i) (hq i)) (hp i)) hps
  have hbS : Summable b := Summable.of_nonneg_of_le hb
    (fun i => max_le (sub_le_self (q i) (hp i)) (hq i)) hqs
  have hK1 (i j : I) : K i j ≤ 1 :=
    (hs i).le_tsum j (fun k _ => (hK i k).le) |>.trans_eq (hrow i)
  have hcol (f : I → ℝ) (hf : ∀ i, 0 ≤ f i) (hsf : Summable f) (j : I) :
      Summable (fun i => f i * K i j) :=
    Summable.of_nonneg_of_le (fun i => mul_nonneg (hf i) (hK i j).le)
      (fun i => mul_le_of_le_one_right (hf i) (hK1 i j)) hsf
  have hdiff' (j : I) : p j - q j = A j - B j := by
    rw [← hpt j, ← hqt j]
    rw [← (hcol p hp hps j).tsum_sub (hcol q hq hqs j)]
    rw [show A j - B j = ∑' i, (a i * K i j - b i * K i j) from
      ((hcol a ha haS j).tsum_sub (hcol b hb hbS j)).symm]
    apply tsum_congr
    intro i
    rw [← sub_mul, ← sub_mul]
    by_cases h : p i ≤ q i
    · have h₀ : p i - q i ≤ 0 := sub_nonpos.mpr h
      have h₁ : 0 ≤ q i - p i := sub_nonneg.mpr h
      dsimp only [a, b]
      rw [max_eq_right h₀, max_eq_left h₁]
      ring
    · have h₀ : 0 ≤ p i - q i := sub_nonneg.mpr (le_of_not_ge h)
      have h₁ : q i - p i ≤ 0 := sub_nonpos.mpr (le_of_not_ge h)
      dsimp only [a, b]
      rw [max_eq_left h₀, max_eq_right h₁, sub_zero]
  have hApos (j : I) : 0 < A j := by
    have hh := (hcol a ha haS j).le_tsum i (fun k _ => mul_nonneg (ha k) (hK k j).le)
    apply lt_of_lt_of_le _ hh
    exact mul_pos ((sub_pos.mpr hi).trans_le (le_max_left _ _)) (hK _ _)
  have hBpos (j : I) : 0 < B j := by
    have hh := (hcol b hb hbS j).le_tsum k (fun i _ => mul_nonneg (hb i) (hK i j).le)
    apply lt_of_lt_of_le _ hh
    exact mul_pos ((sub_pos.mpr hk).trans_le (le_max_left _ _)) (hK _ _)
  have hlt (j : I) : a j < A j := by
    unfold a
    rw [hdiff' j]
    exact max_lt (sub_lt_self _ (hBpos j)) (hApos j)
  let f (z : I × I) := a z.1 * K z.1 z.2
  have hfst (i : I) : (∑' j, f (i, j)) = a i := by
    change (∑' j, a i * K i j) = a i
    rw [tsum_mul_left, hrow i, mul_one]
  have hfp : Summable f := by
    refine (summable_prod_of_nonneg (fun z => mul_nonneg (ha _) (hK _ _).le)).mpr
      ⟨fun i => (hs i).mul_left (a i), ?_⟩
    exact haS.congr (fun i => (hfst i).symm)
  have hfswap : Summable (fun z : I × I => f z.swap) :=
    Equiv.prodComm I I |>.summable_iff.mpr hfp
  have hAS : Summable A := by
    have hh := (summable_prod_of_nonneg (fun z => mul_nonneg (ha _) (hK _ _).le)).mp hfswap
    exact hh.2
  have hAt : (∑' j, A j) = ∑' i, a i := by
    have hh : (∑' j, ∑' i, f (i, j)) = ∑' i, ∑' j, f (i, j) := hfp.tsum_comm
    simpa only [hfst] using hh
  obtain ⟨j₀⟩ := ‹Nonempty I›
  have h := Summable.tsum_lt_tsum (fun j => (hlt j).le) (hlt j₀) haS hAS
  rw [hAt] at h
  exact (lt_irrefl _ h)

end Rhone.MarkovChain
