/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.MarkovChain.HouseOfCards.CensusEmpiricalError
public import Rhone.MarkovChain.HouseOfCards.EffectFaceAttraction
public import Rhone.MarkovChain.SamplingLaws.FiniteProbabilityNormalizationL1
public import Rhone.MarkovChain.JumpProcesses.FiniteStationaryIterationTracking
public import Mathlib.Analysis.Real.Sqrt

/-! # Stationary empirical frequencies at a fixed house-of-cards effect menu -/

@[expose] public section
noncomputable section

namespace Rhone.MarkovChain.HouseOfCards

open Finset Filter Matrix
open scoped Topology

variable {A : Type*} [Fintype A] [DecidableEq A] {N : ℕ}

abbrev EffectCensus (N : ℕ) (A : Type*) [Fintype A] [DecidableEq A] :=
  {x : CensusRoster N A // x ∈ optimumFree N A}

abbrev EffectFrequency (A : Type*) [Fintype A] :=
  {p : A → ℝ // (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1}

variable (ν a : A → ℝ) (S u : ℝ)
  (hν₀ : ∀ i, 0 ≤ ν i) (hν : ∑ i, ν i = 1) (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1)

variable (hN : 0 < N)

local notation "C" => censusChain ν a S u hN hν₀ hν hu₀ hu₁

def effectCensusChain : FinChain (EffectCensus N A) where
  P x y := (C).P x.val y.val
  nonneg x y := (C).nonneg x.val y.val
  row_sum x := by
    rw [← Finset.sum_subtype (optimumFree N A) (fun _ => Iff.rfl)
      (fun y : CensusRoster N A => (C).P x.val y)]
    exact (census_optimumFree_closed ν a S u hN hν₀ hν hu₀ hu₁).sum_P x.property

def effectCensusFrequency (x : EffectCensus N A) : EffectFrequency A :=
  ⟨fun j => censusFrequency x.val (some j), fun _ => censusFrequency_nonneg _ _, by
    have h := censusFrequency_sum hN x.val
    rw [Fintype.sum_option, censusFrequency_none_of_mem_optimumFree x.property, zero_add] at h
    exact h⟩

include hν₀ hν hu₀ hu₁ in
theorem effectFace_update_prob (p : EffectFrequency A) :
    (∀ i, 0 ≤ effectFaceUpdate ν a S u p.val i) ∧ ∑ i, effectFaceUpdate ν a S u p.val i = 1 := by
  let q := Option.elim' (0 : ℝ) p.val
  have hq₀ (j : Option A) : 0 ≤ q j := by cases j with
    | none => exact le_rfl
    | some i => exact p.property.1 i
  have hq : ∑ j, q j = 1 := by
    simpa [q, Fintype.sum_option] using p.property.2
  have h := mutationSelection_prob ν a S u q hν₀ hν hu₀ hu₁ hq₀ hq
  refine ⟨fun i => h.1 (some i), ?_⟩
  have hm := meanFitness_pos (fitness a S) q (fitness_pos a S) hq₀ hq
  have hnone : mutationSelection ν a S u q none = 0 := by
    rw [mutationSelection_apply_eq ν a S u q hm.ne' none]
    simp [q, redraw]
  have hsum := h.2
  rw [Fintype.sum_option, hnone, zero_add] at hsum
  exact hsum

def effectFrequencyUpdate (p : EffectFrequency A) : EffectFrequency A :=
  ⟨effectFaceUpdate ν a S u p.val, effectFace_update_prob ν a S u hν₀ hν hu₀ hu₁ p⟩

private theorem effectFrequencyUpdate_iterate_val (t : ℕ) (p : EffectFrequency A) :
    (((effectFrequencyUpdate ν a S u hν₀ hν hu₀ hu₁)^[t]) p).val =
      ((effectFaceUpdate ν a S u)^[t]) p.val := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    change effectFaceUpdate ν a S u (((effectFrequencyUpdate ν a S u hν₀ hν hu₀ hu₁)^[t]) p).val =
      _
    rw [ih]

private theorem effectCensus_expected_update_error (x : EffectCensus N A) :
    (effectCensusChain ν a S u hν₀ hν hu₀ hu₁ hN).expect (fun y =>
      finiteArrayL1 (effectCensusFrequency hN y).val
        (effectFrequencyUpdate ν a S u hν₀ hν hu₀ hu₁ (effectCensusFrequency hN x)).val) x ≤
    (Fintype.card A : ℝ) * Real.sqrt (1 / (4 * (N : ℝ))) := by
  classical
  let J := (univ : Finset A).image (some : A → Option A)
  let q := mutationSelection ν a S u (censusFrequency x.val)
  let f (y : CensusRoster N A) := ∑ i ∈ J, |censusFrequency y i - q i|
  have hlift : Option.elim' 0 (effectCensusFrequency hN x).val = censusFrequency x.val := by
    funext j
    cases j with
    | none => exact (censusFrequency_none_of_mem_optimumFree x.property).symm
    | some i => rfl
  have he (y : EffectCensus N A) :
      finiteArrayL1 (effectCensusFrequency hN y).val
        (effectFrequencyUpdate ν a S u hν₀ hν hu₀ hu₁ (effectCensusFrequency hN x)).val =
      f y.val := by
    change (∑ i : A, |censusFrequency y.val (some i) -
      mutationSelection ν a S u (Option.elim' 0 (effectCensusFrequency hN x).val) (some i)|) = _
    rw [hlift]
    unfold f J
    rw [sum_image (fun i _ j _ h => Option.some.inj h)]
  simp_rw [he]
  rw [FinChain.expect_apply]
  change (∑ y : EffectCensus N A, (C).P x.val y.val * f y.val) ≤ _
  rw [← Finset.sum_subtype (optimumFree N A) (fun _ => Iff.rfl)
    (fun y : CensusRoster N A => (C).P x.val y * f y)]
  have hzero : ∑ y ∈ (optimumFree N A)ᶜ, (C).P x.val y * f y = 0 := by
    apply sum_eq_zero
    intro y hy
    rw [census_optimumFree_closed ν a S u hN hν₀ hν hu₀ hu₁ x.val x.property
      y (mem_compl.1 hy), zero_mul]
  have hrow := censusFrequency_expect_sum_abs_le ν a S u hN hν₀ hν hu₀ hu₁ x.val J
  change (C).expect f x.val ≤ _ at hrow
  rw [FinChain.expect_apply, ← sum_add_sum_compl (optimumFree N A), hzero, add_zero] at hrow
  simpa only [J, card_image_of_injective univ (Option.some_injective A), card_univ] using hrow

theorem stationary_effectCensus_expected_l1_le [Nonempty A]
    (hS : 0 < S) (hνpos : ∀ i, 0 < ν i) (hu : 0 < u)
    (b : ℝ) (hb : 0 < b) (hfitness : ∀ i, b ≤ fitness a S (some i))
    {r d : ℝ} (p : EffectFrequency A) (hp : IsPositiveMatrixEigenlaw (effectFaceMatrix ν a S u)
      r p.val) (hr : r ≤ 1) (hd : 0 < d) (hfloor : ∀ i j, d ≤ effectFaceMatrix ν a S u i j)
    (π : EffectCensus N A → ℝ) (hπ₀ : ∀ x, 0 ≤ π x) (hπsum : ∑ x, π x = 1)
    (hπ : ∀ y, ∑ x, π x * (effectCensusChain ν a S u hν₀ hν hu₀ hu₁ hN).P x y = π y)
    (t : ℕ) (ht : 0 < t) :
    (∑ x, π x * finiteArrayL1 (effectCensusFrequency hN x).val p.val) ≤
      (Fintype.card A : ℝ) * Real.sqrt (1 / (4 * (N : ℝ))) *
        (∑ i ∈ range t, (2 / b) ^ i) + (1 - d) ^ t / d ^ 2 := by
  let D := effectFrequencyUpdate ν a S u hν₀ hν hu₀ hu₁
  let F := effectCensusFrequency (A := A) hN
  let dist (x y : EffectFrequency A) := finiteArrayL1 x.val y.val
  have hG (i j : A) : 0 ≤ effectFaceMatrix ν a S u i j :=
    (effectFaceMatrix_pos ν a S u hu hu₁ hνpos i j).le
  have hrows (i : A) : ∑ j, effectFaceMatrix ν a S u i j = fitness a S (some i) :=
    effectFaceMatrix_sum_row ν a S u hν₀ hν hu₀ hu₁ i
  have hL (x y : EffectFrequency A) : dist (D x) (D y) ≤ (2 / b) * dist x y := by
    change finiteArrayL1 (effectFaceUpdate ν a S u x.val) (effectFaceUpdate ν a S u y.val) ≤ _
    rw [effectFaceUpdate_eq_normalized ν a S u hν₀ hν hu₀ hu₁,
      effectFaceUpdate_eq_normalized ν a S u hν₀ hν hu₀ hu₁]
    apply normalizedMatrixStep_l1_le _ hG b hb
    · intro i
      rw [hrows]
      exact hfitness i
    · intro i
      rw [hrows]
      exact fitness_le_one a S hS _
    · exact x.property.1
    · exact y.property.1
    · exact x.property.2
    · exact y.property.2
  have htclose (x : EffectCensus N A) : dist ((D^[t]) (F x)) p ≤ (1 - d) ^ t / d ^ 2 := by
    unfold dist D
    rw [effectFrequencyUpdate_iterate_val]
    exact effectFaceUpdate_iterate_sum_abs_sub_le ν a S u hν hνpos hu hu₁ hp hr hd hfloor
      (F x).val (F x).property.1 (F x).property.2 t ht
  exact FinChain.stationary_iteration_tracking_le
    (effectCensusChain ν a S u hν₀ hν hu₀ hu₁ hN) π hπ₀ hπsum hπ F D dist
    (fun x => finiteArrayL1_self x.val) (fun x y z => finiteArrayL1_triangle x.val y.val z.val)
    _ _ (by positivity) hL (effectCensus_expected_update_error ν a S u hν₀ hν hu₀ hu₁ hN)
    t p _ htclose

theorem existsUnique_effectCensus_stationary [Nonempty A] (hu : 0 < u) (hνpos : ∀ i, 0 < ν i) :
    ∃! π : EffectCensus N A → ℝ, (∀ x, 0 ≤ π x) ∧ (∑ x, π x = 1) ∧
      ∀ y, ∑ x, π x * (effectCensusChain ν a S u hν₀ hν hu₀ hu₁ hN).P x y = π y := by
  classical
  let D := effectCensusChain ν a S u hν₀ hν hu₀ hu₁ hN
  let i : A := Classical.choice inferInstance
  have : Nonempty (EffectCensus N A) :=
    ⟨⟨fun _ => some i, (mem_optimumFree_iff _).2 (fun _ => by simp)⟩⟩
  have hD (x y : EffectCensus N A) : 0 < D.P x y :=
    census_optimumFree_entry_pos ν a S u hN hν₀ hν hu₀ hu₁ hu hνpos x.val y.val y.property
  obtain ⟨r, π, hπ⟩ :=
    exists_isPositiveMatrixEigenlaw D.P hD 1 (fun x => (D.row_sum x).le)
  have hr : r = 1 := calc
    r = ∑ y, r * π y := by rw [← mul_sum, hπ.2.2.1, mul_one]
    _ = ∑ y, ∑ x, π x * D.P x y := sum_congr rfl fun y _ => (hπ.2.2.2 y).symm
    _ = ∑ x, π x * ∑ y, D.P x y := by simp_rw [mul_sum]; exact sum_comm
    _ = ∑ x, π x := sum_congr rfl fun x _ => by rw [D.row_sum, mul_one]
    _ = 1 := hπ.2.2.1
  refine ⟨π, ⟨fun x => (hπ.2.1 x).le, hπ.2.2.1, fun y => ?_⟩, ?_⟩
  · have he := hπ.2.2.2 y
    simpa only [hr, one_mul] using he
  · intro z hz
    have hzeig : IsPositiveMatrixEigenlaw D.P 1 z :=
      isPositiveMatrixEigenlaw_of_nonneg hD hz.1 hz.2.1 (by simpa only [one_mul] using hz.2.2)
    exact (isPositiveMatrixEigenlaw_unique hD hzeig hπ).2

theorem tendsto_stationary_effectCensus_frequency [Nonempty A]
    (hS : 0 < S) (hνpos : ∀ i, 0 < ν i) (hu : 0 < u)
    (π : ∀ n : ℕ, EffectCensus (n + 1) A → ℝ)
    (hπ₀ : ∀ n x, 0 ≤ π n x) (hπsum : ∀ n, ∑ x, π n x = 1)
    (hπ : ∀ n y, ∑ x, π n x *
      (effectCensusChain ν a S u hν₀ hν hu₀ hu₁ (Nat.zero_lt_succ n)).P x y = π n y) :
    ∃ p : EffectFrequency A, effectFaceUpdate ν a S u p.val = p.val ∧
      Tendsto (fun n : ℕ => ∑ x, π n x *
        finiteArrayL1 (effectCensusFrequency (Nat.zero_lt_succ n) x).val p.val) atTop (𝓝 0) := by
  classical
  let G := effectFaceMatrix ν a S u
  have hG (i j : A) : 0 < G i j := effectFaceMatrix_pos ν a S u hu hu₁ hνpos i j
  have hrow (i : A) : ∑ j, G i j ≤ 1 := by
    unfold G
    rw [effectFaceMatrix_sum_row ν a S u hν₀ hν hu₀ hu₁]
    exact fitness_le_one a S hS _
  obtain ⟨r, p, hp⟩ := exists_isPositiveMatrixEigenlaw G hG 1 hrow
  let P : EffectFrequency A := ⟨p, fun i => (hp.2.1 i).le, hp.2.2.1⟩
  have hr : r ≤ 1 := calc
    r = ∑ j, r * p j := by rw [← mul_sum, hp.2.2.1, mul_one]
    _ = ∑ j, ∑ i, p i * G i j := sum_congr rfl fun j _ => (hp.2.2.2 j).symm
    _ = ∑ i, p i * ∑ j, G i j := by simp_rw [mul_sum]; exact sum_comm
    _ ≤ ∑ i, p i := sum_le_sum fun i _ => mul_le_of_le_one_right (hp.2.1 i).le (hrow i)
    _ = 1 := hp.2.2.1
  let i₀ : A := Classical.choice inferInstance
  let f (z : A × A) := G z.1 z.2
  obtain ⟨z, _, hz⟩ := exists_min_image univ f ⟨(i₀, i₀), mem_univ _⟩
  let d := min (1 / 2 : ℝ) (f z)
  have hd : 0 < d := lt_min (by norm_num) (hG z.1 z.2)
  have hd₁ : d < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hfloor (i j : A) : d ≤ G i j :=
    (min_le_right _ _).trans (hz (i, j) (mem_univ _))
  let w (i : A) := fitness a S (some i)
  obtain ⟨i, _, hi⟩ := exists_min_image univ w ⟨i₀, mem_univ _⟩
  let b := w i
  have hb : 0 < b := fitness_pos a S (some i)
  have hfitness (j : A) : b ≤ fitness a S (some j) := hi j (mem_univ _)
  refine ⟨P, ?_, ?_⟩
  · rw [effectFaceUpdate_eq_normalized ν a S u hν₀ hν hu₀ hu₁]
    exact (normalizedPositiveMatrixStep_eq_iff hG p (fun j => (hp.2.1 j).le) hp.2.2.1).2 ⟨r, hp⟩
  · apply tendsto_order.2
    constructor
    · intro l hl
      exact Eventually.of_forall fun n => hl.trans_le (sum_nonneg fun x _ =>
        mul_nonneg (hπ₀ n x) (sum_nonneg fun j _ => abs_nonneg _))
    · intro ε hε
      have hdl := (tendsto_pow_atTop_nhds_zero_of_lt_one
        (sub_nonneg.mpr hd₁.le) (by linarith : 1 - d < 1)).div_const (d ^ 2)
      simp only [zero_div] at hdl
      obtain ⟨t, ht, htd⟩ := ((eventually_ge_atTop (1 : ℕ)).and
        (hdl.eventually_lt_const (half_pos hε))).exists
      have ht₀ : 0 < t := Nat.succ_le_iff.1 ht
      have hninv : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
      have hn : Tendsto (fun n : ℕ => 1 / (4 * ((n + 1 : ℕ) : ℝ))) atTop (𝓝 0) := by
        have hInv := hninv.const_mul (1 / 4 : ℝ)
        simp only [mul_zero] at hInv
        apply hInv.congr
        intro n
        simp [one_div, _root_.mul_inv_rev, mul_comm]
      have hst : Tendsto (fun n : ℕ => Real.sqrt (1 / (4 * ((n + 1 : ℕ) : ℝ))))
          atTop (𝓝 0) := by
        have hcomp := (Real.continuous_sqrt.tendsto 0).comp hn
        rw [Real.sqrt_zero] at hcomp
        exact hcomp.congr fun _ => rfl
      have hη := (hst.const_mul (Fintype.card A : ℝ)).mul_const (∑ j ∈ range t, (2 / b) ^ j)
      simp only [mul_zero, zero_mul] at hη
      filter_upwards [hη.eventually_lt_const (half_pos hε)] with n hsmall
      have htrack := stationary_effectCensus_expected_l1_le ν a S u hν₀ hν hu₀ hu₁
        (Nat.zero_lt_succ n) hS hνpos hu b hb hfitness P hp hr hd hfloor
        (π n) (hπ₀ n) (hπsum n) (hπ n) t ht₀
      linarith

theorem census_stationary_restrict_effectCensus (hu : 0 < u)
    (π : CensusRoster N A → ℝ) (hπ₀ : ∀ x, 0 ≤ π x) (hπsum : ∑ x, π x = 1)
    (hπ : π ᵥ* (C).P = π) :
    (∑ x : EffectCensus N A, π x.val) = 1 ∧ ∀ y : EffectCensus N A,
      ∑ x : EffectCensus N A, π x.val *
        (effectCensusChain ν a S u hν₀ hν hu₀ hu₁ hN).P x y = π y.val := by
  have hz (x : CensusRoster N A) (hx : x ∈ (optimumFree N A)ᶜ) : π x = 0 :=
    census_stationary_eq_zero_of_not_mem_optimumFree ν a S u hN hν₀ hν hu₀ hu₁
      hu π hπ₀ hπ x (mem_compl.1 hx)
  constructor
  · rw [← Finset.sum_subtype (optimumFree N A) (fun _ => Iff.rfl) π]
    have hzero : ∑ x ∈ (optimumFree N A)ᶜ, π x = 0 := sum_eq_zero hz
    rwa [← sum_add_sum_compl (optimumFree N A), hzero, add_zero] at hπsum
  · intro y
    change (∑ x : EffectCensus N A, π x.val * (C).P x.val y.val) = π y.val
    rw [← Finset.sum_subtype (optimumFree N A) (fun _ => Iff.rfl)
      (fun x : CensusRoster N A => π x * (C).P x y.val)]
    have hh := congrFun hπ y.val
    rw [Matrix.vecMul, dotProduct, ← sum_add_sum_compl (optimumFree N A)] at hh
    have hzero : ∑ x ∈ (optimumFree N A)ᶜ, π x * (C).P x y.val = 0 :=
      sum_eq_zero fun x hx => by rw [hz x hx, zero_mul]
    rwa [hzero, add_zero] at hh

theorem tendsto_census_stationary_frequency [Nonempty A]
    (hS : 0 < S) (hνpos : ∀ i, 0 < ν i) (hu : 0 < u)
    (π : ∀ n : ℕ, CensusRoster (n + 1) A → ℝ)
    (hπ₀ : ∀ n x, 0 ≤ π n x) (hπsum : ∀ n, ∑ x, π n x = 1)
    (hπ : ∀ n, π n ᵥ* (censusChain ν a S u (Nat.zero_lt_succ n) hν₀ hν hu₀ hu₁).P = π n) :
    ∃ p : EffectFrequency A, effectFaceUpdate ν a S u p.val = p.val ∧
      Tendsto (fun n : ℕ => ∑ x, π n x *
        finiteArrayL1 (fun i => censusFrequency x (some i)) p.val) atTop (𝓝 0) := by
  let ρ (n : ℕ) (x : EffectCensus (n + 1) A) := π n x.val
  have hρ (n : ℕ) := census_stationary_restrict_effectCensus ν a S u hν₀ hν hu₀ hu₁
    (Nat.zero_lt_succ n) hu (π n) (hπ₀ n) (hπsum n) (hπ n)
  obtain ⟨p, hp, hlim⟩ := tendsto_stationary_effectCensus_frequency ν a S u hν₀ hν hu₀ hu₁
    hS hνpos hu ρ (fun n x => hπ₀ n x.val) (fun n => (hρ n).1) (fun n => (hρ n).2)
  refine ⟨p, hp, hlim.congr fun n => ?_⟩
  let g (x : CensusRoster (n + 1) A) := π n x *
    finiteArrayL1 (fun i => censusFrequency x (some i)) p.val
  change (∑ x : EffectCensus (n + 1) A, g x.val) = ∑ x, g x
  rw [← Finset.sum_subtype (optimumFree (n + 1) A) (fun _ => Iff.rfl) g,
    ← sum_add_sum_compl (optimumFree (n + 1) A)]
  have hzero : ∑ x ∈ (optimumFree (n + 1) A)ᶜ, g x = 0 := by
    apply sum_eq_zero
    intro x hx
    unfold g
    rw [census_stationary_eq_zero_of_not_mem_optimumFree ν a S u (Nat.zero_lt_succ n)
      hν₀ hν hu₀ hu₁ hu (π n) (hπ₀ n) (hπ n) x (mem_compl.1 hx), zero_mul]
  rw [hzero, add_zero]

end Rhone.MarkovChain.HouseOfCards
