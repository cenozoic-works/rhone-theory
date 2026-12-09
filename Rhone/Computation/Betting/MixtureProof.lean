/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Computation.Betting.ProductProof

/-! # Finite mixtures and parameter monotonicity of betting wealth -/

@[expose] public section
open MeasureTheory Finset
open scoped NNReal ENNReal
namespace Rhone.Computation.Betting

noncomputable def mixture {ι Ω : Type*} [Fintype ι]
    (weights : ι → ℝ) (processes : ι → ℕ → Ω → ℝ) : ℕ → Ω → ℝ :=
  ∑ i, weights i • processes i

theorem mixture_martingale {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {filtration : Filtration ℕ ‹MeasurableSpace Ω›}
    (weights : ι → ℝ) (processes : ι → ℕ → Ω → ℝ)
    (hm : ∀ i, Martingale (processes i) filtration μ) :
    Martingale (mixture weights processes) filtration μ := by
  classical
  have hsum (s : Finset ι) : Martingale (∑ i ∈ s, weights i • processes i) filtration μ := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [sum_empty]
      convert martingale_const filtration μ (0 : ℝ) using 1
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi]
      exact (Martingale.smul (weights i) (hm i)).add ih
  exact hsum univ

theorem mixture_nonneg {ι Ω : Type*} [Fintype ι]
    (weights : ι → ℝ) (processes : ι → ℕ → Ω → ℝ)
    (hw : ∀ i, 0 ≤ weights i) (hp : ∀ i, 0 ≤ processes i) :
    0 ≤ mixture weights processes := by
  intro n ω
  change 0 ≤ (∑ i, weights i • processes i) n ω
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact sum_nonneg fun i _ => mul_nonneg (hw i) (hp i n ω)

theorem mixture_init {ι Ω : Type*} [Fintype ι]
    (weights : ι → ℝ) (processes : ι → ℕ → Ω → ℝ)
    (hw : ∑ i, weights i = 1) (hp : ∀ i ω, processes i 0 ω = 1) (ω : Ω) :
    mixture weights processes 0 ω = 1 := by
  simpa [mixture, Finset.sum_apply, hp] using hw

theorem mixture_anytime {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {filtration : Filtration ℕ ‹MeasurableSpace Ω›}
    (weights : ι → ℝ) (processes : ι → ℕ → Ω → ℝ)
    (hm : ∀ i, Martingale (processes i) filtration μ)
    (hw0 : ∀ i, 0 ≤ weights i) (hw1 : ∑ i, weights i = 1)
    (hp0 : ∀ i, 0 ≤ processes i) (hp1 : ∀ i ω, processes i 0 ω = 1)
    (threshold : ℝ≥0) :
    μ (⋃ n, crossingAt (mixture weights processes) threshold n) ≤
      (threshold : ENNReal)⁻¹ := by
  exact anytime_crossing_bound (mixture_martingale weights processes hm)
    (mixture_nonneg weights processes hw0 hp0) (mixture_init weights processes hw1 hp1) threshold

theorem betting_mixture_anytime {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (filtration : Filtration ℕ ‹MeasurableSpace Ω›)
    (observations : ℕ → Ω → ℝ)
    (hobs : ∀ n, StronglyMeasurable[filtration (n + 1)] (observations n))
    (weights stakes : ι → ℝ) (hs : ∀ i, |stakes i| ≤ 1)
    {mean : ℝ} (hm : 0 ≤ mean ∧ mean ≤ 1)
    (hx : ∀ n ω, 0 ≤ observations n ω ∧ observations n ω ≤ 1)
    (hnull : ∀ n, μ[observations n | filtration n] =ᵐ[μ] fun _ => mean)
    (hw0 : ∀ i, 0 ≤ weights i) (hw1 : ∑ i, weights i = 1) (threshold : ℝ≥0) :
    μ (⋃ n, crossingAt
      (mixture weights (fun i => wealth observations (stakes i) mean)) threshold n) ≤
      (threshold : ENNReal)⁻¹ := by
  apply mixture_anytime weights (fun i => wealth observations (stakes i) mean)
  · intro i
    exact wealth_martingale filtration observations hobs (hs i) hm hx hnull
  · exact hw0
  · exact hw1
  · intro i n ω
    exact (wealth_bounds observations (hs i) hm hx n ω).1
  · intro i ω
    simp [wealth]

theorem wealth_antitone_mean {Ω : Type*} (observations : ℕ → Ω → ℝ)
    {stake p q : ℝ} (hs : 0 ≤ stake ∧ stake ≤ 1)
    (_hp : 0 ≤ p ∧ p ≤ 1) (hq : 0 ≤ q ∧ q ≤ 1) (hpq : p ≤ q)
    (hx : ∀ n ω, 0 ≤ observations n ω ∧ observations n ω ≤ 1) (n : ℕ) (ω : Ω) :
    wealth observations stake q n ω ≤ wealth observations stake p n ω := by
  have habs : |stake| ≤ 1 := by rw [abs_of_nonneg hs.1]; exact hs.2
  apply prod_le_prod₀
  · intro i _
    exact (factor_bounds habs hq (hx i ω)).1
  · intro i _
    unfold factor
    nlinarith

theorem wealth_monotone_mean {Ω : Type*} (observations : ℕ → Ω → ℝ)
    {stake p q : ℝ} (hs : -1 ≤ stake ∧ stake ≤ 0)
    (hp : 0 ≤ p ∧ p ≤ 1) (_hq : 0 ≤ q ∧ q ≤ 1) (hpq : p ≤ q)
    (hx : ∀ n ω, 0 ≤ observations n ω ∧ observations n ω ≤ 1) (n : ℕ) (ω : Ω) :
    wealth observations stake p n ω ≤ wealth observations stake q n ω := by
  have habs : |stake| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  apply prod_le_prod₀
  · intro i _
    exact (factor_bounds habs hp (hx i ω)).1
  · intro i _
    unfold factor
    nlinarith

theorem plus_mixture_antitone {ι Ω : Type*} [Fintype ι]
    (weights stakes : ι → ℝ) (observations : ℕ → Ω → ℝ)
    (hw : ∀ i, 0 ≤ weights i) (hs : ∀ i, 0 ≤ stakes i ∧ stakes i ≤ 1)
    {p q : ℝ} (hp : 0 ≤ p ∧ p ≤ 1) (hq : 0 ≤ q ∧ q ≤ 1) (hpq : p ≤ q)
    (hx : ∀ n ω, 0 ≤ observations n ω ∧ observations n ω ≤ 1) (n : ℕ) (ω : Ω) :
    mixture weights (fun i => wealth observations (stakes i) q) n ω ≤
      mixture weights (fun i => wealth observations (stakes i) p) n ω := by
  unfold mixture
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (wealth_antitone_mean observations (hs i) hp hq hpq hx n ω) (hw i)

theorem minus_mixture_monotone {ι Ω : Type*} [Fintype ι]
    (weights stakes : ι → ℝ) (observations : ℕ → Ω → ℝ)
    (hw : ∀ i, 0 ≤ weights i) (hs : ∀ i, -1 ≤ stakes i ∧ stakes i ≤ 0)
    {p q : ℝ} (hp : 0 ≤ p ∧ p ≤ 1) (hq : 0 ≤ q ∧ q ≤ 1) (hpq : p ≤ q)
    (hx : ∀ n ω, 0 ≤ observations n ω ∧ observations n ω ≤ 1) (n : ℕ) (ω : Ω) :
    mixture weights (fun i => wealth observations (stakes i) p) n ω ≤
      mixture weights (fun i => wealth observations (stakes i) q) n ω := by
  unfold mixture
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (wealth_monotone_mean observations (hs i) hp hq hpq hx n ω) (hw i)

end Rhone.Computation.Betting
