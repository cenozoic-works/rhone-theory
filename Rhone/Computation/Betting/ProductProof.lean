/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Computation.Betting.VilleProof
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-! # Betting products from bounded observations with a conditional mean -/

@[expose] public section
open MeasureTheory Finset
namespace Rhone.Computation.Betting

def factor (stake mean observation : ℝ) : ℝ := 1 + stake * (observation - mean)

theorem factor_bounds {stake mean observation : ℝ} (hs : |stake| ≤ 1)
    (hm : 0 ≤ mean ∧ mean ≤ 1) (hx : 0 ≤ observation ∧ observation ≤ 1) :
    0 ≤ factor stake mean observation ∧ factor stake mean observation ≤ 2 := by
  have hd : |observation - mean| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  have hp : |stake * (observation - mean)| ≤ 1 := by
    calc
      _ = |stake| * |observation - mean| := abs_mul _ _
      _ ≤ 1 * 1 := mul_le_mul hs hd (abs_nonneg _) (by norm_num)
      _ = 1 := by ring
  obtain ⟨hl, hu⟩ := abs_le.mp hp
  constructor <;> unfold factor <;> linarith

def wealth {Ω : Type*} (observations : ℕ → Ω → ℝ) (stake mean : ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∏ i ∈ range n, factor stake mean (observations i ω)

theorem wealth_succ {Ω : Type*} (observations : ℕ → Ω → ℝ) (stake mean : ℝ)
    (n : ℕ) (ω : Ω) :
    wealth observations stake mean (n + 1) ω =
      wealth observations stake mean n ω * factor stake mean (observations n ω) := by
  simp only [wealth, prod_range_succ]

theorem wealth_bounds {Ω : Type*} (observations : ℕ → Ω → ℝ) {stake mean : ℝ}
    (hs : |stake| ≤ 1) (hm : 0 ≤ mean ∧ mean ≤ 1)
    (hx : ∀ n ω, 0 ≤ observations n ω ∧ observations n ω ≤ 1) (n : ℕ) (ω : Ω) :
    0 ≤ wealth observations stake mean n ω ∧ wealth observations stake mean n ω ≤ 2 ^ n := by
  constructor
  · exact prod_nonneg fun i _ => (factor_bounds hs hm (hx i ω)).1
  · calc
      _ ≤ ∏ _i ∈ range n, (2 : ℝ) :=
        prod_le_prod₀ (fun i _ => (factor_bounds hs hm (hx i ω)).1)
          (fun i _ => (factor_bounds hs hm (hx i ω)).2)
      _ = _ := by simp

theorem wealth_adapted {Ω : Type*} [MeasurableSpace Ω]
    (filtration : Filtration ℕ ‹MeasurableSpace Ω›) (observations : ℕ → Ω → ℝ)
    (hobs : ∀ n, StronglyMeasurable[filtration (n + 1)] (observations n))
    (stake mean : ℝ) : StronglyAdapted filtration (wealth observations stake mean) := by
  intro n
  apply (range n).stronglyMeasurable_fun_prod
  intro i hi
  have hxi := (hobs i).mono (filtration.mono (Nat.succ_le_of_lt (mem_range.mp hi)))
  exact stronglyMeasurable_const.add (stronglyMeasurable_const.mul
    (hxi.sub stronglyMeasurable_const))

theorem wealth_integrable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (filtration : Filtration ℕ ‹MeasurableSpace Ω›)
    (observations : ℕ → Ω → ℝ)
    (hobs : ∀ n, StronglyMeasurable[filtration (n + 1)] (observations n))
    {stake mean : ℝ} (hs : |stake| ≤ 1) (hm : 0 ≤ mean ∧ mean ≤ 1)
    (hx : ∀ n ω, 0 ≤ observations n ω ∧ observations n ω ≤ 1) (n : ℕ) :
    Integrable (wealth observations stake mean n) μ := by
  apply (integrable_const ((2 : ℝ) ^ n)).mono_nonneg
    (((wealth_adapted filtration observations hobs stake mean n).mono
      (filtration.le n)).aestronglyMeasurable)
  · exact ae_of_all μ fun ω => (wealth_bounds observations hs hm hx n ω).1
  · exact ae_of_all μ fun ω => (wealth_bounds observations hs hm hx n ω).2

theorem factor_condExp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (filtration : Filtration ℕ ‹MeasurableSpace Ω›)
    (observations : ℕ → Ω → ℝ)
    (hobs : ∀ n, StronglyMeasurable[filtration (n + 1)] (observations n))
    {stake mean : ℝ} (_hs : |stake| ≤ 1) (_hm : 0 ≤ mean ∧ mean ≤ 1)
    (hx : ∀ n ω, 0 ≤ observations n ω ∧ observations n ω ≤ 1)
    (hnull : ∀ n, μ[observations n | filtration n] =ᵐ[μ] fun _ => mean) (n : ℕ) :
    μ[fun ω => factor stake mean (observations n ω) | filtration n] =ᵐ[μ] fun _ => 1 := by
  have hix : Integrable (observations n) μ := by
    apply (integrable_const (1 : ℝ)).mono_nonneg
      (((hobs n).mono (filtration.le (n + 1))).aestronglyMeasurable)
    · exact ae_of_all μ fun ω => (hx n ω).1
    · exact ae_of_all μ fun ω => (hx n ω).2
  have h1 := condExp_add (μ := μ) (integrable_const (1 : ℝ))
    ((hix.sub (integrable_const mean)).const_mul stake) (filtration n)
  have h2 := condExp_sub (μ := μ) hix (integrable_const mean) (filtration n)
  have h3 := condExp_smul (μ := μ) stake (fun ω => observations n ω - mean) (filtration n)
  filter_upwards [h1, h2, h3, hnull n] with ω h1 h2 h3 h4
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
    condExp_const (filtration.le n)] at h1 h2 h3
  change μ[fun ω => observations n ω - mean | filtration n] ω =
    μ[observations n | filtration n] ω - mean at h2
  change μ[fun ω => stake * (observations n ω - mean) | filtration n] ω =
    stake * μ[fun ω => observations n ω - mean | filtration n] ω at h3
  rw [h3, h2, h4] at h1
  have heq : (fun ω => factor stake mean (observations n ω)) =
      (fun _ : Ω => (1 : ℝ)) + (fun ω => stake * (observations n ω - mean)) := by
    funext x
    rfl
  rw [heq]
  simpa only [sub_self, mul_zero, add_zero] using h1

theorem wealth_martingale {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (filtration : Filtration ℕ ‹MeasurableSpace Ω›)
    (observations : ℕ → Ω → ℝ)
    (hobs : ∀ n, StronglyMeasurable[filtration (n + 1)] (observations n))
    {stake mean : ℝ} (hs : |stake| ≤ 1) (hm : 0 ≤ mean ∧ mean ≤ 1)
    (hx : ∀ n ω, 0 ≤ observations n ω ∧ observations n ω ≤ 1)
    (hnull : ∀ n, μ[observations n | filtration n] =ᵐ[μ] fun _ => mean) :
    Martingale (wealth observations stake mean) filtration μ := by
  have hadp := wealth_adapted filtration observations hobs stake mean
  have hint := wealth_integrable filtration observations hobs hs hm hx (μ := μ)
  apply martingale_nat hadp hint
  intro n
  have hif : Integrable (fun ω => factor stake mean (observations n ω)) μ := by
    have hsm : StronglyMeasurable (fun ω => factor stake mean (observations n ω)) :=
      stronglyMeasurable_const.add (stronglyMeasurable_const.mul
        (((hobs n).mono (filtration.le (n + 1))).sub stronglyMeasurable_const))
    apply (integrable_const (2 : ℝ)).mono_nonneg hsm.aestronglyMeasurable
    · exact ae_of_all μ fun ω => (factor_bounds hs hm (hx n ω)).1
    · exact ae_of_all μ fun ω => (factor_bounds hs hm (hx n ω)).2
  have hrecur : wealth observations stake mean (n + 1) =
      wealth observations stake mean n * (fun ω => factor stake mean (observations n ω)) := by
    funext ω
    exact wealth_succ observations stake mean n ω
  have hprod : Integrable (wealth observations stake mean n *
      (fun ω => factor stake mean (observations n ω))) μ := by
    rw [← hrecur]
    exact hint (n + 1)
  have hpull := condExp_mul_of_aestronglyMeasurable_left
    (hadp n).aestronglyMeasurable hprod hif
  rw [← hrecur] at hpull
  have hfactor := factor_condExp filtration observations hobs hs hm hx hnull n
  filter_upwards [hpull, hfactor] with ω hw hf
  simpa only [Pi.mul_apply, hf, mul_one] using hw.symm

end Rhone.Computation.Betting
