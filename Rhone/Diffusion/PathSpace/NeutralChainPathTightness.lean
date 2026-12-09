/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.WrightFisherPathLimit
public import Rhone.Diffusion.MoranGeneratorLimit

/-! # Neutral Wright–Fisher and Moran path tightness -/

@[expose] public section

namespace Rhone.Diffusion

open Filter Topology MeasureTheory MarkovChain Set
open scoped NNReal BoundedContinuousFunction

theorem wf_fourthError_tendsto :
    Tendsto (fun N : ℕ => 3 / (16 * (N : ℝ))) atTop (𝓝 0) := by
  simpa only [div_div] using tendsto_const_div_atTop_nhds_zero_nat (3 / 16 : ℝ)

theorem wfChain_interpolatedPathLaw_tight (i : ∀ N : ℕ, Fin (N + 1)) :
    IsTightMeasureSet {((μ : ProbabilityMeasure C(ℝ≥0, ℝ)) : Measure C(ℝ≥0, ℝ)) |
      μ ∈ range fun N => chainPathLaw (wfChain N) (fun j => ((j : ℕ) : ℝ) / N)
        (N : ℝ) (i N)} :=
  isTightMeasureSet_chainPathLaw wfChain _ _ i wfChain_isHarmonic_freq
    freq_mem_Icc' tendsto_natCast_atTop_atTop (1 / 4) _
    wf_secondMoment_eventually wf_fourthMoment_eventually wf_fourthError_tendsto

theorem moranChain_neutral_isHarmonic_freq (N : ℕ) :
    (moranChain N 1 one_pos).IsHarmonic (fun i => ((i : ℕ) : ℝ) / N) := by
  funext i
  change (moranChain N 1 one_pos).expect (fun j => ((j : ℕ) : ℝ) / N) i = _
  rw [moranChain, CountKernel.toFinChain_expect]
  calc
    _ = (moran N 1).expect (fun j => ((j : ℕ) : ℝ)) i / N := by
      unfold CountKernel.expect
      simp_rw [← mul_div_assoc]
      rw [Finset.sum_div]
    _ = _ := by rw [moran_expect_id_neutral]

theorem moranChain_abs_freq_change_le_of_ne_zero {N : ℕ} (hN : 1 ≤ N)
    {i j : Fin (N + 1)} (h : (moranChain N 1 one_pos).P i j ≠ 0) :
    |((j : ℕ) : ℝ) / N - ((i : ℕ) : ℝ) / N| ≤ 1 / (N : ℝ) := by
  have hNreal : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  change moranRow N 1 i j ≠ 0 at h
  have hh : (j : ℕ) = i ∨ (j : ℕ) = (i : ℕ) + 1 ∨ (i : ℕ) = (j : ℕ) + 1 := by
    by_contra! hh
    exact h (by simp [moranRow, hh.1, hh.2.1, hh.2.2])
  have hd : |((j : ℕ) : ℝ) - ((i : ℕ) : ℝ)| ≤ 1 := by
    rcases hh with h0 | h1 | h2
    · simp [h0]
    · rw [h1, Nat.cast_add]
      norm_num
    · rw [h2, Nat.cast_add]
      norm_num
  rw [← sub_div, abs_div, abs_of_pos hNreal]
  exact div_le_div_of_nonneg_right hd hNreal.le

theorem moranChain_expect_freq_change_pow_le {N : ℕ} (hN : 1 ≤ N)
    (i : Fin (N + 1)) (k : ℕ) :
    (moranChain N 1 one_pos).expect (fun j => ((((j : ℕ) : ℝ) / N) - ((i : ℕ) : ℝ) / N) ^ k) i ≤
      (1 / (N : ℝ)) ^ k := by
  let C := moranChain N 1 one_pos
  change C.expect (fun j => ((((j : ℕ) : ℝ) / N) - ((i : ℕ) : ℝ) / N) ^ k) i ≤ _
  rw [FinChain.expect_apply]
  have heq : (∑ j, C.P i j * (1 / (N : ℝ)) ^ k) = (1 / (N : ℝ)) ^ k := by
    rw [← Finset.sum_mul, C.row_sum, one_mul]
  rw [← heq]
  apply Finset.sum_le_sum
  intro j _
  by_cases hj : C.P i j = 0
  · simp [hj]
  · apply mul_le_mul_of_nonneg_left _ (C.nonneg i j)
    calc
      _ ≤ |((j : ℕ) : ℝ) / N - ((i : ℕ) : ℝ) / N| ^ k := by
        rw [← abs_pow]
        exact le_abs_self _
      _ ≤ _ := pow_le_pow_left₀ (abs_nonneg _) (moranChain_abs_freq_change_le_of_ne_zero hN hj) _

theorem moranClock_tendsto : Tendsto (fun N : ℕ => (N : ℝ) ^ 2 / 2) atTop atTop := by
  have hn : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h : Tendsto (fun N : ℕ => (N : ℝ) ^ 2) atTop atTop := by
    exact (tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)).comp hn
  simpa only [div_eq_mul_inv] using h.atTop_mul_const (by norm_num : 0 < (2 : ℝ)⁻¹)

theorem moran_secondMoment_eventually :
    ∀ᶠ N : ℕ in atTop, ∀ i : Fin (N + 1),
      (moranChain N 1 one_pos).expect
        (fun j => (((j : ℕ) : ℝ) / N - ((i : ℕ) : ℝ) / N) ^ 2) i ≤
        (1 / 2) / ((N : ℝ)^2 / 2) := by
  filter_upwards [eventually_ge_atTop 1] with N hN i
  refine (moranChain_expect_freq_change_pow_le hN i 2).trans_eq ?_
  ring

theorem moran_fourthMoment_eventually :
    ∀ᶠ N : ℕ in atTop, ∀ i : Fin (N + 1),
      (moranChain N 1 one_pos).expect
        (fun j => (((j : ℕ) : ℝ) / N - ((i : ℕ) : ℝ) / N) ^ 4) i ≤
        (1 / (2 * (N : ℝ)^2)) / ((N : ℝ)^2 / 2) := by
  filter_upwards [eventually_ge_atTop 1] with N hN i
  refine (moranChain_expect_freq_change_pow_le hN i 4).trans_eq ?_
  ring

theorem moran_fourthError_tendsto :
    Tendsto (fun N : ℕ => 1 / (2 * (N : ℝ)^2)) atTop (𝓝 0) := by
  have h := tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)
  have hz : Tendsto (fun N : ℕ => (2 : ℝ)⁻¹ * ((1 / (N : ℝ)) ^ 2)) atTop (𝓝 0) := by
    simpa only [zero_pow (by decide : 2 ≠ 0), mul_zero] using (h.pow 2).const_mul ((2 : ℝ)⁻¹)
  apply hz.congr
  intro N
  ring

theorem moranChain_interpolatedPathLaw_tight (i : ∀ N : ℕ, Fin (N + 1)) :
    IsTightMeasureSet {((μ : ProbabilityMeasure C(ℝ≥0, ℝ)) : Measure C(ℝ≥0, ℝ)) |
      μ ∈ range fun N => chainPathLaw (moranChain N 1 one_pos) (fun j => ((j : ℕ) : ℝ) / N)
        ((N : ℝ)^2 / 2) (i N)} :=
  isTightMeasureSet_chainPathLaw (fun N => moranChain N 1 one_pos) _ _ i
    moranChain_neutral_isHarmonic_freq freq_mem_Icc' moranClock_tendsto (1 / 2) _
    moran_secondMoment_eventually moran_fourthMoment_eventually moran_fourthError_tendsto

theorem moranChain_pathLaw_tendsto_wrightFisherDiffusion (i : ∀ N : ℕ, Fin (N + 1)) {x : ℝ}
    (hx : Tendsto (fun N : ℕ => ((i N : ℕ) : ℝ) / N) atTop (𝓝 x))
    {P : Measure C(ℝ≥0, ℝ)} (hP : IsWrightFisherDiffusionLaw x P) (F : C(ℝ≥0, ℝ) →ᵇ ℝ) :
    Tendsto (fun N : ℕ => ∫ ω,
      F (rescaledPath ((N : ℝ)^2 / 2) fun m => ((ω m : ℕ) : ℝ) / N)
        ∂((moranChain N 1 one_pos).pathLaw (i N)))
      atTop (𝓝 (∫ w, F w ∂P)) :=
  tendsto_integral_of_chains (fun N => moranChain N 1 one_pos) (fun N j => ((j : ℕ) : ℝ) / N)
    (fun N => (N : ℝ)^2 / 2) i moranChain_neutral_isHarmonic_freq freq_mem_Icc'
    moranClock_tendsto (1 / 2) (fun N => 1 / (2 * (N : ℝ)^2))
    moran_secondMoment_eventually moran_fourthMoment_eventually moran_fourthError_tendsto
    moran_generatorLimit polynomialFunctions_continuous hx hP
    (fun _ hQ => IsWrightFisherDiffusionLaw.unique hQ hP) F

end Rhone.Diffusion
