/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.MohleSagitov.CentralPowerDefect
public import Rhone.Coalescent.MohleSagitov.RankedOffspringMeasure
public import Rhone.Coalescent.MohleSagitov.OffspringMomentLimits
public import Rhone.Coalescent.MohleSagitov.RankedSimplexCentralPowers

/-! # Central moments of the ranked offspring measure converge to the first-coordinate moments -/

@[expose] public section

noncomputable section
namespace Rhone.Coalescent.MohleSagitov.XiExpansion

open MeasureTheory Finset Filter Topology
open Rhone.Coalescent Rhone.MarkovChain
open scoped ENNReal NNReal

variable {N : ℕ} {Ω : Type*} [Fintype Ω]

/-- Source: mohle_sagitov1999_preprint, eq. (16), p. 4. -/
def offspringProportion (M : CanningsModel N Ω) (ω : Ω) (i : Fin N) : ℝ := (M.ν ω i : ℝ) / N

/-- Source: mohle_sagitov1999_preprint, eq. (10), p. 3. -/
theorem sum_offspringProportion (M : CanningsModel N Ω) (hN : 0 < N) (ω : Ω) :
    ∑ i, offspringProportion M ω i = 1 := by
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  unfold offspringProportion
  rw [← Finset.sum_div, ← Nat.cast_sum, M.sum_ν ω, div_self hNr]

/-- Source: mohle_sagitov1999_preprint, eq. (16), p. 4. -/
theorem offspringProportion_nonneg (M : CanningsModel N Ω) (ω : Ω) (i : Fin N) :
    0 ≤ offspringProportion M ω i := by
  unfold offspringProportion
  positivity

/-- Source: mohle_sagitov1999_preprint, eq. (16), p. 4. -/
theorem pairCount_eq (M : CanningsModel N Ω) (hN : 0 < N) (ω : Ω) :
    (M.pairCount ω : ℝ) = (N : ℝ) ^ 2 * ∑ i, offspringProportion M ω i ^ 2 - N := by
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have h1 : (M.pairCount ω : ℝ) = ∑ i, ((M.ν ω i : ℝ) * ((M.ν ω i : ℝ) - 1)) := by
    unfold CanningsModel.pairCount
    push_cast
    exact sum_congr rfl fun i _ => by simp only [Nat.cast_descFactorial_two]
  have h2 : ∑ i, ((M.ν ω i : ℝ) * ((M.ν ω i : ℝ) - 1)) =
      ∑ i, (M.ν ω i : ℝ) ^ 2 - N := by
    have : ∑ i, (M.ν ω i : ℝ) = N := by exact_mod_cast M.sum_ν ω
    rw [← this, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  have h3 : (N : ℝ) ^ 2 * ∑ i, offspringProportion M ω i ^ 2 = ∑ i, (M.ν ω i : ℝ) ^ 2 := by
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by
      unfold offspringProportion
      field_simp
  rw [h1, h2, h3]

/-- Source: schweinsberg2000, Lemma 26, pp. 32--33. -/
theorem rankedCentralPower_rankedOffspring (M : CanningsModel N Ω) (hN : 0 < N) (ω : Ω)
    (k : ℕ) (hk : 1 ≤ k) :
    rankedSimplexCentralPower k (rankedOffspring M hN ω) =
      (∑ i, offspringProportion M ω i ^ k) / ∑ i, offspringProportion M ω i ^ 2 := by
  have hs : ∑ i, offspringProportion M ω i ^ 2 ≠ 0 := by
    have := inv_card_le_sum_sq (x := offspringProportion M ω) (sum_offspringProportion M hN ω)
    rw [Fintype.card_fin] at this
    exact (lt_of_lt_of_le (by positivity : (0 : ℝ) < 1 / N) this).ne'
  have h2 := rankedSimplexPowerSum_rankedOffspring M hN ω 2 (by omega)
  have hk' := rankedSimplexPowerSum_rankedOffspring M hN ω k hk
  unfold rankedSimplexCentralPower
  have hne : rankedSimplexPowerSum 2 (rankedOffspring M hN ω) ≠ 0 := by
    rw [h2]; exact hs
  simp only [hne, ↓reduceIte]
  rw [hk', h2]
  rfl

/-- Source: mohle_sagitov1999_preprint, eq. (16), p. 4. -/
theorem sum_sq_offspringProportion_ne_zero (M : CanningsModel N Ω) (hN : 0 < N) (ω : Ω) :
    ∑ i, offspringProportion M ω i ^ 2 ≠ 0 := by
  have := inv_card_le_sum_sq (x := offspringProportion M ω) (sum_offspringProportion M hN ω)
  rw [Fintype.card_fin] at this
  exact (lt_of_lt_of_le (by positivity : (0 : ℝ) < 1 / N) this).ne'

/-- Source: mohle_sagitov1999_preprint, eq. (16), p. 4. -/
theorem sum_descFactorial_mul_pow (M : CanningsModel N Ω) (hN : 0 < N) (ω : Ω) (m : ℕ) :
    ∑ i, ((M.ν ω i).descFactorial 2 : ℝ) * offspringProportion M ω i ^ m =
      (N : ℝ) ^ 2 * ∑ i, offspringProportion M ω i ^ (m + 2) -
        N * ∑ i, offspringProportion M ω i ^ (m + 1) := by
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [mul_sum, mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  have hν : (M.ν ω i : ℝ) = N * offspringProportion M ω i := by
    unfold offspringProportion
    field_simp
  rw [Nat.cast_descFactorial_two, hν]
  ring

/-- Source: mohle_sagitov1999_preprint, eq. (16), p. 4; mohle_sagitov1999_preprint, eq. (19), p. 5.
-/
theorem pairWeight_mul_central (M : CanningsModel N Ω) (hN : 0 < N) (c : ℝ) (ω : Ω) (m : ℕ) :
    pairWeight M c ω * rankedSimplexCentralPower (m + 2) (rankedOffspring M hN ω) =
      M.w ω / (c * (N : ℝ) ^ 2) *
          ∑ i, ((M.ν ω i).descFactorial 2 : ℝ) * offspringProportion M ω i ^ m +
        M.w ω / (c * N) * centralDefect (offspringProportion M ω) (m + 2) := by
  by_cases hc : c = 0
  · simp [pairWeight, hc]
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hs := sum_sq_offspringProportion_ne_zero M hN ω
  rw [rankedCentralPower_rankedOffspring M hN ω (m + 2) (by omega),
    sum_descFactorial_mul_pow M hN ω m]
  unfold pairWeight centralDefect
  rw [pairCount_eq M hN ω, show m + 2 - 1 = m + 1 by omega]
  field_simp
  ring

/-- Source: mohle_sagitov1999_preprint, eq. (16), p. 4; mohle_sagitov1999_preprint, eq. (19), p. 5.
-/
def firstCoordinateMoment (M : CanningsModel N Ω) (hN : 0 < N) (c : ℝ) (m : ℕ) : ℝ :=
  ∑ ω, M.w ω / (c * N) * ((M.ν ω ⟨0, hN⟩).descFactorial 2 : ℝ) *
    ((M.ν ω ⟨0, hN⟩ : ℝ) / N) ^ m

/-- Source: mohle_sagitov1999_preprint, eq. (16), p. 4; mohle_sagitov1999_preprint, eq. (19), p. 5.
-/
theorem firstCoordinateMoment_eq_integral (M : CanningsModel N Ω) (hN : 0 < N) {c : ℝ}
    (hc : 0 ≤ c) (m : ℕ) :
    firstCoordinateMoment M hN c m = ∫ x, simplexMonomial (fun _ : Fin 1 => m) x
      ∂offspringSimplexMeasure M (Nat.succ_le_of_lt hN) hN c := by
  rw [integral_offspringSimplexMeasure M (Nat.succ_le_of_lt hN) hN hc _
    (continuous_simplexMonomial _)]
  unfold firstCoordinateMoment
  apply sum_congr rfl
  intro ω _
  simp only [offspringFactorialWeight, simplexMonomial, simplexCoordinate,
    ContinuousMap.coe_mk, offspringSimplexPoint, Fin.prod_univ_one, pow_one]
  have : (Fin.castLE (Nat.succ_le_of_lt hN) (0 : Fin 1) : Fin N) = ⟨0, hN⟩ := rfl
  rw [this]
  ring

/-- Source: mohle_sagitov1999_preprint, eq. (16), p. 4; mohle_sagitov1999_preprint, eq. (19), p. 5.
-/
theorem integral_central_eq (M : CanningsModel N Ω) (hN : 0 < N) {c : ℝ} (hc : 0 ≤ c) (m : ℕ) :
    ∫ x, rankedSimplexCentralPower (m + 2) x ∂rankedOffspringMeasure M hN c =
      firstCoordinateMoment M hN c m +
        1 / (c * N) * ∑ ω, M.w ω * centralDefect (offspringProportion M ω) (m + 2) := by
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [integral_rankedOffspringMeasure M hN hc _ (continuous_rankedSimplexCentralPower
    (by omega)), sum_congr rfl fun ω _ => pairWeight_mul_central M hN c ω m, sum_add_distrib]
  congr 1
  · have h := M.sum_w_mul_sum_parents
      (fun a => (a.descFactorial 2 : ℝ) * ((a : ℝ) / N) ^ m) ⟨0, hN⟩
    unfold firstCoordinateMoment
    have e : ∀ ω, M.w ω / (c * (N : ℝ) ^ 2) *
        ∑ i, ((M.ν ω i).descFactorial 2 : ℝ) * offspringProportion M ω i ^ m =
        1 / (c * (N : ℝ) ^ 2) * (M.w ω * ∑ p, ((M.ν ω p).descFactorial 2 : ℝ) *
          ((M.ν ω p : ℝ) / N) ^ m) := by
      intro ω
      unfold offspringProportion
      ring
    rw [sum_congr rfl fun ω _ => e ω, ← mul_sum, h]
    by_cases hc0 : c = 0
    · simp [hc0]
    · rw [mul_sum, mul_sum]
      apply sum_congr rfl
      intro ω _
      field_simp
  · rw [mul_sum]
    apply sum_congr rfl
    intro ω _
    ring

/-- Source: mohle_sagitov1999_preprint, eq. (16), p. 4. -/
theorem sum_w_mul_variance (M : CanningsModel N Ω) (hN : 2 ≤ N) :
    ∑ ω, M.w ω * (∑ i, offspringProportion M ω i ^ 2 - 1 / (N : ℝ)) =
      M.pairCoalProb * ((N : ℝ) - 1) / N := by
  have hN0 : 0 < N := by omega
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN0.ne'
  have hN1 : ((N : ℝ) - 1) ≠ 0 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have h := M.pairCoalProb_eq_sum
  rw [Nat.cast_descFactorial_two] at h
  have h2 : ∑ ω, M.w ω * (M.pairCount ω : ℝ) = M.pairCoalProb * ((N : ℝ) * (N - 1)) := by
    rw [h, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro ω _
    field_simp
  have hv : ∀ ω, ∑ i, offspringProportion M ω i ^ 2 - 1 / (N : ℝ) =
      (M.pairCount ω : ℝ) / (N : ℝ) ^ 2 := by
    intro ω
    rw [pairCount_eq M hN0 ω]
    field_simp
  simp only [hv, ← mul_div_assoc, ← Finset.sum_div, h2]
  field_simp

/-- Source: mohle_sagitov1999_preprint, eq. (16), p. 4. -/
theorem abs_defect_sum_le (M : CanningsModel N Ω) (hN : 2 ≤ N) (m : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    |∑ ω, M.w ω * centralDefect (offspringProportion M ω) (m + 2)| ≤
      (((m : ℝ) * (N * Real.sqrt δ + 1) + 1 / δ)) *
        (M.pairCoalProb * ((N : ℝ) - 1) / N) := by
  have hN0 : 0 < N := by omega
  rw [← sum_w_mul_variance M hN, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun ω _ => ?_)
  rw [abs_mul, abs_of_nonneg (M.w_nonneg ω)]
  have := centralDefect_abs_le (x := offspringProportion M ω) (offspringProportion_nonneg M ω)
    (sum_offspringProportion M hN0 ω) (m + 2) (by omega) hδ
  rw [Fintype.card_fin] at this
  have hk : ((m + 2 : ℕ) : ℝ) - 2 = m := by push_cast; ring
  rw [hk] at this
  calc M.w ω * |centralDefect (offspringProportion M ω) (m + 2)|
      ≤ M.w ω * ((((m : ℝ) * (N * Real.sqrt δ + 1) + 1 / δ)) *
        (∑ i, offspringProportion M ω i ^ 2 - 1 / (N : ℝ))) :=
        mul_le_mul_of_nonneg_left this (M.w_nonneg ω)
    _ = _ := by ring

/-- Source: mohle_sagitov1999_preprint, eq. (16), p. 4. -/
theorem canonical_pair_eq (M : CanningsModel N Ω) (hN : 2 ≤ N) :
    M.canonicalFactorialMoment (fun _ : Fin 1 => 2) = M.pairCoalProb * ((N : ℝ) - 1) := by
  have hN1 : ((N : ℝ) - 1) ≠ 0 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have h := M.pairCoalProb_eq ⟨0, by omega⟩
  rw [h, div_mul_cancel₀ _ hN1]
  unfold CanningsModel.canonicalFactorialMoment
  have h1 : 1 ≤ N := by omega
  simp only [h1, ↓reduceDIte]
  apply sum_congr rfl
  intro ω _
  congr 1
  simp only [Finset.univ_unique, Finset.prod_singleton, Nat.cast_descFactorial_two]
  rfl

/-- Source: mohle_sagitov1999_preprint, eq. (16), p. 4; mohle_sagitov1999_preprint, Thm. 2.1, p. 5.
-/
theorem pairCoalProb_div_tendsto {Ω : ℕ → Type*} [∀ N, Fintype (Ω N)]
    (M : ∀ N, CanningsModel N (Ω N)) (c : ℕ → ℝ) (hc : ∀ᶠ N in atTop, 0 < c N) {L : ℝ}
    (hL : Tendsto (fun N => (M N).canonicalFactorialMoment (fun _ : Fin 1 => 2) /
      (c N * (N : ℝ))) atTop (𝓝 L)) :
    Tendsto (fun N => (M N).pairCoalProb / c N) atTop (𝓝 L) := by
  have hr : Tendsto (fun N : ℕ => (N : ℝ) / ((N : ℝ) - 1)) atTop (𝓝 1) := by
    simpa only [← sub_eq_add_neg] using tendsto_natCast_div_add_atTop (-1 : ℝ)
  have h := hL.mul hr
  rw [mul_one] at h
  refine h.congr' ?_
  filter_upwards [hc, eventually_ge_atTop 2] with N hcN hN
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN1 : ((N : ℝ) - 1) ≠ 0 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  rw [canonical_pair_eq (M N) hN]
  field_simp

section Sequence

variable {Ω : ℕ → Type*} [∀ N, Fintype (Ω N)]

/-- Source: mohle_sagitov1999_preprint, eq. (16), p. 4; mohle_sagitov1999_preprint, eq. (19), p. 5.
-/
def rankedOffspringMeasureSeq (M : ∀ N, CanningsModel N (Ω N)) (c : ℕ → ℝ) (N : ℕ) :
    Measure RankedSimplex :=
  if h : 0 < N then rankedOffspringMeasure (M N) h (c N) else 0

/-- Source: mohle_sagitov1999_preprint, eq. (16), p. 4. -/
theorem tendsto_defect_zero (M : ∀ N, CanningsModel N (Ω N)) (c : ℕ → ℝ)
    (hc : ∀ᶠ N in atTop, 0 < c N) {L2 : ℝ}
    (hL2 : Tendsto (fun N => (M N).canonicalFactorialMoment (fun _ : Fin 1 => 2) /
      (c N * (N : ℝ))) atTop (𝓝 L2)) (m : ℕ) :
    Tendsto (fun N => (if 0 < N then
      1 / (c N * N) * ∑ ω, (M N).w ω * centralDefect (offspringProportion (M N) ω) (m + 2)
      else 0)) atTop (𝓝 0) := by
  have hpc := pairCoalProb_div_tendsto M c hc hL2
  set u : ℕ → ℝ := fun N => 1 / Real.sqrt N with hu
  have hu0 : Tendsto u atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ => Real.sqrt N) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    refine h1.inv_tendsto_atTop.congr fun N => ?_
    simp [hu]
  have hE : Tendsto (fun N : ℕ => (m : ℝ) * (Real.sqrt (u N) + 1 / N) + u N) atTop (𝓝 0) := by
    have h2 : Tendsto (fun N => Real.sqrt (u N)) atTop (𝓝 0) := by
      have := (Real.continuous_sqrt.tendsto 0).comp hu0
      simpa only [Function.comp_def, Real.sqrt_zero] using this
    have h3 : Tendsto (fun N : ℕ => 1 / (N : ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
    simpa using ((h2.add h3).const_mul (m : ℝ)).add hu0
  have hprod := hpc.mul hE
  rw [mul_zero] at hprod
  refine squeeze_zero_norm' ?_ hprod
  filter_upwards [hc, eventually_ge_atTop 2] with N hcN hN
  have hN0 : 0 < N := by omega
  simp only [hN0, ↓reduceIte]
  have hNr : 0 < (N : ℝ) := Nat.cast_pos.mpr hN0
  have hsq : 0 < Real.sqrt N := Real.sqrt_pos.mpr hNr
  have hδ : 0 < u N := by simp only [hu]; positivity
  have hb := abs_defect_sum_le (M N) hN m hδ
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (c N * N))]
  have hpc0 : 0 ≤ (M N).pairCoalProb / c N :=
    div_nonneg (CanningsModel.pairCoalProb_nonneg _) hcN.le
  set K : ℝ := (m : ℝ) * (N * Real.sqrt (u N) + 1) + 1 / u N with hK
  have hK0 : 0 ≤ K := by positivity
  have h1 : 1 / (c N * N) * |∑ ω, (M N).w ω * centralDefect (offspringProportion (M N) ω)
      (m + 2)| ≤ 1 / (c N * N) * (K * ((M N).pairCoalProb * ((N : ℝ) - 1) / N)) :=
    mul_le_mul_of_nonneg_left hb (by positivity)
  have hNle : ((N : ℝ) - 1) / N ≤ 1 := by
    rw [div_le_one hNr]; linarith
  have hu_inv : 1 / u N / N = u N := by
    simp only [hu, one_div, inv_inv]
    field_simp
    exact Real.sq_sqrt hNr.le
  have h2 : K * ((N : ℝ) - 1) / N / N ≤ (m : ℝ) * (Real.sqrt (u N) + 1 / N) + u N := by
    calc K * ((N : ℝ) - 1) / N / N = K / N * (((N : ℝ) - 1) / N) := by ring
      _ ≤ K / N * 1 := mul_le_mul_of_nonneg_left hNle (by positivity)
      _ = (m : ℝ) * (Real.sqrt (u N) + 1 / N) + 1 / u N / N := by
        rw [hK]; field_simp
      _ = _ := by rw [hu_inv]
  calc 1 / (c N * N) * |∑ ω, (M N).w ω * centralDefect (offspringProportion (M N) ω) (m + 2)|
      ≤ 1 / (c N * N) * (K * ((M N).pairCoalProb * ((N : ℝ) - 1) / N)) := h1
    _ = (M N).pairCoalProb / c N * (K * ((N : ℝ) - 1) / N / N) := by
        field_simp [hcN.ne']
    _ ≤ (M N).pairCoalProb / c N * ((m : ℝ) * (Real.sqrt (u N) + 1 / N) + u N) :=
        mul_le_mul_of_nonneg_left h2 hpc0

/-- Source: mohle_sagitov1999_preprint, eq. (16), p. 4; mohle_sagitov1999_preprint, eq. (19), p. 5;
mohle_sagitov1999_preprint, Thm. 2.1, p. 5. -/
theorem tendsto_rankedCentral_moment (M : ∀ N, CanningsModel N (Ω N)) (c : ℕ → ℝ)
    (hc : ∀ᶠ N in atTop, 0 < c N)
    (hordered : ∀ (r : ℕ) (b : Fin r → ℕ), 0 < r → (∀ i, 2 ≤ b i) → Antitone b →
      ∃ L : ℝ, Tendsto (fun N => (M N).canonicalFactorialMoment b /
        (c N * (N : ℝ) ^ ((∑ i, b i) - r))) atTop (𝓝 L))
    (k : ℕ) (hk : 2 ≤ k) :
    ∃ L : ℝ, Tendsto (fun N => (M N).canonicalFactorialMoment (fun _ : Fin 1 => k) /
        (c N * (N : ℝ) ^ (k - 1))) atTop (𝓝 L) ∧
      Tendsto (fun N => ∫ x, rankedSimplexCentralPower k x ∂rankedOffspringMeasureSeq M c N)
        atTop (𝓝 L) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  obtain ⟨L, hL⟩ := hordered 1 (fun _ => m + 2) one_pos (fun _ => hk) (fun _ _ _ => le_rfl)
  obtain ⟨L2, hL2⟩ := hordered 1 (fun _ => 2) one_pos (fun _ => le_rfl) (fun _ _ _ => le_rfl)
  have hL' : Tendsto (fun N => (M N).canonicalFactorialMoment (fun _ : Fin 1 => m + 2) /
      (c N * (N : ℝ) ^ (m + 2 - 1))) atTop (𝓝 L) := by
    refine hL.congr fun N => ?_
    have e : (∑ _i : Fin 1, (m + 2)) - 1 = m + 2 - 1 := by simp
    rw [e]
  have hL2' : Tendsto (fun N => (M N).canonicalFactorialMoment (fun _ : Fin 1 => 2) /
      (c N * (N : ℝ))) atTop (𝓝 L2) := by
    refine hL2.congr fun N => ?_
    have e : (∑ _i : Fin 1, 2) - 1 = 1 := by simp
    rw [e, pow_one]
  refine ⟨L, hL', ?_⟩
  have hB := offspringSimplexMeasureSequence_mass_tendsto M 1 c hc
    (by simpa only [pow_one] using hL2')
  have hI := offspringSimplexMeasureSequence_moment_tendsto M 1 c hc (fun _ => m) hB
    (by
      refine hL'.congr fun N => ?_
      have e : (m + 2 - 1) = (∑ _i : Fin 1, m) + 1 := by simp
      rw [e])
  have hD := tendsto_defect_zero M c hc hL2' m
  have hsum := hI.add hD
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [offspringSimplexMeasureSequence_coe_eventually M 1 c, hc,
    eventually_ge_atTop 1] with N hN hcN hN1
  obtain ⟨hr, hpos, heq⟩ := hN
  have hN0 : 0 < N := hpos
  simp only [rankedOffspringMeasureSeq, hN0, ↓reduceDIte, ↓reduceIte]
  rw [integral_central_eq (M N) hN0 hcN.le m, heq,
    firstCoordinateMoment_eq_integral (M N) hN0 hcN.le]

end Sequence

end Rhone.Coalescent.MohleSagitov.XiExpansion
