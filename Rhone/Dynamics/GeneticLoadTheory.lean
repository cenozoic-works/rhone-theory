/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Dynamics.GeneticLoad
public import Rhone.Dynamics.MutationSelectionBounds
public import Rhone.Dynamics.SubstitutionalLoad
public import Rhone.Dynamics.HaighRecursion
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Genetic load theory

Source: haldane1937_variation; muller1950_load; haldane1957_cost_selection; crow1958_load;
muller1964; kimura_maruyama1966; crow_kimura1970, ch. 6. -/

@[expose] public section

namespace Rhone.Dynamics.GeneticLoadTheory

open Filter Finset MeasureTheory
open scoped Nat Topology

noncomputable def geneticLoad (wMax wBar : ℝ) : ℝ := (wMax - wBar) / wMax

/-- Source: crow1958_load, p. 5; crow_kimura1970, sec. 6.5. -/
theorem geneticLoad_one (wBar : ℝ) : geneticLoad 1 wBar = 1 - wBar := by
  simp only [geneticLoad, div_one]

/-! ## Haldane-Muller mutational load -/

/-- Source: haldane1937_variation; muller1950_load; crow_kimura1970, sec. 6.5. -/
theorem diploid_mutational_load_exact {h s μ q : ℝ} (hq1 : q ≠ 1)
    (hW : 1 - 2 * h * s * q * (1 - q) - s * q ^ 2 ≠ 0)
    (hfix : dipMutSelStep h s μ q = q) :
    geneticLoad 1 (meanFit 1 (1 - h * s) (1 - s) (1 - q)) = μ + h * s * (1 - μ) * q := by
  have hQ := dip_fixed_quadratic hq1 hW hfix
  simp only [geneticLoad, div_one, meanFit]
  linear_combination hQ

/-- Source: haldane1937_variation; crow_kimura1970, sec. 6.5. -/
theorem diploid_additive_load_indep_of_s {s μ q : ℝ} (hs : s ≠ 0) (hμ : 1 + μ ≠ 0) (hq1 : q ≠ 1)
    (hW : 1 - 2 * (1 / 2) * s * q * (1 - q) - s * q ^ 2 ≠ 0)
    (hfix : dipMutSelStep (1 / 2) s μ q = q) :
    geneticLoad 1 (meanFit 1 (1 - (1 / 2) * s) (1 - s) (1 - q)) = 2 * μ / (1 + μ) := by
  rw [diploid_mutational_load_exact hq1 hW hfix,
    dip_fixed_eq_of_h_eq_half hs hμ hq1 hW hfix]
  field_simp
  ring

/-- Source: haldane1937_variation; crow_kimura1970, sec. 6.5. -/
theorem diploid_mutational_load_bounds {h s μ q : ℝ} (hh : 0 < h) (hhalf : h ≤ 1 / 2)
    (hs : 0 < s) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hW : 1 - 2 * h * s * q * (1 - q) - s * q ^ 2 ≠ 0)
    (hfix : dipMutSelStep h s μ q = q) :
    2 * μ / (1 + μ) - (1 - 2 * h) * (1 - μ) * μ ^ 2 / (h ^ 2 * s * (1 + μ) ^ 3) ≤
        geneticLoad 1 (meanFit 1 (1 - h * s) (1 - s) (1 - q)) ∧
      geneticLoad 1 (meanFit 1 (1 - h * s) (1 - s) (1 - q)) ≤ 2 * μ / (1 + μ) := by
  rw [diploid_mutational_load_exact hq1.ne hW hfix]
  have h1μ : 0 < 1 + μ := by linarith
  have hc : 0 ≤ h * s * (1 - μ) := mul_nonneg (mul_nonneg hh.le hs.le) (sub_nonneg.mpr hμ1)
  have hlo := dip_fixed_sharp_ge_of_h_le_half hh hs hμ0 hhalf hq0 hq1 hW hfix
  have hhi := dip_fixed_le_of_h_le_half hh hs hμ0 hhalf hq0 hq1 hW hfix
  have hne_h : h ≠ 0 := hh.ne'
  have hne_s : s ≠ 0 := hs.ne'
  have hne_1μ : 1 + μ ≠ 0 := h1μ.ne'
  constructor
  · have hmul := mul_le_mul_of_nonneg_left hlo hc
    have heq :
        μ + h * s * (1 - μ) *
          (μ / (h * s * (1 + μ)) - (1 - 2 * h) * μ ^ 2 / (h ^ 3 * s ^ 2 * (1 + μ) ^ 3)) =
        2 * μ / (1 + μ) - (1 - 2 * h) * (1 - μ) * μ ^ 2 / (h ^ 2 * s * (1 + μ) ^ 3) := by
      field_simp
      ring
    linarith
  · have hmul := mul_le_mul_of_nonneg_left hhi hc
    have heq : μ + h * s * (1 - μ) * (μ / (h * s * (1 + μ))) = 2 * μ / (1 + μ) := by
      field_simp
      ring
    linarith

/-- Source: haldane1937_variation; muller1950_load; crow_kimura1970, sec. 6.5. -/
theorem diploid_mutational_load_limit {h s : ℝ} (hh : 0 < h) (hhalf : h ≤ 1 / 2) (hs : 0 < s)
    {q : ℝ → ℝ}
    (heq : ∀ᶠ μ in 𝓝[>] (0 : ℝ), 0 ≤ q μ ∧ q μ < 1 ∧
      1 - 2 * h * s * q μ * (1 - q μ) - s * q μ ^ 2 ≠ 0 ∧
      dipMutSelStep h s μ (q μ) = q μ) :
    Tendsto
      (fun μ => geneticLoad 1 (meanFit 1 (1 - h * s) (1 - s) (1 - q μ)) / μ)
      (𝓝[>] (0 : ℝ)) (𝓝 2) := by
  have hIoo : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT zero_lt_one
  have hhi_lim : Tendsto (fun μ : ℝ => 2 / (1 + μ)) (𝓝[>] (0 : ℝ)) (𝓝 2) := by
    have hc : ContinuousAt (fun μ : ℝ => 2 / (1 + μ)) 0 :=
      continuousAt_const.div (continuousAt_const.add continuousAt_id) (by norm_num)
    simpa only [add_zero, div_one] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hlo_lim :
      Tendsto (fun μ : ℝ =>
        2 / (1 + μ) - (1 - 2 * h) * (1 - μ) * μ / (h ^ 2 * s * (1 + μ) ^ 3))
        (𝓝[>] (0 : ℝ)) (𝓝 2) := by
    have herr :
        Tendsto (fun μ : ℝ => (1 - 2 * h) * (1 - μ) * μ / (h ^ 2 * s * (1 + μ) ^ 3))
          (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hden : h ^ 2 * s * (1 + (0 : ℝ)) ^ 3 ≠ 0 := by positivity
      have hc : ContinuousAt
          (fun μ : ℝ => (1 - 2 * h) * (1 - μ) * μ / (h ^ 2 * s * (1 + μ) ^ 3)) 0 := by
        fun_prop (disch := exact hden)
      simpa only [mul_zero, zero_div] using hc.tendsto.mono_left nhdsWithin_le_nhds
    simpa only [sub_zero] using hhi_lim.sub herr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hhi_lim ?_ ?_
  · filter_upwards [heq, hIoo] with μ hq hμ
    obtain ⟨hq0, hq1, hW, hfix⟩ := hq
    obtain ⟨hμ0, hμ1⟩ := hμ
    have hb := (diploid_mutational_load_bounds hh hhalf hs hμ0.le hμ1.le hq0 hq1 hW hfix).1
    have hdiv := div_le_div_of_nonneg_right hb hμ0.le
    have hne : μ ≠ 0 := hμ0.ne'
    have h1μ : 1 + μ ≠ 0 := by linarith
    have hhs : h ^ 2 * s * (1 + μ) ^ 3 ≠ 0 := by positivity
    have heq' :
        (2 * μ / (1 + μ) - (1 - 2 * h) * (1 - μ) * μ ^ 2 / (h ^ 2 * s * (1 + μ) ^ 3)) / μ =
        2 / (1 + μ) - (1 - 2 * h) * (1 - μ) * μ / (h ^ 2 * s * (1 + μ) ^ 3) := by
      field_simp
    rwa [heq'] at hdiv
  · filter_upwards [heq, hIoo] with μ hq hμ
    obtain ⟨hq0, hq1, hW, hfix⟩ := hq
    obtain ⟨hμ0, hμ1⟩ := hμ
    have hb := (diploid_mutational_load_bounds hh hhalf hs hμ0.le hμ1.le hq0 hq1 hW hfix).2
    have hdiv := div_le_div_of_nonneg_right hb hμ0.le
    have hne : μ ≠ 0 := hμ0.ne'
    have h1μ : 1 + μ ≠ 0 := by linarith
    have heq' : (2 * μ / (1 + μ)) / μ = 2 / (1 + μ) := by field_simp
    rwa [heq'] at hdiv

/-- Source: muller1964; kimura_maruyama1966; crow_kimura1970, sec. 6.5. -/
theorem multilocus_poisson_mutational_load {s : ℝ} (hs : s ≠ 0) (U : ℝ) :
    geneticLoad 1 (HaighRecursion.meanFitness s (HaighRecursion.poissonWeight (U / s))) =
      1 - Real.exp (-U) := by
  rw [geneticLoad_one, HaighRecursion.meanFitness_poissonWeight_fixed hs]

/-! ## Crow segregational load -/

/-- Source: crow1958_load; crow_kimura1970, sec. 6.2. -/
theorem crow_segregational_load_sandwich {s1 s2 : ℝ} (hs1 : 0 < s1) (hs2 : 0 < s2) :
    min s1 s2 / 2 ≤ s1 * s2 / (s1 + s2) ∧
      s1 * s2 / (s1 + s2) < min s1 s2 ∧
      s1 * s2 / (s1 + s2) ≤ (s1 + s2) / 4 := by
  have hsum : 0 < s1 + s2 := add_pos hs1 hs2
  refine ⟨?_, ?_, ?_⟩
  · rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) hsum]
    rcases le_total s1 s2 with hle | hle
    · rw [min_eq_left hle]
      nlinarith
    · rw [min_eq_right hle]
      nlinarith
  · rw [lt_min_iff]
    constructor
    · rw [div_lt_iff₀ hsum]
      nlinarith
    · rw [div_lt_iff₀ hsum]
      nlinarith
  · rw [div_le_div_iff₀ hsum (by norm_num : (0 : ℝ) < 4)]
    nlinarith [sq_nonneg (s1 - s2)]

/-- Source: crow1958_load; crow_kimura1970, secs. 6.2, 6.5. -/
theorem crow_segregational_gt_mutational {h s μ q s1 s2 : ℝ} (hh : 0 < h) (hhalf : h ≤ 1 / 2)
    (hs : 0 < s) (hμ0 : 0 ≤ μ) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hW : 1 - 2 * h * s * q * (1 - q) - s * q ^ 2 ≠ 0)
    (hfix : dipMutSelStep h s μ q = q)
    (hs1 : 0 < s1) (hs1' : s1 < 1) (hs2 : 0 < s2) (hs2' : s2 < 1)
    (hcmp : 4 * μ < min s1 s2) :
    geneticLoad 1 (meanFit 1 (1 - h * s) (1 - s) (1 - q)) <
      geneticLoad 1 (meanFit (1 - s1) 1 (1 - s2) (s2 / (s1 + s2))) := by
  have hμ1 : μ ≤ 1 := by
    have : min s1 s2 < 1 := lt_of_le_of_lt (min_le_left s1 s2) hs1'
    linarith
  have hLm := (diploid_mutational_load_bounds hh hhalf hs hμ0 hμ1 hq0 hq1 hW hfix).2
  have h2μ : 2 * μ / (1 + μ) ≤ 2 * μ := by
    rw [div_le_iff₀ (by linarith : (0 : ℝ) < 1 + μ)]
    nlinarith
  have hLs : geneticLoad 1 (meanFit (1 - s1) 1 (1 - s2) (s2 / (s1 + s2))) =
      s1 * s2 / (s1 + s2) := by
    rw [geneticLoad_one, overdominance_segregation_load hs1 hs1' hs2 hs2']
  have hsand := (crow_segregational_load_sandwich hs1 hs2).1
  rw [hLs]
  linarith

/-! ## Kimura-Maruyama synergistic epistasis load reduction -/

private theorem hasSum_poissonWeight_mul_nat (m : ℝ) :
    HasSum (fun k : ℕ => HaighRecursion.poissonWeight m k * k) m := by
  rw [← hasSum_nat_add_iff' 1]
  have h := (HaighRecursion.hasSum_poissonWeight m).mul_left m
  rw [mul_one] at h
  have hsub : m - ∑ i ∈ range 1, HaighRecursion.poissonWeight m i * i = m := by
    simp only [sum_range_one, Nat.cast_zero, mul_zero, sub_zero]
  rw [hsub]
  refine h.congr_fun fun k => ?_
  simp only [HaighRecursion.poissonWeight, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
    Nat.cast_one, pow_succ]
  have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
  field_simp

private theorem hasSum_poissonWeight_mul_fall2 (m : ℝ) :
    HasSum (fun k : ℕ => HaighRecursion.poissonWeight m k * ((k : ℝ) * ((k : ℝ) - 1))) (m ^ 2) := by
  rw [← hasSum_nat_add_iff' 2]
  have h := (HaighRecursion.hasSum_poissonWeight m).mul_left (m ^ 2)
  rw [mul_one] at h
  have hsub :
      m ^ 2 - ∑ i ∈ range 2, HaighRecursion.poissonWeight m i * ((i : ℝ) * ((i : ℝ) - 1)) =
      m ^ 2 := by
    simp only [sum_range_succ, sum_range_zero, zero_add, Nat.cast_zero, Nat.cast_one, zero_mul,
      mul_zero, sub_self, sub_zero]
  rw [hsub]
  refine h.congr_fun fun k => ?_
  simp only [HaighRecursion.poissonWeight, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
    Nat.cast_one, Nat.cast_ofNat, pow_add]
  have h1 : ((k : ℝ) + 1) ≠ 0 := by positivity
  have h2 : ((k : ℝ) + 2) ≠ 0 := by positivity
  field_simp
  ring

private theorem hasSum_poissonWeight_mul_sq (m : ℝ) :
    HasSum (fun k : ℕ => HaighRecursion.poissonWeight m k * (k : ℝ) ^ 2) (m ^ 2 + m) := by
  have h := (hasSum_poissonWeight_mul_fall2 m).add (hasSum_poissonWeight_mul_nat m)
  refine h.congr_fun fun k => ?_
  ring

private theorem hasSum_poissonWeight_mul_fall3 (m : ℝ) :
    HasSum
      (fun k : ℕ => HaighRecursion.poissonWeight m k * ((k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2)))
      (m ^ 3) := by
  rw [← hasSum_nat_add_iff' 3]
  have h := (HaighRecursion.hasSum_poissonWeight m).mul_left (m ^ 3)
  rw [mul_one] at h
  have hsub :
      m ^ 3 - ∑ i ∈ range 3,
        HaighRecursion.poissonWeight m i * ((i : ℝ) * ((i : ℝ) - 1) * ((i : ℝ) - 2)) =
      m ^ 3 := by
    simp only [sum_range_succ, sum_range_zero, zero_add, Nat.cast_zero, Nat.cast_one,
      Nat.cast_ofNat, zero_mul, mul_zero, sub_self, sub_zero]
  rw [hsub]
  refine h.congr_fun fun k => ?_
  simp only [HaighRecursion.poissonWeight, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
    Nat.cast_one, Nat.cast_ofNat, pow_add]
  have h1 : ((k : ℝ) + 1) ≠ 0 := by positivity
  have h2 : ((k : ℝ) + 2) ≠ 0 := by positivity
  have h3 : ((k : ℝ) + 3) ≠ 0 := by positivity
  field_simp
  ring

private theorem hasSum_poissonWeight_mul_cube (m : ℝ) :
    HasSum (fun k : ℕ => HaighRecursion.poissonWeight m k * (k : ℝ) ^ 3)
      (m ^ 3 + 3 * m ^ 2 + m) := by
  have h1 := hasSum_poissonWeight_mul_fall3 m
  have h2 := (hasSum_poissonWeight_mul_fall2 m).mul_left 3
  have h3 := hasSum_poissonWeight_mul_nat m
  have h := (h1.add h2).add h3
  refine h.congr_fun fun k => ?_
  ring

noncomputable def quadLoad (α β m : ℝ) : ℝ :=
  ∑' k : ℕ, HaighRecursion.poissonWeight m k * (α * k + β * (k : ℝ) ^ 2)

noncomputable def quadBalanceU (α β m : ℝ) : ℝ :=
  ∑' k : ℕ, HaighRecursion.poissonWeight m k * ((k : ℝ) - m) * (α * k + β * (k : ℝ) ^ 2)

/-- Source: kimura_maruyama1966, pp. 1337–1351; crow_kimura1970, sec. 6.5. -/
theorem quadLoad_eq (α β m : ℝ) : quadLoad α β m = α * m + β * (m ^ 2 + m) := by
  have h1 := (hasSum_poissonWeight_mul_nat m).mul_left α
  have h2 := (hasSum_poissonWeight_mul_sq m).mul_left β
  have h : HasSum (fun k : ℕ => HaighRecursion.poissonWeight m k * (α * k + β * (k : ℝ) ^ 2))
      (α * m + β * (m ^ 2 + m)) :=
    (h1.add h2).congr_fun fun k => by ring
  exact h.tsum_eq

/-- Source: kimura_maruyama1966, pp. 1337–1351; crow_kimura1970, sec. 6.5. -/
theorem quadBalanceU_eq (α β m : ℝ) : quadBalanceU α β m = α * m + β * (2 * m ^ 2 + m) := by
  have h1 := (hasSum_poissonWeight_mul_sq m).mul_left α
  have h2 := (hasSum_poissonWeight_mul_nat m).mul_left (-(α * m))
  have h3 := (hasSum_poissonWeight_mul_cube m).mul_left β
  have h4 := (hasSum_poissonWeight_mul_sq m).mul_left (-(β * m))
  have h :
      HasSum (fun k : ℕ =>
        HaighRecursion.poissonWeight m k * ((k : ℝ) - m) * (α * k + β * (k : ℝ) ^ 2))
        ((α * (m ^ 2 + m) + -(α * m) * m) +
          (β * (m ^ 3 + 3 * m ^ 2 + m) + -(β * m) * (m ^ 2 + m))) :=
    ((h1.add h2).add (h3.add h4)).congr_fun fun k => by ring
  rw [quadBalanceU, h.tsum_eq]
  ring

/-- Source: kimura_maruyama1966, pp. 1337–1351; crow_kimura1970, sec. 6.5. -/
theorem kimura_maruyama_continuous_synergistic {α β m : ℝ} (hβ : 0 < β) (hm : 0 < m) :
    quadLoad α β m = quadBalanceU α β m - β * m ^ 2 ∧
      quadLoad α β m < quadBalanceU α β m := by
  rw [quadLoad_eq, quadBalanceU_eq]
  constructor
  · ring
  · nlinarith [sq_pos_of_pos hm]

/-- Source: kimura_maruyama1966, pp. 1337–1351; crow_kimura1970, sec. 6.5. -/
theorem kimura_maruyama_quadratic_ratio {β m : ℝ} (hβ : 0 < β) (hm : 0 < m) :
    quadLoad 0 β m / quadBalanceU 0 β m = (m + 1) / (2 * m + 1) := by
  rw [quadLoad_eq, quadBalanceU_eq]
  have hne : β * (2 * m ^ 2 + m) ≠ 0 := by positivity
  have hden : 2 * m + 1 ≠ 0 := by positivity
  field_simp
  ring

noncomputable def synFitness (α β : ℝ) (k : ℕ) : ℝ :=
  Real.exp (-(α * k + β * (k : ℝ) ^ 2))

noncomputable def synPartition (α β x : ℝ) : ℝ :=
  ∑' k : ℕ, x ^ k / (k ! : ℝ) * synFitness α β k

private noncomputable def synPartition' (α β x : ℝ) : ℝ :=
  ∑' k : ℕ, x ^ k / (k ! : ℝ) * synFitness α β (k + 1)

private noncomputable def synPartition'' (α β x : ℝ) : ℝ :=
  ∑' k : ℕ, x ^ k / (k ! : ℝ) * synFitness α β (k + 2)

noncomputable def synMeanFitness (α β m : ℝ) : ℝ :=
  ∑' k : ℕ, HaighRecursion.poissonWeight m k * synFitness α β k

noncomputable def synEquilU (α β m : ℝ) : ℝ :=
  m - (∑' k : ℕ, HaighRecursion.poissonWeight m k * synFitness α β k * k) /
    synMeanFitness α β m

private theorem synFitness_pos (α β : ℝ) (k : ℕ) : 0 < synFitness α β k :=
  Real.exp_pos _

private theorem synFitness_le_one {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (k : ℕ) :
    synFitness α β k ≤ 1 := by
  unfold synFitness
  rw [Real.exp_le_one_iff]
  have h1 : 0 ≤ α * k := mul_nonneg hα (Nat.cast_nonneg k)
  have h2 : 0 ≤ β * (k : ℝ) ^ 2 := mul_nonneg hβ (sq_nonneg _)
  linarith

private theorem synFitness_abs_le_one {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (k : ℕ) :
    |synFitness α β k| ≤ 1 := by
  rw [abs_of_pos (synFitness_pos α β k)]
  exact synFitness_le_one hα hβ k

private theorem summable_expSeries_weight {c : ℕ → ℝ} (hc : ∀ k, |c k| ≤ 1) (x : ℝ) :
    Summable fun k : ℕ => x ^ k / (k ! : ℝ) * c k := by
  have hdom : Summable fun k : ℕ => |x| ^ k / (k ! : ℝ) :=
    (NormedSpace.expSeries_div_hasSum_exp |x|).summable
  refine Summable.of_norm_bounded hdom fun k => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow,
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (k !))]
  exact mul_le_of_le_one_right (by positivity) (hc k)

private theorem hasDerivAt_expSeries_weight {c : ℕ → ℝ} (hc : ∀ k, |c k| ≤ 1) (x : ℝ) :
    HasDerivAt (fun z => ∑' k : ℕ, z ^ k / (k ! : ℝ) * c k)
      (∑' k : ℕ, x ^ k / (k ! : ℝ) * c (k + 1)) x := by
  set R : ℝ := |x| + 1
  have hR : 0 < R := by positivity
  let g : ℕ → ℝ → ℝ := fun k z => z ^ k / (k ! : ℝ) * c k
  let g' : ℕ → ℝ → ℝ := fun k z =>
    match k with
    | 0 => 0
    | n + 1 => z ^ n / (n ! : ℝ) * c (n + 1)
  let u : ℕ → ℝ := fun k =>
    match k with
    | 0 => 0
    | n + 1 => R ^ n / (n ! : ℝ)
  have hu : Summable u := by
    rw [← summable_nat_add_iff 1]
    exact (NormedSpace.expSeries_div_hasSum_exp R).summable
  have hg : ∀ k y, y ∈ Set.Ioo (-R) R → HasDerivAt (g k) (g' k y) y := by
    intro k y _
    cases k with
    | zero =>
      simpa only [g, g', pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul] using
        hasDerivAt_const y (c 0)
    | succ n =>
      have h1 : HasDerivAt (fun z : ℝ => z ^ (n + 1)) (((n : ℝ) + 1) * y ^ n) y := by
        simpa only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel] using
          hasDerivAt_pow (n + 1) y
      have h2 := (h1.div_const (((n + 1)! : ℝ))).mul_const (c (n + 1))
      convert h2 using 1
      simp only [g', Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
      field_simp
  have hg' : ∀ k y, y ∈ Set.Ioo (-R) R → ‖g' k y‖ ≤ u k := by
    intro k y hy
    cases k with
    | zero => simp [g', u]
    | succ n =>
      simp only [g', u, Real.norm_eq_abs, abs_mul, abs_div, abs_pow,
        abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (n !))]
      have hyR : |y| ≤ R := abs_le.mpr ⟨hy.1.le, hy.2.le⟩
      have h1 : |y| ^ n / (n ! : ℝ) * |c (n + 1)| ≤ |y| ^ n / (n ! : ℝ) :=
        mul_le_of_le_one_right (by positivity) (hc (n + 1))
      have h2 : |y| ^ n / (n ! : ℝ) ≤ R ^ n / (n ! : ℝ) :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg y) hyR n) (by positivity)
      exact h1.trans h2
  have hxmem : x ∈ Set.Ioo (-R) R := by
    refine ⟨?_, ?_⟩
    · linarith [neg_abs_le x]
    · linarith [le_abs_self x]
  have h0mem : (0 : ℝ) ∈ Set.Ioo (-R) R := ⟨by linarith, hR⟩
  have hder := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo hg hg' h0mem
    (summable_expSeries_weight hc 0) hxmem
  have hsum_eq : (∑' k : ℕ, g' k x) = ∑' n : ℕ, x ^ n / (n ! : ℝ) * c (n + 1) := by
    have hsg' : Summable fun k => g' k x :=
      Summable.of_norm_bounded hu fun k => hg' k x hxmem
    rw [hsg'.tsum_eq_zero_add]
    simp only [g', zero_add]
  simpa only [g, hsum_eq] using hder

private theorem synPartition_pos {α β x : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hx : 0 ≤ x) :
    0 < synPartition α β x := by
  have hs := summable_expSeries_weight (synFitness_abs_le_one hα hβ) x
  have hnn : ∀ k : ℕ, 0 ≤ x ^ k / (k ! : ℝ) * synFitness α β k := fun k =>
    mul_nonneg (div_nonneg (pow_nonneg hx k) (Nat.cast_nonneg _)) (synFitness_pos α β k).le
  have h0 : 0 < x ^ 0 / ((0 : ℕ)! : ℝ) * synFitness α β 0 := by
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul]
    exact synFitness_pos α β 0
  exact hs.tsum_pos hnn 0 h0

private theorem synPartition_zero (α β : ℝ) : synPartition α β 0 = 1 := by
  unfold synPartition
  rw [tsum_eq_single 0]
  · simp [synFitness]
  · intro k hk
    simp [zero_pow hk]

private theorem synMeanFitness_eq (α β m : ℝ) :
    synMeanFitness α β m = Real.exp (-m) * synPartition α β m := by
  unfold synMeanFitness synPartition
  rw [← tsum_mul_left]
  refine tsum_congr fun k => ?_
  simp only [HaighRecursion.poissonWeight]
  ring

private theorem mul_synPartition'_eq {α β x : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    x * synPartition' α β x =
      ∑' k : ℕ, x ^ k / (k ! : ℝ) * synFitness α β k * (k : ℝ) := by
  have hs1 : Summable fun k : ℕ => x ^ k / (k ! : ℝ) * synFitness α β (k + 1) :=
    summable_expSeries_weight (fun k => synFitness_abs_le_one hα hβ (k + 1)) x
  have hs2 : Summable fun k : ℕ => x ^ k / (k ! : ℝ) * synFitness α β k * (k : ℝ) := by
    rw [← summable_nat_add_iff 1]
    refine (hs1.mul_left x).congr fun k => ?_
    simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
    have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
    field_simp
  rw [hs2.tsum_eq_zero_add]
  simp only [Nat.cast_zero, mul_zero, zero_add]
  rw [synPartition', ← tsum_mul_left]
  refine tsum_congr fun k => ?_
  simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
  have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
  field_simp

private theorem mul_synPartition''_eq {α β x : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    x * synPartition'' α β x =
      ∑' k : ℕ, x ^ k / (k ! : ℝ) * synFitness α β (k + 1) * (k : ℝ) := by
  have hs1 : Summable fun k : ℕ => x ^ k / (k ! : ℝ) * synFitness α β (k + 2) :=
    summable_expSeries_weight (fun k => synFitness_abs_le_one hα hβ (k + 2)) x
  have hs2 : Summable fun k : ℕ => x ^ k / (k ! : ℝ) * synFitness α β (k + 1) * (k : ℝ) := by
    rw [← summable_nat_add_iff 1]
    refine (hs1.mul_left x).congr fun k => ?_
    simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
    have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
    field_simp
  rw [hs2.tsum_eq_zero_add]
  simp only [Nat.cast_zero, mul_zero, zero_add]
  rw [synPartition'', ← tsum_mul_left]
  refine tsum_congr fun k => ?_
  simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
  have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
  field_simp

private theorem synEquilU_eq {α β m : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    synEquilU α β m = m * (1 - synPartition' α β m / synPartition α β m) := by
  unfold synEquilU
  have hnum :
      (∑' k : ℕ, HaighRecursion.poissonWeight m k * synFitness α β k * k) =
      Real.exp (-m) * (m * synPartition' α β m) := by
    rw [mul_synPartition'_eq hα hβ, ← tsum_mul_left]
    refine tsum_congr fun k => ?_
    simp only [HaighRecursion.poissonWeight]
    ring
  rw [hnum, synMeanFitness_eq]
  have he : Real.exp (-m) ≠ 0 := Real.exp_ne_zero _
  rw [mul_div_mul_left _ _ he]
  ring

private theorem finset_chebyshev_anti {N : ℕ} (hN : 2 ≤ N) {a g : ℕ → ℝ}
    (ha : ∀ k, 0 < a k) (hg : StrictAnti g) :
    (∑ j ∈ range N, a j * (j : ℝ) * g j) * (∑ k ∈ range N, a k) -
      (∑ j ∈ range N, a j * (j : ℝ)) * (∑ k ∈ range N, a k * g k) ≤
      -(a 0 * a 1 * (g 0 - g 1)) := by
  have hdouble :
      2 * ((∑ j ∈ range N, a j * (j : ℝ) * g j) * (∑ k ∈ range N, a k) -
        (∑ j ∈ range N, a j * (j : ℝ)) * (∑ k ∈ range N, a k * g k)) =
      ∑ j ∈ range N, ∑ k ∈ range N, a j * a k * ((j : ℝ) - k) * (g j - g k) := by
    have hA :
        (∑ j ∈ range N, a j * (j : ℝ) * g j) * (∑ k ∈ range N, a k) =
        ∑ j ∈ range N, ∑ k ∈ range N, a j * a k * (j : ℝ) * g j := by
      rw [sum_mul]
      refine sum_congr rfl fun j _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun k _ => ?_
      ring
    have hA' :
        (∑ j ∈ range N, a j * (j : ℝ) * g j) * (∑ k ∈ range N, a k) =
        ∑ j ∈ range N, ∑ k ∈ range N, a j * a k * (k : ℝ) * g k := by
      rw [mul_comm, sum_mul]
      refine sum_congr rfl fun j _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun k _ => ?_
      ring
    have hB :
        (∑ j ∈ range N, a j * (j : ℝ)) * (∑ k ∈ range N, a k * g k) =
        ∑ j ∈ range N, ∑ k ∈ range N, a j * a k * (j : ℝ) * g k := by
      rw [sum_mul]
      refine sum_congr rfl fun j _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun k _ => ?_
      ring
    have hB' :
        (∑ j ∈ range N, a j * (j : ℝ)) * (∑ k ∈ range N, a k * g k) =
        ∑ j ∈ range N, ∑ k ∈ range N, a j * a k * (k : ℝ) * g j := by
      rw [mul_comm, sum_mul]
      refine sum_congr rfl fun j _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun k _ => ?_
      ring
    calc
      2 * ((∑ j ∈ range N, a j * (j : ℝ) * g j) * (∑ k ∈ range N, a k) -
            (∑ j ∈ range N, a j * (j : ℝ)) * (∑ k ∈ range N, a k * g k))
          = ((∑ j ∈ range N, ∑ k ∈ range N, a j * a k * (j : ℝ) * g j) +
              (∑ j ∈ range N, ∑ k ∈ range N, a j * a k * (k : ℝ) * g k)) -
            ((∑ j ∈ range N, ∑ k ∈ range N, a j * a k * (j : ℝ) * g k) +
              (∑ j ∈ range N, ∑ k ∈ range N, a j * a k * (k : ℝ) * g j)) := by
            rw [← hA, ← hA', ← hB, ← hB']
            ring
      _ = ∑ j ∈ range N, ∑ k ∈ range N, a j * a k * ((j : ℝ) - k) * (g j - g k) := by
            simp only [← sum_add_distrib, ← sum_sub_distrib]
            refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
            ring
  let f : ℕ × ℕ → ℝ := fun p => a p.1 * a p.2 * ((p.1 : ℝ) - p.2) * (g p.1 - g p.2)
  have hterm : ∀ p : ℕ × ℕ, f p ≤ 0 := by
    rintro ⟨j, k⟩
    simp only [f]
    have hap : 0 ≤ a j * a k := mul_nonneg (ha j).le (ha k).le
    rcases lt_trichotomy j k with hlt | rfl | hgt
    · have h1 : (j : ℝ) - k ≤ 0 := sub_nonpos.mpr (Nat.cast_le.mpr hlt.le)
      have h2 : 0 ≤ g j - g k := sub_nonneg.mpr (hg hlt).le
      exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hap h1) h2
    · simp
    · have h1 : 0 ≤ (j : ℝ) - k := sub_nonneg.mpr (Nat.cast_le.mpr hgt.le)
      have h2 : g j - g k ≤ 0 := sub_nonpos.mpr (hg hgt).le
      exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hap h1) h2
  have hsub : ({(0, 1), (1, 0)} : Finset (ℕ × ℕ)) ⊆ range N ×ˢ range N := by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl <;> simp only [mem_product, mem_range] <;> omega
  have hneg := Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => neg_nonneg.mpr (hterm p)
  rw [sum_pair (by decide : ((0 : ℕ), (1 : ℕ)) ≠ (1, 0)), sum_neg_distrib, sum_product] at hneg
  have hpair : -f (0, 1) + -f (1, 0) = 2 * (a 0 * a 1 * (g 0 - g 1)) := by
    simp only [f, Nat.cast_zero, Nat.cast_one]
    ring
  rw [hpair] at hneg
  change 2 * (a 0 * a 1 * (g 0 - g 1)) ≤
    -∑ j ∈ range N, ∑ k ∈ range N, a j * a k * ((j : ℝ) - k) * (g j - g k) at hneg
  linarith

private theorem synPartition_cov_neg {α β x : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (hx : 0 < x) :
    synPartition'' α β x * synPartition α β x - (synPartition' α β x) ^ 2 < 0 := by
  let a : ℕ → ℝ := fun k => x ^ k / (k ! : ℝ) * synFitness α β k
  let g : ℕ → ℝ := fun k => synFitness α β (k + 1) / synFitness α β k
  have ha_pos : ∀ k, 0 < a k := fun k =>
    mul_pos (div_pos (pow_pos hx k) (Nat.cast_pos.mpr (Nat.factorial_pos k)))
      (synFitness_pos α β k)
  have hg_eq : ∀ k, g k = Real.exp (-(α + β * (2 * (k : ℝ) + 1))) := by
    intro k
    simp only [g, synFitness, ← Real.exp_sub, Nat.cast_add, Nat.cast_one]
    congr 1
    ring
  have hg_anti : StrictAnti g := by
    intro j k hjk
    rw [hg_eq j, hg_eq k, Real.exp_lt_exp]
    have hjk' : (j : ℝ) < k := Nat.cast_lt.mpr hjk
    nlinarith
  have h1 : HasSum (fun k => a k) (synPartition α β x) :=
    (summable_expSeries_weight (synFitness_abs_le_one hα hβ.le) x).hasSum
  have h2 : HasSum (fun k => a k * g k) (synPartition' α β x) := by
    have hs := (summable_expSeries_weight
      (fun k => synFitness_abs_le_one hα hβ.le (k + 1)) x).hasSum
    refine hs.congr_fun fun k => ?_
    simp only [a, g]
    have hne : synFitness α β k ≠ 0 := (synFitness_pos α β k).ne'
    field_simp
  have h3 : HasSum (fun k => a k * (k : ℝ)) (x * synPartition' α β x) := by
    have hs : Summable fun k : ℕ => x ^ k / (k ! : ℝ) * synFitness α β k * (k : ℝ) := by
      rw [← summable_nat_add_iff 1]
      refine ((summable_expSeries_weight
        (fun k => synFitness_abs_le_one hα hβ.le (k + 1)) x).mul_left x).congr fun k => ?_
      simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
      have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
      field_simp
    rw [mul_synPartition'_eq hα hβ.le]
    exact hs.hasSum
  have h4 : HasSum (fun k => a k * (k : ℝ) * g k) (x * synPartition'' α β x) := by
    have hs : Summable fun k : ℕ => x ^ k / (k ! : ℝ) * synFitness α β (k + 1) * (k : ℝ) := by
      rw [← summable_nat_add_iff 1]
      refine ((summable_expSeries_weight
        (fun k => synFitness_abs_le_one hα hβ.le (k + 2)) x).mul_left x).congr fun k => ?_
      simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
      have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
      field_simp
    rw [mul_synPartition''_eq hα hβ.le]
    refine hs.hasSum.congr_fun fun k => ?_
    simp only [a, g]
    have hne : synFitness α β k ≠ 0 := (synFitness_pos α β k).ne'
    field_simp
  have htend :
      Tendsto (fun N : ℕ =>
        (∑ j ∈ range N, a j * (j : ℝ) * g j) * (∑ k ∈ range N, a k) -
          (∑ j ∈ range N, a j * (j : ℝ)) * (∑ k ∈ range N, a k * g k))
        atTop
        (𝓝 ((x * synPartition'' α β x) * synPartition α β x -
          (x * synPartition' α β x) * synPartition' α β x)) :=
    (h4.tendsto_sum_nat.mul h1.tendsto_sum_nat).sub (h3.tendsto_sum_nat.mul h2.tendsto_sum_nat)
  have hbound :
      (x * synPartition'' α β x) * synPartition α β x -
        (x * synPartition' α β x) * synPartition' α β x ≤ -(a 0 * a 1 * (g 0 - g 1)) := by
    refine le_of_tendsto htend ?_
    filter_upwards [eventually_ge_atTop 2] with N hN
    exact finset_chebyshev_anti hN ha_pos hg_anti
  have hneg : -(a 0 * a 1 * (g 0 - g 1)) < 0 := by
    have hg01 : 0 < g 0 - g 1 := sub_pos.mpr (hg_anti zero_lt_one)
    have hpos : 0 < a 0 * a 1 * (g 0 - g 1) := mul_pos (mul_pos (ha_pos 0) (ha_pos 1)) hg01
    linarith
  have hlt : x * (synPartition'' α β x * synPartition α β x - (synPartition' α β x) ^ 2) < 0 := by
    linarith
  nlinarith

/-- Source: kimura_maruyama1966; crow_kimura1970, sec. 6.5. -/
theorem kimura_maruyama_discrete_synergistic {α β m : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (hm : 0 < m) :
    geneticLoad 1 (synMeanFitness α β m) < 1 - Real.exp (-synEquilU α β m) := by
  let F : ℝ → ℝ := fun x => -x + Real.log (synPartition α β x)
  let F' : ℝ → ℝ := fun x => -1 + synPartition' α β x / synPartition α β x
  have hZ_der : ∀ x : ℝ, HasDerivAt (synPartition α β) (synPartition' α β x) x :=
    fun x => hasDerivAt_expSeries_weight (synFitness_abs_le_one hα hβ.le) x
  have hZ'_der : ∀ x : ℝ, HasDerivAt (synPartition' α β) (synPartition'' α β x) x :=
    fun x => hasDerivAt_expSeries_weight (fun k => synFitness_abs_le_one hα hβ.le (k + 1)) x
  have hF_der : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivAt F (F' x) x := by
    intro x hx
    have hZpos : 0 < synPartition α β x := synPartition_pos hα hβ.le hx
    have h1 : HasDerivAt (fun z : ℝ => -z) (-1) x := (hasDerivAt_id x).neg
    have h2 : HasDerivAt (fun z => Real.log (synPartition α β z))
        (synPartition' α β x / synPartition α β x) x :=
      (hZ_der x).log hZpos.ne'
    exact h1.add h2
  have hF_cont : ContinuousOn F (Set.Icc 0 m) :=
    fun x hx => (hF_der x hx.1).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope F F' hm hF_cont
    (fun x hx => hF_der x hx.1.le)
  have hF'_der : ∀ x ∈ Set.Ioi (0 : ℝ),
      HasDerivAt F'
        ((synPartition'' α β x * synPartition α β x - (synPartition' α β x) ^ 2) /
          (synPartition α β x) ^ 2) x := by
    intro x hx
    have hZpos : 0 < synPartition α β x := synPartition_pos hα hβ.le (Set.mem_Ioi.mp hx).le
    have hdiv := ((hZ'_der x).div (hZ_der x) hZpos.ne').const_add (-1 : ℝ)
    convert hdiv using 1
    ring
  have hF'_anti : StrictAntiOn F' (Set.Ioi 0) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioi 0) ?_ ?_
    · exact fun x hx => (hF'_der x hx).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ioi] at hx
      rw [(hF'_der x hx).deriv]
      exact div_neg_of_neg_of_pos (synPartition_cov_neg hα hβ hx)
        (sq_pos_of_pos (synPartition_pos hα hβ.le hx.le))
  have hF'_lt : F' m < F' c := hF'_anti hc.1 hm hc.2
  have hF0 : F 0 = 0 := by
    simp only [F, neg_zero, synPartition_zero, Real.log_one, add_zero]
  have hFm : F m = m * F' c := by
    rw [hF0, sub_zero, sub_zero] at hslope
    rw [hslope, mul_div_cancel₀ _ hm.ne']
  have hU_eq : -synEquilU α β m = m * F' m := by
    rw [synEquilU_eq hα hβ.le]
    simp only [F']
    ring
  have hlog_lt : -synEquilU α β m < F m := by
    rw [hU_eq, hFm]
    exact mul_lt_mul_of_pos_left hF'_lt hm
  have hexp : Real.exp (-synEquilU α β m) < synMeanFitness α β m := by
    have hZpos : 0 < synPartition α β m := synPartition_pos hα hβ.le hm.le
    calc
      Real.exp (-synEquilU α β m) < Real.exp (F m) := Real.exp_lt_exp.mpr hlog_lt
      _ = Real.exp (-m) * synPartition α β m := by
        simp only [F, Real.exp_add, Real.exp_log hZpos]
      _ = synMeanFitness α β m := (synMeanFitness_eq α β m).symm
  rw [geneticLoad_one]
  linarith

/-! ## Haldane's cost of natural selection -/

noncomputable def diploidSubLoad (h s p : ℝ) : ℝ :=
  geneticLoad 1 (meanFit 1 (1 - (1 - h) * s) (1 - s) p)

theorem diploidSubLoad_eq (h s p : ℝ) :
    diploidSubLoad h s p = s * (1 - p) * (1 + (1 - 2 * h) * p) := by
  simp only [diploidSubLoad, geneticLoad, div_one, meanFit]
  ring

noncomputable def haldaneDiploidCost (h p0 : ℝ) : ℝ :=
  -(1 / h) * Real.log p0 + ((1 - h) / h) * Real.log ((h + (1 - 2 * h) * p0) / (1 - h))

/-- Source: haldane1957_cost_selection, pp. 516–517; crow_kimura1970, sec. 6.7. -/
theorem haldane_diploid_substitution_cost {h s p0 : ℝ} {p : ℝ → ℝ}
    (hh0 : 0 < h) (hh1 : h < 1) (hs : 0 < s) (hp0 : 0 < p0) (hp1 : p0 < 1)
    (hinit : p 0 = p0)
    (hmem : ∀ t ∈ Set.Ici (0 : ℝ), p t ∈ Set.Ioo 0 1)
    (hode : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivAt p (s * p t * (1 - p t) * (h + (1 - 2 * h) * p t)) t)
    (hlim : Tendsto p atTop (𝓝 1)) :
    (∫ t in Set.Ioi (0 : ℝ), diploidSubLoad h s (p t)) = haldaneDiploidCost h p0 := by
  let G : ℝ → ℝ := fun t =>
    (1 / h) * Real.log (p t) - ((1 - h) / h) * Real.log (h + (1 - 2 * h) * p t)
  have hlin_pos : ∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 < h + (1 - 2 * h) * x := by
    intro x hx
    have hrew : h + (1 - 2 * h) * x = h * (1 - x) + (1 - h) * x := by ring
    rw [hrew]
    have h1 : 0 < h * (1 - x) := mul_pos hh0 (sub_pos.mpr hx.2)
    have h2 : 0 < (1 - h) * x := mul_pos (sub_pos.mpr hh1) hx.1
    linarith
  have hder : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt G (diploidSubLoad h s (p t)) t := by
    intro t ht
    have hpt := hmem t ht
    have hp_pos : 0 < p t := hpt.1
    have hlin : 0 < h + (1 - 2 * h) * p t := hlin_pos (p t) hpt
    have hd1 : HasDerivAt (fun x => (1 / h) * Real.log (p x))
        ((1 / h) * (s * p t * (1 - p t) * (h + (1 - 2 * h) * p t) / p t)) t :=
      ((hode t ht).log hp_pos.ne').const_mul (1 / h)
    have hd_lin : HasDerivAt (fun x => h + (1 - 2 * h) * p x)
        ((1 - 2 * h) * (s * p t * (1 - p t) * (h + (1 - 2 * h) * p t))) t :=
      ((hode t ht).const_mul (1 - 2 * h)).const_add h
    have hd2 : HasDerivAt (fun x => ((1 - h) / h) * Real.log (h + (1 - 2 * h) * p x))
        (((1 - h) / h) *
          ((1 - 2 * h) * (s * p t * (1 - p t) * (h + (1 - 2 * h) * p t)) /
            (h + (1 - 2 * h) * p t))) t :=
      (hd_lin.log hlin.ne').const_mul ((1 - h) / h)
    convert hd1.sub hd2 using 1
    rw [diploidSubLoad_eq]
    have hhne : h ≠ 0 := hh0.ne'
    have hpne : p t ≠ 0 := hp_pos.ne'
    have hlinne : h + (1 - 2 * h) * p t ≠ 0 := hlin.ne'
    generalize hD : h + (1 - 2 * h) * p t = D at hlinne ⊢
    field_simp
    rw [← hD]
    ring
  have hnn : ∀ t ∈ Set.Ioi (0 : ℝ), 0 ≤ diploidSubLoad h s (p t) := by
    intro t ht
    have hpt := hmem t (Set.mem_Ioi.mp ht).le
    rw [diploidSubLoad_eq]
    have hfac : 0 < 1 + (1 - 2 * h) * p t := by
      have : 1 + (1 - 2 * h) * p t = (1 - p t) + 2 * (1 - h) * p t := by ring
      rw [this]
      have h1 : 0 < 1 - p t := sub_pos.mpr hpt.2
      have h2 : 0 < 2 * (1 - h) * p t :=
        mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) (sub_pos.mpr hh1)) hpt.1
      linarith
    have : 0 ≤ 1 - p t := sub_nonneg.mpr hpt.2.le
    positivity
  have h1h : 0 < 1 - h := sub_pos.mpr hh1
  have hlimG : Tendsto G atTop (𝓝 (-((1 - h) / h) * Real.log (1 - h))) := by
    have hl1 : Tendsto (fun t => (1 / h) * Real.log (p t)) atTop (𝓝 0) := by
      have hlog := (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp hlim
      simpa only [Function.comp_def, Real.log_one, mul_zero] using hlog.const_mul (1 / h)
    have hlin_lim : Tendsto (fun t => h + (1 - 2 * h) * p t) atTop (𝓝 (1 - h)) := by
      have h0 := (hlim.const_mul (1 - 2 * h)).const_add h
      have heq : h + (1 - 2 * h) * (1 : ℝ) = 1 - h := by ring
      rwa [heq] at h0
    have hl2 :
        Tendsto (fun t => ((1 - h) / h) * Real.log (h + (1 - 2 * h) * p t)) atTop
          (𝓝 (((1 - h) / h) * Real.log (1 - h))) :=
      ((Real.continuousAt_log h1h.ne').tendsto.comp hlin_lim).const_mul ((1 - h) / h)
    simpa only [G, zero_sub, neg_mul] using hl1.sub hl2
  have hint := integral_Ioi_of_hasDerivAt_of_nonneg' hder hnn hlimG
  rw [hint]
  simp only [G, hinit, haldaneDiploidCost]
  have hlin0 : 0 < h + (1 - 2 * h) * p0 := hlin_pos p0 ⟨hp0, hp1⟩
  rw [Real.log_div hlin0.ne' h1h.ne']
  ring

/-- Source: haldane1957_cost_selection, p. 516; crow_kimura1970, sec. 6.7. -/
theorem haldane_diploid_cost_dominant {s p0 : ℝ} {p : ℝ → ℝ}
    (hs : 0 < s) (_hp0 : 0 < p0)
    (hinit : p 0 = p0)
    (hmem : ∀ t ∈ Set.Ici (0 : ℝ), p t ∈ Set.Ioo 0 1)
    (hode : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivAt p (s * p t * (1 - p t) ^ 2) t)
    (hlim : Tendsto p atTop (𝓝 1)) :
    (∫ t in Set.Ioi (0 : ℝ), diploidSubLoad 1 s (p t)) = -Real.log p0 := by
  have hder : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun x => Real.log (p x)) (diploidSubLoad 1 s (p t)) t := by
    intro t ht
    have hp_pos : 0 < p t := (hmem t ht).1
    convert (hode t ht).log hp_pos.ne' using 1
    rw [diploidSubLoad_eq]
    have hpne : p t ≠ 0 := hp_pos.ne'
    field_simp
    ring
  have hnn : ∀ t ∈ Set.Ioi (0 : ℝ), 0 ≤ diploidSubLoad 1 s (p t) := by
    intro t ht
    rw [diploidSubLoad_eq]
    have : 1 + (1 - 2 * (1 : ℝ)) * p t = 1 - p t := by ring
    rw [this]
    have h1 : 0 ≤ 1 - p t := sub_nonneg.mpr (hmem t (Set.mem_Ioi.mp ht).le).2.le
    positivity
  have hlimG : Tendsto (fun t => Real.log (p t)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.log_one] using
      (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp hlim
  have hint := integral_Ioi_of_hasDerivAt_of_nonneg' hder hnn hlimG
  rw [hint, hinit, zero_sub]

/-- Source: haldane1957_cost_selection, p. 516; crow_kimura1970, sec. 6.7. -/
theorem haldane_diploid_cost_recessive {s p0 : ℝ} {p : ℝ → ℝ}
    (hs : 0 < s) (_hp0 : 0 < p0)
    (hinit : p 0 = p0)
    (hmem : ∀ t ∈ Set.Ici (0 : ℝ), p t ∈ Set.Ioo 0 1)
    (hode : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivAt p (s * (p t) ^ 2 * (1 - p t)) t)
    (hlim : Tendsto p atTop (𝓝 1)) :
    (∫ t in Set.Ioi (0 : ℝ), diploidSubLoad 0 s (p t)) = 1 / p0 - 1 - Real.log p0 := by
  let G : ℝ → ℝ := fun t => Real.log (p t) - (p t)⁻¹
  have hder : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt G (diploidSubLoad 0 s (p t)) t := by
    intro t ht
    have hp_pos : 0 < p t := (hmem t ht).1
    have hd1 := (hode t ht).log hp_pos.ne'
    have hd2 := (hode t ht).inv hp_pos.ne'
    convert hd1.sub hd2 using 1
    rw [diploidSubLoad_eq]
    have hpne : p t ≠ 0 := hp_pos.ne'
    field_simp
    ring
  have hnn : ∀ t ∈ Set.Ioi (0 : ℝ), 0 ≤ diploidSubLoad 0 s (p t) := by
    intro t ht
    have hpt := hmem t (Set.mem_Ioi.mp ht).le
    rw [diploidSubLoad_eq]
    have h1 : 0 ≤ 1 - p t := sub_nonneg.mpr hpt.2.le
    have h2 : 0 ≤ 1 + (1 - 2 * (0 : ℝ)) * p t := by linarith [hpt.1]
    positivity
  have hlimG : Tendsto G atTop (𝓝 (-1)) := by
    have hl1 : Tendsto (fun t => Real.log (p t)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Real.log_one] using
        (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp hlim
    have hl2 : Tendsto (fun t => (p t)⁻¹) atTop (𝓝 1) := by
      simpa only [inv_one] using hlim.inv₀ (by norm_num : (1 : ℝ) ≠ 0)
    simpa only [G, zero_sub] using hl1.sub hl2
  have hint := integral_Ioi_of_hasDerivAt_of_nonneg' hder hnn hlimG
  rw [hint]
  simp only [G, hinit, one_div]
  ring

/-- Source: haldane1957_cost_selection, p. 516; crow_kimura1970, sec. 6.7. -/
theorem haldane_diploid_cost_additive (p0 : ℝ) :
    haldaneDiploidCost (1 / 2) p0 = -2 * Real.log p0 := by
  simp only [haldaneDiploidCost]
  norm_num

/-- Source: haldane1957_cost_selection, pp. 516–517. -/
theorem haldane_diploid_cost_pos {h p0 : ℝ} (hh0 : 0 < h) (hh1 : h < 1)
    (hp0 : 0 < p0) (hp1 : p0 < 1) : 0 < haldaneDiploidCost h p0 := by
  let g : ℝ → ℝ := fun x =>
    (1 / h) * Real.log x - ((1 - h) / h) * Real.log (h + (1 - 2 * h) * x)
  have hlin : ∀ x ∈ Set.Icc p0 1, 0 < h + (1 - 2 * h) * x := by
    intro x hx
    have hrew : h + (1 - 2 * h) * x = h * (1 - x) + (1 - h) * x := by ring
    rw [hrew]
    have h1 : 0 ≤ h * (1 - x) := mul_nonneg hh0.le (sub_nonneg.mpr hx.2)
    have h2 : 0 < (1 - h) * x := mul_pos (sub_pos.mpr hh1) (lt_of_lt_of_le hp0 hx.1)
    linarith
  have hder : ∀ x ∈ Set.Icc p0 1,
      HasDerivAt g ((1 + (1 - 2 * h) * x) / (x * (h + (1 - 2 * h) * x))) x := by
    intro x hx
    have hx_pos : 0 < x := lt_of_lt_of_le hp0 hx.1
    have hl_pos : 0 < h + (1 - 2 * h) * x := hlin x hx
    have hd1 : HasDerivAt (fun z => (1 / h) * Real.log z) ((1 / h) * x⁻¹) x :=
      (Real.hasDerivAt_log hx_pos.ne').const_mul (1 / h)
    have hd_lin : HasDerivAt (fun z => h + (1 - 2 * h) * z) (1 - 2 * h) x := by
      simpa only [id_eq, mul_one] using ((hasDerivAt_id x).const_mul (1 - 2 * h)).const_add h
    have hd2 := (hd_lin.log hl_pos.ne').const_mul ((1 - h) / h)
    convert hd1.sub hd2 using 1
    have hhne : h ≠ 0 := hh0.ne'
    have hxne : x ≠ 0 := hx_pos.ne'
    have hlne : h + (1 - 2 * h) * x ≠ 0 := hl_pos.ne'
    field_simp
    ring
  have hmono : StrictMonoOn g (Set.Icc p0 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc p0 1) ?_ ?_
    · exact fun x hx => (hder x hx).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hxc : x ∈ Set.Icc p0 1 := ⟨hx.1.le, hx.2.le⟩
      rw [(hder x hxc).deriv]
      have hx_pos : 0 < x := lt_trans hp0 hx.1
      have hl_pos : 0 < h + (1 - 2 * h) * x := hlin x hxc
      have hnum : 0 < 1 + (1 - 2 * h) * x := by
        have : 1 + (1 - 2 * h) * x = (1 - x) + 2 * (1 - h) * x := by ring
        rw [this]
        have h1 : 0 < 1 - x := sub_pos.mpr hx.2
        have h2 : 0 < 2 * (1 - h) * x :=
          mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) (sub_pos.mpr hh1)) hx_pos
        linarith
      exact div_pos hnum (mul_pos hx_pos hl_pos)
  have hlt : g p0 < g 1 := hmono ⟨le_rfl, hp1.le⟩ ⟨hp1.le, le_rfl⟩ hp1
  have h1h : 0 < 1 - h := sub_pos.mpr hh1
  have hlin0 : 0 < h + (1 - 2 * h) * p0 := hlin p0 ⟨le_rfl, hp1.le⟩
  have hdiff : g 1 - g p0 = haldaneDiploidCost h p0 := by
    simp only [g, Real.log_one, mul_zero, zero_sub, haldaneDiploidCost]
    have heq : h + (1 - 2 * h) * (1 : ℝ) = 1 - h := by ring
    rw [heq, Real.log_div hlin0.ne' h1h.ne']
    ring
  linarith

/-- Source: haldane1957_cost_selection, pp. 517–520; crow_kimura1970, sec. 6.7. -/
theorem haldane_speed_limit {K C Lmax : ℝ} (hC : 0 < C) (h : K * C ≤ Lmax) :
    K ≤ Lmax / C :=
  (le_div_iff₀ hC).mpr h

end Rhone.Dynamics.GeneticLoadTheory
