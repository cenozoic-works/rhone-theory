module

public import Rhone.MarkovChain.HouseOfCards.EffectiveSpectrum
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! # Two-age diploid ancestral phase kernel with both ages breeding -/

@[expose] public section

open Filter
open scoped Topology

namespace Rhone.MarkovChain.DiploidConnectedTwoAge

def kernel (r q : ℝ) (i j : Fin 3) : ℝ :=
  match i.val, j.val with
  | 0, 0 => (1-r)^2 * (1-q)
  | 0, 1 => 2*(1-r)*r
  | 0, 2 => r^2*(1-q)
  | 1, 0 => (1-r)*(1-q)
  | 1, 1 => r
  | 2, 0 => 1
  | _, _ => 0

noncomputable def phaseWeight (r : ℝ) : Fin 3 → ℝ
  | 0 => 1/(1+r)^2
  | 1 => 2*r/(1+r)^2
  | 2 => r^2/(1+r)^2

theorem phase_weight_sum {r : ℝ} (hr : 0 ≤ r) :
    ∑ i, phaseWeight r i = 1 := by
  rw [Fin.sum_univ_three]
  simp only [phaseWeight]
  field_simp
  ring

theorem phase_weight_invariant {r : ℝ} (j : Fin 3) :
    ∑ i, phaseWeight r i * kernel r 0 i j = phaseWeight r j := by
  rw [Fin.sum_univ_three]
  fin_cases j <;> simp [phaseWeight, kernel] <;> ring

theorem killed_flux {r : ℝ} (hr : 0 ≤ r) (q : ℝ) :
    ∑ i, phaseWeight r i * (1 - ∑ j, kernel r q i j) = q/(1+r)^2 := by
  rw [Fin.sum_univ_three]
  simp only [Fin.sum_univ_three, phaseWeight, kernel, Fin.val_zero, Fin.val_one, Fin.val_two]
  field_simp
  ring

def characteristic (r q z : ℝ) : ℝ :=
  z * (z-r) * (z-(1-r)^2 * (1-q)) -
    2 * (1-r)^2 * r*(1-q)*z - r^2*(1-q)*(z-r)

theorem characteristic_unperturbed (r z : ℝ) :
    characteristic r 0 z = (z+r)*(z-r^2)*(z-1) := by
  unfold characteristic
  ring

theorem characteristic_at_one (r q : ℝ) :
    characteristic r q 1 = q*(1-r) := by
  unfold characteristic
  ring

def perturbation (r z : ℝ) : ℝ :=
  z*(z-r)*(1-r)^2 + 2*(1-r)^2*r*z + r^2*(z-r)

theorem root_rate_identity (r q z : ℝ) (hz : characteristic r q z = 0) :
    (1-z)*(z+r)*(z-r^2) = q*perturbation r z := by
  unfold characteristic at hz
  unfold perturbation
  linear_combination -hz

theorem perturbation_at_one (r : ℝ) :
    perturbation r 1 = 1-r := by unfold perturbation; ring

theorem annual_rate_limit {r : ℝ} (hr : 0 < r) (hr' : r < 1)
    {q z : ℕ → ℝ} (hz : Tendsto z atTop (𝓝 1))
    (hq : ∀ᶠ n in atTop, q n ≠ 0)
    (hroot : ∀ᶠ n in atTop, characteristic r (q n) (z n) = 0) :
    Tendsto (fun n => (1-z n)/q n) atTop (𝓝 (1/(1+r)^2)) := by
  let numerator := perturbation r
  let denominator := fun x : ℝ => (x+r)*(x-r^2)
  have hcN : Continuous numerator := by unfold numerator perturbation; fun_prop
  have hcD : Continuous denominator := by unfold denominator; fun_prop
  have hn := (hcN.tendsto 1).comp hz
  have hd := (hcD.tendsto 1).comp hz
  have hd0 : denominator 1 ≠ 0 := by
    unfold denominator
    apply mul_ne_zero (by positivity)
    exact ne_of_gt (by nlinarith)
  have ht := hn.div hd hd0
  have he : numerator 1 / denominator 1 = 1/(1+r)^2 := by
    unfold numerator denominator
    rw [perturbation_at_one]
    apply (div_eq_div_iff hd0 (by positivity)).2
    ring
  rw [he] at ht
  refine ht.congr' ?_
  filter_upwards [hq, hroot, hd.eventually_ne hd0] with n hnq hnr hnd
  apply (div_eq_div_iff hnd hnq).2
  change perturbation r (z n) * q n = (1-z n)*((z n+r)*(z n-r^2))
  linear_combination -(root_rate_identity r (q n) (z n) hnr)

noncomputable def candidateVector (r q z : ℝ) (i : Fin 3) : ℝ :=
  match i.val with
  | 0 => 1
  | 1 => (1-r)*(1-q)/(z-r)
  | 2 => 1/z
  | _ => 0

theorem kernel_nonneg {r q : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hq' : q ≤ 1) (i j : Fin 3) : 0 ≤ kernel r q i j := by
  have hp := sub_nonneg.mpr hr'
  have hq := sub_nonneg.mpr hq'
  fin_cases i <;> fin_cases j <;> simp [kernel] <;> positivity

theorem kernel_row_le_one {r q : ℝ} (hr' : r ≤ 1)
    (hq : 0 ≤ q) (i : Fin 3) : ∑ j, kernel r q i j ≤ 1 := by
  have hnew : 0 ≤ q * ((1-r)^2 + r^2) := by positivity
  have hmix : 0 ≤ q * (1-r) := mul_nonneg hq (sub_nonneg.mpr hr')
  rw [Fin.sum_univ_three]
  fin_cases i <;> simp [kernel] <;> nlinarith

theorem perron_of_characteristic {r q z : ℝ} (hr : 0 < r) (hr' : r < 1)
    (hq' : q < 1) (hz : r < z) (hc : characteristic r q z = 0) :
    EffectiveSpectrum.IsPerronRoot (kernel r q) z := by
  have hz0 := hr.trans hz
  have hzr := sub_pos.mpr hz
  have hp := sub_pos.mpr hr'
  have hq := sub_pos.mpr hq'
  apply EffectiveSpectrum.isPerronRoot_of_pos_eigenvector _ (kernel_nonneg hr.le hr'.le hq'.le)
    (candidateVector r q z)
  · intro j
    fin_cases j <;> simp [candidateVector] <;> positivity
  · ext i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul]
    fin_cases i
    · simp [kernel, candidateVector]
      unfold characteristic at hc
      field_simp [hz0.ne', hzr.ne']
      linear_combination -hc
    · simp [kernel, candidateVector]
      field_simp [hzr.ne']
      ring
    · simp [kernel, candidateVector]
      field_simp [hz0.ne']

theorem exists_perron {r q : ℝ} (hr : 0 < r) (hr' : r < 1) (hq : 0 < q) (hq' : q < 1) :
    ∃ z ∈ Set.Ioo r 1, characteristic r q z = 0 ∧ EffectiveSpectrum.IsPerronRoot (kernel r q) z := by
  have hc : Continuous (characteristic r q) := by unfold characteristic; fun_prop
  have hL : characteristic r q r < 0 := by
    have h : 0 < 2 * (1-r)^2 * r * (1-q) * r := by
      have := sub_pos.mpr hr'
      have := sub_pos.mpr hq'
      positivity
    unfold characteristic
    simp only [sub_self, mul_zero, zero_mul, zero_sub, sub_zero]
    exact neg_neg_of_pos h
  have hR : 0 < characteristic r q 1 := by
    rw [characteristic_at_one]
    exact mul_pos hq (sub_pos.mpr hr')
  obtain ⟨z, ⟨hzl, hzu⟩, hz⟩ := intermediate_value_Icc hr'.le hc.continuousOn ⟨hL.le, hR.le⟩
  have hzl' : r < z := lt_of_le_of_ne hzl (by
    intro he
    rw [← he] at hz
    rw [hz] at hL
    exact lt_irrefl _ hL)
  have hzu' : z < 1 := lt_of_le_of_ne hzu (by
    intro he
    rw [← he, hz] at hR
    exact lt_irrefl _ hR)
  exact ⟨z, ⟨hzl', hzu'⟩, hz, perron_of_characteristic hr hr' hq' hzl' hz⟩

theorem perron_lower {r q z : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hq : 0 ≤ q) (hq' : q ≤ 1) (hz : EffectiveSpectrum.IsPerronRoot (kernel r q) z) :
    1-q ≤ z := by
  obtain ⟨v, hv, he⟩ := hz.1
  obtain ⟨i, hi⟩ := Finite.exists_min v
  have hrow (i : Fin 3) : 1-q ≤ ∑ j, kernel r q i j := by
    rw [Fin.sum_univ_three]
    have h1 : 0 ≤ 2*r*(1-r)*q := by positivity
    have h2 : 0 ≤ r*q := mul_nonneg hr hq
    fin_cases i <;> simp [kernel] <;> nlinarith
  have hle : (∑ j, kernel r q i j * v i) ≤ ∑ j, kernel r q i j * v j :=
    Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hi j) (kernel_nonneg hr hr' hq' i j)
  have heq := congrFun he i
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at heq
  rw [← Finset.sum_mul, heq] at hle
  exact le_of_mul_le_mul_right
    ((mul_le_mul_of_nonneg_right (hrow i) (hv i).le).trans hle) (hv i)

theorem connected_annual_asymptotic {r : ℝ} (hr : 0 < r) (hr' : r < 1)
    {q : ℕ → ℝ} (hlim : Tendsto q atTop (𝓝 0))
    (hq : ∀ n, 0 < q n) (hq' : ∀ n, q n < 1) :
    ∃ z : ℕ → ℝ, (∀ n, z n ∈ Set.Ioo r 1 ∧ EffectiveSpectrum.IsPerronRoot (kernel r (q n)) (z n)) ∧
      Tendsto (fun n => (1-z n)/q n) atTop (𝓝 (1/(1+r)^2)) := by
  choose z hz hc hP using fun n => exists_perron hr hr' (hq n) (hq' n)
  refine ⟨z, fun n => ⟨hz n, hP n⟩, ?_⟩
  have hlow : ∀ n, 1-q n ≤ z n := fun n => perron_lower hr.le hr'.le (hq n).le (hq' n).le (hP n)
  have hconv : Tendsto z atTop (𝓝 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le
      (by simpa using hlim.const_sub (1 : ℝ)) tendsto_const_nhds hlow (fun n => (hz n).2.le)
  exact annual_rate_limit hr hr' hconv
    (Eventually.of_forall fun n => (hq n).ne') (Eventually.of_forall hc)

theorem generation_rate_limit {r : ℝ} (hr : 0 < r) {q z : ℕ → ℝ}
    (hz : Tendsto z atTop (𝓝 1)) (hz1 : ∀ n, z n ≠ 1)
    (hannual : Tendsto (fun n => (1-z n)/q n) atTop (𝓝 (1/(1+r)^2))) :
    Tendsto (fun n => (1-(z n)^(1+r))/q n) atTop (𝓝 (1/(1+r))) := by
  have hd : HasDerivAt (fun x : ℝ => x ^ (1+r)) (1+r) 1 := by
    simpa using Real.hasDerivAt_rpow_const (x := 1) (p := 1+r) (Or.inl one_ne_zero)
  have hz' : Tendsto z atTop (𝓝[≠] (1 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hz, Eventually.of_forall hz1⟩
  have hh := (hasDerivAt_iff_tendsto_slope.mp hd).comp hz'
  have he : (1+r) * (1/(1+r)^2) = 1/(1+r) := by
    field_simp
  have hprod := hh.mul hannual
  rw [he] at hprod
  apply hprod.congr'
  apply Eventually.of_forall
  intro n
  change slope (fun x : ℝ => x ^ (1+r)) 1 (z n) * ((1-z n)/q n) = _
  rw [slope_fun_def_field, Real.one_rpow]
  have hne : z n - 1 ≠ 0 := sub_ne_zero.mpr (hz1 n)
  by_cases hqn : q n = 0
  · simp [hqn]
  · field_simp
    ring

theorem connected_generation_effective_limit {r : ℝ} (hr : 0 < r) (hr' : r < 1)
    {q : ℕ → ℝ} (hlim : Tendsto q atTop (𝓝 0))
    (hq : ∀ n, 0 < q n) (hq' : ∀ n, q n < 1) :
    ∃ z : ℕ → ℝ, (∀ n, z n ∈ Set.Ioo r 1 ∧
      EffectiveSpectrum.IsPerronRoot (kernel r (q n)) (z n)) ∧
      Tendsto (fun n => (2*q n) * EffectiveSize.eigenvalueEffective ((z n)^(1+r)))
        atTop (𝓝 (1+r)) := by
  obtain ⟨z,hz,ha⟩ := connected_annual_asymptotic hr hr' hlim hq hq'
  refine ⟨z,hz,?_⟩
  have hlo : ∀ n, 1-q n ≤ z n := fun n =>
    perron_lower hr.le hr'.le (hq n).le (hq' n).le (hz n).2
  have hconv : Tendsto z atTop (𝓝 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le
      (by simpa using hlim.const_sub (1 : ℝ)) tendsto_const_nhds hlo (fun n => (hz n).1.2.le)
  have hgen := generation_rate_limit hr hconv (fun n => (hz n).1.2.ne) ha
  have h := hgen.inv₀ (by positivity : 1/(1+r) ≠ 0)
  rw [one_div, inv_inv] at h
  apply h.congr'
  apply Eventually.of_forall
  intro n
  unfold EffectiveSize.eigenvalueEffective EffectiveSize.coalescenceEffective
  dsimp only
  rw [inv_div]
  by_cases he : 1 - (z n)^(1+r) = 0
  · simp [he]
  · field_simp

end Rhone.MarkovChain.DiploidConnectedTwoAge
