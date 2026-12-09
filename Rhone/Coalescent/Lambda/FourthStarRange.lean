/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.LambdaRates

/-! # Sharp fourth-star bounds from the third-star rate -/

@[expose] public section

namespace Rhone.Coalescent

open MeasureTheory Set

theorem lambdaFourthStar_bounds {Λ : Measure ℝ} (hmass : Λ (Icc 0 1) = 1) :
    lambdaRate Λ 3 3 ^ 2 ≤ lambdaRate Λ 4 4 ∧
      lambdaRate Λ 4 4 ≤ lambdaRate Λ 3 3 := by
  have hfin : Λ (Icc 0 1) ≠ ⊤ := by simp [hmass]
  let d := lambdaRate Λ 3 3
  have hd : (∫ x in Icc (0 : ℝ) 1, x ∂Λ) = d := by
    simp [d, lambdaRate]
  have hs : (∫ x in Icc (0 : ℝ) 1, x ^ 2 ∂Λ) = lambdaRate Λ 4 4 := by
    simp [lambdaRate]
  have hlin : IntegrableOn (fun x : ℝ => x) (Icc 0 1) Λ := by
    simpa using integrableOn_lambdaIntegrand hfin 1 0
  have hsq : IntegrableOn (fun x : ℝ => x ^ 2) (Icc 0 1) Λ := by
    simpa using integrableOn_lambdaIntegrand hfin 2 0
  have hc : IntegrableOn (fun _ : ℝ => d ^ 2) (Icc 0 1) Λ :=
    integrableOn_const hfin
  have h2d := hlin.const_mul (2 * d)
  have h := setIntegral_mono_on (h2d.sub hc) hsq measurableSet_Icc
    (fun x _ => show 2 * d * x - d ^ 2 ≤ x ^ 2 by nlinarith [sq_nonneg (x - d)])
  change (∫ x in Icc (0 : ℝ) 1, 2 * d * x - d ^ 2 ∂Λ) ≤
    (∫ x in Icc (0 : ℝ) 1, x ^ 2 ∂Λ) at h
  rw [integral_sub h2d hc, integral_const_mul, setIntegral_const, hs, hd] at h
  have hreal : Λ.real (Icc 0 1) = 1 := by simp [Measure.real, hmass]
  simp only [smul_eq_mul, hreal, one_mul] at h
  constructor
  · change d ^ 2 ≤ lambdaRate Λ 4 4
    nlinarith
  · have hcons := lambdaRate_consistency hfin (b := 3) (k := 3) (by decide) (by decide)
    linarith [lambdaRate_nonneg (Λ := Λ) 4 3]

theorem lambdaFourthStar_lower_endpoint {d : ℝ} (hd : d ∈ Icc 0 1) :
    (Measure.dirac d) (Icc 0 1) = 1 ∧
      lambdaRate (Measure.dirac d) 3 3 = d ∧
      lambdaRate (Measure.dirac d) 4 4 = d ^ 2 := by
  constructor
  · simp [Measure.dirac_apply' _ measurableSet_Icc, hd]
  · constructor <;> rw [lambdaRate, setIntegral_dirac] <;> simp [hd]

theorem lambdaFourthStar_upper_endpoint {d : ℝ} (hd : d ∈ Icc 0 1) :
    let Λ : Measure ℝ :=
      ENNReal.ofReal (1 - d) • Measure.dirac 0 + ENNReal.ofReal d • Measure.dirac 1
    Λ (Icc 0 1) = 1 ∧ lambdaRate Λ 3 3 = d ∧ lambdaRate Λ 4 4 = d := by
  let c₀ := ENNReal.ofReal (1 - d)
  let c₁ := ENNReal.ofReal d
  let μ₀ : Measure ℝ := c₀ • Measure.dirac 0
  let μ₁ : Measure ℝ := c₁ • Measure.dirac 1
  change (μ₀ + μ₁) (Icc 0 1) = 1 ∧
    lambdaRate (μ₀ + μ₁) 3 3 = d ∧ lambdaRate (μ₀ + μ₁) 4 4 = d
  have hd₀ : 0 ≤ d := hd.1
  have hd₁ : 0 ≤ 1 - d := sub_nonneg.mpr hd.2
  have h0 : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  have hm0 : μ₀ (Icc 0 1) = c₀ := by
    simp [μ₀, Measure.smul_apply, Measure.dirac_apply' _ measurableSet_Icc, h0]
  have hm1 : μ₁ (Icc 0 1) = c₁ := by
    simp [μ₁, Measure.smul_apply, Measure.dirac_apply' _ measurableSet_Icc, h1]
  have hfin0 : μ₀ (Icc 0 1) ≠ ⊤ := by simp [hm0, c₀]
  have hfin1 : μ₁ (Icc 0 1) ≠ ⊤ := by simp [hm1, c₁]
  have hintegral (m : ℕ) (hm : m ≠ 0) :
      (∫ x in Icc (0 : ℝ) 1, x ^ m ∂(μ₀ + μ₁)) = d := by
    have hi₀ : IntegrableOn (fun x : ℝ => x ^ m) (Icc 0 1) μ₀ := by
      simpa using integrableOn_lambdaIntegrand hfin0 m 0
    have hi₁ : IntegrableOn (fun x : ℝ => x ^ m) (Icc 0 1) μ₁ := by
      simpa using integrableOn_lambdaIntegrand hfin1 m 0
    rw [Measure.restrict_add, integral_add_measure hi₀ hi₁]
    simp only [μ₀, μ₁, Measure.restrict_smul, integral_smul_measure]
    rw [setIntegral_dirac, setIntegral_dirac]
    simp [h0, h1, hm, c₁, ENNReal.toReal_ofReal hd₀]
  refine ⟨?_, ?_, ?_⟩
  · rw [Measure.add_apply, hm0, hm1]
    change ENNReal.ofReal (1 - d) + ENNReal.ofReal d = 1
    rw [← ENNReal.ofReal_add hd₁ hd₀, sub_add_cancel, ENNReal.ofReal_one]
  · simpa [lambdaRate] using hintegral 1 (by decide)
  · simpa [lambdaRate] using hintegral 2 (by decide)

private theorem lambdaRate_convex_mix {μ ν : Measure ℝ} {t : ℝ}
    (hμ : μ (Icc 0 1) = 1) (hν : ν (Icc 0 1) = 1) (ht : t ∈ Icc 0 1)
    (b k : ℕ) :
    lambdaRate (ENNReal.ofReal (1 - t) • μ + ENNReal.ofReal t • ν) b k =
      (1 - t) * lambdaRate μ b k + t * lambdaRate ν b k := by
  have hiμ := integrableOn_lambdaIntegrand (Λ := μ) (by simp [hμ]) (k - 2) (b - k)
  have hiν := integrableOn_lambdaIntegrand (Λ := ν) (by simp [hν]) (k - 2) (b - k)
  unfold lambdaRate
  rw [Measure.restrict_add, Measure.restrict_smul, Measure.restrict_smul,
    integral_add_measure (hiμ.smul_measure ENNReal.ofReal_ne_top)
      (hiν.smul_measure ENNReal.ofReal_ne_top)]
  simp [ENNReal.toReal_ofReal ht.1, ENNReal.toReal_ofReal (sub_nonneg.mpr ht.2)]

theorem lambdaFourthStar_range_iff {d q : ℝ} (hd : d ∈ Icc 0 1) :
    (∃ Λ : Measure ℝ, Λ (Icc 0 1) = 1 ∧ lambdaRate Λ 3 3 = d ∧
      lambdaRate Λ 4 4 = q) ↔ q ∈ Icc (d ^ 2) d := by
  constructor
  · rintro ⟨Λ, hmass, hthird, hfourth⟩
    simpa [hthird, hfourth] using lambdaFourthStar_bounds hmass
  · intro hq
    let μ : Measure ℝ := Measure.dirac d
    let ν : Measure ℝ := ENNReal.ofReal (1 - d) • Measure.dirac 0 +
      ENNReal.ofReal d • Measure.dirac 1
    obtain ⟨hmμ, h3μ, h4μ⟩ := lambdaFourthStar_lower_endpoint hd
    obtain ⟨hmν, h3ν, h4ν⟩ := lambdaFourthStar_upper_endpoint hd
    by_cases hdeg : d ^ 2 = d
    · have heq : d ^ 2 = q := le_antisymm hq.1 (hq.2.trans_eq hdeg.symm)
      exact ⟨μ, hmμ, h3μ, h4μ.trans heq⟩
    · have hgap : 0 < d - d ^ 2 := by
        have hle : d ^ 2 ≤ d := hq.1.trans hq.2
        exact sub_pos.mpr (lt_of_le_of_ne hle hdeg)
      let t := (q - d ^ 2) / (d - d ^ 2)
      have ht : t ∈ Icc 0 1 :=
        ⟨div_nonneg (sub_nonneg.mpr hq.1) hgap.le,
          (div_le_one hgap).2 (sub_le_sub_right hq.2 _)⟩
      have htmul : t * (d - d ^ 2) = q - d ^ 2 :=
        div_mul_cancel₀ _ hgap.ne'
      refine ⟨ENNReal.ofReal (1 - t) • μ + ENNReal.ofReal t • ν, ?_, ?_, ?_⟩
      · rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply]
        change ENNReal.ofReal (1 - t) * μ (Icc 0 1) +
          ENNReal.ofReal t * ν (Icc 0 1) = 1
        rw [show μ (Icc 0 1) = 1 from hmμ, show ν (Icc 0 1) = 1 from hmν,
          mul_one, mul_one, ← ENNReal.ofReal_add (sub_nonneg.mpr ht.2) ht.1,
          sub_add_cancel, ENNReal.ofReal_one]
      · rw [lambdaRate_convex_mix hmμ hmν ht, show lambdaRate μ 3 3 = d from h3μ,
          show lambdaRate ν 3 3 = d from h3ν]
        ring
      · rw [lambdaRate_convex_mix hmμ hmν ht, show lambdaRate μ 4 4 = d ^ 2 from h4μ,
          show lambdaRate ν 4 4 = d from h4ν]
        linarith only [htmul]

end Rhone.Coalescent
