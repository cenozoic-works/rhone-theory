/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Rhone.Statistics.InfinitesimalPedigreeLinkageBlockLimit
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
/-! # A macroscopic block separates the linked trait limit from the unlinked Gaussian -/
@[expose] public section
open MeasureTheory ProbabilityTheory Rhone.Combinatorics Filter Topology
open scoped ENNReal

namespace Rhone.Statistics

variable {n : ℕ} {ι : Type*} [Fintype ι]

private noncomputable def parentContrastCoeffs (i a : Fin n) (k : Fin n) : ℝ :=
  (if k = i then 1 else 0) - (if k = a then 1 else 0)

private theorem parentContrastCoeffs_projection (i a : Fin n) (z : Fin n → ℝ) :
    (∑ k, parentContrastCoeffs i a k * z k) = z i - z a := by
  classical
  simp [parentContrastCoeffs, sub_mul, Finset.sum_sub_distrib, ite_mul]

private theorem parentContrast_oneBlockVariance (P : Pedigree n) (v : ℝ) (c : Fin n → Bool)
    {a b i : Fin n} (hab : a ≠ b) (ha : P.parents a = none) (hb : P.parents b = none)
    (hi : P.parents i = some (a, b)) :
    oneBlockProbeVariance P v (parentContrastCoeffs i a) c =
      if c i = true then 0 else 2 * v := by
  classical
  have hg : geneFounder P c i = if c i then a else b := by
    rw [geneFounder, hi]
    split_ifs
    · exact geneFounder_of_founder P c ha
    · exact geneFounder_of_founder P c hb
  have hh (j : Fin n) : blockFounderWeight P c (parentContrastCoeffs i a) j =
      (if geneFounder P c i = j then 1 else 0) - (if a = j then 1 else 0) := by
    unfold blockFounderWeight parentContrastCoeffs
    have ht (k : Fin n) :
        (if geneFounder P c k = j then
          (if k = i then (1 : ℝ) else 0) - (if k = a then 1 else 0) else 0) =
        ((if k = i then 1 else 0) * (if geneFounder P c k = j then 1 else 0)) -
          (if k = a then 1 else 0) * (if geneFounder P c k = j then 1 else 0) := by
      split_ifs <;> norm_num
    simp only [ht, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, geneFounder_of_founder P c ha]
  simp only [oneBlockProbeVariance, hh, hg]
  by_cases hci : c i = true
  · simp [hci]
  · simp only [hci, Bool.false_eq_true, ite_false]
    have hs (j : Fin n) : ((if b = j then (1 : ℝ) else 0) -
        (if a = j then 1 else 0))^2 = (if b = j then 1 else 0) + (if a = j then 1 else 0) := by
      by_cases hbj : b = j
      · have haj : a ≠ j := by simpa [← hbj] using hab
        simp [hbj, haj]
      · by_cases haj : a = j <;> simp [hbj, haj]
    simp [hs, Finset.sum_add_distrib]
    ring

private theorem blockCoin_integral_bool (i : Fin n) (f : Bool → ℝ) :
    (∫ c, f (c i) ∂(blockCoinLaw n)) = (f true + f false) / 2 := by
  change (∫ c, f (c i) ∂(Measure.pi fun _ : Fin n => (PMF.uniformOfFintype Bool).toMeasure)) = _
  rw [integral_comp_eval (μ := fun _ : Fin n => (PMF.uniformOfFintype Bool).toMeasure)
    (f := f) (measurable_of_countable f).aestronglyMeasurable,
    PMF.integral_eq_sum, Fintype.sum_bool]
  simp [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, smul_eq_mul]
  ring

theorem linkage_block_parentContrast_charFun (P : Pedigree n) (v : NNReal) (w : ι → ℝ)
    (hw₀ : ∀ k, 0 ≤ w k) {a b i : Fin n} (hab : a ≠ b) (ha : P.parents a = none)
    (hb : P.parents b = none) (hi : P.parents i = some (a, b)) :
    charFun (((Measure.pi fun _ : ι => Measure.pi fun _ : Fin n => gaussianReal 0 v).prod
      (Measure.pi fun _ : ι => blockCoinLaw n)).map
        (fun ω => linkageBlockTrait P w ω.1 ω.2 i - linkageBlockTrait P w ω.1 ω.2 a)) 1 =
      ((∏ k, (1 + Real.exp (-(v : ℝ) * w k)) / 2 : ℝ) : ℂ) := by
  let C := Measure.pi fun _ : ι => blockCoinLaw n
  let h := fun k (d : Bool) => if d then (1 : ℝ) else Real.exp (-(v : ℝ) * w k)
  have hc := linkage_block_probe_charFun P v w hw₀ (parentContrastCoeffs i a)
  simp_rw [parentContrastCoeffs_projection] at hc
  rw [hc]
  have hV (c : ι → Fin n → Bool) :
      -(linkageBlockProbeVariance P (v : ℝ) w (parentContrastCoeffs i a) c) / 2 =
        ∑ k, if c k i = true then 0 else -(v : ℝ) * w k := by
    change -(∑ k, w k * oneBlockProbeVariance P v (parentContrastCoeffs i a) (c k)) / 2 = _
    rw [← Finset.sum_neg_distrib, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro k _
    rw [parentContrast_oneBlockVariance P v (c k) hab ha hb hi]
    split_ifs <;> ring
  have hexp (c : ι → Fin n → Bool) :
      Real.exp (-(linkageBlockProbeVariance P (v : ℝ) w (parentContrastCoeffs i a) c) / 2) =
        ∏ k, h k (c k i) := by
    rw [hV, Real.exp_sum]
    apply Finset.prod_congr rfl
    intro k _
    cases c k i <;> simp [h]
  simp_rw [hexp]
  calc
    _ = ((∫ c : ι → Fin n → Bool, ∏ k, h k (c k i) ∂C : ℝ) : ℂ) := by
      rw [integral_complex_ofReal]
    _ = _ := by
      rw [integral_fintype_prod_eq_prod (μ := fun _ : ι => blockCoinLaw n)
        (fun k c => h k (c i))]
      congr 1
      apply Finset.prod_congr rfl
      intro k _
      rw [blockCoin_integral_bool i (h k)]
      simp [h]

theorem linkage_block_parentContrast_factor (P : Pedigree n) (v : NNReal) (w : ι → ℝ)
    (hw₀ : ∀ k, 0 ≤ w k) (hw : ∑ k, w k = 1)
    {a b i : Fin n} (hab : a ≠ b) (ha : P.parents a = none) (hb : P.parents b = none)
    (hi : P.parents i = some (a, b)) :
    (charFun (((Measure.pi fun _ : ι => Measure.pi fun _ : Fin n => gaussianReal 0 v).prod
      (Measure.pi fun _ : ι => blockCoinLaw n)).map
        (fun ω => linkageBlockTrait P w ω.1 ω.2 i - linkageBlockTrait P w ω.1 ω.2 a)) 1).re =
      Real.exp (-(v : ℝ) / 2) * ∏ k, Real.cosh ((v : ℝ) * w k / 2) := by
  rw [linkage_block_parentContrast_charFun P v w hw₀ hab ha hb hi, Complex.ofReal_re]
  have h (k : ι) : (1 + Real.exp (-(v : ℝ) * w k)) / 2 =
      Real.exp (-(v : ℝ) * w k / 2) * Real.cosh ((v : ℝ) * w k / 2) := by
    rw [Real.cosh_eq, ← mul_div_assoc, mul_add, ← Real.exp_add, ← Real.exp_add]
    have h₁ : -((v : ℝ) * w k) / 2 + (v : ℝ) * w k / 2 = 0 := by ring
    have h₂ : -((v : ℝ) * w k) / 2 + -((v : ℝ) * w k / 2) = -((v : ℝ) * w k) := by ring
    simp [h₁, h₂]
  simp_rw [h, Finset.prod_mul_distrib, ← Real.exp_sum]
  have hs : (∑ k, -(v : ℝ) * w k / 2) = -(v : ℝ) / 2 := by
    rw [← Finset.sum_div, ← Finset.mul_sum, hw, mul_one]
  rw [hs]

theorem linkage_block_parentContrast_gap (P : Pedigree n) (v : NNReal) (hv : 0 < v)
    (w : ι → ℝ) (hw₀ : ∀ k, 0 ≤ w k) (hw : ∑ k, w k = 1)
    (k : ι) {r : ℝ} (hr : 0 < r) (hkw : r ≤ w k)
    {a b i : Fin n} (hab : a ≠ b) (ha : P.parents a = none) (hb : P.parents b = none)
    (hi : P.parents i = some (a, b)) :
    Real.exp (-(v : ℝ) / 2) * Real.cosh ((v : ℝ) * r / 2) ≤
      (charFun (((Measure.pi fun _ : ι => Measure.pi fun _ : Fin n => gaussianReal 0 v).prod
        (Measure.pi fun _ : ι => blockCoinLaw n)).map
          (fun ω => linkageBlockTrait P w ω.1 ω.2 i - linkageBlockTrait P w ω.1 ω.2 a)) 1).re ∧
      Real.exp (-(v : ℝ) / 2) <
        Real.exp (-(v : ℝ) / 2) * Real.cosh ((v : ℝ) * r / 2) := by
  classical
  rw [linkage_block_parentContrast_factor P v w hw₀ hw hab ha hb hi]
  have hv' : 0 < (v : ℝ) := by exact_mod_cast hv
  have hx : 0 < (v : ℝ) * r / 2 := by positivity
  constructor
  · apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    calc
      _ ≤ Real.cosh ((v : ℝ) * w k / 2) := by
        apply Real.cosh_le_cosh.mpr
        have hn : 0 ≤ (v : ℝ) * w k / 2 :=
          div_nonneg (mul_nonneg hv'.le (hw₀ k)) (by norm_num)
        rw [abs_of_nonneg hx.le, abs_of_nonneg hn]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hkw hv'.le) (by norm_num)
      _ ≤ ∏ j, Real.cosh ((v : ℝ) * w j / 2) := by
        let f := fun j => Real.cosh ((v : ℝ) * w j / 2)
        rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ k)]
        have hprod : 1 ≤ ∏ j ∈ Finset.univ.erase k, f j :=
          Finset.one_le_prod₀ fun j _ => Real.one_le_cosh _
        exact le_mul_of_one_le_right (Real.cosh_pos _).le hprod
  · have hcosh := Real.one_lt_cosh.mpr hx.ne'
    simpa only [mul_one] using mul_lt_mul_of_pos_left hcosh (Real.exp_pos (-(v : ℝ) / 2))

theorem unlinked_parentContrast_gaussian (P : Pedigree n) (v : NNReal)
    {a b i : Fin n} (hab : a ≠ b) (ha : P.parents a = none) (hb : P.parents b = none)
    (hi : P.parents i = some (a, b)) :
    HasLaw (fun z => reconstructTrait P z i - reconstructTrait P z a)
      (gaussianReal 0 v)
      (Measure.pi fun k => gaussianReal 0 (segregationVariance P v k).toNNReal) := by
  let t := parentContrastCoeffs i a
  let w : Fin 1 → ℝ := fun _ => 1
  let C := Measure.pi fun _ : Fin 1 => blockCoinLaw n
  have hw : ∑ k, w k = 1 := by simp [w]
  have hM := linkageBlockProbeVariance_mean P (v : ℝ) w hw t
  have hV : (∫ c, linkageBlockProbeVariance P (v : ℝ) w t c ∂C) = (v : ℝ) := by
    have hs (c : Fin 1 → Fin n → Bool) :
        linkageBlockProbeVariance P (v : ℝ) w t c = oneBlockProbeVariance P v t (c 0) := by
      simp [linkageBlockProbeVariance, oneBlockProbeVariance, w]
    simp_rw [hs]
    rw [integral_comp_eval (μ := fun _ : Fin 1 => blockCoinLaw n)
      (f := oneBlockProbeVariance P (v : ℝ) t) (measurable_of_countable _).aestronglyMeasurable]
    change (∫ c, oneBlockProbeVariance P v (parentContrastCoeffs i a) c ∂(blockCoinLaw n)) = _
    simp_rw [parentContrast_oneBlockVariance P v _ hab ha hb hi]
    have h := blockCoin_integral_bool i (fun x => if x = true then 0 else 2 * (v : ℝ))
    norm_num at h
    exact h
  have hsub : (∑ j, ∑ k, (t j * t k) * ((v : ℝ) * identityByDescent P j k)) = (v : ℝ) :=
    hM.symm.trans hV
  have hg := reconstructed_gaussian_projection_ibd P (gaussianReal 0 v)
    (memLp_id_gaussianReal 2) t
  simp only [variance_id_gaussianReal, hsub, Real.toNNReal_coe] at hg
  simp_rw [show t = parentContrastCoeffs i a from rfl, parentContrastCoeffs_projection] at hg
  exact hg

theorem macroscopic_block_not_tendsto_unlinked_contrast (P : Pedigree n) (v : NNReal) (hv : 0 < v)
    (B : ℕ → ℕ) (w : ∀ M, Fin (B M) → ℝ)
    (hw₀ : ∀ M k, 0 ≤ w M k) (hw : ∀ M, ∑ k, w M k = 1)
    {r : ℝ} (hr : 0 < r) (hl : ∃ᶠ M in atTop, ∃ k : Fin (B M), r ≤ w M k)
    {a b i : Fin n} (hab : a ≠ b) (ha : P.parents a = none) (hb : P.parents b = none)
    (hi : P.parents i = some (a, b)) :
    ¬ TendstoInDistribution
      (fun M (ω : (Fin (B M) → Fin n → ℝ) × (Fin (B M) → Fin n → Bool)) =>
        linkageBlockTrait P (w M) ω.1 ω.2 i - linkageBlockTrait P (w M) ω.1 ω.2 a)
      atTop id
      (fun M => (Measure.pi fun _ : Fin (B M) => Measure.pi fun _ : Fin n => gaussianReal 0 v).prod
        (Measure.pi fun _ : Fin (B M) => blockCoinLaw n))
      (gaussianReal 0 v) := by
  intro h
  have hc := h.tendsto_charFun 1
  rw [Measure.map_id, charFun_gaussianReal] at hc
  have hre : (Complex.exp ((↑(1 : ℝ) : ℂ) * (0 : ℝ) * Complex.I -
      (v : ℝ) * (↑(1 : ℝ) : ℂ)^2 / 2)).re = Real.exp (-(v : ℝ) / 2) := by
    simp [Complex.exp_re, neg_div]
  have hlim := (Complex.continuous_re.tendsto _).comp hc
  change Tendsto _ atTop (𝓝 (Complex.re (Complex.exp _))) at hlim
  rw [hre] at hlim
  have hge : Real.exp (-(v : ℝ) / 2) * Real.cosh ((v : ℝ) * r / 2) ≤
      Real.exp (-(v : ℝ) / 2) := by
    refine ge_of_tendsto_of_frequently hlim (hl.mono fun M hM => ?_)
    obtain ⟨k, hk⟩ := hM
    exact (linkage_block_parentContrast_gap P v hv (w M) (hw₀ M) (hw M) k hr hk
      hab ha hb hi).1
  have hsv : (v : ℝ) * r / 2 ≠ 0 := by positivity
  have hgt := mul_lt_mul_of_pos_left (Real.one_lt_cosh.mpr hsv) (Real.exp_pos (-(v : ℝ) / 2))
  exact (not_lt_of_ge hge) (by simpa only [mul_one] using hgt)

theorem macroscopic_block_not_tendsto_unlinked_traits (P : Pedigree n) (v : NNReal) (hv : 0 < v)
    (B : ℕ → ℕ) (w : ∀ M, Fin (B M) → ℝ)
    (hw₀ : ∀ M k, 0 ≤ w M k) (hw : ∀ M, ∑ k, w M k = 1)
    {r : ℝ} (hr : 0 < r) (hl : ∃ᶠ M in atTop, ∃ k : Fin (B M), r ≤ w M k)
    {a b i : Fin n} (hab : a ≠ b) (ha : P.parents a = none) (hb : P.parents b = none)
    (hi : P.parents i = some (a, b)) :
    ¬ TendstoInDistribution
      (fun M (ω : (Fin (B M) → Fin n → ℝ) × (Fin (B M) → Fin n → Bool)) =>
        linkageBlockTrait P (w M) ω.1 ω.2)
      atTop (reconstructTrait P)
      (fun M => (Measure.pi fun _ : Fin (B M) => Measure.pi fun _ : Fin n => gaussianReal 0 v).prod
        (Measure.pi fun _ : Fin (B M) => blockCoinLaw n))
      (Measure.pi fun k => gaussianReal 0 (segregationVariance P v k).toNNReal) := by
  intro h
  let d := fun z : Fin n → ℝ => z i - z a
  have hd : Continuous d := by fun_prop
  have hscalar := h.continuous_comp (g := d) hd
  apply macroscopic_block_not_tendsto_unlinked_contrast P v hv B w hw₀ hw hr hl hab ha hb hi
  apply TendstoInDistribution.of_tendsto_charFun hscalar.forall_aemeasurable aemeasurable_id
  intro s
  have hs := hscalar.tendsto_charFun s
  have hmap := (unlinked_parentContrast_gaussian P v hab ha hb hi).map_eq
  change (Measure.pi fun k => gaussianReal 0 (segregationVariance P v k).toNNReal).map
    (d ∘ reconstructTrait P) = gaussianReal 0 v at hmap
  rw [hmap] at hs
  simpa only [Measure.map_id] using hs

end Rhone.Statistics
