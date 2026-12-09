/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as stated in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.ContinuousTimeGenealogy.Second
public import Rhone.Coalescent.MarginalLumping.LengthB
public import Rhone.Probability.FiniteLaws.FinitePoissonMixtureLimit
public import Rhone.Statistics.Watterson

/-!
# The mean of Watterson's estimator on the marked two-locus ARG

Source: hudson1983, pp. 188–189; watterson1975, p. 258, eq. (1.4a). -/

@[expose] public section

namespace Rhone.Statistics.ARGWatterson
open Coalescent Coalescent.BranchLengthMoments Coalescent.ContinuousTimeGenealogy
open Coalescent.TypedAncestralChain Coalescent.SecondMoments Coalescent.MarginalLumping
open MeasureTheory ProbabilityTheory Finset Rhone.Probability
open scoped ENNReal NNReal

theorem neutralParameters {ρ : ℝ} (hρ : 0 ≤ ρ) :
    Adm 0 0 ρ (fun _ : Fin 1 => 1) (fun _ : Fin 1 => 1) := by
  constructor <;> simp [hρ]

noncomputable def genealogyLaw (n : ℕ) (ρ : ℝ) (hρ : 0 ≤ ρ) :
    Measure (CtPath n 1 1) :=
  ctLaw 0 0 ρ _ _ (neutralParameters hρ) (⟨initT n 1 1⟩ : TS n 1 1)

instance (n : ℕ) (ρ : ℝ) (hρ : 0 ≤ ρ) : IsProbabilityMeasure (genealogyLaw n ρ hρ) := by
  unfold genealogyLaw
  infer_instance

def lineageReward {n : ℕ} (l : Fin 2) (F : Finset (Finset (Fin n))) (t : TS n 1 1) : ℝ :=
  if l = 0 then rA F t else rB F t

theorem lineageReward_nonneg {n : ℕ} (l : Fin 2) (F : Finset (Finset (Fin n))) (t : TS n 1 1) :
    0 ≤ lineageReward l F t := by
  unfold lineageReward
  split_ifs
  · exact rA_nonneg _ _
  · exact rB_nonneg _ _

theorem lineageReward_eq_sum {n : ℕ} (l : Fin 2) (F : Finset (Finset (Fin n))) (t : TS n 1 1) :
    lineageReward l F t = ∑ c ∈ F, lineageReward l {c} t := by
  by_cases hl : l = 0
  · simp only [lineageReward, hl, ite_true]
    exact rA_eq_sum F t
  · simp only [lineageReward, hl, ite_false]
    exact rB_eq_sum F t

noncomputable def length {n : ℕ} (ρ : ℝ) (l : Fin 2) (F : Finset (Finset (Fin n))) :
    CtPath n 1 1 → ℝ≥0∞ :=
  ctBranch 0 0 ρ (lineageReward l F)

theorem length_measurable {n : ℕ} (ρ : ℝ) (hρ : 0 ≤ ρ) (l : Fin 2)
    (F : Finset (Finset (Fin n))) :
    Measurable (length ρ l F) := by
  have he : length ρ l F = ctOcc (fun t => lineageReward l F t / rateTotS 0 0 ρ t) :=
    funext (ctBranch_eq_ctOcc _ (lineageReward_nonneg l F)
      (rateTotS_nonneg le_rfl le_rfl hρ))
  rw [he]
  exact measurable_ctOcc _

theorem lintegral_totalLength (n : ℕ) (ρ : ℝ) (hρ : 0 ≤ ρ) (l : Fin 2) :
    ∫⁻ p, length ρ l (cladeFam n) p ∂genealogyLaw n ρ hρ =
      ENNReal.ofReal (hpot n) := by
  fin_cases l
  · exact expected_ct_total_length (neutralParameters hρ)
  · unfold length genealogyLaw
    have he (p : CtPath n 1 1) : ctBranch 0 0 ρ (lineageReward (1 : Fin 2) (cladeFam n)) p =
        ctOcc (holdB 0 0 ρ (cladeFam n)) p := ctBranch_rB_eq (neutralParameters hρ) _ p
    change (∫⁻ p, ctBranch 0 0 ρ (lineageReward (1 : Fin 2) (cladeFam n)) p
      ∂ctLaw 0 0 ρ _ _ (neutralParameters hρ) (⟨initT n 1 1⟩ : TS n 1 1)) = _
    rw [lintegral_congr he, lintegral_ctOcc]
    exact expected_total_length_B (neutralParameters hρ)

theorem sum_cladeLength {n : ℕ} (ρ : ℝ) (l : Fin 2) (p : CtPath n 1 1) :
    (∑ c : (cladeFam n : Finset (Finset (Fin n))), length ρ l {c.val} p) =
      length ρ l (cladeFam n) p := by
  classical
  unfold length ctBranch
  let f (c : (cladeFam n : Finset (Finset (Fin n)))) (k : ℕ) :=
    ENNReal.ofReal (lineageReward l {c.val} (p.1 k)) * ENNReal.ofReal (holdTime 0 0 ρ p k)
  calc
    (∑ c, ∑' k : ℕ, f c k) = ∑' c, ∑' k : ℕ, f c k :=
      (tsum_fintype (fun c => ∑' k : ℕ, f c k)).symm
    _ = ∑' k : ℕ, ∑' c, f c k := ENNReal.tsum_comm
    _ = _ := by
      apply tsum_congr
      intro k
      rw [tsum_fintype]
      unfold f
      rw [← sum_mul, ← ENNReal.ofReal_sum_of_nonneg (fun c _ => lineageReward_nonneg l {c.val} (p.1 k))]
      have hc := (sum_coe_sort (cladeFam n)
        (fun c : Finset (Fin n) => lineageReward l {c} (p.1 k))).trans
          (lineageReward_eq_sum l (cladeFam n) (p.1 k)).symm
      exact congrArg (fun r : ℝ => ENNReal.ofReal r * ENNReal.ofReal (holdTime 0 0 ρ p k)) hc

abbrev MarkerClade (n : ℕ) := Fin 2 × (cladeFam n : Finset (Finset (Fin n)))

noncomputable def mutationKernel (n : ℕ) (ρ : ℝ) (hρ : 0 ≤ ρ) (θ : Fin 2 → ℝ≥0) :
    Kernel (CtPath n 1 1) (MarkerClade n → ℕ) :=
  (finitePoissonCountKernel (ι := MarkerClade n) 1).comap
    (fun p s => (θ s.1 : ℝ) / 2 * (length ρ s.1 {s.2.val} p).toReal)
    (measurable_pi_iff.mpr fun s =>
      (length_measurable ρ hρ s.1 {s.2.val}).ennreal_toReal.const_mul _)

instance (n : ℕ) (ρ : ℝ) (hρ : 0 ≤ ρ) (θ : Fin 2 → ℝ≥0) :
    IsMarkovKernel (mutationKernel n ρ hρ θ) := by
  unfold mutationKernel
  infer_instance

noncomputable def markedLaw (n : ℕ) (ρ : ℝ) (hρ : 0 ≤ ρ) (θ : Fin 2 → ℝ≥0) :
    Measure (CtPath n 1 1 × (MarkerClade n → ℕ)) :=
  genealogyLaw n ρ hρ ⊗ₘ mutationKernel n ρ hρ θ

abbrev Site {n : ℕ} (counts : MarkerClade n → ℕ) := (s : MarkerClade n) × Fin (counts s)

def alleleAt {n : ℕ} {counts : MarkerClade n → ℕ} (site : Site counts) (i : Fin n) : Bool :=
  decide (i ∈ site.1.2.val)

theorem site_segregates {n : ℕ} {counts : MarkerClade n → ℕ} (site : Site counts) :
    (∃ i, alleleAt site i = true) ∧ ∃ j, alleleAt site j = false := by
  classical
  obtain ⟨hne, hproper⟩ := mem_cladeFam.mp site.1.2.property
  obtain ⟨i, hi⟩ := hne
  have hmissing : ∃ j : Fin n, j ∉ site.1.2.val := by
    by_contra! hc
    exact hproper (eq_univ_of_forall hc)
  obtain ⟨j, hj⟩ := hmissing
  exact ⟨⟨i, by simp [alleleAt, hi]⟩, ⟨j, by simp [alleleAt, hj]⟩⟩

noncomputable def segregatingSites {n : ℕ} (counts : MarkerClade n → ℕ) : ℝ :=
  Fintype.card (Site counts)

theorem segregatingSites_eq_sum {n : ℕ} (counts : MarkerClade n → ℕ) :
    segregatingSites counts = ∑ s : MarkerClade n, (counts s : ℝ) := by
  unfold segregatingSites
  simp [Fintype.card_sigma, Nat.cast_sum]

theorem hpot_eq_tajimaA1 (n : ℕ) : hpot n = 2 * (tajimaA1 n : ℝ) := by
  unfold hpot tajimaA1 harmonic
  push_cast
  simp only [one_div]

theorem mean_segregatingSites (n : ℕ) (ρ : ℝ) (hρ : 0 ≤ ρ) (θ : Fin 2 → ℝ≥0) :
    (∫ z, segregatingSites z.2 ∂markedLaw n ρ hρ θ) =
      (∑ l, (θ l : ℝ)) * (tajimaA1 n : ℝ) := by
  classical
  let μ := genealogyLaw n ρ hρ
  let K := mutationKernel n ρ hρ θ
  let D (l : Fin 2) := length (n := n) ρ l (cladeFam n)
  have hD (l : Fin 2) : Measurable (D l) := length_measurable ρ hρ _ _
  have hE (l : Fin 2) : (∫⁻ p, D l p ∂μ) = ENNReal.ofReal (hpot n) :=
    lintegral_totalLength n ρ hρ l
  have hEf (l : Fin 2) : (∫⁻ p, D l p ∂μ) ≠ ⊤ := by rw [hE]; exact ENNReal.ofReal_ne_top
  have hiD (l : Fin 2) : Integrable (fun p => (D l p).toReal) μ :=
    integrable_toReal_of_lintegral_ne_top (hD l).aemeasurable (hEf l)
  have hfin : ∀ᵐ p ∂μ, ∀ l, D l p < ⊤ := by
    rw [ae_all_iff]
    exact fun l => ae_lt_top (hD l) (hEf l)
  let rates (p : CtPath n 1 1) (s : MarkerClade n) :=
    Real.toNNReal ((θ s.1 : ℝ) / 2 * (length ρ s.1 {s.2.val} p).toReal)
  have hw : segregatingSites = fun counts : MarkerClade n → ℕ =>
      ∑ s, (1 : ℝ) * (counts s : ℝ) := by
    funext counts
    simp only [one_mul, segregatingSites_eq_sum]
  have hK (p : CtPath n 1 1) : K p = Measure.pi (fun s => poissonMeasure (1 * rates p s)) := rfl
  have hmean : (fun p => ∫ counts, segregatingSites counts ∂K p) =ᵐ[μ]
      (fun p => ∑ l, ((θ l : ℝ) / 2) * (D l p).toReal) := by
    filter_upwards [hfin] with p hp
    rw [hK, hw, pi_poisson_integral_weighted_count]
    simp only [one_mul]
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun l _ => ?_
    have hr (c : (cladeFam n : Finset (Finset (Fin n)))) : (rates p (l,c) : ℝ) =
        ((θ l : ℝ) / 2) * (length ρ l {c.val} p).toReal :=
      Real.coe_toNNReal _ (by positivity)
    simp_rw [hr]
    rw [← mul_sum]
    congr 1
    have hsum := sum_cladeLength ρ l p
    have hc (c : (cladeFam n : Finset (Finset (Fin n)))) : length ρ l {c.val} p < ⊤ := by
      apply lt_of_le_of_lt (Finset.single_le_sum (fun _ _ => bot_le) (mem_univ c))
      rw [hsum]
      exact hp l
    change (∑ c : (cladeFam n : Finset (Finset (Fin n))), (length ρ l {c.val} p).toReal) =
      (D l p).toReal
    rw [← ENNReal.toReal_sum (fun c _ => (hc c).ne), hsum]
  have hobs : Measurable (fun z : CtPath n 1 1 × (MarkerClade n → ℕ) =>
      segregatingSites z.2) :=
    (Measurable.of_discrete (f := segregatingSites)).comp measurable_snd
  have hi : Integrable (fun z => segregatingSites z.2) (μ ⊗ₘ K) := by
    apply (Measure.integrable_compProd_iff hobs.aestronglyMeasurable).mpr
    refine ⟨Filter.Eventually.of_forall fun p => ?_, ?_⟩
    · rw [hK, hw]
      exact pi_poisson_integrable_weighted_count (fun s => 1 * rates p s) (fun _ => 1)
    · have hn (counts : MarkerClade n → ℕ) : 0 ≤ segregatingSites counts := by
        unfold segregatingSites
        positivity
      simp_rw [Real.norm_of_nonneg (hn _)]
      exact (integrable_finsetSum _ (fun l _ => (hiD l).const_mul ((θ l : ℝ) / 2))).congr
        hmean.symm
  change (∫ z, segregatingSites z.2 ∂(μ ⊗ₘ K)) = _
  rw [Measure.integral_compProd hi, integral_congr_ae hmean, integral_finsetSum, Finset.sum_mul]
  · apply sum_congr rfl
    intro l _
    rw [integral_const_mul, integral_toReal (hD l).aemeasurable (ae_lt_top (hD l) (hEf l)),
      hE, ENNReal.toReal_ofReal (hpot_nonneg n), hpot_eq_tajimaA1]
    ring
  · exact fun l _ => (hiD l).const_mul _

theorem mean_watterson {n : ℕ} (hn : 2 ≤ n) (ρ : ℝ) (hρ : 0 ≤ ρ) (θ : Fin 2 → ℝ≥0) :
    (∫ z, segregatingSites z.2 / (tajimaA1 n : ℝ) ∂markedLaw n ρ hρ θ) = ∑ l, (θ l : ℝ) := by
  have hq : (0 : ℚ) < tajimaA1 n := harmonic_pos (by omega)
  have ha : (tajimaA1 n : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast hq)
  rw [integral_div, mean_segregatingSites, mul_div_cancel_right₀ _ ha]

end Rhone.Statistics.ARGWatterson
