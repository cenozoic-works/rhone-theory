module

public import Rhone.Statistics.SiteFrequencySpectrum.StructuredCalendarSpectrum
public import Rhone.Statistics.TajimaD.ScaleBound
public import Rhone.Probability.PoissonDenominatorSizeBias

@[expose] public section
noncomputable section
namespace Rhone.Statistics.StructuredTajimaExpectation

open Finset MeasureTheory ProbabilityTheory
open Rhone.Probability Rhone.Coalescent StructuredMarkedSpectrum
open scoped ENNReal NNReal

abbrev Marks (n : ℕ) := Finset (Fin n) → ℕ

def informative {n : ℕ} (B : Finset (Fin n)) : Prop := 0 < B.card ∧ B.card < n
instance {n : ℕ} (B : Finset (Fin n)) : Decidable (informative B) :=
  inferInstanceAs (Decidable (0 < B.card ∧ B.card < n))

def retainMarks {n : ℕ} (v : Marks n) : Marks n := fun B => if informative B then v B else 0

def retainRates {n : ℕ} (r : Finset (Fin n) → ℝ≥0) : Finset (Fin n) → ℝ≥0 :=
  fun B => if informative B then r B else 0

def segregating {n : ℕ} (v : Marks n) : ℕ := ∑ B, v B

def diversity {n : ℕ} (v : Marks n) : ℝ :=
  ∑ B, kingmanBranchPairWeight n B * (v B : ℝ)

def centerWeight (n : ℕ) (B : Finset (Fin n)) : ℝ :=
  kingmanBranchPairWeight n B - (tajimaA1 n : ℝ)⁻¹

def statistic {n : ℕ} (v : Marks n) : ℝ :=
  tajimaD n (diversity (retainMarks v)) (segregating (retainMarks v))

theorem statistic_eq_weighted {n : ℕ} (v : Marks n) :
    statistic v =
      (∑ B, centerWeight n B * ((retainMarks v B : ℕ) : ℝ)) *
        inverseDenominator n (segregating (retainMarks v)) := by
  unfold statistic tajimaD inverseDenominator
  rw [div_eq_mul_inv]
  congr 1
  unfold diversity segregating centerWeight
  simp_rw [sub_mul, Finset.sum_sub_distrib]
  rw [Nat.cast_sum, div_eq_mul_inv, Finset.sum_mul]
  congr 1
  exact sum_congr rfl fun B _ => mul_comm _ _

theorem retained_poisson_law {n : ℕ} (r : Finset (Fin n) → ℝ≥0) :
    (Measure.pi (fun B => poissonMeasure (r B))).map retainMarks =
      Measure.pi (fun B => poissonMeasure (retainRates r B)) := by
  have hfun : @retainMarks n = fun v B =>
      (if informative B then id else fun _ => (0 : ℕ)) (v B) := by
    funext v B
    by_cases h : informative B <;> simp [retainMarks,h]
  rw [hfun]
  rw [Measure.pi_map_pi (fun _ => Measurable.of_discrete.aemeasurable)]
  congr 1
  funext B
  by_cases hb : informative B
  · simp [hb, retainRates]
  · simp [hb, retainRates, poissonMeasure_zero_eq_dirac]

theorem inverseDenominator_scaled_bound {n : ℕ} (hn : 4 ≤ n) (s : ℕ) :
    (s : ℝ) * ‖inverseDenominator n s‖ ≤
      (Real.sqrt (min (tajimaE1 n : ℝ) ((tajimaE2 n : ℝ)/2)))⁻¹ := by
  let a := (tajimaE1 n : ℝ)
  let b := (tajimaE2 n : ℝ)
  let u := min a (b/2)
  have ha : 0 < a := tajimaE1_pos hn
  have hb : 0 < b := tajimaE2_pos hn
  have hu : 0 < u := lt_min ha (by positivity)
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · simp only [Nat.cast_zero, zero_mul]
    exact inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have hv : u * (s:ℝ)^2 ≤ tajimaVarianceEstimate n s := by
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hs) with hs1 | hs2
    · subst s
      simp [tajimaVarianceEstimate, u, a, b]
    · have h2 : (2:ℝ) ≤ s := by exact_mod_cast (show 2 ≤ s by omega)
      have hU := mul_le_mul_of_nonneg_right (min_le_right a (b/2)) (sq_nonneg (s:ℝ))
      have hprod := mul_le_mul_of_nonneg_left (show (s:ℝ)/2 ≤ (s:ℝ)-1 by linarith)
        (show 0 ≤ b * (s:ℝ) by positivity)
      change u * (s:ℝ)^2 ≤ a*s + b*s*((s:ℝ)-1)
      nlinarith only [hU, hprod, mul_nonneg ha.le hs'.le]
  have hvpos : 0 < tajimaVarianceEstimate n s := lt_of_lt_of_le (by positivity) hv
  have hl : Real.sqrt u * (s:ℝ) ≤ Real.sqrt (tajimaVarianceEstimate n s) := by
    have h := Real.sqrt_le_sqrt hv
    rwa [Real.sqrt_mul hu.le, Real.sqrt_sq hs'.le] at h
  unfold inverseDenominator
  rw [Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), ← div_eq_mul_inv, ← one_div]
  apply (div_le_div_iff₀ (Real.sqrt_pos.2 hvpos) (Real.sqrt_pos.2 hu)).2
  simpa [mul_comm] using hl

theorem statistic_bounded {n : ℕ} (hn : 4 ≤ n) :
    ∃ K : ℝ, ∀ v : Marks n, ‖statistic v‖ ≤ K := by
  let U := (Real.sqrt (min (tajimaE1 n : ℝ) ((tajimaE2 n : ℝ)/2)))⁻¹
  refine ⟨(∑ B, ‖centerWeight n B‖) * U, fun v => ?_⟩
  let s := segregating (retainMarks v)
  have hb (B : Finset (Fin n)) : (retainMarks v B : ℝ) ≤ s := by
    exact_mod_cast Finset.single_le_sum (f := retainMarks v)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ B)
  have hSum : ‖∑ B, centerWeight n B * ((retainMarks v B : ℕ) : ℝ)‖ ≤
      (∑ B, ‖centerWeight n B‖) * s := by
    calc
      _ ≤ ∑ B, ‖centerWeight n B * ((retainMarks v B : ℕ) : ℝ)‖ := norm_sum_le _ _
      _ ≤ _ := by
        rw [Finset.sum_mul]
        apply sum_le_sum
        intro B _
        rw [norm_mul, Real.norm_of_nonneg (Nat.cast_nonneg _)]
        exact mul_le_mul_of_nonneg_left (hb B) (norm_nonneg _)
  rw [statistic_eq_weighted, norm_mul]
  calc
    _ ≤ (∑ B, ‖centerWeight n B‖) * s * ‖inverseDenominator n s‖ :=
      mul_le_mul_of_nonneg_right hSum (norm_nonneg _)
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (inverseDenominator_scaled_bound hn s)
        (sum_nonneg fun _ _ => norm_nonneg _)

def conditionalExpectation {n : ℕ} (r : Finset (Fin n) → ℝ≥0) : ℝ :=
  (∑ B, centerWeight n B * (retainRates r B : ℝ)) *
    ∫ s, inverseDenominator n (s+1) ∂poissonMeasure (∑ B, retainRates r B)

theorem conditional_exact {n : ℕ} (hn : 4 ≤ n) (r : Finset (Fin n) → ℝ≥0) :
    (∫ v, statistic v ∂Measure.pi (fun B => poissonMeasure (r B))) =
      conditionalExpectation r := by
  let g (v : Marks n) :=
    (∑ B, centerWeight n B * (v B : ℝ)) *
      inverseDenominator n (segregating v)
  have hfun : statistic = g ∘ retainMarks := funext statistic_eq_weighted
  rw [hfun]
  change (∫ v : Marks n, g (retainMarks v) ∂Measure.pi (fun B => poissonMeasure (r B))) = _
  rw [← integral_map (Measurable.of_discrete : Measurable (@retainMarks n)).aemeasurable
    (Measurable.of_discrete : Measurable g).aestronglyMeasurable, retained_poisson_law]
  exact pi_poisson_weighted_total_sizeBias (retainRates r) (centerWeight n) (inverseDenominator n)
    _ (inverseDenominator_bound hn)

theorem conditional_expectation_series {n : ℕ} (hn : 4 ≤ n) (r : Finset (Fin n) → ℝ≥0) :
    conditionalExpectation r =
      (∑ B, centerWeight n B * (retainRates r B : ℝ)) *
      ∑' s : ℕ, (Real.exp (-(∑ B, (retainRates r B : ℝ)))) *
        (∑ B, (retainRates r B : ℝ))^s / (s.factorial : ℝ) *
        inverseDenominator n (s+1) := by
  let R := ∑ B, retainRates r B
  have hI : Integrable (fun s : ℕ => inverseDenominator n (s+1)) (poissonMeasure R) :=
    Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable _
      (Filter.Eventually.of_forall fun s => inverseDenominator_bound hn (s+1))
  unfold conditionalExpectation
  rw [integral_poissonMeasure' hI]
  simp only [smul_eq_mul, R, NNReal.coe_sum, mul_div_assoc]

theorem statistic_small_sample {n : ℕ} (hn : n = 2 ∨ n = 3) (v : Marks n) :
    statistic v = 0 := by
  rcases hn with rfl | rfl
  · exact tajimaD_two _ _
  · exact tajimaD_three _ _

def pgf {n : ℕ} (z : ℕ → ℝ) (v : Marks n) : ℝ :=
  ∏ B, z B.card ^ retainMarks v B

def pgfConditional {n : ℕ} (z : ℕ → ℝ) (r : Finset (Fin n) → ℝ≥0) : ℝ :=
  Real.exp (- ∑ B, (retainRates r B : ℝ) * (1 - z B.card))

theorem conditional_jointSpectrum_pgf {n : ℕ} (r : Finset (Fin n) → ℝ≥0) (z : ℕ → ℝ) :
    (∫ v, pgf z v ∂Measure.pi (fun B => poissonMeasure (r B))) = pgfConditional z r := by
  let g (v : Marks n) := ∏ B, z B.card ^ v B
  have hfun : pgf z = g ∘ retainMarks := rfl
  rw [hfun]
  change (∫ v : Marks n, g (retainMarks v) ∂Measure.pi (fun B => poissonMeasure (r B))) = _
  rw [← integral_map (Measurable.of_discrete : Measurable (@retainMarks n)).aemeasurable
    (Measurable.of_discrete : Measurable g).aestronglyMeasurable, retained_poisson_law]
  exact pi_poisson_joint_generating_function (retainRates r) (fun B => z B.card)

theorem mixture_exact {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (hn : 4 ≤ n)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (K : Kernel Ω (Marks n)) [IsMarkovKernel K]
    (r : Ω → Finset (Fin n) → ℝ≥0)
    (hK : ∀ p, K p = Measure.pi (fun B => poissonMeasure (r p B))) :
    (∫ z : Ω × Marks n, statistic z.2 ∂(μ ⊗ₘ K)) =
      ∫ p, conditionalExpectation (r p) ∂μ := by
  obtain ⟨C,hC⟩ := statistic_bounded hn
  have hI : Integrable (fun z : Ω × Marks n => statistic z.2) (μ ⊗ₘ K) :=
    Integrable.of_bound ((Measurable.of_discrete : Measurable (@statistic n)).comp
      measurable_snd).aestronglyMeasurable C (Filter.Eventually.of_forall fun z => hC z.2)
  rw [Measure.integral_compProd hI]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  change (∫ v, statistic v ∂K p) = _
  rw [hK p]
  exact conditional_exact hn (r p)

theorem mixture_jointSpectrum_pgf {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (K : Kernel Ω (Marks n)) [IsMarkovKernel K]
    (r : Ω → Finset (Fin n) → ℝ≥0)
    (hK : ∀ p, K p = Measure.pi (fun B => poissonMeasure (r p B)))
    (x : ℕ → ℝ) (hx : ∀ j, x j ∈ Set.Icc 0 1) :
    (∫ z : Ω × Marks n, pgf x z.2 ∂(μ ⊗ₘ K)) =
      ∫ p, pgfConditional x (r p) ∂μ := by
  have hb (v : Marks n) : ‖pgf x v‖ ≤ 1 := by
    unfold pgf
    rw [norm_prod]
    exact prod_le_one₀ (fun _ _ => norm_nonneg _) fun B _ => by
      rw [norm_pow, Real.norm_of_nonneg (hx B.card).1]
      exact pow_le_one₀ (hx B.card).1 (hx B.card).2
  have hI : Integrable (fun z : Ω × Marks n => pgf x z.2) (μ ⊗ₘ K) :=
    Integrable.of_bound ((Measurable.of_discrete : Measurable (pgf (n := n) x)).comp
      measurable_snd).aestronglyMeasurable 1 (Filter.Eventually.of_forall fun z => hb z.2)
  rw [Measure.integral_compProd hI]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  change (∫ v, pgf x v ∂K p) = _
  rw [hK p]
  exact conditional_jointSpectrum_pgf (r p) x

section MutationRates

variable {n d : ℕ} (M : Fin d → Fin d → ℝ) (c : Fin d → ℝ)
variable (hM : ∀ a b, a ≠ b → 0 < M a b) (hc : ∀ a, 0 < c a)

def operationalRates (θ : ℝ≥0) (p : History n d) (B : Finset (Fin n)) : ℝ≥0 :=
  θ / 2 * Real.toNNReal (exposure M c hM hc p B).toReal

def calendarRates (clock : ℝ → ℝ≥0) (θ : ℝ≥0) (p : History n d) (B : Finset (Fin n)) : ℝ≥0 :=
  θ / 2 * Real.toNNReal (StructuredCalendarSpectrum.calendarExposure M c hM hc clock p B).toReal

theorem operational_exact (hn : 4 ≤ n) (deme : Fin n → Fin d) (θ : ℝ≥0) :
    (∫ z : Observation n d, statistic z.2 ∂markedLaw M c hM hc deme θ) =
      ∫ p, conditionalExpectation (operationalRates M c hM hc θ p)
        ∂(genealogy M c hM hc n).jumpHoldLaw (sampleStart deme) :=
  mixture_exact hn _ _ _ (fun _ => rfl)

theorem operational_pgf (deme : Fin n → Fin d) (θ : ℝ≥0)
    (z : ℕ → ℝ) (hz : ∀ j, z j ∈ Set.Icc 0 1) :
    (∫ p : Observation n d, pgf z p.2 ∂markedLaw M c hM hc deme θ) =
      ∫ p, pgfConditional z (operationalRates M c hM hc θ p)
        ∂(genealogy M c hM hc n).jumpHoldLaw (sampleStart deme) :=
  mixture_jointSpectrum_pgf _ _ _ (fun _ => rfl) z hz

theorem calendar_exact (hn : 4 ≤ n) (deme : Fin n → Fin d) (clock : ℝ → ℝ≥0)
    (hclock : Measurable clock) (θ : ℝ≥0) :
    (∫ z : Observation n d, statistic z.2
      ∂StructuredCalendarSpectrum.calendarMarkedLaw M c hM hc deme clock hclock θ) =
      ∫ p, conditionalExpectation (calendarRates M c hM hc clock θ p)
        ∂(genealogy M c hM hc n).jumpHoldLaw (sampleStart deme) :=
  mixture_exact hn _ _ _ (fun _ => rfl)

theorem calendar_pgf (deme : Fin n → Fin d) (clock : ℝ → ℝ≥0)
    (hclock : Measurable clock) (θ : ℝ≥0) (z : ℕ → ℝ) (hz : ∀ j, z j ∈ Set.Icc 0 1) :
    (∫ p : Observation n d, pgf z p.2
      ∂StructuredCalendarSpectrum.calendarMarkedLaw M c hM hc deme clock hclock θ) =
      ∫ p, pgfConditional z (calendarRates M c hM hc clock θ p)
        ∂(genealogy M c hM hc n).jumpHoldLaw (sampleStart deme) :=
  mixture_jointSpectrum_pgf _ _ _ (fun _ => rfl) z hz

theorem finite_calendar_exact (hn : 4 ≤ n) (deme : Fin n → Fin d) (clock : ℝ → ℝ≥0)
    (hclock : Measurable clock) {δ : ℝ} (hδ : 0 < δ)
    (hLower : ∀ t > 0, δ * t ≤ (clock t : ℝ)) (θ : ℝ≥0) :
    (∀ᵐ p ∂(genealogy M c hM hc n).jumpHoldLaw (sampleStart deme),
      ∀ B : Finset (Fin n), StructuredCalendarSpectrum.calendarExposure M c hM hc clock p B < ⊤) ∧
    (∫ z : Observation n d, statistic z.2
      ∂StructuredCalendarSpectrum.calendarMarkedLaw M c hM hc deme clock hclock θ) =
      ∫ p, conditionalExpectation (calendarRates M c hM hc clock θ p)
        ∂(genealogy M c hM hc n).jumpHoldLaw (sampleStart deme) := by
  refine ⟨?_, calendar_exact M c hM hc hn deme clock hclock θ⟩
  rw [ae_all_iff]
  intro B
  exact ae_lt_top (StructuredCalendarSpectrum.measurable_calendarExposure M c hM hc clock hclock B)
    (StructuredCalendarSpectrum.calendarExposure_finite M c hM hc deme clock hδ hLower B).ne

end MutationRates

theorem symmetric_two_deme_exact {n : ℕ} (hn : 4 ≤ n) (m : ℝ) (hm : 0 < m)
    (deme : Fin n → Fin 2) (θ : ℝ≥0) :
    let M : Fin 2 → Fin 2 → ℝ := fun _ _ => m
    let c : Fin 2 → ℝ := fun _ => 1
    let hM : ∀ a b, a ≠ b → 0 < M a b := fun _ _ _ => hm
    let hc : ∀ a, 0 < c a := fun _ => one_pos
    (∫ z : Observation n 2, statistic z.2 ∂markedLaw M c hM hc deme θ) =
      ∫ p, conditionalExpectation (operationalRates M c hM hc θ p)
        ∂(genealogy M c hM hc n).jumpHoldLaw (sampleStart deme) :=
  operational_exact _ _ _ _ hn deme θ

end Rhone.Statistics.StructuredTajimaExpectation
