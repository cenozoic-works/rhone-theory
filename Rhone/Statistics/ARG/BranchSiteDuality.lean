/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Rhone.Probability.FinitePoissonCounts
public import Rhone.Statistics.ObservationChannel.BlackwellOrder
public import Rhone.Statistics.EValues.CompositeNullBetting
public import Rhone.Statistics.EValues.BallEnclosure

/-! # Ralph-Thornton-Kelleher branch-vs-site duality and branch betting e-processes -/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

namespace Rhone.Statistics.ARG.BranchSiteDuality

open Rhone.Probability
open Rhone.Statistics.DependenceBudget
open Rhone.Statistics.ObservationChannel
open Rhone.Statistics.EValues

section ArgFunctionals

structure ArgEdge (n : ℕ) where
  span : ℝ≥0
  branchLen : ℝ≥0
  clade : Fin n → Bool

def ArgEdge.weight {n : ℕ} (e : ArgEdge n) : ℝ≥0 :=
  e.span * e.branchLen

def cladeCount {n : ℕ} (c : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun i => c i = true).card

def ArgEdge.cladeSize {n : ℕ} (e : ArgEdge n) : ℕ :=
  cladeCount e.clade

abbrev ArgTable (n E : ℕ) := Fin E → ArgEdge n

lemma cladeCount_le {n : ℕ} (c : Fin n → Bool) : cladeCount c ≤ n := by
  simpa [cladeCount] using (Finset.card_filter_le (Finset.univ : Finset (Fin n))
    (fun i => c i = true))

noncomputable def piWeight (n : ℕ) (c : Fin n → Bool) : ℝ :=
  (2 * (cladeCount c : ℝ) * ((n - cladeCount c : ℕ) : ℝ)) /
    ((n : ℝ) * ((n - 1 : ℕ) : ℝ))

noncomputable def harmonicNumber (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.Ico 1 n, (1 : ℝ) / (k : ℝ)

noncomputable def tajimaNumeratorWeight (n : ℕ) (c : Fin n → Bool) : ℝ :=
  if 1 ≤ cladeCount c ∧ cladeCount c < n then
    piWeight n c - 1 / harmonicNumber n
  else 0

noncomputable def cladeFreq {n : ℕ} (pop : Finset (Fin n)) (c : Fin n → Bool) : ℝ :=
  ((pop.filter fun i => c i = true).card : ℝ) / (pop.card : ℝ)

noncomputable def pattersonF4Weight {n : ℕ}
    (popA popB popC popD : Finset (Fin n)) (c : Fin n → Bool) : ℝ :=
  (cladeFreq popA c - cladeFreq popB c) * (cladeFreq popC c - cladeFreq popD c)

noncomputable def abbaBabaWeight (c : Fin 4 → Bool) : ℝ :=
  (if c 0 = false ∧ c 1 = true ∧ c 2 = true ∧ c 3 = false then 1 else 0) -
    (if c 0 = true ∧ c 1 = false ∧ c 2 = true ∧ c 3 = false then 1 else 0)

theorem piWeight_nonneg (n : ℕ) (c : Fin n → Bool) : 0 ≤ piWeight n c := by
  unfold piWeight
  positivity

theorem piWeight_le_one (n : ℕ) (c : Fin n → Bool) : piWeight n c ≤ 1 := by
  unfold piWeight
  by_cases hn : n ≤ 1
  · have hden : ((n : ℝ) * ((n - 1 : ℕ) : ℝ)) = 0 := by
      have hsub : n - 1 = 0 := by omega
      simp [hsub]
    rw [hden, div_zero]
    exact zero_le_one
  · have hn2 : 2 ≤ n := by omega
    have hden_pos : (0 : ℝ) < (n : ℝ) * ((n - 1 : ℕ) : ℝ) := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
      exact mul_pos hn_pos hn1_pos
    rw [div_le_one hden_pos]
    have hk : cladeCount c ≤ n := cladeCount_le c
    have hcast : ((n - cladeCount c : ℕ) : ℝ) = (n : ℝ) - (cladeCount c : ℝ) := by
      exact Nat.cast_sub hk
    have hcast1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    rw [hcast, hcast1]
    nlinarith [sq_nonneg ((n : ℝ) - 2 * (cladeCount c : ℝ))]

theorem cladeFreq_mem_Icc {n : ℕ} (pop : Finset (Fin n)) (c : Fin n → Bool) :
    0 ≤ cladeFreq pop c ∧ cladeFreq pop c ≤ 1 := by
  unfold cladeFreq
  constructor
  · positivity
  · by_cases hcard : pop.card = 0
    · simp [hcard]
    · have hpos : (0 : ℝ) < (pop.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hcard
      rw [div_le_one hpos]
      exact_mod_cast Finset.card_filter_le pop (fun i => c i = true)

theorem abs_pattersonF4Weight_le_one {n : ℕ}
    (popA popB popC popD : Finset (Fin n)) (c : Fin n → Bool) :
    |pattersonF4Weight popA popB popC popD c| ≤ 1 := by
  unfold pattersonF4Weight
  rw [abs_mul]
  have hA := cladeFreq_mem_Icc popA c
  have hB := cladeFreq_mem_Icc popB c
  have hC := cladeFreq_mem_Icc popC c
  have hD := cladeFreq_mem_Icc popD c
  have h1 : |cladeFreq popA c - cladeFreq popB c| ≤ 1 :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have h2 : |cladeFreq popC c - cladeFreq popD c| ≤ 1 :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  calc
    |cladeFreq popA c - cladeFreq popB c| * |cladeFreq popC c - cladeFreq popD c|
      ≤ 1 * 1 := mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
    _ = 1 := one_mul 1

theorem abs_abbaBabaWeight_le_one (c : Fin 4 → Bool) :
    |abbaBabaWeight c| ≤ 1 := by
  unfold abbaBabaWeight
  cases hc0 : c 0 <;> cases hc1 : c 1 <;> cases hc2 : c 2 <;> cases hc3 : c 3 <;> norm_num

private lemma cladeFreq_singleton {n : ℕ} (i : Fin n) (c : Fin n → Bool) :
    cladeFreq {i} c = if c i = true then 1 else 0 := by
  unfold cladeFreq
  by_cases h : c i = true <;> simp [Finset.filter_singleton, h]

theorem abbaBabaWeight_eq_neg_pattersonF4_of_ancestral_outgroup (c : Fin 4 → Bool)
    (hO : c 3 = false) :
    abbaBabaWeight c = -pattersonF4Weight ({0} : Finset (Fin 4)) {1} {2} {3} c := by
  unfold abbaBabaWeight pattersonF4Weight
  simp only [cladeFreq_singleton, hO]
  cases c 0 <;> cases c 1 <;> cases c 2 <;> norm_num

theorem tajimaNumeratorWeight_zero_of_monomorphic {n : ℕ} (c : Fin n → Bool)
    (h : cladeCount c = 0 ∨ cladeCount c = n) :
    tajimaNumeratorWeight n c = 0 := by
  unfold tajimaNumeratorWeight
  rcases h with h0 | hn
  · simp [h0]
  · simp [hn]

noncomputable def branchStat {n E : ℕ} (f : (Fin n → Bool) → ℝ) (G : ArgTable n E) : ℝ :=
  ∑ e : Fin E, ((G e).span : ℝ) * ((G e).branchLen : ℝ) * f (G e).clade

noncomputable def branchSqWeight {n E : ℕ} (f : (Fin n → Bool) → ℝ) (G : ArgTable n E) : ℝ :=
  ∑ e : Fin E, ((G e).span : ℝ) * ((G e).branchLen : ℝ) * (f (G e).clade) ^ 2

noncomputable def siteStat {n E : ℕ} (f : (Fin n → Bool) → ℝ) (μ : ℝ)
    (G : ArgTable n E) (m : Fin E → ℕ) : ℝ :=
  (1 / μ) * ∑ e : Fin E, (m e : ℝ) * f (G e).clade

noncomputable def piBranch {n E : ℕ} (G : ArgTable n E) : ℝ :=
  branchStat (piWeight n) G

noncomputable def piSite {n E : ℕ} (μ : ℝ) (G : ArgTable n E) (m : Fin E → ℕ) : ℝ :=
  siteStat (piWeight n) μ G m

noncomputable def tajimaBranch {n E : ℕ} (G : ArgTable n E) : ℝ :=
  branchStat (tajimaNumeratorWeight n) G

noncomputable def tajimaSite {n E : ℕ} (μ : ℝ) (G : ArgTable n E) (m : Fin E → ℕ) : ℝ :=
  siteStat (tajimaNumeratorWeight n) μ G m

noncomputable def pattersonF4Branch {n E : ℕ}
    (popA popB popC popD : Finset (Fin n)) (G : ArgTable n E) : ℝ :=
  branchStat (pattersonF4Weight popA popB popC popD) G

noncomputable def pattersonF4Site {n E : ℕ}
    (popA popB popC popD : Finset (Fin n)) (μ : ℝ)
    (G : ArgTable n E) (m : Fin E → ℕ) : ℝ :=
  siteStat (pattersonF4Weight popA popB popC popD) μ G m

noncomputable def abbaBabaBranch {E : ℕ} (G : ArgTable 4 E) : ℝ :=
  branchStat abbaBabaWeight G

noncomputable def abbaBabaSite {E : ℕ} (μ : ℝ) (G : ArgTable 4 E) (m : Fin E → ℕ) : ℝ :=
  siteStat abbaBabaWeight μ G m

theorem branchSqWeight_nonneg {n E : ℕ} (f : (Fin n → Bool) → ℝ) (G : ArgTable n E) :
    0 ≤ branchSqWeight f G := by
  unfold branchSqWeight
  refine Finset.sum_nonneg fun e _ => ?_
  positivity

end ArgFunctionals

section BranchSiteDuality

noncomputable def mutationMeasure {n E : ℕ} (μ : ℝ≥0) (G : ArgTable n E) :
    Measure (Fin E → ℕ) :=
  Measure.pi (fun e => poissonMeasure (μ * (G e).weight))

instance mutationMeasure_isProbabilityMeasure {n E : ℕ} (μ : ℝ≥0) (G : ArgTable n E) :
    IsProbabilityMeasure (mutationMeasure μ G) := by
  unfold mutationMeasure
  infer_instance

private lemma siteStat_eq_weighted_sum {n E : ℕ} (f : (Fin n → Bool) → ℝ)
    (μ : ℝ) (G : ArgTable n E) (m : Fin E → ℕ) :
    siteStat f μ G m = ∑ e : Fin E, ((1 / μ) * f (G e).clade) * (m e : ℝ) := by
  unfold siteStat
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  ring

theorem siteStat_integrable {n E : ℕ} (f : (Fin n → Bool) → ℝ)
    (μ : ℝ≥0) (G : ArgTable n E) :
    Integrable (siteStat f (μ : ℝ) G) (mutationMeasure μ G) := by
  have hfun : siteStat f (μ : ℝ) G =
      fun m => ∑ e : Fin E, ((1 / (μ : ℝ)) * f (G e).clade) * (m e : ℝ) := by
    funext m
    exact siteStat_eq_weighted_sum f (μ : ℝ) G m
  rw [hfun]
  exact pi_poisson_integrable_weighted_count
    (fun e => μ * (G e).weight) (fun e => (1 / (μ : ℝ)) * f (G e).clade)

theorem siteStat_sq_integrable {n E : ℕ} (f : (Fin n → Bool) → ℝ)
    (μ : ℝ≥0) (G : ArgTable n E) :
    Integrable (fun m => (siteStat f (μ : ℝ) G m) ^ 2) (mutationMeasure μ G) := by
  have hfun : (fun m => (siteStat f (μ : ℝ) G m) ^ 2) =
      fun m => (∑ e : Fin E, ((1 / (μ : ℝ)) * f (G e).clade) * (m e : ℝ)) ^ 2 := by
    funext m
    rw [siteStat_eq_weighted_sum]
  rw [hfun]
  exact pi_poisson_integrable_weighted_count_sq
    (fun e => μ * (G e).weight) (fun e => (1 / (μ : ℝ)) * f (G e).clade)

theorem siteStat_condExpect_eq_branchStat {n E : ℕ} (f : (Fin n → Bool) → ℝ)
    (G : ArgTable n E) {μ : ℝ≥0} (hμ : 0 < (μ : ℝ)) :
    ∫ m, siteStat f (μ : ℝ) G m ∂(mutationMeasure μ G) = branchStat f G := by
  simp_rw [siteStat_eq_weighted_sum]
  unfold mutationMeasure
  rw [pi_poisson_integral_weighted_count]
  unfold branchStat
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [ArgEdge.weight, NNReal.coe_mul]
  field_simp [hμ.ne']

theorem siteStat_condSecondMoment_eq {n E : ℕ} (f : (Fin n → Bool) → ℝ)
    (G : ArgTable n E) {μ : ℝ≥0} (hμ : 0 < (μ : ℝ)) :
    ∫ m, (siteStat f (μ : ℝ) G m) ^ 2 ∂(mutationMeasure μ G) =
      (branchStat f G) ^ 2 + (1 / (μ : ℝ)) * branchSqWeight f G := by
  simp_rw [siteStat_eq_weighted_sum]
  unfold mutationMeasure
  rw [pi_poisson_integral_weighted_count_sq]
  have hfirst :
      (∑ e : Fin E, (1 / (μ : ℝ)) * f (G e).clade * ((μ * (G e).weight : ℝ≥0) : ℝ)) =
      branchStat f G := by
    unfold branchStat
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [ArgEdge.weight, NNReal.coe_mul]
    field_simp [hμ.ne']
  have hsecond :
      (∑ e : Fin E, ((1 / (μ : ℝ)) * f (G e).clade) ^ 2 * ((μ * (G e).weight : ℝ≥0) : ℝ)) =
      (1 / (μ : ℝ)) * branchSqWeight f G := by
    unfold branchSqWeight
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [ArgEdge.weight, NNReal.coe_mul]
    field_simp [hμ.ne']
  rw [hfirst, hsecond]

theorem siteStat_condSqDev_eq {n E : ℕ} (f : (Fin n → Bool) → ℝ)
    (G : ArgTable n E) {μ : ℝ≥0} (hμ : 0 < (μ : ℝ)) (c : ℝ) :
    ∫ m, (siteStat f (μ : ℝ) G m - c) ^ 2 ∂(mutationMeasure μ G) =
      (branchStat f G - c) ^ 2 + (1 / (μ : ℝ)) * branchSqWeight f G := by
  have hexp : (fun m => (siteStat f (μ : ℝ) G m - c) ^ 2) =
      fun m => (siteStat f (μ : ℝ) G m) ^ 2 - (2 * c) * siteStat f (μ : ℝ) G m + c ^ 2 := by
    funext m
    ring
  rw [hexp]
  have h1 : Integrable (fun m => (siteStat f (μ : ℝ) G m) ^ 2) (mutationMeasure μ G) :=
    siteStat_sq_integrable f μ G
  have h2 : Integrable (fun m => (2 * c) * siteStat f (μ : ℝ) G m) (mutationMeasure μ G) :=
    (siteStat_integrable f μ G).const_mul (2 * c)
  have h3 : Integrable (fun _ : Fin E → ℕ => c ^ 2) (mutationMeasure μ G) :=
    integrable_const (c ^ 2)
  have h12 : Integrable
      (fun m => (siteStat f (μ : ℝ) G m) ^ 2 - (2 * c) * siteStat f (μ : ℝ) G m)
      (mutationMeasure μ G) :=
    h1.sub h2
  rw [integral_add h12 h3, integral_sub h1 h2, integral_const_mul, integral_const,
    siteStat_condSecondMoment_eq f G hμ, siteStat_condExpect_eq_branchStat f G hμ]
  simp only [Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
  ring

theorem siteStat_condVar_eq {n E : ℕ} (f : (Fin n → Bool) → ℝ)
    (G : ArgTable n E) {μ : ℝ≥0} (hμ : 0 < (μ : ℝ)) :
    ∫ m, (siteStat f (μ : ℝ) G m - branchStat f G) ^ 2 ∂(mutationMeasure μ G) =
      (1 / (μ : ℝ)) * branchSqWeight f G := by
  rw [siteStat_condSqDev_eq f G hμ (branchStat f G)]
  ring

noncomputable def branchMean {ι : Type*} [Fintype ι] {n E : ℕ}
    (P : Law ι) (argOf : ι → ArgTable n E) (f : (Fin n → Bool) → ℝ) : ℝ :=
  rejection P (fun g => branchStat f (argOf g))

noncomputable def siteMean {ι : Type*} [Fintype ι] {n E : ℕ}
    (P : Law ι) (argOf : ι → ArgTable n E) (f : (Fin n → Bool) → ℝ) (μ : ℝ≥0) : ℝ :=
  ∑ g : ι, P.mass g * ∫ m, siteStat f (μ : ℝ) (argOf g) m ∂(mutationMeasure μ (argOf g))

noncomputable def branchVar {ι : Type*} [Fintype ι] {n E : ℕ}
    (P : Law ι) (argOf : ι → ArgTable n E) (f : (Fin n → Bool) → ℝ) : ℝ :=
  rejection P (fun g => (branchStat f (argOf g) - branchMean P argOf f) ^ 2)

noncomputable def siteVar {ι : Type*} [Fintype ι] {n E : ℕ}
    (P : Law ι) (argOf : ι → ArgTable n E) (f : (Fin n → Bool) → ℝ) (μ : ℝ≥0) : ℝ :=
  ∑ g : ι, P.mass g *
    ∫ m, (siteStat f (μ : ℝ) (argOf g) m - siteMean P argOf f μ) ^ 2
      ∂(mutationMeasure μ (argOf g))

theorem siteStat_expect_eq_branchStat_expect {ι : Type*} [Fintype ι] {n E : ℕ}
    (P : Law ι) (argOf : ι → ArgTable n E) (f : (Fin n → Bool) → ℝ)
    {μ : ℝ≥0} (hμ : 0 < (μ : ℝ)) :
    siteMean P argOf f μ = branchMean P argOf f := by
  unfold siteMean branchMean rejection
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [siteStat_condExpect_eq_branchStat f (argOf g) hμ]

theorem siteStat_var_eq_branchStat_var_add_mutationVar {ι : Type*} [Fintype ι] {n E : ℕ}
    (P : Law ι) (argOf : ι → ArgTable n E) (f : (Fin n → Bool) → ℝ)
    {μ : ℝ≥0} (hμ : 0 < (μ : ℝ)) :
    siteVar P argOf f μ =
      branchVar P argOf f + (1 / (μ : ℝ)) * rejection P (fun g => branchSqWeight f (argOf g)) := by
  unfold siteVar branchVar rejection
  simp_rw [siteStat_expect_eq_branchStat_expect P argOf f hμ,
    siteStat_condSqDev_eq f _ hμ (branchMean P argOf f), mul_add, Finset.sum_add_distrib]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  ring

theorem branchStat_var_le_siteStat_var {ι : Type*} [Fintype ι] {n E : ℕ}
    (P : Law ι) (argOf : ι → ArgTable n E) (f : (Fin n → Bool) → ℝ)
    {μ : ℝ≥0} (hμ : 0 < (μ : ℝ)) :
    branchVar P argOf f ≤ siteVar P argOf f μ := by
  rw [siteStat_var_eq_branchStat_var_add_mutationVar P argOf f hμ]
  have hnn : 0 ≤ (1 / (μ : ℝ)) * rejection P (fun g => branchSqWeight f (argOf g)) := by
    refine mul_nonneg (by positivity) ?_
    unfold rejection
    exact Finset.sum_nonneg fun g _ => mul_nonneg (P.nonneg g) (branchSqWeight_nonneg f (argOf g))
  linarith

theorem branchStat_var_lt_siteStat_var {ι : Type*} [Fintype ι] {n E : ℕ}
    (P : Law ι) (argOf : ι → ArgTable n E) (f : (Fin n → Bool) → ℝ)
    {μ : ℝ≥0} (hμ : 0 < (μ : ℝ))
    (hpos : ∃ (g : ι) (e : Fin E),
      0 < P.mass g ∧
      0 < ((argOf g e).span : ℝ) ∧
      0 < ((argOf g e).branchLen : ℝ) ∧
      f (argOf g e).clade ≠ 0) :
    branchVar P argOf f < siteVar P argOf f μ := by
  rw [siteStat_var_eq_branchStat_var_add_mutationVar P argOf f hμ]
  rcases hpos with ⟨g0, e0, hg0, hspan, hlen, hf⟩
  have hsq_pos : 0 < branchSqWeight f (argOf g0) := by
    unfold branchSqWeight
    refine Finset.sum_pos' (fun e _ => by positivity) ⟨e0, Finset.mem_univ e0, ?_⟩
    have hf2 : 0 < (f (argOf g0 e0).clade) ^ 2 := sq_pos_of_ne_zero hf
    positivity
  have hrej_pos : 0 < rejection P (fun g => branchSqWeight f (argOf g)) := by
    unfold rejection
    refine Finset.sum_pos'
      (fun g _ => mul_nonneg (P.nonneg g) (branchSqWeight_nonneg f (argOf g)))
      ⟨g0, Finset.mem_univ g0, mul_pos hg0 hsq_pos⟩
  have hexcess_pos : 0 < (1 / (μ : ℝ)) * rejection P (fun g => branchSqWeight f (argOf g)) :=
    mul_pos (by positivity) hrej_pos
  linarith

theorem piSite_condExpect_eq_piBranch {n E : ℕ} (G : ArgTable n E)
    {μ : ℝ≥0} (hμ : 0 < (μ : ℝ)) :
    ∫ m, piSite (μ : ℝ) G m ∂(mutationMeasure μ G) = piBranch G :=
  siteStat_condExpect_eq_branchStat (piWeight n) G hμ

theorem tajimaSite_condExpect_eq_tajimaBranch {n E : ℕ} (G : ArgTable n E)
    {μ : ℝ≥0} (hμ : 0 < (μ : ℝ)) :
    ∫ m, tajimaSite (μ : ℝ) G m ∂(mutationMeasure μ G) = tajimaBranch G :=
  siteStat_condExpect_eq_branchStat (tajimaNumeratorWeight n) G hμ

theorem pattersonF4Site_condExpect_eq_pattersonF4Branch {n E : ℕ}
    (popA popB popC popD : Finset (Fin n)) (G : ArgTable n E)
    {μ : ℝ≥0} (hμ : 0 < (μ : ℝ)) :
    ∫ m, pattersonF4Site popA popB popC popD (μ : ℝ) G m ∂(mutationMeasure μ G) =
      pattersonF4Branch popA popB popC popD G :=
  siteStat_condExpect_eq_branchStat (pattersonF4Weight popA popB popC popD) G hμ

theorem abbaBabaSite_condExpect_eq_abbaBabaBranch {E : ℕ} (G : ArgTable 4 E)
    {μ : ℝ≥0} (hμ : 0 < (μ : ℝ)) :
    ∫ m, abbaBabaSite (μ : ℝ) G m ∂(mutationMeasure μ G) = abbaBabaBranch G :=
  siteStat_condExpect_eq_branchStat abbaBabaWeight G hμ

theorem piBranch_var_lt_piSite_var {ι : Type*} [Fintype ι] {n E : ℕ}
    (P : Law ι) (argOf : ι → ArgTable n E) {μ : ℝ≥0} (hμ : 0 < (μ : ℝ))
    (hpos : ∃ (g : ι) (e : Fin E),
      0 < P.mass g ∧
      0 < ((argOf g e).span : ℝ) ∧
      0 < ((argOf g e).branchLen : ℝ) ∧
      piWeight n (argOf g e).clade ≠ 0) :
    branchVar P argOf (piWeight n) < siteVar P argOf (piWeight n) μ :=
  branchStat_var_lt_siteStat_var P argOf (piWeight n) hμ hpos

theorem tajimaBranch_var_lt_tajimaSite_var {ι : Type*} [Fintype ι] {n E : ℕ}
    (P : Law ι) (argOf : ι → ArgTable n E) {μ : ℝ≥0} (hμ : 0 < (μ : ℝ))
    (hpos : ∃ (g : ι) (e : Fin E),
      0 < P.mass g ∧
      0 < ((argOf g e).span : ℝ) ∧
      0 < ((argOf g e).branchLen : ℝ) ∧
      tajimaNumeratorWeight n (argOf g e).clade ≠ 0) :
    branchVar P argOf (tajimaNumeratorWeight n) <
      siteVar P argOf (tajimaNumeratorWeight n) μ :=
  branchStat_var_lt_siteStat_var P argOf (tajimaNumeratorWeight n) hμ hpos

theorem pattersonF4Branch_var_lt_pattersonF4Site_var {ι : Type*} [Fintype ι] {n E : ℕ}
    (popA popB popC popD : Finset (Fin n))
    (P : Law ι) (argOf : ι → ArgTable n E) {μ : ℝ≥0} (hμ : 0 < (μ : ℝ))
    (hpos : ∃ (g : ι) (e : Fin E),
      0 < P.mass g ∧
      0 < ((argOf g e).span : ℝ) ∧
      0 < ((argOf g e).branchLen : ℝ) ∧
      pattersonF4Weight popA popB popC popD (argOf g e).clade ≠ 0) :
    branchVar P argOf (pattersonF4Weight popA popB popC popD) <
      siteVar P argOf (pattersonF4Weight popA popB popC popD) μ :=
  branchStat_var_lt_siteStat_var P argOf (pattersonF4Weight popA popB popC popD) hμ hpos

theorem abbaBabaBranch_var_lt_abbaBabaSite_var {ι : Type*} [Fintype ι] {E : ℕ}
    (P : Law ι) (argOf : ι → ArgTable 4 E) {μ : ℝ≥0} (hμ : 0 < (μ : ℝ))
    (hpos : ∃ (g : ι) (e : Fin E),
      0 < P.mass g ∧
      0 < ((argOf g e).span : ℝ) ∧
      0 < ((argOf g e).branchLen : ℝ) ∧
      abbaBabaWeight (argOf g e).clade ≠ 0) :
    branchVar P argOf abbaBabaWeight < siteVar P argOf abbaBabaWeight μ :=
  branchStat_var_lt_siteStat_var P argOf abbaBabaWeight hμ hpos

theorem siteStat_excessVar_tendsto_zero {ι : Type*} [Fintype ι] {n E : ℕ}
    (P : Law ι) (argOf : ι → ArgTable n E) (f : (Fin n → Bool) → ℝ) :
    Tendsto (fun μ : ℝ≥0 => siteVar P argOf f μ - branchVar P argOf f) atTop (nhds 0) := by
  let C : ℝ := rejection P (fun g => branchSqWeight f (argOf g))
  have hcoe : Tendsto (fun μ : ℝ≥0 => (μ : ℝ)) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b =>
      ⟨⟨max b 0, le_max_right b 0⟩, fun μ hμ =>
        le_trans (le_max_left b 0) (NNReal.coe_le_coe.mpr hμ)⟩
  have hinv : Tendsto (fun μ : ℝ≥0 => (1 / (μ : ℝ)) * C) atTop (nhds 0) := by
    have h0 : Tendsto (fun μ : ℝ≥0 => (μ : ℝ)⁻¹ * C) atTop (nhds (0 * C)) :=
      (tendsto_inv_atTop_zero.comp hcoe).mul_const C
    simpa [one_div, zero_mul] using h0
  refine hinv.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ≥0)] with μ hμ
  have hμR : 0 < (μ : ℝ) := NNReal.coe_pos.mpr hμ
  rw [siteStat_var_eq_branchStat_var_add_mutationVar P argOf f hμR]
  dsimp only [C]
  ring

end BranchSiteDuality

section BranchBettingAndKellyDominance

def CompositeSymmetricNull {ι : Type*} [Fintype ι] (Z : ι → ℝ) : Set (Law ι) :=
  { P | rejection P Z = 0 }

noncomputable def branchF4BettingTestSupermartingale {ι : Type*} [Fintype ι]
    [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    (Z : ι → ℝ) (hZ : ∀ g, |Z g| ≤ 1)
    {P : Law ι} (hP : P ∈ CompositeSymmetricNull Z)
    {lam : ℝ} (hlam : |lam| ≤ 1) :
    TestSupermartingale (coordFiltration ι) (iidStreamMeasure P) :=
  bettingProcess_testSupermartingale P Z lam
    (fun g => one_add_mul_nonneg_of_abs_le_one hlam (hZ g))
    (by
      have hzero : rejection P Z = 0 := hP
      rw [hzero, mul_zero])

theorem branchF4Betting_composite_null_valid {ι : Type*} [Fintype ι]
    [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    (Z : ι → ℝ) (hZ : ∀ g, |Z g| ≤ 1)
    {P : Law ι} (hP : P ∈ CompositeSymmetricNull Z)
    {lam : ℝ} (hlam : |lam| ≤ 1) {α : ℝ} (hα : 0 < α) :
    (iidStreamMeasure P).real { ω | ∃ t : ℕ, 1 / α ≤ bettingProcess Z lam t ω } ≤ α :=
  supermartingale_anytime_ville (branchF4BettingTestSupermartingale Z hZ hP hlam) hα

theorem branchF4Betting_composite_null_stopped_valid {ι : Type*} [Fintype ι]
    [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    (Z : ι → ℝ) (hZ : ∀ g, |Z g| ≤ 1)
    {P : Law ι} (hP : P ∈ CompositeSymmetricNull Z)
    {lam : ℝ} (hlam : |lam| ≤ 1)
    (τ : (ℕ → ι) → ℕ) {α : ℝ} (hα : 0 < α) :
    (iidStreamMeasure P).real { ω | 1 / α ≤ bettingProcess Z lam (τ ω) ω } ≤ α :=
  supermartingale_anytime_ville_stopped (branchF4BettingTestSupermartingale Z hZ hP hlam) τ hα

theorem log_sub_le_linear_sub_quad {x y B : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hxB : x ≤ B) (hyB : y ≤ B) :
    Real.log y - Real.log x ≤ (y - x) / x - (y - x) ^ 2 / (2 * B ^ 2) := by
  have hBpos : 0 < B := lt_of_lt_of_le hx hxB
  let h : ℝ → ℝ := fun t =>
    Real.log t - Real.log x - (t - x) / x + (t - x) ^ 2 / (2 * B ^ 2)
  let h' : ℝ → ℝ := fun t =>
    (t - x) * (1 / B ^ 2 - 1 / (t * x))
  have hh_deriv : ∀ t : ℝ, 0 < t → HasDerivAt h (h' t) t := by
    intro t ht
    have hdlog : HasDerivAt (fun s => Real.log s - Real.log x) (1 / t) t := by
      simpa [one_div] using (Real.hasDerivAt_log ht.ne').sub_const (Real.log x)
    have hdlin : HasDerivAt (fun s => (s - x) / x) (1 / x) t := by
      simpa [one_div] using ((hasDerivAt_id t).sub_const x).div_const x
    have hdquad : HasDerivAt (fun s => (s - x) ^ 2 / (2 * B ^ 2)) ((t - x) / B ^ 2) t := by
      have hp : HasDerivAt (fun s => (s - x) ^ 2) (2 * (t - x)) t := by
        simpa [pow_one, mul_one] using ((hasDerivAt_id t).sub_const x).fun_pow 2
      convert hp.div_const (2 * B ^ 2) using 1
      have hB2 : B ^ 2 ≠ 0 := (sq_pos_of_pos hBpos).ne'
      field_simp [hB2]
    have hcomb := (hdlog.sub hdlin).add hdquad
    convert hcomb using 1
    have hB2 : B ^ 2 ≠ 0 := (sq_pos_of_pos hBpos).ne'
    dsimp only [h']
    field_simp [ht.ne', hx.ne', hB2]
    ring
  have hhx : h x = 0 := by simp [h]
  have hhy_le : h y ≤ 0 := by
    rcases lt_trichotomy y x with hyx | rfl | hxy
    · have hcont : ContinuousOn h (Set.Icc y x) := fun t ht =>
        (hh_deriv t (lt_of_lt_of_le hy ht.1)).continuousAt.continuousWithinAt
      have hdiff : ∀ t ∈ Set.Ioo y x, HasDerivAt h (h' t) t := fun t ht =>
        hh_deriv t (lt_trans hy ht.1)
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope h h' hyx hcont hdiff
      have hc_pos : 0 < c := lt_trans hy hc.1
      have hcx_le : c * x ≤ B ^ 2 := by
        rw [sq]
        exact mul_le_mul (hc.2.le.trans hxB) hxB hx.le hBpos.le
      have hfac_nonpos : 1 / B ^ 2 - 1 / (c * x) ≤ 0 := by
        have hinv : 1 / B ^ 2 ≤ 1 / (c * x) :=
          one_div_le_one_div_of_le (mul_pos hc_pos hx) hcx_le
        linarith
      have hc'_nonneg : 0 ≤ h' c :=
        mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hc.2.le) hfac_nonpos
      have hdiv_nonneg : 0 ≤ (h x - h y) / (x - y) := by rwa [← hslope]
      have hden : 0 < x - y := sub_pos.mpr hyx
      have hnum : 0 ≤ h x - h y := (div_nonneg_iff.mp hdiv_nonneg).elim
        (fun hm => hm.1) (fun hm => by linarith [hm.2])
      linarith [hhx]
    · simp [h]
    · have hcont : ContinuousOn h (Set.Icc x y) := fun t ht =>
        (hh_deriv t (lt_of_lt_of_le hx ht.1)).continuousAt.continuousWithinAt
      have hdiff : ∀ t ∈ Set.Ioo x y, HasDerivAt h (h' t) t := fun t ht =>
        hh_deriv t (lt_trans hx ht.1)
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope h h' hxy hcont hdiff
      have hc_pos : 0 < c := lt_trans hx hc.1
      have hcx_le : c * x ≤ B ^ 2 := by
        rw [sq]
        exact mul_le_mul (hc.2.le.trans hyB) hxB hx.le hBpos.le
      have hfac_nonpos : 1 / B ^ 2 - 1 / (c * x) ≤ 0 := by
        have hinv : 1 / B ^ 2 ≤ 1 / (c * x) :=
          one_div_le_one_div_of_le (mul_pos hc_pos hx) hcx_le
        linarith
      have hc'_nonpos : h' c ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hc.1.le) hfac_nonpos
      have hdiv_nonpos : (h y - h x) / (y - x) ≤ 0 := by rwa [← hslope]
      have hden : 0 < y - x := sub_pos.mpr hxy
      have hnum : h y - h x ≤ 0 := (div_nonpos_iff.mp hdiv_nonpos).elim
        (fun hm => by linarith [hm.2]) (fun hm => hm.1)
      linarith [hhx]
  dsimp only [h] at hhy_le
  linarith

private lemma rejection_pushforward_eq_sum {ι Y : Type*} [Fintype ι] [Fintype Y]
    (P : Law ι) (K : ι → Law Y) (φ : Y → ℝ) :
    rejection (pushforward P K) φ = ∑ g : ι, P.mass g * rejection (K g) φ := by
  unfold rejection pushforward
  dsimp only
  simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

private lemma law_exists_pos_mass {X : Type*} [Fintype X] (Q : Law X) :
    ∃ x : X, 0 < Q.mass x := by
  by_contra h
  push Not at h
  have hzero : ∑ x : X, Q.mass x = 0 :=
    Finset.sum_eq_zero fun x _ => le_antisymm (h x) (Q.nonneg x)
  linarith [Q.total]

theorem site_kelly_le_branch_kelly_sub_condVar {ι Y : Type*} [Fintype ι] [Fintype Y]
    (P : Law ι) (K : ι → Law Y) (Z : ι → ℝ) (S : Y → ℝ)
    {lam M B : ℝ}
    (hunbiased : ∀ g, rejection (K g) S = Z g)
    (hS : ∀ y, |S y| ≤ M)
    (hpos : ∀ y, 0 < 1 + lam * S y)
    (hB : 1 + |lam| * M ≤ B) :
    rejection (pushforward P K) (fun y => Real.log (1 + lam * S y)) ≤
      rejection P (fun g => Real.log (1 + lam * Z g)) -
        (lam ^ 2 / (2 * B ^ 2)) *
          ∑ g : ι, P.mass g * rejection (K g) (fun y => (S y - Z g) ^ 2) := by
  have hpt : ∀ g : ι,
      rejection (K g) (fun y => Real.log (1 + lam * S y)) ≤
        Real.log (1 + lam * Z g) -
          (lam ^ 2 / (2 * B ^ 2)) * rejection (K g) (fun y => (S y - Z g) ^ 2) := by
    intro g
    have hmean_eq : 1 + lam * Z g = rejection (K g) (fun y => 1 + lam * S y) := by
      rw [rejection_const_add_mul, hunbiased g]
    have hx_pos : 0 < 1 + lam * Z g := by
      rw [hmean_eq]
      unfold rejection
      obtain ⟨y0, hy0⟩ := law_exists_pos_mass (K g)
      exact Finset.sum_pos'
        (fun y _ => mul_nonneg ((K g).nonneg y) (hpos y).le)
        ⟨y0, Finset.mem_univ y0, mul_pos hy0 (hpos y0)⟩
    have hy_le : ∀ y : Y, 1 + lam * S y ≤ B := by
      intro y
      have hmul : lam * S y ≤ |lam| * M := by
        calc
          lam * S y ≤ |lam * S y| := le_abs_self _
          _ = |lam| * |S y| := abs_mul lam (S y)
          _ ≤ |lam| * M := mul_le_mul_of_nonneg_left (hS y) (abs_nonneg lam)
      linarith
    have hx_le : 1 + lam * Z g ≤ B := by
      rw [hmean_eq]
      unfold rejection
      calc
        ∑ y : Y, (K g).mass y * (1 + lam * S y)
          ≤ ∑ y : Y, (K g).mass y * B :=
              Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hy_le y) ((K g).nonneg y)
        _ = (∑ y : Y, (K g).mass y) * B := (Finset.sum_mul ..).symm
        _ = B := by rw [(K g).total, one_mul]
    have hterm : ∀ y : Y,
        Real.log (1 + lam * S y) ≤
          Real.log (1 + lam * Z g) +
            (lam / (1 + lam * Z g)) * (S y - Z g) -
            (lam ^ 2 / (2 * B ^ 2)) * (S y - Z g) ^ 2 := by
      intro y
      have hlog := log_sub_le_linear_sub_quad hx_pos (hpos y) hx_le (hy_le y)
      have halg1 : ((1 + lam * S y) - (1 + lam * Z g)) / (1 + lam * Z g) =
          (lam / (1 + lam * Z g)) * (S y - Z g) := by
        ring
      have halg2 : ((1 + lam * S y) - (1 + lam * Z g)) ^ 2 / (2 * B ^ 2) =
          (lam ^ 2 / (2 * B ^ 2)) * (S y - Z g) ^ 2 := by
        ring
      rw [halg1, halg2] at hlog
      linarith
    have hlin_zero :
        ∑ y : Y, (K g).mass y * ((lam / (1 + lam * Z g)) * (S y - Z g)) = 0 := by
      have hrew :
          ∑ y : Y, (K g).mass y * ((lam / (1 + lam * Z g)) * (S y - Z g)) =
          (lam / (1 + lam * Z g)) * (rejection (K g) S - (∑ y : Y, (K g).mass y) * Z g) := by
        unfold rejection
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        ring
      rw [hrew, hunbiased g, (K g).total, one_mul, sub_self, mul_zero]
    unfold rejection
    calc
      ∑ y : Y, (K g).mass y * Real.log (1 + lam * S y)
        ≤ ∑ y : Y, (K g).mass y *
            (Real.log (1 + lam * Z g) +
              (lam / (1 + lam * Z g)) * (S y - Z g) -
              (lam ^ 2 / (2 * B ^ 2)) * (S y - Z g) ^ 2) :=
          Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hterm y) ((K g).nonneg y)
      _ = (∑ y : Y, (K g).mass y * Real.log (1 + lam * Z g)) +
          (∑ y : Y, (K g).mass y * ((lam / (1 + lam * Z g)) * (S y - Z g))) -
          (∑ y : Y, (K g).mass y * ((lam ^ 2 / (2 * B ^ 2)) * (S y - Z g) ^ 2)) := by
          rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun y _ => ?_
          ring
      _ = Real.log (1 + lam * Z g) -
            (lam ^ 2 / (2 * B ^ 2)) * ∑ y : Y, (K g).mass y * (S y - Z g) ^ 2 := by
          rw [← Finset.sum_mul, (K g).total, one_mul, hlin_zero, add_zero]
          congr 1
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => ?_
          ring
  rw [rejection_pushforward_eq_sum]
  calc
    ∑ g : ι, P.mass g * rejection (K g) (fun y => Real.log (1 + lam * S y))
      ≤ ∑ g : ι, P.mass g *
          (Real.log (1 + lam * Z g) -
            (lam ^ 2 / (2 * B ^ 2)) * rejection (K g) (fun y => (S y - Z g) ^ 2)) :=
        Finset.sum_le_sum fun g _ => mul_le_mul_of_nonneg_left (hpt g) (P.nonneg g)
    _ = rejection P (fun g => Real.log (1 + lam * Z g)) -
          (lam ^ 2 / (2 * B ^ 2)) *
            ∑ g : ι, P.mass g * rejection (K g) (fun y => (S y - Z g) ^ 2) := by
        unfold rejection
        simp_rw [mul_sub, Finset.sum_sub_distrib]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun g _ => ?_
        ring

theorem branchBetting_kelly_gt_siteBetting_kelly {ι Y : Type*} [Fintype ι] [Fintype Y]
    (P : Law ι) (K : ι → Law Y) (Z : ι → ℝ) (S : Y → ℝ)
    {lam M B : ℝ}
    (hunbiased : ∀ g, rejection (K g) S = Z g)
    (hS : ∀ y, |S y| ≤ M)
    (hpos : ∀ y, 0 < 1 + lam * S y)
    (hB : 1 + |lam| * M ≤ B) (hBpos : 0 < B)
    (hlam : lam ≠ 0)
    (hvar : ∃ g y, 0 < P.mass g ∧ 0 < (K g).mass y ∧ S y ≠ Z g) :
    rejection (pushforward P K) (fun y => Real.log (1 + lam * S y)) <
      rejection P (fun g => Real.log (1 + lam * Z g)) := by
  have hgap := site_kelly_le_branch_kelly_sub_condVar P K Z S hunbiased hS hpos hB
  rcases hvar with ⟨g0, y0, hg0, hy0, hne⟩
  have hcond_pos : 0 < rejection (K g0) (fun y => (S y - Z g0) ^ 2) := by
    unfold rejection
    refine Finset.sum_pos'
      (fun y _ => mul_nonneg ((K g0).nonneg y) (sq_nonneg _))
      ⟨y0, Finset.mem_univ y0, mul_pos hy0 (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))⟩
  have hsum_pos : 0 < ∑ g : ι, P.mass g * rejection (K g) (fun y => (S y - Z g) ^ 2) := by
    refine Finset.sum_pos' (fun g _ => ?_) ⟨g0, Finset.mem_univ g0, mul_pos hg0 hcond_pos⟩
    refine mul_nonneg (P.nonneg g) ?_
    unfold rejection
    exact Finset.sum_nonneg fun y _ => mul_nonneg ((K g).nonneg y) (sq_nonneg _)
  have hcoef_pos : 0 < lam ^ 2 / (2 * B ^ 2) :=
    div_pos (sq_pos_of_ne_zero hlam) (by positivity)
  have hpen_pos :
      0 < (lam ^ 2 / (2 * B ^ 2)) *
        ∑ g : ι, P.mass g * rejection (K g) (fun y => (S y - Z g) ^ 2) :=
    mul_pos hcoef_pos hsum_pos
  linarith

noncomputable def finiteMuSiteKernel {ι : Type*} (Z : ι → ℝ) (hZ : ∀ g, |Z g| ≤ 1)
    (L μ : ℝ) (hL : 0 < L) (hμ : 0 < μ) (g : ι) : Law (Fin 3) where
  mass := fun y =>
    if y = 0 then Real.exp (-(μ * L))
    else if y = 1 then (1 - Real.exp (-(μ * L))) * ((1 + Z g) / 2)
    else (1 - Real.exp (-(μ * L))) * ((1 - Z g) / 2)
  nonneg := fun y => by
    have hp0_lt : Real.exp (-(μ * L)) < 1 :=
      Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos hμ hL))
    have hZlo : -1 ≤ Z g := (abs_le.mp (hZ g)).1
    have hZhi : Z g ≤ 1 := (abs_le.mp (hZ g)).2
    split_ifs
    · exact (Real.exp_pos _).le
    · exact mul_nonneg (by linarith) (by linarith)
    · exact mul_nonneg (by linarith) (by linarith)
  total := by
    rw [Fin.sum_univ_three]
    change Real.exp (-(μ * L)) +
      (1 - Real.exp (-(μ * L))) * ((1 + Z g) / 2) +
      (1 - Real.exp (-(μ * L))) * ((1 - Z g) / 2) = 1
    ring

noncomputable def finiteMuSiteScore (L μ : ℝ) : Fin 3 → ℝ :=
  fun y =>
    if y = 0 then 0
    else if y = 1 then 1 / (1 - Real.exp (-(μ * L)))
    else -(1 / (1 - Real.exp (-(μ * L))))

noncomputable def finiteMuUnrescaledSiteScore : Fin 3 → ℝ :=
  fun y => if y = 0 then 0 else if y = 1 then 1 else -1

theorem finiteMuSiteKernel_unbiased {ι : Type*} (Z : ι → ℝ) (hZ : ∀ g, |Z g| ≤ 1)
    (L μ : ℝ) (hL : 0 < L) (hμ : 0 < μ) (g : ι) :
    rejection (finiteMuSiteKernel Z hZ L μ hL hμ g) (finiteMuSiteScore L μ) = Z g := by
  have hp1_pos : 0 < 1 - Real.exp (-(μ * L)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos hμ hL)))
  unfold rejection finiteMuSiteKernel finiteMuSiteScore
  rw [Fin.sum_univ_three]
  simp only [↓reduceIte, Fin.isValue, Fin.reduceEq]
  field_simp [hp1_pos.ne']
  ring

theorem branchF4_kelly_gt_finiteMu_site_kelly {ι : Type*} [Fintype ι]
    (P : Law ι) (Z : ι → ℝ) (hZ : ∀ g, |Z g| ≤ 1)
    (L μ : ℝ) (hL : 0 < L) (hμ : 0 < μ)
    {lam : ℝ} (hlam_ne : lam ≠ 0) (hlam_lt : |lam| < 1 - Real.exp (-(μ * L))) :
    rejection (pushforward P (finiteMuSiteKernel Z hZ L μ hL hμ))
        (fun y => Real.log (1 + lam * finiteMuSiteScore L μ y)) <
      rejection P (fun g => Real.log (1 + lam * Z g)) := by
  have hp0_pos : 0 < Real.exp (-(μ * L)) := Real.exp_pos _
  have hp1_pos : 0 < 1 - Real.exp (-(μ * L)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos hμ hL)))
  let M : ℝ := 1 / (1 - Real.exp (-(μ * L)))
  have hM_pos : 0 < M := one_div_pos.mpr hp1_pos
  have hS : ∀ y : Fin 3, |finiteMuSiteScore L μ y| ≤ M := by
    intro y
    fin_cases y
    · change |(0 : ℝ)| ≤ M
      simpa using hM_pos.le
    · change |1 / (1 - Real.exp (-(μ * L)))| ≤ M
      rw [abs_of_pos hM_pos]
    · change |-(1 / (1 - Real.exp (-(μ * L))))| ≤ M
      rw [abs_neg, abs_of_pos hM_pos]
  have hpos : ∀ y : Fin 3, 0 < 1 + lam * finiteMuSiteScore L μ y := by
    intro y
    have hprod : |lam * finiteMuSiteScore L μ y| < 1 := by
      rw [abs_mul]
      calc
        |lam| * |finiteMuSiteScore L μ y|
          ≤ |lam| * M := mul_le_mul_of_nonneg_left (hS y) (abs_nonneg lam)
        _ < (1 - Real.exp (-(μ * L))) * M := mul_lt_mul_of_pos_right hlam_lt hM_pos
        _ = 1 := by
            dsimp only [M]
            field_simp [hp1_pos.ne']
    linarith [(abs_lt.mp hprod).1]
  have hB : 1 + |lam| * M ≤ 2 := by
    have hmul : |lam| * M ≤ 1 := by
      have hlt : |lam| * M < (1 - Real.exp (-(μ * L))) * M :=
        mul_lt_mul_of_pos_right hlam_lt hM_pos
      have heq : (1 - Real.exp (-(μ * L))) * M = 1 := by
        dsimp only [M]
        field_simp [hp1_pos.ne']
      linarith
    linarith
  have hvar : ∃ g y, 0 < P.mass g ∧ 0 < (finiteMuSiteKernel Z hZ L μ hL hμ g).mass y ∧
      finiteMuSiteScore L μ y ≠ Z g := by
    obtain ⟨g0, hg0⟩ := law_exists_pos_mass P
    by_cases hZg : Z g0 = 0
    · refine ⟨g0, 1, hg0, ?_, ?_⟩
      · change 0 < (1 - Real.exp (-(μ * L))) * ((1 + Z g0) / 2)
        rw [hZg]
        linarith
      · change 1 / (1 - Real.exp (-(μ * L))) ≠ Z g0
        rw [hZg]
        exact hM_pos.ne'
    · refine ⟨g0, 0, hg0, ?_, ?_⟩
      · exact hp0_pos
      · change (0 : ℝ) ≠ Z g0
        exact Ne.symm hZg
  exact branchBetting_kelly_gt_siteBetting_kelly P (finiteMuSiteKernel Z hZ L μ hL hμ) Z
    (finiteMuSiteScore L μ) (finiteMuSiteKernel_unbiased Z hZ L μ hL hμ)
    hS hpos hB (by norm_num) hlam_ne hvar

theorem branchF4_kelly_gt_finiteMu_unrescaled_site_kelly {ι : Type*} [Fintype ι]
    (P : Law ι) (Z : ι → ℝ) (hZ : ∀ g, |Z g| ≤ 1)
    (L μ : ℝ) (hL : 0 < L) (hμ : 0 < μ)
    {lam : ℝ} (hlam_ne : lam ≠ 0) (hlam_lt : |lam| < 1) :
    let p1 := 1 - Real.exp (-(μ * L))
    rejection (pushforward P (finiteMuSiteKernel Z hZ L μ hL hμ))
        (fun y => Real.log (1 + lam * finiteMuUnrescaledSiteScore y)) <
      rejection P (fun g => Real.log (1 + (lam * p1) * Z g)) := by
  intro p1
  have hp1_pos : 0 < p1 :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos hμ hL)))
  have hlam'_ne : lam * p1 ≠ 0 := mul_ne_zero hlam_ne hp1_pos.ne'
  have hlam'_lt : |lam * p1| < p1 := by
    rw [abs_mul, abs_of_pos hp1_pos]
    simpa [one_mul] using mul_lt_mul_of_pos_right hlam_lt hp1_pos
  have heq : (fun y : Fin 3 => Real.log (1 + lam * finiteMuUnrescaledSiteScore y)) =
      fun y : Fin 3 => Real.log (1 + (lam * p1) * finiteMuSiteScore L μ y) := by
    funext y
    fin_cases y
    · change Real.log (1 + lam * 0) = Real.log (1 + (lam * p1) * 0)
      ring_nf
    · change Real.log (1 + lam * 1) = Real.log (1 + (lam * p1) * (1 / p1))
      congr 1
      field_simp [hp1_pos.ne']
    · change Real.log (1 + lam * (-1)) = Real.log (1 + (lam * p1) * -(1 / p1))
      congr 1
      field_simp [hp1_pos.ne']
  rw [heq]
  exact branchF4_kelly_gt_finiteMu_site_kelly P Z hZ L μ hL hμ hlam'_ne hlam'_lt

end BranchBettingAndKellyDominance

section ComputableBranchWitnesses

def evalBranchF4BettingRat (lam : ℚ) (scores : List ℚ) : RatInterval :=
  evalBettingWealthRat (scores.map fun z => (lam, RatInterval.point z))

theorem evalBranchF4BettingRat_mem (lam : ℚ) (scores : List ℚ) :
    (evalBranchF4BettingRat lam scores).containsReal
      (scores.map fun (z : ℚ) => 1 + (lam : ℝ) * (z : ℝ)).prod := by
  unfold evalBranchF4BettingRat
  have hzip :
      List.zipWith (fun p z => 1 + (p.1 : ℝ) * z)
        (scores.map fun z => (lam, RatInterval.point z))
        (scores.map fun (z : ℚ) => (z : ℝ)) =
      scores.map fun (z : ℚ) => 1 + (lam : ℝ) * (z : ℝ) := by
    induction scores with
    | nil => rfl
    | cons z rest ih => simp only [List.map_cons, List.zipWith_cons_cons, ih]
  rw [← hzip]
  clear hzip
  apply evalBettingWealthRat_mem
  induction scores with
  | nil => exact List.Forall₂.nil
  | cons z rest ih => exact List.Forall₂.cons (RatInterval.point_mem z) ih

theorem evalBranchF4BettingRat_ofFn_mem {L : ℕ} (lam : ℚ) (scores : Fin L → ℚ) :
    (evalBranchF4BettingRat lam (List.ofFn scores)).containsReal
      (∏ t : Fin L, (1 + (lam : ℝ) * (scores t : ℝ))) := by
  unfold evalBranchF4BettingRat
  rw [List.map_ofFn]
  exact evalBettingWealthRat_ofFn_mem
    (fun t => (lam, RatInterval.point (scores t)))
    (fun t => (scores t : ℝ))
    (fun t => RatInterval.point_mem (scores t))

def branchStatRat (edges : List (ℚ × ℚ × ℚ)) : ℚ :=
  (edges.map fun e => e.1 * e.2.1 * e.2.2).sum

def branchSqWeightRat (edges : List (ℚ × ℚ × ℚ)) : ℚ :=
  (edges.map fun e => e.1 * e.2.1 * e.2.2 ^ 2).sum

def branchVarRat (dist : List (ℚ × List (ℚ × ℚ × ℚ))) : ℚ :=
  let mean := (dist.map fun p => p.1 * branchStatRat p.2).sum
  (dist.map fun p => p.1 * (branchStatRat p.2 - mean) ^ 2).sum

def siteVarRat (μ : ℚ) (dist : List (ℚ × List (ℚ × ℚ × ℚ))) : ℚ :=
  branchVarRat dist + (1 / μ) * (dist.map fun p => p.1 * branchSqWeightRat p.2).sum

def evalKellyStepLogRat (n : ℕ) (lam z : ℚ) (hpos : 0 < 1 + lam * z) : RatInterval :=
  (RatInterval.point (1 + lam * z)).logEnclose n hpos

theorem evalKellyStepLogRat_mem (n : ℕ) (lam z : ℚ) (hpos : 0 < 1 + lam * z) :
    (evalKellyStepLogRat n lam z hpos).containsReal (Real.log (1 + (lam : ℝ) * (z : ℝ))) := by
  have hpt : (RatInterval.point (1 + lam * z)).containsReal (1 + (lam : ℝ) * (z : ℝ)) := by
    simpa [Rat.cast_add, Rat.cast_mul, Rat.cast_one] using RatInterval.point_mem (1 + lam * z)
  exact RatInterval.logEnclose_mem n hpos hpt

theorem witness_branchF4_betting_rejects_introgression :
    decideConfidenceSetRejectionRatChecked (1 / 20) (1 / 100)
      (evalBranchF4BettingRat (1 / 2)
        [3 / 4, 3 / 4, 1 / 2, 3 / 4, 3 / 4, -(1 / 4),
         3 / 4, 3 / 4, 3 / 4, 1 / 2, 3 / 4, 3 / 4, 3 / 4]) = true := by
  decide +kernel

theorem witness_branch_vs_site_variance_reduction :
    let dist : List (ℚ × List (ℚ × ℚ × ℚ)) :=
      [ (3 / 4, [(1, 1 / 2, 1)]),
        (1 / 4, [(1, 1 / 4, -1)]) ]
    let branchKelly : RatInterval :=
      RatInterval.convexComb
        [ (3 / 4, evalKellyStepLogRat 3 (1 / 4) (1 / 2) (by norm_num)),
          (1 / 4, evalKellyStepLogRat 3 (1 / 4) (-(1 / 4)) (by norm_num)) ]
    let siteKelly : RatInterval :=
      RatInterval.convexComb
        [ (1 / 2, evalKellyStepLogRat 3 (1 / 4) 0 (by norm_num)),
          (21 / 64, evalKellyStepLogRat 3 (1 / 4) 2 (by norm_num)),
          (11 / 64, evalKellyStepLogRat 3 (1 / 4) (-2) (by norm_num)) ]
    branchVarRat dist < siteVarRat 1 dist ∧ siteKelly.hi < branchKelly.lo := by
  decide +kernel

end ComputableBranchWitnesses

end Rhone.Statistics.ARG.BranchSiteDuality
