/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.TwoLocus.RareMutationNonfavored
public import Rhone.Coalescent.TwoLocusStationaryUniqueness
public import Mathlib.MeasureTheory.Measure.Prokhorov

/-! # Stationary marker laws on the fixed faces in the rare mutation limit -/

@[expose] public section

namespace Rhone.Coalescent

open MeasureTheory MvPolynomial Diffusion Set Filter Topology Finset
open scoped ENNReal

variable {KA KB : ℕ} {θB ρ σ : ℝ} {πA : Fin KA → ℝ} {πB : Fin KB → ℝ}
variable {i₀ : Fin KA} {ν : Measure (gameteSimplex KA KB)}

local notation "G" => Fin KA × Fin KB
local notation "S" => gameteSimplex KA KB
local notation "Poly" => MvPolynomial G ℝ
local notation "L" => twoLocusGenerator 0 θB ρ πA πB i₀ σ

theorem eval_twoLocusGenerator_fixedAFace_eq_neutral
    {a : Fin KA} (x : S) (hx : x ∈ twoLocusFixedAFace a) (f : Poly) :
    eval x.val (L f) = eval x.val
      (twoLocusGenerator 1 θB 0 (fun i => if i = a then 1 else 0) πB i₀ 0 f) := by
  classical
  have hB (j : Fin KB) : eval x.val (margB (KA := KA) j) = x.val (a, j) := by
    simp only [margB, map_sum, eval_X]
    exact sum_eq_single a (fun i _ hi => hx i hi j) (fun h => (h (mem_univ a)).elim)
  simp only [eval_twoLocusGenerator_eq_sum]
  congr 1
  apply sum_congr rfl
  intro g _
  obtain ⟨i, j⟩ := g
  have hA := marginalA_value_on_fixedAFace x hx i
  have hI := marginalA_value_on_fixedAFace x hx i₀
  simp only [twoLocusDrift, neutralDrift, map_add, map_mul, map_sub, eval_C, eval_X, hA, hI, hB,
    zero_mul, zero_add, add_zero, one_mul]
  by_cases hi : i = a
  · subst i
    simp only [eq_self, ite_true, one_mul, sub_self, mul_zero, add_zero, zero_add, eq_comm]
  · simp [hi, hx i hi j]

private theorem eval_twoLocusGenerator_mul_margA_on_fixedAFace
    (hπB : ∑ j, πB j = 1) (a : Fin KA) (f : Poly)
    {b : Fin KA} (x : S) (hx : x ∈ twoLocusFixedAFace b) :
    eval x.val (L (margA a * f)) = eval x.val (margA a) * eval x.val (L f) := by
  rw [eval_twoLocusGenerator_mul]
  have hD (g : G) : x.val g * eval x.val (pderiv g (margA a)) =
      x.val g * eval x.val (margA a) := by
    rcases g with ⟨i, j⟩
    rw [pderiv_margA, marginalA_value_on_fixedAFace x hx a]
    by_cases hi : i = b
    · subst i
      by_cases h : a = b
      · subst a
        simp
      · simp [h, Ne.symm h]
    · simp [hx i hi j]
  have hA : eval x.val (L (margA a)) = 0 := by
    rw [eval_twoLocusGenerator_margA_zero_mutation hπB a x,
      marginalA_value_on_fixedAFace x hx a, marginalA_value_on_fixedAFace x hx i₀]
    by_cases h : a = b
    · subst a
      simp [eq_comm]
    · simp [h]
  have htot : ∑ g, x.val g = 1 := x.property.2
  simp only [hD, hA, mul_zero, add_zero]
  have hsum : (∑ g, x.val g * eval x.val (margA a)) = eval x.val (margA a) := by
    rw [← sum_mul, htot, one_mul]
  have hsum' : (∑ g, x.val g * eval x.val (margA a) * eval x.val (pderiv g f)) =
      eval x.val (margA a) * ∑ g, x.val g * eval x.val (pderiv g f) := by
    rw [mul_sum]
    exact sum_congr rfl fun g _ => by ring
  rw [hsum, hsum', sub_self, mul_zero, add_zero]

theorem integral_twoLocusGenerator_restrict_fixedAFace_eq_zero
    (hν : IsStationaryLaw 0 θB ρ πA πB i₀ σ ν) (hπB : ∑ j, πB j = 1)
    (a : Fin KA) (f : Poly) :
    (∫ x : S, eval x.val (L f) ∂(ν.restrict (twoLocusFixedAFace a))) = 0 := by
  let F := twoLocusFixedAFace (KB := KB) a
  let φ (x : S) := eval x.val (L f)
  have hF : MeasurableSet F := (isClosed_twoLocusFixedAFace a).measurableSet
  have h := hν.2 (margA a * f)
  rw [← integral_indicator hF]
  refine (integral_congr_ae ?_).trans h
  filter_upwards [stationaryLaw_fixedAFace_ae_of_zero_mutation hν hπB] with x hx
  obtain ⟨b, hb⟩ := hx
  rw [eval_twoLocusGenerator_mul_margA_on_fixedAFace hπB a f x hb,
    marginalA_value_on_fixedAFace x hb a]
  by_cases hab : a = b
  · subst b
    rw [indicator_of_mem (show x ∈ F from hb), ite_eq_left rfl, one_mul]
  · have hn : x ∉ F := fun h => (Set.disjoint_left.1 (disjoint_twoLocusFixedAFace hab)) h hb
    rw [indicator_of_notMem hn, ite_eq_right hab, zero_mul]

theorem unique_polynomial_stationaryLaw_on_fixedAFace
    {ν' : Measure S} (a : Fin KA) (hθB : 0 < θB) (hπB : ∑ j, πB j = 1)
    (hν : IsStationaryLaw 0 θB ρ πA πB i₀ σ ν)
    (hν' : IsStationaryLaw 0 θB ρ πA πB i₀ σ ν')
    (hA : ∀ᵐ x ∂ν, x ∈ twoLocusFixedAFace a)
    (hA' : ∀ᵐ x ∂ν', x ∈ twoLocusFixedAFace a) : ν = ν' := by
  classical
  let p (i : Fin KA) : ℝ := if i = a then 1 else 0
  have hp : ∑ i, p i = 1 := by simp [p]
  have convertLaw (μ : Measure S) (hμ : IsStationaryLaw 0 θB ρ πA πB i₀ σ μ)
      (hs : ∀ᵐ x ∂μ, x ∈ twoLocusFixedAFace a) : IsStationaryLaw 1 θB 0 p πB i₀ 0 μ := by
    refine ⟨hμ.1, fun f => ?_⟩
    exact (integral_congr_ae (hs.mono fun x hx =>
      (eval_twoLocusGenerator_fixedAFace_eq_neutral x hx f).symm)).trans (hμ.2 f)
  exact Diffusion.IsStationaryLaw.eq_of_zero zero_lt_one hθB le_rfl hp hπB
    (convertLaw ν hν hA) (convertLaw ν' hν' hA')

noncomputable def twoLocusRareLocusAWeight (πA : Fin KA → ℝ) (i₀ : Fin KA) (σ : ℝ)
    (a : Fin KA) : ℝ :=
  (if a = i₀ then πA a * Real.exp σ else πA a) /
    (1 - πA i₀ + πA i₀ * Real.exp σ)

private theorem eq_sum_fixedAFace_restrict
    (hν : IsStationaryLaw 0 θB ρ πA πB i₀ σ ν) (hπB : ∑ j, πB j = 1) :
    ν = ∑ a : Fin KA, ν.restrict (twoLocusFixedAFace a) := by
  let F (a : Fin KA) := twoLocusFixedAFace (KB := KB) a
  have hF (a : Fin KA) : MeasurableSet (F a) := (isClosed_twoLocusFixedAFace a).measurableSet
  have hCover : ∀ᵐ x ∂ν, x ∈ ⋃ a, F a :=
    (stationaryLaw_fixedAFace_ae_of_zero_mutation hν hπB).mono fun _ hx => mem_iUnion.2 hx
  have hν' := Measure.restrict_eq_self_of_ae_mem hCover
  ext E hE
  calc
    ν E = (ν.restrict (⋃ a, F a)) E := congrArg (fun m : Measure S => m E) hν'.symm
    _ = ν (⋃ a, E ∩ F a) := by rw [Measure.restrict_apply hE, inter_iUnion]
    _ = (∑ a, ν.restrict (F a)) E := by
      rw [measure_iUnion (fun _ _ h => (disjoint_twoLocusFixedAFace h).mono
          inter_subset_right inter_subset_right)
        (fun a => hE.inter (hF a)), tsum_fintype, Measure.finsetSum_apply _ _ E]
      simp only [Measure.restrict_apply hE, F]

theorem eq_sum_fixedAFace_stationary_of_rare_locusA_mutation_limit
    {ι : Type*} {l : Filter ι} [l.NeBot] {θ : ι → ℝ}
    {μ : ι → ProbabilityMeasure S} {ν : ProbabilityMeasure S}
    (hθ : Tendsto θ l (𝓝 0)) (hμ : Tendsto μ l (𝓝 ν))
    (hstat : ∀ᶠ i in l, IsStationaryLaw (θ i) θB ρ πA πB i₀ σ (μ i).toMeasure)
    (hθne : ∀ᶠ i in l, θ i ≠ 0)
    (hπ : πA i₀ ∈ Icc (0 : ℝ) 1) (hθB : 0 < θB) (hπB : ∑ j, πB j = 1)
    (faceLaw : Fin KA → Measure S)
    (hFaceLaw : ∀ a, IsStationaryLaw 0 θB ρ πA πB i₀ σ (faceLaw a) ∧
      ∀ᵐ x ∂faceLaw a, x ∈ twoLocusFixedAFace a) :
    ν.toMeasure = ∑ a, ENNReal.ofReal (twoLocusRareLocusAWeight πA i₀ σ a) • faceLaw a := by
  let M := ν.toMeasure
  let F (a : Fin KA) := twoLocusFixedAFace (KB := KB) a
  have hν := isStationaryLaw_zero_locusA_of_tendsto hθ hμ hstat
  have hMass (a : Fin KA) : M (F a) = ENNReal.ofReal (twoLocusRareLocusAWeight πA i₀ σ a) := by
    have hh : M.real (F a) = twoLocusRareLocusAWeight πA i₀ σ a := by
      by_cases ha : a = i₀
      · subst a
        simpa only [twoLocusRareLocusAWeight, eq_self, ite_true] using
          favored_fixedAFace_weight_of_rare_locusA_mutation hθ hμ hstat hθne hπ hπB
      · simpa only [twoLocusRareLocusAWeight, ha, ite_false] using
          nonfavored_fixedAFace_weight_of_rare_locusA_mutation hθ hμ hstat hθne hπ hπB ha
    rw [← hh, Measure.real, ENNReal.ofReal_toReal (measure_ne_top M _)]
  have hRestrict (a : Fin KA) : M.restrict (F a) = M (F a) • faceLaw a := by
    by_cases hMa : M (F a) = 0
    · rw [Measure.restrict_eq_zero.2 hMa, hMa, zero_smul]
    · let Q := (M (F a))⁻¹ • M.restrict (F a)
      have hFa : MeasurableSet (F a) := (isClosed_twoLocusFixedAFace a).measurableSet
      have hFin := measure_ne_top M (F a)
      have hQ : IsStationaryLaw 0 θB ρ πA πB i₀ σ Q := by
        refine ⟨⟨?_⟩, fun f => ?_⟩
        · rw [show Q = _ from rfl, Measure.smul_apply, smul_eq_mul,
            Measure.restrict_apply MeasurableSet.univ, univ_inter,
            ENNReal.inv_mul_cancel hMa hFin]
        · rw [show Q = _ from rfl, integral_smul_measure,
            integral_twoLocusGenerator_restrict_fixedAFace_eq_zero hν hπB a f, smul_zero]
      have hQF : ∀ᵐ x ∂Q, x ∈ F a := Measure.ae_smul_measure (ae_restrict_mem hFa) _
      have hSame := unique_polynomial_stationaryLaw_on_fixedAFace a hθB hπB
        hQ (hFaceLaw a).1 hQF (hFaceLaw a).2
      rw [← hSame, show Q = _ from rfl, smul_smul, ENNReal.mul_inv_cancel hMa hFin, one_smul]
  exact (eq_sum_fixedAFace_restrict hν hπB).trans
    (sum_congr rfl fun a _ => (hRestrict a).trans (by rw [hMass]))

theorem exists_tendsto_fixedAFace_stationary_mixture_of_rare_locusA_mutation
    {ι : Type*} {l : Filter ι} [l.NeBot] {θ : ι → ℝ}
    {μ : ι → ProbabilityMeasure S}
    (hθ : Tendsto θ l (𝓝 0))
    (hstat : ∀ᶠ i in l, IsStationaryLaw (θ i) θB ρ πA πB i₀ σ (μ i).toMeasure)
    (hθne : ∀ᶠ i in l, θ i ≠ 0)
    (hπ : πA i₀ ∈ Icc (0 : ℝ) 1) (hθB : 0 < θB) (hρ : 0 ≤ ρ)
    (hπB0 : ∀ b, 0 ≤ πB b) (hπB : ∑ j, πB j = 1) :
    ∃ (faceLaw : Fin KA → Measure S) (ν : ProbabilityMeasure S),
      (∀ a, IsStationaryLaw 0 θB ρ πA πB i₀ σ (faceLaw a) ∧
        ∀ᵐ x ∂faceLaw a, x ∈ twoLocusFixedAFace a) ∧
      ν.toMeasure = (∑ a, ENNReal.ofReal (twoLocusRareLocusAWeight πA i₀ σ a) • faceLaw a) ∧
      Tendsto μ l (𝓝 ν) := by
  classical
  have hFace (a : Fin KA) : ∃ m : Measure S,
      IsStationaryLaw 0 θB ρ πA πB i₀ σ m ∧ ∀ᵐ x ∂m, x ∈ twoLocusFixedAFace a := by
    obtain ⟨m, _, h, hm⟩ :=
      exists_isProcessStationary_on_fixedAFace_of_zero_mutation hθB hρ hπB0 hπB a
    exact ⟨m, h.isStationaryLaw, hm⟩
  choose m hm using hFace
  have hCluster (ν : ProbabilityMeasure S) (hν : MapClusterPt ν l μ) :
      ν.toMeasure = ∑ a, ENNReal.ofReal (twoLocusRareLocusAWeight πA i₀ σ a) • m a := by
    let l' := l ⊓ comap μ (𝓝 ν)
    have hle : l' ≤ l := inf_le_left
    let : l'.NeBot := neBot_inf_comap_iff_map.2 (by
      simpa only [MapClusterPt, ClusterPt, inf_comm] using hν)
    have hμ' : Tendsto μ l' (𝓝 ν) := tendsto_iff_comap.2 inf_le_right
    exact eq_sum_fixedAFace_stationary_of_rare_locusA_mutation_limit
      (hθ.mono_left hle) hμ' (hstat.filter_mono hle) (hθne.filter_mono hle) hπ hθB hπB m hm
  obtain ⟨ν, _, hν⟩ := isCompact_univ.exists_mapClusterPt (f := l) (u := μ) (by simp)
  refine ⟨m, ν, hm, hCluster ν hν, tendsto_nhds_of_unique_mapClusterPt ?_⟩
  intro ν' hν'
  exact ProbabilityMeasure.toMeasure_injective ((hCluster ν' hν').trans (hCluster ν hν).symm)

end Rhone.Coalescent
