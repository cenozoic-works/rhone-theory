/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Statistics.Identifiability.GenicSfs.SfsLocalOverlap
public import Rhone.Statistics.SfsSegregatingIdentification

/-! # A marked Kingman spectrum and an independent Poisson spectrum differ in law -/

@[expose] public section

namespace Rhone.Statistics.Identifiability

open Coalescent Finset MeasureTheory ProbabilityTheory Rhone.Probability
open scoped Interval NNReal

/-- Source: sawyer_hartl1992. -/
noncomputable def deterministicPrfLaw {ι : Type*} [Fintype ι] (r : ι → ℝ≥0) :
    Measure (ι → ℕ) := Measure.pi (fun j => poissonMeasure (r j))

/-- Source: sawyer_hartl1992. -/
noncomputable def deterministicPrfTotal {ι : Type*} [Fintype ι] (x : ι → ℕ) : ℝ :=
  ∑ j, (x j : ℝ)

private theorem measurable_deterministicPrfTotal {ι : Type*} [Fintype ι] :
    Measurable (deterministicPrfTotal (ι := ι)) := by
  unfold deterministicPrfTotal
  exact Finset.measurable_sum univ fun j _ =>
    (Measurable.of_discrete (f := fun x : ℕ => (x : ℝ))).comp (measurable_pi_apply j)

/-- Source: sawyer_hartl1992. -/
theorem deterministicPrfTotal_mean {ι : Type*} [Fintype ι] (r : ι → ℝ≥0) :
    (∫ x, deterministicPrfTotal x ∂deterministicPrfLaw r) = ∑ j, (r j : ℝ) := by
  simpa only [deterministicPrfTotal, deterministicPrfLaw, one_mul] using
    pi_poisson_integral_weighted_count r (fun _ => 1)

/-- Source: sawyer_hartl1992. -/
theorem deterministicPrfTotal_variance {ι : Type*} [Fintype ι] (r : ι → ℝ≥0) :
    variance deterministicPrfTotal (deterministicPrfLaw r) = ∑ j, (r j : ℝ) := by
  have h : Integrable (fun x => deterministicPrfTotal x ^ 2) (deterministicPrfLaw r) := by
    simpa only [deterministicPrfTotal, deterministicPrfLaw, one_mul] using
      pi_poisson_integrable_weighted_count_sq r (fun _ => 1)
  have hLp : MemLp deterministicPrfTotal 2 (deterministicPrfLaw r) :=
    (memLp_two_iff_integrable_sq measurable_deterministicPrfTotal.aestronglyMeasurable).mpr h
  have h₂ : (∫ x, deterministicPrfTotal x ^ 2 ∂deterministicPrfLaw r) =
      (∑ j, (r j : ℝ)) ^ 2 + ∑ j, (r j : ℝ) := by
    simpa only [deterministicPrfTotal, deterministicPrfLaw, one_mul, one_pow] using
      pi_poisson_integral_weighted_count_sq r (fun _ => 1)
  let : IsProbabilityMeasure (deterministicPrfLaw r) := by
    unfold deterministicPrfLaw
    infer_instance
  rw [variance_eq_sub hLp]
  change (∫ x, deterministicPrfTotal x ^ 2 ∂deterministicPrfLaw r) -
      (∫ x, deterministicPrfTotal x ∂deterministicPrfLaw r) ^ 2 = _
  rw [h₂, deterministicPrfTotal_mean]
  ring

/-- Source: watterson1975, p. 258, eq. (1.4a), (1.5a). -/
theorem markedKingmanSegregating_variance_sub_mean {n : ℕ} (hn : 2 ≤ n) (θ : ℝ≥0) :
    variance (markedKingmanSegregating n) (markedKingmanLaw n θ) -
      (∫ x, markedKingmanSegregating n x ∂markedKingmanLaw n θ) =
      (θ : ℝ) ^ 2 * (tajimaA2 n : ℝ) := by
  rw [markedKingmanSegregating_variance hn θ, markedKingmanSegregating_mean hn θ]
  ring

private theorem tajimaA2_pos_of_two_le {n : ℕ} (hn : 2 ≤ n) : (0 : ℝ) < tajimaA2 n := by
  have h : (0 : ℚ) < tajimaA2 n := by
    unfold tajimaA2
    apply Finset.sum_pos'
    · intro i _
      positivity
    · exact ⟨1, mem_Icc.mpr ⟨le_rfl, by omega⟩, by norm_num⟩
  exact_mod_cast h

/-- Source: watterson1975, p. 258, eq. (1.4a), (1.5a). -/
theorem markedKingmanSegregating_mean_lt_variance {n : ℕ} (hn : 2 ≤ n)
    (θ : ℝ≥0) (hθ : 0 < θ) :
    (∫ x, markedKingmanSegregating n x ∂markedKingmanLaw n θ) <
      variance (markedKingmanSegregating n) (markedKingmanLaw n θ) := by
  apply sub_pos.mp
  rw [markedKingmanSegregating_variance_sub_mean hn θ]
  have hp : 0 < (θ : ℝ) := by exact_mod_cast hθ
  exact mul_pos (pow_pos hp 2) (tajimaA2_pos_of_two_le hn)

/-- Source: sawyer_hartl1992; watterson1975, eq. (1.4a), (1.5a). -/
theorem markedKingmanSegregating_law_ne_deterministicPrfTotal
    {n : ℕ} (hn : 2 ≤ n) (θ : ℝ≥0) (hθ : 0 < θ)
    {ι : Type*} [Fintype ι] (r : ι → ℝ≥0) :
    (markedKingmanLaw n θ).map (markedKingmanSegregating n) ≠
      (deterministicPrfLaw r).map deterministicPrfTotal := by
  intro h
  let μ := markedKingmanLaw n θ
  let ν := deterministicPrfLaw r
  have hμ := (measurable_markedKingmanSegregating n).aemeasurable (μ := μ)
  have hν := (measurable_deterministicPrfTotal (ι := ι)).aemeasurable (μ := ν)
  have hmean :
      (∫ x, markedKingmanSegregating n x ∂μ) = (∫ x, deterministicPrfTotal x ∂ν) := by
    have h' := congrArg (fun law : Measure ℝ => ∫ x, id x ∂law) h
    rw [integral_map hμ measurable_id.aestronglyMeasurable,
      integral_map hν measurable_id.aestronglyMeasurable] at h'
    exact h'
  have hvar : variance (markedKingmanSegregating n) μ = variance deterministicPrfTotal ν := by
    have h' := congrArg (fun law : Measure ℝ => variance id law) h
    rw [variance_map aemeasurable_id hμ, variance_map aemeasurable_id hν] at h'
    exact h'
  have hstrict := markedKingmanSegregating_mean_lt_variance hn θ hθ
  change (∫ x, markedKingmanSegregating n x ∂μ) < variance (markedKingmanSegregating n) μ at hstrict
  rw [hmean, hvar, deterministicPrfTotal_mean, deterministicPrfTotal_variance] at hstrict
  exact (lt_irrefl _) hstrict

/-- Source: sawyer_hartl1992, eq. (12); fu1995, eq. (1). -/
theorem markedKingmanSfs_mean_eq_neutralPrf {n i : ℕ} (hi : 1 ≤ i) (hin : i < n) (θ : ℝ≥0) :
    (∫ x, markedKingmanSfs n i x ∂markedKingmanLaw n θ) = (θ : ℝ) * genicPrfBin 0 n i := by
  rw [markedKingmanSfs_mean hi hin θ, genicPrfBin_zero hi hin]
  ring

/-- Source: watterson1975, p. 258, eq. (1.4a), (1.5a). -/
theorem markedKingmanSegregating_two_mean_variance (θ : ℝ≥0) :
    (∫ x, markedKingmanSegregating 2 x ∂markedKingmanLaw 2 θ) = (θ : ℝ) ∧
    variance (markedKingmanSegregating 2) (markedKingmanLaw 2 θ) = (θ : ℝ) + (θ : ℝ) ^ 2 := by
  rw [markedKingmanSegregating_mean (by decide) θ,
    markedKingmanSegregating_variance (by decide) θ]
  norm_num [tajimaA1, harmonic, tajimaA2]

private theorem genicPrf_two_bin_pos {a : ℝ} (ha : 0 < a) : 0 < genicPrfBin a 2 1 := by
  let W (x : ℝ) := (1 - Real.exp (-a * (1 - x))) / (1 - Real.exp (-a))
  have hd : 0 < 1 - Real.exp (-a) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos ha))
  have hWn (x : ℝ) (h : x ≤ 1) : 0 ≤ W x := by
    apply div_nonneg _ hd.le
    apply sub_nonneg.mpr
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr ha.le) (sub_nonneg.mpr h))
  have hWp : 0 < W (1 / 2) := by
    apply div_pos _ hd
    apply sub_pos.mpr
    exact Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos ha) (by norm_num))
  have hm : 0 < ∫ x in (0 : ℝ)..1, W x := by
    apply intervalIntegral.integral_pos (by norm_num)
    · apply Continuous.continuousOn
      dsimp [W]
      fun_prop
    · exact fun x hx => hWn x hx.2
    · exact ⟨1 / 2, ⟨by norm_num, by norm_num⟩, hWp⟩
  rw [genicPrfBin]
  simp only [ha.ne', ite_false, show (1 : ℕ) - 1 = 0 by decide,
    pow_zero, one_mul,
    show (2 : ℕ).choose 1 = 2 by decide, Nat.cast_ofNat]
  simpa only [W, neg_mul] using mul_pos (by norm_num : (0 : ℝ) < 2) hm

/-- Source: sawyer_hartl1992, eq. (11), (12); watterson1975, eq. (1.4a), (1.5a). -/
theorem genicPrf_two_positive_mean_match_distinct_total {a : ℝ} (ha : 0 < a) :
    ∃ θ : ℝ≥0, 0 < θ ∧ (θ : ℝ) = genicPrfBin a 2 1 ∧
      (∫ x, markedKingmanSfs 2 1 x ∂markedKingmanLaw 2 θ) = genicPrfBin a 2 1 ∧
      (∫ x, markedKingmanSegregating 2 x ∂markedKingmanLaw 2 θ) =
        (∫ x, deterministicPrfTotal x ∂deterministicPrfLaw (fun _ : Unit => θ)) ∧
      (markedKingmanLaw 2 θ).map (markedKingmanSegregating 2) ≠
        (deterministicPrfLaw (fun _ : Unit => θ)).map deterministicPrfTotal := by
  let θ : ℝ≥0 := ⟨genicPrfBin a 2 1, (genicPrf_two_bin_pos ha).le⟩
  have hθ : 0 < θ := genicPrf_two_bin_pos ha
  refine ⟨θ, hθ, rfl, ?_, ?_,
    markedKingmanSegregating_law_ne_deterministicPrfTotal (by decide) θ hθ (fun _ : Unit => θ)⟩
  · rw [markedKingmanSfs_mean (by decide) (by decide) θ, Nat.cast_one, div_one]
    rfl
  · rw [(markedKingmanSegregating_two_mean_variance θ).1, deterministicPrfTotal_mean]
    simp

/-- Source: fu1995, eq. (1). -/
abbrev InteriorSpectrumBin (n : ℕ) := ↥(Icc 1 (n - 1) : Finset ℕ)

/-- Source: fu1995, eq. (1), (22). -/
noncomputable def markedKingmanInteriorSpectrum (n : ℕ)
    (x : KingmanMutationHistory n × (KingmanMutationBranch n → ℕ)) : InteriorSpectrumBin n → ℝ :=
  fun i => markedKingmanSfs n i.val x

/-- Source: sawyer_hartl1992; fu1995. -/
theorem markedKingmanSfs_law_ne_deterministicPrf
    {n : ℕ} (hn : 2 ≤ n) (θ : ℝ≥0) (hθ : 0 < θ) (r : InteriorSpectrumBin n → ℝ≥0) :
    (markedKingmanLaw n θ).map (markedKingmanInteriorSpectrum n) ≠
      (deterministicPrfLaw r).map (fun c i => (c i : ℝ)) := by
  intro h
  have hs : Measurable (fun c : InteriorSpectrumBin n → ℝ => ∑ i, c i) :=
    Finset.measurable_sum _ fun i _ => measurable_pi_apply i
  have hμ : Measurable (markedKingmanInteriorSpectrum n) :=
    Measurable.of_eval fun i => measurable_markedKingmanSfs n i.val
  have hν : Measurable (fun (c : InteriorSpectrumBin n → ℕ) i => (c i : ℝ)) :=
    Measurable.of_eval fun i => (Measurable.of_discrete (f := fun y : ℕ => (y : ℝ))).comp
      (measurable_pi_apply i)
  have hsum :=
    congrArg (fun law : Measure (InteriorSpectrumBin n → ℝ) => law.map (fun c => ∑ i, c i)) h
  rw [Measure.map_map hs hμ, Measure.map_map hs hν] at hsum
  have he : (fun x => ∑ i : InteriorSpectrumBin n, markedKingmanInteriorSpectrum n x i)
      =ᵐ[markedKingmanLaw n θ] markedKingmanSegregating n := by
    filter_upwards [markedKingmanSegregating_ae_eq_sum_sfs n θ] with x hx
    change (∑ i : InteriorSpectrumBin n, markedKingmanSfs n i.val x) = _
    exact (Finset.sum_coe_sort (Icc 1 (n - 1)) (fun i : ℕ => markedKingmanSfs n i x)).trans hx.symm
  change (markedKingmanLaw n θ).map (fun x => ∑ i, markedKingmanInteriorSpectrum n x i) =
    (deterministicPrfLaw r).map deterministicPrfTotal at hsum
  rw [Measure.map_congr he] at hsum
  exact markedKingmanSegregating_law_ne_deterministicPrfTotal hn θ hθ r hsum

/-- Source: sawyer_hartl1992, eq. (12); fu1995, eq. (1). -/
theorem markedKingmanSfs_matches_neutralPrf_means_but_not_law {n : ℕ} (hn : 2 ≤ n)
    (θ : ℝ≥0) (hθ : 0 < θ) :
    ∃ r : InteriorSpectrumBin n → ℝ≥0,
      (∀ i, (r i : ℝ) = (θ : ℝ) * genicPrfBin 0 n i.val) ∧
      (∀ i, (∫ x, markedKingmanInteriorSpectrum n x i ∂markedKingmanLaw n θ) = (r i : ℝ)) ∧
      (markedKingmanLaw n θ).map (markedKingmanInteriorSpectrum n) ≠
        (deterministicPrfLaw r).map (fun c i => (c i : ℝ)) := by
  let r (i : InteriorSpectrumBin n) : ℝ≥0 := θ / (i.val : ℝ≥0)
  have hbin (i : InteriorSpectrumBin n) : 1 ≤ i.val ∧ i.val < n := by
    have h := mem_Icc.mp i.property
    exact ⟨h.1, by omega⟩
  have hr (i : InteriorSpectrumBin n) : (r i : ℝ) = (θ : ℝ) * genicPrfBin 0 n i.val := by
    rw [genicPrfBin_zero (hbin i).1 (hbin i).2]
    simp only [r, NNReal.coe_div, NNReal.coe_natCast]
    ring
  refine ⟨r, hr, fun i => ?_, markedKingmanSfs_law_ne_deterministicPrf hn θ hθ r⟩
  rw [hr]
  exact markedKingmanSfs_mean_eq_neutralPrf (hbin i).1 (hbin i).2 θ

end Rhone.Statistics.Identifiability
