/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Statistics.SamplingFormulas.VariableSizePairAllelicIdentity
public import Rhone.Statistics.SiteFrequencySpectrum.KingmanThreeSfsTopology
public import Rhone.Statistics.AllelicPartitionOneClass
public import Mathlib.Probability.Independence.InfinitePi

/-! # Infinite-alleles agreement of three samples in a variable-size Kingman genealogy -/

@[expose] public section
namespace Rhone.Statistics.VariableSizeThreeAllelicIdentity

open MeasureTheory ProbabilityTheory Coalescent Finset Rhone.Probability Rhone.MarkovChain
open scoped ENNReal NNReal

abbrev Observed (n : ℕ) := KingmanMutationHistory n × (KingmanMutationBranch n → ℕ)

private def active {n : ℕ} (q : KingmanMutationHistory n)
    (br : KingmanMutationBranch n) : Prop :=
  br.2 ∈ (q.1 br.1.val).parts ∧ 1 < (q.1 br.1.val).parts.card

private theorem rate_eq_zero_of_inactive {n : ℕ} (θ : ℝ≥0) (q : KingmanMutationHistory n)
    (br : KingmanMutationBranch n) (h : ¬ active q br) :
    variableSizeBranchMutationRate n θ q br = 0 := by
  apply NNReal.eq
  exact ite_eq_right h

private theorem exists_separated {n : ℕ} (q : KingmanMutationHistory n)
    (br : KingmanMutationBranch n) (hb : active q br) :
    ∃ a b : Fin n, a ∈ br.2 ∧ b ∉ br.2 := by
  obtain ⟨a, ha⟩ := (q.1 br.1.val).nonempty_of_mem_parts hb.1
  by_contra h
  have hu : br.2 = univ := Finset.eq_univ_of_forall fun b => by
    by_contra hn
    exact h ⟨a,b,ha,hn⟩
  have hcard : (q.1 br.1.val).parts.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    have hall : ∀ C ∈ (q.1 br.1.val).parts, C = br.2 := by
      intro C hC
      by_contra hc
      have hd := (q.1 br.1.val).disjoint hC hb.1 hc
      rw [hu] at hd
      exact (q.1 br.1.val).ne_bot hC (hd.eq_bot_of_le (Finset.subset_univ C))
    exact fun C hC E hE => (hall C hC).trans (hall E hE).symm
  exact (not_lt_of_ge hcard) hb.2

private theorem marks_supported {n : ℕ} (q : KingmanMutationHistory n) (θ : ℝ≥0) :
    ∀ᵐ m ∂variableSizeBranchMutationKernel n θ q,
      ∀ br : KingmanMutationBranch n, ¬ active q br → m br = 0 := by
  rw [ae_all_iff]
  intro br
  by_cases hbr : active q br
  · exact ae_of_all _ fun m h => (h hbr).elim
  · change ∀ᵐ m ∂Measure.pi (fun b : KingmanMutationBranch n =>
      poissonMeasure (variableSizeBranchMutationRate n θ q b)), ¬ active q br → m br = 0
    have hpre := (measurePreserving_eval (fun b : KingmanMutationBranch n =>
      poissonMeasure (variableSizeBranchMutationRate n θ q b)) br).quasiMeasurePreserving
    have hzero : ∀ᵐ k ∂poissonMeasure (variableSizeBranchMutationRate n θ q br), k = 0 := by
      rw [rate_eq_zero_of_inactive θ q br hbr, poissonMeasure_zero_eq_dirac]
      exact (ae_dirac_iff (measurableSet_singleton 0)).mpr rfl
    filter_upwards [hpre.ae hzero] with m hm _
    exact hm

private theorem marked_identity_eq_empty {n : ℕ} (ν : ℝ → ℝ) (hν : IsSizeFunction ν)
    (θ : ℝ≥0) :
    variableSizeMarkedLaw n ν θ {x | allelicPartition n x = Nat.Partition.indiscrete n} =
      variableSizeMarkedLaw n ν θ (Set.univ ×ˢ {(0 : KingmanMutationBranch n → ℕ)}) := by
  let _ := isProbabilityMeasure_variableSizeLaw n hν
  let A : Set (Observed n) := {x | allelicPartition n x = Nat.Partition.indiscrete n}
  let B : Set (Observed n) := Set.univ ×ˢ {(0 : KingmanMutationBranch n → ℕ)}
  have hA : MeasurableSet A := measurable_allelicPartition n (measurableSet_singleton _)
  have hB : MeasurableSet B := MeasurableSet.univ.prod (measurableSet_singleton _)
  change (variableSizeLaw n ν ⊗ₘ variableSizeBranchMutationKernel n θ) A =
    (variableSizeLaw n ν ⊗ₘ variableSizeBranchMutationKernel n θ) B
  rw [Measure.compProd_apply hA, Measure.compProd_apply hB]
  refine lintegral_congr fun q => ?_
  apply measure_congr
  filter_upwards [marks_supported q θ] with m hm
  have h : allelicPartition n (q,m) = Nat.Partition.indiscrete n ↔ m = 0 := by
    constructor
    · intro h
      funext br
      by_cases hb : active q br
      · obtain ⟨a,b,ha,hb'⟩ := exists_separated q br hb
        exact sameAllele_of_allelicPartition_eq_indiscrete h a b br (iff_of_true ha hb')
      · exact hm br hb
    · rintro rfl
      exact allelicPartition_eq_indiscrete_of_marks_eq_zero fun _ => rfl
  simpa only [A, B, Set.mem_preimage, Set.mem_prod, Set.mem_univ, true_and,
    Set.mem_singleton_iff, Set.mem_ofPred_eq, eq_iff_iff] using h

private theorem three_rate_sum (ν : ℝ → ℝ) (hν : IsSizeFunction ν) (θ : ℝ≥0) :
    ∀ᵐ q ∂variableSizeLaw 3 ν,
      (∑ br : KingmanMutationBranch 3, (variableSizeBranchMutationRate 3 θ q br : ℝ)) =
        (θ : ℝ) / 2 * (q.2 1 + 2 * q.2 2) := by
  filter_upwards [ae_variableSizeThreeSfs_exposures hν θ] with q hq
  have hsum : ∑ br : KingmanMutationBranch 3, (variableSizeBranchMutationRate 3 θ q br : ℝ) =
      (∑ br : KingmanMutationBranch 3, (if br.2.card = 1 then (1 : ℝ) else 0) *
        variableSizeBranchMutationRate 3 θ q br) +
      ∑ br : KingmanMutationBranch 3, (if br.2.card = 2 then (1 : ℝ) else 0) *
        variableSizeBranchMutationRate 3 θ q br := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro br _
    by_cases hb : active q br
    · obtain ⟨a,b,ha,hb'⟩ := exists_separated q br hb
      have hpos := Finset.card_pos.mpr ⟨a,ha⟩
      have hlt : br.2.card < 3 := by
        have hh : br.2 ⊂ (univ : Finset (Fin 3)) := by
          exact Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _, fun eq => hb' (eq ▸ mem_univ _)⟩
        simpa using Finset.card_lt_card hh
      rcases (by omega : br.2.card = 1 ∨ br.2.card = 2) with h | h <;> simp [h]
    · rw [rate_eq_zero_of_inactive θ q br hb]
      simp
  rw [hsum, hq.1, hq.2]
  ring

theorem allSame_eq_calendar_laplace {ν : ℝ → ℝ} (hν : IsSizeFunction ν) (θ : ℝ≥0) :
    variableSizeMarkedLaw 3 ν θ {x | allelicPartition 3 x = Nat.Partition.indiscrete 3} =
      ∫⁻ q, ENNReal.ofReal (Real.exp (-((θ : ℝ) / 2 * (q.2 1 + 2 * q.2 2))))
        ∂variableSizeLaw 3 ν := by
  let _ := isProbabilityMeasure_variableSizeLaw 3 hν
  rw [marked_identity_eq_empty ν hν θ]
  change (variableSizeLaw 3 ν ⊗ₘ variableSizeBranchMutationKernel 3 θ)
      (Set.univ ×ˢ {(0 : KingmanMutationBranch 3 → ℕ)}) = _
  rw [Measure.compProd_apply_prod MeasurableSet.univ (measurableSet_singleton _),
    Measure.restrict_univ]
  apply lintegral_congr_ae
  filter_upwards [three_rate_sum ν hν θ] with q hq
  change (Measure.pi fun br : KingmanMutationBranch 3 =>
    poissonMeasure (variableSizeBranchMutationRate 3 θ q br)) {0} = _
  rw [Measure.pi_singleton]
  simp_rw [Pi.zero_apply, poissonMeasure_singleton, pow_zero, mul_one, Nat.factorial_zero,
    Nat.cast_one, div_one]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le),
    ← Real.exp_sum, sum_neg_distrib, hq]

private theorem firstTwoClocks :
    clockLaw.map (fun e : ℕ → ℝ => (e 0, e 1)) = (expMeasure 1).prod (expMeasure 1) := by
  have hind : iIndepFun (fun k (e : ℕ → ℝ) => e k) clockLaw :=
    iIndepFun_infinitePi (P := fun _ : ℕ => expMeasure 1) (X := fun _ => id)
      (fun _ => measurable_id)
  rw [(indepFun_iff_map_prod_eq_prod_map_map
    (measurable_pi_apply 0).aemeasurable (measurable_pi_apply 1).aemeasurable).mp
    (hind.indepFun (by decide : (0 : ℕ) ≠ 1))]
  unfold clockLaw
  rw [Measure.infinitePi_map_eval, Measure.infinitePi_map_eval]

theorem allSame_eq_independent_clocks {ν : ℝ → ℝ} (hν : IsSizeFunction ν) (θ : ℝ≥0) :
    variableSizeMarkedLaw 3 ν θ {x | allelicPartition 3 x = Nat.Partition.indiscrete 3} =
      ∫⁻ z : ℝ × ℝ, ENNReal.ofReal (Real.exp (-((θ : ℝ) / 2 *
        (cumIntensityInv ν (z.1 / 3) + 2 * cumIntensityInv ν (z.1 / 3 + z.2)))))
        ∂(expMeasure 1).prod (expMeasure 1) := by
  rw [allSame_eq_calendar_laplace hν θ]
  let f (z : ℝ × ℝ) := ENNReal.ofReal (Real.exp (-((θ : ℝ) / 2 * (z.1 + 2 * z.2))))
  have hf : Measurable f := by dsimp [f]; fun_prop
  let t (q : VariableSizePath 3) := (q.2 1, q.2 2)
  have ht : Measurable t := by dsimp [t]; fun_prop
  let g (z : ℝ × ℝ) := (cumIntensityInv ν (z.1 / 3), cumIntensityInv ν (z.1 / 3 + z.2))
  have hg : Measurable g :=
    (hν.measurable_cumIntensityInv.comp (by fun_prop)).prodMk
      (hν.measurable_cumIntensityInv.comp (by fun_prop))
  change ∫⁻ q, f (t q) ∂variableSizeLaw 3 ν = _
  rw [← lintegral_map hf ht, variableSizeLaw_three_clock_pair hν]
  change ∫⁻ z, f z ∂clockLaw.map (g ∘ fun e => (e 0,e 1)) = _
  rw [← Measure.map_map hg (by fun_prop), firstTwoClocks, lintegral_map hf hg]

theorem ewens_three_from_pair (θ : ℝ) (hθ : 0 ≤ θ) :
    1 / (1 + θ) * (2 / (2 + θ)) =
      2 * (1 / (1 + θ)) ^ 2 / (1 + 1 / (1 + θ)) := by
  have h1 : 1 + θ ≠ 0 := by positivity
  have h2 : 2 + θ ≠ 0 := by positivity
  have h3 : 1 + 1 / (1 + θ) ≠ 0 := by positivity
  field_simp
  ring

theorem markedKingman_pair_triple_agreement (θ : ℝ≥0) :
    (markedKingmanLaw 3 θ).real {x | allelicPartition 3 x = Nat.Partition.indiscrete 3} =
      let p := (markedKingmanLaw 2 θ).real
        {x | allelicPartition 2 x = Nat.Partition.indiscrete 2}
      2 * p ^ 2 / (1 + p) := by
  dsimp only
  rw [markedKingman_allelicPartition_indiscrete, markedKingman_allelicPartition_indiscrete]
  rw [show Icc 1 (3 - 1 : ℕ) = {1,2} by decide,
      show Icc 1 (2 - 1 : ℕ) = {1} by decide]
  norm_num [Finset.prod_insert]
  convert ewens_three_from_pair θ θ.coe_nonneg using 1 <;> simp [div_eq_mul_inv, inv_pow]
  all_goals ring

end Rhone.Statistics.VariableSizeThreeAllelicIdentity
