/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.OverlappingGenerations.MoranOverlapDuality
public import Rhone.Coalescent.LambdaPartitionChain
public import Rhone.Coalescent.Xi.MoranBridge
public import Rhone.Coalescent.DiffusionLineageCountDuality
public import Rhone.Diffusion.PathSpace.NeutralChainPathTightness

/-! # Observation and genealogy on the neutral Moran overlap clock -/

@[expose] public section
noncomputable section

namespace Rhone.Coalescent

open Diffusion MarkovChain MeasureTheory Filter Topology Probability
open scoped NNReal BoundedContinuousFunction

/-- With events at rate M and independently chosen old parent and victim,
    acceleration by M/2 gives exactly the binary Kingman block generator. -/
theorem moran_overlap_accelerated_ancestral_generator (M : ℕ) (hM : 0 < M) :
    ((M : ℝ) / 2) • (moranOverlapAncestralCalendar M hM).Q = (blockChain M).Q := by
  rw [moranOverlapAncestralCalendar_Q, smul_smul]
  have hn : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  have h : ((M : ℝ) / 2) * (2 / M) = 1 := by field_simp
  rw [h, one_smul]

/-- Exact finite without-replacement sampling on the accelerated continuous-time clock.
    This uses the actual Poissonized forward count semigroup. -/
theorem moran_overlap_accelerated_calendar_sampling (M : ℕ) (hM : 0 < M) (t : ℝ)
    (i n : Fin (M + 1)) :
    ∑ j, (moranOverlapCalendar M hM).semigroup (((M : ℝ) / 2) * t) i j *
        ((j.val.descFactorial n.val : ℝ) / M.descFactorial n.val) =
      ∑ k, (blockChain M).semigroup t n k *
        ((i.val.descFactorial k.val : ℝ) / M.descFactorial k.val) := by
  rw [moran_overlap_calendar_sample]
  have hc : (moranOverlapAncestralCalendar M hM).semigroup (((M : ℝ) / 2) * t) =
      (blockChain M).semigroup t := by
    unfold RateChain.semigroup
    rw [mul_comm _ t, mul_smul, moran_overlap_accelerated_ancestral_generator]
  rw [hc]

/-- The rescaled finite forward moments converge to the observation of the actual
    partition-valued Kingman genealogy. Frequencies are interpolated between events. -/
theorem moran_overlap_moment_tendsto_lineageCount (i : ∀ M : ℕ, Fin (M + 1))
    {x : ℝ} (hx : Tendsto (fun M : ℕ => ((i M : ℕ) : ℝ) / M) atTop (𝓝 x))
    {P : Measure C(ℝ≥0, ℝ)} (hP : IsWrightFisherDiffusionLaw x P) (n : ℕ) (t : ℝ≥0) :
    Tendsto (fun M : ℕ => ∫ ω,
      (rescaledPath ((M : ℝ) ^ 2 / 2) (fun m => ((ω m : ℕ) : ℝ) / M) t) ^ n
      ∂((moranChain M 1 one_pos).pathLaw (i M))) atTop
      (𝓝 (∫ p, x ^ lineageCountAt n t p ∂((partitionChain (Fin n)).jumpHoldLaw ⊥))) := by
  let F : C(ℝ≥0, ℝ) →ᵇ ℝ := BoundedContinuousFunction.mkOfBound
    ⟨fun w => clampUnit (w t) ^ n, (continuous_clampUnit.comp (continuous_eval_const t)).pow n⟩
    1 (fun w v => by
      have hw := clampUnit_mem (w t)
      have hv := clampUnit_mem (v t)
      simp only [ContinuousMap.coe_mk, Real.dist_eq, abs_le]
      constructor <;> linarith [pow_nonneg hw.1 n, pow_nonneg hv.1 n,
        pow_le_one₀ hw.1 hw.2 (n := n), pow_le_one₀ hv.1 hv.2 (n := n)])
  have h := moranChain_pathLaw_tendsto_wrightFisherDiffusion i hx hP F
  have hright : (∫ w, F w ∂P) = ∫ w, w t ^ n ∂P := by
    apply integral_congr_ae
    filter_upwards [hP.mem] with w hw
    change clampUnit (w t) ^ n = w t ^ n
    rw [clampUnit_of_mem (hw t)]
  rw [hright, wf_lineageCount_duality hP n t] at h
  apply h.congr
  intro M
  apply integral_congr_ae
  filter_upwards with ω
  change clampUnit _ ^ n = _ ^ n
  rw [clampUnit_of_mem (rescaledPath_mem_Icc (fun m => freq_mem_Icc' M (ω m)) _ t)]

/-- Count lineages using the chosen binary partition chain's own holding times. -/
def binaryOverlapLineages (n : ℕ) (R : RateChain (Finpartition (Finset.univ : Finset (Fin n))))
    (t : ℝ≥0) (p : VariableSizePath n) : ℕ :=
  (p.1 (((Finset.Ico 1 n).filter fun j => R.jumpTime p j ≤ t).card)).parts.card

private theorem rateChain_eq_of_matrix {S : Type*} [Fintype S] {A B : RateChain S}
    (h : A.Q = B.Q) : A = B := by
  cases A with
  | mk a ha ha' =>
    cases B with
    | mk b hb hb' =>
      change a = b at h
      subst b
      rfl

/-- The Lambda parameter is the unit atom at zero; the law and its holding-time
    observation use the Lambda partition chain. -/
theorem moran_overlap_lambda_binary_duality {x : ℝ} {P : Measure C(ℝ≥0, ℝ)}
    (hP : IsWrightFisherDiffusionLaw x P) (n : ℕ) (t : ℝ≥0) :
    let R := lambdaPartitionChain (Fin n) (Measure.dirac 0)
    (∫ w, w t ^ n ∂P) = ∫ p, x ^ binaryOverlapLineages n R t p ∂(R.jumpHoldLaw ⊥) := by
  dsimp only
  rw [rateChain_eq_of_matrix (lambdaPartitionChain_dirac_zero (α := Fin n))]
  exact wf_lineageCount_duality hP n t

open ExchangeablePartition MohleSagitov.XiExpansion in
/-- The Xi parameter has just the unit Kingman atom. The Xi clock
    and sampled partition path yield the same moment of the Moran overlap limit. -/
theorem moran_overlap_xi_binary_duality {x : ℝ} {P : Measure C(ℝ≥0, ℝ)}
    (hP : IsWrightFisherDiffusionLaw x P) (n : ℕ) (t : ℝ≥0) :
    let R := xiPartitionChain (α := Fin n) (Measure.dirac kingmanMass)
    (∫ w, w t ^ n ∂P) = ∫ p, x ^ binaryOverlapLineages n R t p ∂(R.jumpHoldLaw ⊥) := by
  dsimp only
  rw [rateChain_eq_of_matrix (xiPartitionChain_dirac_zero_Q (α := Fin n)
    kingmanMass kingmanMass_collision)]
  exact wf_lineageCount_duality hP n t

end Rhone.Coalescent
