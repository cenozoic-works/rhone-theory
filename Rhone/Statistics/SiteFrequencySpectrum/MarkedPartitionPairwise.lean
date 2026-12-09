/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Statistics.SiteFrequencySpectrum.PartitionPairExposure
public import Rhone.Probability.FiniteLaws.FinitePoissonMixtureLimit
public import Rhone.Probability.FinitePoissonCounts

/-! # Marked average pairwise differences in a finite partition genealogy -/

@[expose] public section
namespace Rhone.Statistics.MarkedPartitionPairwise

open MeasureTheory ProbabilityTheory Coalescent Rhone.MarkovChain Rhone.Probability Finset
open PartitionPairExposure
open scoped ENNReal NNReal
attribute [local instance] observationFiniteStateMeasurableSpace
  observationFiniteStateDiscreteMeasurableSpace

abbrev Branch (n : ℕ) := Finset (Fin n)
abbrev History (n : ℕ) := (ℕ → Parts n) × (ℕ → ℝ)
abbrev Observation (n : ℕ) := History n × (Branch n → ℕ)

def derivedAt {n : ℕ} (tip : Fin n) (B : Branch n) : Bool := decide (tip ∈ B)

noncomputable def pairWeight {n : ℕ} (e : Fin 2 ↪ Fin n) (B : Branch n) : ℝ :=
  if derivedAt (e 0) B ≠ derivedAt (e 1) B then 1 else 0

noncomputable def branchCost {n : ℕ} (B : Branch n) (π : Parts n) : ℝ :=
  if B ∈ π.parts then 1 else 0

noncomputable def branchExposure (F : PartitionRateFamily) (n : ℕ) (p : History n)
    (B : Branch n) : ℝ≥0∞ :=
  (F.chains n).costBefore {⊤} (branchCost B) p

theorem measurable_branchExposure (F : PartitionRateFamily) (n : ℕ) :
    Measurable (fun p : History n => fun B : Branch n => (branchExposure F n p B).toReal) :=
  measurable_pi_iff.mpr fun B => (measurable_exposure F n (branchCost B)).ennreal_toReal

noncomputable def branchMarkKernel (F : PartitionRateFamily) (n : ℕ) (θ : ℝ≥0) :
    Kernel (History n) (Branch n → ℕ) :=
  (finitePoissonCountKernel (ι := Branch n) (θ / 2)).comap _
    (measurable_branchExposure F n)

instance (F : PartitionRateFamily) (n : ℕ) (θ : ℝ≥0) :
    IsMarkovKernel (branchMarkKernel F n θ) := by
  unfold branchMarkKernel
  infer_instance

noncomputable def markedLaw (F : PartitionRateFamily) (n : ℕ) (θ : ℝ≥0) :
    Measure (Observation n) :=
  (F.chains n).jumpHoldLaw ⊥ ⊗ₘ branchMarkKernel F n θ

noncomputable def pairDifference {n : ℕ} (e : Fin 2 ↪ Fin n) (marks : Branch n → ℕ) : ℝ :=
  ∑ B : Branch n, pairWeight e B * (marks B : ℝ)

noncomputable def averagePairDifference {n : ℕ} (marks : Branch n → ℕ) : ℝ :=
  (∑ e : Fin 2 ↪ Fin n, pairDifference e marks) / Fintype.card (Fin 2 ↪ Fin n)

private theorem pairWeight_nonneg {n : ℕ} (e : Fin 2 ↪ Fin n) (B : Branch n) :
    0 ≤ pairWeight e B := by unfold pairWeight; split_ifs <;> norm_num

private theorem part_weight {n : ℕ} (e : Fin 2 ↪ Fin n) (π : Parts n) :
    (∑ B : Branch n, pairWeight e B * branchCost B π) = 2 * sepCost e π := by
  have hmem (a : Fin n) (B : Branch n) (hB : B ∈ π.parts) : a ∈ B ↔ π.part a = B := by
    constructor
    · exact π.part_eq_of_mem hB
    · intro h; rw [← h]; exact π.mem_part (mem_univ _)
  have hx : sepCost e π = if e 1 ∈ π.part (e 0) then 0 else 1 := by
    unfold sepCost
    by_cases h : e 1 ∈ π.part (e 0) <;> simp [restricted_bot_iff, h]
  rw [hx]
  by_cases hab : e 1 ∈ π.part (e 0)
  · have he : π.part (e 1) = π.part (e 0) :=
      π.part_eq_of_mem (π.part_mem.mpr (mem_univ _)) hab
    simp only [hab, ite_true, mul_zero]
    apply Finset.sum_eq_zero
    intro B _
    by_cases hB : B ∈ π.parts
    · simp [pairWeight, derivedAt, branchCost, hB, hmem _ _ hB, he]
    · simp [branchCost, hB]
  · have he : π.part (e 0) ≠ π.part (e 1) := by
      intro h
      apply hab
      rw [h]
      exact π.mem_part (mem_univ _)
    have ht (B : Branch n) :
        pairWeight e B * branchCost B π =
          (if π.part (e 0) = B then (1 : ℝ) else 0) +
          if π.part (e 1) = B then 1 else 0 := by
      by_cases hB : B ∈ π.parts
      · by_cases ha : π.part (e 0) = B
        · have hb : π.part (e 1) ≠ B := fun hb => he (ha.trans hb.symm)
          simp [pairWeight, derivedAt, branchCost, hB, hmem _ _ hB, ha, hb]
        · by_cases hb : π.part (e 1) = B <;>
            simp [pairWeight, derivedAt, branchCost, hB, hmem _ _ hB, ha, hb]
      · have hh (a : Fin n) : π.part a ≠ B :=
          fun h => hB (h ▸ π.part_mem.mpr (mem_univ a))
        simp [branchCost, hB, hh]
    simp_rw [ht]
    norm_num [hab, sum_add_distrib, sum_ite_eq]

private theorem sum_weighted_exposure (F : PartitionRateFamily) (n : ℕ)
    (e : Fin 2 ↪ Fin n) (p : History n) :
    (∑ B : Branch n, ENNReal.ofReal (pairWeight e B) * branchExposure F n p B) =
      2 * (F.chains n).costBefore {⊤} (sepCost e) p := by
  unfold branchExposure RateChain.costBefore
  simp_rw [← ENNReal.tsum_mul_left]
  have hswap (f : Branch n → ℕ → ℝ≥0∞) :
      (∑ B : Branch n, ∑' k : ℕ, f B k) = ∑' k : ℕ, ∑ B : Branch n, f B k := by
    calc
      _ = ∑' B : Branch n, ∑' k : ℕ, f B k :=
        (tsum_fintype (fun B : Branch n => ∑' k : ℕ, f B k)).symm
      _ = ∑' k : ℕ, ∑' B : Branch n, f B k := ENNReal.tsum_comm
      _ = _ := tsum_congr fun k => tsum_fintype (fun B : Branch n => f B k)
  rw [hswap]
  refine tsum_congr fun k => ?_
  by_cases htop : p.1 k ∈ ({⊤} : Finset (Parts n))
  · simp [htop]
  · simp only [htop, ite_false]
    calc
      _ = ∑ B : Branch n, ENNReal.ofReal
          (pairWeight e B * (branchCost B (p.1 k) * (F.chains n).holdTime p k)) := by
        apply sum_congr rfl
        intro B _
        rw [ENNReal.ofReal_mul (pairWeight_nonneg e B)]
      _ = ENNReal.ofReal (2 * (sepCost e (p.1 k) * (F.chains n).holdTime p k)) := by
        by_cases hh : 0 ≤ (F.chains n).holdTime p k
        · rw [← ENNReal.ofReal_sum_of_nonneg]
          · congr 1
            simp_rw [← mul_assoc]
            rw [← sum_mul, part_weight]
          · intro B _
            exact mul_nonneg (pairWeight_nonneg e B) (mul_nonneg
              (by unfold branchCost; split_ifs <;> norm_num) hh)
        · have ht : ∀ B : Branch n, ENNReal.ofReal
              (pairWeight e B * (branchCost B (p.1 k) * (F.chains n).holdTime p k)) = 0 := by
            intro B
            apply ENNReal.ofReal_eq_zero.mpr
            apply mul_nonpos_of_nonneg_of_nonpos (pairWeight_nonneg e B)
            apply mul_nonpos_of_nonneg_of_nonpos _ (le_of_not_ge hh)
            unfold branchCost
            split_ifs <;> norm_num
          simp only [ht, sum_const_zero]
          symm
          apply ENNReal.ofReal_eq_zero.mpr
          have hs : 0 ≤ sepCost e (p.1 k) := by unfold sepCost; split_ifs <;> norm_num
          exact mul_nonpos_of_nonneg_of_nonpos (by norm_num)
            (mul_nonpos_of_nonneg_of_nonpos hs (le_of_not_ge hh))
      _ = _ := by rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num

private theorem integrable_mean_pair (F : PartitionRateFamily) (hF : F.Coarsens)
    {r : ℝ} (hr : 0 < r) (hpair : (F.chains 2).Q ⊥ ⊤ = r) {n : ℕ}
    (θ : ℝ≥0) (e : Fin 2 ↪ Fin n) :
    Integrable (fun z : Observation n => pairDifference e z.2) (markedLaw F n θ) ∧
      (∫ z : Observation n, pairDifference e z.2 ∂markedLaw F n θ) = (θ : ℝ) / r := by
  let ρ := (F.chains n).jumpHoldLaw ⊥
  let T (p : History n) := (F.chains n).costBefore {⊤} (sepCost e) p
  let K := branchMarkKernel F n θ
  let rates (p : History n) (B : Branch n) :=
    θ / 2 * Real.toNNReal (branchExposure F n p B).toReal
  have hT : Measurable T := measurable_exposure F n (sepCost e)
  have hE : (∫⁻ p, T p ∂ρ) = ENNReal.ofReal (1 / r) :=
    lintegral_integrated_separation F hF hr hpair e
  have hTfin : (∫⁻ p, T p ∂ρ) ≠ ⊤ := by rw [hE]; exact ENNReal.ofReal_ne_top
  have hiT : Integrable (fun p => (T p).toReal) ρ :=
    integrable_toReal_of_lintegral_ne_top hT.aemeasurable hTfin
  have hclade : ∀ᵐ p ∂ρ, ∀ B : Branch n, branchExposure F n p B < ⊤ := by
    rw [ae_all_iff]
    intro B
    exact ae_lt_top (measurable_exposure F n (branchCost B))
      (lintegral_exposure_ne_top F hF hr hpair fun π => by
        unfold branchCost; split_ifs <;> norm_num)
  have hmean : (fun p => ∫ marks, pairDifference e marks ∂K p) =ᵐ[ρ]
      (fun p => (θ : ℝ) * (T p).toReal) := by
    filter_upwards [hclade] with p hp
    change (∫ marks, ∑ B : Branch n, pairWeight e B * (marks B : ℝ)
      ∂Measure.pi (fun B => poissonMeasure (rates p B))) = _
    rw [pi_poisson_integral_weighted_count]
    have hsum := congrArg ENNReal.toReal (sum_weighted_exposure F n e p)
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_sum (fun B _ =>
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hp B).ne)] at hsum
    simp_rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (pairWeight_nonneg e _)] at hsum
    simp only [rates, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_ofNat,
      Real.coe_toNNReal _ ENNReal.toReal_nonneg]
    simp_rw [show ∀ B : Branch n, pairWeight e B *
      ((θ : ℝ) / 2 * (branchExposure F n p B).toReal) =
      ((θ : ℝ) / 2) * (pairWeight e B * (branchExposure F n p B).toReal) by
        intro B; ring]
    rw [← Finset.mul_sum, hsum]
    ring
  have hobs : Measurable (fun z : Observation n => pairDifference e z.2) :=
    (Measurable.of_discrete (f := pairDifference e)).comp measurable_snd
  have hi : Integrable (fun z : Observation n => pairDifference e z.2) (ρ ⊗ₘ K) := by
    apply (Measure.integrable_compProd_iff hobs.aestronglyMeasurable).mpr
    refine ⟨Filter.Eventually.of_forall fun p => ?_, ?_⟩
    · exact pi_poisson_integrable_weighted_count (rates p) (pairWeight e)
    · have hnon (marks : Branch n → ℕ) : 0 ≤ pairDifference e marks :=
        sum_nonneg fun B _ => mul_nonneg (pairWeight_nonneg e B) (Nat.cast_nonneg _)
      simp_rw [Real.norm_of_nonneg (hnon _)]
      exact (hiT.const_mul (θ : ℝ)).congr hmean.symm
  refine ⟨hi, ?_⟩
  change (∫ z : Observation n, pairDifference e z.2 ∂(ρ ⊗ₘ K)) = _
  rw [Measure.integral_compProd hi, integral_congr_ae hmean, integral_const_mul,
    integral_toReal hT.aemeasurable (ae_lt_top hT hTfin), hE,
    ENNReal.toReal_ofReal (by positivity)]
  ring

theorem mean_averagePairDifference (F : PartitionRateFamily) (hF : F.Coarsens)
    {r : ℝ} (hr : 0 < r) (hpair : (F.chains 2).Q ⊥ ⊤ = r) {n : ℕ} (hn : 2 ≤ n)
    (θ : ℝ≥0) :
    (∫ z : Observation n, averagePairDifference z.2 ∂markedLaw F n θ) = (θ : ℝ) / r := by
  let E := Fin 2 ↪ Fin n
  have hE : Nonempty E := ⟨⟨fun k => ⟨k, k.isLt.trans_le hn⟩,
    fun i j h => Fin.ext (congrArg (fun z : Fin n => z.val) h)⟩⟩
  have hpos : (0 : ℝ) < Fintype.card E := by exact_mod_cast Fintype.card_pos
  simp only [averagePairDifference, integral_div]
  rw [integral_finsetSum _ (fun e _ => (integrable_mean_pair F hF hr hpair θ e).1)]
  simp_rw [(integrable_mean_pair F hF hr hpair θ _).2, sum_const, card_univ, nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ hpos.ne'

end Rhone.Statistics.MarkedPartitionPairwise
