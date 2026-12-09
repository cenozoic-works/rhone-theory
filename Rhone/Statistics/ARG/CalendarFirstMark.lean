/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.ARG.ARGKingmanLabelledLumping
public import Rhone.MarkovChain.PerronFrobenius.SemigroupEigenpayoff
public import Rhone.MarkovChain.JumpProcesses.TimeChangedReward
public import Rhone.Statistics.SamplingFormulas.VariableSizePairAllelicIdentity
public import Rhone.Coalescent.Cannings.FiniteNotEwens

/-! # Focal pair survival across a change of size in a linked genealogy -/

@[expose] public section
noncomputable section
namespace Rhone.Statistics.ARGCalendarFirstMark

open MeasureTheory ProbabilityTheory Coalescent Rhone.MarkovChain Finset
open Rhone.Coalescent.ARGKingmanLabelledLumping
open scoped NNReal ENNReal

local instance : MeasurableSpace (State 2) := ⊤
local instance : DiscreteMeasurableSpace (State 2) := ⟨fun _ => trivial⟩

private def unmerged (π : Parts 2) : ℝ := if π = ⊥ then 1 else 0

private theorem eigen (π : Parts 2) :
    ∑ σ, (partitionChain (Fin 2)).Q π σ * unmerged σ = (-1 : ℝ) * unmerged π := by
  classical
  simp only [unmerged, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true]
  change partitionQ π ⊥ = _
  by_cases h : π = ⊥
  · subst π
    norm_num [partitionQ, self_notMem_merges, Finpartition.card_bot, coalRate]
  · have hn : (⊥ : Parts 2) ∉ merges π := fun hm => h (le_bot_iff.mp (le_of_mem_merges hm))
    simp [partitionQ, hn, h, Ne.symm h]

def splitReward (x : State 2) : ℝ≥0∞ := if projectA x = ⊥ then 1 else 0

/-- Probability of observing two unmerged focal lineages on the actual jump/hold path. -/
theorem split_at (ρ t : ℝ≥0) (x : State 2) :
    (∫⁻ p, splitReward ((legalChain 2 ρ ρ.property).observedState (t : ℝ) p)
      ∂(legalChain 2 ρ ρ.property).jumpHoldLaw x) =
      ENNReal.ofReal (Real.exp (-(t:ℝ))) * splitReward x := by
  classical
  let : TopologicalSpace (State 2) := ⊥
  let : DiscreteTopology (State 2) := ⟨rfl⟩
  let R := legalChain 2 ρ ρ.property
  rw [R.lintegral_observed_reward]
  simp only [splitReward, ite_mul, one_mul, zero_mul, ← sum_filter]
  let fibre := Finset.univ.filter (fun y : State 2 => projectA y = ⊥)
  let weight (y : State 2) : ℝ := R.semigroup t x y
  have hL := (legalChain_lumps_projectA 2 ρ ρ.property).sum_semigroup_fibre t x (⊥ : Parts 2)
  calc
    _ = ENNReal.ofReal (∑ y ∈ fibre, weight y) :=
      (ENNReal.ofReal_sum_of_nonneg (s := fibre) (f := weight)
        (fun y _ => R.semigroup_nonneg t.property x y)).symm
    _ = ENNReal.ofReal ((partitionChain (Fin 2)).semigroup t (projectA x) ⊥) :=
      congrArg ENNReal.ofReal hL
    _ = _ := by
      have h := (partitionChain (Fin 2)).semigroup_eigenpayoff unmerged (-1) eigen t (projectA x)
      simp only [unmerged, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ,
        ite_true, neg_one_mul] at h
      rw [h]
      split <;> simp_all

/-- The remote epoch begins in the labelled state reached at the end of the recent epoch. -/
def splitAcross (ρ₁ ρ₂ u v : ℝ≥0) : ℝ≥0∞ :=
  let recent := legalChain 2 ρ₁ ρ₁.property
  let ancient := legalChain 2 ρ₂ ρ₂.property
  ∫⁻ p, (∫⁻ q, splitReward (ancient.observedState (v:ℝ) q)
    ∂ancient.jumpHoldLaw (recent.observedState (u:ℝ) p)) ∂recent.jumpHoldLaw (sampleStart 2)

theorem splitAcross_eq (ρ₁ ρ₂ u v : ℝ≥0) :
    splitAcross ρ₁ ρ₂ u v = ENNReal.ofReal (Real.exp (-((u:ℝ)+(v:ℝ)))) := by
  unfold splitAcross
  simp only [split_at]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, split_at]
  simp only [splitReward, projectA_sampleStart, ↓reduceIte, mul_one]
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  congr 2
  ring

open VariableSizeWatterson VariableSizePairAllelicIdentity

def recentClock (τ t : ℝ) : ℝ≥0 := Real.toNNReal (2 * min (max 0 t) τ)
def ancientClock (τ t : ℝ) : ℝ≥0 := Real.toNNReal (max 0 (t-τ))

theorem totalClock {τ : ℝ} (hτ : 0 < τ) (t : ℝ) :
    (recentClock τ t : ℝ) + (ancientClock τ t : ℝ) =
      cumIntensity (twoEpochSize τ (1/2) 1) (max 0 t) := by
  let x := max 0 t
  have hx : 0 ≤ x := le_max_left _ _
  have hS := two_epoch_schedule hτ (by norm_num : (0:ℝ)<1/2) (by norm_num : (0:ℝ)<1)
  change (Real.toNNReal (2 * min x τ) : ℝ) + (Real.toNNReal (max 0 (t-τ)) : ℝ) = _
  rw [Real.coe_toNNReal _ (mul_nonneg (by norm_num) (le_min hx hτ.le)),
    Real.coe_toNNReal _ (le_max_left _ _)]
  by_cases h : x ≤ τ
  · have hm : x ∈ Set.Icc (changeTimes τ 0) (changeTimes τ (0+1)) := by
      simpa [changeTimes] using (show x ∈ Set.Icc 0 τ from ⟨hx,h⟩)
    rw [min_eq_left h, max_eq_left (by have ht : t ≤ x := le_max_right _ _; linarith : t-τ ≤ 0),
      twoEpochSize, cumIntensity_piecewiseSize_of_mem_Icc hS (by decide : 0<1) hm]
    simp [changeTimes, epochSizes, epochIntensity]
    ring
  · have hxt : x = t := by
      change max 0 t = t
      apply max_eq_right
      by_contra! hn
      exact h (by simpa [x, max_eq_left hn.le] using hτ.le)
    have hm : changeTimes τ 1 ≤ x := by simpa [changeTimes] using (le_of_not_ge h)
    have htτ : 0 ≤ t-τ := by rw [← hxt]; linarith
    rw [min_eq_right (le_of_not_ge h), max_eq_right htτ, twoEpochSize,
      cumIntensity_piecewiseSize_of_le hS hm]
    suffices 2 * τ + (t - τ) = (τ - 0) / (1 / 2) + (x - τ) / (1 : ℝ) by
      simpa [changeTimes, epochSizes, epochIntensity] using this
    rw [← hxt]
    ring

/-- The two labelled terminal branches have independent first marks of calendar rate θ/2.
They differ in type exactly when their first mark encounters two unmerged blocks. -/
def agreement (ρ : ℝ≥0) (τ : ℝ) (θ : ℝ≥0) : ℝ≥0∞ :=
  1 - ∫⁻ s, splitAcross (ρ/2) ρ (recentClock τ s) (ancientClock τ s)
    ∂(((expMeasure ((θ:ℝ)/2)).prod (expMeasure ((θ:ℝ)/2))).map
      (fun ab : ℝ × ℝ => min ab.1 ab.2))

theorem agreement_eq (ρ : ℝ≥0) {τ : ℝ} (hτ : 0 < τ) (θ : ℝ≥0) (hθ : 0 < θ) :
    agreement ρ τ θ = identityMass (twoEpochSize τ (1/2) 1) θ := by
  have hp : (0:ℝ)<θ := by exact_mod_cast hθ
  have hr : 0<(θ:ℝ)/2 := by positivity
  unfold agreement
  rw [ContinuousTimeGenealogy.map_min_expMeasure hr hr, add_halves]
  simp only [splitAcross_eq, totalClock hτ]
  have hs := identityMass_add_survival
    (ν := twoEpochSize τ (1/2) 1)
    (isSizeFunction_piecewiseSize (two_epoch_schedule hτ (by norm_num) (by norm_num))) θ hθ
  rw [← hs, ENNReal.add_sub_cancel_right]
  exact ne_top_of_le_ne_top ENNReal.one_ne_top (hs ▸ le_add_self)

theorem agreement_log_two_pair (ρ : ℝ≥0) :
    (agreement ρ (Real.log 2) 2).toReal = 47 / 96 := by
  rw [agreement_eq ρ (by positivity) _ (by norm_num),
    twoEpoch_identity (by positivity) (by norm_num) (by norm_num) _ (by norm_num)]
  norm_num
  have he : Real.exp (-(Real.log 2 * 4)) = 1/16 := by
    rw [show -(Real.log 2 * 4) = -(4:ℕ)*Real.log 2 by ring, neg_mul, Real.exp_neg,
      Real.exp_nat_mul, Real.exp_log (by norm_num : (0:ℝ)<2)]
    norm_num
  rw [he]
  norm_num

theorem arg_varying_size_ewens_counterexample :
    (agreement 1 (Real.log 2) 2).toReal ≠
      CanningsFiniteEwens.ewensOneBlockMass 2 2 := by
  rw [agreement_log_two_pair, CanningsFiniteEwens.ewensOneBlockMass_pair _ (by norm_num)]
  norm_num

/-- Operational time at the registered pair hazard 1+t; calendar time is clamped before zero. -/
def acceleratingClock (t : ℝ) : ℝ≥0 :=
  let s := max 0 t
  ⟨s + s^2/2, add_nonneg (le_max_left _ _) (by positivity)⟩

def splitOnPath (ρ t : ℝ≥0) : ℝ≥0∞ :=
  let R := legalChain 2 ρ ρ.property
  MeasureTheory.lintegral (R.jumpHoldLaw (sampleStart 2))
    (fun p => splitReward (R.observedState (t:ℝ) p))

theorem splitOnPath_eq (ρ t : ℝ≥0) :
    splitOnPath ρ t = ENNReal.ofReal (Real.exp (-(t:ℝ))) := by
  change (∫⁻ p, splitReward ((legalChain 2 ρ ρ.property).observedState (t:ℝ) p)
    ∂(legalChain 2 ρ ρ.property).jumpHoldLaw (sampleStart 2)) = _
  rw [split_at]
  simp [splitReward, projectA_sampleStart]

def firstMarkPairAgreement (ρ θ : ℝ≥0) (clock : ℝ → ℝ≥0) : ℝ≥0∞ :=
  let first := ((expMeasure ((θ:ℝ)/2)).prod (expMeasure ((θ:ℝ)/2))).map
    (fun ab : ℝ × ℝ => min ab.1 ab.2)
  1 - ∫⁻ t, splitOnPath ρ (clock t) ∂first

private theorem flat_first_mark {θ : ℝ} (hp : 0 < θ) :
    (∫⁻ t, ENNReal.ofReal (Real.exp (-(max 0 t))) ∂expMeasure θ) =
      ENNReal.ofReal (θ / (θ + 1)) := by
  let _ := isProbabilityMeasure_expMeasure hp
  have h := ContinuousTimeGenealogy.prob_first_mark_A hp (show (0:ℝ)<1 by norm_num)
  rw [← h, Measure.prod_apply (measurableSet_lt measurable_fst measurable_snd)]
  apply lintegral_congr_ae
  filter_upwards [ContinuousTimeGenealogy.ae_nonneg_expMeasure hp] with t ht
  change ENNReal.ofReal (Real.exp (-(max 0 t))) = expMeasure 1 (Set.Ioi t)
  rw [Rhone.Probability.expMeasure_Ioi one_pos ht, max_eq_right ht, one_mul]

/-- For every strictly positive calendar mutation rate, the smooth accelerating
clock strictly increases agreement on the labelled recombining genealogy. -/
theorem smooth_pair_gt_ewens (ρ θ : ℝ≥0) (hθ : 0 < θ) :
    CanningsFiniteEwens.ewensOneBlockMass θ 2 <
      (firstMarkPairAgreement ρ θ acceleratingClock).toReal := by
  have hp : (0 : ℝ) < θ := by exact_mod_cast hθ
  have hr : (0 : ℝ) < θ / 2 := by positivity
  let η := expMeasure (θ:ℝ)
  let _ : IsProbabilityMeasure η := isProbabilityMeasure_expMeasure hp
  let f (t : ℝ) := ENNReal.ofReal (Real.exp (-(acceleratingClock t:ℝ)))
  let g (t : ℝ) := ENNReal.ofReal (Real.exp (-(max 0 t)))
  have hflat : (∫⁻ t, g t ∂η) = ENNReal.ofReal ((θ:ℝ)/(θ+1)) := flat_first_mark hp
  have hbound : (∫⁻ t, f t ∂η) ≤ 1 := by
    calc
      _ ≤ ∫⁻ _ : ℝ, (1:ℝ≥0∞) ∂η := lintegral_mono fun t => by
        dsimp [f]
        exact ENNReal.ofReal_le_one.mpr
          (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (acceleratingClock t).property))
      _ = _ := by simp
  have hfin := ne_top_of_le_ne_top ENNReal.one_ne_top hbound
  have hg : Measurable g := by dsimp [g]; fun_prop
  have hpos : ∀ᵐ t ∂η, 0 < t := by
    apply (mem_ae_iff_prob_eq_one (measurableSet_Ioi (a := (0:ℝ)))).mpr
    dsimp [η]
    simp [Rhone.Probability.expMeasure_Ioi hp]
  have hlt : (∫⁻ t, f t ∂η) < ∫⁻ t, g t ∂η := by
    apply lintegral_strict_mono (IsProbabilityMeasure.ne_zero η) hg.aemeasurable hfin
    filter_upwards [hpos] with t ht
    change ENNReal.ofReal (Real.exp (-(max 0 t + (max 0 t)^2/2))) <
      ENNReal.ofReal (Real.exp (-(max 0 t)))
    rw [max_eq_right ht.le]
    apply (ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _)).mpr
    apply Real.exp_lt_exp.mpr
    nlinarith [sq_pos_of_pos ht]
  rw [hflat] at hlt
  have hreal := (ENNReal.toReal_lt_toReal hfin ENNReal.ofReal_ne_top).mpr hlt
  rw [ENNReal.toReal_ofReal (by positivity : (0:ℝ)≤θ/(θ+1))] at hreal
  rw [CanningsFiniteEwens.ewensOneBlockMass_pair _ hp]
  unfold firstMarkPairAgreement
  rw [ContinuousTimeGenealogy.map_min_expMeasure hr hr, add_halves]
  simp only [splitOnPath_eq]
  change 1 / (1+(θ:ℝ)) < (1-(∫⁻ t, f t ∂η)).toReal
  rw [ENNReal.toReal_sub_of_le hbound ENNReal.one_ne_top, ENNReal.toReal_one]
  have hsum : 1 / (1+(θ:ℝ)) + (θ:ℝ)/(θ+1) = 1 := by
    rw [add_comm 1 (θ:ℝ), ← add_div, add_comm 1 (θ:ℝ), div_self (by positivity)]
  linarith

end Rhone.Statistics.ARGCalendarFirstMark
