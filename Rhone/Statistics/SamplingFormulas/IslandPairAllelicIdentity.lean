/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Statistics.Structured.IslandPairWatterson
public import Rhone.Statistics.SpatialPairDesign.Laplace
public import Rhone.MarkovChain.JumpHoldLaplace
public import Rhone.Coalescent.VariableSizeCoalescent
public import Rhone.Analysis.ExpNegMoment

/-! # Infinite-alleles identity for a symmetric two-deme island pair -/

@[expose] public section
namespace Rhone.Statistics.IslandPairAllelicIdentity

open MeasureTheory ProbabilityTheory Finset Rhone.MarkovChain
open Rhone.Coalescent.IslandPair Rhone.Statistics.IslandPairWatterson
open Rhone.Analysis.ExpNegMoment Rhone.Statistics.Identifiability
open scoped ENNReal NNReal

inductive Label
  | ancestral
  | mutation (branch : Fin 2) (arrival : ℕ)
deriving DecidableEq

def sampleLabel (branch : Fin 2) : ℕ → Label
  | 0 => .ancestral
  | n + 1 => .mutation branch (n + 1)

theorem sampleLabel_identity_iff (u v : ℕ) :
    sampleLabel 0 u = sampleLabel 1 v ↔ u = 0 ∧ v = 0 := by
  cases u <;> cases v <;> simp [sampleLabel]

noncomputable def branchKernel (m c : ℝ) (hm : 0 < m) (hc : 0 < c)
    (μ : ℝ≥0) : Kernel (Path 2) ℕ where
  toFun p := poissonMeasure (μ * (pairTime 2 m c hm hc p).toNNReal)
  measurable' := Rhone.Probability.measurable_poissonMeasure.comp
    (measurable_const.mul (measurable_pairTime 2 m c hm hc).ennreal_toNNReal)

instance (m c : ℝ) (hm : 0 < m) (hc : 0 < c) (μ : ℝ≥0) :
    IsMarkovKernel (branchKernel m c hm hc μ) :=
  ⟨fun _ => by change IsProbabilityMeasure (poissonMeasure _); infer_instance⟩

noncomputable def markedPairLaw (m c : ℝ) (hm : 0 < m) (hc : 0 < c) (μ : ℝ≥0)
    (a b : Fin 2) : Measure (Path 2 × (ℕ × ℕ)) :=
  (chain 2 m c hm.le hc.le).jumpHoldLaw (some (a,b)) ⊗ₘ
    (branchKernel m c hm hc μ).prod (branchKernel m c hm hc μ)

instance (m c : ℝ) (hm : 0 < m) (hc : 0 < c) (μ : ℝ≥0) (a b : Fin 2) :
    IsProbabilityMeasure (markedPairLaw m c hm hc μ a b) := by
  unfold markedPairLaw
  infer_instance

noncomputable def identityProbability (m c : ℝ) (hm : 0 < m) (hc : 0 < c) (μ : ℝ≥0)
    (a b : Fin 2) : ℝ :=
  (markedPairLaw m c hm hc μ a b {z | sampleLabel 0 z.2.1 = sampleLabel 1 z.2.2}).toReal

private def cost (k : ℝ) : State 2 → ℝ
  | none => 0
  | some _ => k

private theorem cost_nonneg {k : ℝ} (hk : 0 ≤ k) (s : State 2) : 0 ≤ cost k s := by
  cases s <;> simp [cost, hk]

private theorem laplaceCost_eq_time (m c : ℝ) (hm : 0 < m) (hc : 0 < c)
    {k : ℝ} (hk : 0 ≤ k) (p : Path 2) (hp : ∀ l, 0 ≤ p.2 l) :
    (chain 2 m c hm.le hc.le).laplaceCost (cost k) p =
      expNeg (ENNReal.ofReal k * pairTime 2 m c hm hc p) := by
  let R := chain 2 m c hm.le hc.le
  let f : ℕ → ℝ≥0∞ := fun l =>
    if p.1 l ∈ ({none} : Finset (State 2)) then 0 else ENNReal.ofReal (1 * R.holdTime p l)
  have htime : pairTime 2 m c hm hc p = ∑' l, f l := rfl
  have hstep (l : ℕ) : R.discount (cost k) p l = expNeg (ENNReal.ofReal k * f l) := by
    have hh : 0 ≤ R.holdTime p l := div_nonneg (hp l) (R.rate_nonneg _)
    cases h : p.1 l with
    | none => simp [RateChain.discount, cost, f, h, expNeg_zero]
    | some v =>
      simp only [RateChain.discount, cost, f, h, mem_singleton, Option.some_ne_none,
        ↓reduceIte, one_mul, ← ENNReal.ofReal_mul hk, expNeg_ofReal (mul_nonneg hk hh),
        max_eq_right (mul_nonneg hk hh)]
  have hpartial (n : ℕ) : R.discountUpTo (cost k) p n =
      expNeg (ENNReal.ofReal k * ∑ l ∈ range n, f l) := by
    induction n with
    | zero => simp [RateChain.discountUpTo, expNeg_zero]
    | succ n ih =>
      rw [RateChain.discountUpTo, prod_range_succ, ← RateChain.discountUpTo, ih,
        hstep, sum_range_succ, mul_add, expNeg_add]
  have hlim := tendsto_atTop_iInf (R.discountUpTo_antitone (cost k) p)
  have hlim' := (continuous_expNeg.tendsto _).comp
    ((ENNReal.continuous_const_mul (a := ENNReal.ofReal k) (by simp)).tendsto _ |>.comp
      (ENNReal.tendsto_nat_tsum f))
  rw [htime]
  exact tendsto_nhds_unique hlim (hlim'.congr fun n => (hpartial n).symm)

private noncomputable def candidate (m c k : ℝ) : State 2 → ℝ
  | none => 1
  | some (a,b) => pairLaplacePotential 0 c m k (if a = b then 0 else 1)

private theorem laplace_eq_candidate (m c k : ℝ) (hm : 0 < m) (hc : 0 < c) (hk : 0 < k)
    (s : State 2) :
    (chain 2 m c hm.le hc.le).laplace (cost k) s = candidate m c k s := by
  let R := chain 2 m c hm.le hc.le
  have hD : pairLaplaceDenominator 0 c m k ≠ 0 := (pairLaplaceDenominator_pos 0 hc hm hk.le).ne'
  refine R.eqOn_of_holdFactor_fixed (cost_nonneg hk.le) (W := univ) (by simp [FinChain.IsClosedSet])
    ?_ (fun x _ => R.laplace_eq_holdFactor_mul (cost_nonneg hk.le) x) ?_ ?_ s (mem_univ _)
  · intro x _ hx
    cases x with
    | none => exact (hx rfl).elim
    | some z => exact (rate_some_pos 2 (by omega) m c hm hc z.1 z.2).ne'
  · intro x _
    apply R.eq_holdFactor_mul_of_generator (cost_nonneg hk.le x)
    intro hx
    cases x with
    | none => exact (hx (by simp [R, RateChain.rate, chain, generator, eventRate])).elim
    | some ab =>
      rcases ab with ⟨a,b⟩
      change cost k (some (a,b)) * candidate m c k (some (a,b)) =
        ∑ y, generator 2 m c (some (a,b)) y * candidate m c k y
      rw [generator_sum_mul, eventRate_sum_mul, total_eventRate 2 (by omega)]
      fin_cases a <;> fin_cases b <;>
        simp [cost, candidate, destinationRate, Fin.sum_univ_succ, pairLaplacePotential] <;>
        field_simp [hD] <;> simp_all [pairLaplaceDenominator] <;> ring
  · intro x _ hx
    cases x with
    | some ab => exact (hk.ne' hx).elim
    | none =>
      change R.laplace (cost k) none = 1
      apply R.laplace_eq_one_of_isClosedSet (cost_nonneg hk.le) (Z := {none})
      · exact (absorbing_set 2 m c hm.le hc.le).isClosedSet
      · intro y hy; simp only [mem_singleton] at hy; subst y; rfl
      · simp

theorem identityProbability_eq_potential (m c : ℝ) (hm : 0 < m) (hc : 0 < c) (μ : ℝ≥0)
    (hμ : 0 < μ) (a b : Fin 2) :
    identityProbability m c hm hc μ a b =
      pairLaplacePotential 0 c m (2 * (μ : ℝ)) (if a = b then 0 else 1) := by
  let R := chain 2 m c hm.le hc.le
  let ρ := R.jumpHoldLaw (some (a,b))
  let T := pairTime 2 m c hm hc
  let k : ℝ := 2 * (μ : ℝ)
  have hk : 0 < k := by exact mul_pos (by norm_num) (by exact_mod_cast hμ)
  have hE : (∫⁻ p, T p ∂ρ) ≠ ⊤ := by
    change (∫⁻ p, R.timeBefore {none} p ∂ρ) ≠ ⊤
    rw [lintegral_timeBefore 2 (by omega) m c hm hc]
    exact ENNReal.ofReal_ne_top
  have ht : ∀ᵐ p ∂ρ, T p < ⊤ := ae_lt_top (measurable_pairTime 2 m c hm hc) hE
  have hclock : ∀ᵐ p ∂ρ, ∀ j, 0 ≤ p.2 j :=
    Measure.quasiMeasurePreserving_snd.ae Rhone.Coalescent.ae_clockLaw_nonneg
  have hevent :
      {z : Path 2 × (ℕ × ℕ) | sampleLabel 0 z.2.1 = sampleLabel 1 z.2.2} =
        Set.univ ×ˢ ({0} ×ˢ {0}) := by
    ext z
    rcases z with ⟨p, u, v⟩
    simp [sampleLabel_identity_iff]
  unfold identityProbability markedPairLaw
  rw [hevent, Measure.compProd_apply_prod MeasurableSet.univ
    ((measurableSet_singleton _).prod (measurableSet_singleton _)), Measure.restrict_univ]
  change (∫⁻ p, ((branchKernel m c hm hc μ).prod (branchKernel m c hm hc μ)) p
    ({0} ×ˢ {0}) ∂ρ).toReal = _
  have hf : (∫⁻ p, ((branchKernel m c hm hc μ).prod (branchKernel m c hm hc μ)) p
      ({0} ×ˢ {0}) ∂ρ) = ∫⁻ p, R.laplaceCost (cost k) p ∂ρ := by
    apply lintegral_congr_ae
    filter_upwards [ht, hclock] with p hp hc'
    rw [laplaceCost_eq_time m c hm hc hk.le p hc', Kernel.prod_apply_prod]
    change poissonMeasure (μ * (T p).toNNReal) {0} * poissonMeasure (μ * (T p).toNNReal) {0} = _
    rw [poissonMeasure_singleton, pow_zero, mul_one]
    norm_num
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    change _ = expNeg (ENNReal.ofReal k * T p)
    conv_rhs =>
      rw [← ENNReal.ofReal_toReal hp.ne, ← ENNReal.ofReal_mul hk.le,
        expNeg_ofReal (mul_nonneg hk.le ENNReal.toReal_nonneg)]
    congr 2
    push_cast [ENNReal.coe_toNNReal_eq_toReal]
    dsimp [k]
    ring
  rw [hf]
  exact laplace_eq_candidate m c k hm hc hk (some (a,b))

theorem identity_same_deme_example :
    identityProbability (1 / 2) 1 (by norm_num) (by norm_num) (1 / 2) 0 0 = 2 / 5 := by
  rw [identityProbability_eq_potential _ _ _ _ _ (by norm_num)]
  norm_num [pairLaplacePotential, pairLaplaceDenominator]

theorem identity_split_example :
    identityProbability (1 / 2) 1 (by norm_num) (by norm_num) (1 / 2) 0 1 = 1 / 5 := by
  rw [identityProbability_eq_potential _ _ _ _ _ (by norm_num)]
  norm_num [pairLaplacePotential, pairLaplaceDenominator]

theorem no_common_pair_law_example :
    ¬ ∃ p : ℝ,
      identityProbability (1 / 2) 1 (by norm_num) (by norm_num) (1 / 2) 0 0 = p ∧
      identityProbability (1 / 2) 1 (by norm_num) (by norm_num) (1 / 2) 0 1 = p := by
  rw [identity_same_deme_example, identity_split_example]
  rintro ⟨p, hs, hd⟩
  linarith

theorem no_common_ewens_parameter_example :
    ¬ ∃ θ : ℝ,
      identityProbability (1 / 2) 1 (by norm_num) (by norm_num) (1 / 2) 0 0 = 1 / (1 + θ) ∧
      identityProbability (1 / 2) 1 (by norm_num) (by norm_num) (1 / 2) 0 1 = 1 / (1 + θ) := by
  rintro ⟨θ, hs, hd⟩
  exact no_common_pair_law_example ⟨1 / (1 + θ), hs, hd⟩

end Rhone.Statistics.IslandPairAllelicIdentity
