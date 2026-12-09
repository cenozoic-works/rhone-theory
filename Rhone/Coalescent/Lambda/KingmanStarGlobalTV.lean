/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.Lambda.KingmanStarEndpoint
public import Rhone.Coalescent.Xi.InfinitePathMarginals

/-! # The whole-population compact path laws of Kingman and a star mixture are singular -/

@[expose] public section

namespace Rhone.Coalescent.ExchangeablePartition

open Filter Finset MeasureTheory Rhone.Coalescent Rhone.MarkovChain Rhone.Probability
open PartitionRateFamily Rhone.MarkovChain.External.RandomTrees.Skorokhod
open scoped Topology ENNReal NNReal

attribute [local instance] xiPartitionMeasurableSpace xiPartitionDiscreteMeasurableSpace

variable [∀ n, MetricSpace (XiPrefixState n)]

noncomputable def xiPopulationWindowLaw (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ] (T : ℝ≥0) :
    Measure (Set.Icc (0 : ℝ≥0) T → EInf) :=
  (xiGlobalPartitionPathLaw Ξ).map (fun (p : GlobalPartitionPath) t => p.val t)

instance (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ] (T : ℝ≥0) :
    IsProbabilityMeasure (xiPopulationWindowLaw Ξ T) := by
  unfold xiPopulationWindowLaw
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_pi_iff.2 fun (t : Set.Icc (0 : ℝ≥0) T) =>
      measurable_globalPartitionPath_eval t.val).aemeasurable).2
    inferInstance

private theorem populationWindow_prefix_event_real (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    (T : ℝ≥0) (t : Set.Icc (0 : ℝ≥0) T) (n : ℕ) (C : Set (XiPrefixState n)) :
    (xiPopulationWindowLaw Ξ T).real {p | transitionPrefix n (p t) ∈ C} =
      (((xiPartitionChain (α := Fin n) Ξ).semigroupChain t.val t.val.coe_nonneg).kernel ⊥).real
        C := by
  let f (p : Set.Icc (0 : ℝ≥0) T → EInf) := transitionPrefix n (p t)
  have hf : Measurable f := (measurable_transitionPrefix n).comp (measurable_pi_apply t)
  have hg : Measurable (fun (p : GlobalPartitionPath) (t : Set.Icc (0 : ℝ≥0) T) => p.val t) :=
    measurable_pi_iff.2 fun u => measurable_globalPartitionPath_eval u.val
  change (xiPopulationWindowLaw Ξ T).real (f ⁻¹' C) = _
  rw [← map_measureReal_apply hf MeasurableSet.of_discrete, xiPopulationWindowLaw,
    Measure.map_map hf hg]
  have hcomp : f ∘ (fun (p : GlobalPartitionPath) (t : Set.Icc (0 : ℝ≥0) T) => p.val t) =
      transitionPrefix n ∘ (fun p : GlobalPartitionPath => p.val t) := rfl
  rw [hcomp, ← Measure.map_map (measurable_transitionPrefix n)
    (measurable_globalPartitionPath_eval _),
    ← xiPathKernel_bot, map_xiPathKernel_eval]
  change ((transitionLaw (xiPartitionFamily Ξ) t.val ⊥).map (transitionPrefix n)).real C = _
  rw [transitionLaw_prefix]
  change (((xiPartitionChain (α := Fin n) Ξ).semigroupChain t.val t.val.coe_nonneg).kernel
    (transitionPrefix n ⊥)).real C = _
  have hb : transitionPrefix n (⊥ : EInf) = (⊥ : XiPrefixState n) := by
    classical
    apply eq_of_part_eq
    intro a
    ext b
    unfold transitionPrefix
    rw [finitePartitionOfSetoid_mem_part, part_bot, Finset.mem_singleton]
    exact Fin.val_injective.eq_iff.trans eq_comm
  rw [hb]

theorem kingmanStarXi_populationWindow_eventTV_eq_one (c e : ℝ≥0)
    (hc : 0 < (c : ℝ)) (he : 0 < (e : ℝ)) (T : ℝ≥0) (hT : 0 < T) :
    eventTV (xiPopulationWindowLaw (kingmanStarXi (c + e) 0) T)
      (xiPopulationWindowLaw (kingmanStarXi c e) T) = 1 := by
  let M := xiPopulationWindowLaw (kingmanStarXi (c + e) 0) T
  let N := xiPopulationWindowLaw (kingmanStarXi c e) T
  have hce : 0 < ((c + e : ℝ≥0) : ℝ) := by rw [NNReal.coe_add]; positivity
  have hinv : (1 : ℝ) / (c + e : ℝ≥0) < 1 / (c : ℝ) := by
    rw [NNReal.coe_add]
    exact (div_lt_div_iff₀ (add_pos hc he) hc).2 (by linarith)
  obtain ⟨a, hfa, hsa⟩ := exists_between hinv
  have ha : 0 < a := (by positivity : 0 < (1 : ℝ) / (c + e : ℝ≥0)).trans hfa
  have hfast : 1 < ((c + e : ℝ≥0) : ℝ) * a := by
    rw [mul_comm]
    exact (div_lt_iff₀ hce).1 hfa
  have hslow : (c : ℝ) * a < 1 := by
    rw [mul_comm]
    exact (lt_div_iff₀ hc).1 hsa
  let b (k : ℕ) := k + 1
  let s (k : ℕ) : ℝ := a / (b k : ℝ)
  have hs (k : ℕ) : 0 < s k := div_pos ha (by unfold b; positivity)
  have hs0 : Tendsto s atTop (𝓝 0) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat).const_mul a
    simpa only [b, s, Nat.cast_add, Nat.cast_one, mul_one_div, mul_zero] using h
  let t (k : ℕ) : Set.Icc (0 : ℝ≥0) T :=
    ⟨min T (Real.toNNReal (s k)), bot_le, min_le_left _ _⟩
  have htEq : ∀ᶠ k in atTop, (t k).val = Real.toNNReal (s k) := by
    have hTr : (0 : ℝ) < T := by exact_mod_cast hT
    filter_upwards [hs0.eventually_lt_const hTr] with k hk
    exact min_eq_right (by
      apply NNReal.coe_le_coe.mp
      rw [Real.coe_toNNReal _ (hs k).le]
      exact hk.le)
  let E (k : ℕ) := {p : Set.Icc (0 : ℝ≥0) T → EInf |
    (transitionPrefix (2 * b k) (p (t k))).parts.card ≤ b k}
  have hE (k : ℕ) : MeasurableSet (E k) := by
    change MeasurableSet ((transitionPrefix (2 * b k) ∘
      fun (p : Set.Icc (0 : ℝ≥0) T → EInf) => p (t k)) ⁻¹'
      {π : XiPrefixState (2 * b k) | π.parts.card ≤ b k})
    exact ((measurable_transitionPrefix (2 * b k)).comp (measurable_pi_apply (t k)))
      MeasurableSet.of_discrete
  let errFast (k : ℕ) : ℝ := 4 / ((b k : ℝ) * (((c + e : ℝ≥0) : ℝ) * a - 1) ^ 2)
  let errSlow (k : ℕ) : ℝ :=
    4 / ((b k : ℝ) * (1 - (c : ℝ) * a) ^ 2) + (1 - Real.exp (-(e : ℝ) * s k))
  have hLo : ∀ᶠ k in atTop, 1 - errFast k ≤ M.real (E k) := by
    filter_upwards [htEq] with k hk
    have ht : ((t k).val : ℝ) = s k := by rw [hk, Real.coe_toNNReal _ (hs k).le]
    have ht₀ : (0 : ℝ) ≤ (t k).val := (t k).val.coe_nonneg
    have ha' : (b k : ℝ) * ((c + e : ℝ≥0) : ℝ) * (t k).val =
        ((c + e : ℝ≥0) : ℝ) * a := by
      rw [ht]
      have : (b k : ℝ) ≠ 0 := by unfold b; positivity
      unfold s
      field_simp
    rw [show M.real (E k) = _ from populationWindow_prefix_event_real
      (kingmanStarXi (c + e) 0) T (t k) (2 * b k) {π | π.parts.card ≤ b k}]
    have h := kingmanStar_fast_kernel_half_event_lb (b k) (by unfold b; omega)
      c e hc _ ht₀ (ha'.symm ▸ hfast)
    rwa [ha'] at h
  have hHi : ∀ᶠ k in atTop, N.real (E k) ≤ errSlow k := by
    filter_upwards [htEq] with k hk
    have ht : ((t k).val : ℝ) = s k := by rw [hk, Real.coe_toNNReal _ (hs k).le]
    have ht₀ : (0 : ℝ) < (t k).val := ht.symm ▸ hs k
    let n := 2 * b k
    let V : ℝ := (t k).val
    let : MeasurableSpace (D V (XiPrefixState n)) := borel _
    let : BorelSpace (D V (XiPrefixState n)) := ⟨rfl⟩
    let : MeasurableSpace (D V (XiPrefixState n × XiPrefixState n)) := borel _
    let : BorelSpace (D V (XiPrefixState n × XiPrefixState n)) := ⟨rfl⟩
    have ha' : (b k : ℝ) * c * (t k).val = (c : ℝ) * a := by
      rw [ht]
      have : (b k : ℝ) ≠ 0 := by unfold b; positivity
      unfold s
      field_simp
    rw [show N.real (E k) = _ from populationWindow_prefix_event_real
      (kingmanStarXi c e) T (t k) (2 * b k) {π | π.parts.card ≤ b k}]
    have h := kingmanStar_mixed_kernel_half_event_ub (b k) (by unfold b; omega)
      c e hc ht₀ (ha'.symm ▸ hslow)
    rw [ha'] at h
    simpa only [errSlow, ← ht] using h
  have hInv : Tendsto (fun k => 1 / (b k : ℝ)) atTop (𝓝 0) := by
    simpa only [b, Nat.cast_add, Nat.cast_one] using tendsto_one_div_add_atTop_nhds_zero_nat
  have hErrFast : Tendsto errFast atTop (𝓝 0) := by
    have h := (hInv.const_mul 4).div_const ((((c + e : ℝ≥0) : ℝ) * a - 1) ^ 2)
    rw [mul_zero, zero_div] at h
    refine h.congr fun k => ?_
    dsimp [errFast]
    rw [div_mul_eq_div_div, mul_one_div]
  have hErrSlow : Tendsto errSlow atTop (𝓝 0) := by
    have hExp : Tendsto (fun k => 1 - Real.exp (-(e : ℝ) * s k)) atTop (𝓝 0) := by
      have hc : Continuous (fun z : ℝ => 1 - Real.exp (-(e : ℝ) * z)) := by fun_prop
      simpa [Function.comp_def] using hc.continuousAt.tendsto.comp hs0
    have h := ((hInv.const_mul 4).div_const ((1 - (c : ℝ) * a) ^ 2)).add hExp
    rw [mul_zero, zero_div, zero_add] at h
    refine h.congr fun k => ?_
    dsimp [errSlow]
    rw [div_mul_eq_div_div, mul_one_div]
  have hMass (k : ℕ) : (M.real (E k)) ≤ 1 :=
    (ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one : M (E k) ≤ 1)).trans_eq ENNReal.toReal_one
  have hML : Tendsto (fun k => M.real (E k)) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub hErrFast
    simp only [sub_zero] at h
    exact h.squeeze' tendsto_const_nhds hLo (Eventually.of_forall hMass)
  have hNL : Tendsto (fun k => N.real (E k)) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) hHi hErrSlow
  have hDiff : Tendsto (fun k => ENNReal.ofReal |M.real (E k) - N.real (E k)|) atTop (𝓝 1) :=
    by simpa [Function.comp_def] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hML.sub hNL).abs
  have hLe (k : ℕ) : ENNReal.ofReal |M.real (E k) - N.real (E k)| ≤ eventTV M N :=
    (eventTV_le_iff _ _ _).1 le_rfl (E k) (hE k)
  exact le_antisymm (eventTV_le_one M N) (le_of_tendsto' hDiff hLe)

end Rhone.Coalescent.ExchangeablePartition
