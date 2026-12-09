/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.ARG.SelectedPairClockDiscount

/-! # Joint Laplace transform of two selected pairs on the full interval ARG path -/

@[expose] public section

namespace Rhone.Coalescent.IntervalProcess

open MeasureTheory ProbabilityTheory SmcSupport Rhone.MarkovChain IntervalCounts
  SelectedPairClockState Filter Topology
open scoped ENNReal

def selectedPairLabels {N : ℕ} (i j : Fin N) : Fin 2 → Fin N := ![i,j]

private noncomputable def selectedIdsAt {N : ℕ} (ω : EventPath) (q : GenomicProbe) (i j : Fin N)
    (n : ℕ) : Fin 2 → ℕ := fun v => ancestorLabel N ω q (selectedPairLabels i j v) n

private theorem selectedIdsAt_injective_iff {N : ℕ} (ω : EventPath) (q : GenomicProbe)
    (i j : Fin N) (n : ℕ) :
    Function.Injective (selectedIdsAt ω q i j n) ↔
      ancestorLabel N ω q i n ≠ ancestorLabel N ω q j n := by
  constructor
  · intro h he
    exact (by decide : (0 : Fin 2) ≠ 1) (h (show selectedIdsAt ω q i j n 0 =
      selectedIdsAt ω q i j n 1 from he))
  · intro h u v he
    fin_cases u <;> fin_cases v
    · rfl
    · exact (h he).elim
    · exact (h he.symm).elim
    · rfl

private theorem selectedPairClockCost_eq_labels {N : ℕ} (ω : EventPath)
    (x y : GenomicProbe) (i j k l : Fin N) (n : ℕ) (a b : ℝ) :
    selectedPairClockCost a b
        (selectedPairClockState (selectedIdsAt ω x i j n) (selectedIdsAt ω y k l n)) =
      (if ancestorLabel N ω x i n = ancestorLabel N ω x j n then 0 else a) +
        (if ancestorLabel N ω y k n = ancestorLabel N ω y l n then 0 else b) := by
  unfold selectedPairClockState
  simp only [selectedCarrierIds_card_eq_two_iff, selectedIdsAt_injective_iff]
  split_ifs <;> simp_all [selectedPairClockCost]

private theorem pairDiscount_add (a b t s : ℝ) :
    pairDiscount a t s * pairDiscount b t s = pairDiscount (a+b) t s := by
  unfold pairDiscount
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  congr 2
  ring

private noncomputable def jointPrefix {N : ℕ} (a b : ℝ) (x y : GenomicProbe)
    (i j k l : Fin N) (ω : EventPath) (n : ℕ) : ℝ≥0∞ :=
  sampledPairPrefix a x i j ω n * sampledPairPrefix b y k l ω n

private theorem jointPrefix_succ {N : ℕ} (a b : ℝ) (x y : GenomicProbe)
    (i j k l : Fin N) (ω : EventPath) (n : ℕ) :
    jointPrefix a b x y i j k l ω (n+1) =
      jointPrefix a b x y i j k l ω n *
        pairDiscount (selectedPairClockCost a b (selectedPairClockState
          (selectedIdsAt ω x i j n) (selectedIdsAt ω y k l n)))
          (ω n).1.1 (ω (n+1)).1.1 := by
  unfold jointPrefix
  simp only [sampledPairPrefix, Finset.prod_range_succ, selectedPairClockCost_eq_labels,
    ← pairDiscount_add]
  ac_rfl

private noncomputable def jointValue {N : ℕ} (a b : ℝ) (x y : GenomicProbe)
    (i j k l : Fin N) (ψ : SelectedPairClockState → ℝ) (ω : EventPath) (n : ℕ) : ℝ≥0∞ :=
  jointPrefix a b x y i j k l ω n * ENNReal.ofReal
    (ψ (selectedPairClockState (selectedIdsAt ω x i j n) (selectedIdsAt ω y k l n)))

private theorem selectedIdsAt_measurable_piLE {N : ℕ} (x : GenomicProbe) (i j : Fin N) (n : ℕ) :
    Measurable[Filtration.piLE (X := fun _ : ℕ => AugmentedState) n]
      (fun ω => selectedIdsAt ω x i j n) := by
  let _ : MeasurableSpace EventPath :=
    Filtration.piLE (X := fun _ : ℕ => AugmentedState) n
  exact measurable_pi_iff.mpr fun v =>
    SmcPrime.ancestorLabel_measurable_piLE N x (selectedPairLabels i j v) n n le_rfl

set_option maxHeartbeats 2000000 in
private theorem jointValue_measurable {N : ℕ} (a b : ℝ) (x y : GenomicProbe)
    (i j k l : Fin N) (ψ : SelectedPairClockState → ℝ) (n : ℕ) :
    Measurable (fun ω => jointValue a b x y i j k l ψ ω n) := by
  have hP (d : ℝ) (q : GenomicProbe) (u v : Fin N) :
      Measurable (fun ω => sampledPairPrefix d q u v ω n) :=
    (sampledPairPrefix_measurable d q u v n).mono
      ((Filtration.piLE (X := fun _ : ℕ => AugmentedState)).le n) le_rfl
  have hI (q : GenomicProbe) (u v : Fin N) :
      Measurable (fun ω => selectedIdsAt ω q u v n) :=
    measurable_pi_iff.mpr fun t => ancestorLabel_measurable N q (selectedPairLabels u v t) n
  let G (p : (Fin 2 → ℕ) × (Fin 2 → ℕ)) :=
    ENNReal.ofReal (ψ (selectedPairClockState p.1 p.2))
  have hG : Measurable G := measurable_of_countable _
  have hV : Measurable (fun ω : EventPath =>
      G (selectedIdsAt ω x i j n, selectedIdsAt ω y k l n)) :=
    hG.comp ((hI x i j).prodMk (hI y k l))
  exact ((hP a x i j).mul (hP b y k l)).mul hV

set_option maxHeartbeats 2000000 in
private theorem jointValue_lintegral_succ (R : ℝ) (hR : 0 ≤ R) {N : ℕ}
    (x y : GenomicProbe) (hxy : x < y) (i j k l : Fin N) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (n : ℕ) :
    let ψ := selectedPairClockPotential a b (R * ((y.val : ℝ) - (x.val : ℝ)))
      (mul_nonneg hR (sub_nonneg.mpr (Rat.cast_le.mpr hxy.le)))
    ∫⁻ ω, jointValue a b x y i j k l ψ ω (n+1)
        ∂(eventProcess false R).pathLaw (initialState N, (0, .inl ())) =
      ∫⁻ ω, jointValue a b x y i j k l ψ ω n
        ∂(eventProcess false R).pathLaw (initialState N, (0, .inl ())) := by
  dsimp only
  let ψ := selectedPairClockPotential a b (R * ((y.val : ℝ) - (x.val : ℝ)))
    (mul_nonneg hR (sub_nonneg.mpr (Rat.cast_le.mpr hxy.le)))
  let D := AugmentedState × (Fin 2 → ℕ) × (Fin 2 → ℕ) × ℝ≥0∞
  let H : EventPath → D := fun ω => (ω n, selectedIdsAt ω x i j n,
    selectedIdsAt ω y k l n, jointPrefix a b x y i j k l ω n)
  have hH : Measurable[Filtration.piLE (X := fun _ : ℕ => AugmentedState) n] H :=
    (Rhone.MarkovChain.DiscreteProcess.measurable_eval_piLE n).prodMk
      ((selectedIdsAt_measurable_piLE x i j n).prodMk
        ((selectedIdsAt_measurable_piLE y k l n).prodMk
          ((sampledPairPrefix_measurable a x i j n).mul (sampledPairPrefix_measurable b y k l n))))
  let F : D × AugmentedState → ℝ≥0∞ := fun p =>
    p.1.2.2.2 * (pairDiscount (selectedPairClockCost a b (selectedPairClockState
      p.1.2.1 p.1.2.2.1)) p.1.1.1.1 p.2.1.1 *
      ENNReal.ofReal (ψ (selectedPairClockState
        (fun i => ancestorStep p.1.1.1 p.2.2.2 x (p.1.2.1 i))
        (fun j => ancestorStep p.1.1.1 p.2.2.2 y (p.1.2.2.1 j)))))
  have hF : Measurable F := by
    have hU : Measurable (fun p : D × AugmentedState => p.1.2.1) := measurable_fst.snd.fst
    have hV : Measurable (fun p : D × AugmentedState => p.1.2.2.1) :=
      measurable_fst.snd.snd.fst
    have htime : Measurable (fun p : D × AugmentedState => (p.1.1.1.1, p.2.1.1)) :=
      measurable_fst.fst.fst.fst.prodMk measurable_snd.fst.fst
    have hc : Measurable (fun p : D × AugmentedState => selectedPairClockCost a b
        (selectedPairClockState p.1.2.1 p.1.2.2.1)) :=
      (measurable_of_countable (fun p : (Fin 2 → ℕ) × (Fin 2 → ℕ) =>
        selectedPairClockCost a b (selectedPairClockState p.1 p.2))).comp (hU.prodMk hV)
    have hUpdate (q : GenomicProbe) (u : D × AugmentedState → Fin 2 → ℕ) (hu : Measurable u) :
        Measurable (fun p : D × AugmentedState =>
          fun i => ancestorStep p.1.1.1 p.2.2.2 q (u p i)) :=
      measurable_pi_iff.mpr fun j => (ancestorStep_measurable q).comp
        (measurable_fst.fst.fst.prodMk (measurable_snd.snd.snd.prodMk
          ((measurable_pi_apply j).comp hu)))
    have hv := (measurable_of_countable (fun p : (Fin 2 → ℕ) × (Fin 2 → ℕ) =>
      ENNReal.ofReal (ψ (selectedPairClockState p.1 p.2)))).comp
        ((hUpdate x _ hU).prodMk (hUpdate y _ hV))
    have hP : Measurable (fun p : D × AugmentedState => p.1.2.2.2) :=
      measurable_fst.snd.snd.snd
    exact hP.mul ((pairDiscount_measurable.comp (hc.prodMk htime)).mul hv)
  have hstep (ω : EventPath) : jointValue a b x y i j k l ψ ω (n+1) = F (H ω, ω (n+1)) := by
    simp only [jointValue, jointPrefix_succ, mul_assoc]
    all_goals rfl
  change (∫⁻ ω, jointValue a b x y i j k l ψ ω (n+1) ∂_) =
    ∫⁻ ω, jointValue a b x y i j k l ψ ω n ∂_
  rw [lintegral_congr hstep]
  rw [Rhone.MarkovChain.IntervalProcess.pathLaw_lintegral_adapted_step _ _ n hH
    measurable_fst (fun _ => rfl) hF]
  apply lintegral_congr_ae
  filter_upwards [eventProcess_chronologicalAncestryPath N false R] with ω hω
  change (∫⁻ w, jointPrefix a b x y i j k l ω n * _ ∂eventKernel false R (ω n)) = _
  rw [lintegral_const_mul']
  · unfold jointValue
    exact congrArg (jointPrefix a b x y i j k l ω n * ·)
      (eventKernel_selectedPairClock_discount R hR x y hxy (ω n) (hω.valid n)
        (selectedIdsAt ω x i j n) (selectedIdsAt ω y k l n)
        (fun v => hω.ancestorCarried x (selectedPairLabels i j v) n)
        (fun v => hω.ancestorCarried y (selectedPairLabels k l v) n) ha hb)
  · unfold jointPrefix sampledPairPrefix
    exact ENNReal.mul_ne_top (ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top)
      (ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top)

set_option maxHeartbeats 1000000 in
theorem fullARG_joint_sampledPair_laplace_eq_potential (N : ℕ)
    (R : ℝ) (hR : 0 ≤ R) (x y : GenomicProbe) (hxy : x < y)
    (i j k l : Fin N) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    let ψ := selectedPairClockPotential a b (R * ((y.val : ℝ) - (x.val : ℝ)))
      (mul_nonneg hR (sub_nonneg.mpr (Rat.cast_le.mpr hxy.le)))
    ∫⁻ g, ENNReal.ofReal (Real.exp (-(a * (g x i j).toReal + b * (g y k l).toReal)))
      ∂fullARGGenealogyLaw N R =
      ENNReal.ofReal (ψ (selectedPairClockState
        (fun v => (selectedPairLabels i j v).val) (fun v => (selectedPairLabels k l v).val))) := by
  dsimp only
  let ρ := R * ((y.val : ℝ) - (x.val : ℝ))
  have hρ : 0 ≤ ρ := mul_nonneg hR (sub_nonneg.mpr (Rat.cast_le.mpr hxy.le))
  let ψ := selectedPairClockPotential a b ρ hρ
  let μ := (eventProcess false R).pathLaw (initialState N, (0, .inl ()))
  let D (ω : EventPath) (n : ℕ) := jointValue a b x y i j k l ψ ω n
  let p₀ := ψ (selectedPairClockState
    (fun v => (selectedPairLabels i j v).val) (fun v => (selectedPairLabels k l v).val))
  have hval (n : ℕ) : ∫⁻ ω, D ω n ∂μ = ENNReal.ofReal p₀ := by
    induction n with
    | zero =>
      have h0 (ω : EventPath) : D ω 0 = ENNReal.ofReal p₀ := by
        simp only [D, p₀, jointValue, jointPrefix, sampledPairPrefix, Finset.range_zero,
          Finset.prod_empty, one_mul]
        rfl
      simp only [h0, lintegral_const, measure_univ, mul_one]
    | succ m ih => exact (jointValue_lintegral_succ R hR x y hxy i j k l ha hb m).trans ih
  have hbound : ∀ n, ∀ᵐ ω ∂μ, D ω n ≤ (fun _ : EventPath => (1 : ℝ≥0∞)) ω := by
    intro n
    filter_upwards [eventProcess_chronologicalAncestryPath N false R] with ω hω
    have hP (θ : ℝ) (hθ : 0 ≤ θ) (q : GenomicProbe) (u v : Fin N) :
        sampledPairPrefix θ q u v ω n ≤ 1 := by
      unfold sampledPairPrefix
      refine Finset.prod_le_one fun m _ => ?_
      have hc : 0 ≤ (if ancestorLabel N ω q u m = ancestorLabel N ω q v m then 0 else θ) := by
        split_ifs
        · exact le_rfl
        · exact hθ
      exact ENNReal.ofReal_le_one.mpr
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hc
          (sub_nonneg.mpr (hω.time_monotone (by omega))))))
    exact mul_le_one' (mul_le_one' (hP a ha x i j) (hP b hb y k l))
      (ENNReal.ofReal_le_one.mpr (selectedPairClockPotential_mem ha hb hρ _).2)
  let F (ω : EventPath) :=
    ENNReal.ofReal (Real.exp (-(a * (genealogyObservation N ω x i j).toReal +
      b * (genealogyObservation N ω y k l).toReal)))
  have hlim : ∀ᵐ ω ∂μ, Tendsto (D ω) atTop (𝓝 (F ω)) := by
    filter_upwards [eventProcess_chronologicalAncestryPath N false R,
      eventProcess_liveCount_reaches_one N R hR] with ω hω hterm
    obtain ⟨K, hK⟩ := hterm
    have he (q : GenomicProbe) (u v : Fin N) :
        ancestorLabel N ω q u K = ancestorLabel N ω q v K := by
      have hk := (materialCount_le (fun a => materialContains a (q.val : ℝ)) (ω K).1).trans
        (hK K le_rfl)
      exact ancestorLabel_eq_of_carrierCount_le_one hω q K hk u v
    have hA := sampledPairPrefix_eventually_constant ω hω x i j a ⟨K, he x i j⟩
    have hB := sampledPairPrefix_eventually_constant ω hω y k l b ⟨K, he y k l⟩
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop K, hA, hB] with n hn hA' hB'
    have heA := ancestorLabel_equal_later N ω x i j K n hn (he x i j)
    have heB := ancestorLabel_equal_later N ω y k l K n hn (he y k l)
    have hs : selectedPairClockState (selectedIdsAt ω x i j n) (selectedIdsAt ω y k l n) =
        done := by
      simp [selectedPairClockState, selectedCarrierIds_card_eq_two_iff,
        selectedIdsAt_injective_iff, heA, heB]
    simp only [D, jointValue, jointPrefix, hA', hB', hs, ψ, selectedPairClockPotential,
      ENNReal.ofReal_one, mul_one, F]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2
    ring
  have hT := tendsto_lintegral_of_dominated_convergence (fun _ => (1 : ℝ≥0∞))
    (fun n => jointValue_measurable a b x y i j k l ψ n) hbound (by simp) hlim
  have heq : ∫⁻ ω, F ω ∂μ = ENNReal.ofReal p₀ := by
    apply tendsto_nhds_unique hT
    change Tendsto (fun n => ∫⁻ ω, D ω n ∂μ) atTop (𝓝 _)
    simp_rw [hval]
    exact tendsto_const_nhds
  have hm (q : GenomicProbe) (u v : Fin N) : Measurable (fun g : Genealogy N => g q u v) :=
    (measurable_pi_apply v).comp ((measurable_pi_apply u).comp (measurable_pi_apply q))
  have hΦ : Measurable (fun g : Genealogy N =>
      ENNReal.ofReal (Real.exp (-(a * (g x i j).toReal + b * (g y k l).toReal)))) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      (((ENNReal.measurable_toReal.comp (hm x i j)).const_mul a).add
        ((ENNReal.measurable_toReal.comp (hm y k l)).const_mul b)).neg)
  rw [fullARGGenealogyLaw, lintegral_map hΦ (genealogyObservation_measurable N)]
  exact heq

end Rhone.Coalescent.IntervalProcess
