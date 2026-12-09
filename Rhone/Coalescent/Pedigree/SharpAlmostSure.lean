/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.Pedigree.Consecutive
public import Rhone.Coalescent.Pedigree.JointBounded
public import Rhone.MarkovChain.JumpProcesses.FiniteRatePathLaw

/-! # Sharp almost-sure compact convergence for independent pedigree sequences -/

@[expose] public section

namespace Rhone.Coalescent.PedigreeConditioning

open MeasureTheory ProbabilityTheory Filter Topology Rhone.MarkovChain
open External.RandomTrees.Skorokhod

variable {A : Type*} [Fintype A]

private theorem eventually_one_le_mendelKingmanGeneration (p : ℕ → ℕ)
    (hGrow : Tendsto p atTop atTop) {t : ℝ} (ht : 0 < t) :
    ∀ᶠ n in atTop, 1 ≤ ⌊t / mendelKingmanStep A (p n)⌋₊ := by
  let K (m : ℕ) := 2 * (m + Fintype.card A + 1)
  have hK : Tendsto (fun m => (K m : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp
      (tendsto_atTop_mono (f := id) (fun m => by dsimp [K, id]; omega) tendsto_id)
  filter_upwards [(hK.comp hGrow).eventually_ge_atTop (1 / t)] with n hn
  apply (Nat.one_le_floor_iff _).mpr
  rw [mendelKingmanStep, one_div, div_inv_eq_mul]
  exact (div_le_iff₀ ht).mp hn |>.trans_eq (mul_comm _ _)

variable [DecidableEq A] {T : ℝ}

private theorem exists_mendelKingman_semigroup_bot_gt_half (hT : 0 < T) :
    ∃ t : ℝ, 0 < t ∧ t < T ∧ (1 / 2 : ℝ) < (partitionChain A).semigroup t ⊥ ⊥ := by
  let R := partitionChain A
  have h0 : R.semigroup 0 ⊥ ⊥ = 1 := by rw [R.semigroup_zero]; simp
  have hC := (R.hasDerivAt_semigroup 0 ⊥ ⊥).continuousAt.tendsto
  have hE := hC.eventually_const_lt (show (1 / 2 : ℝ) < R.semigroup 0 ⊥ ⊥ by rw [h0]; norm_num)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hE
  let t := min (r / 2) (T / 2)
  have ht : 0 < t := lt_min (half_pos hr) (half_pos hT)
  have htT : t < T := (min_le_right _ _).trans_lt (half_lt_self hT)
  have htr : t < r := (min_le_left _ _).trans_lt (half_lt_self hr)
  have hbt : t ∈ Metric.ball (0 : ℝ) r := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht]
    exact htr
  exact ⟨t, ht, htT, hball hbt⟩

variable [MetricSpace (MendelPartition A)] [SecondCountableTopology (MendelPartition A)]
  [MeasurableSpace (MendelPartition A)] [DiscreteMeasurableSpace (MendelPartition A)]
  [BorelSpace (MendelPartition A)]
  [MeasurableSpace (D T (MendelPartition A))] [BorelSpace (D T (MendelPartition A))]

private theorem mendelQuenchedGridPathLaw_real_bot_le_pairSurvival (hT : 0 < T) (m : ℕ)
    (x : A → GeneSlot (MendelKingmanPop A m)) (G : ℕ → PedigreeLayer (MendelKingmanPop A m))
    {a b : A} (hab : a ≠ b) :
    (mendelQuenchedGridPathLaw hT m x G : Measure (D T (MendelPartition A))).real
        {w | w ⟨T, hT.le, le_rfl⟩ = ⊥} ≤
      pedigreePairSurvival G 0 ⌊T / mendelKingmanStep A m⌋₊ (x a, x b) := by
  let f (w : ℕ → A → GeneSlot (MendelKingmanPop A m)) :=
    integerGridPath (mendelKingmanStep A m) hT (fun n => kerPartition (w n))
  have hf : Measurable f := (measurable_integerGridPath (mendelKingmanStep A m) hT).comp
    (measurable_kerPartitionTrace m)
  change ((mendelSamplePathLaw G 0 x).map f).real {w | w ⟨T, hT.le, le_rfl⟩ = ⊥} ≤ _
  have hMeas : MeasurableSet {w : D T (MendelPartition A) | w ⟨T, hT.le, le_rfl⟩ = ⊥} :=
    (continuous_skorokhod_eval_top (S := MendelPartition A) hT.le).measurable
      (measurableSet_singleton ⊥)
  rw [map_measureReal_apply hf hMeas, ← mendelSamplePathLaw_real_pair_survival G 0 _ x a b]
  let _ := isProbabilityMeasure_mendelSamplePathLaw G 0 x
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro w hw
  have he : kerPartition (w ⌊T / mendelKingmanStep A m⌋₊) = ⊥ := by
    have h : f w ⟨T, hT.le, le_rfl⟩ = ⊥ := hw
    dsimp only [f] at h
    rwa [integerGridPath_apply (mendelKingmanStep_pos m) hT] at h
  intro h
  have hmem : b ∈ (kerPartition (w ⌊T / mendelKingmanStep A m⌋₊)).part a :=
    (mem_part_kerPartition _).mpr h
  rw [he, part_bot] at hmem
  exact hab (Finset.mem_singleton.mp hmem).symm

private theorem mendelKingmanCompactLaw_real_bot_eq_semigroup (hT : 0 < T) :
    (mendelKingmanCompactLaw (A := A) hT : Measure (D T (MendelPartition A))).real
        {w | w ⟨T, hT.le, le_rfl⟩ = ⊥} =
      (partitionChain A).semigroup T ⊥ ⊥ := by
  let R := partitionChain A
  let t : Set.Icc (0 : ℝ) T := ⟨T, hT.le, le_rfl⟩
  have h := R.pathProbabilityMeasure_real_cylinder ⊥ hT (fun _ : Fin 1 => t)
    (monotone_const : Monotone (fun _ : Fin 1 => t)) (fun _ => ⊥)
  rw [R.fddMass_one] at h
  have he : {w : D T (MendelPartition A) | w t = ⊥} =
      {w | ∀ i : Fin 1, w ((fun _ : Fin 1 => t) i) = ⊥} := by
    ext w
    exact ⟨fun hw _ => hw, fun hw => hw 0⟩
  change (mendelKingmanCompactLaw (A := A) hT : Measure (D T (MendelPartition A))).real
    {w | w t = ⊥} = _
  rw [he]
  exact h

theorem ae_not_tendsto_mendelQuenchedCompact_of_not_summable
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hT : 0 < T) (p : ℕ → ℕ) (hGrow : Tendsto p atTop atTop)
    (hDiverge : ¬ Summable (fun n => 1 / (Fintype.card (MendelKingmanPop A (p n)) : ℝ)))
    (x : (n : ℕ) → A → GeneSlot (MendelKingmanPop A (p n)))
    (hx : ∀ n, Function.Injective (x n)) {a b : A} (hab : a ≠ b)
    (G : (n : ℕ) → Ω → ℕ → PedigreeLayer (MendelKingmanPop A (p n)))
    (hG : ∀ n, Measurable (G n))
    (hLaw : ∀ n, μ.map (G n) = mendelPedigreeLaw (MendelKingmanPop A (p n)))
    (hIndep : iIndepFun (fun n ω => G n ω 0) μ) :
    ∀ᵐ ω ∂μ, ¬ Tendsto (fun n => mendelQuenchedGridPathLaw hT (p n) (x n) (G n ω))
      atTop (𝓝 (mendelKingmanCompactLaw (A := A) hT)) := by
  let I (n : ℕ) := MendelKingmanPop A (p n)
  have hFirst (n : ℕ) : Measurable (fun ω => G n ω 0) :=
    (measurable_pi_apply 0).comp (hG n)
  have hUniform (n : ℕ) : μ.map (fun ω => G n ω 0) =
      (PMF.uniformOfFintype (PedigreeLayer (I n))).toMeasure := by
    change μ.map ((fun w : ℕ → PedigreeLayer (I n) => w 0) ∘ G n) = _
    rw [← Measure.map_map (measurable_pi_apply 0) (hG n), hLaw n, mendelPedigreeLaw,
      Measure.infinitePi_map_eval]
  have hRare := ae_frequently_pedigreePairSurvival_le_half_of_not_summable μ I
    G hFirst hUniform hIndep (fun n => (x n a, x n b))
    (fun n h => hab (hx n h)) hDiverge
  obtain ⟨t, ht, htT, hBot⟩ := exists_mendelKingman_semigroup_bot_gt_half (A := A) hT
  let : MeasurableSpace (D t (MendelPartition A)) := borel _
  let : BorelSpace (D t (MendelPartition A)) := ⟨rfl⟩
  let : MeasurableSpace (Unit → D t (MendelPartition A)) := borel _
  let : BorelSpace (Unit → D t (MendelPartition A)) := ⟨rfl⟩
  let e (w : D t (MendelPartition A)) := w ⟨t, ht.le, le_rfl⟩
  have he : Continuous e := continuous_skorokhod_eval_top ht.le
  have hTicks := eventually_one_le_mendelKingmanGeneration (A := A) p hGrow ht
  filter_upwards [hRare] with ω hω
  intro hTend
  have hJoint := tendsto_mendelQuenchedJoint_of_larger_horizon (fun _ : Unit => t)
    (fun _ => ht) hT (fun _ => htT) p x (fun n => G n ω) hTend
  have hSmall := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hJoint
    (continuous_apply ())
  rw [map_mendelKingmanJointCompactLaw_apply] at hSmall
  simp_rw [map_mendelQuenchedJointGridPathLaw_apply] at hSmall
  let E : Set (D t (MendelPartition A)) := {w | e w = ⊥}
  have hOpen : IsOpen E := (isOpen_discrete ({⊥} : Set (MendelPartition A))).preimage he
  have hClosed : IsClosed E := (isClosed_singleton (x := (⊥ : MendelPartition A))).preimage he
  have hNull : (mendelKingmanCompactLaw (A := A) ht : Measure _)
      (frontier E) = 0 := by
    have hClopen : IsClopen E := ⟨hClosed, hOpen⟩
    simp [hClopen]
  have hE := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hSmall hNull
  have hReal := (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp hE
  change Tendsto (fun n =>
    (mendelQuenchedGridPathLaw ht (p n) (x n) (G n ω) : Measure _).real E) atTop
      (𝓝 ((mendelKingmanCompactLaw (A := A) ht : Measure _).real E)) at hReal
  have hLimit : (mendelKingmanCompactLaw (A := A) ht : Measure _).real E =
      (partitionChain A).semigroup t ⊥ ⊥ :=
    mendelKingmanCompactLaw_real_bot_eq_semigroup ht
  rw [hLimit] at hReal
  have hTooLarge := hReal.eventually_const_lt hBot
  refine frequently_false _ ((hω.and_eventually (hTicks.and hTooLarge)).mono fun n hn => ?_)
  have hLE := mendelQuenchedGridPathLaw_real_bot_le_pairSurvival ht (p n) (x n) (G n ω) hab
  have hLE' := hLE.trans (hn.1 _ hn.2.1)
  exact (not_lt_of_ge hLE') hn.2.2

theorem ae_tendsto_mendelQuenchedCompact_iff_summable
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hT : 0 < T) (p : ℕ → ℕ) (hGrow : Tendsto p atTop atTop)
    (x : (n : ℕ) → A → GeneSlot (MendelKingmanPop A (p n)))
    (hx : ∀ n, Function.Injective (x n)) {a b : A} (hab : a ≠ b)
    (G : (n : ℕ) → Ω → ℕ → PedigreeLayer (MendelKingmanPop A (p n)))
    (hG : ∀ n, Measurable (G n))
    (hLaw : ∀ n, μ.map (G n) = mendelPedigreeLaw (MendelKingmanPop A (p n)))
    (hIndep : iIndepFun (fun n ω => G n ω 0) μ) :
    ∀ᵐ ω ∂μ,
      Tendsto (fun n => mendelQuenchedGridPathLaw hT (p n) (x n) (G n ω)) atTop
        (𝓝 (mendelKingmanCompactLaw (A := A) hT)) ↔
      Summable (fun n => 1 / (Fintype.card (MendelKingmanPop A (p n)) : ℝ)) := by
  by_cases h : Summable (fun n => 1 / (Fintype.card (MendelKingmanPop A (p n)) : ℝ))
  · exact (ae_tendsto_mendelQuenchedCompact_of_summable μ hT p h x hx G hG hLaw).mono
      (fun _ hw => ⟨fun _ => h, fun _ => hw⟩)
  · exact (ae_not_tendsto_mendelQuenchedCompact_of_not_summable μ hT p hGrow h
      x hx hab G hG hLaw hIndep).mono (fun _ hw => ⟨fun hc => (hw hc).elim, fun hs => (h hs).elim⟩)

end Rhone.Coalescent.PedigreeConditioning
