/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.Xi.KingmanPairMarks
public import Rhone.Coalescent.Xi.PoissonColourStream

/-! # Finite-prefix graphical clocks for joint paintbox and Kingman events -/

@[expose] public section

noncomputable section

namespace Rhone.Coalescent.ExchangeablePartition

open Finset Filter MeasureTheory ProbabilityTheory Rhone.MarkovChain
open Rhone.MarkovChain.External.RandomTrees.Skorokhod
open scoped ENNReal NNReal
attribute [local instance] xiPartitionMeasurableSpace xiPartitionDiscreteMeasurableSpace

/-- Source: schweinsberg2000, sec. 3, eq. (15)–(18), Prop. 12. -/
def xiBinaryColourIntensity (n : ℕ) : Measure (ℕ → ℕ) :=
  ∑ p ∈ xiBinaryPairs n, Measure.dirac (xiBinaryColour p.1.val p.2.val)

private theorem xiBinaryColourIntensity_univ (n : ℕ) :
    xiBinaryColourIntensity n Set.univ = (xiBinaryPairs n).card := by
  simp [xiBinaryColourIntensity, Measure.finsetSum_apply]

/-- Source: schweinsberg2000, sec. 3, eq. (15)–(18), Prop. 12. -/
def xiHybridColourIntensity (Ξ : Measure RankedMass) (κ : ℝ≥0) (n : ℕ) :
    Measure (ℕ → ℕ) :=
  (xiEventIntensityMeasure Ξ).bind rankedColourKernel + (κ : ℝ≥0∞) • xiBinaryColourIntensity n

private theorem xiHybridColourIntensity_univ (Ξ : Measure RankedMass) (κ : ℝ≥0) (n : ℕ) :
    xiHybridColourIntensity Ξ κ n Set.univ =
      xiEventIntensityMeasure Ξ Set.univ + (κ : ℝ≥0∞) * (xiBinaryPairs n).card := by
  rw [xiHybridColourIntensity, Measure.add_apply, Measure.smul_apply, smul_eq_mul,
    Measure.bind_apply MeasurableSet.univ (Kernel.aemeasurable _), xiBinaryColourIntensity_univ]
  simp

/-- Source: schweinsberg2000, sec. 3, eq. (15)–(18), Prop. 12. -/
def xiHybridRate (Ξ : Measure RankedMass) (κ : ℝ≥0) (n : ℕ) : ℝ≥0 :=
  (xiHybridColourIntensity Ξ κ n Set.univ).toNNReal

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem xiHybridRate_eq (Ξ : Measure RankedMass) (κ : ℝ≥0) (n : ℕ)
    (hfin : xiEventIntensityMeasure Ξ Set.univ ≠ ∞) :
    xiHybridRate Ξ κ n = xiPaintboxEventRate Ξ + κ * (n.choose 2 : ℝ≥0) := by
  rw [xiHybridRate, xiHybridColourIntensity_univ, xiBinaryPairs_card,
    ENNReal.toNNReal_add hfin (by finiteness), ENNReal.toNNReal_mul]
  simp [xiPaintboxEventRate]

private theorem xiHybridColourIntensity_univ_ne_top (Ξ : Measure RankedMass) (κ : ℝ≥0) (n : ℕ)
    (hfin : xiEventIntensityMeasure Ξ Set.univ ≠ ∞) :
    xiHybridColourIntensity Ξ κ n Set.univ ≠ ∞ := by
  rw [xiHybridColourIntensity_univ]
  exact ENNReal.add_ne_top.mpr ⟨hfin, ENNReal.mul_ne_top ENNReal.coe_ne_top (by simp)⟩

/-- Source: schweinsberg2000, sec. 3, eq. (15)–(18), Prop. 12. -/
theorem xiHybridRate_pos (Ξ : Measure RankedMass) (κ : ℝ≥0) (n : ℕ)
    (h₀ : xiEventIntensityMeasure Ξ Set.univ ≠ 0) (hfin : xiEventIntensityMeasure Ξ Set.univ ≠ ∞) :
    0 < xiHybridRate Ξ κ n := by
  apply ENNReal.toNNReal_pos _ (xiHybridColourIntensity_univ_ne_top Ξ κ n hfin)
  rw [xiHybridColourIntensity_univ]
  exact ((bot_lt_iff_ne_bot.mpr h₀).trans_le (self_le_add_right _ _)).ne'

/-- Source: schweinsberg2000, sec. 3, eq. (15)–(18), Prop. 12. -/
def xiHybridColourLaw (Ξ : Measure RankedMass) (κ : ℝ≥0) (n : ℕ) : Measure (ℕ → ℕ) :=
  (xiHybridColourIntensity Ξ κ n Set.univ)⁻¹ • xiHybridColourIntensity Ξ κ n

/-- Source: schweinsberg2000, sec. 3, eq. (15)–(18), Prop. 12. -/
theorem xiHybridColourLaw_probability (Ξ : Measure RankedMass) (κ : ℝ≥0) (n : ℕ)
    (h₀ : xiEventIntensityMeasure Ξ Set.univ ≠ 0) (hfin : xiEventIntensityMeasure Ξ Set.univ ≠ ∞) :
    IsProbabilityMeasure (xiHybridColourLaw Ξ κ n) := by
  have hr : (xiHybridColourIntensity Ξ κ n Set.univ) ≠ 0 :=
    fun he => (xiHybridRate_pos Ξ κ n h₀ hfin).ne' (by simp [xiHybridRate, he])
  constructor
  rw [xiHybridColourLaw, Measure.smul_apply, smul_eq_mul,
    ENNReal.inv_mul_cancel hr (xiHybridColourIntensity_univ_ne_top Ξ κ n hfin)]

private theorem xiBinaryColourIntensity_map_real_offDiag {n : ℕ} (π σ : XiPrefixState n)
    (hne : σ ≠ π) :
    ((xiBinaryColourIntensity n).map (xiLeastCoagulate π)).real {σ} =
      (partitionChain (Fin n)).Q π σ := by
  classical
  rw [measureReal_def,
    Measure.map_apply (measurable_xiLeastCoagulate π) (measurableSet_singleton σ),
    xiBinaryColourIntensity, Measure.finsetSum_apply]
  simp only [Measure.dirac_apply' _
    (measurable_xiLeastCoagulate π (measurableSet_singleton σ)),
    Set.indicator_apply, Set.mem_preimage, Set.mem_singleton_iff, Pi.one_apply]
  rw [sum_boole, ENNReal.toReal_natCast]
  change (((xiBinaryPairs n).filter fun p =>
    xiBinaryCoagulate π p.1.val p.2.val = σ).card : ℝ) = _
  rw [xiBinaryPairs_count_transition π σ hne, partitionChain_Q, partitionQ, ite_eq_right hne,
    sub_zero]
  split_ifs <;> norm_num

private theorem xiPaintboxColourIntensity_map {n : ℕ} (Ξ : Measure RankedMass)
    (π : XiPrefixState n) :
    ((xiEventIntensityMeasure Ξ).bind rankedColourKernel).map (xiLeastCoagulate π) =
      (xiEventIntensityMeasure Ξ).bind (xiPaintboxKernel π) := by
  ext A hA
  have hm := measurable_xiLeastCoagulate π
  rw [Measure.map_apply hm hA, Measure.bind_apply (hm hA) (Kernel.aemeasurable _),
    Measure.bind_apply hA (Kernel.aemeasurable _)]
  apply lintegral_congr
  intro p
  have hp := congrArg (fun μ : Measure (XiPrefixState n) => μ A)
    (iidColourMeasure_map_xiLeastCoagulate p π)
  rwa [Measure.map_apply hm hA] at hp

private theorem xiHybridColourIntensity_map_real_offDiag (Ξ : Measure RankedMass)
    [IsFiniteMeasure Ξ] (κ : ℝ≥0) {n : ℕ} (π σ : XiPrefixState n) (hne : σ ≠ π)
    (hfin : xiEventIntensityMeasure Ξ Set.univ ≠ ∞) {p₀ : RankedMass}
    (hzero : paintboxCollisionMass p₀ = 0) :
    ((xiHybridColourIntensity Ξ κ n).map (xiLeastCoagulate π)).real {σ} =
      (xiPartitionChain (Ξ + κ • Measure.dirac p₀)).Q π σ := by
  have hm := measurable_xiLeastCoagulate π
  have hfinite :
      (xiEventIntensityMeasure Ξ).bind (xiPaintboxKernel π) {σ} ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (measure_mono (Set.subset_univ _))
    rw [Measure.bind_apply MeasurableSet.univ (Kernel.aemeasurable _)]
    simpa
  have hbinary : ((xiBinaryColourIntensity n).map (xiLeastCoagulate π)) {σ} ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (measure_mono (Set.subset_univ _))
    rw [Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ, xiBinaryColourIntensity_univ]
    exact ENNReal.natCast_ne_top _
  rw [xiHybridColourIntensity, Measure.map_add _ _ hm, Measure.map_smul _ hm.aemeasurable,
    xiPaintboxColourIntensity_map, measureReal_def, Measure.add_apply, Measure.smul_apply,
    smul_eq_mul, ENNReal.toReal_add hfinite (ENNReal.mul_ne_top ENNReal.coe_ne_top hbinary),
    ENNReal.toReal_mul, ENNReal.coe_toReal, ← measureReal_def, ← measureReal_def,
    xiEventIntensity_bind_real_singleton_of_ne Ξ π σ hne hfin,
    xiBinaryColourIntensity_map_real_offDiag π σ hne,
    xiPartitionChain_add_zero_atom_Q Ξ κ p₀ hzero,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]

/-- Source: schweinsberg2000, sec. 3, eq. (15)–(18), Prop. 12. -/
def xiHybridMarkChain (Ξ : Measure RankedMass) (κ : ℝ≥0) (n : ℕ)
    (h₀ : xiEventIntensityMeasure Ξ Set.univ ≠ 0) (hfin : xiEventIntensityMeasure Ξ Set.univ ≠ ∞) :
    FinChain (XiPrefixState n) where
  P π σ := ((xiHybridColourLaw Ξ κ n).map (xiLeastCoagulate π)).real {σ}
  nonneg _ _ := measureReal_nonneg
  row_sum π := by
    let _ := xiHybridColourLaw_probability Ξ κ n h₀ hfin
    let _ := (Measure.isProbabilityMeasure_map_iff
      (measurable_xiLeastCoagulate π).aemeasurable
      (μ := xiHybridColourLaw Ξ κ n)).mpr inferInstance
    rw [sum_measureReal_singleton, Finset.coe_univ, probReal_univ]

/-- Source: schweinsberg2000, sec. 3, eq. (15)–(18), Prop. 12. -/
theorem xiHybridMarkChain_P (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    (κ : ℝ≥0) (n : ℕ) (h₀ : xiEventIntensityMeasure Ξ Set.univ ≠ 0)
    (hfin : xiEventIntensityMeasure Ξ Set.univ ≠ ∞) {p₀ : RankedMass}
    (hzero : paintboxCollisionMass p₀ = 0) :
    (xiHybridMarkChain Ξ κ n h₀ hfin).P =
      1 + (xiHybridRate Ξ κ n : ℝ)⁻¹ •
        (xiPartitionChain (α := Fin n) (Ξ + κ • Measure.dirac p₀)).Q := by
  classical
  let C := xiHybridMarkChain Ξ κ n h₀ hfin
  let R := xiPartitionChain (α := Fin n) (Ξ + κ • Measure.dirac p₀)
  let r := xiHybridRate Ξ κ n
  have hnorm : ((xiHybridColourIntensity Ξ κ n Set.univ)⁻¹).toReal = (r : ℝ)⁻¹ := by
    rw [ENNReal.toReal_inv]
    rfl
  funext π σ
  change C.P π σ = (1 + (r : ℝ)⁻¹ • R.Q) π σ
  have hoff (τ : XiPrefixState n) (hne : τ ≠ π) : C.P π τ = (r : ℝ)⁻¹ * R.Q π τ := by
    change ((xiHybridColourLaw Ξ κ n).map (xiLeastCoagulate π)).real {τ} = _
    rw [xiHybridColourLaw, Measure.map_smul _ (measurable_xiLeastCoagulate π).aemeasurable,
      measureReal_def, Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul, hnorm,
      ← measureReal_def, xiHybridColourIntensity_map_real_offDiag Ξ κ π τ hne hfin hzero]
  rw [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases hne : σ ≠ π
  · rw [ite_eq_right hne.symm, zero_add, hoff σ hne]
  · have he : σ = π := not_not.mp hne
    subst σ
    simp only [ite_true]
    have hc := C.row_sum π
    have hr := R.row_sum π
    rw [← add_sum_erase univ _ (mem_univ π)] at hc hr
    have hsum : ∑ τ ∈ univ.erase π, C.P π τ =
        (r : ℝ)⁻¹ * ∑ τ ∈ univ.erase π, R.Q π τ := by
      rw [mul_sum]
      exact sum_congr rfl fun τ hτ => hoff τ (ne_of_mem_erase hτ)
    rw [hsum] at hc
    have hdiag := congrArg (fun x : ℝ => (r : ℝ)⁻¹ * x) hr
    simp only [mul_add, mul_zero] at hdiag
    linarith

/-- Source: schweinsberg2000, sec. 3, eq. (15)–(18), Prop. 12. -/
def xiHybridGraphicalDriver (Ξ : Measure RankedMass) (κ : ℝ≥0) (n : ℕ) :
    Measure ((ℝ≥0 → ℕ) × (ℕ → ℕ → ℕ)) :=
  (poissonCommonClockLaw (xiHybridRate Ξ κ n)).prod
    (Measure.infinitePi (fun _ : ℕ => xiHybridColourLaw Ξ κ n))

/-- Source: schweinsberg2000, sec. 3, eq. (15)–(18), Prop. 12. -/
theorem xiHybridGraphicalDriver_probability (Ξ : Measure RankedMass) (κ : ℝ≥0) (n : ℕ)
    (h₀ : xiEventIntensityMeasure Ξ Set.univ ≠ 0) (hfin : xiEventIntensityMeasure Ξ Set.univ ≠ ∞) :
    IsProbabilityMeasure (xiHybridGraphicalDriver Ξ κ n) := by
  let _ := xiHybridColourLaw_probability Ξ κ n h₀ hfin
  unfold xiHybridGraphicalDriver
  infer_instance

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem xiHybridGraphicalDriver_hasFDD (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    (κ : ℝ≥0) (n : ℕ) (h₀ : xiEventIntensityMeasure Ξ Set.univ ≠ 0)
    (hfin : xiEventIntensityMeasure Ξ Set.univ ≠ ∞) {p₀ : RankedMass}
    (hzero : paintboxCollisionMass p₀ = 0) :
    (xiPartitionChain (α := Fin n) (Ξ + κ • Measure.dirac p₀)).HasFDD ⊥
      (xiHybridGraphicalDriver Ξ κ n)
      (fun t u => xiGenerationPrefix n u.2 (poissonClockRightContinuous u.1 t)) := by
  let μ := xiHybridColourLaw Ξ κ n
  let _ : IsProbabilityMeasure μ := xiHybridColourLaw_probability Ξ κ n h₀ hfin
  exact poissonColourStream_prefix_hasFDD μ (xiHybridMarkChain Ξ κ n h₀ hfin) _
    (xiHybridRate Ξ κ n) (xiHybridRate_pos Ξ κ n h₀ hfin)
    (xiHybridMarkChain_P Ξ κ n h₀ hfin hzero) (fun _ _ => rfl)

private theorem xiHybridPrefix_eval (Μ : Measure RankedMass) [IsFiniteMeasure Μ]
    (n : ℕ) (t : ℝ≥0) (u : (ℝ≥0 → ℕ) × (ℕ → ℕ → ℕ)) :
    xiPrefixState Μ n t (xiCadlagPoissonPaintboxPath u) =
      xiGenerationPrefix n u.2 (poissonClockRightContinuous u.1 t) := by
  rw [xiPrefixState, xiCadlagPoissonPaintboxPath_fixed]
  exact congrFun (observe_xiGenerationInfinitePath u.2) (n,poissonClockRightContinuous u.1 t)

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem xiHybridGraphicalDriver_compactPath (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    (κ : ℝ≥0) (n : ℕ) (h₀ : xiEventIntensityMeasure Ξ Set.univ ≠ 0)
    (hfin : xiEventIntensityMeasure Ξ Set.univ ≠ ∞) {p₀ : RankedMass}
    (hzero : paintboxCollisionMass p₀ = 0) [MetricSpace (XiPrefixState n)] {T : ℝ} (hT : 0 < T) :
    let : MeasurableSpace (D T (XiPrefixState n)) := borel _
    let Μ := Ξ + κ • Measure.dirac p₀
    (xiHybridGraphicalDriver Ξ κ n).map (xiCompactPath Μ n hT ∘ xiCadlagPoissonPaintboxPath) =
      (xiProcessLaw Μ).map (xiCompactPath Μ n hT) := by
  let : MeasurableSpace (D T (XiPrefixState n)) := borel _
  let : BorelSpace (D T (XiPrefixState n)) := ⟨rfl⟩
  let Μ := Ξ + κ • Measure.dirac p₀
  let μ := xiHybridGraphicalDriver Ξ κ n
  let _ : IsProbabilityMeasure μ := xiHybridGraphicalDriver_probability Ξ κ n h₀ hfin
  refine map_eq_of_skorokhodOrderedEvalMarginals hT.le
    ((measurable_xiCompactPath Μ n hT).comp measurable_xiCadlagPoissonPaintboxPath)
    (measurable_xiCompactPath Μ n hT)
    (Eventually.of_forall fun u =>
      xiCompactPath_mem_finiteMeshPaths Μ n hT (xiCadlagPoissonPaintboxPath u))
    (Eventually.of_forall (xiCompactPath_mem_finiteMeshPaths Μ n hT)) ?_
  intro k t ht
  let s (i : Fin k) : ℝ≥0 := ⟨(t i).val, (t i).property.1⟩
  have hs : Monotone s := fun _ _ h => ht.monotone h
  simp only [Function.comp_apply, xiCompactPath_apply]
  change μ.map (fun (u : (ℝ≥0 → ℕ) × (ℕ → ℕ → ℕ)) i =>
    xiPrefixState Μ n (s i) (xiCadlagPoissonPaintboxPath u)) =
      (xiProcessLaw Μ).map (fun p i => xiPrefixState Μ n (s i) p)
  have he : (fun (u : (ℝ≥0 → ℕ) × (ℕ → ℕ → ℕ)) i =>
    xiPrefixState Μ n (s i) (xiCadlagPoissonPaintboxPath u)) =
      fun u i => xiGenerationPrefix n u.2 (poissonClockRightContinuous u.1 (s i)) :=
    funext fun u => funext fun i => xiHybridPrefix_eval Μ n (s i) u
  rw [he]
  exact ((xiHybridGraphicalDriver_hasFDD Ξ κ n h₀ hfin hzero).map_fdd k s hs).trans
    ((xiPrefixState_hasFDD Μ n).map_fdd k s hs).symm

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem xiHybridGraphicalDriver_restrictAlong (m n : ℕ) (h : m ≤ n)
    (u : (ℝ≥0 → ℕ) × (ℕ → ℕ → ℕ)) (t : ℝ≥0) :
    restrictAlong (Fin.castLE h)
      (xiGenerationPrefix n u.2 (poissonClockRightContinuous u.1 t)) =
        xiGenerationPrefix m u.2 (poissonClockRightContinuous u.1 t) :=
  xiGenerationPrefix_restrictAlong h u.2 _

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem xiHybridGraphicalDriver_joint_prefix_fdd (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    (κ : ℝ≥0) (n : ℕ) (h₀ : xiEventIntensityMeasure Ξ Set.univ ≠ 0)
    (hfin : xiEventIntensityMeasure Ξ Set.univ ≠ ∞) {p₀ : RankedMass}
    (hzero : paintboxCollisionMass p₀ = 0) {k : ℕ} (t : Fin k → ℝ≥0)
    (ht : Monotone t) (m : Fin k → ℕ) (hm : ∀ i, m i ≤ n) :
    let Μ := Ξ + κ • Measure.dirac p₀
    (xiHybridGraphicalDriver Ξ κ n).map (fun u i =>
      xiGenerationPrefix (m i) u.2 (poissonClockRightContinuous u.1 (t i))) =
      (xiProcessLaw Μ).map (fun p i => xiPrefixState Μ (m i) (t i) p) := by
  let Μ := Ξ + κ • Measure.dirac p₀
  let μ := xiHybridGraphicalDriver Ξ κ n
  let f (v : Fin k → XiPrefixState n) (i : Fin k) :=
    restrictAlong (Fin.castLE (hm i)) (v i)
  have hf : Measurable f := Measurable.of_eval fun i =>
    (Measurable.of_discrete (f := restrictAlong (Fin.castLE (hm i)))).comp (measurable_pi_apply i)
  let X (u : (ℝ≥0 → ℕ) × (ℕ → ℕ → ℕ)) (i : Fin k) :=
    xiGenerationPrefix n u.2 (poissonClockRightContinuous u.1 (t i))
  let Y (p : ℝ≥0 → EInf) (i : Fin k) := xiPrefixState Μ n (t i) p
  have hX := xiHybridGraphicalDriver_hasFDD Ξ κ n h₀ hfin hzero
  have hY := xiPrefixState_hasFDD Μ n
  have hXm : Measurable X := Measurable.of_eval fun i => hX.measurable (t i)
  have hYm : Measurable Y := Measurable.of_eval fun i => hY.measurable (t i)
  have he : μ.map X = (xiProcessLaw Μ).map Y :=
    (hX.map_fdd k t ht).trans (hY.map_fdd k t ht).symm
  have hleft : (fun (u : (ℝ≥0 → ℕ) × (ℕ → ℕ → ℕ)) i =>
      xiGenerationPrefix (m i) u.2 (poissonClockRightContinuous u.1 (t i))) =
      f ∘ X := funext fun u => funext fun i => (xiHybridGraphicalDriver_restrictAlong
        (m i) n (hm i) u (t i)).symm
  have hright : (fun p i => xiPrefixState Μ (m i) (t i) p) = f ∘ Y := by
    funext p i
    change xiPrefixState Μ (m i) (t i) p =
      restrictAlong (Fin.castLE (hm i)) (xiPrefixState Μ n (t i) p)
    unfold xiPrefixState
    change _ = restrictAlong (Fin.castLEEmb (hm i))
      (finitePartitionOfSetoid (restrictInf n (xiProcess Μ (t i) p)))
    rw [finitePartitionOfSetoid_restrictAlong]
    exact congrArg finitePartitionOfSetoid (restrictInf_restrictFinite (hm i) _).symm
  change μ.map _ = (xiProcessLaw Μ).map _
  rw [hleft, hright, ← Measure.map_map hf hXm, ← Measure.map_map hf hYm, he]

end Rhone.Coalescent.ExchangeablePartition
