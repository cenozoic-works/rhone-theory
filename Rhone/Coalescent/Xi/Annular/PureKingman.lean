/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.Xi.Annular.PathLaw
public import Rhone.Coalescent.Xi.Annular.NoPainting
public import Rhone.Coalescent.Xi.SharedClock.MeshCompare

/-! # Degenerate annular graphical laws with zero painting mass -/

@[expose] public section

noncomputable section

namespace Rhone.Coalescent.ExchangeablePartition

open Filter MeasureTheory Rhone.Coalescent Rhone.MarkovChain Set Topology
open scoped NNReal ENNReal

attribute [local instance] xiPartitionMeasurableSpace xiPartitionDiscreteMeasurableSpace

private def fullCollisionMass : RankedMass := ⟨PMF.pure 1, by
  intro a b hab
  by_cases hb : b = 0
  · have ha : a = 0 := Nat.le_zero.mp (hb ▸ hab)
    rw [ha, hb]
  · simp [PMF.pure_apply, hb]⟩

private theorem fullCollisionMass_pos : 0 < paintboxCollisionMass fullCollisionMass := by
  apply bot_lt_iff_ne_bot.mpr
  intro hz
  have hh := (paintboxCollisionMass_eq_zero_iff _).mp hz 0
  simp [fullCollisionMass, PMF.pure_apply] at hh

private def annularPerturbation (m : ℕ) : Measure RankedMass :=
  ((1 / 2 : ℝ≥0) ^ m) • Measure.dirac fullCollisionMass

private theorem annularPerturbation_apply (m : ℕ) (A : Set RankedMass) :
    annularPerturbation m A = (1 / 2 : ℝ≥0∞) ^ m * Measure.dirac fullCollisionMass A := by
  change (((((1 / 2 : ℝ≥0) ^ m : ℝ≥0) : ℝ≥0∞)) • Measure.dirac fullCollisionMass) A = _
  rw [Measure.smul_apply, smul_eq_mul, ENNReal.coe_pow]
  congr 2
  norm_num

private theorem annularPerturbation_univ (m : ℕ) :
    annularPerturbation m univ = ((1 / 2 : ℝ≥0∞) ^ m) := by
  rw [annularPerturbation_apply, measure_univ, mul_one]

private instance (m : ℕ) : IsFiniteMeasure (annularPerturbation m) := by
  unfold annularPerturbation
  infer_instance

private theorem perturbed_paintMass (Ξ : Measure RankedMass)
    (hΞ : Ξ {p | 0 < paintboxCollisionMass p} = 0) (m : ℕ) :
    (Ξ + annularPerturbation m) {p | 0 < paintboxCollisionMass p} =
      ((1 / 2 : ℝ≥0∞) ^ m) := by
  rw [Measure.add_apply, hΞ, zero_add, annularPerturbation_apply,
    Measure.dirac_apply_of_mem (show fullCollisionMass ∈ {p | 0 < paintboxCollisionMass p} from
      fullCollisionMass_pos), mul_one]

private theorem perturbed_kingmanRate (Ξ : Measure RankedMass) (m : ℕ) :
    xiKingmanRate (Ξ + annularPerturbation m) = xiKingmanRate Ξ := by
  have hA : MeasurableSet {p : RankedMass | paintboxCollisionMass p = 0} :=
    measurableSet_eq_fun measurable_paintboxCollisionMass measurable_const
  rw [xiKingmanRate, Measure.add_apply, annularPerturbation_apply, Measure.dirac_apply' _ hA]
  simp only [Set.indicator_of_notMem (show fullCollisionMass ∉ {p | paintboxCollisionMass p = 0}
    from fullCollisionMass_pos.ne'), mul_zero, add_zero]
  rfl

private theorem perturbed_semigroup_entry (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    {n : ℕ} (x y : XiPrefixState n) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun m => (xiPartitionChain (Ξ + annularPerturbation m)).semigroup t x y) atTop
      (𝓝 ((xiPartitionChain Ξ).semigroup t x y)) := by
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1 / 2 : ℝ))
    (by norm_num : (1 / 2 : ℝ) < 1)
  have h0 : Tendsto (fun m => (((n.choose 2 : ℝ) * t) * (1 / 2 : ℝ) ^ m)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hpow.const_mul ((n.choose 2 : ℝ) * t)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) (.of_forall fun m => ?_) h0
  rw [Real.norm_eq_abs]
  refine (RateChain.abs_semigroup_sub_le_of_add _ _ _
    (xiPartitionChain_add_Q Ξ (annularPerturbation m))
    (ε := (n.choose 2 : ℝ) * (1 / 2 : ℝ) ^ m) ?_ ht x y).trans_eq (by ac_rfl)
  intro π
  have h := xiPartitionChain_rate_bound (annularPerturbation m) π
  rw [annularPerturbation_univ] at h
  have hcard : π.parts.card ≤ n := by
    simpa using (π.card_parts_le_card.trans_eq Finset.card_univ)
  have hle := mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (Nat.choose_mono 2 hcard) :
      (π.parts.card.choose 2 : ℝ) ≤ (n.choose 2 : ℝ))
    (show 0 ≤ ((1 / 2 : ℝ≥0∞) ^ m).toReal from ENNReal.toReal_nonneg)
  refine h.trans ?_
  rw [ENNReal.toReal_pow]
  norm_num at hle ⊢
  exact hle

private theorem tendsto_perturbed_fdd_real (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    (n : ℕ) {k : ℕ} (t : Fin k → ℝ≥0) (ht : Monotone t) (q : Fin k → XiPrefixState n) :
    Tendsto (fun m => ((xiPartitionChain (α := Fin n) (Ξ + annularPerturbation m)).fdd ⊥
      (fun i => (t i : ℝ))).real {q}) atTop
      (𝓝 (((xiPartitionChain (α := Fin n) Ξ).fdd ⊥ (fun i => (t i : ℝ))).real {q})) := by
  simp only [measureReal_def, RateChain.fdd_apply_singleton, RateChain.fddMass]
  have hf : Continuous (fun x : ℝ => (ENNReal.ofReal x).toReal) := by
    simp only [ENNReal.toReal_ofReal']
    fun_prop
  apply hf.continuousAt.tendsto.comp
  apply tendsto_finsetProd
  intro i _
  exact perturbed_semigroup_entry Ξ _ _
    (RateChain.fdd_increment_nonneg (fun _ _ h => NNReal.coe_le_coe.mpr (ht h))
      (fun j => (t j).property) i)

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem xiAnnularGraphicalPrefix_hasFDD_of_noPainting (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    (n : ℕ) (hΞ : Ξ {p | 0 < paintboxCollisionMass p} = 0) :
    (xiPartitionChain (α := Fin n) Ξ).HasFDD ⊥
      (xiAnnularGraphicalInputLaw Ξ (xiKingmanRate Ξ))
      (fun t u => xiAnnularGraphicalPrefix u n t) := by
  let P := xiAnnularGraphicalInputLaw Ξ (xiKingmanRate Ξ)
  let Ψ (m : ℕ) := Ξ + annularPerturbation m
  let Q (m : ℕ) := xiAnnularGraphicalInputLaw (Ψ m) (xiKingmanRate Ξ)
  let _ (m : ℕ) : IsFiniteMeasure (Ψ m) := inferInstanceAs (IsFiniteMeasure (_ + _))
  refine ⟨measurable_xiAnnularGraphicalPrefix n, fun k t ht => ?_⟩
  let f (u : XiAnnularGraphicalInput) (i : Fin k) := xiAnnularGraphicalPrefix u n (t i)
  have hf : Measurable f := Measurable.of_eval fun i => measurable_xiAnnularGraphicalPrefix n (t i)
  let T : ℝ≥0 := ∑ i, t i
  have hT (i : Fin k) : t i ≤ T :=
    Finset.single_le_sum (f := t) (fun j _ => (zero_le : 0 ≤ t j)) (Finset.mem_univ i)
  let B : Set XiAnnularGraphicalInput := {u | xiAnnularEffectiveMarkIds u.1 n T ≠ ∅}
  have hB : MeasurableSet B := by
    have he : B =
        ⋃ e : ℕ × ℕ, {u : XiAnnularGraphicalInput | e ∈ xiAnnularEffectiveMarkIds u.1 n T} := by
      ext u
      simp only [B, Set.mem_ofPred_eq, ← Set.nonempty_iff_ne_empty, Set.mem_iUnion, Set.Nonempty]
    rw [he]
    refine MeasurableSet.iUnion fun e => ?_
    have hm : Measurable (fun u : XiAnnularGraphicalInput => u.1 e.1) :=
      (measurable_pi_apply e.1).comp measurable_fst
    have hc : Measurable (fun u : XiAnnularGraphicalInput => poissonClockRightContinuous
        (u.1 e.1).1 T) :=
      ((measurable_pi_apply T).comp measurable_poissonClockRightContinuous).comp
        (measurable_fst.comp hm)
    have hk : Measurable (fun u : XiAnnularGraphicalInput => (u.1 e.1).2 e.2) :=
      (measurable_pi_apply e.2).comp (measurable_snd.comp hm)
    exact (measurableSet_lt measurable_const hc).inter
      (hk (measurableSet_xiEffectivePaintMark n))
  have hp (m : ℕ) : (Q m).map (f ∘ xiAnnularDropPainting) = P.map f := by
    rw [← Measure.map_map hf measurable_xiAnnularDropPainting,
      show (Q m).map xiAnnularDropPainting = P from
        xiAnnularDropPainting_map Ξ (Ψ m) (xiKingmanRate Ξ) hΞ]
  have hQ (m : ℕ) : (Q m).map f = (xiPartitionChain (α := Fin n) (Ψ m)).fdd ⊥
      (fun i => (t i : ℝ)) := by
    have hmass : (Ψ m) {p | 0 < paintboxCollisionMass p} ≠ 0 := by
      change (Ξ + annularPerturbation m) {p | 0 < paintboxCollisionMass p} ≠ 0
      rw [perturbed_paintMass Ξ hΞ]
      exact pow_ne_zero _ (by norm_num)
    have hh := (xiAnnularGraphicalPrefix_hasFDD_of_painting (Ψ m) n hmass).map_fdd k t ht
    rwa [show xiKingmanRate (Ψ m) = xiKingmanRate Ξ from perturbed_kingmanRate Ξ m] at hh
  have hGood (u : XiAnnularGraphicalInput) (h : u ∈ Bᶜ) :
      (f ∘ xiAnnularDropPainting) u = f u := by
    have he : xiAnnularEffectiveMarkIds u.1 n T = ∅ := not_not.mp h
    funext i
    exact xiAnnularGraphicalPrefix_dropPainting_eq u n (t i)
      (Set.eq_empty_of_subset_empty (he ▸ xiAnnularEffectiveMarkIds_mono u.1 n (hT i)))
  apply Measure.ext_of_singleton
  intro q
  let b : ℝ := (n.choose 2 : ℝ) * T
  have hsmall := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1 / 2 : ℝ))
    (by norm_num : (1 / 2 : ℝ) < 1)
  have hlim : Tendsto (fun m => |(P.map f).real {q} - ((Q m).map f).real {q}|) atTop (𝓝 0) := by
    apply squeeze_zero' (.of_forall fun _ => abs_nonneg _) ?_
      (show Tendsto (fun m => (2 * b) * (1 / 2 : ℝ) ^ m) atTop (𝓝 0) by
        simpa only [mul_zero] using hsmall.const_mul (2 * b))
    apply Eventually.of_forall
    intro m
    have hmatch : ((Q m).restrict Bᶜ).map (f ∘ xiAnnularDropPainting) =
        ((Q m).restrict Bᶜ).map f :=
      Measure.map_congr ((ae_restrict_mem hB.compl).mono hGood)
    have hc := abs_map_real_sub_le_of_matching_good_restrictions (Q m) (Q m)
      (hf.comp measurable_xiAnnularDropPainting) hf (fun _ : Unit => Bᶜ) (fun _ => Bᶜ)
      (fun _ => hB.compl) (fun _ => hB.compl)
      (fun i j h => (h (Subsingleton.elim i j)).elim)
      (fun i j h => (h (Subsingleton.elim i j)).elim)
      (fun _ => hmatch) (measurableSet_singleton q)
    simp only [hp, Set.iUnion_const, compl_compl] at hc
    have hd := xiAnnularGraphicalInputLaw_any_effective_le (Ψ m) (xiKingmanRate Ξ) n T
    change Q m B ≤ ((n.choose 2 : ℝ≥0∞) * (T : ℝ≥0∞)) * (Ψ m) _ at hd
    rw [show (Ψ m) {p | 0 < paintboxCollisionMass p} = _ from perturbed_paintMass Ξ hΞ m] at hd
    have he := ENNReal.toReal_mono (by finiteness) hd
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.coe_toReal,
      ENNReal.toReal_pow] at he
    norm_num at he
    change (Q m).real B ≤ b * (1 / 2 : ℝ) ^ m at he
    exact hc.trans (by linarith)
  have hPerturbed := tendsto_perturbed_fdd_real Ξ n t ht q
  have hPerturbed' : Tendsto (fun m => ((Q m).map f).real {q}) atTop
      (𝓝 (((xiPartitionChain (α := Fin n) Ξ).fdd ⊥ (fun i => (t i : ℝ))).real {q})) :=
    hPerturbed.congr fun m => congrArg (fun ν : Measure (Fin k → XiPrefixState n) => ν.real {q})
      (hQ m).symm
  have hconst : Tendsto (fun _ : ℕ => (P.map f).real {q}) atTop (𝓝 ((P.map f).real {q})) :=
    tendsto_const_nhds
  have hd := (hconst.sub hPerturbed').abs
  have he := tendsto_nhds_unique hd hlim
  change (P.map f) {q} = _
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) ?_).mp
  · exact sub_eq_zero.mp (abs_eq_zero.mp he)
  · let _ := (xiPartitionChain (α := Fin n) Ξ).isProbabilityMeasure_fdd ⊥
      (fun _ _ h => NNReal.coe_le_coe.mpr (ht h)) (fun i => (t i).property)
    exact measure_ne_top _ _

end Rhone.Coalescent.ExchangeablePartition
