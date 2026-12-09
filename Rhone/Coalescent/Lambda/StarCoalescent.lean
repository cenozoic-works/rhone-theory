/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.LambdaRates
public import Rhone.Coalescent.Lambda.BlockCountEvents
public import Mathlib.Probability.Distributions.Exponential

/-! # The star-shaped partition process and coming down from infinity -/

@[expose] public section

namespace Rhone.Coalescent
open MeasureTheory ProbabilityTheory Set ExchangeablePartition
open scoped ExchangeablePartition

/-- Source: berestycki2009, sec. 3.1.5, Thm 3.6, pp. 75–76. -/
theorem lambdaRate_dirac_one (b k : ℕ) :
    lambdaRate (Measure.dirac 1) b k = (0 : ℝ) ^ (b - k) := by
  unfold lambdaRate
  rw [setIntegral_dirac]
  simp

/-- Source: berestycki2009, sec. 3.1.5, Thm 3.6, pp. 75–76. -/
theorem lambdaRate_dirac_one_of_le {b k : ℕ} (hkb : k ≤ b) :
    lambdaRate (Measure.dirac 1) b k = if k = b then 1 else 0 := by
  rw [lambdaRate_dirac_one]
  split_ifs with h
  · subst k
    simp
  · exact zero_pow (by omega)

/-- Source: berestycki2009, sec. 3.1.5, Thm 3.6, pp. 75–76. -/
@[instance_reducible]
noncomputable def starPartition (clock time : ℝ) : Setoid ℕ :=
  if clock ≤ time then ⊤ else ⊥

/-- Source: berestycki2009, sec. 3.1.5, Thm 3.6, pp. 75–76. -/
theorem finite_quotient_top_partition : Finite (Quotient (⊤ : Setoid ℕ)) := by
  let : Subsingleton (Quotient (⊤ : Setoid ℕ)) :=
    ⟨fun a b => Quotient.inductionOn₂ a b fun _ _ => Quotient.sound trivial⟩
  infer_instance

/-- Source: berestycki2009, sec. 3.1.5, Thm 3.6, pp. 75–76. -/
theorem not_finite_quotient_bot_partition : ¬ Finite (Quotient (⊥ : Setoid ℕ)) := by
  intro h
  let := h
  have hi : Function.Injective (Quotient.mk (⊥ : Setoid ℕ)) := by
    intro a b hab
    exact Quotient.exact hab
  have : Finite ℕ := Finite.of_injective _ hi
  exact not_finite ℕ

/-- Source: berestycki2009, sec. 3.1.5, Thm 3.6, pp. 75–76. -/
theorem finite_quotient_starPartition_iff (clock time : ℝ) :
    Finite (Quotient (starPartition clock time)) ↔ clock ≤ time := by
  unfold starPartition
  split_ifs with h
  · simpa only [h, iff_true] using finite_quotient_top_partition
  · simpa only [h, iff_false] using not_finite_quotient_bot_partition

/-- Source: berestycki2009, sec. 3.1.5, Thm 3.6, pp. 75–76. -/
theorem starPartition_comesDown_iff (clock : ℝ) :
    (∀ time : ℝ, 0 < time → Finite (Quotient (starPartition clock time))) ↔ clock ≤ 0 := by
  constructor
  · intro h
    by_contra hc
    have hc' : 0 < clock := lt_of_not_ge hc
    have hm := (finite_quotient_starPartition_iff clock (clock / 2)).mp (h _ (by linarith))
    linarith
  · intro hc time ht
    exact (finite_quotient_starPartition_iff clock time).mpr (hc.trans ht.le)

/-- Source: berestycki2009, sec. 3.1.5, Thm 3.6, pp. 75–76. -/
theorem starPartition_absorbs (clock : ℝ) :
    ∃ time : ℝ, 0 < time ∧ starPartition clock time = ⊤ := by
  refine ⟨max clock 0 + 1, by have := le_max_right clock 0; linarith, ?_⟩
  unfold starPartition
  exact ite_eq_left (by have := le_max_left clock 0; linarith)

/-- Source: berestycki2009, sec. 3.1.5, Thm 3.6, pp. 75–76. -/
theorem starPartition_comesDown_probability :
    expMeasure 1 {clock | ∀ time : ℝ, 0 < time →
      Finite (Quotient (starPartition clock time))} = 0 := by
  have heq : {clock | ∀ time : ℝ, 0 < time →
      Finite (Quotient (starPartition clock time))} = Iic (0 : ℝ) := by
    ext clock
    exact starPartition_comesDown_iff clock
  let : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure (by norm_num)
  rw [heq, ← ofReal_cdf, cdf_expMeasure_eq (by norm_num)]
  simp

/-- Source: berestycki2009, sec. 3.1.5, Thm 3.6, pp. 75–76. -/
theorem starPartition_absorbs_probability :
    expMeasure 1 {clock | ∃ time : ℝ, 0 < time ∧ starPartition clock time = ⊤} = 1 := by
  have heq : {clock | ∃ time : ℝ, 0 < time ∧ starPartition clock time = ⊤} = univ := by
    ext clock
    exact iff_true_intro (starPartition_absorbs clock)
  let : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure (by norm_num)
  rw [heq, measure_univ]

/-- Source: berestycki2009, sec. 3.1.5, Thm 3.6, pp. 75–76. -/
theorem starPartition_staysInfinite_probability :
    expMeasure 1 {clock | ∀ time : ℝ, 0 < time →
      ¬ Finite (Quotient (starPartition clock time))} = 0 := by
  have heq : {clock | ∀ time : ℝ, 0 < time →
      ¬ Finite (Quotient (starPartition clock time))} = ∅ := by
    ext clock
    constructor
    · intro h
      obtain ⟨time, ht, htop⟩ := starPartition_absorbs clock
      exact h time ht (htop ▸ finite_quotient_top_partition)
    · intro h
      exact h.elim
  rw [heq, measure_empty]

/-- Source: berestycki2009, sec. 3.1.5, Thm 3.6, pp. 75–76. -/
theorem measurable_starPartition (time : ℝ) :
    Measurable (fun clock : ℝ => starPartition clock time) := by
  classical
  exact Measurable.ite measurableSet_Iic measurable_const measurable_const

/-- Source: berestycki2009, sec. 3.1.5, Thm 3.6, pp. 75–76. -/
theorem measurable_starProcess :
    Measurable (fun clock : ℝ => fun time : ℝ => starPartition clock time) :=
  Measurable.of_eval measurable_starPartition

/-- Source: berestycki2009, sec. 3.1.5, Thm 3.6, pp. 75–76. -/
theorem starPartition_perm (σ : Equiv.Perm ℕ) (clock time : ℝ) :
    permAction σ (starPartition clock time) = starPartition clock time := by
  unfold starPartition
  split_ifs
  · rfl
  · apply Setoid.ext
    intro a b
    exact σ.symm.injective.eq_iff

/-- Source: berestycki2009, sec. 3.1.5, Thm 3.6, pp. 75–76. -/
noncomputable def starPartitionLaw (time : ℝ) : Measure EInf :=
  (expMeasure 1).map (fun clock => starPartition clock time)

/-- Source: berestycki2009, sec. 3.1.5, Thm 3.6, pp. 75–76. -/
theorem starPartitionLaw_isProbabilityMeasure (time : ℝ) :
    IsProbabilityMeasure (starPartitionLaw time) := by
  let : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure (by norm_num)
  exact ⟨by rw [starPartitionLaw, Measure.map_apply
    (measurable_starPartition time) MeasurableSet.univ]; simp⟩

/-- Source: berestycki2009, sec. 3.1.5, Thm 3.6, pp. 75–76. -/
theorem starPartitionLaw_perm (σ : Equiv.Perm ℕ) (time : ℝ) :
    (starPartitionLaw time).map (permAction σ) = starPartitionLaw time := by
  unfold starPartitionLaw
  rw [Measure.map_map (measurable_permAction σ) (measurable_starPartition time)]
  congr 1
  funext clock
  exact starPartition_perm σ clock time

/-- Source: berestycki2009, sec. 3.1.5, Thm 3.6, pp. 75–76. -/
theorem starPartition_finiteBlocks_probability (time : ℝ) :
    expMeasure 1 {clock | Finite (Quotient (starPartition clock time))} =
      ENNReal.ofReal (if 0 ≤ time then 1 - Real.exp (-time) else 0) := by
  have heq : {clock | Finite (Quotient (starPartition clock time))} = Iic time := by
    ext clock
    exact finite_quotient_starPartition_iff clock time
  let : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure (by norm_num)
  rw [heq, ← ofReal_cdf, cdf_expMeasure_eq (by norm_num)]
  simp only [one_mul]

/-- Source: berestycki2009, sec. 3.1.5, Thm 3.6, pp. 75–76. -/
theorem starPartitionLaw_finiteBlocks (time : ℝ) :
    starPartitionLaw time {R | Finite (Quotient R)} =
      ENNReal.ofReal (if 0 ≤ time then 1 - Real.exp (-time) else 0) := by
  rw [starPartitionLaw, Measure.map_apply (measurable_starPartition time)
    measurableSet_finite_quotient]
  exact starPartition_finiteBlocks_probability time

/-- Source: berestycki2009, sec. 3.1.5, Thm 3.6, pp. 75–76. -/
noncomputable def starProcessLaw : Measure (ℝ → EInf) :=
  (expMeasure 1).map (fun clock => fun time => starPartition clock time)

/-- Source: berestycki2009, sec. 3.1.5, Thm 3.6, pp. 75–76. -/
theorem starProcessLaw_isProbabilityMeasure : IsProbabilityMeasure starProcessLaw := by
  let : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure (by norm_num)
  exact ⟨by rw [starProcessLaw, Measure.map_apply
    measurable_starProcess MeasurableSet.univ]; simp⟩

/-- Source: berestycki2009, sec. 3.1.5, Thm 3.6, pp. 75–76. -/
theorem starProcessLaw_marginal (time : ℝ) :
    starProcessLaw.map (fun path => path time) = starPartitionLaw time := by
  rw [starProcessLaw, Measure.map_map (measurable_pi_apply time) measurable_starProcess]
  rfl

/-- Source: berestycki2009, sec. 3.1.5, Thm 3.6, pp. 75–76. -/
theorem starProcessLaw_perm (σ : Equiv.Perm ℕ) :
    starProcessLaw.map (fun path time => permAction σ (path time)) = starProcessLaw := by
  have hm : Measurable (fun path : ℝ → EInf => fun time => permAction σ (path time)) :=
    Measurable.of_eval fun time => (measurable_permAction σ).comp (measurable_pi_apply time)
  rw [starProcessLaw, Measure.map_map hm measurable_starProcess]
  congr 1
  funext clock time
  exact starPartition_perm σ clock time

/-- Source: berestycki2009, sec. 3.1.5, Thm 3.6, pp. 75–76. -/
theorem starPartition_finite_reciprocal_times_iff (clock : ℝ) :
    (∀ n : ℕ, Finite (Quotient (starPartition clock (1 / ((n : ℝ) + 1))))) ↔ clock ≤ 0 := by
  constructor
  · intro h
    by_contra hc
    have hc' : 0 < clock := lt_of_not_ge hc
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hc'
    have hb := (finite_quotient_starPartition_iff clock (1 / ((n : ℝ) + 1))).mp (h n)
    linarith
  · intro hc n
    apply (finite_quotient_starPartition_iff clock _).mpr
    exact hc.trans (by positivity)

/-- Source: berestycki2009, sec. 3.1.5, Thm 3.6, pp. 75–76. -/
theorem starProcessLaw_finite_reciprocal_times :
    starProcessLaw {path | ∀ n : ℕ, Finite (Quotient (path (1 / ((n : ℝ) + 1))))} = 0 := by
  have hm : MeasurableSet
      {path : ℝ → EInf | ∀ n : ℕ, Finite (Quotient (path (1 / ((n : ℝ) + 1))))} := by
    have he (n : ℕ) : Measurable
        (fun path : ℝ → EInf => path (1 / ((n : ℝ) + 1))) := measurable_pi_apply _
    simpa only [Set.ofPred_forall, Set.preimage, Set.mem_ofPred_eq] using
      MeasurableSet.iInter fun n : ℕ => (he n) measurableSet_finite_quotient
  rw [starProcessLaw, Measure.map_apply measurable_starProcess hm]
  have heq : (fun clock => fun time => starPartition clock time) ⁻¹'
      {path | ∀ n : ℕ, Finite (Quotient (path (1 / ((n : ℝ) + 1))))} = Iic 0 := by
    ext clock
    exact starPartition_finite_reciprocal_times_iff clock
  let : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure (by norm_num)
  rw [heq, ← ofReal_cdf, cdf_expMeasure_eq (by norm_num)]
  simp

/-- Source: berestycki2009, sec. 3.1.5, Thm 3.6, pp. 75–76. -/
theorem starProcessLaw_comesDown_probability :
    starProcessLaw {path | ∀ time : ℝ, 0 < time → Finite (Quotient (path time))} = 0 := by
  apply measure_mono_null _ starProcessLaw_finite_reciprocal_times
  intro path hp n
  exact hp _ (by positivity)

/-- Source: berestycki2009, sec. 3.1.5, Thm 3.6, pp. 75–76. -/
theorem starProcessLaw_absorbs_at_nat :
    starProcessLaw {path | ∃ n : ℕ, 0 < n ∧ path (n : ℝ) = ⊤} = 1 := by
  have hm : MeasurableSet {path : ℝ → EInf | ∃ n : ℕ, 0 < n ∧ path (n : ℝ) = ⊤} := by
    rw [Set.ofPred_exists]
    apply MeasurableSet.iUnion
    intro n
    by_cases hn : 0 < n
    · have he : Measurable (fun path : ℝ → EInf => path (n : ℝ)) := measurable_pi_apply _
      simpa only [hn, true_and, Set.preimage, Set.mem_singleton_iff] using
        he (measurableSet_singleton_partition ⊤)
    · simp only [hn, false_and, Set.ofPred_false, MeasurableSet.empty]
  rw [starProcessLaw, Measure.map_apply measurable_starProcess hm]
  have heq : (fun clock => fun time => starPartition clock time) ⁻¹'
      {path | ∃ n : ℕ, 0 < n ∧ path (n : ℝ) = ⊤} = univ := by
    ext clock
    constructor
    · intro _
      trivial
    · intro _
      obtain ⟨n, hn⟩ := exists_nat_gt (max clock 0)
      have hc : clock ≤ (n : ℝ) := (le_max_left clock 0).trans hn.le
      have hpos : 0 < n := by exact_mod_cast lt_of_le_of_lt (le_max_right clock 0) hn
      refine ⟨n, hpos, ?_⟩
      change starPartition clock (n : ℝ) = ⊤
      unfold starPartition
      exact ite_eq_left hc
  let : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure (by norm_num)
  rw [heq, measure_univ]

/-- Source: berestycki2009, sec. 3.1.5, Thm 3.6, pp. 75–76. -/
theorem starProcessLaw_staysInfinite_probability :
    starProcessLaw {path | ∀ time : ℝ, 0 < time → ¬ Finite (Quotient (path time))} = 0 := by
  let : IsProbabilityMeasure starProcessLaw := starProcessLaw_isProbabilityMeasure
  have hm : MeasurableSet {path : ℝ → EInf | ∃ n : ℕ, 0 < n ∧ path (n : ℝ) = ⊤} := by
    rw [Set.ofPred_exists]
    apply MeasurableSet.iUnion
    intro n
    by_cases hn : 0 < n
    · have he : Measurable (fun path : ℝ → EInf => path (n : ℝ)) := measurable_pi_apply _
      simpa only [hn, true_and, Set.preimage, Set.mem_singleton_iff] using
        he (measurableSet_singleton_partition ⊤)
    · simp only [hn, false_and, Set.ofPred_false, MeasurableSet.empty]
  have hz : starProcessLaw {path | ¬ (∃ n : ℕ, 0 < n ∧ path (n : ℝ) = ⊤)} = 0 := by
    rw [← Set.compl_ofPred, measure_compl hm (by simp), starProcessLaw_absorbs_at_nat]
    simp
  apply measure_mono_null _ hz
  intro path hp
  rintro ⟨n, hn, htop⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  exact hp n hn' (htop ▸ finite_quotient_top_partition)

/-- Source: berestycki2009, sec. 3.1.5, Thm 3.6, pp. 75–76. -/
theorem starPartition_monotone (clock : ℝ) : Monotone (starPartition clock) := by
  intro s t hst
  change (if clock ≤ s then (⊤ : Setoid ℕ) else ⊥) ≤
    (if clock ≤ t then (⊤ : Setoid ℕ) else ⊥)
  split_ifs with hs ht
  · exact le_rfl
  · exact False.elim (ht (hs.trans hst))
  · exact bot_le
  · exact le_rfl

/-- Source: berestycki2009, sec. 3.1.5, Thm 3.6, pp. 75–76. -/
theorem starProcessLaw_initial :
    starProcessLaw.map (fun path => path 0) = Measure.dirac (⊥ : EInf) := by
  let : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure (by norm_num)
  have hzero : expMeasure 1 (Iic (0 : ℝ)) = 0 := by
    rw [← ofReal_cdf, cdf_expMeasure_eq (by norm_num)]
    simp
  have hpos : ∀ᵐ clock ∂expMeasure 1, 0 < clock := by
    rw [ae_iff]
    have heq : {clock : ℝ | ¬ 0 < clock} = Iic 0 := by
      ext clock
      simp only [Set.mem_ofPred_eq, Set.mem_Iic, not_lt]
    rw [heq]
    exact hzero
  have hae : (fun clock => starPartition clock 0) =ᵐ[expMeasure 1] (fun _ => (⊥ : EInf)) := by
    filter_upwards [hpos] with clock hc
    unfold starPartition
    exact ite_eq_right (not_le.mpr hc)
  rw [starProcessLaw_marginal, starPartitionLaw, Measure.map_congr hae,
    Measure.map_const, measure_univ, one_smul]

/-- Source: berestycki2009, sec. 3.1.5, Thm 3.6, pp. 75–76. -/
theorem starProcessLaw_comesDown_nullMeasurable :
    NullMeasurableSet {path | ∀ time : ℝ, 0 < time → Finite (Quotient (path time))}
      starProcessLaw :=
  NullMeasurableSet.of_null starProcessLaw_comesDown_probability

/-- Source: berestycki2009, sec. 3.1.5, Thm 3.6, pp. 75–76. -/
theorem starProcessLaw_staysInfinite_nullMeasurable :
    NullMeasurableSet {path | ∀ time : ℝ, 0 < time → ¬ Finite (Quotient (path time))}
      starProcessLaw :=
  NullMeasurableSet.of_null starProcessLaw_staysInfinite_probability

end Rhone.Coalescent
