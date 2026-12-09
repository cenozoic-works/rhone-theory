/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.ExchangeablePartition.PartitionEncoding
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.Topology.Instances.NNReal.Lemmas
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-! # Measurable rational right envelopes of partition processes -/

@[expose] public section

namespace Rhone.Coalescent

open MeasureTheory Set ExchangeablePartition
open scoped ExchangeablePartition NNReal ENNReal

@[instance_reducible]
def rationalRightEnvelope (X : ℝ≥0 → EInf) (t : ℝ≥0) : EInf where
  r i j := ∀ q : ℚ, (t : ℝ) < (q : ℝ) → (X (Real.toNNReal q)).r i j
  iseqv := ⟨fun i q _ => (X (Real.toNNReal q)).iseqv.refl i,
    fun h q hq => (X (Real.toNNReal q)).iseqv.symm (h q hq),
    fun h1 h2 q hq => (X (Real.toNNReal q)).iseqv.trans (h1 q hq) (h2 q hq)⟩

theorem rationalRightEnvelope_rel (X : ℝ≥0 → EInf) (t : ℝ≥0) (i j : ℕ) :
    (rationalRightEnvelope X t).r i j ↔
      ∀ q : ℚ, (t : ℝ) < (q : ℝ) → (X (Real.toNNReal q)).r i j := Iff.rfl

theorem rationalRightEnvelope_mono (X : ℝ≥0 → EInf) : Monotone (rationalRightEnvelope X) := by
  intro s t hst i j h q hq
  exact h q (lt_of_le_of_lt (by exact_mod_cast hst) hq)

theorem rationalRightEnvelope_le (X : ℝ≥0 → EInf) (t : ℝ≥0) (q : ℚ)
    (hq : (t : ℝ) < (q : ℝ)) : rationalRightEnvelope X t ≤ X (Real.toNNReal q) := by
  intro i j h
  exact h q hq

theorem rationalRightEnvelope_right_limit (X : ℝ≥0 → EInf) (t : ℝ≥0) (i j : ℕ) :
    (rationalRightEnvelope X t).r i j ↔
      ∀ s : ℝ≥0, t < s → (rationalRightEnvelope X s).r i j := by
  constructor
  · intro h s hs
    exact rationalRightEnvelope_mono X hs.le h
  · intro h q hq
    let s : ℝ≥0 := ⟨((t : ℝ) + (q : ℝ)) / 2, by linarith [t.coe_nonneg]⟩
    have hts : t < s := by
      change (t : ℝ) < ((t : ℝ) + (q : ℝ)) / 2
      linarith
    exact h s hts q (by change ((t : ℝ) + (q : ℝ)) / 2 < (q : ℝ); linarith)

theorem rationalRightEnvelope_locally_constant_right (X : ℝ≥0 → EInf) (t : ℝ≥0)
    (i j : ℕ) :
    ∃ s : ℝ≥0, t < s ∧ ∀ u : ℝ≥0, t ≤ u → u < s →
      ((rationalRightEnvelope X u).r i j ↔ (rationalRightEnvelope X t).r i j) := by
  classical
  by_cases h : (rationalRightEnvelope X t).r i j
  · refine ⟨t + 1, by simp, fun u htu _ => ?_⟩
    exact iff_of_true (rationalRightEnvelope_mono X htu h) h
  · obtain ⟨q, hq, hnot⟩ : ∃ q : ℚ, (t : ℝ) < (q : ℝ) ∧
        ¬ (X (Real.toNNReal q)).r i j := by
      simpa only [rationalRightEnvelope_rel, not_forall, not_imp, exists_prop] using h
    have hq0 : 0 ≤ (q : ℝ) := by linarith [t.coe_nonneg]
    refine ⟨Real.toNNReal q, ?_, fun u _ hu => ?_⟩
    · change (t : ℝ) < (Real.toNNReal (q : ℝ) : ℝ)
      simpa only [Real.coe_toNNReal _ hq0] using hq
    · have huq : (u : ℝ) < (q : ℝ) := by
        have := hu
        change (u : ℝ) < (Real.toNNReal (q : ℝ) : ℝ) at this
        simpa only [Real.coe_toNNReal _ hq0] using this
      exact iff_of_false (fun hr => hnot (hr q huq)) h

theorem measurable_rationalRightEnvelope {Ω : Type*} [MeasurableSpace Ω]
    (X : ℝ≥0 → Ω → EInf) (hX : ∀ q : ℚ, Measurable (X (Real.toNNReal q)))
    (t : ℝ≥0) : Measurable (fun ω => rationalRightEnvelope (fun s => X s ω) t) := by
  classical
  apply measurable_comap_iff.mpr
  apply Measurable.of_eval
  intro p
  apply measurable_to_bool
  change MeasurableSet {ω | encode (rationalRightEnvelope (fun s => X s ω) t) p = true}
  have he : {ω | encode (rationalRightEnvelope (fun s => X s ω) t) p = true} =
      ⋂ q : ℚ, {ω | (t : ℝ) < (q : ℝ) → (X (Real.toNNReal q) ω).r p.1 p.2} := by
    ext ω
    simp only [encode, decide_eq_true_eq, mem_iInter, mem_ofPred_eq, rationalRightEnvelope_rel]
  rw [he]
  apply MeasurableSet.iInter
  intro q
  by_cases hq : (t : ℝ) < (q : ℝ)
  · simp only [hq, true_implies]
    exact (measurable_rel p.1 p.2).preimage (hX q)
  · simp [hq]

theorem measurable_rationalRightEnvelope_joint {Ω : Type*} [MeasurableSpace Ω]
    (X : ℝ≥0 → Ω → EInf) (hX : ∀ q : ℚ, Measurable (X (Real.toNNReal q))) :
    Measurable (fun z : ℝ≥0 × Ω => rationalRightEnvelope (fun s => X s z.2) z.1) := by
  classical
  apply measurable_comap_iff.mpr
  apply Measurable.of_eval
  intro p
  apply measurable_to_bool
  change MeasurableSet {z : ℝ≥0 × Ω |
    encode (rationalRightEnvelope (fun s => X s z.2) z.1) p = true}
  have he : {z : ℝ≥0 × Ω |
      encode (rationalRightEnvelope (fun s => X s z.2) z.1) p = true} =
      ⋂ q : ℚ, ({z : ℝ≥0 × Ω | ¬ (z.1 : ℝ) < (q : ℝ)} ∪
        {z : ℝ≥0 × Ω | (X (Real.toNNReal q) z.2).r p.1 p.2}) := by
    ext z
    simp only [encode, decide_eq_true_eq, mem_iInter, mem_union, mem_ofPred_eq,
      rationalRightEnvelope_rel, imp_iff_not_or]
  rw [he]
  apply MeasurableSet.iInter
  intro q
  have ht : MeasurableSet {z : ℝ≥0 × Ω | (z.1 : ℝ) < (q : ℝ)} :=
    measurableSet_lt (measurable_subtype_coe.comp measurable_fst) measurable_const
  exact ht.compl.union ((measurable_rel p.1 p.2).preimage ((hX q).comp measurable_snd))

theorem le_rationalRightEnvelope_ae {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : ℝ≥0 → Ω → EInf) (t : ℝ≥0)
    (hfuture : ∀ q : ℚ, (t : ℝ) < (q : ℝ) →
      ∀ᵐ ω ∂μ, X t ω ≤ X (Real.toNNReal q) ω) :
    ∀ᵐ ω ∂μ, X t ω ≤ rationalRightEnvelope (fun s => X s ω) t := by
  have h : ∀ᵐ ω ∂μ, ∀ q : ℚ, (t : ℝ) < (q : ℝ) →
      X t ω ≤ X (Real.toNNReal q) ω := by
    apply ae_all_iff.mpr
    intro q
    by_cases hq : (t : ℝ) < (q : ℝ)
    · filter_upwards [hfuture q hq] with ω hω
      exact fun _ => hω
    · exact Filter.Eventually.of_forall fun _ h => False.elim (hq h)
  filter_upwards [h] with ω hω
  intro i j hij q hq
  exact hω q hq hij

theorem rationalRightEnvelope_ae_eq {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : ℝ≥0 → Ω → EInf) (t : ℝ≥0)
    (hfuture : ∀ q : ℚ, (t : ℝ) < (q : ℝ) →
      ∀ᵐ ω ∂μ, X t ω ≤ X (Real.toNNReal q) ω)
    (hclose : ∀ i j : ℕ, ∀ ε : ℝ≥0∞, 0 < ε →
      ∃ q : ℚ, (t : ℝ) < (q : ℝ) ∧
        μ {ω | (X (Real.toNNReal q) ω).r i j ∧ ¬ (X t ω).r i j} < ε) :
    (fun ω => rationalRightEnvelope (fun s => X s ω) t) =ᵐ[μ] X t := by
  have hlower := le_rationalRightEnvelope_ae μ X t hfuture
  have hpair (i j : ℕ) : ∀ᵐ ω ∂μ,
      (rationalRightEnvelope (fun s => X s ω) t).r i j → (X t ω).r i j := by
    have hzero : μ {ω | (rationalRightEnvelope (fun s => X s ω) t).r i j ∧
        ¬ (X t ω).r i j} = 0 := by
      by_contra hn
      obtain ⟨q, hq, hsmall⟩ := hclose i j
        (μ {ω | (rationalRightEnvelope (fun s => X s ω) t).r i j ∧ ¬ (X t ω).r i j})
        (bot_lt_iff_ne_bot.mpr hn)
      have hle : μ {ω | (rationalRightEnvelope (fun s => X s ω) t).r i j ∧
          ¬ (X t ω).r i j} ≤
          μ {ω | (X (Real.toNNReal q) ω).r i j ∧ ¬ (X t ω).r i j} :=
        measure_mono fun ω h => ⟨h.1 q hq, h.2⟩
      exact not_lt_of_ge hle hsmall
    rw [ae_iff]
    simpa only [not_imp] using hzero
  have hupper : ∀ᵐ ω ∂μ, ∀ i j : ℕ,
      (rationalRightEnvelope (fun s => X s ω) t).r i j → (X t ω).r i j :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => hpair i j
  filter_upwards [hlower, hupper] with ω hlo hup
  exact le_antisymm hup hlo

theorem rationalRightEnvelope_map_observations {Ω ι : Type*} [MeasurableSpace Ω]
    [Countable ι] (μ : Measure Ω) (X : ℝ≥0 → Ω → EInf) (t : ι → ℝ≥0)
    (hversion : ∀ i, (fun ω => rationalRightEnvelope (fun s => X s ω) (t i)) =ᵐ[μ] X (t i)) :
    μ.map (fun ω i => rationalRightEnvelope (fun s => X s ω) (t i)) =
      μ.map (fun ω i => X (t i) ω) := by
  apply Measure.map_congr
  have h : ∀ᵐ ω ∂μ, ∀ i, rationalRightEnvelope (fun s => X s ω) (t i) = X (t i) ω :=
    ae_all_iff.mpr hversion
  filter_upwards [h] with ω hω
  exact funext hω

theorem rationalRightEnvelope_idempotent (X : ℝ≥0 → EInf) (t : ℝ≥0) :
    rationalRightEnvelope (rationalRightEnvelope X) t = rationalRightEnvelope X t := by
  apply le_antisymm
  · intro i j h q hq
    obtain ⟨r, htr, hrq⟩ := exists_rat_btwn hq
    have hr0 : 0 ≤ (r : ℝ) := by linarith [t.coe_nonneg]
    apply h r htr q
    simpa only [Real.coe_toNNReal _ hr0] using hrq
  · intro i j h q hq
    apply rationalRightEnvelope_mono X _ h
    have hq0 : 0 ≤ (q : ℝ) := by linarith [t.coe_nonneg]
    change (t : ℝ) ≤ (Real.toNNReal (q : ℝ) : ℝ)
    simpa only [Real.coe_toNNReal _ hq0] using hq.le

end Rhone.Coalescent
