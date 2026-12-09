/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.Lambda.BlockCountEvents
public import Mathlib.MeasureTheory.Measure.Continuity

/-! # Prefix block counts and tightness of infinite partitions -/

@[expose] public section

namespace Rhone.Coalescent

open MeasureTheory ExchangeablePartition Set
open scoped ExchangeablePartition ENNReal

noncomputable def prefixBlockCount (n : ℕ) (R : EInf) : ℕ :=
  Nat.card (Quotient (restrictInf n R))

theorem prefixBlockCount_mono (R : EInf) : Monotone (fun n => prefixBlockCount n R) := by
  intro m n hmn
  let f : Quotient (restrictInf m R) → Quotient (restrictInf n R) :=
    Quotient.map (Fin.castLE hmn) (fun _ _ h => h)
  apply Nat.card_le_card_of_injective f
  intro x y h
  induction x using Quotient.inductionOn with
  | _ x =>
    induction y using Quotient.inductionOn with
    | _ y =>
      change Quotient.mk _ (Fin.castLE hmn x) = Quotient.mk _ (Fin.castLE hmn y) at h
      have hrel := Quotient.exact h
      exact Quotient.sound hrel

theorem measurable_prefixBlockCount (n : ℕ) : Measurable (prefixBlockCount n) := by
  have h : Measurable (fun S : Setoid (Fin n) => Nat.card (Quotient S)) :=
    Measurable.of_discrete
  exact h.comp (measurable_restrictInf n)

theorem finite_quotient_iff_bdd_prefixBlockCount (R : EInf) :
    Finite (Quotient R) ↔ ∃ b : ℕ, ∀ n, prefixBlockCount n R ≤ b := by
  classical
  constructor
  · intro h
    let : Finite (Quotient R) := h
    refine ⟨Nat.card (Quotient R), fun n => ?_⟩
    let f : Quotient (restrictInf n R) → Quotient R :=
      Quotient.map (fun i : Fin n => i.val) (fun _ _ h => h)
    apply Nat.card_le_card_of_injective f
    intro x y hxy
    induction x using Quotient.inductionOn with
    | _ x =>
      induction y using Quotient.inductionOn with
      | _ y =>
        change Quotient.mk R x.val = Quotient.mk R y.val at hxy
        exact Quotient.sound (show R.r x.val y.val from Quotient.exact hxy)
  · rintro ⟨b, hb⟩
    by_contra h
    let : Infinite (Quotient R) := not_finite_iff_infinite.mp h
    let e : Fin (b + 1) ↪ Quotient R := Fin.valEmbedding.trans (Infinite.natEmbedding _)
    let n := Finset.univ.sup (fun i : Fin (b + 1) => (e i).out) + 1
    let f : Fin (b + 1) → Quotient (restrictInf n R) := fun i =>
      Quotient.mk _ ⟨(e i).out,
        Nat.lt_succ_of_le (Finset.le_sup (f := fun j : Fin (b + 1) => (e j).out)
          (Finset.mem_univ i))⟩
    have hf : Function.Injective f := by
      intro i j hij
      apply e.injective
      calc
        e i = Quotient.mk R (e i).out := (Quotient.out_eq _).symm
        _ = Quotient.mk R (e j).out := by
          change Quotient.mk (restrictInf n R) _ = Quotient.mk _ _ at hij
          have hrel := Quotient.exact hij
          exact Quotient.sound hrel
        _ = e j := Quotient.out_eq _
    have hc := Nat.card_le_card_of_injective f hf
    have hc' : b + 1 ≤ prefixBlockCount n R := by simpa [prefixBlockCount] using hc
    have := hb n
    omega

theorem measure_finite_quotient_eq_iSup_iInf (μ : Measure EInf) [IsFiniteMeasure μ] :
    μ {R : EInf | Finite (Quotient R)} =
      ⨆ b : ℕ, ⨅ n : ℕ, μ {R : EInf | prefixBlockCount n R ≤ b} := by
  have heq : {R : EInf | Finite (Quotient R)} =
      ⋃ b : ℕ, ⋂ n : ℕ, {R : EInf | prefixBlockCount n R ≤ b} := by
    ext R
    simp only [mem_ofPred_eq, mem_iUnion, mem_iInter]
    exact finite_quotient_iff_bdd_prefixBlockCount R
  rw [heq, Monotone.measure_iUnion]
  · congr 1
    funext b
    apply Antitone.measure_iInter
    · intro m n hmn R hR
      exact le_trans (prefixBlockCount_mono R hmn) hR
    · intro n
      exact (measurableSet_le (measurable_prefixBlockCount n) measurable_const).nullMeasurableSet
    · exact ⟨0, measure_ne_top _ _⟩
  · intro b c hbc R hR
    simp only [mem_iInter, mem_ofPred_eq] at hR ⊢
    exact fun n => le_trans (hR n) hbc

theorem measure_infinite_quotient_eq_iInf_iSup (μ : Measure EInf) [IsFiniteMeasure μ] :
    μ {R : EInf | ¬ Finite (Quotient R)} =
      ⨅ b : ℕ, ⨆ n : ℕ, μ {R : EInf | b < prefixBlockCount n R} := by
  have heq : {R : EInf | ¬ Finite (Quotient R)} =
      ⋂ b : ℕ, ⋃ n : ℕ, {R : EInf | b < prefixBlockCount n R} := by
    ext R
    simp only [mem_ofPred_eq, mem_iUnion, mem_iInter,
      finite_quotient_iff_bdd_prefixBlockCount, not_exists, not_forall, not_le]
  rw [heq, Antitone.measure_iInter]
  · congr 1
    funext b
    apply Monotone.measure_iUnion
    intro m n hmn R hR
    exact lt_of_lt_of_le hR (prefixBlockCount_mono R hmn)
  · intro b c hbc R hR
    simp only [mem_iUnion, mem_ofPred_eq] at hR ⊢
    obtain ⟨n, hn⟩ := hR
    exact ⟨n, lt_of_le_of_lt hbc hn⟩
  · intro b
    apply MeasurableSet.nullMeasurableSet
    exact MeasurableSet.iUnion fun n =>
      measurableSet_lt measurable_const (measurable_prefixBlockCount n)
  · exact ⟨0, measure_ne_top _ _⟩

theorem finite_quotient_ae_iff_uniform_tightness (μ : Measure EInf) [IsFiniteMeasure μ] :
    (∀ᵐ R ∂μ, Finite (Quotient R)) ↔
      ∀ ε : ℝ≥0∞, 0 < ε → ∃ b : ℕ, ∀ n : ℕ,
        μ {R : EInf | b < prefixBlockCount n R} ≤ ε := by
  rw [ae_iff, measure_infinite_quotient_eq_iInf_iSup]
  constructor
  · intro h ε hε
    have hh : (⨅ b : ℕ, ⨆ n : ℕ, μ {R : EInf | b < prefixBlockCount n R}) < ε := by
      rwa [h]
    obtain ⟨b, hb⟩ := iInf_lt_iff.mp hh
    refine ⟨b, fun n => ?_⟩
    exact (le_iSup (fun n : ℕ => μ {R : EInf | b < prefixBlockCount n R}) n).trans hb.le
  · intro h
    apply le_antisymm ?_ bot_le
    apply le_of_forall_gt_imp_ge_of_dense
    intro ε hε
    obtain ⟨b, hb⟩ := h ε hε
    exact (iInf_le (fun b : ℕ => ⨆ n : ℕ,
      μ {R : EInf | b < prefixBlockCount n R}) b).trans (iSup_le hb)

theorem finite_quotient_of_rel_le {R S : EInf}
    (h : ∀ i j, R.r i j → S.r i j) (hR : Finite (Quotient R)) : Finite (Quotient S) := by
  let : Finite (Quotient R) := hR
  let f : Quotient R → Quotient S := Quotient.map id h
  apply Finite.of_surjective f
  intro q
  induction q using Quotient.inductionOn with
  | _ i => exact ⟨Quotient.mk R i, rfl⟩

theorem ae_finite_all_pos_of_reciprocal_times
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X : ℝ → Ω → EInf)
    (hmono : ∀ᵐ ω ∂μ, ∀ s t : ℝ, 0 < s → s ≤ t →
      ∀ i j, (X s ω).r i j → (X t ω).r i j)
    (hfin : ∀ n : ℕ, ∀ᵐ ω ∂μ, Finite (Quotient (X (1 / (n + 1 : ℝ)) ω))) :
    ∀ᵐ ω ∂μ, ∀ t : ℝ, 0 < t → Finite (Quotient (X t ω)) := by
  have hall := ae_all_iff.mpr hfin
  filter_upwards [hmono, hall] with ω hm hf t ht
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt ht
  exact finite_quotient_of_rel_le
    (hm (1 / (n + 1 : ℝ)) t (by positivity) hn.le) (hf n)

theorem ae_finite_all_pos_of_uniform_prefix_tightness
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (X : ℝ → Ω → EInf) (hm : ∀ t : ℝ, Measurable (X t))
    (hmono : ∀ᵐ ω ∂μ, ∀ s t : ℝ, 0 < s → s ≤ t →
      ∀ i j, (X s ω).r i j → (X t ω).r i j)
    (htight : ∀ (l : ℕ) (ε : ℝ≥0∞), 0 < ε → ∃ b : ℕ, ∀ n : ℕ,
      μ {ω | b < prefixBlockCount n (X (1 / (l + 1 : ℝ)) ω)} ≤ ε) :
    ∀ᵐ ω ∂μ, ∀ t : ℝ, 0 < t → Finite (Quotient (X t ω)) := by
  apply ae_finite_all_pos_of_reciprocal_times μ X hmono
  intro l
  have hfin : ∀ᵐ R ∂μ.map (X (1 / (l + 1 : ℝ))), Finite (Quotient R) := by
    apply (finite_quotient_ae_iff_uniform_tightness _).mpr
    intro ε hε
    obtain ⟨b, hb⟩ := htight l ε hε
    refine ⟨b, fun n => ?_⟩
    rw [Measure.map_apply (hm _) (measurableSet_lt measurable_const
      (measurable_prefixBlockCount n))]
    exact hb n
  exact (ae_map_iff (hm _).aemeasurable measurableSet_finite_quotient).mp hfin

end Rhone.Coalescent
