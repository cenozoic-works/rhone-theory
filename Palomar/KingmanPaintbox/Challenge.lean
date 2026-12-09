/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Tactic
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.Probability.Kernel.Composition.MeasureComp

/-! # Kingman's ranked paintbox representation and unique directing law -/

set_option maxSynthPendingDepth 3

@[expose] public section

elab "clear_aux_proof_cache" : command =>
  Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

elab "set_main_module " m:ident : command =>
  Lean.modifyEnv fun env => env.setMainModule m.getId

set_main_module Rhone.Coalescent.ExchangeablePartition.InfinitePartitions

namespace Rhone.Coalescent.ExchangeablePartition

abbrev EInf := Setoid ℕ

end Rhone.Coalescent.ExchangeablePartition

clear_aux_proof_cache

set_main_module Rhone.Coalescent.ExchangeablePartition.PartitionEncoding

namespace Rhone.Coalescent.ExchangeablePartition

open MeasureTheory

open Classical in
noncomputable def encode (R : EInf) : ℕ × ℕ → Bool := fun p ↦ decide (R.r p.1 p.2)

noncomputable scoped instance measurableSpace_EInf : MeasurableSpace EInf :=
  MeasurableSpace.comap encode inferInstance

end Rhone.Coalescent.ExchangeablePartition

clear_aux_proof_cache

set_main_module Rhone.Coalescent.ExchangeablePartition.PaintboxConstruction

namespace Rhone.Coalescent.ExchangeablePartition

open Filter Nat

def paintboxRel (Z : ℕ → ℕ) : Setoid ℕ where
  r i j := i = j ∨ (Z i = Z j ∧ 1 ≤ Z i)
  iseqv := by
    constructor
    · intro i
      exact Or.inl rfl
    · rintro i j (h | ⟨h, hz⟩)
      · exact Or.inl h.symm
      · exact Or.inr ⟨h.symm, h ▸ hz⟩
    · rintro i j k (hij | ⟨hij, hzi⟩) (hjk | ⟨hjk, hzj⟩)
      · exact Or.inl (hij.trans hjk)
      · exact Or.inr (hij ▸ ⟨hjk, hzj⟩)
      · exact Or.inr ⟨hjk ▸ hij, hzi⟩
      · exact Or.inr ⟨hij.trans hjk, hzi⟩

theorem paintboxRel_rel (Z : ℕ → ℕ) (i j : ℕ) :
    (paintboxRel Z).r i j ↔ i = j ∨ (Z i = Z j ∧ 1 ≤ Z i) := Iff.rfl

def permAction (σ : Equiv.Perm ℕ) (R : Setoid ℕ) : Setoid ℕ := Setoid.comap σ.symm R

end Rhone.Coalescent.ExchangeablePartition

clear_aux_proof_cache

set_main_module Rhone.Coalescent.ExchangeablePartition.PaintboxMeasure

namespace Rhone.Coalescent.ExchangeablePartition

open MeasureTheory ProbabilityTheory

theorem measurable_paintboxRel {Ω : Type*} [MeasurableSpace Ω] {Z : ℕ → Ω → ℕ}
    (hZ : ∀ i, Measurable (Z i)) :
    Measurable (fun ω => paintboxRel (fun i => Z i ω)) := by
  classical
  apply measurable_comap_iff.mpr
  apply Measurable.of_eval
  intro p
  apply measurable_to_bool
  have hrel : {ω | encode (paintboxRel (fun i => Z i ω)) p = true} =
      {ω | p.1 = p.2 ∨ (Z p.1 ω = Z p.2 ω ∧ 1 ≤ Z p.1 ω)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, encode, decide_eq_true_eq]
    exact paintboxRel_rel _ _ _
  change MeasurableSet {ω | encode (paintboxRel (fun i => Z i ω)) p = true}
  rw [hrel]
  by_cases hp : p.1 = p.2
  · simp [hp]
  · simpa only [hp, false_or, Set.inter_def, Set.mem_ofPred_eq] using
      (measurableSet_eq_fun (hZ p.1) (hZ p.2)).inter
        (measurableSet_le measurable_const (hZ p.1))

noncomputable def colouringPartitionLaw {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (Z : ℕ → Ω → ℕ) : Measure EInf :=
  μ.map (fun ω => paintboxRel (fun i => Z i ω))

noncomputable def iidColourMeasure (p : PMF ℕ) : Measure (ℕ → ℕ) :=
  Measure.infinitePi (fun _ : ℕ => p.toMeasure)

instance iidColourMeasure_isProbabilityMeasure (p : PMF ℕ) :
    IsProbabilityMeasure (iidColourMeasure p) := by
  unfold iidColourMeasure
  infer_instance

noncomputable def paintboxLaw (p : PMF ℕ) : Measure EInf :=
  colouringPartitionLaw (iidColourMeasure p) (fun i z => z i)

end Rhone.Coalescent.ExchangeablePartition

clear_aux_proof_cache

set_main_module Rhone.Coalescent.ExchangeablePartition.RankedPaintbox

namespace Rhone.Coalescent.ExchangeablePartition

open MeasureTheory ProbabilityTheory Set

def RankedMass := {p : PMF ℕ // Antitone (fun n => p (n + 1))}

instance rankedMassMeasurableSpace : MeasurableSpace RankedMass :=
  MeasurableSpace.comap (fun s : RankedMass => fun n => s.1 n) inferInstance

theorem measurable_rankedMass_apply (i : ℕ) :
    Measurable (fun s : RankedMass => s.1 i) :=
  (measurable_pi_apply i).comp (comap_measurable (fun s : RankedMass => fun n => s.1 n))

theorem measurable_iidColourMeasure {Ω : Type*} [MeasurableSpace Ω] (p : Ω → PMF ℕ)
    (hp : ∀ i, Measurable (fun ω => p ω i)) : Measurable (fun ω => iidColourMeasure (p ω)) := by
  classical
  apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders
  intro s hs
  obtain ⟨I, S, hS, rfl⟩ := (mem_measurableCylinders s).mp hs
  have heq (ω : Ω) : iidColourMeasure (p ω) (cylinder I S) =
      ∑' x : I → ℕ, S.indicator (fun x => ∏ i : I, p ω (x i)) x := by
    change iidColourMeasure (p ω) (I.restrict ⁻¹' S) = _
    rw [← Measure.map_apply (f := I.restrict) (by fun_prop) hS]
    rw [iidColourMeasure, Measure.infinitePi_map_restrict]
    rw [← Measure.tsum_indicator_apply_singleton _ S hS]
    apply tsum_congr
    intro x
    simp only [Measure.pi_singleton, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  simp_rw [heq]
  apply Measurable.tsum
  intro x
  by_cases hx : x ∈ S
  · simp only [Set.indicator_of_mem hx]
    exact Finset.measurable_prod Finset.univ (fun i _ => hp (x i))
  · simp only [Set.indicator_of_notMem hx]
    exact measurable_const

theorem measurable_rankedPaintboxLaw : Measurable (fun s : RankedMass => paintboxLaw s.1) := by
  exact (Measure.measurable_map paintboxRel
    (measurable_paintboxRel (fun i => measurable_pi_apply i))).comp
      (measurable_iidColourMeasure (fun s : RankedMass => s.1) measurable_rankedMass_apply)

noncomputable def rankedPaintboxKernel : Kernel RankedMass EInf where
  toFun s := paintboxLaw s.1
  measurable' := measurable_rankedPaintboxLaw

noncomputable def rankedPaintboxMixture (ν : Measure RankedMass) : Measure EInf :=
  rankedPaintboxKernel ∘ₘ ν

end Rhone.Coalescent.ExchangeablePartition

clear_aux_proof_cache

set_main_module Palomar.KingmanPaintbox.Challenge

namespace Rhone.Coalescent.ExchangeablePartition

open MeasureTheory

/-- Source: berestycki2009, sec. 1.1, 1.1; berestycki2009, Thm 1.1, p. 10. -/
theorem kingman_ranked_paintbox_existsUnique_of_finite (P : Measure EInf) [IsProbabilityMeasure P]
    (hP : ∀ σ : Equiv.Perm ℕ, {i | σ i ≠ i}.Finite → P.map (permAction σ) = P) :
    ∃! ρ : Measure RankedMass, IsProbabilityMeasure ρ ∧ rankedPaintboxMixture ρ = P := by
  sorry

end Rhone.Coalescent.ExchangeablePartition
