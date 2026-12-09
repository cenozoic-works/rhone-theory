/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.Xi.PoissonCadlagClock

/-! # Finite-prefix uniformization of arbitrary iid colour marks -/

@[expose] public section

noncomputable section

namespace Rhone.Coalescent.ExchangeablePartition

open Finset MeasureTheory ProbabilityTheory Rhone.MarkovChain
open scoped ENNReal NNReal
attribute [local instance] xiPartitionMeasurableSpace xiPartitionDiscreteMeasurableSpace

private theorem xiGenerationPrefix_colour_preimage {n : ℕ} (k : ℕ)
    (w : ℕ → XiPrefixState n) :
    xiGenerationPrefix n ⁻¹' {x | ∀ i ≤ k, x i = w i} =
      if (⊥ : XiPrefixState n) = w 0 then
        Set.pi (range k : Set ℕ) (fun t => xiLeastCoagulate (w t) ⁻¹' {w (t + 1)})
      else ∅ := by
  classical
  ext z
  change (∀ t ≤ k, xiGenerationPrefix n z t = w t) ↔ _
  split_ifs with h
  · simp only [Set.mem_pi, Finset.mem_coe, mem_range, Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro hz t ht
      have he := hz (t + 1) (by omega)
      change xiLeastCoagulate (xiGenerationPrefix n z t) (z t) = _ at he
      rwa [hz t (by omega)] at he
    · intro hz t ht
      induction t with
      | zero => exact h
      | succ t ih =>
        change xiLeastCoagulate (xiGenerationPrefix n z t) (z t) = w (t + 1)
        rw [ih (by omega)]
        exact hz t (by omega)
  · simp only [Set.notMem_empty, iff_false]
    exact fun hz => h (hz 0 (Nat.zero_le _))

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem map_iidColourStream_prefix {n : ℕ} (μ : Measure (ℕ → ℕ)) [IsProbabilityMeasure μ]
    (C : FinChain (XiPrefixState n))
    (hC : ∀ π σ, ((μ.map (xiLeastCoagulate π))).real {σ} = C.P π σ) :
    (Measure.infinitePi (fun _ : ℕ => μ)).map (xiGenerationPrefix n) = C.pathLaw ⊥ := by
  apply measure_ext_of_cylinder
  intro k w
  let A : Set (ℕ → XiPrefixState n) := {x | ∀ i ≤ k, x i = w i}
  have hA : MeasurableSet A := by
    rw [show A = ⋂ i, ⋂ (_ : i ≤ k), (fun x : ℕ → XiPrefixState n => x i) ⁻¹' {w i} by
      ext x
      simp [A]]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
      measurable_pi_apply i (measurableSet_singleton (w i))
  change ((Measure.infinitePi (fun _ : ℕ => μ)).map (xiGenerationPrefix n)) A = C.pathLaw ⊥ A
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  change _ = (C.pathLaw ⊥).real {x | ∀ i ≤ k, x i = w i}
  rw [FinChain.pathLaw_real_cylinder, Measure.map_apply (measurable_xiGenerationPrefix n) hA]
  change (Measure.infinitePi (fun _ : ℕ => μ)
    (xiGenerationPrefix n ⁻¹' {x | ∀ i ≤ k, x i = w i})).toReal = _
  rw [xiGenerationPrefix_colour_preimage]
  split_ifs with h₀
  · rw [Measure.infinitePi_pi (fun _ : ℕ => μ) (fun t _ => measurable_xiLeastCoagulate (w t)
        (measurableSet_singleton (w (t + 1)))), ENNReal.toReal_prod, one_mul]
    apply prod_congr rfl
    intro t _
    change μ.real (xiLeastCoagulate (w t) ⁻¹' {w (t + 1)}) = _
    rw [← map_measureReal_apply (measurable_xiLeastCoagulate (w t))
      (measurableSet_singleton (w (t + 1))), hC]
  · rw [measure_empty, ENNReal.toReal_zero, zero_mul]

private theorem colourClockCount_mono {k : ℕ} (u : Fin k → ℕ) :
    Monotone (clockCountThrough u) := by
  intro i j hij
  exact sum_le_sum_of_subset_of_nonneg
    (range_mono (Nat.succ_le_succ (Fin.le_def.mp hij))) (fun _ _ _ => Nat.zero_le _)

private theorem colourClockCount_delta {k : ℕ} (u : Fin k → ℕ) (i : Fin k) :
    clockCountThrough u i -
      (Fin.cons 0 (clockCountThrough u) : Fin (k + 1) → ℕ) i.castSucc = u i := by
  have he : (Fin.cons 0 (clockCountThrough u) : Fin (k + 1) → ℕ) i.castSucc =
      ∑ j ∈ range i.val, if h : j < k then u ⟨j, h⟩ else 0 := by
    cases k with
    | zero => exact i.elim0
    | succ k =>
      refine Fin.cases ?_ (fun j => ?_) i
      · simp
      · rw [← Fin.succ_castSucc, Fin.cons_succ]
        rfl
  rw [he, clockCountThrough, sum_range_succ, dite_eq_left i.isLt, Nat.add_sub_cancel_left]

private theorem measurable_colourPoissonSchedulePrefix (n k : ℕ) :
    Measurable (xiPoissonSchedulePrefix n (k := k)) := by
  apply Measurable.of_eval
  intro i
  apply measurable_from_prod_countable_right
  intro u
  exact (measurable_pi_apply (clockCountThrough u i)).comp (measurable_xiGenerationPrefix n)

private theorem poissonColourSchedule_real_fdd {n k : ℕ} (μ : Measure (ℕ → ℕ))
    [IsProbabilityMeasure μ] (C : FinChain (XiPrefixState n)) (R : RateChain (XiPrefixState n))
    (r : ℝ≥0) (hr : 0 < r) (hQ : C.P = 1 + (r : ℝ)⁻¹ • R.Q)
    (hC : ∀ π σ, (μ.map (xiLeastCoagulate π)).real {σ} = C.P π σ)
    (Δ : Fin k → ℝ≥0) (q : Fin k → XiPrefixState n) :
    (((Measure.infinitePi (fun i => poissonMeasure (r * Δ i))).prod
      (Measure.infinitePi (fun _ : ℕ => μ))).map (xiPoissonSchedulePrefix n)).real {q} =
      chainProd (fun i => R.semigroup (Δ i)) (⊥ : XiPrefixState n) q := by
  let ζ := Measure.infinitePi (fun _ : ℕ => μ)
  let ν := Measure.infinitePi (fun i => poissonMeasure (r * Δ i))
  let f := xiPoissonSchedulePrefix n (k := k)
  let A := f ⁻¹' {q}
  let g (i : Fin k) (j : ℕ) := ENNReal.ofReal
    (C.stepN j ((Fin.cons ⊥ q : Fin (k + 1) → XiPrefixState n) i.castSucc) (q i))
  have hg (u : Fin k → ℕ) : ζ (Prod.mk u ⁻¹' A) = ∏ i, g i (u i) := by
    let B : Set (ℕ → XiPrefixState n) := {w | ∀ i, w (clockCountThrough u i) = q i}
    have hB : MeasurableSet B := by
      have he : B = ⋂ i, (fun w : ℕ → XiPrefixState n => w (clockCountThrough u i)) ⁻¹' {q i} := by
        ext w
        simp [B]
      rw [he]
      exact MeasurableSet.iInter fun i => measurable_pi_apply _ (measurableSet_singleton _)
    have he : Prod.mk u ⁻¹' A = xiGenerationPrefix n ⁻¹' B := by
      ext z
      exact ⟨fun hz i => congrFun (Set.mem_singleton_iff.mp hz) i, fun hz =>
        Set.mem_singleton_iff.mpr (funext hz)⟩
    rw [he, ← Measure.map_apply (measurable_xiGenerationPrefix n) hB]
    change ((Measure.infinitePi (fun _ : ℕ => μ)).map (xiGenerationPrefix n)) B = _
    rw [map_iidColourStream_prefix μ C hC]
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
    change ENNReal.ofReal ((C.pathLaw ⊥).real {w | ∀ i, w (clockCountThrough u i) = q i}) = _
    rw [C.pathLaw_real_fdd _ (colourClockCount_mono u), chainProd]
    simp_rw [colourClockCount_delta]
    exact ENNReal.ofReal_prod_of_nonneg (fun i _ => C.stepN_nonneg _ _ _)
  have hm : MeasurableSet A :=
    measurable_colourPoissonSchedulePrefix n k (measurableSet_singleton q)
  rw [measureReal_def, Measure.map_apply (measurable_colourPoissonSchedulePrefix n k)
    (measurableSet_singleton q)]
  change ((ν.prod ζ) A).toReal = _
  rw [Measure.prod_apply hm, lintegral_congr hg]
  have hind : iIndepFun (fun i (u : Fin k → ℕ) => g i (u i)) ν :=
    iIndepFun_infinitePi (X := g) (fun _ => measurable_of_countable _)
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun univ _ hind
    (fun i => (measurable_of_countable (g i)).comp (measurable_pi_apply i)), ENNReal.toReal_prod,
    chainProd]
  apply prod_congr rfl
  intro i _
  have hmapi : ν.map (fun u => u i) = poissonMeasure (r * Δ i) :=
    Measure.infinitePi_map_eval (fun i => poissonMeasure (r * Δ i)) i
  rw [← lintegral_map (measurable_of_countable (g i)) (measurable_pi_apply i), hmapi]
  rw [RateChain.lintegral_ofReal_stepN_poisson_eq_semigroup _ C r hr hQ]
  exact ENNReal.toReal_ofReal (R.semigroup_nonneg (Δ i).property
    ((Fin.cons ⊥ q : Fin (k + 1) → XiPrefixState n) i.castSucc) (q i))

/-- Source: schweinsberg2000, sec. 3, Prop. 12. -/
theorem poissonColourStream_prefix_hasFDD {n : ℕ} (μ : Measure (ℕ → ℕ))
    [IsProbabilityMeasure μ] (C : FinChain (XiPrefixState n)) (R : RateChain (XiPrefixState n))
    (r : ℝ≥0) (hr : 0 < r) (hQ : C.P = 1 + (r : ℝ)⁻¹ • R.Q)
    (hC : ∀ π σ, (μ.map (xiLeastCoagulate π)).real {σ} = C.P π σ) :
    R.HasFDD ⊥ ((poissonCommonClockLaw r).prod (Measure.infinitePi (fun _ : ℕ => μ)))
      (fun t (u : (ℝ≥0 → ℕ) × (ℕ → ℕ → ℕ)) =>
        xiGenerationPrefix n u.2 (poissonClockRightContinuous u.1 t)) := by
  have hObs (t : ℝ≥0) :
      Measurable (fun u : (ℝ≥0 → ℕ) × (ℕ → ℕ → ℕ) => xiGenerationPrefix n u.2 (u.1 t)) := by
    let f (u : ℕ × (ℕ → ℕ → ℕ)) := xiGenerationPrefix n u.2 u.1
    have hf : Measurable f := by
      apply measurable_from_prod_countable_right
      intro j
      exact (measurable_pi_apply j).comp (measurable_xiGenerationPrefix n)
    exact hf.comp (f := fun u : (ℝ≥0 → ℕ) × (ℕ → ℕ → ℕ) => (u.1 t, u.2))
      (((measurable_pi_apply t).comp measurable_fst).prodMk measurable_snd)
  let g : ((ℝ≥0 → ℕ) × (ℕ → ℕ → ℕ)) → ((ℝ≥0 → ℕ) × (ℕ → ℕ → ℕ)) :=
    Prod.map poissonClockRightContinuous id
  have hg : Measurable g := measurable_poissonClockRightContinuous.prodMap measurable_id
  refine ⟨fun t => (hObs t).comp hg, ?_⟩
  intro k t ht
  let κ := poissonCommonClockLaw r
  let ζ := Measure.infinitePi (fun _ : ℕ => μ)
  let e : (ℝ≥0 → ℕ) → (Fin k → ℕ) := fun z i => z (t i)
  let f (u : (Fin k → ℕ) × (ℕ → ℕ → ℕ)) (i : Fin k) := xiGenerationPrefix n u.2 (u.1 i)
  have he : Measurable e := Measurable.of_eval fun i => measurable_pi_apply (t i)
  have hf : Measurable f := by
    apply Measurable.of_eval
    intro i
    apply measurable_from_prod_countable_right
    intro v
    exact (measurable_pi_apply (v i)).comp (measurable_xiGenerationPrefix n)
  have hprod : (κ.prod ζ).map g = κ.prod ζ := by
    rw [← Measure.map_prod_map κ ζ measurable_poissonClockRightContinuous measurable_id,
      show κ.map poissonClockRightContinuous = κ from
        poissonCommonClockLaw_map_rightContinuous r hr,
      Measure.map_id]
  change (κ.prod ζ).map ((f ∘ Prod.map e id) ∘ g) = _
  rw [← Measure.map_map (hf.comp (he.prodMap measurable_id)) hg, hprod,
    ← Measure.map_map hf (he.prodMap measurable_id),
    ← Measure.map_prod_map κ ζ he measurable_id, Measure.map_id,
    show κ.map e = poissonCountFDD r t ht from poissonCommonClockLaw_fdd r hr t ht]
  let ν := Measure.infinitePi (fun i => poissonMeasure (r * xiPoissonObservationIntervals t ht i))
  change (((ν.map clockCountThrough).prod ζ).map f) = _
  rw [← show ζ.map id = ζ from Measure.map_id,
    Measure.map_prod_map ν ζ (measurable_of_countable _) measurable_id,
    Measure.map_map hf ((measurable_of_countable _).prodMap measurable_id)]
  change ((ν.prod ζ).map (xiPoissonSchedulePrefix n)) = _
  apply Measure.ext_of_singleton
  intro q
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) ?_).mp
  · change ((ν.prod ζ).map (xiPoissonSchedulePrefix n)).real {q} = _
    have hrhs : (R.fdd ⊥ (fun i => (t i : ℝ)) {q}).toReal =
        chainProd (fun i => R.semigroup (xiPoissonObservationIntervals t ht i)) ⊥ q := by
      rw [RateChain.fdd_apply_singleton]
      refine (ENNReal.toReal_ofReal (R.fddMass_nonneg ⊥
        (t := fun i => (t i : ℝ)) (fun i j hij => ht hij) (fun i => (t i).property) q)).trans ?_
      rw [RateChain.fddMass_eq_chainProd]
      rfl
    exact (poissonColourSchedule_real_fdd μ C R r hr hQ hC
      (xiPoissonObservationIntervals t ht) q).trans hrhs.symm
  · rw [RateChain.fdd_apply_singleton]
    exact ENNReal.ofReal_ne_top

end Rhone.Coalescent.ExchangeablePartition
