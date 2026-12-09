/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.Xi.PositiveClockGenealogy
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Independence.Integration
public import Rhone.MarkovChain.JumpProcesses.PathLawFiniteDim

/-! # Poisson sampling of the finite-intensity Xi paintbox genealogy -/

@[expose] public section

noncomputable section

namespace Rhone.MarkovChain.RateChain

open Finset MeasureTheory ProbabilityTheory NormedSpace
open scoped NNReal ENNReal Matrix.Norms.Operator

/-- Source: schweinsberg2000, sec. 3, eq. (15)–(18), pp. 10–11. -/
theorem semigroup_eq_poisson_stepN {S : Type*} [Fintype S] [DecidableEq S]
    (R : RateChain S) (C : FinChain S) (r : ℝ≥0) (hr : 0 < r)
    (hC : C.P = 1 + (r : ℝ)⁻¹ • R.Q) (t : ℝ≥0) (x y : S) :
    R.semigroup t x y = ∑' k : ℕ, (poissonMeasure (r * t)).real {k} * C.stepN k x y := by
  let s : ℝ := (r : ℝ) * (t : ℝ)
  have hr' : (r : ℝ) ≠ 0 := (NNReal.coe_pos.mpr hr).ne'
  have hQ : R.Q = (r : ℝ) • (C.P - 1) := by
    rw [hC, add_sub_cancel_left, smul_smul, mul_inv_cancel₀ hr', one_smul]
  have hdecomp : (t : ℝ) • R.Q = s • C.P + algebraMap ℝ (Matrix S S ℝ) (-s) := by
    simp only [hQ, smul_sub, smul_smul, Algebra.algebraMap_eq_smul_one, neg_smul,
      ← sub_eq_add_neg]
    exact congrArg (fun u : ℝ => u • C.P - u • (1 : Matrix S S ℝ)) (mul_comm _ _)
  have halg : exp (algebraMap ℝ (Matrix S S ℝ) (-s)) =
      Real.exp (-s) • (1 : Matrix S S ℝ) := by
    rw [Real.exp_eq_exp_ℝ]
    exact (algebraMap_exp_comm (𝕂 := ℝ) (𝔸 := Matrix S S ℝ) (-s)).symm.trans
      (Algebra.algebraMap_eq_smul_one _)
  rw [semigroup, hdecomp, Matrix.exp_add_of_commute _ _ (Algebra.commute_algebraMap_right _ _),
    halg, mul_smul_comm, mul_one, Matrix.smul_apply, smul_eq_mul]
  have hs := (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℝ x y)).hasSum
    (exp_series_hasSum_exp' (𝕂 := ℝ) (s • C.P))
  refine (HasSum.tsum_eq (hs.mul_left (Real.exp (-s)))).symm.trans ?_
  apply tsum_congr
  intro k
  change Real.exp (-s) * (((k.factorial : ℝ)⁻¹) • (s • C.P)^k) x y = _
  rw [smul_pow, smul_smul, Matrix.smul_apply, smul_eq_mul, poissonMeasure_real_singleton]
  simp only [NNReal.coe_mul, ← show s = (r : ℝ) * (t : ℝ) from rfl, FinChain.stepN]
  ring

/-- Source: schweinsberg2000, sec. 3, eq. (15)–(18), pp. 10–11. -/
theorem lintegral_ofReal_stepN_poisson_eq_semigroup {S : Type*} [Fintype S] [DecidableEq S]
    (R : RateChain S) (C : FinChain S) (r : ℝ≥0) (hr : 0 < r)
    (hC : C.P = 1 + (r : ℝ)⁻¹ • R.Q) (t : ℝ≥0) (x y : S) :
    (∫⁻ k, ENNReal.ofReal (C.stepN k x y) ∂poissonMeasure (r * t)) =
      ENNReal.ofReal (R.semigroup t x y) := by
  have hf : Integrable (fun k : ℕ => C.stepN k x y) (poissonMeasure (r * t)) := by
    apply Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable 1
    exact ae_of_all _ (fun k => by
      rw [Real.norm_eq_abs, abs_of_nonneg (C.stepN_nonneg k x y)]
      exact C.stepN_le_one k x y)
  rw [← ofReal_integral_eq_lintegral_ofReal hf (ae_of_all _ fun k => C.stepN_nonneg k x y),
    integral_poissonMeasure' hf, semigroup_eq_poisson_stepN R C r hr hC t]
  congr 1
  apply tsum_congr
  intro k
  rw [poissonMeasure_real_singleton, smul_eq_mul]

end Rhone.MarkovChain.RateChain

namespace Rhone.Coalescent.ExchangeablePartition

open Finset MeasureTheory ProbabilityTheory Rhone.MarkovChain
open scoped NNReal ENNReal
attribute [local instance] xiPartitionMeasurableSpace xiPartitionDiscreteMeasurableSpace

/-- Source: schweinsberg2000, sec. 3, eq. (15)–(18), pp. 10–11. -/
def xiPaintboxEventRate (Ξ : Measure RankedMass) : ℝ≥0 :=
  (xiEventIntensityMeasure Ξ Set.univ).toNNReal

/-- Source: schweinsberg2000, sec. 3, eq. (15)–(18), pp. 10–11. -/
theorem xiPaintboxEventRate_pos (Ξ : Measure RankedMass)
    (h₀ : xiEventIntensityMeasure Ξ Set.univ ≠ 0)
    (hfin : xiEventIntensityMeasure Ξ Set.univ ≠ ∞) : 0 < xiPaintboxEventRate Ξ :=
  ENNReal.toNNReal_pos h₀ hfin

/-- Source: schweinsberg2000, sec. 3, eq. (15)–(18), pp. 10–11. -/
theorem xiPaintboxEventRate_inv_mul_intensity (Ξ : Measure RankedMass)
    (h₀ : xiEventIntensityMeasure Ξ Set.univ ≠ 0)
    (hfin : xiEventIntensityMeasure Ξ Set.univ ≠ ∞) :
    (((xiPaintboxEventRate Ξ)⁻¹ : ℝ≥0) : ℝ≥0∞) * xiEventIntensityMeasure Ξ Set.univ = 1 := by
  have hr : (xiPaintboxEventRate Ξ : ℝ≥0∞) = xiEventIntensityMeasure Ξ Set.univ :=
    ENNReal.coe_toNNReal hfin
  rw [ENNReal.coe_inv (xiPaintboxEventRate_pos Ξ h₀ hfin).ne', hr,
    ENNReal.inv_mul_cancel h₀ hfin]

/-- Source: schweinsberg2000, sec. 3, eq. (15)–(18), pp. 10–11. -/
theorem xiGenerationColourLaw_at_event_rate (Ξ : Measure RankedMass)
    (h₀ : xiEventIntensityMeasure Ξ Set.univ ≠ 0)
    (hfin : xiEventIntensityMeasure Ξ Set.univ ≠ ∞) :
    xiGenerationColourLaw Ξ (xiPaintboxEventRate Ξ)⁻¹ =
      ((xiEventIntensityMeasure Ξ Set.univ)⁻¹) •
        (xiEventIntensityMeasure Ξ).bind rankedColourKernel := by
  rw [xiGenerationColourLaw, xiPaintboxEventRate_inv_mul_intensity Ξ h₀ hfin, tsub_self, zero_smul,
    zero_add, ENNReal.coe_inv (xiPaintboxEventRate_pos Ξ h₀ hfin).ne']
  exact congrArg (fun a : ℝ≥0∞ => a⁻¹ • (xiEventIntensityMeasure Ξ).bind rankedColourKernel)
    (ENNReal.coe_toNNReal hfin)

/-- Source: schweinsberg2000, sec. 3, eq. (15)–(18), pp. 10–11. -/
def xiPoissonPaintboxAtTime (Ξ : Measure RankedMass) (t : ℝ≥0) :
    Measure (ℕ × (ℕ → ℕ → ℕ)) :=
  (poissonMeasure (xiPaintboxEventRate Ξ * t)).prod
    (xiGenerationColourStream Ξ (xiPaintboxEventRate Ξ)⁻¹)

private theorem measurable_xiPoissonPrefixObservation (n : ℕ) :
    Measurable (fun u : ℕ × (ℕ → ℕ → ℕ) => xiGenerationPrefix n u.2 u.1) := by
  apply measurable_from_prod_countable_right
  intro k
  exact (measurable_pi_apply k).comp (measurable_xiGenerationPrefix n)

/-- Source: schweinsberg2000, sec. 3, eq. (15)–(18), pp. 10–11. -/
theorem xiPoissonPaintboxAtTime_real_prefix (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    (h₀ : xiEventIntensityMeasure Ξ Set.univ ≠ 0) (hfin : xiEventIntensityMeasure Ξ Set.univ ≠ ∞)
    (t : ℝ≥0) (n : ℕ) (q : XiPrefixState n) :
    ((xiPoissonPaintboxAtTime Ξ t).map (fun u => xiGenerationPrefix n u.2 u.1)).real {q} =
      (xiPartitionChain Ξ).semigroup t (⊥ : XiPrefixState n) q := by
  let r := xiPaintboxEventRate Ξ
  have hr : 0 < r := xiPaintboxEventRate_pos Ξ h₀ hfin
  have ha : 0 < r⁻¹ := inv_pos.mpr hr
  have hc : ((r⁻¹ : ℝ≥0) : ℝ≥0∞) * xiEventIntensityMeasure Ξ Set.univ ≤ 1 :=
    (xiPaintboxEventRate_inv_mul_intensity Ξ h₀ hfin).le
  let C := xiPositiveClockFinChain Ξ r⁻¹ ha hc n
  let μ := xiGenerationColourStream Ξ r⁻¹
  let ν := poissonMeasure (r * t)
  let _ : IsProbabilityMeasure (xiGenerationColourLaw Ξ r⁻¹) :=
    xiGenerationColourLaw_isProbabilityMeasure Ξ r⁻¹ hc
  let _ : IsProbabilityMeasure μ := by
    change IsProbabilityMeasure (Measure.infinitePi (fun _ : ℕ => xiGenerationColourLaw Ξ r⁻¹))
    infer_instance
  have hC : C.P = 1 + (r : ℝ)⁻¹ • (xiPartitionChain (α := Fin n) Ξ).Q := by
    change 1 + ((r⁻¹ : ℝ≥0) : ℝ) • _ = _
    rw [NNReal.coe_inv]
  let A : Set (ℕ × (ℕ → ℕ → ℕ)) := {u | xiGenerationPrefix n u.2 u.1 = q}
  let g := fun k => μ (Prod.mk k ⁻¹' A)
  have hg (k : ℕ) : g k = ENNReal.ofReal (C.stepN k ⊥ q) := by
    change μ {z | xiGenerationPrefix n z k = q} = _
    have e := C.map_eval_singleton k ⊥ q
    rw [← map_xiGenerationColourStream_prefix Ξ r⁻¹ ha hc n] at e
    rw [Measure.map_map (measurable_pi_apply k) (measurable_xiGenerationPrefix n),
      Measure.map_apply ((measurable_pi_apply k).comp (measurable_xiGenerationPrefix n))
        (measurableSet_singleton q)] at e
    exact e
  have hm : MeasurableSet A := measurable_xiPoissonPrefixObservation n (measurableSet_singleton q)
  rw [measureReal_def, Measure.map_apply (measurable_xiPoissonPrefixObservation n)
    (measurableSet_singleton q)]
  change ((ν.prod μ) A).toReal = _
  rw [Measure.prod_apply hm]
  change (∫⁻ k, g k ∂ν).toReal = _
  rw [← integral_toReal (measurable_of_countable g).aemeasurable
    (ae_of_all ν fun _ => measure_lt_top _ _)]
  have hi : Integrable (fun k => (g k).toReal) ν := by
    apply Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable 1
    exact ae_of_all ν fun k => by
      rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
      exact ENNReal.toReal_le_of_le_ofReal (by norm_num) (by simpa using (prob_le_one :
        μ (Prod.mk k ⁻¹' A) ≤ 1))
  rw [integral_poissonMeasure' hi, RateChain.semigroup_eq_poisson_stepN _ C r hr hC t]
  apply tsum_congr
  intro k
  rw [hg, ENNReal.toReal_ofReal (C.stepN_nonneg _ _ _), smul_eq_mul, poissonMeasure_real_singleton]

/-- Source: schweinsberg2000, sec. 3, eq. (15)–(18), pp. 10–11. -/
def xiPoissonScheduledPaintbox (Ξ : Measure RankedMass) {k : ℕ} (Δ : Fin k → ℝ≥0) :
    Measure ((Fin k → ℕ) × (ℕ → ℕ → ℕ)) :=
  (Measure.infinitePi (fun i => poissonMeasure (xiPaintboxEventRate Ξ * Δ i))).prod
    (xiGenerationColourStream Ξ (xiPaintboxEventRate Ξ)⁻¹)

/-- Source: schweinsberg2000, sec. 3, eq. (15)–(18), pp. 10–11. -/
def clockCountThrough {k : ℕ} (u : Fin k → ℕ) (i : Fin k) : ℕ :=
  ∑ j ∈ range (i.val + 1), if h : j < k then u ⟨j, h⟩ else 0

private theorem clockCountThrough_mono {k : ℕ} (u : Fin k → ℕ) :
    Monotone (clockCountThrough u) := by
  intro i j hij
  exact sum_le_sum_of_subset_of_nonneg
    (range_mono (Nat.succ_le_succ (Fin.le_def.mp hij))) (fun _ _ _ => Nat.zero_le _)

private theorem clockCountThrough_delta {k : ℕ} (u : Fin k → ℕ) (i : Fin k) :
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

/-- Source: schweinsberg2000, sec. 3, eq. (15)–(18), pp. 10–11. -/
def xiPoissonSchedulePrefix (n : ℕ) {k : ℕ} (u : (Fin k → ℕ) × (ℕ → ℕ → ℕ))
    (i : Fin k) : XiPrefixState n :=
  xiGenerationPrefix n u.2 (clockCountThrough u.1 i)

private theorem measurable_xiPoissonSchedulePrefix (n k : ℕ) :
    Measurable (xiPoissonSchedulePrefix n (k := k)) := by
  apply Measurable.of_eval
  intro i
  apply measurable_from_prod_countable_right
  intro u
  exact (measurable_pi_apply (clockCountThrough u i)).comp (measurable_xiGenerationPrefix n)

/-- Source: schweinsberg2000, sec. 3, eq. (15)–(18), pp. 10–11. -/
theorem xiPoissonScheduledPaintbox_real_fdd (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    (h₀ : xiEventIntensityMeasure Ξ Set.univ ≠ 0) (hfin : xiEventIntensityMeasure Ξ Set.univ ≠ ∞)
    {k : ℕ} (Δ : Fin k → ℝ≥0) (n : ℕ) (q : Fin k → XiPrefixState n) :
    ((xiPoissonScheduledPaintbox Ξ Δ).map (xiPoissonSchedulePrefix n)).real {q} =
      chainProd (fun i => (xiPartitionChain Ξ).semigroup (Δ i)) (⊥ : XiPrefixState n) q := by
  let r := xiPaintboxEventRate Ξ
  have hr : 0 < r := xiPaintboxEventRate_pos Ξ h₀ hfin
  have ha : 0 < r⁻¹ := inv_pos.mpr hr
  have hc : ((r⁻¹ : ℝ≥0) : ℝ≥0∞) * xiEventIntensityMeasure Ξ Set.univ ≤ 1 :=
    (xiPaintboxEventRate_inv_mul_intensity Ξ h₀ hfin).le
  let C := xiPositiveClockFinChain Ξ r⁻¹ ha hc n
  let μ := xiGenerationColourStream Ξ r⁻¹
  let ν := Measure.infinitePi (fun i => poissonMeasure (r * Δ i))
  let _ : IsProbabilityMeasure (xiGenerationColourLaw Ξ r⁻¹) :=
    xiGenerationColourLaw_isProbabilityMeasure Ξ r⁻¹ hc
  let _ : IsProbabilityMeasure μ := by
    change IsProbabilityMeasure (Measure.infinitePi (fun _ : ℕ => xiGenerationColourLaw Ξ r⁻¹))
    infer_instance
  have hC : C.P = 1 + (r : ℝ)⁻¹ • (xiPartitionChain (α := Fin n) Ξ).Q := by
    change 1 + ((r⁻¹ : ℝ≥0) : ℝ) • _ = _
    rw [NNReal.coe_inv]
  let f := xiPoissonSchedulePrefix n (k := k)
  let A := f ⁻¹' {q}
  let g (i : Fin k) (j : ℕ) := ENNReal.ofReal
    (C.stepN j ((Fin.cons ⊥ q : Fin (k + 1) → XiPrefixState n) i.castSucc) (q i))
  have hg (u : Fin k → ℕ) : μ (Prod.mk u ⁻¹' A) = ∏ i, g i (u i) := by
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
    change ((xiGenerationColourStream Ξ r⁻¹).map (xiGenerationPrefix n)) B = _
    rw [map_xiGenerationColourStream_prefix Ξ r⁻¹ ha hc n]
    change C.pathLaw ⊥ B = _
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
    change ENNReal.ofReal ((C.pathLaw ⊥).real {w | ∀ i, w (clockCountThrough u i) = q i}) = _
    rw [C.pathLaw_real_fdd _ (clockCountThrough_mono u), chainProd]
    simp_rw [clockCountThrough_delta]
    exact ENNReal.ofReal_prod_of_nonneg (fun i _ => C.stepN_nonneg _ _ _)
  have hm : MeasurableSet A := measurable_xiPoissonSchedulePrefix n k (measurableSet_singleton q)
  rw [measureReal_def, Measure.map_apply (measurable_xiPoissonSchedulePrefix n k)
    (measurableSet_singleton q)]
  change ((ν.prod μ) A).toReal = _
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
  rw [RateChain.lintegral_ofReal_stepN_poisson_eq_semigroup _ C r hr hC]
  exact ENNReal.toReal_ofReal ((xiPartitionChain (α := Fin n) Ξ).semigroup_nonneg (Δ i).property
    ((Fin.cons ⊥ q : Fin (k + 1) → XiPrefixState n) i.castSucc) (q i))

/-- Source: schweinsberg2000, sec. 3, eq. (15)–(18), pp. 10–11. -/
theorem xiPoissonSchedulePrefix_restrictAlong {m n k : ℕ} (h : m ≤ n)
    (u : (Fin k → ℕ) × (ℕ → ℕ → ℕ)) (i : Fin k) :
    restrictAlong (Fin.castLE h) (xiPoissonSchedulePrefix n u i) =
      xiPoissonSchedulePrefix m u i :=
  xiGenerationPrefix_restrictAlong h u.2 _

/-- Source: schweinsberg2000, sec. 3, eq. (15)–(18), pp. 10–11. -/
def xiPoissonObservationIntervals {k : ℕ} (t : Fin k → ℝ≥0) (ht : Monotone t) :
    Fin k → ℝ≥0 :=
  fun i => ⟨(t i : ℝ) - (Fin.cons 0 (fun j => (t j : ℝ)) : Fin (k + 1) → ℝ) i.castSucc,
    RateChain.fdd_increment_nonneg (fun _ _ hij => NNReal.coe_le_coe.mpr (ht hij))
      (fun j => (t j).property) i⟩

/-- Source: schweinsberg2000, sec. 3, eq. (15)–(18), pp. 10–11. -/
theorem xiPoissonScheduledPaintbox_map_fdd (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    (h₀ : xiEventIntensityMeasure Ξ Set.univ ≠ 0) (hfin : xiEventIntensityMeasure Ξ Set.univ ≠ ∞)
    {k : ℕ} (t : Fin k → ℝ≥0) (ht : Monotone t) (n : ℕ) :
    (xiPoissonScheduledPaintbox Ξ (xiPoissonObservationIntervals t ht)).map
        (xiPoissonSchedulePrefix n) =
      (xiPartitionChain (α := Fin n) Ξ).fdd ⊥ (fun j => (t j : ℝ)) := by
  let r := xiPaintboxEventRate Ξ
  have hc : ((r⁻¹ : ℝ≥0) : ℝ≥0∞) * xiEventIntensityMeasure Ξ Set.univ ≤ 1 :=
    (xiPaintboxEventRate_inv_mul_intensity Ξ h₀ hfin).le
  let _ : IsProbabilityMeasure (xiGenerationColourLaw Ξ r⁻¹) :=
    xiGenerationColourLaw_isProbabilityMeasure Ξ r⁻¹ hc
  let _ : IsProbabilityMeasure (xiGenerationColourStream Ξ r⁻¹) := by
    change IsProbabilityMeasure (Measure.infinitePi (fun _ : ℕ => xiGenerationColourLaw Ξ r⁻¹))
    infer_instance
  let Δ := xiPoissonObservationIntervals t ht
  let _ : IsProbabilityMeasure (xiPoissonScheduledPaintbox Ξ Δ) := by
    unfold xiPoissonScheduledPaintbox
    infer_instance
  apply Measure.ext_of_singleton
  intro q
  have hm := xiPoissonScheduledPaintbox_real_fdd Ξ h₀ hfin Δ n q
  have he : ((xiPartitionChain (α := Fin n) Ξ).fdd ⊥ (fun j => (t j : ℝ))) {q} =
      ENNReal.ofReal (chainProd (fun i => (xiPartitionChain Ξ).semigroup (Δ i))
        (⊥ : XiPrefixState n) q) := (xiPartitionChain Ξ).fdd_apply_singleton _ _ _
  change ((xiPoissonScheduledPaintbox Ξ Δ).map (xiPoissonSchedulePrefix n)) {q} = _
  rw [he, ← hm, measureReal_def, ENNReal.ofReal_toReal]
  exact measure_ne_top _ _

/-- Source: schweinsberg2000, sec. 3, eq. (15)–(18), pp. 10–11. -/
theorem xiPoissonScheduledPaintbox_eq_xiProcessLaw (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    (h₀ : xiEventIntensityMeasure Ξ Set.univ ≠ 0) (hfin : xiEventIntensityMeasure Ξ Set.univ ≠ ∞)
    {k : ℕ} (t : Fin k → ℝ≥0) (ht : Monotone t) (n : ℕ) :
    (xiPoissonScheduledPaintbox Ξ (xiPoissonObservationIntervals t ht)).map
        (xiPoissonSchedulePrefix n) =
      (xiProcessLaw Ξ).map (fun p j => finitePartitionOfSetoid (restrictInf n (p (t j)))) := by
  rw [xiPoissonScheduledPaintbox_map_fdd Ξ h₀ hfin t ht]
  let e : Fin n ↪ ℕ := ⟨Fin.val, Fin.val_injective⟩
  exact ((xiProcessLaw_hasFDD_sampling Ξ e).map_fdd k t ht).symm

/-- Source: schweinsberg2000, sec. 3, eq. (15)–(18), pp. 10–11. -/
theorem xiMeasure_eq_zero_of_eventIntensity_eq_zero (Ξ : Measure RankedMass)
    (h : xiEventIntensityMeasure Ξ Set.univ = 0) : Ξ = 0 := by
  apply Measure.measure_univ_eq_zero.mp
  have hle : (∫⁻ _ : RankedMass, (1 : ℝ≥0∞) ∂Ξ) ≤ ∫⁻ p, (paintboxCollisionMass p)⁻¹ ∂Ξ :=
    lintegral_mono (fun p => ENNReal.one_le_inv.mpr (paintboxCollisionMass_le_one p))
  rw [lintegral_const, one_mul, ← xiEventIntensityMeasure_total, h] at hle
  exact nonpos_iff_eq_zero.mp hle

/-- Source: schweinsberg2000, sec. 3, eq. (15)–(18), pp. 10–11. -/
theorem xiPartitionChain_semigroup_of_zero_eventIntensity (Ξ : Measure RankedMass)
    [IsFiniteMeasure Ξ] (h : xiEventIntensityMeasure Ξ Set.univ = 0) (t : ℝ) (n : ℕ) :
    (xiPartitionChain (α := Fin n) Ξ).semigroup t = 1 := by
  obtain rfl := xiMeasure_eq_zero_of_eventIntensity_eq_zero Ξ h
  rw [RateChain.semigroup, xiPartitionChain_zero_Q, smul_zero, NormedSpace.exp_zero]

private theorem measure_eq_of_joint_prefixes {k : ℕ} (μ ν : Measure (Fin k → EInf))
    [IsFiniteMeasure μ]
    (h : ∀ n, μ.map (fun p (i : Fin k) => finitePartitionOfSetoid (restrictInf n (p i))) =
      ν.map (fun p (i : Fin k) => finitePartitionOfSetoid (restrictInf n (p i)))) : μ = ν := by
  let X := fun i : ℕ × Fin k => XiPrefixState i.1
  let f (p : Fin k → EInf) (i : ℕ × Fin k) : X i :=
    finitePartitionOfSetoid (restrictInf i.1 (p i.2))
  let g (p : ∀ i, X i) (j : Fin k) := infinitePartitionOfObservations (fun n => p (n,j))
  have hf : Measurable f := Measurable.of_eval fun i =>
    (Measurable.of_discrete (f := finitePartitionOfSetoid)).comp
      ((measurable_restrictInf i.1).comp (measurable_pi_apply i.2))
  have hg : Measurable g := Measurable.of_eval fun i =>
    measurable_infinitePartitionOfObservations.comp
      (Measurable.of_eval fun n => measurable_pi_apply (n,i))
  have hgf : g ∘ f = id := by
    funext p j
    apply eq_ofCompatible
    intro n
    let P := fun m => finitePartitionOfSetoid (restrictInf m (p j))
    have hP : CompatiblePartitionObservations P := by
      intro m
      rw [restrictLast_eq_restrictAlong]
      change restrictAlong (Fin.castLEEmb (Nat.le_succ m)) (P (m+1)) = P m
      unfold P
      rw [finitePartitionOfSetoid_restrictAlong]
      rfl
    change restrictInf n (infinitePartitionOfObservations P) = restrictInf n (p j)
    rw [infinitePartitionOfObservations_restrict _ hP]
    dsimp [P]
    exact finpartitionSetoid_finitePartitionOfSetoid _
  let P (I : Finset (ℕ × Fin k)) : Measure (∀ i : I, X i) :=
    (μ.map f).map I.restrict
  let _ (I : Finset (ℕ × Fin k)) : IsFiniteMeasure (P I) := Measure.isFiniteMeasure_map _ _
  have hμ : IsProjectiveLimit (μ.map f) P := fun _ => rfl
  have hν : IsProjectiveLimit (ν.map f) P := by
    intro I
    let n := I.sup Prod.fst
    let e (p : Fin k → XiPrefixState n) (i : I) : X i :=
      restrictAlong (Fin.castLEEmb (le_sup (f := Prod.fst) i.property)) (p i.val.2)
    let fn (p : Fin k → EInf) (j : Fin k) := finitePartitionOfSetoid (restrictInf n (p j))
    have he : (I.restrict : (∀ i, X i) → _) ∘ f = e ∘ fn := by
      funext p i
      change _ = restrictAlong (Fin.castLEEmb (le_sup (f := Prod.fst) i.property)) (fn p i.val.2)
      exact (finitePartitionOfSetoid_restrictAlong
        (Fin.castLEEmb (le_sup (f := Prod.fst) i.property)) (restrictInf n (p i.val.2))).symm
    have hn : Measurable fn := Measurable.of_eval fun i =>
      (Measurable.of_discrete (f := finitePartitionOfSetoid)).comp
        ((measurable_restrictInf n).comp (measurable_pi_apply i))
    have hr : Measurable (I.restrict : (∀ i, X i) → _) := Finset.measurable_restrict I
    have hm : Measurable e := Measurable.of_discrete
    change (ν.map f).map I.restrict = (μ.map f).map I.restrict
    rw [Measure.map_map hr hf, Measure.map_map hr hf, he, ← Measure.map_map hm hn,
      ← Measure.map_map hm hn, show ν.map fn = μ.map fn from (h n).symm]
  have hm := hμ.unique hν
  rw [← Measure.map_id (μ := μ), ← hgf, ← Measure.map_map hg hf, hm,
    Measure.map_map hg hf, hgf, Measure.map_id]

/-- Source: schweinsberg2000, sec. 3, eq. (15)–(18), pp. 10–11. -/
@[instance_reducible]
def xiPoissonScheduleInfinite {k : ℕ} (u : (Fin k → ℕ) × (ℕ → ℕ → ℕ)) (i : Fin k) : EInf :=
  xiGenerationInfinitePath u.2 (clockCountThrough u.1 i)

/-- Source: schweinsberg2000, sec. 3, eq. (15)–(18), pp. 10–11. -/
theorem measurable_xiPoissonScheduleInfinite {k : ℕ} :
    Measurable (xiPoissonScheduleInfinite (k := k)) := by
  apply Measurable.of_eval
  intro i
  apply measurable_from_prod_countable_right
  intro u
  exact (measurable_pi_apply (clockCountThrough u i)).comp measurable_xiGenerationInfinitePath

/-- Source: schweinsberg2000, sec. 3, eq. (15)–(18), pp. 10–11. -/
theorem xiPoissonScheduledPaintbox_map_infinite (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    (h₀ : xiEventIntensityMeasure Ξ Set.univ ≠ 0) (hfin : xiEventIntensityMeasure Ξ Set.univ ≠ ∞)
    {k : ℕ} (t : Fin k → ℝ≥0) (ht : Monotone t) :
    (xiPoissonScheduledPaintbox Ξ (xiPoissonObservationIntervals t ht)).map
        xiPoissonScheduleInfinite =
      (xiProcessLaw Ξ).map (fun p j => p (t j)) := by
  let r := xiPaintboxEventRate Ξ
  have hc : ((r⁻¹ : ℝ≥0) : ℝ≥0∞) * xiEventIntensityMeasure Ξ Set.univ ≤ 1 :=
    (xiPaintboxEventRate_inv_mul_intensity Ξ h₀ hfin).le
  let _ : IsProbabilityMeasure (xiGenerationColourLaw Ξ r⁻¹) :=
    xiGenerationColourLaw_isProbabilityMeasure Ξ r⁻¹ hc
  let _ : IsProbabilityMeasure (xiGenerationColourStream Ξ r⁻¹) := by
    change IsProbabilityMeasure (Measure.infinitePi (fun _ : ℕ => xiGenerationColourLaw Ξ r⁻¹))
    infer_instance
  let Δ := xiPoissonObservationIntervals t ht
  let _ : IsProbabilityMeasure (xiPoissonScheduledPaintbox Ξ Δ) := by
    unfold xiPoissonScheduledPaintbox
    infer_instance
  change (xiPoissonScheduledPaintbox Ξ Δ).map xiPoissonScheduleInfinite = _
  apply measure_eq_of_joint_prefixes
  intro n
  let f (p : Fin k → EInf) (i : Fin k) := finitePartitionOfSetoid (restrictInf n (p i))
  have hf : Measurable f := Measurable.of_eval fun i =>
    (Measurable.of_discrete (f := finitePartitionOfSetoid)).comp
      ((measurable_restrictInf n).comp (measurable_pi_apply i))
  have htmeas : Measurable (fun (p : ℝ≥0 → EInf) j => p (t j)) :=
    Measurable.of_eval fun i => measurable_pi_apply (t i)
  have he : f ∘ xiPoissonScheduleInfinite = xiPoissonSchedulePrefix n := by
    funext u i
    exact congrFun (observe_xiGenerationInfinitePath u.2) (n, clockCountThrough u.1 i)
  change ((xiPoissonScheduledPaintbox Ξ Δ).map xiPoissonScheduleInfinite).map f =
    ((xiProcessLaw Ξ).map (fun p j => p (t j))).map f
  rw [Measure.map_map hf measurable_xiPoissonScheduleInfinite, he,
    Measure.map_map hf htmeas]
  exact xiPoissonScheduledPaintbox_eq_xiProcessLaw Ξ h₀ hfin t ht n

/-- Source: schweinsberg2000, sec. 3, eq. (15)–(18), pp. 10–11. -/
def poissonCountFDD (r : ℝ≥0) {k : ℕ} (t : Fin k → ℝ≥0) (ht : Monotone t) :
    Measure (Fin k → ℕ) :=
  (Measure.infinitePi (fun i => poissonMeasure (r * xiPoissonObservationIntervals t ht i))).map
    clockCountThrough

/-- Source: schweinsberg2000, sec. 3, eq. (15)–(18), pp. 10–11. -/
@[instance_reducible]
def xiPoissonPaintboxPath (u : (ℝ≥0 → ℕ) × (ℕ → ℕ → ℕ)) (t : ℝ≥0) : EInf :=
  xiGenerationInfinitePath u.2 (u.1 t)

/-- Source: schweinsberg2000, sec. 3, eq. (15)–(18), pp. 10–11. -/
theorem measurable_xiPoissonPaintboxPath : Measurable xiPoissonPaintboxPath := by
  apply Measurable.of_eval
  intro t
  have hf : Measurable (fun u : ℕ × (ℕ → ℕ → ℕ) => xiGenerationInfinitePath u.2 u.1) := by
    apply measurable_from_prod_countable_right
    intro j
    exact (measurable_pi_apply j).comp measurable_xiGenerationInfinitePath
  let g := fun u : (ℝ≥0 → ℕ) × (ℕ → ℕ → ℕ) => (u.1 t, u.2)
  have hg : Measurable g := ((measurable_pi_apply t).comp measurable_fst).prodMk measurable_snd
  exact hf.comp (f := g) hg

/-- Source: schweinsberg2000, sec. 3, eq. (15)–(18), pp. 10–11. -/
theorem xiPoissonPaintboxPathLaw_eq (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    (h₀ : xiEventIntensityMeasure Ξ Set.univ ≠ 0) (hfin : xiEventIntensityMeasure Ξ Set.univ ≠ ∞)
    (κ : Measure (ℝ≥0 → ℕ)) [IsProbabilityMeasure κ]
    (hκ : ∀ {k : ℕ} (t : Fin k → ℝ≥0) (ht : Monotone t),
      κ.map (fun z i => z (t i)) = poissonCountFDD (xiPaintboxEventRate Ξ) t ht) :
    (κ.prod (xiGenerationColourStream Ξ (xiPaintboxEventRate Ξ)⁻¹)).map xiPoissonPaintboxPath =
      xiProcessLaw Ξ := by
  let r := xiPaintboxEventRate Ξ
  have hc : ((r⁻¹ : ℝ≥0) : ℝ≥0∞) * xiEventIntensityMeasure Ξ Set.univ ≤ 1 :=
    (xiPaintboxEventRate_inv_mul_intensity Ξ h₀ hfin).le
  let _ : IsProbabilityMeasure (xiGenerationColourLaw Ξ r⁻¹) :=
    xiGenerationColourLaw_isProbabilityMeasure Ξ r⁻¹ hc
  let μ := xiGenerationColourStream Ξ r⁻¹
  let _ : IsProbabilityMeasure μ := by
    change IsProbabilityMeasure (Measure.infinitePi (fun _ : ℕ => xiGenerationColourLaw Ξ r⁻¹))
    infer_instance
  let ζ := (κ.prod μ).map xiPoissonPaintboxPath
  have hsched {k : ℕ} (t : Fin k → ℝ≥0) (ht : Monotone t) :
      ζ.map (fun p i => p (t i)) = (xiProcessLaw Ξ).map (fun p i => p (t i)) := by
    let et (p : ℝ≥0 → ℕ) (i : Fin k) := p (t i)
    let ot (p : ℝ≥0 → EInf) (i : Fin k) := p (t i)
    let F (u : (Fin k → ℕ) × (ℕ → ℕ → ℕ)) (i : Fin k) :=
      xiGenerationInfinitePath u.2 (u.1 i)
    let ν := Measure.infinitePi (fun i => poissonMeasure (r * xiPoissonObservationIntervals t ht i))
    have het : Measurable et := Measurable.of_eval fun i => measurable_pi_apply (t i)
    have hot : Measurable ot := Measurable.of_eval fun i => measurable_pi_apply (t i)
    have hF : Measurable F := by
      apply Measurable.of_eval
      intro i
      apply measurable_from_prod_countable_right
      intro u
      exact (measurable_pi_apply (u i)).comp measurable_xiGenerationInfinitePath
    have hcount : Measurable (clockCountThrough (k := k)) := measurable_of_countable _
    change ((κ.prod μ).map xiPoissonPaintboxPath).map ot = _
    rw [Measure.map_map hot measurable_xiPoissonPaintboxPath,
      show ot ∘ xiPoissonPaintboxPath = F ∘ Prod.map et id from rfl,
      ← Measure.map_map hF (het.prodMap measurable_id),
      ← Measure.map_prod_map κ μ het measurable_id, Measure.map_id,
      show κ.map et = ν.map clockCountThrough from hκ t ht,
      ← Measure.map_id (μ := μ), Measure.map_prod_map ν μ hcount measurable_id,
      Measure.map_map hF (hcount.prodMap measurable_id)]
    exact xiPoissonScheduledPaintbox_map_infinite Ξ h₀ hfin t ht
  change ζ = xiProcessLaw Ξ
  apply (xiProcessLaw_existsUnique Ξ).unique
  · exact ⟨inferInstance, fun n => by
      let f (t : ℝ≥0) (p : ℝ≥0 → EInf) := finitePartitionOfSetoid (restrictInf n (p t))
      have hf (t : ℝ≥0) : Measurable (f t) :=
        (Measurable.of_discrete (f := finitePartitionOfSetoid)).comp
          ((measurable_restrictInf n).comp (measurable_pi_apply t))
      refine ⟨hf, fun k t ht => ?_⟩
      let fn (p : Fin k → EInf) (i : Fin k) := finitePartitionOfSetoid (restrictInf n (p i))
      have hfn : Measurable fn := Measurable.of_eval fun i =>
        (Measurable.of_discrete (f := finitePartitionOfSetoid)).comp
          ((measurable_restrictInf n).comp (measurable_pi_apply i))
      let ft (p : ℝ≥0 → EInf) (i : Fin k) := p (t i)
      have hft : Measurable ft := Measurable.of_eval (fun i => measurable_pi_apply (t i))
      change ζ.map (fn ∘ ft) = _
      rw [← Measure.map_map hfn hft, hsched t ht, Measure.map_map hfn hft]
      let e : Fin n ↪ ℕ := ⟨Fin.val, Fin.val_injective⟩
      exact (xiProcessLaw_hasFDD_sampling Ξ e).map_fdd k t ht⟩
  · exact ⟨inferInstance, fun n => xiProcessLaw_hasFDD_sampling Ξ ⟨Fin.val, Fin.val_injective⟩⟩

end Rhone.Coalescent.ExchangeablePartition
