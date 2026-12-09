/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Mathlib

/-! # Measure-valued Fleming–Viot stationary distributions with mutation and fertility selection -/

set_option maxSynthPendingDepth 3

@[expose] public section

elab "clear_aux_proof_cache" : command => do
  Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}
  let ext ← unsafe Lean.Elab.Command.liftCoreM
    (Lean.evalConst (Lean.EnvExtension (Lean.PersistentHashMap Nat Nat))
      (Lean.Name.mkNum `_private.Lean.Meta.Match.Match 0 ++ `Lean.Meta.Match.matcherExt))
  Lean.modifyEnv fun env => ext.setState env {}

elab "set_main_module " m:ident : command =>
  Lean.modifyEnv fun env => env.setMainModule m.getId

clear_aux_proof_cache
set_main_module Rhone.Probability.ContinuousPathMoments

namespace Rhone.Probability

open MeasureTheory ProbabilityTheory BoundedContinuousFunction
open scoped NNReal

noncomputable def clampUnit (y : ℝ) : ℝ := (Set.projIcc (0 : ℝ) 1 zero_le_one y : ℝ)

theorem clampUnit_mem (y : ℝ) : clampUnit y ∈ Set.Icc (0 : ℝ) 1 :=
  (Set.projIcc (0 : ℝ) 1 zero_le_one y).2

end Rhone.Probability

clear_aux_proof_cache
set_main_module Rhone.Coalescent.FlemingViot.DirichletProcessMeasure

namespace Rhone.Coalescent

open MeasureTheory ProbabilityTheory Filter Topology Set Finset
open Rhone.Probability
open scoped NNReal ENNReal BoundedContinuousFunction

section ProbabilityMeasureBorel

variable {E : Type*} [MetricSpace E] [CompactSpace E] [MeasurableSpace E] [BorelSpace E]

noncomputable def cylEval {ι : Type*} [Fintype ι] (φ : (ι → E) → ℝ)
    (μ : ProbabilityMeasure E) : ℝ :=
  ∫ x : ι → E, φ x ∂(Measure.pi fun _ : ι => (μ : Measure E))

end ProbabilityMeasureBorel

section SethuramanConstruction

variable {E : Type*} [MeasurableSpace E]

noncomputable def stickRem (v : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∏ j ∈ Finset.range k, (1 - clampUnit (v j))

noncomputable def stickWeight (v : ℕ → ℝ) (k : ℕ) : ℝ :=
  clampUnit (v k) * stickRem v k

theorem stickRem_nonneg (v : ℕ → ℝ) (k : ℕ) : 0 ≤ stickRem v k :=
  Finset.prod_nonneg fun j _ => sub_nonneg.mpr (clampUnit_mem (v j)).2

theorem stickWeight_nonneg (v : ℕ → ℝ) (k : ℕ) : 0 ≤ stickWeight v k :=
  mul_nonneg (clampUnit_mem (v k)).1 (stickRem_nonneg v k)

theorem sum_stickWeight_range (v : ℕ → ℝ) (n : ℕ) :
    (∑ k ∈ Finset.range n, stickWeight v k) = 1 - stickRem v n := by
  induction n with
  | zero => simp [stickRem]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, stickWeight]
    have hsucc : stickRem v (n + 1) = stickRem v n * (1 - clampUnit (v n)) := by
      unfold stickRem
      rw [Finset.prod_range_succ]
    rw [hsucc]
    ring

theorem summable_stickWeight (v : ℕ → ℝ) : Summable (stickWeight v) := by
  refine summable_of_sum_range_le (fun k => stickWeight_nonneg v k) (c := 1) fun n => ?_
  rw [sum_stickWeight_range]
  linarith [stickRem_nonneg v n]

theorem tsum_stickWeight_le_one (v : ℕ → ℝ) : (∑' k, stickWeight v k) ≤ 1 := by
  refine (summable_stickWeight v).tsum_le_of_sum_range_le fun n => ?_
  rw [sum_stickWeight_range]
  linarith [stickRem_nonneg v n]

noncomputable def stickBetaMeasure (θ : ℝ) : Measure (ℕ → ℝ) :=
  Measure.infinitePi (fun _ : ℕ => betaMeasure 1 θ)

noncomputable def stickAtomMeasure (ν₀ : ProbabilityMeasure E) : Measure (ℕ → E) :=
  Measure.infinitePi (fun _ : ℕ => (ν₀ : Measure E))

noncomputable def stickBaseMeasure (θ : ℝ) (ν₀ : ProbabilityMeasure E) :
    Measure ((ℕ → ℝ) × (ℕ → E)) :=
  (stickBetaMeasure θ).prod (stickAtomMeasure ν₀)

noncomputable def stickMeasure (ν₀ : ProbabilityMeasure E) (ω : (ℕ → ℝ) × (ℕ → E)) : Measure E :=
  Measure.sum (fun k => ENNReal.ofReal (stickWeight ω.1 k) • Measure.dirac (ω.2 k)) +
    ENNReal.ofReal (1 - ∑' k, stickWeight ω.1 k) • (ν₀ : Measure E)

theorem stickMeasure_isProbabilityMeasure (ν₀ : ProbabilityMeasure E) (ω : (ℕ → ℝ) × (ℕ → E)) :
    IsProbabilityMeasure (stickMeasure ν₀ ω) := by
  refine ⟨?_⟩
  unfold stickMeasure
  rw [Measure.add_apply, Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, mul_one, measure_univ]
  rw [← ENNReal.ofReal_tsum_of_nonneg (stickWeight_nonneg ω.1) (summable_stickWeight ω.1),
    ← ENNReal.ofReal_add (tsum_nonneg (stickWeight_nonneg ω.1))
      (sub_nonneg.mpr (tsum_stickWeight_le_one ω.1))]
  simp

noncomputable def stickProbMap (ν₀ : ProbabilityMeasure E) (ω : (ℕ → ℝ) × (ℕ → E)) :
    ProbabilityMeasure E :=
  ⟨stickMeasure ν₀ ω, stickMeasure_isProbabilityMeasure ν₀ ω⟩

noncomputable def dirichletProcessLaw (θ : ℝ) (ν₀ : ProbabilityMeasure E) :
    Measure (ProbabilityMeasure E) :=
  (stickBaseMeasure θ ν₀).map (stickProbMap ν₀)

end SethuramanConstruction

section FertilityTiltedDirichletLaw

variable {E : Type*} [MetricSpace E] [CompactSpace E] [MeasurableSpace E] [BorelSpace E]

noncomputable def pairEval (σ : C(E × E, ℝ)) (μ : ProbabilityMeasure E) : ℝ :=
  ∫ p : E × E, σ p ∂((μ : Measure E).prod (μ : Measure E))

noncomputable def fertilityPartitionFn (θ : ℝ) (ν₀ : ProbabilityMeasure E) (σ : C(E × E, ℝ)) : ℝ :=
  ∫ μ, Real.exp (pairEval σ μ) ∂dirichletProcessLaw θ ν₀

noncomputable def fertilityTiltedDirichletLaw (θ : ℝ) (ν₀ : ProbabilityMeasure E)
    (σ : C(E × E, ℝ)) : Measure (ProbabilityMeasure E) :=
  (ENNReal.ofReal (fertilityPartitionFn θ ν₀ σ))⁻¹ •
    (dirichletProcessLaw θ ν₀).withDensity (fun μ => ENNReal.ofReal (Real.exp (pairEval σ μ)))

end FertilityTiltedDirichletLaw

end Rhone.Coalescent

clear_aux_proof_cache
set_main_module Rhone.Coalescent.FlemingViot.MeasureValuedFVStationary

namespace Rhone.Coalescent

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal BigOperators

section FVGenerator

variable {E : Type*} [MetricSpace E] [CompactSpace E] [MeasurableSpace E] [BorelSpace E]

noncomputable def copyCoord {m : ℕ} (i j : Fin m) (φ : C(Fin m → E, ℝ)) : C(Fin m → E, ℝ) :=
  ⟨fun x => φ (Function.update x j (x i)),
    φ.continuous.comp (continuous_id.update j (continuous_apply i))⟩

noncomputable def mutCoord {m : ℕ} (ν₀ : ProbabilityMeasure E) (i : Fin m)
    (φ : C(Fin m → E, ℝ)) : C(Fin m → E, ℝ) :=
  ⟨fun x => ∫ y, φ (Function.update x i y) ∂(ν₀ : Measure E), by
    refine continuous_of_dominated (bound := fun _ : E => ‖φ‖) ?_ ?_ (integrable_const ‖φ‖) ?_
    · intro x
      exact (φ.continuous.comp
        (continuous_const.update i continuous_id)).aestronglyMeasurable
    · intro x
      exact Eventually.of_forall fun y => ContinuousMap.norm_coe_le_norm φ _
    · exact Eventually.of_forall fun y =>
        φ.continuous.comp (continuous_id.update i continuous_const)⟩

noncomputable def selAddCoord {m : ℕ} (σ : C(E × E, ℝ)) (i : Fin m)
    (φ : C(Fin m → E, ℝ)) : C(Fin (m + 1) → E, ℝ) :=
  ⟨fun x => φ (fun k => x k.castSucc) * σ (x i.castSucc, x (Fin.last m)),
    (φ.continuous.comp (continuous_pi fun k => continuous_apply k.castSucc)).mul
      (σ.continuous.comp ((continuous_apply i.castSucc).prodMk (continuous_apply (Fin.last m))))⟩

noncomputable def fvCoalGen {m : ℕ} (φ : C(Fin m → E, ℝ)) (μ : ProbabilityMeasure E) : ℝ :=
  (1 / 2 : ℝ) * ∑ j : Fin m, ∑ i ∈ Finset.univ.erase j,
    (cylEval (copyCoord i j φ) μ - cylEval φ μ)

noncomputable def fvMutGen (θ : ℝ) (ν₀ : ProbabilityMeasure E) {m : ℕ}
    (φ : C(Fin m → E, ℝ)) (μ : ProbabilityMeasure E) : ℝ :=
  (θ / 2) * ∑ j : Fin m, (cylEval (mutCoord ν₀ j φ) μ - cylEval φ μ)

noncomputable def fvNeutralGen (θ : ℝ) (ν₀ : ProbabilityMeasure E) {m : ℕ}
    (φ : C(Fin m → E, ℝ)) (μ : ProbabilityMeasure E) : ℝ :=
  fvCoalGen φ μ + fvMutGen θ ν₀ φ μ

noncomputable def fvSelGen (σ : C(E × E, ℝ)) {m : ℕ}
    (φ : C(Fin m → E, ℝ)) (μ : ProbabilityMeasure E) : ℝ :=
  ∑ j : Fin m, (cylEval (selAddCoord σ j φ) μ - cylEval φ μ * pairEval σ μ)

noncomputable def fvGenerator (θ : ℝ) (ν₀ : ProbabilityMeasure E) (σ : C(E × E, ℝ))
    {m : ℕ} (φ : C(Fin m → E, ℝ)) (μ : ProbabilityMeasure E) : ℝ :=
  fvNeutralGen θ ν₀ φ μ + fvSelGen σ φ μ

end FVGenerator

section FVMartingaleProblem

variable {E : Type*} [MetricSpace E] [CompactSpace E] [MeasurableSpace E] [BorelSpace E]

structure IsFVPathLaw (θ : ℝ) (ν₀ : ProbabilityMeasure E) (σ : C(E × E, ℝ))
    (Λ₀ : Measure (ProbabilityMeasure E))
    (P : Measure C(ℝ≥0, ProbabilityMeasure E)) : Prop where
  prob : IsProbabilityMeasure P
  init : P.map (fun w => w (0 : ℝ≥0)) = Λ₀
  martingale :
    ∀ (k : ℕ) (u : Fin k → ℝ≥0) (H : C(Fin k → ProbabilityMeasure E, ℝ))
      (s t : ℝ≥0), (∀ j, u j ≤ s) → s ≤ t →
      ∀ (m : ℕ) (φ : C(Fin m → E, ℝ)),
        (∫ w, H (fun j => w (u j)) *
            (cylEval φ (w t) - cylEval φ (w s) -
              ∫ r in (s : ℝ)..(t : ℝ), fvGenerator θ ν₀ σ φ (w r.toNNReal))
          ∂P) = 0

noncomputable def fvShiftPath (a : ℝ≥0) (w : C(ℝ≥0, ProbabilityMeasure E)) :
    C(ℝ≥0, ProbabilityMeasure E) :=
  w.comp ⟨fun u : ℝ≥0 => a + u, continuous_const.add continuous_id⟩

end FVMartingaleProblem

end Rhone.Coalescent

clear_aux_proof_cache
set_main_module Palomar.MeasureValuedFlemingViot.Challenge

namespace Rhone.Coalescent

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal BigOperators

section FVMartingaleProblem

variable {E : Type*} [MetricSpace E] [CompactSpace E] [MeasurableSpace E] [BorelSpace E]

/-- Source: ethier_kurtz1993. Model: ruggiero_walker2009_fertility, sec. 1, pp. 707–708,
eqs. (1.1)–(1.2). -/
theorem IsFVPathLaw.unique {θ : ℝ} (hθ : 0 ≤ θ) {ν₀ : ProbabilityMeasure E} {σ : C(E × E, ℝ)}
    {Λ₀ : Measure (ProbabilityMeasure E)} {P Q : Measure C(ℝ≥0, ProbabilityMeasure E)}
    (hP : IsFVPathLaw θ ν₀ σ Λ₀ P) (hQ : IsFVPathLaw θ ν₀ σ Λ₀ Q) :
    P = Q := by
  sorry

end FVMartingaleProblem

section FVMoranExistence

variable {E : Type*} [MetricSpace E] [CompactSpace E] [MeasurableSpace E] [BorelSpace E]

/-- Source: ethier_kurtz1993. Model: ruggiero_walker2009_fertility, sec. 1, pp. 707–708,
eqs. (1.1)–(1.2). -/
theorem fvPathLaw_exists_uniform {θ : ℝ} (hθ : 0 ≤ θ) (ν₀ : ProbabilityMeasure E)
    {σ : C(E × E, ℝ)} (hσ : ∀ p, 0 ≤ σ p) :
    ∃ M_tight : Set (ProbabilityMeasure C(ℝ≥0, ProbabilityMeasure E)),
      IsCompact M_tight ∧
      ∀ μ₀ : ProbabilityMeasure E,
        ∃ P : ProbabilityMeasure C(ℝ≥0, ProbabilityMeasure E),
          P ∈ M_tight ∧ IsFVPathLaw θ ν₀ σ (Measure.dirac μ₀) (P : Measure _) := by
  sorry

end FVMoranExistence

section FVStationaryDistributions

variable {E : Type*} [MetricSpace E] [CompactSpace E] [MeasurableSpace E] [BorelSpace E]

/-- Source: ruggiero_walker2009_fertility, sec. 1, p. 708, eq. (1.1);
ethier_kurtz1986, ch. 10. -/
theorem neutralFV_dirichletProcess_stationaryPathLaw {θ : ℝ} (hθ : 0 < θ)
    (ν₀ : ProbabilityMeasure E) :
    ∃ P : Measure C(ℝ≥0, ProbabilityMeasure E),
      IsFVPathLaw θ ν₀ (ContinuousMap.const (E × E) (0 : ℝ)) (dirichletProcessLaw θ ν₀) P ∧
      ∀ a : ℝ≥0, P.map (fvShiftPath a) = P := by
  sorry

/-- Source: ruggiero_walker2009_fertility, sec. 1, p. 708, eqs. (1.2)–(1.3); ethier_kurtz1994. -/
theorem selectedFV_fertilityTilted_stationaryPathLaw {θ : ℝ} (hθ : 0 < θ)
    (ν₀ : ProbabilityMeasure E) {σ : C(E × E, ℝ)} (hσ : ∀ p, 0 ≤ σ p)
    (hσsym : ∀ x y, σ (x, y) = σ (y, x)) :
    ∃ P : Measure C(ℝ≥0, ProbabilityMeasure E),
      IsFVPathLaw θ ν₀ σ (fertilityTiltedDirichletLaw θ ν₀ σ) P ∧
      ∀ a : ℝ≥0, P.map (fvShiftPath a) = P := by
  sorry

end FVStationaryDistributions

end Rhone.Coalescent
