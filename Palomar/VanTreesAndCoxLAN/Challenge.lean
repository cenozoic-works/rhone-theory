/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Mathlib

/-!
# Van Trees inequality, Cox local asymptotic normality, and exact finite Fisher information loss
-/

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
set_main_module Rhone.Probability.PoissonMoments

namespace Rhone.Probability
open MeasureTheory ProbabilityTheory
open scoped NNReal

theorem measurable_poissonMeasure :
    Measurable (poissonMeasure : ℝ≥0 → Measure ℕ) := by
  apply Measure.measurable_of_measurable_coe
  intro s hs
  simp only [poissonMeasure, Measure.sum_apply _ hs, Measure.smul_apply]
  apply Measurable.tsum
  intro k
  apply Measurable.mul_const
  fun_prop

end Rhone.Probability

clear_aux_proof_cache
set_main_module Rhone.Probability.FiniteDivergence.Basic

namespace Rhone.Probability.FiniteDivergence

open Finset

structure FiniteLaw (α : Type*) [Fintype α] where
  mass : α → ℝ
  nonneg : ∀ x, 0 ≤ mass x
  total : ∑ x, mass x = 1

end Rhone.Probability.FiniteDivergence

clear_aux_proof_cache
set_main_module Rhone.Probability.Fisher.VanTrees

namespace Rhone.Probability.Fisher

attribute [-instance] PolynormableSpace.continuousSMul

open MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

structure BayesianDensity (μ : Measure Ω) where
  density : ℝ → Ω → ℝ
  derivative : ℝ → Ω → ℝ
  nonneg : ∀ θ x, 0 ≤ density θ x
  measurable : Measurable (fun z : ℝ × Ω => density z.1 z.2)
  hasDeriv : ∀ θ x, HasDerivAt (fun t => density t x) (derivative θ x) θ
  mass_inner_integrable : ∀ x, Integrable (fun θ => density θ x)
  marginal_integrable : Integrable (fun x => ∫ θ, density θ x) μ
  normalization : (∫ x, (∫ θ, density θ x) ∂μ) = 1
  information_inner_integrable : ∀ x, Integrable (fun θ => derivative θ x ^ 2 / density θ x)
  information_integrable : Integrable (fun x => ∫ θ, derivative θ x ^ 2 / density θ x) μ

structure BayesianEstimatorRegular (M : BayesianDensity μ) (T : Ω → ℝ) : Prop where
  measurable : Measurable T
  error_integrable : ∀ x, Integrable (fun θ => (T x - θ) * M.density θ x)
  cross_integrable : ∀ x, Integrable (fun θ => (T x - θ) * M.derivative θ x)
  risk_inner_integrable : ∀ x, Integrable (fun θ => (T x - θ) ^ 2 * M.density θ x)
  risk_integrable : Integrable (fun x => ∫ θ, (T x - θ) ^ 2 * M.density θ x) μ

noncomputable def bayesRisk (M : BayesianDensity μ) (T : Ω → ℝ) : ℝ :=
  ∫ x, (∫ θ, (T x - θ) ^ 2 * M.density θ x) ∂μ

end Rhone.Probability.Fisher

clear_aux_proof_cache
set_main_module Rhone.Probability.Fisher.Cox

namespace Rhone.Probability.Fisher

open MeasureTheory ProbabilityTheory
open scoped NNReal

noncomputable def coxLogRatio (t : ℝ) (z : ℝ≥0 × ℕ) : ℝ :=
  t * (z.2 : ℝ) - (Real.exp t - 1) * (z.1 : ℝ)

noncomputable def coxScore (z : ℝ≥0 × ℕ) : ℝ := (z.2 : ℝ) - (z.1 : ℝ)

noncomputable def coxInformation (ρ : Measure ℝ≥0) : ℝ := ∫ a, (a : ℝ) ∂ρ

end Rhone.Probability.Fisher

clear_aux_proof_cache
set_main_module Rhone.Probability.Fisher.CoxLAN

namespace Rhone.Probability.Fisher

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω]

noncomputable def coxCentralSequence (Z : ℕ → Ω → ℝ≥0 × ℕ) (n : ℕ) (ω : Ω) : ℝ :=
  (Real.sqrt n)⁻¹ * ∑ k ∈ Finset.range n, coxScore (Z k ω)

noncomputable def coxLocalLogRatio (Z : ℕ → Ω → ℝ≥0 × ℕ) (n : ℕ) (h : ℝ) (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.range n, coxLogRatio (h / Real.sqrt n) (Z k ω)

structure HasScalarLAN (P : Measure Ω) [IsProbabilityMeasure P] (logRatio : ℕ → ℝ → Ω → ℝ)
    (central : ℕ → Ω → ℝ) (information : ℝ) : Prop where
  information_pos : 0 < information
  central_limit : TendstoInDistribution central atTop (id : ℝ → ℝ)
    (fun _ => P) (gaussianReal 0 information.toNNReal)
  remainder : ∀ h, TendstoInMeasure P
    (fun n ω => logRatio n h ω - h * central n ω + h ^ 2 / 2 * information)
    atTop (fun _ => 0)

end Rhone.Probability.Fisher

clear_aux_proof_cache
set_main_module Palomar.VanTreesAndCoxLAN.Solution

namespace Rhone.Palomar.VanTreesAndCoxLAN

open Asymptotics Filter Finset MeasureTheory ProbabilityTheory
open Rhone.Probability
open Rhone.Probability.FiniteDivergence (FiniteLaw)
open Rhone.Probability.Fisher
  (BayesianDensity BayesianEstimatorRegular bayesRisk
    coxLogRatio coxScore coxInformation
    coxCentralSequence coxLocalLogRatio HasScalarLAN)
open scoped BigOperators ENNReal NNReal Topology

noncomputable def scoreIntegral {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (p : ℝ → α → ℝ) (θ : ℝ) : ℝ :=
  ∫ x, (deriv (fun t => p t x) θ) ^ 2 / p θ x ∂μ

noncomputable def jointScoreInfo {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (M : BayesianDensity μ) : ℝ :=
  ∫ x, scoreIntegral volume (fun t θ => M.density (θ + t) x) 0 ∂μ

noncomputable def coxCountKernel (θ : ℝ) : Kernel ℝ≥0 ℕ :=
  { toFun := fun a => poissonMeasure (⟨Real.exp θ, (Real.exp_pos θ).le⟩ * a)
    measurable' := measurable_poissonMeasure.comp (measurable_const.mul measurable_id) }

instance coxCountKernel_isMarkovKernel (θ : ℝ) : IsMarkovKernel (coxCountKernel θ) :=
  ⟨fun a => (inferInstance : IsProbabilityMeasure
    (poissonMeasure (⟨Real.exp θ, (Real.exp_pos θ).le⟩ * a)))⟩

noncomputable def coxCountLaw (ρ : Measure ℝ≥0) (θ : ℝ) : Measure (ℝ≥0 × ℕ) :=
  ρ ⊗ₘ coxCountKernel θ

instance coxCountLaw_isProbabilityMeasure (ρ : Measure ℝ≥0) [IsProbabilityMeasure ρ]
    (θ : ℝ) : IsProbabilityMeasure (coxCountLaw ρ θ) :=
  (inferInstance : IsProbabilityMeasure (ρ ⊗ₘ coxCountKernel θ))

noncomputable def fisherInfo {α : Type*} [Fintype α] (p : ℝ → α → ℝ) (θ : ℝ) : ℝ :=
  ∑ x : α, (deriv (fun t => p t x) θ) ^ 2 / p θ x

noncomputable def scoreInfo {α : Type*} [Fintype α] (w : α → ℝ) (score : α → ℝ) : ℝ :=
  ∑ a, w a * (score a) ^ 2

noncomputable def mixMass {α β : Type*} [Fintype α] [Fintype β]
    (p : FiniteLaw α) (K : α → FiniteLaw β) (b : β) : ℝ :=
  ∑ a, p.mass a * (K a).mass b

noncomputable def chanScore {α β : Type*} [Fintype α] [Fintype β]
    (p : FiniteLaw α) (K : α → FiniteLaw β) (score : α → ℝ) (b : β) : ℝ :=
  (∑ a, p.mass a * (K a).mass b * score a) / mixMass p K b

noncomputable def jointMass {α β : Type*} [Fintype α] [Fintype β]
    (p : FiniteLaw α) (K : α → FiniteLaw β) (z : α × β) : ℝ :=
  p.mass z.1 * (K z.1).mass z.2

noncomputable def pushMass {α β : Type*} [Fintype α] [DecidableEq β]
    (T : α → β) (p : FiniteLaw α) (b : β) : ℝ :=
  ∑ a, if T a = b then p.mass a else 0

noncomputable def paramScore {α : Type*} [Fintype α]
    (p : ℝ → FiniteLaw α) (θ : ℝ) (a : α) : ℝ :=
  deriv (fun s => (p s).mass a) θ / (p θ).mass a

noncomputable def detObservedScore {α β : Type*} [Fintype α] [DecidableEq β]
    (T : α → β) (p : ℝ → FiniteLaw α) (θ : ℝ) (b : β) : ℝ :=
  (∑ a, if T a = b then (p θ).mass a * paramScore p θ a else 0) / pushMass T (p θ) b

noncomputable def condScoreLoss {α β : Type*} [Fintype α] [DecidableEq β]
    (T : α → β) (p : ℝ → FiniteLaw α) (θ : ℝ) : ℝ :=
  ∑ a, (p θ).mass a * (paramScore p θ a - detObservedScore T p θ (T a)) ^ 2

noncomputable def kernScoreLoss {α β : Type*} [Fintype α] [Fintype β]
    (p : FiniteLaw α) (K : α → FiniteLaw β) (score : α → ℝ) : ℝ :=
  ∑ z : α × β, jointMass p K z * (score z.1 - chanScore p K score z.2) ^ 2

noncomputable def slotProdMass {ι : Type*} [Fintype ι] {C : ι → Type*} [∀ i, Fintype (C i)]
    (q : ∀ i, FiniteLaw (C i)) (g : ∀ i, C i) : ℝ :=
  ∏ i, (q i).mass (g i)

noncomputable def slotTiltNorm {A : Type*} [Fintype A]
    (q : FiniteLaw A) (f : A → ℝ) : ℝ :=
  ∑ a, f a * q.mass a

noncomputable def tiltSlotMass {A : Type*} [Fintype A]
    (q : FiniteLaw A) (f : A → ℝ) (a : A) : ℝ :=
  f a * q.mass a / slotTiltNorm q f

noncomputable def prodTiltNorm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : ι → Type*} [∀ i, Fintype (C i)]
    (q : ∀ i, FiniteLaw (C i)) (f : ∀ i, C i → ℝ) : ℝ :=
  ∑ g : ∀ i, C i, (∏ i, f i (g i)) * slotProdMass q g

noncomputable def slotScoreVar {A : Type*} [Fintype A] (p : A → ℝ) (s : A → ℝ) : ℝ :=
  (∑ a, p a * (s a) ^ 2) - (∑ a, p a * s a) ^ 2

def hasQMDAt {Ω E : Type*} [MeasurableSpace Ω] [AddCommGroup E]
    [Module ℝ E] [TopologicalSpace E] (P : E → Measure Ω) (μ : Measure Ω) (x : E)
    (A : E →ₗ[ℝ] (Ω →₂[P x] ℝ)) : Prop :=
  (fun y =>
    lpNorm (fun ω => Real.sqrt ((P y).rnDeriv μ ω).toReal -
      Real.sqrt ((P x).rnDeriv μ ω).toReal -
      2⁻¹ * A (y - x) ω * Real.sqrt ((P x).rnDeriv μ ω).toReal) 2 μ)
    =o[ℝ; 𝓝[Set.univ] x] (fun y => y - x)

structure QuadraticMeanModelAt {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (μ : Measure Ω) (θ : E) where
  law : E → Measure Ω
  probability : ∀ t, IsProbabilityMeasure (law t)
  dominated : ∀ t, law t ≪ μ
  score : E →L[ℝ] (Ω →₂[law θ] ℝ)
  hasQMD : hasQMDAt law μ θ score.toLinearMap

noncomputable def qmdInformation {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure Ω} {θ : E}
    (M : QuadraticMeanModelAt μ θ) (v : E) : ℝ :=
  ‖M.score v‖ ^ 2

clear_aux_proof_cache
set_main_module Palomar.VanTreesAndCoxLAN.Challenge

/-- Source: vantrees1968_part1, ch. 2; gill_levit1995_van_trees. -/
theorem vanTrees_joint {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (M : BayesianDensity μ) (T : Ω → ℝ)
    (hT : BayesianEstimatorRegular M T) :
    1 ≤ bayesRisk M T * jointScoreInfo M := by
  sorry

theorem coxCountLaw_eq_withDensity (ρ : Measure ℝ≥0) [IsProbabilityMeasure ρ] (t : ℝ) :
    coxCountLaw ρ t = (coxCountLaw ρ 0).withDensity
      (fun z => ENNReal.ofReal (Real.exp (coxLogRatio t z))) := by
  sorry

theorem integral_coxScore (ρ : Measure ℝ≥0) [IsProbabilityMeasure ρ]
    (hρ : Integrable (fun a : ℝ≥0 => (a : ℝ)) ρ) :
    (∫ z, coxScore z ∂coxCountLaw ρ 0) = 0 := by
  sorry

theorem integral_coxScore_sq (ρ : Measure ℝ≥0) [IsProbabilityMeasure ρ]
    (hρ : Integrable (fun a : ℝ≥0 => (a : ℝ)) ρ) :
    (∫ z, coxScore z ^ 2 ∂coxCountLaw ρ 0) = coxInformation ρ := by
  sorry

theorem coxReplicateLaw_eq_withDensity (ρ : Measure ℝ≥0) [IsProbabilityMeasure ρ]
    (n : ℕ) (t : ℝ) :
    Measure.pi (fun _ : Fin n => coxCountLaw ρ t) =
      (Measure.pi (fun _ : Fin n => coxCountLaw ρ 0)).withDensity
        (fun z => ENNReal.ofReal (Real.exp (∑ k : Fin n, coxLogRatio t (z k)))) := by
  sorry

/-- Background: vandervaart1998, ch. 7; hoepfner2021_lan_notes, sec. 8. -/
theorem cox_replicates_lan {Ω : Type*} [MeasurableSpace Ω]
    (ρ : Measure ℝ≥0) [IsProbabilityMeasure ρ]
    (hρ : Integrable (fun a : ℝ≥0 => (a : ℝ)) ρ)
    (hI : 0 < coxInformation ρ) (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : ℕ → Ω → ℝ≥0 × ℕ) (hind : iIndepFun Z P)
    (hZ : ∀ k, HasLaw (Z k) (coxCountLaw ρ 0) P) :
    HasScalarLAN P (coxLocalLogRatio Z) (coxCentralSequence Z) (coxInformation ρ) := by
  sorry

/-- Background: vandervaart1998, ch. 7; hoepfner2021_lan_notes, sec. 8. -/
theorem cox_replicates_lan_sequential {Ω : Type*} [MeasurableSpace Ω]
    (ρ : Measure ℝ≥0) [IsProbabilityMeasure ρ]
    (hρ : Integrable (fun a : ℝ≥0 => (a : ℝ)) ρ)
    (hI : 0 < coxInformation ρ) (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : ℕ → Ω → ℝ≥0 × ℕ) (hind : iIndepFun Z P)
    (hZ : ∀ k, HasLaw (Z k) (coxCountLaw ρ 0) P)
    (h : ℕ → ℝ) (hbound : ∃ C : ℝ, ∀ n, |h n| ≤ C) :
    TendstoInMeasure P
      (fun n ω => coxLocalLogRatio Z n (h n) ω -
        h n * coxCentralSequence Z n ω + (h n) ^ 2 / 2 * coxInformation ρ)
      atTop (fun _ => 0) := by
  sorry

end Rhone.Palomar.VanTreesAndCoxLAN

