module

public import Rhone.Probability.Fisher.VanTrees
public import Rhone.Probability.Fisher.Cox
public import Rhone.Probability.Fisher.CoxReplicates
public import Rhone.Probability.Fisher.CoxLAN
public import Rhone.Probability.Fisher.CoxLANSequential
public import Rhone.Probability.Fisher.DeterministicGap
public import Rhone.Probability.Fisher.KernelGap
public import Rhone.Probability.Fisher.DataProcessing
public import Rhone.Probability.Fisher.ChainRule
public import Rhone.Probability.Fisher.Poisson
public import Rhone.Probability.Fisher.ProductTilt
public import Rhone.Probability.Fisher.QuadraticMean

set_option maxSynthPendingDepth 3

@[expose] public section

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

section Bridge

private lemma detObservedScore_eq_observedScore {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq β] (T : α → β) (p : ℝ → FiniteLaw α) (θ : ℝ) (b : β) :
    detObservedScore T p θ b =
      Rhone.Probability.Fisher.DeterministicGap.observedScore T p θ b := by
  simp only [detObservedScore, Rhone.Probability.Fisher.DeterministicGap.observedScore,
    Rhone.Probability.Fisher.channelScore, Rhone.Probability.FiniteDivergence.mixture,
    pushMass, paramScore, Rhone.Probability.Fisher.DeterministicGap.parameterScore,
    mul_ite, mul_one, mul_zero, ite_mul, zero_mul]

private lemma condScoreLoss_eq_conditionalScoreLoss {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq β] (T : α → β) (p : ℝ → FiniteLaw α) (θ : ℝ) :
    condScoreLoss T p θ =
      Rhone.Probability.Fisher.DeterministicGap.conditionalScoreLoss T p θ := by
  simp only [condScoreLoss,
    Rhone.Probability.Fisher.DeterministicGap.conditionalScoreLoss,
    detObservedScore_eq_observedScore, paramScore,
    Rhone.Probability.Fisher.DeterministicGap.parameterScore]

private lemma mixMass_eq_pushK_mass {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (p : FiniteLaw α) (K : α → FiniteLaw β) (b : β) :
    mixMass p K b = (Rhone.Probability.FiniteDivergence.pushK p K).mass b :=
  (Rhone.Probability.FiniteDivergence.pushK_mass p K b).symm

/-- Source: gill_levit1995_van_trees, sec. 2 eq. (3). -/
theorem vanTrees_joint {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (M : BayesianDensity μ) (T : Ω → ℝ)
    (hT : BayesianEstimatorRegular M T) :
    1 ≤ bayesRisk M T * jointScoreInfo M :=
  Rhone.Probability.Fisher.vanTrees_joint M T hT

theorem coxCountLaw_eq_withDensity (ρ : Measure ℝ≥0) [IsProbabilityMeasure ρ] (t : ℝ) :
    coxCountLaw ρ t = (coxCountLaw ρ 0).withDensity
      (fun z => ENNReal.ofReal (Real.exp (coxLogRatio t z))) :=
  Rhone.Probability.Fisher.coxCountLaw_eq_withDensity ρ t

theorem integral_coxScore (ρ : Measure ℝ≥0) [IsProbabilityMeasure ρ]
    (hρ : Integrable (fun a : ℝ≥0 => (a : ℝ)) ρ) :
    (∫ z, coxScore z ∂coxCountLaw ρ 0) = 0 :=
  Rhone.Probability.Fisher.integral_coxScore ρ hρ

theorem integral_coxScore_sq (ρ : Measure ℝ≥0) [IsProbabilityMeasure ρ]
    (hρ : Integrable (fun a : ℝ≥0 => (a : ℝ)) ρ) :
    (∫ z, coxScore z ^ 2 ∂coxCountLaw ρ 0) = coxInformation ρ :=
  Rhone.Probability.Fisher.integral_coxScore_sq ρ hρ

theorem coxReplicateLaw_eq_withDensity (ρ : Measure ℝ≥0) [IsProbabilityMeasure ρ]
    (n : ℕ) (t : ℝ) :
    Measure.pi (fun _ : Fin n => coxCountLaw ρ t) =
      (Measure.pi (fun _ : Fin n => coxCountLaw ρ 0)).withDensity
        (fun z => ENNReal.ofReal (Real.exp (∑ k : Fin n, coxLogRatio t (z k)))) :=
  Rhone.Probability.Fisher.coxReplicateLaw_eq_withDensity ρ n t

/-- Source: hoepfner2021_lan_notes, sec. 8. -/
theorem cox_replicates_lan {Ω : Type*} [MeasurableSpace Ω]
    (ρ : Measure ℝ≥0) [IsProbabilityMeasure ρ]
    (hρ : Integrable (fun a : ℝ≥0 => (a : ℝ)) ρ)
    (hI : 0 < coxInformation ρ) (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : ℕ → Ω → ℝ≥0 × ℕ) (hind : iIndepFun Z P)
    (hZ : ∀ k, HasLaw (Z k) (coxCountLaw ρ 0) P) :
    HasScalarLAN P (coxLocalLogRatio Z) (coxCentralSequence Z) (coxInformation ρ) :=
  Rhone.Probability.Fisher.cox_replicates_lan ρ hρ hI P Z hind hZ

/-- Source: hoepfner2021_lan_notes, sec. 8. -/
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
      atTop (fun _ => 0) :=
  Rhone.Probability.Fisher.cox_replicates_lan_sequential ρ hρ hI P Z hind hZ h hbound

end Bridge

end Rhone.Palomar.VanTreesAndCoxLAN
