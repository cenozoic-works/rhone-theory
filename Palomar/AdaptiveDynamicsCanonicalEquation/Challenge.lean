/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.FiniteMeasureExt
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj
public import Mathlib.Probability.Martingale.OptionalStopping
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.Process.FiniteDimensionalLaws
public import Mathlib.Probability.Process.HittingTime
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.Topology.Instances.NNReal.Lemmas
public import Mathlib.Topology.MetricSpace.Equicontinuity
public import Mathlib.Topology.Order.ProjIcc
public import Mathlib.Topology.UniformSpace.Ascoli

/-! # Canonical equation of adaptive dynamics as a small-step trait-substitution path limit -/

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
set_main_module Rhone.MarkovChain.FinChain

namespace Rhone.MarkovChain

open Finset Matrix

structure FinChain (S : Type*) [Fintype S] where
  P : Matrix S S ℝ
  nonneg : ∀ x y, 0 ≤ P x y
  row_sum : ∀ x, ∑ y, P x y = 1

end Rhone.MarkovChain

clear_aux_proof_cache
set_main_module Rhone.MarkovChain.Process

namespace Rhone.MarkovChain

open MeasureTheory ProbabilityTheory Finset Preorder

structure DiscreteProcess (S : Type*) [MeasurableSpace S] where
  step : Kernel S S
  [isMarkov : IsMarkovKernel step]

namespace DiscreteProcess

variable {S : Type*} [MeasurableSpace S] (P : DiscreteProcess S)

instance : IsMarkovKernel P.step := P.isMarkov

noncomputable def stepSeq (m : ℕ) : Kernel ((_ : Iic m) → S) S :=
  P.step.comap (fun x => x ⟨m, mem_Iic.2 le_rfl⟩) (measurable_pi_apply _)

instance (m : ℕ) : IsMarkovKernel (P.stepSeq m) := by
  rw [stepSeq]
  infer_instance

noncomputable def traj : Kernel S (ℕ → S) :=
  (Kernel.traj (X := fun _ => S) P.stepSeq 0).comap (fun x _ => x)
    (measurable_pi_iff.2 fun _ => measurable_id)

instance : IsMarkovKernel P.traj := by
  rw [traj]
  infer_instance

noncomputable def pathLaw (x : S) : Measure (ℕ → S) := P.traj x

instance (x : S) : IsProbabilityMeasure (P.pathLaw x) := by
  rw [pathLaw]
  infer_instance

end DiscreteProcess

end Rhone.MarkovChain

clear_aux_proof_cache
set_main_module Rhone.MarkovChain.Trajectory

namespace Rhone.MarkovChain.FinChain

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

variable {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S] [DiscreteMeasurableSpace S]
  (C : FinChain S)

omit [DecidableEq S] [MeasurableSpace S] [DiscreteMeasurableSpace S] in
theorem sum_ofReal_P (x : S) : ∑ y, ENNReal.ofReal (C.P x y) = 1 := by
  rw [← ENNReal.ofReal_sum_of_nonneg fun y _ => C.nonneg x y, C.row_sum, ENNReal.ofReal_one]

noncomputable def stepPMF (x : S) : PMF S :=
  PMF.ofFintype (fun y => ENNReal.ofReal (C.P x y)) (C.sum_ofReal_P x)

noncomputable def kernel : Kernel S S where
  toFun x := (C.stepPMF x).toMeasure
  measurable' := Measurable.of_discrete

instance : IsMarkovKernel C.kernel :=
  ⟨fun x => by change IsProbabilityMeasure (C.stepPMF x).toMeasure; infer_instance⟩

noncomputable def toProcess : DiscreteProcess S := ⟨C.kernel⟩

noncomputable def pathLaw (x : S) : Measure (ℕ → S) := C.toProcess.pathLaw x

instance (x : S) : IsProbabilityMeasure (C.pathLaw x) := by
  rw [pathLaw]
  infer_instance

end Rhone.MarkovChain.FinChain

section InterpolatedPathCopy

attribute [-instance] HasSolidNorm.orderClosedTopology

clear_aux_proof_cache
set_main_module Rhone.Diffusion.InterpolatedPath

namespace Rhone.Diffusion

open scoped NNReal

noncomputable def interpolatePrefix (a : ℕ → ℝ) (n : ℕ) (s : ℝ) : ℝ :=
  a 0 + ∑ k ∈ Finset.range n, (a (k + 1) - a k) * max 0 (min 1 (s - k))

theorem continuous_interpolatePrefix (a : ℕ → ℝ) (n : ℕ) :
    Continuous (interpolatePrefix a n) := by
  unfold interpolatePrefix
  refine Continuous.const_add
    (f := fun x : ℝ => ∑ k ∈ Finset.range n, (a (k + 1) - a k) * max 0 (min 1 (x - k))) ?_ (a 0)
  refine continuous_finsetSum (Finset.range n)
    (f := fun (i : ℕ) (a_1 : ℝ) => (a (i + 1) - a i) * max 0 (min 1 (a_1 - i))) fun i a_1 => ?_
  exact Continuous.comp' (f := fun a : ℝ => max 0 (min 1 (a - i)))
    (g := fun a5 : ℝ => (a (i + 1) - a i) * a5) (continuous_const_mul (a (i + 1) - a i))
    (Continuous.max (f := fun b : ℝ => (0 : ℝ)) (g := fun b : ℝ => min 1 (b - i)) continuous_const
      (Continuous.min (f := fun b : ℝ => (1 : ℝ)) (g := fun b : ℝ => b - i) continuous_const
        (Continuous.fun_sub (f := fun i : ℝ => i) (g := fun i_1 : ℝ => (i : ℝ)) continuous_id'
          (continuous_const (y := (NatCast.natCast i : ℝ))))))

theorem interpolatePrefix_of_le (a : ℕ → ℝ) {n m : ℕ} {s : ℝ} (hs : s ≤ n) (hnm : n ≤ m) :
    interpolatePrefix a m s = interpolatePrefix a n s := by
  unfold interpolatePrefix
  congr 1
  symm
  refine Finset.sum_subset (Finset.range_mono hnm) fun k _ hk => ?_
  have hk' : (n : ℝ) ≤ k := by exact_mod_cast not_lt.1 (by simpa using hk)
  have h0 : min 1 (s - k) ≤ 0 := (min_le_right _ _).trans (by linarith)
  rw [max_eq_left h0, mul_zero]

noncomputable def interpolate (a : ℕ → ℝ) (s : ℝ) : ℝ := interpolatePrefix a ⌈s⌉₊ s

theorem interpolate_eq_interpolatePrefix (a : ℕ → ℝ) {n : ℕ} {s : ℝ} (hs : s ≤ n) :
    interpolate a s = interpolatePrefix a n s :=
  (interpolatePrefix_of_le a (Nat.le_ceil s) (Nat.ceil_le.2 hs)).symm

theorem continuous_interpolate (a : ℕ → ℝ) : Continuous (interpolate a) := by
  refine continuous_iff_continuousAt.2 fun s => ?_
  have hlt : s < ((⌈s⌉₊ + 1 : ℕ) : ℝ) := by
    push_cast
    linarith [Nat.le_ceil s]
  refine ((continuous_interpolatePrefix a (⌈s⌉₊ + 1)).continuousAt).congr ?_
  filter_upwards [Iio_mem_nhds hlt] with u hu
  exact (interpolate_eq_interpolatePrefix a (le_of_lt hu)).symm

noncomputable def rescaledPath (τ : ℝ) (a : ℕ → ℝ) : C(ℝ≥0, ℝ) where
  toFun t := interpolate a (τ * t)
  continuous_toFun := by
    have h := continuous_interpolate a
    exact Continuous.comp' (f := fun t : ℝ≥0 => τ * (t : ℝ)) (g := fun t1 : ℝ => interpolate a t1) h
      (Continuous.comp' (f := fun t : ℝ≥0 => (t : ℝ)) (g := fun t5 : ℝ => τ * t5)
        (continuous_const_mul τ) NNReal.continuous_coe)

end Rhone.Diffusion

end InterpolatedPathCopy

clear_aux_proof_cache
set_main_module Rhone.Probability.ContinuousPathMoments

namespace Rhone.Probability

open MeasureTheory ProbabilityTheory BoundedContinuousFunction
open scoped NNReal

noncomputable def clampUnit (y : ℝ) : ℝ := (Set.projIcc (0 : ℝ) 1 zero_le_one y : ℝ)

end Rhone.Probability

clear_aux_proof_cache
set_main_module Rhone.Diffusion.ChainPathLimit

namespace Rhone.Diffusion

open MeasureTheory Filter Topology Set MarkovChain Probability
open scoped NNReal BoundedContinuousFunction

variable {Sₙ : ℕ → Type*} [∀ n, Fintype (Sₙ n)] [∀ n, MeasurableSpace (Sₙ n)]
  [∀ n, DiscreteMeasurableSpace (Sₙ n)]

noncomputable def chainPathLaw {S : Type*} [Fintype S] [MeasurableSpace S]
    [DiscreteMeasurableSpace S] (C : FinChain S) (g : S → ℝ) (τ : ℝ) (x : S) :
    ProbabilityMeasure C(ℝ≥0, ℝ) :=
  ⟨(C.pathLaw x).map fun ω => rescaledPath τ fun m => g (ω m),
    by infer_instance⟩

end Rhone.Diffusion

clear_aux_proof_cache
set_main_module Rhone.Diffusion.AdaptiveDynamicsCanonicalLimit

namespace Rhone.Diffusion.AdaptiveDynamics

open MarkovChain MeasureTheory Polynomial Filter Topology Set Probability Finset
open scoped NNReal BoundedContinuousFunction

structure CanonicalData where
  supply : ℝ → ℝ
  fit : ℝ → ℝ → ℝ
  grad : ℝ → ℝ
  C : ℝ
  K : ℝ≥0
  hC : 0 ≤ C
  hsupply_nonneg : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ supply s
  hsupply_cont : Continuous supply
  hgrad_cont : Continuous grad
  hLip : LipschitzOnWith K (fun s => (1 / 2 : ℝ) * supply s * grad s) (Icc (0 : ℝ) 1)
  htaylor : ∀ s ∈ Icc (0 : ℝ) 1, ∀ d : ℝ, |fit (s + d) s - grad s * d| ≤ C * d ^ 2
  hleft : 0 ≤ grad 0
  hright : grad 1 ≤ 0

noncomputable def canonicalDrift (D : CanonicalData) (s : ℝ) : ℝ :=
  (1 / 2 : ℝ) * D.supply (clampUnit s) * D.grad (clampUnit s)

noncomputable def grid (m : ℕ) (k : Fin (m + 2)) : ℝ :=
  (k.val : ℝ) / ((m + 1 : ℕ) : ℝ)

noncomputable def supplyBound (D : CanonicalData) : ℝ :=
  |(isCompact_Icc.exists_bound_of_continuousOn
    (D.hsupply_cont.continuousOn (s := Icc (0 : ℝ) 1))).choose|

noncomputable def gradBound (D : CanonicalData) : ℝ :=
  |(isCompact_Icc.exists_bound_of_continuousOn
    (D.hgrad_cont.continuousOn (s := Icc (0 : ℝ) 1))).choose|

noncomputable def ecoRateScale (D : CanonicalData) : ℝ :=
  (supplyBound D + 1) * (gradBound D + D.C + 1) + 1

noncomputable def ecoRight (D : CanonicalData) (m : ℕ) (k : Fin (m + 2)) : ℝ :=
  if k.val < m + 1 then
    ((1 / 2 : ℝ) * D.supply (grid m k) *
      max (D.fit (grid m k + 1 / ((m + 1 : ℕ) : ℝ)) (grid m k)) 0) /
      ((1 / ((m + 1 : ℕ) : ℝ)) * ecoRateScale D)
  else 0

noncomputable def ecoLeft (D : CanonicalData) (m : ℕ) (k : Fin (m + 2)) : ℝ :=
  if 0 < k.val then
    ((1 / 2 : ℝ) * D.supply (grid m k) *
      max (D.fit (grid m k - 1 / ((m + 1 : ℕ) : ℝ)) (grid m k)) 0) /
      ((1 / ((m + 1 : ℕ) : ℝ)) * ecoRateScale D)
  else 0

noncomputable def moranFixProb (N : ℕ) (r : ℝ) : ℝ :=
  if r = 1 then 1 / (N : ℝ) else (1 - r⁻¹) / (1 - r⁻¹ ^ N)

/-- Sharp uniform Bernoulli bound comparing the exact Moran single-mutant fixation probability
`ρ_N(1 + Δ)` to the ecological invasion survival `max(Δ, 0)` uniformly for all `Δ > -1` and
`N ≥ 1`. Source: moran1958; dieckmann_law1996, sec. 3.2. -/
theorem abs_moranFixProb_sub_posPart_le {N : ℕ} (hN : 1 ≤ N) {d : ℝ} (hd : -1 < d) :
    |moranFixProb N (1 + d) - max d 0| ≤ 1 / (N : ℝ) + d ^ 2 := by
  sorry

noncomputable def moranRateScale (D : CanonicalData) : ℝ :=
  (supplyBound D + 1) * (gradBound D + D.C + (gradBound D + D.C) ^ 2 + 2) + 1

noncomputable def moranRight (D : CanonicalData) (N : ℕ → ℕ) (m : ℕ) (k : Fin (m + 2)) : ℝ :=
  if k.val < m + 1 then
    min (1 / 2 : ℝ)
      (((1 / 2 : ℝ) * D.supply (grid m k) *
        moranFixProb (N m) (max (1 / 2 : ℝ) (1 + D.fit (grid m k + 1 / ((m + 1 : ℕ) : ℝ))
          (grid m k)))) /
        ((1 / ((m + 1 : ℕ) : ℝ)) * moranRateScale D))
  else 0

noncomputable def moranLeft (D : CanonicalData) (N : ℕ → ℕ) (m : ℕ) (k : Fin (m + 2)) : ℝ :=
  if 0 < k.val then
    min (1 / 2 : ℝ)
      (((1 / 2 : ℝ) * D.supply (grid m k) *
        moranFixProb (N m) (max (1 / 2 : ℝ) (1 + D.fit (grid m k - 1 / ((m + 1 : ℕ) : ℝ))
          (grid m k)))) /
        ((1 / ((m + 1 : ℕ) : ℝ)) * moranRateScale D))
  else 0

def canonicalDataOfMutationProfile (μ σ2 nbar : ℝ → ℝ)
    (fit : ℝ → ℝ → ℝ) (grad : ℝ → ℝ) (C : ℝ) (K : ℝ≥0)
    (hC : 0 ≤ C)
    (hμ : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ μ s) (hμc : Continuous μ)
    (hσ : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ σ2 s) (hσc : Continuous σ2)
    (hn : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ nbar s) (hnc : Continuous nbar)
    (hgc : Continuous grad)
    (hLip : LipschitzOnWith K
      (fun s => (1 / 2 : ℝ) * (μ s * σ2 s * nbar s) * grad s) (Icc (0 : ℝ) 1))
    (htaylor : ∀ s ∈ Icc (0 : ℝ) 1, ∀ d : ℝ, |fit (s + d) s - grad s * d| ≤ C * d ^ 2)
    (hleft : 0 ≤ grad 0) (hright : grad 1 ≤ 0) : CanonicalData where
  supply s := μ s * σ2 s * nbar s
  fit := fit
  grad := grad
  C := C
  K := K
  hC := hC
  hsupply_nonneg s hs := mul_nonneg (mul_nonneg (hμ s hs) (hσ s hs)) (hn s hs)
  hsupply_cont := (hμc.mul hσc).mul hnc
  hgrad_cont := hgc
  hLip := hLip
  htaylor := htaylor
  hleft := hleft
  hright := hright

end Rhone.Diffusion.AdaptiveDynamics

clear_aux_proof_cache
set_main_module Palomar.AdaptiveDynamicsCanonicalEquation.Solution

namespace Rhone.Palomar.AdaptiveDynamicsCanonicalEquation

open Rhone.Diffusion Rhone.Diffusion.AdaptiveDynamics
open Rhone.MarkovChain MeasureTheory Polynomial Filter Topology Set Rhone.Probability Finset
open scoped NNReal BoundedContinuousFunction

/-- Nearest-neighbor transition probabilities on `Fin (m + 2)` with right/left jump probabilities
`pR, pL` (vanishing at the respective reflecting boundaries). -/
def nnTransition {m : ℕ} (pR pL : Fin (m + 2) → ℝ) (i j : Fin (m + 2)) : ℝ :=
  (if j = i then 1 - pR i - pL i else 0) +
  (if j.val = i.val + 1 then pR i else 0) +
  (if j.val + 1 = i.val then pL i else 0)

clear_aux_proof_cache
set_main_module Palomar.AdaptiveDynamicsCanonicalEquation.Challenge

/-- Whole-path weak convergence of any nearest-neighbor trait chain on `grid m` whose rescaled
drift converges uniformly to a Lipschitz continuous field `b₀`.
Source: ethier_kurtz1986, ch. 4; dieckmann_law1996, sec. 4.2. -/
theorem nnChain_pathLaw_tendsto_ode
    (pR pL : ∀ m, Fin (m + 2) → ℝ)
    (hpR : ∀ m i, 0 ≤ pR m i) (hpL : ∀ m i, 0 ≤ pL m i) (hsum : ∀ m i, pR m i + pL m i ≤ 1)
    (hR0 : ∀ m, pR m (Fin.last (m + 1)) = 0) (hL0 : ∀ m, pL m 0 = 0)
    (L₀ : ℝ) (hL₀ : 0 < L₀) {b₀ : ℝ → ℝ} (hb₀ : Continuous b₀)
    {K : ℝ≥0} (hLip : LipschitzOnWith K b₀ (Icc (0 : ℝ) 1))
    (err : ℕ → ℝ) (herr : Tendsto err atTop (𝓝 0))
    (hdrift : ∀ᶠ m in atTop, ∀ i : Fin (m + 2),
      |L₀ * (pR m i - pL m i) - b₀ (grid m i)| ≤ err m)
    (i₀ : ∀ m, Fin (m + 2)) {s₀ : ℝ}
    (hi₀ : Tendsto (fun m => grid m (i₀ m)) atTop (𝓝 s₀)) :
    ∃ (C : ∀ m, FinChain (Fin (m + 2))) (γ : C(ℝ≥0, ℝ)),
      (∀ m i j, (C m).P i j = nnTransition (pR m) (pL m) i j) ∧
      (∀ t : ℝ≥0, γ t ∈ Icc (0 : ℝ) 1) ∧
      (∀ t : ℝ≥0, γ t = s₀ + ∫ u in (0 : ℝ)..(t : ℝ), b₀ (γ u.toNNReal)) ∧
      (∀ η : C(ℝ≥0, ℝ),
        (∀ t : ℝ≥0, η t ∈ Icc (0 : ℝ) 1) →
        (∀ t : ℝ≥0, η t = s₀ + ∫ u in (0 : ℝ)..(t : ℝ), b₀ (η u.toNNReal)) → η = γ) ∧
      Tendsto (fun m => chainPathLaw (C m) (grid m) (L₀ * ((m + 1 : ℕ) : ℝ)) (i₀ m))
        atTop (𝓝 (⟨Measure.dirac γ, inferInstance⟩ : ProbabilityMeasure C(ℝ≥0, ℝ))) := by
  sorry

/-- Whole-path weak convergence of the Section 3 ecological trait-substitution chain to the unique
deterministic solution of Dieckmann & Law's (1996) canonical equation of adaptive dynamics.
Source: dieckmann_law1996, secs. 3.1–3.2, eq. (3.6); sec. 4.2, eq. (4.12). -/
theorem ecoChain_pathLaw_tendsto_canonicalODE (D : CanonicalData)
    (i₀ : ∀ m, Fin (m + 2)) {s₀ : ℝ}
    (hi₀ : Tendsto (fun m => grid m (i₀ m)) atTop (𝓝 s₀)) :
    ∃ (C : ∀ m, FinChain (Fin (m + 2))) (γ : C(ℝ≥0, ℝ)),
      (∀ m i j, (C m).P i j = nnTransition (ecoRight D m) (ecoLeft D m) i j) ∧
      (∀ t : ℝ≥0, γ t ∈ Icc (0 : ℝ) 1) ∧
      (∀ t : ℝ≥0, γ t = s₀ + ∫ u in (0 : ℝ)..(t : ℝ), canonicalDrift D (γ u.toNNReal)) ∧
      (∀ η : C(ℝ≥0, ℝ),
        (∀ t : ℝ≥0, η t ∈ Icc (0 : ℝ) 1) →
        (∀ t : ℝ≥0, η t = s₀ + ∫ u in (0 : ℝ)..(t : ℝ), canonicalDrift D (η u.toNNReal)) →
        η = γ) ∧
      Tendsto (fun m => chainPathLaw (C m) (grid m)
          (ecoRateScale D * ((m + 1 : ℕ) : ℝ)) (i₀ m))
        atTop (𝓝 (⟨Measure.dirac γ, inferInstance⟩ : ProbabilityMeasure C(ℝ≥0, ℝ))) := by
  sorry

/-- Whole-path weak convergence of the Moran trait-substitution chain (with population size `N m`
growing faster than the inverse step size, `(m + 1) / N m → 0`) to the unique deterministic
solution of Dieckmann & Law's (1996) canonical equation.
Source: dieckmann_law1996, sec. 4.2, eq. (4.12); moran1958. -/
theorem moranTraitChain_pathLaw_tendsto_canonicalODE (D : CanonicalData)
    (N : ℕ → ℕ) (hN : ∀ m, 1 ≤ N m)
    (hscale : Tendsto (fun m : ℕ => ((m + 1 : ℕ) : ℝ) / (N m : ℝ)) atTop (𝓝 0))
    (i₀ : ∀ m, Fin (m + 2)) {s₀ : ℝ}
    (hi₀ : Tendsto (fun m => grid m (i₀ m)) atTop (𝓝 s₀)) :
    ∃ (C : ∀ m, FinChain (Fin (m + 2))) (γ : C(ℝ≥0, ℝ)),
      (∀ m i j, (C m).P i j = nnTransition (moranRight D N m) (moranLeft D N m) i j) ∧
      (∀ t : ℝ≥0, γ t ∈ Icc (0 : ℝ) 1) ∧
      (∀ t : ℝ≥0, γ t = s₀ + ∫ u in (0 : ℝ)..(t : ℝ), canonicalDrift D (γ u.toNNReal)) ∧
      (∀ η : C(ℝ≥0, ℝ),
        (∀ t : ℝ≥0, η t ∈ Icc (0 : ℝ) 1) →
        (∀ t : ℝ≥0, η t = s₀ + ∫ u in (0 : ℝ)..(t : ℝ), canonicalDrift D (η u.toNNReal)) →
        η = γ) ∧
      Tendsto (fun m => chainPathLaw (C m) (grid m)
          (moranRateScale D * ((m + 1 : ℕ) : ℝ)) (i₀ m))
        atTop (𝓝 (⟨Measure.dirac γ, inferInstance⟩ : ProbabilityMeasure C(ℝ≥0, ℝ))) := by
  sorry

/-- Ecological canonical-equation path limit written explicitly in terms of `(μ(s), σ²(s), n̄(s))`:
`s'(t) = (1/2) μ(s) σ²(s) n̄(s) ∂₁f(s, s)`.
Source: dieckmann_law1996, secs. 3.1–3.2, 4.2, eq. (4.12). -/
theorem ecoChain_mutation_profile_canonicalODE (μ σ2 nbar : ℝ → ℝ)
    (fit : ℝ → ℝ → ℝ) (grad : ℝ → ℝ) (C : ℝ) (K : ℝ≥0)
    (hC : 0 ≤ C)
    (hμ : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ μ s) (hμc : Continuous μ)
    (hσ : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ σ2 s) (hσc : Continuous σ2)
    (hn : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ nbar s) (hnc : Continuous nbar)
    (hgc : Continuous grad)
    (hLip : LipschitzOnWith K
      (fun s => (1 / 2 : ℝ) * (μ s * σ2 s * nbar s) * grad s) (Icc (0 : ℝ) 1))
    (htaylor : ∀ s ∈ Icc (0 : ℝ) 1, ∀ d : ℝ, |fit (s + d) s - grad s * d| ≤ C * d ^ 2)
    (hleft : 0 ≤ grad 0) (hright : grad 1 ≤ 0)
    (i₀ : ∀ m, Fin (m + 2)) {s₀ : ℝ}
    (hi₀ : Tendsto (fun m => grid m (i₀ m)) atTop (𝓝 s₀)) :
    let D := canonicalDataOfMutationProfile μ σ2 nbar fit grad C K hC hμ hμc hσ hσc hn hnc
      hgc hLip htaylor hleft hright
    ∃ (M : ∀ m, FinChain (Fin (m + 2))) (γ : C(ℝ≥0, ℝ)),
      (∀ m i j, (M m).P i j = nnTransition (ecoRight D m) (ecoLeft D m) i j) ∧
      (∀ t : ℝ≥0, γ t ∈ Icc (0 : ℝ) 1) ∧
      (∀ t : ℝ≥0, γ t = s₀ + ∫ u in (0 : ℝ)..(t : ℝ),
        (1 / 2 : ℝ) * (μ (γ u.toNNReal) * σ2 (γ u.toNNReal) * nbar (γ u.toNNReal)) *
          grad (γ u.toNNReal)) ∧
      Tendsto (fun m => chainPathLaw (M m) (grid m)
          (ecoRateScale D * ((m + 1 : ℕ) : ℝ)) (i₀ m))
        atTop (𝓝 (⟨Measure.dirac γ, inferInstance⟩ : ProbabilityMeasure C(ℝ≥0, ℝ))) := by
  sorry

/-- Moran canonical-equation path limit written explicitly in terms of `(μ(s), σ²(s), n̄(s))` with
`(m + 1) / N_m → 0`: `s'(t) = (1/2) μ(s) σ²(s) n̄(s) ∂₁f(s, s)`.
Source: dieckmann_law1996, sec. 4.2, eq. (4.12); moran1958. -/
theorem moranTraitChain_mutation_profile_canonicalODE (μ σ2 nbar : ℝ → ℝ)
    (fit : ℝ → ℝ → ℝ) (grad : ℝ → ℝ) (C : ℝ) (K : ℝ≥0)
    (hC : 0 ≤ C)
    (hμ : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ μ s) (hμc : Continuous μ)
    (hσ : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ σ2 s) (hσc : Continuous σ2)
    (hn : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ nbar s) (hnc : Continuous nbar)
    (hgc : Continuous grad)
    (hLip : LipschitzOnWith K
      (fun s => (1 / 2 : ℝ) * (μ s * σ2 s * nbar s) * grad s) (Icc (0 : ℝ) 1))
    (htaylor : ∀ s ∈ Icc (0 : ℝ) 1, ∀ d : ℝ, |fit (s + d) s - grad s * d| ≤ C * d ^ 2)
    (hleft : 0 ≤ grad 0) (hright : grad 1 ≤ 0)
    (N : ℕ → ℕ) (hN : ∀ m, 1 ≤ N m)
    (hscale : Tendsto (fun m : ℕ => ((m + 1 : ℕ) : ℝ) / (N m : ℝ)) atTop (𝓝 0))
    (i₀ : ∀ m, Fin (m + 2)) {s₀ : ℝ}
    (hi₀ : Tendsto (fun m => grid m (i₀ m)) atTop (𝓝 s₀)) :
    let D := canonicalDataOfMutationProfile μ σ2 nbar fit grad C K hC hμ hμc hσ hσc hn hnc
      hgc hLip htaylor hleft hright
    ∃ (M : ∀ m, FinChain (Fin (m + 2))) (γ : C(ℝ≥0, ℝ)),
      (∀ m i j, (M m).P i j = nnTransition (moranRight D N m) (moranLeft D N m) i j) ∧
      (∀ t : ℝ≥0, γ t ∈ Icc (0 : ℝ) 1) ∧
      (∀ t : ℝ≥0, γ t = s₀ + ∫ u in (0 : ℝ)..(t : ℝ),
        (1 / 2 : ℝ) * (μ (γ u.toNNReal) * σ2 (γ u.toNNReal) * nbar (γ u.toNNReal)) *
          grad (γ u.toNNReal)) ∧
      Tendsto (fun m => chainPathLaw (M m) (grid m)
          (moranRateScale D * ((m + 1 : ℕ) : ℝ)) (i₀ m))
        atTop (𝓝 (⟨Measure.dirac γ, inferInstance⟩ : ProbabilityMeasure C(ℝ≥0, ℝ))) := by
  sorry

end Rhone.Palomar.AdaptiveDynamicsCanonicalEquation
