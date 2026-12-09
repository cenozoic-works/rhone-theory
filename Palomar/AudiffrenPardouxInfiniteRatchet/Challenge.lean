/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Mathlib

/-! # Infinite-simplex Audiffren–Pardoux Muller's ratchet diffusion and Theorem 2 clicking -/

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
set_main_module Rhone.Diffusion.MullerRatchet.AudiffrenPardouxInfiniteSimplex

namespace Rhone.Diffusion

open MeasureTheory MvPolynomial Finset Filter Topology Set
open scoped NNReal ENNReal BoundedContinuousFunction Polynomial

section InfiniteSimplexAndMoments

def infiniteSimplex : Set (ℕ → ℝ) :=
  {x | (∀ k : ℕ, 0 ≤ x k) ∧ HasSum x 1}

noncomputable def meanLoad (x : ℕ → ℝ) : ℝ :=
  ∑' k : ℕ, (k : ℝ) * x k

noncomputable def secondLoad (x : ℕ → ℝ) : ℝ :=
  ∑' k : ℕ, (k : ℝ) ^ 2 * x k

def FiniteSecondLoad (x : ℕ → ℝ) : Prop :=
  Summable fun k : ℕ => (k : ℝ) ^ 2 * x k

end InfiniteSimplexAndMoments

section CylinderGeneratorAndIdentities

noncomputable def apInfDrift (α lam : ℝ) (x : ℕ → ℝ) (k : ℕ) : ℝ :=
  α * (meanLoad x - (k : ℝ)) * x k + lam * ((if k = 0 then 0 else x (k - 1)) - x k)

def projFin (K : ℕ) (x : ℕ → ℝ) : Fin (K + 1) → ℝ :=
  fun k => x k.val

noncomputable def apInfGenerator (α lam : ℝ) {K : ℕ} (f : MvPolynomial (Fin (K + 1)) ℝ)
    (x : ℕ → ℝ) : ℝ :=
  (∑ g : Fin (K + 1), ∑ h : Fin (K + 1),
      x g.val * ((if g = h then (1 : ℝ) else 0) - x h.val) *
        MvPolynomial.eval (projFin K x) (pderiv g (pderiv h f))) +
    ∑ g : Fin (K + 1),
      apInfDrift α lam x g.val * MvPolynomial.eval (projFin K x) (pderiv g f)

structure IsAPInfiniteSimplexLaw (α lam : ℝ) (x0 : ℕ → ℝ)
    (P : Measure C(ℝ≥0, ℕ → ℝ)) : Prop where
  isProbabilityMeasure : IsProbabilityMeasure P
  start_ae : ∀ᵐ w ∂P, w 0 = x0
  mem_ae : ∀ᵐ w ∂P, ∀ t : ℝ≥0, w t ∈ infiniteSimplex
  meanLoad_ennreal_bound : ∀ t : ℝ≥0,
    ∫⁻ w, (∑' k : ℕ, ENNReal.ofReal ((k : ℝ) * w t k)) ∂P ≤
      ENNReal.ofReal (meanLoad x0 + lam * (t : ℝ))
  secondLoad_ennreal_bound : ∀ t : ℝ≥0,
    ∫⁻ w, (∑' k : ℕ, ENNReal.ofReal ((k : ℝ) ^ 2 * w t k)) ∂P ≤
      ENNReal.ofReal (secondLoad x0 + (2 * lam * meanLoad x0 + lam) * (t : ℝ) +
        lam ^ 2 * (t : ℝ) ^ 2)
  martingale :
    ∀ (K : ℕ) (f : MvPolynomial (Fin (K + 1)) ℝ) (s t : ℝ≥0), s ≤ t →
    ∀ (m : ℕ) (r : Fin m → ℝ≥0), (∀ j, r j ≤ s) →
    ∀ h : (Fin m → ℕ → ℝ) →ᵇ ℝ,
      (∫ w, (MvPolynomial.eval (projFin K (w t)) f -
          MvPolynomial.eval (projFin K (w s)) f -
          ∫ u in (s : ℝ)..t, apInfGenerator α lam f (w u.toNNReal)) *
        h (fun j => w (r j)) ∂P) = 0

end CylinderGeneratorAndIdentities

section InfiniteSimplexTheorem2

noncomputable def apInfClickTime (w : C(ℝ≥0, ℕ → ℝ)) : ℝ≥0∞ :=
  sInf ((fun t : ℝ≥0 => (t : ℝ≥0∞)) '' {t : ℝ≥0 | w t 0 = 0})

structure IsAPMarkovFamily (α lam : ℝ)
    (P : (ℕ → ℝ) → Measure C(ℝ≥0, ℕ → ℝ)) : Prop where
  law : ∀ x ∈ infiniteSimplex, FiniteSecondLoad x → IsAPInfiniteSimplexLaw α lam x (P x)
  markov_click : ∀ x ∈ infiniteSimplex, FiniteSecondLoad x →
    ∀ T S : ℝ≥0,
      P x {w | (((T + S : ℝ≥0) : ℝ≥0∞) < apInfClickTime w)} =
        ∫⁻ w in {w | ((T : ℝ≥0∞) < apInfClickTime w)},
          P (w T) {w' | ((S : ℝ≥0∞) < apInfClickTime w')} ∂(P x)

end InfiniteSimplexTheorem2

end Rhone.Diffusion

clear_aux_proof_cache
set_main_module Palomar.AudiffrenPardouxInfiniteRatchet.Challenge

namespace Rhone.Diffusion

open MeasureTheory Filter Topology Set Finset MvPolynomial
open scoped NNReal ENNReal BoundedContinuousFunction Polynomial

/-- Source: audiffren_pardoux2013, eq. (1.1), Theorem 3 (existence part), Proposition 2.2 (existence part). -/
theorem apInfiniteSimplexLaw_exists {α lam : ℝ} (hα : 0 ≤ α) (hlam : 0 ≤ lam)
    {x0 : ℕ → ℝ} (hx0 : x0 ∈ infiniteSimplex) (h2 : FiniteSecondLoad x0) :
    ∃ P : Measure C(ℝ≥0, ℕ → ℝ), IsAPInfiniteSimplexLaw α lam x0 P := by
  sorry

end Rhone.Diffusion

namespace Rhone.Diffusion.AudiffrenPardouxInfiniteLaw

open Rhone.Diffusion
open MeasureTheory ProbabilityTheory MvPolynomial Finset Filter Topology Set
open scoped NNReal ENNReal BoundedContinuousFunction

theorem apNeutral_unique_of_init {lam : ℝ} {P Q : Measure C(ℝ≥0, ℕ → ℝ)}
    (hPProb : IsProbabilityMeasure P)
    (hPMem : ∀ᵐ w ∂P, ∀ t : ℝ≥0, w t ∈ infiniteSimplex)
    (hPMart :
      ∀ (K : ℕ) (f : MvPolynomial (Fin (K + 1)) ℝ) (s t : ℝ≥0), s ≤ t →
      ∀ (m : ℕ) (r : Fin m → ℝ≥0), (∀ j, r j ≤ s) →
      ∀ h : (Fin m → ℕ → ℝ) →ᵇ ℝ,
        (∫ w, (MvPolynomial.eval (projFin K (w t)) f -
            MvPolynomial.eval (projFin K (w s)) f -
            ∫ u in (s : ℝ)..t, apInfGenerator 0 lam f (w u.toNNReal)) *
          h (fun j => w (r j)) ∂P) = 0)
    (hQProb : IsProbabilityMeasure Q)
    (hQMem : ∀ᵐ w ∂Q, ∀ t : ℝ≥0, w t ∈ infiniteSimplex)
    (hQMart :
      ∀ (K : ℕ) (f : MvPolynomial (Fin (K + 1)) ℝ) (s t : ℝ≥0), s ≤ t →
      ∀ (m : ℕ) (r : Fin m → ℝ≥0), (∀ j, r j ≤ s) →
      ∀ h : (Fin m → ℕ → ℝ) →ᵇ ℝ,
        (∫ w, (MvPolynomial.eval (projFin K (w t)) f -
            MvPolynomial.eval (projFin K (w s)) f -
            ∫ u in (s : ℝ)..t, apInfGenerator 0 lam f (w u.toNNReal)) *
          h (fun j => w (r j)) ∂Q) = 0)
    (hInit : P.map (fun w : C(ℝ≥0, ℕ → ℝ) => w 0) = Q.map (fun w : C(ℝ≥0, ℕ → ℝ) => w 0)) :
    P = Q := by
  sorry

end Rhone.Diffusion.AudiffrenPardouxInfiniteLaw

namespace Rhone.Palomar.AudiffrenPardouxInfiniteRatchet

open MeasureTheory Rhone.Diffusion
open scoped NNReal ENNReal

/-- Source: audiffren_pardoux2013, Theorems 1 and 2, pp. 2–3 (arXiv:1303.2037v1). -/
theorem exists_apInfiniteSimplex_theorem1_and_theorem2 {α lam : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) :
    ∃ P : (ℕ → ℝ) → Measure C(ℝ≥0, ℕ → ℝ), ∃ T : ℝ≥0, ∃ p : ℝ,
      0 < T ∧ 0 < p ∧ p < 1 ∧
      IsAPMarkovFamily α lam P ∧
      ∀ x0 ∈ infiniteSimplex, FiniteSecondLoad x0 →
        IsAPInfiniteSimplexLaw α lam x0 (P x0) ∧
        (∀ n : ℕ,
          P x0 {w | ((((n : ℝ≥0) * T : ℝ≥0) : ℝ≥0∞) < apInfClickTime w)} ≤
            ENNReal.ofReal ((1 - p) ^ n)) ∧
        (∀ᵐ w ∂P x0, apInfClickTime w < ⊤) ∧
        (∀ᵐ w ∂P x0, ∃ τ : ℝ≥0, ∀ t : ℝ≥0, τ ≤ t → w t 0 = 0) ∧
        (∀ η : ℝ, 0 < η → η < -Real.log (1 - p) / (T : ℝ) →
          ∫⁻ w, ENNReal.ofReal (Real.exp (η * (apInfClickTime w).toReal)) ∂P x0 ≤
            ENNReal.ofReal (Real.exp (η * (T : ℝ)) /
              (1 - Real.exp (η * (T : ℝ)) * (1 - p)))) := by
  sorry

end Rhone.Palomar.AudiffrenPardouxInfiniteRatchet
