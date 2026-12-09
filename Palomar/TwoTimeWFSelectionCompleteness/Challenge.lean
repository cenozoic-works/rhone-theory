/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Mathlib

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

namespace Rhone.Combinatorics
end Rhone.Combinatorics

namespace Rhone.Probability
end Rhone.Probability

namespace Rhone.Probability.Fisher
end Rhone.Probability.Fisher

clear_aux_proof_cache
set_main_module Rhone.Statistics.SelectionInference.TwoTimeTests

noncomputable section
namespace Rhone.Statistics.SelectionInference.TwoTimeTests
open Finset

def binomProb (n i : ℕ) (p : ℝ) : ℝ :=
  (Nat.choose n i : ℝ) * p ^ i * (1 - p) ^ (n - i)

def twoTimeSpectrum {ι : Type*} [Fintype ι] (n1 n2 : ℕ)
    (w x y : ι → ℝ) (i j : ℕ) : ℝ :=
  ∑ k, w k * binomProb n1 i (x k) * binomProb n2 j (y k)

def twoTimeTest (n1 n2 : ℕ) (S : ℕ → ℕ → ℝ) (i : ℕ) : ℝ :=
  (i : ℝ) * (∑ j : Fin (n2 + 1), (1 - (j : ℝ) / (n2 : ℝ)) * S i j) -
  ((n1 + 1 - i : ℕ) : ℝ) * (∑ j : Fin (n2 + 1), ((j : ℝ) / (n2 : ℝ)) * S (i - 1) j)

def flipSpectrum (n1 n2 : ℕ) (S : ℕ → ℕ → ℝ) (i j : ℕ) : ℝ :=
  S (n1 - i) (n2 - j)

def mispolarizedSpectrum (n1 n2 : ℕ) (ε : ℝ) (S : ℕ → ℕ → ℝ) (i j : ℕ) : ℝ :=
  (1 - ε) * S i j + ε * flipSpectrum n1 n2 S i j

def twoTimeSpectrumWithNew {ι ι' : Type*} [Fintype ι] [Fintype ι'] (n1 n2 : ℕ)
    (w x y : ι → ℝ) (wNew yNew : ι' → ℝ) (i j : ℕ) : ℝ :=
  twoTimeSpectrum n1 n2 w x y i j +
  if i = 0 then ∑ m, wNew m * binomProb n2 j (yNew m) else 0

end Rhone.Statistics.SelectionInference.TwoTimeTests

clear_aux_proof_cache
set_main_module Rhone.Statistics.DependenceBudget.Transfer

open scoped BigOperators
namespace Rhone.Statistics.DependenceBudget

structure Law (X : Type*) [Fintype X] where
  mass : X → ℝ
  nonneg : ∀ x, 0 ≤ mass x
  total : ∑ x, mass x = 1

end Rhone.Statistics.DependenceBudget

clear_aux_proof_cache
set_main_module Rhone.MarkovChain.WrightFisher

namespace Rhone.MarkovChain
open Finset

def binomRow (n : ℕ) (p : ℝ) (j : ℕ) : ℝ := (n.choose j : ℝ) * p ^ j * (1 - p) ^ (n - j)

end Rhone.MarkovChain

clear_aux_proof_cache
set_main_module Rhone.MarkovChain.WrightFisher.Information

namespace Rhone.MarkovChain
open Rhone.Probability.Fisher Finset

noncomputable def wfSelectionNormalizer (s x : ℝ) : ℝ := 1 - x + Real.exp s * x

noncomputable def wfSelectedFrequency (s x : ℝ) : ℝ :=
  Real.exp s * x / wfSelectionNormalizer s x

end Rhone.MarkovChain

clear_aux_proof_cache
set_main_module Rhone.Statistics.SelectionInference.TwoTimeWrightFisher

noncomputable section
namespace Rhone.Statistics.SelectionInference.TwoTimeWrightFisher
open Finset
open Rhone.Statistics.SelectionInference.TwoTimeTests
open Rhone.Statistics.DependenceBudget
open Rhone.MarkovChain

def wfMultiStep : {K : ℕ} → (N : Fin (K + 1) → ℕ) → ℝ →
    Fin (N 0 + 1) → Fin (N (Fin.last K) + 1) → ℝ
  | 0, _, _, i, j => if i = j then 1 else 0
  | K + 1, N, s, i, j =>
      ∑ m : Fin (N (0 : Fin (K + 1)).succ + 1),
        binomRow (N (0 : Fin (K + 1)).succ)
          (wfSelectedFrequency s ((i : ℝ) / (N 0 : ℝ))) m *
        wfMultiStep (fun t : Fin (K + 1) => N t.succ) s m j

def wfJointWeight {K : ℕ} (N : Fin (K + 1) → ℕ) (s : ℝ)
    (μ0 : Law (Fin (N 0 + 1))) (p : Fin (N 0 + 1) × Fin (N (Fin.last K) + 1)) : ℝ :=
  μ0.mass p.1 * wfMultiStep N s p.1 p.2

def wfFreq0 {K : ℕ} (N : Fin (K + 1) → ℕ)
    (p : Fin (N 0 + 1) × Fin (N (Fin.last K) + 1)) : ℝ :=
  (p.1 : ℝ) / (N 0 : ℝ)

def wfFreqK {K : ℕ} (N : Fin (K + 1) → ℕ)
    (p : Fin (N 0 + 1) × Fin (N (Fin.last K) + 1)) : ℝ :=
  (p.2 : ℝ) / (N (Fin.last K) : ℝ)

def wfTwoTimeSpectrum {K : ℕ} (N : Fin (K + 1) → ℕ) (s : ℝ)
    (μ0 : Law (Fin (N 0 + 1))) (n1 n2 : ℕ) (i j : ℕ) : ℝ :=
  twoTimeSpectrum n1 n2 (wfJointWeight N s μ0) (wfFreq0 N) (wfFreqK N) i j

def neutralMartSpec (n1 n2 : ℕ) (x r yNew cNew : ℝ) (i j : ℕ) : ℝ :=
  twoTimeSpectrum n1 n2
    (fun b : Bool => if b then x / r else 1 - x / r)
    (fun _ => x)
    (fun b : Bool => if b then r else 0) i j +
  if i = 0 then cNew * binomProb n2 j yNew else 0

def foldedTest4 (n2 : ℕ) (S : ℕ → ℕ → ℝ) : ℝ :=
  twoTimeTest 4 n2 S 2 - twoTimeTest 4 n2 S 3

def inbredDiploidProb (F : ℝ) (i : ℕ) (p : ℝ) : ℝ :=
  (1 - F) * binomProb 2 i p +
  F * (if i = 0 then 1 - p else if i = 2 then p else 0)

def inbredTwoTimeSpectrum {ι : Type*} [Fintype ι] (n2 : ℕ) (F : ℝ)
    (w x y : ι → ℝ) (i j : ℕ) : ℝ :=
  ∑ k, w k * inbredDiploidProb F i (x k) * binomProb n2 j (y k)

end Rhone.Statistics.SelectionInference.TwoTimeWrightFisher

clear_aux_proof_cache
set_main_module Palomar.TwoTimeWFSelectionCompleteness.Challenge

section TwoTimeTestsSection
noncomputable section

namespace Rhone.Statistics.SelectionInference.TwoTimeTests

open Finset

/-- Interior two-time tests (`2 ≤ i ≤ n1 - 1`) remain identically zero under arbitrary
ancestral-state mispolarization `ε` and new-mutation influx whenever the underlying neutral
process satisfies the martingale condition. -/
theorem twoTime_mispolarization_robust_interior {ι ι' : Type*} [Fintype ι] [Fintype ι']
    {n1 n2 i : ℕ} (hi2 : 2 ≤ i) (hi_top : i ≤ n1 - 1) (hn2 : 1 ≤ n2) (ε : ℝ)
    (w x y : ι → ℝ) (wNew yNew : ι' → ℝ)
    (hmart : ∀ a : ℝ,
      ∑ k ∈ univ.filter (fun k => x k = a), w k * y k =
      (∑ k ∈ univ.filter (fun k => x k = a), w k) * a) :
    twoTimeTest n1 n2
      (mispolarizedSpectrum n1 n2 ε (twoTimeSpectrumWithNew n1 n2 w x y wNew yNew)) i = 0 := by
  sorry

/-- At the top bin `i = n1`, ancestral-state mispolarization `ε > 0` combined with positive
new-mutation flux induces an exact strictly positive bias `ε * n1 * ∑ m, wNew m * yNew m`. -/
theorem twoTime_mispolarization_bias_top {ι ι' : Type*} [Fintype ι] [Fintype ι']
    {n1 n2 : ℕ} (hn1 : 2 ≤ n1) (hn2 : 1 ≤ n2) {ε : ℝ} (hε : 0 < ε)
    (w x y : ι → ℝ) (wNew yNew : ι' → ℝ)
    (hmart : ∀ a : ℝ,
      ∑ k ∈ univ.filter (fun k => x k = a), w k * y k =
      (∑ k ∈ univ.filter (fun k => x k = a), w k) * a)
    (hflux : 0 < ∑ m, wNew m * yNew m) :
    twoTimeTest n1 n2
      (mispolarizedSpectrum n1 n2 ε (twoTimeSpectrumWithNew n1 n2 w x y wNew yNew)) n1 =
      ε * (n1 : ℝ) * (∑ m, wNew m * yNew m) ∧
    0 < twoTimeTest n1 n2
      (mispolarizedSpectrum n1 n2 ε (twoTimeSpectrumWithNew n1 n2 w x y wNew yNew)) n1 := by
  sorry

end Rhone.Statistics.SelectionInference.TwoTimeTests

end
end TwoTimeTestsSection

section TwoTimeWFProcessSection
noncomputable section

namespace Rhone.Statistics.SelectionInference.TwoTimeWrightFisher

open Finset
open Rhone.Statistics.SelectionInference.TwoTimeTests
open Rhone.Statistics.DependenceBudget
open Rhone.MarkovChain

/-- Exact vanishing of every two-time test (`2 ≤ i ≤ n1`) under arbitrary neutral
variable-population-size Wright–Fisher evolution.
Background: wright1931; jewett_steinruecken_song2016. -/
theorem wf_twoTimeTest_zero_neutral {K : ℕ} (N : Fin (K + 1) → ℕ) (hN : ∀ t, 0 < N t)
    (μ0 : Law (Fin (N 0 + 1))) {n1 n2 i : ℕ} (hi2 : 2 ≤ i) (hin : i ≤ n1) (hn2 : 1 ≤ n2) :
    twoTimeTest n1 n2 (wfTwoTimeSpectrum N 0 μ0 n1 n2) i = 0 := by
  sorry

/-- Strict negativity of every two-time test (`2 ≤ i ≤ n1`) under positive selection (`s > 0`,
`K ≥ 1`) for any positive census trajectory `N` and initial law `μ0` that charges an interior
count.
Background: wright1931; jewett_steinruecken_song2016. -/
theorem wf_twoTimeTest_neg_selected {K : ℕ} (N : Fin (K + 1) → ℕ) (hN : ∀ t, 0 < N t)
    (hK : 1 ≤ K) {s : ℝ} (hs : 0 < s) (μ0 : Law (Fin (N 0 + 1)))
    (hsupp : ∃ k0 : Fin (N 0 + 1), 0 < μ0.mass k0 ∧ 0 < (k0 : ℕ) ∧ (k0 : ℕ) < N 0)
    {n1 n2 i : ℕ} (hi2 : 2 ≤ i) (hin : i ≤ n1) (hn2 : 1 ≤ n2) :
    twoTimeTest n1 n2 (wfTwoTimeSpectrum N s μ0 n1 n2) i < 0 := by
  sorry

/-- Strict positivity of every two-time test (`2 ≤ i ≤ n1`) under purifying selection (`s < 0`,
`K ≥ 1`) for any positive census trajectory `N` and initial law `μ0` that charges an interior
count.
Background: wright1931; jewett_steinruecken_song2016. -/
theorem wf_twoTimeTest_pos_neg_selected {K : ℕ} (N : Fin (K + 1) → ℕ) (hN : ∀ t, 0 < N t)
    (hK : 1 ≤ K) {s : ℝ} (hs : s < 0) (μ0 : Law (Fin (N 0 + 1)))
    (hsupp : ∃ k0 : Fin (N 0 + 1), 0 < μ0.mass k0 ∧ 0 < (k0 : ℕ) ∧ (k0 : ℕ) < N 0)
    {n1 n2 i : ℕ} (hi2 : 2 ≤ i) (hin : i ≤ n1) (hn2 : 1 ≤ n2) :
    0 < twoTimeTest n1 n2 (wfTwoTimeSpectrum N s μ0 n1 n2) i := by
  sorry

/-- Completeness of `twoTimeTest` for all sample sizes `n1 ≥ 1, n2 ≥ 1`: a linear functional on
`(n1 + 1) × (n2 + 1)` joint two-time allele counts with zero coefficients on the two corner bins
vanishes on every neutral spectrum `neutralMartSpec` if and only if it is a linear combination of
`twoTimeTest n1 n2 · k` for `2 ≤ k ≤ n1`.
Background: jewett_steinruecken_song2016; wright1931. -/
theorem twoTime_linear_tests_complete_all_n2 {n1 n2 : ℕ} (hn1 : 1 ≤ n1) (hn2 : 1 ≤ n2)
    (a : Fin (n1 + 1) → Fin (n2 + 1) → ℝ)
    (ha00 : a 0 0 = 0) (hann : a (Fin.last n1) (Fin.last n2) = 0) :
    (∀ x ∈ Set.Ioo (0 : ℝ) 1, ∀ r ∈ Set.Ioc x 1, ∀ yNew ∈ Set.Ioo (0 : ℝ) 1,
      ∀ cNew : ℝ, 0 < cNew →
      ∑ i : Fin (n1 + 1), ∑ j : Fin (n2 + 1),
        a i j * neutralMartSpec n1 n2 x r yNew cNew i j = 0) ↔
    ∃ c : ℕ → ℝ, ∀ S : ℕ → ℕ → ℝ,
      (∑ i : Fin (n1 + 1), ∑ j : Fin (n2 + 1), a i j * S i j) =
      ∑ k ∈ Icc 2 n1, c k * twoTimeTest n1 n2 S k := by
  sorry

/-- Sharp folded impossibility threshold: for `1 ≤ n1 ≤ 3` and any `n2 ≥ 1`, no nonzero
flip-invariant linear combination of two-time neutrality tests exists. -/
theorem folded_twoTime_no_test_le_three {n1 n2 : ℕ} (hn1 : 1 ≤ n1) (hn1_le : n1 ≤ 3)
    (hn2 : 1 ≤ n2) (c : ℕ → ℝ)
    (hflip : ∀ S : ℕ → ℕ → ℝ,
      (∑ k ∈ Icc 2 n1, c k * twoTimeTest n1 n2 (flipSpectrum n1 n2 S) k) =
      ∑ k ∈ Icc 2 n1, c k * twoTimeTest n1 n2 S k) :
    ∀ S : ℕ → ℕ → ℝ, ∑ k ∈ Icc 2 n1, c k * twoTimeTest n1 n2 S k = 0 := by
  sorry

/-- Sharp folded achievability at `n1 = 4`: `foldedTest4` is flip-invariant, nonzero, has exact
odd-polynomial kernel `12 * ∑ w x (1 - x) (1 - 2x) (x - y)`, and vanishes on all neutral
martingales. -/
theorem folded_twoTime_explicit_test_n1_four {n2 : ℕ} (hn2 : 1 ≤ n2) :
    (∀ S : ℕ → ℕ → ℝ, foldedTest4 n2 (flipSpectrum 4 n2 S) = foldedTest4 n2 S) ∧
    (∃ S : ℕ → ℕ → ℝ, foldedTest4 n2 S ≠ 0) ∧
    (∀ (ι : Type) [Fintype ι] (w x y : ι → ℝ),
      foldedTest4 n2 (twoTimeSpectrum 4 n2 w x y) =
      12 * ∑ k, w k * x k * (1 - x k) * (1 - 2 * x k) * (x k - y k)) ∧
    (∀ (ι : Type) [Fintype ι] (w x y : ι → ℝ),
      (∀ a : ℝ, ∑ k ∈ univ.filter (fun k => x k = a), w k * y k =
        (∑ k ∈ univ.filter (fun k => x k = a), w k) * a) →
      foldedTest4 n2 (twoTimeSpectrum 4 n2 w x y) = 0) := by
  sorry

/-- Exact neutral inbreeding confounding shift at `n1 = 2`: departure from Hardy–Weinberg
proportions by Wright's inbreeding coefficient `F` shifts `twoTimeTest 2 n2 · 2` by
`2 * F * ∑ k, w k * x k * (1 - x k)` even under exact neutrality.
Background: wright1921_inbreeding. -/
theorem twoTimeTest2_inbred_shift_neutral {ι : Type*} [Fintype ι] {n2 : ℕ} (hn2 : 1 ≤ n2)
    (F : ℝ) (w x y : ι → ℝ)
    (hmart : ∀ a : ℝ,
      ∑ k ∈ univ.filter (fun k => x k = a), w k * y k =
      (∑ k ∈ univ.filter (fun k => x k = a), w k) * a) :
    twoTimeTest 2 n2 (inbredTwoTimeSpectrum n2 F w x y) 2 =
    2 * F * ∑ k, w k * x k * (1 - x k) := by
  sorry

end Rhone.Statistics.SelectionInference.TwoTimeWrightFisher

end
end TwoTimeWFProcessSection
