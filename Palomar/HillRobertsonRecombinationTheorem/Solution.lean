module

public import Rhone.Diffusion.TwoLocus.HillRobertson
public import Rhone.Diffusion.TwoLocus.HillRobertsonBoundaryHit
public import Rhone.Diffusion.TwoLocus.HillRobertsonBoundaryAbsorption
public import Rhone.Diffusion.TwoLocus.HillRobertsonDiploidLimit
public import Rhone.Diffusion.TwoLocus.HillRobertsonDiploidComparison
public import Rhone.Diffusion.TwoLocus.HillRobertsonDiffusionRecombination
public import Rhone.MarkovChain.LinkedSelection.HillRobertsonHaploid
public import Rhone.MarkovChain.LinkedSelection.HillRobertsonDiploidSelection
public import Rhone.MarkovChain.LinkedSelection.HillRobertsonDiploidEqualEffect
public import Rhone.MarkovChain.LinkedSelection.HillRobertsonDiploidRecombination

set_option maxSynthPendingDepth 3

@[expose] public section

namespace Rhone.Palomar.HillRobertsonRecombinationTheorem

open MeasureTheory
open scoped NNReal

/-- Source: durrett2008, §8.3, Theorem 8.15, pp. 334–337; hill_robertson1966. -/
theorem haploid_completeLinkage_interference_iff {N : ℕ} (hN : 0 < N) {s : ℝ} (hs : 0 ≤ s) :
    ∃ (C : Rhone.MarkovChain.FinChain (Fin (N + 1)))
      (K : Rhone.MarkovChain.FinChain (Rhone.MarkovChain.EqualEffectCount N)),
      (∀ a b, C.P a b = Rhone.MarkovChain.wfSelectedRow N s a b) ∧
      (∀ a b, K.P a b = C.P a.1 b.1 *
        Rhone.MarkovChain.binomRow b.1.val (Rhone.MarkovChain.equalEffectRatio a) b.2.val) ∧
      (∀ i : Rhone.MarkovChain.EqualEffectCount N,
        (K.pathLaw i).real {ω | ∃ t, ω t = Rhone.MarkovChain.equalEffectAllFocal N} =
          C.enterProb {Fin.last N} i.1 * Rhone.MarkovChain.equalEffectRatio i) ∧
      (∀ (i : Rhone.MarkovChain.EqualEffectCount N) (f : Fin (N + 1)), f.val = i.2.val →
        (K.pathLaw i).real {ω | ∃ t, ω t = Rhone.MarkovChain.equalEffectAllFocal N} ≤
          C.enterProb {Fin.last N} f ∧
        ((K.pathLaw i).real {ω | ∃ t, ω t = Rhone.MarkovChain.equalEffectAllFocal N} <
            C.enterProb {Fin.last N} f ↔
          0 < i.2.val ∧ i.2.val < i.1.val ∧ 0 < s)) := by
  refine ⟨Rhone.MarkovChain.wfSelectedChain N s,
    Rhone.MarkovChain.equalEffectCountChain (Rhone.MarkovChain.wfSelectedChain N s),
    fun _ _ => rfl, fun _ _ => rfl,
    fun i => Rhone.MarkovChain.haploidLinkedFixation_eq hN s i,
    fun i f hf => ?_⟩
  have hfeq : f = Rhone.MarkovChain.haploidFocalCount i := Fin.ext hf
  rw [hfeq]
  exact ⟨Rhone.MarkovChain.haploidLinkedFixation_le_isolated hN hs i,
    Rhone.MarkovChain.haploidLinkedFixation_lt_iff hN hs i⟩

/-- Source: durrett2008, §8.2, p. 322 and §8.3, Theorem 8.15, pp. 334–337; hill_robertson1966. -/
theorem diploid_completeLinkage_interference_iff {N : ℕ} (hN : 0 < N) {s : ℝ} (hs : 0 ≤ s) :
    ∃ (C : Rhone.MarkovChain.FinChain (Fin (2 * N + 1)))
      (K : Rhone.MarkovChain.FinChain (Rhone.MarkovChain.EqualEffectCount (2 * N))),
      (∀ a b, C.P a b = Rhone.MarkovChain.binomRow (2 * N)
        (Rhone.Dynamics.selStep (1 + 2 * s) (1 + s) 1 ((a : ℝ) / (2 * N : ℕ))) b) ∧
      (∀ a b, K.P a b = C.P a.1 b.1 *
        Rhone.MarkovChain.binomRow b.1.val (Rhone.MarkovChain.equalEffectRatio a) b.2.val) ∧
      (∀ i : Rhone.MarkovChain.EqualEffectCount (2 * N),
        (K.pathLaw i).real {ω | ∃ t, ω t = Rhone.MarkovChain.equalEffectAllFocal (2 * N)} =
          C.enterProb {Fin.last (2 * N)} i.1 * Rhone.MarkovChain.equalEffectRatio i) ∧
      (∀ (i : Rhone.MarkovChain.EqualEffectCount (2 * N)) (f : Fin (2 * N + 1)),
        f.val = i.2.val →
        (K.pathLaw i).real {ω | ∃ t, ω t = Rhone.MarkovChain.equalEffectAllFocal (2 * N)} ≤
          C.enterProb {Fin.last (2 * N)} f ∧
        ((K.pathLaw i).real {ω | ∃ t, ω t = Rhone.MarkovChain.equalEffectAllFocal (2 * N)} <
            C.enterProb {Fin.last (2 * N)} f ↔
          0 < i.2.val ∧ i.2.val < i.1.val ∧ 0 < s)) := by
  refine ⟨Rhone.MarkovChain.diploidAdditiveChain N hs,
    Rhone.MarkovChain.equalEffectCountChain (Rhone.MarkovChain.diploidAdditiveChain N hs),
    fun _ _ => rfl, fun _ _ => rfl,
    fun i => Rhone.MarkovChain.diploidLinkedFixation_eq hN hs i,
    fun i f hf => ?_⟩
  have hfeq : f = Rhone.MarkovChain.diploidFocalCount i := Fin.ext hf
  rw [hfeq]
  exact ⟨Rhone.MarkovChain.diploidLinkedFixation_le_isolated hN hs i,
    Rhone.MarkovChain.diploidLinkedFixation_lt_iff hN hs i⟩

/-- Source: durrett2008, §8.3, Theorems 8.14–8.15, eq. (8.12), pp. 334–336. -/
theorem diploid_diffusion_focal_error {N : ℕ} (hN : 0 < N) {σ : ℝ} (hσ : 0 < σ)
    (hσ8 : σ / (2 * N : ℕ) ≤ 1 / 8) (i : Rhone.MarkovChain.EqualEffectCount (2 * N))
    {P : Measure C(ℝ≥0, ℝ × ℝ)}
    (hP : Rhone.Diffusion.IsHillRobertsonDiffusionLaw σ
      ((i.2.val : ℝ) / (2 * N : ℕ)) ((i.1 : ℝ) / (2 * N : ℕ)) P) :
    ∃ (C : Rhone.MarkovChain.FinChain (Fin (2 * N + 1)))
      (K : Rhone.MarkovChain.FinChain (Rhone.MarkovChain.EqualEffectCount (2 * N))),
      (∀ a b, C.P a b = Rhone.MarkovChain.binomRow (2 * N)
        (Rhone.Dynamics.selStep (1 + 2 * (σ / (2 * N : ℕ))) (1 + σ / (2 * N : ℕ)) 1
          ((a : ℝ) / (2 * N : ℕ))) b) ∧
      (∀ a b, K.P a b = C.P a.1 b.1 *
        Rhone.MarkovChain.binomRow b.1.val (Rhone.MarkovChain.equalEffectRatio a) b.2.val) ∧
      |(K.pathLaw i).real {w | ∃ n, w n = Rhone.MarkovChain.equalEffectAllFocal (2 * N)} -
        P.real {w | ∃ t : ℝ≥0, (w t).1 = 1 ∧ ∀ u : ℝ≥0, u ≤ t → (w u).1 ≠ 0}| ≤
          4 * σ ^ 2 / (2 * N : ℕ) := by
  let s := σ / (2 * N : ℕ)
  let D := Rhone.MarkovChain.diploidSelectedCountChain N (1 + 2 * s) (1 + s) 1
    (by positivity) (by positivity) (by norm_num)
  exact ⟨D, Rhone.MarkovChain.equalEffectCountChain D, fun _ _ => rfl, fun _ _ => rfl,
    Rhone.Diffusion.diploid_diffusion_focal_error hN hσ hσ8 i hP⟩

end Rhone.Palomar.HillRobertsonRecombinationTheorem
