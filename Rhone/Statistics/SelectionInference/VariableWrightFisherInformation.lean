/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module
public import Rhone.MarkovChain.WrightFisher.InhomogeneousPathFisher
public import Rhone.MarkovChain.FluctuatingSizeHeterozygosity
public import Rhone.MarkovChain.WrightFisher.Information
/-! # Selection information under predetermined population-size changes -/

@[expose] public section
namespace Rhone.Statistics.VariableWrightFisherInformation
open Rhone.MarkovChain Rhone.MarkovChain.Inhomogeneous
open Rhone.Probability.FiniteDivergence Rhone.Probability.Fisher
open scoped BigOperators

noncomputable def variableWrightFisherRow (N : ℕ → ℕ) (s : ℝ) (t : ℕ)
    (i : Fin (N t + 1)) : FiniteLaw (Fin (N (t + 1) + 1)) where
  mass j := binomRow (N (t + 1)) (wfSelectedFrequency s ((i : ℝ) / N t)) j
  nonneg j := by
    have hx : (i : ℝ) / N t ∈ Set.Icc (0 : ℝ) 1 := by
      refine ⟨by positivity, ?_⟩
      by_cases hN : N t = 0
      · simp [hN]
      · exact (div_le_one (by positivity : (0 : ℝ) < N t)).2
          (by exact_mod_cast Fin.is_le i)
    exact binomRow_nonneg (wfSelectedFrequency_mem s hx).1
      (wfSelectedFrequency_mem s hx).2 j
  total := by
    simpa only using! Fin.sum_univ_eq_sum_range
      (fun j : ℕ => binomRow (N (t + 1)) (wfSelectedFrequency s ((i : ℝ) / N t)) j)
      (N (t + 1) + 1) |>.trans (sum_binomRow _ _)

noncomputable def variableWrightFisherPathLogRatio (N : ℕ → ℕ) (s : ℝ) (t : ℕ) :
    (n : ℕ) → (i : Fin (N t + 1)) → Path (fun u => Fin (N u + 1)) t n → ℝ
  | 0, _, _ => 0
  | n + 1, i, ω => s * (ω.1 : ℝ) - N (t + 1) *
      Real.log (wfSelectionNormalizer s ((i : ℝ) / N t)) +
      variableWrightFisherPathLogRatio N s (t + 1) n ω.1 ω.2

noncomputable def variableWrightFisherPathScore (N : ℕ → ℕ) (s : ℝ) (t : ℕ) :
    (n : ℕ) → (i : Fin (N t + 1)) → Path (fun u => Fin (N u + 1)) t n → ℝ
  | 0, _, _ => 0
  | n + 1, i, ω => (ω.1 : ℝ) - N (t + 1) *
      wfSelectedFrequency s ((i : ℝ) / N t) +
      variableWrightFisherPathScore N s (t + 1) n ω.1 ω.2

noncomputable def variableWrightFisherPathBudget (N : ℕ → ℕ) (s : ℝ) (t : ℕ) :
    (n : ℕ) → (i : Fin (N t + 1)) → Path (fun u => Fin (N u + 1)) t n → ℝ
  | 0, _, _ => 0
  | n + 1, i, ω => N (t + 1) * wfSelectedFrequency s ((i : ℝ) / N t) *
      (1 - wfSelectedFrequency s ((i : ℝ) / N t)) +
      variableWrightFisherPathBudget N s (t + 1) n ω.1 ω.2

theorem variableWrightFisherRow_tilt
    (N : ℕ → ℕ) (s : ℝ) (t : ℕ) (i : Fin (N t + 1)) (j : Fin (N (t + 1) + 1)) :
    (variableWrightFisherRow N s t i).mass j =
      (variableWrightFisherRow N 0 t i).mass j *
        Real.exp (s * (j : ℝ) - N (t + 1) *
          Real.log (wfSelectionNormalizer s ((i : ℝ) / N t))) := by
  have hx : (i : ℝ) / (N t) ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨by positivity, ?_⟩
    by_cases hN : (N t) = 0
    · simp [hN]
    · exact (div_le_one (by positivity : (0 : ℝ) < (N t))).2
        (by exact_mod_cast Fin.is_le i)
  change binomRow (N (t + 1)) (wfSelectedFrequency s ((i : ℝ) / N t)) j =
    binomRow (N (t + 1)) (wfSelectedFrequency 0 ((i : ℝ) / N t)) j * _
  have hzero : wfSelectedFrequency 0 ((i : ℝ) / N t) = (i : ℝ) / N t := by
    simp [wfSelectedFrequency, wfSelectionNormalizer]
  rw [hzero]
  exact binomRow_wfSelection_tilt (N (t + 1)) s hx j (Fin.is_le j)

theorem hasDerivAt_variableWrightFisherRow
    (N : ℕ → ℕ) (s : ℝ) (t : ℕ) (i : Fin (N t + 1)) (j : Fin (N (t + 1) + 1)) :
    HasDerivAt (fun z => (variableWrightFisherRow N z t i).mass j)
      ((variableWrightFisherRow N s t i).mass j *
        ((j : ℝ) - N (t + 1) * wfSelectedFrequency s ((i : ℝ) / N t))) s := by
  change HasDerivAt
    (fun z => binomRow (N (t + 1)) (wfSelectedFrequency z ((i : ℝ) / N t)) j)
    (binomRow (N (t + 1)) (wfSelectedFrequency s ((i : ℝ) / N t)) j *
      ((j : ℝ) - N (t + 1) * wfSelectedFrequency s ((i : ℝ) / N t))) s
  have hx : (i : ℝ) / N t ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨by positivity, ?_⟩
    by_cases hN : (N t) = 0
    · simp [hN]
    · exact (div_le_one (by positivity : (0 : ℝ) < (N t))).2
        (by exact_mod_cast Fin.is_le i)
  have hz : HasDerivAt (fun z => wfSelectionNormalizer z ((i : ℝ) / N t))
      (Real.exp s * ((i : ℝ) / N t)) s := by
    simpa only [wfSelectionNormalizer] using
      ((Real.hasDerivAt_exp s).mul_const ((i : ℝ) / N t)).const_add (1 - (i : ℝ) / N t)
  have hl := (hz.log (wfSelectionNormalizer_pos s hx).ne').const_mul ((N (t + 1)) : ℝ)
  have hlog : HasDerivAt
      (fun z => z * (j : ℝ) - N (t + 1) * Real.log (wfSelectionNormalizer z ((i : ℝ) / N t)))
      ((j : ℝ) - N (t + 1) * wfSelectedFrequency s ((i : ℝ) / N t)) s := by
    simpa only [wfSelectedFrequency, one_mul] using!
      ((hasDerivAt_id s).mul_const (j : ℝ)).fun_sub hl
  have he : (fun z => binomRow (N (t + 1)) (wfSelectedFrequency z ((i : ℝ) / N t)) j) =
      fun z => binomRow (N (t + 1)) ((i : ℝ) / N t) j *
        Real.exp (z * (j : ℝ) - N (t + 1) * Real.log (wfSelectionNormalizer z ((i : ℝ) / N t))) :=
    funext fun z => binomRow_wfSelection_tilt (N (t + 1)) z hx j (Fin.is_le j)
  rw [he]
  convert hlog.exp.const_mul (binomRow (N (t + 1)) ((i : ℝ) / N t) j) using 1
  rw [binomRow_wfSelection_tilt (N (t + 1)) s hx j (Fin.is_le j)]
  ring

theorem fisherScore_variableWrightFisherRow
    (N : ℕ → ℕ) (s : ℝ) (t : ℕ) (i : Fin (N t + 1)) :
    fisherScore (fun z j => (variableWrightFisherRow N z t i).mass j) s =
      N (t + 1) * wfSelectedFrequency s ((i : ℝ) / N t) *
        (1 - wfSelectedFrequency s ((i : ℝ) / N t)) := by
  classical
  let p := wfSelectedFrequency s ((i : ℝ) / N t)
  have he (j : Fin (N (t + 1) + 1)) :
      deriv (fun z => (variableWrightFisherRow N z t i).mass j) s ^ 2 /
          (variableWrightFisherRow N s t i).mass j =
        (variableWrightFisherRow N s t i).mass j * ((j : ℝ) - N (t + 1) * p) ^ 2 := by
    rw [(hasDerivAt_variableWrightFisherRow N s t i j).deriv]
    by_cases hz : (variableWrightFisherRow N s t i).mass j = 0
    · simp [hz]
    · dsimp [p]
      field_simp [hz]
  unfold fisherScore
  simp_rw [he]
  change (∑ j : Fin (N (t + 1) + 1), binomRow (N (t + 1)) p j *
    ((j : ℝ) - N (t + 1) * p) ^ 2) = N (t + 1) * p * (1 - p)
  have hre : (∑ j : Fin (N (t + 1) + 1), binomRow (N (t + 1)) p j *
      ((j : ℝ) - N (t + 1) * p) ^ 2) =
      ∑ j ∈ Finset.range (N (t + 1) + 1), binomRow (N (t + 1)) p j *
        ((j : ℝ) - N (t + 1) * p) ^ 2 := by
    simpa only using! Fin.sum_univ_eq_sum_range
      (fun j : ℕ => binomRow (N (t + 1)) p j * ((j : ℝ) - N (t + 1) * p) ^ 2)
      (N (t + 1) + 1)
  rw [hre]
  have hp (j : ℕ) : binomRow (N (t + 1)) p j * ((j : ℝ) - N (t + 1) * p) ^ 2 =
      binomRow (N (t + 1)) p j * ((j : ℝ) * j) -
        2 * (N (t + 1) * p) * (binomRow (N (t + 1)) p j * j) +
        (N (t + 1) * p) ^ 2 * binomRow (N (t + 1)) p j := by ring
  simp only [hp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    sum_binomRow_mul_mul, sum_binomRow_mul, sum_binomRow]
  ring

theorem variableWrightFisher_path_tilt
    (N : ℕ → ℕ) (s : ℝ) (t n : ℕ) (i : Fin (N t + 1))
    (ω : Path (fun u => Fin (N u + 1)) t n) :
    (pathLaw (variableWrightFisherRow N) s t n i).mass ω =
      (pathLaw (variableWrightFisherRow N) 0 t n i).mass ω *
        Real.exp (variableWrightFisherPathLogRatio N s t n i ω) := by
  induction n generalizing t with
  | zero => simp [pathLaw, variableWrightFisherPathLogRatio]
  | succ n ih =>
    change (variableWrightFisherRow N s t i).mass ω.1 *
      (pathLaw (variableWrightFisherRow N) s (t + 1) n ω.1).mass ω.2 =
      ((variableWrightFisherRow N 0 t i).mass ω.1 *
        (pathLaw (variableWrightFisherRow N) 0 (t + 1) n ω.1).mass ω.2) * _
    rw [variableWrightFisherRow_tilt, ih]
    simp only [variableWrightFisherPathLogRatio, Real.exp_add]
    ring

theorem hasDerivAt_variableWrightFisherPathLogRatio
    (N : ℕ → ℕ) (s : ℝ) (t n : ℕ) (i : Fin (N t + 1))
    (ω : Path (fun u => Fin (N u + 1)) t n) :
    HasDerivAt (fun z => variableWrightFisherPathLogRatio N z t n i ω)
      (variableWrightFisherPathScore N s t n i ω) s := by
  induction n generalizing t with
  | zero =>
    simpa only [variableWrightFisherPathLogRatio, variableWrightFisherPathScore] using
      hasDerivAt_const s (0 : ℝ)
  | succ n ih =>
    have hrow : HasDerivAt
        (fun z => z * (ω.1 : ℝ) - N (t + 1) *
          Real.log (wfSelectionNormalizer z ((i : ℝ) / N t)))
        ((ω.1 : ℝ) - N (t + 1) * wfSelectedFrequency s ((i : ℝ) / N t)) s := by
      have hx : (i : ℝ) / N t ∈ Set.Icc (0 : ℝ) 1 := by
        refine ⟨by positivity, ?_⟩
        by_cases hN : (N t) = 0
        · simp [hN]
        · exact (div_le_one (by positivity : (0 : ℝ) < (N t))).2
            (by exact_mod_cast Fin.is_le i)
      have hz : HasDerivAt (fun z => wfSelectionNormalizer z ((i : ℝ) / N t))
          (Real.exp s * ((i : ℝ) / N t)) s := by
        simpa only [wfSelectionNormalizer] using
          ((Real.hasDerivAt_exp s).mul_const ((i : ℝ) / N t)).const_add (1 - (i : ℝ) / N t)
      have hl := (hz.log (wfSelectionNormalizer_pos s hx).ne').const_mul ((N (t + 1)) : ℝ)
      have hlog : HasDerivAt
          (fun z => z * (ω.1 : ℝ) - N (t + 1) * Real.log (wfSelectionNormalizer z ((i : ℝ) / N t)))
          ((ω.1 : ℝ) - N (t + 1) * wfSelectedFrequency s ((i : ℝ) / N t)) s := by
        simpa only [wfSelectedFrequency, one_mul] using!
          ((hasDerivAt_id s).mul_const (ω.1 : ℝ)).fun_sub hl
      exact hlog
    exact hrow.add (ih (t + 1) ω.1 ω.2)

theorem hasDerivAt_variableWrightFisherPathMass
    (N : ℕ → ℕ) (s : ℝ) (t n : ℕ) (i : Fin (N t + 1))
    (ω : Path (fun u => Fin (N u + 1)) t n) :
    HasDerivAt (fun z => (pathLaw (variableWrightFisherRow N) z t n i).mass ω)
      ((pathLaw (variableWrightFisherRow N) s t n i).mass ω *
        variableWrightFisherPathScore N s t n i ω) s := by
  have he : (fun z => (pathLaw (variableWrightFisherRow N) z t n i).mass ω) =
      fun z => (pathLaw (variableWrightFisherRow N) 0 t n i).mass ω *
        Real.exp (variableWrightFisherPathLogRatio N z t n i ω) :=
    funext fun z => variableWrightFisher_path_tilt N z t n i ω
  rw [he]
  convert (hasDerivAt_variableWrightFisherPathLogRatio N s t n i ω).exp.const_mul
    ((pathLaw (variableWrightFisherRow N) 0 t n i).mass ω) using 1
  rw [variableWrightFisher_path_tilt]
  ring

theorem variableWrightFisher_pathFisherInformation
    (N : ℕ → ℕ) (s : ℝ) (t n : ℕ) (i : Fin (N t + 1)) :
    pathFisherInformation (variableWrightFisherRow N) s t n i =
      ∑ ω : Path (fun u => Fin (N u + 1)) t n,
        (pathLaw (variableWrightFisherRow N) s t n i).mass ω *
          variableWrightFisherPathBudget N s t n i ω := by
  classical
  have hd : ∀ u (x : Fin (N u + 1)) (y : Fin (N (u + 1) + 1)),
      DifferentiableAt ℝ (fun z => (variableWrightFisherRow N z u x).mass y) s :=
    fun u x y => (hasDerivAt_variableWrightFisherRow N s u x y).differentiableAt
  have he (t n : ℕ) (i : Fin (N t + 1))
      (ω : Path (fun u => Fin (N u + 1)) t n) :
      rowInformationReward (variableWrightFisherRow N) s t n i ω =
        variableWrightFisherPathBudget N s t n i ω := by
    induction n generalizing t with
    | zero => rfl
    | succ n ih =>
      simp only [rowInformationReward, variableWrightFisherPathBudget,
        fisherScore_variableWrightFisherRow, ih]
  rw [pathFisherInformation_eq_expected_rows (variableWrightFisherRow N) s hd]
  exact Finset.sum_congr rfl fun ω _ => by rw [he]

theorem variableWrightFisher_neutral_information_budget
    (N : ℕ → ℕ) (hN : ∀ u, 0 < N u) (t n : ℕ) (i : Fin (N t + 1)) :
    pathFisherInformation (variableWrightFisherRow N) 0 t n i =
      ((i : ℝ) / N t) * (1 - (i : ℝ) / N t) *
        ∑ k ∈ Finset.range n, (N (t + k + 1) : ℝ) *
          ∏ j ∈ Finset.range k, (1 - 1 / (N (t + j + 1) : ℝ)) := by
  classical
  have hfirst (A : ℕ → ℕ) (k : ℕ) (g : Fin (A (k + 1) + 1) → ℝ)
      (x : Fin (A 0 + 1)) :
      wfVarExpect A (k + 1) g x =
        ∑ j : Fin (A 1 + 1), wfResize (A 0) (A 1) x j *
          wfVarExpect (fun u => A (u + 1)) k g j := by
    induction k with
    | zero => rfl
    | succ k ih =>
      change wfVarExpect A (k + 1)
        (fun x => ∑ y, wfResize (A (k + 1)) (A (k + 1 + 1)) x y * g y) x = _
      rw [ih]
      rfl
  have hcongr (A B : ℕ → ℕ) (hAB : A = B) (k : ℕ) (f g : ℕ → ℝ)
      (hfg : f = g) (a : ℕ) (ha : a < A 0 + 1) (hb : a < B 0 + 1) :
      wfVarExpect A k (fun j => f j) ⟨a, ha⟩ =
        wfVarExpect B k (fun j => g j) ⟨a, hb⟩ := by
    cases hAB
    cases hfg
    rfl
  have htail (u k : ℕ) (x : Fin (N (u + 1) + 1)) :
      wfVarExpect (fun z => N (u + 1 + z)) k (fun j => het (N (u + 1 + k)) j) x =
        wfVarExpect (fun z => N (u + (z + 1))) k
          (fun j => het (N (u + (k + 1))) j) x := by
    apply hcongr
      (fun z => N (u + 1 + z)) (fun z => N (u + (z + 1)))
      (by funext z; congr 1; omega) k
      (het (N (u + 1 + k))) (het (N (u + (k + 1))))
      (by congr 1; congr 1; omega) x.val x.isLt x.isLt
  have hrow0 (u : ℕ) (x : Fin (N u + 1)) (y : Fin (N (u + 1) + 1)) :
      (variableWrightFisherRow N 0 u x).mass y = wfResize (N u) (N (u + 1)) x y := by
    simp [variableWrightFisherRow, wfSelectedFrequency, wfSelectionNormalizer, wfResize]
  let E (u k : ℕ) (x : Fin (N u + 1)) : ℝ :=
    (N (u + k + 1) : ℝ) / 2 *
      wfVarExpect (fun z => N (u + z)) k (fun j => het (N (u + k)) j) x
  have hE (u k : ℕ) (x : Fin (N u + 1)) :
      (∑ y : Fin (N (u + 1) + 1), (variableWrightFisherRow N 0 u x).mass y * E (u + 1) k y) =
        E u (k + 1) x := by
    have hh := congrArg (fun z : ℝ => (N (u + (k + 1) + 1) : ℝ) / 2 * z)
      (hfirst (fun z => N (u + z)) k (fun j => het (N (u + (k + 1))) j) x).symm
    simp only [Finset.mul_sum] at hh
    simp_rw [hrow0]
    dsimp [E]
    simp_rw [htail]
    simpa only [Nat.add_zero, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm,
      mul_assoc, mul_left_comm, mul_comm] using hh
  have hreward (u : ℕ) (x : Fin (N u + 1)) :
      fisherScore (fun s y => (variableWrightFisherRow N s u x).mass y) 0 = E u 0 x := by
    rw [fisherScore_variableWrightFisherRow]
    simp only [wfSelectedFrequency, wfSelectionNormalizer, Real.exp_zero, one_mul,
      sub_add_cancel, div_one]
    dsimp [E, wfVarExpect, het]
    ring
  have hd : ∀ u (x : Fin (N u + 1)) (y : Fin (N (u + 1) + 1)),
      DifferentiableAt ℝ (fun s => (variableWrightFisherRow N s u x).mass y) 0 :=
    fun u x y => (hasDerivAt_variableWrightFisherRow N 0 u x y).differentiableAt
  have hoccup (m u : ℕ) (x : Fin (N u + 1)) :
      pathFisherInformation (variableWrightFisherRow N) 0 u m x =
        ∑ k ∈ Finset.range m, E u k x := by
    induction m generalizing u with
    | zero => simp [pathFisherInformation, pathLaw, fisherScore]
    | succ m ih =>
      rw [pathFisherInformation_succ (variableWrightFisherRow N) 0 hd, hreward,
        Finset.sum_range_succ']
      simp_rw [ih]
      conv_rhs => rw [add_comm]
      congr 1
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => hE u k x
  rw [hoccup, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  dsimp [E]
  rw [wfVarExpect_het (fun u => N (t + u)) k (fun u _ => hN (t + (u + 1))) i]
  unfold het
  ring

end Rhone.Statistics.VariableWrightFisherInformation
