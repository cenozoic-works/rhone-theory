/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.PathSpace.HalfLineNeutralWeakLimit
public import Rhone.Diffusion.MoranGeneratorLimit
public import Rhone.Diffusion.WrightFisher.DiffusionLawExistsUnique
public import Rhone.Coalescent.OverlappingGenerations.OneReplacementOverlapDuality

/-!
# Neutral Moran and one-copy partial-replacement Skorokhod J1 scaling limits

Source: berestycki2009, Thm 2.6, eq. (32), p. 49. -/

@[expose] public section

namespace Rhone.Diffusion

open Filter Topology MeasureTheory Polynomial Rhone.MarkovChain
open Rhone.MarkovChain.GlobalPartialReplacement
open scoped NNReal

noncomputable local instance moranNeutralMetric : MetricSpace (HalfLineCadlag ℝ) :=
  averagedHalfLineMetric ℝ
noncomputable local instance moranNeutralTop : TopologicalSpace (HalfLineCadlag ℝ) :=
  (averagedHalfLineMetric ℝ).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
noncomputable local instance moranNeutralMeas : MeasurableSpace (HalfLineCadlag ℝ) :=
  @borel _ (averagedHalfLineTopology ℝ)
local instance moranNeutralBorel : BorelSpace (HalfLineCadlag ℝ) :=
  ⟨congrArg (@borel (HalfLineCadlag ℝ)) (averagedHalfLineMetric_topology ℝ).symm⟩

/-- Source: berestycki2009, Thm 2.6, eq. (32), p. 49. -/
theorem moran_neutral_halfLineJ1_existsUnique_limit
    (i : ∀ N : ℕ, Fin (N + 1)) {x : ℝ} (hxI : x ∈ Set.Icc (0 : ℝ) 1)
    (hx : Tendsto (fun N : ℕ => ((i N : ℕ) : ℝ) / N) atTop (𝓝 x)) :
    ∃! P : ProbabilityMeasure C(ℝ≥0, ℝ),
      IsWrightFisherDiffusionLaw x (P : Measure C(ℝ≥0, ℝ)) ∧
      Tendsto (fun N => moranChain_halfLineJ1_pathLaw N (i N)) atTop
        (𝓝 (continuousLaw_halfLineJ1 P)) := by
  obtain ⟨P, hP, huniq⟩ := wrightFisherDiffusionLaw_existsUnique hxI
  have := hP.isProbabilityMeasure
  let P' : ProbabilityMeasure C(ℝ≥0, ℝ) := ⟨P, inferInstance⟩
  refine ⟨P', ⟨hP, moranChain_halfLineJ1_pathLaw_tendsto_wrightFisherDiffusion i hx hP⟩, ?_⟩
  rintro Q ⟨hQ, _⟩
  exact Subtype.ext (huniq (Q : Measure C(ℝ≥0, ℝ)) hQ)

/-- On the literal `N / 2` discrete-step clock, the rescaled
    neutral Moran generator converges uniformly to `0` on polynomials rather than
    `wfGenerator`. Source: berestycki2009, Thm 2.6, eq. (32), p. 49. -/
theorem moran_literal_halfN_generatorLimit_zero :
    GeneratorLimit (Sₙ := fun N => Fin (N + 1)) (fun N => moranChain N 1 one_pos)
      (fun N => (N : ℝ) / 2) (fun N i => ((i : ℕ) : ℝ) / N)
      (fun _ _ => 0) polynomialFunctions := by
  refine GeneratorLimit.of_bound fun f hf => ?_
  obtain ⟨p, rfl⟩ := hf
  obtain ⟨M2, hM2⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (p.derivative.derivative.continuousOn (s := Set.Icc (0 : ℝ) 1))
  have hlim := moran_generatorLimit.eventually_le ⟨p, rfl⟩ one_pos
  refine ⟨fun N => (1 + |M2| / 8) / N, tendsto_const_div_atTop_nhds_zero_nat _, ?_⟩
  filter_upwards [hlim, eventually_ge_atTop 1] with N hN h1 i
  have hNp : (0 : ℝ) < N := by exact_mod_cast h1
  have hx : ((i : ℕ) : ℝ) / N ∈ Set.Icc (0 : ℝ) 1 := freq_mem_Icc' N i
  have hwf : |wfGenerator (fun y => p.eval y) (((i : ℕ) : ℝ) / N)| ≤ |M2| / 8 := by
    rw [wfGenerator_eval, abs_mul]
    have hq0 : 0 ≤ ((i : ℕ) : ℝ) / N * (1 - ((i : ℕ) : ℝ) / N) / 2 := by
      nlinarith [hx.1, hx.2]
    have hq1 : ((i : ℕ) : ℝ) / N * (1 - ((i : ℕ) : ℝ) / N) / 2 ≤ 1 / 8 := by
      nlinarith [sq_nonneg (((i : ℕ) : ℝ) / N - 1 / 2)]
    have hm : |p.derivative.derivative.eval (((i : ℕ) : ℝ) / N)| ≤ |M2| := by
      have hh := hM2 _ hx
      rw [Real.norm_eq_abs] at hh
      exact hh.trans (le_abs_self M2)
    rw [abs_of_nonneg hq0]
    exact (mul_le_mul hq1 hm (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hsplit : generatorError (Sₙ := fun N => Fin (N + 1)) (fun N => moranChain N 1 one_pos)
      (fun N => (N : ℝ) / 2) (fun N j => ((j : ℕ) : ℝ) / N) (fun _ _ => 0)
      (fun y => p.eval y) N i =
      (generatorError (Sₙ := fun N => Fin (N + 1)) (fun N => moranChain N 1 one_pos)
        (fun N => (N : ℝ) ^ 2 / 2) (fun N j => ((j : ℕ) : ℝ) / N) wfGenerator
        (fun y => p.eval y) N i + wfGenerator (fun y => p.eval y) (((i : ℕ) : ℝ) / N)) / N := by
    unfold generatorError
    have hN0 : (N : ℝ) ≠ 0 := hNp.ne'
    field_simp; ring
  rw [hsplit, abs_div, abs_of_pos hNp]
  exact div_le_div_of_nonneg_right
    ((abs_add_le _ _).trans (add_le_add (hN i) hwf)) hNp.le

/-- Witness at `f(x) = x^2`, `x = 1/2`: the neutral WF generator equals `1/4 ≠ 0`. -/
theorem wfGenerator_sq_half_ne_zero :
    wfGenerator (fun y : ℝ => y ^ 2) (1 / 2) = 1 / 4 ∧
      wfGenerator (fun y : ℝ => y ^ 2) (1 / 2) ≠ 0 := by
  have heq : (fun y : ℝ => y ^ 2) = fun y => (X ^ 2 : ℝ[X]).eval y := by
    funext y; simp
  rw [heq, wfGenerator_eval]
  have hd : (X ^ 2 : ℝ[X]).derivative.derivative = C 2 := by
    simp [Polynomial.derivative_pow, Polynomial.derivative_X]
  rw [hd]
  norm_num

/-- Half-line Skorokhod J1 law of the one-copy partial-replacement Cannings count chain
    `GlobalPartialReplacement.model (B := 1)` on the Moran clock `M^2 / 2`. -/
noncomputable def oneReplacement_halfLineJ1_pathLaw (M : ℕ) (hM : 0 < M)
    (i : Fin (M + 1)) :
    @ProbabilityMeasure (HalfLineCadlag ℝ) (@borel _ (averagedHalfLineTopology ℝ)) :=
  ⟨((model (B := 1) hM hM).countChain).observedGridBorelLaw (positiveMoranStep_pos M) i
    (fun j : Fin (M + 1) => ((j : ℕ) : ℝ) / M),
    ((model (B := 1) hM hM).countChain).isProbabilityMeasure_observedGridBorelLaw _ _ _⟩

/-- Exact equality of the one-copy partial-replacement J1 path law and the neutral Moran J1
    path law. Source: berestycki2009, Thm 2.6, eq. (32), p. 49. -/
theorem oneReplacement_halfLineJ1_pathLaw_eq_moran (M : ℕ) (hM : 0 < M)
    (i : Fin (M + 1)) :
    oneReplacement_halfLineJ1_pathLaw M hM i = moranChain_halfLineJ1_pathLaw M i := by
  apply Subtype.ext
  change ((model (B := 1) hM hM).countChain).observedGridBorelLaw (positiveMoranStep_pos M) i
      (fun j : Fin (M + 1) => ((j : ℕ) : ℝ) / M) =
    (moranChain M 1 one_pos).observedGridBorelLaw (positiveMoranStep_pos M) i
      (fun j : Fin (M + 1) => ((j : ℕ) : ℝ) / M)
  rw [oneReplacement_countChain hM]

/-- Half-line Skorokhod J1 scaling limit for the specified one-copy partial-replacement
    exchangeable Cannings model. Source: berestycki2009, Thm 2.6, eq. (32), p. 49. -/
theorem oneReplacement_halfLineJ1_pathLaw_tendsto_wrightFisherDiffusion
    (i : ∀ M : ℕ, Fin (M + 2)) {x : ℝ}
    (hx : Tendsto (fun M : ℕ => ((i M : ℕ) : ℝ) / (M + 1 : ℕ)) atTop (𝓝 x))
    {P : ProbabilityMeasure C(ℝ≥0, ℝ)} (hP : IsWrightFisherDiffusionLaw x P) :
    Tendsto (fun M => oneReplacement_halfLineJ1_pathLaw (M + 1) (Nat.succ_pos M) (i M))
      atTop (𝓝 (continuousLaw_halfLineJ1 P)) := by
  let j : ∀ N : ℕ, Fin (N + 1)
    | 0 => ⟨0, Nat.zero_lt_one⟩
    | N + 1 => i N
  have hj : Tendsto (fun N : ℕ => ((j N : ℕ) : ℝ) / N) atTop (𝓝 x) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    exact hx
  have hlim := (moranChain_halfLineJ1_pathLaw_tendsto_wrightFisherDiffusion j hj hP).comp
    (tendsto_add_atTop_nat 1)
  refine hlim.congr fun M => ?_
  exact (oneReplacement_halfLineJ1_pathLaw_eq_moran (M + 1) (Nat.succ_pos M) (i M)).symm

/-- Polynomial generator convergence for the one-copy partial-replacement Cannings count chain. -/
theorem oneReplacement_generatorLimit :
    GeneratorLimit (Sₙ := fun M => Fin (M + 2))
      (fun M => (model (B := 1) (Nat.succ_pos M) (Nat.succ_pos M)).countChain)
      (fun M => ((M + 1 : ℕ) : ℝ) ^ 2 / 2)
      (fun M i => ((i : ℕ) : ℝ) / (M + 1 : ℕ))
      wfGenerator polynomialFunctions := by
  refine ⟨fun f hf => ?_⟩
  have h := (moran_generatorLimit.generator f hf).comp (tendsto_add_atTop_nat 1)
  refine h.congr fun M => ?_
  exact iSup_congr fun i => by
    simp only [generatorError, oneReplacement_countChain (Nat.succ_pos M)]

end Rhone.Diffusion
