/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.Lambda.StarNotEwens
public import Rhone.Coalescent.LambdaPartitionChain
public import Rhone.MarkovChain.Hitting
public import Rhone.Probability.Ewens
public import Rhone.Statistics.SamplingFormulas.VariableSizeThreeAllelicIdentity

/-!
# Refutation of joint-haplotype Ewens sampling probabilities for two-locus `Λ`-coalescents

We refute the claim that the joint haplotype allelic partition of a neutral two-locus
`Λ`-coalescent with infinite-alleles mutation (`θ_A, θ_B`) and recombination rate `ρ ≥ 0`
follows `Ewens(θ_A + θ_B)` under both interpretations:

1. **General two-locus `Λ`-ARG pair chain (`twoLocusLambdaPairChain Λ ρ`)**: For any finite
   measure `Λ` on `[0, 1]` and recombination rate `ρ ≥ 0` at `θ_A = θ_B = 1`, we build the exact
   six-state killed two-locus `Λ`-ARG `RateChain` on `{same, diff, A, B, C, D}` whose merger rates
   are given directly by `lambdaRate Λ b k` (`b ∈ {2, 3, 4}`).
   - **Witness 1 (Kingman component `Λ = δ_0`)**: The exact hitting probability
     of `same` from two linked haplotypes `A` is
       `h_0(ρ) = (ρ² + 20ρ + 80) / (4(ρ + 4)(ρ + 15))`,
     strictly less than `1/3 = esf (1 + 1) (indiscrete 2)` for every `ρ > 0` (`31/102` at `ρ = 2`).
   - **Witness 2 (Partial multiple-merger `Λ = δ_{1/2}`)**: The exact hitting
     probability of `same` from `A` is
       `h_{1/2}(ρ) = (4ρ² + 53ρ + 152) / (15ρ² + 178ρ + 456)`,
     strictly less than `1/3 = esf (1 + 1) (indiscrete 2)` for every `ρ > 0` (`19/59` at `ρ = 1`,
     `137/436` at `ρ = 2`).
2. **Two-locus star-ARG (`Λ = δ_1`, sample `n = 3`, any `ρ ≥ 0`)**:
   A simultaneous `Exp(1)` star merger collapses all ancestral material at both loci regardless of
   intervening recombination splits. At `θ_A = θ_B = 1/2` (`θ_A + θ_B = 1`), the single-locus
   genealogy matches `(lambdaPartitionChain (Fin 3) (Measure.dirac 1)).fdd ⊥ t`, the joint
   haplotype pair agreement is `1/2`, and the joint haplotype triple agreement is `2/5 ≠ 1/3`,
   with `θ`-free ESF-relation defect `2/5 - 2 (1/2)² / (1 + 1/2) = 1/15 ≠ 0`.

Source: berestycki2009, sec. 3.1, pp. 67–73; durrett2008, sec. 3.1.1, pp. 83–85; ewens1972,
eq. (23), p. 95.
-/

@[expose] public section

namespace Rhone.Coalescent.LambdaMultilocusEwens

open MeasureTheory ProbabilityTheory Finset Set MarkovChain
open Rhone.Coalescent Rhone.Probability Rhone.Coalescent.CanningsFiniteEwens
open Rhone.Statistics.VariableSizeThreeAllelicIdentity
open scoped ENNReal

/-- Exact `lambdaRate` evaluation for a point mass `Measure.dirac p` with `p ∈ [0, 1]`. -/
theorem lambdaRate_dirac_of_mem {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (b k : ℕ) :
    lambdaRate (Measure.dirac p) b k = p ^ (k - 2) * (1 - p) ^ (b - k) := by
  unfold lambdaRate
  rw [setIntegral_dirac]
  simp [hp]

section TwoLocusLambdaPairChain

/-- Six-state killed ancestral state space for a two-locus `Λ`-ARG sample of size `n = 2`
at symmetric mutation rates `θ_A = θ_B = 1`:
- `same`: both loci coalesced without intervening mutation (identical haplotypes),
- `diff`: a mutation arrived at either locus before coalescence (distinct haplotypes),
- `A`: two linked `(A, B)` lineages (`b = 2`),
- `B`: one linked lineage plus one `A`-only and one `B`-only lineage (`b = 3`),
- `C`: two `A`-only and two `B`-only lineages (`b = 4`),
- `D`: one locus coalesced and the other still carrying two active lineages (`b = 2`). -/
inductive PairArgState
  | same
  | diff
  | A
  | B
  | C
  | D
deriving DecidableEq

/-- Explicit equivalence between `PairArgState` and `Fin 6`. -/
def pairArgEquivFin : PairArgState ≃ Fin 6 where
  toFun
    | .same => 0
    | .diff => 1
    | .A => 2
    | .B => 3
    | .C => 4
    | .D => 5
  invFun
    | ⟨0, _⟩ => .same
    | ⟨1, _⟩ => .diff
    | ⟨2, _⟩ => .A
    | ⟨3, _⟩ => .B
    | ⟨4, _⟩ => .C
    | ⟨5, _⟩ => .D
  left_inv s := by cases s <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance : Fintype PairArgState := Fintype.ofEquiv (Fin 6) pairArgEquivFin.symm

instance : MeasurableSpace PairArgState := ⊤
instance : DiscreteMeasurableSpace PairArgState := ⟨fun _ => MeasurableSpace.measurableSet_top⟩

/-- Off-diagonal transition rate from `x` to `y` (`x ≠ y`) in the two-locus `Λ`-ARG pair chain
at `θ_A = θ_B = 1` and recombination rate `ρ ≥ 0`. -/
noncomputable def pairOffRate (Λ : Measure ℝ) (ρ : ℝ) : PairArgState → PairArgState → ℝ
  | .A, .same => lambdaRate Λ 2 2
  | .A, .B => ρ
  | .A, .diff => 2
  | .B, .same => lambdaRate Λ 3 3
  | .B, .A => lambdaRate Λ 3 2
  | .B, .D => 2 * lambdaRate Λ 3 2
  | .B, .C => ρ / 2
  | .B, .diff => 2
  | .C, .same => lambdaRate Λ 4 4
  | .C, .D => 4 * lambdaRate Λ 4 3 + 2 * lambdaRate Λ 4 2
  | .C, .B => 4 * lambdaRate Λ 4 2
  | .C, .diff => 2
  | .D, .same => lambdaRate Λ 2 2
  | .D, .diff => 1
  | _, _ => 0

theorem pairOffRate_nonneg (Λ : Measure ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) (x y : PairArgState) :
    0 ≤ pairOffRate Λ ρ x y := by
  cases x <;> cases y <;>
    simp only [pairOffRate] <;>
    first
    | exact le_rfl
    | positivity
    | exact lambdaRate_nonneg _ _
    | exact mul_nonneg (by positivity) (lambdaRate_nonneg _ _)
    | exact add_nonneg (mul_nonneg (by positivity) (lambdaRate_nonneg _ _))
        (mul_nonneg (by positivity) (lambdaRate_nonneg _ _))

theorem pairOffRate_diag (Λ : Measure ℝ) (ρ : ℝ) (x : PairArgState) :
    pairOffRate Λ ρ x x = 0 := by
  cases x <;> rfl

/-- Generator matrix `Q` of the killed two-locus `Λ`-ARG pair chain at `θ_A = θ_B = 1`. -/
noncomputable def pairArgQ (Λ : Measure ℝ) (ρ : ℝ) : Matrix PairArgState PairArgState ℝ :=
  fun x y => pairOffRate Λ ρ x y - if y = x then ∑ z, pairOffRate Λ ρ x z else 0

/-- Continuous-time `RateChain` of the killed two-locus `Λ`-ARG pair chain at `θ_A = θ_B = 1`. -/
noncomputable def twoLocusLambdaPairChain (Λ : Measure ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    RateChain PairArgState where
  Q := pairArgQ Λ ρ
  off_diag_nonneg x y hxy := by
    unfold pairArgQ
    rw [ite_eq_right (Ne.symm hxy), sub_zero]
    exact pairOffRate_nonneg Λ hρ x y
  row_sum x := by
    unfold pairArgQ
    rw [Finset.sum_sub_distrib]
    simp

/-- Absorbing set `{same, diff}` of the killed two-locus `Λ`-ARG pair chain. -/
def pairAbsorbSet : Finset PairArgState := {.same, .diff}

private theorem sum_pairArgState (f : PairArgState → ℝ) :
    ∑ s : PairArgState, f s = f .same + f .diff + f .A + f .B + f .C + f .D := by
  rw [← pairArgEquivFin.symm.sum_comp, Fin.sum_univ_six]
  rfl

private theorem pairRate_eq (Λ : Measure ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) (x : PairArgState) :
    (twoLocusLambdaPairChain Λ hρ).rate x = ∑ z, pairOffRate Λ ρ x z := by
  simp [RateChain.rate, twoLocusLambdaPairChain, pairArgQ, pairOffRate_diag]

theorem pairAbsorbSet_isAbsorbing (Λ : Measure ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (twoLocusLambdaPairChain Λ hρ).jumpChain.IsAbsorbingSet pairAbsorbSet := by
  refine RateChain.jumpChain_isAbsorbingSet fun a ha => ?_
  rw [pairRate_eq, sum_pairArgState]
  simp only [pairAbsorbSet, Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | rfl <;> simp [pairOffRate]

theorem pairArg_rate_pos (Λ : Measure ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    0 < (twoLocusLambdaPairChain Λ hρ).rate .A ∧
    0 < (twoLocusLambdaPairChain Λ hρ).rate .B ∧
    0 < (twoLocusLambdaPairChain Λ hρ).rate .C ∧
    0 < (twoLocusLambdaPairChain Λ hρ).rate .D := by
  have h22 := lambdaRate_nonneg (Λ := Λ) 2 2
  have h32 := lambdaRate_nonneg (Λ := Λ) 3 2
  have h33 := lambdaRate_nonneg (Λ := Λ) 3 3
  have h42 := lambdaRate_nonneg (Λ := Λ) 4 2
  have h43 := lambdaRate_nonneg (Λ := Λ) 4 3
  have h44 := lambdaRate_nonneg (Λ := Λ) 4 4
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (rw [pairRate_eq, sum_pairArgState]; simp only [pairOffRate]; linarith)

theorem pairArg_reaches (Λ : Measure ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (twoLocusLambdaPairChain Λ hρ).jumpChain.Reaches pairAbsorbSet := by
  obtain ⟨hA, hB, hC, hD⟩ := pairArg_rate_pos Λ hρ
  intro x
  cases x with
  | same =>
    exact ⟨0, .same, by simp [pairAbsorbSet], by simp [FinChain.stepN_zero]⟩
  | diff =>
    exact ⟨0, .diff, by simp [pairAbsorbSet], by simp [FinChain.stepN_zero]⟩
  | A =>
    refine ⟨1, .diff, by simp [pairAbsorbSet], ?_⟩
    rw [FinChain.stepN_one, RateChain.jumpChain_P_of_ne hA.ne' (by decide)]
    exact div_pos (by simp [twoLocusLambdaPairChain, pairArgQ, pairOffRate]) hA
  | B =>
    refine ⟨1, .diff, by simp [pairAbsorbSet], ?_⟩
    rw [FinChain.stepN_one, RateChain.jumpChain_P_of_ne hB.ne' (by decide)]
    exact div_pos (by simp [twoLocusLambdaPairChain, pairArgQ, pairOffRate]) hB
  | C =>
    refine ⟨1, .diff, by simp [pairAbsorbSet], ?_⟩
    rw [FinChain.stepN_one, RateChain.jumpChain_P_of_ne hC.ne' (by decide)]
    exact div_pos (by simp [twoLocusLambdaPairChain, pairArgQ, pairOffRate]) hC
  | D =>
    refine ⟨1, .diff, by simp [pairAbsorbSet], ?_⟩
    rw [FinChain.stepN_one, RateChain.jumpChain_P_of_ne hD.ne' (by decide)]
    exact div_pos (by simp [twoLocusLambdaPairChain, pairArgQ, pairOffRate]) hD

private theorem jumpChain_isHarmonic_of_Q_zero (Λ : Measure ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ)
    {h : PairArgState → ℝ}
    (hQ : ∀ x, ∑ y, (twoLocusLambdaPairChain Λ hρ).Q x y * h y = 0) :
    (twoLocusLambdaPairChain Λ hρ).jumpChain.IsHarmonic h := by
  funext x
  change ∑ y, (twoLocusLambdaPairChain Λ hρ).jumpMatrix x y * h y = h x
  by_cases hx : (twoLocusLambdaPairChain Λ hρ).rate x = 0
  · simp [RateChain.jumpMatrix, hx]
  · rw [RateChain.sum_jumpMatrix_mul _ hx h, hQ x, zero_div, add_zero]

private theorem hit_same_eq_of_harmonic (Λ : Measure ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ)
    {h : PairArgState → ℝ} (hsame : h .same = 1) (hdiff : h .diff = 0)
    (hQ : ∀ x, ∑ y, (twoLocusLambdaPairChain Λ hρ).Q x y * h y = 0) :
    ((twoLocusLambdaPairChain Λ hρ).jumpChain.pathLaw .A).real {ω | ∃ n, ω n = .same} =
      h .A := by
  have hAbs := pairAbsorbSet_isAbsorbing Λ hρ
  have hSame : (twoLocusLambdaPairChain Λ hρ).jumpChain.IsAbsorbing .same :=
    hAbs .same (by simp [pairAbsorbSet])
  rw [FinChain.pathLaw_hit_eq_absorbProb hSame .A]
  have habs := FinChain.absorbProb_eq_of_isHarmonic hAbs (pairArg_reaches Λ hρ)
    (a := .same) (by simp [pairAbsorbSet]) (jumpChain_isHarmonic_of_Q_zero Λ hρ hQ) hsame
    (fun b hb hba => by
      simp only [pairAbsorbSet, Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with rfl | rfl
      · exact absurd rfl hba
      · exact hdiff)
  exact congrFun habs .A

/-- Closed-form two-locus Kingman (`Λ = δ_0`) haplotype pair agreement at `θ_A = θ_B = 1`:
`h_0(ρ) = (ρ² + 20ρ + 80) / (4(ρ + 4)(ρ + 15))`. -/
noncomputable def kingmanTwoLocusPairProb (ρ : ℝ) : ℝ :=
  (ρ ^ 2 + 20 * ρ + 80) / (4 * (ρ + 4) * (ρ + 15))

/-- Exact hitting probability of `same` from `A` for the Kingman-component (`Λ = δ_0`) two-locus
`Λ`-ARG pair chain. -/
theorem twoLocusLambdaPair_diracZero_hit (ρ : ℝ) (hρ : 0 ≤ ρ) :
    ((twoLocusLambdaPairChain (Measure.dirac 0) hρ).jumpChain.pathLaw .A).real
        {ω | ∃ n, ω n = .same} = kingmanTwoLocusPairProb ρ := by
  have hD : 4 * (ρ + 4) * (ρ + 15) ≠ 0 := by positivity
  let hA : ℝ := (ρ ^ 2 + 20 * ρ + 80) / (4 * (ρ + 4) * (ρ + 15))
  let hB : ℝ := (ρ ^ 2 + 19 * ρ + 64) / (4 * (ρ + 4) * (ρ + 15))
  let hC : ℝ := (ρ ^ 2 + 19 * ρ + 62) / (4 * (ρ + 4) * (ρ + 15))
  let h : PairArgState → ℝ
    | .same => 1
    | .diff => 0
    | .A => hA
    | .B => hB
    | .C => hC
    | .D => 1 / 2
  have h0m : (0 : ℝ) ∈ Set.Icc 0 1 := by norm_num
  have h22 : lambdaRate (Measure.dirac (0 : ℝ)) 2 2 = 1 := by
    rw [lambdaRate_dirac_of_mem h0m]; norm_num
  have h32 : lambdaRate (Measure.dirac (0 : ℝ)) 3 2 = 1 := by
    rw [lambdaRate_dirac_of_mem h0m]; norm_num
  have h33 : lambdaRate (Measure.dirac (0 : ℝ)) 3 3 = 0 := by
    rw [lambdaRate_dirac_of_mem h0m]; norm_num
  have h42 : lambdaRate (Measure.dirac (0 : ℝ)) 4 2 = 1 := by
    rw [lambdaRate_dirac_of_mem h0m]; norm_num
  have h43 : lambdaRate (Measure.dirac (0 : ℝ)) 4 3 = 0 := by
    rw [lambdaRate_dirac_of_mem h0m]; norm_num
  have h44 : lambdaRate (Measure.dirac (0 : ℝ)) 4 4 = 0 := by
    rw [lambdaRate_dirac_of_mem h0m]; norm_num
  have hQ : ∀ x, ∑ y, (twoLocusLambdaPairChain (Measure.dirac 0) hρ).Q x y * h y = 0 := by
    intro x
    rw [sum_pairArgState]
    cases x with
    | same => simp [twoLocusLambdaPairChain, pairArgQ, pairOffRate]
    | diff => simp [twoLocusLambdaPairChain, pairArgQ, pairOffRate]
    | D =>
      simp only [twoLocusLambdaPairChain, pairArgQ, sum_pairArgState, pairOffRate, h, h22,
        ↓reduceIte, reduceCtorEq]
      norm_num
    | A =>
      simp only [twoLocusLambdaPairChain, pairArgQ, sum_pairArgState, pairOffRate, h, h22,
        ↓reduceIte, reduceCtorEq]
      dsimp only [hA, hB]
      field_simp [hD]
      ring
    | B =>
      simp only [twoLocusLambdaPairChain, pairArgQ, sum_pairArgState, pairOffRate, h, h32, h33,
        ↓reduceIte, reduceCtorEq]
      dsimp only [hA, hB, hC]
      field_simp [hD]
      ring
    | C =>
      simp only [twoLocusLambdaPairChain, pairArgQ, sum_pairArgState, pairOffRate, h, h42, h43, h44,
        ↓reduceIte, reduceCtorEq]
      dsimp only [hB, hC]
      field_simp [hD]
      ring
  exact hit_same_eq_of_harmonic (Measure.dirac 0) hρ rfl rfl hQ

/-- Closed-form two-locus `Λ = δ_{1/2}` ARG haplotype pair agreement at `θ_A = θ_B = 1`:
`h_{1/2}(ρ) = (4ρ² + 53ρ + 152) / (15ρ² + 178ρ + 456)`. -/
noncomputable def halfAtomTwoLocusPairProb (ρ : ℝ) : ℝ :=
  (4 * ρ ^ 2 + 53 * ρ + 152) / (15 * ρ ^ 2 + 178 * ρ + 456)

/-- Exact hitting probability of `same` from `A` for the genuine partial multiple-merger
`Λ = δ_{1/2}` two-locus `Λ`-ARG pair chain. -/
theorem twoLocusLambdaPair_diracHalf_hit (ρ : ℝ) (hρ : 0 ≤ ρ) :
    ((twoLocusLambdaPairChain (Measure.dirac (1 / 2 : ℝ)) hρ).jumpChain.pathLaw .A).real
        {ω | ∃ n, ω n = .same} = halfAtomTwoLocusPairProb ρ := by
  have hD : 15 * ρ ^ 2 + 178 * ρ + 456 ≠ 0 := by positivity
  let hA : ℝ := (4 * ρ ^ 2 + 53 * ρ + 152) / (15 * ρ ^ 2 + 178 * ρ + 456)
  let hB : ℝ := (4 * ρ ^ 2 + 50 * ρ + 133) / (15 * ρ ^ 2 + 178 * ρ + 456)
  let hC : ℝ := (4 * ρ ^ 2 + 48 * ρ + 124) / (15 * ρ ^ 2 + 178 * ρ + 456)
  let h : PairArgState → ℝ
    | .same => 1
    | .diff => 0
    | .A => hA
    | .B => hB
    | .C => hC
    | .D => 1 / 2
  have hhm : (1 / 2 : ℝ) ∈ Set.Icc 0 1 := by norm_num
  have h22 : lambdaRate (Measure.dirac (1 / 2 : ℝ)) 2 2 = 1 := by
    rw [lambdaRate_dirac_of_mem hhm]; norm_num
  have h32 : lambdaRate (Measure.dirac (1 / 2 : ℝ)) 3 2 = 1 / 2 := by
    rw [lambdaRate_dirac_of_mem hhm]; norm_num
  have h33 : lambdaRate (Measure.dirac (1 / 2 : ℝ)) 3 3 = 1 / 2 := by
    rw [lambdaRate_dirac_of_mem hhm]; norm_num
  have h42 : lambdaRate (Measure.dirac (1 / 2 : ℝ)) 4 2 = 1 / 4 := by
    rw [lambdaRate_dirac_of_mem hhm]; norm_num
  have h43 : lambdaRate (Measure.dirac (1 / 2 : ℝ)) 4 3 = 1 / 4 := by
    rw [lambdaRate_dirac_of_mem hhm]; norm_num
  have h44 : lambdaRate (Measure.dirac (1 / 2 : ℝ)) 4 4 = 1 / 4 := by
    rw [lambdaRate_dirac_of_mem hhm]; norm_num
  have hQ : ∀ x, ∑ y, (twoLocusLambdaPairChain (Measure.dirac (1 / 2 : ℝ)) hρ).Q x y * h y = 0 := by
    intro x
    rw [sum_pairArgState]
    cases x with
    | same => simp [twoLocusLambdaPairChain, pairArgQ, pairOffRate]
    | diff => simp [twoLocusLambdaPairChain, pairArgQ, pairOffRate]
    | D =>
      simp only [twoLocusLambdaPairChain, pairArgQ, sum_pairArgState, pairOffRate, h, h22,
        ↓reduceIte, reduceCtorEq]
      norm_num
    | A =>
      simp only [twoLocusLambdaPairChain, pairArgQ, sum_pairArgState, pairOffRate, h, h22,
        ↓reduceIte, reduceCtorEq]
      dsimp only [hA, hB]
      field_simp [hD]
      ring
    | B =>
      simp only [twoLocusLambdaPairChain, pairArgQ, sum_pairArgState, pairOffRate, h, h32, h33,
        ↓reduceIte, reduceCtorEq]
      dsimp only [hA, hB, hC]
      field_simp [hD]
      ring
    | C =>
      simp only [twoLocusLambdaPairChain, pairArgQ, sum_pairArgState, pairOffRate, h, h42, h43, h44,
        ↓reduceIte, reduceCtorEq]
      dsimp only [hB, hC]
      field_simp [hD]
      ring
  exact hit_same_eq_of_harmonic (Measure.dirac (1 / 2 : ℝ)) hρ rfl rfl hQ

theorem kingmanTwoLocusPairProb_lt_esf {ρ : ℝ} (hρ : 0 < ρ) :
    kingmanTwoLocusPairProb ρ < 1 / 3 := by
  unfold kingmanTwoLocusPairProb
  have hpos : 0 < 4 * (ρ + 4) * (ρ + 15) := by positivity
  rw [div_lt_div_iff₀ hpos (by norm_num)]
  nlinarith

theorem halfAtomTwoLocusPairProb_lt_esf {ρ : ℝ} (hρ : 0 < ρ) :
    halfAtomTwoLocusPairProb ρ < 1 / 3 := by
  unfold halfAtomTwoLocusPairProb
  have hpos : 0 < 15 * ρ ^ 2 + 178 * ρ + 456 := by positivity
  rw [div_lt_div_iff₀ hpos (by norm_num)]
  nlinarith

end TwoLocusLambdaPairChain

section TwoLocusStarThreeSample

/-- Clock tuple `(T_star, (mA₁, mA₂, mA₃), (mB₁, mB₂, mB₃))` for a two-locus `Λ = δ_1` star-ARG
on `n = 3` haplotypes with simultaneous star merger `T_star ~ Exp(1)`, locus-`A` mutation clocks
`Exp(θ_A / 2)`, and locus-`B` mutation clocks `Exp(θ_B / 2)`. Because a simultaneous star merger
collapses all ancestral lineages at once, recombination splits before `T_star` leave the number of
active `A`-lineages (`3`) and `B`-lineages (`3`) unchanged for every recombination rate `ρ ≥ 0`. -/
abbrev TwoLocusStarClocks := ℝ × ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ))

noncomputable def twoLocusStarClockLaw (θA θB : ℝ) : Measure TwoLocusStarClocks :=
  (expMeasure 1).prod
    (((expMeasure (θA / 2)).prod ((expMeasure (θA / 2)).prod (expMeasure (θA / 2)))).prod
      ((expMeasure (θB / 2)).prod ((expMeasure (θB / 2)).prod (expMeasure (θB / 2)))))

/-- Joint haplotype allelic partition of the three-sample two-locus star-ARG: haplotype `i`
carries a fresh allele iff a mutation arrives at locus `A` or locus `B` on lineage `i` before the
simultaneous star merger `T_star`. -/
noncomputable def twoLocusStarHaplotypePartition (p : TwoLocusStarClocks) : State :=
  freshPartition ![
    decide (p.2.1.1 ≤ p.1 ∨ p.2.2.1 ≤ p.1),
    decide (p.2.1.2.1 ≤ p.1 ∨ p.2.2.2.1 ≤ p.1),
    decide (p.2.1.2.2 ≤ p.1 ∨ p.2.2.2.2 ≤ p.1)]

private theorem twoLocusStar_sameTriple_iff (p : TwoLocusStarClocks) :
    sameTriple (twoLocusStarHaplotypePartition p) ↔
      (p.1 < p.2.1.1 ∧ p.1 < p.2.1.2.1 ∧ p.1 < p.2.1.2.2) ∧
      (p.1 < p.2.2.1 ∧ p.1 < p.2.2.2.1 ∧ p.1 < p.2.2.2.2) := by
  simp [twoLocusStarHaplotypePartition, freshPartition_triple_iff, not_le]
  tauto

/-- The single-locus genealogy finite-dimensional distributions of `twoLocusStarClockLaw` coincide
with the `Λ = δ_1` star partition chain `(lambdaPartitionChain (Fin 3) (Measure.dirac 1)).fdd`. -/
theorem twoLocusStar_genealogy_fdd {θA θB : ℝ} (hA : 0 < θA) (hB : 0 < θB)
    {k : ℕ} (t : Fin k → ℝ) (ht : Monotone t) (h0 : ∀ i, 0 ≤ t i) :
    (twoLocusStarClockLaw θA θB).map (fun p i => starFinitePartition
      (⊥ : Finpartition (Finset.univ : Finset (Fin 3))) p.1 (t i)) =
      (lambdaPartitionChain (Fin 3) (Measure.dirac 1)).fdd ⊥ t := by
  let _ : IsProbabilityMeasure (expMeasure (θA / 2)) :=
    isProbabilityMeasure_expMeasure (by linarith)
  let _ : IsProbabilityMeasure (expMeasure (θB / 2)) :=
    isProbabilityMeasure_expMeasure (by linarith)
  let f := fun c : ℝ => fun i => starFinitePartition
    (⊥ : Finpartition (Finset.univ : Finset (Fin 3))) c (t i)
  have hf : Measurable f :=
    measurable_pi_iff.mpr fun i => measurable_starFinitePartition _ (t i)
  change (twoLocusStarClockLaw θA θB).map (f ∘ Prod.fst) = _
  rw [← Measure.map_map hf measurable_fst, twoLocusStarClockLaw, Measure.map_fst_prod]
  simp only [measure_univ, one_smul]
  exact starFinitePartition_map_fdd _ t ht h0

private theorem tripleExpTail {r : ℝ} (hr : 0 < r) {t : ℝ} (ht : 0 ≤ t) :
    ((expMeasure r).prod ((expMeasure r).prod (expMeasure r)))
      (Ioi t ×ˢ (Ioi t ×ˢ Ioi t)) = expMeasure (3 * r) (Ioi t) := by
  let _ : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  rw [Measure.prod_prod, Measure.prod_prod,
    Rhone.Probability.expMeasure_Ioi hr ht,
    Rhone.Probability.expMeasure_Ioi (by linarith : 0 < 3 * r) ht,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  congr 1
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

/-- Exact probability that all three sampled haplotypes are identical under the two-locus
`Λ = δ_1` star-ARG at mutation rates `θ_A, θ_B > 0`: equals `1 / (1 + 3(θ_A + θ_B)/2)`. -/
theorem twoLocusStar_sameTriple_prob {θA θB : ℝ} (hA : 0 < θA) (hB : 0 < θB) :
    twoLocusStarClockLaw θA θB {p | sameTriple (twoLocusStarHaplotypePartition p)} =
      ENNReal.ofReal (1 / (1 + 3 * (θA + θB) / 2)) := by
  let _ : IsProbabilityMeasure (expMeasure (θA / 2)) :=
    isProbabilityMeasure_expMeasure (by linarith)
  let _ : IsProbabilityMeasure (expMeasure (θB / 2)) :=
    isProbabilityMeasure_expMeasure (by linarith)
  let _ : IsProbabilityMeasure (expMeasure (3 * (θA + θB) / 2)) :=
    isProbabilityMeasure_expMeasure (by linarith)
  let S : Set TwoLocusStarClocks :=
    {p | (p.1 < p.2.1.1 ∧ p.1 < p.2.1.2.1 ∧ p.1 < p.2.1.2.2) ∧
         (p.1 < p.2.2.1 ∧ p.1 < p.2.2.2.1 ∧ p.1 < p.2.2.2.2)}
  let T : Set (ℝ × ℝ) := {p | p.1 < p.2}
  have hS : MeasurableSet S := by
    have mA : Measurable (fun p : TwoLocusStarClocks => p.2.1) :=
      measurable_fst.comp measurable_snd
    have mB : Measurable (fun p : TwoLocusStarClocks => p.2.2) :=
      measurable_snd.comp measurable_snd
    refine ((measurableSet_lt measurable_fst (measurable_fst.comp mA)).inter
      ((measurableSet_lt measurable_fst (measurable_fst.comp (measurable_snd.comp mA))).inter
        (measurableSet_lt measurable_fst
          (measurable_snd.comp (measurable_snd.comp mA))))).inter ?_
    exact (measurableSet_lt measurable_fst (measurable_fst.comp mB)).inter
      ((measurableSet_lt measurable_fst (measurable_fst.comp (measurable_snd.comp mB))).inter
        (measurableSet_lt measurable_fst (measurable_snd.comp (measurable_snd.comp mB))))
  have hT : MeasurableSet T := measurableSet_lt measurable_fst measurable_snd
  have heq : {p | sameTriple (twoLocusStarHaplotypePartition p)} = S := by
    ext p; exact twoLocusStar_sameTriple_iff p
  rw [heq, twoLocusStarClockLaw, Measure.prod_apply hS]
  have hSsec (t : ℝ) : (Prod.mk t) ⁻¹' S =
      (Ioi t ×ˢ (Ioi t ×ˢ Ioi t)) ×ˢ (Ioi t ×ˢ (Ioi t ×ˢ Ioi t)) := by
    ext p; rfl
  have hTsec (t : ℝ) : (Prod.mk t) ⁻¹' T = Ioi t := by ext p; rfl
  calc
    _ = ∫⁻ t, expMeasure (3 * (θA + θB) / 2) ((Prod.mk t) ⁻¹' T) ∂expMeasure 1 := by
      apply lintegral_congr_ae
      filter_upwards [ContinuousTimeGenealogy.ae_nonneg_expMeasure (r := 1) (by norm_num)] with t ht
      rw [hSsec, hTsec, Measure.prod_prod,
        tripleExpTail (by linarith : 0 < θA / 2) ht,
        tripleExpTail (by linarith : 0 < θB / 2) ht,
        Rhone.Probability.expMeasure_Ioi (by linarith : 0 < 3 * (θA / 2)) ht,
        Rhone.Probability.expMeasure_Ioi (by linarith : 0 < 3 * (θB / 2)) ht,
        Rhone.Probability.expMeasure_Ioi (by linarith : 0 < 3 * (θA + θB) / 2) ht,
        ← ENNReal.ofReal_mul (Real.exp_pos _).le]
      congr 1
      rw [← Real.exp_add]
      congr 1
      ring
    _ = ((expMeasure 1).prod (expMeasure (3 * (θA + θB) / 2))) T := by rw [Measure.prod_apply hT]
    _ = ENNReal.ofReal (1 / (1 + 3 * (θA + θB) / 2)) := by
      unfold T
      rw [ContinuousTimeGenealogy.prob_first_mark_A (rA := 1) (rB := 3 * (θA + θB) / 2)
        one_pos (by linarith)]

/-- At `θ_A = θ_B = 1/2` (`θ_A + θ_B = 1`), the two-locus `Λ = δ_1` star-ARG yields joint
haplotype triple agreement `2/5 ≠ 1/3 = esf 1 (indiscrete 3)`. -/
theorem twoLocusStar_unitSum_sameTriple :
    (twoLocusStarClockLaw (1 / 2) (1 / 2)
      {p | sameTriple (twoLocusStarHaplotypePartition p)}).toReal = 2 / 5 := by
  rw [twoLocusStar_sameTriple_prob (by norm_num) (by norm_num),
    ENNReal.toReal_ofReal (by norm_num)]
  norm_num

end TwoLocusStarThreeSample

/-- **Main refutation theorem (Ewens sampling formula for multilocus `Λ`-coalescents)**:
Refutes universal joint-haplotype `Ewens(θ_A + θ_B)` for two-locus `Λ`-coalescents under both
interpretations:
1. (`Λ = δ_0`, Kingman component): for every `ρ > 0`, the exact pair haplotype
   agreement `h_0(ρ) = (ρ² + 20ρ + 80) / (4(ρ + 4)(ρ + 15)) < 1/3 = esf (1 + 1) (indiscrete 2)`,
   with `h_0(2) = 31/102`.
2. (`Λ = δ_{1/2}`, genuine multiple mergers with recombination): for every
   `ρ > 0`, `h_{1/2}(ρ) = (4ρ² + 53ρ + 152) / (15ρ² + 178ρ + 456)` is strictly less than
   `1/3 = esf (1 + 1) (indiscrete 2)`, with `h_{1/2}(2) = 137/436`.
3. (`Λ = δ_1`, two-locus star-ARG, `n = 3`, `θ_A = θ_B = 1/2`, any `ρ ≥ 0`):
   joint haplotype triple agreement is `2/5 ≠ 1/3 = esf (1/2 + 1/2) (indiscrete 3)`, and no
   Ewens parameter `θ' ≥ 0` fits both pair agreement `1/2` and triple agreement `2/5`
   (`θ`-free defect `1/15 ≠ 0`). -/
theorem lambdaMultilocus_ewens_refutation :
    (∀ ρ : ℝ, (hρ : 0 < ρ) →
      ((twoLocusLambdaPairChain (Measure.dirac 0) hρ.le).jumpChain.pathLaw .A).real
          {ω | ∃ n, ω n = .same} ≠ esf (1 + 1 : ℝ) (Nat.Partition.indiscrete 2) ∧
      ((twoLocusLambdaPairChain (Measure.dirac (1 / 2 : ℝ)) hρ.le).jumpChain.pathLaw .A).real
          {ω | ∃ n, ω n = .same} ≠ esf (1 + 1 : ℝ) (Nat.Partition.indiscrete 2)) ∧
    ((twoLocusLambdaPairChain (Measure.dirac 0) (by norm_num : (0 : ℝ) ≤ 2)).jumpChain.pathLaw
        .A).real {ω | ∃ n, ω n = .same} = 31 / 102 ∧
    ((twoLocusLambdaPairChain (Measure.dirac (1 / 2 : ℝ))
        (by norm_num : (0 : ℝ) ≤ 2)).jumpChain.pathLaw .A).real {ω | ∃ n, ω n = .same} =
      137 / 436 ∧
    (twoLocusStarClockLaw (1 / 2) (1 / 2)
      {p | sameTriple (twoLocusStarHaplotypePartition p)}).toReal = 2 / 5 ∧
    (twoLocusStarClockLaw (1 / 2) (1 / 2)
      {p | sameTriple (twoLocusStarHaplotypePartition p)}).toReal ≠
        esf (1 / 2 + 1 / 2 : ℝ) (Nat.Partition.indiscrete 3) ∧
    (¬ ∃ θ' : ℝ, 0 ≤ θ' ∧
      (1 / 2 : ℝ) = 1 / (1 + θ') ∧
      (2 / 5 : ℝ) = 1 / (1 + θ') * (2 / (2 + θ'))) := by
  have hesf2 : esf (1 + 1 : ℝ) (Nat.Partition.indiscrete 2) = 1 / 3 := by
    unfold esf Rhone.Combinatorics.partWeight
    rw [Nat.Partition.indiscrete_parts (by decide)]
    simp only [Multiset.card_singleton, Multiset.prod_singleton, Multiset.toFinset_singleton,
      Finset.prod_singleton, Multiset.count_singleton_self, ascPochhammer_succ_eval,
      ascPochhammer_zero, Polynomial.eval_one]
    norm_num
  have hesf3 : esf (1 / 2 + 1 / 2 : ℝ) (Nat.Partition.indiscrete 3) = 1 / 3 := by
    unfold esf Rhone.Combinatorics.partWeight
    rw [Nat.Partition.indiscrete_parts (by decide)]
    simp only [Multiset.card_singleton, Multiset.prod_singleton, Multiset.toFinset_singleton,
      Finset.prod_singleton, Multiset.count_singleton_self, ascPochhammer_succ_eval,
      ascPochhammer_zero, Polynomial.eval_one]
    norm_num
  refine ⟨fun ρ hρ => ?_, ?_, ?_, twoLocusStar_unitSum_sameTriple, ?_, ?_⟩
  · rw [twoLocusLambdaPair_diracZero_hit ρ hρ.le, twoLocusLambdaPair_diracHalf_hit ρ hρ.le, hesf2]
    exact ⟨(kingmanTwoLocusPairProb_lt_esf hρ).ne, (halfAtomTwoLocusPairProb_lt_esf hρ).ne⟩
  · rw [twoLocusLambdaPair_diracZero_hit 2 (by norm_num)]
    unfold kingmanTwoLocusPairProb
    norm_num
  · rw [twoLocusLambdaPair_diracHalf_hit 2 (by norm_num)]
    unfold halfAtomTwoLocusPairProb
    norm_num
  · rw [twoLocusStar_unitSum_sameTriple, hesf3]
    norm_num
  · rintro ⟨θ', hθ', h2, h3⟩
    rw [ewens_three_from_pair θ' hθ', ← h2] at h3
    norm_num at h3

end Rhone.Coalescent.LambdaMultilocusEwens
