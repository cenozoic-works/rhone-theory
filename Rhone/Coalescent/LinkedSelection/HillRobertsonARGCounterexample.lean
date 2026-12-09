/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.TwoLocus.NeutralFixationWeights
public import Rhone.Diffusion.TwoLocus.HillRobertson

/-! # Obstruction to Hill–Robertson fixation formulas on the neutral ARG

A neutral ancestral recombination graph carries no selection (`σ = 0`). Across complete linkage
(`ρ = 0`), positive recombination (`ρ > 0`), and multi-locus neutral backgrounds (`Fin 2 × Fin 4`),
the focal-allele fixation probability equals its initial frequency `p` (independent of any rival
background frequency `q - p`, hence showing zero interference) and is strictly smaller than the
transcribed Hill–Robertson formula `hillRobertsonFixation σ p q` for every `σ > 0` and
`0 < p ≤ q < 1`. At positive recombination `ρ > 0`, the focal haplotype fixation weight drops
strictly below `p`.

Source: durrett2008, sec. 8.3, Thms. 8.14–8.15, eqs. (8.11)–(8.12), pp. 334–336. -/

@[expose] public section

namespace Rhone.Coalescent

open Diffusion Finset MeasureTheory MvPolynomial
open scoped NNReal

/-- For every `σ > 0` and `0 < p ≤ q < 1`, the neutral fixation probability `p` is strictly
smaller than the equal-effect Hill–Robertson fixation value `hillRobertsonFixation σ p q`. -/
theorem neutral_lt_hillRobertsonFixation {σ p q : ℝ}
    (hσ : 0 < σ) (hp : 0 < p) (hpq : p ≤ q) (hq1 : q < 1) :
    p < hillRobertsonFixation σ p q := by
  have hq : 0 < q := lt_of_lt_of_le hp hpq
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hneg : -(2 * σ) < 0 := neg_neg_of_pos (by positivity)
  have hconv := strictConvexOn_exp.2 (x := 0) (Set.mem_univ _) (y := -(2 * σ))
    (Set.mem_univ _) (ne_of_gt hneg) h1q hq (sub_add_cancel 1 q)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hconv
  have harg : q * -(2 * σ) = -(2 * σ * q) := by ring
  rw [harg] at hconv
  have hden : 0 < 1 - Real.exp (-(2 * σ)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr hneg)
  have hq_lt : q < kimuraFixationFn σ q := by
    rw [kimuraFixationFn_of_ne hσ.ne', kimuraFixation]
    exact (lt_div_iff₀ hden).2 (by linarith only [hconv])
  rw [hillRobertsonFixation, ite_eq_right hq.ne']
  have hmul : p / q * q < p / q * kimuraFixationFn σ q :=
    mul_lt_mul_of_pos_left hq_lt (div_pos hp hq)
  rwa [div_mul_cancel₀ _ hq.ne'] at hmul

/-- Three-type complete-linkage initial gamete frequency vector on `Fin 2 × Fin 2`:
`(0,0) = 1 - q` (`ab`), `(1,0) = p` (`Ab`, focal), `(0,1) = q - p` (`aB`, rival), `(1,1) = 0`. -/
def threeTypeVec (p q : ℝ) : Fin 2 × Fin 2 → ℝ
  | (0, 0) => 1 - q
  | (1, 0) => p
  | (0, 1) => q - p
  | (1, 1) => 0

/-- The three-type gamete vector lies in `gameteSimplex 2 2` for `0 ≤ p ≤ q ≤ 1`. -/
def threeTypeSimplex {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ 1) :
    gameteSimplex 2 2 :=
  ⟨threeTypeVec p q, by
    refine ⟨fun g => ?_, ?_⟩
    · rcases g with ⟨a, b⟩
      fin_cases a <;> fin_cases b <;> simp [threeTypeVec] <;> linarith
    · rw [Fintype.sum_prod_type]
      simp [Fin.sum_univ_two, threeTypeVec]⟩

theorem eval_margA_threeTypeSimplex {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ 1) :
    eval (threeTypeSimplex hp hpq hq).val (margA (KB := 2) 1) = p := by
  simp [margA, threeTypeSimplex, threeTypeVec, Fin.sum_univ_two]

theorem eval_margB_threeTypeSimplex {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ 1) :
    eval (threeTypeSimplex hp hpq hq).val (margB (KA := 2) 0) = 1 - q + p := by
  simp [margB, threeTypeSimplex, threeTypeVec, Fin.sum_univ_two]

/-- Neutral ARG obstruction (`selection` regime, `ρ = 0`): focal fixation equals `p`,
shows zero interference from the linked rival `q - p`, and lies strictly below
`hillRobertsonFixation σ p q` for every `σ > 0` and `0 < p ≤ q < 1`. -/
theorem neutral_arg_selection_ne_hillRobertson
    {p q σ : ℝ} (hp : 0 < p) (hpq : p ≤ q) (hq1 : q < 1) (hσ : 0 < σ)
    {πA πB : Fin 2 → ℝ} (hπA0 : ∀ i, 0 ≤ πA i) (hπB0 : ∀ j, 0 ≤ πB j)
    (hπA : ∑ i, πA i = 1) (hπB : ∑ j, πB j = 1)
    {P : Measure C(ℝ≥0, Fin 2 × Fin 2 → ℝ)}
    (hP : IsTwoLocusProcessLaw 0 0 0 πA πB 0 0
      (Measure.dirac (threeTypeSimplex hp.le hpq hq1.le)) P) :
    P.real (twoLocusEventuallyInAlleleFace (twoLocusFixedAFace 1)) = p ∧
      P.real (twoLocusEventuallyInAlleleFace (twoLocusFixedAFace 1)) <
        hillRobertsonFixation σ p q := by
  have hfix : P.real (twoLocusEventuallyInAlleleFace (twoLocusFixedAFace 1)) = p := by
    rw [hP.neutral_fixedAFace_weight le_rfl le_rfl hπA0 hπB0 hπA hπB 1,
      integral_dirac, eval_margA_threeTypeSimplex]
  exact ⟨hfix, by rw [hfix]; exact neutral_lt_hillRobertsonFixation hσ hp hpq hq1⟩

/-- Constructive Hill–Robertson counterexample for the ARG with selection at `p = 1/4`, `q = 1/2`,
`σ = 2`: neutral ARG fixation is `1/4 < 2/5 < hillRobertsonFixation 2 (1/4) (1/2)`. -/
theorem exists_neutral_arg_selection_counterexample :
    let x := threeTypeSimplex (p := 1 / 4) (q := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num)
    ∃ P : Measure C(ℝ≥0, Fin 2 × Fin 2 → ℝ),
      IsTwoLocusProcessLaw 0 0 0 (fun _ => 1 / 2) (fun _ => 1 / 2) 0 0 (Measure.dirac x) P ∧
        P.real (twoLocusEventuallyInAlleleFace (twoLocusFixedAFace 1)) = 1 / 4 ∧
        P.real (twoLocusEventuallyInAlleleFace (twoLocusFixedAFace 1)) <
          hillRobertsonFixation 2 (1 / 4) (1 / 2) := by
  intro x
  have hpi0 : ∀ i : Fin 2, (0 : ℝ) ≤ 1 / 2 := fun _ => by norm_num
  have hpi1 : ∑ _i : Fin 2, (1 / 2 : ℝ) = 1 := by
    rw [Fin.sum_univ_two]
    norm_num
  obtain ⟨κ, _, hκ⟩ := twoLocus_processPathKernel_exists
    le_rfl le_rfl le_rfl hpi0 hpi0 hpi1 hpi1 (0 : Fin 2) 0
  have hres := neutral_arg_selection_ne_hillRobertson (p := 1 / 4) (q := 1 / 2) (σ := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hpi0 hpi0 hpi1 hpi1 (hκ x)
  exact ⟨κ x, hκ x, hres.1, hres.2⟩

/-- Neutral ARG obstruction (`recombination` regime, `ρ > 0`): focal allele fixation stays `p`,
while positive recombination breaks up the focal haplotype `(1, 0)` and strictly lowers its
fixation probability to `(2 * p + ρ * (p * (1 - q + p))) / (2 + ρ) < p < hillRobertsonFixation`. -/
theorem neutral_arg_recombination_ne_hillRobertson
    {p q σ ρ : ℝ} (hp : 0 < p) (hpq : p < q) (hq1 : q < 1) (hσ : 0 < σ) (hρ : 0 < ρ)
    {πA πB : Fin 2 → ℝ} (hπA0 : ∀ i, 0 ≤ πA i) (hπB0 : ∀ j, 0 ≤ πB j)
    (hπA : ∑ i, πA i = 1) (hπB : ∑ j, πB j = 1)
    {P : Measure C(ℝ≥0, Fin 2 × Fin 2 → ℝ)}
    (hP : IsTwoLocusProcessLaw 0 0 ρ πA πB 0 0
      (Measure.dirac (threeTypeSimplex hp.le hpq.le hq1.le)) P) :
    P.real (twoLocusEventuallyInAlleleFace (twoLocusFixedAFace 1)) = p ∧
      P.real {w | twoLocusTerminalPureGamete w = (twoLocusPureGamete (1, 0)).val} =
        (2 * p + ρ * (p * (1 - q + p))) / (2 + ρ) ∧
      P.real {w | twoLocusTerminalPureGamete w = (twoLocusPureGamete (1, 0)).val} < p ∧
      p < hillRobertsonFixation σ p q := by
  have hfix : P.real (twoLocusEventuallyInAlleleFace (twoLocusFixedAFace 1)) = p := by
    rw [hP.neutral_fixedAFace_weight le_rfl hρ.le hπA0 hπB0 hπA hπB 1,
      integral_dirac, eval_margA_threeTypeSimplex]
  have hhap : P.real {w | twoLocusTerminalPureGamete w = (twoLocusPureGamete (1, 0)).val} =
      (2 * p + ρ * (p * (1 - q + p))) / (2 + ρ) := by
    rw [hP.neutral_terminalPureGamete_weight_of_point _ hρ.le hπA0 hπB0 hπA hπB (1, 0),
      eval_margA_threeTypeSimplex, eval_margB_threeTypeSimplex]
    rfl
  have hlt : (2 * p + ρ * (p * (1 - q + p))) / (2 + ρ) < p := by
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 + ρ)]
    nlinarith [mul_pos hρ (mul_pos hp (sub_pos.mpr hpq))]
  exact ⟨hfix, hhap, hhap ▸ hlt, neutral_lt_hillRobertsonFixation hσ hp hpq.le hq1⟩

/-- Constructive Hill–Robertson counterexample for the ARG with recombination at `ρ = 1`, `p = 1/4`,
`q = 1/2`, `σ = 2`: focal haplotype fixation is
`11/48 < 1/4 < hillRobertsonFixation 2 (1/4) (1/2)`. -/
theorem exists_neutral_arg_recombination_counterexample :
    let x := threeTypeSimplex (p := 1 / 4) (q := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num)
    ∃ P : Measure C(ℝ≥0, Fin 2 × Fin 2 → ℝ),
      IsTwoLocusProcessLaw 0 0 1 (fun _ => 1 / 2) (fun _ => 1 / 2) 0 0 (Measure.dirac x) P ∧
        P.real (twoLocusEventuallyInAlleleFace (twoLocusFixedAFace 1)) = 1 / 4 ∧
        P.real {w | twoLocusTerminalPureGamete w = (twoLocusPureGamete (1, 0)).val} = 11 / 48 ∧
        P.real {w | twoLocusTerminalPureGamete w = (twoLocusPureGamete (1, 0)).val} <
          hillRobertsonFixation 2 (1 / 4) (1 / 2) := by
  intro x
  have hpi0 : ∀ i : Fin 2, (0 : ℝ) ≤ 1 / 2 := fun _ => by norm_num
  have hpi1 : ∑ _i : Fin 2, (1 / 2 : ℝ) = 1 := by
    rw [Fin.sum_univ_two]
    norm_num
  obtain ⟨κ, _, hκ⟩ := twoLocus_processPathKernel_exists
    le_rfl le_rfl zero_le_one hpi0 hpi0 hpi1 hpi1 (0 : Fin 2) 0
  have hres := neutral_arg_recombination_ne_hillRobertson
    (p := 1 / 4) (q := 1 / 2) (σ := 2) (ρ := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) one_pos
    hpi0 hpi0 hpi1 hpi1 (hκ x)
  have hval : (2 * (1 / 4 : ℝ) + 1 * ((1 / 4) * (1 - 1 / 2 + 1 / 4))) / (2 + 1) = 11 / 48 := by
    norm_num
  exact ⟨κ x, hκ x, hres.1, hres.2.1.trans hval, hres.2.2.1.trans hres.2.2.2⟩

/-- Three-locus gamete vector on `Fin 2 × Fin 4` (focal locus `A/a` linked to a two-locus
background `(B/b, C/c)` encoded in `Fin 4`): `(0,0) = 1/2`, `(1,0) = 1/4`, `(0,1) = 1/8`,
`(0,2) = 1/8`. -/
noncomputable def threeLocusVec : Fin 2 × Fin 4 → ℝ
  | (0, 0) => 1 / 2
  | (1, 0) => 1 / 4
  | (0, 1) => 1 / 8
  | (0, 2) => 1 / 8
  | _ => 0

noncomputable def threeLocusSimplex : gameteSimplex 2 4 :=
  ⟨threeLocusVec, by
    refine ⟨fun g => ?_, ?_⟩
    · rcases g with ⟨a, b⟩
      fin_cases a <;> fin_cases b <;> simp [threeLocusVec]
    · rw [Fintype.sum_prod_type]
      simp [Fin.sum_univ_two, Fin.sum_univ_four, threeLocusVec]
      norm_num⟩

theorem eval_margA_threeLocusSimplex :
    eval threeLocusSimplex.val (margA (KB := 4) 1) = 1 / 4 := by
  simp [margA, threeLocusSimplex, threeLocusVec, Fin.sum_univ_four]

theorem eval_margB_threeLocusSimplex :
    eval threeLocusSimplex.val (margB (KA := 2) 0) = 3 / 4 := by
  simp [margB, threeLocusSimplex, threeLocusVec, Fin.sum_univ_two]
  norm_num

/-- Neutral ARG obstruction (`multilocus` regime, `Fin 2 × Fin 4`, `ρ > 0`): adding extra
linked loci in a neutral ARG leaves focal allele fixation equal to `1/4` and lowers focal
haplotype `(1, 0)` fixation strictly below `1/4 < hillRobertsonFixation σ (1/4) (1/2)`. -/
theorem neutral_arg_multilocus_ne_hillRobertson
    {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ)
    {πA : Fin 2 → ℝ} {πB : Fin 4 → ℝ}
    (hπA0 : ∀ i, 0 ≤ πA i) (hπB0 : ∀ j, 0 ≤ πB j)
    (hπA : ∑ i, πA i = 1) (hπB : ∑ j, πB j = 1)
    {P : Measure C(ℝ≥0, Fin 2 × Fin 4 → ℝ)}
    (hP : IsTwoLocusProcessLaw 0 0 ρ πA πB 0 0 (Measure.dirac threeLocusSimplex) P) :
    P.real (twoLocusEventuallyInAlleleFace (twoLocusFixedAFace 1)) = 1 / 4 ∧
      P.real {w | twoLocusTerminalPureGamete w = (twoLocusPureGamete (1, 0)).val} =
        (1 / 2 + ρ * (3 / 16)) / (2 + ρ) ∧
      P.real {w | twoLocusTerminalPureGamete w = (twoLocusPureGamete (1, 0)).val} < 1 / 4 ∧
      (1 / 4 : ℝ) < hillRobertsonFixation σ (1 / 4) (1 / 2) := by
  have hfix : P.real (twoLocusEventuallyInAlleleFace (twoLocusFixedAFace 1)) = 1 / 4 := by
    rw [hP.neutral_fixedAFace_weight le_rfl hρ.le hπA0 hπB0 hπA hπB 1,
      integral_dirac, eval_margA_threeLocusSimplex]
  have hhap : P.real {w | twoLocusTerminalPureGamete w = (twoLocusPureGamete (1, 0)).val} =
      (1 / 2 + ρ * (3 / 16)) / (2 + ρ) := by
    rw [hP.neutral_terminalPureGamete_weight_of_point _ hρ.le hπA0 hπB0 hπA hπB (1, 0),
      eval_margA_threeLocusSimplex, eval_margB_threeLocusSimplex]
    change (2 * (1 / 4 : ℝ) + ρ * (1 / 4 * (3 / 4))) / (2 + ρ) = _
    ring
  have hlt : (1 / 2 + ρ * (3 / 16)) / (2 + ρ) < 1 / 4 := by
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 + ρ)]
    linarith
  exact ⟨hfix, hhap, hhap ▸ hlt,
    neutral_lt_hillRobertsonFixation hσ (by norm_num) (by norm_num) (by norm_num)⟩

/-- Constructive multilocus Hill–Robertson counterexample for the ARG on `Fin 2 × Fin 4`
at `ρ = 1`, `σ = 2`: focal allele fixation is `1/4` and focal haplotype fixation is
`11/48 < 1/4 < hillRobertsonFixation 2 (1/4) (1/2)`. -/
theorem exists_neutral_arg_multilocus_counterexample :
    ∃ P : Measure C(ℝ≥0, Fin 2 × Fin 4 → ℝ),
      IsTwoLocusProcessLaw 0 0 1 (fun _ => 1 / 2) (fun _ => 1 / 4) 0 0
          (Measure.dirac threeLocusSimplex) P ∧
        P.real (twoLocusEventuallyInAlleleFace (twoLocusFixedAFace 1)) = 1 / 4 ∧
        P.real {w | twoLocusTerminalPureGamete w = (twoLocusPureGamete (1, 0)).val} = 11 / 48 ∧
        P.real {w | twoLocusTerminalPureGamete w = (twoLocusPureGamete (1, 0)).val} <
          hillRobertsonFixation 2 (1 / 4) (1 / 2) := by
  have hpiA0 : ∀ i : Fin 2, (0 : ℝ) ≤ 1 / 2 := fun _ => by norm_num
  have hpiB0 : ∀ j : Fin 4, (0 : ℝ) ≤ 1 / 4 := fun _ => by norm_num
  have hpiA1 : ∑ _i : Fin 2, (1 / 2 : ℝ) = 1 := by
    rw [Fin.sum_univ_two]
    norm_num
  have hpiB1 : ∑ _j : Fin 4, (1 / 4 : ℝ) = 1 := by
    rw [Fin.sum_univ_four]
    norm_num
  obtain ⟨κ, _, hκ⟩ := twoLocus_processPathKernel_exists
    le_rfl le_rfl zero_le_one hpiA0 hpiB0 hpiA1 hpiB1 (0 : Fin 2) 0
  have hres := neutral_arg_multilocus_ne_hillRobertson (σ := 2) (ρ := 1)
    (by norm_num) one_pos hpiA0 hpiB0 hpiA1 hpiB1 (hκ threeLocusSimplex)
  have hval : (1 / 2 + (1 : ℝ) * (3 / 16)) / (2 + 1) = 11 / 48 := by norm_num
  exact ⟨κ threeLocusSimplex, hκ threeLocusSimplex, hres.1, hres.2.1.trans hval,
    hres.2.2.1.trans hres.2.2.2⟩

end Rhone.Coalescent
