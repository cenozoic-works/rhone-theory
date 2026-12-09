/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Diffusion.TwoLocus.FixedStart
public import Rhone.Diffusion.TwoLocus.PathLawUniqueness
public import Rhone.Coalescent.TwoLocus.BudgetProcessDual
public import Rhone.MarkovChain.RateScale

/-!
# Continuous-path process duality for the two-locus haplotype diffusion and ARG

Proves existence, uniqueness, and exact finite-time moment duality on `gameteSimplex KA KB`
against the finite-budget ARG rate chain (`locusBudgetRateChain`), covering:
- Doubled pair rate (`Rhone.Diffusion.twoLocusGenerator`: pair rate 2, split rate `ρ`),
- Unit pair rate (pair rate 1, split rate `ρ / 2`, via `halfClock` and
  `RateChain.scaled (1 / 2)`),
- Common deterministic monotone clock substitution,
- Strictly positive split transition rate for `ρ > 0`,
- Neutral and mutation specialisations,
- `K`-type finite-type-space Fleming–Viot path-law duality at `KB = 1`.

Source: jenkins_song2012, sec. 3.1 Eq. (3.1), p. 9; berestycki2009, Thm 2.7 Eq. (34). -/

@[expose] public section

noncomputable section

namespace Rhone.Coalescent.TwoLocusARGProcess

open MeasureTheory ContinuousMap MvPolynomial Finset
open Rhone.Diffusion Rhone.MarkovChain Rhone.Coalescent Rhone.LinearAlgebra.Recursion
open scoped NNReal BoundedContinuousFunction Matrix

/-- Martingale-problem characterization of the neutral two-locus haplotype diffusion
law on `gameteSimplex KA KB` (`twoLocusGenerator` at `σ = 0`). -/
def IsTwoLocusNeutralLaw {KA KB : ℕ} (θA θB ρ : ℝ) (πA : Fin KA → ℝ) (πB : Fin KB → ℝ)
    (i0 : Fin KA) (x0 : gameteSimplex KA KB)
    (P : Measure C(ℝ≥0, Fin KA × Fin KB → ℝ)) : Prop :=
  IsProbabilityMeasure P ∧
  (∀ᵐ w ∂P, w 0 = (x0 : Fin KA × Fin KB → ℝ)) ∧
  (∀ᵐ w ∂P, ∀ t : ℝ≥0, w t ∈ gameteSimplex KA KB) ∧
  (∀ f : MvPolynomial (Fin KA × Fin KB) ℝ,
    ∀ s t : ℝ≥0, s ≤ t →
    ∀ (k : ℕ) (r : Fin k → ℝ≥0), (∀ j, r j ≤ s) →
    ∀ h : (Fin k → Fin KA × Fin KB → ℝ) →ᵇ ℝ,
      (∫ w, (eval (w t) f - eval (w s) f -
        ∫ u in (s : ℝ)..t, eval (w u.toNNReal)
          (twoLocusGenerator θA θB ρ πA πB i0 0 f)) *
          h (fun j => w (r j)) ∂P) = 0)

/-- Pushforward of a two-locus continuous-path law along a deterministic monotone clock `R`. -/
def twoLocusCalendarLaw {KA KB : ℕ} (R : ℝ≥0 →o ℝ≥0)
    (P : Measure C(ℝ≥0, Fin KA × Fin KB → ℝ)) :
    Measure (ℝ≥0 → Fin KA × Fin KB → ℝ) :=
  P.map (fun w t => w (R t))

/-- The half-speed clock `t ↦ t / 2`, converting the doubled pair rate (`twoLocusGenerator`, pair rate 2,
split rate `ρ`) to the unit pair rate (pair rate 1, split rate `ρ / 2`). -/
def halfClock : ℝ≥0 →o ℝ≥0 where
  toFun t := t / 2
  monotone' _ _ h := div_le_div_of_nonneg_right h (by positivity)

private theorem measurable_twoLocusCalendar {KA KB : ℕ} (R : ℝ≥0 →o ℝ≥0) :
    Measurable (fun (w : C(ℝ≥0, Fin KA × Fin KB → ℝ)) (t : ℝ≥0) => w (R t)) :=
  Measurable.of_eval fun t => ContinuousMap.measurable_eval (R t)

private theorem measurable_locusBudgetTest {KA KB A B : ℕ}
    (a : Option (LocusBudgetConfig KA KB A B)) :
    Measurable (fun x : Fin KA × Fin KB → ℝ => locusBudgetTest x a) := by
  cases a with
  | none => exact measurable_const
  | some ξ => exact (MvPolynomial.continuous_eval (sampleMonomial ξ.val)).measurable

/-- Scaling a finite `RateChain` by `c > 0` evaluates its semigroup at time `c * t`. -/
theorem scaled_semigroup {S : Type*} [Fintype S] [DecidableEq S]
    (R : RateChain S) (c : ℝ) (hc : 0 < c) (t : ℝ) :
    (R.scaled c hc).semigroup t = R.semigroup (c * t) := by
  unfold RateChain.semigroup
  have hQ : (R.scaled c hc).Q = c • R.Q := by
    ext x y
    rfl
  rw [hQ, smul_smul, mul_comm]

open Classical in
/-- Full doubled-pair-rate (`twoLocusGenerator`: pair rate 2, split rate `ρ`) continuous-path
existence, uniqueness, and ARG moment duality on `gameteSimplex KA KB`. -/
theorem existsUnique_twoLocus_arg_doublePairRate_duality
    {KA KB : ℕ} {θA θB ρ : ℝ} (hθA : 0 ≤ θA) (hθB : 0 ≤ θB) (hρ : 0 ≤ ρ)
    {πA : Fin KA → ℝ} {πB : Fin KB → ℝ}
    (hπA : ∀ i, 0 ≤ πA i) (hsA : ∑ i, πA i = 1)
    (hπB : ∀ j, 0 ≤ πB j) (hsB : ∑ j, πB j = 1)
    (i0 : Fin KA) (x0 : gameteSimplex KA KB) :
    ∃! P : Measure C(ℝ≥0, Fin KA × Fin KB → ℝ),
      IsTwoLocusNeutralLaw θA θB ρ πA πB i0 x0 P ∧
      ∀ (A B : ℕ) (t : ℝ≥0) (a : Option (LocusBudgetConfig KA KB A B)),
        (∫ w, locusBudgetTest (w t) a ∂P) =
          ((locusBudgetRateChain θA θB ρ hθA hθB hρ πA πB hπA hsA hπB hsB).semigroup
            t *ᵥ locusBudgetTest x0.val) a := by
  obtain ⟨P, hP⟩ := twoLocus_fixedStart_martingaleLaw_exists
    hθA hθB hρ hπA hπB hsA hsB i0 0 x0
  refine ⟨P, ⟨hP, fun A B t a => locusBudget_pathLaw_duality hθA hθB hρ hπA hsA hπB hsB i0 hP t a⟩,
    ?_⟩
  intro Q hQ
  exact twoLocus_polynomialDiffusionLaw_unique hQ.1 hP

open Classical in
/-- Full unit-pair-rate (pair rate 1, split rate `ρ / 2`, mutation `θA / 2`,
`θB / 2`) continuous-path two-locus ARG duality via the half-clock observation law and
the `(1 / 2)`-scaled ARG rate chain. -/
theorem existsUnique_twoLocus_arg_unitPairRate_duality
    {KA KB : ℕ} {θA θB ρ : ℝ} (hθA : 0 ≤ θA) (hθB : 0 ≤ θB) (hρ : 0 ≤ ρ)
    {πA : Fin KA → ℝ} {πB : Fin KB → ℝ}
    (hπA : ∀ i, 0 ≤ πA i) (hsA : ∑ i, πA i = 1)
    (hπB : ∀ j, 0 ≤ πB j) (hsB : ∑ j, πB j = 1)
    (i0 : Fin KA) (x0 : gameteSimplex KA KB) :
    ∃! P : Measure C(ℝ≥0, Fin KA × Fin KB → ℝ),
      IsTwoLocusNeutralLaw θA θB ρ πA πB i0 x0 P ∧
      ∀ (A B : ℕ) (t : ℝ≥0) (a : Option (LocusBudgetConfig KA KB A B)),
        (∫ w, locusBudgetTest (w t) a ∂twoLocusCalendarLaw halfClock P) =
          (((locusBudgetRateChain θA θB ρ hθA hθB hρ πA πB hπA hsA hπB hsB).scaled
            (1 / 2) (by norm_num)).semigroup t *ᵥ locusBudgetTest x0.val) a := by
  obtain ⟨P, ⟨hP, hDual⟩, hU⟩ := existsUnique_twoLocus_arg_doublePairRate_duality
    hθA hθB hρ hπA hsA hπB hsB i0 x0
  refine ⟨P, ⟨hP, ?_⟩, fun Q hQ => hU Q ⟨hQ.1, fun A B t a =>
    locusBudget_pathLaw_duality hθA hθB hρ hπA hsA hπB hsB i0 hQ.1 t a⟩⟩
  intro A B t a
  have hf : Measurable (fun w : ℝ≥0 → Fin KA × Fin KB → ℝ => locusBudgetTest (w t) a) :=
    (measurable_locusBudgetTest a).comp (measurable_pi_apply t)
  rw [twoLocusCalendarLaw, integral_map (measurable_twoLocusCalendar halfClock).aemeasurable
    hf.aestronglyMeasurable, hDual A B (halfClock t) a, scaled_semigroup]
  have ht : (1 / 2 : ℝ) * (t : ℝ) = ((halfClock t : ℝ≥0) : ℝ) := by
    change (1 / 2 : ℝ) * (t : ℝ) = ((t / 2 : ℝ≥0) : ℝ)
    push_cast
    ring
  rw [ht]

open Classical in
/-- Common deterministic monotone clock duality for the two-locus ARG diffusion under the unit pair rate
on any deterministic monotone clock `R : ℝ≥0 →o ℝ≥0`. -/
theorem twoLocus_arg_common_clock_duality
    {KA KB : ℕ} {θA θB ρ : ℝ} (hθA : 0 ≤ θA) (hθB : 0 ≤ θB) (hρ : 0 ≤ ρ)
    {πA : Fin KA → ℝ} {πB : Fin KB → ℝ}
    (hπA : ∀ i, 0 ≤ πA i) (hsA : ∑ i, πA i = 1)
    (hπB : ∀ j, 0 ≤ πB j) (hsB : ∑ j, πB j = 1)
    (i0 : Fin KA) (x0 : gameteSimplex KA KB) (R : ℝ≥0 →o ℝ≥0) :
    ∃! P : Measure C(ℝ≥0, Fin KA × Fin KB → ℝ),
      IsTwoLocusNeutralLaw θA θB ρ πA πB i0 x0 P ∧
      ∀ (A B : ℕ) (t : ℝ≥0) (a : Option (LocusBudgetConfig KA KB A B)),
        (∫ w, locusBudgetTest (w t) a ∂twoLocusCalendarLaw (halfClock.comp R) P) =
          (((locusBudgetRateChain θA θB ρ hθA hθB hρ πA πB hπA hsA hπB hsB).scaled
            (1 / 2) (by norm_num)).semigroup (R t) *ᵥ locusBudgetTest x0.val) a := by
  obtain ⟨P, ⟨hP, hDual⟩, hU⟩ := existsUnique_twoLocus_arg_doublePairRate_duality
    hθA hθB hρ hπA hsA hπB hsB i0 x0
  refine ⟨P, ⟨hP, ?_⟩, fun Q hQ => hU Q ⟨hQ.1, fun A B t a =>
    locusBudget_pathLaw_duality hθA hθB hρ hπA hsA hπB hsB i0 hQ.1 t a⟩⟩
  intro A B t a
  have hf : Measurable (fun w : ℝ≥0 → Fin KA × Fin KB → ℝ => locusBudgetTest (w t) a) :=
    (measurable_locusBudgetTest a).comp (measurable_pi_apply t)
  rw [twoLocusCalendarLaw,
    integral_map (measurable_twoLocusCalendar (halfClock.comp R)).aemeasurable
      hf.aestronglyMeasurable]
  dsimp only
  rw [hDual A B ((halfClock.comp R) t) a, scaled_semigroup]
  have ht : (1 / 2 : ℝ) * (R t : ℝ) = (((halfClock.comp R) t : ℝ≥0) : ℝ) := by
    change (1 / 2 : ℝ) * (R t : ℝ) = (((R t) / 2 : ℝ≥0) : ℝ)
    push_cast
    ring
  rw [ht]

open Classical in
/-- Strictly positive recombination split rate witness for `ρ > 0` in the unit-pair-rate
`(1 / 2)`-scaled two-locus ARG dual chain. -/
theorem locusBudget_unitPairRate_split_rate_pos
    {KA KB A B : ℕ} {θA θB ρ : ℝ} (hθA : 0 ≤ θA) (hθB : 0 ≤ θB) (hρ : 0 < ρ)
    {πA : Fin KA → ℝ} {πB : Fin KB → ℝ}
    (hπA : ∀ i, 0 ≤ πA i) (hsA : ∑ i, πA i = 1)
    (hπB : ∀ j, 0 ≤ πB j) (hsB : ∑ j, πB j = 1)
    (ξ : LocusBudgetConfig KA KB A B) {i : Fin KA} {j : Fin KB} (hc : ξ.val.c i j ≠ 0) :
    let ζ : LocusBudgetConfig KA KB A B :=
      ⟨ξ.val.split i j,
        ⟨(ξ.val.split_same hc).1.le.trans ξ.property.1,
         (ξ.val.split_same hc).2.le.trans ξ.property.2⟩⟩
    (ρ / 2) * (ξ.val.c i j : ℝ) ≤
      ((locusBudgetRateChain θA θB ρ hθA hθB hρ.le πA πB hπA hsA hπB hsB).scaled
        (1 / 2) (by norm_num)).Q (some ξ) (some ζ) ∧
    0 < ((locusBudgetRateChain θA θB ρ hθA hθB hρ.le πA πB hπA hsA hπB hsB).scaled
        (1 / 2) (by norm_num)).Q (some ξ) (some ζ) := by
  dsimp only
  let ζ : LocusBudgetConfig KA KB A B :=
    ⟨ξ.val.split i j,
      ⟨(ξ.val.split_same hc).1.le.trans ξ.property.1,
       (ξ.val.split_same hc).2.le.trans ξ.property.2⟩⟩
  have hne : ξ ≠ ζ := by
    intro h
    have ha : ξ.val.a i = (ξ.val.split i j).a i := congrArg (fun u => u.val.a i) h
    have hinc : (ξ.val.split i j).a i = ξ.val.a i + 1 := by
      simp [Config.split, incf]
    omega
  have hgain : ρ * (ξ.val.c i j : ℝ) ≤ locusBudgetGain θA θB ρ πA πB ξ ζ := by
    unfold locusBudgetGain rhs
    have hδ : ∀ η : Config KA KB, 0 ≤ locusBudgetIndicator ζ.val η := by
      intro η; unfold locusBudgetIndicator; split_ifs <;> norm_num
    have hterm : ρ * (ξ.val.c i j : ℝ) ≤
        ρ * ∑ i' : Fin KA, ∑ j' : Fin KB,
          ((ξ.val.c i' j' : ℕ) : ℝ) * locusBudgetIndicator ζ.val (ξ.val.split i' j') := by
      refine mul_le_mul_of_nonneg_left ?_ hρ.le
      have h1 : ((ξ.val.c i j : ℕ) : ℝ) =
          ((ξ.val.c i j : ℕ) : ℝ) * locusBudgetIndicator ζ.val (ξ.val.split i j) := by
        simp [locusBudgetIndicator, ζ]
      rw [h1]
      refine le_trans ?_ (Finset.single_le_sum (fun i' _ => Finset.sum_nonneg fun j' _ =>
        mul_nonneg (Nat.cast_nonneg _) (hδ _)) (mem_univ i))
      exact Finset.single_le_sum (fun j' _ => mul_nonneg (Nat.cast_nonneg _) (hδ _)) (mem_univ j)
    have hrest : 0 ≤
        (∑ i', ((ξ.val.coalA i' : ℕ) : ℝ) * locusBudgetIndicator ζ.val (ξ.val.dropA i')) +
        (∑ j', ((ξ.val.coalB j' : ℕ) : ℝ) * locusBudgetIndicator ζ.val (ξ.val.dropB j')) +
        (∑ i', ∑ j', ((ξ.val.coalC i' j' : ℕ) : ℝ) *
          locusBudgetIndicator ζ.val (ξ.val.dropC i' j')) +
        (∑ i', ∑ j', ((ξ.val.coalAB i' j' : ℕ) : ℝ) *
          locusBudgetIndicator ζ.val (ξ.val.mergeAB i' j')) +
        θA * ∑ i', πA i' * (((ξ.val.a i' : ℕ) : ℝ) *
            locusBudgetIndicator ζ.val (ξ.val.dropA i') +
          ∑ j', ((ξ.val.c i' j' : ℕ) : ℝ) *
            locusBudgetIndicator ζ.val (ξ.val.killA i' j')) +
        θB * ∑ j', πB j' * (((ξ.val.b j' : ℕ) : ℝ) *
            locusBudgetIndicator ζ.val (ξ.val.dropB j') +
          ∑ i', ((ξ.val.c i' j' : ℕ) : ℝ) *
            locusBudgetIndicator ζ.val (ξ.val.killB i' j')) := by
      repeat' (first
        | apply add_nonneg
        | apply mul_nonneg
        | apply Finset.sum_nonneg; intro _ _
        | exact hδ _
        | exact hπA _
        | exact hπB _
        | positivity)
    linarith
  have hQeq : ((locusBudgetRateChain θA θB ρ hθA hθB hρ.le πA πB hπA hsA hπB hsB).scaled
      (1 / 2) (by norm_num)).Q (some ξ) (some ζ) =
      (1 / 2) * locusBudgetGain θA θB ρ πA πB ξ ζ := by
    change (1 / 2 : ℝ) *
      (locusBudgetGain θA θB ρ πA πB ξ ζ - if ξ = ζ then diag θA θB ρ ξ.val else 0) = _
    simp [hne]
  rw [hQeq]
  have hpos : (0 : ℝ) < (ξ.val.c i j : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hc
  constructor
  · linarith
  · nlinarith

open Classical in
/-- `K`-type finite-type-space Fleming–Viot continuous-path duality (neutral when `θ = 0`,
parent-independent mutation when `θ > 0`) obtained by specialising `KB = 1, ρ = 0` on
`gameteSimplex K 1`. -/
theorem flemingViot_finiteType_pim_pathLaw_duality
    {K : ℕ} (hK : 0 < K) {θ : ℝ} (hθ : 0 ≤ θ) {π : Fin K → ℝ}
    (hπ : ∀ i, 0 ≤ π i) (hsπ : ∑ i, π i = 1) (x0 : gameteSimplex K 1) (R : ℝ≥0 →o ℝ≥0) :
    let πB : Fin 1 → ℝ := fun _ => 1
    let hπB : ∀ j : Fin 1, 0 ≤ πB j := fun _ => zero_le_one
    let hsB : ∑ j : Fin 1, πB j = 1 := by simp [πB]
    ∃! P : Measure C(ℝ≥0, Fin K × Fin 1 → ℝ),
      IsTwoLocusNeutralLaw θ 0 0 π πB ⟨0, hK⟩ x0 P ∧
      ∀ (A B : ℕ) (t : ℝ≥0) (a : Option (LocusBudgetConfig K 1 A B)),
        (∫ w, locusBudgetTest (w t) a ∂twoLocusCalendarLaw (halfClock.comp R) P) =
          (((locusBudgetRateChain θ 0 0 hθ le_rfl le_rfl π πB hπ hsπ hπB hsB).scaled
            (1 / 2) (by norm_num)).semigroup (R t) *ᵥ locusBudgetTest x0.val) a :=
  twoLocus_arg_common_clock_duality hθ le_rfl le_rfl hπ hsπ (fun _ => zero_le_one) (by simp)
    ⟨0, hK⟩ x0 R

end Rhone.Coalescent.TwoLocusARGProcess

end
