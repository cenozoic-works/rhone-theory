/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.Structured.IslandPairSurvivalRecovery

/-! # Finite-N negative theorem for scalar effective size and asymptotic class-clock summaries -/

@[expose] public section
noncomputable section

namespace Rhone.Statistics.FiniteHistory.EffectiveSizeImpossibility

open Finset Filter
open Rhone.Coalescent.WrightFisherIslandIbd
open Rhone.Coalescent.IslandTaggedParentNonidentifiability
open Rhone.Coalescent.IslandTaggedPairSpectrum
open Rhone.Coalescent.IslandPairSurvivalRecovery

structure FinitePopModel where
  horizon : ℕ
  census : ℕ → ℕ
  census_pos : ∀ t, 0 < census t
  demes : ℕ
  demes_pos : 0 < demes
  selectionWeight : ℕ → ℝ
  selectionWeight_pos : ∀ t, 0 < selectionWeight t
  pedigreeLoci : ℕ
  pedigreeLoci_pos : 0 < pedigreeLoci
  lociIndependent : Bool

def M_neut_const : Set FinitePopModel :=
  {m | (∀ t, m.census t = m.census 0) ∧ m.demes = 1 ∧
    (∀ t, m.selectionWeight t = 1) ∧ m.lociIndependent = true}

def M_neut_demog : Set FinitePopModel :=
  {m | m.demes = 1 ∧ (∀ t, m.selectionWeight t = 1) ∧ m.lociIndependent = true}

def M_struct : Set FinitePopModel :=
  {m | (∀ t, m.selectionWeight t = 1) ∧ m.lociIndependent = true}

def M_sel_demog : Set FinitePopModel :=
  {m | m.lociIndependent = true}

def M_pedigree : Set FinitePopModel := Set.univ

theorem assumptionLadder_chain :
    M_neut_const ⊆ M_neut_demog ∧
    M_neut_demog ⊆ M_struct ∧
    M_struct ⊆ M_sel_demog ∧
    M_sel_demog ⊆ M_pedigree := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m hm
    exact ⟨hm.2.1, hm.2.2.1, hm.2.2.2⟩
  · intro m hm
    exact ⟨hm.2.1, hm.2.2⟩
  · intro m hm
    exact hm.2
  · intro _ _
    trivial

def bottleneckWitness : FinitePopModel where
  horizon := 2
  census := fun t => if t = 0 then 10 else 2
  census_pos := fun t => by split_ifs <;> omega
  demes := 1
  demes_pos := by omega
  selectionWeight := fun _ => 1
  selectionWeight_pos := fun _ => by norm_num
  pedigreeLoci := 1
  pedigreeLoci_pos := by omega
  lociIndependent := true

def islandWitness : FinitePopModel where
  horizon := 2
  census := fun _ => 10
  census_pos := fun _ => by omega
  demes := 2
  demes_pos := by omega
  selectionWeight := fun _ => 1
  selectionWeight_pos := fun _ => by norm_num
  pedigreeLoci := 1
  pedigreeLoci_pos := by omega
  lociIndependent := true

def selectionWitness : FinitePopModel where
  horizon := 2
  census := fun _ => 10
  census_pos := fun _ => by omega
  demes := 2
  demes_pos := by omega
  selectionWeight := fun _ => 2
  selectionWeight_pos := fun _ => by norm_num
  pedigreeLoci := 1
  pedigreeLoci_pos := by omega
  lociIndependent := true

def pedigreeWitness : FinitePopModel where
  horizon := 2
  census := fun _ => 10
  census_pos := fun _ => by omega
  demes := 1
  demes_pos := by omega
  selectionWeight := fun _ => 1
  selectionWeight_pos := fun _ => by norm_num
  pedigreeLoci := 2
  pedigreeLoci_pos := by omega
  lociIndependent := false

theorem assumptionLadder_strict :
    M_neut_const ⊂ M_neut_demog ∧
    M_neut_demog ⊂ M_struct ∧
    M_struct ⊂ M_sel_demog ∧
    M_sel_demog ⊂ M_pedigree := by
  obtain ⟨h1, h2, h3, h4⟩ := assumptionLadder_chain
  refine ⟨⟨h1, ?_⟩, ⟨h2, ?_⟩, ⟨h3, ?_⟩, ⟨h4, ?_⟩⟩
  · intro hsub
    have hmem : bottleneckWitness ∈ M_neut_demog := ⟨rfl, fun _ => rfl, rfl⟩
    have hc := (hsub hmem).1 1
    simp [bottleneckWitness] at hc
  · intro hsub
    have hmem : islandWitness ∈ M_struct := ⟨fun _ => rfl, rfl⟩
    have hd := (hsub hmem).1
    simp [islandWitness] at hd
  · intro hsub
    have hmem : selectionWitness ∈ M_sel_demog := rfl
    have hw := (hsub hmem).1 0
    norm_num [selectionWitness] at hw
  · intro hsub
    have hmem : pedigreeWitness ∈ M_pedigree := trivial
    have hl := hsub hmem
    simp [M_sel_demog, pedigreeWitness] at hl

def tripleRatio (c Φ3 : ℝ) : ℝ := Φ3 / c

def threeLineageExitProb (c Φ3 : ℝ) : ℝ := 3 * (c - Φ3) + Φ3

theorem threeLineageExitProb_eq (c Φ3 : ℝ) :
    threeLineageExitProb c Φ3 = 3 * c - 2 * Φ3 := by
  unfold threeLineageExitProb
  ring

def expectedT3 (c Φ3 : ℝ) : ℝ := 1 / (3 * c - 2 * Φ3)

def prob3To2 (c Φ3 : ℝ) : ℝ := 3 * (c - Φ3) / (3 * c - 2 * Φ3)

def expectedT2 (c : ℝ) : ℝ := 1 / c

def expectedPi (c μ : ℝ) : ℝ := 2 * μ / c

def expectedXi1 (c Φ3 μ : ℝ) : ℝ :=
  μ * (3 * expectedT3 c Φ3 + prob3To2 c Φ3 * expectedT2 c)

def singletonToPairwiseRatio (c Φ3 μ : ℝ) : ℝ :=
  expectedXi1 c Φ3 μ / expectedPi c μ

def sfsRatioOfD (D : ℝ) : ℝ := 1 + D / (2 * (3 - 2 * D))

theorem singletonToPairwiseRatio_eq {c Φ3 μ : ℝ}
    (hc : 0 < c) (hΦ : Φ3 ≤ c) (hμ : μ ≠ 0) :
    singletonToPairwiseRatio c Φ3 μ = sfsRatioOfD (tripleRatio c Φ3) := by
  unfold singletonToPairwiseRatio expectedXi1 expectedPi expectedT3 prob3To2 expectedT2
    sfsRatioOfD tripleRatio
  have hden1 : 3 * c - 2 * Φ3 ≠ 0 := by linarith
  have hden2 : 3 - 2 * (Φ3 / c) ≠ 0 := by
    have hdiv : Φ3 / c ≤ 1 := (div_le_one hc).mpr hΦ
    linarith
  have hcne : c ≠ 0 := ne_of_gt hc
  field_simp [hcne, hμ, hden1, hden2]
  ring

theorem sfsRatioOfD_strictMono {D₁ D₂ : ℝ}
    (h12 : D₁ < D₂) (h2 : D₂ ≤ 1) :
    sfsRatioOfD D₁ < sfsRatioOfD D₂ := by
  unfold sfsRatioOfD
  have hp1 : 0 < 3 - 2 * D₁ := by linarith
  have hp2 : 0 < 3 - 2 * D₂ := by linarith
  have hdiff :
      (1 + D₂ / (2 * (3 - 2 * D₂))) - (1 + D₁ / (2 * (3 - 2 * D₁))) =
        3 * (D₂ - D₁) / (2 * (3 - 2 * D₁) * (3 - 2 * D₂)) := by
    have hne1 : 2 * (3 - 2 * D₁) ≠ 0 := by linarith
    have hne2 : 2 * (3 - 2 * D₂) ≠ 0 := by linarith
    have hne3 : 2 * (3 - 2 * D₁) * (3 - 2 * D₂) ≠ 0 := by positivity
    rw [show (1 + D₂ / (2 * (3 - 2 * D₂))) - (1 + D₁ / (2 * (3 - 2 * D₁))) =
      D₂ / (2 * (3 - 2 * D₂)) - D₁ / (2 * (3 - 2 * D₁)) by ring]
    rw [div_sub_div _ _ hne2 hne1, div_eq_div_iff (mul_ne_zero hne2 hne1) hne3]
    ring
  have hpos : 0 < 3 * (D₂ - D₁) / (2 * (3 - 2 * D₁) * (3 - 2 * D₂)) := by
    positivity
  linarith

structure Exchangeable3Law where
  N : ℕ
  c : ℝ
  phi3 : ℝ
  hN : 3 ≤ N
  hc_pos : 0 < c
  hphi3_nonneg : 0 ≤ phi3
  hphi3_le_c : phi3 ≤ c

def sweepFamilySize (N : ℕ) : ℕ := max 3 (N / 2)

theorem sweepFamilySize_bounds {N : ℕ} (hN : 3 ≤ N) :
    3 ≤ sweepFamilySize N ∧ sweepFamilySize N ≤ N := by
  unfold sweepFamilySize
  omega

def lazyWFActivity (N m : ℕ) : ℝ :=
  (m : ℝ) * ((m : ℝ) - 1) / ((N : ℝ) * ((N : ℝ) - 1))

theorem lazyWFActivity_pos_le_one {N m : ℕ} (hm : 3 ≤ m) (hmN : m ≤ N) :
    0 < lazyWFActivity N m ∧ lazyWFActivity N m ≤ 1 := by
  unfold lazyWFActivity
  have hmR : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hmNR : (m : ℝ) ≤ (N : ℝ) := by exact_mod_cast hmN
  have hnum : 0 < (m : ℝ) * ((m : ℝ) - 1) := by nlinarith
  have hden : 0 < (N : ℝ) * ((N : ℝ) - 1) := by nlinarith
  refine ⟨div_pos hnum hden, (div_le_one hden).mpr ?_⟩
  nlinarith

def lazyWFClock (N m : ℕ) : ℝ := lazyWFActivity N m / (N : ℝ)

def lazyWFPhi3 (N m : ℕ) : ℝ := lazyWFActivity N m / (N : ℝ) ^ 2

def sweepstakesClock (N m : ℕ) : ℝ :=
  (1 / (N : ℝ)) * ((m : ℝ) * ((m : ℝ) - 1) / ((N : ℝ) * ((N : ℝ) - 1)))

def sweepstakesPhi3 (N m : ℕ) : ℝ :=
  (1 / (N : ℝ)) *
    ((m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) / ((N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2)))

theorem lazyWF_clock_eq_sweepstakes_clock (N m : ℕ) :
    lazyWFClock N m = sweepstakesClock N m := by
  unfold lazyWFClock lazyWFActivity sweepstakesClock
  ring

def lazyWFLaw (N m : ℕ) (hm : 3 ≤ m) (hmN : m ≤ N) : Exchangeable3Law where
  N := N
  c := lazyWFClock N m
  phi3 := lazyWFPhi3 N m
  hN := le_trans hm hmN
  hc_pos := by
    unfold lazyWFClock
    have hact := (lazyWFActivity_pos_le_one hm hmN).1
    have hNpos : (0 : ℝ) < (N : ℝ) := by
      have : 0 < N := by omega
      exact_mod_cast this
    exact div_pos hact hNpos
  hphi3_nonneg := by
    unfold lazyWFPhi3
    have hact := (lazyWFActivity_pos_le_one hm hmN).1
    positivity
  hphi3_le_c := by
    unfold lazyWFPhi3 lazyWFClock
    have hact := (lazyWFActivity_pos_le_one hm hmN).1
    have hNR : (3 : ℝ) ≤ (N : ℝ) := by
      have : 3 ≤ N := le_trans hm hmN
      exact_mod_cast this
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hle : (N : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_left hle (le_of_lt hact)

def sweepstakesLaw (N m : ℕ) (hm : 3 ≤ m) (hmN : m ≤ N) : Exchangeable3Law where
  N := N
  c := sweepstakesClock N m
  phi3 := sweepstakesPhi3 N m
  hN := le_trans hm hmN
  hc_pos := by
    rw [← lazyWF_clock_eq_sweepstakes_clock]
    exact (lazyWFLaw N m hm hmN).hc_pos
  hphi3_nonneg := by
    unfold sweepstakesPhi3
    have hmR : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hmNR : (m : ℝ) ≤ (N : ℝ) := by exact_mod_cast hmN
    have hm0 : (0 : ℝ) < (m : ℝ) := by linarith
    have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by linarith
    have hm2 : (0 : ℝ) < (m : ℝ) - 2 := by linarith
    have hN0 : (0 : ℝ) < (N : ℝ) := by linarith
    have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by linarith
    have hN2 : (0 : ℝ) < (N : ℝ) - 2 := by linarith
    positivity
  hphi3_le_c := by
    unfold sweepstakesPhi3 sweepstakesClock
    have hmR : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hmNR : (m : ℝ) ≤ (N : ℝ) := by exact_mod_cast hmN
    have hm0 : (0 : ℝ) < (m : ℝ) := by linarith
    have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by linarith
    have hN0 : (0 : ℝ) < (N : ℝ) := by linarith
    have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by linarith
    have hN2 : (0 : ℝ) < (N : ℝ) - 2 := by linarith
    have hden1 : 0 < (N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2) := by positivity
    have hden2 : 0 < (N : ℝ) * ((N : ℝ) - 1) := by positivity
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [div_le_div_iff₀ hden1 hden2]
    have hprod : 0 < (m : ℝ) * ((m : ℝ) - 1) * ((N : ℝ) * ((N : ℝ) - 1)) := by positivity
    have hle : (m : ℝ) - 2 ≤ (N : ℝ) - 2 := by linarith
    have hmul := mul_le_mul_of_nonneg_left hle (le_of_lt hprod)
    linarith

theorem lazyWF_tripleRatio {N m : ℕ} (hm : 3 ≤ m) (hmN : m ≤ N) :
    tripleRatio (lazyWFClock N m) (lazyWFPhi3 N m) = 1 / (N : ℝ) := by
  unfold tripleRatio lazyWFClock lazyWFPhi3
  have hact : lazyWFActivity N m ≠ 0 := ne_of_gt (lazyWFActivity_pos_le_one hm hmN).1
  have hNne : (N : ℝ) ≠ 0 := by
    have : 0 < N := by omega
    exact_mod_cast Nat.ne_of_gt this
  field_simp [hact, hNne]

theorem sweepstakes_tripleRatio {N m : ℕ} (hm : 3 ≤ m) (hmN : m ≤ N) :
    tripleRatio (sweepstakesClock N m) (sweepstakesPhi3 N m) =
      ((m : ℝ) - 2) / ((N : ℝ) - 2) := by
  unfold tripleRatio sweepstakesClock sweepstakesPhi3
  have hmR : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hmNR : (m : ℝ) ≤ (N : ℝ) := by exact_mod_cast hmN
  have h1 : (m : ℝ) ≠ 0 := by linarith
  have h2 : (m : ℝ) - 1 ≠ 0 := by linarith
  have h3 : (N : ℝ) ≠ 0 := by linarith
  have h4 : (N : ℝ) - 1 ≠ 0 := by linarith
  have h5 : (N : ℝ) - 2 ≠ 0 := by linarith
  field_simp [h1, h2, h3, h4, h5]

theorem lazyWF_ratio_formula {N m : ℕ} (hm : 3 ≤ m) (hmN : m ≤ N) {μ : ℝ} (hμ : μ ≠ 0) :
    singletonToPairwiseRatio (lazyWFClock N m) (lazyWFPhi3 N m) μ =
      1 + 1 / (2 * (3 * (N : ℝ) - 2)) := by
  let hL := lazyWFLaw N m hm hmN
  rw [singletonToPairwiseRatio_eq (c := lazyWFClock N m) (Φ3 := lazyWFPhi3 N m)
      hL.hc_pos hL.hphi3_le_c hμ, lazyWF_tripleRatio hm hmN]
  unfold sfsRatioOfD
  have hNR : (3 : ℝ) ≤ (N : ℝ) := by
    have : 3 ≤ N := le_trans hm hmN
    exact_mod_cast this
  have hNne : (N : ℝ) ≠ 0 := by linarith
  have hden1 : 3 - 2 * (1 / (N : ℝ)) ≠ 0 := by
    have hlt : 1 / (N : ℝ) ≤ 1 := by
      rw [div_le_one (by linarith)]
      linarith
    linarith
  have hden2 : 3 * (N : ℝ) - 2 ≠ 0 := by linarith
  field_simp [hNne, hden1, hden2]

theorem sweepstakes_ratio_formula {N m : ℕ} (hm : 3 ≤ m) (hmN : m ≤ N) {μ : ℝ} (hμ : μ ≠ 0) :
    singletonToPairwiseRatio (sweepstakesClock N m) (sweepstakesPhi3 N m) μ =
      1 + ((m : ℝ) - 2) / (2 * (3 * (N : ℝ) - 2 * (m : ℝ) - 2)) := by
  let hS := sweepstakesLaw N m hm hmN
  rw [singletonToPairwiseRatio_eq (c := sweepstakesClock N m) (Φ3 := sweepstakesPhi3 N m)
      hS.hc_pos hS.hphi3_le_c hμ, sweepstakes_tripleRatio hm hmN]
  unfold sfsRatioOfD
  have hmR : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hmNR : (m : ℝ) ≤ (N : ℝ) := by exact_mod_cast hmN
  have hN2 : (N : ℝ) - 2 ≠ 0 := by linarith
  have hden2 : 3 * (N : ℝ) - 2 * (m : ℝ) - 2 ≠ 0 := by linarith
  have hden1 : 3 - 2 * (((m : ℝ) - 2) / ((N : ℝ) - 2)) ≠ 0 := by
    have hle : ((m : ℝ) - 2) / ((N : ℝ) - 2) ≤ 1 := by
      rw [div_le_one (by linarith)]
      linarith
    linarith
  field_simp [hN2, hden1, hden2]
  ring

theorem equal_clock_different_genealogy {N : ℕ} (hN : 3 ≤ N) {μ : ℝ} (hμ : 0 < μ) :
    let m := sweepFamilySize N
    let hm := sweepFamilySize_bounds hN
    let A := lazyWFLaw N m hm.1 hm.2
    let B := sweepstakesLaw N m hm.1 hm.2
    A.c = B.c ∧
    expectedPi A.c μ = expectedPi B.c μ ∧
    singletonToPairwiseRatio A.c A.phi3 μ < singletonToPairwiseRatio B.c B.phi3 μ := by
  dsimp only
  set m := sweepFamilySize N
  have hm := sweepFamilySize_bounds hN
  let hA := lazyWFLaw N m hm.1 hm.2
  let hB := sweepstakesLaw N m hm.1 hm.2
  have hclk : lazyWFClock N m = sweepstakesClock N m := lazyWF_clock_eq_sweepstakes_clock N m
  refine ⟨hclk, ?_, ?_⟩
  · change expectedPi (lazyWFClock N m) μ = expectedPi (sweepstakesClock N m) μ
    rw [hclk]
  · change singletonToPairwiseRatio hA.c hA.phi3 μ < singletonToPairwiseRatio hB.c hB.phi3 μ
    rw [singletonToPairwiseRatio_eq hA.hc_pos hA.hphi3_le_c (ne_of_gt hμ),
      singletonToPairwiseRatio_eq hB.hc_pos hB.hphi3_le_c (ne_of_gt hμ)]
    change sfsRatioOfD (tripleRatio (lazyWFClock N m) (lazyWFPhi3 N m)) <
      sfsRatioOfD (tripleRatio (sweepstakesClock N m) (sweepstakesPhi3 N m))
    rw [lazyWF_tripleRatio hm.1 hm.2, sweepstakes_tripleRatio hm.1 hm.2]
    apply sfsRatioOfD_strictMono
    · have hmR : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm.1
      have hmNR : (m : ℝ) ≤ (N : ℝ) := by exact_mod_cast hm.2
      rw [div_lt_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    · have hmR : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm.1
      have hmNR : (m : ℝ) ≤ (N : ℝ) := by exact_mod_cast hm.2
      rw [div_le_one (by linarith)]
      linarith

theorem witness_N10 {μ : ℝ} (hμ : μ ≠ 0) :
    lazyWFClock 10 5 = 1 / 45 ∧
    sweepstakesClock 10 5 = 1 / 45 ∧
    singletonToPairwiseRatio (lazyWFClock 10 5) (lazyWFPhi3 10 5) μ = 57 / 56 ∧
    singletonToPairwiseRatio (sweepstakesClock 10 5) (sweepstakesPhi3 10 5) μ = 13 / 12 := by
  have hA := lazyWF_ratio_formula (N := 10) (m := 5) (by omega) (by omega) hμ
  have hB := sweepstakes_ratio_formula (N := 10) (m := 5) (by omega) (by omega) hμ
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold lazyWFClock lazyWFActivity; norm_num
  · unfold sweepstakesClock; norm_num
  · rw [hA]; norm_num
  · rw [hB]; norm_num

theorem witness_N100 {μ : ℝ} (hμ : μ ≠ 0) :
    lazyWFClock 100 50 = 49 / 19800 ∧
    sweepstakesClock 100 50 = 49 / 19800 ∧
    singletonToPairwiseRatio (lazyWFClock 100 50) (lazyWFPhi3 100 50) μ = 597 / 596 ∧
    singletonToPairwiseRatio (sweepstakesClock 100 50) (sweepstakesPhi3 100 50) μ = 37 / 33 := by
  have hA := lazyWF_ratio_formula (N := 100) (m := 50) (by omega) (by omega) hμ
  have hB := sweepstakes_ratio_formula (N := 100) (m := 50) (by omega) (by omega) hμ
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold lazyWFClock lazyWFActivity; norm_num
  · unfold sweepstakesClock; norm_num
  · rw [hA]; norm_num
  · rw [hB]; norm_num

theorem witness_N1000 {μ : ℝ} (hμ : μ ≠ 0) :
    lazyWFClock 1000 500 = 499 / 1998000 ∧
    sweepstakesClock 1000 500 = 499 / 1998000 ∧
    singletonToPairwiseRatio (lazyWFClock 1000 500) (lazyWFPhi3 1000 500) μ = 5997 / 5996 ∧
    singletonToPairwiseRatio (sweepstakesClock 1000 500) (sweepstakesPhi3 1000 500) μ =
      749 / 666 := by
  have hA := lazyWF_ratio_formula (N := 1000) (m := 500) (by omega) (by omega) hμ
  have hB := sweepstakes_ratio_formula (N := 1000) (m := 500) (by omega) (by omega) hμ
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold lazyWFClock lazyWFActivity; norm_num
  · unfold sweepstakesClock; norm_num
  · rw [hA]; norm_num
  · rw [hB]; norm_num

theorem limit_ratios_kingman_vs_sweepstakes :
    sfsRatioOfD 0 = 1 ∧ sfsRatioOfD (1 / 2) = 9 / 8 := by
  unfold sfsRatioOfD
  norm_num

def canningsStepRate (N_t cvSq_t : ℝ) : ℝ := (1 + cvSq_t) / N_t

def harmonicMeanCensus {T : ℕ} (N : Fin T → ℝ) : ℝ :=
  (T : ℝ) / ∑ t : Fin T, (1 / N t)

def cycleCoalescentNe {T : ℕ} (N cvSq : Fin T → ℝ) : ℝ :=
  (T : ℝ) / ∑ t : Fin T, canningsStepRate (N t) (cvSq t)

theorem cycleCoalescentNe_lt_harmonicMeanCensus {T : ℕ} (hT : 0 < T)
    (N cvSq : Fin T → ℝ) (hN : ∀ t, 0 < N t) (hcv : ∀ t, 0 ≤ cvSq t)
    (hpos : ∃ t₀, 0 < cvSq t₀) :
    cycleCoalescentNe N cvSq < harmonicMeanCensus N := by
  unfold cycleCoalescentNe harmonicMeanCensus canningsStepRate
  have hTR : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  have hsum_pos : 0 < ∑ t : Fin T, (1 / N t) := by
    obtain ⟨t₀, _⟩ := hpos
    exact sum_pos (fun t _ => div_pos one_pos (hN t)) ⟨t₀, mem_univ t₀⟩
  have hsum_lt : ∑ t : Fin T, (1 / N t) < ∑ t : Fin T, ((1 + cvSq t) / N t) := by
    obtain ⟨t₀, ht₀⟩ := hpos
    apply sum_lt_sum
    · intro t _
      exact div_le_div_of_nonneg_right (by linarith [hcv t]) (le_of_lt (hN t))
    · refine ⟨t₀, mem_univ t₀, ?_⟩
      exact div_lt_div_of_pos_right (by linarith) (hN t₀)
  exact div_lt_div_of_pos_left hTR hsum_pos hsum_lt

theorem periodicCensus_cannings_witness :
    let N : Fin 2 → ℝ := ![10, 20]
    let cvSq : Fin 2 → ℝ := ![1, 1]
    harmonicMeanCensus N = 40 / 3 ∧
    cycleCoalescentNe N cvSq = 20 / 3 ∧
    cycleCoalescentNe N cvSq < harmonicMeanCensus N := by
  dsimp only
  unfold harmonicMeanCensus cycleCoalescentNe canningsStepRate
  simp [Fin.sum_univ_two]
  norm_num

def withinDemeCoalRate (Nd m : ℝ) : ℝ := ((1 - m) ^ 2 + m ^ 2) / Nd

def betweenDemeCoalRate (Nd m : ℝ) : ℝ := (2 * m * (1 - m)) / Nd

theorem twoDeme_state_dependent_coalescence {Nd m : ℝ} (hNd : 0 < Nd) (hm : m ≠ 1 / 2) :
    betweenDemeCoalRate Nd m < withinDemeCoalRate Nd m ∧
    ¬ ∃ Ne : ℝ, 1 / Ne = withinDemeCoalRate Nd m ∧ 1 / Ne = betweenDemeCoalRate Nd m := by
  have hdiff :
      withinDemeCoalRate Nd m - betweenDemeCoalRate Nd m = (1 - 2 * m) ^ 2 / Nd := by
    unfold withinDemeCoalRate betweenDemeCoalRate
    ring
  have hsq : 0 < (1 - 2 * m) ^ 2 := sq_pos_of_ne_zero (by intro h; apply hm; linarith)
  have hlt : betweenDemeCoalRate Nd m < withinDemeCoalRate Nd m := by
    have hpos : 0 < (1 - 2 * m) ^ 2 / Nd := div_pos hsq hNd
    linarith
  refine ⟨hlt, ?_⟩
  rintro ⟨Ne, h1, h2⟩
  linarith

theorem scalar_Ne_shattering :
    (∀ (N : ℕ), 3 ≤ N → ∀ (μ : ℝ), 0 < μ →
      ∃ A B : Exchangeable3Law,
        A.N = N ∧ B.N = N ∧ A.c = B.c ∧
        expectedPi A.c μ = expectedPi B.c μ ∧
        singletonToPairwiseRatio A.c A.phi3 μ < singletonToPairwiseRatio B.c B.phi3 μ) ∧
    ((∃ A B : Kernel2, A ≠ B ∧ (∀ i j, 0 ≤ A i j ∧ 0 ≤ B i j) ∧
        (∀ i, survival A 1 i = 1 / 2 ∧ survival B 1 i = 1 / 2) ∧
        ∀ n, survival A n = survival B n) ∧
      (recover (survival wfMatrix 1) (survival wfMatrix 2) = wfMatrix ∧
        recover (survival mixedMatrix 1) (survival mixedMatrix 2) = mixedMatrix) ∧
      ¬ ∃ F : (Copy → MeasureTheory.Measure (ℕ → Copy)) → ℝ,
        IsGreatest {r | characteristic wfMatrix r = 0}
          (F (taggedWF independentParent).pathLaw) ∧
        IsGreatest {r | characteristic mixedMatrix r = 0}
          (F taggedMixture.pathLaw)) ∧
    (∃ (N cvSq : Fin 2 → ℝ),
      (∀ t, 0 < N t) ∧ (∀ t, 0 < cvSq t) ∧
      cycleCoalescentNe N cvSq < harmonicMeanCensus N) ∧
    (∀ (Nd m : ℝ), 0 < Nd → 0 < m → m < 1 / 2 →
      betweenDemeCoalRate Nd m < withinDemeCoalRate Nd m ∧
      ¬ ∃ Ne : ℝ, 1 / Ne = withinDemeCoalRate Nd m ∧ 1 / Ne = betweenDemeCoalRate Nd m) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro N hN μ hμ
    have hm := sweepFamilySize_bounds hN
    refine ⟨lazyWFLaw N (sweepFamilySize N) hm.1 hm.2,
      sweepstakesLaw N (sweepFamilySize N) hm.1 hm.2, rfl, rfl, ?_⟩
    exact equal_clock_different_genealogy hN hμ
  · exact ⟨identical_survival_distinct_kernels, physical_pair_recovery,
      no_dominant_pair_multiplier_statistic⟩
  · refine ⟨![10, 20], ![1, 1], ?_, ?_, periodicCensus_cannings_witness.2.2⟩
    · intro t; fin_cases t <;> norm_num
    · intro t; fin_cases t <;> norm_num
  · intro Nd m hNd _ hm2
    exact twoDeme_state_dependent_coalescence hNd (ne_of_lt hm2)

theorem classClock_finite_N_gap {N : ℕ} (hN : 3 ≤ N) :
    sfsRatioOfD (1 / (N : ℝ)) - 1 = 1 / (2 * (3 * (N : ℝ) - 2)) ∧
    0 < sfsRatioOfD (1 / (N : ℝ)) - 1 ∧
    1 / (6 * (N : ℝ)) < sfsRatioOfD (1 / (N : ℝ)) - 1 ∧
    ∀ {ε : ℝ}, 0 < ε → (N : ℝ) < 1 / (6 * ε) → ε < sfsRatioOfD (1 / (N : ℝ)) - 1 := by
  have hNR : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hden2 : 0 < 2 * (3 * (N : ℝ) - 2) := by linarith
  have heq : sfsRatioOfD (1 / (N : ℝ)) - 1 = 1 / (2 * (3 * (N : ℝ) - 2)) := by
    unfold sfsRatioOfD
    have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNpos
    have hden1 : 3 - 2 * (1 / (N : ℝ)) ≠ 0 := by
      have : 1 / (N : ℝ) ≤ 1 := (div_le_one hNpos).mpr (by linarith)
      linarith
    have hden3 : 3 * (N : ℝ) - 2 ≠ 0 := by linarith
    field_simp [hNne, hden1, hden3]
    ring
  have hpos : 0 < sfsRatioOfD (1 / (N : ℝ)) - 1 := by
    rw [heq]
    exact div_pos one_pos hden2
  have hlb : 1 / (6 * (N : ℝ)) < sfsRatioOfD (1 / (N : ℝ)) - 1 := by
    rw [heq]
    exact div_lt_div_of_pos_left one_pos hden2 (by linarith)
  refine ⟨heq, hpos, hlb, ?_⟩
  intro ε hε hNlt
  have h6ε : 0 < 6 * ε := by positivity
  have hprod : (N : ℝ) * (6 * ε) < 1 := (lt_div_iff₀ h6ε).mp hNlt
  have hεlt : ε < 1 / (6 * (N : ℝ)) := by
    rw [lt_div_iff₀ (by positivity)]
    linarith
  exact lt_trans hεlt hlb

theorem exchangeable_binary_pBal_eq_one_third {p_bal p_cat1 p_cat2 : ℝ}
    (heq1 : p_bal = p_cat1) (heq2 : p_bal = p_cat2)
    (hsum : p_bal + p_cat1 + p_cat2 = 1) :
    p_bal = 1 / 3 := by
  linarith

theorem mixture_xi_pBal_eq_one_third {ι : Type*} (s : Finset ι) (w p : ι → ℝ)
    (hw : ∑ i ∈ s, w i = 1) (hp : ∀ i ∈ s, p i = 1 / 3) :
    ∑ i ∈ s, w i * p i = 1 / 3 := by
  calc
    ∑ i ∈ s, w i * p i = ∑ i ∈ s, w i * (1 / 3) := by
      refine sum_congr rfl fun i hi => by rw [hp i hi]
    _ = (∑ i ∈ s, w i) * (1 / 3) := by rw [← sum_mul]
    _ = 1 / 3 := by rw [hw, one_mul]

def strongSeedBankPBal : ℝ := 7 / 23

def strongSeedBankStationaryPBal : ℝ := 49 / 184

def twoDemeOneDemePBal (M Q : ℝ) : ℝ := 1 / 3 - 2 * M / (3 * Q)

theorem nonexchangeable_outside_xi_class :
    (∀ (pBal : ℝ), pBal ≠ 1 / 3 →
      ∀ {ι : Type*} (s : Finset ι) (w p : ι → ℝ),
        ∑ i ∈ s, w i = 1 → (∀ i ∈ s, p i = 1 / 3) → ∑ i ∈ s, w i * p i ≠ pBal) ∧
    strongSeedBankPBal < 1 / 3 ∧
    strongSeedBankStationaryPBal < 1 / 3 ∧
    (∀ M Q : ℝ, 0 < M → 0 < Q → twoDemeOneDemePBal M Q < 1 / 3) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro pBal hne ι s w p hw hp heq
    rw [mixture_xi_pBal_eq_one_third s w p hw hp] at heq
    exact hne heq.symm
  · unfold strongSeedBankPBal; norm_num
  · unfold strongSeedBankStationaryPBal; norm_num
  · intro M Q hM hQ
    unfold twoDemeOneDemePBal
    have hpos : 0 < 2 * M / (3 * Q) := by positivity
    linarith

theorem negative_class_clock_theorem :
    (M_neut_const ⊂ M_neut_demog ∧
      M_neut_demog ⊂ M_struct ∧
      M_struct ⊂ M_sel_demog ∧
      M_sel_demog ⊂ M_pedigree) ∧
    (∀ (N : ℕ), 3 ≤ N → ∀ (μ : ℝ), 0 < μ →
      ∃ A B : Exchangeable3Law,
        A.N = N ∧ B.N = N ∧ A.c = B.c ∧
        expectedPi A.c μ = expectedPi B.c μ ∧
        singletonToPairwiseRatio A.c A.phi3 μ < singletonToPairwiseRatio B.c B.phi3 μ) ∧
    (∀ (N : ℕ), 3 ≤ N → ∀ (ε : ℝ), 0 < ε → (N : ℝ) < 1 / (6 * ε) →
      ε < sfsRatioOfD (1 / (N : ℝ)) - 1) ∧
    (∀ {ι : Type*} (s : Finset ι) (w p : ι → ℝ),
      ∑ i ∈ s, w i = 1 → (∀ i ∈ s, p i = 1 / 3) →
      ∑ i ∈ s, w i * p i ≠ strongSeedBankPBal) ∧
    (¬ ∃ F : (Copy → MeasureTheory.Measure (ℕ → Copy)) → ℝ,
      IsGreatest {r | characteristic wfMatrix r = 0}
        (F (taggedWF independentParent).pathLaw) ∧
      IsGreatest {r | characteristic mixedMatrix r = 0}
        (F taggedMixture.pathLaw)) := by
  refine ⟨assumptionLadder_strict, scalar_Ne_shattering.1, ?_, ?_,
    scalar_Ne_shattering.2.1.2.2⟩
  · intro N hN ε hε hNlt
    exact (classClock_finite_N_gap hN).2.2.2 hε hNlt
  · intro ι s w p hw hp
    have hsb : strongSeedBankPBal ≠ 1 / 3 := by
      unfold strongSeedBankPBal
      norm_num
    exact nonexchangeable_outside_xi_class.1 strongSeedBankPBal hsb s w p hw hp

end Rhone.Statistics.FiniteHistory.EffectiveSizeImpossibility
