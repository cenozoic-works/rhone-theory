/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.TwoLocus.DurrettTwoLocusWFLimit
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd

/-!
# Joint finite-dimensional four-haplotype diffusion limit in two independent WF demes

Durrett 2008, Theorem 8.6, pp. 322–323, for diploid demes of `M = 2 N` gene copies, time
rescaled by `2 N`, and `2 N r_N → R` with `R > 0`:
- Joint raw integer-generation (`m N a / (2 * (N + 1)) → u a`) and fixed-time
  (`⌊(2 * (N + 1)) * u a⌋₊`) finite-dimensional distributions of two independent isolated
  random-mating two-locus Wright–Fisher demes converge weakly to the finite-dimensional
  distributions of the product of the two Durrett four-haplotype diffusions.
-/

@[expose] public section
noncomputable section

namespace Rhone.Diffusion.IndependentDemesDurrettLimit

open MeasureTheory Filter Topology Rhone.MarkovChain Rhone.MarkovChain.WFAllocationLD
open Rhone.Coalescent Rhone.Diffusion Rhone.Diffusion.DurrettTwoLocusLaw
open Rhone.Diffusion.DurrettTwoLocusWFLimit
open scoped NNReal BoundedContinuousFunction

abbrev GameteVec := Fin 2 × Fin 2 → ℝ
abbrev GameteCounts (M : ℕ) := ℕ → AlleleCounts M 4

/-- Joint evaluation of two continuous four-haplotype paths at `k` observation times. -/
def jointGameteEvaluate {k : ℕ} (u : (GametePath × GametePath) × (Fin k → ℝ≥0)) :
    Fin k → GameteVec × GameteVec :=
  fun j => (u.1.1 (u.2 j), u.1.2 (u.2 j))

theorem continuous_jointGameteEvaluate (k : ℕ) : Continuous (@jointGameteEvaluate k) := by
  apply continuous_pi
  intro j
  have hd : Continuous fun u : (GametePath × GametePath) × (Fin k → ℝ≥0) => u.2 j :=
    (continuous_apply j).comp continuous_snd
  exact (continuous_eval.comp ((continuous_fst.comp continuous_fst).prodMk hd)).prodMk
    (continuous_eval.comp ((continuous_snd.comp continuous_fst).prodMk hd))

theorem map_gameteEval_fixed_dates {k : ℕ} (Q : ProbabilityMeasure (GametePath × GametePath))
    (t : Fin k → ℝ≥0) :
    (Q.prod (diracProba t)).map jointGameteEvaluate =
      Q.map (fun w => jointGameteEvaluate (w, t)) := by
  apply Subtype.ext
  change (((Q : Measure (GametePath × GametePath)).prod (Measure.dirac t)).map
      jointGameteEvaluate) =
    (Q : Measure (GametePath × GametePath)).map (fun w => jointGameteEvaluate (w, t))
  rw [Measure.prod_dirac,
    Measure.map_map (continuous_jointGameteEvaluate k).measurable measurable_prodMk_right]
  rfl

theorem product_gamete_moving_fdd {k : ℕ}
    (Pₙ Qₙ : ℕ → ProbabilityMeasure GametePath) {P Q : ProbabilityMeasure GametePath}
    (hP : Tendsto Pₙ atTop (𝓝 P)) (hQ : Tendsto Qₙ atTop (𝓝 Q))
    (t : ℕ → Fin k → ℝ≥0) {u : Fin k → ℝ≥0} (ht : Tendsto t atTop (𝓝 u)) :
    Tendsto (fun N => ((Pₙ N).prod (Qₙ N)).map (fun w => jointGameteEvaluate (w, t N)))
      atTop (𝓝 ((P.prod Q).map (fun w => jointGameteEvaluate (w, u)))) := by
  have hp := (ProbabilityMeasure.continuous_prod.tendsto (P, Q)).comp (hP.prodMk_nhds hQ)
  have hd := (continuous_diracProba.tendsto u).comp ht
  have h := (ProbabilityMeasure.continuous_prod.tendsto (P.prod Q, diracProba u)).comp
    (hp.prodMk_nhds hd)
  have hM := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h
    (continuous_jointGameteEvaluate k)
  simpa only [Function.comp_apply, map_gameteEval_fixed_dates] using hM

theorem integer_generation_vecEval (M : ℕ) (hM : 0 < M) (ω : GameteCounts M) (m : ℕ) :
    vecPath (M : ℝ) (fun j => wfGameteFreq M (ω j)) ((m : ℝ≥0) / M) = wfGameteFreq M (ω m) := by
  ext g
  rw [vecPath_apply]
  have hMr : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have h : (M : ℝ) * (((m : ℝ≥0) / M : ℝ≥0) : ℝ) = m := by
    simp only [NNReal.coe_div, NNReal.coe_natCast]
    field_simp
  rw [h]
  exact interpolate_natCast (fun j => wfGameteFreq M (ω j) g) m

/-- Raw integer-generation observation of two independent `M`-copy two-locus chains. -/
def physicalGametePairObservation {M k : ℕ}
    (m : Fin k → ℕ) (x : GameteCounts M × GameteCounts M) : Fin k → GameteVec × GameteVec :=
  fun j => (wfGameteFreq M (x.1 (m j)), wfGameteFreq M (x.2 (m j)))

theorem measurable_physicalGametePairObservation (M k : ℕ) (m : Fin k → ℕ) :
    Measurable (physicalGametePairObservation (M := M) m) := by
  apply measurable_pi_iff.2
  intro j
  have h : Measurable (wfGameteFreq M) := Measurable.of_discrete
  exact (h.comp ((measurable_pi_apply (m j)).comp measurable_fst)).prodMk
    (h.comp ((measurable_pi_apply (m j)).comp measurable_snd))

/-- Joint finite-dimensional probability law of two independent two-locus WF chains at raw
integer generation times `m : Fin k → ℕ`. -/
def physicalGametePairLaw {M k : ℕ} (C D : FinChain (AlleleCounts M 4))
    (x y : AlleleCounts M 4) (m : Fin k → ℕ) :
    ProbabilityMeasure (Fin k → GameteVec × GameteVec) :=
  ProbabilityMeasure.map (ProbabilityMeasure.prod
    (⟨C.pathLaw x, inferInstance⟩ : ProbabilityMeasure (GameteCounts M))
    (⟨D.pathLaw y, inferInstance⟩ : ProbabilityMeasure (GameteCounts M)))
    (physicalGametePairObservation m)

theorem physicalGametePairLaw_eq_interpolation {M k : ℕ} (hM : 0 < M)
    (r₁ r₂ : ℝ) (hr₁0 : 0 ≤ r₁) (hr₁1 : r₁ ≤ 1) (hr₂0 : 0 ≤ r₂) (hr₂1 : r₂ ≤ 1)
    (x y : AlleleCounts M 4) (m : Fin k → ℕ) :
    physicalGametePairLaw
        (ldWFChain M hM r₁ 0 hr₁0 hr₁1 le_rfl (by norm_num))
        (ldWFChain M hM r₂ 0 hr₂0 hr₂1 le_rfl (by norm_num)) x y m =
      ((ldWFPathLaw M hM r₁ hr₁0 hr₁1 x).prod (ldWFPathLaw M hM r₂ hr₂0 hr₂1 y)).map
        (fun w => jointGameteEvaluate (w, fun j => (m j : ℝ≥0) / M)) := by
  apply Subtype.ext
  let C := ldWFChain M hM r₁ 0 hr₁0 hr₁1 le_rfl (by norm_num)
  let D := ldWFChain M hM r₂ 0 hr₂0 hr₂1 le_rfl (by norm_num)
  let g (ω : GameteCounts M) := vecPath (M : ℝ) (fun j => wfGameteFreq M (ω j))
  let F (w : GametePath × GametePath) := jointGameteEvaluate (w, fun j => (m j : ℝ≥0) / M)
  have hg : Measurable g := measurable_vecPath (wfGameteFreq M) (M : ℝ)
  have hF : Measurable F :=
    (continuous_jointGameteEvaluate k).measurable.comp measurable_prodMk_right
  change ((C.pathLaw x).prod (D.pathLaw y)).map (physicalGametePairObservation m) =
    ((((C.pathLaw x).map g).prod ((D.pathLaw y).map g)).map F)
  rw [Measure.map_prod_map _ _ hg hg, Measure.map_map hF (hg.prodMap hg)]
  congr 1
  funext w j
  simp [F, jointGameteEvaluate, physicalGametePairObservation, g, Prod.map,
    integer_generation_vecEval M hM]

theorem diploidScaledFloor_tendsto (t : ℝ≥0) :
    Tendsto (fun N : ℕ =>
      ((⌊((2 * (N + 1) : ℕ) : ℝ) * (t : ℝ)⌋₊ : ℕ) : ℝ≥0) / ((2 * (N + 1) : ℕ) : ℝ≥0))
      atTop (𝓝 t) := by
  apply NNReal.tendsto_coe.1
  have hMtop : Tendsto (fun N : ℕ => ((2 * (N + 1) : ℕ) : ℝ)) atTop atTop := by
    have h1 : Tendsto (fun N : ℕ => ((N + 1 : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
    simpa [Nat.cast_mul] using h1.const_mul_atTop (by norm_num : (0 : ℝ) < 2)
  have hinv : Tendsto (fun N : ℕ => 1 / ((2 * (N + 1) : ℕ) : ℝ)) atTop (𝓝 0) :=
    hMtop.inv_tendsto_atTop.congr fun N => by simp [one_div]
  have hlow : Tendsto (fun N : ℕ => (t : ℝ) - 1 / ((2 * (N + 1) : ℕ) : ℝ)) atTop (𝓝 (t : ℝ)) := by
    simpa using (tendsto_const_nhds (x := (t : ℝ))).sub hinv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · refine Eventually.of_forall fun N => ?_
    have hNr : (0 : ℝ) < (2 * (N + 1) : ℕ) := by exact_mod_cast (show 0 < 2 * (N + 1) by omega)
    simp only [NNReal.coe_div, NNReal.coe_natCast]
    apply (le_div_iff₀ hNr).2
    have hlt := Nat.lt_floor_add_one (((2 * (N + 1) : ℕ) : ℝ) * (t : ℝ))
    have he : ((t : ℝ) - 1 / ((2 * (N + 1) : ℕ) : ℝ)) * ((2 * (N + 1) : ℕ) : ℝ) =
        ((2 * (N + 1) : ℕ) : ℝ) * (t : ℝ) - 1 := by
      rw [sub_mul, one_div_mul_cancel hNr.ne', mul_comm]
    rw [he]
    linarith
  · refine Eventually.of_forall fun N => ?_
    have hNr : (0 : ℝ) < (2 * (N + 1) : ℕ) := by exact_mod_cast (show 0 < 2 * (N + 1) by omega)
    simp only [NNReal.coe_div, NNReal.coe_natCast]
    apply (div_le_iff₀ hNr).2
    simpa [mul_comm] using Nat.floor_le (mul_nonneg hNr.le t.property)

/-- Source: durrett2008, sec. 8.2, Theorem 8.6, pp. 322–323.
Main theorem (raw moving integer-generation dates): for two independent isolated diploid
random-mating two-locus Wright–Fisher demes of
`2 (N + 1)` gene copies each with strictly positive limiting recombination rates
`2 (N + 1) r₁ N → R₁ > 0` and `2 (N + 1) r₂ N → R₂ > 0`, the joint haplotype-frequency
finite-dimensional distributions converge weakly to those of the product of the two unique
Durrett four-haplotype diffusions. -/
theorem independent_demes_recombination_raw_fdd
    (r₁ r₂ : ℕ → ℝ) (hr₁0 : ∀ N, 0 ≤ r₁ N) (hr₁1 : ∀ N, r₁ N ≤ 1)
    (hr₂0 : ∀ N, 0 ≤ r₂ N) (hr₂1 : ∀ N, r₂ N ≤ 1)
    {R₁ R₂ : ℝ} (hR₁pos : 0 < R₁) (hR₂pos : 0 < R₂)
    (hR₁ : Tendsto (fun N : ℕ => (2 * (N + 1) : ℝ) * r₁ N) atTop (𝓝 R₁))
    (hR₂ : Tendsto (fun N : ℕ => (2 * (N + 1) : ℝ) * r₂ N) atTop (𝓝 R₂))
    (a₁ a₂ : ∀ N, AlleleCounts (2 * (N + 1)) 4) {x₁ x₂ : gameteSimplex 2 2}
    (ha₁ : Tendsto (fun N => wfGameteFreq (2 * (N + 1)) (a₁ N)) atTop (𝓝 x₁.val))
    (ha₂ : Tendsto (fun N => wfGameteFreq (2 * (N + 1)) (a₂ N)) atTop (𝓝 x₂.val)) :
    ∃ P Q : ProbabilityMeasure GametePath,
      IsDurrettFourGameteProcessLaw R₁ x₁ (P : Measure GametePath) ∧
      IsDurrettFourGameteProcessLaw R₂ x₂ (Q : Measure GametePath) ∧
      ∀ (k : ℕ) (m : ℕ → Fin k → ℕ) (u : Fin k → ℝ≥0),
        (∀ j, Tendsto (fun N => ((m N j : ℕ) : ℝ≥0) / ((2 * (N + 1) : ℕ) : ℝ≥0))
          atTop (𝓝 (u j))) →
        Tendsto (fun N => physicalGametePairLaw
            (ldWFChain (2 * (N + 1)) (by omega) (r₁ N) 0 (hr₁0 N) (hr₁1 N) le_rfl (by norm_num))
            (ldWFChain (2 * (N + 1)) (by omega) (r₂ N) 0 (hr₂0 N) (hr₂1 N) le_rfl (by norm_num))
            (a₁ N) (a₂ N) (m N))
          atTop (𝓝 ((P.prod Q).map (fun w => jointGameteEvaluate (w, u)))) := by
  obtain ⟨μ₁, hμ₁⟩ := durrettFourGameteProcessLaw_exists hR₁pos.le x₁
  obtain ⟨μ₂, hμ₂⟩ := durrettFourGameteProcessLaw_exists hR₂pos.le x₂
  let P : ProbabilityMeasure GametePath := ⟨μ₁, hμ₁.isProbabilityMeasure⟩
  let Q : ProbabilityMeasure GametePath := ⟨μ₂, hμ₂.isProbabilityMeasure⟩
  have hPlim := ldWFChain_diploid_pathLaw_tendsto_durrettTwoLocus r₁ hr₁0 hr₁1 hR₁ a₁ ha₁
    (Q := P) hμ₁
  have hQlim := ldWFChain_diploid_pathLaw_tendsto_durrettTwoLocus r₂ hr₂0 hr₂1 hR₂ a₂ ha₂
    (Q := Q) hμ₂
  refine ⟨P, Q, hμ₁, hμ₂, fun k m u hm => ?_⟩
  let t (N : ℕ) (j : Fin k) : ℝ≥0 := ((m N j : ℕ) : ℝ≥0) / ((2 * (N + 1) : ℕ) : ℝ≥0)
  have ht : Tendsto t atTop (𝓝 u) := tendsto_pi_nhds.2 hm
  have h := product_gamete_moving_fdd _ _ hPlim hQlim t ht
  refine h.congr fun N => ?_
  exact (physicalGametePairLaw_eq_interpolation (by omega)
    (r₁ N) (r₂ N) (hr₁0 N) (hr₁1 N) (hr₂0 N) (hr₂1 N) (a₁ N) (a₂ N) (m N)).symm

/-- Source: durrett2008, sec. 8.2, Theorem 8.6, pp. 322–323.
Fixed-date specialization (`⌊2 (N + 1) u_j⌋₊`). -/
theorem independent_demes_recombination_fixed_fdd
    (r₁ r₂ : ℕ → ℝ) (hr₁0 : ∀ N, 0 ≤ r₁ N) (hr₁1 : ∀ N, r₁ N ≤ 1)
    (hr₂0 : ∀ N, 0 ≤ r₂ N) (hr₂1 : ∀ N, r₂ N ≤ 1)
    {R₁ R₂ : ℝ} (hR₁pos : 0 < R₁) (hR₂pos : 0 < R₂)
    (hR₁ : Tendsto (fun N : ℕ => (2 * (N + 1) : ℝ) * r₁ N) atTop (𝓝 R₁))
    (hR₂ : Tendsto (fun N : ℕ => (2 * (N + 1) : ℝ) * r₂ N) atTop (𝓝 R₂))
    (a₁ a₂ : ∀ N, AlleleCounts (2 * (N + 1)) 4) {x₁ x₂ : gameteSimplex 2 2}
    (ha₁ : Tendsto (fun N => wfGameteFreq (2 * (N + 1)) (a₁ N)) atTop (𝓝 x₁.val))
    (ha₂ : Tendsto (fun N => wfGameteFreq (2 * (N + 1)) (a₂ N)) atTop (𝓝 x₂.val)) :
    ∃ P Q : ProbabilityMeasure GametePath,
      IsDurrettFourGameteProcessLaw R₁ x₁ (P : Measure GametePath) ∧
      IsDurrettFourGameteProcessLaw R₂ x₂ (Q : Measure GametePath) ∧
      ∀ (k : ℕ) (u : Fin k → ℝ≥0),
        Tendsto (fun N => physicalGametePairLaw
            (ldWFChain (2 * (N + 1)) (by omega) (r₁ N) 0 (hr₁0 N) (hr₁1 N) le_rfl (by norm_num))
            (ldWFChain (2 * (N + 1)) (by omega) (r₂ N) 0 (hr₂0 N) (hr₂1 N) le_rfl (by norm_num))
            (a₁ N) (a₂ N) (fun j => ⌊((2 * (N + 1) : ℕ) : ℝ) * (u j : ℝ)⌋₊))
          atTop (𝓝 ((P.prod Q).map (fun w => jointGameteEvaluate (w, u)))) := by
  obtain ⟨P, Q, hP, hQ, h⟩ :=
    independent_demes_recombination_raw_fdd r₁ r₂ hr₁0 hr₁1 hr₂0 hr₂1 hR₁pos hR₂pos hR₁ hR₂
      a₁ a₂ ha₁ ha₂
  exact ⟨P, Q, hP, hQ, fun k u => h k _ u (fun j => diploidScaledFloor_tendsto (u j))⟩

/-- Source: durrett2008, sec. 8.2, Theorem 8.6, pp. 322–323.
Two-locus multilocus form (raw moving integer-generation dates; same statement as
`independent_demes_recombination_raw_fdd`). -/
theorem independent_demes_multilocus_raw_fdd
    (r₁ r₂ : ℕ → ℝ) (hr₁0 : ∀ N, 0 ≤ r₁ N) (hr₁1 : ∀ N, r₁ N ≤ 1)
    (hr₂0 : ∀ N, 0 ≤ r₂ N) (hr₂1 : ∀ N, r₂ N ≤ 1)
    {R₁ R₂ : ℝ} (hR₁pos : 0 < R₁) (hR₂pos : 0 < R₂)
    (hR₁ : Tendsto (fun N : ℕ => (2 * (N + 1) : ℝ) * r₁ N) atTop (𝓝 R₁))
    (hR₂ : Tendsto (fun N : ℕ => (2 * (N + 1) : ℝ) * r₂ N) atTop (𝓝 R₂))
    (a₁ a₂ : ∀ N, AlleleCounts (2 * (N + 1)) 4) {x₁ x₂ : gameteSimplex 2 2}
    (ha₁ : Tendsto (fun N => wfGameteFreq (2 * (N + 1)) (a₁ N)) atTop (𝓝 x₁.val))
    (ha₂ : Tendsto (fun N => wfGameteFreq (2 * (N + 1)) (a₂ N)) atTop (𝓝 x₂.val)) :
    ∃ P Q : ProbabilityMeasure GametePath,
      IsDurrettFourGameteProcessLaw R₁ x₁ (P : Measure GametePath) ∧
      IsDurrettFourGameteProcessLaw R₂ x₂ (Q : Measure GametePath) ∧
      ∀ (k : ℕ) (m : ℕ → Fin k → ℕ) (u : Fin k → ℝ≥0),
        (∀ j, Tendsto (fun N => ((m N j : ℕ) : ℝ≥0) / ((2 * (N + 1) : ℕ) : ℝ≥0))
          atTop (𝓝 (u j))) →
        Tendsto (fun N => physicalGametePairLaw
            (ldWFChain (2 * (N + 1)) (by omega) (r₁ N) 0 (hr₁0 N) (hr₁1 N) le_rfl (by norm_num))
            (ldWFChain (2 * (N + 1)) (by omega) (r₂ N) 0 (hr₂0 N) (hr₂1 N) le_rfl (by norm_num))
            (a₁ N) (a₂ N) (m N))
          atTop (𝓝 ((P.prod Q).map (fun w => jointGameteEvaluate (w, u)))) :=
  independent_demes_recombination_raw_fdd r₁ r₂ hr₁0 hr₁1 hr₂0 hr₂1 hR₁pos hR₂pos hR₁ hR₂
    a₁ a₂ ha₁ ha₂

/-- Source: durrett2008, sec. 8.2, Theorem 8.6, pp. 322–323.
Fixed-date specialization (`⌊2 (N + 1) u_j⌋₊`) of the multilocus form. -/
theorem independent_demes_multilocus_fixed_fdd
    (r₁ r₂ : ℕ → ℝ) (hr₁0 : ∀ N, 0 ≤ r₁ N) (hr₁1 : ∀ N, r₁ N ≤ 1)
    (hr₂0 : ∀ N, 0 ≤ r₂ N) (hr₂1 : ∀ N, r₂ N ≤ 1)
    {R₁ R₂ : ℝ} (hR₁pos : 0 < R₁) (hR₂pos : 0 < R₂)
    (hR₁ : Tendsto (fun N : ℕ => (2 * (N + 1) : ℝ) * r₁ N) atTop (𝓝 R₁))
    (hR₂ : Tendsto (fun N : ℕ => (2 * (N + 1) : ℝ) * r₂ N) atTop (𝓝 R₂))
    (a₁ a₂ : ∀ N, AlleleCounts (2 * (N + 1)) 4) {x₁ x₂ : gameteSimplex 2 2}
    (ha₁ : Tendsto (fun N => wfGameteFreq (2 * (N + 1)) (a₁ N)) atTop (𝓝 x₁.val))
    (ha₂ : Tendsto (fun N => wfGameteFreq (2 * (N + 1)) (a₂ N)) atTop (𝓝 x₂.val)) :
    ∃ P Q : ProbabilityMeasure GametePath,
      IsDurrettFourGameteProcessLaw R₁ x₁ (P : Measure GametePath) ∧
      IsDurrettFourGameteProcessLaw R₂ x₂ (Q : Measure GametePath) ∧
      ∀ (k : ℕ) (u : Fin k → ℝ≥0),
        Tendsto (fun N => physicalGametePairLaw
            (ldWFChain (2 * (N + 1)) (by omega) (r₁ N) 0 (hr₁0 N) (hr₁1 N) le_rfl (by norm_num))
            (ldWFChain (2 * (N + 1)) (by omega) (r₂ N) 0 (hr₂0 N) (hr₂1 N) le_rfl (by norm_num))
            (a₁ N) (a₂ N) (fun j => ⌊((2 * (N + 1) : ℕ) : ℝ) * (u j : ℝ)⌋₊))
          atTop (𝓝 ((P.prod Q).map (fun w => jointGameteEvaluate (w, u)))) :=
  independent_demes_recombination_fixed_fdd r₁ r₂ hr₁0 hr₁1 hr₂0 hr₂1 hR₁pos hR₂pos hR₁ hR₂
    a₁ a₂ ha₁ ha₂

end Rhone.Diffusion.IndependentDemesDurrettLimit
