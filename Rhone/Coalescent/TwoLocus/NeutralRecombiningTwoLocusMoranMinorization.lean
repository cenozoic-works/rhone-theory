/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.TwoLocus.MoranMinorization
public import Rhone.Diffusion.TwoLocus.MoranRecombiningTrace
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Uniform minorization for neutral Moran mutation and recombination -/

@[expose] public section

namespace Rhone.Coalescent

open MeasureTheory ProbabilityTheory MarkovChain Diffusion Set Filter
open scoped NNReal ENNReal

variable {KA KB : ℕ}

private local instance recombiningTraceMeasurableSpace {N : ℕ} :
    MeasurableSpace (MoranAncestryTrace N KA KB) := ⊤

private local instance recombiningTraceDiscreteMeasurableSpace {N : ℕ} :
    DiscreteMeasurableSpace (MoranAncestryTrace N KA KB) :=
  ⟨fun _ => trivial⟩

private theorem trace_prob_all_dependencies_empty
    {N : ℕ} (hN : 0 < N) {θA θB ρ : ℝ} (hθA : 0 < θA) (hθB : 0 < θB) (hρ : 0 ≤ ρ)
    (hθN : θA + θB + ρ ≤ N) {πA : Fin KA → ℝ} {πB : Fin KB → ℝ}
    (hπA0 : ∀ i, 0 ≤ πA i) (hπB0 : ∀ j, 0 ≤ πB j)
    (hπA : ∑ i, πA i = 1) (hπB : ∑ j, πB j = 1) (k : ℕ)
    (hk : 2 * (2 + θA⁻¹ + θB⁻¹) ≤ (k : ℝ) * (1 / (N : ℝ) ^ 2)) :
    let T := moranRecombiningTraceChain hN hθA.le hθB.le hρ hθN hπA0 hπB0 hπA hπB
    let R := (T.pathLaw moranTraceInitial).map (fun w => w k)
    (1 / 2 : ℝ≥0∞) ≤ R {a | a.activeA = ∅ ∧ a.activeB = ∅} := by
  intro T R
  let S := MoranAncestryTrace N KA KB
  let G : Set S := {a | a.activeA = ∅ ∧ a.activeB = ∅}
  let J (s : Finset (Fin N)) : ℝ := if s.Nonempty then 1 else 0
  let D := (k : ℝ) * (1 / (N : ℝ) ^ 2)
  have hEval : Measurable (fun w : ℕ → S => w k) := measurable_pi_apply k
  let : IsProbabilityMeasure R := (Measure.isProbabilityMeasure_map_iff hEval.aemeasurable).2
    inferInstance
  have hG : MeasurableSet G := MeasurableSet.of_discrete
  have hTest (f : S → ℝ) : integral R f = T.expectN k f moranTraceInitial := by
    dsimp only [R]
    rw [integral_map hEval.aemeasurable (Measurable.of_discrete (f := f)).aestronglyMeasurable]
    exact T.integral_eval k f moranTraceInitial
  have hA : D * integral R (fun a => J a.activeA) ≤ θA⁻¹ + 1 := by
    rw [hTest]
    change D * (moranRecombiningTraceChain hN hθA.le hθB.le hρ hθN hπA0 hπB0 hπA hπB).expectN
      k (fun a => J a.activeA) moranTraceInitial ≤ _
    rw [moranRecombiningTraceChain_expectN_activeA]
    exact moranDependencyChain_A_expected_nonempty_le hN hθA hθB.le
      ((le_add_of_nonneg_right hρ).trans hθN)
      hπA0 hπB0 hπA hπB k _
  have hB : D * (integral R (fun a => J a.activeB)) ≤ θB⁻¹ + 1 := by
    rw [hTest]
    change D * (moranRecombiningTraceChain hN hθA.le hθB.le hρ hθN hπA0 hπB0 hπA hπB).expectN
      k (fun a => J a.activeB) moranTraceInitial ≤ _
    rw [moranRecombiningTraceChain_expectN_activeB]
    exact moranDependencyChain_B_expected_nonempty_le hN hθA.le hθB
      ((le_add_of_nonneg_right hρ).trans hθN)
      hπA0 hπB0 hπA hπB k _
  have hBad : R.real Gᶜ ≤
      integral R (fun a => J a.activeA) + integral R (fun a => J a.activeB) := by
    rw [← integral_indicator_one hG.compl, ← integral_add Integrable.of_finite Integrable.of_finite]
    apply integral_mono Integrable.of_finite Integrable.of_finite
    intro a
    by_cases ha : a.activeA = ∅ <;> by_cases hb : a.activeB = ∅ <;>
      simp [G, J, ha, hb, Finset.nonempty_iff_ne_empty]
  have hD : 0 < D := (show 0 < 2 * (2 + θA⁻¹ + θB⁻¹) by positivity).trans_le hk
  have hBound := mul_le_mul_of_nonneg_left hBad hD.le
  have hHalf : R.real Gᶜ ≤ 1 / 2 := by
    by_contra! h
    have hlt := mul_lt_mul_of_pos_left h hD
    have hD' : 2 * (2 + θA⁻¹ + θB⁻¹) ≤ D := hk
    rw [mul_add] at hBound
    linarith
  have hReal : (1 / 2 : ℝ) ≤ R.real G := by
    rw [probReal_compl_eq_one_sub hG] at hHalf
    linarith
  change (1 / 2 : ℝ≥0∞) ≤ R G
  apply (ENNReal.toReal_le_toReal (by norm_num) (measure_ne_top _ _)).mp
  simpa only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat,
    Measure.real_def] using hReal

theorem neutral_recombining_twoLocus_moranGrid_uniform_minorization
    {θA θB ρ : ℝ} (hθA : 0 < θA) (hθB : 0 < θB) (hρ : 0 ≤ ρ)
    {πA : Fin KA → ℝ} {πB : Fin KB → ℝ}
    (hπA0 : ∀ i, 0 ≤ πA i) (hπB0 : ∀ j, 0 ≤ πB j)
    (hπA : ∑ i, πA i = 1) (hπB : ∑ j, πB j = 1) (i₀ : Fin KA) :
    let t : ℝ≥0 := ⟨2 * (2 + θA⁻¹ + θB⁻¹), by positivity⟩
    ∀ n : ℕ, ∃ η : ProbabilityMeasure (gameteSimplex KA KB),
      ∀ v, (1 / 2 : ℝ≥0∞) • ((η.map Subtype.val) : Measure (Fin KA × Fin KB → ℝ)) ≤
        (moranGridTransition hθA.le hθB.le hρ
          hπA0 hπB0 hπA hπB i₀ 0 t n v : Measure _) := by
  intro t n
  let N := n + moranOffset θA θB ρ 0
  let S := MoranAncestryTrace N KA KB
  let hN : 0 < N := moranOffset_pos θA θB ρ 0 n
  let hθN : θA + θB + ρ ≤ (N : ℝ) := by
    change θA + θB + ρ ≤ ((n + moranOffset θA θB ρ 0 : ℕ) : ℝ)
    simpa only [add_zero, abs_zero] using le_moranOffset θA θB ρ 0 n
  let k := ⌈(N : ℝ) ^ 2 * (t : ℝ)⌉₊
  let T := moranRecombiningTraceChain hN hθA.le hθB.le hρ hθN hπA0 hπB0 hπA hπB
  let R := (T.pathLaw moranTraceInitial).map (fun w => w k)
  let G : Set S := {a | a.activeA = ∅ ∧ a.activeB = ∅}
  have hG : MeasurableSet G := MeasurableSet.of_discrete
  have hEval : Measurable (fun w : ℕ → S => w k) := measurable_pi_apply k
  let : IsProbabilityMeasure R := (Measure.isProbabilityMeasure_map_iff hEval.aemeasurable).2
    inferInstance
  have hk : 2 * (2 + θA⁻¹ + θB⁻¹) ≤ (k : ℝ) * (1 / (N : ℝ) ^ 2) := by
    change (t : ℝ) ≤ (k : ℝ) * (1 / (N : ℝ) ^ 2)
    rw [← div_eq_mul_one_div, le_div_iff₀ (by positivity), mul_comm]
    exact Nat.le_ceil _
  have hHalf : (1 / 2 : ℝ≥0∞) ≤ R G :=
    trace_prob_all_dependencies_empty hN hθA hθB hρ hθN hπA0 hπB0 hπA hπB k hk
  have hKB : Nonempty (Fin KB) := by
    by_contra hab
    let : IsEmpty (Fin KB) := not_nonempty_iff.mp hab
    simp at hπB
  let v₀ : MoranPopulation N KA KB := fun _ => (i₀, Classical.choice hKB)
  let out (x : MoranPopulation N KA KB) (a : S) : gameteSimplex KA KB :=
    ⟨moranFreq N (a.output x), moranFreq_mem_gameteSimplex hN _⟩
  have hout (x : MoranPopulation N KA KB) : Measurable (out x) := Measurable.of_discrete
  let P := (R.restrict G).map (out v₀)
  let p := R G
  have hp0 : p ≠ 0 := (by norm_num : (0 : ℝ≥0∞) < 1 / 2).trans_le hHalf |>.ne'
  have hpt : p ≠ ∞ := measure_ne_top R G
  have hP : P univ = p := by rw [Measure.map_apply (hout v₀) MeasurableSet.univ, preimage_univ,
    Measure.restrict_apply MeasurableSet.univ, univ_inter]
  let η : ProbabilityMeasure (gameteSimplex KA KB) := ⟨p⁻¹ • P, ⟨by
    rw [Measure.smul_apply, smul_eq_mul, hP, ENNReal.inv_mul_cancel hp0 hpt]⟩⟩
  have hRecover : p • (η : Measure (gameteSimplex KA KB)) = P := by
    change p • (p⁻¹ • P) = _
    rw [smul_smul, ENNReal.mul_inv_cancel hp0 hpt, one_smul]
  refine ⟨η, fun x => ?_⟩
  have hAg : (R.restrict G).map (out v₀) = (R.restrict G).map (out x) := by
    apply Measure.map_congr
    filter_upwards [ae_restrict_mem hG] with a ha
    apply Subtype.ext
    exact congrArg (moranFreq N) (moranTrace_output_eq_of_empty ha.1 ha.2 v₀ x)
  have hFull : (R.map (out x)).map Subtype.val =
      (moranGridTransition hθA.le hθB.le hρ
        hπA0 hπB0 hπA hπB i₀ 0 t n x : Measure _) := by
    let C := moranChain hθA.le hθB.le hρ
      hπA0 hπB0 hπA hπB i₀ 0 n
    apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro f
    have hRaw : Measurable (fun w : ℕ → MoranPopulation N KA KB => moranFreq N (w k)) :=
      (measurable_of_finite (moranFreq N)).comp (measurable_pi_apply k)
    change integral ((R.map (out x)).map Subtype.val) f =
      integral ((C.pathLaw x).map (fun w => moranFreq N (w k))) f
    rw [Measure.map_map measurable_subtype_coe (hout x),
      integral_map (measurable_subtype_coe.comp (hout x)).aemeasurable
        f.continuous.aestronglyMeasurable,
      integral_map hRaw.aemeasurable f.continuous.aestronglyMeasurable]
    change integral R (fun a => f (moranFreq N (a.output x))) =
      integral (C.pathLaw x) (fun w => f (moranFreq N (w k)))
    dsimp only [R]
    let g (v : MoranPopulation N KA KB) := f (moranFreq N v)
    let F (a : MoranAncestryTrace N KA KB) := g (a.output x)
    rw [integral_map hEval.aemeasurable (Measurable.of_discrete (f := F)).aestronglyMeasurable]
    change integral (T.pathLaw moranTraceInitial) (fun w => F (w k)) =
      integral (C.pathLaw x) (fun w => g (w k))
    rw [T.integral_eval k F moranTraceInitial, C.integral_eval k g x]
    exact moranRecombiningTraceChain_expectN_output hθA.le hθB.le hρ hπA0 hπB0 hπA hπB n k g x
  rw [ProbabilityMeasure.toMeasure_map, ← Measure.map_smul _ measurable_subtype_coe.aemeasurable,
    ← hFull]
  apply Measure.map_mono _ measurable_subtype_coe
  calc
    _ ≤ p • (η : Measure (gameteSimplex KA KB)) := by
      intro A
      simp only [Measure.smul_apply, smul_eq_mul]
      exact mul_le_mul_of_nonneg_right hHalf bot_le
    _ = _ := hRecover.trans hAg
    _ ≤ _ := Measure.map_mono Measure.restrict_le_self (hout x)

theorem neutral_recombining_twoLocus_transition_uniform_minorization
    {θA θB ρ : ℝ} (hθA : 0 < θA) (hθB : 0 < θB) (hρ : 0 ≤ ρ)
    {πA : Fin KA → ℝ} {πB : Fin KB → ℝ}
    (hπA0 : ∀ i, 0 ≤ πA i) (hπB0 : ∀ j, 0 ≤ πB j)
    (hπA : ∑ i, πA i = 1) (hπB : ∑ j, πB j = 1) {i₀ : Fin KA}
    (κ : Kernel (gameteSimplex KA KB) C(ℝ≥0, Fin KA × Fin KB → ℝ))
    (hκ : ∀ x, IsTwoLocusProcessLaw θA θB ρ πA πB i₀ 0 (Measure.dirac x) (κ x)) :
    let t : ℝ≥0 := ⟨2 * (2 + θA⁻¹ + θB⁻¹), by positivity⟩
    ∃ η : ProbabilityMeasure (gameteSimplex KA KB),
      ∀ x, (1 / 2 : ℝ≥0∞) • (η : Measure (gameteSimplex KA KB)) ≤ twoLocusTransition κ t x := by
  intro t
  have hg := neutral_recombining_twoLocus_moranGrid_uniform_minorization
    hθA hθB hρ hπA0 hπB0 hπA hπB i₀
  dsimp only at hg
  choose η hη using hg
  have h := twoLocusTransition_minorization_of_moran_grid hθA.le hθB.le
    hρ hπA0 hπB0 hπA hπB i₀ 0 κ hκ t (1 / 2) η
  have hcoe : (((1 / 2 : ℝ≥0) : ℝ≥0∞)) = 1 / 2 := by norm_num
  simp only [hcoe] at h
  exact h (Eventually.of_forall fun n v => hη n v)

end Rhone.Coalescent
