/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.TwoLocus.MoranMinorization
public import Rhone.Diffusion.TwoLocus.MoranSelectedAncestry
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Uniform minorization for the selected two-locus Moran limit -/

@[expose] public section

namespace Rhone.Coalescent

open MeasureTheory ProbabilityTheory MarkovChain Diffusion Set Filter
open scoped NNReal ENNReal

variable {KA KB : ℕ}

private local instance selectedTraceMeasurableSpace {N : ℕ} :
    MeasurableSpace (MoranAncestryTrace N KA KB) := ⊤

private local instance selectedTraceDiscreteMeasurableSpace {N : ℕ} :
    DiscreteMeasurableSpace (MoranAncestryTrace N KA KB) :=
  ⟨fun _ => trivial⟩

private theorem trace_prob_empty_of_survival_bound
    {N : ℕ} (T : FinChain (MoranAncestryTrace N KA KB)) (k : ℕ)
    (C D : ℝ) (hC : 0 < C) (hD : 2 * C ≤ D)
    (hBound : D * T.expectN k (fun a => if 0 < moranAncestrySize a then 1 else 0)
      moranTraceInitial ≤ C) :
    let R := (T.pathLaw moranTraceInitial).map (fun w => w k)
    (1 / 2 : ℝ≥0∞) ≤ R {a | moranAncestrySize a = 0} := by
  intro R
  let S := MoranAncestryTrace N KA KB
  let G : Set S := {a | moranAncestrySize a = 0}
  have hEval : Measurable (fun w : ℕ → S => w k) := measurable_pi_apply k
  let : IsProbabilityMeasure R := (Measure.isProbabilityMeasure_map_iff hEval.aemeasurable).2
    inferInstance
  have hG : MeasurableSet G := MeasurableSet.of_discrete
  have hBad : R.real Gᶜ = T.expectN k (fun a => if 0 < moranAncestrySize a then 1 else 0)
      moranTraceInitial := by
    let J (a : S) : ℝ := if 0 < moranAncestrySize a then 1 else 0
    have hJ : Gᶜ.indicator (1 : S → ℝ) = J := by
      funext a
      simp [G, J, Set.indicator, Nat.pos_iff_ne_zero]
    rw [← integral_indicator_one hG.compl, hJ]
    dsimp only [R]
    rw [integral_map hEval.aemeasurable (Measurable.of_discrete (f := J)).aestronglyMeasurable]
    exact T.integral_eval k J moranTraceInitial
  have hHalf : R.real Gᶜ ≤ 1 / 2 := by
    by_contra! h
    have hD0 : 0 < D := (show 0 < 2 * C by positivity).trans_le hD
    have hlt := mul_lt_mul_of_pos_left h hD0
    rw [← hBad] at hBound
    linarith
  have hReal : (1 / 2 : ℝ) ≤ R.real G := by
    rw [probReal_compl_eq_one_sub hG] at hHalf
    linarith
  change (1 / 2 : ℝ≥0∞) ≤ R G
  apply (ENNReal.toReal_le_toReal (by norm_num) (measure_ne_top _ _)).mp
  simpa only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat,
    Measure.real_def] using hReal

noncomputable def twoLocusSelectedMinorizationLag (θA θB σ : ℝ) : ℝ≥0 :=
  ⟨2 * moranSelectedAncestryBound θA θB σ,
    mul_nonneg (by norm_num) (moranSelectedAncestryBound_pos θA θB σ).le⟩

theorem twoLocusSelectedMinorizationLag_pos (θA θB σ : ℝ) :
    0 < twoLocusSelectedMinorizationLag θA θB σ := by
  exact mul_pos (by norm_num) (moranSelectedAncestryBound_pos θA θB σ)

theorem twoLocus_moranGrid_eventually_uniform_minorization_at_lag
    {θA θB ρ : ℝ} (hθA : 0 < θA) (hθB : 0 < θB) (hρ : 0 ≤ ρ)
    {πA : Fin KA → ℝ} {πB : Fin KB → ℝ}
    (hπA0 : ∀ i, 0 ≤ πA i) (hπB0 : ∀ j, 0 ≤ πB j)
    (hπA : ∑ i, πA i = 1) (hπB : ∑ j, πB j = 1) (i₀ : Fin KA) (σ : ℝ) :
    let t := twoLocusSelectedMinorizationLag θA θB σ
    ∀ᶠ n : ℕ in atTop, ∃ η : ProbabilityMeasure (gameteSimplex KA KB),
      ∀ v, (1 / 2 : ℝ≥0∞) • ((η.map Subtype.val) : Measure (Fin KA × Fin KB → ℝ)) ≤
        (moranGridTransition hθA.le hθB.le hρ hπA0 hπB0 hπA hπB i₀ σ t n v : Measure _) := by
  intro t
  let C := moranSelectedAncestryBound θA θB σ
  have hC : 0 < C := moranSelectedAncestryBound_pos θA θB σ
  filter_upwards [eventually_ge_atTop ⌈2 * (θA + θB + ρ + |σ|)⌉₊] with n hn
  let N := n + moranOffset θA θB ρ σ
  let S := MoranAncestryTrace N KA KB
  let hN : 0 < N := moranOffset_pos θA θB ρ σ n
  let hθN : θA + θB + ρ + |σ| ≤ (N : ℝ) := le_moranOffset θA θB ρ σ n
  have hNlarge : 2 * (θA + θB + ρ + |σ|) ≤ (N : ℝ) :=
    (Nat.le_ceil _).trans (by
      change (↑⌈2 * (θA + θB + ρ + |σ|)⌉₊ : ℝ) ≤ ↑(n + moranOffset θA θB ρ σ)
      exact_mod_cast hn.trans (Nat.le_add_right _ _))
  let k := ⌈(N : ℝ) ^ 2 * (t : ℝ)⌉₊
  let T := moranSelectedTraceChain hN σ hθA.le hθB.le hρ hθN hπA0 hπB0 hπA hπB i₀
  let R := (T.pathLaw moranTraceInitial).map (fun w => w k)
  let G : Set S := {a | moranAncestrySize a = 0}
  have hG : MeasurableSet G := MeasurableSet.of_discrete
  have hEval : Measurable (fun w : ℕ → S => w k) := measurable_pi_apply k
  let : IsProbabilityMeasure R := (Measure.isProbabilityMeasure_map_iff hEval.aemeasurable).2
    inferInstance
  have hk : 2 * C ≤ (k : ℝ) * ((N : ℝ) ^ 2)⁻¹ := by
    change (t : ℝ) ≤ (k : ℝ) * ((N : ℝ) ^ 2)⁻¹
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
    exact Nat.le_ceil _
  have hHalf : (1 / 2 : ℝ≥0∞) ≤ R G :=
    trace_prob_empty_of_survival_bound T k C _ hC hk
      (moranSelectedTraceChain_ancestry_bound hθA hθB hρ σ hπA0 hπB0 hπA hπB i₀
        hN hθN hNlarge k moranTraceInitial)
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
    have hs : a.activeA.card + a.activeB.card = 0 := ha
    have haA : a.activeA = ∅ := Finset.card_eq_zero.mp (by omega)
    have haB : a.activeB = ∅ := Finset.card_eq_zero.mp (by omega)
    exact congrArg (moranFreq N) (moranTrace_output_eq_of_empty haA haB v₀ x)
  have hFull : (R.map (out x)).map Subtype.val =
      (moranGridTransition hθA.le hθB.le hρ
        hπA0 hπB0 hπA hπB i₀ σ t n x : Measure _) := by
    let C := moranChain hθA.le hθB.le hρ
      hπA0 hπB0 hπA hπB i₀ σ n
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
    exact moranSelectedTraceChain_expectN_output hθA.le hθB.le hρ hπA0 hπB0 hπA hπB i₀ σ n k g x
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

theorem twoLocus_moranGrid_eventually_uniform_minorization
    {θA θB ρ : ℝ} (hθA : 0 < θA) (hθB : 0 < θB) (hρ : 0 ≤ ρ)
    {πA : Fin KA → ℝ} {πB : Fin KB → ℝ}
    (hπA0 : ∀ i, 0 ≤ πA i) (hπB0 : ∀ j, 0 ≤ πB j)
    (hπA : ∑ i, πA i = 1) (hπB : ∑ j, πB j = 1) (i₀ : Fin KA) (σ : ℝ) :
    ∃ t : ℝ≥0, 0 < t ∧ ∀ᶠ n : ℕ in atTop, ∃ η : ProbabilityMeasure (gameteSimplex KA KB),
      ∀ v, (1 / 2 : ℝ≥0∞) • ((η.map Subtype.val) : Measure (Fin KA × Fin KB → ℝ)) ≤
        (moranGridTransition hθA.le hθB.le hρ hπA0 hπB0 hπA hπB i₀ σ t n v : Measure _) := by
  exact ⟨_, twoLocusSelectedMinorizationLag_pos θA θB σ,
    twoLocus_moranGrid_eventually_uniform_minorization_at_lag hθA hθB hρ
      hπA0 hπB0 hπA hπB i₀ σ⟩

theorem twoLocus_transition_uniform_minorization_at_lag
    {θA θB ρ : ℝ} (hθA : 0 < θA) (hθB : 0 < θB) (hρ : 0 ≤ ρ)
    {πA : Fin KA → ℝ} {πB : Fin KB → ℝ}
    (hπA0 : ∀ i, 0 ≤ πA i) (hπB0 : ∀ j, 0 ≤ πB j)
    (hπA : ∑ i, πA i = 1) (hπB : ∑ j, πB j = 1) {i₀ : Fin KA} {σ : ℝ}
    (κ : Kernel (gameteSimplex KA KB) C(ℝ≥0, Fin KA × Fin KB → ℝ))
    (hκ : ∀ x, IsTwoLocusProcessLaw θA θB ρ πA πB i₀ σ (Measure.dirac x) (κ x)) :
    let t := twoLocusSelectedMinorizationLag θA θB σ
    ∃ η : ProbabilityMeasure (gameteSimplex KA KB),
      ∀ x, (1 / 2 : ℝ≥0∞) • (η : Measure (gameteSimplex KA KB)) ≤ twoLocusTransition κ t x := by
  classical
  intro t
  have hg := twoLocus_moranGrid_eventually_uniform_minorization_at_lag
    hθA hθB hρ hπA0 hπB0 hπA hπB i₀ σ
  have hKB : Nonempty (Fin KB) := by
    by_contra hab
    let : IsEmpty (Fin KB) := not_nonempty_iff.mp hab
    simp at hπB
  let v : MoranPopulation 1 KA KB := fun _ => (i₀, Classical.choice hKB)
  let x₀ : gameteSimplex KA KB := ⟨moranFreq 1 v, moranFreq_mem_gameteSimplex (by decide) v⟩
  let η (n : ℕ) : ProbabilityMeasure (gameteSimplex KA KB) :=
    if h : ∃ μ : ProbabilityMeasure (gameteSimplex KA KB),
      ∀ v, (1 / 2 : ℝ≥0∞) • ((μ.map Subtype.val) : Measure (Fin KA × Fin KB → ℝ)) ≤
        (moranGridTransition hθA.le hθB.le hρ hπA0 hπB0 hπA hπB i₀ σ t n v : Measure _) then
        Classical.choose h else ⟨Measure.dirac x₀, inferInstance⟩
  have hcoe : (((1 / 2 : ℝ≥0) : ℝ≥0∞)) = 1 / 2 := by norm_num
  have h := twoLocusTransition_minorization_of_moran_grid hθA.le hθB.le hρ hπA0 hπB0 hπA hπB
    i₀ σ κ hκ t (1 / 2) η
  simp only [hcoe] at h
  apply h
  filter_upwards [hg] with n hn v
  have he : η n = Classical.choose hn := dite_eq_left hn
  rw [he]
  exact Classical.choose_spec hn v

theorem twoLocus_transition_uniform_minorization
    {θA θB ρ : ℝ} (hθA : 0 < θA) (hθB : 0 < θB) (hρ : 0 ≤ ρ)
    {πA : Fin KA → ℝ} {πB : Fin KB → ℝ}
    (hπA0 : ∀ i, 0 ≤ πA i) (hπB0 : ∀ j, 0 ≤ πB j)
    (hπA : ∑ i, πA i = 1) (hπB : ∑ j, πB j = 1) {i₀ : Fin KA} {σ : ℝ}
    (κ : Kernel (gameteSimplex KA KB) C(ℝ≥0, Fin KA × Fin KB → ℝ))
    (hκ : ∀ x, IsTwoLocusProcessLaw θA θB ρ πA πB i₀ σ (Measure.dirac x) (κ x)) :
    ∃ t : ℝ≥0, 0 < t ∧ ∃ η : ProbabilityMeasure (gameteSimplex KA KB),
      ∀ x, (1 / 2 : ℝ≥0∞) • (η : Measure (gameteSimplex KA KB)) ≤ twoLocusTransition κ t x := by
  exact ⟨_, twoLocusSelectedMinorizationLag_pos θA θB σ,
    twoLocus_transition_uniform_minorization_at_lag hθA hθB hρ hπA0 hπB0 hπA hπB κ hκ⟩

end Rhone.Coalescent
