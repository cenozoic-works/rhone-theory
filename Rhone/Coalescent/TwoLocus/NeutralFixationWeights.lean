/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.TwoLocus.BothZeroTerminalLaw
public import Rhone.Coalescent.TwoLocus.FixedFaceMixtureConvergence
public import Rhone.Diffusion.TwoLocus.LDRelaxation

/-! # Exact neutral fixation weights and the recombination correction -/

@[expose] public section

namespace Rhone.Coalescent

open MeasureTheory ProbabilityTheory MvPolynomial Diffusion Set Filter Topology Finset
open scoped NNReal ENNReal

variable {KA KB : ℕ} {θA θB ρ : ℝ} {πA : Fin KA → ℝ} {πB : Fin KB → ℝ}
variable {i₀ : Fin KA} {σ : ℝ} {ν : Measure (gameteSimplex KA KB)}
variable {P : Measure C(ℝ≥0, Fin KA × Fin KB → ℝ)}

private theorem IsTwoLocusProcessLaw.polynomialMean_eq_initial_of_generator_zero
    (hP : IsTwoLocusProcessLaw θA θB ρ πA πB i₀ σ ν P)
    (f : MvPolynomial (Fin KA × Fin KB) ℝ)
    (hg : ∀ x ∈ gameteSimplex KA KB, eval x (twoLocusGenerator θA θB ρ πA πB i₀ σ f) = 0)
    {t : ℝ} (ht : 0 ≤ t) :
    twoLocusPolynomialMean P f t = ∫ x : gameteSimplex KA KB, eval x.val f ∂ν := by
  have hG (u : ℝ) : twoLocusPolynomialMean P
      (twoLocusGenerator θA θB ρ πA πB i₀ σ f) u = 0 := by
    apply integral_eq_zero_of_ae
    exact hP.mem.mono fun w hw => hg _ (hw u.toNNReal)
  rw [hP.polynomialMean_eq_initial_add_integral f ht, hP.polynomialMean_eq_initial]
  simp only [hG, intervalIntegral.integral_zero, add_zero]

private theorem IsTwoLocusProcessLaw.real_event_eq_integral_of_polynomial_limit
    (hP : IsTwoLocusProcessLaw θA θB ρ πA πB i₀ σ ν P)
    (f : MvPolynomial (Fin KA × Fin KB) ℝ)
    (hg : ∀ x ∈ gameteSimplex KA KB, eval x (twoLocusGenerator θA θB ρ πA πB i₀ σ f) = 0)
    (E : Set C(ℝ≥0, Fin KA × Fin KB → ℝ)) (hE : MeasurableSet E)
    (hl : ∀ᵐ w ∂P, ∀ᶠ n : ℕ in atTop,
      eval (w (n : ℝ≥0)) f = E.indicator (fun _ => (1 : ℝ)) w) :
    P.real E = ∫ x : gameteSimplex KA KB, eval x.val f ∂ν := by
  let : IsProbabilityMeasure P := hP.isProbabilityMeasure
  obtain ⟨B, hB⟩ := exists_bound_eval_gameteSimplex f
  let F (n : ℕ) (w : C(ℝ≥0, Fin KA × Fin KB → ℝ)) := eval (w (n : ℝ≥0)) f
  have hD := tendsto_integral_of_dominated_convergence (μ := P) (F := F) (fun _ => B)
    (fun n => ((MvPolynomial.continuous_eval f).comp
      (continuous_eval_const _)).aestronglyMeasurable)
    (integrable_const _) (fun n => hP.mem.mono fun w hw => hB _ (hw _))
    (hl.mono fun w hw => (tendsto_congr' hw).2 tendsto_const_nhds)
  have hmean (n : ℕ) : (∫ w, F n w ∂P) = ∫ x : gameteSimplex KA KB, eval x.val f ∂ν := by
    simpa only [F, twoLocusPolynomialMean, Real.toNNReal_natCast] using
      hP.polynomialMean_eq_initial_of_generator_zero f hg (Nat.cast_nonneg n)
  simp_rw [hmean, integral_indicator_const _ hE, smul_eq_mul, mul_one] at hD
  exact tendsto_nhds_unique hD tendsto_const_nhds

private theorem eval_margA_fixedFace
    {x : gameteSimplex KA KB} {a : Fin KA} (hx : x ∈ twoLocusFixedAFace a)
    (i : Fin KA) : eval x.val (margA (KB := KB) i) = if i = a then 1 else 0 := by
  have hzero (j : Fin KA) (hj : j ≠ a) : eval x.val (margA (KB := KB) j) = 0 := by
    simp [margA, show ∀ k, x.val (j, k) = 0 from hx j hj]
  by_cases hi : i = a
  · subst i
    have hsum := sum_eval_margA x.property.2
    rw [sum_eq_single a (fun j _ hj => hzero j hj)
      (fun ha => (ha (mem_univ a)).elim)] at hsum
    simp [hsum]
  · simp [hi, hzero i hi]

private theorem eval_margB_fixedFace
    {x : gameteSimplex KA KB} {a : Fin KB} (hx : x ∈ twoLocusFixedBFace a)
    (i : Fin KB) : eval x.val (margB (KA := KA) i) = if i = a then 1 else 0 := by
  have hzero (j : Fin KB) (hj : j ≠ a) : eval x.val (margB (KA := KA) j) = 0 := by
    simp [margB, show ∀ k, x.val (k, j) = 0 from hx j hj]
  by_cases hi : i = a
  · subst i
    have hsum := sum_eval_margB x.property.2
    rw [sum_eq_single a (fun j _ hj => hzero j hj)
      (fun ha => (ha (mem_univ a)).elim)] at hsum
    simp [hsum]
  · simp [hi, hzero i hi]

private theorem eventual_face_polynomial_indicator
    {ι : Type*} [DecidableEq ι]
    (F : ι → Set (gameteSimplex KA KB)) (i : ι)
    (f : MvPolynomial (Fin KA × Fin KB) ℝ)
    (hvalue : ∀ j (x : gameteSimplex KA KB), x ∈ F j → eval x.val f = if i = j then 1 else 0)
    (hcover : ∀ᵐ w ∂P, ∃ j, w ∈ twoLocusEventuallyInAlleleFace (F j)) :
    ∀ᵐ w ∂P, ∀ᶠ n : ℕ in atTop, eval (w (n : ℝ≥0)) f =
      (twoLocusEventuallyInAlleleFace (F i)).indicator (fun _ => (1 : ℝ)) w := by
  filter_upwards [hcover] with w hw
  obtain ⟨j, s, hs⟩ := hw
  have hGet (j : ι) {s : ℕ}
      (h : ∀ t : ℝ≥0, w ((s : ℝ≥0) + t) ∈ Subtype.val '' F j) {n : ℕ} (hn : s ≤ n) :
      eval (w (n : ℝ≥0)) f = if i = j then 1 else 0 := by
    have hh : (s : ℝ≥0) ≤ (n : ℝ≥0) := by exact_mod_cast hn
    obtain ⟨x, hx, he⟩ := h ((n : ℝ≥0) - s)
    rw [add_tsub_cancel_of_le hh] at he
    rw [← he]
    exact hvalue j x hx
  filter_upwards [eventually_ge_atTop s] with n hn
  have h := hGet j hs hn
  by_cases hij : i = j
  · subst j
    rw [indicator_of_mem (show w ∈ twoLocusEventuallyInAlleleFace (F i) from ⟨s, hs⟩)]
    simpa only [eq_self, ite_true] using h
  · have hno : w ∉ twoLocusEventuallyInAlleleFace (F i) := by
      rintro ⟨k, hk⟩
      have hs' := hGet j hs (Nat.le_add_right s k)
      have hk' := hGet i hk (Nat.le_add_left k s)
      rw [ite_eq_right hij] at hs'
      simp only [eq_self, ite_true] at hk'
      exact zero_ne_one (hs'.symm.trans hk')
    rw [indicator_of_notMem hno]
    rwa [ite_eq_right hij] at h

theorem IsTwoLocusProcessLaw.neutral_fixedAFace_weight
    (hP : IsTwoLocusProcessLaw 0 θB ρ πA πB i₀ 0 ν P)
    (hθB : 0 ≤ θB) (hρ : 0 ≤ ρ)
    (hπA0 : ∀ i, 0 ≤ πA i) (hπB0 : ∀ j, 0 ≤ πB j)
    (hπA : ∑ i, πA i = 1) (hπB : ∑ j, πB j = 1) (a : Fin KA) :
    P.real (twoLocusEventuallyInAlleleFace (twoLocusFixedAFace a)) =
      ∫ x : gameteSimplex KA KB, eval x.val (margA (KB := KB) a) ∂ν := by
  refine hP.real_event_eq_integral_of_polynomial_limit (margA (KB := KB) a) ?_
    _ (measurableSet_twoLocusEventuallyInAlleleFace (isClosed_twoLocusFixedAFace a)) ?_
  · intro x hx
    rw [eval_twoLocusGenerator_margA_eq_sum]
    simp only [twoLocusDrift, map_add, map_mul, eval_C, zero_mul, add_zero]
    rw [sum_eval_neutralDrift_row 0 θB ρ πA hπB hx.2 a, zero_mul]
  · apply eventual_face_polynomial_indicator twoLocusFixedAFace a
    · intro j x hx
      exact eval_margA_fixedFace hx a
    · exact (hP.eventually_forever_fixedA_of_zero_mutation hθB hρ hπA0 hπB0 hπA hπB).mono
        fun _ ⟨n, j, hj⟩ => ⟨j, n, hj⟩

theorem IsTwoLocusProcessLaw.neutral_fixedBFace_weight
    (hP : IsTwoLocusProcessLaw θA 0 ρ πA πB i₀ 0 ν P)
    (hθA : 0 ≤ θA) (hρ : 0 ≤ ρ)
    (hπA0 : ∀ i, 0 ≤ πA i) (hπB0 : ∀ j, 0 ≤ πB j)
    (hπA : ∑ i, πA i = 1) (hπB : ∑ j, πB j = 1) (a : Fin KB) :
    P.real (twoLocusEventuallyInAlleleFace (twoLocusFixedBFace a)) =
      ∫ x : gameteSimplex KA KB, eval x.val (margB (KA := KA) a) ∂ν := by
  refine hP.real_event_eq_integral_of_polynomial_limit (margB (KA := KA) a) ?_
    _ (measurableSet_twoLocusEventuallyInAlleleFace (isClosed_twoLocusFixedBFace a)) ?_
  · intro x hx
    rw [eval_twoLocusGenerator_margB_eq_sum]
    simp only [twoLocusDrift, map_add, map_mul, eval_C, zero_mul, add_zero]
    rw [sum_eval_neutralDrift_col θA 0 ρ πB hπA hx.2 a, zero_mul]
  · apply eventual_face_polynomial_indicator twoLocusFixedBFace a
    · intro j x hx
      exact eval_margB_fixedFace hx a
    · exact (hP.eventually_forever_fixedB_of_zero_mutation hθA hρ hπA0 hπB0 hπA hπB).mono
        fun _ ⟨n, j, hj⟩ => ⟨j, n, hj⟩

noncomputable def twoLocusNeutralFixationPolynomial (ρ : ℝ) (g : Fin KA × Fin KB) :
    MvPolynomial (Fin KA × Fin KB) ℝ :=
  X g - C (ρ / (2 + ρ)) * (X g - margA g.1 * margB g.2)

theorem eval_twoLocusNeutralFixationPolynomial
    (hρ : 0 ≤ ρ) (g : Fin KA × Fin KB) (x : Fin KA × Fin KB → ℝ) :
    eval x (twoLocusNeutralFixationPolynomial ρ g) =
      (2 * x g + ρ * (eval x (margA g.1) * eval x (margB g.2))) / (2 + ρ) := by
  have hn : 2 + ρ ≠ 0 := by positivity
  simp only [twoLocusNeutralFixationPolynomial, map_sub, map_mul, eval_C, eval_X]
  field_simp
  ring

private theorem eval_twoLocusGenerator_X_at_zero
    (g : Fin KA × Fin KB) (x : Fin KA × Fin KB → ℝ) :
    eval x (twoLocusGenerator 0 0 ρ πA πB i₀ 0 (X g)) =
      -(ρ * (x g - eval x (margA g.1) * eval x (margB g.2))) := by
  classical
  have hfirst (h : Fin KA × Fin KB) :
      pderiv h (X g : MvPolynomial (Fin KA × Fin KB) ℝ) = if h = g then 1 else 0 := by
    rw [pderiv_X]
    by_cases he : h = g
    · subst h
      simp
    · have hg : g ≠ h := Ne.symm he
      simp [he, hg]
  have hsecond (h k : Fin KA × Fin KB) :
      pderiv h (pderiv k (X g : MvPolynomial (Fin KA × Fin KB) ℝ)) = 0 := by
    rw [hfirst]
    split_ifs <;> simp
  rw [eval_twoLocusGenerator_eq_sum]
  simp only [hsecond, map_zero, mul_zero, sum_const_zero, sub_zero, add_zero]
  rw [sum_eq_single g]
  rotate_left 1
  · intro h _ hh
    rw [hfirst, ite_eq_right hh, map_zero, mul_zero]
  · simp
  simp only [hfirst, eq_self, ite_true, map_one, mul_one]
  simp only [twoLocusDrift, neutralDrift, map_add, map_mul, map_sub, eval_C, eval_X,
    zero_mul, zero_add, add_zero]
  ring

theorem eval_twoLocusGenerator_neutralFixationPolynomial_eq_zero
    (hρ : 0 ≤ ρ) (hπA : ∑ i, πA i = 1) (hπB : ∑ j, πB j = 1)
    (g : Fin KA × Fin KB) {x : Fin KA × Fin KB → ℝ} (hx : x ∈ gameteSimplex KA KB) :
    eval x (twoLocusGenerator 0 0 ρ πA πB i₀ 0 (twoLocusNeutralFixationPolynomial ρ g)) = 0 := by
  let L := simplexDiffusionOpLin (twoLocusDrift 0 0 ρ πA πB i₀ 0)
  have hL (f : MvPolynomial (Fin KA × Fin KB) ℝ) :
      twoLocusGenerator 0 0 ρ πA πB i₀ 0 f = L f :=
    twoLocusGenerator_eq_simplexDiffusionOp 0 0 ρ πA πB i₀ 0 f
  let D := X g - margA g.1 * margB g.2
  have hD : eval x (twoLocusGenerator 0 0 ρ πA πB i₀ 0 D) =
      -(2 + ρ) * (x g - eval x (margA g.1) * eval x (margB g.2)) := by
    simpa only [D, Prod.mk.eta, zero_add, add_zero, margA, margB, map_sum, eval_X] using
      twoLocusGenerator_ld_eigenfunction 0 0 ρ hπA hπB i₀ g.1 g.2 hx.2
  have hs : C (ρ / (2 + ρ)) * D = (ρ / (2 + ρ)) • D := by
    rw [Algebra.smul_def, algebraMap_eq]
  change eval x (twoLocusGenerator 0 0 ρ πA πB i₀ 0 (X g - C (ρ / (2 + ρ)) * D)) = 0
  rw [hs, hL, map_sub, map_smul, ← hL, ← hL]
  simp only [Algebra.smul_def, algebraMap_eq, map_sub, map_mul, eval_C, hD,
    eval_twoLocusGenerator_X_at_zero]
  have hne : 2 + ρ ≠ 0 := by positivity
  field_simp
  ring

theorem eval_neutralFixationPolynomial_pureGamete
    (g h : Fin KA × Fin KB) :
    eval (twoLocusPureGamete h).val (twoLocusNeutralFixationPolynomial ρ g) =
      if g = h then 1 else 0 := by
  have hA : twoLocusPureGamete h ∈ twoLocusFixedAFace h.1 := by
    intro i hi j
    exact ite_eq_right (fun he => hi (congrArg Prod.fst he))
  have hB : twoLocusPureGamete h ∈ twoLocusFixedBFace h.2 := by
    intro j hj i
    exact ite_eq_right (fun he => hj (congrArg Prod.snd he))
  simp only [twoLocusNeutralFixationPolynomial, map_sub, map_mul, eval_C, eval_X,
    twoLocusPureGamete_apply, eval_margA_fixedFace hA, eval_margB_fixedFace hB]
  by_cases ha : g.1 = h.1 <;> by_cases hb : g.2 = h.2 <;>
    simp [Prod.ext_iff, ha, hb]

theorem IsTwoLocusProcessLaw.neutral_terminalPureGamete_weight
    (hP : IsTwoLocusProcessLaw 0 0 ρ πA πB i₀ 0 ν P)
    (hρ : 0 ≤ ρ) (hπA0 : ∀ i, 0 ≤ πA i) (hπB0 : ∀ j, 0 ≤ πB j)
    (hπA : ∑ i, πA i = 1) (hπB : ∑ j, πB j = 1) (g : Fin KA × Fin KB) :
    P.real {w | twoLocusTerminalPureGamete w = (twoLocusPureGamete g).val} =
      ∫ x : gameteSimplex KA KB,
        (2 * x.val g + ρ * (eval x.val (margA g.1) * eval x.val (margB g.2))) / (2 + ρ) ∂ν := by
  simp_rw [← eval_twoLocusNeutralFixationPolynomial hρ g]
  have hE : MeasurableSet
      {w : C(ℝ≥0, Fin KA × Fin KB → ℝ) |
        twoLocusTerminalPureGamete w = (twoLocusPureGamete g).val} :=
    measurable_twoLocusTerminalPureGamete (measurableSet_singleton _)
  apply hP.real_event_eq_integral_of_polynomial_limit _
    (fun x hx => eval_twoLocusGenerator_neutralFixationPolynomial_eq_zero hρ hπA hπB g hx) _ hE
  obtain ⟨κ, hMarkov, hκ⟩ := twoLocus_processPathKernel_exists
    le_rfl le_rfl hρ hπA0 hπB0 hπA hπB i₀ 0
  let : IsMarkovKernel κ := hMarkov
  have hA := hP.eventually_forever_fixedA_of_zero_mutation le_rfl hρ hπA0 hπB0 hπA hπB
  have hB := hP.eventually_forever_fixedB_of_zero_mutation le_rfl hρ hπA0 hπB0 hπA hπB
  have hterm := ae_all_iff.2 fun n : ℕ =>
    hP.terminalPureGamete_eq_of_current_pure κ hκ hπA hπB (n : ℝ≥0)
  filter_upwards [hA, hB, hterm] with w hwA hwB hwterm
  obtain ⟨s, a, ha⟩ := hwA
  obtain ⟨t, b, hb⟩ := hwB
  filter_upwards [eventually_ge_atTop (s + t)] with n hn
  have hns : (s : ℝ≥0) ≤ (n : ℝ≥0) := by exact_mod_cast (Nat.le_add_right s t).trans hn
  have hnt : (t : ℝ≥0) ≤ (n : ℝ≥0) := by exact_mod_cast (Nat.le_add_left t s).trans hn
  have hna := ha ((n : ℝ≥0) - s)
  have hnb := hb ((n : ℝ≥0) - t)
  rw [add_tsub_cancel_of_le hns] at hna
  rw [add_tsub_cancel_of_le hnt] at hnb
  obtain ⟨x, hx, he⟩ := hna
  obtain ⟨y, hy, he'⟩ := hnb
  have hxy : x = y := Subtype.ext (he.trans he'.symm)
  have hpure : w (n : ℝ≥0) = (twoLocusPureGamete (a, b)).val :=
    he.symm.trans (congrArg Subtype.val (eq_twoLocusPureGamete_of_fixed_faces hx (hxy.symm ▸ hy)))
  have hTerminal := (hwterm n ⟨(a, b), hpure.symm⟩).trans hpure
  rw [hpure, eval_neutralFixationPolynomial_pureGamete]
  by_cases h : g = (a, b)
  · subst g
    have hm : w ∈ {u | twoLocusTerminalPureGamete u = (twoLocusPureGamete (a, b)).val} :=
      hTerminal
    rw [ite_eq_left rfl, indicator_of_mem hm]
  · have hnot : w ∉ {u | twoLocusTerminalPureGamete u = (twoLocusPureGamete g).val} :=
      fun hg => h (twoLocusPureGamete_injective (Subtype.ext (hg.symm.trans hTerminal)))
    rw [ite_eq_right h, indicator_of_notMem hnot]

theorem IsTwoLocusProcessLaw.neutral_terminalPureGamete_law
    (hP : IsTwoLocusProcessLaw 0 0 ρ πA πB i₀ 0 ν P)
    (hρ : 0 ≤ ρ) (hπA0 : ∀ i, 0 ≤ πA i) (hπB0 : ∀ j, 0 ≤ πB j)
    (hπA : ∑ i, πA i = 1) (hπB : ∑ j, πB j = 1) :
    P.map twoLocusTerminalPureGamete =
      ∑ g : Fin KA × Fin KB, ENNReal.ofReal
        (∫ x : gameteSimplex KA KB,
          (2 * x.val g + ρ * (eval x.val (margA g.1) * eval x.val (margB g.2))) / (2 + ρ) ∂ν) •
        Measure.dirac (twoLocusPureGamete g).val := by
  classical
  let : IsProbabilityMeasure P := hP.isProbabilityMeasure
  let e (g : Fin KA × Fin KB) := (twoLocusPureGamete g).val
  let S : Finset (Fin KA × Fin KB → ℝ) := univ.image e
  have hMeas := measurable_twoLocusTerminalPureGamete (KA := KA) (KB := KB)
  have hS : ∀ᵐ w ∂P, twoLocusTerminalPureGamete w ∈ S := by
    filter_upwards [hP.terminalPureGamete_ae hρ hπA0 hπB0 hπA hπB] with w hw
    obtain ⟨g, hg⟩ := hw
    exact mem_image.2 ⟨g, mem_univ _, hg.symm⟩
  have hinj : Function.Injective e := fun _ _ h => twoLocusPureGamete_injective (Subtype.ext h)
  have heq := (Measure.ae_mem_finset_iff_map_eq_sum_dirac hMeas.aemeasurable).1 hS
  dsimp only [S] at heq
  rw [sum_image (fun _ _ _ _ h => hinj h)] at heq
  rw [heq]
  apply sum_congr rfl
  intro g _
  change P {w | twoLocusTerminalPureGamete w = (twoLocusPureGamete g).val} • _ = _
  rw [← hP.neutral_terminalPureGamete_weight hρ hπA0 hπB0 hπA hπB g, Measure.real,
    ENNReal.ofReal_toReal (measure_ne_top _ _)]

theorem IsTwoLocusProcessLaw.neutral_terminalPureGamete_weight_of_point
    (x : gameteSimplex KA KB)
    (hP : IsTwoLocusProcessLaw 0 0 ρ πA πB i₀ 0 (Measure.dirac x) P)
    (hρ : 0 ≤ ρ) (hπA0 : ∀ i, 0 ≤ πA i) (hπB0 : ∀ j, 0 ≤ πB j)
    (hπA : ∑ i, πA i = 1) (hπB : ∑ j, πB j = 1) (g : Fin KA × Fin KB) :
    P.real {w | twoLocusTerminalPureGamete w = (twoLocusPureGamete g).val} =
      (2 * x.val g + ρ * (eval x.val (margA g.1) * eval x.val (margB g.2))) / (2 + ρ) := by
  rw [hP.neutral_terminalPureGamete_weight hρ hπA0 hπB0 hπA hπB g, integral_dirac]

theorem IsTwoLocusProcessLaw.neutral_terminalPureGamete_weight_sub_initial
    (hP : IsTwoLocusProcessLaw 0 0 ρ πA πB i₀ 0 ν P)
    (hρ : 0 ≤ ρ) (hπA0 : ∀ i, 0 ≤ πA i) (hπB0 : ∀ j, 0 ≤ πB j)
    (hπA : ∑ i, πA i = 1) (hπB : ∑ j, πB j = 1) (g : Fin KA × Fin KB) :
    P.real {w | twoLocusTerminalPureGamete w = (twoLocusPureGamete g).val} -
      (∫ x : gameteSimplex KA KB, x.val g ∂ν) =
        -(ρ / (2 + ρ)) * (∫ x : gameteSimplex KA KB,
          (x.val g - eval x.val (margA g.1) * eval x.val (margB g.2)) ∂ν) := by
  let : IsProbabilityMeasure P := hP.isProbabilityMeasure
  let : IsProbabilityMeasure ν := ⟨by
    have he := congrArg (fun μ : Measure (Fin KA × Fin KB → ℝ) => μ univ) hP.initial
    rw [Measure.map_apply (ContinuousMap.measurable_eval 0) MeasurableSet.univ,
      Measure.map_apply measurable_subtype_coe MeasurableSet.univ,
      preimage_univ, preimage_univ, measure_univ] at he
    exact he.symm⟩
  have hI (f : MvPolynomial (Fin KA × Fin KB) ℝ) :
      Integrable (fun x : gameteSimplex KA KB => eval x.val f) ν :=
    ((MvPolynomial.continuous_eval f).comp continuous_subtype_val).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hX : Integrable (fun x : gameteSimplex KA KB => x.val g) ν := by
    simpa only [eval_X] using hI (X g)
  have hDEval (x : gameteSimplex KA KB) :
      eval x.val (X g - margA g.1 * margB g.2) =
        x.val g - eval x.val (margA g.1) * eval x.val (margB g.2) := by
    rw [map_sub, map_mul, eval_X]
  have hD : Integrable
      (fun x : gameteSimplex KA KB => x.val g - eval x.val (margA g.1) * eval x.val (margB g.2))
      ν := by
    exact (hI (X g - margA g.1 * margB g.2)).congr (Eventually.of_forall hDEval)
  rw [hP.neutral_terminalPureGamete_weight hρ hπA0 hπB0 hπA hπB g]
  simp_rw [← eval_twoLocusNeutralFixationPolynomial hρ g, twoLocusNeutralFixationPolynomial,
    map_sub, map_mul, eval_X, eval_C, hDEval]
  rw [integral_sub hX (hD.const_mul _), integral_const_mul]
  ring

end Rhone.Coalescent
