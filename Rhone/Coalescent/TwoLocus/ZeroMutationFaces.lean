/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.LinkedSelection.SelectedTwoLocusBoundaryEntropy

/-! # Disjoint invariant faces with a zero locus mutation rate -/

@[expose] public section

namespace Rhone.Coalescent

open MeasureTheory ProbabilityTheory MvPolynomial Diffusion Set Filter
open scoped BigOperators BoundedContinuousFunction
open scoped NNReal ENNReal

variable {KA KB : ℕ} {θA θB ρ : ℝ} {πA : Fin KA → ℝ} {πB : Fin KB → ℝ}
variable {i₀ : Fin KA} {σ : ℝ} {ν : Measure (gameteSimplex KA KB)}
variable {P : Measure C(ℝ≥0, Fin KA × Fin KB → ℝ)}

private theorem marginal_polynomial_eq_zero_ae_of_initial
    (hP : IsTwoLocusProcessLaw θA θB ρ πA πB i₀ σ ν P)
    (f : MvPolynomial (Fin KA × Fin KB) ℝ) (a b : ℝ)
    (hf : ∀ x : gameteSimplex KA KB, 0 ≤ eval x.val f)
    (hgen : ∀ x : gameteSimplex KA KB,
      a * eval x.val f ≤ eval x.val (twoLocusGenerator θA θB ρ πA πB i₀ σ f) ∧
      eval x.val (twoLocusGenerator θA θB ρ πA πB i₀ σ f) ≤ b * eval x.val f)
    (hinit : (∫ x : gameteSimplex KA KB, eval x.val f ∂ν) = 0) (t : ℝ≥0) :
    ∀ᵐ x ∂twoLocusMarginal P t, eval x.val f = 0 := by
  let : IsProbabilityMeasure P := hP.isProbabilityMeasure
  let : IsFiniteMeasure (twoLocusMarginal P t) := by
    dsimp only [twoLocusMarginal]
    infer_instance
  have ht : (0 : ℝ) ≤ (t : ℝ) := t.2
  have h := (hP.polynomialMean_exp_bounds f a b hgen ht).2
  rw [hP.polynomialMean_eq_marginal f t, hP.polynomialMean_eq_initial f, hinit, mul_zero] at h
  have hI : Integrable (fun x : gameteSimplex KA KB => eval x.val f) (twoLocusMarginal P t) :=
    ((MvPolynomial.continuous_eval f).comp continuous_subtype_val).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  exact (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall hf) hI).1
    (le_antisymm h (integral_nonneg hf))

theorem IsTwoLocusProcessLaw.change_locusA_parentWeights_of_zero_mutation
    (hP : IsTwoLocusProcessLaw 0 θB ρ πA πB i₀ σ ν P) (πA' : Fin KA → ℝ) :
    IsTwoLocusProcessLaw 0 θB ρ πA' πB i₀ σ ν P := by
  refine ⟨hP.isProbabilityMeasure, hP.initial, hP.mem, ?_⟩
  intro f s t hst k r hr h
  simpa [twoLocusGenerator, neutralGenerator, neutralDrift] using hP.martingale f s t hst k r hr h

def twoLocusFixedAFace (a : Fin KA) : Set (gameteSimplex KA KB) :=
  {x | ∀ i : Fin KA, i ≠ a → ∀ j : Fin KB, x.val (i, j) = 0}

theorem isClosed_twoLocusFixedAFace (a : Fin KA) :
    IsClosed (twoLocusFixedAFace (KB := KB) a) := by
  have hEq : twoLocusFixedAFace (KB := KB) a =
      ⋂ i : Fin KA, ⋂ (_ : i ≠ a), ⋂ j : Fin KB,
        {x : gameteSimplex KA KB | x.val (i, j) = 0} := by
    ext x
    simp [twoLocusFixedAFace]
  rw [hEq]
  exact isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_iInter fun j =>
    isClosed_eq ((continuous_apply (i, j)).comp continuous_subtype_val) continuous_const

theorem disjoint_twoLocusFixedAFace {a b : Fin KA} (hab : a ≠ b) :
    Disjoint (twoLocusFixedAFace (KB := KB) a) (twoLocusFixedAFace b) := by
  refine Set.disjoint_left.2 fun x ha hb => ?_
  have hx (g : Fin KA × Fin KB) : x.val g = 0 := by
    by_cases hg : g.1 = a
    · exact hb g.1 (hg.trans_ne hab) g.2
    · exact ha g.1 hg g.2
  simpa only [hx, Finset.sum_const_zero, zero_ne_one] using x.property.2

theorem IsTwoLocusProcessLaw.marginal_fixedAFace_ae_of_zero_mutation
    (hP : IsTwoLocusProcessLaw 0 θB ρ πA πB i₀ σ ν P)
    (hπB : ∑ j, πB j = 1) (a : Fin KA)
    (hν : ∀ᵐ x ∂ν, x ∈ twoLocusFixedAFace a) (t : ℝ≥0) :
    ∀ᵐ x ∂twoLocusMarginal P t, x ∈ twoLocusFixedAFace a := by
  let μ := twoLocusMarginal P t
  have hP' := hP.change_locusA_parentWeights_of_zero_mutation (fun _ => 0)
  have hzero (i : Fin KA) : ∀ᵐ x ∂μ, i ≠ a → eval x.val (margA (KB := KB) i) = 0 := by
    by_cases hi : i = a
    · exact Eventually.of_forall fun _ h => (h hi).elim
    let f := margA (KB := KB) i
    have hinit : (∫ x : gameteSimplex KA KB, eval x.val f ∂ν) = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [hν] with x hx
      simp [f, margA, show ∀ j, x.val (i, j) = 0 from hx i hi]
    exact (marginal_polynomial_eq_zero_ae_of_initial hP' f (-(0 + |σ|)) (|σ| - 0)
      (fun x => (eval_margA_mem_unitInterval x i).1)
      (eval_twoLocusGenerator_margA_zero_weight_bounds (fun _ => 0) hπB i₀ i σ rfl)
      hinit t).mono fun _ hx _ => hx
  filter_upwards [eventually_all.mpr hzero] with x hx i hi j
  have hsum : ∑ k, x.val (i, k) = 0 := by simpa [margA] using hx i hi
  have hle : x.val (i, j) ≤ ∑ k, x.val (i, k) :=
    Finset.single_le_sum (f := fun k => x.val (i, k)) (fun k _ => x.property.1 (i, k))
      (Finset.mem_univ j)
  exact le_antisymm (hsum ▸ hle) (x.property.1 _)

theorem twoLocusTransition_fixedAFaces_mutuallySingular
    {κ : Kernel (gameteSimplex KA KB) C(ℝ≥0, Fin KA × Fin KB → ℝ)}
    (hκ : ∀ x, IsTwoLocusProcessLaw 0 θB ρ πA πB i₀ σ (Measure.dirac x) (κ x))
    (hπB : ∑ j, πB j = 1) {a b : Fin KA} (hab : a ≠ b)
    {x y : gameteSimplex KA KB} (hx : x ∈ twoLocusFixedAFace a)
    (hy : y ∈ twoLocusFixedAFace b) (t : ℝ≥0) :
    twoLocusTransition κ t x ⟂ₘ twoLocusTransition κ t y := by
  have hX := (hκ x).marginal_fixedAFace_ae_of_zero_mutation hπB a
    ((ae_dirac_iff (isClosed_twoLocusFixedAFace a).measurableSet).2 hx) t
  have hY := (hκ y).marginal_fixedAFace_ae_of_zero_mutation hπB b
    ((ae_dirac_iff (isClosed_twoLocusFixedAFace b).measurableSet).2 hy) t
  refine ⟨twoLocusFixedAFace b, (isClosed_twoLocusFixedAFace b).measurableSet, ?_, ae_iff.mp hY⟩
  exact measure_mono_null (Set.disjoint_left.1 (disjoint_twoLocusFixedAFace hab).symm)
    (ae_iff.mp hX)

theorem twoLocusTransition_common_measure_eq_zero_of_zero_locusA_mutation
    {κ : Kernel (gameteSimplex KA KB) C(ℝ≥0, Fin KA × Fin KB → ℝ)}
    (hκ : ∀ x, IsTwoLocusProcessLaw 0 θB ρ πA πB i₀ σ (Measure.dirac x) (κ x))
    (hπB : ∑ j, πB j = 1) {a b : Fin KA} (hab : a ≠ b)
    (j : Fin KB) (t : ℝ≥0) {μ : Measure (gameteSimplex KA KB)}
    (hμ : ∀ x, μ ≤ twoLocusTransition κ t x) : μ = 0 := by
  classical
  have hvertex (i : Fin KA) :
      ∃ x : gameteSimplex KA KB, x ∈ twoLocusFixedAFace i := by
    let v : Fin KA × Fin KB → ℝ := fun g => if g = (i, j) then 1 else 0
    have hv : v ∈ gameteSimplex KA KB := by
      refine ⟨fun g => ?_, by simp [v]⟩
      dsimp only [v]
      split_ifs <;> norm_num
    refine ⟨⟨v, hv⟩, ?_⟩
    intro k hk l
    simp [v, hk]
  obtain ⟨x, hx⟩ := hvertex a
  obtain ⟨y, hy⟩ := hvertex b
  exact (Measure.MutuallySingular.self_iff μ).1
    ((twoLocusTransition_fixedAFaces_mutuallySingular hκ hπB hab hx hy t).mono (hμ x) (hμ y))

theorem IsTwoLocusProcessLaw.change_locusB_parentWeights_of_zero_mutation
    (hP : IsTwoLocusProcessLaw θA 0 ρ πA πB i₀ σ ν P) (πB' : Fin KB → ℝ) :
    IsTwoLocusProcessLaw θA 0 ρ πA πB' i₀ σ ν P := by
  refine ⟨hP.isProbabilityMeasure, hP.initial, hP.mem, ?_⟩
  intro f s t hst k r hr h
  simpa [twoLocusGenerator, neutralGenerator, neutralDrift] using hP.martingale f s t hst k r hr h

def twoLocusFixedBFace (a : Fin KB) : Set (gameteSimplex KA KB) :=
  {x | ∀ i : Fin KB, i ≠ a → ∀ j : Fin KA, x.val (j, i) = 0}

theorem isClosed_twoLocusFixedBFace (a : Fin KB) :
    IsClosed (twoLocusFixedBFace (KA := KA) a) := by
  have hEq : twoLocusFixedBFace (KA := KA) a =
      ⋂ i : Fin KB, ⋂ (_ : i ≠ a), ⋂ j : Fin KA,
        {x : gameteSimplex KA KB | x.val (j, i) = 0} := by
    ext x
    simp [twoLocusFixedBFace]
  rw [hEq]
  exact isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_iInter fun j =>
    isClosed_eq ((continuous_apply (j, i)).comp continuous_subtype_val) continuous_const

theorem disjoint_twoLocusFixedBFace {a b : Fin KB} (hab : a ≠ b) :
    Disjoint (twoLocusFixedBFace (KA := KA) a) (twoLocusFixedBFace b) := by
  refine Set.disjoint_left.2 fun x ha hb => ?_
  have hx (g : Fin KA × Fin KB) : x.val g = 0 := by
    by_cases hg : g.2 = a
    · exact hb g.2 (hg.trans_ne hab) g.1
    · exact ha g.2 hg g.1
  simpa only [hx, Finset.sum_const_zero, zero_ne_one] using x.property.2

theorem IsTwoLocusProcessLaw.marginal_fixedBFace_ae_of_zero_mutation
    (hP : IsTwoLocusProcessLaw θA 0 ρ πA πB i₀ σ ν P)
    (hπA : ∑ i, πA i = 1) (a : Fin KB)
    (hν : ∀ᵐ x ∂ν, x ∈ twoLocusFixedBFace a) (t : ℝ≥0) :
    ∀ᵐ x ∂twoLocusMarginal P t, x ∈ twoLocusFixedBFace a := by
  let μ := twoLocusMarginal P t
  have hP' := hP.change_locusB_parentWeights_of_zero_mutation (fun _ => 0)
  have hzero (i : Fin KB) : ∀ᵐ x ∂μ, i ≠ a → eval x.val (margB (KA := KA) i) = 0 := by
    by_cases hi : i = a
    · exact Eventually.of_forall fun _ h => (h hi).elim
    let f := margB (KA := KA) i
    have hinit : (∫ x : gameteSimplex KA KB, eval x.val f ∂ν) = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [hν] with x hx
      simp [f, margB, show ∀ j, x.val (j, i) = 0 from hx i hi]
    exact (marginal_polynomial_eq_zero_ae_of_initial hP' f (-(0 + |σ|)) (|σ| - 0)
      (fun x => (eval_margB_mem_unitInterval x i).1)
      (eval_twoLocusGenerator_margB_zero_weight_bounds (fun _ => 0) hπA i₀ i σ rfl)
      hinit t).mono fun _ hx _ => hx
  filter_upwards [eventually_all.mpr hzero] with x hx i hi j
  have hsum : ∑ k, x.val (k, i) = 0 := by simpa [margB] using hx i hi
  have hle : x.val (j, i) ≤ ∑ k, x.val (k, i) :=
    Finset.single_le_sum (f := fun k => x.val (k, i)) (fun k _ => x.property.1 (k, i))
      (Finset.mem_univ j)
  exact le_antisymm (hsum ▸ hle) (x.property.1 _)

theorem twoLocusTransition_fixedBFaces_mutuallySingular
    {κ : Kernel (gameteSimplex KA KB) C(ℝ≥0, Fin KA × Fin KB → ℝ)}
    (hκ : ∀ x, IsTwoLocusProcessLaw θA 0 ρ πA πB i₀ σ (Measure.dirac x) (κ x))
    (hπA : ∑ i, πA i = 1) {a b : Fin KB} (hab : a ≠ b)
    {x y : gameteSimplex KA KB} (hx : x ∈ twoLocusFixedBFace a)
    (hy : y ∈ twoLocusFixedBFace b) (t : ℝ≥0) :
    twoLocusTransition κ t x ⟂ₘ twoLocusTransition κ t y := by
  have hX := (hκ x).marginal_fixedBFace_ae_of_zero_mutation hπA a
    ((ae_dirac_iff (isClosed_twoLocusFixedBFace a).measurableSet).2 hx) t
  have hY := (hκ y).marginal_fixedBFace_ae_of_zero_mutation hπA b
    ((ae_dirac_iff (isClosed_twoLocusFixedBFace b).measurableSet).2 hy) t
  refine ⟨twoLocusFixedBFace b, (isClosed_twoLocusFixedBFace b).measurableSet, ?_, ae_iff.mp hY⟩
  exact measure_mono_null (Set.disjoint_left.1 (disjoint_twoLocusFixedBFace hab).symm)
    (ae_iff.mp hX)

theorem twoLocusTransition_common_measure_eq_zero_of_zero_locusB_mutation
    {κ : Kernel (gameteSimplex KA KB) C(ℝ≥0, Fin KA × Fin KB → ℝ)}
    (hκ : ∀ x, IsTwoLocusProcessLaw θA 0 ρ πA πB i₀ σ (Measure.dirac x) (κ x))
    (hπA : ∑ i, πA i = 1) {a b : Fin KB} (hab : a ≠ b)
    (j : Fin KA) (t : ℝ≥0) {μ : Measure (gameteSimplex KA KB)}
    (hμ : ∀ x, μ ≤ twoLocusTransition κ t x) : μ = 0 := by
  classical
  have hvertex (i : Fin KB) :
      ∃ x : gameteSimplex KA KB, x ∈ twoLocusFixedBFace i := by
    let v : Fin KA × Fin KB → ℝ := fun g => if g = (j, i) then 1 else 0
    have hv : v ∈ gameteSimplex KA KB := by
      refine ⟨fun g => ?_, by simp [v]⟩
      dsimp only [v]
      split_ifs <;> norm_num
    refine ⟨⟨v, hv⟩, ?_⟩
    intro k hk l
    simp [v, hk]
  obtain ⟨x, hx⟩ := hvertex a
  obtain ⟨y, hy⟩ := hvertex b
  exact (Measure.MutuallySingular.self_iff μ).1
    ((twoLocusTransition_fixedBFaces_mutuallySingular hκ hπA hab hx hy t).mono (hμ x) (hμ y))

private theorem IsTwoLocusProcessLaw.congr_generator_eval_ae
    {θA' θB' : ℝ} {πA' : Fin KA → ℝ} {πB' : Fin KB → ℝ}
    (hP : IsTwoLocusProcessLaw θA θB ρ πA πB i₀ σ ν P)
    (heq : ∀ᵐ w ∂P, ∀ t : ℝ≥0, ∀ f : MvPolynomial (Fin KA × Fin KB) ℝ,
      eval (w t) (twoLocusGenerator θA' θB' ρ πA' πB' i₀ σ f) =
        eval (w t) (twoLocusGenerator θA θB ρ πA πB i₀ σ f)) :
    IsTwoLocusProcessLaw θA' θB' ρ πA' πB' i₀ σ ν P := by
  refine ⟨hP.isProbabilityMeasure, hP.initial, hP.mem, ?_⟩
  intro f s t hst k r hr h
  calc
    _ = ∫ w, (eval (w t) f - eval (w s) f - ∫ u in (s : ℝ)..t,
        eval (w u.toNNReal) (twoLocusGenerator θA θB ρ πA πB i₀ σ f)) *
        h (fun j => w (r j)) ∂P := by
      apply integral_congr_ae
      filter_upwards [heq] with w hw
      have hInner : (∫ u in (s : ℝ)..t,
          eval (w u.toNNReal) (twoLocusGenerator θA' θB' ρ πA' πB' i₀ σ f)) =
          ∫ u in (s : ℝ)..t, eval (w u.toNNReal) (twoLocusGenerator θA θB ρ πA πB i₀ σ f) :=
        intervalIntegral.integral_congr fun u _ => hw u.toNNReal f
      rw [hInner]
    _ = 0 := hP.martingale f s t hst k r hr h

private theorem eval_twoLocusGenerator_of_fixedAFace
    (a : Fin KA) {x : gameteSimplex KA KB} (hx : x ∈ twoLocusFixedAFace a)
    (f : MvPolynomial (Fin KA × Fin KB) ℝ) :
    eval x.val (twoLocusGenerator 0 θB ρ πA πB i₀ σ f) =
      eval x.val (twoLocusGenerator 1 θB ρ (fun i => if i = a then 1 else 0) πB i₀ σ f) := by
  classical
  have hs (j : Fin KB) : eval x.val (margB (KA := KA) j) = x.val (a, j) := by
    simp only [margB, map_sum, eval_X]
    exact Finset.sum_eq_single a (fun i _ hi => hx i hi j)
      (fun h => (h (Finset.mem_univ a)).elim)
  have hm (g : Fin KA × Fin KB) :
      (if g.1 = a then (1 : ℝ) else 0) * eval x.val (margB (KA := KA) g.2) - x.val g = 0 := by
    obtain ⟨i, j⟩ := g
    by_cases hi : i = a
    · subst i
      simp [hs]
    · simp [hi, hx i hi j]
  simp only [eval_twoLocusGenerator_eq_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro g _
  simp only [twoLocusDrift, neutralDrift, map_add, map_mul, map_sub, eval_C, eval_X, hm,
    mul_zero, zero_mul, zero_add]

theorem exists_isProcessStationary_on_fixedAFace_of_zero_mutation
    (hθB : 0 < θB) (hρ : 0 ≤ ρ)
    (hπB0 : ∀ j, 0 ≤ πB j) (hπB : ∑ j, πB j = 1) (a : Fin KA) :
    ∃ (μ : Measure (gameteSimplex KA KB)) (Q : Measure C(ℝ≥0, Fin KA × Fin KB → ℝ)),
      IsProcessStationary 0 θB ρ πA πB i₀ σ μ Q ∧
      ∀ᵐ x ∂μ, x ∈ twoLocusFixedAFace a := by
  classical
  let p : Fin KA → ℝ := fun i => if i = a then 1 else 0
  have hp0 (i : Fin KA) : 0 ≤ p i := by
    dsimp only [p]
    split_ifs <;> norm_num
  have hp : ∑ i, p i = 1 := by simp [p]
  obtain ⟨μ, Q, hQ⟩ := exists_isProcessStationary zero_le_one hθB.le hρ hp0 hπB0 hp hπB i₀ σ
  have hActive := hQ.activeAlleleFace_ae zero_lt_one hθB hρ hp0 hπB0 hp hπB
  have hmem (x : gameteSimplex KA KB) (hx : x ∈ twoLocusActiveAlleleFace p πB) :
      x ∈ twoLocusFixedAFace a :=
    fun i hi j => (mem_twoLocusActiveAlleleFace_iff_coordinates x).1 hx (i, j)
      (Or.inl (by simp [p, hi]))
  have hPath := hQ.1.path_activeAlleleFace_ae hp hπB hActive
  refine ⟨μ, Q, ⟨hQ.1.congr_generator_eval_ae ?_, hQ.2⟩, hActive.mono hmem⟩
  filter_upwards [hPath] with w hw t f
  obtain ⟨x, hx, hxt⟩ := hw t
  rw [← hxt]
  exact eval_twoLocusGenerator_of_fixedAFace a (hmem x hx) f

private theorem eval_twoLocusGenerator_of_fixedBFace
    (a : Fin KB) {x : gameteSimplex KA KB} (hx : x ∈ twoLocusFixedBFace a)
    (f : MvPolynomial (Fin KA × Fin KB) ℝ) :
    eval x.val (twoLocusGenerator θA 0 ρ πA πB i₀ σ f) =
      eval x.val (twoLocusGenerator θA 1 ρ πA (fun j => if j = a then 1 else 0) i₀ σ f) := by
  classical
  have hs (i : Fin KA) : eval x.val (margA (KB := KB) i) = x.val (i, a) := by
    simp only [margA, map_sum, eval_X]
    exact Finset.sum_eq_single a (fun j _ hj => hx j hj i)
      (fun h => (h (Finset.mem_univ a)).elim)
  have hm (g : Fin KA × Fin KB) :
      (if g.2 = a then (1 : ℝ) else 0) * eval x.val (margA (KB := KB) g.1) - x.val g = 0 := by
    obtain ⟨i, j⟩ := g
    by_cases hj : j = a
    · subst j
      simp [hs]
    · simp [hj, hx j hj i]
  simp only [eval_twoLocusGenerator_eq_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro g _
  simp only [twoLocusDrift, neutralDrift, map_add, map_mul, map_sub, eval_C, eval_X, hm,
    mul_zero, zero_mul, add_zero]

theorem exists_isProcessStationary_on_fixedBFace_of_zero_mutation
    (hθA : 0 < θA) (hρ : 0 ≤ ρ)
    (hπA0 : ∀ i, 0 ≤ πA i) (hπA : ∑ i, πA i = 1) (a : Fin KB) :
    ∃ (μ : Measure (gameteSimplex KA KB)) (Q : Measure C(ℝ≥0, Fin KA × Fin KB → ℝ)),
      IsProcessStationary θA 0 ρ πA πB i₀ σ μ Q ∧
      ∀ᵐ x ∂μ, x ∈ twoLocusFixedBFace a := by
  classical
  let p : Fin KB → ℝ := fun i => if i = a then 1 else 0
  have hp0 (i : Fin KB) : 0 ≤ p i := by
    dsimp only [p]
    split_ifs <;> norm_num
  have hp : ∑ i, p i = 1 := by simp [p]
  obtain ⟨μ, Q, hQ⟩ := exists_isProcessStationary hθA.le zero_le_one hρ hπA0 hp0 hπA hp i₀ σ
  have hActive := hQ.activeAlleleFace_ae hθA zero_lt_one hρ hπA0 hp0 hπA hp
  have hmem (x : gameteSimplex KA KB) (hx : x ∈ twoLocusActiveAlleleFace πA p) :
      x ∈ twoLocusFixedBFace a :=
    fun j hj i => (mem_twoLocusActiveAlleleFace_iff_coordinates x).1 hx (i, j)
      (Or.inr (by simp [p, hj]))
  have hPath := hQ.1.path_activeAlleleFace_ae hπA hp hActive
  refine ⟨μ, Q, ⟨hQ.1.congr_generator_eval_ae ?_, hQ.2⟩, hActive.mono hmem⟩
  filter_upwards [hPath] with w hw t f
  obtain ⟨x, hx, hxt⟩ := hw t
  rw [← hxt]
  exact eval_twoLocusGenerator_of_fixedBFace a (hmem x hx) f

theorem exists_mutuallySingular_processStationary_of_zero_locusA_mutation
    (hθB : 0 < θB) (hρ : 0 ≤ ρ)
    (hπB0 : ∀ j, 0 ≤ πB j) (hπB : ∑ j, πB j = 1) {a b : Fin KA} (hab : a ≠ b) :
    ∃ (μ μ' : Measure (gameteSimplex KA KB)) (Q Q' : Measure C(ℝ≥0, Fin KA × Fin KB → ℝ)),
      IsProcessStationary 0 θB ρ πA πB i₀ σ μ Q ∧
      IsProcessStationary 0 θB ρ πA πB i₀ σ μ' Q' ∧ μ ⟂ₘ μ' := by
  obtain ⟨μ, Q, hQ, hμ⟩ := exists_isProcessStationary_on_fixedAFace_of_zero_mutation
    (πA := πA) (i₀ := i₀) (σ := σ) hθB hρ hπB0 hπB a
  obtain ⟨μ', Q', hQ', hμ'⟩ := exists_isProcessStationary_on_fixedAFace_of_zero_mutation
    (πA := πA) (i₀ := i₀) (σ := σ) hθB hρ hπB0 hπB b
  refine ⟨μ, μ', Q, Q', hQ, hQ', twoLocusFixedAFace b,
    (isClosed_twoLocusFixedAFace b).measurableSet, ?_, ae_iff.mp hμ'⟩
  exact measure_mono_null (Set.disjoint_left.1 (disjoint_twoLocusFixedAFace hab).symm)
    (ae_iff.mp hμ)

theorem exists_mutuallySingular_processStationary_of_zero_locusB_mutation
    (hθA : 0 < θA) (hρ : 0 ≤ ρ)
    (hπA0 : ∀ i, 0 ≤ πA i) (hπA : ∑ i, πA i = 1) {a b : Fin KB} (hab : a ≠ b) :
    ∃ (μ μ' : Measure (gameteSimplex KA KB)) (Q Q' : Measure C(ℝ≥0, Fin KA × Fin KB → ℝ)),
      IsProcessStationary θA 0 ρ πA πB i₀ σ μ Q ∧
      IsProcessStationary θA 0 ρ πA πB i₀ σ μ' Q' ∧ μ ⟂ₘ μ' := by
  obtain ⟨μ, Q, hQ, hμ⟩ := exists_isProcessStationary_on_fixedBFace_of_zero_mutation
    (πB := πB) (i₀ := i₀) (σ := σ) hθA hρ hπA0 hπA a
  obtain ⟨μ', Q', hQ', hμ'⟩ := exists_isProcessStationary_on_fixedBFace_of_zero_mutation
    (πB := πB) (i₀ := i₀) (σ := σ) hθA hρ hπA0 hπA b
  refine ⟨μ, μ', Q, Q', hQ, hQ', twoLocusFixedBFace b,
    (isClosed_twoLocusFixedBFace b).measurableSet, ?_, ae_iff.mp hμ'⟩
  exact measure_mono_null (Set.disjoint_left.1 (disjoint_twoLocusFixedBFace hab).symm)
    (ae_iff.mp hμ)

theorem IsTwoLocusProcessLaw.with_targeted_locusA_mutation_on_fixedFace
    (hP : IsTwoLocusProcessLaw 0 θB ρ πA πB i₀ σ ν P) (a : Fin KA)
    (hFace : ∀ᵐ w ∂P, ∀ t : ℝ≥0, w t ∈ Subtype.val '' twoLocusFixedAFace a) :
    IsTwoLocusProcessLaw 1 θB ρ (fun i => if i = a then 1 else 0) πB i₀ σ ν P := by
  classical
  apply hP.congr_generator_eval_ae
  filter_upwards [hFace] with w hw t f
  obtain ⟨x, hx, hxt⟩ := hw t
  rw [← hxt]
  exact (eval_twoLocusGenerator_of_fixedAFace a hx f).symm

theorem IsTwoLocusProcessLaw.with_targeted_locusB_mutation_on_fixedFace
    (hP : IsTwoLocusProcessLaw θA 0 ρ πA πB i₀ σ ν P) (a : Fin KB)
    (hFace : ∀ᵐ w ∂P, ∀ t : ℝ≥0, w t ∈ Subtype.val '' twoLocusFixedBFace a) :
    IsTwoLocusProcessLaw θA 1 ρ πA (fun j => if j = a then 1 else 0) i₀ σ ν P := by
  classical
  apply hP.congr_generator_eval_ae
  filter_upwards [hFace] with w hw t f
  obtain ⟨x, hx, hxt⟩ := hw t
  rw [← hxt]
  exact (eval_twoLocusGenerator_of_fixedBFace a hx f).symm

end Rhone.Coalescent
