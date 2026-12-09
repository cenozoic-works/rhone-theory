/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.MohleSagitov.OffspringTails
public import Mathlib.Topology.Algebra.Module.Cardinality

/-! # Finite-simplex measures determined by their upper-orthant values -/

@[expose] public section

namespace Rhone.Coalescent.MohleSagitov

open MeasureTheory Set Finset
open scoped ENNReal

private theorem simplexCoordinate_nonneg {r : ℕ} (i : Fin r) (y : FiniteCoalescentSimplex r) :
    0 ≤ simplexCoordinate i y := (y.val i).property.1

private theorem offspringUpperOrthant_neg_one {r : ℕ} :
    offspringUpperOrthant (fun _ : Fin r => -1) = univ := by
  exact eq_univ_of_forall fun y i =>
    (by norm_num : (-1 : ℝ) < 0).trans_le (simplexCoordinate_nonneg i y)

theorem measurableSpace_eq_generateFrom_offspringUpperOrthant (r : ℕ) :
    (inferInstance : MeasurableSpace (FiniteCoalescentSimplex r)) =
      MeasurableSpace.generateFrom (range (offspringUpperOrthant (r := r))) := by
  let S := range (offspringUpperOrthant (r := r))
  have hgen : MeasurableSpace.generateFrom S ≤
      (inferInstance : MeasurableSpace (FiniteCoalescentSimplex r)) := by
    apply MeasurableSpace.generateFrom_le
    rintro _ ⟨x, rfl⟩
    exact (isOpen_offspringUpperOrthant x).measurableSet
  apply le_antisymm _ hgen
  let e (y : FiniteCoalescentSimplex r) (i : Fin r) : ℝ := simplexCoordinate i y
  have he : Continuous e := continuous_pi fun i => (simplexCoordinate i).continuous
  have hI : Function.Injective e := by
    intro a b h
    apply Subtype.ext
    funext i
    exact Subtype.ext (congrFun h i)
  have hE := (he.isClosedEmbedding hI).measurableEmbedding
  have hcoord (i : Fin r) :
      @Measurable _ _ (MeasurableSpace.generateFrom S) inferInstance (fun y => e y i) := by
    apply measurable_of_Ioi
    intro t
    let x (j : Fin r) := if j = i then t else -1
    have ht : (fun y => e y i) ⁻¹' Ioi t = offspringUpperOrthant x := by
      ext y
      constructor
      · intro hy j
        by_cases hj : j = i
        · subst j
          have hy' : t < simplexCoordinate i y := hy
          simpa only [x, ↓reduceIte] using hy'
        · simpa only [x, ite_eq_right hj] using
            (by norm_num : (-1 : ℝ) < 0).trans_le (simplexCoordinate_nonneg j y)
      · intro hy
        change t < simplexCoordinate i y
        simpa only [x, ↓reduceIte] using hy i
    rw [ht]
    exact MeasurableSpace.measurableSet_generateFrom (mem_range_self x)
  have hM : @Measurable _ _ (MeasurableSpace.generateFrom S) inferInstance e := by
    let _ : MeasurableSpace (FiniteCoalescentSimplex r) := MeasurableSpace.generateFrom S
    exact Measurable.of_eval hcoord
  intro A hA
  have hA' : @MeasurableSet _ (MeasurableSpace.generateFrom S) (e ⁻¹' (e '' A)) :=
    hM (hE.measurableSet_image.mpr hA)
  rwa [hI.preimage_image] at hA'

private theorem isPiSystem_offspringUpperOrthant (r : ℕ) :
    IsPiSystem (range (offspringUpperOrthant (r := r))) := by
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ _
  refine ⟨fun i => max (x i) (y i), ?_⟩
  ext z
  simp only [offspringUpperOrthant, mem_ofPred_eq, max_lt_iff, mem_inter_iff, forall_and]

theorem finiteSimplex_measure_eq_of_offspringUpperOrthant {r : ℕ}
    (μ ν : Measure (FiniteCoalescentSimplex r)) [IsFiniteMeasure μ]
    (h : ∀ x : Fin r → ℝ, μ (offspringUpperOrthant x) = ν (offspringUpperOrthant x)) :
    μ = ν := by
  have hU : (univ : Set (FiniteCoalescentSimplex r)) ∈ range (offspringUpperOrthant (r := r)) :=
    ⟨fun _ => -1, offspringUpperOrthant_neg_one⟩
  refine Measure.ext_of_generateFrom_of_cover_subset
    (measurableSpace_eq_generateFrom_offspringUpperOrthant r) (isPiSystem_offspringUpperOrthant r)
    (singleton_subset_iff.mpr hU) (countable_singleton _) (by simp)
    (fun s _ => measure_ne_top μ s) ?_
  rintro _ ⟨x, rfl⟩
  exact h x

private noncomputable def inverseSquareWeight {r : ℕ} (y : FiniteCoalescentSimplex r) : ℝ :=
  (∏ i, simplexCoordinate i y ^ 2)⁻¹

private theorem measurable_inverseSquareWeight {r : ℕ} :
    Measurable (inverseSquareWeight (r := r)) := by
  unfold inverseSquareWeight
  fun_prop

private theorem inverseSquareWeight_pos {r : ℕ} {x : Fin r → ℝ}
    (hx : ∀ i, 0 < x i) {y : FiniteCoalescentSimplex r}
    (hy : y ∈ offspringUpperOrthant x) : 0 < inverseSquareWeight y :=
  inv_pos.mpr (Finset.prod_pos fun i _ => pow_pos ((hx i).trans (hy i)) _)

private theorem integrableOn_inverseSquareWeight {r : ℕ}
    (μ : Measure (FiniteCoalescentSimplex r)) [IsFiniteMeasure μ]
    {x : Fin r → ℝ} (hx : ∀ i, 0 < x i) :
    IntegrableOn inverseSquareWeight (offspringUpperOrthant x) μ := by
  have hp : 0 < ∏ i, x i ^ 2 := Finset.prod_pos fun i _ => pow_pos (hx i) _
  refine IntegrableOn.of_bound (measure_lt_top _ _)
    measurable_inverseSquareWeight.aestronglyMeasurable (∏ i, x i ^ 2)⁻¹ ?_
  filter_upwards [ae_restrict_mem (isOpen_offspringUpperOrthant x).measurableSet] with y hy
  rw [Real.norm_eq_abs, abs_of_pos (inverseSquareWeight_pos hx hy)]
  unfold inverseSquareWeight
  have hy0 (i : Fin r) : 0 < simplexCoordinate i y := (hx i).trans (hy i)
  have hp' : 0 < ∏ i, simplexCoordinate i y ^ 2 :=
    Finset.prod_pos fun i _ => pow_pos (hy0 i) _
  apply (inv_le_inv₀ hp' hp).mpr
  exact Finset.prod_le_prod₀ (fun i _ => sq_nonneg _) fun i _ =>
    pow_le_pow_left₀ (hx i).le (hy i).le 2

private theorem withInverseSquare_restrict_apply {r : ℕ}
    (μ : Measure (FiniteCoalescentSimplex r)) [IsFiniteMeasure μ]
    (x : Fin r → ℝ) (hx : ∀ i, 0 < x i) (a : Fin r → ℝ) :
    ((μ.restrict (offspringUpperOrthant x)).withDensity
      (fun y => ENNReal.ofReal (inverseSquareWeight y))) (offspringUpperOrthant a) =
      ENNReal.ofReal (∫ y in offspringUpperOrthant (fun i => max (a i) (x i)),
        inverseSquareWeight y ∂μ) := by
  rw [withDensity_apply _ (isOpen_offspringUpperOrthant a).measurableSet,
    Measure.restrict_restrict (isOpen_offspringUpperOrthant a).measurableSet]
  have he : offspringUpperOrthant a ∩ offspringUpperOrthant x =
      offspringUpperOrthant (fun i => max (a i) (x i)) := by
    ext y
    simp only [offspringUpperOrthant, mem_inter_iff, mem_ofPred_eq, max_lt_iff, forall_and]
  rw [he, ofReal_integral_eq_lintegral_ofReal]
  · exact integrableOn_inverseSquareWeight μ (fun i => (hx i).trans_le (le_max_right _ _))
  · exact ae_of_all _ fun y => inv_nonneg.mpr (Finset.prod_nonneg fun i _ => sq_nonneg _)

private theorem restrict_offspringUpperOrthant_eq_of_inverseSquareTails {r : ℕ}
    (μ ν : Measure (FiniteCoalescentSimplex r)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ x : Fin r → ℝ, (∀ i, 0 < x i) →
      (∫ y in offspringUpperOrthant x, inverseSquareWeight y ∂μ) =
        ∫ y in offspringUpperOrthant x, inverseSquareWeight y ∂ν)
    (x : Fin r → ℝ) (hx : ∀ i, 0 < x i) :
    μ.restrict (offspringUpperOrthant x) = ν.restrict (offspringUpperOrthant x) := by
  let f (y : FiniteCoalescentSimplex r) := ENNReal.ofReal (inverseSquareWeight y)
  let A := offspringUpperOrthant x
  have hf : Measurable f := measurable_inverseSquareWeight.ennreal_ofReal
  have h1 : IsFiniteMeasure ((μ.restrict A).withDensity f) := by
    apply isFiniteMeasure_withDensity
    rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_inverseSquareWeight μ hx)]
    · exact ENNReal.ofReal_ne_top
    · exact ae_of_all _ fun y => inv_nonneg.mpr (Finset.prod_nonneg fun i _ => sq_nonneg _)
  have he : (μ.restrict A).withDensity f = (ν.restrict A).withDensity f := by
    apply finiteSimplex_measure_eq_of_offspringUpperOrthant
    intro a
    rw [withInverseSquare_restrict_apply μ x hx a, withInverseSquare_restrict_apply ν x hx a,
      h (fun i => max (a i) (x i)) (fun i => (hx i).trans_le (le_max_right _ _))]
  have hinv (ρ : Measure (FiniteCoalescentSimplex r)) :
      ((ρ.restrict A).withDensity f).withDensity (fun y => (f y)⁻¹) = ρ.restrict A := by
    apply withDensity_inv_same₀ hf.aemeasurable _ (ae_of_all _ fun _ => ENNReal.ofReal_ne_top)
    filter_upwards [ae_restrict_mem (isOpen_offspringUpperOrthant x).measurableSet] with y hy
    exact (ENNReal.ofReal_pos.mpr (inverseSquareWeight_pos hx hy)).ne'
  rw [← hinv μ, he, hinv ν]

theorem restrict_positiveOffspringOrthant_eq_of_inverseSquareTails {r : ℕ}
    (μ ν : Measure (FiniteCoalescentSimplex r)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ x : Fin r → ℝ, (∀ i, 0 < x i) →
      (∫ y in offspringUpperOrthant x, (∏ i, simplexCoordinate i y ^ 2)⁻¹ ∂μ) =
        ∫ y in offspringUpperOrthant x, (∏ i, simplexCoordinate i y ^ 2)⁻¹ ∂ν) :
    μ.restrict (offspringUpperOrthant (fun _ => 0)) =
      ν.restrict (offspringUpperOrthant (fun _ => 0)) := by
  let t (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have ht (n : ℕ) : 0 < t n := by unfold t; positivity
  have hinv (n : ℕ) :
      μ.restrict (offspringUpperOrthant (fun _ => t n)) =
        ν.restrict (offspringUpperOrthant (fun _ => t n)) :=
    restrict_offspringUpperOrthant_eq_of_inverseSquareTails μ ν h _ (fun _ => ht n)
  have hA : offspringUpperOrthant (fun _ : Fin r => 0) =
      ⋃ n : ℕ, offspringUpperOrthant (fun _ => t n) := by
    ext y
    constructor
    · intro hy
      have hlt (i : Fin r) : ∃ n : ℕ, t n < simplexCoordinate i y := by
        obtain ⟨n, hn⟩ := exists_nat_gt ((simplexCoordinate i y)⁻¹)
        refine ⟨n, ?_⟩
        have hpos : 0 < simplexCoordinate i y := hy i
        unfold t
        have hn' : (simplexCoordinate i y)⁻¹ < (n : ℝ) + 1 := by linarith
        rwa [one_div, inv_lt_comm₀ (by positivity) hpos]
      choose n hn using hlt
      refine mem_iUnion.mpr ⟨Finset.univ.sup n, fun i => ?_⟩
      have hs : n i ≤ Finset.univ.sup n := Finset.le_sup (Finset.mem_univ i)
      exact (one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.add_le_add_right hs 1)).trans_lt (hn i)
    · intro hy i
      obtain ⟨n, hn⟩ := mem_iUnion.mp hy
      exact (ht n).trans (hn i)
  rw [hA]
  exact Measure.restrict_iUnion_congr.mpr hinv

private theorem countable_ne_zero_coord_level {r : ℕ}
    (μ : Measure (FiniteCoalescentSimplex r)) [IsFiniteMeasure μ] (i : Fin r) :
    Set.Countable {a : ℝ | μ {y | simplexCoordinate i y = a} ≠ 0} := by
  have h := Measure.countable_meas_pos_of_disjoint_iUnion (μ := μ)
    (As := fun a : ℝ => {y | simplexCoordinate i y = a})
    (fun _ => (isClosed_eq (simplexCoordinate i).continuous continuous_const).measurableSet)
    (by
      intro a b hab
      apply Set.disjoint_left.mpr
      intro y ha hb
      exact hab (ha.symm.trans hb))
  simpa only [pos_iff_ne_zero] using h

theorem restrict_positiveOffspringOrthant_eq_of_continuity_inverseSquareTails {r : ℕ}
    (μ ν : Measure (FiniteCoalescentSimplex r)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ x : Fin r → ℝ, (∀ i, 0 < x i) →
      (∀ i, μ {y | simplexCoordinate i y = x i} = 0) →
      (∀ i, ν {y | simplexCoordinate i y = x i} = 0) →
      (∫ y in offspringUpperOrthant x, (∏ i, simplexCoordinate i y ^ 2)⁻¹ ∂μ) =
        ∫ y in offspringUpperOrthant x, (∏ i, simplexCoordinate i y ^ 2)⁻¹ ∂ν) :
    μ.restrict (offspringUpperOrthant (fun _ => 0)) =
      ν.restrict (offspringUpperOrthant (fun _ => 0)) := by
  classical
  apply restrict_positiveOffspringOrthant_eq_of_inverseSquareTails μ ν
  intro x hx
  let bad (i : Fin r) : Set ℝ := {a : ℝ | μ {y | simplexCoordinate i y = a} ≠ 0} ∪
    {a : ℝ | ν {y | simplexCoordinate i y = a} ≠ 0}
  have hd (i : Fin r) : Dense (bad i)ᶜ :=
    Set.Countable.dense_compl ℝ
      ((countable_ne_zero_coord_level μ i).union (countable_ne_zero_coord_level ν i))
  have hb (n : ℕ) (i : Fin r) :
      ∃ b : ℝ, b ∈ (bad i)ᶜ ∧ x i < b ∧ b < x i + 1 / ((n : ℝ) + 1) :=
    (hd i).exists_mem_open isOpen_Ioo (nonempty_Ioo.mpr (lt_add_of_pos_right _ (by positivity)))
  choose b hbGood hbl hbu using hb
  let t (n : ℕ) : Fin r → ℝ :=
    Nat.rec (b 0) (fun k v i => min (v i) (b (k + 1) i)) n
  have htl (n : ℕ) (i : Fin r) : x i < t n i := by
    induction n with
    | zero => exact hbl 0 i
    | succ n ih => exact lt_min ih (hbl (n + 1) i)
  have htu (n : ℕ) (i : Fin r) : t n i < x i + 1 / ((n : ℝ) + 1) := by
    cases n with
    | zero => exact hbu 0 i
    | succ n => exact (min_le_right (t n i) (b (n + 1) i)).trans_lt (hbu (n + 1) i)
  have htGood (n : ℕ) (i : Fin r) : t n i ∈ (bad i)ᶜ := by
    induction n with
    | zero => exact hbGood 0 i
    | succ n ih =>
      change min (t n i) (b (n + 1) i) ∈ (bad i)ᶜ
      rcases min_choice (t n i) (b (n + 1) i) with hmin | hmin
      · rw [hmin]
        exact ih
      · rw [hmin]
        exact hbGood (n + 1) i
  have htMono : Antitone t := antitone_nat_of_succ_le fun n i => min_le_left _ _
  have hsets : Monotone (fun n => offspringUpperOrthant (t n)) :=
    fun n m hnm _ hy i => (htMono hnm i).trans_lt (hy i)
  have hcover : offspringUpperOrthant x = ⋃ n : ℕ, offspringUpperOrthant (t n) := by
    ext y
    constructor
    · intro hy
      have hi (i : Fin r) : ∃ n : ℕ, t n i < simplexCoordinate i y := by
        have hgap : 0 < simplexCoordinate i y - x i := sub_pos.mpr (hy i)
        obtain ⟨n, hn⟩ := exists_nat_gt (simplexCoordinate i y - x i)⁻¹
        have hn' : (simplexCoordinate i y - x i)⁻¹ < (n : ℝ) + 1 := by linarith
        have h' : 1 / ((n : ℝ) + 1) < simplexCoordinate i y - x i := by
          rwa [one_div, inv_lt_comm₀ (by positivity) hgap]
        exact ⟨n, (htu n i).trans (by linarith)⟩
      choose n hn using hi
      refine mem_iUnion.mpr ⟨Finset.univ.sup n, fun i => ?_⟩
      have hle : n i ≤ Finset.univ.sup n := Finset.le_sup (Finset.mem_univ i)
      exact (htMono hle i).trans_lt (hn i)
    · rintro hy i
      obtain ⟨n, hn⟩ := mem_iUnion.mp hy
      exact (htl n i).trans (hn i)
  let w (y : FiniteCoalescentSimplex r) := ENNReal.ofReal (inverseSquareWeight y)
  have hw (ρ : Measure (FiniteCoalescentSimplex r)) [IsFiniteMeasure ρ]
      (q : Fin r → ℝ) (hq : ∀ i, 0 < q i) :
      (ρ.withDensity w) (offspringUpperOrthant q) =
        ENNReal.ofReal (∫ y in offspringUpperOrthant q, inverseSquareWeight y ∂ρ) := by
    rw [withDensity_apply _ (isOpen_offspringUpperOrthant q).measurableSet,
      ofReal_integral_eq_lintegral_ofReal]
    · exact integrableOn_inverseSquareWeight ρ hq
    · exact ae_of_all _ fun y => inv_nonneg.mpr (Finset.prod_nonneg fun i _ => sq_nonneg _)
  have hEq :
      (μ.withDensity w) (offspringUpperOrthant x) =
        (ν.withDensity w) (offspringUpperOrthant x) := by
    rw [hcover, hsets.measure_iUnion, hsets.measure_iUnion]
    apply iSup_congr
    intro n
    have htPos (i : Fin r) : 0 < t n i := (hx i).trans (htl n i)
    have hnull (i : Fin r) :
        μ {y | simplexCoordinate i y = t n i} = 0 ∧
        ν {y | simplexCoordinate i y = t n i} = 0 := by
      have hh := htGood n i
      simpa only [bad, Set.mem_compl_iff, Set.mem_union, Set.mem_ofPred_eq, not_or,
        not_not] using hh
    rw [hw μ _ htPos, hw ν _ htPos]
    exact congrArg ENNReal.ofReal (h _ htPos (fun i => (hnull i).1) (fun i => (hnull i).2))
  rw [hw μ x hx, hw ν x hx] at hEq
  have hn (ρ : Measure (FiniteCoalescentSimplex r)) :
      0 ≤ ∫ y in offspringUpperOrthant x, inverseSquareWeight y ∂ρ :=
    integral_nonneg fun _ => inv_nonneg.mpr (Finset.prod_nonneg fun i _ => sq_nonneg _)
  have he := congrArg ENNReal.toReal hEq
  rw [ENNReal.toReal_ofReal (hn μ), ENNReal.toReal_ofReal (hn ν)] at he
  exact he

end Rhone.Coalescent.MohleSagitov
