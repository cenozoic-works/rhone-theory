/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.MeasureTheory.Measure.FiniteMeasureExt
public import Mathlib.Probability.Distributions.Beta
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import Mathlib.Order.Partition.Finpartition
public import Rhone.LinearAlgebra.Recursion.OneLocus
public import Rhone.Probability.ContinuousPathMoments

/-!
# Measure-valued Dirichlet process and fertility-tilted laws

Source: ruggiero_walker2009_fertility, sec. 1, p. 708, eqs. (1.1)–(1.3);
ethier_kurtz1986, ch. 10, sec. 4. -/

@[expose] public section

namespace Rhone.Coalescent

open MeasureTheory ProbabilityTheory Filter Topology Set Finset
open Rhone.LinearAlgebra.Recursion Rhone.Probability
open scoped NNReal ENNReal BoundedContinuousFunction

/-! ## Compact metric `ProbabilityMeasure E` Borel and cylindrical structure -/

section ProbabilityMeasureBorel

variable {E : Type*} [MetricSpace E] [CompactSpace E] [MeasurableSpace E] [BorelSpace E]

/-- Source: ethier_kurtz1986, ch. 3, sec. 1. -/
theorem probabilityMeasure_secondCountableTopology :
    SecondCountableTopology (ProbabilityMeasure E) := by
  let : MetricSpace (ProbabilityMeasure E) :=
    TopologicalSpace.metrizableSpaceMetric (ProbabilityMeasure E)
  exact UniformSpace.secondCountable_of_separable (ProbabilityMeasure E)

/-- Source: ethier_kurtz1986, ch. 3, sec. 1. -/
theorem measurable_integral_of_continuous (f : C(E, ℝ)) :
    Measurable (fun μ : ProbabilityMeasure E => ∫ x, f x ∂(μ : Measure E)) := by
  let fpos : E → ℝ≥0∞ := fun x => ENNReal.ofReal (f x)
  let fneg : E → ℝ≥0∞ := fun x => ENNReal.ofReal (-f x)
  have hpos : Measurable (fun μ : ProbabilityMeasure E =>
      (∫⁻ x, fpos x ∂(μ : Measure E)).toReal) :=
    ((Measure.measurable_lintegral (by fun_prop)).comp measurable_subtype_coe).ennreal_toReal
  have hneg : Measurable (fun μ : ProbabilityMeasure E =>
      (∫⁻ x, fneg x ∂(μ : Measure E)).toReal) :=
    ((Measure.measurable_lintegral (by fun_prop)).comp measurable_subtype_coe).ennreal_toReal
  have heq : (fun μ : ProbabilityMeasure E => ∫ x, f x ∂(μ : Measure E)) =
      fun μ : ProbabilityMeasure E => (∫⁻ x, fpos x ∂(μ : Measure E)).toReal -
        (∫⁻ x, fneg x ∂(μ : Measure E)).toReal := by
    funext μ
    have hf_int : Integrable f (μ : Measure E) := f.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
    exact integral_eq_lintegral_pos_part_sub_lintegral_neg_part hf_int
  rw [heq]
  exact hpos.sub hneg

/-- Source: ethier_kurtz1986, ch. 3, sec. 1. -/
theorem continuous_integral_continuousMap (f : C(E, ℝ)) :
    Continuous (fun μ : ProbabilityMeasure E => ∫ x, f x ∂(μ : Measure E)) := by
  let fb : E →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact f
  exact ProbabilityMeasure.continuous_integral_boundedContinuousFunction fb

/-- Source: ethier_kurtz1986, ch. 3, sec. 1. -/
theorem probabilityMeasure_borelSpace : BorelSpace (ProbabilityMeasure E) := by
  refine ⟨le_antisymm ?_ ?_⟩
  · change MeasurableSpace.comap
      (Subtype.val : ProbabilityMeasure E → Measure E) inferInstance ≤ borel (ProbabilityMeasure E)
    rw [Measure.instMeasurableSpace, MeasurableSpace.comap_iSup]
    refine iSup_le fun s => ?_
    rw [MeasurableSpace.comap_iSup]
    refine iSup_le fun hs => ?_
    rw [MeasurableSpace.comap_comp]
    change MeasurableSpace.comap (fun μ : ProbabilityMeasure E => (μ : Measure E) s) inferInstance ≤
      borel (ProbabilityMeasure E)
    rw [← measurable_iff_comap_le]
    let mB : MeasurableSpace (ProbabilityMeasure E) := borel (ProbabilityMeasure E)
    refine MeasurableSpace.induction_on_inter
      (C := fun t _ => @Measurable (ProbabilityMeasure E) ℝ≥0∞ mB _
        (fun μ => (μ : Measure E) t))
      (s := {U : Set E | IsOpen U})
      BorelSpace.measurable_eq isPiSystem_isOpen ?_ ?_ ?_ ?_ s hs
    · simp only [measure_empty]
      exact @measurable_const _ _ _ mB _
    · intro U hU
      have hopen : ∀ c : ℝ≥0∞, IsOpen {μ : ProbabilityMeasure E | c < (μ : Measure E) U} := by
        intro c
        rw [isOpen_iff_mem_nhds]
        intro μ hμ
        have hlt : c < (μ : Measure E) U := hμ
        obtain ⟨d, hcd, hdμ⟩ := exists_between hlt
        have hd_top : d ≠ ⊤ := ne_top_of_lt hdμ
        have hεpos : (0 : ℝ≥0∞) < d - c := tsub_pos_of_lt hcd
        have hε_top : d - c ≠ ⊤ := ne_top_of_le_ne_top hd_top tsub_le_self
        have hmem := μ.toMeasure_add_pos_gt_mem_nhds hU hεpos
        filter_upwards [hmem] with ν hν
        have h1 : c + (d - c) = d := add_tsub_cancel_of_le hcd.le
        have h2 : c + (d - c) < (ν : Measure E) U + (d - c) := by
          rw [h1]
          exact hdμ.trans hν
        exact (ENNReal.add_lt_add_iff_right hε_top).mp h2
      have hgen : ENNReal.measurableSpace =
          MeasurableSpace.generateFrom (Set.range Set.Ioi) := by
        rw [BorelSpace.measurable_eq (α := ℝ≥0∞)]
        exact borel_eq_generateFrom_Ioi ℝ≥0∞
      rw [measurable_iff_comap_le, hgen, MeasurableSpace.comap_generateFrom]
      refine MeasurableSpace.generateFrom_le ?_
      rintro _ ⟨_, ⟨c, rfl⟩, rfl⟩
      exact MeasurableSpace.measurableSet_generateFrom (hopen c)
    · intro t ht htm
      have hfun : (fun μ : ProbabilityMeasure E => (μ : Measure E) tᶜ) =
          fun μ : ProbabilityMeasure E => 1 - (μ : Measure E) t := by
        funext μ
        rw [measure_compl ht (measure_ne_top _ _), measure_univ]
      rw [hfun]
      exact (@measurable_const _ _ _ mB _).sub htm
    · intro f hdisj hf hfm
      have hfun : (fun μ : ProbabilityMeasure E => (μ : Measure E) (⋃ n, f n)) =
          fun μ : ProbabilityMeasure E => ⨆ s : Finset ℕ, ∑ n ∈ s, (μ : Measure E) (f n) := by
        funext μ
        rw [measure_iUnion hdisj hf, ENNReal.tsum_eq_iSup_sum]
      rw [hfun]
      have hgen : ENNReal.measurableSpace =
          MeasurableSpace.generateFrom (Set.range Set.Ioi) := by
        rw [BorelSpace.measurable_eq (α := ℝ≥0∞)]
        exact borel_eq_generateFrom_Ioi ℝ≥0∞
      rw [measurable_iff_comap_le, hgen, MeasurableSpace.comap_generateFrom]
      refine MeasurableSpace.generateFrom_le ?_
      rintro _ ⟨_, ⟨c, rfl⟩, rfl⟩
      have hpre : (fun μ : ProbabilityMeasure E =>
          ⨆ s : Finset ℕ, ∑ n ∈ s, (μ : Measure E) (f n)) ⁻¹' Set.Ioi c =
          ⋃ s : Finset ℕ, (fun μ : ProbabilityMeasure E =>
            ∑ n ∈ s, (μ : Measure E) (f n)) ⁻¹' Set.Ioi c := by
        ext μ
        simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_iUnion, lt_iSup_iff]
      rw [hpre]
      refine MeasurableSet.iUnion fun s => ?_
      have hsm : @Measurable (ProbabilityMeasure E) ℝ≥0∞ mB _
          (fun μ => ∑ n ∈ s, (μ : Measure E) (f n)) := by
        induction s using Finset.induction_on with
        | empty =>
          simp only [Finset.sum_empty]
          exact @measurable_const _ _ _ mB _
        | @insert a s' ha ih =>
          have hadd : (fun μ : ProbabilityMeasure E =>
              ∑ n ∈ insert a s', (μ : Measure E) (f n)) =
              fun μ : ProbabilityMeasure E =>
                (μ : Measure E) (f a) + ∑ n ∈ s', (μ : Measure E) (f n) := by
            funext μ
            exact Finset.sum_insert ha
          rw [hadd]
          exact (hfm a).add ih
      exact hsm measurableSet_Ioi
  · obtain ⟨seq, hseq⟩ := TopologicalSpace.exists_dense_seq C(E, ℝ)
    let Φ : ProbabilityMeasure E → (ℕ → ℝ) := fun μ n => ∫ x, seq n x ∂(μ : Measure E)
    have hΦ_cont : Continuous Φ := continuous_pi fun n => continuous_integral_continuousMap (seq n)
    have hΦ_inj : Function.Injective Φ := by
      intro μ ν hμν
      apply (ProbabilityMeasure.toFiniteMeasure_isEmbedding E).injective
      apply FiniteMeasure.ext_of_forall_integral_eq
      intro f
      have hf_eq : ∀ ε > 0, |(∫ x, f x ∂(μ : Measure E)) - ∫ x, f x ∂(ν : Measure E)| ≤ 2 * ε := by
        intro ε hε
        let fc : C(E, ℝ) := f.toContinuousMap
        have hmem : fc ∈ closure (Set.range seq) := hseq fc
        rw [Metric.mem_closure_range_iff] at hmem
        obtain ⟨n, hn⟩ := hmem ε hε
        have hdist : ∀ x : E, |f x - seq n x| ≤ ε := fun x => by
          have h1 : dist (fc x) (seq n x) ≤ dist fc (seq n) :=
            ContinuousMap.dist_apply_le_dist x
          rw [Real.dist_eq] at h1
          exact h1.trans hn.le
        have hint (ρ : ProbabilityMeasure E) :
            |(∫ x, f x ∂(ρ : Measure E)) - ∫ x, seq n x ∂(ρ : Measure E)| ≤ ε := by
          have hf_i : Integrable f (ρ : Measure E) := f.integrable (μ := (ρ : Measure E))
          have hs_i : Integrable (seq n) (ρ : Measure E) :=
            (seq n).continuous.integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)
          rw [← integral_sub hf_i hs_i]
          calc |∫ x, (f x - seq n x) ∂(ρ : Measure E)|
              ≤ ∫ x, |f x - seq n x| ∂(ρ : Measure E) := abs_integral_le_integral_abs
            _ ≤ ∫ _, ε ∂(ρ : Measure E) :=
                integral_mono (hf_i.sub hs_i).abs (integrable_const ε) hdist
            _ = ε := by simp
        have heq_n : (∫ x, seq n x ∂(μ : Measure E)) = ∫ x, seq n x ∂(ν : Measure E) :=
          congrFun hμν n
        have hμ' := hint μ
        have hν' := hint ν
        rw [abs_sub_comm] at hν'
        calc |(∫ x, f x ∂(μ : Measure E)) - ∫ x, f x ∂(ν : Measure E)|
            = |((∫ x, f x ∂(μ : Measure E)) - ∫ x, seq n x ∂(μ : Measure E)) +
                ((∫ x, seq n x ∂(ν : Measure E)) - ∫ x, f x ∂(ν : Measure E))| := by
              rw [heq_n]; ring_nf
          _ ≤ |(∫ x, f x ∂(μ : Measure E)) - ∫ x, seq n x ∂(μ : Measure E)| +
                |(∫ x, seq n x ∂(ν : Measure E)) - ∫ x, f x ∂(ν : Measure E)| := abs_add_le _ _
          _ ≤ ε + ε := add_le_add hμ' hν'
          _ = 2 * ε := by ring
      by_contra hne
      have hpos : 0 < |(∫ x, f x ∂(μ : Measure E)) - ∫ x, f x ∂(ν : Measure E)| :=
        abs_pos.mpr (sub_ne_zero.mpr hne)
      have := hf_eq (|(∫ x, f x ∂(μ : Measure E)) - ∫ x, f x ∂(ν : Measure E)| / 4) (by linarith)
      linarith
    have hΦ_emb : Topology.IsClosedEmbedding Φ := hΦ_cont.isClosedEmbedding hΦ_inj
    have hborel_eq : borel (ProbabilityMeasure E) =
        MeasurableSpace.comap Φ (borel (ℕ → ℝ)) := by
      have htop : (inferInstance : TopologicalSpace (ProbabilityMeasure E)) =
          TopologicalSpace.induced Φ inferInstance := hΦ_emb.isInducing.eq_induced
      rw [← borel_comap, ← htop]
    have hpi : borel (ℕ → ℝ) = MeasurableSpace.pi := (BorelSpace.measurable_eq (α := ℕ → ℝ)).symm
    rw [hborel_eq, hpi, ← measurable_iff_comap_le]
    exact Measurable.of_eval fun n => measurable_integral_of_continuous (seq n)

/-- Source: ethier_kurtz1986, ch. 10, sec. 4. -/
noncomputable def cylEval {ι : Type*} [Fintype ι] (φ : (ι → E) → ℝ)
    (μ : ProbabilityMeasure E) : ℝ :=
  ∫ x : ι → E, φ x ∂(Measure.pi fun _ : ι => (μ : Measure E))

omit [MetricSpace E] [CompactSpace E] [BorelSpace E] in
/-- Source: ethier_kurtz1986, ch. 10, sec. 4. -/
theorem cylEval_prod {ι : Type*} [Fintype ι] (f : ι → E → ℝ) (μ : ProbabilityMeasure E) :
    cylEval (fun x => ∏ i, f i (x i)) μ = ∏ i, ∫ x, f i x ∂(μ : Measure E) := by
  unfold cylEval
  exact MeasureTheory.integral_fintype_prod_eq_prod f

omit [MetricSpace E] [CompactSpace E] [BorelSpace E] in
/-- Source: ethier_kurtz1986, ch. 10, sec. 4. -/
theorem abs_cylEval_le {ι : Type*} [Fintype ι] {φ : (ι → E) → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hφ : ∀ x, |φ x| ≤ C) (μ : ProbabilityMeasure E) :
    |cylEval φ μ| ≤ C := by
  unfold cylEval
  by_cases hInt : Integrable φ (Measure.pi fun _ : ι => (μ : Measure E))
  · calc |∫ x, φ x ∂(Measure.pi fun _ : ι => (μ : Measure E))|
        ≤ ∫ x, |φ x| ∂(Measure.pi fun _ : ι => (μ : Measure E)) := abs_integral_le_integral_abs
      _ ≤ ∫ _, C ∂(Measure.pi fun _ : ι => (μ : Measure E)) :=
          integral_mono hInt.abs (integrable_const C) hφ
      _ = C := by simp
  · rw [integral_undef hInt, abs_zero]
    exact hC

/-- Source: ethier_kurtz1986, ch. 10, sec. 4. -/
theorem continuous_cylEval {ι : Type*} [Fintype ι] (φ : C(ι → E, ℝ)) :
    Continuous (cylEval φ) := by
  classical
  let elemTensors : Set C(ι → E, ℝ) :=
    {g : C(ι → E, ℝ) | ∃ f : ι → C(E, ℝ), g = ∏ i, (f i).comp (ContinuousMap.eval i)}
  let spanElem : Submodule ℝ C(ι → E, ℝ) := Submodule.span ℝ elemTensors
  have h1_mem : (1 : C(ι → E, ℝ)) ∈ spanElem := by
    refine Submodule.subset_span ⟨fun _ => 1, ?_⟩
    ext x
    simp
  have hmul_elem : ∀ g₁ ∈ elemTensors, ∀ g₂ ∈ elemTensors, g₁ * g₂ ∈ elemTensors := by
    rintro _ ⟨f₁, rfl⟩ _ ⟨f₂, rfl⟩
    refine ⟨fun i => f₁ i * f₂ i, ?_⟩
    ext x
    simp [Finset.prod_mul_distrib]
  have hmul_mem : ∀ g₁ ∈ spanElem, ∀ g₂ ∈ spanElem, g₁ * g₂ ∈ spanElem := by
    intro g₁ hg₁
    refine Submodule.span_induction (p := fun a _ => ∀ g₂ ∈ spanElem, a * g₂ ∈ spanElem)
      ?_ ?_ ?_ ?_ hg₁
    · intro a ha g₂ hg₂
      refine Submodule.span_induction (p := fun b _ => a * b ∈ spanElem)
        ?_ ?_ ?_ ?_ hg₂
      · intro b hb
        exact Submodule.subset_span (hmul_elem a ha b hb)
      · simp
      · intro b₁ b₂ _ _ h1 h2
        rw [mul_add]
        exact spanElem.add_mem h1 h2
      · intro r b _ hb
        rw [mul_smul_comm]
        exact spanElem.smul_mem r hb
    · intro g₂ _
      simp
    · intro a₁ a₂ _ _ h1 h2 g₂ hg₂
      rw [add_mul]
      exact spanElem.add_mem (h1 g₂ hg₂) (h2 g₂ hg₂)
    · intro r a _ ha g₂ hg₂
      rw [smul_mul_assoc]
      exact spanElem.smul_mem r (ha g₂ hg₂)
  let A : StarSubalgebra ℝ C(ι → E, ℝ) :=
    { carrier := spanElem
      add_mem' := fun ha hb => spanElem.add_mem ha hb
      one_mem' := h1_mem
      mul_mem' := fun ha hb => hmul_mem _ ha _ hb
      algebraMap_mem' := fun r => by
        rw [Algebra.algebraMap_eq_smul_one]
        exact spanElem.smul_mem r h1_mem
      star_mem' := fun ha => by simpa using ha }
  have hA_sep : A.SeparatesPoints := by
    intro x y hxy
    have hne : ∃ i, x i ≠ y i := by
      by_contra h
      push Not at h
      exact hxy (funext h)
    obtain ⟨i, hi⟩ := hne
    let fi : C(E, ℝ) := ⟨fun z => dist z (x i), continuous_id.dist continuous_const⟩
    let f : ι → C(E, ℝ) := fun j => if j = i then fi else 1
    let g : C(ι → E, ℝ) := ∏ j, (f j).comp (ContinuousMap.eval j)
    refine ⟨⇑g, ⟨g, Submodule.subset_span (show g ∈ elemTensors from ⟨f, rfl⟩), rfl⟩, ?_⟩
    have hgeval (w : ι → E) : g w = ∏ j : ι, f j (w j) := by
      simp [g]
    have hgx : g x = 0 := by
      rw [hgeval]
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      simp [f, fi]
    have hgy : g y = dist (y i) (x i) := by
      rw [hgeval]
      have hterm : ∀ j : ι, f j (y j) = if j = i then dist (y i) (x i) else 1 := by
        intro j
        by_cases hj : j = i
        · subst hj; simp [f, fi]
        · simp [f, hj]
      simp [hterm]
    rw [hgx, hgy]
    exact (dist_pos.mpr hi.symm).ne
  have hA_dense : A.topologicalClosure = ⊤ :=
    ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints A hA_sep
  have hA_cont : ∀ g ∈ A, Continuous (cylEval g) := by
    intro g hg
    have hg' : g ∈ spanElem := hg
    refine Submodule.span_induction (p := fun (a : C(ι → E, ℝ)) _ => Continuous (cylEval a))
      ?_ ?_ ?_ ?_ hg'
    · rintro _ ⟨f, rfl⟩
      have heq : cylEval ⇑(∏ i, (f i).comp (ContinuousMap.eval i)) =
          fun μ : ProbabilityMeasure E => ∏ i, ∫ x, f i x ∂(μ : Measure E) := by
        funext μ
        have hfun : (fun x : ι → E => (∏ i, (f i).comp (ContinuousMap.eval i)) x) =
            fun x => ∏ i, f i (x i) := by
          funext x
          simp
        unfold cylEval
        rw [hfun]
        exact MeasureTheory.integral_fintype_prod_eq_prod fun i x => f i x
      rw [heq]
      exact continuous_finsetProd _ fun i _ => continuous_integral_continuousMap (f i)
    · have heq : cylEval (0 : C(ι → E, ℝ)) = fun _ => 0 := by
        funext μ; simp [cylEval]
      rw [heq]
      exact continuous_const
    · intro g₁ g₂ _ _ h1 h2
      have heq : cylEval (g₁ + g₂) = fun μ => cylEval g₁ μ + cylEval g₂ μ := by
        funext μ
        unfold cylEval
        exact integral_add
          (g₁.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          (g₂.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      rw [heq]
      exact h1.add h2
    · intro r g _ hg
      have heq : cylEval (r • g) = fun μ => r * cylEval g μ := by
        funext μ
        unfold cylEval
        exact integral_const_mul r _
      rw [heq]
      exact continuous_const.mul hg
  rw [continuous_iff_continuousAt]
  intro μ₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have hmem : φ ∈ closure (A : Set C(ι → E, ℝ)) := by
    change φ ∈ A.topologicalClosure
    rw [hA_dense]
    trivial
  rw [Metric.mem_closure_iff] at hmem
  obtain ⟨g, hgA, hgd⟩ := hmem (ε / 3) (by linarith)
  have hdiff (μ : ProbabilityMeasure E) : |cylEval φ μ - cylEval g μ| ≤ ε / 3 := by
    have hsub : cylEval φ μ - cylEval g μ = cylEval (φ - g) μ := by
      unfold cylEval
      exact (integral_sub
        (φ.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).symm
    rw [hsub]
    refine abs_cylEval_le (by linarith) (fun x => ?_) μ
    have h1 : dist (φ x) (g x) ≤ dist φ g := ContinuousMap.dist_apply_le_dist x
    rw [Real.dist_eq] at h1
    exact h1.trans hgd.le
  have hg_cont : ∀ᶠ μ in 𝓝 μ₀, dist (cylEval g μ) (cylEval g μ₀) < ε / 3 :=
    Metric.tendsto_nhds.mp (hA_cont g hgA).continuousAt (ε / 3) (by linarith)
  filter_upwards [hg_cont] with μ hμ
  rw [Real.dist_eq] at hμ ⊢
  have h1 := hdiff μ
  have h2 := hdiff μ₀
  rw [abs_sub_comm] at h2
  calc |cylEval φ μ - cylEval φ μ₀|
      = |(cylEval φ μ - cylEval g μ) + (cylEval g μ - cylEval g μ₀) +
          (cylEval g μ₀ - cylEval φ μ₀)| := by ring_nf
    _ ≤ |cylEval φ μ - cylEval g μ| + |cylEval g μ - cylEval g μ₀| +
          |cylEval g μ₀ - cylEval φ μ₀| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith
    _ = ε := by ring

/-- Source: ethier_kurtz1986, ch. 10, sec. 4. -/
theorem measure_eq_of_forall_cylProd_eq {P Q : Measure (ProbabilityMeasure E)}
    [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (h : ∀ (m : ℕ) (f : Fin m → C(E, ℝ)),
      (∫ μ, (∏ i : Fin m, ∫ x, f i x ∂(μ : Measure E)) ∂P) =
        ∫ μ, (∏ i : Fin m, ∫ x, f i x ∂(μ : Measure E)) ∂Q) :
    P = Q := by
  let : BorelSpace (ProbabilityMeasure E) := probabilityMeasure_borelSpace
  let : SecondCountableTopology (ProbabilityMeasure E) :=
    probabilityMeasure_secondCountableTopology
  let monoms : Set C(ProbabilityMeasure E, ℝ) :=
    {F : C(ProbabilityMeasure E, ℝ) | ∃ (m : ℕ) (f : Fin m → C(E, ℝ)),
      F = ⟨fun μ => ∏ i : Fin m, ∫ x, f i x ∂(μ : Measure E),
        continuous_finsetProd _ fun i _ => continuous_integral_continuousMap (f i)⟩}
  let spanMon : Submodule ℝ C(ProbabilityMeasure E, ℝ) := Submodule.span ℝ monoms
  have h1_mem : (1 : C(ProbabilityMeasure E, ℝ)) ∈ spanMon := by
    refine Submodule.subset_span ⟨0, Fin.elim0, ?_⟩
    ext μ; simp
  have hmul_mon : ∀ F₁ ∈ monoms, ∀ F₂ ∈ monoms, F₁ * F₂ ∈ monoms := by
    rintro _ ⟨m₁, f₁, rfl⟩ _ ⟨m₂, f₂, rfl⟩
    refine ⟨m₁ + m₂, Fin.append f₁ f₂, ?_⟩
    ext μ
    simp only [ContinuousMap.mul_apply, ContinuousMap.coe_mk]
    rw [Fin.prod_univ_add]
    congr 1
    · exact Finset.prod_congr rfl fun i _ => by simp [Fin.append_left]
    · exact Finset.prod_congr rfl fun j _ => by simp [Fin.append_right]
  have hmul_mem : ∀ F₁ ∈ spanMon, ∀ F₂ ∈ spanMon, F₁ * F₂ ∈ spanMon := by
    intro F₁ hF₁
    refine Submodule.span_induction (p := fun a _ => ∀ F₂ ∈ spanMon, a * F₂ ∈ spanMon)
      ?_ ?_ ?_ ?_ hF₁
    · intro a ha F₂ hF₂
      refine Submodule.span_induction (p := fun b _ => a * b ∈ spanMon) ?_ ?_ ?_ ?_ hF₂
      · intro b hb; exact Submodule.subset_span (hmul_mon a ha b hb)
      · simp
      · intro b₁ b₂ _ _ h1 h2; rw [mul_add]; exact spanMon.add_mem h1 h2
      · intro r b _ hb; rw [mul_smul_comm]; exact spanMon.smul_mem r hb
    · intro _ _; simp
    · intro a₁ a₂ _ _ h1 h2 F₂ hF₂; rw [add_mul]; exact spanMon.add_mem (h1 F₂ hF₂) (h2 F₂ hF₂)
    · intro r a _ ha F₂ hF₂; rw [smul_mul_assoc]; exact spanMon.smul_mem r (ha F₂ hF₂)
  let A : StarSubalgebra ℝ C(ProbabilityMeasure E, ℝ) :=
    { carrier := spanMon
      add_mem' := fun ha hb => spanMon.add_mem ha hb
      one_mem' := h1_mem
      mul_mem' := fun ha hb => hmul_mem _ ha _ hb
      algebraMap_mem' := fun r => by
        rw [Algebra.algebraMap_eq_smul_one]
        exact spanMon.smul_mem r h1_mem
      star_mem' := fun ha => by simpa using ha }
  have hA_sep : A.SeparatesPoints := by
    intro μ ν hμν
    by_contra h
    push Not at h
    apply hμν
    apply (ProbabilityMeasure.toFiniteMeasure_isEmbedding E).injective
    apply FiniteMeasure.ext_of_forall_integral_eq
    intro f
    let F : C(ProbabilityMeasure E, ℝ) :=
      ⟨fun ρ => ∏ i : Fin 1, ∫ x, f.toContinuousMap x ∂(ρ : Measure E),
        continuous_finsetProd _ fun _ _ => continuous_integral_continuousMap f.toContinuousMap⟩
    have hFA : F ∈ A := Submodule.subset_span
      (show F ∈ monoms from ⟨1, fun _ => f.toContinuousMap, rfl⟩)
    simpa [F] using h ⇑F ⟨F, hFA, rfl⟩
  have hA_dense : A.topologicalClosure = ⊤ :=
    ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints A hA_sep
  have hA_eq : ∀ F ∈ A, (∫ μ, F μ ∂P) = ∫ μ, F μ ∂Q := by
    intro F hF
    have hF' : F ∈ spanMon := hF
    refine Submodule.span_induction (p := fun (G : C(ProbabilityMeasure E, ℝ)) _ =>
      (∫ μ, G μ ∂P) = ∫ μ, G μ ∂Q) ?_ ?_ ?_ ?_ hF'
    · rintro _ ⟨m, f, rfl⟩
      exact h m f
    · simp
    · intro G₁ G₂ _ _ h1 h2
      have hG₁P : Integrable G₁ P :=
        G₁.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hG₂P : Integrable G₂ P :=
        G₂.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hG₁Q : Integrable G₁ Q :=
        G₁.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hG₂Q : Integrable G₂ Q :=
        G₂.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      change (∫ μ, (G₁ μ + G₂ μ) ∂P) = ∫ μ, (G₁ μ + G₂ μ) ∂Q
      rw [integral_add hG₁P hG₂P, integral_add hG₁Q hG₂Q, h1, h2]
    · intro r G _ hG
      change (∫ μ, r * G μ ∂P) = ∫ μ, r * G μ ∂Q
      rw [integral_const_mul, integral_const_mul, hG]
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro F
  have hclose : ∀ ε > 0, |(∫ μ, F μ ∂P) - ∫ μ, F μ ∂Q| ≤ (P.real univ + Q.real univ) * ε := by
    intro ε hε
    let Fc : C(ProbabilityMeasure E, ℝ) := F.toContinuousMap
    have hmem : Fc ∈ closure (A : Set C(ProbabilityMeasure E, ℝ)) := by
      change Fc ∈ A.topologicalClosure
      rw [hA_dense]; trivial
    rw [Metric.mem_closure_iff] at hmem
    obtain ⟨G, hGA, hGd⟩ := hmem ε hε
    have hbound (M : Measure (ProbabilityMeasure E)) [IsFiniteMeasure M] :
        |(∫ μ, F μ ∂M) - ∫ μ, G μ ∂M| ≤ M.real univ * ε := by
      have hFM : Integrable F M := F.integrable (μ := M)
      have hGM : Integrable G M :=
        G.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      rw [← integral_sub hFM hGM]
      calc |∫ μ, (F μ - G μ) ∂M|
          ≤ ∫ μ, |F μ - G μ| ∂M := abs_integral_le_integral_abs
        _ ≤ ∫ _, ε ∂M := integral_mono (hFM.sub hGM).abs (integrable_const ε) fun μ => by
            have h1 : dist (Fc μ) (G μ) ≤ dist Fc G := ContinuousMap.dist_apply_le_dist μ
            rw [Real.dist_eq] at h1
            exact h1.trans hGd.le
        _ = M.real univ * ε := by simp [smul_eq_mul]
    have hP := hbound P
    have hQ := hbound Q
    rw [abs_sub_comm] at hQ
    have hEQ := hA_eq G hGA
    calc |(∫ μ, F μ ∂P) - ∫ μ, F μ ∂Q|
        = |((∫ μ, F μ ∂P) - ∫ μ, G μ ∂P) + ((∫ μ, G μ ∂Q) - ∫ μ, F μ ∂Q)| := by
          rw [hEQ]; ring_nf
      _ ≤ |(∫ μ, F μ ∂P) - ∫ μ, G μ ∂P| + |(∫ μ, G μ ∂Q) - ∫ μ, F μ ∂Q| := abs_add_le _ _
      _ ≤ P.real univ * ε + Q.real univ * ε := add_le_add hP hQ
      _ = (P.real univ + Q.real univ) * ε := by ring
  by_contra hne
  have hpos : 0 < |(∫ μ, F μ ∂P) - ∫ μ, F μ ∂Q| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hM : 0 < P.real univ + Q.real univ + 1 := by positivity
  have hle := hclose (|(∫ μ, F μ ∂P) - ∫ μ, F μ ∂Q| / (2 * (P.real univ + Q.real univ + 1)))
    (by positivity)
  have hstep : (P.real univ + Q.real univ) *
      (|(∫ μ, F μ ∂P) - ∫ μ, F μ ∂Q| / (2 * (P.real univ + Q.real univ + 1))) <
      |(∫ μ, F μ ∂P) - ∫ μ, F μ ∂Q| := by
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith
  linarith

end ProbabilityMeasureBorel

/-! ## Exact moments of `Beta(1, θ)` -/

section BetaOneMoments

/-- Source: ruggiero_walker2009_fertility, sec. 1, p. 708. -/
theorem beta_one_eq_inv {θ : ℝ} (hθ : 0 < θ) : beta 1 θ = θ⁻¹ := by
  unfold beta
  rw [Real.Gamma_one, one_mul, add_comm, Real.Gamma_add_one hθ.ne']
  have hG : Real.Gamma θ ≠ 0 := (Real.Gamma_pos_of_pos hθ).ne'
  field_simp [hθ.ne', hG]

/-- Source: ruggiero_walker2009_fertility, sec. 1, p. 708. -/
theorem betaMeasure_one_ae_mem_Ioo (θ : ℝ) :
    ∀ᵐ v ∂betaMeasure 1 θ, v ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [ae_iff]
  change (betaMeasure 1 θ) (Set.Ioo (0 : ℝ) 1)ᶜ = 0
  rw [betaMeasure, withDensity_apply _ measurableSet_Ioo.compl]
  refine setLIntegral_eq_zero measurableSet_Ioo.compl fun x hx => ?_
  simp only [Set.mem_compl_iff, Set.mem_Ioo, not_and_or, not_lt] at hx
  rcases hx with hx | hx
  · exact betaPDF_eq_zero_of_nonpos hx
  · exact betaPDF_eq_zero_of_one_le hx

/-- Source: ruggiero_walker2009_fertility, sec. 1, p. 708. -/
theorem beta_nat_add_one_eq {θ : ℝ} (hθ : 0 < θ) (a b : ℕ) :
    beta ((a : ℝ) + 1) ((b : ℝ) + θ) =
      (a.factorial : ℝ) / (∏ j ∈ Finset.range (a + 1), (θ + (b : ℝ) + (j : ℝ))) := by
  unfold beta
  rw [Real.Gamma_nat_eq_factorial]
  have hrec : ∀ k : ℕ, Real.Gamma ((b : ℝ) + θ + (k : ℝ)) =
      (∏ j ∈ Finset.range k, (θ + (b : ℝ) + (j : ℝ))) * Real.Gamma ((b : ℝ) + θ) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.prod_range_succ, Nat.cast_add, Nat.cast_one, ← add_assoc,
        Real.Gamma_add_one (by positivity), ih]
      ring
  have hsum : (a : ℝ) + 1 + ((b : ℝ) + θ) = (b : ℝ) + θ + ((a + 1 : ℕ) : ℝ) := by
    push_cast; ring
  rw [hsum, hrec (a + 1)]
  have hG : Real.Gamma ((b : ℝ) + θ) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hP : (∏ j ∈ Finset.range (a + 1), (θ + (b : ℝ) + (j : ℝ))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => by positivity
  field_simp [hG, hP]

/-- Source: ruggiero_walker2009_fertility, sec. 1, p. 708. -/
theorem integral_betaMeasure_one_pow_mul_one_sub_pow {θ : ℝ} (hθ : 0 < θ) (a b : ℕ) :
    (∫ v, v ^ a * (1 - v) ^ b ∂betaMeasure 1 θ) =
      θ * (a.factorial : ℝ) / (∏ j ∈ Finset.range (a + 1), (θ + (b : ℝ) + (j : ℝ))) := by
  have ha1 : (0 : ℝ) < (a : ℝ) + 1 := by positivity
  have hbθ : (0 : ℝ) < (b : ℝ) + θ := by positivity
  have hbetapos : 0 < beta ((a : ℝ) + 1) ((b : ℝ) + θ) := beta_pos ha1 hbθ
  have hEq : ∀ v : ℝ,
      ENNReal.ofReal (v ^ a * (1 - v) ^ b) * betaPDF 1 θ v =
        ENNReal.ofReal (θ * beta ((a : ℝ) + 1) ((b : ℝ) + θ)) *
          betaPDF ((a : ℝ) + 1) ((b : ℝ) + θ) v := by
    intro v
    by_cases hv : 0 < v ∧ v < 1
    · rw [betaPDF_of_pos_lt_one hv.1 hv.2, betaPDF_of_pos_lt_one hv.1 hv.2,
        ← ENNReal.ofReal_mul (by
          exact mul_nonneg (pow_nonneg hv.1.le a) (pow_nonneg (by linarith) b)),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [beta_one_eq_inv hθ]
      have h1 : (1 : ℝ) / θ⁻¹ = θ := by field_simp [hθ.ne']
      have h2 : v ^ (((a : ℝ) + 1) - 1) = v ^ a := by
        rw [add_sub_cancel_right, Real.rpow_natCast]
      have h3 : (1 - v) ^ (((b : ℝ) + θ) - 1) = (1 - v) ^ b * (1 - v) ^ (θ - 1) := by
        rw [show ((b : ℝ) + θ) - 1 = (b : ℝ) + (θ - 1) by ring,
          Real.rpow_add (by linarith), Real.rpow_natCast]
      have h4 : v ^ ((1 : ℝ) - 1) = 1 := by simp
      rw [h1, h2, h3, h4]
      field_simp [hbetapos.ne']
    · have hv' : v ≤ 0 ∨ 1 ≤ v := by
        by_contra h
        push Not at h
        exact hv h
      rcases hv' with hle | hge
      · simp [betaPDF_eq_zero_of_nonpos hle]
      · simp [betaPDF_eq_zero_of_one_le hge]
  have hnn : ∀ᵐ v ∂betaMeasure 1 θ, 0 ≤ v ^ a * (1 - v) ^ b := by
    filter_upwards [betaMeasure_one_ae_mem_Ioo θ] with v hv
    exact mul_nonneg (pow_nonneg hv.1.le a) (pow_nonneg (by linarith [hv.2]) b)
  rw [integral_eq_lintegral_of_nonneg_ae hnn (by fun_prop)]
  have hm1 : Measurable (betaPDF 1 θ) := (measurable_betaPDFReal 1 θ).ennreal_ofReal
  have hm2 : Measurable (betaPDF ((a : ℝ) + 1) ((b : ℝ) + θ)) :=
    (measurable_betaPDFReal _ _).ennreal_ofReal
  have hlint : (∫⁻ v, ENNReal.ofReal (v ^ a * (1 - v) ^ b) ∂betaMeasure 1 θ) =
      ENNReal.ofReal (θ * beta ((a : ℝ) + 1) ((b : ℝ) + θ)) := by
    rw [betaMeasure, lintegral_withDensity_eq_lintegral_mul _ hm1 (by fun_prop)]
    have hfun : (fun v => (betaPDF 1 θ * fun v => ENNReal.ofReal (v ^ a * (1 - v) ^ b)) v) =
        fun v => ENNReal.ofReal (θ * beta ((a : ℝ) + 1) ((b : ℝ) + θ)) *
          betaPDF ((a : ℝ) + 1) ((b : ℝ) + θ) v := by
      funext v
      simp only [Pi.mul_apply]
      rw [mul_comm, hEq v]
    rw [hfun, lintegral_const_mul _ hm2, lintegral_betaPDF_eq_one ha1 hbθ, mul_one]
  rw [hlint, ENNReal.toReal_ofReal (by positivity), beta_nat_add_one_eq hθ a b, mul_div_assoc']

/-- Source: ruggiero_walker2009_fertility, sec. 1, p. 708. -/
theorem integral_betaMeasure_one_one_sub_pow {θ : ℝ} (hθ : 0 < θ) (b : ℕ) :
    (∫ v, (1 - v) ^ b ∂betaMeasure 1 θ) = θ / (θ + (b : ℝ)) := by
  simpa using integral_betaMeasure_one_pow_mul_one_sub_pow hθ 0 b

end BetaOneMoments

/-! ## Sethuraman stick-breaking construction of the Dirichlet process law -/

section SethuramanConstruction

variable {E : Type*} [MeasurableSpace E]

/-- Source: ruggiero_walker2009_fertility, sec. 1, p. 708. -/
noncomputable def stickRem (v : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∏ j ∈ Finset.range k, (1 - clampUnit (v j))

/-- Source: ruggiero_walker2009_fertility, sec. 1, p. 708. -/
noncomputable def stickWeight (v : ℕ → ℝ) (k : ℕ) : ℝ :=
  clampUnit (v k) * stickRem v k

/-- Source: ruggiero_walker2009_fertility, sec. 1, p. 708. -/
theorem stickRem_nonneg (v : ℕ → ℝ) (k : ℕ) : 0 ≤ stickRem v k :=
  Finset.prod_nonneg fun j _ => sub_nonneg.mpr (clampUnit_mem (v j)).2

/-- Source: ruggiero_walker2009_fertility, sec. 1, p. 708. -/
theorem stickRem_le_one (v : ℕ → ℝ) (k : ℕ) : stickRem v k ≤ 1 := by
  induction k with
  | zero => simp [stickRem]
  | succ k ih =>
    unfold stickRem at ih ⊢
    rw [Finset.prod_range_succ]
    have h0 : 0 ≤ 1 - clampUnit (v k) := sub_nonneg.mpr (clampUnit_mem (v k)).2
    have h1 : 1 - clampUnit (v k) ≤ 1 := by linarith [(clampUnit_mem (v k)).1]
    exact (mul_le_mul_of_nonneg_right ih h0).trans (by linarith)

/-- Source: ruggiero_walker2009_fertility, sec. 1, p. 708. -/
theorem stickWeight_nonneg (v : ℕ → ℝ) (k : ℕ) : 0 ≤ stickWeight v k :=
  mul_nonneg (clampUnit_mem (v k)).1 (stickRem_nonneg v k)

/-- Source: ruggiero_walker2009_fertility, sec. 1, p. 708. -/
theorem sum_stickWeight_range (v : ℕ → ℝ) (n : ℕ) :
    (∑ k ∈ Finset.range n, stickWeight v k) = 1 - stickRem v n := by
  induction n with
  | zero => simp [stickRem]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, stickWeight]
    have hsucc : stickRem v (n + 1) = stickRem v n * (1 - clampUnit (v n)) := by
      unfold stickRem
      rw [Finset.prod_range_succ]
    rw [hsucc]
    ring

/-- Source: ruggiero_walker2009_fertility, sec. 1, p. 708. -/
theorem summable_stickWeight (v : ℕ → ℝ) : Summable (stickWeight v) := by
  refine summable_of_sum_range_le (fun k => stickWeight_nonneg v k) (c := 1) fun n => ?_
  rw [sum_stickWeight_range]
  linarith [stickRem_nonneg v n]

/-- Source: ruggiero_walker2009_fertility, sec. 1, p. 708. -/
theorem tsum_stickWeight_le_one (v : ℕ → ℝ) : (∑' k, stickWeight v k) ≤ 1 := by
  refine (summable_stickWeight v).tsum_le_of_sum_range_le fun n => ?_
  rw [sum_stickWeight_range]
  linarith [stickRem_nonneg v n]

/-- Source: ruggiero_walker2009_fertility, sec. 1, p. 708. -/
theorem measurable_stickRem (k : ℕ) : Measurable (fun v : ℕ → ℝ => stickRem v k) := by
  unfold stickRem
  exact Finset.measurable_prod _ fun j _ =>
    measurable_const.sub (continuous_clampUnit.measurable.comp (measurable_pi_apply j))

/-- Source: ruggiero_walker2009_fertility, sec. 1, p. 708. -/
theorem measurable_stickWeight (k : ℕ) : Measurable (fun v : ℕ → ℝ => stickWeight v k) :=
  (continuous_clampUnit.measurable.comp (measurable_pi_apply k)).mul (measurable_stickRem k)

/-- Source: ruggiero_walker2009_fertility, sec. 1, p. 708. -/
noncomputable def stickBetaMeasure (θ : ℝ) : Measure (ℕ → ℝ) :=
  Measure.infinitePi (fun _ : ℕ => betaMeasure 1 θ)

/-- Source: ruggiero_walker2009_fertility, sec. 1, p. 708. -/
theorem stickBetaMeasure_isProbabilityMeasure {θ : ℝ} (hθ : 0 < θ) :
    IsProbabilityMeasure (stickBetaMeasure θ) := by
  let : IsProbabilityMeasure (betaMeasure 1 θ) := isProbabilityMeasureBeta one_pos hθ
  unfold stickBetaMeasure
  infer_instance

/-- Source: ruggiero_walker2009_fertility, sec. 1, p. 708. -/
noncomputable def stickAtomMeasure (ν₀ : ProbabilityMeasure E) : Measure (ℕ → E) :=
  Measure.infinitePi (fun _ : ℕ => (ν₀ : Measure E))

/-- Source: ruggiero_walker2009_fertility, sec. 1, p. 708. -/
theorem stickAtomMeasure_isProbabilityMeasure (ν₀ : ProbabilityMeasure E) :
    IsProbabilityMeasure (stickAtomMeasure ν₀) := by
  unfold stickAtomMeasure
  infer_instance

/-- Source: ruggiero_walker2009_fertility, sec. 1, p. 708. -/
noncomputable def stickBaseMeasure (θ : ℝ) (ν₀ : ProbabilityMeasure E) :
    Measure ((ℕ → ℝ) × (ℕ → E)) :=
  (stickBetaMeasure θ).prod (stickAtomMeasure ν₀)

/-- Source: ruggiero_walker2009_fertility, sec. 1, p. 708. -/
theorem stickBaseMeasure_isProbabilityMeasure {θ : ℝ} (hθ : 0 < θ) (ν₀ : ProbabilityMeasure E) :
    IsProbabilityMeasure (stickBaseMeasure θ ν₀) := by
  let : IsProbabilityMeasure (stickBetaMeasure θ) := stickBetaMeasure_isProbabilityMeasure hθ
  let : IsProbabilityMeasure (stickAtomMeasure ν₀) := stickAtomMeasure_isProbabilityMeasure ν₀
  unfold stickBaseMeasure
  infer_instance

/-- Source: ruggiero_walker2009_fertility, sec. 1, p. 708. -/
theorem stickWeight_tsum_eq_one_ae {θ : ℝ} (hθ : 0 < θ) :
    ∀ᵐ v ∂stickBetaMeasure θ, (∑' k, stickWeight v k) = 1 := by
  let : IsProbabilityMeasure (betaMeasure 1 θ) := isProbabilityMeasureBeta one_pos hθ
  let : IsProbabilityMeasure (stickBetaMeasure θ) := stickBetaMeasure_isProbabilityMeasure hθ
  have hfactor : (∫ x, (1 - clampUnit x) ∂betaMeasure 1 θ) = θ / (θ + 1) := by
    have hae : (fun x : ℝ => 1 - clampUnit x) =ᵐ[betaMeasure 1 θ] fun x => 1 - x := by
      filter_upwards [betaMeasure_one_ae_mem_Ioo θ] with x hx
      rw [clampUnit_of_mem ⟨hx.1.le, hx.2.le⟩]
    rw [integral_congr_ae hae]
    simpa using integral_betaMeasure_one_one_sub_pow hθ 1
  have hint_rem (n : ℕ) : (∫ v, stickRem v n ∂stickBetaMeasure θ) =
      (θ / (θ + 1)) ^ n := by
    let I : Finset ℕ := Finset.range n
    have hmap : (stickBetaMeasure θ).map I.restrict = Measure.pi fun _ : I => betaMeasure 1 θ :=
      Measure.infinitePi_map_restrict (μ := fun _ : ℕ => betaMeasure 1 θ)
    let g : (I → ℝ) → ℝ := fun x => ∏ j : I, (1 - clampUnit (x j))
    have hg_meas : Measurable g :=
      Finset.measurable_prod _ fun j _ =>
        measurable_const.sub (continuous_clampUnit.measurable.comp (measurable_pi_apply j))
    have hrew : (fun v : ℕ → ℝ => stickRem v n) = fun v => g (I.restrict v) := by
      funext v
      unfold stickRem
      exact (Finset.prod_coe_sort I fun j => 1 - clampUnit (v j)).symm
    have himap : (∫ x, g x ∂((stickBetaMeasure θ).map I.restrict)) =
        ∫ v, g (I.restrict v) ∂stickBetaMeasure θ :=
      integral_map (Finset.measurable_restrict I).aemeasurable hg_meas.aestronglyMeasurable
    rw [hrew, ← himap, hmap]
    dsimp only [g]
    rw [MeasureTheory.integral_fintype_prod_eq_prod fun (_ : I) x => 1 - clampUnit x]
    simp [hfactor, I, div_pow]
  have hsum_lint : (∫⁻ v, ∑' n, ENNReal.ofReal (stickRem v n) ∂stickBetaMeasure θ) ≠ ⊤ := by
    rw [lintegral_tsum fun n => (measurable_stickRem n).ennreal_ofReal.aemeasurable]
    have hterm (n : ℕ) :
        (∫⁻ v, ENNReal.ofReal (stickRem v n) ∂stickBetaMeasure θ) =
          ENNReal.ofReal ((θ / (θ + 1)) ^ n) := by
      rw [← ofReal_integral_eq_lintegral_ofReal
        ((integrable_const (1 : ℝ)).mono' (measurable_stickRem n).aestronglyMeasurable
          (Eventually.of_forall fun v => by
            rw [Real.norm_eq_abs, abs_of_nonneg (stickRem_nonneg v n)]
            exact stickRem_le_one v n))
        (Eventually.of_forall fun v => stickRem_nonneg v n), hint_rem n]
    simp_rw [hterm]
    have hr : θ / (θ + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    have hge0 : 0 ≤ θ / (θ + 1) := by positivity
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => pow_nonneg hge0 n)
      (summable_geometric_of_lt_one hge0 hr)]
    exact ENNReal.ofReal_ne_top
  have hae_fin := ae_lt_top (Measurable.tsum fun n =>
    (measurable_stickRem n).ennreal_ofReal) hsum_lint
  filter_upwards [hae_fin] with v hv
  have hs : Summable (stickRem v) := by
    refine summable_of_sum_range_le (fun n => stickRem_nonneg v n)
      (c := (∑' n, ENNReal.ofReal (stickRem v n)).toReal) fun N => ?_
    have hle : ENNReal.ofReal (∑ n ∈ Finset.range N, stickRem v n) ≤
        ∑' n, ENNReal.ofReal (stickRem v n) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun n _ => stickRem_nonneg v n]
      exact ENNReal.sum_le_tsum _
    exact (ENNReal.ofReal_le_iff_le_toReal hv.ne).mp hle
  have hrem0 : Tendsto (stickRem v) atTop (𝓝 0) := hs.tendsto_atTop_zero
  have hsum_t : Tendsto (fun n => ∑ k ∈ Finset.range n, stickWeight v k) atTop (𝓝 1) := by
    have h1 : (fun n => ∑ k ∈ Finset.range n, stickWeight v k) = fun n => 1 - stickRem v n :=
      funext (sum_stickWeight_range v)
    rw [h1]
    simpa using tendsto_const_nhds.sub hrem0
  exact tendsto_nhds_unique ((summable_stickWeight v).hasSum.tendsto_sum_nat) hsum_t

/-- Source: ruggiero_walker2009_fertility, sec. 1, p. 708. -/
noncomputable def stickMeasure (ν₀ : ProbabilityMeasure E) (ω : (ℕ → ℝ) × (ℕ → E)) : Measure E :=
  Measure.sum (fun k => ENNReal.ofReal (stickWeight ω.1 k) • Measure.dirac (ω.2 k)) +
    ENNReal.ofReal (1 - ∑' k, stickWeight ω.1 k) • (ν₀ : Measure E)

/-- Source: ruggiero_walker2009_fertility, sec. 1, p. 708. -/
theorem stickMeasure_isProbabilityMeasure (ν₀ : ProbabilityMeasure E) (ω : (ℕ → ℝ) × (ℕ → E)) :
    IsProbabilityMeasure (stickMeasure ν₀ ω) := by
  refine ⟨?_⟩
  unfold stickMeasure
  rw [Measure.add_apply, Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, mul_one, measure_univ]
  rw [← ENNReal.ofReal_tsum_of_nonneg (stickWeight_nonneg ω.1) (summable_stickWeight ω.1),
    ← ENNReal.ofReal_add (tsum_nonneg (stickWeight_nonneg ω.1))
      (sub_nonneg.mpr (tsum_stickWeight_le_one ω.1))]
  simp

/-- Source: ruggiero_walker2009_fertility, sec. 1, p. 708. -/
noncomputable def stickProbMap (ν₀ : ProbabilityMeasure E) (ω : (ℕ → ℝ) × (ℕ → E)) :
    ProbabilityMeasure E :=
  ⟨stickMeasure ν₀ ω, stickMeasure_isProbabilityMeasure ν₀ ω⟩

/-- Source: ruggiero_walker2009_fertility, sec. 1, p. 708. -/
theorem measurable_stickProbMap (ν₀ : ProbabilityMeasure E) : Measurable (stickProbMap ν₀) := by
  apply Measurable.subtype_mk
  apply Measure.measurable_of_measurable_coe
  intro s hs
  have hfun : (fun ω : (ℕ → ℝ) × (ℕ → E) => stickMeasure ν₀ ω s) =
      fun ω => (∑' k, ENNReal.ofReal (stickWeight ω.1 k) * s.indicator 1 (ω.2 k)) +
        ENNReal.ofReal (1 - ∑' k, stickWeight ω.1 k) * (ν₀ : Measure E) s := by
    funext ω
    unfold stickMeasure
    rw [Measure.add_apply, Measure.sum_apply _ hs]
    simp only [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs]
  rw [hfun]
  have hsum_m : Measurable (fun ω : (ℕ → ℝ) × (ℕ → E) => ∑' k, stickWeight ω.1 k) := by
    have h1 : (fun ω : (ℕ → ℝ) × (ℕ → E) => ∑' k, stickWeight ω.1 k) =
        fun ω => (∑' k, ENNReal.ofReal (stickWeight ω.1 k)).toReal := by
      funext ω
      rw [← ENNReal.ofReal_tsum_of_nonneg (stickWeight_nonneg ω.1) (summable_stickWeight ω.1),
        ENNReal.toReal_ofReal (tsum_nonneg (stickWeight_nonneg ω.1))]
    rw [h1]
    exact (Measurable.tsum fun k =>
      ((measurable_stickWeight k).comp measurable_fst).ennreal_ofReal).ennreal_toReal
  refine (Measurable.tsum fun k => ?_).add ?_
  · exact (((measurable_stickWeight k).comp measurable_fst).ennreal_ofReal).mul
      ((measurable_const.indicator hs).comp ((measurable_pi_apply k).comp measurable_snd))
  · exact ((measurable_const.sub hsum_m).ennreal_ofReal).mul measurable_const

/-- Source: ruggiero_walker2009_fertility, sec. 1, p. 708, eq. (1.1). -/
noncomputable def dirichletProcessLaw (θ : ℝ) (ν₀ : ProbabilityMeasure E) :
    Measure (ProbabilityMeasure E) :=
  (stickBaseMeasure θ ν₀).map (stickProbMap ν₀)

/-- Source: ruggiero_walker2009_fertility, sec. 1, p. 708, eq. (1.1). -/
theorem dirichletProcessLaw_isProbabilityMeasure {θ : ℝ} (hθ : 0 < θ) (ν₀ : ProbabilityMeasure E) :
    IsProbabilityMeasure (dirichletProcessLaw θ ν₀) := by
  let : IsProbabilityMeasure (stickBaseMeasure θ ν₀) :=
    stickBaseMeasure_isProbabilityMeasure hθ ν₀
  refine ⟨?_⟩
  rw [dirichletProcessLaw, Measure.map_apply (measurable_stickProbMap ν₀) MeasurableSet.univ,
    Set.preimage_univ, measure_univ]

/-- Source: ruggiero_walker2009_fertility, sec. 1, p. 708. -/
noncomputable def convexCombProb (p : ℝ) (μ₁ μ₂ : ProbabilityMeasure E) : ProbabilityMeasure E :=
  ⟨ENNReal.ofReal (clampUnit p) • (μ₁ : Measure E) +
    ENNReal.ofReal (1 - clampUnit p) • (μ₂ : Measure E), ⟨by
    simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_add (clampUnit_mem p).1 (sub_nonneg.mpr (clampUnit_mem p).2)]
    simp⟩⟩

/-- Source: ruggiero_walker2009_fertility, sec. 1, p. 708. -/
theorem stickMeasure_shift_eq (ν₀ : ProbabilityMeasure E) (v : ℕ → ℝ) (y : ℕ → E) :
    stickMeasure ν₀ (v, y) =
      ENNReal.ofReal (clampUnit (v 0)) • Measure.dirac (y 0) +
        ENNReal.ofReal (1 - clampUnit (v 0)) •
          stickMeasure ν₀ (fun k => v (k + 1), fun k => y (k + 1)) := by
  have hrem_shift (k : ℕ) :
      stickRem v (k + 1) = (1 - clampUnit (v 0)) * stickRem (fun j => v (j + 1)) k := by
    unfold stickRem
    rw [Finset.prod_range_succ']
    ring
  have hw_shift (k : ℕ) :
      stickWeight v (k + 1) = (1 - clampUnit (v 0)) * stickWeight (fun j => v (j + 1)) k := by
    unfold stickWeight
    rw [hrem_shift]
    ring
  have hw0 : stickWeight v 0 = clampUnit (v 0) := by simp [stickWeight, stickRem]
  have htsum_shift : (∑' k, stickWeight v k) =
      clampUnit (v 0) + (1 - clampUnit (v 0)) * ∑' k, stickWeight (fun j => v (j + 1)) k := by
    rw [(summable_stickWeight v).tsum_eq_zero_add, hw0]
    simp_rw [hw_shift]
    rw [tsum_mul_left]
  have hleft : 1 - ∑' k, stickWeight v k =
      (1 - clampUnit (v 0)) * (1 - ∑' k, stickWeight (fun j => v (j + 1)) k) := by
    rw [htsum_shift]; ring
  ext s hs
  simp only [stickMeasure, Measure.add_apply, Measure.smul_apply, Measure.sum_apply _ hs,
    smul_eq_mul, Measure.dirac_apply' _ hs]
  have hterm (k : ℕ) :
      ENNReal.ofReal (stickWeight v (k + 1)) * s.indicator 1 (y (k + 1)) =
        ENNReal.ofReal (1 - clampUnit (v 0)) *
          (ENNReal.ofReal (stickWeight (fun j => v (j + 1)) k) * s.indicator 1 (y (k + 1))) := by
    rw [hw_shift, ENNReal.ofReal_mul (sub_nonneg.mpr (clampUnit_mem (v 0)).2), mul_assoc]
  have hsum_enn :
      (∑' k, ENNReal.ofReal (stickWeight v k) * s.indicator 1 (y k)) =
        ENNReal.ofReal (clampUnit (v 0)) * s.indicator 1 (y 0) +
          ENNReal.ofReal (1 - clampUnit (v 0)) *
            ∑' k, ENNReal.ofReal (stickWeight (fun j => v (j + 1)) k) *
              s.indicator 1 (y (k + 1)) := by
    rw [tsum_eq_zero_add' ENNReal.summable, hw0]
    simp_rw [hterm]
    rw [ENNReal.tsum_mul_left]
  rw [hsum_enn, hleft, ENNReal.ofReal_mul (sub_nonneg.mpr (clampUnit_mem (v 0)).2)]
  ring

/-- Source: ruggiero_walker2009_fertility, sec. 1, p. 708. -/
theorem stickProbMap_shift_eq (ν₀ : ProbabilityMeasure E) (v : ℕ → ℝ) (y : ℕ → E) :
    stickProbMap ν₀ (v, y) =
      convexCombProb (v 0) ⟨Measure.dirac (y 0), inferInstance⟩
        (stickProbMap ν₀ (fun k => v (k + 1), fun k => y (k + 1))) :=
  Subtype.ext (stickMeasure_shift_eq ν₀ v y)

/-- Source: ruggiero_walker2009_fertility, sec. 1, p. 708. -/
theorem infinitePi_map_head_tail {α : Type*} [MeasurableSpace α]
    (m : Measure α) [IsProbabilityMeasure m] :
    (Measure.infinitePi (fun _ : ℕ => m)).map (fun f : ℕ → α => (f 0, fun k => f (k + 1))) =
      m.prod (Measure.infinitePi (fun _ : ℕ => m)) := by
  let hmeas : Measurable (fun f : ℕ → α => (f 0, fun k => f (k + 1))) :=
    (measurable_pi_apply 0).prodMk (Measurable.of_eval fun k => measurable_pi_apply (k + 1))
  let e : (ℕ → α) ≃ᵐ α × (ℕ → α) :=
    { toFun := fun f => (f 0, fun k => f (k + 1))
      invFun := fun p k => match k with | 0 => p.1 | k + 1 => p.2 k
      left_inv := fun f => by funext k; cases k <;> rfl
      right_inv := fun p => by cases p; rfl
      measurable_toFun := hmeas
      measurable_invFun := Measurable.of_eval fun k => by
        cases k with
        | zero => exact measurable_fst
        | succ k => exact (measurable_pi_apply k).comp measurable_snd }
  have hEq : (m.prod (Measure.infinitePi (fun _ : ℕ => m))).map e.symm =
      Measure.infinitePi (fun _ : ℕ => m) := by
    apply Measure.eq_infinitePi
    intro I u hu
    let J : Finset ℕ := I.preimage Nat.succ (Set.injOn_of_injective Nat.succ_injective)
    have hpre : e.symm ⁻¹' Set.pi (I : Set ℕ) u =
        (if 0 ∈ I then u 0 else Set.univ) ×ˢ Set.pi (J : Set ℕ) (fun k => u (k + 1)) := by
      ext ⟨a, g⟩
      simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod,
        Finset.mem_preimage, J]
      constructor
      · intro h
        refine ⟨?_, fun k hk => h (k + 1) hk⟩
        split_ifs with h0
        · exact h 0 h0
        · trivial
      · rintro ⟨h0, hsucc⟩ i hi
        cases i with
        | zero =>
          simp only [hi, ↓reduceIte] at h0
          exact h0
        | succ k => exact hsucc k hi
    have hpi_meas : MeasurableSet (Set.pi (I : Set ℕ) u) :=
      MeasurableSet.pi I.countable_toSet fun i _ => hu i
    rw [Measure.map_apply e.symm.measurable hpi_meas, hpre, Measure.prod_prod,
      Measure.infinitePi_pi _ fun k _ => hu (k + 1)]
    have hprod_J : (∏ k ∈ J, m (u (k + 1))) = ∏ i ∈ I.erase 0, m (u i) := by
      refine Finset.prod_nbij Nat.succ (fun k hk => ?_)
        (fun _ _ _ _ h => Nat.succ.inj h) (fun i hi => ?_) (fun _ _ => rfl)
      · exact Finset.mem_erase.mpr ⟨Nat.succ_ne_zero k, Finset.mem_preimage.mp hk⟩
      · obtain ⟨hne, hiI⟩ := Finset.mem_erase.mp hi
        cases i with
        | zero => exact absurd rfl hne
        | succ k => exact ⟨k, Finset.mem_preimage.mpr hiI, rfl⟩
    rw [hprod_J]
    by_cases h0 : 0 ∈ I
    · simp only [h0, ↓reduceIte]
      exact Finset.mul_prod_erase I (fun i => m (u i)) h0
    · simp only [h0, ↓reduceIte, measure_univ, one_mul, Finset.erase_eq_of_notMem h0]
  calc (Measure.infinitePi (fun _ : ℕ => m)).map e
      = ((m.prod (Measure.infinitePi (fun _ : ℕ => m))).map e.symm).map e := by rw [hEq]
    _ = (m.prod (Measure.infinitePi (fun _ : ℕ => m))).map (e ∘ e.symm) :=
        Measure.map_map e.measurable e.symm.measurable
    _ = m.prod (Measure.infinitePi (fun _ : ℕ => m)) := by
        simp [Function.comp_def]

end SethuramanConstruction

/-! ## Exact cylindrical Ewens/CRP moments and finite-partition Dirichlet marginals -/

section CRPCylindricalMoments

variable {E : Type*} [MeasurableSpace E]

/-- Source: ruggiero_walker2009_fertility, sec. 1, p. 708. -/
def piInsertEquiv (a : ℕ) (s : Finset ℕ) (ha : a ∉ s) :
    (↥(insert a s) → E) ≃ᵐ E × (↥s → E) where
  toFun x := (x ⟨a, Finset.mem_insert_self a s⟩, fun j => x ⟨j.1, Finset.mem_insert_of_mem j.2⟩)
  invFun p i := if h : i.1 = a then p.1
    else p.2 ⟨i.1, (Finset.mem_insert.mp i.2).resolve_left h⟩
  left_inv x := by
    funext ⟨i, hi⟩
    by_cases h : i = a
    · subst h; simp
    · simp [h]
  right_inv p := by
    rcases p with ⟨y, z⟩
    ext
    · simp
    · rename_i j
      have hj : j.1 ≠ a := fun h => ha (h ▸ j.2)
      simp [hj]
  measurable_toFun :=
    (measurable_pi_apply _).prodMk (Measurable.of_eval fun j => measurable_pi_apply _)
  measurable_invFun := Measurable.of_eval fun i => by
    change Measurable (fun p : E × (↥s → E) => if h' : i.1 = a then p.1
      else p.2 ⟨i.1, (Finset.mem_insert.mp i.2).resolve_left h'⟩)
    by_cases h : i.1 = a
    · have hf : (fun p : E × (↥s → E) => if h' : i.1 = a then p.1
          else p.2 ⟨i.1, (Finset.mem_insert.mp i.2).resolve_left h'⟩) = Prod.fst := by
        funext p; simp [h]
      rw [hf]; exact measurable_fst
    · have hf : (fun p : E × (↥s → E) => if h' : i.1 = a then p.1
          else p.2 ⟨i.1, (Finset.mem_insert.mp i.2).resolve_left h'⟩) =
          (fun f : ↥s → E => f ⟨i.1, (Finset.mem_insert.mp i.2).resolve_left h⟩) ∘ Prod.snd := by
        funext p; simp [h]
      rw [hf]; exact (measurable_pi_apply _).comp measurable_snd

/-- Source: ruggiero_walker2009_fertility, sec. 1, p. 708. -/
theorem measurePreserving_piInsertEquiv (m : Measure E) [IsProbabilityMeasure m]
    (a : ℕ) (s : Finset ℕ) (ha : a ∉ s) :
    MeasurePreserving (piInsertEquiv (E := E) a s ha)
      (Measure.pi fun _ : ↥(insert a s) => m)
      (m.prod (Measure.pi fun _ : ↥s => m)) := by
  refine ⟨(piInsertEquiv a s ha).measurable, ?_⟩
  have hsym : (m.prod (Measure.pi fun _ : ↥s => m)).map (piInsertEquiv a s ha).symm =
      Measure.pi fun _ : ↥(insert a s) => m := by
    symm
    refine Measure.pi_eq fun t ht => ?_
    have hpre : (piInsertEquiv a s ha).symm ⁻¹' Set.univ.pi t =
        t ⟨a, Finset.mem_insert_self a s⟩ ×ˢ
          Set.univ.pi (fun j : ↥s => t ⟨j.1, Finset.mem_insert_of_mem j.2⟩) := by
      ext ⟨y, z⟩
      simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod, piInsertEquiv]
      constructor
      · intro h
        refine ⟨by simpa using h ⟨a, Finset.mem_insert_self a s⟩, fun j => ?_⟩
        have hj : j.1 ≠ a := fun hja => ha (hja ▸ j.2)
        simpa [hj] using h ⟨j.1, Finset.mem_insert_of_mem j.2⟩
      · rintro ⟨hy, hz⟩ ⟨i, hi⟩
        by_cases hia : i = a
        · subst hia; simpa using hy
        · simpa [hia] using hz ⟨i, (Finset.mem_insert.mp hi).resolve_left hia⟩
    rw [Measure.map_apply (piInsertEquiv a s ha).symm.measurable (MeasurableSet.univ_pi ht),
      hpre, Measure.prod_prod, Measure.pi_pi]
    have hcard : (∏ i : ↥(insert a s), m (t i)) =
        m (t ⟨a, Finset.mem_insert_self a s⟩) *
          ∏ j : ↥s, m (t ⟨j.1, Finset.mem_insert_of_mem j.2⟩) := by
      have h1 := Finset.prod_coe_sort (insert a s)
        (fun i => if h : i ∈ insert a s then m (t ⟨i, h⟩) else 1)
      have h2 := Finset.prod_coe_sort s
        (fun i => if h : i ∈ insert a s then m (t ⟨i, h⟩) else 1)
      have hl : (∏ i : ↥(insert a s), m (t i)) =
          ∏ i ∈ insert a s, if h : i ∈ insert a s then m (t ⟨i, h⟩) else 1 := by
        rw [← h1]
        exact Finset.prod_congr rfl fun i _ => by simp [i.2]
      have hr : (∏ j : ↥s, m (t ⟨j.1, Finset.mem_insert_of_mem j.2⟩)) =
          ∏ i ∈ s, if h : i ∈ insert a s then m (t ⟨i, h⟩) else 1 := by
        rw [← h2]
        exact Finset.prod_congr rfl fun j _ => by simp [Finset.mem_insert_of_mem j.2]
      rw [hl, hr, Finset.prod_insert ha, dite_eq_left (Finset.mem_insert_self a s)]
    exact hcard.symm
  calc (Measure.pi fun _ : ↥(insert a s) => m).map (piInsertEquiv a s ha)
      = ((m.prod (Measure.pi fun _ : ↥s => m)).map (piInsertEquiv a s ha).symm).map
          (piInsertEquiv a s ha) := by rw [hsym]
    _ = (m.prod (Measure.pi fun _ : ↥s => m)).map
          ((piInsertEquiv a s ha) ∘ (piInsertEquiv a s ha).symm) :=
        Measure.map_map (piInsertEquiv a s ha).measurable (piInsertEquiv a s ha).symm.measurable
    _ = m.prod (Measure.pi fun _ : ↥s => m) := by simp [Function.comp_def]

/-- Source: ruggiero_walker2009_fertility, sec. 1, p. 708. -/
def mergeSub (S A : Finset ℕ) (y₀ : E) (z : ↥(S \ A) → E) (i : S) : E :=
  if h : i.1 ∈ A then y₀ else z ⟨i.1, Finset.mem_sdiff.mpr ⟨i.2, h⟩⟩

/-- Source: ruggiero_walker2009_fertility, sec. 1, p. 708. -/
theorem measurable_mergeSub (S A : Finset ℕ) :
    Measurable (fun p : E × (↥(S \ A) → E) => mergeSub S A p.1 p.2) := by
  refine Measurable.of_eval fun i => ?_
  unfold mergeSub
  by_cases h : i.1 ∈ A
  · simp only [h, ↓reduceDIte]; exact measurable_fst
  · simp only [h, ↓reduceDIte]; exact (measurable_pi_apply _).comp measurable_snd

/-- Source: ruggiero_walker2009_fertility, sec. 1, p. 708. -/
noncomputable def cylEvalSet (S : Finset ℕ) (φ : (S → E) → ℝ)
    (μ : ProbabilityMeasure E) : ℝ :=
  ∫ x : S → E, φ x ∂(Measure.pi fun _ : S => (μ : Measure E))

/-- Source: ruggiero_walker2009_fertility, sec. 1, p. 708. -/
theorem measure_pi_isEmpty {ι : Type*} [Fintype ι] [IsEmpty ι] (m : ι → Measure E)
    [∀ i, IsProbabilityMeasure (m i)] :
    Measure.pi m = Measure.dirac isEmptyElim := by
  refine Measure.pi_eq fun u _ => ?_
  rw [Measure.dirac_apply' _ (MeasurableSet.univ_pi fun i => isEmptyElim i)]
  have hmem : (isEmptyElim : ι → E) ∈ Set.univ.pi u := fun i _ => isEmptyElim i
  simp [hmem]

/-- Source: ruggiero_walker2009_fertility, sec. 1, p. 708. -/
theorem measurable_pi_probMeasure (S : Finset ℕ) :
    Measurable (fun μ : ProbabilityMeasure E =>
      Measure.pi fun _ : S => (μ : Measure E)) := by
  induction S using Finset.induction_on with
  | empty =>
    apply Measure.measurable_of_measurable_coe
    intro t _
    have hconst : (fun μ : ProbabilityMeasure E =>
        (Measure.pi fun _ : (∅ : Finset ℕ) => (μ : Measure E)) t) =
        fun _ => Measure.dirac (isEmptyElim : (∅ : Finset ℕ) → E) t := by
      funext μ
      rw [measure_pi_isEmpty]
    rw [hconst]
    exact measurable_const
  | @insert a s ha ih =>
    have hmap : (fun μ : ProbabilityMeasure E =>
        Measure.pi fun _ : ↥(insert a s) => (μ : Measure E)) =
        fun μ : ProbabilityMeasure E =>
          ((μ : Measure E).prod (Measure.pi fun _ : ↥s => (μ : Measure E))).map
            (piInsertEquiv a s ha).symm := by
      funext μ
      have hmp := measurePreserving_piInsertEquiv (μ : Measure E) a s ha
      calc Measure.pi (fun _ : ↥(insert a s) => (μ : Measure E))
          = (Measure.pi fun _ : ↥(insert a s) => (μ : Measure E)).map
              ((piInsertEquiv a s ha).symm ∘ (piInsertEquiv a s ha)) := by
            simp [Function.comp_def]
        _ = ((Measure.pi fun _ : ↥(insert a s) => (μ : Measure E)).map
              (piInsertEquiv a s ha)).map (piInsertEquiv a s ha).symm :=
            (Measure.map_map (piInsertEquiv a s ha).symm.measurable
              (piInsertEquiv a s ha).measurable).symm
        _ = ((μ : Measure E).prod (Measure.pi fun _ : ↥s => (μ : Measure E))).map
              (piInsertEquiv a s ha).symm := by rw [hmp.map_eq]
    rw [hmap]
    have hprod : Measurable (fun μ : ProbabilityMeasure E =>
        (μ : Measure E).prod (Measure.pi fun _ : ↥s => (μ : Measure E))) := by
      let g : ProbabilityMeasure E → ProbabilityMeasure E × ProbabilityMeasure (↥s → E) :=
        fun μ => (μ, ⟨Measure.pi fun _ : ↥s => (μ : Measure E), inferInstance⟩)
      have hg : Measurable g := measurable_id.prodMk (ih.subtype_mk)
      exact ProbabilityMeasure.measurable_fun_prod.comp hg
    exact (Measure.measurable_map _ (piInsertEquiv a s ha).symm.measurable).comp hprod

/-- Source: ruggiero_walker2009_fertility, sec. 1, p. 708. -/
theorem measurable_cylEvalSet (S : Finset ℕ) {φ : (S → E) → ℝ} (hφm : Measurable φ)
    {C : ℝ} (hφb : ∀ x, |φ x| ≤ C) :
    Measurable (cylEvalSet S φ) := by
  have hpi := measurable_pi_probMeasure (E := E) S
  have hpos : Measurable (fun μ : ProbabilityMeasure E =>
      (∫⁻ x, ENNReal.ofReal (φ x) ∂(Measure.pi fun _ : S => (μ : Measure E))).toReal) :=
    ((Measure.measurable_lintegral hφm.ennreal_ofReal).comp hpi).ennreal_toReal
  have hneg : Measurable (fun μ : ProbabilityMeasure E =>
      (∫⁻ x, ENNReal.ofReal (-φ x) ∂(Measure.pi fun _ : S => (μ : Measure E))).toReal) :=
    ((Measure.measurable_lintegral hφm.neg.ennreal_ofReal).comp hpi).ennreal_toReal
  have heq : cylEvalSet S φ = fun μ : ProbabilityMeasure E =>
      (∫⁻ x, ENNReal.ofReal (φ x) ∂(Measure.pi fun _ : S => (μ : Measure E))).toReal -
      (∫⁻ x, ENNReal.ofReal (-φ x) ∂(Measure.pi fun _ : S => (μ : Measure E))).toReal := by
    funext μ
    have hInt : Integrable φ (Measure.pi fun _ : S => (μ : Measure E)) :=
      (integrable_const C).mono' hφm.aestronglyMeasurable
        (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hφb x)
    exact integral_eq_lintegral_pos_part_sub_lintegral_neg_part hInt
  rw [heq]
  exact hpos.sub hneg

/-- Source: ruggiero_walker2009_fertility, sec. 1, p. 708. -/
theorem cylEvalSet_convexCombProb (p : ℝ) (y₀ : E) (μ : ProbabilityMeasure E)
    (S : Finset ℕ) :
    ∀ {φ : (S → E) → ℝ}, Measurable φ → ∀ {C : ℝ}, (∀ x, |φ x| ≤ C) →
      cylEvalSet S φ (convexCombProb p ⟨Measure.dirac y₀, inferInstance⟩ μ) =
        ∑ A ∈ S.powerset, (clampUnit p) ^ A.card * (1 - clampUnit p) ^ (S \ A).card *
          cylEvalSet (S \ A) (fun z => φ (mergeSub S A y₀ z)) μ := by
  let q := clampUnit p
  have hq0 : 0 ≤ q := (clampUnit_mem p).1
  have hq1 : 0 ≤ 1 - q := sub_nonneg.mpr (clampUnit_mem p).2
  induction S using Finset.induction_on with
  | empty =>
    intro φ hφm C hφb
    simp only [Finset.powerset_empty, Finset.sum_singleton, Finset.card_empty, pow_zero,
      Finset.empty_sdiff, one_mul, cylEvalSet]
    have : IsEmpty (↥((∅ : Finset ℕ) \ ∅)) :=
      ⟨fun i => Finset.notMem_empty i.1 (Finset.mem_sdiff.mp i.2).1⟩
    have hsm : StronglyMeasurable (fun x : ↥((∅ : Finset ℕ) \ ∅) → E => φ (mergeSub ∅ ∅ y₀ x)) :=
      (hφm.comp ((measurable_mergeSub ∅ ∅).comp
        (measurable_const.prodMk measurable_id))).stronglyMeasurable
    rw [measure_pi_isEmpty, measure_pi_isEmpty, integral_dirac' _ _ hφm.stronglyMeasurable,
      integral_dirac' _ _ hsm]
    exact congrArg φ (funext fun i => False.elim (Finset.notMem_empty i.1 i.2))
  | @insert a s ha ih =>
    intro φ hφm C hφb
    let ν := convexCombProb p ⟨Measure.dirac y₀, inferInstance⟩ μ
    let e := piInsertEquiv (E := E) a s ha
    have hmp := measurePreserving_piInsertEquiv (ν : Measure E) a s ha
    have hφInt : Integrable (fun r : E × (↥s → E) => φ (e.symm r))
        ((ν : Measure E).prod (Measure.pi fun _ : ↥s => (ν : Measure E))) :=
      (integrable_const C).mono' (hφm.comp e.symm.measurable).aestronglyMeasurable
        (Eventually.of_forall fun r => by rw [Real.norm_eq_abs]; exact hφb (e.symm r))
    have hsplit : cylEvalSet (insert a s) φ ν =
        ∫ x_a, (∫ z, φ (e.symm (x_a, z)) ∂(Measure.pi fun _ : ↥s => (ν : Measure E)))
          ∂(ν : Measure E) := by
      unfold cylEvalSet
      have h1 : (∫ x, φ x ∂(Measure.pi fun _ : ↥(insert a s) => (ν : Measure E))) =
          ∫ r, φ (e.symm r) ∂((ν : Measure E).prod (Measure.pi fun _ : ↥s => (ν : Measure E))) := by
        rw [← hmp.integral_comp' (g := fun r => φ (e.symm r))]
        congr 1; funext x; exact congrArg φ (e.symm_apply_apply x).symm
      rw [h1, integral_prod _ hφInt]
    have hF (x_a : E) :
        (∫ z, φ (e.symm (x_a, z)) ∂(Measure.pi fun _ : ↥s => (ν : Measure E))) =
          ∑ B ∈ s.powerset, q ^ B.card * (1 - q) ^ (s \ B).card *
            cylEvalSet (s \ B) (fun z => φ (e.symm (x_a, mergeSub s B y₀ z))) μ := by
      exact ih (hφm.comp (e.symm.measurable.comp (measurable_const.prodMk measurable_id)))
        fun z => hφb (e.symm (x_a, z))
    let G : E → ℝ := fun x_a =>
      ∫ z, φ (e.symm (x_a, z)) ∂(Measure.pi fun _ : ↥s => (ν : Measure E))
    have hGm : Measurable G :=
      (StronglyMeasurable.integral_prod_right (f := fun x_a z => φ (e.symm (x_a, z)))
        (hφm.comp e.symm.measurable).stronglyMeasurable).measurable
    have hGb (x_a : E) : |G x_a| ≤ C := by
      have hIntz : Integrable (fun z => φ (e.symm (x_a, z)))
          (Measure.pi fun _ : ↥s => (ν : Measure E)) :=
        (integrable_const C).mono'
          (hφm.comp (e.symm.measurable.comp
            (measurable_const.prodMk measurable_id))).aestronglyMeasurable
          (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hφb _)
      calc |G x_a| ≤ ∫ z, |φ (e.symm (x_a, z))| ∂(Measure.pi fun _ : ↥s => (ν : Measure E)) :=
            abs_integral_le_integral_abs
        _ ≤ ∫ _, C ∂(Measure.pi fun _ : ↥s => (ν : Measure E)) :=
            integral_mono hIntz.abs (integrable_const C) fun z => hφb _
        _ = C := by simp
    have hIntG (ρ : Measure E) [IsFiniteMeasure ρ] : Integrable G ρ :=
      (integrable_const C).mono' hGm.aestronglyMeasurable
        (Eventually.of_forall fun x_a => by rw [Real.norm_eq_abs]; exact hGb x_a)
    have hconv : (∫ x_a, G x_a ∂(ν : Measure E)) =
        q * G y₀ + (1 - q) * ∫ x_a, G x_a ∂(μ : Measure E) := by
      let : IsFiniteMeasure (ENNReal.ofReal q • Measure.dirac y₀) := ⟨by simp⟩
      let : IsFiniteMeasure (ENNReal.ofReal (1 - q) • (μ : Measure E)) := ⟨by simp⟩
      change ∫ x_a, G x_a ∂(ENNReal.ofReal q • Measure.dirac y₀ +
        ENNReal.ofReal (1 - q) • (μ : Measure E)) = _
      rw [integral_add_measure (hIntG _) (hIntG _), integral_smul_measure, integral_smul_measure,
        ENNReal.toReal_ofReal hq0, ENNReal.toReal_ofReal hq1, smul_eq_mul, smul_eq_mul,
        integral_dirac' _ _ hGm.stronglyMeasurable]
    rw [hsplit, hconv]
    dsimp only [G]
    simp_rw [hF]
    rw [integral_finsetSum _ fun B _ => ?_]
    · rw [Finset.sum_powerset_insert ha]
      have hleft :
          q * (∑ B ∈ s.powerset, q ^ B.card * (1 - q) ^ (s \ B).card *
              cylEvalSet (s \ B) (fun z => φ (e.symm (y₀, mergeSub s B y₀ z))) μ) =
            ∑ B ∈ s.powerset,
              q ^ (insert a B).card * (1 - q) ^ ((insert a s) \ (insert a B)).card *
              cylEvalSet ((insert a s) \ (insert a B))
                (fun z => φ (mergeSub (insert a s) (insert a B) y₀ z)) μ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun B hB => ?_
        have hBs : B ⊆ s := Finset.mem_powerset.mp hB
        have haB : a ∉ B := fun h => ha (hBs h)
        have hsd : (insert a s) \ (insert a B) = s \ B := by
          ext i
          simp only [Finset.mem_sdiff, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | his, hni⟩
            · exact absurd (Or.inl rfl) hni
            · exact ⟨his, fun h => hni (Or.inr h)⟩
          · rintro ⟨his, hni⟩
            refine ⟨Or.inr his, ?_⟩
            rintro (rfl | h)
            · exact ha his
            · exact hni h
        have hcyl_sd :
            cylEvalSet (s \ B) (fun z => φ (e.symm (y₀, mergeSub s B y₀ z))) μ =
              cylEvalSet ((insert a s) \ (insert a B))
                (fun z => φ (mergeSub (insert a s) (insert a B) y₀ z)) μ := by
          let eSd : ↥(s \ B) ≃ ↥((insert a s) \ (insert a B)) :=
            Equiv.subtypeEquivRight fun i => by rw [hsd]
          have hmpSd := MeasureTheory.measurePreserving_piCongrLeft
            (fun _ => (μ : Measure E)) eSd
          unfold cylEvalSet
          rw [← hmpSd.integral_comp']
          refine integral_congr_ae (Eventually.of_forall fun z => ?_)
          dsimp only
          congr 1
          funext ⟨i, hi⟩
          by_cases hia : i = a
          · subst hia; simp [e, piInsertEquiv, mergeSub]
          · have his : i ∈ s := (Finset.mem_insert.mp hi).resolve_left hia
            by_cases hiB : i ∈ B
            · simp [e, piInsertEquiv, mergeSub, hia, hiB]
            · have hni : i ∉ insert a B := by simp [hia, hiB]
              have hl1 : e.symm (y₀, mergeSub s B y₀ z) ⟨i, hi⟩ =
                  z ⟨i, Finset.mem_sdiff.mpr ⟨his, hiB⟩⟩ := by
                change (if h : i = a then y₀ else mergeSub s B y₀ z ⟨i, _⟩) = _
                simp [hia, mergeSub, hiB]
              have hr1 : mergeSub (insert a s) (insert a B) y₀
                  ((MeasurableEquiv.piCongrLeft (fun _ => E) eSd) z) ⟨i, hi⟩ =
                  z ⟨i, Finset.mem_sdiff.mpr ⟨his, hiB⟩⟩ := by
                change (if h : i ∈ insert a B then y₀
                  else (MeasurableEquiv.piCongrLeft (fun _ => E) eSd) z ⟨i, _⟩) = _
                simp only [hni, ↓reduceDIte, MeasurableEquiv.coe_piCongrLeft,
                  Equiv.piCongrLeft_apply_eq_cast, cast_eq]
                congr 1
              exact hl1.trans hr1.symm
        have hcard_sd : ((insert a s) \ (insert a B)).card = (s \ B).card :=
          congrArg Finset.card hsd
        rw [Finset.card_insert_of_notMem haB, pow_succ', hcard_sd, hcyl_sd]
        ring
      have hright :
          (1 - q) * (∑ B ∈ s.powerset, ∫ x_a,
              q ^ B.card * (1 - q) ^ (s \ B).card *
                cylEvalSet (s \ B) (fun z => φ (e.symm (x_a, mergeSub s B y₀ z))) μ
              ∂(μ : Measure E)) =
            ∑ B ∈ s.powerset, q ^ B.card * (1 - q) ^ ((insert a s) \ B).card *
              cylEvalSet ((insert a s) \ B) (fun z => φ (mergeSub (insert a s) B y₀ z)) μ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun B hB => ?_
        have hBs : B ⊆ s := Finset.mem_powerset.mp hB
        have haB : a ∉ B := fun h => ha (hBs h)
        have ha_sB : a ∉ s \ B := fun h => ha (Finset.mem_sdiff.mp h).1
        have hsd : (insert a s) \ B = insert a (s \ B) := Finset.insert_sdiff_of_notMem s haB
        have hcard_sd : ((insert a s) \ B).card = (s \ B).card + 1 := by
          rw [hsd, Finset.card_insert_of_notMem ha_sB]
        have hcomb : (∫ x_a, cylEvalSet (s \ B) (fun z => φ (e.symm (x_a, mergeSub s B y₀ z))) μ
              ∂(μ : Measure E)) =
            cylEvalSet (insert a (s \ B)) (fun z => φ (mergeSub (insert a s) B y₀ (fun i =>
              z ⟨i.1, hsd ▸ i.2⟩))) μ := by
          have hmp' := measurePreserving_piInsertEquiv (μ : Measure E) a (s \ B) ha_sB
          have hInt' : Integrable (fun r : E × (↥(s \ B) → E) =>
                φ (e.symm (r.1, mergeSub s B y₀ r.2)))
              ((μ : Measure E).prod (Measure.pi fun _ : ↥(s \ B) => (μ : Measure E))) :=
            (integrable_const C).mono'
              (hφm.comp (e.symm.measurable.comp
                (measurable_fst.prodMk ((measurable_mergeSub s B).comp
                  (measurable_const.prodMk measurable_snd))))).aestronglyMeasurable
              (Eventually.of_forall fun r => by rw [Real.norm_eq_abs]; exact hφb _)
          unfold cylEvalSet
          rw [← integral_prod _ hInt', ← hmp'.integral_comp']
          congr 1
          funext z
          congr 1
          funext ⟨i, hi⟩
          by_cases hia : i = a
          · subst hia
            simp [e, piInsertEquiv, mergeSub, haB]
          · have his : i ∈ s := (Finset.mem_insert.mp hi).resolve_left hia
            by_cases hiB : i ∈ B
            · simp [e, piInsertEquiv, mergeSub, hia, hiB]
            · simp [e, piInsertEquiv, mergeSub, hia, hiB]
        have hcyl_eq :
            cylEvalSet ((insert a s) \ B) (fun z => φ (mergeSub (insert a s) B y₀ z)) μ =
              cylEvalSet (insert a (s \ B)) (fun z => φ (mergeSub (insert a s) B y₀ (fun i =>
                z ⟨i.1, hsd ▸ i.2⟩))) μ := by
          let eSd : ↥((insert a s) \ B) ≃ ↥(insert a (s \ B)) :=
            Equiv.subtypeEquivRight fun i => by rw [hsd]
          have hmpSd := MeasureTheory.measurePreserving_piCongrLeft
            (fun _ => (μ : Measure E)) eSd
          unfold cylEvalSet
          rw [← hmpSd.integral_comp']
          rfl
        rw [integral_const_mul, hcard_sd, pow_succ', hcomb, ← hcyl_eq]
        ring
      rw [hleft, hright, add_comm]
    · have hmeas_B : Measurable (fun x_a : E =>
          cylEvalSet (s \ B) (fun z => φ (e.symm (x_a, mergeSub s B y₀ z))) μ) := by
        have hjoint : Measurable (fun p : E × (↥(s \ B) → E) =>
            φ (e.symm (p.1, mergeSub s B y₀ p.2))) :=
          hφm.comp (e.symm.measurable.comp
            (measurable_fst.prodMk ((measurable_mergeSub s B).comp
              (measurable_const.prodMk measurable_snd))))
        exact hjoint.stronglyMeasurable.integral_prod_right.measurable
      refine (integrable_const (|q ^ B.card * (1 - q) ^ (s \ B).card| * C)).mono'
        (measurable_const.mul hmeas_B).aestronglyMeasurable
        (Eventually.of_forall fun x_a => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      exact abs_cylEval_le (le_trans (abs_nonneg _) (hφb (fun _ => y₀)))
        (fun z => hφb _) μ

/-- Source: ruggiero_walker2009_fertility, sec. 1, p. 708. -/
noncomputable def sethuramanStep (p : ℝ × E × ProbabilityMeasure E) : ProbabilityMeasure E :=
  convexCombProb p.1 ⟨Measure.dirac p.2.1, inferInstance⟩ p.2.2

/-- Source: ruggiero_walker2009_fertility, sec. 1, p. 708. -/
theorem measurable_sethuramanStep : Measurable (sethuramanStep (E := E)) := by
  apply Measurable.subtype_mk
  apply Measure.measurable_of_measurable_coe
  intro s hs
  change Measurable (fun p : ℝ × E × ProbabilityMeasure E => (sethuramanStep p : Measure E) s)
  have hfun : (fun p : ℝ × E × ProbabilityMeasure E => (sethuramanStep p : Measure E) s) =
      fun p => ENNReal.ofReal (clampUnit p.1) * s.indicator 1 p.2.1 +
        ENNReal.ofReal (1 - clampUnit p.1) * (p.2.2 : Measure E) s := by
    funext p
    change (ENNReal.ofReal (clampUnit p.1) • Measure.dirac p.2.1 +
      ENNReal.ofReal (1 - clampUnit p.1) • (p.2.2 : Measure E)) s = _
    rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul,
      Measure.dirac_apply' _ hs]
  rw [hfun]
  refine ((continuous_clampUnit.measurable.comp measurable_fst).ennreal_ofReal.mul
    ((measurable_const.indicator hs).comp (measurable_fst.comp measurable_snd))).add ?_
  exact ((measurable_const.sub
    (continuous_clampUnit.measurable.comp measurable_fst)).ennreal_ofReal.mul
    ((Measure.measurable_coe hs).comp
      (measurable_subtype_coe.comp (measurable_snd.comp measurable_snd))))

/-- Source: ruggiero_walker2009_fertility, sec. 1, p. 708. -/
theorem dirichletProcessLaw_sethuraman_fixedPoint {θ : ℝ} (hθ : 0 < θ) (ν₀ : ProbabilityMeasure E) :
    dirichletProcessLaw θ ν₀ =
      ((betaMeasure 1 θ).prod ((ν₀ : Measure E).prod (dirichletProcessLaw θ ν₀))).map
        sethuramanStep := by
  let : IsProbabilityMeasure (betaMeasure 1 θ) := isProbabilityMeasureBeta one_pos hθ
  let : IsProbabilityMeasure (stickBetaMeasure θ) := stickBetaMeasure_isProbabilityMeasure hθ
  let : IsProbabilityMeasure (stickAtomMeasure ν₀) := stickAtomMeasure_isProbabilityMeasure ν₀
  let : IsProbabilityMeasure (stickBaseMeasure θ ν₀) := stickBaseMeasure_isProbabilityMeasure hθ ν₀
  let : IsProbabilityMeasure (dirichletProcessLaw θ ν₀) :=
    dirichletProcessLaw_isProbabilityMeasure hθ ν₀
  let m1 := betaMeasure 1 θ
  let m2 := stickBetaMeasure θ
  let m3 := (ν₀ : Measure E)
  let m4 := stickAtomMeasure ν₀
  let split : (ℕ → ℝ) × (ℕ → E) → (ℝ × (ℕ → ℝ)) × (E × (ℕ → E)) :=
    fun ω => ((ω.1 0, fun k => ω.1 (k + 1)), (ω.2 0, fun k => ω.2 (k + 1)))
  have hsplit_mp : MeasurePreserving split (stickBaseMeasure θ ν₀)
      ((m1.prod m2).prod (m3.prod m4)) := by
    refine ⟨?_, ?_⟩
    · exact (((measurable_pi_apply 0).comp measurable_fst).prodMk
        (Measurable.of_eval fun k => (measurable_pi_apply (k + 1)).comp measurable_fst)).prodMk
        (((measurable_pi_apply 0).comp measurable_snd).prodMk
        (Measurable.of_eval fun k => (measurable_pi_apply (k + 1)).comp measurable_snd))
    · change (m2.prod m4).map split = (m1.prod m2).prod (m3.prod m4)
      have h1 : m2.map (fun v : ℕ → ℝ => (v 0, fun k => v (k + 1))) = m1.prod m2 :=
        infinitePi_map_head_tail m1
      have h2 : m4.map (fun y : ℕ → E => (y 0, fun k => y (k + 1))) = m3.prod m4 :=
        infinitePi_map_head_tail m3
      rw [← h1, ← h2]
      exact (Measure.map_prod_map m2 m4
        ((measurable_pi_apply 0).prodMk (Measurable.of_eval fun k => measurable_pi_apply (k + 1)))
        ((measurable_pi_apply 0).prodMk
          (Measurable.of_eval fun k => measurable_pi_apply (k + 1)))).symm
  let rearr : (ℝ × (ℕ → ℝ)) × (E × (ℕ → E)) → ℝ × E × ((ℕ → ℝ) × (ℕ → E)) :=
    fun p => (p.1.1, p.2.1, (p.1.2, p.2.2))
  have hrearr_mp : MeasurePreserving rearr ((m1.prod m2).prod (m3.prod m4))
      (m1.prod (m3.prod (m2.prod m4))) := by
    let mp1 := measurePreserving_prodAssoc m1 m2 (m3.prod m4)
    let mp2 := (MeasurePreserving.id m1).prod (measurePreserving_prodAssoc m2 m3 m4).symm
    let mp3 := (MeasurePreserving.id m1).prod
      ((Measure.measurePreserving_swap (μ := m2) (ν := m3)).prod (MeasurePreserving.id m4))
    let mp4 := (MeasurePreserving.id m1).prod (measurePreserving_prodAssoc m3 m2 m4)
    exact mp4.comp (mp3.comp (mp2.comp mp1))
  let mpAll := hrearr_mp.comp hsplit_mp
  let lift : ℝ × E × ((ℕ → ℝ) × (ℕ → E)) → ℝ × E × ProbabilityMeasure E :=
    fun p => (p.1, p.2.1, stickProbMap ν₀ p.2.2)
  have hlift_mp : MeasurePreserving lift (m1.prod (m3.prod (stickBaseMeasure θ ν₀)))
      (m1.prod (m3.prod (dirichletProcessLaw θ ν₀))) :=
    (MeasurePreserving.id m1).prod ((MeasurePreserving.id m3).prod
      ⟨measurable_stickProbMap ν₀, rfl⟩)
  have hcomp : stickProbMap ν₀ = sethuramanStep ∘ (lift ∘ (rearr ∘ split)) := by
    funext ⟨v, y⟩
    exact stickProbMap_shift_eq ν₀ v y
  calc dirichletProcessLaw θ ν₀
      = (stickBaseMeasure θ ν₀).map (stickProbMap ν₀) := rfl
    _ = (stickBaseMeasure θ ν₀).map (sethuramanStep ∘ (lift ∘ (rearr ∘ split))) := by
        rw [hcomp]
    _ = ((stickBaseMeasure θ ν₀).map (lift ∘ (rearr ∘ split))).map
          sethuramanStep := (Measure.map_map measurable_sethuramanStep
        (hlift_mp.measurable.comp mpAll.measurable)).symm
    _ = (m1.prod (m3.prod (dirichletProcessLaw θ ν₀))).map sethuramanStep := by
        rw [(hlift_mp.comp mpAll).map_eq]

/-- Source: ruggiero_walker2009_fertility, sec. 1, p. 708. -/
def blockLift (S : Finset ℕ) (P : Finpartition S) (y : P.parts → E) (i : S) : E :=
  y ⟨P.part i.1, P.part_mem.mpr i.2⟩

/-- Source: ruggiero_walker2009_fertility, sec. 1, p. 708. -/
theorem measurable_blockLift (S : Finset ℕ) (P : Finpartition S) :
    Measurable (blockLift (E := E) S P) :=
  Measurable.of_eval fun i =>
    measurable_pi_apply (⟨P.part i.1, P.part_mem.mpr i.2⟩ : P.parts)

/-- Source: ruggiero_walker2009_fertility, sec. 1, p. 708. -/
noncomputable def blockEvalSet (ν₀ : ProbabilityMeasure E) (S : Finset ℕ) (P : Finpartition S)
    (φ : (S → E) → ℝ) : ℝ :=
  ∫ y : P.parts → E, φ (blockLift S P y) ∂(Measure.pi fun _ : P.parts => (ν₀ : Measure E))

/-- Source: ruggiero_walker2009_fertility, sec. 1, p. 708. -/
noncomputable def crpWeightSet (θ : ℝ) (S : Finset ℕ) (P : Finpartition S) : ℝ :=
  θ ^ P.parts.card * (∏ B ∈ P.parts, ((B.card - 1).factorial : ℝ)) / rising θ S.card

/-- Source: ruggiero_walker2009_fertility, sec. 1, p. 708. -/
theorem rising_add_nat (θ : ℝ) (a b : ℕ) :
    rising θ (a + b) = rising θ b * ∏ j ∈ Finset.range a, (θ + (b : ℝ) + (j : ℝ)) := by
  induction a with
  | zero => simp [rising]
  | succ a ih =>
    rw [show a + 1 + b = (a + b) + 1 by omega, rising, Finset.prod_range_succ,
      ← rising, ih, Finset.prod_range_succ, mul_assoc]
    congr 1
    push_cast
    ring

/-- Source: ruggiero_walker2009_fertility, sec. 1, p. 708. -/
theorem rising_pos {θ : ℝ} (hθ : 0 < θ) (n : ℕ) : 0 < rising θ n := by
  unfold rising
  exact Finset.prod_pos fun k _ => by positivity

/-- Source: ruggiero_walker2009_fertility, sec. 1, p. 708. -/
theorem blockEvalSet_extend (ν₀ : ProbabilityMeasure E) {S A : Finset ℕ}
    (hAS : A ⊆ S) (hAne : A.Nonempty) (Q : Finpartition (S \ A))
    {φ : (S → E) → ℝ} (hφm : Measurable φ) {C : ℝ} (hφb : ∀ x, |φ x| ≤ C) :
    blockEvalSet ν₀ S
        (Q.extend hAne.ne_empty disjoint_sdiff_self_left (sdiff_union_of_subset hAS)) φ =
      ∫ y₀, blockEvalSet ν₀ (S \ A) Q (fun z => φ (mergeSub S A y₀ z)) ∂(ν₀ : Measure E) := by
  let P := Q.extend hAne.ne_empty disjoint_sdiff_self_left (sdiff_union_of_subset hAS)
  have hAnotQ : A ∉ Q.parts := fun h => by
    have hsub : A ⊆ S \ A := Q.le h
    obtain ⟨x, hx⟩ := hAne
    exact (Finset.mem_sdiff.mp (hsub hx)).2 hx
  have hPparts : P.parts = insert A Q.parts := rfl
  let e : (↥P.parts → E) ≃ᵐ E × (↥Q.parts → E) :=
    { toFun := fun y => (y ⟨A, Finset.mem_insert_self A Q.parts⟩,
        fun B => y ⟨B.1, Finset.mem_insert_of_mem B.2⟩)
      invFun := fun p B => if h : B.1 = A then p.1
        else p.2 ⟨B.1, (Finset.mem_insert.mp B.2).resolve_left h⟩
      left_inv := fun y => by
        funext ⟨B, hB⟩
        by_cases h : B = A
        · subst h; simp
        · simp [h]
      right_inv := fun ⟨y₀, z⟩ => by
        ext
        · simp
        · rename_i B
          have hB : B.1 ≠ A := fun h => by
            have h1 : B.1 ∈ Q.parts := B.2
            rw [h] at h1
            exact hAnotQ h1
          simp [hB]
      measurable_toFun :=
        (measurable_pi_apply _).prodMk (Measurable.of_eval fun B => measurable_pi_apply _)
      measurable_invFun := Measurable.of_eval fun B => by
        change Measurable (fun p : E × (↥Q.parts → E) => if h' : B.1 = A then p.1
          else p.2 ⟨B.1, (Finset.mem_insert.mp B.2).resolve_left h'⟩)
        by_cases h : B.1 = A
        · have hf : (fun p : E × (↥Q.parts → E) => if h' : B.1 = A then p.1
              else p.2 ⟨B.1, (Finset.mem_insert.mp B.2).resolve_left h'⟩) = Prod.fst := by
            funext p; simp [h]
          rw [hf]; exact measurable_fst
        · have hf : (fun p : E × (↥Q.parts → E) => if h' : B.1 = A then p.1
              else p.2 ⟨B.1, (Finset.mem_insert.mp B.2).resolve_left h'⟩) =
              (fun f : ↥Q.parts → E =>
                f ⟨B.1, (Finset.mem_insert.mp B.2).resolve_left h⟩) ∘ Prod.snd := by
            funext p; simp [h]
          rw [hf]; exact (measurable_pi_apply _).comp measurable_snd }
  have hmp : MeasurePreserving e (Measure.pi fun _ : P.parts => (ν₀ : Measure E))
      ((ν₀ : Measure E).prod (Measure.pi fun _ : Q.parts => (ν₀ : Measure E))) := by
    refine ⟨e.measurable, ?_⟩
    have hsym :
        ((ν₀ : Measure E).prod (Measure.pi fun _ : Q.parts => (ν₀ : Measure E))).map e.symm =
          Measure.pi fun _ : P.parts => (ν₀ : Measure E) := by
      symm
      refine Measure.pi_eq fun t ht => ?_
      have hpre : e.symm ⁻¹' Set.univ.pi t =
          t ⟨A, Finset.mem_insert_self A Q.parts⟩ ×ˢ
            Set.univ.pi (fun B : Q.parts => t ⟨B.1, Finset.mem_insert_of_mem B.2⟩) := by
        ext ⟨y₀, z⟩
        simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod, e]
        constructor
        · intro h
          refine ⟨by simpa using h ⟨A, Finset.mem_insert_self A Q.parts⟩, fun B => ?_⟩
          have hBA : B.1 ≠ A := fun h1 => by
            have h2 : B.1 ∈ Q.parts := B.2
            rw [h1] at h2
            exact hAnotQ h2
          simpa [hBA] using h ⟨B.1, Finset.mem_insert_of_mem B.2⟩
        · rintro ⟨hy, hz⟩ ⟨B, hB⟩
          by_cases hBA : B = A
          · subst hBA; simpa using hy
          · simpa [hBA] using hz ⟨B, (Finset.mem_insert.mp hB).resolve_left hBA⟩
      rw [Measure.map_apply e.symm.measurable (MeasurableSet.univ_pi ht), hpre,
        Measure.prod_prod, Measure.pi_pi]
      have hl : (∏ B : P.parts, (ν₀ : Measure E) (t B)) =
          ∏ B ∈ insert A Q.parts,
            if h : B ∈ insert A Q.parts then (ν₀ : Measure E) (t ⟨B, h⟩) else 1 := by
        rw [← Finset.prod_coe_sort (insert A Q.parts)
          (fun B => if h : B ∈ insert A Q.parts then (ν₀ : Measure E) (t ⟨B, h⟩) else 1)]
        exact Finset.prod_congr rfl fun B _ => by simp [show B.1 ∈ insert A Q.parts from B.2]
      have hr : (∏ B : Q.parts, (ν₀ : Measure E) (t ⟨B.1, Finset.mem_insert_of_mem B.2⟩)) =
          ∏ B ∈ Q.parts,
            if h : B ∈ insert A Q.parts then (ν₀ : Measure E) (t ⟨B, h⟩) else 1 := by
        rw [← Finset.prod_coe_sort Q.parts
          (fun B => if h : B ∈ insert A Q.parts then (ν₀ : Measure E) (t ⟨B, h⟩) else 1)]
        exact Finset.prod_congr rfl fun B _ => by simp [Finset.mem_insert_of_mem B.2]
      rw [hl, hr, Finset.prod_insert hAnotQ, dite_eq_left (Finset.mem_insert_self A Q.parts)]
    calc (Measure.pi fun _ : P.parts => (ν₀ : Measure E)).map e
        = (((ν₀ : Measure E).prod (Measure.pi fun _ : Q.parts => (ν₀ : Measure E))).map
            e.symm).map e := by rw [hsym]
      _ = ((ν₀ : Measure E).prod (Measure.pi fun _ : Q.parts => (ν₀ : Measure E))).map
            (e ∘ e.symm) := Measure.map_map e.measurable e.symm.measurable
      _ = (ν₀ : Measure E).prod (Measure.pi fun _ : Q.parts => (ν₀ : Measure E)) := by
          simp [Function.comp_def]
  have hlift : ∀ p : E × (↥Q.parts → E),
      blockLift S P (e.symm p) = mergeSub S A p.1 (blockLift (S \ A) Q p.2) := by
    rintro ⟨y₀, z⟩
    funext ⟨i, hi⟩
    unfold blockLift mergeSub
    by_cases hiA : i ∈ A
    · have hpart : P.part i = A := P.part_eq_of_mem (Finset.mem_insert_self A Q.parts) hiA
      simp [hiA, hpart, e]
    · have hisA : i ∈ S \ A := Finset.mem_sdiff.mpr ⟨hi, hiA⟩
      have hQmem : Q.part i ∈ P.parts := Finset.mem_insert_of_mem (Q.part_mem.mpr hisA)
      have hiQp : i ∈ Q.part i := Q.mem_part_self.mpr hisA
      have hpart : P.part i = Q.part i := P.part_eq_of_mem hQmem hiQp
      have hne : Q.part i ≠ A := fun h => by
        have h1 : Q.part i ∈ Q.parts := Q.part_mem.mpr hisA
        rw [h] at h1
        exact hAnotQ h1
      simp [hiA, hpart, hne, e]
  have hInt : Integrable (fun p : E × (↥Q.parts → E) => φ (blockLift S P (e.symm p)))
      ((ν₀ : Measure E).prod (Measure.pi fun _ : Q.parts => (ν₀ : Measure E))) :=
    (integrable_const C).mono'
      (hφm.comp ((measurable_blockLift S P).comp e.symm.measurable)).aestronglyMeasurable
      (Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; exact hφb _)
  unfold blockEvalSet
  have h1 : (∫ y, φ (blockLift S P y) ∂(Measure.pi fun _ : P.parts => (ν₀ : Measure E))) =
      ∫ p, φ (blockLift S P (e.symm p))
        ∂((ν₀ : Measure E).prod (Measure.pi fun _ : Q.parts => (ν₀ : Measure E))) := by
    rw [← hmp.integral_comp' (g := fun p => φ (blockLift S P (e.symm p)))]
    congr 1; funext y; exact congrArg (fun u => φ (blockLift S P u)) (e.symm_apply_apply y).symm
  rw [h1, integral_prod _ hInt]
  congr 1; funext y₀; congr 1; funext z
  rw [hlift (y₀, z)]

/-- Source: ruggiero_walker2009_fertility, sec. 1, p. 708. -/
theorem sum_finpartition_eq_weighted_block_decomp {θ : ℝ} (hθ : 0 < θ) (ν₀ : ProbabilityMeasure E)
    {S : Finset ℕ} (hS : S.Nonempty) {φ : (S → E) → ℝ} (hφm : Measurable φ)
    {C : ℝ} (hφb : ∀ x, |φ x| ≤ C) :
    (S.card : ℝ) / (θ + (S.card : ℝ)) *
        (∑ P : Finpartition S, crpWeightSet θ S P * blockEvalSet ν₀ S P φ) =
      ∑ A ∈ S.powerset.erase ∅,
        (θ * (A.card.factorial : ℝ) /
          ∏ j ∈ Finset.range (A.card + 1), (θ + ((S \ A).card : ℝ) + (j : ℝ))) *
          ∫ y₀, (∑ Q : Finpartition (S \ A),
            crpWeightSet θ (S \ A) Q *
              blockEvalSet ν₀ (S \ A) Q (fun z => φ (mergeSub S A y₀ z))) ∂(ν₀ : Measure E) := by
  classical
  have hθS : 0 < θ + (S.card : ℝ) := by positivity
  have hcard_part (P : Finpartition S) : (S.card : ℝ) = ∑ B ∈ P.parts, (B.card : ℝ) := by
    have hnat : S.card = ∑ B ∈ P.parts, B.card := by
      conv_lhs => rw [← P.biUnion_parts]
      exact Finset.card_biUnion fun B₁ hB₁ B₂ hB₂ hne => P.disjoint hB₁ hB₂ hne
    exact_mod_cast hnat
  have hstep1 :
      (S.card : ℝ) * (∑ P : Finpartition S, crpWeightSet θ S P * blockEvalSet ν₀ S P φ) =
        ∑ A ∈ S.powerset.erase ∅, ∑ P : Finpartition S,
          if A ∈ P.parts then
            (A.card : ℝ) * (crpWeightSet θ S P * blockEvalSet ν₀ S P φ)
          else 0 := by
    rw [Finset.mul_sum]
    calc (∑ P : Finpartition S, (S.card : ℝ) * (crpWeightSet θ S P * blockEvalSet ν₀ S P φ))
        = ∑ P : Finpartition S, ∑ A ∈ P.parts,
            (A.card : ℝ) * (crpWeightSet θ S P * blockEvalSet ν₀ S P φ) := by
          refine Finset.sum_congr rfl fun P _ => ?_
          rw [hcard_part P, Finset.sum_mul]
      _ = ∑ P : Finpartition S, ∑ A ∈ S.powerset.erase ∅,
            if A ∈ P.parts then (A.card : ℝ) * (crpWeightSet θ S P * blockEvalSet ν₀ S P φ)
            else 0 := by
          refine Finset.sum_congr rfl fun P _ => ?_
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext A
          simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_powerset]
          exact ⟨fun hA => ⟨⟨P.ne_empty hA, P.le hA⟩, hA⟩, fun h => h.2⟩
      _ = ∑ A ∈ S.powerset.erase ∅, ∑ P : Finpartition S,
            if A ∈ P.parts then (A.card : ℝ) * (crpWeightSet θ S P * blockEvalSet ν₀ S P φ)
            else 0 := Finset.sum_comm
  have hterm (A : Finset ℕ) (hA : A ∈ S.powerset.erase ∅) :
      (∑ P : Finpartition S,
          if A ∈ P.parts then (A.card : ℝ) * (crpWeightSet θ S P * blockEvalSet ν₀ S P φ) else 0) =
        (θ + (S.card : ℝ)) *
          ((θ * (A.card.factorial : ℝ) /
            ∏ j ∈ Finset.range (A.card + 1), (θ + ((S \ A).card : ℝ) + (j : ℝ))) *
          ∫ y₀, (∑ Q : Finpartition (S \ A),
            crpWeightSet θ (S \ A) Q *
              blockEvalSet ν₀ (S \ A) Q (fun z => φ (mergeSub S A y₀ z))) ∂(ν₀ : Measure E)) := by
    have hAne_ne : A ≠ ∅ := (Finset.mem_erase.mp hA).1
    have hAne : A.Nonempty := Finset.nonempty_iff_ne_empty.mpr hAne_ne
    have hAS : A ⊆ S := Finset.mem_powerset.mp (Finset.mem_erase.mp hA).2
    let extQ : Finpartition (S \ A) → Finpartition S :=
      fun Q => Q.extend hAne_ne disjoint_sdiff_self_left (sdiff_union_of_subset hAS)
    have hext_mem (Q : Finpartition (S \ A)) : A ∈ (extQ Q).parts :=
      Finset.mem_insert_self A Q.parts
    have hext_inj : Function.Injective extQ := by
      intro Q₁ Q₂ heq
      apply Finpartition.ext
      have hparts : insert A Q₁.parts = insert A Q₂.parts := congrArg Finpartition.parts heq
      have hnot1 : A ∉ Q₁.parts := fun h => by
        obtain ⟨x, hx⟩ := hAne
        exact (Finset.mem_sdiff.mp (Q₁.le h hx)).2 hx
      have hnot2 : A ∉ Q₂.parts := fun h => by
        obtain ⟨x, hx⟩ := hAne
        exact (Finset.mem_sdiff.mp (Q₂.le h hx)).2 hx
      have her := congrArg (fun t => t.erase A) hparts
      simpa [Finset.erase_insert hnot1, Finset.erase_insert hnot2] using her
    have hext_surj : ∀ P : Finpartition S, A ∈ P.parts →
        ∃ Q : Finpartition (S \ A), extQ Q = P := by
      intro P hAP
      refine ⟨P.avoid A, ?_⟩
      apply Finpartition.ext
      ext B
      simp only [extQ, Finpartition.extend, Finset.mem_insert, Finpartition.mem_avoid]
      constructor
      · rintro (rfl | ⟨D, hDP, hnotle, rfl⟩)
        · exact hAP
        · have hdisj : Disjoint D A := P.disjoint hDP hAP (fun h => hnotle (h ▸ le_rfl))
          rw [Finset.sdiff_eq_self_of_disjoint hdisj]
          exact hDP
      · intro hBP
        by_cases hBA : B = A
        · exact Or.inl hBA
        · right
          have hdisj : Disjoint B A := P.disjoint hBP hAP hBA
          have hnotle : ¬ B ≤ A := fun hle => by
            obtain ⟨x, hx⟩ := P.nonempty_of_mem_parts hBP
            exact Finset.disjoint_left.mp hdisj hx (hle hx)
          exact ⟨B, hBP, hnotle, Finset.sdiff_eq_self_of_disjoint hdisj⟩
    rw [← Finset.sum_filter]
    have hbij : (∑ P ∈ Finset.univ.filter (fun P : Finpartition S => A ∈ P.parts),
          (A.card : ℝ) * (crpWeightSet θ S P * blockEvalSet ν₀ S P φ)) =
        ∑ Q : Finpartition (S \ A),
          (A.card : ℝ) * (crpWeightSet θ S (extQ Q) * blockEvalSet ν₀ S (extQ Q) φ) := by
      symm
      refine Finset.sum_nbij extQ
        (fun Q _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hext_mem Q⟩)
        (fun _ _ _ _ h => hext_inj h)
        (fun P hP => by
          obtain ⟨Q, rfl⟩ := hext_surj P (Finset.mem_filter.mp hP).2
          exact ⟨Q, Finset.mem_univ Q, rfl⟩)
        (fun _ _ => rfl)
    rw [hbij]
    have hInt_Q (Q : Finpartition (S \ A)) :
        Integrable (fun y₀ => crpWeightSet θ (S \ A) Q *
          blockEvalSet ν₀ (S \ A) Q (fun z => φ (mergeSub S A y₀ z))) (ν₀ : Measure E) := by
      have hm : Measurable (fun y₀ =>
          blockEvalSet ν₀ (S \ A) Q (fun z => φ (mergeSub S A y₀ z))) := by
        have hjoint : Measurable (fun p : E × (↥Q.parts → E) =>
            φ (mergeSub S A p.1 (blockLift (S \ A) Q p.2))) :=
          hφm.comp ((measurable_mergeSub S A).comp
            (measurable_fst.prodMk ((measurable_blockLift (S \ A) Q).comp measurable_snd)))
        exact (StronglyMeasurable.integral_prod_right
          (f := fun y₀ y => φ (mergeSub S A y₀ (blockLift (S \ A) Q y)))
          hjoint.stronglyMeasurable).measurable
      refine (integrable_const (|crpWeightSet θ (S \ A) Q| * C)).mono'
        (measurable_const.mul hm).aestronglyMeasurable (Eventually.of_forall fun y₀ => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have hC0 : 0 ≤ C := by
        obtain ⟨x₀⟩ : Nonempty E := by
          by_contra h
          rw [not_nonempty_iff] at h
          have : (ν₀ : Measure E) Set.univ = 0 := by
            rw [Set.univ_eq_empty_iff.mpr h, measure_empty]
          exact one_ne_zero (measure_univ.symm.trans this)
        exact (abs_nonneg _).trans (hφb (fun _ => x₀))
      unfold blockEvalSet
      have hIntz : Integrable (fun y : Q.parts → E => φ (mergeSub S A y₀ (blockLift (S \ A) Q y)))
          (Measure.pi fun _ : Q.parts => (ν₀ : Measure E)) :=
        (integrable_const C).mono'
          (hφm.comp ((measurable_mergeSub S A).comp
            (measurable_const.prodMk (measurable_blockLift (S \ A) Q)))).aestronglyMeasurable
          (Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hφb _)
      calc |∫ y, φ (mergeSub S A y₀ (blockLift (S \ A) Q y))
              ∂(Measure.pi fun _ : Q.parts => (ν₀ : Measure E))|
          ≤ ∫ y, |φ (mergeSub S A y₀ (blockLift (S \ A) Q y))|
              ∂(Measure.pi fun _ : Q.parts => (ν₀ : Measure E)) := abs_integral_le_integral_abs
        _ ≤ ∫ _, C ∂(Measure.pi fun _ : Q.parts => (ν₀ : Measure E)) :=
            integral_mono hIntz.abs (integrable_const C) fun y => hφb _
        _ = C := by simp
    rw [integral_finsetSum _ fun Q _ => hInt_Q Q, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun Q _ => ?_
    rw [integral_const_mul]
    have hblk : blockEvalSet ν₀ S (extQ Q) φ =
        ∫ y₀, blockEvalSet ν₀ (S \ A) Q (fun z => φ (mergeSub S A y₀ z)) ∂(ν₀ : Measure E) :=
      blockEvalSet_extend ν₀ hAS hAne Q hφm hφb
    rw [hblk]
    have hnotQ : A ∉ Q.parts := fun h => by
      obtain ⟨x, hx⟩ := hAne
      exact (Finset.mem_sdiff.mp (Q.le h hx)).2 hx
    have hcard_eq : A.card + (S \ A).card = S.card := by
      rw [add_comm, Finset.card_sdiff_add_card_eq_card hAS]
    have hfac : (A.card : ℝ) * ((A.card - 1).factorial : ℝ) = (A.card.factorial : ℝ) := by
      have hpos : 0 < A.card := hAne.card_pos
      cases hc : A.card with
      | zero => omega
      | succ k =>
        simp only [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hprod_split :
        (∏ j ∈ Finset.range (A.card + 1), (θ + ((S \ A).card : ℝ) + (j : ℝ))) =
          (∏ j ∈ Finset.range A.card, (θ + ((S \ A).card : ℝ) + (j : ℝ))) * (θ + (S.card : ℝ)) := by
      rw [Finset.prod_range_succ]
      congr 1
      have : (A.card : ℝ) + ((S \ A).card : ℝ) = (S.card : ℝ) := by
        exact_mod_cast hcard_eq
      linarith
    have hrising_eq : rising θ S.card =
        rising θ (S \ A).card * ∏ j ∈ Finset.range A.card, (θ + ((S \ A).card : ℝ) + (j : ℝ)) := by
      rw [← hcard_eq, rising_add_nat]
    have hwt : (A.card : ℝ) * crpWeightSet θ S (extQ Q) =
        (θ + (S.card : ℝ)) *
          ((θ * (A.card.factorial : ℝ) /
            ∏ j ∈ Finset.range (A.card + 1), (θ + ((S \ A).card : ℝ) + (j : ℝ))) *
            crpWeightSet θ (S \ A) Q) := by
      unfold crpWeightSet
      have hparts_eq : (extQ Q).parts = insert A Q.parts := rfl
      rw [hparts_eq, Finset.card_insert_of_notMem hnotQ, pow_succ',
        Finset.prod_insert hnotQ, hprod_split, hrising_eq]
      have hden3 : θ + (S.card : ℝ) ≠ 0 := hθS.ne'
      calc (A.card : ℝ) * (θ * θ ^ Q.parts.card *
              (((A.card - 1).factorial : ℝ) *
                ∏ B ∈ Q.parts, ((B.card - 1).factorial : ℝ)) /
              (rising θ (S \ A).card *
                ∏ j ∈ Finset.range A.card, (θ + ((S \ A).card : ℝ) + (j : ℝ))))
          = (θ * ((A.card : ℝ) * ((A.card - 1).factorial : ℝ)) *
              (θ ^ Q.parts.card * ∏ B ∈ Q.parts, ((B.card - 1).factorial : ℝ))) /
              (rising θ (S \ A).card *
                ∏ j ∈ Finset.range A.card, (θ + ((S \ A).card : ℝ) + (j : ℝ))) := by ring
        _ = (θ * (A.card.factorial : ℝ) *
              (θ ^ Q.parts.card * ∏ B ∈ Q.parts, ((B.card - 1).factorial : ℝ))) /
              (rising θ (S \ A).card *
                ∏ j ∈ Finset.range A.card, (θ + ((S \ A).card : ℝ) + (j : ℝ))) := by rw [hfac]
        _ = (θ + (S.card : ℝ)) *
              ((θ * (A.card.factorial : ℝ) /
                ((∏ j ∈ Finset.range A.card, (θ + ((S \ A).card : ℝ) + (j : ℝ))) *
                  (θ + (S.card : ℝ)))) *
              ((θ ^ Q.parts.card * ∏ B ∈ Q.parts, ((B.card - 1).factorial : ℝ)) /
                rising θ (S \ A).card)) := by
            rw [div_mul_div_comm, ← mul_div_assoc]
            have hden : (∏ j ∈ Finset.range A.card, (θ + ((S \ A).card : ℝ) + (j : ℝ))) *
                  (θ + (S.card : ℝ)) * rising θ (S \ A).card =
                (θ + (S.card : ℝ)) *
                  (rising θ (S \ A).card *
                    ∏ j ∈ Finset.range A.card, (θ + ((S \ A).card : ℝ) + (j : ℝ))) := by ring
            rw [hden, mul_div_mul_left _ _ hden3]
    rw [← mul_assoc, hwt]
    ring
  rw [div_mul_eq_mul_div, hstep1, Finset.sum_congr rfl hterm, ← Finset.mul_sum,
    mul_div_cancel_left₀ _ hθS.ne']

/-- Source: ruggiero_walker2009_fertility, sec. 1, p. 708, eq. (1.1). -/
theorem integral_cylEvalSet_dirichletProcessLaw {θ : ℝ} (hθ : 0 < θ) (ν₀ : ProbabilityMeasure E)
    (S : Finset ℕ) :
    ∀ {φ : (S → E) → ℝ}, Measurable φ → ∀ {C : ℝ}, (∀ x, |φ x| ≤ C) →
      (∫ μ, cylEvalSet S φ μ ∂dirichletProcessLaw θ ν₀) =
        ∑ P : Finpartition S, crpWeightSet θ S P * blockEvalSet ν₀ S P φ := by
  let : IsProbabilityMeasure (betaMeasure 1 θ) := isProbabilityMeasureBeta one_pos hθ
  let : IsProbabilityMeasure (dirichletProcessLaw θ ν₀) :=
    dirichletProcessLaw_isProbabilityMeasure hθ ν₀
  have hstrong : ∀ n : ℕ, ∀ S : Finset ℕ, S.card = n →
      ∀ {φ : (S → E) → ℝ}, Measurable φ → ∀ {C : ℝ}, (∀ x, |φ x| ≤ C) →
        (∫ μ, cylEvalSet S φ μ ∂dirichletProcessLaw θ ν₀) =
          ∑ P : Finpartition S, crpWeightSet θ S P * blockEvalSet ν₀ S P φ := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro S hScard φ hφm C hφb
      rcases S.eq_empty_or_nonempty with rfl | hSne
      · have hconst (μ : ProbabilityMeasure E) :
            cylEvalSet ∅ φ μ = φ isEmptyElim := by
          unfold cylEvalSet
          rw [measure_pi_isEmpty, integral_dirac' _ _ hφm.stronglyMeasurable]
        simp_rw [hconst]
        rw [integral_const]
        simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
        have hpart_empty : (Finset.univ : Finset (Finpartition (∅ : Finset ℕ))) =
            {Finpartition.empty _} := by
          ext P
          simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
          apply Finpartition.ext
          exact Finpartition.parts_eq_empty_iff.mpr rfl
        rw [hpart_empty, Finset.sum_singleton]
        have hwt : crpWeightSet θ ∅ (Finpartition.empty _) = 1 := by
          simp [crpWeightSet, rising]
        rw [hwt, one_mul]
        unfold blockEvalSet
        have : IsEmpty (Finpartition.empty (Finset ℕ)).parts :=
          ⟨fun B => Finset.notMem_empty B.1 B.2⟩
        have hsmB : StronglyMeasurable
            (fun y : (Finpartition.empty (Finset ℕ)).parts → E =>
              φ (blockLift ∅ (Finpartition.empty _) y)) :=
          (hφm.comp (measurable_blockLift ∅ (Finpartition.empty _))).stronglyMeasurable
        rw [measure_pi_isEmpty, integral_dirac' _ _ hsmB]
        exact congrArg φ (funext fun i => False.elim (Finset.notMem_empty i.1 i.2))
      · have hC0 : 0 ≤ C := by
          obtain ⟨x₀⟩ : Nonempty E := by
            by_contra h
            rw [not_nonempty_iff] at h
            have : (ν₀ : Measure E) Set.univ = 0 := by
              rw [Set.univ_eq_empty_iff.mpr h, measure_empty]
            exact one_ne_zero (measure_univ.symm.trans this)
          exact (abs_nonneg _).trans (hφb (fun _ => x₀))
        have hjoint_m (A : Finset ℕ) : Measurable (fun p : E × ProbabilityMeasure E =>
            cylEvalSet (S \ A) (fun z => φ (mergeSub S A p.1 z)) p.2) := by
          have hpi_m := measurable_pi_probMeasure (E := E) (S \ A)
          let K : E × ProbabilityMeasure E → Measure (E × (↥(S \ A) → E)) :=
            fun p => (Measure.dirac p.1).prod (Measure.pi fun _ : ↥(S \ A) => (p.2 : Measure E))
          have hKm : Measurable K := by
            let g : E × ProbabilityMeasure E →
                ProbabilityMeasure E × ProbabilityMeasure (↥(S \ A) → E) :=
              fun p => (⟨Measure.dirac p.1, inferInstance⟩,
                ⟨Measure.pi fun _ : ↥(S \ A) => (p.2 : Measure E), inferInstance⟩)
            have hdirac_m : Measurable (fun y₀ : E =>
                (⟨Measure.dirac y₀, inferInstance⟩ : ProbabilityMeasure E)) :=
              (Measure.measurable_dirac).subtype_mk
            have hg : Measurable g := (hdirac_m.comp measurable_fst).prodMk
              ((hpi_m.comp measurable_snd).subtype_mk)
            exact ProbabilityMeasure.measurable_fun_prod.comp hg
          let F : E × (↥(S \ A) → E) → ℝ := fun q => φ (mergeSub S A q.1 q.2)
          have hFm : Measurable F := hφm.comp (measurable_mergeSub S A)
          have hpos : Measurable (fun p : E × ProbabilityMeasure E =>
              (∫⁻ q, ENNReal.ofReal (F q) ∂K p).toReal) :=
            ((Measure.measurable_lintegral hFm.ennreal_ofReal).comp hKm).ennreal_toReal
          have hneg : Measurable (fun p : E × ProbabilityMeasure E =>
              (∫⁻ q, ENNReal.ofReal (-F q) ∂K p).toReal) :=
            ((Measure.measurable_lintegral hFm.neg.ennreal_ofReal).comp hKm).ennreal_toReal
          have hEq : (fun p : E × ProbabilityMeasure E =>
              cylEvalSet (S \ A) (fun z => φ (mergeSub S A p.1 z)) p.2) =
              fun p => (∫⁻ q, ENNReal.ofReal (F q) ∂K p).toReal -
                (∫⁻ q, ENNReal.ofReal (-F q) ∂K p).toReal := by
            funext ⟨y₀, μ⟩
            have hIntK : Integrable F (K (y₀, μ)) :=
              (integrable_const C).mono' hFm.aestronglyMeasurable
                (Eventually.of_forall fun q => by rw [Real.norm_eq_abs]; exact hφb _)
            rw [← integral_eq_lintegral_pos_part_sub_lintegral_neg_part hIntK,
              integral_prod _ hIntK, integral_dirac' _ _
                (StronglyMeasurable.integral_prod_right
                  (f := fun y₀ z => φ (mergeSub S A y₀ z)) hFm.stronglyMeasurable)]
            rfl
          rw [hEq]
          exact hpos.sub hneg
        have hM_eq : (∫ μ, cylEvalSet S φ μ ∂dirichletProcessLaw θ ν₀) =
            ∑ A ∈ S.powerset,
              (∫ v, (clampUnit v) ^ A.card * (1 - clampUnit v) ^ (S \ A).card
                ∂betaMeasure 1 θ) *
              ∫ y₀, (∫ μ, cylEvalSet (S \ A) (fun z => φ (mergeSub S A y₀ z)) μ
                ∂dirichletProcessLaw θ ν₀) ∂(ν₀ : Measure E) := by
          have hfp := dirichletProcessLaw_sethuraman_fixedPoint hθ ν₀
          have hcyl_m : Measurable (cylEvalSet S φ) := measurable_cylEvalSet S hφm hφb
          conv_lhs => rw [hfp]
          rw [integral_map measurable_sethuramanStep.aemeasurable hcyl_m.aestronglyMeasurable]
          have hexp : (fun p : ℝ × E × ProbabilityMeasure E =>
              cylEvalSet S φ (sethuramanStep p)) =
              fun p => ∑ A ∈ S.powerset,
                (clampUnit p.1) ^ A.card * (1 - clampUnit p.1) ^ (S \ A).card *
                  cylEvalSet (S \ A) (fun z => φ (mergeSub S A p.2.1 z)) p.2.2 := by
            funext ⟨v, y₀, μ⟩
            exact cylEvalSet_convexCombProb v y₀ μ S hφm hφb
          rw [hexp]
          have hterm_int (A : Finset ℕ) :
              Integrable (fun p : ℝ × E × ProbabilityMeasure E =>
                (clampUnit p.1) ^ A.card * (1 - clampUnit p.1) ^ (S \ A).card *
                  cylEvalSet (S \ A) (fun z => φ (mergeSub S A p.2.1 z)) p.2.2)
                ((betaMeasure 1 θ).prod ((ν₀ : Measure E).prod (dirichletProcessLaw θ ν₀))) := by
            have hfm1 : Measurable (fun p : ℝ × E × ProbabilityMeasure E =>
                (clampUnit p.1) ^ A.card * (1 - clampUnit p.1) ^ (S \ A).card) :=
              (((continuous_clampUnit.measurable.comp measurable_fst).pow_const _).mul
                ((measurable_const.sub
                  (continuous_clampUnit.measurable.comp measurable_fst)).pow_const _))
            refine (integrable_const C).mono'
              (hfm1.mul ((hjoint_m A).comp measurable_snd)).aestronglyMeasurable
              (Eventually.of_forall fun ⟨v, y₀, μ⟩ => ?_)
            rw [Real.norm_eq_abs, abs_mul]
            have h1 : |(clampUnit v) ^ A.card * (1 - clampUnit v) ^ (S \ A).card| ≤ 1 := by
              have ha0 : 0 ≤ clampUnit v := (clampUnit_mem v).1
              have hb0 : 0 ≤ 1 - clampUnit v := sub_nonneg.mpr (clampUnit_mem v).2
              rw [abs_of_nonneg (mul_nonneg (pow_nonneg ha0 _) (pow_nonneg hb0 _))]
              exact (mul_le_mul (pow_le_one₀ ha0 (clampUnit_mem v).2)
                (pow_le_one₀ hb0 (by linarith)) (pow_nonneg hb0 _) zero_le_one).trans_eq (mul_one 1)
            have h2 : |cylEvalSet (S \ A) (fun z => φ (mergeSub S A y₀ z)) μ| ≤ C :=
              abs_cylEval_le hC0 (fun z => hφb _) μ
            calc _ ≤ 1 * C := mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
              _ = C := one_mul C
          rw [integral_finsetSum _ fun A _ => hterm_int A]
          refine Finset.sum_congr rfl fun A _ => ?_
          rw [integral_prod _ (hterm_int A)]
          simp_rw [integral_const_mul]
          rw [integral_mul_const]
          congr 1
          have hInt2 : Integrable (fun p : E × ProbabilityMeasure E =>
              cylEvalSet (S \ A) (fun z => φ (mergeSub S A p.1 z)) p.2)
              ((ν₀ : Measure E).prod (dirichletProcessLaw θ ν₀)) :=
            (integrable_const C).mono' (hjoint_m A).aestronglyMeasurable
              (Eventually.of_forall fun p => by
                rw [Real.norm_eq_abs]; exact abs_cylEval_le hC0 (fun z => hφb _) p.2)
          rw [integral_prod _ hInt2]
        have hbeta (A : Finset ℕ) :
            (∫ v, (clampUnit v) ^ A.card * (1 - clampUnit v) ^ (S \ A).card ∂betaMeasure 1 θ) =
              θ * (A.card.factorial : ℝ) /
                ∏ j ∈ Finset.range (A.card + 1), (θ + ((S \ A).card : ℝ) + (j : ℝ)) := by
          have hae : (fun v : ℝ => (clampUnit v) ^ A.card * (1 - clampUnit v) ^ (S \ A).card)
              =ᵐ[betaMeasure 1 θ] fun v => v ^ A.card * (1 - v) ^ (S \ A).card := by
            filter_upwards [betaMeasure_one_ae_mem_Ioo θ] with v hv
            rw [clampUnit_of_mem ⟨hv.1.le, hv.2.le⟩]
          rw [integral_congr_ae hae, integral_betaMeasure_one_pow_mul_one_sub_pow hθ]
        rw [← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset S)] at hM_eq
        have hEmpty :
            (∫ v, (clampUnit v) ^ (∅ : Finset ℕ).card * (1 - clampUnit v) ^ (S \ ∅).card
              ∂betaMeasure 1 θ) *
            (∫ y₀, (∫ μ, cylEvalSet (S \ ∅) (fun z => φ (mergeSub S ∅ y₀ z)) μ
              ∂dirichletProcessLaw θ ν₀) ∂(ν₀ : Measure E)) =
            (θ / (θ + (S.card : ℝ))) * (∫ μ, cylEvalSet S φ μ ∂dirichletProcessLaw θ ν₀) := by
          rw [hbeta ∅]
          have hcoeff : θ * ((∅ : Finset ℕ).card.factorial : ℝ) /
              (∏ j ∈ Finset.range ((∅ : Finset ℕ).card + 1),
                (θ + ((S \ ∅).card : ℝ) + (j : ℝ))) = θ / (θ + (S.card : ℝ)) := by
            simp only [Finset.card_empty, Nat.factorial_zero, Nat.cast_one, mul_one,
              Finset.sdiff_empty, zero_add, Finset.prod_range_one, Nat.cast_zero, add_zero]
          rw [hcoeff]
          congr 1
          have hinner (y₀ : E) :
              (∫ μ, cylEvalSet (S \ ∅) (fun z => φ (mergeSub S ∅ y₀ z)) μ
                  ∂dirichletProcessLaw θ ν₀) =
                ∫ μ, cylEvalSet S φ μ ∂dirichletProcessLaw θ ν₀ := by
            refine integral_congr_ae (Eventually.of_forall fun μ => ?_)
            let e0 : ↥(S \ ∅) ≃ ↥S := Equiv.subtypeEquivRight fun i => by simp
            have hmp0 := MeasureTheory.measurePreserving_piCongrLeft (fun _ => (μ : Measure E)) e0
            unfold cylEvalSet
            rw [← hmp0.integral_comp']
            refine integral_congr_ae (Eventually.of_forall fun z => by congr 1)
          simp_rw [hinner, integral_const]
          simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
        rw [hEmpty] at hM_eq
        have hsub_ih :
            (∑ A ∈ S.powerset.erase ∅,
              (∫ v, (clampUnit v) ^ A.card * (1 - clampUnit v) ^ (S \ A).card ∂betaMeasure 1 θ) *
              ∫ y₀, (∫ μ, cylEvalSet (S \ A) (fun z => φ (mergeSub S A y₀ z)) μ
                ∂dirichletProcessLaw θ ν₀) ∂(ν₀ : Measure E)) =
            ∑ A ∈ S.powerset.erase ∅,
              (θ * (A.card.factorial : ℝ) /
                ∏ j ∈ Finset.range (A.card + 1), (θ + ((S \ A).card : ℝ) + (j : ℝ))) *
              ∫ y₀, (∑ Q : Finpartition (S \ A),
                crpWeightSet θ (S \ A) Q *
                  blockEvalSet ν₀ (S \ A) Q (fun z => φ (mergeSub S A y₀ z)))
                ∂(ν₀ : Measure E) := by
          refine Finset.sum_congr rfl fun A hA => ?_
          rw [hbeta A]
          congr 1
          congr 1
          funext y₀
          have hAne : A.Nonempty := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hA).1
          have hAS : A ⊆ S := Finset.mem_powerset.mp (Finset.mem_erase.mp hA).2
          have hlt : (S \ A).card < n := by
            rw [← hScard, Finset.card_sdiff_of_subset hAS]
            exact Nat.sub_lt hSne.card_pos hAne.card_pos
          exact ih (S \ A).card hlt (S \ A) rfl
            (hφm.comp ((measurable_mergeSub S A).comp (measurable_const.prodMk measurable_id)))
            (fun z => hφb _)
        rw [hsub_ih, ← sum_finpartition_eq_weighted_block_decomp hθ ν₀ hSne hφm hφb] at hM_eq
        have hSc : (0 : ℝ) < S.card := Nat.cast_pos.mpr hSne.card_pos
        have hden : (0 : ℝ) < θ + S.card := add_pos hθ hSc
        have hcoeff_ne : (S.card : ℝ) / (θ + (S.card : ℝ)) ≠ 0 :=
          div_ne_zero hSc.ne' hden.ne'
        have h1 : 1 - θ / (θ + (S.card : ℝ)) = (S.card : ℝ) / (θ + (S.card : ℝ)) := by
          rw [sub_eq_iff_eq_add, ← add_div, add_comm, div_self hden.ne']
        have hdiff_eq : (S.card : ℝ) / (θ + (S.card : ℝ)) *
            (∫ μ, cylEvalSet S φ μ ∂dirichletProcessLaw θ ν₀) =
            (S.card : ℝ) / (θ + (S.card : ℝ)) *
            (∑ P : Finpartition S, crpWeightSet θ S P * blockEvalSet ν₀ S P φ) := by
          conv_lhs => rw [← h1, sub_mul, one_mul]
          linarith [hM_eq]
        exact mul_left_cancel₀ hcoeff_ne hdiff_eq
  exact fun {φ} hφm {C} hφb => hstrong S.card S rfl hφm hφb

/-- Source: ruggiero_walker2009_fertility, sec. 1, p. 708. -/
def blockLiftFin (m : ℕ) (P : Finpartition (Finset.univ : Finset (Fin m)))
    (y : P.parts → E) (i : Fin m) : E :=
  y ⟨P.part i, P.part_mem.mpr (Finset.mem_univ i)⟩

/-- Source: ruggiero_walker2009_fertility, sec. 1, p. 708. -/
noncomputable def blockEval (ν₀ : ProbabilityMeasure E) {m : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin m))) (φ : (Fin m → E) → ℝ) : ℝ :=
  ∫ y : P.parts → E, φ (blockLiftFin m P y) ∂(Measure.pi fun _ : P.parts => (ν₀ : Measure E))

/-- Source: ruggiero_walker2009_fertility, sec. 1, p. 708. -/
noncomputable def crpWeight (θ : ℝ) (m : ℕ)
    (P : Finpartition (Finset.univ : Finset (Fin m))) : ℝ :=
  θ ^ P.parts.card * (∏ B ∈ P.parts, ((B.card - 1).factorial : ℝ)) / rising θ m

/-- Source: ruggiero_walker2009_fertility, sec. 1, p. 708, eq. (1.1). -/
theorem integral_cylEval_dirichletProcessLaw {θ : ℝ} (hθ : 0 < θ) (ν₀ : ProbabilityMeasure E)
    (m : ℕ) {φ : (Fin m → E) → ℝ} (hφm : Measurable φ) {C : ℝ} (hφb : ∀ x, |φ x| ≤ C) :
    (∫ μ, cylEval φ μ ∂dirichletProcessLaw θ ν₀) =
      ∑ P : Finpartition (Finset.univ : Finset (Fin m)),
        crpWeight θ m P * blockEval ν₀ P φ := by
  classical
  let eFin : Fin m ≃ ↥(Finset.range m) :=
    { toFun := fun i => ⟨i.1, Finset.mem_range.mpr i.2⟩
      invFun := fun j => ⟨j.1, Finset.mem_range.mp j.2⟩
      left_inv := fun i => by cases i; rfl
      right_inv := fun j => by cases j; rfl }
  let ePi : (Fin m → E) ≃ᵐ (↥(Finset.range m) → E) :=
    MeasurableEquiv.piCongrLeft (fun _ => E) eFin
  let φ' : (↥(Finset.range m) → E) → ℝ := fun x => φ (ePi.symm x)
  have hφ'm : Measurable φ' := hφm.comp ePi.symm.measurable
  have hφ'b : ∀ x, |φ' x| ≤ C := fun x => hφb (ePi.symm x)
  have hcyl_eq (μ : ProbabilityMeasure E) : cylEval φ μ = cylEvalSet (Finset.range m) φ' μ := by
    unfold cylEval cylEvalSet
    have hmp : MeasurePreserving ePi (Measure.pi fun _ : Fin m => (μ : Measure E))
        (Measure.pi fun _ : ↥(Finset.range m) => (μ : Measure E)) :=
      MeasureTheory.measurePreserving_piCongrLeft (fun _ => (μ : Measure E)) eFin
    rw [← hmp.integral_comp' (g := φ')]
    exact integral_congr_ae (Eventually.of_forall fun x => by
      dsimp only [φ']
      exact congrArg φ (ePi.symm_apply_apply x).symm)
  simp_rw [hcyl_eq]
  rw [integral_cylEvalSet_dirichletProcessLaw hθ ν₀ (Finset.range m) hφ'm hφ'b]
  let mapPart (P : Finpartition (Finset.univ : Finset (Fin m))) : Finpartition (Finset.range m) :=
    { parts := P.parts.image (fun B => B.image Fin.val)
      supIndep := by
        rw [Finset.supIndep_iff_pairwiseDisjoint]
        intro B₁ hB₁ B₂ hB₂ hne
        obtain ⟨A₁, hA₁, rfl⟩ := Finset.mem_image.mp hB₁
        obtain ⟨A₂, hA₂, rfl⟩ := Finset.mem_image.mp hB₂
        have hAne : A₁ ≠ A₂ := fun h => hne (by rw [h])
        change Disjoint (A₁.image Fin.val) (A₂.image Fin.val)
        rw [Finset.disjoint_left]
        intro k hk1 hk2
        obtain ⟨i₁, hi₁, rfl⟩ := Finset.mem_image.mp hk1
        obtain ⟨i₂, hi₂, hval⟩ := Finset.mem_image.mp hk2
        exact Finset.disjoint_left.mp (P.disjoint hA₁ hA₂ hAne) hi₁ (Fin.ext hval ▸ hi₂)
      sup_parts := by
        ext k
        rw [Finset.mem_sup]
        simp only [id_eq, Finset.mem_image, Finset.mem_range]
        constructor
        · rintro ⟨_, ⟨A, _, rfl⟩, hkA⟩
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hkA
          exact i.2
        · intro hk
          let i : Fin m := ⟨k, hk⟩
          exact ⟨(P.part i).image Fin.val, ⟨P.part i, P.part_mem.mpr (Finset.mem_univ i), rfl⟩,
            Finset.mem_image_of_mem _ (P.mem_part_self.mpr (Finset.mem_univ i))⟩
      bot_notMem := by
        simp only [Finset.bot_eq_empty, Finset.mem_image, Finset.image_eq_empty, not_exists,
          not_and]
        intro A hA hAe
        exact P.ne_empty hA hAe }
  symm
  refine Finset.sum_nbij mapPart (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro P₁ _ P₂ _ heq
    apply Finpartition.ext
    ext A
    have hparts := congrArg Finpartition.parts heq
    have hinj : Function.Injective (fun B : Finset (Fin m) => B.image Fin.val) := fun B₁ B₂ h => by
      ext i
      have := congrArg (fun t => i.1 ∈ t) h
      simpa [Finset.mem_image, Fin.val_inj] using this
    have h1 : A.image Fin.val ∈ P₁.parts.image (fun B => B.image Fin.val) ↔
        A.image Fin.val ∈ P₂.parts.image (fun B => B.image Fin.val) := by
      change A.image Fin.val ∈ (mapPart P₁).parts ↔ A.image Fin.val ∈ (mapPart P₂).parts
      rw [hparts]
    simpa [Finset.mem_image, hinj.eq_iff] using h1
  · intro Q _
    let pullP : Finpartition (Finset.univ : Finset (Fin m)) :=
      { parts := Q.parts.image (fun B => Finset.univ.filter (fun i : Fin m => i.1 ∈ B))
        supIndep := by
          rw [Finset.supIndep_iff_pairwiseDisjoint]
          intro B₁ hB₁ B₂ hB₂ hne
          obtain ⟨A₁, hA₁, rfl⟩ := Finset.mem_image.mp hB₁
          obtain ⟨A₂, hA₂, rfl⟩ := Finset.mem_image.mp hB₂
          have hAne : A₁ ≠ A₂ := fun h => hne (by rw [h])
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro i hi1 hi2
          exact Finset.disjoint_left.mp (Q.disjoint hA₁ hA₂ hAne)
            (Finset.mem_filter.mp hi1).2 (Finset.mem_filter.mp hi2).2
        sup_parts := by
          ext i
          rw [Finset.mem_sup]
          simp only [id_eq, Finset.mem_image, Finset.mem_univ, iff_true]
          exact ⟨Finset.univ.filter (fun j : Fin m => j.1 ∈ Q.part i.1),
            ⟨Q.part i.1, Q.part_mem.mpr (Finset.mem_range.mpr i.2), rfl⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              Q.mem_part_self.mpr (Finset.mem_range.mpr i.2)⟩⟩
        bot_notMem := by
          simp only [Finset.bot_eq_empty, Finset.mem_image, not_exists, not_and]
          intro A hA hem
          obtain ⟨k, hk⟩ := Q.nonempty_of_mem_parts hA
          have hkm : k < m := Finset.mem_range.mp (Q.le hA hk)
          have hmem : (⟨k, hkm⟩ : Fin m) ∈ Finset.univ.filter (fun i : Fin m => i.1 ∈ A) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩
          rw [hem] at hmem
          exact Finset.notMem_empty _ hmem }
    refine ⟨pullP, Finset.mem_univ _, ?_⟩
    apply Finpartition.ext
    ext B
    simp only [mapPart, pullP, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨A, hAQ, rfl⟩, rfl⟩
      convert hAQ using 1
      ext k
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact hi
      · intro hk; exact ⟨⟨k, Finset.mem_range.mp (Q.le hAQ hk)⟩, hk, rfl⟩
    · intro hBQ
      refine ⟨Finset.univ.filter (fun i : Fin m => i.1 ∈ B), ⟨B, hBQ, rfl⟩, ?_⟩
      ext k
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact hi
      · intro hk; exact ⟨⟨k, Finset.mem_range.mp (Q.le hBQ hk)⟩, hk, rfl⟩
  · intro P _
    have hinj : Function.Injective (fun B : Finset (Fin m) => B.image Fin.val) := fun B₁ B₂ h => by
      ext i
      have := congrArg (fun t => i.1 ∈ t) h
      simpa [Finset.mem_image, Fin.val_inj] using this
    have hcard_parts : (mapPart P).parts.card = P.parts.card :=
      Finset.card_image_of_injective P.parts hinj
    have hwt : crpWeight θ m P = crpWeightSet θ (Finset.range m) (mapPart P) := by
      unfold crpWeight crpWeightSet
      rw [hcard_parts, Finset.card_range,
        show (mapPart P).parts = P.parts.image (Finset.image Fin.val) from rfl,
        Finset.prod_image (fun _ _ _ _ h => hinj h)]
      congr 2
      refine Finset.prod_congr rfl fun B _ => ?_
      rw [Finset.card_image_of_injective B Fin.val_injective]
    rw [hwt]
    congr 1
    let eParts : ↥P.parts ≃ ↥(mapPart P).parts :=
      { toFun := fun B => ⟨B.1.image Fin.val, Finset.mem_image_of_mem _ B.2⟩
        invFun := fun C =>
          ⟨(Finset.mem_image.mp C.2).choose, (Finset.mem_image.mp C.2).choose_spec.1⟩
        left_inv := fun B => Subtype.ext
          (hinj (Finset.mem_image.mp (Finset.mem_image_of_mem _ B.2)).choose_spec.2)
        right_inv := fun C => Subtype.ext (Finset.mem_image.mp C.2).choose_spec.2 }
    let ePiParts : (↥P.parts → E) ≃ᵐ (↥(mapPart P).parts → E) :=
      MeasurableEquiv.piCongrLeft (fun _ => E) eParts
    have hmp : MeasurePreserving ePiParts (Measure.pi fun _ : P.parts => (ν₀ : Measure E))
        (Measure.pi fun _ : (mapPart P).parts => (ν₀ : Measure E)) :=
      MeasureTheory.measurePreserving_piCongrLeft (fun _ => (ν₀ : Measure E)) eParts
    unfold blockEval blockEvalSet
    rw [← hmp.integral_comp' (g := fun y => φ' (blockLift (Finset.range m) (mapPart P) y))]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only [φ']
    congr 1
    funext i
    have hpart_img : (mapPart P).part i.1 = (P.part i).image Fin.val := by
      refine (mapPart P).part_eq_of_mem
        (Finset.mem_image_of_mem _ (P.part_mem.mpr (Finset.mem_univ i))) ?_
      exact Finset.mem_image_of_mem _ (P.mem_part_self.mpr (Finset.mem_univ i))
    have hsub_eq : (⟨(mapPart P).part (eFin i).1,
        (mapPart P).part_mem.mpr (eFin i).2⟩ : (mapPart P).parts) =
        eParts ⟨P.part i, P.part_mem.mpr (Finset.mem_univ i)⟩ := by
      apply Subtype.ext
      exact hpart_img
    have h1 : ePi.symm (blockLift (Finset.range m) (mapPart P) (ePiParts y)) i =
        (ePiParts y) ⟨(mapPart P).part (eFin i).1, (mapPart P).part_mem.mpr (eFin i).2⟩ := rfl
    rw [h1, hsub_eq]
    exact (Equiv.piCongrLeft_apply_apply (fun _ => E) eParts y
      ⟨P.part i, P.part_mem.mpr (Finset.mem_univ i)⟩).symm

/-- Source: ruggiero_walker2009_fertility, sec. 1, p. 708, eq. (1.1). -/
theorem integral_cylProd_dirichletProcessLaw {θ : ℝ} (hθ : 0 < θ) (ν₀ : ProbabilityMeasure E)
    (m : ℕ) {f : Fin m → E → ℝ} (hfm : ∀ i, Measurable (f i))
    {C : ℝ} (hfb : ∀ i x, |f i x| ≤ C) :
    (∫ μ, (∏ i : Fin m, ∫ x, f i x ∂(μ : Measure E)) ∂dirichletProcessLaw θ ν₀) =
      ∑ P : Finpartition (Finset.univ : Finset (Fin m)),
        (θ ^ P.parts.card / rising θ m) *
          ∏ B ∈ P.parts, (((B.card - 1).factorial : ℝ) *
            ∫ x, (∏ i ∈ B, f i x) ∂(ν₀ : Measure E)) := by
  classical
  have hcyl (μ : ProbabilityMeasure E) :
      (∏ i : Fin m, ∫ x, f i x ∂(μ : Measure E)) = cylEval (fun x => ∏ i, f i (x i)) μ :=
    (cylEval_prod f μ).symm
  simp_rw [hcyl]
  have hφm : Measurable (fun x : Fin m → E => ∏ i, f i (x i)) :=
    Finset.measurable_prod _ fun i _ => (hfm i).comp (measurable_pi_apply i)
  have hφb : ∀ x : Fin m → E, |∏ i, f i (x i)| ≤ max C 0 ^ m := fun x => by
    rw [Finset.abs_prod]
    have hsub : ∀ s : Finset (Fin m), ∏ i ∈ s, |f i (x i)| ≤ max C 0 ^ s.card := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert i s hi ih =>
        rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, pow_succ']
        exact mul_le_mul ((hfb i (x i)).trans (le_max_left C 0)) ih
          (Finset.prod_nonneg fun _ _ => abs_nonneg _) (le_max_right C 0)
    simpa [Fintype.card_fin] using hsub Finset.univ
  rw [integral_cylEval_dirichletProcessLaw hθ ν₀ m hφm hφb]
  refine Finset.sum_congr rfl fun P _ => ?_
  have hblock : blockEval ν₀ P (fun x => ∏ i, f i (x i)) =
      ∏ B ∈ P.parts, ∫ x, (∏ i ∈ B, f i x) ∂(ν₀ : Measure E) := by
    unfold blockEval
    have hprod_eq (y : P.parts → E) :
        (∏ i : Fin m, f i (blockLiftFin m P y i)) =
          ∏ B : P.parts, (∏ i ∈ B.1, f i (y B)) := by
      rw [← Finset.prod_fiberwise_of_maps_to
        (s := (Finset.univ : Finset (Fin m))) (t := P.parts)
        (g := fun i => P.part i) (fun i _ => P.part_mem.mpr (Finset.mem_univ i))]
      rw [← Finset.prod_coe_sort P.parts]
      refine Finset.prod_congr rfl fun B _ => ?_
      have hfilt : Finset.univ.filter (fun i : Fin m => P.part i = B.1) = B.1 := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact P.part_eq_iff_mem B.2
      rw [hfilt]
      refine Finset.prod_congr rfl fun i hi => ?_
      have hpe : (⟨P.part i, P.part_mem.mpr (Finset.mem_univ i)⟩ : P.parts) = B :=
        Subtype.ext (P.part_eq_of_mem B.2 hi)
      simp [blockLiftFin, hpe]
    simp_rw [hprod_eq]
    rw [MeasureTheory.integral_fintype_prod_eq_prod
      (fun (B : P.parts) (x : E) => ∏ i ∈ B.1, f i x)]
    exact Finset.prod_coe_sort P.parts fun B => ∫ x, (∏ i ∈ B, f i x) ∂(ν₀ : Measure E)
  rw [hblock, crpWeight, Finset.prod_mul_distrib]
  ring

/-- Source: ruggiero_walker2009_fertility, sec. 1, p. 708. -/
theorem sum_finpartition_crp_weight (α : ℝ) (S : Finset ℕ) :
    (∑ P : Finpartition S, α ^ P.parts.card * ∏ B ∈ P.parts, ((B.card - 1).factorial : ℝ)) =
      rising α S.card := by
  classical
  have hstrong : ∀ n : ℕ, ∀ S : Finset ℕ, S.card = n →
      (∑ P : Finpartition S, α ^ P.parts.card * ∏ B ∈ P.parts, ((B.card - 1).factorial : ℝ)) =
        rising α n := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro S hScard
      rcases S.eq_empty_or_nonempty with rfl | hSne
      · rw [Finset.card_empty] at hScard
        subst hScard
        have hpart_empty : (Finset.univ : Finset (Finpartition (∅ : Finset ℕ))) =
            {Finpartition.empty _} := by
          ext P
          simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
          apply Finpartition.ext
          exact Finpartition.parts_eq_empty_iff.mpr rfl
        rw [hpart_empty, Finset.sum_singleton]
        simp [rising]
      · obtain ⟨a, haS⟩ := hSne
        let s := S.erase a
        have has : a ∉ s := Finset.notMem_erase a S
        have hS_ins : insert a s = S := Finset.insert_erase haS
        have hscard : s.card + 1 = n := by
          rw [← hScard, Finset.card_erase_add_one haS]
        let fP (P : Finpartition S) : ℝ :=
          α ^ P.parts.card * ∏ B ∈ P.parts, ((B.card - 1).factorial : ℝ)
        let fQ (Q : Finpartition s) : ℝ :=
          α ^ Q.parts.card * ∏ B ∈ Q.parts, ((B.card - 1).factorial : ℝ)
        let singletonPart (Q : Finpartition s) : Finpartition S :=
          Q.extend (Finset.singleton_ne_empty a)
            (Finset.disjoint_singleton_right.mpr has)
            (by rw [Finset.sup_eq_union, Finset.union_singleton, hS_ins])
        have hsum_split : (∑ P : Finpartition S, fP P) =
            (∑ P ∈ Finset.univ.filter (fun P : Finpartition S => {a} ∈ P.parts), fP P) +
            (∑ P ∈ Finset.univ.filter (fun P : Finpartition S => {a} ∉ P.parts), fP P) :=
          (Finset.sum_filter_add_sum_filter_not _ _ _).symm
        have h1 : (∑ P ∈ Finset.univ.filter (fun P : Finpartition S => {a} ∈ P.parts), fP P) =
            α * ∑ Q : Finpartition s, fQ Q := by
          rw [Finset.mul_sum]
          symm
          refine Finset.sum_nbij singletonPart
            (fun Q _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self _ _⟩)
            (fun Q₁ _ Q₂ _ heq => by
              apply Finpartition.ext
              have hp := congrArg Finpartition.parts heq
              have hnot (Q : Finpartition s) : {a} ∉ Q.parts := fun h =>
                has (Q.le h (Finset.mem_singleton_self a))
              have her := congrArg (fun t => t.erase {a}) hp
              simpa [singletonPart, Finpartition.extend, Finset.erase_insert (hnot Q₁),
                Finset.erase_insert (hnot Q₂)] using her)
            (fun P hP => by
              have haP : {a} ∈ P.parts := (Finset.mem_filter.mp hP).2
              refine ⟨(P.avoid {a}).copy (by simp [s, Finset.sdiff_singleton_eq_erase]),
                Finset.mem_univ _, ?_⟩
              apply Finpartition.ext
              ext B
              simp only [singletonPart, Finpartition.extend, Finset.mem_insert,
                Finpartition.copy, Finpartition.mem_avoid]
              constructor
              · rintro (rfl | ⟨D, hDP, hnotle, rfl⟩)
                · exact haP
                · have hdisj : Disjoint D {a} := P.disjoint hDP haP (fun h => hnotle (h ▸ le_rfl))
                  rw [Finset.sdiff_eq_self_of_disjoint hdisj]
                  exact hDP
              · intro hBP
                by_cases hBa : B = {a}
                · exact Or.inl hBa
                · right
                  have hdisj : Disjoint B {a} := P.disjoint hBP haP hBa
                  have hnotle : ¬ B ≤ {a} := fun hle => by
                    obtain ⟨x, hx⟩ := P.nonempty_of_mem_parts hBP
                    exact Finset.disjoint_left.mp hdisj hx (hle hx)
                  exact ⟨B, hBP, hnotle, Finset.sdiff_eq_self_of_disjoint hdisj⟩)
            (fun Q _ => by
              have hnot : {a} ∉ Q.parts := fun h => has (Q.le h (Finset.mem_singleton_self a))
              simp only [fP, fQ, singletonPart, Finpartition.extend,
                Finset.card_insert_of_notMem hnot, pow_succ', Finset.prod_insert hnot,
                Finset.card_singleton, Nat.sub_self, Nat.factorial_zero, Nat.cast_one, one_mul]
              ring)
        have h2 : (∑ P ∈ Finset.univ.filter (fun P : Finpartition S => {a} ∉ P.parts), fP P) =
            (s.card : ℝ) * ∑ Q : Finpartition s, fQ Q := by
          have hcard_Q (Q : Finpartition s) : (s.card : ℝ) = ∑ B ∈ Q.parts, (B.card : ℝ) := by
            have hnat : s.card = ∑ B ∈ Q.parts, B.card := by
              conv_lhs => rw [← Q.biUnion_parts]
              exact Finset.card_biUnion fun B₁ hB₁ B₂ hB₂ hne => Q.disjoint hB₁ hB₂ hne
            exact_mod_cast hnat
          rw [Finset.mul_sum]
          have hrhs : (∑ Q : Finpartition s, (s.card : ℝ) * fQ Q) =
              ∑ x ∈ (Finset.univ : Finset (Finpartition s)).sigma (fun Q => Q.parts),
                (x.2.card : ℝ) * fQ x.1 := by
            rw [Finset.sum_sigma]
            refine Finset.sum_congr rfl fun Q _ => ?_
            rw [hcard_Q Q, Finset.sum_mul]
          rw [hrhs]
          let insBlock (x : Σ Q : Finpartition s, Finset ℕ) (hx : x.2 ∈ x.1.parts) :
              Finpartition S :=
            { parts := insert (insert a x.2) (x.1.parts.erase x.2)
              supIndep := by
                rw [Finset.supIndep_iff_pairwiseDisjoint]
                intro B₁ hB₁ B₂ hB₂ hne
                change Disjoint B₁ B₂
                rcases Finset.mem_insert.mp hB₁ with rfl | h1 <;>
                rcases Finset.mem_insert.mp hB₂ with rfl | h2
                · exact absurd rfl hne
                · obtain ⟨h2ne, h2m⟩ := Finset.mem_erase.mp h2
                  rw [Finset.disjoint_insert_left]
                  exact ⟨fun h => has (x.1.le h2m h), x.1.disjoint hx h2m h2ne.symm⟩
                · obtain ⟨h1ne, h1m⟩ := Finset.mem_erase.mp h1
                  rw [Finset.disjoint_insert_right]
                  exact ⟨fun h => has (x.1.le h1m h), x.1.disjoint h1m hx h1ne⟩
                · exact x.1.disjoint (Finset.mem_erase.mp h1).2 (Finset.mem_erase.mp h2).2 hne
              sup_parts := by
                ext i
                simp only [Finset.mem_sup, id_eq, Finset.mem_insert,
                  Finset.mem_erase]
                constructor
                · rintro ⟨B, rfl | ⟨_, hBm⟩, hiB⟩
                  · rcases Finset.mem_insert.mp hiB with rfl | hi2
                    · exact haS
                    · exact Finset.mem_of_mem_erase (x.1.le hx hi2)
                  · exact Finset.mem_of_mem_erase (x.1.le hBm hiB)
                · intro hiS
                  by_cases hia : i = a
                  · exact ⟨insert a x.2, Or.inl rfl, hia ▸ Finset.mem_insert_self a x.2⟩
                  · have his : i ∈ s := Finset.mem_erase.mpr ⟨hia, hiS⟩
                    by_cases hpart : x.1.part i = x.2
                    · exact ⟨insert a x.2, Or.inl rfl,
                        Finset.mem_insert_of_mem (hpart ▸ x.1.mem_part_self.mpr his)⟩
                    · exact ⟨x.1.part i, Or.inr ⟨hpart, x.1.part_mem.mpr his⟩,
                        x.1.mem_part_self.mpr his⟩
              bot_notMem := by
                simp only [Finset.bot_eq_empty, Finset.mem_insert, Finset.mem_erase, not_or,
                  not_and]
                exact ⟨(Finset.insert_ne_empty a x.2).symm, fun _ h => x.1.ne_empty h rfl⟩ }
          let mapBack (P : Finpartition S) : Σ Q : Finpartition s, Finset ℕ :=
            ⟨(P.avoid {a}).copy (by simp [s, Finset.sdiff_singleton_eq_erase]), (P.part a).erase a⟩
          refine Finset.sum_nbij mapBack ?_ ?_ ?_ ?_
          · intro P hP
            have hnot : {a} ∉ P.parts := (Finset.mem_filter.mp hP).2
            rw [Finset.mem_sigma]
            refine ⟨Finset.mem_univ _, ?_⟩
            simp only [mapBack, Finpartition.copy, Finpartition.mem_avoid]
            have hnotle : ¬ P.part a ≤ {a} := fun hle => by
              have heq : P.part a = {a} := le_antisymm hle
                (Finset.singleton_subset_iff.mpr (P.mem_part_self.mpr haS))
              exact hnot (heq ▸ P.part_mem.mpr haS)
            exact ⟨P.part a, P.part_mem.mpr haS, hnotle,
              Finset.sdiff_singleton_eq_erase a (P.part a)⟩
          · intro P₁ _ P₂ _ heq
            have hQ : (P₁.avoid {a}).parts = (P₂.avoid {a}).parts :=
              congrArg (fun x => x.1.parts) heq
            have hB : (P₁.part a).erase a = (P₂.part a).erase a := by
              simpa [mapBack] using congrArg Sigma.snd heq
            have hpart_eq : P₁.part a = P₂.part a := by
              rw [← Finset.insert_erase (P₁.mem_part_self.mpr haS),
                ← Finset.insert_erase (P₂.mem_part_self.mpr haS), hB]
            apply Finpartition.ext
            ext D
            have hchar (P : Finpartition S) (D : Finset ℕ) :
                D ∈ P.parts ↔
                  D = P.part a ∨ (D ≠ (P.part a).erase a ∧ D ∈ (P.avoid {a}).parts) := by
              constructor
              · intro hDP
                by_cases haD : a ∈ D
                · exact Or.inl (P.part_eq_of_mem hDP haD).symm
                · right
                  refine ⟨?_, ?_⟩
                  · intro hDeq
                    obtain ⟨x, hx⟩ := P.nonempty_of_mem_parts hDP
                    have hxP : x ∈ P.part a := Finset.mem_of_mem_erase (hDeq ▸ hx)
                    have hEq : D = P.part a := by
                      have h1 := P.part_eq_of_mem hDP hx
                      have h2 := P.part_eq_of_mem (P.part_mem.mpr haS) hxP
                      exact h1.symm.trans h2
                    exact haD (hEq ▸ P.mem_part_self.mpr haS)
                  · rw [Finpartition.mem_avoid]
                    refine ⟨D, hDP, ?_, ?_⟩
                    · intro hle
                      obtain ⟨x, hx⟩ := P.nonempty_of_mem_parts hDP
                      have hxa : x = a := Finset.mem_singleton.mp (hle hx)
                      exact haD (hxa ▸ hx)
                    · rw [Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem haD]
              · rintro (rfl | ⟨hne, hDav⟩)
                · exact P.part_mem.mpr haS
                · rw [Finpartition.mem_avoid] at hDav
                  obtain ⟨E', hEP, _, rfl⟩ := hDav
                  by_cases haE : a ∈ E'
                  · exfalso
                    have hEq : E' = P.part a := (P.part_eq_of_mem hEP haE).symm
                    exact hne (by rw [Finset.sdiff_singleton_eq_erase, hEq])
                  · rw [Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem haE]
                    exact hEP
            rw [hchar P₁ D, hchar P₂ D, hpart_eq, hQ]
          · intro x hx
            rcases x with ⟨Q, B⟩
            rw [Finset.mem_coe, Finset.mem_sigma] at hx
            have hBQ : B ∈ Q.parts := hx.2
            refine ⟨insBlock ⟨Q, B⟩ hBQ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
            · intro hmem
              simp only [insBlock, Finset.mem_insert, Finset.mem_erase] at hmem
              rcases hmem with h1 | ⟨_, h2⟩
              · obtain ⟨y, hy⟩ := Q.nonempty_of_mem_parts hBQ
                have hy' : y ∈ ({a} : Finset ℕ) := h1 ▸ Finset.mem_insert_of_mem hy
                exact has (Finset.mem_singleton.mp hy' ▸ Q.le hBQ hy)
              · exact has (Q.le h2 (Finset.mem_singleton_self a))
            · have hpart_ins : (insBlock ⟨Q, B⟩ hBQ).part a = insert a B :=
                (insBlock ⟨Q, B⟩ hBQ).part_eq_of_mem (Finset.mem_insert_self _ _)
                  (Finset.mem_insert_self a B)
              have hax2 : a ∉ B := fun h => has (Q.le hBQ h)
              have hQeq : ((insBlock ⟨Q, B⟩ hBQ).avoid {a}).copy
                  (by simp [s, Finset.sdiff_singleton_eq_erase]) = Q := by
                apply Finpartition.ext
                ext D
                simp only [Finpartition.copy, Finpartition.mem_avoid, insBlock, Finset.mem_insert,
                  Finset.mem_erase]
                constructor
                · rintro ⟨E', rfl | ⟨_, hEm⟩, _, rfl⟩
                  · rw [Finset.sdiff_singleton_eq_erase, Finset.erase_insert hax2]
                    exact hBQ
                  · have haE : a ∉ E' := fun h => has (Q.le hEm h)
                    rw [Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem haE]
                    exact hEm
                · intro hDx
                  by_cases hD : D = B
                  · subst hD
                    refine ⟨insert a D, Or.inl rfl, ?_, ?_⟩
                    · intro hle
                      obtain ⟨y, hy⟩ := Q.nonempty_of_mem_parts hBQ
                      have := Finset.mem_singleton.mp (hle (Finset.mem_insert_of_mem hy))
                      exact hax2 (this ▸ hy)
                    · rw [Finset.sdiff_singleton_eq_erase, Finset.erase_insert hax2]
                  · have haD : a ∉ D := fun h => has (Q.le hDx h)
                    refine ⟨D, Or.inr ⟨hD, hDx⟩, ?_, ?_⟩
                    · intro hle
                      obtain ⟨y, hy⟩ := Q.nonempty_of_mem_parts hDx
                      exact haD (Finset.mem_singleton.mp (hle hy) ▸ hy)
                    · rw [Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem haD]
              simp only [mapBack, hpart_ins, Finset.erase_insert hax2]
              exact Sigma.ext hQeq (heq_of_eq rfl)
          · intro P hP
            have hnot : {a} ∉ P.parts := (Finset.mem_filter.mp hP).2
            let Q : Finpartition s :=
              (P.avoid {a}).copy (by simp [s, Finset.sdiff_singleton_eq_erase])
            let B := (P.part a).erase a
            have hBne : B.Nonempty := by
              by_contra h
              rw [Finset.not_nonempty_iff_eq_empty] at h
              have hpa : P.part a = {a} := by
                rw [← Finset.insert_erase (P.mem_part_self.mpr haS)]
                change insert a B = {a}
                rw [h]
                rfl
              exact hnot (hpa ▸ P.part_mem.mpr haS)
            have hQparts : Q.parts = insert B (P.parts.erase (P.part a)) := by
              ext D
              simp only [Q, B, Finpartition.copy, Finpartition.mem_avoid, Finset.mem_insert,
                Finset.mem_erase]
              constructor
              · rintro ⟨E', hEP, _, rfl⟩
                by_cases hEpa : E' = P.part a
                · subst hEpa; exact Or.inl (Finset.sdiff_singleton_eq_erase a _)
                · right
                  have haE : a ∉ E' := fun h => hEpa (P.part_eq_of_mem hEP h).symm
                  rw [Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem haE]
                  exact ⟨hEpa, hEP⟩
              · rintro (rfl | ⟨hDne, hDP⟩)
                · refine ⟨P.part a, P.part_mem.mpr haS, ?_, Finset.sdiff_singleton_eq_erase a _⟩
                  intro hle
                  have hpa : P.part a = {a} := le_antisymm hle
                    (Finset.singleton_subset_iff.mpr (P.mem_part_self.mpr haS))
                  exact hnot (hpa ▸ P.part_mem.mpr haS)
                · have haD : a ∉ D := fun h => hDne (P.part_eq_of_mem hDP h).symm
                  refine ⟨D, hDP, ?_, ?_⟩
                  · intro hle
                    obtain ⟨y, hy⟩ := P.nonempty_of_mem_parts hDP
                    exact haD (Finset.mem_singleton.mp (hle hy) ▸ hy)
                  · rw [Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem haD]
            have hBnot_er : B ∉ P.parts.erase (P.part a) := fun h => by
              obtain ⟨hBne', hBP⟩ := Finset.mem_erase.mp h
              obtain ⟨y, hy⟩ := hBne
              have hyP : y ∈ P.part a := Finset.mem_of_mem_erase hy
              exact hBne' (P.eq_of_mem_parts hBP (P.part_mem.mpr haS) hy hyP)
            have hcard_eq : Q.parts.card = P.parts.card := by
              rw [hQparts, Finset.card_insert_of_notMem hBnot_er,
                Finset.card_erase_add_one (P.part_mem.mpr haS)]
            have hBcard : (P.part a).card = B.card + 1 :=
              (Finset.card_erase_add_one (P.mem_part_self.mpr haS)).symm
            have hfac : (((P.part a).card - 1).factorial : ℝ) =
                (B.card : ℝ) * ((B.card - 1).factorial : ℝ) := by
              rw [hBcard, Nat.add_sub_cancel]
              cases hc : B.card with
              | zero => exact absurd hc hBne.card_pos.ne'
              | succ k =>
                simp only [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
                  Nat.cast_one]
            simp only [fP, fQ, mapBack]
            change α ^ P.parts.card * (∏ D ∈ P.parts, ((D.card - 1).factorial : ℝ)) =
              (B.card : ℝ) * (α ^ Q.parts.card * ∏ D ∈ Q.parts, ((D.card - 1).factorial : ℝ))
            rw [hcard_eq, hQparts, Finset.prod_insert hBnot_er,
              ← Finset.mul_prod_erase P.parts _ (P.part_mem.mpr haS), hfac]
            ring
        have hrising_succ : rising α (s.card + 1) = rising α s.card * (α + (s.card : ℝ)) :=
          Finset.prod_range_succ (fun j : ℕ => α + (j : ℝ)) s.card
        rw [hsum_split, h1, h2, ← add_mul, ih s.card (by omega) s rfl, ← hscard, hrising_succ]
        ring
  exact hstrong S.card S rfl

/-- Source: ruggiero_walker2009_fertility, sec. 1, p. 708, eq. (1.1). -/
theorem integral_partition_monomial_dirichletProcessLaw {θ : ℝ} (hθ : 0 < θ)
    (ν₀ : ProbabilityMeasure E) {K : ℕ} {A : Fin (K + 1) → Set E}
    (hAm : ∀ j, MeasurableSet (A j))
    (hAdisj : Pairwise fun i j => Disjoint (A i) (A j))
    (n : Fin (K + 1) → ℕ) :
    (∫ μ, (∏ j : Fin (K + 1), ((μ : Measure E).real (A j)) ^ n j)
        ∂dirichletProcessLaw θ ν₀) =
      (∏ j : Fin (K + 1), rising (θ * (ν₀ : Measure E).real (A j)) (n j)) /
        rising θ (∑ j : Fin (K + 1), n j) := by
  classical
  let m := ∑ j : Fin (K + 1), n j
  let fiberEquiv : Fin m ≃ Σ j : Fin (K + 1), Fin (n j) :=
    (Fintype.equivFinOfCardEq (by simp [m])).symm
  let col : Fin m → Fin (K + 1) := fun i => (fiberEquiv i).1
  have hfiber_card (j : Fin (K + 1)) :
      (Finset.univ.filter (fun i : Fin m => col i = j)).card = n j := by
    have hbij : Finset.univ.filter (fun i : Fin m => col i = j) =
        Finset.univ.image (fun r : Fin (n j) => fiberEquiv.symm ⟨j, r⟩) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro h
        rcases heq : fiberEquiv i with ⟨j', r'⟩
        have hj : j' = j := by simpa [col, heq] using h
        subst hj
        refine ⟨r', ?_⟩
        simpa [heq] using fiberEquiv.symm_apply_apply i
      · rintro ⟨r, rfl⟩
        simp [col]
    rw [hbij, Finset.card_image_of_injective _ (fun r₁ r₂ h => by
      have := fiberEquiv.symm.injective h
      exact eq_of_heq (Sigma.mk.inj this).2), Finset.card_univ, Fintype.card_fin]
  let f : Fin m → E → ℝ := fun i => (A (col i)).indicator 1
  have hfm : ∀ i, Measurable (f i) := fun i => measurable_const.indicator (hAm (col i))
  have hfb : ∀ i x, |f i x| ≤ 1 := fun i x => by
    unfold f
    by_cases h : x ∈ A (col i) <;> simp [h]
  have hint_ind (ρ : ProbabilityMeasure E) (j : Fin (K + 1)) :
      (∫ x, (A j).indicator (1 : E → ℝ) x ∂(ρ : Measure E)) = (ρ : Measure E).real (A j) := by
    rw [integral_indicator_one (hAm j)]
  have hlhs_eq (μ : ProbabilityMeasure E) :
      (∏ j : Fin (K + 1), ((μ : Measure E).real (A j)) ^ n j) =
        ∏ i : Fin m, ∫ x, f i x ∂(μ : Measure E) := by
    rw [← Finset.prod_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := col)
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [Finset.prod_congr rfl (fun i hi => by
      have hci : col i = j := (Finset.mem_filter.mp hi).2
      change (∫ x, (A (col i)).indicator 1 x ∂(μ : Measure E)) = (μ : Measure E).real (A j)
      rw [hci, hint_ind μ j]), Finset.prod_const, hfiber_card j]
  simp_rw [hlhs_eq]
  rw [integral_cylProd_dirichletProcessLaw hθ ν₀ m hfm hfb]
  let mono (P : Finpartition (Finset.univ : Finset (Fin m))) : Prop :=
    ∀ B ∈ P.parts, ∀ i ∈ B, ∀ i' ∈ B, col i = col i'
  have hblock_int (B : Finset (Fin m)) (hBne : B.Nonempty) :
      (∫ x, (∏ i ∈ B, f i x) ∂(ν₀ : Measure E)) =
        if ∀ i ∈ B, ∀ i' ∈ B, col i = col i' then
          (ν₀ : Measure E).real (A (col hBne.choose))
        else 0 := by
    split_ifs with hmono
    · have hprod : (fun x : E => ∏ i ∈ B, f i x) = (A (col hBne.choose)).indicator 1 := by
        funext x
        by_cases hx : x ∈ A (col hBne.choose)
        · rw [Set.indicator_of_mem hx, Pi.one_apply]
          refine Finset.prod_eq_one fun i hi => ?_
          dsimp only [f]
          rw [show col i = col hBne.choose from hmono i hi _ hBne.choose_spec]
          exact Set.indicator_of_mem hx 1
        · rw [Set.indicator_of_notMem hx]
          exact Finset.prod_eq_zero hBne.choose_spec (Set.indicator_of_notMem hx 1)
      rw [hprod, hint_ind ν₀]
    · push Not at hmono
      obtain ⟨i₁, hi₁, i₂, hi₂, hne⟩ := hmono
      have hzero : (fun x : E => ∏ i ∈ B, f i x) = fun _ => 0 := by
        funext x
        by_cases hx1 : x ∈ A (col i₁)
        · have hx2 : x ∉ A (col i₂) :=
            Set.disjoint_left.mp (hAdisj hne) hx1
          exact Finset.prod_eq_zero hi₂ (Set.indicator_of_notMem hx2 1)
        · exact Finset.prod_eq_zero hi₁ (Set.indicator_of_notMem hx1 1)
      rw [hzero, integral_zero]
  let F (j : Fin (K + 1)) : Finset ℕ :=
    (Finset.univ.filter (fun i : Fin m => col i = j)).image Fin.val
  have hF_card (j : Fin (K + 1)) : (F j).card = n j := by
    rw [Finset.card_image_of_injective _ Fin.val_injective, hfiber_card j]
  have hterm_zero (P : Finpartition (Finset.univ : Finset (Fin m))) (hnot : ¬ mono P) :
      (θ ^ P.parts.card / rising θ m) *
        (∏ B ∈ P.parts, (((B.card - 1).factorial : ℝ) *
          ∫ x, (∏ i ∈ B, f i x) ∂(ν₀ : Measure E))) = 0 := by
    dsimp only [mono] at hnot
    push Not at hnot
    obtain ⟨B, hBP, i₁, hi₁, i₂, hi₂, hne⟩ := hnot
    have hBne := P.nonempty_of_mem_parts hBP
    have hbi : (∫ x, (∏ i ∈ B, f i x) ∂(ν₀ : Measure E)) = 0 := by
      have hneg : ¬ ∀ i ∈ B, ∀ i' ∈ B, col i = col i' := fun h => hne (h i₁ hi₁ i₂ hi₂)
      rw [hblock_int B hBne]
      simp only [hneg, ↓reduceIte]
    rw [Finset.prod_eq_zero hBP (by rw [hbi, mul_zero]), mul_zero]
  rw [← Finset.sum_subset (Finset.filter_subset (fun P => mono P) Finset.univ)
    (fun P _ hP => hterm_zero P (by simpa using hP))]
  have hrhs_expand :
      (∏ j : Fin (K + 1), rising (θ * (ν₀ : Measure E).real (A j)) (n j)) / rising θ m =
        ∑ Q : ∀ j : Fin (K + 1), Finpartition (F j),
          (∏ j : Fin (K + 1),
            (θ * (ν₀ : Measure E).real (A j)) ^ (Q j).parts.card *
              ∏ B ∈ (Q j).parts, ((B.card - 1).factorial : ℝ)) / rising θ m := by
    rw [← Finset.sum_div]
    congr 1
    simp_rw [← hF_card, ← sum_finpartition_crp_weight]
    exact Fintype.prod_sum _
  rw [hrhs_expand]
  let pullSet (B : Finset ℕ) : Finset (Fin m) := Finset.univ.filter (fun i : Fin m => i.1 ∈ B)
  have hpull_inj : ∀ j, Set.InjOn pullSet {B | B ⊆ F j} := by
    intro j B₁ hB₁ B₂ hB₂ hEq
    ext k
    constructor
    · intro hk
      have hkm : k < m := by
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (hB₁ hk)
        exact i.2
      have : (⟨k, hkm⟩ : Fin m) ∈ pullSet B₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩
      rw [hEq] at this
      exact (Finset.mem_filter.mp this).2
    · intro hk
      have hkm : k < m := by
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (hB₂ hk)
        exact i.2
      have : (⟨k, hkm⟩ : Fin m) ∈ pullSet B₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩
      rw [← hEq] at this
      exact (Finset.mem_filter.mp this).2
  have hpull_card (j : Fin (K + 1)) {B : Finset ℕ} (hBF : B ⊆ F j) :
      (pullSet B).card = B.card := by
    have himg : (pullSet B).image Fin.val = B := by
      ext k
      simp only [Finset.mem_image, pullSet, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact hi
      · intro hk
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (hBF hk)
        exact ⟨i, hk, rfl⟩
    conv_rhs => rw [← himg]
    exact (Finset.card_image_of_injective _ Fin.val_injective).symm
  let combineMono (Q : ∀ j : Fin (K + 1), Finpartition (F j)) :
      Finpartition (Finset.univ : Finset (Fin m)) :=
    { parts := Finset.univ.biUnion fun j => (Q j).parts.image pullSet
      supIndep := by
        rw [Finset.supIndep_iff_pairwiseDisjoint]
        intro B₁ hB₁ B₂ hB₂ hne
        obtain ⟨j₁, _, h1⟩ := Finset.mem_biUnion.mp hB₁
        obtain ⟨j₂, _, h2⟩ := Finset.mem_biUnion.mp hB₂
        obtain ⟨D₁, hD₁, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨D₂, hD₂, rfl⟩ := Finset.mem_image.mp h2
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro i hi1 hi2
        have h1' : i.1 ∈ D₁ := (Finset.mem_filter.mp hi1).2
        have h2' : i.1 ∈ D₂ := (Finset.mem_filter.mp hi2).2
        have hj1 : col i = j₁ := by
          obtain ⟨i', hi', hval⟩ := Finset.mem_image.mp ((Q j₁).le hD₁ h1')
          have : i' = i := Fin.ext hval
          exact this ▸ (Finset.mem_filter.mp hi').2
        have hj2 : col i = j₂ := by
          obtain ⟨i', hi', hval⟩ := Finset.mem_image.mp ((Q j₂).le hD₂ h2')
          have : i' = i := Fin.ext hval
          exact this ▸ (Finset.mem_filter.mp hi').2
        have hjeq : j₁ = j₂ := hj1.symm.trans hj2
        subst hjeq
        have hDne : D₁ ≠ D₂ := fun h => hne (by rw [h])
        exact Finset.disjoint_left.mp ((Q j₁).disjoint hD₁ hD₂ hDne) h1' h2'
      sup_parts := by
        ext i
        rw [Finset.mem_sup]
        simp only [id_eq, Finset.mem_biUnion, Finset.mem_univ, true_and,
          Finset.mem_image, iff_true]
        have hiF : i.1 ∈ F (col i) :=
          Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
        refine ⟨pullSet ((Q (col i)).part i.1),
          ⟨col i, (Q (col i)).part i.1, (Q (col i)).part_mem.mpr hiF, rfl⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Q (col i)).mem_part_self.mpr hiF⟩⟩
      bot_notMem := by
        simp only [Finset.bot_eq_empty, Finset.mem_biUnion, Finset.mem_univ, true_and,
          Finset.mem_image, not_exists, not_and]
        intro j D hD hem
        have hcard := hpull_card j ((Q j).le hD)
        rw [hem, Finset.card_empty] at hcard
        exact ((Q j).nonempty_of_mem_parts hD).card_pos.ne hcard }
  symm
  refine Finset.sum_nbij combineMono ?_ ?_ ?_ ?_
  · intro Q _
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun B hB i₁ hi₁ i₂ hi₂ => ?_⟩
    obtain ⟨j, _, hBj⟩ := Finset.mem_biUnion.mp hB
    obtain ⟨D, hDQ, rfl⟩ := Finset.mem_image.mp hBj
    have hc (i : Fin m) (hi : i ∈ pullSet D) : col i = j := by
      obtain ⟨i', hi', hval⟩ := Finset.mem_image.mp ((Q j).le hDQ (Finset.mem_filter.mp hi).2)
      exact (Fin.ext hval) ▸ (Finset.mem_filter.mp hi').2
    exact (hc i₁ hi₁).trans (hc i₂ hi₂).symm
  · intro Q₁ _ Q₂ _ hEq
    funext j
    apply Finpartition.ext
    ext D
    have hparts := congrArg Finpartition.parts hEq
    have hchar (Q : ∀ j, Finpartition (F j)) (D : Finset ℕ) (hDF : D ⊆ F j) (hDne : D.Nonempty) :
        D ∈ (Q j).parts ↔ pullSet D ∈ (combineMono Q).parts := by
      constructor
      · intro hDQ
        exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, Finset.mem_image_of_mem _ hDQ⟩
      · intro hmem
        obtain ⟨j', _, hmem'⟩ := Finset.mem_biUnion.mp hmem
        obtain ⟨D', hD'Q, hpullEq⟩ := Finset.mem_image.mp hmem'
        obtain ⟨k, hk⟩ := hDne
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (hDF hk)
        have hiD : i ∈ pullSet D := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩
        rw [← hpullEq] at hiD
        obtain ⟨i', hi', hval⟩ := Finset.mem_image.mp ((Q j').le hD'Q (Finset.mem_filter.mp hiD).2)
        have hjEq : j' = j := ((Fin.ext hval) ▸ (Finset.mem_filter.mp hi').2).symm.trans
          (Finset.mem_filter.mp hi).2
        subst hjEq
        have hDEq : D' = D := hpull_inj j' ((Q j').le hD'Q) hDF hpullEq
        exact hDEq ▸ hD'Q
    by_cases hDF : D ⊆ F j
    · by_cases hDne : D.Nonempty
      · rw [hchar Q₁ D hDF hDne, hchar Q₂ D hDF hDne, hparts]
      · rw [Finset.not_nonempty_iff_eq_empty] at hDne
        subst hDne
        exact ⟨fun h => absurd rfl ((Q₁ j).ne_empty h), fun h => absurd rfl ((Q₂ j).ne_empty h)⟩
    · exact ⟨fun h => absurd ((Q₁ j).le h) hDF, fun h => absurd ((Q₂ j).le h) hDF⟩
  · intro P hP
    have hmono : mono P := (Finset.mem_filter.mp hP).2
    let Q : ∀ j : Fin (K + 1), Finpartition (F j) := fun j =>
      { parts := (P.parts.filter fun B => ∀ i ∈ B, col i = j).image (Finset.image Fin.val)
        supIndep := by
          rw [Finset.supIndep_iff_pairwiseDisjoint]
          intro D₁ hD₁ D₂ hD₂ hne
          obtain ⟨B₁, hB₁, rfl⟩ := Finset.mem_image.mp hD₁
          obtain ⟨B₂, hB₂, rfl⟩ := Finset.mem_image.mp hD₂
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro k hk1 hk2
          obtain ⟨i₁, hi₁, rfl⟩ := Finset.mem_image.mp hk1
          obtain ⟨i₂, hi₂, hval⟩ := Finset.mem_image.mp hk2
          exact Finset.disjoint_left.mp
            (P.disjoint (Finset.mem_filter.mp hB₁).1 (Finset.mem_filter.mp hB₂).1
              (fun h => hne (by rw [h]))) hi₁ (Fin.ext hval ▸ hi₂)
        sup_parts := by
          ext k
          rw [Finset.mem_sup]
          simp only [id_eq, Finset.mem_image, Finset.mem_filter, F]
          constructor
          · rintro ⟨_, ⟨B, ⟨_, hBj⟩, rfl⟩, hkB⟩
            obtain ⟨i, hiB, rfl⟩ := Finset.mem_image.mp hkB
            exact ⟨i, ⟨Finset.mem_univ _, hBj i hiB⟩, rfl⟩
          · rintro ⟨i, ⟨_, hci⟩, rfl⟩
            refine ⟨(P.part i).image Fin.val, ⟨P.part i, ⟨P.part_mem.mpr (Finset.mem_univ i),
              fun i' hi' => (hmono _ (P.part_mem.mpr (Finset.mem_univ i)) i' hi' i
                (P.mem_part_self.mpr (Finset.mem_univ i))).trans hci⟩, rfl⟩,
              Finset.mem_image_of_mem _ (P.mem_part_self.mpr (Finset.mem_univ i))⟩
        bot_notMem := by
          simp only [Finset.bot_eq_empty, Finset.mem_image, Finset.image_eq_empty,
            Finset.mem_filter, not_exists, not_and]
          intro B hB hBe
          exact P.ne_empty hB.1 hBe }
    refine ⟨Q, Finset.mem_univ _, ?_⟩
    apply Finpartition.ext
    ext B
    simp only [combineMono, Q, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_filter]
    constructor
    · rintro ⟨j, _, ⟨B', ⟨hB'P, _⟩, rfl⟩, rfl⟩
      convert hB'P using 1
      ext i
      simp only [pullSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Fin.val_inj, exists_eq_right]
    · intro hBP
      obtain ⟨i₀, hi₀⟩ := P.nonempty_of_mem_parts hBP
      refine ⟨col i₀, B.image Fin.val,
        ⟨B, ⟨hBP, fun i hi => hmono B hBP i hi i₀ hi₀⟩, rfl⟩, ?_⟩
      ext i
      simp only [pullSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Fin.val_inj, exists_eq_right]
  · intro Q _
    have hdisj_img : Set.PairwiseDisjoint (Set.univ : Set (Fin (K + 1)))
        (fun j => (Q j).parts.image pullSet) := by
      intro j₁ _ j₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro B h1 h2
      obtain ⟨D₁, hD₁, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨D₂, hD₂, hEq⟩ := Finset.mem_image.mp h2
      obtain ⟨k, hk⟩ := (Q j₁).nonempty_of_mem_parts hD₁
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ((Q j₁).le hD₁ hk)
      have hi1 : i ∈ pullSet D₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩
      rw [← hEq] at hi1
      obtain ⟨i', hi', hval⟩ := Finset.mem_image.mp ((Q j₂).le hD₂ (Finset.mem_filter.mp hi1).2)
      exact hne ((Finset.mem_filter.mp hi).2.symm.trans
        ((Fin.ext hval) ▸ (Finset.mem_filter.mp hi').2))
    have hcard_comb : (combineMono Q).parts.card = ∑ j : Fin (K + 1), (Q j).parts.card := by
      change (Finset.univ.biUnion fun j => (Q j).parts.image pullSet).card = _
      rw [Finset.card_biUnion (fun j₁ _ j₂ _ hne =>
        hdisj_img (Set.mem_univ j₁) (Set.mem_univ j₂) hne)]
      refine Finset.sum_congr rfl fun j _ => ?_
      exact Finset.card_image_of_injOn fun D₁ hD₁ D₂ hD₂ hEq =>
        hpull_inj j ((Q j).le hD₁) ((Q j).le hD₂) hEq
    have hprod_comb :
        (∏ B ∈ (combineMono Q).parts,
          (((B.card - 1).factorial : ℝ) * ∫ x, (∏ i ∈ B, f i x) ∂(ν₀ : Measure E))) =
        ∏ j : Fin (K + 1),
          ((ν₀ : Measure E).real (A j)) ^ (Q j).parts.card *
            ∏ D ∈ (Q j).parts, ((D.card - 1).factorial : ℝ) := by
      change (∏ B ∈ Finset.univ.biUnion fun j => (Q j).parts.image pullSet, _) = _
      rw [Finset.prod_biUnion (fun j₁ _ j₂ _ hne =>
        hdisj_img (Set.mem_univ j₁) (Set.mem_univ j₂) hne)]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [Finset.prod_image (fun D₁ hD₁ D₂ hD₂ hEq =>
        hpull_inj j ((Q j).le hD₁) ((Q j).le hD₂) hEq)]
      have hterm (D : Finset ℕ) (hDQ : D ∈ (Q j).parts) :
          ((((pullSet D).card - 1).factorial : ℝ) *
            ∫ x, (∏ i ∈ pullSet D, f i x) ∂(ν₀ : Measure E)) =
            (ν₀ : Measure E).real (A j) * ((D.card - 1).factorial : ℝ) := by
        rw [hpull_card j ((Q j).le hDQ)]
        have hBne : (pullSet D).Nonempty := by
          rw [← Finset.card_pos, hpull_card j ((Q j).le hDQ)]
          exact ((Q j).nonempty_of_mem_parts hDQ).card_pos
        have hcolD : ∀ i ∈ pullSet D, col i = j := fun i hi => by
          obtain ⟨i', hi', hval⟩ := Finset.mem_image.mp ((Q j).le hDQ (Finset.mem_filter.mp hi).2)
          exact (Fin.ext hval) ▸ (Finset.mem_filter.mp hi').2
        have hmonoD : ∀ i₁ ∈ pullSet D, ∀ i₂ ∈ pullSet D, col i₁ = col i₂ := fun i₁ hi₁ i₂ hi₂ =>
          (hcolD i₁ hi₁).trans (hcolD i₂ hi₂).symm
        rw [hblock_int (pullSet D) hBne]
        split_ifs
        rw [hcolD hBne.choose hBne.choose_spec]
        ring
      rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_const]
    rw [hcard_comb, hprod_comb]
    simp_rw [mul_pow]
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum]
    ring

end CRPCylindricalMoments

/-! ## Ruggiero–Walker fertility-tilted Dirichlet process law -/

section FertilityTiltedDirichletLaw

variable {E : Type*} [MetricSpace E] [CompactSpace E] [MeasurableSpace E] [BorelSpace E]

/-- Source: ruggiero_walker2009_fertility, sec. 1, p. 708, eq. (1.3). -/
noncomputable def pairEval (σ : C(E × E, ℝ)) (μ : ProbabilityMeasure E) : ℝ :=
  ∫ p : E × E, σ p ∂((μ : Measure E).prod (μ : Measure E))

/-- Source: ruggiero_walker2009_fertility, sec. 1, p. 708, eq. (1.3). -/
theorem pairEval_eq_cylEval (σ : C(E × E, ℝ)) (μ : ProbabilityMeasure E) :
    pairEval σ μ = cylEval (fun x : Fin 2 → E => σ (x 0, x 1)) μ := by
  let e : (Fin 2 → E) ≃ᵐ E × E :=
    { toFun := fun x => (x 0, x 1)
      invFun := fun p i => if i = 0 then p.1 else p.2
      left_inv := fun x => by funext i; fin_cases i <;> rfl
      right_inv := fun ⟨a, b⟩ => rfl
      measurable_toFun := (measurable_pi_apply 0).prodMk (measurable_pi_apply 1)
      measurable_invFun := Measurable.of_eval fun i => by
        fin_cases i
        · exact measurable_fst
        · exact measurable_snd }
  have hmp : MeasurePreserving e (Measure.pi fun _ : Fin 2 => (μ : Measure E))
      ((μ : Measure E).prod (μ : Measure E)) := by
    refine ⟨e.measurable, ?_⟩
    have hsym : ((μ : Measure E).prod (μ : Measure E)).map e.symm =
        Measure.pi fun _ : Fin 2 => (μ : Measure E) := by
      symm
      refine Measure.pi_eq fun t ht => ?_
      have hpre : e.symm ⁻¹' Set.univ.pi t = t 0 ×ˢ t 1 := by
        ext ⟨a, b⟩
        simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod, e]
        constructor
        · intro h; exact ⟨by simpa using h 0, by simpa using h 1⟩
        · rintro ⟨ha, hb⟩ i; fin_cases i <;> simpa using ‹_›
      rw [Measure.map_apply e.symm.measurable (MeasurableSet.univ_pi ht), hpre,
        Measure.prod_prod, Fin.prod_univ_two]
    calc (Measure.pi fun _ : Fin 2 => (μ : Measure E)).map e
        = (((μ : Measure E).prod (μ : Measure E)).map e.symm).map e := by rw [hsym]
      _ = ((μ : Measure E).prod (μ : Measure E)).map (e ∘ e.symm) :=
          Measure.map_map e.measurable e.symm.measurable
      _ = (μ : Measure E).prod (μ : Measure E) := by simp [Function.comp_def]
  unfold pairEval cylEval
  exact (hmp.integral_comp' (g := σ)).symm

/-- Source: ruggiero_walker2009_fertility, sec. 1, p. 708, eq. (1.3). -/
theorem continuous_pairEval (σ : C(E × E, ℝ)) : Continuous (pairEval σ) := by
  let φ : C(Fin 2 → E, ℝ) :=
    σ.comp ⟨fun x : Fin 2 → E => (x 0, x 1), (continuous_apply 0).prodMk (continuous_apply 1)⟩
  have heq : pairEval σ = cylEval φ := funext (pairEval_eq_cylEval σ)
  rw [heq]
  exact continuous_cylEval φ

/-- Source: ruggiero_walker2009_fertility, sec. 1, p. 708, eq. (1.3). -/
theorem abs_pairEval_le (σ : C(E × E, ℝ)) (μ : ProbabilityMeasure E) :
    |pairEval σ μ| ≤ ‖σ‖ := by
  rw [pairEval_eq_cylEval]
  exact abs_cylEval_le (norm_nonneg σ) (fun x => by
    rw [← Real.norm_eq_abs]; exact ContinuousMap.norm_coe_le_norm σ (x 0, x 1)) μ

omit [CompactSpace E] [BorelSpace E] in
/-- Source: ruggiero_walker2009_fertility, sec. 1, p. 708, eq. (1.3). -/
theorem pairEval_nonneg {σ : C(E × E, ℝ)} (hσ : ∀ p, 0 ≤ σ p) (μ : ProbabilityMeasure E) :
    0 ≤ pairEval σ μ := by
  unfold pairEval
  exact integral_nonneg hσ

/-- Source: ruggiero_walker2009_fertility, sec. 1, p. 708, eq. (1.3). -/
noncomputable def fertilityPartitionFn (θ : ℝ) (ν₀ : ProbabilityMeasure E) (σ : C(E × E, ℝ)) : ℝ :=
  ∫ μ, Real.exp (pairEval σ μ) ∂dirichletProcessLaw θ ν₀

/-- Source: ruggiero_walker2009_fertility, sec. 1, p. 708, eq. (1.3). -/
theorem integrable_exp_pairEval {θ : ℝ} (hθ : 0 < θ) (ν₀ : ProbabilityMeasure E)
    (σ : C(E × E, ℝ)) :
    Integrable (fun μ => Real.exp (pairEval σ μ)) (dirichletProcessLaw θ ν₀) := by
  let : IsProbabilityMeasure (dirichletProcessLaw θ ν₀) :=
    dirichletProcessLaw_isProbabilityMeasure hθ ν₀
  let : BorelSpace (ProbabilityMeasure E) := probabilityMeasure_borelSpace
  exact (Real.continuous_exp.comp (continuous_pairEval σ)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- Source: ruggiero_walker2009_fertility, sec. 1, p. 708, eq. (1.3). -/
theorem fertilityPartitionFn_pos {θ : ℝ} (hθ : 0 < θ) (ν₀ : ProbabilityMeasure E)
    (σ : C(E × E, ℝ)) :
    0 < fertilityPartitionFn θ ν₀ σ := by
  let : IsProbabilityMeasure (dirichletProcessLaw θ ν₀) :=
    dirichletProcessLaw_isProbabilityMeasure hθ ν₀
  unfold fertilityPartitionFn
  have hlo : ∀ μ : ProbabilityMeasure E, Real.exp (-‖σ‖) ≤ Real.exp (pairEval σ μ) := fun μ =>
    Real.exp_le_exp.mpr (neg_le_of_abs_le (abs_pairEval_le σ μ))
  calc (0 : ℝ) < Real.exp (-‖σ‖) := Real.exp_pos _
    _ = ∫ _, Real.exp (-‖σ‖) ∂dirichletProcessLaw θ ν₀ := by simp
    _ ≤ ∫ μ, Real.exp (pairEval σ μ) ∂dirichletProcessLaw θ ν₀ :=
        integral_mono (integrable_const _) (integrable_exp_pairEval hθ ν₀ σ) hlo

/-- Source: ruggiero_walker2009_fertility, sec. 1, p. 708, eq. (1.3). -/
theorem fertilityPartitionFn_ge_one {θ : ℝ} (hθ : 0 < θ) (ν₀ : ProbabilityMeasure E)
    {σ : C(E × E, ℝ)} (hσ : ∀ p, 0 ≤ σ p) :
    1 ≤ fertilityPartitionFn θ ν₀ σ := by
  let : IsProbabilityMeasure (dirichletProcessLaw θ ν₀) :=
    dirichletProcessLaw_isProbabilityMeasure hθ ν₀
  unfold fertilityPartitionFn
  calc (1 : ℝ) = ∫ _, (1 : ℝ) ∂dirichletProcessLaw θ ν₀ := by simp
    _ ≤ ∫ μ, Real.exp (pairEval σ μ) ∂dirichletProcessLaw θ ν₀ :=
        integral_mono (integrable_const _) (integrable_exp_pairEval hθ ν₀ σ)
          fun μ => Real.one_le_exp (pairEval_nonneg hσ μ)

/-- Source: ruggiero_walker2009_fertility, sec. 1, p. 708, eq. (1.3). -/
theorem fertilityPartitionFn_le_exp {θ : ℝ} (hθ : 0 < θ) (ν₀ : ProbabilityMeasure E)
    (σ : C(E × E, ℝ)) :
    fertilityPartitionFn θ ν₀ σ ≤ Real.exp ‖σ‖ := by
  let : IsProbabilityMeasure (dirichletProcessLaw θ ν₀) :=
    dirichletProcessLaw_isProbabilityMeasure hθ ν₀
  unfold fertilityPartitionFn
  calc (∫ μ, Real.exp (pairEval σ μ) ∂dirichletProcessLaw θ ν₀)
      ≤ ∫ _, Real.exp ‖σ‖ ∂dirichletProcessLaw θ ν₀ :=
        integral_mono (integrable_exp_pairEval hθ ν₀ σ) (integrable_const _)
          fun μ => Real.exp_le_exp.mpr (le_of_abs_le (abs_pairEval_le σ μ))
    _ = Real.exp ‖σ‖ := by simp

/-- Source: ruggiero_walker2009_fertility, sec. 1, p. 708, eq. (1.3). -/
noncomputable def fertilityTiltedDirichletLaw (θ : ℝ) (ν₀ : ProbabilityMeasure E)
    (σ : C(E × E, ℝ)) : Measure (ProbabilityMeasure E) :=
  (ENNReal.ofReal (fertilityPartitionFn θ ν₀ σ))⁻¹ •
    (dirichletProcessLaw θ ν₀).withDensity (fun μ => ENNReal.ofReal (Real.exp (pairEval σ μ)))

/-- Source: ruggiero_walker2009_fertility, sec. 1, p. 708, eq. (1.3). -/
theorem fertilityTiltedDirichletLaw_isProbabilityMeasure {θ : ℝ} (hθ : 0 < θ)
    (ν₀ : ProbabilityMeasure E) (σ : C(E × E, ℝ)) :
    IsProbabilityMeasure (fertilityTiltedDirichletLaw θ ν₀ σ) := by
  let : IsProbabilityMeasure (dirichletProcessLaw θ ν₀) :=
    dirichletProcessLaw_isProbabilityMeasure hθ ν₀
  let : BorelSpace (ProbabilityMeasure E) := probabilityMeasure_borelSpace
  have hZpos : 0 < fertilityPartitionFn θ ν₀ σ := fertilityPartitionFn_pos hθ ν₀ σ
  have hZne0 : ENNReal.ofReal (fertilityPartitionFn θ ν₀ σ) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr hZpos).ne'
  have hZneTop : ENNReal.ofReal (fertilityPartitionFn θ ν₀ σ) ≠ ⊤ := ENNReal.ofReal_ne_top
  refine ⟨?_⟩
  unfold fertilityTiltedDirichletLaw
  rw [Measure.smul_apply, smul_eq_mul, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_exp_pairEval hθ ν₀ σ)
      (Eventually.of_forall fun μ => (Real.exp_pos _).le)]
  exact ENNReal.inv_mul_cancel hZne0 hZneTop

omit [CompactSpace E] [BorelSpace E] in
/-- Source: ruggiero_walker2009_fertility, sec. 1, p. 708, eqs. (1.1), (1.3). -/
theorem fertilityTiltedDirichletLaw_zero {θ : ℝ} (hθ : 0 < θ) (ν₀ : ProbabilityMeasure E) :
    fertilityTiltedDirichletLaw θ ν₀ 0 = dirichletProcessLaw θ ν₀ := by
  let : IsProbabilityMeasure (dirichletProcessLaw θ ν₀) :=
    dirichletProcessLaw_isProbabilityMeasure hθ ν₀
  have hpair0 (μ : ProbabilityMeasure E) : pairEval (0 : C(E × E, ℝ)) μ = 0 := by
    simp [pairEval]
  have hZ : fertilityPartitionFn θ ν₀ 0 = 1 := by
    simp [fertilityPartitionFn, hpair0]
  unfold fertilityTiltedDirichletLaw
  simp_rw [hZ, hpair0, Real.exp_zero, ENNReal.ofReal_one, inv_one, one_smul]
  exact withDensity_one

/-- Source: ruggiero_walker2009_fertility, sec. 1, p. 708, eq. (1.3). -/
theorem integral_fertilityTiltedDirichletLaw {θ : ℝ} (hθ : 0 < θ) (ν₀ : ProbabilityMeasure E)
    (σ : C(E × E, ℝ)) (F : C(ProbabilityMeasure E, ℝ)) :
    (∫ μ, F μ ∂fertilityTiltedDirichletLaw θ ν₀ σ) =
      (fertilityPartitionFn θ ν₀ σ)⁻¹ *
        ∫ μ, F μ * Real.exp (pairEval σ μ) ∂dirichletProcessLaw θ ν₀ := by
  let : IsProbabilityMeasure (dirichletProcessLaw θ ν₀) :=
    dirichletProcessLaw_isProbabilityMeasure hθ ν₀
  let : BorelSpace (ProbabilityMeasure E) := probabilityMeasure_borelSpace
  have hZpos : 0 < fertilityPartitionFn θ ν₀ σ := fertilityPartitionFn_pos hθ ν₀ σ
  have hcont : Continuous (fun μ : ProbabilityMeasure E => Real.exp (pairEval σ μ)) :=
    Real.continuous_exp.comp (continuous_pairEval σ)
  unfold fertilityTiltedDirichletLaw
  rw [integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal hZpos.le]
  congr 1
  rw [integral_withDensity_eq_integral_toReal_smul hcont.measurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun μ => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul, mul_comm]

end FertilityTiltedDirichletLaw

end Rhone.Coalescent

