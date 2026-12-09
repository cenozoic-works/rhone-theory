/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Probability.Skorokhod.HalfLineJ1Equivalence
public import Rhone.MarkovChain.PathConvergence.HalfLineRateChain
public import Mathlib.Topology.Metrizable.Uniformity

/-! # A compatible metric for the averaged half-line J1 topology -/

@[expose] public section

namespace Rhone.MarkovChain
open External.RandomTrees.Skorokhod Filter Topology MeasureTheory
open scoped NNReal ENNReal Uniformity

@[instance_reducible]
noncomputable def averagedHalfLineUniformity (E : Type*) [MetricSpace E] :
    UniformSpace (HalfLineCadlag E) :=
  ⨅ n : ℕ, UniformSpace.comap (fun p : HalfLineCadlag E => p.restrict (windowEnd n))
    (averagedStoppedPseudoMetric (E := E) (windowEnd_pos n).le).toUniformSpace

theorem averagedHalfLineUniformity_toTopology (E : Type*) [MetricSpace E] :
    (averagedHalfLineUniformity E).toTopologicalSpace = averagedHalfLineTopology E := by
  rw [averagedHalfLineUniformity, UniformSpace.toTopologicalSpace_iInf]
  rfl

theorem averagedHalfLineUniformity_countable (E : Type*) [MetricSpace E] :
    (𝓤[averagedHalfLineUniformity E]).IsCountablyGenerated := by
  rw [averagedHalfLineUniformity, iInf_uniformity]
  let J (n : ℕ) := UniformSpace.comap (fun p : HalfLineCadlag E => p.restrict (windowEnd n))
    (averagedStoppedPseudoMetric (E := E) (windowEnd_pos n).le).toUniformSpace
  change (⨅ n : ℕ, 𝓤[J n]).IsCountablyGenerated
  let inst (n : ℕ) : (𝓤[J n]).IsCountablyGenerated := by
    let M := averagedStoppedPseudoMetric (E := E) (windowEnd_pos n).le
    let hM : (𝓤[M.toUniformSpace]).IsCountablyGenerated :=
      isCountablyGenerated_of_seq ⟨_, (@Metric.uniformity_basis_dist_inv_nat_succ
        (D (windowEnd n) E) M).eq_iInf⟩
    exact @Filter.comap.isCountablyGenerated _ _ _ hM _
  exact @Filter.iInf.isCountablyGenerated _ _ _ _ inst

@[instance_reducible]
noncomputable def averagedHalfLineMetric (E : Type*) [MetricSpace E] :
    MetricSpace (HalfLineCadlag E) := by
  let : UniformSpace (HalfLineCadlag E) := averagedHalfLineUniformity E
  let : (𝓤 (HalfLineCadlag E)).IsCountablyGenerated := averagedHalfLineUniformity_countable E
  let h0 : @T0Space (HalfLineCadlag E) (averagedHalfLineUniformity E).toTopologicalSpace := by
    rw [averagedHalfLineUniformity_toTopology]
    let : TopologicalSpace (HalfLineCadlag E) := averagedHalfLineTopology E
    let : T2Space (HalfLineCadlag E) := t2Space_averagedHalfLineTopology E
    infer_instance
  exact @UniformSpace.metricSpace (HalfLineCadlag E) _ _ h0

theorem averagedHalfLineMetric_topology (E : Type*) [MetricSpace E] :
    (averagedHalfLineMetric E).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace =
      averagedHalfLineTopology E :=
  averagedHalfLineUniformity_toTopology E

theorem averagedStoppedDist_le_mul_of_uniformBound {E : Type*} [MetricSpace E]
    {H ε : ℝ} (hH : 0 ≤ H) (he : 0 ≤ ε) {p q : D H E}
    (h : ∀ t, dist (p t) (q t) ≤ ε) :
    averagedStoppedDist hH p q ≤ H * ε := by
  have hi : costIntegral hH p q ≤ ∫⁻ _ : ℝ in Set.Icc 0 H, ENNReal.ofReal ε := by
    apply lintegral_mono
    intro r
    apply ENNReal.ofReal_le_ofReal
    apply (min_le_right _ _).trans
    let a := cutoffOfReal hH r
    have hne : Nonempty (Set.Icc (0 : ℝ) H) := ⟨a⟩
    exact (dist_le_iSup_dist (stopAt p a) (stopAt q a)).trans
      (ciSup_le fun t => h (min t a))
  rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero,
    ← ENNReal.ofReal_mul he] at hi
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hi).trans_eq
    ((ENNReal.toReal_ofReal (mul_nonneg he hH)).trans (mul_comm _ _))

theorem exists_horizon_for_averagedHalfLineMetric {E : Type*} [MetricSpace E] {ε : ℝ}
    (he : 0 < ε) :
    ∃ H : ℝ≥0, 0 < H ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ p q : HalfLineCadlag E,
      (∀ t ≤ H, dist (p.val t) (q.val t) ≤ δ) →
      @dist _ (averagedHalfLineMetric E).toDist p q < ε := by
  have hm : {z : HalfLineCadlag E × HalfLineCadlag E |
      @dist _ (averagedHalfLineMetric E).toDist z.1 z.2 < ε} ∈
      𝓤[averagedHalfLineUniformity E] :=
    @Metric.dist_mem_uniformity _ (averagedHalfLineMetric E).toPseudoMetricSpace ε he
  rw [averagedHalfLineUniformity, iInf_uniformity] at hm
  obtain ⟨I,hI,V,hV,hIV⟩ := Filter.mem_iInf.mp hm
  classical
  let K := hI.toFinset.sup id
  let H : ℝ≥0 := ⟨windowEnd K, (windowEnd_pos K).le⟩
  have hpH : 0 < H := windowEnd_pos K
  have hV' (j : I) : ∃ d : ℝ, 0 < d ∧
      ∀ p q : HalfLineCadlag E,
        averagedStoppedDist (windowEnd_pos j).le (p.restrict (windowEnd j))
          (q.restrict (windowEnd j)) < d → (p,q) ∈ V j := by
    have h := hV j
    rw [uniformity_comap, Filter.mem_comap] at h
    obtain ⟨U,hU,hUv⟩ := h
    let M := averagedStoppedPseudoMetric (E := E) (windowEnd_pos j).le
    obtain ⟨d,hd,hdU⟩ := (@Metric.uniformity_basis_dist _ M).mem_iff.mp hU
    exact ⟨d,hd,fun p q h => hUv (hdU h)⟩
  choose d hd hdd using hV'
  let : Fintype I := hI.fintype
  have hpos : ∀ᶠ b in 𝓝[>] (0 : ℝ), 0 < b := self_mem_nhdsWithin
  have hsmall : ∀ᶠ b in 𝓝[>] (0 : ℝ), ∀ j : I, b < d j :=
    eventually_all.mpr fun j => nhdsWithin_le_nhds (gt_mem_nhds (hd j))
  obtain ⟨b,hb,hbig⟩ := (hpos.and hsmall).exists
  refine ⟨H,hpH,b / (2 * (H : ℝ)),by positivity,?_⟩
  intro p q hpq
  change (p,q) ∈ {z : HalfLineCadlag E × HalfLineCadlag E |
      @dist _ (averagedHalfLineMetric E).toDist z.1 z.2 < ε}
  rw [hIV, Set.mem_iInter]
  intro j
  apply hdd j
  have hHj : windowEnd j ≤ (H : ℝ) := by
    have hjK : (j : ℕ) ≤ K := Finset.le_sup (f := id) (hI.mem_toFinset.mpr j.property)
    exact add_le_add_left (by exact_mod_cast hjK) _
  have he' := averagedStoppedDist_le_mul_of_uniformBound (windowEnd_pos j).le
    (show 0 ≤ b / (2 * (H : ℝ)) by positivity)
    (p := p.restrict (windowEnd j)) (q := q.restrict (windowEnd j))
    (fun t => hpq ⟨t,t.property.1⟩ (t.property.2.trans hHj))
  have hHpos : 0 < (H : ℝ) := hpH
  calc
    _ ≤ windowEnd j * (b / (2 * (H : ℝ))) := he'
    _ ≤ (H : ℝ) * (b / (2 * (H : ℝ))) := mul_le_mul_of_nonneg_right hHj (by positivity)
    _ = b / 2 := by field_simp
    _ < d j := by linarith [hbig j]

end Rhone.MarkovChain
