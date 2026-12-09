/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Rhone.Diffusion.WrightFisher.BoundaryNoReturn
public import Rhone.Diffusion.WrightFisher.Mutation.BoundaryOccupation
public import Rhone.Diffusion.WrightFisher.Selection.MutationReflection

/-!
# Positive-time support including critical mutation entrance from boundaries

Source: durrett2008, 7.33, pp. 295–296. -/

@[expose] public section
namespace Rhone.Diffusion
open MeasureTheory Filter Topology Set
open scoped NNReal

/-- Source: durrett2008, 7.33, pp. 295–296. -/
theorem IsWrightFisherSelectionMutationDiffusionLaw.positive_time_lower_support_ae
    {s theta1 theta2 x : ℝ} {P : Measure C(ℝ≥0, ℝ)}
    (hP : IsWrightFisherSelectionMutationDiffusionLaw s theta1 theta2 x P)
    (h1 : 1 ≤ theta1) (h2 : 0 ≤ theta2) :
    ∀ᵐ w ∂P, ∀ t : ℝ≥0, 0 < t → 0 < w t := by
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq ℝ≥0
  have hNR : ∀ᵐ w ∂P, ∀ n : ℕ, 0 < w (u n) →
      ∀ t : ℝ≥0, u n ≤ t → 0 < w t :=
    ae_all_iff.mpr fun n => hP.lower_positive_no_return_ae h1 h2 (u n)
  have hOcc := hP.lower_boundary_occupation_zero_ae (zero_lt_one.trans_le h1) h2
  filter_upwards [hP.mem, hNR, hOcc] with w hmem hnr hocc
  intro t ht
  by_contra hn
  have hwt : w t = 0 := le_antisymm (not_lt.mp hn) (hmem t).1
  have hseqzero (n : ℕ) (hnt : u n < t) : w (u n) = 0 := by
    have hnot : ¬0 < w (u n) := by
      intro hp
      have hh := hnr n hp t hnt.le
      rw [hwt] at hh
      exact (lt_irrefl (0 : ℝ)) hh
    exact le_antisymm (not_lt.mp hnot) (hmem _).1
  have hclosed : IsClosed (Ici t ∪ {v : ℝ≥0 | w v = 0}) :=
    isClosed_Ici.union (isClosed_eq w.continuous continuous_const)
  have hsub : range u ⊆ Ici t ∪ {v : ℝ≥0 | w v = 0} := by
    rintro _ ⟨n, rfl⟩
    by_cases hnt : t ≤ u n
    · exact Or.inl hnt
    · exact Or.inr (hseqzero n (lt_of_not_ge hnt))
  have hzero (v : ℝ≥0) (hvt : v < t) : w v = 0 := by
    have hh : v ∈ Ici t ∪ {v : ℝ≥0 | w v = 0} :=
      closure_minimal hsub hclosed (by rw [hu.closure_range]; exact mem_univ v)
    rcases hh with hh | hh
    · exact False.elim ((not_le_of_gt hvt) hh)
    · exact hh
  have hOeq : (∫ v in (0 : ℝ)..(t : ℝ),
      ({0} : Set ℝ).indicator (fun _ => (1 : ℝ)) (w v.toNNReal)) = (t : ℝ) := by
    calc
      _ = ∫ _v in (0 : ℝ)..(t : ℝ), (1 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro v hv
        rw [uIcc_of_le t.coe_nonneg] at hv
        have hvt : v.toNNReal ≤ t := by
          apply NNReal.coe_le_coe.mp
          rw [Real.coe_toNNReal _ hv.1]
          exact hv.2
        have he : w v.toNNReal = 0 := by
          by_cases hlt : v.toNNReal < t
          · exact hzero _ hlt
          · have heq : v.toNNReal = t := le_antisymm hvt (not_lt.mp hlt)
            simpa only [heq] using hwt
        simp [he]
      _ = (t : ℝ) := by simp
  have ho := hocc t
  rw [hOeq] at ho
  exact (ne_of_gt (NNReal.coe_pos.mpr ht)) ho

/-- Source: durrett2008, 7.33, pp. 295–296. -/
theorem IsWrightFisherSelectionMutationDiffusionLaw.positive_time_upper_support_ae
    {s theta1 theta2 x : ℝ} {P : Measure C(ℝ≥0, ℝ)}
    (hP : IsWrightFisherSelectionMutationDiffusionLaw s theta1 theta2 x P)
    (h1 : 0 ≤ theta1) (h2 : 1 ≤ theta2) :
    ∀ᵐ w ∂P, ∀ t : ℝ≥0, 0 < t → w t < 1 := by
  have hr := hP.reflect.positive_time_lower_support_ae h2 h1
  have hap := ae_of_ae_map continuous_wfSMReflectPath.measurable.aemeasurable hr
  filter_upwards [hap] with w hw
  intro t ht
  have hh := hw t ht
  change 0 < 1-w t at hh
  linarith

/-- Source: durrett2008, 7.33, pp. 295–296. -/
theorem IsWrightFisherSelectionMutationDiffusionLaw.positive_time_interior_ae
    {s theta1 theta2 x : ℝ} {P : Measure C(ℝ≥0, ℝ)}
    (hP : IsWrightFisherSelectionMutationDiffusionLaw s theta1 theta2 x P)
    (h1 : 1 ≤ theta1) (h2 : 1 ≤ theta2) :
    ∀ᵐ w ∂P, ∀ t : ℝ≥0, 0 < t → w t ∈ Set.Ioo (0 : ℝ) 1 := by
  filter_upwards [hP.positive_time_lower_support_ae h1 (zero_le_one.trans h2),
    hP.positive_time_upper_support_ae (zero_le_one.trans h1) h2] with w hw0 hw1
  exact fun t ht => ⟨hw0 t ht, hw1 t ht⟩

end Rhone.Diffusion
