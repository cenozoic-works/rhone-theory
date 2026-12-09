/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/

module

public import Rhone.Probability.ContinuousPathMoments
public import Rhone.Diffusion.VectorChainLimit

/-!
# Finite-vector continuous path laws from joint compact moments -/

@[expose] public section

namespace Rhone.Diffusion

open MeasureTheory ProbabilityTheory
open scoped NNReal BoundedContinuousFunction

theorem eq_of_vectorPathMonomial_eq
    {ι : Type*} [Fintype ι]
    {P Q : Measure C(ℝ≥0, ι → ℝ)} [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (hP : ∀ᵐ w ∂P, ∀ t : ℝ≥0, w t ∈ cube ι)
    (hQ : ∀ᵐ w ∂Q, ∀ t : ℝ≥0, w t ∈ cube ι)
    (h : ∀ (I : Finset ℝ≥0) (e : ℝ≥0 → ι → ℕ),
      (∫ w, ∏ t ∈ I, ∏ i, Rhone.Probability.clampUnit (w t i) ^ e t i ∂P) =
        ∫ w, ∏ t ∈ I, ∏ i, Rhone.Probability.clampUnit (w t i) ^ e t i ∂Q) :
    P = Q := by
  classical
  let E := C(ℝ≥0, ι → ℝ)
  have hcoem : Measurable (fun (w : E) (t : ℝ≥0) => w t) :=
    Measurable.of_eval fun t => ContinuousMap.measurable_eval t
  have hspace : (inferInstance : MeasurableSpace E) =
      MeasurableSpace.comap (fun (w : E) (t : ℝ≥0) => w t) MeasurableSpace.pi := by
    rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]
    simp_rw [MeasurableSpace.comap_comp]
    change borel E = _
    rw [ContinuousMap.borel_eq_iSup_comap_eval]
    have hb : (inferInstance : MeasurableSpace (ι → ℝ)) = borel (ι → ℝ) :=
      BorelSpace.measurable_eq
    rw [← hb]
    rfl
  have hfinite : ∀ I : Finset ℝ≥0,
      P.map (fun w => I.restrict (fun t => w t)) =
        Q.map (fun w => I.restrict (fun t => w t)) := by
    intro I
    let A := I × ι
    let enc : A → ℝ≥0 := fun a => ((Fintype.equivFin A a).val : ℝ≥0)
    have henc : Function.Injective enc := by
      intro a b hab
      apply (Fintype.equivFin A).injective
      apply Fin.ext
      change ((Fintype.equivFin A a).val : ℝ≥0) =
        ((Fintype.equivFin A b).val : ℝ≥0) at hab
      exact_mod_cast hab
    let J : Finset ℝ≥0 := Finset.univ.image enc
    let eqv : A ≃ J := Equiv.ofBijective
      (fun a => ⟨enc a, Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩⟩)
      ⟨fun a b hab => henc (congrArg Subtype.val hab), by
        intro j
        obtain ⟨a, _, ha⟩ := Finset.mem_image.mp j.property
        exact ⟨a, Subtype.ext ha⟩⟩
    let R : E → (I → ι → ℝ) := fun w t => w t
    let c : (I → ι → ℝ) → (J → Set.Icc (0 : ℝ) 1) := fun y j =>
      Set.projIcc (0 : ℝ) 1 zero_le_one (y (eqv.symm j).1 (eqv.symm j).2)
    let v : (J → Set.Icc (0 : ℝ) 1) → (I → ι → ℝ) := fun z t i => (z (eqv (t,i)) : ℝ)
    have hRm : Measurable R := (Finset.measurable_restrict _).comp hcoem
    have hcm : Measurable c := Measurable.of_eval fun j =>
      continuous_projIcc.measurable.comp
        ((measurable_pi_apply (eqv.symm j).2).comp (measurable_pi_apply (eqv.symm j).1))
    have hvm : Measurable v := Measurable.of_eval fun t => Measurable.of_eval fun i =>
      measurable_subtype_coe.comp (measurable_pi_apply (eqv (t,i)))
    have hvc : ∀ (M : Measure E), (∀ᵐ w ∂M, ∀ t, w t ∈ cube ι) →
        M.map R = (M.map (c ∘ R)).map v := by
      intro M hM
      rw [Measure.map_map hvm (hcm.comp hRm)]
      apply Measure.map_congr
      filter_upwards [hM] with w hw
      funext t i
      change w t i = (Set.projIcc (0 : ℝ) 1 zero_le_one
        (w (eqv.symm (eqv (t,i))).1 (eqv.symm (eqv (t,i))).2) : ℝ)
      simp only [Equiv.symm_apply_apply]
      have ht (j : ι) : w t j ∈ Set.Icc (0 : ℝ) 1 := (hw t) j (Set.mem_univ j)
      rw [Set.projIcc_of_mem _ (ht i)]
    change P.map R = Q.map R
    rw [hvc P hP, hvc Q hQ]
    congr 1
    apply Rhone.Probability.cube_ext_of_monomial
    intro e
    have hmc : Continuous fun z : (J → Set.Icc (0 : ℝ) 1) => ∏ j, (z j : ℝ) ^ e j :=
      continuous_finsetProd _ fun j _ => (continuous_subtype_val.comp (continuous_apply j)).pow _
    rw [integral_map (hcm.comp hRm).aemeasurable hmc.aestronglyMeasurable,
      integral_map (hcm.comp hRm).aemeasurable hmc.aestronglyMeasurable]
    let e' : ℝ≥0 → ι → ℕ := fun t i => if ht : t ∈ I then e (eqv (⟨t,ht⟩,i)) else 0
    have hmon (w : E) : (∏ j, ((c ∘ R) w j : ℝ) ^ e j) =
        ∏ t ∈ I, ∏ i, Rhone.Probability.clampUnit (w t i) ^ e' t i := by
      rw [← Finset.prod_coe_sort I]
      have hpairs : (∏ a : I × ι, Rhone.Probability.clampUnit (w a.1 a.2) ^ e' a.1 a.2) =
          ∏ t : I, ∏ i, Rhone.Probability.clampUnit (w t i) ^ e' t i :=
        Fintype.prod_prod_type (fun a : I × ι =>
          Rhone.Probability.clampUnit (w a.1 a.2) ^ e' a.1 a.2)
      rw [← hpairs]
      symm
      apply Fintype.prod_equiv eqv
      intro a
      simp [e', c, R, Rhone.Probability.clampUnit, a.1.property]
    simp_rw [hmon]
    exact h I e'
  have hprojP := isProjectiveLimit_map (X := fun (t : ℝ≥0) (w : E) => w t) (P := P)
    hcoem.aemeasurable
  have hprojQ := isProjectiveLimit_map (X := fun (t : ℝ≥0) (w : E) => w t) (P := Q)
    hcoem.aemeasurable
  have hfam : (fun I : Finset ℝ≥0 => P.map (fun w => I.restrict (fun t => w t))) =
      fun I => Q.map (fun w => I.restrict (fun t => w t)) := funext hfinite
  rw [hfam] at hprojP
  have hmap := hprojP.unique hprojQ
  ext A hA
  have hA' : MeasurableSet[MeasurableSpace.comap (fun (w : E) (t : ℝ≥0) => w t)
      MeasurableSpace.pi] A := by rw [← hspace]; exact hA
  obtain ⟨B, hB, rfl⟩ := hA'
  rw [← Measure.map_apply hcoem hB, hmap, Measure.map_apply hcoem hB]

end Rhone.Diffusion
