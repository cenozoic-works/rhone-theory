/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.TwoTypeAncestry.Augmented.BackwardChain

/-! # The independent fixed-word table agrees with a candidate row -/

@[expose] public section

namespace Rhone.MarkovChain.TwoTypeAugmented

open MeasureTheory ProbabilityTheory TwoTypeCapture
open scoped ENNReal

def finiteParentOfDraw {l h : ℕ} (d : Draw l h) : Fin l ⊕ Fin h :=
  if d.1 then Sum.inr d.2.2 else Sum.inl d.2.1

theorem parentOfDraw_eq_finiteParentOfDraw {l h : ℕ} (d : Draw l h) :
    parentOfDraw d = Sum.map Fin.val Fin.val (finiteParentOfDraw d) := by
  obtain ⟨b, dl, dh⟩ := d
  cases b <;> rfl

private theorem map_drawLaw_finiteParentOfDraw {l h : ℕ} (hl : 0 < l) (hh : 0 < h)
    (p : unitInterval) :
    (drawLaw hl hh p).map finiteParentOfDraw =
      ENNReal.ofReal (p : ℝ) • highParentIdentity (l := l) hh +
        ENNReal.ofReal (1 - (p : ℝ)) • lowParentIdentity (h := h) hl := by
  classical
  have hD : Measurable (finiteParentOfDraw : Draw l h → Fin l ⊕ Fin h) := measurable_of_countable _
  have hset (s : Set (Fin l ⊕ Fin h)) : MeasurableSet s := by
    rw [measurableSet_sum_iff]
    exact ⟨MeasurableSet.of_discrete, MeasurableSet.of_discrete⟩
  ext s hs
  have hpre : finiteParentOfDraw ⁻¹' s =
      ((({true} : Set Bool) ×ˢ (Set.univ ×ˢ (Sum.inr ⁻¹' s))) ∪
        (({false} : Set Bool) ×ˢ ((Sum.inl ⁻¹' s) ×ˢ Set.univ))) := by
    ext ⟨b, a, c⟩
    cases b <;> simp [finiteParentOfDraw]
  let T : Set (Draw l h) := ({true} : Set Bool) ×ˢ (Set.univ ×ˢ (Sum.inr ⁻¹' s))
  let F : Set (Draw l h) := ({false} : Set Bool) ×ˢ ((Sum.inl ⁻¹' s) ×ˢ Set.univ)
  have hdis : Disjoint T F := by
    exact Set.disjoint_left.2 fun _ hT hF => by
      have ht : _ = true := hT.1
      have hf : _ = false := hF.1
      exact Bool.noConfusion (ht.symm.trans hf)
  have hF : MeasurableSet F :=
    (measurableSet_singleton _).prod ((measurable_inl hs).prod MeasurableSet.univ)
  rw [Measure.map_apply hD hs, hpre]
  change drawLaw hl hh p (T ∪ F) = _
  rw [measure_union hdis hF]
  simp only [T, F, drawLaw, Measure.prod_prod, measure_univ, one_mul, mul_one,
    Measure.add_apply, Measure.smul_apply, smul_eq_mul, highParentIdentity, lowParentIdentity]
  rw [Measure.map_apply measurable_inl hs, Measure.map_apply measurable_inr hs]
  have hc₁ : bernoulliMeasure true false p {true} = ENNReal.ofReal (p : ℝ) := by
    rw [bernoulliMeasure_apply_of_mem_of_notMem p (measurableSet_singleton true)
      (by simp) (by simp)]
    exact ENNReal.ofReal_coe_nnreal.symm
  have hc₀ : bernoulliMeasure true false p {false} = ENNReal.ofReal (1 - (p : ℝ)) := by
    rw [bernoulliMeasure_apply_of_notMem_of_mem p (measurableSet_singleton false)
      (by simp) (by simp)]
    have he (z : unitInterval) : (unitInterval.toNNReal z : ℝ≥0∞) = ENNReal.ofReal (z : ℝ) :=
      ENNReal.ofReal_coe_nnreal.symm
    rw [he, unitInterval.coe_symm_eq]
  rw [hc₁, hc₀]
  rfl

variable {N : ℕ} {α : Type*} [Fintype α] [DecidableEq α]

noncomputable def oneRowTableLaw {I : Type*} [Fintype I] {l h : ℕ}
    (hl : 0 < l) (hh : 0 < h) (pL pH : unitInterval) :
    Measure (I → Draw l h × Draw l h) :=
  Measure.pi fun _ : I => (drawLaw hl hh pL).prod (drawLaw hl hh pH)

def chooseRowParent {l h : ℕ} (d : Draw l h × Draw l h) (b : Bool) : Fin l ⊕ Fin h :=
  finiteParentOfDraw (if b then d.2 else d.1)

theorem oneRowTableLaw_map_assignments {I : Type*} [Fintype I]
    (hN : 0 < N) (j : Fin (N + 1)) (hj₀ : 0 < j.val) (hjN : j.val < N) (w ρ ε : ℝ)
    (hw : 0 ≤ w) (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) (hε : ε ∈ Set.Icc (0 : ℝ) 1)
    (x : TwoTypeLineageState N α) (u : {B // B ∈ x.partition.parts} ↪ I) :
    (oneRowTableLaw (I := I) (Nat.sub_pos_of_lt hjN) hj₀
      (posteriorHigh j hw hρ hε false) (posteriorHigh j hw hρ hε true)).map
      (fun d B => chooseRowParent (d (u B)) (decide (B.val ∈ x.highBlocks))) =
      parentAssignments hN w ρ ε hw hρ hε j x := by
  classical
  let L := drawLaw (Nat.sub_pos_of_lt hjN) hj₀ (posteriorHigh j hw hρ hε false)
  let H := drawLaw (Nat.sub_pos_of_lt hjN) hj₀ (posteriorHigh j hw hρ hε true)
  let K := L.prod H
  let μ := Measure.pi (fun _ : I => K)
  let B := {B // B ∈ x.partition.parts}
  let f (b : B) (d : Draw (N - j.val) j.val × Draw (N - j.val) j.val) :=
    chooseRowParent d (decide (b.val ∈ x.highBlocks))
  have hf (b : B) : Measurable (f b) := measurable_of_countable _
  have hL : IsProbabilityMeasure L := inferInstance
  have hH : IsProbabilityMeasure H := inferInstance
  have hK : IsProbabilityMeasure K := inferInstance
  have hi : iIndepFun (fun i : I => fun d : I → Draw _ _ × Draw _ _ => d i) μ :=
    iIndepFun_pi (X := fun _ : I => id) (fun _ => measurable_id.aemeasurable)
  have hr := (hi.precomp u.injective).comp f hf
  have hmeas (b : B) : AEMeasurable (fun d => f b (d (u b))) μ :=
    ((hf b).comp (measurable_pi_apply (u b))).aemeasurable
  change μ.map (fun d b => f b (d (u b))) = _
  rw [hr.map_fun_eq_pi_map hmeas]
  unfold parentAssignments
  congr 1
  funext b
  have heval : μ.map (fun d => d (u b)) = K := by
    unfold μ
    rw [show (fun d : I → Draw _ _ × Draw _ _ => d (u b)) = Function.eval (u b) from rfl,
      Measure.pi_map_eval]
    simp
  have hmarg : μ.map (fun d => f b (d (u b))) = K.map (f b) := by
    calc
      _ = (μ.map (fun d => d (u b))).map (f b) :=
        (Measure.map_map (hf b) (measurable_pi_apply (u b))).symm
      _ = _ := congrArg (Measure.map (f b)) heval
  change μ.map (fun d => f b (d (u b))) = _
  rw [hmarg, blockParentMeasure, dite_eq_right hj₀.ne', dite_eq_right hjN.ne]
  by_cases hbit : b.val ∈ x.highBlocks
  · have hsnd : K.map Prod.snd = H := measurePreserving_snd.map_eq
    change K.map (f b) = _
    have he : f b = finiteParentOfDraw ∘ Prod.snd := by
      funext d
      simp [f, chooseRowParent, hbit]
    rw [he, ← Measure.map_map (measurable_of_countable _) measurable_snd, hsnd]
    simpa only [hbit, decide_true] using map_drawLaw_finiteParentOfDraw
      (Nat.sub_pos_of_lt hjN) hj₀ (posteriorHigh j hw hρ hε true)
  · have hfst : K.map Prod.fst = L := measurePreserving_fst.map_eq
    change K.map (f b) = _
    have he : f b = finiteParentOfDraw ∘ Prod.fst := by
      funext d
      simp [f, chooseRowParent, hbit]
    rw [he, ← Measure.map_map (measurable_of_countable _) measurable_fst, hfst]
    simpa only [hbit, decide_false] using map_drawLaw_finiteParentOfDraw
      (Nat.sub_pos_of_lt hjN) hj₀ (posteriorHigh j hw hρ hε false)

end Rhone.MarkovChain.TwoTypeAugmented
