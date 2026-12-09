/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.CanningsAncestral
public import Rhone.MarkovChain.WrightFisherCannings
public import Rhone.MarkovChain.TwoTypeAncestry.CaptureDraws

/-! # The neutral Wright–Fisher ancestral matrix from independent uniform parents -/

@[expose] public section

namespace Rhone.Coalescent

open Finset Function MeasureTheory ProbabilityTheory Rhone.MarkovChain
open scoped ENNReal

variable {α : Type*} [Fintype α] [DecidableEq α]

private noncomputable def wfChildEquiv {N : ℕ} (ω : Fin N → Fin N) :
    Fin N ≃ (wfModel N).Child ω :=
  (Equiv.sigmaFiberEquiv ω).symm.trans (Equiv.sigmaCongrRight (fun _p =>
    Fintype.equivFinOfCardEq (Fintype.card_subtype _)))

private theorem wfChildEquiv_fst {N : ℕ} (ω : Fin N → Fin N) (i : Fin N) :
    (wfChildEquiv ω i).1 = ω i := rfl

private theorem map_uniform_parents {I : Type*} [Fintype I] {N : ℕ} (hN : 0 < N)
    (e : I ↪ Fin N) :
    (Measure.pi (fun _ : Fin N => TwoTypeCapture.uniformParent N hN)).map (fun ω i => ω (e i)) =
      Measure.pi (fun _ : I => TwoTypeCapture.uniformParent N hN) := by
  let u := TwoTypeCapture.uniformParent N hN
  have hind : iIndepFun (fun i : Fin N => fun ω : Fin N → Fin N => ω i)
      (Measure.pi (fun _ : Fin N => u)) :=
    iIndepFun_pi (X := fun _ : Fin N => id) (fun _ => measurable_id.aemeasurable)
  have heval (i : I) : (Measure.pi (fun _ : Fin N => u)).map (fun ω => ω (e i)) = u := by
    rw [show (fun ω : Fin N → Fin N => ω (e i)) = Function.eval (e i) from rfl, Measure.pi_map_eval]
    simp
  have ht := (hind.precomp e.injective).map_fun_eq_pi_map
    (fun i => (measurable_pi_apply (e i)).aemeasurable)
  simpa only [heval] using ht

private theorem wf_full_parent_atom {N : ℕ} (hN : 0 < N) (ω : Fin N → Fin N) :
    (Measure.pi (fun _ : Fin N => TwoTypeCapture.uniformParent N hN)).real {ω} =
      (wfModel N).w ω := by
  rw [measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]
  simp [TwoTypeCapture.uniformParent_singleton, wfModel_weight, one_div]

theorem wfModel_ancestralMatrix_independentParents {N : ℕ} (hN : 0 < N)
    (π σ : Finpartition (univ : Finset α)) (hb : π.parts.card ≤ N) :
    (wfModel N).ancestralMatrix α π σ =
      (Measure.pi (fun _ : {B // B ∈ π.parts} => TwoTypeCapture.uniformParent N hN)).real
        {f | kerPartition (fun i => f (blockOf π i)) = σ} := by
  classical
  let M := wfModel N
  let B := {B // B ∈ π.parts}
  let u := TwoTypeCapture.uniformParent N hN
  let μ : Measure (Fin N → Fin N) := Measure.pi (fun _ : Fin N => u)
  let ν : Measure (B → Fin N) := Measure.pi (fun _ : B => u)
  let A : Set (B → Fin N) := {f | kerPartition (fun i => f (blockOf π i)) = σ}
  have hA : MeasurableSet A := A.to_countable.measurableSet
  have hcard (ω : Fin N → Fin N) :
      (univ.filter fun e : B ↪ M.Child ω => M.parentPartition ω π e = σ).card =
        (univ.filter fun e : B ↪ Fin N =>
          kerPartition (fun i => ω (e (blockOf π i))) = σ).card := by
    let E : (B ↪ Fin N) ≃ (B ↪ M.Child ω) :=
      Equiv.embeddingCongr (Equiv.refl B) (wfChildEquiv ω)
    have hroute (e : B ↪ Fin N) :
        M.parentPartition ω π (E e) = kerPartition (fun i => ω (e (blockOf π i))) := by
      unfold CanningsModel.parentPartition
      congr 1
    rw [← Fintype.card_subtype, ← Fintype.card_subtype]
    symm
    exact Fintype.card_congr (E.subtypeEquiv (fun e => by rw [hroute e]))
  have heq (e : B ↪ Fin N) :
      ∑ ω : Fin N → Fin N, M.w ω *
        (if kerPartition (fun i => ω (e (blockOf π i))) = σ then (1 : ℝ) else 0) =
      ν.real A := by
    have hmeas : Measurable (fun (ω : Fin N → Fin N) (i : B) => ω (e i)) :=
      measurable_pi_iff.2 fun i => measurable_pi_apply (e i)
    have hμ (ω : Fin N → Fin N) : μ.real {ω} = M.w ω := wf_full_parent_atom hN ω
    have hmap : μ.map (fun ω i => ω (e i)) = ν := map_uniform_parents hN e
    rw [← hmap, map_measureReal_apply hmeas hA]
    let F : Finset (Fin N → Fin N) := univ.filter fun ω =>
      kerPartition (fun i => ω (e (blockOf π i))) = σ
    have hF : (F : Set (Fin N → Fin N)) = (fun ω i => ω (e i)) ⁻¹' A := by
      ext ω
      simp [F, A]
    change _ = μ.real ((fun ω i => ω (e i)) ⁻¹' A)
    rw [← hF, ← sum_measureReal_singleton F]
    simp only [F, sum_filter, hμ, mul_ite, mul_one, mul_zero]
  have hden : (N.descFactorial π.parts.card : ℝ) ≠ 0 :=
    CanningsModel.cast_descFactorial_ne_zero hb
  have hsum (ω : Fin N → Fin N) :
      ((univ.filter fun e : B ↪ M.Child ω => M.parentPartition ω π e = σ).card : ℝ) =
        ∑ e : B ↪ Fin N, if kerPartition (fun i => ω (e (blockOf π i))) = σ then 1 else 0 := by
    rw [hcard]
    simp
  let d := (N.descFactorial π.parts.card : ℝ)
  change M.ancestralMatrix α π σ = ν.real A
  calc
    _ = ∑ ω : Fin N → Fin N, (∑ e : B ↪ Fin N, M.w ω *
        (if kerPartition (fun i => ω (e (blockOf π i))) = σ then (1 : ℝ) else 0)) / d := by
      unfold CanningsModel.ancestralMatrix
      apply sum_congr rfl
      intro ω _
      rw [← mul_sum, ← hsum ω]
    _ = _ := by
      rw [← sum_div, sum_comm, sum_congr rfl (fun e _ => heq e)]
      simp only [sum_const, card_univ, nsmul_eq_mul]
      rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_coe,
        mul_comm, mul_div_cancel_right₀ _ hden]

noncomputable def wfIndependentParentEntry (N : ℕ) (π σ : Finpartition (univ : Finset α)) : ℝ :=
  if hN : 0 < N then
    (Measure.pi (fun _ : {B // B ∈ π.parts} => TwoTypeCapture.uniformParent N hN)).real
      {f | kerPartition (fun i => f (blockOf π i)) = σ}
  else 0

theorem wfIndependentParentEntry_eq_ancestralMatrix {N : ℕ} (hN : 0 < N)
    (π σ : Finpartition (univ : Finset α)) (hb : π.parts.card ≤ N) :
    wfIndependentParentEntry N π σ = (wfModel N).ancestralMatrix α π σ := by
  rw [wfIndependentParentEntry, dite_eq_left hN]
  exact (wfModel_ancestralMatrix_independentParents hN π σ hb).symm

end Rhone.Coalescent
