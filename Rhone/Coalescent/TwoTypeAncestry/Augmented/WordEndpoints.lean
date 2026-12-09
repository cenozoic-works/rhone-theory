/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.TwoTypeAncestry.Augmented.Quiet
public import Rhone.Coalescent.TwoTypeAncestry.Augmented.WordState
public import Rhone.Coalescent.Xi.MultiBlockMergerRecognition

/-! # Exact initial and final quiet states for the typed parent table -/

@[expose] public section

namespace Rhone.MarkovChain.TwoTypeAugmented

open Finset Function MeasureTheory ProbabilityTheory Rhone.Coalescent
  TwoTypeCapture TwoTypeLineageState

variable {N : ℕ} {α : Type*} [Fintype α] [DecidableEq α] {b : ℕ}

def initialRetained (hb : b ≤ N) (i : Fin b) : ParentId (0 : Fin (N + 1)) :=
  Sum.inl (Fin.castLE hb i)

theorem stateOfRetained_initial (π : Finpartition (univ : Finset α))
    (e : {B // B ∈ π.parts} ≃ Fin b) (hb : b ≤ N) :
    stateOfRetained (quiet (N := N) π) e 0 (initialRetained hb) = quiet π := by
  have hc : (stateOfRetained (quiet (N := N) π) e 0 (initialRetained hb)).count = 0 := rfl
  rw [eq_quiet_of_count_eq_zero _ hc]
  congr 1
  have hp := assignmentOutput_partition (0 : Fin (N + 1)) (quiet (N := N) π)
    (fun B => initialRetained hb (e B))
  change (assignmentOutput 0 (quiet (N := N) π) (fun B => initialRetained hb (e B))).partition = π
  rw [hp]
  change (kerPartition fun i => initialRetained hb (e (blockOf π i))) = π
  apply kerPartition_blockOf_of_injective
    (fun B : {B // B ∈ π.parts} => initialRetained hb (e B))
  intro B C h
  apply e.injective
  have he : Fin.castLE hb (e B) = Fin.castLE hb (e C) := Sum.inl.inj h
  exact Fin.ext (congrArg (fun i : Fin N => i.val) he)

noncomputable def retainedFinal (k : Fin (N + 1)) (u : Fin b → ParentId k)
    (q : Fin b → Fin N) (i : Fin b) : ParentId (0 : Fin (N + 1)) :=
  Sum.inl (q (representative u i))

theorem stateOfRetained_final (x₀ : TwoTypeLineageState N α)
    (e : {B // B ∈ x₀.partition.parts} ≃ Fin b) (k : Fin (N + 1))
    (u : Fin b → ParentId k) (q : Fin b → Fin N) :
    stateOfRetained x₀ e 0 (retainedFinal k u q) =
      assignmentOutput 0 (stateOfRetained x₀ e k u)
        (fun B => Sum.inl (q (retainedBlockRepresentative x₀ e k u B))) := by
  apply assignmentOutput_congr_labels
  funext i
  change (Sum.inl (q (representative u (e (blockOf x₀.partition i)))) :
      ParentId (0 : Fin (N + 1))) =
    Sum.inl (q (retainedBlockRepresentative x₀ e k u
      (blockOf (stateOfRetained x₀ e k u).partition i)))
  exact congrArg (fun v => Sum.inl (q v))
    (retainedBlockRepresentative_spec x₀ e k u i).symm

theorem retainedFinal_map_conditionalRow (hN : 0 < N)
    (x₀ : TwoTypeLineageState N α) (e : {B // B ∈ x₀.partition.parts} ≃ Fin b)
    (k : Fin (N + 1)) (u : Fin b → ParentId k)
    (w ρ ε : ℝ) (hw : 0 ≤ w) (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) (hε : ε ∈ Set.Icc (0 : ℝ) 1) :
    (Measure.pi (fun _ : Fin b => uniformParent N hN)).map
      (fun q => stateOfRetained x₀ e 0 (retainedFinal k u q)) =
      conditionalRow hN w ρ ε hw hρ hε 0 (stateOfRetained x₀ e k u) := by
  let x := stateOfRetained x₀ e k u
  let rep := retainedBlockRepresentative x₀ e k u
  let U := uniformParent N hN
  let ν : Measure (Fin b → Fin N) := Measure.pi (fun _ : Fin b => U)
  let G (q : Fin b → Fin N) (B : {B // B ∈ x.partition.parts}) : Fin N := q (rep B)
  let F (f : {B // B ∈ x.partition.parts} → Fin N) (B : {B // B ∈ x.partition.parts}) :
      ParentId (0 : Fin (N + 1)) := Sum.inl (f B)
  have hG : ν.map G = Measure.pi (fun _ : {B // B ∈ x.partition.parts} => U) := by
    have hind : iIndepFun (fun i : Fin b => fun q : Fin b → Fin N => q i) ν :=
      iIndepFun_pi (X := fun _ : Fin b => id) (fun _ => measurable_id.aemeasurable)
    have heval (B : {B // B ∈ x.partition.parts}) : ν.map (fun q => q (rep B)) = U := by
      change (Measure.pi (fun _ : Fin b => U)).map (Function.eval (rep B)) = U
      rw [Measure.pi_map_eval]
      simp [U]
    have ht := (hind.precomp (retainedBlockRepresentative_injective x₀ e k u)).map_fun_eq_pi_map
      (fun B => (measurable_pi_apply (rep B)).aemeasurable)
    simpa only [heval] using ht
  have he : (fun q => stateOfRetained x₀ e 0 (retainedFinal k u q)) =
      (assignmentOutput 0 x ∘ F) ∘ G := funext (stateOfRetained_final x₀ e k u)
  rw [he, ← Measure.map_map (measurable_of_countable _) (measurable_of_countable _), hG,
    ← Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
  change _ = (parentAssignments hN w ρ ε hw hρ hε 0 x).map (assignmentOutput 0 x)
  rw [parentAssignments_zero]

end Rhone.MarkovChain.TwoTypeAugmented
