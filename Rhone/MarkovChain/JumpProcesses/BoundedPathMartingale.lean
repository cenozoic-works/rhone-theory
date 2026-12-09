/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.MarkovChain.JumpProcesses.BoundedForwardEquation
public import Mathlib.MeasureTheory.Constructions.Cylinders

/-! # Markov transitions forced by deterministic-time martingale identities -/

@[expose] public section

open MeasureTheory MeasureTheory.Measure ProbabilityTheory
open scoped NNReal

namespace Rhone.MarkovChain

variable {S : Type*} [MeasurableSpace S]

@[instance_reducible]
def kernelPathPast (s : ℝ≥0) : MeasurableSpace (ℝ≥0 → S) :=
  ⨆ u : {u : ℝ≥0 // u ≤ s}, (inferInstance : MeasurableSpace S).comap
    (fun ω : ℝ≥0 → S ↦ ω u.1)

theorem kernelPathPast_le (s : ℝ≥0) :
    kernelPathPast (S := S) s ≤ (inferInstance : MeasurableSpace (ℝ≥0 → S)) := by
  apply iSup_le
  intro u
  exact (measurable_pi_apply u.1).comap_le

theorem measurable_eval_kernelPathPast {s u : ℝ≥0} (h : u ≤ s) :
    Measurable[kernelPathPast (S := S) s] (fun ω : ℝ≥0 → S ↦ ω u) := by
  apply Measurable.of_comap_le
  unfold kernelPathPast
  exact le_iSup (fun v : {v : ℝ≥0 // v ≤ s} ↦
    (inferInstance : MeasurableSpace S).comap (fun ω : ℝ≥0 → S ↦ ω v.1)) ⟨u, h⟩

theorem kernelPathPast_mono {s t : ℝ≥0} (h : s ≤ t) :
    kernelPathPast (S := S) s ≤ kernelPathPast (S := S) t := by
  unfold kernelPathPast
  refine iSup_le fun u ↦ ?_
  exact le_iSup (fun v : {v : ℝ≥0 // v ≤ t} ↦
    (inferInstance : MeasurableSpace S).comap (fun ω : ℝ≥0 → S ↦ ω v.1)) ⟨u.1, u.2.trans h⟩

def BoundedTestedMartingale (K : Kernel S S) (L : Measure (ℝ≥0 → S)) : Prop :=
  ∀ (s t : ℝ≥0) (B : Set (ℝ≥0 → S)), MeasurableSet[kernelPathPast (S := S) s] B →
    ∀ (f : S → ℝ), Measurable f → (∃ C : ℝ, ∀ x, |f x| ≤ C) →
      IntervalIntegrable
        (fun u : ℝ ↦ ∫ ω in B, unitJumpDrift K f (ω (s + u.toNNReal)) ∂L) volume 0 t ∧
      ((∫ ω in B, f (ω (s + t)) ∂L) - (∫ ω in B, f (ω s) ∂L) =
        ∫ u in (0 : ℝ)..(t : ℝ), ∫ ω in B, unitJumpDrift K f (ω (s + u.toNNReal)) ∂L)

def BoundedPathMartingale (K : Kernel S S) (L : Measure (ℝ≥0 → S)) : Prop :=
  ∀ (s : ℝ≥0) (B : Set (ℝ≥0 → S)), MeasurableSet[kernelPathPast (S := S) s] B →
    BoundedForwardEquation K (fun t ↦ (L.restrict B).map (fun ω ↦ ω (s + t)))

theorem boundedPathMartingale_of_tested (K : Kernel S S) [IsMarkovKernel K]
    (L : Measure (ℝ≥0 → S)) (h : BoundedTestedMartingale K L) :
    BoundedPathMartingale K L := by
  intro s B hB f hf hC a t
  have hBa : MeasurableSet[kernelPathPast (S := S) (s + a)] B :=
    kernelPathPast_mono (le_add_right le_rfl) B hB
  have hmap (u : ℝ≥0) (g : S → ℝ) (hg : Measurable g) :
      (∫ y, g y ∂(L.restrict B).map (fun ω ↦ ω (s + u))) =
        ∫ ω in B, g (ω (s + u)) ∂L :=
    integral_map (measurable_pi_apply _).aemeasurable hg.aestronglyMeasurable
  simp_rw [hmap _ _ hf, hmap _ _ (measurable_unitJumpDrift K hf), ← add_assoc]
  exact h (s + a) t B hBa f hf hC

theorem boundedPathMartingale_transition (K : Kernel S S) [IsMarkovKernel K]
    (L : Measure (ℝ≥0 → S)) [IsProbabilityMeasure L] (hL : BoundedPathMartingale K L)
    (s t : ℝ≥0) {B : Set (ℝ≥0 → S)} (hB : MeasurableSet[kernelPathPast (S := S) s] B) :
    (L.restrict B).map (fun ω ↦ ω (s + t)) =
      poissonizedKernel K t ∘ₘ (L.restrict B).map (fun ω ↦ ω s) := by
  let P (u : ℝ≥0) := (L.restrict B).map (fun ω ↦ ω (s + u))
  let m := (L.restrict B).map (fun ω ↦ ω s)
  let Q (u : ℝ≥0) := poissonizedKernel K u ∘ₘ m
  let _ : ∀ u, IsFiniteMeasure (P u) := fun _ ↦ inferInstanceAs (IsFiniteMeasure ((L.restrict B).map _))
  let _ : IsFiniteMeasure m := inferInstanceAs (IsFiniteMeasure ((L.restrict B).map _))
  let _ : ∀ u, IsFiniteMeasure (Q u) := fun _ ↦ inferInstanceAs (IsFiniteMeasure (poissonizedKernel K _ ∘ₘ m))
  have hm (u : ℝ≥0) : P u Set.univ ≤ 1 := by
    dsimp [P]
    rw [Measure.map_apply (measurable_pi_apply _) MeasurableSet.univ, Set.preimage_univ]
    exact (Measure.restrict_le_self (s := B) (μ := L) Set.univ).trans_eq measure_univ
  have hmq (u : ℝ≥0) : Q u Set.univ ≤ 1 := by
    rw [show Q u = poissonizedKernel K u ∘ₘ m from rfl, Measure.comp_apply_univ]
    simpa only [P, m, add_zero] using hm 0
  have h0 : P 0 = Q 0 := by
    simp [P, Q, m]
  exact boundedForwardEquation_unique K P Q (hL s B hB)
    (boundedForwardEquation_poissonized K m) hm hmq h0 t

private theorem measurableSet_box_kernelPathPast (I : Finset ℝ≥0) (A : ℝ≥0 → Set S)
    (hA : ∀ i, MeasurableSet (A i)) (s : ℝ≥0) (hle : ∀ i ∈ I, i ≤ s) :
    MeasurableSet[kernelPathPast (S := S) s] ((I : Set ℝ≥0).pi A) := by
  rw [show (I : Set ℝ≥0).pi A = ⋂ i : I, (fun ω : ℝ≥0 → S ↦ ω i.1) ⁻¹' A i.1 by
    ext ω; simp]
  exact MeasurableSet.iInter fun i ↦ (measurable_eval_kernelPathPast (hle _ i.2)) (hA _)

set_option maxHeartbeats 600000 in
theorem boundedPathMartingale_unique (K : Kernel S S) [IsMarkovKernel K]
    (L M : Measure (ℝ≥0 → S)) [IsProbabilityMeasure L] [IsProbabilityMeasure M]
    (hL : BoundedPathMartingale K L) (hM : BoundedPathMartingale K M)
    (h0 : L.map (fun ω ↦ ω 0) = M.map (fun ω ↦ ω 0)) : L = M := by
  classical
  have hb (I : Finset ℝ≥0) (A : ℝ≥0 → Set S) (hA : ∀ i, MeasurableSet (A i)) :
      L ((I : Set ℝ≥0).pi A) = M ((I : Set ℝ≥0).pi A) := by
    induction I using Finset.induction_on_max generalizing A with
    | empty => simp
    | insert a I hlo ih =>
      let B := (I : Set ℝ≥0).pi A
      let s := if h : I.Nonempty then I.max' h else 0
      have hle (i : ℝ≥0) (hi : i ∈ I) : i ≤ s := by
        rw [show s = I.max' ⟨i, hi⟩ by simp [s, show I.Nonempty from ⟨i, hi⟩]]
        exact I.le_max' _ hi
      have hsa : s ≤ a := by
        by_cases h : I.Nonempty
        · simpa only [s, dite_eq_left h] using (hlo _ (I.max'_mem h)).le
        · simp [s, h]
      have hB : MeasurableSet[kernelPathPast (S := S) s] B :=
        measurableSet_box_kernelPathPast I A hA s hle
      have hm : (L.restrict B).map (fun ω ↦ ω s) = (M.restrict B).map (fun ω ↦ ω s) := by
        by_cases h : I.Nonempty
        · have hsm : s ∈ I := by simpa only [s, dite_eq_left h] using I.max'_mem h
          ext U hU
          let A' : ℝ≥0 → Set S := fun i ↦ if i = s then A i ∩ U else A i
          have hA' (i : ℝ≥0) : MeasurableSet (A' i) := by
            by_cases hi : i = s <;> simp [A', hi, hA, hU]
          have he : (fun ω : ℝ≥0 → S ↦ ω s) ⁻¹' U ∩ B = (I : Set ℝ≥0).pi A' := by
            ext ω
            constructor
            · rintro ⟨hU', hB'⟩ i hi
              by_cases hs : i = s
              · subst i
                exact by simpa [A'] using And.intro (hB' _ hi) hU'
              · simpa [A', hs] using hB' i hi
            · intro h'
              have hss : ω s ∈ A s ∩ U := by simpa [A'] using h' s hsm
              refine ⟨hss.2, fun i hi ↦ ?_⟩
              by_cases hs : i = s
              · simpa [hs] using hss.1
              · simpa [A', hs] using h' i hi
          rw [Measure.map_apply (measurable_pi_apply s) hU,
            Measure.map_apply (measurable_pi_apply s) hU,
            Measure.restrict_apply ((measurable_pi_apply s) hU),
            Measure.restrict_apply ((measurable_pi_apply s) hU), he]
          exact ih A' hA'
        · have hn : I = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
          simpa [B, hn, s, h] using h0
      have ha : s + (a - s) = a := by
        rw [add_comm, tsub_add_cancel_of_le hsa]
      have heval : (L.restrict B).map (fun ω ↦ ω a) = (M.restrict B).map (fun ω ↦ ω a) := by
        have hl := boundedPathMartingale_transition K L hL s (a - s) hB
        have hmr := boundedPathMartingale_transition K M hM s (a - s) hB
        rw [ha] at hl hmr
        rw [hl, hmr, hm]
      have hx : ((insert a I : Finset ℝ≥0) : Set ℝ≥0).pi A =
          (fun ω : ℝ≥0 → S ↦ ω a) ⁻¹' A a ∩ B := by
        ext ω
        simp [B, Set.mem_pi]
      rw [hx]
      have h := congrArg (fun m : Measure S ↦ m (A a)) heval
      rw [Measure.map_apply (measurable_pi_apply a) (hA a),
        Measure.map_apply (measurable_pi_apply a) (hA a),
        Measure.restrict_apply ((measurable_pi_apply a) (hA a)),
        Measure.restrict_apply ((measurable_pi_apply a) (hA a))] at h
      exact h
  ext A hA
  refine MeasurableSpace.induction_on_inter generateFrom_squareCylinders.symm
    (isPiSystem_squareCylinders (fun _ ↦ MeasurableSpace.isPiSystem_measurableSet) (by simp)) (by simp)
    ?_ ?_ ?_ A hA
  · rintro _ ⟨I, D, hD, rfl⟩
    exact hb I D (fun u ↦ hD u (Set.mem_univ _))
  · intro B hB h
    rw [measure_compl hB (measure_ne_top _ _), measure_compl hB (measure_ne_top _ _), h,
      measure_univ, measure_univ]
  · intro f hdisj hf h
    simp_rw [measure_iUnion hdisj hf, h]

end Rhone.MarkovChain
