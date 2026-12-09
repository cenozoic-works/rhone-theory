/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.MarkovChain.JumpProcesses.FiniteMeshPathLaw

/-! # Finite meshes for right-locally-constant monotone paths -/

@[expose] public section

namespace Rhone.MarkovChain

open MeasureTheory
open External.RandomTrees.Skorokhod

/-- Source: ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131. -/
theorem exists_finiteMeshPath_of_monotone {T : ℝ} {S : Type*} [PartialOrder S] [Finite S]
    [TopologicalSpace S] (hT : 0 < T) (f : Set.Icc (0 : ℝ) T → S) (hf : Monotone f)
    (hr : ∀ t : Set.Icc (0 : ℝ) T, ∃ ε : ℝ, 0 < ε ∧
      ∀ u : Set.Icc (0 : ℝ) T, t ≤ u → (u : ℝ) < (t : ℝ) + ε → f u = f t) :
    ∃ p : D T S, p ∈ finiteMeshPaths T S ∧ ∀ t, p t = f t := by
  classical
  let U (y : S) : Set ℝ := (fun t : Set.Icc (0 : ℝ) T => (t : ℝ)) '' (f ⁻¹' {y})
  let entry (y : S) := sInf (U y)
  have hbelow (y : S) : BddBelow (U y) := by
    exact ⟨0, fun _ ⟨t, _, ht⟩ => ht ▸ t.property.1⟩
  have hEntry (t : Set.Icc (0 : ℝ) T) :
      ∃ u : Set.Icc (0 : ℝ) T, (u : ℝ) = entry (f t) ∧ u ≤ t ∧ f u = f t := by
    let y := f t
    have hmem : (t : ℝ) ∈ U y := ⟨t, rfl, rfl⟩
    have hne : (U y).Nonempty := ⟨t, hmem⟩
    have h0 : 0 ≤ entry y := le_csInf hne fun _ ⟨v, _, hv⟩ => hv ▸ v.property.1
    have hle : entry y ≤ (t : ℝ) := csInf_le (hbelow y) hmem
    let u : Set.Icc (0 : ℝ) T := ⟨entry y, h0, hle.trans t.property.2⟩
    obtain ⟨ε, hε, he⟩ := hr u
    obtain ⟨v, hv, hvε⟩ := exists_lt_of_csInf_lt hne (lt_add_of_pos_right (entry y) hε)
    obtain ⟨w, hw, rfl⟩ := hv
    exact ⟨u, rfl, hle, (he w (csInf_le (hbelow y) ⟨w, hw, rfl⟩) hvε).symm.trans hw⟩
  let J := ((Set.toFinite (Set.range f)).toFinset.image entry).filter (fun s => 0 < s ∧ s < T)
  let a : Fin J.card → ℝ := J.orderEmbOfFin rfl
  have ha : StrictMono a := (J.orderEmbOfFin rfl).strictMono
  have hb (i : Fin J.card) : 0 < a i ∧ a i < T :=
    (Finset.mem_filter.mp (J.orderEmbOfFin_mem rfl i)).2
  let m := arrivalTimeMesh a hT ha hb
  let z : Fin (J.card + 2) → S := fun i => f (m.val i)
  refine ⟨timeMeshPath m z, Set.mem_iUnion.mpr ⟨_, ⟨⟨m, z⟩, rfl⟩⟩, ?_⟩
  intro t
  obtain ⟨u, hu, hut, hfu⟩ := hEntry t
  have hm : ∃ i, m.val i = u := by
    by_cases h0 : (u : ℝ) = 0
    · exact ⟨0, Subtype.ext (m.property.2.1.trans h0.symm)⟩
    by_cases htop : (u : ℝ) = T
    · exact ⟨Fin.last _, Subtype.ext (m.property.2.2.trans htop.symm)⟩
    have hJ : (u : ℝ) ∈ J := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_image.mpr ⟨f t, ?_, hu.symm⟩,
        lt_of_le_of_ne u.property.1 (Ne.symm h0), lt_of_le_of_ne u.property.2 htop⟩
      simp
    have hRange : (u : ℝ) ∈ Set.range a := by rw [Finset.range_orderEmbOfFin]; exact hJ
    obtain ⟨i, hi⟩ := hRange
    refine ⟨i.castSucc.succ, Subtype.ext ?_⟩
    change horizonTimes T a i.castSucc.succ = (u : ℝ)
    simpa only [horizonTimes, Fin.cases_succ, Fin.lastCases_castSucc] using hi
  obtain ⟨i, hi⟩ := hm
  let L := Finset.univ.filter fun j => m.val j ≤ t
  have hL : L.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi ▸ hut⟩⟩
  let j := L.max' hL
  have hj : m.val j ≤ t := (Finset.mem_filter.mp (Finset.max'_mem L hL)).2
  have hij : i ≤ j := Finset.le_max' L i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi ▸ hut⟩)
  have huj : u ≤ m.val j := hi ▸ m.property.1.monotone hij
  change f (m.val j) = f t
  apply le_antisymm (hf hj)
  exact hfu ▸ hf huj

/-- Source: ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131. -/
noncomputable def finiteMonotonePath {T : ℝ} {S : Type*} [PartialOrder S] [Finite S]
    [TopologicalSpace S] (hT : 0 < T) (f : Set.Icc (0 : ℝ) T → S) (hf : Monotone f)
    (hr : ∀ t : Set.Icc (0 : ℝ) T, ∃ ε : ℝ, 0 < ε ∧
      ∀ u : Set.Icc (0 : ℝ) T, t ≤ u → (u : ℝ) < (t : ℝ) + ε → f u = f t) : D T S :=
  (exists_finiteMeshPath_of_monotone hT f hf hr).choose

/-- Source: ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131. -/
theorem finiteMonotonePath_spec {T : ℝ} {S : Type*} [PartialOrder S] [Finite S]
    [TopologicalSpace S] (hT : 0 < T) (f : Set.Icc (0 : ℝ) T → S) (hf : Monotone f)
    (hr : ∀ t : Set.Icc (0 : ℝ) T, ∃ ε : ℝ, 0 < ε ∧
      ∀ u : Set.Icc (0 : ℝ) T, t ≤ u → (u : ℝ) < (t : ℝ) + ε → f u = f t) :
    finiteMonotonePath hT f hf hr ∈ finiteMeshPaths T S ∧
      ∀ t, finiteMonotonePath hT f hf hr t = f t :=
  (exists_finiteMeshPath_of_monotone hT f hf hr).choose_spec

/-- Source: ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131. -/
theorem measurable_of_finiteMesh_eval {T : ℝ} {S Ω : Type*} [MeasurableSpace Ω]
    [MetricSpace S] [Finite S] [MeasurableSpace S] [BorelSpace S]
    [MeasurableSpace (D T S)] [BorelSpace (D T S)] (hT : 0 ≤ T)
    {X : Ω → D T S} (hX : ∀ ω, X ω ∈ finiteMeshPaths T S)
    (he : ∀ t, Measurable fun ω => X ω t) : Measurable X := by
  intro b hb
  obtain ⟨a, ha, hback⟩ := exists_skorokhodEval_measurableSet hT hb
  have hcode : Measurable (fun ω => skorokhodEvalCoordinates hT (X ω)) :=
    Measurable.of_eval fun i => he (skorokhodEvalTime hT i)
  have hEq : X ⁻¹' b = (fun ω => skorokhodEvalCoordinates hT (X ω)) ⁻¹' a := by
    ext ω
    exact (hback (X ω) (hX ω)).symm
  rw [hEq]
  exact hcode ha

/-- Source: ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131. -/
theorem measurable_pi_of_mem_dependent_finiteMeshPaths {H Ω : Type*} [Countable H]
    [MeasurableSpace Ω] (S : H → Type*) [∀ h, MetricSpace (S h)]
    [∀ h, SecondCountableTopology (S h)] (T : H → ℝ) {f : Ω → ∀ h, D (T h) (S h)}
    (hm : ∀ h, @Measurable Ω (D (T h) (S h)) _ (borel _) (fun ω => f ω h))
    (hf : ∀ ω h, f ω h ∈ finiteMeshPaths (T h) (S h)) :
    @Measurable Ω (∀ h, D (T h) (S h)) _ (borel _) f := by
  let : ∀ h, MeasurableSpace (D (T h) (S h)) := fun _ => borel _
  let : ∀ h, BorelSpace (D (T h) (S h)) := fun _ => ⟨rfl⟩
  let P (h : H) := ↥(finiteMeshPaths (T h) (S h))
  let : ∀ h, TopologicalSpace.SeparableSpace (P h) :=
    fun h => (isSeparable_finiteMeshPaths (T h)).separableSpace
  let : ∀ h, SecondCountableTopology (P h) := fun _ => UniformSpace.secondCountable_of_separable _
  let : MeasurableSpace (∀ h, D (T h) (S h)) := borel _
  let : BorelSpace (∀ h, D (T h) (S h)) := ⟨rfl⟩
  let F (ω : Ω) (h : H) : P h := ⟨f ω h, hf ω h⟩
  have hF : Measurable F := Measurable.of_eval fun h => (hm h).subtype_mk
  have hi : Continuous (fun p : ∀ h, P h => fun h => (p h).val) :=
    continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i)
  exact hi.measurable.comp hF

end Rhone.MarkovChain
