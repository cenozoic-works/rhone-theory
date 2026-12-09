/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.MarkovChain.JumpProcesses.FiniteMeshPathLaw

/-! # Consistent compact path laws determine their joint horizon law -/

@[expose] public section

namespace Rhone.MarkovChain

open Filter Topology TopologicalSpace MeasureTheory
open External.RandomTrees.Skorokhod

/-- Source: ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131. -/
def SameHorizonOverlap {T : ℕ → ℝ} {S : Type*} [TopologicalSpace S]
    (p : ∀ h, D (T h) S) : Prop :=
  ∀ i j, ∀ (t : Set.Icc (0 : ℝ) (T i)) (u : Set.Icc (0 : ℝ) (T j)),
    (t : ℝ) = (u : ℝ) → p i t = p j u

/-- Source: ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131. -/
theorem map_eq_of_horizonOverlap {Ω Ω' S : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MetricSpace S] [Finite S] [MeasurableSpace S] [BorelSpace S]
    (T : ℕ → ℝ) (hT : ∀ h, 0 ≤ T h) (hmono : Monotone T)
    [∀ h, MeasurableSpace (D (T h) S)] [∀ h, BorelSpace (D (T h) S)]
    {μ : Measure Ω} {ν : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {X : Ω → ∀ h, D (T h) S} {Y : Ω' → ∀ h, D (T h) S}
    (hX : ∀ h, Measurable (fun ω => X ω h)) (hY : ∀ h, Measurable (fun ω => Y ω h))
    (hXm : ∀ ω h, X ω h ∈ finiteMeshPaths (T h) S)
    (hYm : ∀ ω h, Y ω h ∈ finiteMeshPaths (T h) S)
    (hXo : ∀ᵐ ω ∂μ, SameHorizonOverlap (X ω)) (hYo : ∀ᵐ ω ∂ν, SameHorizonOverlap (Y ω))
    (hLaw : ∀ h, μ.map (fun ω => X ω h) = ν.map (fun ω => Y ω h)) :
    let : MeasurableSpace (∀ h, D (T h) S) := borel _
    μ.map X = ν.map Y := by
  classical
  let : MeasurableSpace (∀ h, D (T h) S) := borel _
  let : BorelSpace (∀ h, D (T h) S) := ⟨rfl⟩
  let P (h : ℕ) := ↥(finiteMeshPaths (T h) S)
  let : ∀ h, SeparableSpace (P h) := fun h => (isSeparable_finiteMeshPaths (T h)).separableSpace
  let : ∀ h, SecondCountableTopology (P h) := fun _ => UniformSpace.secondCountable_of_separable _
  let X' (ω : Ω) (h : ℕ) : P h := ⟨X ω h, hXm ω h⟩
  let Y' (ω : Ω') (h : ℕ) : P h := ⟨Y ω h, hYm ω h⟩
  have hX' : Measurable X' := Measurable.of_eval fun h => (hX h).subtype_mk
  have hY' : Measurable Y' := Measurable.of_eval fun h => (hY h).subtype_mk
  have hJ : μ.map X' = ν.map Y' := by
    refine IsProjectiveLimit.unique (P := fun I => (ν.map Y').map I.restrict) ?_
      (fun _ => rfl)
    intro I
    change (μ.map X').map I.restrict = (ν.map Y').map I.restrict
    rw [Measure.map_map (Finset.measurable_restrict I) hX',
      Measure.map_map (Finset.measurable_restrict I) hY']
    let C : Set (Set (∀ i : I, P i.val)) :=
      Set.pi Set.univ '' Set.pi Set.univ fun i => {s : Set (P i.val) | MeasurableSet s}
    have hXr := (Finset.measurable_restrict I).comp hX'
    have hYr := (Finset.measurable_restrict I).comp hY'
    refine ext_of_generate_finite C generateFrom_pi.symm isPiSystem_pi ?_ ?_
    · rintro _ ⟨a, ha, rfl⟩
      have ha' (i : I) : MeasurableSet (a i) := ha i (Set.mem_univ i)
      have hBox : MeasurableSet (Set.pi Set.univ a) := MeasurableSet.univ_pi ha'
      have haB (i : I) : ∃ b : Set (D (T i.val) S), MeasurableSet b ∧
          Subtype.val ⁻¹' b = a i := ha' i
      choose b hb hab using haB
      choose c hc hbc using fun (i : I) => exists_skorokhodEval_measurableSet (hT i.val) (hb i)
      let m := I.sup id
      let extend (i : I) (t : Set.Icc (0 : ℝ) (T i.val)) : Set.Icc (0 : ℝ) (T m) :=
        ⟨t.val, t.property.1, t.property.2.trans (hmono (Finset.le_sup (f := id) i.property))⟩
      let read (p : D (T m) S) (i : I) (q : SkorokhodEvalIndex (T i.val)) : S :=
        p (extend i (skorokhodEvalTime (hT i.val) q))
      let B : Set (D (T m) S) := ⋂ i : I, (fun p => read p i) ⁻¹' c i
      have hB : MeasurableSet B := by
        apply MeasurableSet.iInter
        intro i
        exact (Measurable.of_eval fun q =>
          measurable_skorokhod_eval_finite (extend i (skorokhodEvalTime (hT i.val) q))) (hc i)
      have hOverlap (p : ∀ h, D (T h) S) (hp : ∀ h, p h ∈ finiteMeshPaths (T h) S)
          (ho : SameHorizonOverlap p) (i : I) :
          (⟨p i.val, hp i.val⟩ : P i.val) ∈ a i ↔ read (p m) i ∈ c i := by
        have hread : read (p m) i = skorokhodEvalCoordinates (hT i.val) (p i.val) := by
          funext q
          exact ho m i.val _ _ rfl
        rw [hread, hbc i (p i.val) (hp i.val), ← hab i]
        rfl
      have hPreX : (I.restrict ∘ X') ⁻¹' Set.pi Set.univ a =ᵐ[μ] (fun ω => X ω m) ⁻¹' B :=
        hXo.mono fun ω ho => propext (by
          simp only [Set.mem_preimage, Function.comp_apply, Set.mem_univ_pi, B, Set.mem_iInter,
            Finset.restrict]
          exact forall_congr' fun i => hOverlap (X ω) (hXm ω) ho i)
      have hPreY : (I.restrict ∘ Y') ⁻¹' Set.pi Set.univ a =ᵐ[ν] (fun ω => Y ω m) ⁻¹' B :=
        hYo.mono fun ω ho => propext (by
          simp only [Set.mem_preimage, Function.comp_apply, Set.mem_univ_pi, B, Set.mem_iInter,
            Finset.restrict]
          exact forall_congr' fun i => hOverlap (Y ω) (hYm ω) ho i)
      rw [Measure.map_apply hXr hBox, Measure.map_apply hYr hBox, measure_congr hPreX,
        measure_congr hPreY, ← Measure.map_apply (hX m) hB, ← Measure.map_apply (hY m) hB, hLaw m]
    · rw [Measure.map_apply hXr MeasurableSet.univ, Measure.map_apply hYr MeasurableSet.univ]
      simp
  let incl (p : ∀ h, P h) (h : ℕ) : D (T h) S := (p h).val
  have hIncl : Measurable incl :=
    (continuous_pi fun h => continuous_subtype_val.comp (continuous_apply h)).measurable
  change μ.map (incl ∘ X') = ν.map (incl ∘ Y')
  rw [← Measure.map_map hIncl hX', hJ, Measure.map_map hIncl hY']

end Rhone.MarkovChain
