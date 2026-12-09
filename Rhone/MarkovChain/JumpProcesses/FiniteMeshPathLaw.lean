/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Rhone.MarkovChain.PathConvergence.JointHorizonPath
public import Rhone.Probability.Skorokhod.Evaluation

/-! # Evaluation determines Borel laws of finite-mesh paths -/

@[expose] public section

namespace Rhone.MarkovChain

open Filter Topology MeasureTheory
open External.RandomTrees.Skorokhod

/-- Source: ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131. -/
abbrev SkorokhodEvalIndex (T : ℝ) := Option {q : ℚ // (q : ℝ) ∈ Set.Icc (0 : ℝ) T}

/-- Source: ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131. -/
def skorokhodEvalTime {T : ℝ} (hT : 0 ≤ T) : SkorokhodEvalIndex T → Set.Icc (0 : ℝ) T
  | none => ⟨T, hT, le_rfl⟩
  | some q => ⟨q.val, q.property⟩

/-- Source: ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131. -/
def skorokhodEvalCoordinates {T : ℝ} {S : Type*} [TopologicalSpace S] (hT : 0 ≤ T)
    (f : D T S) (i : SkorokhodEvalIndex T) : S :=
  f (skorokhodEvalTime hT i)

/-- Source: ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131. -/
theorem measurable_skorokhodEvalCoordinates {T : ℝ} {S : Type*} [MetricSpace S] [Finite S]
    [MeasurableSpace S] [MeasurableSpace (D T S)] [OpensMeasurableSpace (D T S)] (hT : 0 ≤ T) :
    Measurable (skorokhodEvalCoordinates (S := S) hT) :=
  Measurable.of_eval fun i => measurable_skorokhod_eval_finite (skorokhodEvalTime hT i)

/-- Source: ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131. -/
theorem injective_skorokhodEvalCoordinates {T : ℝ} {S : Type*} [MetricSpace S]
    [DiscreteTopology S] (hT : 0 ≤ T) :
    Function.Injective (skorokhodEvalCoordinates (S := S) hT) := by
  intro f g h
  apply External.RandomTrees.Skorokhod.ext
  intro t
  rcases t.property.2.lt_or_eq with ht | ht
  · obtain ⟨ε, hε, hf⟩ := exists_skorokhod_right_eq_on_interval f t
    obtain ⟨δ, hδ, hg⟩ := exists_skorokhod_right_eq_on_interval g t
    have hr : (t : ℝ) < min T (min ((t : ℝ) + ε) ((t : ℝ) + δ)) :=
      lt_min ht (lt_min (lt_add_of_pos_right _ hε) (lt_add_of_pos_right _ hδ))
    obtain ⟨q, hq, hq'⟩ := exists_rat_btwn hr
    have hq0 : (0 : ℝ) ≤ q := t.property.1.trans hq.le
    have hqT : (q : ℝ) ≤ T := hq'.le.trans (min_le_left _ _)
    let i : SkorokhodEvalIndex T := some ⟨q, hq0, hqT⟩
    have hqε : (q : ℝ) < (t : ℝ) + ε :=
      hq'.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hqδ : (q : ℝ) < (t : ℝ) + δ :=
      hq'.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    exact (hf (skorokhodEvalTime hT i) hq hqε).symm.trans
      ((congrFun h i).trans (hg (skorokhodEvalTime hT i) hq hqδ))
  · have hEq : t = skorokhodEvalTime hT none := Subtype.ext ht
    rw [hEq]
    exact congrFun h none

private theorem strictTimeMesh_standardBorel (n : ℕ) (T : ℝ) :
    StandardBorelSpace (StrictTimeMesh n T) := by
  have : PolishSpace (Set.Icc (0 : ℝ) T) := isClosed_Icc.polishSpace
  let X := Fin (n + 2) → Set.Icc (0 : ℝ) T
  have hmono : MeasurableSet {a : X | StrictMono a} := by
    have hEq : {a : X | StrictMono a} =
        ⋂ i : Fin (n + 2), ⋂ j : Fin (n + 2), ⋂ _ : i < j, {a : X | a i < a j} := by
      ext a
      simp [StrictMono]
    rw [hEq]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
      MeasurableSet.iInter fun _ =>
        (isOpen_lt (continuous_apply i) (continuous_apply j)).measurableSet
  have h0 : MeasurableSet {a : X | (a 0 : ℝ) = 0} :=
    measurableSet_eq_fun (measurable_subtype_coe.comp (measurable_pi_apply _)) measurable_const
  have hT : MeasurableSet {a : X | (a (Fin.last (n + 1)) : ℝ) = T} :=
    measurableSet_eq_fun (measurable_subtype_coe.comp (measurable_pi_apply _)) measurable_const
  exact (hmono.inter (h0.inter hT)).standardBorel

private theorem analyticSet_eval_finiteMesh_inter {T : ℝ} {S : Type*} [MetricSpace S]
    [Finite S] [MeasurableSpace S] [BorelSpace S]
    [MeasurableSpace (D T S)] [BorelSpace (D T S)] (hT : 0 ≤ T)
    {b : Set (D T S)} (hb : MeasurableSet b) :
    AnalyticSet (skorokhodEvalCoordinates hT '' (finiteMeshPaths T S ∩ b)) := by
  let E := skorokhodEvalCoordinates (S := S) hT
  let P (n : ℕ) := StrictTimeMesh n T × (Fin (n + 2) → S)
  let f (n : ℕ) (p : P n) := timeMeshPath p.1 p.2
  have hEq : E '' (finiteMeshPaths T S ∩ b) = ⋃ n : ℕ, (E ∘ f n) '' ((f n) ⁻¹' b) := by
    ext v
    constructor
    · rintro ⟨p, ⟨hp, hpb⟩, rfl⟩
      obtain ⟨n, q, rfl⟩ := Set.mem_iUnion.mp hp
      exact Set.mem_iUnion.mpr ⟨n, ⟨q, hpb, rfl⟩⟩
    · intro hv
      obtain ⟨n, q, hb, rfl⟩ := Set.mem_iUnion.mp hv
      exact ⟨f n q, ⟨Set.mem_iUnion.mpr ⟨n, ⟨q, rfl⟩⟩, hb⟩, rfl⟩
  rw [hEq]
  apply AnalyticSet.iUnion
  intro n
  have : StandardBorelSpace (StrictTimeMesh n T) := strictTimeMesh_standardBorel n T
  have : PolishSpace S := inferInstance
  have hm : Measurable (f n) := continuous_timeMeshPath.measurable
  exact (hm hb).analyticSet_image ((measurable_skorokhodEvalCoordinates hT).comp hm)

/-- Source: ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131. -/
theorem exists_skorokhodEval_measurableSet {T : ℝ} {S : Type*} [MetricSpace S] [Finite S]
    [MeasurableSpace S] [BorelSpace S] [MeasurableSpace (D T S)] [BorelSpace (D T S)]
    (hT : 0 ≤ T) {b : Set (D T S)} (hb : MeasurableSet b) :
    ∃ a : Set (SkorokhodEvalIndex T → S), MeasurableSet a ∧
      ∀ p ∈ finiteMeshPaths T S, skorokhodEvalCoordinates hT p ∈ a ↔ p ∈ b := by
  let E := skorokhodEvalCoordinates (S := S) hT
  have hInj := injective_skorokhodEvalCoordinates (S := S) hT
  let G := E '' (finiteMeshPaths T S ∩ b)
  let B := E '' (finiteMeshPaths T S ∩ bᶜ)
  have hG : AnalyticSet G := analyticSet_eval_finiteMesh_inter hT hb
  have hB : AnalyticSet B := analyticSet_eval_finiteMesh_inter hT hb.compl
  have hd : Disjoint G B := by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨p, ⟨_, hp⟩, rfl⟩ ⟨q, ⟨_, hq⟩, he⟩
    exact hq (hInj he ▸ hp)
  obtain ⟨a, hsub, hdisj, ha⟩ := hG.measurablySeparable hB hd
  have hback (p : D T S) (hp : p ∈ finiteMeshPaths T S) : p ∈ E ⁻¹' a ↔ p ∈ b := by
    constructor
    · intro he
      by_contra hn
      exact Set.disjoint_left.mp hdisj ⟨p, ⟨hp, hn⟩, rfl⟩ he
    · intro he
      exact hsub ⟨p, ⟨hp, he⟩, rfl⟩
  exact ⟨a, ha, hback⟩

/-- Source: ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131. -/
theorem measure_eq_of_skorokhodEvalCoordinates {T : ℝ} {S : Type*} [MetricSpace S]
    [Finite S] [MeasurableSpace S] [BorelSpace S]
    [MeasurableSpace (D T S)] [BorelSpace (D T S)] (hT : 0 ≤ T)
    {μ ν : Measure (D T S)} (hμ : ∀ᵐ p ∂μ, p ∈ finiteMeshPaths T S)
    (hν : ∀ᵐ p ∂ν, p ∈ finiteMeshPaths T S)
    (hEval : μ.map (skorokhodEvalCoordinates hT) = ν.map (skorokhodEvalCoordinates hT)) :
    μ = ν := by
  let E := skorokhodEvalCoordinates (S := S) hT
  have hE : Measurable E := measurable_skorokhodEvalCoordinates (S := S) hT
  refine Measure.ext fun b hb => ?_
  obtain ⟨a, ha, hback⟩ := exists_skorokhodEval_measurableSet hT hb
  have hμEq : E ⁻¹' a =ᵐ[μ] b := hμ.mono fun p hp => propext (hback p hp)
  have hνEq : E ⁻¹' a =ᵐ[ν] b := hν.mono fun p hp => propext (hback p hp)
  rw [← measure_congr hμEq, ← Measure.map_apply hE ha, hEval, Measure.map_apply hE ha]
  exact measure_congr hνEq

/-- Source: ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131. -/
theorem measure_eq_of_skorokhodEvalMarginals {T : ℝ} {S : Type*} [MetricSpace S]
    [Finite S] [MeasurableSpace S] [BorelSpace S]
    [MeasurableSpace (D T S)] [BorelSpace (D T S)] (hT : 0 ≤ T)
    {μ ν : Measure (D T S)} [IsFiniteMeasure ν]
    (hμ : ∀ᵐ p ∂μ, p ∈ finiteMeshPaths T S) (hν : ∀ᵐ p ∂ν, p ∈ finiteMeshPaths T S)
    (hEval : ∀ I : Finset (SkorokhodEvalIndex T),
      μ.map (fun (p : D T S) (i : I) => p (skorokhodEvalTime hT i.val)) =
        ν.map (fun (p : D T S) (i : I) => p (skorokhodEvalTime hT i.val))) : μ = ν := by
  apply measure_eq_of_skorokhodEvalCoordinates hT hμ hν
  let E := skorokhodEvalCoordinates (S := S) hT
  have hE : Measurable E := measurable_skorokhodEvalCoordinates (S := S) hT
  refine IsProjectiveLimit.unique (P := fun I => (ν.map E).map I.restrict) ?_ (fun _ => rfl)
  intro I
  change (μ.map E).map I.restrict = (ν.map E).map I.restrict
  rw [Measure.map_map (Finset.measurable_restrict I) hE,
    Measure.map_map (Finset.measurable_restrict I) hE]
  exact hEval I

/-- Source: ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131. -/
theorem map_eq_of_skorokhodEvalMarginals {T : ℝ} {S Ω Ω' : Type*} [MetricSpace S]
    [Finite S] [MeasurableSpace S] [BorelSpace S] [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MeasurableSpace (D T S)] [BorelSpace (D T S)] (hT : 0 ≤ T)
    {μ : Measure Ω} {ν : Measure Ω'} [IsFiniteMeasure ν]
    {X : Ω → D T S} {Y : Ω' → D T S} (hX : Measurable X) (hY : Measurable Y)
    (hμ : ∀ᵐ p ∂μ, X p ∈ finiteMeshPaths T S) (hν : ∀ᵐ p ∂ν, Y p ∈ finiteMeshPaths T S)
    (hEval : ∀ I : Finset (SkorokhodEvalIndex T),
      μ.map (fun p (i : I) => X p (skorokhodEvalTime hT i.val)) =
        ν.map (fun p (i : I) => Y p (skorokhodEvalTime hT i.val))) : μ.map X = ν.map Y := by
  let E := skorokhodEvalCoordinates (S := S) hT
  have hE : Measurable E := measurable_skorokhodEvalCoordinates (S := S) hT
  have hXY : μ.map (E ∘ X) = ν.map (E ∘ Y) := by
    refine IsProjectiveLimit.unique (P := fun I => (ν.map (E ∘ Y)).map I.restrict) ?_
      (fun _ => rfl)
    intro I
    change (μ.map (E ∘ X)).map I.restrict = (ν.map (E ∘ Y)).map I.restrict
    rw [Measure.map_map (Finset.measurable_restrict I) (hE.comp hX),
      Measure.map_map (Finset.measurable_restrict I) (hE.comp hY)]
    exact hEval I
  refine Measure.ext fun b hb => ?_
  obtain ⟨a, ha, hback⟩ := exists_skorokhodEval_measurableSet hT hb
  have hμEq : (E ∘ X) ⁻¹' a =ᵐ[μ] X ⁻¹' b := hμ.mono fun p hp => propext (hback (X p) hp)
  have hνEq : (E ∘ Y) ⁻¹' a =ᵐ[ν] Y ⁻¹' b := hν.mono fun p hp => propext (hback (Y p) hp)
  rw [Measure.map_apply hX hb, Measure.map_apply hY hb, ← measure_congr hμEq,
    ← Measure.map_apply (hE.comp hX) ha, hXY, Measure.map_apply (hE.comp hY) ha]
  exact measure_congr hνEq

/-- Source: ethier_kurtz1986, ch. 3, sec. 5, pp. 116–131. -/
theorem map_eq_of_skorokhodOrderedEvalMarginals {T : ℝ} {S Ω Ω' : Type*} [MetricSpace S]
    [Finite S] [MeasurableSpace S] [BorelSpace S] [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MeasurableSpace (D T S)] [BorelSpace (D T S)] (hT : 0 ≤ T)
    {μ : Measure Ω} {ν : Measure Ω'} [IsFiniteMeasure ν]
    {X : Ω → D T S} {Y : Ω' → D T S} (hX : Measurable X) (hY : Measurable Y)
    (hμ : ∀ᵐ p ∂μ, X p ∈ finiteMeshPaths T S) (hν : ∀ᵐ p ∂ν, Y p ∈ finiteMeshPaths T S)
    (hEval : ∀ (k : ℕ) (t : Fin k → Set.Icc (0 : ℝ) T), StrictMono t →
      μ.map (fun p i => X p (t i)) = ν.map (fun p i => Y p (t i))) :
    μ.map X = ν.map Y := by
  classical
  apply map_eq_of_skorokhodEvalMarginals hT hX hY hμ hν
  intro I
  let J := I.image (skorokhodEvalTime hT)
  let e : Fin J.card ≃o J := J.orderIsoOfFin rfl
  let t (i : Fin J.card) : Set.Icc (0 : ℝ) T := (e i).val
  have ht : StrictMono t := fun _ _ h => e.strictMono h
  let j (i : I) : J := ⟨skorokhodEvalTime hT i.val, Finset.mem_image.mpr ⟨i.val, i.property, rfl⟩⟩
  let π (a : Fin J.card → S) (i : I) : S := a (e.symm (j i))
  have hπ : Measurable π := Measurable.of_eval fun _ => measurable_pi_apply _
  have hcoord (p : D T S) :
      (fun (i : I) => p (skorokhodEvalTime hT i.val)) = π (fun i => p (t i)) := by
    funext i
    change p (skorokhodEvalTime hT i.val) = p (e (e.symm (j i))).val
    rw [e.apply_symm_apply]
  have hXt : Measurable (fun p i => X p (t i)) :=
    Measurable.of_eval fun i => (measurable_skorokhod_eval_finite (t i)).comp hX
  have hYt : Measurable (fun p i => Y p (t i)) :=
    Measurable.of_eval fun i => (measurable_skorokhod_eval_finite (t i)).comp hY
  have hXcoord : (fun p (i : I) => X p (skorokhodEvalTime hT i.val)) =
      π ∘ (fun p i => X p (t i)) := funext fun p => hcoord (X p)
  have hYcoord : (fun p (i : I) => Y p (skorokhodEvalTime hT i.val)) =
      π ∘ (fun p i => Y p (t i)) := funext fun p => hcoord (Y p)
  rw [hXcoord, hYcoord, ← Measure.map_map hπ hXt, ← Measure.map_map hπ hYt, hEval _ t ht]

end Rhone.MarkovChain
