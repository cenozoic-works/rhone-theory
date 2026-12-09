module
public import Rhone.MarkovChain.Structured.StructuredMoranCompactFDD
public import Rhone.MarkovChain.JumpProcesses.UncappedJumpHoldProjectivity
public import Rhone.External.RandomTrees.Skorokhod.Basic
public import Mathlib.Topology.Metrizable.Uniformity
public import Mathlib.Data.ZMod.Basic

@[expose] public section
noncomputable section

open MeasureTheory Filter Topology Finset Set
open scoped NNReal

namespace Rhone.Probability.StructuredMoranProductProcess

theorem compact_realize_projections {E I : Type*} [TopologicalSpace E] [CompactSpace E]
    {Y : I→Type*} [∀ i, TopologicalSpace (Y i)] [∀ i, T2Space (Y i)]
    (f : ∀ i, E→Y i) (hf : ∀ i, Continuous (f i)) (v : ∀ i, Y i)
    (hv : ∀ u : Finset I, ∃ a : ℕ→E, ∀ i ∈ u,
      Tendsto (f i ∘ a) atTop (𝓝 (v i))) :
    ∃ a, ∀ i, f i a = v i := by
  let C (i : I) := {a | f i a = v i}
  have hC (i : I) : IsClosed (C i) := isClosed_eq (hf i) continuous_const
  obtain ⟨a,ha⟩ := CompactSpace.iInter_nonempty hC (fun u => by
    obtain ⟨a,ha⟩ := hv u
    obtain ⟨e,he⟩ := exists_clusterPt_of_compactSpace (Filter.map a atTop)
    refine ⟨e, Set.mem_iInter₂.mpr fun i hi => ?_⟩
    have hcl : MapClusterPt (f i e) atTop (f i ∘ a) :=
      MapClusterPt.continuousAt_comp (hf i).continuousAt he
    exact eq_of_nhds_neBot (hcl.clusterPt.mono (ha i hi)).neBot)
  exact ⟨a,fun i => Set.mem_iInter.mp ha i⟩

open Rhone.MarkovChain
open Rhone.MarkovChain.External.RandomTrees.Skorokhod
open StructuredMoranGrid (Grid chain)
open StructuredMoranCompactFDD

def Path (S : Type*) := ℝ≥0 → Cube S

instance {S : Type*} : TopologicalSpace (Path S) := inferInstanceAs (TopologicalSpace (ℝ≥0→Cube S))
instance {S : Type*} : T2Space (Path S) := inferInstanceAs (T2Space (ℝ≥0→Cube S))
instance {S : Type*} : CompactSpace (Path S) := inferInstanceAs (CompactSpace (ℝ≥0→Cube S))
instance {S : Type*} : MeasurableSpace (Path S) := borel _
instance {S : Type*} : BorelSpace (Path S) := ⟨rfl⟩

abbrev Observation := Σ m : ℕ, {t : Fin m→ℝ≥0 // Monotone t}

def project {S : Type*} (o : Observation) (p : Path S) : Cube (Fin o.1 × S) :=
  fun a => p (o.2.val a.1) a.2

theorem continuous_project {S : Type*} (o : Observation) :
    Continuous (project (S:=S) o) := continuous_pi fun _ => (continuous_apply _).comp (continuous_apply _)

def pad {S : Type*} (J : Finset ℝ≥0) (x : Cube S) (p : J→Cube S) : Path S :=
  fun t => if h : t ∈ J then p ⟨t,h⟩ else x

theorem continuous_pad {S : Type*} (J : Finset ℝ≥0) (x : Cube S) :
    Continuous (pad J x) := by
  apply continuous_pi
  intro t
  by_cases ht : t ∈ J
  · simpa [pad,ht] using (continuous_apply (⟨t,ht⟩ : J))
  · simpa [pad,ht] using (continuous_const : Continuous (fun _ : J→Cube S => x))

theorem project_pad {S : Type*} (J : Finset ℝ≥0) (x : Cube S) (o : Observation)
    (h : ∀ i, o.2.val i ∈ J) (p : J→Cube S) :
    project o (pad J x p) = fun a => p ⟨o.2.val a.1,h a.1⟩ a.2 := by
  funext a
  simp [project,pad,h]

theorem all_dates_bounded (J : Finset ℝ≥0) :
    ∃ T : ℝ, 0<T ∧ ∀ t : J, (t.val:ℝ) ≤ T := by
  refine ⟨1+∑ t ∈ J, (t:ℝ), by positivity, fun t => ?_⟩
  have h : (t.val:ℝ) ≤ ∑ u ∈ J, (u:ℝ) :=
    Finset.single_le_sum (fun u _ => NNReal.coe_nonneg u) t.property
  linarith

open scoped Classical in
theorem grid_paths_with_observations {S : Type*} [Fintype S] [DecidableEq S]
    {N : ℕ} (hN : 0<N) (q : S→S→ℝ) (hq : ∀ i j, 0≤q i j) (k : Grid S N)
    (J : Finset ℝ≥0) :
    ∃ P : ProbabilityMeasure (Path S), ∀ (o : Observation) (_ : ∀ i, o.2.val i ∈ J),
      P.map (project o) = gridLaw hN q hq k (fun i => (o.2.val i:ℝ))
        (fun _ _ hij => o.2.property hij) (fun i => (o.2.val i).property) := by
  let : MetricSpace (Grid S N) := TopologicalSpace.metrizableSpaceMetric _
  let : MeasurableSpace (Grid S N) := ⊤
  have : DiscreteMeasurableSpace (Grid S N) := ⟨fun _ => trivial⟩
  obtain ⟨T,hT,hJ⟩ := all_dates_bounded J
  let : MeasurableSpace (D T (Grid S N)) := borel _
  have : BorelSpace (D T (Grid S N)) := ⟨rfl⟩
  let R := chain hN q hq
  let X := R.uncappedJumpHoldPath hT id
  let V (j : J) : Set.Icc (0:ℝ) T := ⟨j.val,j.val.property,hJ j⟩
  let K (p : (ℕ → Grid S N) × (ℕ → ℝ)) (j : J) :=
    gridCube hN (X p (V j))
  have hX : Measurable X := R.measurable_uncappedJumpHoldPath hT id
  have hK : Measurable K := Measurable.of_eval fun j =>
    (Measurable.of_discrete : Measurable (gridCube (S:=S) hN)).comp
      ((measurable_skorokhod_eval_finite (V j)).comp hX)
  let Y := pad J (gridCube hN k) ∘ K
  have hY : Measurable Y := (continuous_pad J _).measurable.comp hK
  let M : ProbabilityMeasure ((ℕ → Grid S N) × (ℕ → ℝ)) :=
    ⟨R.jumpHoldLaw k,inferInstance⟩
  refine ⟨M.map Y, ?_⟩
  intro o ho
  let a : Fin o.1→Set.Icc (0:ℝ) T := fun i => V ⟨o.2.val i,ho i⟩
  have ha : Monotone a := fun _ _ hij => o.2.property hij
  let E (p : (ℕ → Grid S N) × (ℕ → ℝ)) (i : Fin o.1) := X p (a i)
  have hE : Measurable E := Measurable.of_eval fun i =>
    (measurable_skorokhod_eval_finite (a i)).comp hX
  have hproj : project (S:=S) o ∘ Y = historyCube hN ∘ E := by
    funext p
    exact project_pad J _ o ho (K p)
  apply ProbabilityMeasure.toMeasure_injective
  change Measure.map (project o) (Measure.map Y (R.jumpHoldLaw k)) =
    Measure.map (historyCube hN) (R.fdd k fun i => (a i:ℝ))
  rw [Measure.map_map (continuous_project o).measurable hY,hproj,
    ← Measure.map_map (Measurable.of_discrete : Measurable (historyCube (S:=S) (m:=o.1) hN)) hE,
    R.map_uncappedJumpHoldPath_eval_eq_fdd k hT a ha]

theorem exists_product_process {S : Type*} [Fintype S] [DecidableEq S]
    (q : S→S→ℝ) (hq : ∀ i j, 0≤q i j) (x : Cube S) :
    ∃ P : ProbabilityMeasure (Path S), ∀ o : Observation,
      P.map (project o) = finiteDimLaw q hq x (fun i => (o.2.val i:ℝ))
        (fun _ _ hij => o.2.property hij) (fun i => (o.2.val i).property) := by
  classical
  refine compact_realize_projections (fun o (P : ProbabilityMeasure (Path S)) => P.map (project o))
    (fun o => ProbabilityMeasure.continuous_map (continuous_project o)) _ ?_
  intro u
  let J := u.biUnion (fun o => univ.image o.2.val)
  choose P hP using (fun l : ℕ => grid_paths_with_observations (Nat.succ_pos l) q hq
    (floorGrid x (l+1)) J)
  refine ⟨P,?_⟩
  intro o ho
  have belongs (i : Fin o.1) : o.2.val i ∈ J := by
    apply Finset.mem_biUnion.mpr
    exact ⟨o,ho,Finset.mem_image.mpr ⟨i,mem_univ _,rfl⟩⟩
  refine ((finiteDimLaw_moments_and_weak q hq x (fun i => (o.2.val i:ℝ))
      (fun _ _ hij => o.2.property hij) (fun i => (o.2.val i).property)).2).congr (fun l => ?_)
  exact (hP l o belongs).symm

abbrev Torus (d L : ℕ) := Fin d→ZMod L

def torusRates {d L : ℕ} [NeZero L] (m : ℝ) (i j : Torus d L) : ℝ :=
  ∑ a : Fin d, ((if j=Function.update i a (i a+1) then m/2 else 0) +
    if j=Function.update i a (i a-1) then m/2 else 0)

theorem torusRates_nonneg {d L : ℕ} [NeZero L] (m : ℝ) (hm : 0≤m) (i j : Torus d L) :
    0≤torusRates m i j := by
  unfold torusRates
  exact sum_nonneg fun a _ => add_nonneg (by split <;> positivity) (by split <;> positivity)

theorem finite_torus_product_process {d L : ℕ} [NeZero L] (m : ℝ) (hm : 0≤m)
    (x : Cube (Torus d L)) :
    ∃ P : ProbabilityMeasure (Path (Torus d L)), ∀ o : Observation,
      P.map (project o) = finiteDimLaw (torusRates m) (torusRates_nonneg m hm) x
        (fun i => (o.2.val i:ℝ)) (fun _ _ hij => o.2.property hij)
        (fun i => (o.2.val i).property) :=
  exists_product_process (torusRates m) (torusRates_nonneg m hm) x

end Rhone.Probability.StructuredMoranProductProcess
