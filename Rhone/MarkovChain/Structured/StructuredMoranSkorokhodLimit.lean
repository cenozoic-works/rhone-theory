module
public import Rhone.MarkovChain.Structured.StructuredMoranContinuousProcess
public import Rhone.MarkovChain.Structured.StructuredMoranPathWindow
public import Rhone.Probability.Skorokhod.UniformMeshPathApproximation
public import Rhone.Probability.WeakConvergence.WeakApproximationByCoupling

@[expose] public section
noncomputable section

open MeasureTheory Filter Topology Finset Set
open scoped NNReal ENNReal

namespace Rhone.Probability.StructuredMoranSkorokhodLimit

open Rhone.MarkovChain
open Rhone.MarkovChain.External.RandomTrees.Skorokhod
open StructuredMoranGrid (Grid chain freq)
open StructuredMoranCompactFDD StructuredMoranProductProcess StructuredMoranPathWindow

variable {S : Type*} [Fintype S] [DecidableEq S]

abbrev GridSource (S : Type*) (N : ℕ) := (ℕ→Grid S N) × (ℕ→ℝ)

def gridSourceLaw {N : ℕ} (hN : 0<N) (q : S→S→ℝ) (hq : ∀ i j, 0≤q i j)
    (k : Grid S N) : ProbabilityMeasure (GridSource S N) :=
  ⟨(chain hN q hq).jumpHoldLaw k,inferInstance⟩

def gridTrajectory {N : ℕ} (hN : 0<N) (q : S→S→ℝ) (hq : ∀ i j, 0≤q i j)
    {T : ℝ} (hT : 0<T) : GridSource S N → D T (Cube S) :=
  (chain hN q hq).uncappedJumpHoldPath hT (gridCube hN)

theorem measurable_gridTrajectory {N : ℕ} (hN : 0<N) (q : S→S→ℝ) (hq : ∀ i j, 0≤q i j)
    {T : ℝ} (hT : 0<T) [MeasurableSpace (D T (Cube S))] [BorelSpace (D T (Cube S))] :
    Measurable (gridTrajectory hN q hq hT) :=
  (chain hN q hq).measurable_uncappedJumpHoldPath hT (gridCube hN)

theorem gridTrajectory_eval {N : ℕ} (hN : 0<N) (q : S→S→ℝ) (hq : ∀ i j, 0≤q i j)
    (k : Grid S N) {T : ℝ} (hT : 0<T) :
    ∀ᵐ p ∂(gridSourceLaw hN q hq k : Measure _), ∀ t : Set.Icc (0:ℝ) T,
      gridTrajectory hN q hq hT p t =
        gridCube hN ((chain hN q hq).globalPath ⟨t,t.property.1⟩ p) := by
  let R := chain hN q hq
  change ∀ᵐ p ∂R.jumpHoldLaw k, _
  filter_upwards [R.ae_globalPath_eq_bounded k,
    R.ae_uncappedJumpHoldPath_observation k hT (gridCube hN),
    R.ae_uncappedJumpHoldPath_observation k hT id] with p hp hGrid hId t
  obtain ⟨a,ha,haGrid⟩ := hGrid t
  obtain ⟨_,_,haId⟩ := hId t
  change R.uncappedJumpHoldPath hT (gridCube hN) p t =
    gridCube hN (R.globalPath ⟨t,t.property.1⟩ p)
  rw [hp hT ⟨t,t.property.1⟩ t.property.2]
  change R.uncappedJumpHoldPath hT (gridCube hN) p t =
    gridCube hN (R.uncappedJumpHoldPath hT id p t)
  rw [haGrid a ha,haId a ha]
  rfl

def continuousTrajectory {Ω : Type*} (Y : ℝ≥0→Ω→Cube S)
    (hY : ∀ p, Continuous (fun t => Y t p)) {T : ℝ} (p : Ω) : D T (Cube S) :=
  ⟨fun t => Y ⟨t,t.property.1⟩ p, ((hY p).comp
    (continuous_subtype_val.subtype_mk _)).isCadlag⟩

def fromHistory {m : ℕ} (x : Cube (Fin m × S)) (j : Fin m) : Cube S :=
  fun i => x (j,i)

omit [Fintype S] [DecidableEq S] in
theorem continuous_fromHistory {m : ℕ} : Continuous (fromHistory (S:=S) (m:=m)) :=
  continuous_pi fun _ => continuous_pi fun _ => continuous_apply _

def meshTransform {T : ℝ} (hT : 0<T) (m : ℕ) (x : Cube (Fin (m+2) × S)) : D T (Cube S) :=
  timeMeshPath (uniformMesh hT m) (fromHistory x)

set_option maxHeartbeats 800000 in
omit [DecidableEq S] in
theorem continuous_meshTransform {T : ℝ} (hT : 0<T) (m : ℕ) :
    Continuous (meshTransform (S:=S) hT m) :=
  continuous_timeMeshPath.comp
    ((continuous_const (y:=uniformMesh hT m)).prodMk (continuous_fromHistory (S:=S) (m:=m+2)))

def meshCalendar {T : ℝ} (hT : 0<T) (m : ℕ) (j : Fin (m+2)) : ℝ≥0 :=
  ⟨(uniformMesh hT m).val j,((uniformMesh hT m).val j).property.1⟩

theorem monotone_meshCalendar {T : ℝ} (hT : 0<T) (m : ℕ) :
    Monotone (meshCalendar hT m) := (uniformMesh hT m).property.1.monotone

def gridMesh {N : ℕ} (hN : 0<N) (q : S→S→ℝ) (hq : ∀ i j, 0≤q i j)
    {T : ℝ} (hT : 0<T) (m : ℕ) (p : GridSource S N) : D T (Cube S) :=
  meshTransform hT m (fun a => gridCube hN ((chain hN q hq).globalPath (meshCalendar hT m a.1) p) a.2)

theorem measurable_gridMesh {N : ℕ} (hN : 0<N) (q : S→S→ℝ) (hq : ∀ i j, 0≤q i j)
    {T : ℝ} (hT : 0<T) (m : ℕ) [MeasurableSpace (D T (Cube S))] [BorelSpace (D T (Cube S))] :
    Measurable (gridMesh hN q hq hT m) := by
  apply (continuous_meshTransform (S:=S) hT m).measurable.comp
  apply Measurable.of_eval
  intro a
  exact (Measurable.of_discrete (f:=fun k : Grid S N => gridCube hN k a.2)).comp
    ((chain hN q hq).measurable_globalPath (meshCalendar hT m a.1))

theorem gridMesh_ae_eq_observeUniformMesh {N : ℕ} (hN : 0<N) (q : S→S→ℝ) (hq : ∀ i j, 0≤q i j)
    (k : Grid S N) {T : ℝ} (hT : 0<T) (m : ℕ) :
    ∀ᵐ p ∂(gridSourceLaw hN q hq k : Measure _),
      gridMesh hN q hq hT m p = observeUniformMesh hT m (gridTrajectory hN q hq hT p) := by
  filter_upwards [gridTrajectory_eval hN q hq k hT] with p hp
  unfold gridMesh meshTransform observeUniformMesh
  congr 1
  funext j
  exact (hp ((uniformMesh hT m).val j)).symm

theorem grid_law_eq_fdd {N m : ℕ} [mA : MeasurableSpace (Grid S N)]
    [DiscreteMeasurableSpace (Grid S N)] (hN : 0<N) (q : S→S→ℝ) (hq : ∀ i j, 0≤q i j)
    (k : Grid S N) (t : Fin m→ℝ) (ht : Monotone t) (h0 : ∀ i, 0≤t i) :
    (gridLaw hN q hq k t ht h0 : Measure _) =
      Measure.map (historyCube hN) ((chain hN q hq).fdd k t) := by
  have he : mA = ⊤ := MeasurableSpace.ext fun s => iff_of_true (MeasurableSet.of_discrete) trivial
  subst mA
  rfl

theorem map_gridMesh {N : ℕ} (hN : 0<N) (q : S→S→ℝ) (hq : ∀ i j, 0≤q i j)
    (k : Grid S N) {T : ℝ} (hT : 0<T) (m : ℕ) [MeasurableSpace (D T (Cube S))]
    [BorelSpace (D T (Cube S))] :
    (gridSourceLaw hN q hq k).map (gridMesh hN q hq hT m) =
      (gridLaw hN q hq k (fun j => (meshCalendar hT m j:ℝ))
        (fun _ _ h => monotone_meshCalendar hT m h) (fun j => (meshCalendar hT m j).property)).map
          (meshTransform hT m) := by
  let R := chain hN q hq
  let obs (p : GridSource S N) (j : Fin (m+2)) := R.globalPath (meshCalendar hT m j) p
  have ho : Measurable obs := Measurable.of_eval fun j => R.measurable_globalPath _
  have hh : Measurable (historyCube (S:=S) (m:=m+2) hN) := Measurable.of_discrete
  have hm : Measurable (meshTransform (S:=S) hT m) := (continuous_meshTransform hT m).measurable
  apply ProbabilityMeasure.toMeasure_injective
  change Measure.map ((meshTransform hT m) ∘ historyCube hN ∘ obs) (R.jumpHoldLaw k) = _
  simp only [ProbabilityMeasure.toMeasure_map]
  rw [grid_law_eq_fdd hN q hq k (fun j => (meshCalendar hT m j:ℝ))
    (fun _ _ h => monotone_meshCalendar hT m h) (fun j => (meshCalendar hT m j).property),← Measure.map_map hm (hh.comp ho),← Measure.map_map hh ho,
    (R.hasFDD_globalPath k).map_fdd _ (meshCalendar hT m) (monotone_meshCalendar hT m)]

def continuousMesh {Ω : Type*} (Y : ℝ≥0→Ω→Cube S)
    {T : ℝ} (hT : 0<T) (m : ℕ) (p : Ω) : D T (Cube S) :=
  meshTransform hT m (fun a => Y (meshCalendar hT m a.1) p a.2)

omit [DecidableEq S] in
theorem measurable_continuousMesh {Ω : Type*} [MeasurableSpace Ω] (Y : ℝ≥0→Ω→Cube S)
    (hY : ∀ t, Measurable (Y t)) {T : ℝ} (hT : 0<T) (m : ℕ)
    [MeasurableSpace (D T (Cube S))] [BorelSpace (D T (Cube S))] :
    Measurable (continuousMesh Y hT m) := by
  apply (continuous_meshTransform (S:=S) hT m).measurable.comp
  exact Measurable.of_eval fun a => (measurable_pi_apply a.2).comp (hY _)

omit [DecidableEq S] in
theorem measurable_continuousTrajectory {Ω : Type*} [MeasurableSpace Ω] (Y : ℝ≥0→Ω→Cube S)
    (hY : ∀ t, Measurable (Y t)) (hC : ∀ p, Continuous (fun t => Y t p))
    {T : ℝ} (hT : 0<T) [MeasurableSpace (D T (Cube S))] [BorelSpace (D T (Cube S))] :
    Measurable (continuousTrajectory (T:=T) Y hC) := by
  apply measurable_of_tendsto_metrizable (f:=continuousMesh Y hT)
    (fun m => measurable_continuousMesh Y hY hT m)
  apply tendsto_pi_nhds.mpr
  intro p
  exact tendsto_observeUniformMesh_of_continuous hT (continuousTrajectory Y hC p)
    ((hC p).comp (continuous_subtype_val.subtype_mk _))

def realizes (q : S→S→ℝ) (hq : ∀ i j, 0≤q i j) (x : Cube S)
    (P : ProbabilityMeasure (Path S)) (Y : ℝ≥0→Path S→Cube S) : Prop :=
  ∀ o : Observation, Measure.map (fun w (a : Fin o.1 × S) => Y (o.2.val a.1) w a.2)
    (P : Measure _) = (finiteDimLaw q hq x (fun i => (o.2.val i:ℝ))
      (fun _ _ hij => o.2.property hij) (fun i => (o.2.val i).property) : Measure _)

theorem map_continuousMesh (q : S→S→ℝ) (hq : ∀ i j, 0≤q i j) (x : Cube S)
    (P : ProbabilityMeasure (Path S)) (Y : ℝ≥0→Path S→Cube S)
    (hY : ∀ t, Measurable (Y t)) (h : realizes q hq x P Y)
    {T : ℝ} (hT : 0<T) (m : ℕ) [MeasurableSpace (D T (Cube S))] [BorelSpace (D T (Cube S))] :
    P.map (continuousMesh Y hT m) =
      (finiteDimLaw q hq x (fun j => (meshCalendar hT m j:ℝ))
        (fun _ _ h => monotone_meshCalendar hT m h) (fun j => (meshCalendar hT m j).property)).map
          (meshTransform hT m) := by
  let obs := fun w (a : Fin (m+2) × S) => Y (meshCalendar hT m a.1) w a.2
  have ho : Measurable obs := Measurable.of_eval fun a => (measurable_pi_apply a.2).comp (hY _)
  apply ProbabilityMeasure.toMeasure_injective
  change Measure.map (meshTransform hT m ∘ obs) (P : Measure _) = _
  simp only [ProbabilityMeasure.toMeasure_map]
  rw [← Measure.map_map (continuous_meshTransform (S:=S) hT m).measurable ho]
  exact congrArg (Measure.map (meshTransform hT m)) (h ⟨m+2,⟨meshCalendar hT m,monotone_meshCalendar hT m⟩⟩)

open StructuredMoranMaximalBound
open StructuredMoranIncrementBound (rowRate)

theorem mesh_error_bound {N : ℕ} (hN : 0<N) (q : S→S→ℝ) (hq : ∀ i j, 0≤q i j)
    (k : Grid S N) {T : ℝ} (hT : 0<T) (K : ℕ) (hTK : T≤K) (m M : ℕ) (hM : 0<M)
    (hm : T/(m+1:ℝ)≤1/(M:ℝ)) (ε : ℝ) (hε : 0<ε) :
    (gridSourceLaw hN q hq k : Measure _).real
        {p | ε<dist (gridTrajectory hN q hq hT p) (gridMesh hN q hq hT m p)}
      ≤ ((K:ℝ)+1)/(ε/2)^4 *
          ∑ i, (4*((6+10*rowRate q i)*(1+3*rowRate q i)/2)/(M:ℝ) +
            2*(1+5*rowRate q i)/(N:ℝ)^2) := by
  let R := chain hN q hq
  let P : Measure (GridSource S N) := ↑(gridSourceLaw hN q hq k)
  let E (i : S) := {p | ∃ s t : ℝ≥0, s≤t ∧ t≤K ∧ (t:ℝ)-(s:ℝ)≤1/(M:ℝ) ∧
    ε≤dist (freq (R.globalPath t p i)) (freq (R.globalPath s p i))}
  have hup : {p | ε<dist (gridTrajectory hN q hq hT p) (gridMesh hN q hq hT m p)}
      ≤ᵐ[P] ⋃ i, E i := by
    filter_upwards [gridTrajectory_eval hN q hq k hT,
      gridMesh_ae_eq_observeUniformMesh hN q hq k hT m] with p hp₁ hp₂ hbad
    by_contra hnone
    have hloc : ∀ s t : Set.Icc (0:ℝ) T, s≤t → (t:ℝ)-(s:ℝ)≤T/(m+1:ℝ) →
        dist (gridTrajectory hN q hq hT p t) (gridTrajectory hN q hq hT p s) ≤ ε := by
      intro s t hst hgap
      apply (dist_pi_le_iff hε.le).mpr
      intro i
      rw [hp₁ t,hp₁ s]
      apply le_of_lt
      by_contra! h
      apply hnone
      exact Set.mem_iUnion.mpr ⟨i,⟨⟨s,s.property.1⟩,⟨t,t.property.1⟩,hst,t.property.2.trans hTK,hgap.trans hm,h⟩⟩
    apply (not_lt_of_ge (dist_observeUniformMesh_le hT m _ ε hloc))
    simpa only [Set.mem_ofPred_eq,hp₂] using hbad
  have hp : P.real {p | ε<dist (gridTrajectory hN q hq hT p) (gridMesh hN q hq hT m p)}
        ≤ ∑ i, P.real (E i) := by
    apply (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hup)).trans
    have hin : (∑ i, P (E i)) ≠ ⊤ := ENNReal.sum_ne_top.mpr (fun i _ => measure_ne_top _ _)
    have hh : P (⋃ i, E i) ≤ ∑ i, P (E i) := by simpa only [tsum_fintype] using measure_iUnion_le E
    have hh' := ENNReal.toReal_mono hin hh
    simpa only [Measure.real,ENNReal.toReal_sum (fun i _ => measure_ne_top _ _)] using hh'
  refine hp.trans ?_
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  let a := (6+10*rowRate q i)*(1+3*rowRate q i)/2
  let b := 1+5*rowRate q i
  let r := (ε/2)^4
  have hr : 0<r := by dsimp [r]; positivity
  have hrow : 0≤rowRate q i := sum_nonneg fun j _ => hq i j
  have ha : 0≤a := by dsimp [a]; positivity
  have hb : 0≤b := by dsimp [b]; positivity
  have hMr : (1:ℝ)≤M := by exact_mod_cast hM
  have hMpos : (0:ℝ)<M := by linarith
  have H := chain_modulus_bound hN q hq i k ε hε K M hM
  have HF := ENNReal.toReal_mono (b:=((K*M+1:ℕ):ℝ≥0∞)*
      ENNReal.ofReal (windowBound q i N (2/(M:ℝ))/r))
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)  ENNReal.ofReal_ne_top) H
  have hnonneg : 0≤windowBound q i N (2/(M:ℝ))/r := by
    unfold windowBound
    change 0≤(a*(2/(M:ℝ))^2+b*(1/N:ℝ)^2*(2/(M:ℝ)))/r
    positivity
  rw [ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.toReal_ofReal hnonneg] at HF
  change P.real (E i)≤_
  refine HF.trans ?_
  unfold windowBound
  change ((K*M+1:ℕ):ℝ)*((a*(2/(M:ℝ))^2+b*(1/N:ℝ)^2*(2/(M:ℝ)))/r) ≤
    ((K:ℝ)+1)/r*(4*a/(M:ℝ)+2*b/(N:ℝ)^2)
  have ht : ((K*M+1:ℕ):ℝ)≤((K:ℝ)+1)*(M:ℝ) := by push_cast; nlinarith
  calc
    _ ≤ (((K:ℝ)+1)*(M:ℝ))*((a*(2/(M:ℝ))^2+b*(1/N:ℝ)^2*(2/(M:ℝ)))/r) :=
      mul_le_mul_of_nonneg_right ht hnonneg
    _ = _ := by field_simp; ring

omit [DecidableEq S] in
theorem continuousMesh_tendstoInMeasure {Ω : Type*} [MeasurableSpace Ω]
    (P : ProbabilityMeasure Ω) (Y : ℝ≥0→Ω→Cube S)
    (hY : ∀ t, Measurable (Y t)) (hC : ∀ p, Continuous (fun t => Y t p))
    {T : ℝ} (hT : 0<T) [MeasurableSpace (D T (Cube S))] [BorelSpace (D T (Cube S))] :
    TendstoInMeasure (P : Measure Ω) (continuousMesh Y hT) atTop (continuousTrajectory (T:=T) Y hC) := by
  apply tendstoInMeasure_of_tendsto_ae
  · intro m
    let obs : Ω → Cube (Fin (m+2) × S) := fun p a => Y (meshCalendar hT m a.1) p a.2
    have ho : Measurable obs := Measurable.of_eval fun a => (measurable_pi_apply a.2).comp (hY _)
    exact ((continuous_meshTransform (S:=S) hT m).comp_stronglyMeasurable ho.stronglyMeasurable).aestronglyMeasurable
  · exact Eventually.of_forall fun p => tendsto_observeUniformMesh_of_continuous hT
      (continuousTrajectory (T:=T) Y hC p)
      ((hC p).comp (continuous_subtype_val.subtype_mk _))

set_option maxHeartbeats 1000000 in
theorem moran_tendsto_skorokhod {T : ℝ} (hT : 0<T)
    [MeasurableSpace (D T (Cube S))] [BorelSpace (D T (Cube S))]
    (q : S→S→ℝ) (hq : ∀ i j, 0≤q i j)
    (census : ℕ→ℕ) (hN : ∀ n, 0<census n) (hbig : Tendsto census atTop atTop)
    (k : ∀ n, Grid S (census n)) (x : Cube S)
    (hx : Tendsto (fun n => gridCube (hN n) (k n)) atTop (𝓝 x))
    (P : ProbabilityMeasure (Path S)) (Y : ℝ≥0→Path S→Cube S)
    (hY : ∀ t, Measurable (Y t)) (hC : ∀ p, Continuous (fun t => Y t p))
    (hObs : realizes q hq x P Y) :
    Tendsto (fun n => (gridSourceLaw (hN n) q hq (k n)).map (gridTrajectory (hN n) q hq hT))
      atTop (𝓝 (P.map (continuousTrajectory (T:=T) Y hC))) := by
  apply weak_of_coupled_approximations (fun n => GridSource S (census n))
    P (fun n => gridSourceLaw (hN n) q hq (k n))
    (continuousTrajectory (T:=T) Y hC) (fun n => gridTrajectory (hN n) q hq hT)
    (measurable_continuousTrajectory Y hY hC hT)
    (fun n => measurable_gridTrajectory (hN n) q hq hT)
    (continuousMesh Y hT) (fun m n => gridMesh (hN n) q hq hT m)
    (fun m => measurable_continuousMesh Y hY hT m)
    (fun m n => measurable_gridMesh (hN n) q hq hT m)
  · intro m
    have hf := weak_limit_eq_finiteDimLaw q hq census hN hbig k x hx
       (fun j => (meshCalendar hT m j:ℝ)) (fun _ _ h => monotone_meshCalendar hT m h)
       (fun j => (meshCalendar hT m j).property)
    have ht := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hf (continuous_meshTransform (S:=S) hT m)
    rw [map_continuousMesh q hq x P Y hY hObs hT m]
    exact ht.congr (fun n => (map_gridMesh (hN n) q hq (k n) hT m).symm)
  intro ε hε η hη
  let K := ⌈T⌉₊
  have hTK : T≤(K:ℝ) := Nat.le_ceil _
  let c := ((K:ℝ)+1)/(ε/2)^4
  let A := ∑ i : S, 4*((6+10*rowRate q i)*(1+3*rowRate q i)/2)
  let B := ∑ i : S, 2*(1+5*rowRate q i)
  have htA : Tendsto (fun M : ℕ => c*A/(M:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R:=ℝ))
  have htB : Tendsto (fun n : ℕ => c*B/(census n:ℝ)^2) atTop (𝓝 0) := by
    have h := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp hbig
    exact tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (α:=ℝ) (by norm_num : (2:ℕ)≠0)).comp h)
  obtain ⟨M,hM,hAM⟩ := ((eventually_gt_atTop 0).and
    (htA.eventually (gt_mem_nhds (half_pos hη)))).exists
  have hmConv := tendstoInMeasure_iff_measureReal_dist.mp (continuousMesh_tendstoInMeasure P Y hY hC hT) ε hε
  have hMpos : (0:ℝ)<M := by exact_mod_cast hM
  obtain ⟨m,hm,happrox⟩ := ((eventually_ge_atTop (K*M)).and
    (hmConv.eventually (gt_mem_nhds hη))).exists
  have hspace : T/(m+1:ℝ)≤1/(M:ℝ) := by
    rw [div_le_div_iff₀ (by positivity) hMpos,one_mul]
    exact (mul_le_mul_of_nonneg_right hTK hMpos.le).trans (by exact_mod_cast (show K*M≤m+1 by omega))
  refine ⟨m,?_,?_⟩
  · filter_upwards [htB.eventually (gt_mem_nhds (half_pos hη))] with n hn
    have h := mesh_error_bound (hN n) q hq (k n) hT K hTK m M hM hspace ε hε
    simp only [sum_add_distrib,← sum_div] at h
    have h' : _ ≤ c*A/(M:ℝ)+c*B/(census n:ℝ)^2 := h.trans_eq (by dsimp [A,B,c]; ring)
    exact h'.trans (by linarith)
  · refine (measureReal_mono (fun p hp => ?_) (measure_ne_top _ _)).trans happrox.le
    change ε ≤ dist (continuousMesh Y hT m p) (continuousTrajectory Y hC p)
    change ε < dist (continuousTrajectory Y hC p) (continuousMesh Y hT m p) at hp
    exact hp.le.trans_eq (dist_comm _ _)

theorem exists_moran_skorokhod_limit {T : ℝ} (hT : 0<T)
    [MeasurableSpace (D T (Cube S))] [BorelSpace (D T (Cube S))]
    (q : S→S→ℝ) (hq : ∀ i j, 0≤q i j) (x : Cube S) :
    ∃ (P : ProbabilityMeasure (Path S)) (Y : ℝ≥0→Path S→Cube S)
      (hC : ∀ p, Continuous (fun t => Y t p)),
      (∀ t, Measurable (Y t)) ∧ realizes q hq x P Y ∧
      ∀ (census : ℕ→ℕ) (hN : ∀ n, 0<census n) (_hbig : Tendsto census atTop atTop)
        (k : ∀ n, Grid S (census n)) (_hx : Tendsto (fun n => gridCube (hN n) (k n)) atTop (𝓝 x)),
        Tendsto (fun n => (gridSourceLaw (hN n) q hq (k n)).map (gridTrajectory (hN n) q hq hT))
          atTop (𝓝 (P.map (continuousTrajectory (T:=T) Y hC))) := by
  obtain ⟨P,Y,hY,hC,ho⟩ :=
    StructuredMoranContinuousProcess.exists_continuous_spatial_frequency_process q hq x
  exact ⟨P,Y,hC,hY,ho,fun census hN hbig k hx =>
    moran_tendsto_skorokhod hT q hq census hN hbig k x hx P Y hY hC ho⟩

theorem exists_finite_torus_skorokhod_limit {d L : ℕ} [NeZero L] {T : ℝ} (hT : 0<T)
    [MeasurableSpace (D T (Cube (Torus d L)))] [BorelSpace (D T (Cube (Torus d L)))]
    (m : ℝ) (hm : 0≤m) (x : Cube (Torus d L)) :
    ∃ (P : ProbabilityMeasure (Path (Torus d L))) (Y : ℝ≥0→Path (Torus d L)→Cube (Torus d L))
      (hC : ∀ p, Continuous (fun t => Y t p)),
      (∀ t, Measurable (Y t)) ∧ realizes (torusRates m) (torusRates_nonneg m hm) x P Y ∧
      ∀ (census : ℕ→ℕ) (hN : ∀ n, 0<census n) (_hbig : Tendsto census atTop atTop)
        (k : ∀ n, Grid (Torus d L) (census n)) (_hx : Tendsto (fun n => gridCube (hN n) (k n)) atTop (𝓝 x)),
        Tendsto (fun n => (gridSourceLaw (hN n) (torusRates m) (torusRates_nonneg m hm) (k n)).map
          (gridTrajectory (hN n) (torusRates m) (torusRates_nonneg m hm) hT))
          atTop (𝓝 (P.map (continuousTrajectory (T:=T) Y hC))) :=
  exists_moran_skorokhod_limit hT (torusRates m) (torusRates_nonneg m hm) x

end Rhone.Probability.StructuredMoranSkorokhodLimit
