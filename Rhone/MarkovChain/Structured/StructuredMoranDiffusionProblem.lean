module
public import Rhone.MarkovChain.Structured.StructuredMoranSkorokhodLimit
public import Rhone.MarkovChain.JumpProcesses.FiniteDimMarkov

@[expose] public section
noncomputable section

open MeasureTheory Filter Topology Set Finset
open scoped NNReal Matrix

namespace Rhone.Probability.StructuredMoranDiffusionProblem

open Rhone.MarkovChain
open StructuredMoranCompactFDD StructuredMoranProductProcess
open StructuredMoranSkorokhodLimit (realizes)
open StructuredFlemingViotCylinder (State)
open StructuredFlemingViotHorizon (Counts spatialChain)
open StructuredMoranIncrementBound (expect action hasDerivAt_expect)

variable {S : Type*} [Fintype S] [DecidableEq S]

def cubeState (x : Cube S) : State S where
  mass i := ![(x i:ℝ), 1-(x i:ℝ)]
  nonneg i a := by
    fin_cases a
    · exact (x i).property.1
    · exact sub_nonneg.mpr (x i).property.2
  normalized i := by simp [Fin.sum_univ_two]

def atom {D : ℕ} (n : Counts S D) : C(Cube S,ℝ) := cubeMonomial n.val

def lineageOperator {D : ℕ} (q : S→S→ℝ) (hq : ∀ i j, 0≤q i j)
    (t : ℝ) (n : Counts S D) : C(Cube S,ℝ) :=
  ∑ y, (spatialChain D q hq).semigroup t n y • atom y

def generatorOn {D : ℕ} (q : S→S→ℝ) (hq : ∀ i j, 0≤q i j)
    (n : Counts S D) : C(Cube S,ℝ) :=
  ∑ y, (spatialChain D q hq).Q n y • atom y

omit [DecidableEq S] in
theorem atom_eq_cylinder {D : ℕ} (x : Cube S) (n : Counts S D) :
    atom n x = StructuredFlemingViotHorizon.H (cubeState x) n := by
  rw [atom,cubeMonomial_apply, StructuredFlemingViotHorizon.H,
    StructuredFlemingViotCylinder.sampleCylinder_eq_monomial]
  rfl

theorem generatorOn_eq {D : ℕ} (q : S→S→ℝ) (hq : ∀ i j, 0≤q i j)
    (x : Cube S) (n : Counts S D) :
    generatorOn q hq n x = StructuredFlemingViotCylinder.generator q (cubeState x) n.val := by
  simp only [generatorOn,ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul,atom_eq_cylinder]
  exact StructuredFlemingViotHorizon.chain_action q hq _ n

theorem lineageOperator_zero {D : ℕ} (q : S→S→ℝ) (hq : ∀ i j, 0≤q i j)
    (n : Counts S D) (x : Cube S) :
    lineageOperator q hq 0 n x = atom n x := by
  classical
  simp [lineageOperator,RateChain.semigroup_zero,Matrix.one_apply]

theorem hasDerivAt_lineageOperator {D : ℕ} (q : S→S→ℝ) (hq : ∀ i j, 0≤q i j)
    (t : ℝ) (n : Counts S D) (x : Cube S) :
    HasDerivAt (fun s => lineageOperator q hq s n x)
      (∑ y, (spatialChain D q hq).Q n y * lineageOperator q hq t y x) t := by
  let R := spatialChain D q hq
  have base := HasDerivAt.fun_sum (u:=univ)
    (fun y _ => (R.hasDerivAt_semigroup' t n y).mul_const (atom y x))
  have ht : (∑ y, (R.Q * R.semigroup t) n y * atom y x) =
      ∑ y, R.Q n y * lineageOperator q hq t y x := by
    simp only [lineageOperator,ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul,
      Matrix.mul_apply,sum_mul,mul_sum,R]
    rw [sum_comm]
    apply sum_congr rfl
    intro y _
    apply sum_congr rfl
    intro z _
    ring
  rw [← ht]
  simpa only [lineageOperator,ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul,R] using base

theorem lineageOperator_dynkin {D : ℕ} (q : S→S→ℝ) (hq : ∀ i j, 0≤q i j)
    (s t : ℝ) (n : Counts S D) (x : Cube S) :
    lineageOperator q hq t n x-lineageOperator q hq s n x =
      ∫ u in s..t, ∑ y, (spatialChain D q hq).Q n y * lineageOperator q hq u y x := by
  symm
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ => hasDerivAt_lineageOperator q hq u n x)
    ((continuous_finsetSum _ fun y _ => continuous_const.mul
      (continuous_iff_continuousAt.mpr fun u => (hasDerivAt_lineageOperator q hq u y x).continuousAt)).intervalIntegrable _ _)

open StructuredMoranGrid (Grid chain)
open StructuredMoranHigherMoments (defectConstant all_degree_row)

def snocDates {k : ℕ} (v : Fin (k+1)→ℝ≥0) (u : ℝ≥0) : Fin (k+2)→ℝ≥0 := Fin.snoc v u

theorem snocDates_mono {k : ℕ} (v : Fin (k+1)→ℝ≥0) (hv : Monotone v)
    (u : ℝ≥0) (hu : v (Fin.last k)≤u) : Monotone (snocDates v u) := by
  intro i j hij
  induction j using Fin.lastCases with
  | cast j =>
    induction i using Fin.lastCases with
    | cast i => simpa only [snocDates,Fin.snoc_castSucc] using hv (Fin.castSucc_le_castSucc_iff.mp hij)
    | last => exact (not_le_of_gt (Fin.castSucc_lt_last j) hij).elim
  | last =>
    induction i using Fin.lastCases with
    | cast i => simpa only [snocDates,Fin.snoc_castSucc,Fin.snoc_last] using (hv (Fin.le_last i)).trans hu
    | last => exact le_rfl

def priorHistory {k : ℕ} : C(Cube (Fin (k+2) × S), Cube (Fin (k+1) × S)) :=
  ⟨fun z a => z (a.1.castSucc,a.2), continuous_pi fun _ => continuous_apply _⟩

def atDate {k : ℕ} (d : Fin k) : C(Cube (Fin k × S), Cube S) :=
  ⟨fun z i => z (d,i), continuous_pi fun _ => continuous_apply _⟩

def snocTest {k : ℕ} (F : C(Cube (Fin (k+1) × S),ℝ)) (G : C(Cube S,ℝ)) :
    C(Cube (Fin (k+2) × S),ℝ) :=
  F.comp priorHistory * G.comp (atDate (Fin.last (k+1)))

def priorTest {k : ℕ} (F : C(Cube (Fin (k+1) × S),ℝ)) (G : C(Cube S,ℝ)) :
    C(Cube (Fin (k+1) × S),ℝ) :=
  F * G.comp (atDate (Fin.last k))

theorem grid_snoc_integral {N k : ℕ} (hN : 0<N) (q : S→S→ℝ) (hq : ∀ i j, 0≤q i j)
    (x : Grid S N) (v : Fin (k+1)→ℝ≥0) (hv : Monotone v)
    (u : ℝ≥0) (hu : v (Fin.last k)≤u)
    (F : C(Cube (Fin (k+1) × S),ℝ)) (G : C(Cube S,ℝ)) :
    let w := snocDates v u
    let gap := (u:ℝ)-v (Fin.last k)
    ∫ z, snocTest F G z ∂(gridLaw hN q hq x (fun j => (w j:ℝ))
      (fun _ _ h => snocDates_mono v hv u hu h) (fun j => (w j).property) : Measure _) =
      ∑ z, (chain hN q hq).fddMass x (fun j => (v j:ℝ)) z * F (historyCube hN z) *
        expect (chain hN q hq) gap (z (Fin.last k)) (fun y => G (gridCube hN y)) := by
  dsimp only
  rw [gridLaw_integral hN q hq x (fun j => (snocDates v u j:ℝ))
    (fun _ _ h => snocDates_mono v hv u hu h) (fun j => (snocDates v u j).property) (snocTest F G)]
  have hw : (fun j => (snocDates v u j:ℝ)) = Fin.snoc (fun j => (v j:ℝ)) (u:ℝ) := by
    funext j
    induction j using Fin.lastCases with
    | cast j => simp [snocDates]
    | last => simp [snocDates]
  rw [hw]
  let e := (Equiv.prodComm (Fin (k+1)→Grid S N) (Grid S N)).trans
    (Fin.snocEquiv (fun _ : Fin (k+2) => Grid S N))
  rw [← e.sum_comp,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro z _
  unfold StructuredMoranIncrementBound.expect
  rw [mul_sum]
  apply sum_congr rfl
  intro y _
  have he : e (z,y) = Fin.snoc z y := rfl
  rw [he,RateChain.fddMass_snoc]
  have htest : snocTest F G (historyCube hN (Fin.snoc z y)) = F (historyCube hN z)*G (gridCube hN y) := by
    unfold snocTest
    simp only [ContinuousMap.mul_apply,ContinuousMap.comp_apply]
    have hl : priorHistory (historyCube hN (Fin.snoc z y)) = historyCube hN z := by
      funext a
      simp [priorHistory,historyCube]
    have hr : atDate (Fin.last (k+1)) (historyCube hN (Fin.snoc z y)) = gridCube hN y := by
      funext i
      simp [atDate,historyCube]
    rw [hl,hr]
  rw [htest]
  ring

theorem grid_fdd_conditional_bound {N D k : ℕ} (hN : 0<N) (q : S→S→ℝ)
    (hq : ∀ i j, 0≤q i j) (x : Grid S N) (n : Counts S D)
    (v : Fin (k+1)→ℝ≥0) (hv : Monotone v) (u : ℝ≥0) (hu : v (Fin.last k)≤u)
    (F : C(Cube (Fin (k+1) × S),ℝ)) :
    let w := snocDates v u
    let gap := (u:ℝ)-v (Fin.last k)
    |(∫ z, snocTest F (atom n) z ∂(gridLaw hN q hq x (fun j => (w j:ℝ))
         (fun _ _ h => snocDates_mono v hv u hu h) (fun j => (w j).property) : Measure _)) -
      (∫ z, priorTest F (lineageOperator q hq gap n) z ∂(gridLaw hN q hq x (fun j => (v j:ℝ))
         (fun _ _ h => hv h) (fun j => (v j).property) : Measure _))| ≤
      ‖F‖*(defectConstant D q*gap/N) := by
  dsimp only
  rw [grid_snoc_integral hN q hq x v hv u hu, gridLaw_integral hN q hq x (fun j => (v j:ℝ))
    (fun _ _ h => hv h) (fun j => (v j).property) (priorTest F (lineageOperator q hq ((u:ℝ)-v (Fin.last k)) n))]
  let R := chain hN q hq
  let t := fun j => (v j:ℝ)
  let gap := (u:ℝ)-v (Fin.last k)
  let E (z : Fin (k+1)→Grid S N) :=
    expect R gap (z (Fin.last k)) (fun y => atom n (gridCube hN y)) -
      lineageOperator q hq gap n (gridCube hN (z (Fin.last k)))
  have he (z : Fin (k+1)→Grid S N) : |E z|≤defectConstant D q*gap/N := by
    dsimp only [E]
    simpa only [StructuredMoranIncrementBound.expect,lineageOperator,R,ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul,
      atom,gridCube_monomial] using all_degree_row hN q hq gap
        (sub_nonneg.mpr (show (v (Fin.last k):ℝ)≤(u:ℝ) from hu)) (z (Fin.last k)) n
  have hid :
    (∑ z, R.fddMass x t z*F (historyCube hN z)*expect R gap (z (Fin.last k))
      (fun y => atom n (gridCube hN y))) -
    (∑ z, R.fddMass x t z*priorTest F (lineageOperator q hq gap n) (historyCube hN z)) =
      ∑ z, R.fddMass x t z*(F (historyCube hN z)*E z) := by
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro z _
    simp only [priorTest,ContinuousMap.mul_apply,ContinuousMap.comp_apply,
      show atDate (Fin.last k) (historyCube hN z) = gridCube hN (z (Fin.last k)) from rfl,E]
    ring
  rw [hid]
  calc
    _ ≤ ∑ z, |R.fddMass x t z*(F (historyCube hN z)*E z)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ z, R.fddMass x t z*(‖F‖*(defectConstant D q*gap/N)) := by
      apply sum_le_sum
      intro z _
      have hmass : 0≤R.fddMass x t z := R.fddMass_nonneg x (fun _ _ h => hv h) (fun j => (v j).property) z
      rw [abs_mul,abs_mul,abs_of_nonneg hmass]
      apply mul_le_mul_of_nonneg_left _ hmass
      exact mul_le_mul (by simpa only [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm F (historyCube hN z))
        (he z) (abs_nonneg _) (norm_nonneg _)
    _ = _ := by rw [← sum_mul,R.sum_fddMass,one_mul]

theorem limit_fdd_conditional {D k : ℕ} (q : S→S→ℝ) (hq : ∀ i j, 0≤q i j)
    (x : Cube S) (n : Counts S D) (v : Fin (k+1)→ℝ≥0) (hv : Monotone v)
    (u : ℝ≥0) (hu : v (Fin.last k)≤u) (F : C(Cube (Fin (k+1) × S),ℝ)) :
    let w := snocDates v u
    let gap := (u:ℝ)-v (Fin.last k)
    (∫ z, snocTest F (atom n) z ∂(finiteDimLaw q hq x (fun j => (w j:ℝ))
         (fun _ _ h => snocDates_mono v hv u hu h) (fun j => (w j).property) : Measure _)) =
      (∫ z, priorTest F (lineageOperator q hq gap n) z ∂(finiteDimLaw q hq x (fun j => (v j:ℝ))
         (fun _ _ h => hv h) (fun j => (v j).property) : Measure _)) := by
  dsimp only
  let w := snocDates v u
  let gap := (u:ℝ)-v (Fin.last k)
  let P := snocTest F (atom n)
  let Q := priorTest F (lineageOperator q hq gap n)
  have tP := (ProbabilityMeasure.continuous_integral_continuousMap P).continuousAt.tendsto.comp
    (finiteDimLaw_moments_and_weak q hq x (fun j => (w j:ℝ))
      (fun _ _ h => snocDates_mono v hv u hu h) (fun j => (w j).property)).2
  have tQ := (ProbabilityMeasure.continuous_integral_continuousMap Q).continuousAt.tendsto.comp
    (finiteDimLaw_moments_and_weak q hq x (fun j => (v j:ℝ)) (fun _ _ h => hv h)
      (fun j => (v j).property)).2
  have thr : Tendsto (fun l : ℕ => ‖F‖*(defectConstant D q*gap/(↑(l+1:ℕ):ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero,Function.comp_def] using (tendsto_const_nhds.div_atTop
      ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp (tendsto_add_atTop_nat 1))).const_mul ‖F‖
  have hoc := le_of_tendsto_of_tendsto' (tP.sub tQ).abs thr
    (fun l => grid_fdd_conditional_bound (Nat.succ_pos l) q hq (floorGrid x (l+1)) n v hv u hu F)
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hoc (abs_nonneg _)))

def evalHistory {Ω : Type*} (Y : ℝ≥0→Ω→Cube S) {m : ℕ} (v : Fin m→ℝ≥0) (p : Ω) :
    Cube (Fin m × S) := fun a => Y (v a.1) p a.2

omit [Fintype S] [DecidableEq S] in
theorem measurable_evalHistory {Ω : Type*} [MeasurableSpace Ω]
    (Y : ℝ≥0→Ω→Cube S) (hY : ∀ t, Measurable (Y t)) {m : ℕ} (v : Fin m→ℝ≥0) :
    Measurable (evalHistory Y v) :=
  Measurable.of_eval fun a => (measurable_pi_apply a.2).comp (hY _)

theorem conditional_history_of_realizes {D k : ℕ} (q : S→S→ℝ) (hq : ∀ i j, 0≤q i j)
    (x : Cube S) (P : ProbabilityMeasure (Path S)) (Y : ℝ≥0→Path S→Cube S)
    (hY : ∀ t, Measurable (Y t)) (hObs : realizes q hq x P Y)
    (n : Counts S D) (v : Fin (k+1)→ℝ≥0) (hv : Monotone v)
    (u : ℝ≥0) (hu : v (Fin.last k)≤u) (F : C(Cube (Fin (k+1) × S),ℝ)) :
    (∫ p, F (evalHistory Y v p)*atom n (Y u p) ∂(P : Measure _)) =
      ∫ p, F (evalHistory Y v p)*
        lineageOperator q hq ((u:ℝ)-v (Fin.last k)) n (Y (v (Fin.last k)) p) ∂(P : Measure _) := by
  let w := snocDates v u
  let G := lineageOperator q hq ((u:ℝ)-v (Fin.last k)) n
  have hg₁ (p : Path S) : snocTest F (atom n) (evalHistory Y w p) =
      F (evalHistory Y v p)*atom n (Y u p) := by
    simp only [snocTest,ContinuousMap.mul_apply,ContinuousMap.comp_apply]
    have hl : priorHistory (evalHistory Y w p) = evalHistory Y v p := by funext a; simp [w,snocDates,evalHistory,priorHistory]
    have hr : atDate (Fin.last (k+1)) (evalHistory Y w p) = Y u p := by funext i; simp [w,snocDates,evalHistory,atDate]
    rw [hl,hr]
  have hg₂ (p : Path S) : priorTest F G (evalHistory Y v p) =
      F (evalHistory Y v p)*G (Y (v (Fin.last k)) p) := rfl
  have hleft := hObs ⟨k+2,⟨w,snocDates_mono v hv u hu⟩⟩
  have hright := hObs ⟨k+1,⟨v,hv⟩⟩
  rw [show (fun p => F (evalHistory Y v p)*atom n (Y u p)) = (fun p => snocTest F (atom n) (evalHistory Y w p)) from funext (fun p => (hg₁ p).symm),
    show (fun p => F (evalHistory Y v p)*G (Y (v (Fin.last k)) p)) = (fun p => priorTest F G (evalHistory Y v p)) from funext (fun p => (hg₂ p).symm)]
  rw [← integral_map (measurable_evalHistory Y hY w).aemeasurable
    (snocTest F (atom n)).continuous.measurable.aestronglyMeasurable,
    ← integral_map (measurable_evalHistory Y hY v).aemeasurable
    (priorTest F G).continuous.measurable.aestronglyMeasurable]
  change (∫ z, snocTest F (atom n) z ∂Measure.map (evalHistory Y w) (P : Measure _)) =
    ∫ z, priorTest F G z ∂Measure.map (evalHistory Y v) (P : Measure _)
  rw [show Measure.map (evalHistory Y w) (P : Measure _) = _ from hleft,
      show Measure.map (evalHistory Y v) (P : Measure _) = _ from hright]
  exact limit_fdd_conditional q hq x n v hv u hu F

def weighted {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Y : ℝ≥0→Ω→Cube S)
    (W : Ω→ℝ) (t : ℝ≥0) (G : C(Cube S,ℝ)) : ℝ :=
  ∫ p, W p*G (Y t p) ∂P

omit [DecidableEq S] in
private theorem weighted_integrable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (Y : ℝ≥0→Ω→Cube S) (hY : ∀ t, Measurable (Y t))
    (W : Ω→ℝ) (hW : Measurable W) (C : ℝ) (hC : ∀ w, ‖W w‖≤C)
    (t : ℝ≥0) (G : C(Cube S,ℝ)) : Integrable (fun p => W p*G (Y t p)) P :=
  Integrable.of_bound (hW.mul (G.continuous.measurable.comp (hY t))).aestronglyMeasurable
    (C*‖G‖) (Eventually.of_forall fun w => by
      rw [norm_mul]; exact mul_le_mul (hC w) (ContinuousMap.norm_coe_le_norm G _) (norm_nonneg _) (by
        exact (norm_nonneg _).trans (hC w)))

omit [DecidableEq S] in
theorem weighted_continuous {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (Y : ℝ≥0→Ω→Cube S) (hY : ∀ t, Measurable (Y t))
    (hYC : ∀ w, Continuous (fun t => Y t w))
    (W : Ω→ℝ) (hW : Measurable W) (C : ℝ) (hC : ∀ w, ‖W w‖≤C)
    (G : C(Cube S,ℝ)) : Continuous (fun t => weighted P Y W t G) := by
  apply continuous_of_dominated (bound:=fun _ => C*‖G‖)
  · exact fun t => (weighted_integrable P Y hY W hW C hC t G).aestronglyMeasurable
  · intro t
    exact Eventually.of_forall fun w => by
      rw [norm_mul]
      exact mul_le_mul (hC w) (ContinuousMap.norm_coe_le_norm G _) (norm_nonneg _) ((norm_nonneg _).trans (hC w))
  · exact integrable_const _
  · exact Eventually.of_forall fun w => continuous_const.mul (G.continuous.comp (hYC w))

omit [DecidableEq S] in
theorem weighted_sum {Ω E : Type*} [MeasurableSpace Ω] [Fintype E]
    (P : Measure Ω) [IsFiniteMeasure P] (Y : ℝ≥0→Ω→Cube S) (hY : ∀ t, Measurable (Y t))
    (W : Ω→ℝ) (hW : Measurable W) (C : ℝ) (hC : ∀ w, ‖W w‖≤C) (t : ℝ≥0)
    (a : E→ℝ) (G : E→C(Cube S,ℝ)) :
    weighted P Y W t (∑ e, a e • G e) = ∑ e, a e*weighted P Y W t (G e) := by
  simp only [weighted,ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul,mul_sum]
  simp_rw [mul_left_comm (W _) (a _)]
  rw [integral_finsetSum]
  · simp only [integral_const_mul]
  · intro e _
    exact (weighted_integrable P Y hY W hW C hC t (G e)).const_mul _

def elapsed (s : ℝ≥0) (r : ℝ) : ℝ≥0 := s + Real.toNNReal r

theorem elapsed_nonneg_coe (s : ℝ≥0) (t : ℝ) (ht : 0≤t) :
    ((elapsed s t:ℝ≥0):ℝ)=(s:ℝ)+t := by simp [elapsed,Real.coe_toNNReal _ ht]

theorem elapsed_zero (s : ℝ≥0) : elapsed s 0=s := by simp [elapsed]

def HistoryDynkin (q : S→S→ℝ) (hq : ∀ i j, 0≤q i j)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Y : ℝ≥0→Ω→Cube S) : Prop :=
  ∀ {D k : ℕ} (n : Counts S D) (v : Fin (k+1)→ℝ≥0), Monotone v →
    ∀ (F : C(Cube (Fin (k+1) × S),ℝ)) (r : ℝ), 0≤r →
      let s := v (Fin.last k)
      let W := fun p => F (evalHistory Y v p)
      weighted P Y W (elapsed s r) (atom n) =
        weighted P Y W s (atom n) +
          ∫ u in 0..r, weighted P Y W (elapsed s u) (generatorOn q hq n)

private theorem hasDerivAt_historyModel {D : ℕ} (q : S→S→ℝ)
    (hq : ∀ i j, 0≤q i j) (c : Counts S D→ℝ) (r : ℝ) (n : Counts S D) :
    HasDerivAt (fun u => ∑ y, (spatialChain D q hq).semigroup u n y*c y)
      (∑ y, (spatialChain D q hq).Q n y *
        ∑ z, (spatialChain D q hq).semigroup r y z*c z) r := by
  let R := spatialChain D q hq
  have h := HasDerivAt.fun_sum (u:=univ)
    (fun y _ => (R.hasDerivAt_semigroup' r n y).mul_const (c y))
  have he : (∑ y, (R.Q * R.semigroup r) n y*c y) =
       ∑ y, R.Q n y * ∑ z, R.semigroup r y z*c z := by
    simp only [Matrix.mul_apply,sum_mul,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro y _
    apply sum_congr rfl
    intro z _
    ring
  rw [← show _ = _ from he]
  exact h

theorem historyDynkin_of_realizes (q : S→S→ℝ) (hq : ∀ i j, 0≤q i j)
    (x : Cube S) (P : ProbabilityMeasure (Path S)) (Y : ℝ≥0→Path S→Cube S)
    (hY : ∀ t, Measurable (Y t)) (hObs : realizes q hq x P Y) :
    HistoryDynkin q hq (P : Measure _) Y := by
  intro D k n v hv F r hr
  dsimp only
  let s := v (Fin.last k)
  let W := fun p => F (evalHistory Y v p)
  let c (y : Counts S D) := weighted (P : Measure _) Y W s (atom y)
  let R := spatialChain D q hq
  let m (r : ℝ) (n : Counts S D) := ∑ y, R.semigroup r n y*c y
  have hW : Measurable W := F.continuous.measurable.comp (measurable_evalHistory Y hY v)
  have hWb (p : Path S) : ‖W p‖≤‖F‖ := ContinuousMap.norm_coe_le_norm F _
  have hm (u : ℝ) (hu : 0≤u) (y : Counts S D) :
      weighted (P : Measure _) Y W (elapsed s u) (atom y)=m u y := by
    have hs : s≤elapsed s u := le_self_add
    have hh := conditional_history_of_realizes q hq x P Y hY hObs y v hv (elapsed s u) hs F
    change weighted (P : Measure _) Y W (elapsed s u) (atom y)=
      weighted (P : Measure _) Y W s (lineageOperator q hq ((elapsed s u:ℝ)-(s:ℝ)) y) at hh
    rw [elapsed_nonneg_coe s u hu,add_sub_cancel_left] at hh
    rw [hh]
    unfold lineageOperator
    exact weighted_sum (P : Measure _) Y hY W hW ‖F‖ hWb s _ atom
  have hg (u : ℝ) (hu : 0≤u) :
      weighted (P : Measure _) Y W (elapsed s u) (generatorOn q hq n) =
        ∑ y, R.Q n y*m u y := by
    unfold generatorOn
    rw [weighted_sum (P : Measure _) Y hY W hW ‖F‖ hWb]
    simp only [hm u hu,R]
  have hder (u : ℝ) (y : Counts S D) : HasDerivAt (fun v => m v y) (∑ a, R.Q y a*m u a) u :=
    hasDerivAt_historyModel q hq c u y
  have hC (y : Counts S D) : Continuous (fun u => m u y) :=
    continuous_iff_continuousAt.mpr fun u => (hder u y).continuousAt
  have hftc : (∫ u in (0:ℝ)..r, ∑ y, R.Q n y*m u y)=m r n-m 0 n :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u _ => hder u n) ((continuous_finsetSum _ fun y _ => continuous_const.mul (hC y)).intervalIntegrable _ _)
  have hi : (∫ u in (0:ℝ)..r, weighted (P : Measure _) Y W (elapsed s u) (generatorOn q hq n))=
      ∫ u in (0:ℝ)..r, ∑ y, R.Q n y*m u y := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le hr] at hu
    exact hg u hu.1
  change weighted (P : Measure _) Y W (elapsed s r) (atom n) =
    weighted (P : Measure _) Y W s (atom n) +
      ∫ u in (0:ℝ)..r, weighted (P : Measure _) Y W (elapsed s u) (generatorOn q hq n)
  rw [hm r hr,hi,hftc,← hm 0 le_rfl,elapsed_zero]
  ring

theorem historyDynkin_conditional {Ω : Type*} [MeasurableSpace Ω]
    (P : ProbabilityMeasure Ω) (Y : ℝ≥0→Ω→Cube S)
    (hY : ∀ t, Measurable (Y t)) (hC : ∀ p, Continuous (fun t => Y t p))
    (q : S→S→ℝ) (hq : ∀ i j, 0≤q i j)
    (hD : HistoryDynkin q hq (P : Measure _) Y)
    {D k : ℕ} (n : Counts S D) (v : Fin (k+1)→ℝ≥0) (hv : Monotone v)
    (u : ℝ≥0) (hu : v (Fin.last k)≤u) (F : C(Cube (Fin (k+1) × S),ℝ)) :
    let s := v (Fin.last k)
    let W := fun p => F (evalHistory Y v p)
    weighted (P : Measure _) Y W u (atom n)=
      weighted (P : Measure _) Y W s (lineageOperator q hq ((u:ℝ)-(s:ℝ)) n) := by
  dsimp only
  let s := v (Fin.last k)
  let W := fun p => F (evalHistory Y v p)
  let R := spatialChain D q hq
  let m (r : ℝ) (y : Counts S D) := weighted (P : Measure _) Y W (elapsed s r) (atom y)
  have hW : Measurable W := F.continuous.measurable.comp (measurable_evalHistory Y hY v)
  have hWb (p : Ω) : ‖W p‖≤‖F‖ := ContinuousMap.norm_coe_le_norm F _
  have hcont (y : Counts S D) : Continuous (fun r => m r y) := by
    change Continuous ((fun t => weighted (P : Measure Ω) Y W t (atom y)) ∘ elapsed s)
    apply (weighted_continuous (P : Measure Ω) Y hY hC W hW ‖F‖ hWb (atom y)).comp
    unfold elapsed
    exact continuous_const.add ((continuous_id.max continuous_const).subtype_mk _)
  have hg (r : ℝ) (y : Counts S D) :
      weighted (P : Measure _) Y W (elapsed s r) (generatorOn q hq y) = ∑ z, R.Q y z*m r z := by
    unfold generatorOn
    exact weighted_sum (P : Measure _) Y hY W hW ‖F‖ hWb _ _ atom
  have he (r : ℝ) (hr : 0≤r) (y : Counts S D) :
      m r y=weighted (P : Measure _) Y W s (atom y) + ∫ a in (0:ℝ)..r, ∑ z, R.Q y z*m a z := by
    have h := hD y v hv F r hr
    change m r y=weighted (P : Measure _) Y W s (atom y) +
      ∫ a in (0:ℝ)..r, weighted (P : Measure _) Y W (elapsed s a) (generatorOn q hq y) at h
    simpa only [hg] using h
  let T : ℝ := (u:ℝ)-(s:ℝ)
  have hT : 0≤T := sub_nonneg.mpr (show (s:ℝ)≤(u:ℝ) from hu)
  have hd (r : ℝ) (hr : 0≤r) (y : Counts S D) :
      HasDerivWithinAt (fun a => m a y) (∑ z, R.Q y z*m r z) (Set.Ici r) r := by
    have hc : Continuous (fun a => ∑ z, R.Q y z*m a z) :=
      continuous_finsetSum _ fun z _ => continuous_const.mul (hcont z)
    have hd := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 r)
      hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
    apply (hd.const_add (weighted (P : Measure _) Y W s (atom y))).hasDerivWithinAt.congr_of_mem _ (le_refl r)
    intro a ha
    exact he a (hr.trans ha) y
  have heq := StructuredFlemingViotHorizon.terminal_ode_duality R m T hT hcont hd n
  have hElapsed : elapsed s T=u := by
    apply NNReal.eq
    rw [elapsed_nonneg_coe s T hT]
    dsimp [T]
    ring
  have hR : weighted (P : Measure _) Y W s (lineageOperator q hq T n) =
      ∑ y, R.semigroup T n y * m 0 y := by
    unfold lineageOperator m
    rw [elapsed_zero]
    exact weighted_sum (P : Measure _) Y hY W hW ‖F‖ hWb s _ atom
  change weighted (P : Measure _) Y W u (atom n)=weighted (P : Measure _) Y W s (lineageOperator q hq T n)
  rw [hR,← heq]
  exact (congrArg (fun r => weighted (P : Measure _) Y W r (atom n)) hElapsed).symm

def observationLaw {Ω : Type*} [MeasurableSpace Ω]
    (P : ProbabilityMeasure Ω) (Y : ℝ≥0→Ω→Cube S) {m : ℕ} (v : Fin m→ℝ≥0) :
    ProbabilityMeasure (Cube (Fin m × S)) := P.map (evalHistory Y v)

omit [DecidableEq S] in
theorem cubeMonomial_snoc {k : ℕ} (e : Fin (k+2) × S→ℕ) (z : Cube (Fin (k+2) × S)) :
    cubeMonomial e z =
      snocTest (cubeMonomial (fun a => e (a.1.castSucc,a.2)))
        (cubeMonomial (fun a => e (Fin.last (k+1),a))) z := by
  simp only [snocTest,priorHistory,atDate,ContinuousMap.mul_apply,ContinuousMap.comp_apply,
    ContinuousMap.coe_mk,cubeMonomial_apply]
  rw [Fintype.prod_prod_type,Fin.prod_univ_castSucc,Fintype.prod_prod_type]

theorem history_last_conditional_integral {Ω : Type*} [MeasurableSpace Ω]
    (P : ProbabilityMeasure Ω) (Y : ℝ≥0→Ω→Cube S)
    (hY : ∀ t, Measurable (Y t)) (hC : ∀ p, Continuous (fun t => Y t p))
    (q : S→S→ℝ) (hq : ∀ i j, 0≤q i j) (hD : HistoryDynkin q hq (P : Measure _) Y)
    {D k : ℕ} (n : Counts S D) (v : Fin (k+1)→ℝ≥0) (hv : Monotone v)
    (u : ℝ≥0) (hu : v (Fin.last k)≤u) (F : C(Cube (Fin (k+1) × S),ℝ)) :
    (∫ z, snocTest F (atom n) z ∂(observationLaw P Y (snocDates v u) : Measure _)) =
      ∫ z, priorTest F (lineageOperator q hq ((u:ℝ)-v (Fin.last k)) n) z
        ∂(observationLaw P Y v : Measure _) := by
  simp only [observationLaw,ProbabilityMeasure.toMeasure_map]
  rw [integral_map (measurable_evalHistory Y hY (snocDates v u)).aemeasurable
      (snocTest F (atom n)).continuous.measurable.aestronglyMeasurable,
    integral_map (measurable_evalHistory Y hY v).aemeasurable
      (priorTest F (lineageOperator q hq ((u:ℝ)-v (Fin.last k)) n)).continuous.measurable.aestronglyMeasurable]
  have lh (p : Ω) : priorHistory (evalHistory Y (snocDates v u) p)=evalHistory Y v p := by
    funext a
    simp [priorHistory,evalHistory,snocDates]
  have rh (p : Ω) : atDate (Fin.last (k+1)) (evalHistory Y (snocDates v u) p)=Y u p := by
    funext i
    simp [atDate,evalHistory,snocDates]
  simp only [snocTest,ContinuousMap.mul_apply,ContinuousMap.comp_apply,lh,rh]
  exact historyDynkin_conditional P Y hY hC q hq hD n v hv u hu F

theorem one_date_moment_of_historyDynkin {Ω : Type*} [MeasurableSpace Ω]
    (P : ProbabilityMeasure Ω) (Y : ℝ≥0→Ω→Cube S)
    (hY : ∀ t, Measurable (Y t)) (hC : ∀ p, Continuous (fun t => Y t p))
    (q : S→S→ℝ) (hq : ∀ i j, 0≤q i j) (hD : HistoryDynkin q hq (P : Measure _) Y)
    (x : Cube S) (h0 : Y 0 =ᵐ[(P : Measure Ω)] fun _ => x)
    {D : ℕ} (n : Counts S D) (t : ℝ≥0) :
    (∫ p, atom n (Y t p) ∂(P : Measure Ω)) = lineageOperator q hq (t:ℝ) n x := by
  let v : Fin 1→ℝ≥0 := fun _ => 0
  have h := historyDynkin_conditional P Y hY hC q hq hD n v (fun _ _ _ => le_rfl) t
    (show 0≤t from t.property) (1 : C(Cube (Fin 1 × S),ℝ))
  simp [v,weighted] at h
  rw [h]
  have hh : (fun p => lineageOperator q hq (t:ℝ) n (Y 0 p)) =ᵐ[(P : Measure Ω)]
      fun _ => lineageOperator q hq (t:ℝ) n x := h0.fun_comp _
  rw [integral_congr_ae hh]
  simp

theorem observationLaw_unique {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : ProbabilityMeasure Ω) (P' : ProbabilityMeasure Ω')
    (Y : ℝ≥0→Ω→Cube S) (Y' : ℝ≥0→Ω'→Cube S)
    (hY : ∀ t, Measurable (Y t)) (hY' : ∀ t, Measurable (Y' t))
    (hC : ∀ p, Continuous (fun t => Y t p)) (hC' : ∀ p, Continuous (fun t => Y' t p))
    (q : S→S→ℝ) (hq : ∀ i j, 0≤q i j)
    (hD : HistoryDynkin q hq (P : Measure _) Y) (hD' : HistoryDynkin q hq (P' : Measure _) Y')
    (x : Cube S) (h0 : Y 0 =ᵐ[(P : Measure Ω)] fun _ => x)
    (h0' : Y' 0 =ᵐ[(P' : Measure Ω')] fun _ => x) :
    ∀ {m : ℕ} (v : Fin m→ℝ≥0), Monotone v → observationLaw P Y v = observationLaw P' Y' v := by
  intro m
  induction m with
  | zero =>
    intro v hv
    apply cube_moment_determination
    intro n
    simp [cubeMonomial]
  | succ m ih =>
    intro w hw
    apply cube_moment_determination
    intro e
    cases m with
    | zero =>
      let n := fun a => e (0,a)
      let N : Counts S (∑ a,n a) := ⟨n,le_rfl⟩
      have he (z : Cube (Fin 1 × S)) : cubeMonomial e z = atom N (atDate 0 z) := by
        simp only [atom,cubeMonomial_apply,N,n,atDate,ContinuousMap.coe_mk]
        rw [Fintype.prod_prod_type]
        simp
      have hp : (∫ z, cubeMonomial e z ∂(observationLaw P Y w : Measure _)) =
          ∫ p, atom N (Y (w 0) p) ∂(P : Measure _) := by
        rw [show (fun z => cubeMonomial e z) = fun z => atom N (atDate 0 z) from funext he]
        simp only [observationLaw,ProbabilityMeasure.toMeasure_map]
        exact integral_map (measurable_evalHistory Y hY w).aemeasurable
          ((atom N).continuous.comp (atDate 0).continuous).measurable.aestronglyMeasurable
      have hp' : (∫ z, cubeMonomial e z ∂(observationLaw P' Y' w : Measure _)) =
          ∫ p, atom N (Y' (w 0) p) ∂(P' : Measure _) := by
        rw [show (fun z => cubeMonomial e z) = fun z => atom N (atDate 0 z) from funext he]
        simp only [observationLaw,ProbabilityMeasure.toMeasure_map]
        exact integral_map (measurable_evalHistory Y' hY' w).aemeasurable
          ((atom N).continuous.comp (atDate 0).continuous).measurable.aestronglyMeasurable
      rw [hp,hp',one_date_moment_of_historyDynkin P Y hY hC q hq hD x h0,
        one_date_moment_of_historyDynkin P' Y' hY' hC' q hq hD' x h0']
    | succ k =>
      let v := Fin.init w
      let u := w (Fin.last (k+1))
      have hv : Monotone v := fun _ _ h => hw (Fin.castSucc_le_castSucc_iff.mpr h)
      have hu : v (Fin.last k)≤u := hw (Fin.le_last _)
      have hd : snocDates v u=w := Fin.snoc_init_self w
      let e₀ := fun a : Fin (k+1) × S => e (a.1.castSucc,a.2)
      let e₁ := fun i : S => e (Fin.last (k+1),i)
      let n : Counts S (∑ i,e₁ i) := ⟨e₁,le_rfl⟩
      let F := cubeMonomial e₀
      have he (z : Cube (Fin (k+2) × S)) : cubeMonomial e z = snocTest F (atom n) z :=
        cubeMonomial_snoc e z
      rw [show (fun z => cubeMonomial e z) = fun z => snocTest F (atom n) z from funext he,← hd]
      rw [history_last_conditional_integral P Y hY hC q hq hD n v hv u hu F,
          history_last_conditional_integral P' Y' hY' hC' q hq hD' n v hv u hu F,ih v hv]

def initialHistory (x : Cube S) : Cube (Fin 1 × S) := fun a => x a.2

def zeroDates : Fin 1→ℝ := fun _ => 0

theorem gridLaw_zero_measure {N : ℕ} (hN : 0<N) (q : S→S→ℝ) (hq : ∀ i j, 0≤q i j)
    (k : Grid S N) :
    (gridLaw hN q hq k zeroDates (fun _ _ _ => le_rfl) (fun _ => le_rfl) : Measure _) =
      Measure.dirac (initialHistory (gridCube hN k)) := by
  classical
  let : MeasurableSpace (Grid S N) := ⊤
  have : DiscreteMeasurableSpace (Grid S N) := ⟨fun _ => trivial⟩
  rw [StructuredMoranSkorokhodLimit.grid_law_eq_fdd hN q hq k zeroDates
      (fun _ _ _ => le_rfl) (fun _ => le_rfl)]
  let R := chain hN q hq
  let y : Fin 1→Grid S N := fun _ => k
  have hf : R.fdd k zeroDates = Measure.dirac y := by
    apply Measure.ext_of_singleton
    intro z
    have he : z 0=k ↔ z=y := by
      constructor
      · intro h
        funext j
        fin_cases j
        exact h
      · rintro rfl
        rfl
    rw [R.fdd_apply_singleton, R.fddMass_one]
    simp only [zeroDates,R.semigroup_zero,Matrix.one_apply]
    by_cases hz : z=y
    · subst z
      simp [y]
    · have hzk : k≠z 0 := fun hh => hz (he.mp hh.symm)
      simp [hzk,Measure.dirac_apply',Ne.symm hz]
  change Measure.map (historyCube hN) (R.fdd k zeroDates)=_
  rw [hf,Measure.map_dirac' (Measurable.of_discrete : Measurable (historyCube (S:=S) (m:=1) hN))]
  rfl

theorem finiteDimLaw_zero_measure (q : S→S→ℝ) (hq : ∀ i j, 0≤q i j) (x : Cube S) :
    (finiteDimLaw q hq x zeroDates (fun _ _ _ => le_rfl) (fun _ => le_rfl) : Measure _) =
      Measure.dirac (initialHistory x) := by
  let dir (z : Cube S) : ProbabilityMeasure (Cube (Fin 1 × S)) :=
    ⟨Measure.dirac (initialHistory z),inferInstance⟩
  have hc : Continuous dir := by
    apply ProbabilityMeasure.continuous_iff_forall_continuousMap_continuous_integral.mpr
    intro F
    change Continuous (fun z => ∫ w, F w ∂Measure.dirac (initialHistory z))
    have he : (fun z => ∫ w, F w ∂Measure.dirac (initialHistory z)) = fun z => F (initialHistory z) := by
      funext z
      exact integral_dirac' _ _ F.continuous.measurable.stronglyMeasurable
    rw [he]
    exact F.continuous.comp (continuous_pi fun a => continuous_apply a.2)
  have ht := hc.continuousAt.tendsto.comp (tendsto_floorGrid x)
  have ht' := (finiteDimLaw_moments_and_weak q hq x zeroDates (fun _ _ _ => le_rfl) (fun _ => le_rfl)).2
  have he (l : ℕ) :
      dir (gridCube (Nat.succ_pos l) (floorGrid x (l+1))) =
        gridLaw (Nat.succ_pos l) q hq (floorGrid x (l+1)) zeroDates (fun _ _ _ => le_rfl) (fun _ => le_rfl) :=
    ProbabilityMeasure.toMeasure_injective (gridLaw_zero_measure (Nat.succ_pos l) q hq (floorGrid x (l+1))).symm
  exact congrArg ProbabilityMeasure.toMeasure (tendsto_nhds_unique ht' (ht.congr he))

theorem initial_of_realizes (q : S→S→ℝ) (hq : ∀ i j, 0≤q i j)
    (x : Cube S) (P : ProbabilityMeasure (Path S)) (Y : ℝ≥0→Path S→Cube S)
    (hY : ∀ t, Measurable (Y t)) (hObs : realizes q hq x P Y) :
    Y 0 =ᵐ[(P : Measure _)] (fun _ => x) := by
  let v : Fin 1→ℝ≥0 := fun _ => 0
  have hv : Monotone v := fun _ _ _ => le_rfl
  have he : Measure.map (evalHistory Y v) (P : Measure _) = Measure.dirac (initialHistory x) :=
    (hObs ⟨1,⟨v,hv⟩⟩).trans (finiteDimLaw_zero_measure q hq x)
  have hy : Measure.map (Y 0) (P : Measure _) = Measure.dirac x := by
    have hm := (atDate (S:=S) (0:Fin 1)).continuous.measurable
    change Measure.map ((atDate (0:Fin 1)) ∘ evalHistory Y v) (P : Measure _) = _
    rw [← Measure.map_map hm (measurable_evalHistory Y hY v),he,Measure.map_dirac' hm]
    rfl
  change ∀ᵐ p ∂(P : Measure (Path S)), Y 0 p=x
  rw [ae_iff]
  change (↑P : Measure (Path S)) ((Y 0) ⁻¹' ({x}ᶜ))=0
  rw [← Measure.map_apply (hY 0) (measurableSet_singleton x).compl,hy,
    Measure.dirac_apply' _ (measurableSet_singleton x).compl]
  simp

open Rhone.MarkovChain.External.RandomTrees.Skorokhod
open StructuredMoranSkorokhodLimit (continuousTrajectory continuousMesh meshCalendar meshTransform
  measurable_continuousTrajectory measurable_continuousMesh monotone_meshCalendar continuous_meshTransform)

omit [DecidableEq S] in
theorem map_continuousMesh_observation {U : Type*} [MeasurableSpace U] (P₁ : ProbabilityMeasure U)
    (Z : ℝ≥0→U→Cube S) (hZ : ∀ t, Measurable (Z t))
    {T : ℝ} (hT : 0<T) [MeasurableSpace (D T (Cube S))] [BorelSpace (D T (Cube S))]
    (m : ℕ) :
    P₁.map (continuousMesh Z hT m)=
      (observationLaw P₁ Z (meshCalendar hT m)).map (meshTransform hT m) := by
  apply ProbabilityMeasure.toMeasure_injective
  change Measure.map (meshTransform hT m ∘ evalHistory Z (meshCalendar hT m)) (P₁ : Measure _) =
    Measure.map (meshTransform hT m)
      (Measure.map (evalHistory Z (meshCalendar hT m)) (P₁ : Measure _))
  exact (Measure.map_map (continuous_meshTransform (S:=S) hT m).measurable
    (measurable_evalHistory Z hZ _)).symm

omit [DecidableEq S] in
theorem continuousMesh_weak_trajectory {U : Type*} [MeasurableSpace U] (P₁ : ProbabilityMeasure U)
    (Z : ℝ≥0→U→Cube S) (hZ : ∀ t, Measurable (Z t)) (hc : ∀ p, Continuous (fun t => Z t p))
    {T : ℝ} (hT : 0<T) [MeasurableSpace (D T (Cube S))] [BorelSpace (D T (Cube S))]
    : Tendsto (fun m => P₁.map (continuousMesh Z hT m)) atTop (𝓝 (P₁.map (continuousTrajectory (T:=T) Z hc))) := by
  exact (tendstoInDistribution_of_ae_tendsto
    (fun m => (measurable_continuousMesh Z hZ hT m).aemeasurable)
    (measurable_continuousTrajectory Z hZ hc hT).aemeasurable
    (Eventually.of_forall fun p => tendsto_observeUniformMesh_of_continuous hT
      (continuousTrajectory (T:=T) Z hc p)
      ((hc p).comp (continuous_subtype_val.subtype_mk _)))).tendsto

theorem continuous_law_unique {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : ProbabilityMeasure Ω) (P' : ProbabilityMeasure Ω')
    (Y : ℝ≥0→Ω→Cube S) (Y' : ℝ≥0→Ω'→Cube S)
    (hY : ∀ t, Measurable (Y t)) (hY' : ∀ t, Measurable (Y' t))
    (hC : ∀ p, Continuous (fun t => Y t p)) (hC' : ∀ p, Continuous (fun t => Y' t p))
    (q : S→S→ℝ) (hq : ∀ i j, 0≤q i j)
    (hD : HistoryDynkin q hq (P : Measure _) Y) (hD' : HistoryDynkin q hq (P' : Measure _) Y')
    (x : Cube S) (h0 : Y 0 =ᵐ[(P : Measure Ω)] fun _ => x)
    (h0' : Y' 0 =ᵐ[(P' : Measure Ω')] fun _ => x)
    {T : ℝ} (hT : 0<T) [MeasurableSpace (D T (Cube S))] [BorelSpace (D T (Cube S))] :
    P.map (continuousTrajectory (T:=T) Y hC)=P'.map (continuousTrajectory (T:=T) Y' hC') := by
  apply tendsto_nhds_unique (continuousMesh_weak_trajectory P Y hY hC hT)
  apply (continuousMesh_weak_trajectory P' Y' hY' hC' hT).congr
  intro m
  rw [map_continuousMesh_observation P Y hY hT, map_continuousMesh_observation P' Y' hY' hT]
  rw [observationLaw_unique P P' Y Y' hY hY' hC hC' q hq hD hD' x h0 h0'
    (meshCalendar hT m) (monotone_meshCalendar hT m)]

theorem diffusion_identification (q : S→S→ℝ) (hq : ∀ i j, 0≤q i j) (x : Cube S) :
    ∃ (P : ProbabilityMeasure (Path S)) (Y : ℝ≥0→Path S→Cube S),
      (∀ t, Measurable (Y t)) ∧ (∀ p, Continuous (fun t => Y t p)) ∧
      Y 0 =ᵐ[(P : Measure _)] (fun _ => x) ∧
      HistoryDynkin q hq (P : Measure _) Y ∧ realizes q hq x P Y := by
  obtain ⟨P,Y,hY,hC,hObs⟩ :=
    StructuredMoranContinuousProcess.exists_continuous_spatial_frequency_process q hq x
  exact ⟨P,Y,hY,hC,initial_of_realizes q hq x P Y hY hObs,
    historyDynkin_of_realizes q hq x P Y hY hObs,hObs⟩

end Rhone.Probability.StructuredMoranDiffusionProblem
