module
public import Rhone.MarkovChain.Structured.StructuredMoranHigherMoments
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import Mathlib.Algebra.MvPolynomial.Eval
public import Rhone.MarkovChain.FiniteDimLaw

@[expose] public section
noncomputable section

open MeasureTheory Filter Topology Finset Set
open scoped Matrix

namespace Rhone.Probability.StructuredMoranCompactFDD

abbrev Cube (I : Type*) := I → Set.Icc (0:ℝ) 1

variable {I : Type*} [Fintype I]

def coord (i : I) : C(Cube I, ℝ) :=
  ⟨fun x => (x i:ℝ), continuous_subtype_val.comp (continuous_apply i)⟩

def cubeMonomial (n : I→ℕ) : C(Cube I,ℝ) := ∏ i, (coord i)^(n i)

def polynomialMap : MvPolynomial I ℝ →ₐ[ℝ] C(Cube I,ℝ) := MvPolynomial.aeval coord

private theorem polynomial_algebra_separates : (polynomialMap (I:=I)).range.SeparatesPoints := by
  intro x y hxy
  obtain ⟨i, hi⟩ : ∃ i, x i≠y i := by
    by_contra! hn
    exact hxy (funext hn)
  refine ⟨(coord i : Cube I → ℝ), ⟨coord i, ⟨MvPolynomial.X i, by simp [polynomialMap]⟩, rfl⟩, ?_⟩
  exact fun e => hi (Subtype.ext e)

private theorem integral_continuous_tests (μ : ProbabilityMeasure (Cube I)) :
    Continuous (fun f : C(Cube I,ℝ) => ∫ x, f x ∂(μ : Measure (Cube I))) := by
  apply LipschitzWith.continuous (K:=1)
  apply LipschitzWith.of_dist_le_mul
  intro f g
  rw [NNReal.coe_one,one_mul,dist_eq_norm,dist_eq_norm,← integral_sub
    (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  have hb : ∀ x, ‖f x-g x‖ ≤ ‖f-g‖ := fun x => ContinuousMap.norm_coe_le_norm (f-g) x
  simpa using norm_integral_le_of_norm_le_const (μ := (μ:Measure (Cube I))) (Filter.Eventually.of_forall hb)

theorem cube_moment_determination (μ ν : ProbabilityMeasure (Cube I))
    (h : ∀ n : I→ℕ, ∫ x, cubeMonomial n x ∂(μ : Measure (Cube I)) =
      ∫ x, cubeMonomial n x ∂(ν : Measure (Cube I))) : μ=ν := by
  classical
  have hpoly (p : MvPolynomial I ℝ) :
      ∫ x, polynomialMap p x ∂(μ : Measure (Cube I)) =
        ∫ x, polynomialMap p x ∂(ν : Measure (Cube I)) := by
    induction p using MvPolynomial.monomial_add_induction_on with
    | C a => simp
    | monomial_add a b f _ _ ih =>
      have hm : polynomialMap (MvPolynomial.monomial a b) = b • cubeMonomial a := by
        simp only [polynomialMap,MvPolynomial.aeval_monomial,Algebra.smul_def]
        congr 1
        unfold cubeMonomial Finsupp.prod
        apply Finset.prod_subset (subset_univ _)
        intro i _ hi
        simp [Finsupp.notMem_support_iff.mp hi]
      rw [map_add,hm]
      simp only [ContinuousMap.add_apply,ContinuousMap.smul_apply,smul_eq_mul]
      rw [integral_add,integral_add,integral_const_mul,integral_const_mul,h,ih] <;>
        exact (by fun_prop : Continuous _) |>.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
  have hclosed : IsClosed {f : C(Cube I,ℝ) |
      ∫ x, f x ∂(μ : Measure (Cube I)) = ∫ x, f x ∂(ν : Measure (Cube I))} :=
    isClosed_eq (integral_continuous_tests μ) (integral_continuous_tests ν)
  have hall (f : C(Cube I,ℝ)) :
      ∫ x, f x ∂(μ : Measure (Cube I)) = ∫ x, f x ∂(ν : Measure (Cube I)) := by
    have hf := ContinuousMap.continuousMap_mem_subalgebra_closure_of_separatesPoints
      (polynomialMap (I:=I)).range polynomial_algebra_separates f
    have hsub : ((polynomialMap (I:=I)).range : Set C(Cube I,ℝ)) ⊆
        {f | ∫ x, f x ∂(μ : Measure (Cube I)) = ∫ x, f x ∂(ν : Measure (Cube I))} := by
      rintro _ ⟨p,rfl⟩
      exact hpoly p
    exact closure_minimal hsub hclosed hf
  apply tendsto_nhds_unique (tendsto_const_nhds (x:=μ) (f:=(atTop : Filter ℕ)))
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  have hh : (∫ x, f x ∂(μ : Measure (Cube I))) = ∫ x, f x ∂(ν : Measure (Cube I)) := hall f.toContinuousMap
  rw [← hh]
  exact tendsto_const_nhds

def moments (μ : ProbabilityMeasure (Cube I)) (n : I→ℕ) : ℝ :=
  ∫ x, cubeMonomial n x ∂(μ : Measure (Cube I))

theorem existence_of_moment_limits {α : Type*} (F : Filter α) [F.NeBot]
    (μ : α→ProbabilityMeasure (Cube I)) (v : (I→ℕ)→ℝ)
    (hv : ∀ n, Tendsto (fun a => moments (μ a) n) F (𝓝 (v n))) :
    ∃ ν : ProbabilityMeasure (Cube I), (∀ n, moments ν n = v n) ∧
      Tendsto μ F (𝓝 ν) := by
  let G : ProbabilityMeasure (Cube I) → ((I→ℕ)→ℝ) := moments
  have hG : Continuous G :=
    continuous_pi fun n => ProbabilityMeasure.continuous_integral_continuousMap (cubeMonomial n)
  have hI : Function.Injective G := fun _ _ e => cube_moment_determination _ _ (congrFun e)
  have hE := hG.isClosedEmbedding hI
  have ht : Tendsto (G ∘ μ) F (𝓝 v) := tendsto_pi_nhds.mpr hv
  have hr : v ∈ Set.range G := hE.isClosed_range.mem_of_tendsto ht
    (Eventually.of_forall fun a => Set.mem_range_self (μ a))
  obtain ⟨ν,hν⟩ := hr
  refine ⟨ν,congrFun hν, hE.isEmbedding.tendsto_nhds_iff.mpr ?_⟩
  rwa [hν]

open Rhone.MarkovChain
open StructuredMoranGrid (Grid freq freq_mem chain)
open StructuredMoranHigherMoments
open StructuredFlemingViotHorizon (Counts)

variable {S : Type*} [Fintype S] [DecidableEq S] {N m : ℕ}

def gridCube (hN : 0<N) (k : Grid S N) : Cube S :=
  fun i => ⟨freq (k i),freq_mem hN (k i)⟩

def historyCube (hN : 0<N) (y : Fin m→Grid S N) : Cube (Fin m × S) :=
  fun i => gridCube hN (y i.1) i.2

def gridLaw (hN : 0<N) (q : S→S→ℝ) (hq : ∀ i j, 0≤q i j)
    (k : Grid S N) (t : Fin m→ℝ) (ht : Monotone t) (h0 : ∀ i, 0≤t i) :
    ProbabilityMeasure (Cube (Fin m × S)) := by
  let : MeasurableSpace (Grid S N) := ⊤
  let A := chain hN q hq
  let M : ProbabilityMeasure (Fin m→Grid S N) := ⟨A.fdd k t,A.isProbabilityMeasure_fdd k ht h0⟩
  exact M.map (historyCube hN)

theorem gridLaw_integral (hN : 0<N) (q : S→S→ℝ) (hq : ∀ i j, 0≤q i j)
    (k : Grid S N) (t : Fin m→ℝ) (ht : Monotone t) (h0 : ∀ i, 0≤t i)
    (F : C(Cube (Fin m × S),ℝ)) :
    ∫ z, F z ∂(gridLaw hN q hq k t ht h0 : Measure _) =
      ∑ y, (chain hN q hq).fddMass k t y * F (historyCube hN y) := by
  let : MeasurableSpace (Grid S N) := ⊤
  have hm : Measurable (historyCube (S:=S) (m:=m) hN) := by
    apply Measurable.of_discrete
  let A := chain hN q hq
  have : IsProbabilityMeasure (A.fdd k t) := A.isProbabilityMeasure_fdd k ht h0
  change ∫ z, F z ∂(Measure.map (historyCube hN) (A.fdd k t)) = _
  rw [integral_map hm.aemeasurable F.continuous.measurable.aestronglyMeasurable,
    integral_fintype .of_finite]
  apply sum_congr rfl
  intro y _
  change _ = A.fddMass k t y * _
  rw [measureReal_def, A.fdd_apply_singleton, ENNReal.toReal_ofReal (A.fddMass_nonneg k ht h0 y), smul_eq_mul]

def calendarSchedule : {m : ℕ} → (t : Fin m→ℝ) → Monotone t → (∀ i, 0≤t i) →
    (Fin m × S→ℕ) → Σ D, Schedule S D
  | 0, _, _, _, _ => ⟨0,.nil⟩
  | m+1, t, ht, h0, n =>
    let tail := calendarSchedule (fun i : Fin m => t i.succ-t 0)
      (fun _ _ hij => sub_le_sub_right (ht (Fin.succ_le_succ_iff.mpr hij)) _)
      (fun i => sub_nonneg.mpr (ht (Fin.zero_le i.succ))) (fun a => n (a.1.succ,a.2))
    let first := fun i : S => n (0,i)
    ⟨(∑ i, first i)+tail.1, .cons (t 0) (h0 0) ⟨first,le_rfl⟩ tail.2⟩

theorem cubeMonomial_apply (n : I→ℕ) (x : Cube I) :
    cubeMonomial n x = ∏ i, (x i:ℝ)^n i := by
  simp [cubeMonomial,coord,ContinuousMap.prod_apply]

omit [DecidableEq S] in
theorem historyMonomial_succ (hN : 0<N) (y : Fin (m+1)→Grid S N) (n : Fin (m+1) × S→ℕ) :
    cubeMonomial n (historyCube hN y) =
      (∏ i : S, freq (y 0 i)^n (0,i)) *
        cubeMonomial (fun a => n (a.1.succ,a.2)) (historyCube hN (Fin.tail y)) := by
  simp only [cubeMonomial_apply,historyCube,gridCube,Fin.tail]
  rw [Fintype.prod_prod_type, Fintype.prod_prod_type, Fin.prod_univ_succ]

theorem gridLaw_moments_schedule (hN : 0<N) (q : S→S→ℝ) (hq : ∀ i j, 0≤q i j)
    (k : Grid S N) (t : Fin m→ℝ) (ht : Monotone t) (h0 : ∀ i, 0≤t i)
    (n : Fin m × S→ℕ) :
    moments (gridLaw hN q hq k t ht h0) n =
      forwardMoment hN q hq (calendarSchedule t ht h0 n).2 k := by
  have raw : ∀ (k : Grid S N) (t : Fin m→ℝ) (ht : Monotone t) (h0 : ∀ i, 0≤t i)
      (n : Fin m × S→ℕ), (∑ y, (chain hN q hq).fddMass k t y *
          cubeMonomial n (historyCube hN y)) =
        forwardMoment hN q hq (calendarSchedule t ht h0 n).2 k := by
    clear k t ht h0 n
    induction m with
    | zero =>
      intro k t ht h0 n
      simp [RateChain.fddMass,cubeMonomial,calendarSchedule,forwardMoment]
    | succ m ih =>
      intro k t ht h0 n
      rw [sum_fin_succ_tuple]
      simp only [RateChain.fddMass_succ,historyMonomial_succ,Fin.cons_zero,Fin.tail_cons]
      simp only [calendarSchedule,forwardMoment]
      apply sum_congr rfl
      intro y _
      rw [← ih y (fun i => t i.succ-t 0)
        (fun _ _ hij => sub_le_sub_right (ht (Fin.succ_le_succ_iff.mpr hij)) _)
        (fun i => sub_nonneg.mpr (ht (Fin.zero_le i.succ))) (fun a => n (a.1.succ,a.2))]
      rw [mul_sum]
      apply sum_congr rfl
      intro z _
      have hp : panel hN (∑ i : S, n (0,i)) y ⟨fun i => n (0,i),le_rfl⟩ =
          ∏ i : S, freq (y i)^n (0,i) := by
        simp [panel,StructuredFlemingViotHorizon.H,
          StructuredFlemingViotCylinder.sampleCylinder_eq_monomial,
          StructuredFlemingViotCylinder.monomial]
        rfl
      rw [hp]
      ring
  unfold moments
  rw [gridLaw_integral]
  exact raw k t ht h0 n

def targetMoment (q : S→S→ℝ) (hq : ∀ i j, 0≤q i j) (x : Cube S)
    {D : ℕ} (a : Schedule S D) : ℝ :=
  ∑ c, lineageMass q hq a c*cubeMonomial c.val x

theorem continuous_targetMoment (q : S→S→ℝ) (hq : ∀ i j, 0≤q i j)
    {D : ℕ} (a : Schedule S D) : Continuous (fun x : Cube S => targetMoment q hq x a) := by
  unfold targetMoment
  exact continuous_finsetSum _ fun c _ => continuous_const.mul (cubeMonomial c.val).continuous

omit [DecidableEq S] in
theorem gridCube_monomial (hN : 0<N) (k : Grid S N) {D : ℕ} (c : Counts S D) :
    cubeMonomial c.val (gridCube hN k) = panel hN D k c := by
  rw [cubeMonomial_apply]
  unfold panel StructuredFlemingViotHorizon.H
  rw [StructuredFlemingViotCylinder.sampleCylinder_eq_monomial]
  rfl

theorem weak_limit_of_grids (q : S→S→ℝ) (hq : ∀ i j, 0≤q i j)
    (census : ℕ→ℕ) (hs : ∀ l, 0<census l) (hlarge : Tendsto census atTop atTop)
    (k : ∀ l, Grid S (census l)) (x : Cube S) (hx : Tendsto (fun l => gridCube (hs l) (k l)) atTop (𝓝 x))
    (t : Fin m→ℝ) (ht : Monotone t) (h0 : ∀ i, 0≤t i) :
    ∃ L : ProbabilityMeasure (Cube (Fin m × S)),
      (∀ n, moments L n = targetMoment q hq x (calendarSchedule t ht h0 n).2) ∧
      Tendsto (fun l => gridLaw (hs l) q hq (k l) t ht h0) atTop (𝓝 L) := by
  apply existence_of_moment_limits
  intro n
  let a := (calendarSchedule t ht h0 n).2
  have h₁ : Tendsto (fun l => targetMoment q hq (gridCube (hs l) (k l)) a)
      atTop (𝓝 (targetMoment q hq x a)) := (continuous_targetMoment q hq a).continuousAt.tendsto.comp hx
  have hcost : Tendsto (fun l => scheduleCost q a / (census l:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hlarge)
  have herr (l : ℕ) : |moments (gridLaw (hs l) q hq (k l) t ht h0) n -
        targetMoment q hq (gridCube (hs l) (k l)) a| ≤ scheduleCost q a/(census l:ℝ) := by
    rw [gridLaw_moments_schedule]
    simpa only [targetMoment,gridCube_monomial] using all_schedule_moments (hs l) q hq a (k l)
  change Tendsto _ atTop (𝓝 (targetMoment q hq x a))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le
    (show Tendsto _ atTop (𝓝 (targetMoment q hq x a)) by simpa only [sub_zero] using h₁.sub hcost)
    (show Tendsto _ atTop (𝓝 (targetMoment q hq x a)) by simpa only [add_zero] using h₁.add hcost)
  · exact fun l => by have := (abs_le.mp (herr l)).1; linarith
  · exact fun l => by have := (abs_le.mp (herr l)).2; linarith

def dropDate (j : Fin (m+1)) (x : Cube (Fin (m+1) × S)) : Cube (Fin m × S) :=
  fun a => x (j.succAbove a.1,a.2)

omit [Fintype S] [DecidableEq S] in
theorem continuous_dropDate (j : Fin (m+1)) :
    Continuous (dropDate (S:=S) j) := continuous_pi fun _ => continuous_apply _

theorem gridLaw_dropDate (hN : 0<N) (q : S→S→ℝ) (hq : ∀ i j, 0≤q i j)
    (k : Grid S N) (t : Fin (m+1)→ℝ) (ht : Monotone t) (h0 : ∀ i, 0≤t i) (j : Fin (m+1)) :
    (gridLaw hN q hq k t ht h0).map (dropDate j) =
      gridLaw hN q hq k (j.removeNth t) (ht.comp (Fin.strictMono_succAbove j).monotone)
        (fun i => h0 (j.succAbove i)) := by
  apply cube_moment_determination
  intro n
  let F := cubeMonomial n
  let C : C(Cube (Fin (m+1) × S),ℝ) := F.comp ⟨dropDate j, continuous_dropDate j⟩
  have hmap : Measurable (dropDate (S:=S) j) := (continuous_dropDate j).measurable
  change (∫ z, F z ∂(Measure.map (dropDate j) (gridLaw hN q hq k t ht h0 : Measure _))) = _
  rw [integral_map hmap.aemeasurable F.continuous.measurable.aestronglyMeasurable]
  change (∫ z, C z ∂(gridLaw hN q hq k t ht h0 : Measure _)) = _
  rw [gridLaw_integral hN q hq k t ht h0 C,
    gridLaw_integral hN q hq k (j.removeNth t) (ht.comp (Fin.strictMono_succAbove j).monotone)
       (fun i => h0 (j.succAbove i)) F]
  let A := chain hN q hq
  calc
    _ = ∑ b : Grid S N × (Fin m→Grid S N),
        A.fddMass k t (j.insertNth b.1 b.2)*F (historyCube hN b.2) := by
      refine Fintype.sum_equiv (Fin.insertNthEquiv (fun _ => Grid S N) j).symm _ _ ?_
      intro y
      change A.fddMass k t y * C (historyCube hN y) =
        A.fddMass k t (j.insertNth (y j) (j.removeNth y)) * F (historyCube hN (j.removeNth y))
      rw [Fin.insertNth_removeNth,Function.update_eq_self]
      rfl
    _ = _ := by
      rw [Fintype.sum_prod_type, sum_comm]
      simp only [← sum_mul, A.sum_fddMass_insertNth, A]

theorem weak_limits_dropDate (q : S→S→ℝ) (hq : ∀ i j, 0≤q i j)
    (census : ℕ→ℕ) (hs : ∀ l, 0<census l) (k : ∀ l, Grid S (census l))
    (t : Fin (m+1)→ℝ) (ht : Monotone t) (h0 : ∀ i, 0≤t i) (j : Fin (m+1))
    {L : ProbabilityMeasure (Cube (Fin (m+1) × S))} {L' : ProbabilityMeasure (Cube (Fin m × S))}
    (hL : Tendsto (fun l => gridLaw (hs l) q hq (k l) t ht h0) atTop (𝓝 L))
    (hL' : Tendsto (fun l => gridLaw (hs l) q hq (k l) (j.removeNth t)
      (ht.comp (Fin.strictMono_succAbove j).monotone) (fun i => h0 (j.succAbove i))) atTop (𝓝 L')) :
    L.map (dropDate j)=L' := by
  have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hL (continuous_dropDate j)
  simp only [gridLaw_dropDate] at h
  exact tendsto_nhds_unique h hL'

def floorGrid (x : Cube S) (N : ℕ) : Grid S N := fun i =>
  ⟨⌊(x i:ℝ)*N⌋₊, Nat.lt_succ_of_le (Nat.floor_le_of_le
    (mul_le_of_le_one_left (Nat.cast_nonneg N) (x i).property.2))⟩

omit [Fintype S] [DecidableEq S] in
theorem tendsto_floorGrid (x : Cube S) :
    Tendsto (fun l : ℕ => gridCube (Nat.succ_pos l) (floorGrid x (l+1))) atTop (𝓝 x) := by
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_subtype_rng.mpr
  have hv (l : ℕ) : (0:ℝ)<(l+1:ℕ) := by positivity
  have hl (l : ℕ) : (x i:ℝ) - 1/(↑(l+1:ℕ):ℝ) ≤ freq (floorGrid x (l+1) i) := by
    have hf := Nat.lt_floor_add_one ((x i:ℝ)*(↑(l+1:ℕ):ℝ))
    change _ ≤ (⌊(x i:ℝ)*(↑(l+1:ℕ):ℝ)⌋₊:ℝ)/(↑(l+1:ℕ):ℝ)
    rw [le_div_iff₀ (hv l)]
    have hd : (1/(↑(l+1:ℕ):ℝ))*(↑(l+1:ℕ):ℝ)=1 := by field_simp
    rw [sub_mul,hd]
    linarith
  have hu (l : ℕ) : freq (floorGrid x (l+1) i)≤(x i:ℝ) := by
    change (⌊(x i:ℝ)*(↑(l+1:ℕ):ℝ)⌋₊:ℝ)/(↑(l+1:ℕ):ℝ) ≤ _
    exact (div_le_iff₀ (hv l)).mpr (Nat.floor_le (mul_nonneg (x i).property.1 (hv l).le))
  have hcost : Tendsto (fun l : ℕ => 1/(↑(l+1:ℕ):ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have lower : Tendsto (fun l : ℕ => (x i:ℝ)-1/(↑(l+1:ℕ):ℝ)) atTop (𝓝 (x i:ℝ)) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hcost
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le lower tendsto_const_nhds hl hu

def finiteDimLaw (q : S→S→ℝ) (hq : ∀ i j, 0≤q i j) (x : Cube S) (t : Fin m→ℝ)
    (ht : Monotone t) (h0 : ∀ i, 0≤t i) : ProbabilityMeasure (Cube (Fin m × S)) :=
  Classical.choose (weak_limit_of_grids q hq (·+1) Nat.succ_pos (tendsto_add_atTop_nat 1)
    (fun l => floorGrid x (l+1)) x (tendsto_floorGrid x) t ht h0)

theorem finiteDimLaw_moments_and_weak (q : S→S→ℝ) (hq : ∀ i j, 0≤q i j) (x : Cube S) (t : Fin m→ℝ)
    (ht : Monotone t) (h0 : ∀ i, 0≤t i) :
    (∀ n, moments (finiteDimLaw q hq x t ht h0) n =
      targetMoment q hq x (calendarSchedule t ht h0 n).2) ∧
    Tendsto (fun l : ℕ => gridLaw (Nat.succ_pos l) q hq (floorGrid x (l+1)) t ht h0)
      atTop (𝓝 (finiteDimLaw q hq x t ht h0)) :=
  Classical.choose_spec (weak_limit_of_grids q hq (·+1) Nat.succ_pos (tendsto_add_atTop_nat 1)
    (fun l => floorGrid x (l+1)) x (tendsto_floorGrid x) t ht h0)

theorem finiteDimLaw_dropDate (q : S→S→ℝ) (hq : ∀ i j, 0≤q i j) (x : Cube S)
    (t : Fin (m+1)→ℝ) (ht : Monotone t) (h0 : ∀ i, 0≤t i) (j : Fin (m+1)) :
    (finiteDimLaw q hq x t ht h0).map (dropDate j) =
      finiteDimLaw q hq x (j.removeNth t) (ht.comp (Fin.strictMono_succAbove j).monotone)
        (fun i => h0 (j.succAbove i)) :=
  weak_limits_dropDate q hq (·+1) Nat.succ_pos (fun l => floorGrid x (l+1)) t ht h0 j
    (finiteDimLaw_moments_and_weak q hq x t ht h0).2
    (finiteDimLaw_moments_and_weak q hq x (j.removeNth t)
      (ht.comp (Fin.strictMono_succAbove j).monotone) (fun i => h0 (j.succAbove i))).2

theorem weak_limit_eq_finiteDimLaw (q : S→S→ℝ) (hq : ∀ i j, 0≤q i j)
    (census : ℕ→ℕ) (hs : ∀ l, 0<census l) (hlarge : Tendsto census atTop atTop)
    (k : ∀ l, Grid S (census l)) (x : Cube S) (hx : Tendsto (fun l => gridCube (hs l) (k l)) atTop (𝓝 x))
    (t : Fin m→ℝ) (ht : Monotone t) (h0 : ∀ i, 0≤t i) :
    Tendsto (fun l => gridLaw (hs l) q hq (k l) t ht h0) atTop (𝓝 (finiteDimLaw q hq x t ht h0)) := by
  obtain ⟨L,hL,hconv⟩ := weak_limit_of_grids q hq census hs hlarge k x hx t ht h0
  have heq : L=finiteDimLaw q hq x t ht h0 := cube_moment_determination _ _ fun n =>
    (hL n).trans ((finiteDimLaw_moments_and_weak q hq x t ht h0).1 n).symm
  rwa [heq] at hconv

end Rhone.Probability.StructuredMoranCompactFDD
