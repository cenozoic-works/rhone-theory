module

public import Rhone.Probability.SpatialLambdaEvent
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace Rhone.Probability.StructuredFlemingViotCylinder
open Finset

variable {S : Type*} [Fintype S] [DecidableEq S]

structure State (S : Type*) where
  mass : S → Fin 2 → ℝ
  nonneg : ∀ i a, 0 ≤ mass i a
  normalized : ∀ i, ∑ a, mass i a = 1

def State.freq (z : State S) (i : S) : ℝ := z.mass i 0

def alleleZero (a : Fin 2) : ℝ := if a=0 then 1 else 0

def sampleVariance (z : State S) (i : S) : ℝ :=
  ∑ a, z.mass i a*(alleleZero a-z.freq i)^2

def flow (z : State S) (source sink : S) : ℝ :=
  ∑ a, (z.mass source a-z.mass sink a)*alleleZero a

omit [Fintype S] [DecidableEq S] in
theorem sampleVariance_eq (z : State S) (i : S) :
    sampleVariance z i = z.freq i*(1-z.freq i) := by
  have h := z.normalized i
  rw [Fin.sum_univ_two] at h
  have h1 : z.mass i 1 = 1-z.mass i 0 := by linarith
  simp [sampleVariance, alleleZero, State.freq, Fin.sum_univ_two, h1]
  ring

omit [Fintype S] [DecidableEq S] in
theorem flow_eq (z : State S) (i j : S) : flow z j i = z.freq j-z.freq i := by
  simp [flow, alleleZero, State.freq]

def localEvent (i : S) (r : ℝ) (hr : r ∈ Set.Icc 0 1) : Rhone.Probability.SLFV.Event S :=
  Rhone.Probability.SLFV.uniformEvent {i} (singleton_nonempty i) r hr

theorem localEvent_increment (z : State S) (i : S) (r : ℝ) (hr : r ∈ Set.Icc 0 1)
    (parent : Fin 2) :
    (localEvent i r hr).update z.freq (decide (parent=0)) i-z.freq i =
      r*(alleleZero parent-z.freq i) := by
  by_cases h : parent=0 <;>
    simp [localEvent,Rhone.Probability.SLFV.uniformEvent,Rhone.Probability.SLFV.Event.update,
      Rhone.Probability.SLFV.Event.hit,alleleZero,h] <;> ring

theorem localEvent_second_moment (z : State S) (i : S) (r : ℝ) (hr : r ∈ Set.Icc 0 1) :
    (∑ a, z.mass i a * ((localEvent i r hr).update z.freq (decide (a=0)) i-z.freq i)^2) =
      r^2*sampleVariance z i := by
  unfold sampleVariance
  simp only [localEvent_increment, mul_pow, mul_sum]
  apply sum_congr rfl
  intro a _
  ring

theorem localEvent_forward_squared_increment (z : State S) (i : S) (r : ℝ)
    (hr : r ∈ Set.Icc 0 1) :
    (localEvent i r hr).forward z.freq (fun x => (x i-z.freq i)^2) =
      r^2*sampleVariance z i := by
  have h : z.mass i 1 = 1-z.freq i := by
    have hsum := z.normalized i
    rw [Fin.sum_univ_two] at hsum
    exact eq_sub_of_add_eq (by simpa [State.freq,add_comm] using hsum)
  have hp (j : S) : (localEvent i r hr).parentWeight j = if j=i then 1 else 0 := by
    simp [localEvent,Rhone.Probability.SLFV.uniformEvent]
  rw [← localEvent_second_moment z i r hr,Fin.sum_univ_two]
  unfold Rhone.Probability.SLFV.Event.forward
  simp only [hp]
  simp_rw [ite_mul,one_mul,zero_mul]
  rw [sum_ite_eq',ite_eq_left (mem_univ i)]
  simp [State.freq,h]

def monomial (x : S → ℝ) (n : S → ℕ) : ℝ := ∏ i, x i ^ n i

def sampleCylinder (z : State S) (n : S → ℕ) : ℝ :=
  ∏ i, ∑ v : Fin (n i) → Fin 2, ∏ k, z.mass i (v k)*alleleZero (v k)

omit [DecidableEq S] in
theorem sampleCylinder_eq_monomial (z : State S) (n : S → ℕ) :
    sampleCylinder z n = monomial z.freq n := by
  unfold sampleCylinder monomial
  have ha (i : S) : (∑ a, z.mass i a*alleleZero a) = z.freq i := by
    simp [alleleZero,State.freq]
  apply prod_congr rfl
  intro i _
  calc
    _ = ∏ _ : Fin (n i), ∑ a : Fin 2, z.mass i a*alleleZero a :=
      (Fintype.prod_sum (fun (_ : Fin (n i)) (a : Fin 2) =>
        z.mass i a*alleleZero a)).symm
    _ = _ := by simp only [ha,prod_const,card_univ,Fintype.card_fin]

def lower (n : S → ℕ) (i : S) (k : ℕ) : S → ℕ := Function.update n i (n i-k)

def raise (n : S → ℕ) (i : S) (k : ℕ) : S → ℕ := Function.update n i (n i+k)

def move (n : S → ℕ) (i j : S) : S → ℕ := raise (lower n i 1) j 1

theorem monomial_raise (x : S → ℝ) (n : S → ℕ) (i : S) (k : ℕ) :
    monomial x (raise n i k) = monomial x n*x i^k := by
  unfold monomial
  rw [show x i^k = ∏ j, if j=i then x i^k else 1 by simp, ← prod_mul_distrib]
  apply prod_congr rfl
  intro j _
  by_cases h : j=i
  · subst j; simp [raise,pow_add]
  · simp [raise,h]

theorem monomial_lower (x : S → ℝ) (n : S → ℕ) (i : S) (k : ℕ) (hk : k≤n i) :
    monomial x n = monomial x (lower n i k)*x i^k := by
  have hn : raise (lower n i k) i k = n := by
    funext j
    by_cases h : j=i
    · subst j; simp [lower,raise,Nat.sub_add_cancel hk]
    · simp [lower,raise,h]
  rw [← monomial_raise,hn]

omit [Fintype S] in
private theorem lower_one_twice (n : S → ℕ) (i : S) :
    lower (lower n i 1) i 1 = lower n i 2 := by
  funext j
  by_cases h : j=i
  · subst j; simp [lower,Nat.sub_sub]
  · simp [lower,h]

def coordDeriv (x : S → ℝ) (n : S → ℕ) (i : S) : ℝ :=
  (n i : ℝ)*monomial x (lower n i 1)

def coordDeriv₂ (x : S → ℝ) (n : S → ℕ) (i : S) : ℝ :=
  (n i : ℝ)*(n i-1 : ℕ)*monomial x (lower n i 2)

private def otherProduct (x : S → ℝ) (n : S → ℕ) (i : S) : ℝ :=
  ∏ j ∈ univ.erase i, x j^n j

private theorem monomial_on_line (x : S → ℝ) (n : S → ℕ) (i : S) (t : ℝ) :
    monomial (Function.update x i t) n = otherProduct x n i*t^(n i) := by
  unfold monomial otherProduct
  rw [← prod_erase_mul univ _ (mem_univ i),Function.update_self]
  congr 1
  apply prod_congr rfl
  intro j hj
  rw [Function.update_of_ne (ne_of_mem_erase hj)]

private theorem otherProduct_lower (x : S → ℝ) (n : S → ℕ) (i : S) (k : ℕ) :
    otherProduct x (lower n i k) i = otherProduct x n i := by
  unfold otherProduct
  apply prod_congr rfl
  intro j hj
  simp [lower,ne_of_mem_erase hj]

theorem hasDerivAt_sample_coordinate (x : S → ℝ) (n : S → ℕ) (i : S) (t : ℝ) :
    HasDerivAt (fun r : ℝ => monomial (Function.update x i r) n)
      (coordDeriv (Function.update x i t) n i) t := by
  simp_rw [monomial_on_line]
  unfold coordDeriv
  rw [monomial_on_line,otherProduct_lower]
  simp only [lower,Function.update_self]
  convert (hasDerivAt_pow (n i) t).const_mul (otherProduct x n i) using 1
  ring

theorem hasDerivAt_sample_second_coordinate (x : S → ℝ) (n : S → ℕ) (i : S) (t : ℝ) :
    HasDerivAt (fun r : ℝ => deriv (fun v : ℝ => monomial (Function.update x i v) n) r)
      (coordDeriv₂ (Function.update x i t) n i) t := by
  have hd : (fun r : ℝ => deriv (fun v : ℝ => monomial (Function.update x i v) n) r) =
      (fun r : ℝ => ((n i : ℝ)*otherProduct x n i)*r^(n i-1)) := by
    funext r
    rw [(hasDerivAt_sample_coordinate x n i r).deriv]
    unfold coordDeriv
    rw [monomial_on_line,otherProduct_lower]
    simp [lower]; ring
  rw [hd]
  unfold coordDeriv₂
  rw [monomial_on_line,otherProduct_lower]
  simp only [lower,Function.update_self]
  convert (hasDerivAt_pow (n i-1) t).const_mul ((n i : ℝ)*otherProduct x n i) using 1
  rw [Nat.sub_sub]
  ring

theorem movement_term (x : S → ℝ) (n : S → ℕ) (i j : S) :
    (x j-x i)*coordDeriv x n i = (n i : ℝ)*(monomial x (move n i j)-monomial x n) := by
  by_cases h : n i=0
  · simp [coordDeriv,h]
  · unfold coordDeriv move
    rw [monomial_raise, pow_one, monomial_lower x n i 1 (by omega), pow_one]
    ring

theorem resampling_term (x : S → ℝ) (n : S → ℕ) (i : S) :
    x i*(1-x i)/2 * coordDeriv₂ x n i =
      ((n i : ℝ)*(n i-1 : ℕ)/2)*(monomial x (lower n i 1)-monomial x n) := by
  by_cases h : 2≤n i
  · have h₁ : 1≤(lower n i 1) i := by
      simp [lower]
      omega
    have he := monomial_lower x (lower n i 1) i 1 h₁
    rw [lower_one_twice,pow_one] at he
    unfold coordDeriv₂
    rw [he,monomial_lower x n i 2 h]
    ring
  · have hz : n i=0 ∨ n i=1 := by omega
    rcases hz with hz|hz <;> simp [coordDeriv₂,hz]

def generator (q : S → S → ℝ) (z : State S) (n : S → ℕ) : ℝ :=
  (∑ i, sampleVariance z i / 2 * coordDeriv₂ z.freq n i) +
    ∑ i, ∑ j, q i j * (flow z j i * coordDeriv z.freq n i)

def kingmanLineageGenerator (q : S → S → ℝ) (x : S → ℝ) (n : S → ℕ) : ℝ :=
  (∑ i, ((n i : ℝ)*(n i-1 : ℕ)/2)*(monomial x (lower n i 1)-monomial x n)) +
    ∑ i, ∑ j, q i j * ((n i : ℝ)*(monomial x (move n i j)-monomial x n))

theorem structured_fleming_viot_duality (q : S → S → ℝ) (z : State S) (n : S → ℕ) :
    generator q z n = kingmanLineageGenerator q z.freq n := by
  simp only [generator,kingmanLineageGenerator,sampleVariance_eq,flow_eq,
    resampling_term,movement_term]

theorem measure_cylinder_duality (q : S → S → ℝ) (z : State S) (n : S → ℕ) :
    generator q z n =
      (∑ i, ((n i : ℝ)*(n i-1 : ℕ)/2)*
        (sampleCylinder z (lower n i 1)-sampleCylinder z n)) +
        ∑ i, ∑ j, q i j * ((n i : ℝ)*(sampleCylinder z (move n i j)-sampleCylinder z n)) := by
  simpa only [sampleCylinder_eq_monomial,kingmanLineageGenerator] using structured_fleming_viot_duality q z n

omit [Fintype S] [DecidableEq S] in
theorem reversed_migration_witness :
    ∃ (z : State (Fin 2)) (q : Fin 2 → Fin 2 → ℝ) (n : Fin 2 → ℕ),
      generator q z n = 1 ∧ kingmanLineageGenerator (fun i j => q j i) z.freq n = 1/2 := by
  let z : State (Fin 2) := {
    mass := ![![1/4,3/4],![3/4,1/4]]
    nonneg := by intro i a; fin_cases i <;> fin_cases a <;> norm_num
    normalized := by intro i; fin_cases i <;> norm_num [Fin.sum_univ_two] }
  refine ⟨z, ![![0,2],![1,0]], ![1,0], ?_⟩
  rw [structured_fleming_viot_duality]
  norm_num [z, State.freq, kingmanLineageGenerator, monomial, move, lower, raise,
    Fin.sum_univ_two, Fin.prod_univ_two, Function.update]

end Rhone.Probability.StructuredFlemingViotCylinder
