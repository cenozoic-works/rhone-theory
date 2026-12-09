module
public import Rhone.MarkovChain.Structured.StructuredMoranProductProcess
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Probability.Process.Kolmogorov

@[expose] public section
noncomputable section

open MeasureTheory Filter Topology Finset Set
open scoped Matrix

namespace Rhone.Probability.StructuredMoranIncrementBound

open Rhone.MarkovChain StructuredMoranGrid

def expect {A : Type*} [Fintype A] [DecidableEq A] (R : RateChain A)
    (t : ℝ) (k : A) (f : A→ℝ) : ℝ := ∑ y, R.semigroup t k y*f y

def action {A : Type*} [Fintype A] (R : RateChain A) (f : A→ℝ) (k : A) : ℝ :=
  ∑ y, R.Q k y*f y

theorem expect_zero {A : Type*} [Fintype A] [DecidableEq A] (R : RateChain A)
    (k : A) (f : A→ℝ) : expect R 0 k f=f k := by
  simp [expect,R.semigroup_zero,Matrix.one_apply]

theorem expect_mono {A : Type*} [Fintype A] [DecidableEq A] (R : RateChain A)
    (t : ℝ) (ht : 0≤t) (k : A) (f g : A→ℝ) (h : ∀ y, f y≤g y) :
    expect R t k f≤expect R t k g :=
  sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (h y) (R.semigroup_nonneg ht _ _)

theorem expect_affine {A : Type*} [Fintype A] [DecidableEq A] (R : RateChain A)
    (t : ℝ) (k : A) (f : A→ℝ) (a b : ℝ) :
    expect R t k (fun y => a*f y+b)=a*expect R t k f+b := by
  simp_rw [expect,mul_add,← mul_assoc,mul_comm _ a,mul_assoc,sum_add_distrib,← mul_sum,← sum_mul,
    R.semigroup_row_sum,one_mul]

theorem hasDerivAt_expect {A : Type*} [Fintype A] [DecidableEq A] (R : RateChain A)
    (t : ℝ) (k : A) (f : A→ℝ) :
    HasDerivAt (fun t => expect R t k f) (expect R t k (action R f)) t := by
  have h := HasDerivAt.fun_sum (u:=univ) (fun y _ => (R.hasDerivAt_semigroup t k y).mul_const (f y))
  have he : (∑ y, (R.semigroup t * R.Q) k y*f y) = expect R t k (action R f) := by
    unfold expect action
    simp only [Matrix.mul_apply,sum_mul,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  rw [← he]
  exact h

theorem comparison {f g f' g' : ℝ→ℝ}
    (hf : ∀ t, HasDerivAt f (f' t) t) (hg : ∀ t, HasDerivAt g (g' t) t)
    (h₀ : f 0=g 0) (h : ∀ t≥0, f' t≤g' t) (t : ℝ) (ht : 0≤t) : f t≤g t := by
  have hd (s : ℝ) := (hg s).sub (hf s)
  have hm : MonotoneOn (fun t => g t-f t) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
      ((continuous_iff_continuousAt.mpr fun s => (hd s).continuousAt).continuousOn)
      (fun s _ => (hd s).differentiableAt.differentiableWithinAt)
    intro s hs
    rw [(hd s).deriv]
    exact sub_nonneg.mpr (h s (interior_subset hs))
  have := hm (show (0:ℝ) ∈ Set.Ici 0 from le_rfl) ht ht
  linarith

variable {S : Type*} [Fintype S] [DecidableEq S] {N : ℕ}

def rowRate (q : S→S→ℝ) (i : S) : ℝ := ∑ j, q i j

def coordinateDifference (i : S) (z : ℝ) (p : ℕ) (k : Grid S N) : ℝ :=
  (freq (k i)-z)^p

omit [DecidableEq S] in
private theorem drift_abs (hN : 0<N) (q : S→S→ℝ) (hq : ∀ i j, 0≤q i j)
    (k : Grid S N) (i : S) : |drift q k i|≤rowRate q i := by
  unfold drift rowRate
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro j _
  have hj := freq_mem hN (k j)
  have hi := freq_mem hN (k i)
  rw [abs_mul,abs_of_nonneg (hq i j)]
  exact mul_le_of_le_one_right (hq i j) (abs_le.mpr ⟨by linarith [hj.1,hi.2],by linarith [hj.2,hi.1]⟩)

private theorem scalar_identity (hN : 0<N) (q : S→S→ℝ)
    (k : Grid S N) (i : S) (z : ℝ) :
    let h : ℝ := 1/N
    let d := freq (k i)-z
    let B := drift q k i
    let V := freq (k i)*(1-freq (k i))+migrationVariance q k i/N
    generator q (coordinateDifference i z 2) k = 2*d*B+V ∧
    generator q (coordinateDifference i z 4) k =
      4*d^3*B+6*d^2*V+4*d*h^2*B+h^2*V := by
  dsimp only
  have hlin := drift_identity hN q k i
  rw [univariate_generator hN q k i (fun x : ℝ => x)] at hlin
  have hsq := centered_square_identity hN q k i
  rw [univariate_generator hN q k i (fun x => (x-freq (k i))^2)] at hsq
  rw [← hlin, ← hsq]
  unfold coordinateDifference
  rw [univariate_generator hN q k i (fun x => (x-z)^2),
    univariate_generator hN q k i (fun x => (x-z)^4)]
  constructor <;> ring

theorem local_bound (hN : 0<N) (q : S→S→ℝ) (hq : ∀ i j, 0≤q i j)
    (k : Grid S N) (i : S) (z : ℝ) (hz : z ∈ Set.Icc 0 1) :
    generator q (coordinateDifference i z 2) k ≤ 1+3*rowRate q i ∧
    generator q (coordinateDifference i z 4) k ≤
      (6+10*rowRate q i)*coordinateDifference i z 2 k+(1+5*rowRate q i)*(1/N:ℝ)^2 := by
  let d := freq (k i)-z
  let M := rowRate q i
  let B := drift q k i
  let V := freq (k i)*(1-freq (k i))+migrationVariance q k i/N
  let h : ℝ := 1/N
  have hx := freq_mem hN (k i)
  have hd : |d|≤1 := abs_le.mpr ⟨by dsimp [d]; linarith [hx.1,hz.2],
    by dsimp [d]; linarith [hx.2,hz.1]⟩
  have hb : |B|≤M := drift_abs hN q hq k i
  have hm : 0≤M := (abs_nonneg B).trans hb
  have hv := migrationVariance_bound hN q hq k i
  have hNR : (1:ℝ)≤N := by exact_mod_cast hN
  have hn : (0:ℝ)<N := by linarith
  have hvb : V≤1+M := by
    have hres : freq (k i)*(1-freq (k i))≤1 := by nlinarith [sq_nonneg (freq (k i)),hx.2]
    have hmov : migrationVariance q k i/(N:ℝ)≤M :=
      ((div_le_iff₀ hn).mpr ((hv.2).trans (le_mul_of_one_le_right hm hNR)))
    dsimp [V]
    linarith
  have hdb : d*B≤M := calc
    _ ≤ |d*B| := le_abs_self _
    _ = |d| * |B| := abs_mul _ _
    _ ≤ 1*M := mul_le_mul hd hb (abs_nonneg _) zero_le_one
    _ = M := one_mul _
  have hleft : d^3*B≤d^2*M := by
    calc
      _ = d^2*(d*B) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hdb (sq_nonneg _)
  have hright : d*h^2*B≤h^2*M := by
    calc
      _ = h^2*(d*B) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hdb (sq_nonneg _)
  rw [(scalar_identity hN q k i z).1,(scalar_identity hN q k i z).2]
  change 2*d*B+V ≤ 1+3*M ∧ 4*d^3*B+6*d^2*V+4*d*h^2*B+h^2*V ≤
    (6+10*M)*d^2+(1+5*M)*h^2
  constructor
  · linarith
  · nlinarith [mul_le_mul_of_nonneg_left hvb (sq_nonneg d),
      mul_le_mul_of_nonneg_left hvb (sq_nonneg h)]

theorem grid_fourth_increment (hN : 0<N) (q : S→S→ℝ) (hq : ∀ i j, 0≤q i j)
    (k : Grid S N) (i : S) (t : ℝ) (ht : 0≤t) :
    expect (chain hN q hq) t k (coordinateDifference i (freq (k i)) 4) ≤
      ((6+10*rowRate q i)*(1+3*rowRate q i)/2)*t^2+
        (1+5*rowRate q i)*(1/N:ℝ)^2*t := by
  let A := chain hN q hq
  let z := freq (k i)
  let U := coordinateDifference (N:=N) i z 2
  let V := coordinateDifference (N:=N) i z 4
  let a := 1+3*rowRate q i
  let b := 6+10*rowRate q i
  let c := (1+5*rowRate q i)*(1/N:ℝ)^2
  have ha : 0≤rowRate q i := sum_nonneg fun j _ => hq i j
  have hbound (y : Grid S N) :
      action A U y≤a ∧ action A V y≤b*U y+c := by
    unfold action
    rw [chain_action hN q hq,chain_action hN q hq]
    exact local_bound hN q hq y i z (freq_mem hN (k i))
  have h₂ (r : ℝ) (hr : 0≤r) : expect A r k U≤a*r := by
    apply comparison (fun s => hasDerivAt_expect A s k U)
      (fun s => by simpa using (hasDerivAt_id s).const_mul a)
      (by rw [expect_zero]; simp [U,z,coordinateDifference]) _ r hr
    intro s hs
    have hb := expect_mono A s hs k (action A U) (fun _ => (0:ℝ)*0+a) (fun y => by simpa using (hbound y).1)
    rw [expect_affine] at hb
    simpa using hb
  apply comparison (fun s => hasDerivAt_expect A s k V)
    (f' := fun s => expect A s k (action A V))
    (g := fun s => b*a/2*s^2+c*s) (g' := fun s => b*(a*s)+c)
    (fun s => by
      have h := (((hasDerivAt_id s).pow 2).const_mul (b*a/2)).add ((hasDerivAt_id s).const_mul c)
      change HasDerivAt (fun u => b*a/2*u^2+c*u) _ s at h
      convert h using 1
      simp only [id_eq]
      ring)
    (by rw [expect_zero]; simp [V,z,coordinateDifference]) _ t ht
  intro s hs
  calc
    _ ≤ expect A s k (fun y => b*U y+c) :=
      expect_mono A s hs k _ _ fun y => (hbound y).2
    _ = b*expect A s k U+c := expect_affine A s k U b c
    _ ≤ _ := add_le_add_left (mul_le_mul_of_nonneg_left (h₂ s hs) (show 0≤b by dsimp [b]; positivity)) c

open StructuredMoranCompactFDD StructuredMoranProductProcess

def fourthTest (i : S) : C(Cube (Fin 2 × S),ℝ) :=
  (coord (1,i)-coord (0,i))^4

theorem gridLaw_fourth_increment (hN : 0<N) (q : S→S→ℝ) (hq : ∀ i j, 0≤q i j)
    (k : Grid S N) (i : S) (t : Fin 2→ℝ) (ht : Monotone t) (h0 : ∀ i, 0≤t i) :
    ∫ x, fourthTest i x ∂(gridLaw hN q hq k t ht h0 : Measure _) ≤
      ((6+10*rowRate q i)*(1+3*rowRate q i)/2)*(t 1-t 0)^2+
        (1+5*rowRate q i)*(1/N:ℝ)^2*(t 1-t 0) := by
  rw [gridLaw_integral]
  rw [sum_fin_succ_tuple]
  simp only [RateChain.fddMass_succ (k:=1), Fin.cons_zero, Fin.tail_cons, RateChain.fddMass_one]
  let R := chain hN q hq
  let gap := t 1-t 0
  let C := ((6+10*rowRate q i)*(1+3*rowRate q i)/2)*gap^2+
        (1+5*rowRate q i)*(1/N:ℝ)^2*gap
  have he (y : Grid S N) :
      (∑ z : Fin 1→Grid S N,
        R.semigroup (t 0) k y * R.semigroup gap y (z 0) * fourthTest i (historyCube hN (Fin.cons y z))) =
        R.semigroup (t 0) k y * expect R gap y (coordinateDifference i (freq (y i)) 4) := by
    rw [expect,mul_sum]
    refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Grid S N)) _ _ fun z => ?_
    simp [fourthTest,coord,historyCube,gridCube,coordinateDifference,Equiv.funUnique,gap,mul_assoc]
  change (∑ y, ∑ z : Fin 1→Grid S N, R.semigroup (t 0) k y*R.semigroup gap y (z 0)*
    fourthTest i (historyCube hN (Fin.cons y z)))≤C
  simp only [he]
  calc
    _ ≤ ∑ y, R.semigroup (t 0) k y*C := by
      apply sum_le_sum
      intro y _
      exact mul_le_mul_of_nonneg_left
        (grid_fourth_increment hN q hq y i gap (sub_nonneg.mpr (ht (by decide : (0:Fin 2)≤1))))
        (R.semigroup_nonneg (h0 0) _ _)
    _ = C := by rw [← sum_mul,R.semigroup_row_sum,one_mul]

theorem law_fourth_increment (q : S→S→ℝ) (hq : ∀ i j, 0≤q i j)
    (x : Cube S) (i : S) (t : Fin 2→ℝ) (ht : Monotone t) (h0 : ∀ i, 0≤t i) :
    ∫ y, fourthTest i y ∂(finiteDimLaw q hq x t ht h0 : Measure _) ≤
      ((6+10*rowRate q i)*(1+3*rowRate q i)/2)*(t 1-t 0)^2 := by
  let C := ((6+10*rowRate q i)*(1+3*rowRate q i)/2)*(t 1-t 0)^2
  have hX := (ProbabilityMeasure.continuous_integral_continuousMap (fourthTest i)).continuousAt.tendsto.comp
    (finiteDimLaw_moments_and_weak q hq x t ht h0).2
  have hinv : Tendsto (fun l : ℕ => 1/(↑(l+1:ℕ):ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have herr : Tendsto (fun l : ℕ => C+(1+5*rowRate q i)*(1/(↑(l+1:ℕ):ℝ))^2*(t 1-t 0))
      atTop (𝓝 C) := by
    simpa only [zero_pow (by decide : 2 ≠ 0),mul_zero,zero_mul,add_zero] using
      tendsto_const_nhds.add ((tendsto_const_nhds.mul (hinv.pow 2)).mul
        (tendsto_const_nhds (x:=t 1-t 0)))
  exact le_of_tendsto_of_tendsto' hX herr (fun l => gridLaw_fourth_increment
    (Nat.succ_pos l) q hq (floorGrid x (l+1)) i t ht h0)

open scoped NNReal in
theorem path_fourth_increment (q : S→S→ℝ) (hq : ∀ i j, 0≤q i j)
    (x : Cube S) (P : ProbabilityMeasure (Path S))
    (hP : ∀ o : Observation, P.map (project o) = finiteDimLaw q hq x
      (fun i => (o.2.val i:ℝ)) (fun _ _ hij => o.2.property hij)
      (fun i => (o.2.val i).property))
    (i : S) (s t : ℝ≥0) (h : s≤t) :
    ∫ p : Path S, ((p t i:ℝ)-(p s i:ℝ))^4 ∂(P : Measure _) ≤
      ((6+10*rowRate q i)*(1+3*rowRate q i)/2)*((t:ℝ)-(s:ℝ))^2 := by
  have hm : Monotone (![s,t] : Fin 2→ℝ≥0) := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all
  let o : Observation := ⟨2,⟨![s,t],hm⟩⟩
  have hmap := congrArg ProbabilityMeasure.toMeasure (hP o)
  rw [ProbabilityMeasure.toMeasure_map] at hmap
  have hval (p : Path S) : ((p t i:ℝ)-(p s i:ℝ))^4 = fourthTest i (project o p) := by
    simp [fourthTest,project,coord,o]
  simp_rw [hval]
  rw [← integral_map (continuous_project (S:=S) o).measurable.aemeasurable
    (fourthTest i).continuous.measurable.aestronglyMeasurable, hmap]
  simpa [o] using law_fourth_increment q hq x i (fun j => (o.2.val j:ℝ))
    (fun _ _ hij => o.2.property hij) (fun j => (o.2.val j).property)

open scoped NNReal ENNReal

def incrementConstant (q : S→S→ℝ) (i : S) : ℝ≥0 :=
  Real.toNNReal ((6+10*rowRate q i)*(1+3*rowRate q i)/2)

theorem path_coordinate_kolmogorov (q : S→S→ℝ) (hq : ∀ i j, 0≤q i j)
    (x : Cube S) (P : ProbabilityMeasure (Path S))
    (hP : ∀ o : Observation, P.map (project o) = finiteDimLaw q hq x
      (fun i => (o.2.val i:ℝ)) (fun _ _ hij => o.2.property hij)
      (fun i => (o.2.val i).property)) (i : S) :
    ProbabilityTheory.IsKolmogorovProcess (fun t (p : Path S) => (p t i:ℝ))
      (P : Measure _) 4 2 (incrementConstant q i) := by
  have hc (t : ℝ≥0) : Continuous (fun p : Path S => (p t i:ℝ)) :=
    continuous_subtype_val.comp ((continuous_apply i).comp (continuous_apply t))
  apply ProbabilityTheory.IsKolmogorovProcess.mk_of_secondCountableTopology
    (fun t => (hc t).measurable) _ (by norm_num) (by norm_num)
  intro s t
  suffices ordered : ∀ s t : ℝ≥0, s≤t →
      ∫⁻ p : Path S, edist (p s i:ℝ) (p t i:ℝ) ^ (4:ℝ) ∂(P : Measure _) ≤
        (incrementConstant q i : ℝ≥0∞)*edist s t ^ (2:ℝ) by
    rcases le_total s t with h|h
    · exact ordered s t h
    · rw [edist_comm s t]
      have hsym (p : Path S) : edist (p s i:ℝ) (p t i:ℝ) = edist (p t i:ℝ) (p s i:ℝ) := edist_comm _ _
      simp_rw [hsym]
      exact ordered t s h
  intro u v huv
  have hvu : (u:ℝ) ≤ (v:ℝ) := huv
  have hC (p : Path S) :
      edist (p u i:ℝ) (p v i:ℝ) ^ (4:ℝ) = ENNReal.ofReal (((p v i:ℝ)-(p u i:ℝ))^4) := by
    rw [show (4:ℝ) = (4:ℕ) by norm_num, ENNReal.rpow_natCast, edist_comm,edist_dist]
    rw [Real.dist_eq, ← ENNReal.ofReal_pow (abs_nonneg _)]
    exact congrArg ENNReal.ofReal (by rw [← abs_pow,abs_of_nonneg (by positivity)])
  have hd : Integrable (fun p : Path S => ((p v i:ℝ)-(p u i:ℝ))^4) (P : Measure _) :=
    (((hc v).sub (hc u)).pow 4).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hnorm : (0:ℝ)≤(6+10*rowRate q i)*(1+3*rowRate q i)/2 := by
    have : 0≤rowRate q i := sum_nonneg fun j _ => hq i j
    positivity
  simp_rw [hC]
  rw [← ofReal_integral_eq_lintegral_ofReal hd (Eventually.of_forall fun _ => by positivity)]
  rw [edist_comm u v,edist_dist,NNReal.dist_eq,abs_of_nonneg (sub_nonneg.mpr hvu)]
  have hp : ENNReal.ofReal ((v:ℝ)-(u:ℝ)) ^ (2:ℝ) =
      ENNReal.ofReal (((v:ℝ)-(u:ℝ))^2) := by
    rw [show (2:ℝ)=(2:ℕ) by norm_num, ENNReal.rpow_natCast, ENNReal.ofReal_pow (sub_nonneg.mpr hvu)]
  rw [hp, incrementConstant, ENNReal.coe_nnreal_eq, Real.coe_toNNReal _ hnorm]
  rw [← ENNReal.ofReal_mul hnorm]
  exact ENNReal.ofReal_le_ofReal (path_fourth_increment q hq x P hP i u v huv)

end Rhone.Probability.StructuredMoranIncrementBound
