module
public import Rhone.MarkovChain.Structured.StructuredMoranIncrementBound

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Finset Set
open scoped NNReal Matrix

namespace Rhone.Probability.StructuredMoranMaximalBound

open Rhone.MarkovChain StructuredMoranGrid StructuredMoranIncrementBound

variable {A : Type*} [Fintype A] [DecidableEq A]

theorem expect_add (R : RateChain A) (t : ℝ) (k : A) (f g : A→ℝ) :
    expect R t k (fun y => f y+g y) = expect R t k f+expect R t k g := by
  simp [StructuredMoranIncrementBound.expect,mul_add,sum_add_distrib]

theorem expect_scale (R : RateChain A) (t : ℝ) (k : A) (f : A→ℝ) (a : ℝ) :
    expect R t k (fun y => a*f y) = a*expect R t k f := by
  simpa only [add_zero] using expect_affine R t k f a 0

theorem expect_action_constant_bound (R : RateChain A) (f : A→ℝ) (a : ℝ)
    (hf : ∀ y, action R f y≤a) (t : ℝ) (ht : 0≤t) (k : A) :
    expect R t k f ≤ f k+a*t := by
  apply comparison (fun s => hasDerivAt_expect R s k f)
    (fun s => by simpa using ((hasDerivAt_id s).const_mul a).const_add (f k))
    (by rw [expect_zero]; ring) _ t ht
  intro s hs
  have hh := expect_mono R s hs k (action R f) (fun _ => (0:ℝ)*0+a) (fun y => by simpa using hf y)
  rw [expect_affine] at hh
  simpa using hh

theorem expect_action_quadratic_bound (R : RateChain A) (f g : A→ℝ) (a b c : ℝ)
    (hb : 0≤b) (hf : ∀ y, action R f y≤a) (hg : ∀ y, action R g y≤b*f y+c)
    (t : ℝ) (ht : 0≤t) (k : A) :
    expect R t k g ≤ g k+(b*f k+c)*t+b*a/2*t^2 := by
  apply comparison (fun s => hasDerivAt_expect R s k g)
    (g := fun s => g k+(b*f k+c)*s+b*a/2*s^2) (g' := fun s => b*(f k+a*s)+c)
    (fun s => by
      have h := (((hasDerivAt_id s).const_mul (b*f k+c)).const_add (g k)).add
        (((hasDerivAt_id s).pow 2).const_mul (b*a/2))
      change HasDerivAt (fun u => g k+(b*f k+c)*u+b*a/2*u^2) _ s at h
      convert h using 1
      simp only [id_eq]
      ring)
    (by rw [expect_zero]; ring) _ t ht
  intro s hs
  calc
    _ ≤ expect R s k (fun y => b*f y+c) := expect_mono R s hs k _ _ hg
    _ = b*expect R s k f+c := expect_affine R s k f b c
    _ ≤ _ := add_le_add_left (mul_le_mul_of_nonneg_left
      (expect_action_constant_bound R f a hf s hs k) hb) c

def barrier (f g : A→ℝ) (a b c T : ℝ) (k : A) : ℝ :=
  g k + b*T*f k + b*a/2*T^2+c*T

omit [Fintype A] [DecidableEq A] in
theorem barrier_dom (f g : A→ℝ) (a b c T : ℝ) (k : A) (hf : 0≤f k)
    (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hT : 0≤T) :
    g k≤barrier f g a b c T k := by
  unfold barrier
  nlinarith [show 0≤b*T*f k by positivity, show 0≤b*a/2*T^2 by positivity,
    mul_nonneg hc hT]

theorem barrier_contract (R : RateChain A) (f g : A→ℝ) (a b c : ℝ)
    (hf : ∀ y, action R f y≤a) (hg : ∀ y, action R g y≤b*f y+c)
    (hb : 0≤b) (s T : ℝ) (hs : 0≤s) (hT : 0≤T) (k : A) :
    expect R s k (barrier f g a b c T)≤barrier f g a b c (s+T) k := by
  have he : expect R s k (barrier f g a b c T) =
      expect R s k g + b*T*expect R s k f + (b*a/2*T^2+c*T) := by
    unfold barrier
    rw [show (fun k => g k + b*T*f k + b*a/2*T^2+c*T) =
      fun k => g k + (b*T*f k + (b*a/2*T^2+c*T)) by funext k; ring,
      expect_add, expect_affine]
    ring
  rw [he]
  have h₁ := expect_action_quadratic_bound R f g a b c hb hf hg s hs k
  have h₂ := mul_le_mul_of_nonneg_left (expect_action_constant_bound R f a hf s hs k)
    (mul_nonneg hb hT)
  unfold barrier
  nlinarith

def risk (R : RateChain A) (g : A→ℝ) (r : ℝ) :
    {m : ℕ} → (Fin m→ℝ≥0) → A → ℝ
  | 0, _, k => if r≤g k then 1 else 0
  | _+1, t, k => if r≤g k then 1 else
      expect R (t 0) k (fun y => risk R g r (Fin.tail t) y)

theorem risk_le_one (R : RateChain A) (g : A→ℝ) (r : ℝ) {m : ℕ}
    (t : Fin m→ℝ≥0) (k : A) : risk R g r t k≤1 := by
  induction m generalizing k with
  | zero => simp [risk]; split <;> norm_num
  | succ m ih =>
    rw [risk]
    split
    · exact le_rfl
    · have he := expect_mono R (t 0) (t 0).property k _ (fun _ => (0:ℝ)*0+1) (fun y => by simpa using ih (Fin.tail t) y)
      rw [expect_affine] at he
      simpa using he

theorem risk_barrier (R : RateChain A) (f g : A→ℝ) (a b c r : ℝ)
    (hf0 : ∀ k, 0≤f k) (hg0 : ∀ k, 0≤g k) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c)
    (hf : ∀ y, action R f y≤a) (hg : ∀ y, action R g y≤b*f y+c)
    {m : ℕ} (t : Fin m→ℝ≥0) (k : A) :
    r*risk R g r t k≤barrier f g a b c (∑ j, (t j:ℝ)) k := by
  have hsumpos {j : ℕ} (v : Fin j→ℝ≥0) : 0≤∑ l, (v l:ℝ) := sum_nonneg fun l _ => (v l).property
  induction m generalizing k with
  | zero =>
    rw [risk]
    split
    · rename_i h
      simpa [barrier] using h
    · simpa [barrier] using hg0 k
  | succ m ih =>
    rw [risk]
    split
    · rename_i h
      exact (mul_one r ▸ h).trans
        (barrier_dom f g a b c _ k (hf0 k) ha hb hc (hsumpos t))
    · rw [← expect_scale,Fin.sum_univ_succ]
      refine (expect_mono R (t 0) (t 0).property k _ _ (fun y => by simpa using ih (Fin.tail t) y)).trans ?_
      exact barrier_contract R f g a b c hf hg hb (t 0) _ (t 0).property (hsumpos (Fin.tail t)) k

def lags {m : ℕ} (t : Fin m→ℝ≥0) (ht : Monotone t) (i : Fin m) : ℝ≥0 :=
  ⟨(t i:ℝ)-(Fin.cons 0 (fun j => (t j:ℝ)) : Fin (m+1)→ℝ) i.castSucc,
    RateChain.fdd_increment_nonneg (fun _ _ h => ht h) (fun i => (t i).property) i⟩

def shiftDates {m : ℕ} (t : Fin (m+1)→ℝ≥0) (ht : Monotone t) (i : Fin m) : ℝ≥0 :=
  ⟨(t i.succ:ℝ)-(t 0:ℝ), sub_nonneg.mpr (ht (Fin.zero_le i.succ))⟩

theorem shiftDates_mono {m : ℕ} (t : Fin (m+1)→ℝ≥0) (ht : Monotone t) :
    Monotone (shiftDates t ht) :=
  fun i j h => show (t i.succ:ℝ)-(t 0:ℝ) ≤ (t j.succ:ℝ)-(t 0:ℝ) from
    sub_le_sub_right (show (t i.succ:ℝ) ≤ (t j.succ:ℝ) from ht (Fin.succ_le_succ_iff.mpr h)) _

theorem first_lag {m : ℕ} (t : Fin (m+1)→ℝ≥0) (ht : Monotone t) :
    lags t ht 0 = t 0 := by
  apply NNReal.eq
  simp only [lags,Fin.castSucc_zero,Fin.cons_zero,sub_zero]
  rfl

theorem tail_lags {m : ℕ} (t : Fin (m+1)→ℝ≥0) (ht : Monotone t) :
    Fin.tail (lags t ht) = lags (shiftDates t ht) (shiftDates_mono t ht) := by
  funext i
  apply NNReal.eq
  exact RateChain.fdd_increment_succ (fun j => (t j:ℝ)) i

theorem sum_lags_le {m : ℕ} (t : Fin m→ℝ≥0) (ht : Monotone t) (T : ℝ≥0)
    (hT : ∀ i, t i≤T) : (∑ i, (lags t ht i:ℝ))≤(T:ℝ) := by
  induction m generalizing T with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_succ,first_lag]
    change (t 0:ℝ)+(∑ i, ((Fin.tail (lags t ht)) i:ℝ))≤(T:ℝ)
    rw [tail_lags]
    let u : ℝ≥0 := ⟨(T:ℝ)-(t 0:ℝ),sub_nonneg.mpr (hT 0)⟩
    have hle (i) : shiftDates t ht i≤u := show (t i.succ:ℝ)-(t 0:ℝ)≤(T:ℝ)-(t 0:ℝ) from
      sub_le_sub_right (show (t i.succ:ℝ)≤(T:ℝ) from hT i.succ) _
    have h := ih (shiftDates t ht) (shiftDates_mono t ht) u hle
    change (∑ i, (lags (shiftDates t ht) (shiftDates_mono t ht) i:ℝ)) ≤ (T:ℝ)-(t 0:ℝ) at h
    linarith

open scoped Classical in
theorem risk_eq_fdd (R : RateChain A) (g : A→ℝ) (r : ℝ) {m : ℕ}
    (t : Fin m→ℝ≥0) (ht : Monotone t) (k : A) :
    risk R g r (lags t ht) k =
      ∑ y, R.fddMass k (fun i => (t i:ℝ)) y *
        (if r≤g k ∨ ∃ j : Fin m, r≤g (y j) then 1 else 0) := by
  induction m generalizing k with
  | zero =>
    simp [risk,RateChain.fddMass]
  | succ m ih =>
    rw [risk,first_lag,tail_lags]
    by_cases hh : r≤g k
    · simp [hh,R.sum_fddMass]
    · simp only [hh,false_or,ite_false]
      rw [sum_fin_succ_tuple]
      simp only [RateChain.fddMass_succ (k:=m), Fin.cons_zero, Fin.tail_cons]
      unfold StructuredMoranIncrementBound.expect
      apply sum_congr rfl
      intro a _
      have hi := ih (shiftDates t ht) (shiftDates_mono t ht) a
      change R.semigroup (t 0) k a * risk R g r (lags (shiftDates t ht) (shiftDates_mono t ht)) a = _
      rw [hi,mul_sum]
      apply sum_congr rfl
      intro y _
      have he : (∃ j : Fin (m+1), r≤g ((Fin.cons a y : Fin (m+1)→A) j)) ↔ r≤g a ∨ ∃ j, r≤g (y j) := by
        constructor
        · rintro ⟨j,hj⟩
          exact Fin.cases (fun h => Or.inl h) (fun j h => Or.inr ⟨j,h⟩) j hj
        · rintro (h|⟨j,h⟩)
          · exact ⟨0,h⟩
          · exact ⟨j.succ,h⟩
      simp only [he,mul_assoc]
      rfl

variable {S : Type*} [Fintype S] [DecidableEq S] {N : ℕ}

def windowBound (q : S→S→ℝ) (i : S) (N : ℕ) (T : ℝ) : ℝ :=
  (6+10*rowRate q i)*(1+3*rowRate q i)/2*T^2 + (1+5*rowRate q i)*(1/N:ℝ)^2*T

theorem grid_risk_bound (hN : 0<N) (q : S→S→ℝ) (hq : ∀ i j, 0≤q i j)
    (i : S) (k : Grid S N) (r : ℝ) {m : ℕ} (t : Fin m→ℝ≥0) (ht : Monotone t)
    (T : ℝ≥0) (hT : ∀ j, t j≤T) :
    r*risk (chain hN q hq) (coordinateDifference i (freq (k i)) 4) r (lags t ht) k ≤ windowBound q i N T := by
  let R := chain hN q hq
  let f := coordinateDifference (N:=N) i (freq (k i)) 2
  let g := coordinateDifference (N:=N) i (freq (k i)) 4
  let a := 1+3*rowRate q i
  let b := 6+10*rowRate q i
  let c := (1+5*rowRate q i)*(1/N:ℝ)^2
  have hr : 0≤rowRate q i := sum_nonneg fun j _ => hq i j
  have ha : 0≤a := by dsimp [a]; positivity
  have hb : 0≤b := by dsimp [b]; positivity
  have hc : 0≤c := by dsimp [c]; positivity
  have hbound (y : Grid S N) : action R f y≤a ∧ action R g y≤b*f y+c := by
    unfold action
    rw [chain_action hN q hq,chain_action hN q hq]
    exact local_bound hN q hq y i _ (freq_mem hN (k i))
  have h := risk_barrier R f g a b c r
    (fun y => sq_nonneg _) (fun y => by dsimp [g,coordinateDifference]; positivity)
    ha hb hc (fun y => (hbound y).1) (fun y => (hbound y).2) (lags t ht) k
  refine h.trans ?_
  have ht₁ : 0≤∑ j, (lags t ht j:ℝ) := sum_nonneg fun j _ => (lags t ht j).property
  have ht₂ := sum_lags_le t ht T hT
  have hs : (∑ j, (lags t ht j:ℝ))^2≤(T:ℝ)^2 := by gcongr
  simp only [barrier,f,g,coordinateDifference,sub_self,zero_pow (by decide : 2≠0),
    zero_pow (by decide : 4≠0),mul_zero,zero_add]
  change b*a/2*(∑ j, (lags t ht j:ℝ))^2+c*(∑ j, (lags t ht j:ℝ)) ≤ b*a/2*(T:ℝ)^2+c*T
  gcongr

open scoped Classical in
theorem grid_window_observation_bound (hN : 0<N) (q : S→S→ℝ) (hq : ∀ i j, 0≤q i j)
    (i : S) (k : Grid S N) (r : ℝ) {m : ℕ} (t : Fin (m+1)→ℝ≥0) (ht : Monotone t)
    (T : ℝ≥0) (hT : ∀ j, (t j:ℝ)-(t 0:ℝ)≤T) :
    r*(∑ y, (chain hN q hq).fddMass k (fun j => (t j:ℝ)) y *
      (if ∃ j, r≤coordinateDifference i (freq (y 0 i)) 4 (y j) then 1 else 0)) ≤
      windowBound q i N T := by
  rw [sum_fin_succ_tuple]
  simp only [RateChain.fddMass_succ (k:=m),Fin.cons_zero,Fin.tail_cons]
  let R := chain hN q hq
  let u := shiftDates t ht
  let v := shiftDates_mono t ht
  have he (a : Grid S N) :
      (∑ y : Fin m→Grid S N, R.semigroup (t 0) k a *
        R.fddMass a (fun j => (t j.succ:ℝ)-(t 0:ℝ)) y *
        (if ∃ j, r≤coordinateDifference i (freq (a i)) 4 ((Fin.cons a y : Fin (m+1)→Grid S N) j) then 1 else 0)) =
      R.semigroup (t 0) k a * risk R (coordinateDifference i (freq (a i)) 4) r (lags u v) a := by
    rw [risk_eq_fdd,mul_sum]
    apply sum_congr rfl
    intro y _
    have hh : (∃ j, r≤coordinateDifference i (freq (a i)) 4 ((Fin.cons a y : Fin (m+1)→Grid S N) j)) ↔
        r≤coordinateDifference i (freq (a i)) 4 a ∨
          ∃ j, r≤coordinateDifference i (freq (a i)) 4 (y j) := by
      constructor
      · rintro ⟨j,hj⟩
        exact Fin.cases (fun h => Or.inl h) (fun j h => Or.inr ⟨j,h⟩) j hj
      · rintro (h|⟨j,h⟩)
        · exact ⟨0,h⟩
        · exact ⟨j.succ,h⟩
    simp only [hh,mul_assoc]
    rfl
  change r*(∑ a, ∑ y : Fin m→Grid S N, R.semigroup (t 0) k a *
    R.fddMass a (fun j => (t j.succ:ℝ)-(t 0:ℝ)) y *
    (if ∃ j, r≤coordinateDifference i (freq (a i)) 4 ((Fin.cons a y : Fin (m+1)→Grid S N) j)
      then 1 else 0)) ≤ _
  simp only [he]
  rw [mul_sum]
  calc
    _ ≤ ∑ a, R.semigroup (t 0) k a * windowBound q i N T := by
      apply sum_le_sum
      intro a _
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (grid_risk_bound hN q hq i a r u v T (fun j => hT j.succ))
        (R.semigroup_nonneg (t 0).property _ _)
    _ = _ := by rw [← sum_mul,R.semigroup_row_sum,one_mul]

open scoped Classical in
theorem path_window_observation_bound {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [MeasurableSpace (Grid S N)] [DiscreteMeasurableSpace (Grid S N)]
    {X : ℝ≥0→Ω→Grid S N} (hN : 0<N) (q : S→S→ℝ) (hq : ∀ i j, 0≤q i j)
    (i : S) (k : Grid S N) (hX : (chain hN q hq).HasFDD k P X)
    (r : ℝ) {m : ℕ} (t : Fin (m+1)→ℝ≥0) (ht : Monotone t)
    (T : ℝ≥0) (hT : ∀ j, (t j:ℝ)-(t 0:ℝ)≤T) :
    r*P.real {p | ∃ j, r≤coordinateDifference i (freq (X (t 0) p i)) 4 (X (t j) p)} ≤
      windowBound q i N T := by
  let R := chain hN q hq
  let obs (p : Ω) (j : Fin (m+1)) := X (t j) p
  have hob : Measurable obs := Measurable.of_eval fun j => hX.measurable (t j)
  let ev : Set (Fin (m+1)→Grid S N) :=
    {y | ∃ j, r≤coordinateDifference i (freq (y 0 i)) 4 (y j)}
  have hev : MeasurableSet ev := MeasurableSet.of_discrete
  have hmap := hX.map_fdd _ t ht
  have hP : IsProbabilityMeasure (R.fdd k (fun i => (t i:ℝ))) :=
    R.isProbabilityMeasure_fdd k (fun _ _ h => ht h) (fun j => (t j).property)
  have he : (R.fdd k (fun i => (t i:ℝ))).real ev =
      ∑ y, R.fddMass k (fun j => (t j:ℝ)) y *
        (if ∃ j, r≤coordinateDifference i (freq (y 0 i)) 4 (y j) then 1 else 0) := by
    calc
      _ = ∫ _ in ev, (1:ℝ) ∂(R.fdd k (fun i => (t i:ℝ))) := by simp
      _ = _ := by
        rw [← integral_indicator hev,integral_fintype .of_finite]
        apply sum_congr rfl
        intro y _
        simp only [measureReal_def,R.fdd_apply_singleton]
        have hn : 0≤R.fddMass k (fun j => (t j:ℝ)) y :=
          R.fddMass_nonneg k (fun _ _ h => ht h) (fun j => (t j).property) y
        rw [ENNReal.toReal_ofReal hn,smul_eq_mul]
        by_cases h : ∃ j, r≤coordinateDifference i (freq (y 0 i)) 4 (y j) <;>
          simp [Set.indicator,ev,h]
  have hreal : P.real (obs ⁻¹' ev) = (R.fdd k (fun j => (t j:ℝ))).real ev := by
    unfold Measure.real
    rw [← Measure.map_apply hob hev]
    exact congrArg (fun μ : Measure (Fin (m+1)→Grid S N) => (μ ev).toReal) hmap
  change r*P.real (obs ⁻¹' ev)≤_
  rw [hreal,he]
  exact grid_window_observation_bound hN q hq i k r t ht T hT

open scoped Classical in
theorem path_countable_window_bound {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] [MeasurableSpace (Grid S N)] [DiscreteMeasurableSpace (Grid S N)]
    {X : ℝ≥0→Ω→Grid S N} (hN : 0<N) (q : S→S→ℝ) (hq : ∀ i j, 0≤q i j)
    (i : S) (k : Grid S N) (hX : (chain hN q hq).HasFDD k P X)
    (r : ℝ) (hr : 0<r) (s T : ℝ≥0) (v : ℕ→ℝ≥0)
    (hlo : ∀ j, s≤v j) (hhi : ∀ j, v j≤s+T) :
    P {p | ∃ j, r≤coordinateDifference i (freq (X s p i)) 4 (X (v j) p)} ≤
        ENNReal.ofReal (windowBound q i N T/r) := by
  let B (n : ℕ) : Set Ω := {p | ∃ j < n, r≤coordinateDifference i (freq (X s p i)) 4 (X (v j) p)}
  have hB : Monotone B := fun _ _ h _ ⟨j,hj,h'⟩ => ⟨j,hj.trans_le h,h'⟩
  have he : {p | ∃ j, r≤coordinateDifference i (freq (X s p i)) 4 (X (v j) p)} = ⋃ n, B n := by
    ext p
    constructor
    · rintro ⟨j,hj⟩
      exact Set.mem_iUnion.mpr ⟨j+1,j,Nat.lt_succ_self _,hj⟩
    · intro hp
      obtain ⟨_,j,_,hj⟩ := Set.mem_iUnion.mp hp
      exact ⟨j,hj⟩
  rw [he,hB.measure_iUnion]
  apply iSup_le
  intro n
  let J := (range n).image v
  let w (a : Fin J.card) : ℝ≥0 := J.orderIsoOfFin rfl a
  have hw_mono : Monotone w := (J.orderIsoOfFin rfl).monotone
  have hw_mem (j : Fin J.card) : w j ∈ J := (J.orderIsoOfFin rfl j).property
  have hw_lo (j : Fin J.card) : s≤w j := by
    obtain ⟨l,_,hl⟩ := mem_image.mp (hw_mem j)
    rw [← hl]
    exact hlo l
  have hw_hi (j : Fin J.card) : w j≤s+T := by
    obtain ⟨l,_,hl⟩ := mem_image.mp (hw_mem j)
    rw [← hl]
    exact hhi l
  let t : Fin (J.card+1)→ℝ≥0 := Fin.cons s w
  have ht : Monotone t := by
    intro a b hab
    exact Fin.cases (fun h => Fin.cases (fun _ => le_rfl) (fun j _ => hw_lo j) b h)
      (fun j h => Fin.cases (fun h' => (not_le_of_gt (Fin.succ_pos j) h').elim)
        (fun l h' => hw_mono (Fin.succ_le_succ_iff.mp h')) b h) a hab
  have hT (a : Fin (J.card+1)) : (t a:ℝ)-(t 0:ℝ)≤(T:ℝ) := by
    refine Fin.cases ?_ (fun j => ?_) a
    · exact sub_self (s:ℝ) ▸ T.property
    · change (w j:ℝ)-(s:ℝ)≤(T:ℝ)
      rw [sub_le_iff_le_add]
      have h : (w j:ℝ) ≤ ((s+T:ℝ≥0):ℝ) := NNReal.coe_le_coe.mpr (hw_hi j)
      simpa only [NNReal.coe_add,add_comm] using h
  let E : Set Ω := {p | ∃ j, r≤coordinateDifference i (freq (X (t 0) p i)) 4 (X (t j) p)}
  have hinc : B n⊆E := by
    intro p hp
    obtain ⟨j,hj,hval⟩ := hp
    have hvj : v j ∈ J := mem_image.mpr ⟨j,mem_range.mpr hj,rfl⟩
    let ind := (J.orderIsoOfFin rfl).symm ⟨v j,hvj⟩
    have hind : w ind = v j := congrArg Subtype.val ((J.orderIsoOfFin rfl).apply_symm_apply ⟨v j,hvj⟩)
    refine ⟨ind.succ,?_⟩
    change r≤coordinateDifference i (freq (X s p i)) 4 (X (w ind) p)
    rwa [hind]
  refine (measure_mono hinc).trans ?_
  have hh : r*P.real E≤windowBound q i N T := path_window_observation_bound hN q hq i k hX r t ht T hT
  have hh' := (le_div_iff₀ hr).mpr (by simpa [mul_comm] using hh)
  have hout := ENNReal.ofReal_le_ofReal hh'
  simpa only [Measure.real,ENNReal.ofReal_toReal (measure_ne_top _ _)] using hout

end Rhone.Probability.StructuredMoranMaximalBound
