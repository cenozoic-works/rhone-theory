module

public import Rhone.MarkovChain.Semigroup
public import Mathlib.Data.Fintype.Pi

/-! # Structured moran grid -/

@[expose] public section
noncomputable section
namespace Rhone.Probability.StructuredMoranGrid
open Finset Rhone.MarkovChain
open scoped Matrix
variable {S : Type*} [Fintype S] [DecidableEq S]

abbrev Grid (S : Type*) (N : ℕ) := S → Fin (N+1)

def freq {N : ℕ} (k : Fin (N+1)) : ℝ := (k.val : ℝ)/N

def stepUp {N : ℕ} (k : Fin (N+1)) : Fin (N+1) :=
  ⟨min (k.val+1) N, Nat.lt_succ_of_le (min_le_right _ _)⟩

def stepDown {N : ℕ} (k : Fin (N+1)) : Fin (N+1) :=
  ⟨k.val-1, by have := k.isLt; omega⟩

theorem freq_mem {N : ℕ} (hN : 0<N) (k : Fin (N+1)) :
    freq k ∈ Set.Icc (0:ℝ) 1 := by
  have hn : (0:ℝ)<N := by exact_mod_cast hN
  exact ⟨div_nonneg (Nat.cast_nonneg _) hn.le,
    (div_le_one hn).2 (by exact_mod_cast Fin.is_le k)⟩

def riseRate {N : ℕ} (q : S → S → ℝ) (k : Grid S N) (i : S) : ℝ :=
  (N:ℝ)^2/2 * freq (k i)*(1-freq (k i)) +
    ∑ j, (N:ℝ)*q i j*(1-freq (k i))*freq (k j)

def fallRate {N : ℕ} (q : S → S → ℝ) (k : Grid S N) (i : S) : ℝ :=
  (N:ℝ)^2/2 * freq (k i)*(1-freq (k i)) +
    ∑ j, (N:ℝ)*q i j*freq (k i)*(1-freq (k j))

def rise {N : ℕ} (k : Grid S N) (i : S) : Grid S N := Function.update k i (stepUp (k i))

def fall {N : ℕ} (k : Grid S N) (i : S) : Grid S N := Function.update k i (stepDown (k i))

def generator {N : ℕ} (q : S → S → ℝ) (F : Grid S N → ℝ) (k : Grid S N) : ℝ :=
  ∑ i, (riseRate q k i*(F (rise k i)-F k) + fallRate q k i*(F (fall k i)-F k))

def entry {E : Type*} [DecidableEq E] (k l z : E) (r : ℝ) : ℝ :=
  r*((if z=l then 1 else 0)-(if z=k then 1 else 0))

private theorem entry_sum {E : Type*} [Fintype E] [DecidableEq E] (k l : E) (r : ℝ) :
    ∑ z, entry k l z r = 0 := by
  simp [entry,mul_sub,sum_sub_distrib]

private theorem entry_action {E : Type*} [Fintype E] [DecidableEq E] (k l : E) (r : ℝ)
    (F : E → ℝ) : ∑ z, entry k l z r*F z = r*(F l-F k) := by
  simp [entry,mul_sub,sub_mul,ite_mul,sum_sub_distrib]

def Q {N : ℕ} (q : S → S → ℝ) : Matrix (Grid S N) (Grid S N) ℝ := fun k z =>
  ∑ i, (entry k (rise k i) z (riseRate q k i)+entry k (fall k i) z (fallRate q k i))

omit [DecidableEq S] in
theorem riseRate_nonneg {N : ℕ} (hN : 0<N) (q : S → S → ℝ) (hq : ∀ i j, 0≤q i j)
    (k : Grid S N) (i : S) : 0≤riseRate q k i := by
  unfold riseRate
  have hf (j : S) := freq_mem hN (k j)
  exact add_nonneg
    (mul_nonneg (mul_nonneg (by positivity) (hf i).1) (sub_nonneg.mpr (hf i).2))
    (sum_nonneg fun j _ => mul_nonneg
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hq i j)) (sub_nonneg.mpr (hf i).2)) (hf j).1)

omit [DecidableEq S] in
theorem fallRate_nonneg {N : ℕ} (hN : 0<N) (q : S → S → ℝ) (hq : ∀ i j, 0≤q i j)
    (k : Grid S N) (i : S) : 0≤fallRate q k i := by
  unfold fallRate
  have hf (j : S) := freq_mem hN (k j)
  exact add_nonneg
    (mul_nonneg (mul_nonneg (by positivity) (hf i).1) (sub_nonneg.mpr (hf i).2))
    (sum_nonneg fun j _ => mul_nonneg
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hq i j)) (hf i).1) (sub_nonneg.mpr (hf j).2))

def chain {N : ℕ} (hN : 0<N) (q : S → S → ℝ) (hq : ∀ i j, 0≤q i j) :
    RateChain (Grid S N) where
  Q := Q q
  off_diag_nonneg k z h := by
    unfold Q
    have hentry (r : ℝ) (hr : 0≤r) (u : Grid S N) : 0≤entry k u z r := by
      unfold entry
      rw [ite_eq_right (Ne.symm h),sub_zero]
      exact mul_nonneg hr (by split_ifs <;> norm_num)
    exact sum_nonneg fun i _ => add_nonneg
      (hentry _ (riseRate_nonneg hN q hq k i) _) (hentry _ (fallRate_nonneg hN q hq k i) _)
  row_sum k := by
    unfold Q
    rw [sum_comm]
    simp only [sum_add_distrib,entry_sum,sum_const_zero,add_zero]

theorem chain_action {N : ℕ} (hN : 0<N) (q : S → S → ℝ) (hq : ∀ i j, 0≤q i j)
    (F : Grid S N → ℝ) (k : Grid S N) :
    ∑ z, (chain hN q hq).Q k z*F z = generator q F k := by
  change (∑ z, Q q k z*F z) = _
  unfold Q generator
  simp only [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  simp only [add_mul,sum_add_distrib,entry_action]

omit [DecidableEq S] in
private theorem riseRate_top {N : ℕ} (hN : 0<N) (q : S → S → ℝ) (k : Grid S N)
    (i : S) (h : (k i).val=N) : riseRate q k i = 0 := by
  have hn : (N:ℝ)≠0 := by exact_mod_cast hN.ne'
  have hf : freq (k i)=1 := by rw [freq,h,div_self hn]
  simp [riseRate,hf]

omit [DecidableEq S] in
private theorem fallRate_bottom {N : ℕ} (q : S → S → ℝ) (k : Grid S N)
    (i : S) (h : (k i).val=0) : fallRate q k i = 0 := by
  have hf : freq (k i)=0 := by simp [freq,h]
  simp [fallRate,hf]

omit [DecidableEq S] in
theorem weighted_rise_difference {N : ℕ} (hN : 0<N) (q : S → S → ℝ) (k : Grid S N)
    (i : S) (f : ℝ → ℝ) :
    riseRate q k i*(f (freq (stepUp (k i)))-f (freq (k i))) =
      riseRate q k i*(f (freq (k i)+1/N)-f (freq (k i))) := by
  by_cases h : (k i).val=N
  · simp [riseRate_top hN q k i h]
  · have hl : (k i).val+1≤N := by have := (k i).isLt; omega
    have hf : freq (stepUp (k i))=freq (k i)+1/N := by
      simp [freq,stepUp,min_eq_left hl,Nat.cast_add,add_div]
    rw [hf]

omit [DecidableEq S] in
theorem weighted_fall_difference {N : ℕ} (q : S → S → ℝ) (k : Grid S N)
    (i : S) (f : ℝ → ℝ) :
    fallRate q k i*(f (freq (stepDown (k i)))-f (freq (k i))) =
      fallRate q k i*(f (freq (k i)-1/N)-f (freq (k i))) := by
  by_cases h : (k i).val=0
  · simp [fallRate_bottom q k i h]
  · have hl : 1≤(k i).val := by omega
    have hf : freq (stepDown (k i))=freq (k i)-1/N := by
      simp [freq,stepDown,Nat.cast_sub hl,sub_div]
    rw [hf]

theorem univariate_generator {N : ℕ} (hN : 0<N) (q : S → S → ℝ)
    (k : Grid S N) (i : S) (f : ℝ → ℝ) :
    generator q (fun b => f (freq (b i))) k =
      riseRate q k i*(f (freq (k i)+1/N)-f (freq (k i))) +
      fallRate q k i*(f (freq (k i)-1/N)-f (freq (k i))) := by
  unfold generator
  have h (j : S) : riseRate q k j*(f (freq (rise k j i))-f (freq (k i))) +
      fallRate q k j*(f (freq (fall k j i))-f (freq (k i))) =
      if j=i then (riseRate q k i*(f (freq (k i)+1/N)-f (freq (k i))) +
      fallRate q k i*(f (freq (k i)-1/N)-f (freq (k i)))) else 0 := by
    by_cases hj : j=i
    · subst j
      simp only [rise,fall,Function.update_self,ite_true]
      rw [weighted_rise_difference hN,weighted_fall_difference]
    · simp [rise,fall,hj,Ne.symm hj]
  simp only [h,sum_ite_eq',mem_univ,ite_true]

def drift {N : ℕ} (q : S → S → ℝ) (k : Grid S N) (i : S) : ℝ :=
  ∑ j, q i j*(freq (k j)-freq (k i))

def migrationVariance {N : ℕ} (q : S → S → ℝ) (k : Grid S N) (i : S) : ℝ :=
  ∑ j, q i j*((1-freq (k i))*freq (k j)+freq (k i)*(1-freq (k j)))

theorem drift_identity {N : ℕ} (hN : 0<N) (q : S → S → ℝ) (k : Grid S N) (i : S) :
    generator q (fun b => freq (b i)) k = drift q k i := by
  rw [univariate_generator hN q k i (fun x : ℝ => x)]
  have hn : (N:ℝ)≠0 := by exact_mod_cast hN.ne'
  unfold riseRate fallRate drift
  rw [show freq (k i)+1/N-freq (k i)=(1:ℝ)/N by ring,
    show freq (k i)-1/N-freq (k i)=-((1:ℝ)/N) by ring]
  simp only [add_mul,sum_mul]
  rw [add_add_add_comm,← sum_add_distrib]
  have hr (j : S) :
      ((N:ℝ)*q i j*(1-freq (k i))*freq (k j))*(1/N) +
      ((N:ℝ)*q i j*freq (k i)*(1-freq (k j)))*(-(1/N)) =
      q i j*(freq (k j)-freq (k i)) := by field_simp; ring
  simp_rw [hr]
  ring

theorem centered_square_identity {N : ℕ} (hN : 0<N) (q : S → S → ℝ) (k : Grid S N) (i : S) :
    generator q (fun b => (freq (b i)-freq (k i))^2) k =
      freq (k i)*(1-freq (k i)) + migrationVariance q k i/N := by
  rw [univariate_generator hN q k i (fun x => (x-freq (k i))^2)]
  have hn : (N:ℝ)≠0 := by exact_mod_cast hN.ne'
  have hu : (freq (k i)+1/N-freq (k i))^2 = (1/N:ℝ)^2 := by ring
  have hd : (freq (k i)-1/N-freq (k i))^2 = (1/N:ℝ)^2 := by ring
  simp only [hu,hd,sub_self,zero_pow (by decide : 2≠0),sub_zero]
  unfold riseRate fallRate migrationVariance
  simp only [add_mul,sum_mul]
  have hl : ((N:ℝ)^2/2*freq (k i)*(1-freq (k i)))*((1/N)^2) =
      freq (k i)*(1-freq (k i))/2 := by field_simp
  rw [hl]
  have hh (j : S) :
      ((N:ℝ)*q i j*(1-freq (k i))*freq (k j))*(1/N)^2 +
      ((N:ℝ)*q i j*freq (k i)*(1-freq (k j)))*(1/N)^2 =
      (q i j*((1-freq (k i))*freq (k j)+freq (k i)*(1-freq (k j))))/N := by field_simp
  rw [add_add_add_comm,← sum_add_distrib]
  simp only [hh,← sum_div]
  ring

theorem centered_cross_identity {N : ℕ} (q : S → S → ℝ) (k : Grid S N)
    (i j : S) (hij : i≠j) :
    generator q (fun b => (freq (b i)-freq (k i))*(freq (b j)-freq (k j))) k = 0 := by
  unfold generator
  apply sum_eq_zero
  intro u _
  by_cases hu : u=i
  · subst u
    simp [rise,fall,Ne.symm hij]
  · simp [rise,fall,Ne.symm hu]

omit [DecidableEq S] in
theorem migrationVariance_bound {N : ℕ} (hN : 0<N) (q : S → S → ℝ)
    (hq : ∀ i j, 0≤q i j) (k : Grid S N) (i : S) :
    0≤migrationVariance q k i ∧ migrationVariance q k i≤∑ j, q i j := by
  unfold migrationVariance
  have h (j : S) := freq_mem hN (k j)
  constructor
  · exact sum_nonneg (fun j _ => mul_nonneg (hq i j) (add_nonneg
      (mul_nonneg (sub_nonneg.mpr (h i).2) (h j).1)
      (mul_nonneg (h i).1 (sub_nonneg.mpr (h j).2))))
  · apply sum_le_sum
    intro j _
    conv_rhs => rw [← mul_one (q i j)]
    apply mul_le_mul_of_nonneg_left _ (hq i j)
    have h₁ := mul_le_mul_of_nonneg_left (h j).2 (sub_nonneg.mpr (h i).2)
    have h₂ := mul_le_mul_of_nonneg_left (sub_le_self (1:ℝ) (h j).1) (h i).1
    linarith

theorem centered_square_error {N : ℕ} (hN : 0<N) (q : S → S → ℝ) (hq : ∀ i j, 0≤q i j)
    (k : Grid S N) (i : S) :
    |generator q (fun b => (freq (b i)-freq (k i))^2) k - freq (k i)*(1-freq (k i))| ≤
      (∑ j, q i j)/N := by
  rw [centered_square_identity hN, add_sub_cancel_left]
  have h := migrationVariance_bound hN q hq k i
  have hNp : (0:ℝ)<N := by exact_mod_cast hN
  rw [abs_of_nonneg (div_nonneg h.1 hNp.le)]
  exact div_le_div_of_nonneg_right h.2 hNp.le

theorem generator_add {N : ℕ} (q : S → S → ℝ) (F G : Grid S N→ℝ) (k : Grid S N) :
    generator q (fun z => F z+G z) k = generator q F k+generator q G k := by
  unfold generator
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  ring

theorem generator_scale {N : ℕ} (q : S → S → ℝ) (F : Grid S N→ℝ) (k : Grid S N) (c : ℝ) :
    generator q (fun z => c*F z) k = c*generator q F k := by
  unfold generator
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  ring

theorem generator_add_const {N : ℕ} (q : S → S → ℝ) (F : Grid S N→ℝ) (k : Grid S N) (c : ℝ) :
    generator q (fun z => F z+c) k = generator q F k := by
  unfold generator
  apply sum_congr rfl
  intro i _
  ring

theorem square_generator {N : ℕ} (hN : 0<N) (q : S → S → ℝ) (k : Grid S N) (i : S) :
    generator q (fun z => freq (z i)^2) k =
      freq (k i)*(1-freq (k i)) + 2*freq (k i)*drift q k i + migrationVariance q k i/N := by
  have h : (fun z : Grid S N => freq (z i)^2) = fun z =>
      ((freq (z i)-freq (k i))^2+(2*freq (k i))*freq (z i))+(-(freq (k i))^2) := by
    funext z; ring
  rw [h,generator_add_const]
  rw [generator_add, generator_scale, centered_square_identity hN, drift_identity hN]
  ring

theorem mixed_generator {N : ℕ} (hN : 0<N) (q : S → S → ℝ) (k : Grid S N)
    (i j : S) (hij : i≠j) :
    generator q (fun z => freq (z i)*freq (z j)) k =
      freq (k i)*drift q k j + freq (k j)*drift q k i := by
  have h : (fun z : Grid S N => freq (z i)*freq (z j)) = fun z =>
      (((freq (z i)-freq (k i))*(freq (z j)-freq (k j))+freq (k i)*freq (z j))+
        freq (k j)*freq (z i))+(-(freq (k i)*freq (k j))) := by
    funext z; ring
  rw [h,generator_add_const]
  rw [generator_add, generator_add, generator_scale, generator_scale,
    centered_cross_identity _ _ _ _ hij, drift_identity hN, drift_identity hN,zero_add]

omit [Fintype S] [DecidableEq S] in
theorem approximate_duality {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (A : RateChain X) (B : RateChain Y) (H : Matrix X Y ℝ) (ε t : ℝ) (ht : 0≤t)
    (hε : ∀ x y, |(A.Q*H-H*B.Qᵀ) x y| ≤ ε) (x : X) (y : Y) :
    |(A.semigroup t*H) x y-(H*(B.semigroup t)ᵀ) x y| ≤ ε*t := by
  let E : Matrix X Y ℝ := A.Q*H-H*B.Qᵀ
  let f (s : ℝ) := (A.semigroup s*H*(B.semigroup (t-s))ᵀ) x y
  let g (s : ℝ) := (A.semigroup s*E*(B.semigroup (t-s))ᵀ) x y
  have hd (s : ℝ) : HasDerivAt f (g s) s := by
    have hA (a : Y) : HasDerivAt (fun u => (A.semigroup u*H) x a)
        (((A.semigroup s*A.Q)*H) x a) s := by
      simp only [Matrix.mul_apply] at ⊢
      exact HasDerivAt.fun_sum (u := univ) (fun j _ => (A.hasDerivAt_semigroup s x j).mul_const (H j a))
    have hB (a : Y) : HasDerivAt (fun u => B.semigroup (t-u) y a)
        (-(B.semigroup (t-s)*B.Q) y a) s := by
      simpa only [Function.comp_def,mul_neg_one] using
        (B.hasDerivAt_semigroup (t-s) y a).comp s ((hasDerivAt_id s).const_sub t)
    have hb := HasDerivAt.fun_sum (u := univ) (fun a _ => (hA a).mul (hB a))
    have hc : (∑ a, (((A.semigroup s*A.Q)*H) x a*B.semigroup (t-s) y a +
        (A.semigroup s*H) x a*(-(B.semigroup (t-s)*B.Q) y a))) = g s := by
      simp only [mul_neg, ← sub_eq_add_neg,sum_sub_distrib]
      change (((A.semigroup s*A.Q)*H)*(B.semigroup (t-s))ᵀ) x y -
        ((A.semigroup s*H)*(B.semigroup (t-s)*B.Q)ᵀ) x y = _
      simp only [g,E,Matrix.transpose_mul,Matrix.mul_assoc,Matrix.mul_sub,
        Matrix.sub_mul,Matrix.sub_apply]
    convert hb using 1
    · funext u
      simp [f, Matrix.mul_apply, Pi.mul_apply]
    · exact hc.symm
  have hb (s : ℝ) (hs : s ∈ Set.Icc 0 t) : ‖g s‖ ≤ ε := by
    have hB (a : Y) : 0≤B.semigroup (t-s) y a := B.semigroup_nonneg (sub_nonneg.mpr hs.2) _ _
    have hA (v : X) : 0≤A.semigroup s x v := A.semigroup_nonneg hs.1 _ _
    rw [Real.norm_eq_abs]
    change |(A.semigroup s*E*(B.semigroup (t-s))ᵀ) x y|≤ε
    rw [Matrix.mul_assoc]
    simp only [Matrix.mul_apply,Matrix.transpose_apply]
    calc
      _ ≤ ∑ v, |A.semigroup s x v*(∑ a, E v a*B.semigroup (t-s) y a)| :=
        abs_sum_le_sum_abs _ _
      _ ≤ ∑ v, A.semigroup s x v*ε := by
        apply sum_le_sum
        intro v _
        rw [abs_mul,abs_of_nonneg (hA v)]
        apply mul_le_mul_of_nonneg_left _ (hA v)
        calc
          _ ≤ ∑ a, |E v a*B.semigroup (t-s) y a| := abs_sum_le_sum_abs _ _
          _ ≤ ∑ a, ε*B.semigroup (t-s) y a := by
            apply sum_le_sum
            intro a _
            rw [abs_mul, abs_of_nonneg (hB a)]
            exact mul_le_mul_of_nonneg_right (hε v a) (hB a)
          _ = ε := by rw [← mul_sum,B.semigroup_row_sum,mul_one]
      _ = ε := by rw [← sum_mul,A.semigroup_row_sum,one_mul]
  have h := (convex_Icc (0:ℝ) t).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ => (hd s).hasDerivWithinAt) hb ⟨le_rfl,ht⟩ ⟨ht,le_rfl⟩
  simpa [f,A.semigroup_zero,B.semigroup_zero,Real.norm_eq_abs,abs_of_nonneg ht] using h

def twoSiteRates (a b : ℝ) : Fin 2 → Fin 2 → ℝ := ![![0,a],![b,0]]

theorem twoSiteRates_nonneg {a b : ℝ} (ha : 0≤a) (hb : 0≤b) :
    ∀ i j, 0≤twoSiteRates a b i j := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [twoSiteRates,ha,hb]

def degreeTwoQ (a b : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  ![![0,0,0,0,0,0], ![0,-a,a,0,0,0], ![0,b,-b,0,0,0],
    ![0,1,0,-(1+2*a),2*a,0], ![0,0,0,b,-(a+b),a],
    ![0,0,1,0,2*b,-(1+2*b)]]

def degreeTwoChain (a b : ℝ) (ha : 0≤a) (hb : 0≤b) : RateChain (Fin 6) where
  Q := degreeTwoQ a b
  off_diag_nonneg i j h := by
    fin_cases i <;> fin_cases j <;> norm_num [degreeTwoQ,ha,hb] at *
  row_sum i := by
    fin_cases i <;> norm_num [degreeTwoQ,Fin.sum_univ_succ]

def degreeTwoH (N : ℕ) : Matrix (Grid (Fin 2) N) (Fin 6) ℝ := fun k =>
  ![1,freq (k 0),freq (k 1),freq (k 0)^2,freq (k 0)*freq (k 1),freq (k 1)^2]

def degreeTwoCorrection {N : ℕ} (a b : ℝ) (k : Grid (Fin 2) N) : Fin 6 → ℝ :=
  ![0,0,0,migrationVariance (twoSiteRates a b) k 0/N,0,
    migrationVariance (twoSiteRates a b) k 1/N]

theorem degreeTwo_defect {N : ℕ} (hN : 0<N) (a b : ℝ) (ha : 0≤a) (hb : 0≤b)
    (k : Grid (Fin 2) N) (i : Fin 6) :
    ((chain hN (twoSiteRates a b) (twoSiteRates_nonneg ha hb)).Q*degreeTwoH N -
      degreeTwoH N*(degreeTwoChain a b ha hb).Qᵀ) k i = degreeTwoCorrection a b k i := by
  simp only [Matrix.sub_apply,Matrix.mul_apply, Matrix.transpose_apply,chain_action]
  fin_cases i
  · simp [degreeTwoH,degreeTwoChain,degreeTwoQ,degreeTwoCorrection,generator,Fin.sum_univ_succ]
  · change generator (twoSiteRates a b) (fun z => freq (z 0)) k - _ = _
    rw [drift_identity hN]
    simp [drift,twoSiteRates,degreeTwoH,degreeTwoChain,degreeTwoQ,degreeTwoCorrection,Fin.sum_univ_succ]
    ring
  · change generator (twoSiteRates a b) (fun z => freq (z 1)) k - _ = _
    rw [drift_identity hN]
    simp [drift,twoSiteRates,degreeTwoH,degreeTwoChain,degreeTwoQ,degreeTwoCorrection,Fin.sum_univ_succ]
    ring
  · change generator (twoSiteRates a b) (fun z => freq (z 0)^2) k - _ = _
    rw [square_generator hN]
    simp [drift,twoSiteRates,degreeTwoH,degreeTwoChain,degreeTwoQ,degreeTwoCorrection,Fin.sum_univ_succ]
    ring
  · change generator (twoSiteRates a b) (fun z => freq (z 0)*freq (z 1)) k - _ = _
    rw [mixed_generator hN _ _ _ _ (by decide)]
    simp [drift,twoSiteRates,degreeTwoH,degreeTwoChain,degreeTwoQ,degreeTwoCorrection,Fin.sum_univ_succ]
    ring
  · change generator (twoSiteRates a b) (fun z => freq (z 1)^2) k - _ = _
    rw [square_generator hN]
    simp [drift,twoSiteRates,degreeTwoH,degreeTwoChain,degreeTwoQ,degreeTwoCorrection,Fin.sum_univ_succ]
    ring

theorem degreeTwo_finite_horizon {N : ℕ} (hN : 0<N) (a b : ℝ) (ha : 0≤a) (hb : 0≤b)
    (t : ℝ) (ht : 0≤t) (k : Grid (Fin 2) N) (i : Fin 6) :
    |((chain hN (twoSiteRates a b) (twoSiteRates_nonneg ha hb)).semigroup t*degreeTwoH N) k i -
      (degreeTwoH N*((degreeTwoChain a b ha hb).semigroup t)ᵀ) k i| ≤ ((a+b)/N)*t := by
  have hp : (0:ℝ)<N := by exact_mod_cast hN
  apply approximate_duality _ _ _ ((a+b)/N) t ht _ k i
  intro z j
  rw [degreeTwo_defect hN a b ha hb]
  have hv (site : Fin 2) := migrationVariance_bound hN (twoSiteRates a b)
    (twoSiteRates_nonneg ha hb) z site
  have hbound (site : Fin 2) :
      |migrationVariance (twoSiteRates a b) z site/N|≤(a+b)/N := by
    rw [abs_of_nonneg (div_nonneg (hv site).1 hp.le)]
    apply div_le_div_of_nonneg_right _ hp.le
    refine (hv site).2.trans ?_
    fin_cases site <;> simp [twoSiteRates,Fin.sum_univ_two,ha,hb]
  fin_cases j <;> norm_num [degreeTwoCorrection,hbound,div_nonneg (add_nonneg ha hb) hp.le]

end Rhone.Probability.StructuredMoranGrid
