module

public import Rhone.MarkovChain.Structured.StructuredMoranGrid
public import Rhone.MarkovChain.Structured.StructuredFlemingViotHorizon
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Nat.Choose.Cast

@[expose] public section
noncomputable section

open scoped BigOperators
open Finset

namespace Rhone.Probability.StructuredMoranHigherMoments

def remainder (n : ℕ) (x h : ℝ) : ℝ :=
  (x+h)^n - x^n - (n:ℝ)*x^(n-1)*h - (n.choose 2:ℝ)*x^(n-2)*h^2

theorem remainder_bound (n : ℕ) (x h : ℝ) (hx : |x| ≤ 1) (hh : |h| ≤ 1) :
    |remainder n x h| ≤ (2:ℝ)^n * |h|^3 := by
  by_cases hn : 2 ≤ n
  · let f := fun k : ℕ => h^k * x^(n-k) * (n.choose k:ℝ)
    have hsplit : (∑ k ∈ range 3, f k) + (∑ k ∈ Ico 3 (n+1), f k) =
        ∑ k ∈ range (n+1), f k := Finset.sum_range_add_sum_Ico f (by omega)
    have hmain : remainder n x h = ∑ k ∈ Ico 3 (n+1), f k := by
      unfold remainder
      rw [add_comm x h, add_pow, ← show ∑ k ∈ range (n+1), f k =
        ∑ k ∈ range (n+1), h^k*x^(n-k)*(n.choose k:ℝ) from rfl, ← hsplit]
      simp [f, Finset.sum_range_succ]
      ring
    have hchoose : (∑ k ∈ range (n+1), (n.choose k:ℝ)) = (2:ℝ)^n := by
      exact_mod_cast Nat.sum_range_choose n
    rw [hmain]
    calc
      _ ≤ ∑ k ∈ Ico 3 (n+1), |f k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Ico 3 (n+1), (n.choose k:ℝ)*|h|^3 := by
        apply Finset.sum_le_sum
        intro k hk
        have hk₃ := (Finset.mem_Ico.mp hk).1
        have hhp : |h|^k ≤ |h|^3 :=
          pow_right_anti₀ (abs_nonneg _) hh hk₃
        have hxp : |x|^(n-k) ≤ 1 := by
          exact pow_le_one₀ (abs_nonneg x) hx
        have hc : 0 ≤ (n.choose k:ℝ) := by positivity
        simp only [f, abs_mul, abs_pow, abs_of_nonneg hc]
        calc
          _ ≤ (|h|^3*1)*(n.choose k:ℝ) := by gcongr
          _ = _ := by ring
      _ ≤ ∑ k ∈ range (n+1), (n.choose k:ℝ)*|h|^3 := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro k hk
          exact Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2
        · intro k _ _
          positivity
      _ = _ := by rw [← Finset.sum_mul, hchoose]
  · interval_cases n <;> simp [remainder]

open Rhone.MarkovChain
open scoped Matrix
open StructuredMoranGrid (Grid freq riseRate fallRate rise fall drift migrationVariance)
open StructuredFlemingViotCylinder (State monomial lower coordDeriv coordDeriv₂)
open StructuredFlemingViotHorizon (Counts H spatialChain)

variable {S : Type*} [Fintype S] [DecidableEq S] {N D : ℕ}

def gridState (hN : 0<N) (k : Grid S N) : State S where
  mass i := ![freq (k i), 1-freq (k i)]
  nonneg i a := by
    fin_cases a
    · exact (StructuredMoranGrid.freq_mem hN (k i)).1
    · exact sub_nonneg.mpr (StructuredMoranGrid.freq_mem hN (k i)).2
  normalized i := by simp [Fin.sum_univ_two]

private theorem prod_update (x : S → ℝ) (n : S → ℕ) (i : S) (y : ℝ) (m : ℕ) :
    monomial (Function.update x i y) (Function.update n i m) =
      (∏ j ∈ univ.erase i, x j^n j)*y^m := by
  unfold monomial
  rw [← prod_erase_mul univ _ (mem_univ i), Function.update_self, Function.update_self]
  congr 1
  apply prod_congr rfl
  intro j hj
  simp [ne_of_mem_erase hj]

private theorem prod_lower (x : S → ℝ) (n : S → ℕ) (i : S) (m : ℕ) :
    monomial x (lower n i m) = (∏ j ∈ univ.erase i, x j^n j)*x i^(n i-m) := by
  simpa [lower] using (prod_update x n i (x i) (n i-m))

private theorem coordinate_rise (k : Grid S N) (n : S → ℕ) (i : S) :
    monomial (fun j => freq (rise k i j)) n =
      (∏ j ∈ univ.erase i, freq (k j)^n j)*freq (StructuredMoranGrid.stepUp (k i))^(n i) := by
  rw [show (fun j => freq (rise k i j)) =
    Function.update (fun j => freq (k j)) i (freq (StructuredMoranGrid.stepUp (k i))) by
      funext j
      by_cases hij : j=i <;> simp [rise,hij]]
  simpa using prod_update (fun j => freq (k j)) n i
    (freq (StructuredMoranGrid.stepUp (k i))) (n i)

private theorem coordinate_fall (k : Grid S N) (n : S → ℕ) (i : S) :
    monomial (fun j => freq (fall k i j)) n =
      (∏ j ∈ univ.erase i, freq (k j)^n j)*freq (StructuredMoranGrid.stepDown (k i))^(n i) := by
  rw [show (fun j => freq (fall k i j)) =
    Function.update (fun j => freq (k j)) i (freq (StructuredMoranGrid.stepDown (k i))) by
      funext j
      by_cases hij : j=i <;> simp [fall,hij]]
  simpa using prod_update (fun j => freq (k j)) n i
    (freq (StructuredMoranGrid.stepDown (k i))) (n i)

private theorem choose_two (d : ℕ) :
    (d.choose 2:ℝ) = (d:ℝ)*((d-1:ℕ):ℝ)/2 := by
  cases d with
  | zero => norm_num
  | succ d =>
    rw [Nat.cast_choose_two, Nat.cast_sub (Nat.succ_pos d)]
    norm_num [Nat.succ_eq_add_one]

private theorem square_rate (hN : 0<N) (q : S→S→ℝ) (k : Grid S N) (i : S) :
    (riseRate q k i+fallRate q k i)*(1/N:ℝ)^2 =
      freq (k i)*(1-freq (k i))+migrationVariance q k i/N := by
  rw [← StructuredMoranGrid.centered_square_identity hN,
    StructuredMoranGrid.univariate_generator hN q k i (fun x => (x-freq (k i))^2)]
  ring

private theorem linear_rate (hN : 0<N) (q : S→S→ℝ) (k : Grid S N) (i : S) :
    riseRate q k i*(1/N:ℝ)+fallRate q k i*(-(1/N:ℝ)) = drift q k i := by
  rw [← StructuredMoranGrid.drift_identity hN,
    StructuredMoranGrid.univariate_generator hN q k i (fun x : ℝ => x)]
  ring

def defectConstant (D : ℕ) (q : S → S → ℝ) : ℝ :=
  ∑ i, ((2:ℝ)^D*(1+∑ j, q i j)+(D:ℝ)^2*(∑ j, q i j))

def panel (hN : 0<N) (D : ℕ) : Matrix (Grid S N) (Counts S D) ℝ :=
  fun k n => H (gridState hN k) n

private theorem scalar_defect (d D : ℕ) (hd : d≤D) (x h r f v m b p : ℝ)
    (hx : 0≤x ∧ x≤1) (hh : 0≤h ∧ h≤1) (hr : 0≤r) (hf : 0≤f)
    (hv : 0≤v ∧ v≤m) (hp : 0≤p ∧ p≤1)
    (hlin : r*h+f*(-h)=b) (hsq : (r+f)*h^2=x*(1-x)+v*h) :
    |r*(p*(x+h)^d-p*x^d)+f*(p*(x-h)^d-p*x^d) -
      (x*(1-x)*(p*(d.choose 2:ℝ)*x^(d-2)) + b*(p*(d:ℝ)*x^(d-1)))|
      ≤ ((2:ℝ)^D*(1+m)+(D:ℝ)^2*m)*h := by
  let a := p*(d.choose 2:ℝ)*x^(d-2)
  obtain ⟨hx0,hx1⟩ := hx
  obtain ⟨hh0,hh1⟩ := hh
  obtain ⟨hv0,hv1⟩ := hv
  obtain ⟨hp0,hp1⟩ := hp
  have hsh : 0 ≤ x*(1-x)+v*h := add_nonneg (mul_nonneg hx0 (sub_nonneg.mpr hx1)) (mul_nonneg hv0 hh0)
  have hxp : |x|≤1 := by simpa [abs_of_nonneg hx0] using hx1
  have hpr := remainder_bound d x h hxp (by simpa [abs_of_nonneg hh0] using hh1)
  have hmr := remainder_bound d x (-h) hxp (by simpa [abs_of_nonneg hh0] using hh1)
  rw [abs_of_nonneg hh0] at hpr
  rw [abs_neg,abs_of_nonneg hh0] at hmr
  have ha : 0≤a := by dsimp [a]; positivity
  have hab : a≤(D:ℝ)^2 := by
    have hdR : (d:ℝ)≤D := by exact_mod_cast hd
    have hd₁ : ((d-1:ℕ):ℝ)≤D := by exact_mod_cast (show d-1≤D by omega)
    have hpw : x^(d-2)≤1 := pow_le_one₀ hx0 hx1
    have hc : (d.choose 2:ℝ)≤(D:ℝ)^2 := by
      rw [choose_two,pow_two]
      have hmul : (d:ℝ)*((d-1:ℕ):ℝ)≤(D:ℝ)*D := by gcongr
      linarith [show 0≤(d:ℝ)*((d-1:ℕ):ℝ) by positivity]
    dsimp [a]
    calc
      _ ≤ 1*(d.choose 2:ℝ)*1 := by gcongr
      _ ≤ _ := by simpa using hc
  have hrem : |r*p*remainder d x h+f*p*remainder d x (-h)| ≤
      (2:ℝ)^D*(1+m)*h := by
    calc
      _ ≤ |r*p*remainder d x h|+|f*p*remainder d x (-h)| := abs_add_le _ _
      _ ≤ r*p*((2:ℝ)^d*h^3)+f*p*((2:ℝ)^d*h^3) := by
        rw [abs_mul,abs_mul,abs_mul,abs_mul,
          abs_of_nonneg hr,abs_of_nonneg hf,abs_of_nonneg hp0]
        gcongr
      _ = (2:ℝ)^d*p*((r+f)*h^2)*h := by ring
      _ = (2:ℝ)^d*p*(x*(1-x)+v*h)*h := by rw [hsq]
      _ ≤ (2:ℝ)^D*1*(1+m)*h := by
        have hpow : (2:ℝ)^d≤(2:ℝ)^D := pow_le_pow_right₀ (by norm_num) hd
        have hs : x*(1-x)+v*h≤1+m := by
          have hhx : x*(1-x)≤1 := by nlinarith [sq_nonneg x]
          have hhv : v*h≤v := mul_le_of_le_one_right hv0 hh1
          linarith
        gcongr
      _ = _ := by ring
  have hidentity :
      r*(p*(x+h)^d-p*x^d)+f*(p*(x-h)^d-p*x^d) -
        (x*(1-x)*a + b*(p*(d:ℝ)*x^(d-1))) =
        (r*p*remainder d x h+f*p*remainder d x (-h))+a*(v*h) := by
    rw [← hlin, show v*h=(r+f)*h^2-x*(1-x) by linarith]
    unfold a remainder
    ring
  change |r*(p*(x+h)^d-p*x^d)+f*(p*(x-h)^d-p*x^d) -
    (x*(1-x)*a + b*(p*(d:ℝ)*x^(d-1)))| ≤ _
  rw [hidentity]
  calc
    _ ≤ |r*p*remainder d x h+f*p*remainder d x (-h)|+|a*(v*h)| := abs_add_le _ _
    _ ≤ (2:ℝ)^D*(1+m)*h+(D:ℝ)^2*m*h := by
      rw [abs_of_nonneg (mul_nonneg ha (mul_nonneg hv0 hh0)), ← mul_assoc a v h]
      gcongr
    _ = _ := by ring

omit [Fintype S] [DecidableEq S] in
private theorem gridState_freq (hN : 0<N) (k : Grid S N) :
    (gridState hN k).freq = fun i => freq (k i) := rfl

theorem generator_defect (hN : 0<N) (q : S→S→ℝ) (hq : ∀ i j, 0≤q i j)
    (k : Grid S N) (n : Counts S D) :
    |StructuredMoranGrid.generator q (fun k' => panel hN D k' n) k -
      StructuredFlemingViotCylinder.generator q (gridState hN k) n.val| ≤
      defectConstant D q/N := by
  let x := fun i => freq (k i)
  let p := fun i => ∏ j ∈ univ.erase i, x j^n.val j
  let U := fun i => riseRate q k i*(p i*(x i+1/N)^(n.val i)-p i*x i^(n.val i))+
    fallRate q k i*(p i*(x i-1/N)^(n.val i)-p i*x i^(n.val i))
  let V := fun i => x i*(1-x i)*(p i*((n.val i).choose 2:ℝ)*x i^(n.val i-2))+
    drift q k i*(p i*(n.val i:ℝ)*x i^(n.val i-1))
  have hg : StructuredMoranGrid.generator q (fun k' => panel hN D k' n) k =
      ∑ i, U i := by
    unfold StructuredMoranGrid.generator
    simp only [panel,H,StructuredFlemingViotCylinder.sampleCylinder_eq_monomial,gridState_freq]
    apply sum_congr rfl
    intro i _
    rw [coordinate_rise,coordinate_fall,show monomial x n.val = p i*x i^(n.val i) by
      unfold monomial p
      exact (prod_erase_mul univ _ (mem_univ i)).symm]
    exact congrArg₂ (·+·)
      (StructuredMoranGrid.weighted_rise_difference hN q k i (fun y => p i*y^(n.val i)))
      (StructuredMoranGrid.weighted_fall_difference q k i (fun y => p i*y^(n.val i)))
  have hv : StructuredFlemingViotCylinder.generator q (gridState hN k) n.val =
      ∑ i, V i := by
    unfold StructuredFlemingViotCylinder.generator
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    simp only [StructuredFlemingViotCylinder.sampleVariance_eq,
      StructuredFlemingViotCylinder.flow_eq,gridState_freq,coordDeriv,coordDeriv₂,prod_lower,V,p]
    unfold drift
    rw [sum_mul,choose_two]
    congr 1
    · ring
    · apply sum_congr rfl
      intro j _
      ring
  rw [hg,hv,← sum_sub_distrib]
  have hNR : (1:ℝ)≤N := by exact_mod_cast hN
  have hb : 0≤(1/N:ℝ) ∧ (1/N:ℝ)≤1 :=
    ⟨by positivity, (div_le_one (by linarith)).mpr hNR⟩
  have hx (i : S) := StructuredMoranGrid.freq_mem hN (k i)
  calc
    _ ≤ ∑ i, |U i-V i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ((2:ℝ)^D*(1+∑ j, q i j)+(D:ℝ)^2*(∑ j, q i j))*(1/N) := by
      apply sum_le_sum
      intro i _
      have hd : n.val i ≤ D := (single_le_sum (f:=n.val)
        (fun j _ => Nat.zero_le (n.val j)) (mem_univ i)).trans n.property
      have hp : 0≤p i ∧ p i≤1 := by
        constructor
        · apply prod_nonneg
          intro j _
          exact pow_nonneg (hx j).1 _
        · exact prod_le_one₀ (fun j _ => pow_nonneg (hx j).1 _)
            (fun j _ => pow_le_one₀ (hx j).1 (hx j).2)
      exact scalar_defect _ _ hd _ _ _ _ _ _ _ _ (hx i) hb
        (StructuredMoranGrid.riseRate_nonneg hN q hq k i)
        (StructuredMoranGrid.fallRate_nonneg hN q hq k i)
        (StructuredMoranGrid.migrationVariance_bound hN q hq k i) hp (linear_rate hN q k i)
        (by rw [square_rate hN]; ring)
    _ = _ := by rw [← sum_mul]; unfold defectConstant; ring

theorem all_degree_finite_horizon (hN : 0<N) (q : S→S→ℝ) (hq : ∀ i j, 0≤q i j)
    (t : ℝ) (ht : 0≤t) (k : Grid S N) (n : Counts S D) :
    |((StructuredMoranGrid.chain hN q hq).semigroup t*panel (S:=S) hN D) k n -
      (panel (S:=S) hN D*((spatialChain D q hq).semigroup t)ᵀ) k n|
        ≤ defectConstant D q*t/N := by
  rw [mul_div_right_comm]
  apply StructuredMoranGrid.approximate_duality _ _ _ _ _ ht _ k n
  intro k' n'
  have hm := StructuredMoranGrid.chain_action hN q hq (fun y => panel hN D y n') k'
  have hg := StructuredFlemingViotHorizon.chain_action q hq (gridState hN k') n'
  simp only [Matrix.sub_apply,Matrix.mul_apply,Matrix.transpose_apply]
  rw [hm,show (∑ y, panel hN D k' y*(spatialChain D q hq).Q n' y) =
    StructuredFlemingViotCylinder.generator q (gridState hN k') n'.val by
      simp only [panel,mul_comm (H (gridState hN k') _)]
      exact hg]
  exact generator_defect hN q hq k' n'

def addCounts {D₁ D₂ : ℕ} (n : Counts S D₁) (m : Counts S D₂) : Counts S (D₁+D₂) :=
  ⟨fun i => n.val i+m.val i, by rw [sum_add_distrib]; exact Nat.add_le_add n.property m.property⟩

omit [DecidableEq S] in
theorem panel_add (hN : 0<N) (k : Grid S N) {D₁ D₂ : ℕ}
    (n : Counts S D₁) (m : Counts S D₂) :
    panel hN (D₁+D₂) k (addCounts n m) = panel hN D₁ k n*panel hN D₂ k m := by
  simp only [panel,H,StructuredFlemingViotCylinder.sampleCylinder_eq_monomial,monomial,
    addCounts,pow_add,prod_mul_distrib]

omit [DecidableEq S] in
theorem panel_unit (hN : 0<N) (k : Grid S N) (n : Counts S D) :
    0≤panel hN D k n ∧ panel hN D k n≤1 := by
  simp only [panel,H,StructuredFlemingViotCylinder.sampleCylinder_eq_monomial,monomial,gridState_freq]
  have hf (i : S) := StructuredMoranGrid.freq_mem hN (k i)
  exact ⟨prod_nonneg (fun i _ => pow_nonneg (hf i).1 _), prod_le_one₀
    (fun i _ => pow_nonneg (hf i).1 _) (fun i _ => pow_le_one₀ (hf i).1 (hf i).2)⟩

omit [Fintype S] [DecidableEq S] in
private theorem row_bound {E : Type*} [Fintype E] [DecidableEq E] (A : RateChain E)
    (t : ℝ) (ht : 0≤t) (e : E) (f : E→ℝ) (C : ℝ) (h : ∀ y, |f y|≤C) :
    |∑ y, A.semigroup t e y*f y|≤C := by
  calc
    _ ≤ ∑ y, |A.semigroup t e y*f y| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ y, A.semigroup t e y*C := by
      apply sum_le_sum
      intro y _
      have hp := A.semigroup_nonneg ht e y
      rw [abs_mul,abs_of_nonneg hp]
      exact mul_le_mul_of_nonneg_left (h y) hp
    _ = C := by rw [← sum_mul,A.semigroup_row_sum,one_mul]

theorem all_degree_row (hN : 0<N) (q : S→S→ℝ) (hq : ∀ i j, 0≤q i j)
    (t : ℝ) (ht : 0≤t) (k : Grid S N) (n : Counts S D) :
    |(∑ k', (StructuredMoranGrid.chain hN q hq).semigroup t k k'*panel hN D k' n) -
      (∑ b, (spatialChain D q hq).semigroup t n b*panel hN D k b)|≤
        defectConstant D q*t/N := by
  simpa [Matrix.mul_apply,Matrix.transpose_apply,mul_comm (panel hN D k _)] using
    all_degree_finite_horizon hN q hq t ht k n

inductive Schedule (S : Type*) [Fintype S] : ℕ → Type _
  | nil : Schedule S 0
  | cons {D₁ D₂ : ℕ} (gap : ℝ) (nonneg : 0≤gap) (n : Counts S D₁)
      (tail : Schedule S D₂) : Schedule S (D₁+D₂)

def zeroCounts : Counts S 0 := ⟨fun _ => 0, by simp⟩

def lineageMass (q : S→S→ℝ) (hq : ∀ i j, 0≤q i j) :
    {D : ℕ} → Schedule S D → Counts S D → ℝ
  | _, .nil, c => if c=zeroCounts then 1 else 0
  | _, .cons t _ n tail, c =>
      ∑ b, lineageMass q hq tail b*(spatialChain _ q hq).semigroup t (addCounts n b) c

def forwardMoment (hN : 0<N) (q : S→S→ℝ) (hq : ∀ i j, 0≤q i j) :
    {D : ℕ} → Schedule S D → Grid S N → ℝ
  | _, .nil, _ => 1
  | _, .cons t _ n tail, k =>
      ∑ y, (StructuredMoranGrid.chain hN q hq).semigroup t k y*
        panel hN _ y n*forwardMoment hN q hq tail y

def scheduleCost (q : S→S→ℝ) : {D : ℕ} → Schedule S D → ℝ
  | _, .nil => 0
  | _, @Schedule.cons _ _ D₁ D₂ t _ _ tail => defectConstant (D₁+D₂) q*t+scheduleCost q tail

theorem lineageMass_nonneg (q : S→S→ℝ) (hq : ∀ i j, 0≤q i j)
    (a : Schedule S D) (c : Counts S D) : 0≤lineageMass q hq a c := by
  induction a with
  | nil =>
    rw [lineageMass]
    split <;> norm_num
  | cons t ht n tail ih =>
    rw [lineageMass]
    exact sum_nonneg fun b _ => mul_nonneg (ih b) ((spatialChain _ q hq).semigroup_nonneg ht _ _)

theorem lineageMass_sum (q : S→S→ℝ) (hq : ∀ i j, 0≤q i j)
    (a : Schedule S D) : ∑ c, lineageMass q hq a c=1 := by
  induction a with
  | nil => simp [lineageMass]
  | cons t _ n tail ih =>
    simp only [lineageMass]
    rw [sum_comm]
    simp only [← mul_sum, RateChain.semigroup_row_sum, mul_one]
    exact ih

theorem all_schedule_moments (hN : 0<N) (q : S→S→ℝ) (hq : ∀ i j, 0≤q i j)
    (a : Schedule S D) (k : Grid S N) :
    |forwardMoment hN q hq a k - ∑ c, lineageMass q hq a c*panel hN D k c| ≤
      scheduleCost q a/N := by
  induction a generalizing k with
  | nil =>
    rw [forwardMoment,scheduleCost,zero_div]
    simp only [lineageMass,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',mem_univ,ite_true]
    simp [panel,H,zeroCounts,monomial,StructuredFlemingViotCylinder.sampleCylinder_eq_monomial]
  | @cons D₁ D₂ t ht n tail ih =>
    let A := StructuredMoranGrid.chain hN q hq
    let B := spatialChain (D₁+D₂) q hq
    let F := forwardMoment hN q hq tail
    let G := fun y => ∑ b, lineageMass q hq tail b*panel hN D₂ y b
    let L := fun J : Grid S N→ℝ => ∑ y, A.semigroup t k y*panel hN D₁ y n*J y
    let R := ∑ b, lineageMass q hq tail b*
      (∑ c, B.semigroup t (addCounts n b) c*panel hN (D₁+D₂) k c)
    have hright : (∑ c, lineageMass q hq (.cons t ht n tail) c*
          panel hN (D₁+D₂) k c)=R := by
      simp only [lineageMass,R,B,sum_mul,mul_sum]
      rw [sum_comm]
      simp only [mul_assoc]
    rw [hright]
    change |L F-R|≤(defectConstant (D₁+D₂) q*t+scheduleCost q tail)/N
    have hl : |L F-L G|≤scheduleCost q tail/N := by
      have hdiff : L F-L G = ∑ y, A.semigroup t k y*(panel hN D₁ y n*(F y-G y)) := by
        dsimp [L]
        rw [← sum_sub_distrib]
        apply sum_congr rfl
        intro y _
        ring
      rw [hdiff]
      apply row_bound A t ht
      intro y
      have hunit := panel_unit hN y n
      rw [abs_mul,abs_of_nonneg hunit.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) hunit.2).trans (ih y)
    have hr : |L G-R|≤defectConstant (D₁+D₂) q*t/N := by
      have hswap : L G = ∑ b, lineageMass q hq tail b*
          (∑ y, A.semigroup t k y*panel hN (D₁+D₂) y (addCounts n b)) := by
        dsimp [L,G]
        simp only [mul_sum,panel_add]
        rw [sum_comm]
        apply sum_congr rfl
        intro b _
        apply sum_congr rfl
        intro y _
        ring
      rw [hswap]
      dsimp [R]
      rw [← sum_sub_distrib]
      simp only [← mul_sub]
      calc
        _ ≤ ∑ b, |lineageMass q hq tail b*
            ((∑ y, A.semigroup t k y*panel hN (D₁+D₂) y (addCounts n b)) -
              ∑ c, B.semigroup t (addCounts n b) c*panel hN (D₁+D₂) k c)| :=
          abs_sum_le_sum_abs _ _
        _ ≤ ∑ b, lineageMass q hq tail b*(defectConstant (D₁+D₂) q*t/N) := by
          apply sum_le_sum
          intro b _
          have hb := lineageMass_nonneg q hq tail b
          rw [abs_mul,abs_of_nonneg hb]
          exact mul_le_mul_of_nonneg_left
            (all_degree_row hN q hq t ht k (addCounts n b)) hb
        _ = _ := by rw [← sum_mul,lineageMass_sum,one_mul]
    rw [show L F-R=L F-L G+(L G-R) by ring,add_div]
    exact (abs_add_le _ _).trans ((add_le_add hl hr).trans (add_comm _ _).le)

end Rhone.Probability.StructuredMoranHigherMoments
