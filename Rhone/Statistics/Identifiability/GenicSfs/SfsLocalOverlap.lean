/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Rhone.Statistics.SfsNonIdentifiability
public import Rhone.Statistics.Identifiability.GenicSfs.SfsSeparator

/-! # Local overlap of genic and neutral site frequency spectra at every fixed sample size -/

@[expose] public section

namespace Rhone.Statistics.Identifiability

open Coalescent Filter Finset Matrix MeasureTheory
open scoped Interval NNReal Topology

private theorem geometric_sub_sum (z : ℝ) (n : ℕ) :
    (∑ j ∈ range n, (z ^ j - z ^ (j + 1))) + z ^ n = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    linarith

private theorem unitGrid_exp (r : ℝ) (e : ℕ) :
    Real.exp (-(r * (e : ℝ))) = Real.exp (-r) ^ e := by
  rw [← Real.exp_nat_mul]
  congr 1
  ring

/-- Source: myers_fefferman_patterson2008, secs. 3–5. -/
theorem eventually_exists_neutral_clock_moments {K : ℕ} (r : Fin K → ℝ)
    (hr : ∀ i, 0 < r i) (hrinj : Function.Injective r) :
    ∀ᶠ y : Fin K → ℝ in 𝓝 (fun i => 1 / r i),
      ∃ a : ℕ → ℝ, IsEpochSchedule K (gridChangePoint (fun e => (e : ℝ)) a) a ∧
        a K = 1 ∧
        ∀ i, clockLaplace (piecewiseSize K (gridChangePoint (fun e => (e : ℝ)) a) a) (r i) =
          y i := by
  let z : Fin K → ℝ := fun i => Real.exp (-r i)
  let V : Matrix (Fin K) (Fin K) ℝ := Matrix.vandermonde z
  have hz (i : Fin K) : z i < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos (hr i))
  have hz0 (i : Fin K) : 1 - z i ≠ 0 := (sub_pos.mpr (hz i)).ne'
  have hinj : Function.Injective z := fun _ _ hij =>
    hrinj (neg_injective (Real.exp_injective hij))
  have hdet : IsUnit V.det := isUnit_iff_ne_zero.mpr
    (Matrix.det_vandermonde_ne_zero_iff.mpr hinj)
  let d (y : Fin K → ℝ) : Fin K → ℝ := fun i => r i * (y i - 1 / r i) / (1 - z i)
  let b (y : Fin K → ℝ) : Fin K → ℝ := V⁻¹ *ᵥ d y
  have hB (y : Fin K → ℝ) : V *ᵥ b y = d y := by
    rw [show b y = V⁻¹ *ᵥ d y by rfl, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  have hb0 : b (fun i => 1 / r i) = 0 := by
    have hd0 : d (fun i => 1 / r i) = 0 := by
      ext i
      simp [d]
    rw [show b (fun i => 1 / r i) = V⁻¹ *ᵥ d (fun i => 1 / r i) by rfl,
      hd0, Matrix.mulVec_zero]
  have hdcont (i : Fin K) : Continuous (fun y : Fin K → ℝ => d y i) := by
    dsimp [d]
    exact (continuous_const.mul ((continuous_apply i).sub continuous_const)).div_const _
  have hbcont (e : Fin K) : Continuous (fun y : Fin K → ℝ => b y e) := by
    change Continuous (fun y : Fin K → ℝ => ∑ i, V⁻¹ e i * d y i)
    exact continuous_finsetSum _ fun i _ => continuous_const.mul (hdcont i)
  have hpos : ∀ᶠ y in 𝓝 (fun i : Fin K => 1 / r i), ∀ e : Fin K, 0 < 1 + b y e := by
    apply Filter.eventually_all.mpr
    intro e
    have ho : IsOpen {y : Fin K → ℝ | 0 < 1 + b y e} :=
      isOpen_lt continuous_const (continuous_const.add (hbcont e))
    apply ho.mem_nhds
    change 0 < 1 + b (fun i => 1 / r i) e
    rw [hb0]
    norm_num
  filter_upwards [hpos] with y hy
  let amp : ℕ → ℝ := fun e => if he : e < K then b y ⟨e, he⟩ else 0
  let a : ℕ → ℝ := fun e => 1 + amp e
  have ha (e : ℕ) : 0 < a e := by
    dsimp [a, amp]
    split_ifs with he
    · exact hy ⟨e, he⟩
    · norm_num
  let x : ℕ → ℝ := fun e => (e : ℝ)
  have hSchedule : IsEpochSchedule K (gridChangePoint x a) a :=
    isEpochSchedule_gridChangePoint
      (fun e _ => by dsimp [x]; exact_mod_cast Nat.lt_succ_self e) (fun e _ => ha e)
  have haK : a K = 1 := by simp [a, amp]
  refine ⟨a, hSchedule, haK, fun i => ?_⟩
  have hclock := clockLaplace_piecewiseSize hSchedule (hr i)
  have hIntensity (e : ℕ) (he : e ≤ K) :
      epochIntensity (gridChangePoint x a) a e = x e :=
    epochIntensity_gridChangePoint (by norm_num [x]) (fun e _ => ha e) he
  have hweights :
      (∑ e ∈ range (K + 1), a e *
        epochWeight K (epochIntensity (gridChangePoint x a) a) (r i) e) =
      ∑ e ∈ range (K + 1), a e * epochWeight K x (r i) e := by
    apply sum_congr rfl
    intro e he
    rw [epochWeight_congr hIntensity (r i) (by have := mem_range.mp he; omega)]
  rw [hweights, sum_range_succ, haK, one_mul, epochWeight, ite_eq_right (lt_irrefl K)] at hclock
  have hfinite :
      (∑ e ∈ range K, a e * epochWeight K x (r i) e) =
      ∑ e ∈ range K, (1 + amp e) * (z i ^ e - z i ^ (e + 1)) := by
    apply sum_congr rfl
    intro e he
    rw [epochWeight, ite_eq_left (mem_range.mp he)]
    dsimp [x, a, z]
    rw [unitGrid_exp, unitGrid_exp]
  rw [hfinite, unitGrid_exp] at hclock
  have hsum (e : ℕ) :
      (1 + amp e) * (z i ^ e - z i ^ (e + 1)) =
      (z i ^ e - z i ^ (e + 1)) + (1 - z i) * (z i ^ e * amp e) := by
    rw [pow_succ]
    ring
  simp_rw [hsum] at hclock
  rw [sum_add_distrib, ← mul_sum] at hclock
  have htel := geometric_sub_sum (z i) K
  have hEval : (∑ e ∈ range K, z i ^ e * amp e) = d y i := by
    rw [← Fin.sum_univ_eq_sum_range]
    have heq := congrFun (hB y) i
    change (∑ e : Fin K, z i ^ (e : ℕ) * b y e) = d y i at heq
    simpa [amp] using heq
  rw [hEval] at hclock
  change clockLaplace (piecewiseSize K (gridChangePoint x a) a) (r i) = y i
  rw [hclock]
  dsimp [d]
  field_simp [hz0 i, (hr i).ne']
  linarith

/-- Source: wakeley2009, sec. 3.2. -/
def levelRewardMatrix (K : ℕ) : Matrix (Fin K) (Fin K) ℝ :=
  Matrix.of fun i j => ((j : ℕ) + 2 : ℕ) * (subtendProb (K + 1) ((j : ℕ) + 2)
    (K - (i : ℕ)) : ℝ)

/-- Source: wakeley2009, sec. 3.2. -/
noncomputable def levelClockMatrix (K : ℕ) : Matrix (Fin K) (Fin K) ℝ :=
  Matrix.of fun i j => if (i : ℕ) + 2 ≤ (j : ℕ) + 2 then
    lineageCoeff (K + 1) ((i : ℕ) + 2) ((j : ℕ) + 2) else 0

private theorem isUnit_det_levelRewardMatrix (K : ℕ) : IsUnit (levelRewardMatrix K).det := by
  have htri : (levelRewardMatrix K).IsLowerTriangular := by
    intro i j hij
    have hij' : (i : ℕ) < (j : ℕ) := hij
    simp [levelRewardMatrix, subtendProb, Nat.choose_eq_zero_of_lt hij']
  rw [Matrix.det_of_isLowerTriangular _ htri]
  apply isUnit_iff_ne_zero.mpr
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  have hi : (i : ℕ) < K := i.isLt
  have hd : 0 < K.choose ((i : ℕ) + 1) := Nat.choose_pos (by omega)
  have hp : 0 < levelRewardMatrix K i i := by
    simp only [levelRewardMatrix, Matrix.of_apply, subtendProb, Nat.add_sub_cancel,
      show K + 1 - (K - (i : ℕ)) - 1 = (i : ℕ) by omega, Nat.choose_self, Rat.cast_div,
      Rat.cast_natCast, Nat.cast_one]
    positivity
  exact hp.ne'

private theorem isUnit_det_levelClockMatrix (K : ℕ) : IsUnit (levelClockMatrix K).det := by
  have htri : (levelClockMatrix K).IsUpperTriangular := by
    intro i j hij
    have hij' : (j : ℕ) < (i : ℕ) := hij
    have h : ¬(i : ℕ) + 2 ≤ (j : ℕ) + 2 := by omega
    simp only [levelClockMatrix, Matrix.of_apply, ite_eq_right h]
  rw [Matrix.det_of_isUpperTriangular htri]
  apply isUnit_iff_ne_zero.mpr
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  have hp : 0 < levelClockMatrix K i i := by
    simp only [levelClockMatrix, Matrix.of_apply, le_refl, ↓reduceIte, lineageCoeff, Nat.sub_self,
      pow_zero, one_mul, Nat.cast_add, Nat.cast_ofNat]
    have hfactor : (0 : ℝ) < 2 * (((i : ℕ) : ℝ) + 2) - 1 := by
      linarith [Nat.cast_nonneg (α := ℝ) (i : ℕ)]
    positivity
  exact hp.ne'

private theorem sum_levels (K : ℕ) (f : ℕ → ℝ) :
    (∑ j ∈ Icc 2 (K + 1), f j) = ∑ j : Fin K, f ((j : ℕ) + 2) := by
  rw [Fin.sum_univ_eq_sum_range (fun j => f (j + 2))]
  refine sum_bij (fun j _ => j - 2) ?_ ?_ ?_ ?_
  · intro a ha
    have := mem_Icc.mp ha
    exact mem_range.mpr (by omega)
  · intro a ha b hb hab
    have := (mem_Icc.mp ha).1
    have := (mem_Icc.mp hb).1
    omega
  · intro b hb
    have := mem_range.mp hb
    exact ⟨b + 2, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro a ha
    rw [Nat.sub_add_cancel (mem_Icc.mp ha).1]

private theorem levelClockMatrix_mulVec {K : ℕ} (y : Fin K → ℝ) (k : Fin K)
    (l : ℕ → ℝ) (hy : ∀ j : Fin K, y j = l ((j : ℕ) + 2)) :
    (levelClockMatrix K *ᵥ y) k =
      ∑ j ∈ Icc ((k : ℕ) + 2) (K + 1), lineageCoeff (K + 1) ((k : ℕ) + 2) j * l j := by
  change (∑ j : Fin K, (if (k : ℕ) + 2 ≤ (j : ℕ) + 2 then _
      else 0) * y j) = _
  simp_rw [hy, ite_mul, zero_mul]
  rw [← sum_levels K (fun j => if (k : ℕ) + 2 ≤ j then
      lineageCoeff (K + 1) ((k : ℕ) + 2) j * l j else 0), ← sum_filter]
  congr 1
  ext j
  simp only [mem_filter, mem_Icc]
  omega

private theorem matrix_neutral_sfs {K : ℕ} {ν : ℝ → ℝ} (hν : IsSizeFunction ν)
    (hint : IntegrableOn (fun t => Real.exp (-cumIntensity ν t)) (Set.Ioi 0)) (i : Fin K) :
    ((levelRewardMatrix K * levelClockMatrix K) *ᵥ
      (fun j => clockLaplace ν (coalRate ((j : ℕ) + 2)))) i =
      ∫ x, markedKingmanSfs (K + 1) (K - (i : ℕ)) x
        ∂variableSizeMarkedLaw (K + 1) ν 2 := by
  have hi : (i : ℕ) < K := i.isLt
  rw [variableSizeMarkedLaw_sfs_mean_clockLaplace hν hint (by omega) (by omega),
    ← Matrix.mulVec_mulVec]
  norm_num only [NNReal.coe_ofNat, div_self (by norm_num : (2 : ℝ) ≠ 0), one_mul]
  change (∑ k : Fin K, ((k : ℕ) + 2 : ℕ) *
      (subtendProb (K + 1) ((k : ℕ) + 2) (K - (i : ℕ)) : ℝ) *
      (levelClockMatrix K *ᵥ _) k) = _
  rw [sum_levels]
  apply sum_congr rfl
  intro k _
  rw [levelClockMatrix_mulVec _ k (fun j => clockLaplace ν (coalRate j)) fun j => rfl]

private theorem rateGrid_strictMono : StrictMono fun k : ℕ => (coalRate (k + 2) : ℝ) := by
  apply strictMono_nat_of_lt_succ
  intro k
  rw [coalRate_cast_eq_choose, coalRate_cast_eq_choose]
  have h : (k + 1 + 2).choose 2 = (k + 2).choose 1 + (k + 2).choose 2 := by
    rw [show k + 1 + 2 = k + 2 + 1 by omega, Nat.choose_succ_succ]
  exact_mod_cast (show (k + 2).choose 2 < (k + 1 + 2).choose 2 by
    rw [h, Nat.choose_one_right]
    omega)

private theorem clockLaplace_one {r : ℝ} (hr : 0 < r) :
    clockLaplace (fun _ => 1) r = 1 / r := by
  calc
    _ = ∫ x in Set.Ioi (0 : ℝ), Real.exp (-r * x) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x hx
      dsimp only
      rw [cumIntensity_one x, neg_mul]
    _ = 1 / r := by
      rw [integral_exp_mul_Ioi (neg_neg_of_pos hr)]
      simp [one_div]

/-- Source: myers_fefferman_patterson2008, secs. 3–5. -/
theorem eventually_exists_neutral_sfs {K : ℕ} :
    ∀ᶠ s : Fin K → ℝ in 𝓝 (fun i => 2 / (K - (i : ℕ) : ℕ)),
      ∃ a : ℕ → ℝ, IsEpochSchedule K (gridChangePoint (fun e => (e : ℝ)) a) a ∧ a K = 1 ∧
        ∀ i : Fin K, (∫ x, markedKingmanSfs (K + 1) (K - (i : ℕ)) x
          ∂variableSizeMarkedLaw (K + 1) (piecewiseSize K (gridChangePoint (fun e => (e : ℝ)) a) a)
            2) = s i := by
  let r : Fin K → ℝ := fun k => coalRate ((k : ℕ) + 2)
  have hr (j : Fin K) : 0 < r j := by
    dsimp [r]
    exact_mod_cast coalRate_pos (show 2 ≤ (j : ℕ) + 2 by omega)
  have hrinj : Function.Injective r := rateGrid_strictMono.injective.comp Fin.val_injective
  let M := levelRewardMatrix K * levelClockMatrix K
  have hM : IsUnit M.det := by
    rw [show M = levelRewardMatrix K * levelClockMatrix K by rfl, Matrix.det_mul]
    exact (isUnit_det_levelRewardMatrix K).mul (isUnit_det_levelClockMatrix K)
  let center : Fin K → ℝ := fun i => 2 / (K - (i : ℕ) : ℕ)
  have hcenter : M *ᵥ (fun j => 1 / r j) = center := by
    ext i
    have hfun (j : Fin K) : 1 / r j = clockLaplace (fun _ => 1) (r j) :=
      (clockLaplace_one (hr j)).symm
    rw [show (fun j => 1 / r j) = fun j => clockLaplace (fun _ => 1) (r j) by
      funext j
      exact hfun j]
    have hint : IntegrableOn (fun t => Real.exp (-cumIntensity (fun _ => 1) t)) (Set.Ioi 0) := by
      apply (integrableOn_exp_neg_Ioi (c := 0)).congr_fun _ measurableSet_Ioi
      intro t _
      change Real.exp (-t) = Real.exp (-cumIntensity (fun _ => 1) t)
      rw [cumIntensity_one t]
    change _ = center i
    rw [matrix_neutral_sfs isSizeFunction_one hint,
      variableSizeMarkedLaw_one_sfs_mean (by have := i.isLt; omega)
        (by have := i.isLt; omega)]
    rfl
  let inv (s : Fin K → ℝ) := M⁻¹ *ᵥ s
  have hinv_center : inv center = (fun j => 1 / r j) := by
    rw [show inv center = M⁻¹ *ᵥ center by rfl, ← hcenter, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ hM, Matrix.one_mulVec]
  have hc : Continuous inv := by
    apply continuous_pi
    intro i
    change Continuous (fun s : Fin K → ℝ => ∑ j, M⁻¹ i j * s j)
    exact continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply j)
  change ∀ᶠ s : Fin K → ℝ in 𝓝 center, _
  have he := eventually_exists_neutral_clock_moments r hr hrinj
  rw [← hinv_center] at he
  filter_upwards [hc.continuousAt (x := center) he] with s hs
  obtain ⟨a, ha, haK, hclock⟩ := hs
  refine ⟨a, ha, haK, fun i => ?_⟩
  have hint : IntegrableOn (fun t => Real.exp (-cumIntensity
      (piecewiseSize K (gridChangePoint (fun e => (e : ℝ)) a) a) t)) (Set.Ioi 0) := by
    simpa only [one_mul] using
      (integral_exp_neg_cumIntensity_piecewiseSize ha (by norm_num : 0 < (1 : ℝ))).1
  rw [← matrix_neutral_sfs (isSizeFunction_piecewiseSize ha) hint, funext hclock]
  change (M *ᵥ inv s) i = _
  rw [show inv s = M⁻¹ *ᵥ s by rfl, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hM,
    Matrix.one_mulVec]

private noncomputable def expMean (a : ℝ) : ℝ := ∫ t in (0 : ℝ)..1, Real.exp (-a * t)

private theorem continuous_expMean : Continuous expMean := by
  have h : Continuous (Function.uncurry (fun a t : ℝ => Real.exp (-a * t))) := by
    change Continuous (fun p : ℝ × ℝ => Real.exp (-p.1 * p.2))
    fun_prop
  have hc := continuous_parametric_integral_of_continuous (μ := volume) h (s := Set.Icc (0 : ℝ) 1)
    (isCompact_Icc)
  simp_rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one] at hc
  exact hc

private theorem expMean_pos (a : ℝ) : 0 < expMean a := by
  unfold expMean
  apply intervalIntegral.integral_pos zero_lt_one (by fun_prop)
  · exact fun t _ => (Real.exp_pos (-a * t)).le
  · exact ⟨0, ⟨le_rfl, zero_le_one⟩, Real.exp_pos _⟩

private theorem expMean_zero : expMean 0 = 1 := by
  simp [expMean]

private theorem expMean_mul (a : ℝ) : a * expMean a = 1 - Real.exp (-a) := by
  by_cases ha : a = 0
  · simp [ha]
  unfold expMean
  rw [intervalIntegral.integral_comp_mul_left Real.exp (neg_ne_zero.mpr ha), integral_exp]
  simp only [mul_zero, Real.exp_zero, mul_one, smul_eq_mul]
  field_simp
  ring

private theorem genicPrfTilt_eq_expMean (a y : ℝ) :
    (if a = 0 then y else (1 - Real.exp (-a * y)) / (1 - Real.exp (-a))) =
      y * expMean (a * y) / expMean a := by
  by_cases ha : a = 0
  · simp [ha, expMean_zero]
  rw [ite_eq_right ha, neg_mul, ← expMean_mul (a * y), ← expMean_mul a]
  field_simp [(expMean_pos a).ne', ha]

/-- Source: sawyer_hartl1992, eq. (11)–(12). -/
theorem continuous_genicPrfBin (n i : ℕ) : Continuous (fun a => genicPrfBin a n i) := by
  simp_rw [genicPrfBin, genicPrfTilt_eq_expMean]
  apply Continuous.const_mul
  have h : Continuous (Function.uncurry (fun a x : ℝ =>
      x ^ (i - 1) * (1 - x) ^ (n - i - 1) * ((1 - x) * expMean (a * (1 - x)) / expMean a))) := by
    have h₁ : Continuous (fun p : ℝ × ℝ => p.1 * (1 - p.2)) := by fun_prop
    have h₂ := continuous_expMean.comp h₁
    have h₃ := continuous_expMean.comp (continuous_fst : Continuous (Prod.fst : ℝ × ℝ → ℝ))
    change Continuous (fun p : ℝ × ℝ => p.2 ^ (i - 1) * (1 - p.2) ^ (n - i - 1) *
      ((1 - p.2) * expMean (p.1 * (1 - p.2)) / expMean p.1))
    apply Continuous.mul (by fun_prop)
    exact ((continuous_const.sub continuous_snd).mul h₂).div h₃ (fun p => (expMean_pos p.1).ne')
  have hc := continuous_parametric_integral_of_continuous (μ := volume) h (s := Set.Icc (0 : ℝ) 1)
    isCompact_Icc
  simp_rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one] at hc
  exact hc

private theorem integral_bernstein_factor (p q : ℕ) :
    (∫ x in (0 : ℝ)..1, x ^ p * (1 - x) ^ q) =
      (p.factorial : ℝ) * (q.factorial : ℝ) / ((p + q + 1).factorial : ℝ) := by
  induction q generalizing p with
  | zero =>
    simp only [pow_zero, mul_one, integral_pow, one_pow, zero_pow (Nat.succ_ne_zero p),
      sub_zero, Nat.factorial_zero, Nat.cast_one, add_zero, Nat.factorial_succ, Nat.cast_mul,
      Nat.cast_add]
    have hp : (p.factorial : ℝ) ≠ 0 := by positivity
    field_simp
  | succ q ih =>
    have hd (x : ℝ) :
        HasDerivAt (fun y : ℝ => y ^ (p + 1) * (1 - y) ^ (q + 1))
          (((p + 1 : ℕ) : ℝ) * (x ^ p * (1 - x) ^ (q + 1)) -
            ((q + 1 : ℕ) : ℝ) * (x ^ (p + 1) * (1 - x) ^ q)) x := by
      have hx : HasDerivAt (fun y : ℝ => y ^ (p + 1)) (((p + 1 : ℕ) : ℝ) * x ^ p) x := by
        change HasDerivAt ((id : ℝ → ℝ) ^ (p + 1)) _ x
        simpa only [id, Nat.add_sub_cancel, mul_one] using (hasDerivAt_id x).pow (p + 1)
      have hy : HasDerivAt (fun y : ℝ => (1 - y) ^ (q + 1))
          (((q + 1 : ℕ) : ℝ) * (1 - x) ^ q * (-1)) x := by
        change HasDerivAt ((fun y : ℝ => 1 - y) ^ (q + 1)) _ x
        simpa only [id, Nat.add_sub_cancel, neg_one_mul, mul_one] using
          ((hasDerivAt_id x).const_sub 1).pow (q + 1)
      convert hx.mul hy using 1
      ring
    have h1 : Continuous (fun x : ℝ => ((p + 1 : ℕ) : ℝ) *
        (x ^ p * (1 - x) ^ (q + 1))) := by fun_prop
    have h2 : Continuous (fun x : ℝ => ((q + 1 : ℕ) : ℝ) *
        (x ^ (p + 1) * (1 - x) ^ q)) := by fun_prop
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
      ((h1.sub h2).intervalIntegrable 0 1)
    simp only [one_pow, sub_self, zero_pow (Nat.succ_ne_zero _), mul_zero, zero_mul, sub_zero] at h
    rw [intervalIntegral.integral_sub (h1.intervalIntegrable 0 1) (h2.intervalIntegrable 0 1),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, ih (p + 1)] at h
    rw [show p + q.succ + 1 = (p + 1) + q + 1 by omega]
    rw [Nat.factorial_succ p, Nat.cast_mul] at h
    have hfac : (q.succ.factorial : ℝ) = (q + 1 : ℕ) * q.factorial := by
      rw [Nat.factorial_succ, Nat.cast_mul]
    rw [hfac]
    have hp : (0 : ℝ) < ((p + 1 : ℕ) : ℝ) := by positivity
    apply (mul_left_cancel₀ hp.ne')
    linear_combination h

/-- Source: sawyer_hartl1992, eq. (12). -/
theorem genicPrfBin_zero {n i : ℕ} (hi : 1 ≤ i) (hin : i < n) :
    genicPrfBin 0 n i = 1 / (i : ℝ) := by
  have hcalc : (fun x : ℝ => x ^ (i - 1) * (1 - x) ^ (n - i - 1) * (1 - x)) =
      fun x => x ^ (i - 1) * (1 - x) ^ (n - i) := by
    funext x
    rw [mul_assoc, ← pow_succ, show n - i - 1 + 1 = n - i by omega]
  simp only [genicPrfBin, eq_self, ite_true]
  rw [hcalc, integral_bernstein_factor, show i - 1 + (n - i) + 1 = n by omega]
  have hfac := Nat.choose_mul_factorial_mul_factorial hin.le
  have hfi : i.factorial = i * (i - 1).factorial := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    simp [Nat.factorial_succ]
  rw [hfi] at hfac
  have hfacReal :
      (n.choose i : ℝ) * ((i : ℝ) * ((i - 1).factorial : ℝ)) *
        ((n - i).factorial : ℝ) = (n.factorial : ℝ) := by exact_mod_cast hfac
  have hinz : (i : ℝ) ≠ 0 := by positivity
  have hnf : (n.factorial : ℝ) ≠ 0 := by positivity
  field_simp
  linear_combination hfacReal

/-- Source: sawyer_hartl1992, eq. (11)–(12). -/
theorem eventually_genicPrf_has_neutral_sfs_match (K : ℕ) :
    ∀ᶠ b : ℝ in 𝓝 0,
      ∃ a : ℕ → ℝ, IsEpochSchedule K (gridChangePoint (fun e => (e : ℝ)) a) a ∧ a K = 1 ∧
        ∀ i : Fin K, (∫ x, markedKingmanSfs (K + 1) (K - (i : ℕ)) x
          ∂variableSizeMarkedLaw (K + 1) (piecewiseSize K (gridChangePoint (fun e => (e : ℝ)) a) a)
            2) = 2 * genicPrfBin b (K + 1) (K - (i : ℕ)) := by
  let s (b : ℝ) : Fin K → ℝ := fun i => 2 * genicPrfBin b (K + 1) (K - (i : ℕ))
  have hs : Continuous s := by
    apply continuous_pi
    intro i
    exact continuous_const.mul (continuous_genicPrfBin _ _)
  have hs0 : s 0 = (fun i : Fin K => (2 : ℝ) / (K - (i : ℕ) : ℕ)) := by
    ext i
    have hi := i.isLt
    rw [show s 0 i = 2 * genicPrfBin 0 (K + 1) (K - (i : ℕ)) by rfl,
      genicPrfBin_zero (by omega) (by omega), mul_one_div]
  have hen := eventually_exists_neutral_sfs (K := K)
  rw [← hs0] at hen
  exact hs.continuousAt (x := 0) hen

/-- Source: sawyer_hartl1992, eq. (11)–(12). -/
theorem eventually_genicPrf_finite_mixture_has_neutral_sfs_match
    (K : ℕ) {ι : Type*} [Fintype ι] (w : ι → ℝ) (hw : ∑ j, w j = 1) :
    ∀ᶠ b : ι → ℝ in 𝓝 0,
      ∃ a : ℕ → ℝ, IsEpochSchedule K (gridChangePoint (fun e => (e : ℝ)) a) a ∧ a K = 1 ∧
        ∀ i : Fin K, (∫ x, markedKingmanSfs (K + 1) (K - (i : ℕ)) x
          ∂variableSizeMarkedLaw (K + 1) (piecewiseSize K (gridChangePoint (fun e => (e : ℝ)) a) a)
            2) = ∑ j, w j * (2 * genicPrfBin (b j) (K + 1) (K - (i : ℕ))) := by
  let s (b : ι → ℝ) : Fin K → ℝ :=
    fun i => ∑ j, w j * (2 * genicPrfBin (b j) (K + 1) (K - (i : ℕ)))
  have hs : Continuous s := by
    apply continuous_pi
    intro i
    apply continuous_finsetSum
    intro j _
    exact continuous_const.mul
      (continuous_const.mul ((continuous_genicPrfBin _ _).comp (continuous_apply j)))
  have hs0 : s 0 = (fun i : Fin K => (2 : ℝ) / (K - (i : ℕ) : ℕ)) := by
    ext i
    have hi := i.isLt
    change (∑ j, w j * (2 * genicPrfBin 0 (K + 1) (K - (i : ℕ)))) = _
    rw [← sum_mul, hw, one_mul, genicPrfBin_zero (by omega) (by omega), mul_one_div]
  have hen := eventually_exists_neutral_sfs (K := K)
  rw [← hs0] at hen
  exact hs.continuousAt (x := 0) hen

/-- Source: wakeley2009, sec. 3.2. -/
noncomputable def kingmanClockToSfsMatrix (m : ℕ) (θ : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  (θ / 2) • (levelRewardMatrix m * levelClockMatrix m)

/-- Source: wakeley2009, sec. 3.2. -/
theorem isUnit_det_kingmanClockToSfsMatrix (m : ℕ) {θ : ℝ} (hθ : θ ≠ 0) :
    IsUnit (kingmanClockToSfsMatrix m θ).det := by
  rw [kingmanClockToSfsMatrix, Matrix.det_smul, Matrix.det_mul]
  exact ((isUnit_iff_ne_zero.mpr (div_ne_zero hθ (by norm_num))).pow _).mul
    ((isUnit_det_levelRewardMatrix m).mul (isUnit_det_levelClockMatrix m))

/-- Source: wakeley2009, sec. 3.2. -/
noncomputable def kingmanClockToSfsEquiv (m : ℕ) (θ : ℝ) (hθ : θ ≠ 0) :
    (Fin m → ℝ) ≃ₗ[ℝ] (Fin m → ℝ) :=
  { (kingmanClockToSfsMatrix m θ).mulVecLin with
    invFun := fun y => (kingmanClockToSfsMatrix m θ)⁻¹ *ᵥ y
    left_inv := fun x => by
      change (kingmanClockToSfsMatrix m θ)⁻¹ *ᵥ (kingmanClockToSfsMatrix m θ *ᵥ x) = x
      rw [Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul _ (isUnit_det_kingmanClockToSfsMatrix m hθ), Matrix.one_mulVec]
    right_inv := fun y => by
      change kingmanClockToSfsMatrix m θ *ᵥ ((kingmanClockToSfsMatrix m θ)⁻¹ *ᵥ y) = y
      rw [Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv _ (isUnit_det_kingmanClockToSfsMatrix m hθ), Matrix.one_mulVec] }

/-- Source: wakeley2009, sec. 3.2. -/
theorem kingmanClockToSfsEquiv_apply (m : ℕ) (θ : ℝ) (hθ : θ ≠ 0) (l : Fin m → ℝ) :
    kingmanClockToSfsEquiv m θ hθ l = kingmanClockToSfsMatrix m θ *ᵥ l := rfl

/-- Source: wakeley2009, sec. 3.2. -/
theorem kingmanClockToSfsEquiv_symm_apply (m : ℕ) (θ : ℝ) (hθ : θ ≠ 0) (s : Fin m → ℝ) :
    (kingmanClockToSfsEquiv m θ hθ).symm s = (kingmanClockToSfsMatrix m θ)⁻¹ *ᵥ s := rfl

/-- Source: wakeley2009, sec. 3.2. -/
noncomputable def kingmanMeanSfs (m : ℕ) (ν : ℝ → ℝ) (θ : ℝ≥0) : Fin m → ℝ :=
  fun i => ∫ x, markedKingmanSfs (m + 1) (m - (i : ℕ)) x ∂variableSizeMarkedLaw (m + 1) ν θ

/-- Source: wakeley2009, sec. 3.2. -/
noncomputable def kingmanClockMoments (m : ℕ) (ν : ℝ → ℝ) : Fin m → ℝ :=
  fun j => clockLaplace ν (coalRate ((j : ℕ) + 2))

/-- Source: wakeley2009, sec. 3.2. -/
theorem kingmanClockToSfsMatrix_mulVec_eq_mean {ν : ℝ → ℝ} (hν : IsSizeFunction ν)
    (hI : IntegrableOn (fun t => Real.exp (-cumIntensity ν t)) (Set.Ioi 0))
    (m : ℕ) (θ : ℝ≥0) :
    kingmanClockToSfsMatrix m θ *ᵥ kingmanClockMoments m ν = kingmanMeanSfs m ν θ := by
  rw [kingmanClockToSfsMatrix, Matrix.smul_mulVec]
  funext i
  have hi := i.isLt
  simp only [Pi.smul_apply, smul_eq_mul]
  change (θ : ℝ) / 2 * ((levelRewardMatrix m * levelClockMatrix m) *ᵥ
    (fun j => clockLaplace ν (coalRate ((j : ℕ) + 2)))) i = _
  rw [matrix_neutral_sfs hν hI]
  unfold kingmanMeanSfs
  rw [variableSizeMarkedLaw_sfs_mean_clockLaplace hν hI (by omega) (by omega) 2,
    variableSizeMarkedLaw_sfs_mean_clockLaplace hν hI (by omega) (by omega) θ]
  norm_num

/-- Source: wakeley2009, sec. 3.2. -/
theorem kingmanClockToSfsEquiv_symm_mean {ν : ℝ → ℝ} (hν : IsSizeFunction ν)
    (hI : IntegrableOn (fun t => Real.exp (-cumIntensity ν t)) (Set.Ioi 0))
    (m : ℕ) (θ : ℝ≥0) (hθ : (θ : ℝ) ≠ 0) :
    (kingmanClockToSfsEquiv m θ hθ).symm (kingmanMeanSfs m ν θ) = kingmanClockMoments m ν := by
  rw [← kingmanClockToSfsMatrix_mulVec_eq_mean hν hI,
    ← kingmanClockToSfsEquiv_apply m θ hθ, LinearEquiv.symm_apply_apply]

end Rhone.Statistics.Identifiability
