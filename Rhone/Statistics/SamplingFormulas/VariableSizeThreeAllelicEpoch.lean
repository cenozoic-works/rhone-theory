/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Statistics.SamplingFormulas.VariableSizeThreeAllelicIdentity
public import Rhone.Statistics.TreeLengthLaplace
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # Exact three-tip agreement across an epoch change -/

@[expose] public section
namespace Rhone.Statistics.VariableSizeThreeAllelicIdentity

open MeasureTheory ProbabilityTheory Coalescent Set
open VariableSizeWatterson
open scoped ENNReal NNReal

private noncomputable def size (τ u v : ℝ) := VariableSizePairAllelicIdentity.twoEpochSize τ u v

private noncomputable def scaledClock (U V L t : ℝ) : ℝ :=
  U * min t L + V * max 0 (t - L)

private theorem scaledClock_early {U V L t : ℝ} (ht : t ≤ L) :
    scaledClock U V L t = U * t := by
  simp [scaledClock, min_eq_left ht, max_eq_left (sub_nonpos.mpr ht)]

private theorem scaledClock_late {U V L t : ℝ} (ht : L ≤ t) :
    scaledClock U V L t = U * L + V * (t-L) := by
  simp [scaledClock, min_eq_right ht, max_eq_right (sub_nonneg.mpr ht)]

private theorem inverseClock {τ u v s : ℝ} (hτ : 0 < τ) (hu : 0 < u) (hv : 0 < v)
    (hs : 0 ≤ s) :
    cumIntensityInv (size τ u v) s = scaledClock u v (τ/u) s := by
  let h := two_epoch_schedule hτ hu hv
  let x := scaledClock u v (τ/u) s
  have hx : 0 ≤ x := by dsimp [x,scaledClock]; positivity
  have hIx : cumIntensity (size τ u v) x = s := by
    by_cases hpre : s ≤ τ / u
    · have hpre' : x ≤ τ := by
        dsimp [x]
        rw [scaledClock_early hpre, mul_comm]
        exact (le_div_iff₀ hu).mp hpre
      have hmem : x ∈ Icc (changeTimes τ 0) (changeTimes τ (0+1)) := by
        simpa [changeTimes] using (show x ∈ Icc 0 τ from ⟨hx,hpre'⟩)
      rw [size, VariableSizePairAllelicIdentity.twoEpochSize,
        cumIntensity_piecewiseSize_of_mem_Icc h (by decide : 0 < 1) hmem]
      dsimp [x]
      rw [scaledClock_early hpre]
      simp [epochIntensity, changeTimes, epochSizes, hu.ne']
    · have hlate := le_of_not_ge hpre
      have hxt : x = τ + v * (s - τ/u) := by
        dsimp [x]
        rw [scaledClock_late hlate]
        congr 1
        field_simp
      have hxt' : changeTimes τ 1 ≤ x := by
        rw [hxt]
        simpa [changeTimes] using (le_add_of_nonneg_right
          (mul_nonneg hv.le (sub_nonneg.mpr hlate)) :
          τ ≤ τ + v * (s - τ / u))
      rw [size, VariableSizePairAllelicIdentity.twoEpochSize, cumIntensity_piecewiseSize_of_le h hxt']
      rw [hxt]
      simp [epochIntensity, changeTimes, epochSizes, hv.ne']
  calc
    cumIntensityInv (size τ u v) s = cumIntensityInv (size τ u v)
        (cumIntensity (size τ u v) x) := congrArg _ hIx.symm
    _ = x := (isSizeFunction_piecewiseSize h).cumIntensityInv_cumIntensity hx

private theorem expTail {r : ℝ} (hr : 0 < r) (q : ℝ) :
    (∫ x in Ioi q, Real.exp (-(r*x))) = Real.exp (-(r*q)) / r := by
  simp_rw [← neg_mul]
  rw [integral_exp_mul_Ioi (neg_neg_of_pos hr)]
  ring

private theorem expIntOn {r : ℝ} (hr : 0 < r) (q : ℝ) :
    IntegrableOn (fun x => Real.exp (-(r*x))) (Ioi q) := by
  simpa only [neg_mul] using integrableOn_exp_mul_Ioi (neg_neg_of_pos hr) q

private theorem expPrefix {r q : ℝ} (hr : 0 < r) (hq : 0 ≤ q) :
    (∫ x in Ioc 0 q, Real.exp (-(r*x))) = (1 - Real.exp (-(r*q))) / r := by
  have hu := setIntegral_union (Ioc_disjoint_Ioi (a := 0) (b := q) (c := q) le_rfl)
    measurableSet_Ioi ((expIntOn hr 0).mono_set (by intro x hx; exact hx.1)) (expIntOn hr q)
  rw [Ioc_union_Ioi_eq_Ioi hq, expTail hr, expTail hr] at hu
  rw [eq_sub_of_add_eq hu.symm]
  simp
  ring

private theorem integrateThreePieces {q b d j a c e : ℝ} (hq : 0 ≤ q)
    (hb : 0 < b) (hd : 0 < d) (hj : 0 < j) (f : ℝ → ℝ)
    (hpre : EqOn f (fun x => a * Real.exp (-(b*x)) + c * Real.exp (-(d*x))) (Ioc 0 q))
    (htail : EqOn f (fun x => e * Real.exp (-(j*x))) (Ioi q)) :
    (∫ x in Ioi 0, f x) =
      a * ((1 - Real.exp (-(b*q)))/b) + c * ((1 - Real.exp (-(d*q)))/d) +
        e * (Real.exp (-(j*q))/j) := by
  have H (r : ℝ) (hr : 0 < r) :
      IntegrableOn (fun x => Real.exp (-(r*x))) (Ioc 0 q) :=
    (expIntOn hr 0).mono_set fun _ hx => hx.1
  have hi1 := (H b hb).const_mul a
  have hi2 := (H d hd).const_mul c
  have hi3 := (expIntOn hj q).const_mul e
  have hip : IntegrableOn (fun x => a * Real.exp (-(b*x)) + c * Real.exp (-(d*x)))
      (Ioc 0 q) := hi1.add hi2
  have hit : IntegrableOn (fun x => e * Real.exp (-(j*x))) (Ioi q) := hi3
  rw [← Ioc_union_Ioi_eq_Ioi hq, setIntegral_union (Ioc_disjoint_Ioi le_rfl)
    measurableSet_Ioi (hip.congr_fun hpre.symm measurableSet_Ioc)
    (hit.congr_fun htail.symm measurableSet_Ioi),
    setIntegral_congr_fun measurableSet_Ioc hpre, setIntegral_congr_fun measurableSet_Ioi htail,
    integral_add hi1 hi2, integral_const_mul, integral_const_mul, integral_const_mul,
    expPrefix hb hq, expPrefix hd hq, expTail hj]

private theorem inner_early {U V L s : ℝ} (hU : 0 ≤ U) (hV : 0 ≤ V) (hs : s ≤ L) :
    (∫ y, Real.exp (-(scaledClock U V L s + 2 * scaledClock U V L (s+y))) ∂expMeasure 1) =
      Real.exp (-(3*U*s)) * ((1 - Real.exp (-((1+2*U)*(L-s))))/(1+2*U) +
        Real.exp (-((1+2*U)*(L-s)))/(1+2*V)) := by
  rw [integral_expMeasure_one]
  have hu : 0 < 1 + 2 * U := by positivity
  have hv : 0 < 1 + 2 * V := by positivity
  have hr := integrateThreePieces (q := L-s) (b := 1+2*U) (d := 1+2*U) (j := 1+2*V)
    (a := Real.exp (-(3*U*s))) (c := 0)
    (e := Real.exp (-(U*s + 2*U*L + 2*V*(s-L))))
    (sub_nonneg.mpr hs) hu hu hv
    (fun y => Real.exp (-y) *
      Real.exp (-(scaledClock U V L s + 2 * scaledClock U V L (s+y))))
  rw [hr]
  · simp only [zero_mul, add_zero]
    rw [mul_add]
    congr 1
    rw [← mul_div_assoc, ← mul_div_assoc, ← Real.exp_add, ← Real.exp_add]
    congr 2
    ring
  · intro y hy
    dsimp only
    have hy' : s + y ≤ L := by linarith [hy.2]
    rw [scaledClock_early hs, scaledClock_early hy', zero_mul, add_zero,
      ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  · intro y hy
    dsimp only
    have hy' : L ≤ s + y := by linarith [show L - s < y from hy]
    rw [scaledClock_early hs, scaledClock_late hy', ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring

private theorem inner_late {U V L s : ℝ} (hV : 0 ≤ V) (hs : L ≤ s) :
    (∫ y, Real.exp (-(scaledClock U V L s + 2 * scaledClock U V L (s+y))) ∂expMeasure 1) =
      Real.exp (-(3*(U*L+V*(s-L))))/(1+2*V) := by
  rw [integral_expMeasure_one]
  have he : EqOn (fun y => Real.exp (-y) *
      Real.exp (-(scaledClock U V L s + 2 * scaledClock U V L (s+y))))
      (fun y => Real.exp (-(3*(U*L+V*(s-L)))) * Real.exp (-((1+2*V)*y))) (Ioi 0) := by
    intro y hy
    dsimp only
    have hy' : L ≤ s + y := by linarith [show 0 < y from hy]
    rw [scaledClock_late hs, scaledClock_late hy', ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi he, integral_const_mul, expTail (by positivity)]
  simp [div_eq_mul_inv]

noncomputable def twoEpochAllSameValue (U V L : ℝ) : ℝ :=
  let B := 1 + 2 * U
  let D := 1 + 2 * V
  let A := 1 + U
  let C := 1 + V
  let r := A - B / 3
  1 / B * ((1 - Real.exp (-(A * (3*L)))) / A) +
    ((1/D - 1/B) * Real.exp (-(B*L))) * ((1 - Real.exp (-(r*(3*L)))) / r) +
    Real.exp (-(3*(U-V)*L)) * (Real.exp (-(C*(3*L))) / C) / D

private theorem integrate_epoch {U V L : ℝ} (hU : 0 ≤ U) (hV : 0 ≤ V) (hL : 0 ≤ L) :
    (∫ x, ∫ y, Real.exp (-(scaledClock U V L (x/3) +
      2 * scaledClock U V L (x/3+y))) ∂expMeasure 1 ∂expMeasure 1) = twoEpochAllSameValue U V L := by
  rw [integral_expMeasure_one]
  let B := 1 + 2 * U
  let D := 1 + 2 * V
  let A := 1 + U
  let C := 1 + V
  let r := A - B / 3
  have hd : 0 < r := by dsimp [r,A,B]; linarith
  have hr := integrateThreePieces (q := 3*L) (b := A) (d := r) (j := C)
    (a := 1/B) (c := (1/D-1/B)*Real.exp (-(B*L))) (e := Real.exp (-(3*(U-V)*L))/D)
    (by positivity) (by dsimp [A]; positivity) hd (by dsimp [C]; positivity)
    (fun x => Real.exp (-x) * ∫ y, Real.exp (-(scaledClock U V L (x/3) +
      2 * scaledClock U V L (x/3+y))) ∂expMeasure 1)
  rw [hr]
  · dsimp [twoEpochAllSameValue, A,B,C,D,r]
    simp only [div_eq_mul_inv]
    ring
  · intro x hx
    dsimp only
    have hxs : x / 3 ≤ L := by linarith [hx.2]
    rw [inner_early hU hV hxs]
    have hfirst : Real.exp (-x) * Real.exp (-(3*U*(x/3))) = Real.exp (-(A*x)) := by
      rw [← Real.exp_add]
      congr 1
      dsimp [A]
      ring
    have hcross : Real.exp (-(A*x)) * Real.exp (-(B*(L-x/3))) =
        Real.exp (-(B*L)) * Real.exp (-(r*x)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      dsimp [r]
      ring
    rw [← mul_assoc, hfirst]
    change Real.exp (-(A*x)) * ((1-Real.exp (-(B*(L-x/3))))/B +
      Real.exp (-(B*(L-x/3)))/D) = _
    calc
      _ = 1/B * Real.exp (-(A*x)) + (1/D-1/B) *
          (Real.exp (-(A*x)) * Real.exp (-(B*(L-x/3)))) := by ring
      _ = _ := by rw [hcross, mul_assoc]
  · intro x hx
    dsimp only
    have hxs : L ≤ x / 3 := by linarith [show 3 * L < x from hx]
    rw [inner_late hV hxs]
    have he : Real.exp (-x) * Real.exp (-(3*(U*L+V*(x/3-L)))) =
        Real.exp (-(3*(U-V)*L)) * Real.exp (-(C*x)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      dsimp [C]
      ring
    rw [← mul_div_assoc, he]
    ring

theorem twoEpoch_allSame {τ u v : ℝ} (hτ : 0 < τ) (hu : 0 < u) (hv : 0 < v) (θ : ℝ≥0) :
    (variableSizeMarkedLaw 3 (VariableSizePairAllelicIdentity.twoEpochSize τ u v) θ
      {x | allelicPartition 3 x = Nat.Partition.indiscrete 3}).toReal =
        twoEpochAllSameValue ((θ : ℝ)/2*u) ((θ : ℝ)/2*v) (τ/u) := by
  let ν := size τ u v
  let hν : IsSizeFunction ν := isSizeFunction_piecewiseSize (two_epoch_schedule hτ hu hv)
  let f (z : ℝ × ℝ) := Real.exp (-((θ : ℝ) / 2 *
    (cumIntensityInv ν (z.1 / 3) + 2 * cumIntensityInv ν (z.1 / 3 + z.2))))
  have hf : Measurable f :=
    Real.continuous_exp.measurable.comp
      ((measurable_const.mul ((hν.measurable_cumIntensityInv.comp (by fun_prop)).add
        (measurable_const.mul (hν.measurable_cumIntensityInv.comp (by fun_prop))))).neg)
  have hi : Integrable f ((expMeasure 1).prod (expMeasure 1)) := by
    refine (integrable_const (1 : ℝ)).mono' hf.aestronglyMeasurable (ae_of_all _ fun z => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by
      have h1 := cumIntensityInv_nonneg ν (z.1 / 3)
      have h2 := cumIntensityInv_nonneg ν (z.1 / 3 + z.2)
      positivity))
  change (variableSizeMarkedLaw 3 ν θ
    {x | allelicPartition 3 x = Nat.Partition.indiscrete 3}).toReal = _
  rw [allSame_eq_independent_clocks hν, ← ofReal_integral_eq_lintegral_ofReal hi
    (ae_of_all _ fun _ => (Real.exp_pos _).le), ENNReal.toReal_ofReal (integral_nonneg
    fun _ => (Real.exp_pos _).le), integral_prod f hi]
  rw [← integrate_epoch (U := (θ : ℝ)/2*u) (V := (θ : ℝ)/2*v) (L := τ/u)
    (by positivity) (by positivity) (by positivity)]
  have hpos : ∀ᵐ e ∂expMeasure 1, 0 ≤ e := by
    have h := measure_eq_zero_iff_ae_notMem.mp expMeasure_one_Iio_zero
    filter_upwards [h] with e he
    exact le_of_not_gt he
  apply integral_congr_ae
  filter_upwards [hpos] with x hx
  apply integral_congr_ae
  filter_upwards [hpos] with y hy
  dsimp [f,ν]
  rw [inverseClock hτ hu hv (by positivity), inverseClock hτ hu hv (by positivity)]
  congr 1
  unfold scaledClock
  ring

private theorem exp_log_two_nat (k : ℕ) :
    Real.exp (Real.log 2 * (k : ℝ)) = (2 : ℝ) ^ k := by
  rw [mul_comm, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]

theorem three_recent_rate_two :
    (variableSizeMarkedLaw 3 (VariableSizePairAllelicIdentity.twoEpochSize
      (2 * Real.log 2) (1 / 2) 1) 1
      {x | allelicPartition 3 x = Nat.Partition.indiscrete 3}).toReal =
        781313 / 1474560 := by
  rw [twoEpoch_allSame (by positivity) (by norm_num) (by norm_num)]
  norm_num [twoEpochAllSameValue]
  ring_nf
  have h15 : Real.exp (Real.log 2 * 15) = 32768 := by
    convert exp_log_two_nat 15 using 1
    norm_num
  have h6 : Real.exp (Real.log 2 * 6) = 64 := by
    convert exp_log_two_nat 6 using 1
    norm_num
  have h9 : Real.exp (Real.log 2 * 9) = 512 := by
    convert exp_log_two_nat 9 using 1
    norm_num
  have h3 : Real.exp (Real.log 2 * 3) = 8 := by
    convert exp_log_two_nat 3 using 1
    norm_num
  have h18 : Real.exp (Real.log 2 * 18) = 262144 := by
    convert exp_log_two_nat 18 using 1
    norm_num
  norm_num [Real.exp_neg, h15, h6, h9, h3, h18]

theorem three_recent_rate_half :
    (variableSizeMarkedLaw 3 (VariableSizePairAllelicIdentity.twoEpochSize
      (2 * Real.log 2) 2 1) 2
      {x | allelicPartition 3 x = Nat.Partition.indiscrete 3}).toReal = 67 / 960 := by
  rw [twoEpoch_allSame (by positivity) (by norm_num) (by norm_num)]
  norm_num [twoEpochAllSameValue]
  ring_nf
  have h9 : Real.exp (Real.log 2 * 9) = 512 := by
    convert exp_log_two_nat 9 using 1
    norm_num
  have h5 : Real.exp (Real.log 2 * 5) = 32 := by
    convert exp_log_two_nat 5 using 1
    norm_num
  have h4 : Real.exp (Real.log 2 * 4) = 16 := by
    convert exp_log_two_nat 4 using 1
    norm_num
  have h3 : Real.exp (Real.log 2 * 3) = 8 := by
    convert exp_log_two_nat 3 using 1
    norm_num
  have h6 : Real.exp (Real.log 2 * 6) = 64 := by
    convert exp_log_two_nat 6 using 1
    norm_num
  norm_num [Real.exp_neg, h9, h5, h4, h3, h6]

theorem recent_rate_two_no_common_ewens :
    ¬ ∃ θ : ℝ, 0 ≤ θ ∧
      (VariableSizePairAllelicIdentity.identityMass (VariableSizePairAllelicIdentity.twoEpochSize
        (2 * Real.log 2) (1 / 2) 1) 1).toReal = 1 / (1 + θ) ∧
      (variableSizeMarkedLaw 3 (VariableSizePairAllelicIdentity.twoEpochSize
        (2 * Real.log 2) (1 / 2) 1) 1
        {x | allelicPartition 3 x = Nat.Partition.indiscrete 3}).toReal =
          1 / (1 + θ) * (2 / (2 + θ)) := by
  rw [VariableSizePairAllelicIdentity.recent_rate_two, three_recent_rate_two]
  rintro ⟨θ,hθ,h₂,h₃⟩
  rw [ewens_three_from_pair θ hθ, ← h₂] at h₃
  norm_num at h₃

theorem recent_rate_half_no_common_ewens :
    ¬ ∃ θ : ℝ, 0 ≤ θ ∧
      (VariableSizePairAllelicIdentity.identityMass (VariableSizePairAllelicIdentity.twoEpochSize
        (2 * Real.log 2) 2 1) 2).toReal = 1 / (1 + θ) ∧
      (variableSizeMarkedLaw 3 (VariableSizePairAllelicIdentity.twoEpochSize
        (2 * Real.log 2) 2 1) 2
        {x | allelicPartition 3 x = Nat.Partition.indiscrete 3}).toReal =
          1 / (1 + θ) * (2 / (2 + θ)) := by
  rw [VariableSizePairAllelicIdentity.recent_rate_half, three_recent_rate_half]
  rintro ⟨θ,hθ,h₂,h₃⟩
  rw [ewens_three_from_pair θ hθ, ← h₂] at h₃
  norm_num at h₃

end Rhone.Statistics.VariableSizeThreeAllelicIdentity
