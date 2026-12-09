/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Statistics.WeirCockerhamHaploid
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-! # Weir cockerham diploid -/

@[expose] public section
noncomputable section
namespace Rhone.Statistics.WeirCockerhamDiploid
open Finset

structure Table (r : ℕ) where
  n : Fin r → ℕ
  homozygotes : Fin r → ℕ
  heterozygotes : Fin r → ℕ
  valid : ∀ i, homozygotes i + heterozygotes i ≤ n i

def sampleTotal {r : ℕ} (n : Fin r → ℕ) : ℝ := Rhone.Statistics.WeirCockerham.totalN n

def meanSize {r : ℕ} (n : Fin r → ℕ) : ℝ := sampleTotal n / r

def correctedSize {r : ℕ} (n : Fin r → ℕ) : ℝ :=
  Rhone.Statistics.WeirCockerham.ncBar n

def alleleFreq {r : ℕ} (d : Table r) (i : Fin r) : ℝ :=
  ((d.homozygotes i : ℝ) + (d.heterozygotes i : ℝ)/2) / d.n i

def pooledFreq {r : ℕ} (d : Table r) : ℝ :=
  (∑ i, (d.n i : ℝ) * alleleFreq d i) / sampleTotal d.n

def weightedVariance {r : ℕ} (d : Table r) : ℝ :=
  (∑ i, (d.n i : ℝ) * (alleleFreq d i - pooledFreq d)^2) /
    (((r : ℝ)-1) * meanSize d.n)

def pooledHeterozygosity {r : ℕ} (d : Table r) : ℝ :=
  (∑ i, (d.heterozygotes i : ℝ)) / sampleTotal d.n

def withinTerm (r p s₂ : ℝ) : ℝ := p*(1-p) - (r-1)/r*s₂

/-- Source: Cockerham (1984), eq. (2). -/
def wcA (nbar nc s₂ u h : ℝ) : ℝ :=
  nbar/nc * (s₂ - (u - h/4)/(nbar-1))

/-- Source: Cockerham (1984), eq. (3). -/
def wcB (nbar u h : ℝ) : ℝ :=
  nbar/(nbar-1)*(u - (2*nbar-1)*h/(4*nbar))

/-- Source: Cockerham (1984), eq. (4). -/
def wcC (h : ℝ) : ℝ := h/2

def components {r : ℕ} (d : Table r) : Option (ℝ × ℝ × ℝ) :=
  let nbar := meanSize d.n
  let nc := correctedSize d.n
  if (∀ i, 0 < d.n i) ∧ 1 < r ∧ 1 < nbar ∧ 0 < nc then
    let s₂ := weightedVariance d
    let u := withinTerm r (pooledFreq d) s₂
    let h := pooledHeterozygosity d
    some (wcA nbar nc s₂ u h, wcB nbar u h, wcC h)
  else none

def theta (a b c : ℝ) : Option ℝ :=
  if a+b+c = 0 then none else some (a/(a+b+c))

theorem theta_none_iff (a b c : ℝ) : theta a b c = none ↔ a+b+c = 0 := by
  by_cases h : a+b+c=0 <;> simp [theta, h]

def expectation {Ω : Type*} [Fintype Ω] (w f : Ω → ℝ) : ℝ := ∑ x, w x * f x

private theorem expect_affine {Ω : Type*} [Fintype Ω] (w f g h : Ω → ℝ)
    (x y z : ℝ) :
    expectation w (fun t => x*f t+y*g t+z*h t) =
      x*expectation w f+y*expectation w g+z*expectation w h := by
  unfold expectation
  simp_rw [mul_add, sum_add_distrib, mul_sum]
  congr 1
  · congr 1 <;> apply sum_congr rfl <;> intro i hi <;> ring
  · apply sum_congr rfl
    intro i hi
    ring

theorem components_unbiased_of_moments {Ω : Type*} [Fintype Ω]
    (w s₂ u h : Ω → ℝ) (nbar nc a b c : ℝ)
    (hn : 1 < nbar) (hc : 0 < nc)
    (hS : expectation w s₂ = nc/nbar*a + (b+c/2)/nbar)
    (hU : expectation w u = b+c-(b+c/2)/nbar)
    (hH : expectation w h = 2*c) :
    expectation w (fun t => wcA nbar nc (s₂ t) (u t) (h t)) = a ∧
    expectation w (fun t => wcB nbar (u t) (h t)) = b ∧
    expectation w (fun t => wcC (h t)) = c := by
  have hn0 : nbar ≠ 0 := by linarith
  have hn1 : nbar-1 ≠ 0 := by linarith
  constructor
  · have f (t : Ω) : wcA nbar nc (s₂ t) (u t) (h t) =
        (nbar/nc)*s₂ t + (-(nbar/nc)/(nbar-1))*u t +
        ((nbar/nc)/(nbar-1)/4)*h t := by
      unfold wcA
      ring
    simp_rw [f]
    rw [expect_affine, hS, hU, hH]
    field_simp [hn0, hn1, hc.ne']
    ring
  constructor
  · have f (t : Ω) : wcB nbar (u t) (h t) =
        (nbar/(nbar-1))*u t + (-(nbar/(nbar-1))*(2*nbar-1)/(4*nbar))*h t +
        0*s₂ t := by
      unfold wcB
      ring
    simp_rw [f]
    rw [expect_affine, hU, hH]
    field_simp [hn0, hn1]
    ring
  · have f (t : Ω) : wcC (h t) = 0*s₂ t + 0*u t+(1/2)*h t := by
      unfold wcC
      ring
    simp_rw [f]
    rw [expect_affine, hH]
    ring

private theorem expect_weighted {Ω ι : Type*} [Fintype Ω] [Fintype ι]
    (w : Ω → ℝ) (weights : ι → ℝ) (X : ι → Ω → ℝ) :
    expectation w (fun t => ∑ i, weights i * X i t) =
      ∑ i, weights i * expectation w (X i) := by
  unfold expectation
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro t _
  ring

def weightedRawSecond {r : ℕ} (d : Table r) : ℝ :=
  (∑ i, (d.n i : ℝ) * (alleleFreq d i)^2) / sampleTotal d.n

theorem weightedVariance_eq_raw {r : ℕ} (d : Table r)
    (hr : 1 < r) (hT : sampleTotal d.n ≠ 0) :
    weightedVariance d =
      (r : ℝ)/((r : ℝ)-1) * (weightedRawSecond d - (pooledFreq d)^2) := by
  have hrReal : (1 : ℝ) < r := by exact_mod_cast hr
  have hr0 : (r : ℝ) ≠ 0 := by linarith
  have hr1 : (r : ℝ)-1 ≠ 0 := by linarith
  have hp : ∑ i, (d.n i : ℝ) * alleleFreq d i =
      sampleTotal d.n * pooledFreq d := by
    unfold pooledFreq
    field_simp [hT]
  have he : ∑ i, (d.n i : ℝ) * (alleleFreq d i - pooledFreq d)^2 =
      (∑ i, (d.n i : ℝ) * (alleleFreq d i)^2) -
      sampleTotal d.n * (pooledFreq d)^2 := by
    calc
      _ = ∑ i, ((d.n i : ℝ) * (alleleFreq d i)^2 -
        2*pooledFreq d * ((d.n i : ℝ) * alleleFreq d i) +
        (d.n i : ℝ) * (pooledFreq d)^2) := by
          apply sum_congr rfl
          intro i _
          ring
      _ = _ := by
        rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, hp]
        change _ - _ + sampleTotal d.n * (pooledFreq d)^2 = _
        ring
  unfold weightedVariance weightedRawSecond meanSize
  rw [he]
  field_simp [hr0, hr1, hT]

structure DiploidFrequencyMoments {Ω : Type*} [Fintype Ω] {r : ℕ}
    (w : Ω → ℝ) (n : Fin r → ℕ) (d : Ω → Table r) (p a b c : ℝ) : Prop where
  fixedSizes : ∀ t, (d t).n = n
  mean : ∀ i, expectation w (fun t => alleleFreq (d t) i) = p
  square : ∀ i, expectation w (fun t => (alleleFreq (d t) i)^2) =
    p^2 + a + (b+c/2)/(n i : ℝ)
  cross : ∀ i j, i ≠ j →
    expectation w (fun t => alleleFreq (d t) i * alleleFreq (d t) j) = p^2
  heterozygotes : ∀ i, expectation w (fun t => (d t).heterozygotes i) = (n i : ℝ)*2*c

private theorem expect_div {Ω : Type*} [Fintype Ω] (w f : Ω → ℝ) (z : ℝ) :
    expectation w (fun t => f t / z) = expectation w f / z := by
  simp [expectation, mul_div_assoc, sum_div]

theorem pooledHeterozygosity_moment {Ω : Type*} [Fintype Ω] {r : ℕ}
    (w : Ω → ℝ) (n : Fin r → ℕ) (d : Ω → Table r) (p a b c : ℝ)
    (hT : sampleTotal n ≠ 0) (M : DiploidFrequencyMoments w n d p a b c) :
    expectation w (fun t => pooledHeterozygosity (d t)) = 2*c := by
  simp only [pooledHeterozygosity, M.fixedSizes]
  rw [expect_div]
  have h := expect_weighted w (fun _ : Fin r => (1 : ℝ)) (fun i t => (d t).heterozygotes i)
  simp only [one_mul] at h
  rw [h]
  simp_rw [M.heterozygotes, mul_assoc]
  rw [← sum_mul]
  change sampleTotal n * (2*c) / sampleTotal n = 2*c
  exact mul_div_cancel_left₀ _ hT

private theorem expect_sub {Ω : Type*} [Fintype Ω] (w f g : Ω → ℝ) :
    expectation w (fun t => f t - g t) = expectation w f - expectation w g := by
  simp [expectation, mul_sub, sum_sub_distrib]

private theorem expect_mul_const {Ω : Type*} [Fintype Ω] (w f : Ω → ℝ) (z : ℝ) :
    expectation w (fun t => z * f t) = z * expectation w f := by
  simp only [expectation, mul_sum]
  apply sum_congr rfl
  intro i _
  ring

theorem components_unbiased {Ω : Type*} [Fintype Ω] {r : ℕ}
    (w : Ω → ℝ) (n : Fin r → ℕ) (d : Ω → Table r) (p a b c : ℝ)
    (hr : 1 < r) (hn : 1 < meanSize n) (hc : 0 < correctedSize n)
    (hnPos : ∀ i, 0 < n i) (hv : a+b+c = p*(1-p)) (M : DiploidFrequencyMoments w n d p a b c) :
    expectation w (fun t => wcA (meanSize n) (correctedSize n)
      (weightedVariance (d t)) (withinTerm r (pooledFreq (d t)) (weightedVariance (d t)))
      (pooledHeterozygosity (d t))) = a ∧
    expectation w (fun t => wcB (meanSize n)
      (withinTerm r (pooledFreq (d t)) (weightedVariance (d t)))
      (pooledHeterozygosity (d t))) = b ∧
    expectation w (fun t => wcC (pooledHeterozygosity (d t))) = c := by
  classical
  have hT : sampleTotal n ≠ 0 := by
    intro hz
    simp [meanSize, hz] at hn
    linarith
  have hr' : (1 : ℝ) < r := by exact_mod_cast hr
  have hr0 : (r : ℝ) ≠ 0 := by linarith
  have hr1 : (r : ℝ)-1 ≠ 0 := by linarith
  have hi (i : Fin r) : (n i : ℝ) ≠ 0 := by exact_mod_cast (hnPos i).ne'
  let T := sampleTotal n
  have hT' : T ≠ 0 := hT
  let v := b+c/2
  let X (i : Fin r) (t : Ω) := alleleFreq (d t) i
  let N (i : Fin r) : ℝ := n i
  let P (t : Ω) := pooledFreq (d t)
  let R (t : Ω) := weightedRawSecond (d t)
  have hP (t : Ω) : P t = (∑ i, N i * X i t) / T := by simp [P, pooledFreq, M.fixedSizes, N, X, T]
  have hRaw (t : Ω) : R t = (∑ i, N i * (X i t)^2) / T := by
    simp [R, weightedRawSecond, M.fixedSizes, N, X, T]
  have hPmean : expectation w P = p := by
    rw [show P = _ from funext hP, expect_div, expect_weighted]
    simp_rw [X, M.mean]
    rw [← sum_mul]
    change T*p/T = p
    exact mul_div_cancel_left₀ _ hT
  have hR : expectation w R = p^2 + a + (r : ℝ)*v/T := by
    rw [show R = _ from funext hRaw, expect_div, expect_weighted]
    simp_rw [X, M.square]
    change (∑ i, N i * (p^2+a+v/N i))/T = _
    have h (i : Fin r) : N i * (p^2+a+v/N i) = N i*(p^2+a)+v := by
      have hNi : N i ≠ 0 := hi i
      field_simp [hNi]
    simp_rw [h, sum_add_distrib, ← sum_mul, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    change (T*(p^2+a)+(r : ℝ)*v)/T = _
    field_simp [hT]
  have hCross (i j : Fin r) :
      expectation w (fun t => X i t * X j t) =
        p^2 + if i = j then a+v/N i else 0 := by
    by_cases h : i = j
    · subst j
      simpa [X, N, v, pow_two, add_assoc] using M.square i
    · simp [X, h, M.cross i j h]
  have hP2 : expectation w (fun t => P t ^ 2) =
      p^2 + (a * (∑ i, N i ^ 2) + T*v)/T^2 := by
    have hexp (t : Ω) : P t ^ 2 = (∑ i, N i * ∑ j, N j * (X i t * X j t))/T^2 := by
      rw [hP, div_pow, pow_two (∑ i, N i * X i t), Fintype.sum_mul_sum]
      congr 1
      apply sum_congr rfl
      intro i _
      rw [mul_sum]
      apply sum_congr rfl
      intro j _
      ring
    simp_rw [hexp]
    rw [expect_div, expect_weighted]
    simp_rw [expect_weighted, hCross, mul_add, sum_add_distrib]
    have hdiag (i : Fin r) :
        (∑ j, N j * (if i = j then a+v/N i else 0)) = N i*(a+v/N i) := by
      simp [mul_ite]
    simp_rw [hdiag, mul_add, sum_add_distrib]
    have main : (∑ i, N i * ∑ j, N j * p^2) = T^2*p^2 := by
      simp only [← sum_mul]
      change T * (T*p^2) = _
      ring
    rw [main]
    have diag : (∑ i, N i * (N i * (a+v/N i))) =
        a*(∑ i, N i^2)+T*v := by
      rw [mul_sum, show T*v = ∑ i, N i * v by rw [← sum_mul]; rfl, ← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      have hNi : N i ≠ 0 := hi i
      field_simp [hNi]
    simp only [mul_add, sum_add_distrib] at diag
    rw [diag]
    field_simp [hT]
  have hS (t : Ω) :
      weightedVariance (d t) = (r : ℝ)/((r : ℝ)-1) * (R t-P t^2) := by
    apply weightedVariance_eq_raw (d t) hr
    simpa [M.fixedSizes] using hT
  have hU (t : Ω) : withinTerm r (P t) (weightedVariance (d t)) = P t - R t := by
    rw [hS, withinTerm]
    field_simp [hr0, hr1]
    ring
  apply components_unbiased_of_moments w (fun t => weightedVariance (d t))
    (fun t => withinTerm r (P t) (weightedVariance (d t)))
    (fun t => pooledHeterozygosity (d t)) (meanSize n) (correctedSize n) a b c hn hc
  · simp_rw [hS]
    rw [expect_mul_const, expect_sub, hR, hP2]
    unfold correctedSize meanSize
    change _ = ((T-(∑ i, N i^2)/T)/((r : ℝ)-1))/(T/r)*a + v/(T/r)
    field_simp [hT', hr0, hr1]
    ring
  · simp_rw [hU]
    rw [expect_sub, hPmean, hR]
    unfold meanSize
    change _ = b+c-v/(T/r)
    have h : p-p^2-a = b+c := by nlinarith [hv]
    have hscale : v/(T/r) = (r : ℝ)*v/T := by field_simp [hT', hr0]
    rw [hscale, ← h]
    ring
  · exact pooledHeterozygosity_moment w n d p a b c hT M

end Rhone.Statistics.WeirCockerhamDiploid
