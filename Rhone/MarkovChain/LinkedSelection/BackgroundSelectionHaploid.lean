/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.MarkovChain.JumpHold
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-! # Haploid background selection at deterministic mutation-selection balance

Exact Haigh–Charlesworth multiplicative Poisson equilibrium for deleterious load classes and
exact pair coalescence times for the two-class haploid structured coalescent.

Source: charlesworth1993, pp. 1291–1294; haigh1978, pp. 253–256. -/

@[expose] public section

namespace Rhone.MarkovChain

open Filter Finset MeasureTheory
open scoped ENNReal Topology

/-- Poisson deleterious load-class weight `exp (-lam) * lam^k / k!`. -/
noncomputable def haploidLoadWeight (lam : ℝ) (k : ℕ) : ℝ :=
  Real.exp (-lam) * lam ^ k / (k.factorial : ℝ)

theorem haploidLoadWeight_zero (lam : ℝ) : haploidLoadWeight lam 0 = Real.exp (-lam) := by
  simp [haploidLoadWeight]

theorem haploidLoadWeight_one (lam : ℝ) : haploidLoadWeight lam 1 = Real.exp (-lam) * lam := by
  simp [haploidLoadWeight]

theorem haploidLoadWeight_pos {lam : ℝ} (hlam : 0 < lam) (k : ℕ) :
    0 < haploidLoadWeight lam k := by
  unfold haploidLoadWeight
  have hf : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  exact div_pos (mul_pos (Real.exp_pos _) (pow_pos hlam k)) hf

theorem haploidLoadWeight_tsum (lam : ℝ) :
    ∑' k : ℕ, haploidLoadWeight lam k = 1 := by
  have hterm : ∀ k : ℕ, haploidLoadWeight lam k =
      Real.exp (-lam) * (lam ^ k / (k.factorial : ℝ)) := fun k => by
    unfold haploidLoadWeight
    ring
  simp_rw [hterm, tsum_mul_left]
  have hexp : Real.exp lam = ∑' k : ℕ, lam ^ k / (k.factorial : ℝ) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  rw [← hexp, ← Real.exp_add, neg_add_cancel, Real.exp_zero]

/-- Mean multiplicative viability `∑ (1 - s)^k f_k = exp (-(lam * s))`. -/
theorem haploidMeanFitness_eq (s lam : ℝ) :
    ∑' k : ℕ, (1 - s) ^ k * haploidLoadWeight lam k = Real.exp (-(lam * s)) := by
  have hterm : ∀ k : ℕ, (1 - s) ^ k * haploidLoadWeight lam k =
      Real.exp (-lam) * (((1 - s) * lam) ^ k / (k.factorial : ℝ)) := fun k => by
    unfold haploidLoadWeight
    rw [mul_pow]
    ring
  simp_rw [hterm, tsum_mul_left]
  have hexp : Real.exp ((1 - s) * lam) =
      ∑' k : ℕ, ((1 - s) * lam) ^ k / (k.factorial : ℝ) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  rw [← hexp, ← Real.exp_add]
  congr 1
  ring

/-- Post-selection load-class frequency under multiplicative viability `(1 - s)^k`. -/
noncomputable def haploidSelectionStep (s lam : ℝ) (k : ℕ) : ℝ :=
  (1 - s) ^ k * haploidLoadWeight lam k / Real.exp (-(lam * s))

theorem haploidSelectionStep_eq (s lam : ℝ) (k : ℕ) :
    haploidSelectionStep s lam k = haploidLoadWeight (lam * (1 - s)) k := by
  unfold haploidSelectionStep haploidLoadWeight
  have hpos : Real.exp (-(lam * s)) ≠ 0 := (Real.exp_pos _).ne'
  have hexp : Real.exp (-lam) / Real.exp (-(lam * s)) = Real.exp (-(lam * (1 - s))) := by
    rw [← Real.exp_sub]
    congr 1
    ring
  rw [mul_pow, ← hexp]
  field_simp [hpos]

/-- One generation of multiplicative selection followed by Poisson(`u`) deleterious mutation. -/
noncomputable def haploidMutationSelectionStep (u s lam : ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ range (k + 1), haploidSelectionStep s lam j * haploidLoadWeight u (k - j)

/-- Haigh–Charlesworth fixed-point theorem: `Poisson(u / s)` is invariant under
multiplicative viability `(1 - s)^k` and `Poisson(u)` deleterious mutation. -/
theorem haploidMutationSelection_fixedPoint {u s : ℝ} (hs : s ≠ 0) (k : ℕ) :
    haploidMutationSelectionStep u s (u / s) k = haploidLoadWeight (u / s) k := by
  unfold haploidMutationSelectionStep
  set a : ℝ := u / s * (1 - s)
  have hau : a + u = u / s := by
    dsimp only [a]
    field_simp [hs]
    ring
  have hterm : ∀ j ∈ range (k + 1),
      haploidSelectionStep s (u / s) j * haploidLoadWeight u (k - j) =
        Real.exp (-(u / s)) / (k.factorial : ℝ) *
          (a ^ j * u ^ (k - j) * (k.choose j : ℝ)) := by
    intro j hj
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have hfac : (k.choose j : ℝ) * (j.factorial : ℝ) * ((k - j).factorial : ℝ) =
        (k.factorial : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjk
    have hjf : (j.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos j).ne'
    have hkjf : ((k - j).factorial : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.factorial_pos (k - j)).ne'
    rw [haploidSelectionStep_eq]
    unfold haploidLoadWeight
    have hexp : Real.exp (-a) * Real.exp (-u) = Real.exp (-(u / s)) := by
      rw [← Real.exp_add, ← neg_add, hau]
    calc
      Real.exp (-a) * a ^ j / (j.factorial : ℝ) *
          (Real.exp (-u) * u ^ (k - j) / ((k - j).factorial : ℝ))
          = (Real.exp (-a) * Real.exp (-u)) * (a ^ j * u ^ (k - j)) /
              ((j.factorial : ℝ) * ((k - j).factorial : ℝ)) := by ring
      _ = Real.exp (-(u / s)) * (a ^ j * u ^ (k - j)) /
              ((j.factorial : ℝ) * ((k - j).factorial : ℝ)) := by rw [hexp]
      _ = Real.exp (-(u / s)) / (k.factorial : ℝ) *
              (a ^ j * u ^ (k - j) * (k.choose j : ℝ)) := by
        have hd1 : (j.factorial : ℝ) * ((k - j).factorial : ℝ) ≠ 0 := mul_ne_zero hjf hkjf
        have hd2 : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
        rw [div_mul_eq_mul_div, div_eq_div_iff hd1 hd2, ← hfac]
        ring
  rw [sum_congr rfl hterm, ← mul_sum, ← add_pow a u k, hau]
  unfold haploidLoadWeight
  ring

/-- The equilibrium mutation-free frequency `f_0 = exp (-u / s)` lies strictly below `1`. -/
theorem haploidMutationFree_lt_one {u s : ℝ} (hu : 0 < u) (hs : 0 < s) :
    haploidLoadWeight (u / s) 0 < 1 := by
  rw [haploidLoadWeight_zero, Real.exp_lt_one_iff]
  exact neg_neg_of_pos (div_pos hu hs)

/-- Pair-state coding for the two-class haploid structured coalescent:
`0 = (0,0)`, `1 = (0,1)`, `2 = (1,1)`, `3 = coalesced`. -/
def bgsZeroZero : Fin 4 := 0
def bgsZeroOne : Fin 4 := 1
def bgsOneOne : Fin 4 := 2
def bgsCoalesced : Fin 4 := 3

/-- Generator matrix of the two-class haploid background-selection pair coalescent. -/
def haploidBGSRateMatrix (c0 c1 α : ℝ) : Matrix (Fin 4) (Fin 4) ℝ
  | 0, 0 => -c0
  | 0, 3 => c0
  | 1, 0 => α
  | 1, 1 => -α
  | 2, 1 => 2 * α
  | 2, 2 => -(c1 + 2 * α)
  | 2, 3 => c1
  | _, _ => 0

/-- Two-class haploid structured coalescent at deterministic mutation-selection balance. -/
def haploidBGSChain {c0 c1 α : ℝ} (hc0 : 0 < c0) (hc1 : 0 < c1) (hα : 0 < α) :
    RateChain (Fin 4) where
  Q := haploidBGSRateMatrix c0 c1 α
  off_diag_nonneg x y hxy := by
    fin_cases x <;> fin_cases y <;> simp [haploidBGSRateMatrix] at hxy ⊢ <;> linarith
  row_sum x := by
    fin_cases x <;> simp [Fin.sum_univ_four, haploidBGSRateMatrix]

private def bgsRank : Fin 4 → ℕ
  | 0 => 1
  | 1 => 2
  | 2 => 3
  | 3 => 0

theorem haploidBGSChain_rate {c0 c1 α : ℝ} (hc0 : 0 < c0) (hc1 : 0 < c1) (hα : 0 < α) :
    (haploidBGSChain hc0 hc1 hα).rate bgsZeroZero = c0 ∧
      (haploidBGSChain hc0 hc1 hα).rate bgsZeroOne = α ∧
      (haploidBGSChain hc0 hc1 hα).rate bgsOneOne = c1 + 2 * α ∧
      (haploidBGSChain hc0 hc1 hα).rate bgsCoalesced = 0 := by
  simp [RateChain.rate, haploidBGSChain, haploidBGSRateMatrix,
    bgsZeroZero, bgsZeroOne, bgsOneOne, bgsCoalesced]

theorem haploidBGSChain_isAbsorbingSet {c0 c1 α : ℝ}
    (hc0 : 0 < c0) (hc1 : 0 < c1) (hα : 0 < α) :
    (haploidBGSChain hc0 hc1 hα).jumpChain.IsAbsorbingSet {bgsCoalesced} := by
  refine RateChain.jumpChain_isAbsorbingSet fun a ha => ?_
  obtain rfl := Finset.mem_singleton.mp ha
  exact (haploidBGSChain_rate hc0 hc1 hα).2.2.2

theorem haploidBGSChain_reaches {c0 c1 α : ℝ}
    (hc0 : 0 < c0) (hc1 : 0 < c1) (hα : 0 < α) :
    (haploidBGSChain hc0 hc1 hα).jumpChain.Reaches {bgsCoalesced} := by
  refine FinChain.reaches_of_rank _ _ bgsRank fun x hx => ?_
  have hr := haploidBGSChain_rate hc0 hc1 hα
  fin_cases x
  · refine ⟨bgsCoalesced, ?_, by decide⟩
    rw [RateChain.jumpChain_P_of_ne (hr.1.symm ▸ hc0.ne') (by decide)]
    simp [haploidBGSChain, haploidBGSRateMatrix, bgsCoalesced, RateChain.rate, hc0.ne']
  · refine ⟨bgsZeroZero, ?_, by decide⟩
    rw [RateChain.jumpChain_P_of_ne (hr.2.1.symm ▸ hα.ne') (by decide)]
    simp [haploidBGSChain, haploidBGSRateMatrix, bgsZeroZero, RateChain.rate, hα.ne']
  · refine ⟨bgsZeroOne, ?_, by decide⟩
    have h2 : 0 < c1 + 2 * α := by positivity
    rw [RateChain.jumpChain_P_of_ne (hr.2.2.1.symm ▸ h2.ne') (by decide)]
    have hq : (haploidBGSChain hc0 hc1 hα).Q bgsOneOne bgsZeroOne = 2 * α := rfl
    change 0 < (haploidBGSChain hc0 hc1 hα).Q bgsOneOne bgsZeroOne /
      (haploidBGSChain hc0 hc1 hα).rate bgsOneOne
    rw [hq, hr.2.2.1]
    exact div_pos (by positivity) h2
  · exact absurd (Finset.mem_singleton_self bgsCoalesced) hx

/-- Closed-form expected pair coalescence times for all four pair configurations. -/
noncomputable def haploidBGSExpectedTimeFn (c0 c1 α : ℝ) : Fin 4 → ℝ
  | 0 => 1 / c0
  | 1 => 1 / c0 + 1 / α
  | 2 => (3 + 2 * α / c0) / (c1 + 2 * α)
  | 3 => 0

theorem haploidBGSChain_expectedTime {c0 c1 α : ℝ}
    (hc0 : 0 < c0) (hc1 : 0 < c1) (hα : 0 < α) :
    (haploidBGSChain hc0 hc1 hα).expectedTime {bgsCoalesced} =
      haploidBGSExpectedTimeFn c0 c1 α := by
  have hr := haploidBGSChain_rate hc0 hc1 hα
  have h2 : 0 < c1 + 2 * α := by positivity
  refine (RateChain.eq_expectedCost_of_generator
    (haploidBGSChain_isAbsorbingSet hc0 hc1 hα)
    (haploidBGSChain_reaches hc0 hc1 hα)
    (fun x hx => ?_)
    (u := haploidBGSExpectedTimeFn c0 c1 α)
    (fun a ha => ?_)
    (fun x hx => ?_)).symm
  · fin_cases x
    · exact hr.1.symm ▸ hc0.ne'
    · exact hr.2.1.symm ▸ hα.ne'
    · exact hr.2.2.1.symm ▸ h2.ne'
    · exact absurd (Finset.mem_singleton_self bgsCoalesced) hx
  · obtain rfl := Finset.mem_singleton.mp ha
    rfl
  · fin_cases x
    · change ∑ y : Fin 4, haploidBGSRateMatrix c0 c1 α 0 y *
          haploidBGSExpectedTimeFn c0 c1 α y = -1
      rw [Fin.sum_univ_four]
      change (-c0) * (1 / c0) + 0 * (1 / c0 + 1 / α) +
          0 * ((3 + 2 * α / c0) / (c1 + 2 * α)) + c0 * 0 = -1
      rw [zero_mul, zero_mul, mul_zero, add_zero, add_zero, add_zero,
        neg_mul, mul_one_div_cancel hc0.ne']
    · change ∑ y : Fin 4, haploidBGSRateMatrix c0 c1 α 1 y *
          haploidBGSExpectedTimeFn c0 c1 α y = -1
      rw [Fin.sum_univ_four]
      change α * (1 / c0) + (-α) * (1 / c0 + 1 / α) +
          0 * ((3 + 2 * α / c0) / (c1 + 2 * α)) + 0 * 0 = -1
      rw [zero_mul, zero_mul, add_zero, add_zero,
        show α * (1 / c0) + (-α) * (1 / c0 + 1 / α) = -(α * (1 / α)) by ring,
        mul_one_div_cancel hα.ne']
    · change ∑ y : Fin 4, haploidBGSRateMatrix c0 c1 α 2 y *
          haploidBGSExpectedTimeFn c0 c1 α y = -1
      rw [Fin.sum_univ_four]
      change 0 * (1 / c0) + (2 * α) * (1 / c0 + 1 / α) +
          (-(c1 + 2 * α)) * ((3 + 2 * α / c0) / (c1 + 2 * α)) + c1 * 0 = -1
      rw [zero_mul, zero_add, mul_zero, add_zero, neg_mul, mul_div_cancel₀ _ h2.ne',
        show 2 * α * (1 / c0 + 1 / α) = 2 * α / c0 + 2 * (α * (1 / α)) by ring,
        mul_one_div_cancel hα.ne']
      ring
    · exact absurd (Finset.mem_singleton_self bgsCoalesced) hx

/-- Jump-hold path integral of pair coalescence time under the haploid BGS chain. -/
theorem haploidBGSChain_lintegral_timeBefore {c0 c1 α : ℝ}
    (hc0 : 0 < c0) (hc1 : 0 < c1) (hα : 0 < α) (x : Fin 4) :
    ∫⁻ p, (haploidBGSChain hc0 hc1 hα).timeBefore {bgsCoalesced} p
        ∂(haploidBGSChain hc0 hc1 hα).jumpHoldLaw x =
      ENNReal.ofReal (haploidBGSExpectedTimeFn c0 c1 α x) := by
  rw [RateChain.lintegral_timeBefore (haploidBGSChain_isAbsorbingSet hc0 hc1 hα)
    (haploidBGSChain_reaches hc0 hc1 hα), haploidBGSChain_expectedTime hc0 hc1 hα]

/-- In the mutation-free class at Poisson(`u / s`) balance, the pair coalescence time equals
`exp (-u / s)`, strictly below the neutral expectation `1`. -/
theorem haploidBGS_zeroZero_expectedTime {u s α : ℝ}
    (hu : 0 < u) (hs : 0 < s) (hα : 0 < α) :
    let c0 := 1 / haploidLoadWeight (u / s) 0
    let c1 := 1 / haploidLoadWeight (u / s) 1
    let hc0 : 0 < c0 := one_div_pos.mpr (haploidLoadWeight_pos (div_pos hu hs) 0)
    let hc1 : 0 < c1 := one_div_pos.mpr (haploidLoadWeight_pos (div_pos hu hs) 1)
    (haploidBGSChain hc0 hc1 hα).expectedTime {bgsCoalesced} bgsZeroZero =
        Real.exp (-(u / s)) ∧
      (haploidBGSChain hc0 hc1 hα).expectedTime {bgsCoalesced} bgsZeroZero < 1 := by
  intro c0 c1 hc0 hc1
  rw [haploidBGSChain_expectedTime hc0 hc1 hα]
  have hval : haploidBGSExpectedTimeFn c0 c1 α bgsZeroZero = Real.exp (-(u / s)) := by
    simp [haploidBGSExpectedTimeFn, bgsZeroZero, c0, haploidLoadWeight_zero]
  rw [hval]
  exact ⟨rfl, by simpa [haploidLoadWeight_zero] using haploidMutationFree_lt_one hu hs⟩

/-- Strong-selection limit (`α = N * s → ∞`): from every uncoalesced load-class pair, the
exact expected pair coalescence time converges to `exp (-u / s)`. -/
theorem haploidBGS_expectedTime_tendsto {u s : ℝ} (hu : 0 < u) (hs : 0 < s)
    (x : Fin 4) (hx : x ≠ bgsCoalesced) :
    Tendsto (fun α : ℝ =>
        haploidBGSExpectedTimeFn (1 / haploidLoadWeight (u / s) 0)
          (1 / haploidLoadWeight (u / s) 1) α x)
      atTop (𝓝 (Real.exp (-(u / s)))) := by
  set f0 : ℝ := Real.exp (-(u / s))
  set c0 : ℝ := 1 / haploidLoadWeight (u / s) 0
  set c1 : ℝ := 1 / haploidLoadWeight (u / s) 1
  have hc0 : 1 / c0 = f0 := by
    simp [c0, f0, haploidLoadWeight_zero]
  fin_cases x
  · change Tendsto (fun _ : ℝ => 1 / c0) atTop (𝓝 f0)
    rw [hc0]
    exact tendsto_const_nhds
  · change Tendsto (fun α : ℝ => 1 / c0 + 1 / α) atTop (𝓝 f0)
    rw [hc0]
    simpa only [add_zero] using
      tendsto_const_nhds.add (tendsto_inv_atTop_zero.congr fun α : ℝ => (one_div α).symm)
  · change Tendsto (fun α : ℝ => (3 + 2 * α / c0) / (c1 + 2 * α)) atTop (𝓝 f0)
    have hnum : Tendsto (fun α : ℝ => 3 / α + 2 * f0) atTop (𝓝 (0 + 2 * f0)) :=
      (tendsto_const_nhds.div_atTop tendsto_id).add tendsto_const_nhds
    have hden : Tendsto (fun α : ℝ => c1 / α + 2) atTop (𝓝 (0 + 2)) :=
      (tendsto_const_nhds.div_atTop tendsto_id).add tendsto_const_nhds
    have hq := hnum.div hden (by norm_num)
    simp only [zero_add] at hq
    rw [show 2 * f0 / 2 = f0 by ring] at hq
    refine hq.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with α hα
    have hc1 : 0 < c1 := one_div_pos.mpr (haploidLoadWeight_pos (div_pos hu hs) 1)
    have hpos : c1 + 2 * α ≠ 0 := by linarith
    have hdiv : c1 / α + 2 ≠ 0 := (add_pos (div_pos hc1 hα) two_pos).ne'
    change (3 / α + 2 * f0) / (c1 / α + 2) = (3 + 2 * α / c0) / (c1 + 2 * α)
    rw [show 2 * α / c0 = 2 * α * (1 / c0) by ring, hc0, div_eq_div_iff hdiv hpos]
    apply mul_right_cancel₀ hα.ne'
    calc
      (3 / α + 2 * f0) * (c1 + 2 * α) * α
          = ((3 / α) * α + 2 * f0 * α) * (c1 + 2 * α) := by ring
      _ = (3 + 2 * f0 * α) * (c1 + 2 * α) := by rw [div_mul_cancel₀ _ hα.ne']
      _ = (3 + 2 * α * f0) * ((c1 / α) * α + 2 * α) := by rw [div_mul_cancel₀ _ hα.ne']; ring
      _ = (3 + 2 * α * f0) * (c1 / α + 2) * α := by ring
  · exact absurd rfl hx

end Rhone.MarkovChain
