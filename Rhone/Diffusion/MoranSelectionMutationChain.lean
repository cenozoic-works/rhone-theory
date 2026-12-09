/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.MarkovChain.CoreBridge
public import Rhone.Diffusion.WrightFisher.Selection.MutationChain

/-!
# Genic selected Moran chain with two-way newborn mutation

Source: lucon2009_selection, Lemma 1.3, pp. 3–4. -/

@[expose] public section

namespace Rhone.Diffusion

open Finset Filter Topology MarkovChain

/-- Parameter validity regime for the genic selected Moran chain with fitness ratio
    `r_N = 1 + 2 s / N` and newborn mutation probabilities `q_1 = theta2 / N` (`A -> a`)
    and `q_2 = theta1 / N` (`a -> A`). -/
def moranSMValid (s theta1 theta2 : ℝ) (N : ℕ) : Prop :=
  1 ≤ N ∧ 0 ≤ theta1 ∧ 0 ≤ theta2 ∧ 2 * |s| + 1 ≤ (N : ℝ) ∧
    theta1 ≤ (N : ℝ) ∧ theta2 ≤ (N : ℝ)

theorem moranSMValid_eventually (s : ℝ) {theta1 theta2 : ℝ}
    (htheta1 : 0 ≤ theta1) (htheta2 : 0 ≤ theta2) :
    ∀ᶠ N : ℕ in atTop, moranSMValid s theta1 theta2 N := by
  have h1 : ∀ᶠ N : ℕ in atTop, 1 ≤ N := eventually_ge_atTop 1
  have h2 : ∀ᶠ N : ℕ in atTop, 2 * |s| + 1 ≤ (N : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  have h3 : ∀ᶠ N : ℕ in atTop, theta1 ≤ (N : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  have h4 : ∀ᶠ N : ℕ in atTop, theta2 ≤ (N : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  filter_upwards [h1, h2, h3, h4] with N hN1 hN2 hN3 hN4
  exact ⟨hN1, htheta1, htheta2, hN2, hN3, hN4⟩

/-- Raw type-A newborn probability from frequency `x` under genic fitness `r = 1 + 2 s / N`
    and newborn mutation `q_1 = theta2 / N`, `q_2 = theta1 / N`. -/
noncomputable def moranSMNewbornProb (s theta1 theta2 : ℝ) (N : ℕ) (x : ℝ) : ℝ :=
  let r := 1 + 2 * s / (N : ℝ)
  let pA := r * x / (r * x + (1 - x))
  pA * (1 - theta2 / (N : ℝ)) + (1 - pA) * (theta1 / (N : ℝ))

/-- Raw step-up probability `(1 - x) * q_A`. -/
noncomputable def moranSMUpRaw (s theta1 theta2 : ℝ) (N : ℕ) (x : ℝ) : ℝ :=
  (1 - x) * moranSMNewbornProb s theta1 theta2 N x

/-- Raw step-down probability `x * (1 - q_A)`. -/
noncomputable def moranSMDownRaw (s theta1 theta2 : ℝ) (N : ℕ) (x : ℝ) : ℝ :=
  x * (1 - moranSMNewbornProb s theta1 theta2 N x)

/-- Effective up-step probability on count `i`, falling back to neutral Moran outside the
    valid parameter regime. -/
noncomputable def moranSMUp (s theta1 theta2 : ℝ) (N i : ℕ) : ℝ :=
  by classical
  exact if moranSMValid s theta1 theta2 N
    then moranSMUpRaw s theta1 theta2 N ((i : ℝ) / N)
    else moranUp N 1 i

/-- Effective down-step probability on count `i`, falling back to neutral Moran outside the
    valid parameter regime. -/
noncomputable def moranSMDown (s theta1 theta2 : ℝ) (N i : ℕ) : ℝ :=
  by classical
  exact if moranSMValid s theta1 theta2 N
    then moranSMDownRaw s theta1 theta2 N ((i : ℝ) / N)
    else moranDown N 1 i

/-- Transition row of the genic selected and mutated Moran chain. -/
noncomputable def moranSMRow (s theta1 theta2 : ℝ) (N i j : ℕ) : ℝ :=
  (if j = i then 1 - moranSMUp s theta1 theta2 N i - moranSMDown s theta1 theta2 N i else 0)
    + (if j = i + 1 then moranSMUp s theta1 theta2 N i else 0)
    + (if i = j + 1 then moranSMDown s theta1 theta2 N i else 0)

/-- Count kernel of the genic selected and mutated Moran chain. -/
noncomputable def moranSMKernel (s theta1 theta2 : ℝ) (N : ℕ) : CountKernel N :=
  fun i j => moranSMRow s theta1 theta2 N i j

theorem moranSM_denom_pos {s theta1 theta2 : ℝ} {N : ℕ}
    (hV : moranSMValid s theta1 theta2 N) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    0 < (1 + 2 * s / (N : ℝ)) * x + (1 - x) := by
  rcases hV with ⟨hN1, _, _, hs, _, _⟩
  have hNp : (0 : ℝ) < N := by exact_mod_cast hN1
  have hr : 0 < 1 + 2 * s / (N : ℝ) := by
    have h1 : -(N : ℝ) < 2 * s := by linarith [neg_abs_le s]
    have h2 : -1 < 2 * s / (N : ℝ) := (lt_div_iff₀ hNp).2 (by linarith)
    linarith
  have hlin : (1 + 2 * s / (N : ℝ)) * x + (1 - x) =
      (1 + 2 * s / (N : ℝ)) * x + 1 * (1 - x) := by ring
  rw [hlin]
  rcases hx.1.eq_or_lt with h0 | hpos
  · rw [← h0]; norm_num
  · exact add_pos_of_pos_of_nonneg (mul_pos hr hpos) (by linarith [hx.2])

theorem moranSMNewbornProb_mem_Icc {s theta1 theta2 : ℝ} {N : ℕ}
    (hV : moranSMValid s theta1 theta2 N) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    moranSMNewbornProb s theta1 theta2 N x ∈ Set.Icc (0 : ℝ) 1 := by
  have hden := moranSM_denom_pos hV hx
  rcases hV with ⟨hN1, ht1, ht2, hs, hle1, hle2⟩
  have hNp : (0 : ℝ) < N := by exact_mod_cast hN1
  have hr : 0 < 1 + 2 * s / (N : ℝ) := by
    have h1 : -(N : ℝ) < 2 * s := by linarith [neg_abs_le s]
    have h2 : -1 < 2 * s / (N : ℝ) := (lt_div_iff₀ hNp).2 (by linarith)
    linarith
  let r := 1 + 2 * s / (N : ℝ)
  let pA := r * x / (r * x + (1 - x))
  have hpA0 : 0 ≤ pA := div_nonneg (mul_nonneg hr.le hx.1) hden.le
  have hpA1 : pA ≤ 1 := (div_le_one hden).2 (by linarith [hx.2])
  have hq1_0 : 0 ≤ theta2 / (N : ℝ) := div_nonneg ht2 hNp.le
  have hq1_1 : theta2 / (N : ℝ) ≤ 1 := (div_le_one hNp).2 hle2
  have hq2_0 : 0 ≤ theta1 / (N : ℝ) := div_nonneg ht1 hNp.le
  have hq2_1 : theta1 / (N : ℝ) ≤ 1 := (div_le_one hNp).2 hle1
  change pA * (1 - theta2 / (N : ℝ)) + (1 - pA) * (theta1 / (N : ℝ)) ∈ Set.Icc (0 : ℝ) 1
  constructor
  · exact add_nonneg (mul_nonneg hpA0 (sub_nonneg.2 hq1_1))
      (mul_nonneg (sub_nonneg.2 hpA1) hq2_0)
  · nlinarith

theorem moranSMUp_nonneg (s theta1 theta2 : ℝ) {N i : ℕ} (hi : i ≤ N) :
    0 ≤ moranSMUp s theta1 theta2 N i := by
  classical
  unfold moranSMUp
  split_ifs with hV
  · have hN1 : 1 ≤ N := hV.1
    have hNp : (0 : ℝ) < N := by exact_mod_cast hN1
    have hx : (i : ℝ) / N ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (Nat.cast_nonneg _) hNp.le, (div_le_one hNp).2 (by exact_mod_cast hi)⟩
    exact mul_nonneg (sub_nonneg.2 hx.2) (moranSMNewbornProb_mem_Icc hV hx).1
  · exact moranUp_nonneg one_pos hi

theorem moranSMDown_nonneg (s theta1 theta2 : ℝ) {N i : ℕ} (hi : i ≤ N) :
    0 ≤ moranSMDown s theta1 theta2 N i := by
  classical
  unfold moranSMDown
  split_ifs with hV
  · have hN1 : 1 ≤ N := hV.1
    have hNp : (0 : ℝ) < N := by exact_mod_cast hN1
    have hx : (i : ℝ) / N ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (Nat.cast_nonneg _) hNp.le, (div_le_one hNp).2 (by exact_mod_cast hi)⟩
    exact mul_nonneg hx.1 (sub_nonneg.2 (moranSMNewbornProb_mem_Icc hV hx).2)
  · exact moranDown_nonneg one_pos hi

theorem moranSMUp_add_moranSMDown_le (s theta1 theta2 : ℝ) {N i : ℕ} (hi : i ≤ N) :
    moranSMUp s theta1 theta2 N i + moranSMDown s theta1 theta2 N i ≤ 1 := by
  classical
  unfold moranSMUp moranSMDown
  split_ifs with hV
  · have hN1 : 1 ≤ N := hV.1
    have hNp : (0 : ℝ) < N := by exact_mod_cast hN1
    have hx : (i : ℝ) / N ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (Nat.cast_nonneg _) hNp.le, (div_le_one hNp).2 (by exact_mod_cast hi)⟩
    have hq := moranSMNewbornProb_mem_Icc hV hx
    unfold moranSMUpRaw moranSMDownRaw
    nlinarith [hx.1, hx.2, hq.1, hq.2]
  · exact moranUp_add_moranDown_le one_pos hi

theorem moranSMUp_self (s theta1 theta2 : ℝ) (N : ℕ) :
    moranSMUp s theta1 theta2 N N = 0 := by
  classical
  unfold moranSMUp
  split_ifs with hV
  · have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by have := hV.1; omega)
    simp [moranSMUpRaw, div_self hN0]
  · exact moranUp_self 1 N

theorem moranSMDown_zero (s theta1 theta2 : ℝ) (N : ℕ) :
    moranSMDown s theta1 theta2 N 0 = 0 := by
  classical
  unfold moranSMDown
  split_ifs with hV
  · simp [moranSMDownRaw]
  · exact moranDown_zero 1 N

theorem sum_moranSMRow_mul (s theta1 theta2 : ℝ) {N i : ℕ} (f : ℕ → ℝ) (hi : i ≤ N) :
    ∑ j ∈ range (N + 1), moranSMRow s theta1 theta2 N i j * f j =
      (1 - moranSMUp s theta1 theta2 N i - moranSMDown s theta1 theta2 N i) * f i
        + moranSMUp s theta1 theta2 N i * f (i + 1)
        + moranSMDown s theta1 theta2 N i * f (i - 1) := by
  simp only [moranSMRow, add_mul, sum_add_distrib, ite_mul, zero_mul]
  rw [sum_ite_eq' (range (N + 1)) i, sum_ite_eq' (range (N + 1)) (i + 1)]
  have h1 : i ∈ range (N + 1) := mem_range.mpr (by omega)
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp [moranSMUp_self, moranSMDown_zero]
    · have h2 : 1 ∈ range (N + 1) := mem_range.mpr (by omega)
      simp [h1, h2, moranSMDown_zero]
  · have h3 : ∑ j ∈ range (N + 1),
        (if i = j + 1 then moranSMDown s theta1 theta2 N i * f j else 0) =
        moranSMDown s theta1 theta2 N i * f (i - 1) := by
      rw [sum_eq_single (i - 1)]
      · simp [Nat.sub_add_cancel hi0]
      · intro b _ hb
        have : ¬ i = b + 1 := by omega
        simp [this]
      · intro h
        exact absurd (mem_range.mpr (by omega)) h
    rw [h3]
    rcases Nat.lt_or_ge i N with hlt | hge
    · have h2 : i + 1 ∈ range (N + 1) := mem_range.mpr (by omega)
      simp [h1, h2]
    · have hiN : i = N := by omega
      subst hiN
      simp [h1, moranSMUp_self]

theorem moranSMKernel_isStochastic (s theta1 theta2 : ℝ) (N : ℕ) :
    (moranSMKernel s theta1 theta2 N).IsStochastic := by
  refine ⟨fun i j => ?_, fun i => ?_⟩
  · have hi : (i : ℕ) ≤ N := Nat.lt_succ_iff.mp i.2
    have h1 := moranSMUp_nonneg s theta1 theta2 hi
    have h2 := moranSMDown_nonneg s theta1 theta2 hi
    have h3 := moranSMUp_add_moranSMDown_le s theta1 theta2 hi
    simp only [moranSMKernel, moranSMRow]
    split_ifs <;> linarith
  · have hi : (i : ℕ) ≤ N := Nat.lt_succ_iff.mp i.2
    have h := sum_moranSMRow_mul s theta1 theta2 (fun _ => (1 : ℝ)) hi
    simp only [mul_one] at h
    change ∑ j : Fin (N + 1), moranSMRow s theta1 theta2 N i j = 1
    rw [Fin.sum_univ_eq_sum_range (fun j => moranSMRow s theta1 theta2 N i j) _, h]
    ring

/-- The genic selected and mutated Moran finite Markov chain.
    Source: lucon2009_selection, Lemma 1.3, pp. 3–4. -/
noncomputable def moranSMChain (s theta1 theta2 : ℝ) (N : ℕ) : FinChain (Fin (N + 1)) :=
  (moranSMKernel s theta1 theta2 N).toFinChain (moranSMKernel_isStochastic s theta1 theta2 N)

theorem moranSMChain_expect (s theta1 theta2 : ℝ) (N : ℕ) (f : ℕ → ℝ) (i : Fin (N + 1)) :
    (moranSMChain s theta1 theta2 N).expect (fun j => f j) i =
      f i + moranSMUp s theta1 theta2 N i * (f (i + 1) - f i)
        + moranSMDown s theta1 theta2 N i * (f (i - 1) - f i) := by
  have hi : (i : ℕ) ≤ N := Nat.lt_succ_iff.mp i.2
  rw [moranSMChain, CountKernel.toFinChain_expect, CountKernel.expect]
  change ∑ j : Fin (N + 1), moranSMRow s theta1 theta2 N i j * f j = _
  rw [Fin.sum_univ_eq_sum_range (fun j => moranSMRow s theta1 theta2 N i j * f j) _,
    sum_moranSMRow_mul s theta1 theta2 f hi]
  ring

theorem moranSMChain_step_abs_le (s theta1 theta2 : ℝ) {N : ℕ} (hN : 1 ≤ N)
    {i j : Fin (N + 1)} (h : (moranSMChain s theta1 theta2 N).P i j ≠ 0) :
    |((j : ℕ) : ℝ) / N - ((i : ℕ) : ℝ) / N| ≤ 1 / (N : ℝ) := by
  have hNp : (0 : ℝ) < N := by exact_mod_cast hN
  change moranSMRow s theta1 theta2 N i j ≠ 0 at h
  have hcase : (j : ℕ) = (i : ℕ) ∨ (j : ℕ) = (i : ℕ) + 1 ∨ (i : ℕ) = (j : ℕ) + 1 := by
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨h1, h2, h3⟩
    apply h
    simp [moranSMRow, h1, h2, h3]
  rcases hcase with h0 | h1 | h2
  · rw [h0, sub_self, abs_zero]
    positivity
  · rw [h1, Nat.cast_add, Nat.cast_one, add_div, add_sub_cancel_left, abs_of_pos (by positivity)]
  · rw [h2, Nat.cast_add, Nat.cast_one, add_div, sub_add_eq_sub_sub, sub_self, zero_sub,
      abs_neg, abs_of_pos (by positivity)]

theorem moranSMChain_expect_freq_sub (s theta1 theta2 : ℝ) {N : ℕ} (hN : 1 ≤ N)
    (i : Fin (N + 1)) :
    (moranSMChain s theta1 theta2 N).expect (fun j => ((j : ℕ) : ℝ) / N) i -
      ((i : ℕ) : ℝ) / N =
      (moranSMUp s theta1 theta2 N i - moranSMDown s theta1 theta2 N i) / (N : ℝ) := by
  have hNp : (0 : ℝ) < N := by exact_mod_cast hN
  have hN0 : (N : ℝ) ≠ 0 := hNp.ne'
  rw [moranSMChain_expect s theta1 theta2 N (fun k => (k : ℝ) / N) i]
  have hup : (((i : ℕ) + 1 : ℕ) : ℝ) / N - ((i : ℕ) : ℝ) / N = 1 / (N : ℝ) := by
    push_cast; field_simp; ring
  have hdn : moranSMDown s theta1 theta2 N i *
      ((((i : ℕ) - 1 : ℕ) : ℝ) / N - ((i : ℕ) : ℝ) / N) =
      -(moranSMDown s theta1 theta2 N i / (N : ℝ)) := by
    rcases Nat.eq_zero_or_pos (i : ℕ) with h0 | hpos
    · rw [h0, moranSMDown_zero]; simp
    · rw [Nat.cast_sub (show 1 ≤ (i : ℕ) from hpos), Nat.cast_one]
      field_simp; ring
  rw [hup, hdn]
  ring

/-- Exact algebraic drift and second-moment expansions for the valid selected-mutated Moran
    step on frequency `x ∈ [0, 1]`. -/
theorem moranSM_drift_error {s theta1 theta2 : ℝ} {N : ℕ}
    (hV : moranSMValid s theta1 theta2 N) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |(N : ℝ) / 2 * (moranSMUpRaw s theta1 theta2 N x - moranSMDownRaw s theta1 theta2 N x) -
      wfSMDrift s theta1 theta2 x| ≤
      (2 * s ^ 2 + |s| * (theta1 + theta2)) / ((N : ℝ) - 2 * |s|) := by
  have hden := moranSM_denom_pos hV hx
  rcases hV with ⟨hN1, ht1, ht2, hs, _, _⟩
  have hNp : (0 : ℝ) < N := by exact_mod_cast hN1
  have hN0 : (N : ℝ) ≠ 0 := hNp.ne'
  have hden_eq : (1 + 2 * s / (N : ℝ)) * x + (1 - x) = ((N : ℝ) + 2 * s * x) / (N : ℝ) := by
    field_simp; ring
  have hD : (N : ℝ) + 2 * s * x > 0 :=
    (div_pos_iff_of_pos_right hNp).1 (hden_eq ▸ hden)
  have hDge : (N : ℝ) - 2 * |s| ≤ (N : ℝ) + 2 * s * x := by
    have h1 : -|s| ≤ s := neg_abs_le s
    nlinarith [hx.1, hx.2, abs_nonneg s]
  have hNms : 0 < (N : ℝ) - 2 * |s| := by linarith
  have hsub : moranSMUpRaw s theta1 theta2 N x - moranSMDownRaw s theta1 theta2 N x =
      moranSMNewbornProb s theta1 theta2 N x - x := by
    unfold moranSMUpRaw moranSMDownRaw; ring
  have hdiff : (N : ℝ) / 2 * (moranSMUpRaw s theta1 theta2 N x -
      moranSMDownRaw s theta1 theta2 N x) - wfSMDrift s theta1 theta2 x =
      -(s * x * (1 - x) * (2 * s * x) +
        s * x * (1 - x) * (theta1 + theta2)) / ((N : ℝ) + 2 * s * x) := by
    rw [hsub]
    unfold moranSMNewbornProb wfSMDrift
    dsimp only
    rw [hden_eq]
    have hD0 : (N : ℝ) + 2 * s * x ≠ 0 := hD.ne'
    rw [eq_div_iff hD0]
    field_simp [hN0, hD0]; ring
  rw [hdiff, abs_div, abs_of_pos hD]
  have hnum : |-(s * x * (1 - x) * (2 * s * x) + s * x * (1 - x) * (theta1 + theta2))| ≤
      2 * s ^ 2 + |s| * (theta1 + theta2) := by
    rw [abs_neg]
    have hx1 : x * (1 - x) ≤ 1 := by nlinarith [hx.1, hx.2]
    have hx0 : 0 ≤ x * (1 - x) := mul_nonneg hx.1 (sub_nonneg.2 hx.2)
    have h1 : |s * x * (1 - x) * (2 * s * x)| ≤ 2 * s ^ 2 := by
      have e : s * x * (1 - x) * (2 * s * x) = 2 * s ^ 2 * (x * (1 - x) * x) := by ring
      rw [e, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * s ^ 2),
        abs_of_nonneg (mul_nonneg hx0 hx.1)]
      have hxx : x * (1 - x) * x ≤ 1 := by nlinarith [hx.1, hx.2, hx1]
      nlinarith [sq_nonneg s, hxx]
    have h2 : |s * x * (1 - x) * (theta1 + theta2)| ≤ |s| * (theta1 + theta2) := by
      have e : s * x * (1 - x) * (theta1 + theta2) =
          s * (theta1 + theta2) * (x * (1 - x)) := by ring
      rw [e, abs_mul, abs_mul, abs_of_nonneg (add_nonneg ht1 ht2), abs_of_nonneg hx0]
      nlinarith [mul_nonneg (abs_nonneg s) (add_nonneg ht1 ht2)]
    exact (abs_add_le _ _).trans (add_le_add h1 h2)
  exact (div_le_div_of_nonneg_right hnum hD.le).trans
    (div_le_div_of_nonneg_left (by positivity) hNms hDge)

theorem moranSM_sum_error {s theta1 theta2 : ℝ} {N : ℕ}
    (hV : moranSMValid s theta1 theta2 N) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |(moranSMUpRaw s theta1 theta2 N x + moranSMDownRaw s theta1 theta2 N x) / 4 -
      x * (1 - x) / 2| ≤
      (2 * |s| + theta1 + theta2) / (4 * ((N : ℝ) - 2 * |s|)) := by
  have hden := moranSM_denom_pos hV hx
  rcases hV with ⟨hN1, ht1, ht2, hs, _, _⟩
  have hNp : (0 : ℝ) < N := by exact_mod_cast hN1
  have hN0 : (N : ℝ) ≠ 0 := hNp.ne'
  have hden_eq : (1 + 2 * s / (N : ℝ)) * x + (1 - x) = ((N : ℝ) + 2 * s * x) / (N : ℝ) := by
    field_simp; ring
  have hD : (N : ℝ) + 2 * s * x > 0 :=
    (div_pos_iff_of_pos_right hNp).1 (hden_eq ▸ hden)
  have hDge : (N : ℝ) - 2 * |s| ≤ (N : ℝ) + 2 * s * x := by
    nlinarith [neg_abs_le s, hx.1, hx.2, abs_nonneg s]
  have hNms : 0 < (N : ℝ) - 2 * |s| := by linarith
  have hq : moranSMUpRaw s theta1 theta2 N x + moranSMDownRaw s theta1 theta2 N x -
      2 * x * (1 - x) = (1 - 2 * x) * (moranSMNewbornProb s theta1 theta2 N x - x) := by
    unfold moranSMUpRaw moranSMDownRaw; ring
  have hprob_le : |moranSMNewbornProb s theta1 theta2 N x - x| ≤
      (2 * |s| + theta1 + theta2) / ((N : ℝ) - 2 * |s|) := by
    have hr0 : 0 < 1 + 2 * s / (N : ℝ) := by
      have h1' : -(N : ℝ) < 2 * s := by linarith [neg_abs_le s]
      have h2' : -1 < 2 * s / (N : ℝ) := (lt_div_iff₀ hNp).2 (by linarith)
      linarith
    let r := 1 + 2 * s / (N : ℝ)
    let pA := r * x / (r * x + (1 - x))
    have hpA0 : 0 ≤ pA := div_nonneg (mul_nonneg hr0.le hx.1) hden.le
    have hpA1 : pA ≤ 1 := (div_le_one hden).2 (by linarith [hx.2])
    have hde : moranSMNewbornProb s theta1 theta2 N x - x =
        (pA - x) + ((1 - pA) * theta1 - pA * theta2) / (N : ℝ) := by
      unfold moranSMNewbornProb; dsimp [pA, r]; ring
    have hpx : pA - x = (2 * s * x * (1 - x)) / ((N : ℝ) + 2 * s * x) := by
      dsimp [pA, r]
      rw [hden_eq]
      have hD0 : (N : ℝ) + 2 * s * x ≠ 0 := hD.ne'
      rw [eq_div_iff hD0]
      field_simp [hN0, hD0]; ring
    have hpa_le : |pA - x| ≤ 2 * |s| / ((N : ℝ) - 2 * |s|) := by
      rw [hpx, abs_div, abs_of_pos hD]
      have hx0 : 0 ≤ x * (1 - x) := mul_nonneg hx.1 (sub_nonneg.2 hx.2)
      have hx1 : x * (1 - x) ≤ 1 := by nlinarith [hx.1, hx.2]
      have hnum : |2 * s * x * (1 - x)| ≤ 2 * |s| := by
        have e : 2 * s * x * (1 - x) = 2 * s * (x * (1 - x)) := by ring
        rw [e, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg hx0]
        nlinarith [abs_nonneg s]
      exact (div_le_div_of_nonneg_right hnum hD.le).trans
        (div_le_div_of_nonneg_left (by positivity) hNms hDge)
    have hmut_le : |((1 - pA) * theta1 - pA * theta2) / (N : ℝ)| ≤
        (theta1 + theta2) / ((N : ℝ) - 2 * |s|) := by
      rw [abs_div, abs_of_pos hNp]
      have hm1 : |(1 - pA) * theta1 - pA * theta2| ≤ theta1 + theta2 := by
        have a1 : |(1 - pA) * theta1| ≤ theta1 := by
          rw [abs_mul, abs_of_nonneg (sub_nonneg.2 hpA1), abs_of_nonneg ht1]
          nlinarith
        have a2 : |pA * theta2| ≤ theta2 := by
          rw [abs_mul, abs_of_nonneg hpA0, abs_of_nonneg ht2]
          nlinarith
        exact (abs_sub _ _).trans (add_le_add a1 a2)
      exact (div_le_div_of_nonneg_right hm1 hNp.le).trans
        (div_le_div_of_nonneg_left (add_nonneg ht1 ht2) hNms (by linarith [abs_nonneg s]))
    rw [hde]
    calc |(pA - x) + ((1 - pA) * theta1 - pA * theta2) / (N : ℝ)|
        ≤ |pA - x| + |((1 - pA) * theta1 - pA * theta2) / (N : ℝ)| := abs_add_le _ _
      _ ≤ 2 * |s| / ((N : ℝ) - 2 * |s|) + (theta1 + theta2) / ((N : ℝ) - 2 * |s|) :=
          add_le_add hpa_le hmut_le
      _ = (2 * |s| + theta1 + theta2) / ((N : ℝ) - 2 * |s|) := by ring
  have h12 : |1 - 2 * x| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hx.1, hx.2]
  have hdiv : (moranSMUpRaw s theta1 theta2 N x + moranSMDownRaw s theta1 theta2 N x) / 4 -
      x * (1 - x) / 2 =
      (1 - 2 * x) * (moranSMNewbornProb s theta1 theta2 N x - x) / 4 := by
    linarith [hq]
  rw [hdiv, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_mul]
  calc |1 - 2 * x| * |moranSMNewbornProb s theta1 theta2 N x - x| / 4
      ≤ 1 * ((2 * |s| + theta1 + theta2) / ((N : ℝ) - 2 * |s|)) / 4 := by
        gcongr
    _ = (2 * |s| + theta1 + theta2) / (4 * ((N : ℝ) - 2 * |s|)) := by
        rw [one_mul, div_div, mul_comm _ 4]

end Rhone.Diffusion
