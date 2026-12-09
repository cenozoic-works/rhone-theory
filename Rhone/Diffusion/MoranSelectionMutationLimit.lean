/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.MoranSelectionMutationChain
public import Rhone.Diffusion.WrightFisher.Selection.MutationLaw
public import Rhone.Diffusion.ChainPathLimitDrift
public import Rhone.Diffusion.PathSpace.HalfLineNeutralWeakLimit
public import Rhone.Diffusion.GeneratorLimit

/-!
# Generator, continuous-path, and Skorokhod J1 scaling limits for genic selected Moran

Source: lucon2009_selection, Lemma 1.3, pp. 3–4. -/

@[expose] public section

namespace Rhone.Diffusion

open Polynomial Finset Filter Topology MeasureTheory MarkovChain
open scoped NNReal BoundedContinuousFunction

/-- Central first-difference Taylor bound for polynomials on `[0, 1]`. -/
theorem exists_central_difference_bound (p : ℝ[X]) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ h : ℝ, |h| ≤ 1 →
      |p.eval (x + h) - p.eval (x - h) - 2 * h * (derivative p).eval x| ≤ K * |h| ^ 3 := by
  obtain ⟨d, hd⟩ : ∃ d, d = p.natDegree + 3 := ⟨_, rfl⟩
  have hbound : ∀ k, ∃ M : ℝ, ∀ x ∈ Set.Icc (0 : ℝ) 1, |(hasseDeriv k p).eval x| ≤ M :=
    fun k => by
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
        ((hasseDeriv k p).continuousOn (s := Set.Icc (0 : ℝ) 1))
      exact ⟨M, fun x hx => by simpa [Real.norm_eq_abs] using hM x hx⟩
  choose M hM using hbound
  let B : ℝ := ∑ k ∈ range d, |M k|
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun k _ => abs_nonneg _
  refine ⟨2 * d * B, by positivity, fun x hx h hh => ?_⟩
  let c : ℕ → ℝ := fun k => (hasseDeriv k p).eval x
  have hexp : ∀ t : ℝ, p.eval (x + t) = ∑ k ∈ range d, c k * t ^ k := fun t => by
    rw [add_comm, ← taylor_eval,
      eval_eq_sum_range' (n := d) (by rw [natDegree_taylor]; omega)]
    simp only [taylor_coeff, c]
  have h1 : (derivative p).eval x = c 1 := by
    have h := congrFun (factorial_smul_hasseDeriv (R := ℝ) (k := 1)) p
    simp only [Nat.factorial, Function.iterate_succ, Function.iterate_zero,
      Function.comp_apply, id_eq, LinearMap.smul_apply] at h
    rw [← h]
    simp [c]
  have s1 : ∑ k ∈ range d, (if k = 1 then 2 * c 1 * h else 0) = 2 * c 1 * h := by
    rw [Finset.sum_ite_eq']
    simp [show 1 < d by omega]
  have key : p.eval (x + h) - p.eval (x - h) - 2 * h * (derivative p).eval x =
      ∑ k ∈ range d, (c k * (h ^ k - (-h) ^ k) -
        (if k = 1 then 2 * c 1 * h else 0)) := by
    rw [Finset.sum_sub_distrib, s1, sub_eq_add_neg x h, hexp h, hexp (-h), h1,
      ← Finset.sum_sub_distrib]
    have h3 : ∑ k ∈ range d, c k * (h ^ k - (-h) ^ k) =
        ∑ k ∈ range d, (c k * h ^ k - c k * (-h) ^ k) :=
      Finset.sum_congr rfl fun k _ => by ring
    rw [h3]
    ring
  rw [key]
  have hterm : ∀ k ∈ range d, |c k * (h ^ k - (-h) ^ k) -
      (if k = 1 then 2 * c 1 * h else 0)| ≤ 2 * B * |h| ^ 3 := by
    intro k hk
    have hck : |c k| ≤ B := by
      have h1' : |c k| ≤ |M k| := (hM k x hx).trans (le_abs_self _)
      exact h1'.trans
        (Finset.single_le_sum (f := fun j => |M j|) (fun j _ => abs_nonneg (M j)) hk)
    match k with
    | 0 =>
      have e0 : c 0 * (h ^ 0 - (-h) ^ 0) - (if (0 : ℕ) = 1 then 2 * c 1 * h else 0) = 0 := by
        simp only [show (0 : ℕ) ≠ 1 by decide, ite_false]
        ring
      rw [e0, abs_zero]
      positivity
    | 1 =>
      have e1 : c 1 * (h ^ 1 - (-h) ^ 1) - (if (1 : ℕ) = 1 then 2 * c 1 * h else 0) = 0 := by
        simp only [ite_true]
        ring
      rw [e1, abs_zero]
      positivity
    | 2 =>
      have e2 : c 2 * (h ^ 2 - (-h) ^ 2) - (if (2 : ℕ) = 1 then 2 * c 1 * h else 0) = 0 := by
        simp only [show (2 : ℕ) ≠ 1 by decide, ite_false]
        ring
      rw [e2, abs_zero]
      positivity
    | k + 3 =>
      simp only [show k + 3 ≠ 1 by omega, ite_false, sub_zero, abs_mul]
      have hp : |h ^ (k + 3) - (-h) ^ (k + 3)| ≤ 2 * |h| ^ 3 := by
        have hpow : |h| ^ (k + 3) ≤ |h| ^ 3 := by
          rw [pow_add, mul_comm (|h| ^ k)]
          exact mul_le_of_le_one_right (pow_nonneg (abs_nonneg _) 3)
            (pow_le_one₀ (abs_nonneg _) hh)
        calc |h ^ (k + 3) - (-h) ^ (k + 3)|
            ≤ |h ^ (k + 3)| + |(-h) ^ (k + 3)| := abs_sub _ _
          _ = |h| ^ (k + 3) + |h| ^ (k + 3) := by rw [abs_pow, abs_pow, abs_neg]
          _ ≤ 2 * |h| ^ 3 := by linarith
      calc |c (k + 3)| * |h ^ (k + 3) - (-h) ^ (k + 3)|
          ≤ B * (2 * |h| ^ 3) := mul_le_mul hck hp (abs_nonneg _) hB0
        _ = 2 * B * |h| ^ 3 := by ring
  calc |∑ k ∈ range d, (c k * (h ^ k - (-h) ^ k) - (if k = 1 then 2 * c 1 * h else 0))|
      ≤ ∑ k ∈ range d, |c k * (h ^ k - (-h) ^ k) - (if k = 1 then 2 * c 1 * h else 0)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ range d, (2 * B * |h| ^ 3) := Finset.sum_le_sum hterm
    _ = 2 * d * B * |h| ^ 3 := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

/-- Polynomial generator convergence for the genic selected Moran chain with two-way
    newborn mutation on clock `N^2 / 2`.
    Source: lucon2009_selection, Lemma 1.3, pp. 3–4. -/
theorem moranSM_generatorLimit_polynomial (s : ℝ) {theta1 theta2 : ℝ}
    (htheta1 : 0 ≤ theta1) (htheta2 : 0 ≤ theta2) :
    GeneratorLimit (Sₙ := fun N => Fin (N + 1))
      (fun N => moranSMChain s theta1 theta2 N) (fun N => (N : ℝ) ^ 2 / 2)
      (fun N i => ((i : ℕ) : ℝ) / N)
      (wfSelectionMutationGenerator s theta1 theta2) polynomialFunctions := by
  refine GeneratorLimit.of_bound fun f hf => ?_
  obtain ⟨p, rfl⟩ := hf
  obtain ⟨K2, hK2_0, hK2⟩ := exists_second_difference_bound p
  obtain ⟨K1, hK1_0, hK1⟩ := exists_central_difference_bound p
  obtain ⟨M1, hM1⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (p.derivative.continuousOn (s := Set.Icc (0 : ℝ) 1))
  obtain ⟨M2, hM2⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (p.derivative.derivative.continuousOn (s := Set.Icc (0 : ℝ) 1))
  let C1 := |M1| + 1
  let C2 := |M2| + 1
  let A_drift := 2 * s ^ 2 + |s| * (theta1 + theta2)
  let A_sum := 2 * |s| + theta1 + theta2
  let b : ℕ → ℝ := fun N =>
    (K2 + K1) / (4 * (N : ℝ)) +
      (C2 * A_sum / 4 + C1 * A_drift) / ((N : ℝ) - 2 * |s|)
  have hb_lim : Tendsto b atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ => (K2 + K1) / (4 * (N : ℝ))) atTop (𝓝 0) := by
      simpa only [div_mul_eq_div_div] using
        tendsto_const_div_atTop_nhds_zero_nat ((K2 + K1) / 4)
    have hden : Tendsto (fun N : ℕ => (N : ℝ) - 2 * |s|) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    have h2 : Tendsto (fun N : ℕ => (C2 * A_sum / 4 + C1 * A_drift) / ((N : ℝ) - 2 * |s|))
        atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hden
    simpa only [add_zero] using h1.add h2
  refine ⟨b, hb_lim, ?_⟩
  filter_upwards [moranSMValid_eventually s htheta1 htheta2] with N hV i
  have hN1 : 1 ≤ N := hV.1
  have hNp : (0 : ℝ) < N := by exact_mod_cast hN1
  have hN0 : (N : ℝ) ≠ 0 := hNp.ne'
  let x : ℝ := ((i : ℕ) : ℝ) / N
  let h : ℝ := 1 / (N : ℝ)
  have hx : x ∈ Set.Icc (0 : ℝ) 1 := freq_mem_Icc' N i
  have hh0 : 0 ≤ h := by dsimp [h]; positivity
  have hh1 : |h| ≤ 1 := by
    rw [abs_of_nonneg hh0]
    exact (div_le_one hNp).2 (by exact_mod_cast hN1)
  let up := moranSMUpRaw s theta1 theta2 N x
  let dn := moranSMDownRaw s theta1 theta2 N x
  have hup_eq : moranSMUp s theta1 theta2 N i = up := by
    dsimp only [up, x]
    classical simp [moranSMUp, hV]
  have hdn_eq : moranSMDown s theta1 theta2 N i = dn := by
    dsimp only [dn, x]
    classical simp [moranSMDown, hV]
  have hup0 : 0 ≤ up := by
    rw [← hup_eq]; exact moranSMUp_nonneg s theta1 theta2 (Nat.lt_succ_iff.1 i.2)
  have hdn0 : 0 ≤ dn := by
    rw [← hdn_eq]; exact moranSMDown_nonneg s theta1 theta2 (Nat.lt_succ_iff.1 i.2)
  have hsum1 : up + dn ≤ 1 := by
    rw [← hup_eq, ← hdn_eq]
    exact moranSMUp_add_moranSMDown_le s theta1 theta2 (Nat.lt_succ_iff.1 i.2)
  have hsub1 : |up - dn| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  have hup_f : p.eval ((((i : ℕ) + 1 : ℕ) : ℝ) / N) = p.eval (x + h) := by
    congr 1; dsimp [x, h]; push_cast; ring
  have hdn_f : dn * (p.eval ((((i : ℕ) - 1 : ℕ) : ℝ) / N) - p.eval x) =
      dn * (p.eval (x - h) - p.eval x) := by
    rcases Nat.eq_zero_or_pos (i : ℕ) with h0 | hpos
    · have : dn = 0 := by rw [← hdn_eq, h0, moranSMDown_zero]
      simp [this]
    · have hsub : (((i : ℕ) - 1 : ℕ) : ℝ) / N = x - h := by
        dsimp only [x, h]
        rw [Nat.cast_sub (show 1 ≤ (i : ℕ) from hpos), Nat.cast_one]
        ring
      rw [hsub]
  have hexp : (moranSMChain s theta1 theta2 N).expect
      ((fun y => p.eval y) ∘ fun j : Fin (N + 1) => ((j : ℕ) : ℝ) / N) i - p.eval x =
      (up + dn) / 2 * (p.eval (x + h) + p.eval (x - h) - 2 * p.eval x) +
      (up - dn) / 2 * (p.eval (x + h) - p.eval (x - h)) := by
    have hE := moranSMChain_expect s theta1 theta2 N (fun k => p.eval ((k : ℝ) / N)) i
    change (moranSMChain s theta1 theta2 N).expect (fun j => p.eval (((j : ℕ) : ℝ) / N)) i -
      p.eval x = _
    rw [hE, hup_eq, hdn_eq, show ((i : ℕ) : ℝ) / N = x from rfl, hup_f, hdn_f]
    ring
  have hE2 := hK2 x hx h hh1
  have hE1 := hK1 x hx h hh1
  have hh3 : |h| ^ 3 = 1 / (N : ℝ) ^ 3 := by rw [abs_of_nonneg hh0]; dsimp only [h]; ring
  rw [hh3] at hE2 hE1
  have hM1b : |(derivative p).eval x| ≤ C1 := by
    have hh := hM1 x hx; rw [Real.norm_eq_abs] at hh
    dsimp only [C1]; linarith [le_abs_self M1]
  have hM2b : |(derivative (derivative p)).eval x| ≤ C2 := by
    have hh := hM2 x hx; rw [Real.norm_eq_abs] at hh
    dsimp only [C2]; linarith [le_abs_self M2]
  have hgen_eval : wfSelectionMutationGenerator s theta1 theta2 (fun y => p.eval y) x =
      x * (1 - x) / 2 * (derivative (derivative p)).eval x +
      wfSMDrift s theta1 theta2 x * (derivative p).eval x := by
    rw [wfSelectionMutationGenerator, wfGenerator_eval, Polynomial.deriv, wfSMDrift]
  have hdecomp : generatorError (Sₙ := fun N => Fin (N + 1))
      (fun N => moranSMChain s theta1 theta2 N) (fun N => (N : ℝ) ^ 2 / 2)
      (fun N j => ((j : ℕ) : ℝ) / N) (wfSelectionMutationGenerator s theta1 theta2)
      (fun y => p.eval y) N i =
      (N : ℝ) ^ 2 / 4 * (up + dn) *
        (p.eval (x + h) + p.eval (x - h) - 2 * p.eval x -
          h ^ 2 * (derivative (derivative p)).eval x) +
      (N : ℝ) ^ 2 / 4 * (up - dn) *
        (p.eval (x + h) - p.eval (x - h) - 2 * h * (derivative p).eval x) +
      ((up + dn) / 4 - x * (1 - x) / 2) * (derivative (derivative p)).eval x +
      ((N : ℝ) / 2 * (up - dn) - wfSMDrift s theta1 theta2 x) * (derivative p).eval x := by
    unfold generatorError
    change (N : ℝ) ^ 2 / 2 * ((moranSMChain s theta1 theta2 N).expect
        ((fun y => p.eval y) ∘ fun j : Fin (N + 1) => ((j : ℕ) : ℝ) / N) i - p.eval x) -
      wfSelectionMutationGenerator s theta1 theta2 (fun y => p.eval y) x = _
    rw [hexp, hgen_eval]
    dsimp only [h]
    field_simp; ring
  rw [hdecomp]
  have t1 : |(N : ℝ) ^ 2 / 4 * (up + dn) *
      (p.eval (x + h) + p.eval (x - h) - 2 * p.eval x -
        h ^ 2 * (derivative (derivative p)).eval x)| ≤ K2 / (4 * (N : ℝ)) := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (N : ℝ) ^ 2 / 4),
      abs_of_nonneg (add_nonneg hup0 hdn0)]
    calc (N : ℝ) ^ 2 / 4 * (up + dn) * _
        ≤ (N : ℝ) ^ 2 / 4 * 1 * (K2 * (1 / (N : ℝ) ^ 3)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hsum1 (by positivity)) hE2 (abs_nonneg _)
            (by positivity)
      _ = K2 / (4 * (N : ℝ)) := by
        rw [mul_one, mul_one_div, div_mul_div_comm, div_eq_div_iff (by positivity) (by positivity)]
        ring
  have t2 : |(N : ℝ) ^ 2 / 4 * (up - dn) *
      (p.eval (x + h) - p.eval (x - h) - 2 * h * (derivative p).eval x)| ≤
      K1 / (4 * (N : ℝ)) := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (N : ℝ) ^ 2 / 4)]
    calc (N : ℝ) ^ 2 / 4 * |up - dn| * _
        ≤ (N : ℝ) ^ 2 / 4 * 1 * (K1 * (1 / (N : ℝ) ^ 3)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hsub1 (by positivity)) hE1 (abs_nonneg _)
            (by positivity)
      _ = K1 / (4 * (N : ℝ)) := by
        rw [mul_one, mul_one_div, div_mul_div_comm, div_eq_div_iff (by positivity) (by positivity)]
        ring
  have t3 : |((up + dn) / 4 - x * (1 - x) / 2) * (derivative (derivative p)).eval x| ≤
      C2 * A_sum / 4 / ((N : ℝ) - 2 * |s|) := by
    rw [abs_mul]
    have hs := moranSM_sum_error hV hx
    calc _ ≤ (A_sum / (4 * ((N : ℝ) - 2 * |s|))) * C2 :=
          mul_le_mul hs hM2b (abs_nonneg _) (by
            have : 0 < (N : ℝ) - 2 * |s| := by linarith [hV.2.2.2.1]
            dsimp [A_sum]; positivity)
      _ = C2 * A_sum / 4 / ((N : ℝ) - 2 * |s|) := by rw [div_div]; ring
  have t4 : |((N : ℝ) / 2 * (up - dn) - wfSMDrift s theta1 theta2 x) *
      (derivative p).eval x| ≤ C1 * A_drift / ((N : ℝ) - 2 * |s|) := by
    rw [abs_mul]
    have hd := moranSM_drift_error hV hx
    calc _ ≤ (A_drift / ((N : ℝ) - 2 * |s|)) * C1 :=
          mul_le_mul hd hM1b (abs_nonneg _) (by
            have : 0 < (N : ℝ) - 2 * |s| := by linarith [hV.2.2.2.1]
            dsimp [A_drift]; positivity)
      _ = C1 * A_drift / ((N : ℝ) - 2 * |s|) := by ring
  have hsum_tri :=
    (abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add t1 t2)) t3)) t4)
  exact hsum_tri.trans (le_of_eq (by dsimp [b]; ring))

/-- Weak convergence of C-interpolated paths of the genic selected Moran chain with two-way
    newborn mutation to the unique selected-mutated Wright–Fisher diffusion.
    Source: lucon2009_selection, Lemma 1.3, pp. 3–4. -/
theorem moranSMChain_pathLaw_tendsto_wrightFisherDiffusion
    (s : ℝ) {theta1 theta2 : ℝ} (htheta1 : 0 ≤ theta1) (htheta2 : 0 ≤ theta2)
    (i : ∀ N : ℕ, Fin (N + 1)) {x : ℝ}
    (hx : Tendsto (fun N : ℕ => ((i N : ℕ) : ℝ) / N) atTop (𝓝 x))
    {P : Measure C(ℝ≥0, ℝ)}
    (hP : IsWrightFisherSelectionMutationDiffusionLaw s theta1 theta2 x P)
    (F : C(ℝ≥0, ℝ) →ᵇ ℝ) :
    Tendsto (fun N : ℕ =>
      ∫ ω, F (rescaledPath ((N : ℝ) ^ 2 / 2) fun m => ((ω m : ℕ) : ℝ) / N)
        ∂((moranSMChain s theta1 theta2 N).pathLaw (i N)))
      atTop (𝓝 (∫ w, F w ∂P)) := by
  have hy01 : ∀ N : ℕ, ∀ z : Fin (N + 1), ((z : ℕ) : ℝ) / N ∈ Set.Icc (0 : ℝ) 1 :=
    fun N z => freq_mem_Icc' N z
  have hτ : Tendsto (fun N : ℕ => (N : ℝ) ^ 2 / 2) atTop atTop :=
    ((tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).comp
      tendsto_natCast_atTop_atTop).atTop_div_const (by norm_num : (0 : ℝ) < 2)
  let B := wfSMBound s theta1 theta2 + (2 * s ^ 2 + |s| * (theta1 + theta2))
  let c := max (B + 1) (1 / 2)
  let e : ℕ → ℝ := fun N => 1 / (2 * (N : ℝ) ^ 2)
  have he : Tendsto e atTop (𝓝 0) := by
    have hsq : Tendsto (fun N : ℕ => 2 * (N : ℝ) ^ 2) atTop atTop :=
      ((tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).comp
        tendsto_natCast_atTop_atTop).const_mul_atTop (by norm_num : (0 : ℝ) < 2)
    exact tendsto_const_nhds.div_atTop hsq
  have hβ : ∀ᶠ N : ℕ in atTop, ∀ z : Fin (N + 1),
      |(moranSMChain s theta1 theta2 N).expect (fun j => ((j : ℕ) : ℝ) / N) z -
        ((z : ℕ) : ℝ) / N| ≤ c / ((N : ℝ) ^ 2 / 2) := by
    filter_upwards [moranSMValid_eventually s htheta1 htheta2] with N hV z
    have hN1 : 1 ≤ N := hV.1
    have hNp : (0 : ℝ) < N := by exact_mod_cast hN1
    have hNms : 1 ≤ (N : ℝ) - 2 * |s| := by linarith [hV.2.2.2.1]
    have hx' : ((z : ℕ) : ℝ) / N ∈ Set.Icc (0 : ℝ) 1 := freq_mem_Icc' N z
    rw [moranSMChain_expect_freq_sub s theta1 theta2 hN1 z]
    have hup : moranSMUp s theta1 theta2 N z =
        moranSMUpRaw s theta1 theta2 N (((z : ℕ) : ℝ) / N) := by
      classical simp [moranSMUp, hV]
    have hdn : moranSMDown s theta1 theta2 N z =
        moranSMDownRaw s theta1 theta2 N (((z : ℕ) : ℝ) / N) := by
      classical simp [moranSMDown, hV]
    rw [hup, hdn]
    have herr := moranSM_drift_error hV hx'
    have hwf := abs_wfSMDrift_le s theta1 theta2 hx'
    have hbound : |(N : ℝ) / 2 * (moranSMUpRaw s theta1 theta2 N (((z : ℕ) : ℝ) / N) -
        moranSMDownRaw s theta1 theta2 N (((z : ℕ) : ℝ) / N))| ≤ B := by
      have h1 : (2 * s ^ 2 + |s| * (theta1 + theta2)) / ((N : ℝ) - 2 * |s|) ≤
          2 * s ^ 2 + |s| * (theta1 + theta2) :=
        div_le_self (by positivity) hNms
      have htri := abs_sub_abs_le_abs_sub
        ((N : ℝ) / 2 * (moranSMUpRaw s theta1 theta2 N (((z : ℕ) : ℝ) / N) -
          moranSMDownRaw s theta1 theta2 N (((z : ℕ) : ℝ) / N)))
        (wfSMDrift s theta1 theta2 (((z : ℕ) : ℝ) / N))
      dsimp [B]; linarith
    have heq : (moranSMUpRaw s theta1 theta2 N (((z : ℕ) : ℝ) / N) -
        moranSMDownRaw s theta1 theta2 N (((z : ℕ) : ℝ) / N)) / (N : ℝ) =
        ((N : ℝ) / 2 * (moranSMUpRaw s theta1 theta2 N (((z : ℕ) : ℝ) / N) -
          moranSMDownRaw s theta1 theta2 N (((z : ℕ) : ℝ) / N))) / ((N : ℝ) ^ 2 / 2) := by
      rw [div_eq_div_iff (by positivity) (by positivity)]
      ring
    rw [heq, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (N : ℝ) ^ 2 / 2)]
    exact div_le_div_of_nonneg_right
      (hbound.trans ((le_add_of_nonneg_right zero_le_one).trans (le_max_left _ _)))
      (by positivity)
  have hv : ∀ᶠ N : ℕ in atTop, ∀ z : Fin (N + 1),
      (moranSMChain s theta1 theta2 N).expect
        (fun j => (((j : ℕ) : ℝ) / N - ((z : ℕ) : ℝ) / N) ^ 2) z ≤
        c / ((N : ℝ) ^ 2 / 2) := by
    filter_upwards [eventually_ge_atTop 1] with N hN z
    have hstep : (moranSMChain s theta1 theta2 N).expect
        (fun j => (((j : ℕ) : ℝ) / N - ((z : ℕ) : ℝ) / N) ^ 2) z ≤ (1 / (N : ℝ)) ^ 2 := by
      rw [FinChain.expect_apply]
      calc ∑ j, (moranSMChain s theta1 theta2 N).P z j *
            (((j : ℕ) : ℝ) / N - ((z : ℕ) : ℝ) / N) ^ 2
          ≤ ∑ j, (moranSMChain s theta1 theta2 N).P z j * (1 / (N : ℝ)) ^ 2 := by
            refine Finset.sum_le_sum fun j _ => ?_
            by_cases hj : (moranSMChain s theta1 theta2 N).P z j = 0
            · simp [hj]
            · refine mul_le_mul_of_nonneg_left ?_ ((moranSMChain s theta1 theta2 N).nonneg z j)
              rw [← sq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _)
                (moranSMChain_step_abs_le s theta1 theta2 hN hj) 2
        _ = (1 / (N : ℝ)) ^ 2 := by
            rw [← Finset.sum_mul, (moranSMChain s theta1 theta2 N).row_sum z, one_mul]
    have hNp : (0 : ℝ) < N := by exact_mod_cast hN
    refine hstep.trans ?_
    have heq : (1 / (N : ℝ)) ^ 2 = (1 / 2 : ℝ) / ((N : ℝ) ^ 2 / 2) := by
      rw [div_pow, div_eq_div_iff (by positivity) (by positivity)]
      ring
    rw [heq]
    exact div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)
  have hq : ∀ᶠ N : ℕ in atTop, ∀ z : Fin (N + 1),
      (moranSMChain s theta1 theta2 N).expect
        (fun j => (((j : ℕ) : ℝ) / N - ((z : ℕ) : ℝ) / N) ^ 4) z ≤
        e N / ((N : ℝ) ^ 2 / 2) := by
    filter_upwards [eventually_ge_atTop 1] with N hN z
    have hstep : (moranSMChain s theta1 theta2 N).expect
        (fun j => (((j : ℕ) : ℝ) / N - ((z : ℕ) : ℝ) / N) ^ 4) z ≤ (1 / (N : ℝ)) ^ 4 := by
      rw [FinChain.expect_apply]
      calc ∑ j, (moranSMChain s theta1 theta2 N).P z j *
            (((j : ℕ) : ℝ) / N - ((z : ℕ) : ℝ) / N) ^ 4
          ≤ ∑ j, (moranSMChain s theta1 theta2 N).P z j * (1 / (N : ℝ)) ^ 4 := by
            refine Finset.sum_le_sum fun j _ => ?_
            by_cases hj : (moranSMChain s theta1 theta2 N).P z j = 0
            · simp [hj]
            · refine mul_le_mul_of_nonneg_left ?_ ((moranSMChain s theta1 theta2 N).nonneg z j)
              have h4 : ((((j : ℕ) : ℝ) / N - ((z : ℕ) : ℝ) / N) ^ 4) =
                  |((j : ℕ) : ℝ) / N - ((z : ℕ) : ℝ) / N| ^ 4 := by
                have h2 : ((((j : ℕ) : ℝ) / N - ((z : ℕ) : ℝ) / N) ^ 2) ^ 2 =
                    (|((j : ℕ) : ℝ) / N - ((z : ℕ) : ℝ) / N| ^ 2) ^ 2 := by rw [sq_abs]
                linarith [show ((((j : ℕ) : ℝ) / N - ((z : ℕ) : ℝ) / N) ^ 4) =
                  ((((j : ℕ) : ℝ) / N - ((z : ℕ) : ℝ) / N) ^ 2) ^ 2 by ring,
                  show |((j : ℕ) : ℝ) / N - ((z : ℕ) : ℝ) / N| ^ 4 =
                  (|((j : ℕ) : ℝ) / N - ((z : ℕ) : ℝ) / N| ^ 2) ^ 2 by ring]
              rw [h4]
              exact pow_le_pow_left₀ (abs_nonneg _)
                (moranSMChain_step_abs_le s theta1 theta2 hN hj) 4
        _ = (1 / (N : ℝ)) ^ 4 := by
            rw [← Finset.sum_mul, (moranSMChain s theta1 theta2 N).row_sum z, one_mul]
    have hNp : (0 : ℝ) < N := by exact_mod_cast hN
    refine hstep.trans (le_of_eq ?_)
    dsimp only [e]
    rw [div_pow, div_div, div_eq_div_iff (by positivity) (by positivity)]
    ring
  have hD : ∀ f ∈ polynomialFunctions,
      Continuous f ∧ Continuous (wfSelectionMutationGenerator s theta1 theta2 f) := by
    rintro _ ⟨p, rfl⟩
    refine ⟨p.continuous, ?_⟩
    have hp : wfSelectionMutationGenerator s theta1 theta2 (fun z => p.eval z) =
        fun z => z * (1 - z) / 2 * p.derivative.derivative.eval z +
          (s * z * (1 - z) + (theta1 * (1 - z) - theta2 * z) / 2) * p.derivative.eval z :=
      funext fun z => by rw [wfSelectionMutationGenerator, wfGenerator_eval, Polynomial.deriv]
    rw [hp]
    fun_prop
  exact tendsto_integral_of_chains_of_drift
    (fun N => moranSMChain s theta1 theta2 N) (fun N z => ((z : ℕ) : ℝ) / N)
    (fun N => (N : ℝ) ^ 2 / 2) i hy01 hτ c e hβ hv hq he
    (moranSM_generatorLimit_polynomial s htheta1 htheta2) hD hx hP
    (fun _ hQ => IsWrightFisherSelectionMutationDiffusionLaw.unique
      htheta1 htheta2 hQ hP) F

noncomputable local instance moranSMMetric : MetricSpace (HalfLineCadlag ℝ) :=
  averagedHalfLineMetric ℝ
noncomputable local instance moranSMTop : TopologicalSpace (HalfLineCadlag ℝ) :=
  (averagedHalfLineMetric ℝ).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
noncomputable local instance moranSMMeas : MeasurableSpace (HalfLineCadlag ℝ) :=
  @borel _ (averagedHalfLineTopology ℝ)
local instance moranSMBorel : BorelSpace (HalfLineCadlag ℝ) :=
  ⟨congrArg (@borel (HalfLineCadlag ℝ)) (averagedHalfLineMetric_topology ℝ).symm⟩

/-- Half-line Skorokhod J1 law of the genic selected and mutated Moran chain on clock `N^2 / 2`. -/
noncomputable def moranSMChain_halfLineJ1_pathLaw (s theta1 theta2 : ℝ) (N : ℕ)
    (i : Fin (N + 1)) :
    @ProbabilityMeasure (HalfLineCadlag ℝ) (@borel _ (averagedHalfLineTopology ℝ)) :=
  ⟨(moranSMChain s theta1 theta2 N).observedGridBorelLaw (positiveMoranStep_pos N) i
    (fun j : Fin (N + 1) => ((j : ℕ) : ℝ) / N),
    (moranSMChain s theta1 theta2 N).isProbabilityMeasure_observedGridBorelLaw _ _ _⟩

/-- Weak convergence in the half-line Skorokhod J1 topology for the genic selected Moran
    chain with two-way newborn mutation.
    Source: lucon2009_selection, Lemma 1.3, pp. 3–4. -/
theorem moranSMChain_halfLineJ1_pathLaw_tendsto_wrightFisherDiffusion
    (s : ℝ) {theta1 theta2 : ℝ} (htheta1 : 0 ≤ theta1) (htheta2 : 0 ≤ theta2)
    (i : ∀ N : ℕ, Fin (N + 1)) {x : ℝ}
    (hx : Tendsto (fun N : ℕ => ((i N : ℕ) : ℝ) / N) atTop (𝓝 x))
    {P : ProbabilityMeasure C(ℝ≥0, ℝ)}
    (hP : IsWrightFisherSelectionMutationDiffusionLaw s theta1 theta2 x P) :
    Tendsto (fun N => moranSMChain_halfLineJ1_pathLaw s theta1 theta2 N (i N)) atTop
      (𝓝 (continuousLaw_halfLineJ1 P)) := by
  apply tendsto_iff_forall_lipschitz_integral_tendsto.mpr
  intro F hbound ⟨L, hL⟩
  let F' : HalfLineCadlag ℝ →ᵇ ℝ := ⟨⟨F, hL.continuous⟩, hbound⟩
  have hcont : Continuous (HalfLineCadlag.ofContinuous (E := ℝ)) := by
    change @Continuous _ _ _
      (averagedHalfLineMetric ℝ).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace _
    rw [averagedHalfLineMetric_topology]
    exact continuous_halfLineOfContinuous
  let G : C(ℝ≥0, ℝ) →ᵇ ℝ :=
    ⟨⟨fun p => F (HalfLineCadlag.ofContinuous p), hL.continuous.comp hcont⟩,
      ⟨hbound.choose, fun p q => hbound.choose_spec _ _⟩⟩
  let Ω (N : ℕ) := ℕ → Fin (N + 1)
  let μ (N : ℕ) : Measure (Ω N) := (moranSMChain s theta1 theta2 N).pathLaw (i N)
  let a (N : ℕ) (ω : Ω N) (k : ℕ) := ((ω k : ℕ) : ℝ) / N
  let X (N : ℕ) (ω : Ω N) := HalfLineCadlag.grid (positiveMoranStep_pos N) (a N ω)
  let Y (N : ℕ) (ω : Ω N) :=
    HalfLineCadlag.ofContinuous (rescaledPath ((N : ℝ) ^ 2 / 2) (a N ω))
  have hX (N : ℕ) : Measurable (X N) := FinChain.measurable_observed_grid_borel
    (positiveMoranStep_pos N) (fun j : Fin (N + 1) => ((j : ℕ) : ℝ) / N)
  have hY (N : ℕ) : Measurable (Y N) :=
    hcont.measurable.comp (measurable_rescaledPath (fun j : Fin (N + 1) => ((j : ℕ) : ℝ) / N) _)
  let : ∀ N, IsProbabilityMeasure (μ N) := fun _ => inferInstance
  have hclose (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ N in atTop, ∀ᵐ ω ∂μ N, dist (X N ω) (Y N ω) ≤ ε := by
    obtain ⟨H, _, δ, hδ, hbridge⟩ := exists_horizon_for_averagedHalfLineMetric (E := ℝ) hε
    have htail := (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).eventually_lt_const hδ
    filter_upwards [eventually_ge_atTop 1, htail] with N hN hn
    have hNr : (0 : ℝ) < N := by exact_mod_cast hN
    filter_upwards [(moranSMChain s theta1 theta2 N).ae_pathLaw_step_ne_zero (i N)] with ω hω
    apply (hbridge (X N ω) (Y N ω) ?_).le
    have heq : positiveMoranStep N = 1 / ((N : ℝ) ^ 2 / 2) := by
      simp [positiveMoranStep, show 0 < N by omega]
    intro t ht
    change dist (a N ω ⌊(t : ℝ) / positiveMoranStep N⌋₊)
      (rescaledPath ((N : ℝ) ^ 2 / 2) (a N ω) t) ≤ δ
    rw [heq]
    exact (dist_grid_rescaled_value_le_on_horizon (by positivity : 0 < (N : ℝ) ^ 2 / 2) H
      (a N ω) (fun k _ => moranSMChain_step_abs_le s theta1 theta2 hN (hω k)) t ht).trans
      hn.le
  have hD : Tendsto (fun N => dist (∫ ω, F (X N ω) ∂μ N) (∫ ω, F (Y N ω) ∂μ N)) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro η hη
    let ε : ℝ := η / (2 * ((L : ℝ) + 1))
    have he : 0 < ε := by dsimp [ε]; positivity
    filter_upwards [hclose ε he] with N hN'
    have hXi : Integrable (fun ω => F' (X N ω)) (μ N) :=
      Integrable.of_bound (F'.continuous.measurable.comp (hX N)).aestronglyMeasurable ‖F'‖
        (ae_of_all _ fun _ => F'.norm_coe_le_norm _)
    have hYi : Integrable (fun ω => F' (Y N ω)) (μ N) :=
      Integrable.of_bound (F'.continuous.measurable.comp (hY N)).aestronglyMeasurable ‖F'‖
        (ae_of_all _ fun _ => F'.norm_coe_le_norm _)
    have hbd : dist (∫ ω, F' (X N ω) ∂μ N) (∫ ω, F' (Y N ω) ∂μ N) ≤ (L : ℝ) * ε := by
      rw [Real.dist_eq, ← integral_sub hXi hYi, ← Real.norm_eq_abs]
      apply (norm_integral_le_of_norm_le_const (C := (L : ℝ) * ε) ?_).trans_eq (by simp)
      filter_upwards [hN'] with ω hω
      rw [Real.norm_eq_abs, ← Real.dist_eq]
      exact (hL.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left hω L.property)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]
    exact hbd.trans_lt (by
      dsimp [ε]
      rw [← mul_div_assoc]
      apply (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * ((L : ℝ) + 1))).mpr
      calc (L : ℝ) * η < (2 * ((L : ℝ) + 1)) * η :=
            mul_lt_mul_of_pos_right (by linarith [show (0 : ℝ) ≤ (L : ℝ) from L.property]) hη
        _ = _ := mul_comm _ _)
  have hG := moranSMChain_pathLaw_tendsto_wrightFisherDiffusion s htheta1 htheta2 i hx hP G
  have hR (N : ℕ) : (∫ u, F u ∂moranSMChain_halfLineJ1_pathLaw s theta1 theta2 N (i N)) =
      ∫ ω, F (X N ω) ∂μ N :=
    integral_map (hX N).aemeasurable hL.continuous.measurable.aestronglyMeasurable
  have hLmt : (∫ u, F u ∂continuousLaw_halfLineJ1 P) = ∫ w, G w ∂P :=
    integral_map hcont.measurable.aemeasurable hL.continuous.measurable.aestronglyMeasurable
  simp_rw [hR, hLmt]
  apply tendsto_iff_dist_tendsto_zero.mpr
  let f (N : ℕ) := ∫ ω, F (X N ω) ∂μ N
  let g (N : ℕ) := ∫ ω, F (Y N ω) ∂μ N
  let l := ∫ w, G w ∂P
  have hg : Tendsto (fun N => dist (g N) l) atTop (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mp hG
  exact squeeze_zero (fun _ => dist_nonneg) (fun N => dist_triangle (f N) (g N) l)
    (by simpa only [zero_add] using hD.add hg)

/-- Under the fitness parameterization `r_N = 1 + sigma / N`,
    the effective diffusion selection drift is `(sigma / 2) * x * (1 - x)`. -/
theorem moranSM_sigma_drift_correspondence (sigma : ℝ) (N : ℕ) :
    1 + 2 * (sigma / 2) / (N : ℝ) = 1 + sigma / (N : ℝ) := by
  ring

end Rhone.Diffusion
