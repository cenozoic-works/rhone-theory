/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Rhone.Diffusion.WrightFisher.Mutation.L2General
public import Rhone.Diffusion.WrightFisher.Mutation.PolynomialBalance
public import Mathlib.Data.Nat.Choose.Sum

/-!
# Alternating finite differences of actual stationary L2 autocovariance -/

@[expose] public section
namespace Rhone.Diffusion
open MeasureTheory Polynomial Filter Topology Set Probability
open scoped NNReal BoundedContinuousFunction InnerProductSpace

theorem IsWrightFisherSelectionMutationInitialLaw.mutation_L2_autocov_differences_nonneg
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {mu0 : Measure ℝ} {P : Measure C(ℝ≥0, ℝ)}
    (hP : IsWrightFisherSelectionMutationInitialLaw 0 a b mu0 P)
    (hstat : ∀ v : ℝ≥0, P.map (fun w => w v) = ProbabilityTheory.betaMeasure a b)
    (f : ℝ → ℝ) (hf : MemLp f 2 (ProbabilityTheory.betaMeasure a b))
    (s t step : ℝ≥0) (k : ℕ) :
    let m : ℝ := ∫ z, f z ∂ProbabilityTheory.betaMeasure a b
    0 ≤ ∑ i ∈ Finset.range (k + 1), (-1 : ℝ) ^ i * (Nat.choose k i : ℝ) *
      ∫ w, (f (w s) - m) * (f (w (s + t + (i : ℝ≥0) * step)) - m) ∂P := by
  intro m
  classical
  have := hP.1
  have := ProbabilityTheory.isProbabilityMeasureBeta ha hb
  let beta := ProbabilityTheory.betaMeasure a b
  have hiB (g : ℝ → ℝ) (hg : Continuous g) : Integrable g beta := by
    have hbr : beta.restrict (Icc (0 : ℝ) 1) = beta :=
      Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.2 (betaMeasure_Icc_compl a b))
    rw [← hbr]
    exact hg.continuousOn.integrableOn_compact isCompact_Icc
  let clamp : C(ℝ, Icc (0 : ℝ) 1) :=
    ⟨fun x => ⟨clampUnit x, clampUnit_mem x⟩, continuous_clampUnit.subtype_mk _⟩
  let H (q : ℝ[X]) : ℝ →ᵇ ℝ :=
    (BoundedContinuousFunction.mkOfCompact
      ⟨fun x : Icc (0 : ℝ) 1 => q.eval (x : ℝ),
        q.continuous.comp continuous_subtype_val⟩).compContinuous clamp
  have hH (q : ℝ[X]) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : H q x = q.eval x := by
    change q.eval (clampUnit x) = q.eval x
    rw [clampUnit_of_mem hx]
  have hiP (q z : ℝ[X]) (v w : ℝ≥0) :
      Integrable (fun p : C(ℝ≥0, ℝ) => q.eval (p v) * z.eval (p w)) P := by
    let qb := (H q).compContinuous ⟨fun p : C(ℝ≥0, ℝ) => p v, continuous_eval_const v⟩
    let zb := (H z).compContinuous ⟨fun p : C(ℝ≥0, ℝ) => p w, continuous_eval_const w⟩
    refine (BoundedContinuousFunction.integrable P (qb * zb)).congr ?_
    filter_upwards [hP.2.2.1] with p hp
    change H q (p v) * H z (p w) = _
    rw [hH q (hp v), hH z (hp w)]
  obtain ⟨ep, _hep0, he, hexpand⟩ := wrightFisherMutation_polynomial_spectral_evolution ha hb
  let lam : ℕ → ℝ := fun n => (n : ℝ) * ((n : ℝ) - 1 + a + b) / 2
  have hlam (n : ℕ) : 0 ≤ lam n := by
    by_cases hn : n = 0
    · simp only [hn, lam, Nat.cast_zero, zero_mul, zero_div, le_refl]
    · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
      exact div_nonneg (mul_nonneg (Nat.cast_nonneg n) (by linarith)) (by norm_num)
  have hstrict {n j : ℕ} (hnj : n < j) : lam n < lam j := by
    have hnj' : (n : ℝ) < j := by exact_mod_cast hnj
    have hj : (1 : ℝ) ≤ j := by exact_mod_cast Nat.one_le_of_lt hnj
    have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    have hp : 0 < ((j : ℝ) - n) * ((j : ℝ) + n - 1 + a + b) :=
      mul_pos (sub_pos.mpr hnj') (by linarith)
    dsimp [lam]
    nlinarith [hp]
  have hne {n j : ℕ} (hnj : n ≠ j) : lam n ≠ lam j := by
    rcases lt_or_gt_of_ne hnj with h | h
    · exact ne_of_lt (hstrict h)
    · exact ne_of_gt (hstrict h)
  have horth (n j : ℕ) (hnj : n ≠ j) :
      (∫ z, (ep n).eval z * (ep j).eval z ∂beta) = 0 :=
    wfMutationPolynomialGenerator_eigenpolynomials_orthogonal ha hb (hne hnj)
      (ep n) (ep j) (he n).2.2 (he j).2.2
  have hReg (q : ℝ[X]) (n : ℕ) (v : ℝ≥0) :
      (∫ w, q.eval (w s) * (ep n).eval (w (s + v)) ∂P) =
        Real.exp (-lam n * (v : ℝ)) * ∫ z, q.eval z * (ep n).eval z ∂beta := by
    let h : (Fin 1 → ℝ) →ᵇ ℝ := (H q).compContinuous
      ⟨fun z : Fin 1 → ℝ => z 0, continuous_apply 0⟩
    have hge (x : ℝ) (_hx : x ∈ Icc (0 : ℝ) 1) :
        wfSelectionMutationGenerator 0 a b (fun y => (ep n).eval y) x =
          -lam n * (ep n).eval x := by
      rw [← wfMutationPolynomialGenerator_eval, (he n).2.2]
      simp only [eval_mul, eval_neg, eval_C]
      rfl
    have her := hP.polynomial_eigenfunction_regression (ep n) hge s (s + v)
      (le_add_of_nonneg_right (show (0 : ℝ≥0) ≤ v from zero_le)) 1
      (fun _ => s) (fun _ => le_rfl) h
    have hl : (∫ w, (ep n).eval (w (s + v)) * h (fun _ : Fin 1 => w s) ∂P) =
        ∫ w, q.eval (w s) * (ep n).eval (w (s + v)) ∂P := by
      apply integral_congr_ae
      filter_upwards [hP.2.2.1] with w hw
      change (ep n).eval (w (s + v)) * H q (w s) = _
      rw [hH q (hw s)]
      ring
    have hr : (∫ w, (ep n).eval (w s) * h (fun _ : Fin 1 => w s) ∂P) =
        ∫ z, q.eval z * (ep n).eval z ∂beta := by
      calc
        _ = ∫ w, q.eval (w s) * (ep n).eval (w s) ∂P := by
          apply integral_congr_ae
          filter_upwards [hP.2.2.1] with w hw
          change (ep n).eval (w s) * H q (w s) = _
          rw [hH q (hw s)]
          ring
        _ = _ := by
          have hh := integral_map (μ := P) (f := fun z : ℝ => q.eval z * (ep n).eval z)
            (continuous_eval_const s).aemeasurable
            (q.continuous.mul (ep n).continuous).aestronglyMeasurable
          rw [hstat s] at hh
          exact hh.symm
    rw [hl, hr] at her
    simpa only [NNReal.coe_add, add_sub_cancel_left] using her
  have hbinom (z : ℝ) :
      (∑ i ∈ Finset.range (k + 1), (-1 : ℝ) ^ i * (Nat.choose k i : ℝ) * z ^ i) =
        (1 - z) ^ k := by
    have hh := add_pow (-z) (1 : ℝ) k
    have hp (i : ℕ) : (-z) ^ i = (-1 : ℝ) ^ i * z ^ i := neg_pow z i
    simp only [one_pow, mul_one, hp] at hh
    rw [show -z + 1 = 1 - z by ring] at hh
    calc
      _ = ∑ i ∈ Finset.range (k + 1), (-1 : ℝ) ^ i * z ^ i * (Nat.choose k i : ℝ) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := hh.symm
  have hpolyRaw (q : ℝ[X]) :
      0 ≤ ∑ i ∈ Finset.range (k + 1), (-1 : ℝ) ^ i * (Nat.choose k i : ℝ) *
        ∫ w, q.eval (w s) * q.eval (w (s + t + (i : ℝ≥0) * step)) ∂P := by
    obtain ⟨c, hrepr, _hmean, _hpath⟩ := hexpand q
    let B : ℕ → ℝ := fun n => ∫ z, ((ep n).eval z) ^ 2 ∂beta
    have hB (n : ℕ) : 0 ≤ B n := integral_nonneg fun _ => sq_nonneg _
    have hpair (n : ℕ) (hn : n ∈ c.support) :
        (∫ z, q.eval z * (ep n).eval z ∂beta) = c n * B n := by
      rw [hrepr]
      simp only [eval_finsetSum, eval_mul, eval_C, Finset.sum_mul]
      rw [integral_finsetSum _ fun j _ => by
        simpa only [Pi.mul_apply, mul_assoc] using
          (hiB _ ((ep j).continuous.mul (ep n).continuous)).const_mul (c j)]
      simp only [mul_assoc, integral_const_mul]
      calc
        _ = c n * ∫ z, (ep n).eval z * (ep n).eval z ∂beta := by
          apply Finset.sum_eq_single n
          · intro j _ hjn
            rw [horth j n hjn, mul_zero]
          · intro hnot
            exact (hnot hn).elim
        _ = _ := by simp only [B, pow_two]
    have hmix (v : ℝ≥0) :
        (∫ w, q.eval (w s) * q.eval (w (s + v)) ∂P) =
          ∑ n ∈ c.support, (c n) ^ 2 * B n * Real.exp (-lam n * (v : ℝ)) := by
      have heval (w : C(ℝ≥0, ℝ)) : q.eval (w s) * q.eval (w (s + v)) =
          ∑ n ∈ c.support, c n * (q.eval (w s) * (ep n).eval (w (s + v))) := by
        have hh : q.eval (w (s + v)) =
            ∑ n ∈ c.support, c n * (ep n).eval (w (s + v)) := by
          rw [hrepr]
          simp only [eval_finsetSum, eval_mul, eval_C]
        rw [hh, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro n _
        ring
      rw [integral_congr_ae (Filter.Eventually.of_forall heval)]
      rw [integral_finsetSum _ fun n _ => (hiP q (ep n) s (s + v)).const_mul (c n)]
      simp only [integral_const_mul]
      apply Finset.sum_congr rfl
      intro n hn
      rw [hReg q n v, hpair n hn]
      ring
    have hexp (n i : ℕ) :
        Real.exp (-lam n * ((t + (i : ℝ≥0) * step : ℝ≥0) : ℝ)) =
          Real.exp (-lam n * (t : ℝ)) * (Real.exp (-lam n * (step : ℝ))) ^ i := by
      rw [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_natCast,
        ← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      ring
    have heq :
        (∑ i ∈ Finset.range (k + 1), (-1 : ℝ) ^ i * (Nat.choose k i : ℝ) *
          ∫ w, q.eval (w s) * q.eval (w (s + t + (i : ℝ≥0) * step)) ∂P) =
        ∑ n ∈ c.support, (c n) ^ 2 * B n * Real.exp (-lam n * (t : ℝ)) *
          (1 - Real.exp (-lam n * (step : ℝ))) ^ k := by
      simp only [add_assoc]
      simp_rw [hmix, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro n _
      rw [← hbinom, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [hexp n i]
      ring
    rw [heq]
    apply Finset.sum_nonneg
    intro n _
    have he : Real.exp (-lam n * (step : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr
      (by nlinarith [mul_nonneg (hlam n) step.coe_nonneg])
    exact mul_nonneg
      (mul_nonneg (mul_nonneg (sq_nonneg _) (hB n)) (Real.exp_pos _).le)
      (pow_nonneg (sub_nonneg.mpr he) k)
  have hpmem (p : ℝ[X]) : MemLp (fun z => p.eval z) 2 beta := by
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (p.continuous.continuousOn (s := Icc (0 : ℝ) 1))
    refine MemLp.of_bound p.continuous.aestronglyMeasurable B ?_
    filter_upwards [mem_ae_iff.2 (betaMeasure_Icc_compl a b)] with z hz
    exact hB z hz
  have hinner {Ω : Type} [MeasurableSpace Ω] (ν : Measure Ω)
      (g v : Ω → ℝ) (hg : MemLp g 2 ν) (hv : MemLp v 2 ν) :
      ⟪hg.toLp g, hv.toLp v⟫_ℝ = ∫ z, g z * v z ∂ν := by
    have _hprod : Integrable (g * v) ν := hg.integrable_mul hv
    rw [MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hg.coeFn_toLp, hv.coeFn_toLp] with z hzg hzv
    rw [Real.inner_apply, hzg, hzv]
  have hnorm {Ω : Type} [MeasurableSpace Ω] (ν : Measure Ω)
      (g : Ω → ℝ) (hg : MemLp g 2 ν) :
      ‖hg.toLp g‖ = Real.sqrt (∫ z, (g z) ^ 2 ∂ν) := by
    rw [norm_eq_sqrt_real_inner, hinner ν g g hg hg]
    simp only [pow_two]
  let oneB : Lp ℝ 2 beta := (memLp_const (1 : ℝ)).toLp (fun _ : ℝ => 1)
  let mean : Lp ℝ 2 beta → ℝ := fun z => ⟪z, oneB⟫_ℝ
  let center : Lp ℝ 2 beta → Lp ℝ 2 beta := fun z => z - mean z • oneB
  have hEval (v : ℝ≥0) : MeasurePreserving (fun w : C(ℝ≥0, ℝ) => w v) P beta :=
    ⟨(continuous_eval_const v).measurable, hstat v⟩
  let pull (v : ℝ≥0) : Lp ℝ 2 beta →ₗᵢ[ℝ] Lp ℝ 2 P :=
    Lp.compMeasurePreservingₗᵢ ℝ (fun w : C(ℝ≥0, ℝ) => w v) (hEval v)
  have hmean (g : ℝ → ℝ) (hg : MemLp g 2 beta) :
      mean (hg.toLp g) = ∫ z, g z ∂beta := by
    change ⟪hg.toLp g, (memLp_const (1 : ℝ)).toLp (fun _ : ℝ => 1)⟫_ℝ = _
    rw [hinner beta g (fun _ => 1) hg (memLp_const 1)]
    simp only [mul_one]
  have hcent (g : ℝ → ℝ) (hg : MemLp g 2 beta) :
      center (hg.toLp g) = (hg.sub (memLp_const (∫ z, g z ∂beta))).toLp
        (fun z => g z - ∫ y, g y ∂beta) := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub (hg.toLp g) (mean (hg.toLp g) • oneB), hg.coeFn_toLp,
      Lp.coeFn_smul (mean (hg.toLp g)) oneB,
      (memLp_const (1 : ℝ) : MemLp (fun _ : ℝ => (1 : ℝ)) 2 beta).coeFn_toLp,
      (show MemLp (fun z => g z - ∫ y, g y ∂beta) 2 beta from
        hg.sub (memLp_const (∫ z, g z ∂beta))).coeFn_toLp] with z hs hzg hsmul h1 ht
    have h1' : oneB z = 1 := h1
    change (hg.toLp g - mean (hg.toLp g) • oneB) z = _
    rw [hs]
    simp only [Pi.sub_apply]
    rw [hzg, hsmul]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [h1', ht, hmean]
    simp only [mul_one]
  have hactualProduct (g : ℝ → ℝ) (hg : MemLp g 2 beta) (v : ℝ≥0) :
      Integrable (fun w : C(ℝ≥0, ℝ) =>
        (g (w s) - ∫ z, g z ∂beta) * (g (w (s + v)) - ∫ z, g z ∂beta)) P :=
    ((hg.sub (memLp_const (∫ z, g z ∂beta))).comp_measurePreserving (hEval s)).integrable_mul
      ((hg.sub (memLp_const (∫ z, g z ∂beta))).comp_measurePreserving (hEval (s + v)))
  have hcorr (g : ℝ → ℝ) (hg : MemLp g 2 beta) (v : ℝ≥0) :
      ⟪pull s (center (hg.toLp g)), pull (s + v) (center (hg.toLp g))⟫_ℝ =
        ∫ w, (g (w s) - ∫ z, g z ∂beta) * (g (w (s + v)) - ∫ z, g z ∂beta) ∂P := by
    have _hactual := hactualProduct g hg v
    rw [hcent]
    change ⟪Lp.compMeasurePreserving (fun w : C(ℝ≥0, ℝ) => w s) (hEval s)
        ((hg.sub (memLp_const (∫ z, g z ∂beta))).toLp _),
      Lp.compMeasurePreserving (fun w : C(ℝ≥0, ℝ) => w (s + v)) (hEval (s + v))
        ((hg.sub (memLp_const (∫ z, g z ∂beta))).toLp _)⟫_ℝ = _
    rw [Lp.toLp_compMeasurePreserving, Lp.toLp_compMeasurePreserving, hinner P _ _ _ _]
    simp only [Function.comp_apply, Pi.sub_apply]
  have hc : Continuous center := by
    dsimp only [center, mean]
    fun_prop
  let S : Set (Lp ℝ 2 beta) := {z |
    0 ≤ ∑ i ∈ Finset.range (k + 1), (-1 : ℝ) ^ i * (Nat.choose k i : ℝ) *
      ⟪pull s (center z), pull (s + t + (i : ℝ≥0) * step) (center z)⟫_ℝ}
  have hclosed : IsClosed S := by
    apply isClosed_le
    · fun_prop
    · fun_prop
  have hpoly (p : ℝ[X]) : (hpmem p).toLp (fun z => p.eval z) ∈ S := by
    change 0 ≤ ∑ i ∈ Finset.range (k + 1), (-1 : ℝ) ^ i * (Nat.choose k i : ℝ) *
      ⟪pull s (center ((hpmem p).toLp (fun z => p.eval z))),
        pull (s + t + (i : ℝ≥0) * step) (center ((hpmem p).toLp (fun z => p.eval z)))⟫_ℝ
    simp only [add_assoc]
    simp_rw [hcorr]
    have hh := hpolyRaw (p - Polynomial.C (∫ z, p.eval z ∂beta))
    simpa only [eval_sub, eval_C, add_assoc] using hh
  choose pn hn using fun n : ℕ => beta_polynomial_L2_dense ha hb f hf
    (eps := (1 / ((n : ℝ) + 1)) ^ 2) (by positivity)
  let Z : ℕ → Lp ℝ 2 beta := fun n => (hpmem (pn n)).toLp (fun z => (pn n).eval z)
  have hdist (n : ℕ) : dist (Z n) (hf.toLp f) < 1 / ((n : ℝ) + 1) := by
    rw [dist_comm, dist_eq_norm, ← MemLp.toLp_sub hf (hpmem (pn n)), hnorm]
    exact (Real.sqrt_lt' (by positivity)).2 (hn n)
  have hz : Tendsto Z atTop (nhds (hf.toLp f)) := by
    apply Metric.tendsto_nhds.mpr
    intro eps heps
    filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
      (gt_mem_nhds heps)] with n hn
    exact (hdist n).trans hn
  have hmem : hf.toLp f ∈ S := hclosed.mem_of_tendsto hz
    (Filter.Eventually.of_forall fun n => hpoly (pn n))
  have _hactual (i : ℕ) := hactualProduct f hf (t + (i : ℝ≥0) * step)
  change 0 ≤ ∑ i ∈ Finset.range (k + 1), (-1 : ℝ) ^ i * (Nat.choose k i : ℝ) *
    ⟪pull s (center (hf.toLp f)),
      pull (s + t + (i : ℝ≥0) * step) (center (hf.toLp f))⟫_ℝ at hmem
  simp only [add_assoc] at hmem
  simp_rw [hcorr] at hmem
  simpa only [add_assoc] using hmem

end Rhone.Diffusion
