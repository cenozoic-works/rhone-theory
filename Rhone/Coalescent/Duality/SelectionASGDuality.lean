/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Diffusion.GeneratorC2
public import Rhone.Diffusion.WrightFisher.Selection.MutationLaw
public import Rhone.Diffusion.WrightFisher.Selection.UnboundedDual
public import Rhone.Diffusion.WrightFisher.Duality.UnboundedDualGenerator
public import Rhone.Coalescent.Duality.WrightFisherWeylDual
public import Mathlib.Data.Nat.Choose.Cast
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Ancestral selection graph line-count duality and favoured-allele sign refutation

Source: gonzalez_casanova_spano2018, Prop. 2.9, eq. (17), p. 15, and Prop. 3.8, pp. 24–25;
krone_neuhauser1997. -/

@[expose] public section

noncomputable section

namespace Rhone.Coalescent

open Polynomial MeasureTheory Filter Topology Set Rhone.Diffusion
open scoped NNReal BoundedContinuousFunction

/-- Ancestral selection graph line-count generator: `n → n - 1` at rate `C(n, 2)` and
`n → n + 1` at rate `σ * n`.
Source: gonzalez_casanova_spano2018, Prop. 2.9, eq. (17), p. 15. -/
def asgLineCountGen (σ : ℝ) (v : ℕ → ℝ) (n : ℕ) : ℝ :=
  ((n.choose 2 : ℕ) : ℝ) * (v (n - 1) - v n) + σ * (n : ℝ) * (v (n + 1) - v n)

/-- Iterated polynomial operator `L^k` for Weyl Taylor identities. -/
def polyOpIter (L : PolynomialOperator) : ℕ → PolynomialOperator
  | 0 => LinearMap.id
  | k + 1 => L.comp (polyOpIter L k)

theorem wfGeneratorSel_eq_sm (σ : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    wfGeneratorSel σ f x = wfSelectionMutationGenerator σ 0 0 f x := by
  unfold wfGeneratorSel wfSelectionMutationGenerator
  ring

theorem wfMomentRate_eq_choose_two (n : ℕ) :
    wfMomentRate n = ((n.choose 2 : ℕ) : ℝ) := by
  rw [wfMomentRate, Nat.cast_choose_two]

/-- Generator duality for the deleterious allele frequency (`fitness 1 - σ`, drift
`-σ x (1 - x) f'`): exact identity for every degree `n` and selection strength `σ`.
Source: gonzalez_casanova_spano2018, Prop. 2.9, eq. (17), p. 15. -/
theorem wfGeneratorSel_neg_monomial (σ : ℝ) (n : ℕ) (x : ℝ) :
    wfGeneratorSel (-σ) (fun y => y ^ n) x = asgLineCountGen σ (fun m => x ^ m) n := by
  rw [wfGeneratorSel_eq_sm, wfSelectionMutationGenerator_monomial_via_weyl,
    asgLineCountGen, wfMomentRate_eq_choose_two]
  ring

theorem monomialTranspose_wfWeylOperator_neg (σ : ℝ) (v : ℕ → ℝ) :
    monomialTranspose (wfWeylOperator (-σ) 0 0) v = asgLineCountGen σ v := by
  funext n
  rw [monomialTranspose_wfWeylOperator, asgLineCountGen, wfMomentRate_eq_choose_two]
  ring

theorem monomialTranspose_polyOpIter_asg (σ : ℝ) (k : ℕ) (v : ℕ → ℝ) :
    monomialTranspose (polyOpIter (wfWeylOperator (-σ) 0 0) k) v =
      (asgLineCountGen σ)^[k] v := by
  induction k generalizing v with
  | zero =>
    simp [polyOpIter]
  | succ k ih =>
    rw [polyOpIter, monomialTranspose_comp, monomialTranspose_wfWeylOperator_neg,
      ih, Function.iterate_succ_apply]

/-- Iterated Taylor duality `(L_del)^k (x^n) = (G_asg)^k (x^·)_n` for all `k, n : ℕ`.
Source: gonzalez_casanova_spano2018, Prop. 2.9, eq. (17), p. 15. -/
theorem wfGeneratorSel_neg_iter_monomial (σ : ℝ) (k n : ℕ) (x : ℝ) :
    (polyOpIter (wfWeylOperator (-σ) 0 0) k (X ^ n)).eval x =
      (asgLineCountGen σ)^[k] (fun m => x ^ m) n := by
  rw [← monomialTranspose_power_kernel, monomialTranspose_polyOpIter_asg]

/-- Reflected-allele ASG generator duality for `wfGeneratorSel σ` (the favoured-allele
generator acts on `(1 - x)^n` as the ASG line-count dual).
Source: gonzalez_casanova_spano2018, Prop. 2.9, eq. (17), p. 15. -/
theorem wfGeneratorSel_reflected_asg_monomial (σ : ℝ) (n : ℕ) (x : ℝ) :
    wfGeneratorSel σ (fun y => (1 - y) ^ n) x =
      asgLineCountGen σ (fun m => (1 - x) ^ m) n := by
  have h : (fun y => (1 - y) ^ n) = fun y => (X ^ n : ℝ[X]).eval (1 - y) := by
    funext y
    simp
  rw [wfGeneratorSel_eq_sm, h, wfSelectionMutationGenerator_reflected_monomial,
    asgLineCountGen, wfMomentRate_eq_choose_two]
  ring

/-- Full continuous-time path-law existence, uniqueness, and conservative unbounded ASG
moment duality for the deleterious-allele Wright–Fisher diffusion (`σ ≥ 0`, `x ∈ [0, 1]`).
Source: gonzalez_casanova_spano2018, Prop. 2.9, eq. (17), p. 15, and Prop. 3.8, pp. 24–25. -/
theorem duality_pairs_wf_diffusion_selection_deleterious
    {σ x : ℝ} (hσ : 0 ≤ σ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ∃! P : Measure C(ℝ≥0, ℝ),
      IsWrightFisherSelectionMutationDiffusionLaw (-σ) 0 0 x P ∧
      (∀ (n : ℕ) (t : ℝ≥0),
        (∫ w, w t ^ n ∂P) =
          ∑' m, wfUnboundedTransition σ 0 hσ le_rfl t n m * x ^ m) ∧
      (∀ (n : ℕ) (t : ℝ≥0), HasSum (wfUnboundedTransition σ 0 hσ le_rfl t n) 1) ∧
      (∀ (n : ℕ) (v : ℕ → ℝ) (B : ℝ), 0 ≤ B → (∀ m, |v m| ≤ B) →
        HasDerivWithinAt (wfUnboundedExpectation σ 0 0 hσ le_rfl le_rfl v n)
          (asgLineCountGen σ v n) (Set.Ici 0) 0) := by
  obtain ⟨P, hP, huniq⟩ :=
    wrightFisherSelectionMutationDiffusionLaw_existsUnique (-σ) le_rfl le_rfl hx
  refine ⟨P, ⟨hP,
    fun n t => integral_pow_eq_wfSelected_unboundedDual hσ le_rfl hP n t,
    fun n t => hasSum_wfUnboundedTransition σ 0 hσ le_rfl n t.property,
    fun n v B hB hv => ?_⟩, ?_⟩
  · have hd := hasDerivWithinAt_wfUnboundedExpectation_zero σ 0 hσ le_rfl v hB hv n
    have heq : (wfMomentRate n + (n : ℝ) * 0 / 2) * (v (n - 1) - v n) +
        σ * (n : ℝ) * (v (n + 1) - v n) = asgLineCountGen σ v n := by
      rw [asgLineCountGen, wfMomentRate_eq_choose_two]
      ring
    rwa [heq] at hd
  · rintro Q ⟨hQ, -⟩
    exact huniq Q hQ

/-- Kingman/ASG pairing alias of the deleterious-allele selection path-law duality.
Source: gonzalez_casanova_spano2018, Prop. 2.9, eq. (17), p. 15, and Prop. 3.8, pp. 24–25. -/
theorem duality_pairs_kingman_selection_deleterious
    {σ x : ℝ} (hσ : 0 ≤ σ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ∃! P : Measure C(ℝ≥0, ℝ),
      IsWrightFisherSelectionMutationDiffusionLaw (-σ) 0 0 x P ∧
      (∀ (n : ℕ) (t : ℝ≥0),
        (∫ w, w t ^ n ∂P) =
          ∑' m, wfUnboundedTransition σ 0 hσ le_rfl t n m * x ^ m) ∧
      (∀ (n : ℕ) (t : ℝ≥0), HasSum (wfUnboundedTransition σ 0 hσ le_rfl t n) 1) ∧
      (∀ (n : ℕ) (v : ℕ → ℝ) (B : ℝ), 0 ≤ B → (∀ m, |v m| ≤ B) →
        HasDerivWithinAt (wfUnboundedExpectation σ 0 0 hσ le_rfl le_rfl v n)
          (asgLineCountGen σ v n) (Set.Ici 0) 0) :=
  duality_pairs_wf_diffusion_selection_deleterious hσ hx

/-- Refutation for the favoured allele: for the
favoured-allele generator `wfGeneratorSel σ` (drift `+σ x (1 - x) f'`), the branching
ASG line-count dual fails at `n = 1` for every `σ ≠ 0` and `x ∈ (0, 1)`.
Source: gonzalez_casanova_spano2018, Prop. 2.9, eq. (17), p. 15. -/
theorem asg_diffusion_favoured_sign_refutation {σ x : ℝ} (hσ : σ ≠ 0)
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    wfGeneratorSel σ (fun y => y ^ 1) x ≠ asgLineCountGen σ (fun m => x ^ m) 1 := by
  have hl : wfGeneratorSel σ (fun y => y ^ 1) x = σ * (x * (1 - x)) := by
    simpa only [pow_one] using wfGeneratorSel_id σ x
  have hr : asgLineCountGen σ (fun m => x ^ m) 1 = σ * (x ^ 2 - x) := by
    simp [asgLineCountGen]
  rw [hl, hr]
  intro heq
  have hzero : 2 * σ * x * (1 - x) = 0 := by linarith
  have hx0 : x ≠ 0 := ne_of_gt hx.1
  have hx1 : 1 - x ≠ 0 := ne_of_gt (sub_pos.mpr hx.2)
  have hprod : 2 * σ * x * (1 - x) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hσ) hx0) hx1
  exact hprod hzero

/-- Explicit numerical witness (`σ = 1, x = 1/2`, `1/4 ≠ -1/4`).
Source: gonzalez_casanova_spano2018, Prop. 2.9, eq. (17), p. 15. -/
theorem asg_diffusion_favoured_sign_witness :
    wfGeneratorSel 1 (fun y => y ^ 1) (1 / 2) = 1 / 4 ∧
      asgLineCountGen 1 (fun m => (1 / 2 : ℝ) ^ m) 1 = -(1 / 4) ∧
      wfGeneratorSel 1 (fun y => y ^ 1) (1 / 2) ≠
        asgLineCountGen 1 (fun m => (1 / 2 : ℝ) ^ m) 1 := by
  refine ⟨?_, ?_, asg_diffusion_favoured_sign_refutation one_ne_zero (by norm_num)⟩
  · simpa only [pow_one] using (by rw [wfGeneratorSel_id]; norm_num :
      wfGeneratorSel 1 (fun y => y) (1 / 2) = 1 / 4)
  · norm_num [asgLineCountGen]

private theorem abs_pow_le_one_of_Icc {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (m : ℕ) :
    |x ^ m| ≤ 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, abs_mul, abs_of_nonneg hx.1]
    have h1 : |x ^ m| * x ≤ 1 * 1 := mul_le_mul ih hx.2 hx.1 zero_le_one
    linarith

/-- Path-law refutation of the favoured-allele sign: for `σ > 0` and `x ∈ (0, 1)`, the
first moment of the favoured-allele diffusion (`wfSelectionMutationGenerator σ 0 0`)
cannot agree for all `t ≥ 0` with the conservative ASG line-count dual semigroup.
Source: gonzalez_casanova_spano2018, Prop. 2.9, eq. (17), p. 15. -/
theorem asg_diffusion_favoured_pathLaw_refutation {σ x : ℝ} (hσ : 0 < σ)
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) {P : Measure C(ℝ≥0, ℝ)}
    (hP : IsWrightFisherSelectionMutationDiffusionLaw σ 0 0 x P) :
    ¬ ∀ t : ℝ≥0,
        (∫ w, w t ^ 1 ∂P) =
          ∑' m, wfUnboundedTransition σ 0 hσ.le le_rfl t 1 m * x ^ m := by
  let _ := hP.isProbabilityMeasure
  intro hEq
  let f : ℝ → ℝ := fun u => ∫ w, w u.toNNReal ∂P
  let g : ℝ → ℝ := wfUnboundedExpectation σ 0 0 hσ.le le_rfl le_rfl (fun m => x ^ m) 1
  let h : ℝ → ℝ := fun u => ∫ w, σ * w u.toNNReal * (1 - w u.toNNReal) ∂P
  have hfg : ∀ u ∈ Set.Ici (0 : ℝ), f u = g u := by
    intro u hu
    have hu0 : 0 ≤ u := hu
    have h1 : f u = ∫ w, w u.toNNReal ^ 1 ∂P := by simp [f]
    rw [h1, hEq u.toNNReal, Real.coe_toNNReal u hu0]
    exact (hasSum_wfUnboundedTransition_mul σ 0 hσ.le le_rfl (fun m => x ^ m) zero_le_one
      (fun m => abs_pow_le_one_of_Icc ⟨hx.1.le, hx.2.le⟩ m) 1 hu0).tsum_eq
  have hgd : HasDerivWithinAt g (σ * (x ^ 2 - x)) (Set.Ici 0) 0 := by
    have hd := hasDerivWithinAt_wfUnboundedExpectation_zero σ 0 hσ.le le_rfl
      (fun m => x ^ m) zero_le_one
      (fun m => abs_pow_le_one_of_Icc ⟨hx.1.le, hx.2.le⟩ m) 1
    convert hd using 1
    unfold wfMomentRate
    push_cast
    ring
  have hbd_w : ∀ u : ℝ, ∀ᵐ w ∂P, ‖w u.toNNReal‖ ≤ 1 := fun u =>
    hP.mem.mono fun w hw => by
      have hm := hw u.toNNReal
      rw [Real.norm_eq_abs, abs_of_nonneg hm.1]
      exact hm.2
  have hint_w : ∀ u : ℝ, Integrable (fun w : C(ℝ≥0, ℝ) => w u.toNNReal) P := fun u =>
    Integrable.of_bound (continuous_eval_const u.toNNReal).aestronglyMeasurable 1 (hbd_w u)
  let Φ : ℝ → C(ℝ≥0, ℝ) → ℝ := fun u w => σ * w u.toNNReal * (1 - w u.toNNReal)
  have hΦc : Continuous (Function.uncurry Φ) := by
    dsimp only [Function.uncurry, Φ]
    have hev : Continuous (fun p : ℝ × C(ℝ≥0, ℝ) => p.2 p.1.toNNReal) :=
      continuous_eval.comp
        (continuous_snd.prodMk (continuous_real_toNNReal.comp continuous_fst))
    exact (continuous_const.mul hev).mul (continuous_const.sub hev)
  have hΦbd : ∀ u : ℝ, ∀ᵐ w ∂P, ‖Φ u w‖ ≤ σ := fun u =>
    hP.mem.mono fun w hw => by
      have hm := hw u.toNNReal
      dsimp only [Φ]
      have h0 : 0 ≤ σ * w u.toNNReal * (1 - w u.toNNReal) :=
        mul_nonneg (mul_nonneg hσ.le hm.1) (sub_nonneg.mpr hm.2)
      have h1 : w u.toNNReal * (1 - w u.toNNReal) ≤ 1 := by nlinarith [hm.1, hm.2]
      have h2 : σ * (w u.toNNReal * (1 - w u.toNNReal)) ≤ σ * 1 :=
        mul_le_mul_of_nonneg_left h1 hσ.le
      rw [Real.norm_eq_abs, abs_of_nonneg h0]
      linarith
  have hcont_h : Continuous h := continuous_of_dominated
    (fun u => (hΦc.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    hΦbd (integrable_const σ)
    (Eventually.of_forall fun w => hΦc.comp (continuous_id.prodMk continuous_const))
  have hf0 : f 0 = ∫ w, w 0 ∂P := by simp [f]
  have hint_w0 : Integrable (fun w : C(ℝ≥0, ℝ) => w 0) P := by
    simpa only [Real.toNNReal_zero] using hint_w 0
  have hfeq : ∀ u ∈ Set.Ici (0 : ℝ), f u = f 0 + ∫ v in (0 : ℝ)..u, h v := by
    intro u hu
    have hu0 : 0 ≤ u := hu
    have hprod : Integrable (Function.uncurry Φ)
        ((volume.restrict (uIoc (0 : ℝ) u)).prod P) := by
      have : IsFiniteMeasure (volume.restrict (uIoc (0 : ℝ) u)) := by
        rw [uIoc_of_le hu0]
        infer_instance
      refine Integrable.of_bound hΦc.aestronglyMeasurable σ ?_
      exact (Measure.ae_prod_iff_ae_ae
        (isClosed_le hΦc.norm continuous_const).measurableSet).2
        (Eventually.of_forall hΦbd)
    have hswap : (∫ v in (0 : ℝ)..u, h v) = ∫ w, (∫ v in (0 : ℝ)..u, Φ v w) ∂P :=
      intervalIntegral_integral_swap hprod
    have hJint : Integrable (fun w => ∫ v in (0 : ℝ)..u, Φ v w) P := by
      simp_rw [intervalIntegral.integral_of_le hu0]
      simpa only [uIoc_of_le hu0, Function.uncurry] using hprod.integral_prod_right
    have hm := hP.martingale (fun y => (X : ℝ[X]).eval y) ⟨X, rfl⟩ 0 u.toNNReal
      zero_le 0 Fin.elim0 (fun j => j.elim0) (BoundedContinuousFunction.const _ 1)
    have hgen : ∀ y : ℝ, wfSelectionMutationGenerator σ 0 0 (fun z => z) y =
        σ * y * (1 - y) := fun y => by
      have h1 := wfSelectionMutationGenerator_monomial σ 0 0 1 y
      simp only [pow_one, eval_X] at h1
      rw [h1]
      unfold wfMomentRate
      push_cast
      ring
    simp only [eval_X, NNReal.coe_zero, Real.coe_toNNReal u hu0,
      BoundedContinuousFunction.const_apply, mul_one] at hm
    simp only [hgen] at hm
    have hwsub : Integrable (fun w => w u.toNNReal - w 0) P := (hint_w u).sub hint_w0
    have h1 : (∫ w, (w u.toNNReal - w 0) ∂P) -
        (∫ w, (∫ v in (0 : ℝ)..u, Φ v w) ∂P) = 0 := by
      rw [← integral_sub hwsub hJint]
      exact hm
    rw [integral_sub (hint_w u) hint_w0, ← hf0, ← hswap] at h1
    change f u - f 0 - ∫ v in (0 : ℝ)..u, h v = 0 at h1
    linarith
  have hh0 : h 0 = σ * x * (1 - x) := by
    dsimp only [h]
    rw [integral_congr_ae (g := fun _ => σ * x * (1 - x))
      (hP.start.mono fun w hw => by simp only [Real.toNNReal_zero, hw])]
    simp
  have hfd : HasDerivWithinAt f (σ * x * (1 - x)) (Set.Ici 0) 0 := by
    have hd := (hcont_h.integral_hasStrictDerivAt 0 0).hasDerivAt.hasDerivWithinAt
      (s := Set.Ici 0)
    have hd' := hd.const_add (f 0)
    rw [hh0] at hd'
    exact hd'.congr_of_mem hfeq self_mem_Ici
  have hgd' : HasDerivWithinAt g (σ * x * (1 - x)) (Set.Ici 0) 0 :=
    hfd.congr_of_mem (fun u hu => (hfg u hu).symm) self_mem_Ici
  have huniq_d : σ * x * (1 - x) = σ * (x ^ 2 - x) :=
    (hgd'.derivWithin (uniqueDiffWithinAt_Ici 0)).symm.trans
      (hgd.derivWithin (uniqueDiffWithinAt_Ici 0))
  have hzero : 2 * σ * x * (1 - x) = 0 := by linarith
  have hpos : 0 < 2 * σ * x * (1 - x) :=
    mul_pos (mul_pos (mul_pos two_pos hσ) hx.1) (sub_pos.mpr hx.2)
  exact (ne_of_gt hpos) hzero

end Rhone.Coalescent

end
