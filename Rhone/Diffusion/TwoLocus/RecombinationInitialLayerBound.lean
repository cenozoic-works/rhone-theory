/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Rhone.Diffusion.TwoLocus.PolynomialExpectationBound
public import Rhone.Diffusion.TwoLocus.QuadraticTracking
public import Rhone.Diffusion.TwoLocus.LDRecombinationBound
public import Rhone.Diffusion.TwoLocus.LDRelaxation
public import Rhone.Diffusion.TwoLocus.MarginalGenerator

/-! # Actual neutral rapid-recombination initial layer. -/

@[expose] public section
namespace Rhone.Diffusion
open MeasureTheory MvPolynomial Filter Topology Set Finset
open scoped NNReal BoundedContinuousFunction Matrix

/-- Source: durrett2008, Thm 8.8, pp. 324–325; durrett2008, Thm 8.9, eq. (8.9), pp. 326–327. -/
theorem twoLocus_recombination_initialLayer_meanSquare_le
    {rho : ℝ} (hRho : 0 < rho) {piA piB : Fin 2 → ℝ} (i0 : Fin 2)
    {z0 : gameteSimplex 2 2} {P : Measure C(ℝ≥0, Fin 2 × Fin 2 → ℝ)}
    (hP : IsProbabilityMeasure P ∧
      (∀ᵐ w ∂P, w 0 = (z0 : Fin 2 × Fin 2 → ℝ)) ∧
      (∀ᵐ w ∂P, ∀ u : ℝ≥0, w u ∈ gameteSimplex 2 2) ∧
      (∀ f : MvPolynomial (Fin 2 × Fin 2) ℝ,
        ∀ s t : ℝ≥0, s ≤ t →
        ∀ (k : ℕ) (r : Fin k → ℝ≥0), (∀ l, r l ≤ s) →
        ∀ h : (Fin k → Fin 2 × Fin 2 → ℝ) →ᵇ ℝ,
          (∫ w, (MvPolynomial.eval (w t) f - MvPolynomial.eval (w s) f -
            ∫ u in (s : ℝ)..t, MvPolynomial.eval (w u.toNNReal)
              (twoLocusGenerator 0 0 rho piA piB i0 0 f)) *
              h (fun l => w (r l)) ∂P) = 0)) (s : ℝ≥0) :
    let Phi : ℝ≥0 → (Fin 2 × Fin 2 → ℝ) → Fin 2 × Fin 2 → ℝ :=
      fun s z g => Real.exp (-(s : ℝ)) * z g +
        (1 - Real.exp (-(s : ℝ))) * (∑ b, z (g.1, b)) * (∑ a, z (a, g.2))
    Integrable (fun w => ∑ g : Fin 2 × Fin 2,
      (w (((s : ℝ) / rho).toNNReal) g - Phi s (z0 : Fin 2 × Fin 2 → ℝ) g) ^ 2) P ∧
      (∫ w, (∑ g : Fin 2 × Fin 2,
        (w (((s : ℝ) / rho).toNNReal) g - Phi s (z0 : Fin 2 × Fin 2 → ℝ) g) ^ 2) ∂P) ≤
          23 * (s : ℝ) / rho := by
  classical
  let G := Fin 2 × Fin 2
  let E := C(ℝ≥0, G → ℝ)
  let row : (G → ℝ) → Fin 2 → ℝ := fun z i => ∑ j, z (i, j)
  let col : (G → ℝ) → Fin 2 → ℝ := fun z j => ∑ i, z (i, j)
  let D : (G → ℝ) → ℝ := fun z => z (0, 0) - row z 0 * col z 0
  let Phi : ℝ≥0 → (G → ℝ) → G → ℝ := fun t z g =>
    Real.exp (-(t : ℝ)) * z g + (1 - Real.exp (-(t : ℝ))) * row z g.1 * col z g.2
  let A : MvPolynomial G ℝ → MvPolynomial G ℝ :=
    twoLocusGenerator 0 0 rho piA piB i0 0
  have : IsProbabilityMeasure P := hP.1
  have hIntFun (f : (G → ℝ) → ℝ) (hf : Continuous f) (t : ℝ≥0) :
      Integrable (fun w : E => f (w t)) P := by
    obtain ⟨B, hB⟩ := isCompact_gameteSimplex.exists_bound_of_continuousOn hf.continuousOn
    apply Integrable.of_bound (hf.comp (continuous_eval_const t)).aestronglyMeasurable |B|
    filter_upwards [hP.2.2.1] with w hw
    exact (hB _ (hw t)).trans (le_abs_self B)
  have hExpected (p : MvPolynomial G ℝ) (C : ℝ)
      (hb : ∀ z ∈ gameteSimplex 2 2, MvPolynomial.eval z (A p) ≤ C) (t : ℝ≥0) :
      (∫ w : E, MvPolynomial.eval (w t) p ∂P) ≤
        MvPolynomial.eval (z0 : G → ℝ) p + C * (t : ℝ) :=
    (twoLocus_polynomial_expectation_le_of_generator_le i0 hP p C hb t).2
  have hRow (z : G → ℝ) (hz : z ∈ gameteSimplex 2 2) (i : Fin 2) :
      row z i ∈ Icc (0 : ℝ) 1 := by
    refine ⟨Finset.sum_nonneg (fun _ _ => hz.1 _), ?_⟩
    calc
      row z i ≤ ∑ i : Fin 2, ∑ j : Fin 2, z (i, j) :=
        Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ => hz.1 _)
          (Finset.mem_univ i)
      _ = 1 := by simpa only [Fintype.sum_prod_type] using hz.2
  have hCol (z : G → ℝ) (hz : z ∈ gameteSimplex 2 2) (j : Fin 2) :
      col z j ∈ Icc (0 : ℝ) 1 := by
    refine ⟨Finset.sum_nonneg (fun _ _ => hz.1 _), ?_⟩
    calc
      col z j ≤ ∑ j : Fin 2, ∑ i : Fin 2, z (i, j) :=
        Finset.single_le_sum (f := fun j : Fin 2 => ∑ i : Fin 2, z (i, j))
          (fun j _ => Finset.sum_nonneg fun i _ => hz.1 (i, j)) (Finset.mem_univ j)
      _ = 1 := by rw [Finset.sum_comm]; simpa only [Fintype.sum_prod_type] using hz.2
  have hSum (z : G → ℝ) (hz : z ∈ gameteSimplex 2 2) :
      z (0, 0) + z (0, 1) + z (1, 0) + z (1, 1) = 1 := by
    simpa only [Fintype.sum_prod_type, Fin.sum_univ_two, add_assoc] using hz.2
  have hDet (z : G → ℝ) (hz : z ∈ gameteSimplex 2 2) :
      D z = z (0, 0) * z (1, 1) - z (0, 1) * z (1, 0) := by
    have hh : z (1, 1) = 1 - z (0, 0) - z (0, 1) - z (1, 0) := by linarith [hSum z hz]
    dsimp [D, row, col]
    simp only [Fin.sum_univ_two]
    rw [hh]
    ring
  have hDabs (z : G → ℝ) (hz : z ∈ gameteSimplex 2 2) : |D z| ≤ (1 / 4 : ℝ) := by
    have h00 := hz.1 (0, 0)
    have h01 := hz.1 (0, 1)
    have h10 := hz.1 (1, 0)
    have h11 := hz.1 (1, 1)
    have hsum := hSum z hz
    have hp1 : z (0, 0) * z (1, 1) ≤ (1 / 4 : ℝ) := by
      have hh : 0 ≤ (1 - (z (0, 0) + z (1, 1))) *
          (1 + (z (0, 0) + z (1, 1))) := mul_nonneg (by linarith) (by linarith)
      nlinarith [sq_nonneg (z (0, 0) - z (1, 1))]
    have hp2 : z (0, 1) * z (1, 0) ≤ (1 / 4 : ℝ) := by
      have hh : 0 ≤ (1 - (z (0, 1) + z (1, 0))) *
          (1 + (z (0, 1) + z (1, 0))) := mul_nonneg (by linarith) (by linarith)
      nlinarith [sq_nonneg (z (0, 1) - z (1, 0))]
    rw [hDet z hz, abs_le]
    constructor <;> nlinarith [mul_nonneg h00 h11, mul_nonneg h01 h10]
  let px : MvPolynomial G ℝ := (margA 0 - C (row (z0 : G → ℝ) 0)) ^ 2
  let py : MvPolynomial G ℝ := (margB 0 - C (col (z0 : G → ℝ) 0)) ^ 2
  have htwo (g : G) : pderiv g (2 : MvPolynomial G ℝ) = 0 := (pderiv g).map_natCast 2
  have hGenX (z : G → ℝ) (hz : z ∈ gameteSimplex 2 2) :
      MvPolynomial.eval z (A px) = 2 * row z 0 * (1 - row z 0) := by
    have hh : z (1, 1) = 1 - z (0, 0) - z (0, 1) - z (1, 0) := by linarith [hSum z hz]
    norm_num [A, px, twoLocusGenerator, neutralGenerator, neutralDrift, pow_two,
      Derivation.leibniz, map_sub, pderiv_margA, pderiv_C, pderiv_one, apply_ite,
      Fintype.sum_prod_type, Fin.sum_univ_two, margA, margB, row, htwo]
    rw [hh]
    ring
  have hGenY (z : G → ℝ) (hz : z ∈ gameteSimplex 2 2) :
      MvPolynomial.eval z (A py) = 2 * col z 0 * (1 - col z 0) := by
    have hh : z (1, 1) = 1 - z (0, 0) - z (0, 1) - z (1, 0) := by linarith [hSum z hz]
    norm_num [A, py, twoLocusGenerator, neutralGenerator, neutralDrift, pow_two,
      Derivation.leibniz, map_sub, pderiv_margB, pderiv_C, pderiv_one, apply_ite,
      Fintype.sum_prod_type, Fin.sum_univ_two, margA, margB, col, htwo]
    rw [hh]
    ring
  have hX (t : ℝ≥0) :
      (∫ w : E, (row (w t) 0 - row (z0 : G → ℝ) 0) ^ 2 ∂P) ≤ (t : ℝ) / 2 := by
    have hh := hExpected px (1 / 2) (fun z hz => by
      rw [hGenX z hz]
      nlinarith [sq_nonneg (row z 0 - 1 / 2)]) t
    have he (z : G → ℝ) : MvPolynomial.eval z px =
        (row z 0 - row (z0 : G → ℝ) 0) ^ 2 := by simp [px, margA, row]
    simpa only [he, sub_self, zero_pow (by norm_num : 2 ≠ 0), zero_add, one_div_mul_eq_div]
      using hh
  have hY (t : ℝ≥0) :
      (∫ w : E, (col (w t) 0 - col (z0 : G → ℝ) 0) ^ 2 ∂P) ≤ (t : ℝ) / 2 := by
    have hh := hExpected py (1 / 2) (fun z hz => by
      rw [hGenY z hz]
      nlinarith [sq_nonneg (col z 0 - 1 / 2)]) t
    have he (z : G → ℝ) : MvPolynomial.eval z py =
        (col z 0 - col (z0 : G → ℝ) 0) ^ 2 := by simp [py, margB, col]
    simpa only [he, sub_self, zero_pow (by norm_num : 2 ≠ 0), zero_add, one_div_mul_eq_div]
      using hh
  have hNeutral (p : MvPolynomial G ℝ) :
      twoLocusGenerator 0 0 rho piA piB i0 0 p =
        twoLocusGenerator 0 0 rho (fun _ : Fin 2 => (1 / 2 : ℝ))
          (fun _ : Fin 2 => (1 / 2 : ℝ)) (0 : Fin 2) 0 p := by
    simp [twoLocusGenerator, neutralGenerator, neutralDrift]
  have hPc : IsProbabilityMeasure P ∧
      (∀ᵐ w ∂P, w 0 = (z0 : G → ℝ)) ∧
      (∀ᵐ w ∂P, ∀ t : ℝ≥0, w t ∈ gameteSimplex 2 2) ∧
      (∀ p : MvPolynomial G ℝ, ∀ u t : ℝ≥0, u ≤ t →
        ∀ (k : ℕ) (r : Fin k → ℝ≥0), (∀ l, r l ≤ u) →
        ∀ h : (Fin k → G → ℝ) →ᵇ ℝ,
          (∫ w, (MvPolynomial.eval (w t) p - MvPolynomial.eval (w u) p -
            ∫ v in (u : ℝ)..t, MvPolynomial.eval (w v.toNNReal)
              (twoLocusGenerator 0 0 rho (fun _ => (1 / 2 : ℝ))
                (fun _ => (1 / 2 : ℝ)) (0 : Fin 2) 0 p)) *
              h (fun l => w (r l)) ∂P) = 0) := by
    refine ⟨hP.1, hP.2.1, hP.2.2.1, ?_⟩
    intro p u t hut k r hr h
    rw [← hNeutral p]
    exact hP.2.2.2 p u t hut k r hr h
  let tau : ℝ≥0 := ((s : ℝ) / rho).toNNReal
  have htau : (tau : ℝ) = (s : ℝ) / rho := Real.coe_toNNReal _ (by positivity)
  have hClock : rho * (tau : ℝ) = (s : ℝ) := by rw [htau]; field_simp [hRho.ne']
  let b : ℝ := Real.exp (-(s : ℝ))
  let d0 : ℝ := D (z0 : G → ℝ)
  have hb0 : 0 ≤ b := (Real.exp_pos _).le
  have hb1 : b ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr s.coe_nonneg)
  have hb2 : b ^ 2 ≤ 1 := by nlinarith
  have hd0 : d0 ^ 2 ≤ (1 / 16 : ℝ) := by
    have hh := (sq_le_sq₀ (abs_nonneg d0) (by norm_num : 0 ≤ (1 / 4 : ℝ))).mpr
      (hDabs (z0 : G → ℝ) z0.property)
    nlinarith [sq_abs d0]
  have hDc : Continuous D := by dsimp [D, row, col]; fun_prop
  have hDi : Integrable (fun w : E => D (w tau)) P := hIntFun D hDc tau
  have hD2i : Integrable (fun w : E => D (w tau) ^ 2) P := hIntFun _ (hDc.pow 2) tau
  have hDerrI : Integrable (fun w : E => (D (w tau) - b * d0) ^ 2) P :=
    hIntFun _ ((hDc.sub continuous_const).pow 2) tau
  have hInitD : (∫ w : E, D (w 0) ∂P) = d0 := by
    have he : (fun w : E => D (w 0)) =ᵐ[P] fun _ => d0 := by
      filter_upwards [hP.2.1] with w hw
      rw [hw]
    rw [integral_congr_ae he]
    simp
  have hMean : (∫ w : E, D (w tau) ∂P) = d0 * b * Real.exp (-2 * (tau : ℝ)) := by
    have hPi : ∑ i : Fin 2, (1 / 2 : ℝ) = 1 := by norm_num [Fin.sum_univ_two]
    have hh := twoLocus_ld_history_relaxation (thetaA := 0) (thetaB := 0)
      (by norm_num) (by norm_num) hRho.le hPi hPi (0 : Fin 2) (0 : Fin 2) (0 : Fin 2)
      hPc 0 tau (by positivity) 0 Fin.elim0 (fun l => l.elim0)
      (BoundedContinuousFunction.const _ 1)
    have hh' : (∫ w : E, D (w tau) ∂P) = Real.exp (-(2 + rho) * (tau : ℝ)) *
        (∫ w : E, D (w 0) ∂P) := by
      convert! hh using 1 <;> simp [D, row, col] <;> rfl
    rw [hInitD] at hh'
    have he : -(2 + rho) * (tau : ℝ) = -(s : ℝ) + -2 * (tau : ℝ) := by
      nlinarith [hClock]
    rw [he, Real.exp_add] at hh'
    dsimp only [b]
    linarith
  let lam : ℝ := 6 + 2 * rho
  have hlam : 0 < lam := by dsimp [lam]; linarith
  have hForce : ((5 / 8 : ℝ) / lam) * (1 - Real.exp (-lam * (tau : ℝ))) ≤
      (5 / 8 : ℝ) * (tau : ℝ) := by
    have hg : 1 - Real.exp (-lam * (tau : ℝ)) ≤ lam * (tau : ℝ) := by
      have hh := Real.add_one_le_exp (-lam * (tau : ℝ))
      linarith
    have hh := mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ (5 / 8 : ℝ) / lam)
    convert! hh using 1
    field_simp [hlam.ne']
  have hq : (∫ w : E, D (w tau) ^ 2 ∂P) ≤
      Real.exp (-lam * (tau : ℝ)) * d0 ^ 2 + (5 / 8 : ℝ) * (tau : ℝ) := by
    have hh := (twoLocus_ld_secondMoment_recombination_bound hRho.le i0 hP tau).2
    have hh' : (∫ w : E, D (w tau) ^ 2 ∂P) ≤
        Real.exp (-lam * (tau : ℝ)) * d0 ^ 2 +
          ((5 / 8 : ℝ) / lam) * (1 - Real.exp (-lam * (tau : ℝ))) := by
      convert! hh using 1
    exact hh'.trans (add_le_add le_rfl hForce)
  have hExp : Real.exp (-lam * (tau : ℝ)) ≤ b ^ 2 := by
    have he : b ^ 2 = Real.exp (-2 * (s : ℝ)) := by
      dsimp [b]
      rw [pow_two, ← Real.exp_add]
      congr 1
      ring
    rw [he]
    apply Real.exp_le_exp.mpr
    dsimp only [lam]
    nlinarith [tau.coe_nonneg, hClock]
  have hq' : (∫ w : E, D (w tau) ^ 2 ∂P) ≤
      b ^ 2 * d0 ^ 2 + (5 / 8 : ℝ) * (tau : ℝ) :=
    hq.trans (add_le_add (mul_le_mul_of_nonneg_right hExp (sq_nonneg d0)) le_rfl)
  have hDerr : (∫ w : E, (D (w tau) - b * d0) ^ 2 ∂P) ≤ (7 / 8 : ℝ) * (tau : ℝ) := by
    have heq : (∫ w : E, (D (w tau) - b * d0) ^ 2 ∂P) =
        (∫ w : E, D (w tau) ^ 2 ∂P) - 2 * b * d0 * (∫ w : E, D (w tau) ∂P) +
          (b * d0) ^ 2 := by
      calc
        _ = ∫ w : E, D (w tau) ^ 2 - (2 * b * d0) * D (w tau) + (b * d0) ^ 2 ∂P := by
          apply integral_congr_ae
          exact Eventually.of_forall fun w => by ring
        _ = _ := by
          rw [integral_add
              (f := fun w : E => D (w tau) ^ 2 - (2 * b * d0) * D (w tau))
              (g := fun _ : E => (b * d0) ^ 2)
              (hD2i.sub (hDi.const_mul (2 * b * d0))) (integrable_const _),
            integral_sub (f := fun w : E => D (w tau) ^ 2)
              (g := fun w : E => (2 * b * d0) * D (w tau))
              hD2i (hDi.const_mul (2 * b * d0)), integral_const_mul]
          simp
    have hg0 : 0 ≤ 1 - Real.exp (-2 * (tau : ℝ)) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [tau.coe_nonneg]))
    have hg1 : 1 - Real.exp (-2 * (tau : ℝ)) ≤ 2 * (tau : ℝ) := by
      have hh := Real.add_one_le_exp (-2 * (tau : ℝ))
      linarith
    have hc : 2 * b ^ 2 * d0 ^ 2 ≤ (1 / 8 : ℝ) := by
      have hh := mul_le_mul hb2 hd0 (sq_nonneg d0) zero_le_one
      nlinarith
    have hh := mul_le_mul hc hg1 hg0 (by norm_num : 0 ≤ (1 / 8 : ℝ))
    rw [heq, hMean]
    nlinarith only [hq', hh]
  let Err : (G → ℝ) → ℝ := fun z => ∑ g : G, (z g - Phi s (z0 : G → ℝ) g) ^ 2
  have hPoint (z : G → ℝ) (hz : z ∈ gameteSimplex 2 2) : Err z ≤
      16 * (row z 0 - row (z0 : G → ℝ) 0) ^ 2 +
        16 * (col z 0 - col (z0 : G → ℝ) 0) ^ 2 + 8 * (D z - b * d0) ^ 2 := by
    exact twoLocus_biallelic_quadratic_tracking_le ⟨z, hz⟩ z0 b
  have hErrc : Continuous Err := by dsimp [Err]; fun_prop
  have hErrI : Integrable (fun w : E => Err (w tau)) P := hIntFun Err hErrc tau
  have hR0c : Continuous (fun z : G → ℝ => row z 0) := by dsimp [row]; fun_prop
  have hC0c : Continuous (fun z : G → ℝ => col z 0) := by dsimp [col]; fun_prop
  have hDxI : Integrable (fun w : E => (row (w tau) 0 - row (z0 : G → ℝ) 0) ^ 2) P :=
    hIntFun _ ((hR0c.sub continuous_const).pow 2) tau
  have hDyI : Integrable (fun w : E => (col (w tau) 0 - col (z0 : G → ℝ) 0) ^ 2) P :=
    hIntFun _ ((hC0c.sub continuous_const).pow 2) tau
  have hDomI : Integrable (fun w : E =>
      16 * (row (w tau) 0 - row (z0 : G → ℝ) 0) ^ 2 +
        16 * (col (w tau) 0 - col (z0 : G → ℝ) 0) ^ 2 +
        8 * (D (w tau) - b * d0) ^ 2) P :=
    ((hDxI.const_mul 16).add (hDyI.const_mul 16)).add (hDerrI.const_mul 8)
  have hPointAE : ∀ᵐ w : E ∂P, Err (w tau) ≤
      16 * (row (w tau) 0 - row (z0 : G → ℝ) 0) ^ 2 +
        16 * (col (w tau) 0 - col (z0 : G → ℝ) 0) ^ 2 +
        8 * (D (w tau) - b * d0) ^ 2 := by
    filter_upwards [hP.2.2.1] with w hw
    exact hPoint _ (hw tau)
  have hMono := integral_mono_ae (μ := P) hErrI hDomI hPointAE
  rw [integral_add
      (f := fun w : E => 16 * (row (w tau) 0 - row (z0 : G → ℝ) 0) ^ 2 +
        16 * (col (w tau) 0 - col (z0 : G → ℝ) 0) ^ 2)
      (g := fun w : E => 8 * (D (w tau) - b * d0) ^ 2)
      ((hDxI.const_mul 16).add (hDyI.const_mul 16)) (hDerrI.const_mul 8),
    integral_add
      (f := fun w : E => 16 * (row (w tau) 0 - row (z0 : G → ℝ) 0) ^ 2)
      (g := fun w : E => 16 * (col (w tau) 0 - col (z0 : G → ℝ) 0) ^ 2)
      (hDxI.const_mul 16) (hDyI.const_mul 16),
    integral_const_mul, integral_const_mul, integral_const_mul] at hMono
  have hFinal : (∫ w : E, Err (w tau) ∂P) ≤ 23 * (tau : ℝ) := by
    linarith only [hMono, hX tau, hY tau, hDerr]
  refine ⟨?_, ?_⟩
  · convert! hErrI using 1
  · have hh : 23 * (tau : ℝ) = 23 * (s : ℝ) / rho := by rw [htau]; ring
    rw [hh] at hFinal
    convert! hFinal using 1

end Rhone.Diffusion
