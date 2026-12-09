/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/


module

public import Rhone.Diffusion.TwoLocus.SelectedConditioning
public import Rhone.Diffusion.Hitchhiking.RecombinationLeakage
public import Rhone.Diffusion.TwoLocus.MarginalGenerator
public import Rhone.Diffusion.KimuraScaleFactor
public import Mathlib.Analysis.Calculus.ContDiff.Polynomial
public import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# Smooth normalized founder leakage score -/

@[expose] public section

namespace Rhone.Diffusion

open MeasureTheory MvPolynomial Polynomial Filter Topology Set
open scoped NNReal ENNReal BoundedContinuousFunction

theorem twoLocus_normalized_leakage_score_supermartingale
    {KA KB : ℕ} {sigma rho : ℝ} (hRho : 0 ≤ rho)
    {piA : Fin KA → ℝ} {piB : Fin KB → ℝ}
    {i0 : Fin KA} {j0 : Fin KB}
    {x0 : Fin KA × Fin KB → ℝ}
    {P : Measure C(ℝ≥0, Fin KA × Fin KB → ℝ)}
    (hP : IsProbabilityMeasure P ∧
      (∀ᵐ w ∂P, w 0 = x0) ∧
      (∀ᵐ w ∂P, ∀ t : ℝ≥0, w t ∈ gameteSimplex KA KB) ∧
      (∀ f : MvPolynomial (Fin KA × Fin KB) ℝ,
        ∀ s t : ℝ≥0, s ≤ t →
        ∀ (k : ℕ) (r : Fin k → ℝ≥0), (∀ j, r j ≤ s) →
        ∀ h : (Fin k → Fin KA × Fin KB → ℝ) →ᵇ ℝ,
          (∫ w, (MvPolynomial.eval (w t) f - MvPolynomial.eval (w s) f -
            ∫ u in (s : ℝ)..t, MvPolynomial.eval (w u.toNNReal)
              (twoLocusGenerator 0 0 rho piA piB i0 sigma f)) *
              h (fun j => w (r j)) ∂P) = 0))
    (d : ℝ → ℝ) (hd : ContDiff ℝ 2 d)
    (hfactor : ∀ y : ℝ, y * d y = kimuraFixationFn (sigma / 2) y) :
    let Y : (Fin KA × Fin KB → ℝ) → ℝ :=
      fun z => MvPolynomial.eval z (margA (KB := KB) i0)
    let Z : (Fin KA × Fin KB → ℝ) → ℝ :=
      fun z => ∑ j ∈ Finset.univ.erase j0, z (i0, j)
    let S : (Fin KA × Fin KB → ℝ) → ℝ := fun z =>
      Z z * d (Y z) + (rho / 2) *
        kimuraFixationFn (sigma / 2) (Y z) * (1 - Y z)
    (∀ z ∈ gameteSimplex KA KB, S z ∈ Set.Icc (0 : ℝ) (1 + rho / 2)) ∧
      ∀ s t : ℝ≥0, s ≤ t →
      ∀ (k : ℕ) (r : Fin k → ℝ≥0), (∀ j, r j ≤ s) →
      ∀ h : (Fin k → Fin KA × Fin KB → ℝ) →ᵇ ℝ,
        (∀ z, 0 ≤ h z) →
        (∫ w, (S (w t) - S (w s)) * h (fun j => w (r j)) ∂P) ≤ 0 := by
  classical
  let G := Fin KA × Fin KB
  let E := C(ℝ≥0, G → ℝ)
  let Y : (G → ℝ) → ℝ := fun z => MvPolynomial.eval z (margA (KB := KB) i0)
  let J := Finset.univ.erase j0
  let Z : (G → ℝ) → ℝ := fun z => ∑ j ∈ J, z (i0, j)
  let M : (G → ℝ) → ℝ := fun z => ∑ j ∈ J, ∑ i, z (i, j)
  let hp := kimuraFixationFn (sigma / 2)
  let g : ℝ → ℝ := fun y => (rho / 2) * hp y * (1-y)
  let S : (G → ℝ) → ℝ := fun z => Z z * d (Y z) + g (Y z)
  have hfac (y : ℝ) : y*d y=hp y := hfactor y
  have : IsProbabilityMeasure P := hP.1
  have hYc : Continuous Y := MvPolynomial.continuous_eval _
  have hZc : Continuous Z := by dsimp [Z]; fun_prop
  have hMc : Continuous M := by dsimp [M]; fun_prop
  have hgeom {z : G → ℝ} (hz : z ∈ gameteSimplex KA KB) :
      0 ≤ Z z ∧ Z z ≤ Y z ∧ 0 ≤ Y z ∧ Y z ≤ 1 ∧
      0 ≤ M z - Z z ∧ M z - Z z ≤ 1 - Y z := by
    have hy : Y z = ∑ j, z (i0,j) := by simp [Y, margA]
    have hz0 : 0 ≤ Z z := Finset.sum_nonneg fun j _ => hz.1 _
    have hzy : Z z ≤ Y z := by
      rw [hy]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset j0 Finset.univ)
        (fun j _ _ => hz.1 _)
    have hy0 : 0 ≤ Y z := by rw [hy]; exact Finset.sum_nonneg fun j _ => hz.1 _
    have hy1 : Y z ≤ 1 := by
      rw [hy]
      calc
        _ ≤ ∑ i, ∑ j, z (i,j) := Finset.single_le_sum
          (fun i _ => Finset.sum_nonneg fun j _ => hz.1 _) (Finset.mem_univ i0)
        _ = 1 := by simpa only [Fintype.sum_prod_type] using hz.2
    let v : Fin KA → ℝ := fun i => ∑ j ∈ J, z (i,j)
    have hv (i : Fin KA) : 0 ≤ v i := Finset.sum_nonneg fun j _ => hz.1 _
    have hvr (i : Fin KA) : v i ≤ ∑ j, z (i,j) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset j0 Finset.univ)
        (fun j _ _ => hz.1 _)
    have hms : M z = ∑ i, v i := by dsimp [M, v]; rw [Finset.sum_comm]
    have he := Finset.sum_erase_add Finset.univ v (Finset.mem_univ i0)
    have he' := Finset.sum_erase_add Finset.univ (fun i => ∑ j, z (i,j))
      (Finset.mem_univ i0)
    have ht : (∑ i, ∑ j, z (i,j)) = 1 := by
      simpa only [Fintype.sum_prod_type] using hz.2
    have hv0 : 0 ≤ ∑ i ∈ Finset.univ.erase i0, v i := Finset.sum_nonneg fun i _ => hv i
    have hv1 : (∑ i ∈ Finset.univ.erase i0, v i) ≤
        ∑ i ∈ Finset.univ.erase i0, ∑ j, z (i,j) := Finset.sum_le_sum fun i _ => hvr i
    change (∑ i ∈ Finset.univ.erase i0, v i) + Z z = ∑ i, v i at he
    rw [← hy] at he'
    rw [ht] at he'
    exact ⟨hz0,hzy,hy0,hy1,by linarith,by linarith⟩
  let e (p : ℝ[X]) : MvPolynomial G ℝ := p.eval₂ MvPolynomial.C (margA (KB := KB) i0)
  let zpoly : MvPolynomial G ℝ := ∑ j ∈ J, MvPolynomial.X (i0,j)
  have heval (p : ℝ[X]) (z : G → ℝ) : MvPolynomial.eval z (e p) = p.eval (Y z) := by
    simp [e, Y, Polynomial.eval₂_eq_sum, Polynomial.eval_eq_sum, Polynomial.sum]
  have hzval (z : G → ℝ) : MvPolynomial.eval z zpoly = Z z := by simp [zpoly, Z]
  have hchain (D : Derivation ℝ (MvPolynomial G ℝ) (MvPolynomial G ℝ)) (p : ℝ[X]) :
      D (e p) = e p.derivative * D (margA (KB := KB) i0) := by
    simpa only [e, Polynomial.aeval_def, smul_eq_mul, MvPolynomial.algebraMap_eq]
      using D.map_aeval p (margA (KB := KB) i0)
  have hpart (k : G) (p : ℝ[X]) :
      pderiv k (e p) = if k.1 = i0 then e p.derivative else 0 := by
    rw [hchain, pderiv_margA]
    split_ifs <;> simp
  have hzpart (k : G) : pderiv k zpoly =
      if k.1 = i0 ∧ k.2 ∈ J then 1 else 0 := by
    dsimp [zpoly]
    simp only [map_sum, pderiv_X]
    rcases k with ⟨i,j⟩
    by_cases hi : i = i0
    · subst i
      have he (l : Fin KB) : ((i0,l) : G) = (i0,j) ↔ l=j :=
        ⟨fun hh => congrArg Prod.snd hh, fun hh => hh ▸ rfl⟩
      simp only [Pi.single_apply, he]
      by_cases hj : j ∈ J <;> simp [hj]
    · have he (l : Fin KB) : ((i0,l) : G) ≠ (i,j) :=
        fun hh => hi (congrArg Prod.fst hh).symm
      simp [he, hi]
  have hprod (z : G → ℝ) (f q : MvPolynomial G ℝ) :
      MvPolynomial.eval z (twoLocusGenerator 0 0 rho piA piB i0 sigma (f*q)) =
        MvPolynomial.eval z (twoLocusGenerator 0 0 rho piA piB i0 sigma f) *
          MvPolynomial.eval z q +
        MvPolynomial.eval z f *
          MvPolynomial.eval z (twoLocusGenerator 0 0 rho piA piB i0 sigma q) +
        ∑ i, ∑ j, z i * ((if i=j then 1 else 0)-z j) *
          (MvPolynomial.eval z (pderiv i f) * MvPolynomial.eval z (pderiv j q) +
            MvPolynomial.eval z (pderiv j f) * MvPolynomial.eval z (pderiv i q)) := by
    let a (i j : G) := z i * ((if i=j then 1 else 0)-z j)
    have h2 (i j : G) : a i j * MvPolynomial.eval z (pderiv i (pderiv j (f*q))) =
        (a i j * MvPolynomial.eval z (pderiv i (pderiv j f))) * MvPolynomial.eval z q +
        MvPolynomial.eval z f * (a i j * MvPolynomial.eval z (pderiv i (pderiv j q))) +
        a i j * (MvPolynomial.eval z (pderiv i f) * MvPolynomial.eval z (pderiv j q) +
          MvPolynomial.eval z (pderiv j f) * MvPolynomial.eval z (pderiv i q)) := by
      simp only [MvPolynomial.pderiv_mul, map_add, map_mul]
      ring
    have h1 (i : G) : MvPolynomial.eval z (neutralDrift 0 0 rho piA piB i) *
        MvPolynomial.eval z (pderiv i (f*q)) =
        (MvPolynomial.eval z (neutralDrift 0 0 rho piA piB i) *
          MvPolynomial.eval z (pderiv i f)) * MvPolynomial.eval z q +
        MvPolynomial.eval z f * (MvPolynomial.eval z (neutralDrift 0 0 rho piA piB i) *
          MvPolynomial.eval z (pderiv i q)) := by
      simp only [MvPolynomial.pderiv_mul, map_add, map_mul]
      ring
    simp only [twoLocusGenerator, neutralGenerator, map_add, map_sum, map_mul,
      MvPolynomial.eval_X, MvPolynomial.eval_C, map_sub]
    change ((∑ i, ∑ j, a i j * MvPolynomial.eval z (pderiv i (pderiv j (f*q)))) +
      ∑ i, MvPolynomial.eval z (neutralDrift 0 0 rho piA piB i) *
        MvPolynomial.eval z (pderiv i (f*q))) +
      sigma * MvPolynomial.eval z (selDrift i0 (f*q)) = _
    simp_rw [h2, h1, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
    rw [Derivation.leibniz]
    simp only [map_add, smul_eq_mul, map_mul]
    dsimp only [a]
    ring
  have hrow (z : G → ℝ) (i : G) :
      (∑ j : G, z i * ((if i=j then 1 else 0)-z j) *
        (if j.1=i0 then 1 else 0)) =
        z i * ((if i.1=i0 then 1 else 0)-Y z) := by
    have hy : (∑ j : G, z j * (if j.1=i0 then 1 else 0)) = Y z := by
      dsimp only [G] at *
      rw [Fintype.sum_prod_type]
      simp [Y, margA, mul_ite, Finset.sum_ite_irrel]
    have he : (∑ j : G, (if i=j then (1 : ℝ) else 0) *
        (if j.1=i0 then 1 else 0)) = (if i.1=i0 then 1 else 0) := by
      simp only [ite_mul, one_mul, zero_mul]
      exact Fintype.sum_ite_eq i (fun j : G => if j.1=i0 then (1 : ℝ) else 0)
    calc
      _ = ∑ j : G, z i * ((if i=j then 1 else 0) *
          (if j.1=i0 then 1 else 0) - z j * (if j.1=i0 then 1 else 0)) := by
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = z i * ((∑ j : G, (if i=j then 1 else 0) *
          (if j.1=i0 then 1 else 0)) - ∑ j : G, z j * (if j.1=i0 then 1 else 0)) := by
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      _ = _ := by rw [he, hy]
  have hIZsum (z : G → ℝ) :
      (∑ i : G, z i * (if i.1=i0 ∧ i.2∈J then 1 else 0)) = Z z := by
    dsimp only [G] at *
    rw [Fintype.sum_prod_type]
    simp [Z, mul_ite, ite_and, Finset.sum_ite_irrel]
  have hcross (z : G → ℝ) (p : ℝ[X]) :
      (∑ i, ∑ j, z i * ((if i=j then 1 else 0)-z j) *
        (MvPolynomial.eval z (pderiv i zpoly) * MvPolynomial.eval z (pderiv j (e p)) +
          MvPolynomial.eval z (pderiv j zpoly) * MvPolynomial.eval z (pderiv i (e p)))) =
        2 * Z z * (1-Y z) * p.derivative.eval (Y z) := by
    let a (i j : G) := z i * ((if i=j then 1 else 0)-z j)
    let I (i : G) : ℝ := if i.1=i0 ∧ i.2∈J then 1 else 0
    let B (i : G) : ℝ := if i.1=i0 then 1 else 0
    have has (i j : G) : a i j = a j i := by
      dsimp [a]
      by_cases he : i=j
      · subst j; rfl
      · simp only [he, Ne.symm he, ite_false, zero_sub]
        ring
    have hz (i : G) : MvPolynomial.eval z (pderiv i zpoly) = I i := by
      rw [hzpart]
      dsimp [I]
      split_ifs <;> simp
    have hp (i : G) : MvPolynomial.eval z (pderiv i (e p)) =
        B i * p.derivative.eval (Y z) := by
      rw [hpart]
      dsimp [B]
      split_ifs <;> simp [heval]
    have hone : (∑ i, ∑ j, a i j * (I i * B j)) = Z z * (1-Y z) := by
      calc
        _ = ∑ i, I i * ∑ j, a i j * B j := by
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          ring
        _ = ∑ i, I i * (z i * ((if i.1=i0 then 1 else 0)-Y z)) := by
          simp only [a, B, hrow]
        _ = ∑ i, z i * I i * (1-Y z) := by
          apply Finset.sum_congr rfl
          intro i _
          by_cases hi : i.1=i0 ∧ i.2∈J
          · simp [I, hi]
          · simp [I, hi]
        _ = Z z * (1-Y z) := by rw [← Finset.sum_mul]; exact congrArg (· * (1-Y z)) (hIZsum z)
    have htwo : (∑ i, ∑ j, a i j * (I j * B i)) = Z z * (1-Y z) := by
      rw [Finset.sum_comm]
      simpa only [has] using hone
    simp_rw [hz, hp]
    calc
      _ = ((∑ i, ∑ j, a i j * (I i * B j)) +
          ∑ i, ∑ j, a i j * (I j * B i)) * p.derivative.eval (Y z) := by
        rw [add_mul]
        simp only [Finset.sum_mul]
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j _
        dsimp only [a]
        ring
      _ = _ := by rw [hone, htwo]; ring
  have hzgen (z : G → ℝ) :
      MvPolynomial.eval z (twoLocusGenerator 0 0 rho piA piB i0 sigma zpoly) =
        sigma * Z z * (1-Y z) + rho * (Y z * M z - Z z) := by
    have hcoord (j : Fin KB) :
        MvPolynomial.eval z (twoLocusGenerator 0 0 rho piA piB i0 sigma (MvPolynomial.X (i0,j))) =
          sigma * z (i0,j) * (1-Y z) +
            rho * (Y z * (∑ i, z (i,j)) - z (i0,j)) := by
      simp [twoLocusGenerator, neutralGenerator, neutralDrift, selDrift_X,
        margA, margB, Pi.single_apply, apply_ite, Y]
      ring
    have hsum : twoLocusGenerator 0 0 rho piA piB i0 sigma zpoly =
        ∑ j ∈ J, twoLocusGenerator 0 0 rho piA piB i0 sigma (MvPolynomial.X (i0,j)) := by
      simp_rw [twoLocusGenerator_eq_simplexDiffusionOp]
      change simplexDiffusionOpLin (twoLocusDrift 0 0 rho piA piB i0 sigma)
        (∑ j ∈ J, MvPolynomial.X (i0,j)) =
          ∑ j ∈ J, simplexDiffusionOpLin (twoLocusDrift 0 0 rho piA piB i0 sigma)
            (MvPolynomial.X (i0,j))
      rw [map_sum]
    rw [hsum, map_sum]
    simp only [hcoord, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.sum_mul]
    dsimp [Z, M]
  have hpgen (z : G → ℝ) (hz : z ∈ gameteSimplex KA KB) (p : ℝ[X]) :
      MvPolynomial.eval z (twoLocusGenerator 0 0 rho piA piB i0 sigma (e p)) =
        Y z * (1-Y z) * p.derivative.derivative.eval (Y z) +
          sigma * Y z * (1-Y z) * p.derivative.eval (Y z) := by
    let pb : Fin KB → ℝ := fun j => if j=j0 then 1 else 0
    have hpb : ∑ j, pb j = 1 := by simp [pb]
    have he := twoLocusGenerator_favoredMarginal_half 0 0 rho piA hpb i0 sigma hz.2 p
    have hpi : twoLocusGenerator 0 0 rho piA pb i0 sigma (e p) =
        twoLocusGenerator 0 0 rho piA piB i0 sigma (e p) := by
      simp [twoLocusGenerator, neutralGenerator, neutralDrift]
    change MvPolynomial.eval z (twoLocusGenerator 0 0 rho piA pb i0 sigma (e p)) / 2 =
      wfSelectionMutationGenerator (sigma/2) (0* piA i0) (0*(1-piA i0))
        (fun y => p.eval y) (Y z) at he
    rw [hpi, wfSelectionMutationGenerator, wfGenerator_eval] at he
    simp only [zero_mul, sub_zero, zero_div, add_zero, Polynomial.deriv] at he
    linear_combination 2 * he
  have hadd (f q : MvPolynomial G ℝ) :
      twoLocusGenerator 0 0 rho piA piB i0 sigma (f+q) =
        twoLocusGenerator 0 0 rho piA piB i0 sigma f +
          twoLocusGenerator 0 0 rho piA piB i0 sigma q := by
    simp only [twoLocusGenerator, neutralGenerator, map_add, mul_add, Finset.sum_add_distrib]
    ring
  let bz (z : G → ℝ) := sigma * Z z * (1-Y z) + rho*(Y z*M z-Z z)
  let c1 (z : G → ℝ) := Z z*(1-Y z)*(sigma*Y z+2)
  let c2 (z : G → ℝ) := Z z*Y z*(1-Y z)
  let c3 (z : G → ℝ) := sigma*Y z*(1-Y z)
  let c4 (z : G → ℝ) := Y z*(1-Y z)
  let A (v q : ℝ → ℝ) (z : G → ℝ) := bz z * v (Y z) +
    c1 z * deriv v (Y z) + c2 z * deriv (deriv v) (Y z) +
    c3 z * deriv q (Y z) + c4 z * deriv (deriv q) (Y z)
  let F (v q : ℝ → ℝ) (z : G → ℝ) := Z z * v (Y z) + q (Y z)
  have hpoly (z : G → ℝ) (hz : z ∈ gameteSimplex KA KB) (p q : ℝ[X]) :
      MvPolynomial.eval z (twoLocusGenerator 0 0 rho piA piB i0 sigma
        (zpoly * e p + e q)) = A (fun y => p.eval y) (fun y => q.eval y) z := by
    rw [hadd, map_add, hprod, hzgen, hzval, heval, hpgen z hz p, hpgen z hz q, hcross]
    have hdv : deriv (fun y => p.eval y) = fun y => p.derivative.eval y :=
      funext fun y => p.deriv
    have hdq : deriv (fun y => q.eval y) = fun y => q.derivative.eval y :=
      funext fun y => q.deriv
    dsimp only [A, bz, c1, c2, c3, c4]
    rw [hdv, hdq]
    simp only [Polynomial.deriv]
    ring
  have happrox (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) : ∀ ε : ℝ, 0 < ε → ∃ p : ℝ[X],
      (∀ z ∈ Icc (0 : ℝ) 1, |p.eval z - f z| ≤ ε) ∧
      (∀ z ∈ Icc (0 : ℝ) 1, |p.derivative.eval z - deriv f z| ≤ ε) ∧
      (∀ z ∈ Icc (0 : ℝ) 1, |p.derivative.derivative.eval z - deriv (deriv f) z| ≤ ε) := by
    have hfd : Differentiable ℝ f := hf.differentiable (by norm_num)
    have hf1 : ContDiff ℝ 1 (deriv f) := hf.deriv' (n := 1)
    have hf1c := hf1.continuous
    have hf1d : Differentiable ℝ (deriv f) := hf1.differentiable (by norm_num)
    have hf2c := continuous_deriv_deriv_of_contDiff_two hf
    have herror : ∀ (δ : ℝ), 0 ≤ δ → ∀ (v v' : ℝ → ℝ),
        (∀ z, HasDerivAt v (v' z) z) → Continuous v' → v 0 = 0 →
        (∀ z ∈ Icc (0 : ℝ) 1, |v' z| ≤ δ) → ∀ z ∈ Icc (0 : ℝ) 1, |v z| ≤ δ := by
      intro δ hδ v v' hd hc hz hb z hzi
      have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (a := (0 : ℝ)) (b := z) (fun u _ => hd u) (hc.intervalIntegrable _ _)
      have hn := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := (0 : ℝ)) (b := z) (f := v') (C := δ) (fun u hu =>
          hb u ⟨(uIoc_of_le hzi.1 ▸ hu).1.le, (uIoc_of_le hzi.1 ▸ hu).2.trans hzi.2⟩)
      rw [he, hz, sub_zero, Real.norm_eq_abs, sub_zero, abs_of_nonneg hzi.1] at hn
      exact hn.trans (mul_le_of_le_one_right hδ hzi.2)
    have happrox : ∀ ε : ℝ, 0 < ε → ∃ p : ℝ[X],
        (∀ z ∈ Icc (0 : ℝ) 1, |p.eval z - f z| ≤ ε) ∧
        (∀ z ∈ Icc (0 : ℝ) 1, |p.derivative.eval z - deriv f z| ≤ ε) ∧
        (∀ z ∈ Icc (0 : ℝ) 1, |p.derivative.derivative.eval z - deriv (deriv f) z| ≤ ε) := by
      intro ε hε
      obtain ⟨q, hq⟩ := exists_polynomial_near_of_continuousOn 0 1
        (deriv (deriv f)) hf2c.continuousOn ε hε
      let p : ℝ[X] := Polynomial.C (f 0) + Polynomial.C (deriv f 0) * Polynomial.X +
        ∑ j ∈ Finset.range (q.natDegree + 1),
          Polynomial.C (q.coeff j / (((j : ℝ) + 1) * ((j : ℝ) + 2))) * Polynomial.X ^ (j + 2)
      have hp2 : p.derivative.derivative = q := by
        dsimp [p]
        simp only [derivative_add, derivative_C, derivative_C_mul_X,
          zero_add, derivative_sum, derivative_C_mul_X_pow]
        conv_rhs => rw [q.as_sum_range_C_mul_X_pow]
        apply Finset.sum_congr rfl
        intro j hj
        have h1 : (j : ℝ) + 1 ≠ 0 := by positivity
        have h2 : (j : ℝ) + 2 ≠ 0 := by positivity
        simp only [Nat.cast_add, Nat.cast_ofNat]
        congr 2
        field_simp
        simp [Nat.cast_add]
      have hp0 : p.eval 0 = f 0 := by simp [p, eval_finsetSum, pow_succ]
      have hp1 : p.derivative.eval 0 = deriv f 0 := by
        simp [p, eval_finsetSum, pow_succ]
      have hb2 : ∀ z ∈ Icc (0 : ℝ) 1,
          |p.derivative.derivative.eval z - deriv (deriv f) z| ≤ ε := by
        simpa only [hp2] using fun z hz => (hq z hz).le
      have hb1 : ∀ z ∈ Icc (0 : ℝ) 1,
          |p.derivative.eval z - deriv f z| ≤ ε := by
        apply herror ε hε.le (fun z => p.derivative.eval z - deriv f z)
          (fun z => p.derivative.derivative.eval z - deriv (deriv f) z)
        · intro z
          exact (p.derivative.hasDerivAt z).sub (hf1d z).hasDerivAt
        · exact p.derivative.derivative.continuous.sub hf2c
        · exact sub_eq_zero.mpr hp1
        · exact hb2
      refine ⟨p, ?_, hb1, hb2⟩
      apply herror ε hε.le (fun z => p.eval z - f z)
        (fun z => p.derivative.eval z - deriv f z)
      · intro z
        exact (p.hasDerivAt z).sub (hfd z).hasDerivAt
      · exact p.derivative.continuous.sub hf1c
      · exact sub_eq_zero.mpr hp0
      · exact hb1
    exact happrox
  have hFc (v q : ℝ → ℝ) (hv : Continuous v) (hq : Continuous q) : Continuous (F v q) :=
    (hZc.mul (hv.comp hYc)).add (hq.comp hYc)
  have hAc (v q : ℝ → ℝ) (hv : ContDiff ℝ 2 v) (hq : ContDiff ℝ 2 q) :
      Continuous (A v q) := by
    have hv0 := hv.continuous
    have hq0 := hq.continuous
    have hv1 : Continuous (deriv v) := (hv.deriv' (n := 1)).continuous
    have hq1 : Continuous (deriv q) := (hq.deriv' (n := 1)).continuous
    have hv2 := continuous_deriv_deriv_of_contDiff_two hv
    have hq2 := continuous_deriv_deriv_of_contDiff_two hq
    dsimp only [A, bz, c1, c2, c3, c4]
    fun_prop
  have hmix (v q : ℝ → ℝ) (hv : ContDiff ℝ 2 v) (hq : ContDiff ℝ 2 q) :
      ∀ s t : ℝ≥0, s ≤ t → ∀ (k : ℕ) (r : Fin k → ℝ≥0), (∀ j, r j ≤ s) →
      ∀ H : (Fin k → G → ℝ) →ᵇ ℝ,
      Integrable (fun w : E => (F v q (w t)-F v q (w s)-
        ∫ u in (s : ℝ)..t,A v q (w u.toNNReal))*H (fun j => w (r j))) P ∧
      (∫ w : E, (F v q (w t) - F v q (w s) -
        ∫ u in (s : ℝ)..t, A v q (w u.toNNReal)) * H (fun j => w (r j)) ∂P) = 0 := by
    intro s t hst k r hr H
    let HH : E → ℝ := fun w => H (fun j => w (r j))
    let defect (f g : ℝ → ℝ) (w : E) :=
      (F f g (w t) - F f g (w s) - ∫ u in (s : ℝ)..t, A f g (w u.toNNReal)) * HH w
    have hHHc : Continuous HH := H.continuous.comp
      (continuous_pi fun j => continuous_eval_const _)
    have hHHb : ∀ w, ‖HH w‖ ≤ ‖H‖ := fun w => H.norm_coe_le_norm _
    have hdefI (f g : ℝ → ℝ) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) :
        Integrable (defect f g) P := by
      obtain ⟨B, hB⟩ := (isCompact_gameteSimplex (KA := KA) (KB := KB)).exists_bound_of_continuousOn
        (hFc f g hf.continuous hg.continuous).continuousOn
      obtain ⟨D, hD⟩ := (isCompact_gameteSimplex (KA := KA) (KB := KB)).exists_bound_of_continuousOn
        (hAc f g hf hg).continuousOn
      have hgi (u : ℝ≥0) : Integrable (fun w : E => F f g (w u)) P := by
        apply Integrable.of_bound
          ((hFc f g hf.continuous hg.continuous).comp
            (continuous_eval_const u)).aestronglyMeasurable |B|
        filter_upwards [hP.2.2.1] with w hw
        exact (hB _ (hw u)).trans (le_abs_self B)
      have hJc : Continuous (fun w : E => ∫ u in (s : ℝ)..t, A f g (w u.toNNReal)) :=
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (f := fun (w : E) (u : ℝ) => A f g (w u.toNNReal))
          ((hAc f g hf hg).comp (continuous_eval.comp
            (continuous_fst.prodMk (continuous_real_toNNReal.comp continuous_snd)))) _ _
      have hJi : Integrable (fun w : E => ∫ u in (s : ℝ)..t, A f g (w u.toNNReal)) P := by
        apply Integrable.of_bound hJc.aestronglyMeasurable (|D| * |(t : ℝ)-s|)
        filter_upwards [hP.2.2.1] with w hw
        exact intervalIntegral.norm_integral_le_of_norm_le_const fun u _ =>
          (hD _ (hw _)).trans (le_abs_self D)
      exact ((hgi t).sub (hgi s) |>.sub hJi).mul_bdd hHHc.aestronglyMeasurable
        (ae_of_all _ hHHb)
    refine ⟨hdefI v q hv hq, ?_⟩
    let W (z : G → ℝ) := |bz z| + |c1 z| + |c2 z| + |c3 z| + |c4 z|
    have hWc : Continuous W := by dsimp [W, bz, c1, c2, c3, c4]; fun_prop
    obtain ⟨C, hC⟩ := (isCompact_gameteSimplex (KA := KA) (KB := KB)).exists_bound_of_continuousOn
      hWc.continuousOn
    have hWb {z : G → ℝ} (hz : z ∈ gameteSimplex KA KB) : W z ≤ |C| :=
      (le_abs_self _).trans ((hC z hz).trans (le_abs_self _))
    let L := (4 + |(t : ℝ)-s| * |C|) * ‖H‖
    have hL : 0 ≤ L := by dsimp [L]; positivity
    have hmain : ∀ ε : ℝ, 0 < ε → |∫ w, defect v q w ∂P| ≤ L*ε := by
      intro ε hε
      obtain ⟨p, hp0, hp1, hp2⟩ := happrox v hv ε hε
      obtain ⟨p', hq0, hq1, hq2⟩ := happrox q hq ε hε
      let vp : ℝ → ℝ := fun y => p.eval y
      let qp : ℝ → ℝ := fun y => p'.eval y
      have hvp : ContDiff ℝ 2 vp := by
        simpa only [vp, Polynomial.aeval_def, Algebra.algebraMap_self, Polynomial.eval₂_id] using
          Polynomial.contDiff_aeval (𝕜 := ℝ) p 2
      have hqp : ContDiff ℝ 2 qp := by
        simpa only [qp, Polynomial.aeval_def, Algebra.algebraMap_self, Polynomial.eval₂_id] using
          Polynomial.contDiff_aeval (𝕜 := ℝ) p' 2
      have hzero : (∫ w, defect vp qp w ∂P) = 0 := by
        have heval' (z : G → ℝ) : MvPolynomial.eval z (zpoly*e p+e p') = F vp qp z := by
          simp [map_add, map_mul, hzval, heval, F, vp, qp]
        have hm := hP.2.2.2 (zpoly*e p+e p') s t hst k r hr H
        calc
          _ = ∫ w, (MvPolynomial.eval (w t) (zpoly*e p+e p') -
              MvPolynomial.eval (w s) (zpoly*e p+e p') -
              ∫ u in (s : ℝ)..t, MvPolynomial.eval (w u.toNNReal)
                (twoLocusGenerator 0 0 rho piA piB i0 sigma (zpoly*e p+e p'))) *
                H (fun j => w (r j)) ∂P := by
            apply integral_congr_ae
            filter_upwards [hP.2.2.1] with w hw
            have hi : (∫ u in (s : ℝ)..t, MvPolynomial.eval (w u.toNNReal)
                (twoLocusGenerator 0 0 rho piA piB i0 sigma (zpoly*e p+e p'))) =
                ∫ u in (s : ℝ)..t, A vp qp (w u.toNNReal) := by
              apply intervalIntegral.integral_congr
              intro u _
              exact hpoly _ (hw _) p p'
            simp only [heval', hi, defect, HH]
          _ = 0 := hm
      have hFerr {z : G → ℝ} (hz : z ∈ gameteSimplex KA KB) :
          |F vp qp z-F v q z| ≤ 2*ε := by
        have hz01 := hgeom hz
        have he : F vp qp z-F v q z =
            Z z*(p.eval (Y z)-v (Y z))+(p'.eval (Y z)-q (Y z)) := by dsimp [F, vp, qp]; ring
        rw [he]
        calc
          _ ≤ |Z z*(p.eval (Y z)-v (Y z))|+|p'.eval (Y z)-q (Y z)| := abs_add_le _ _
          _ ≤ ε+ε := by
            rw [abs_mul, abs_of_nonneg hz01.1]
            exact add_le_add ((mul_le_mul_of_nonneg_left
              (hp0 _ ⟨hz01.2.2.1,hz01.2.2.2.1⟩) hz01.1).trans
              (mul_le_of_le_one_left hε.le (hz01.2.1.trans hz01.2.2.2.1)))
              (hq0 _ ⟨hz01.2.2.1,hz01.2.2.2.1⟩)
          _ = _ := by ring
      have hAerr {z : G → ℝ} (hz : z ∈ gameteSimplex KA KB) :
          |A vp qp z-A v q z| ≤ |C| *ε := by
        have hzy := hgeom hz
        have hy : Y z ∈ Icc (0 : ℝ) 1 := ⟨hzy.2.2.1,hzy.2.2.2.1⟩
        have hdp : deriv vp = fun y => p.derivative.eval y := funext fun y => p.deriv
        have hdq : deriv qp = fun y => p'.derivative.eval y := funext fun y => p'.deriv
        have he : A vp qp z-A v q z =
            bz z*(p.eval (Y z)-v (Y z))+
            c1 z*(p.derivative.eval (Y z)-deriv v (Y z))+
            c2 z*(p.derivative.derivative.eval (Y z)-deriv (deriv v) (Y z))+
            c3 z*(p'.derivative.eval (Y z)-deriv q (Y z))+
            c4 z*(p'.derivative.derivative.eval (Y z)-deriv (deriv q) (Y z)) := by
          dsimp only [A]
          rw [hdp, hdq]
          simp only [Polynomial.deriv, vp]
          ring
        rw [he]
        calc
          _ ≤ |bz z*(p.eval (Y z)-v (Y z))|+
              |c1 z*(p.derivative.eval (Y z)-deriv v (Y z))|+
              |c2 z*(p.derivative.derivative.eval (Y z)-deriv (deriv v) (Y z))|+
              |c3 z*(p'.derivative.eval (Y z)-deriv q (Y z))|+
              |c4 z*(p'.derivative.derivative.eval (Y z)-deriv (deriv q) (Y z))| := by
            calc
              _ ≤ |bz z*(p.eval (Y z)-v (Y z))+
                c1 z*(p.derivative.eval (Y z)-deriv v (Y z))+
                c2 z*(p.derivative.derivative.eval (Y z)-deriv (deriv v) (Y z))+
                c3 z*(p'.derivative.eval (Y z)-deriv q (Y z))|+
                |c4 z*(p'.derivative.derivative.eval (Y z)-deriv (deriv q) (Y z))| := abs_add_le _ _
              _ ≤ _ := by grw [abs_add_le, abs_add_le, abs_add_le]
          _ ≤ W z * ε := by
            simp only [abs_mul, W, add_mul]
            gcongr
            · exact hp0 _ hy
            · exact hp1 _ hy
            · exact hp2 _ hy
            · exact hq1 _ hy
            · exact hq2 _ hy
          _ ≤ _ := mul_le_mul_of_nonneg_right (hWb hz) hε.le
      have hbound : ∀ᵐ w ∂P, ‖defect vp qp w-defect v q w‖ ≤ L*ε := by
        filter_upwards [hP.2.2.1] with w hw
        have hj : |(∫ u in (s : ℝ)..t, A vp qp (w u.toNNReal)) -
            ∫ u in (s : ℝ)..t, A v q (w u.toNNReal)| ≤ |C| *ε* |(t : ℝ)-s| := by
          rw [← intervalIntegral.integral_sub
            (f := fun u : ℝ => A vp qp (w u.toNNReal))
            (g := fun u : ℝ => A v q (w u.toNNReal))
            (((hAc vp qp hvp hqp).comp
              (w.continuous.comp continuous_real_toNNReal)).intervalIntegrable _ _)
            (((hAc v q hv hq).comp
              (w.continuous.comp continuous_real_toNNReal)).intervalIntegrable _ _)]
          simpa only [Real.norm_eq_abs] using
            (intervalIntegral.norm_integral_le_of_norm_le_const
              (f := fun u : ℝ => A vp qp (w u.toNNReal)-A v q (w u.toNNReal))
              (a := (s : ℝ)) (b := (t : ℝ)) (C := |C| *ε)
              (fun u _ => hAerr (hw _)))
        have he : defect vp qp w-defect v q w =
            ((F vp qp (w t)-F v q (w t))-(F vp qp (w s)-F v q (w s))-
              ((∫ u in (s : ℝ)..t,A vp qp (w u.toNNReal))-
                ∫ u in (s : ℝ)..t,A v q (w u.toNNReal)))*HH w := by dsimp [defect]; ring
        rw [he, norm_mul, Real.norm_eq_abs]
        have hb := (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans
          (add_le_add (hFerr (hw t)) (hFerr (hw s)))) hj)
        calc
          _ ≤ (2*ε+2*ε+|C| *ε* |(t : ℝ)-s|)*‖H‖ :=
            mul_le_mul hb (hHHb w) (norm_nonneg _) (by positivity)
          _ = L*ε := by dsimp [L]; ring
      have he := norm_integral_le_of_norm_le_const hbound
      rw [integral_sub (hdefI vp qp hvp hqp) (hdefI v q hv hq),hzero,zero_sub,
        norm_neg,probReal_univ,mul_one] at he
      exact he
    apply abs_eq_zero.mp
    apply le_antisymm _ (abs_nonneg _)
    by_contra hn
    have hp : 0 < |∫ w, defect v q w ∂P| := lt_of_not_ge hn
    have he := hmain (|∫ w, defect v q w ∂P| /(L+1)) (div_pos hp (by positivity))
    have hlt : L*(|∫ w, defect v q w ∂P| /(L+1)) < |∫ w, defect v q w ∂P| := by
      have heq := div_mul_cancel₀ (|∫ w, defect v q w ∂P|) (by positivity : L+1 ≠ 0)
      nlinarith
    exact (not_lt_of_ge he) hlt
  obtain ⟨hpc, m, bigM, hm, hbigM, hgeo⟩ := kimuraFixationFn_geometry (sigma/2)
  have hprange {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) : hp y ∈ Icc (0 : ℝ) 1 := by
    have he := hgeo y hy
    constructor
    · exact (mul_nonneg hm.le hy.1).trans he.2.2.1
    · have hn := mul_nonneg hm.le (sub_nonneg.mpr hy.2)
      change kimuraFixationFn (sigma/2) y ≤ 1
      linarith [he.2.2.2.2.1]
  have hdpos {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) (hypos : 0 < y) : 0 ≤ d y := by
    by_contra hn
    have he := mul_neg_of_pos_of_neg hypos (lt_of_not_ge hn)
    rw [hfactor y] at he
    exact (not_lt_of_ge (hprange hy).1) he
  have hGbound {z : G → ℝ} (hz : z ∈ gameteSimplex KA KB) :
      0 ≤ Z z*d (Y z) ∧ Z z*d (Y z) ≤ hp (Y z) := by
    obtain ⟨hz0,hzy,hy0,hy1,_,_⟩ := hgeom hz
    by_cases he : Y z=0
    · have hz0' : Z z=0 := le_antisymm (by simpa [he] using hzy) hz0
      simp [he,hz0',hp,kimuraFixationFn_zero]
    · have hd0 := hdpos ⟨hy0,hy1⟩ (lt_of_le_of_ne hy0 (Ne.symm he))
      refine ⟨mul_nonneg hz0 hd0, ?_⟩
      calc
        _ ≤ Y z*d (Y z) := mul_le_mul_of_nonneg_right hzy hd0
        _ = _ := hfactor _
  have hgc : ContDiff ℝ 2 g := by dsimp only [g,hp]; fun_prop
  have hSc : Continuous S := (hZc.mul (hd.continuous.comp hYc)).add (hgc.continuous.comp hYc)
  have hSbound {z : G → ℝ} (hz : z ∈ gameteSimplex KA KB) :
      S z ∈ Icc (0 : ℝ) (1+rho/2) := by
    obtain ⟨hz0,hzy,hy0,hy1,_,_⟩ := hgeom hz
    have hh := hprange ⟨hy0,hy1⟩
    have hg0 : 0 ≤ g (Y z) :=
      mul_nonneg (mul_nonneg (div_nonneg hRho (by norm_num)) hh.1) (sub_nonneg.mpr hy1)
    have hg1 : g (Y z) ≤ rho/2 := by
      calc
        _ ≤ (rho/2)*1*(1-Y z) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh.2
            (div_nonneg hRho (by norm_num))) (sub_nonneg.mpr hy1)
        _ ≤ rho/2 := by
          simpa only [mul_one] using mul_le_mul_of_nonneg_left
            (show 1-Y z ≤ 1 by linarith) (div_nonneg hRho (by norm_num : (0:ℝ)≤2))
    have hG := hGbound hz
    change 0 ≤ Z z*d (Y z)+g (Y z) ∧ Z z*d (Y z)+g (Y z) ≤ 1+rho/2
    exact ⟨add_nonneg hG.1 hg0, add_le_add (hG.2.trans hh.2) hg1⟩
  have hdfun : (fun y : ℝ => y*d y) = hp := funext hfac
  have hder (y : ℝ) : HasDerivAt hp (d y+y*deriv d y) y := by
    rw [← hdfun]
    convert (hasDerivAt_id y).mul ((hd.differentiable (by norm_num) y).hasDerivAt) using 1 <;>
      first | rfl | (simp only [id_eq]; ring)
  have hd1 : deriv hp = fun y => d y+y*deriv d y := funext fun y => (hder y).deriv
  have hdc1 : ContDiff ℝ 1 (deriv d) := hd.deriv' (n := 1)
  have hd2 (y : ℝ) : deriv (deriv hp) y = 2*deriv d y+y*deriv (deriv d) y := by
    rw [hd1]
    convert (((hd.differentiable (by norm_num) y).hasDerivAt).add
      ((hasDerivAt_id y).mul
        ((hdc1.differentiable (by norm_num) y).hasDerivAt))).deriv using 1 <;>
      first | rfl | (simp only [id_eq]; ring)
  have hhp1 : ContDiff ℝ 1 (deriv hp) := hpc.deriv' (n := 1)
  have hgder (y : ℝ) : HasDerivAt g ((rho/2)*(deriv hp y*(1-y)-hp y)) y := by
    dsimp only [g]
    convert (((hpc.differentiable (by norm_num) y).hasDerivAt.const_mul (rho/2)).mul
      ((hasDerivAt_id y).const_sub 1)) using 1 <;>
      first | rfl | (simp only [id_eq]; ring)
  have hgd1 : deriv g = fun y => (rho/2)*(deriv hp y*(1-y)-hp y) :=
    funext fun y => (hgder y).deriv
  have hgd2 (y : ℝ) : deriv (deriv g) y =
      (rho/2)*(deriv (deriv hp) y*(1-y)-2*deriv hp y) := by
    rw [hgd1]
    convert (((((hhp1.differentiable (by norm_num) y).hasDerivAt).mul
      ((hasDerivAt_id y).const_sub 1)).sub
      ((hpc.differentiable (by norm_num) y).hasDerivAt)).const_mul (rho/2)).deriv using 1 <;>
      first | rfl | (simp only [id_eq]; ring)
  have hHarm (y : ℝ) : y*(1-y)*(sigma*deriv hp y+deriv (deriv hp) y)=0 := by
    have he := wfGeneratorSel_kimuraFixationFn (sigma/2) y
    dsimp only [wfGeneratorSel,wfGenerator] at he
    dsimp only [hp]
    linear_combination 2*he
  have hAz {z : G → ℝ} (hz : z ∈ gameteSimplex KA KB) : A d g z ≤ 0 := by
    have hy := hgeom hz
    have hzH : Z z*(1-Y z)*(sigma*deriv hp (Y z)+deriv (deriv hp) (Y z))=0 := by
      by_cases he : Y z=0
      · have hze : Z z=0 := le_antisymm (by simpa [he] using hy.2.1) hy.1
        simp [hze]
      · have hh : Y z*(Z z*(1-Y z)*(sigma*deriv hp (Y z)+deriv (deriv hp) (Y z)))=0 := by
          calc
            _ = Z z*(Y z*(1-Y z)*(sigma*deriv hp (Y z)+deriv (deriv hp) (Y z))) := by ring
            _ = 0 := by rw [hHarm]; ring
        exact (mul_eq_zero.mp hh).resolve_left he
    have hgH : (rho/2)*Y z*(1-Y z)*(1-Y z)*
        (sigma*deriv hp (Y z)+deriv (deriv hp) (Y z))=0 := by
      calc
        _ = (rho/2)*(1-Y z)*(Y z*(1-Y z)*
            (sigma*deriv hp (Y z)+deriv (deriv hp) (Y z))) := by ring
        _ = 0 := by rw [hHarm]; ring
    have heq : A d g z =
        Z z*(1-Y z)*(sigma*deriv hp (Y z)+deriv (deriv hp) (Y z))+
        rho*(hp (Y z)*M z-Z z*d (Y z))-
        (rho/2)*Y z*(1-Y z)*(sigma*hp (Y z)+2*deriv hp (Y z))+
        (rho/2)*Y z*(1-Y z)*(1-Y z)*
          (sigma*deriv hp (Y z)+deriv (deriv hp) (Y z)) := by
      dsimp only [A,bz,c1,c2,c3,c4]
      simp only [hgd2]
      simp only [hgd1]
      simp only [hd2]
      rw [hd1]
      dsimp only
      rw [← hfac (Y z)]
      ring
    rw [heq,hzH,hgH,zero_add,add_zero]
    have hslack : hp (Y z)*M z-Z z*d (Y z) ≤ hp (Y z)*(1-Y z) := by
      by_cases he : Y z=0
      · have hze : Z z=0 := le_antisymm (by simpa [he] using hy.2.1) hy.1
        simp [he,hze,hp,kimuraFixationFn_zero]
      · have hd0 := hdpos ⟨hy.2.2.1,hy.2.2.2.1⟩ (lt_of_le_of_ne hy.2.2.1 (Ne.symm he))
        have hb : Y z*M z-Z z ≤ Y z*(1-Y z) := by
          have h1 := mul_le_mul_of_nonneg_left hy.2.2.2.2.2 hy.2.2.1
          have h2 := mul_nonneg (sub_nonneg.mpr hy.2.2.2.1) hy.1
          nlinarith
        have hm := mul_le_mul_of_nonneg_right hb hd0
        rw [← hfac (Y z)]
        convert hm using 1 <;> ring
    calc
      _ ≤ rho*(hp (Y z)*(1-Y z))-
          (rho/2)*Y z*(1-Y z)*(sigma*hp (Y z)+2*deriv hp (Y z)) :=
        sub_le_sub_right (mul_le_mul_of_nonneg_left hslack hRho) _
      _ = -(rho*(1-Y z))*((sigma/2)*Y z*hp (Y z)+Y z*deriv hp (Y z)-hp (Y z)) := by ring
      _ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (mul_nonneg hRho (sub_nonneg.mpr hy.2.2.2.1)))
        (kimuraFixationFn_selection_comparison (sigma/2) (Y z) ⟨hy.2.2.1,hy.2.2.2.1⟩)
  change (∀ z ∈ gameteSimplex KA KB, S z ∈ Icc (0 : ℝ) (1+rho/2)) ∧ _
  refine ⟨fun z hz => hSbound hz, ?_⟩
  intro s t hst k r hr H hH
  have hh := hmix d g hd hgc s t hst k r hr H
  have hHi : Continuous (fun w : E => H (fun j => w (r j))) :=
    H.continuous.comp (continuous_pi fun j => continuous_eval_const _)
  obtain ⟨B,hB⟩ := (isCompact_gameteSimplex (KA := KA) (KB := KB)).exists_bound_of_continuousOn
    hSc.continuousOn
  have hSi (u : ℝ≥0) : Integrable (fun w : E => S (w u)) P := by
    apply Integrable.of_bound (hSc.comp (continuous_eval_const u)).aestronglyMeasurable |B|
    filter_upwards [hP.2.2.1] with w hw
    exact (hB _ (hw u)).trans (le_abs_self B)
  have hIncI : Integrable (fun w : E => (S (w t)-S (w s))*H (fun j => w (r j))) P :=
    ((hSi t).sub (hSi s)).mul_bdd hHi.aestronglyMeasurable
      (ae_of_all _ fun w => H.norm_coe_le_norm _)
  have hcomp : (fun w : E => (S (w t)-S (w s))*H (fun j => w (r j))) ≤ᵐ[P]
      (fun w : E => (F d g (w t)-F d g (w s)-
        ∫ u in (s : ℝ)..t,A d g (w u.toNNReal))*H (fun j => w (r j))) := by
    filter_upwards [hP.2.2.1] with w hw
    have hn : 0 ≤ ∫ u in (s : ℝ)..t,-A d g (w u.toNNReal) :=
      intervalIntegral.integral_nonneg_of_forall (by exact_mod_cast hst)
        (fun u => neg_nonneg.mpr (hAz (hw _)))
    rw [intervalIntegral.integral_neg] at hn
    change (S (w t)-S (w s))*H (fun j => w (r j)) ≤
      (S (w t)-S (w s)-∫ u in (s : ℝ)..t,A d g (w u.toNNReal))*H (fun j => w (r j))
    nlinarith [hH (fun j => w (r j))]
  exact (integral_mono_ae hIncI hh.1 hcomp).trans_eq hh.2

end Rhone.Diffusion
