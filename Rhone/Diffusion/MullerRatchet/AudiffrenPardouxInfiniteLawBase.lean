/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Rhone.Diffusion.MullerRatchet.AudiffrenPardouxInfiniteSimplex
public import Rhone.Diffusion.MullerRatchet.AudiffrenPardouxTruncated
public import Rhone.Diffusion.Boundary.ContinuousCylinderMaximal
public import Rhone.Diffusion.Polynomial.SimplexPolynomialDriftUniqueness
public import Rhone.Diffusion.PathSpace.VectorContinuousPathMoments

/-! # Infinite-simplex Audiffren–Pardoux Muller's ratchet law and Theorem 2 clicking (first part) -/

@[expose] public section

namespace Rhone.Diffusion.AudiffrenPardouxInfiniteLaw

open Rhone.Diffusion
open MeasureTheory ProbabilityTheory MvPolynomial Finset Filter Topology Set
open MarkovChain Probability Analysis
open scoped NNReal ENNReal BoundedContinuousFunction Polynomial

section ProjectionAndGenerator

def projTail (K : ℕ) (x : ℕ → ℝ) : Fin (K + 2) → ℝ :=
  fun k => if k.val < K + 1 then x k.val else 1 - ∑ j ∈ Finset.range (K + 1), x j

theorem continuous_projTail (K : ℕ) : Continuous (projTail K) := by
  refine continuous_pi fun k => ?_
  dsimp only [projTail]
  split_ifs
  · exact continuous_apply k.val
  · exact continuous_const.sub (continuous_finsetSum _ fun j _ => continuous_apply j)

def projTailPath (K : ℕ) (w : C(ℝ≥0, ℕ → ℝ)) : C(ℝ≥0, Fin (K + 2) → ℝ) where
  toFun t := projTail K (w t)
  continuous_toFun := (continuous_projTail K).comp w.continuous

theorem continuous_projTailPath (K : ℕ) : Continuous (projTailPath K) :=
  (ContinuousMap.mk (projTail K) (continuous_projTail K)).continuous_postcomp

def clampInfPath (T : ℝ≥0) (w : C(ℝ≥0, ℕ → ℝ)) : C(ℝ≥0, ℕ → ℝ) where
  toFun t := w (min t T)
  continuous_toFun := w.continuous.comp (continuous_id.min continuous_const)

theorem continuous_clampInfPath (T : ℝ≥0) : Continuous (clampInfPath T) :=
  ContinuousMap.continuous_precomp ⟨fun t : ℝ≥0 => min t T, continuous_id.min continuous_const⟩

theorem continuous_shiftPath (T : ℝ≥0) : Continuous (shiftPath T) :=
  ContinuousMap.continuous_precomp ⟨fun t : ℝ≥0 => T + t, continuous_const.add continuous_id⟩

noncomputable def subTailPoly (K : ℕ) (g : MvPolynomial (Fin (K + 2)) ℝ) :
    MvPolynomial (Fin (K + 1)) ℝ :=
  MvPolynomial.aeval
    (fun k : Fin (K + 2) =>
      if h : k.val < K + 1 then MvPolynomial.X ⟨k.val, h⟩
      else 1 - ∑ j : Fin (K + 1), MvPolynomial.X j)
    g

theorem projTail_mem_loadSimplex {K : ℕ} {x : ℕ → ℝ} (hx : x ∈ infiniteSimplex) :
    projTail K x ∈ loadSimplex (K + 1) := by
  refine ⟨fun k => ?_, ?_⟩
  · dsimp only [projTail]
    split_ifs
    · exact hx.1 k.val
    · exact sub_nonneg.mpr (infiniteSimplex_sum_range_le_one hx (K + 1))
  · rw [Fin.sum_univ_castSucc]
    have hhead : (∑ j : Fin (K + 1), projTail K x j.castSucc) =
        ∑ j ∈ Finset.range (K + 1), x j := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [projTail, Fin.val_castSucc, j.is_lt, ↓reduceIte]
    have hlast : projTail K x (Fin.last (K + 1)) = 1 - ∑ j ∈ Finset.range (K + 1), x j := by
      simp only [projTail, Fin.val_last, lt_self_iff_false, ↓reduceIte]
    rw [hhead, hlast]
    ring

theorem eval_subTailPoly {K : ℕ} (g : MvPolynomial (Fin (K + 2)) ℝ) (x : ℕ → ℝ) :
    MvPolynomial.eval (projFin K x) (subTailPoly K g) = MvPolynomial.eval (projTail K x) g := by
  induction g using MvPolynomial.induction_on with
  | C c => simp [subTailPoly]
  | add p q hp hq =>
    have hadd : subTailPoly K (p + q) = subTailPoly K p + subTailPoly K q := map_add _ _ _
    rw [hadd, map_add, map_add, hp, hq]
  | mul_X p k hp =>
    simp only [subTailPoly, map_mul, aeval_X, eval_X] at hp ⊢
    rw [hp]
    congr 1
    dsimp only [projTail]
    split_ifs with h
    · simp [projFin]
    · simp [projFin, Fin.sum_univ_eq_sum_range]

theorem pderiv_subTailPoly {K : ℕ} (i : Fin (K + 1)) (g : MvPolynomial (Fin (K + 2)) ℝ) :
    pderiv i (subTailPoly K g) =
      subTailPoly K (pderiv i.castSucc g - pderiv (Fin.last (K + 1)) g) := by
  induction g using MvPolynomial.induction_on with
  | C c =>
    simp [subTailPoly]
  | add p q hp hq =>
    have hadd : ∀ a b : MvPolynomial (Fin (K + 2)) ℝ,
        subTailPoly K (a + b) = subTailPoly K a + subTailPoly K b :=
      fun a b => map_add _ a b
    rw [hadd, map_add, hp, hq, ← hadd]
    congr 1
    simp only [map_add]
    ring
  | mul_X p k hp =>
    have hXk : pderiv i (subTailPoly K (MvPolynomial.X k)) =
        subTailPoly K (pderiv i.castSucc (MvPolynomial.X k) -
          pderiv (Fin.last (K + 1)) (MvPolynomial.X k)) := by
      by_cases hk : k.val < K + 1
      · have hne : k ≠ Fin.last (K + 1) := by
          intro h; subst h; simp at hk
        have hsub : subTailPoly K (MvPolynomial.X k) = MvPolynomial.X ⟨k.val, hk⟩ := by
          simp only [subTailPoly, aeval_X, hk, ↓reduceDIte]
        rw [hsub, pderiv_X, pderiv_X, pderiv_X, Pi.single_apply, Pi.single_apply, Pi.single_apply]
        have hiff : (⟨k.val, hk⟩ : Fin (K + 1)) = i ↔ k = i.castSucc := by
          constructor <;> intro h <;> exact Fin.ext (by simpa using congrArg Fin.val h)
        by_cases hi : k = i.castSucc
        · subst hi
          have hne' : i.castSucc ≠ Fin.last (K + 1) := hne
          simp [hne', subTailPoly]
        · have hi' : (⟨k.val, hk⟩ : Fin (K + 1)) ≠ i := fun h => hi (hiff.mp h)
          simp only [hi, hi', hne, ↓reduceIte, sub_self, subTailPoly, map_zero]
      · have hkl : k = Fin.last (K + 1) :=
          Fin.ext (by have := k.is_lt; simp only [Fin.val_last]; omega)
        have hne : k ≠ i.castSucc := by
          intro h; rw [h] at hk; exact hk i.is_lt
        have hne' : Fin.last (K + 1) ≠ i.castSucc := hkl ▸ hne
        have hsub : subTailPoly K (MvPolynomial.X k) =
            1 - ∑ j : Fin (K + 1), MvPolynomial.X j := by
          simp only [subTailPoly, aeval_X, hk, ↓reduceDIte]
        rw [hsub, map_sub, pderiv_one, map_sum]
        have hsum : (∑ j : Fin (K + 1), pderiv i (MvPolynomial.X j : MvPolynomial (Fin (K + 1)) ℝ))
            = 1 := by
          simp [pderiv_X, Pi.single_apply]
        rw [hsum, pderiv_X, pderiv_X, Pi.single_apply, Pi.single_apply]
        simp [hkl, hne', subTailPoly]
    have hmul : subTailPoly K (p * MvPolynomial.X k) =
        subTailPoly K p * subTailPoly K (MvPolynomial.X k) := map_mul _ _ _
    rw [hmul, Derivation.leibniz, hp, hXk]
    simp only [subTailPoly, Derivation.leibniz, map_sub, map_add, map_mul, smul_eq_mul]
    ring

theorem apInfGenerator_zero_subTailPoly {K : ℕ} (lam : ℝ)
    (g : MvPolynomial (Fin (K + 2)) ℝ) {x : ℕ → ℝ} (hx : x ∈ infiniteSimplex) :
    apInfGenerator 0 lam (subTailPoly K g) x =
      MvPolynomial.eval (projTail K x) (apTruncatedGenerator (K + 1) 0 lam g) := by
  let y : Fin (K + 2) → ℝ := projTail K x
  let L : Fin (K + 2) := Fin.last (K + 1)
  have hy : y ∈ loadSimplex (K + 1) := projTail_mem_loadSimplex hx
  have hy_cast (i : Fin (K + 1)) : y i.castSucc = x i.val := by
    simp [y, projTail, i.is_lt]
  let d : Fin (K + 2) → ℝ := fun u => MvPolynomial.eval y (pderiv u g)
  let D : Fin (K + 2) → Fin (K + 2) → ℝ := fun u v => MvPolynomial.eval y (pderiv u (pderiv v g))
  have hd_sub (i : Fin (K + 1)) :
      MvPolynomial.eval (projFin K x) (pderiv i (subTailPoly K g)) = d i.castSucc - d L := by
    rw [pderiv_subTailPoly, eval_subTailPoly, map_sub]
  have hD_sub (i j : Fin (K + 1)) :
      MvPolynomial.eval (projFin K x) (pderiv i (pderiv j (subTailPoly K g))) =
        D i.castSucc j.castSucc - D i.castSucc L - D L j.castSucc + D L L := by
    rw [pderiv_subTailPoly j, pderiv_subTailPoly i, map_sub, map_sub, eval_subTailPoly,
      map_sub, map_sub, map_sub]
    dsimp only [D]
    ring
  let b : Fin (K + 2) → ℝ := fun u => MvPolynomial.eval y (apTruncatedDrift (K + 1) 0 lam u)
  have hb_cast (i : Fin (K + 1)) : apInfDrift 0 lam x i.val = b i.castSucc := by
    dsimp only [apInfDrift, b]
    rw [eval_apTruncatedDrift]
    have hlt : i.castSucc.val < K + 1 := i.is_lt
    simp only [zero_mul, zero_add, hlt, ↓reduceIte, hy_cast]
    by_cases hi0 : i.val = 0
    · simp [hi0]
    · have hipos : 0 < i.val := Nat.pos_of_ne_zero hi0
      have hprev : y ⟨i.val - 1, by omega⟩ = x (i.val - 1) := by
        simp only [y, projTail]
        split_ifs with h
        · rfl
        · omega
      simp only [hi0, ↓reduceIte, Fin.val_castSucc, hipos, ↓reduceDIte, hprev]
      ring
  have hb_last : b L = -∑ i : Fin (K + 1), b i.castSucc := by
    have hsum := sum_eval_apTruncatedDrift (K + 1) 0 lam hy.2
    rw [Fin.sum_univ_castSucc] at hsum
    change (∑ i : Fin (K + 1), b i.castSucc) + b L = 0 at hsum
    linarith
  have hdrift : (∑ i : Fin (K + 1), apInfDrift 0 lam x i.val *
        MvPolynomial.eval (projFin K x) (pderiv i (subTailPoly K g))) =
      ∑ u : Fin (K + 2), b u * d u := by
    simp_rw [hb_cast, hd_sub, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    conv_rhs => rw [Fin.sum_univ_castSucc]
    change _ = (∑ i : Fin (K + 1), b i.castSucc * d i.castSucc) + b L * d L
    rw [hb_last]
    ring
  let a : Fin (K + 2) → Fin (K + 2) → ℝ :=
    fun u v => y u * ((if u = v then (1 : ℝ) else 0) - y v)
  have ha_row (u : Fin (K + 2)) : ∑ v : Fin (K + 2), a u v = 0 := by
    simp only [a, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum, hy.2, mul_one, sub_self]
  have ha_col (v : Fin (K + 2)) : ∑ u : Fin (K + 2), a u v = 0 := by
    simp only [a, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ← Finset.sum_mul, hy.2, one_mul, sub_self]
  have ha_uL (u : Fin (K + 2)) : a u L = -∑ j : Fin (K + 1), a u j.castSucc := by
    have h := ha_row u
    rw [Fin.sum_univ_castSucc] at h
    linarith
  have ha_Lv (v : Fin (K + 2)) : a L v = -∑ i : Fin (K + 1), a i.castSucc v := by
    have h := ha_col v
    rw [Fin.sum_univ_castSucc] at h
    linarith
  have ha_LL : a L L = ∑ i : Fin (K + 1), ∑ j : Fin (K + 1), a i.castSucc j.castSucc := by
    rw [ha_Lv L]
    simp_rw [ha_uL, Finset.sum_neg_distrib, neg_neg]
  have ha_cast (i j : Fin (K + 1)) :
      x i.val * ((if i = j then (1 : ℝ) else 0) - x j.val) = a i.castSucc j.castSucc := by
    dsimp only [a]
    rw [hy_cast i, hy_cast j]
    have hiff : i.castSucc = j.castSucc ↔ i = j := Fin.castSucc_inj
    simp [hiff]
  have hdiff : (∑ i : Fin (K + 1), ∑ j : Fin (K + 1),
        x i.val * ((if i = j then (1 : ℝ) else 0) - x j.val) *
          MvPolynomial.eval (projFin K x) (pderiv i (pderiv j (subTailPoly K g)))) =
      ∑ u : Fin (K + 2), ∑ v : Fin (K + 2), a u v * D u v := by
    simp_rw [ha_cast, hD_sub]
    have hexp : ∀ i j : Fin (K + 1),
        a i.castSucc j.castSucc *
            (D i.castSucc j.castSucc - D i.castSucc L - D L j.castSucc + D L L) =
          a i.castSucc j.castSucc * D i.castSucc j.castSucc -
            a i.castSucc j.castSucc * D i.castSucc L -
            a i.castSucc j.castSucc * D L j.castSucc +
            a i.castSucc j.castSucc * D L L := fun i j => by ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have h1 : (∑ i : Fin (K + 1), ∑ j : Fin (K + 1), a i.castSucc j.castSucc * D i.castSucc L) =
        -∑ i : Fin (K + 1), a i.castSucc L * D i.castSucc L := by
      simp_rw [← Finset.sum_mul, ha_uL, neg_mul, Finset.sum_neg_distrib, neg_neg]
    have h2 : (∑ i : Fin (K + 1), ∑ j : Fin (K + 1), a i.castSucc j.castSucc * D L j.castSucc) =
        -∑ j : Fin (K + 1), a L j.castSucc * D L j.castSucc := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_mul, ha_Lv, neg_mul, Finset.sum_neg_distrib, neg_neg]
    have h3 : (∑ i : Fin (K + 1), ∑ j : Fin (K + 1), a i.castSucc j.castSucc * D L L) =
        a L L * D L L := by
      simp_rw [← Finset.sum_mul, ha_LL]
    rw [h1, h2, h3]
    rw [Fin.sum_univ_castSucc]
    simp_rw [Fin.sum_univ_castSucc, Finset.sum_add_distrib]
    ring
  unfold apInfGenerator apTruncatedGenerator simplexDiffusionOp
  rw [hdiff, hdrift, map_add, map_sum, map_sum]
  congr 1
  · refine Finset.sum_congr rfl fun u _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp [a, D, y]
  · refine Finset.sum_congr rfl fun u _ => ?_
    simp [b, d, y]

end ProjectionAndGenerator

section NeutralProjectionAndUniqueness

theorem apNeutral_map_projTail_martingale {lam : ℝ} {P : Measure C(ℝ≥0, ℕ → ℝ)}
    (hProb : IsProbabilityMeasure P)
    (hMem : ∀ᵐ w ∂P, ∀ t : ℝ≥0, w t ∈ infiniteSimplex)
    (hMart :
      ∀ (K : ℕ) (f : MvPolynomial (Fin (K + 1)) ℝ) (s t : ℝ≥0), s ≤ t →
      ∀ (m : ℕ) (r : Fin m → ℝ≥0), (∀ j, r j ≤ s) →
      ∀ h : (Fin m → ℕ → ℝ) →ᵇ ℝ,
        (∫ w, (MvPolynomial.eval (projFin K (w t)) f -
            MvPolynomial.eval (projFin K (w s)) f -
            ∫ u in (s : ℝ)..t, apInfGenerator 0 lam f (w u.toNNReal)) *
          h (fun j => w (r j)) ∂P) = 0)
    (K : ℕ) :
    IsProbabilityMeasure (P.map (projTailPath K)) ∧
      (∀ᵐ v ∂P.map (projTailPath K), ∀ t : ℝ≥0, (∀ i, 0 ≤ v t i) ∧ ∑ i, v t i = 1) ∧
      (∀ f : MvPolynomial (Fin (K + 2)) ℝ,
        ∀ s t : ℝ≥0, s ≤ t →
        ∀ (m : ℕ) (r : Fin m → ℝ≥0), (∀ j, r j ≤ s) →
        ∀ h : (Fin m → Fin (K + 2) → ℝ) →ᵇ ℝ,
          (∫ v, (MvPolynomial.eval (v t) f - MvPolynomial.eval (v s) f -
            ∫ u in (s : ℝ)..t, MvPolynomial.eval (v u.toNNReal)
              (simplexDiffusionOp (apTruncatedDrift (K + 1) 0 lam) f)) *
              h (fun j => v (r j)) ∂P.map (projTailPath K)) = 0) := by
  have hm : Measurable (projTailPath K) := (continuous_projTailPath K).measurable
  refine ⟨(Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr hProb, ?_, ?_⟩
  · have hclosed : IsClosed
        {v : C(ℝ≥0, Fin (K + 2) → ℝ) | ∀ t : ℝ≥0, v t ∈ loadSimplex (K + 1)} := by
      have heq : {v : C(ℝ≥0, Fin (K + 2) → ℝ) | ∀ t : ℝ≥0, v t ∈ loadSimplex (K + 1)} =
          ⋂ t : ℝ≥0, {v | v t ∈ loadSimplex (K + 1)} := by ext v; simp
      rw [heq]
      exact isClosed_iInter fun t =>
        (isClosed_loadSimplex (K + 1)).preimage (continuous_eval_const t)
    change ∀ᵐ v ∂P.map (projTailPath K), ∀ t : ℝ≥0, v t ∈ loadSimplex (K + 1)
    rw [ae_map_iff hm.aemeasurable hclosed.measurableSet]
    exact hMem.mono fun w hw t => projTail_mem_loadSimplex (hw t)
  · intro f s t hst m r hr h
    let A := apTruncatedGenerator (K + 1) 0 lam f
    have hFc : Continuous fun p : C(ℝ≥0, Fin (K + 2) → ℝ) × ℝ =>
        MvPolynomial.eval (p.1 p.2.toNNReal) A :=
      (MvPolynomial.continuous_eval A).comp
        (continuous_eval.comp
          (continuous_fst.prodMk (continuous_real_toNNReal.comp continuous_snd)))
    have hIc : Continuous fun v : C(ℝ≥0, Fin (K + 2) → ℝ) =>
        ∫ u in (s : ℝ)..t, MvPolynomial.eval (v u.toNNReal) A :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hFc _ _
    have hIntCont : Continuous fun v : C(ℝ≥0, Fin (K + 2) → ℝ) =>
        (MvPolynomial.eval (v t) f - MvPolynomial.eval (v s) f -
          ∫ u in (s : ℝ)..t, MvPolynomial.eval (v u.toNNReal) A) *
          h (fun j => v (r j)) :=
      ((((MvPolynomial.continuous_eval f).comp (continuous_eval_const t)).sub
        ((MvPolynomial.continuous_eval f).comp (continuous_eval_const s))).sub hIc).mul
        (h.continuous.comp (continuous_pi fun j => continuous_eval_const (r j)))
    change (∫ v, (MvPolynomial.eval (v t) f - MvPolynomial.eval (v s) f -
        ∫ u in (s : ℝ)..t, MvPolynomial.eval (v u.toNNReal) A) *
        h (fun j => v (r j)) ∂P.map (projTailPath K)) = 0
    rw [integral_map hm.aemeasurable hIntCont.aestronglyMeasurable]
    let lift : C(Fin m → ℕ → ℝ, Fin m → Fin (K + 2) → ℝ) :=
      ⟨fun z j => projTail K (z j),
        continuous_pi fun j => (continuous_projTail K).comp (continuous_apply j)⟩
    let h' : (Fin m → ℕ → ℝ) →ᵇ ℝ := h.compContinuous lift
    have hcongr : (fun w : C(ℝ≥0, ℕ → ℝ) =>
        (MvPolynomial.eval (projTail K (w t)) f - MvPolynomial.eval (projTail K (w s)) f -
          ∫ u in (s : ℝ)..t, MvPolynomial.eval (projTail K (w u.toNNReal)) A) *
          h (fun j => projTail K (w (r j)))) =ᵐ[P]
      (fun w : C(ℝ≥0, ℕ → ℝ) =>
        (MvPolynomial.eval (projFin K (w t)) (subTailPoly K f) -
          MvPolynomial.eval (projFin K (w s)) (subTailPoly K f) -
          ∫ u in (s : ℝ)..t, apInfGenerator 0 lam (subTailPoly K f) (w u.toNNReal)) *
          h' (fun j => w (r j))) := by
      filter_upwards [hMem] with w hw
      rw [eval_subTailPoly f (w t), eval_subTailPoly f (w s)]
      have hint : (∫ u in (s : ℝ)..t, MvPolynomial.eval (projTail K (w u.toNNReal)) A) =
          ∫ u in (s : ℝ)..t, apInfGenerator 0 lam (subTailPoly K f) (w u.toNNReal) :=
        intervalIntegral.integral_congr fun u _ =>
          (apInfGenerator_zero_subTailPoly lam f (hw u.toNNReal)).symm
      rw [hint]
      rfl
    exact (integral_congr_ae hcongr).trans (hMart K (subTailPoly K f) s t hst m r hr h')

theorem eq_of_map_projTailPath_eq {P Q : Measure C(ℝ≥0, ℕ → ℝ)}
    [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (h : ∀ K : ℕ, P.map (projTailPath K) = Q.map (projTailPath K)) : P = Q := by
  classical
  let E := C(ℝ≥0, ℕ → ℝ)
  let eval2 : E → (ℝ≥0 × ℕ → ℝ) := fun w p => w p.1 p.2
  have heval2m : Measurable eval2 :=
    Measurable.of_eval fun p => (measurable_pi_apply p.2).comp (ContinuousMap.measurable_eval p.1)
  have hspace : (inferInstance : MeasurableSpace E) =
      MeasurableSpace.comap eval2 MeasurableSpace.pi := by
    rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]
    simp_rw [MeasurableSpace.comap_comp]
    change borel E = _
    rw [ContinuousMap.borel_eq_iSup_comap_eval]
    have hb : (inferInstance : MeasurableSpace (ℕ → ℝ)) = borel (ℕ → ℝ) :=
      BorelSpace.measurable_eq
    rw [← hb]
    have hprod : (⨆ p : ℝ≥0 × ℕ, MeasurableSpace.comap (fun w : E => w p.1 p.2) inferInstance) =
        ⨆ t : ℝ≥0, ⨆ k : ℕ, MeasurableSpace.comap (fun w : E => w t k) inferInstance :=
      iSup_prod
    have hcomp : (⨆ p : ℝ≥0 × ℕ,
        MeasurableSpace.comap ((fun b : ℝ≥0 × ℕ → ℝ => b p) ∘ eval2) inferInstance) =
        ⨆ p : ℝ≥0 × ℕ, MeasurableSpace.comap (fun w : E => w p.1 p.2) inferInstance := rfl
    rw [hcomp, hprod]
    refine iSup_congr fun t => ?_
    change MeasurableSpace.comap (fun w : E => w t) MeasurableSpace.pi = _
    rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]
    simp_rw [MeasurableSpace.comap_comp]
    rfl
  have hfinite : ∀ S : Finset (ℝ≥0 × ℕ),
      P.map (fun w => S.restrict (eval2 w)) = Q.map (fun w => S.restrict (eval2 w)) := by
    intro S
    let K : ℕ := S.sup Prod.snd
    let Φ : C(ℝ≥0, Fin (K + 2) → ℝ) → (S → ℝ) := fun v p =>
      v p.1.1 ⟨p.1.2, Nat.lt_succ_of_le (Nat.le_succ_of_le (Finset.le_sup (f := Prod.snd) p.2))⟩
    have hΦm : Measurable Φ :=
      Measurable.of_eval fun p =>
        (measurable_pi_apply _).comp (ContinuousMap.measurable_eval p.1.1)
    have hcomp : (fun w : E => S.restrict (eval2 w)) = Φ ∘ projTailPath K := by
      funext w p
      dsimp only [Function.comp_apply, Φ, projTailPath, ContinuousMap.coe_mk, projTail,
        Finset.restrict, eval2]
      have hlt : p.1.2 < K + 1 := Nat.lt_succ_of_le (Finset.le_sup (f := Prod.snd) p.2)
      simp [hlt]
    rw [hcomp, ← Measure.map_map hΦm (continuous_projTailPath K).measurable,
      ← Measure.map_map hΦm (continuous_projTailPath K).measurable, h K]
  have hprojP := isProjectiveLimit_map (X := fun (p : ℝ≥0 × ℕ) (w : E) => eval2 w p) (P := P)
    heval2m.aemeasurable
  have hprojQ := isProjectiveLimit_map (X := fun (p : ℝ≥0 × ℕ) (w : E) => eval2 w p) (P := Q)
    heval2m.aemeasurable
  have hfam : (fun S : Finset (ℝ≥0 × ℕ) => P.map (fun w => S.restrict (eval2 w))) =
      fun S => Q.map (fun w => S.restrict (eval2 w)) := funext hfinite
  rw [hfam] at hprojP
  have hmap := hprojP.unique hprojQ
  ext A hA
  have hA' : MeasurableSet[MeasurableSpace.comap eval2 MeasurableSpace.pi] A := by
    rw [← hspace]; exact hA
  obtain ⟨B, hB, rfl⟩ := hA'
  rw [← Measure.map_apply heval2m hB, hmap, Measure.map_apply heval2m hB]

theorem apNeutral_unique_of_init {lam : ℝ} {P Q : Measure C(ℝ≥0, ℕ → ℝ)}
    (hPProb : IsProbabilityMeasure P)
    (hPMem : ∀ᵐ w ∂P, ∀ t : ℝ≥0, w t ∈ infiniteSimplex)
    (hPMart :
      ∀ (K : ℕ) (f : MvPolynomial (Fin (K + 1)) ℝ) (s t : ℝ≥0), s ≤ t →
      ∀ (m : ℕ) (r : Fin m → ℝ≥0), (∀ j, r j ≤ s) →
      ∀ h : (Fin m → ℕ → ℝ) →ᵇ ℝ,
        (∫ w, (MvPolynomial.eval (projFin K (w t)) f -
            MvPolynomial.eval (projFin K (w s)) f -
            ∫ u in (s : ℝ)..t, apInfGenerator 0 lam f (w u.toNNReal)) *
          h (fun j => w (r j)) ∂P) = 0)
    (hQProb : IsProbabilityMeasure Q)
    (hQMem : ∀ᵐ w ∂Q, ∀ t : ℝ≥0, w t ∈ infiniteSimplex)
    (hQMart :
      ∀ (K : ℕ) (f : MvPolynomial (Fin (K + 1)) ℝ) (s t : ℝ≥0), s ≤ t →
      ∀ (m : ℕ) (r : Fin m → ℝ≥0), (∀ j, r j ≤ s) →
      ∀ h : (Fin m → ℕ → ℝ) →ᵇ ℝ,
        (∫ w, (MvPolynomial.eval (projFin K (w t)) f -
            MvPolynomial.eval (projFin K (w s)) f -
            ∫ u in (s : ℝ)..t, apInfGenerator 0 lam f (w u.toNNReal)) *
          h (fun j => w (r j)) ∂Q) = 0)
    (hInit : P.map (fun w : C(ℝ≥0, ℕ → ℝ) => w 0) = Q.map (fun w : C(ℝ≥0, ℕ → ℝ) => w 0)) :
    P = Q := by
  let _ := hPProb
  let _ := hQProb
  refine eq_of_map_projTailPath_eq fun K => ?_
  refine simplexDiffusion_polynomialDrift_unique (apTruncatedDrift (K + 1) 0 lam)
    (apNeutral_map_projTail_martingale hPProb hPMem hPMart K)
    (apNeutral_map_projTail_martingale hQProb hQMem hQMart K) ?_
  have h1 := Measure.map_map (continuous_eval_const (0 : ℝ≥0)).measurable
    (continuous_projTailPath K).measurable (μ := P)
  have h2 := Measure.map_map (continuous_eval_const (0 : ℝ≥0)).measurable
    (continuous_projTailPath K).measurable (μ := Q)
  have h3 := Measure.map_map (continuous_projTail K).measurable
    (continuous_eval_const (0 : ℝ≥0)).measurable (μ := P)
  have h4 := Measure.map_map (continuous_projTail K).measurable
    (continuous_eval_const (0 : ℝ≥0)).measurable (μ := Q)
  calc (P.map (projTailPath K)).map (fun v => v 0)
      = P.map (fun w => projTail K (w 0)) := h1
    _ = (P.map (fun w => w 0)).map (projTail K) := h3.symm
    _ = (Q.map (fun w => w 0)).map (projTail K) := by rw [hInit]
    _ = Q.map (fun w => projTail K (w 0)) := h4
    _ = (Q.map (projTailPath K)).map (fun v => v 0) := h2.symm

open Classical in
noncomputable def apNeutralLaw (lam : ℝ) (x : ℕ → ℝ) : Measure C(ℝ≥0, ℕ → ℝ) :=
  if h : 0 ≤ lam ∧ x ∈ infiniteSimplex ∧ FiniteSecondLoad x then
    Classical.choose (apInfiniteSimplexLaw_exists le_rfl h.1 h.2.1 h.2.2)
  else 0

theorem apNeutralLaw_isAPInfiniteSimplexLaw {lam : ℝ} (hlam : 0 ≤ lam)
    {x : ℕ → ℝ} (hx : x ∈ infiniteSimplex) (h2 : FiniteSecondLoad x) :
    IsAPInfiniteSimplexLaw 0 lam x (apNeutralLaw lam x) := by
  unfold apNeutralLaw
  rw [dite_eq_left ⟨hlam, hx, h2⟩]
  exact Classical.choose_spec (apInfiniteSimplexLaw_exists le_rfl hlam hx h2)

theorem apNeutralLaw_map_projTail {lam : ℝ} (hlam : 0 ≤ lam)
    {x : ℕ → ℝ} (hx : x ∈ infiniteSimplex) (h2 : FiniteSecondLoad x) (K : ℕ) :
    IsAPTruncatedDiffusionLaw (K + 1) 0 lam (projTail K x)
      ((apNeutralLaw lam x).map (projTailPath K)) := by
  have hLaw := apNeutralLaw_isAPInfiniteSimplexLaw hlam hx h2
  have hM := apNeutral_map_projTail_martingale hLaw.isProbabilityMeasure hLaw.mem_ae
    hLaw.martingale K
  refine ⟨hM.1, ?_, hM.2.1, hM.2.2⟩
  have hcl : IsClosed {v : C(ℝ≥0, Fin (K + 2) → ℝ) | v 0 = projTail K x} :=
    isClosed_eq (continuous_eval_const 0) continuous_const
  rw [ae_map_iff (continuous_projTailPath K).measurable.aemeasurable hcl.measurableSet]
  filter_upwards [hLaw.start_ae] with w hw
  change projTail K (w 0) = projTail K x
  rw [hw]

end NeutralProjectionAndUniqueness

section FellerMeasurability

theorem measurableSet_infiniteSimplex : MeasurableSet infiniteSimplex := by
  let N : Set (ℕ → ℝ) := {x | ∀ k : ℕ, 0 ≤ x k}
  let S : Set (ℕ → ℝ) := {x | (∑' k : ℕ, ENNReal.ofReal (x k)) = 1}
  have hNm : MeasurableSet N := by
    have heq : N = ⋂ k : ℕ, {x : ℕ → ℝ | 0 ≤ x k} := by ext x; simp [N]
    rw [heq]
    exact MeasurableSet.iInter fun k => measurableSet_le measurable_const (measurable_pi_apply k)
  have hSm : MeasurableSet S := by
    have hm : Measurable fun x : ℕ → ℝ => ∑' k : ℕ, ENNReal.ofReal (x k) :=
      Measurable.tsum fun k => ENNReal.measurable_ofReal.comp (measurable_pi_apply k)
    exact hm (measurableSet_singleton 1)
  have hEq : infiniteSimplex = N ∩ S := by
    ext x
    simp only [infiniteSimplex, mem_ofPred_eq, mem_inter_iff, N, S]
    constructor
    · rintro ⟨hnn, hsum⟩
      refine ⟨hnn, ?_⟩
      rw [← ENNReal.ofReal_tsum_of_nonneg hnn hsum.summable, hsum.tsum_eq, ENNReal.ofReal_one]
    · rintro ⟨hnn, htsum⟩
      refine ⟨hnn, ?_⟩
      have hsumm : Summable x := by
        refine summable_of_sum_range_le hnn (c := 1) fun L => ?_
        have h1 : ENNReal.ofReal (∑ k ∈ Finset.range L, x k) ≤ 1 := by
          rw [ENNReal.ofReal_sum_of_nonneg fun k _ => hnn k, ← htsum]
          exact ENNReal.sum_le_tsum (Finset.range L)
        exact (ENNReal.ofReal_le_iff_le_toReal ENNReal.one_ne_top).mp h1
      have htot : ∑' k : ℕ, x k = 1 := by
        have h1 : ENNReal.ofReal (∑' k : ℕ, x k) = ENNReal.ofReal 1 := by
          rw [ENNReal.ofReal_tsum_of_nonneg hnn hsumm, htsum, ENNReal.ofReal_one]
        exact (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg hnn) zero_le_one).mp h1
      simpa only [htot] using hsumm.hasSum
  rw [hEq]
  exact hNm.inter hSm

theorem measurableSet_infiniteSimplex_finiteSecondLoad :
    MeasurableSet {x : ℕ → ℝ | x ∈ infiniteSimplex ∧ FiniteSecondLoad x} := by
  let T : Set (ℕ → ℝ) := {x | (∑' k : ℕ, ENNReal.ofReal ((k : ℝ) ^ 2 * x k)) < ⊤}
  have hTm : MeasurableSet T := by
    have hm : Measurable fun x : ℕ → ℝ => ∑' k : ℕ, ENNReal.ofReal ((k : ℝ) ^ 2 * x k) :=
      Measurable.tsum fun k =>
        ENNReal.measurable_ofReal.comp (measurable_const.mul (measurable_pi_apply k))
    exact hm measurableSet_Iio
  have hEq : {x : ℕ → ℝ | x ∈ infiniteSimplex ∧ FiniteSecondLoad x} = infiniteSimplex ∩ T := by
    ext x
    simp only [mem_ofPred_eq, mem_inter_iff, T]
    constructor
    · rintro ⟨hx, h2⟩
      refine ⟨hx, ?_⟩
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => mul_nonneg (sq_nonneg _) (hx.1 k)) h2]
      exact ENNReal.ofReal_lt_top
    · rintro ⟨hx, hlt⟩
      refine ⟨hx, ?_⟩
      have hnn (k : ℕ) : 0 ≤ (k : ℝ) ^ 2 * x k := mul_nonneg (sq_nonneg _) (hx.1 k)
      refine summable_of_sum_range_le hnn
        (c := (∑' k : ℕ, ENNReal.ofReal ((k : ℝ) ^ 2 * x k)).toReal) fun L => ?_
      have h1 : ENNReal.ofReal (∑ k ∈ Finset.range L, (k : ℝ) ^ 2 * x k) ≤
          ∑' k : ℕ, ENNReal.ofReal ((k : ℝ) ^ 2 * x k) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun k _ => hnn k]
        exact ENNReal.sum_le_tsum (Finset.range L)
      exact (ENNReal.ofReal_le_iff_le_toReal hlt.ne).mp h1
  rw [hEq]
  exact measurableSet_infiniteSimplex.inter hTm

open Classical in
private noncomputable def apTruncLaw (K : ℕ) (lam : ℝ) (y : Fin (K + 2) → ℝ) :
    Measure C(ℝ≥0, Fin (K + 2) → ℝ) :=
  if h : 0 ≤ lam ∧ y ∈ loadSimplex (K + 1) then
    Classical.choose (apTruncatedDiffusionLaw_exists (K := K + 1) le_rfl h.1 h.2)
  else 0

private theorem apTruncLaw_isAPTruncatedDiffusionLaw {K : ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    {y : Fin (K + 2) → ℝ} (hy : y ∈ loadSimplex (K + 1)) :
    IsAPTruncatedDiffusionLaw (K + 1) 0 lam y (apTruncLaw K lam y) := by
  unfold apTruncLaw
  rw [dite_eq_left ⟨hlam, hy⟩]
  exact Classical.choose_spec (apTruncatedDiffusionLaw_exists (K := K + 1) le_rfl hlam hy)

private noncomputable def apTruncProba (K : ℕ) {lam : ℝ} (hlam : 0 ≤ lam)
    (y : loadSimplex (K + 1)) : ProbabilityMeasure C(ℝ≥0, Fin (K + 2) → ℝ) :=
  ⟨apTruncLaw K lam y.1, (apTruncLaw_isAPTruncatedDiffusionLaw hlam y.2).isProbabilityMeasure⟩

private theorem isAPTruncatedDiffusionLaw_of_tendsto {K : ℕ} {lam : ℝ}
    {ySeq : ℕ → Fin (K + 2) → ℝ} {y : Fin (K + 2) → ℝ}
    (hy : Tendsto ySeq atTop (𝓝 y))
    {PSeq : ℕ → ProbabilityMeasure C(ℝ≥0, Fin (K + 2) → ℝ)}
    {Q : ProbabilityMeasure C(ℝ≥0, Fin (K + 2) → ℝ)}
    (hP : Tendsto PSeq atTop (𝓝 Q))
    (hLaw : ∀ n, IsAPTruncatedDiffusionLaw (K + 1) 0 lam (ySeq n) (PSeq n : Measure _)) :
    IsAPTruncatedDiffusionLaw (K + 1) 0 lam y (Q : Measure _) := by
  let G := Fin (K + 2)
  let E := C(ℝ≥0, G → ℝ)
  have hInit (n : ℕ) : (PSeq n).map (fun w : E => w 0) = diracProba (ySeq n) := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map]
    calc ((PSeq n : Measure E).map fun w : E => w 0)
        = (PSeq n : Measure E).map (fun _ => ySeq n) := Measure.map_congr (hLaw n).start_ae
      _ = Measure.dirac (ySeq n) := by simp
      _ = (diracProba (ySeq n) : Measure (G → ℝ)) := rfl
  have hPush := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous PSeq Q hP
    (continuous_eval_const (0 : ℝ≥0))
  have hDirac : Tendsto (fun n => (PSeq n).map (fun w : E => w 0)) atTop (𝓝 (diracProba y)) := by
    simp_rw [hInit]
    exact (continuous_diracProba.tendsto y).comp hy
  have hQ0 : Q.map (fun w : E => w 0) = diracProba y := tendsto_nhds_unique hPush hDirac
  have hStart : ∀ᵐ w ∂(Q : Measure E), w 0 = y := by
    have hAE : ∀ᵐ v ∂((Q.map (fun w : E => w 0) : ProbabilityMeasure (G → ℝ)) : Measure (G → ℝ)),
        v = y := by
      rw [hQ0]
      exact (ae_dirac_iff (measurableSet_singleton _)).mpr rfl
    exact ae_of_ae_map (continuous_eval_const 0).aemeasurable hAE
  let ES : Set E := {w | ∀ t : ℝ≥0, w t ∈ loadSimplex (K + 1)}
  have hES : IsClosed ES := by
    have heq : ES = ⋂ t : ℝ≥0, {w : E | w t ∈ loadSimplex (K + 1)} := by ext w; simp [ES]
    rw [heq]
    exact isClosed_iInter fun t => (isClosed_loadSimplex (K + 1)).preimage (continuous_eval_const t)
  have hMassN (n : ℕ) : (PSeq n : Measure E) ES = 1 :=
    (mem_ae_iff_prob_eq_one hES.measurableSet).mp (hLaw n).mem_ae
  have hMass : (Q : Measure E) ES = 1 := by
    have hp := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hP hES
    simp only [hMassN, limsup_const] at hp
    exact one_le_prob_iff.mp hp
  have hSupport : ∀ᵐ w ∂(Q : Measure E), ∀ t : ℝ≥0, w t ∈ loadSimplex (K + 1) :=
    (mem_ae_iff_prob_eq_one hES.measurableSet).mpr hMass
  refine ⟨inferInstance, hStart, hSupport, ?_⟩
  intro f s t hst m r hr h
  let AF : (G → ℝ) → ℝ := fun v => MvPolynomial.eval v (apTruncatedGenerator (K + 1) 0 lam f)
  have hF : Continuous (fun v : G → ℝ => MvPolynomial.eval v f) := MvPolynomial.continuous_eval f
  have hAF : Continuous AF := MvPolynomial.continuous_eval _
  let Φ : E →ᵇ ℝ := vecTestBCF hF hAF s t r h
  have hZeroN (n : ℕ) : (∫ w, Φ w ∂(PSeq n : Measure E)) = 0 := by
    have hcongr : (fun w : E => Φ w) =ᵐ[(PSeq n : Measure E)]
        (fun w : E => (MvPolynomial.eval (w t) f - MvPolynomial.eval (w s) f -
          ∫ u in (s : ℝ)..t, AF (w u.toNNReal)) * h (fun j => w (r j))) := by
      filter_upwards [(hLaw n).mem_ae] with w hw
      have hcl : ∀ u : ℝ≥0, clampVec (w u) = w u :=
        fun u => clampVec_of_mem (loadSimplex_subset_cube (K + 1) (hw u))
      change vecTest (fun v : G → ℝ => MvPolynomial.eval v f) AF s t r h w = _
      simp only [vecTest, hcl]
    exact (integral_congr_ae hcongr).trans ((hLaw n).martingale f s t hst m r hr h)
  have hLim := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hP) Φ
  have hQPhi : (∫ w, Φ w ∂(Q : Measure E)) = 0 := by
    simp_rw [hZeroN] at hLim
    exact tendsto_nhds_unique hLim tendsto_const_nhds
  refine (integral_congr_ae ?_).trans hQPhi
  filter_upwards [hSupport] with w hw
  have hcl : ∀ u : ℝ≥0, clampVec (w u) = w u :=
    fun u => clampVec_of_mem (loadSimplex_subset_cube (K + 1) (hw u))
  change _ = vecTest (fun v : G → ℝ => MvPolynomial.eval v f) AF s t r h w
  simp only [vecTest, hcl, AF]

private theorem apTruncLaw_isTight (K : ℕ) {lam : ℝ} (hlam : 0 ≤ lam) :
    IsTightMeasureSet
      {((apTruncProba K hlam y : ProbabilityMeasure C(ℝ≥0, Fin (K + 2) → ℝ)) :
        Measure C(ℝ≥0, Fin (K + 2) → ℝ)) | y : loadSimplex (K + 1)} := by
  classical
  let G := Fin (K + 2)
  let E := C(ℝ≥0, G → ℝ)
  let M : ℕ → ℕ := fun n => n + apMoranOffset (K + 1) 0 lam
  let Cn := fun n => apMoranChain (K + 1) le_rfl hlam n
  let Y : ∀ n, (Fin (M n) → G) → G → ℝ := fun n => loadFreq (K + 1) (M n)
  let tau : ℕ → ℝ := fun n => (M n : ℝ) ^ 2
  let delta : ℕ → ℝ := fun n => 1 / (M n : ℝ)
  let e : ℕ → ℝ := fun n => (tau n)⁻¹
  have hM (n : ℕ) : 0 < M n := apMoranOffset_pos (K + 1) 0 lam n
  have hMt : Tendsto (fun n => (M n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat _)
  have hTau : Tendsto tau atTop atTop := (tendsto_pow_atTop two_ne_zero).comp hMt
  have hDelta : Tendsto delta atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat _)
  have he : Tendsto e atTop (𝓝 0) := hTau.inv_tendsto_atTop
  have hYcube : ∀ n v, Y n v ∈ cube G := fun n v =>
    loadSimplex_subset_cube (K + 1) (loadFreq_mem_loadSimplex (hM n) v)
  have hstep (n : ℕ) (v v' : Fin (M n) → G) (h : (Cn n).P v v' ≠ 0) (k : G) :
      |Y n v' k - Y n v k| ≤ delta n :=
    apMoranChain_step (K + 1) le_rfl hlam n h k
  obtain ⟨c0, hc0⟩ := exists_apMoranChain_drift_le (K + 1) le_rfl hlam
  let c := max c0 1
  have hBeta : ∀ k : G, ∀ᶠ n in atTop, ∀ v,
      |(Cn n).expect (fun v' => Y n v' k) v - Y n v k| ≤ c / tau n := fun k =>
    Eventually.of_forall fun n v =>
      (hc0 n v k).trans (div_le_div_of_nonneg_right (le_max_left c0 1) (sq_nonneg _))
  have hSecond : ∀ k : G, ∀ᶠ n in atTop, ∀ v,
      (Cn n).expect (fun v' => (Y n v' k - Y n v k) ^ 2) v ≤ c / tau n := fun k =>
    Eventually.of_forall fun n v => by
      refine (expect_pow_le_of_step (Cn n) (fun v' => Y n v' k) v
        (fun v' hv => hstep n v v' hv k) 2).trans ?_
      change (1 / (M n : ℝ)) ^ 2 ≤ c / (M n : ℝ) ^ 2
      rw [div_pow, one_pow]
      exact div_le_div_of_nonneg_right (le_max_right c0 1) (sq_nonneg _)
  have hFourth : ∀ k : G, ∀ᶠ n in atTop, ∀ v,
      (Cn n).expect (fun v' => (Y n v' k - Y n v k) ^ 4) v ≤ e n / tau n := fun k =>
    Eventually.of_forall fun n v =>
      (expect_pow_le_of_step (Cn n) (fun v' => Y n v' k) v
        (fun v' hv => hstep n v v' hv k) 4).trans (le_of_eq (by
        dsimp [delta, e, tau]; simp only [div_eq_mul_inv]; ring))
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  set η : ℝ≥0∞ := ε / (Fintype.card G + 1)
  have hη : η ≠ 0 := ENNReal.div_ne_zero.2 ⟨hε.ne', by simp⟩
  have hcoord := fun i : G => exists_unitModulus_of_drift Cn (fun n z => Y n z i) tau
    (fun n z => hYcube n z i (mem_univ i)) hTau c e (hBeta i) (hSecond i) (hFourth i) he hη
  choose δ hδ hδn using hcoord
  let Φ : (G → C(ℝ≥0, ℝ)) → E := fun w => ContinuousMap.pi w
  have hΦ : Continuous Φ := by
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    exact continuous_pi fun i => continuous_eval.comp
      (((continuous_apply i).comp continuous_fst).prodMk continuous_snd)
  let Kc : Set E := Φ '' Set.pi univ fun i => unitModulusSet (δ i)
  have hKc : IsCompact Kc :=
    (isCompact_univ_pi fun i => isCompact_unitModulusSet (hδ i)).image hΦ
  refine ⟨Kc, hKc, ?_⟩
  rintro _ ⟨y, rfl⟩
  have hKc_compl (n : ℕ) (z : Fin (M n) → G) :
      ((Cn n).pathLaw z).map (fun ω => vecPath (tau n) fun m => Y n (ω m)) Kcᶜ ≤ ε := by
    rw [Measure.map_apply (measurable_vecPath (Y n) (tau n)) hKc.isClosed.measurableSet.compl]
    have hsub : (fun ω : ℕ → Fin (M n) → G => vecPath (tau n) fun m => Y n (ω m)) ⁻¹' Kcᶜ ⊆
        ⋃ i, {ω | ¬ UnitModulus (δ i) (rescaledPath (tau n) fun m => Y n (ω m) i)} := by
      intro ω hω
      by_contra hc
      simp only [mem_iUnion, mem_ofPred_eq, not_exists, not_not] at hc
      exact hω ⟨fun i => rescaledPath (tau n) fun m => Y n (ω m) i, fun i _ => hc i, rfl⟩
    calc _ ≤ (Cn n).pathLaw z
          (⋃ i, {ω | ¬ UnitModulus (δ i) (rescaledPath (tau n) fun m => Y n (ω m) i)}) :=
          measure_mono hsub
      _ ≤ ∑ i, (Cn n).pathLaw z
          {ω | ¬ UnitModulus (δ i) (rescaledPath (tau n) fun m => Y n (ω m) i)} :=
          measure_iUnion_fintype_le _ _
      _ ≤ ∑ _i : G, η := Finset.sum_le_sum fun i _ => hδn i n z
      _ = Fintype.card G * η := by simp
      _ ≤ (Fintype.card G + 1) * η := by gcongr; exact le_self_add
      _ = ε := ENNReal.mul_div_cancel (by simp) (by simp)
  obtain ⟨vSeq, hApprox⟩ := loadSimplex_exists_loadFreq_tendsto y.2
  let z := fun n => vSeq (M n)
  let pi : ∀ n, (Fin (M n) → G) → ℝ := fun n v => if v = z n then 1 else 0
  have hpi0 : ∀ n v, 0 ≤ pi n v := by intros; dsimp [pi]; split_ifs <;> norm_num
  have hpi1 : ∀ n, ∑ v, pi n v = 1 := fun n => Fintype.sum_ite_eq' (z n) (fun _ => (1 : ℝ))
  let mu : ℕ → ProbabilityMeasure E := fun n => vecLaw (Cn n) (Y n) (tau n) (hpi0 n) (hpi1 n)
  have hMixEq (n : ℕ) : mixLaw (Cn n) (pi n) = (Cn n).pathLaw (z n) := by
    unfold mixLaw
    convert Fintype.sum_ite_eq' (z n) (fun v => (Cn n).pathLaw v) using 1
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hv : v = z n <;> simp [pi, hv]
  have hMuKc (n : ℕ) : 1 - ε ≤ (mu n : Measure E) Kc := by
    have hcomp : (mu n : Measure E) Kcᶜ ≤ ε := by
      change ((mixLaw (Cn n) (pi n)).map
        (fun ω => vecPath (tau n) fun m => Y n (ω m))) Kcᶜ ≤ ε
      rw [hMixEq n]
      exact hKc_compl n (z n)
    have h1 := prob_compl_eq_one_sub (μ := (mu n : Measure E)) hKc.isClosed.measurableSet
    rw [h1] at hcomp
    exact tsub_le_iff_right.mpr ((add_comm ε _).symm ▸ tsub_le_iff_right.mp hcomp)
  have hTightMu : IsTightMeasureSet
      {((ν : ProbabilityMeasure E) : Measure E) | ν ∈ range mu} :=
    apMoranChain_isTight le_rfl hlam z
  obtain ⟨Q, _, psi, hPsi, hWeak⟩ :=
    (isCompact_closure_of_isTightMeasureSet hTightMu).tendsto_subseq
      (fun n => subset_closure (mem_range_self n))
  have hCluster : MapClusterPt Q atTop mu := (hWeak.mapClusterPt).of_comp hPsi.tendsto_atTop
  have hStep : ∀ᶠ n in atTop, ∀ v v', (Cn n).P v v' ≠ 0 → dist (Y n v') (Y n v) ≤ delta n :=
    Eventually.of_forall fun n v v' hv =>
      (dist_pi_le_iff (by dsimp [delta]; positivity)).mpr fun k => by
        simpa only [Real.dist_eq] using hstep n v v' hv k
  have hQlaw : IsAPTruncatedDiffusionLaw (K + 1) 0 lam y.1 (Q : Measure E) := by
    let ES : Set E := {w | ∀ t : ℝ≥0, w t ∈ loadSimplex (K + 1)}
    have hES : IsClosed ES := by
      have heq : ES = ⋂ t : ℝ≥0, {w : E | w t ∈ loadSimplex (K + 1)} := by ext w; simp [ES]
      rw [heq]
      exact isClosed_iInter fun t =>
        (isClosed_loadSimplex (K + 1)).preimage (continuous_eval_const t)
    have hFinMass (n : ℕ) : (mu n : Measure E) ES = 1 := by
      change ((mixLaw (Cn n) (pi n)).map
        (fun a => vecPath (tau n) fun j => Y n (a j))) ES = 1
      rw [Measure.map_apply (measurable_vecPath (Y n) (tau n)) hES.measurableSet]
      have hpre : (fun a : ℕ → Fin (M n) → G =>
          vecPath (tau n) fun j => Y n (a j)) ⁻¹' ES = Set.univ := by
        apply Set.eq_univ_of_forall
        intro a t
        exact vint_mem (convex_loadSimplex (K + 1))
          (fun j => loadFreq_mem_loadSimplex (hM n) (a j)) (tau n * (t : ℝ))
      rw [hpre]
      have := isProbabilityMeasure_mixLaw (Cn n) (hpi0 n) (hpi1 n)
      exact measure_univ
    have hMass : (Q : Measure E) ES = 1 := by
      have hp := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hWeak hES
      have hconst : (atTop.limsup fun n => ((mu ∘ psi) n : Measure E) ES) = 1 := by
        simp only [Function.comp_apply, hFinMass]; exact limsup_const 1
      rw [hconst] at hp
      exact one_le_prob_iff.mp hp
    have hSupport : ∀ᵐ w ∂(Q : Measure E), ∀ t : ℝ≥0, w t ∈ loadSimplex (K + 1) :=
      (mem_ae_iff_prob_eq_one hES.measurableSet).mpr hMass
    have hInitFin (n : ℕ) : (mu n).map (fun w : E => w 0) = diracProba (Y n (z n)) := by
      apply ProbabilityMeasure.toMeasure_injective
      rw [ProbabilityMeasure.toMeasure_map]
      change (((mixLaw (Cn n) (pi n)).map
        (fun a => vecPath (tau n) fun j => Y n (a j))).map (fun w : E => w 0)) = _
      rw [hMixEq n, Measure.map_map (continuous_eval_const 0).measurable
        (measurable_vecPath (Y n) (tau n))]
      have hae : (fun a => (vecPath (tau n) fun j => Y n (a j)) 0) =ᵐ[(Cn n).pathLaw (z n)]
          fun _ => Y n (z n) := by
        filter_upwards [(Cn n).ae_eval_zero (z n)] with a ha
        ext k
        simp only [vecPath_apply, vint, NNReal.coe_zero, mul_zero,
          interpolate_of_nonpos _ le_rfl, ha]
      change ((Cn n).pathLaw (z n)).map
        (fun a => (vecPath (tau n) fun j => Y n (a j)) 0) = _
      rw [Measure.map_congr hae, Measure.map_const]
      simp [diracProba]
    have hPush := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous
      (mu ∘ psi) Q hWeak (continuous_eval_const (0 : ℝ≥0))
    have hDirac : Tendsto (fun n => (mu (psi n)).map (fun w : E => w 0)) atTop
        (𝓝 (diracProba y.1)) := by
      simp_rw [hInitFin]
      exact (continuous_diracProba.tendsto _).comp
        ((hApprox.comp (tendsto_add_atTop_nat _)).comp hPsi.tendsto_atTop)
    have hStart : ∀ᵐ w ∂(Q : Measure E), w 0 = y.1 := by
      have hAE : ∀ᵐ v ∂((Q.map (fun w : E => w 0) : ProbabilityMeasure (G → ℝ)) : Measure (G → ℝ)),
          v = y.1 := by
        rw [tendsto_nhds_unique hPush hDirac]
        exact (ae_dirac_iff (measurableSet_singleton _)).mpr rfl
      exact ae_of_ae_map (continuous_eval_const 0).aemeasurable hAE
    refine ⟨inferInstance, hStart, hSupport, ?_⟩
    intro f s t hst m r hr h
    let AF : (G → ℝ) → ℝ := fun v => MvPolynomial.eval v (apTruncatedGenerator (K + 1) 0 lam f)
    have hF : Continuous (fun v : G → ℝ => MvPolynomial.eval v f) := MvPolynomial.continuous_eval f
    have hAF : Continuous AF := MvPolynomial.continuous_eval _
    have hGen : ∀ eps > 0, ∀ᶠ n in atTop, ∀ v,
        |tau n * ((Cn n).expect ((fun v => MvPolynomial.eval v f) ∘ Y n) v -
          MvPolynomial.eval (Y n v) f) - AF (Y n v)| ≤ eps := by
      intro eps heps
      obtain ⟨B, hB⟩ := exists_apMoranChain_generator_le (K + 1) le_rfl hlam f
      have hVan : Tendsto (fun n => B / (M n : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hMt
      filter_upwards [hVan.eventually (gt_mem_nhds heps)] with n hn v
      exact (hB n v).trans hn.le
    have hZero : Tendsto (fun n => ∫ w, vecTestBCF hF hAF s t r h w
        ∂(mu n : Measure E)) atTop (𝓝 0) := by
      apply tendsto_zero_of_forall_eventually_abs_le (‖h‖ * (2 * t + 5))
      intro eps heps
      filter_upwards [eventually_abs_integral_vecTest_le Cn Y tau hYcube hTau delta hDelta hStep
        hF hAF hGen hst r hr h heps] with n hn
      rw [integral_vecLaw]
      simp only [pi, ite_mul, one_mul, zero_mul, Fintype.sum_ite_eq']
      change |∫ a, vecTest (fun v : G → ℝ => MvPolynomial.eval v f) AF s t r h
        (vecPath (tau n) fun j => Y n (a j)) ∂(Cn n).pathLaw (z n)| ≤ _
      simpa only [mul_assoc] using hn (z n)
    have hDefect := integral_eq_zero_of_mapClusterPt hCluster (vecTestBCF hF hAF s t r h) hZero
    refine (integral_congr_ae ?_).trans hDefect
    filter_upwards [hSupport] with w hw
    have hcl : ∀ u : ℝ≥0, clampVec (w u) = w u :=
      fun u => clampVec_of_mem (loadSimplex_subset_cube (K + 1) (hw u))
    change _ = vecTest (fun v : G → ℝ => MvPolynomial.eval v f) AF s t r h w
    simp only [vecTest, hcl, AF]
  have hQeq : (Q : Measure E) = (apTruncProba K hlam y : Measure E) :=
    apTruncatedDiffusionLaw_unique hQlaw (apTruncLaw_isAPTruncatedDiffusionLaw hlam y.2)
  have hPort := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hWeak hKc.isClosed
  have hge : 1 - ε ≤ (Q : Measure E) Kc := by
    have hconst : (1 - ε : ℝ≥0∞) = atTop.limsup fun _ : ℕ => (1 - ε : ℝ≥0∞) :=
      (limsup_const _).symm
    refine (hconst.trans_le ?_).trans hPort
    exact limsup_le_limsup (Eventually.of_forall fun n => hMuKc (psi n))
      (by isBoundedDefault) (by isBoundedDefault)
  rw [hQeq] at hge
  rw [prob_compl_eq_one_sub hKc.isClosed.measurableSet]
  exact tsub_le_iff_right.mpr ((add_comm _ ε).symm ▸ tsub_le_iff_right.mp hge)

private theorem continuous_apTruncProba (K : ℕ) {lam : ℝ} (hlam : 0 ≤ lam) :
    Continuous (apTruncProba K hlam) := by
  rw [continuous_iff_seqContinuous]
  intro ySeq y hy
  have hTight : IsTightMeasureSet
      {((μ : ProbabilityMeasure C(ℝ≥0, Fin (K + 2) → ℝ)) :
          Measure C(ℝ≥0, Fin (K + 2) → ℝ)) |
        μ ∈ range (fun n => apTruncProba K hlam (ySeq n))} := by
    refine (apTruncLaw_isTight K hlam).subset ?_
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    exact ⟨ySeq n, rfl⟩
  have hCompact : IsCompact (closure (range (fun n => apTruncProba K hlam (ySeq n)))) :=
    isCompact_closure_of_isTightMeasureSet hTight
  refine tendsto_of_subseq_tendsto fun φ hφ => ?_
  obtain ⟨Q, _, ψ, hψ, hWeak⟩ := hCompact.tendsto_subseq
    (fun n => subset_closure (mem_range_self (φ n)))
  refine ⟨ψ, ?_⟩
  have hySub : Tendsto (fun n => (ySeq (φ (ψ n))).1) atTop (𝓝 y.1) :=
    (continuous_subtype_val.tendsto y).comp ((hy.comp hφ).comp hψ.tendsto_atTop)
  have hQLaw := isAPTruncatedDiffusionLaw_of_tendsto hySub hWeak
    (fun n => apTruncLaw_isAPTruncatedDiffusionLaw hlam (ySeq (φ (ψ n))).2)
  have hQeq : Q = apTruncProba K hlam y :=
    ProbabilityMeasure.toMeasure_injective
      (apTruncatedDiffusionLaw_unique hQLaw (apTruncLaw_isAPTruncatedDiffusionLaw hlam y.2))
  rwa [hQeq] at hWeak

private theorem measurable_apTruncLaw_apply (K : ℕ) {lam : ℝ} (hlam : 0 ≤ lam)
    {B : Set C(ℝ≥0, Fin (K + 2) → ℝ)} (hB : MeasurableSet B) :
    Measurable (fun y : Fin (K + 2) → ℝ => apTruncLaw K lam y B) := by
  have hClosed : ∀ F : Set C(ℝ≥0, Fin (K + 2) → ℝ), IsClosed F →
      Measurable (fun y : Fin (K + 2) → ℝ => apTruncLaw K lam y F) := by
    intro F hF
    apply measurable_of_Ici
    intro c
    by_cases hc0 : c = 0
    · subst hc0
      have : (fun y : Fin (K + 2) → ℝ => apTruncLaw K lam y F) ⁻¹' Ici 0 = Set.univ := by
        ext y; simp
      rw [this]; exact MeasurableSet.univ
    · have hEq : (fun y : Fin (K + 2) → ℝ => apTruncLaw K lam y F) ⁻¹' Ici c =
          {y : Fin (K + 2) → ℝ | y ∈ loadSimplex (K + 1) ∧ c ≤ apTruncLaw K lam y F} := by
        ext y
        simp only [Set.mem_preimage, Set.mem_Ici, mem_ofPred_eq]
        constructor
        · intro h
          refine ⟨?_, h⟩
          by_contra hy
          have hz : apTruncLaw K lam y F = 0 := by
            simp [apTruncLaw, hlam, hy]
          rw [hz] at h
          exact hc0 (le_antisymm h zero_le)
        · exact fun h => h.2
      rw [hEq]
      refine IsClosed.measurableSet ?_
      apply IsSeqClosed.isClosed
      intro u a hu hlim
      have ha : a ∈ loadSimplex (K + 1) :=
        (isClosed_loadSimplex (K + 1)).mem_of_tendsto hlim (Eventually.of_forall fun n => (hu n).1)
      refine ⟨ha, ?_⟩
      have hSub : Tendsto (fun n => (⟨u n, (hu n).1⟩ : loadSimplex (K + 1))) atTop
          (𝓝 ⟨a, ha⟩) := tendsto_subtype_rng.mpr hlim
      have hWeak : Tendsto (fun n => apTruncProba K hlam ⟨u n, (hu n).1⟩) atTop
          (𝓝 (apTruncProba K hlam ⟨a, ha⟩)) :=
        ((continuous_apTruncProba K hlam).tendsto ⟨a, ha⟩).comp hSub
      have hPort := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hWeak hF
      have hconst : c = atTop.limsup fun _ : ℕ => c := (limsup_const c).symm
      refine (hconst.trans_le ?_).trans hPort
      exact limsup_le_limsup (Eventually.of_forall fun n => (hu n).2)
        (by isBoundedDefault) (by isBoundedDefault)
  have hOpen : ∀ U : Set C(ℝ≥0, Fin (K + 2) → ℝ), IsOpen U →
      Measurable (fun y : Fin (K + 2) → ℝ => apTruncLaw K lam y U) := by
    intro U hU
    have hEq : (fun y : Fin (K + 2) → ℝ => apTruncLaw K lam y U) =
        (loadSimplex (K + 1)).indicator (fun y => 1 - apTruncLaw K lam y Uᶜ) := by
      funext y
      by_cases hy : y ∈ loadSimplex (K + 1)
      · rw [Set.indicator_of_mem hy]
        let _ := (apTruncLaw_isAPTruncatedDiffusionLaw hlam hy).isProbabilityMeasure
        have := prob_compl_eq_one_sub (μ := apTruncLaw K lam y) hU.measurableSet
        rw [this, ENNReal.sub_sub_cancel ENNReal.one_ne_top prob_le_one]
      · rw [Set.indicator_of_notMem hy]
        simp [apTruncLaw, hlam, hy]
    rw [hEq]
    exact (measurable_const.sub (hClosed Uᶜ hU.isClosed_compl)).indicator
      (isClosed_loadSimplex (K + 1)).measurableSet
  refine MeasurableSpace.induction_on_inter
    (C := fun B _ => Measurable (fun y : Fin (K + 2) → ℝ => apTruncLaw K lam y B))
    (s := {U : Set C(ℝ≥0, Fin (K + 2) → ℝ) | IsOpen U})
    BorelSpace.measurable_eq isPiSystem_isOpen ?_ ?_ ?_ ?_ B hB
  · simp [measurable_const]
  · intro U hU; exact hOpen U hU
  · intro S hS hSm
    have hEq : (fun y : Fin (K + 2) → ℝ => apTruncLaw K lam y Sᶜ) =
        (loadSimplex (K + 1)).indicator (fun y => 1 - apTruncLaw K lam y S) := by
      funext y
      by_cases hy : y ∈ loadSimplex (K + 1)
      · rw [Set.indicator_of_mem hy]
        let _ := (apTruncLaw_isAPTruncatedDiffusionLaw hlam hy).isProbabilityMeasure
        exact prob_compl_eq_one_sub hS
      · rw [Set.indicator_of_notMem hy]
        simp [apTruncLaw, hlam, hy]
    rw [hEq]
    exact (measurable_const.sub hSm).indicator (isClosed_loadSimplex (K + 1)).measurableSet
  · intro f hdisj hfm hmeas
    have hEq : (fun y : Fin (K + 2) → ℝ => apTruncLaw K lam y (⋃ n, f n)) =
        fun y => ∑' n, apTruncLaw K lam y (f n) := funext fun y => measure_iUnion hdisj hfm
    rw [hEq]
    exact Measurable.tsum hmeas

private def projDown (K₁ K : ℕ) (hK : K₁ ≤ K) (y : Fin (K + 2) → ℝ) : Fin (K₁ + 2) → ℝ :=
  fun k => if hk : k.val < K₁ + 1 then y ⟨k.val, by omega⟩
    else 1 - ∑ j : Fin (K₁ + 1), y ⟨j.val, by omega⟩

private theorem continuous_projDown (K₁ K : ℕ) (hK : K₁ ≤ K) : Continuous (projDown K₁ K hK) := by
  refine continuous_pi fun k => ?_
  dsimp only [projDown]
  split_ifs
  · exact continuous_apply _
  · exact continuous_const.sub (continuous_finsetSum _ fun j _ => continuous_apply _)

private def projDownPath (K₁ K : ℕ) (hK : K₁ ≤ K) (v : C(ℝ≥0, Fin (K + 2) → ℝ)) :
    C(ℝ≥0, Fin (K₁ + 2) → ℝ) where
  toFun t := projDown K₁ K hK (v t)
  continuous_toFun := (continuous_projDown K₁ K hK).comp v.continuous

private theorem continuous_projDownPath (K₁ K : ℕ) (hK : K₁ ≤ K) :
    Continuous (projDownPath K₁ K hK) :=
  (ContinuousMap.mk (projDown K₁ K hK) (continuous_projDown K₁ K hK)).continuous_postcomp

private theorem projDownPath_comp_projTailPath {K₁ K : ℕ} (hK : K₁ ≤ K)
    (w : C(ℝ≥0, ℕ → ℝ)) :
    projDownPath K₁ K hK (projTailPath K w) = projTailPath K₁ w := by
  ext t k
  dsimp only [projDownPath, projTailPath, ContinuousMap.coe_mk, projDown, projTail]
  split_ifs with h1 h2
  · rfl
  · omega
  · congr 1
    rw [← Fin.sum_univ_eq_sum_range (w t) (K₁ + 1)]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj : j.val < K + 1 := by omega
    simp [hj]

theorem measurable_apNeutralLaw_apply {lam : ℝ} (hlam : 0 ≤ lam)
    {A : Set C(ℝ≥0, ℕ → ℝ)} (hA : MeasurableSet A) :
    Measurable (fun x : ℕ → ℝ => apNeutralLaw lam x A) := by
  let D : Set (ℕ → ℝ) := {x | x ∈ infiniteSimplex ∧ FiniteSecondLoad x}
  have hDm : MeasurableSet D := measurableSet_infiniteSimplex_finiteSecondLoad
  let 𝒞 : Set (Set C(ℝ≥0, ℕ → ℝ)) :=
    {A | ∃ (K : ℕ) (B : Set C(ℝ≥0, Fin (K + 2) → ℝ)), MeasurableSet B ∧ A = projTailPath K ⁻¹' B}
  have hPi : IsPiSystem 𝒞 := by
    rintro A₁ ⟨K₁, B₁, hB₁, rfl⟩ A₂ ⟨K₂, B₂, hB₂, rfl⟩ _
    let K := max K₁ K₂
    refine ⟨K, projDownPath K₁ K (le_max_left _ _) ⁻¹' B₁ ∩
        projDownPath K₂ K (le_max_right _ _) ⁻¹' B₂,
      ((continuous_projDownPath K₁ K (le_max_left _ _)).measurable hB₁).inter
        ((continuous_projDownPath K₂ K (le_max_right _ _)).measurable hB₂), ?_⟩
    ext w
    simp only [mem_inter_iff, Set.mem_preimage, projDownPath_comp_projTailPath]
  have hGen : (inferInstance : MeasurableSpace C(ℝ≥0, ℕ → ℝ)) = MeasurableSpace.generateFrom 𝒞 := by
    apply le_antisymm
    · change borel C(ℝ≥0, ℕ → ℝ) ≤ _
      rw [ContinuousMap.borel_eq_iSup_comap_eval]
      refine iSup_le fun t => ?_
      have hb : (borel (ℕ → ℝ)) = MeasurableSpace.pi := BorelSpace.measurable_eq.symm
      rw [hb, MeasurableSpace.pi, MeasurableSpace.comap_iSup]
      refine iSup_le fun k => ?_
      rw [MeasurableSpace.comap_comp]
      rintro _ ⟨U, hU, rfl⟩
      refine MeasurableSpace.measurableSet_generateFrom ?_
      refine ⟨k, {v : C(ℝ≥0, Fin (k + 2) → ℝ) | v t ⟨k, by omega⟩ ∈ U},
        ((measurable_pi_apply (⟨k, by omega⟩ : Fin (k + 2))).comp
          (ContinuousMap.measurable_eval t)) hU, ?_⟩
      ext w
      simp [projTailPath, projTail]
    · refine MeasurableSpace.generateFrom_le ?_
      rintro _ ⟨K, B, hB, rfl⟩
      exact (continuous_projTailPath K).measurable hB
  refine MeasurableSpace.induction_on_inter
    (C := fun A _ => Measurable (fun x : ℕ → ℝ => apNeutralLaw lam x A))
    hGen hPi ?_ ?_ ?_ ?_ A hA
  · simp [measurable_const]
  · rintro _ ⟨K, B, hB, rfl⟩
    have hEq : (fun x : ℕ → ℝ => apNeutralLaw lam x (projTailPath K ⁻¹' B)) =
        D.indicator (fun x => apTruncLaw K lam (projTail K x) B) := by
      funext x
      by_cases hx : x ∈ D
      · rw [Set.indicator_of_mem hx,
          ← Measure.map_apply (continuous_projTailPath K).measurable hB]
        have hLaw := apNeutralLaw_map_projTail hlam hx.1 hx.2 K
        have hEqM := apTruncatedDiffusionLaw_unique hLaw
          (apTruncLaw_isAPTruncatedDiffusionLaw hlam (projTail_mem_loadSimplex hx.1))
        rw [hEqM]
      · rw [Set.indicator_of_notMem hx]
        have hz : apNeutralLaw lam x = 0 := by
          dsimp only [apNeutralLaw]
          exact dite_eq_right fun h => hx ⟨h.2.1, h.2.2⟩
        simp [hz]
    rw [hEq]
    exact ((measurable_apTruncLaw_apply K hlam hB).comp
      (continuous_projTail K).measurable).indicator hDm
  · intro S hS hSm
    have hEq : (fun x : ℕ → ℝ => apNeutralLaw lam x Sᶜ) =
        D.indicator (fun x => 1 - apNeutralLaw lam x S) := by
      funext x
      by_cases hx : x ∈ D
      · rw [Set.indicator_of_mem hx]
        let _ := (apNeutralLaw_isAPInfiniteSimplexLaw hlam hx.1 hx.2).isProbabilityMeasure
        exact prob_compl_eq_one_sub hS
      · rw [Set.indicator_of_notMem hx]
        have hz : apNeutralLaw lam x = 0 := by
          dsimp only [apNeutralLaw]
          exact dite_eq_right fun h => hx ⟨h.2.1, h.2.2⟩
        simp [hz]
    rw [hEq]
    exact (measurable_const.sub hSm).indicator hDm
  · intro f hdisj hfm hmeas
    have hEq : (fun x : ℕ → ℝ => apNeutralLaw lam x (⋃ n, f n)) =
        fun x => ∑' n, apNeutralLaw lam x (f n) := funext fun x => measure_iUnion hdisj hfm
    rw [hEq]
    exact Measurable.tsum hmeas

theorem measurable_apNeutralLaw {lam : ℝ} (hlam : 0 ≤ lam) :
    Measurable (apNeutralLaw lam) :=
  Measure.measurable_of_measurable_coe _ fun _ hA => measurable_apNeutralLaw_apply hlam hA

theorem measurable_apNeutralLaw_lintegral {lam : ℝ} (hlam : 0 ≤ lam)
    {g : C(ℝ≥0, ℕ → ℝ) → ℝ≥0∞} (hg : Measurable g) :
    Measurable (fun x : ℕ → ℝ => ∫⁻ w, g w ∂apNeutralLaw lam x) :=
  (Measure.measurable_lintegral hg).comp (measurable_apNeutralLaw hlam)

end FellerMeasurability

section MarkovProperty

private theorem integral_bind_of_bounded_ae {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) [IsProbabilityMeasure μ] {κ : α → Measure β} (hκ : Measurable κ)
    (hκp : ∀ᵐ a ∂μ, IsProbabilityMeasure (κ a))
    (hκle : ∀ a, κ a Set.univ ≤ 1)
    {f : β → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ y, |f y| ≤ B) :
    (∫ y, f y ∂(μ.bind κ)) = ∫ a, (∫ y, f y ∂κ a) ∂μ := by
  have hbp : IsProbabilityMeasure (μ.bind κ) := by
    refine ⟨?_⟩
    rw [Measure.bind_apply MeasurableSet.univ hκ.aemeasurable]
    have h1 : (fun a => κ a Set.univ) =ᵐ[μ] fun _ => (1 : ℝ≥0∞) :=
      hκp.mono fun a ha => ha.measure_univ
    rw [lintegral_congr_ae h1, lintegral_const, measure_univ, mul_one]
  have hg_nn : ∀ y, 0 ≤ f y + B := fun y => by linarith [(abs_le.mp (hB y)).1]
  have hgm : Measurable (fun y => f y + B) := hf.add measurable_const
  have hInt_f_bind : Integrable f (μ.bind κ) :=
    (integrable_const B).mono' hf.aestronglyMeasurable
      (Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hB y)
  have hfin (a : α) : IsFiniteMeasure (κ a) := ⟨lt_of_le_of_lt (hκle a) ENNReal.one_lt_top⟩
  have hInt_f_k (a : α) : Integrable f (κ a) := by
    let _ := hfin a
    exact (integrable_const B).mono' hf.aestronglyMeasurable
      (Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hB y)
  have hInt_g_k (a : α) : Integrable (fun y => f y + B) (κ a) := by
    let _ := hfin a
    exact (hInt_f_k a).add (integrable_const B)
  have hI_g_nn (a : α) : 0 ≤ ∫ y, (f y + B) ∂κ a := integral_nonneg hg_nn
  have hI_g_eq (a : α) :
      ENNReal.ofReal (∫ y, (f y + B) ∂κ a) = ∫⁻ y, ENNReal.ofReal (f y + B) ∂κ a :=
    ofReal_integral_eq_lintegral_ofReal (hInt_g_k a) (Eventually.of_forall hg_nn)
  have hI_g_meas : Measurable (fun a => ∫ y, (f y + B) ∂κ a) := by
    have h1 : (fun a => ∫ y, (f y + B) ∂κ a) =
        fun a => (∫⁻ y, ENNReal.ofReal (f y + B) ∂κ a).toReal := by
      funext a
      rw [← hI_g_eq a, ENNReal.toReal_ofReal (hI_g_nn a)]
    rw [h1]
    exact ((Measure.measurable_lintegral hgm.ennreal_ofReal).comp hκ).ennreal_toReal
  have hI_g_ae : (fun a => ∫ y, (f y + B) ∂κ a) =ᵐ[μ] fun a => (∫ y, f y ∂κ a) + B := by
    filter_upwards [hκp] with a ha
    rw [integral_add (hInt_f_k a) (integrable_const B), integral_const]
    simp [Measure.real]
  have hI_f_int : Integrable (fun a => ∫ y, f y ∂κ a) μ := by
    have hmeas : AEStronglyMeasurable (fun a => ∫ y, f y ∂κ a) μ := by
      have hsub : (fun a => (∫ y, (f y + B) ∂κ a) - B) =ᵐ[μ] fun a => ∫ y, f y ∂κ a :=
        hI_g_ae.mono fun a ha => by linarith
      exact (hI_g_meas.sub measurable_const).aestronglyMeasurable.congr hsub
    refine (integrable_const B).mono' hmeas ?_
    filter_upwards [hκp] with a ha
    rw [Real.norm_eq_abs]
    calc |∫ y, f y ∂κ a| ≤ ∫ y, |f y| ∂κ a := abs_integral_le_integral_abs
      _ ≤ ∫ _, B ∂κ a := integral_mono (hInt_f_k a).abs (integrable_const B) hB
      _ = B := by simp
  have hmain : (∫ y, (f y + B) ∂(μ.bind κ)) = ∫ a, (∫ y, (f y + B) ∂κ a) ∂μ := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hg_nn) hgm.aestronglyMeasurable,
      Measure.lintegral_bind hκ.aemeasurable hgm.ennreal_ofReal.aemeasurable]
    simp_rw [← hI_g_eq]
    rw [← integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hI_g_nn)
      hI_g_meas.aestronglyMeasurable]
  have hL : (∫ y, (f y + B) ∂(μ.bind κ)) = (∫ y, f y ∂(μ.bind κ)) + B := by
    rw [integral_add hInt_f_bind (integrable_const B), integral_const]
    simp [Measure.real]
  have hR : (∫ a, (∫ y, (f y + B) ∂κ a) ∂μ) = (∫ a, (∫ y, f y ∂κ a) ∂μ) + B := by
    rw [integral_congr_ae hI_g_ae, integral_add hI_f_int (integrable_const B), integral_const]
    simp [Measure.real]
  linarith

private theorem apNeutralLaw_markov_cyl {lam : ℝ} (hlam : 0 ≤ lam)
    {x : ℕ → ℝ} (hx : x ∈ infiniteSimplex) (h2 : FiniteSecondLoad x) (T : ℝ≥0)
    {m₀ : ℕ} (q : Fin m₀ → ℝ≥0) (hq : ∀ i, q i ≤ T)
    (h₀ : (Fin m₀ → ℕ → ℝ) →ᵇ ℝ) (hh₀ : ∀ z, 0 ≤ h₀ z)
    {B : Set C(ℝ≥0, ℕ → ℝ)} (hB : MeasurableSet B) :
    ∫⁻ w, ENNReal.ofReal (h₀ (fun i => w (q i))) * B.indicator 1 (shiftPath T w)
        ∂apNeutralLaw lam x =
      ∫⁻ w, ENNReal.ofReal (h₀ (fun i => w (q i))) * apNeutralLaw lam (w T) B
        ∂apNeutralLaw lam x := by
  let P := apNeutralLaw lam x
  have hLaw := apNeutralLaw_isAPInfiniteSimplexLaw hlam hx h2
  let _ := hLaw.isProbabilityMeasure
  let H : C(ℝ≥0, ℕ → ℝ) → ℝ := fun w => h₀ (fun i => w (q i))
  have hHc : Continuous H :=
    h₀.continuous.comp (continuous_pi fun i => continuous_eval_const (q i))
  have hHnn : ∀ w, 0 ≤ H w := fun w => hh₀ _
  have hHle : ∀ w, H w ≤ ‖h₀‖ := fun w =>
    (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using h₀.norm_coe_le_norm _)
  let Z : ℝ≥0∞ := ∫⁻ w, ENNReal.ofReal (H w) ∂P
  by_cases hZ0 : Z = 0
  · have hae0 : (fun w => ENNReal.ofReal (H w)) =ᵐ[P] fun _ => 0 :=
      (lintegral_eq_zero_iff (ENNReal.measurable_ofReal.comp hHc.measurable)).mp hZ0
    have hL : (∫⁻ w, ENNReal.ofReal (H w) * B.indicator 1 (shiftPath T w) ∂P) = 0 := by
      have : (fun w => ENNReal.ofReal (H w) * B.indicator 1 (shiftPath T w)) =ᵐ[P] fun _ => 0 :=
        hae0.mono fun w hw => by simp [hw]
      rw [lintegral_congr_ae this, lintegral_zero]
    have hR : (∫⁻ w, ENNReal.ofReal (H w) * apNeutralLaw lam (w T) B ∂P) = 0 := by
      have : (fun w => ENNReal.ofReal (H w) * apNeutralLaw lam (w T) B) =ᵐ[P] fun _ => 0 :=
        hae0.mono fun w hw => by simp [hw]
      rw [lintegral_congr_ae this, lintegral_zero]
    rw [hL, hR]
  · have hZtop : Z ≠ ⊤ := by
      have hle : Z ≤ ENNReal.ofReal ‖h₀‖ := by
        calc Z ≤ ∫⁻ _w, ENNReal.ofReal ‖h₀‖ ∂P :=
              lintegral_mono fun w => ENNReal.ofReal_le_ofReal (hHle w)
          _ = ENNReal.ofReal ‖h₀‖ := by simp
      exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
    have hHm : Measurable fun w : C(ℝ≥0, ℕ → ℝ) => ENNReal.ofReal (H w) :=
      ENNReal.measurable_ofReal.comp hHc.measurable
    let ν : Measure C(ℝ≥0, ℕ → ℝ) := Z⁻¹ • P.withDensity (fun w => ENNReal.ofReal (H w))
    have hνProb : IsProbabilityMeasure ν := by
      refine ⟨?_⟩
      simp only [ν, Measure.smul_apply, smul_eq_mul,
        withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      exact ENNReal.inv_mul_cancel hZ0 hZtop
    have hνac : ν ≪ P :=
      (withDensity_absolutelyContinuous P _).trans (Measure.AbsolutelyContinuous.rfl) |>.smul_left _
    let κ : C(ℝ≥0, ℕ → ℝ) → Measure C(ℝ≥0, ℕ → ℝ) := fun w => apNeutralLaw lam (w T)
    have hκm : Measurable κ :=
      (measurable_apNeutralLaw hlam).comp (continuous_eval_const T).measurable
    let Q₁ : Measure C(ℝ≥0, ℕ → ℝ) := ν.map (shiftPath T)
    let Q₂ : Measure C(ℝ≥0, ℕ → ℝ) := ν.bind κ
    have hQ₁Prob : IsProbabilityMeasure Q₁ :=
      (Measure.isProbabilityMeasure_map_iff
        (continuous_shiftPath T).measurable.aemeasurable).mpr hνProb
    have hQ₂Prob : IsProbabilityMeasure Q₂ := by
      refine ⟨?_⟩
      rw [Measure.bind_apply MeasurableSet.univ hκm.aemeasurable]
      have h1 : (fun w => κ w Set.univ) =ᵐ[ν] fun _ => (1 : ℝ≥0∞) := by
        filter_upwards [hνac hLaw.mem_ae, hνac (hLaw.finiteSecondLoad_ae T)] with w hw h2w
        exact (apNeutralLaw_isAPInfiniteSimplexLaw hlam
          (hw T) h2w).isProbabilityMeasure.measure_univ
      rw [lintegral_congr_ae h1, lintegral_const, measure_univ, mul_one]
    have hQeq : Q₁ = Q₂ := by
      refine eq_of_map_projTailPath_eq fun K => ?_
      have hpm : Measurable (projTailPath K) := (continuous_projTailPath K).measurable
      have hsm : Measurable (shiftPath T) := (continuous_shiftPath T).measurable
      have hQ₁K : Q₁.map (projTailPath K) = ν.map (projTailPath K ∘ shiftPath T) :=
        Measure.map_map hpm hsm
      have hQ₂K : Q₂.map (projTailPath K) = ν.bind (fun w => (κ w).map (projTailPath K)) := by
        have hm : Measurable (fun w => (κ w).map (projTailPath K)) :=
          (Measure.measurable_map (projTailPath K) hpm).comp hκm
        ext s hs
        rw [Measure.map_apply hpm hs, Measure.bind_apply (hpm hs) hκm.aemeasurable,
          Measure.bind_apply hs hm.aemeasurable]
        exact lintegral_congr fun w => (Measure.map_apply hpm hs).symm
      let SK : Set C(ℝ≥0, Fin (K + 2) → ℝ) := {v | ∀ t : ℝ≥0, v t ∈ loadSimplex (K + 1)}
      have hSKc : IsClosed SK := by
        have heq : SK = ⋂ t : ℝ≥0, {v : C(ℝ≥0, Fin (K + 2) → ℝ) | v t ∈ loadSimplex (K + 1)} := by
          ext v; simp [SK]
        rw [heq]
        exact isClosed_iInter fun t =>
          (isClosed_loadSimplex (K + 1)).preimage (continuous_eval_const t)
      refine simplexDiffusion_polynomialDrift_unique (apTruncatedDrift (K + 1) 0 lam) ?_ ?_ ?_
      · refine ⟨(Measure.isProbabilityMeasure_map_iff hpm.aemeasurable).mpr hQ₁Prob, ?_, ?_⟩
        · rw [hQ₁K]
          change ∀ᵐ v ∂ν.map (projTailPath K ∘ shiftPath T), ∀ t : ℝ≥0, v t ∈ loadSimplex (K + 1)
          rw [ae_map_iff (hpm.comp hsm).aemeasurable hSKc.measurableSet]
          filter_upwards [hνac hLaw.mem_ae] with w hw t
          exact projTail_mem_loadSimplex (hw (T + t))
        · intro f s t hst m r hr h
          rw [hQ₁K]
          let A := apTruncatedGenerator (K + 1) 0 lam f
          have hFc : Continuous fun p : C(ℝ≥0, Fin (K + 2) → ℝ) × ℝ =>
              MvPolynomial.eval (p.1 p.2.toNNReal) A :=
            (MvPolynomial.continuous_eval A).comp
              (continuous_eval.comp
                (continuous_fst.prodMk (continuous_real_toNNReal.comp continuous_snd)))
          have hIc : Continuous fun v : C(ℝ≥0, Fin (K + 2) → ℝ) =>
              ∫ u in (s : ℝ)..t, MvPolynomial.eval (v u.toNNReal) A :=
            intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hFc _ _
          have hIntC : Continuous fun v : C(ℝ≥0, Fin (K + 2) → ℝ) =>
              (MvPolynomial.eval (v t) f - MvPolynomial.eval (v s) f -
                ∫ u in (s : ℝ)..t, MvPolynomial.eval (v u.toNNReal) A) *
                h (fun j => v (r j)) :=
            ((((MvPolynomial.continuous_eval f).comp (continuous_eval_const t)).sub
              ((MvPolynomial.continuous_eval f).comp (continuous_eval_const s))).sub hIc).mul
              (h.continuous.comp (continuous_pi fun j => continuous_eval_const (r j)))
          change (∫ v, (MvPolynomial.eval (v t) f - MvPolynomial.eval (v s) f -
              ∫ u in (s : ℝ)..t, MvPolynomial.eval (v u.toNNReal) A) *
              h (fun j => v (r j)) ∂ν.map (projTailPath K ∘ shiftPath T)) = 0
          rw [integral_map (hpm.comp hsm).aemeasurable hIntC.aestronglyMeasurable]
          dsimp only [ν]
          rw [integral_smul_measure, ENNReal.toReal_inv,
            integral_withDensity_eq_integral_toReal_smul hHm
              (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
          have hrComb : ∀ j : Fin (m + m₀),
              Fin.addCases (fun i => T + r i) q j ≤ T + s := by
            intro j
            refine Fin.addCases (fun i => ?_) (fun i => ?_) j
            · simp only [Fin.addCases_left]
              exact add_le_add le_rfl (hr i)
            · simp only [Fin.addCases_right]
              exact (hq i).trans le_self_add
          let hCombFun : (Fin (m + m₀) → ℕ → ℝ) → ℝ := fun z =>
            h (fun i => projTail K (z (Fin.castAdd m₀ i))) *
              h₀ (fun i => z (Fin.natAdd m i))
          have hCombC : Continuous hCombFun :=
            (h.continuous.comp (continuous_pi fun i =>
              (continuous_projTail K).comp (continuous_apply _))).mul
            (h₀.continuous.comp (continuous_pi fun i => continuous_apply _))
          have hCombB : ∀ z, ‖hCombFun z‖ ≤ ‖h‖ * ‖h₀‖ := fun z => by
            dsimp only [hCombFun]
            rw [norm_mul]
            exact mul_le_mul (h.norm_coe_le_norm _) (h₀.norm_coe_le_norm _)
              (norm_nonneg _) (norm_nonneg _)
          let hComb : (Fin (m + m₀) → ℕ → ℝ) →ᵇ ℝ :=
            BoundedContinuousFunction.ofNormedAddCommGroup hCombFun hCombC (‖h‖ * ‖h₀‖) hCombB
          have hcongr : (fun w : C(ℝ≥0, ℕ → ℝ) =>
              (ENNReal.ofReal (H w)).toReal •
                ((MvPolynomial.eval (projTail K (w (T + t))) f -
                  MvPolynomial.eval (projTail K (w (T + s))) f -
                  ∫ u in (s : ℝ)..t, MvPolynomial.eval (projTail K (w (T + u.toNNReal))) A) *
                  h (fun j => projTail K (w (T + r j))))) =ᵐ[P]
              (fun w : C(ℝ≥0, ℕ → ℝ) =>
                (MvPolynomial.eval (projFin K (w (T + t))) (subTailPoly K f) -
                  MvPolynomial.eval (projFin K (w (T + s))) (subTailPoly K f) -
                  ∫ u in ((T + s : ℝ≥0) : ℝ)..((T + t : ℝ≥0) : ℝ),
                    apInfGenerator 0 lam (subTailPoly K f) (w u.toNNReal)) *
                  hComb (fun j => w (Fin.addCases (fun i => T + r i) q j))) := by
            filter_upwards [hLaw.mem_ae] with w hw
            rw [smul_eq_mul, ENNReal.toReal_ofReal (hHnn w),
              eval_subTailPoly f (w (T + t)), eval_subTailPoly f (w (T + s))]
            have hint : (∫ u in (s : ℝ)..t, MvPolynomial.eval (projTail K (w (T + u.toNNReal))) A) =
                ∫ u in ((T + s : ℝ≥0) : ℝ)..((T + t : ℝ≥0) : ℝ),
                  apInfGenerator 0 lam (subTailPoly K f) (w u.toNNReal) := by
              have h1 : (∫ u in (s : ℝ)..t,
                  MvPolynomial.eval (projTail K (w (T + u.toNNReal))) A) =
                  ∫ u in (s : ℝ)..t,
                    apInfGenerator 0 lam (subTailPoly K f) (w ((T : ℝ) + u).toNNReal) := by
                refine intervalIntegral.integral_congr fun u hu => ?_
                have hu0 : 0 ≤ u := s.2.trans (Set.uIcc_of_le (show (s : ℝ) ≤ t from hst) ▸ hu).1
                have heq : ((T : ℝ) + u).toNNReal = T + u.toNNReal := by
                  apply NNReal.eq
                  rw [Real.coe_toNNReal ((T : ℝ) + u) (add_nonneg T.2 hu0), NNReal.coe_add,
                    Real.coe_toNNReal u hu0]
                rw [heq]
                exact (apInfGenerator_zero_subTailPoly lam f (hw _)).symm
              rw [h1, NNReal.coe_add, NNReal.coe_add]
              exact intervalIntegral.integral_comp_add_left
                (fun v : ℝ => apInfGenerator 0 lam (subTailPoly K f) (w v.toNNReal)) (T : ℝ)
            rw [hint]
            have hCombVal : hComb (fun j => w (Fin.addCases (fun i => T + r i) q j)) =
                h (fun j => projTail K (w (T + r j))) * H w := by
              change h (fun i => projTail K (w (Fin.addCases (fun j => T + r j) q
                (Fin.castAdd m₀ i)))) *
                h₀ (fun i => w (Fin.addCases (fun j => T + r j) q (Fin.natAdd m i))) = _
              simp [H]
            rw [hCombVal]
            ring
          change Z.toReal⁻¹ • ∫ w, (ENNReal.ofReal (H w)).toReal •
              ((MvPolynomial.eval (projTail K (w (T + t))) f -
                MvPolynomial.eval (projTail K (w (T + s))) f -
                ∫ u in (s : ℝ)..t, MvPolynomial.eval (projTail K (w (T + u.toNNReal))) A) *
                h (fun j => projTail K (w (T + r j)))) ∂P = 0
          rw [integral_congr_ae hcongr,
            hLaw.martingale K (subTailPoly K f) (T + s) (T + t) (add_le_add le_rfl hst)
              (m + m₀) (Fin.addCases (fun i => T + r i) q) hrComb hComb, smul_zero]
      · refine ⟨(Measure.isProbabilityMeasure_map_iff hpm.aemeasurable).mpr hQ₂Prob, ?_, ?_⟩
        · rw [hQ₂K]
          change ∀ᵐ v ∂ν.bind (fun w => (κ w).map (projTailPath K)), v ∈ SK
          rw [ae_iff]
          have hm : Measurable (fun w => (κ w).map (projTailPath K)) :=
            (Measure.measurable_map (projTailPath K) hpm).comp hκm
          change (ν.bind (fun w => (κ w).map (projTailPath K))) SKᶜ = 0
          rw [Measure.bind_apply hSKc.measurableSet.compl hm.aemeasurable]
          have h0 : (fun w => ((κ w).map (projTailPath K)) SKᶜ) =ᵐ[ν] fun _ => 0 := by
            filter_upwards [hνac hLaw.mem_ae, hνac (hLaw.finiteSecondLoad_ae T)] with w hw h2w
            have hT := apNeutralLaw_map_projTail hlam (hw T) h2w K
            exact ae_iff.mp hT.mem_ae
          rw [lintegral_congr_ae h0, lintegral_zero]
        · intro f s t hst m r hr h
          rw [hQ₂K]
          let A : (Fin (K + 2) → ℝ) → ℝ :=
            fun y => MvPolynomial.eval y (apTruncatedGenerator (K + 1) 0 lam f)
          have hFc : Continuous (fun y : Fin (K + 2) → ℝ => MvPolynomial.eval y f) :=
            MvPolynomial.continuous_eval f
          have hAc : Continuous A := MvPolynomial.continuous_eval _
          let Φ : C(ℝ≥0, Fin (K + 2) → ℝ) →ᵇ ℝ := vecTestBCF hFc hAc s t r h
          have hm : Measurable (fun w => (κ w).map (projTailPath K)) :=
            (Measure.measurable_map (projTailPath K) hpm).comp hκm
          have hQ₂SK : ∀ᵐ v ∂ν.bind (fun w => (κ w).map (projTailPath K)),
              ∀ u : ℝ≥0, v u ∈ loadSimplex (K + 1) := by
            change ∀ᵐ v ∂ν.bind (fun w => (κ w).map (projTailPath K)), v ∈ SK
            rw [ae_iff]
            change (ν.bind (fun w => (κ w).map (projTailPath K))) SKᶜ = 0
            rw [Measure.bind_apply hSKc.measurableSet.compl hm.aemeasurable]
            have h0 : (fun w => ((κ w).map (projTailPath K)) SKᶜ) =ᵐ[ν] fun _ => 0 := by
              filter_upwards [hνac hLaw.mem_ae, hνac (hLaw.finiteSecondLoad_ae T)] with w hw h2w
              exact ae_iff.mp (apNeutralLaw_map_projTail hlam (hw T) h2w K).mem_ae
            rw [lintegral_congr_ae h0, lintegral_zero]
          have hcongrQ : (fun v : C(ℝ≥0, Fin (K + 2) → ℝ) =>
              (MvPolynomial.eval (v t) f - MvPolynomial.eval (v s) f -
                ∫ u in (s : ℝ)..t, A (v u.toNNReal)) * h (fun j => v (r j))) =ᵐ[
                ν.bind (fun w => (κ w).map (projTailPath K))] (fun v => Φ v) := by
            filter_upwards [hQ₂SK] with v hv
            have hcl : ∀ u : ℝ≥0, clampVec (v u) = v u :=
              fun u => clampVec_of_mem (loadSimplex_subset_cube (K + 1) (hv u))
            change _ = vecTest (fun y : Fin (K + 2) → ℝ => MvPolynomial.eval y f) A s t r h v
            simp only [vecTest, hcl]
          change (∫ v, (MvPolynomial.eval (v t) f - MvPolynomial.eval (v s) f -
              ∫ u in (s : ℝ)..t, A (v u.toNNReal)) * h (fun j => v (r j))
              ∂ν.bind (fun w => (κ w).map (projTailPath K))) = 0
          rw [integral_congr_ae hcongrQ]
          have hκp : ∀ᵐ w ∂ν, IsProbabilityMeasure ((κ w).map (projTailPath K)) := by
            filter_upwards [hνac hLaw.mem_ae, hνac (hLaw.finiteSecondLoad_ae T)] with w hw h2w
            exact (apNeutralLaw_map_projTail hlam (hw T) h2w K).isProbabilityMeasure
          have hκle : ∀ w, ((κ w).map (projTailPath K)) Set.univ ≤ 1 := by
            intro w
            rw [Measure.map_apply hpm MeasurableSet.univ, Set.preimage_univ]
            by_cases hgood : w T ∈ infiniteSimplex ∧ FiniteSecondLoad (w T)
            · have :=
                (apNeutralLaw_isAPInfiniteSimplexLaw hlam hgood.1 hgood.2).isProbabilityMeasure
              exact prob_le_one
            · have hz : κ w = 0 := by
                dsimp only [κ, apNeutralLaw]
                refine dite_eq_right ?_
                rintro ⟨_, h1, h2'⟩; exact hgood ⟨h1, h2'⟩
              simp [hz]
          rw [integral_bind_of_bounded_ae ν hm hκp hκle Φ.continuous.measurable
            (fun v => by simpa only [Real.norm_eq_abs] using Φ.norm_coe_le_norm v)]
          have hzero : (fun w => ∫ v, Φ v ∂(κ w).map (projTailPath K)) =ᵐ[ν] fun _ => 0 := by
            filter_upwards [hνac hLaw.mem_ae, hνac (hLaw.finiteSecondLoad_ae T)] with w hw h2w
            have hT := apNeutralLaw_map_projTail hlam (hw T) h2w K
            have hcongrW : (fun v : C(ℝ≥0, Fin (K + 2) → ℝ) => Φ v) =ᵐ[
                (κ w).map (projTailPath K)]
                (fun v => (MvPolynomial.eval (v t) f - MvPolynomial.eval (v s) f -
                  ∫ u in (s : ℝ)..t, A (v u.toNNReal)) * h (fun j => v (r j))) := by
              filter_upwards [hT.mem_ae] with v hv
              have hcl : ∀ u : ℝ≥0, clampVec (v u) = v u :=
                fun u => clampVec_of_mem (loadSimplex_subset_cube (K + 1) (hv u))
              change vecTest (fun y : Fin (K + 2) → ℝ => MvPolynomial.eval y f) A s t r h v = _
              simp only [vecTest, hcl]
            exact (integral_congr_ae hcongrW).trans (hT.martingale f s t hst m r hr h)
          rw [integral_congr_ae hzero, integral_zero]
      · rw [hQ₁K, hQ₂K,
          Measure.map_map (continuous_eval_const (0 : ℝ≥0)).measurable (hpm.comp hsm)]
        have hm : Measurable (fun w => (κ w).map (projTailPath K)) :=
          (Measure.measurable_map (projTailPath K) hpm).comp hκm
        ext s hs
        rw [Measure.map_apply (continuous_eval_const (0 : ℝ≥0)).measurable hs,
          Measure.map_apply ((continuous_eval_const (0 : ℝ≥0)).measurable.comp (hpm.comp hsm)) hs,
          Measure.bind_apply ((continuous_eval_const (0 : ℝ≥0)).measurable hs) hm.aemeasurable]
        have heq : (fun w => ((κ w).map (projTailPath K)) ((fun v => v 0) ⁻¹' s)) =ᵐ[ν]
            ((fun w => projTail K (w T)) ⁻¹' s).indicator (fun _ => (1 : ℝ≥0∞)) := by
          filter_upwards [hνac hLaw.mem_ae, hνac (hLaw.finiteSecondLoad_ae T)] with w hw h2w
          have hT := apNeutralLaw_map_projTail hlam (hw T) h2w K
          let _ := hT.isProbabilityMeasure
          rw [← Measure.map_apply (continuous_eval_const (0 : ℝ≥0)).measurable hs]
          have hdirac : ((κ w).map (projTailPath K)).map (fun v => v 0) =
              Measure.dirac (projTail K (w T)) := by
            calc ((κ w).map (projTailPath K)).map (fun v => v 0)
                = ((κ w).map (projTailPath K)).map (fun _ => projTail K (w T)) :=
                  Measure.map_congr hT.start_ae
              _ = Measure.dirac (projTail K (w T)) := by simp
          rw [hdirac, Measure.dirac_apply' _ hs]
          rfl
        have hSetMeas : MeasurableSet ((fun w : C(ℝ≥0, ℕ → ℝ) => projTail K (w T)) ⁻¹' s) :=
          ((continuous_projTail K).measurable.comp (continuous_eval_const T).measurable) hs
        rw [lintegral_congr_ae heq, lintegral_indicator hSetMeas, setLIntegral_const, one_mul]
        congr 1
        ext w
        simp [projTailPath, shiftPath]
    have hEval : Q₁ B = Q₂ B := congrArg (fun M => M B) hQeq
    rw [Measure.map_apply (continuous_shiftPath T).measurable hB,
      Measure.bind_apply hB hκm.aemeasurable] at hEval
    have hL : ν (shiftPath T ⁻¹' B) =
        Z⁻¹ * ∫⁻ w, ENNReal.ofReal (H w) * B.indicator 1 (shiftPath T w) ∂P := by
      dsimp only [ν]
      rw [Measure.smul_apply, smul_eq_mul,
        withDensity_apply _ ((continuous_shiftPath T).measurable hB),
        ← lintegral_indicator ((continuous_shiftPath T).measurable hB)]
      congr 1
      refine lintegral_congr fun w => ?_
      by_cases hw : shiftPath T w ∈ B <;> simp [hw]
    have hR : (∫⁻ w, κ w B ∂ν) =
        Z⁻¹ * ∫⁻ w, ENNReal.ofReal (H w) * κ w B ∂P := by
      dsimp only [ν]
      have hκBm : Measurable fun w : C(ℝ≥0, ℕ → ℝ) => κ w B :=
        (measurable_apNeutralLaw_apply hlam hB).comp (continuous_eval_const T).measurable
      rw [lintegral_smul_measure, smul_eq_mul,
        lintegral_withDensity_eq_lintegral_mul _ hHm hκBm]
      rfl
    rw [hL, hR] at hEval
    have hcancel := congrArg (fun a => Z * a) hEval
    rw [← mul_assoc, ← mul_assoc, ENNReal.mul_inv_cancel hZ0 hZtop, one_mul, one_mul] at hcancel
    exact hcancel

private theorem apNeutralLaw_markov_set {lam : ℝ} (hlam : 0 ≤ lam)
    {x : ℕ → ℝ} (hx : x ∈ infiniteSimplex) (h2 : FiniteSecondLoad x) (T : ℝ≥0)
    {G : C(ℝ≥0, ℕ → ℝ) → ℝ≥0∞} (hG : Measurable G)
    {B : Set C(ℝ≥0, ℕ → ℝ)} (hB : MeasurableSet B) :
    ∫⁻ w, G (clampInfPath T w) * B.indicator 1 (shiftPath T w) ∂apNeutralLaw lam x =
      ∫⁻ w, G (clampInfPath T w) * apNeutralLaw lam (w T) B ∂apNeutralLaw lam x := by
  let P := apNeutralLaw lam x
  have hLaw := apNeutralLaw_isAPInfiniteSimplexLaw hlam hx h2
  let _ := hLaw.isProbabilityMeasure
  let f₁ : C(ℝ≥0, ℕ → ℝ) → ℝ≥0∞ := fun w => B.indicator 1 (shiftPath T w)
  let f₂ : C(ℝ≥0, ℕ → ℝ) → ℝ≥0∞ := fun w => apNeutralLaw lam (w T) B
  have hf₁m : Measurable f₁ :=
    (measurable_const.indicator hB).comp (continuous_shiftPath T).measurable
  have hf₂m : Measurable f₂ :=
    (measurable_apNeutralLaw_apply hlam hB).comp (continuous_eval_const T).measurable
  have hf₁le : ∀ w, f₁ w ≤ 1 := fun w => by
    dsimp only [f₁]
    by_cases hw : shiftPath T w ∈ B <;> simp [hw]
  have hf₂le : ∀ w, f₂ w ≤ 1 := fun w => by
    dsimp only [f₂]
    by_cases hgood : w T ∈ infiniteSimplex ∧ FiniteSecondLoad (w T)
    · let _ := (apNeutralLaw_isAPInfiniteSimplexLaw hlam hgood.1 hgood.2).isProbabilityMeasure
      exact prob_le_one
    · have hz : apNeutralLaw lam (w T) = 0 := by
        dsimp only [apNeutralLaw]
        refine dite_eq_right ?_
        rintro ⟨_, h1, h2'⟩; exact hgood ⟨h1, h2'⟩
      simp [hz]
  let μ₁ : Measure C(ℝ≥0, ℕ → ℝ) := (P.withDensity f₁).map (clampInfPath T)
  let μ₂ : Measure C(ℝ≥0, ℕ → ℝ) := (P.withDensity f₂).map (clampInfPath T)
  have hcm : Measurable (clampInfPath T) := (continuous_clampInfPath T).measurable
  have hfin₁ : IsFiniteMeasure μ₁ := by
    refine ⟨?_⟩
    rw [Measure.map_apply hcm MeasurableSet.univ, preimage_univ,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    calc ∫⁻ w, f₁ w ∂P ≤ ∫⁻ _w, (1 : ℝ≥0∞) ∂P := lintegral_mono hf₁le
      _ = 1 := by simp
      _ < ⊤ := ENNReal.one_lt_top
  have hfin₂ : IsFiniteMeasure μ₂ := by
    refine ⟨?_⟩
    rw [Measure.map_apply hcm MeasurableSet.univ, preimage_univ,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    calc ∫⁻ w, f₂ w ∂P ≤ ∫⁻ _w, (1 : ℝ≥0∞) ∂P := lintegral_mono hf₂le
      _ = 1 := by simp
      _ < ⊤ := ENNReal.one_lt_top
  have hμeq : μ₁ = μ₂ := by
    refine eq_of_map_projTailPath_eq fun K => ?_
    have hpm : Measurable (projTailPath K) := (continuous_projTailPath K).measurable
    have hcubeClosed : IsClosed
        {v : C(ℝ≥0, Fin (K + 2) → ℝ) | ∀ t : ℝ≥0, v t ∈ cube (Fin (K + 2))} := by
      have heq : {v : C(ℝ≥0, Fin (K + 2) → ℝ) | ∀ t : ℝ≥0, v t ∈ cube (Fin (K + 2))} =
          ⋂ t : ℝ≥0, {v | v t ∈ cube (Fin (K + 2))} := by ext v; simp
      rw [heq]
      exact isClosed_iInter fun t =>
        (isCompact_cube.isClosed).preimage (continuous_eval_const t)
    have hcube (μ : Measure C(ℝ≥0, ℕ → ℝ)) (hac : μ ≪ P) :
        ∀ᵐ v ∂(μ.map (clampInfPath T)).map (projTailPath K),
          ∀ t : ℝ≥0, v t ∈ cube (Fin (K + 2)) := by
      rw [Measure.map_map hpm hcm, ae_map_iff (hpm.comp hcm).aemeasurable hcubeClosed.measurableSet]
      filter_upwards [hac hLaw.mem_ae] with w hw t
      exact loadSimplex_subset_cube (K + 1) (projTail_mem_loadSimplex (hw (min t T)))
    refine eq_of_vectorPathMonomial_eq
      (hcube _ (withDensity_absolutelyContinuous P f₁))
      (hcube _ (withDensity_absolutelyContinuous P f₂)) ?_
    intro I e
    let m₀ := I.card
    let q : Fin m₀ → ℝ≥0 := fun j => min (I.equivFin.symm j : ℝ≥0) T
    have hq : ∀ j, q j ≤ T := fun j => min_le_right _ _
    let h₀Fun : (Fin m₀ → ℕ → ℝ) → ℝ := fun z =>
      ∏ j : Fin m₀, ∏ i : Fin (K + 2),
        clampUnit (projTail K (z j) i) ^ e (I.equivFin.symm j) i
    have h₀C : Continuous h₀Fun :=
      continuous_finsetProd _ fun j _ => continuous_finsetProd _ fun i _ =>
        (continuous_clampUnit.comp
          ((continuous_apply i).comp ((continuous_projTail K).comp (continuous_apply j)))).pow _
    have h₀nn : ∀ z, 0 ≤ h₀Fun z := fun z =>
      Finset.prod_nonneg fun j _ => Finset.prod_nonneg fun i _ =>
        pow_nonneg (clampUnit_mem _).1 _
    have h₀le1 : ∀ z, h₀Fun z ≤ 1 := fun z =>
      Finset.prod_le_one₀
        (fun j _ => Finset.prod_nonneg fun i _ => pow_nonneg (clampUnit_mem _).1 _)
        (fun j _ => Finset.prod_le_one₀
          (fun i _ => pow_nonneg (clampUnit_mem _).1 _)
          (fun i _ => pow_le_one₀ (clampUnit_mem _).1 (clampUnit_mem _).2))
    let h₀ : (Fin m₀ → ℕ → ℝ) →ᵇ ℝ :=
      BoundedContinuousFunction.ofNormedAddCommGroup h₀Fun h₀C 1 fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (h₀nn z)]; exact h₀le1 z
    let mon : C(ℝ≥0, Fin (K + 2) → ℝ) → ℝ :=
      fun v => ∏ t ∈ I, ∏ i : Fin (K + 2), clampUnit (v t i) ^ e t i
    have hmonC : Continuous mon :=
      continuous_finsetProd _ fun t _ => continuous_finsetProd _ fun i _ =>
        (continuous_clampUnit.comp ((continuous_apply i).comp (continuous_eval_const t))).pow _
    have hmonEq (w : C(ℝ≥0, ℕ → ℝ)) :
        mon (projTailPath K (clampInfPath T w)) = h₀ (fun j => w (q j)) := by
      dsimp only [mon, projTailPath, clampInfPath, ContinuousMap.coe_mk]
      rw [← Finset.prod_coe_sort I]
      symm
      exact Equiv.prod_comp I.equivFin.symm
        (fun t : I => ∏ i : Fin (K + 2), clampUnit (projTail K (w (min (t : ℝ≥0) T)) i) ^ e t i)
    have hrew (f : C(ℝ≥0, ℕ → ℝ) → ℝ≥0∞) (hfm : Measurable f) :
        (∫ v, mon v ∂((P.withDensity f).map (clampInfPath T)).map (projTailPath K)) =
          (∫⁻ w, ENNReal.ofReal (h₀ (fun j => w (q j))) * f w ∂P).toReal := by
      rw [Measure.map_map hpm hcm,
        integral_map (hpm.comp hcm).aemeasurable hmonC.aestronglyMeasurable]
      have hmonEq' : (fun w : C(ℝ≥0, ℕ → ℝ) => mon ((projTailPath K ∘ clampInfPath T) w)) =
          fun w => h₀ (fun j => w (q j)) := funext hmonEq
      rw [hmonEq']
      have hqCont : Continuous (fun w : C(ℝ≥0, ℕ → ℝ) => h₀ (fun j => w (q j))) :=
        h₀.continuous.comp (continuous_pi fun j => continuous_eval_const (q j))
      have hqMeas : Measurable (fun w : C(ℝ≥0, ℕ → ℝ) => ENNReal.ofReal (h₀ (fun j => w (q j)))) :=
        ENNReal.measurable_ofReal.comp hqCont.measurable
      have hqnn : ∀ w : C(ℝ≥0, ℕ → ℝ), 0 ≤ h₀ (fun j => w (q j)) := fun w => h₀nn _
      rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hqnn)
        hqCont.aestronglyMeasurable,
        lintegral_withDensity_eq_lintegral_mul _ hfm hqMeas]
      congr 1
      exact lintegral_congr fun w => mul_comm _ _
    change (∫ v, mon v ∂μ₁.map (projTailPath K)) = ∫ v, mon v ∂μ₂.map (projTailPath K)
    rw [hrew f₁ hf₁m, hrew f₂ hf₂m, apNeutralLaw_markov_cyl hlam hx h2 T q hq h₀ h₀nn hB]
  have hLint := congrArg (fun M => ∫⁻ u, G u ∂M) hμeq
  dsimp only [μ₁, μ₂] at hLint
  have hGcm : Measurable (fun w : C(ℝ≥0, ℕ → ℝ) => G (clampInfPath T w)) := hG.comp hcm
  rw [lintegral_map hG hcm, lintegral_map hG hcm,
    lintegral_withDensity_eq_lintegral_mul _ hf₁m hGcm,
    lintegral_withDensity_eq_lintegral_mul _ hf₂m hGcm] at hLint
  simp only [Pi.mul_apply, f₁, f₂] at hLint
  simpa only [mul_comm (G _)] using hLint

theorem apNeutralLaw_markov {lam : ℝ} (hlam : 0 ≤ lam) {x : ℕ → ℝ} (hx : x ∈ infiniteSimplex)
    (h2 : FiniteSecondLoad x) (T : ℝ≥0) {G : C(ℝ≥0, ℕ → ℝ) → ℝ≥0∞} (hG : Measurable G)
    {F : C(ℝ≥0, ℕ → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ w, G (clampInfPath T w) * F (shiftPath T w) ∂apNeutralLaw lam x =
      ∫⁻ w, G (clampInfPath T w) * (∫⁻ w', F w' ∂apNeutralLaw lam (w T))
        ∂apNeutralLaw lam x := by
  let P := apNeutralLaw lam x
  have hSimple : ∀ s : SimpleFunc C(ℝ≥0, ℕ → ℝ) ℝ≥0∞,
      ∫⁻ w, G (clampInfPath T w) * s (shiftPath T w) ∂P =
        ∫⁻ w, G (clampInfPath T w) * (∫⁻ w', s w' ∂apNeutralLaw lam (w T)) ∂P := by
    intro s
    have hs_eq (w' : C(ℝ≥0, ℕ → ℝ)) :
        s w' = ∑ c ∈ s.range, c * (s ⁻¹' {c}).indicator 1 w' := by
      rw [Finset.sum_eq_single (s w')]
      · simp
      · intro c _ hne
        have hnot : w' ∉ s ⁻¹' {c} := fun h => hne h.symm
        simp [hnot]
      · intro hnot
        exact absurd (s.mem_range_self w') hnot
    have hL : (∫⁻ w, G (clampInfPath T w) * s (shiftPath T w) ∂P) =
        ∑ c ∈ s.range, c * ∫⁻ w, G (clampInfPath T w) *
          (s ⁻¹' {c}).indicator 1 (shiftPath T w) ∂P := by
      have hfun : (fun w => G (clampInfPath T w) * s (shiftPath T w)) =
          fun w => ∑ c ∈ s.range, c * (G (clampInfPath T w) *
            (s ⁻¹' {c}).indicator 1 (shiftPath T w)) := by
        funext w
        rw [hs_eq (shiftPath T w), Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => by ring
      rw [hfun, lintegral_finsetSum]
      · refine Finset.sum_congr rfl fun c _ => ?_
        have hBc : MeasurableSet (s ⁻¹' {c}) := s.measurableSet_preimage {c}
        exact lintegral_const_mul c ((hG.comp (continuous_clampInfPath T).measurable).mul
          ((measurable_one.indicator hBc).comp (continuous_shiftPath T).measurable))
      · intro c _
        have hBc : MeasurableSet (s ⁻¹' {c}) := s.measurableSet_preimage {c}
        exact measurable_const.mul ((hG.comp (continuous_clampInfPath T).measurable).mul
          ((measurable_one.indicator hBc).comp (continuous_shiftPath T).measurable))
    have hR : (∫⁻ w, G (clampInfPath T w) * (∫⁻ w', s w' ∂apNeutralLaw lam (w T)) ∂P) =
        ∑ c ∈ s.range, c * ∫⁻ w, G (clampInfPath T w) *
          apNeutralLaw lam (w T) (s ⁻¹' {c}) ∂P := by
      have hfun : (fun w => G (clampInfPath T w) * (∫⁻ w', s w' ∂apNeutralLaw lam (w T))) =
          fun w => ∑ c ∈ s.range, c * (G (clampInfPath T w) *
            apNeutralLaw lam (w T) (s ⁻¹' {c})) := by
        funext w
        have hin : (∫⁻ w', s w' ∂apNeutralLaw lam (w T)) =
            ∑ c ∈ s.range, c * apNeutralLaw lam (w T) (s ⁻¹' {c}) := by
          have h1 : (fun w' => s w') = fun w' => ∑ c ∈ s.range, c * (s ⁻¹' {c}).indicator 1 w' :=
            funext hs_eq
          rw [h1, lintegral_finsetSum]
          · refine Finset.sum_congr rfl fun c _ => ?_
            have hBc : MeasurableSet (s ⁻¹' {c}) := s.measurableSet_preimage {c}
            rw [lintegral_const_mul c (measurable_one.indicator hBc),
              lintegral_indicator_one hBc]
          · intro c _
            exact measurable_const.mul (measurable_one.indicator (s.measurableSet_preimage {c}))
        rw [hin, Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => by ring
      rw [hfun, lintegral_finsetSum]
      · refine Finset.sum_congr rfl fun c _ => ?_
        have hBc : MeasurableSet (s ⁻¹' {c}) := s.measurableSet_preimage {c}
        exact lintegral_const_mul c ((hG.comp (continuous_clampInfPath T).measurable).mul
          ((measurable_apNeutralLaw_apply hlam hBc).comp (continuous_eval_const T).measurable))
      · intro c _
        have hBc : MeasurableSet (s ⁻¹' {c}) := s.measurableSet_preimage {c}
        exact measurable_const.mul ((hG.comp (continuous_clampInfPath T).measurable).mul
          ((measurable_apNeutralLaw_apply hlam hBc).comp (continuous_eval_const T).measurable))
    rw [hL, hR]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [apNeutralLaw_markov_set hlam hx h2 T hG (s.measurableSet_preimage {c})]
  have hEq1 : (∫⁻ w, G (clampInfPath T w) * F (shiftPath T w) ∂P) =
      ⨆ n, ∫⁻ w, G (clampInfPath T w) * SimpleFunc.eapprox F n (shiftPath T w) ∂P := by
    rw [← lintegral_iSup]
    · refine lintegral_congr fun w => ?_
      rw [← ENNReal.mul_iSup, SimpleFunc.iSup_eapprox_apply hF]
    · intro n
      exact (hG.comp (continuous_clampInfPath T).measurable).mul
        ((SimpleFunc.eapprox F n).measurable.comp (continuous_shiftPath T).measurable)
    · intro i j hij w
      exact mul_le_mul_right (SimpleFunc.monotone_eapprox F hij _) _
  have hEq2 : (∫⁻ w, G (clampInfPath T w) * (∫⁻ w', F w' ∂apNeutralLaw lam (w T)) ∂P) =
      ⨆ n, ∫⁻ w, G (clampInfPath T w) *
        (∫⁻ w', SimpleFunc.eapprox F n w' ∂apNeutralLaw lam (w T)) ∂P := by
    rw [← lintegral_iSup]
    · refine lintegral_congr fun w => ?_
      rw [← ENNReal.mul_iSup, ← lintegral_iSup (fun n => (SimpleFunc.eapprox F n).measurable)
        (fun i j hij w' => SimpleFunc.monotone_eapprox F hij w')]
      congr 1
      refine lintegral_congr fun w' => ?_
      exact (SimpleFunc.iSup_eapprox_apply hF w').symm
    · intro n
      exact (hG.comp (continuous_clampInfPath T).measurable).mul
        ((measurable_apNeutralLaw_lintegral hlam (SimpleFunc.eapprox F n).measurable).comp
          (continuous_eval_const T).measurable)
    · intro i j hij w
      exact mul_le_mul_right
        (lintegral_mono fun w' => SimpleFunc.monotone_eapprox F hij w') _
  rw [hEq1, hEq2]
  exact iSup_congr fun n => hSimple (SimpleFunc.eapprox F n)

end MarkovProperty

section AbsorptionAndUniformClicking

theorem apNeutralLaw_zeroCoord_lower_absorbing_ae {lam : ℝ} (hlam : 0 ≤ lam)
    {x : ℕ → ℝ} (hx : x ∈ infiniteSimplex) (h2 : FiniteSecondLoad x) :
    ∀ᵐ w ∂apNeutralLaw lam x, ∀ s t : ℝ≥0, s ≤ t → w s 0 = 0 → w t 0 = 0 := by
  have hT := apNeutralLaw_map_projTail hlam hx h2 0
  have habs := hT.zeroCoord_lower_absorbing_ae le_rfl le_rfl hlam
  have hp := ae_of_ae_map (continuous_projTailPath 0).measurable.aemeasurable habs
  filter_upwards [hp] with w hw s t hst hs
  have h0 : ∀ u : ℝ≥0, projTailPath 0 w u 0 = w u 0 := fun u => by simp [projTailPath, projTail]
  rw [← h0 t]
  exact hw s t hst (by rwa [h0 s])

theorem apNeutralLaw_uniform_click {lam : ℝ} (hlam : 0 < lam) :
    ∃ T₂ : ℝ≥0, 0 < T₂ ∧ ∀ x ∈ infiniteSimplex, FiniteSecondLoad x →
      ENNReal.ofReal (3 / 4 : ℝ) ≤ apNeutralLaw lam x {w | apInfClickTime w ≤ (T₂ : ℝ≥0∞)} := by
  let η : ℝ := lam / 4
  have hη0 : 0 < η := by dsimp [η]; positivity
  let c : ℝ := Real.exp (-(0 * ((1 : ℕ) : ℝ))) * min (1 / 2 : ℝ) lam / 2
  have hc0 : 0 < c := by
    dsimp [c]
    have : 0 < min (1 / 2 : ℝ) lam := lt_min (by norm_num) hlam
    positivity
  let M : ℝ := 1 + 2 * η / c
  have hM1 : 1 ≤ M := by
    dsimp [M]
    have : 0 ≤ 2 * η / c := by positivity
    linarith
  have hMpos : 0 < M := by linarith
  let tReal : ℝ := Real.log (4 * M) / η + 1
  have htReal_pos : 0 < tReal := by
    have h4M : 1 < 4 * M := by linarith
    have hlog : 0 < Real.log (4 * M) := Real.log_pos h4M
    dsimp [tReal]
    positivity
  let T₂ : ℝ≥0 := tReal.toNNReal
  have hT₂_pos : 0 < T₂ := Real.toNNReal_pos.mpr htReal_pos
  have hT₂_coe : (T₂ : ℝ) = tReal := Real.coe_toNNReal tReal htReal_pos.le
  have hexp_ge : 4 * M ≤ Real.exp (η * (T₂ : ℝ)) := by
    have hle : Real.log (4 * M) ≤ η * (T₂ : ℝ) := by
      rw [hT₂_coe]
      dsimp only [tReal]
      have : η * (Real.log (4 * M) / η + 1) = Real.log (4 * M) + η := by
        field_simp [hη0.ne']
      linarith
    calc 4 * M = Real.exp (Real.log (4 * M)) := (Real.exp_log (by linarith)).symm
      _ ≤ Real.exp (η * (T₂ : ℝ)) := Real.exp_le_exp.mpr hle
  refine ⟨T₂, hT₂_pos, fun x hx h2 => ?_⟩
  let P := apNeutralLaw lam x
  let _ := (apNeutralLaw_isAPInfiniteSimplexLaw hlam.le hx h2).isProbabilityMeasure
  have hT0 := apNeutralLaw_map_projTail hlam.le hx h2 0
  have hηle : η ≤ lam / 4 * Real.exp (-(0 * ((1 : ℕ) : ℝ))) := by simp [η]
  obtain ⟨hfin0, _, hmom0⟩ := hT0.click_exp_moment_finite le_rfl le_rfl hlam hη0 hηle
  let embed0 : C(ℝ≥0, Fin 2 → ℝ) → C(ℝ≥0, ℕ → ℝ) := fun v =>
    ⟨fun t k => if k = 0 then v t 0 else 0,
      continuous_pi fun k => by
        split_ifs
        · exact (continuous_apply 0).comp v.continuous
        · exact continuous_const⟩
  have hembed0c : Continuous embed0 := by
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    refine continuous_pi fun k => ?_
    dsimp only [embed0, Function.uncurry, ContinuousMap.coe_mk]
    split_ifs
    · exact (continuous_apply 0).comp continuous_eval
    · exact continuous_const
  have hclickEq (v : C(ℝ≥0, Fin 2 → ℝ)) : apTruncatedClickTime v = apInfClickTime (embed0 v) := rfl
  have htruncMeas : Measurable (apTruncatedClickTime (K := 1)) := by
    have : (apTruncatedClickTime (K := 1)) = apInfClickTime ∘ embed0 := funext hclickEq
    rw [this]
    exact measurable_apInfClickTime.comp hembed0c.measurable
  have hclickComp (w : C(ℝ≥0, ℕ → ℝ)) :
      apTruncatedClickTime (projTailPath 0 w) = apInfClickTime w := rfl
  have hfinInf : ∀ᵐ w ∂P, apInfClickTime w < ⊤ := by
    have hp := ae_of_ae_map (continuous_projTailPath 0).measurable.aemeasurable hfin0
    filter_upwards [hp] with w hw
    rwa [hclickComp] at hw
  have hmomInf :
      (∫⁻ w, ENNReal.ofReal (Real.exp (η * (apInfClickTime w).toReal)) ∂P) ≤ ENNReal.ofReal M := by
    have hmap := lintegral_map (μ := P) (g := projTailPath 0)
      (f := fun v : C(ℝ≥0, Fin 2 → ℝ) =>
        ENNReal.ofReal (Real.exp (η * (apTruncatedClickTime v).toReal)))
      (ENNReal.measurable_ofReal.comp
        (Real.continuous_exp.measurable.comp (measurable_const.mul htruncMeas.ennreal_toReal)))
      (continuous_projTailPath 0).measurable
    simp_rw [hclickComp] at hmap
    rw [← hmap]
    exact hmom0
  let E : Set C(ℝ≥0, ℕ → ℝ) := {w | (T₂ : ℝ≥0∞) < apInfClickTime w}
  have hEm : MeasurableSet E := measurable_apInfClickTime measurableSet_Ioi
  have hmarkov : ENNReal.ofReal (4 * M) * P E ≤ ENNReal.ofReal M := by
    have hle1 : ENNReal.ofReal (Real.exp (η * (T₂ : ℝ))) * P E ≤
        ∫⁻ w in E, ENNReal.ofReal (Real.exp (η * (apInfClickTime w).toReal)) ∂P := by
      rw [← setLIntegral_const]
      refine setLIntegral_mono_ae' hEm ?_
      filter_upwards [hfinInf] with w hfw hwE
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hη0.le))
      have h1 : ((T₂ : ℝ≥0∞).toReal) ≤ (apInfClickTime w).toReal :=
        ENNReal.toReal_mono hfw.ne hwE.le
      simpa using h1
    calc ENNReal.ofReal (4 * M) * P E
        ≤ ENNReal.ofReal (Real.exp (η * (T₂ : ℝ))) * P E :=
          mul_le_mul_left (ENNReal.ofReal_le_ofReal hexp_ge) _
      _ ≤ ∫⁻ w in E, ENNReal.ofReal (Real.exp (η * (apInfClickTime w).toReal)) ∂P := hle1
      _ ≤ ∫⁻ w, ENNReal.ofReal (Real.exp (η * (apInfClickTime w).toReal)) ∂P :=
          setLIntegral_le_lintegral E _
      _ ≤ ENNReal.ofReal M := hmomInf
  have hPE : P E ≤ ENNReal.ofReal (1 / 4 : ℝ) := by
    have h4 : ENNReal.ofReal (4 * M) = ENNReal.ofReal 4 * ENNReal.ofReal M :=
      ENNReal.ofReal_mul (by norm_num)
    have hMne0 : ENNReal.ofReal M ≠ 0 := (ENNReal.ofReal_pos.mpr hMpos).ne'
    have hMneT : ENNReal.ofReal M ≠ ⊤ := ENNReal.ofReal_ne_top
    have h4PE : ENNReal.ofReal 4 * P E ≤ 1 := by
      have h1 : ENNReal.ofReal M * (ENNReal.ofReal 4 * P E) ≤ ENNReal.ofReal M * 1 := by
        rw [mul_one, ← mul_assoc, mul_comm (ENNReal.ofReal M), ← h4]
        exact hmarkov
      exact (ENNReal.mul_le_mul_iff_right hMne0 hMneT).mp h1
    have h4ne0 : ENNReal.ofReal (4 : ℝ) ≠ 0 := by norm_num
    have h4neT : ENNReal.ofReal (4 : ℝ) ≠ ⊤ := ENNReal.ofReal_ne_top
    calc P E = (ENNReal.ofReal 4)⁻¹ * (ENNReal.ofReal 4 * P E) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel h4ne0 h4neT, one_mul]
      _ ≤ (ENNReal.ofReal 4)⁻¹ * 1 := mul_le_mul_right h4PE _
      _ = ENNReal.ofReal (1 / 4 : ℝ) := by
          rw [mul_one, ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 4), one_div]
  have hcompl : {w : C(ℝ≥0, ℕ → ℝ) | apInfClickTime w ≤ (T₂ : ℝ≥0∞)} = Eᶜ := by
    ext w; simp [E]
  rw [hcompl, prob_compl_eq_one_sub hEm]
  calc ENNReal.ofReal (3 / 4 : ℝ)
      = 1 - ENNReal.ofReal (1 / 4 : ℝ) := by
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (by norm_num)]
        norm_num
    _ ≤ 1 - P E := tsub_le_tsub_left hPE 1

end AbsorptionAndUniformClicking

open Function

section DefinitionsAndBasicBounds

/-- Source: audiffren_pardoux2013, eq. (1.1). -/
noncomputable def meanLoadFin (K : ℕ) (x : Fin (K + 1) → ℝ) : ℝ :=
  ∑ k : Fin (K + 1), (k.val : ℝ) * x k

/-- Source: audiffren_pardoux2013, eq. (1.1). -/
noncomputable def secondLoadFin (K : ℕ) (x : Fin (K + 1) → ℝ) : ℝ :=
  ∑ k : Fin (K + 1), (k.val : ℝ) ^ 2 * x k

/-- Source: audiffren_pardoux2013, eq. (1.1). -/
noncomputable def loadVarianceFin (K : ℕ) (x : Fin (K + 1) → ℝ) : ℝ :=
  secondLoadFin K x - (meanLoadFin K x) ^ 2

/-- Source: audiffren_pardoux2013, eq. (1.1). -/
def clampTruncPath (K : ℕ) (T : ℝ≥0) (w : C(ℝ≥0, Fin (K + 1) → ℝ)) :
    C(ℝ≥0, Fin (K + 1) → ℝ) :=
  ⟨fun t => w (min t T), w.continuous.comp (continuous_id.min continuous_const)⟩

/-- Source: audiffren_pardoux2013, eq. (1.1), Thm 1. -/
noncomputable def apTruncatedDG (K : ℕ) (α lam : ℝ) (T : ℝ≥0)
    (w : C(ℝ≥0, Fin (K + 1) → ℝ)) : ℝ :=
  Real.exp (-(α / 2) * (meanLoadFin K (w T) - meanLoadFin K (w 0)) +
    (α * lam / 2) * (∫ u in (0 : ℝ)..(T : ℝ), (1 - w u.toNNReal (Fin.last K))) -
    (α ^ 2 / 4) * (∫ u in (0 : ℝ)..(T : ℝ), loadVarianceFin K (w u.toNNReal)))

theorem clampTruncPath_apply (K : ℕ) (T : ℝ≥0) (w : C(ℝ≥0, Fin (K + 1) → ℝ)) (t : ℝ≥0) :
    clampTruncPath K T w t = w (min t T) := rfl

theorem continuous_clampTruncPath (K : ℕ) (T : ℝ≥0) : Continuous (clampTruncPath K T) :=
  ContinuousMap.continuous_precomp
    ⟨fun t : ℝ≥0 => min t T, continuous_id.min continuous_const⟩

theorem clampTruncPath_of_le (K : ℕ) {s t : ℝ≥0} (hst : s ≤ t)
    (w : C(ℝ≥0, Fin (K + 1) → ℝ)) :
    clampTruncPath K s (clampTruncPath K t w) = clampTruncPath K s w := by
  ext u k
  exact congrFun (congrArg w (min_eq_left ((min_le_right u s).trans hst))) k

theorem continuous_meanLoadFin (K : ℕ) : Continuous (meanLoadFin K) :=
  continuous_finsetSum _ fun k _ => continuous_const.mul (continuous_apply k)

theorem continuous_secondLoadFin (K : ℕ) : Continuous (secondLoadFin K) :=
  continuous_finsetSum _ fun k _ => continuous_const.mul (continuous_apply k)

theorem continuous_loadVarianceFin (K : ℕ) : Continuous (loadVarianceFin K) :=
  (continuous_secondLoadFin K).sub ((continuous_meanLoadFin K).pow 2)

theorem meanLoadFin_nonneg {K : ℕ} {x : Fin (K + 1) → ℝ} (hx : x ∈ loadSimplex K) :
    0 ≤ meanLoadFin K x :=
  sum_nonneg fun k _ => mul_nonneg (Nat.cast_nonneg _) (hx.1 k)

theorem meanLoadFin_le {K : ℕ} {x : Fin (K + 1) → ℝ} (hx : x ∈ loadSimplex K) :
    meanLoadFin K x ≤ (K : ℝ) := by
  calc meanLoadFin K x
      ≤ ∑ k : Fin (K + 1), (K : ℝ) * x k := by
        refine sum_le_sum fun k _ => mul_le_mul_of_nonneg_right ?_ (hx.1 k)
        exact_mod_cast (show k.val ≤ K by omega)
    _ = (K : ℝ) := by rw [← mul_sum, hx.2, mul_one]

theorem loadVarianceFin_eq_sum_sq {K : ℕ} {x : Fin (K + 1) → ℝ} (hx : ∑ k, x k = 1) :
    loadVarianceFin K x = ∑ k : Fin (K + 1), ((k.val : ℝ) - meanLoadFin K x) ^ 2 * x k := by
  have hterm : ∀ k : Fin (K + 1),
      ((k.val : ℝ) - meanLoadFin K x) ^ 2 * x k =
        (k.val : ℝ) ^ 2 * x k - 2 * meanLoadFin K x * ((k.val : ℝ) * x k) +
          (meanLoadFin K x) ^ 2 * x k := fun k => by ring
  simp_rw [hterm, sum_add_distrib, sum_sub_distrib, ← mul_sum, hx, mul_one]
  unfold loadVarianceFin secondLoadFin meanLoadFin
  ring

theorem loadVarianceFin_nonneg {K : ℕ} {x : Fin (K + 1) → ℝ} (hx : x ∈ loadSimplex K) :
    0 ≤ loadVarianceFin K x := by
  rw [loadVarianceFin_eq_sum_sq hx.2]
  exact sum_nonneg fun k _ => mul_nonneg (sq_nonneg _) (hx.1 k)

end DefinitionsAndBasicBounds

section CompPolyMulMartingale

private theorem eval_aeval_poly {K : ℕ} (q : MvPolynomial (Fin (K + 1)) ℝ) (p : ℝ[X])
    (x : Fin (K + 1) → ℝ) :
    MvPolynomial.eval x (Polynomial.aeval q p) = p.eval (MvPolynomial.eval x q) := by
  induction p using Polynomial.induction_on' with
  | add p1 p2 ih1 ih2 => simp [ih1, ih2]
  | monomial n a => simp [Polynomial.aeval_monomial]

private theorem pderiv_aeval_poly {K : ℕ} (q : MvPolynomial (Fin (K + 1)) ℝ) (p : ℝ[X])
    (g : Fin (K + 1)) :
    MvPolynomial.pderiv g (Polynomial.aeval q p) =
      Polynomial.aeval q p.derivative * MvPolynomial.pderiv g q := by
  induction p using Polynomial.induction_on' with
  | add p1 p2 ih1 ih2 =>
    rw [map_add, map_add, Polynomial.derivative_add, map_add, ih1, ih2]
    ring
  | monomial n a =>
    simp only [Polynomial.aeval_monomial, Polynomial.derivative_monomial, algebraMap_eq]
    rw [pderiv_C_mul, Derivation.leibniz_pow]
    cases n with
    | zero => simp
    | succ m =>
      simp only [Nat.add_one_sub_one, smul_eq_mul, nsmul_eq_mul, Nat.cast_add, Nat.cast_one,
        map_mul, map_add, map_natCast, map_one]
      ring

private theorem eval_apTruncatedGenerator_aeval_mul {K : ℕ} (α lam : ℝ)
    (q f : MvPolynomial (Fin (K + 1)) ℝ) (p : ℝ[X]) (x : Fin (K + 1) → ℝ) :
    MvPolynomial.eval x (apTruncatedGenerator K α lam (Polynomial.aeval q p * f)) =
      p.eval (MvPolynomial.eval x q) * MvPolynomial.eval x (apTruncatedGenerator K α lam f) +
      p.derivative.eval (MvPolynomial.eval x q) *
        (MvPolynomial.eval x f * MvPolynomial.eval x (apTruncatedGenerator K α lam q) +
          2 * ∑ g : Fin (K + 1), ∑ j : Fin (K + 1),
            x g * ((if g = j then (1 : ℝ) else 0) - x j) *
              MvPolynomial.eval x (MvPolynomial.pderiv g q) *
              MvPolynomial.eval x (MvPolynomial.pderiv j f)) +
      p.derivative.derivative.eval (MvPolynomial.eval x q) *
        (MvPolynomial.eval x f *
          ∑ g : Fin (K + 1), ∑ j : Fin (K + 1),
            x g * ((if g = j then (1 : ℝ) else 0) - x j) *
              MvPolynomial.eval x (MvPolynomial.pderiv g q) *
              MvPolynomial.eval x (MvPolynomial.pderiv j q)) := by
  let P0 := Polynomial.aeval q p
  let P1 := Polynomial.aeval q p.derivative
  let P2 := Polynomial.aeval q p.derivative.derivative
  have h1 (j : Fin (K + 1)) :
      MvPolynomial.pderiv j (P0 * f) =
        P0 * MvPolynomial.pderiv j f + P1 * MvPolynomial.pderiv j q * f := by
    rw [Derivation.leibniz, pderiv_aeval_poly]
    simp only [smul_eq_mul, P0, P1]
    ring
  have h2 (g j : Fin (K + 1)) :
      MvPolynomial.pderiv g (MvPolynomial.pderiv j (P0 * f)) =
        P0 * MvPolynomial.pderiv g (MvPolynomial.pderiv j f) +
        P1 * (f * MvPolynomial.pderiv g (MvPolynomial.pderiv j q) +
          MvPolynomial.pderiv g q * MvPolynomial.pderiv j f +
          MvPolynomial.pderiv g f * MvPolynomial.pderiv j q) +
        P2 * (f * MvPolynomial.pderiv g q * MvPolynomial.pderiv j q) := by
    rw [h1 j, map_add, Derivation.leibniz, pderiv_aeval_poly, Derivation.leibniz,
      Derivation.leibniz, pderiv_aeval_poly]
    simp only [smul_eq_mul, P0, P1, P2]
    ring
  have hsymm :
      (∑ g : Fin (K + 1), ∑ j : Fin (K + 1),
        x g * ((if g = j then (1 : ℝ) else 0) - x j) *
          (MvPolynomial.eval x (MvPolynomial.pderiv g f) *
            MvPolynomial.eval x (MvPolynomial.pderiv j q))) =
      ∑ g : Fin (K + 1), ∑ j : Fin (K + 1),
        x g * ((if g = j then (1 : ℝ) else 0) - x j) *
          (MvPolynomial.eval x (MvPolynomial.pderiv g q) *
            MvPolynomial.eval x (MvPolynomial.pderiv j f)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases hgj : g = j
    · subst hgj; simp only [ite_true]; ring
    · have hjg : j ≠ g := Ne.symm hgj
      simp only [hgj, hjg, ite_false]; ring
  let a (g j : Fin (K + 1)) : ℝ := x g * ((if g = j then (1 : ℝ) else 0) - x j)
  let b (g : Fin (K + 1)) : ℝ := MvPolynomial.eval x (apTruncatedDrift K α lam g)
  let e0 : ℝ := p.eval (MvPolynomial.eval x q)
  let e1 : ℝ := p.derivative.eval (MvPolynomial.eval x q)
  let e2 : ℝ := p.derivative.derivative.eval (MvPolynomial.eval x q)
  have hP0 : MvPolynomial.eval x P0 = e0 := eval_aeval_poly q p x
  have hP1 : MvPolynomial.eval x P1 = e1 := eval_aeval_poly q p.derivative x
  have hP2 : MvPolynomial.eval x P2 = e2 := eval_aeval_poly q p.derivative.derivative x
  have hsecond :
      MvPolynomial.eval x
        (∑ g : Fin (K + 1), ∑ j : Fin (K + 1),
          MvPolynomial.X g * (MvPolynomial.C (if g = j then (1 : ℝ) else 0) - MvPolynomial.X j) *
            MvPolynomial.pderiv g (MvPolynomial.pderiv j (P0 * f))) =
      e0 * (∑ g : Fin (K + 1), ∑ j : Fin (K + 1),
          a g j * MvPolynomial.eval x (MvPolynomial.pderiv g (MvPolynomial.pderiv j f))) +
      e1 * (MvPolynomial.eval x f *
          (∑ g : Fin (K + 1), ∑ j : Fin (K + 1),
            a g j * MvPolynomial.eval x (MvPolynomial.pderiv g (MvPolynomial.pderiv j q))) +
          2 * ∑ g : Fin (K + 1), ∑ j : Fin (K + 1),
            a g j * MvPolynomial.eval x (MvPolynomial.pderiv g q) *
              MvPolynomial.eval x (MvPolynomial.pderiv j f)) +
      e2 * (MvPolynomial.eval x f *
          ∑ g : Fin (K + 1), ∑ j : Fin (K + 1),
            a g j * MvPolynomial.eval x (MvPolynomial.pderiv g q) *
              MvPolynomial.eval x (MvPolynomial.pderiv j q)) := by
    simp only [map_sum, map_mul, map_sub, eval_X, eval_C]
    have hsplit (g j : Fin (K + 1)) :
        x g * ((if g = j then (1 : ℝ) else 0) - x j) *
            MvPolynomial.eval x (MvPolynomial.pderiv g (MvPolynomial.pderiv j (P0 * f))) =
        e0 * (a g j * MvPolynomial.eval x (MvPolynomial.pderiv g (MvPolynomial.pderiv j f))) +
        e1 * (MvPolynomial.eval x f *
          (a g j * MvPolynomial.eval x (MvPolynomial.pderiv g (MvPolynomial.pderiv j q)))) +
        e1 * (a g j * (MvPolynomial.eval x (MvPolynomial.pderiv g q) *
          MvPolynomial.eval x (MvPolynomial.pderiv j f))) +
        e1 * (a g j * (MvPolynomial.eval x (MvPolynomial.pderiv g f) *
          MvPolynomial.eval x (MvPolynomial.pderiv j q))) +
        e2 * (MvPolynomial.eval x f *
          (a g j * MvPolynomial.eval x (MvPolynomial.pderiv g q) *
            MvPolynomial.eval x (MvPolynomial.pderiv j q))) := by
      rw [h2, map_add, map_add, map_mul, map_mul, map_mul, map_add, map_add,
        map_mul, map_mul, map_mul, map_mul, map_mul, hP0, hP1, hP2]
      dsimp only [a]; ring
    simp_rw [hsplit, sum_add_distrib, ← mul_sum]
    have hsy : (∑ g : Fin (K + 1), ∑ j : Fin (K + 1),
        a g j * (MvPolynomial.eval x (MvPolynomial.pderiv g f) *
          MvPolynomial.eval x (MvPolynomial.pderiv j q))) =
        ∑ g : Fin (K + 1), ∑ j : Fin (K + 1),
        a g j * (MvPolynomial.eval x (MvPolynomial.pderiv g q) *
          MvPolynomial.eval x (MvPolynomial.pderiv j f)) := hsymm
    rw [hsy]
    have hassoc : (∑ g : Fin (K + 1), ∑ j : Fin (K + 1),
        a g j * (MvPolynomial.eval x (MvPolynomial.pderiv g q) *
          MvPolynomial.eval x (MvPolynomial.pderiv j f))) =
        ∑ g : Fin (K + 1), ∑ j : Fin (K + 1),
        a g j * MvPolynomial.eval x (MvPolynomial.pderiv g q) *
          MvPolynomial.eval x (MvPolynomial.pderiv j f) :=
      Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hassoc]
    ring
  have hfirst :
      MvPolynomial.eval x
        (∑ g : Fin (K + 1), apTruncatedDrift K α lam g * MvPolynomial.pderiv g (P0 * f)) =
      e0 * (∑ g : Fin (K + 1), b g * MvPolynomial.eval x (MvPolynomial.pderiv g f)) +
      e1 * (MvPolynomial.eval x f *
        ∑ g : Fin (K + 1), b g * MvPolynomial.eval x (MvPolynomial.pderiv g q)) := by
    simp only [map_sum, map_mul]
    simp_rw [h1, map_add, map_mul, hP0, hP1]
    have hsplit (g : Fin (K + 1)) :
        b g * (e0 * MvPolynomial.eval x (MvPolynomial.pderiv g f) +
          e1 * MvPolynomial.eval x (MvPolynomial.pderiv g q) * MvPolynomial.eval x f) =
        e0 * (b g * MvPolynomial.eval x (MvPolynomial.pderiv g f)) +
        e1 * (MvPolynomial.eval x f * (b g * MvPolynomial.eval x (MvPolynomial.pderiv g q))) := by
      ring
    change (∑ g, b g * _) = _
    simp_rw [hsplit, sum_add_distrib, ← mul_sum]
  change MvPolynomial.eval x (apTruncatedGenerator K α lam (P0 * f)) = _
  unfold apTruncatedGenerator simplexDiffusionOp
  rw [map_add, hsecond, hfirst]
  simp only [map_add, map_sum, map_mul, map_sub, eval_X, eval_C]
  change _ = e0 * ((∑ g, ∑ j, a g j * _) + ∑ g, b g * _) +
    e1 * (MvPolynomial.eval x f * ((∑ g, ∑ j, a g j * _) + ∑ g, b g * _) +
      2 * ∑ g, ∑ j, a g j * _ * _) +
    e2 * (MvPolynomial.eval x f * ∑ g, ∑ j, a g j * _ * _)
  ring

/-- Source: audiffren_pardoux2013, eq. (1.1), Thm 1. -/
theorem martingale_comp_poly_mul
    {K : ℕ} {α lam : ℝ} {y : Fin (K + 1) → ℝ} {P : Measure C(ℝ≥0, Fin (K + 1) → ℝ)}
    (hP : IsAPTruncatedDiffusionLaw K α lam y P)
    (q f : MvPolynomial (Fin (K + 1)) ℝ) {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ)
    (s t : ℝ≥0) (hst : s ≤ t) (m : ℕ) (r : Fin m → ℝ≥0) (hr : ∀ j, r j ≤ s)
    (h : (Fin m → Fin (K + 1) → ℝ) →ᵇ ℝ) :
    let op (x : Fin (K + 1) → ℝ) : ℝ :=
      φ (MvPolynomial.eval x q) * MvPolynomial.eval x (apTruncatedGenerator K α lam f) +
      deriv φ (MvPolynomial.eval x q) *
        (MvPolynomial.eval x f * MvPolynomial.eval x (apTruncatedGenerator K α lam q) +
          2 * ∑ g : Fin (K + 1), ∑ j : Fin (K + 1),
            x g * ((if g = j then (1 : ℝ) else 0) - x j) *
              MvPolynomial.eval x (MvPolynomial.pderiv g q) *
              MvPolynomial.eval x (MvPolynomial.pderiv j f)) +
      deriv (deriv φ) (MvPolynomial.eval x q) *
        (MvPolynomial.eval x f *
          ∑ g : Fin (K + 1), ∑ j : Fin (K + 1),
            x g * ((if g = j then (1 : ℝ) else 0) - x j) *
              MvPolynomial.eval x (MvPolynomial.pderiv g q) *
              MvPolynomial.eval x (MvPolynomial.pderiv j q))
    (∫ w, (φ (MvPolynomial.eval (w t) q) * MvPolynomial.eval (w t) f -
      φ (MvPolynomial.eval (w s) q) * MvPolynomial.eval (w s) f -
      ∫ u in (s : ℝ)..t, op (w u.toNNReal)) * h (fun j => w (r j)) ∂P) = 0 := by
  classical
  intro op
  let _ := hP.isProbabilityMeasure
  let E := C(ℝ≥0, Fin (K + 1) → ℝ)
  let H : E → ℝ := fun w => h (fun j => w (r j))
  let c0 (x : Fin (K + 1) → ℝ) : ℝ := MvPolynomial.eval x (apTruncatedGenerator K α lam f)
  let c1 (x : Fin (K + 1) → ℝ) : ℝ :=
    MvPolynomial.eval x f * MvPolynomial.eval x (apTruncatedGenerator K α lam q) +
      2 * ∑ g : Fin (K + 1), ∑ j : Fin (K + 1),
        x g * ((if g = j then (1 : ℝ) else 0) - x j) *
          MvPolynomial.eval x (MvPolynomial.pderiv g q) *
          MvPolynomial.eval x (MvPolynomial.pderiv j f)
  let c2 (x : Fin (K + 1) → ℝ) : ℝ :=
    MvPolynomial.eval x f *
      ∑ g : Fin (K + 1), ∑ j : Fin (K + 1),
        x g * ((if g = j then (1 : ℝ) else 0) - x j) *
          MvPolynomial.eval x (MvPolynomial.pderiv g q) *
          MvPolynomial.eval x (MvPolynomial.pderiv j q)
  let opOf (ψ : ℝ → ℝ) (x : Fin (K + 1) → ℝ) : ℝ :=
    ψ (MvPolynomial.eval x q) * c0 x +
      deriv ψ (MvPolynomial.eval x q) * c1 x +
      deriv (deriv ψ) (MvPolynomial.eval x q) * c2 x
  let defect (ψ : ℝ → ℝ) (w : E) : ℝ :=
    (ψ (MvPolynomial.eval (w t) q) * MvPolynomial.eval (w t) f -
      ψ (MvPolynomial.eval (w s) q) * MvPolynomial.eval (w s) f -
      ∫ u in (s : ℝ)..t, opOf ψ (w u.toNNReal)) * H w
  have hHc : Continuous H := h.continuous.comp (continuous_pi fun j => continuous_eval_const _)
  have hHb : ∀ w, ‖H w‖ ≤ ‖h‖ := fun w => h.norm_coe_le_norm _
  have hqc : Continuous fun x : Fin (K + 1) → ℝ => MvPolynomial.eval x q :=
    MvPolynomial.continuous_eval q
  have hfc : Continuous fun x : Fin (K + 1) → ℝ => MvPolynomial.eval x f :=
    MvPolynomial.continuous_eval f
  have hc0c : Continuous c0 := MvPolynomial.continuous_eval _
  have hc1c : Continuous c1 := by
    unfold c1
    refine (hfc.mul (MvPolynomial.continuous_eval _)).add (continuous_const.mul ?_)
    refine continuous_finsetSum _ fun g _ => continuous_finsetSum _ fun j _ => ?_
    exact (((continuous_apply g).mul (continuous_const.sub (continuous_apply j))).mul
      (MvPolynomial.continuous_eval _)).mul (MvPolynomial.continuous_eval _)
  have hc2c : Continuous c2 := by
    unfold c2
    refine hfc.mul (continuous_finsetSum _ fun g _ => continuous_finsetSum _ fun j _ => ?_)
    exact (((continuous_apply g).mul (continuous_const.sub (continuous_apply j))).mul
      (MvPolynomial.continuous_eval _)).mul (MvPolynomial.continuous_eval _)
  have hφc : Continuous φ := hφ.continuous
  have hφd : Differentiable ℝ φ := hφ.differentiable (by norm_num)
  have hφ1 : ContDiff ℝ 1 (deriv φ) :=
    (contDiff_succ_iff_deriv (n := 1)).mp (show ContDiff ℝ (1 + 1) φ from hφ) |>.2.2
  have hφ1c : Continuous (deriv φ) := hφ1.continuous
  have hφ1d : Differentiable ℝ (deriv φ) := hφ1.differentiable (by norm_num)
  have hφ2c : Continuous (deriv (deriv φ)) := continuous_deriv_deriv_of_contDiff_two hφ
  have hOpc (ψ : ℝ → ℝ) (hψc : Continuous ψ) (hψ1 : Continuous (deriv ψ))
      (hψ2 : Continuous (deriv (deriv ψ))) : Continuous (opOf ψ) :=
    ((hψc.comp hqc).mul hc0c).add ((hψ1.comp hqc).mul hc1c) |>.add ((hψ2.comp hqc).mul hc2c)
  obtain ⟨Bq, hBq⟩ := (isCompact_loadSimplex K).exists_bound_of_continuousOn hqc.continuousOn
  obtain ⟨Bf, hBf⟩ := (isCompact_loadSimplex K).exists_bound_of_continuousOn hfc.continuousOn
  obtain ⟨B0, hB0⟩ := (isCompact_loadSimplex K).exists_bound_of_continuousOn hc0c.continuousOn
  obtain ⟨B1, hB1⟩ := (isCompact_loadSimplex K).exists_bound_of_continuousOn hc1c.continuousOn
  obtain ⟨B2, hB2⟩ := (isCompact_loadSimplex K).exists_bound_of_continuousOn hc2c.continuousOn
  let M : ℝ := max 1 (|Bq| + 1)
  have hM1 : 1 ≤ M := le_max_left _ _
  have hM0 : 0 ≤ M := zero_le_one.trans hM1
  have hqM (x : Fin (K + 1) → ℝ) (hx : x ∈ loadSimplex K) :
      MvPolynomial.eval x q ∈ Icc (-M) M := by
    have h1 : |MvPolynomial.eval x q| ≤ M := by
      rw [← Real.norm_eq_abs]
      exact (hBq x hx).trans ((le_abs_self Bq).trans (by linarith [le_max_right 1 (|Bq| + 1)]))
    exact abs_le.mp h1
  have hdefI (ψ : ℝ → ℝ) (hψc : Continuous ψ) (hψOp : Continuous (opOf ψ)) :
      Integrable (defect ψ) P := by
    obtain ⟨Bψ, hBψ⟩ := (isCompact_loadSimplex K).exists_bound_of_continuousOn
      ((hψc.comp hqc).mul hfc).continuousOn
    obtain ⟨D, hD⟩ := (isCompact_loadSimplex K).exists_bound_of_continuousOn hψOp.continuousOn
    have hgi (v : ℝ≥0) : Integrable (fun w : E =>
        ψ (MvPolynomial.eval (w v) q) * MvPolynomial.eval (w v) f) P := by
      refine Integrable.mono' (integrable_const |Bψ|)
        (((hψc.comp hqc).mul hfc).comp (continuous_eval_const v)).aestronglyMeasurable ?_
      filter_upwards [hP.mem_ae] with w hw
      exact (hBψ (w v) (hw v)).trans (le_abs_self Bψ)
    have hJc : Continuous fun w : E => ∫ u in (s : ℝ)..t, opOf ψ (w u.toNNReal) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun (w : E) (u : ℝ) => opOf ψ (w u.toNNReal))
        (hψOp.comp (continuous_eval.comp
          (continuous_fst.prodMk (continuous_real_toNNReal.comp continuous_snd)))) _ _
    have hJi : Integrable (fun w : E => ∫ u in (s : ℝ)..t, opOf ψ (w u.toNNReal)) P := by
      refine Integrable.mono' (integrable_const (|D| * |(t : ℝ) - s|)) hJc.aestronglyMeasurable ?_
      filter_upwards [hP.mem_ae] with w hw
      exact intervalIntegral.norm_integral_le_of_norm_le_const fun u _ =>
        (hD _ (hw _)).trans (le_abs_self D)
    exact ((hgi t).sub (hgi s) |>.sub hJi).mul_bdd hHc.aestronglyMeasurable (ae_of_all _ hHb)
  have herror : ∀ (δ : ℝ), 0 ≤ δ → ∀ (v v' : ℝ → ℝ),
      (∀ z, HasDerivAt v (v' z) z) → Continuous v' → v 0 = 0 →
      (∀ z ∈ Icc (-M) M, |v' z| ≤ δ) → ∀ z ∈ Icc (-M) M, |v z| ≤ M * δ := by
    intro δ hδ v v' hd hc hz hb z hzi
    have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a := (0 : ℝ)) (b := z) (fun u _ => hd u) (hc.intervalIntegrable _ _)
    have hn := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ)) (b := z) (f := v') (C := δ) (fun u hu => by
        rw [Real.norm_eq_abs]
        have hu' : u ∈ Icc (-M) M := by
          have h1 : min 0 z < u := hu.1
          have h2 : u ≤ max 0 z := hu.2
          constructor
          · exact (le_min (by linarith) hzi.1).trans h1.le
          · exact h2.trans (max_le hM0 hzi.2)
        exact hb u hu')
    rw [he, hz, sub_zero, Real.norm_eq_abs, sub_zero] at hn
    have hza : |z| ≤ M := abs_le.mpr hzi
    exact hn.trans (by nlinarith)
  have happrox : ∀ eps : ℝ, 0 < eps → ∃ p : ℝ[X],
      (∀ z ∈ Icc (-M) M, |p.eval z - φ z| ≤ M ^ 2 * eps) ∧
      (∀ z ∈ Icc (-M) M, |p.derivative.eval z - deriv φ z| ≤ M * eps) ∧
      (∀ z ∈ Icc (-M) M, |p.derivative.derivative.eval z - deriv (deriv φ) z| ≤ eps) := by
    intro eps heps
    obtain ⟨r0, hr0⟩ := exists_polynomial_near_of_continuousOn (-M) M
      (deriv (deriv φ)) hφ2c.continuousOn eps heps
    let p : ℝ[X] := Polynomial.C (φ 0) + Polynomial.C (deriv φ 0) * Polynomial.X +
      ∑ j ∈ Finset.range (r0.natDegree + 1),
        Polynomial.C (r0.coeff j / (((j : ℝ) + 1) * ((j : ℝ) + 2))) * Polynomial.X ^ (j + 2)
    have hp2 : p.derivative.derivative = r0 := by
      dsimp [p]
      simp only [Polynomial.derivative_add, Polynomial.derivative_C, Polynomial.derivative_C_mul_X,
        zero_add, Polynomial.derivative_sum, Polynomial.derivative_C_mul_X_pow]
      conv_rhs => rw [r0.as_sum_range_C_mul_X_pow]
      refine Finset.sum_congr rfl fun j _ => ?_
      have h1 : (j : ℝ) + 1 ≠ 0 := by positivity
      have h2 : (j : ℝ) + 2 ≠ 0 := by positivity
      simp only [Nat.cast_add, Nat.cast_ofNat]
      congr 2
      field_simp
      simp [Nat.cast_add]
    have hp0 : p.eval 0 = φ 0 := by simp [p, Polynomial.eval_finsetSum, pow_succ]
    have hp1 : p.derivative.eval 0 = deriv φ 0 := by
      simp [p, Polynomial.eval_finsetSum, pow_succ]
    have hb2 : ∀ z ∈ Icc (-M) M,
        |p.derivative.derivative.eval z - deriv (deriv φ) z| ≤ eps := by
      simpa only [hp2] using fun z hz => (hr0 z hz).le
    have hb1 : ∀ z ∈ Icc (-M) M, |p.derivative.eval z - deriv φ z| ≤ M * eps :=
      herror eps heps.le (fun z => p.derivative.eval z - deriv φ z)
        (fun z => p.derivative.derivative.eval z - deriv (deriv φ) z)
        (fun z => (p.derivative.hasDerivAt z).sub (hφ1d z).hasDerivAt)
        (p.derivative.derivative.continuous.sub hφ2c) (sub_eq_zero.mpr hp1) hb2
    refine ⟨p, ?_, hb1, hb2⟩
    have hb0 := herror (M * eps) (by positivity) (fun z => p.eval z - φ z)
      (fun z => p.derivative.eval z - deriv φ z)
      (fun z => (p.hasDerivAt z).sub (hφd z).hasDerivAt)
      (p.derivative.continuous.sub hφ1c) (sub_eq_zero.mpr hp0) hb1
    exact fun z hz => (hb0 z hz).trans_eq (by ring)
  let KOp : ℝ := M ^ 2 * |B0| + M * |B1| + |B2|
  let L : ℝ := (2 * M ^ 2 * |Bf| + |(t : ℝ) - s| * KOp) * ‖h‖
  have hmain : ∀ eps : ℝ, 0 < eps → |∫ w, defect φ w ∂P| ≤ L * eps := by
    intro eps heps
    obtain ⟨p, hp0, hp1, hp2⟩ := happrox eps heps
    have hp1eq : deriv (fun z => p.eval z) = fun z => p.derivative.eval z :=
      funext fun z => p.deriv
    have hp2eq : deriv (deriv fun z => p.eval z) = fun z => p.derivative.derivative.eval z := by
      rw [hp1eq]; exact funext fun z => p.derivative.deriv
    have hp1c : Continuous (deriv fun z => p.eval z) := by rw [hp1eq]; exact p.derivative.continuous
    have hp2c : Continuous (deriv (deriv fun z => p.eval z)) := by
      rw [hp2eq]; exact p.derivative.derivative.continuous
    have hzero : (∫ w, defect (fun z => p.eval z) w ∂P) = 0 := by
      have hm := hP.martingale (Polynomial.aeval q p * f) s t hst m r hr h
      refine (integral_congr_ae (ae_of_all _ fun w => ?_)).trans hm
      have hev (v : ℝ≥0) : MvPolynomial.eval (w v) (Polynomial.aeval q p * f) =
          p.eval (MvPolynomial.eval (w v) q) * MvPolynomial.eval (w v) f := by
        rw [map_mul, eval_aeval_poly]
      have hop (u : ℝ) : opOf (fun z => p.eval z) (w u.toNNReal) =
          MvPolynomial.eval (w u.toNNReal)
            (apTruncatedGenerator K α lam (Polynomial.aeval q p * f)) := by
        rw [eval_apTruncatedGenerator_aeval_mul]
        dsimp only [opOf, c0, c1, c2]
        rw [hp2eq, hp1eq]
      simp only [defect, H, hev, hop]
    have hAerr (x : Fin (K + 1) → ℝ) (hx : x ∈ loadSimplex K) :
        |opOf (fun z => p.eval z) x - opOf φ x| ≤ KOp * eps := by
      have hqm := hqM x hx
      have hc0b : |c0 x| ≤ |B0| := by
        rw [← Real.norm_eq_abs]; exact (hB0 x hx).trans (le_abs_self B0)
      have hc1b : |c1 x| ≤ |B1| := by
        rw [← Real.norm_eq_abs]; exact (hB1 x hx).trans (le_abs_self B1)
      have hc2b : |c2 x| ≤ |B2| := by
        rw [← Real.norm_eq_abs]; exact (hB2 x hx).trans (le_abs_self B2)
      have hsplit : opOf (fun z => p.eval z) x - opOf φ x =
          (p.eval (MvPolynomial.eval x q) - φ (MvPolynomial.eval x q)) * c0 x +
          (p.derivative.eval (MvPolynomial.eval x q) - deriv φ (MvPolynomial.eval x q)) * c1 x +
          (p.derivative.derivative.eval (MvPolynomial.eval x q) -
            deriv (deriv φ) (MvPolynomial.eval x q)) * c2 x := by
        dsimp only [opOf]
        rw [hp2eq, hp1eq]
        ring
      rw [hsplit]
      refine (abs_add_three _ _ _).trans ?_
      simp only [abs_mul]
      have t0 := mul_le_mul (hp0 _ hqm) hc0b (abs_nonneg _) (by positivity)
      have t1 := mul_le_mul (hp1 _ hqm) hc1b (abs_nonneg _) (by positivity)
      have t2 := mul_le_mul (hp2 _ hqm) hc2b (abs_nonneg _) heps.le
      dsimp only [KOp]
      linarith
    have hpt : ∀ᵐ w ∂P, |defect φ w - defect (fun z => p.eval z) w| ≤ L * eps := by
      filter_upwards [hP.mem_ae] with w hw
      have hI : |(∫ u in (s : ℝ)..t, opOf (fun z => p.eval z) (w u.toNNReal)) -
          ∫ u in (s : ℝ)..t, opOf φ (w u.toNNReal)| ≤ (KOp * eps) * |(t : ℝ) - s| := by
        have hint1 : IntervalIntegrable
            (fun u : ℝ => opOf (fun z => p.eval z) (w u.toNNReal)) volume s t :=
          ((hOpc _ p.continuous hp1c hp2c).comp
            (w.continuous.comp continuous_real_toNNReal)).intervalIntegrable _ _
        have hint2 : IntervalIntegrable (fun u : ℝ => opOf φ (w u.toNNReal)) volume s t :=
          ((hOpc _ hφc hφ1c hφ2c).comp
            (w.continuous.comp continuous_real_toNNReal)).intervalIntegrable _ _
        rw [← intervalIntegral.integral_sub hint1 hint2]
        have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (s : ℝ)) (b := t)
          (C := KOp * eps)
          (f := fun u => opOf (fun z => p.eval z) (w u.toNNReal) - opOf φ (w u.toNNReal))
          (fun u _ => by rw [Real.norm_eq_abs]; exact hAerr _ (hw _))
        rwa [Real.norm_eq_abs] at this
      have hend (v : ℝ≥0) :
          |φ (MvPolynomial.eval (w v) q) * MvPolynomial.eval (w v) f -
            p.eval (MvPolynomial.eval (w v) q) * MvPolynomial.eval (w v) f| ≤
            M ^ 2 * |Bf| * eps := by
        rw [← sub_mul, abs_mul, abs_sub_comm]
        have hf1 : |MvPolynomial.eval (w v) f| ≤ |Bf| := by
          rw [← Real.norm_eq_abs]; exact (hBf _ (hw v)).trans (le_abs_self Bf)
        exact (mul_le_mul (hp0 _ (hqM _ (hw v))) hf1 (abs_nonneg _) (by positivity)).trans_eq
          (by ring)
      have heq : defect φ w - defect (fun z => p.eval z) w =
          ((φ (MvPolynomial.eval (w t) q) * MvPolynomial.eval (w t) f -
              p.eval (MvPolynomial.eval (w t) q) * MvPolynomial.eval (w t) f) -
            (φ (MvPolynomial.eval (w s) q) * MvPolynomial.eval (w s) f -
              p.eval (MvPolynomial.eval (w s) q) * MvPolynomial.eval (w s) f) +
            ((∫ u in (s : ℝ)..t, opOf (fun z => p.eval z) (w u.toNNReal)) -
              ∫ u in (s : ℝ)..t, opOf φ (w u.toNNReal))) * H w := by
        dsimp only [defect]; ring
      rw [heq, abs_mul]
      have hbr : |(φ (MvPolynomial.eval (w t) q) * MvPolynomial.eval (w t) f -
            p.eval (MvPolynomial.eval (w t) q) * MvPolynomial.eval (w t) f) -
          (φ (MvPolynomial.eval (w s) q) * MvPolynomial.eval (w s) f -
            p.eval (MvPolynomial.eval (w s) q) * MvPolynomial.eval (w s) f) +
          ((∫ u in (s : ℝ)..t, opOf (fun z => p.eval z) (w u.toNNReal)) -
            ∫ u in (s : ℝ)..t, opOf φ (w u.toNNReal))| ≤
          (2 * M ^ 2 * |Bf| + |(t : ℝ) - s| * KOp) * eps := by
        refine (abs_add_le _ _).trans ?_
        have hs' := (abs_sub _ _).trans (add_le_add (hend t) (hend s))
        linarith
      have hHw : |H w| ≤ ‖h‖ := by simpa only [Real.norm_eq_abs] using hHb w
      have hnn : 0 ≤ (2 * M ^ 2 * |Bf| + |(t : ℝ) - s| * KOp) * eps := by
        have : 0 ≤ KOp := by dsimp [KOp]; positivity
        positivity
      exact (mul_le_mul hbr hHw (abs_nonneg _) hnn).trans_eq (by dsimp [L]; ring)
    have hIφ := hdefI φ hφc (hOpc φ hφc hφ1c hφ2c)
    have hIp := hdefI (fun z => p.eval z) p.continuous (hOpc _ p.continuous hp1c hp2c)
    have hsub : (∫ w, defect φ w ∂P) =
        ∫ w, (defect φ w - defect (fun z => p.eval z) w) ∂P := by
      rw [integral_sub hIφ hIp, hzero, sub_zero]
    rw [hsub]
    calc |∫ w, (defect φ w - defect (fun z => p.eval z) w) ∂P|
        ≤ ∫ w, |defect φ w - defect (fun z => p.eval z) w| ∂P := abs_integral_le_integral_abs
      _ ≤ ∫ _w, L * eps ∂P := integral_mono_ae (hIφ.sub hIp).abs (integrable_const _) hpt
      _ = L * eps := by simp
  have hL0 : 0 ≤ L := by
    have : 0 ≤ KOp := by dsimp [KOp]; positivity
    dsimp [L]; positivity
  change (∫ w, defect φ w ∂P) = 0
  by_contra hne
  have hpos : 0 < |∫ w, defect φ w ∂P| := abs_pos.mpr hne
  have h1 := hmain (|∫ w, defect φ w ∂P| / (2 * (L + 1))) (by positivity)
  have h2 : L * (|∫ w, defect φ w ∂P| / (2 * (L + 1))) < |∫ w, defect φ w ∂P| := by
    have hden : (0 : ℝ) < 2 * (L + 1) := by positivity
    rw [mul_div_assoc', div_lt_iff₀ hden]
    nlinarith
  linarith

end CompPolyMulMartingale

section ExpMeanLoadGenerator

theorem pderiv_meanLoadPoly (K : ℕ) (g : Fin (K + 1)) :
    MvPolynomial.pderiv g (meanLoadPoly K) = MvPolynomial.C (g.val : ℝ) := by
  unfold meanLoadPoly
  rw [map_sum]
  rw [Finset.sum_eq_single g]
  · rw [pderiv_C_mul, pderiv_X_self, mul_one]
  · intro j _ hj
    rw [pderiv_C_mul, pderiv_X_of_ne hj, mul_zero]
  · intro hg; exact absurd (Finset.mem_univ g) hg

theorem eval_apTruncatedGenerator_meanLoadPoly (K : ℕ) (α lam : ℝ)
    {x : Fin (K + 1) → ℝ} (hx : ∑ k, x k = 1) :
    MvPolynomial.eval x (apTruncatedGenerator K α lam (meanLoadPoly K)) =
      lam * (1 - x (Fin.last K)) - α * loadVarianceFin K x := by
  have hp2 (g j : Fin (K + 1)) :
      MvPolynomial.pderiv g (MvPolynomial.pderiv j (meanLoadPoly K)) = 0 := by
    rw [pderiv_meanLoadPoly, pderiv_C]
  unfold apTruncatedGenerator simplexDiffusionOp
  rw [map_add, map_sum, map_sum]
  have hsec : (∑ g : Fin (K + 1), MvPolynomial.eval x
      (∑ j : Fin (K + 1),
        MvPolynomial.X g * (MvPolynomial.C (if g = j then (1 : ℝ) else 0) - MvPolynomial.X j) *
          MvPolynomial.pderiv g (MvPolynomial.pderiv j (meanLoadPoly K)))) = 0 := by
    refine Finset.sum_eq_zero fun g _ => ?_
    rw [map_sum]
    exact Finset.sum_eq_zero fun j _ => by rw [hp2, mul_zero, map_zero]
  rw [hsec, zero_add]
  simp_rw [map_mul, pderiv_meanLoadPoly, eval_C, eval_apTruncatedDrift, sub_mul, add_mul,
    sum_sub_distrib, sum_add_distrib]
  have hsel : (∑ g : Fin (K + 1),
      α * ((∑ j : Fin (K + 1), (j.val : ℝ) * x j) - (g.val : ℝ)) * x g * (g.val : ℝ)) =
      -α * loadVarianceFin K x := by
    have hsplit (g : Fin (K + 1)) :
        α * ((∑ j : Fin (K + 1), (j.val : ℝ) * x j) - (g.val : ℝ)) * x g * (g.val : ℝ) =
          α * meanLoadFin K x * ((g.val : ℝ) * x g) - α * ((g.val : ℝ) ^ 2 * x g) := by
      unfold meanLoadFin; ring
    simp_rw [hsplit, sum_sub_distrib, ← mul_sum]
    change α * meanLoadFin K x * meanLoadFin K x - α * secondLoadFin K x = _
    unfold loadVarianceFin; ring
  have hmut :
      (∑ g : Fin (K + 1),
        (if h : 0 < g.val then lam * x ⟨g.val - 1, by omega⟩ else 0) * (g.val : ℝ)) -
      (∑ g : Fin (K + 1),
        (if g.val < K then lam * x g else 0) * (g.val : ℝ)) =
      lam * (1 - x (Fin.last K)) := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
    simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, zero_mul, zero_add, Fin.val_succ,
      Nat.add_one_sub_one, Nat.zero_lt_succ, Fin.val_last, ↓reduceIte, add_zero]
    rw [← sum_sub_distrib]
    have hterm (i : Fin K) :
        lam * x ⟨i.val, by omega⟩ * (((i.val + 1 : ℕ) : ℝ)) -
          (if i.val < K then lam * x i.castSucc else 0) * (i.val : ℝ) =
        lam * x i.castSucc := by
      simp only [i.is_lt, ↓reduceIte, Nat.cast_add, Nat.cast_one]
      have hcast : (⟨i.val, by omega⟩ : Fin (K + 1)) = i.castSucc := rfl
      rw [hcast]
      ring
    simp_rw [Fin.val_castSucc, hterm, ← mul_sum]
    have hsum : (∑ i : Fin K, x i.castSucc) = 1 - x (Fin.last K) := by
      have h1 := hx
      rw [Fin.sum_univ_castSucc] at h1
      linarith
    rw [hsum]
  linarith

/-- Source: audiffren_pardoux2013, eq. (1.1), Thm 1. -/
theorem apTruncated_exp_meanLoad_generator (K : ℕ) (α lam : ℝ)
    (f : MvPolynomial (Fin (K + 1)) ℝ) {x : Fin (K + 1) → ℝ} (hx : x ∈ loadSimplex K) :
    let φ : ℝ → ℝ := fun z => Real.exp (-(α / 2) * z)
    let q : MvPolynomial (Fin (K + 1)) ℝ := meanLoadPoly K
    φ (MvPolynomial.eval x q) * MvPolynomial.eval x (apTruncatedGenerator K 0 lam f) +
      deriv φ (MvPolynomial.eval x q) *
        (MvPolynomial.eval x f * MvPolynomial.eval x (apTruncatedGenerator K 0 lam q) +
          2 * ∑ g : Fin (K + 1), ∑ j : Fin (K + 1),
            x g * ((if g = j then (1 : ℝ) else 0) - x j) *
              MvPolynomial.eval x (MvPolynomial.pderiv g q) *
              MvPolynomial.eval x (MvPolynomial.pderiv j f)) +
      deriv (deriv φ) (MvPolynomial.eval x q) *
        (MvPolynomial.eval x f *
          ∑ g : Fin (K + 1), ∑ j : Fin (K + 1),
            x g * ((if g = j then (1 : ℝ) else 0) - x j) *
              MvPolynomial.eval x (MvPolynomial.pderiv g q) *
              MvPolynomial.eval x (MvPolynomial.pderiv j q)) =
      Real.exp (-(α / 2) * meanLoadFin K x) *
        (MvPolynomial.eval x (apTruncatedGenerator K α lam f) +
          ((α ^ 2 / 4) * loadVarianceFin K x -
            (α * lam / 2) * (1 - x (Fin.last K))) * MvPolynomial.eval x f) := by
  intro φ q
  have hd1 (z : ℝ) : deriv φ z = -(α / 2) * Real.exp (-(α / 2) * z) := by
    have hd : HasDerivAt φ (-(α / 2) * Real.exp (-(α / 2) * z)) z :=
      (((hasDerivAt_id z).const_mul (-(α / 2))).exp).congr_deriv (by simp only [id_eq]; ring)
    exact hd.deriv
  have hd2 (z : ℝ) : deriv (deriv φ) z = (α ^ 2 / 4) * Real.exp (-(α / 2) * z) := by
    have he : deriv φ = fun u => -(α / 2) * Real.exp (-(α / 2) * u) := funext hd1
    rw [he]
    have hd : HasDerivAt (fun u => -(α / 2) * Real.exp (-(α / 2) * u))
        ((α ^ 2 / 4) * Real.exp (-(α / 2) * z)) z :=
      ((((hasDerivAt_id z).const_mul (-(α / 2))).exp).const_mul (-(α / 2))).congr_deriv
        (by simp only [id_eq]; ring)
    exact hd.deriv
  have hqev : MvPolynomial.eval x q = meanLoadFin K x := eval_meanLoadPoly K x
  have hLq : MvPolynomial.eval x (apTruncatedGenerator K 0 lam q) =
      lam * (1 - x (Fin.last K)) := by
    simpa only [zero_mul, sub_zero] using eval_apTruncatedGenerator_meanLoadPoly K 0 lam hx.2
  have hcross :
      (∑ g : Fin (K + 1), ∑ j : Fin (K + 1),
        x g * ((if g = j then (1 : ℝ) else 0) - x j) *
          MvPolynomial.eval x (MvPolynomial.pderiv g q) *
          MvPolynomial.eval x (MvPolynomial.pderiv j f)) =
      ∑ j : Fin (K + 1),
        ((j.val : ℝ) - meanLoadFin K x) * x j *
          MvPolynomial.eval x (MvPolynomial.pderiv j f) := by
    dsimp only [q]
    simp_rw [pderiv_meanLoadPoly, eval_C]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hsplit (g : Fin (K + 1)) :
        x g * ((if g = j then (1 : ℝ) else 0) - x j) * (g.val : ℝ) *
            MvPolynomial.eval x (MvPolynomial.pderiv j f) =
          (if g = j then (g.val : ℝ) * x g * MvPolynomial.eval x (MvPolynomial.pderiv j f)
            else 0) -
          ((g.val : ℝ) * x g) * (x j * MvPolynomial.eval x (MvPolynomial.pderiv j f)) := by
      split_ifs <;> ring
    simp_rw [hsplit, sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true, ← sum_mul]
    change (j.val : ℝ) * x j * MvPolynomial.eval x (MvPolynomial.pderiv j f) -
      meanLoadFin K x * (x j * MvPolynomial.eval x (MvPolynomial.pderiv j f)) = _
    ring
  have hquad :
      (∑ g : Fin (K + 1), ∑ j : Fin (K + 1),
        x g * ((if g = j then (1 : ℝ) else 0) - x j) *
          MvPolynomial.eval x (MvPolynomial.pderiv g q) *
          MvPolynomial.eval x (MvPolynomial.pderiv j q)) =
      loadVarianceFin K x := by
    dsimp only [q]
    simp_rw [pderiv_meanLoadPoly, eval_C]
    have hsplit (g j : Fin (K + 1)) :
        x g * ((if g = j then (1 : ℝ) else 0) - x j) * (g.val : ℝ) * (j.val : ℝ) =
          (if g = j then (g.val : ℝ) ^ 2 * x g else 0) -
          ((g.val : ℝ) * x g) * ((j.val : ℝ) * x j) := by
      split_ifs with hgj
      · subst hgj; ring
      · ring
    simp_rw [hsplit, sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true, ← mul_sum,
      ← sum_mul]
    unfold loadVarianceFin secondLoadFin meanLoadFin
    ring
  have hgenDiff :
      MvPolynomial.eval x (apTruncatedGenerator K α lam f) =
        MvPolynomial.eval x (apTruncatedGenerator K 0 lam f) +
        ∑ j : Fin (K + 1),
          α * (meanLoadFin K x - (j.val : ℝ)) * x j *
            MvPolynomial.eval x (MvPolynomial.pderiv j f) := by
    unfold apTruncatedGenerator simplexDiffusionOp
    simp only [map_add, map_sum, map_mul]
    rw [add_assoc]
    congr 1
    rw [← sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [eval_apTruncatedDrift, zero_mul, zero_add]
    unfold meanLoadFin
    ring
  rw [hd1, hd2, hqev, hLq, hcross, hquad, hgenDiff]
  have hmulcross :
      -(α / 2) * Real.exp (-(α / 2) * meanLoadFin K x) *
        (2 * ∑ j : Fin (K + 1), ((j.val : ℝ) - meanLoadFin K x) * x j *
          MvPolynomial.eval x (MvPolynomial.pderiv j f)) =
      Real.exp (-(α / 2) * meanLoadFin K x) *
        ∑ j : Fin (K + 1), α * (meanLoadFin K x - (j.val : ℝ)) * x j *
          MvPolynomial.eval x (MvPolynomial.pderiv j f) := by
    rw [mul_sum, mul_sum, mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  dsimp only [φ]
  linarith

end ExpMeanLoadGenerator

section StoppedTestsAndIntegralFactor

theorem integral_mul_clampTruncPath_eq_zero_of_cylinders
    {K : ℕ} {P : Measure C(ℝ≥0, Fin (K + 1) → ℝ)} {D : C(ℝ≥0, Fin (K + 1) → ℝ) → ℝ}
    (hD : Integrable D P) (hpath : ∀ᵐ w ∂P, ∀ u : ℝ≥0, w u ∈ cube (Fin (K + 1))) (s : ℝ≥0)
    (hcyl : ∀ (m : ℕ) (r : Fin m → ℝ≥0), (∀ j, r j ≤ s) →
      ∀ h : (Fin m → Fin (K + 1) → ℝ) →ᵇ ℝ,
        (∫ w, D w * h (fun j => w (r j)) ∂P) = 0)
    (g : C(ℝ≥0, Fin (K + 1) → ℝ) → ℝ) (hg : Measurable g) (C : ℝ) (hgb : ∀ w, |g w| ≤ C) :
    (∫ w, D w * g (clampTruncPath K s w) ∂P) = 0 := by
  classical
  let E := C(ℝ≥0, Fin (K + 1) → ℝ)
  let T : E → E := clampTruncPath K s
  have hT : Measurable T := (continuous_clampTruncPath K s).measurable
  let fp : E → ℝ := fun w => max (D w) 0
  let fn : E → ℝ := fun w => max (-D w) 0
  have hp : Integrable fp P := hD.pos_part
  have hn : Integrable fn P := hD.neg_part
  have hp0 (w : E) : 0 ≤ fp w := le_max_right _ _
  have hn0 (w : E) : 0 ≤ fn w := le_max_right _ _
  have hsplit (w : E) : fp w - fn w = D w := by
    by_cases h : 0 ≤ D w
    · simp [fp, fn, max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
    · have h' : D w ≤ 0 := (lt_of_not_ge h).le
      simp [fp, fn, max_eq_right h', max_eq_left (neg_nonneg.mpr h')]
  let μp := P.withDensity (fun w => ENNReal.ofReal (fp w))
  let μn := P.withDensity (fun w => ENNReal.ofReal (fn w))
  have _ : IsFiniteMeasure μp := isFiniteMeasure_withDensity
    ((lintegral_ofReal_ne_top_iff_integrable hp.aestronglyMeasurable (ae_of_all _ hp0)).2 hp)
  have _ : IsFiniteMeasure μn := isFiniteMeasure_withDensity
    ((lintegral_ofReal_ne_top_iff_integrable hn.aestronglyMeasurable (ae_of_all _ hn0)).2 hn)
  have hdp (F : E → ℝ) : (∫ w, F w ∂μp) = ∫ w, fp w * F w ∂P := by
    rw [integral_withDensity_eq_integral_toReal_smul₀
      hp.aestronglyMeasurable.aemeasurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simp only [smul_eq_mul, ENNReal.toReal_ofReal (hp0 _)]
    rfl
  have hdn (F : E → ℝ) : (∫ w, F w ∂μn) = ∫ w, fn w * F w ∂P := by
    rw [integral_withDensity_eq_integral_toReal_smul₀
      hn.aestronglyMeasurable.aemeasurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simp only [smul_eq_mul, ENNReal.toReal_ofReal (hn0 _)]
    rfl
  let c : ℝ →ᵇ ℝ := (BoundedContinuousFunction.mkOfCompact
    ⟨fun y : Icc (0 : ℝ) 1 => (y : ℝ), continuous_subtype_val⟩).compContinuous
      ⟨Set.projIcc (0 : ℝ) 1 zero_le_one, continuous_projIcc⟩
  have hc (y : ℝ) : c y = Rhone.Probability.clampUnit y := rfl
  have hsupport : MeasurableSet {w : E | ∀ u : ℝ≥0, w u ∈ cube (Fin (K + 1))} := by
    have hclosed : IsClosed (⋂ u : ℝ≥0, {w : E | w u ∈ cube (Fin (K + 1))}) :=
      isClosed_iInter fun u => isCompact_cube.isClosed.preimage (continuous_eval_const u)
    simpa only [ofPred_forall] using hclosed.measurableSet
  have hTmem : ∀ᵐ w ∂P, ∀ u : ℝ≥0, T w u ∈ cube (Fin (K + 1)) :=
    hpath.mono fun w hw u => hw (min u s)
  have hpmem : ∀ᵐ w ∂μp.map T, ∀ u : ℝ≥0, w u ∈ cube (Fin (K + 1)) :=
    (ae_map_iff hT.aemeasurable hsupport).2 ((withDensity_absolutelyContinuous P _).ae_le hTmem)
  have hnmem : ∀ᵐ w ∂μn.map T, ∀ u : ℝ≥0, w u ∈ cube (Fin (K + 1)) :=
    (ae_map_iff hT.aemeasurable hsupport).2 ((withDensity_absolutelyContinuous P _).ae_le hTmem)
  have heq : μp.map T = μn.map T := by
    apply eq_of_vectorPathMonomial_eq hpmem hnmem
    intro I e
    let B : E →ᵇ ℝ := ∏ u ∈ I, ∏ k : Fin (K + 1),
      (c.compContinuous ⟨fun w : E => w u k,
        (continuous_apply k).comp (continuous_eval_const u)⟩) ^ e u k
    have hB (w : E) : B w = ∏ u ∈ I, ∏ k : Fin (K + 1),
        Rhone.Probability.clampUnit (w u k) ^ e u k := by
      simp [B, hc, BoundedContinuousFunction.prod_apply]
    let m := Fintype.card I
    let eqv : Fin m ≃ I := (Fintype.equivFin I).symm
    let r : Fin m → ℝ≥0 := fun j => min (eqv j : ℝ≥0) s
    let H : (Fin m → Fin (K + 1) → ℝ) →ᵇ ℝ := ∏ j : Fin m, ∏ k : Fin (K + 1),
      (c.compContinuous ⟨fun z => z j k,
        (continuous_apply k).comp (continuous_apply j)⟩) ^ e (eqv j) k
    have hH (w : E) : H (fun j => w (r j)) = B (T w) := by
      rw [hB]
      simp only [H, BoundedContinuousFunction.prod_apply, BoundedContinuousFunction.pow_apply,
        BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk, hc, T, r]
      rw [← Finset.prod_coe_sort I]
      exact Fintype.prod_equiv eqv _ _ (fun _ => rfl)
    have hzero : (∫ w, D w * B (T w) ∂P) = 0 := by
      simpa only [hH] using hcyl m r (fun j => min_le_right _ _) H
    have hBm : Measurable (fun w => B (T w)) := B.continuous.measurable.comp hT
    have hBb : ∀ᵐ w ∂P, ‖B (T w)‖ ≤ ‖B‖ := ae_of_all _ fun w => B.norm_coe_le_norm _
    have hpi := hp.mul_bdd hBm.aestronglyMeasurable hBb
    have hni := hn.mul_bdd hBm.aestronglyMeasurable hBb
    have hdiff : (∫ w, fp w * B (T w) ∂P) - ∫ w, fn w * B (T w) ∂P = 0 := by
      rw [← integral_sub hpi hni]
      calc _ = ∫ w, D w * B (T w) ∂P := integral_congr_ae (ae_of_all _ fun w => by
              change fp w * B (T w) - fn w * B (T w) = D w * B (T w)
              rw [← hsplit w]; ring)
        _ = 0 := hzero
    change (∫ w, (∏ u ∈ I, ∏ k, Rhone.Probability.clampUnit (w u k) ^ e u k) ∂μp.map T) =
      ∫ w, (∏ u ∈ I, ∏ k, Rhone.Probability.clampUnit (w u k) ^ e u k) ∂μn.map T
    simp_rw [← hB]
    rw [integral_map hT.aemeasurable B.continuous.aestronglyMeasurable,
      integral_map hT.aemeasurable B.continuous.aestronglyMeasurable, hdp, hdn]
    exact sub_eq_zero.mp hdiff
  have hgm : Measurable (fun w => g (T w)) := hg.comp hT
  have hgb' : ∀ᵐ w ∂P, ‖g (T w)‖ ≤ C := ae_of_all _ fun w => by
    rw [Real.norm_eq_abs]; exact hgb _
  have hpi := hp.mul_bdd hgm.aestronglyMeasurable hgb'
  have hni := hn.mul_bdd hgm.aestronglyMeasurable hgb'
  have hsame : (∫ w, fp w * g (T w) ∂P) = ∫ w, fn w * g (T w) ∂P := by
    rw [← hdp, ← hdn, ← integral_map hT.aemeasurable hg.aestronglyMeasurable,
      ← integral_map hT.aemeasurable hg.aestronglyMeasurable, heq]
  calc _ = ∫ w, fp w * g (T w) - fn w * g (T w) ∂P :=
        integral_congr_ae (ae_of_all _ fun w => by rw [← hsplit w]; ring)
    _ = (∫ w, fp w * g (T w) ∂P) - ∫ w, fn w * g (T w) ∂P := integral_sub hpi hni
    _ = 0 := sub_eq_zero.mpr hsame

private theorem integral_martingale_mul_factor
    {Ω : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω] [BorelSpace Ω]
    [SecondCountableTopology Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {s t : ℝ} (hst : s ≤ t)
    {Y a A : Ω → ℝ → ℝ} (hY : Continuous (uncurry Y)) (ha : Continuous (uncurry a))
    (hAs : Continuous (fun w => A w s))
    (hA : ∀ w u, HasDerivAt (A w) (a w u) u)
    {C D E : ℝ} (hD : 0 ≤ D)
    (hYb : ∀ᵐ w ∂P, ∀ u ∈ Icc s t, ‖Y w u‖ ≤ C)
    (hab : ∀ᵐ w ∂P, ∀ u ∈ Icc s t, ‖a w u‖ ≤ D)
    (hAb : ∀ᵐ w ∂P, ‖A w s‖ ≤ E)
    (hStart : (∫ w, A w s * (Y w t - Y w s) ∂P) = 0)
    (hDuring : ∀ u ∈ Icc s t, (∫ w, a w u * (Y w t - Y w u) ∂P) = 0) :
    (∫ w, (A w t * Y w t - A w s * Y w s -
      ∫ u in s..t, a w u * Y w u) ∂P) = 0 := by
  let H (w : Ω) (u : ℝ) := a w u * (Y w t - Y w u)
  have hYt : Continuous (fun w => Y w t) := hY.comp (continuous_id.prodMk continuous_const)
  have hYs : Continuous (fun w => Y w s) := hY.comp (continuous_id.prodMk continuous_const)
  have hH : Continuous (uncurry H) := ha.mul ((hYt.comp continuous_fst).sub hY)
  have hHb : ∀ᵐ w ∂P, ∀ u ∈ Icc s t, ‖H w u‖ ≤ D * (C + C) := by
    filter_upwards [hYb, hab] with w hw hv u hu
    change ‖a w u * (Y w t - Y w u)‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul (hv u hu)
      ((norm_sub_le _ _).trans (add_le_add (hw t ⟨hst, le_rfl⟩) (hw u hu)))
      (norm_nonneg _) hD
  have hI (w : Ω) : ∫ u in s..t, a w u = A w t - A w s :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hA w u)
      ((ha.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
  have hpoint (w : Ω) :
      A w t * Y w t - A w s * Y w s - (∫ u in s..t, a w u * Y w u) =
        A w s * (Y w t - Y w s) + ∫ u in s..t, H w u := by
    have hw : Continuous (fun u => Y w u) := hY.comp (continuous_const.prodMk continuous_id)
    have haw : Continuous (fun u => a w u) := ha.comp (continuous_const.prodMk continuous_id)
    have he (u : ℝ) : H w u = a w u * Y w t - a w u * Y w u := by simp only [H, mul_sub]
    simp_rw [he]
    rw [intervalIntegral.integral_sub (f := fun u => a w u * Y w t)
      (g := fun u => a w u * Y w u)
      ((haw.mul continuous_const).intervalIntegrable s t) ((haw.mul hw).intervalIntegrable s t),
      intervalIntegral.integral_mul_const, hI w]
    ring
  simp_rw [hpoint]
  have hStartInt : Integrable (fun w => A w s * (Y w t - Y w s)) P := by
    apply Integrable.of_bound (hAs.mul (hYt.sub hYs)).aestronglyMeasurable (E * (C + C))
    filter_upwards [hAb, hYb] with w hb hw
    change ‖A w s * (Y w t - Y w s)‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul hb
      ((norm_sub_le _ _).trans (add_le_add (hw t ⟨hst, le_rfl⟩) (hw s ⟨le_rfl, hst⟩)))
      (norm_nonneg _) ((norm_nonneg _).trans hb)
  have hEndInt : Integrable (fun w => ∫ u in s..t, H w u) P := by
    have hCont := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ := volume) (f := H) hH s t
    apply Integrable.of_bound hCont.aestronglyMeasurable (D * (C + C) * |t - s|)
    filter_upwards [hHb] with w hb
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    rw [uIoc_of_le hst]
    exact fun u hu => hb u ⟨hu.1.le, hu.2⟩
  rw [integral_add hStartInt hEndInt, hStart, zero_add]
  simp_rw [intervalIntegral.integral_of_le hst]
  have h_prod : Integrable (uncurry H) (P.prod (volume.restrict (Ioc s t))) := by
    apply Integrable.of_bound hH.aestronglyMeasurable (D * (C + C))
    apply (Measure.ae_prod_iff_ae_ae
      (p := fun z => ‖uncurry H z‖ ≤ D * (C + C))
      (measurableSet_le hH.measurable.norm measurable_const)).2
    filter_upwards [hHb] with w hw
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    exact hw u ⟨hu.1.le, hu.2⟩
  rw [integral_integral_swap h_prod]
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  exact hDuring u ⟨hu.1.le, hu.2⟩

private theorem integral_dynkin_mul_factor
    {Ω : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω] [BorelSpace Ω]
    [SecondCountableTopology Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {s t : ℝ} (hst : s ≤ t)
    {Y L a A : Ω → ℝ → ℝ}
    (hY : Continuous (uncurry Y)) (hL : Continuous (uncurry L)) (ha : Continuous (uncurry a))
    (hAs : Continuous (fun w => A w s))
    (hA : ∀ w u, HasDerivAt (A w) (a w u) u)
    {C K D E : ℝ} (hK : 0 ≤ K) (hD : 0 ≤ D)
    (hYb : ∀ᵐ w ∂P, ∀ u ∈ Icc s t, ‖Y w u‖ ≤ C)
    (hLb : ∀ᵐ w ∂P, ∀ u ∈ Icc s t, ‖L w u‖ ≤ K)
    (hab : ∀ᵐ w ∂P, ∀ u ∈ Icc s t, ‖a w u‖ ≤ D)
    (hAb : ∀ᵐ w ∂P, ‖A w s‖ ≤ E)
    (hStart : (∫ w, A w s * (Y w t - Y w s - ∫ u in s..t, L w u) ∂P) = 0)
    (hDuring : ∀ u ∈ Icc s t,
      (∫ w, a w u * (Y w t - Y w u - ∫ v in u..t, L w v) ∂P) = 0) :
    (∫ w, (A w t * Y w t - A w s * Y w s -
      ∫ u in s..t, a w u * Y w u + A w u * L w u) ∂P) = 0 := by
  let J (w : Ω) (u : ℝ) := ∫ v in s..u, L w v
  let M (w : Ω) (u : ℝ) := Y w u - J w u
  have hLc (w : Ω) : Continuous (L w) := hL.comp (continuous_const.prodMk continuous_id)
  have hJ : Continuous (uncurry J) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (μ := volume) (a₀ := s)
      (f := fun (wu : Ω × ℝ) v => L wu.1 v)
      (hL.comp (continuous_fst.fst.prodMk continuous_snd)) continuous_snd
  have hM : Continuous (uncurry M) := hY.sub hJ
  have hdiff (w : Ω) (u : ℝ) : M w t - M w u = Y w t - Y w u - ∫ v in u..t, L w v := by
    have hi : IntervalIntegrable (L w) volume s u := (hLc w).intervalIntegrable s u
    have hj : IntervalIntegrable (L w) volume u t := (hLc w).intervalIntegrable u t
    have he : J w u + (∫ v in u..t, L w v) = J w t :=
      intervalIntegral.integral_add_adjacent_intervals hi hj
    dsimp only [M]
    linarith only [he]
  have hMb : ∀ᵐ w ∂P, ∀ u ∈ Icc s t, ‖M w u‖ ≤ C + K * (t - s) := by
    filter_upwards [hYb, hLb] with w hy hl u hu
    have hj : ‖J w u‖ ≤ K * |u - s| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      rw [uIoc_of_le hu.1]
      exact fun v hv => hl v ⟨hv.1.le, hv.2.trans hu.2⟩
    rw [abs_of_nonneg (sub_nonneg.mpr hu.1)] at hj
    exact (norm_sub_le _ _).trans (add_le_add (hy u hu) (hj.trans
      (mul_le_mul_of_nonneg_left (sub_le_sub_right hu.2 s) hK)))
  have hCore := integral_martingale_mul_factor hst hM ha hAs hA hD hMb hab hAb
    (by simpa only [hdiff] using hStart) (fun u hu => by simpa only [hdiff] using hDuring u hu)
  have hpoint (w : Ω) :
      A w t * M w t - A w s * M w s - (∫ u in s..t, a w u * M w u) =
        A w t * Y w t - A w s * Y w s -
          ∫ u in s..t, a w u * Y w u + A w u * L w u := by
    have hAc : Continuous (A w) := continuous_iff_continuousAt.2
      fun u => (hA w u).continuousAt
    have hJc : Continuous (J w) := hJ.comp (continuous_const.prodMk continuous_id)
    have hac : Continuous (a w) := ha.comp (continuous_const.prodMk continuous_id)
    have hYc : Continuous (Y w) := hY.comp (continuous_const.prodMk continuous_id)
    have hJs : J w s = 0 := intervalIntegral.integral_same
    have hJd (u : ℝ) : HasDerivAt (J w) (L w u) u :=
      ((hLc w).integral_hasStrictDerivAt s u).hasDerivAt
    have hProd : (∫ u in s..t, a w u * J w u + A w u * L w u) = A w t * J w t := by
      have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun u => A w u * J w u)
        (f' := fun u => a w u * J w u + A w u * L w u)
        (fun u _ => (hA w u).mul (hJd u))
        (((hac.mul hJc).add (hAc.mul (hLc w))).intervalIntegrable s t)
      rwa [hJs, mul_zero, sub_zero] at he
    have hIY : IntervalIntegrable (fun u => a w u * Y w u) volume s t :=
      (hac.mul hYc).intervalIntegrable _ _
    have hIJ : IntervalIntegrable (fun u => a w u * J w u) volume s t :=
      (hac.mul hJc).intervalIntegrable _ _
    have hIL : IntervalIntegrable (fun u => A w u * L w u) volume s t :=
      (hAc.mul (hLc w)).intervalIntegrable _ _
    rw [intervalIntegral.integral_add hIJ hIL] at hProd
    simp only [M, hJs, sub_zero, mul_sub]
    rw [intervalIntegral.integral_sub hIY hIJ, intervalIntegral.integral_add hIY hIL, ← hProd]
    ring
  simpa only [hpoint] using hCore

/-- Source: audiffren_pardoux2013, eq. (1.1), Thm 1. -/
theorem martingale_exp_integral_factor
    {K : ℕ} {P : Measure C(ℝ≥0, Fin (K + 1) → ℝ)} [IsProbabilityMeasure P]
    (hmem : ∀ᵐ w ∂P, ∀ t : ℝ≥0, w t ∈ loadSimplex K)
    {g Lg ψ : (Fin (K + 1) → ℝ) → ℝ}
    (hg : Continuous g) (hLg : Continuous Lg) (hψ : Continuous ψ)
    (hmart : ∀ (s t : ℝ≥0), s ≤ t → ∀ (m : ℕ) (r : Fin m → ℝ≥0), (∀ j, r j ≤ s) →
      ∀ h : (Fin m → Fin (K + 1) → ℝ) →ᵇ ℝ,
        (∫ w, (g (w t) - g (w s) - ∫ u in (s : ℝ)..t, Lg (w u.toNNReal)) *
          h (fun j => w (r j)) ∂P) = 0)
    (s t : ℝ≥0) (hst : s ≤ t) (m : ℕ) (r : Fin m → ℝ≥0) (hr : ∀ j, r j ≤ s)
    (h : (Fin m → Fin (K + 1) → ℝ) →ᵇ ℝ) :
    let B (v : ℝ≥0) (w : C(ℝ≥0, Fin (K + 1) → ℝ)) : ℝ :=
      Real.exp (∫ u in (0 : ℝ)..(v : ℝ), ψ (w u.toNNReal))
    (∫ w, (B t w * g (w t) - B s w * g (w s) -
      ∫ u in (s : ℝ)..t, B u.toNNReal w *
        (ψ (w u.toNNReal) * g (w u.toNNReal) + Lg (w u.toNNReal))) *
      h (fun j => w (r j)) ∂P) = 0 := by
  intro B
  let Ω := C(ℝ≥0, Fin (K + 1) → ℝ)
  let X (w : Ω) (u : ℝ) : Fin (K + 1) → ℝ := clampVec (w u.toNNReal)
  have hX : Continuous (uncurry X) := continuous_clampVec.comp
    (continuous_eval.comp (continuous_fst.prodMk (continuous_real_toNNReal.comp continuous_snd)))
  let H (w : Ω) : ℝ := h (fun j => w (r j))
  have hHc : Continuous H := h.continuous.comp (continuous_pi fun j => continuous_eval_const _)
  have hHb (w : Ω) : ‖H w‖ ≤ ‖h‖ := h.norm_coe_le_norm _
  let J (w : Ω) (u : ℝ) : ℝ := ∫ v in (0 : ℝ)..u, ψ (X w v)
  let A (w : Ω) (u : ℝ) : ℝ := Real.exp (J w u) * H (clampTruncPath K s w)
  let a (w : Ω) (u : ℝ) : ℝ := ψ (X w u) * A w u
  let Y (w : Ω) (u : ℝ) : ℝ := g (X w u)
  let L (w : Ω) (u : ℝ) : ℝ := Lg (X w u)
  have hJ : Continuous (uncurry J) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (μ := volume) (a₀ := 0)
      (f := fun (wu : Ω × ℝ) v => ψ (X wu.1 v))
      (hψ.comp (hX.comp (continuous_fst.fst.prodMk continuous_snd))) continuous_snd
  have hA : Continuous (uncurry A) :=
    (Real.continuous_exp.comp hJ).mul
      ((hHc.comp (continuous_clampTruncPath K s)).comp continuous_fst)
  have ha : Continuous (uncurry a) := (hψ.comp hX).mul hA
  have hAd (w : Ω) (u : ℝ) : HasDerivAt (A w) (a w u) u := by
    have hw : Continuous (fun v => ψ (X w v)) :=
      hψ.comp (hX.comp (continuous_const.prodMk continuous_id))
    have hj : HasDerivAt (J w) (ψ (X w u)) u := (hw.integral_hasStrictDerivAt 0 u).hasDerivAt
    exact (hj.exp.mul_const (H (clampTruncPath K s w))).congr_deriv (by dsimp [a, A]; ring)
  obtain ⟨Cg, hCg⟩ := isCompact_cube.exists_bound_of_continuousOn
    (hg.continuousOn (s := cube (Fin (K + 1))))
  obtain ⟨CL, hCL⟩ := isCompact_cube.exists_bound_of_continuousOn
    (hLg.continuousOn (s := cube (Fin (K + 1))))
  obtain ⟨Cψ, hCψ⟩ := isCompact_cube.exists_bound_of_continuousOn
    (hψ.continuousOn (s := cube (Fin (K + 1))))
  have hCL0 : 0 ≤ |CL| := abs_nonneg _
  have hCψ0 : 0 ≤ |Cψ| := abs_nonneg _
  have hAb (w : Ω) (u : ℝ) (hu : u ∈ Icc (s : ℝ) (t : ℝ)) :
      ‖A w u‖ ≤ Real.exp (|Cψ| * (t : ℝ)) * ‖h‖ := by
    have hu0 : 0 ≤ u := s.coe_nonneg.trans hu.1
    have hJb : |J w u| ≤ |Cψ| * u := by
      have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := u)
        (f := fun v => ψ (X w v)) (C := |Cψ|)
        (fun v _ => (hCψ _ (clampVec_mem _)).trans (le_abs_self Cψ))
      simpa only [J, Real.norm_eq_abs, sub_zero, abs_of_nonneg hu0] using this
    have hle : J w u ≤ |Cψ| * (t : ℝ) :=
      (le_abs_self _).trans (hJb.trans (mul_le_mul_of_nonneg_left hu.2 hCψ0))
    rw [show ‖A w u‖ = Real.exp (J w u) * ‖H (clampTruncPath K s w)‖ by
      simp only [A, norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]]
    exact mul_le_mul (Real.exp_le_exp.mpr hle) (hHb _) (norm_nonneg _) (Real.exp_pos _).le
  have hab (w : Ω) (u : ℝ) (hu : u ∈ Icc (s : ℝ) (t : ℝ)) :
      ‖a w u‖ ≤ |Cψ| * (Real.exp (|Cψ| * (t : ℝ)) * ‖h‖) := by
    rw [show ‖a w u‖ = ‖ψ (X w u)‖ * ‖A w u‖ by simp only [a, norm_mul]]
    exact mul_le_mul ((hCψ _ (clampVec_mem _)).trans (le_abs_self Cψ)) (hAb w u hu)
      (norm_nonneg _) hCψ0
  have hstop (u : ℝ) (hu : u ∈ Icc (s : ℝ) (t : ℝ)) (w : Ω) :
      A (clampTruncPath K u.toNNReal w) u = A w u ∧
        a (clampTruncPath K u.toNNReal w) u = a w u := by
    have hu0 : 0 ≤ u := s.coe_nonneg.trans hu.1
    have hsu : s ≤ u.toNNReal := by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hu0]; exact hu.1
    have hcut (v : ℝ) (hv : v ≤ u) : X (clampTruncPath K u.toNNReal w) v = X w v :=
      congrArg clampVec (congrArg w (min_eq_left (Real.toNNReal_le_toNNReal hv)))
    have hS : H (clampTruncPath K s (clampTruncPath K u.toNNReal w)) = H (clampTruncPath K s w) :=
      congrArg H (clampTruncPath_of_le K hsu w)
    have hI : J (clampTruncPath K u.toNNReal w) u = J w u := by
      refine intervalIntegral.integral_congr fun v hv => ?_
      rw [uIcc_of_le hu0] at hv
      exact congrArg ψ (hcut v hv.2)
    have hEq : A (clampTruncPath K u.toNNReal w) u = A w u := by simp only [A, hS, hI]
    exact ⟨hEq, by simp only [a, hEq, hcut u le_rfl]⟩
  have htest (u : ℝ) (hu : u ∈ Icc (s : ℝ) (t : ℝ)) (F : Ω → ℝ)
      (hF : Measurable F) (b : ℝ) (hb : ∀ w, |F w| ≤ b)
      (hFstop : ∀ w, F (clampTruncPath K u.toNNReal w) = F w) :
      (∫ w, F w * (Y w t - Y w u - ∫ v in u..(t : ℝ), L w v) ∂P) = 0 := by
    have hu0 : 0 ≤ u := s.coe_nonneg.trans hu.1
    have hut : u.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.mpr hu.2
    let Du (w : Ω) : ℝ := g (w t) - g (w u.toNNReal) -
      ∫ v in (u.toNNReal : ℝ)..(t : ℝ), Lg (w v.toNNReal)
    have hDuC : Continuous Du := by
      have hIntC : Continuous fun w : Ω => ∫ v in (u.toNNReal : ℝ)..(t : ℝ), Lg (w v.toNNReal) :=
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (f := fun (w : Ω) (v : ℝ) => Lg (w v.toNNReal))
          (hLg.comp (continuous_eval.comp
            (continuous_fst.prodMk (continuous_real_toNNReal.comp continuous_snd)))) _ _
      exact ((hg.comp (continuous_eval_const t)).sub
        (hg.comp (continuous_eval_const u.toNNReal))).sub hIntC
    have hDuI : Integrable Du P := by
      refine Integrable.of_bound hDuC.aestronglyMeasurable
        (|Cg| + |Cg| + |CL| * |(t : ℝ) - (u.toNNReal : ℝ)|) ?_
      filter_upwards [hmem] with w hw
      refine (norm_sub_le _ _).trans (add_le_add
        ((norm_sub_le _ _).trans (add_le_add
          ((hCg _ (loadSimplex_subset_cube K (hw t))).trans (le_abs_self Cg))
          ((hCg _ (loadSimplex_subset_cube K (hw _))).trans (le_abs_self Cg))))
        (intervalIntegral.norm_integral_le_of_norm_le_const fun v _ =>
          (hCL _ (loadSimplex_subset_cube K (hw _))).trans (le_abs_self CL)))
    have hcyl := integral_mul_clampTruncPath_eq_zero_of_cylinders hDuI
      (hmem.mono fun w hw v => loadSimplex_subset_cube K (hw v)) u.toNNReal
      (hmart u.toNNReal t hut) F hF b hb
    simp_rw [hFstop] at hcyl
    refine (integral_congr_ae ?_).trans hcyl
    filter_upwards [hmem] with w hw
    have hcut (v : ℝ) : X w v = w v.toNNReal := clampVec_of_mem (loadSimplex_subset_cube K (hw _))
    simp only [Y, L, Du, hcut, Real.toNNReal_coe, Real.coe_toNNReal u hu0, mul_comm]
  have hCore := integral_dynkin_mul_factor
    (P := P) (s := (s : ℝ)) (t := (t : ℝ)) (Y := Y) (L := L) (a := a) (A := A)
    (show (s : ℝ) ≤ t from hst)
    (hg.comp hX) (hLg.comp hX) ha
    (hA.comp (continuous_id.prodMk continuous_const)) hAd hCL0
    (mul_nonneg hCψ0 (mul_nonneg (Real.exp_pos _).le (norm_nonneg _)))
    (ae_of_all _ fun w u _ => (hCg _ (clampVec_mem _)).trans (le_abs_self Cg))
    (ae_of_all _ fun w u _ => (hCL _ (clampVec_mem _)).trans (le_abs_self CL))
    (ae_of_all _ hab)
    (ae_of_all _ fun w => hAb w s ⟨le_rfl, hst⟩)
    (htest s ⟨le_rfl, hst⟩ (fun w => A w s)
      (hA.comp (continuous_id.prodMk continuous_const)).measurable _
      (fun w => by simpa only [Real.norm_eq_abs] using hAb w s ⟨le_rfl, hst⟩)
      (fun w => (hstop s ⟨le_rfl, hst⟩ w).1))
    (fun u hu => htest u hu (fun w => a w u)
      (ha.comp (continuous_id.prodMk continuous_const)).measurable _
      (fun w => by simpa only [Real.norm_eq_abs] using hab w u hu)
      (fun w => (hstop u hu w).2))
  refine (integral_congr_ae ?_).trans hCore
  filter_upwards [hmem] with w hw
  have hcut (v : ℝ) : X w v = w v.toNNReal := clampVec_of_mem (loadSimplex_subset_cube K (hw _))
  have hHs : H (clampTruncPath K s w) = H w := by
    simp only [H]
    congr 1
    funext j
    exact congrArg w (min_eq_left (hr j))
  have hAe (u : ℝ) (hu : 0 ≤ u) : A w u = B u.toNNReal w * H w := by
    simp only [A, B, J, hcut, hHs, Real.coe_toNNReal u hu]
  have hAt : A w t = B t w * H w := by
    simpa only [Real.toNNReal_coe] using hAe t t.coe_nonneg
  have hAs : A w s = B s w * H w := by
    simpa only [Real.toNNReal_coe] using hAe s s.coe_nonneg
  have hInt : (∫ u in (s : ℝ)..t, a w u * Y w u + A w u * L w u) =
      (∫ u in (s : ℝ)..t, B u.toNNReal w *
        (ψ (w u.toNNReal) * g (w u.toNNReal) + Lg (w u.toNNReal))) * H w := by
    rw [← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le (show (s : ℝ) ≤ t from hst)] at hu
    have hu0 : 0 ≤ u := s.coe_nonneg.trans hu.1
    simp only [a, Y, L, hcut, hAe u hu0]
    ring
  rw [hInt, hAt, hAs]
  simp only [Y, hcut, Real.toNNReal_coe, H]
  ring

end StoppedTestsAndIntegralFactor

section MomentBounds

private noncomputable def secondLoadPoly (K : ℕ) : MvPolynomial (Fin (K + 1)) ℝ :=
  ∑ k : Fin (K + 1), MvPolynomial.C ((k.val : ℝ) ^ 2) * MvPolynomial.X k

private theorem eval_secondLoadPoly (K : ℕ) (x : Fin (K + 1) → ℝ) :
    MvPolynomial.eval x (secondLoadPoly K) = secondLoadFin K x := by
  simp [secondLoadPoly, secondLoadFin]

private theorem pderiv_secondLoadPoly (K : ℕ) (g : Fin (K + 1)) :
    MvPolynomial.pderiv g (secondLoadPoly K) = MvPolynomial.C ((g.val : ℝ) ^ 2) := by
  unfold secondLoadPoly
  rw [map_sum, Finset.sum_eq_single g]
  · rw [pderiv_C_mul, pderiv_X_self, mul_one]
  · intro j _ hj; rw [pderiv_C_mul, pderiv_X_of_ne hj, mul_zero]
  · intro hg; exact absurd (Finset.mem_univ g) hg

private theorem eval_apTruncatedGenerator_secondLoadPoly_le {K : ℕ} {α lam : ℝ}
    (hα : 0 ≤ α) (hlam : 0 ≤ lam) {x : Fin (K + 1) → ℝ} (hx : x ∈ loadSimplex K) :
    MvPolynomial.eval x (apTruncatedGenerator K α lam (secondLoadPoly K)) ≤
      lam * (2 * meanLoadFin K x + 1) := by
  have hp2 (g j : Fin (K + 1)) :
      MvPolynomial.pderiv g (MvPolynomial.pderiv j (secondLoadPoly K)) = 0 := by
    rw [pderiv_secondLoadPoly, pderiv_C]
  unfold apTruncatedGenerator simplexDiffusionOp
  rw [map_add, map_sum, map_sum]
  have hsec : (∑ g : Fin (K + 1), MvPolynomial.eval x
      (∑ j : Fin (K + 1),
        MvPolynomial.X g * (MvPolynomial.C (if g = j then (1 : ℝ) else 0) - MvPolynomial.X j) *
          MvPolynomial.pderiv g (MvPolynomial.pderiv j (secondLoadPoly K)))) = 0 := by
    refine Finset.sum_eq_zero fun g _ => ?_
    rw [map_sum]
    exact Finset.sum_eq_zero fun j _ => by rw [hp2, mul_zero, map_zero]
  rw [hsec, zero_add]
  simp_rw [map_mul, pderiv_secondLoadPoly, eval_C, eval_apTruncatedDrift, sub_mul, add_mul,
    sum_sub_distrib, sum_add_distrib]
  have hsel : (∑ g : Fin (K + 1),
      α * ((∑ j : Fin (K + 1), (j.val : ℝ) * x j) - (g.val : ℝ)) * x g * (g.val : ℝ) ^ 2) ≤ 0 := by
    have hsplit (g : Fin (K + 1)) :
        α * ((∑ j : Fin (K + 1), (j.val : ℝ) * x j) - (g.val : ℝ)) * x g * (g.val : ℝ) ^ 2 =
          α * meanLoadFin K x * ((g.val : ℝ) ^ 2 * x g) - α * ((g.val : ℝ) ^ 3 * x g) := by
      unfold meanLoadFin; ring
    simp_rw [hsplit, sum_sub_distrib, ← mul_sum]
    have hle := fin_mean_mul_second_le_third hx.1 hx.2
    change α * meanLoadFin K x * secondLoadFin K x -
      α * ∑ g : Fin (K + 1), (g.val : ℝ) ^ 3 * x g ≤ 0
    have hmul := mul_le_mul_of_nonneg_left hle hα
    unfold meanLoadFin secondLoadFin
    linarith
  have hmut :
      (∑ g : Fin (K + 1),
        (if h : 0 < g.val then lam * x ⟨g.val - 1, by omega⟩ else 0) * (g.val : ℝ) ^ 2) -
      (∑ g : Fin (K + 1),
        (if g.val < K then lam * x g else 0) * (g.val : ℝ) ^ 2) ≤
      lam * (2 * meanLoadFin K x + 1) := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
    simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, zero_mul, zero_add, Fin.val_succ,
      Nat.add_one_sub_one, Nat.zero_lt_succ, Fin.val_last, ↓reduceIte, add_zero]
    rw [← sum_sub_distrib]
    have hterm (i : Fin K) :
        lam * x ⟨i.val, by omega⟩ * (((i.val + 1 : ℕ) : ℝ)) ^ 2 -
          (if i.val < K then lam * x i.castSucc else 0) * (i.val : ℝ) ^ 2 =
        lam * ((2 * (i.val : ℝ) + 1) * x i.castSucc) := by
      simp only [i.is_lt, ↓reduceIte, Nat.cast_add, Nat.cast_one]
      have hcast : (⟨i.val, by omega⟩ : Fin (K + 1)) = i.castSucc := rfl
      rw [hcast]; ring
    simp_rw [Fin.val_castSucc, hterm, ← mul_sum]
    have hsum : (∑ i : Fin K, (2 * (i.val : ℝ) + 1) * x i.castSucc) ≤
        2 * meanLoadFin K x + 1 := by
      have hfull : (∑ g : Fin (K + 1), (2 * (g.val : ℝ) + 1) * x g) =
          2 * meanLoadFin K x + 1 := by
        have ht (g : Fin (K + 1)) :
            (2 * (g.val : ℝ) + 1) * x g = 2 * ((g.val : ℝ) * x g) + x g := by ring
        simp_rw [ht, sum_add_distrib, ← mul_sum, hx.2]
        rfl
      rw [← hfull, Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc]
      have hlast : 0 ≤ (2 * ((Fin.last K).val : ℝ) + 1) * x (Fin.last K) :=
        mul_nonneg (by positivity) (hx.1 _)
      linarith
    exact mul_le_mul_of_nonneg_left hsum hlam
  linarith

private theorem apTruncated_meanLoad_bound
    {K : ℕ} {α lam : ℝ} (hα : 0 ≤ α) (hlam : 0 ≤ lam)
    {y : Fin (K + 1) → ℝ} {Pα : Measure C(ℝ≥0, Fin (K + 1) → ℝ)}
    (hPα : IsAPTruncatedDiffusionLaw K α lam y Pα) (u : ℝ≥0) :
    (∫ w, meanLoadFin K (w u) ∂Pα) ≤ meanLoadFin K y + lam * (u : ℝ) := by
  let _ := hPα.isProbabilityMeasure
  let Ω := C(ℝ≥0, Fin (K + 1) → ℝ)
  have hm := hPα.martingale (meanLoadPoly K) 0 u zero_le 0 Fin.elim0 (fun j => Fin.elim0 j)
    (BoundedContinuousFunction.const _ 1)
  simp only [BoundedContinuousFunction.const_apply, mul_one, NNReal.coe_zero,
    eval_meanLoadPoly] at hm
  change (∫ w, (meanLoadFin K (w u) - meanLoadFin K (w 0) -
    ∫ v in (0 : ℝ)..(u : ℝ), MvPolynomial.eval (w v.toNNReal)
      (apTruncatedGenerator K α lam (meanLoadPoly K))) ∂Pα) = 0 at hm
  have hi1 : Integrable (fun w : Ω => meanLoadFin K (w u)) Pα := by
    refine Integrable.of_bound
      ((continuous_meanLoadFin K).comp (continuous_eval_const u)).aestronglyMeasurable
      (K : ℝ) ?_
    filter_upwards [hPα.mem_ae] with w hw
    rw [Real.norm_eq_abs, abs_of_nonneg (meanLoadFin_nonneg (hw u))]
    exact meanLoadFin_le (hw u)
  have hi0 : Integrable (fun w : Ω => meanLoadFin K (w 0)) Pα := by
    refine Integrable.of_bound
      ((continuous_meanLoadFin K).comp (continuous_eval_const 0)).aestronglyMeasurable
      (K : ℝ) ?_
    filter_upwards [hPα.mem_ae] with w hw
    rw [Real.norm_eq_abs, abs_of_nonneg (meanLoadFin_nonneg (hw 0))]
    exact meanLoadFin_le (hw 0)
  obtain ⟨B1, hB1⟩ := (isCompact_loadSimplex K).exists_bound_of_continuousOn
    (MvPolynomial.continuous_eval (apTruncatedGenerator K α lam (meanLoadPoly K))).continuousOn
  have hiJ : Integrable (fun w : Ω => ∫ v in (0 : ℝ)..(u : ℝ),
      MvPolynomial.eval (w v.toNNReal) (apTruncatedGenerator K α lam (meanLoadPoly K))) Pα := by
    have hJc : Continuous fun w : Ω => ∫ v in (0 : ℝ)..(u : ℝ),
        MvPolynomial.eval (w v.toNNReal) (apTruncatedGenerator K α lam (meanLoadPoly K)) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun (w : Ω) (v : ℝ) =>
          MvPolynomial.eval (w v.toNNReal) (apTruncatedGenerator K α lam (meanLoadPoly K)))
        ((MvPolynomial.continuous_eval _).comp (continuous_eval.comp
          (continuous_fst.prodMk (continuous_real_toNNReal.comp continuous_snd)))) _ _
    refine Integrable.of_bound hJc.aestronglyMeasurable (|B1| * |(u : ℝ) - 0|) ?_
    filter_upwards [hPα.mem_ae] with w hw
    exact intervalIntegral.norm_integral_le_of_norm_le_const fun v _ =>
      (hB1 _ (hw _)).trans (le_abs_self B1)
  have hi10 : Integrable (fun w : Ω => meanLoadFin K (w u) - meanLoadFin K (w 0)) Pα :=
    hi1.sub hi0
  rw [integral_sub hi10 hiJ, integral_sub hi1 hi0] at hm
  have hstart : (∫ w, meanLoadFin K (w 0) ∂Pα) = meanLoadFin K y := by
    calc (∫ w, meanLoadFin K (w 0) ∂Pα)
        = ∫ _w, meanLoadFin K y ∂Pα :=
          integral_congr_ae (hPα.start_ae.mono fun w hw => by dsimp only; rw [hw])
      _ = meanLoadFin K y := by simp
  have hJle : (∫ w, (∫ v in (0 : ℝ)..(u : ℝ),
      MvPolynomial.eval (w v.toNNReal) (apTruncatedGenerator K α lam (meanLoadPoly K))) ∂Pα) ≤
      lam * (u : ℝ) := by
    calc _ ≤ ∫ _w, lam * (u : ℝ) ∂Pα := by
          refine integral_mono_ae hiJ (integrable_const _) ?_
          filter_upwards [hPα.mem_ae] with w hw
          calc (∫ v in (0 : ℝ)..(u : ℝ),
                MvPolynomial.eval (w v.toNNReal) (apTruncatedGenerator K α lam (meanLoadPoly K)))
              ≤ ∫ _v in (0 : ℝ)..(u : ℝ), lam := by
                refine intervalIntegral.integral_mono_on u.coe_nonneg
                  (((MvPolynomial.continuous_eval _).comp
                    (w.continuous.comp continuous_real_toNNReal)).intervalIntegrable _ _)
                  intervalIntegrable_const fun v _ => ?_
                rw [eval_apTruncatedGenerator_meanLoadPoly K α lam (hw _).2]
                have hv0 : 0 ≤ loadVarianceFin K (w v.toNNReal) := loadVarianceFin_nonneg (hw _)
                have hxK : 0 ≤ w v.toNNReal (Fin.last K) := (hw _).1 (Fin.last K)
                nlinarith
            _ = lam * (u : ℝ) := by simp [mul_comm]
      _ = lam * (u : ℝ) := by simp
  linarith

/-- Source: audiffren_pardoux2013, eq. (1.1), Thm 1. -/
theorem apTruncated_meanLoad_secondLoad_bounds
    {K : ℕ} {α lam : ℝ} (hα : 0 ≤ α) (hlam : 0 ≤ lam)
    {y : Fin (K + 1) → ℝ} (hy : y ∈ loadSimplex K)
    {Pα : Measure C(ℝ≥0, Fin (K + 1) → ℝ)}
    (hPα : IsAPTruncatedDiffusionLaw K α lam y Pα) (t : ℝ≥0) :
    (∫ w, meanLoadFin K (w t) ∂Pα) ≤ meanLoadFin K y + lam * (t : ℝ) ∧
    (∫ w, secondLoadFin K (w t) ∂Pα) ≤
      secondLoadFin K y + (2 * lam * meanLoadFin K y + lam) * (t : ℝ) +
        lam ^ 2 * (t : ℝ) ^ 2 := by
  let _ := hPα.isProbabilityMeasure
  let Ω := C(ℝ≥0, Fin (K + 1) → ℝ)
  have _ := hy
  refine ⟨apTruncated_meanLoad_bound hα hlam hPα t, ?_⟩
  have hm2 := hPα.martingale (secondLoadPoly K) 0 t zero_le 0 Fin.elim0 (fun j => Fin.elim0 j)
    (BoundedContinuousFunction.const _ 1)
  simp only [BoundedContinuousFunction.const_apply, mul_one, NNReal.coe_zero,
    eval_secondLoadPoly] at hm2
  have hi2 : Integrable (fun w : Ω => secondLoadFin K (w t)) Pα := by
    obtain ⟨B2, hB2⟩ := (isCompact_loadSimplex K).exists_bound_of_continuousOn
      (continuous_secondLoadFin K).continuousOn
    refine Integrable.of_bound
      ((continuous_secondLoadFin K).comp (continuous_eval_const t)).aestronglyMeasurable |B2| ?_
    filter_upwards [hPα.mem_ae] with w hw
    exact (hB2 _ (hw t)).trans (le_abs_self B2)
  have hi20 : Integrable (fun w : Ω => secondLoadFin K (w 0)) Pα := by
    obtain ⟨B2, hB2⟩ := (isCompact_loadSimplex K).exists_bound_of_continuousOn
      (continuous_secondLoadFin K).continuousOn
    refine Integrable.of_bound
      ((continuous_secondLoadFin K).comp (continuous_eval_const 0)).aestronglyMeasurable |B2| ?_
    filter_upwards [hPα.mem_ae] with w hw
    exact (hB2 _ (hw 0)).trans (le_abs_self B2)
  obtain ⟨BL2, hBL2⟩ := (isCompact_loadSimplex K).exists_bound_of_continuousOn
    (MvPolynomial.continuous_eval (apTruncatedGenerator K α lam (secondLoadPoly K))).continuousOn
  have hiJ2 : Integrable (fun w : Ω => ∫ v in (0 : ℝ)..(t : ℝ),
      MvPolynomial.eval (w v.toNNReal) (apTruncatedGenerator K α lam (secondLoadPoly K))) Pα := by
    have hJc : Continuous fun w : Ω => ∫ v in (0 : ℝ)..(t : ℝ),
        MvPolynomial.eval (w v.toNNReal) (apTruncatedGenerator K α lam (secondLoadPoly K)) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun (w : Ω) (v : ℝ) =>
          MvPolynomial.eval (w v.toNNReal) (apTruncatedGenerator K α lam (secondLoadPoly K)))
        ((MvPolynomial.continuous_eval _).comp (continuous_eval.comp
          (continuous_fst.prodMk (continuous_real_toNNReal.comp continuous_snd)))) _ _
    refine Integrable.of_bound hJc.aestronglyMeasurable (|BL2| * |(t : ℝ) - 0|) ?_
    filter_upwards [hPα.mem_ae] with w hw
    exact intervalIntegral.norm_integral_le_of_norm_le_const fun v _ =>
      (hBL2 _ (hw _)).trans (le_abs_self BL2)
  have hi2_0 : Integrable (fun w : Ω => secondLoadFin K (w t) - secondLoadFin K (w 0)) Pα :=
    hi2.sub hi20
  rw [integral_sub hi2_0 hiJ2, integral_sub hi2 hi20] at hm2
  have hstart2 : (∫ w, secondLoadFin K (w 0) ∂Pα) = secondLoadFin K y := by
    calc (∫ w, secondLoadFin K (w 0) ∂Pα)
        = ∫ _w, secondLoadFin K y ∂Pα :=
          integral_congr_ae (hPα.start_ae.mono fun w hw => by dsimp only; rw [hw])
      _ = secondLoadFin K y := by simp
  let F (w : Ω) (v : ℝ) : ℝ := lam * (2 * meanLoadFin K (clampVec (w v.toNNReal)) + 1)
  have hFc : Continuous (uncurry F) :=
    continuous_const.mul ((continuous_const.mul
      ((continuous_meanLoadFin K).comp (continuous_clampVec.comp (continuous_eval.comp
        (continuous_fst.prodMk (continuous_real_toNNReal.comp continuous_snd)))))).add
      continuous_const)
  obtain ⟨BF, hBF⟩ := isCompact_cube.exists_bound_of_continuousOn
    (continuous_const.mul ((continuous_const.mul (continuous_meanLoadFin K)).add
      continuous_const)).continuousOn
  have hFprod : Integrable (uncurry F) (Pα.prod (volume.restrict (Ioc (0 : ℝ) (t : ℝ)))) :=
    Integrable.of_bound hFc.aestronglyMeasurable |BF|
      (ae_of_all _ fun p => (hBF _ (clampVec_mem _)).trans (le_abs_self BF))
  have hFInt : Integrable (fun w : Ω => ∫ v in (0 : ℝ)..(t : ℝ), F w v) Pα := by
    have hJc : Continuous fun w : Ω => ∫ v in (0 : ℝ)..(t : ℝ), F w v :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := F) hFc (0 : ℝ) (t : ℝ)
    refine Integrable.of_bound hJc.aestronglyMeasurable (|BF| * |(t : ℝ) - 0|) (ae_of_all _ fun w =>
      intervalIntegral.norm_integral_le_of_norm_le_const fun v _ =>
        (hBF _ (clampVec_mem _)).trans (le_abs_self BF))
  have hFswap : (∫ w, (∫ v in (0 : ℝ)..(t : ℝ), F w v) ∂Pα) =
      ∫ v in (0 : ℝ)..(t : ℝ), (∫ w, F w v ∂Pα) := by
    simp_rw [intervalIntegral.integral_of_le t.coe_nonneg]
    exact integral_integral_swap hFprod
  have hFvInt : IntervalIntegrable (fun v : ℝ => ∫ w, F w v ∂Pα) volume (0 : ℝ) (t : ℝ) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le t.coe_nonneg]
    exact hFprod.integral_prod_right
  have hFveq (v : ℝ) (hv : 0 ≤ v) :
      (∫ w, F w v ∂Pα) ≤ 2 * lam * meanLoadFin K y + lam + 2 * lam ^ 2 * v := by
    have hcongr : (∫ w, F w v ∂Pα) =
        ∫ w, (2 * lam * meanLoadFin K (w v.toNNReal) + lam) ∂Pα := by
      refine integral_congr_ae (hPα.mem_ae.mono fun w hw => ?_)
      dsimp only [F]
      rw [clampVec_of_mem (loadSimplex_subset_cube K (hw v.toNNReal))]
      ring
    have hiM : Integrable (fun w : Ω => meanLoadFin K (w v.toNNReal)) Pα := by
      refine Integrable.of_bound
        ((continuous_meanLoadFin K).comp (continuous_eval_const v.toNNReal)).aestronglyMeasurable
        (K : ℝ) ?_
      filter_upwards [hPα.mem_ae] with w hw
      rw [Real.norm_eq_abs, abs_of_nonneg (meanLoadFin_nonneg (hw _))]
      exact meanLoadFin_le (hw _)
    rw [hcongr, integral_add (hiM.const_mul _) (integrable_const _), integral_const_mul,
      integral_const, probReal_univ, smul_eq_mul, one_mul]
    have h1v := apTruncated_meanLoad_bound hα hlam hPα v.toNNReal
    rw [Real.coe_toNNReal v hv] at h1v
    have h2lam : (0 : ℝ) ≤ 2 * lam := mul_nonneg (by norm_num) hlam
    have := mul_le_mul_of_nonneg_left h1v h2lam
    linarith
  have hlin : (∫ v in (0 : ℝ)..(t : ℝ),
      (2 * lam * meanLoadFin K y + lam + 2 * lam ^ 2 * v)) =
      (2 * lam * meanLoadFin K y + lam) * (t : ℝ) + lam ^ 2 * (t : ℝ) ^ 2 := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := (t : ℝ))
      (f := fun v : ℝ => (2 * lam * meanLoadFin K y + lam) * v + lam ^ 2 * v ^ 2)
      (f' := fun v : ℝ => 2 * lam * meanLoadFin K y + lam + 2 * lam ^ 2 * v)
      (fun v _ => by
        have hd1 := (hasDerivAt_id v).const_mul (2 * lam * meanLoadFin K y + lam)
        have hd2 := ((hasDerivAt_pow 2 v).const_mul (lam ^ 2))
        exact (hd1.add hd2).congr_deriv (by simp only [Nat.cast_ofNat]; ring))
      ((continuous_const.add (continuous_const.mul continuous_id)).intervalIntegrable _ _)
    rw [hftc]
    ring
  have hJ2le : (∫ w, (∫ v in (0 : ℝ)..(t : ℝ),
      MvPolynomial.eval (w v.toNNReal) (apTruncatedGenerator K α lam (secondLoadPoly K))) ∂Pα) ≤
      (2 * lam * meanLoadFin K y + lam) * (t : ℝ) + lam ^ 2 * (t : ℝ) ^ 2 := by
    have hstep1 : (∫ w, (∫ v in (0 : ℝ)..(t : ℝ),
        MvPolynomial.eval (w v.toNNReal) (apTruncatedGenerator K α lam (secondLoadPoly K))) ∂Pα) ≤
        ∫ w, (∫ v in (0 : ℝ)..(t : ℝ), F w v) ∂Pα := by
      refine integral_mono_ae hiJ2 hFInt ?_
      filter_upwards [hPα.mem_ae] with w hw
      refine intervalIntegral.integral_mono_on t.coe_nonneg
        (((MvPolynomial.continuous_eval _).comp
          (w.continuous.comp continuous_real_toNNReal)).intervalIntegrable _ _)
        ((hFc.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _) fun v _ => ?_
      dsimp only [F]
      rw [clampVec_of_mem (loadSimplex_subset_cube K (hw v.toNNReal))]
      exact eval_apTruncatedGenerator_secondLoadPoly_le hα hlam (hw v.toNNReal)
    refine hstep1.trans ?_
    rw [hFswap, ← hlin]
    refine intervalIntegral.integral_mono_on t.coe_nonneg hFvInt
      ((continuous_const.add (continuous_const.mul continuous_id)).intervalIntegrable _ _)
      fun v hv => hFveq v hv.1
  linarith

end MomentBounds

section TruncatedDawsonGirsanov

private theorem continuous_apTruncatedDG_uncurry (K : ℕ) (α lam : ℝ) :
    Continuous (fun wu : C(ℝ≥0, Fin (K + 1) → ℝ) × ℝ =>
      apTruncatedDG K α lam wu.2.toNNReal wu.1) := by
  let Ω := C(ℝ≥0, Fin (K + 1) → ℝ)
  have hX : Continuous (fun wu : Ω × ℝ => wu.1 wu.2.toNNReal) :=
    continuous_eval.comp (continuous_fst.prodMk (continuous_real_toNNReal.comp continuous_snd))
  have hM : Continuous (fun wu : Ω × ℝ => meanLoadFin K (wu.1 wu.2.toNNReal)) :=
    (continuous_meanLoadFin K).comp hX
  have hM0 : Continuous (fun wu : Ω × ℝ => meanLoadFin K (wu.1 0)) :=
    (continuous_meanLoadFin K).comp ((continuous_eval_const 0).comp continuous_fst)
  have hJ1 : Continuous (fun wu : Ω × ℝ =>
      ∫ u in (0 : ℝ)..(wu.2.toNNReal : ℝ), (1 - wu.1 u.toNNReal (Fin.last K))) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (μ := volume) (a₀ := 0)
      (f := fun (wu : Ω × ℝ) u => 1 - wu.1 u.toNNReal (Fin.last K))
      (continuous_const.sub ((continuous_apply (Fin.last K)).comp
        (hX.comp (continuous_fst.fst.prodMk continuous_snd))))
      ((NNReal.continuous_coe.comp continuous_real_toNNReal).comp continuous_snd)
  have hJ2 : Continuous (fun wu : Ω × ℝ =>
      ∫ u in (0 : ℝ)..(wu.2.toNNReal : ℝ), loadVarianceFin K (wu.1 u.toNNReal)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (μ := volume) (a₀ := 0)
      (f := fun (wu : Ω × ℝ) u => loadVarianceFin K (wu.1 u.toNNReal))
      ((continuous_loadVarianceFin K).comp (hX.comp (continuous_fst.fst.prodMk continuous_snd)))
      ((NNReal.continuous_coe.comp continuous_real_toNNReal).comp continuous_snd)
  unfold apTruncatedDG
  exact Real.continuous_exp.comp
    (((continuous_const.mul (hM.sub hM0)).add (continuous_const.mul hJ1)).sub
      (continuous_const.mul hJ2))

private theorem continuous_apTruncatedDG (K : ℕ) (α lam : ℝ) (T : ℝ≥0) :
    Continuous (apTruncatedDG K α lam T) := by
  have hc := (continuous_apTruncatedDG_uncurry K α lam).comp
    (continuous_id.prodMk (continuous_const (y := (T : ℝ))))
  simpa only [Function.comp_def, Real.toNNReal_coe, id_eq] using hc

private theorem apTruncatedDG_pos (K : ℕ) (α lam : ℝ) (T : ℝ≥0)
    (w : C(ℝ≥0, Fin (K + 1) → ℝ)) : 0 < apTruncatedDG K α lam T w :=
  Real.exp_pos _

private theorem apTruncatedDG_zero (K : ℕ) (α lam : ℝ) (w : C(ℝ≥0, Fin (K + 1) → ℝ)) :
    apTruncatedDG K α lam 0 w = 1 := by
  simp [apTruncatedDG]

private theorem apTruncatedDG_le {K : ℕ} {α lam : ℝ} (hα : 0 ≤ α) (hlam : 0 ≤ lam) (T : ℝ≥0)
    {w : C(ℝ≥0, Fin (K + 1) → ℝ)} (hw : ∀ t : ℝ≥0, w t ∈ loadSimplex K) :
    apTruncatedDG K α lam T w ≤ Real.exp ((α / 2) * (K : ℝ) + (α * lam / 2) * (T : ℝ)) := by
  unfold apTruncatedDG
  refine Real.exp_le_exp.mpr ?_
  have hMT : 0 ≤ meanLoadFin K (w T) := meanLoadFin_nonneg (hw T)
  have hM0 : meanLoadFin K (w 0) ≤ (K : ℝ) := meanLoadFin_le (hw 0)
  have h1 : -(α / 2) * (meanLoadFin K (w T) - meanLoadFin K (w 0)) ≤ (α / 2) * (K : ℝ) := by
    nlinarith
  have hJ1 : (∫ u in (0 : ℝ)..(T : ℝ), (1 - w u.toNNReal (Fin.last K))) ≤ (T : ℝ) := by
    calc (∫ u in (0 : ℝ)..(T : ℝ), (1 - w u.toNNReal (Fin.last K)))
        ≤ ∫ _u in (0 : ℝ)..(T : ℝ), (1 : ℝ) := by
          refine intervalIntegral.integral_mono_on T.coe_nonneg
            ((continuous_const.sub ((continuous_apply (Fin.last K)).comp
              (w.continuous.comp continuous_real_toNNReal))).intervalIntegrable _ _)
            intervalIntegrable_const fun u _ => by linarith [(hw u.toNNReal).1 (Fin.last K)]
      _ = (T : ℝ) := by simp
  have h2 : (α * lam / 2) * (∫ u in (0 : ℝ)..(T : ℝ), (1 - w u.toNNReal (Fin.last K))) ≤
      (α * lam / 2) * (T : ℝ) :=
    mul_le_mul_of_nonneg_left hJ1 (by positivity)
  have hJ2 : 0 ≤ ∫ u in (0 : ℝ)..(T : ℝ), loadVarianceFin K (w u.toNNReal) :=
    intervalIntegral.integral_nonneg T.coe_nonneg fun u _ => loadVarianceFin_nonneg (hw _)
  have h3 : 0 ≤ (α ^ 2 / 4) * (∫ u in (0 : ℝ)..(T : ℝ), loadVarianceFin K (w u.toNNReal)) :=
    mul_nonneg (by positivity) hJ2
  linarith

private theorem apTruncatedDG_weighted_martingale
    {K : ℕ} {α lam : ℝ} {y : Fin (K + 1) → ℝ} {P0 : Measure C(ℝ≥0, Fin (K + 1) → ℝ)}
    (hP0 : IsAPTruncatedDiffusionLaw K 0 lam y P0)
    (f : MvPolynomial (Fin (K + 1)) ℝ)
    (s t : ℝ≥0) (hst : s ≤ t) (m : ℕ) (r : Fin m → ℝ≥0) (hr : ∀ j, r j ≤ s)
    (h : (Fin m → Fin (K + 1) → ℝ) →ᵇ ℝ) :
    (∫ w, (apTruncatedDG K α lam t w * MvPolynomial.eval (w t) f -
      apTruncatedDG K α lam s w * MvPolynomial.eval (w s) f -
      ∫ u in (s : ℝ)..t, apTruncatedDG K α lam u.toNNReal w *
        MvPolynomial.eval (w u.toNNReal) (apTruncatedGenerator K α lam f)) *
      h (fun j => w (r j)) ∂P0) = 0 := by
  let _ := hP0.isProbabilityMeasure
  let φ : ℝ → ℝ := fun z => Real.exp (-(α / 2) * z)
  have hφ : ContDiff ℝ 2 φ := by unfold φ; fun_prop
  let g (x : Fin (K + 1) → ℝ) : ℝ :=
    Real.exp (-(α / 2) * meanLoadFin K x) * MvPolynomial.eval x f
  let ψ (x : Fin (K + 1) → ℝ) : ℝ :=
    (α * lam / 2) * (1 - x (Fin.last K)) - (α ^ 2 / 4) * loadVarianceFin K x
  let Lg (x : Fin (K + 1) → ℝ) : ℝ :=
    Real.exp (-(α / 2) * meanLoadFin K x) *
      (MvPolynomial.eval x (apTruncatedGenerator K α lam f) - ψ x * MvPolynomial.eval x f)
  have hg : Continuous g :=
    (Real.continuous_exp.comp (continuous_const.mul (continuous_meanLoadFin K))).mul
      (MvPolynomial.continuous_eval f)
  have hψ : Continuous ψ :=
    (continuous_const.mul (continuous_const.sub (continuous_apply (Fin.last K)))).sub
      (continuous_const.mul (continuous_loadVarianceFin K))
  have hLg : Continuous Lg :=
    (Real.continuous_exp.comp (continuous_const.mul (continuous_meanLoadFin K))).mul
      ((MvPolynomial.continuous_eval _).sub (hψ.mul (MvPolynomial.continuous_eval f)))
  have hmart : ∀ (s' t' : ℝ≥0), s' ≤ t' → ∀ (m' : ℕ) (r' : Fin m' → ℝ≥0), (∀ j, r' j ≤ s') →
      ∀ h' : (Fin m' → Fin (K + 1) → ℝ) →ᵇ ℝ,
        (∫ w, (g (w t') - g (w s') - ∫ u in (s' : ℝ)..t', Lg (w u.toNNReal)) *
          h' (fun j => w (r' j)) ∂P0) = 0 := by
    intro s' t' hst' m' r' hr' h'
    have hcm := martingale_comp_poly_mul hP0 (meanLoadPoly K) f hφ s' t' hst' m' r' hr' h'
    refine (integral_congr_ae ?_).trans hcm
    filter_upwards [hP0.mem_ae] with w hw
    congr 1
    have hI : (∫ u in (s' : ℝ)..t', Lg (w u.toNNReal)) =
        ∫ u in (s' : ℝ)..t',
          (φ (MvPolynomial.eval (w u.toNNReal) (meanLoadPoly K)) *
              MvPolynomial.eval (w u.toNNReal) (apTruncatedGenerator K 0 lam f) +
            deriv φ (MvPolynomial.eval (w u.toNNReal) (meanLoadPoly K)) *
              (MvPolynomial.eval (w u.toNNReal) f *
                  MvPolynomial.eval (w u.toNNReal) (apTruncatedGenerator K 0 lam (meanLoadPoly K)) +
                2 * ∑ a : Fin (K + 1), ∑ j : Fin (K + 1),
                  w u.toNNReal a * ((if a = j then (1 : ℝ) else 0) - w u.toNNReal j) *
                    MvPolynomial.eval (w u.toNNReal) (MvPolynomial.pderiv a (meanLoadPoly K)) *
                    MvPolynomial.eval (w u.toNNReal) (MvPolynomial.pderiv j f)) +
            deriv (deriv φ) (MvPolynomial.eval (w u.toNNReal) (meanLoadPoly K)) *
              (MvPolynomial.eval (w u.toNNReal) f *
                ∑ a : Fin (K + 1), ∑ j : Fin (K + 1),
                  w u.toNNReal a * ((if a = j then (1 : ℝ) else 0) - w u.toNNReal j) *
                    MvPolynomial.eval (w u.toNNReal) (MvPolynomial.pderiv a (meanLoadPoly K)) *
                    MvPolynomial.eval (w u.toNNReal)
                      (MvPolynomial.pderiv j (meanLoadPoly K)))) := by
      refine intervalIntegral.integral_congr fun u _ => ?_
      rw [apTruncated_exp_meanLoad_generator K α lam f (hw u.toNNReal)]
      dsimp only [Lg, ψ]; ring
    rw [hI]
    simp only [g, φ, eval_meanLoadPoly]
    rfl
  have hfac := martingale_exp_integral_factor hP0.mem_ae hg hLg hψ hmart s t hst m r hr h
  let c0 : ℝ := Real.exp ((α / 2) * meanLoadFin K y)
  have hscaled : (∫ w, c0 * ((Real.exp (∫ u in (0 : ℝ)..(t : ℝ), ψ (w u.toNNReal)) * g (w t) -
      Real.exp (∫ u in (0 : ℝ)..(s : ℝ), ψ (w u.toNNReal)) * g (w s) -
      ∫ u in (s : ℝ)..t, Real.exp (∫ v in (0 : ℝ)..(u.toNNReal : ℝ), ψ (w v.toNNReal)) *
        (ψ (w u.toNNReal) * g (w u.toNNReal) + Lg (w u.toNNReal))) *
      h (fun j => w (r j))) ∂P0) = 0 := by
    rw [integral_const_mul, hfac, mul_zero]
  refine (integral_congr_ae ?_).trans hscaled
  filter_upwards [hP0.start_ae] with w hw0
  have hfactor (v : ℝ≥0) :
      c0 * (Real.exp (∫ u in (0 : ℝ)..(v : ℝ), ψ (w u.toNNReal)) *
        Real.exp (-(α / 2) * meanLoadFin K (w v))) = apTruncatedDG K α lam v w := by
    have hi1 : IntervalIntegrable
        (fun u : ℝ => (α * lam / 2) * (1 - w u.toNNReal (Fin.last K))) volume (0 : ℝ) (v : ℝ) :=
      (continuous_const.mul (continuous_const.sub ((continuous_apply (Fin.last K)).comp
        (w.continuous.comp continuous_real_toNNReal)))).intervalIntegrable _ _
    have hi2 : IntervalIntegrable
        (fun u : ℝ => (α ^ 2 / 4) * loadVarianceFin K (w u.toNNReal)) volume (0 : ℝ) (v : ℝ) :=
      (continuous_const.mul ((continuous_loadVarianceFin K).comp
        (w.continuous.comp continuous_real_toNNReal))).intervalIntegrable _ _
    have hJ : (∫ u in (0 : ℝ)..(v : ℝ), ψ (w u.toNNReal)) =
        (α * lam / 2) * (∫ u in (0 : ℝ)..(v : ℝ), (1 - w u.toNNReal (Fin.last K))) -
        (α ^ 2 / 4) * (∫ u in (0 : ℝ)..(v : ℝ), loadVarianceFin K (w u.toNNReal)) := by
      dsimp only [ψ]
      rw [intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul]
    unfold apTruncatedDG
    dsimp only [c0]
    rw [← hw0, hJ, ← Real.exp_add, ← Real.exp_add]
    congr 1; ring
  have hI : c0 * (∫ u in (s : ℝ)..t,
      Real.exp (∫ v in (0 : ℝ)..(u.toNNReal : ℝ), ψ (w v.toNNReal)) *
        (ψ (w u.toNNReal) * g (w u.toNNReal) + Lg (w u.toNNReal))) =
      ∫ u in (s : ℝ)..t, apTruncatedDG K α lam u.toNNReal w *
        MvPolynomial.eval (w u.toNNReal) (apTruncatedGenerator K α lam f) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u _ => ?_
    have hcancel : ψ (w u.toNNReal) * g (w u.toNNReal) + Lg (w u.toNNReal) =
        Real.exp (-(α / 2) * meanLoadFin K (w u.toNNReal)) *
          MvPolynomial.eval (w u.toNNReal) (apTruncatedGenerator K α lam f) := by
      dsimp only [g, Lg]; ring
    rw [hcancel, ← mul_assoc, ← mul_assoc, mul_assoc c0, hfactor u.toNNReal]
  have ht' : c0 * (Real.exp (∫ u in (0 : ℝ)..(t : ℝ), ψ (w u.toNNReal)) * g (w t)) =
      apTruncatedDG K α lam t w * MvPolynomial.eval (w t) f := by
    dsimp only [g]; rw [← mul_assoc, ← mul_assoc, mul_assoc c0, hfactor t]
  have hs' : c0 * (Real.exp (∫ u in (0 : ℝ)..(s : ℝ), ψ (w u.toNNReal)) * g (w s)) =
      apTruncatedDG K α lam s w * MvPolynomial.eval (w s) f := by
    dsimp only [g]; rw [← mul_assoc, ← mul_assoc, mul_assoc c0, hfactor s]
  calc (apTruncatedDG K α lam t w * MvPolynomial.eval (w t) f -
          apTruncatedDG K α lam s w * MvPolynomial.eval (w s) f -
          ∫ u in (s : ℝ)..t, apTruncatedDG K α lam u.toNNReal w *
            MvPolynomial.eval (w u.toNNReal) (apTruncatedGenerator K α lam f)) *
          h (fun j => w (r j))
      = (c0 * (Real.exp (∫ u in (0 : ℝ)..(t : ℝ), ψ (w u.toNNReal)) * g (w t)) -
          c0 * (Real.exp (∫ u in (0 : ℝ)..(s : ℝ), ψ (w u.toNNReal)) * g (w s)) -
          c0 * (∫ u in (s : ℝ)..t,
            Real.exp (∫ v in (0 : ℝ)..(u.toNNReal : ℝ), ψ (w v.toNNReal)) *
              (ψ (w u.toNNReal) * g (w u.toNNReal) + Lg (w u.toNNReal)))) *
          h (fun j => w (r j)) := by rw [ht', hs', hI]
    _ = _ := by ring

private theorem apTruncatedGenerator_one (K : ℕ) (α lam : ℝ) :
    apTruncatedGenerator K α lam 1 = 0 := by
  unfold apTruncatedGenerator simplexDiffusionOp
  simp only [Derivation.map_one_eq_zero, map_zero, mul_zero, sum_const_zero, add_zero]

private theorem apTruncatedDG_martingale
    {K : ℕ} {α lam : ℝ} {y : Fin (K + 1) → ℝ} {P0 : Measure C(ℝ≥0, Fin (K + 1) → ℝ)}
    (hP0 : IsAPTruncatedDiffusionLaw K 0 lam y P0)
    (s t : ℝ≥0) (hst : s ≤ t) (m : ℕ) (r : Fin m → ℝ≥0) (hr : ∀ j, r j ≤ s)
    (h : (Fin m → Fin (K + 1) → ℝ) →ᵇ ℝ) :
    (∫ w, (apTruncatedDG K α lam t w - apTruncatedDG K α lam s w) *
      h (fun j => w (r j)) ∂P0) = 0 := by
  have hm := apTruncatedDG_weighted_martingale (α := α) hP0 1 s t hst m r hr h
  simpa only [map_one, mul_one, apTruncatedGenerator_one, map_zero, mul_zero,
    intervalIntegral.integral_zero, sub_zero] using hm

private theorem isProbabilityMeasure_apTruncatedDG_tilt
    {K : ℕ} {α lam : ℝ} (hα : 0 ≤ α) (hlam : 0 ≤ lam)
    {y : Fin (K + 1) → ℝ} {P0 : Measure C(ℝ≥0, Fin (K + 1) → ℝ)}
    (hP0 : IsAPTruncatedDiffusionLaw K 0 lam y P0) (T : ℝ≥0) :
    IsProbabilityMeasure
      (P0.withDensity (fun w => ENNReal.ofReal (apTruncatedDG K α lam T w))) := by
  let _ := hP0.isProbabilityMeasure
  have hInt : Integrable (apTruncatedDG K α lam T) P0 := by
    refine Integrable.of_bound (continuous_apTruncatedDG K α lam T).aestronglyMeasurable
      (Real.exp ((α / 2) * (K : ℝ) + (α * lam / 2) * (T : ℝ))) ?_
    filter_upwards [hP0.mem_ae] with w hw
    rw [Real.norm_eq_abs, abs_of_pos (apTruncatedDG_pos K α lam T w)]
    exact apTruncatedDG_le hα hlam T hw
  have hmean : (∫ w, apTruncatedDG K α lam T w ∂P0) = 1 := by
    have hm := apTruncatedDG_martingale (α := α) hP0 0 T zero_le 0 Fin.elim0
      (fun j => Fin.elim0 j) (BoundedContinuousFunction.const _ 1)
    simp only [BoundedContinuousFunction.const_apply, mul_one, apTruncatedDG_zero] at hm
    rw [integral_sub hInt (integrable_const 1), integral_const, probReal_univ, smul_eq_mul,
      one_mul] at hm
    linarith
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hInt (ae_of_all _ fun _ => (Real.exp_pos _).le),
    hmean, ENNReal.ofReal_one]

private theorem apTruncatedDG_tilt_projective
    {K : ℕ} {α lam : ℝ} (hα : 0 ≤ α) (hlam : 0 ≤ lam)
    {y : Fin (K + 1) → ℝ} {P0 : Measure C(ℝ≥0, Fin (K + 1) → ℝ)}
    (hP0 : IsAPTruncatedDiffusionLaw K 0 lam y P0) {s t : ℝ≥0} (hst : s ≤ t) :
    (P0.withDensity (fun w => ENNReal.ofReal (apTruncatedDG K α lam t w))).map
        (clampTruncPath K s) =
      (P0.withDensity (fun w => ENNReal.ofReal (apTruncatedDG K α lam s w))).map
        (clampTruncPath K s) := by
  classical
  let _ := hP0.isProbabilityMeasure
  let Ω := C(ℝ≥0, Fin (K + 1) → ℝ)
  let ν (u : ℝ≥0) := P0.withDensity (fun w => ENNReal.ofReal (apTruncatedDG K α lam u w))
  have _ : IsProbabilityMeasure (ν t) := isProbabilityMeasure_apTruncatedDG_tilt hα hlam hP0 t
  have _ : IsProbabilityMeasure (ν s) := isProbabilityMeasure_apTruncatedDG_tilt hα hlam hP0 s
  have hSc : Continuous (clampTruncPath K s) := continuous_clampTruncPath K s
  have hsupp : MeasurableSet {w : Ω | ∀ u : ℝ≥0, w u ∈ cube (Fin (K + 1))} := by
    have hcl : IsClosed (⋂ u : ℝ≥0, {w : Ω | w u ∈ cube (Fin (K + 1))}) :=
      isClosed_iInter fun u => isCompact_cube.isClosed.preimage (continuous_eval_const u)
    simpa only [ofPred_forall] using hcl.measurableSet
  have hmem (u : ℝ≥0) : ∀ᵐ w ∂(ν u).map (clampTruncPath K s), ∀ v, w v ∈ cube (Fin (K + 1)) :=
    (ae_map_iff hSc.measurable.aemeasurable hsupp).2
      ((withDensity_absolutelyContinuous P0 _).ae_le
        (hP0.mem_ae.mono fun w hw v => loadSimplex_subset_cube K (hw (min v s))))
  let c : ℝ →ᵇ ℝ := (BoundedContinuousFunction.mkOfCompact
    ⟨fun z : Icc (0 : ℝ) 1 => (z : ℝ), continuous_subtype_val⟩).compContinuous
      ⟨Set.projIcc (0 : ℝ) 1 zero_le_one, continuous_projIcc⟩
  have hc (z : ℝ) : c z = Rhone.Probability.clampUnit z := rfl
  apply eq_of_vectorPathMonomial_eq (hmem t) (hmem s)
  intro I e
  let B : Ω →ᵇ ℝ := ∏ u ∈ I, ∏ k : Fin (K + 1),
    (c.compContinuous ⟨fun w : Ω => w u k,
      (continuous_apply k).comp (continuous_eval_const u)⟩) ^ e u k
  have hB (w : Ω) : B w = ∏ u ∈ I, ∏ k : Fin (K + 1),
      Rhone.Probability.clampUnit (w u k) ^ e u k := by
    simp [B, hc, BoundedContinuousFunction.prod_apply]
  let m := Fintype.card I
  let eqv : Fin m ≃ I := (Fintype.equivFin I).symm
  let r : Fin m → ℝ≥0 := fun j => min (eqv j : ℝ≥0) s
  let H : (Fin m → Fin (K + 1) → ℝ) →ᵇ ℝ := ∏ j : Fin m, ∏ k : Fin (K + 1),
    (c.compContinuous ⟨fun z => z j k,
      (continuous_apply k).comp (continuous_apply j)⟩) ^ e (eqv j) k
  have hH (w : Ω) : H (fun j => w (r j)) = B (clampTruncPath K s w) := by
    rw [hB]
    simp only [H, BoundedContinuousFunction.prod_apply, BoundedContinuousFunction.pow_apply,
      BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk, hc, r]
    rw [← Finset.prod_coe_sort I]
    exact Fintype.prod_equiv eqv _ _ (fun _ => rfl)
  have hInt (u : ℝ≥0) : Integrable (fun w : Ω => apTruncatedDG K α lam u w *
      B (clampTruncPath K s w)) P0 := by
    refine Integrable.of_bound
      ((continuous_apTruncatedDG K α lam u).mul (B.continuous.comp hSc)).aestronglyMeasurable
      (Real.exp ((α / 2) * (K : ℝ) + (α * lam / 2) * (u : ℝ)) * ‖B‖) ?_
    filter_upwards [hP0.mem_ae] with w hw
    rw [norm_mul, Real.norm_eq_abs, abs_of_pos (apTruncatedDG_pos K α lam u w)]
    exact mul_le_mul (apTruncatedDG_le hα hlam u hw) (B.norm_coe_le_norm _) (norm_nonneg _)
      (Real.exp_pos _).le
  have hEval (u : ℝ≥0) : (∫ w, B w ∂(ν u).map (clampTruncPath K s)) =
      ∫ w, apTruncatedDG K α lam u w * B (clampTruncPath K s w) ∂P0 := by
    rw [integral_map hSc.measurable.aemeasurable B.continuous.aestronglyMeasurable]
    change (∫ w, B (clampTruncPath K s w) ∂P0.withDensity _) = _
    rw [integral_withDensity_eq_integral_toReal_smul
      (continuous_apTruncatedDG K α lam u).measurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    simp only [smul_eq_mul, ENNReal.toReal_ofReal (apTruncatedDG_pos K α lam u w).le]
  have hzero := apTruncatedDG_martingale (α := α) hP0 s t hst m r (fun j => min_le_right _ _) H
  simp_rw [hH, sub_mul] at hzero
  rw [integral_sub (hInt t) (hInt s)] at hzero
  simp_rw [← hB]
  rw [hEval t, hEval s]
  exact sub_eq_zero.mp hzero

private theorem integral_apTruncatedDG_tilt_of_clamped
    {K : ℕ} {α lam : ℝ} (hα : 0 ≤ α) (hlam : 0 ≤ lam)
    {y : Fin (K + 1) → ℝ} {P0 : Measure C(ℝ≥0, Fin (K + 1) → ℝ)}
    (hP0 : IsAPTruncatedDiffusionLaw K 0 lam y P0) {s t : ℝ≥0} (hst : s ≤ t)
    (F : C(ℝ≥0, Fin (K + 1) → ℝ) → ℝ) (hF : Measurable F) :
    (∫ w, F (clampTruncPath K s w) ∂P0.withDensity
        (fun w => ENNReal.ofReal (apTruncatedDG K α lam t w))) =
      ∫ w, apTruncatedDG K α lam s w * F (clampTruncPath K s w) ∂P0 := by
  have hSc := continuous_clampTruncPath K s
  rw [← integral_map hSc.measurable.aemeasurable hF.aestronglyMeasurable,
    apTruncatedDG_tilt_projective hα hlam hP0 hst,
    integral_map hSc.measurable.aemeasurable hF.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul
      (continuous_apTruncatedDG K α lam s).measurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  simp only [smul_eq_mul, ENNReal.toReal_ofReal (apTruncatedDG_pos K α lam s w).le]

private theorem integral_intervalIntegral_swap_of_bound
    {Ω : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω] [BorelSpace Ω]
    [SecondCountableTopology Ω] (Q : Measure Ω) [IsFiniteMeasure Q] {s t : ℝ} (hst : s ≤ t)
    {F : Ω → ℝ → ℝ} (hF : Continuous (uncurry F)) {C : ℝ}
    (hC : ∀ᵐ w ∂Q, ∀ u ∈ Icc s t, ‖F w u‖ ≤ C) :
    (∫ w, (∫ u in s..t, F w u) ∂Q) = ∫ u in s..t, (∫ w, F w u ∂Q) := by
  simp_rw [intervalIntegral.integral_of_le hst]
  apply integral_integral_swap
  apply Integrable.of_bound hF.aestronglyMeasurable C
  apply (Measure.ae_prod_iff_ae_ae (p := fun z => ‖uncurry F z‖ ≤ C)
    (measurableSet_le hF.measurable.norm measurable_const)).2
  filter_upwards [hC] with w hw
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  exact hw u ⟨hu.1.le, hu.2⟩

private theorem apTruncatedDG_tilt_martingale_on_window
    {K : ℕ} {α lam : ℝ} (hα : 0 ≤ α) (hlam : 0 ≤ lam)
    {y : Fin (K + 1) → ℝ} {P0 : Measure C(ℝ≥0, Fin (K + 1) → ℝ)}
    (hP0 : IsAPTruncatedDiffusionLaw K 0 lam y P0)
    (f : MvPolynomial (Fin (K + 1)) ℝ) {s t T : ℝ≥0} (hst : s ≤ t) (htT : t ≤ T)
    (m : ℕ) (r : Fin m → ℝ≥0) (hr : ∀ j, r j ≤ s)
    (h : (Fin m → Fin (K + 1) → ℝ) →ᵇ ℝ) :
    let Q := P0.withDensity (fun w => ENNReal.ofReal (apTruncatedDG K α lam T w))
    (∫ w, (MvPolynomial.eval (w t) f - MvPolynomial.eval (w s) f -
      ∫ u in (s : ℝ)..t, MvPolynomial.eval (w u.toNNReal) (apTruncatedGenerator K α lam f)) *
      h (fun j => w (r j)) ∂Q) = 0 := by
  intro Q
  let _ := hP0.isProbabilityMeasure
  let _ : IsProbabilityMeasure Q := isProbabilityMeasure_apTruncatedDG_tilt hα hlam hP0 T
  let Ω := C(ℝ≥0, Fin (K + 1) → ℝ)
  let Z := apTruncatedDG K α lam
  let G (x : Fin (K + 1) → ℝ) : ℝ := MvPolynomial.eval x (apTruncatedGenerator K α lam f)
  let H (w : Ω) : ℝ := h (fun j => w (r j))
  have hGc : Continuous G := MvPolynomial.continuous_eval _
  have hfc : Continuous (fun x : Fin (K + 1) → ℝ => MvPolynomial.eval x f) :=
    MvPolynomial.continuous_eval f
  have hHc : Continuous H := h.continuous.comp (continuous_pi fun j => continuous_eval_const _)
  have hHb (w : Ω) : ‖H w‖ ≤ ‖h‖ := h.norm_coe_le_norm _
  let F (w : Ω) (u : ℝ) : ℝ := G (w u.toNNReal) * H w
  have hFc : Continuous (uncurry F) :=
    (hGc.comp (continuous_eval.comp
      (continuous_fst.prodMk (continuous_real_toNNReal.comp continuous_snd)))).mul
      (hHc.comp continuous_fst)
  have hsupp : ∀ᵐ w ∂Q, ∀ u : ℝ≥0, w u ∈ loadSimplex K :=
    (withDensity_absolutelyContinuous P0 _).ae_le hP0.mem_ae
  obtain ⟨CG, hCG⟩ := (isCompact_loadSimplex K).exists_bound_of_continuousOn hGc.continuousOn
  obtain ⟨Cf, hCf⟩ := (isCompact_loadSimplex K).exists_bound_of_continuousOn hfc.continuousOn
  have hCG0 : 0 ≤ |CG| := abs_nonneg _
  have hCf0 : 0 ≤ |Cf| := abs_nonneg _
  have hFb (w : Ω) (hw : ∀ u, w u ∈ loadSimplex K) (u : ℝ) : ‖F w u‖ ≤ |CG| * ‖h‖ := by
    change ‖G (w u.toNNReal) * H w‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul ((hCG _ (hw _)).trans (le_abs_self CG)) (hHb w) (norm_nonneg _) hCG0
  let R : ℝ := (α / 2) * (K : ℝ) + (α * lam / 2) * (T : ℝ)
  have hZb (w : Ω) (hw : ∀ u, w u ∈ loadSimplex K) (u : ℝ≥0) (hu : u ≤ T) :
      ‖Z u w‖ ≤ Real.exp R := by
    rw [Real.norm_eq_abs, abs_of_pos (apTruncatedDG_pos K α lam u w)]
    refine (apTruncatedDG_le hα hlam u hw).trans (Real.exp_le_exp.mpr ?_)
    have hu' : (u : ℝ) ≤ (T : ℝ) := hu
    have hmul : (α * lam / 2) * (u : ℝ) ≤ (α * lam / 2) * (T : ℝ) :=
      mul_le_mul_of_nonneg_left hu' (by positivity)
    dsimp only [R]
    linarith
  have hswapQ := integral_intervalIntegral_swap_of_bound Q (show (s : ℝ) ≤ t from hst) hFc
    (hsupp.mono fun w hw u _ => hFb w hw u)
  have hWc : Continuous (uncurry fun w u => Z u.toNNReal w * F w u) :=
    (continuous_apTruncatedDG_uncurry K α lam).mul hFc
  have hswapP := integral_intervalIntegral_swap_of_bound P0 (show (s : ℝ) ≤ t from hst) hWc
    (C := Real.exp R * (|CG| * ‖h‖)) (hP0.mem_ae.mono fun w hw u hu => by
      rw [norm_mul]
      exact mul_le_mul (hZb w hw _ ((Real.toNNReal_le_iff_le_coe.mpr hu.2).trans htT))
        (hFb w hw u) (norm_nonneg _) (Real.exp_pos _).le)
  have hTest (k : (Fin (K + 1) → ℝ) → ℝ) (hk : Continuous k) (u : ℝ≥0)
      (hsu : s ≤ u) (hu : u ≤ T) :
      (∫ w, k (w u) * H w ∂Q) = ∫ w, Z u w * (k (w u) * H w) ∂P0 := by
    have he := integral_apTruncatedDG_tilt_of_clamped hα hlam hP0 hu
      (fun w => k (w u) * H w) ((hk.comp (continuous_eval_const u)).mul hHc).measurable
    have hfix (w : Ω) : k (clampTruncPath K u w u) * H (clampTruncPath K u w) = k (w u) * H w := by
      have h1 : clampTruncPath K u w u = w u := congrArg w (min_self u)
      have h2 : H (clampTruncPath K u w) = H w := by
        simp only [H]
        congr 1
        funext j
        exact congrArg w (min_eq_left ((hr j).trans hsu))
      rw [h1, h2]
    simpa only [hfix] using he
  have hDrift : (∫ w, (∫ u in (s : ℝ)..t, F w u) ∂Q) =
      ∫ w, (∫ u in (s : ℝ)..t, Z u.toNNReal w * F w u) ∂P0 := by
    rw [hswapQ, hswapP]
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le (show (s : ℝ) ≤ t from hst)] at hu
    exact hTest G hGc u.toNNReal (by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (s.coe_nonneg.trans hu.1)]
      exact hu.1) ((Real.toNNReal_le_iff_le_coe.mpr hu.2).trans htT)
  have hEndQ (u : ℝ≥0) : Integrable (fun w : Ω => MvPolynomial.eval (w u) f * H w) Q := by
    refine Integrable.of_bound
      ((hfc.comp (continuous_eval_const u)).mul hHc).aestronglyMeasurable (|Cf| * ‖h‖) ?_
    filter_upwards [hsupp] with w hw
    rw [norm_mul]
    exact mul_le_mul ((hCf _ (hw _)).trans (le_abs_self Cf)) (hHb w) (norm_nonneg _) hCf0
  have hEndP (u : ℝ≥0) (hu : u ≤ T) :
      Integrable (fun w : Ω => Z u w * (MvPolynomial.eval (w u) f * H w)) P0 := by
    refine Integrable.of_bound ((continuous_apTruncatedDG K α lam u).mul
      ((hfc.comp (continuous_eval_const u)).mul hHc)).aestronglyMeasurable
      (Real.exp R * (|Cf| * ‖h‖)) ?_
    filter_upwards [hP0.mem_ae] with w hw
    rw [norm_mul, norm_mul]
    exact mul_le_mul (hZb w hw u hu)
      (mul_le_mul ((hCf _ (hw _)).trans (le_abs_self Cf)) (hHb w) (norm_nonneg _) hCf0)
      (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (Real.exp_pos _).le
  have hIntQ : Integrable (fun w : Ω => ∫ u in (s : ℝ)..t, F w u) Q := by
    refine Integrable.of_bound
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (μ := volume) hFc (s : ℝ) (t : ℝ)).aestronglyMeasurable (|CG| * ‖h‖ * |(t : ℝ) - s|) ?_
    filter_upwards [hsupp] with w hw
    exact intervalIntegral.norm_integral_le_of_norm_le_const fun u _ => hFb w hw u
  have hIntP : Integrable (fun w : Ω => ∫ u in (s : ℝ)..t, Z u.toNNReal w * F w u) P0 := by
    refine Integrable.of_bound
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (μ := volume) hWc (s : ℝ) (t : ℝ)).aestronglyMeasurable
      (Real.exp R * (|CG| * ‖h‖) * |(t : ℝ) - s|) ?_
    filter_upwards [hP0.mem_ae] with w hw
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    rw [uIoc_of_le (show (s : ℝ) ≤ t from hst)]
    intro u hu
    rw [norm_mul]
    exact mul_le_mul (hZb w hw _ ((Real.toNNReal_le_iff_le_coe.mpr hu.2).trans htT))
      (hFb w hw u) (norm_nonneg _) (Real.exp_pos _).le
  have hrewriteQ (w : Ω) :
      (MvPolynomial.eval (w t) f - MvPolynomial.eval (w s) f -
        (∫ u in (s : ℝ)..t, G (w u.toNNReal))) * H w =
      MvPolynomial.eval (w t) f * H w - MvPolynomial.eval (w s) f * H w -
        ∫ u in (s : ℝ)..t, F w u := by
    simp only [F, intervalIntegral.integral_mul_const, sub_mul]
  have hrewriteP (w : Ω) :
      (Z t w * MvPolynomial.eval (w t) f - Z s w * MvPolynomial.eval (w s) f -
        (∫ u in (s : ℝ)..t, Z u.toNNReal w * G (w u.toNNReal))) * H w =
      Z t w * (MvPolynomial.eval (w t) f * H w) - Z s w * (MvPolynomial.eval (w s) f * H w) -
        ∫ u in (s : ℝ)..t, Z u.toNNReal w * F w u := by
    simp only [F, ← mul_assoc, intervalIntegral.integral_mul_const, sub_mul]
  have hWeighted := apTruncatedDG_weighted_martingale (α := α) hP0 f s t hst m r hr h
  change (∫ w, (Z t w * MvPolynomial.eval (w t) f - Z s w * MvPolynomial.eval (w s) f -
    ∫ u in (s : ℝ)..t, Z u.toNNReal w * G (w u.toNNReal)) * H w ∂P0) = 0 at hWeighted
  simp_rw [hrewriteP] at hWeighted
  have hEndPsub : Integrable (fun w : Ω =>
      Z t w * (MvPolynomial.eval (w t) f * H w) - Z s w * (MvPolynomial.eval (w s) f * H w)) P0 :=
    (hEndP t htT).sub (hEndP s (hst.trans htT))
  rw [integral_sub hEndPsub hIntP, integral_sub (hEndP t htT) (hEndP s (hst.trans htT))]
    at hWeighted
  change (∫ w, (MvPolynomial.eval (w t) f - MvPolynomial.eval (w s) f -
    ∫ u in (s : ℝ)..t, G (w u.toNNReal)) * H w ∂Q) = 0
  simp_rw [hrewriteQ]
  have hEndQsub : Integrable (fun w : Ω =>
      MvPolynomial.eval (w t) f * H w - MvPolynomial.eval (w s) f * H w) Q :=
    (hEndQ t).sub (hEndQ s)
  rw [integral_sub hEndQsub hIntQ, integral_sub (hEndQ t) (hEndQ s),
    hTest _ hfc t hst htT, hTest _ hfc s le_rfl (hst.trans htT), hDrift]
  exact hWeighted

private theorem apTruncatedDG_tilt_isTight
    {K : ℕ} {α lam : ℝ} (hα : 0 ≤ α) (hlam : 0 ≤ lam)
    {y : Fin (K + 1) → ℝ} {P0 : Measure C(ℝ≥0, Fin (K + 1) → ℝ)}
    (hP0 : IsAPTruncatedDiffusionLaw K 0 lam y P0) :
    let ν : ℕ → ProbabilityMeasure C(ℝ≥0, Fin (K + 1) → ℝ) := fun n =>
      ⟨P0.withDensity (fun w => ENNReal.ofReal (apTruncatedDG K α lam (n : ℝ≥0) w)),
        isProbabilityMeasure_apTruncatedDG_tilt hα hlam hP0 (n : ℝ≥0)⟩
    IsTightMeasureSet
      {((μ : ProbabilityMeasure C(ℝ≥0, Fin (K + 1) → ℝ)) :
          Measure C(ℝ≥0, Fin (K + 1) → ℝ)) | μ ∈ range ν} := by
  classical
  intro ν
  let _ := hP0.isProbabilityMeasure
  let Ω := C(ℝ≥0, Fin (K + 1) → ℝ)
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  let η : ℝ≥0∞ := min 1 ε
  have hη_pos : 0 < η := lt_min zero_lt_one hε
  have hη_le : η ≤ ε := min_le_right _ _
  let Cbd (j : ℕ) : ℝ := Real.exp ((α / 2) * (K : ℝ) + (α * lam / 2) * ((j : ℝ) + 1))
  have hCbd_pos (j : ℕ) : 0 < Cbd j := Real.exp_pos _
  let A (k : Fin (K + 1)) (j : ℕ) (d : ℝ) : Set Ω :=
    {w | ¬ ModulusAt j d (fun t => w t k)}
  have hAm (k : Fin (K + 1)) (j : ℕ) (d : ℝ) : MeasurableSet (A k j d) := by
    have hcl : IsClosed {w : Ω | ModulusAt j d (fun t => w t k)} := by
      simp only [ModulusAt, Set.ofPred_forall]
      exact isClosed_iInter fun s => isClosed_iInter fun t => isClosed_iInter fun _ =>
        isClosed_iInter fun _ => isClosed_iInter fun _ =>
          isClosed_le (((continuous_apply k).comp (continuous_eval_const s)).dist
            ((continuous_apply k).comp (continuous_eval_const t))) continuous_const
    exact hcl.measurableSet.compl
  have hAclamp (k : Fin (K + 1)) (j : ℕ) (d : ℝ) (w : Ω) :
      w ∈ A k j d ↔ clampTruncPath K ((j + 1 : ℕ) : ℝ≥0) w ∈ A k j d := by
    change (¬ ModulusAt j d (fun t => w t k)) ↔
      (¬ ModulusAt j d (fun t => clampTruncPath K ((j + 1 : ℕ) : ℝ≥0) w t k))
    rw [not_iff_not]
    unfold ModulusAt
    refine forall_congr' fun s => forall_congr' fun t => forall_congr' fun hs =>
      forall_congr' fun ht => forall_congr' fun _ => ?_
    have hs' : s ≤ ((j + 1 : ℕ) : ℝ≥0) := by
      rw [← NNReal.coe_le_coe]; push_cast; exact hs
    have ht' : t ≤ ((j + 1 : ℕ) : ℝ≥0) := by
      rw [← NNReal.coe_le_coe]; push_cast; exact ht
    simp only [clampTruncPath_apply, min_eq_left hs', min_eq_left ht']
  have hν_le (k : Fin (K + 1)) (j : ℕ) (d : ℝ) (n : ℕ) :
      (ν n : Measure Ω) (A k j d) ≤ ENNReal.ofReal (Cbd j) * P0 (A k j d) := by
    have hle_of_le : ∀ m : ℕ, m ≤ j + 1 →
        (ν m : Measure Ω) (A k j d) ≤ ENNReal.ofReal (Cbd j) * P0 (A k j d) := by
      intro m hm
      change (P0.withDensity (fun w => ENNReal.ofReal (apTruncatedDG K α lam (m : ℝ≥0) w)))
        (A k j d) ≤ _
      rw [withDensity_apply _ (hAm k j d)]
      calc (∫⁻ w in A k j d, ENNReal.ofReal (apTruncatedDG K α lam (m : ℝ≥0) w) ∂P0)
          ≤ ∫⁻ _w in A k j d, ENNReal.ofReal (Cbd j) ∂P0 := by
            refine setLIntegral_mono_ae measurable_const.aemeasurable ?_
            filter_upwards [hP0.mem_ae] with w hw _
            refine ENNReal.ofReal_le_ofReal ((apTruncatedDG_le hα hlam (m : ℝ≥0) hw).trans
              (Real.exp_le_exp.mpr ?_))
            have hm' : ((m : ℝ≥0) : ℝ) ≤ (j : ℝ) + 1 := by exact_mod_cast hm
            have hmul := mul_le_mul_of_nonneg_left hm' (show 0 ≤ α * lam / 2 by positivity)
            linarith
        _ = ENNReal.ofReal (Cbd j) * P0 (A k j d) := by
            rw [setLIntegral_const]
    rcases le_total n (j + 1) with hn | hn
    · exact hle_of_le n hn
    · have hpre : clampTruncPath K ((j + 1 : ℕ) : ℝ≥0) ⁻¹' A k j d = A k j d := by
        ext w; exact (hAclamp k j d w).symm
      have hSc := (continuous_clampTruncPath K ((j + 1 : ℕ) : ℝ≥0)).measurable
      have hproj := apTruncatedDG_tilt_projective (α := α) hα hlam hP0
        (s := ((j + 1 : ℕ) : ℝ≥0)) (t := (n : ℝ≥0)) (by exact_mod_cast hn)
      have heq : (ν n : Measure Ω) (A k j d) = (ν (j + 1) : Measure Ω) (A k j d) := by
        calc (ν n : Measure Ω) (A k j d)
            = (ν n : Measure Ω) (clampTruncPath K ((j + 1 : ℕ) : ℝ≥0) ⁻¹' A k j d) := by
              rw [hpre]
          _ = ((ν n : Measure Ω).map (clampTruncPath K ((j + 1 : ℕ) : ℝ≥0))) (A k j d) :=
              (Measure.map_apply hSc (hAm k j d)).symm
          _ = ((ν (j + 1) : Measure Ω).map (clampTruncPath K ((j + 1 : ℕ) : ℝ≥0))) (A k j d) :=
              congrArg (fun M : Measure Ω => M (A k j d)) hproj
          _ = (ν (j + 1) : Measure Ω) (clampTruncPath K ((j + 1 : ℕ) : ℝ≥0) ⁻¹' A k j d) :=
              Measure.map_apply hSc (hAm k j d)
          _ = (ν (j + 1) : Measure Ω) (A k j d) := by rw [hpre]
      rw [heq]
      exact hle_of_le (j + 1) le_rfl
  have hP0_tendsto (k : Fin (K + 1)) (j : ℕ) :
      Tendsto (fun m : ℕ => P0 (A k j (1 / ((m : ℝ) + 1)))) atTop (𝓝 0) := by
    have hempty : (⋂ m : ℕ, A k j (1 / ((m : ℝ) + 1))) = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      intro w hw
      rw [mem_iInter] at hw
      have hcomp : IsCompact (Icc (0 : ℝ≥0) ((j + 1 : ℕ) : ℝ≥0)) := isCompact_Icc
      have huc := hcomp.uniformContinuousOn_of_continuous
        (((continuous_apply k).comp w.continuous).continuousOn)
      rw [Metric.uniformContinuousOn_iff] at huc
      obtain ⟨δ, hδ, hδu⟩ := huc (1 / ((j : ℝ) + 1)) (by positivity)
      obtain ⟨m, hm⟩ := exists_nat_gt (1 / δ)
      have hdm : 1 / ((m : ℝ) + 1) < δ := by
        rw [div_lt_iff₀ (by positivity)]
        have h1 : 1 < δ * (m : ℝ) := by
          have := (div_lt_iff₀ hδ).mp hm
          linarith
        nlinarith
      have hmod : ModulusAt j (1 / ((m : ℝ) + 1)) (fun t => w t k) := by
        intro s t hs ht hst
        have hsI : s ∈ Icc (0 : ℝ≥0) ((j + 1 : ℕ) : ℝ≥0) :=
          ⟨zero_le, by rw [← NNReal.coe_le_coe]; push_cast; exact hs⟩
        have htI : t ∈ Icc (0 : ℝ≥0) ((j + 1 : ℕ) : ℝ≥0) :=
          ⟨zero_le, by rw [← NNReal.coe_le_coe]; push_cast; exact ht⟩
        exact (hδu s hsI t htI (hst.trans_lt hdm)).le
      exact hw m hmod
    have hanti : Antitone (fun m : ℕ => A k j (1 / ((m : ℝ) + 1))) := by
      intro m1 m2 hm w hw hmod
      have hd : 1 / ((m2 : ℝ) + 1) ≤ 1 / ((m1 : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hm 1)
      exact hw (hmod.mono hd)
    have hlim := tendsto_measure_iInter_atTop
      (s := fun m : ℕ => A k j (1 / ((m : ℝ) + 1)))
      (fun m => (hAm k j (1 / ((m : ℝ) + 1))).nullMeasurableSet) hanti
      ⟨0, measure_ne_top P0 _⟩
    rwa [hempty, measure_empty] at hlim
  let ρ (j : ℕ) : ℝ≥0∞ := η / ((K + 1 : ℕ) * 2 ^ (j + 1))
  have hchoose (k : Fin (K + 1)) (j : ℕ) :
      ∃ d > 0, ENNReal.ofReal (Cbd j) * P0 (A k j d) ≤ ρ j := by
    have hρ_pos : 0 < ρ j / ENNReal.ofReal (Cbd j) := by
      refine ENNReal.div_pos ?_ ENNReal.ofReal_ne_top
      exact (ENNReal.div_pos hη_pos.ne' (by
        exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.pow_ne_top (by simp)))).ne'
    obtain ⟨m, hm⟩ := ((hP0_tendsto k j).eventually (gt_mem_nhds hρ_pos)).exists
    refine ⟨1 / ((m : ℝ) + 1), by positivity, ?_⟩
    have hle := (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr (hCbd_pos j)).ne')
      (Or.inl ENNReal.ofReal_ne_top)).mp hm.le
    rwa [mul_comm] at hle
  choose d hdpos hdle using hchoose
  let Φ : (Fin (K + 1) → C(ℝ≥0, ℝ)) → Ω := fun f => ContinuousMap.pi f
  have hΦ : Continuous Φ := by
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    exact continuous_pi fun k => continuous_eval.comp
      (((continuous_apply k).comp continuous_fst).prodMk continuous_snd)
  let Kc : Set Ω := Φ '' Set.pi univ fun k => unitModulusSet (d k)
  have hKc : IsCompact Kc :=
    (isCompact_univ_pi fun k => isCompact_unitModulusSet (hdpos k)).image hΦ
  refine ⟨Kc, hKc, ?_⟩
  rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
  let ES : Set Ω := {w | ∀ t : ℝ≥0, w t ∈ loadSimplex K}
  have hESm : MeasurableSet ES := by
    have hcl : IsClosed (⋂ t : ℝ≥0, {w : Ω | w t ∈ loadSimplex K}) :=
      isClosed_iInter fun t => (isClosed_loadSimplex K).preimage (continuous_eval_const t)
    simpa only [ES, ofPred_forall] using hcl.measurableSet
  have hsub : Kcᶜ ⊆ ESᶜ ∪ ⋃ k : Fin (K + 1), ⋃ j : ℕ, A k j (d k j) := by
    intro w hw
    by_cases hwES : w ∈ ES
    · right
      by_contra hnot
      simp only [mem_iUnion, A, mem_ofPred_eq, not_exists, not_not] at hnot
      refine hw ⟨fun k => ⟨fun t => w t k, (continuous_apply k).comp w.continuous⟩, ?_, ?_⟩
      · intro k _
        refine ⟨fun t => loadSimplex_subset_cube K (hwES t) k (Set.mem_univ k), fun j => hnot k j⟩
      · ext t k; rfl
    · exact Or.inl hwES
  have hES0 : (ν n : Measure Ω) ESᶜ = 0 := by
    have hP00 : P0 ESᶜ = 0 := by
      have : ∀ᵐ w ∂P0, w ∈ ES := hP0.mem_ae
      exact ae_iff.mp this
    exact (withDensity_absolutelyContinuous P0 _) hP00
  have hgeom : (∑' j : ℕ, ρ j) = η / (K + 1 : ℕ) := by
    have hterm (j : ℕ) : ρ j = (η / (K + 1 : ℕ)) * ((2 : ℝ≥0∞)⁻¹) ^ (j + 1) := by
      dsimp only [ρ]
      rw [ENNReal.div_eq_inv_mul, ENNReal.mul_inv (Or.inl (by simp)) (Or.inl (by simp)),
        ENNReal.div_eq_inv_mul, ← ENNReal.inv_pow]
      ring
    simp_rw [hterm, ENNReal.tsum_mul_left]
    have hpow : (∑' j : ℕ, ((2 : ℝ≥0∞)⁻¹) ^ (j + 1)) = 1 := by
      have h1 : (fun j : ℕ => ((2 : ℝ≥0∞)⁻¹) ^ (j + 1)) =
          fun j => (2 : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞)⁻¹) ^ j := funext fun j => pow_succ' _ j
      rw [h1, ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
      have hsub2 : (1 : ℝ≥0∞) - (2 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ := by
        rw [ENNReal.sub_eq_of_eq_add (by simp)]
        rw [← two_mul, ENNReal.mul_inv_cancel (by simp) (by simp)]
      rw [hsub2, ENNReal.mul_inv_cancel (by simp) (by simp)]
    rw [hpow, mul_one]
  calc (ν n : Measure Ω) Kcᶜ
      ≤ (ν n : Measure Ω) (ESᶜ ∪ ⋃ k : Fin (K + 1), ⋃ j : ℕ, A k j (d k j)) := measure_mono hsub
    _ ≤ (ν n : Measure Ω) ESᶜ + (ν n : Measure Ω) (⋃ k : Fin (K + 1), ⋃ j : ℕ, A k j (d k j)) :=
        measure_union_le _ _
    _ = (ν n : Measure Ω) (⋃ k : Fin (K + 1), ⋃ j : ℕ, A k j (d k j)) := by rw [hES0, zero_add]
    _ ≤ ∑ k : Fin (K + 1), (ν n : Measure Ω) (⋃ j : ℕ, A k j (d k j)) :=
        measure_iUnion_fintype_le _ _
    _ ≤ ∑ k : Fin (K + 1), ∑' j : ℕ, (ν n : Measure Ω) (A k j (d k j)) :=
        Finset.sum_le_sum fun k _ => measure_iUnion_le _
    _ ≤ ∑ _k : Fin (K + 1), ∑' j : ℕ, ρ j :=
        Finset.sum_le_sum fun k _ => ENNReal.tsum_le_tsum fun j =>
          (hν_le k j (d k j) n).trans (hdle k j)
    _ = (K + 1 : ℕ) * (η / (K + 1 : ℕ)) := by simp [hgeom]
    _ = η := ENNReal.mul_div_cancel (by simp) (ENNReal.natCast_ne_top _)
    _ ≤ ε := hη_le

/-- Source: audiffren_pardoux2013, eq. (1.1), Thm 1. -/
theorem apTruncated_dawsonGirsanov_map
    {K : ℕ} {α lam : ℝ} (hα : 0 ≤ α) (hlam : 0 ≤ lam)
    {y : Fin (K + 1) → ℝ} (hy : y ∈ loadSimplex K)
    {P0 Pα : Measure C(ℝ≥0, Fin (K + 1) → ℝ)}
    (hP0 : IsAPTruncatedDiffusionLaw K 0 lam y P0)
    (hPα : IsAPTruncatedDiffusionLaw K α lam y Pα) (T : ℝ≥0) :
    Pα.map (clampTruncPath K T) =
      (P0.withDensity (fun w => ENNReal.ofReal (apTruncatedDG K α lam T w))).map
        (clampTruncPath K T) := by
  classical
  have _ := hy
  let _ := hP0.isProbabilityMeasure
  let Ω := C(ℝ≥0, Fin (K + 1) → ℝ)
  let ν : ℕ → ProbabilityMeasure Ω := fun n =>
    ⟨P0.withDensity (fun w => ENNReal.ofReal (apTruncatedDG K α lam (n : ℝ≥0) w)),
      isProbabilityMeasure_apTruncatedDG_tilt hα hlam hP0 (n : ℝ≥0)⟩
  have hTight := apTruncatedDG_tilt_isTight hα hlam hP0
  have hCompact : IsCompact (closure (range ν)) :=
    isCompact_closure_of_isTightMeasureSet hTight
  obtain ⟨Q, _, psi, hPsi, hWeak⟩ := hCompact.tendsto_subseq
    (fun n => subset_closure (mem_range_self n))
  let ES : Set Ω := {w | ∀ t : ℝ≥0, w t ∈ loadSimplex K}
  have hES : IsClosed ES := by
    have hSet : ES = ⋂ t : ℝ≥0, {w : Ω | w t ∈ loadSimplex K} := by ext w; simp [ES]
    rw [hSet]
    exact isClosed_iInter fun t => (isClosed_loadSimplex K).preimage (continuous_eval_const t)
  have hνES (n : ℕ) : (ν n : Measure Ω) ES = 1 := by
    have hP0ES : ∀ᵐ w ∂P0, w ∈ ES := hP0.mem_ae
    have hνAE : ∀ᵐ w ∂(ν n : Measure Ω), w ∈ ES :=
      (withDensity_absolutelyContinuous P0 _).ae_le hP0ES
    exact (mem_ae_iff_prob_eq_one hES.measurableSet).mp hνAE
  have hQES : ∀ᵐ w ∂(Q : Measure Ω), ∀ t : ℝ≥0, w t ∈ loadSimplex K := by
    have hp := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hWeak hES
    have hconst : (atTop.limsup fun n => ((ν ∘ psi) n : Measure Ω) ES) = 1 := by
      simp only [Function.comp_apply, hνES]
      exact limsup_const 1
    rw [hconst] at hp
    exact (mem_ae_iff_prob_eq_one hES.measurableSet).mpr (one_le_prob_iff.mp hp)
  let E0 : Set Ω := {w | w 0 = y}
  have hE0 : IsClosed E0 := isClosed_eq (continuous_eval_const 0) continuous_const
  have hνE0 (n : ℕ) : (ν n : Measure Ω) E0 = 1 := by
    have hνAE : ∀ᵐ w ∂(ν n : Measure Ω), w ∈ E0 :=
      (withDensity_absolutelyContinuous P0 _).ae_le hP0.start_ae
    exact (mem_ae_iff_prob_eq_one hE0.measurableSet).mp hνAE
  have hQstart : ∀ᵐ w ∂(Q : Measure Ω), w 0 = y := by
    have hp := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hWeak hE0
    have hconst : (atTop.limsup fun n => ((ν ∘ psi) n : Measure Ω) E0) = 1 := by
      simp only [Function.comp_apply, hνE0]
      exact limsup_const 1
    rw [hconst] at hp
    exact (mem_ae_iff_prob_eq_one hE0.measurableSet).mpr (one_le_prob_iff.mp hp)
  have hQlaw : IsAPTruncatedDiffusionLaw K α lam y (Q : Measure Ω) := by
    refine ⟨inferInstance, hQstart, hQES, ?_⟩
    intro f s t hst m r hr h
    have hF : Continuous (fun v : Fin (K + 1) → ℝ => MvPolynomial.eval v f) :=
      MvPolynomial.continuous_eval f
    have hAF : Continuous (fun v : Fin (K + 1) → ℝ =>
        MvPolynomial.eval v (apTruncatedGenerator K α lam f)) :=
      MvPolynomial.continuous_eval _
    let Φ : Ω →ᵇ ℝ := vecTestBCF hF hAF s t r h
    have hlim := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hWeak) Φ
    have hev : ∀ᶠ n in atTop, (∫ w, Φ w ∂((ν (psi n) : Measure Ω))) = 0 := by
      obtain ⟨N, hN⟩ := exists_nat_ge (t : ℝ)
      filter_upwards [hPsi.tendsto_atTop.eventually_ge_atTop N] with n hn
      have htN : t ≤ (psi n : ℝ≥0) := by
        rw [← NNReal.coe_le_coe]
        exact hN.trans (by exact_mod_cast hn)
      have hwin := apTruncatedDG_tilt_martingale_on_window (α := α) hα hlam hP0 f hst htN m r hr h
      refine (integral_congr_ae ?_).trans hwin
      filter_upwards [(withDensity_absolutelyContinuous P0 _).ae_le hP0.mem_ae] with w hw
      have hcl (u : ℝ≥0) : clampVec (w u) = w u :=
        clampVec_of_mem (loadSimplex_subset_cube K (hw u))
      dsimp only [Φ]
      rw [vecTestBCF_apply]
      simp only [vecTest, hcl]
    have hzero : (∫ w, Φ w ∂(Q : Measure Ω)) = 0 :=
      tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (hev.mono fun _ hn => hn.symm))
    rw [← hzero]
    refine integral_congr_ae ?_
    filter_upwards [hQES] with w hw
    have hcl (u : ℝ≥0) : clampVec (w u) = w u := clampVec_of_mem (loadSimplex_subset_cube K (hw u))
    dsimp only [Φ]
    rw [vecTestBCF_apply]
    simp only [vecTest, hcl]
  have hQeq : (Q : Measure Ω) = Pα := apTruncatedDiffusionLaw_unique hQlaw hPα
  let μT : ProbabilityMeasure Ω :=
    ⟨P0.withDensity (fun w => ENNReal.ofReal (apTruncatedDG K α lam T w)),
      isProbabilityMeasure_apTruncatedDG_tilt hα hlam hP0 T⟩
  have hPush := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous (ν ∘ psi) Q hWeak
    (continuous_clampTruncPath K T)
  have hConst : Tendsto (fun n => (ν (psi n)).map (clampTruncPath K T)) atTop
      (𝓝 (μT.map (clampTruncPath K T))) := by
    obtain ⟨N, hN⟩ := exists_nat_ge (T : ℝ)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hPsi.tendsto_atTop.eventually_ge_atTop N] with n hn
    have hTN : T ≤ (psi n : ℝ≥0) := by
      rw [← NNReal.coe_le_coe]
      exact hN.trans (by exact_mod_cast hn)
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map]
    exact (apTruncatedDG_tilt_projective (α := α) hα hlam hP0 hTN).symm
  have hEqProb : Q.map (clampTruncPath K T) = μT.map (clampTruncPath K T) :=
    tendsto_nhds_unique hPush hConst
  have hEqMeas := congrArg ProbabilityMeasure.toMeasure hEqProb
  rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map, hQeq] at hEqMeas
  exact hEqMeas

end TruncatedDawsonGirsanov

private theorem secondLoadFin_nonneg {K : ℕ} {x : Fin (K + 1) → ℝ} (hx : x ∈ loadSimplex K) :
    0 ≤ secondLoadFin K x :=
  sum_nonneg fun k _ => mul_nonneg (sq_nonneg _) (hx.1 k)

private theorem meanLoadFin_sq_le_secondLoadFin {K : ℕ} {x : Fin (K + 1) → ℝ}
    (hx : x ∈ loadSimplex K) :
    (meanLoadFin K x) ^ 2 ≤ secondLoadFin K x := by
  have hv := loadVarianceFin_nonneg hx
  unfold loadVarianceFin at hv
  linarith

section LinearCompMartingale

private noncomputable def linearPoly {K : ℕ} (c : Fin (K + 1) → ℝ) :
    MvPolynomial (Fin (K + 1)) ℝ :=
  ∑ k : Fin (K + 1), MvPolynomial.C (c k) * MvPolynomial.X k

private theorem eval_linearPoly {K : ℕ} (c : Fin (K + 1) → ℝ) (x : Fin (K + 1) → ℝ) :
    MvPolynomial.eval x (linearPoly c) = ∑ k : Fin (K + 1), c k * x k := by
  simp [linearPoly]

private theorem pderiv_linearPoly {K : ℕ} (c : Fin (K + 1) → ℝ) (g : Fin (K + 1)) :
    pderiv g (linearPoly c) = MvPolynomial.C (c g) := by
  unfold linearPoly
  rw [map_sum]
  simp only [pderiv_C_mul, pderiv_X]
  rw [Finset.sum_eq_single g]
  · simp
  · intro k _ hkg
    simp [hkg]
  · intro hg
    exact absurd (Finset.mem_univ g) hg

private noncomputable def apLinearQuad {K : ℕ} (c : Fin (K + 1) → ℝ)
    (x : Fin (K + 1) → ℝ) : ℝ :=
  ∑ g : Fin (K + 1), ∑ h : Fin (K + 1),
    x g * ((if g = h then (1 : ℝ) else 0) - x h) * c g * c h

private theorem apLinearQuad_eq {K : ℕ} (c : Fin (K + 1) → ℝ) (x : Fin (K + 1) → ℝ) :
    apLinearQuad c x =
      (∑ g : Fin (K + 1), c g ^ 2 * x g) - (∑ g : Fin (K + 1), c g * x g) ^ 2 := by
  unfold apLinearQuad
  have hterm : ∀ g h : Fin (K + 1),
      x g * ((if g = h then (1 : ℝ) else 0) - x h) * c g * c h =
        (if g = h then c g ^ 2 * x g else 0) - (c g * x g) * (c h * x h) := fun g h => by
    split_ifs with hgh
    · subst hgh; ring
    · ring
  simp_rw [hterm, sum_sub_distrib, sum_ite_eq, Finset.mem_univ, ite_true, ← mul_sum, ← sum_mul, sq]

private noncomputable def apLinearDrift (K : ℕ) (α lam : ℝ) (c : Fin (K + 1) → ℝ)
    (x : Fin (K + 1) → ℝ) : ℝ :=
  ∑ g : Fin (K + 1), MvPolynomial.eval x (apTruncatedDrift K α lam g) * c g

private noncomputable def apLinearOp (K : ℕ) (α lam : ℝ) (c : Fin (K + 1) → ℝ)
    (φ : ℝ → ℝ) (x : Fin (K + 1) → ℝ) : ℝ :=
  apLinearQuad c x * deriv (deriv φ) (∑ k : Fin (K + 1), c k * x k) +
    apLinearDrift K α lam c x * deriv φ (∑ k : Fin (K + 1), c k * x k)

private theorem eval_apTruncatedGenerator_comp_linear {K : ℕ} (α lam : ℝ)
    (c : Fin (K + 1) → ℝ) (p : ℝ[X]) (x : Fin (K + 1) → ℝ) :
    MvPolynomial.eval x
        (apTruncatedGenerator K α lam (Polynomial.aeval (linearPoly c) p)) =
      apLinearOp K α lam c (fun z => p.eval z) x := by
  have hpderiv : ∀ (q : ℝ[X]) (g : Fin (K + 1)),
      pderiv g (Polynomial.aeval (linearPoly c) q) =
        MvPolynomial.C (c g) * Polynomial.aeval (linearPoly c) q.derivative := by
    intro q g
    induction q using Polynomial.induction_on' with
    | add q1 q2 ih1 ih2 =>
      rw [map_add, map_add, Polynomial.derivative_add, map_add, ih1, ih2]
      ring
    | monomial n a =>
      simp only [Polynomial.aeval_monomial, Polynomial.derivative_monomial, algebraMap_eq]
      rw [pderiv_C_mul, Derivation.leibniz_pow, pderiv_linearPoly]
      cases n with
      | zero => simp
      | succ m =>
        simp only [Nat.add_one_sub_one, Nat.cast_add, Nat.cast_one, map_mul, map_add, map_one,
          nsmul_eq_mul, map_natCast]
        ring
  have h2 (g h : Fin (K + 1)) :
      pderiv g (pderiv h (Polynomial.aeval (linearPoly c) p)) =
        MvPolynomial.C (c g) * MvPolynomial.C (c h) *
          Polynomial.aeval (linearPoly c) p.derivative.derivative := by
    rw [hpderiv p h, pderiv_C_mul, hpderiv p.derivative g]
    ring
  have heval (q : ℝ[X]) :
      MvPolynomial.eval x (Polynomial.aeval (linearPoly c) q) =
        q.eval (∑ k : Fin (K + 1), c k * x k) := by
    rw [← eval_linearPoly c x]
    induction q using Polynomial.induction_on' with
    | add q1 q2 ih1 ih2 => simp [ih1, ih2]
    | monomial n a => simp [Polynomial.aeval_monomial]
  have hd1 : deriv (fun z => p.eval z) (∑ k : Fin (K + 1), c k * x k) =
      p.derivative.eval (∑ k : Fin (K + 1), c k * x k) := p.deriv
  have hd2 : deriv (deriv (fun z => p.eval z)) (∑ k : Fin (K + 1), c k * x k) =
      p.derivative.derivative.eval (∑ k : Fin (K + 1), c k * x k) := by
    have he : deriv (fun z => p.eval z) = fun z => p.derivative.eval z :=
      funext fun z => p.deriv
    rw [he]
    exact p.derivative.deriv
  unfold apTruncatedGenerator simplexDiffusionOp apLinearOp apLinearQuad apLinearDrift
  rw [map_add, map_sum, map_sum, hd1, hd2]
  congr 1
  · simp_rw [map_sum, map_mul, map_sub, eval_X, eval_C, h2, map_mul, eval_C, heval,
      sum_mul]
    refine sum_congr rfl fun g _ => sum_congr rfl fun h _ => ?_
    ring
  · simp_rw [map_mul, hpderiv, map_mul, eval_C, heval, sum_mul]
    refine sum_congr rfl fun g _ => ?_
    ring

private theorem martingale_comp_linear
    {K : ℕ} {α lam : ℝ} {x0 : Fin (K + 1) → ℝ} {P : Measure C(ℝ≥0, Fin (K + 1) → ℝ)}
    (hP : IsAPTruncatedDiffusionLaw K α lam x0 P)
    (c : Fin (K + 1) → ℝ) {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ)
    (s t : ℝ≥0) (hst : s ≤ t) (m : ℕ) (r : Fin m → ℝ≥0) (hr : ∀ j, r j ≤ s)
    (h : (Fin m → Fin (K + 1) → ℝ) →ᵇ ℝ) :
    (∫ w, (φ (∑ k : Fin (K + 1), c k * w t k) - φ (∑ k : Fin (K + 1), c k * w s k) -
      ∫ u in (s : ℝ)..t, apLinearOp K α lam c φ (w u.toNNReal)) *
        h (fun j => w (r j)) ∂P) = 0 := by
  classical
  let _ := hP.isProbabilityMeasure
  let E := C(ℝ≥0, Fin (K + 1) → ℝ)
  let Lx (x : Fin (K + 1) → ℝ) : ℝ := ∑ k : Fin (K + 1), c k * x k
  have hLxc : Continuous Lx :=
    continuous_finsetSum _ fun k _ => continuous_const.mul (continuous_apply k)
  let M : ℝ := 1 + ∑ k : Fin (K + 1), |c k|
  have hM1 : 1 ≤ M := by
    dsimp [M]
    linarith [sum_nonneg (s := (univ : Finset (Fin (K + 1)))) fun k _ => abs_nonneg (c k)]
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one hM1
  have hLxMem (x : Fin (K + 1) → ℝ) (hx : x ∈ loadSimplex K) : Lx x ∈ Icc (-M) M := by
    have habs : |Lx x| ≤ M := by
      calc |Lx x| ≤ ∑ k : Fin (K + 1), |c k * x k| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ k : Fin (K + 1), |c k| := by
          refine sum_le_sum fun k _ => ?_
          have hk01 := loadSimplex_subset_cube K hx k (mem_univ k)
          rw [abs_mul, abs_of_nonneg hk01.1]
          exact mul_le_of_le_one_right (abs_nonneg _) hk01.2
        _ ≤ M := by dsimp [M]; linarith
    exact abs_le.mp habs
  let H : E → ℝ := fun w => h (fun j => w (r j))
  let defect (g : ℝ → ℝ) (w : E) : ℝ :=
    (g (Lx (w t)) - g (Lx (w s)) - ∫ u in (s : ℝ)..t, apLinearOp K α lam c g (w u.toNNReal)) * H w
  have hHc : Continuous H := h.continuous.comp (continuous_pi fun j => continuous_eval_const _)
  have hHb : ∀ w, ‖H w‖ ≤ ‖h‖ := fun w => h.norm_coe_le_norm _
  have hφc : Continuous φ := hφ.continuous
  have hφd : Differentiable ℝ φ := hφ.differentiable (by norm_num)
  have hφ1 : ContDiff ℝ 1 (deriv φ) :=
    (contDiff_succ_iff_deriv (n := 1)).mp (show ContDiff ℝ (1 + 1) φ from hφ) |>.2.2
  have hφ1c : Continuous (deriv φ) := hφ1.continuous
  have hφ1d : Differentiable ℝ (deriv φ) := hφ1.differentiable (by norm_num)
  have hφ2c : Continuous (deriv (deriv φ)) := continuous_deriv_deriv_of_contDiff_two hφ
  have hqc : Continuous (apLinearQuad c) := by
    unfold apLinearQuad
    refine continuous_finsetSum _ fun g _ => continuous_finsetSum _ fun k _ => ?_
    exact (((continuous_apply g).mul (continuous_const.sub (continuous_apply k))).mul
      continuous_const).mul continuous_const
  have hdc : Continuous (apLinearDrift K α lam c) := by
    unfold apLinearDrift
    refine continuous_finsetSum _ fun g _ => (MvPolynomial.continuous_eval _).mul continuous_const
  have hAc (g : ℝ → ℝ) (hg1 : Continuous (deriv g)) (hg2 : Continuous (deriv (deriv g))) :
      Continuous (apLinearOp K α lam c g) := by
    unfold apLinearOp
    exact (hqc.mul (hg2.comp hLxc)).add (hdc.mul (hg1.comp hLxc))
  have hdefI (g : ℝ → ℝ) (hgc : Continuous g) (hAg : Continuous (apLinearOp K α lam c g)) :
      Integrable (defect g) P := by
    obtain ⟨B, hB⟩ := (isCompact_Icc (a := -M) (b := M)).exists_bound_of_continuousOn
      hgc.continuousOn
    obtain ⟨D, hD⟩ := (isCompact_loadSimplex K).exists_bound_of_continuousOn hAg.continuousOn
    have hgi (v : ℝ≥0) : Integrable (fun w : E => g (Lx (w v))) P := by
      refine Integrable.mono' (integrable_const |B|)
        (hgc.comp (hLxc.comp (continuous_eval_const v))).aestronglyMeasurable ?_
      filter_upwards [hP.mem_ae] with w hw
      exact (hB _ (hLxMem _ (hw v))).trans (le_abs_self B)
    have hJc : Continuous fun w : E =>
        ∫ u in (s : ℝ)..t, apLinearOp K α lam c g (w u.toNNReal) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun (w : E) (u : ℝ) => apLinearOp K α lam c g (w u.toNNReal))
        (hAg.comp (continuous_eval.comp
          (continuous_fst.prodMk (continuous_real_toNNReal.comp continuous_snd)))) _ _
    have hJi : Integrable (fun w : E =>
        ∫ u in (s : ℝ)..t, apLinearOp K α lam c g (w u.toNNReal)) P := by
      refine Integrable.mono' (integrable_const (|D| * |(t : ℝ) - s|)) hJc.aestronglyMeasurable ?_
      filter_upwards [hP.mem_ae] with w hw
      exact intervalIntegral.norm_integral_le_of_norm_le_const fun u _ =>
        (hD _ (hw _)).trans (le_abs_self D)
    exact ((hgi t).sub (hgi s) |>.sub hJi).mul_bdd hHc.aestronglyMeasurable (ae_of_all _ hHb)
  have herror : ∀ (δ : ℝ), 0 ≤ δ → ∀ (v v' : ℝ → ℝ),
      (∀ z, HasDerivAt v (v' z) z) → Continuous v' → v 0 = 0 →
      (∀ z ∈ Icc (-M) M, |v' z| ≤ δ) → ∀ z ∈ Icc (-M) M, |v z| ≤ δ * M := by
    intro δ hδ v v' hd hc hz hb z hzi
    have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a := (0 : ℝ)) (b := z) (fun u _ => hd u) (hc.intervalIntegrable _ _)
    have hn := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ)) (b := z) (f := v') (C := δ) (fun u hu => by
        refine hb u ?_
        rcases le_total 0 z with h0z | hz0
        · rw [uIoc_of_le h0z] at hu
          exact ⟨by linarith [hu.1, hMpos], hu.2.trans hzi.2⟩
        · rw [uIoc_of_ge hz0] at hu
          exact ⟨hzi.1.trans hu.1.le, by linarith [hu.2, hMpos]⟩)
    rw [he, hz, sub_zero, Real.norm_eq_abs, sub_zero] at hn
    exact hn.trans (mul_le_mul_of_nonneg_left (abs_le.mpr hzi) hδ)
  have happrox : ∀ eps : ℝ, 0 < eps → ∃ p : ℝ[X],
      (∀ z ∈ Icc (-M) M, |p.eval z - φ z| ≤ eps) ∧
      (∀ z ∈ Icc (-M) M, |p.derivative.eval z - deriv φ z| ≤ eps) ∧
      (∀ z ∈ Icc (-M) M, |p.derivative.derivative.eval z - deriv (deriv φ) z| ≤ eps) := by
    intro eps heps
    let δ : ℝ := eps / M ^ 2
    have hδpos : 0 < δ := div_pos heps (sq_pos_of_pos hMpos)
    obtain ⟨q, hq⟩ := exists_polynomial_near_of_continuousOn (-M) M
      (deriv (deriv φ)) hφ2c.continuousOn δ hδpos
    let p : ℝ[X] := Polynomial.C (φ 0) + Polynomial.C (deriv φ 0) * Polynomial.X +
      ∑ j ∈ Finset.range (q.natDegree + 1),
        Polynomial.C (q.coeff j / (((j : ℝ) + 1) * ((j : ℝ) + 2))) * Polynomial.X ^ (j + 2)
    have hp2 : p.derivative.derivative = q := by
      dsimp [p]
      simp only [Polynomial.derivative_add, Polynomial.derivative_C, Polynomial.derivative_C_mul_X,
        zero_add, Polynomial.derivative_sum, Polynomial.derivative_C_mul_X_pow]
      conv_rhs => rw [q.as_sum_range_C_mul_X_pow]
      refine Finset.sum_congr rfl fun j _ => ?_
      have h1 : (j : ℝ) + 1 ≠ 0 := by positivity
      have h2 : (j : ℝ) + 2 ≠ 0 := by positivity
      simp only [Nat.cast_add, Nat.cast_ofNat]
      congr 2
      field_simp
      simp [Nat.cast_add]
    have hp0 : p.eval 0 = φ 0 := by simp [p, Polynomial.eval_finsetSum, pow_succ]
    have hp1 : p.derivative.eval 0 = deriv φ 0 := by
      simp [p, Polynomial.eval_finsetSum, pow_succ]
    have hb2δ : ∀ z ∈ Icc (-M) M,
        |p.derivative.derivative.eval z - deriv (deriv φ) z| ≤ δ := by
      simpa only [hp2] using fun z hz => (hq z hz).le
    have hb1δ : ∀ z ∈ Icc (-M) M, |p.derivative.eval z - deriv φ z| ≤ δ * M :=
      herror δ hδpos.le (fun z => p.derivative.eval z - deriv φ z)
        (fun z => p.derivative.derivative.eval z - deriv (deriv φ) z)
        (fun z => (p.derivative.hasDerivAt z).sub (hφ1d z).hasDerivAt)
        (p.derivative.derivative.continuous.sub hφ2c) (sub_eq_zero.mpr hp1) hb2δ
    have hb0δ : ∀ z ∈ Icc (-M) M, |p.eval z - φ z| ≤ (δ * M) * M :=
      herror (δ * M) (mul_nonneg hδpos.le hMpos.le) (fun z => p.eval z - φ z)
        (fun z => p.derivative.eval z - deriv φ z)
        (fun z => (p.hasDerivAt z).sub (hφd z).hasDerivAt)
        (p.derivative.continuous.sub hφ1c) (sub_eq_zero.mpr hp0) hb1δ
    have hδle1 : δ ≤ eps := by
      dsimp [δ]
      exact div_le_self heps.le (by nlinarith)
    have hδMle : δ * M ≤ eps := by
      dsimp [δ]
      rw [div_mul_eq_mul_div, div_le_iff₀ (sq_pos_of_pos hMpos)]
      have hMle : M ≤ M ^ 2 := by nlinarith
      exact mul_le_mul_of_nonneg_left hMle heps.le
    have hδMM : (δ * M) * M = eps := by
      dsimp [δ]
      field_simp [hMpos.ne']
    exact ⟨p, fun z hz => (hb0δ z hz).trans_eq hδMM,
      fun z hz => (hb1δ z hz).trans hδMle,
      fun z hz => (hb2δ z hz).trans hδle1⟩
  obtain ⟨Bq, hBq⟩ := (isCompact_loadSimplex K).exists_bound_of_continuousOn hqc.continuousOn
  obtain ⟨Bd, hBd⟩ := (isCompact_loadSimplex K).exists_bound_of_continuousOn hdc.continuousOn
  let Ctot : ℝ := (2 + |(t : ℝ) - s| * (|Bq| + |Bd|)) * ‖h‖
  have hmain : ∀ eps : ℝ, 0 < eps → |∫ w, defect φ w ∂P| ≤ Ctot * eps := by
    intro eps heps
    obtain ⟨p, hp0, hp1, hp2⟩ := happrox eps heps
    have hp1c : Continuous (deriv fun z => p.eval z) := by
      have he : deriv (fun z => p.eval z) = fun z => p.derivative.eval z := funext fun z => p.deriv
      rw [he]
      exact p.derivative.continuous
    have hp2c : Continuous (deriv (deriv fun z => p.eval z)) := by
      have he : deriv (fun z => p.eval z) = fun z => p.derivative.eval z := funext fun z => p.deriv
      rw [he]
      have he2 : deriv (fun z => p.derivative.eval z) = fun z => p.derivative.derivative.eval z :=
        funext fun z => p.derivative.deriv
      rw [he2]
      exact p.derivative.derivative.continuous
    have hzero : (∫ w, defect (fun z => p.eval z) w ∂P) = 0 := by
      have hm := hP.martingale (Polynomial.aeval (linearPoly c) p) s t hst m r hr h
      have heval (q : ℝ[X]) (x : Fin (K + 1) → ℝ) :
          MvPolynomial.eval x (Polynomial.aeval (linearPoly c) q) = q.eval (Lx x) := by
        change MvPolynomial.eval x (Polynomial.aeval (linearPoly c) q) =
          q.eval (∑ k, c k * x k)
        rw [← eval_linearPoly c x]
        induction q using Polynomial.induction_on' with
        | add q1 q2 ih1 ih2 => simp [ih1, ih2]
        | monomial n a => simp [Polynomial.aeval_monomial]
      simpa only [defect, H, heval p, eval_apTruncatedGenerator_comp_linear] using hm
    have hAerr (x : Fin (K + 1) → ℝ) (hx : x ∈ loadSimplex K) :
        |apLinearOp K α lam c (fun z => p.eval z) x - apLinearOp K α lam c φ x| ≤
          (|Bq| + |Bd|) * eps := by
      have hmx : Lx x ∈ Icc (-M) M := hLxMem x hx
      have hqx : |apLinearQuad c x| ≤ |Bq| := by
        have := (hBq x hx).trans (le_abs_self Bq)
        rwa [Real.norm_eq_abs] at this
      have hdx : |apLinearDrift K α lam c x| ≤ |Bd| := by
        have := (hBd x hx).trans (le_abs_self Bd)
        rwa [Real.norm_eq_abs] at this
      have hd1 : deriv (fun z => p.eval z) (Lx x) = p.derivative.eval (Lx x) := p.deriv
      have hd2 : deriv (deriv (fun z => p.eval z)) (Lx x) =
          p.derivative.derivative.eval (Lx x) := by
        have he : deriv (fun z => p.eval z) = fun z => p.derivative.eval z :=
          funext fun z => p.deriv
        rw [he]
        exact p.derivative.deriv
      unfold apLinearOp
      change |apLinearQuad c x * deriv (deriv fun z => p.eval z) (Lx x) +
          apLinearDrift K α lam c x * deriv (fun z => p.eval z) (Lx x) -
          (apLinearQuad c x * deriv (deriv φ) (Lx x) +
            apLinearDrift K α lam c x * deriv φ (Lx x))| ≤ _
      rw [hd1, hd2]
      have hsplit : apLinearQuad c x * p.derivative.derivative.eval (Lx x) +
          apLinearDrift K α lam c x * p.derivative.eval (Lx x) -
          (apLinearQuad c x * deriv (deriv φ) (Lx x) +
            apLinearDrift K α lam c x * deriv φ (Lx x)) =
          apLinearQuad c x * (p.derivative.derivative.eval (Lx x) - deriv (deriv φ) (Lx x)) +
          apLinearDrift K α lam c x * (p.derivative.eval (Lx x) - deriv φ (Lx x)) := by ring
      rw [hsplit]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      have t1 := mul_le_mul hqx (hp2 (Lx x) hmx) (abs_nonneg _) (abs_nonneg Bq)
      have t2 := mul_le_mul hdx (hp1 (Lx x) hmx) (abs_nonneg _) (abs_nonneg Bd)
      linarith
    have hpt : ∀ᵐ w ∂P, |defect φ w - defect (fun z => p.eval z) w| ≤ Ctot * eps := by
      filter_upwards [hP.mem_ae] with w hw
      have hmt : Lx (w t) ∈ Icc (-M) M := hLxMem _ (hw t)
      have hms : Lx (w s) ∈ Icc (-M) M := hLxMem _ (hw s)
      have hI : |(∫ u in (s : ℝ)..t, apLinearOp K α lam c (fun z => p.eval z) (w u.toNNReal)) -
          ∫ u in (s : ℝ)..t, apLinearOp K α lam c φ (w u.toNNReal)| ≤
          ((|Bq| + |Bd|) * eps) * |(t : ℝ) - s| := by
        have hint1 : IntervalIntegrable
            (fun u : ℝ => apLinearOp K α lam c (fun z => p.eval z) (w u.toNNReal)) volume s t :=
          ((hAc _ hp1c hp2c).comp (w.continuous.comp continuous_real_toNNReal)).intervalIntegrable
            _ _
        have hint2 : IntervalIntegrable
            (fun u : ℝ => apLinearOp K α lam c φ (w u.toNNReal)) volume s t :=
          ((hAc _ hφ1c hφ2c).comp (w.continuous.comp continuous_real_toNNReal)).intervalIntegrable
            _ _
        rw [← intervalIntegral.integral_sub hint1 hint2]
        have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (s : ℝ)) (b := t)
          (C := (|Bq| + |Bd|) * eps)
          (f := fun u => apLinearOp K α lam c (fun z => p.eval z) (w u.toNNReal) -
            apLinearOp K α lam c φ (w u.toNNReal))
          (fun u _ => by rw [Real.norm_eq_abs]; exact hAerr _ (hw _))
        rwa [Real.norm_eq_abs] at this
      have heq : defect φ w - defect (fun z => p.eval z) w =
          ((φ (Lx (w t)) - p.eval (Lx (w t))) - (φ (Lx (w s)) - p.eval (Lx (w s))) +
            ((∫ u in (s : ℝ)..t, apLinearOp K α lam c (fun z => p.eval z) (w u.toNNReal)) -
              ∫ u in (s : ℝ)..t, apLinearOp K α lam c φ (w u.toNNReal))) * H w := by
        dsimp only [defect]
        ring
      rw [heq, abs_mul]
      have h1 : |φ (Lx (w t)) - p.eval (Lx (w t))| ≤ eps := by
        rw [abs_sub_comm]; exact hp0 (Lx (w t)) hmt
      have h2 : |φ (Lx (w s)) - p.eval (Lx (w s))| ≤ eps := by
        rw [abs_sub_comm]; exact hp0 (Lx (w s)) hms
      have hbr : |(φ (Lx (w t)) - p.eval (Lx (w t))) - (φ (Lx (w s)) - p.eval (Lx (w s))) +
          ((∫ u in (s : ℝ)..t, apLinearOp K α lam c (fun z => p.eval z) (w u.toNNReal)) -
            ∫ u in (s : ℝ)..t, apLinearOp K α lam c φ (w u.toNNReal))| ≤
          (2 + |(t : ℝ) - s| * (|Bq| + |Bd|)) * eps := by
        refine (abs_add_le _ _).trans ?_
        have hs' := (abs_sub _ _).trans (add_le_add h1 h2)
        linarith
      have hHw : |H w| ≤ ‖h‖ := by simpa only [Real.norm_eq_abs] using hHb w
      exact (mul_le_mul hbr hHw (abs_nonneg _) (by positivity)).trans_eq (by dsimp [Ctot]; ring)
    have hIφ := hdefI φ hφc (hAc φ hφ1c hφ2c)
    have hIp := hdefI (fun z => p.eval z) p.continuous (hAc _ hp1c hp2c)
    have hsub : (∫ w, defect φ w ∂P) = ∫ w, (defect φ w - defect (fun z => p.eval z) w) ∂P := by
      rw [integral_sub hIφ hIp, hzero, sub_zero]
    rw [hsub]
    calc |∫ w, (defect φ w - defect (fun z => p.eval z) w) ∂P|
        ≤ ∫ w, |defect φ w - defect (fun z => p.eval z) w| ∂P := abs_integral_le_integral_abs
      _ ≤ ∫ _w, Ctot * eps ∂P := integral_mono_ae (hIφ.sub hIp).abs (integrable_const _) hpt
      _ = Ctot * eps := by simp
  have hC0 : 0 ≤ Ctot := by dsimp [Ctot]; positivity
  by_contra hne
  have hpos : 0 < |∫ w, defect φ w ∂P| := abs_pos.mpr hne
  have h1 := hmain (|∫ w, defect φ w ∂P| / (2 * (Ctot + 1))) (by positivity)
  have h2 : Ctot * (|∫ w, defect φ w ∂P| / (2 * (Ctot + 1))) < |∫ w, defect φ w ∂P| := by
    have hden : (0 : ℝ) < 2 * (Ctot + 1) := by positivity
    rw [mul_div_assoc', div_lt_iff₀ hden]
    nlinarith
  linarith

end LinearCompMartingale

section TimeDepVille

private theorem timeDep_supermartingale_crossing_le
    {K : ℕ} {P : Measure C(ℝ≥0, Fin (K + 1) → ℝ)} (hP : IsProbabilityMeasure P)
    (t0 : ℝ≥0)
    (S : ℝ≥0 → (Fin (K + 1) → ℝ) → ℝ)
    (hS : Continuous (Function.uncurry S)) (a : ℝ)
    (hNonneg : ∀ᵐ w ∂P, ∀ t : ℝ≥0, t ≤ t0 → 0 ≤ S t (w t))
    (hStart : ∀ᵐ w ∂P, S 0 (w 0) = a)
    (hInt : ∀ t : ℝ≥0, t ≤ t0 → Integrable (fun w => S t (w t)) P)
    (hSuper : ∀ s t : ℝ≥0, s ≤ t → t ≤ t0 →
      ∀ (k : ℕ) (r : Fin k → ℝ≥0), (∀ j, r j ≤ s) →
      ∀ h : (Fin k → Fin (K + 1) → ℝ) →ᵇ ℝ,
        (∀ z, 0 ≤ h z) →
        (∫ w, (S t (w t) - S s (w s)) * h (fun j => w (r j)) ∂P) ≤ 0)
    (eps : ℝ) (hEps : 0 < eps) :
    P {w | ∃ t : ℝ≥0, t ≤ t0 ∧ eps < S t (w t)} ≤ ENNReal.ofReal (a / eps) := by
  classical
  let E := C(ℝ≥0, Fin (K + 1) → ℝ)
  let _ : IsProbabilityMeasure P := hP
  have hSt (t : ℝ≥0) : Continuous (S t) :=
    hS.comp (continuous_const.prodMk continuous_id)
  have ha : 0 ≤ a := by
    obtain ⟨w, hw, hs⟩ := (hNonneg.and hStart).exists
    simpa only [hs] using hw 0 zero_le
  have hstartE : (∫ w : E, S 0 (w 0) ∂P) = a := by
    rw [integral_congr_ae hStart]
    simp
  have hfinite (I : Finset ℝ≥0) (hIt0 : ∀ t ∈ I, t ≤ t0) (delta : ℝ) (hdelta : 0 < delta) :
      eps * (∫ w : E, 1 - ∏ t ∈ I,
        (1 - min (max ((S t (w t) - eps) / delta) 0) 1) ∂P) ≤ a := by
    let q : ℝ → ℝ := fun z => min (max ((z - eps) / delta) 0) 1
    have hq0 (z : ℝ) : 0 ≤ q z := le_min (le_max_right _ _) zero_le_one
    have hq1 (z : ℝ) : q z ≤ 1 := min_le_right _ _
    have hqc : Continuous q := by dsimp only [q]; fun_prop
    have hqsoft (z : ℝ) : eps * q z ≤ z * q z := by
      by_cases hz : eps ≤ z
      · exact mul_le_mul_of_nonneg_right hz (hq0 z)
      · have hqz : q z = 0 := by
          simp only [q, max_eq_right (div_nonpos_of_nonpos_of_nonneg
            (sub_nonpos.mpr (not_le.mp hz).le) hdelta.le), min_eq_left zero_le_one]
        simp only [hqz, mul_zero, le_refl]
    let B : Finset ℝ≥0 → E → ℝ := fun J w => ∏ t ∈ J, (1 - q (S t (w t)))
    have hB01 (J : Finset ℝ≥0) (w : E) : B J w ∈ Icc (0 : ℝ) 1 :=
      ⟨Finset.prod_nonneg fun t _ => sub_nonneg.mpr (hq1 _),
        Finset.prod_le_one₀ (fun t _ => sub_nonneg.mpr (hq1 _))
          (fun t _ => sub_le_self _ (hq0 _))⟩
    have hBc (J : Finset ℝ≥0) : Continuous (B J) :=
      continuous_finsetProd _ fun t _ => continuous_const.sub
        (hqc.comp ((hSt t).comp (continuous_eval_const t)))
    have hBb (J : Finset ℝ≥0) : ∀ᵐ w ∂P, ‖B J w‖ ≤ 1 :=
      Eventually.of_forall fun w => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hB01 J w).1]
        exact (hB01 J w).2
    have hSBi (J : Finset ℝ≥0) (t : ℝ≥0) (ht : t ≤ t0) :
        Integrable (fun w : E => S t (w t) * B J w) P :=
      (hInt t ht).mul_bdd (hBc J).aestronglyMeasurable (hBb J)
    have hSuperB (J : Finset ℝ≥0) (s t : ℝ≥0) (hst : s ≤ t) (ht0 : t ≤ t0)
        (hJ : ∀ j ∈ J, j ≤ s) :
        (∫ w : E, (S t (w t) - S s (w s)) * B J w ∂P) ≤ 0 := by
      let e := Fintype.equivFin J
      let r : Fin (Fintype.card J) → ℝ≥0 := fun k => e.symm k
      let b : (Fin (Fintype.card J) → Fin (K + 1) → ℝ) → ℝ := fun v =>
        ∏ j : J, (1 - q (S (j : ℝ≥0) (v (e j))))
      have hb01 (v) : b v ∈ Icc (0 : ℝ) 1 :=
        ⟨Finset.prod_nonneg fun j _ => sub_nonneg.mpr (hq1 _),
          Finset.prod_le_one₀ (fun j _ => sub_nonneg.mpr (hq1 _))
            (fun j _ => sub_le_self _ (hq0 _))⟩
      have hbc : Continuous b := continuous_finsetProd _ fun j _ =>
        continuous_const.sub (hqc.comp ((hSt j).comp (continuous_apply (e j))))
      let h : (Fin (Fintype.card J) → Fin (K + 1) → ℝ) →ᵇ ℝ :=
        BoundedContinuousFunction.ofNormedAddCommGroup b hbc 1 (fun v => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hb01 v).1]
          exact (hb01 v).2)
      have hrep (w : E) : h (fun k => w (r k)) = B J w := by
        change (∏ j : J, (1 - q (S (j : ℝ≥0) (w (r (e j)))))) = B J w
        have hr (j : J) : r (e j) = j := by dsimp only [r]; rw [e.symm_apply_apply]
        simp_rw [hr]
        exact (Finset.prod_subtype J (fun _ => Iff.rfl)
          (fun t : ℝ≥0 => 1 - q (S t (w t)))).symm
      have he := hSuper s t hst ht0 (Fintype.card J) r
        (fun k => hJ _ (e.symm k).property) h (fun v => (hb01 v).1)
      simpa only [hrep] using he
    let H : Finset ℝ≥0 → ℝ≥0 → E → ℝ := fun J t w =>
      q (S t (w t)) * B (J.filter (fun s => s < t)) w
    have hH01 (J : Finset ℝ≥0) (t : ℝ≥0) (w : E) : H J t w ∈ Icc (0 : ℝ) 1 :=
      ⟨mul_nonneg (hq0 _) (hB01 _ w).1,
        (mul_le_mul (hq1 _) (hB01 _ w).2 (hB01 _ w).1 zero_le_one).trans_eq (one_mul 1)⟩
    have hHc (J : Finset ℝ≥0) (t : ℝ≥0) : Continuous (H J t) :=
      (hqc.comp ((hSt t).comp (continuous_eval_const t))).mul (hBc _)
    have hSHi (J : Finset ℝ≥0) (t : ℝ≥0) (ht : t ≤ t0) :
        Integrable (fun w : E => S t (w t) * H J t w) P :=
      (hInt t ht).mul_bdd (hHc J t).aestronglyMeasurable (Eventually.of_forall fun w => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hH01 J t w).1]
        exact (hH01 J t w).2)
    let V : Finset ℝ≥0 → ℝ≥0 → E → ℝ := fun J T w =>
      (∑ t ∈ J, S t (w t) * H J t w) + S T (w T) * B J w
    have hVi (J : Finset ℝ≥0) (T : ℝ≥0) (hJT : ∀ t ∈ J, t ≤ T) (hT0 : T ≤ t0) :
        Integrable (V J T) P :=
      (integrable_finsetSum J (fun t ht => hSHi J t ((hJT t ht).trans hT0))).add (hSBi J T hT0)
    have hVbound : ∀ J : Finset ℝ≥0, ∀ T : ℝ≥0, (∀ t ∈ J, t ≤ T) → T ≤ t0 →
        (∫ w : E, V J T w ∂P) ≤ a := by
      intro J
      induction J using Finset.induction_on_max with
      | empty =>
        intro T _ hT0
        have he := hSuperB ∅ 0 T zero_le hT0 (fun _ ht => by simp at ht)
        simp only [B, Finset.prod_empty, mul_one] at he
        rw [integral_sub (hInt T hT0) (hInt 0 zero_le), hstartE] at he
        simpa only [V, B, Finset.sum_empty, Finset.prod_empty, zero_add, mul_one] using
          (show (∫ w : E, S T (w T) ∂P) ≤ a by linarith)
      | insert t J hlt ih =>
        intro T hJT hT0
        have htJ : t ∉ J := fun ht => (lt_irrefl t) (hlt t ht)
        have htT : t ≤ T := hJT t (Finset.mem_insert_self t J)
        have hbefore : ∀ j ∈ J, j ≤ t := fun j hj => (hlt j hj).le
        have he := hSuperB (insert t J) t T htT hT0 (fun j hj => by
          rcases Finset.mem_insert.mp hj with rfl | hj
          · exact le_rfl
          · exact hbefore j hj)
        have hinsert (w : E) : V (insert t J) T w =
            V J t w + (S T (w T) - S t (w t)) * B (insert t J) w := by
          have hBt : B (insert t J) w = (1 - q (S t (w t))) * B J w := by
            dsimp only [B]
            rw [Finset.prod_insert htJ]
          have hHt : H (insert t J) t w = q (S t (w t)) * B J w := by
            have hfilter : (insert t J).filter (fun j => j < t) = J := by
              ext j
              simp only [Finset.mem_filter, Finset.mem_insert]
              constructor
              · rintro ⟨rfl | hj, h⟩
                · exact (lt_irrefl _ h).elim
                · exact hj
              · intro hj
                exact ⟨Or.inr hj, hlt j hj⟩
            simp only [H, hfilter]
          have hHs (j : ℝ≥0) (hj : j ∈ J) : H (insert t J) j w = H J j w := by
            have hfilter : (insert t J).filter (fun s => s < j) = J.filter (fun s => s < j) := by
              rw [Finset.filter_insert]
              simp only [not_lt.mpr (hlt j hj).le, ite_false]
            simp only [H, hfilter]
          have hsum : (∑ j ∈ J, S j (w j) * H (insert t J) j w) =
              ∑ j ∈ J, S j (w j) * H J j w :=
            Finset.sum_congr rfl fun j hj => by rw [hHs j hj]
          dsimp only [V]
          rw [Finset.sum_insert htJ, hsum, hHt, hBt]
          ring
        have hii : Integrable (fun w : E => (S T (w T) - S t (w t)) * B (insert t J) w) P :=
          ((hInt T hT0).sub (hInt t (htT.trans hT0))).mul_bdd
            (hBc _).aestronglyMeasurable (hBb _)
        have hsum := integral_add (hVi J t hbefore (htT.trans hT0)) hii
        change (∫ w : E, V J t w + (S T (w T) - S t (w t)) * B (insert t J) w ∂P) =
          (∫ w : E, V J t w ∂P) +
            ∫ w : E, (S T (w T) - S t (w t)) * B (insert t J) w ∂P at hsum
        rw [integral_congr_ae (Eventually.of_forall hinsert), hsum]
        exact (add_le_of_nonpos_right he).trans (ih t hbefore (htT.trans hT0))
    have hsumH (w : E) : (∑ t ∈ I, H I t w) = 1 - B I w := by
      have he := Finset.prod_add_ordered' I (fun t => 1 - q (S t (w t))) (fun t => q (S t (w t)))
      simp only [sub_add_cancel, Finset.prod_const_one, mul_one] at he
      dsimp only [H, B]
      linarith
    have hcuti : Integrable (fun w : E => 1 - B I w) P :=
      Integrable.of_bound (continuous_const.sub (hBc I)).aestronglyMeasurable 1
        (Eventually.of_forall fun w => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (hB01 I w).2)]
          exact sub_le_self _ (hB01 I w).1)
    have hpoint : ∀ᵐ w ∂P, eps * (1 - B I w) ≤ V I t0 w := by
      filter_upwards [hNonneg] with w hw
      calc
        eps * (1 - B I w) = ∑ t ∈ I, eps * H I t w := by
          rw [← hsumH, Finset.mul_sum]
        _ ≤ ∑ t ∈ I, S t (w t) * H I t w := by
          apply Finset.sum_le_sum
          intro t _
          have he := mul_le_mul_of_nonneg_right (hqsoft (S t (w t)))
            (hB01 (I.filter (fun s => s < t)) w).1
          simpa only [H, mul_assoc] using he
        _ ≤ V I t0 w := le_add_of_nonneg_right
          (mul_nonneg (hw t0 le_rfl) (hB01 I w).1)
    have he := (integral_mono_ae (hcuti.const_mul eps) (hVi I t0 hIt0 le_rfl) hpoint).trans
      (hVbound I t0 hIt0 le_rfl)
    rw [integral_const_mul] at he
    exact he
  obtain ⟨u0, hu0⟩ := TopologicalSpace.exists_dense_seq ℝ≥0
  let u : ℕ → ℝ≥0 := fun n => min t0 (u0 n)
  have hu_le (n : ℕ) : u n ≤ t0 := min_le_left t0 (u0 n)
  let A : Set E := {w | ∃ t : ℝ≥0, t ≤ t0 ∧ eps < S t (w t)}
  have hAeq : A = {w | ∃ n : ℕ, eps < S (u n) (w (u n))} := by
    ext w
    constructor
    · rintro ⟨t, ht0, ht⟩
      rcases lt_or_eq_of_le ht0 with hlt | rfl
      · have hop : IsOpen {z : ℝ≥0 | z < t0 ∧ eps < S z (w z)} :=
          (isOpen_lt continuous_id continuous_const).inter
            (isOpen_lt continuous_const (hS.comp (continuous_id.prodMk w.continuous)))
        obtain ⟨n, hn1, hn2⟩ := hu0.exists_mem_open hop ⟨t, hlt, ht⟩
        exact ⟨n, by simpa only [u, min_eq_right hn1.le] using hn2⟩
      · have hop : IsOpen (Ioi t) := isOpen_Ioi
        obtain ⟨n, hn⟩ := hu0.exists_mem_open hop ⟨t + 1, lt_add_one t⟩
        have hlt' : t ≤ u0 n := le_of_lt hn
        exact ⟨n, by simpa only [u, min_eq_left hlt'] using ht⟩
    · rintro ⟨n, hn⟩
      exact ⟨u n, hu_le n, hn⟩
  have hAm : MeasurableSet A := by
    rw [hAeq]
    have he : {w : E | ∃ n : ℕ, eps < S (u n) (w (u n))} =
        ⋃ n : ℕ, {w : E | eps < S (u n) (w (u n))} := by ext w; simp
    rw [he]
    apply MeasurableSet.iUnion
    intro n
    exact (isOpen_lt (continuous_const : Continuous (fun _ : E => eps))
      ((hSt (u n)).comp (continuous_eval_const (u n)))).measurableSet
  let I : ℕ → Finset ℝ≥0 := fun n => (Finset.range (n + 1)).image u
  have hIt0 (n : ℕ) : ∀ t ∈ I n, t ≤ t0 := by
    intro t ht
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp ht
    exact hu_le k
  let delta : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  let F : ℕ → E → ℝ := fun n w => 1 - ∏ t ∈ I n,
    (1 - min (max ((S t (w t) - eps) / delta n) 0) 1)
  have hdp (n : ℕ) : 0 < delta n := by dsimp only [delta]; positivity
  have hF01 (n : ℕ) (w : E) : F n w ∈ Icc (0 : ℝ) 1 := by
    have hp0 : 0 ≤ ∏ t ∈ I n,
        (1 - min (max ((S t (w t) - eps) / delta n) 0) 1) :=
      Finset.prod_nonneg fun t _ => sub_nonneg.mpr (min_le_right _ _)
    have hp1 : (∏ t ∈ I n,
        (1 - min (max ((S t (w t) - eps) / delta n) 0) 1)) ≤ 1 :=
      Finset.prod_le_one₀ (fun t _ => sub_nonneg.mpr (min_le_right _ _))
        (fun t _ => sub_le_self _ (le_min (le_max_right _ _) zero_le_one))
    exact ⟨sub_nonneg.mpr hp1, sub_le_self _ hp0⟩
  have hFc (n : ℕ) : Continuous (F n) :=
    continuous_const.sub (continuous_finsetProd _ fun t _ => continuous_const.sub
      (((((hSt t).comp (continuous_eval_const t)).sub continuous_const).div_const
        (delta n)).max continuous_const |>.min continuous_const))
  have hFbound (n : ℕ) : ∀ᵐ w ∂P, ‖F n w‖ ≤ 1 := Eventually.of_forall fun w => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hF01 n w).1]
    exact (hF01 n w).2
  have hconv (w : E) : Tendsto (fun n => F n w) atTop (𝓝 (A.indicator (fun _ => (1 : ℝ)) w)) := by
    by_cases hw : w ∈ A
    · rw [Set.indicator_of_mem hw]
      obtain ⟨j, hj⟩ := (Set.ext_iff.mp hAeq w).mp hw
      have hdelta : Tendsto delta atTop (𝓝 (0 : ℝ)) := tendsto_one_div_add_atTop_nhds_zero_nat
      have he := hdelta.eventually (gt_mem_nhds (sub_pos.mpr hj))
      apply tendsto_const_nhds.congr'
      filter_upwards [he, eventually_ge_atTop j] with n hn hjn
      have hmem : u j ∈ I n := Finset.mem_image.mpr
        ⟨j, Finset.mem_range.mpr (by omega), rfl⟩
      have hq : min (max ((S (u j) (w (u j)) - eps) / delta n) 0) 1 = 1 :=
        min_eq_right ((le_div_iff₀ (hdp n)).mpr (by linarith) |>.trans (le_max_left _ _))
      have hp : (∏ t ∈ I n,
          (1 - min (max ((S t (w t) - eps) / delta n) 0) 1)) = 0 :=
        Finset.prod_eq_zero_iff.mpr ⟨u j, hmem, by rw [hq]; exact sub_self 1⟩
      simp only [F, hp, sub_zero]
    · rw [Set.indicator_of_notMem hw]
      have hall (n : ℕ) : F n w = 0 := by
        dsimp only [F]
        have hq (t : ℝ≥0) (ht : t ∈ I n) :
            min (max ((S t (w t) - eps) / delta n) 0) 1 = 0 := by
          have hz : S t (w t) ≤ eps := le_of_not_gt fun hz => hw ⟨t, hIt0 n t ht, hz⟩
          rw [max_eq_right (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hz) (hdp n).le)]
          exact min_eq_left zero_le_one
        have hp : (∏ t ∈ I n,
            (1 - min (max ((S t (w t) - eps) / delta n) 0) 1)) = 1 := by
          apply Finset.prod_eq_one
          intro t ht
          rw [hq t ht, sub_zero]
        rw [hp, sub_self]
      simpa only [hall] using tendsto_const_nhds
  have hlim := tendsto_integral_of_dominated_convergence (μ := P) (fun _ : E => (1 : ℝ))
    (fun n => (hFc n).aestronglyMeasurable) (integrable_const 1) hFbound
    (Eventually.of_forall hconv)
  have hmass : eps * P.real A ≤ a := by
    have he := le_of_tendsto (hlim.const_mul eps)
      (Eventually.of_forall fun n => hfinite (I n) (hIt0 n) (delta n) (hdp n))
    have hi := integral_indicator_const (μ := P) (1 : ℝ) hAm
    change (∫ w, A.indicator (fun _ => (1 : ℝ)) w ∂P) = P.real A * 1 at hi
    rw [mul_one] at hi
    rw [hi] at he
    exact he
  have hreal : P.real A ≤ a / eps := (le_div_iff₀ hEps).mpr (by nlinarith)
  apply (ENNReal.toReal_le_toReal (measure_ne_top P _) ENNReal.ofReal_ne_top).mp
  rw [ENNReal.toReal_ofReal (div_nonneg ha hEps.le)]
  exact hreal

end TimeDepVille

section ExpVille

private theorem apLinearDrift_meanLoadFin (K : ℕ) (α lam : ℝ) {x : Fin (K + 1) → ℝ}
    (hx : x ∈ loadSimplex K) :
    apLinearDrift K α lam (fun k : Fin (K + 1) => (k.val : ℝ)) x =
      lam * (1 - x (Fin.last K)) - α * loadVarianceFin K x := by
  unfold apLinearDrift
  simp_rw [eval_apTruncatedDrift, sub_mul, add_mul, sum_sub_distrib, sum_add_distrib]
  have hsel : (∑ g : Fin (K + 1),
      α * ((∑ j : Fin (K + 1), (j.val : ℝ) * x j) - (g.val : ℝ)) * x g * (g.val : ℝ)) =
      -α * loadVarianceFin K x := by
    have hsplit : ∀ g : Fin (K + 1),
        α * ((∑ j : Fin (K + 1), (j.val : ℝ) * x j) - (g.val : ℝ)) * x g * (g.val : ℝ) =
          α * meanLoadFin K x * ((g.val : ℝ) * x g) - α * ((g.val : ℝ) ^ 2 * x g) := fun g => by
      unfold meanLoadFin; ring
    simp_rw [hsplit, sum_sub_distrib, ← mul_sum]
    unfold loadVarianceFin secondLoadFin meanLoadFin
    ring
  have hmut : (∑ g : Fin (K + 1),
      (if h : 0 < g.val then lam * x ⟨g.val - 1, by omega⟩ else 0) * (g.val : ℝ)) -
      (∑ g : Fin (K + 1), (if g.val < K then lam * x g else 0) * (g.val : ℝ)) =
      lam * (1 - x (Fin.last K)) := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
    simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, zero_mul, zero_add, Fin.val_succ,
      Nat.add_one_sub_one, Nat.zero_lt_succ, Fin.val_last, lt_self_iff_false, ↓reduceIte, add_zero]
    have hcast : (∑ i : Fin K,
        (if (i.castSucc : Fin (K + 1)).val < K then lam * x i.castSucc else 0) *
          ((i.castSucc : Fin (K + 1)).val : ℝ)) =
        ∑ i : Fin K, lam * x i.castSucc * (i.val : ℝ) := by
      refine sum_congr rfl fun i _ => ?_
      simp [Fin.val_castSucc, i.is_lt]
    rw [hcast, ← sum_sub_distrib]
    have hdiff : ∀ i : Fin K,
        lam * x ⟨i.val, by omega⟩ * (((i.val + 1 : ℕ) : ℝ)) -
          lam * x i.castSucc * (i.val : ℝ) = lam * x i.castSucc := fun i => by
      have heq : (⟨i.val, by omega⟩ : Fin (K + 1)) = i.castSucc := rfl
      rw [heq, Nat.cast_add, Nat.cast_one]
      ring
    simp_rw [hdiff, ← mul_sum]
    have hsum : (∑ i : Fin K, x i.castSucc) = 1 - x (Fin.last K) := by
      have h := hx.2
      rw [Fin.sum_univ_castSucc] at h
      linarith
    rw [hsum]
  linarith

theorem apTruncated_meanLoad_exp_ville
    {K : ℕ} {α lam : ℝ} (hα : 0 < α) (hlam : 0 ≤ lam)
    {y : Fin (K + 1) → ℝ} (hy : y ∈ loadSimplex K)
    {P : Measure C(ℝ≥0, Fin (K + 1) → ℝ)} (hP : IsAPTruncatedDiffusionLaw K α lam y P)
    (t0 : ℝ≥0) {L : ℝ} (hL : 0 < L) :
    P {w | ∃ s : ℝ≥0, s ≤ t0 ∧
        meanLoadFin K y + lam * (t0 : ℝ) + L < meanLoadFin K (w s)} ≤
      ENNReal.ofReal (Real.exp (-α * L)) := by
  let _ := hP.isProbabilityMeasure
  have _ := hy
  have _ := hL
  let c : Fin (K + 1) → ℝ := fun k => (k.val : ℝ)
  let φ : ℝ → ℝ := fun u => Real.exp (α * (u - meanLoadFin K y))
  have hφC : ContDiff ℝ 2 φ := by dsimp [φ]; fun_prop
  have hφd (u : ℝ) : deriv φ u = α * φ u := by
    have hd : HasDerivAt φ (α * φ u) u := by
      have h1 : HasDerivAt (fun v : ℝ => α * (v - meanLoadFin K y)) α u := by
        simpa only [mul_one] using ((hasDerivAt_id' u).sub_const (meanLoadFin K y)).const_mul α
      simpa only [φ, mul_comm] using h1.exp
    exact hd.deriv
  have hφdd (u : ℝ) : deriv (deriv φ) u = α ^ 2 * φ u := by
    have heq : deriv φ = fun v => α * φ v := funext hφd
    rw [heq]
    have hd : HasDerivAt (fun v : ℝ => α * φ v) (α ^ 2 * φ u) u := by
      have h1 : HasDerivAt φ (α * φ u) u := by
        have h2 : HasDerivAt (fun v : ℝ => α * (v - meanLoadFin K y)) α u := by
          simpa only [mul_one] using ((hasDerivAt_id' u).sub_const (meanLoadFin K y)).const_mul α
        simpa only [φ, mul_comm] using h2.exp
      simpa only [sq, mul_assoc] using h1.const_mul α
    exact hd.deriv
  have hopLe (x : Fin (K + 1) → ℝ) (hx : x ∈ loadSimplex K) :
      apLinearOp K α lam c φ x ≤ α * lam * φ (meanLoadFin K x) := by
    have hq : apLinearQuad c x = loadVarianceFin K x := by
      rw [apLinearQuad_eq]
      rfl
    have hd := apLinearDrift_meanLoadFin K α lam hx
    unfold apLinearOp
    change apLinearQuad c x * deriv (deriv φ) (meanLoadFin K x) +
      apLinearDrift K α lam c x * deriv φ (meanLoadFin K x) ≤ _
    rw [hq, hd, hφd, hφdd]
    have hcalc : loadVarianceFin K x * (α ^ 2 * φ (meanLoadFin K x)) +
        (lam * (1 - x (Fin.last K)) - α * loadVarianceFin K x) * (α * φ (meanLoadFin K x)) =
        α * lam * (1 - x (Fin.last K)) * φ (meanLoadFin K x) := by ring
    rw [hcalc]
    have hxK : 0 ≤ x (Fin.last K) := hx.1 (Fin.last K)
    have hφpos : 0 < φ (meanLoadFin K x) := Real.exp_pos _
    have hmul : α * lam * (1 - x (Fin.last K)) ≤ α * lam := by
      have h1 : 1 - x (Fin.last K) ≤ 1 := sub_le_self 1 hxK
      exact (mul_le_mul_of_nonneg_left h1 (mul_nonneg hα.le hlam)).trans_eq (mul_one _)
    exact mul_le_mul_of_nonneg_right hmul hφpos.le
  let S : ℝ≥0 → (Fin (K + 1) → ℝ) → ℝ := fun t x =>
    Real.exp (-α * lam * (t : ℝ)) * φ (meanLoadFin K x)
  have hSc : Continuous (Function.uncurry S) := by
    change Continuous fun p : ℝ≥0 × (Fin (K + 1) → ℝ) =>
      Real.exp (-α * lam * (p.1 : ℝ)) * φ (meanLoadFin K p.2)
    exact (Real.continuous_exp.comp
      (continuous_const.mul (NNReal.continuous_coe.comp continuous_fst))).mul
      (hφC.continuous.comp ((continuous_meanLoadFin K).comp continuous_snd))
  have hNonneg : ∀ᵐ w ∂P, ∀ t : ℝ≥0, t ≤ t0 → 0 ≤ S t (w t) :=
    Eventually.of_forall fun w t _ => mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
  have hStart : ∀ᵐ w ∂P, S 0 (w 0) = 1 := by
    filter_upwards [hP.start_ae] with w hw
    simp [S, φ, hw]
  obtain ⟨Bφ, hBφ⟩ := (isCompact_loadSimplex K).exists_bound_of_continuousOn
    (hφC.continuous.comp (continuous_meanLoadFin K)).continuousOn
  have hφi (t : ℝ≥0) :
      Integrable (fun w : C(ℝ≥0, Fin (K + 1) → ℝ) => φ (meanLoadFin K (w t))) P := by
    refine Integrable.of_bound
      (hφC.continuous.comp ((continuous_meanLoadFin K).comp
        (continuous_eval_const t))).aestronglyMeasurable |Bφ| ?_
    filter_upwards [hP.mem_ae] with w hw
    exact (hBφ _ (hw t)).trans (le_abs_self Bφ)
  have hInt (t : ℝ≥0) (_ : t ≤ t0) : Integrable (fun w => S t (w t)) P :=
    (hφi t).const_mul (Real.exp (-α * lam * (t : ℝ)))
  have hAc : Continuous (apLinearOp K α lam c φ) := by
    unfold apLinearOp apLinearQuad apLinearDrift
    have h1 : Continuous (deriv φ) := by
      have heq : deriv φ = fun v => α * φ v := funext hφd
      rw [heq]; exact continuous_const.mul hφC.continuous
    have h2 : Continuous (deriv (deriv φ)) := by
      have heq : deriv (deriv φ) = fun v => α ^ 2 * φ v := funext hφdd
      rw [heq]; exact continuous_const.mul hφC.continuous
    refine ((continuous_finsetSum _ fun g _ => continuous_finsetSum _ fun k _ =>
      (((continuous_apply g).mul (continuous_const.sub (continuous_apply k))).mul
        continuous_const).mul continuous_const).mul (h2.comp (continuous_meanLoadFin K))).add ?_
    exact (continuous_finsetSum _ fun g _ =>
      (MvPolynomial.continuous_eval _).mul continuous_const).mul
      (h1.comp (continuous_meanLoadFin K))
  obtain ⟨DA, hDA⟩ := (isCompact_loadSimplex K).exists_bound_of_continuousOn hAc.continuousOn
  have hSuper : ∀ s t : ℝ≥0, s ≤ t → t ≤ t0 →
      ∀ (k : ℕ) (r : Fin k → ℝ≥0), (∀ j, r j ≤ s) →
      ∀ h : (Fin k → Fin (K + 1) → ℝ) →ᵇ ℝ,
        (∀ z, 0 ≤ h z) →
        (∫ w, (S t (w t) - S s (w s)) * h (fun j => w (r j)) ∂P) ≤ 0 := by
    intro s t hst ht0 k r hr h hnon
    let H : C(ℝ≥0, Fin (K + 1) → ℝ) → ℝ := fun w => h (fun j => w (r j))
    have hHc : Continuous H := h.continuous.comp (continuous_pi fun j => continuous_eval_const _)
    have hHb : ∀ᵐ w ∂P, ‖H w‖ ≤ ‖h‖ := ae_of_all _ fun w => h.norm_coe_le_norm _
    let F : ℝ → ℝ := fun u => ∫ w, φ (meanLoadFin K (w u.toNNReal)) * H w ∂P
    let G : ℝ → ℝ := fun u => ∫ w, apLinearOp K α lam c φ (w u.toNNReal) * H w ∂P
    have hFi (u : ℝ) : Integrable (fun w => φ (meanLoadFin K (w u.toNNReal)) * H w) P :=
      (hφi u.toNNReal).mul_bdd hHc.aestronglyMeasurable hHb
    have hAi (u : ℝ) : Integrable (fun w => apLinearOp K α lam c φ (w u.toNNReal) * H w) P := by
      have ha0 : Integrable (fun w : C(ℝ≥0, Fin (K + 1) → ℝ) =>
          apLinearOp K α lam c φ (w u.toNNReal)) P := by
        refine Integrable.of_bound
          (hAc.comp (continuous_eval_const u.toNNReal)).aestronglyMeasurable |DA| ?_
        filter_upwards [hP.mem_ae] with w hw
        exact (hDA _ (hw _)).trans (le_abs_self DA)
      exact ha0.mul_bdd hHc.aestronglyMeasurable hHb
    have hGc : Continuous G := by
      refine continuous_of_dominated
        (fun u => (hAi u).aestronglyMeasurable)
        (fun u => hP.mem_ae.mono fun w hw => by
          rw [norm_mul]
          exact mul_le_mul ((hDA _ (hw _)).trans (le_abs_self DA)) (h.norm_coe_le_norm _)
            (norm_nonneg _) (abs_nonneg DA))
        (integrable_const (|DA| * ‖h‖))
        (Eventually.of_forall fun w =>
          (hAc.comp (w.continuous.comp continuous_real_toNNReal)).mul continuous_const)
    have hDyn (v : ℝ≥0) (hsv : s ≤ v) : F v = F s + ∫ u in (s : ℝ)..(v : ℝ), G u := by
      have hm := martingale_comp_linear hP c hφC s v hsv k r hr h
      have hJc : Continuous fun w : C(ℝ≥0, Fin (K + 1) → ℝ) =>
          ∫ u in (s : ℝ)..(v : ℝ), apLinearOp K α lam c φ (w u.toNNReal) :=
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (f := fun (w : C(ℝ≥0, Fin (K + 1) → ℝ)) (u : ℝ) =>
            apLinearOp K α lam c φ (w u.toNNReal))
          (hAc.comp (continuous_eval.comp
            (continuous_fst.prodMk (continuous_real_toNNReal.comp continuous_snd)))) _ _
      have hJi : Integrable (fun w : C(ℝ≥0, Fin (K + 1) → ℝ) =>
          (∫ u in (s : ℝ)..(v : ℝ), apLinearOp K α lam c φ (w u.toNNReal)) * H w) P := by
        refine Integrable.of_bound (hJc.mul hHc).aestronglyMeasurable
          (|DA| * |(v : ℝ) - s| * ‖h‖) ?_
        filter_upwards [hP.mem_ae] with w hw
        rw [norm_mul]
        exact mul_le_mul
          (intervalIntegral.norm_integral_le_of_norm_le_const fun u _ =>
            (hDA _ (hw _)).trans (le_abs_self DA))
          (h.norm_coe_le_norm _) (norm_nonneg _) (by positivity)
      have hswap : (∫ w, (∫ u in (s : ℝ)..(v : ℝ),
          apLinearOp K α lam c φ (w u.toNNReal)) * H w ∂P) =
          ∫ u in (s : ℝ)..(v : ℝ), G u := by
        have hmul (w : C(ℝ≥0, Fin (K + 1) → ℝ)) :
            (∫ u in (s : ℝ)..(v : ℝ), apLinearOp K α lam c φ (w u.toNNReal)) * H w =
            ∫ u in (s : ℝ)..(v : ℝ), apLinearOp K α lam c φ (w u.toNNReal) * H w := by
          rw [intervalIntegral.integral_mul_const]
        simp_rw [hmul, intervalIntegral.integral_of_le (show (s : ℝ) ≤ v from hsv)]
        refine integral_integral_swap ?_
        have hjoint : Continuous fun p : C(ℝ≥0, Fin (K + 1) → ℝ) × ℝ =>
            apLinearOp K α lam c φ (p.1 p.2.toNNReal) * H p.1 :=
          (hAc.comp (continuous_eval.comp
            (continuous_fst.prodMk (continuous_real_toNNReal.comp continuous_snd)))).mul
            (hHc.comp continuous_fst)
        refine Integrable.of_bound hjoint.aestronglyMeasurable (|DA| * ‖h‖) ?_
        have hprod : ∀ᵐ p : C(ℝ≥0, Fin (K + 1) → ℝ) × ℝ
            ∂P.prod (volume.restrict (Ioc (s : ℝ) (v : ℝ))),
            ∀ r : ℝ≥0, p.1 r ∈ loadSimplex K :=
          Measure.quasiMeasurePreserving_fst.ae hP.mem_ae
        filter_upwards [hprod] with p hp
        change ‖apLinearOp K α lam c φ (p.1 p.2.toNNReal) * H p.1‖ ≤ |DA| * ‖h‖
        rw [norm_mul]
        exact mul_le_mul ((hDA _ (hp _)).trans (le_abs_self DA)) (h.norm_coe_le_norm _)
          (norm_nonneg _) (abs_nonneg DA)
      have h1 : Integrable (fun w => φ (meanLoadFin K (w v)) * H w) P := by
        simpa only [Real.toNNReal_coe] using hFi v
      have h0 : Integrable (fun w => φ (meanLoadFin K (w s)) * H w) P := by
        simpa only [Real.toNNReal_coe] using hFi s
      have h10 : Integrable (fun w =>
          φ (meanLoadFin K (w v)) * H w - φ (meanLoadFin K (w s)) * H w) P := h1.sub h0
      have hrew : (fun w => (φ (∑ k : Fin (K + 1), c k * w v k) -
          φ (∑ k : Fin (K + 1), c k * w s k) -
          ∫ u in (s : ℝ)..(v : ℝ), apLinearOp K α lam c φ (w u.toNNReal)) * H w) =
          fun w => (φ (meanLoadFin K (w v)) * H w - φ (meanLoadFin K (w s)) * H w) -
            (∫ u in (s : ℝ)..(v : ℝ), apLinearOp K α lam c φ (w u.toNNReal)) * H w := by
        ext w
        dsimp only [c, meanLoadFin]
        ring
      change (∫ w, (φ (∑ k : Fin (K + 1), c k * w v k) -
          φ (∑ k : Fin (K + 1), c k * w s k) -
          ∫ u in (s : ℝ)..(v : ℝ), apLinearOp K α lam c φ (w u.toNNReal)) * H w ∂P) = 0 at hm
      rw [hrew, integral_sub h10 hJi, integral_sub h1 h0, hswap] at hm
      have hv' : F v = ∫ w, φ (meanLoadFin K (w v)) * H w ∂P := by
        simp only [F, Real.toNNReal_coe]
      have hs' : F s = ∫ w, φ (meanLoadFin K (w s)) * H w ∂P := by
        simp only [F, Real.toNNReal_coe]
      linarith
    let Φ : ℝ → ℝ := fun u => F s + ∫ r in (s : ℝ)..u, G r
    have hΦeq (u : ℝ) (hsu : (s : ℝ) ≤ u) : Φ u = F u := by
      have hu0 : 0 ≤ u := s.coe_nonneg.trans hsu
      have h := hDyn u.toNNReal (by exact_mod_cast (show (s : ℝ) ≤ (u.toNNReal : ℝ) by
        rw [Real.coe_toNNReal u hu0]; exact hsu))
      rw [Real.coe_toNNReal u hu0] at h
      exact h.symm
    have hΦd (u : ℝ) : HasDerivAt Φ (G u) u :=
      ((hGc.integral_hasStrictDerivAt (s : ℝ) u).hasDerivAt).const_add (F s)
    have hΦc : Continuous Φ :=
      continuous_const.add
        (intervalIntegral.continuous_primitive (fun a b => hGc.intervalIntegrable a b) (s : ℝ))
    have hprodD (u : ℝ) :
        HasDerivAt (fun r : ℝ => Real.exp (-α * lam * r) * Φ r)
          (Real.exp (-α * lam * u) * (G u - α * lam * Φ u)) u := by
      have he1 : HasDerivAt (fun r : ℝ => Real.exp (-α * lam * r))
          (-α * lam * Real.exp (-α * lam * u)) u :=
        (((hasDerivAt_id u).const_mul (-α * lam)).exp).congr_deriv (by simp only [id_eq]; ring)
      exact (he1.mul (hΦd u)).congr_deriv (by ring)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (s : ℝ)) (b := (t : ℝ))
      (fun u _ => hprodD u)
      (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        (hGc.sub (continuous_const.mul hΦc))).intervalIntegrable s t)
    have hderivNonpos (u : ℝ) (hu : u ∈ uIcc (s : ℝ) (t : ℝ)) :
        Real.exp (-α * lam * u) * (G u - α * lam * Φ u) ≤ 0 := by
      rw [uIcc_of_le (show (s : ℝ) ≤ t from hst)] at hu
      rw [hΦeq u hu.1]
      have hGle : G u ≤ α * lam * F u := by
        dsimp only [G, F]
        rw [← integral_const_mul]
        refine integral_mono_ae (hAi u) ((hFi u).const_mul (α * lam)) ?_
        filter_upwards [hP.mem_ae] with w hw
        have h1 := hopLe (w u.toNNReal) (hw u.toNNReal)
        have h2 := mul_le_mul_of_nonneg_right h1 (hnon (fun j => w (r j)))
        linarith
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr hGle)
    have hIntNonpos :
        (∫ u in (s : ℝ)..(t : ℝ), Real.exp (-α * lam * u) * (G u - α * lam * Φ u)) ≤ 0 := by
      rw [intervalIntegral.integral_of_le (show (s : ℝ) ≤ t from hst)]
      exact integral_nonpos_of_ae (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu =>
        hderivNonpos u (uIcc_of_le (show (s : ℝ) ≤ t from hst) ▸ ⟨hu.1.le, hu.2⟩))
    have hdiff : Real.exp (-α * lam * (t : ℝ)) * F t - Real.exp (-α * lam * (s : ℝ)) * F s ≤ 0 := by
      rw [← hΦeq t hst, ← hΦeq s le_rfl, ← hftc]
      exact hIntNonpos
    have hrew : (∫ w, (S t (w t) - S s (w s)) * H w ∂P) =
        Real.exp (-α * lam * (t : ℝ)) * F t - Real.exp (-α * lam * (s : ℝ)) * F s := by
      have h1 : Integrable (fun w => S t (w t) * H w) P :=
        (hInt t ht0).mul_bdd hHc.aestronglyMeasurable hHb
      have h2 : Integrable (fun w => S s (w s) * H w) P :=
        (hInt s (hst.trans ht0)).mul_bdd hHc.aestronglyMeasurable hHb
      have heq : (fun w => (S t (w t) - S s (w s)) * H w) =
          fun w => S t (w t) * H w - S s (w s) * H w := by ext w; ring
      rw [heq, integral_sub h1 h2]
      have hFt : (∫ w, S t (w t) * H w ∂P) = Real.exp (-α * lam * (t : ℝ)) * F t := by
        dsimp only [S, F]
        simp_rw [mul_assoc, Real.toNNReal_coe]
        exact integral_const_mul _ _
      have hFs : (∫ w, S s (w s) * H w ∂P) = Real.exp (-α * lam * (s : ℝ)) * F s := by
        dsimp only [S, F]
        simp_rw [mul_assoc, Real.toNNReal_coe]
        exact integral_const_mul _ _
      rw [hFt, hFs]
    exact hrew.trans_le hdiff
  have hville := timeDep_supermartingale_crossing_le hP.isProbabilityMeasure t0 S hSc 1
    hNonneg hStart hInt hSuper (Real.exp (α * L)) (Real.exp_pos _)
  have hsub : {w : C(ℝ≥0, Fin (K + 1) → ℝ) | ∃ s : ℝ≥0, s ≤ t0 ∧
      meanLoadFin K y + lam * (t0 : ℝ) + L < meanLoadFin K (w s)} ⊆
      {w | ∃ s : ℝ≥0, s ≤ t0 ∧ Real.exp (α * L) < S s (w s)} := by
    rintro w ⟨s, hs0, hlt⟩
    refine ⟨s, hs0, ?_⟩
    dsimp only [S, φ]
    rw [← Real.exp_add]
    refine Real.exp_lt_exp.mpr ?_
    have hlamS : lam * (s : ℝ) ≤ lam * (t0 : ℝ) :=
      mul_le_mul_of_nonneg_left (show (s : ℝ) ≤ (t0 : ℝ) from hs0) hlam
    nlinarith
  have hexp : 1 / Real.exp (α * L) = Real.exp (-α * L) := by
    rw [one_div, ← Real.exp_neg, neg_mul]
  rw [hexp] at hville
  exact (measure_mono hsub).trans hville

end ExpVille

section SecondLoadReturn

private theorem apLinearQuad_nonneg {K : ℕ} (c : Fin (K + 1) → ℝ) {x : Fin (K + 1) → ℝ}
    (hx : x ∈ loadSimplex K) : 0 ≤ apLinearQuad c x := by
  rw [apLinearQuad_eq]
  set m : ℝ := ∑ g : Fin (K + 1), c g * x g
  have heq : (∑ g : Fin (K + 1), c g ^ 2 * x g) - m ^ 2 =
      ∑ g : Fin (K + 1), (c g - m) ^ 2 * x g := by
    have hterm : ∀ g : Fin (K + 1), (c g - m) ^ 2 * x g =
        c g ^ 2 * x g - 2 * m * (c g * x g) + m ^ 2 * x g := fun g => by ring
    simp_rw [hterm, sum_add_distrib, sum_sub_distrib, ← mul_sum, hx.2, mul_one]
    change _ = (∑ g : Fin (K + 1), c g ^ 2 * x g) - 2 * m * m + m ^ 2
    ring
  rw [heq]
  exact sum_nonneg fun g _ => mul_nonneg (sq_nonneg _) (hx.1 g)

private theorem secondLoadFin_sq_le_mean_mul_third {K : ℕ} {x : Fin (K + 1) → ℝ}
    (hx : x ∈ loadSimplex K) :
    (secondLoadFin K x) ^ 2 ≤
      meanLoadFin K x * (∑ k : Fin (K + 1), (k.val : ℝ) ^ 3 * x k) := by
  have hnn : 0 ≤ ∑ j : Fin (K + 1), ∑ k : Fin (K + 1),
      x j * x k * (j.val : ℝ) * (k.val : ℝ) * ((j.val : ℝ) - (k.val : ℝ)) ^ 2 :=
    sum_nonneg fun j _ => sum_nonneg fun k _ =>
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hx.1 j) (hx.1 k)) (Nat.cast_nonneg _))
        (Nat.cast_nonneg _)) (sq_nonneg _)
  have hexp : (∑ j : Fin (K + 1), ∑ k : Fin (K + 1),
      x j * x k * (j.val : ℝ) * (k.val : ℝ) * ((j.val : ℝ) - (k.val : ℝ)) ^ 2) =
      2 * (meanLoadFin K x * (∑ k : Fin (K + 1), (k.val : ℝ) ^ 3 * x k)) -
        2 * (secondLoadFin K x) ^ 2 := by
    have hterm : ∀ j k : Fin (K + 1),
        x j * x k * (j.val : ℝ) * (k.val : ℝ) * ((j.val : ℝ) - (k.val : ℝ)) ^ 2 =
          ((j.val : ℝ) ^ 3 * x j) * ((k.val : ℝ) * x k) +
            ((j.val : ℝ) * x j) * ((k.val : ℝ) ^ 3 * x k) -
            2 * (((j.val : ℝ) ^ 2 * x j) * ((k.val : ℝ) ^ 2 * x k)) := fun j k => by ring
    simp_rw [hterm, sum_sub_distrib, sum_add_distrib, ← mul_sum, ← sum_mul]
    unfold meanLoadFin secondLoadFin
    ring
  linarith

private theorem apLinearDrift_secondLoadFin_le (K : ℕ) (α : ℝ) {lam : ℝ} (hlam : 0 ≤ lam)
    {x : Fin (K + 1) → ℝ} (hx : x ∈ loadSimplex K) :
    apLinearDrift K α lam (fun k : Fin (K + 1) => (k.val : ℝ) ^ 2) x ≤
      lam * (2 * meanLoadFin K x + 1) -
        α * ((∑ k : Fin (K + 1), (k.val : ℝ) ^ 3 * x k) -
          meanLoadFin K x * secondLoadFin K x) := by
  unfold apLinearDrift
  simp_rw [eval_apTruncatedDrift, sub_mul, add_mul, sum_sub_distrib, sum_add_distrib]
  have hsel : (∑ g : Fin (K + 1),
      α * ((∑ j : Fin (K + 1), (j.val : ℝ) * x j) - (g.val : ℝ)) * x g * (g.val : ℝ) ^ 2) =
      -α * ((∑ k : Fin (K + 1), (k.val : ℝ) ^ 3 * x k) -
        meanLoadFin K x * secondLoadFin K x) := by
    have hsplit : ∀ g : Fin (K + 1),
        α * ((∑ j : Fin (K + 1), (j.val : ℝ) * x j) - (g.val : ℝ)) * x g * (g.val : ℝ) ^ 2 =
          α * meanLoadFin K x * ((g.val : ℝ) ^ 2 * x g) - α * ((g.val : ℝ) ^ 3 * x g) := fun g => by
      unfold meanLoadFin; ring
    simp_rw [hsplit, sum_sub_distrib, ← mul_sum]
    unfold secondLoadFin
    ring
  have hmut : (∑ g : Fin (K + 1),
      (if h : 0 < g.val then lam * x ⟨g.val - 1, by omega⟩ else 0) * (g.val : ℝ) ^ 2) -
      (∑ g : Fin (K + 1), (if g.val < K then lam * x g else 0) * (g.val : ℝ) ^ 2) ≤
      lam * (2 * meanLoadFin K x + 1) := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
    simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, zero_mul, zero_add, Fin.val_succ,
      Nat.add_one_sub_one, Nat.zero_lt_succ, Fin.val_last, lt_self_iff_false, ↓reduceIte, add_zero]
    have hcast : (∑ i : Fin K,
        (if (i.castSucc : Fin (K + 1)).val < K then lam * x i.castSucc else 0) *
          ((i.castSucc : Fin (K + 1)).val : ℝ) ^ 2) =
        ∑ i : Fin K, lam * x i.castSucc * (i.val : ℝ) ^ 2 := by
      refine sum_congr rfl fun i _ => ?_
      simp [Fin.val_castSucc, i.is_lt]
    rw [hcast, ← sum_sub_distrib]
    have hdiff : ∀ i : Fin K,
        lam * x ⟨i.val, by omega⟩ * (((i.val + 1 : ℕ) : ℝ)) ^ 2 -
          lam * x i.castSucc * (i.val : ℝ) ^ 2 =
        lam * (2 * ((i.castSucc : Fin (K + 1)).val : ℝ) * x i.castSucc + x i.castSucc) := by
      intro i
      have heq : (⟨i.val, by omega⟩ : Fin (K + 1)) = i.castSucc := rfl
      rw [heq, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
      ring
    simp_rw [hdiff]
    have hfull : (∑ k : Fin (K + 1), lam * (2 * (k.val : ℝ) * x k + x k)) =
        lam * (2 * meanLoadFin K x + 1) := by
      have hterm : ∀ k : Fin (K + 1), lam * (2 * (k.val : ℝ) * x k + x k) =
          (2 * lam) * ((k.val : ℝ) * x k) + lam * x k := fun k => by ring
      simp_rw [hterm, sum_add_distrib, ← mul_sum, hx.2, mul_one]
      unfold meanLoadFin
      ring
    rw [← hfull, Fin.sum_univ_castSucc]
    have hlast : 0 ≤ lam * (2 * ((Fin.last K).val : ℝ) * x (Fin.last K) + x (Fin.last K)) := by
      have hxK := hx.1 (Fin.last K)
      positivity
    linarith
  linarith

theorem apTruncated_secondLoad_return_bound
    {K : ℕ} {α lam R1 R2 : ℝ} (hα : 0 < α) (hlam : 0 < lam)
    (hR1 : 0 < R1) (hR2_1 : 2 * R1 ^ 2 ≤ R2) (hR2_2 : 1 ≤ R2)
    (hR2_3 : 64 * R1 * (1 + 2 * lam) / α ≤ R2)
    {y : Fin (K + 1) → ℝ} (hy : y ∈ loadSimplex K)
    {P : Measure C(ℝ≥0, Fin (K + 1) → ℝ)} (hP : IsAPTruncatedDiffusionLaw K α lam y P) :
    (∫ w, (∫ u in (0 : ℝ)..1,
      (if meanLoadFin K (w u.toNNReal) ≤ R1 ∧ R2 ≤ secondLoadFin K (w u.toNNReal)
        then (1 : ℝ) else 0)) ∂P) ≤ 1 / 8 := by
  let _ := hP.isProbabilityMeasure
  have _ := hy
  have hR2pos : 0 < R2 := lt_of_lt_of_le zero_lt_one hR2_2
  let c : Fin (K + 1) → ℝ := fun k => (k.val : ℝ) ^ 2
  let ρ : ℝ → ℝ := fun u =>
    R2 / 4 + (R2 + u - R2 / 4) * Real.smoothTransition (4 * (R2 + u) / R2 - 1)
  have hρpos (u : ℝ) : 0 < ρ u := by
    by_cases hu : R2 / 4 ≤ R2 + u
    · exact add_pos_of_pos_of_nonneg (by linarith)
        (mul_nonneg (sub_nonneg.mpr hu) (Real.smoothTransition.nonneg _))
    · have hh : 4 * (R2 + u) / R2 - 1 ≤ 0 := by
        have hs : 4 * (R2 + u) / R2 ≤ (1 : ℝ) := (div_le_iff₀ hR2pos).mpr (by linarith)
        linarith
      simp only [ρ, Real.smoothTransition.zero_of_nonpos hh, mul_zero, add_zero]
      linarith
  have hρeq (u : ℝ) (hu : R2 / 2 ≤ R2 + u) : ρ u = R2 + u := by
    have hh : 1 ≤ 4 * (R2 + u) / R2 - 1 := by
      have hs := (le_div_iff₀ hR2pos).mpr (show 2 * R2 ≤ 4 * (R2 + u) by linarith)
      linarith
    simp only [ρ, Real.smoothTransition.one_of_one_le hh, mul_one]
    ring
  have hρC : ContDiff ℝ 2 ρ := by
    apply ContDiff.add contDiff_const
    apply ContDiff.mul ((contDiff_const.add contDiff_id).sub contDiff_const)
    exact Real.smoothTransition.contDiff.comp (by fun_prop)
  let φ : ℝ → ℝ := fun u => R2 / ρ u
  have hφC : ContDiff ℝ 2 φ := contDiff_const.div hρC fun u => (hρpos u).ne'
  have hφev (u : ℝ) (hu : 0 ≤ u) : φ =ᶠ[𝓝 u] fun v => R2 / (R2 + v) := by
    filter_upwards [eventually_gt_nhds (show -(R2 / 2) < u by linarith)] with v hv
    simp only [φ, hρeq v (by linarith)]
  have hφval (u : ℝ) (hu : 0 ≤ u) : φ u = R2 / (R2 + u) := by
    simp only [φ, hρeq u (by linarith)]
  have hφ01 (u : ℝ) (hu : 0 ≤ u) : φ u ∈ Icc (0 : ℝ) 1 := by
    rw [hφval u hu]
    refine ⟨div_nonneg hR2pos.le (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩
  have hφd (u : ℝ) (hu : 0 ≤ u) : deriv φ u = -R2 / (R2 + u) ^ 2 := by
    rw [(hφev u hu).deriv_eq]
    have hden : R2 + u ≠ 0 := by linarith
    have hd : HasDerivAt (fun v : ℝ => R2 / (R2 + v)) (-R2 / (R2 + u) ^ 2) u := by
      have h1 : HasDerivAt (fun v : ℝ => R2 + v) 1 u := (hasDerivAt_id' u).const_add R2
      simpa only [zero_mul, mul_one, zero_sub] using (hasDerivAt_const u R2).fun_div h1 hden
    exact hd.deriv
  have hφdd (u : ℝ) (hu : 0 ≤ u) : deriv (deriv φ) u = 2 * R2 / (R2 + u) ^ 3 := by
    have hev : deriv φ =ᶠ[𝓝 u] fun v => -R2 / (R2 + v) ^ 2 := by
      filter_upwards [eventually_gt_nhds (show -(R2 / 2) < u by linarith)] with v hv
      have hv_ev : φ =ᶠ[𝓝 v] fun w => R2 / (R2 + w) := by
        filter_upwards [eventually_gt_nhds (show -(R2 / 2) < v by linarith)] with w hw
        simp only [φ, hρeq w (by linarith)]
      rw [hv_ev.deriv_eq]
      have hden : R2 + v ≠ 0 := by linarith
      have hd : HasDerivAt (fun w : ℝ => R2 / (R2 + w)) (-R2 / (R2 + v) ^ 2) v := by
        have h1 : HasDerivAt (fun w : ℝ => R2 + w) 1 v := (hasDerivAt_id' v).const_add R2
        simpa only [zero_mul, mul_one, zero_sub] using (hasDerivAt_const v R2).fun_div h1 hden
      exact hd.deriv
    rw [hev.deriv_eq]
    have hden : R2 + u ≠ 0 := by linarith
    have hd : HasDerivAt (fun v : ℝ => -R2 / (R2 + v) ^ 2) (2 * R2 / (R2 + u) ^ 3) u := by
      have h1 : HasDerivAt (fun v : ℝ => (R2 + v) ^ 2) (2 * (R2 + u)) u := by
        have hb : HasDerivAt (fun v : ℝ => R2 + v) 1 u := (hasDerivAt_id' u).const_add R2
        exact (hb.fun_pow 2).congr_deriv (by ring)
      have h2 := (hasDerivAt_const u (-R2)).fun_div h1 (pow_ne_zero 2 hden)
      refine h2.congr_deriv ?_
      field_simp [hden]
      ring
    exact hd.deriv
  have hopLower (x : Fin (K + 1) → ℝ) (hx : x ∈ loadSimplex K) :
      (α * R2 / (8 * R1)) *
          (if meanLoadFin K x ≤ R1 ∧ R2 ≤ secondLoadFin K x then (1 : ℝ) else 0) ≤
        apLinearOp K α lam c φ x + 2 * lam := by
    set M1 : ℝ := meanLoadFin K x
    set M2 : ℝ := secondLoadFin K x
    set M3 : ℝ := ∑ k : Fin (K + 1), (k.val : ℝ) ^ 3 * x k
    have hM1nn : 0 ≤ M1 := meanLoadFin_nonneg hx
    have hM2nn : 0 ≤ M2 := secondLoadFin_nonneg hx
    have hdenPos : 0 < R2 + M2 := by linarith
    have hqnn : 0 ≤ apLinearQuad c x := apLinearQuad_nonneg c hx
    have hddpos : 0 ≤ deriv (deriv φ) M2 := by
      rw [hφdd M2 hM2nn]; positivity
    have hdiffnn : 0 ≤ apLinearQuad c x * deriv (deriv φ) M2 := mul_nonneg hqnn hddpos
    have hdrift := apLinearDrift_secondLoadFin_le K α hlam.le hx
    have hdneg : deriv φ M2 ≤ 0 := by
      rw [hφd M2 hM2nn]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
    have hdriftMul :
        (lam * (2 * M1 + 1) - α * (M3 - M1 * M2)) * (-R2 / (R2 + M2) ^ 2) ≤
          apLinearDrift K α lam c x * deriv φ M2 := by
      rw [← hφd M2 hM2nn]
      exact mul_le_mul_of_nonpos_right hdrift hdneg
    have hmutBd : lam * R2 * (2 * M1 + 1) / (R2 + M2) ^ 2 ≤ 2 * lam := by
      rw [div_le_iff₀ (sq_pos_of_pos hdenPos)]
      have hM1sq : M1 ^ 2 ≤ M2 := meanLoadFin_sq_le_secondLoadFin hx
      have h2M1 : 2 * M1 + 1 ≤ 2 * (1 + M2) := by nlinarith [sq_nonneg (M1 - 1)]
      have hR2sq : R2 * (1 + M2) ≤ (R2 + M2) ^ 2 := by nlinarith
      have h1 : R2 * (2 * M1 + 1) ≤ 2 * (R2 + M2) ^ 2 := by nlinarith
      nlinarith
    have hM3ge : 0 ≤ M3 - M1 * M2 := by
      have h := fin_mean_mul_second_le_third hx.1 hx.2
      change M1 * M2 ≤ M3 at h
      linarith
    have hsplit : (lam * (2 * M1 + 1) - α * (M3 - M1 * M2)) * (-R2 / (R2 + M2) ^ 2) =
        -(lam * R2 * (2 * M1 + 1) / (R2 + M2) ^ 2) +
          α * R2 * (M3 - M1 * M2) / (R2 + M2) ^ 2 := by ring
    have hbase : α * R2 * (M3 - M1 * M2) / (R2 + M2) ^ 2 ≤
        apLinearOp K α lam c φ x + 2 * lam := by
      unfold apLinearOp
      change _ ≤ apLinearQuad c x * deriv (deriv φ) M2 +
        apLinearDrift K α lam c x * deriv φ M2 + 2 * lam
      linarith
    split_ifs with hcond
    · rw [mul_one]
      refine le_trans ?_ hbase
      rcases hcond with ⟨hM1le, hR2le⟩
      have hM2pos : 0 < M2 := lt_of_lt_of_le hR2pos hR2le
      have hcs : M2 ^ 2 ≤ M1 * M3 := secondLoadFin_sq_le_mean_mul_third hx
      have hM3nn : 0 ≤ M3 := sum_nonneg fun k _ => mul_nonneg (by positivity) (hx.1 k)
      have hM3ge1 : M2 ^ 2 / R1 ≤ M3 := by
        rw [div_le_iff₀ hR1]
        have h1 : M1 * M3 ≤ R1 * M3 := mul_le_mul_of_nonneg_right hM1le hM3nn
        linarith
      have hM1M2le : M1 * M2 ≤ M2 ^ 2 / (2 * R1) := by
        rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * R1)]
        have h1 : M1 * M2 ≤ R1 * M2 := mul_le_mul_of_nonneg_right hM1le hM2nn
        have h2 : 2 * R1 ^ 2 ≤ M2 := hR2_1.trans hR2le
        nlinarith
      have hgap : M2 ^ 2 / (2 * R1) ≤ M3 - M1 * M2 := by
        have heq : M2 ^ 2 / R1 - M2 ^ 2 / (2 * R1) = M2 ^ 2 / (2 * R1) := by ring
        linarith
      have hdenLe : (R2 + M2) ^ 2 ≤ 4 * M2 ^ 2 := by nlinarith
      have hnumLe : α * R2 * (M2 ^ 2 / (2 * R1)) ≤ α * R2 * (M3 - M1 * M2) :=
        mul_le_mul_of_nonneg_left hgap (mul_pos hα hR2pos).le
      have hstep : α * R2 / (8 * R1) = α * R2 * (M2 ^ 2 / (2 * R1)) / (4 * M2 ^ 2) := by
        field_simp [hR1.ne', hM2pos.ne']
        ring
      rw [hstep]
      exact (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hdenPos) hdenLe).trans
        (div_le_div_of_nonneg_right hnumLe (sq_nonneg _))
    · rw [mul_zero]
      exact le_trans (by positivity) hbase
  have hAc : Continuous (apLinearOp K α lam c φ) := by
    unfold apLinearOp apLinearQuad apLinearDrift
    have h1 : Continuous (deriv φ) :=
      ((contDiff_succ_iff_deriv (n := 1)).mp (show ContDiff ℝ (1 + 1) φ from hφC)).2.2.continuous
    have h2 : Continuous (deriv (deriv φ)) := continuous_deriv_deriv_of_contDiff_two hφC
    refine ((continuous_finsetSum _ fun g _ => continuous_finsetSum _ fun k _ =>
      (((continuous_apply g).mul (continuous_const.sub (continuous_apply k))).mul
        continuous_const).mul continuous_const).mul (h2.comp (continuous_secondLoadFin K))).add ?_
    exact (continuous_finsetSum _ fun g _ =>
      (MvPolynomial.continuous_eval _).mul continuous_const).mul
      (h1.comp (continuous_secondLoadFin K))
  obtain ⟨DA, hDA⟩ := (isCompact_loadSimplex K).exists_bound_of_continuousOn hAc.continuousOn
  have hm := martingale_comp_linear hP c hφC 0 1 zero_le 0 Fin.elim0
    (fun j => j.elim0) (BoundedContinuousFunction.const _ 1)
  simp only [BoundedContinuousFunction.const_apply, mul_one, NNReal.coe_zero, NNReal.coe_one] at hm
  have hφi (v : ℝ≥0) :
      Integrable (fun w : C(ℝ≥0, Fin (K + 1) → ℝ) => φ (secondLoadFin K (w v))) P := by
    refine Integrable.of_bound
      (hφC.continuous.comp ((continuous_secondLoadFin K).comp
        (continuous_eval_const v))).aestronglyMeasurable 1 ?_
    filter_upwards [hP.mem_ae] with w hw
    have h0 := hφ01 _ (secondLoadFin_nonneg (hw v))
    rw [Real.norm_eq_abs, abs_of_nonneg h0.1]
    exact h0.2
  have hJc : Continuous fun w : C(ℝ≥0, Fin (K + 1) → ℝ) =>
      ∫ u in (0 : ℝ)..1, apLinearOp K α lam c φ (w u.toNNReal) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (w : C(ℝ≥0, Fin (K + 1) → ℝ)) (u : ℝ) =>
        apLinearOp K α lam c φ (w u.toNNReal))
      (hAc.comp (continuous_eval.comp
        (continuous_fst.prodMk (continuous_real_toNNReal.comp continuous_snd)))) _ _
  have hJi : Integrable (fun w : C(ℝ≥0, Fin (K + 1) → ℝ) =>
      ∫ u in (0 : ℝ)..1, apLinearOp K α lam c φ (w u.toNNReal)) P := by
    refine Integrable.of_bound hJc.aestronglyMeasurable |DA| ?_
    filter_upwards [hP.mem_ae] with w hw
    simpa only [sub_zero, abs_one, mul_one] using
      intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) (C := |DA|)
        (fun u _ => (hDA _ (hw _)).trans (le_abs_self DA))
  have hIntOpLe : (∫ w, (∫ u in (0 : ℝ)..1, apLinearOp K α lam c φ (w u.toNNReal)) ∂P) ≤ 1 := by
    have h10 : Integrable (fun w : C(ℝ≥0, Fin (K + 1) → ℝ) =>
        φ (secondLoadFin K (w 1)) - φ (secondLoadFin K (w 0))) P := (hφi 1).sub (hφi 0)
    change (∫ w, ((φ (secondLoadFin K (w 1)) - φ (secondLoadFin K (w 0))) -
      ∫ u in (0 : ℝ)..1, apLinearOp K α lam c φ (w u.toNNReal)) ∂P) = 0 at hm
    rw [integral_sub h10 hJi] at hm
    have heq : (∫ w, (∫ u in (0 : ℝ)..1, apLinearOp K α lam c φ (w u.toNNReal)) ∂P) =
        ∫ w, (φ (secondLoadFin K (w 1)) - φ (secondLoadFin K (w 0))) ∂P := by linarith
    rw [heq]
    have hle := integral_mono_ae h10 (integrable_const (1 : ℝ))
      (hP.mem_ae.mono fun w hw => by
        have h1 := hφ01 _ (secondLoadFin_nonneg (hw 1))
        have h0 := hφ01 _ (secondLoadFin_nonneg (hw 0))
        linarith [h1.2, h0.1])
    simpa only [integral_const, probReal_univ, smul_eq_mul, one_mul] using hle
  let Sset : Set (C(ℝ≥0, Fin (K + 1) → ℝ) × ℝ) :=
    {p | meanLoadFin K (p.1 p.2.toNNReal) ≤ R1 ∧ R2 ≤ secondLoadFin K (p.1 p.2.toNNReal)}
  have hSclosed : IsClosed Sset := by
    have heval : Continuous fun p : C(ℝ≥0, Fin (K + 1) → ℝ) × ℝ => p.1 p.2.toNNReal :=
      continuous_eval.comp (continuous_fst.prodMk (continuous_real_toNNReal.comp continuous_snd))
    exact (isClosed_le ((continuous_meanLoadFin K).comp heval) continuous_const).inter
      (isClosed_le continuous_const ((continuous_secondLoadFin K).comp heval))
  let ind : C(ℝ≥0, Fin (K + 1) → ℝ) → ℝ → ℝ := fun w u =>
    if meanLoadFin K (w u.toNNReal) ≤ R1 ∧ R2 ≤ secondLoadFin K (w u.toNNReal) then 1 else 0
  have hindProd : Integrable (Function.uncurry ind) (P.prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
    have hmeas : Measurable (Function.uncurry ind) := by
      have heq : Function.uncurry ind = Sset.indicator (fun _ => (1 : ℝ)) := by
        ext ⟨w, u⟩
        simp only [Function.uncurry, ind, Set.indicator_apply, Set.mem_ofPred_eq, Sset]
      rw [heq]
      exact measurable_const.indicator hSclosed.measurableSet
    refine Integrable.of_bound hmeas.aestronglyMeasurable 1 (Eventually.of_forall fun p => ?_)
    change ‖ind p.1 p.2‖ ≤ 1
    dsimp only [ind]
    split_ifs <;> simp
  have hindInt : Integrable (fun w => ∫ u in (0 : ℝ)..1, ind w u) P := by
    simp_rw [intervalIntegral.integral_of_le zero_le_one]
    exact hindProd.integral_prod_left
  have hmonoP : (α * R2 / (8 * R1)) * (∫ w, (∫ u in (0 : ℝ)..1, ind w u) ∂P) ≤ 1 + 2 * lam := by
    rw [← integral_const_mul]
    have hpt : ∀ᵐ w ∂P,
        (α * R2 / (8 * R1)) * (∫ u in (0 : ℝ)..1, ind w u) ≤
          (∫ u in (0 : ℝ)..1, apLinearOp K α lam c φ (w u.toNNReal)) + 2 * lam := by
      filter_upwards [hP.mem_ae] with w hw
      rw [← intervalIntegral.integral_const_mul]
      have hconst : (∫ u in (0 : ℝ)..1, apLinearOp K α lam c φ (w u.toNNReal)) + 2 * lam =
          ∫ u in (0 : ℝ)..1, (apLinearOp K α lam c φ (w u.toNNReal) + 2 * lam) := by
        have hadd := intervalIntegral.integral_add
          (f := fun u : ℝ => apLinearOp K α lam c φ (w u.toNNReal))
          (g := fun _ : ℝ => 2 * lam) (a := (0 : ℝ)) (b := 1) (μ := volume)
          ((hAc.comp (w.continuous.comp continuous_real_toNNReal)).intervalIntegrable 0 1)
          intervalIntegrable_const
        simpa using hadd.symm
      rw [hconst]
      have hindI : IntervalIntegrable (fun u => (α * R2 / (8 * R1)) * ind w u) volume 0 1 := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
        have hSw : IsClosed {u : ℝ | meanLoadFin K (w u.toNNReal) ≤ R1 ∧
            R2 ≤ secondLoadFin K (w u.toNNReal)} :=
          (isClosed_le ((continuous_meanLoadFin K).comp
            (w.continuous.comp continuous_real_toNNReal)) continuous_const).inter
            (isClosed_le continuous_const ((continuous_secondLoadFin K).comp
              (w.continuous.comp continuous_real_toNNReal)))
        have hmw : Measurable fun u => ind w u := by
          have heq : (fun u => ind w u) =
              {u : ℝ | meanLoadFin K (w u.toNNReal) ≤ R1 ∧
                R2 ≤ secondLoadFin K (w u.toNNReal)}.indicator (fun _ => (1 : ℝ)) := by
            ext u; simp only [ind, Set.indicator_apply, Set.mem_ofPred_eq]
          rw [heq]
          exact measurable_const.indicator hSw.measurableSet
        refine Integrable.const_mul (Integrable.of_bound hmw.aestronglyMeasurable 1
          (Eventually.of_forall fun u => by dsimp [ind]; split_ifs <;> simp)) _
      have hopI : IntervalIntegrable (fun u => apLinearOp K α lam c φ (w u.toNNReal) + 2 * lam)
          volume 0 1 :=
        ((hAc.comp (w.continuous.comp continuous_real_toNNReal)).add
          continuous_const).intervalIntegrable 0 1
      exact intervalIntegral.integral_mono_on zero_le_one hindI hopI fun u _ =>
        hopLower (w u.toNNReal) (hw u.toNNReal)
    have hJi2 : Integrable (fun w : C(ℝ≥0, Fin (K + 1) → ℝ) =>
        (∫ u in (0 : ℝ)..1, apLinearOp K α lam c φ (w u.toNNReal)) + 2 * lam) P :=
      hJi.add (integrable_const (2 * lam))
    have hle := integral_mono_ae (hindInt.const_mul _) hJi2 hpt
    have haddP : (∫ w, ((∫ u in (0 : ℝ)..1, apLinearOp K α lam c φ (w u.toNNReal)) + 2 * lam) ∂P) =
        (∫ w, (∫ u in (0 : ℝ)..1, apLinearOp K α lam c φ (w u.toNNReal)) ∂P) + 2 * lam := by
      rw [integral_add hJi (integrable_const (2 * lam)), integral_const, probReal_univ,
        smul_eq_mul, one_mul]
    rw [haddP] at hle
    linarith
  have hcoef : 8 * (1 + 2 * lam) ≤ α * R2 / (8 * R1) := by
    rw [div_le_iff₀ hα] at hR2_3
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 8 * R1)]
    linarith
  have hI0 : 0 ≤ ∫ w, (∫ u in (0 : ℝ)..1, ind w u) ∂P :=
    integral_nonneg fun w => intervalIntegral.integral_nonneg zero_le_one fun u _ => by
      dsimp only [ind]; split_ifs <;> norm_num
  have hmul8 : 8 * (1 + 2 * lam) * (∫ w, (∫ u in (0 : ℝ)..1, ind w u) ∂P) ≤ 1 + 2 * lam :=
    (mul_le_mul_of_nonneg_right hcoef hI0).trans hmonoP
  have h12pos : 0 < 1 + 2 * lam := by linarith
  have hfinal : 8 * (∫ w, (∫ u in (0 : ℝ)..1, ind w u) ∂P) ≤ 1 := by nlinarith
  linarith

end SecondLoadReturn

end Rhone.Diffusion.AudiffrenPardouxInfiniteLaw
