/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.Polynomial.SimplexPolynomialDriftUniqueness
public import Rhone.Diffusion.TwoLocusMoran
public import Rhone.Diffusion.Boundary.ContinuousCylinderLowerAbsorption
public import Rhone.Diffusion.Boundary.BoundaryTimeOccupation
public import Rhone.Diffusion.GeneratorC2
public import Rhone.MarkovChain.PathProduct
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Measure.DiracProba
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Topology.ContinuousMap.Weierstrass
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

/-!
# Audiffren–Pardoux truncated load-class diffusion on the finite simplex

Source: audiffren_pardoux2013, eq. (1.1), Theorems 1 and 2, pp. 2–3 of arXiv:1303.2037v1. -/

@[expose] public section

namespace Rhone.Diffusion

open MeasureTheory Filter Topology Set Finset MvPolynomial MarkovChain Probability
open scoped NNReal ENNReal BoundedContinuousFunction Polynomial

/-- Source: audiffren_pardoux2013, eq. (1.1). -/
def loadSimplex (K : ℕ) : Set (Fin (K + 1) → ℝ) :=
  {x | (∀ k, 0 ≤ x k) ∧ ∑ k, x k = 1}

/-- Source: audiffren_pardoux2013, eq. (1.1). -/
theorem loadSimplex_subset_cube (K : ℕ) : loadSimplex K ⊆ cube (Fin (K + 1)) := by
  intro x hx k _
  exact ⟨hx.1 k, (Finset.single_le_sum (fun j _ => hx.1 j) (Finset.mem_univ k)).trans_eq hx.2⟩

/-- Source: audiffren_pardoux2013, eq. (1.1). -/
theorem isClosed_loadSimplex (K : ℕ) : IsClosed (loadSimplex K) := by
  have h1 : IsClosed {x : Fin (K + 1) → ℝ | ∀ k, 0 ≤ x k} := by
    have heq : {x : Fin (K + 1) → ℝ | ∀ k, 0 ≤ x k} =
        ⋂ k : Fin (K + 1), {x | (0 : ℝ) ≤ x k} := by
      ext x; simp
    rw [heq]
    exact isClosed_iInter fun k => isClosed_Ici.preimage (continuous_apply k)
  have h2 : IsClosed {x : Fin (K + 1) → ℝ | ∑ k, x k = 1} :=
    isClosed_eq (continuous_finsetSum _ fun k _ => continuous_apply k) continuous_const
  exact h1.inter h2

/-- Source: audiffren_pardoux2013, eq. (1.1). -/
theorem isCompact_loadSimplex (K : ℕ) : IsCompact (loadSimplex K) :=
  isCompact_cube.of_isClosed_subset (isClosed_loadSimplex K) (loadSimplex_subset_cube K)

/-- Source: audiffren_pardoux2013, eq. (1.1). -/
theorem convex_loadSimplex (K : ℕ) : Convex ℝ (loadSimplex K) := by
  have hp : Convex ℝ (Set.pi (univ : Set (Fin (K + 1))) fun _ => Ici (0 : ℝ)) :=
    convex_pi fun _ _ => convex_Ici 0
  have hs : Convex ℝ {x : Fin (K + 1) → ℝ | ∑ k, x k = 1} := by
    convert (convex_singleton (1 : ℝ)).linear_preimage
      (∑ k : Fin (K + 1), (LinearMap.proj k : (Fin (K + 1) → ℝ) →ₗ[ℝ] ℝ)) using 1
    ext x
    simp
  convert hp.inter hs using 1
  ext x
  simp only [loadSimplex, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_pi, Set.mem_univ,
    forall_true_left, Set.mem_Ici]

/-- Source: audiffren_pardoux2013, eq. (1.1). -/
noncomputable def meanLoadPoly (K : ℕ) : MvPolynomial (Fin (K + 1)) ℝ :=
  ∑ j : Fin (K + 1), MvPolynomial.C (j.val : ℝ) * MvPolynomial.X j

/-- Source: audiffren_pardoux2013, eq. (1.1). -/
theorem eval_meanLoadPoly (K : ℕ) (x : Fin (K + 1) → ℝ) :
    MvPolynomial.eval x (meanLoadPoly K) = ∑ j : Fin (K + 1), (j.val : ℝ) * x j := by
  simp [meanLoadPoly]

/-- Source: audiffren_pardoux2013, eq. (1.1). -/
noncomputable def apTruncatedDrift (K : ℕ) (α lam : ℝ) (k : Fin (K + 1)) :
    MvPolynomial (Fin (K + 1)) ℝ :=
  MvPolynomial.C α * (meanLoadPoly K - MvPolynomial.C (k.val : ℝ)) * MvPolynomial.X k +
    (if h : 0 < k.val then MvPolynomial.C lam * MvPolynomial.X ⟨k.val - 1, by omega⟩ else 0) -
    (if k.val < K then MvPolynomial.C lam * MvPolynomial.X k else 0)

/-- Source: audiffren_pardoux2013, eq. (1.1). -/
theorem eval_apTruncatedDrift (K : ℕ) (α lam : ℝ) (x : Fin (K + 1) → ℝ) (k : Fin (K + 1)) :
    MvPolynomial.eval x (apTruncatedDrift K α lam k) =
      α * ((∑ j : Fin (K + 1), (j.val : ℝ) * x j) - (k.val : ℝ)) * x k +
        (if h : 0 < k.val then lam * x ⟨k.val - 1, by omega⟩ else 0) -
        (if k.val < K then lam * x k else 0) := by
  unfold apTruncatedDrift
  rw [map_sub, map_add, map_mul, map_mul, map_sub, eval_C, eval_C, eval_X, eval_meanLoadPoly]
  congr 1
  · congr 1
    split_ifs <;> simp
  · split_ifs <;> simp

/-- Source: audiffren_pardoux2013, eq. (1.1). -/
theorem sum_eval_apTruncatedDrift (K : ℕ) (α lam : ℝ) {x : Fin (K + 1) → ℝ}
    (hx : ∑ k, x k = 1) :
    ∑ k : Fin (K + 1), MvPolynomial.eval x (apTruncatedDrift K α lam k) = 0 := by
  simp_rw [eval_apTruncatedDrift, sum_sub_distrib, sum_add_distrib]
  have hsel :
      (∑ k : Fin (K + 1),
        α * ((∑ j : Fin (K + 1), (j.val : ℝ) * x j) - (k.val : ℝ)) * x k) = 0 := by
    have hsplit : ∀ k : Fin (K + 1),
        α * ((∑ j : Fin (K + 1), (j.val : ℝ) * x j) - (k.val : ℝ)) * x k =
          α * (∑ j : Fin (K + 1), (j.val : ℝ) * x j) * x k - α * ((k.val : ℝ) * x k) := fun k => by
      ring
    simp_rw [hsplit, sum_sub_distrib, ← mul_sum, hx, mul_one, sub_self]
  have hmut :
      (∑ k : Fin (K + 1), if h : 0 < k.val then lam * x ⟨k.val - 1, by omega⟩ else 0) =
        ∑ k : Fin (K + 1), if k.val < K then lam * x k else 0 := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
    simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, zero_add, Fin.val_succ,
      Nat.add_one_sub_one, Nat.zero_lt_succ, Fin.val_last, lt_self_iff_false, ↓reduceIte, add_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Fin.val_castSucc, i.is_lt, ↓reduceIte]
    rfl
  linarith

/-- Source: audiffren_pardoux2013, eq. (1.1). -/
theorem eval_apTruncatedDrift_zero {K : ℕ} (hK : 1 ≤ K) (α lam : ℝ) (x : Fin (K + 1) → ℝ) :
    MvPolynomial.eval x (apTruncatedDrift K α lam 0) =
      α * (∑ j : Fin (K + 1), (j.val : ℝ) * x j) * x 0 - lam * x 0 := by
  rw [eval_apTruncatedDrift]
  have hlt : 0 < K := by omega
  simp [hlt]

/-- Source: audiffren_pardoux2013, eq. (1.1). -/
theorem eval_apTruncatedDrift_zero_le {K : ℕ} (hK : 1 ≤ K) {α lam : ℝ} (hα : 0 ≤ α)
    {x : Fin (K + 1) → ℝ} (hx : x ∈ loadSimplex K) :
    MvPolynomial.eval x (apTruncatedDrift K α lam 0) ≤
      α * (K : ℝ) * x 0 * (1 - x 0) - lam * x 0 := by
  rw [eval_apTruncatedDrift_zero hK]
  have hmean : (∑ j : Fin (K + 1), (j.val : ℝ) * x j) ≤ (K : ℝ) * (1 - x 0) := by
    rw [← add_sum_erase univ (fun j : Fin (K + 1) => (j.val : ℝ) * x j) (mem_univ 0)]
    simp only [Fin.val_zero, Nat.cast_zero, zero_mul, zero_add]
    have hle : (∑ j ∈ univ.erase (0 : Fin (K + 1)), (j.val : ℝ) * x j) ≤
        ∑ j ∈ univ.erase (0 : Fin (K + 1)), (K : ℝ) * x j := by
      refine sum_le_sum fun j _ => ?_
      have hj : (j.val : ℝ) ≤ (K : ℝ) := by exact_mod_cast (show j.val ≤ K by omega)
      exact mul_le_mul_of_nonneg_right hj (hx.1 j)
    have hrest : (∑ j ∈ univ.erase (0 : Fin (K + 1)), x j) = 1 - x 0 := by
      have h := hx.2
      rw [← add_sum_erase univ x (mem_univ 0)] at h
      linarith
    rw [← mul_sum, hrest] at hle
    exact hle
  have hmul := mul_le_mul_of_nonneg_left hmean (mul_nonneg hα (hx.1 0))
  linarith

/-- Source: audiffren_pardoux2013, eq. (1.1). -/
theorem neg_mul_le_eval_apTruncatedDrift (K : ℕ) {α lam : ℝ} (hα : 0 ≤ α) (hlam : 0 ≤ lam)
    {x : Fin (K + 1) → ℝ} (hx : x ∈ loadSimplex K) (k : Fin (K + 1)) :
    -(α * (K : ℝ) + lam) * x k ≤ MvPolynomial.eval x (apTruncatedDrift K α lam k) := by
  rw [eval_apTruncatedDrift]
  have hm0 : 0 ≤ ∑ j : Fin (K + 1), (j.val : ℝ) * x j :=
    sum_nonneg fun j _ => mul_nonneg (Nat.cast_nonneg _) (hx.1 j)
  have hkK : (k.val : ℝ) ≤ (K : ℝ) := by exact_mod_cast (show k.val ≤ K by omega)
  have hxk : 0 ≤ x k := hx.1 k
  have hαx : 0 ≤ α * x k := mul_nonneg hα hxk
  have hsel : -(α * (K : ℝ)) * x k ≤
      α * ((∑ j : Fin (K + 1), (j.val : ℝ) * x j) - (k.val : ℝ)) * x k := by
    have h1 : -(K : ℝ) ≤ (∑ j : Fin (K + 1), (j.val : ℝ) * x j) - (k.val : ℝ) := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 hαx
    linarith
  have hin : 0 ≤ if h : 0 < k.val then lam * x ⟨k.val - 1, by omega⟩ else 0 := by
    split_ifs
    · exact mul_nonneg hlam (hx.1 _)
    · exact le_rfl
  have hout : (if k.val < K then lam * x k else 0) ≤ lam * x k := by
    split_ifs
    · exact le_rfl
    · exact mul_nonneg hlam hxk
  linarith

/-- Source: audiffren_pardoux2013, eq. (1.1). -/
noncomputable def apTruncatedGenerator (K : ℕ) (α lam : ℝ) :
    MvPolynomial (Fin (K + 1)) ℝ → MvPolynomial (Fin (K + 1)) ℝ :=
  simplexDiffusionOp (apTruncatedDrift K α lam)

/-- Source: audiffren_pardoux2013, eq. (1.1), Theorem 1. -/
structure IsAPTruncatedDiffusionLaw (K : ℕ) (α lam : ℝ) (x0 : Fin (K + 1) → ℝ)
    (P : Measure C(ℝ≥0, Fin (K + 1) → ℝ)) : Prop where
  isProbabilityMeasure : IsProbabilityMeasure P
  start_ae : ∀ᵐ w ∂P, w 0 = x0
  mem_ae : ∀ᵐ w ∂P, ∀ t : ℝ≥0, w t ∈ loadSimplex K
  martingale :
    ∀ f : MvPolynomial (Fin (K + 1)) ℝ,
      ∀ s t : ℝ≥0, s ≤ t →
      ∀ (m : ℕ) (r : Fin m → ℝ≥0), (∀ j, r j ≤ s) →
      ∀ h : (Fin m → Fin (K + 1) → ℝ) →ᵇ ℝ,
        (∫ w, (MvPolynomial.eval (w t) f - MvPolynomial.eval (w s) f -
          ∫ u in (s : ℝ)..t, MvPolynomial.eval (w u.toNNReal)
            (apTruncatedGenerator K α lam f)) *
            h (fun j => w (r j)) ∂P) = 0

/-- Source: audiffren_pardoux2013, eq. (1.1), Theorem 1. -/
theorem apTruncatedDiffusionLaw_unique {K : ℕ} {α lam : ℝ} {x0 : Fin (K + 1) → ℝ}
    {P Q : Measure C(ℝ≥0, Fin (K + 1) → ℝ)}
    (hP : IsAPTruncatedDiffusionLaw K α lam x0 P)
    (hQ : IsAPTruncatedDiffusionLaw K α lam x0 Q) : P = Q := by
  let _ := hP.isProbabilityMeasure
  let _ := hQ.isProbabilityMeasure
  apply simplexDiffusion_polynomialDrift_unique (apTruncatedDrift K α lam)
  · exact ⟨hP.isProbabilityMeasure, hP.mem_ae, hP.martingale⟩
  · exact ⟨hQ.isProbabilityMeasure, hQ.mem_ae, hQ.martingale⟩
  · calc
      P.map (fun w : C(ℝ≥0, Fin (K + 1) → ℝ) => w 0) = P.map (fun _ => x0) :=
        Measure.map_congr hP.start_ae
      _ = Q.map (fun _ => x0) := by simp
      _ = Q.map (fun w : C(ℝ≥0, Fin (K + 1) → ℝ) => w 0) :=
        (Measure.map_congr hQ.start_ae).symm

section MoranApproximation

/-- Source: audiffren_pardoux2013, eq. (1.1). -/
noncomputable def loadFreq (K N : ℕ) (v : Fin N → Fin (K + 1)) : Fin (K + 1) → ℝ :=
  fun k => ((univ.filter fun i => v i = k).card : ℝ) / N

theorem loadFreq_eq_sum (K N : ℕ) (v : Fin N → Fin (K + 1)) (k : Fin (K + 1)) :
    loadFreq K N v k = (N : ℝ)⁻¹ * ∑ i : Fin N, if v i = k then (1 : ℝ) else 0 := by
  simp only [loadFreq, natCast_card_filter, div_eq_inv_mul]

theorem loadFreq_mem_loadSimplex {K N : ℕ} (hN : 0 < N) (v : Fin N → Fin (K + 1)) :
    loadFreq K N v ∈ loadSimplex K := by
  refine ⟨fun k => by simp only [loadFreq]; positivity, ?_⟩
  simp only [loadFreq_eq_sum, ← mul_sum]
  rw [sum_comm]
  simp only [sum_ite_eq, Finset.mem_univ, ite_true, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]
  exact inv_mul_cancel₀ (Nat.cast_ne_zero (R := ℝ).2 hN.ne')

theorem loadFreq_update {K N : ℕ} (v : Fin N → Fin (K + 1)) (i : Fin N) (h : Fin (K + 1)) :
    loadFreq K N (Function.update v i h) =
      loadFreq K N v + (N : ℝ)⁻¹ • (Pi.single h 1 - Pi.single (v i) 1) := by
  funext k
  have hpt : ∀ j : Fin N, (if Function.update v i h j = k then (1 : ℝ) else 0) =
      (if v j = k then 1 else 0) +
        if j = i then ((Pi.single h 1 : Fin (K + 1) → ℝ) k -
          (Pi.single (v i) 1 : Fin (K + 1) → ℝ) k) else 0 := by
    intro j
    by_cases hj : j = i
    · subst hj
      simp only [Function.update_self, Pi.single_apply, ite_true]
      by_cases h1 : h = k
      · subst h1
        by_cases h2 : v j = h
        · rw [h2]; simp
        · simp [h2, Ne.symm h2]
      · by_cases h2 : v j = k
        · rw [h2]; simp [h1, Ne.symm h1]
        · simp [h1, Ne.symm h1, h2, Ne.symm h2]
    · simp [hj]
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, loadFreq_eq_sum]
  rw [sum_congr rfl fun j _ => hpt j, sum_add_distrib]
  simp only [sum_ite_eq', Finset.mem_univ, ite_true]
  ring

theorem sum_inv_mul_comp_eq_sum_loadFreq {K N : ℕ} (v : Fin N → Fin (K + 1))
    (Φ : Fin (K + 1) → ℝ) :
    ∑ i : Fin N, (N : ℝ)⁻¹ * Φ (v i) = ∑ k : Fin (K + 1), loadFreq K N v k * Φ k := by
  have e : ∀ k, loadFreq K N v k * Φ k = ∑ i : Fin N, if v i = k then (N : ℝ)⁻¹ * Φ k else 0 := by
    intro k
    rw [loadFreq_eq_sum, mul_sum, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    split_ifs <;> ring
  rw [sum_congr rfl fun k _ => e k, sum_comm]
  refine sum_congr rfl fun i _ => ?_
  simp only [sum_ite_eq, Finset.mem_univ, ite_true]

theorem loadSimplex_exists_loadFreq_tendsto {K : ℕ} {x0 : Fin (K + 1) → ℝ}
    (hx0 : x0 ∈ loadSimplex K) :
    ∃ v : ∀ N : ℕ, Fin N → Fin (K + 1),
      Tendsto (fun N => loadFreq K N (v N)) atTop (𝓝 x0) := by
  classical
  let f (N : ℕ) (k : Fin (K + 1)) : ℕ := ⌊(N : ℝ) * x0 k⌋₊
  have hfloorSum (N : ℕ) : ∑ k, f N k ≤ N := by
    apply (Nat.cast_le (α := ℝ)).mp
    calc
      ((∑ k, f N k : ℕ) : ℝ) = ∑ k, (f N k : ℝ) := by simp
      _ ≤ ∑ k, (N : ℝ) * x0 k :=
        Finset.sum_le_sum fun k _ => Nat.floor_le (mul_nonneg (Nat.cast_nonneg N) (hx0.1 k))
      _ = (N : ℝ) := by rw [← Finset.mul_sum, hx0.2, mul_one]
  let rest (N : ℕ) : ℕ := ∑ k ∈ univ.erase (0 : Fin (K + 1)), f N k
  have hrest (N : ℕ) : rest N ≤ N := by
    have he := sum_erase_add (s := (univ : Finset (Fin (K + 1)))) (f := f N) (Finset.mem_univ 0)
    have hf := hfloorSum N
    dsimp [rest]
    omega
  let cnt (N : ℕ) (k : Fin (K + 1)) : ℕ := if k = 0 then N - rest N else f N k
  have hcnt (N : ℕ) : ∑ k, cnt N k = N := by
    rw [← sum_erase_add (s := (univ : Finset (Fin (K + 1)))) (f := cnt N) (Finset.mem_univ 0)]
    have he : ∑ k ∈ univ.erase (0 : Fin (K + 1)), cnt N k = rest N :=
      sum_congr rfl fun k hk => by simp only [cnt, ne_of_mem_erase hk, ite_false]
    rw [he]
    simp only [cnt, ite_true]
    have := hrest N
    omega
  let e (N : ℕ) : Fin N ≃ (k : Fin (K + 1)) × Fin (cnt N k) :=
    Fintype.equivOfCardEq (by simp only [Fintype.card_fin, Fintype.card_sigma, hcnt])
  let v (N : ℕ) (i : Fin N) : Fin (K + 1) := (e N i).1
  have hfreq (N : ℕ) (k : Fin (K + 1)) : loadFreq K N (v N) k = (cnt N k : ℝ) / N := by
    rw [loadFreq_eq_sum]
    have hs : (∑ i : Fin N, if v N i = k then (1 : ℝ) else 0) = cnt N k := by
      change (∑ i : Fin N, if (e N i).1 = k then (1 : ℝ) else 0) = _
      rw [(e N).sum_comp (fun a => if a.1 = k then (1 : ℝ) else 0), Fintype.sum_sigma]
      have hinner : ∀ a : Fin (K + 1),
          (∑ _b : Fin (cnt N a), if a = k then (1 : ℝ) else 0) =
            if a = k then (cnt N a : ℝ) else 0 := fun a => by
        by_cases ha : a = k <;> simp [ha]
      simp only [hinner, sum_ite_eq', Finset.mem_univ, ite_true]
    rw [hs]
    ring
  have hfloorLim (k : Fin (K + 1)) : Tendsto (fun N : ℕ => (f N k : ℝ) / N) atTop (𝓝 (x0 k)) := by
    have he : ∀ᶠ N : ℕ in atTop, |(f N k : ℝ) / N - x0 k| ≤ 1 / (N : ℝ) := by
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hNR : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
      have hlo := Nat.floor_le (mul_nonneg (Nat.cast_nonneg N) (hx0.1 k))
      have hhi := Nat.lt_floor_add_one ((N : ℝ) * x0 k)
      have heq : (f N k : ℝ) / N - x0 k = ((f N k : ℝ) - (N : ℝ) * x0 k) / N := by field_simp
      rw [heq, abs_div, abs_of_pos hNR]
      apply div_le_div_of_nonneg_right _ hNR.le
      rw [abs_le]
      dsimp [f]
      constructor <;> linarith
    have hh := squeeze_zero' (Eventually.of_forall fun N => abs_nonneg ((f N k : ℝ) / N - x0 k))
      he (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
    exact tendsto_iff_dist_tendsto_zero.mpr (by simpa only [Real.dist_eq] using hh)
  refine ⟨v, tendsto_pi_nhds.mpr fun k => ?_⟩
  by_cases hk : k = 0
  · subst hk
    have hsumLim : Tendsto (fun N : ℕ => ∑ j ∈ univ.erase (0 : Fin (K + 1)), (f N j : ℝ) / N)
        atTop (𝓝 (∑ j ∈ univ.erase (0 : Fin (K + 1)), x0 j)) :=
      tendsto_finsetSum _ fun j _ => hfloorLim j
    have hlim := (tendsto_const_nhds (x := (1 : ℝ))).sub hsumLim
    have hxsum : 1 - ∑ j ∈ univ.erase (0 : Fin (K + 1)), x0 j = x0 0 := by
      have he := sum_erase_add (s := (univ : Finset (Fin (K + 1)))) (f := x0) (mem_univ 0)
      rw [hx0.2] at he
      linarith
    rw [hxsum] at hlim
    apply hlim.congr'
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hNR : (N : ℝ) ≠ 0 := by positivity
    rw [hfreq]
    simp only [cnt, ite_true]
    rw [Nat.cast_sub (hrest N)]
    simp only [rest, Nat.cast_sum]
    rw [← sum_div]
    field_simp
  · simpa only [hfreq, cnt, hk, ite_false] using hfloorLim k

noncomputable def apMoranKernel (K N : ℕ)
    (r : (Fin N → Fin (K + 1)) → Fin (K + 1) → ℝ) :
    Matrix (Fin N → Fin (K + 1)) (Fin N → Fin (K + 1)) ℝ :=
  fun v v' => ∑ i, ∑ h, (N : ℝ)⁻¹ * r v h * if Function.update v i h = v' then 1 else 0

theorem sum_apMoranKernel_mul (K N : ℕ)
    (r : (Fin N → Fin (K + 1)) → Fin (K + 1) → ℝ)
    (F : (Fin N → Fin (K + 1)) → ℝ) (v : Fin N → Fin (K + 1)) :
    ∑ v', apMoranKernel K N r v v' * F v' =
      ∑ i, ∑ h, (N : ℝ)⁻¹ * r v h * F (Function.update v i h) := by
  simp only [apMoranKernel, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun h _ => ?_
  simp only [mul_assoc, ite_mul, one_mul, zero_mul, mul_ite, mul_zero]
  rw [sum_ite_eq]
  simp

noncomputable def apMoranRate (K : ℕ) (α lam : ℝ) (N : ℕ) (x : Fin (K + 1) → ℝ)
    (h : Fin (K + 1)) : ℝ :=
  x h + (N : ℝ)⁻¹ * MvPolynomial.eval x (apTruncatedDrift K α lam h)

theorem sum_apMoranRate (K : ℕ) (α lam : ℝ) (N : ℕ) {x : Fin (K + 1) → ℝ}
    (hx : ∑ k, x k = 1) :
    ∑ h, apMoranRate K α lam N x h = 1 := by
  simp only [apMoranRate, sum_add_distrib, ← mul_sum,
    sum_eval_apTruncatedDrift K α lam hx, mul_zero, add_zero, hx]

theorem apMoranRate_nonneg (K : ℕ) {α lam : ℝ} (hα : 0 ≤ α) (hlam : 0 ≤ lam)
    {N : ℕ} (hN : α * (K : ℝ) + lam ≤ N) (hN0 : 0 < N)
    {x : Fin (K + 1) → ℝ} (hx : x ∈ loadSimplex K) (h : Fin (K + 1)) :
    0 ≤ apMoranRate K α lam N x h := by
  have hb := neg_mul_le_eval_apTruncatedDrift K hα hlam hx h
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 hN0
  have hxh := hx.1 h
  have h1 := mul_le_mul_of_nonneg_left hb (inv_nonneg.2 hNpos.le)
  have h2 : (N : ℝ)⁻¹ * (α * (K : ℝ) + lam) ≤ 1 :=
    calc (N : ℝ)⁻¹ * (α * (K : ℝ) + lam) ≤ (N : ℝ)⁻¹ * N :=
          mul_le_mul_of_nonneg_left hN (inv_nonneg.2 hNpos.le)
      _ = 1 := inv_mul_cancel₀ hNpos.ne'
  have h3 := mul_le_of_le_one_left hxh h2
  unfold apMoranRate
  nlinarith

noncomputable def apMoranOffset (K : ℕ) (α lam : ℝ) : ℕ :=
  ⌈α * (K : ℝ) + lam⌉₊ + 1

theorem apMoranOffset_pos (K : ℕ) (α lam : ℝ) (n : ℕ) :
    0 < n + apMoranOffset K α lam := by
  unfold apMoranOffset
  omega

theorem le_apMoranOffset (K : ℕ) (α lam : ℝ) (n : ℕ) :
    α * (K : ℝ) + lam ≤ ((n + apMoranOffset K α lam : ℕ) : ℝ) := by
  have := Nat.le_ceil (α * (K : ℝ) + lam)
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  simp only [apMoranOffset, Nat.cast_add, Nat.cast_one]
  linarith

noncomputable def apMoranChain (K : ℕ) {α lam : ℝ} (hα : 0 ≤ α) (hlam : 0 ≤ lam) (n : ℕ) :
    FinChain (Fin (n + apMoranOffset K α lam) → Fin (K + 1)) where
  P := apMoranKernel K (n + apMoranOffset K α lam)
    (fun v => apMoranRate K α lam (n + apMoranOffset K α lam) (loadFreq K _ v))
  nonneg v v' := by
    simp only [apMoranKernel]
    refine sum_nonneg fun i _ => sum_nonneg fun h _ => mul_nonneg (mul_nonneg ?_ ?_) ?_
    · positivity
    · exact apMoranRate_nonneg K hα hlam (le_apMoranOffset K α lam n)
        (apMoranOffset_pos K α lam n)
        (loadFreq_mem_loadSimplex (apMoranOffset_pos K α lam n) v) h
    · split_ifs <;> norm_num
  row_sum v := by
    have := sum_apMoranKernel_mul K _
      (fun v => apMoranRate K α lam (n + apMoranOffset K α lam) (loadFreq K _ v))
      (fun _ => 1) v
    simp only [mul_one] at this
    rw [this]
    simp only [← mul_sum, sum_apMoranRate K α lam _
      (loadFreq_mem_loadSimplex (apMoranOffset_pos K α lam n) v).2, mul_one, sum_const,
      card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.2 (apMoranOffset_pos K α lam n).ne')

theorem apMoranChain_P (K : ℕ) {α lam : ℝ} (hα : 0 ≤ α) (hlam : 0 ≤ lam) (n : ℕ) :
    (apMoranChain K hα hlam n).P = apMoranKernel K (n + apMoranOffset K α lam)
      (fun v => apMoranRate K α lam (n + apMoranOffset K α lam) (loadFreq K _ v)) :=
  rfl

theorem apMoranKernel_expect_comp (K N : ℕ) (r : (Fin N → Fin (K + 1)) → Fin (K + 1) → ℝ)
    (Φ : (Fin (K + 1) → ℝ) → ℝ) (v : Fin N → Fin (K + 1)) :
    ∑ v' : Fin N → Fin (K + 1), apMoranKernel K N r v v' * Φ (loadFreq K N v') =
      ∑ g : Fin (K + 1), loadFreq K N v g *
        ∑ h : Fin (K + 1), r v h *
          Φ (loadFreq K N v + (N : ℝ)⁻¹ • (Pi.single h 1 - Pi.single g 1)) := by
  rw [sum_apMoranKernel_mul]
  let Ψ : Fin (K + 1) → ℝ := fun g =>
    ∑ h : Fin (K + 1), r v h *
      Φ (loadFreq K N v + (N : ℝ)⁻¹ • (Pi.single h 1 - Pi.single g 1))
  have h1 : ∀ i : Fin N,
      ∑ h : Fin (K + 1), (N : ℝ)⁻¹ * r v h * Φ (loadFreq K N (Function.update v i h)) =
      (N : ℝ)⁻¹ * Ψ (v i) := by
    intro i
    dsimp only [Ψ]
    rw [mul_sum]
    refine sum_congr rfl fun h _ => ?_
    rw [loadFreq_update, mul_assoc]
  rw [sum_congr rfl fun i _ => h1 i]
  exact sum_inv_mul_comp_eq_sum_loadFreq v Ψ

theorem apMoranChain_expect_comp (K : ℕ) {α lam : ℝ} (hα : 0 ≤ α) (hlam : 0 ≤ lam) (n : ℕ)
    (Φ : (Fin (K + 1) → ℝ) → ℝ) (v : Fin (n + apMoranOffset K α lam) → Fin (K + 1)) :
    (apMoranChain K hα hlam n).expect (Φ ∘ loadFreq K (n + apMoranOffset K α lam)) v =
      ∑ g : Fin (K + 1), loadFreq K (n + apMoranOffset K α lam) v g *
        ∑ h : Fin (K + 1),
          apMoranRate K α lam (n + apMoranOffset K α lam)
            (loadFreq K (n + apMoranOffset K α lam) v) h *
          Φ (loadFreq K (n + apMoranOffset K α lam) v +
            ((n + apMoranOffset K α lam : ℕ) : ℝ)⁻¹ • (Pi.single h 1 - Pi.single g 1)) := by
  rw [FinChain.expect_apply, apMoranChain_P]
  simp only [Function.comp_apply]
  exact apMoranKernel_expect_comp K (n + apMoranOffset K α lam)
    (fun u => apMoranRate K α lam (n + apMoranOffset K α lam) (loadFreq K _ u)) Φ v

theorem apMoranChain_step (K : ℕ) {α lam : ℝ} (hα : 0 ≤ α) (hlam : 0 ≤ lam) (n : ℕ)
    {v v' : Fin (n + apMoranOffset K α lam) → Fin (K + 1)}
    (hP : (apMoranChain K hα hlam n).P v v' ≠ 0) (k : Fin (K + 1)) :
    |loadFreq K (n + apMoranOffset K α lam) v' k - loadFreq K (n + apMoranOffset K α lam) v k| ≤
      1 / ((n + apMoranOffset K α lam : ℕ) : ℝ) := by
  have hex : ∃ i h, Function.update v i h = v' := by
    by_contra hc
    push Not at hc
    apply hP
    rw [apMoranChain_P]
    unfold apMoranKernel
    refine sum_eq_zero fun i _ => sum_eq_zero fun h _ => ?_
    simp [hc i h]
  obtain ⟨i, h, rfl⟩ := hex
  rw [loadFreq_update]
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, add_sub_cancel_left,
    abs_mul, abs_inv, Nat.abs_cast, one_div]
  have h1 :
      |(Pi.single h 1 : Fin (K + 1) → ℝ) k - (Pi.single (v i) 1 : Fin (K + 1) → ℝ) k| ≤ 1 := by
    simp only [Pi.single_apply]
    split_ifs <;> norm_num
  exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq (mul_one _)

theorem apMoranChain_coord_expect (K : ℕ) {α lam : ℝ} (hα : 0 ≤ α) (hlam : 0 ≤ lam) (n : ℕ)
    (v : Fin (n + apMoranOffset K α lam) → Fin (K + 1)) (k : Fin (K + 1)) :
    (apMoranChain K hα hlam n).expect
        (fun v' => loadFreq K (n + apMoranOffset K α lam) v' k) v -
      loadFreq K (n + apMoranOffset K α lam) v k =
      MvPolynomial.eval (loadFreq K (n + apMoranOffset K α lam) v) (apTruncatedDrift K α lam k) /
        ((n + apMoranOffset K α lam : ℕ) : ℝ) ^ 2 := by
  let M := n + apMoranOffset K α lam
  let x : Fin (K + 1) → ℝ := loadFreq K M v
  have hx : x ∈ loadSimplex K := loadFreq_mem_loadSimplex (apMoranOffset_pos K α lam n) v
  have hr1 : ∑ h, apMoranRate K α lam M x h = 1 := sum_apMoranRate K α lam M hx.2
  have hex := apMoranChain_expect_comp K hα hlam n (fun y => y k) v
  change (apMoranChain K hα hlam n).expect
      ((fun y : Fin (K + 1) → ℝ => y k) ∘ loadFreq K (n + apMoranOffset K α lam)) v - x k = _
  rw [hex]
  have hterm : ∀ g h : Fin (K + 1),
      ((x + (M : ℝ)⁻¹ • (Pi.single h 1 - Pi.single g 1) : Fin (K + 1) → ℝ) k) =
        x k + (M : ℝ)⁻¹ * ((if h = k then 1 else 0) - (if g = k then 1 else 0)) := by
    intro g h
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Pi.single_apply, eq_comm]
  change (∑ g : Fin (K + 1), x g * ∑ h : Fin (K + 1), apMoranRate K α lam M x h *
    ((x + (M : ℝ)⁻¹ • (Pi.single h 1 - Pi.single g 1) : Fin (K + 1) → ℝ) k)) - x k = _
  simp_rw [hterm]
  have hin : ∀ g : Fin (K + 1),
      ∑ h : Fin (K + 1), apMoranRate K α lam M x h *
        (x k + (M : ℝ)⁻¹ * ((if h = k then 1 else 0) - (if g = k then 1 else 0))) =
      x k + (M : ℝ)⁻¹ * (apMoranRate K α lam M x k - if g = k then 1 else 0) := by
    intro g
    have e : ∀ h : Fin (K + 1),
        apMoranRate K α lam M x h *
          (x k + (M : ℝ)⁻¹ * ((if h = k then 1 else 0) - (if g = k then 1 else 0))) =
        apMoranRate K α lam M x h * x k +
          (M : ℝ)⁻¹ * (if h = k then apMoranRate K α lam M x h else 0) -
          (M : ℝ)⁻¹ * (if g = k then (1 : ℝ) else 0) * apMoranRate K α lam M x h := by
      intro h; split_ifs <;> ring
    simp_rw [e, sum_sub_distrib, sum_add_distrib, ← sum_mul, ← mul_sum, hr1, one_mul, mul_one]
    simp only [sum_ite_eq', Finset.mem_univ, ite_true]
    ring
  simp_rw [hin]
  have hout : ∑ g : Fin (K + 1), x g *
      (x k + (M : ℝ)⁻¹ * (apMoranRate K α lam M x k - if g = k then 1 else 0)) =
      x k + (M : ℝ)⁻¹ * (apMoranRate K α lam M x k - x k) := by
    have e : ∀ g : Fin (K + 1),
        x g * (x k + (M : ℝ)⁻¹ * (apMoranRate K α lam M x k - if g = k then 1 else 0)) =
        x g * x k + (M : ℝ)⁻¹ * apMoranRate K α lam M x k * x g -
          (M : ℝ)⁻¹ * (if g = k then x g else 0) := by
      intro g; split_ifs <;> ring
    simp_rw [e, sum_sub_distrib, sum_add_distrib, ← sum_mul, ← mul_sum, hx.2, one_mul, mul_one]
    simp only [sum_ite_eq', Finset.mem_univ, ite_true]
    ring
  rw [hout]
  dsimp only [apMoranRate]
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (apMoranOffset_pos K α lam n).ne'
  change x k + (M : ℝ)⁻¹ * (x k + (M : ℝ)⁻¹ * MvPolynomial.eval x (apTruncatedDrift K α lam k) -
    x k) - x k = MvPolynomial.eval x (apTruncatedDrift K α lam k) / (M : ℝ) ^ 2
  field_simp [hM0]
  ring

theorem exists_apMoranChain_drift_le (K : ℕ) {α lam : ℝ} (hα : 0 ≤ α) (hlam : 0 ≤ lam) :
    ∃ C : ℝ, ∀ n (v : Fin (n + apMoranOffset K α lam) → Fin (K + 1)) (k : Fin (K + 1)),
      |(apMoranChain K hα hlam n).expect
          (fun v' => loadFreq K (n + apMoranOffset K α lam) v' k) v -
        loadFreq K (n + apMoranOffset K α lam) v k| ≤
        C / ((n + apMoranOffset K α lam : ℕ) : ℝ) ^ 2 := by
  obtain ⟨C, hC0, hC⟩ := exists_nonneg_bound_of_forall (S := loadSimplex K)
    (fun k x => MvPolynomial.eval x (apTruncatedDrift K α lam k))
    (fun k => exists_bound_eval_of_isCompact (isCompact_loadSimplex K) _)
  refine ⟨C, fun n v k => ?_⟩
  rw [apMoranChain_coord_expect K hα hlam n v k, abs_div,
    abs_of_nonneg (sq_nonneg ((n + apMoranOffset K α lam : ℕ) : ℝ))]
  exact div_le_div_of_nonneg_right
    (hC k _ (loadFreq_mem_loadSimplex (apMoranOffset_pos K α lam n) v)) (sq_nonneg _)

theorem exists_bound_eval_line_load (K : ℕ) (w : Fin (K + 1) → ℝ)
    (q : MvPolynomial (Fin (K + 1)) ℝ) :
    ∃ C, ∀ p ∈ loadSimplex K ×ˢ Set.Icc (0 : ℝ) 1, |MvPolynomial.eval (p.1 + p.2 • w) q| ≤ C := by
  have hc : Continuous fun p : (Fin (K + 1) → ℝ) × ℝ => MvPolynomial.eval (p.1 + p.2 • w) q :=
    (MvPolynomial.continuous_eval q).comp
      (continuous_fst.add (continuous_snd.smul continuous_const))
  obtain ⟨C, hC⟩ :=
    ((isCompact_loadSimplex K).prod isCompact_Icc).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨C, fun p hp => ?_⟩
  have := hC p hp
  rwa [Real.norm_eq_abs] at this

theorem eval_dirDeriv_single_sub_load {K : ℕ} (x : Fin (K + 1) → ℝ) (g h : Fin (K + 1))
    (f : MvPolynomial (Fin (K + 1)) ℝ) :
    MvPolynomial.eval x (dirDeriv (Pi.single h 1 - Pi.single g 1) f) =
      MvPolynomial.eval x (pderiv h f) - MvPolynomial.eval x (pderiv g f) := by
  simp only [dirDeriv, map_sum, map_mul, eval_C, Pi.sub_apply, Pi.single_apply, sub_mul,
    sum_sub_distrib]
  simp

theorem sum_eval_dirDeriv_single_sub_sq_load {K : ℕ} {x : Fin (K + 1) → ℝ} (hx : ∑ g, x g = 1)
    (f : MvPolynomial (Fin (K + 1)) ℝ) :
    ∑ g : Fin (K + 1), x g * ∑ h : Fin (K + 1), x h *
        MvPolynomial.eval x (dirDeriv (Pi.single h 1 - Pi.single g 1)
          (dirDeriv (Pi.single h 1 - Pi.single g 1) f)) =
      2 * MvPolynomial.eval x (∑ g : Fin (K + 1), ∑ h : Fin (K + 1),
        MvPolynomial.X g * (MvPolynomial.C (if g = h then 1 else 0) - MvPolynomial.X h) *
          pderiv g (pderiv h f)) := by
  set E : Fin (K + 1) → Fin (K + 1) → ℝ := fun a b => MvPolynomial.eval x (pderiv a (pderiv b f))
  have hD : ∀ g h, MvPolynomial.eval x (dirDeriv (Pi.single h 1 - Pi.single g 1)
      (dirDeriv (Pi.single h 1 - Pi.single g 1) f)) = E h h - E h g - E g h + E g g := by
    intro g h
    simp only [dirDeriv, map_sum, Derivation.leibniz, pderiv_C, smul_eq_mul, mul_zero, add_zero,
      map_mul, eval_C, Pi.sub_apply, Pi.single_apply, E]
    have hinner : ∀ a : Fin (K + 1),
        (∑ b : Fin (K + 1), ((if b = h then (1 : ℝ) else 0) - if b = g then 1 else 0) *
          MvPolynomial.eval x (pderiv a (pderiv b f))) = E a h - E a g := fun a => by
      simp [sub_mul, sum_sub_distrib, E]
    simp_rw [hinner]
    simp only [sub_mul, ite_mul, one_mul, zero_mul, sum_sub_distrib, sum_ite_eq', Finset.mem_univ,
      ite_true, E]
    ring
  simp_rw [hD]
  have h1 : ∑ g, x g * ∑ h, x h * (E h h - E h g - E g h + E g g) =
      2 * ((∑ g, x g * E g g) - (∑ g, x g * ∑ h, x h * E g h)) := by
    have hin : ∀ g, ∑ h, x h * (E h h - E h g - E g h + E g g) =
        (∑ h, x h * E h h) - (∑ h, x h * E h g) - (∑ h, x h * E g h) + E g g := by
      intro g
      have e : ∀ h, x h * (E h h - E h g - E g h + E g g) =
          x h * E h h - x h * E h g - x h * E g h + x h * E g g := fun h => by ring
      simp_rw [e, sum_add_distrib, sum_sub_distrib, ← sum_mul, hx, one_mul]
    simp_rw [hin]
    have e2 : ∀ g, x g * ((∑ h, x h * E h h) - (∑ h, x h * E h g) -
        (∑ h, x h * E g h) + E g g) =
        x g * (∑ h, x h * E h h) - x g * (∑ h, x h * E h g) -
        x g * (∑ h, x h * E g h) + x g * E g g := fun g => by ring
    simp_rw [e2, sum_add_distrib, sum_sub_distrib, ← sum_mul, hx, one_mul]
    have hsym : ∑ g, x g * ∑ h, x h * E h g = ∑ g, x g * ∑ h, x h * E g h := by
      simp_rw [mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun h _ => sum_congr rfl fun g _ => by ring
    linarith
  rw [h1]
  congr 1
  simp only [map_sum, map_mul, map_sub, eval_X, eval_C]
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun g _ => ?_
  simp [mul_sub, sub_mul, mul_sum, mul_assoc, sum_sub_distrib, E]

theorem apMoranStep_generator_bound {K N : ℕ} {α lam : ℝ} (hα : 0 ≤ α) (hlam : 0 ≤ lam)
    (hKN : α * (K : ℝ) + lam ≤ (N : ℝ)) (hN0 : 0 < N)
    (f : MvPolynomial (Fin (K + 1)) ℝ) {x : Fin (K + 1) → ℝ} (hx : x ∈ loadSimplex K)
    {Mb M2 M3 : ℝ} (hM30 : 0 ≤ M3)
    (hMb : ∀ h, |MvPolynomial.eval x (apTruncatedDrift K α lam h)| ≤ Mb)
    (hM2 : ∀ g h, |MvPolynomial.eval x (dirDeriv (Pi.single h 1 - Pi.single g 1)
      (dirDeriv (Pi.single h 1 - Pi.single g 1) f))| ≤ M2)
    (hM3 : ∀ g h, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |MvPolynomial.eval (x + t • (Pi.single h 1 - Pi.single g 1))
        (dirDeriv (Pi.single h 1 - Pi.single g 1)
          (dirDeriv (Pi.single h 1 - Pi.single g 1)
            (dirDeriv (Pi.single h 1 - Pi.single g 1) f)))| ≤ M3) :
    |(N : ℝ) ^ 2 *
        ((∑ g : Fin (K + 1), x g * ∑ h : Fin (K + 1),
          apMoranRate K α lam N x h *
            MvPolynomial.eval (x + (N : ℝ)⁻¹ • (Pi.single h 1 - Pi.single g 1)) f) -
          MvPolynomial.eval x f) -
        MvPolynomial.eval x (apTruncatedGenerator K α lam f)| ≤
      (M3 + (Fintype.card (Fin (K + 1)) : ℝ) * Mb * M2) / (N : ℝ) := by
  have hNs : (0 : ℝ) < (N : ℝ)⁻¹ := inv_pos.2 (Nat.cast_pos.2 hN0)
  have hNs1 : (N : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hN0)
  have hQ2 := sum_eval_dirDeriv_single_sub_sq_load hx.2 f
  have hφ : ∀ g h : Fin (K + 1),
      |MvPolynomial.eval (x + (N : ℝ)⁻¹ • (Pi.single h 1 - Pi.single g 1)) f -
        (MvPolynomial.eval x f +
          (N : ℝ)⁻¹ * (MvPolynomial.eval x (pderiv h f) - MvPolynomial.eval x (pderiv g f)) +
          ((N : ℝ)⁻¹) ^ 2 / 2 * MvPolynomial.eval x (dirDeriv (Pi.single h 1 - Pi.single g 1)
            (dirDeriv (Pi.single h 1 - Pi.single g 1) f)))| ≤ M3 * ((N : ℝ)⁻¹) ^ 3 := by
    intro g h
    have ht := abs_polynomial_taylor_two_le (linePoly x (Pi.single h 1 - Pi.single g 1) f) hM30
      hNs.le (fun t ht => by
        rw [derivative_linePoly, derivative_linePoly, derivative_linePoly, linePoly_eval]
        exact hM3 g h t ⟨ht.1, ht.2.trans hNs1⟩)
    rw [linePoly_eval, linePoly_eval_zero, derivative_linePoly_eval_zero,
      derivative_derivative_linePoly_eval_zero, eval_dirDeriv_single_sub_load] at ht
    convert ht using 2
    ring
  have hstep := abs_moranStep_sub_le (x := x)
    (b := fun h => MvPolynomial.eval x (apTruncatedDrift K α lam h))
    (d := fun h => MvPolynomial.eval x (pderiv h f))
    (D2 := fun g h => MvPolynomial.eval x (dirDeriv (Pi.single h 1 - Pi.single g 1)
      (dirDeriv (Pi.single h 1 - Pi.single g 1) f)))
    (φ := fun g h => MvPolynomial.eval (x + (N : ℝ)⁻¹ • (Pi.single h 1 - Pi.single g 1)) f)
    (s := (N : ℝ)⁻¹) (F0 := MvPolynomial.eval x f)
    (Q2 := MvPolynomial.eval x (∑ g : Fin (K + 1), ∑ h : Fin (K + 1),
      MvPolynomial.X g * (MvPolynomial.C (if g = h then 1 else 0) - MvPolynomial.X h) *
        pderiv g (pderiv h f)))
    (M := M3) (Mb := Mb) (M2 := M2)
    hx.1 hx.2 (sum_eval_apTruncatedDrift K α lam hx.2) hNs
    (fun h => apMoranRate_nonneg K hα hlam hKN hN0 hx h)
    hQ2 hφ hMb hM2
  have hgen : (∑ h : Fin (K + 1),
      MvPolynomial.eval x (apTruncatedDrift K α lam h) * MvPolynomial.eval x (pderiv h f)) +
      MvPolynomial.eval x (∑ g : Fin (K + 1), ∑ h : Fin (K + 1),
        MvPolynomial.X g * (MvPolynomial.C (if g = h then 1 else 0) - MvPolynomial.X h) *
          pderiv g (pderiv h f)) =
      MvPolynomial.eval x (apTruncatedGenerator K α lam f) := by
    unfold apTruncatedGenerator simplexDiffusionOp
    rw [map_add, add_comm]
    congr 1
    rw [map_sum]
    exact sum_congr rfl fun h _ => (map_mul (MvPolynomial.eval x) _ _).symm
  rw [hgen, inv_pow, inv_inv] at hstep
  simpa only [apMoranRate, inv_mul_eq_div] using hstep

theorem exists_apMoran_drift_bound (K : ℕ) (α lam : ℝ) :
    ∃ Mb : ℝ, ∀ h, ∀ x ∈ loadSimplex K,
      |MvPolynomial.eval x (apTruncatedDrift K α lam h)| ≤ Mb := by
  obtain ⟨Mb, _, hMb⟩ := exists_nonneg_bound_of_forall (S := loadSimplex K)
    (fun h x => MvPolynomial.eval x (apTruncatedDrift K α lam h))
    (fun h => exists_bound_eval_of_isCompact (isCompact_loadSimplex K) _)
  exact ⟨Mb, hMb⟩

theorem exists_apMoran_dirDeriv2_bound (K : ℕ) (f : MvPolynomial (Fin (K + 1)) ℝ) :
    ∃ M2 : ℝ, ∀ g h, ∀ x ∈ loadSimplex K,
      |MvPolynomial.eval x (dirDeriv (Pi.single h 1 - Pi.single g 1)
        (dirDeriv (Pi.single h 1 - Pi.single g 1) f))| ≤ M2 := by
  let q : Fin (K + 1) × Fin (K + 1) → MvPolynomial (Fin (K + 1)) ℝ := fun p =>
    dirDeriv (Pi.single p.2 1 - Pi.single p.1 1)
      (dirDeriv (Pi.single p.2 1 - Pi.single p.1 1) f)
  obtain ⟨M2, _, hM2⟩ := exists_nonneg_bound_of_forall (S := loadSimplex K)
    (fun p x => MvPolynomial.eval x (q p))
    (fun p => exists_bound_eval_of_isCompact (isCompact_loadSimplex K) (q p))
  exact ⟨M2, fun g h x hx => hM2 (g, h) x hx⟩

theorem exists_apMoran_dirDeriv3_bound (K : ℕ) (f : MvPolynomial (Fin (K + 1)) ℝ) :
    ∃ M3 : ℝ, 0 ≤ M3 ∧ ∀ g h, ∀ x ∈ loadSimplex K, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |MvPolynomial.eval (x + t • (Pi.single h 1 - Pi.single g 1))
        (dirDeriv (Pi.single h 1 - Pi.single g 1)
          (dirDeriv (Pi.single h 1 - Pi.single g 1)
            (dirDeriv (Pi.single h 1 - Pi.single g 1) f)))| ≤ M3 := by
  let w : Fin (K + 1) × Fin (K + 1) → Fin (K + 1) → ℝ := fun p =>
    Pi.single p.2 1 - Pi.single p.1 1
  let q : Fin (K + 1) × Fin (K + 1) → MvPolynomial (Fin (K + 1)) ℝ := fun p =>
    dirDeriv (w p) (dirDeriv (w p) (dirDeriv (w p) f))
  obtain ⟨M3, hM30, hM3⟩ := exists_nonneg_bound_of_forall
    (S := loadSimplex K ×ˢ Set.Icc (0 : ℝ) 1)
    (fun p (z : (Fin (K + 1) → ℝ) × ℝ) => MvPolynomial.eval (z.1 + z.2 • w p) (q p))
    (fun p => exists_bound_eval_line_load K (w p) (q p))
  exact ⟨M3, hM30, fun g h x hx t ht => hM3 (g, h) (x, t) ⟨hx, ht⟩⟩

theorem exists_apMoranChain_generator_le (K : ℕ) {α lam : ℝ} (hα : 0 ≤ α) (hlam : 0 ≤ lam)
    (f : MvPolynomial (Fin (K + 1)) ℝ) :
    ∃ B : ℝ, ∀ n (v : Fin (n + apMoranOffset K α lam) → Fin (K + 1)),
      |((n + apMoranOffset K α lam : ℕ) : ℝ) ^ 2 *
          ((apMoranChain K hα hlam n).expect
              ((fun x => MvPolynomial.eval x f) ∘ loadFreq K (n + apMoranOffset K α lam)) v -
            MvPolynomial.eval (loadFreq K (n + apMoranOffset K α lam) v) f) -
        MvPolynomial.eval (loadFreq K (n + apMoranOffset K α lam) v)
          (apTruncatedGenerator K α lam f)| ≤
        B / ((n + apMoranOffset K α lam : ℕ) : ℝ) := by
  obtain ⟨Mb, hMb⟩ := exists_apMoran_drift_bound K α lam
  obtain ⟨M2, hM2⟩ := exists_apMoran_dirDeriv2_bound K f
  obtain ⟨M3, hM30, hM3⟩ := exists_apMoran_dirDeriv3_bound K f
  refine ⟨M3 + (Fintype.card (Fin (K + 1)) : ℝ) * Mb * M2, fun n v => ?_⟩
  rw [apMoranChain_expect_comp K hα hlam n (fun x => MvPolynomial.eval x f) v]
  have hx := loadFreq_mem_loadSimplex (apMoranOffset_pos K α lam n) v
  exact apMoranStep_generator_bound hα hlam (le_apMoranOffset K α lam n)
    (apMoranOffset_pos K α lam n) f hx hM30 (fun h => hMb h _ hx)
    (fun g h => hM2 g h _ hx) (fun g h t ht => hM3 g h _ hx t ht)

end MoranApproximation

theorem apMoranChain_isTight {K : ℕ} {α lam : ℝ} (hα : 0 ≤ α) (hlam : 0 ≤ lam)
    (z : ∀ n, Fin (n + apMoranOffset K α lam) → Fin (K + 1)) :
    IsTightMeasureSet
      {((μ : ProbabilityMeasure C(ℝ≥0, Fin (K + 1) → ℝ)) :
          Measure C(ℝ≥0, Fin (K + 1) → ℝ)) |
        μ ∈ range fun n =>
          vecLaw (apMoranChain K hα hlam n)
            (loadFreq K (n + apMoranOffset K α lam))
            (((n + apMoranOffset K α lam : ℕ) : ℝ) ^ 2)
            (fun v => by split_ifs <;> norm_num :
              ∀ v, 0 ≤ if v = z n then (1 : ℝ) else 0)
            (Fintype.sum_ite_eq' (z n) fun _ => (1 : ℝ))} := by
  classical
  let G := Fin (K + 1)
  let M : ℕ → ℕ := fun n => n + apMoranOffset K α lam
  let Cn := fun n => apMoranChain K hα hlam n
  let Y : ∀ n, (Fin (M n) → G) → G → ℝ := fun n => loadFreq K (M n)
  let tau : ℕ → ℝ := fun n => (M n : ℝ) ^ 2
  let delta : ℕ → ℝ := fun n => 1 / (M n : ℝ)
  let e : ℕ → ℝ := fun n => (tau n)⁻¹
  have hM (n : ℕ) : 0 < M n := apMoranOffset_pos K α lam n
  have hMt : Tendsto (fun n => (M n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat _)
  have hTau : Tendsto tau atTop atTop := (tendsto_pow_atTop two_ne_zero).comp hMt
  have he : Tendsto e atTop (𝓝 0) := hTau.inv_tendsto_atTop
  have hYcube : ∀ n v, Y n v ∈ cube G := fun n v =>
    loadSimplex_subset_cube K (loadFreq_mem_loadSimplex (hM n) v)
  have hstep (n : ℕ) (v v' : Fin (M n) → G) (h : (Cn n).P v v' ≠ 0) (k : G) :
      |Y n v' k - Y n v k| ≤ delta n :=
    apMoranChain_step K hα hlam n h k
  obtain ⟨c0, hc0⟩ := exists_apMoranChain_drift_le K hα hlam
  let c := max c0 1
  have hBeta : ∀ k : G, ∀ᶠ n in atTop, ∀ v,
      |(Cn n).expect (fun v' => Y n v' k) v - Y n v k| ≤ c / tau n := fun k =>
    Eventually.of_forall fun n v =>
      (hc0 n v k).trans (div_le_div_of_nonneg_right (le_max_left c0 1) (sq_nonneg _))
  have hMoment (n : ℕ) (v : Fin (M n) → G) (k : G) (p : ℕ) :
      (Cn n).expect (fun v' => (Y n v' k - Y n v k) ^ p) v ≤ delta n ^ p :=
    expect_pow_le_of_step (Cn n) (fun v' => Y n v' k) v (fun v' hv => hstep n v v' hv k) p
  have hSecond : ∀ k : G, ∀ᶠ n in atTop, ∀ v,
      (Cn n).expect (fun v' => (Y n v' k - Y n v k) ^ 2) v ≤ c / tau n := fun k =>
    Eventually.of_forall fun n v => by
      refine (hMoment n v k 2).trans ?_
      change (1 / (M n : ℝ)) ^ 2 ≤ c / (M n : ℝ) ^ 2
      rw [div_pow, one_pow]
      exact div_le_div_of_nonneg_right (le_max_right c0 1) (sq_nonneg _)
  have hFourth : ∀ k : G, ∀ᶠ n in atTop, ∀ v,
      (Cn n).expect (fun v' => (Y n v' k - Y n v k) ^ 4) v ≤ e n / tau n := fun k =>
    Eventually.of_forall fun n v =>
      (hMoment n v k 4).trans (le_of_eq (by
        dsimp [delta, e, tau]
        simp only [div_eq_mul_inv]
        ring))
  exact isTightMeasureSet_vecLaw Cn Y tau _ _ hYcube hTau c e hBeta hSecond hFourth he

/-- Source: audiffren_pardoux2013, eq. (1.1), Theorem 1. -/
theorem apTruncatedDiffusionLaw_exists {K : ℕ} {α lam : ℝ} (hα : 0 ≤ α) (hlam : 0 ≤ lam)
    {x0 : Fin (K + 1) → ℝ} (hx0 : x0 ∈ loadSimplex K) :
    ∃ P : Measure C(ℝ≥0, Fin (K + 1) → ℝ), IsAPTruncatedDiffusionLaw K α lam x0 P := by
  classical
  let G := Fin (K + 1)
  let E := C(ℝ≥0, G → ℝ)
  let S := loadSimplex K
  let M : ℕ → ℕ := fun n => n + apMoranOffset K α lam
  let Cn := fun n => apMoranChain K hα hlam n
  let Y : ∀ n, (Fin (M n) → G) → G → ℝ := fun n => loadFreq K (M n)
  let tau : ℕ → ℝ := fun n => (M n : ℝ) ^ 2
  let delta : ℕ → ℝ := fun n => 1 / (M n : ℝ)
  obtain ⟨vSeq, hApprox⟩ := loadSimplex_exists_loadFreq_tendsto hx0
  let z := fun n => vSeq (M n)
  let pi : ∀ n, (Fin (M n) → G) → ℝ := fun n v => if v = z n then 1 else 0
  have hpi0 : ∀ n v, 0 ≤ pi n v := by intros; dsimp [pi]; split_ifs <;> norm_num
  have hpi1 : ∀ n, ∑ v, pi n v = 1 := fun n => Fintype.sum_ite_eq' (z n) (fun _ => (1 : ℝ))
  let mu : ℕ → ProbabilityMeasure E := fun n => vecLaw (Cn n) (Y n) (tau n) (hpi0 n) (hpi1 n)
  have hM (n : ℕ) : 0 < M n := apMoranOffset_pos K α lam n
  have hMt : Tendsto (fun n => (M n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat _)
  have hTau : Tendsto tau atTop atTop := (tendsto_pow_atTop two_ne_zero).comp hMt
  have hDelta : Tendsto delta atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat _)
  have hYS : ∀ n v, Y n v ∈ S := fun n v => loadFreq_mem_loadSimplex (hM n) v
  have hScube : S ⊆ cube G := loadSimplex_subset_cube K
  have hYcube : ∀ n v, Y n v ∈ cube G := fun n v => hScube (hYS n v)
  have hSconv : Convex ℝ S := convex_loadSimplex K
  have hSclosed : IsClosed S := isClosed_loadSimplex K
  have hStep : ∀ᶠ n in atTop, ∀ v v', (Cn n).P v v' ≠ 0 → dist (Y n v') (Y n v) ≤ delta n := by
    refine Eventually.of_forall fun n v v' hv =>
      (dist_pi_le_iff (by dsimp [delta]; positivity)).mpr fun k => ?_
    simpa only [Real.dist_eq] using apMoranChain_step K hα hlam n hv k
  have hTight : IsTightMeasureSet
      {((ν : ProbabilityMeasure E) : Measure E) | ν ∈ range mu} :=
    apMoranChain_isTight hα hlam z
  have hCompact : IsCompact (closure (range mu)) :=
    isCompact_closure_of_isTightMeasureSet hTight
  obtain ⟨P, _, psi, hPsi, hWeak⟩ := hCompact.tendsto_subseq
    (fun n => subset_closure (mem_range_self n))
  have hCluster : MapClusterPt P atTop mu :=
    (hWeak.mapClusterPt).of_comp hPsi.tendsto_atTop
  have hIntegral (n : ℕ) (Phi : E →ᵇ ℝ) :
      (∫ w, Phi w ∂(mu n : Measure E)) =
        ∫ a, Phi (vecPath (tau n) fun j => Y n (a j)) ∂(Cn n).pathLaw (z n) := by
    rw [integral_vecLaw]
    simp [pi]
  let ES : Set E := {w | ∀ t : ℝ≥0, w t ∈ S}
  have hES : IsClosed ES := by
    have hSet : ES = ⋂ t : ℝ≥0, {w : E | w t ∈ S} := by ext w; simp [ES]
    rw [hSet]
    exact isClosed_iInter fun t => hSclosed.preimage (continuous_eval_const t)
  have hFiniteMass (n : ℕ) : (mu n : Measure E) ES = 1 := by
    change ((mixLaw (Cn n) (pi n)).map
      (fun a => vecPath (tau n) fun j => Y n (a j))) ES = 1
    rw [Measure.map_apply (measurable_vecPath (Y n) (tau n)) hES.measurableSet]
    have hpre : (fun a : ℕ → Fin (M n) → G =>
        vecPath (tau n) fun j => Y n (a j)) ⁻¹' ES = Set.univ := by
      apply Set.eq_univ_of_forall
      intro a t
      exact vint_mem hSconv (fun j => hYS n (a j)) (tau n * (t : ℝ))
    rw [hpre]
    have := isProbabilityMeasure_mixLaw (Cn n) (hpi0 n) (hpi1 n)
    exact measure_univ
  have hMass : (P : Measure E) ES = 1 := by
    have hp := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hWeak hES
    have hconst : (atTop.limsup fun n => ((mu ∘ psi) n : Measure E) ES) = 1 := by
      simp only [Function.comp_apply, hFiniteMass]
      exact limsup_const 1
    rw [hconst] at hp
    exact one_le_prob_iff.mp hp
  have hSupport : ∀ᵐ w ∂(P : Measure E), ∀ t : ℝ≥0, w t ∈ S :=
    (mem_ae_iff_prob_eq_one hES.measurableSet).mpr hMass
  have hInitialFinite (n : ℕ) : (mu n).map (fun w : E => w 0) = diracProba (Y n (z n)) := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map]
    have hMix : mixLaw (Cn n) (pi n) = (Cn n).pathLaw (z n) := by
      unfold mixLaw
      convert Fintype.sum_ite_eq' (z n) (fun v => (Cn n).pathLaw v) using 1
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases hv : v = z n <;> simp [pi, hv]
    change (((mixLaw (Cn n) (pi n)).map
      (fun a => vecPath (tau n) fun j => Y n (a j))).map (fun w : E => w 0)) = _
    rw [hMix, Measure.map_map (continuous_eval_const 0).measurable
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
  have hInitialSeq : Tendsto (fun n => Y n (z n)) atTop (𝓝 x0) :=
    hApprox.comp (tendsto_add_atTop_nat _)
  have hPush := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous
    (mu ∘ psi) P hWeak (continuous_eval_const (0 : ℝ≥0))
  have hDirac : Tendsto (fun n => (mu (psi n)).map (fun w : E => w 0)) atTop
      (𝓝 (diracProba x0)) := by
    simp_rw [hInitialFinite]
    exact (continuous_diracProba.tendsto _).comp (hInitialSeq.comp hPsi.tendsto_atTop)
  have hInitial := tendsto_nhds_unique hPush hDirac
  have hStart : ∀ᵐ w ∂(P : Measure E), w 0 = x0 := by
    have hAE : ∀ᵐ v ∂(P.map (fun w : E => w 0) : Measure (G → ℝ)), v = x0 := by
      rw [hInitial]
      exact (ae_dirac_iff (measurableSet_singleton _)).mpr rfl
    exact ae_of_ae_map (continuous_eval_const 0).aemeasurable hAE
  refine ⟨(P : Measure E), ⟨inferInstance, hStart, hSupport, ?_⟩⟩
  intro f s t hst m r hr h
  let AF : (G → ℝ) → ℝ := fun v => MvPolynomial.eval v (apTruncatedGenerator K α lam f)
  have hF : Continuous (fun v : G → ℝ => MvPolynomial.eval v f) := MvPolynomial.continuous_eval f
  have hAF : Continuous AF := MvPolynomial.continuous_eval _
  have hGen : ∀ eps > 0, ∀ᶠ n in atTop, ∀ v,
      |tau n * ((Cn n).expect ((fun v => MvPolynomial.eval v f) ∘ Y n) v -
        MvPolynomial.eval (Y n v) f) - AF (Y n v)| ≤ eps := by
    intro eps heps
    obtain ⟨B, hB⟩ := exists_apMoranChain_generator_le K hα hlam f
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
    rw [hIntegral]
    change |∫ a, vecTest (fun v : G → ℝ => MvPolynomial.eval v f) AF s t r h
      (vecPath (tau n) fun j => Y n (a j)) ∂(Cn n).pathLaw (z n)| ≤ _
    simpa only [mul_assoc] using hn (z n)
  have hDefect := integral_eq_zero_of_mapClusterPt hCluster (vecTestBCF hF hAF s t r h) hZero
  rw [← hDefect]
  apply integral_congr_ae
  filter_upwards [hSupport] with w hw
  have hClamp : ∀ u : ℝ≥0, clampVec (w u) = w u := fun u => clampVec_of_mem (hScube (hw u))
  change _ = vecTest (fun v : G → ℝ => MvPolynomial.eval v f) AF s t r h w
  simp only [vecTest, hClamp, AF]

/-- Source: audiffren_pardoux2013, eq. (1.1), Theorem 1. -/
theorem apTruncatedDiffusionLaw_existsUnique {K : ℕ} {α lam : ℝ} (hα : 0 ≤ α) (hlam : 0 ≤ lam)
    {x0 : Fin (K + 1) → ℝ} (hx0 : x0 ∈ loadSimplex K) :
    ∃! P : Measure C(ℝ≥0, Fin (K + 1) → ℝ), IsAPTruncatedDiffusionLaw K α lam x0 P := by
  obtain ⟨P, hP⟩ := apTruncatedDiffusionLaw_exists hα hlam hx0
  exact ⟨P, hP, fun Q hQ => apTruncatedDiffusionLaw_unique hQ hP⟩

section ClickingAndExponentialMoment

/-- Source: audiffren_pardoux2013, eq. (1.1). -/
noncomputable def apZeroCoordOp (K : ℕ) (α lam : ℝ) (f : ℝ → ℝ) (x : Fin (K + 1) → ℝ) : ℝ :=
  x 0 * (1 - x 0) * deriv (deriv f) (x 0) +
    MvPolynomial.eval x (apTruncatedDrift K α lam 0) * deriv f (x 0)

theorem eval_apTruncatedGenerator_liftZero (K : ℕ) (α lam : ℝ) (p : ℝ[X])
    (x : Fin (K + 1) → ℝ) :
    MvPolynomial.eval x (apTruncatedGenerator K α lam (Polynomial.aeval (MvPolynomial.X 0) p)) =
      apZeroCoordOp K α lam (fun z => p.eval z) x := by
  have hpderiv : ∀ (q : ℝ[X]) (k : Fin (K + 1)),
      pderiv k (Polynomial.aeval (MvPolynomial.X (0 : Fin (K + 1)) :
          MvPolynomial (Fin (K + 1)) ℝ) q) =
        if k = 0 then Polynomial.aeval (MvPolynomial.X (0 : Fin (K + 1)) :
          MvPolynomial (Fin (K + 1)) ℝ) q.derivative else 0 := by
    intro q k
    induction q using Polynomial.induction_on' with
    | add q1 q2 ih1 ih2 =>
      rw [map_add, map_add, Polynomial.derivative_add, map_add, ih1, ih2]
      split_ifs <;> simp
    | monomial n a =>
      simp only [Polynomial.aeval_monomial, Polynomial.derivative_monomial, algebraMap_eq]
      rw [pderiv_C_mul, Derivation.leibniz_pow, pderiv_X]
      by_cases hk : k = 0
      · subst hk
        simp only [↓reduceIte, Pi.single_eq_same]
        cases n with
        | zero => simp
        | succ m =>
          simp only [Nat.add_one_sub_one, Nat.cast_add, Nat.cast_one, map_mul, map_add, map_one,
            nsmul_eq_mul, map_natCast]
          ring
      · simp [hk]
  have h1 (k : Fin (K + 1)) :
      pderiv k (Polynomial.aeval (MvPolynomial.X (0 : Fin (K + 1)) :
          MvPolynomial (Fin (K + 1)) ℝ) p) =
        if k = 0 then Polynomial.aeval (MvPolynomial.X (0 : Fin (K + 1)) :
          MvPolynomial (Fin (K + 1)) ℝ) p.derivative else 0 := hpderiv p k
  have h2 (j k : Fin (K + 1)) :
      pderiv j (pderiv k (Polynomial.aeval (MvPolynomial.X (0 : Fin (K + 1)) :
          MvPolynomial (Fin (K + 1)) ℝ) p)) =
        if j = 0 ∧ k = 0 then Polynomial.aeval (MvPolynomial.X (0 : Fin (K + 1)) :
          MvPolynomial (Fin (K + 1)) ℝ) p.derivative.derivative
        else 0 := by
    rw [h1 k]
    by_cases hk : k = 0
    · subst hk
      simp only [↓reduceIte, and_true]
      exact hpderiv p.derivative j
    · simp [hk]
  have heval (q : ℝ[X]) :
      MvPolynomial.eval x (Polynomial.aeval (MvPolynomial.X (0 : Fin (K + 1))) q) =
        q.eval (x 0) := by
    induction q using Polynomial.induction_on' with
    | add q1 q2 ih1 ih2 => simp [ih1, ih2]
    | monomial n a => simp [Polynomial.aeval_monomial]
  have hd1 : deriv (fun z => p.eval z) (x 0) = p.derivative.eval (x 0) := p.deriv
  have hd2 : deriv (deriv (fun z => p.eval z)) (x 0) = p.derivative.derivative.eval (x 0) := by
    have he : deriv (fun z => p.eval z) = fun z => p.derivative.eval z := funext fun z => p.deriv
    rw [he]
    exact p.derivative.deriv
  unfold apTruncatedGenerator simplexDiffusionOp apZeroCoordOp
  rw [map_add, map_sum, map_sum, hd1, hd2]
  congr 1
  · rw [Finset.sum_eq_single (0 : Fin (K + 1))]
    · rw [map_sum, Finset.sum_eq_single (0 : Fin (K + 1))]
      · rw [map_mul, map_mul, h2 0 0]
        simp only [and_self, ↓reduceIte, map_sub, eval_X, eval_C, heval]
      · intro k _ hk
        rw [map_mul, map_mul, h2 0 k]
        simp only [hk, and_false, ↓reduceIte, map_zero, mul_zero]
      · intro h0; exact absurd (Finset.mem_univ 0) h0
    · intro j _ hj
      rw [map_sum]
      exact sum_eq_zero fun k _ => by
        rw [map_mul, map_mul, h2 j k]
        simp only [hj, false_and, ↓reduceIte, map_zero, mul_zero]
    · intro h0; exact absurd (Finset.mem_univ 0) h0
  · rw [Finset.sum_eq_single (0 : Fin (K + 1))]
    · rw [map_mul, h1 0]
      simp only [↓reduceIte, heval]
    · intro k _ hk
      rw [map_mul, h1 k]
      simp only [hk, ↓reduceIte, map_zero, mul_zero]
    · intro h0; exact absurd (Finset.mem_univ 0) h0

/-- Source: audiffren_pardoux2013, eq. (1.1). -/
theorem IsAPTruncatedDiffusionLaw.martingale_zeroCoord_contDiff
    {K : ℕ} {α lam : ℝ} {x0 : Fin (K + 1) → ℝ} {P : Measure C(ℝ≥0, Fin (K + 1) → ℝ)}
    (hP : IsAPTruncatedDiffusionLaw K α lam x0 P)
    {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (s t : ℝ≥0) (hst : s ≤ t) (m : ℕ) (r : Fin m → ℝ≥0) (hr : ∀ j, r j ≤ s)
    (h : (Fin m → Fin (K + 1) → ℝ) →ᵇ ℝ) :
    (∫ w, (f (w t 0) - f (w s 0) -
      ∫ u in (s : ℝ)..t, apZeroCoordOp K α lam f (w u.toNNReal)) *
        h (fun j => w (r j)) ∂P) = 0 := by
  classical
  let _ := hP.isProbabilityMeasure
  let E := C(ℝ≥0, Fin (K + 1) → ℝ)
  let H : E → ℝ := fun w => h (fun j => w (r j))
  let defect (g : ℝ → ℝ) (w : E) : ℝ :=
    (g (w t 0) - g (w s 0) - ∫ u in (s : ℝ)..t, apZeroCoordOp K α lam g (w u.toNNReal)) * H w
  have hHc : Continuous H := h.continuous.comp (continuous_pi fun j => continuous_eval_const _)
  have hHb : ∀ w, ‖H w‖ ≤ ‖h‖ := fun w => h.norm_coe_le_norm _
  have hfc : Continuous f := hf.continuous
  have hfd : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hf1 : ContDiff ℝ 1 (deriv f) :=
    (contDiff_succ_iff_deriv (n := 1)).mp (show ContDiff ℝ (1 + 1) f from hf) |>.2.2
  have hf1c : Continuous (deriv f) := hf1.continuous
  have hf1d : Differentiable ℝ (deriv f) := hf1.differentiable (by norm_num)
  have hf2c : Continuous (deriv (deriv f)) := continuous_deriv_deriv_of_contDiff_two hf
  have hb0c : Continuous fun x : Fin (K + 1) → ℝ =>
      MvPolynomial.eval x (apTruncatedDrift K α lam 0) :=
    MvPolynomial.continuous_eval _
  have hAc (g : ℝ → ℝ) (hg1 : Continuous (deriv g)) (hg2 : Continuous (deriv (deriv g))) :
      Continuous (apZeroCoordOp K α lam g) := by
    unfold apZeroCoordOp
    have h0 : Continuous fun x : Fin (K + 1) → ℝ => x 0 := continuous_apply 0
    exact ((h0.mul (continuous_const.sub h0)).mul (hg2.comp h0)).add (hb0c.mul (hg1.comp h0))
  have hdefI (g : ℝ → ℝ) (hgc : Continuous g) (hAg : Continuous (apZeroCoordOp K α lam g)) :
      Integrable (defect g) P := by
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hgc.continuousOn
    obtain ⟨D, hD⟩ := (isCompact_loadSimplex K).exists_bound_of_continuousOn hAg.continuousOn
    have hgi (v : ℝ≥0) : Integrable (fun w : E => g (w v 0)) P := by
      refine Integrable.mono' (integrable_const |B|)
        (hgc.comp ((continuous_apply 0).comp (continuous_eval_const v))).aestronglyMeasurable ?_
      filter_upwards [hP.mem_ae] with w hw
      have h0 : w v 0 ∈ Icc (0 : ℝ) 1 := loadSimplex_subset_cube K (hw v) 0 (mem_univ 0)
      exact (hB (w v 0) h0).trans (le_abs_self B)
    have hJc : Continuous fun w : E =>
        ∫ u in (s : ℝ)..t, apZeroCoordOp K α lam g (w u.toNNReal) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun (w : E) (u : ℝ) => apZeroCoordOp K α lam g (w u.toNNReal))
        (hAg.comp (continuous_eval.comp
          (continuous_fst.prodMk (continuous_real_toNNReal.comp continuous_snd)))) _ _
    have hJi : Integrable (fun w : E =>
        ∫ u in (s : ℝ)..t, apZeroCoordOp K α lam g (w u.toNNReal)) P := by
      refine Integrable.mono' (integrable_const (|D| * |(t : ℝ) - s|)) hJc.aestronglyMeasurable ?_
      filter_upwards [hP.mem_ae] with w hw
      exact intervalIntegral.norm_integral_le_of_norm_le_const fun u _ =>
        (hD _ (hw _)).trans (le_abs_self D)
    exact ((hgi t).sub (hgi s) |>.sub hJi).mul_bdd hHc.aestronglyMeasurable (ae_of_all _ hHb)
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
  have happrox : ∀ eps : ℝ, 0 < eps → ∃ p : ℝ[X],
      (∀ z ∈ Icc (0 : ℝ) 1, |p.eval z - f z| ≤ eps) ∧
      (∀ z ∈ Icc (0 : ℝ) 1, |p.derivative.eval z - deriv f z| ≤ eps) ∧
      (∀ z ∈ Icc (0 : ℝ) 1, |p.derivative.derivative.eval z - deriv (deriv f) z| ≤ eps) := by
    intro eps heps
    obtain ⟨q, hq⟩ := exists_polynomial_near_of_continuousOn 0 1
      (deriv (deriv f)) hf2c.continuousOn eps heps
    let p : ℝ[X] := Polynomial.C (f 0) + Polynomial.C (deriv f 0) * Polynomial.X +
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
    have hp0 : p.eval 0 = f 0 := by simp [p, Polynomial.eval_finsetSum, pow_succ]
    have hp1 : p.derivative.eval 0 = deriv f 0 := by
      simp [p, Polynomial.eval_finsetSum, pow_succ]
    have hb2 : ∀ z ∈ Icc (0 : ℝ) 1,
        |p.derivative.derivative.eval z - deriv (deriv f) z| ≤ eps := by
      simpa only [hp2] using fun z hz => (hq z hz).le
    have hb1 : ∀ z ∈ Icc (0 : ℝ) 1, |p.derivative.eval z - deriv f z| ≤ eps :=
      herror eps heps.le (fun z => p.derivative.eval z - deriv f z)
        (fun z => p.derivative.derivative.eval z - deriv (deriv f) z)
        (fun z => (p.derivative.hasDerivAt z).sub (hf1d z).hasDerivAt)
        (p.derivative.derivative.continuous.sub hf2c) (sub_eq_zero.mpr hp1) hb2
    refine ⟨p, ?_, hb1, hb2⟩
    exact herror eps heps.le (fun z => p.eval z - f z)
      (fun z => p.derivative.eval z - deriv f z)
      (fun z => (p.hasDerivAt z).sub (hfd z).hasDerivAt)
      (p.derivative.continuous.sub hf1c) (sub_eq_zero.mpr hp0) hb1
  obtain ⟨Bb, hBb⟩ := (isCompact_loadSimplex K).exists_bound_of_continuousOn hb0c.continuousOn
  let L : ℝ := (2 + |(t : ℝ) - s| * (1 + |Bb|)) * ‖h‖
  have hmain : ∀ eps : ℝ, 0 < eps → |∫ w, defect f w ∂P| ≤ L * eps := by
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
      have hm := hP.martingale (Polynomial.aeval (MvPolynomial.X 0) p) s t hst m r hr h
      have heval (q : ℝ[X]) (x : Fin (K + 1) → ℝ) :
          MvPolynomial.eval x (Polynomial.aeval (MvPolynomial.X (0 : Fin (K + 1))) q) =
            q.eval (x 0) := by
        induction q using Polynomial.induction_on' with
        | add q1 q2 ih1 ih2 => simp [ih1, ih2]
        | monomial n a => simp [Polynomial.aeval_monomial]
      simpa only [defect, H, heval p, eval_apTruncatedGenerator_liftZero] using hm
    have hAerr (x : Fin (K + 1) → ℝ) (hx : x ∈ loadSimplex K) :
        |apZeroCoordOp K α lam (fun z => p.eval z) x - apZeroCoordOp K α lam f x| ≤
          (1 + |Bb|) * eps := by
      have h0 : x 0 ∈ Icc (0 : ℝ) 1 := loadSimplex_subset_cube K hx 0 (mem_univ 0)
      have hzprod : 0 ≤ x 0 * (1 - x 0) := mul_nonneg h0.1 (sub_nonneg.mpr h0.2)
      have hzprod1 : x 0 * (1 - x 0) ≤ 1 := by nlinarith [sq_nonneg (x 0)]
      have hbx : |MvPolynomial.eval x (apTruncatedDrift K α lam 0)| ≤ |Bb| := by
        have := (hBb x hx).trans (le_abs_self Bb)
        rwa [Real.norm_eq_abs] at this
      have hd1 : deriv (fun z => p.eval z) (x 0) = p.derivative.eval (x 0) := p.deriv
      have hd2 : deriv (deriv (fun z => p.eval z)) (x 0) = p.derivative.derivative.eval (x 0) := by
        have he : deriv (fun z => p.eval z) = fun z => p.derivative.eval z :=
          funext fun z => p.deriv
        rw [he]
        exact p.derivative.deriv
      unfold apZeroCoordOp
      rw [hd1, hd2]
      have hsplit : x 0 * (1 - x 0) * p.derivative.derivative.eval (x 0) +
          MvPolynomial.eval x (apTruncatedDrift K α lam 0) * p.derivative.eval (x 0) -
          (x 0 * (1 - x 0) * deriv (deriv f) (x 0) +
            MvPolynomial.eval x (apTruncatedDrift K α lam 0) * deriv f (x 0)) =
          (x 0 * (1 - x 0)) * (p.derivative.derivative.eval (x 0) - deriv (deriv f) (x 0)) +
          MvPolynomial.eval x (apTruncatedDrift K α lam 0) *
            (p.derivative.eval (x 0) - deriv f (x 0)) := by ring
      rw [hsplit]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul (x 0 * (1 - x 0)) _, abs_of_nonneg hzprod, abs_mul]
      have t1 := mul_le_mul hzprod1 (hp2 (x 0) h0) (abs_nonneg _) zero_le_one
      have t2 := mul_le_mul hbx (hp1 (x 0) h0) (abs_nonneg _) (abs_nonneg Bb)
      linarith
    have hpt : ∀ᵐ w ∂P, |defect f w - defect (fun z => p.eval z) w| ≤ L * eps := by
      filter_upwards [hP.mem_ae] with w hw
      have h0t : w t 0 ∈ Icc (0 : ℝ) 1 := loadSimplex_subset_cube K (hw t) 0 (mem_univ 0)
      have h0s : w s 0 ∈ Icc (0 : ℝ) 1 := loadSimplex_subset_cube K (hw s) 0 (mem_univ 0)
      have hI : |(∫ u in (s : ℝ)..t, apZeroCoordOp K α lam (fun z => p.eval z) (w u.toNNReal)) -
          ∫ u in (s : ℝ)..t, apZeroCoordOp K α lam f (w u.toNNReal)| ≤
          ((1 + |Bb|) * eps) * |(t : ℝ) - s| := by
        have hint1 : IntervalIntegrable
            (fun u : ℝ => apZeroCoordOp K α lam (fun z => p.eval z) (w u.toNNReal)) volume s t :=
          ((hAc _ hp1c hp2c).comp (w.continuous.comp continuous_real_toNNReal)).intervalIntegrable
            _ _
        have hint2 : IntervalIntegrable
            (fun u : ℝ => apZeroCoordOp K α lam f (w u.toNNReal)) volume s t :=
          ((hAc _ hf1c hf2c).comp (w.continuous.comp continuous_real_toNNReal)).intervalIntegrable
            _ _
        rw [← intervalIntegral.integral_sub hint1 hint2]
        have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (s : ℝ)) (b := t)
          (C := (1 + |Bb|) * eps)
          (f := fun u => apZeroCoordOp K α lam (fun z => p.eval z) (w u.toNNReal) -
            apZeroCoordOp K α lam f (w u.toNNReal))
          (fun u _ => by rw [Real.norm_eq_abs]; exact hAerr _ (hw _))
        rwa [Real.norm_eq_abs] at this
      have heq : defect f w - defect (fun z => p.eval z) w =
          ((f (w t 0) - p.eval (w t 0)) - (f (w s 0) - p.eval (w s 0)) +
            ((∫ u in (s : ℝ)..t, apZeroCoordOp K α lam (fun z => p.eval z) (w u.toNNReal)) -
              ∫ u in (s : ℝ)..t, apZeroCoordOp K α lam f (w u.toNNReal))) * H w := by
        dsimp only [defect]
        ring
      rw [heq, abs_mul]
      have h1 : |f (w t 0) - p.eval (w t 0)| ≤ eps := by
        rw [abs_sub_comm]; exact hp0 (w t 0) h0t
      have h2 : |f (w s 0) - p.eval (w s 0)| ≤ eps := by
        rw [abs_sub_comm]; exact hp0 (w s 0) h0s
      have hbr : |(f (w t 0) - p.eval (w t 0)) - (f (w s 0) - p.eval (w s 0)) +
          ((∫ u in (s : ℝ)..t, apZeroCoordOp K α lam (fun z => p.eval z) (w u.toNNReal)) -
            ∫ u in (s : ℝ)..t, apZeroCoordOp K α lam f (w u.toNNReal))| ≤
          (2 + |(t : ℝ) - s| * (1 + |Bb|)) * eps := by
        refine (abs_add_le _ _).trans ?_
        have hs' := (abs_sub _ _).trans (add_le_add h1 h2)
        linarith
      have hHw : |H w| ≤ ‖h‖ := by simpa only [Real.norm_eq_abs] using hHb w
      exact (mul_le_mul hbr hHw (abs_nonneg _) (by positivity)).trans_eq (by dsimp [L]; ring)
    have hIf := hdefI f hfc (hAc f hf1c hf2c)
    have hIp := hdefI (fun z => p.eval z) p.continuous (hAc _ hp1c hp2c)
    have hsub : (∫ w, defect f w ∂P) = ∫ w, (defect f w - defect (fun z => p.eval z) w) ∂P := by
      rw [integral_sub hIf hIp, hzero, sub_zero]
    rw [hsub]
    calc |∫ w, (defect f w - defect (fun z => p.eval z) w) ∂P|
        ≤ ∫ w, |defect f w - defect (fun z => p.eval z) w| ∂P := abs_integral_le_integral_abs
      _ ≤ ∫ _w, L * eps ∂P := integral_mono_ae (hIf.sub hIp).abs (integrable_const _) hpt
      _ = L * eps := by simp
  have hL0 : 0 ≤ L := by dsimp [L]; positivity
  by_contra hne
  have hpos : 0 < |∫ w, defect f w ∂P| := abs_pos.mpr hne
  have h1 := hmain (|∫ w, defect f w ∂P| / (2 * (L + 1))) (by positivity)
  have h2 : L * (|∫ w, defect f w ∂P| / (2 * (L + 1))) < |∫ w, defect f w ∂P| := by
    have hden : (0 : ℝ) < 2 * (L + 1) := by positivity
    rw [mul_div_assoc', div_lt_iff₀ hden]
    nlinarith
  linarith

/-- Source: audiffren_pardoux2013, eq. (1.1), Theorem 2. -/
theorem IsAPTruncatedDiffusionLaw.zeroCoord_lower_absorbing_ae
    {K : ℕ} (hK : 1 ≤ K) {α lam : ℝ} (hα : 0 ≤ α) (hlam : 0 ≤ lam)
    {x0 : Fin (K + 1) → ℝ} {P : Measure C(ℝ≥0, Fin (K + 1) → ℝ)}
    (hP : IsAPTruncatedDiffusionLaw K α lam x0 P) :
    ∀ᵐ w ∂P, ∀ s t : ℝ≥0, s ≤ t → w s 0 = 0 → w t 0 = 0 := by
  let _ := hP.isProbabilityMeasure
  let k : ℝ := α * (K : ℝ)
  have hk : 0 ≤ k := mul_nonneg hα (Nat.cast_nonneg K)
  let g : ℝ → ℝ := fun z => ∫ y in (0 : ℝ)..z, Real.exp (-k * y)
  have hexpc : Continuous fun y : ℝ => Real.exp (-k * y) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have hgd (z : ℝ) : HasDerivAt g (Real.exp (-k * z)) z :=
    (hexpc.integral_hasStrictDerivAt 0 z).hasDerivAt
  have hgderiv : deriv g = fun z => Real.exp (-k * z) := funext fun z => (hgd z).deriv
  have hgC : ContDiff ℝ 2 g := by
    apply (contDiff_succ_iff_deriv (n := 1)).mpr
    refine ⟨fun z => (hgd z).differentiableAt, by norm_num, ?_⟩
    rw [hgderiv]
    fun_prop
  have hgdd (z : ℝ) : deriv (deriv g) z = -k * Real.exp (-k * z) := by
    rw [hgderiv]
    have hd : HasDerivAt (fun y : ℝ => Real.exp (-k * y)) (-k * Real.exp (-k * z)) z :=
      (((hasDerivAt_id z).const_mul (-k)).exp).congr_deriv (by simp only [id_eq]; ring)
    exact hd.deriv
  have hg01 (z : ℝ) (hz : z ∈ Icc (0 : ℝ) 1) : g z ∈ Icc (0 : ℝ) 1 := by
    constructor
    · exact intervalIntegral.integral_nonneg hz.1 fun y _ => (Real.exp_pos _).le
    · have hle : (∫ y in (0 : ℝ)..z, Real.exp (-k * y)) ≤ ∫ _y in (0 : ℝ)..z, (1 : ℝ) :=
        intervalIntegral.integral_mono_on hz.1 (hexpc.intervalIntegrable _ _)
          intervalIntegrable_const fun y hy => Real.exp_le_one_iff.mpr (by nlinarith [hy.1])
      have h1 : (∫ _y in (0 : ℝ)..z, (1 : ℝ)) = z := by simp
      linarith [hz.2]
  have hgzero (z : ℝ) (hz : z ∈ Icc (0 : ℝ) 1) : g z = 0 → z = 0 := by
    intro hgz
    by_contra hne
    have hzpos : 0 < z := lt_of_le_of_ne hz.1 (Ne.symm hne)
    have hpos : 0 < g z := by
      have hlow : (∫ _y in (0 : ℝ)..z, Real.exp (-k)) ≤ g z :=
        intervalIntegral.integral_mono_on hz.1 intervalIntegrable_const
          (hexpc.intervalIntegrable _ _)
          fun y hy => Real.exp_le_exp.mpr (by nlinarith [hy.2, hz.2])
      have : (∫ _y in (0 : ℝ)..z, Real.exp (-k)) = z * Real.exp (-k) := by simp
      rw [this] at hlow
      exact lt_of_lt_of_le (mul_pos hzpos (Real.exp_pos _)) hlow
    linarith
  have hsign (x : Fin (K + 1) → ℝ) (hx : x ∈ loadSimplex K) :
      apZeroCoordOp K α lam g x ≤ 0 := by
    unfold apZeroCoordOp
    rw [hgdd, hgderiv]
    have h0 : x 0 ∈ Icc (0 : ℝ) 1 := loadSimplex_subset_cube K hx 0 (mem_univ 0)
    have hb := eval_apTruncatedDrift_zero_le (lam := lam) hK hα hx
    have hexp : 0 < Real.exp (-k * x 0) := Real.exp_pos _
    have hmul := mul_le_mul_of_nonneg_right hb hexp.le
    have hlam0 : 0 ≤ lam * x 0 * Real.exp (-k * x 0) :=
      mul_nonneg (mul_nonneg hlam h0.1) hexp.le
    dsimp only [k] at *
    linarith
  let gc : C(Fin (K + 1) → ℝ, ℝ) := ⟨fun x => g (x 0), hgC.continuous.comp (continuous_apply 0)⟩
  let F : C(ℝ≥0, Fin (K + 1) → ℝ) → C(ℝ≥0, ℝ) := fun w => gc.comp w
  have hFc : Continuous F := gc.continuous_postcomp
  let Q : Measure C(ℝ≥0, ℝ) := P.map F
  have _ : IsProbabilityMeasure Q := by dsimp [Q]; infer_instance
  have hqmem : ∀ᵐ v ∂Q, ∀ t : ℝ≥0, v t ∈ Icc (0 : ℝ) 1 := by
    have hs : MeasurableSet {v : C(ℝ≥0, ℝ) | ∀ t : ℝ≥0, v t ∈ Icc (0 : ℝ) 1} := by
      simp only [ofPred_forall]
      exact (isClosed_iInter fun t => isClosed_Icc.preimage (continuous_eval_const t)).measurableSet
    apply (ae_map_iff hFc.measurable.aemeasurable hs).2
    filter_upwards [hP.mem_ae] with w hw t
    exact hg01 (w t 0) (loadSimplex_subset_cube K (hw t) 0 (mem_univ 0))
  have hqSuper : ∀ s t : ℝ≥0, s ≤ t →
      ∀ (m : ℕ) (r : Fin m → ℝ≥0), (∀ j, r j ≤ s) →
      ∀ h : (Fin m → ℝ) →ᵇ ℝ, (∀ z, 0 ≤ h z) →
        (∫ v, (v t - v s) * h (fun j => v (r j)) ∂Q) ≤ 0 := by
    intro s t hst m r hr h hnon
    let lift : C(Fin m → Fin (K + 1) → ℝ, Fin m → ℝ) :=
      ⟨fun z j => g (z j 0),
        continuous_pi fun j => hgC.continuous.comp ((continuous_apply 0).comp (continuous_apply j))⟩
    have hh := hP.martingale_zeroCoord_contDiff hgC s t hst m r hr (h.compContinuous lift)
    have hc : Continuous fun v : C(ℝ≥0, ℝ) => (v t - v s) * h (fun j => v (r j)) :=
      ((continuous_eval_const t).sub (continuous_eval_const s)).mul
        (h.continuous.comp (continuous_pi fun j => continuous_eval_const (r j)))
    change (∫ v, (v t - v s) * h (fun j => v (r j)) ∂P.map F) ≤ 0
    rw [integral_map hFc.measurable.aemeasurable hc.aestronglyMeasurable]
    let A := apZeroCoordOp K α lam g
    let H : C(ℝ≥0, Fin (K + 1) → ℝ) → ℝ := fun w => h (fun j => g (w (r j) 0))
    let J : C(ℝ≥0, Fin (K + 1) → ℝ) → ℝ := fun w => ∫ u in (s : ℝ)..t, A (w u.toNNReal)
    have hHc : Continuous H := h.continuous.comp
      (continuous_pi fun j => hgC.continuous.comp
        ((continuous_apply 0).comp (continuous_eval_const (r j))))
    have hAg : Continuous A := by
      unfold A apZeroCoordOp
      have h1 : Continuous (deriv g) := (hgC.deriv' (n := 1)).continuous
      have h2 : Continuous (deriv (deriv g)) := continuous_deriv_deriv_of_contDiff_two hgC
      have h0 : Continuous fun x : Fin (K + 1) → ℝ => x 0 := continuous_apply 0
      exact ((h0.mul (continuous_const.sub h0)).mul (h2.comp h0)).add
        ((MvPolynomial.continuous_eval _).mul (h1.comp h0))
    have hJc : Continuous J :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun (w : C(ℝ≥0, Fin (K + 1) → ℝ)) (u : ℝ) => A (w u.toNNReal))
        (hAg.comp (continuous_eval.comp
          (continuous_fst.prodMk (continuous_real_toNNReal.comp continuous_snd)))) _ _
    obtain ⟨D, hD⟩ := (isCompact_loadSimplex K).exists_bound_of_continuousOn hAg.continuousOn
    have hgi (v : ℝ≥0) : Integrable (fun w : C(ℝ≥0, Fin (K + 1) → ℝ) => g (w v 0)) P := by
      have hgv : Continuous fun w : C(ℝ≥0, Fin (K + 1) → ℝ) => g (w v 0) :=
        hgC.continuous.comp ((continuous_apply 0).comp (continuous_eval_const v))
      refine Integrable.of_bound hgv.aestronglyMeasurable 1 ?_
      filter_upwards [hP.mem_ae] with w hw
      have h0 := hg01 (w v 0) (loadSimplex_subset_cube K (hw v) 0 (mem_univ 0))
      rw [Real.norm_eq_abs, abs_of_nonneg h0.1]
      exact h0.2
    have hJi : Integrable J P := by
      refine Integrable.mono' (integrable_const (|D| * |(t : ℝ) - s|)) hJc.aestronglyMeasurable ?_
      filter_upwards [hP.mem_ae] with w hw
      exact intervalIntegral.norm_integral_le_of_norm_le_const fun u _ =>
        (hD _ (hw _)).trans (le_abs_self D)
    have hHb : ∀ᵐ w ∂P, ‖H w‖ ≤ ‖h‖ := ae_of_all _ fun w => h.norm_coe_le_norm _
    have hbaseI := ((hgi t).sub (hgi s)).mul_bdd hHc.aestronglyMeasurable hHb
    have hdefI := (((hgi t).sub (hgi s)).sub hJi).mul_bdd hHc.aestronglyMeasurable hHb
    have hcmp : (∫ w, (g (w t 0) - g (w s 0)) * H w ∂P) ≤
        ∫ w, (g (w t 0) - g (w s 0) - J w) * H w ∂P := by
      refine integral_mono_ae hbaseI hdefI ?_
      filter_upwards [hP.mem_ae] with w hw
      have hJnon : J w ≤ 0 := by
        dsimp only [J]
        rw [intervalIntegral.integral_of_le (show (s : ℝ) ≤ t from hst)]
        exact integral_nonpos_of_ae (ae_of_all _ fun u => hsign _ (hw _))
      refine mul_le_mul_of_nonneg_right ?_ (hnon _)
      linarith
    have heq : (∫ w, (g (w t 0) - g (w s 0) - J w) * H w ∂P) = 0 := by
      simpa only [J, A, H, lift, BoundedContinuousFunction.compContinuous_apply,
        ContinuousMap.coe_mk] using hh
    change (∫ w, (g (w t 0) - g (w s 0)) * H w ∂P) ≤ 0
    exact hcmp.trans_eq heq
  have ha := lower_absorbing_ae_of_coordinate_supermartingale hqmem hqSuper
  have hap := ae_of_ae_map hFc.measurable.aemeasurable ha
  filter_upwards [hap, hP.mem_ae] with w hw hmem s t hst hs
  have hgs : g (w s 0) = 0 := by simp [g, hs]
  have hgt : g (w t 0) = 0 := hw s t hst hgs
  exact hgzero (w t 0) (loadSimplex_subset_cube K (hmem t) 0 (mem_univ 0)) hgt

/-- Source: audiffren_pardoux2013, eq. (1.1), Theorem 2. -/
noncomputable def apTruncatedClickTime {K : ℕ} (w : C(ℝ≥0, Fin (K + 1) → ℝ)) : ℝ≥0∞ :=
  sInf ((fun t : ℝ≥0 => (t : ℝ≥0∞)) '' {t : ℝ≥0 | w t 0 = 0})

/-- Source: audiffren_pardoux2013, eq. (1.1), Theorem 2. -/
theorem IsAPTruncatedDiffusionLaw.click_exp_moment_finite
    {K : ℕ} (hK : 1 ≤ K) {α lam η : ℝ} (hα : 0 ≤ α) (hlam : 0 < lam)
    (hη0 : 0 < η) (hηle : η ≤ lam / 4 * Real.exp (-(α * (K : ℝ))))
    {x0 : Fin (K + 1) → ℝ} {P : Measure C(ℝ≥0, Fin (K + 1) → ℝ)}
    (hP : IsAPTruncatedDiffusionLaw K α lam x0 P) :
    let c : ℝ := Real.exp (-(α * (K : ℝ))) * min (1 / 2 : ℝ) lam / 2
    (∀ᵐ w ∂P, apTruncatedClickTime w < ⊤) ∧
      (∀ᵐ w ∂P, ∃ T : ℝ≥0, ∀ t : ℝ≥0, T ≤ t → w t 0 = 0) ∧
      (∫⁻ w, ENNReal.ofReal (Real.exp (η * (apTruncatedClickTime w).toReal)) ∂P) ≤
        ENNReal.ofReal (1 + 2 * η / c) := by
  intro c
  classical
  let _ := hP.isProbabilityMeasure
  let k : ℝ := α * (K : ℝ)
  have hk : 0 ≤ k := mul_nonneg hα (Nat.cast_nonneg K)
  let d : ℝ := min (1 / 2 : ℝ) lam
  have hd : 0 < d := lt_min (by norm_num) hlam
  have hc : 0 < c := div_pos (mul_pos (Real.exp_pos _) hd) (by norm_num)
  let Dfn (eps z : ℝ) : ℝ :=
    (Real.exp (-k * z) * (z + eps) ^ (-(1 / 2 : ℝ)) / 2) *
      (z * (1 - z) / (2 * (z + eps)) + lam * z)
  have hbarrier (eps : ℝ) (heps : 0 < eps) : ∃ f : ℝ → ℝ,
      ContDiff ℝ 2 f ∧ f 0 = 0 ∧
      (∀ z ∈ Icc (0 : ℝ) 1, f z ∈ Icc (0 : ℝ) 1) ∧
      (∀ z ∈ Icc (0 : ℝ) 1, f z ≤ z * (z + eps) ^ (-(1 / 2 : ℝ))) ∧
      (∀ x ∈ loadSimplex K, apZeroCoordOp K α lam f x ≤ -Dfn eps (x 0)) := by
    let gam : ℝ → ℝ := fun z =>
      eps / 4 + (z + eps - eps / 4) * Real.smoothTransition (4 * (z + eps) / eps - 1)
    have hgampos (z : ℝ) : 0 < gam z := by
      by_cases hz : eps / 4 ≤ z + eps
      · exact add_pos_of_pos_of_nonneg (by linarith)
          (mul_nonneg (sub_nonneg.mpr hz) (Real.smoothTransition.nonneg _))
      · have hh : 4 * (z + eps) / eps - 1 ≤ 0 := by
          have hs : 4 * (z + eps) / eps ≤ (1 : ℝ) := (div_le_iff₀ heps).mpr (by linarith)
          linarith
        simp only [gam, Real.smoothTransition.zero_of_nonpos hh, mul_zero, add_zero]
        linarith
    have hgameq (z : ℝ) (hz : eps / 2 ≤ z + eps) : gam z = z + eps := by
      have hh : 1 ≤ 4 * (z + eps) / eps - 1 := by
        have hs := (le_div_iff₀ heps).mpr (show 2 * eps ≤ 4 * (z + eps) by linarith)
        linarith
      simp only [gam, Real.smoothTransition.one_of_one_le hh, mul_one]
      ring
    have hgamC : ContDiff ℝ 1 gam := by
      apply ContDiff.add contDiff_const
      apply ContDiff.mul ((contDiff_id.add contDiff_const).sub contDiff_const)
      exact Real.smoothTransition.contDiff.comp (by fun_prop)
    let G : ℝ → ℝ := fun z => Real.exp (-k * z) * (gam z) ^ (-(1 / 2 : ℝ)) / 2
    have hGC : ContDiff ℝ 1 G :=
      ((ContDiff.mul (by fun_prop)
        (hgamC.rpow_const_of_ne fun z => (hgampos z).ne'))).div_const 2
    have hGpos (z : ℝ) : 0 < G z :=
      div_pos (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos (hgampos z) _)) (by norm_num)
    let f : ℝ → ℝ := fun z => ∫ y in (0 : ℝ)..z, G y
    have hfd (z : ℝ) : HasDerivAt f (G z) z :=
      (hGC.continuous.integral_hasStrictDerivAt 0 z).hasDerivAt
    have hderiv : deriv f = G := funext fun z => (hfd z).deriv
    have hfC : ContDiff ℝ 2 f := by
      apply (contDiff_succ_iff_deriv (n := 1)).mpr
      refine ⟨fun z => (hfd z).differentiableAt, by norm_num, ?_⟩
      rw [hderiv]
      exact hGC
    have hGeq (z : ℝ) (hz : eps / 2 ≤ z + eps) :
        G z = Real.exp (-k * z) * (z + eps) ^ (-(1 / 2 : ℝ)) / 2 := by
      dsimp only [G]
      rw [hgameq z hz]
    have hsqrtBound (z : ℝ) (hz : z ∈ Icc (0 : ℝ) 1) :
        f z ≤ Real.sqrt (z + eps) - Real.sqrt eps := by
      have hhi (y : ℝ) (hy : y ∈ Icc (0 : ℝ) z) :
          G y ≤ (1 / 2 : ℝ) * (y + eps) ^ (-(1 / 2 : ℝ)) := by
        rw [hGeq y (by linarith [heps, hy.1])]
        have he : Real.exp (-k * y) ≤ 1 := Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hk) hy.1)
        have hp : 0 ≤ (y + eps) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (by linarith [hy.1, heps]) _
        nlinarith
      have hderivS (y : ℝ) (hy : y ∈ uIcc (0 : ℝ) z) :
          HasDerivAt (fun u : ℝ => Real.sqrt (u + eps))
            ((1 / 2 : ℝ) * (y + eps) ^ (-(1 / 2 : ℝ))) y := by
        have hy0 : 0 < y + eps := by
          rw [uIcc_of_le hz.1] at hy
          linarith [hy.1, heps]
        have hd1 : HasDerivAt (fun u : ℝ => (u + eps) ^ (1 / 2 : ℝ))
            ((1 / 2 : ℝ) * (y + eps) ^ ((1 / 2 : ℝ) - 1)) y := by
          simpa using ((hasDerivAt_id y).add_const eps).rpow_const
            (Or.inl hy0.ne') (p := (1 / 2 : ℝ))
        have heq : (fun u : ℝ => Real.sqrt (u + eps)) =ᶠ[𝓝 y]
            (fun u : ℝ => (u + eps) ^ (1 / 2 : ℝ)) :=
          Eventually.of_forall fun u => Real.sqrt_eq_rpow (u + eps)
        refine (hd1.congr_of_eventuallyEq heq).congr_deriv ?_
        norm_num
      have hintS : IntervalIntegrable (fun y : ℝ => (1 / 2 : ℝ) * (y + eps) ^ (-(1 / 2 : ℝ)))
          volume 0 z := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [uIcc_of_le hz.1]
        intro y hy
        exact (continuousAt_const.mul
          (((continuousAt_id.add continuousAt_const).rpow_const
            (Or.inl (by linarith [hy.1, heps] : y + eps ≠ 0))))).continuousWithinAt
      have hmono := intervalIntegral.integral_mono_on hz.1 (hGC.continuous.intervalIntegrable 0 z)
        hintS hhi
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderivS hintS
      simpa only [zero_add] using hmono.trans_eq hftc
    refine ⟨f, hfC, by simp [f], ?_, ?_, ?_⟩
    · intro z hz
      refine ⟨intervalIntegral.integral_nonneg hz.1 fun y _ => (hGpos y).le, ?_⟩
      refine (hsqrtBound z hz).trans ?_
      have h1 : Real.sqrt (z + eps) ≤ Real.sqrt z + Real.sqrt eps := by
        have hsq : Real.sqrt (z + eps) ^ 2 ≤ (Real.sqrt z + Real.sqrt eps) ^ 2 := by
          rw [Real.sq_sqrt (by linarith [hz.1, heps]), add_sq, Real.sq_sqrt hz.1,
            Real.sq_sqrt heps.le]
          have : 0 ≤ 2 * Real.sqrt z * Real.sqrt eps := by positivity
          linarith
        nlinarith [Real.sqrt_nonneg (z + eps), Real.sqrt_nonneg z, Real.sqrt_nonneg eps]
      have h2 : Real.sqrt z ≤ 1 := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt hz.2
      linarith
    · intro z hz
      refine (hsqrtBound z hz).trans ?_
      have hz0 : 0 < z + eps := by linarith [hz.1, heps]
      have hspos : 0 < Real.sqrt (z + eps) := Real.sqrt_pos.mpr hz0
      have hsum : 0 < Real.sqrt (z + eps) + Real.sqrt eps := by positivity
      have hdiff : (Real.sqrt (z + eps) - Real.sqrt eps) * (Real.sqrt (z + eps) + Real.sqrt eps) =
          z := by
        nlinarith [Real.sq_sqrt hz0.le, Real.sq_sqrt heps.le]
      have hrpow : (z + eps) ^ (-(1 / 2 : ℝ)) = (Real.sqrt (z + eps))⁻¹ := by
        rw [Real.rpow_neg hz0.le, ← Real.sqrt_eq_rpow]
      rw [hrpow, ← div_eq_mul_inv, le_div_iff₀ hspos]
      have hle : Real.sqrt (z + eps) ≤ Real.sqrt (z + eps) + Real.sqrt eps :=
        le_add_of_nonneg_right (Real.sqrt_nonneg eps)
      have hnn : 0 ≤ Real.sqrt (z + eps) - Real.sqrt eps :=
        sub_nonneg.mpr (Real.sqrt_le_sqrt (by linarith [hz.1]))
      nlinarith
    · intro x hx
      have hz : x 0 ∈ Icc (0 : ℝ) 1 := loadSimplex_subset_cube K hx 0 (mem_univ 0)
      have hz0 : 0 < x 0 + eps := add_pos_of_nonneg_of_pos hz.1 heps
      have hEq : G =ᶠ[𝓝 (x 0)] (fun y => Real.exp (-k * y) * (y + eps) ^ (-(1 / 2 : ℝ)) / 2) := by
        filter_upwards [eventually_gt_nhds (show -eps / 2 < x 0 by linarith [heps, hz.1])] with y hy
        exact hGeq y (by linarith)
      have hOrig : HasDerivAt
          (fun y : ℝ => Real.exp (-k * y) * (y + eps) ^ (-(1 / 2 : ℝ)) / 2)
          ((Real.exp (-k * x 0) * (x 0 + eps) ^ (-(1 / 2 : ℝ)) / 2) *
            (-k - 1 / (2 * (x 0 + eps)))) (x 0) := by
        have hdg := ((hasDerivAt_id (x 0)).add_const eps).rpow_const
          (Or.inl hz0.ne') (p := -(1 / 2 : ℝ))
        have hdg' := (((hasDerivAt_id (x 0)).const_mul (-k)).exp.mul hdg).div_const 2
        refine hdg'.congr_deriv ?_
        have hp : (x 0 + eps) ^ (-(1 / 2 : ℝ) - 1) =
            (x 0 + eps) ^ (-(1 / 2 : ℝ)) / (x 0 + eps) := by
          rw [Real.rpow_sub hz0, Real.rpow_one]
        simp only [id_eq]
        rw [hp]
        field_simp [hz0.ne']
        ring
      have hdd : deriv (deriv f) (x 0) = G (x 0) * (-k - 1 / (2 * (x 0 + eps))) := by
        rw [hderiv, hEq.deriv_eq, hOrig.deriv, hGeq (x 0) (by linarith [heps, hz.1])]
      unfold apZeroCoordOp
      rw [hdd, hderiv]
      have hb := eval_apTruncatedDrift_zero_le (lam := lam) hK hα hx
      have hmul := mul_le_mul_of_nonneg_right hb (hGpos (x 0)).le
      have hGe := hGeq (x 0) (by linarith [heps, hz.1])
      have hcalc : x 0 * (1 - x 0) * (G (x 0) * (-k - 1 / (2 * (x 0 + eps)))) +
          (α * (K : ℝ) * x 0 * (1 - x 0) - lam * x 0) * G (x 0) = -Dfn eps (x 0) := by
        rw [hGe]
        dsimp only [Dfn, k]
        field_simp [hz0.ne']
        ring
      linarith
  let eps : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have heps (n : ℕ) : 0 < eps n := by dsimp [eps]; positivity
  choose f hfC hf0 hfUnit hfRpow hfGen using fun n => hbarrier (eps n) (heps n)
  have hDnn (n : ℕ) (z : ℝ) (hz : z ∈ Icc (0 : ℝ) 1) : 0 ≤ Dfn (eps n) z := by
    dsimp only [Dfn]
    have hz1 : 0 ≤ 1 - z := sub_nonneg.mpr hz.2
    have hze : 0 ≤ z + eps n := add_nonneg hz.1 (heps n).le
    have hz0 := hz.1
    positivity
  have hDdom (n : ℕ) (z : ℝ) (hz : z ∈ Icc (0 : ℝ) 1) :
      η * f n z ≤ Dfn (eps n) z / 2 := by
    have h1 : f n z ≤ z * (z + eps n) ^ (-(1 / 2 : ℝ)) := hfRpow n z hz
    have he : Real.exp (-k) ≤ Real.exp (-k * z) :=
      Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hk (sub_nonneg.mpr hz.2)])
    have hze : 0 ≤ z + eps n := add_nonneg hz.1 (heps n).le
    have hp : 0 ≤ (z + eps n) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hze _
    have hterm : lam * z ≤ z * (1 - z) / (2 * (z + eps n)) + lam * z :=
      le_add_of_nonneg_left (div_nonneg (mul_nonneg hz.1 (sub_nonneg.mpr hz.2)) (by linarith))
    have hD1 : (Real.exp (-k) * (z + eps n) ^ (-(1 / 2 : ℝ)) / 2) * (lam * z) ≤ Dfn (eps n) z := by
      dsimp only [Dfn]
      exact mul_le_mul (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right he hp) (by norm_num))
        hterm (mul_nonneg hlam.le hz.1) (by positivity)
    have h2 : η * (z * (z + eps n) ^ (-(1 / 2 : ℝ))) ≤
        (Real.exp (-k) * (z + eps n) ^ (-(1 / 2 : ℝ)) / 2) * (lam * z) / 2 := by
      have hηk : η ≤ lam / 4 * Real.exp (-k) := hηle
      have hzz : 0 ≤ z * (z + eps n) ^ (-(1 / 2 : ℝ)) := mul_nonneg hz.1 hp
      nlinarith
    linarith [mul_le_mul_of_nonneg_left h1 hη0.le]
  let Dc (n : ℕ) (z : ℝ) : ℝ := Dfn (eps n) (clampUnit z)
  have hDcc (n : ℕ) : Continuous (Dc n) := by
    unfold Dc Dfn
    have hcu : Continuous clampUnit := continuous_clampUnit
    have hpos : ∀ z : ℝ, clampUnit z + eps n ≠ 0 := fun z => by
      linarith [(clampUnit_mem z).1, heps n]
    have hrp : Continuous fun z : ℝ => (clampUnit z + eps n) ^ (-(1 / 2 : ℝ)) :=
      (hcu.add continuous_const).rpow_const fun z => Or.inl (hpos z)
    have hdiv : Continuous fun z : ℝ =>
        clampUnit z * (1 - clampUnit z) / (2 * (clampUnit z + eps n)) :=
      (hcu.mul (continuous_const.sub hcu)).div (continuous_const.mul (hcu.add continuous_const))
        fun z => by linarith [(clampUnit_mem z).1, heps n]
    exact (((Real.continuous_exp.comp (continuous_const.mul hcu)).mul hrp).div_const 2).mul
      (hdiv.add (continuous_const.mul hcu))
  have hlimit (z : ℝ) (hz : z ∈ Icc (0 : ℝ) 1) :
      Tendsto (fun n => min (Dc n z) c) atTop
        (𝓝 (c * (Ioi (0 : ℝ)).indicator (fun _ => (1 : ℝ)) z)) := by
    have hce (n : ℕ) : Dc n z = Dfn (eps n) z := by simp [Dc, clampUnit_of_mem hz]
    simp_rw [hce]
    by_cases hz0 : z = 0
    · subst z
      have hh (n : ℕ) : Dfn (eps n) 0 = 0 := by simp [Dfn]
      have hnot : (0 : ℝ) ∉ Ioi (0 : ℝ) := by simp
      simp only [hh, min_eq_left hc.le, Set.indicator_of_notMem hnot, mul_zero]
      exact tendsto_const_nhds
    · have hzpos : 0 < z := lt_of_le_of_ne hz.1 (Ne.symm hz0)
      have hpow : Tendsto (fun n => (z + eps n) ^ (-(1 / 2 : ℝ))) atTop
          (𝓝 (z ^ (-(1 / 2 : ℝ)))) := by
        apply Filter.Tendsto.rpow_const _ (Or.inl hz0)
        simpa only [eps, add_zero] using
          (tendsto_const_nhds (x := z)).add tendsto_one_div_add_atTop_nhds_zero_nat
      have hdiv : Tendsto (fun n => z * (1 - z) / (2 * (z + eps n))) atTop
          (𝓝 (z * (1 - z) / (2 * z))) := by
        apply tendsto_const_nhds.div _ (by positivity : 2 * z ≠ 0)
        simpa only [eps, add_zero] using
          ((tendsto_const_nhds (x := z)).add
            tendsto_one_div_add_atTop_nhds_zero_nat).const_mul 2
      let L : ℝ := (Real.exp (-k * z) * z ^ (-(1 / 2 : ℝ)) / 2) *
        (z * (1 - z) / (2 * z) + lam * z)
      have hLlim : Tendsto (fun n => Dfn (eps n) z) atTop (𝓝 L) := by
        dsimp only [Dfn, L]
        exact ((hpow.const_mul (Real.exp (-k * z))).div_const 2).mul (hdiv.add_const (lam * z))
      have he : Real.exp (-k) ≤ Real.exp (-k * z) :=
        Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hk (sub_nonneg.mpr hz.2)])
      have hp : 1 ≤ z ^ (-(1 / 2 : ℝ)) := by
        simpa only [Real.one_rpow] using
          Real.rpow_le_rpow_of_nonpos hzpos hz.2 (by norm_num : -(1 / 2 : ℝ) ≤ 0)
      have hg : Real.exp (-k) / 2 ≤ Real.exp (-k * z) * z ^ (-(1 / 2 : ℝ)) / 2 :=
        div_le_div_of_nonneg_right
          (by simpa only [mul_one] using mul_le_mul he hp zero_le_one (Real.exp_pos _).le)
          (by norm_num)
      have hcoef : d ≤ z * (1 - z) / (2 * z) + lam * z := by
        have heq : z * (1 - z) / (2 * z) = (1 - z) / 2 := by field_simp
        rw [heq]
        have hd1 : d ≤ (1 / 2 : ℝ) := min_le_left _ _
        have hd2 : d ≤ lam := min_le_right _ _
        nlinarith [mul_nonneg (sub_nonneg.mpr hd1) (sub_nonneg.mpr hz.2),
          mul_nonneg (sub_nonneg.mpr hd2) hz.1]
      have hLc : c ≤ L := by
        have hh := mul_le_mul hg hcoef hd.le
          (by positivity : 0 ≤ Real.exp (-k * z) * z ^ (-(1 / 2 : ℝ)) / 2)
        have heq : Real.exp (-k) / 2 * d = c := by dsimp only [c, d, k]; ring
        rw [heq] at hh
        exact hh
      have hi : (Ioi (0 : ℝ)).indicator (fun _ => (1 : ℝ)) z = 1 := Set.indicator_of_mem hzpos _
      simpa only [hi, mul_one, min_eq_right hLc] using hLlim.min (tendsto_const_nhds (x := c))
  have hexpηc : Continuous fun u : ℝ => Real.exp (η * u) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have hExpOcc (T : ℝ≥0) :
      (∫ w, (∫ u in (0 : ℝ)..(T : ℝ),
        Real.exp (η * u) * (Ioi (0 : ℝ)).indicator (fun _ => (1 : ℝ)) (w u.toNNReal 0)) ∂P) ≤
        2 / c := by
    let Kn (n : ℕ) (w : C(ℝ≥0, Fin (K + 1) → ℝ)) : ℝ :=
      ∫ u in (0 : ℝ)..(T : ℝ), Real.exp (η * u) * min (Dc n (w u.toNNReal 0)) c
    have hKnc (n : ℕ) : Continuous (Kn n) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun (w : C(ℝ≥0, Fin (K + 1) → ℝ)) (u : ℝ) =>
          Real.exp (η * u) * min (Dc n (w u.toNNReal 0)) c)
        ((hexpηc.comp continuous_snd).mul
          (((hDcc n).comp ((continuous_apply 0).comp (continuous_eval.comp
            (continuous_fst.prodMk (continuous_real_toNNReal.comp continuous_snd))))).min
            continuous_const)) _ _
    have hKnb (n : ℕ) : ∀ᵐ w ∂P, ‖Kn n w‖ ≤ Real.exp (η * T) * c * T := by
      filter_upwards [hP.mem_ae] with w hw
      have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := (T : ℝ))
        (C := Real.exp (η * T) * c) (fun u hu => by
          have hu' := uIoc_of_le T.coe_nonneg ▸ hu
          have h0 : w u.toNNReal 0 ∈ Icc (0 : ℝ) 1 :=
            loadSimplex_subset_cube K (hw u.toNNReal) 0 (mem_univ 0)
          have hDc0 : 0 ≤ min (Dc n (w u.toNNReal 0)) c :=
            le_min (by simpa [Dc, clampUnit_of_mem h0] using hDnn n _ h0) hc.le
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le hDc0)]
          exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu'.2 hη0.le))
            (min_le_right _ _) hDc0 (Real.exp_pos _).le)
      simpa only [sub_zero, abs_of_nonneg T.coe_nonneg] using hbd
    have hKni (n : ℕ) : Integrable (Kn n) P :=
      Integrable.of_bound (hKnc n).aestronglyMeasurable (Real.exp (η * T) * c * T) (hKnb n)
    have hKnMean (n : ℕ) : (∫ w, Kn n w ∂P) ≤ 2 := by
      let A := apZeroCoordOp K α lam (f n)
      have hAc : Continuous A := by
        unfold A apZeroCoordOp
        have h1 : Continuous (deriv (f n)) := ((hfC n).deriv' (n := 1)).continuous
        have h2 : Continuous (deriv (deriv (f n))) := continuous_deriv_deriv_of_contDiff_two (hfC n)
        have h0 : Continuous fun x : Fin (K + 1) → ℝ => x 0 := continuous_apply 0
        exact ((h0.mul (continuous_const.sub h0)).mul (h2.comp h0)).add
          ((MvPolynomial.continuous_eval _).mul (h1.comp h0))
      obtain ⟨DA, hDA⟩ := (isCompact_loadSimplex K).exists_bound_of_continuousOn hAc.continuousOn
      let Hf (u : ℝ) : ℝ := ∫ w, f n (w u.toNNReal 0) ∂P
      let Gf (u : ℝ) : ℝ := ∫ w, A (w u.toNNReal) ∂P
      have hFi (u : ℝ) :
          Integrable (fun w : C(ℝ≥0, Fin (K + 1) → ℝ) => f n (w u.toNNReal 0)) P := by
        have hfc0 : Continuous fun w : C(ℝ≥0, Fin (K + 1) → ℝ) => f n (w u.toNNReal 0) :=
          (hfC n).continuous.comp ((continuous_apply 0).comp (continuous_eval_const u.toNNReal))
        refine Integrable.of_bound hfc0.aestronglyMeasurable 1 ?_
        filter_upwards [hP.mem_ae] with w hw
        have h0 := hfUnit n _ (loadSimplex_subset_cube K (hw u.toNNReal) 0 (mem_univ 0))
        rw [Real.norm_eq_abs, abs_of_nonneg h0.1]
        exact h0.2
      have hAi (u : ℝ) : Integrable (fun w : C(ℝ≥0, Fin (K + 1) → ℝ) => A (w u.toNNReal)) P := by
        refine Integrable.of_bound
          (hAc.comp (continuous_eval_const u.toNNReal)).aestronglyMeasurable |DA| ?_
        filter_upwards [hP.mem_ae] with w hw
        exact (hDA _ (hw _)).trans (le_abs_self DA)
      have hGfc : Continuous Gf := by
        refine continuous_of_dominated
          (fun u => (hAi u).aestronglyMeasurable)
          (fun u => hP.mem_ae.mono fun w hw => (hDA _ (hw _)).trans (le_abs_self DA))
          (integrable_const |DA|)
          (Eventually.of_forall fun w => hAc.comp (w.continuous.comp continuous_real_toNNReal))
      have hDyn (v : ℝ≥0) : Hf v = Hf 0 + ∫ u in (0 : ℝ)..(v : ℝ), Gf u := by
        have hm := hP.martingale_zeroCoord_contDiff (hfC n) 0 v zero_le 0 Fin.elim0
          (fun j => j.elim0) (BoundedContinuousFunction.const _ 1)
        simp only [BoundedContinuousFunction.const_apply, mul_one, NNReal.coe_zero] at hm
        have hJc : Continuous fun w : C(ℝ≥0, Fin (K + 1) → ℝ) =>
            ∫ u in (0 : ℝ)..(v : ℝ), A (w u.toNNReal) :=
          intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
            (f := fun (w : C(ℝ≥0, Fin (K + 1) → ℝ)) (u : ℝ) => A (w u.toNNReal))
            (hAc.comp (continuous_eval.comp
              (continuous_fst.prodMk (continuous_real_toNNReal.comp continuous_snd)))) _ _
        have hJi : Integrable (fun w : C(ℝ≥0, Fin (K + 1) → ℝ) =>
            ∫ u in (0 : ℝ)..(v : ℝ), A (w u.toNNReal)) P := by
          refine Integrable.of_bound hJc.aestronglyMeasurable (|DA| * (v : ℝ)) ?_
          filter_upwards [hP.mem_ae] with w hw
          simpa only [sub_zero, abs_of_nonneg v.coe_nonneg] using
            intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := (v : ℝ))
              (C := |DA|) (fun u _ => (hDA _ (hw _)).trans (le_abs_self DA))
        have hswap : (∫ w, (∫ u in (0 : ℝ)..(v : ℝ), A (w u.toNNReal)) ∂P) =
            ∫ u in (0 : ℝ)..(v : ℝ), Gf u := by
          simp_rw [intervalIntegral.integral_of_le v.coe_nonneg]
          refine integral_integral_swap ?_
          have hjoint : Continuous fun p : C(ℝ≥0, Fin (K + 1) → ℝ) × ℝ => A (p.1 p.2.toNNReal) :=
            hAc.comp (continuous_eval.comp
              (continuous_fst.prodMk (continuous_real_toNNReal.comp continuous_snd)))
          refine Integrable.of_bound hjoint.aestronglyMeasurable |DA| ?_
          have hprod : ∀ᵐ p : C(ℝ≥0, Fin (K + 1) → ℝ) × ℝ ∂P.prod (volume.restrict (Ioc 0 (v : ℝ))),
              ∀ t : ℝ≥0, p.1 t ∈ loadSimplex K :=
            Measure.quasiMeasurePreserving_fst.ae hP.mem_ae
          filter_upwards [hprod] with p hp
          exact (hDA _ (hp _)).trans (le_abs_self DA)
        have h1 : Integrable (fun w : C(ℝ≥0, Fin (K + 1) → ℝ) => f n (w v 0)) P := by
          simpa only [Real.toNNReal_coe] using hFi v
        have h0 : Integrable (fun w : C(ℝ≥0, Fin (K + 1) → ℝ) => f n (w 0 0)) P := by
          simpa only [Real.toNNReal_zero] using hFi 0
        have h10 : Integrable (fun w : C(ℝ≥0, Fin (K + 1) → ℝ) => f n (w v 0) - f n (w 0 0)) P :=
          h1.sub h0
        have hm' : (∫ w, ((f n (w v 0) - f n (w 0 0)) -
            ∫ u in (0 : ℝ)..(v : ℝ), A (w u.toNNReal)) ∂P) = 0 := hm
        rw [integral_sub h10 hJi, integral_sub h1 h0, hswap] at hm'
        have hv : Hf v = ∫ w, f n (w v 0) ∂P := by simp only [Hf, Real.toNNReal_coe]
        have h0' : Hf 0 = ∫ w, f n (w 0 0) ∂P := by simp only [Hf, Real.toNNReal_zero]
        linarith
      let Φ : ℝ → ℝ := fun u => Hf 0 + ∫ s in (0 : ℝ)..u, Gf s
      have hΦeq (u : ℝ) (hu : 0 ≤ u) : Φ u = Hf u := by
        have := hDyn u.toNNReal
        rw [Real.coe_toNNReal u hu] at this
        exact this.symm
      have hΦd (u : ℝ) : HasDerivAt Φ (Gf u) u :=
        ((hGfc.integral_hasStrictDerivAt 0 u).hasDerivAt).const_add (Hf 0)
      have hprodD (u : ℝ) :
          HasDerivAt (fun s : ℝ => Real.exp (η * s) * Φ s)
            (Real.exp (η * u) * (η * Φ u + Gf u)) u := by
        have he1 : HasDerivAt (fun s : ℝ => Real.exp (η * s)) (η * Real.exp (η * u)) u :=
          (((hasDerivAt_id u).const_mul η).exp).congr_deriv (by simp only [id_eq]; ring)
        exact (he1.mul (hΦd u)).congr_deriv (by ring)
      have hΦc : Continuous Φ :=
        continuous_const.add
          (intervalIntegral.continuous_primitive (fun a b => hGfc.intervalIntegrable a b) 0)
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := (T : ℝ))
        (fun u _ => hprodD u)
        ((hexpηc.mul ((continuous_const.mul hΦc).add hGfc)).intervalIntegrable 0 T)
      have hHT0 : 0 ≤ Hf T :=
        integral_nonneg_of_ae (hP.mem_ae.mono fun w hw =>
          (hfUnit n _ (loadSimplex_subset_cube K (hw _) 0 (mem_univ 0))).1)
      have hH01 : Hf 0 ≤ 1 := by
        simpa only [integral_const, probReal_univ, smul_eq_mul, one_mul] using
          integral_mono_ae (hFi 0) (integrable_const (1 : ℝ))
            (hP.mem_ae.mono fun w hw =>
              (hfUnit n _ (loadSimplex_subset_cube K (hw _) 0 (mem_univ 0))).2)
      have hΦT : Φ T = Hf T := hΦeq T T.coe_nonneg
      have hΦ0 : Φ 0 = Hf 0 := hΦeq 0 le_rfl
      have hIbp : (∫ u in (0 : ℝ)..(T : ℝ), Real.exp (η * u) * (-Gf u - η * Hf u)) ≤ 1 := by
        have hcongr : (∫ u in (0 : ℝ)..(T : ℝ), Real.exp (η * u) * (-Gf u - η * Hf u)) =
            -(∫ u in (0 : ℝ)..(T : ℝ), Real.exp (η * u) * (η * Φ u + Gf u)) := by
          rw [← intervalIntegral.integral_neg]
          refine intervalIntegral.integral_congr fun u hu => ?_
          have hu0 : 0 ≤ u := (uIcc_of_le T.coe_nonneg ▸ hu).1
          rw [hΦeq u hu0]
          ring
        rw [hcongr, hftc, hΦT, hΦ0, mul_zero, Real.exp_zero, one_mul]
        have : 0 ≤ Real.exp (η * T) * Hf T := mul_nonneg (Real.exp_pos _).le hHT0
        linarith
      have hKswap : (∫ w, Kn n w ∂P) =
          ∫ u in (0 : ℝ)..(T : ℝ),
            Real.exp (η * u) * (∫ w, min (Dc n (w u.toNNReal 0)) c ∂P) := by
        rw [intervalIntegral.integral_of_le T.coe_nonneg]
        simp_rw [← integral_const_mul]
        dsimp only [Kn]
        simp_rw [intervalIntegral.integral_of_le T.coe_nonneg]
        refine integral_integral_swap ?_
        have hjoint : Continuous fun p : C(ℝ≥0, Fin (K + 1) → ℝ) × ℝ =>
            Real.exp (η * p.2) * min (Dc n (p.1 p.2.toNNReal 0)) c :=
          (hexpηc.comp continuous_snd).mul
            (((hDcc n).comp ((continuous_apply 0).comp (continuous_eval.comp
              (continuous_fst.prodMk (continuous_real_toNNReal.comp continuous_snd))))).min
              continuous_const)
        refine Integrable.of_bound hjoint.aestronglyMeasurable (Real.exp (η * T) * c) ?_
        have hprod1 : ∀ᵐ p : C(ℝ≥0, Fin (K + 1) → ℝ) × ℝ ∂P.prod (volume.restrict (Ioc 0 (T : ℝ))),
            ∀ t : ℝ≥0, p.1 t ∈ loadSimplex K := Measure.quasiMeasurePreserving_fst.ae hP.mem_ae
        have hprod2 : ∀ᵐ p : C(ℝ≥0, Fin (K + 1) → ℝ) × ℝ ∂P.prod (volume.restrict (Ioc 0 (T : ℝ))),
            p.2 ∈ Ioc (0 : ℝ) (T : ℝ) :=
          Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)
        filter_upwards [hprod1, hprod2] with p hp1 hp2
        have h0 : p.1 p.2.toNNReal 0 ∈ Icc (0 : ℝ) 1 :=
          loadSimplex_subset_cube K (hp1 p.2.toNNReal) 0 (mem_univ 0)
        have hDc0 : 0 ≤ min (Dc n (p.1 p.2.toNNReal 0)) c :=
          le_min (by simpa [Dc, clampUnit_of_mem h0] using hDnn n _ h0) hc.le
        change ‖Real.exp (η * p.2) * min (Dc n (p.1 p.2.toNNReal 0)) c‖ ≤ Real.exp (η * T) * c
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le hDc0)]
        exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hp2.2 hη0.le))
          (min_le_right _ _) hDc0 (Real.exp_pos _).le
      have hpointU (u : ℝ) :
          (∫ w, min (Dc n (w u.toNNReal 0)) c ∂P) ≤ 2 * (-Gf u - η * Hf u) := by
        have hmi : Integrable (fun w : C(ℝ≥0, Fin (K + 1) → ℝ) =>
            min (Dc n (w u.toNNReal 0)) c) P := by
          refine Integrable.of_bound
            (((hDcc n).comp ((continuous_apply 0).comp (continuous_eval_const u.toNNReal))).min
              continuous_const).aestronglyMeasurable c ?_
          filter_upwards [hP.mem_ae] with w hw
          have h0 : w u.toNNReal 0 ∈ Icc (0 : ℝ) 1 :=
            loadSimplex_subset_cube K (hw u.toNNReal) 0 (mem_univ 0)
          have hDc0 : 0 ≤ min (Dc n (w u.toNNReal 0)) c :=
            le_min (by simpa [Dc, clampUnit_of_mem h0] using hDnn n _ h0) hc.le
          rw [Real.norm_eq_abs, abs_of_nonneg hDc0]
          exact min_le_right _ _
        have hAneg : Integrable (fun w : C(ℝ≥0, Fin (K + 1) → ℝ) => -A (w u.toNNReal)) P :=
          (hAi u).neg
        have hFmul : Integrable (fun w : C(ℝ≥0, Fin (K + 1) → ℝ) => η * f n (w u.toNNReal 0)) P :=
          (hFi u).const_mul η
        have hdiffI : Integrable (fun w : C(ℝ≥0, Fin (K + 1) → ℝ) =>
            -A (w u.toNNReal) - η * f n (w u.toNNReal 0)) P := hAneg.sub hFmul
        have hrhsI : Integrable (fun w : C(ℝ≥0, Fin (K + 1) → ℝ) =>
            2 * (-A (w u.toNNReal) - η * f n (w u.toNNReal 0))) P := hdiffI.const_mul 2
        have hle := integral_mono_ae hmi hrhsI (hP.mem_ae.mono fun w hw => by
          have h0 : w u.toNNReal 0 ∈ Icc (0 : ℝ) 1 :=
            loadSimplex_subset_cube K (hw u.toNNReal) 0 (mem_univ 0)
          have h1 : Dc n (w u.toNNReal 0) = Dfn (eps n) (w u.toNNReal 0) := by
            simp [Dc, clampUnit_of_mem h0]
          have h2 : A (w u.toNNReal) ≤ -Dfn (eps n) (w u.toNNReal 0) :=
            hfGen n _ (hw u.toNNReal)
          have h3 : η * f n (w u.toNNReal 0) ≤ Dfn (eps n) (w u.toNNReal 0) / 2 :=
            hDdom n _ h0
          have h4 : min (Dc n (w u.toNNReal 0)) c ≤ Dfn (eps n) (w u.toNNReal 0) := by
            rw [← h1]; exact min_le_left _ _
          linarith)
        have hrew : (∫ w, 2 * (-A (w u.toNNReal) - η * f n (w u.toNNReal 0)) ∂P) =
            2 * (-Gf u - η * Hf u) := by
          rw [integral_const_mul, integral_sub hAneg hFmul, integral_neg, integral_const_mul]
        exact hle.trans_eq hrew
      rw [hKswap]
      have hcontL : Continuous fun u : ℝ =>
          Real.exp (η * u) * (∫ w, min (Dc n (w u.toNNReal 0)) c ∂P) := by
        refine hexpηc.mul ?_
        refine continuous_of_dominated
          (fun u => (((hDcc n).comp ((continuous_apply 0).comp
            (continuous_eval_const u.toNNReal))).min continuous_const).aestronglyMeasurable)
          (fun u => hP.mem_ae.mono fun w hw => by
            have h0 : w u.toNNReal 0 ∈ Icc (0 : ℝ) 1 :=
              loadSimplex_subset_cube K (hw u.toNNReal) 0 (mem_univ 0)
            have hDc0 : 0 ≤ min (Dc n (w u.toNNReal 0)) c :=
              le_min (by simpa [Dc, clampUnit_of_mem h0] using hDnn n _ h0) hc.le
            rw [Real.norm_eq_abs, abs_of_nonneg hDc0]
            exact min_le_right _ _)
          (integrable_const c)
          (Eventually.of_forall fun w =>
            ((hDcc n).comp ((continuous_apply 0).comp
              (w.continuous.comp continuous_real_toNNReal))).min continuous_const)
      have hHfc : Continuous Hf := by
        refine continuous_of_dominated
          (fun u => (hFi u).aestronglyMeasurable)
          (fun u => hP.mem_ae.mono fun w hw => by
            have h0 := hfUnit n _ (loadSimplex_subset_cube K (hw u.toNNReal) 0 (mem_univ 0))
            rw [Real.norm_eq_abs, abs_of_nonneg h0.1]
            exact h0.2)
          (integrable_const 1)
          (Eventually.of_forall fun w => (hfC n).continuous.comp
            ((continuous_apply 0).comp (w.continuous.comp continuous_real_toNNReal)))
      have hcontR : Continuous fun u : ℝ => Real.exp (η * u) * (2 * (-Gf u - η * Hf u)) :=
        hexpηc.mul (continuous_const.mul (hGfc.neg.sub (continuous_const.mul hHfc)))
      have hmono := intervalIntegral.integral_mono_on (μ := volume) T.coe_nonneg
        (hcontL.intervalIntegrable 0 T) (hcontR.intervalIntegrable 0 T)
        (fun u _ => mul_le_mul_of_nonneg_left (hpointU u) (Real.exp_pos _).le)
      have hmul2 : (∫ u in (0 : ℝ)..(T : ℝ), Real.exp (η * u) * (2 * (-Gf u - η * Hf u))) =
          2 * ∫ u in (0 : ℝ)..(T : ℝ), Real.exp (η * u) * (-Gf u - η * Hf u) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun u _ => by ring
      rw [hmul2] at hmono
      linarith
    have hKlim : ∀ᵐ w ∂P, Tendsto (fun n => Kn n w) atTop
        (𝓝 (c * ∫ u in (0 : ℝ)..(T : ℝ),
          Real.exp (η * u) * (Ioi (0 : ℝ)).indicator (fun _ => (1 : ℝ)) (w u.toNNReal 0))) := by
      filter_upwards [hP.mem_ae] with w hw
      have hh : Tendsto (fun n => Kn n w) atTop
          (𝓝 (∫ u in (0 : ℝ)..(T : ℝ),
            Real.exp (η * u) *
              (c * (Ioi (0 : ℝ)).indicator (fun _ => (1 : ℝ)) (w u.toNNReal 0)))) := by
        refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
          (fun _ : ℝ => Real.exp (η * T) * c) ?_ ?_ intervalIntegrable_const ?_
        · exact Eventually.of_forall fun n =>
            (hexpηc.mul
              (((hDcc n).comp ((continuous_apply 0).comp
                (w.continuous.comp continuous_real_toNNReal))).min
                continuous_const)).aestronglyMeasurable
        · exact Eventually.of_forall fun n => ae_of_all _ fun u hu => by
            have hu' := uIoc_of_le T.coe_nonneg ▸ hu
            have h0 : w u.toNNReal 0 ∈ Icc (0 : ℝ) 1 :=
              loadSimplex_subset_cube K (hw u.toNNReal) 0 (mem_univ 0)
            have hDc0 : 0 ≤ min (Dc n (w u.toNNReal 0)) c :=
              le_min (by simpa [Dc, clampUnit_of_mem h0] using hDnn n _ h0) hc.le
            rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le hDc0)]
            exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu'.2 hη0.le))
              (min_le_right _ _) hDc0 (Real.exp_pos _).le
        · exact ae_of_all _ fun u _ =>
            (hlimit _ (loadSimplex_subset_cube K (hw u.toNNReal) 0 (mem_univ 0))).const_mul _
      have heq : (∫ u in (0 : ℝ)..(T : ℝ),
          Real.exp (η * u) * (c * (Ioi (0 : ℝ)).indicator (fun _ => (1 : ℝ)) (w u.toNNReal 0))) =
          c * ∫ u in (0 : ℝ)..(T : ℝ),
            Real.exp (η * u) * (Ioi (0 : ℝ)).indicator (fun _ => (1 : ℝ)) (w u.toNNReal 0) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun u _ => by ring
      rwa [heq] at hh
    have hlim := tendsto_integral_of_dominated_convergence (fun _ => Real.exp (η * T) * c * T)
      (fun n => (hKnc n).aestronglyMeasurable) (integrable_const _) hKnb hKlim
    have hh := le_of_tendsto hlim (Eventually.of_forall hKnMean)
    rw [integral_const_mul] at hh
    exact (le_div_iff₀ hc).mpr (by linarith)
  let proj0 : C(Fin (K + 1) → ℝ, ℝ) := ⟨fun x => x 0 / 2, (continuous_apply 0).div_const 2⟩
  let Half0 : C(ℝ≥0, Fin (K + 1) → ℝ) → C(ℝ≥0, ℝ) := fun w => proj0.comp w
  have hHalf0c : Continuous Half0 := proj0.continuous_postcomp
  let rho : C(ℝ≥0, Fin (K + 1) → ℝ) → ℝ≥0∞ := fun w => wfFirstBoundaryTime (Half0 w)
  have hrhom : Measurable rho := measurable_wfFirstBoundaryTime.comp hHalf0c.measurable
  have hrhoeq : rho =ᵐ[P] apTruncatedClickTime := by
    filter_upwards [hP.mem_ae] with w hw
    have hs : {t : ℝ≥0 | (Half0 w) t = 0 ∨ (Half0 w) t = 1} = {t : ℝ≥0 | w t 0 = 0} := by
      ext t
      have h0 : w t 0 ∈ Icc (0 : ℝ) 1 := loadSimplex_subset_cube K (hw t) 0 (mem_univ 0)
      change w t 0 / 2 = 0 ∨ w t 0 / 2 = 1 ↔ w t 0 = 0
      constructor
      · rintro (h | h) <;> linarith [h0.1, h0.2]
      · intro h; exact Or.inl (by rw [h]; ring)
    change sInf ((fun t : ℝ≥0 => (t : ℝ≥0∞)) ''
      {t : ℝ≥0 | (Half0 w) t = 0 ∨ (Half0 w) t = 1}) = _
    rw [hs]
    rfl
  have habs := hP.zeroCoord_lower_absorbing_ae hK hα hlam.le
  have hExpId (T : ℝ≥0) :
      (fun w => ∫ u in (0 : ℝ)..(T : ℝ),
        Real.exp (η * u) * (Ioi (0 : ℝ)).indicator (fun _ => (1 : ℝ)) (w u.toNNReal 0)) =ᵐ[P]
      (fun w => (Real.exp (η * (min (T : ℝ≥0∞) (rho w)).toReal) - 1) / η) := by
    filter_upwards [hP.mem_ae, habs] with w hw ha
    have hb (u : ℝ≥0) : rho w ≤ (u : ℝ≥0∞) ↔ w u 0 = 0 := by
      change wfFirstBoundaryTime (Half0 w) ≤ (u : ℝ≥0∞) ↔ _
      rw [wfFirstBoundaryTime_le_iff]
      constructor
      · rintro (⟨v, hv, h0⟩ | ⟨v, hv, h1⟩)
        · have hv0 : w v 0 = 0 := by change w v 0 / 2 = 0 at h0; linarith
          exact ha v u hv hv0
        · have h0 := loadSimplex_subset_cube K (hw v) 0 (mem_univ 0)
          change w v 0 / 2 = 1 at h1
          linarith [h0.2]
      · intro hu0
        exact Or.inl ⟨u, le_rfl, by change w u 0 / 2 = 0; rw [hu0]; ring⟩
    have hi (u : ℝ≥0) : 0 < w u 0 ↔ (u : ℝ≥0∞) < rho w := by
      rw [← not_le (a := rho w), hb]
      have h0 := loadSimplex_subset_cube K (hw u) 0 (mem_univ 0)
      exact ⟨ne_of_gt, fun h => lt_of_le_of_ne h0.1 (Ne.symm h)⟩
    set a : ℝ := (min (T : ℝ≥0∞) (rho w)).toReal
    have ha0 : 0 ≤ a := ENNReal.toReal_nonneg
    have haT : a ≤ (T : ℝ) := by
      have := ENNReal.toReal_mono (by simp : (T : ℝ≥0∞) ≠ ⊤) (min_le_left (T : ℝ≥0∞) (rho w))
      simpa [a] using this
    have hcongr : (∫ u in (0 : ℝ)..(T : ℝ),
        Real.exp (η * u) * (Ioi (0 : ℝ)).indicator (fun _ => (1 : ℝ)) (w u.toNNReal 0)) =
        ∫ u in (0 : ℝ)..a, Real.exp (η * u) := by
      have h1 : (∫ u in (0 : ℝ)..(T : ℝ),
          Real.exp (η * u) * (Ioi (0 : ℝ)).indicator (fun _ => (1 : ℝ)) (w u.toNNReal 0)) =
          ∫ u in (0 : ℝ)..(T : ℝ),
            ({u : ℝ | u ≤ a}.indicator (fun u : ℝ => Real.exp (η * u))) u := by
        apply intervalIntegral.integral_congr_ae
        by_cases htop : rho w = ⊤
        · filter_upwards with u hu
          have huT : u ≤ (T : ℝ) := (uIoc_of_le T.coe_nonneg ▸ hu).2
          have hae : a = (T : ℝ) := by simp [a, htop]
          have hpos : 0 < w u.toNNReal 0 := (hi u.toNNReal).2 (by simp [htop])
          simp only [Set.indicator_of_mem (show w u.toNNReal 0 ∈ Ioi (0 : ℝ) from hpos), mul_one,
            Set.indicator_of_mem (show u ∈ {u : ℝ | u ≤ a} by rw [hae]; exact huT)]
        · lift rho w to ℝ≥0 using htop with r hr
          filter_upwards [Measure.ae_ne volume (r : ℝ)] with u hur hu
          have hu0 : 0 ≤ u := le_of_lt ((uIoc_of_le T.coe_nonneg ▸ hu).1)
          have huT : u ≤ (T : ℝ) := (uIoc_of_le T.coe_nonneg ▸ hu).2
          have hae : a = min (T : ℝ) (r : ℝ) := by
            dsimp [a]
            rw [← hr, ← ENNReal.coe_min, ENNReal.coe_toReal]
            simp
          have hiu : w u.toNNReal 0 ∈ Ioi (0 : ℝ) ↔ u < (r : ℝ) := by
            change 0 < w u.toNNReal 0 ↔ _
            rw [hi, ENNReal.coe_lt_coe]
            exact_mod_cast (show u.toNNReal < r ↔ u < (r : ℝ) by
              rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hu0])
          have hcut : u ≤ a ↔ u < (r : ℝ) := by
            rw [hae, le_min_iff]
            exact ⟨fun h => lt_of_le_of_ne h.2 hur, fun h => ⟨huT, h.le⟩⟩
          by_cases hlt : u < (r : ℝ)
          · rw [Set.indicator_of_mem (hiu.2 hlt), Set.indicator_of_mem (show u ∈ {u : ℝ | u ≤ a}
              from hcut.2 hlt), mul_one]
          · rw [Set.indicator_of_notMem (mt hiu.1 hlt),
              Set.indicator_of_notMem (show u ∉ {u : ℝ | u ≤ a} from mt hcut.1 hlt), mul_zero]
      rw [h1, intervalIntegral.integral_indicator ⟨ha0, haT⟩]
    rw [hcongr]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := a)
      (f := fun u : ℝ => Real.exp (η * u) / η)
      (f' := fun u : ℝ => Real.exp (η * u))
      (fun u _ => ((((hasDerivAt_id u).const_mul η).exp).div_const η).congr_deriv (by
        simp only [id_eq]
        field_simp [hη0.ne']))
      (hexpηc.intervalIntegrable 0 a)
    rw [hftc, mul_zero, Real.exp_zero, div_sub_div_same]
  let F : ℕ → C(ℝ≥0, Fin (K + 1) → ℝ) → ℝ≥0∞ :=
    fun n w => ENNReal.ofReal (Real.exp (η * (min (n : ℝ≥0∞) (rho w)).toReal))
  have hFm (n : ℕ) : Measurable (F n) :=
    ENNReal.measurable_ofReal.comp
      (Real.continuous_exp.measurable.comp
        (measurable_const.mul (measurable_const.min hrhom).ennreal_toReal))
  have hFbound (n : ℕ) : (∫⁻ w, F n w ∂P) ≤ ENNReal.ofReal (1 + 2 * η / c) := by
    have hInt : Integrable
        (fun w => Real.exp (η * (min (n : ℝ≥0∞) (rho w)).toReal)) P := by
      refine Integrable.of_bound
        (Real.continuous_exp.measurable.comp
          (measurable_const.mul (measurable_const.min hrhom).ennreal_toReal)).aestronglyMeasurable
        (Real.exp (η * (n : ℝ))) (ae_of_all _ fun w => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
      refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hη0.le)
      have := ENNReal.toReal_mono (by simp : (n : ℝ≥0∞) ≠ ⊤) (min_le_left (n : ℝ≥0∞) (rho w))
      simpa using this
    have hmean : (∫ w, Real.exp (η * (min (n : ℝ≥0∞) (rho w)).toReal) ∂P) ≤ 1 + 2 * η / c := by
      have h1 := hExpOcc (n : ℝ≥0)
      rw [integral_congr_ae (hExpId (n : ℝ≥0))] at h1
      simp only [ENNReal.coe_natCast] at h1
      have h2 : (∫ w, (Real.exp (η * (min (n : ℝ≥0∞) (rho w)).toReal) - 1) / η ∂P) =
          ((∫ w, Real.exp (η * (min (n : ℝ≥0∞) (rho w)).toReal) ∂P) - 1) / η := by
        rw [integral_div, integral_sub hInt (integrable_const 1), integral_const, probReal_univ,
          smul_eq_mul, one_mul]
      rw [h2, div_le_iff₀ hη0] at h1
      have : 2 / c * η = 2 * η / c := by ring
      linarith
    rw [← ofReal_integral_eq_lintegral_ofReal hInt (ae_of_all _ fun _ => (Real.exp_pos _).le)]
    exact ENNReal.ofReal_le_ofReal hmean
  have hmono : Monotone F := fun i j hij w =>
    ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (ENNReal.toReal_mono (ne_top_of_le_ne_top (by simp) (min_le_left _ _))
        (min_le_min_right _ (by exact_mod_cast hij))) hη0.le))
  have hsupLe : (∫⁻ w, ⨆ n, F n w ∂P) ≤ ENNReal.ofReal (1 + 2 * η / c) := by
    rw [lintegral_iSup hFm hmono]
    exact iSup_le hFbound
  have hrhoFin : ∀ᵐ w ∂P, rho w < ⊤ := by
    have hsupFin : ∀ᵐ w ∂P, (⨆ n, F n w) < ⊤ :=
      ae_lt_top (Measurable.iSup hFm) (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hsupLe)
    filter_upwards [hsupFin] with w hw
    by_contra hnt
    have htop : rho w = ⊤ := top_le_iff.mp (not_lt.mp hnt)
    have hval (n : ℕ) : F n w = ENNReal.ofReal (Real.exp (η * (n : ℝ))) := by
      simp [F, htop]
    have hnotTop : (⨆ (k : ℕ), ENNReal.ofReal (Real.exp (η * (k : ℝ)))) ≠ ⊤ := by
      simpa only [hval] using hw.ne
    have hle : ∀ n : ℕ, ENNReal.ofReal (Real.exp (η * (n : ℝ))) ≤
        ⨆ (k : ℕ), ENNReal.ofReal (Real.exp (η * (k : ℝ))) :=
      fun n => le_iSup (fun (k : ℕ) => ENNReal.ofReal (Real.exp (η * (k : ℝ)))) n
    have htoTop : Tendsto (fun n : ℕ => Real.exp (η * (n : ℝ))) atTop atTop :=
      Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hη0)
    obtain ⟨n, hn⟩ := (htoTop.eventually_gt_atTop
      ((⨆ (k : ℕ), ENNReal.ofReal (Real.exp (η * (k : ℝ)))).toReal)).exists
    have hreal := ENNReal.toReal_mono hnotTop (hle n)
    rw [ENNReal.toReal_ofReal (Real.exp_pos _).le] at hreal
    linarith
  have hclickFin : ∀ᵐ w ∂P, apTruncatedClickTime w < ⊤ := by
    filter_upwards [hrhoFin, hrhoeq] with w hw heq
    rwa [← heq]
  have hPerm : ∀ᵐ w ∂P, ∃ T : ℝ≥0, ∀ t : ℝ≥0, T ≤ t → w t 0 = 0 := by
    filter_upwards [hrhoFin, hP.mem_ae, habs] with w hf hw ha
    have hbound : rho w ≤ ((rho w).toNNReal : ℝ≥0∞) := le_of_eq (ENNReal.coe_toNNReal hf.ne).symm
    have hhit := (wfFirstBoundaryTime_le_iff (Half0 w) (rho w).toNNReal).mp hbound
    rcases hhit with ⟨s, _, hs0⟩ | ⟨s, _, hs1⟩
    · have hz : w s 0 = 0 := by change w s 0 / 2 = 0 at hs0; linarith
      exact ⟨s, fun t hst => ha s t hst hz⟩
    · have h0 := loadSimplex_subset_cube K (hw s) 0 (mem_univ 0)
      change w s 0 / 2 = 1 at hs1
      linarith [h0.2]
  have hMomentLe :
      (∫⁻ w, ENNReal.ofReal (Real.exp (η * (apTruncatedClickTime w).toReal)) ∂P) ≤
        ENNReal.ofReal (1 + 2 * η / c) := by
    refine le_trans (lintegral_mono_ae ?_) hsupLe
    filter_upwards [hrhoFin, hrhoeq] with w hf heq
    rw [← heq]
    obtain ⟨N, hN⟩ := exists_nat_gt (rho w).toReal
    have hleN : rho w ≤ (N : ℝ≥0∞) := by
      have h1 : (rho w).toReal ≤ (N : ℝ) := hN.le
      rw [← ENNReal.ofReal_toReal hf.ne, ← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal h1
    have hFN : F N w = ENNReal.ofReal (Real.exp (η * (rho w).toReal)) := by
      simp [F, min_eq_right hleN]
    rw [← hFN]
    exact le_iSup (fun n => F n w) N
  exact ⟨hclickFin, hPerm, hMomentLe⟩

end ClickingAndExponentialMoment

end Rhone.Diffusion
