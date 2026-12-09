/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.MarkovChain.Cannings.AbsorptionClock
public import Rhone.MarkovChain.HouseOfCards.EffectiveSpectrum
public import Rhone.MarkovChain.PerronFrobenius.PositiveMatrixConditionalAttraction

/-! # Quasi-stationarity of the neutral Cannings count chain -/

@[expose] public section

namespace Rhone.MarkovChain.CanningsModel

open Finset Matrix Filter EffectiveSpectrum
open scoped Topology

variable {N : ℕ} {Ω : Type*} [Fintype Ω]

theorem killedK_pow_eq_countChain_stepN (M : CanningsModel N Ω) (t : ℕ)
    (i j : Interior N) :
    (killedK M.countKernel ^ t) i j = M.countChain.stepN t i.1 j.1 := by
  classical
  induction t generalizing i with
  | zero => simp only [pow_zero, FinChain.stepN_zero, Matrix.one_apply, Subtype.ext_iff]
  | succ t ih =>
    rw [pow_succ', FinChain.stepN_succ, Matrix.mul_apply, Matrix.mul_apply]
    calc
      _ = ∑ z : Interior N, M.countChain.P i.1 z.1 * M.countChain.stepN t z.1 j.1 := by
        simp only [ih, killedK, M.countChain_P]
      _ = _ := sum_interior_fin N (fun z => M.countChain.P i.1 z * M.countChain.stepN t z j.1) fun z hz => by
        have hmem : z ∈ fixationBoundary N := by
          by_contra h
          exact hz (pos_and_lt_of_notMem_fixationBoundary h)
        have hj : j.1 ∉ fixationBoundary N := by
          rcases j.2 with ⟨hj0, hjN⟩
          simp only [mem_fixationBoundary, not_or]
          exact ⟨fun e => by simp [e] at hj0, fun e => by simp [e] at hjN⟩
        rw [(canningsChain_absorbing M).isClosedSet.stepN_eq_zero t hmem hj, mul_zero]

theorem killedK_pow_row_eq_survival (M : CanningsModel N Ω) (t : ℕ) (i : Interior N) :
    ∑ j, (killedK M.countKernel ^ t) i j = M.countChain.survival (fixationBoundary N) t i.1 := by
  classical
  simp only [killedK_pow_eq_countChain_stepN, FinChain.survival]
  symm
  refine sum_subtype (fixationBoundary N)ᶜ (fun j => ?_) (fun j => M.countChain.stepN t i.1 j)
  constructor
  · intro hj
    exact pos_and_lt_of_notMem_fixationBoundary (mem_compl.mp hj)
  · rintro ⟨hj0, hjN⟩
    apply mem_compl.mpr
    simp only [mem_fixationBoundary, not_or]
    exact ⟨fun e => by simp [e] at hj0, fun e => by simp [e] at hjN⟩

theorem killedK_row_le_one (M : CanningsModel N Ω) (i : Interior N) :
    ∑ j, killedK M.countKernel i j ≤ 1 := by
  simpa only [pow_one] using
    (M.killedK_pow_row_eq_survival 1 i).trans_le (M.countChain.survival_le_one _ _ _)

theorem killedK_mulVec_Hfun (M : CanningsModel N Ω) (hN : 2 ≤ N) (k : Fin N) :
    killedK M.countKernel *ᵥ (fun j => Hfun N j.1.val) =
      (1 - M.offspringVariance k / ((N : ℝ) - 1)) • (fun j => Hfun N j.1.val) := by
  funext i
  simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, killedK]
  rw [sum_interior_fin N (fun j => M.countKernel i.1 j * Hfun N j.val) (fun j hj => by
    rw [Hfun_boundary (Nat.lt_succ_iff.mp j.2) hj, mul_zero])]
  exact (effective_size_eigenvalue_cannings_neutral M k hN).1 _

theorem existsUnique_countChain_quasiStationary (M : CanningsModel N Ω) (hN : 2 ≤ N)
    (k : Fin N) (hM : M.NonDegenerate) (hK : ∀ i j, 0 < killedK M.countKernel i j) :
    ∃! p : Interior N → ℝ,
      IsPositiveMatrixEigenlaw (killedK M.countKernel)
        (1 - M.offspringVariance k / ((N : ℝ) - 1)) p := by
  let x₀ : Interior N := ⟨⟨1, by omega⟩, by change 0 < 1 ∧ 1 < N; omega⟩
  let : Nonempty (Interior N) := ⟨x₀⟩
  obtain ⟨r, p, hp⟩ := exists_isPositiveMatrixEigenlaw _ hK 1 M.killedK_row_le_one
  have hc := (M.countChain_clock_pos_le_one hN hM k).1
  obtain ⟨v, hv, heig⟩ :=
    ((effective_size_eigenvalue_cannings_neutral M k hN).2.1 hc).1.1
  have hleft : p ᵥ* killedK M.countKernel = r • p := funext hp.2.2.2
  have hdot : 0 < p ⬝ᵥ v := by
    apply sum_pos
    · intro i _
      exact mul_pos (hp.2.1 i) (hv i)
    · exact univ_nonempty
  have hr : r = 1 - M.offspringVariance k / ((N : ℝ) - 1) := by
    have h := Matrix.dotProduct_mulVec p (killedK M.countKernel) v
    rw [heig, hleft, dotProduct_smul, smul_dotProduct] at h
    exact (mul_right_cancel₀ hdot.ne' h).symm
  subst r
  exact ⟨p, hp, fun q hq => (isPositiveMatrixEigenlaw_unique hK hq hp).2⟩

noncomputable def countChainConditionalInterior (M : CanningsModel N Ω) (t : ℕ)
    (μ : Interior N → ℝ) (j : Interior N) : ℝ :=
  (∑ i, μ i * M.countChain.stepN t i.1 j.1) /
    (∑ y : Interior N, ∑ i, μ i * M.countChain.stepN t i.1 y.1)

theorem countChainConditionalInterior_eq (M : CanningsModel N Ω) (t : ℕ) (μ : Interior N → ℝ) :
    M.countChainConditionalInterior t μ =
      normalizedPositiveMatrixStep (killedK M.countKernel ^ t) μ := by
  funext j
  unfold countChainConditionalInterior normalizedPositiveMatrixStep
  simp_rw [M.killedK_pow_eq_countChain_stepN]

theorem tendsto_countChainConditionalInterior (M : CanningsModel N Ω) (hN : 2 ≤ N)
    (k : Fin N) (hM : M.NonDegenerate) (hK : ∀ i j, 0 < killedK M.countKernel i j)
    {p : Interior N → ℝ}
    (hp : IsPositiveMatrixEigenlaw (killedK M.countKernel)
      (1 - M.offspringVariance k / ((N : ℝ) - 1)) p)
    (μ : Interior N → ℝ) (hμ₀ : ∀ i, 0 ≤ μ i) (hμ : ∑ i, μ i = 1) :
    Tendsto (fun t => M.countChainConditionalInterior t μ) atTop (𝓝 p) := by
  classical
  let x₀ : Interior N := ⟨⟨1, by omega⟩, by change 0 < 1 ∧ 1 < N; omega⟩
  let : Nonempty (Interior N) := ⟨x₀⟩
  let f (xy : Interior N × Interior N) := killedK M.countKernel xy.1 xy.2
  obtain ⟨z, _, hz⟩ := exists_min_image univ f ⟨(x₀, x₀), mem_univ _⟩
  let d := min (1 / 2 : ℝ) (f z)
  have hd : 0 < d := lt_min (by norm_num) (hK _ _)
  have hd₁ : d < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hfloor (i j : Interior N) : d ≤ killedK M.countKernel i j :=
    (min_le_right _ _).trans (hz (i, j) (mem_univ _))
  have hr : 1 - M.offspringVariance k / ((N : ℝ) - 1) ≤ 1 :=
    sub_le_self _ (M.countChain_clock_pos_le_one hN hM k).1.le
  simpa only [countChainConditionalInterior_eq] using
    tendsto_normalizedPositiveMatrixPower _ hp hr hd hd₁ hfloor μ hμ₀ hμ

theorem tendsto_countChain_survival_div_clock (M : CanningsModel N Ω) (hN : 2 ≤ N)
    (k : Fin N) (hM : M.NonDegenerate) (hK : ∀ i j, 0 < killedK M.countKernel i j)
    {p : Interior N → ℝ}
    (hp : IsPositiveMatrixEigenlaw (killedK M.countKernel)
      (1 - M.offspringVariance k / ((N : ℝ) - 1)) p)
    (μ : Interior N → ℝ) (hμ₀ : ∀ i, 0 ≤ μ i) (hμ : ∑ i, μ i = 1) :
    Tendsto (fun t : ℕ =>
      (∑ i, μ i * M.countChain.survival (fixationBoundary N) t i.1) /
        (1 - M.offspringVariance k / ((N : ℝ) - 1)) ^ t)
      atTop (𝓝 ((∑ i, μ i * Hfun N i.1.val) / (∑ j, p j * Hfun N j.1.val))) := by
  classical
  let K := killedK M.countKernel
  let r := 1 - M.offspringVariance k / ((N : ℝ) - 1)
  let v : Interior N → ℝ := fun j => Hfun N j.1.val
  have hx : Nonempty (Interior N) :=
    ⟨⟨⟨1, by omega⟩, by change 0 < 1 ∧ 1 < N; omega⟩⟩
  have hv (i : Interior N) : 0 < v i := Hfun_pos i.2
  have hpv : 0 < ∑ j, p j * v j :=
    sum_pos (fun j _ => mul_pos (hp.2.1 j) (hv j)) univ_nonempty
  have hμv : 0 < ∑ j, μ j * v j := by
    have hμ' : 0 < ∑ j, μ j := hμ.symm ▸ zero_lt_one
    obtain ⟨j, hj, hμj⟩ := (sum_pos_iff_of_nonneg fun j _ => hμ₀ j).1 hμ'
    exact sum_pos' (fun i _ => mul_nonneg (hμ₀ i) (hv i).le) ⟨j, hj, mul_pos hμj (hv j)⟩
  have hpow (t : ℕ) : K ^ t *ᵥ v = r ^ t • v := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [pow_succ' K, ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, M.killedK_mulVec_Hfun hN k]
      rw [smul_smul, pow_succ]
  have hmoment (t : ℕ) : (∑ j, (∑ i, μ i * (K ^ t) i j) * v j) =
      r ^ t * ∑ i, μ i * v i := by
    change (μ ᵥ* K ^ t) ⬝ᵥ v = _
    rw [← Matrix.dotProduct_mulVec, hpow, dotProduct_smul]
    rfl
  let C (t : ℕ) := ∑ j, normalizedPositiveMatrixStep (K ^ t) μ j * v j
  have hlim : Tendsto C atTop (𝓝 (∑ j, p j * v j)) := by
    have h := tendsto_pi_nhds.1
      (M.tendsto_countChainConditionalInterior hN k hM hK hp μ hμ₀ hμ)
    simp only [M.countChainConditionalInterior_eq] at h
    exact tendsto_finsetSum _ fun j _ => (h j).mul_const (v j)
  refine (tendsto_const_nhds.div hlim hpv.ne').congr fun t => ?_
  let w (j : Interior N) := ∑ i, μ i * (K ^ t) i j
  let D := ∑ j, w j
  have hw₀ (j : Interior N) : 0 ≤ w j := by
    apply sum_nonneg
    intro i _
    rw [show (K ^ t) i j = M.countChain.stepN t i.1 j.1 from M.killedK_pow_eq_countChain_stepN t i j]
    exact mul_nonneg (hμ₀ i) (M.countChain.stepN_nonneg _ _ _)
  have hD : 0 < D := by
    apply lt_of_le_of_ne (sum_nonneg fun j _ => hw₀ j)
    intro he
    have hwzero := (sum_eq_zero_iff_of_nonneg (fun j _ => hw₀ j)).1 he.symm
    have hm : (∑ j, w j * v j) = 0 := sum_eq_zero fun j hj => by rw [hwzero j hj, zero_mul]
    exact (mul_pos (pow_pos hp.1 t) hμv).ne' ((hmoment t).symm.trans hm)
  have hC : C t = (r ^ t * ∑ j, μ j * v j) / D := by
    change (∑ j, (w j / D) * v j) = _
    simp only [div_mul_eq_mul_div]
    rw [← sum_div]
    exact congrArg (· / D) (hmoment t)
  have hsurv : (∑ i, μ i * M.countChain.survival (fixationBoundary N) t i.1) = D := by
    simp_rw [← M.killedK_pow_row_eq_survival t, mul_sum]
    exact sum_comm
  change (∑ j, μ j * v j) / C t =
    (∑ i, μ i * M.countChain.survival (fixationBoundary N) t i.1) / r ^ t
  rw [hC, hsurv]
  have hr : r ≠ 0 := hp.1.ne'
  field_simp [hD.ne', hr, hμv.ne']

end Rhone.MarkovChain.CanningsModel
