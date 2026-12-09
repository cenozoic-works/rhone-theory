/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.ScalingLimits.HalfLineJ1AldousTightness
public import Rhone.Coalescent.FlemingViot.SelectedXiFVMartingaleUniqueness
public import Rhone.Coalescent.Duality.CanningsMutationFactorialDuality
public import Rhone.Coalescent.ScalingLimits.WrightFisherGenealogyLimit
public import Rhone.Coalescent.Xi.CanningsRealization
public import Rhone.Coalescent.Xi.MoranBridge
public import Rhone.Analysis.HausdorffMoment
public import Rhone.MarkovChain.ChainDynkin
public import Rhone.MarkovChain.PathConvergence.HalfLineJ1WeakCompactness

/-!
# Potential-parent selected Ξ-Fleming–Viot scaling limits

Source: gonzalez_casanova_spano2018, Proposition 3.4, Eqs. 23–24, pp. 17–18.
-/

@[expose] public section

namespace Rhone.Coalescent

open MeasureTheory Finset Filter Topology Polynomial
open Rhone.MarkovChain Rhone.Combinatorics Rhone.Analysis.HausdorffMoment
open Rhone.Coalescent.ExchangeablePartition
open Rhone.Coalescent.MohleSagitov.XiExpansion (kingmanMass kingmanMass_collision)
open Rhone.Probability (clampUnit clampUnit_mem clampUnit_of_mem continuous_clampUnit)
open scoped NNReal ENNReal BoundedContinuousFunction

section DiscretePotentialParent

/-- Retention probability `r_q(x) = ∑_{m ≥ 0} q(m) x^m` for potential-parent law `q`.

Source: gonzalez_casanova_spano2018, Proposition 3.4, pp. 17–18. -/
noncomputable def potentialParentRetentionProb (q : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑' m : ℕ, q m * x ^ m

theorem summable_potentialParentRetentionProb {q : ℕ → ℝ} (hq0 : ∀ m, 0 ≤ q m)
    (hq1 : HasSum q 1) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    Summable fun m : ℕ => q m * x ^ m :=
  Summable.of_nonneg_of_le (fun m => mul_nonneg (hq0 m) (pow_nonneg hx.1 m))
    (fun m => (mul_le_mul_of_nonneg_left (pow_le_one₀ hx.1 hx.2) (hq0 m)).trans_eq (mul_one _))
    hq1.summable

theorem potentialParentRetentionProb_mem {q : ℕ → ℝ} (hq0 : ∀ m, 0 ≤ q m)
    (hq1 : HasSum q 1) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    potentialParentRetentionProb q x ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨tsum_nonneg fun m => mul_nonneg (hq0 m) (pow_nonneg hx.1 m), ?_⟩
  rw [← hq1.tsum_eq]
  exact Summable.tsum_le_tsum
    (fun m => (mul_le_mul_of_nonneg_left (pow_le_one₀ hx.1 hx.2) (hq0 m)).trans_eq (mul_one _))
    (summable_potentialParentRetentionProb hq0 hq1 hx) hq1.summable

theorem one_sub_potentialParentRetentionProb {q : ℕ → ℝ} (hq0 : ∀ m, 0 ≤ q m)
    (hq1 : HasSum q 1) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    1 - potentialParentRetentionProb q x = ∑' m : ℕ, q m * (1 - x ^ m) := by
  have h1 := hq1.summable
  have h2 := summable_potentialParentRetentionProb hq0 hq1 hx
  conv_lhs => rw [← hq1.tsum_eq, potentialParentRetentionProb]
  rw [← Summable.tsum_sub h1 h2]
  exact tsum_congr fun m => by ring

/-- Frequency coordinate `i / N` on `Fin (N + 1)`. -/
noncomputable def countFreq (N : ℕ) (i : Fin (N + 1)) : ℝ := (i.val : ℝ) / (N : ℝ)

theorem countFreq_mem (N : ℕ) (i : Fin (N + 1)) : countFreq N i ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨by unfold countFreq; positivity, ?_⟩
  unfold countFreq
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · exact (div_le_one (by exact_mod_cast hN)).mpr (by exact_mod_cast Nat.lt_succ_iff.mp i.isLt)

private theorem sum_binomRow_fin {N : ℕ} (j : Fin (N + 1)) (r : ℝ) :
    ∑ k : Fin (N + 1), binomRow j.val r k.val = 1 := by
  rw [Fin.sum_univ_eq_sum_range (binomRow j.val r)]
  have hle : j.val + 1 ≤ N + 1 := Nat.succ_le_succ (Nat.lt_succ_iff.mp j.isLt)
  rw [← Finset.sum_range_add_sum_Ico _ hle]
  have htail : ∑ k ∈ Finset.Ico (j.val + 1) (N + 1), binomRow j.val r k = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    have hlt : j.val < k := Nat.succ_le_iff.mp (Finset.mem_Ico.mp hk).1
    simp only [binomRow, Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, zero_mul]
  rw [htail, add_zero]
  have h := (add_pow r (1 - r) j.val).symm
  rw [add_sub_cancel, one_pow] at h
  rw [← h]
  exact Finset.sum_congr rfl fun _ _ => by simp only [binomRow]; ring

private theorem sum_binomRow_mul_canningsHypergeom {N : ℕ} (j n : Fin (N + 1)) (r : ℝ) :
    ∑ k : Fin (N + 1), binomRow j.val r k.val * canningsHypergeom N k n =
      r ^ n.val * canningsHypergeom N j n := by
  unfold canningsHypergeom
  rw [Fin.sum_univ_eq_sum_range (fun k => binomRow j.val r k *
    ((k.choose n.val : ℝ) / (N.choose n.val : ℝ)))]
  have hdiv : (∑ k ∈ Finset.range (N + 1),
      binomRow j.val r k * ((k.choose n.val : ℝ) / (N.choose n.val : ℝ))) =
      (∑ k ∈ Finset.range (N + 1), binomRow j.val r k * (k.choose n.val : ℝ)) /
        (N.choose n.val : ℝ) := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hdiv]
  change _ = r ^ n.val * ((j.val.choose n.val : ℝ) / (N.choose n.val : ℝ))
  rw [← mul_div_assoc]
  congr 1
  by_cases hnj : n.val ≤ j.val
  · have hle : j.val + 1 ≤ N + 1 := Nat.succ_le_succ (Nat.lt_succ_iff.mp j.isLt)
    rw [← Finset.sum_range_add_sum_Ico _ hle]
    have htail : ∑ k ∈ Finset.Ico (j.val + 1) (N + 1),
        binomRow j.val r k * (k.choose n.val : ℝ) = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      have hlt : j.val < k := Nat.succ_le_iff.mp (Finset.mem_Ico.mp hk).1
      simp only [binomRow, Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, zero_mul]
    rw [htail, add_zero, ← Finset.sum_range_add_sum_Ico _ (Nat.le_succ_of_le hnj)]
    have hhead : ∑ k ∈ Finset.range n.val, binomRow j.val r k * (k.choose n.val : ℝ) = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      simp only [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hk), Nat.cast_zero, mul_zero]
    rw [hhead, zero_add, Finset.sum_Ico_eq_sum_range,
      show j.val + 1 - n.val = (j.val - n.val) + 1 by omega]
    have hterm (t : ℕ) (ht : t ∈ Finset.range (j.val - n.val + 1)) :
        binomRow j.val r (n.val + t) * ((n.val + t).choose n.val : ℝ) =
          r ^ n.val * (j.val.choose n.val : ℝ) *
            (((j.val - n.val).choose t : ℝ) * r ^ t * (1 - r) ^ (j.val - n.val - t)) := by
      have ht' : t ≤ j.val - n.val := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
      have hc : (j.val.choose (n.val + t) : ℝ) * ((n.val + t).choose n.val : ℝ) =
          (j.val.choose n.val : ℝ) * ((j.val - n.val).choose t : ℝ) := by
        exact_mod_cast (Nat.choose_mul (n := j.val) (k := n.val + t) (s := n.val) (by omega)).trans
          (by rw [Nat.add_sub_cancel_left])
      simp only [binomRow, show j.val - (n.val + t) = j.val - n.val - t by omega]
      rw [pow_add]
      calc (j.val.choose (n.val + t) : ℝ) * (r ^ n.val * r ^ t) * (1 - r) ^ (j.val - n.val - t) *
            ((n.val + t).choose n.val : ℝ)
          = ((j.val.choose (n.val + t) : ℝ) * ((n.val + t).choose n.val : ℝ)) *
              (r ^ n.val * r ^ t * (1 - r) ^ (j.val - n.val - t)) := by ring
        _ = _ := by rw [hc]; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have hbin : ∑ t ∈ Finset.range (j.val - n.val + 1),
        ((j.val - n.val).choose t : ℝ) * r ^ t * (1 - r) ^ (j.val - n.val - t) = 1 := by
      have h := (add_pow r (1 - r) (j.val - n.val)).symm
      rw [add_sub_cancel, one_pow] at h
      conv_rhs => rw [← h]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hbin, mul_one]
  · have hlt : j.val < n.val := lt_of_not_ge hnj
    rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, mul_zero]
    refine Finset.sum_eq_zero fun k _ => ?_
    rcases lt_or_ge j.val k with hjk | hkj
    · simp only [binomRow, Nat.choose_eq_zero_of_lt hjk, Nat.cast_zero, zero_mul]
    · simp only [Nat.choose_eq_zero_of_lt (lt_of_le_of_lt hkj hlt), Nat.cast_zero, mul_zero]

/-- Discrete potential-parent selected Cannings chain.

Source: gonzalez_casanova_spano2018, Proposition 3.4, Eqs. 23–24, pp. 17–18. -/
noncomputable def potentialParentCanningsChain {N : ℕ} {Ω : Type*} [Fintype Ω]
    (M : CanningsModel N Ω) (q : ℕ → ℝ) (hq0 : ∀ m, 0 ≤ q m) (hq1 : HasSum q 1) :
    FinChain (Fin (N + 1)) where
  P i k :=
    ∑ j : Fin (N + 1),
      M.countChain.P i j *
        binomRow j.val (potentialParentRetentionProb q (countFreq N i)) k.val
  nonneg i k := by
    have hr := potentialParentRetentionProb_mem hq0 hq1 (countFreq_mem N i)
    exact Finset.sum_nonneg fun j _ =>
      mul_nonneg (M.countChain.nonneg i j) (binomRow_nonneg hr.1 hr.2 k.val)
  row_sum i := by
    rw [Finset.sum_comm]
    have hinner (j : Fin (N + 1)) :
        ∑ k : Fin (N + 1),
          M.countChain.P i j *
            binomRow j.val (potentialParentRetentionProb q (countFreq N i)) k.val =
          M.countChain.P i j := by
      rw [← Finset.mul_sum, sum_binomRow_fin j, mul_one]
    rw [Finset.sum_congr rfl fun j _ => hinner j]
    exact M.countChain.row_sum i

/-- Exact hypergeometric one-step duality for the discrete potential-parent Cannings chain.

Source: gonzalez_casanova_spano2018, Proposition 3.4, Eqs. 23–24, pp. 17–18. -/
theorem potentialParentCanningsChain_expect_hypergeom {N : ℕ} {Ω : Type*} [Fintype Ω]
    (M : CanningsModel N Ω) {q : ℕ → ℝ} (hq0 : ∀ m, 0 ≤ q m) (hq1 : HasSum q 1)
    (i n : Fin (N + 1)) :
    (potentialParentCanningsChain M q hq0 hq1).expect (fun k => canningsHypergeom N k n) i =
      (potentialParentRetentionProb q (countFreq N i)) ^ n.val *
        ∑ m : Fin (N + 1), (canningsAncestralChain M).P n m * canningsHypergeom N i m := by
  let r := potentialParentRetentionProb q (countFreq N i)
  change ∑ k : Fin (N + 1),
      (∑ j : Fin (N + 1), M.countChain.P i j * binomRow j.val r k.val) *
        canningsHypergeom N k n = _
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  have hthin (j : Fin (N + 1)) :
      ∑ k : Fin (N + 1), M.countChain.P i j * binomRow j.val r k.val * canningsHypergeom N k n =
        r ^ n.val * (M.countChain.P i j * canningsHypergeom N j n) := by
    calc ∑ k : Fin (N + 1), M.countChain.P i j * binomRow j.val r k.val * canningsHypergeom N k n
        = M.countChain.P i j *
            ∑ k : Fin (N + 1), binomRow j.val r k.val * canningsHypergeom N k n := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ = M.countChain.P i j * (r ^ n.val * canningsHypergeom N j n) := by
          rw [sum_binomRow_mul_canningsHypergeom j n r]
      _ = r ^ n.val * (M.countChain.P i j * canningsHypergeom N j n) := by ring
  rw [Finset.sum_congr rfl fun j _ => hthin j, ← Finset.mul_sum]
  congr 1
  have hstep := congrFun (congrFun (cannings_blockCount_duality M).step i) n
  rw [Matrix.mul_apply, Matrix.mul_apply] at hstep
  rw [hstep]
  exact Finset.sum_congr rfl fun m _ => by rw [Matrix.transpose_apply]; ring

/-- Exact binomial thinning identity: `Bin(N, p)` thinned by `r` equals `Bin(N, p * r)`. -/
theorem sum_binomRow_mul_binomRow (N k : ℕ) (p r : ℝ) :
    ∑ j ∈ Finset.range (N + 1), binomRow N p j * binomRow j r k = binomRow N (p * r) k := by
  by_cases hk : k ≤ N
  · have hks : k ≤ N + 1 := by omega
    rw [← Finset.sum_range_add_sum_Ico _ hks]
    have hzero : ∑ j ∈ Finset.range k, binomRow N p j * binomRow j r k = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      simp only [binomRow, Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hj), Nat.cast_zero,
        zero_mul, mul_zero]
    rw [hzero, zero_add, Finset.sum_Ico_eq_sum_range, show N + 1 - k = (N - k) + 1 by omega]
    have hterm (t : ℕ) (ht : t ∈ Finset.range (N - k + 1)) :
        binomRow N p (k + t) * binomRow (k + t) r k =
          (N.choose k : ℝ) * (p * r) ^ k *
            (((N - k).choose t : ℝ) * (p * (1 - r)) ^ t * (1 - p) ^ (N - k - t)) := by
      have ht' : t ≤ N - k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
      have hc : (N.choose (k + t) : ℝ) * ((k + t).choose k : ℝ) =
          (N.choose k : ℝ) * ((N - k).choose t : ℝ) := by
        exact_mod_cast (Nat.choose_mul (n := N) (k := k + t) (s := k) (by omega)).trans
          (by rw [Nat.add_sub_cancel_left])
      simp only [binomRow, Nat.add_sub_cancel_left, show N - (k + t) = N - k - t by omega]
      rw [pow_add, mul_pow, mul_pow]
      calc (N.choose (k + t) : ℝ) * (p ^ k * p ^ t) * (1 - p) ^ (N - k - t) *
            (((k + t).choose k : ℝ) * r ^ k * (1 - r) ^ t)
          = ((N.choose (k + t) : ℝ) * ((k + t).choose k : ℝ)) *
              (p ^ k * r ^ k * (p ^ t * (1 - r) ^ t) * (1 - p) ^ (N - k - t)) := by ring
        _ = _ := by rw [hc]; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have hbin : ∑ t ∈ Finset.range (N - k + 1),
        ((N - k).choose t : ℝ) * (p * (1 - r)) ^ t * (1 - p) ^ (N - k - t) =
        (1 - p * r) ^ (N - k) := by
      have h := (add_pow (p * (1 - r)) (1 - p) (N - k)).symm
      rw [show p * (1 - r) + (1 - p) = 1 - p * r by ring] at h
      rw [← h]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hbin, binomRow]
  · have hlt : N < k := lt_of_not_ge hk
    rw [binomRow, Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, zero_mul, zero_mul]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hjN : j < k := lt_of_lt_of_le (Finset.mem_range.mp hj) (by omega)
    simp only [binomRow, Nat.choose_eq_zero_of_lt hjN, Nat.cast_zero, zero_mul, mul_zero]

/-- For Wright–Fisher (`wfModel N`), the potential-parent selected Cannings chain is an exact
binomial Wright–Fisher chain with effective type probability `x * r_q(x) = ∑ q(m) x^{m+1}`.

Source: gonzalez_casanova_spano2018, Proposition 3.4, pp. 17–18. -/
theorem potentialParentCanningsChain_wfModel_eq (N : ℕ) {q : ℕ → ℝ} (hq0 : ∀ m, 0 ≤ q m)
    (hq1 : HasSum q 1) (i k : Fin (N + 1)) :
    (potentialParentCanningsChain (wfModel N) q hq0 hq1).P i k =
      binomRow N (countFreq N i * potentialParentRetentionProb q (countFreq N i)) k.val := by
  change ∑ j : Fin (N + 1),
      (wfModel N).countChain.P i j *
        binomRow j.val (potentialParentRetentionProb q (countFreq N i)) k.val = _
  have hP (j : Fin (N + 1)) : (wfModel N).countChain.P i j = binomRow N (countFreq N i) j.val := by
    rw [CanningsModel.countChain_P, wfModel_countKernel, wf_apply, wfRow, countFreq]
  simp_rw [hP]
  rw [Fin.sum_univ_eq_sum_range (fun j => binomRow N (countFreq N i) j *
    binomRow j (potentialParentRetentionProb q (countFreq N i)) k.val)]
  exact sum_binomRow_mul_binomRow N k.val _ _

end DiscretePotentialParent

section PartitionToBlockBridge

set_option linter.unusedDecidableInType false in
/-- Exact Möbius-inversion helper: two functions on finsets with identical powerset sums are
equal. -/
private theorem eq_of_sum_powerset_eq {α : Type*} [DecidableEq α] {f g : Finset α → ℕ}
    (h : ∀ I : Finset α, ∑ P ∈ I.powerset, f P = ∑ P ∈ I.powerset, g P) (I : Finset α) :
    f I = g I := by
  induction hn : I.card using Nat.strong_induction_on generalizing I with
  | _ k ih =>
    have hsplit (φ : Finset α → ℕ) :
        ∑ P ∈ I.powerset, φ P = φ I + ∑ P ∈ I.powerset.erase I, φ P :=
      (Finset.add_sum_erase I.powerset φ (Finset.mem_powerset.mpr Subset.rfl)).symm
    have h1 := h I
    rw [hsplit f, hsplit g] at h1
    have hrest : ∑ P ∈ I.powerset.erase I, f P = ∑ P ∈ I.powerset.erase I, g P := by
      refine Finset.sum_congr rfl fun P hP => ?_
      have hsub : P ⊆ I := Finset.mem_powerset.mp (Finset.mem_of_mem_erase hP)
      have hne : P ≠ I := Finset.ne_of_mem_erase hP
      have hlt : P.card < k := by
        rw [← hn]
        exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)
      exact ih P.card hlt P rfl
    omega

/-- Unordered `n`-subsets of `M.Child ω` hitting exactly parent set `P` have count
`familyHit (M.ν ω) P n`. -/
private theorem card_powersetCard_image_fst_eq_familyHit {N : ℕ} {Ω : Type*} [Fintype Ω]
    (M : CanningsModel N Ω) (ω : Ω) (n : ℕ) (P : Finset (Fin N)) :
    ((Finset.powersetCard n (Finset.univ : Finset (M.Child ω))).filter
      fun S => S.image Sigma.fst = P).card = familyHit (M.ν ω) P n := by
  classical
  refine eq_of_sum_powerset_eq (f := fun Q =>
      ((Finset.powersetCard n (Finset.univ : Finset (M.Child ω))).filter
        fun S => S.image Sigma.fst = Q).card)
    (g := fun Q => familyHit (M.ν ω) Q n) (fun I => ?_) P
  rw [sum_powerset_familyHit]
  let A : Finset (M.Child ω) := Finset.univ.filter fun c => c.1 ∈ I
  have hcardA : A.card = ∑ k ∈ I, M.ν ω k := by
    have hfib := Finset.card_eq_sum_card_fiberwise (f := fun c : M.Child ω => c.1)
      (s := A) (t := I) (fun c hc => by
        simpa only [A, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] using hc)
    rw [hfib]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hbij : (A.filter fun c => c.1 = k).card = Fintype.card (Fin (M.ν ω k)) := by
      refine Finset.card_bij
        (fun c hc => ⟨c.2.1, by
          have hck : c.1 = k := (Finset.mem_filter.mp hc).2
          rw [← hck]; exact c.2.2⟩)
        (fun _ _ => Finset.mem_univ _) ?_ ?_
      · intro c₁ hc₁ c₂ hc₂ h2
        have h1 : c₁.1 = k := (Finset.mem_filter.mp hc₁).2
        have h2' : c₂.1 = k := (Finset.mem_filter.mp hc₂).2
        cases c₁ with | mk a₁ b₁ =>
        cases c₂ with | mk a₂ b₂ =>
        dsimp only at h1 h2'
        subst h1; subst h2'
        have hv : b₁.1 = b₂.1 := congrArg Fin.val h2
        exact congrArg (Sigma.mk _) (Fin.ext hv)
      · intro b _
        refine ⟨⟨k, b⟩, ?_, Fin.ext rfl⟩
        simp [A, hk]
    rw [hbij, Fintype.card_fin]
  have hfib_S : (Finset.powersetCard n A).card =
      ∑ Q ∈ I.powerset, ((Finset.powersetCard n (Finset.univ : Finset (M.Child ω))).filter
        fun S => S.image Sigma.fst = Q).card := by
    have h1 := Finset.card_eq_sum_card_fiberwise
      (f := fun S : Finset (M.Child ω) => S.image Sigma.fst)
      (s := Finset.powersetCard n A) (t := I.powerset) (fun S hS => by
        rw [Finset.mem_coe, Finset.mem_powerset]
        intro p hp
        obtain ⟨c, hcS, rfl⟩ := Finset.mem_image.mp hp
        have hcA := (Finset.mem_powersetCard.mp hS).1 hcS
        exact (Finset.mem_filter.mp hcA).2)
    rw [h1]
    refine Finset.sum_congr rfl fun Q hQ => ?_
    congr 1
    ext S
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
    constructor
    · rintro ⟨⟨_, hcard⟩, himg⟩
      exact ⟨hcard, himg⟩
    · rintro ⟨hcard, himg⟩
      refine ⟨⟨fun c hcS => ?_, hcard⟩, himg⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ c, ?_⟩
      have : c.1 ∈ Q := himg ▸ Finset.mem_image_of_mem Sigma.fst hcS
      exact (Finset.mem_powerset.mp hQ) this
  rw [← hfib_S, Finset.card_powersetCard, hcardA]

private theorem card_parts_kerPartition_eq_card_image {α β : Type*} [Fintype α] [DecidableEq α]
    [DecidableEq β] (f : α → β) :
    (kerPartition f).parts.card = (Finset.univ.image f).card := by
  refine Finset.card_bij
    (fun B hB => f ((kerPartition f).nonempty_of_mem_parts hB).choose) ?_ ?_ ?_
  · intro B hB
    exact Finset.mem_image_of_mem f (Finset.mem_univ _)
  · intro B₁ hB₁ B₂ hB₂ hEq
    set a₁ := ((kerPartition f).nonempty_of_mem_parts hB₁).choose
    set a₂ := ((kerPartition f).nonempty_of_mem_parts hB₂).choose
    have ha₁ : a₁ ∈ B₁ := ((kerPartition f).nonempty_of_mem_parts hB₁).choose_spec
    have ha₂ : a₂ ∈ B₂ := ((kerPartition f).nonempty_of_mem_parts hB₂).choose_spec
    have hp₁ : (kerPartition f).part a₁ = B₁ := (kerPartition f).part_eq_of_mem hB₁ ha₁
    have hp₂ : (kerPartition f).part a₂ = B₂ := (kerPartition f).part_eq_of_mem hB₂ ha₂
    have hmem : a₂ ∈ (kerPartition f).part a₁ := (mem_part_kerPartition f).mpr hEq
    rw [hp₁] at hmem
    rw [← hp₂, (kerPartition f).part_eq_of_mem hB₁ hmem]
  · intro y hy
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hy
    refine ⟨(kerPartition f).part a, (kerPartition f).part_mem.2 (Finset.mem_univ a), ?_⟩
    set b := ((kerPartition f).nonempty_of_mem_parts
      ((kerPartition f).part_mem.2 (Finset.mem_univ a))).choose
    have hb : b ∈ (kerPartition f).part a := ((kerPartition f).nonempty_of_mem_parts
      ((kerPartition f).part_mem.2 (Finset.mem_univ a))).choose_spec
    exact ((mem_part_kerPartition f).mp hb).symm

/-- Exact block-count lumping identity linking `M.ancestralMatrix (Fin n) ⊥` to
`canningsAncestralChain M`.

Source: cannings1974, sec. 3; mohle1999, Thm 1. -/
theorem canningsAncestralChain_eq_sum_ancestralMatrix {N : ℕ} {Ω : Type*} [Fintype Ω]
    (M : CanningsModel N Ω) {n m : ℕ} (hn : n ≤ N) (hm : m ≤ N) :
    (canningsAncestralChain M).P ⟨n, by omega⟩ ⟨m, by omega⟩ =
      ∑ σ : Finpartition (Finset.univ : Finset (Fin n)) with σ.parts.card = m,
        M.ancestralMatrix (Fin n) ⊥ σ := by
  classical
  have hdesc : (N.descFactorial n : ℝ) = (n.factorial : ℝ) * (N.choose n : ℝ) := by
    exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose N n
  have hfac_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hbot_card : (⊥ : Finpartition (Finset.univ : Finset (Fin n))).parts.card = n := by
    simp [Finpartition.parts_bot]
  let BotPart := {B // B ∈ (⊥ : Finpartition (Finset.univ : Finset (Fin n))).parts}
  have hω (ω : Ω) :
      (∑ σ : Finpartition (Finset.univ : Finset (Fin n)) with σ.parts.card = m,
        ((Finset.univ.filter fun e : BotPart ↪ M.Child ω =>
            M.parentPartition ω ⊥ e = σ).card : ℝ)) =
      (n.factorial : ℝ) * ∑ P ∈ Finset.powersetCard m (Finset.univ : Finset (Fin N)),
        (familyHit (M.ν ω) P n : ℝ) := by
    rw [← Nat.cast_sum, ← Nat.cast_sum, ← Nat.cast_mul]
    congr 1
    let eBot : Fin n ≃ BotPart :=
      { toFun := fun i => ⟨{i}, by simp [Finpartition.parts_bot]⟩
        invFun := fun B =>
          have hmem : B.1 ∈ (Finset.univ : Finset (Fin n)).map
              ⟨singleton, Finset.singleton_injective⟩ := by
            simpa only [Finpartition.parts_bot] using B.2
          (Finset.mem_map.mp hmem).choose
        left_inv := fun i => by
          have hmem : ({i} : Finset (Fin n)) ∈ (Finset.univ : Finset (Fin n)).map
              ⟨singleton, Finset.singleton_injective⟩ := by simp
          have hspec := (Finset.mem_map.mp hmem).choose_spec.2
          exact Finset.singleton_injective hspec
        right_inv := fun B => by
          apply Subtype.ext
          have hmem : B.1 ∈ (Finset.univ : Finset (Fin n)).map
              ⟨singleton, Finset.singleton_injective⟩ := by
            simpa only [Finpartition.parts_bot] using B.2
          exact (Finset.mem_map.mp hmem).choose_spec.2 }
    have hcard_par (e : BotPart ↪ M.Child ω) :
        (M.parentPartition ω ⊥ e).parts.card =
          (Finset.univ.image fun i : Fin n => (e (eBot i)).1).card := by
      unfold CanningsModel.parentPartition
      have hfn : (fun i : Fin n =>
            (e (blockOf (⊥ : Finpartition (Finset.univ : Finset (Fin n))) i)).1) =
          fun i : Fin n => (e (eBot i)).1 := by
        funext i
        congr 2
        apply Subtype.ext
        let π0 : Finpartition (Finset.univ : Finset (Fin n)) := ⊥
        let B : Finset (Fin n) := (blockOf π0 i).1
        have hmem : i ∈ B := π0.mem_part (Finset.mem_univ i)
        have hbot : B ∈ (⊥ : Finpartition (Finset.univ : Finset (Fin n))).parts :=
          (blockOf π0 i).2
        rw [Finpartition.parts_bot, Finset.mem_map] at hbot
        obtain ⟨j, _, hj⟩ := hbot
        change ({j} : Finset (Fin n)) = B at hj
        rw [← hj] at hmem
        have hij : i = j := Finset.mem_singleton.mp hmem
        change B = {i}
        rw [← hj, hij]
      rw [hfn, card_parts_kerPartition_eq_card_image]
    have hstep1 : ∑ σ with σ.parts.card = m,
        (Finset.univ.filter fun e : BotPart ↪ M.Child ω =>
          M.parentPartition ω ⊥ e = σ).card =
        (Finset.univ.filter fun e : Fin n ↪ M.Child ω =>
          (Finset.univ.image fun i : Fin n => (e i).1).card = m).card := by
      have hfib := (Finset.card_eq_sum_card_fiberwise
        (f := fun e : BotPart ↪ M.Child ω => M.parentPartition ω ⊥ e)
        (s := Finset.univ.filter fun e : BotPart ↪ M.Child ω =>
          (M.parentPartition ω ⊥ e).parts.card = m)
        (t := Finset.univ.filter fun σ : Finpartition (Finset.univ : Finset (Fin n)) =>
          σ.parts.card = m)
        (fun e he => by simpa only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
          true_and] using he)).symm
      have hsum_eq : ∑ σ with σ.parts.card = m,
          (Finset.univ.filter fun e : BotPart ↪ M.Child ω => M.parentPartition ω ⊥ e = σ).card =
          ∑ σ with σ.parts.card = m,
            ((Finset.univ.filter fun e : BotPart ↪ M.Child ω =>
                (M.parentPartition ω ⊥ e).parts.card = m).filter
              fun e => M.parentPartition ω ⊥ e = σ).card := by
        refine Finset.sum_congr rfl fun σ hσ => ?_
        congr 1
        ext e
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hσm : σ.parts.card = m := (Finset.mem_filter.mp hσ).2
        exact ⟨fun he => ⟨he ▸ hσm, he⟩, fun h => h.2⟩
      rw [hsum_eq, hfib]
      refine Finset.card_bij (fun e _ => eBot.toEmbedding.trans e) ?_ ?_ ?_
      · intro e he
        simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          Function.Embedding.trans_apply, Equiv.coe_toEmbedding] at he ⊢
        rw [← hcard_par e]
        exact he
      · intro e₁ _ e₂ _ heq
        apply Function.Embedding.ext
        intro B
        have := DFunLike.congr_fun heq (eBot.symm B)
        simpa only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
          Equiv.apply_symm_apply] using this
      · intro e he
        refine ⟨eBot.symm.toEmbedding.trans e, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
          rw [hcard_par]
          simpa only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
            Equiv.symm_apply_apply] using he
        · apply Function.Embedding.ext
          intro i
          simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.symm_apply_apply]
    rw [hstep1]
    have hstep2 : (Finset.univ.filter fun e : Fin n ↪ M.Child ω =>
          (Finset.univ.image fun i : Fin n => (e i).1).card = m).card =
        n.factorial * ((Finset.powersetCard n (Finset.univ : Finset (M.Child ω))).filter
          fun S => (S.image Sigma.fst).card = m).card := by
      have hfib := Finset.card_eq_sum_card_fiberwise
        (f := fun e : Fin n ↪ M.Child ω => Finset.univ.image fun i => e i)
        (s := Finset.univ.filter fun e : Fin n ↪ M.Child ω =>
          (Finset.univ.image fun i : Fin n => (e i).1).card = m)
        (t := (Finset.powersetCard n (Finset.univ : Finset (M.Child ω))).filter
          fun S => (S.image Sigma.fst).card = m)
        (fun e he => by
          rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard]
          refine ⟨⟨Finset.subset_univ _, ?_⟩, ?_⟩
          · rw [Finset.card_image_of_injective _ e.injective, Finset.card_univ, Fintype.card_fin]
          · rw [Finset.image_image]
            exact (Finset.mem_filter.mp he).2)
      rw [hfib]
      have hconst (S : Finset (M.Child ω))
          (hS : S ∈ (Finset.powersetCard n (Finset.univ : Finset (M.Child ω))).filter
            fun S => (S.image Sigma.fst).card = m) :
          ((Finset.univ.filter fun e : Fin n ↪ M.Child ω =>
              (Finset.univ.image fun i : Fin n => (e i).1).card = m).filter
            fun e => Finset.univ.image (fun i => e i) = S).card = n.factorial := by
        have hScard : S.card = n := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2
        have hSm : (S.image Sigma.fst).card = m := (Finset.mem_filter.mp hS).2
        have hbij : ((Finset.univ.filter fun e : Fin n ↪ M.Child ω =>
              (Finset.univ.image fun i : Fin n => (e i).1).card = m).filter
            fun e => Finset.univ.image (fun i => e i) = S).card = Fintype.card (Fin n ≃ S) := by
          refine Finset.card_bij
            (fun e he => Equiv.ofBijective (fun i => ⟨e i, by
              have himg := (Finset.mem_filter.mp he).2
              rw [← himg]; exact Finset.mem_image_of_mem (fun i => e i) (Finset.mem_univ i)⟩)
              ⟨fun i j hij => e.injective (congrArg Subtype.val hij), fun x => by
                let y : M.Child ω := x.1
                have hy : y ∈ S := x.2
                rw [← (Finset.mem_filter.mp he).2] at hy
                obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hy
                exact ⟨i, Subtype.ext hi⟩⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun e₁ _ e₂ _ heq => by
              apply Function.Embedding.ext
              intro i
              exact congrArg Subtype.val (Equiv.congr_fun heq i))
            (fun eqv _ => ?_)
          refine ⟨⟨fun i => (eqv i).1, fun i j h => eqv.injective (Subtype.ext h)⟩, ?_, ?_⟩
          · have himg : Finset.univ.image (fun i : Fin n => (eqv i).1) = S := by
              ext x
              simp only [Finset.mem_image, Finset.mem_univ, true_and]
              exact ⟨fun ⟨i, hi⟩ => hi ▸ (eqv i).2, fun hx => ⟨eqv.symm ⟨x, hx⟩, by simp⟩⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨?_, himg⟩
            change (Finset.univ.image (Sigma.fst ∘ fun i : Fin n => (eqv i).1)).card = m
            rw [← Finset.image_image, himg]
            exact hSm
          · apply Equiv.ext; intro i; apply Subtype.ext; rfl
        rw [hbij, Fintype.card_equiv (Fintype.equivFinOfCardEq (by simp [hScard])).symm]
        simp
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm]
    rw [hstep2]
    congr 1
    have hfib3 := Finset.card_eq_sum_card_fiberwise
      (f := fun S : Finset (M.Child ω) => S.image Sigma.fst)
      (s := (Finset.powersetCard n (Finset.univ : Finset (M.Child ω))).filter
        fun S => (S.image Sigma.fst).card = m)
      (t := Finset.powersetCard m (Finset.univ : Finset (Fin N)))
      (fun S hS => by
        rw [Finset.mem_coe, Finset.mem_powersetCard]
        exact ⟨Finset.subset_univ _, (Finset.mem_filter.mp hS).2⟩)
    rw [hfib3]
    refine Finset.sum_congr rfl fun P hP => ?_
    have hPm : P.card = m := (Finset.mem_powersetCard.mp hP).2
    rw [← card_powersetCard_image_fst_eq_familyHit M ω n P]
    congr 1
    ext S
    simp only [Finset.mem_filter]
    exact ⟨fun ⟨⟨hS, _⟩, heq⟩ => ⟨hS, heq⟩, fun ⟨hS, heq⟩ => ⟨⟨hS, heq ▸ hPm⟩, heq⟩⟩
  change (∑ P ∈ Finset.powersetCard m (Finset.univ : Finset (Fin N)), sampleHit M n P) /
      (N.choose n : ℝ) = _
  simp only [CanningsModel.ancestralMatrix, hbot_card, hdesc, sampleHit]
  have hL : (∑ P ∈ Finset.powersetCard m (Finset.univ : Finset (Fin N)),
      ∑ ω, M.w ω * (familyHit (M.ν ω) P n : ℝ)) / (N.choose n : ℝ) =
      ∑ ω, M.w ω * (∑ P ∈ Finset.powersetCard m (Finset.univ : Finset (Fin N)),
        (familyHit (M.ν ω) P n : ℝ)) / (N.choose n : ℝ) := by
    rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [← Finset.mul_sum]
  rw [hL, Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [← Finset.sum_div, ← Finset.mul_sum, hω ω]
  field_simp

/-- Partition-level `Ξ`-coalescent rate convergence implies block-count rate convergence for
`canningsAncestralChain`.

Source: schweinsberg2000, sec. 3; gonzalez_casanova_spano2018, Prop. 3.4. -/
theorem canningsBlockRate_tendsto_of_partition_tendsto
    {Ξ : Measure RankedMass} [IsFiniteMeasure Ξ]
    {Ω : ℕ → Type*} [∀ m, Fintype (Ω m)]
    (K : ℕ → ℕ) (M : ∀ m, CanningsModel (K m) (Ω m)) (c : ℕ → ℝ)
    (hK : Tendsto (fun m => (K m : ℝ)) atTop atTop)
    (hpart : ∀ (n : ℕ) (σ : Finpartition (Finset.univ : Finset (Fin n))),
      Tendsto (fun m =>
        ((M m).ancestralMatrix (Fin n) ⊥ σ - if σ = ⊥ then 1 else 0) / c m)
        atTop (𝓝 ((xiPartitionChain (α := Fin n) Ξ).Q ⊥ σ)))
    (n j : ℕ) (hjn : j ≤ n) :
    Tendsto (fun m =>
      ((if hn : n ≤ K m then
        (canningsAncestralChain (M m)).P ⟨n, by omega⟩ ⟨j, by omega⟩
      else 0) - (if j = n then 1 else 0)) / c m)
      atTop (𝓝 (xiBlockRateNat Ξ n j)) := by
  classical
  have hlump := xiPartitionChain_lumps_xiBlockChain (Ξ := Ξ) n
    (⊥ : Finpartition (Finset.univ : Finset (Fin n))) ⟨j, Nat.lt_succ_of_le hjn⟩
  have hbot_count : xiBlockCount (⊥ : Finpartition (Finset.univ : Finset (Fin n))) =
      ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (by simp [xiBlockCount, Finpartition.parts_bot])
  rw [hbot_count] at hlump
  change ∑ σ : Finpartition (Finset.univ : Finset (Fin n)) with xiBlockCount σ = ⟨j, _⟩,
      (xiPartitionChain (α := Fin n) Ξ).Q ⊥ σ = xiBlockRate Ξ ⟨n, _⟩ ⟨j, _⟩ at hlump
  rw [xiBlockRate_fin_eq_nat] at hlump
  have hfilt_eq : (Finset.univ.filter fun σ : Finpartition (Finset.univ : Finset (Fin n)) =>
      xiBlockCount σ = ⟨j, Nat.lt_succ_of_le hjn⟩) =
      Finset.univ.filter fun σ : Finpartition (Finset.univ : Finset (Fin n)) =>
        σ.parts.card = j := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff, xiBlockCount]
  rw [hfilt_eq] at hlump
  have hsum_lim : Tendsto (fun m =>
      ∑ σ with σ.parts.card = j,
        ((M m).ancestralMatrix (Fin n) ⊥ σ - if σ = ⊥ then 1 else 0) / c m)
      atTop (𝓝 (xiBlockRateNat Ξ n j)) := by
    rw [← hlump]
    exact tendsto_finsetSum _ fun σ _ => hpart n σ
  refine hsum_lim.congr' ?_
  filter_upwards [hK.eventually_ge_atTop (n : ℝ)] with m hm
  have hnK : n ≤ K m := by exact_mod_cast hm
  have hjK : j ≤ K m := hjn.trans hnK
  rw [← Finset.sum_div, Finset.sum_sub_distrib,
    ← canningsAncestralChain_eq_sum_ancestralMatrix (M m) hnK hjK, dite_eq_left hnK]
  congr 2
  have hbot_mem : (⊥ : Finpartition (Finset.univ : Finset (Fin n))) ∈
      Finset.univ.filter (fun σ : Finpartition (Finset.univ : Finset (Fin n)) =>
        σ.parts.card = j) ↔ j = n := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finpartition.parts_bot,
      Finset.card_map, Finset.card_univ, Fintype.card_fin, eq_comm]
  by_cases hjeq : j = n
  · rw [ite_eq_left hjeq, Finset.sum_eq_single (⊥ : Finpartition (Finset.univ : Finset (Fin n)))]
    · simp
    · intro σ _ hne; simp [hne]
    · intro hnot; exact absurd (hbot_mem.mpr hjeq) hnot
  · rw [ite_eq_right hjeq]
    refine Finset.sum_eq_zero fun σ hσ => ?_
    have hne : σ ≠ ⊥ := fun heq => hjeq (hbot_mem.mp (heq ▸ hσ))
    simp [hne]

/-- Wright–Fisher models `wfModel (K m)` satisfy partition-level Kingman convergence
(`Ξ = Measure.dirac kingmanMass`) at clock `c m = 1 / K m`.

Source: mohle_sagitov2001, Thm 2.1; gonzalez_casanova_spano2018, Prop. 3.4. -/
theorem wfModel_partition_tendsto_kingman (K : ℕ → ℕ)
    (hK : Tendsto (fun m => (K m : ℝ)) atTop atTop)
    (n : ℕ) (σ : Finpartition (Finset.univ : Finset (Fin n))) :
    Tendsto (fun m =>
      ((wfModel (K m)).ancestralMatrix (Fin n) ⊥ σ - if σ = ⊥ then 1 else 0) /
        (1 / (K m : ℝ)))
      atTop (𝓝 ((xiPartitionChain (α := Fin n) (Measure.dirac kingmanMass)).Q ⊥ σ)) := by
  have hev : ∀ᶠ m in atTop, (3 : ℝ) ≤ K m := hK.eventually_ge_atTop 3
  have hpair : ∀ᶠ m in atTop, (wfModel (K m)).pairCoalProb = 1 / (K m : ℝ) := by
    filter_upwards [hev] with m hm
    exact wfModel_pairCoalProb (K m) (by exact_mod_cast (by linarith : (2 : ℝ) ≤ K m))
  have hd : Tendsto (fun m => (wfModel (K m)).tripleCoalProb / (wfModel (K m)).pairCoalProb)
      atTop (𝓝 0) := by
    have hinv : Tendsto (fun m => 1 / (K m : ℝ)) atTop (𝓝 0) :=
      hK.inv_tendsto_atTop.congr fun m => by simp [one_div]
    refine hinv.congr' ?_
    filter_upwards [hev, hpair] with m hm hp
    rw [hp, wfModel_tripleCoalProb (K m) (by exact_mod_cast hm)]
    have hpos : (K m : ℝ) ≠ 0 := by linarith
    field_simp
  have hexp := mohle_expansion K (fun m => wfModel (K m)) (Fin n) hK hd ⊥ σ
  have hQeq : (xiPartitionChain (α := Fin n) (Measure.dirac kingmanMass)).Q ⊥ σ =
      partitionQ ⊥ σ := by
    have h := congrFun (congrFun (xiPartitionChain_smul_dirac_zero_Q (α := Fin n) 1 kingmanMass
      kingmanMass_collision) ⊥) σ
    change (xiPartitionChain (α := Fin n) ((1 : ℝ≥0) • Measure.dirac kingmanMass)).Q ⊥ σ =
      (1 : ℝ≥0) * partitionQ ⊥ σ at h
    simpa only [one_smul, NNReal.coe_one, one_mul] using h
  rw [hQeq]
  have hdiv : Tendsto (fun m =>
      ((wfModel (K m)).ancestralMatrix (Fin n) ⊥ σ -
        (1 : Matrix (Finpartition (Finset.univ : Finset (Fin n))) _ ℝ) ⊥ σ -
        (wfModel (K m)).pairCoalProb * partitionQ ⊥ σ) / (wfModel (K m)).pairCoalProb)
      atTop (𝓝 0) := by
    rw [Asymptotics.isLittleO_iff_tendsto'] at hexp
    · exact hexp
    · filter_upwards [hev, hpair] with m hm hp h0
      rw [hp] at h0
      have : (0 : ℝ) < 1 / (K m : ℝ) := by positivity
      linarith
  have hlim : Tendsto (fun m =>
      ((wfModel (K m)).ancestralMatrix (Fin n) ⊥ σ -
        (1 : Matrix (Finpartition (Finset.univ : Finset (Fin n))) _ ℝ) ⊥ σ -
        (wfModel (K m)).pairCoalProb * partitionQ ⊥ σ) / (wfModel (K m)).pairCoalProb +
      partitionQ ⊥ σ) atTop (𝓝 (0 + partitionQ ⊥ σ)) := hdiv.add tendsto_const_nhds
  rw [zero_add] at hlim
  refine hlim.congr' ?_
  filter_upwards [hev, hpair] with m hm hp
  have hcne : (wfModel (K m)).pairCoalProb ≠ 0 := by
    rw [hp]; positivity
  have h1eq : ((1 : Matrix _ _ ℝ) (⊥ : Finpartition (Finset.univ : Finset (Fin n))) σ) =
      if σ = ⊥ then 1 else 0 := by
    simp only [Matrix.one_apply, eq_comm]
  rw [h1eq, ← hp]
  field_simp
  ring

end PartitionToBlockBridge

section StirlingAndGeneratorConvergence

/-- Coefficients `c(n, r)` expressing `k^n = ∑_{r ≤ n} c(n, r) * choose k r`. -/
def choosePowCoeff : ℕ → ℕ → ℝ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | n + 1, r + 1 => ((r : ℝ) + 1) * (choosePowCoeff n r + choosePowCoeff n (r + 1))

theorem choosePowCoeff_eq_zero_of_gt {n r : ℕ} (h : n < r) : choosePowCoeff n r = 0 := by
  induction n generalizing r with
  | zero =>
    cases r with
    | zero => omega
    | succ r => rfl
  | succ n ih =>
    cases r with
    | zero => omega
    | succ r =>
      simp only [choosePowCoeff, ih (by omega : n < r), ih (by omega : n < r + 1), add_zero,
        mul_zero]

theorem choosePowCoeff_diag (n : ℕ) : choosePowCoeff n n = (n.factorial : ℝ) := by
  induction n with
  | zero => simp [choosePowCoeff]
  | succ n ih =>
    simp only [choosePowCoeff, ih, choosePowCoeff_eq_zero_of_gt (Nat.lt_succ_self n), add_zero,
      Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]

theorem pow_eq_sum_choosePowCoeff (k n : ℕ) :
    (k : ℝ) ^ n = ∑ r ∈ Finset.range (n + 1), choosePowCoeff n r * (k.choose r : ℝ) := by
  induction n with
  | zero => simp [choosePowCoeff]
  | succ n ih =>
    have hstep (r : ℕ) : (k : ℝ) * (k.choose r : ℝ) =
        ((r : ℝ) + 1) * (k.choose (r + 1) : ℝ) + (r : ℝ) * (k.choose r : ℝ) := by
      rcases lt_or_ge k r with hlt | hle
      · rw [Nat.choose_eq_zero_of_lt hlt, Nat.choose_eq_zero_of_lt (by omega)]
        simp
      · have h := congrArg (fun t : ℕ => (t : ℝ)) (Nat.choose_succ_right_eq k r)
        push_cast [Nat.cast_sub hle] at h
        linarith
    rw [pow_succ', ih, Finset.mul_sum]
    have h1 : ∑ r ∈ Finset.range (n + 1), (k : ℝ) * (choosePowCoeff n r * (k.choose r : ℝ)) =
        (∑ r ∈ Finset.range (n + 1),
          ((r : ℝ) + 1) * choosePowCoeff n r * (k.choose (r + 1) : ℝ)) +
        (∑ r ∈ Finset.range (n + 1),
          (r : ℝ) * choosePowCoeff n r * (k.choose r : ℝ)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hs := hstep r
      calc (k : ℝ) * (choosePowCoeff n r * (k.choose r : ℝ))
          = choosePowCoeff n r * ((k : ℝ) * (k.choose r : ℝ)) := by ring
        _ = choosePowCoeff n r *
              (((r : ℝ) + 1) * (k.choose (r + 1) : ℝ) + (r : ℝ) * (k.choose r : ℝ)) := by rw [hs]
        _ = _ := by ring
    rw [h1, Finset.sum_range_succ' (f := fun r => choosePowCoeff (n + 1) r * (k.choose r : ℝ))]
    simp only [choosePowCoeff, zero_mul, add_zero]
    rw [Finset.sum_range_succ' (f := fun r => (r : ℝ) * choosePowCoeff n r * (k.choose r : ℝ)),
      Nat.cast_zero, zero_mul, zero_mul, add_zero]
    have hsplit : ∑ r ∈ Finset.range (n + 1),
        ((r : ℝ) + 1) * (choosePowCoeff n r + choosePowCoeff n (r + 1)) * (k.choose (r + 1) : ℝ) =
        (∑ r ∈ Finset.range (n + 1),
          ((r : ℝ) + 1) * choosePowCoeff n r * (k.choose (r + 1) : ℝ)) +
        (∑ r ∈ Finset.range (n + 1),
          ((r : ℝ) + 1) * choosePowCoeff n (r + 1) * (k.choose (r + 1) : ℝ)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hsplit]
    congr 1
    rw [Finset.sum_range_succ (f := fun r =>
      ((r : ℝ) + 1) * choosePowCoeff n (r + 1) * (k.choose (r + 1) : ℝ))]
    simp only [choosePowCoeff_eq_zero_of_gt (Nat.lt_succ_self n), mul_zero, zero_mul, add_zero]
    exact Finset.sum_congr rfl fun r _ => by push_cast; ring

/-- Hypergeometric basis function extended by `0` for `r > N`. -/
noncomputable def hypergeomAt (N : ℕ) (k : Fin (N + 1)) (r : ℕ) : ℝ :=
  if hr : r ≤ N then canningsHypergeom N k ⟨r, by omega⟩ else 0

/-- Normalized Stirling weight converting `canningsHypergeom N k r` into `(k / N)^n`. -/
noncomputable def hypergeomToMonomialWeight (n r N : ℕ) : ℝ :=
  choosePowCoeff n r * (N.choose r : ℝ) / (N : ℝ) ^ n

theorem countFreq_pow_eq_sum_hypergeom {N : ℕ} (hN : 0 < N) (n : ℕ) (hn : n ≤ N)
    (k : Fin (N + 1)) :
    (countFreq N k) ^ n =
      ∑ r ∈ Finset.range (n + 1),
        hypergeomToMonomialWeight n r N * hypergeomAt N k r := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [countFreq, div_pow, pow_eq_sum_choosePowCoeff k.val n, Finset.sum_div]
  refine Finset.sum_congr rfl fun r hr => ?_
  have hrn : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  have hrN : r ≤ N := hrn.trans hn
  have hCr : (N.choose r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hrN).ne'
  unfold hypergeomToMonomialWeight hypergeomAt
  rw [dite_eq_left hrN]
  unfold canningsHypergeom
  dsimp only
  field_simp

theorem tendsto_hypergeomToMonomialWeight_diag (n : ℕ) (K : ℕ → ℕ)
    (hK : Tendsto (fun m => (K m : ℝ)) atTop atTop) :
    Tendsto (fun m => hypergeomToMonomialWeight n n (K m)) atTop (𝓝 1) := by
  have hprod : Tendsto (fun m => ∏ i ∈ Finset.range n, (1 - (i : ℝ) / (K m : ℝ)))
      atTop (𝓝 (∏ _i ∈ Finset.range n, (1 : ℝ))) := by
    refine tendsto_finsetProd _ fun i _ => ?_
    have h0 : Tendsto (fun m => (i : ℝ) / (K m : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hK
    simpa only [sub_zero] using tendsto_const_nhds.sub h0
  rw [Finset.prod_const_one] at hprod
  refine hprod.congr' ?_
  filter_upwards [hK.eventually_ge_atTop (max 1 (n : ℝ))] with m hm
  have hnK : n ≤ K m := by exact_mod_cast (le_max_right (1 : ℝ) n).trans hm
  have hK0 : (K m : ℝ) ≠ 0 := by linarith [(le_max_left (1 : ℝ) n).trans hm]
  unfold hypergeomToMonomialWeight
  have hfac_ch : (n.factorial : ℝ) * ((K m).choose n : ℝ) = ((K m).descFactorial n : ℝ) := by
    exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose (K m) n).symm
  rw [choosePowCoeff_diag, hfac_ch]
  have hdesc_all : ∀ d ≤ K m, ((K m).descFactorial d : ℝ) =
      ∏ i ∈ Finset.range d, ((K m : ℝ) - (i : ℝ)) := by
    intro d
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hd
      rw [Nat.descFactorial_succ, Finset.prod_range_succ, Nat.cast_mul, ih (by omega),
        Nat.cast_sub (by omega : d ≤ K m)]
      ring
  rw [hdesc_all n hnK]
  have hpow : (K m : ℝ) ^ n = ∏ _i ∈ Finset.range n, (K m : ℝ) := by simp
  rw [hpow, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  field_simp

theorem tendsto_hypergeomToMonomialWeight_of_lt {n r : ℕ} (hrn : r < n) (K : ℕ → ℕ)
    (hK : Tendsto (fun m => (K m : ℝ)) atTop atTop) :
    Tendsto (fun m => hypergeomToMonomialWeight n r (K m)) atTop (𝓝 0) := by
  refine squeeze_zero_norm' ?_
    (tendsto_const_nhds (x := |choosePowCoeff n r|).div_atTop hK)
  filter_upwards [hK.eventually_ge_atTop (1 : ℝ)] with m hm
  have hKpos : (0 : ℝ) < K m := by linarith
  rw [Real.norm_eq_abs, hypergeomToMonomialWeight, abs_div, abs_mul]
  simp only [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) ((K m).choose r)),
    abs_of_nonneg (pow_nonneg hKpos.le n)]
  have hch_le : ((K m).choose r : ℝ) ≤ (K m : ℝ) ^ r := by
    have h1 : (K m).choose r ≤ (K m).descFactorial r := by
      rw [Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.le_mul_of_pos_left _ (Nat.factorial_pos r)
    have h2 : (K m).descFactorial r ≤ (K m) ^ r := Nat.descFactorial_le_pow (K m) r
    exact_mod_cast h1.trans h2
  have hpow_le : (K m : ℝ) ^ r * (K m : ℝ) ≤ (K m : ℝ) ^ n := by
    rw [← pow_succ]
    exact pow_le_pow_right₀ hm hrn
  rw [div_le_div_iff₀ (pow_pos hKpos n) hKpos]
  calc |choosePowCoeff n r| * ((K m).choose r : ℝ) * (K m : ℝ)
      ≤ |choosePowCoeff n r| * (K m : ℝ) ^ r * (K m : ℝ) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hch_le (abs_nonneg _)) hKpos.le
    _ = |choosePowCoeff n r| * ((K m : ℝ) ^ r * (K m : ℝ)) := by ring
    _ ≤ |choosePowCoeff n r| * (K m : ℝ) ^ n :=
        mul_le_mul_of_nonneg_left hpow_le (abs_nonneg _)

/-- Discrete Scheffé lemma on `ℕ`: pointwise convergence of nonnegative summable sequences plus
convergence of total sums implies `ℓ¹` convergence. -/
theorem tendsto_tsum_abs_sub_of_nonneg {a : ℕ → ℕ → ℝ} {b : ℕ → ℝ}
    (ha : ∀ N m, 0 ≤ a N m) (hb : ∀ m, 0 ≤ b m)
    (ha_sum : ∀ N, Summable (a N)) (hb_sum : Summable b)
    (hpt : ∀ m, Tendsto (fun N => a N m) atTop (𝓝 (b m)))
    (htot : Tendsto (fun N => ∑' m, a N m) atTop (𝓝 (∑' m, b m))) :
    Tendsto (fun N => ∑' m, |a N m - b m|) atTop (𝓝 0) := by
  have hrew (N : ℕ) : (∑' m, |a N m - b m|) =
      (∑' m, a N m) - (∑' m, b m) + 2 * (∑' m, max 0 (b m - a N m)) := by
    have hpos_summ : Summable fun m => max 0 (b m - a N m) :=
      Summable.of_nonneg_of_le (fun _ => le_max_left _ _)
        (fun m => max_le (hb m) (by linarith [ha N m])) hb_sum
    have habs_eq (m : ℕ) : |a N m - b m| = a N m - b m + 2 * max 0 (b m - a N m) := by
      rcases le_total (a N m) (b m) with h | h
      · rw [abs_of_nonpos (by linarith), max_eq_right (by linarith)]; ring
      · rw [abs_of_nonneg (by linarith), max_eq_left (by linarith)]; ring
    simp_rw [habs_eq]
    rw [Summable.tsum_add ((ha_sum N).sub hb_sum) (hpos_summ.mul_left 2),
      Summable.tsum_sub (ha_sum N) hb_sum, tsum_mul_left]
  simp_rw [hrew]
  have h1 : Tendsto (fun N => (∑' m, a N m) - (∑' m, b m)) atTop (𝓝 0) := by
    simpa only [sub_self] using htot.sub (tendsto_const_nhds (x := ∑' m, b m))
  have h2 : Tendsto (fun N => ∑' m, max 0 (b m - a N m)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have htail : Tendsto (fun M => ∑ m ∈ Finset.range M, b m) atTop (𝓝 (∑' m, b m)) :=
      hb_sum.hasSum.tendsto_sum_nat
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp htail (ε / 2) (by positivity)
    have hM_tail : (∑' m, b m) - ∑ m ∈ Finset.range M, b m < ε / 2 := by
      have hdist := hM M le_rfl
      rw [Real.dist_eq, abs_sub_comm] at hdist
      exact (le_abs_self _).trans_lt hdist
    have hfin : Tendsto (fun N => ∑ m ∈ Finset.range M, max 0 (b m - a N m)) atTop (𝓝 0) := by
      have h0 : (0 : ℝ) = ∑ _m ∈ Finset.range M, (0 : ℝ) := by simp
      conv_rhs => rw [h0]
      refine tendsto_finsetSum _ fun m _ => ?_
      have hm := (tendsto_const_nhds (x := b m)).sub (hpt m)
      rw [sub_self] at hm
      simpa only [Function.comp_def, id_eq, max_self] using
        ((continuous_const (y := (0 : ℝ))).max continuous_id).continuousAt.tendsto.comp hm
    obtain ⟨N0, hN0⟩ := Metric.tendsto_atTop.mp hfin (ε / 2) (by positivity)
    refine ⟨N0, fun N hN => ?_⟩
    have hpos_summ : Summable fun m => max 0 (b m - a N m) :=
      Summable.of_nonneg_of_le (fun _ => le_max_left _ _)
        (fun m => max_le (hb m) (by linarith [ha N m])) hb_sum
    have hle_split : ∑' m, max 0 (b m - a N m) ≤
        (∑ m ∈ Finset.range M, max 0 (b m - a N m)) +
          ((∑' m, b m) - ∑ m ∈ Finset.range M, b m) := by
      rw [← hpos_summ.sum_add_tsum_compl (s := Finset.range M),
        ← hb_sum.sum_add_tsum_compl (s := Finset.range M), add_sub_cancel_left]
      refine add_le_add le_rfl ?_
      exact Summable.tsum_le_tsum (fun m => max_le (hb m.val) (by linarith [ha N m.val]))
        (hpos_summ.subtype _) (hb_sum.subtype _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun _ => le_max_left _ _)]
    have hN' := hN0 N hN
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun _ _ => le_max_left _ _)] at hN'
    linarith
  simpa only [mul_zero, add_zero] using h1.add (h2.const_mul 2)

/-- Uniform convergence of `(r_{q_m}(x)^r - 1) / c_m` on `[0, 1]` under potential-parent scaling.

Source: gonzalez_casanova_spano2018, Proposition 3.4, Eqs. 23–24, pp. 17–18. -/
theorem uniform_tendsto_retention_pow_rate
    {s : ℕ → ℝ} (hs0 : s 0 = 0) (hs_nn : ∀ k, 0 ≤ s k)
    (hs_sum : Summable fun k : ℕ => (k : ℝ) * s k)
    (c : ℕ → ℝ) (hc_pos : ∀ m, 0 < c m) (hc_zero : Tendsto c atTop (𝓝 0))
    (q : ℕ → ℕ → ℝ) (hq0 : ∀ m k, 0 ≤ q m k) (hq1 : ∀ m, HasSum (q m) 1)
    (hq_pt : ∀ k, 1 ≤ k → Tendsto (fun m => q m k / c m) atTop (𝓝 (s k)))
    (hq_tot : Tendsto (fun m => (1 - q m 0) / c m) atTop (𝓝 (∑' k, s k))) (r : ℕ) :
    ∀ ε > 0, ∀ᶠ m in atTop, ∀ x ∈ Set.Icc (0 : ℝ) 1,
      |((potentialParentRetentionProb (q m) x) ^ r - 1) / c m -
        (∑' k : ℕ, (r : ℝ) * s k * (x ^ k - 1))| ≤ ε := by
  have hs : Summable s := summable_of_summable_mul_nat hs0 hs_nn hs_sum
  let a : ℕ → ℕ → ℝ := fun m k => if k = 0 then 0 else q m k / c m
  have ha_nn (m k : ℕ) : 0 ≤ a m k := by
    dsimp only [a]; split_ifs
    · exact le_rfl
    · exact div_nonneg (hq0 m k) (hc_pos m).le
  have ha_sum (m : ℕ) : Summable (a m) :=
    Summable.of_nonneg_of_le (ha_nn m)
      (fun k => by
        dsimp only [a]; split_ifs
        · exact div_nonneg (hq0 m k) (hc_pos m).le
        · exact le_rfl)
      ((hq1 m).summable.div_const (c m))
  have ha_pt (k : ℕ) : Tendsto (fun m => a m k) atTop (𝓝 (s k)) := by
    cases k with
    | zero => simpa only [a, ↓reduceIte, hs0] using tendsto_const_nhds
    | succ k =>
      simpa only [a, Nat.succ_ne_zero, ↓reduceIte] using hq_pt (k + 1) (Nat.succ_pos k)
  have ha_tot : Tendsto (fun m => ∑' k, a m k) atTop (𝓝 (∑' k, s k)) := by
    refine hq_tot.congr fun m => ?_
    have hq_rest : ∑' k : ℕ, (if k = 0 then (0 : ℝ) else q m k) = 1 - q m 0 := by
      let f : ℕ → ℝ := fun k => if k = 0 then 0 else q m k
      have hf_sum : Summable f :=
        Summable.of_nonneg_of_le
          (fun k => by dsimp only [f]; split_ifs; exacts [le_rfl, hq0 m k])
          (fun k => by dsimp only [f]; split_ifs; exacts [hq0 m k, le_rfl])
          (hq1 m).summable
      have h1 := (hq1 m).summable.tsum_eq_zero_add
      rw [(hq1 m).tsum_eq] at h1
      have h2 := hf_sum.tsum_eq_zero_add
      simp only [f, ↓reduceIte, zero_add, Nat.succ_ne_zero] at h2
      change ∑' k, f k = 1 - q m 0
      linarith
    have hdiv : (∑' k, a m k) = (∑' k, if k = 0 then (0 : ℝ) else q m k) / c m := by
      rw [← tsum_div_const]
      exact tsum_congr fun k => by dsimp only [a]; split_ifs <;> simp
    rw [hdiv, hq_rest]
  have hl1 := tendsto_tsum_abs_sub_of_nonneg ha_nn hs_nn ha_sum hs ha_pt ha_tot
  -- First, uniform convergence of `(1 - r_{q_m}(x)) / c_m` to `∑' k, s k * (1 - x^k)`
  have hbase (m : ℕ) (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
      |(1 - potentialParentRetentionProb (q m) x) / c m - ∑' k, s k * (1 - x ^ k)| ≤
        ∑' k, |a m k - s k| := by
    rw [one_sub_potentialParentRetentionProb (hq0 m) (hq1 m) hx, ← tsum_div_const]
    have h1 : (fun k => q m k * (1 - x ^ k) / c m) = fun k => a m k * (1 - x ^ k) := by
      funext k
      cases k with
      | zero => simp [a]
      | succ k => simp only [a, Nat.succ_ne_zero, ↓reduceIte]; ring
    rw [h1]
    have hsm1 : Summable fun k => a m k * (1 - x ^ k) :=
      Summable.of_nonneg_of_le
        (fun k => mul_nonneg (ha_nn m k) (sub_nonneg.mpr (pow_le_one₀ hx.1 hx.2)))
        (fun k => (mul_le_mul_of_nonneg_left (by linarith [pow_nonneg hx.1 k]) (ha_nn m k)).trans_eq
          (mul_one _)) (ha_sum m)
    have hsm2 : Summable fun k => s k * (1 - x ^ k) :=
      Summable.of_nonneg_of_le
        (fun k => mul_nonneg (hs_nn k) (sub_nonneg.mpr (pow_le_one₀ hx.1 hx.2)))
        (fun k => (mul_le_mul_of_nonneg_left (by linarith [pow_nonneg hx.1 k]) (hs_nn k)).trans_eq
          (mul_one _)) hs
    have habs_s : Summable fun k => |a m k - s k| := ((ha_sum m).sub hs).abs
    rw [← Summable.tsum_sub hsm1 hsm2]
    have hsub_eq : (fun k => a m k * (1 - x ^ k) - s k * (1 - x ^ k)) =
        fun k => (a m k - s k) * (1 - x ^ k) := funext fun _ => by ring
    rw [hsub_eq]
    calc |∑' k, (a m k - s k) * (1 - x ^ k)|
        = ‖∑' k, (a m k - s k) * (1 - x ^ k)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∑' k, ‖(a m k - s k) * (1 - x ^ k)‖ :=
          norm_tsum_le_tsum_norm ((hsm1.sub hsm2).congr fun k => by ring).norm
      _ ≤ ∑' k, |a m k - s k| := by
          refine Summable.tsum_le_tsum (fun k => ?_)
            (((hsm1.sub hsm2).congr fun k => by ring).norm) habs_s
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sub_nonneg.mpr (pow_le_one₀ hx.1 hx.2))]
          have h1x : 1 - x ^ k ≤ 1 := by linarith [pow_nonneg hx.1 k]
          exact (mul_le_mul_of_nonneg_left h1x (abs_nonneg _)).trans_eq (mul_one _)
  intro ε hε
  set S0 : ℝ := ∑' k, s k
  have hS0 : 0 ≤ S0 := tsum_nonneg hs_nn
  have hev1 : ∀ᶠ m in atTop, ∑' k, |a m k - s k| ≤ ε / (2 * ((r : ℝ) + 1)) :=
    hl1.eventually (ge_mem_nhds (by positivity))
  have hev2 : ∀ᶠ m in atTop, ∑' k, a m k ≤ S0 + 1 :=
    ha_tot.eventually (ge_mem_nhds (by linarith))
  have hev3 : ∀ᶠ m in atTop,
      c m * ((r : ℝ) ^ 2 * (S0 + 1) ^ 2) ≤ ε / 2 := by
    have hlim : Tendsto (fun m => c m * ((r : ℝ) ^ 2 * (S0 + 1) ^ 2)) atTop (𝓝 0) := by
      simpa only [zero_mul] using hc_zero.mul_const ((r : ℝ) ^ 2 * (S0 + 1) ^ 2)
    exact hlim.eventually (ge_mem_nhds (by positivity))
  filter_upwards [hev1, hev2, hev3] with m hm1 hm2 hm3 x hx
  set p := potentialParentRetentionProb (q m) x
  have hp : p ∈ Set.Icc (0 : ℝ) 1 := potentialParentRetentionProb_mem (hq0 m) (hq1 m) hx
  have h1mp : 1 - p ≤ (S0 + 1) * c m := by
    have h1 : (1 - p) / c m ≤ ∑' k, a m k := by
      rw [one_sub_potentialParentRetentionProb (hq0 m) (hq1 m) hx, ← tsum_div_const]
      have hrew : (fun k => q m k * (1 - x ^ k) / c m) = fun k => a m k * (1 - x ^ k) := by
        funext k; cases k with
        | zero => simp [a]
        | succ k => simp only [a, Nat.succ_ne_zero, ↓reduceIte]; ring
      rw [hrew]
      have h1x (k : ℕ) : 1 - x ^ k ≤ 1 := by linarith [pow_nonneg hx.1 k]
      refine Summable.tsum_le_tsum (fun k => ?_)
        (Summable.of_nonneg_of_le
          (fun k => mul_nonneg (ha_nn m k) (sub_nonneg.mpr (pow_le_one₀ hx.1 hx.2)))
          (fun k => (mul_le_mul_of_nonneg_left (h1x k) (ha_nn m k)).trans_eq (mul_one _))
          (ha_sum m)) (ha_sum m)
      exact (mul_le_mul_of_nonneg_left (h1x k) (ha_nn m k)).trans_eq (mul_one _)
    exact (div_le_iff₀ (hc_pos m)).mp (h1.trans hm2)
  -- `p^r - 1 = -(1 - p) * ∑_{j < r} p^j`, and `|∑_{j < r} (1 - p^j)| ≤ r^2 * (1 - p)`
  have hgeom : p ^ r - 1 = -(1 - p) * ∑ j ∈ Finset.range r, p ^ j := by
    have h := geom_sum_mul p r
    linarith
  have hrem_geom : |(∑ j ∈ Finset.range r, p ^ j) - (r : ℝ)| ≤ (r : ℝ) ^ 2 * (1 - p) := by
    have hsub : (∑ j ∈ Finset.range r, p ^ j) - (r : ℝ) =
        ∑ j ∈ Finset.range r, (p ^ j - 1) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    rw [hsub]
    calc |∑ j ∈ Finset.range r, (p ^ j - 1)|
        ≤ ∑ j ∈ Finset.range r, |p ^ j - 1| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ Finset.range r, (r : ℝ) * (1 - p) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hjr : j ≤ r := (Finset.mem_range.mp hj).le
          have hg := geom_sum_mul p j
          have hpj : p ^ j ≤ 1 := pow_le_one₀ hp.1 hp.2
          rw [abs_of_nonpos (by linarith)]
          have hsum_le : ∑ i ∈ Finset.range j, p ^ i ≤ (j : ℝ) := by
            calc ∑ i ∈ Finset.range j, p ^ i
                ≤ ∑ _i ∈ Finset.range j, (1 : ℝ) :=
                  Finset.sum_le_sum fun i _ => pow_le_one₀ hp.1 hp.2
              _ = (j : ℝ) := by simp
          have hjr' : (j : ℝ) ≤ (r : ℝ) := by exact_mod_cast hjr
          have h1mp0 : 0 ≤ 1 - p := by linarith [hp.2]
          nlinarith
      _ = (r : ℝ) ^ 2 * (1 - p) := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  have htarget_eq : (∑' k : ℕ, (r : ℝ) * s k * (x ^ k - 1)) =
      -(r : ℝ) * (∑' k : ℕ, s k * (1 - x ^ k)) := by
    rw [← tsum_mul_left]
    exact tsum_congr fun k => by ring
  rw [htarget_eq, hgeom]
  have hsplit_eq : -(1 - p) * (∑ j ∈ Finset.range r, p ^ j) / c m -
      -(r : ℝ) * ∑' k, s k * (1 - x ^ k) =
      -((r : ℝ) * ((1 - p) / c m - ∑' k, s k * (1 - x ^ k))) -
        ((1 - p) / c m) * ((∑ j ∈ Finset.range r, p ^ j) - (r : ℝ)) := by ring
  rw [hsplit_eq]
  have h1_part : |(r : ℝ) * ((1 - p) / c m - ∑' k, s k * (1 - x ^ k))| ≤ ε / 2 := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg r)]
    have hle := (mul_le_mul_of_nonneg_left ((hbase m x hx).trans hm1) (Nat.cast_nonneg r))
    refine hle.trans ?_
    have hr_le : (r : ℝ) ≤ (r : ℝ) + 1 := by linarith
    have hden : (0 : ℝ) < 2 * ((r : ℝ) + 1) := by positivity
    rw [← mul_div_assoc, div_le_iff₀ hden]
    nlinarith
  have h2_part : |((1 - p) / c m) * ((∑ j ∈ Finset.range r, p ^ j) - (r : ℝ))| ≤ ε / 2 := by
    rw [abs_mul, abs_of_nonneg (div_nonneg (sub_nonneg.mpr hp.2) (hc_pos m).le)]
    have hdiv_le : (1 - p) / c m ≤ S0 + 1 := (div_le_iff₀ (hc_pos m)).mpr h1mp
    calc ((1 - p) / c m) * |(∑ j ∈ Finset.range r, p ^ j) - (r : ℝ)|
        ≤ (S0 + 1) * ((r : ℝ) ^ 2 * (1 - p)) :=
          mul_le_mul hdiv_le hrem_geom (abs_nonneg _) (by positivity)
      _ ≤ (S0 + 1) * ((r : ℝ) ^ 2 * ((S0 + 1) * c m)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left h1mp (by positivity)) (by positivity)
      _ = c m * ((r : ℝ) ^ 2 * (S0 + 1) ^ 2) := by ring
      _ ≤ ε / 2 := hm3
  have htri := abs_sub (-((r : ℝ) * ((1 - p) / c m - ∑' k, s k * (1 - x ^ k))))
    (((1 - p) / c m) * ((∑ j ∈ Finset.range r, p ^ j) - (r : ℝ)))
  rw [abs_neg] at htri
  linarith

/-- Uniform monomial generator convergence for the potential-parent selected Cannings chain.

Source: gonzalez_casanova_spano2018, Proposition 3.4, Eqs. 23–24, pp. 17–18. -/
theorem potentialParentCannings_uniform_monomialGen_tendsto
    {Ξ : Measure RankedMass} [IsFiniteMeasure Ξ]
    {s : ℕ → ℝ} (hs0 : s 0 = 0) (hs_nn : ∀ k, 0 ≤ s k)
    (hs_sum : Summable fun k : ℕ => (k : ℝ) * s k)
    {Ω : ℕ → Type*} [∀ m, Fintype (Ω m)]
    (K : ℕ → ℕ) (M : ∀ m, CanningsModel (K m) (Ω m)) (c : ℕ → ℝ)
    (hK : Tendsto (fun m => (K m : ℝ)) atTop atTop)
    (hc_pos : ∀ m, 0 < c m) (hc_zero : Tendsto c atTop (𝓝 0))
    (q : ℕ → ℕ → ℝ) (hq0 : ∀ m k, 0 ≤ q m k) (hq1 : ∀ m, HasSum (q m) 1)
    (hblock : ∀ (r j : ℕ) (_hjr : j ≤ r),
      Tendsto (fun m =>
        ((if hr : r ≤ K m then
          (canningsAncestralChain (M m)).P ⟨r, by omega⟩ ⟨j, by omega⟩
        else 0) - (if j = r then 1 else 0)) / c m)
        atTop (𝓝 (xiBlockRateNat Ξ r j)))
    (hq_pt : ∀ k, 1 ≤ k → Tendsto (fun m => q m k / c m) atTop (𝓝 (s k)))
    (hq_tot : Tendsto (fun m => (1 - q m 0) / c m) atTop (𝓝 (∑' k, s k))) (n : ℕ) :
    ∀ ε > 0, ∀ᶠ m in atTop, ∀ i : Fin (K m + 1),
      |((potentialParentCanningsChain (M m) (q m) (hq0 m) (hq1 m)).expect
          (fun k => (countFreq (K m) k) ^ n) i - (countFreq (K m) i) ^ n) / c m -
        selectedXiFVMonomialGen Ξ s n (countFreq (K m) i)| ≤ ε := by
  have hs : Summable s := summable_of_summable_mul_nat hs0 hs_nn hs_sum
  -- Step 1: Uniform generator convergence on each hypergeometric basis function `hypergeomAt`.
  have hphi (r : ℕ) : ∀ δ > 0, ∀ᶠ m in atTop, ∀ i : Fin (K m + 1),
      |((potentialParentCanningsChain (M m) (q m) (hq0 m) (hq1 m)).expect
          (fun k => hypergeomAt (K m) k r) i - hypergeomAt (K m) i r) / c m -
        selectedXiFVMonomialGen Ξ s r (countFreq (K m) i)| ≤ δ := by
    intro δ hδ
    let R0 : ℝ := ∑ j ∈ Finset.range (r + 1), |xiBlockRateNat Ξ r j|
    have hR0 : 0 ≤ R0 := Finset.sum_nonneg fun _ _ => abs_nonneg _
    let S_sel : ℝ := 2 * (r : ℝ) * (∑' k, s k)
    have hS_sel : 0 ≤ S_sel := mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg r))
      (tsum_nonneg hs_nn)
    have hcoal_ev : ∀ᶠ m in atTop, ∀ j : Fin (r + 1),
        |((if hr : r ≤ K m then
            (canningsAncestralChain (M m)).P ⟨r, by omega⟩ ⟨j.val, by omega⟩
          else 0) - (if j.val = r then 1 else 0)) / c m - xiBlockRateNat Ξ r j.val| ≤
          δ / (4 * ((r : ℝ) + 1)) := by
      rw [eventually_all]
      intro j
      have hjr : j.val ≤ r := Nat.lt_succ_iff.mp j.isLt
      exact ((hblock r j.val hjr).eventually
        (Metric.closedBall_mem_nhds (xiBlockRateNat Ξ r j.val)
          (show (0 : ℝ) < δ / (4 * ((r : ℝ) + 1)) by positivity))).mono fun m hm => by
            simpa only [Metric.mem_closedBall, Real.dist_eq] using hm
    have hsel_ev := uniform_tendsto_retention_pow_rate hs0 hs_nn hs_sum c hc_pos hc_zero
      q hq0 hq1 hq_pt hq_tot r (δ / 4) (by positivity)
    have hK_ev : ∀ᶠ m in atTop,
        (2 * (r : ℝ) + 1 ≤ (K m : ℝ)) ∧
        (r : ℝ) ^ 2 / (K m : ℝ) * (R0 + S_sel + δ / 4 + 1) ≤ δ / 4 := by
      have h1 : ∀ᶠ m in atTop, 2 * (r : ℝ) + 1 ≤ (K m : ℝ) := hK.eventually_ge_atTop _
      have hlim : Tendsto (fun m => (r : ℝ) ^ 2 / (K m : ℝ) * (R0 + S_sel + δ / 4 + 1))
          atTop (𝓝 0) := by
        simpa only [zero_mul] using
          (tendsto_const_nhds (x := (r : ℝ) ^ 2).div_atTop hK).mul_const (R0 + S_sel + δ / 4 + 1)
      exact h1.and (hlim.eventually (ge_mem_nhds (by positivity)))
    have hc_ev : ∀ᶠ m in atTop,
        c m * (R0 + δ / 4) * (S_sel + δ / 4) ≤ δ / 4 := by
      have hlim : Tendsto (fun m => c m * (R0 + δ / 4) * (S_sel + δ / 4)) atTop (𝓝 0) := by
        simpa only [zero_mul] using
          (hc_zero.mul_const (R0 + δ / 4)).mul_const (S_sel + δ / 4)
      exact hlim.eventually (ge_mem_nhds (by positivity))
    filter_upwards [hcoal_ev, hsel_ev, hK_ev, hc_ev] with m hm_coal hm_sel ⟨hmK1, hmK2⟩ hm_c i
    have hrK : r ≤ K m := by exact_mod_cast (by linarith : (r : ℝ) ≤ K m)
    have hKpos : 0 < K m := by exact_mod_cast (by linarith : (0 : ℝ) < K m)
    have h2rK : 2 * r ≤ K m := by exact_mod_cast (by linarith : (2 * r : ℝ) ≤ K m)
    set x := countFreq (K m) i
    have hx : x ∈ Set.Icc (0 : ℝ) 1 := countFreq_mem (K m) i
    let rf : Fin (K m + 1) := ⟨r, by omega⟩
    let φ : Fin (K m + 1) → ℝ := fun j => canningsHypergeom (K m) i j
    have hφ_mem (j : Fin (K m + 1)) : φ j ∈ Set.Icc (0 : ℝ) 1 := by
      unfold φ canningsHypergeom
      refine ⟨by positivity, ?_⟩
      exact (div_le_one (choose_pos_of_fin j)).mpr
        (by exact_mod_cast Nat.choose_le_choose j.val (Nat.lt_succ_iff.mp i.isLt))
    have hφ_approx (j : Fin (r + 1)) :
        |φ ⟨j.val, Nat.lt_succ_of_le (Nat.le_trans (Nat.lt_succ_iff.mp j.isLt) hrK)⟩ -
          x ^ j.val| ≤ (r : ℝ) ^ 2 / (K m : ℝ) := by
      have hjr : j.val ≤ r := Nat.lt_succ_iff.mp j.isLt
      have h := abs_choose_div_sub_pow_le (K m) i.val hKpos (Nat.lt_succ_iff.mp i.isLt)
        j.val (Nat.le_trans (Nat.mul_le_mul_left 2 hjr) h2rK)
      have hjr' : (j.val : ℝ) ^ 2 ≤ (r : ℝ) ^ 2 := by
        have : (j.val : ℝ) ≤ (r : ℝ) := by exact_mod_cast hjr
        nlinarith
      exact h.trans (div_le_div_of_nonneg_right hjr' (Nat.cast_nonneg _))
    -- Ancestral chain only lands in `j ≤ r` via `canningsAncestralChain_eq_sum_ancestralMatrix`.
    have hzero_gt (j : Fin (K m + 1)) (hgt : r < j.val) :
        (canningsAncestralChain (M m)).P rf j = 0 := by
      have hjK : j.val ≤ K m := Nat.lt_succ_iff.mp j.isLt
      have heq := canningsAncestralChain_eq_sum_ancestralMatrix (M m) hrK hjK
      have hjeq : (⟨j.val, by omega⟩ : Fin (K m + 1)) = j := Fin.eta j _
      rw [hjeq] at heq
      change (canningsAncestralChain (M m)).P rf j = _ at heq
      rw [heq]
      refine Finset.sum_eq_zero fun σ hσ => ?_
      have hcard : σ.parts.card ≤ r := by
        have hle := σ.card_parts_le_card
        simpa only [Finset.card_univ, Fintype.card_fin] using hle
      have hσj : σ.parts.card = j.val := (Finset.mem_filter.mp hσ).2
      omega
    let Aφ : ℝ := ∑ j : Fin (K m + 1), (canningsAncestralChain (M m)).P rf j * φ j
    have hA_sub : Aφ - φ rf = ∑ j : Fin (r + 1),
        ((canningsAncestralChain (M m)).P rf ⟨j.val, by omega⟩ - if j.val = r then 1 else 0) *
          φ ⟨j.val, by omega⟩ := by
      have hrow : ∑ j : Fin (K m + 1), (if j = rf then (1 : ℝ) else 0) * φ j = φ rf := by simp
      calc Aφ - φ rf
          = ∑ j : Fin (K m + 1),
              ((canningsAncestralChain (M m)).P rf j - if j = rf then 1 else 0) * φ j := by
            rw [← hrow, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun j _ => by ring
        _ = ∑ j ∈ Finset.range (K m + 1),
              if hj : j < K m + 1 then
                ((canningsAncestralChain (M m)).P rf ⟨j, hj⟩ - if j = r then 1 else 0) *
                  φ ⟨j, hj⟩
              else 0 := by
            rw [← Fin.sum_univ_eq_sum_range]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [dite_eq_left j.isLt]
            have hiff : j = rf ↔ j.val = r := by simp [Fin.ext_iff, rf]
            simp only [hiff, Fin.eta]
        _ = ∑ j ∈ Finset.range (r + 1),
              if hj : j < K m + 1 then
                ((canningsAncestralChain (M m)).P rf ⟨j, hj⟩ - if j = r then 1 else 0) *
                  φ ⟨j, hj⟩
              else 0 := by
            rw [← Finset.sum_range_add_sum_Ico _ (show r + 1 ≤ K m + 1 by omega)]
            have htail : ∑ j ∈ Finset.Ico (r + 1) (K m + 1),
                (if hj : j < K m + 1 then
                  ((canningsAncestralChain (M m)).P rf ⟨j, hj⟩ - if j = r then 1 else 0) *
                    φ ⟨j, hj⟩
                else 0) = 0 := by
              refine Finset.sum_eq_zero fun j hj => ?_
              have hgt : r < j := by have := (Finset.mem_Ico.mp hj).1; omega
              by_cases hlt : j < K m + 1
              · rw [dite_eq_left hlt, hzero_gt ⟨j, hlt⟩ hgt, ite_eq_right (by omega),
                  sub_self, zero_mul]
              · rw [dite_eq_right hlt]
            rw [htail, add_zero]
        _ = _ := by
            rw [← Fin.sum_univ_eq_sum_range]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [dite_eq_left (by omega : j.val < K m + 1)]
    have hcoal_diff :
        |(Aφ - φ rf) / c m - ∑ j ∈ Finset.range (r + 1), xiBlockRateNat Ξ r j * x ^ j| ≤
          δ / 4 + (r : ℝ) ^ 2 / (K m : ℝ) * R0 := by
      rw [hA_sub, Finset.sum_div,
        ← Fin.sum_univ_eq_sum_range (fun j => xiBlockRateNat Ξ r j * x ^ j)]
      have hsplit : (∑ j : Fin (r + 1),
            ((canningsAncestralChain (M m)).P rf ⟨j.val, by omega⟩ - if j.val = r then 1 else 0) *
              φ ⟨j.val, by omega⟩ / c m) -
          ∑ j : Fin (r + 1), xiBlockRateNat Ξ r j.val * x ^ j.val =
          (∑ j : Fin (r + 1),
            (((canningsAncestralChain (M m)).P rf ⟨j.val, by omega⟩ -
                if j.val = r then 1 else 0) / c m -
              xiBlockRateNat Ξ r j.val) * φ ⟨j.val, by omega⟩) +
          (∑ j : Fin (r + 1),
            xiBlockRateNat Ξ r j.val * (φ ⟨j.val, by omega⟩ - x ^ j.val)) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [hsplit]
      have hT1 : |∑ j : Fin (r + 1),
            (((canningsAncestralChain (M m)).P rf ⟨j.val, by omega⟩ -
                if j.val = r then 1 else 0) / c m -
              xiBlockRateNat Ξ r j.val) * φ ⟨j.val, by omega⟩| ≤ δ / 4 := by
        calc _ ≤ ∑ j : Fin (r + 1),
              |(((canningsAncestralChain (M m)).P rf ⟨j.val, by omega⟩ -
                  if j.val = r then 1 else 0) / c m -
                xiBlockRateNat Ξ r j.val) * φ ⟨j.val, by omega⟩| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _j : Fin (r + 1), δ / (4 * ((r : ℝ) + 1)) := by
              refine Finset.sum_le_sum fun j _ => ?_
              rw [abs_mul]
              have h1 := hm_coal j
              rw [dite_eq_left hrK] at h1
              have h2 := hφ_mem ⟨j.val, by omega⟩
              rw [abs_of_nonneg h2.1]
              exact (mul_le_mul h1 h2.2 h2.1 (by positivity)).trans_eq (mul_one _)
          _ = δ / 4 := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                Nat.cast_add, Nat.cast_one]
              field_simp
      have hT2 : |∑ j : Fin (r + 1),
            xiBlockRateNat Ξ r j.val * (φ ⟨j.val, by omega⟩ - x ^ j.val)| ≤
          (r : ℝ) ^ 2 / (K m : ℝ) * R0 := by
        calc _ ≤ ∑ j : Fin (r + 1),
              |xiBlockRateNat Ξ r j.val * (φ ⟨j.val, by omega⟩ - x ^ j.val)| :=
                Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ j : Fin (r + 1),
              |xiBlockRateNat Ξ r j.val| * ((r : ℝ) ^ 2 / (K m : ℝ)) := by
              refine Finset.sum_le_sum fun j _ => ?_
              rw [abs_mul]
              exact mul_le_mul_of_nonneg_left (hφ_approx j) (abs_nonneg _)
          _ = (r : ℝ) ^ 2 / (K m : ℝ) * R0 := by
              rw [← Finset.sum_mul,
                Fin.sum_univ_eq_sum_range (fun j => |xiBlockRateNat Ξ r j|), mul_comm]
      exact (abs_add_le _ _).trans (add_le_add hT1 hT2)
    have hA_diff_bnd : |Aφ - φ rf| ≤ c m * (R0 + δ / 4) := by
      have h1 : |(Aφ - φ rf) / c m| ≤ R0 + δ / 4 := by
        rw [hA_sub, Finset.sum_div]
        calc |∑ j : Fin (r + 1),
              ((canningsAncestralChain (M m)).P rf ⟨j.val, by omega⟩ - if j.val = r then 1 else 0) *
                φ ⟨j.val, by omega⟩ / c m|
            ≤ ∑ j : Fin (r + 1),
              |((canningsAncestralChain (M m)).P rf ⟨j.val, by omega⟩ -
                if j.val = r then 1 else 0) / c m| := by
              refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
              have h2 := hφ_mem ⟨j.val, by omega⟩
              rw [mul_div_right_comm, abs_mul, abs_of_nonneg h2.1]
              exact (mul_le_mul_of_nonneg_left h2.2 (abs_nonneg _)).trans_eq (mul_one _)
          _ ≤ ∑ j : Fin (r + 1),
              (|xiBlockRateNat Ξ r j.val| + δ / (4 * ((r : ℝ) + 1))) := by
              refine Finset.sum_le_sum fun j _ => ?_
              have hmc := hm_coal j
              rw [dite_eq_left hrK] at hmc
              have := abs_sub_abs_le_abs_sub
                (((canningsAncestralChain (M m)).P rf ⟨j.val, by omega⟩ -
                  if j.val = r then 1 else 0) / c m)
                (xiBlockRateNat Ξ r j.val)
              linarith
          _ = R0 + δ / 4 := by
              rw [Finset.sum_add_distrib,
                Fin.sum_univ_eq_sum_range (fun j => |xiBlockRateNat Ξ r j|)]
              congr 1
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                Nat.cast_add, Nat.cast_one]
              field_simp
      rw [abs_div, abs_of_pos (hc_pos m)] at h1
      have h2 := (div_le_iff₀ (hc_pos m)).mp h1
      linarith
    -- Now combine with the potential-parent retention factor `r_{q_m}(x)^r`!
    set p := potentialParentRetentionProb (q m) x
    have hfun_eq : (fun k => hypergeomAt (K m) k r) = fun k => canningsHypergeom (K m) k rf :=
      funext fun k => by unfold hypergeomAt; rw [dite_eq_left hrK]
    have hphi_i : hypergeomAt (K m) i r = φ rf := by unfold hypergeomAt; rw [dite_eq_left hrK]
    rw [hfun_eq, hphi_i]
    have hexp_eq := potentialParentCanningsChain_expect_hypergeom (M m) (hq0 m) (hq1 m) i rf
    change (potentialParentCanningsChain (M m) (q m) (hq0 m) (hq1 m)).expect
      (fun k => canningsHypergeom (K m) k rf) i = p ^ r * Aφ at hexp_eq
    rw [hexp_eq]
    have hsel_target : (∑' k : ℕ, (r : ℝ) * s k * (x ^ (r + k) - x ^ r)) =
        (∑' k : ℕ, (r : ℝ) * s k * (x ^ k - 1)) * x ^ r := by
      rw [← tsum_mul_right]
      exact tsum_congr fun k => by rw [pow_add]; ring
    have hsel_bnd : |∑' k : ℕ, (r : ℝ) * s k * (x ^ k - 1)| ≤ S_sel := by
      have hsm : Summable fun k : ℕ => (r : ℝ) * s k * (x ^ k - 1) :=
        Summable.of_norm_bounded (hs.mul_left (2 * (r : ℝ))) fun k => by
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg r),
            abs_of_nonneg (hs_nn k)]
          have h1 : |x ^ k - 1| ≤ 2 := by
            have := abs_sub (x ^ k) (1 : ℝ)
            rw [abs_one] at this
            have hx1 : |x ^ k| ≤ 1 := by
              rw [abs_of_nonneg (pow_nonneg hx.1 k)]; exact pow_le_one₀ hx.1 hx.2
            linarith
          have hrs : 0 ≤ (r : ℝ) * s k := mul_nonneg (Nat.cast_nonneg r) (hs_nn k)
          nlinarith
      calc |∑' k, (r : ℝ) * s k * (x ^ k - 1)|
          = ‖∑' k, (r : ℝ) * s k * (x ^ k - 1)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∑' k, ‖(r : ℝ) * s k * (x ^ k - 1)‖ := norm_tsum_le_tsum_norm hsm.norm
        _ ≤ ∑' k, 2 * (r : ℝ) * s k := by
            refine Summable.tsum_le_tsum (fun k => ?_) hsm.norm (hs.mul_left (2 * (r : ℝ)))
            rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg r),
              abs_of_nonneg (hs_nn k)]
            have h1 : |x ^ k - 1| ≤ 2 := by
              have := abs_sub (x ^ k) (1 : ℝ)
              rw [abs_one] at this
              have hx1 : |x ^ k| ≤ 1 := by
                rw [abs_of_nonneg (pow_nonneg hx.1 k)]; exact pow_le_one₀ hx.1 hx.2
              linarith
            have hrs : 0 ≤ (r : ℝ) * s k := mul_nonneg (Nat.cast_nonneg r) (hs_nn k)
            nlinarith
        _ = S_sel := tsum_mul_left
    have hpr_bnd : |(p ^ r - 1) / c m| ≤ S_sel + δ / 4 := by
      have h1 := hm_sel x hx
      have := abs_sub_abs_le_abs_sub ((p ^ r - 1) / c m) (∑' k, (r : ℝ) * s k * (x ^ k - 1))
      linarith
    have hdecomp : (p ^ r * Aφ - φ rf) / c m - selectedXiFVMonomialGen Ξ s r x =
        ((Aφ - φ rf) / c m - ∑ j ∈ Finset.range (r + 1), xiBlockRateNat Ξ r j * x ^ j) +
        ((p ^ r - 1) / c m) * (Aφ - φ rf) +
        ((p ^ r - 1) / c m - ∑' k, (r : ℝ) * s k * (x ^ k - 1)) * φ rf +
        (∑' k, (r : ℝ) * s k * (x ^ k - 1)) * (φ rf - x ^ r) := by
      unfold selectedXiFVMonomialGen
      rw [hsel_target]
      ring
    rw [hdecomp]
    have hB2 : |((p ^ r - 1) / c m) * (Aφ - φ rf)| ≤ δ / 4 := by
      rw [abs_mul]
      calc |(p ^ r - 1) / c m| * |Aφ - φ rf|
          ≤ (S_sel + δ / 4) * (c m * (R0 + δ / 4)) :=
            mul_le_mul hpr_bnd hA_diff_bnd (abs_nonneg _) (by positivity)
        _ = c m * (R0 + δ / 4) * (S_sel + δ / 4) := by ring
        _ ≤ δ / 4 := hm_c
    have hB3 : |((p ^ r - 1) / c m - ∑' k, (r : ℝ) * s k * (x ^ k - 1)) * φ rf| ≤ δ / 4 := by
      have h2 := hφ_mem rf
      rw [abs_mul, abs_of_nonneg h2.1]
      exact (mul_le_mul (hm_sel x hx) h2.2 h2.1 (by positivity)).trans_eq (mul_one _)
    have hB4 : |(∑' k, (r : ℝ) * s k * (x ^ k - 1)) * (φ rf - x ^ r)| ≤
        S_sel * ((r : ℝ) ^ 2 / (K m : ℝ)) := by
      rw [abs_mul]
      exact mul_le_mul hsel_bnd (hφ_approx ⟨r, Nat.lt_succ_self r⟩) (abs_nonneg _) hS_sel
    have htri1 := abs_add_le
      (((Aφ - φ rf) / c m - ∑ j ∈ Finset.range (r + 1), xiBlockRateNat Ξ r j * x ^ j) +
        ((p ^ r - 1) / c m) * (Aφ - φ rf) +
        ((p ^ r - 1) / c m - ∑' k, (r : ℝ) * s k * (x ^ k - 1)) * φ rf)
      ((∑' k, (r : ℝ) * s k * (x ^ k - 1)) * (φ rf - x ^ r))
    have htri2 := abs_add_le
      (((Aφ - φ rf) / c m - ∑ j ∈ Finset.range (r + 1), xiBlockRateNat Ξ r j * x ^ j) +
        ((p ^ r - 1) / c m) * (Aφ - φ rf))
      (((p ^ r - 1) / c m - ∑' k, (r : ℝ) * s k * (x ^ k - 1)) * φ rf)
    have htri3 := abs_add_le
      ((Aφ - φ rf) / c m - ∑ j ∈ Finset.range (r + 1), xiBlockRateNat Ξ r j * x ^ j)
      (((p ^ r - 1) / c m) * (Aφ - φ rf))
    have hrK_pos : 0 ≤ (r : ℝ) ^ 2 / (K m : ℝ) := by positivity
    nlinarith
  -- Step 2: Combine `hphi r` via `countFreq_pow_eq_sum_hypergeom`!
  intro ε hε
  let L_max : ℝ := ((n + 1 : ℕ) : ℝ) * (n.choose 2 : ℝ) * Ξ.real Set.univ +
    2 * (n : ℝ) * (∑' k, s k) + 1
  have hL_max : 0 < L_max := by
    dsimp only [L_max]
    have h1 : 0 ≤ ((n + 1 : ℕ) : ℝ) * (n.choose 2 : ℝ) * Ξ.real Set.univ :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) measureReal_nonneg
    have h2 : 0 ≤ 2 * (n : ℝ) * (∑' k, s k) :=
      mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg n)) (tsum_nonneg hs_nn)
    linarith
  have hgen_bnd (r : ℕ) (hrn : r ≤ n) (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
      |selectedXiFVMonomialGen Ξ s r x| ≤ L_max := by
    have hb := abs_selectedXiFVMonomialGen_le Ξ hs0 hs_nn hs_sum r hx
    have h1 : ((r + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ hrn
    have h2 : (r.choose 2 : ℝ) ≤ (n.choose 2 : ℝ) := by exact_mod_cast Nat.choose_le_choose 2 hrn
    have h3 : (r : ℝ) ≤ (n : ℝ) := by exact_mod_cast hrn
    have hΞ : 0 ≤ Ξ.real Set.univ := measureReal_nonneg
    have hs0' : 0 ≤ ∑' k, s k := tsum_nonneg hs_nn
    have hprod : ((r + 1 : ℕ) : ℝ) * (r.choose 2 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * (n.choose 2 : ℝ) :=
      mul_le_mul h1 h2 (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    nlinarith
  have hwt_ev : ∀ᶠ m in atTop,
      |hypergeomToMonomialWeight n n (K m) - 1| ≤ ε / (3 * L_max) ∧
      (∀ r ∈ Finset.range n, |hypergeomToMonomialWeight n r (K m)| ≤
        ε / (3 * ((n : ℝ) + 1) * (L_max + 1))) := by
    have hdiag := ((tendsto_hypergeomToMonomialWeight_diag n K hK).eventually
      (Metric.closedBall_mem_nhds _ (by positivity : 0 < ε / (3 * L_max)))).mono fun m hm => by
        simpa only [Metric.mem_closedBall, Real.dist_eq] using hm
    have hoff : ∀ᶠ m in atTop, ∀ r ∈ Finset.range n,
        |hypergeomToMonomialWeight n r (K m)| ≤ ε / (3 * ((n : ℝ) + 1) * (L_max + 1)) := by
      rw [eventually_all_finset]
      intro r hr
      exact ((tendsto_hypergeomToMonomialWeight_of_lt (Finset.mem_range.mp hr) K hK).eventually
        (Metric.closedBall_mem_nhds _
          (by positivity : 0 < ε / (3 * ((n : ℝ) + 1) * (L_max + 1))))).mono fun m hm => by
            simpa only [Metric.mem_closedBall, Real.dist_eq, sub_zero] using hm
    exact hdiag.and hoff
  have hphi_all : ∀ᶠ m in atTop, ∀ r ∈ Finset.range (n + 1), ∀ i : Fin (K m + 1),
      |((potentialParentCanningsChain (M m) (q m) (hq0 m) (hq1 m)).expect
          (fun k => hypergeomAt (K m) k r) i - hypergeomAt (K m) i r) / c m -
        selectedXiFVMonomialGen Ξ s r (countFreq (K m) i)| ≤
        min 1 (ε / (3 * (1 + ε / (3 * L_max) + 1))) := by
    rw [eventually_all_finset]
    intro r _
    exact hphi r _ (lt_min zero_lt_one (by positivity))
  filter_upwards [hK.eventually_ge_atTop (max 1 (n : ℝ)), hwt_ev, hphi_all]
    with m hmK ⟨hdiag, hoff⟩ hm_phi i
  have hKpos : 0 < K m := by
    exact_mod_cast (by linarith [(le_max_left (1 : ℝ) n).trans hmK] : (0 : ℝ) < K m)
  have hnK : n ≤ K m := by exact_mod_cast (le_max_right (1 : ℝ) n).trans hmK
  let C := potentialParentCanningsChain (M m) (q m) (hq0 m) (hq1 m)
  set x := countFreq (K m) i
  have hx : x ∈ Set.Icc (0 : ℝ) 1 := countFreq_mem (K m) i
  have hlin : (C.expect (fun k => (countFreq (K m) k) ^ n) i - x ^ n) / c m =
      ∑ r ∈ Finset.range (n + 1), hypergeomToMonomialWeight n r (K m) *
        ((C.expect (fun k => hypergeomAt (K m) k r) i - hypergeomAt (K m) i r) / c m) := by
    have hfun : (fun k : Fin (K m + 1) => (countFreq (K m) k) ^ n) =
        fun k => ∑ r ∈ Finset.range (n + 1),
          hypergeomToMonomialWeight n r (K m) * hypergeomAt (K m) k r :=
      funext fun k => countFreq_pow_eq_sum_hypergeom hKpos n hnK k
    have hexp_sum : C.expect (fun k => (countFreq (K m) k) ^ n) i =
        ∑ r ∈ Finset.range (n + 1), hypergeomToMonomialWeight n r (K m) *
          C.expect (fun k => hypergeomAt (K m) k r) i := by
      rw [hfun]
      simp only [FinChain.expect, Matrix.mulVec, dotProduct]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [hexp_sum, countFreq_pow_eq_sum_hypergeom hKpos n hnK i, ← Finset.sum_sub_distrib,
      Finset.sum_div]
    refine Finset.sum_congr rfl fun r _ => by ring
  rw [hlin, Finset.sum_range_succ]
  set err_n := ((C.expect (fun k => hypergeomAt (K m) k n) i - hypergeomAt (K m) i n) / c m)
  have hphi_n := hm_phi n (Finset.mem_range.mpr (Nat.lt_succ_self n)) i
  have hdiag_abs : |hypergeomToMonomialWeight n n (K m)| ≤ 1 + ε / (3 * L_max) := by
    have := abs_sub_abs_le_abs_sub (hypergeomToMonomialWeight n n (K m)) 1
    rw [abs_one] at this
    linarith
  have hT_diag : |hypergeomToMonomialWeight n n (K m) * err_n -
      selectedXiFVMonomialGen Ξ s n x| ≤ 2 * ε / 3 := by
    have hsp : hypergeomToMonomialWeight n n (K m) * err_n - selectedXiFVMonomialGen Ξ s n x =
        hypergeomToMonomialWeight n n (K m) * (err_n - selectedXiFVMonomialGen Ξ s n x) +
        (hypergeomToMonomialWeight n n (K m) - 1) * selectedXiFVMonomialGen Ξ s n x := by ring
    rw [hsp]
    have h1 : |hypergeomToMonomialWeight n n (K m) * (err_n - selectedXiFVMonomialGen Ξ s n x)| ≤
        ε / 3 := by
      rw [abs_mul]
      have hle2 : |err_n - selectedXiFVMonomialGen Ξ s n x| ≤
          ε / (3 * (1 + ε / (3 * L_max) + 1)) := hphi_n.trans (min_le_right _ _)
      have hpos_d : (0 : ℝ) < 1 + ε / (3 * L_max) + 1 := by positivity
      calc |hypergeomToMonomialWeight n n (K m)| * |err_n - selectedXiFVMonomialGen Ξ s n x|
          ≤ (1 + ε / (3 * L_max)) * (ε / (3 * (1 + ε / (3 * L_max) + 1))) :=
            mul_le_mul hdiag_abs hle2 (abs_nonneg _) (by positivity)
        _ ≤ ε / 3 := by
            rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
            nlinarith
    have h2 : |(hypergeomToMonomialWeight n n (K m) - 1) * selectedXiFVMonomialGen Ξ s n x| ≤
        ε / 3 := by
      rw [abs_mul]
      calc |hypergeomToMonomialWeight n n (K m) - 1| * |selectedXiFVMonomialGen Ξ s n x|
          ≤ (ε / (3 * L_max)) * L_max :=
            mul_le_mul hdiag (hgen_bnd n le_rfl x hx) (abs_nonneg _) (by positivity)
        _ = ε / 3 := by field_simp
    have := abs_add_le
      (hypergeomToMonomialWeight n n (K m) * (err_n - selectedXiFVMonomialGen Ξ s n x))
      ((hypergeomToMonomialWeight n n (K m) - 1) * selectedXiFVMonomialGen Ξ s n x)
    linarith
  have hT_off : |∑ r ∈ Finset.range n, hypergeomToMonomialWeight n r (K m) *
      ((C.expect (fun k => hypergeomAt (K m) k r) i - hypergeomAt (K m) i r) / c m)| ≤ ε / 3 := by
    calc _ ≤ ∑ r ∈ Finset.range n, |hypergeomToMonomialWeight n r (K m) *
            ((C.expect (fun k => hypergeomAt (K m) k r) i -
              hypergeomAt (K m) i r) / c m)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _r ∈ Finset.range n, ε / (3 * ((n : ℝ) + 1)) := by
          refine Finset.sum_le_sum fun r hr => ?_
          have hrn : r < n := Finset.mem_range.mp hr
          have hphi_r := hm_phi r (Finset.mem_range.mpr (by omega)) i
          have herr_r : |((C.expect (fun k => hypergeomAt (K m) k r) i -
              hypergeomAt (K m) i r) / c m)| ≤ L_max + 1 := by
            have h1 := hphi_r.trans (min_le_left _ _)
            have h2 := hgen_bnd r hrn.le x hx
            have := abs_sub_abs_le_abs_sub
              (((C.expect (fun k => hypergeomAt (K m) k r) i - hypergeomAt (K m) i r) / c m))
              (selectedXiFVMonomialGen Ξ s r x)
            linarith
          rw [abs_mul]
          calc |hypergeomToMonomialWeight n r (K m)| *
                |((C.expect (fun k => hypergeomAt (K m) k r) i - hypergeomAt (K m) i r) / c m)|
              ≤ (ε / (3 * ((n : ℝ) + 1) * (L_max + 1))) * (L_max + 1) :=
                mul_le_mul (hoff r hr) herr_r (abs_nonneg _) (by positivity)
            _ = ε / (3 * ((n : ℝ) + 1)) := by field_simp
      _ ≤ ε / 3 := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith
  have hadd_sub : (∑ r ∈ Finset.range n, hypergeomToMonomialWeight n r (K m) *
        ((C.expect (fun k => hypergeomAt (K m) k r) i - hypergeomAt (K m) i r) / c m)) +
      hypergeomToMonomialWeight n n (K m) * err_n - selectedXiFVMonomialGen Ξ s n x =
      (∑ r ∈ Finset.range n, hypergeomToMonomialWeight n r (K m) *
        ((C.expect (fun k => hypergeomAt (K m) k r) i - hypergeomAt (K m) i r) / c m)) +
      (hypergeomToMonomialWeight n n (K m) * err_n - selectedXiFVMonomialGen Ξ s n x) := by ring
  rw [hadd_sub]
  have := abs_add_le
    (∑ r ∈ Finset.range n, hypergeomToMonomialWeight n r (K m) *
      ((C.expect (fun k => hypergeomAt (K m) k r) i - hypergeomAt (K m) i r) / c m))
    (hypergeomToMonomialWeight n n (K m) * err_n - selectedXiFVMonomialGen Ξ s n x)
  linarith

/-- Uniform polynomial generator convergence follows linearly from monomial convergence. -/
theorem uniform_polyGen_tendsto_of_monomialGen_tendsto
    {Ξ : Measure RankedMass} {s : ℕ → ℝ}
    {S : ℕ → Type*} [∀ m, Fintype (S m)]
    (C : ∀ m, FinChain (S m)) (y : ∀ m, S m → ℝ) (c : ℕ → ℝ)
    (hmono : ∀ n : ℕ, ∀ ε > 0, ∀ᶠ m in atTop, ∀ z : S m,
      |((C m).expect (fun w => (y m w) ^ n) z - (y m z) ^ n) / c m -
        selectedXiFVMonomialGen Ξ s n (y m z)| ≤ ε)
    (p : ℝ[X]) :
    ∀ ε > 0, ∀ᶠ m in atTop, ∀ z : S m,
      |((C m).expect (fun w => p.eval (y m w)) z - p.eval (y m z)) / c m -
        selectedXiFVPolyGen Ξ s p (y m z)| ≤ ε := by
  intro ε hε
  let M : ℝ := (∑ n ∈ p.support, |p.coeff n|) + 1
  have hM : 0 < M := by
    have hnn : 0 ≤ ∑ n ∈ p.support, |p.coeff n| :=
      Finset.sum_nonneg fun n _ => abs_nonneg (p.coeff n)
    dsimp only [M]; linarith
  have hall : ∀ᶠ m in atTop, ∀ n ∈ p.support, ∀ z : S m,
      |((C m).expect (fun w => (y m w) ^ n) z - (y m z) ^ n) / c m -
        selectedXiFVMonomialGen Ξ s n (y m z)| ≤ ε / M := by
    rw [eventually_all_finset]
    intro n _
    exact hmono n (ε / M) (by positivity)
  filter_upwards [hall] with m hm z
  have heval (w : S m) : p.eval (y m w) = ∑ n ∈ p.support, p.coeff n * (y m w) ^ n := by
    rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
  have hexp : (C m).expect (fun w => p.eval (y m w)) z =
      ∑ n ∈ p.support, p.coeff n * (C m).expect (fun w => (y m w) ^ n) z := by
    simp_rw [heval]
    simp only [FinChain.expect, Matrix.mulVec, dotProduct]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ => ?_
    exact Finset.sum_congr rfl fun w _ => by ring
  rw [hexp, heval z, selectedXiFVPolyGen, Polynomial.sum_def, ← Finset.sum_sub_distrib,
    Finset.sum_div, ← Finset.sum_sub_distrib]
  calc |∑ n ∈ p.support, ((p.coeff n * (C m).expect (fun w => (y m w) ^ n) z -
          p.coeff n * (y m z) ^ n) / c m -
          p.coeff n * selectedXiFVMonomialGen Ξ s n (y m z))|
      ≤ ∑ n ∈ p.support, |p.coeff n * (((C m).expect (fun w => (y m w) ^ n) z -
          (y m z) ^ n) / c m - selectedXiFVMonomialGen Ξ s n (y m z))| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun n _ => ?_)
        congr 1; ring
    _ ≤ ∑ n ∈ p.support, |p.coeff n| * (ε / M) := by
        refine Finset.sum_le_sum fun n hn => ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hm n hn z) (abs_nonneg _)
    _ = (∑ n ∈ p.support, |p.coeff n|) * (ε / M) := (Finset.sum_mul _ _ _).symm
    _ ≤ ε := by
        rw [← mul_div_assoc, div_le_iff₀ hM]
        have : ∑ n ∈ p.support, |p.coeff n| ≤ M := by dsimp only [M]; linarith
        nlinarith

end StirlingAndGeneratorConvergence

section MartingaleClosureAndConvergence

noncomputable local instance ppXiMetric : MetricSpace (HalfLineCadlag ℝ) :=
  averagedLogHalfLineMetric ℝ
noncomputable local instance ppXiUniform : UniformSpace (HalfLineCadlag ℝ) :=
  (averagedLogHalfLineMetric ℝ).toPseudoMetricSpace.toUniformSpace
noncomputable local instance ppXiTop : TopologicalSpace (HalfLineCadlag ℝ) :=
  (averagedLogHalfLineUniformity ℝ).toTopologicalSpace
noncomputable local instance ppXiMeas : MeasurableSpace (HalfLineCadlag ℝ) :=
  @borel _ (averagedHalfLineTopology ℝ)
local instance ppXiBorel : BorelSpace (HalfLineCadlag ℝ) := by
  constructor
  change @borel _ (averagedHalfLineTopology ℝ) =
    @borel _ (averagedLogHalfLineUniformity ℝ).toTopologicalSpace
  rw [averagedLogHalfLineUniformity_topology]
local instance ppXiComplete : CompleteSpace (HalfLineCadlag ℝ) :=
  completeSpace_averagedLogHalfLineMetric
local instance ppXiSep : TopologicalSpace.SeparableSpace (HalfLineCadlag ℝ) := by
  change @TopologicalSpace.SeparableSpace (HalfLineCadlag ℝ)
    (averagedLogHalfLineUniformity ℝ).toTopologicalSpace
  rw [averagedLogHalfLineUniformity_topology]
  exact separableSpace_averagedHalfLineTopology ℝ

/-- Observed grid path law packaged as a `ProbabilityMeasure (HalfLineCadlag ℝ)`. -/
noncomputable def observedGridProbLaw {S : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (C : FinChain S) {c : ℝ} (hc : 0 < c) (x : S) (y : S → ℝ) :
    ProbabilityMeasure (HalfLineCadlag ℝ) :=
  ⟨C.observedGridBorelLaw hc x y, C.isProbabilityMeasure_observedGridBorelLaw hc x y⟩

private theorem isTight_ppXi_of_averagedHalfLine
    {S : Set (@Measure (HalfLineCadlag ℝ) (@borel _ (averagedHalfLineTopology ℝ)))}
    (h : @IsTightMeasureSet _ (@borel _ (averagedHalfLineTopology ℝ))
      (averagedHalfLineTopology ℝ) S) :
    @IsTightMeasureSet _ ppXiMeas ppXiTop S := by
  rw [@isTightMeasureSet_iff_exists_isCompact_measure_compl_le _
    (@borel _ (averagedHalfLineTopology ℝ)) S (averagedHalfLineTopology ℝ)] at h
  rw [@isTightMeasureSet_iff_exists_isCompact_measure_compl_le _ ppXiMeas S ppXiTop]
  intro ε hε
  obtain ⟨K, hK, hle⟩ := h ε hε
  refine ⟨K, ?_, hle⟩
  change @IsCompact _ (averagedLogHalfLineUniformity ℝ).toTopologicalSpace K
  rwa [averagedLogHalfLineUniformity_topology]

private theorem measurable_cadlag_eval_real (q : HalfLineCadlag ℝ) :
    Measurable (fun u : ℝ => q.val u.toNNReal) := by
  let approx : ℕ → ℝ → ℝ := fun k u =>
    q.val ((((⌊u * ((k : ℝ) + 1)⌋₊ : ℝ) + 1) / ((k : ℝ) + 1)).toNNReal)
  have hmeas (k : ℕ) : Measurable (approx k) := by
    let g : ℕ → ℝ := fun m => q.val ((((m : ℝ) + 1) / ((k : ℝ) + 1)).toNNReal)
    exact (Measurable.of_discrete (f := g)).comp
      (Nat.measurable_floor.comp (measurable_id.mul_const ((k : ℝ) + 1)))
  refine measurable_of_tendsto_metrizable hmeas (tendsto_pi_nhds.mpr fun u => ?_)
  have htk : Tendsto (fun k : ℕ => ((((⌊u * ((k : ℝ) + 1)⌋₊ : ℝ) + 1) / ((k : ℝ) + 1)).toNNReal))
      atTop (𝓝[>] u.toNNReal) := by
    have hgt (k : ℕ) : u.toNNReal <
        ((((⌊u * ((k : ℝ) + 1)⌋₊ : ℝ) + 1) / ((k : ℝ) + 1)).toNNReal) := by
      have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hpos : (0 : ℝ) < (((⌊u * ((k : ℝ) + 1)⌋₊ : ℝ) + 1) / ((k : ℝ) + 1)) := by positivity
      rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hpos.le]
      rcases le_or_gt u 0 with hu | hu
      · rw [Real.toNNReal_of_nonpos hu, NNReal.coe_zero]; exact hpos
      · rw [Real.coe_toNNReal _ hu.le, lt_div_iff₀ hkpos]
        exact Nat.lt_floor_add_one (u * ((k : ℝ) + 1))
    refine tendsto_nhdsWithin_iff.mpr ⟨NNReal.tendsto_coe.mp ?_, Eventually.of_forall hgt⟩
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ => dist_nonneg) (fun k => ?_)
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hpos : (0 : ℝ) < (((⌊u * ((k : ℝ) + 1)⌋₊ : ℝ) + 1) / ((k : ℝ) + 1)) := by positivity
    have hle : (u.toNNReal : ℝ) ≤
        ((((⌊u * ((k : ℝ) + 1)⌋₊ : ℝ) + 1) / ((k : ℝ) + 1)).toNNReal : ℝ) := (hgt k).le
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hle), Real.coe_toNNReal _ hpos.le]
    rcases le_or_gt u 0 with hu | hu
    · rw [Real.toNNReal_of_nonpos hu, NNReal.coe_zero, sub_zero,
        Nat.floor_eq_zero.mpr (by nlinarith : u * ((k : ℝ) + 1) < 1)]
      simp
    · rw [Real.coe_toNNReal _ hu.le, sub_le_iff_le_add', div_le_iff₀ hkpos]
      have hfl : (⌊u * ((k : ℝ) + 1)⌋₊ : ℝ) ≤ u * ((k : ℝ) + 1) :=
        Nat.floor_le (mul_nonneg hu.le hkpos.le)
      have hmul : (1 / ((k : ℝ) + 1) + u) * ((k : ℝ) + 1) = u * ((k : ℝ) + 1) + 1 := by
        field_simp; ring
      linarith
  exact (q.property.isRightContinuous u.toNNReal).tendsto.comp htk

private theorem isClosed_unitPaths :
    IsClosed {p : HalfLineCadlag ℝ | ∀ t : ℝ≥0, p.val t ∈ Set.Icc (0 : ℝ) 1} := by
  rw [← isSeqClosed_iff_isClosed]
  intro f p hf hlim t
  have hlim_top : @Tendsto ℕ (HalfLineCadlag ℝ) f atTop
      (@nhds _ (averagedHalfLineTopology ℝ) p) := by
    rwa [← averagedLogHalfLineUniformity_topology]
  have hcont_at (s : ℝ≥0) (hs : 0 < (s : ℝ)) (hcs : ContinuousAt p.val s) :
      p.val s ∈ Set.Icc (0 : ℝ) 1 := by
    have hca := continuousAt_averagedHalfLine_eval (s := (s : ℝ)) hs hcs
    have hev : Tendsto (fun n => (f n).val s) atTop (𝓝 (p.val s)) :=
      (@ContinuousAt.tendsto _ _ (averagedHalfLineTopology ℝ) _ _ _ hca).comp hlim_top
    exact isClosed_Icc.mem_of_tendsto hev (Eventually.of_forall fun n => hf n s)
  -- Continuity points are dense to the right of `t`
  have hbad : {s : ℝ≥0 | ¬ ContinuousAt p.val s}.Countable :=
    countable_not_continuousAt_of_rightContinuous p.property.isRightContinuous
  have hgood_seq : ∀ n : ℕ, ∃ s : ℝ≥0,
      t < s ∧ (s : ℝ) < (t : ℝ) + 1 / ((n : ℝ) + 1) ∧ ContinuousAt p.val s := by
    intro n
    let badR : Set ℝ := (fun s : ℝ≥0 => (s : ℝ)) '' {s : ℝ≥0 | ¬ ContinuousAt p.val s}
    have hbadR : badR.Countable := hbad.image _
    have hlt : (t : ℝ) < (t : ℝ) + 1 / ((n : ℝ) + 1) :=
      lt_add_of_pos_right _ (by positivity)
    by_contra! hall
    have hsub : Set.Ioo (t : ℝ) ((t : ℝ) + 1 / ((n : ℝ) + 1)) ⊆ badR := by
      intro u hu
      have hu0 : 0 ≤ u := t.2.trans hu.1.le
      refine ⟨⟨u, hu0⟩, hall ⟨u, hu0⟩ hu.1 hu.2, rfl⟩
    have hc := Cardinal.Real.Ioo_countable_iff.mp (hbadR.mono hsub)
    linarith
  choose s hs_gt hs_lt hs_cont using hgood_seq
  have hs_tend : Tendsto s atTop (𝓝[>] t) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨NNReal.tendsto_coe.mp ?_, Eventually.of_forall hs_gt⟩
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_)
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hle : (t : ℝ) ≤ (s n : ℝ) := (hs_gt n).le
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hle)]
    linarith [hs_lt n]
  have hlim_p : Tendsto (fun n => p.val (s n)) atTop (𝓝 (p.val t)) :=
    (p.property.isRightContinuous t).tendsto.comp hs_tend
  exact isClosed_Icc.mem_of_tendsto hlim_p (Eventually.of_forall fun n =>
    hcont_at (s n) (lt_of_le_of_lt t.2 (hs_gt n)) (hs_cont n))

/-- Continuity of the time-integral functional `p ↦ ∫ u in s..t, g (p.val u.toNNReal)` on the
half-line Skorokhod `J₁` space for any bounded continuous `g`. -/
private theorem continuous_timeIntegral_halfLineCadlag
    {g : ℝ → ℝ} (hg : Continuous g) {L : ℝ} (hL : ∀ y, |g y| ≤ L) (s t : ℝ≥0) (hst : s ≤ t) :
    Continuous (fun p : HalfLineCadlag ℝ => ∫ u in (s : ℝ)..(t : ℝ), g (p.val u.toNNReal)) := by
  have hstR : (s : ℝ) ≤ (t : ℝ) := hst
  simp_rw [intervalIntegral.integral_of_le hstR]
  rw [continuous_iff_continuousAt]
  intro p
  change Tendsto (fun q : HalfLineCadlag ℝ => ∫ u in Set.Ioc (s : ℝ) (t : ℝ), g (q.val u.toNNReal))
    (𝓝 p) (𝓝 (∫ u in Set.Ioc (s : ℝ) (t : ℝ), g (p.val u.toNNReal)))
  have hmeas (q : HalfLineCadlag ℝ) :
      AEStronglyMeasurable (fun u : ℝ => g (q.val u.toNNReal))
        (volume.restrict (Set.Ioc (s : ℝ) (t : ℝ))) :=
    (hg.measurable.comp (measurable_cadlag_eval_real q)).aestronglyMeasurable
  refine tendsto_integral_filter_of_dominated_convergence (fun _ : ℝ => L)
    (Eventually.of_forall hmeas)
    (Eventually.of_forall fun q => Eventually.of_forall fun u => by
      rw [Real.norm_eq_abs]; exact hL _)
    (integrableOn_const (by simp)) ?_
  let bad : Set ℝ := (fun r : ℝ≥0 => (r : ℝ)) '' {r : ℝ≥0 | ¬ ContinuousAt p.val r}
  have hbad_c : bad.Countable :=
    (countable_not_continuousAt_of_rightContinuous p.property.isRightContinuous).image _
  have hbad_ae : ∀ᵐ u ∂volume.restrict (Set.Ioc (s : ℝ) (t : ℝ)), u ∉ bad := by
    rw [ae_iff]; simp only [not_not]
    exact hbad_c.measure_zero _
  filter_upwards [hbad_ae, ae_restrict_mem measurableSet_Ioc] with u hub hu
  have hu_pos : 0 < u := lt_of_le_of_lt s.2 hu.1
  have hu_eq : u.toNNReal = ⟨u, hu_pos.le⟩ := Subtype.ext (Real.coe_toNNReal _ hu_pos.le)
  have hcont_p : ContinuousAt p.val ⟨u, hu_pos.le⟩ := by
    by_contra hnot
    exact hub ⟨⟨u, hu_pos.le⟩, hnot, rfl⟩
  have heval : ContinuousAt (fun q : HalfLineCadlag ℝ => q.val ⟨u, hu_pos.le⟩) p := by
    have h := continuousAt_averagedHalfLine_eval (s := u) hu_pos hcont_p
    rwa [← averagedLogHalfLineUniformity_topology] at h
  rw [hu_eq]
  exact hg.continuousAt.tendsto.comp heval.tendsto

/-- For any probability law `W` on `HalfLineCadlag ℝ`, the set of times `u > 0` at which `p` is
`W`-a.s. continuous has full Lebesgue measure (hence is dense in `[0, ∞)`). -/
private theorem ae_full_continuity_times (W : ProbabilityMeasure (HalfLineCadlag ℝ)) :
    ∀ᵐ u : ℝ ∂volume.restrict (Set.Ioi (0 : ℝ)),
      ∀ᵐ p ∂(W : Measure (HalfLineCadlag ℝ)), ContinuousAt p.val u.toNNReal := by
  let osc : ℕ → ℕ → Set (HalfLineCadlag ℝ × ℝ) := fun m k =>
    ⋃ q1 : ℚ, ⋃ q2 : ℚ,
      {z : HalfLineCadlag ℝ × ℝ |
        (z.2 - 1 / ((k : ℝ) + 1) < (q1 : ℝ) ∧ (q1 : ℝ) < z.2 + 1 / ((k : ℝ) + 1)) ∧
        (z.2 - 1 / ((k : ℝ) + 1) < (q2 : ℝ) ∧ (q2 : ℝ) < z.2 + 1 / ((k : ℝ) + 1)) ∧
        1 / ((m : ℝ) + 1) < |z.1.val (HalfLineCadlag.rationalTime q1) -
          z.1.val (HalfLineCadlag.rationalTime q2)|}
  let J : Set (HalfLineCadlag ℝ × ℝ) :=
    (⋃ m : ℕ, ⋂ k : ℕ, osc m k) ∩ (Set.univ ×ˢ Set.Ioi (0 : ℝ))
  have hJ_meas : MeasurableSet J := by
    refine (MeasurableSet.iUnion fun m => MeasurableSet.iInter fun k =>
      MeasurableSet.iUnion fun q1 => MeasurableSet.iUnion fun q2 => ?_).inter
      (MeasurableSet.univ.prod measurableSet_Ioi)
    have h1 : MeasurableSet {z : HalfLineCadlag ℝ × ℝ |
        z.2 - 1 / ((k : ℝ) + 1) < (q1 : ℝ)} :=
      measurableSet_lt (measurable_snd.sub measurable_const) measurable_const
    have h2 : MeasurableSet {z : HalfLineCadlag ℝ × ℝ |
        (q1 : ℝ) < z.2 + 1 / ((k : ℝ) + 1)} :=
      measurableSet_lt measurable_const (measurable_snd.add measurable_const)
    have h3 : MeasurableSet {z : HalfLineCadlag ℝ × ℝ |
        z.2 - 1 / ((k : ℝ) + 1) < (q2 : ℝ)} :=
      measurableSet_lt (measurable_snd.sub measurable_const) measurable_const
    have h4 : MeasurableSet {z : HalfLineCadlag ℝ × ℝ |
        (q2 : ℝ) < z.2 + 1 / ((k : ℝ) + 1)} :=
      measurableSet_lt measurable_const (measurable_snd.add measurable_const)
    have h5 : MeasurableSet {z : HalfLineCadlag ℝ × ℝ |
        1 / ((m : ℝ) + 1) < |z.1.val (HalfLineCadlag.rationalTime q1) -
          z.1.val (HalfLineCadlag.rationalTime q2)|} :=
      measurableSet_lt measurable_const (continuous_abs.measurable.comp
        (((measurable_eval_from_averagedHalfLineBorel _).comp measurable_fst).sub
          ((measurable_eval_from_averagedHalfLineBorel _).comp measurable_fst)))
    exact (h1.inter h2).inter ((h3.inter h4).inter h5)
  have hJ_iff (p : HalfLineCadlag ℝ) (u : ℝ) (hu : 0 < u) :
      (p, u) ∈ J ↔ ¬ ContinuousAt p.val u.toNNReal := by
    have hu_coe : (u.toNNReal : ℝ) = u := Real.coe_toNNReal _ hu.le
    constructor
    · intro hmem hcont
      obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hmem.1
      rw [Metric.continuousAt_iff] at hcont
      obtain ⟨δ, hδ, hδ_prop⟩ := hcont (1 / (2 * ((m : ℝ) + 1))) (by positivity)
      obtain ⟨k, hk⟩ := exists_nat_gt (1 / (min δ u))
      have hk_lt : 1 / ((k : ℝ) + 1) < min δ u := by
        rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
        have h1 : 1 / min δ u < (k : ℝ) + 1 := by linarith
        exact (div_lt_iff₀ (lt_min hδ hu)).mp h1 |> fun h => by linarith
      obtain ⟨q1, hq1⟩ := Set.mem_iUnion.mp (Set.mem_iInter.mp hm k)
      obtain ⟨q2, ⟨⟨hq1a, hq1b⟩, ⟨hq2a, hq2b⟩, hgt⟩⟩ := Set.mem_iUnion.mp hq1
      have hq1_pos : (0 : ℝ) ≤ (q1 : ℝ) := by linarith [hk_lt.trans_le (min_le_right δ u)]
      have hq2_pos : (0 : ℝ) ≤ (q2 : ℝ) := by linarith [hk_lt.trans_le (min_le_right δ u)]
      have hr1 : (HalfLineCadlag.rationalTime q1 : ℝ) = (q1 : ℝ) :=
        max_eq_right hq1_pos
      have hr2 : (HalfLineCadlag.rationalTime q2 : ℝ) = (q2 : ℝ) :=
        max_eq_right hq2_pos
      have hd1 : dist (HalfLineCadlag.rationalTime q1) u.toNNReal < δ := by
        change |(HalfLineCadlag.rationalTime q1 : ℝ) - (u.toNNReal : ℝ)| < δ
        rw [hr1, hu_coe, abs_lt]
        have := hk_lt.trans_le (min_le_left δ u)
        constructor <;> linarith
      have hd2 : dist (HalfLineCadlag.rationalTime q2) u.toNNReal < δ := by
        change |(HalfLineCadlag.rationalTime q2 : ℝ) - (u.toNNReal : ℝ)| < δ
        rw [hr2, hu_coe, abs_lt]
        have := hk_lt.trans_le (min_le_left δ u)
        constructor <;> linarith
      have hp1 := hδ_prop hd1
      have hp2 := hδ_prop hd2
      rw [Real.dist_eq] at hp1 hp2
      have htri := abs_sub_le (p.val (HalfLineCadlag.rationalTime q1)) (p.val u.toNNReal)
        (p.val (HalfLineCadlag.rationalTime q2))
      rw [abs_sub_comm (p.val u.toNNReal)] at htri
      have hhalf : 1 / (2 * ((m : ℝ) + 1)) + 1 / (2 * ((m : ℝ) + 1)) = 1 / ((m : ℝ) + 1) := by
        field_simp; ring
      linarith
    · intro hnot
      refine ⟨?_, Set.mem_univ p, hu⟩
      by_contra hnotJ
      apply hnot
      rw [Metric.continuousAt_iff]
      intro ε hε
      obtain ⟨m, hm⟩ := exists_nat_gt (2 / ε)
      have hm_lt : 1 / ((m : ℝ) + 1) < ε / 2 := by
        rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
        have h1 : 2 / ε < (m : ℝ) + 1 := by linarith
        have := (div_lt_iff₀ hε).mp h1
        linarith
      have hnot_m : (p, u) ∉ ⋂ k : ℕ, osc m k := fun h => hnotJ (Set.mem_iUnion.mpr ⟨m, h⟩)
      obtain ⟨k, hk⟩ := Classical.not_forall.mp (by simpa only [Set.mem_iInter] using hnot_m)
      refine ⟨1 / (2 * ((k : ℝ) + 1)), by positivity, fun v hv => ?_⟩
      change |(v : ℝ) - (u.toNNReal : ℝ)| < 1 / (2 * ((k : ℝ) + 1)) at hv
      rw [hu_coe] at hv
      have hbound_rat (q1 q2 : ℚ)
          (h1a : u - 1 / ((k : ℝ) + 1) < q1) (h1b : (q1 : ℝ) < u + 1 / ((k : ℝ) + 1))
          (h2a : u - 1 / ((k : ℝ) + 1) < q2) (h2b : (q2 : ℝ) < u + 1 / ((k : ℝ) + 1)) :
          |p.val (HalfLineCadlag.rationalTime q1) - p.val (HalfLineCadlag.rationalTime q2)| ≤
            1 / ((m : ℝ) + 1) := by
        by_contra hgt
        exact hk (Set.mem_iUnion.mpr ⟨q1, Set.mem_iUnion.mpr
          ⟨q2, ⟨h1a, h1b⟩, ⟨h2a, h2b⟩, not_le.mp hgt⟩⟩)
      obtain ⟨q1, hq1⟩ := rationals_tendsto_from_right v
      obtain ⟨q2, hq2⟩ := rationals_tendsto_from_right u.toNNReal
      have hl1 : Tendsto (fun j => p.val (HalfLineCadlag.rationalTime (q1 j))) atTop
          (𝓝 (p.val v)) := (p.property.isRightContinuous v).tendsto.comp hq1
      have hl2 : Tendsto (fun j => p.val (HalfLineCadlag.rationalTime (q2 j))) atTop
          (𝓝 (p.val u.toNNReal)) := (p.property.isRightContinuous u.toNNReal).tendsto.comp hq2
      have hv_lt := abs_lt.mp hv
      have hhalf_k : 1 / (2 * ((k : ℝ) + 1)) < 1 / ((k : ℝ) + 1) := by
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]
        linarith
      have hev1 : ∀ᶠ j in atTop,
          u - 1 / ((k : ℝ) + 1) < (q1 j : ℝ) ∧ (q1 j : ℝ) < u + 1 / ((k : ℝ) + 1) := by
        have hq1' := NNReal.continuous_coe.continuousAt.tendsto.comp
          (hq1.mono_right nhdsWithin_le_nhds)
        have hgt1 : ∀ᶠ j in atTop, v < HalfLineCadlag.rationalTime (q1 j) :=
          hq1.eventually self_mem_nhdsWithin
        have hup1 : ∀ᶠ j in atTop,
            (HalfLineCadlag.rationalTime (q1 j) : ℝ) < u + 1 / ((k : ℝ) + 1) :=
          hq1'.eventually (Iio_mem_nhds (by linarith))
        filter_upwards [hgt1, hup1] with j hj1 hj2
        have hqj_pos : (0 : ℝ) < (q1 j : ℝ) := by
          by_contra hle
          have h0 : (HalfLineCadlag.rationalTime (q1 j) : ℝ) = 0 :=
            max_eq_left (not_lt.mp hle)
          have : (0 : ℝ) < (HalfLineCadlag.rationalTime (q1 j) : ℝ) := lt_of_le_of_lt v.2 hj1
          linarith
        have hcoe : (HalfLineCadlag.rationalTime (q1 j) : ℝ) = (q1 j : ℝ) :=
          max_eq_right hqj_pos.le
        rw [hcoe] at hj2
        have hv_lt1 : (v : ℝ) < (q1 j : ℝ) := by rw [← hcoe]; exact hj1
        exact ⟨by linarith, hj2⟩
      have hev2 : ∀ᶠ j in atTop,
          u - 1 / ((k : ℝ) + 1) < (q2 j : ℝ) ∧ (q2 j : ℝ) < u + 1 / ((k : ℝ) + 1) := by
        have hq2' := NNReal.continuous_coe.continuousAt.tendsto.comp
          (hq2.mono_right nhdsWithin_le_nhds)
        have hgt2 : ∀ᶠ j in atTop, u.toNNReal < HalfLineCadlag.rationalTime (q2 j) :=
          hq2.eventually self_mem_nhdsWithin
        have hup2 : ∀ᶠ j in atTop,
            (HalfLineCadlag.rationalTime (q2 j) : ℝ) < u + 1 / ((k : ℝ) + 1) :=
          hq2'.eventually (Iio_mem_nhds (by rw [hu_coe]; linarith))
        filter_upwards [hgt2, hup2] with j hj1 hj2
        have hqj_pos : (0 : ℝ) < (q2 j : ℝ) := by
          by_contra hle
          have h0 : (HalfLineCadlag.rationalTime (q2 j) : ℝ) = 0 :=
            max_eq_left (not_lt.mp hle)
          have : (0 : ℝ) < (HalfLineCadlag.rationalTime (q2 j) : ℝ) :=
            lt_of_le_of_lt u.toNNReal.2 hj1
          linarith
        have hcoe : (HalfLineCadlag.rationalTime (q2 j) : ℝ) = (q2 j : ℝ) :=
          max_eq_right hqj_pos.le
        rw [hcoe] at hj2
        have hu_lt2 : u < (q2 j : ℝ) := by rw [← hcoe, ← hu_coe]; exact hj1
        exact ⟨by linarith, hj2⟩
      have hle_lim : |p.val v - p.val u.toNNReal| ≤ 1 / ((m : ℝ) + 1) := by
        refine le_of_tendsto (hl1.sub hl2).abs ?_
        filter_upwards [hev1, hev2] with j ⟨h1a, h1b⟩ ⟨h2a, h2b⟩
        exact hbound_rat (q1 j) (q2 j) h1a h1b h2a h2b
      rw [Real.dist_eq]
      linarith
  have hprod_zero : ((W : Measure (HalfLineCadlag ℝ)).prod volume) J = 0 := by
    rw [Measure.prod_apply hJ_meas]
    have hzero (p : HalfLineCadlag ℝ) : volume (Prod.mk p ⁻¹' J) = 0 := by
      have hsub : Prod.mk p ⁻¹' J ⊆
          (fun t : ℝ≥0 => (t : ℝ)) '' {t : ℝ≥0 | ¬ ContinuousAt p.val t} := by
        intro u hu
        have hu0 : 0 < u := hu.2.2
        refine ⟨u.toNNReal, (hJ_iff p u hu0).mp hu, Real.coe_toNNReal _ hu0.le⟩
      exact ((countable_not_continuousAt_of_rightContinuous
        p.property.isRightContinuous).image _).mono hsub |>.measure_zero _
    simp_rw [hzero]
    simp
  have hswap_zero : (volume.prod (W : Measure (HalfLineCadlag ℝ))) (Prod.swap ⁻¹' J) = 0 := by
    rw [← Measure.map_apply measurable_swap hJ_meas, Measure.prod_swap, hprod_zero]
  rw [Measure.prod_apply (measurable_swap hJ_meas),
    lintegral_eq_zero_iff (measurable_measure_prodMk_left (measurable_swap hJ_meas))]
    at hswap_zero
  have hae_vol : ∀ᵐ u : ℝ ∂volume.restrict (Set.Ioi (0 : ℝ)),
      (W : Measure (HalfLineCadlag ℝ)) (Prod.mk u ⁻¹' (Prod.swap ⁻¹' J)) = 0 :=
    ae_restrict_of_ae hswap_zero
  filter_upwards [hae_vol, ae_restrict_mem measurableSet_Ioi] with u huW hu0
  rw [ae_iff]
  have hsub : {p : HalfLineCadlag ℝ | ¬ ContinuousAt p.val u.toNNReal} ⊆
      Prod.mk u ⁻¹' (Prod.swap ⁻¹' J) := fun p hp => (hJ_iff p u hu0).mpr hp
  exact le_antisymm ((measure_mono hsub).trans huW.le) bot_le

/-- Step-function Riemann-sum approximation for the exact integral of a grid càdlàg path. -/
private theorem abs_intervalIntegral_grid_sub_sum_le
    {g : ℕ → ℝ} {L c : ℝ} (hL : 0 ≤ L) (hc : 0 < c) (hg : ∀ k, |g k| ≤ L)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    |(∫ u in s..t, g ⌊u / c⌋₊) -
      c * ∑ l ∈ Finset.Ico ⌊s / c⌋₊ ⌊t / c⌋₊, g l| ≤ 2 * L * c := by
  have hgrid_int (a b : ℝ) : IntervalIntegrable (fun u : ℝ => g ⌊u / c⌋₊) volume a b := by
    refine IntervalIntegrable.mono_fun' (intervalIntegrable_const (c := L)) ?_
      (Eventually.of_forall fun u => by dsimp only; rw [Real.norm_eq_abs]; exact hg _)
    exact ((Measurable.of_discrete (f := g)).comp
      (Nat.measurable_floor.comp (measurable_id.div_const c))).aestronglyMeasurable
  have hcell (l : ℕ) : ∫ u in ((l : ℝ) * c)..(((l + 1 : ℕ) : ℝ) * c), g ⌊u / c⌋₊ = c * g l := by
    have hle : (l : ℝ) * c ≤ ((l + 1 : ℕ) : ℝ) * c := by push_cast; nlinarith
    rw [intervalIntegral.integral_of_le hle]
    have hae : (fun u : ℝ => g ⌊u / c⌋₊) =ᵐ[volume.restrict (Set.Ioc ((l : ℝ) * c)
        (((l + 1 : ℕ) : ℝ) * c))] fun _ => g l := by
      have hlt_ae : ∀ᵐ u : ℝ ∂volume.restrict (Set.Ioc ((l : ℝ) * c) (((l + 1 : ℕ) : ℝ) * c)),
          u ≠ ((l + 1 : ℕ) : ℝ) * c := by
        rw [ae_iff]; simp only [not_not]
        exact (Set.countable_singleton _).measure_zero _
      filter_upwards [ae_restrict_mem measurableSet_Ioc, hlt_ae] with u hu hne
      have hu0 : 0 ≤ u := le_trans (mul_nonneg (Nat.cast_nonneg l) hc.le) hu.1.le
      have h1 : (l : ℝ) ≤ u / c := (le_div_iff₀ hc).mpr hu.1.le
      have h2 : u / c < (l : ℝ) + 1 := by
        rw [div_lt_iff₀ hc]
        have : u < ((l + 1 : ℕ) : ℝ) * c := lt_of_le_of_ne hu.2 hne
        push_cast at this; linarith
      rw [(Nat.floor_eq_iff (div_nonneg hu0 hc.le)).mpr ⟨h1, h2⟩]
    rw [integral_congr_ae hae, setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
      ENNReal.toReal_ofReal (by linarith)]
    push_cast
    ring
  have hsum_cells (k m : ℕ) (hkm : k ≤ m) :
      ∫ u in ((k : ℝ) * c)..((m : ℝ) * c), g ⌊u / c⌋₊ =
        c * ∑ l ∈ Finset.Ico k m, g l := by
    induction m, hkm using Nat.le_induction with
    | base => simp
    | succ m hkm ih =>
      rw [Finset.sum_Ico_succ_top hkm, mul_add, ← ih, ← hcell m,
        intervalIntegral.integral_add_adjacent_intervals (hgrid_int _ _) (hgrid_int _ _)]
  have hk_le_m : ⌊s / c⌋₊ ≤ ⌊t / c⌋₊ :=
    Nat.floor_mono (div_le_div_of_nonneg_right hst hc.le)
  have hs_lo : (⌊s / c⌋₊ : ℝ) * c ≤ s := (le_div_iff₀ hc).mp (Nat.floor_le (by positivity))
  have hs_hi : s < ((⌊s / c⌋₊ : ℝ) + 1) * c := (div_lt_iff₀ hc).mp (Nat.lt_floor_add_one (s / c))
  have ht_lo : (⌊t / c⌋₊ : ℝ) * c ≤ t :=
    (le_div_iff₀ hc).mp (Nat.floor_le (div_nonneg (hs.trans hst) hc.le))
  have ht_hi : t < ((⌊t / c⌋₊ : ℝ) + 1) * c := (div_lt_iff₀ hc).mp (Nat.lt_floor_add_one (t / c))
  have h1 := intervalIntegral.integral_add_adjacent_intervals
    (hgrid_int ((⌊s / c⌋₊ : ℝ) * c) s) (hgrid_int s t)
  have h2 := intervalIntegral.integral_add_adjacent_intervals
    (hgrid_int ((⌊s / c⌋₊ : ℝ) * c) ((⌊t / c⌋₊ : ℝ) * c))
    (hgrid_int ((⌊t / c⌋₊ : ℝ) * c) t)
  have hdiff_eq : (∫ u in s..t, g ⌊u / c⌋₊) - c * ∑ l ∈ Finset.Ico ⌊s / c⌋₊ ⌊t / c⌋₊, g l =
      (∫ u in ((⌊t / c⌋₊ : ℝ) * c)..t, g ⌊u / c⌋₊) -
        (∫ u in ((⌊s / c⌋₊ : ℝ) * c)..s, g ⌊u / c⌋₊) := by
    rw [← hsum_cells ⌊s / c⌋₊ ⌊t / c⌋₊ hk_le_m]
    linarith
  rw [hdiff_eq]
  have hb1 : |∫ u in ((⌊t / c⌋₊ : ℝ) * c)..t, g ⌊u / c⌋₊| ≤ L * c := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (⌊t / c⌋₊ : ℝ) * c)
      (b := t) (C := L) (f := fun u => g ⌊u / c⌋₊) (fun u _ => by rw [Real.norm_eq_abs]; exact hg _)
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht_lo)] at h
    exact h.trans (mul_le_mul_of_nonneg_left (by linarith) hL)
  have hb2 : |∫ u in ((⌊s / c⌋₊ : ℝ) * c)..s, g ⌊u / c⌋₊| ≤ L * c := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (⌊s / c⌋₊ : ℝ) * c)
      (b := s) (C := L) (f := fun u => g ⌊u / c⌋₊) (fun u _ => by rw [Real.norm_eq_abs]; exact hg _)
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hs_lo)] at h
    exact h.trans (mul_le_mul_of_nonneg_left (by linarith) hL)
  have := abs_sub (∫ u in ((⌊t / c⌋₊ : ℝ) * c)..t, g ⌊u / c⌋₊)
    (∫ u in ((⌊s / c⌋₊ : ℝ) * c)..s, g ⌊u / c⌋₊)
  linarith

/-- Any half-line Skorokhod `J₁` subsequential limit of `[0, 1]`-valued discrete Markov chains
whose polynomial generators converge uniformly to `selectedXiFVPolyGen Ξ s` solves the
`selectedXiFVPolyGen Ξ s` martingale problem.

Source: ethier_kurtz1986, ch. 4, Thm 8.2; gonzalez_casanova_spano2018, Prop. 3.4. -/
theorem isSelectedXiFVMartingaleLaw_of_subseq_limit
    {Ξ : Measure RankedMass} [IsFiniteMeasure Ξ]
    {sRate : ℕ → ℝ} (hs0 : sRate 0 = 0) (hs_nn : ∀ k, 0 ≤ sRate k)
    (hs_sum : Summable fun k : ℕ => (k : ℝ) * sRate k)
    {S : ℕ → Type*} [∀ m, Fintype (S m)] [∀ m, DecidableEq (S m)]
    [∀ m, MeasurableSpace (S m)] [∀ m, DiscreteMeasurableSpace (S m)]
    (C : ∀ m, FinChain (S m)) (x0 : ∀ m, S m) (y : ∀ m, S m → ℝ)
    (hy01 : ∀ m z, y m z ∈ Set.Icc (0 : ℝ) 1)
    (c : ℕ → ℝ) (hc_pos : ∀ m, 0 < c m) (hc_zero : Tendsto c atTop (𝓝 0))
    {x : ℝ} (hx0 : Tendsto (fun m => y m (x0 m)) atTop (𝓝 x))
    (hgen : ∀ p : ℝ[X], ∀ ε > 0, ∀ᶠ m in atTop, ∀ z : S m,
      |((C m).expect (fun w => p.eval (y m w)) z - p.eval (y m z)) / c m -
        selectedXiFVPolyGen Ξ sRate p (y m z)| ≤ ε)
    {k : ℕ → ℕ} (hk : Tendsto k atTop atTop)
    {W : ProbabilityMeasure (HalfLineCadlag ℝ)}
    (hlim : Tendsto (fun j =>
      observedGridProbLaw (C (k j)) (hc_pos (k j)) (x0 (k j)) (y (k j)))
      atTop (𝓝 W)) :
    IsSelectedXiFVMartingaleLaw Ξ sRate x (W : Measure (HalfLineCadlag ℝ)) := by
  let P_seq : ℕ → ProbabilityMeasure (HalfLineCadlag ℝ) := fun m =>
    observedGridProbLaw (C m) (hc_pos m) (x0 m) (y m)
  -- 1. Support in `[0, 1]`
  have hmem : ∀ᵐ p ∂(W : Measure (HalfLineCadlag ℝ)), ∀ t : ℝ≥0, p.val t ∈ Set.Icc (0 : ℝ) 1 := by
    let K01 : Set (HalfLineCadlag ℝ) := {p | ∀ t : ℝ≥0, p.val t ∈ Set.Icc (0 : ℝ) 1}
    have hP_one (m : ℕ) : (P_seq m : Measure (HalfLineCadlag ℝ)) K01 = 1 := by
      have hg : Measurable (fun ω : ℕ → S m =>
          HalfLineCadlag.grid (hc_pos m) (fun l => y m (ω l))) :=
        FinChain.measurable_observed_grid_borel (hc_pos m) (y m)
      change ((C m).pathLaw (x0 m)).map
        (fun ω => HalfLineCadlag.grid (hc_pos m) (fun l => y m (ω l))) K01 = 1
      rw [Measure.map_apply hg isClosed_unitPaths.measurableSet]
      have huniv : (fun ω : ℕ → S m =>
          HalfLineCadlag.grid (hc_pos m) (fun l => y m (ω l))) ⁻¹' K01 = Set.univ := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_univ, iff_true, K01, Set.mem_ofPred_eq]
        intro t
        exact hy01 m _
      rw [huniv, measure_univ]
    have hge : 1 ≤ (W : Measure (HalfLineCadlag ℝ)) K01 := by
      have hsup := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hlim isClosed_unitPaths
      have h1 : (fun j => ((observedGridProbLaw (C (k j)) (hc_pos (k j)) (x0 (k j)) (y (k j)) :
          ProbabilityMeasure (HalfLineCadlag ℝ)) : Measure (HalfLineCadlag ℝ)) K01) =
          fun _ => (1 : ℝ≥0∞) := funext fun j => hP_one (k j)
      change Filter.limsup (fun j => ((observedGridProbLaw (C (k j)) (hc_pos (k j)) (x0 (k j))
        (y (k j)) : ProbabilityMeasure (HalfLineCadlag ℝ)) : Measure (HalfLineCadlag ℝ)) K01)
        atTop ≤ (W : Measure (HalfLineCadlag ℝ)) K01 at hsup
      rw [h1, limsup_const] at hsup
      exact hsup
    have hW1 : (W : Measure (HalfLineCadlag ℝ)) K01 = 1 :=
      le_antisymm (prob_le_one) hge
    rw [ae_iff]
    have hcompl := prob_compl_eq_one_sub (μ := (W : Measure (HalfLineCadlag ℝ)))
      isClosed_unitPaths.measurableSet
    rw [hW1, tsub_self] at hcompl
    exact hcompl
  -- 2. Starting point `p 0 = x` a.s.
  have hstart : ∀ᵐ p ∂(W : Measure (HalfLineCadlag ℝ)), p.val 0 = x := by
    have hev0_cont : Continuous (fun p : HalfLineCadlag ℝ => p.val 0) := by
      have h := continuous_averagedHalfLine_eval_zero (E := ℝ)
      rwa [← averagedLogHalfLineUniformity_topology] at h
    have hmap_lim := tendsto_probabilityMeasure_map_of_ae_continuousAt hlim hev0_cont.measurable
      (Eventually.of_forall fun _ => hev0_cont.continuousAt)
    let diracP : ℝ → ProbabilityMeasure ℝ := fun a => ⟨Measure.dirac a, inferInstance⟩
    have hP_dirac (m : ℕ) : (P_seq m).map (fun p : HalfLineCadlag ℝ => p.val 0) =
        diracP (y m (x0 m)) := by
      apply ProbabilityMeasure.toMeasure_injective
      rw [ProbabilityMeasure.toMeasure_map]
      change (((C m).pathLaw (x0 m)).map
        (fun ω => HalfLineCadlag.grid (hc_pos m) (fun l => y m (ω l)))).map
        (fun p : HalfLineCadlag ℝ => p.val 0) = Measure.dirac (y m (x0 m))
      have hg := FinChain.measurable_observed_grid_borel (hc_pos m) (y m)
      rw [Measure.map_map hev0_cont.measurable hg]
      have hae : (fun ω : ℕ → S m =>
          (HalfLineCadlag.grid (hc_pos m) (fun l => y m (ω l))).val 0) =ᵐ[
          (C m).pathLaw (x0 m)] fun _ => y m (x0 m) := by
        filter_upwards [(C m).ae_eval_zero (x0 m)] with ω hω
        change y m (ω ⌊(0 : ℝ) / c m⌋₊) = y m (x0 m)
        rw [zero_div, Nat.floor_zero, hω]
      change Measure.map (fun ω => (HalfLineCadlag.grid (hc_pos m) (fun l => y m (ω l))).val 0)
        ((C m).pathLaw (x0 m)) = Measure.dirac (y m (x0 m))
      rw [Measure.map_congr hae, Measure.map_const, measure_univ, one_smul]
    have hdirac_lim : Tendsto (fun j => diracP (y (k j) (x0 (k j)))) atTop (𝓝 (diracP x)) := by
      rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
      intro f
      simp only [diracP, ProbabilityMeasure.coe_mk, integral_dirac]
      exact f.continuous.continuousAt.tendsto.comp (hx0.comp hk)
    have hmap_dirac : Tendsto (fun j => diracP (y (k j) (x0 (k j)))) atTop
        (𝓝 (W.map fun p : HalfLineCadlag ℝ => p.val 0)) := by
      refine hmap_lim.congr fun j => ?_
      exact hP_dirac (k j)
    have heq_law : W.map (fun p : HalfLineCadlag ℝ => p.val 0) = diracP x :=
      tendsto_nhds_unique hmap_dirac hdirac_lim
    have hmeas_eq : ((W : Measure (HalfLineCadlag ℝ)).map (fun p => p.val 0)) {x} = 1 := by
      have h := congrArg (fun ν : ProbabilityMeasure ℝ => (ν : Measure ℝ) {x}) heq_law
      rw [ProbabilityMeasure.toMeasure_map] at h
      simpa only [diracP, ProbabilityMeasure.coe_mk,
        Measure.dirac_apply' _ (measurableSet_singleton x),
        Set.indicator_of_mem (Set.mem_singleton x), Pi.one_apply] using h
    rw [Measure.map_apply hev0_cont.measurable (measurableSet_singleton x)] at hmeas_eq
    rw [ae_iff]
    have hset : {p : HalfLineCadlag ℝ | ¬ p.val 0 = x} =
        ((fun p : HalfLineCadlag ℝ => p.val 0) ⁻¹' {x})ᶜ := by ext p; simp
    rw [hset, prob_compl_eq_one_sub (hev0_cont.measurable (measurableSet_singleton x)), hmeas_eq,
      tsub_self]
  -- 3. Full-measure continuity-time set `G`
  let G : Set ℝ≥0 := {t : ℝ≥0 | ∀ᵐ p ∂(W : Measure (HalfLineCadlag ℝ)),
    ContinuousAt (fun q : HalfLineCadlag ℝ => q.val t) p}
  have hG_zero : (0 : ℝ≥0) ∈ G := by
    have h : Continuous (fun q : HalfLineCadlag ℝ => q.val 0) := by
      have h0 := continuous_averagedHalfLine_eval_zero (E := ℝ)
      rwa [← averagedLogHalfLineUniformity_topology] at h0
    change ∀ᵐ p ∂(W : Measure (HalfLineCadlag ℝ)),
      ContinuousAt (fun q : HalfLineCadlag ℝ => q.val 0) p
    exact Eventually.of_forall fun _ => h.continuousAt
  have hG_ae : ∀ᵐ u : ℝ ∂volume.restrict (Set.Ioi (0 : ℝ)), u.toNNReal ∈ G := by
    filter_upwards [ae_full_continuity_times W, ae_restrict_mem measurableSet_Ioi] with u hu hu0
    filter_upwards [hu] with p hp
    have hu_eq : u.toNNReal = ⟨u, hu0.le⟩ := Subtype.ext (Real.coe_toNNReal _ hu0.le)
    rw [hu_eq] at hp ⊢
    have h := continuousAt_averagedHalfLine_eval (s := u) hu0 hp
    rwa [← averagedLogHalfLineUniformity_topology] at h
  have hG_right (t : ℝ≥0) {δ : ℝ} (hδ : 0 < δ) :
      ∃ u ∈ G, t < u ∧ (u : ℝ) < (t : ℝ) + δ := by
    have hpos : volume.restrict (Set.Ioi (0 : ℝ)) (Set.Ioo (t : ℝ) ((t : ℝ) + δ)) ≠ 0 := by
      have hinter : Set.Ioo (t : ℝ) ((t : ℝ) + δ) ∩ Set.Ioi (0 : ℝ) =
          Set.Ioo (t : ℝ) ((t : ℝ) + δ) :=
        Set.inter_eq_left.mpr fun u hu => lt_of_le_of_lt t.2 hu.1
      rw [Measure.restrict_apply measurableSet_Ioo, hinter, Real.volume_Ioo]
      exact (ENNReal.ofReal_pos.mpr (by linarith)).ne'
    have hex : ∃ u ∈ Set.Ioo (t : ℝ) ((t : ℝ) + δ), u.toNNReal ∈ G := by
      by_contra! hnone
      have hsub : Set.Ioo (t : ℝ) ((t : ℝ) + δ) ⊆ {u : ℝ | u.toNNReal ∉ G} := hnone
      exact hpos (measure_mono_null hsub (ae_iff.mp hG_ae))
    obtain ⟨u, ⟨hu1, hu2⟩, huG⟩ := hex
    refine ⟨u.toNNReal, huG, ?_, ?_⟩
    · rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ (t.2.trans hu1.le)]; exact hu1
    · rw [Real.coe_toNNReal _ (t.2.trans hu1.le)]; exact hu2
  -- 4. Martingale identity on `G`
  have hmart_G (q : ℝ[X]) (s t : ℝ≥0) (hst : s ≤ t) (hsG : s ∈ G) (htG : t ∈ G)
      (nH : ℕ) (r : Fin nH → ℝ≥0) (hr : ∀ j, r j ≤ s) (hrG : ∀ j, r j ∈ G)
      (h : (Fin nH → ℝ) →ᵇ ℝ) :
      ∫ p, (q.eval (clampUnit (p.val t)) - q.eval (clampUnit (p.val s)) -
          ∫ u in (s : ℝ)..(t : ℝ),
            selectedXiFVPolyGen Ξ sRate q (clampUnit (p.val u.toNNReal))) *
        h (fun j => p.val (r j)) ∂(W : Measure (HalfLineCadlag ℝ)) = 0 := by
    have hq_cont : Continuous (fun y : ℝ => q.eval (clampUnit y)) :=
      q.continuous.comp continuous_clampUnit
    have hLq_cont : Continuous (fun y : ℝ => selectedXiFVPolyGen Ξ sRate q (clampUnit y)) := by
      unfold selectedXiFVPolyGen
      simp_rw [Polynomial.sum_def]
      exact continuous_finsetSum _ fun n _ => continuous_const.mul
        (continuous_selectedXiFVMonomialGen_clampUnit Ξ hs0 hs_nn hs_sum n)
    have hLq_bnd : ∃ L : ℝ, 0 ≤ L ∧ ∀ y : ℝ,
        |selectedXiFVPolyGen Ξ sRate q (clampUnit y)| ≤ L := by
      let L : ℝ := ∑ n ∈ q.support, |q.coeff n| *
        (((n + 1 : ℕ) : ℝ) * (n.choose 2 : ℝ) * Ξ.real Set.univ +
          2 * (n : ℝ) * (∑' m, sRate m))
      refine ⟨L, Finset.sum_nonneg fun n _ => mul_nonneg (abs_nonneg _)
        (add_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
          measureReal_nonneg) (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
          (tsum_nonneg hs_nn))), fun y => ?_⟩
      unfold selectedXiFVPolyGen
      rw [Polynomial.sum_def]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n _ => ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left
        (abs_selectedXiFVMonomialGen_le Ξ hs0 hs_nn hs_sum n (clampUnit_mem y)) (abs_nonneg _)
    obtain ⟨L, hL0, hL_bnd⟩ := hLq_bnd
    have hq_bnd : ∃ Bq : ℝ, 0 ≤ Bq ∧ ∀ y : ℝ, |q.eval (clampUnit y)| ≤ Bq := by
      obtain ⟨Bq, hBq⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (q.continuous.continuousOn (s := Set.Icc (0 : ℝ) 1))
      refine ⟨max 0 Bq, le_max_left _ _, fun y => ?_⟩
      exact (Real.norm_eq_abs _ ▸ hBq (clampUnit y) (clampUnit_mem y)).trans (le_max_right _ _)
    obtain ⟨Bq, hBq0, hBq_bnd⟩ := hq_bnd
    let Φ : HalfLineCadlag ℝ → ℝ := fun p =>
      (q.eval (clampUnit (p.val t)) - q.eval (clampUnit (p.val s)) -
        ∫ u in (s : ℝ)..(t : ℝ),
          selectedXiFVPolyGen Ξ sRate q (clampUnit (p.val u.toNNReal))) *
      h (fun j => p.val (r j))
    let MΦ : ℝ := (2 * Bq + L * ((t : ℝ) - (s : ℝ))) * ‖h‖
    have hMΦ0 : 0 ≤ MΦ := mul_nonneg (add_nonneg (by positivity)
      (mul_nonneg hL0 (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst)))) (norm_nonneg h)
    have hΦ_bnd (p : HalfLineCadlag ℝ) : |Φ p| ≤ MΦ := by
      dsimp only [Φ]
      rw [abs_mul]
      have h1 : |q.eval (clampUnit (p.val t)) - q.eval (clampUnit (p.val s))| ≤ 2 * Bq := by
        have := abs_sub (q.eval (clampUnit (p.val t))) (q.eval (clampUnit (p.val s)))
        linarith [hBq_bnd (p.val t), hBq_bnd (p.val s)]
      have h2 : |∫ u in (s : ℝ)..(t : ℝ),
          selectedXiFVPolyGen Ξ sRate q (clampUnit (p.val u.toNNReal))| ≤
          L * ((t : ℝ) - (s : ℝ)) := by
        have hi := intervalIntegral.norm_integral_le_of_norm_le_const (a := (s : ℝ)) (b := (t : ℝ))
          (C := L) (f := fun u => selectedXiFVPolyGen Ξ sRate q (clampUnit (p.val u.toNNReal)))
          (fun u _ => by rw [Real.norm_eq_abs]; exact hL_bnd _)
        rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst))] at hi
        exact hi
      have h3 : |q.eval (clampUnit (p.val t)) - q.eval (clampUnit (p.val s)) -
          ∫ u in (s : ℝ)..(t : ℝ),
            selectedXiFVPolyGen Ξ sRate q (clampUnit (p.val u.toNNReal))| ≤
          2 * Bq + L * ((t : ℝ) - (s : ℝ)) := by
        have := abs_sub (q.eval (clampUnit (p.val t)) - q.eval (clampUnit (p.val s)))
          (∫ u in (s : ℝ)..(t : ℝ),
            selectedXiFVPolyGen Ξ sRate q (clampUnit (p.val u.toNNReal)))
        linarith
      have h4 : |h (fun j => p.val (r j))| ≤ ‖h‖ := by
        rw [← Real.norm_eq_abs]; exact h.norm_coe_le_norm _
      exact mul_le_mul h3 h4 (abs_nonneg _) (add_nonneg (by positivity)
        (mul_nonneg hL0 (sub_nonneg.mpr hst)))
    have hint_cont : Continuous (fun p : HalfLineCadlag ℝ =>
        ∫ u in (s : ℝ)..(t : ℝ),
          selectedXiFVPolyGen Ξ sRate q (clampUnit (p.val u.toNNReal))) :=
      continuous_timeIntegral_halfLineCadlag hLq_cont hL_bnd s t hst
    have hΦ_meas : Measurable Φ := by
      have hm_ev (v : ℝ≥0) : Measurable (fun p : HalfLineCadlag ℝ => p.val v) :=
        measurable_eval_from_averagedHalfLineBorel v
      exact (((hq_cont.measurable.comp (hm_ev t)).sub (hq_cont.measurable.comp (hm_ev s))).sub
        hint_cont.measurable).mul (h.continuous.measurable.comp (Measurable.of_eval fun j =>
        hm_ev (r j)))
    have hΦ_ae_cont : ∀ᵐ p ∂(W : Measure (HalfLineCadlag ℝ)), ContinuousAt Φ p := by
      have hr_all : ∀ᵐ p ∂(W : Measure (HalfLineCadlag ℝ)),
          ∀ j : Fin nH, ContinuousAt (fun q : HalfLineCadlag ℝ => q.val (r j)) p :=
        ae_all_iff.mpr hrG
      filter_upwards [hsG, htG, hr_all] with p hps hpt hpr
      have hc1 : ContinuousAt (fun p => q.eval (clampUnit (p.val t))) p :=
        hq_cont.continuousAt.comp hpt
      have hc2 : ContinuousAt (fun p => q.eval (clampUnit (p.val s))) p :=
        hq_cont.continuousAt.comp hps
      have hc3 : ContinuousAt (fun p => h (fun j => p.val (r j))) p :=
        h.continuous.continuousAt.comp (continuousAt_pi.mpr hpr)
      exact ((hc1.sub hc2).sub hint_cont.continuousAt).mul hc3
    -- Weak convergence gives `∫ Φ dP_{k j} → ∫ Φ dW`
    have hlim_int : Tendsto (fun j => ∫ p, Φ p ∂(P_seq (k j) : Measure (HalfLineCadlag ℝ)))
        atTop (𝓝 (∫ p, Φ p ∂(W : Measure (HalfLineCadlag ℝ)))) := by
      have hmap := tendsto_probabilityMeasure_map_of_ae_continuousAt hlim hΦ_meas hΦ_ae_cont
      let trunc : ℝ →ᵇ ℝ :=
        BoundedContinuousFunction.mkOfBound
          ⟨fun z => max (-MΦ) (min z MΦ),
            continuous_const.max (continuous_id.min continuous_const)⟩
          (2 * MΦ) (fun z₁ z₂ => by
            rw [Real.dist_eq]
            change |max (-MΦ) (min z₁ MΦ) - max (-MΦ) (min z₂ MΦ)| ≤ 2 * MΦ
            have hb (z : ℝ) : |max (-MΦ) (min z MΦ)| ≤ MΦ := by
              rw [abs_le]
              exact ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
            have := abs_sub (max (-MΦ) (min z₁ MΦ)) (max (-MΦ) (min z₂ MΦ))
            linarith [hb z₁, hb z₂])
      have htrunc_eq (p : HalfLineCadlag ℝ) : trunc (Φ p) = Φ p := by
        change max (-MΦ) (min (Φ p) MΦ) = Φ p
        have hb := abs_le.mp (hΦ_bnd p)
        rw [min_eq_left hb.2, max_eq_right hb.1]
      have hint_lim := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hmap) trunc
      have heval_map (ν : ProbabilityMeasure (HalfLineCadlag ℝ)) :
          ∫ z, trunc z ∂(ν.map Φ : Measure ℝ) = ∫ p, Φ p ∂(ν : Measure (HalfLineCadlag ℝ)) := by
        rw [ProbabilityMeasure.toMeasure_map,
          integral_map hΦ_meas.aemeasurable trunc.continuous.aestronglyMeasurable]
        exact integral_congr_ae (Eventually.of_forall htrunc_eq)
      simpa only [heval_map] using hint_lim
    -- Discrete Dynkin gives `∫ Φ dP_m → 0`
    have hdisc_zero : Tendsto (fun m => ∫ p, Φ p ∂(P_seq m : Measure (HalfLineCadlag ℝ)))
        atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      let nh : ℝ := ‖h‖ + 1
      have hnh : 0 < nh := by dsimp only [nh]; linarith [norm_nonneg h]
      let Tlen : ℝ := (t : ℝ) - (s : ℝ) + 1
      have hTlen : 0 < Tlen := by dsimp only [Tlen]; linarith [show (s : ℝ) ≤ (t : ℝ) from hst]
      have hgen_ev := hgen q (ε / (4 * nh * Tlen)) (by positivity)
      have hc_ev : ∀ᶠ m in atTop,
          c m ≤ min 1 (ε / (8 * nh * (L + 1))) :=
        hc_zero.eventually (ge_mem_nhds (lt_min zero_lt_one (by positivity)))
      obtain ⟨M0, hM0⟩ := eventually_atTop.mp (hgen_ev.and hc_ev)
      refine ⟨M0, fun m hm => ?_⟩
      obtain ⟨hgen_m, hc_m⟩ := hM0 m hm
      have hg_meas := FinChain.measurable_observed_grid_borel (hc_pos m) (y m)
      have hP_int : ∫ p, Φ p ∂(P_seq m : Measure (HalfLineCadlag ℝ)) =
          ∫ ω, Φ (HalfLineCadlag.grid (hc_pos m) (fun l => y m (ω l))) ∂((C m).pathLaw (x0 m)) := by
        change ∫ p, Φ p ∂(((C m).pathLaw (x0 m)).map _) = _
        exact integral_map hg_meas.aemeasurable
          (hΦ_meas.aestronglyMeasurable)
      rw [hP_int, Real.dist_eq, sub_zero]
      let ks : ℕ := ⌊(s : ℝ) / c m⌋₊
      let kt : ℕ := ⌊(t : ℝ) / c m⌋₊
      have hks_le : ks ≤ kt := Nat.floor_mono (div_le_div_of_nonneg_right hst (hc_pos m).le)
      let H : (ℕ → S m) → ℝ := fun ω => h (fun j => y m (ω ⌊(r j : ℝ) / c m⌋₊))
      have hH_sm : StronglyMeasurable[Filtration.piLE (X := fun _ : ℕ => S m) ks] H := by
        have hcoord (j : Fin nH) :
            Measurable[Filtration.piLE (X := fun _ : ℕ => S m) ks]
              (fun ω : ℕ → S m => y m (ω ⌊(r j : ℝ) / c m⌋₊)) := by
          have hj_le : ⌊(r j : ℝ) / c m⌋₊ ≤ ks :=
            Nat.floor_mono (div_le_div_of_nonneg_right (hr j) (hc_pos m).le)
          exact (Measurable.of_discrete (f := y m)).comp
            ((DiscreteProcess.measurable_eval_piLE (S := S m) _).mono
              ((Filtration.piLE (X := fun _ : ℕ => S m)).mono hj_le) le_rfl)
        let _ : MeasurableSpace (ℕ → S m) := Filtration.piLE (X := fun _ : ℕ => S m) ks
        exact (h.continuous.measurable.comp (Measurable.of_eval hcoord)).stronglyMeasurable
      have hH_bnd (ω : ℕ → S m) : |H ω| ≤ ‖h‖ := by
        rw [← Real.norm_eq_abs]; exact h.norm_coe_le_norm _
      let F : S m → ℝ := fun z => q.eval (y m z)
      have hdyn := (C m).integral_mul_dynkin (x0 m) F hH_sm hH_bnd kt hks_le
      have hdyn_int := (C m).integrable_mul_dynkin (x0 m) F ks
        (hH_sm.mono (Filtration.piLE.le ks)).measurable hH_bnd kt
      have hΦg_int : Integrable (fun ω => Φ (HalfLineCadlag.grid (hc_pos m) (fun l => y m (ω l))))
          ((C m).pathLaw (x0 m)) :=
        Integrable.of_bound (hΦ_meas.comp hg_meas).aestronglyMeasurable MΦ
          (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hΦ_bnd _)
      have hsub_int : ∫ ω, Φ (HalfLineCadlag.grid (hc_pos m) (fun l => y m (ω l)))
            ∂((C m).pathLaw (x0 m)) =
          ∫ ω, (Φ (HalfLineCadlag.grid (hc_pos m) (fun l => y m (ω l))) -
            H ω * (F (ω kt) - F (ω ks) -
              ∑ l ∈ Finset.Ico ks kt, ((C m).expect F (ω l) - F (ω l))))
            ∂((C m).pathLaw (x0 m)) := by
        rw [integral_sub hΦg_int hdyn_int, hdyn, sub_zero]
      rw [hsub_int]
      have hpt_diff (ω : ℕ → S m) :
          |Φ (HalfLineCadlag.grid (hc_pos m) (fun l => y m (ω l))) -
            H ω * (F (ω kt) - F (ω ks) -
              ∑ l ∈ Finset.Ico ks kt, ((C m).expect F (ω l) - F (ω l)))| ≤ ε / 2 := by
        have hgrid_clamp (v : ℝ≥0) :
            clampUnit ((HalfLineCadlag.grid (hc_pos m) (fun l => y m (ω l))).val v) =
              y m (ω ⌊(v : ℝ) / c m⌋₊) :=
          clampUnit_of_mem (hy01 m _)
        have hgrid_int_eq : (∫ u in (s : ℝ)..(t : ℝ),
            selectedXiFVPolyGen Ξ sRate q
              (clampUnit ((HalfLineCadlag.grid (hc_pos m) (fun l => y m (ω l))).val u.toNNReal))) =
            ∫ u in (s : ℝ)..(t : ℝ),
              selectedXiFVPolyGen Ξ sRate q (y m (ω ⌊u / c m⌋₊)) := by
          refine intervalIntegral.integral_congr fun u hu => ?_
          rw [Set.uIcc_of_le (show (s : ℝ) ≤ (t : ℝ) from hst)] at hu
          have hu0 : 0 ≤ u := s.2.trans hu.1
          rw [hgrid_clamp u.toNNReal, Real.coe_toNNReal _ hu0]
        have hΦ_eq : Φ (HalfLineCadlag.grid (hc_pos m) (fun l => y m (ω l))) =
            H ω * (F (ω kt) - F (ω ks) -
              ∫ u in (s : ℝ)..(t : ℝ), selectedXiFVPolyGen Ξ sRate q (y m (ω ⌊u / c m⌋₊))) := by
          dsimp only [Φ, H, F]
          rw [hgrid_clamp t, hgrid_clamp s, hgrid_int_eq, mul_comm]
          rfl
        rw [hΦ_eq]
        have hfac : H ω * (F (ω kt) - F (ω ks) -
              ∫ u in (s : ℝ)..(t : ℝ), selectedXiFVPolyGen Ξ sRate q (y m (ω ⌊u / c m⌋₊))) -
            H ω * (F (ω kt) - F (ω ks) -
              ∑ l ∈ Finset.Ico ks kt, ((C m).expect F (ω l) - F (ω l))) =
            H ω * ((∑ l ∈ Finset.Ico ks kt, ((C m).expect F (ω l) - F (ω l)) -
              c m * ∑ l ∈ Finset.Ico ks kt, selectedXiFVPolyGen Ξ sRate q (y m (ω l))) +
              (c m * ∑ l ∈ Finset.Ico ks kt, selectedXiFVPolyGen Ξ sRate q (y m (ω l)) -
                ∫ u in (s : ℝ)..(t : ℝ), selectedXiFVPolyGen Ξ sRate q (y m (ω ⌊u / c m⌋₊)))) := by
          ring
        rw [hfac, abs_mul]
        have hRiem := abs_intervalIntegral_grid_sub_sum_le
          (g := fun l => selectedXiFVPolyGen Ξ sRate q (y m (ω l))) hL0 (hc_pos m)
          (fun l => by
            have := hL_bnd (y m (ω l))
            rwa [clampUnit_of_mem (hy01 m _)] at this) s.2 hst
        rw [abs_sub_comm] at hRiem
        have hGen_sum : |∑ l ∈ Finset.Ico ks kt, ((C m).expect F (ω l) - F (ω l)) -
            c m * ∑ l ∈ Finset.Ico ks kt, selectedXiFVPolyGen Ξ sRate q (y m (ω l))| ≤
            ((kt - ks : ℕ) : ℝ) * c m * (ε / (4 * nh * Tlen)) := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          calc |∑ l ∈ Finset.Ico ks kt,
                (((C m).expect F (ω l) - F (ω l)) -
                  c m * selectedXiFVPolyGen Ξ sRate q (y m (ω l)))|
              ≤ ∑ l ∈ Finset.Ico ks kt,
                  |((C m).expect F (ω l) - F (ω l)) -
                    c m * selectedXiFVPolyGen Ξ sRate q (y m (ω l))| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _l ∈ Finset.Ico ks kt, c m * (ε / (4 * nh * Tlen)) := by
                refine Finset.sum_le_sum fun l _ => ?_
                have hgl := hgen_m (ω l)
                have heq : ((C m).expect F (ω l) - F (ω l)) -
                    c m * selectedXiFVPolyGen Ξ sRate q (y m (ω l)) =
                    c m * (((C m).expect F (ω l) - F (ω l)) / c m -
                      selectedXiFVPolyGen Ξ sRate q (y m (ω l))) := by
                  have hcne := (hc_pos m).ne'
                  field_simp
                rw [heq, abs_mul, abs_of_pos (hc_pos m)]
                exact mul_le_mul_of_nonneg_left hgl (hc_pos m).le
            _ = ((kt - ks : ℕ) : ℝ) * c m * (ε / (4 * nh * Tlen)) := by
                simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]; ring
        have hlen_le : ((kt - ks : ℕ) : ℝ) * c m ≤ Tlen := by
          rw [Nat.cast_sub hks_le]
          have ht_le : (kt : ℝ) * c m ≤ (t : ℝ) :=
            (le_div_iff₀ (hc_pos m)).mp (Nat.floor_le (div_nonneg t.2 (hc_pos m).le))
          have hs_gt : (s : ℝ) < ((ks : ℝ) + 1) * c m :=
            (div_lt_iff₀ (hc_pos m)).mp (Nat.lt_floor_add_one _)
          have hc1 : c m ≤ 1 := hc_m.trans (min_le_left _ _)
          dsimp only [Tlen]
          nlinarith
        have hP1 : |H ω| * |∑ l ∈ Finset.Ico ks kt, ((C m).expect F (ω l) - F (ω l)) -
            c m * ∑ l ∈ Finset.Ico ks kt, selectedXiFVPolyGen Ξ sRate q (y m (ω l))| ≤
            ε / 4 := by
          have h1 : |H ω| ≤ nh := (hH_bnd ω).trans (by dsimp only [nh]; linarith)
          have hstep : |H ω| * |∑ l ∈ Finset.Ico ks kt, ((C m).expect F (ω l) - F (ω l)) -
              c m * ∑ l ∈ Finset.Ico ks kt, selectedXiFVPolyGen Ξ sRate q (y m (ω l))| ≤
              nh * (Tlen * (ε / (4 * nh * Tlen))) := by
            refine mul_le_mul h1 (hGen_sum.trans
              (mul_le_mul_of_nonneg_right hlen_le (by positivity))) (abs_nonneg _) hnh.le
          have hrhs : nh * (Tlen * (ε / (4 * nh * Tlen))) = ε / 4 := by field_simp
          exact hstep.trans_eq hrhs
        have hP2 : |H ω| * |c m * ∑ l ∈ Finset.Ico ks kt,
              selectedXiFVPolyGen Ξ sRate q (y m (ω l)) -
              ∫ u in (s : ℝ)..(t : ℝ), selectedXiFVPolyGen Ξ sRate q (y m (ω ⌊u / c m⌋₊))| ≤
            ε / 4 := by
          have hc2 : c m ≤ ε / (8 * nh * (L + 1)) := hc_m.trans (min_le_right _ _)
          have h1 : |H ω| * (2 * L * c m) ≤ nh * (2 * (L + 1) * (ε / (8 * nh * (L + 1)))) := by
            have hHle : |H ω| ≤ nh := (hH_bnd ω).trans (by dsimp only [nh]; linarith)
            have h2L : 2 * L * c m ≤ 2 * (L + 1) * (ε / (8 * nh * (L + 1))) :=
              mul_le_mul (by linarith) hc2 (hc_pos m).le (by positivity)
            exact mul_le_mul hHle h2L (mul_nonneg (mul_nonneg (by norm_num) hL0) (hc_pos m).le)
              hnh.le
          have hrhs : nh * (2 * (L + 1) * (ε / (8 * nh * (L + 1)))) = ε / 4 := by field_simp; ring
          exact (mul_le_mul_of_nonneg_left hRiem (abs_nonneg _)).trans (h1.trans_eq hrhs)
        have htri := abs_add_le
          (∑ l ∈ Finset.Ico ks kt, ((C m).expect F (ω l) - F (ω l)) -
            c m * ∑ l ∈ Finset.Ico ks kt, selectedXiFVPolyGen Ξ sRate q (y m (ω l)))
          (c m * ∑ l ∈ Finset.Ico ks kt, selectedXiFVPolyGen Ξ sRate q (y m (ω l)) -
            ∫ u in (s : ℝ)..(t : ℝ), selectedXiFVPolyGen Ξ sRate q (y m (ω ⌊u / c m⌋₊)))
        nlinarith [abs_nonneg (H ω)]
      have hnorm_le : ‖∫ ω, (Φ (HalfLineCadlag.grid (hc_pos m) (fun l => y m (ω l))) -
            H ω * (F (ω kt) - F (ω ks) -
              ∑ l ∈ Finset.Ico ks kt, ((C m).expect F (ω l) - F (ω l))))
            ∂((C m).pathLaw (x0 m))‖ ≤ ε / 2 := by
        have h := norm_integral_le_of_norm_le_const (μ := (C m).pathLaw (x0 m)) (C := ε / 2)
          (f := fun ω => Φ (HalfLineCadlag.grid (hc_pos m) (fun l => y m (ω l))) -
            H ω * (F (ω kt) - F (ω ks) -
              ∑ l ∈ Finset.Ico ks kt, ((C m).expect F (ω l) - F (ω l))))
          (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hpt_diff ω)
        simpa only [probReal_univ, mul_one] using h
      rw [← Real.norm_eq_abs]
      linarith
    exact tendsto_nhds_unique hlim_int (hdisc_zero.comp hk)
  -- 5. Extend the martingale identity from dense `G` to ALL `r_j ≤ s ≤ t` via right-continuity!
  refine ⟨inferInstance, hmem, hstart, fun q s t hst nH r hr h => ?_⟩
  -- Pick right-approximating sequences in `G` preserving `r'_n j ≤ s_n ≤ t_n`
  have hs_seq : ∀ m : ℕ, ∃ s' ∈ G, s < s' ∧ (s' : ℝ) < (s : ℝ) + 1 / ((m : ℝ) + 1) :=
    fun m => hG_right s (by positivity)
  choose sSeq hsG hs_gt hs_lt using hs_seq
  have ht_seq : ∀ m : ℕ, ∃ t' ∈ G,
      max t (sSeq m) < t' ∧ (t' : ℝ) < (max t (sSeq m) : ℝ) + 1 / ((m : ℝ) + 1) :=
    fun m => hG_right (max t (sSeq m)) (by positivity)
  choose tSeq htG ht_gt ht_lt using ht_seq
  have hr_seq (j : Fin nH) (m : ℕ) :
      ∃ r' ∈ G, r j < r' ∧ r' ≤ sSeq m ∧ (r' : ℝ) < (r j : ℝ) + 1 / ((m : ℝ) + 1) := by
    by_cases heq : r j = s
    · refine ⟨sSeq m, hsG m, heq ▸ hs_gt m, le_rfl, heq ▸ hs_lt m⟩
    · have hlt : r j < s := lt_of_le_of_ne (hr j) heq
      have hδ : 0 < min ((s : ℝ) - (r j : ℝ)) (1 / ((m : ℝ) + 1)) :=
        lt_min (sub_pos.mpr hlt) (by positivity)
      obtain ⟨r', hr'G, hr'1, hr'2⟩ := hG_right (r j) hδ
      have hr's : r' ≤ sSeq m :=
        (show (r' : ℝ) ≤ (s : ℝ) by
          linarith [hr'2.trans_le (add_le_add le_rfl (min_le_left _ _))]).trans (hs_gt m).le
      exact ⟨r', hr'G, hr'1, hr's,
        hr'2.trans_le (add_le_add le_rfl (min_le_right _ _))⟩
  choose rSeq hrG hr_gt hr_le hr_lt using hr_seq
  have hs_tend : Tendsto sSeq atTop (𝓝[>] s) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨NNReal.tendsto_coe.mp ?_, Eventually.of_forall hs_gt⟩
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ => dist_nonneg) (fun m => ?_)
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hle : (s : ℝ) ≤ (sSeq m : ℝ) := (hs_gt m).le
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hle)]
    linarith [hs_lt m]
  have ht_tend : Tendsto tSeq atTop (𝓝[>] t) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨NNReal.tendsto_coe.mp ?_,
      Eventually.of_forall fun m => (le_max_left t (sSeq m)).trans_lt (ht_gt m)⟩
    rw [tendsto_iff_dist_tendsto_zero]
    have h2_lim : Tendsto (fun m : ℕ => 2 * (1 / ((m : ℝ) + 1))) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
    refine squeeze_zero (fun _ => dist_nonneg) (fun m => ?_) h2_lim
    have ht_le_m : (t : ℝ) ≤ (tSeq m : ℝ) := ((le_max_left t (sSeq m)).trans_lt (ht_gt m)).le
    have hmax_le : (max t (sSeq m) : ℝ) ≤ (t : ℝ) + 1 / ((m : ℝ) + 1) :=
      max_le (by linarith [show (0 : ℝ) < 1 / ((m : ℝ) + 1) by positivity])
        (by linarith [hs_lt m, show (s : ℝ) ≤ (t : ℝ) from hst])
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht_le_m)]
    linarith [ht_lt m]
  have hr_tend (j : Fin nH) : Tendsto (fun m => rSeq j m) atTop (𝓝[>] r j) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨NNReal.tendsto_coe.mp ?_, Eventually.of_forall (hr_gt j)⟩
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ => dist_nonneg) (fun m => ?_)
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hle : (r j : ℝ) ≤ (rSeq j m : ℝ) := (hr_gt j m).le
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hle)]
    linarith [hr_lt j m]
  -- Dominated convergence for `Φ_m → Φ`
  have hLq_cont : Continuous (fun y : ℝ => selectedXiFVPolyGen Ξ sRate q (clampUnit y)) := by
    unfold selectedXiFVPolyGen
    simp_rw [Polynomial.sum_def]
    exact continuous_finsetSum _ fun n _ => continuous_const.mul
      (continuous_selectedXiFVMonomialGen_clampUnit Ξ hs0 hs_nn hs_sum n)
  obtain ⟨L, hL0, hL_bnd⟩ : ∃ L : ℝ, 0 ≤ L ∧ ∀ y : ℝ,
      |selectedXiFVPolyGen Ξ sRate q (clampUnit y)| ≤ L := by
    let L : ℝ := ∑ n ∈ q.support, |q.coeff n| *
      (((n + 1 : ℕ) : ℝ) * (n.choose 2 : ℝ) * Ξ.real Set.univ +
        2 * (n : ℝ) * (∑' m, sRate m))
    refine ⟨L, Finset.sum_nonneg fun n _ => mul_nonneg (abs_nonneg _)
      (add_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        measureReal_nonneg) (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
        (tsum_nonneg hs_nn))), fun y => ?_⟩
    unfold selectedXiFVPolyGen; rw [Polynomial.sum_def]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left
      (abs_selectedXiFVMonomialGen_le Ξ hs0 hs_nn hs_sum n (clampUnit_mem y)) (abs_nonneg _)
  obtain ⟨Bq, hBq0, hBq_bnd⟩ : ∃ Bq : ℝ, 0 ≤ Bq ∧ ∀ y : ℝ, |q.eval (clampUnit y)| ≤ Bq := by
    obtain ⟨Bq, hBq⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (q.continuous.continuousOn (s := Set.Icc (0 : ℝ) 1))
    refine ⟨max 0 Bq, le_max_left _ _, fun y =>
      (Real.norm_eq_abs _ ▸ hBq (clampUnit y) (clampUnit_mem y)).trans (le_max_right _ _)⟩
  let Φm : ℕ → HalfLineCadlag ℝ → ℝ := fun m p =>
    (q.eval (clampUnit (p.val (tSeq m))) - q.eval (clampUnit (p.val (sSeq m))) -
      ∫ u in (sSeq m : ℝ)..(tSeq m : ℝ),
        selectedXiFVPolyGen Ξ sRate q (clampUnit (p.val u.toNNReal))) *
    h (fun j => p.val (rSeq j m))
  let Φ0 : HalfLineCadlag ℝ → ℝ := fun p =>
    (q.eval (clampUnit (p.val t)) - q.eval (clampUnit (p.val s)) -
      ∫ u in (s : ℝ)..(t : ℝ),
        selectedXiFVPolyGen Ξ sRate q (clampUnit (p.val u.toNNReal))) *
    h (fun j => p.val (r j))
  have hΦm_zero (m : ℕ) : ∫ p, Φm m p ∂(W : Measure (HalfLineCadlag ℝ)) = 0 :=
    hmart_G q (sSeq m) (tSeq m) ((le_max_right t (sSeq m)).trans_lt (ht_gt m)).le
      (hsG m) (htG m) nH (fun j => rSeq j m) (fun j => hr_le j m) (fun j => hrG j m) h
  have hdom_lim : Tendsto (fun m => ∫ p, Φm m p ∂(W : Measure (HalfLineCadlag ℝ)))
      atTop (𝓝 (∫ p, Φ0 p ∂(W : Measure (HalfLineCadlag ℝ)))) := by
    refine tendsto_integral_of_dominated_convergence
      (fun _ => (2 * Bq + L * ((t : ℝ) - (s : ℝ) + 2)) * ‖h‖)
      (fun m => by
        have hm_ev (v : ℝ≥0) : Measurable (fun p : HalfLineCadlag ℝ => p.val v) :=
          measurable_eval_from_averagedHalfLineBorel v
        have hq_c : Continuous (fun y => q.eval (clampUnit y)) :=
          q.continuous.comp continuous_clampUnit
        exact (((hq_c.measurable.comp (hm_ev (tSeq m))).sub
          (hq_c.measurable.comp (hm_ev (sSeq m)))).sub
          (continuous_timeIntegral_halfLineCadlag hLq_cont hL_bnd (sSeq m) (tSeq m)
            ((le_max_right t (sSeq m)).trans_lt (ht_gt m)).le).measurable).mul
          (h.continuous.measurable.comp (Measurable.of_eval fun j => hm_ev (rSeq j m)))
            |>.aestronglyMeasurable)
      (integrable_const _)
      (fun m => Eventually.of_forall fun p => by
        rw [Real.norm_eq_abs]
        dsimp only [Φm]
        rw [abs_mul]
        have h1 : |q.eval (clampUnit (p.val (tSeq m))) -
            q.eval (clampUnit (p.val (sSeq m)))| ≤ 2 * Bq := by
          have := abs_sub (q.eval (clampUnit (p.val (tSeq m))))
            (q.eval (clampUnit (p.val (sSeq m))))
          linarith [hBq_bnd (p.val (tSeq m)), hBq_bnd (p.val (sSeq m))]
        have hst_m : (sSeq m : ℝ) ≤ (tSeq m : ℝ) :=
          ((le_max_right t (sSeq m)).trans_lt (ht_gt m)).le
        have hgap : (tSeq m : ℝ) - (sSeq m : ℝ) ≤ (t : ℝ) - (s : ℝ) + 2 := by
          have h1m : 1 / ((m : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
          have hmax_le : (max t (sSeq m) : ℝ) ≤ (t : ℝ) + 1 :=
            max_le (by linarith) (by linarith [hs_lt m, show (s : ℝ) ≤ (t : ℝ) from hst])
          have hsg : (s : ℝ) < (sSeq m : ℝ) := hs_gt m
          linarith [ht_lt m]
        have h2 : |∫ u in (sSeq m : ℝ)..(tSeq m : ℝ),
            selectedXiFVPolyGen Ξ sRate q (clampUnit (p.val u.toNNReal))| ≤
            L * ((t : ℝ) - (s : ℝ) + 2) := by
          have hi := intervalIntegral.norm_integral_le_of_norm_le_const (a := (sSeq m : ℝ))
            (b := (tSeq m : ℝ)) (C := L)
            (f := fun u => selectedXiFVPolyGen Ξ sRate q (clampUnit (p.val u.toNNReal)))
            (fun u _ => by rw [Real.norm_eq_abs]; exact hL_bnd _)
          rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hst_m)] at hi
          exact hi.trans (mul_le_mul_of_nonneg_left hgap hL0)
        have h3 := abs_sub (q.eval (clampUnit (p.val (tSeq m))) -
            q.eval (clampUnit (p.val (sSeq m))))
          (∫ u in (sSeq m : ℝ)..(tSeq m : ℝ),
            selectedXiFVPolyGen Ξ sRate q (clampUnit (p.val u.toNNReal)))
        have h4 : |h (fun j => p.val (rSeq j m))| ≤ ‖h‖ := by
          rw [← Real.norm_eq_abs]; exact h.norm_coe_le_norm _
        have hstR : (s : ℝ) ≤ (t : ℝ) := hst
        exact mul_le_mul (by linarith) h4 (abs_nonneg _)
          (add_nonneg (by positivity) (mul_nonneg hL0 (by linarith))))
      (Eventually.of_forall fun p => by
        have hq_c : Continuous (fun y => q.eval (clampUnit y)) :=
          q.continuous.comp continuous_clampUnit
        have hl_t : Tendsto (fun m => q.eval (clampUnit (p.val (tSeq m)))) atTop
            (𝓝 (q.eval (clampUnit (p.val t)))) :=
          hq_c.continuousAt.tendsto.comp ((p.property.isRightContinuous t).tendsto.comp ht_tend)
        have hl_s : Tendsto (fun m => q.eval (clampUnit (p.val (sSeq m)))) atTop
            (𝓝 (q.eval (clampUnit (p.val s)))) :=
          hq_c.continuousAt.tendsto.comp ((p.property.isRightContinuous s).tendsto.comp hs_tend)
        have hl_h : Tendsto (fun m => h (fun j => p.val (rSeq j m))) atTop
            (𝓝 (h (fun j => p.val (r j)))) :=
          h.continuous.continuousAt.tendsto.comp (tendsto_pi_nhds.mpr fun j =>
            (p.property.isRightContinuous (r j)).tendsto.comp (hr_tend j))
        have hl_int : Tendsto (fun m => ∫ u in (sSeq m : ℝ)..(tSeq m : ℝ),
            selectedXiFVPolyGen Ξ sRate q (clampUnit (p.val u.toNNReal))) atTop
            (𝓝 (∫ u in (s : ℝ)..(t : ℝ),
              selectedXiFVPolyGen Ξ sRate q (clampUnit (p.val u.toNNReal)))) := by
          have hint_ab (a b : ℝ) : IntervalIntegrable
              (fun u : ℝ => selectedXiFVPolyGen Ξ sRate q (clampUnit (p.val u.toNNReal)))
              volume a b :=
            IntervalIntegrable.mono_fun' (intervalIntegrable_const (c := L))
              (hLq_cont.measurable.comp (measurable_cadlag_eval_real p)).aestronglyMeasurable
              (Eventually.of_forall fun u => by dsimp only; rw [Real.norm_eq_abs]; exact hL_bnd _)
          rw [tendsto_iff_dist_tendsto_zero]
          refine squeeze_zero (fun _ => dist_nonneg) (fun m => ?_)
            (by
              have h1 := (NNReal.tendsto_coe.mpr (ht_tend.mono_right nhdsWithin_le_nhds)).sub
                (tendsto_const_nhds (x := (t : ℝ)))
              rw [sub_self] at h1
              have h2 := (NNReal.tendsto_coe.mpr (hs_tend.mono_right nhdsWithin_le_nhds)).sub
                (tendsto_const_nhds (x := (s : ℝ)))
              rw [sub_self] at h2
              simpa only [abs_zero, mul_zero, add_zero] using
                (h1.abs.const_mul L).add (h2.abs.const_mul L))
          rw [Real.dist_eq]
          have h1 := intervalIntegral.integral_add_adjacent_intervals
            (hint_ab (s : ℝ) (sSeq m : ℝ)) (hint_ab (sSeq m : ℝ) (tSeq m : ℝ))
          have h2 := intervalIntegral.integral_add_adjacent_intervals
            (hint_ab (s : ℝ) (t : ℝ)) (hint_ab (t : ℝ) (tSeq m : ℝ))
          have hsub : (∫ u in (sSeq m : ℝ)..(tSeq m : ℝ),
                selectedXiFVPolyGen Ξ sRate q (clampUnit (p.val u.toNNReal))) -
              (∫ u in (s : ℝ)..(t : ℝ),
                selectedXiFVPolyGen Ξ sRate q (clampUnit (p.val u.toNNReal))) =
              (∫ u in (t : ℝ)..(tSeq m : ℝ),
                selectedXiFVPolyGen Ξ sRate q (clampUnit (p.val u.toNNReal))) -
              (∫ u in (s : ℝ)..(sSeq m : ℝ),
                selectedXiFVPolyGen Ξ sRate q (clampUnit (p.val u.toNNReal))) := by linarith
          rw [hsub]
          have hb1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (t : ℝ))
            (b := (tSeq m : ℝ)) (C := L)
            (f := fun u => selectedXiFVPolyGen Ξ sRate q (clampUnit (p.val u.toNNReal)))
            (fun u _ => by rw [Real.norm_eq_abs]; exact hL_bnd _)
          have hb2 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (s : ℝ))
            (b := (sSeq m : ℝ)) (C := L)
            (f := fun u => selectedXiFVPolyGen Ξ sRate q (clampUnit (p.val u.toNNReal)))
            (fun u _ => by rw [Real.norm_eq_abs]; exact hL_bnd _)
          rw [Real.norm_eq_abs] at hb1 hb2
          have htri := abs_sub
            (∫ u in (t : ℝ)..(tSeq m : ℝ),
              selectedXiFVPolyGen Ξ sRate q (clampUnit (p.val u.toNNReal)))
            (∫ u in (s : ℝ)..(sSeq m : ℝ),
              selectedXiFVPolyGen Ξ sRate q (clampUnit (p.val u.toNNReal)))
          linarith
        exact ((hl_t.sub hl_s).sub hl_int).mul hl_h)
  simp_rw [hΦm_zero] at hdom_lim
  exact tendsto_nhds_unique hdom_lim tendsto_const_nhds

/-- Aldous tightness + martingale closure + uniqueness yields full half-line Skorokhod `J₁` weak
convergence to any law solving `IsSelectedXiFVMartingaleLaw Ξ sRate x`.

Source: ethier_kurtz1986, ch. 4, sec. 8; gonzalez_casanova_spano2018, Prop. 3.4. -/
theorem halfLineJ1_tendsto_selectedXiFV_of_polyGen_tendsto
    {Ξ : Measure RankedMass} [IsFiniteMeasure Ξ]
    {sRate : ℕ → ℝ} (hs0 : sRate 0 = 0) (hs_nn : ∀ k, 0 ≤ sRate k)
    (hs_sum : Summable fun k : ℕ => (k : ℝ) * sRate k)
    {S : ℕ → Type*} [∀ m, Fintype (S m)] [∀ m, DecidableEq (S m)]
    [∀ m, MeasurableSpace (S m)] [∀ m, DiscreteMeasurableSpace (S m)]
    (C : ∀ m, FinChain (S m)) (x0 : ∀ m, S m) (y : ∀ m, S m → ℝ)
    (hy01 : ∀ m z, y m z ∈ Set.Icc (0 : ℝ) 1)
    (c : ℕ → ℝ) (hc_pos : ∀ m, 0 < c m) (hc_zero : Tendsto c atTop (𝓝 0))
    {x : ℝ} (hx0 : Tendsto (fun m => y m (x0 m)) atTop (𝓝 x))
    (hgen : ∀ p : ℝ[X], ∀ ε > 0, ∀ᶠ m in atTop, ∀ z : S m,
      |((C m).expect (fun w => p.eval (y m w)) z - p.eval (y m z)) / c m -
        selectedXiFVPolyGen Ξ sRate p (y m z)| ≤ ε)
    {W : ProbabilityMeasure (HalfLineCadlag ℝ)}
    (hW : IsSelectedXiFVMartingaleLaw Ξ sRate x (W : Measure (HalfLineCadlag ℝ))) :
    Tendsto (fun m => observedGridProbLaw (C m) (hc_pos m) (x0 m) (y m)) atTop (𝓝 W) := by
  let B : ℝ := 3 * Ξ.real Set.univ + 4 * (∑' k, sRate k) + 1
  have hB : 0 ≤ B := by
    dsimp only [B]
    have h1 : 0 ≤ Ξ.real Set.univ := measureReal_nonneg
    have h2 : 0 ≤ ∑' k, sRate k := tsum_nonneg hs_nn
    linarith
  have h1 : ∀ᶠ m in atTop, ∀ z : S m, |(C m).expect (y m) z - y m z| ≤ B * c m := by
    filter_upwards [hgen X 1 zero_lt_one] with m hm z
    have hmz := hm z
    simp only [eval_X, selectedXiFVPolyGen_monomial (n := 1) |> fun h => by
      simpa only [pow_one] using h] at hmz
    have hb := abs_selectedXiFVMonomialGen_le Ξ hs0 hs_nn hs_sum 1 (hy01 m z)
    have h_abs : |((C m).expect (y m) z - y m z) / c m| ≤ B := by
      have := abs_sub_abs_le_abs_sub (((C m).expect (y m) z - y m z) / c m)
        (selectedXiFVMonomialGen Ξ sRate 1 (y m z))
      have hΞ : 0 ≤ Ξ.real Set.univ := measureReal_nonneg
      have hs0' : 0 ≤ ∑' k, sRate k := tsum_nonneg hs_nn
      dsimp only [B]
      norm_num at hb
      linarith
    rw [abs_div, abs_of_pos (hc_pos m)] at h_abs
    exact (div_le_iff₀ (hc_pos m)).mp h_abs
  have h2 : ∀ᶠ m in atTop, ∀ z : S m,
      |(C m).expect (fun w => (y m w) ^ 2) z - (y m z) ^ 2| ≤ B * c m := by
    filter_upwards [hgen (X ^ 2) 1 zero_lt_one] with m hm z
    have hmz := hm z
    simp only [eval_pow, eval_X, selectedXiFVPolyGen_monomial] at hmz
    have hb := abs_selectedXiFVMonomialGen_le Ξ hs0 hs_nn hs_sum 2 (hy01 m z)
    have h_abs : |((C m).expect (fun w => (y m w) ^ 2) z - (y m z) ^ 2) / c m| ≤ B := by
      have := abs_sub_abs_le_abs_sub (((C m).expect (fun w => (y m w) ^ 2) z - (y m z) ^ 2) / c m)
        (selectedXiFVMonomialGen Ξ sRate 2 (y m z))
      dsimp only [B]
      norm_num at hb
      linarith
    rw [abs_div, abs_of_pos (hc_pos m)] at h_abs
    exact (div_le_iff₀ (hc_pos m)).mp h_abs
  have htight : IsTightMeasureSet (Set.range fun m =>
      (observedGridProbLaw (C m) (hc_pos m) (x0 m) (y m) : Measure (HalfLineCadlag ℝ))) :=
    isTight_ppXi_of_averagedHalfLine
      (isTight_averagedHalfLine_of_generator_secondMoment_bound C x0 y hy01 c
        hc_pos hc_zero hB h1 h2)
  refine halfLineJ1_tendsto_of_tight_of_unique_subseq _ W htight fun k hk w hw => ?_
  have hw_law := isSelectedXiFVMartingaleLaw_of_subseq_limit hs0 hs_nn hs_sum C x0 y hy01 c
    hc_pos hc_zero hx0 hgen hk hw
  exact ProbabilityMeasure.toMeasure_injective (hw_law.unique hs0 hs_nn hs_sum hW)

/-- Existence and uniqueness of the selected `Ξ`-Fleming–Viot martingale law on `HalfLineCadlag ℝ`
for every finite measure `Ξ`, summable selection rates `∑ m s_m < ∞`, and `x ∈ [0, 1]`.

Source: gonzalez_casanova_spano2018, Proposition 3.4, Eqs. 23–24, pp. 17–18. -/
theorem existsUnique_selectedXiFVMartingaleLaw
    (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    (sRate : ℕ → ℝ) (hs0 : sRate 0 = 0) (hs_nn : ∀ k, 0 ≤ sRate k)
    (hs_sum : Summable fun k : ℕ => (k : ℝ) * sRate k)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ∃! W : ProbabilityMeasure (HalfLineCadlag ℝ),
      IsSelectedXiFVMartingaleLaw Ξ sRate x (W : Measure (HalfLineCadlag ℝ)) := by
  have hs : Summable sRate := summable_of_summable_mul_nat hs0 hs_nn hs_sum
  set S0 : ℝ := ∑' k, sRate k
  have hS0 : 0 ≤ S0 := tsum_nonneg hs_nn
  let K : ℕ → ℕ := fun m => m + 1
  let d : ℕ → ℝ := fun m =>
    1 / (((K m).choose 2 : ℝ) * Ξ.real Set.univ + S0 + (K m : ℝ) + 1)
  have hd_pos (m : ℕ) : 0 < d m := by
    dsimp only [d]
    have h1 : 0 ≤ ((K m).choose 2 : ℝ) * Ξ.real Set.univ :=
      mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg
    positivity
  have hd_zero : Tendsto d atTop (𝓝 0) := by
    refine squeeze_zero (fun m => (hd_pos m).le) (fun m => ?_)
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    dsimp only [d, K]
    have h1 : 0 ≤ (((m + 1).choose 2 : ℕ) : ℝ) * Ξ.real Set.univ :=
      mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg
    refine one_div_le_one_div_of_le (by positivity) ?_
    push_cast
    linarith
  have hd_cap (m : ℕ) :
      d m * (xiPartitionChain Ξ).rate (⊥ : SamplePartition (K m)) ≤ 1 := by
    have hrb := xiPartitionChain_rate_bound (α := Fin (K m)) Ξ ⊥
    have hcard : (⊥ : SamplePartition (K m)).parts.card = K m := by
      simp [Finpartition.parts_bot]
    rw [hcard] at hrb
    have hpos : (0 : ℝ) < ((K m).choose 2 : ℝ) * Ξ.real Set.univ + S0 + (K m : ℝ) + 1 := by
      have h1 : 0 ≤ ((K m).choose 2 : ℝ) * Ξ.real Set.univ :=
        mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg
      positivity
    dsimp only [d]
    rw [one_div_mul_eq_div, div_le_one hpos]
    have hΞ : (Ξ Set.univ).toReal = Ξ.real Set.univ := rfl
    rw [hΞ] at hrb
    linarith [show (0 : ℝ) ≤ (K m : ℝ) from Nat.cast_nonneg _]
  let M (m : ℕ) := xiCanningsModelAtClock Ξ (d m) (K m) (hd_pos m).le (hd_cap m)
  let q : ℕ → ℕ → ℝ := fun m k => if k = 0 then 1 - d m * S0 else d m * sRate k
  have hq0 (m k : ℕ) : 0 ≤ q m k := by
    dsimp only [q]
    split_ifs
    · have hle : d m * S0 ≤ 1 := by
        dsimp only [d]
        have h1 : 0 ≤ ((K m).choose 2 : ℝ) * Ξ.real Set.univ :=
          mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg
        have hpos : (0 : ℝ) < ((K m).choose 2 : ℝ) * Ξ.real Set.univ + S0 + (K m : ℝ) + 1 := by
          positivity
        rw [one_div_mul_eq_div, div_le_one hpos]
        linarith [show (0 : ℝ) ≤ (K m : ℝ) from Nat.cast_nonneg _]
      linarith
    · exact mul_nonneg (hd_pos m).le (hs_nn k)
  have hq1 (m : ℕ) : HasSum (q m) 1 := by
    have hsm : Summable (q m) := by
      have h := hs.mul_left (d m)
      have hdiff : Summable (fun k => if k = 0 then 1 - d m * S0 else (0 : ℝ)) :=
        summable_of_ne_finset_zero (s := {0}) fun k hk => by
          simp only [Finset.mem_singleton] at hk; simp [hk]
      refine (h.add hdiff).congr fun k => ?_
      cases k with
      | zero => simp [q, hs0]
      | succ k => simp [q]
    refine hsm.hasSum_iff.mpr ?_
    rw [hsm.tsum_eq_zero_add]
    have htail : ∑' k : ℕ, q m (k + 1) = d m * S0 := by
      have h1 : (fun k : ℕ => q m (k + 1)) = fun k => d m * sRate (k + 1) :=
        funext fun k => by simp [q]
      rw [h1, tsum_mul_left]
      have h2 := hs.tsum_eq_zero_add
      rw [hs0, zero_add] at h2
      rw [← h2]
    rw [htail]
    simp [q]
  let C (m : ℕ) := potentialParentCanningsChain (M m) (q m) (hq0 m) (hq1 m)
  let x0 (m : ℕ) : Fin (K m + 1) := ⟨⌊x * (K m : ℝ)⌋₊, by
    have hle : ⌊x * (K m : ℝ)⌋₊ ≤ K m := Nat.floor_le_of_le (by nlinarith [hx.2])
    omega⟩
  have hx0_lim : Tendsto (fun m => countFreq (K m) (x0 m)) atTop (𝓝 x) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ => dist_nonneg) (fun m => ?_)
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hKpos : (0 : ℝ) < K m := by dsimp only [K]; positivity
    have hfl1 : (⌊x * (K m : ℝ)⌋₊ : ℝ) ≤ x * (K m : ℝ) :=
      Nat.floor_le (mul_nonneg hx.1 hKpos.le)
    have hfl2 : x * (K m : ℝ) < (⌊x * (K m : ℝ)⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    rw [Real.dist_eq, countFreq]
    change |(⌊x * (K m : ℝ)⌋₊ : ℝ) / (K m : ℝ) - x| ≤ 1 / ((m : ℝ) + 1)
    rw [abs_of_nonpos (by rw [sub_nonpos, div_le_iff₀ hKpos]; exact hfl1), neg_sub]
    have hsub : x - (⌊x * (K m : ℝ)⌋₊ : ℝ) / (K m : ℝ) ≤ 1 / (K m : ℝ) := by
      rw [le_div_iff₀ hKpos, sub_mul, div_mul_cancel₀ _ hKpos.ne']
      linarith
    simpa only [K, Nat.cast_add, Nat.cast_one] using hsub
  have hK_top : Tendsto (fun m => (K m : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have hpart (n : ℕ) (σ : Finpartition (Finset.univ : Finset (Fin n))) :
      Tendsto (fun m => ((M m).ancestralMatrix (Fin n) ⊥ σ - if σ = ⊥ then 1 else 0) / d m)
        atTop (𝓝 ((xiPartitionChain (α := Fin n) Ξ).Q ⊥ σ)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop n] with m hm
    have hnK : n ≤ K m := by dsimp only [K]; omega
    rw [xiCanningsModelAtClock_sampleRow Ξ (d m) (hd_pos m).le (hd_cap m) hnK σ, xiStep]
    have hdne := (hd_pos m).ne'
    by_cases hσ : σ = ⊥
    · subst hσ; simp [hdne]
    · simp only [Ne.symm hσ, hσ, ↓reduceIte, sub_zero, zero_add, mul_div_cancel_left₀ _ hdne]
  have hblock := canningsBlockRate_tendsto_of_partition_tendsto K M d hK_top hpart
  have hq_pt (k : ℕ) (hk : 1 ≤ k) : Tendsto (fun m => q m k / d m) atTop (𝓝 (sRate k)) := by
    refine tendsto_const_nhds.congr fun m => ?_
    have hk0 : k ≠ 0 := by omega
    simp only [q, hk0, ↓reduceIte, mul_div_cancel_left₀ _ (hd_pos m).ne']
  have hq_tot : Tendsto (fun m => (1 - q m 0) / d m) atTop (𝓝 S0) := by
    refine tendsto_const_nhds.congr fun m => ?_
    simp only [q, ↓reduceIte, sub_sub_cancel, mul_div_cancel_left₀ _ (hd_pos m).ne']
  have hgen := uniform_polyGen_tendsto_of_monomialGen_tendsto C (fun m => countFreq (K m)) d
    (potentialParentCannings_uniform_monomialGen_tendsto hs0 hs_nn hs_sum K M d hK_top hd_pos
      hd_zero q hq0 hq1 hblock hq_pt hq_tot)
  -- Tightness yields a subsequential limit `W`, which solves the martingale problem!
  let B : ℝ := 3 * Ξ.real Set.univ + 4 * S0 + 1
  have hB : 0 ≤ B := by
    dsimp only [B]; linarith [show 0 ≤ Ξ.real Set.univ from measureReal_nonneg]
  have h1 : ∀ᶠ m in atTop, ∀ z,
      |(C m).expect (countFreq (K m)) z - countFreq (K m) z| ≤ B * d m := by
    filter_upwards [hgen X 1 zero_lt_one] with m hm z
    have hmz := hm z
    simp only [eval_X, selectedXiFVPolyGen_monomial (n := 1) |> fun h => by
      simpa only [pow_one] using h] at hmz
    have hb := abs_selectedXiFVMonomialGen_le Ξ hs0 hs_nn hs_sum 1 (countFreq_mem (K m) z)
    have h_abs : |((C m).expect (countFreq (K m)) z - countFreq (K m) z) / d m| ≤ B := by
      have := abs_sub_abs_le_abs_sub (((C m).expect (countFreq (K m)) z - countFreq (K m) z) / d m)
        (selectedXiFVMonomialGen Ξ sRate 1 (countFreq (K m) z))
      have hΞ : 0 ≤ Ξ.real Set.univ := measureReal_nonneg
      dsimp only [B]
      norm_num at hb
      linarith
    rw [abs_div, abs_of_pos (hd_pos m)] at h_abs
    exact (div_le_iff₀ (hd_pos m)).mp h_abs
  have h2 : ∀ᶠ m in atTop, ∀ z,
      |(C m).expect (fun w => (countFreq (K m) w) ^ 2) z - (countFreq (K m) z) ^ 2| ≤ B * d m := by
    filter_upwards [hgen (X ^ 2) 1 zero_lt_one] with m hm z
    have hmz := hm z
    simp only [eval_pow, eval_X, selectedXiFVPolyGen_monomial] at hmz
    have hb := abs_selectedXiFVMonomialGen_le Ξ hs0 hs_nn hs_sum 2 (countFreq_mem (K m) z)
    have h_abs : |((C m).expect (fun w => (countFreq (K m) w) ^ 2) z -
        (countFreq (K m) z) ^ 2) / d m| ≤ B := by
      have := abs_sub_abs_le_abs_sub (((C m).expect (fun w => (countFreq (K m) w) ^ 2) z -
          (countFreq (K m) z) ^ 2) / d m)
        (selectedXiFVMonomialGen Ξ sRate 2 (countFreq (K m) z))
      dsimp only [B]
      norm_num at hb
      linarith
    rw [abs_div, abs_of_pos (hd_pos m)] at h_abs
    exact (div_le_iff₀ (hd_pos m)).mp h_abs
  have htight : IsTightMeasureSet (Set.range fun m =>
      (observedGridProbLaw (C m) (hd_pos m) (x0 m) (countFreq (K m)) :
        Measure (HalfLineCadlag ℝ))) :=
    isTight_ppXi_of_averagedHalfLine
      (isTight_averagedHalfLine_of_generator_secondMoment_bound C x0
        (fun m => countFreq (K m)) (fun m => countFreq_mem (K m)) d hd_pos hd_zero hB h1 h2)
  obtain ⟨W, k, hk_mono, hW_lim⟩ := halfLineJ1_exists_weakly_convergent_subseq _ htight
  have hW_law := isSelectedXiFVMartingaleLaw_of_subseq_limit hs0 hs_nn hs_sum C x0
    (fun m => countFreq (K m)) (fun m => countFreq_mem (K m)) d hd_pos hd_zero hx0_lim hgen
    hk_mono.tendsto_atTop hW_lim
  exact ⟨W, hW_law, fun W' hW' =>
    ProbabilityMeasure.toMeasure_injective (hW'.unique hs0 hs_nn hs_sum hW_law)⟩

/-- The unique selected `Ξ`-Fleming–Viot path law on `HalfLineCadlag ℝ`.

Source: gonzalez_casanova_spano2018, Proposition 3.4, Eqs. 23–24, pp. 17–18. -/
noncomputable def selectedXiFVLaw
    (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    (sRate : ℕ → ℝ) (hs0 : sRate 0 = 0) (hs_nn : ∀ k, 0 ≤ sRate k)
    (hs_sum : Summable fun k : ℕ => (k : ℝ) * sRate k)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : ProbabilityMeasure (HalfLineCadlag ℝ) :=
  (existsUnique_selectedXiFVMartingaleLaw Ξ sRate hs0 hs_nn hs_sum hx).exists.choose

theorem selectedXiFVLaw_isMartingaleLaw
    (Ξ : Measure RankedMass) [IsFiniteMeasure Ξ]
    (sRate : ℕ → ℝ) (hs0 : sRate 0 = 0) (hs_nn : ∀ k, 0 ≤ sRate k)
    (hs_sum : Summable fun k : ℕ => (k : ℝ) * sRate k)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    IsSelectedXiFVMartingaleLaw Ξ sRate x
      (selectedXiFVLaw Ξ sRate hs0 hs_nn hs_sum hx : Measure (HalfLineCadlag ℝ)) :=
  (existsUnique_selectedXiFVMartingaleLaw Ξ sRate hs0 hs_nn hs_sum hx).exists.choose_spec

/-- Theorem 1 (Cannings with selection): full half-line Skorokhod `J₁`
weak convergence of potential-parent selected Cannings chains to the selected `Ξ`-Fleming–Viot
process.

Source: gonzalez_casanova_spano2018, Proposition 3.4, Eqs. 23–24, pp. 17–18. -/
theorem potentialParentCannings_halfLineJ1_tendsto_selectedXiFV
    {Ξ : Measure RankedMass} [IsFiniteMeasure Ξ]
    {sRate : ℕ → ℝ} (hs0 : sRate 0 = 0) (hs_nn : ∀ k, 0 ≤ sRate k)
    (hs_sum : Summable fun k : ℕ => (k : ℝ) * sRate k)
    {Ω : ℕ → Type*} [∀ m, Fintype (Ω m)]
    (K : ℕ → ℕ) (M : ∀ m, CanningsModel (K m) (Ω m)) (c : ℕ → ℝ)
    (hK : Tendsto (fun m => (K m : ℝ)) atTop atTop)
    (hc_pos : ∀ m, 0 < c m) (hc_zero : Tendsto c atTop (𝓝 0))
    (q : ℕ → ℕ → ℝ) (hq0 : ∀ m k, 0 ≤ q m k) (hq1 : ∀ m, HasSum (q m) 1)
    (hpart : ∀ (n : ℕ) (σ : Finpartition (Finset.univ : Finset (Fin n))),
      Tendsto (fun m =>
        ((M m).ancestralMatrix (Fin n) ⊥ σ - if σ = ⊥ then 1 else 0) / c m)
        atTop (𝓝 ((xiPartitionChain (α := Fin n) Ξ).Q ⊥ σ)))
    (hq_pt : ∀ k, 1 ≤ k → Tendsto (fun m => q m k / c m) atTop (𝓝 (sRate k)))
    (hq_tot : Tendsto (fun m => (1 - q m 0) / c m) atTop (𝓝 (∑' k, sRate k)))
    (x0 : ∀ m, Fin (K m + 1)) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hx0 : Tendsto (fun m => countFreq (K m) (x0 m)) atTop (𝓝 x)) :
    Tendsto (fun m =>
      observedGridProbLaw (potentialParentCanningsChain (M m) (q m) (hq0 m) (hq1 m))
        (hc_pos m) (x0 m) (countFreq (K m)))
      atTop (𝓝 (selectedXiFVLaw Ξ sRate hs0 hs_nn hs_sum hx)) := by
  have hblock := canningsBlockRate_tendsto_of_partition_tendsto K M c hK hpart
  have hgen := uniform_polyGen_tendsto_of_monomialGen_tendsto
    (fun m => potentialParentCanningsChain (M m) (q m) (hq0 m) (hq1 m))
    (fun m => countFreq (K m)) c
    (potentialParentCannings_uniform_monomialGen_tendsto hs0 hs_nn hs_sum K M c hK hc_pos
      hc_zero q hq0 hq1 hblock hq_pt hq_tot)
  exact halfLineJ1_tendsto_selectedXiFV_of_polyGen_tendsto hs0 hs_nn hs_sum
    (fun m => potentialParentCanningsChain (M m) (q m) (hq0 m) (hq1 m))
    x0 (fun m => countFreq (K m)) (fun m => countFreq_mem (K m))
    c hc_pos hc_zero hx0 hgen (selectedXiFVLaw_isMartingaleLaw Ξ sRate hs0 hs_nn hs_sum hx)

/-- Theorem 2 (haploid Wright–Fisher with selection): full half-line Skorokhod `J₁`
weak convergence of potential-parent selected haploid Wright–Fisher chains (`M = N`, clock `1 / N`)
to the selected Wright–Fisher diffusion (`Ξ = δ_0`).

Source: gonzalez_casanova_spano2018, Proposition 3.4, Eqs. 23–24, pp. 17–18. -/
theorem potentialParentWFHaploid_halfLineJ1_tendsto_selectedXiFV
    {sRate : ℕ → ℝ} (hs0 : sRate 0 = 0) (hs_nn : ∀ k, 0 ≤ sRate k)
    (hs_sum : Summable fun k : ℕ => (k : ℝ) * sRate k)
    (q : ℕ → ℕ → ℝ) (hq0 : ∀ m k, 0 ≤ q m k) (hq1 : ∀ m, HasSum (q m) 1)
    (hq_pt : ∀ k, 1 ≤ k → Tendsto (fun m => ((m + 2 : ℕ) : ℝ) * q m k) atTop (𝓝 (sRate k)))
    (hq_tot : Tendsto (fun m => ((m + 2 : ℕ) : ℝ) * (1 - q m 0)) atTop (𝓝 (∑' k, sRate k)))
    (x0 : ∀ m, Fin (m + 2 + 1)) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hx0 : Tendsto (fun m => countFreq (m + 2) (x0 m)) atTop (𝓝 x)) :
    Tendsto (fun m =>
      observedGridProbLaw (potentialParentCanningsChain (wfModel (m + 2)) (q m) (hq0 m) (hq1 m))
        (by positivity : (0 : ℝ) < 1 / ((m + 2 : ℕ) : ℝ)) (x0 m) (countFreq (m + 2)))
      atTop (𝓝 (selectedXiFVLaw (Measure.dirac kingmanMass) sRate hs0 hs_nn hs_sum hx)) := by
  have hK : Tendsto (fun m => ((m + 2 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)
  have hc_zero : Tendsto (fun m => 1 / ((m + 2 : ℕ) : ℝ)) atTop (𝓝 0) :=
    hK.inv_tendsto_atTop.congr fun m => by simp [one_div]
  refine potentialParentCannings_halfLineJ1_tendsto_selectedXiFV hs0 hs_nn hs_sum
    (fun m => m + 2) (fun m => wfModel (m + 2)) (fun m => 1 / ((m + 2 : ℕ) : ℝ))
    hK (fun m => by positivity) hc_zero q hq0 hq1
    (wfModel_partition_tendsto_kingman (fun m => m + 2) hK)
    (fun k hk => (hq_pt k hk).congr fun m => by rw [div_div_eq_mul_div, div_one, mul_comm])
    (hq_tot.congr fun m => by rw [div_div_eq_mul_div, div_one, mul_comm])
    x0 hx hx0

/-- Theorem 3 (diploid Wright–Fisher with selection): full half-line Skorokhod `J₁`
weak convergence of potential-parent selected diploid Wright–Fisher chains (`2N` gene copies,
`wfDiploid N`, clock `1 / (2N)`) to the selected Wright–Fisher diffusion (`Ξ = δ_0`).

Source: gonzalez_casanova_spano2018, Proposition 3.4, Eqs. 23–24, pp. 17–18; ewens2004, sec. 3.2. -/
theorem potentialParentWFDiploid_halfLineJ1_tendsto_selectedXiFV
    {sRate : ℕ → ℝ} (hs0 : sRate 0 = 0) (hs_nn : ∀ k, 0 ≤ sRate k)
    (hs_sum : Summable fun k : ℕ => (k : ℝ) * sRate k)
    (q : ℕ → ℕ → ℝ) (hq0 : ∀ m k, 0 ≤ q m k) (hq1 : ∀ m, HasSum (q m) 1)
    (hq_pt : ∀ k, 1 ≤ k →
      Tendsto (fun m => ((2 * (m + 1) : ℕ) : ℝ) * q m k) atTop (𝓝 (sRate k)))
    (hq_tot : Tendsto (fun m => ((2 * (m + 1) : ℕ) : ℝ) * (1 - q m 0)) atTop (𝓝 (∑' k, sRate k)))
    (x0 : ∀ m, Fin (2 * (m + 1) + 1)) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hx0 : Tendsto (fun m => countFreq (2 * (m + 1)) (x0 m)) atTop (𝓝 x)) :
    (∀ N : ℕ, (wfModel (2 * N)).countKernel = wfDiploid N) ∧
    Tendsto (fun m =>
      observedGridProbLaw
        (potentialParentCanningsChain (wfModel (2 * (m + 1))) (q m) (hq0 m) (hq1 m))
        (by positivity : (0 : ℝ) < 1 / ((2 * (m + 1) : ℕ) : ℝ)) (x0 m) (countFreq (2 * (m + 1))))
      atTop (𝓝 (selectedXiFVLaw (Measure.dirac kingmanMass) sRate hs0 hs_nn hs_sum hx)) := by
  refine ⟨fun N => wfModel_countKernel (2 * N), ?_⟩
  have hK : Tendsto (fun m => ((2 * (m + 1) : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp
      (tendsto_atTop_mono (f := id) (fun m => by simp only [id]; omega) tendsto_id)
  have hc_zero : Tendsto (fun m => 1 / ((2 * (m + 1) : ℕ) : ℝ)) atTop (𝓝 0) :=
    hK.inv_tendsto_atTop.congr fun m => by simp [one_div]
  refine potentialParentCannings_halfLineJ1_tendsto_selectedXiFV hs0 hs_nn hs_sum
    (fun m => 2 * (m + 1)) (fun m => wfModel (2 * (m + 1)))
    (fun m => 1 / ((2 * (m + 1) : ℕ) : ℝ))
    hK (fun m => by positivity) hc_zero q hq0 hq1
    (wfModel_partition_tendsto_kingman (fun m => 2 * (m + 1)) hK)
    (fun k hk => (hq_pt k hk).congr fun m => by rw [div_div_eq_mul_div, div_one, mul_comm])
    (hq_tot.congr fun m => by rw [div_div_eq_mul_div, div_one, mul_comm])
    x0 hx hx0

/-- Diploid contrast: using unadjusted haploid selection scaling `N * q_N → s` on the diploid
`2N` chain at the diploid coalescence clock `1 / (2N)` doubles the limiting selection rates to
`2 s`.

Source: ewens2004, sec. 3.2; gonzalez_casanova_spano2018, Prop. 3.4. -/
theorem potentialParentWFDiploid_unadjusted_doubles_selection
    {sRate : ℕ → ℝ} (hs0 : sRate 0 = 0) (hs_nn : ∀ k, 0 ≤ sRate k)
    (hs_sum : Summable fun k : ℕ => (k : ℝ) * sRate k)
    (q : ℕ → ℕ → ℝ) (hq0 : ∀ m k, 0 ≤ q m k) (hq1 : ∀ m, HasSum (q m) 1)
    (hq_pt : ∀ k, 1 ≤ k →
      Tendsto (fun m => ((m + 1 : ℕ) : ℝ) * q m k) atTop (𝓝 (sRate k)))
    (hq_tot : Tendsto (fun m => ((m + 1 : ℕ) : ℝ) * (1 - q m 0)) atTop (𝓝 (∑' k, sRate k)))
    (x0 : ∀ m, Fin (2 * (m + 1) + 1)) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hx0 : Tendsto (fun m => countFreq (2 * (m + 1)) (x0 m)) atTop (𝓝 x)) :
    Tendsto (fun m =>
      observedGridProbLaw
        (potentialParentCanningsChain (wfModel (2 * (m + 1))) (q m) (hq0 m) (hq1 m))
        (by positivity : (0 : ℝ) < 1 / ((2 * (m + 1) : ℕ) : ℝ)) (x0 m) (countFreq (2 * (m + 1))))
      atTop (𝓝 (selectedXiFVLaw (Measure.dirac kingmanMass) (fun k => 2 * sRate k)
        (by simp [hs0]) (fun k => mul_nonneg (by norm_num) (hs_nn k))
        ((hs_sum.mul_left 2).congr fun k => by ring) hx)) := by
  refine (potentialParentWFDiploid_halfLineJ1_tendsto_selectedXiFV
    (sRate := fun k => 2 * sRate k) (by simp [hs0])
    (fun k => mul_nonneg (by norm_num) (hs_nn k))
    ((hs_sum.mul_left 2).congr fun k => by ring)
    q hq0 hq1 (fun k hk => ?_) ?_ x0 hx hx0).2
  · have h := (hq_pt k hk).const_mul 2
    exact h.congr fun m => by push_cast; ring
  · have h := hq_tot.const_mul 2
    rw [← tsum_mul_left] at h
    exact h.congr fun m => by push_cast; ring

end MartingaleClosureAndConvergence

end Rhone.Coalescent
