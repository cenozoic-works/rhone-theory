/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.Structured.IslandMoranFactorialDuality
public import Rhone.Coalescent.CanningsBlockDuality
public import Rhone.Coalescent.WrightFisherMomentDuality
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Nat.Choose.Multinomial

/-! # Falling-factorial duality for the Wright–Fisher island -/

@[expose] public section

noncomputable section

namespace Rhone.Coalescent

open Finset

theorem binom_descFactorial_moment (N n : ℕ) (y : ℝ) :
    ∑ r ∈ range (N + 1), (N.choose r : ℝ) * y ^ r * (1 - y) ^ (N - r) * (r.descFactorial n : ℝ) =
      (N.descFactorial n : ℝ) * y ^ n := by
  rcases Nat.lt_or_ge N n with h | h
  · have h0 : N.descFactorial n = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr h
    rw [h0]
    simp only [Nat.cast_zero, zero_mul]
    refine Finset.sum_eq_zero fun r hr => ?_
    have : r.descFactorial n = 0 :=
      Nat.descFactorial_eq_zero_iff_lt.mpr (by have := Finset.mem_range.mp hr; omega)
    simp [this]
  · obtain ⟨L, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [show n + L + 1 = n + (L + 1) by ring, Finset.sum_range_add]
    have h1 : ∑ x ∈ range n, ((n + L).choose x : ℝ) * y ^ x * (1 - y) ^ (n + L - x) *
        (x.descFactorial n : ℝ) = 0 := by
      refine Finset.sum_eq_zero fun r hr => ?_
      have : r.descFactorial n = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (Finset.mem_range.mp hr)
      simp [this]
    rw [h1, zero_add]
    have h2 : ∀ s ∈ range (L + 1), ((n + L).choose (n + s) : ℝ) * y ^ (n + s) *
        (1 - y) ^ (n + L - (n + s)) * ((n + s).descFactorial n : ℝ) =
        ((n + L).descFactorial n : ℝ) * y ^ n * ((L.choose s : ℝ) * y ^ s * (1 - y) ^ (L - s)) := by
      intro s hs
      have hc : (n + L).choose (n + s) * (n + s).choose n = (n + L).choose n * L.choose s := by
        have := Nat.choose_mul (n := n + L) (k := n + s) (s := n) (by omega)
        simpa using this
      have e1 : ((n + s).descFactorial n : ℝ) = (n.factorial : ℝ) * ((n + s).choose n : ℝ) := by
        rw [Nat.descFactorial_eq_factorial_mul_choose]; push_cast; ring
      have e2 : ((n + L).descFactorial n : ℝ) = (n.factorial : ℝ) * ((n + L).choose n : ℝ) := by
        rw [Nat.descFactorial_eq_factorial_mul_choose]; push_cast; ring
      have hc' : ((n + L).choose (n + s) : ℝ) * ((n + s).choose n : ℝ) =
          ((n + L).choose n : ℝ) * (L.choose s : ℝ) := by exact_mod_cast hc
      rw [show n + L - (n + s) = L - s by omega, e1, e2, pow_add]
      linear_combination (n.factorial : ℝ) * y ^ n * y ^ s * (1 - y) ^ (L - s) * hc'
    rw [Finset.sum_congr rfl h2, ← Finset.mul_sum]
    have h3 := (add_pow y (1 - y) L).symm
    simp only [add_sub_cancel, one_pow] at h3
    have h4 : ∑ s ∈ range (L + 1), (L.choose s : ℝ) * y ^ s * (1 - y) ^ (L - s) = 1 := by
      exact (Finset.sum_congr rfl fun s _ => by ring).trans h3
    rw [h4]; ring

def stirlingCoal (N s r : ℕ) : ℝ :=
  (Nat.stirlingSecond s r : ℝ) * (N.descFactorial r : ℝ) / (N : ℝ) ^ s

theorem deme_identity (N s k : ℕ) (hk : k ≤ N) :
    ∑ r : Fin (N + 1), stirlingCoal N s r * hh N k r = ((k : ℝ) / N) ^ s := by
  have h1 : ∀ r : Fin (N + 1), stirlingCoal N s r * hh N k r =
      (Nat.stirlingSecond s r : ℝ) * (k.descFactorial r : ℝ) / (N : ℝ) ^ s := by
    intro r
    have hNr : (N.descFactorial r : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.descFactorial_pos.mpr (Nat.lt_succ_iff.mp r.2)).ne'
    unfold stirlingCoal hh
    rw [div_mul_div_comm,
      show (Nat.stirlingSecond s r : ℝ) * (N.descFactorial r : ℝ) * (k.descFactorial r : ℝ) =
        ((Nat.stirlingSecond s r : ℝ) * (k.descFactorial r : ℝ)) * (N.descFactorial r : ℝ) by ring]
    exact mul_div_mul_right _ _ hNr
  simp only [h1]
  rw [← Finset.sum_div, div_pow]
  congr 1
  rw [Fin.sum_univ_eq_sum_range (fun r => (Nat.stirlingSecond s r : ℝ) * (k.descFactorial r : ℝ))
    (N + 1), ← sum_stirlingSecond_descFactorial_cast k s]
  have hA : ∑ r ∈ range (N + 1), (Nat.stirlingSecond s r : ℝ) * (k.descFactorial r : ℝ) =
      ∑ r ∈ range (N + s + 1), (Nat.stirlingSecond s r : ℝ) * (k.descFactorial r : ℝ) := by
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun r _ hr => ?_
    have : k < r := by have := Finset.mem_range.not.mp hr; omega
    rw [Nat.descFactorial_eq_zero_iff_lt.mpr this]; simp
  have hB : ∑ r ∈ range (s + 1), (Nat.stirlingSecond s r : ℝ) * (k.descFactorial r : ℝ) =
      ∑ r ∈ range (N + s + 1), (Nat.stirlingSecond s r : ℝ) * (k.descFactorial r : ℝ) := by
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun r _ hr => ?_
    have : s < r := by have := Finset.mem_range.not.mp hr; omega
    rw [Nat.stirlingSecond_eq_zero_of_lt this]; simp
  rw [hA, hB]

theorem hh_eq_canningsHypergeom (N : ℕ) (k n : Fin (N + 1)) :
    hh N k n = canningsHypergeom N k n := by
  simp only [hh, canningsHypergeom, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
  exact mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))

def ewSweepMoranModel (N : ℕ) (hN : 0 < N) (ψ : ℝ) (hψ0 : 0 ≤ ψ) (hψ1 : ψ ≤ 1) :
    MarkovChain.CanningsModel N (Fin N ⊕ (Fin N × Fin N)) where
  w := Sum.elim (fun _ => ψ / (N : ℝ)) (fun _ => (1 - ψ) / (N : ℝ) ^ 2)
  ν := Sum.elim (fun p k => if k = p then N else 0) (MarkovChain.moranOffspring N)
  w_nonneg ω := by
    rcases ω with _ | _
    · exact div_nonneg hψ0 (Nat.cast_nonneg _)
    · exact div_nonneg (sub_nonneg.mpr hψ1) (sq_nonneg _)
  sum_w := by
    have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, Fintype.card_prod, nsmul_eq_mul]
    push_cast
    field_simp
    ring
  sum_ν ω := by
    rcases ω with p | pd
    · simp
    · exact (MarkovChain.moranModel N hN).sum_ν pd
  exchangeable σ f := by
    refine Fintype.sum_equiv (σ.symm.sumCongr (σ.symm.prodCongr σ.symm)) _ _ ?_
    rintro (p | pd)
    · simp only [Equiv.sumCongr_apply, Sum.map_inl, Sum.elim_inl]
      refine congrArg (fun g => ψ / (N : ℝ) * f g) (funext fun k => ?_)
      simp only [Equiv.eq_symm_apply]
    · simp only [Equiv.sumCongr_apply, Sum.map_inr, Sum.elim_inr]
      refine congrArg (fun g => (1 - ψ) / (N : ℝ) ^ 2 * f g) (funext fun k => ?_)
      simp only [MarkovChain.moranOffspring, Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd,
        Equiv.eq_symm_apply]

section Island

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def binomPmf (N : ℕ) (y : ℝ) (r : ℕ) : ℝ := (N.choose r : ℝ) * y ^ r * (1 - y) ^ (N - r)

def wfIslandProb (N : ι → ℕ) (m : ι → ι → ℝ) (k : IslandState N) (i : ι) : ℝ :=
  ∑ j, m i j * (((k j : ℕ) : ℝ) / (N j : ℝ))

def wfIslandP (N : ι → ℕ) (m : ι → ι → ℝ) : Matrix (IslandState N) (IslandState N) ℝ :=
  fun k k' => ∏ i, binomPmf (N i) (wfIslandProb N m k i) (k' i)

def wfIslandQ (N : ι → ℕ) (m : ι → ι → ℝ) : Matrix (IslandState N) (IslandState N) ℝ :=
  fun n n' => ∑ f : (Σ i, Fin (n i)) → ι, (∏ a, m a.1 (f a)) *
    ∏ j, stirlingCoal (N j) (Finset.univ.filter (fun a => f a = j)).card (n' j)

theorem fwd_deme (N n : ℕ) (y : ℝ) (hn : n ≤ N) :
    ∑ r : Fin (N + 1), binomPmf N y r * hh N r n = y ^ n := by
  have hN : (N.descFactorial n : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.descFactorial_pos.mpr hn).ne'
  have h1 : ∀ r : Fin (N + 1), binomPmf N y r * hh N r n =
      (N.choose r : ℝ) * y ^ (r : ℕ) * (1 - y) ^ (N - r) * (r.val.descFactorial n : ℝ) /
        (N.descFactorial n : ℝ) := by
    intro r
    unfold binomPmf hh
    ring
  simp only [h1]
  rw [← Finset.sum_div, Fin.sum_univ_eq_sum_range
    (fun r => (N.choose r : ℝ) * y ^ r * (1 - y) ^ (N - r) * (r.descFactorial n : ℝ)) (N + 1),
    binom_descFactorial_moment]
  field_simp

theorem prod_pow_card {α : Type*} [Fintype α] (f : α → ι) (x : ι → ℝ) :
    ∏ j, x j ^ (Finset.univ.filter (fun a => f a = j)).card = ∏ a, x (f a) := by
  rw [← Finset.prod_fiberwise Finset.univ f (fun a => x (f a))]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Finset.prod_congr rfl (g := fun _ => x j) (fun a ha => by rw [(Finset.mem_filter.mp ha).2]),
    Finset.prod_const]

theorem wfIsland_P_apply (N : ι → ℕ) (m : ι → ι → ℝ) (k n : IslandState N) :
    (wfIslandP N m * islandH N) k n = ∏ i, wfIslandProb N m k i ^ (n i : ℕ) := by
  have h : (wfIslandP N m * islandH N) k n =
      ∑ k'' : IslandState N, ∏ i, binomPmf (N i) (wfIslandProb N m k i) (k'' i) *
        hh (N i) (k'' i) (n i) := by
    simp only [Matrix.mul_apply, wfIslandP, islandH, ← Finset.prod_mul_distrib]
  rw [h, ← Fintype.prod_sum (fun i (r : Fin (N i + 1)) =>
    binomPmf (N i) (wfIslandProb N m k i) r * hh (N i) r (n i))]
  exact Finset.prod_congr rfl fun i _ =>
    fwd_deme (N i) (n i) _ (Nat.lt_succ_iff.mp (n i).2)

theorem wfIsland_Q_apply (N : ι → ℕ) (m : ι → ι → ℝ) (k n : IslandState N) :
    (islandH N * (wfIslandQ N m).transpose) k n = ∏ i, wfIslandProb N m k i ^ (n i : ℕ) := by
  have h1 : (islandH N * (wfIslandQ N m).transpose) k n =
      ∑ f : (Σ i, Fin (n i)) → ι, (∏ a, m a.1 (f a)) *
        ∑ n' : IslandState N, ∏ j, (stirlingCoal (N j) (Finset.univ.filter
          (fun a => f a = j)).card (n' j) * hh (N j) (k j) (n' j)) := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, islandH, wfIslandQ, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun n' _ => ?_
    rw [Finset.prod_mul_distrib]
    ring
  rw [h1]
  have h2 : ∀ f : (Σ i, Fin (n i)) → ι,
      ∑ n' : IslandState N, ∏ j, (stirlingCoal (N j) (Finset.univ.filter
          (fun a => f a = j)).card (n' j) * hh (N j) (k j) (n' j)) =
      ∏ j, (((k j : ℕ) : ℝ) / (N j : ℝ)) ^ (Finset.univ.filter (fun a => f a = j)).card := by
    intro f
    rw [← Fintype.prod_sum (fun j (r : Fin (N j + 1)) =>
      stirlingCoal (N j) (Finset.univ.filter (fun a => f a = j)).card r * hh (N j) (k j) r)]
    refine Finset.prod_congr rfl fun j _ => ?_
    exact deme_identity (N j) _ (k j) (Nat.lt_succ_iff.mp (k j).2)
  simp only [h2, prod_pow_card]
  have h3 : ∀ f : (Σ i, Fin (n i)) → ι, (∏ a, m a.1 (f a)) *
      ∏ a, (((k (f a) : ℕ) : ℝ) / (N (f a) : ℝ)) =
      ∏ a, (m a.1 (f a) * (((k (f a) : ℕ) : ℝ) / (N (f a) : ℝ))) := fun f =>
    Finset.prod_mul_distrib.symm
  simp only [h3]
  rw [← Fintype.prod_sum (fun (a : Σ i, Fin (n i)) (j : ι) =>
    m a.1 j * (((k j : ℕ) : ℝ) / (N j : ℝ))), Fintype.prod_sigma]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp [wfIslandProb]

theorem wfIsland_step_duality (N : ι → ℕ) (m : ι → ι → ℝ) :
    wfIslandP N m * islandH N = islandH N * (wfIslandQ N m).transpose := by
  ext k n
  rw [wfIsland_P_apply, wfIsland_Q_apply]

theorem wfIsland_pow_duality (N : ι → ℕ) (m : ι → ι → ℝ) (t : ℕ) :
    wfIslandP N m ^ t * islandH N = islandH N * ((wfIslandQ N m) ^ t).transpose := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ', Matrix.mul_assoc, ih, ← Matrix.mul_assoc, wfIsland_step_duality,
      Matrix.mul_assoc, ← Matrix.transpose_mul, ← pow_succ]

/-- Source: berestycki2009, sec. 5.1.4, eq. (143), pp. 144–145. -/
theorem duality_pairs_wf_haploid_structure_discrete (N : ι → ℕ) (m : ι → ι → ℝ) (t : ℕ) :
    wfIslandP N m ^ t * islandH N = islandH N * ((wfIslandQ N m) ^ t).transpose :=
  wfIsland_pow_duality N m t

/-- Source: berestycki2009, sec. 5.1.4, eq. (143), pp. 144–145. -/
theorem duality_pairs_wf_diploid_structure_discrete (Nind : ι → ℕ) (m : ι → ι → ℝ) (t : ℕ) :
    wfIslandP (fun i => 2 * Nind i) m ^ t * islandH (fun i => 2 * Nind i) =
      islandH (fun i => 2 * Nind i) * ((wfIslandQ (fun i => 2 * Nind i) m) ^ t).transpose :=
  wfIsland_pow_duality (fun i => 2 * Nind i) m t

abbrev pureMigFEvent (ι : Type*) := ι × ι × Bool

def pureMigRate (M : ι → ℕ) (mu : ι → ι → ℝ) : pureMigFEvent ι → IslandState M → ℝ
  | (i, j, b) => fun k =>
      if j = i then 0 else if b then
        mu i j * (((M i : ℝ) - (k i : ℕ)) * ((k j : ℕ) : ℝ) / (M j : ℝ))
      else mu i j * (((k i : ℕ) : ℝ) * ((M j : ℝ) - (k j : ℕ)) / (M j : ℝ))

def pureMigShift (M : ι → ℕ) : pureMigFEvent ι → IslandState M → IslandState M
  | (i, _, b) => fun k => if b then cntUp M k i else cntDn M k i

omit [Fintype ι] in
theorem pureMigRate_nonneg (M : ι → ℕ) (mu : ι → ι → ℝ) (hmu : ∀ i j, 0 ≤ mu i j)
    (e : pureMigFEvent ι) (k : IslandState M) : 0 ≤ pureMigRate M mu e k :=
  moranRate_nonneg M mu hmu (Sum.inr e) k

def pureMigChain (M : ι → ℕ) (mu : ι → ι → ℝ) (hmu : ∀ i j, 0 ≤ mu i j) :
    MarkovChain.RateChain (IslandState M) :=
  jumpRateChain (pureMigRate M mu) (pureMigShift M) (pureMigRate_nonneg M mu hmu)

def pureMigDualRate (M : ι → ℕ) (mu : ι → ι → ℝ) : pureMigFEvent ι → IslandState M → ℝ
  | (i, j, b) => fun n =>
      if j = i then 0 else if b then
        mu i j * (((n i : ℕ) : ℝ) * ((n j : ℕ) : ℝ) / (M j : ℝ))
      else mu i j * (((n i : ℕ) : ℝ) * ((M j : ℝ) - (n j : ℕ)) / (M j : ℝ))

def pureMigDualShift (M : ι → ℕ) : pureMigFEvent ι → IslandState M → IslandState M
  | (i, j, b) => fun n => if b then cntDn M n i else cntUp M (cntDn M n i) j

omit [Fintype ι] in
theorem pureMigDualRate_nonneg (M : ι → ℕ) (mu : ι → ι → ℝ) (hmu : ∀ i j, 0 ≤ mu i j)
    (e : pureMigFEvent ι) (n : IslandState M) : 0 ≤ pureMigDualRate M mu e n :=
  moranDualRate_nonneg M mu hmu (Sum.inr e) n

def pureMigDualChain (M : ι → ℕ) (mu : ι → ι → ℝ) (hmu : ∀ i j, 0 ≤ mu i j) :
    MarkovChain.RateChain (IslandState M) :=
  jumpRateChain (pureMigDualRate M mu) (pureMigDualShift M) (pureMigDualRate_nonneg M mu hmu)

theorem pureMig_intertwine (M : ι → ℕ) (mu : ι → ι → ℝ) :
    jumpQ (pureMigRate M mu) (pureMigShift M) * islandH M =
      islandH M * (jumpQ (pureMigDualRate M mu) (pureMigDualShift M)).transpose := by
  ext k n
  have L : (jumpQ (pureMigRate M mu) (pureMigShift M) * islandH M) k n =
      ∑ e, pureMigRate M mu e k * (islandH M (pureMigShift M e k) n - islandH M k n) := by
    rw [← jumpQ_mulVec (pureMigRate M mu) (pureMigShift M) (fun k' => islandH M k' n) k]
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  have R : (islandH M * (jumpQ (pureMigDualRate M mu) (pureMigDualShift M)).transpose) k n =
      ∑ e, pureMigDualRate M mu e n *
        (islandH M k (pureMigDualShift M e n) - islandH M k n) := by
    rw [← jumpQ_mulVec (pureMigDualRate M mu) (pureMigDualShift M) (fun n' => islandH M k n') n]
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm]
  rw [L, R]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, pureMigRate, pureMigShift,
    pureMigDualRate, pureMigDualShift, ite_true, Bool.false_eq_true, ite_false]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases hji : j = i
  · simp [hji]
  · simp only [hji, ite_false]
    have hxk : (k i : ℕ) ≤ M i := Nat.lt_succ_iff.mp (k i).2
    have hzk : (k j : ℕ) ≤ M j := Nat.lt_succ_iff.mp (k j).2
    have hyn : (n i : ℕ) ≤ M i := Nat.lt_succ_iff.mp (n i).2
    have hwn : (n j : ℕ) ≤ M j := Nat.lt_succ_iff.mp (n j).2
    have hU : islandH M (cntUp M k i) n = hh (M i) (min ((k i : ℕ) + 1) (M i)) (n i) *
        hh (M j) (k j) (n j) * resTwo M k n i j := by
      rw [islandH_two M k n _ _ i j hji (fun l hl _ => cntUp_ne M k hl) (fun l _ _ => rfl),
        cntUp_val, cntUp_ne M k hji]
    have hD : islandH M (cntDn M k i) n = hh (M i) ((k i : ℕ) - 1) (n i) *
        hh (M j) (k j) (n j) * resTwo M k n i j := by
      rw [islandH_two M k n _ _ i j hji (fun l hl _ => cntDn_ne M k hl) (fun l _ _ => rfl),
        cntDn_val, cntDn_ne M k hji]
    have hN : islandH M k (cntDn M n i) = hh (M i) (k i) ((n i : ℕ) - 1) *
        hh (M j) (k j) (n j) * resTwo M k n i j := by
      rw [islandH_two M k n _ _ i j hji (fun l _ _ => rfl) (fun l hl _ => cntDn_ne M n hl),
        cntDn_val, cntDn_ne M n hji]
    have hV : islandH M k (cntUp M (cntDn M n i) j) = hh (M i) (k i) ((n i : ℕ) - 1) *
        hh (M j) (k j) (min ((n j : ℕ) + 1) (M j)) * resTwo M k n i j := by
      rw [islandH_two M k n _ _ i j hji (fun l _ _ => rfl)
        (fun l hl hlj => by rw [cntUp_ne M _ hlj, cntDn_ne M n hl]),
        cntUp_val, cntUp_ne M _ (Ne.symm hji), cntDn_val, cntDn_ne M n hji]
    have h0 : islandH M k n = hh (M i) (k i) (n i) * hh (M j) (k j) (n j) *
        resTwo M k n i j :=
      islandH_two M k n _ _ i j hji (fun l _ _ => rfl) (fun l _ _ => rfl)
    have key := mig_nat (M i) (M j) (k i) (k j) (n i) (n j) hxk hzk hyn hwn
    rw [hU, hD, hN, hV, h0]
    linear_combination (mu i j * resTwo M k n i j) * key

theorem pureMig_momentDuality (M : ι → ℕ) (mu : ι → ι → ℝ) (hmu : ∀ i j, 0 ≤ mu i j) :
    (pureMigChain M mu hmu).MomentDuality (pureMigDualChain M mu hmu) (islandH M) :=
  MarkovChain.RateChain.MomentDuality.of_generator (pureMig_intertwine M mu)

def pureMigP (M : ι → ℕ) (mu : ι → ι → ℝ) (hmu : ∀ i j, 0 ≤ mu i j) :
    Matrix (IslandState M) (IslandState M) ℝ :=
  (pureMigChain M mu hmu).semigroup 1

def pureMigQ (M : ι → ℕ) (mu : ι → ι → ℝ) (hmu : ∀ i j, 0 ≤ mu i j) :
    Matrix (IslandState M) (IslandState M) ℝ :=
  (pureMigDualChain M mu hmu).semigroup 1

theorem pureMig_step_duality (M : ι → ℕ) (mu : ι → ι → ℝ) (hmu : ∀ i j, 0 ≤ mu i j) :
    pureMigP M mu hmu * islandH M = islandH M * (pureMigQ M mu hmu).transpose :=
  (pureMig_momentDuality M mu hmu).semigroup_mul 1

theorem pureMigP_zero (M : ι → ℕ) (h0 : ∀ _ _ : ι, (0 : ℝ) ≤ 0) :
    pureMigP M (fun _ _ => 0) h0 = 1 := by
  have hQ : (pureMigChain M (fun _ _ => 0) h0).Q = 0 := by
    ext k k'
    simp only [pureMigChain, jumpRateChain, jumpQ, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun e _ => ?_
    rcases e with ⟨i, j, b⟩
    simp [pureMigRate]
  simp only [pureMigP, MarkovChain.RateChain.semigroup, hQ, smul_zero, NormedSpace.exp_zero]

theorem pureMigQ_zero (M : ι → ℕ) (h0 : ∀ _ _ : ι, (0 : ℝ) ≤ 0) :
    pureMigQ M (fun _ _ => 0) h0 = 1 := by
  have hQ : (pureMigDualChain M (fun _ _ => 0) h0).Q = 0 := by
    ext n n'
    simp only [pureMigDualChain, jumpRateChain, jumpQ, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun e _ => ?_
    rcases e with ⟨i, j, b⟩
    simp [pureMigDualRate]
  simp only [pureMigQ, MarkovChain.RateChain.semigroup, hQ, smul_zero, NormedSpace.exp_zero]

def canningsProdP (M : ι → ℕ) {Ω : ι → Type*} [∀ i, Fintype (Ω i)]
    (C : ∀ i, MarkovChain.CanningsModel (M i) (Ω i)) :
    Matrix (IslandState M) (IslandState M) ℝ :=
  fun k k' => ∏ i, (C i).countChain.P (k i) (k' i)

def canningsProdQ (M : ι → ℕ) {Ω : ι → Type*} [∀ i, Fintype (Ω i)]
    (C : ∀ i, MarkovChain.CanningsModel (M i) (Ω i)) :
    Matrix (IslandState M) (IslandState M) ℝ :=
  fun n n' => ∏ i, (canningsAncestralChain (C i)).P (n i) (n' i)

theorem canningsProd_step_duality (M : ι → ℕ) {Ω : ι → Type*} [∀ i, Fintype (Ω i)]
    (C : ∀ i, MarkovChain.CanningsModel (M i) (Ω i)) :
    canningsProdP M C * islandH M = islandH M * (canningsProdQ M C).transpose := by
  ext k n
  have hL : (canningsProdP M C * islandH M) k n =
      ∏ i, ∑ r : Fin (M i + 1), (C i).countChain.P (k i) r * hh (M i) r (n i) := by
    have h1 : (canningsProdP M C * islandH M) k n =
        ∑ k' : IslandState M, ∏ i, ((C i).countChain.P (k i) (k' i) *
          hh (M i) (k' i) (n i)) := by
      simp only [Matrix.mul_apply, canningsProdP, islandH, ← Finset.prod_mul_distrib]
    rw [h1, ← Fintype.prod_sum (fun i (r : Fin (M i + 1)) =>
      (C i).countChain.P (k i) r * hh (M i) r (n i))]
  have hR : (islandH M * (canningsProdQ M C).transpose) k n =
      ∏ i, ∑ r : Fin (M i + 1), hh (M i) (k i) r *
        (canningsAncestralChain (C i)).P (n i) r := by
    have h1 : (islandH M * (canningsProdQ M C).transpose) k n =
        ∑ n' : IslandState M, ∏ i, (hh (M i) (k i) (n' i) *
          (canningsAncestralChain (C i)).P (n i) (n' i)) := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, islandH, canningsProdQ,
        ← Finset.prod_mul_distrib]
    rw [h1, ← Fintype.prod_sum (fun i (r : Fin (M i + 1)) =>
      hh (M i) (k i) r * (canningsAncestralChain (C i)).P (n i) r)]
  rw [hL, hR]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hd := congrFun (congrFun (cannings_blockCount_duality (C i)).step (k i)) (n i)
  simp only [Matrix.mul_apply, Matrix.transpose_apply] at hd
  simp only [hh_eq_canningsHypergeom]
  exact hd

def canningsIslandP (M : ι → ℕ) {Ω : ι → Type*} [∀ i, Fintype (Ω i)]
    (C : ∀ i, MarkovChain.CanningsModel (M i) (Ω i)) (mu : ι → ι → ℝ)
    (hmu : ∀ i j, 0 ≤ mu i j) :
    Matrix (IslandState M) (IslandState M) ℝ :=
  canningsProdP M C * pureMigP M mu hmu

def canningsIslandQ (M : ι → ℕ) {Ω : ι → Type*} [∀ i, Fintype (Ω i)]
    (C : ∀ i, MarkovChain.CanningsModel (M i) (Ω i)) (mu : ι → ι → ℝ)
    (hmu : ∀ i j, 0 ≤ mu i j) :
    Matrix (IslandState M) (IslandState M) ℝ :=
  pureMigQ M mu hmu * canningsProdQ M C

theorem canningsIslandP_zero_mig (M : ι → ℕ) {Ω : ι → Type*} [∀ i, Fintype (Ω i)]
    (C : ∀ i, MarkovChain.CanningsModel (M i) (Ω i)) (h0 : ∀ _ _ : ι, (0 : ℝ) ≤ 0) :
    canningsIslandP M C (fun _ _ => 0) h0 = canningsProdP M C := by
  rw [canningsIslandP, pureMigP_zero, Matrix.mul_one]

theorem canningsIslandQ_zero_mig (M : ι → ℕ) {Ω : ι → Type*} [∀ i, Fintype (Ω i)]
    (C : ∀ i, MarkovChain.CanningsModel (M i) (Ω i)) (h0 : ∀ _ _ : ι, (0 : ℝ) ≤ 0) :
    canningsIslandQ M C (fun _ _ => 0) h0 = canningsProdQ M C := by
  rw [canningsIslandQ, pureMigQ_zero, Matrix.one_mul]

theorem canningsIsland_step_duality (M : ι → ℕ) {Ω : ι → Type*} [∀ i, Fintype (Ω i)]
    (C : ∀ i, MarkovChain.CanningsModel (M i) (Ω i)) (mu : ι → ι → ℝ)
    (hmu : ∀ i j, 0 ≤ mu i j) :
    canningsIslandP M C mu hmu * islandH M =
      islandH M * (canningsIslandQ M C mu hmu).transpose := by
  unfold canningsIslandP canningsIslandQ
  rw [Matrix.mul_assoc, pureMig_step_duality, ← Matrix.mul_assoc, canningsProd_step_duality,
    Matrix.mul_assoc, ← Matrix.transpose_mul]

theorem canningsIsland_pow_duality (M : ι → ℕ) {Ω : ι → Type*} [∀ i, Fintype (Ω i)]
    (C : ∀ i, MarkovChain.CanningsModel (M i) (Ω i)) (mu : ι → ι → ℝ)
    (hmu : ∀ i j, 0 ≤ mu i j) (t : ℕ) :
    canningsIslandP M C mu hmu ^ t * islandH M =
      islandH M * ((canningsIslandQ M C mu hmu) ^ t).transpose := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ', Matrix.mul_assoc, ih, ← Matrix.mul_assoc, canningsIsland_step_duality,
      Matrix.mul_assoc, ← Matrix.transpose_mul, ← pow_succ]

/-- Source: berestycki2009, sec. 5.1.4, eq. (143), pp. 144–145. -/
theorem duality_pairs_moran_structure_discrete (M : ι → ℕ) (hM : ∀ i, 0 < M i)
    (mu : ι → ι → ℝ) (hmu : ∀ i j, 0 ≤ mu i j) (t : ℕ) :
    canningsIslandP M (fun i => MarkovChain.moranModel (M i) (hM i)) mu hmu ^ t * islandH M =
      islandH M * ((canningsIslandQ M
        (fun i => MarkovChain.moranModel (M i) (hM i)) mu hmu) ^ t).transpose :=
  canningsIsland_pow_duality M (fun i => MarkovChain.moranModel (M i) (hM i)) mu hmu t

/-- Source: berestycki2009, sec. 5.1.4, eq. (143), pp. 144–145; mohle1999, Thm 1. -/
theorem duality_pairs_cannings_structure_discrete (M : ι → ℕ) {Ω : ι → Type*}
    [∀ i, Fintype (Ω i)] (C : ∀ i, MarkovChain.CanningsModel (M i) (Ω i))
    (mu : ι → ι → ℝ) (hmu : ∀ i j, 0 ≤ mu i j) (t : ℕ) :
    canningsIslandP M C mu hmu ^ t * islandH M =
      islandH M * ((canningsIslandQ M C mu hmu) ^ t).transpose :=
  canningsIsland_pow_duality M C mu hmu t

/-- Source: berestycki2009, sec. 5.1.4, eq. (143), pp. 144–145; cannings1974, sec. 3. -/
theorem duality_pairs_cannings_structure_sweepstakes (M : ι → ℕ) (hM : ∀ i, 0 < M i)
    (ψ : ι → ℝ) (hψ0 : ∀ i, 0 ≤ ψ i) (hψ1 : ∀ i, ψ i ≤ 1) (mu : ι → ι → ℝ)
    (hmu : ∀ i j, 0 ≤ mu i j) (t : ℕ) :
    canningsIslandP M
        (fun i => ewSweepMoranModel (M i) (hM i) (ψ i) (hψ0 i) (hψ1 i)) mu hmu ^ t *
        islandH M =
      islandH M * ((canningsIslandQ M
        (fun i => ewSweepMoranModel (M i) (hM i) (ψ i) (hψ0 i) (hψ1 i)) mu hmu) ^ t).transpose :=
  canningsIsland_pow_duality M
    (fun i => ewSweepMoranModel (M i) (hM i) (ψ i) (hψ0 i) (hψ1 i)) mu hmu t

end Island

end Rhone.Coalescent
