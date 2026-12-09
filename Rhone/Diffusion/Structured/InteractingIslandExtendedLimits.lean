/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Diffusion.Structured.InteractingIslandScalingLimits

/-!
# Interacting island extended Wright–Fisher scaling limits

Source: ewens2004, chs. 4–5; nagylaki1992, ch. 6; durrett2008, ch. 8; ethier_kurtz1986, chs. 4, 10;
felsenstein1971; birkner_blath_mohle_steinrucken_tams2009; berestycki2009. -/

@[expose] public section

namespace Rhone.Diffusion.InteractingIslandExtended

open Finset Filter Topology MvPolynomial

section Helpers

private theorem mul_le_one_of_Icc {a b : ℝ} (_ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) : a * b ≤ 1 :=
  (mul_le_mul ha1 hb1 hb0 zero_le_one).trans_eq (one_mul 1)

private theorem pderiv_comm {ι : Type*} (f : MvPolynomial ι ℝ) (g h : ι) :
    pderiv g (pderiv h f) = pderiv h (pderiv g f) := by
  classical
  ext m
  simp only [MvPolynomial.coeff_pderiv, Finsupp.add_apply, Finsupp.single_apply]
  by_cases hgh : g = h
  · subst hgh; rfl
  · rw [ite_eq_right (Ne.symm hgh), ite_eq_right hgh, add_zero, add_zero, add_right_comm]
    ring

private theorem finChain_expect_sum {S α : Type*} [Fintype S] (C : MarkovChain.FinChain S)
    (s : Finset α) (F : α → S → ℝ) (k : S) :
    C.expect (fun k' => ∑ a ∈ s, F a k') k = ∑ a ∈ s, C.expect (F a) k := by
  simp only [MarkovChain.FinChain.expect_apply, Finset.mul_sum]
  exact Finset.sum_comm

private theorem finChain_expect_const_mul {S : Type*} [Fintype S] (C : MarkovChain.FinChain S)
    (c : ℝ) (f : S → ℝ) (k : S) :
    C.expect (fun k' => c * f k') k = c * C.expect f k := by
  simp only [MarkovChain.FinChain.expect_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k' _ => by ring

end Helpers

section ProductMultinomialEngine

/-- Source: ewens2004, ch. 5; durrett2008, ch. 8. -/
abbrev GenSimplex (α : Type*) [Fintype α] [DecidableEq α] (N : ℕ) :=
  ↥(Finset.piAntidiag (Finset.univ : Finset α) N)

/-- Source: ewens2004, ch. 5. -/
theorem GenSimplex.sum {α : Type*} [Fintype α] [DecidableEq α] {N : ℕ}
    (k : GenSimplex α N) : ∑ a : α, k.val a = N :=
  (Finset.mem_piAntidiag.mp k.property).1

/-- Source: ewens2004, ch. 5. -/
theorem GenSimplex.sum_real {α : Type*} [Fintype α] [DecidableEq α] {N : ℕ}
    (k : GenSimplex α N) : ∑ a : α, (k.val a : ℝ) = (N : ℝ) := by
  exact_mod_cast k.sum

/-- Source: ewens2004, ch. 5; ethier_kurtz1986, ch. 10. -/
def probSimplex (α : Type*) [Fintype α] : Set (α → ℝ) :=
  {p | (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1}

/-- Source: ewens2004, ch. 5; ethier_kurtz1986, ch. 10. -/
theorem probSimplex_mem_unitCube {α : Type*} [Fintype α] {p : α → ℝ}
    (hp : p ∈ probSimplex α) : p ∈ unitCube α := fun a =>
  ⟨hp.1 a, (Finset.single_le_sum (f := p) (fun b _ => hp.1 b) (mem_univ a)).trans_eq hp.2⟩

/-- Source: ewens2004, ch. 5; durrett2008, ch. 8. -/
noncomputable def genGrid {α : Type*} [Fintype α] [DecidableEq α] {N : ℕ}
    (k : GenSimplex α N) : α → ℝ :=
  fun a => (k.val a : ℝ) / (N : ℝ)

/-- Source: ewens2004, ch. 5. -/
theorem genGrid_mem_probSimplex {α : Type*} [Fintype α] [DecidableEq α] {N : ℕ} (hN : 1 ≤ N)
    (k : GenSimplex α N) : genGrid k ∈ probSimplex α := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine ⟨fun a => by dsimp [genGrid]; positivity, ?_⟩
  dsimp only [genGrid]
  rw [← Finset.sum_div, k.sum_real, div_self hN0]

/-- Source: ewens2004, ch. 5. -/
theorem genGrid_mem_unitCube {α : Type*} [Fintype α] [DecidableEq α] {N : ℕ} (hN : 1 ≤ N)
    (k : GenSimplex α N) : genGrid k ∈ unitCube α :=
  probSimplex_mem_unitCube (genGrid_mem_probSimplex hN k)

/-- Source: ewens2004, ch. 5; durrett2008, ch. 8. -/
noncomputable def genMultinomProb {α : Type*} [Fintype α] [DecidableEq α]
    (N : ℕ) (p : α → ℝ) (k : GenSimplex α N) : ℝ :=
  (Nat.multinomial (Finset.univ : Finset α) k.val : ℝ) * ∏ a : α, p a ^ k.val a

/-- Source: ewens2004, ch. 5. -/
theorem genMultinomProb_nonneg {α : Type*} [Fintype α] [DecidableEq α] {N : ℕ} {p : α → ℝ}
    (hp : N = 0 ∨ ∀ a, 0 ≤ p a) (k : GenSimplex α N) :
    0 ≤ genMultinomProb N p k := by
  rcases hp with rfl | hp
  · have hk0 : ∀ a, k.val a = 0 := fun a =>
      Nat.eq_zero_of_le_zero
        ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ a)).trans_eq k.sum)
    simp [genMultinomProb, hk0]
  · unfold genMultinomProb
    exact mul_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg fun a _ => pow_nonneg (hp a) _)

/-- Source: ewens2004, ch. 5. -/
theorem genMultinomProb_sum {α : Type*} [Fintype α] [DecidableEq α] {N : ℕ} {p : α → ℝ}
    (hp : N = 0 ∨ ∑ a, p a = 1) :
    ∑ k : GenSimplex α N, genMultinomProb N p k = 1 := by
  have h := Finset.sum_pow_eq_sum_piAntidiag (Finset.univ : Finset α) p N
  rw [← Finset.sum_coe_sort (Finset.piAntidiag (Finset.univ : Finset α) N)] at h
  have h' : (∑ k : GenSimplex α N, genMultinomProb N p k) = (∑ a : α, p a) ^ N := by
    simpa [genMultinomProb] using h.symm
  rw [h']
  rcases hp with rfl | hp
  · simp
  · rw [hp, one_pow]

private noncomputable def genAllocCounts {α : Type*} [Fintype α] [DecidableEq α]
    (N : ℕ) (ω : Fin N → α) : GenSimplex α N := by
  refine ⟨fun a => (Finset.univ.filter fun t : Fin N => ω t = a).card,
    Finset.mem_piAntidiag.mpr ⟨?_, by simp⟩⟩
  simpa using Finset.sum_card_fiberwise_eq_card_filter
    (Finset.univ : Finset (Fin N)) (Finset.univ : Finset α) ω

private theorem sum_single_eq_genAllocCounts {α : Type*} [Fintype α] [DecidableEq α]
    (N : ℕ) (ω : Fin N → α) :
    (∑ t : Fin N, Finsupp.single (ω t) 1) =
      Finsupp.equivFunOnFinite.symm (genAllocCounts N ω).val := by
  ext a
  simp only [Finsupp.finsetSum_apply, Finsupp.single_apply, Finsupp.coe_equivFunOnFinite_symm,
    genAllocCounts, Finset.card_eq_sum_ones, Finset.sum_filter]

private theorem sum_genAlloc_prod_eq_multinom {α : Type*} [Fintype α] [DecidableEq α]
    (N : ℕ) (p : α → ℝ) (k : GenSimplex α N) :
    (∑ ω : Fin N → α,
      if genAllocCounts N ω = k then ∏ t, p (ω t) else 0) =
      genMultinomProb N p k := by
  classical
  let d : α →₀ ℕ := Finsupp.equivFunOnFinite.symm k.val
  have hd : d.sum (fun _ m => m) = N := by
    rw [d.sum_fintype (fun _ m => m) (by simp)]
    exact k.sum
  have heq (ω : Fin N → α) :
      (∑ t : Fin N, Finsupp.single (ω t) 1) = d ↔ genAllocCounts N ω = k := by
    rw [sum_single_eq_genAllocCounts]
    constructor
    · intro h
      apply Subtype.ext
      exact congrArg (fun x : α →₀ ℕ => (x : α → ℕ)) h
    · intro h
      rw [h]
  have hterm (ω : Fin N → α) :
      (∏ t : Fin N, p (ω t) • (X (ω t) : MvPolynomial α ℝ)).coeff d =
        if genAllocCounts N ω = k then ∏ t, p (ω t) else 0 := by
    have hm := monomial_sum_prod (R := ℝ) Finset.univ
      (fun t : Fin N => Finsupp.single (ω t) 1) (fun t => p (ω t))
    have hp : (∏ t : Fin N, p (ω t) • (X (ω t) : MvPolynomial α ℝ)) =
        monomial (∑ t : Fin N, Finsupp.single (ω t) 1) (∏ t, p (ω t)) := by
      simpa [X, smul_monomial, smul_eq_mul] using hm.symm
    simp only [hp, MvPolynomial.coeff_monomial, heq]
  have hc : ((∑ a : α, p a • (X a : MvPolynomial α ℝ)) ^ N).coeff d =
      genMultinomProb N p k := by
    rw [coeff_linearCombination_X_pow_of_fintype, ite_eq_left hd,
      Finsupp.multinomial_eq_of_support_subset (Finset.subset_univ d.support),
      d.prod_fintype (fun a m => p a ^ m) (by simp)]
    rfl
  have hexp := Fintype.sum_pow (fun a : α => p a • (X a : MvPolynomial α ℝ)) N
  have he := congrArg (fun q : MvPolynomial α ℝ => q.coeff d) hexp
  rw [MvPolynomial.coeff_sum] at he
  calc _ = ∑ ω : Fin N → α,
        (∏ t : Fin N, p (ω t) • (X (ω t) : MvPolynomial α ℝ)).coeff d :=
        Finset.sum_congr rfl fun ω _ => (hterm ω).symm
    _ = genMultinomProb N p k := he.symm.trans hc

private theorem genMultinom_expect_eq_alloc {α : Type*} [Fintype α] [DecidableEq α]
    (N : ℕ) (p : α → ℝ) (psi : GenSimplex α N → ℝ) :
    ∑ k : GenSimplex α N, genMultinomProb N p k * psi k =
      ∑ ω : Fin N → α, (∏ t : Fin N, p (ω t)) * psi (genAllocCounts N ω) := by
  simp_rw [← sum_genAlloc_prod_eq_multinom N p, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [Finset.sum_eq_single (genAllocCounts N ω)]
  · simp
  · intro k _ hk; simp [Ne.symm hk]
  · simp

private theorem genAlloc_expect_prod {α : Type*} [Fintype α]
    (N : ℕ) (p : α → ℝ) (f : Fin N → α → ℝ) :
    ∑ ω : Fin N → α, (∏ t : Fin N, p (ω t)) * (∏ t : Fin N, f t (ω t)) =
      ∏ t : Fin N, ∑ a : α, p a * f t a := by
  simp only [← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun (t : Fin N) (a : α) => p a * f t a)).symm

private def genCenteredInd {α : Type*} [DecidableEq α] (p : α → ℝ) (a b : α) : ℝ :=
  (if b = a then 1 else 0) - p a

private theorem genCenteredInd_sum_zero {α : Type*} [Fintype α] [DecidableEq α]
    {p : α → ℝ} (hp1 : ∑ a, p a = 1) (a : α) :
    ∑ b : α, p b * genCenteredInd p a b = 0 := by
  simp only [genCenteredInd, mul_sub, sum_sub_distrib, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', mem_univ, ite_true, ← sum_mul, hp1, one_mul, sub_self]

private theorem genCenteredInd_sum_two {α : Type*} [Fintype α] [DecidableEq α]
    {p : α → ℝ} (hp1 : ∑ a, p a = 1) (a b : α) :
    ∑ c : α, p c * (genCenteredInd p a c * genCenteredInd p b c) =
      p a * ((if a = b then 1 else 0) - p b) := by
  have hexp : ∀ c : α, p c * (genCenteredInd p a c * genCenteredInd p b c) =
      (if c = a then if c = b then p c else 0 else 0) -
        p b * (if c = a then p c else 0) -
        p a * (if c = b then p c else 0) +
        p a * p b * p c := by
    intro c
    dsimp only [genCenteredInd]
    split_ifs <;> ring
  simp_rw [hexp, sum_add_distrib, sum_sub_distrib, ← mul_sum, hp1, mul_one]
  have h1 : ∑ c : α, (if c = a then if c = b then p c else 0 else 0) =
      if a = b then p a else 0 := by
    rw [Finset.sum_eq_single a]
    · simp
    · intro c _ hca; simp [hca]
    · simp
  have h2 : ∑ c : α, (if c = a then p c else 0) = p a := by
    simp [Finset.sum_ite_eq']
  have h3 : ∑ c : α, (if c = b then p c else 0) = p b := by
    simp [Finset.sum_ite_eq']
  rw [h1, h2, h3]
  split_ifs <;> ring

private theorem abs_genCenteredInd_le_one {α : Type*} [Fintype α] [DecidableEq α]
    {p : α → ℝ} (hp : p ∈ probSimplex α) (a b : α) :
    |genCenteredInd p a b| ≤ 1 := by
  have hpa := probSimplex_mem_unitCube hp a
  dsimp only [genCenteredInd]
  split_ifs <;> exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem genAlloc_sub_eq_sum {α : Type*} [Fintype α] [DecidableEq α]
    (N : ℕ) (p : α → ℝ) (ω : Fin N → α) (a : α) :
    ((genAllocCounts N ω).val a : ℝ) - (N : ℝ) * p a =
      ∑ t : Fin N, genCenteredInd p a (ω t) := by
  have hcard : ((genAllocCounts N ω).val a : ℝ) =
      ∑ t : Fin N, (if ω t = a then (1 : ℝ) else 0) := by
    have hn : (genAllocCounts N ω).val a = ∑ t : Fin N, if ω t = a then 1 else 0 := by
      dsimp only [genAllocCounts]
      rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    exact_mod_cast hn
  rw [hcard]
  simp only [genCenteredInd, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Source: ewens2004, sec. 3.5; durrett2008, ch. 8. -/
theorem genMultinom_expect_freq {α : Type*} [Fintype α] [DecidableEq α]
    {N : ℕ} (hN : 1 ≤ N) {p : α → ℝ} (hp1 : ∑ a, p a = 1) (a : α) :
    ∑ k : GenSimplex α N, genMultinomProb N p k * (genGrid k a - p a) = 0 := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [genMultinom_expect_eq_alloc]
  have hdiff : ∀ ω : Fin N → α,
      genGrid (genAllocCounts N ω) a - p a =
        (∑ t : Fin N, genCenteredInd p a (ω t)) / (N : ℝ) := by
    intro ω
    rw [← genAlloc_sub_eq_sum N p ω a]
    dsimp only [genGrid]
    field_simp
  simp_rw [hdiff, ← mul_div_assoc, ← Finset.sum_div, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hzero : ∀ t : Fin N,
      ∑ ω : Fin N → α, (∏ s : Fin N, p (ω s)) * genCenteredInd p a (ω t) = 0 := by
    intro t
    let f : Fin N → α → ℝ := fun s b => if s = t then genCenteredInd p a b else 1
    have hprod : ∀ ω : Fin N → α, (∏ s : Fin N, f s (ω s)) = genCenteredInd p a (ω t) := by
      intro ω
      rw [Finset.prod_eq_single t]
      · simp [f]
      · intro s _ hs; simp [f, hs]
      · simp
    simp_rw [← hprod]
    rw [genAlloc_expect_prod]
    refine Finset.prod_eq_zero (mem_univ t) ?_
    simp [f, genCenteredInd_sum_zero hp1 a]
  simp [hzero]

/-- Source: ewens2004, sec. 3.5; durrett2008, ch. 8. -/
theorem genMultinom_cov_freq {α : Type*} [Fintype α] [DecidableEq α]
    {N : ℕ} (hN : 1 ≤ N) {p : α → ℝ} (hp1 : ∑ a, p a = 1) (a b : α) :
    ∑ k : GenSimplex α N, genMultinomProb N p k *
      ((genGrid k a - p a) * (genGrid k b - p b)) =
      p a * ((if a = b then 1 else 0) - p b) / (N : ℝ) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [genMultinom_expect_eq_alloc]
  have hdiff : ∀ ω : Fin N → α,
      (genGrid (genAllocCounts N ω) a - p a) * (genGrid (genAllocCounts N ω) b - p b) =
        (∑ t₁ : Fin N, ∑ t₂ : Fin N,
          genCenteredInd p a (ω t₁) * genCenteredInd p b (ω t₂)) / (N : ℝ) ^ 2 := by
    intro ω
    have ha : genGrid (genAllocCounts N ω) a - p a =
        (∑ t : Fin N, genCenteredInd p a (ω t)) / (N : ℝ) := by
      rw [← genAlloc_sub_eq_sum N p ω a]; dsimp [genGrid]; field_simp
    have hb : genGrid (genAllocCounts N ω) b - p b =
        (∑ t : Fin N, genCenteredInd p b (ω t)) / (N : ℝ) := by
      rw [← genAlloc_sub_eq_sum N p ω b]; dsimp [genGrid]; field_simp
    rw [ha, hb, div_mul_div_comm, ← sq, Finset.sum_mul_sum]
  simp_rw [hdiff, ← mul_div_assoc, ← Finset.sum_div, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hpair : ∀ t₁ t₂ : Fin N,
      ∑ ω : Fin N → α,
        (∏ s : Fin N, p (ω s)) * (genCenteredInd p a (ω t₁) * genCenteredInd p b (ω t₂)) =
        if t₁ = t₂ then p a * ((if a = b then 1 else 0) - p b) else 0 := by
    intro t₁ t₂
    by_cases ht : t₁ = t₂
    · subst ht
      rw [ite_eq_left rfl]
      let f : Fin N → α → ℝ := fun s c =>
        if s = t₁ then genCenteredInd p a c * genCenteredInd p b c else 1
      have hprod : ∀ ω : Fin N → α,
          (∏ s : Fin N, f s (ω s)) =
            genCenteredInd p a (ω t₁) * genCenteredInd p b (ω t₁) := by
        intro ω
        rw [Finset.prod_eq_single t₁]
        · simp [f]
        · intro s _ hs; simp [f, hs]
        · simp
      simp_rw [← hprod]
      rw [genAlloc_expect_prod, Finset.prod_eq_single t₁]
      · simp [f, genCenteredInd_sum_two hp1 a b]
      · intro s _ hs; simp [f, hs, hp1]
      · simp
    · rw [ite_eq_right ht]
      let f : Fin N → α → ℝ := fun s c =>
        if s = t₁ then genCenteredInd p a c else if s = t₂ then genCenteredInd p b c else 1
      have hprod : ∀ ω : Fin N → α,
          (∏ s : Fin N, f s (ω s)) =
            genCenteredInd p a (ω t₁) * genCenteredInd p b (ω t₂) := by
        intro ω
        rw [← Finset.mul_prod_erase univ (fun s => f s (ω s)) (mem_univ t₁)]
        have ht2 : t₂ ∈ univ.erase t₁ := mem_erase.mpr ⟨Ne.symm ht, mem_univ t₂⟩
        rw [← Finset.mul_prod_erase (univ.erase t₁) (fun s => f s (ω s)) ht2]
        have hrest : ∏ s ∈ (univ.erase t₁).erase t₂, f s (ω s) = 1 := by
          refine Finset.prod_eq_one fun s hs => ?_
          have hs2 : s ≠ t₂ := (mem_erase.mp hs).1
          have hs1 : s ≠ t₁ := (mem_erase.mp (mem_erase.mp hs).2).1
          simp [f, hs1, hs2]
        rw [hrest, mul_one]
        simp [f, Ne.symm ht]
      simp_rw [← hprod]
      rw [genAlloc_expect_prod]
      refine Finset.prod_eq_zero (mem_univ t₁) ?_
      simp [f, genCenteredInd_sum_zero hp1 a]
  have hsum : (∑ t₁ : Fin N, ∑ ω : Fin N → α,
      ∑ t₂ : Fin N, (∏ s : Fin N, p (ω s)) *
        (genCenteredInd p a (ω t₁) * genCenteredInd p b (ω t₂))) =
      (N : ℝ) * (p a * ((if a = b then 1 else 0) - p b)) := by
    have hinner : ∀ t₁ : Fin N,
        (∑ ω : Fin N → α, ∑ t₂ : Fin N,
          (∏ s : Fin N, p (ω s)) * (genCenteredInd p a (ω t₁) * genCenteredInd p b (ω t₂))) =
        p a * ((if a = b then 1 else 0) - p b) := by
      intro t₁
      rw [Finset.sum_comm]
      simp_rw [hpair t₁]
      simp [Finset.sum_ite_eq]
    simp [hinner]
  rw [hsum]
  field_simp

/-- Source: ewens2004, sec. 3.5; durrett2008, ch. 8. -/
theorem genMultinom_third_central_abs_le {α : Type*} [Fintype α] [DecidableEq α]
    {N : ℕ} (hN : 1 ≤ N) {p : α → ℝ} (hp : p ∈ probSimplex α) (a b c : α) :
    |∑ k : GenSimplex α N, genMultinomProb N p k *
      ((genGrid k a - p a) * (genGrid k b - p b) * (genGrid k c - p c))| ≤
      1 / (N : ℝ) ^ 2 := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hN0 : (N : ℝ) ≠ 0 := hNpos.ne'
  rw [genMultinom_expect_eq_alloc]
  have hdiff : ∀ ω : Fin N → α,
      (genGrid (genAllocCounts N ω) a - p a) *
        (genGrid (genAllocCounts N ω) b - p b) *
        (genGrid (genAllocCounts N ω) c - p c) =
        (∑ t₁ : Fin N, ∑ t₂ : Fin N, ∑ t₃ : Fin N,
          genCenteredInd p a (ω t₁) * genCenteredInd p b (ω t₂) *
            genCenteredInd p c (ω t₃)) / (N : ℝ) ^ 3 := by
    intro ω
    have ha : genGrid (genAllocCounts N ω) a - p a =
        (∑ t : Fin N, genCenteredInd p a (ω t)) / (N : ℝ) := by
      rw [← genAlloc_sub_eq_sum N p ω a]; dsimp [genGrid]; field_simp
    have hb : genGrid (genAllocCounts N ω) b - p b =
        (∑ t : Fin N, genCenteredInd p b (ω t)) / (N : ℝ) := by
      rw [← genAlloc_sub_eq_sum N p ω b]; dsimp [genGrid]; field_simp
    have hc : genGrid (genAllocCounts N ω) c - p c =
        (∑ t : Fin N, genCenteredInd p c (ω t)) / (N : ℝ) := by
      rw [← genAlloc_sub_eq_sum N p ω c]; dsimp [genGrid]; field_simp
    rw [ha, hb, hc]
    have hnum : (∑ t : Fin N, genCenteredInd p a (ω t)) *
        (∑ t : Fin N, genCenteredInd p b (ω t)) *
        (∑ t : Fin N, genCenteredInd p c (ω t)) =
        ∑ t₁ : Fin N, ∑ t₂ : Fin N, ∑ t₃ : Fin N,
          genCenteredInd p a (ω t₁) * genCenteredInd p b (ω t₂) *
            genCenteredInd p c (ω t₃) := by
      rw [Finset.sum_mul_sum]
      simp_rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun t₁ _ => Finset.sum_congr rfl fun t₂ _ => ?_
      rw [Finset.mul_sum]
    rw [div_mul_div_comm, div_mul_div_comm, hnum]
    congr 1
    ring
  simp_rw [hdiff, ← mul_div_assoc, ← Finset.sum_div, Finset.mul_sum]
  rw [abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (N : ℝ) ^ 3)]
  have htriple : ∀ t₁ t₂ t₃ : Fin N,
      |∑ ω : Fin N → α, (∏ s : Fin N, p (ω s)) *
        (genCenteredInd p a (ω t₁) * genCenteredInd p b (ω t₂) *
          genCenteredInd p c (ω t₃))| ≤
        if t₁ = t₂ ∧ t₂ = t₃ then 1 else 0 := by
    intro t₁ t₂ t₃
    by_cases h123 : t₁ = t₂ ∧ t₂ = t₃
    · rcases h123 with ⟨rfl, rfl⟩
      rw [ite_eq_left ⟨rfl, rfl⟩]
      have hsum1 : ∑ ω : Fin N → α, ∏ s : Fin N, p (ω s) = 1 := by
        rw [← Fintype.prod_sum]
        simp [hp.2]
      calc _ ≤ ∑ ω : Fin N → α, |(∏ s : Fin N, p (ω s)) *
            (genCenteredInd p a (ω t₁) * genCenteredInd p b (ω t₁) *
              genCenteredInd p c (ω t₁))| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ ω : Fin N → α, ∏ s : Fin N, p (ω s) := by
            refine Finset.sum_le_sum fun ω _ => ?_
            have hp0 : 0 ≤ ∏ s : Fin N, p (ω s) := Finset.prod_nonneg fun s _ => hp.1 (ω s)
            rw [abs_mul, abs_of_nonneg hp0, abs_mul, abs_mul]
            have hle1 : |genCenteredInd p a (ω t₁)| * |genCenteredInd p b (ω t₁)| *
                |genCenteredInd p c (ω t₁)| ≤ 1 := by
              have h1 := abs_genCenteredInd_le_one hp a (ω t₁)
              have h2 := abs_genCenteredInd_le_one hp b (ω t₁)
              have h3 := abs_genCenteredInd_le_one hp c (ω t₁)
              exact mul_le_one_of_Icc (by positivity)
                (mul_le_one_of_Icc (abs_nonneg _) h1 (abs_nonneg _) h2) (abs_nonneg _) h3
            exact mul_le_of_le_one_right hp0 hle1
        _ = 1 := hsum1
    · rw [ite_eq_right h123]
      have hzero : ∑ ω : Fin N → α, (∏ s : Fin N, p (ω s)) *
          (genCenteredInd p a (ω t₁) * genCenteredInd p b (ω t₂) *
            genCenteredInd p c (ω t₃)) = 0 := by
        let f : Fin N → α → ℝ := fun s g =>
          (if s = t₁ then genCenteredInd p a g else 1) *
          (if s = t₂ then genCenteredInd p b g else 1) *
          (if s = t₃ then genCenteredInd p c g else 1)
        have hprod : ∀ ω : Fin N → α,
            (∏ s : Fin N, f s (ω s)) =
              genCenteredInd p a (ω t₁) * genCenteredInd p b (ω t₂) *
                genCenteredInd p c (ω t₃) := by
          intro ω
          simp only [f, Finset.prod_mul_distrib, Finset.prod_ite_eq', mem_univ, ite_true]
        simp_rw [← hprod]
        rw [genAlloc_expect_prod]
        by_cases h12 : t₁ = t₂
        · refine Finset.prod_eq_zero (mem_univ t₃) ?_
          have h31 : t₃ ≠ t₁ := fun h => h123 ⟨h12, h12 ▸ h.symm⟩
          have h32 : t₃ ≠ t₂ := fun h => h123 ⟨h12, h.symm⟩
          simp [f, h31, h32, genCenteredInd_sum_zero hp.2 c]
        · by_cases h13 : t₁ = t₃
          · refine Finset.prod_eq_zero (mem_univ t₂) ?_
            have h21 : t₂ ≠ t₁ := Ne.symm h12
            have h23 : t₂ ≠ t₃ := fun h => h12 (h13.trans h.symm)
            simp [f, h21, h23, genCenteredInd_sum_zero hp.2 b]
          · refine Finset.prod_eq_zero (mem_univ t₁) ?_
            simp [f, h12, h13, genCenteredInd_sum_zero hp.2 a]
      rw [hzero, abs_zero]
  have hswap : (∑ ω : Fin N → α, ∑ t₁ : Fin N, ∑ t₂ : Fin N, ∑ t₃ : Fin N,
      (∏ s : Fin N, p (ω s)) *
        (genCenteredInd p a (ω t₁) * genCenteredInd p b (ω t₂) *
          genCenteredInd p c (ω t₃))) =
      ∑ t₁ : Fin N, ∑ t₂ : Fin N, ∑ t₃ : Fin N, ∑ ω : Fin N → α,
        (∏ s : Fin N, p (ω s)) *
          (genCenteredInd p a (ω t₁) * genCenteredInd p b (ω t₂) *
            genCenteredInd p c (ω t₃)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t₂ _ => Finset.sum_comm
  have hnum_le : |∑ ω : Fin N → α, ∑ t₁ : Fin N, ∑ t₂ : Fin N, ∑ t₃ : Fin N,
      (∏ s : Fin N, p (ω s)) *
        (genCenteredInd p a (ω t₁) * genCenteredInd p b (ω t₂) *
          genCenteredInd p c (ω t₃))| ≤ (N : ℝ) := by
    rw [hswap]
    calc _ ≤ ∑ t₁ : Fin N, ∑ t₂ : Fin N, ∑ t₃ : Fin N,
          |∑ ω : Fin N → α, (∏ s : Fin N, p (ω s)) *
            (genCenteredInd p a (ω t₁) * genCenteredInd p b (ω t₂) *
              genCenteredInd p c (ω t₃))| := by
          refine (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t₁ _ => ?_)
          exact (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t₂ _ =>
            abs_sum_le_sum_abs _ _)
      _ ≤ ∑ t₁ : Fin N, ∑ t₂ : Fin N, ∑ t₃ : Fin N,
            (if t₁ = t₂ ∧ t₂ = t₃ then (1 : ℝ) else 0) :=
          Finset.sum_le_sum fun t₁ _ => Finset.sum_le_sum fun t₂ _ =>
            Finset.sum_le_sum fun t₃ _ => htriple t₁ t₂ t₃
      _ = (N : ℝ) := by
          have h1 : ∀ t₁ : Fin N, ∑ t₂ : Fin N, ∑ t₃ : Fin N,
              (if t₁ = t₂ ∧ t₂ = t₃ then (1 : ℝ) else 0) = 1 := by
            intro t₁
            rw [Finset.sum_eq_single t₁]
            · simp [Finset.sum_ite_eq]
            · intro t₂ _ ht2; simp [Ne.symm ht2]
            · simp
          simp_rw [h1]
          simp
  calc _ ≤ (N : ℝ) / (N : ℝ) ^ 3 := div_le_div_of_nonneg_right hnum_le (by positivity)
    _ = 1 / (N : ℝ) ^ 2 := by field_simp

/-- Source: ewens2004, sec. 3.5; durrett2008, ch. 8. -/
theorem genMultinom_fourth_central_le {α : Type*} [Fintype α] [DecidableEq α]
    {N : ℕ} (hN : 1 ≤ N) {p : α → ℝ} (hp : p ∈ probSimplex α) (a : α) :
    ∑ k : GenSimplex α N, genMultinomProb N p k * (genGrid k a - p a) ^ 4 ≤
      3 / (N : ℝ) ^ 2 := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hN0 : (N : ℝ) ≠ 0 := hNpos.ne'
  rw [genMultinom_expect_eq_alloc]
  have hdiff : ∀ ω : Fin N → α,
      (genGrid (genAllocCounts N ω) a - p a) ^ 4 =
        (∑ t₁ : Fin N, ∑ t₂ : Fin N, ∑ t₃ : Fin N, ∑ t₄ : Fin N,
          genCenteredInd p a (ω t₁) * genCenteredInd p a (ω t₂) *
          genCenteredInd p a (ω t₃) * genCenteredInd p a (ω t₄)) / (N : ℝ) ^ 4 := by
    intro ω
    have ha : genGrid (genAllocCounts N ω) a - p a =
        (∑ t : Fin N, genCenteredInd p a (ω t)) / (N : ℝ) := by
      rw [← genAlloc_sub_eq_sum N p ω a]; dsimp [genGrid]; field_simp
    rw [ha, div_pow]
    congr 1
    have h4 : (∑ t : Fin N, genCenteredInd p a (ω t)) ^ 4 =
        (∑ t : Fin N, genCenteredInd p a (ω t)) * (∑ t : Fin N, genCenteredInd p a (ω t)) *
        (∑ t : Fin N, genCenteredInd p a (ω t)) * (∑ t : Fin N, genCenteredInd p a (ω t)) := by
      ring
    rw [h4, Finset.sum_mul_sum]
    simp_rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun t₁ _ => Finset.sum_congr rfl fun t₂ _ => ?_
    rw [mul_assoc (genCenteredInd p a (ω t₁) * genCenteredInd p a (ω t₂)), Finset.sum_mul_sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun t₃ _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun t₄ _ => by ring
  simp_rw [hdiff, ← mul_div_assoc, ← Finset.sum_div, Finset.mul_sum]
  have hquad : ∀ t₁ t₂ t₃ t₄ : Fin N,
      ∑ ω : Fin N → α, (∏ s : Fin N, p (ω s)) *
        (genCenteredInd p a (ω t₁) * genCenteredInd p a (ω t₂) *
          genCenteredInd p a (ω t₃) * genCenteredInd p a (ω t₄)) ≤
        (if t₁ = t₂ ∧ t₃ = t₄ then (1 : ℝ) else 0) +
        (if t₁ = t₃ ∧ t₂ = t₄ then (1 : ℝ) else 0) +
        (if t₁ = t₄ ∧ t₂ = t₃ then (1 : ℝ) else 0) := by
    intro t₁ t₂ t₃ t₄
    by_cases hpair : (t₁ = t₂ ∧ t₃ = t₄) ∨ (t₁ = t₃ ∧ t₂ = t₄) ∨ (t₁ = t₄ ∧ t₂ = t₃)
    · have hrhs : (1 : ℝ) ≤
          (if t₁ = t₂ ∧ t₃ = t₄ then (1 : ℝ) else 0) +
          (if t₁ = t₃ ∧ t₂ = t₄ then (1 : ℝ) else 0) +
          (if t₁ = t₄ ∧ t₂ = t₃ then (1 : ℝ) else 0) := by
        rcases hpair with h | h | h
        · rw [ite_eq_left h]
          have : 0 ≤ (if t₁ = t₃ ∧ t₂ = t₄ then (1 : ℝ) else 0) := by split_ifs <;> norm_num
          have : 0 ≤ (if t₁ = t₄ ∧ t₂ = t₃ then (1 : ℝ) else 0) := by split_ifs <;> norm_num
          linarith
        · rw [ite_eq_left h]
          have : 0 ≤ (if t₁ = t₂ ∧ t₃ = t₄ then (1 : ℝ) else 0) := by split_ifs <;> norm_num
          have : 0 ≤ (if t₁ = t₄ ∧ t₂ = t₃ then (1 : ℝ) else 0) := by split_ifs <;> norm_num
          linarith
        · rw [ite_eq_left h]
          have : 0 ≤ (if t₁ = t₂ ∧ t₃ = t₄ then (1 : ℝ) else 0) := by split_ifs <;> norm_num
          have : 0 ≤ (if t₁ = t₃ ∧ t₂ = t₄ then (1 : ℝ) else 0) := by split_ifs <;> norm_num
          linarith
      have hsum1 : ∑ ω : Fin N → α, ∏ s : Fin N, p (ω s) = 1 := by
        rw [← Fintype.prod_sum]; simp [hp.2]
      have hle1 : ∑ ω : Fin N → α, (∏ s : Fin N, p (ω s)) *
          (genCenteredInd p a (ω t₁) * genCenteredInd p a (ω t₂) *
            genCenteredInd p a (ω t₃) * genCenteredInd p a (ω t₄)) ≤ 1 := by
        calc _ ≤ ∑ ω : Fin N → α, ∏ s : Fin N, p (ω s) := by
              refine Finset.sum_le_sum fun ω _ => ?_
              have hp0 : 0 ≤ ∏ s : Fin N, p (ω s) := Finset.prod_nonneg fun s _ => hp.1 (ω s)
              have hc : genCenteredInd p a (ω t₁) * genCenteredInd p a (ω t₂) *
                  genCenteredInd p a (ω t₃) * genCenteredInd p a (ω t₄) ≤ 1 := by
                have h1 := abs_genCenteredInd_le_one hp a (ω t₁)
                have h2 := abs_genCenteredInd_le_one hp a (ω t₂)
                have h3 := abs_genCenteredInd_le_one hp a (ω t₃)
                have h4 := abs_genCenteredInd_le_one hp a (ω t₄)
                have habs : |genCenteredInd p a (ω t₁) * genCenteredInd p a (ω t₂) *
                    genCenteredInd p a (ω t₃) * genCenteredInd p a (ω t₄)| ≤ 1 := by
                  simp only [abs_mul]
                  have h12 : |genCenteredInd p a (ω t₁)| * |genCenteredInd p a (ω t₂)| ≤ 1 :=
                    mul_le_one_of_Icc (abs_nonneg _) h1 (abs_nonneg _) h2
                  have h34 : |genCenteredInd p a (ω t₃)| * |genCenteredInd p a (ω t₄)| ≤ 1 :=
                    mul_le_one_of_Icc (abs_nonneg _) h3 (abs_nonneg _) h4
                  have := mul_le_one_of_Icc (by positivity) h12 (by positivity) h34
                  linarith [mul_assoc
                    (|genCenteredInd p a (ω t₁)| * |genCenteredInd p a (ω t₂)|)
                    (|genCenteredInd p a (ω t₃)|) (|genCenteredInd p a (ω t₄)|)]
                exact (le_abs_self _).trans habs
              exact mul_le_of_le_one_right hp0 hc
          _ = 1 := hsum1
      exact hle1.trans hrhs
    · have hzero : ∑ ω : Fin N → α, (∏ s : Fin N, p (ω s)) *
          (genCenteredInd p a (ω t₁) * genCenteredInd p a (ω t₂) *
            genCenteredInd p a (ω t₃) * genCenteredInd p a (ω t₄)) = 0 := by
        let f : Fin N → α → ℝ := fun s g =>
          (if s = t₁ then genCenteredInd p a g else 1) *
          (if s = t₂ then genCenteredInd p a g else 1) *
          (if s = t₃ then genCenteredInd p a g else 1) *
          (if s = t₄ then genCenteredInd p a g else 1)
        have hprod : ∀ ω : Fin N → α, (∏ s : Fin N, f s (ω s)) =
            genCenteredInd p a (ω t₁) * genCenteredInd p a (ω t₂) *
              genCenteredInd p a (ω t₃) * genCenteredInd p a (ω t₄) := by
          intro ω
          simp only [f, Finset.prod_mul_distrib, Finset.prod_ite_eq', mem_univ, ite_true]
        simp_rw [← hprod]
        rw [genAlloc_expect_prod]
        have hex : ∃ u : Fin N,
            (u = t₁ ∧ u ≠ t₂ ∧ u ≠ t₃ ∧ u ≠ t₄) ∨
            (u = t₂ ∧ u ≠ t₁ ∧ u ≠ t₃ ∧ u ≠ t₄) ∨
            (u = t₃ ∧ u ≠ t₁ ∧ u ≠ t₂ ∧ u ≠ t₄) ∨
            (u = t₄ ∧ u ≠ t₁ ∧ u ≠ t₂ ∧ u ≠ t₃) := by
          by_contra hall
          push Not at hall
          apply hpair
          by_cases h12 : t₁ = t₂
          · left
            refine ⟨h12, ?_⟩
            by_contra h34
            have h3 := hall t₃
            have h4 := hall t₄
            have h3eq : t₃ = t₁ := by
              by_cases h31 : t₃ = t₁
              · exact h31
              · have h32 : t₃ = t₂ := by
                  by_contra h32
                  exact h34 (h3.2.2.1 rfl h31 h32)
                exact h32.trans h12.symm
            have h4eq : t₄ = t₁ := by
              by_cases h41 : t₄ = t₁
              · exact h41
              · have h42 : t₄ = t₂ := by
                  by_contra h42
                  exact h34 (h4.2.2.2 rfl h41 h42).symm
                exact h42.trans h12.symm
            exact h34 (h3eq.trans h4eq.symm)
          · by_cases h13 : t₁ = t₃
            · right; left
              refine ⟨h13, ?_⟩
              by_contra h24
              have h2 := hall t₂
              have h2eq : t₂ = t₁ := by
                have h23 : t₂ = t₃ := by
                  by_contra h23
                  exact h24 (h2.2.1 rfl (Ne.symm h12) h23)
                exact h23.trans h13.symm
              exact h12 h2eq.symm
            · by_cases h14 : t₁ = t₄
              · right; right
                refine ⟨h14, ?_⟩
                by_contra h23
                have h2 := hall t₂
                have h24 : t₂ = t₄ := by
                  by_contra h24
                  exact h24 (h2.2.1 rfl (Ne.symm h12) h23)
                exact h12 (h14.trans h24.symm)
              · exact False.elim (h14 ((hall t₁).1 rfl h12 h13))
        obtain ⟨u, hu⟩ := hex
        refine Finset.prod_eq_zero (mem_univ u) ?_
        rcases hu with ⟨rfl, h1, h2, h3⟩ | ⟨rfl, h1, h2, h3⟩ |
            ⟨rfl, h1, h2, h3⟩ | ⟨rfl, h1, h2, h3⟩ <;>
          simp [f, h1, h2, h3, genCenteredInd_sum_zero hp.2 a]
      rw [hzero]
      have : 0 ≤ (if t₁ = t₂ ∧ t₃ = t₄ then (1 : ℝ) else 0) := by split_ifs <;> norm_num
      have : 0 ≤ (if t₁ = t₃ ∧ t₂ = t₄ then (1 : ℝ) else 0) := by split_ifs <;> norm_num
      have : 0 ≤ (if t₁ = t₄ ∧ t₂ = t₃ then (1 : ℝ) else 0) := by split_ifs <;> norm_num
      linarith
  have hswap : (∑ ω : Fin N → α, ∑ t₁ : Fin N, ∑ t₂ : Fin N, ∑ t₃ : Fin N, ∑ t₄ : Fin N,
      (∏ s : Fin N, p (ω s)) * (genCenteredInd p a (ω t₁) * genCenteredInd p a (ω t₂) *
        genCenteredInd p a (ω t₃) * genCenteredInd p a (ω t₄))) =
      ∑ t₁ : Fin N, ∑ t₂ : Fin N, ∑ t₃ : Fin N, ∑ t₄ : Fin N, ∑ ω : Fin N → α,
        (∏ s : Fin N, p (ω s)) * (genCenteredInd p a (ω t₁) * genCenteredInd p a (ω t₂) *
          genCenteredInd p a (ω t₃) * genCenteredInd p a (ω t₄)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t₂ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t₃ _ => Finset.sum_comm
  have hnum_le : (∑ ω : Fin N → α, ∑ t₁ : Fin N, ∑ t₂ : Fin N, ∑ t₃ : Fin N, ∑ t₄ : Fin N,
      (∏ s : Fin N, p (ω s)) * (genCenteredInd p a (ω t₁) * genCenteredInd p a (ω t₂) *
        genCenteredInd p a (ω t₃) * genCenteredInd p a (ω t₄))) ≤ 3 * (N : ℝ) ^ 2 := by
    rw [hswap]
    have hle := Finset.sum_le_sum fun t₁ (_ : t₁ ∈ univ) =>
      Finset.sum_le_sum fun t₂ (_ : t₂ ∈ univ) =>
        Finset.sum_le_sum fun t₃ (_ : t₃ ∈ univ) =>
          Finset.sum_le_sum fun t₄ (_ : t₄ ∈ univ) => hquad t₁ t₂ t₃ t₄
    have hs1 : ∑ t₁ : Fin N, ∑ t₂ : Fin N, ∑ t₃ : Fin N, ∑ t₄ : Fin N,
        (if t₁ = t₂ ∧ t₃ = t₄ then (1 : ℝ) else 0) = (N : ℝ) ^ 2 := by
      have hi : ∀ t₁ : Fin N, ∑ t₂ : Fin N, ∑ t₃ : Fin N, ∑ t₄ : Fin N,
          (if t₁ = t₂ ∧ t₃ = t₄ then (1 : ℝ) else 0) = (N : ℝ) := by
        intro t₁
        rw [Finset.sum_eq_single t₁]
        · simp [Finset.sum_ite_eq]
        · intro t₂ _ ht2; simp [Ne.symm ht2]
        · simp
      simp_rw [hi]
      simp [sq]
    have hs2 : ∑ t₁ : Fin N, ∑ t₂ : Fin N, ∑ t₃ : Fin N, ∑ t₄ : Fin N,
        (if t₁ = t₃ ∧ t₂ = t₄ then (1 : ℝ) else 0) = (N : ℝ) ^ 2 := by
      have hi : ∀ t₁ t₂ : Fin N, ∑ t₃ : Fin N, ∑ t₄ : Fin N,
          (if t₁ = t₃ ∧ t₂ = t₄ then (1 : ℝ) else 0) = 1 := by
        intro t₁ t₂
        rw [Finset.sum_eq_single t₁]
        · simp [Finset.sum_ite_eq]
        · intro t₃ _ ht3; simp [Ne.symm ht3]
        · simp
      simp_rw [hi]
      simp [sq]
    have hs3 : ∑ t₁ : Fin N, ∑ t₂ : Fin N, ∑ t₃ : Fin N, ∑ t₄ : Fin N,
        (if t₁ = t₄ ∧ t₂ = t₃ then (1 : ℝ) else 0) = (N : ℝ) ^ 2 := by
      have hi : ∀ t₁ t₂ : Fin N, ∑ t₃ : Fin N, ∑ t₄ : Fin N,
          (if t₁ = t₄ ∧ t₂ = t₃ then (1 : ℝ) else 0) = 1 := by
        intro t₁ t₂
        rw [Finset.sum_eq_single t₂]
        · simp [Finset.sum_ite_eq]
        · intro t₃ _ ht3; simp [Ne.symm ht3]
        · simp
      simp_rw [hi]
      simp [sq]
    simp only [sum_add_distrib, hs1, hs2, hs3] at hle
    linarith
  calc _ ≤ (3 * (N : ℝ) ^ 2) / (N : ℝ) ^ 4 := div_le_div_of_nonneg_right hnum_le (by positivity)
    _ = 3 / (N : ℝ) ^ 2 := by field_simp

/-- Source: ewens2004, ch. 5; nagylaki1992, ch. 6. -/
abbrev DemeSimplex (d : ℕ) (α : Type*) [Fintype α] [DecidableEq α] (ν : Fin d → ℕ) (N : ℕ) :=
  ∀ i : Fin d, GenSimplex α (ν i * N)

/-- Source: ewens2004, ch. 5; nagylaki1992, ch. 6. -/
noncomputable def demeGrid {d : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    {ν : Fin d → ℕ} {N : ℕ} (k : DemeSimplex d α ν N) : Fin d × α → ℝ :=
  fun p => genGrid (k p.1) p.2

/-- Source: ewens2004, ch. 5; nagylaki1992, ch. 6. -/
theorem demeGrid_deme_mem_probSimplex {d : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    {ν : Fin d → ℕ} (hν : ∀ i, 0 < ν i) {N : ℕ} (hN : 1 ≤ N)
    (k : DemeSimplex d α ν N) (i : Fin d) :
    (fun a => demeGrid k (i, a)) ∈ probSimplex α :=
  genGrid_mem_probSimplex (Nat.mul_le_mul (hν i) hN) (k i)

/-- Source: ewens2004, ch. 5; nagylaki1992, ch. 6. -/
theorem demeGrid_mem_unitCube {d : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    {ν : Fin d → ℕ} (hν : ∀ i, 0 < ν i) {N : ℕ} (hN : 1 ≤ N)
    (k : DemeSimplex d α ν N) : demeGrid k ∈ unitCube (Fin d × α) := by
  intro ⟨i, a⟩
  exact probSimplex_mem_unitCube (demeGrid_deme_mem_probSimplex hν hN k i) a

/-- Source: ewens2004, ch. 5; nagylaki1992, ch. 6. -/
noncomputable def prodMultinomTrans {d : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (ν : Fin d → ℕ) (probN : ℕ → (Fin d × α → ℝ) → Fin d → α → ℝ) (N : ℕ)
    (k k' : DemeSimplex d α ν N) : ℝ :=
  ∏ i : Fin d, genMultinomProb (ν i * N) (probN N (demeGrid k) i) (k' i)

/-- Source: ewens2004, ch. 5; nagylaki1992, ch. 6. -/
noncomputable def prodMultinomChain {d : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    {ν : Fin d → ℕ} (hν : ∀ i, 0 < ν i)
    (probN : ℕ → (Fin d × α → ℝ) → Fin d → α → ℝ)
    (hprob : ∀ N, 1 ≤ N → ∀ x : Fin d × α → ℝ,
      (∀ j, (fun a => x (j, a)) ∈ probSimplex α) → ∀ i, probN N x i ∈ probSimplex α)
    (N : ℕ) : MarkovChain.FinChain (DemeSimplex d α ν N) where
  P := prodMultinomTrans ν probN N
  nonneg k k' := by
    refine Finset.prod_nonneg fun i _ => ?_
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · exact genMultinomProb_nonneg (Or.inl (Nat.mul_zero _)) (k' i)
    · exact genMultinomProb_nonneg (Or.inr
        (hprob N hN (demeGrid k) (demeGrid_deme_mem_probSimplex hν hN k) i).1) (k' i)
  row_sum k := by
    dsimp only [prodMultinomTrans]
    rw [← Fintype.prod_sum]
    refine Finset.prod_eq_one fun i _ => ?_
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · exact genMultinomProb_sum (Or.inl (Nat.mul_zero _))
    · exact genMultinomProb_sum (Or.inr
        (hprob N hN (demeGrid k) (demeGrid_deme_mem_probSimplex hν hN k) i).2)

private theorem prodMultinom_expect_prod {d : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    {ν : Fin d → ℕ} (hν : ∀ i, 0 < ν i)
    (probN : ℕ → (Fin d × α → ℝ) → Fin d → α → ℝ)
    (hprob : ∀ N, 1 ≤ N → ∀ x : Fin d × α → ℝ,
      (∀ j, (fun a => x (j, a)) ∈ probSimplex α) → ∀ i, probN N x i ∈ probSimplex α)
    (N : ℕ) (k : DemeSimplex d α ν N) (g : ∀ i : Fin d, GenSimplex α (ν i * N) → ℝ) :
    (prodMultinomChain hν probN hprob N).expect (fun k' => ∏ i : Fin d, g i (k' i)) k =
      ∏ i : Fin d, ∑ m : GenSimplex α (ν i * N),
        genMultinomProb (ν i * N) (probN N (demeGrid k) i) m * g i m := by
  simp only [MarkovChain.FinChain.expect_apply, prodMultinomChain, prodMultinomTrans,
    ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun (i : Fin d) (m : GenSimplex α (ν i * N)) =>
    genMultinomProb (ν i * N) (probN N (demeGrid k) i) m * g i m)).symm

private theorem prodMultinom_expect_single {d : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    {ν : Fin d → ℕ} (hν : ∀ i, 0 < ν i)
    (probN : ℕ → (Fin d × α → ℝ) → Fin d → α → ℝ)
    (hprob : ∀ N, 1 ≤ N → ∀ x : Fin d × α → ℝ,
      (∀ j, (fun a => x (j, a)) ∈ probSimplex α) → ∀ i, probN N x i ∈ probSimplex α)
    {N : ℕ} (hN : 1 ≤ N) (k : DemeSimplex d α ν N)
    (i₀ : Fin d) (psi : GenSimplex α (ν i₀ * N) → ℝ) :
    (prodMultinomChain hν probN hprob N).expect (fun k' => psi (k' i₀)) k =
      ∑ m : GenSimplex α (ν i₀ * N),
        genMultinomProb (ν i₀ * N) (probN N (demeGrid k) i₀) m * psi m := by
  let g : ∀ i : Fin d, GenSimplex α (ν i * N) → ℝ := fun i m =>
    if h : i = i₀ then psi (cast (congrArg (fun r => GenSimplex α (ν r * N)) h) m) else 1
  have hprod : ∀ k' : DemeSimplex d α ν N, (∏ i : Fin d, g i (k' i)) = psi (k' i₀) := by
    intro k'
    rw [Finset.prod_eq_single i₀]
    · simp [g]
    · intro i _ hi; simp [g, hi]
    · simp
  have heq : (fun k' : DemeSimplex d α ν N => psi (k' i₀)) =
      (fun k' : DemeSimplex d α ν N => ∏ i : Fin d, g i (k' i)) :=
    funext fun k' => (hprod k').symm
  rw [heq, prodMultinom_expect_prod, Finset.prod_eq_single i₀]
  · simp [g]
  · intro i _ hi
    simp only [g, dite_eq_right hi, mul_one]
    exact genMultinomProb_sum (Or.inr
      (hprob N hN (demeGrid k) (demeGrid_deme_mem_probSimplex hν hN k) i).2)
  · simp

private theorem prodMultinom_expect_centered_one {d : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    {ν : Fin d → ℕ} (hν : ∀ i, 0 < ν i)
    (probN : ℕ → (Fin d × α → ℝ) → Fin d → α → ℝ)
    (hprob : ∀ N, 1 ≤ N → ∀ x : Fin d × α → ℝ,
      (∀ j, (fun a => x (j, a)) ∈ probSimplex α) → ∀ i, probN N x i ∈ probSimplex α)
    {N : ℕ} (hN : 1 ≤ N) (k : DemeSimplex d α ν N) (i : Fin d) (a : α) :
    (prodMultinomChain hν probN hprob N).expect
      (fun k' => demeGrid k' (i, a) - probN N (demeGrid k) i a) k = 0 := by
  dsimp only [demeGrid]
  rw [prodMultinom_expect_single hν probN hprob hN k i
    (fun m => genGrid m a - probN N (demeGrid k) i a)]
  exact genMultinom_expect_freq (Nat.mul_le_mul (hν i) hN)
    (hprob N hN (demeGrid k) (demeGrid_deme_mem_probSimplex hν hN k) i).2 a

private theorem prodMultinom_expect_centered_two {d : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    {ν : Fin d → ℕ} (hν : ∀ i, 0 < ν i)
    (probN : ℕ → (Fin d × α → ℝ) → Fin d → α → ℝ)
    (hprob : ∀ N, 1 ≤ N → ∀ x : Fin d × α → ℝ,
      (∀ j, (fun a => x (j, a)) ∈ probSimplex α) → ∀ i, probN N x i ∈ probSimplex α)
    {N : ℕ} (hN : 1 ≤ N) (k : DemeSimplex d α ν N) (u v : Fin d × α) :
    (prodMultinomChain hν probN hprob N).expect
      (fun k' => (demeGrid k' u - probN N (demeGrid k) u.1 u.2) *
        (demeGrid k' v - probN N (demeGrid k) v.1 v.2)) k =
      if u.1 = v.1 then
        probN N (demeGrid k) u.1 u.2 *
          ((if u.2 = v.2 then 1 else 0) - probN N (demeGrid k) u.1 v.2) /
          ((ν u.1 * N : ℕ) : ℝ)
      else 0 := by
  obtain ⟨i, a⟩ := u
  obtain ⟨j, b⟩ := v
  dsimp only
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left rfl]
    dsimp only [demeGrid]
    rw [prodMultinom_expect_single hν probN hprob hN k i
      (fun m => (genGrid m a - probN N (demeGrid k) i a) *
        (genGrid m b - probN N (demeGrid k) i b))]
    exact genMultinom_cov_freq (Nat.mul_le_mul (hν i) hN)
      (hprob N hN (demeGrid k) (demeGrid_deme_mem_probSimplex hν hN k) i).2 a b
  · rw [ite_eq_right hij]
    let p := probN N (demeGrid k)
    let g : ∀ l : Fin d, GenSimplex α (ν l * N) → ℝ := fun l m =>
      if l = i then genGrid m a - p i a
      else if l = j then genGrid m b - p j b else 1
    have hfun : (fun k' : DemeSimplex d α ν N =>
        (demeGrid k' (i, a) - p i a) * (demeGrid k' (j, b) - p j b)) =
        (fun k' => ∏ l : Fin d, g l (k' l)) := by
      funext k'
      rw [← Finset.mul_prod_erase univ (fun l => g l (k' l)) (mem_univ i)]
      have hjmem : j ∈ univ.erase i := mem_erase.mpr ⟨Ne.symm hij, mem_univ j⟩
      rw [← Finset.mul_prod_erase (univ.erase i) (fun l => g l (k' l)) hjmem]
      have hrest : ∏ l ∈ (univ.erase i).erase j, g l (k' l) = 1 := by
        refine Finset.prod_eq_one fun l hl => ?_
        have hlj : l ≠ j := (mem_erase.mp hl).1
        have hli : l ≠ i := (mem_erase.mp (mem_erase.mp hl).2).1
        simp [g, hli, hlj]
      rw [hrest, mul_one]
      simp [g, demeGrid, Ne.symm hij]
    rw [hfun, prodMultinom_expect_prod]
    refine Finset.prod_eq_zero (mem_univ i) ?_
    simp only [g, ite_true]
    exact genMultinom_expect_freq (Nat.mul_le_mul (hν i) hN)
      (hprob N hN (demeGrid k) (demeGrid_deme_mem_probSimplex hν hN k) i).2 a

private theorem prodMultinom_expect_centered_three_abs_le {d : ℕ} {α : Type*} [Fintype α]
    [DecidableEq α] {ν : Fin d → ℕ} (hν : ∀ i, 0 < ν i)
    (probN : ℕ → (Fin d × α → ℝ) → Fin d → α → ℝ)
    (hprob : ∀ N, 1 ≤ N → ∀ x : Fin d × α → ℝ,
      (∀ j, (fun a => x (j, a)) ∈ probSimplex α) → ∀ i, probN N x i ∈ probSimplex α)
    {N : ℕ} (hN : 1 ≤ N) (k : DemeSimplex d α ν N) (u v w : Fin d × α) :
    |(prodMultinomChain hν probN hprob N).expect
      (fun k' => (demeGrid k' u - probN N (demeGrid k) u.1 u.2) *
        (demeGrid k' v - probN N (demeGrid k) v.1 v.2) *
        (demeGrid k' w - probN N (demeGrid k) w.1 w.2)) k| ≤
      1 / (N : ℝ) ^ 2 := by
  obtain ⟨i, a⟩ := u
  obtain ⟨j, b⟩ := v
  obtain ⟨l, c⟩ := w
  let p := probN N (demeGrid k)
  by_cases h1 : i = j ∧ j = l
  · rcases h1 with ⟨rfl, rfl⟩
    dsimp only [demeGrid]
    rw [prodMultinom_expect_single hν probN hprob hN k i
      (fun m => (genGrid m a - p i a) * (genGrid m b - p i b) * (genGrid m c - p i c))]
    have hle := genMultinom_third_central_abs_le (Nat.mul_le_mul (hν i) hN)
      (hprob N hN (demeGrid k) (demeGrid_deme_mem_probSimplex hν hN k) i) a b c
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    have hν1 : (1 : ℝ) ≤ (ν i : ℝ) := by exact_mod_cast hν i
    have hden : (N : ℝ) ^ 2 ≤ ((ν i * N : ℕ) : ℝ) ^ 2 := by
      push_cast
      exact pow_le_pow_left₀ hNpos.le (by nlinarith) 2
    exact hle.trans (div_le_div_of_nonneg_left zero_le_one (by positivity) hden)
  · have hzero : (prodMultinomChain hν probN hprob N).expect
        (fun k' => (demeGrid k' (i, a) - p i a) * (demeGrid k' (j, b) - p j b) *
          (demeGrid k' (l, c) - p l c)) k = 0 := by
      let g : ∀ r : Fin d, GenSimplex α (ν r * N) → ℝ := fun r m =>
        (if r = i then genGrid m a - p i a else 1) *
        (if r = j then genGrid m b - p j b else 1) *
        (if r = l then genGrid m c - p l c else 1)
      have hfun : (fun k' : DemeSimplex d α ν N =>
          (demeGrid k' (i, a) - p i a) * (demeGrid k' (j, b) - p j b) *
            (demeGrid k' (l, c) - p l c)) =
          (fun k' => ∏ r : Fin d, g r (k' r)) := by
        funext k'
        simp only [g, Finset.prod_mul_distrib, Finset.prod_ite_eq', mem_univ, ite_true, demeGrid]
      rw [hfun, prodMultinom_expect_prod]
      by_cases hij : i = j
      · refine Finset.prod_eq_zero (mem_univ l) ?_
        have hli : l ≠ i := fun h => h1 ⟨hij, hij ▸ h.symm⟩
        have hlj : l ≠ j := fun h => h1 ⟨hij, h.symm⟩
        simp only [g, ite_eq_right hli, ite_eq_right hlj, ite_true, one_mul]
        exact genMultinom_expect_freq (Nat.mul_le_mul (hν l) hN)
          (hprob N hN (demeGrid k) (demeGrid_deme_mem_probSimplex hν hN k) l).2 c
      · by_cases hil : i = l
        · refine Finset.prod_eq_zero (mem_univ j) ?_
          have hji : j ≠ i := Ne.symm hij
          have hjl : j ≠ l := fun h => hij (hil.trans h.symm)
          simp only [g, ite_eq_right hji, ite_eq_right hjl, ite_true, one_mul, mul_one]
          exact genMultinom_expect_freq (Nat.mul_le_mul (hν j) hN)
            (hprob N hN (demeGrid k) (demeGrid_deme_mem_probSimplex hν hN k) j).2 b
        · refine Finset.prod_eq_zero (mem_univ i) ?_
          simp only [g, ite_eq_right hij, ite_eq_right hil, ite_true, mul_one]
          exact genMultinom_expect_freq (Nat.mul_le_mul (hν i) hN)
            (hprob N hN (demeGrid k) (demeGrid_deme_mem_probSimplex hν hN k) i).2 a
    rw [hzero, abs_zero]
    positivity

private theorem prodMultinom_expect_centered_four_le {d : ℕ} {α : Type*} [Fintype α]
    [DecidableEq α] {ν : Fin d → ℕ} (hν : ∀ i, 0 < ν i)
    (probN : ℕ → (Fin d × α → ℝ) → Fin d → α → ℝ)
    (hprob : ∀ N, 1 ≤ N → ∀ x : Fin d × α → ℝ,
      (∀ j, (fun a => x (j, a)) ∈ probSimplex α) → ∀ i, probN N x i ∈ probSimplex α)
    {N : ℕ} (hN : 1 ≤ N) (k : DemeSimplex d α ν N) (u : Fin d × α) :
    (prodMultinomChain hν probN hprob N).expect
      (fun k' => (demeGrid k' u - probN N (demeGrid k) u.1 u.2) ^ 4) k ≤
      3 / (N : ℝ) ^ 2 := by
  obtain ⟨i, a⟩ := u
  dsimp only [demeGrid]
  rw [prodMultinom_expect_single hν probN hprob hN k i
    (fun m => (genGrid m a - probN N (demeGrid k) i a) ^ 4)]
  have hle := genMultinom_fourth_central_le (Nat.mul_le_mul (hν i) hN)
    (hprob N hN (demeGrid k) (demeGrid_deme_mem_probSimplex hν hN k) i) a
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hν1 : (1 : ℝ) ≤ (ν i : ℝ) := by exact_mod_cast hν i
  have hden : (N : ℝ) ^ 2 ≤ ((ν i * N : ℕ) : ℝ) ^ 2 := by
    push_cast
    exact pow_le_pow_left₀ hNpos.le (by nlinarith) 2
  exact hle.trans (div_le_div_of_nonneg_left (by norm_num) (by positivity) hden)

/-- Source: ewens2004, ch. 5; nagylaki1992, ch. 6; ethier_kurtz1986, ch. 4. -/
noncomputable def prodMultinomGen {d : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (drift : (Fin d × α → ℝ) → Fin d → α → ℝ) (ν : Fin d → ℕ)
    (f : MvPolynomial (Fin d × α) ℝ) (x : Fin d × α → ℝ) : ℝ :=
  (∑ i : Fin d, ∑ a : α, drift x i a * eval x (pderiv (i, a) f)) +
    (1 / 2) * ∑ i : Fin d, (1 / (ν i : ℝ)) * ∑ a : α, ∑ b : α,
      x (i, a) * ((if a = b then 1 else 0) - x (i, b)) *
        eval x (pderiv (i, a) (pderiv (i, b) f))

/-- Source: ewens2004, ch. 5; nagylaki1992, ch. 6; ethier_kurtz1986, ch. 4. -/
theorem prodMultinom_generatorError_le {d : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    {ν : Fin d → ℕ} (hν : ∀ i, 0 < ν i)
    (probN : ℕ → (Fin d × α → ℝ) → Fin d → α → ℝ)
    (hprob : ∀ N, 1 ≤ N → ∀ x : Fin d × α → ℝ,
      (∀ j, (fun a => x (j, a)) ∈ probSimplex α) → ∀ i, probN N x i ∈ probSimplex α)
    (drift : (Fin d × α → ℝ) → Fin d → α → ℝ)
    {N₀ : ℕ} {Kdrift Dmax : ℝ} (hKdrift : 0 ≤ Kdrift) (hDmax : 0 ≤ Dmax)
    (hdrift_le : ∀ x : Fin d × α → ℝ, (∀ j, (fun a => x (j, a)) ∈ probSimplex α) →
      ∀ i a, |drift x i a| ≤ Dmax)
    (hpx_err : ∀ N, N₀ ≤ N → ∀ x : Fin d × α → ℝ,
      (∀ j, (fun a => x (j, a)) ∈ probSimplex α) →
      ∀ i a, |(N : ℝ) * (probN N x i a - x (i, a)) - drift x i a| ≤ Kdrift / (N : ℝ))
    (f : MvPolynomial (Fin d × α) ℝ) :
    ∃ C ≥ 0, ∀ᶠ N in atTop, ∀ k : DemeSimplex d α ν N,
      |(N : ℝ) * ((prodMultinomChain hν probN hprob N).expect
          (fun k' => eval (demeGrid k') f) k - eval (demeGrid k) f) -
        prodMultinomGen drift ν f (demeGrid k)| ≤ C / (N : ℝ) := by
  obtain ⟨C1, hC1, ht1⟩ := mvPoly_taylor1_unitCube f
  obtain ⟨C3, hC3, ht3⟩ := mvPoly_taylor3_unitCube f
  have hLip2 : ∀ u v : Fin d × α, ∃ L ≥ 0,
      ∀ x ∈ unitCube (Fin d × α), ∀ y ∈ unitCube (Fin d × α),
        |eval y (pderiv v (pderiv u f)) - eval x (pderiv v (pderiv u f))| ≤
          L * ∑ w, |y w - x w| := fun u v => mvPoly_lipschitz_unitCube (pderiv v (pderiv u f))
  choose L2 hL20 hL2 using hLip2
  let M : ℝ := (Fintype.card (Fin d × α) : ℝ)
  have hM0 : 0 ≤ M := Nat.cast_nonneg _
  obtain ⟨B1, hB1def⟩ : ∃ B1 : ℝ, B1 = ∑ u : Fin d × α, mvPolyCoeffNorm (pderiv u f) := ⟨_, rfl⟩
  obtain ⟨B2, hB2def⟩ : ∃ B2 : ℝ, B2 = ∑ i : Fin d, ∑ a : α, ∑ b : α,
      mvPolyCoeffNorm (pderiv (i, b) (pderiv (i, a) f)) := ⟨_, rfl⟩
  obtain ⟨B3, hB3def⟩ : ∃ B3 : ℝ, B3 = ∑ u : Fin d × α, ∑ v : Fin d × α, ∑ w : Fin d × α,
      mvPolyCoeffNorm (pderiv w (pderiv v (pderiv u f))) := ⟨_, rfl⟩
  obtain ⟨L2max, hL2maxdef⟩ : ∃ L2max : ℝ,
      L2max = ∑ i : Fin d, ∑ a : α, ∑ b : α, L2 (i, a) (i, b) := ⟨_, rfl⟩
  obtain ⟨Kstep, hKstepdef⟩ : ∃ Kstep : ℝ, Kstep = Dmax + Kdrift := ⟨_, rfl⟩
  have hB1 : 0 ≤ B1 := hB1def ▸ Finset.sum_nonneg fun _ _ => mvPolyCoeffNorm_nonneg _
  have hB2 : 0 ≤ B2 := hB2def ▸ Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => mvPolyCoeffNorm_nonneg _
  have hB3 : 0 ≤ B3 := hB3def ▸ Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => mvPolyCoeffNorm_nonneg _
  have hL2max : 0 ≤ L2max := hL2maxdef ▸ Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => hL20 _ _
  have hKstep : 0 ≤ Kstep := by rw [hKstepdef]; positivity
  let C : ℝ :=
    3 * M * C3 +
    (1 / 6) * B3 +
    (1 / 2) * (3 * B2 * Kstep + M * L2max * Kstep) +
    M * C1 * Kstep ^ 2 +
    B1 * Kdrift
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (max 1 N₀)] with N hN k
  have hN1 : 1 ≤ N := le_trans (le_max_left _ _) hN
  have hNN0 : N₀ ≤ N := le_trans (le_max_right _ _) hN
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hN1r : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  let ch := prodMultinomChain hν probN hprob N
  let x : Fin d × α → ℝ := demeGrid k
  let p : Fin d × α → ℝ := fun u => probN N x u.1 u.2
  have hx_simp : ∀ j, (fun a => x (j, a)) ∈ probSimplex α :=
    demeGrid_deme_mem_probSimplex hν hN1 k
  have hx : x ∈ unitCube (Fin d × α) := demeGrid_mem_unitCube hν hN1 k
  have hp_simp : ∀ i, probN N x i ∈ probSimplex α := fun i => hprob N hN1 x hx_simp i
  have hp : p ∈ unitCube (Fin d × α) := fun ⟨i, a⟩ => probSimplex_mem_unitCube (hp_simp i) a
  have hpx_le : ∀ u : Fin d × α, |p u - x u| ≤ Kstep / (N : ℝ) := by
    intro ⟨i, a⟩
    have htri := abs_sub_abs_le_abs_sub ((N : ℝ) * (p (i, a) - x (i, a))) (drift x i a)
    have hkd : Kdrift / (N : ℝ) ≤ Kdrift := div_le_self hKdrift hN1r
    rw [abs_mul, abs_of_nonneg hNpos.le] at htri
    exact (le_div_iff₀' hNpos).mpr
      (by rw [hKstepdef]; linarith [hpx_err N hNN0 x hx_simp i a, hdrift_le x hx_simp i a])
  let R3 : DemeSimplex d α ν N → ℝ := fun k' =>
    eval (demeGrid k') f - eval p f -
      ∑ u, (demeGrid k' u - p u) * eval p (pderiv u f) -
      (1 / 2) * ∑ u, ∑ v, (demeGrid k' u - p u) * (demeGrid k' v - p v) *
        eval p (pderiv v (pderiv u f)) -
      (1 / 6) * ∑ u, ∑ v, ∑ w, (demeGrid k' u - p u) * (demeGrid k' v - p v) *
        (demeGrid k' w - p w) * eval p (pderiv w (pderiv v (pderiv u f)))
  have hER3 : |ch.expect R3 k| ≤ 3 * M * C3 / (N : ℝ) ^ 2 := by
    have hpt : ∀ k', |R3 k'| ≤ C3 * ∑ u : Fin d × α, (demeGrid k' u - p u) ^ 4 := fun k' =>
      ht3 p hp (demeGrid k') (demeGrid_mem_unitCube hν hN1 k')
    calc |ch.expect R3 k|
        ≤ ∑ k', ch.P k k' * |R3 k'| := by
          rw [ch.expect_apply]
          refine (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k' _ => ?_)
          rw [abs_mul, abs_of_nonneg (ch.nonneg k k')]
      _ ≤ ∑ k', ch.P k k' * (C3 * ∑ u : Fin d × α, (demeGrid k' u - p u) ^ 4) :=
          Finset.sum_le_sum fun k' _ => mul_le_mul_of_nonneg_left (hpt k') (ch.nonneg k k')
      _ = C3 * ∑ u : Fin d × α, ch.expect (fun k' => (demeGrid k' u - p u) ^ 4) k := by
          simp only [ch.expect_apply, mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun k' _ => by ring
      _ ≤ C3 * ∑ _u : Fin d × α, (3 / (N : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun u _ =>
              prodMultinom_expect_centered_four_le hν probN hprob hN1 k u) hC3
      _ = 3 * M * C3 / (N : ℝ) ^ 2 := by
          simp only [sum_const, card_univ, nsmul_eq_mul, M]
          ring
  have hE_decomp : ch.expect (fun k' => eval (demeGrid k') f) k - eval p f =
      (1 / 2) * ∑ i : Fin d, ∑ a : α, ∑ b : α,
          (p (i, a) * ((if a = b then 1 else 0) - p (i, b)) / ((ν i * N : ℕ) : ℝ)) *
            eval p (pderiv (i, b) (pderiv (i, a) f)) +
        (1 / 6) * ∑ u : Fin d × α, ∑ v : Fin d × α, ∑ w : Fin d × α,
          ch.expect (fun k' => (demeGrid k' u - p u) * (demeGrid k' v - p v) *
            (demeGrid k' w - p w)) k * eval p (pderiv w (pderiv v (pderiv u f))) +
        ch.expect R3 k := by
    have hE1 : ∑ u : Fin d × α,
        ch.expect (fun k' => (demeGrid k' u - p u) * eval p (pderiv u f)) k = 0 := by
      refine Finset.sum_eq_zero fun ⟨i, a⟩ _ => ?_
      have hs : ch.expect (fun k' => (demeGrid k' (i, a) - p (i, a)) * eval p (pderiv (i, a) f)) k =
          ch.expect (fun k' => demeGrid k' (i, a) - p (i, a)) k * eval p (pderiv (i, a) f) := by
        simp only [ch.expect_apply, sum_mul]
        exact Finset.sum_congr rfl fun k' _ => by ring
      rw [hs, prodMultinom_expect_centered_one hν probN hprob hN1 k i a, zero_mul]
    have hE2 : ∑ u : Fin d × α, ∑ v : Fin d × α,
        ch.expect (fun k' => (demeGrid k' u - p u) * (demeGrid k' v - p v) *
          eval p (pderiv v (pderiv u f))) k =
        ∑ i : Fin d, ∑ a : α, ∑ b : α,
          (p (i, a) * ((if a = b then 1 else 0) - p (i, b)) / ((ν i * N : ℕ) : ℝ)) *
            eval p (pderiv (i, b) (pderiv (i, a) f)) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_
      rw [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single i]
      · refine Finset.sum_congr rfl fun b _ => ?_
        have hs : ch.expect (fun k' => (demeGrid k' (i, a) - p (i, a)) *
            (demeGrid k' (i, b) - p (i, b)) * eval p (pderiv (i, b) (pderiv (i, a) f))) k =
            ch.expect (fun k' => (demeGrid k' (i, a) - p (i, a)) *
              (demeGrid k' (i, b) - p (i, b))) k *
              eval p (pderiv (i, b) (pderiv (i, a) f)) := by
          simp only [ch.expect_apply, sum_mul]
          exact Finset.sum_congr rfl fun k' _ => by ring
        rw [hs, prodMultinom_expect_centered_two hν probN hprob hN1 k (i, a) (i, b)]
        simp [p, x]
      · intro j _ hji
        refine Finset.sum_eq_zero fun b _ => ?_
        have hs : ch.expect (fun k' => (demeGrid k' (i, a) - p (i, a)) *
            (demeGrid k' (j, b) - p (j, b)) * eval p (pderiv (j, b) (pderiv (i, a) f))) k =
            ch.expect (fun k' => (demeGrid k' (i, a) - p (i, a)) *
              (demeGrid k' (j, b) - p (j, b))) k *
              eval p (pderiv (j, b) (pderiv (i, a) f)) := by
          simp only [ch.expect_apply, sum_mul]
          exact Finset.sum_congr rfl fun k' _ => by ring
        rw [hs, prodMultinom_expect_centered_two hν probN hprob hN1 k (i, a) (j, b)]
        simp [Ne.symm hji]
      · simp
    have hE3 : ∀ u v w, ch.expect (fun k' => (demeGrid k' u - p u) *
        (demeGrid k' v - p v) * (demeGrid k' w - p w) *
        eval p (pderiv w (pderiv v (pderiv u f)))) k =
        ch.expect (fun k' => (demeGrid k' u - p u) * (demeGrid k' v - p v) *
          (demeGrid k' w - p w)) k * eval p (pderiv w (pderiv v (pderiv u f))) := by
      intro u v w
      simp only [ch.expect_apply, sum_mul]
      exact Finset.sum_congr rfl fun k' _ => by ring
    have hR3_eq : ch.expect R3 k =
        ch.expect (fun k' => eval (demeGrid k') f) k - eval p f -
          (∑ u : Fin d × α, ch.expect (fun k' => (demeGrid k' u - p u) * eval p (pderiv u f)) k) -
          (1 / 2) * (∑ u : Fin d × α, ∑ v : Fin d × α,
            ch.expect (fun k' => (demeGrid k' u - p u) * (demeGrid k' v - p v) *
              eval p (pderiv v (pderiv u f))) k) -
          (1 / 6) * (∑ u : Fin d × α, ∑ v : Fin d × α, ∑ w : Fin d × α,
            ch.expect (fun k' => (demeGrid k' u - p u) * (demeGrid k' v - p v) *
              (demeGrid k' w - p w) * eval p (pderiv w (pderiv v (pderiv u f)))) k) := by
      have hsub4 : ∀ a b : DemeSimplex d α ν N → ℝ,
          ch.expect (fun k' => a k' - b k') k = ch.expect a k - ch.expect b k := fun a b =>
        congrFun (ch.expect_sub_fun a b) k
      dsimp only [R3]
      rw [hsub4, hsub4, hsub4, hsub4, congrFun (ch.expect_const (eval p f)) k,
        finChain_expect_sum ch univ,
        finChain_expect_const_mul ch (1 / 2), finChain_expect_sum ch univ,
        finChain_expect_const_mul ch (1 / 6), finChain_expect_sum ch univ]
      simp_rw [finChain_expect_sum ch univ]
    rw [hE1, hE2] at hR3_eq
    simp_rw [hE3] at hR3_eq
    linarith
  have hT3 : |(N : ℝ) * ((1 / 6) * ∑ u : Fin d × α, ∑ v : Fin d × α, ∑ w : Fin d × α,
      ch.expect (fun k' => (demeGrid k' u - p u) * (demeGrid k' v - p v) *
        (demeGrid k' w - p w)) k * eval p (pderiv w (pderiv v (pderiv u f))))| ≤
      (1 / 6) * B3 / (N : ℝ) := by
    rw [abs_mul, abs_of_nonneg hNpos.le, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 6)]
    have hsum : |∑ u : Fin d × α, ∑ v : Fin d × α, ∑ w : Fin d × α,
        ch.expect (fun k' => (demeGrid k' u - p u) * (demeGrid k' v - p v) *
          (demeGrid k' w - p w)) k * eval p (pderiv w (pderiv v (pderiv u f)))| ≤
        (1 / (N : ℝ) ^ 2) * B3 := by
      calc _ ≤ ∑ u, ∑ v, ∑ w,
            |ch.expect (fun k' => (demeGrid k' u - p u) * (demeGrid k' v - p v) *
              (demeGrid k' w - p w)) k * eval p (pderiv w (pderiv v (pderiv u f)))| := by
            refine (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u _ => ?_)
            exact (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v _ =>
              abs_sum_le_sum_abs _ _)
        _ ≤ ∑ u, ∑ v, ∑ w,
            (1 / (N : ℝ) ^ 2) * mvPolyCoeffNorm (pderiv w (pderiv v (pderiv u f))) := by
            refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ =>
              Finset.sum_le_sum fun w _ => ?_
            rw [abs_mul]
            exact mul_le_mul
              (prodMultinom_expect_centered_three_abs_le hν probN hprob hN1 k u v w)
              (abs_eval_le_mvPolyCoeffNorm _ hp) (abs_nonneg _) (by positivity)
        _ = (1 / (N : ℝ) ^ 2) * B3 := by simp only [← mul_sum, hB3def]
    calc (N : ℝ) * ((1 / 6) * _)
        ≤ (N : ℝ) * ((1 / 6) * ((1 / (N : ℝ) ^ 2) * B3)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum (by positivity)) hNpos.le
      _ = (1 / 6) * B3 / (N : ℝ) := by field_simp
  have hT2 : |(N : ℝ) * ((1 / 2) * ∑ i : Fin d, ∑ a : α, ∑ b : α,
      (p (i, a) * ((if a = b then 1 else 0) - p (i, b)) / ((ν i * N : ℕ) : ℝ)) *
        eval p (pderiv (i, b) (pderiv (i, a) f))) -
      (1 / 2) * ∑ i : Fin d, (1 / (ν i : ℝ)) * ∑ a : α, ∑ b : α,
        x (i, a) * ((if a = b then 1 else 0) - x (i, b)) *
          eval x (pderiv (i, a) (pderiv (i, b) f))| ≤
      (1 / 2) * (3 * B2 * Kstep + M * L2max * Kstep) / (N : ℝ) := by
    have heq : (N : ℝ) * ((1 / 2) * ∑ i : Fin d, ∑ a : α, ∑ b : α,
        (p (i, a) * ((if a = b then 1 else 0) - p (i, b)) / ((ν i * N : ℕ) : ℝ)) *
          eval p (pderiv (i, b) (pderiv (i, a) f))) -
        (1 / 2) * ∑ i : Fin d, (1 / (ν i : ℝ)) * ∑ a : α, ∑ b : α,
          x (i, a) * ((if a = b then 1 else 0) - x (i, b)) *
            eval x (pderiv (i, a) (pderiv (i, b) f)) =
        (1 / 2) * ∑ i : Fin d, (1 / (ν i : ℝ)) * ∑ a : α, ∑ b : α,
          ((p (i, a) * ((if a = b then 1 else 0) - p (i, b)) -
              x (i, a) * ((if a = b then 1 else 0) - x (i, b))) *
              eval p (pderiv (i, b) (pderiv (i, a) f)) +
            x (i, a) * ((if a = b then 1 else 0) - x (i, b)) *
              (eval p (pderiv (i, b) (pderiv (i, a) f)) -
                eval x (pderiv (i, b) (pderiv (i, a) f)))) := by
      have hcomm : ∀ (i : Fin d) (a b : α),
          eval x (pderiv (i, a) (pderiv (i, b) f)) =
            eval x (pderiv (i, b) (pderiv (i, a) f)) := fun i a b => by
        rw [pderiv_comm f (i, a) (i, b)]
      simp_rw [hcomm, mul_sum]
      rw [← sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hν0 : (ν i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hν i).ne'
      rw [← sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← sum_sub_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      push_cast
      field_simp
      ring
    rw [heq, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have hsum_le : |∑ i : Fin d, (1 / (ν i : ℝ)) * ∑ a : α, ∑ b : α,
        ((p (i, a) * ((if a = b then 1 else 0) - p (i, b)) -
            x (i, a) * ((if a = b then 1 else 0) - x (i, b))) *
            eval p (pderiv (i, b) (pderiv (i, a) f)) +
          x (i, a) * ((if a = b then 1 else 0) - x (i, b)) *
            (eval p (pderiv (i, b) (pderiv (i, a) f)) -
              eval x (pderiv (i, b) (pderiv (i, a) f))))| ≤
        (3 * B2 * Kstep + M * L2max * Kstep) / (N : ℝ) := by
      calc _ ≤ ∑ i : Fin d, ∑ a : α, ∑ b : α,
            |(p (i, a) * ((if a = b then 1 else 0) - p (i, b)) -
                x (i, a) * ((if a = b then 1 else 0) - x (i, b))) *
                eval p (pderiv (i, b) (pderiv (i, a) f)) +
              x (i, a) * ((if a = b then 1 else 0) - x (i, b)) *
                (eval p (pderiv (i, b) (pderiv (i, a) f)) -
                  eval x (pderiv (i, b) (pderiv (i, a) f)))| := by
            refine (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
            have hν1 : 1 / (ν i : ℝ) ≤ 1 :=
              div_le_one_of_le₀ (by exact_mod_cast hν i) (by positivity)
            rw [abs_mul, abs_of_nonneg (by positivity)]
            refine (mul_le_of_le_one_left (abs_nonneg _) hν1).trans ?_
            exact (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ =>
              abs_sum_le_sum_abs _ _)
        _ ≤ ∑ i : Fin d, ∑ a : α, ∑ b : α,
            (3 * (Kstep / (N : ℝ)) * mvPolyCoeffNorm (pderiv (i, b) (pderiv (i, a) f)) +
              M * L2 (i, a) (i, b) * (Kstep / (N : ℝ))) := by
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun a _ =>
              Finset.sum_le_sum fun b _ => (abs_add_le _ _).trans (add_le_add ?_ ?_)
            · rw [abs_mul]
              have hcov_diff : |p (i, a) * ((if a = b then 1 else 0) - p (i, b)) -
                  x (i, a) * ((if a = b then 1 else 0) - x (i, b))| ≤ 3 * (Kstep / (N : ℝ)) := by
                have hfac : p (i, a) * ((if a = b then 1 else 0) - p (i, b)) -
                    x (i, a) * ((if a = b then 1 else 0) - x (i, b)) =
                    (p (i, a) - x (i, a)) * ((if a = b then 1 else 0) - p (i, b)) -
                      x (i, a) * (p (i, b) - x (i, b)) := by ring
                rw [hfac]
                have h1 : |((if a = b then (1 : ℝ) else 0) - p (i, b))| ≤ 2 := by
                  split_ifs <;>
                    exact abs_le.mpr ⟨by linarith [(hp (i, b)).2], by linarith [(hp (i, b)).1]⟩
                calc _ ≤ |(p (i, a) - x (i, a)) * ((if a = b then 1 else 0) - p (i, b))| +
                      |x (i, a) * (p (i, b) - x (i, b))| := abs_sub _ _
                  _ ≤ (Kstep / (N : ℝ)) * 2 + 1 * (Kstep / (N : ℝ)) := by
                      rw [abs_mul, abs_mul, abs_of_nonneg (hx (i, a)).1]
                      exact add_le_add
                        (mul_le_mul (hpx_le (i, a)) h1 (abs_nonneg _) (by positivity))
                        (mul_le_mul (hx (i, a)).2 (hpx_le (i, b)) (abs_nonneg _) zero_le_one)
                  _ = 3 * (Kstep / (N : ℝ)) := by ring
              exact mul_le_mul hcov_diff (abs_eval_le_mvPolyCoeffNorm _ hp)
                (abs_nonneg _) (by positivity)
            · rw [abs_mul]
              have hxcov : |x (i, a) * ((if a = b then 1 else 0) - x (i, b))| ≤ 1 := by
                rw [abs_mul, abs_of_nonneg (hx (i, a)).1]
                have h2 : |(if a = b then (1 : ℝ) else 0) - x (i, b)| ≤ 1 := by
                  split_ifs <;>
                    exact abs_le.mpr ⟨by linarith [(hx (i, b)).2], by linarith [(hx (i, b)).1]⟩
                exact mul_le_one_of_Icc (hx (i, a)).1 (hx (i, a)).2 (abs_nonneg _) h2
              have hsumpx : ∑ w : Fin d × α, |p w - x w| ≤ M * (Kstep / (N : ℝ)) := by
                calc ∑ w : Fin d × α, |p w - x w| ≤ ∑ _w : Fin d × α, (Kstep / (N : ℝ)) :=
                      Finset.sum_le_sum fun w _ => hpx_le w
                  _ = M * (Kstep / (N : ℝ)) := by simp [M]
              have hlip : |eval p (pderiv (i, b) (pderiv (i, a) f)) -
                  eval x (pderiv (i, b) (pderiv (i, a) f))| ≤
                  L2 (i, a) (i, b) * (M * (Kstep / (N : ℝ))) :=
                (hL2 (i, a) (i, b) x hx p hp).trans
                  (mul_le_mul_of_nonneg_left hsumpx (hL20 (i, a) (i, b)))
              calc _ ≤ 1 * (L2 (i, a) (i, b) * (M * (Kstep / (N : ℝ)))) :=
                    mul_le_mul hxcov hlip (abs_nonneg _) zero_le_one
                _ = M * L2 (i, a) (i, b) * (Kstep / (N : ℝ)) := by ring
        _ = (3 * B2 * Kstep + M * L2max * Kstep) / (N : ℝ) := by
            simp only [sum_add_distrib, ← mul_sum, ← sum_mul, hB2def, hL2maxdef]
            ring
    calc (1 / 2) * _ ≤ (1 / 2) * ((3 * B2 * Kstep + M * L2max * Kstep) / (N : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = (1 / 2) * (3 * B2 * Kstep + M * L2max * Kstep) / (N : ℝ) := by ring
  have hT1 : |(N : ℝ) * (eval p f - eval x f) -
      ∑ i : Fin d, ∑ a : α, drift x i a * eval x (pderiv (i, a) f)| ≤
      (M * C1 * Kstep ^ 2 + B1 * Kdrift) / (N : ℝ) := by
    have hsplit : (N : ℝ) * (eval p f - eval x f) -
        ∑ i : Fin d, ∑ a : α, drift x i a * eval x (pderiv (i, a) f) =
        (N : ℝ) * (eval p f - eval x f - ∑ u : Fin d × α, (p u - x u) * eval x (pderiv u f)) +
          ∑ u : Fin d × α, ((N : ℝ) * (p u - x u) - drift x u.1 u.2) * eval x (pderiv u f) := by
      have hsum_eq : ∑ u : Fin d × α, ((N : ℝ) * (p u - x u) - drift x u.1 u.2) *
            eval x (pderiv u f) =
          (N : ℝ) * (∑ u : Fin d × α, (p u - x u) * eval x (pderiv u f)) -
            ∑ i : Fin d, ∑ a : α, drift x i a * eval x (pderiv (i, a) f) := by
        rw [mul_sum, ← Fintype.sum_prod_type (fun u : Fin d × α =>
          drift x u.1 u.2 * eval x (pderiv u f)), ← sum_sub_distrib]
        exact Finset.sum_congr rfl fun u _ => by ring
      rw [hsum_eq]
      ring
    rw [hsplit]
    refine (abs_add_le _ _).trans ?_
    have ha : |(N : ℝ) * (eval p f - eval x f -
        ∑ u : Fin d × α, (p u - x u) * eval x (pderiv u f))| ≤
        M * C1 * Kstep ^ 2 / (N : ℝ) := by
      rw [abs_mul, abs_of_nonneg hNpos.le]
      have hsqsum : ∑ u : Fin d × α, (p u - x u) ^ 2 ≤ M * (Kstep / (N : ℝ)) ^ 2 := by
        calc ∑ u : Fin d × α, (p u - x u) ^ 2 ≤ ∑ _u : Fin d × α, (Kstep / (N : ℝ)) ^ 2 := by
              refine Finset.sum_le_sum fun u _ => ?_
              rw [← sq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) (hpx_le u) 2
          _ = M * (Kstep / (N : ℝ)) ^ 2 := by simp [M]
      calc (N : ℝ) * |eval p f - eval x f - ∑ u : Fin d × α, (p u - x u) * eval x (pderiv u f)|
          ≤ (N : ℝ) * (C1 * ∑ u : Fin d × α, (p u - x u) ^ 2) :=
            mul_le_mul_of_nonneg_left (ht1 x hx p hp) hNpos.le
        _ ≤ (N : ℝ) * (C1 * (M * (Kstep / (N : ℝ)) ^ 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsqsum hC1) hNpos.le
        _ = M * C1 * Kstep ^ 2 / (N : ℝ) := by field_simp
    have hb : |∑ u : Fin d × α, ((N : ℝ) * (p u - x u) - drift x u.1 u.2) *
        eval x (pderiv u f)| ≤ B1 * Kdrift / (N : ℝ) := by
      calc _ ≤ ∑ u : Fin d × α, |((N : ℝ) * (p u - x u) - drift x u.1 u.2) *
            eval x (pderiv u f)| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ u : Fin d × α, (Kdrift / (N : ℝ)) * mvPolyCoeffNorm (pderiv u f) := by
            refine Finset.sum_le_sum fun ⟨i, a⟩ _ => ?_
            rw [abs_mul]
            exact mul_le_mul (hpx_err N hNN0 x hx_simp i a)
              (abs_eval_le_mvPolyCoeffNorm _ hx) (abs_nonneg _) (by positivity)
        _ = B1 * Kdrift / (N : ℝ) := by rw [← mul_sum, ← hB1def]; ring
    calc _ ≤ M * C1 * Kstep ^ 2 / (N : ℝ) + B1 * Kdrift / (N : ℝ) := add_le_add ha hb
      _ = (M * C1 * Kstep ^ 2 + B1 * Kdrift) / (N : ℝ) := by ring
  have hTR3 : |(N : ℝ) * ch.expect R3 k| ≤ 3 * M * C3 / (N : ℝ) := by
    rw [abs_mul, abs_of_nonneg hNpos.le]
    calc (N : ℝ) * |ch.expect R3 k| ≤ (N : ℝ) * (3 * M * C3 / (N : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hER3 hNpos.le
      _ = 3 * M * C3 / (N : ℝ) := by field_simp
  have htotal : (N : ℝ) * (ch.expect (fun k' => eval (demeGrid k') f) k - eval x f) -
      prodMultinomGen drift ν f x =
      ((N : ℝ) * (eval p f - eval x f) -
        ∑ i : Fin d, ∑ a : α, drift x i a * eval x (pderiv (i, a) f)) +
      ((N : ℝ) * ((1 / 2) * ∑ i : Fin d, ∑ a : α, ∑ b : α,
        (p (i, a) * ((if a = b then 1 else 0) - p (i, b)) / ((ν i * N : ℕ) : ℝ)) *
          eval p (pderiv (i, b) (pderiv (i, a) f))) -
        (1 / 2) * ∑ i : Fin d, (1 / (ν i : ℝ)) * ∑ a : α, ∑ b : α,
          x (i, a) * ((if a = b then 1 else 0) - x (i, b)) *
            eval x (pderiv (i, a) (pderiv (i, b) f))) +
      (N : ℝ) * ((1 / 6) * ∑ u : Fin d × α, ∑ v : Fin d × α, ∑ w : Fin d × α,
        ch.expect (fun k' => (demeGrid k' u - p u) * (demeGrid k' v - p v) *
          (demeGrid k' w - p w)) k * eval p (pderiv w (pderiv v (pderiv u f)))) +
      (N : ℝ) * ch.expect R3 k := by
    have h1 : ch.expect (fun k' => eval (demeGrid k') f) k - eval x f =
        (ch.expect (fun k' => eval (demeGrid k') f) k - eval p f) + (eval p f - eval x f) := by
      ring
    rw [h1, hE_decomp]
    dsimp only [prodMultinomGen]
    ring
  change |(N : ℝ) * (ch.expect (fun k' => eval (demeGrid k') f) k - eval x f) -
      prodMultinomGen drift ν f x| ≤ C / (N : ℝ)
  rw [htotal]
  have htri1 := abs_add_le
    (((N : ℝ) * (eval p f - eval x f) -
      ∑ i : Fin d, ∑ a : α, drift x i a * eval x (pderiv (i, a) f)) +
    ((N : ℝ) * ((1 / 2) * ∑ i : Fin d, ∑ a : α, ∑ b : α,
      (p (i, a) * ((if a = b then 1 else 0) - p (i, b)) / ((ν i * N : ℕ) : ℝ)) *
        eval p (pderiv (i, b) (pderiv (i, a) f))) -
      (1 / 2) * ∑ i : Fin d, (1 / (ν i : ℝ)) * ∑ a : α, ∑ b : α,
        x (i, a) * ((if a = b then 1 else 0) - x (i, b)) *
          eval x (pderiv (i, a) (pderiv (i, b) f))) +
    (N : ℝ) * ((1 / 6) * ∑ u : Fin d × α, ∑ v : Fin d × α, ∑ w : Fin d × α,
      ch.expect (fun k' => (demeGrid k' u - p u) * (demeGrid k' v - p v) *
        (demeGrid k' w - p w)) k * eval p (pderiv w (pderiv v (pderiv u f)))))
    ((N : ℝ) * ch.expect R3 k)
  have htri2 := abs_add_le
    (((N : ℝ) * (eval p f - eval x f) -
      ∑ i : Fin d, ∑ a : α, drift x i a * eval x (pderiv (i, a) f)) +
    ((N : ℝ) * ((1 / 2) * ∑ i : Fin d, ∑ a : α, ∑ b : α,
      (p (i, a) * ((if a = b then 1 else 0) - p (i, b)) / ((ν i * N : ℕ) : ℝ)) *
        eval p (pderiv (i, b) (pderiv (i, a) f))) -
      (1 / 2) * ∑ i : Fin d, (1 / (ν i : ℝ)) * ∑ a : α, ∑ b : α,
        x (i, a) * ((if a = b then 1 else 0) - x (i, b)) *
          eval x (pderiv (i, a) (pderiv (i, b) f))))
    ((N : ℝ) * ((1 / 6) * ∑ u : Fin d × α, ∑ v : Fin d × α, ∑ w : Fin d × α,
      ch.expect (fun k' => (demeGrid k' u - p u) * (demeGrid k' v - p v) *
        (demeGrid k' w - p w)) k * eval p (pderiv w (pderiv v (pderiv u f)))))
  have htri3 := abs_add_le
    ((N : ℝ) * (eval p f - eval x f) -
      ∑ i : Fin d, ∑ a : α, drift x i a * eval x (pderiv (i, a) f))
    ((N : ℝ) * ((1 / 2) * ∑ i : Fin d, ∑ a : α, ∑ b : α,
      (p (i, a) * ((if a = b then 1 else 0) - p (i, b)) / ((ν i * N : ℕ) : ℝ)) *
        eval p (pderiv (i, b) (pderiv (i, a) f))) -
      (1 / 2) * ∑ i : Fin d, (1 / (ν i : ℝ)) * ∑ a : α, ∑ b : α,
        x (i, a) * ((if a = b then 1 else 0) - x (i, b)) *
          eval x (pderiv (i, a) (pderiv (i, b) f)))
  have hCeq : C / (N : ℝ) =
      (M * C1 * Kstep ^ 2 + B1 * Kdrift) / (N : ℝ) +
      (1 / 2) * (3 * B2 * Kstep + M * L2max * Kstep) / (N : ℝ) +
      (1 / 6) * B3 / (N : ℝ) +
      3 * M * C3 / (N : ℝ) := by
    dsimp only [C]; ring
  linarith

end ProductMultinomialEngine

section IslandTwoLocus

/-- Source: ewens2004, ch. 5; nagylaki1992, ch. 6; durrett2008, ch. 8. -/
abbrev IslandTwoLocusState (d : ℕ) (ν : Fin d → ℕ) (N : ℕ) :=
  DemeSimplex d Gamete ν N

/-- Source: nagylaki1992, ch. 6; durrett2008, ch. 8. -/
noncomputable def demeMeanGamete {d : ℕ} (x : Fin d × Gamete → ℝ) (g : Gamete) : ℝ :=
  (∑ j : Fin d, x (j, g)) / (d : ℝ)

private theorem demeMeanGamete_mem_probSimplex {d : ℕ} (hd : 0 < d)
    {x : Fin d × Gamete → ℝ} (hx : ∀ j, (fun g => x (j, g)) ∈ probSimplex Gamete) :
    demeMeanGamete x ∈ probSimplex Gamete := by
  have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hd0 : (d : ℝ) ≠ 0 := hdpos.ne'
  refine ⟨fun g => div_nonneg (Finset.sum_nonneg fun j _ => (hx j).1 g) hdpos.le, ?_⟩
  dsimp only [demeMeanGamete]
  rw [← Finset.sum_div, Finset.sum_comm]
  have hs : ∑ j : Fin d, ∑ g : Gamete, x (j, g) = (d : ℝ) := by
    simp_rw [fun j => (hx j).2]
    simp
  rw [hs, div_self hd0]

/-- Source: nagylaki1992, ch. 6; durrett2008, ch. 8. -/
noncomputable def islandTwoLocusMigStep {d : ℕ} (M : ℝ) (N : ℕ)
    (x : Fin d × Gamete → ℝ) (i : Fin d) (g : Gamete) : ℝ :=
  let m := min 1 (max 0 (M / (N : ℝ)))
  (1 - m) * x (i, g) + m * demeMeanGamete x g

private theorem islandTwoLocusMigStep_mem_probSimplex {d : ℕ} (M : ℝ) (N : ℕ)
    {x : Fin d × Gamete → ℝ} (hx : ∀ j, (fun g => x (j, g)) ∈ probSimplex Gamete) (i : Fin d) :
    islandTwoLocusMigStep M N x i ∈ probSimplex Gamete := by
  have hd : 0 < d := Nat.zero_lt_of_lt i.isLt
  have hbar := demeMeanGamete_mem_probSimplex hd hx
  let m := min 1 (max 0 (M / (N : ℝ)))
  have hm0 : 0 ≤ m := le_min zero_le_one (le_max_left _ _)
  have hm1 : m ≤ 1 := min_le_left _ _
  refine ⟨fun g => add_nonneg (mul_nonneg (by linarith) ((hx i).1 g))
    (mul_nonneg hm0 (hbar.1 g)), ?_⟩
  dsimp only [islandTwoLocusMigStep]
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, (hx i).2, hbar.2]
  ring

private theorem mem_gameteSimplex_iff_probSimplex (p : Gamete → ℝ) :
    p ∈ gameteSimplex 2 2 ↔ p ∈ probSimplex Gamete := Iff.rfl

/-- Source: ewens2004, ch. 5; nagylaki1992, ch. 6; durrett2008, ch. 8. -/
noncomputable def islandTwoLocusStepProb {d : ℕ} (M θA θB ρ : ℝ) (πA πB : Fin 2 → ℝ) (N : ℕ)
    (x : Fin d × Gamete → ℝ) (i : Fin d) : Gamete → ℝ :=
  twoLocusStepProb θA θB ρ πA πB N (islandTwoLocusMigStep M N x i)

/-- Source: ewens2004, ch. 5; nagylaki1992, ch. 6; durrett2008, ch. 8. -/
theorem islandTwoLocusStepProb_mem_probSimplex {d : ℕ} (M θA θB ρ : ℝ)
    {πA πB : Fin 2 → ℝ} (hπA0 : ∀ a, 0 ≤ πA a) (hπA1 : ∑ a, πA a = 1)
    (hπB0 : ∀ b, 0 ≤ πB b) (hπB1 : ∑ b, πB b = 1) (N : ℕ)
    {x : Fin d × Gamete → ℝ} (hx : ∀ j, (fun g => x (j, g)) ∈ probSimplex Gamete) (i : Fin d) :
    islandTwoLocusStepProb M θA θB ρ πA πB N x i ∈ probSimplex Gamete :=
  (mem_gameteSimplex_iff_probSimplex _).mp
    (twoLocusStepProb_mem_simplex θA θB ρ hπA0 hπA1 hπB0 hπB1 N
      ((mem_gameteSimplex_iff_probSimplex _).mpr (islandTwoLocusMigStep_mem_probSimplex M N hx i)))

/-- Source: ewens2004, ch. 5; nagylaki1992, ch. 6; durrett2008, ch. 8. -/
noncomputable def islandTwoLocusWFChain {d : ℕ} (M θA θB ρ : ℝ) (πA πB : Fin 2 → ℝ)
    (hπA0 : ∀ a, 0 ≤ πA a) (hπA1 : ∑ a, πA a = 1)
    (hπB0 : ∀ b, 0 ≤ πB b) (hπB1 : ∑ b, πB b = 1)
    {ν : Fin d → ℕ} (hν : ∀ i, 0 < ν i) (N : ℕ) :
    MarkovChain.FinChain (IslandTwoLocusState d ν N) :=
  prodMultinomChain hν (islandTwoLocusStepProb M θA θB ρ πA πB)
    (fun N _ _ hx i =>
      islandTwoLocusStepProb_mem_probSimplex M θA θB ρ hπA0 hπA1 hπB0 hπB1 N hx i) N

/-- Source: ewens2004, ch. 5; nagylaki1992, ch. 6; durrett2008, ch. 8. -/
noncomputable def islandTwoLocusDrift {d : ℕ} (M θA θB ρ : ℝ) (πA πB : Fin 2 → ℝ)
    (x : Fin d × Gamete → ℝ) (i : Fin d) (g : Gamete) : ℝ :=
  M * (demeMeanGamete x g - x (i, g)) -
    ρ * recombSign g * gameteLD (fun g' => x (i, g')) +
    twoLocusMutDrift θA θB πA πB g (fun g' => x (i, g'))

/-- Source: ewens2004, ch. 5; nagylaki1992, ch. 6; durrett2008, ch. 8. -/
noncomputable def islandTwoLocusGen {d : ℕ} (M θA θB ρ : ℝ) (πA πB : Fin 2 → ℝ)
    (ν : Fin d → ℕ) (f : MvPolynomial (Fin d × Gamete) ℝ) (x : Fin d × Gamete → ℝ) : ℝ :=
  prodMultinomGen (islandTwoLocusDrift M θA θB ρ πA πB) ν f x

/-- Source: ewens2004, ch. 5; ethier_kurtz1986, ch. 4. -/
noncomputable def islandTwoLocusGenFn {d : ℕ} (M θA θB ρ : ℝ) (πA πB : Fin 2 → ℝ)
    (ν : Fin d → ℕ) (q : (Fin d × Gamete → ℝ) → ℝ) : (Fin d × Gamete → ℝ) → ℝ :=
  open scoped Classical in
  if h : q ∈ mvPolyFunctions (Fin d × Gamete) then
    islandTwoLocusGen M θA θB ρ πA πB ν (Classical.choose h)
  else 0

/-- Source: ewens2004, ch. 5; ethier_kurtz1986, ch. 4. -/
theorem islandTwoLocusGenFn_eval {d : ℕ} (M θA θB ρ : ℝ) (πA πB : Fin 2 → ℝ)
    (ν : Fin d → ℕ) (f : MvPolynomial (Fin d × Gamete) ℝ) :
    islandTwoLocusGenFn M θA θB ρ πA πB ν (fun x => eval x f) =
      islandTwoLocusGen M θA θB ρ πA πB ν f := by
  classical
  have hmem : (fun x => eval x f) ∈ mvPolyFunctions (Fin d × Gamete) := ⟨f, rfl⟩
  simp only [islandTwoLocusGenFn, dite_eq_left hmem]
  rw [mvPoly_eval_injective (Classical.choose_spec hmem)]

private theorem gameteMargA_mem_Icc {y : Gamete → ℝ} (hy : y ∈ probSimplex Gamete) (a : Fin 2) :
    0 ≤ gameteMargA y a ∧ gameteMargA y a ≤ 1 := by
  refine ⟨Finset.sum_nonneg fun b _ => hy.1 (a, b), ?_⟩
  have hsum : ∑ a' : Fin 2, gameteMargA y a' = 1 := by
    simpa only [gameteMargA, ← Fintype.sum_prod_type] using hy.2
  exact (Finset.single_le_sum (f := gameteMargA y)
    (fun a' _ => Finset.sum_nonneg fun b _ => hy.1 (a', b)) (mem_univ a)).trans_eq hsum

private theorem gameteMargB_mem_Icc {y : Gamete → ℝ} (hy : y ∈ probSimplex Gamete) (b : Fin 2) :
    0 ≤ gameteMargB y b ∧ gameteMargB y b ≤ 1 := by
  refine ⟨Finset.sum_nonneg fun a _ => hy.1 (a, b), ?_⟩
  have hsum : ∑ b' : Fin 2, gameteMargB y b' = 1 := by
    simp only [gameteMargB]
    rw [Finset.sum_comm, ← Fintype.sum_prod_type]
    exact hy.2
  exact (Finset.single_le_sum (f := gameteMargB y)
    (fun b' _ => Finset.sum_nonneg fun a _ => hy.1 (a, b')) (mem_univ b)).trans_eq hsum

private theorem abs_gameteLD_sub_le {y z : Gamete → ℝ}
    (hy : y ∈ probSimplex Gamete) (hz : z ∈ probSimplex Gamete) {δ : ℝ}
    (hδ : ∀ g, |y g - z g| ≤ δ) :
    |gameteLD y - gameteLD z| ≤ 4 * δ := by
  have hyu := probSimplex_mem_unitCube hy
  have hzu := probSimplex_mem_unitCube hz
  have hprod : ∀ a b : Gamete, |y a * y b - z a * z b| ≤ 2 * δ := by
    intro a b
    have heq : y a * y b - z a * z b = (y a - z a) * y b + z a * (y b - z b) := by ring
    rw [heq]
    have h1 : |(y a - z a) * y b| ≤ δ := by
      rw [abs_mul, abs_of_nonneg (hyu b).1]
      exact (mul_le_of_le_one_right (abs_nonneg _) (hyu b).2).trans (hδ a)
    have h2 : |z a * (y b - z b)| ≤ δ := by
      rw [abs_mul, abs_of_nonneg (hzu a).1]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hzu a).2).trans (hδ b)
    linarith [abs_add_le ((y a - z a) * y b) (z a * (y b - z b))]
  dsimp only [gameteLD, durrettFourGameteLD]
  have hre : y (0, 0) * y (1, 1) - y (0, 1) * y (1, 0) -
      (z (0, 0) * z (1, 1) - z (0, 1) * z (1, 0)) =
      (y (0, 0) * y (1, 1) - z (0, 0) * z (1, 1)) -
      (y (0, 1) * y (1, 0) - z (0, 1) * z (1, 0)) := by ring
  rw [hre]
  linarith [abs_sub (y (0, 0) * y (1, 1) - z (0, 0) * z (1, 1))
    (y (0, 1) * y (1, 0) - z (0, 1) * z (1, 0)), hprod (0, 0) (1, 1), hprod (0, 1) (1, 0)]

private theorem twoLocusStep_local_drift_err {θA θB ρ : ℝ}
    (hθA : 0 ≤ θA) (hθB : 0 ≤ θB) (hρ : 0 ≤ ρ)
    {πA πB : Fin 2 → ℝ} (hπA0 : ∀ a, 0 ≤ πA a) (hπA1 : ∑ a, πA a = 1)
    (hπB0 : ∀ b, 0 ≤ πB b) (hπB1 : ∑ b, πB b = 1)
    {N : ℕ} (hN1 : 1 ≤ N) (hNθA : θA ≤ (N : ℝ)) (hNθB : θB ≤ (N : ℝ)) (hNρ : ρ ≤ (N : ℝ))
    {y : Gamete → ℝ} (hy : y ∈ probSimplex Gamete) (g : Gamete) :
    |(N : ℝ) * (twoLocusStepProb θA θB ρ πA πB N y g - y g) -
      (-ρ * recombSign g * gameteLD y + twoLocusMutDrift θA θB πA πB g y)| ≤
      (4 * θA * θB + 4 * ρ * (2 * θA + 2 * θB + 4 * θA * θB)) / (N : ℝ) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hN0 : (N : ℝ) ≠ 0 := hNpos.ne'
  have hN1r : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have huA_c : min 1 (max 0 (θA / (N : ℝ))) = θA / (N : ℝ) := by
    rw [max_eq_right (div_nonneg hθA hNpos.le), min_eq_right ((div_le_one hNpos).mpr hNθA)]
  have huB_c : min 1 (max 0 (θB / (N : ℝ))) = θB / (N : ℝ) := by
    rw [max_eq_right (div_nonneg hθB hNpos.le), min_eq_right ((div_le_one hNpos).mpr hNθB)]
  have hr_c : min 1 (max 0 (ρ / (N : ℝ))) = ρ / (N : ℝ) := by
    rw [max_eq_right (div_nonneg hρ hNpos.le), min_eq_right ((div_le_one hNpos).mpr hNρ)]
  let uA : ℝ := θA / (N : ℝ)
  let uB : ℝ := θB / (N : ℝ)
  let r : ℝ := ρ / (N : ℝ)
  let ym : Gamete → ℝ := twoLocusMutStep uA uB πA πB y
  have hym_mem : ym ∈ probSimplex Gamete :=
    (mem_gameteSimplex_iff_probSimplex _).mp
      (twoLocusMutStep_mem_simplex (div_nonneg hθA hNpos.le) ((div_le_one hNpos).mpr hNθA)
        (div_nonneg hθB hNpos.le) ((div_le_one hNpos).mpr hNθB) hπA0 hπA1 hπB0 hπB1
        ((mem_gameteSimplex_iff_probSimplex _).mpr hy))
  have hpeq : twoLocusStepProb θA θB ρ πA πB N y g = ym g - r * recombSign g * gameteLD ym := by
    dsimp only [twoLocusStepProb]
    rw [huA_c, huB_c, hr_c]
    exact twoLocusRecombStep_eq_sub_ld r hym_mem.2 g
  have hyu := probSimplex_mem_unitCube hy
  have hπA_le1 : ∀ a, πA a ≤ 1 := fun a =>
    (Finset.single_le_sum (f := πA) (fun a' _ => hπA0 a') (mem_univ a)).trans_eq hπA1
  have hπB_le1 : ∀ b, πB b ≤ 1 := fun b =>
    (Finset.single_le_sum (f := πB) (fun b' _ => hπB0 b') (mem_univ b)).trans_eq hπB1
  have hmut_err : ∀ g', |(N : ℝ) * (ym g' - y g') - twoLocusMutDrift θA θB πA πB g' y| ≤
      4 * θA * θB / (N : ℝ) := by
    intro g'
    have hrem : (N : ℝ) * (ym g' - y g') - twoLocusMutDrift θA θB πA πB g' y =
        (θA * θB / (N : ℝ)) * (πA g'.1 * πB g'.2 - πA g'.1 * gameteMargB y g'.2 -
          πB g'.2 * gameteMargA y g'.1 + y g') := by
      dsimp only [ym, twoLocusMutStep, twoLocusMutDrift, uA, uB]; field_simp; ring
    rw [hrem, abs_mul, abs_of_nonneg (by positivity : 0 ≤ θA * θB / (N : ℝ))]
    have hmA := gameteMargA_mem_Icc hy g'.1
    have hmB := gameteMargB_mem_Icc hy g'.2
    have h4 : |πA g'.1 * πB g'.2 - πA g'.1 * gameteMargB y g'.2 -
        πB g'.2 * gameteMargA y g'.1 + y g'| ≤ 4 := by
      have ha1 : 0 ≤ πA g'.1 * πB g'.2 := mul_nonneg (hπA0 _) (hπB0 _)
      have ha2 : πA g'.1 * πB g'.2 ≤ 1 :=
        mul_le_one_of_Icc (hπA0 _) (hπA_le1 _) (hπB0 _) (hπB_le1 _)
      have hb1 : 0 ≤ πA g'.1 * gameteMargB y g'.2 := mul_nonneg (hπA0 _) hmB.1
      have hb2 : πA g'.1 * gameteMargB y g'.2 ≤ 1 :=
        mul_le_one_of_Icc (hπA0 _) (hπA_le1 _) hmB.1 hmB.2
      have hc1 : 0 ≤ πB g'.2 * gameteMargA y g'.1 := mul_nonneg (hπB0 _) hmA.1
      have hc2 : πB g'.2 * gameteMargA y g'.1 ≤ 1 :=
        mul_le_one_of_Icc (hπB0 _) (hπB_le1 _) hmA.1 hmA.2
      exact abs_le.mpr ⟨by linarith [(hyu g').1, (hyu g').2], by linarith [(hyu g').1, (hyu g').2]⟩
    calc _ ≤ (θA * θB / (N : ℝ)) * 4 := mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = 4 * θA * θB / (N : ℝ) := by ring
  have hym_diff : ∀ g', |ym g' - y g'| ≤ (2 * θA + 2 * θB + 4 * θA * θB) / (N : ℝ) := by
    intro g'
    have hmA := gameteMargA_mem_Icc hy g'.1
    have hmB := gameteMargB_mem_Icc hy g'.2
    have hmd : |twoLocusMutDrift θA θB πA πB g' y| ≤ 2 * θA + 2 * θB := by
      dsimp only [twoLocusMutDrift]
      have h1 : |πA g'.1 * gameteMargB y g'.2 - y g'| ≤ 2 := by
        have p0 : 0 ≤ πA g'.1 * gameteMargB y g'.2 := mul_nonneg (hπA0 _) hmB.1
        have p1 : πA g'.1 * gameteMargB y g'.2 ≤ 1 :=
          mul_le_one_of_Icc (hπA0 _) (hπA_le1 _) hmB.1 hmB.2
        exact abs_le.mpr ⟨by linarith [(hyu g').2], by linarith [(hyu g').1]⟩
      have h2 : |πB g'.2 * gameteMargA y g'.1 - y g'| ≤ 2 := by
        have p0 : 0 ≤ πB g'.2 * gameteMargA y g'.1 := mul_nonneg (hπB0 _) hmA.1
        have p1 : πB g'.2 * gameteMargA y g'.1 ≤ 1 :=
          mul_le_one_of_Icc (hπB0 _) (hπB_le1 _) hmA.1 hmA.2
        exact abs_le.mpr ⟨by linarith [(hyu g').2], by linarith [(hyu g').1]⟩
      calc _ ≤ |θA * (πA g'.1 * gameteMargB y g'.2 - y g')| +
            |θB * (πB g'.2 * gameteMargA y g'.1 - y g')| := abs_add_le _ _
        _ ≤ θA * 2 + θB * 2 := by
            rw [abs_mul, abs_of_nonneg hθA, abs_mul, abs_of_nonneg hθB]
            exact add_le_add (mul_le_mul_of_nonneg_left h1 hθA) (mul_le_mul_of_nonneg_left h2 hθB)
        _ = 2 * θA + 2 * θB := by ring
    have htri := abs_sub_abs_le_abs_sub ((N : ℝ) * (ym g' - y g'))
      (twoLocusMutDrift θA θB πA πB g' y)
    have h4le : 4 * θA * θB / (N : ℝ) ≤ 4 * θA * θB := div_le_self (by positivity) hN1r
    rw [abs_mul, abs_of_nonneg hNpos.le] at htri
    exact (le_div_iff₀' hNpos).mpr (by linarith [hmut_err g'])
  have hld_diff : |gameteLD ym - gameteLD y| ≤
      4 * (2 * θA + 2 * θB + 4 * θA * θB) / (N : ℝ) := by
    have h := abs_gameteLD_sub_le hym_mem hy hym_diff
    linarith [show 4 * ((2 * θA + 2 * θB + 4 * θA * θB) / (N : ℝ)) =
      4 * (2 * θA + 2 * θB + 4 * θA * θB) / (N : ℝ) by ring]
  rw [hpeq]
  have hsplit : (N : ℝ) * (ym g - r * recombSign g * gameteLD ym - y g) -
      (-ρ * recombSign g * gameteLD y + twoLocusMutDrift θA θB πA πB g y) =
      ((N : ℝ) * (ym g - y g) - twoLocusMutDrift θA θB πA πB g y) -
        ρ * recombSign g * (gameteLD ym - gameteLD y) := by
    dsimp only [r]; field_simp; ring
  rw [hsplit]
  have hsign : |recombSign g| = 1 := by
    dsimp only [recombSign, durrettRecombinationSign]; split_ifs <;> norm_num
  have hrec_err : |ρ * recombSign g * (gameteLD ym - gameteLD y)| ≤
      4 * ρ * (2 * θA + 2 * θB + 4 * θA * θB) / (N : ℝ) := by
    rw [abs_mul, abs_mul, abs_of_nonneg hρ, hsign, mul_one]
    calc ρ * |gameteLD ym - gameteLD y|
        ≤ ρ * (4 * (2 * θA + 2 * θB + 4 * θA * θB) / (N : ℝ)) :=
          mul_le_mul_of_nonneg_left hld_diff hρ
      _ = 4 * ρ * (2 * θA + 2 * θB + 4 * θA * θB) / (N : ℝ) := by ring
  calc _ ≤ |(N : ℝ) * (ym g - y g) - twoLocusMutDrift θA θB πA πB g y| +
        |ρ * recombSign g * (gameteLD ym - gameteLD y)| := abs_sub _ _
    _ ≤ 4 * θA * θB / (N : ℝ) +
        4 * ρ * (2 * θA + 2 * θB + 4 * θA * θB) / (N : ℝ) := add_le_add (hmut_err g) hrec_err
    _ = (4 * θA * θB + 4 * ρ * (2 * θA + 2 * θB + 4 * θA * θB)) / (N : ℝ) := by ring

/-- Source: ewens2004, ch. 5; nagylaki1992, ch. 6; durrett2008, ch. 8; ethier_kurtz1986, ch. 4. -/
theorem islandTwoLocusWF_generatorError_le {d : ℕ} {M θA θB ρ : ℝ}
    (hM : 0 ≤ M) (hθA : 0 ≤ θA) (hθB : 0 ≤ θB) (hρ : 0 ≤ ρ)
    {πA πB : Fin 2 → ℝ} (hπA0 : ∀ a, 0 ≤ πA a) (hπA1 : ∑ a, πA a = 1)
    (hπB0 : ∀ b, 0 ≤ πB b) (hπB1 : ∑ b, πB b = 1)
    {ν : Fin d → ℕ} (hν : ∀ i, 0 < ν i) (f : MvPolynomial (Fin d × Gamete) ℝ) :
    ∃ C ≥ 0, ∀ᶠ N in atTop, ∀ k : IslandTwoLocusState d ν N,
      |(N : ℝ) * ((islandTwoLocusWFChain M θA θB ρ πA πB hπA0 hπA1 hπB0 hπB1 hν N).expect
          (fun k' => eval (demeGrid k') f) k - eval (demeGrid k) f) -
        islandTwoLocusGen M θA θB ρ πA πB ν f (demeGrid k)| ≤ C / (N : ℝ) := by
  let N₀ : ℕ := max 1 (max ⌈M⌉₊ (max ⌈θA⌉₊ (max ⌈θB⌉₊ ⌈ρ⌉₊)))
  let Dmax : ℝ := M + ρ + 2 * θA + 2 * θB
  let Kdrift : ℝ := (4 * θA * θB + 4 * ρ * (2 * θA + 2 * θB + 4 * θA * θB)) +
    4 * ρ * M + 3 * (θA + θB) * M
  have hπA_le1 : ∀ a, πA a ≤ 1 := fun a =>
    (Finset.single_le_sum (f := πA) (fun a' _ => hπA0 a') (mem_univ a)).trans_eq hπA1
  have hπB_le1 : ∀ b, πB b ≤ 1 := fun b =>
    (Finset.single_le_sum (f := πB) (fun b' _ => hπB0 b') (mem_univ b)).trans_eq hπB1
  refine prodMultinom_generatorError_le hν
    (islandTwoLocusStepProb M θA θB ρ πA πB)
    (fun N _ _ hx i => islandTwoLocusStepProb_mem_probSimplex M θA θB ρ hπA0 hπA1 hπB0 hπB1 N hx i)
    (islandTwoLocusDrift M θA θB ρ πA πB) (N₀ := N₀) (Kdrift := Kdrift) (Dmax := Dmax)
    (by dsimp [Kdrift]; positivity) (by dsimp [Dmax]; positivity) ?_ ?_ f
  · intro x hx i g
    have hd : 0 < d := Nat.zero_lt_of_lt i.isLt
    have hbar := probSimplex_mem_unitCube (demeMeanGamete_mem_probSimplex hd hx)
    have hxi := probSimplex_mem_unitCube (hx i)
    have hmig : |M * (demeMeanGamete x g - x (i, g))| ≤ M := by
      rw [abs_mul, abs_of_nonneg hM]
      exact mul_le_of_le_one_right hM
        (abs_le.mpr ⟨by linarith [(hbar g).1, (hxi g).2], by linarith [(hbar g).2, (hxi g).1]⟩)
    have hsign : |recombSign g| = 1 := by
      dsimp only [recombSign, durrettRecombinationSign]; split_ifs <;> norm_num
    have hld1 : |gameteLD (fun g' => x (i, g'))| ≤ 1 := by
      dsimp only [gameteLD, durrettFourGameteLD]
      have h00 := hxi (0, 0); have h11 := hxi (1, 1); have h01 := hxi (0, 1); have h10 := hxi (1, 0)
      have ha1 : 0 ≤ x (i, (0, 0)) * x (i, (1, 1)) := mul_nonneg h00.1 h11.1
      have ha2 : x (i, (0, 0)) * x (i, (1, 1)) ≤ 1 := mul_le_one_of_Icc h00.1 h00.2 h11.1 h11.2
      have hb1 : 0 ≤ x (i, (0, 1)) * x (i, (1, 0)) := mul_nonneg h01.1 h10.1
      have hb2 : x (i, (0, 1)) * x (i, (1, 0)) ≤ 1 := mul_le_one_of_Icc h01.1 h01.2 h10.1 h10.2
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hrec : |ρ * recombSign g * gameteLD (fun g' => x (i, g'))| ≤ ρ := by
      rw [abs_mul, abs_mul, abs_of_nonneg hρ, hsign, mul_one]
      exact mul_le_of_le_one_right hρ hld1
    have hmA := gameteMargA_mem_Icc (hx i) g.1
    have hmB := gameteMargB_mem_Icc (hx i) g.2
    have hmut : |twoLocusMutDrift θA θB πA πB g (fun g' => x (i, g'))| ≤ 2 * θA + 2 * θB := by
      dsimp only [twoLocusMutDrift]
      have h1 : |πA g.1 * gameteMargB (fun g' => x (i, g')) g.2 - x (i, g)| ≤ 2 := by
        have p0 : 0 ≤ πA g.1 * gameteMargB (fun g' => x (i, g')) g.2 := mul_nonneg (hπA0 _) hmB.1
        have p1 : πA g.1 * gameteMargB (fun g' => x (i, g')) g.2 ≤ 1 :=
          mul_le_one_of_Icc (hπA0 _) (hπA_le1 _) hmB.1 hmB.2
        exact abs_le.mpr ⟨by linarith [(hxi g).2], by linarith [(hxi g).1]⟩
      have h2 : |πB g.2 * gameteMargA (fun g' => x (i, g')) g.1 - x (i, g)| ≤ 2 := by
        have p0 : 0 ≤ πB g.2 * gameteMargA (fun g' => x (i, g')) g.1 := mul_nonneg (hπB0 _) hmA.1
        have p1 : πB g.2 * gameteMargA (fun g' => x (i, g')) g.1 ≤ 1 :=
          mul_le_one_of_Icc (hπB0 _) (hπB_le1 _) hmA.1 hmA.2
        exact abs_le.mpr ⟨by linarith [(hxi g).2], by linarith [(hxi g).1]⟩
      calc _ ≤ |θA * (πA g.1 * gameteMargB (fun g' => x (i, g')) g.2 - x (i, g))| +
            |θB * (πB g.2 * gameteMargA (fun g' => x (i, g')) g.1 - x (i, g))| := abs_add_le _ _
        _ ≤ θA * 2 + θB * 2 := by
            rw [abs_mul, abs_of_nonneg hθA, abs_mul, abs_of_nonneg hθB]
            exact add_le_add (mul_le_mul_of_nonneg_left h1 hθA) (mul_le_mul_of_nonneg_left h2 hθB)
        _ = 2 * θA + 2 * θB := by ring
    dsimp only [islandTwoLocusDrift, Dmax]
    have ht1 := abs_add_le
      (M * (demeMeanGamete x g - x (i, g)) - ρ * recombSign g * gameteLD (fun g' => x (i, g')))
      (twoLocusMutDrift θA θB πA πB g (fun g' => x (i, g')))
    have ht2 := abs_sub (M * (demeMeanGamete x g - x (i, g)))
      (ρ * recombSign g * gameteLD (fun g' => x (i, g')))
    linarith
  · intro N hN x hx i g
    have hN1 : 1 ≤ N := le_trans (le_max_left _ _) hN
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    have hN0 : (N : ℝ) ≠ 0 := hNpos.ne'
    have hNM : M ≤ (N : ℝ) := (Nat.le_ceil M).trans (by
      exact_mod_cast le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN)
    have hNθA : θA ≤ (N : ℝ) := (Nat.le_ceil θA).trans (by
      exact_mod_cast le_trans
        (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hN)
    have hNθB : θB ≤ (N : ℝ) := (Nat.le_ceil θB).trans (by
      exact_mod_cast le_trans
        (le_trans (le_max_left _ _)
          (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hN)
    have hNρ : ρ ≤ (N : ℝ) := (Nat.le_ceil ρ).trans (by
      exact_mod_cast le_trans
        (le_trans (le_max_right _ _)
          (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hN)
    have hd : 0 < d := Nat.zero_lt_of_lt i.isLt
    have hbar := probSimplex_mem_unitCube (demeMeanGamete_mem_probSimplex hd hx)
    have hxi := probSimplex_mem_unitCube (hx i)
    let y := islandTwoLocusMigStep M N x i
    have hy : y ∈ probSimplex Gamete := islandTwoLocusMigStep_mem_probSimplex M N hx i
    have hm_c : min 1 (max 0 (M / (N : ℝ))) = M / (N : ℝ) := by
      rw [max_eq_right (div_nonneg hM hNpos.le), min_eq_right ((div_le_one hNpos).mpr hNM)]
    have hy_sub : ∀ g', y g' - x (i, g') = (M / (N : ℝ)) * (demeMeanGamete x g' - x (i, g')) := by
      intro g'; dsimp only [y, islandTwoLocusMigStep]; rw [hm_c]; ring
    have hy_diff : ∀ g', |y g' - x (i, g')| ≤ M / (N : ℝ) := by
      intro g'
      rw [hy_sub g', abs_mul, abs_of_nonneg (div_nonneg hM hNpos.le)]
      exact mul_le_of_le_one_right (div_nonneg hM hNpos.le)
        (abs_le.mpr ⟨by linarith [(hbar g').1, (hxi g').2], by linarith [(hbar g').2, (hxi g').1]⟩)
    have hsplit : (N : ℝ) * (islandTwoLocusStepProb M θA θB ρ πA πB N x i g - x (i, g)) -
        islandTwoLocusDrift M θA θB ρ πA πB x i g =
        ((N : ℝ) * (twoLocusStepProb θA θB ρ πA πB N y g - y g) -
          (-ρ * recombSign g * gameteLD y + twoLocusMutDrift θA θB πA πB g y)) -
        ρ * recombSign g * (gameteLD y - gameteLD (fun g' => x (i, g'))) +
        (twoLocusMutDrift θA θB πA πB g y -
          twoLocusMutDrift θA θB πA πB g (fun g' => x (i, g'))) := by
      dsimp only [islandTwoLocusStepProb, islandTwoLocusDrift]
      have hNy : (N : ℝ) * (y g - x (i, g)) = M * (demeMeanGamete x g - x (i, g)) := by
        rw [hy_sub g]; field_simp
      change (N : ℝ) * (twoLocusStepProb θA θB ρ πA πB N y g - x (i, g)) - _ = _
      linarith
    have h1 := twoLocusStep_local_drift_err hθA hθB hρ hπA0 hπA1 hπB0 hπB1
      hN1 hNθA hNθB hNρ hy g
    have hsign : |recombSign g| = 1 := by
      dsimp only [recombSign, durrettRecombinationSign]; split_ifs <;> norm_num
    have h2 : |ρ * recombSign g * (gameteLD y - gameteLD (fun g' => x (i, g')))| ≤
        4 * ρ * M / (N : ℝ) := by
      rw [abs_mul, abs_mul, abs_of_nonneg hρ, hsign, mul_one]
      have hld := abs_gameteLD_sub_le hy (hx i) hy_diff
      calc ρ * |gameteLD y - gameteLD (fun g' => x (i, g'))|
          ≤ ρ * (4 * (M / (N : ℝ))) := mul_le_mul_of_nonneg_left hld hρ
        _ = 4 * ρ * M / (N : ℝ) := by ring
    have h3 : |twoLocusMutDrift θA θB πA πB g y -
        twoLocusMutDrift θA θB πA πB g (fun g' => x (i, g'))| ≤
        3 * (θA + θB) * M / (N : ℝ) := by
      have hmB_diff : |gameteMargB y g.2 - gameteMargB (fun g' => x (i, g')) g.2| ≤
          2 * (M / (N : ℝ)) := by
        dsimp only [gameteMargB]
        rw [← sum_sub_distrib]
        calc _ ≤ ∑ a : Fin 2, |y (a, g.2) - x (i, (a, g.2))| := abs_sum_le_sum_abs _ _
          _ ≤ ∑ _a : Fin 2, (M / (N : ℝ)) := Finset.sum_le_sum fun a _ => hy_diff (a, g.2)
          _ = 2 * (M / (N : ℝ)) := by simp
      have hmA_diff : |gameteMargA y g.1 - gameteMargA (fun g' => x (i, g')) g.1| ≤
          2 * (M / (N : ℝ)) := by
        dsimp only [gameteMargA]
        rw [← sum_sub_distrib]
        calc _ ≤ ∑ b : Fin 2, |y (g.1, b) - x (i, (g.1, b))| := abs_sum_le_sum_abs _ _
          _ ≤ ∑ _b : Fin 2, (M / (N : ℝ)) := Finset.sum_le_sum fun b _ => hy_diff (g.1, b)
          _ = 2 * (M / (N : ℝ)) := by simp
      have hre : twoLocusMutDrift θA θB πA πB g y -
          twoLocusMutDrift θA θB πA πB g (fun g' => x (i, g')) =
          θA * (πA g.1 * (gameteMargB y g.2 - gameteMargB (fun g' => x (i, g')) g.2) -
            (y g - x (i, g))) +
          θB * (πB g.2 * (gameteMargA y g.1 - gameteMargA (fun g' => x (i, g')) g.1) -
            (y g - x (i, g))) := by
        dsimp only [twoLocusMutDrift]; ring
      rw [hre]
      have hA : |θA * (πA g.1 * (gameteMargB y g.2 - gameteMargB (fun g' => x (i, g')) g.2) -
          (y g - x (i, g)))| ≤ 3 * θA * (M / (N : ℝ)) := by
        rw [abs_mul, abs_of_nonneg hθA]
        have hsub : |πA g.1 * (gameteMargB y g.2 - gameteMargB (fun g' => x (i, g')) g.2) -
            (y g - x (i, g))| ≤ 3 * (M / (N : ℝ)) := by
          have hp1 : |πA g.1 * (gameteMargB y g.2 - gameteMargB (fun g' => x (i, g')) g.2)| ≤
              2 * (M / (N : ℝ)) := by
            rw [abs_mul, abs_of_nonneg (hπA0 _)]
            exact (mul_le_of_le_one_left (abs_nonneg _) (hπA_le1 _)).trans hmB_diff
          linarith [abs_sub (πA g.1 * (gameteMargB y g.2 - gameteMargB (fun g' => x (i, g')) g.2))
            (y g - x (i, g)), hy_diff g]
        nlinarith
      have hB : |θB * (πB g.2 * (gameteMargA y g.1 - gameteMargA (fun g' => x (i, g')) g.1) -
          (y g - x (i, g)))| ≤ 3 * θB * (M / (N : ℝ)) := by
        rw [abs_mul, abs_of_nonneg hθB]
        have hsub : |πB g.2 * (gameteMargA y g.1 - gameteMargA (fun g' => x (i, g')) g.1) -
            (y g - x (i, g))| ≤ 3 * (M / (N : ℝ)) := by
          have hp1 : |πB g.2 * (gameteMargA y g.1 - gameteMargA (fun g' => x (i, g')) g.1)| ≤
              2 * (M / (N : ℝ)) := by
            rw [abs_mul, abs_of_nonneg (hπB0 _)]
            exact (mul_le_of_le_one_left (abs_nonneg _) (hπB_le1 _)).trans hmA_diff
          linarith [abs_sub (πB g.2 * (gameteMargA y g.1 - gameteMargA (fun g' => x (i, g')) g.1))
            (y g - x (i, g)), hy_diff g]
        nlinarith
      have htri := abs_add_le
        (θA * (πA g.1 * (gameteMargB y g.2 - gameteMargB (fun g' => x (i, g')) g.2) -
          (y g - x (i, g))))
        (θB * (πB g.2 * (gameteMargA y g.1 - gameteMargA (fun g' => x (i, g')) g.1) -
          (y g - x (i, g))))
      have hr : 3 * θA * (M / (N : ℝ)) + 3 * θB * (M / (N : ℝ)) =
          3 * (θA + θB) * M / (N : ℝ) := by ring
      linarith
    rw [hsplit]
    have ht1 := abs_add_le
      (((N : ℝ) * (twoLocusStepProb θA θB ρ πA πB N y g - y g) -
        (-ρ * recombSign g * gameteLD y + twoLocusMutDrift θA θB πA πB g y)) -
        ρ * recombSign g * (gameteLD y - gameteLD (fun g' => x (i, g'))))
      (twoLocusMutDrift θA θB πA πB g y -
        twoLocusMutDrift θA θB πA πB g (fun g' => x (i, g')))
    have ht2 := abs_sub
      ((N : ℝ) * (twoLocusStepProb θA θB ρ πA πB N y g - y g) -
        (-ρ * recombSign g * gameteLD y + twoLocusMutDrift θA θB πA πB g y))
      (ρ * recombSign g * (gameteLD y - gameteLD (fun g' => x (i, g'))))
    have hKeq : Kdrift / (N : ℝ) =
        (4 * θA * θB + 4 * ρ * (2 * θA + 2 * θB + 4 * θA * θB)) / (N : ℝ) +
        4 * ρ * M / (N : ℝ) + 3 * (θA + θB) * M / (N : ℝ) := by dsimp [Kdrift]; ring
    linarith

/-- Source: ewens2004, ch. 5; nagylaki1992, ch. 6; durrett2008, ch. 8; ethier_kurtz1986, ch. 4. -/
theorem islandTwoLocusWF_generatorLimit {d : ℕ} {M θA θB ρ : ℝ}
    (hM : 0 ≤ M) (hθA : 0 ≤ θA) (hθB : 0 ≤ θB) (hρ : 0 ≤ ρ)
    {πA πB : Fin 2 → ℝ} (hπA0 : ∀ a, 0 ≤ πA a) (hπA1 : ∑ a, πA a = 1)
    (hπB0 : ∀ b, 0 ≤ πB b) (hπB1 : ∑ b, πB b = 1)
    {ν : Fin d → ℕ} (hν : ∀ i, 0 < ν i) :
    GeneratorLimit (islandTwoLocusWFChain M θA θB ρ πA πB hπA0 hπA1 hπB0 hπB1 hν)
      (fun N => (N : ℝ)) (fun _ => demeGrid)
      (islandTwoLocusGenFn M θA θB ρ πA πB ν) (mvPolyFunctions (Fin d × Gamete)) := by
  refine GeneratorLimit.of_bound fun q hq => ?_
  rcases hq with ⟨f, rfl⟩
  obtain ⟨C, _, hbound⟩ :=
    islandTwoLocusWF_generatorError_le hM hθA hθB hρ hπA0 hπA1 hπB0 hπB1 hν f
  refine ⟨fun N => C / (N : ℝ), tendsto_const_div_atTop_nhds_zero_nat C, ?_⟩
  filter_upwards [hbound] with N hN k
  simpa only [generatorError, Function.comp_def, islandTwoLocusGenFn_eval] using hN k

/-- Source: ewens2004, ch. 5; nagylaki1992, ch. 6; ethier_kurtz1986, ch. 4. -/
theorem islandTwoLocusWF_martingale_problem_error_le {d : ℕ} {M θA θB ρ : ℝ}
    (hM : 0 ≤ M) (hθA : 0 ≤ θA) (hθB : 0 ≤ θB) (hρ : 0 ≤ ρ)
    {πA πB : Fin 2 → ℝ} (hπA0 : ∀ a, 0 ≤ πA a) (hπA1 : ∑ a, πA a = 1)
    (hπB0 : ∀ b, 0 ≤ πB b) (hπB1 : ∑ b, πB b = 1)
    {ν : Fin d → ℕ} (hν : ∀ i, 0 < ν i) (f : MvPolynomial (Fin d × Gamete) ℝ) :
    ∃ C ≥ 0, ∀ᶠ N in atTop, ∀ (m : ℕ) (k : IslandTwoLocusState d ν N),
      |(islandTwoLocusWFChain M θA θB ρ πA πB hπA0 hπA1 hπB0 hπB1 hν N).expectN m
          (fun k' => eval (demeGrid k') f) k -
        eval (demeGrid k) f -
        (1 / (N : ℝ)) * ∑ r ∈ Finset.range m,
          (islandTwoLocusWFChain M θA θB ρ πA πB hπA0 hπA1 hπB0 hπB1 hν N).expectN r
            (fun k' => islandTwoLocusGen M θA θB ρ πA πB ν f (demeGrid k')) k| ≤
        (m : ℝ) / (N : ℝ) ^ 2 * C := by
  obtain ⟨C, hC, hbound⟩ :=
    islandTwoLocusWF_generatorError_le hM hθA hθB hρ hπA0 hπA1 hπB0 hπB1 hν f
  refine ⟨C, hC, ?_⟩
  filter_upwards [hbound, eventually_ge_atTop 1] with N hN hN1 m k
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hmp := finChain_martingale_problem_error_le
    (islandTwoLocusWFChain M θA θB ρ πA πB hπA0 hπA1 hπB0 hπB1 hν N) hNpos
    demeGrid (fun x => eval x f) (islandTwoLocusGen M θA θB ρ πA πB ν f) hN m k
  have hrhs : (m : ℝ) / (N : ℝ) * (C / (N : ℝ)) = (m : ℝ) / (N : ℝ) ^ 2 * C := by field_simp
  rwa [hrhs] at hmp

/-- Source: ewens2004, ch. 5; nagylaki1992, ch. 6; ethier_kurtz1986, ch. 4. -/
theorem islandTwoLocusWF_martingale_problem_tendsto {d : ℕ} {M θA θB ρ : ℝ}
    (hM : 0 ≤ M) (hθA : 0 ≤ θA) (hθB : 0 ≤ θB) (hρ : 0 ≤ ρ)
    {πA πB : Fin 2 → ℝ} (hπA0 : ∀ a, 0 ≤ πA a) (hπA1 : ∑ a, πA a = 1)
    (hπB0 : ∀ b, 0 ≤ πB b) (hπB1 : ∑ b, πB b = 1)
    {ν : Fin d → ℕ} (hν : ∀ i, 0 < ν i) (f : MvPolynomial (Fin d × Gamete) ℝ)
    {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun N : ℕ => ⨆ k : IslandTwoLocusState d ν N,
      |(islandTwoLocusWFChain M θA θB ρ πA πB hπA0 hπA1 hπB0 hπB1 hν N).expectN ⌊t * (N : ℝ)⌋₊
          (fun k' => eval (demeGrid k') f) k -
        eval (demeGrid k) f -
        (1 / (N : ℝ)) * ∑ r ∈ Finset.range ⌊t * (N : ℝ)⌋₊,
          (islandTwoLocusWFChain M θA θB ρ πA πB hπA0 hπA1 hπB0 hπB1 hν N).expectN r
            (fun k' => islandTwoLocusGen M θA θB ρ πA πB ν f (demeGrid k')) k|)
      atTop (𝓝 0) := by
  obtain ⟨C, hC, hbound⟩ :=
    islandTwoLocusWF_martingale_problem_error_le hM hθA hθB hρ hπA0 hπA1 hπB0 hπB1 hν f
  refine squeeze_zero' (Eventually.of_forall fun N => Real.iSup_nonneg fun _ => abs_nonneg _)
    ?_ (tendsto_const_div_atTop_nhds_zero_nat (t * C))
  filter_upwards [hbound, eventually_ge_atTop 1] with N hN hN1
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  refine Real.iSup_le (fun k => (hN ⌊t * (N : ℝ)⌋₊ k).trans ?_) (by positivity)
  have hfl : (⌊t * (N : ℝ)⌋₊ : ℝ) ≤ t * (N : ℝ) := Nat.floor_le (by positivity)
  calc (⌊t * (N : ℝ)⌋₊ : ℝ) / (N : ℝ) ^ 2 * C
      ≤ (t * (N : ℝ)) / (N : ℝ) ^ 2 * C := by gcongr
    _ = t * C / (N : ℝ) := by field_simp

/-- Source: nagylaki1992, ch. 6; durrett2008, ch. 8. -/
theorem islandTwoLocusDrift_coupling_update {d : ℕ} (M θA θB ρ : ℝ) (πA πB : Fin 2 → ℝ)
    (x : Fin d × Gamete → ℝ) {i j : Fin d} (hij : j ≠ i) (g : Gamete) (δ : ℝ) :
    islandTwoLocusDrift M θA θB ρ πA πB (Function.update x (j, g) (x (j, g) + δ)) i g -
      islandTwoLocusDrift M θA θB ρ πA πB x i g =
      (M / (d : ℝ)) * δ := by
  have hd : 0 < d := Nat.zero_lt_of_lt i.isLt
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hxi : (fun g' => Function.update x (j, g) (x (j, g) + δ) (i, g')) =
      (fun g' => x (i, g')) := by
    funext g'
    exact Function.update_of_ne (fun h => hij (congrArg Prod.fst h).symm) _ _
  have hsum : ∑ l : Fin d, Function.update x (j, g) (x (j, g) + δ) (l, g) -
      ∑ l : Fin d, x (l, g) = δ := by
    rw [← sum_sub_distrib, Finset.sum_eq_single j]
    · simp
    · intro l _ hlj
      have hne : (l, g) ≠ (j, g) := fun h => hlj (congrArg Prod.fst h)
      simp [Function.update_of_ne hne]
    · simp
  dsimp only [islandTwoLocusDrift, demeMeanGamete]
  rw [hxi, congrFun hxi g]
  have hmean : (∑ l : Fin d, Function.update x (j, g) (x (j, g) + δ) (l, g)) / (d : ℝ) -
      (∑ l : Fin d, x (l, g)) / (d : ℝ) = δ / (d : ℝ) := by
    rw [← sub_div, hsum]
  calc M * ((∑ l : Fin d, Function.update x (j, g) (x (j, g) + δ) (l, g)) / (d : ℝ) - x (i, g)) -
        ρ * recombSign g * gameteLD (fun g' => x (i, g')) +
        twoLocusMutDrift θA θB πA πB g (fun g' => x (i, g')) -
        (M * ((∑ l : Fin d, x (l, g)) / (d : ℝ) - x (i, g)) -
          ρ * recombSign g * gameteLD (fun g' => x (i, g')) +
          twoLocusMutDrift θA θB πA πB g (fun g' => x (i, g')))
      = M * ((∑ l : Fin d, Function.update x (j, g) (x (j, g) + δ) (l, g)) / (d : ℝ) -
          (∑ l : Fin d, x (l, g)) / (d : ℝ)) := by ring
    _ = M * (δ / (d : ℝ)) := by rw [hmean]
    _ = (M / (d : ℝ)) * δ := by ring

/-- Source: nagylaki1992, ch. 6; durrett2008, ch. 8. -/
theorem islandTwoLocusDrift_nondegenerate_of_pos {d : ℕ} {M : ℝ} (hM : 0 < M)
    (θA θB ρ : ℝ) (πA πB : Fin 2 → ℝ) (x : Fin d × Gamete → ℝ)
    {i j : Fin d} (hij : j ≠ i) (g : Gamete) {δ : ℝ} (hδ : δ ≠ 0) :
    islandTwoLocusDrift M θA θB ρ πA πB (Function.update x (j, g) (x (j, g) + δ)) i g ≠
      islandTwoLocusDrift M θA θB ρ πA πB x i g := by
  have hd : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.isLt)
  intro h
  have hdiff := islandTwoLocusDrift_coupling_update M θA θB ρ πA πB x hij g δ
  rw [h, sub_self] at hdiff
  exact mul_ne_zero (div_ne_zero hM.ne' hd.ne') hδ hdiff.symm

/-- Source: durrett2008, ch. 8; nagylaki1992, ch. 6. -/
noncomputable def ldPolyDeme {d : ℕ} (i : Fin d) : MvPolynomial (Fin d × Gamete) ℝ :=
  X (i, (0, 0)) * X (i, (1, 1)) - X (i, (0, 1)) * X (i, (1, 0))

/-- Source: durrett2008, ch. 8; nagylaki1992, ch. 6. -/
theorem eval_ldPolyDeme {d : ℕ} (i : Fin d) (x : Fin d × Gamete → ℝ) :
    eval x (ldPolyDeme i) = gameteLD (fun g => x (i, g)) := by
  simp [ldPolyDeme, gameteLD, durrettFourGameteLD]

/-- Source: durrett2008, ch. 8; nagylaki1992, ch. 6; ewens2004, ch. 5. -/
theorem islandTwoLocusGen_ldPoly {d : ℕ} (M ρ : ℝ) (πA πB : Fin 2 → ℝ) (ν : Fin d → ℕ)
    (i : Fin d) {x : Fin d × Gamete → ℝ} (hx : ∀ j : Fin d, ∑ g : Gamete, x (j, g) = 1) :
    islandTwoLocusGen M 0 0 ρ πA πB ν (ldPolyDeme i) x =
      -(1 / (ν i : ℝ) + ρ) * gameteLD (fun g => x (i, g)) +
      M * (gameteLD (demeMeanGamete x) - gameteLD (fun g => x (i, g)) +
        (gameteMargA (demeMeanGamete x) 0 - gameteMargA (fun g => x (i, g)) 0) *
          (gameteMargB (demeMeanGamete x) 0 - gameteMargB (fun g => x (i, g)) 0)) := by
  have hd : 0 < d := Nat.zero_lt_of_lt i.isLt
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hbar_sum : ∑ g : Gamete, demeMeanGamete x g = 1 := by
    dsimp only [demeMeanGamete]
    rw [← Finset.sum_div, Finset.sum_comm]
    simp_rw [hx]
    simp [div_self hd0]
  have hxi11 : x (i, (1, 1)) = 1 - x (i, (0, 0)) - x (i, (0, 1)) - x (i, (1, 0)) := by
    have h := hx i
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two] at h
    linarith
  have hxb11 : demeMeanGamete x (1, 1) =
      1 - demeMeanGamete x (0, 0) - demeMeanGamete x (0, 1) - demeMeanGamete x (1, 0) := by
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two] at hbar_sum
    linarith
  have hp1_ne : ∀ j : Fin d, j ≠ i → ∀ g : Gamete, pderiv (j, g) (ldPolyDeme i) = 0 := by
    intro j hji g
    have hne : ∀ g' : Gamete, (i, g') ≠ (j, g) := fun g' h => hji (congrArg Prod.fst h).symm
    simp [ldPolyDeme, Derivation.leibniz, pderiv_X_of_ne (hne _)]
  have hp1_eq : ∀ g : Gamete, pderiv (i, g) (ldPolyDeme i) =
      if g = (0, 0) then X (i, (1, 1))
      else if g = (1, 1) then X (i, (0, 0))
      else if g = (0, 1) then -X (i, (1, 0))
      else -X (i, (0, 1)) := by
    intro ⟨a, b⟩
    fin_cases a <;> fin_cases b <;>
      simp [ldPolyDeme, Derivation.leibniz]
  have hp2_eq : ∀ g h : Gamete, eval x (pderiv (i, g) (pderiv (i, h) (ldPolyDeme i))) =
      if (g = (0, 0) ∧ h = (1, 1)) ∨ (g = (1, 1) ∧ h = (0, 0)) then 1
      else if (g = (0, 1) ∧ h = (1, 0)) ∨ (g = (1, 0) ∧ h = (0, 1)) then -1
      else 0 := by
    intro ⟨a, b⟩ ⟨c, e⟩
    rw [hp1_eq (c, e)]
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases e <;> simp
  dsimp only [islandTwoLocusGen, prodMultinomGen]
  have hsum1 : ∑ j : Fin d, ∑ g : Gamete,
      islandTwoLocusDrift M 0 0 ρ πA πB x j g * eval x (pderiv (j, g) (ldPolyDeme i)) =
      ∑ g : Gamete,
        islandTwoLocusDrift M 0 0 ρ πA πB x i g * eval x (pderiv (i, g) (ldPolyDeme i)) := by
    rw [Finset.sum_eq_single i]
    · intro j _ hji
      refine Finset.sum_eq_zero fun g _ => ?_
      rw [hp1_ne j hji g, map_zero, mul_zero]
    · simp
  have hsum2 : ∑ j : Fin d, (1 / (ν j : ℝ)) * ∑ a : Gamete, ∑ b : Gamete,
      x (j, a) * ((if a = b then 1 else 0) - x (j, b)) *
        eval x (pderiv (j, a) (pderiv (j, b) (ldPolyDeme i))) =
      (1 / (ν i : ℝ)) * ∑ a : Gamete, ∑ b : Gamete,
        x (i, a) * ((if a = b then 1 else 0) - x (i, b)) *
          eval x (pderiv (i, a) (pderiv (i, b) (ldPolyDeme i))) := by
    rw [Finset.sum_eq_single i]
    · intro j _ hji
      have hz : ∑ a : Gamete, ∑ b : Gamete,
          x (j, a) * ((if a = b then 1 else 0) - x (j, b)) *
            eval x (pderiv (j, a) (pderiv (j, b) (ldPolyDeme i))) = 0 := by
        refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
        rw [hp1_ne j hji b, map_zero, map_zero, mul_zero]
      rw [hz, mul_zero]
    · simp
  rw [hsum1, hsum2]
  simp_rw [hp2_eq, hp1_eq]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, islandTwoLocusDrift, twoLocusMutDrift,
    zero_mul, add_zero, recombSign, durrettRecombinationSign, gameteLD, durrettFourGameteLD,
    gameteMargA, gameteMargB]
  norm_num [hxi11, hxb11]
  ring

end IslandTwoLocus

section IslandMultilocus

/-- Source: felsenstein1971; ewens2004, ch. 5. -/
abbrev MultiHap (L : ℕ) := Fin L → Bool

/-- Source: ewens2004, ch. 5; nagylaki1992, ch. 6. -/
abbrev IslandMultilocusState (d L : ℕ) (ν : Fin d → ℕ) (N : ℕ) :=
  DemeSimplex d (MultiHap L) ν N

/-- Source: nagylaki1992, ch. 6; ewens2004, ch. 5. -/
noncomputable def demeMeanHap {d L : ℕ} (x : Fin d × MultiHap L → ℝ) (h : MultiHap L) : ℝ :=
  (∑ j : Fin d, x (j, h)) / (d : ℝ)

private theorem demeMeanHap_mem_probSimplex {d L : ℕ} (hd : 0 < d)
    {x : Fin d × MultiHap L → ℝ} (hx : ∀ j, (fun h => x (j, h)) ∈ probSimplex (MultiHap L)) :
    demeMeanHap x ∈ probSimplex (MultiHap L) := by
  have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hd0 : (d : ℝ) ≠ 0 := hdpos.ne'
  refine ⟨fun h => div_nonneg (Finset.sum_nonneg fun j _ => (hx j).1 h) hdpos.le, ?_⟩
  dsimp only [demeMeanHap]
  rw [← Finset.sum_div, Finset.sum_comm]
  have hs : ∑ j : Fin d, ∑ h : MultiHap L, x (j, h) = (d : ℝ) := by
    simp_rw [fun j => (hx j).2]
    simp
  rw [hs, div_self hd0]

/-- Source: felsenstein1971; ewens2004, ch. 5. -/
def spliceHap {L : ℕ} (k : Fin (L - 1)) (h₁ h₂ : MultiHap L) : MultiHap L :=
  fun l => if l.1 ≤ k.1 then h₁ l else h₂ l

/-- Source: felsenstein1971; ewens2004, ch. 5. -/
def prefixMarg {L : ℕ} (y : MultiHap L → ℝ) (k : Fin (L - 1)) (h : MultiHap L) : ℝ :=
  ∑ h' : MultiHap L, if (∀ l : Fin L, l.1 ≤ k.1 → h' l = h l) then y h' else 0

/-- Source: felsenstein1971; ewens2004, ch. 5. -/
def suffixMarg {L : ℕ} (y : MultiHap L → ℝ) (k : Fin (L - 1)) (h : MultiHap L) : ℝ :=
  ∑ h' : MultiHap L, if (∀ l : Fin L, k.1 < l.1 → h' l = h l) then y h' else 0

private theorem prefixMarg_mem_Icc {L : ℕ} {y : MultiHap L → ℝ} (hy : y ∈ probSimplex (MultiHap L))
    (k : Fin (L - 1)) (h : MultiHap L) :
    0 ≤ prefixMarg y k h ∧ prefixMarg y k h ≤ 1 := by
  refine ⟨Finset.sum_nonneg fun h' _ => by split_ifs; exacts [hy.1 h', le_rfl], ?_⟩
  calc prefixMarg y k h ≤ ∑ h' : MultiHap L, y h' := by
        refine Finset.sum_le_sum fun h' _ => ?_
        split_ifs
        · exact le_rfl
        · exact hy.1 h'
    _ = 1 := hy.2

private theorem suffixMarg_mem_Icc {L : ℕ} {y : MultiHap L → ℝ} (hy : y ∈ probSimplex (MultiHap L))
    (k : Fin (L - 1)) (h : MultiHap L) :
    0 ≤ suffixMarg y k h ∧ suffixMarg y k h ≤ 1 := by
  refine ⟨Finset.sum_nonneg fun h' _ => by split_ifs; exacts [hy.1 h', le_rfl], ?_⟩
  calc suffixMarg y k h ≤ ∑ h' : MultiHap L, y h' := by
        refine Finset.sum_le_sum fun h' _ => ?_
        split_ifs
        · exact le_rfl
        · exact hy.1 h'
    _ = 1 := hy.2

private theorem sum_prefixMarg_mul_suffixMarg {L : ℕ} (y : MultiHap L → ℝ) (k : Fin (L - 1)) :
    ∑ h : MultiHap L, prefixMarg y k h * suffixMarg y k h = (∑ h : MultiHap L, y h) ^ 2 := by
  have hexp : ∀ h : MultiHap L, prefixMarg y k h * suffixMarg y k h =
      ∑ h₁ : MultiHap L, ∑ h₂ : MultiHap L,
        (if (∀ l : Fin L, l.1 ≤ k.1 → h₁ l = h l) ∧ (∀ l : Fin L, k.1 < l.1 → h₂ l = h l)
          then y h₁ * y h₂ else 0) := by
    intro h
    dsimp only [prefixMarg, suffixMarg]
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun h₁ _ => Finset.sum_congr rfl fun h₂ _ => ?_
    split_ifs <;> simp_all
  simp_rw [hexp]
  rw [Finset.sum_comm]
  have hinner : ∀ h₁ : MultiHap L,
      (∑ h : MultiHap L, ∑ h₂ : MultiHap L,
        if (∀ l : Fin L, l.1 ≤ k.1 → h₁ l = h l) ∧ (∀ l : Fin L, k.1 < l.1 → h₂ l = h l)
        then y h₁ * y h₂ else 0) =
      ∑ h₂ : MultiHap L, y h₁ * y h₂ := by
    intro h₁
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h₂ _ => ?_
    rw [Finset.sum_eq_single (spliceHap k h₁ h₂)]
    · have hcond : (∀ l : Fin L, l.1 ≤ k.1 → h₁ l = spliceHap k h₁ h₂ l) ∧
          (∀ l : Fin L, k.1 < l.1 → h₂ l = spliceHap k h₁ h₂ l) := by
        constructor
        · intro l hl; simp [spliceHap, hl]
        · intro l hl; simp [spliceHap, Nat.not_le.mpr hl]
      rw [ite_eq_left hcond]
    · intro h _ hne
      refine ite_eq_right ?_
      rintro ⟨hpre, hsuf⟩
      apply hne
      funext l
      dsimp only [spliceHap]
      split_ifs with hl
      · exact (hpre l hl).symm
      · exact (hsuf l (Nat.lt_of_not_ge hl)).symm
    · simp
  simp_rw [hinner, ← mul_sum, ← sum_mul, sq]

/-- Source: felsenstein1971; ewens2004, ch. 5. -/
def flipHap {L : ℕ} (l : Fin L) (h : MultiHap L) : MultiHap L :=
  Function.update h l (!h l)

private theorem flipHap_involutive {L : ℕ} (l : Fin L) (h : MultiHap L) :
    flipHap l (flipHap l h) = h := by
  funext l'
  by_cases hll : l' = l
  · subst hll; simp [flipHap]
  · simp [flipHap, hll]

private theorem sum_mut_target {L : ℕ} {π : Fin L → Bool → ℝ}
    (hπ1 : ∀ l, ∑ a : Bool, π l a = 1) (y : MultiHap L → ℝ) (l : Fin L) :
    ∑ h : MultiHap L, π l (h l) * (y h + y (flipHap l h)) = ∑ h : MultiHap L, y h := by
  simp_rw [mul_add, sum_add_distrib]
  have hflip : ∑ h : MultiHap L, π l (h l) * y (flipHap l h) =
      ∑ h : MultiHap L, π l (!h l) * y h := by
    let e : MultiHap L ≃ MultiHap L :=
      ⟨flipHap l, flipHap l, flipHap_involutive l, flipHap_involutive l⟩
    rw [← Fintype.sum_equiv e (fun h => π l (h l) * y (flipHap l h))
      (fun h => π l (!h l) * y h)]
    intro h
    simp [e, flipHap]
  rw [hflip, ← sum_add_distrib]
  refine Finset.sum_congr rfl fun h _ => ?_
  have hb : π l (h l) + π l (!h l) = 1 := by
    have hs := hπ1 l
    rw [Fintype.sum_bool] at hs
    cases h l <;> simp only [Bool.not_false, Bool.not_true] <;> linarith
  calc π l (h l) * y h + π l (!h l) * y h = (π l (h l) + π l (!h l)) * y h := by ring
    _ = y h := by rw [hb, one_mul]

/-- Source: nagylaki1992, ch. 6; ewens2004, ch. 5. -/
noncomputable def multiMigStep {d L : ℕ} (M : ℝ) (N : ℕ)
    (x : Fin d × MultiHap L → ℝ) (i : Fin d) (h : MultiHap L) : ℝ :=
  let m := min 1 (max 0 (M / (N : ℝ)))
  (1 - m) * x (i, h) + m * demeMeanHap x h

private theorem multiMigStep_mem_probSimplex {d L : ℕ} (M : ℝ) (N : ℕ)
    {x : Fin d × MultiHap L → ℝ} (hx : ∀ j, (fun h => x (j, h)) ∈ probSimplex (MultiHap L))
    (i : Fin d) : multiMigStep M N x i ∈ probSimplex (MultiHap L) := by
  have hd : 0 < d := Nat.zero_lt_of_lt i.isLt
  have hbar := demeMeanHap_mem_probSimplex hd hx
  let m := min 1 (max 0 (M / (N : ℝ)))
  have hm0 : 0 ≤ m := le_min zero_le_one (le_max_left _ _)
  have hm1 : m ≤ 1 := min_le_left _ _
  refine ⟨fun h => add_nonneg (mul_nonneg (by linarith) ((hx i).1 h))
    (mul_nonneg hm0 (hbar.1 h)), ?_⟩
  dsimp only [multiMigStep]
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, (hx i).2, hbar.2]
  ring

/-- Source: felsenstein1971; ewens2004, ch. 5. -/
noncomputable def multiRecombRate {L : ℕ} (ρ : Fin (L - 1) → ℝ) (N : ℕ) (k : Fin (L - 1)) : ℝ :=
  ρ k / max (N : ℝ) (∑ k' : Fin (L - 1), ρ k')

/-- Source: felsenstein1971; ewens2004, ch. 5. -/
noncomputable def multiRecombStep {L : ℕ} (ρ : Fin (L - 1) → ℝ) (N : ℕ)
    (y : MultiHap L → ℝ) (h : MultiHap L) : ℝ :=
  (1 - ∑ k : Fin (L - 1), multiRecombRate ρ N k) * y h +
    ∑ k : Fin (L - 1), multiRecombRate ρ N k * (prefixMarg y k h * suffixMarg y k h)

private theorem multiRecombStep_mem_probSimplex {L : ℕ} {ρ : Fin (L - 1) → ℝ}
    (hρ : ∀ k, 0 ≤ ρ k) (N : ℕ) {y : MultiHap L → ℝ} (hy : y ∈ probSimplex (MultiHap L)) :
    multiRecombStep ρ N y ∈ probSimplex (MultiHap L) := by
  let S := max (N : ℝ) (∑ k' : Fin (L - 1), ρ k')
  have hS0 : 0 ≤ S := le_trans (Nat.cast_nonneg N) (le_max_left _ _)
  have hr0 : ∀ k, 0 ≤ multiRecombRate ρ N k := fun k => div_nonneg (hρ k) hS0
  have hrsum : ∑ k : Fin (L - 1), multiRecombRate ρ N k ≤ 1 := by
    dsimp only [multiRecombRate]
    rw [← Finset.sum_div]
    by_cases hSpos : 0 < S
    · exact (div_le_one hSpos).mpr (le_max_right _ _)
    · have hSzero : S = 0 := le_antisymm (not_lt.mp hSpos) hS0
      simp [S] at hSzero
      simp [hSzero]
  refine ⟨fun h => ?_, ?_⟩
  · dsimp only [multiRecombStep]
    refine add_nonneg (mul_nonneg (by linarith) (hy.1 h)) (Finset.sum_nonneg fun k _ => ?_)
    exact mul_nonneg (hr0 k)
      (mul_nonneg (prefixMarg_mem_Icc hy k h).1 (suffixMarg_mem_Icc hy k h).1)
  · dsimp only [multiRecombStep]
    rw [sum_add_distrib, ← mul_sum, hy.2, mul_one, Finset.sum_comm]
    have hs : ∑ k : Fin (L - 1), ∑ h : MultiHap L,
        multiRecombRate ρ N k * (prefixMarg y k h * suffixMarg y k h) =
        ∑ k : Fin (L - 1), multiRecombRate ρ N k := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← mul_sum, sum_prefixMarg_mul_suffixMarg, hy.2, one_pow, mul_one]
    rw [hs]
    ring

/-- Source: ewens2004, ch. 5. -/
noncomputable def multiMutRate {L : ℕ} (θ : Fin L → ℝ) (N : ℕ) (l : Fin L) : ℝ :=
  θ l / max (N : ℝ) (∑ l' : Fin L, θ l')

/-- Source: ewens2004, ch. 5. -/
noncomputable def multiMutStep {L : ℕ} (θ : Fin L → ℝ) (π : Fin L → Bool → ℝ) (N : ℕ)
    (y : MultiHap L → ℝ) (h : MultiHap L) : ℝ :=
  (1 - ∑ l : Fin L, multiMutRate θ N l) * y h +
    ∑ l : Fin L, multiMutRate θ N l * (π l (h l) * (y h + y (flipHap l h)))

private theorem multiMutStep_mem_probSimplex {L : ℕ} {θ : Fin L → ℝ} (hθ : ∀ l, 0 ≤ θ l)
    {π : Fin L → Bool → ℝ} (hπ0 : ∀ l a, 0 ≤ π l a) (hπ1 : ∀ l, ∑ a : Bool, π l a = 1)
    (N : ℕ) {y : MultiHap L → ℝ} (hy : y ∈ probSimplex (MultiHap L)) :
    multiMutStep θ π N y ∈ probSimplex (MultiHap L) := by
  let S := max (N : ℝ) (∑ l' : Fin L, θ l')
  have hS0 : 0 ≤ S := le_trans (Nat.cast_nonneg N) (le_max_left _ _)
  have hu0 : ∀ l, 0 ≤ multiMutRate θ N l := fun l => div_nonneg (hθ l) hS0
  have husum : ∑ l : Fin L, multiMutRate θ N l ≤ 1 := by
    dsimp only [multiMutRate]
    rw [← Finset.sum_div]
    by_cases hSpos : 0 < S
    · exact (div_le_one hSpos).mpr (le_max_right _ _)
    · have hSzero : S = 0 := le_antisymm (not_lt.mp hSpos) hS0
      simp [S] at hSzero
      simp [hSzero]
  refine ⟨fun h => ?_, ?_⟩
  · dsimp only [multiMutStep]
    refine add_nonneg (mul_nonneg (by linarith) (hy.1 h)) (Finset.sum_nonneg fun l _ => ?_)
    exact mul_nonneg (hu0 l) (mul_nonneg (hπ0 l (h l)) (add_nonneg (hy.1 h) (hy.1 _)))
  · dsimp only [multiMutStep]
    rw [sum_add_distrib, ← mul_sum, hy.2, mul_one, Finset.sum_comm]
    have hs : ∑ l : Fin L, ∑ h : MultiHap L,
        multiMutRate θ N l * (π l (h l) * (y h + y (flipHap l h))) =
        ∑ l : Fin L, multiMutRate θ N l := by
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← mul_sum, sum_mut_target hπ1, hy.2, mul_one]
    rw [hs]
    ring

/-- Source: felsenstein1971; ewens2004, ch. 5; nagylaki1992, ch. 6. -/
noncomputable def islandMultilocusStepProb {d L : ℕ} (M : ℝ) (θ : Fin L → ℝ)
    (ρ : Fin (L - 1) → ℝ) (π : Fin L → Bool → ℝ) (N : ℕ)
    (x : Fin d × MultiHap L → ℝ) (i : Fin d) : MultiHap L → ℝ :=
  multiMutStep θ π N (multiRecombStep ρ N (multiMigStep M N x i))

/-- Source: felsenstein1971; ewens2004, ch. 5; nagylaki1992, ch. 6. -/
theorem islandMultilocusStepProb_mem_probSimplex {d L : ℕ} (M : ℝ) {θ : Fin L → ℝ}
    (hθ : ∀ l, 0 ≤ θ l) {ρ : Fin (L - 1) → ℝ} (hρ : ∀ k, 0 ≤ ρ k)
    {π : Fin L → Bool → ℝ} (hπ0 : ∀ l a, 0 ≤ π l a) (hπ1 : ∀ l, ∑ a : Bool, π l a = 1)
    (N : ℕ) {x : Fin d × MultiHap L → ℝ}
    (hx : ∀ j, (fun h => x (j, h)) ∈ probSimplex (MultiHap L)) (i : Fin d) :
    islandMultilocusStepProb M θ ρ π N x i ∈ probSimplex (MultiHap L) :=
  multiMutStep_mem_probSimplex hθ hπ0 hπ1 N
    (multiRecombStep_mem_probSimplex hρ N (multiMigStep_mem_probSimplex M N hx i))

/-- Source: felsenstein1971; ewens2004, ch. 5; nagylaki1992, ch. 6. -/
noncomputable def islandMultilocusWFChain {d L : ℕ} (M : ℝ) (θ : Fin L → ℝ)
    (hθ : ∀ l, 0 ≤ θ l) (ρ : Fin (L - 1) → ℝ) (hρ : ∀ k, 0 ≤ ρ k)
    (π : Fin L → Bool → ℝ) (hπ0 : ∀ l a, 0 ≤ π l a) (hπ1 : ∀ l, ∑ a : Bool, π l a = 1)
    {ν : Fin d → ℕ} (hν : ∀ i, 0 < ν i) (N : ℕ) :
    MarkovChain.FinChain (IslandMultilocusState d L ν N) :=
  prodMultinomChain hν (islandMultilocusStepProb M θ ρ π)
    (fun N _ _ hx i => islandMultilocusStepProb_mem_probSimplex M hθ hρ hπ0 hπ1 N hx i) N

/-- Source: felsenstein1971; ewens2004, ch. 5; nagylaki1992, ch. 6. -/
noncomputable def islandMultilocusDrift {d L : ℕ} (M : ℝ) (θ : Fin L → ℝ)
    (ρ : Fin (L - 1) → ℝ) (π : Fin L → Bool → ℝ)
    (x : Fin d × MultiHap L → ℝ) (i : Fin d) (h : MultiHap L) : ℝ :=
  M * (demeMeanHap x h - x (i, h)) +
    (∑ k : Fin (L - 1), ρ k *
      (prefixMarg (fun h' => x (i, h')) k h * suffixMarg (fun h' => x (i, h')) k h - x (i, h))) +
    ∑ l : Fin L, θ l * (π l (h l) * (x (i, h) + x (i, flipHap l h)) - x (i, h))

/-- Source: felsenstein1971; ewens2004, ch. 5; nagylaki1992, ch. 6. -/
noncomputable def islandMultilocusGen {d L : ℕ} (M : ℝ) (θ : Fin L → ℝ)
    (ρ : Fin (L - 1) → ℝ) (π : Fin L → Bool → ℝ) (ν : Fin d → ℕ)
    (f : MvPolynomial (Fin d × MultiHap L) ℝ) (x : Fin d × MultiHap L → ℝ) : ℝ :=
  prodMultinomGen (islandMultilocusDrift M θ ρ π) ν f x

/-- Source: felsenstein1971; ewens2004, ch. 5; ethier_kurtz1986, ch. 4. -/
noncomputable def islandMultilocusGenFn {d L : ℕ} (M : ℝ) (θ : Fin L → ℝ)
    (ρ : Fin (L - 1) → ℝ) (π : Fin L → Bool → ℝ) (ν : Fin d → ℕ)
    (q : (Fin d × MultiHap L → ℝ) → ℝ) : (Fin d × MultiHap L → ℝ) → ℝ :=
  open scoped Classical in
  if h : q ∈ mvPolyFunctions (Fin d × MultiHap L) then
    islandMultilocusGen M θ ρ π ν (Classical.choose h)
  else 0

/-- Source: felsenstein1971; ewens2004, ch. 5; ethier_kurtz1986, ch. 4. -/
theorem islandMultilocusGenFn_eval {d L : ℕ} (M : ℝ) (θ : Fin L → ℝ)
    (ρ : Fin (L - 1) → ℝ) (π : Fin L → Bool → ℝ) (ν : Fin d → ℕ)
    (f : MvPolynomial (Fin d × MultiHap L) ℝ) :
    islandMultilocusGenFn M θ ρ π ν (fun x => eval x f) =
      islandMultilocusGen M θ ρ π ν f := by
  classical
  have hmem : (fun x => eval x f) ∈ mvPolyFunctions (Fin d × MultiHap L) := ⟨f, rfl⟩
  simp only [islandMultilocusGenFn, dite_eq_left hmem]
  rw [mvPoly_eval_injective (Classical.choose_spec hmem)]

/-- Source: felsenstein1971; ewens2004, ch. 5; nagylaki1992, ch. 6; ethier_kurtz1986, ch. 4. -/
theorem islandMultilocusWF_generatorError_le {d L : ℕ} {M : ℝ} (hM : 0 ≤ M)
    {θ : Fin L → ℝ} (hθ : ∀ l, 0 ≤ θ l) {ρ : Fin (L - 1) → ℝ} (hρ : ∀ k, 0 ≤ ρ k)
    {π : Fin L → Bool → ℝ} (hπ0 : ∀ l a, 0 ≤ π l a) (hπ1 : ∀ l, ∑ a : Bool, π l a = 1)
    {ν : Fin d → ℕ} (hν : ∀ i, 0 < ν i) (f : MvPolynomial (Fin d × MultiHap L) ℝ) :
    ∃ C ≥ 0, ∀ᶠ N in atTop, ∀ k : IslandMultilocusState d L ν N,
      |(N : ℝ) * ((islandMultilocusWFChain M θ hθ ρ hρ π hπ0 hπ1 hν N).expect
          (fun k' => eval (demeGrid k') f) k - eval (demeGrid k) f) -
        islandMultilocusGen M θ ρ π ν f (demeGrid k)| ≤ C / (N : ℝ) := by
  let ρTot : ℝ := ∑ k : Fin (L - 1), ρ k
  let θTot : ℝ := ∑ l : Fin L, θ l
  let Hcard : ℝ := (Fintype.card (MultiHap L) : ℝ)
  have hρTot : 0 ≤ ρTot := Finset.sum_nonneg fun k _ => hρ k
  have hθTot : 0 ≤ θTot := Finset.sum_nonneg fun l _ => hθ l
  have hHcard : 0 ≤ Hcard := Nat.cast_nonneg _
  have hπ_le1 : ∀ l a, π l a ≤ 1 := fun l a =>
    (Finset.single_le_sum (f := π l) (fun b _ => hπ0 l b) (mem_univ a)).trans_eq (hπ1 l)
  let N₀ : ℕ := max 1 (max ⌈M⌉₊ (max ⌈ρTot⌉₊ ⌈θTot⌉₊))
  let Dmax : ℝ := M + ρTot + 2 * θTot
  let Kdrift : ℝ := ρTot * (2 * Hcard + 1) * M + θTot * 3 * (M + ρTot)
  refine prodMultinom_generatorError_le hν
    (islandMultilocusStepProb M θ ρ π)
    (fun N _ _ hx i => islandMultilocusStepProb_mem_probSimplex M hθ hρ hπ0 hπ1 N hx i)
    (islandMultilocusDrift M θ ρ π) (N₀ := N₀) (Kdrift := Kdrift) (Dmax := Dmax)
    (by dsimp [Kdrift]; positivity) (by dsimp [Dmax]; positivity) ?_ ?_ f
  · intro x hx i h
    have hd : 0 < d := Nat.zero_lt_of_lt i.isLt
    have hbar := probSimplex_mem_unitCube (demeMeanHap_mem_probSimplex hd hx)
    have hxi := probSimplex_mem_unitCube (hx i)
    have hmig : |M * (demeMeanHap x h - x (i, h))| ≤ M := by
      rw [abs_mul, abs_of_nonneg hM]
      exact mul_le_of_le_one_right hM
        (abs_le.mpr ⟨by linarith [(hbar h).1, (hxi h).2], by linarith [(hbar h).2, (hxi h).1]⟩)
    have hrec : |∑ k : Fin (L - 1), ρ k *
        (prefixMarg (fun h' => x (i, h')) k h * suffixMarg (fun h' => x (i, h')) k h - x (i, h))| ≤
        ρTot := by
      calc _ ≤ ∑ k : Fin (L - 1), |ρ k *
            (prefixMarg (fun h' => x (i, h')) k h *
              suffixMarg (fun h' => x (i, h')) k h - x (i, h))| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ k : Fin (L - 1), ρ k := by
            refine Finset.sum_le_sum fun k _ => ?_
            rw [abs_mul, abs_of_nonneg (hρ k)]
            have hp := prefixMarg_mem_Icc (hx i) k h
            have hs := suffixMarg_mem_Icc (hx i) k h
            have hps0 : 0 ≤ prefixMarg (fun h' => x (i, h')) k h *
                suffixMarg (fun h' => x (i, h')) k h := mul_nonneg hp.1 hs.1
            have hps1 : prefixMarg (fun h' => x (i, h')) k h *
                suffixMarg (fun h' => x (i, h')) k h ≤ 1 :=
              mul_le_one_of_Icc hp.1 hp.2 hs.1 hs.2
            exact mul_le_of_le_one_right (hρ k)
              (abs_le.mpr ⟨by linarith [(hxi h).2], by linarith [(hxi h).1]⟩)
        _ = ρTot := rfl
    have hmut : |∑ l : Fin L, θ l *
        (π l (h l) * (x (i, h) + x (i, flipHap l h)) - x (i, h))| ≤ 2 * θTot := by
      calc _ ≤ ∑ l : Fin L, |θ l *
            (π l (h l) * (x (i, h) + x (i, flipHap l h)) - x (i, h))| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ l : Fin L, θ l * 2 := by
            refine Finset.sum_le_sum fun l _ => ?_
            rw [abs_mul, abs_of_nonneg (hθ l)]
            have hsum0 : 0 ≤ x (i, h) + x (i, flipHap l h) :=
              add_nonneg (hxi h).1 (hxi (flipHap l h)).1
            have hsum2 : x (i, h) + x (i, flipHap l h) ≤ 2 := by
              linarith [(hxi h).2, (hxi (flipHap l h)).2]
            have hp0 : 0 ≤ π l (h l) * (x (i, h) + x (i, flipHap l h)) :=
              mul_nonneg (hπ0 l _) hsum0
            have hp2 : π l (h l) * (x (i, h) + x (i, flipHap l h)) ≤ 2 :=
              (mul_le_of_le_one_left hsum0 (hπ_le1 l _)).trans hsum2
            exact mul_le_mul_of_nonneg_left
              (abs_le.mpr ⟨by linarith [(hxi h).2], by linarith [(hxi h).1]⟩) (hθ l)
        _ = 2 * θTot := by rw [← sum_mul]; dsimp [θTot]; ring
    dsimp only [islandMultilocusDrift, Dmax]
    have ht1 := abs_add_le
      (M * (demeMeanHap x h - x (i, h)) + ∑ k : Fin (L - 1), ρ k *
        (prefixMarg (fun h' => x (i, h')) k h * suffixMarg (fun h' => x (i, h')) k h - x (i, h)))
      (∑ l : Fin L, θ l * (π l (h l) * (x (i, h) + x (i, flipHap l h)) - x (i, h)))
    have ht2 := abs_add_le (M * (demeMeanHap x h - x (i, h)))
      (∑ k : Fin (L - 1), ρ k *
        (prefixMarg (fun h' => x (i, h')) k h * suffixMarg (fun h' => x (i, h')) k h - x (i, h)))
    linarith
  · intro N hN x hx i h
    have hN1 : 1 ≤ N := le_trans (le_max_left _ _) hN
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    have hN0 : (N : ℝ) ≠ 0 := hNpos.ne'
    have hNM : M ≤ (N : ℝ) := (Nat.le_ceil M).trans (by
      exact_mod_cast le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN)
    have hNρ : ρTot ≤ (N : ℝ) := (Nat.le_ceil ρTot).trans (by
      exact_mod_cast le_trans
        (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hN)
    have hNθ : θTot ≤ (N : ℝ) := (Nat.le_ceil θTot).trans (by
      exact_mod_cast le_trans
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hN)
    have hd : 0 < d := Nat.zero_lt_of_lt i.isLt
    have hbar := probSimplex_mem_unitCube (demeMeanHap_mem_probSimplex hd hx)
    have hxi := probSimplex_mem_unitCube (hx i)
    let y₁ := multiMigStep M N x i
    let y₂ := multiRecombStep ρ N y₁
    have hy₁ : y₁ ∈ probSimplex (MultiHap L) := multiMigStep_mem_probSimplex M N hx i
    have hy₂ : y₂ ∈ probSimplex (MultiHap L) := multiRecombStep_mem_probSimplex hρ N hy₁
    have hm_c : min 1 (max 0 (M / (N : ℝ))) = M / (N : ℝ) := by
      rw [max_eq_right (div_nonneg hM hNpos.le), min_eq_right ((div_le_one hNpos).mpr hNM)]
    have hr_eq : ∀ k, multiRecombRate ρ N k = ρ k / (N : ℝ) := fun k => by
      dsimp only [multiRecombRate]; rw [max_eq_left hNρ]
    have hu_eq : ∀ l, multiMutRate θ N l = θ l / (N : ℝ) := fun l => by
      dsimp only [multiMutRate]; rw [max_eq_left hNθ]
    have hy₁_sub : ∀ h', y₁ h' - x (i, h') = (M / (N : ℝ)) * (demeMeanHap x h' - x (i, h')) := by
      intro h'; dsimp only [y₁, multiMigStep]; rw [hm_c]; ring
    have hy₁_diff : ∀ h', |y₁ h' - x (i, h')| ≤ M / (N : ℝ) := by
      intro h'
      rw [hy₁_sub h', abs_mul, abs_of_nonneg (div_nonneg hM hNpos.le)]
      exact mul_le_of_le_one_right (div_nonneg hM hNpos.le)
        (abs_le.mpr ⟨by linarith [(hbar h').1, (hxi h').2], by linarith [(hbar h').2, (hxi h').1]⟩)
    have hy₂_sub : ∀ h', y₂ h' - y₁ h' = (1 / (N : ℝ)) * ∑ k : Fin (L - 1), ρ k *
        (prefixMarg y₁ k h' * suffixMarg y₁ k h' - y₁ h') := by
      intro h'
      dsimp only [y₂, multiRecombStep]
      simp_rw [hr_eq]
      have h2 : ∑ k : Fin (L - 1), ρ k / (N : ℝ) * (prefixMarg y₁ k h' * suffixMarg y₁ k h') =
          (1 / (N : ℝ)) * ∑ k : Fin (L - 1), ρ k * (prefixMarg y₁ k h' * suffixMarg y₁ k h') := by
        rw [mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
      have h3 : ∑ k : Fin (L - 1), ρ k / (N : ℝ) = (∑ k : Fin (L - 1), ρ k) / (N : ℝ) := by
        rw [← Finset.sum_div]
      rw [h2, h3]
      simp_rw [mul_sub, sum_sub_distrib, ← sum_mul]
      field_simp
      ring
    have hy₂_diff : ∀ h', |y₂ h' - x (i, h')| ≤ (M + ρTot) / (N : ℝ) := by
      intro h'
      have hy₂₁ : |y₂ h' - y₁ h'| ≤ ρTot / (N : ℝ) := by
        rw [hy₂_sub h', abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (N : ℝ))]
        have hs : |∑ k : Fin (L - 1), ρ k * (prefixMarg y₁ k h' * suffixMarg y₁ k h' - y₁ h')| ≤
            ρTot := by
          calc _ ≤ ∑ k : Fin (L - 1), |ρ k *
                (prefixMarg y₁ k h' * suffixMarg y₁ k h' - y₁ h')| := abs_sum_le_sum_abs _ _
            _ ≤ ∑ k : Fin (L - 1), ρ k := by
                refine Finset.sum_le_sum fun k _ => ?_
                rw [abs_mul, abs_of_nonneg (hρ k)]
                have hp := prefixMarg_mem_Icc hy₁ k h'
                have hs' := suffixMarg_mem_Icc hy₁ k h'
                have hy₁u := probSimplex_mem_unitCube hy₁ h'
                have hps0 : 0 ≤ prefixMarg y₁ k h' * suffixMarg y₁ k h' := mul_nonneg hp.1 hs'.1
                have hps1 : prefixMarg y₁ k h' * suffixMarg y₁ k h' ≤ 1 :=
                  mul_le_one_of_Icc hp.1 hp.2 hs'.1 hs'.2
                exact mul_le_of_le_one_right (hρ k)
                  (abs_le.mpr ⟨by linarith [hy₁u.2], by linarith [hy₁u.1]⟩)
            _ = ρTot := rfl
        calc (1 / (N : ℝ)) * _ ≤ (1 / (N : ℝ)) * ρTot :=
              mul_le_mul_of_nonneg_left hs (by positivity)
          _ = ρTot / (N : ℝ) := by ring
      have htri := abs_add_le (y₂ h' - y₁ h') (y₁ h' - x (i, h'))
      have hre : y₂ h' - y₁ h' + (y₁ h' - x (i, h')) = y₂ h' - x (i, h') := by ring
      rw [hre] at htri
      have hr : ρTot / (N : ℝ) + M / (N : ℝ) = (M + ρTot) / (N : ℝ) := by ring
      linarith [hy₁_diff h']
    have hy₃_sub : multiMutStep θ π N y₂ h - y₂ h =
        (1 / (N : ℝ)) * ∑ l : Fin L, θ l * (π l (h l) * (y₂ h + y₂ (flipHap l h)) - y₂ h) := by
      dsimp only [multiMutStep]
      simp_rw [hu_eq]
      have h2 : ∑ l : Fin L, θ l / (N : ℝ) * (π l (h l) * (y₂ h + y₂ (flipHap l h))) =
          (1 / (N : ℝ)) * ∑ l : Fin L, θ l * (π l (h l) * (y₂ h + y₂ (flipHap l h))) := by
        rw [mul_sum]; refine Finset.sum_congr rfl fun l _ => by ring
      have h3 : ∑ l : Fin L, θ l / (N : ℝ) = (∑ l : Fin L, θ l) / (N : ℝ) := by
        rw [← Finset.sum_div]
      rw [h2, h3]
      simp_rw [mul_sub, sum_sub_distrib, ← sum_mul]
      field_simp
      ring
    have hsplit : (N : ℝ) * (islandMultilocusStepProb M θ ρ π N x i h - x (i, h)) -
        islandMultilocusDrift M θ ρ π x i h =
        (∑ k : Fin (L - 1), ρ k *
          ((prefixMarg y₁ k h * suffixMarg y₁ k h - y₁ h) -
            (prefixMarg (fun h' => x (i, h')) k h *
              suffixMarg (fun h' => x (i, h')) k h - x (i, h)))) +
        (∑ l : Fin L, θ l *
          ((π l (h l) * (y₂ h + y₂ (flipHap l h)) - y₂ h) -
            (π l (h l) * (x (i, h) + x (i, flipHap l h)) - x (i, h)))) := by
      have hstep : islandMultilocusStepProb M θ ρ π N x i h - x (i, h) =
          (multiMutStep θ π N y₂ h - y₂ h) + (y₂ h - y₁ h) + (y₁ h - x (i, h)) := by
        dsimp only [islandMultilocusStepProb, y₂, y₁]; ring
      rw [hstep, hy₃_sub, hy₂_sub h, hy₁_sub h]
      dsimp only [islandMultilocusDrift]
      have hNmul : ∀ A B C : ℝ, (N : ℝ) * ((1 / (N : ℝ)) * A + (1 / (N : ℝ)) * B +
          (M / (N : ℝ)) * C) = A + B + M * C := fun A B C => by field_simp
      rw [hNmul]
      have hrec_eq : (∑ k : Fin (L - 1), ρ k * (prefixMarg y₁ k h * suffixMarg y₁ k h - y₁ h)) -
          (∑ k : Fin (L - 1), ρ k *
            (prefixMarg (fun h' => x (i, h')) k h *
              suffixMarg (fun h' => x (i, h')) k h - x (i, h))) =
          ∑ k : Fin (L - 1), ρ k *
            ((prefixMarg y₁ k h * suffixMarg y₁ k h - y₁ h) -
              (prefixMarg (fun h' => x (i, h')) k h *
                suffixMarg (fun h' => x (i, h')) k h - x (i, h))) := by
        rw [← sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => by ring
      have hmut_eq : (∑ l : Fin L, θ l * (π l (h l) * (y₂ h + y₂ (flipHap l h)) - y₂ h)) -
          (∑ l : Fin L, θ l * (π l (h l) * (x (i, h) + x (i, flipHap l h)) - x (i, h))) =
          ∑ l : Fin L, θ l *
            ((π l (h l) * (y₂ h + y₂ (flipHap l h)) - y₂ h) -
              (π l (h l) * (x (i, h) + x (i, flipHap l h)) - x (i, h))) := by
        rw [← sum_sub_distrib]
        refine Finset.sum_congr rfl fun l _ => by ring
      linarith
    have hrec_err : |∑ k : Fin (L - 1), ρ k *
        ((prefixMarg y₁ k h * suffixMarg y₁ k h - y₁ h) -
          (prefixMarg (fun h' => x (i, h')) k h *
            suffixMarg (fun h' => x (i, h')) k h - x (i, h)))| ≤
        ρTot * (2 * Hcard + 1) * M / (N : ℝ) := by
      calc _ ≤ ∑ k : Fin (L - 1), |ρ k *
            ((prefixMarg y₁ k h * suffixMarg y₁ k h - y₁ h) -
              (prefixMarg (fun h' => x (i, h')) k h *
                suffixMarg (fun h' => x (i, h')) k h - x (i, h)))| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ k : Fin (L - 1), ρ k * ((2 * Hcard + 1) * (M / (N : ℝ))) := by
            refine Finset.sum_le_sum fun k _ => ?_
            rw [abs_mul, abs_of_nonneg (hρ k)]
            refine mul_le_mul_of_nonneg_left ?_ (hρ k)
            have hpre_diff : |prefixMarg y₁ k h - prefixMarg (fun h' => x (i, h')) k h| ≤
                Hcard * (M / (N : ℝ)) := by
              dsimp only [prefixMarg]
              rw [← sum_sub_distrib]
              calc _ ≤ ∑ h' : MultiHap L,
                    |(if ∀ l : Fin L, l.1 ≤ k.1 → h' l = h l then y₁ h' else 0) -
                      (if ∀ l : Fin L, l.1 ≤ k.1 → h' l = h l then x (i, h') else 0)| :=
                    abs_sum_le_sum_abs _ _
                _ ≤ ∑ _h' : MultiHap L, (M / (N : ℝ)) := by
                    refine Finset.sum_le_sum fun h' _ => ?_
                    split_ifs
                    · exact hy₁_diff h'
                    · simp only [sub_self, abs_zero]; positivity
                _ = Hcard * (M / (N : ℝ)) := by simp [Hcard]
            have hsuf_diff : |suffixMarg y₁ k h - suffixMarg (fun h' => x (i, h')) k h| ≤
                Hcard * (M / (N : ℝ)) := by
              dsimp only [suffixMarg]
              rw [← sum_sub_distrib]
              calc _ ≤ ∑ h' : MultiHap L,
                    |(if ∀ l : Fin L, k.1 < l.1 → h' l = h l then y₁ h' else 0) -
                      (if ∀ l : Fin L, k.1 < l.1 → h' l = h l then x (i, h') else 0)| :=
                    abs_sum_le_sum_abs _ _
                _ ≤ ∑ _h' : MultiHap L, (M / (N : ℝ)) := by
                    refine Finset.sum_le_sum fun h' _ => ?_
                    split_ifs
                    · exact hy₁_diff h'
                    · simp only [sub_self, abs_zero]; positivity
                _ = Hcard * (M / (N : ℝ)) := by simp [Hcard]
            have hps_diff : |prefixMarg y₁ k h * suffixMarg y₁ k h -
                prefixMarg (fun h' => x (i, h')) k h * suffixMarg (fun h' => x (i, h')) k h| ≤
                2 * Hcard * (M / (N : ℝ)) := by
              have hfac : prefixMarg y₁ k h * suffixMarg y₁ k h -
                  prefixMarg (fun h' => x (i, h')) k h * suffixMarg (fun h' => x (i, h')) k h =
                  (prefixMarg y₁ k h - prefixMarg (fun h' => x (i, h')) k h) *
                    suffixMarg y₁ k h +
                  prefixMarg (fun h' => x (i, h')) k h *
                    (suffixMarg y₁ k h - suffixMarg (fun h' => x (i, h')) k h) := by ring
              rw [hfac]
              have hs1 := suffixMarg_mem_Icc hy₁ k h
              have hp1 := prefixMarg_mem_Icc (hx i) k h
              have ha : |(prefixMarg y₁ k h - prefixMarg (fun h' => x (i, h')) k h) *
                  suffixMarg y₁ k h| ≤ Hcard * (M / (N : ℝ)) := by
                rw [abs_mul, abs_of_nonneg hs1.1]
                exact (mul_le_of_le_one_right (abs_nonneg _) hs1.2).trans hpre_diff
              have hb : |prefixMarg (fun h' => x (i, h')) k h *
                  (suffixMarg y₁ k h - suffixMarg (fun h' => x (i, h')) k h)| ≤
                  Hcard * (M / (N : ℝ)) := by
                rw [abs_mul, abs_of_nonneg hp1.1]
                exact (mul_le_of_le_one_left (abs_nonneg _) hp1.2).trans hsuf_diff
              linarith [abs_add_le
                ((prefixMarg y₁ k h - prefixMarg (fun h' => x (i, h')) k h) * suffixMarg y₁ k h)
                (prefixMarg (fun h' => x (i, h')) k h *
                  (suffixMarg y₁ k h - suffixMarg (fun h' => x (i, h')) k h))]
            have hre : (prefixMarg y₁ k h * suffixMarg y₁ k h - y₁ h) -
                (prefixMarg (fun h' => x (i, h')) k h *
                  suffixMarg (fun h' => x (i, h')) k h - x (i, h)) =
                (prefixMarg y₁ k h * suffixMarg y₁ k h -
                  prefixMarg (fun h' => x (i, h')) k h * suffixMarg (fun h' => x (i, h')) k h) -
                (y₁ h - x (i, h)) := by ring
            rw [hre]
            linarith [abs_sub
              (prefixMarg y₁ k h * suffixMarg y₁ k h -
                prefixMarg (fun h' => x (i, h')) k h * suffixMarg (fun h' => x (i, h')) k h)
              (y₁ h - x (i, h)), hy₁_diff h]
        _ = ρTot * (2 * Hcard + 1) * M / (N : ℝ) := by
            rw [← sum_mul]; dsimp [ρTot]; ring
    have hmut_err : |∑ l : Fin L, θ l *
        ((π l (h l) * (y₂ h + y₂ (flipHap l h)) - y₂ h) -
          (π l (h l) * (x (i, h) + x (i, flipHap l h)) - x (i, h)))| ≤
        θTot * 3 * (M + ρTot) / (N : ℝ) := by
      calc _ ≤ ∑ l : Fin L, |θ l *
            ((π l (h l) * (y₂ h + y₂ (flipHap l h)) - y₂ h) -
              (π l (h l) * (x (i, h) + x (i, flipHap l h)) - x (i, h)))| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ l : Fin L, θ l * (3 * ((M + ρTot) / (N : ℝ))) := by
            refine Finset.sum_le_sum fun l _ => ?_
            rw [abs_mul, abs_of_nonneg (hθ l)]
            refine mul_le_mul_of_nonneg_left ?_ (hθ l)
            have hre : (π l (h l) * (y₂ h + y₂ (flipHap l h)) - y₂ h) -
                (π l (h l) * (x (i, h) + x (i, flipHap l h)) - x (i, h)) =
                π l (h l) * ((y₂ h - x (i, h)) + (y₂ (flipHap l h) - x (i, flipHap l h))) -
                  (y₂ h - x (i, h)) := by ring
            rw [hre]
            have h1 : |π l (h l) *
                ((y₂ h - x (i, h)) + (y₂ (flipHap l h) - x (i, flipHap l h)))| ≤
                2 * ((M + ρTot) / (N : ℝ)) := by
              rw [abs_mul, abs_of_nonneg (hπ0 l _)]
              refine (mul_le_of_le_one_left (abs_nonneg _) (hπ_le1 l _)).trans ?_
              linarith [abs_add_le (y₂ h - x (i, h)) (y₂ (flipHap l h) - x (i, flipHap l h)),
                hy₂_diff h, hy₂_diff (flipHap l h)]
            linarith [abs_sub
              (π l (h l) * ((y₂ h - x (i, h)) + (y₂ (flipHap l h) - x (i, flipHap l h))))
              (y₂ h - x (i, h)), hy₂_diff h]
        _ = θTot * 3 * (M + ρTot) / (N : ℝ) := by
            rw [← sum_mul]; dsimp [θTot]; ring
    rw [hsplit]
    have hKeq : Kdrift / (N : ℝ) =
        ρTot * (2 * Hcard + 1) * M / (N : ℝ) + θTot * 3 * (M + ρTot) / (N : ℝ) := by
      dsimp [Kdrift]; ring
    linarith [abs_add_le
      (∑ k : Fin (L - 1), ρ k *
        ((prefixMarg y₁ k h * suffixMarg y₁ k h - y₁ h) -
          (prefixMarg (fun h' => x (i, h')) k h *
            suffixMarg (fun h' => x (i, h')) k h - x (i, h))))
      (∑ l : Fin L, θ l *
        ((π l (h l) * (y₂ h + y₂ (flipHap l h)) - y₂ h) -
          (π l (h l) * (x (i, h) + x (i, flipHap l h)) - x (i, h))))]

/-- Source: felsenstein1971; ewens2004, ch. 5; nagylaki1992, ch. 6; ethier_kurtz1986, ch. 4. -/
theorem islandMultilocusWF_generatorLimit {d L : ℕ} {M : ℝ} (hM : 0 ≤ M)
    {θ : Fin L → ℝ} (hθ : ∀ l, 0 ≤ θ l) {ρ : Fin (L - 1) → ℝ} (hρ : ∀ k, 0 ≤ ρ k)
    {π : Fin L → Bool → ℝ} (hπ0 : ∀ l a, 0 ≤ π l a) (hπ1 : ∀ l, ∑ a : Bool, π l a = 1)
    {ν : Fin d → ℕ} (hν : ∀ i, 0 < ν i) :
    GeneratorLimit (islandMultilocusWFChain M θ hθ ρ hρ π hπ0 hπ1 hν)
      (fun N => (N : ℝ)) (fun _ => demeGrid)
      (islandMultilocusGenFn M θ ρ π ν) (mvPolyFunctions (Fin d × MultiHap L)) := by
  refine GeneratorLimit.of_bound fun q hq => ?_
  rcases hq with ⟨f, rfl⟩
  obtain ⟨C, _, hbound⟩ :=
    islandMultilocusWF_generatorError_le hM hθ hρ hπ0 hπ1 hν f
  refine ⟨fun N => C / (N : ℝ), tendsto_const_div_atTop_nhds_zero_nat C, ?_⟩
  filter_upwards [hbound] with N hN k
  simpa only [generatorError, Function.comp_def, islandMultilocusGenFn_eval] using hN k

/-- Source: felsenstein1971; ewens2004, ch. 5; nagylaki1992, ch. 6; ethier_kurtz1986, ch. 4. -/
theorem islandMultilocusWF_martingale_problem_error_le {d L : ℕ} {M : ℝ} (hM : 0 ≤ M)
    {θ : Fin L → ℝ} (hθ : ∀ l, 0 ≤ θ l) {ρ : Fin (L - 1) → ℝ} (hρ : ∀ k, 0 ≤ ρ k)
    {π : Fin L → Bool → ℝ} (hπ0 : ∀ l a, 0 ≤ π l a) (hπ1 : ∀ l, ∑ a : Bool, π l a = 1)
    {ν : Fin d → ℕ} (hν : ∀ i, 0 < ν i) (f : MvPolynomial (Fin d × MultiHap L) ℝ) :
    ∃ C ≥ 0, ∀ᶠ N in atTop, ∀ (m : ℕ) (k : IslandMultilocusState d L ν N),
      |(islandMultilocusWFChain M θ hθ ρ hρ π hπ0 hπ1 hν N).expectN m
          (fun k' => eval (demeGrid k') f) k -
        eval (demeGrid k) f -
        (1 / (N : ℝ)) * ∑ r ∈ Finset.range m,
          (islandMultilocusWFChain M θ hθ ρ hρ π hπ0 hπ1 hν N).expectN r
            (fun k' => islandMultilocusGen M θ ρ π ν f (demeGrid k')) k| ≤
        (m : ℝ) / (N : ℝ) ^ 2 * C := by
  obtain ⟨C, hC, hbound⟩ := islandMultilocusWF_generatorError_le hM hθ hρ hπ0 hπ1 hν f
  refine ⟨C, hC, ?_⟩
  filter_upwards [hbound, eventually_ge_atTop 1] with N hN hN1 m k
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hmp := finChain_martingale_problem_error_le
    (islandMultilocusWFChain M θ hθ ρ hρ π hπ0 hπ1 hν N) hNpos
    demeGrid (fun x => eval x f) (islandMultilocusGen M θ ρ π ν f) hN m k
  have hrhs : (m : ℝ) / (N : ℝ) * (C / (N : ℝ)) = (m : ℝ) / (N : ℝ) ^ 2 * C := by field_simp
  rwa [hrhs] at hmp

/-- Source: felsenstein1971; ewens2004, ch. 5; nagylaki1992, ch. 6; ethier_kurtz1986, ch. 4. -/
theorem islandMultilocusWF_martingale_problem_tendsto {d L : ℕ} {M : ℝ} (hM : 0 ≤ M)
    {θ : Fin L → ℝ} (hθ : ∀ l, 0 ≤ θ l) {ρ : Fin (L - 1) → ℝ} (hρ : ∀ k, 0 ≤ ρ k)
    {π : Fin L → Bool → ℝ} (hπ0 : ∀ l a, 0 ≤ π l a) (hπ1 : ∀ l, ∑ a : Bool, π l a = 1)
    {ν : Fin d → ℕ} (hν : ∀ i, 0 < ν i) (f : MvPolynomial (Fin d × MultiHap L) ℝ)
    {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun N : ℕ => ⨆ k : IslandMultilocusState d L ν N,
      |(islandMultilocusWFChain M θ hθ ρ hρ π hπ0 hπ1 hν N).expectN ⌊t * (N : ℝ)⌋₊
          (fun k' => eval (demeGrid k') f) k -
        eval (demeGrid k) f -
        (1 / (N : ℝ)) * ∑ r ∈ Finset.range ⌊t * (N : ℝ)⌋₊,
          (islandMultilocusWFChain M θ hθ ρ hρ π hπ0 hπ1 hν N).expectN r
            (fun k' => islandMultilocusGen M θ ρ π ν f (demeGrid k')) k|)
      atTop (𝓝 0) := by
  obtain ⟨C, hC, hbound⟩ :=
    islandMultilocusWF_martingale_problem_error_le hM hθ hρ hπ0 hπ1 hν f
  refine squeeze_zero' (Eventually.of_forall fun N => Real.iSup_nonneg fun _ => abs_nonneg _)
    ?_ (tendsto_const_div_atTop_nhds_zero_nat (t * C))
  filter_upwards [hbound, eventually_ge_atTop 1] with N hN hN1
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  refine Real.iSup_le (fun k => (hN ⌊t * (N : ℝ)⌋₊ k).trans ?_) (by positivity)
  have hfl : (⌊t * (N : ℝ)⌋₊ : ℝ) ≤ t * (N : ℝ) := Nat.floor_le (by positivity)
  calc (⌊t * (N : ℝ)⌋₊ : ℝ) / (N : ℝ) ^ 2 * C
      ≤ (t * (N : ℝ)) / (N : ℝ) ^ 2 * C := by gcongr
    _ = t * C / (N : ℝ) := by field_simp

/-- Source: nagylaki1992, ch. 6; ewens2004, ch. 5. -/
theorem islandMultilocusDrift_coupling_update {d L : ℕ} (M : ℝ) (θ : Fin L → ℝ)
    (ρ : Fin (L - 1) → ℝ) (π : Fin L → Bool → ℝ)
    (x : Fin d × MultiHap L → ℝ) {i j : Fin d} (hij : j ≠ i) (h : MultiHap L) (δ : ℝ) :
    islandMultilocusDrift M θ ρ π (Function.update x (j, h) (x (j, h) + δ)) i h -
      islandMultilocusDrift M θ ρ π x i h = (M / (d : ℝ)) * δ := by
  have hd : 0 < d := Nat.zero_lt_of_lt i.isLt
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hxi : (fun h' => Function.update x (j, h) (x (j, h) + δ) (i, h')) =
      (fun h' => x (i, h')) := by
    funext h'
    exact Function.update_of_ne (fun heq => hij (congrArg Prod.fst heq).symm) _ _
  have hsum : ∑ l : Fin d, Function.update x (j, h) (x (j, h) + δ) (l, h) -
      ∑ l : Fin d, x (l, h) = δ := by
    rw [← sum_sub_distrib, Finset.sum_eq_single j]
    · simp
    · intro l _ hlj
      have hne : (l, h) ≠ (j, h) := fun heq => hlj (congrArg Prod.fst heq)
      simp [Function.update_of_ne hne]
    · simp
  dsimp only [islandMultilocusDrift, demeMeanHap]
  rw [hxi, congrFun hxi h]
  have hflip : ∀ l : Fin L,
      Function.update x (j, h) (x (j, h) + δ) (i, flipHap l h) = x (i, flipHap l h) := fun l =>
    congrFun hxi (flipHap l h)
  simp_rw [hflip]
  have hmean : (∑ l : Fin d, Function.update x (j, h) (x (j, h) + δ) (l, h)) / (d : ℝ) -
      (∑ l : Fin d, x (l, h)) / (d : ℝ) = δ / (d : ℝ) := by
    rw [← sub_div, hsum]
  have hre : ∀ A B : ℝ,
      M * ((∑ l : Fin d, Function.update x (j, h) (x (j, h) + δ) (l, h)) / (d : ℝ) - x (i, h)) +
        A + B - (M * ((∑ l : Fin d, x (l, h)) / (d : ℝ) - x (i, h)) + A + B) =
      M * ((∑ l : Fin d, Function.update x (j, h) (x (j, h) + δ) (l, h)) / (d : ℝ) -
        (∑ l : Fin d, x (l, h)) / (d : ℝ)) := fun A B => by ring
  rw [hre, hmean]
  ring

/-- Source: nagylaki1992, ch. 6; ewens2004, ch. 5. -/
theorem islandMultilocusDrift_nondegenerate_of_pos {d L : ℕ} {M : ℝ} (hM : 0 < M)
    (θ : Fin L → ℝ) (ρ : Fin (L - 1) → ℝ) (π : Fin L → Bool → ℝ)
    (x : Fin d × MultiHap L → ℝ) {i j : Fin d} (hij : j ≠ i) (h : MultiHap L)
    {δ : ℝ} (hδ : δ ≠ 0) :
    islandMultilocusDrift M θ ρ π (Function.update x (j, h) (x (j, h) + δ)) i h ≠
      islandMultilocusDrift M θ ρ π x i h := by
  have hd : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.isLt)
  intro heq
  have hdiff := islandMultilocusDrift_coupling_update M θ ρ π x hij h δ
  rw [heq, sub_self] at hdiff
  exact mul_ne_zero (div_ne_zero hM.ne' hd.ne') hδ hdiff.symm

end IslandMultilocus

section BinomHelpers

private theorem binomRow_freq_sum_zero {n : ℕ} (hn : 1 ≤ n) (p : ℝ) :
    ∑ j : Fin (n + 1), MarkovChain.binomRow n p j * (((j : ℕ) : ℝ) / (n : ℝ) - p) = 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun j => MarkovChain.binomRow n p j * ((j : ℝ) / n - p))]
  have h := MarkovChain.sum_binomRow_freq_sub_pow hn p 1
  simpa only [pow_one, MarkovChain.sum_binomRow_central, zero_div] using h

private theorem binomRow_freq_sum_sq {n : ℕ} (hn : 1 ≤ n) (p : ℝ) :
    ∑ j : Fin (n + 1), MarkovChain.binomRow n p j * (((j : ℕ) : ℝ) / (n : ℝ) - p) ^ 2 =
      p * (1 - p) / (n : ℝ) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Fin.sum_univ_eq_sum_range (fun j => MarkovChain.binomRow n p j * ((j : ℝ) / n - p) ^ 2)]
  rw [MarkovChain.sum_binomRow_freq_sub_pow hn, MarkovChain.sum_binomRow_central_sq]
  field_simp

private theorem binomRow_freq_sum_cube {n : ℕ} (hn : 1 ≤ n) (p : ℝ) :
    ∑ j : Fin (n + 1), MarkovChain.binomRow n p j * (((j : ℕ) : ℝ) / (n : ℝ) - p) ^ 3 =
      p * (1 - p) * (1 - 2 * p) / (n : ℝ) ^ 2 := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Fin.sum_univ_eq_sum_range (fun j => MarkovChain.binomRow n p j * ((j : ℝ) / n - p) ^ 3)]
  rw [MarkovChain.sum_binomRow_freq_sub_pow hn, MarkovChain.sum_binomRow_central_cube]
  field_simp

private theorem binomRow_freq_sum_pow_four_le {n : ℕ} (hn : 1 ≤ n) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∑ j : Fin (n + 1), MarkovChain.binomRow n p j * (((j : ℕ) : ℝ) / (n : ℝ) - p) ^ 4 ≤
      3 / (16 * (n : ℝ) ^ 2) := by
  rw [Fin.sum_univ_eq_sum_range (fun j => MarkovChain.binomRow n p j * ((j : ℝ) / n - p) ^ 4)]
  exact MarkovChain.sum_binomRow_freq_sub_pow_four_le hn hp0 hp1

end BinomHelpers

section IslandOverlap

/-- Source: ewens2004, ch. 4; nagylaki1992, ch. 6. -/
noncomputable def stochRoundRow (n : ℕ) (u : ℝ) (j : Fin (n + 1)) : ℝ :=
  if n = 0 then 1
  else
    let m : ℕ := min (n - 1) ⌊u⌋₊
    if (j : ℕ) = m then 1 - (u - (m : ℝ))
    else if (j : ℕ) = m + 1 then u - (m : ℝ)
    else 0

private theorem stochRound_frac_mem_Icc {n : ℕ} (hn : 1 ≤ n) {u : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u ≤ (n : ℝ)) :
    let m : ℕ := min (n - 1) ⌊u⌋₊
    0 ≤ u - (m : ℝ) ∧ u - (m : ℝ) ≤ 1 := by
  intro m
  constructor
  · have hm_le : (m : ℝ) ≤ (⌊u⌋₊ : ℝ) := by exact_mod_cast min_le_right (n - 1) ⌊u⌋₊
    linarith [Nat.floor_le hu0]
  · by_cases hfl : ⌊u⌋₊ ≤ n - 1
    · have hm : m = ⌊u⌋₊ := min_eq_right hfl
      rw [hm]
      linarith [Nat.lt_floor_add_one u]
    · have hm : m = n - 1 := min_eq_left (by omega)
      have hm1 : ((m : ℝ) + 1) = (n : ℝ) := by
        rw [hm]
        have : (n - 1 : ℕ) + 1 = n := by omega
        exact_mod_cast this
      linarith

private theorem stochRoundRow_sum_mul {n : ℕ} (hn : 1 ≤ n) (u : ℝ) (g : Fin (n + 1) → ℝ) :
    let m : ℕ := min (n - 1) ⌊u⌋₊
    let j₀ : Fin (n + 1) := ⟨m, by omega⟩
    let j₁ : Fin (n + 1) := ⟨m + 1, by omega⟩
    ∑ j : Fin (n + 1), stochRoundRow n u j * g j =
      (1 - (u - (m : ℝ))) * g j₀ + (u - (m : ℝ)) * g j₁ := by
  intro m j₀ j₁
  have hn0 : n ≠ 0 := by omega
  have hne : m + 1 ≠ m := by omega
  have hj1_ne : j₁ ≠ j₀ := fun h => hne (congrArg Fin.val h)
  rw [← Finset.add_sum_erase univ (fun j => stochRoundRow n u j * g j) (mem_univ j₀)]
  have hj1_mem : j₁ ∈ univ.erase j₀ := mem_erase.mpr ⟨hj1_ne, mem_univ j₁⟩
  rw [← Finset.add_sum_erase (univ.erase j₀) (fun j => stochRoundRow n u j * g j) hj1_mem]
  have hrest : ∑ j ∈ (univ.erase j₀).erase j₁, stochRoundRow n u j * g j = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    have hj1 : j ≠ j₁ := (mem_erase.mp hj).1
    have hj0 : j ≠ j₀ := (mem_erase.mp (mem_erase.mp hj).2).1
    have hne0 : (j : ℕ) ≠ m := fun h => hj0 (Fin.ext h)
    have hne1 : (j : ℕ) ≠ m + 1 := fun h => hj1 (Fin.ext h)
    simp [stochRoundRow, hn0, m, hne0, hne1]
  rw [hrest, add_zero]
  simp [stochRoundRow, hn0, j₀, j₁, m]

/-- Source: ewens2004, ch. 4. -/
theorem stochRoundRow_nonneg {n : ℕ} {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ (n : ℝ))
    (j : Fin (n + 1)) : 0 ≤ stochRoundRow n u j := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [stochRoundRow]
  · have hfr := stochRound_frac_mem_Icc hn hu0 hu1
    have hn0 : n ≠ 0 := by omega
    dsimp only [stochRoundRow]
    rw [ite_eq_right hn0]
    split_ifs <;> linarith [hfr.1, hfr.2]

/-- Source: ewens2004, ch. 4. -/
theorem stochRoundRow_sum {n : ℕ} (u : ℝ) :
    ∑ j : Fin (n + 1), stochRoundRow n u j = 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [stochRoundRow]
  · have h := stochRoundRow_sum_mul hn u (fun _ => 1)
    simp only [mul_one] at h
    rw [h]
    ring

private theorem stochRoundRow_centered_one {n : ℕ} {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ (n : ℝ)) :
    ∑ j : Fin (n + 1), stochRoundRow n u j * (((j : ℕ) : ℝ) - u) = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hu : u = 0 := le_antisymm (by simpa using hu1) hu0
    simp [stochRoundRow, hu]
  · rw [stochRoundRow_sum_mul hn u (fun j => ((j : ℕ) : ℝ) - u)]
    push_cast
    ring

private theorem stochRoundRow_centered_two_bounds {n : ℕ} {u : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u ≤ (n : ℝ)) :
    0 ≤ ∑ j : Fin (n + 1), stochRoundRow n u j * (((j : ℕ) : ℝ) - u) ^ 2 ∧
    ∑ j : Fin (n + 1), stochRoundRow n u j * (((j : ℕ) : ℝ) - u) ^ 2 ≤ 1 / 4 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hu : u = 0 := le_antisymm (by simpa using hu1) hu0
    simp [stochRoundRow, hu]
  · rw [stochRoundRow_sum_mul hn u (fun j => (((j : ℕ) : ℝ) - u) ^ 2)]
    have hfr := stochRound_frac_mem_Icc hn hu0 hu1
    set m : ℕ := min (n - 1) ⌊u⌋₊
    set α : ℝ := u - (m : ℝ)
    have hid : (1 - α) * ((m : ℝ) - u) ^ 2 + α * ((((m + 1 : ℕ) : ℝ) - u) ^ 2) =
        α * (1 - α) := by
      push_cast; dsimp only [α]; ring
    rw [hid]
    exact ⟨mul_nonneg hfr.1 (by linarith [hfr.2]), by nlinarith [sq_nonneg (α - 1 / 2)]⟩

private theorem stochRoundRow_centered_cube_abs_le {n : ℕ} {u : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u ≤ (n : ℝ)) :
    |∑ j : Fin (n + 1), stochRoundRow n u j * (((j : ℕ) : ℝ) - u) ^ 3| ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hu : u = 0 := le_antisymm (by simpa using hu1) hu0
    simp [stochRoundRow, hu]
  · rw [stochRoundRow_sum_mul hn u (fun j => (((j : ℕ) : ℝ) - u) ^ 3)]
    have hfr := stochRound_frac_mem_Icc hn hu0 hu1
    set m : ℕ := min (n - 1) ⌊u⌋₊
    set α : ℝ := u - (m : ℝ)
    have h1 : (m : ℝ) - u = -α := by dsimp [α]; ring
    have h2 : ((m + 1 : ℕ) : ℝ) - u = 1 - α := by push_cast; dsimp [α]; ring
    dsimp only
    rw [h1, h2]
    have ha0 : 0 ≤ α := hfr.1
    have ha1 : α ≤ 1 := hfr.2
    have hpow1 : |(-α) ^ 3| ≤ 1 := by
      rw [abs_pow, abs_neg, abs_of_nonneg ha0]
      exact pow_le_one₀ ha0 ha1
    have hpow2 : |(1 - α) ^ 3| ≤ 1 := by
      rw [abs_pow, abs_of_nonneg (by linarith)]
      exact pow_le_one₀ (by linarith) (by linarith)
    calc |(1 - α) * (-α) ^ 3 + α * (1 - α) ^ 3|
        ≤ |(1 - α) * (-α) ^ 3| + |α * (1 - α) ^ 3| := abs_add_le _ _
      _ ≤ (1 - α) * 1 + α * 1 := by
          rw [abs_mul, abs_of_nonneg (by linarith), abs_mul, abs_of_nonneg ha0]
          exact add_le_add (mul_le_mul_of_nonneg_left hpow1 (by linarith))
            (mul_le_mul_of_nonneg_left hpow2 ha0)
      _ = 1 := by ring

private theorem stochRoundRow_centered_four_le {n : ℕ} {u : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u ≤ (n : ℝ)) :
    ∑ j : Fin (n + 1), stochRoundRow n u j * (((j : ℕ) : ℝ) - u) ^ 4 ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hu : u = 0 := le_antisymm (by simpa using hu1) hu0
    simp [stochRoundRow, hu]
  · rw [stochRoundRow_sum_mul hn u (fun j => (((j : ℕ) : ℝ) - u) ^ 4)]
    have hfr := stochRound_frac_mem_Icc hn hu0 hu1
    set m : ℕ := min (n - 1) ⌊u⌋₊
    set α : ℝ := u - (m : ℝ)
    have h1 : (m : ℝ) - u = -α := by dsimp [α]; ring
    have h2 : ((m + 1 : ℕ) : ℝ) - u = 1 - α := by push_cast; dsimp [α]; ring
    dsimp only
    rw [h1, h2]
    have ha0 : 0 ≤ α := hfr.1
    have ha1 : α ≤ 1 := hfr.2
    have hpow1 : (-α) ^ 4 ≤ 1 := by
      have : (-α) ^ 4 = α ^ 4 := by ring
      rw [this]; exact pow_le_one₀ ha0 ha1
    have hpow2 : (1 - α) ^ 4 ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    calc (1 - α) * (-α) ^ 4 + α * (1 - α) ^ 4
        ≤ (1 - α) * 1 + α * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left hpow1 (by linarith))
            (mul_le_mul_of_nonneg_left hpow2 ha0)
      _ = 1 := by ring

/- Deterministic-survival smoothed convex-update overlap kernel with `(1 - p) ^ 2` diffusion
variance (ewens2004, ch. 4); see `overlapTrueDemeRow` and `islandOverlapTrueWFChain` below for
the hypergeometric-survival plus binomial-birth model with `1 - p ^ 2` diffusion variance. -/
/-- Source: ewens2004, ch. 4; nagylaki1992, ch. 6. -/
noncomputable def overlapDemeRow (n : ℕ) (p q : ℝ) (k j : Fin (n + 1)) : ℝ :=
  ∑ y : Fin (n + 1), MarkovChain.binomRow n q y *
    stochRoundRow n (p * ((k : ℕ) : ℝ) + (1 - p) * ((y : ℕ) : ℝ)) j

private theorem overlap_u_mem_Icc {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (k y : Fin (n + 1)) :
    0 ≤ p * ((k : ℕ) : ℝ) + (1 - p) * ((y : ℕ) : ℝ) ∧
    p * ((k : ℕ) : ℝ) + (1 - p) * ((y : ℕ) : ℝ) ≤ (n : ℝ) := by
  have hk : ((k : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.le_of_lt_succ k.isLt
  have hy : ((y : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.le_of_lt_succ y.isLt
  constructor
  · exact add_nonneg (mul_nonneg hp0 (Nat.cast_nonneg _))
      (mul_nonneg (by linarith) (Nat.cast_nonneg _))
  · nlinarith

/-- Source: ewens2004, ch. 4; nagylaki1992, ch. 6. -/
theorem overlapDemeRow_nonneg {n : ℕ} {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (k j : Fin (n + 1)) :
    0 ≤ overlapDemeRow n p q k j := by
  refine Finset.sum_nonneg fun y _ => mul_nonneg (MarkovChain.binomRow_nonneg hq0 hq1 y) ?_
  have hu := overlap_u_mem_Icc hp0 hp1 k y
  exact stochRoundRow_nonneg hu.1 hu.2 j

/-- Source: ewens2004, ch. 4; nagylaki1992, ch. 6. -/
theorem overlapDemeRow_sum (n : ℕ) (p q : ℝ) (k : Fin (n + 1)) :
    ∑ j : Fin (n + 1), overlapDemeRow n p q k j = 1 := by
  dsimp only [overlapDemeRow]
  rw [Finset.sum_comm]
  have hin : ∀ y : Fin (n + 1),
      ∑ j : Fin (n + 1), MarkovChain.binomRow n q y *
        stochRoundRow n (p * ((k : ℕ) : ℝ) + (1 - p) * ((y : ℕ) : ℝ)) j =
      MarkovChain.binomRow n q y := fun y => by
    rw [← mul_sum, stochRoundRow_sum, mul_one]
  simp_rw [hin]
  rw [Fin.sum_univ_eq_sum_range (fun y => MarkovChain.binomRow n q y)]
  exact MarkovChain.sum_binomRow n q

private theorem overlapDemeRow_expect (n : ℕ) (p q : ℝ) (k : Fin (n + 1))
    (g : Fin (n + 1) → ℝ) :
    ∑ j : Fin (n + 1), overlapDemeRow n p q k j * g j =
      ∑ y : Fin (n + 1), MarkovChain.binomRow n q y *
        ∑ j : Fin (n + 1),
          stochRoundRow n (p * ((k : ℕ) : ℝ) + (1 - p) * ((y : ℕ) : ℝ)) j * g j := by
  dsimp only [overlapDemeRow]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun j _ => by ring

private theorem overlapDemeRow_centered_one {n : ℕ} (hn : 1 ≤ n) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (q : ℝ) (k : Fin (n + 1)) :
    let μ := p * (((k : ℕ) : ℝ) / (n : ℝ)) + (1 - p) * q
    ∑ j : Fin (n + 1), overlapDemeRow n p q k j * (((j : ℕ) : ℝ) / (n : ℝ) - μ) = 0 := by
  intro μ
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [overlapDemeRow_expect]
  have hin : ∀ y : Fin (n + 1),
      ∑ j : Fin (n + 1),
        stochRoundRow n (p * ((k : ℕ) : ℝ) + (1 - p) * ((y : ℕ) : ℝ)) j *
          (((j : ℕ) : ℝ) / (n : ℝ) - μ) =
      (1 - p) * (((y : ℕ) : ℝ) / (n : ℝ) - q) := by
    intro y
    set u := p * ((k : ℕ) : ℝ) + (1 - p) * ((y : ℕ) : ℝ)
    have hsplit : ∀ j : Fin (n + 1),
        (((j : ℕ) : ℝ) / (n : ℝ) - μ) =
          (((j : ℕ) : ℝ) - u) / (n : ℝ) + (1 - p) * (((y : ℕ) : ℝ) / (n : ℝ) - q) := by
      intro j; dsimp only [μ, u]; field_simp; ring
    simp_rw [hsplit, mul_add, sum_add_distrib, ← sum_mul, stochRoundRow_sum, one_mul,
      ← mul_div_assoc, ← sum_div]
    have hu := overlap_u_mem_Icc hp0 hp1 k y
    rw [stochRoundRow_centered_one hu.1 hu.2, zero_div, zero_add]
  simp_rw [hin]
  have hfac : ∑ y : Fin (n + 1), MarkovChain.binomRow n q y *
      ((1 - p) * (((y : ℕ) : ℝ) / (n : ℝ) - q)) =
      (1 - p) * ∑ y : Fin (n + 1), MarkovChain.binomRow n q y * (((y : ℕ) : ℝ) / (n : ℝ) - q) := by
    rw [mul_sum]; refine Finset.sum_congr rfl fun y _ => by ring
  rw [hfac, binomRow_freq_sum_zero hn q, mul_zero]

private theorem overlapDemeRow_centered_two_err {n : ℕ} (hn : 1 ≤ n) {p q : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (k : Fin (n + 1)) :
    let μ := p * (((k : ℕ) : ℝ) / (n : ℝ)) + (1 - p) * q
    |∑ j : Fin (n + 1), overlapDemeRow n p q k j * (((j : ℕ) : ℝ) / (n : ℝ) - μ) ^ 2 -
      (1 - p) ^ 2 * q * (1 - q) / (n : ℝ)| ≤ 1 / (4 * (n : ℝ) ^ 2) := by
  intro μ
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn0 : (n : ℝ) ≠ 0 := hnpos.ne'
  rw [overlapDemeRow_expect]
  let V : Fin (n + 1) → ℝ := fun y =>
    (∑ j : Fin (n + 1),
      stochRoundRow n (p * ((k : ℕ) : ℝ) + (1 - p) * ((y : ℕ) : ℝ)) j *
        (((j : ℕ) : ℝ) - (p * ((k : ℕ) : ℝ) + (1 - p) * ((y : ℕ) : ℝ))) ^ 2) / (n : ℝ) ^ 2
  have hin : ∀ y : Fin (n + 1),
      ∑ j : Fin (n + 1),
        stochRoundRow n (p * ((k : ℕ) : ℝ) + (1 - p) * ((y : ℕ) : ℝ)) j *
          (((j : ℕ) : ℝ) / (n : ℝ) - μ) ^ 2 =
      V y + (1 - p) ^ 2 * (((y : ℕ) : ℝ) / (n : ℝ) - q) ^ 2 := by
    intro y
    set u := p * ((k : ℕ) : ℝ) + (1 - p) * ((y : ℕ) : ℝ)
    set b := (1 - p) * (((y : ℕ) : ℝ) / (n : ℝ) - q)
    have hsq : ∀ j : Fin (n + 1),
        (((j : ℕ) : ℝ) / (n : ℝ) - μ) ^ 2 =
          (((j : ℕ) : ℝ) - u) ^ 2 / (n : ℝ) ^ 2 +
            2 * b * (((j : ℕ) : ℝ) - u) / (n : ℝ) + b ^ 2 := by
      intro j
      have h1 : (((j : ℕ) : ℝ) / (n : ℝ) - μ) = (((j : ℕ) : ℝ) - u) / (n : ℝ) + b := by
        dsimp only [μ, u, b]; field_simp; ring
      rw [h1]; ring
    simp_rw [hsq, mul_add, sum_add_distrib]
    have hu := overlap_u_mem_Icc hp0 hp1 k y
    have hterm1 : ∑ j : Fin (n + 1), stochRoundRow n u j * ((((j : ℕ) : ℝ) - u) ^ 2 / (n : ℝ) ^ 2) =
        V y := by
      dsimp only [V, u]
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hterm2 : ∑ j : Fin (n + 1), stochRoundRow n u j * (2 * b * (((j : ℕ) : ℝ) - u) / (n : ℝ)) =
        0 := by
      have hf : ∀ j : Fin (n + 1),
          stochRoundRow n u j * (2 * b * (((j : ℕ) : ℝ) - u) / (n : ℝ)) =
          (2 * b / (n : ℝ)) * (stochRoundRow n u j * (((j : ℕ) : ℝ) - u)) := fun j => by ring
      rw [Finset.sum_congr rfl fun j _ => hf j, ← mul_sum,
        stochRoundRow_centered_one (u := u) hu.1 hu.2, mul_zero]
    have hterm3 : ∑ j : Fin (n + 1), stochRoundRow n u j * b ^ 2 = b ^ 2 := by
      rw [← sum_mul, stochRoundRow_sum, one_mul]
    rw [hterm1, hterm2, hterm3, add_zero]
    dsimp only [b]; ring
  simp_rw [hin, mul_add, sum_add_distrib]
  have hB : ∑ y : Fin (n + 1), MarkovChain.binomRow n q y *
      ((1 - p) ^ 2 * (((y : ℕ) : ℝ) / (n : ℝ) - q) ^ 2) =
      (1 - p) ^ 2 * q * (1 - q) / (n : ℝ) := by
    have hf : ∀ y : Fin (n + 1), MarkovChain.binomRow n q y *
        ((1 - p) ^ 2 * (((y : ℕ) : ℝ) / (n : ℝ) - q) ^ 2) =
        (1 - p) ^ 2 * (MarkovChain.binomRow n q y * (((y : ℕ) : ℝ) / (n : ℝ) - q) ^ 2) :=
      fun y => by ring
    simp_rw [hf, ← mul_sum, binomRow_freq_sum_sq hn q]
    ring
  rw [hB, add_sub_cancel_right]
  have hV0 : ∀ y, 0 ≤ V y := fun y =>
    div_nonneg (stochRoundRow_centered_two_bounds (overlap_u_mem_Icc hp0 hp1 k y).1
      (overlap_u_mem_Icc hp0 hp1 k y).2).1 (sq_nonneg _)
  have hVle : ∀ y, V y ≤ 1 / (4 * (n : ℝ) ^ 2) := fun y => by
    have hle := (stochRoundRow_centered_two_bounds (overlap_u_mem_Icc hp0 hp1 k y).1
      (overlap_u_mem_Icc hp0 hp1 k y).2).2
    calc V y ≤ (1 / 4) / (n : ℝ) ^ 2 := div_le_div_of_nonneg_right hle (sq_nonneg _)
      _ = 1 / (4 * (n : ℝ) ^ 2) := by ring
  have hsum0 : 0 ≤ ∑ y : Fin (n + 1), MarkovChain.binomRow n q y * V y :=
    Finset.sum_nonneg fun y _ => mul_nonneg (MarkovChain.binomRow_nonneg hq0 hq1 y) (hV0 y)
  rw [abs_of_nonneg hsum0]
  calc ∑ y : Fin (n + 1), MarkovChain.binomRow n q y * V y
      ≤ ∑ y : Fin (n + 1), MarkovChain.binomRow n q y * (1 / (4 * (n : ℝ) ^ 2)) :=
        Finset.sum_le_sum fun y _ =>
          mul_le_mul_of_nonneg_left (hVle y) (MarkovChain.binomRow_nonneg hq0 hq1 y)
    _ = 1 / (4 * (n : ℝ) ^ 2) := by
        rw [← sum_mul, Fin.sum_univ_eq_sum_range (fun y => MarkovChain.binomRow n q y),
          MarkovChain.sum_binomRow, one_mul]

private theorem overlapDemeRow_centered_three_abs_le {n : ℕ} (hn : 1 ≤ n) {p q : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (k : Fin (n + 1)) :
    let μ := p * (((k : ℕ) : ℝ) / (n : ℝ)) + (1 - p) * q
    |∑ j : Fin (n + 1), overlapDemeRow n p q k j * (((j : ℕ) : ℝ) / (n : ℝ) - μ) ^ 3| ≤
      2 / (n : ℝ) ^ 2 := by
  intro μ
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn0 : (n : ℝ) ≠ 0 := hnpos.ne'
  have hn1r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  rw [overlapDemeRow_expect]
  let A3 : Fin (n + 1) → ℝ := fun y =>
    (∑ j : Fin (n + 1),
      stochRoundRow n (p * ((k : ℕ) : ℝ) + (1 - p) * ((y : ℕ) : ℝ)) j *
        (((j : ℕ) : ℝ) - (p * ((k : ℕ) : ℝ) + (1 - p) * ((y : ℕ) : ℝ))) ^ 3) / (n : ℝ) ^ 3
  let A2 : Fin (n + 1) → ℝ := fun y =>
    (∑ j : Fin (n + 1),
      stochRoundRow n (p * ((k : ℕ) : ℝ) + (1 - p) * ((y : ℕ) : ℝ)) j *
        (((j : ℕ) : ℝ) - (p * ((k : ℕ) : ℝ) + (1 - p) * ((y : ℕ) : ℝ))) ^ 2) / (n : ℝ) ^ 2
  have hin : ∀ y : Fin (n + 1),
      ∑ j : Fin (n + 1),
        stochRoundRow n (p * ((k : ℕ) : ℝ) + (1 - p) * ((y : ℕ) : ℝ)) j *
          (((j : ℕ) : ℝ) / (n : ℝ) - μ) ^ 3 =
      A3 y + 3 * ((1 - p) * (((y : ℕ) : ℝ) / (n : ℝ) - q)) * A2 y +
        (1 - p) ^ 3 * (((y : ℕ) : ℝ) / (n : ℝ) - q) ^ 3 := by
    intro y
    set u := p * ((k : ℕ) : ℝ) + (1 - p) * ((y : ℕ) : ℝ)
    set b := (1 - p) * (((y : ℕ) : ℝ) / (n : ℝ) - q)
    have hcu : ∀ j : Fin (n + 1),
        (((j : ℕ) : ℝ) / (n : ℝ) - μ) ^ 3 =
          (((j : ℕ) : ℝ) - u) ^ 3 / (n : ℝ) ^ 3 +
          3 * b * ((((j : ℕ) : ℝ) - u) ^ 2 / (n : ℝ) ^ 2) +
          3 * b ^ 2 * ((((j : ℕ) : ℝ) - u) / (n : ℝ)) + b ^ 3 := by
      intro j
      have h1 : (((j : ℕ) : ℝ) / (n : ℝ) - μ) = (((j : ℕ) : ℝ) - u) / (n : ℝ) + b := by
        dsimp only [μ, u, b]; field_simp; ring
      rw [h1]; ring
    simp_rw [hcu, mul_add, sum_add_distrib]
    have hu := overlap_u_mem_Icc hp0 hp1 k y
    have ht1 : ∑ j : Fin (n + 1), stochRoundRow n u j * ((((j : ℕ) : ℝ) - u) ^ 3 / (n : ℝ) ^ 3) =
        A3 y := by
      dsimp only [A3, u]; rw [Finset.sum_div]; refine Finset.sum_congr rfl fun j _ => by ring
    have ht2 : ∑ j : Fin (n + 1),
        stochRoundRow n u j * (3 * b * ((((j : ℕ) : ℝ) - u) ^ 2 / (n : ℝ) ^ 2)) =
        3 * b * A2 y := by
      dsimp only [A2, u]
      rw [Finset.sum_div, mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    have ht3 : ∑ j : Fin (n + 1),
        stochRoundRow n u j * (3 * b ^ 2 * ((((j : ℕ) : ℝ) - u) / (n : ℝ))) = 0 := by
      have hf : ∀ j : Fin (n + 1),
          stochRoundRow n u j * (3 * b ^ 2 * ((((j : ℕ) : ℝ) - u) / (n : ℝ))) =
          (3 * b ^ 2 / (n : ℝ)) * (stochRoundRow n u j * (((j : ℕ) : ℝ) - u)) := fun j => by ring
      rw [Finset.sum_congr rfl fun j _ => hf j, ← mul_sum,
        stochRoundRow_centered_one (u := u) hu.1 hu.2, mul_zero]
    have ht4 : ∑ j : Fin (n + 1), stochRoundRow n u j * b ^ 3 = b ^ 3 := by
      rw [← sum_mul, stochRoundRow_sum, one_mul]
    rw [ht1, ht2, ht3, ht4, add_zero]
    dsimp only [b]; ring
  simp_rw [hin, mul_add, sum_add_distrib]
  have hS1 : |∑ y : Fin (n + 1), MarkovChain.binomRow n q y * A3 y| ≤ 1 / (n : ℝ) ^ 2 := by
    calc _ ≤ ∑ y : Fin (n + 1), MarkovChain.binomRow n q y * |A3 y| := by
          refine (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
          rw [abs_mul, abs_of_nonneg (MarkovChain.binomRow_nonneg hq0 hq1 y)]
      _ ≤ ∑ y : Fin (n + 1), MarkovChain.binomRow n q y * (1 / (n : ℝ) ^ 2) := by
          refine Finset.sum_le_sum fun y _ =>
            mul_le_mul_of_nonneg_left ?_ (MarkovChain.binomRow_nonneg hq0 hq1 y)
          have hu := overlap_u_mem_Icc hp0 hp1 k y
          dsimp only [A3]
          rw [abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 3)]
          have hden : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 := by nlinarith [sq_nonneg (n : ℝ)]
          calc _ ≤ 1 / (n : ℝ) ^ 3 :=
                div_le_div_of_nonneg_right (stochRoundRow_centered_cube_abs_le hu.1 hu.2)
                  (by positivity)
            _ ≤ 1 / (n : ℝ) ^ 2 := div_le_div_of_nonneg_left zero_le_one (by positivity) hden
      _ = 1 / (n : ℝ) ^ 2 := by
          rw [← sum_mul, Fin.sum_univ_eq_sum_range (fun y => MarkovChain.binomRow n q y),
            MarkovChain.sum_binomRow, one_mul]
  have hS2 : |∑ y : Fin (n + 1), MarkovChain.binomRow n q y *
      (3 * ((1 - p) * (((y : ℕ) : ℝ) / (n : ℝ) - q)) * A2 y)| ≤ 3 / (4 * (n : ℝ) ^ 2) := by
    calc _ ≤ ∑ y : Fin (n + 1), MarkovChain.binomRow n q y *
          |3 * ((1 - p) * (((y : ℕ) : ℝ) / (n : ℝ) - q)) * A2 y| := by
          refine (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
          rw [abs_mul, abs_of_nonneg (MarkovChain.binomRow_nonneg hq0 hq1 y)]
      _ ≤ ∑ y : Fin (n + 1), MarkovChain.binomRow n q y * (3 / (4 * (n : ℝ) ^ 2)) := by
          refine Finset.sum_le_sum fun y _ =>
            mul_le_mul_of_nonneg_left ?_ (MarkovChain.binomRow_nonneg hq0 hq1 y)
          have hu := overlap_u_mem_Icc hp0 hp1 k y
          have hA2 := stochRoundRow_centered_two_bounds hu.1 hu.2
          have hyf := MarkovChain.freq_mem_Icc hn y
          have hb1 : |(1 - p) * (((y : ℕ) : ℝ) / (n : ℝ) - q)| ≤ 1 := by
            rw [abs_mul, abs_of_nonneg (by linarith)]
            exact mul_le_one_of_Icc (by linarith) (by linarith) (abs_nonneg _)
              (abs_le.mpr ⟨by linarith [hyf.1, hq1], by linarith [hyf.2, hq0]⟩)
          have hA2_0 : 0 ≤ A2 y := div_nonneg hA2.1 (sq_nonneg _)
          have hA2_le : A2 y ≤ 1 / (4 * (n : ℝ) ^ 2) := by
            calc A2 y ≤ (1 / 4) / (n : ℝ) ^ 2 := div_le_div_of_nonneg_right hA2.2 (sq_nonneg _)
              _ = 1 / (4 * (n : ℝ) ^ 2) := by ring
          rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3), abs_of_nonneg hA2_0]
          calc 3 * |(1 - p) * (((y : ℕ) : ℝ) / (n : ℝ) - q)| * A2 y
              ≤ 3 * 1 * (1 / (4 * (n : ℝ) ^ 2)) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hb1 (by norm_num)) hA2_le hA2_0 (by norm_num)
            _ = 3 / (4 * (n : ℝ) ^ 2) := by ring
      _ = 3 / (4 * (n : ℝ) ^ 2) := by
          rw [← sum_mul, Fin.sum_univ_eq_sum_range (fun y => MarkovChain.binomRow n q y),
            MarkovChain.sum_binomRow, one_mul]
  have hS3 : |∑ y : Fin (n + 1), MarkovChain.binomRow n q y *
      ((1 - p) ^ 3 * (((y : ℕ) : ℝ) / (n : ℝ) - q) ^ 3)| ≤ 1 / (4 * (n : ℝ) ^ 2) := by
    have hf : ∀ y : Fin (n + 1), MarkovChain.binomRow n q y *
        ((1 - p) ^ 3 * (((y : ℕ) : ℝ) / (n : ℝ) - q) ^ 3) =
        (1 - p) ^ 3 * (MarkovChain.binomRow n q y * (((y : ℕ) : ℝ) / (n : ℝ) - q) ^ 3) :=
      fun y => by ring
    simp_rw [hf, ← mul_sum, binomRow_freq_sum_cube hn q]
    rw [abs_mul, abs_of_nonneg (pow_nonneg (by linarith) 3), abs_div, abs_mul,
      abs_of_nonneg (mul_nonneg hq0 (by linarith)), abs_of_nonneg (sq_nonneg (n : ℝ))]
    have h1p : (1 - p) ^ 3 ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    have hq4 : q * (1 - q) ≤ 1 / 4 := by nlinarith [sq_nonneg (q - 1 / 2)]
    have h12 : |1 - 2 * q| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    calc _ ≤ 1 * (1 / 4 * 1 / (n : ℝ) ^ 2) :=
          mul_le_mul h1p
            (div_le_div_of_nonneg_right
              (mul_le_mul hq4 h12 (abs_nonneg _) (by positivity)) (sq_nonneg _))
            (by positivity) zero_le_one
      _ = 1 / (4 * (n : ℝ) ^ 2) := by ring
  have ht1 := abs_add_le
    ((∑ y : Fin (n + 1), MarkovChain.binomRow n q y * A3 y) +
      ∑ y : Fin (n + 1), MarkovChain.binomRow n q y *
        (3 * ((1 - p) * (((y : ℕ) : ℝ) / (n : ℝ) - q)) * A2 y))
    (∑ y : Fin (n + 1), MarkovChain.binomRow n q y *
      ((1 - p) ^ 3 * (((y : ℕ) : ℝ) / (n : ℝ) - q) ^ 3))
  have ht2 := abs_add_le
    (∑ y : Fin (n + 1), MarkovChain.binomRow n q y * A3 y)
    (∑ y : Fin (n + 1), MarkovChain.binomRow n q y *
      (3 * ((1 - p) * (((y : ℕ) : ℝ) / (n : ℝ) - q)) * A2 y))
  have hsum_eq : 1 / (n : ℝ) ^ 2 + 3 / (4 * (n : ℝ) ^ 2) + 1 / (4 * (n : ℝ) ^ 2) =
      2 / (n : ℝ) ^ 2 := by ring
  linarith

private theorem overlapDemeRow_centered_four_le {n : ℕ} (hn : 1 ≤ n) {p q : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (k : Fin (n + 1)) :
    let μ := p * (((k : ℕ) : ℝ) / (n : ℝ)) + (1 - p) * q
    ∑ j : Fin (n + 1), overlapDemeRow n p q k j * (((j : ℕ) : ℝ) / (n : ℝ) - μ) ^ 4 ≤
      10 / (n : ℝ) ^ 2 := by
  intro μ
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn0 : (n : ℝ) ≠ 0 := hnpos.ne'
  have hn1r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hpow4 : ∀ a b : ℝ, (a + b) ^ 4 ≤ 8 * (a ^ 4 + b ^ 4) := fun a b => by
    have h1 : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by nlinarith [sq_nonneg (a - b)]
    have h2 : (a ^ 2 + b ^ 2) ^ 2 ≤ 2 * (a ^ 4 + b ^ 4) := by nlinarith [sq_nonneg (a ^ 2 - b ^ 2)]
    have h3 : (a + b) ^ 4 = ((a + b) ^ 2) ^ 2 := by ring
    rw [h3]
    calc ((a + b) ^ 2) ^ 2 ≤ (2 * (a ^ 2 + b ^ 2)) ^ 2 :=
          pow_le_pow_left₀ (sq_nonneg _) h1 2
      _ = 4 * (a ^ 2 + b ^ 2) ^ 2 := by ring
      _ ≤ 4 * (2 * (a ^ 4 + b ^ 4)) := by linarith
      _ = 8 * (a ^ 4 + b ^ 4) := by ring
  rw [overlapDemeRow_expect]
  have hin : ∀ y : Fin (n + 1),
      ∑ j : Fin (n + 1),
        stochRoundRow n (p * ((k : ℕ) : ℝ) + (1 - p) * ((y : ℕ) : ℝ)) j *
          (((j : ℕ) : ℝ) / (n : ℝ) - μ) ^ 4 ≤
      8 / (n : ℝ) ^ 2 + 8 * (((y : ℕ) : ℝ) / (n : ℝ) - q) ^ 4 := by
    intro y
    set u := p * ((k : ℕ) : ℝ) + (1 - p) * ((y : ℕ) : ℝ)
    set b := (1 - p) * (((y : ℕ) : ℝ) / (n : ℝ) - q)
    have hu := overlap_u_mem_Icc hp0 hp1 k y
    calc _ ≤ ∑ j : Fin (n + 1), stochRoundRow n u j *
          (8 * (((((j : ℕ) : ℝ) - u) / (n : ℝ)) ^ 4 + b ^ 4)) := by
          refine Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_left ?_ (stochRoundRow_nonneg hu.1 hu.2 j)
          have h1 : (((j : ℕ) : ℝ) / (n : ℝ) - μ) = (((j : ℕ) : ℝ) - u) / (n : ℝ) + b := by
            dsimp only [μ, u, b]; field_simp; ring
          rw [h1]
          exact hpow4 _ _
      _ = 8 / (n : ℝ) ^ 4 * (∑ j : Fin (n + 1), stochRoundRow n u j * (((j : ℕ) : ℝ) - u) ^ 4) +
          8 * b ^ 4 := by
          have hs : ∀ j : Fin (n + 1), stochRoundRow n u j *
              (8 * (((((j : ℕ) : ℝ) - u) / (n : ℝ)) ^ 4 + b ^ 4)) =
              8 / (n : ℝ) ^ 4 * (stochRoundRow n u j * (((j : ℕ) : ℝ) - u) ^ 4) +
              stochRoundRow n u j * (8 * b ^ 4) := fun j => by rw [div_pow]; ring
          simp_rw [hs, sum_add_distrib, ← mul_sum, ← sum_mul, stochRoundRow_sum, one_mul]
      _ ≤ 8 / (n : ℝ) ^ 2 + 8 * (((y : ℕ) : ℝ) / (n : ℝ) - q) ^ 4 := by
          have h1 : 8 / (n : ℝ) ^ 4 *
              (∑ j : Fin (n + 1), stochRoundRow n u j * (((j : ℕ) : ℝ) - u) ^ 4) ≤
              8 / (n : ℝ) ^ 2 := by
            have hden : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 4 := by
              have hsq : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
              nlinarith [sq_nonneg (n : ℝ)]
            calc _ ≤ 8 / (n : ℝ) ^ 4 * 1 :=
                  mul_le_mul_of_nonneg_left (stochRoundRow_centered_four_le hu.1 hu.2)
                    (by positivity)
              _ = 8 / (n : ℝ) ^ 4 := mul_one _
              _ ≤ 8 / (n : ℝ) ^ 2 := div_le_div_of_nonneg_left (by norm_num) (by positivity) hden
          have h2 : b ^ 4 ≤ (((y : ℕ) : ℝ) / (n : ℝ) - q) ^ 4 := by
            dsimp only [b]
            rw [mul_pow]
            exact mul_le_of_le_one_left (by positivity)
              (pow_le_one₀ (by linarith) (by linarith))
          linarith
  calc _ ≤ ∑ y : Fin (n + 1), MarkovChain.binomRow n q y *
        (8 / (n : ℝ) ^ 2 + 8 * (((y : ℕ) : ℝ) / (n : ℝ) - q) ^ 4) :=
        Finset.sum_le_sum fun y _ =>
          mul_le_mul_of_nonneg_left (hin y) (MarkovChain.binomRow_nonneg hq0 hq1 y)
    _ = 8 / (n : ℝ) ^ 2 + 8 * ∑ y : Fin (n + 1),
          MarkovChain.binomRow n q y * (((y : ℕ) : ℝ) / (n : ℝ) - q) ^ 4 := by
        simp_rw [mul_add, sum_add_distrib, ← sum_mul,
          Fin.sum_univ_eq_sum_range (fun y => MarkovChain.binomRow n q y),
          MarkovChain.sum_binomRow, one_mul]
        congr 1
        rw [mul_sum]
        refine Finset.sum_congr rfl fun y _ => by ring
    _ ≤ 8 / (n : ℝ) ^ 2 + 8 * (3 / (16 * (n : ℝ) ^ 2)) := by
        linarith [binomRow_freq_sum_pow_four_le hn hq0 hq1]
    _ ≤ 10 / (n : ℝ) ^ 2 := by
        have : 8 / (n : ℝ) ^ 2 + 8 * (3 / (16 * (n : ℝ) ^ 2)) = (19 / 2) / (n : ℝ) ^ 2 := by ring
        rw [this]
        exact div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _)

/-- Source: ewens2004, ch. 4; nagylaki1992, ch. 6. -/
noncomputable def islandOverlapTrans {d : ℕ} (p M θ₁ θ₂ : ℝ) (ν : Fin d → ℕ) (N : ℕ)
    (k k' : IslandState d ν N) : ℝ :=
  ∏ i : Fin d,
    overlapDemeRow (ν i * N) p (islandProb M θ₁ θ₂ N (islandGrid k) i) (k i) (k' i)

/- Smoothed convex-update overlapping-generations island chain (`(1 - p) ^ 2` variance;
ewens2004, ch. 4); see `islandOverlapTrueWFChain` below for the true `1 - p ^ 2` variance chain. -/
/-- Source: ewens2004, ch. 4; nagylaki1992, ch. 6. -/
noncomputable def islandOverlapWFChain {d : ℕ} (p M θ₁ θ₂ : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p < 1) (ν : Fin d → ℕ) (N : ℕ) :
    MarkovChain.FinChain (IslandState d ν N) where
  P := islandOverlapTrans p M θ₁ θ₂ ν N
  nonneg k k' := Finset.prod_nonneg fun i _ =>
    overlapDemeRow_nonneg hp0 hp1.le
      (islandProb_mem_Icc M θ₁ θ₂ N _ i).1 (islandProb_mem_Icc M θ₁ θ₂ N _ i).2 (k i) (k' i)
  row_sum k := by
    dsimp only [islandOverlapTrans]
    rw [← Fintype.prod_sum]
    exact Finset.prod_eq_one fun i _ => overlapDemeRow_sum _ _ _ _

private theorem islandOverlapWF_expect_prod {d : ℕ} (p M θ₁ θ₂ : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p < 1) (ν : Fin d → ℕ) (N : ℕ)
    (k : IslandState d ν N) (g : ∀ i : Fin d, Fin (ν i * N + 1) → ℝ) :
    (islandOverlapWFChain p M θ₁ θ₂ hp0 hp1 ν N).expect (fun k' => ∏ i : Fin d, g i (k' i)) k =
      ∏ i : Fin d, ∑ j : Fin (ν i * N + 1),
        overlapDemeRow (ν i * N) p (islandProb M θ₁ θ₂ N (islandGrid k) i) (k i) j * g i j := by
  simp only [MarkovChain.FinChain.expect_apply, islandOverlapWFChain, islandOverlapTrans,
    ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun (i : Fin d) (j : Fin (ν i * N + 1)) =>
    overlapDemeRow (ν i * N) p (islandProb M θ₁ θ₂ N (islandGrid k) i) (k i) j * g i j)).symm

private theorem islandOverlapWF_expect_single {d : ℕ} (p M θ₁ θ₂ : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p < 1) (ν : Fin d → ℕ) (N : ℕ)
    (k : IslandState d ν N) (i₀ : Fin d) (psi : Fin (ν i₀ * N + 1) → ℝ) :
    (islandOverlapWFChain p M θ₁ θ₂ hp0 hp1 ν N).expect (fun k' => psi (k' i₀)) k =
      ∑ j : Fin (ν i₀ * N + 1),
        overlapDemeRow (ν i₀ * N) p (islandProb M θ₁ θ₂ N (islandGrid k) i₀) (k i₀) j * psi j := by
  let g : ∀ i : Fin d, Fin (ν i * N + 1) → ℝ := fun i j =>
    if h : i = i₀ then psi (cast (congrArg (fun r => Fin (ν r * N + 1)) h) j) else 1
  have hprod : ∀ k' : IslandState d ν N, (∏ i : Fin d, g i (k' i)) = psi (k' i₀) := by
    intro k'
    rw [Finset.prod_eq_single i₀]
    · simp [g]
    · intro i _ hi; simp [g, hi]
    · simp
  have heq : (fun k' : IslandState d ν N => psi (k' i₀)) =
      (fun k' : IslandState d ν N => ∏ i : Fin d, g i (k' i)) :=
    funext fun k' => (hprod k').symm
  rw [heq, islandOverlapWF_expect_prod, Finset.prod_eq_single i₀]
  · simp [g]
  · intro i _ hi
    simp only [g, dite_eq_right hi, mul_one]
    exact overlapDemeRow_sum _ _ _ _
  · simp

/-- Source: ewens2004, ch. 4; nagylaki1992, ch. 6. -/
noncomputable def islandOverlapMean {d : ℕ} (p M θ₁ θ₂ : ℝ) (N : ℕ)
    (x : Fin d → ℝ) (i : Fin d) : ℝ :=
  p * x i + (1 - p) * islandProb M θ₁ θ₂ N x i

/-- Source: ewens2004, ch. 4; nagylaki1992, ch. 6. -/
theorem islandOverlapWF_expect_centered_one {d : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1)
    (M θ₁ θ₂ : ℝ) {ν : Fin d → ℕ} (hν : ∀ i, 0 < ν i) {N : ℕ} (hN : 1 ≤ N)
    (k : IslandState d ν N) (i : Fin d) :
    (islandOverlapWFChain p M θ₁ θ₂ hp0 hp1 ν N).expect
      (fun k' => islandGrid k' i - islandOverlapMean p M θ₁ θ₂ N (islandGrid k) i) k = 0 := by
  dsimp only [islandGrid, islandOverlapMean]
  rw [islandOverlapWF_expect_single p M θ₁ θ₂ hp0 hp1 ν N k i (fun m =>
    ((m : ℕ) : ℝ) / ((ν i * N : ℕ) : ℝ) -
      (p * (((k i : ℕ) : ℝ) / ((ν i * N : ℕ) : ℝ)) +
        (1 - p) * islandProb M θ₁ θ₂ N (islandGrid k) i))]
  exact overlapDemeRow_centered_one (Nat.mul_le_mul (hν i) hN) hp0 hp1.le _ (k i)

/-- Source: ewens2004, ch. 4; nagylaki1992, ch. 6. -/
theorem islandOverlapWF_expect_increment {d : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1)
    (M θ₁ θ₂ : ℝ) {ν : Fin d → ℕ} (hν : ∀ i, 0 < ν i) {N : ℕ} (hN : 1 ≤ N)
    (k : IslandState d ν N) (i : Fin d) :
    (islandOverlapWFChain p M θ₁ θ₂ hp0 hp1 ν N).expect
      (fun k' => islandGrid k' i - islandGrid k i) k =
      (1 - p) * (islandProb M θ₁ θ₂ N (islandGrid k) i - islandGrid k i) := by
  have h0 := islandOverlapWF_expect_centered_one hp0 hp1 M θ₁ θ₂ hν hN k i
  let ch := islandOverlapWFChain p M θ₁ θ₂ hp0 hp1 ν N
  have hsplit : (fun k' : IslandState d ν N => islandGrid k' i - islandGrid k i) =
      fun k' => (islandGrid k' i - islandOverlapMean p M θ₁ θ₂ N (islandGrid k) i) +
        (1 - p) * (islandProb M θ₁ θ₂ N (islandGrid k) i - islandGrid k i) := by
    funext k'; dsimp only [islandOverlapMean]; ring
  change ch.expect (fun k' => islandGrid k' i - islandGrid k i) k = _
  rw [hsplit]
  have hadd : ch.expect
      (fun k' => (islandGrid k' i - islandOverlapMean p M θ₁ θ₂ N (islandGrid k) i) +
        (1 - p) * (islandProb M θ₁ θ₂ N (islandGrid k) i - islandGrid k i)) k =
      ch.expect (fun k' => islandGrid k' i - islandOverlapMean p M θ₁ θ₂ N (islandGrid k) i) k +
      (1 - p) * (islandProb M θ₁ θ₂ N (islandGrid k) i - islandGrid k i) := by
    simp only [ch.expect_apply, mul_add, sum_add_distrib, ← sum_mul, ch.row_sum, one_mul]
  rw [hadd, h0, zero_add]

/-- Source: ewens2004, ch. 4; nagylaki1992, ch. 6. -/
theorem islandOverlapWF_expect_centered_two_diag_err {d : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1)
    (M θ₁ θ₂ : ℝ) {ν : Fin d → ℕ} (hν : ∀ i, 0 < ν i) {N : ℕ} (hN : 1 ≤ N)
    (k : IslandState d ν N) (i : Fin d) :
    |(islandOverlapWFChain p M θ₁ θ₂ hp0 hp1 ν N).expect
        (fun k' => (islandGrid k' i - islandOverlapMean p M θ₁ θ₂ N (islandGrid k) i) ^ 2) k -
      (1 - p) ^ 2 * islandProb M θ₁ θ₂ N (islandGrid k) i *
        (1 - islandProb M θ₁ θ₂ N (islandGrid k) i) / ((ν i * N : ℕ) : ℝ)| ≤
      1 / (4 * ((ν i * N : ℕ) : ℝ) ^ 2) := by
  dsimp only [islandGrid, islandOverlapMean]
  rw [islandOverlapWF_expect_single p M θ₁ θ₂ hp0 hp1 ν N k i (fun m =>
    (((m : ℕ) : ℝ) / ((ν i * N : ℕ) : ℝ) -
      (p * (((k i : ℕ) : ℝ) / ((ν i * N : ℕ) : ℝ)) +
        (1 - p) * islandProb M θ₁ θ₂ N (islandGrid k) i)) ^ 2)]
  have hq := islandProb_mem_Icc M θ₁ θ₂ N (islandGrid k) i
  exact overlapDemeRow_centered_two_err (Nat.mul_le_mul (hν i) hN) hp0 hp1.le hq.1 hq.2 (k i)

private theorem islandOverlapWF_expect_centered_two_offdiag {d : ℕ} {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p < 1) (M θ₁ θ₂ : ℝ) {ν : Fin d → ℕ} (hν : ∀ i, 0 < ν i)
    {N : ℕ} (hN : 1 ≤ N) (k : IslandState d ν N) {i j : Fin d} (hij : i ≠ j) :
    (islandOverlapWFChain p M θ₁ θ₂ hp0 hp1 ν N).expect
      (fun k' => (islandGrid k' i - islandOverlapMean p M θ₁ θ₂ N (islandGrid k) i) *
        (islandGrid k' j - islandOverlapMean p M θ₁ θ₂ N (islandGrid k) j)) k = 0 := by
  let μ := islandOverlapMean p M θ₁ θ₂ N (islandGrid k)
  let g : ∀ l : Fin d, Fin (ν l * N + 1) → ℝ := fun l m =>
    if l = i ∨ l = j then ((m : ℕ) : ℝ) / ((ν l * N : ℕ) : ℝ) - μ l else 1
  have hfun : (fun k' : IslandState d ν N => (islandGrid k' i - μ i) * (islandGrid k' j - μ j)) =
      (fun k' => ∏ l : Fin d, g l (k' l)) := by
    funext k'
    rw [← Finset.mul_prod_erase univ (fun l => g l (k' l)) (mem_univ i)]
    have hjmem : j ∈ univ.erase i := mem_erase.mpr ⟨Ne.symm hij, mem_univ j⟩
    rw [← Finset.mul_prod_erase (univ.erase i) (fun l => g l (k' l)) hjmem]
    have hrest : ∏ l ∈ (univ.erase i).erase j, g l (k' l) = 1 := by
      refine Finset.prod_eq_one fun l hl => ?_
      have hlj : l ≠ j := (mem_erase.mp hl).1
      have hli : l ≠ i := (mem_erase.mp (mem_erase.mp hl).2).1
      simp [g, hli, hlj]
    rw [hrest, mul_one]
    simp [g, islandGrid]
  rw [hfun, islandOverlapWF_expect_prod]
  refine Finset.prod_eq_zero (mem_univ i) ?_
  simp only [g, true_or, ite_true]
  exact overlapDemeRow_centered_one (Nat.mul_le_mul (hν i) hN) hp0 hp1.le _ (k i)

private theorem islandOverlapWF_expect_centered_three_abs_le {d : ℕ} {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p < 1) (M θ₁ θ₂ : ℝ) {ν : Fin d → ℕ} (hν : ∀ i, 0 < ν i)
    {N : ℕ} (hN : 1 ≤ N) (k : IslandState d ν N) (i j l : Fin d) :
    |(islandOverlapWFChain p M θ₁ θ₂ hp0 hp1 ν N).expect
      (fun k' => (islandGrid k' i - islandOverlapMean p M θ₁ θ₂ N (islandGrid k) i) *
        (islandGrid k' j - islandOverlapMean p M θ₁ θ₂ N (islandGrid k) j) *
        (islandGrid k' l - islandOverlapMean p M θ₁ θ₂ N (islandGrid k) l)) k| ≤
      2 / (N : ℝ) ^ 2 := by
  let μ := islandOverlapMean p M θ₁ θ₂ N (islandGrid k)
  by_cases h1 : i = j ∧ j = l
  · rcases h1 with ⟨rfl, rfl⟩
    have hcu : (fun k' : IslandState d ν N =>
        (islandGrid k' i - μ i) * (islandGrid k' i - μ i) * (islandGrid k' i - μ i)) =
        (fun k' => (islandGrid k' i - μ i) ^ 3) := funext fun k' => by ring
    rw [hcu]
    dsimp only [islandGrid, μ, islandOverlapMean]
    rw [islandOverlapWF_expect_single p M θ₁ θ₂ hp0 hp1 ν N k i (fun m =>
      (((m : ℕ) : ℝ) / ((ν i * N : ℕ) : ℝ) -
        (p * (((k i : ℕ) : ℝ) / ((ν i * N : ℕ) : ℝ)) +
          (1 - p) * islandProb M θ₁ θ₂ N (islandGrid k) i)) ^ 3)]
    have hq := islandProb_mem_Icc M θ₁ θ₂ N (islandGrid k) i
    have hle := overlapDemeRow_centered_three_abs_le (Nat.mul_le_mul (hν i) hN)
      hp0 hp1.le hq.1 hq.2 (k i)
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    have hν1 : (1 : ℝ) ≤ (ν i : ℝ) := by exact_mod_cast hν i
    have hden : (N : ℝ) ^ 2 ≤ ((ν i * N : ℕ) : ℝ) ^ 2 := by
      push_cast; exact pow_le_pow_left₀ hNpos.le (by nlinarith) 2
    exact hle.trans (div_le_div_of_nonneg_left (by norm_num) (by positivity) hden)
  · have hzero : (islandOverlapWFChain p M θ₁ θ₂ hp0 hp1 ν N).expect
        (fun k' => (islandGrid k' i - μ i) * (islandGrid k' j - μ j) *
          (islandGrid k' l - μ l)) k = 0 := by
      let g : ∀ r : Fin d, Fin (ν r * N + 1) → ℝ := fun r m =>
        (if r = i then ((m : ℕ) : ℝ) / ((ν r * N : ℕ) : ℝ) - μ r else 1) *
        (if r = j then ((m : ℕ) : ℝ) / ((ν r * N : ℕ) : ℝ) - μ r else 1) *
        (if r = l then ((m : ℕ) : ℝ) / ((ν r * N : ℕ) : ℝ) - μ r else 1)
      have hfun : (fun k' : IslandState d ν N =>
          (islandGrid k' i - μ i) * (islandGrid k' j - μ j) * (islandGrid k' l - μ l)) =
          (fun k' => ∏ r : Fin d, g r (k' r)) := by
        funext k'
        simp only [g, Finset.prod_mul_distrib, Finset.prod_ite_eq', mem_univ, ite_true, islandGrid]
      rw [hfun, islandOverlapWF_expect_prod]
      by_cases hij : i = j
      · refine Finset.prod_eq_zero (mem_univ l) ?_
        have hli : l ≠ i := fun h => h1 ⟨hij, hij ▸ h.symm⟩
        have hlj : l ≠ j := fun h => h1 ⟨hij, h.symm⟩
        simp only [g, ite_eq_right hli, ite_eq_right hlj, ite_true, one_mul]
        exact overlapDemeRow_centered_one (Nat.mul_le_mul (hν l) hN) hp0 hp1.le _ (k l)
      · by_cases hil : i = l
        · refine Finset.prod_eq_zero (mem_univ j) ?_
          have hji : j ≠ i := Ne.symm hij
          have hjl : j ≠ l := fun h => hij (hil.trans h.symm)
          simp only [g, ite_eq_right hji, ite_eq_right hjl, ite_true, one_mul, mul_one]
          exact overlapDemeRow_centered_one (Nat.mul_le_mul (hν j) hN) hp0 hp1.le _ (k j)
        · refine Finset.prod_eq_zero (mem_univ i) ?_
          simp only [g, ite_eq_right hij, ite_eq_right hil, ite_true, mul_one]
          exact overlapDemeRow_centered_one (Nat.mul_le_mul (hν i) hN) hp0 hp1.le _ (k i)
    rw [hzero, abs_zero]
    positivity

private theorem islandOverlapWF_expect_centered_four_le {d : ℕ} {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p < 1) (M θ₁ θ₂ : ℝ) {ν : Fin d → ℕ} (hν : ∀ i, 0 < ν i)
    {N : ℕ} (hN : 1 ≤ N) (k : IslandState d ν N) (i : Fin d) :
    (islandOverlapWFChain p M θ₁ θ₂ hp0 hp1 ν N).expect
      (fun k' => (islandGrid k' i - islandOverlapMean p M θ₁ θ₂ N (islandGrid k) i) ^ 4) k ≤
      10 / (N : ℝ) ^ 2 := by
  dsimp only [islandGrid, islandOverlapMean]
  rw [islandOverlapWF_expect_single p M θ₁ θ₂ hp0 hp1 ν N k i (fun m =>
    (((m : ℕ) : ℝ) / ((ν i * N : ℕ) : ℝ) -
      (p * (((k i : ℕ) : ℝ) / ((ν i * N : ℕ) : ℝ)) +
        (1 - p) * islandProb M θ₁ θ₂ N (islandGrid k) i)) ^ 4)]
  have hq := islandProb_mem_Icc M θ₁ θ₂ N (islandGrid k) i
  have hle := overlapDemeRow_centered_four_le (Nat.mul_le_mul (hν i) hN)
    hp0 hp1.le hq.1 hq.2 (k i)
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hν1 : (1 : ℝ) ≤ (ν i : ℝ) := by exact_mod_cast hν i
  have hden : (N : ℝ) ^ 2 ≤ ((ν i * N : ℕ) : ℝ) ^ 2 := by
    push_cast; exact pow_le_pow_left₀ hNpos.le (by nlinarith) 2
  exact hle.trans (div_le_div_of_nonneg_left (by norm_num) (by positivity) hden)

/-- Source: ewens2004, ch. 4; nagylaki1992, ch. 6. -/
noncomputable def islandOverlapGen {d : ℕ} (p M θ₁ θ₂ : ℝ) (ν : Fin d → ℕ)
    (f : MvPolynomial (Fin d) ℝ) (x : Fin d → ℝ) : ℝ :=
  (∑ i : Fin d, (1 - p) * islandDrift M θ₁ θ₂ x i * eval x (pderiv i f)) +
    ∑ i : Fin d,
      ((1 - p) ^ 2 * x i * (1 - x i) / (2 * (ν i : ℝ))) * eval x (pderiv i (pderiv i f))

/-- Source: ewens2004, ch. 4; ethier_kurtz1986, ch. 4. -/
noncomputable def islandOverlapGenFn {d : ℕ} (p M θ₁ θ₂ : ℝ) (ν : Fin d → ℕ)
    (g : (Fin d → ℝ) → ℝ) : (Fin d → ℝ) → ℝ :=
  open scoped Classical in
  if h : g ∈ mvPolyFunctions (Fin d) then
    islandOverlapGen p M θ₁ θ₂ ν (Classical.choose h)
  else 0

/-- Source: ewens2004, ch. 4; ethier_kurtz1986, ch. 4. -/
theorem islandOverlapGenFn_eval {d : ℕ} (p M θ₁ θ₂ : ℝ) (ν : Fin d → ℕ)
    (f : MvPolynomial (Fin d) ℝ) :
    islandOverlapGenFn p M θ₁ θ₂ ν (fun x => eval x f) = islandOverlapGen p M θ₁ θ₂ ν f := by
  classical
  have hmem : (fun x => eval x f) ∈ mvPolyFunctions (Fin d) := ⟨f, rfl⟩
  simp only [islandOverlapGenFn, dite_eq_left hmem]
  rw [mvPoly_eval_injective (Classical.choose_spec hmem)]

set_option maxHeartbeats 800000 in
/-- Source: ewens2004, ch. 4; nagylaki1992, ch. 6; ethier_kurtz1986, ch. 4. -/
theorem islandOverlapWF_generatorError_le {d : ℕ} (hd : 0 < d) {p M θ₁ θ₂ : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p < 1) (hM : 0 ≤ M) (hθ₁ : 0 ≤ θ₁) (hθ₂ : 0 ≤ θ₂)
    {ν : Fin d → ℕ} (hν : ∀ i, 0 < ν i) (f : MvPolynomial (Fin d) ℝ) :
    ∃ C ≥ 0, ∀ᶠ N in atTop, ∀ k : IslandState d ν N,
      |(N : ℝ) * ((islandOverlapWFChain p M θ₁ θ₂ hp0 hp1 ν N).expect
          (fun k' => eval (islandGrid k') f) k - eval (islandGrid k) f) -
        islandOverlapGen p M θ₁ θ₂ ν f (islandGrid k)| ≤ C / (N : ℝ) := by
  obtain ⟨C1, hC1, ht1⟩ := mvPoly_taylor1_unitCube f
  obtain ⟨C3, hC3, ht3⟩ := mvPoly_taylor3_unitCube f
  have hLip2 : ∀ i : Fin d, ∃ L ≥ 0, ∀ x ∈ unitCube (Fin d), ∀ y ∈ unitCube (Fin d),
      |eval y (pderiv i (pderiv i f)) - eval x (pderiv i (pderiv i f))| ≤
        L * ∑ j, |y j - x j| := fun i => mvPoly_lipschitz_unitCube (pderiv i (pderiv i f))
  choose L2 hL20 hL2 using hLip2
  obtain ⟨B1, hB1def⟩ : ∃ B1 : ℝ, B1 = ∑ i : Fin d, mvPolyCoeffNorm (pderiv i f) := ⟨_, rfl⟩
  obtain ⟨B2, hB2def⟩ : ∃ B2 : ℝ, B2 = ∑ i : Fin d, mvPolyCoeffNorm (pderiv i (pderiv i f)) :=
    ⟨_, rfl⟩
  obtain ⟨B3, hB3def⟩ : ∃ B3 : ℝ, B3 = ∑ i : Fin d, ∑ j : Fin d, ∑ l : Fin d,
      mvPolyCoeffNorm (pderiv l (pderiv j (pderiv i f))) := ⟨_, rfl⟩
  obtain ⟨L2max, hL2maxdef⟩ : ∃ L2max : ℝ, L2max = ∑ i : Fin d, L2 i := ⟨_, rfl⟩
  obtain ⟨Dmax, hDmaxdef⟩ : ∃ Dmax : ℝ, Dmax = M + θ₁ / 2 + θ₂ / 2 := ⟨_, rfl⟩
  obtain ⟨Kdrift, hKdriftdef⟩ : ∃ Kdrift : ℝ, Kdrift = M * (θ₁ + θ₂) / 2 := ⟨_, rfl⟩
  obtain ⟨Kstep, hKstepdef⟩ : ∃ Kstep : ℝ, Kstep = Dmax + Kdrift := ⟨_, rfl⟩
  have hB1 : 0 ≤ B1 := hB1def ▸ Finset.sum_nonneg fun _ _ => mvPolyCoeffNorm_nonneg _
  have hB2 : 0 ≤ B2 := hB2def ▸ Finset.sum_nonneg fun _ _ => mvPolyCoeffNorm_nonneg _
  have hB3 : 0 ≤ B3 := hB3def ▸ Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => mvPolyCoeffNorm_nonneg _
  have hL2max : 0 ≤ L2max := hL2maxdef ▸ Finset.sum_nonneg fun i _ => hL20 i
  have hDmax : 0 ≤ Dmax := by rw [hDmaxdef]; positivity
  have hKdrift : 0 ≤ Kdrift := by rw [hKdriftdef]; positivity
  have hKstep : 0 ≤ Kstep := by rw [hKstepdef]; positivity
  let C : ℝ :=
    10 * (d : ℝ) * C3 +
    (1 / 3) * B3 +
    (1 / 8) * B2 +
    (1 / 2) * (B2 * Kstep + (1 / 4) * L2max * (d : ℝ) * Kstep) +
    C1 * (d : ℝ) * Kstep ^ 2 +
    B1 * Kdrift
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  let N₀ : ℕ := max 1 (max ⌈M⌉₊ (max ⌈θ₁ / 2⌉₊ ⌈θ₂ / 2⌉₊))
  filter_upwards [eventually_ge_atTop N₀] with N hN k
  have hN1 : 1 ≤ N := le_trans (le_max_left _ _) hN
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hN0 : (N : ℝ) ≠ 0 := hNpos.ne'
  have hN1r : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hNM : M ≤ (N : ℝ) := (Nat.le_ceil M).trans (by
    exact_mod_cast le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN)
  have hNθ₁ : θ₁ ≤ 2 * (N : ℝ) := by
    have h1 : θ₁ / 2 ≤ (N : ℝ) := (Nat.le_ceil (θ₁ / 2)).trans (by
      exact_mod_cast le_trans
        (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hN)
    linarith
  have hNθ₂ : θ₂ ≤ 2 * (N : ℝ) := by
    have h2 : θ₂ / 2 ≤ (N : ℝ) := (Nat.le_ceil (θ₂ / 2)).trans (by
      exact_mod_cast le_trans
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hN)
    linarith
  let ch := islandOverlapWFChain p M θ₁ θ₂ hp0 hp1 ν N
  let x : Fin d → ℝ := islandGrid k
  let q : Fin d → ℝ := islandProb M θ₁ θ₂ N x
  let μ : Fin d → ℝ := islandOverlapMean p M θ₁ θ₂ N x
  have hx : x ∈ unitCube (Fin d) := islandGrid_mem_unitCube hν hN1 k
  have hq : q ∈ unitCube (Fin d) := fun i => islandProb_mem_Icc M θ₁ θ₂ N x i
  have hμ : μ ∈ unitCube (Fin d) := fun i => by
    dsimp only [μ, islandOverlapMean]
    exact ⟨add_nonneg (mul_nonneg hp0 (hx i).1) (mul_nonneg (by linarith) (hq i).1),
      by nlinarith [(hx i).2, (hq i).2]⟩
  have hq_raw : ∀ i, q i = islandRawProb M θ₁ θ₂ N x i :=
    fun i => islandProb_eq_raw hd hM hθ₁ hθ₂ hN1 hNM hNθ₁ hNθ₂ hx i
  have hxm_diff : ∀ i, |demeMean x - x i| ≤ 1 := by
    intro i
    have hxb := demeMean_mem_Icc hd hx
    exact abs_le.mpr ⟨by linarith [(hx i).2], by linarith [(hx i).1]⟩
  have hdrift_le : ∀ i, |islandDrift M θ₁ θ₂ x i| ≤ Dmax := by
    intro i
    rw [hDmaxdef]; dsimp only [islandDrift]
    have h1 : |M * (demeMean x - x i)| ≤ M := by
      rw [abs_mul, abs_of_nonneg hM]; exact mul_le_of_le_one_right hM (hxm_diff i)
    have h2 : |(θ₁ / 2) * (1 - x i)| ≤ θ₁ / 2 := by
      rw [abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg (by linarith [(hx i).2])]
      exact mul_le_of_le_one_right (by positivity) (by linarith [(hx i).1])
    have h3 : |(θ₂ / 2) * x i| ≤ θ₂ / 2 := by
      rw [abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg (hx i).1]
      exact mul_le_of_le_one_right (by positivity) (hx i).2
    have ht := abs_sub (M * (demeMean x - x i) + θ₁ / 2 * (1 - x i)) (θ₂ / 2 * x i)
    linarith [abs_add_le (M * (demeMean x - x i)) (θ₁ / 2 * (1 - x i))]
  have hqx_err : ∀ i, |(N : ℝ) * (q i - x i) - islandDrift M θ₁ θ₂ x i| ≤ Kdrift / (N : ℝ) := by
    intro i
    rw [hq_raw i, islandRawProb_sub_eq M θ₁ θ₂ hN1 x i]
    have hid : (N : ℝ) * (islandDrift M θ₁ θ₂ x i / (N : ℝ) -
        M * (θ₁ + θ₂) * (demeMean x - x i) / (2 * (N : ℝ) ^ 2)) -
        islandDrift M θ₁ θ₂ x i = -(Kdrift * (demeMean x - x i) / (N : ℝ)) := by
      rw [hKdriftdef]; field_simp; ring
    rw [hid, abs_neg, abs_div, abs_of_nonneg hNpos.le, abs_mul, abs_of_nonneg hKdrift]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_right hKdrift (hxm_diff i)) hNpos.le
  have hqx_le : ∀ i, |q i - x i| ≤ Kstep / (N : ℝ) := by
    intro i
    have htri := abs_sub_abs_le_abs_sub ((N : ℝ) * (q i - x i)) (islandDrift M θ₁ θ₂ x i)
    have h3 : Kdrift / (N : ℝ) ≤ Kdrift := div_le_self hKdrift hN1r
    rw [abs_mul, abs_of_nonneg hNpos.le] at htri
    exact (le_div_iff₀' hNpos).mpr (by rw [hKstepdef]; linarith [hqx_err i, hdrift_le i])
  have hμx_eq : ∀ i, μ i - x i = (1 - p) * (q i - x i) := fun i => by
    dsimp only [μ, islandOverlapMean, q]; ring
  have hμx_le : ∀ i, |μ i - x i| ≤ Kstep / (N : ℝ) := by
    intro i
    rw [hμx_eq i, abs_mul, abs_of_nonneg (by linarith)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith)).trans (hqx_le i)
  have hμx_err : ∀ i,
      |(N : ℝ) * (μ i - x i) - (1 - p) * islandDrift M θ₁ θ₂ x i| ≤ Kdrift / (N : ℝ) := by
    intro i
    have hfac : (N : ℝ) * (μ i - x i) - (1 - p) * islandDrift M θ₁ θ₂ x i =
        (1 - p) * ((N : ℝ) * (q i - x i) - islandDrift M θ₁ θ₂ x i) := by
      rw [hμx_eq i]; ring
    rw [hfac, abs_mul, abs_of_nonneg (by linarith)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith)).trans (hqx_err i)
  let R3 : IslandState d ν N → ℝ := fun k' =>
    eval (islandGrid k') f - eval μ f -
      ∑ i, (islandGrid k' i - μ i) * eval μ (pderiv i f) -
      (1 / 2) * ∑ i, ∑ j, (islandGrid k' i - μ i) * (islandGrid k' j - μ j) *
        eval μ (pderiv j (pderiv i f)) -
      (1 / 6) * ∑ i, ∑ j, ∑ l, (islandGrid k' i - μ i) * (islandGrid k' j - μ j) *
        (islandGrid k' l - μ l) * eval μ (pderiv l (pderiv j (pderiv i f)))
  have hER3 : |ch.expect R3 k| ≤ 10 * (d : ℝ) * C3 / (N : ℝ) ^ 2 := by
    have hpt : ∀ k', |R3 k'| ≤ C3 * ∑ i : Fin d, (islandGrid k' i - μ i) ^ 4 := fun k' =>
      ht3 μ hμ (islandGrid k') (islandGrid_mem_unitCube hν hN1 k')
    calc |ch.expect R3 k|
        ≤ ∑ k', ch.P k k' * |R3 k'| := by
          rw [ch.expect_apply]
          refine (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k' _ => ?_)
          rw [abs_mul, abs_of_nonneg (ch.nonneg k k')]
      _ ≤ ∑ k', ch.P k k' * (C3 * ∑ i : Fin d, (islandGrid k' i - μ i) ^ 4) :=
          Finset.sum_le_sum fun k' _ => mul_le_mul_of_nonneg_left (hpt k') (ch.nonneg k k')
      _ = C3 * ∑ i : Fin d, ch.expect (fun k' => (islandGrid k' i - μ i) ^ 4) k := by
          simp only [ch.expect_apply, mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k' _ => by ring
      _ ≤ C3 * ∑ _i : Fin d, (10 / (N : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun i _ =>
              islandOverlapWF_expect_centered_four_le hp0 hp1 M θ₁ θ₂ hν hN1 k i) hC3
      _ = 10 * (d : ℝ) * C3 / (N : ℝ) ^ 2 := by
          simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  let vDiag : Fin d → ℝ := fun i => ch.expect (fun k' => (islandGrid k' i - μ i) ^ 2) k
  have hE_decomp : ch.expect (fun k' => eval (islandGrid k') f) k - eval μ f =
      (1 / 2) * ∑ i : Fin d, vDiag i * eval μ (pderiv i (pderiv i f)) +
        (1 / 6) * ∑ i : Fin d, ∑ j : Fin d, ∑ l : Fin d,
          ch.expect (fun k' => (islandGrid k' i - μ i) * (islandGrid k' j - μ j) *
            (islandGrid k' l - μ l)) k * eval μ (pderiv l (pderiv j (pderiv i f))) +
        ch.expect R3 k := by
    have hE1 : ∑ i : Fin d, ch.expect (fun k' => (islandGrid k' i - μ i) * eval μ (pderiv i f)) k =
        0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      have hs : ch.expect (fun k' => (islandGrid k' i - μ i) * eval μ (pderiv i f)) k =
          ch.expect (fun k' => islandGrid k' i - μ i) k * eval μ (pderiv i f) := by
        simp only [ch.expect_apply, sum_mul]
        exact Finset.sum_congr rfl fun k' _ => by ring
      rw [hs, islandOverlapWF_expect_centered_one hp0 hp1 M θ₁ θ₂ hν hN1 k i, zero_mul]
    have hE2 : ∑ i : Fin d, ∑ j : Fin d,
        ch.expect (fun k' => (islandGrid k' i - μ i) * (islandGrid k' j - μ j) *
          eval μ (pderiv j (pderiv i f))) k =
        ∑ i : Fin d, vDiag i * eval μ (pderiv i (pderiv i f)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single i]
      · simp only [vDiag, ch.expect_apply, sum_mul]
        exact Finset.sum_congr rfl fun k' _ => by ring
      · intro j _ hji
        have hs : ch.expect (fun k' => (islandGrid k' i - μ i) * (islandGrid k' j - μ j) *
            eval μ (pderiv j (pderiv i f))) k =
            ch.expect (fun k' => (islandGrid k' i - μ i) * (islandGrid k' j - μ j)) k *
              eval μ (pderiv j (pderiv i f)) := by
          simp only [ch.expect_apply, sum_mul]
          exact Finset.sum_congr rfl fun k' _ => by ring
        rw [hs, islandOverlapWF_expect_centered_two_offdiag hp0 hp1 M θ₁ θ₂ hν hN1 k (Ne.symm hji),
          zero_mul]
      · simp
    have hE3 : ∀ i j l, ch.expect (fun k' => (islandGrid k' i - μ i) * (islandGrid k' j - μ j) *
        (islandGrid k' l - μ l) * eval μ (pderiv l (pderiv j (pderiv i f)))) k =
        ch.expect (fun k' => (islandGrid k' i - μ i) * (islandGrid k' j - μ j) *
          (islandGrid k' l - μ l)) k * eval μ (pderiv l (pderiv j (pderiv i f))) := by
      intro i j l
      simp only [ch.expect_apply, sum_mul]
      exact Finset.sum_congr rfl fun k' _ => by ring
    have hR3_eq : ch.expect R3 k =
        ch.expect (fun k' => eval (islandGrid k') f) k - eval μ f -
          (∑ i : Fin d, ch.expect (fun k' => (islandGrid k' i - μ i) * eval μ (pderiv i f)) k) -
          (1 / 2) * (∑ i : Fin d, ∑ j : Fin d,
            ch.expect (fun k' => (islandGrid k' i - μ i) * (islandGrid k' j - μ j) *
              eval μ (pderiv j (pderiv i f))) k) -
          (1 / 6) * (∑ i : Fin d, ∑ j : Fin d, ∑ l : Fin d,
            ch.expect (fun k' => (islandGrid k' i - μ i) * (islandGrid k' j - μ j) *
              (islandGrid k' l - μ l) * eval μ (pderiv l (pderiv j (pderiv i f)))) k) := by
      have hsub4 : ∀ a b : IslandState d ν N → ℝ,
          ch.expect (fun k' => a k' - b k') k = ch.expect a k - ch.expect b k := fun a b =>
        congrFun (ch.expect_sub_fun a b) k
      dsimp only [R3]
      rw [hsub4, hsub4, hsub4, hsub4, congrFun (ch.expect_const (eval μ f)) k,
        finChain_expect_sum ch univ,
        finChain_expect_const_mul ch (1 / 2), finChain_expect_sum ch univ,
        finChain_expect_const_mul ch (1 / 6), finChain_expect_sum ch univ]
      simp_rw [finChain_expect_sum ch univ]
    rw [hE1, hE2] at hR3_eq
    simp_rw [hE3] at hR3_eq
    linarith
  have hT3 : |(N : ℝ) * ((1 / 6) * ∑ i : Fin d, ∑ j : Fin d, ∑ l : Fin d,
      ch.expect (fun k' => (islandGrid k' i - μ i) * (islandGrid k' j - μ j) *
        (islandGrid k' l - μ l)) k * eval μ (pderiv l (pderiv j (pderiv i f))))| ≤
      (1 / 3) * B3 / (N : ℝ) := by
    rw [abs_mul, abs_of_nonneg hNpos.le, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 6)]
    have hsum : |∑ i : Fin d, ∑ j : Fin d, ∑ l : Fin d,
        ch.expect (fun k' => (islandGrid k' i - μ i) * (islandGrid k' j - μ j) *
          (islandGrid k' l - μ l)) k * eval μ (pderiv l (pderiv j (pderiv i f)))| ≤
        (2 / (N : ℝ) ^ 2) * B3 := by
      calc _ ≤ ∑ i, ∑ j, ∑ l,
            |ch.expect (fun k' => (islandGrid k' i - μ i) * (islandGrid k' j - μ j) *
              (islandGrid k' l - μ l)) k * eval μ (pderiv l (pderiv j (pderiv i f)))| := by
            refine (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
            exact (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ =>
              abs_sum_le_sum_abs _ _)
        _ ≤ ∑ i, ∑ j, ∑ l, (2 / (N : ℝ) ^ 2) *
              mvPolyCoeffNorm (pderiv l (pderiv j (pderiv i f))) := by
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
              Finset.sum_le_sum fun l _ => ?_
            rw [abs_mul]
            exact mul_le_mul
              (islandOverlapWF_expect_centered_three_abs_le hp0 hp1 M θ₁ θ₂ hν hN1 k i j l)
              (abs_eval_le_mvPolyCoeffNorm _ hμ) (abs_nonneg _) (by positivity)
        _ = (2 / (N : ℝ) ^ 2) * B3 := by simp only [← mul_sum, hB3def]
    calc (N : ℝ) * ((1 / 6) * _)
        ≤ (N : ℝ) * ((1 / 6) * ((2 / (N : ℝ) ^ 2) * B3)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum (by positivity)) hNpos.le
      _ = (1 / 3) * B3 / (N : ℝ) := by field_simp; ring
  have hT2a : |(N : ℝ) * ((1 / 2) * ∑ i : Fin d, vDiag i * eval μ (pderiv i (pderiv i f))) -
      (N : ℝ) * ((1 / 2) * ∑ i : Fin d,
        ((1 - p) ^ 2 * q i * (1 - q i) / ((ν i * N : ℕ) : ℝ)) *
          eval μ (pderiv i (pderiv i f)))| ≤ (1 / 8) * B2 / (N : ℝ) := by
    have heq : (N : ℝ) * ((1 / 2) * ∑ i : Fin d, vDiag i * eval μ (pderiv i (pderiv i f))) -
        (N : ℝ) * ((1 / 2) * ∑ i : Fin d,
          ((1 - p) ^ 2 * q i * (1 - q i) / ((ν i * N : ℕ) : ℝ)) *
            eval μ (pderiv i (pderiv i f))) =
        ((N : ℝ) / 2) * ∑ i : Fin d,
          (vDiag i - (1 - p) ^ 2 * q i * (1 - q i) / ((ν i * N : ℕ) : ℝ)) *
            eval μ (pderiv i (pderiv i f)) := by
      rw [mul_sum, mul_sum, mul_sum, mul_sum, mul_sum, ← sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [heq, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (N : ℝ) / 2)]
    have hsum : |∑ i : Fin d,
        (vDiag i - (1 - p) ^ 2 * q i * (1 - q i) / ((ν i * N : ℕ) : ℝ)) *
          eval μ (pderiv i (pderiv i f))| ≤ (1 / (4 * (N : ℝ) ^ 2)) * B2 := by
      calc _ ≤ ∑ i : Fin d,
            |(vDiag i - (1 - p) ^ 2 * q i * (1 - q i) / ((ν i * N : ℕ) : ℝ)) *
              eval μ (pderiv i (pderiv i f))| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin d, (1 / (4 * (N : ℝ) ^ 2)) * mvPolyCoeffNorm (pderiv i (pderiv i f)) := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [abs_mul]
            have herr := islandOverlapWF_expect_centered_two_diag_err hp0 hp1 M θ₁ θ₂ hν hN1 k i
            have hν1 : (1 : ℝ) ≤ (ν i : ℝ) := by exact_mod_cast hν i
            have hden : 4 * (N : ℝ) ^ 2 ≤ 4 * ((ν i * N : ℕ) : ℝ) ^ 2 := by
              push_cast; have hsq := pow_le_pow_left₀ hNpos.le (show (N : ℝ) ≤ (ν i : ℝ) * N by
                nlinarith) 2; linarith
            have herr' := herr.trans (div_le_div_of_nonneg_left zero_le_one (by positivity) hden)
            exact mul_le_mul herr' (abs_eval_le_mvPolyCoeffNorm _ hμ) (abs_nonneg _) (by positivity)
        _ = (1 / (4 * (N : ℝ) ^ 2)) * B2 := by rw [← mul_sum, hB2def]
    calc ((N : ℝ) / 2) * _ ≤ ((N : ℝ) / 2) * ((1 / (4 * (N : ℝ) ^ 2)) * B2) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = (1 / 8) * B2 / (N : ℝ) := by field_simp; ring
  have hT2b : |(N : ℝ) * ((1 / 2) * ∑ i : Fin d,
      ((1 - p) ^ 2 * q i * (1 - q i) / ((ν i * N : ℕ) : ℝ)) * eval μ (pderiv i (pderiv i f))) -
      ∑ i : Fin d, ((1 - p) ^ 2 * x i * (1 - x i) / (2 * (ν i : ℝ))) *
        eval x (pderiv i (pderiv i f))| ≤
      (1 / 2) * (B2 * Kstep + (1 / 4) * L2max * (d : ℝ) * Kstep) / (N : ℝ) := by
    have heq : (N : ℝ) * ((1 / 2) * ∑ i : Fin d,
        ((1 - p) ^ 2 * q i * (1 - q i) / ((ν i * N : ℕ) : ℝ)) * eval μ (pderiv i (pderiv i f))) -
        ∑ i : Fin d, ((1 - p) ^ 2 * x i * (1 - x i) / (2 * (ν i : ℝ))) *
          eval x (pderiv i (pderiv i f)) =
        (1 / 2) * ∑ i : Fin d, ((1 - p) ^ 2 / (ν i : ℝ)) *
          ((q i * (1 - q i) - x i * (1 - x i)) * eval μ (pderiv i (pderiv i f)) +
            x i * (1 - x i) *
              (eval μ (pderiv i (pderiv i f)) - eval x (pderiv i (pderiv i f)))) := by
      rw [mul_sum, mul_sum, mul_sum, ← sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hν0 : (ν i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hν i).ne'
      push_cast; field_simp; ring
    rw [heq, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have hsum_le : |∑ i : Fin d, ((1 - p) ^ 2 / (ν i : ℝ)) *
        ((q i * (1 - q i) - x i * (1 - x i)) * eval μ (pderiv i (pderiv i f)) +
          x i * (1 - x i) *
            (eval μ (pderiv i (pderiv i f)) - eval x (pderiv i (pderiv i f))))| ≤
        (B2 * Kstep + (1 / 4) * L2max * (d : ℝ) * Kstep) / (N : ℝ) := by
      calc _ ≤ ∑ i : Fin d, |((1 - p) ^ 2 / (ν i : ℝ)) *
            ((q i * (1 - q i) - x i * (1 - x i)) * eval μ (pderiv i (pderiv i f)) +
              x i * (1 - x i) *
                (eval μ (pderiv i (pderiv i f)) - eval x (pderiv i (pderiv i f))))| :=
            abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin d, (mvPolyCoeffNorm (pderiv i (pderiv i f)) * (Kstep / (N : ℝ)) +
              (1 / 4) * L2 i * ((d : ℝ) * (Kstep / (N : ℝ)))) := by
            refine Finset.sum_le_sum fun i _ => ?_
            have hfac1 : (1 - p) ^ 2 / (ν i : ℝ) ≤ 1 := by
              have h1p : (1 - p) ^ 2 ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
              have hν1 : (1 : ℝ) ≤ (ν i : ℝ) := by exact_mod_cast hν i
              exact (div_le_one (by positivity)).mpr (h1p.trans hν1)
            rw [abs_mul, abs_of_nonneg (by positivity)]
            refine (mul_le_of_le_one_left (abs_nonneg _) hfac1).trans ?_
            refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
            · rw [abs_mul]
              have hqdiff : |q i * (1 - q i) - x i * (1 - x i)| ≤ |q i - x i| := by
                have hf : q i * (1 - q i) - x i * (1 - x i) = (1 - q i - x i) * (q i - x i) := by
                  ring
                rw [hf, abs_mul]
                exact mul_le_of_le_one_left (abs_nonneg _)
                  (abs_le.mpr ⟨by linarith [(hq i).2, (hx i).2], by linarith [(hq i).1, (hx i).1]⟩)
              calc _ ≤ (Kstep / (N : ℝ)) * mvPolyCoeffNorm (pderiv i (pderiv i f)) :=
                    mul_le_mul (hqdiff.trans (hqx_le i)) (abs_eval_le_mvPolyCoeffNorm _ hμ)
                      (abs_nonneg _) (by positivity)
                _ = mvPolyCoeffNorm (pderiv i (pderiv i f)) * (Kstep / (N : ℝ)) := mul_comm _ _
            · rw [abs_mul]
              have hxprod0 : 0 ≤ x i * (1 - x i) := mul_nonneg (hx i).1 (by linarith [(hx i).2])
              have hxprod4 : x i * (1 - x i) ≤ 1 / 4 := by nlinarith [sq_nonneg (x i - 1 / 2)]
              rw [abs_of_nonneg hxprod0]
              have hsumμx : ∑ j : Fin d, |μ j - x j| ≤ (d : ℝ) * (Kstep / (N : ℝ)) := by
                calc ∑ j : Fin d, |μ j - x j| ≤ ∑ _j : Fin d, (Kstep / (N : ℝ)) :=
                      Finset.sum_le_sum fun j _ => hμx_le j
                  _ = (d : ℝ) * (Kstep / (N : ℝ)) := by simp
              have hlip : |eval μ (pderiv i (pderiv i f)) - eval x (pderiv i (pderiv i f))| ≤
                  L2 i * ((d : ℝ) * (Kstep / (N : ℝ))) :=
                (hL2 i x hx μ hμ).trans (mul_le_mul_of_nonneg_left hsumμx (hL20 i))
              calc _ ≤ (1 / 4) * (L2 i * ((d : ℝ) * (Kstep / (N : ℝ)))) :=
                    mul_le_mul hxprod4 hlip (abs_nonneg _) (by positivity)
                _ = (1 / 4) * L2 i * ((d : ℝ) * (Kstep / (N : ℝ))) := by ring
        _ = (B2 * Kstep + (1 / 4) * L2max * (d : ℝ) * Kstep) / (N : ℝ) := by
            simp only [sum_add_distrib, ← sum_mul, ← mul_sum, hB2def, hL2maxdef]; ring
    calc (1 / 2) * _ ≤ (1 / 2) * ((B2 * Kstep + (1 / 4) * L2max * (d : ℝ) * Kstep) / (N : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = (1 / 2) * (B2 * Kstep + (1 / 4) * L2max * (d : ℝ) * Kstep) / (N : ℝ) := by ring
  have hT1 : |(N : ℝ) * (eval μ f - eval x f) -
      ∑ i : Fin d, (1 - p) * islandDrift M θ₁ θ₂ x i * eval x (pderiv i f)| ≤
      (C1 * (d : ℝ) * Kstep ^ 2 + B1 * Kdrift) / (N : ℝ) := by
    have hsplit : (N : ℝ) * (eval μ f - eval x f) -
        ∑ i : Fin d, (1 - p) * islandDrift M θ₁ θ₂ x i * eval x (pderiv i f) =
        (N : ℝ) * (eval μ f - eval x f - ∑ i : Fin d, (μ i - x i) * eval x (pderiv i f)) +
          ∑ i : Fin d, ((N : ℝ) * (μ i - x i) - (1 - p) * islandDrift M θ₁ θ₂ x i) *
            eval x (pderiv i f) := by
      have hsum_eq : ∑ i : Fin d,
            ((N : ℝ) * (μ i - x i) - (1 - p) * islandDrift M θ₁ θ₂ x i) * eval x (pderiv i f) =
          (N : ℝ) * (∑ i : Fin d, (μ i - x i) * eval x (pderiv i f)) -
            ∑ i : Fin d, (1 - p) * islandDrift M θ₁ θ₂ x i * eval x (pderiv i f) := by
        rw [mul_sum, ← sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [hsum_eq]; ring
    rw [hsplit]
    refine (abs_add_le _ _).trans ?_
    have ha : |(N : ℝ) * (eval μ f - eval x f -
        ∑ i : Fin d, (μ i - x i) * eval x (pderiv i f))| ≤ C1 * (d : ℝ) * Kstep ^ 2 / (N : ℝ) := by
      rw [abs_mul, abs_of_nonneg hNpos.le]
      have hsqsum : ∑ i : Fin d, (μ i - x i) ^ 2 ≤ (d : ℝ) * (Kstep / (N : ℝ)) ^ 2 := by
        calc ∑ i : Fin d, (μ i - x i) ^ 2 ≤ ∑ _i : Fin d, (Kstep / (N : ℝ)) ^ 2 := by
              refine Finset.sum_le_sum fun i _ => ?_
              rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hμx_le i) 2
          _ = (d : ℝ) * (Kstep / (N : ℝ)) ^ 2 := by simp
      calc (N : ℝ) * |eval μ f - eval x f - ∑ i : Fin d, (μ i - x i) * eval x (pderiv i f)|
          ≤ (N : ℝ) * (C1 * ∑ i : Fin d, (μ i - x i) ^ 2) :=
            mul_le_mul_of_nonneg_left (ht1 x hx μ hμ) hNpos.le
        _ ≤ (N : ℝ) * (C1 * ((d : ℝ) * (Kstep / (N : ℝ)) ^ 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsqsum hC1) hNpos.le
        _ = C1 * (d : ℝ) * Kstep ^ 2 / (N : ℝ) := by field_simp
    have hb : |∑ i : Fin d, ((N : ℝ) * (μ i - x i) - (1 - p) * islandDrift M θ₁ θ₂ x i) *
        eval x (pderiv i f)| ≤ B1 * Kdrift / (N : ℝ) := by
      calc _ ≤ ∑ i : Fin d, |((N : ℝ) * (μ i - x i) - (1 - p) * islandDrift M θ₁ θ₂ x i) *
            eval x (pderiv i f)| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin d, (Kdrift / (N : ℝ)) * mvPolyCoeffNorm (pderiv i f) := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [abs_mul]
            exact mul_le_mul (hμx_err i) (abs_eval_le_mvPolyCoeffNorm _ hx)
              (abs_nonneg _) (by positivity)
        _ = B1 * Kdrift / (N : ℝ) := by rw [← mul_sum, ← hB1def]; ring
    calc _ ≤ C1 * (d : ℝ) * Kstep ^ 2 / (N : ℝ) + B1 * Kdrift / (N : ℝ) := add_le_add ha hb
      _ = (C1 * (d : ℝ) * Kstep ^ 2 + B1 * Kdrift) / (N : ℝ) := by ring
  have hTR3 : |(N : ℝ) * ch.expect R3 k| ≤ 10 * (d : ℝ) * C3 / (N : ℝ) := by
    rw [abs_mul, abs_of_nonneg hNpos.le]
    calc (N : ℝ) * |ch.expect R3 k| ≤ (N : ℝ) * (10 * (d : ℝ) * C3 / (N : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hER3 hNpos.le
      _ = 10 * (d : ℝ) * C3 / (N : ℝ) := by field_simp
  let term1 := (N : ℝ) * (eval μ f - eval x f) -
    ∑ i : Fin d, (1 - p) * islandDrift M θ₁ θ₂ x i * eval x (pderiv i f)
  let term2a := (N : ℝ) * ((1 / 2) * ∑ i : Fin d, vDiag i * eval μ (pderiv i (pderiv i f))) -
    (N : ℝ) * ((1 / 2) * ∑ i : Fin d,
      ((1 - p) ^ 2 * q i * (1 - q i) / ((ν i * N : ℕ) : ℝ)) * eval μ (pderiv i (pderiv i f)))
  let term2b := (N : ℝ) * ((1 / 2) * ∑ i : Fin d,
      ((1 - p) ^ 2 * q i * (1 - q i) / ((ν i * N : ℕ) : ℝ)) * eval μ (pderiv i (pderiv i f))) -
    ∑ i : Fin d, ((1 - p) ^ 2 * x i * (1 - x i) / (2 * (ν i : ℝ))) *
      eval x (pderiv i (pderiv i f))
  let term3 := (N : ℝ) * ((1 / 6) * ∑ i : Fin d, ∑ j : Fin d, ∑ l : Fin d,
    ch.expect (fun k' => (islandGrid k' i - μ i) * (islandGrid k' j - μ j) *
      (islandGrid k' l - μ l)) k * eval μ (pderiv l (pderiv j (pderiv i f))))
  let term4 := (N : ℝ) * ch.expect R3 k
  have htotal : (N : ℝ) * (ch.expect (fun k' => eval (islandGrid k') f) k - eval x f) -
      islandOverlapGen p M θ₁ θ₂ ν f x =
      term1 + term2a + term2b + term3 + term4 := by
    have h1 : ch.expect (fun k' => eval (islandGrid k') f) k - eval x f =
        (ch.expect (fun k' => eval (islandGrid k') f) k - eval μ f) + (eval μ f - eval x f) := by
      ring
    rw [h1, hE_decomp]
    dsimp only [islandOverlapGen, term1, term2a, term2b, term3, term4]
    ring
  change |(N : ℝ) * (ch.expect (fun k' => eval (islandGrid k') f) k - eval x f) -
      islandOverlapGen p M θ₁ θ₂ ν f x| ≤ C / (N : ℝ)
  rw [htotal]
  have ha1 := abs_add_le (term1 + term2a + term2b + term3) term4
  have ha2 := abs_add_le (term1 + term2a + term2b) term3
  have ha3 := abs_add_le (term1 + term2a) term2b
  have ha4 := abs_add_le term1 term2a
  have hCeq : C / (N : ℝ) =
      (C1 * (d : ℝ) * Kstep ^ 2 + B1 * Kdrift) / (N : ℝ) +
      (1 / 8) * B2 / (N : ℝ) +
      (1 / 2) * (B2 * Kstep + (1 / 4) * L2max * (d : ℝ) * Kstep) / (N : ℝ) +
      (1 / 3) * B3 / (N : ℝ) +
      10 * (d : ℝ) * C3 / (N : ℝ) := by dsimp [C]; ring
  linarith

/-- Source: ewens2004, ch. 4; nagylaki1992, ch. 6; ethier_kurtz1986, ch. 4. -/
theorem islandOverlapWF_generatorLimit {d : ℕ} (hd : 0 < d) {p M θ₁ θ₂ : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p < 1) (hM : 0 ≤ M) (hθ₁ : 0 ≤ θ₁) (hθ₂ : 0 ≤ θ₂)
    {ν : Fin d → ℕ} (hν : ∀ i, 0 < ν i) :
    GeneratorLimit (islandOverlapWFChain p M θ₁ θ₂ hp0 hp1 ν)
      (fun N => (N : ℝ)) (fun _ => islandGrid)
      (islandOverlapGenFn p M θ₁ θ₂ ν) (mvPolyFunctions (Fin d)) := by
  refine GeneratorLimit.of_bound fun g hg => ?_
  rcases hg with ⟨f, rfl⟩
  obtain ⟨C, _, hbound⟩ := islandOverlapWF_generatorError_le hd hp0 hp1 hM hθ₁ hθ₂ hν f
  refine ⟨fun N => C / (N : ℝ), tendsto_const_div_atTop_nhds_zero_nat C, ?_⟩
  filter_upwards [hbound] with N hN k
  simpa only [generatorError, Function.comp_def, islandOverlapGenFn_eval] using hN k

/-- Source: ewens2004, ch. 4; nagylaki1992, ch. 6; ethier_kurtz1986, ch. 4. -/
theorem islandOverlapWF_martingale_problem_error_le {d : ℕ} (hd : 0 < d) {p M θ₁ θ₂ : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p < 1) (hM : 0 ≤ M) (hθ₁ : 0 ≤ θ₁) (hθ₂ : 0 ≤ θ₂)
    {ν : Fin d → ℕ} (hν : ∀ i, 0 < ν i) (f : MvPolynomial (Fin d) ℝ) :
    ∃ C ≥ 0, ∀ᶠ N in atTop, ∀ (m : ℕ) (k : IslandState d ν N),
      |(islandOverlapWFChain p M θ₁ θ₂ hp0 hp1 ν N).expectN m
          (fun k' => eval (islandGrid k') f) k -
        eval (islandGrid k) f -
        (1 / (N : ℝ)) * ∑ r ∈ Finset.range m,
          (islandOverlapWFChain p M θ₁ θ₂ hp0 hp1 ν N).expectN r
            (fun k' => islandOverlapGen p M θ₁ θ₂ ν f (islandGrid k')) k| ≤
        (m : ℝ) / (N : ℝ) ^ 2 * C := by
  obtain ⟨C, hC, hbound⟩ := islandOverlapWF_generatorError_le hd hp0 hp1 hM hθ₁ hθ₂ hν f
  refine ⟨C, hC, ?_⟩
  filter_upwards [hbound, eventually_ge_atTop 1] with N hN hN1 m k
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hmp := finChain_martingale_problem_error_le (islandOverlapWFChain p M θ₁ θ₂ hp0 hp1 ν N)
    hNpos islandGrid (fun x => eval x f) (islandOverlapGen p M θ₁ θ₂ ν f) hN m k
  have hrhs : (m : ℝ) / (N : ℝ) * (C / (N : ℝ)) = (m : ℝ) / (N : ℝ) ^ 2 * C := by field_simp
  rwa [hrhs] at hmp

/-- Source: ewens2004, ch. 4; nagylaki1992, ch. 6; ethier_kurtz1986, ch. 4. -/
theorem islandOverlapWF_martingale_problem_tendsto {d : ℕ} (hd : 0 < d) {p M θ₁ θ₂ : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p < 1) (hM : 0 ≤ M) (hθ₁ : 0 ≤ θ₁) (hθ₂ : 0 ≤ θ₂)
    {ν : Fin d → ℕ} (hν : ∀ i, 0 < ν i) (f : MvPolynomial (Fin d) ℝ)
    {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun N : ℕ => ⨆ k : IslandState d ν N,
      |(islandOverlapWFChain p M θ₁ θ₂ hp0 hp1 ν N).expectN ⌊t * (N : ℝ)⌋₊
          (fun k' => eval (islandGrid k') f) k -
        eval (islandGrid k) f -
        (1 / (N : ℝ)) * ∑ r ∈ Finset.range ⌊t * (N : ℝ)⌋₊,
          (islandOverlapWFChain p M θ₁ θ₂ hp0 hp1 ν N).expectN r
            (fun k' => islandOverlapGen p M θ₁ θ₂ ν f (islandGrid k')) k|)
      atTop (𝓝 0) := by
  obtain ⟨C, hC, hbound⟩ :=
    islandOverlapWF_martingale_problem_error_le hd hp0 hp1 hM hθ₁ hθ₂ hν f
  refine squeeze_zero' (Eventually.of_forall fun N => Real.iSup_nonneg fun _ => abs_nonneg _)
    ?_ (tendsto_const_div_atTop_nhds_zero_nat (t * C))
  filter_upwards [hbound, eventually_ge_atTop 1] with N hN hN1
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  refine Real.iSup_le (fun k => (hN ⌊t * (N : ℝ)⌋₊ k).trans ?_) (by positivity)
  have hfl : (⌊t * (N : ℝ)⌋₊ : ℝ) ≤ t * (N : ℝ) := Nat.floor_le (by positivity)
  calc (⌊t * (N : ℝ)⌋₊ : ℝ) / (N : ℝ) ^ 2 * C
      ≤ (t * (N : ℝ)) / (N : ℝ) ^ 2 * C := by gcongr
    _ = t * C / (N : ℝ) := by field_simp

/-- Source: ewens2004, ch. 4; nagylaki1992, ch. 6. -/
theorem islandOverlapDrift_nondegenerate_of_pos {d : ℕ} {p M : ℝ} (hp1 : p < 1) (hM : 0 < M)
    (θ₁ θ₂ : ℝ) (ν : Fin d → ℕ) {x : Fin d → ℝ} (hnc : ∃ i j : Fin d, x i ≠ x j) :
    (∃ i : Fin d, (1 - p) * M * (demeMean x - x i) ≠ 0) ∧
    (∃ i : Fin d, islandOverlapGen p M θ₁ θ₂ ν (X i) x ≠
      islandOverlapGen p 0 θ₁ θ₂ ν (X i) x) := by
  obtain ⟨i, j, hij⟩ := hnc
  have hex : ∃ l : Fin d, demeMean x - x l ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hij ((show x i = demeMean x by linarith [hall i]).trans
      (show x j = demeMean x by linarith [hall j]).symm)
  obtain ⟨l, hl⟩ := hex
  have h1p : 1 - p ≠ 0 := by linarith
  refine ⟨⟨l, mul_ne_zero (mul_ne_zero h1p hM.ne') hl⟩, ⟨l, ?_⟩⟩
  have hgen : ∀ m : ℝ, islandOverlapGen p m θ₁ θ₂ ν (X l) x =
      (1 - p) * islandDrift m θ₁ θ₂ x l := by
    intro m
    dsimp only [islandOverlapGen]
    have h2 : ∑ r : Fin d, ((1 - p) ^ 2 * x r * (1 - x r) / (2 * (ν r : ℝ))) *
        eval x (pderiv r (pderiv r (X l))) = 0 := by
      refine Finset.sum_eq_zero fun r _ => ?_
      by_cases hrl : r = l
      · subst hrl; simp
      · rw [pderiv_X_of_ne (Ne.symm hrl), map_zero, map_zero, mul_zero]
    rw [h2, add_zero, Finset.sum_eq_single l]
    · simp
    · intro r _ hrl; rw [pderiv_X_of_ne (Ne.symm hrl), map_zero, mul_zero]
    · simp
  rw [hgen M, hgen 0]
  intro heq
  have hdiff : (1 - p) * M * (demeMean x - x l) = 0 := by
    dsimp only [islandDrift] at heq; linarith
  exact mul_ne_zero (mul_ne_zero h1p hM.ne') hl hdiff

end IslandOverlap

section IslandOverlapTrue

/-- Source: ewens2004, ch. 4; nagylaki1992, ch. 6. -/
noncomputable def hypergeomRow (n k m s : ℕ) : ℝ :=
  if s ≤ m then
    ((k.choose s : ℝ) * ((n - k).choose (m - s) : ℝ)) / (n.choose m : ℝ)
  else 0

/-- Source: ewens2004, ch. 4. -/
theorem hypergeomRow_nonneg (n k m s : ℕ) : 0 ≤ hypergeomRow n k m s := by
  dsimp only [hypergeomRow]
  split_ifs <;> positivity

private theorem nat_vandermonde {n k m : ℕ} (hk : k ≤ n) :
    ∑ s ∈ range (m + 1), k.choose s * (n - k).choose (m - s) = n.choose m := by
  have h1 := Nat.add_choose_eq k (n - k) m
  rw [Nat.add_sub_of_le hk,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => k.choose i * (n - k).choose j)] at h1
  exact h1.symm

/-- Source: ewens2004, ch. 4. -/
theorem hypergeomRow_sum_one {n k m : ℕ} (hk : k ≤ n) (hm : m ≤ n) :
    ∑ s ∈ range (m + 1), hypergeomRow n k m s = 1 := by
  have hpos : (0 : ℝ) < (n.choose m : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hm)
  have hterm : ∀ s ∈ range (m + 1),
      hypergeomRow n k m s =
        ((k.choose s : ℝ) * ((n - k).choose (m - s) : ℝ)) / (n.choose m : ℝ) := by
    intro s hs
    have hsm : s ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    simp [hypergeomRow, hsm]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]
  have hnum : (∑ s ∈ range (m + 1), (k.choose s : ℝ) * ((n - k).choose (m - s) : ℝ)) =
      (n.choose m : ℝ) := by
    exact_mod_cast nat_vandermonde (n := n) (k := k) (m := m) hk
  rw [hnum, div_self hpos.ne']

private theorem nat_choose_mul_descFactorial {k s r : ℕ} (hr : r ≤ s) (hs : s ≤ k) :
    k.choose s * s.descFactorial r = k.descFactorial r * (k - r).choose (s - r) := by
  have hpos : 0 < (s - r).factorial * (k - s).factorial :=
    Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
  refine Nat.eq_of_mul_eq_mul_right hpos ?_
  have h1 : k.choose s * s.descFactorial r * ((s - r).factorial * (k - s).factorial) =
      k.factorial := by
    calc k.choose s * s.descFactorial r * ((s - r).factorial * (k - s).factorial)
        = k.choose s * ((s - r).factorial * s.descFactorial r) * (k - s).factorial := by ring
      _ = k.choose s * s.factorial * (k - s).factorial := by
          rw [Nat.factorial_mul_descFactorial hr]
      _ = k.factorial := Nat.choose_mul_factorial_mul_factorial hs
  have h2 : k.descFactorial r * (k - r).choose (s - r) *
      ((s - r).factorial * (k - s).factorial) = k.factorial := by
    have hsub : k - s = (k - r) - (s - r) := by omega
    calc k.descFactorial r * (k - r).choose (s - r) * ((s - r).factorial * (k - s).factorial)
        = k.descFactorial r * ((k - r).choose (s - r) * (s - r).factorial *
            ((k - r) - (s - r)).factorial) := by rw [hsub]; ring
      _ = k.descFactorial r * (k - r).factorial := by
          rw [Nat.choose_mul_factorial_mul_factorial (by omega)]
      _ = (k - r).factorial * k.descFactorial r := mul_comm _ _
      _ = k.factorial := Nat.factorial_mul_descFactorial (le_trans hr hs)
  exact h1.trans h2.symm

/-- Source: ewens2004, ch. 4. -/
theorem hypergeom_descFactorial_moment {n k m r : ℕ} (hk : k ≤ n) (hm : m ≤ n) (hr : r ≤ n) :
    ∑ s ∈ range (m + 1), hypergeomRow n k m s * (s.descFactorial r : ℝ) =
      (m.descFactorial r : ℝ) * (k.descFactorial r : ℝ) / (n.descFactorial r : ℝ) := by
  by_cases hmr : m < r
  · have hzero : ∀ s ∈ range (m + 1), hypergeomRow n k m s * (s.descFactorial r : ℝ) = 0 := by
      intro s hs
      have hslt : s < r := lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)) hmr
      simp [Nat.descFactorial_of_lt hslt]
    rw [Finset.sum_eq_zero hzero, Nat.descFactorial_of_lt hmr]
    simp
  · by_cases hkr : k < r
    · have hzero : ∀ s ∈ range (m + 1), hypergeomRow n k m s * (s.descFactorial r : ℝ) = 0 := by
        intro s _
        by_cases hsr : s < r
        · simp [Nat.descFactorial_of_lt hsr]
        · have hks : k < s := by omega
          simp [hypergeomRow, Nat.choose_eq_zero_of_lt hks]
      rw [Finset.sum_eq_zero hzero, Nat.descFactorial_of_lt hkr]
      simp
    · push Not at hmr hkr
      have hterm : ∀ s ∈ range (m + 1),
          hypergeomRow n k m s * (s.descFactorial r : ℝ) =
            ((k.choose s * (n - k).choose (m - s) * s.descFactorial r : ℕ) : ℝ) /
              (n.choose m : ℝ) := by
        intro s hs
        have hsm : s ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
        simp only [hypergeomRow, ite_eq_left hsm, Nat.cast_mul]
        ring
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]
      have hnat : ∑ s ∈ range (m + 1), k.choose s * (n - k).choose (m - s) * s.descFactorial r =
          k.descFactorial r * (n - r).choose (m - r) := by
        have hm1 : m + 1 = r + (m - r + 1) := by omega
        rw [hm1, Finset.sum_range_add]
        have hhead : ∑ s ∈ range r,
            k.choose s * (n - k).choose (m - s) * s.descFactorial r = 0 :=
          Finset.sum_eq_zero fun s hs => by
            simp [Nat.descFactorial_of_lt (Finset.mem_range.mp hs)]
        rw [hhead, zero_add]
        have htail : ∀ t ∈ range (m - r + 1),
            k.choose (r + t) * (n - k).choose (m - (r + t)) * (r + t).descFactorial r =
              k.descFactorial r * ((k - r).choose t * (n - k).choose ((m - r) - t)) := by
          intro t _
          have hsub : m - (r + t) = (m - r) - t := by omega
          rw [hsub]
          by_cases hrtk : r + t ≤ k
          · have hid := nat_choose_mul_descFactorial (k := k) (s := r + t) (r := r) (by omega) hrtk
            have htr : r + t - r = t := by omega
            rw [htr] at hid
            calc k.choose (r + t) * (n - k).choose (m - r - t) * (r + t).descFactorial r
                = k.choose (r + t) * (r + t).descFactorial r * (n - k).choose (m - r - t) := by ring
              _ = k.descFactorial r * (k - r).choose t * (n - k).choose (m - r - t) := by rw [hid]
              _ = k.descFactorial r * ((k - r).choose t * (n - k).choose (m - r - t)) := by ring
          · have hlt1 : k < r + t := by omega
            have hlt2 : k - r < t := by omega
            simp [Nat.choose_eq_zero_of_lt hlt1, Nat.choose_eq_zero_of_lt hlt2]
        rw [Finset.sum_congr rfl htail, ← Finset.mul_sum]
        have hnk : (n - r) - (k - r) = n - k := by omega
        rw [← hnk, nat_vandermonde (n := n - r) (k := k - r) (m := m - r) (by omega)]
      have hnum : (∑ s ∈ range (m + 1),
          ((k.choose s * (n - k).choose (m - s) * s.descFactorial r : ℕ) : ℝ)) =
          (k.descFactorial r : ℝ) * ((n - r).choose (m - r) : ℝ) := by
        exact_mod_cast hnat
      rw [hnum]
      have hcm_ne : (n.choose m : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.choose_pos hm).ne'
      have hdf_ne : (n.descFactorial r : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (mt Nat.descFactorial_eq_zero_iff_lt.mp (by omega))
      rw [div_eq_div_iff hcm_ne hdf_ne]
      have hid_n : ((n.choose m : ℝ) * (m.descFactorial r : ℝ)) =
          (n.descFactorial r : ℝ) * ((n - r).choose (m - r) : ℝ) := by
        exact_mod_cast nat_choose_mul_descFactorial (k := n) (s := m) (r := r) hmr hm
      calc (k.descFactorial r : ℝ) * ((n - r).choose (m - r) : ℝ) * (n.descFactorial r : ℝ)
          = (k.descFactorial r : ℝ) *
              ((n.descFactorial r : ℝ) * ((n - r).choose (m - r) : ℝ)) := by ring
        _ = (k.descFactorial r : ℝ) * ((n.choose m : ℝ) * (m.descFactorial r : ℝ)) := by
            rw [← hid_n]
        _ = (m.descFactorial r : ℝ) * (k.descFactorial r : ℝ) * (n.choose m : ℝ) := by ring

private lemma descFactorial_one_cast (s : ℕ) : (s.descFactorial 1 : ℝ) = (s : ℝ) := by
  simp [Nat.descFactorial_succ]

private lemma descFactorial_two_cast (s : ℕ) :
    (s.descFactorial 2 : ℝ) = (s : ℝ) * ((s : ℝ) - 1) := by
  cases s with
  | zero => simp [Nat.descFactorial_succ]
  | succ s => simp [Nat.descFactorial_succ]; ring

private lemma descFactorial_three_cast (s : ℕ) :
    (s.descFactorial 3 : ℝ) = (s : ℝ) * ((s : ℝ) - 1) * ((s : ℝ) - 2) := by
  rcases s with _ | _ | s <;> simp [Nat.descFactorial_succ]
  ring

private lemma descFactorial_four_cast (s : ℕ) :
    (s.descFactorial 4 : ℝ) = (s : ℝ) * ((s : ℝ) - 1) * ((s : ℝ) - 2) * ((s : ℝ) - 3) := by
  rcases s with _ | _ | _ | s <;> simp [Nat.descFactorial_succ]
  ring

/-- Source: ewens2004, ch. 4. -/
theorem hypergeom_centered_one {n k m : ℕ} (hn : 1 ≤ n) (hk : k ≤ n) (hm : m ≤ n) :
    ∑ s ∈ range (m + 1), hypergeomRow n k m s * ((s : ℝ) - (m : ℝ) * ((k : ℝ) / (n : ℝ))) = 0 := by
  have hm1 := hypergeom_descFactorial_moment (r := 1) hk hm hn
  simp only [descFactorial_one_cast] at hm1
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, hypergeomRow_sum_one hk hm, hm1]
  ring

/-- Source: ewens2004, ch. 4. -/
theorem hypergeom_centered_two {n k m : ℕ} (hn : 2 ≤ n) (hk : k ≤ n) (hm : m ≤ n) :
    let x := (k : ℝ) / (n : ℝ)
    ∑ s ∈ range (m + 1), hypergeomRow n k m s * ((s : ℝ) - (m : ℝ) * x) ^ 2 =
      (m : ℝ) * ((n - m : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ) * x * (1 - x) := by
  intro x
  have hm1 := hypergeom_descFactorial_moment (r := 1) hk hm (by omega)
  have hm2 := hypergeom_descFactorial_moment (r := 2) hk hm hn
  simp only [descFactorial_one_cast] at hm1
  simp only [descFactorial_two_cast] at hm2
  have hexp : ∀ s : ℕ, hypergeomRow n k m s * ((s : ℝ) - (m : ℝ) * x) ^ 2 =
      hypergeomRow n k m s * ((s : ℝ) * ((s : ℝ) - 1)) +
        (1 - 2 * (m : ℝ) * x) * (hypergeomRow n k m s * (s : ℝ)) +
        ((m : ℝ) * x) ^ 2 * hypergeomRow n k m s := fun s => by ring
  simp_rw [hexp, sum_add_distrib, ← mul_sum]
  rw [hm2, hm1, hypergeomRow_sum_one hk hm]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn10 : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hnm : ((n - m : ℕ) : ℝ) = (n : ℝ) - (m : ℝ) := Nat.cast_sub hm
  have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  rw [hnm, hn1]
  dsimp only [x]
  set nr : ℝ := (n : ℝ)
  set kr : ℝ := (k : ℝ)
  set mr : ℝ := (m : ℝ)
  set D2 : ℝ := nr ^ 2 * (nr - 1)
  have ht1 : mr * (mr - 1) * (kr * (kr - 1)) / (nr * (nr - 1)) =
      (nr * (mr * (mr - 1) * (kr * (kr - 1)))) / D2 := by
    rw [show D2 = nr * (nr * (nr - 1)) by dsimp [D2]; ring, mul_div_mul_left _ _ hn0]
  have ht2 : (1 - 2 * mr * (kr / nr)) * (mr * kr / nr) =
      ((nr - 2 * mr * kr) * (mr * kr) * (nr - 1)) / D2 := by
    have h1 : 1 - 2 * mr * (kr / nr) = (nr - 2 * mr * kr) / nr := by field_simp
    rw [h1, div_mul_div_comm, show D2 = nr * nr * (nr - 1) by dsimp [D2]; ring,
      mul_div_mul_right _ _ hn10]
  have ht3 : (mr * (kr / nr)) ^ 2 * 1 = (mr ^ 2 * kr ^ 2 * (nr - 1)) / D2 := by
    rw [mul_one, show mr * (kr / nr) = mr * kr / nr by ring, div_pow, mul_pow,
      show D2 = nr ^ 2 * (nr - 1) by rfl, mul_div_mul_right _ _ hn10]
  have hrhs : mr * (nr - mr) / (nr - 1) * (kr / nr) * (1 - kr / nr) =
      (mr * (nr - mr) * kr * (nr - kr)) / D2 := by
    have h1 : 1 - kr / nr = (nr - kr) / nr := by field_simp
    rw [h1, div_mul_div_comm, div_mul_div_comm, show D2 = (nr - 1) * nr * nr by dsimp [D2]; ring]
  rw [ht1, ht2, ht3, hrhs, ← add_div, ← add_div]
  congr 1
  ring

/-- Source: ewens2004, ch. 4. -/
theorem hypergeom_centered_three_abs_le {n k m : ℕ} (hn : 2 ≤ n) (hk : k ≤ n) (hm : m ≤ n) :
    let x := (k : ℝ) / (n : ℝ)
    |∑ s ∈ range (m + 1), hypergeomRow n k m s * ((s : ℝ) - (m : ℝ) * x) ^ 3| ≤ 4 * (n : ℝ) := by
  intro x
  by_cases hn3 : n < 3
  · have hn2 : n = 2 := by omega
    have hsum1 := hypergeomRow_sum_one hk hm
    have hx0 : 0 ≤ x := by dsimp [x]; positivity
    have hx1 : x ≤ 1 := by
      dsimp [x]
      exact (div_le_one (Nat.cast_pos.mpr (by omega))).mpr (by exact_mod_cast hk)
    have hmr : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hm
    calc |∑ s ∈ range (m + 1), hypergeomRow n k m s * ((s : ℝ) - (m : ℝ) * x) ^ 3|
        ≤ ∑ s ∈ range (m + 1), |hypergeomRow n k m s * ((s : ℝ) - (m : ℝ) * x) ^ 3| :=
          abs_sum_le_sum_abs _ _
      _ ≤ ∑ s ∈ range (m + 1), hypergeomRow n k m s * (n : ℝ) ^ 3 := by
          refine Finset.sum_le_sum fun s hs => ?_
          have hsn : (s : ℝ) ≤ (n : ℝ) := by
            have : s ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
            exact_mod_cast le_trans this hm
          have hmx0 : 0 ≤ (m : ℝ) * x := mul_nonneg (Nat.cast_nonneg _) hx0
          have hmxn : (m : ℝ) * x ≤ (n : ℝ) := by nlinarith
          have habs : |(s : ℝ) - (m : ℝ) * x| ≤ (n : ℝ) :=
            abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α := ℝ) s], by linarith⟩
          rw [abs_mul, abs_of_nonneg (hypergeomRow_nonneg n k m s), abs_pow]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) habs 3)
            (hypergeomRow_nonneg n k m s)
      _ = (n : ℝ) ^ 3 := by rw [← sum_mul, hsum1, one_mul]
      _ ≤ 4 * (n : ℝ) := by subst hn2; norm_num
  · push Not at hn3
    have hm1 := hypergeom_descFactorial_moment (r := 1) hk hm (by omega)
    have hm2 := hypergeom_descFactorial_moment (r := 2) hk hm (by omega)
    have hm3 := hypergeom_descFactorial_moment (r := 3) hk hm hn3
    simp only [descFactorial_one_cast] at hm1
    simp only [descFactorial_two_cast] at hm2
    simp only [descFactorial_three_cast] at hm3
    have hexp : ∀ s : ℕ, hypergeomRow n k m s * ((s : ℝ) - (m : ℝ) * x) ^ 3 =
        hypergeomRow n k m s * ((s : ℝ) * ((s : ℝ) - 1) * ((s : ℝ) - 2)) +
          (3 - 3 * (m : ℝ) * x) * (hypergeomRow n k m s * ((s : ℝ) * ((s : ℝ) - 1))) +
          (1 - 3 * (m : ℝ) * x + 3 * ((m : ℝ) * x) ^ 2) * (hypergeomRow n k m s * (s : ℝ)) -
          ((m : ℝ) * x) ^ 3 * hypergeomRow n k m s := fun s => by ring
    simp_rw [hexp, sum_sub_distrib, sum_add_distrib, ← mul_sum]
    rw [hm3, hm2, hm1, hypergeomRow_sum_one hk hm]
    have hnr3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
    have hn0 : (n : ℝ) ≠ 0 := by linarith
    have hn10 : (n : ℝ) - 1 ≠ 0 := by linarith
    have hn20 : (n : ℝ) - 2 ≠ 0 := by linarith
    have hid :
        (m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) * ((k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2)) /
            ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2)) +
          (3 - 3 * (m : ℝ) * x) * ((m : ℝ) * ((m : ℝ) - 1) * ((k : ℝ) * ((k : ℝ) - 1)) /
            ((n : ℝ) * ((n : ℝ) - 1))) +
          (1 - 3 * (m : ℝ) * x + 3 * ((m : ℝ) * x) ^ 2) * ((m : ℝ) * (k : ℝ) / (n : ℝ)) -
          ((m : ℝ) * x) ^ 3 * 1 =
        (m : ℝ) * ((n : ℝ) - (m : ℝ)) * ((n : ℝ) - 2 * (m : ℝ)) *
          ((k : ℝ) * ((n : ℝ) - (k : ℝ)) * ((n : ℝ) - 2 * (k : ℝ))) /
          ((n : ℝ) ^ 3 * ((n : ℝ) - 1) * ((n : ℝ) - 2)) := by
      dsimp only [x]
      set nr : ℝ := (n : ℝ)
      set kr : ℝ := (k : ℝ)
      set mr : ℝ := (m : ℝ)
      set D3 : ℝ := nr ^ 3 * (nr - 1) * (nr - 2)
      have ht1 : mr * (mr - 1) * (mr - 2) * (kr * (kr - 1) * (kr - 2)) /
            (nr * (nr - 1) * (nr - 2)) =
          (nr ^ 2 * (mr * (mr - 1) * (mr - 2) * (kr * (kr - 1) * (kr - 2)))) / D3 := by
        rw [show D3 = nr ^ 2 * (nr * (nr - 1) * (nr - 2)) by dsimp [D3]; ring,
          mul_div_mul_left _ _ (pow_ne_zero 2 hn0)]
      have ht2 : (3 - 3 * mr * (kr / nr)) * (mr * (mr - 1) * (kr * (kr - 1)) / (nr * (nr - 1))) =
          (nr * (nr - 2) * ((3 * nr - 3 * mr * kr) * (mr * (mr - 1) * (kr * (kr - 1))))) / D3 := by
        have h1 : 3 - 3 * mr * (kr / nr) = (3 * nr - 3 * mr * kr) / nr := by field_simp
        rw [h1, div_mul_div_comm,
          show D3 = nr * (nr - 2) * (nr * (nr * (nr - 1))) by dsimp [D3]; ring,
          mul_div_mul_left _ _ (mul_ne_zero hn0 hn20)]
      have ht3 : (1 - 3 * mr * (kr / nr) + 3 * (mr * (kr / nr)) ^ 2) * (mr * kr / nr) =
          (((nr - 1) * (nr - 2)) *
            ((nr ^ 2 - 3 * nr * mr * kr + 3 * mr ^ 2 * kr ^ 2) * (mr * kr))) / D3 := by
        have h1 : 1 - 3 * mr * (kr / nr) + 3 * (mr * (kr / nr)) ^ 2 =
            (nr ^ 2 - 3 * nr * mr * kr + 3 * mr ^ 2 * kr ^ 2) / nr ^ 2 := by field_simp
        rw [h1, div_mul_div_comm,
          show D3 = ((nr - 1) * (nr - 2)) * (nr ^ 2 * nr) by dsimp [D3]; ring,
          mul_div_mul_left _ _ (mul_ne_zero hn10 hn20)]
      have ht4 : (mr * (kr / nr)) ^ 3 * 1 =
          (((nr - 1) * (nr - 2)) * (mr ^ 3 * kr ^ 3)) / D3 := by
        rw [mul_one, show mr * (kr / nr) = mr * kr / nr by ring, div_pow, mul_pow,
          show D3 = ((nr - 1) * (nr - 2)) * nr ^ 3 by dsimp [D3]; ring,
          mul_div_mul_left _ _ (mul_ne_zero hn10 hn20)]
      rw [ht1, ht2, ht3, ht4, ← add_div, ← add_div, ← sub_div]
      congr 1
      ring
    rw [hid]
    have hmr : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hm
    have hkr : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk
    have hA0 : 0 ≤ (m : ℝ) * ((n : ℝ) - (m : ℝ)) := mul_nonneg (Nat.cast_nonneg _) (by linarith)
    have hA4 : (m : ℝ) * ((n : ℝ) - (m : ℝ)) ≤ (n : ℝ) ^ 2 / 4 := by
      nlinarith [sq_nonneg ((m : ℝ) - (n : ℝ) / 2)]
    have hB0 : 0 ≤ (k : ℝ) * ((n : ℝ) - (k : ℝ)) := mul_nonneg (Nat.cast_nonneg _) (by linarith)
    have hB4 : (k : ℝ) * ((n : ℝ) - (k : ℝ)) ≤ (n : ℝ) ^ 2 / 4 := by
      nlinarith [sq_nonneg ((k : ℝ) - (n : ℝ) / 2)]
    have hnm2 : |(n : ℝ) - 2 * (m : ℝ)| ≤ (n : ℝ) :=
      abs_le.mpr ⟨by linarith, by linarith [Nat.cast_nonneg (α := ℝ) m]⟩
    have hnk2 : |(n : ℝ) - 2 * (k : ℝ)| ≤ (n : ℝ) :=
      abs_le.mpr ⟨by linarith, by linarith [Nat.cast_nonneg (α := ℝ) k]⟩
    have hnum : |(m : ℝ) * ((n : ℝ) - (m : ℝ)) * ((n : ℝ) - 2 * (m : ℝ)) *
        ((k : ℝ) * ((n : ℝ) - (k : ℝ)) * ((n : ℝ) - 2 * (k : ℝ)))| ≤ (n : ℝ) ^ 6 / 16 := by
      have h1 : |(m : ℝ) * ((n : ℝ) - (m : ℝ)) * ((n : ℝ) - 2 * (m : ℝ))| ≤ (n : ℝ) ^ 3 / 4 := by
        rw [abs_mul, abs_of_nonneg hA0]
        calc _ ≤ ((n : ℝ) ^ 2 / 4) * (n : ℝ) :=
              mul_le_mul hA4 hnm2 (abs_nonneg _) (by positivity)
          _ = (n : ℝ) ^ 3 / 4 := by ring
      have h2 : |(k : ℝ) * ((n : ℝ) - (k : ℝ)) * ((n : ℝ) - 2 * (k : ℝ))| ≤ (n : ℝ) ^ 3 / 4 := by
        rw [abs_mul, abs_of_nonneg hB0]
        calc _ ≤ ((n : ℝ) ^ 2 / 4) * (n : ℝ) :=
              mul_le_mul hB4 hnk2 (abs_nonneg _) (by positivity)
          _ = (n : ℝ) ^ 3 / 4 := by ring
      rw [abs_mul]
      calc _ ≤ ((n : ℝ) ^ 3 / 4) * ((n : ℝ) ^ 3 / 4) :=
            mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
        _ = (n : ℝ) ^ 6 / 16 := by ring
    have hden_pos : 0 < (n : ℝ) ^ 3 * ((n : ℝ) - 1) * ((n : ℝ) - 2) := by
      have h1 : 0 < (n : ℝ) - 1 := by linarith
      have h2 : 0 < (n : ℝ) - 2 := by linarith
      positivity
    have hden_lb : (2 / 9) * (n : ℝ) ^ 5 ≤ (n : ℝ) ^ 3 * ((n : ℝ) - 1) * ((n : ℝ) - 2) := by
      have h1 : (2 / 3) * (n : ℝ) ≤ (n : ℝ) - 1 := by linarith
      have h2 : (1 / 3) * (n : ℝ) ≤ (n : ℝ) - 2 := by linarith
      have h12 : (2 / 9) * (n : ℝ) ^ 2 ≤ ((n : ℝ) - 1) * ((n : ℝ) - 2) := by nlinarith
      nlinarith [pow_pos (show (0 : ℝ) < (n : ℝ) by linarith) 3]
    rw [abs_div, abs_of_pos hden_pos]
    calc _ ≤ ((n : ℝ) ^ 6 / 16) / ((2 / 9) * (n : ℝ) ^ 5) :=
          div_le_div₀ (by positivity) hnum (by positivity) hden_lb
      _ = (9 / 32) * (n : ℝ) := by field_simp; ring
      _ ≤ 4 * (n : ℝ) := by linarith

set_option maxHeartbeats 600000 in
/-- Source: ewens2004, ch. 4. -/
theorem hypergeom_centered_four_le {n k m : ℕ} (hn : 2 ≤ n) (hk : k ≤ n) (hm : m ≤ n) :
    let x := (k : ℝ) / (n : ℝ)
    ∑ s ∈ range (m + 1), hypergeomRow n k m s * ((s : ℝ) - (m : ℝ) * x) ^ 4 ≤ 9 * (n : ℝ) ^ 2 := by
  intro x
  by_cases hn4 : n < 4
  · have hsum1 := hypergeomRow_sum_one hk hm
    have hx0 : 0 ≤ x := by dsimp [x]; positivity
    have hx1 : x ≤ 1 := by
      dsimp [x]
      exact (div_le_one (Nat.cast_pos.mpr (by omega))).mpr (by exact_mod_cast hk)
    have hmr : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hm
    have hn3r : (n : ℝ) ≤ 3 := by exact_mod_cast (show n ≤ 3 by omega)
    calc ∑ s ∈ range (m + 1), hypergeomRow n k m s * ((s : ℝ) - (m : ℝ) * x) ^ 4
        ≤ ∑ s ∈ range (m + 1), hypergeomRow n k m s * (n : ℝ) ^ 4 := by
          refine Finset.sum_le_sum fun s hs => ?_
          have hsn : (s : ℝ) ≤ (n : ℝ) := by
            have : s ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
            exact_mod_cast le_trans this hm
          have hmx0 : 0 ≤ (m : ℝ) * x := mul_nonneg (Nat.cast_nonneg _) hx0
          have hmxn : (m : ℝ) * x ≤ (n : ℝ) := by nlinarith
          have habs : |(s : ℝ) - (m : ℝ) * x| ≤ (n : ℝ) :=
            abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α := ℝ) s], by linarith⟩
          have hpow : ((s : ℝ) - (m : ℝ) * x) ^ 4 ≤ (n : ℝ) ^ 4 := by
            have hsq : ((s : ℝ) - (m : ℝ) * x) ^ 4 = |(s : ℝ) - (m : ℝ) * x| ^ 4 := by
              rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs]
            rw [hsq]
            exact pow_le_pow_left₀ (abs_nonneg _) habs 4
          exact mul_le_mul_of_nonneg_left hpow (hypergeomRow_nonneg n k m s)
      _ = (n : ℝ) ^ 4 := by rw [← sum_mul, hsum1, one_mul]
      _ ≤ 9 * (n : ℝ) ^ 2 := by
          have hsq : (n : ℝ) ^ 2 ≤ 9 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
          have hmul := mul_le_mul_of_nonneg_right hsq (sq_nonneg (n : ℝ))
          linarith [show (n : ℝ) ^ 2 * (n : ℝ) ^ 2 = (n : ℝ) ^ 4 by ring]
  · push Not at hn4
    have hm1 := hypergeom_descFactorial_moment (r := 1) hk hm (by omega)
    have hm2 := hypergeom_descFactorial_moment (r := 2) hk hm (by omega)
    have hm3 := hypergeom_descFactorial_moment (r := 3) hk hm (by omega)
    have hm4 := hypergeom_descFactorial_moment (r := 4) hk hm hn4
    simp only [descFactorial_one_cast] at hm1
    simp only [descFactorial_two_cast] at hm2
    simp only [descFactorial_three_cast] at hm3
    simp only [descFactorial_four_cast] at hm4
    have hexp : ∀ s : ℕ, hypergeomRow n k m s * ((s : ℝ) - (m : ℝ) * x) ^ 4 =
        hypergeomRow n k m s * ((s : ℝ) * ((s : ℝ) - 1) * ((s : ℝ) - 2) * ((s : ℝ) - 3)) +
          (6 - 4 * (m : ℝ) * x) *
            (hypergeomRow n k m s * ((s : ℝ) * ((s : ℝ) - 1) * ((s : ℝ) - 2))) +
          (7 - 12 * (m : ℝ) * x + 6 * ((m : ℝ) * x) ^ 2) *
            (hypergeomRow n k m s * ((s : ℝ) * ((s : ℝ) - 1))) +
          (1 - 4 * (m : ℝ) * x + 6 * ((m : ℝ) * x) ^ 2 - 4 * ((m : ℝ) * x) ^ 3) *
            (hypergeomRow n k m s * (s : ℝ)) +
          ((m : ℝ) * x) ^ 4 * hypergeomRow n k m s := fun s => by ring
    simp_rw [hexp, sum_add_distrib, ← mul_sum]
    rw [hm4, hm3, hm2, hm1, hypergeomRow_sum_one hk hm]
    have hnr4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
    have hn0 : (n : ℝ) ≠ 0 := by linarith
    have hn10 : (n : ℝ) - 1 ≠ 0 := by linarith
    have hn20 : (n : ℝ) - 2 ≠ 0 := by linarith
    have hn30 : (n : ℝ) - 3 ≠ 0 := by linarith
    set A : ℝ := (m : ℝ) * ((n : ℝ) - (m : ℝ))
    set B : ℝ := (k : ℝ) * ((n : ℝ) - (k : ℝ))
    have hid :
        (m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) * ((m : ℝ) - 3) *
            ((k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) * ((k : ℝ) - 3)) /
            ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3)) +
          (6 - 4 * (m : ℝ) * x) *
            ((m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) *
              ((k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2)) /
              ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2))) +
          (7 - 12 * (m : ℝ) * x + 6 * ((m : ℝ) * x) ^ 2) *
            ((m : ℝ) * ((m : ℝ) - 1) * ((k : ℝ) * ((k : ℝ) - 1)) /
              ((n : ℝ) * ((n : ℝ) - 1))) +
          (1 - 4 * (m : ℝ) * x + 6 * ((m : ℝ) * x) ^ 2 - 4 * ((m : ℝ) * x) ^ 3) *
            ((m : ℝ) * (k : ℝ) / (n : ℝ)) +
          ((m : ℝ) * x) ^ 4 * 1 =
        A * B * ((n : ℝ) ^ 3 * ((n : ℝ) + 1) - 6 * (n : ℝ) ^ 2 * (A + B) +
            3 * ((n : ℝ) + 6) * A * B) /
          ((n : ℝ) ^ 4 * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3)) := by
      dsimp only [A, B, x]
      set nr : ℝ := (n : ℝ)
      set kr : ℝ := (k : ℝ)
      set mr : ℝ := (m : ℝ)
      set D4 : ℝ := nr ^ 4 * (nr - 1) * (nr - 2) * (nr - 3)
      have ht1 : mr * (mr - 1) * (mr - 2) * (mr - 3) * (kr * (kr - 1) * (kr - 2) * (kr - 3)) /
            (nr * (nr - 1) * (nr - 2) * (nr - 3)) =
          (nr ^ 3 * (mr * (mr - 1) * (mr - 2) * (mr - 3) *
            (kr * (kr - 1) * (kr - 2) * (kr - 3)))) / D4 := by
        rw [show D4 = nr ^ 3 * (nr * (nr - 1) * (nr - 2) * (nr - 3)) by dsimp [D4]; ring,
          mul_div_mul_left _ _ (pow_ne_zero 3 hn0)]
      have ht2 : (6 - 4 * mr * (kr / nr)) *
            (mr * (mr - 1) * (mr - 2) * (kr * (kr - 1) * (kr - 2)) /
              (nr * (nr - 1) * (nr - 2))) =
          ((nr ^ 2 * (nr - 3)) * ((6 * nr - 4 * mr * kr) *
            (mr * (mr - 1) * (mr - 2) * (kr * (kr - 1) * (kr - 2))))) / D4 := by
        have h1 : 6 - 4 * mr * (kr / nr) = (6 * nr - 4 * mr * kr) / nr := by field_simp
        rw [h1, div_mul_div_comm,
          show D4 = (nr ^ 2 * (nr - 3)) * (nr * (nr * (nr - 1) * (nr - 2))) by dsimp [D4]; ring,
          mul_div_mul_left _ _ (mul_ne_zero (pow_ne_zero 2 hn0) hn30)]
      have ht3 : (7 - 12 * mr * (kr / nr) + 6 * (mr * (kr / nr)) ^ 2) *
            (mr * (mr - 1) * (kr * (kr - 1)) / (nr * (nr - 1))) =
          ((nr * (nr - 2) * (nr - 3)) *
            ((7 * nr ^ 2 - 12 * nr * mr * kr + 6 * mr ^ 2 * kr ^ 2) *
              (mr * (mr - 1) * (kr * (kr - 1))))) / D4 := by
        have h1 : 7 - 12 * mr * (kr / nr) + 6 * (mr * (kr / nr)) ^ 2 =
            (7 * nr ^ 2 - 12 * nr * mr * kr + 6 * mr ^ 2 * kr ^ 2) / nr ^ 2 := by field_simp
        rw [h1, div_mul_div_comm,
          show D4 = (nr * (nr - 2) * (nr - 3)) * (nr ^ 2 * (nr * (nr - 1))) by dsimp [D4]; ring,
          mul_div_mul_left _ _ (mul_ne_zero (mul_ne_zero hn0 hn20) hn30)]
      have ht4 : (1 - 4 * mr * (kr / nr) + 6 * (mr * (kr / nr)) ^ 2 - 4 * (mr * (kr / nr)) ^ 3) *
            (mr * kr / nr) =
          (((nr - 1) * (nr - 2) * (nr - 3)) *
            ((nr ^ 3 - 4 * nr ^ 2 * mr * kr + 6 * nr * mr ^ 2 * kr ^ 2 - 4 * mr ^ 3 * kr ^ 3) *
              (mr * kr))) / D4 := by
        have h1 : 1 - 4 * mr * (kr / nr) + 6 * (mr * (kr / nr)) ^ 2 - 4 * (mr * (kr / nr)) ^ 3 =
            (nr ^ 3 - 4 * nr ^ 2 * mr * kr + 6 * nr * mr ^ 2 * kr ^ 2 - 4 * mr ^ 3 * kr ^ 3) /
              nr ^ 3 := by field_simp
        rw [h1, div_mul_div_comm,
          show D4 = ((nr - 1) * (nr - 2) * (nr - 3)) * (nr ^ 3 * nr) by dsimp [D4]; ring,
          mul_div_mul_left _ _ (mul_ne_zero (mul_ne_zero hn10 hn20) hn30)]
      have ht5 : (mr * (kr / nr)) ^ 4 * 1 =
          (((nr - 1) * (nr - 2) * (nr - 3)) * (mr ^ 4 * kr ^ 4)) / D4 := by
        rw [mul_one, show mr * (kr / nr) = mr * kr / nr by ring, div_pow, mul_pow,
          show D4 = ((nr - 1) * (nr - 2) * (nr - 3)) * nr ^ 4 by dsimp [D4]; ring,
          mul_div_mul_left _ _ (mul_ne_zero (mul_ne_zero hn10 hn20) hn30)]
      rw [ht1, ht2, ht3, ht4, ht5, ← add_div, ← add_div, ← add_div, ← add_div]
      congr 1
      ring
    rw [hid]
    have hmr : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hm
    have hkr : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk
    have hA0 : 0 ≤ A := mul_nonneg (Nat.cast_nonneg _) (by linarith)
    have hB0 : 0 ≤ B := mul_nonneg (Nat.cast_nonneg _) (by linarith)
    have hA4 : A ≤ (n : ℝ) ^ 2 / 4 := by dsimp [A]; nlinarith [sq_nonneg ((m : ℝ) - (n : ℝ) / 2)]
    have hB4 : B ≤ (n : ℝ) ^ 2 / 4 := by dsimp [B]; nlinarith [sq_nonneg ((k : ℝ) - (n : ℝ) / 2)]
    have hAB0 : 0 ≤ A * B := mul_nonneg hA0 hB0
    have hAB16 : A * B ≤ (n : ℝ) ^ 4 / 16 := by
      calc A * B ≤ ((n : ℝ) ^ 2 / 4) * ((n : ℝ) ^ 2 / 4) :=
            mul_le_mul hA4 hB4 hB0 (by positivity)
        _ = (n : ℝ) ^ 4 / 16 := by ring
    have hbrack : (n : ℝ) ^ 3 * ((n : ℝ) + 1) - 6 * (n : ℝ) ^ 2 * (A + B) +
        3 * ((n : ℝ) + 6) * A * B ≤ 3 * (n : ℝ) ^ 5 := by
      have hdrop : 0 ≤ 6 * (n : ℝ) ^ 2 * (A + B) := by positivity
      have h1 : (n : ℝ) ^ 3 * ((n : ℝ) + 1) ≤ (n : ℝ) ^ 5 := by
        have hsq : (n : ℝ) + 1 ≤ (n : ℝ) ^ 2 := by nlinarith
        have hmul := mul_le_mul_of_nonneg_left hsq (pow_nonneg (by linarith : (0 : ℝ) ≤ (n : ℝ)) 3)
        linarith [show (n : ℝ) ^ 3 * (n : ℝ) ^ 2 = (n : ℝ) ^ 5 by ring]
      have h2 : 3 * ((n : ℝ) + 6) * A * B ≤ 2 * (n : ℝ) ^ 5 := by
        have h3n : 3 * ((n : ℝ) + 6) ≤ 9 * (n : ℝ) := by linarith
        have hmul : 3 * ((n : ℝ) + 6) * (A * B) ≤ (9 * (n : ℝ)) * ((n : ℝ) ^ 4 / 16) :=
          mul_le_mul h3n hAB16 hAB0 (by positivity)
        have heq1 : 3 * ((n : ℝ) + 6) * (A * B) = 3 * ((n : ℝ) + 6) * A * B := by ring
        have heq2 : (9 * (n : ℝ)) * ((n : ℝ) ^ 4 / 16) = (9 / 16) * (n : ℝ) ^ 5 := by ring
        have hpos5 : 0 ≤ (n : ℝ) ^ 5 := pow_nonneg (by linarith) 5
        linarith
      linarith
    have hnum_le : A * B * ((n : ℝ) ^ 3 * ((n : ℝ) + 1) - 6 * (n : ℝ) ^ 2 * (A + B) +
        3 * ((n : ℝ) + 6) * A * B) ≤ (3 / 16) * (n : ℝ) ^ 9 := by
      calc _ ≤ ((n : ℝ) ^ 4 / 16) * (3 * (n : ℝ) ^ 5) := by
            by_cases hneg : 0 ≤ (n : ℝ) ^ 3 * ((n : ℝ) + 1) - 6 * (n : ℝ) ^ 2 * (A + B) +
                3 * ((n : ℝ) + 6) * A * B
            · exact mul_le_mul hAB16 hbrack hneg (by positivity)
            · push Not at hneg
              exact (mul_nonpos_of_nonneg_of_nonpos hAB0 hneg.le).trans (by positivity)
        _ = (3 / 16) * (n : ℝ) ^ 9 := by ring
    have hden_lb : (3 / 32) * (n : ℝ) ^ 7 ≤
        (n : ℝ) ^ 4 * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) := by
      have h1 : (3 / 4) * (n : ℝ) ≤ (n : ℝ) - 1 := by linarith
      have h2 : (1 / 2) * (n : ℝ) ≤ (n : ℝ) - 2 := by linarith
      have h3 : (1 / 4) * (n : ℝ) ≤ (n : ℝ) - 3 := by linarith
      have h12 : (3 / 8) * (n : ℝ) ^ 2 ≤ ((n : ℝ) - 1) * ((n : ℝ) - 2) := by
        have h := mul_le_mul h1 h2 (by positivity) (by linarith)
        linarith [show (3 / 4) * (n : ℝ) * ((1 / 2) * (n : ℝ)) = (3 / 8) * (n : ℝ) ^ 2 by ring]
      have h123 : (3 / 32) * (n : ℝ) ^ 3 ≤ ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) := by
        have h := mul_le_mul h12 h3 (by positivity)
          ((by positivity : (0 : ℝ) ≤ (3 / 8) * (n : ℝ) ^ 2).trans h12)
        linarith [show (3 / 8) * (n : ℝ) ^ 2 * ((1 / 4) * (n : ℝ)) = (3 / 32) * (n : ℝ) ^ 3 by ring]
      have h := mul_le_mul_of_nonneg_left h123 (pow_nonneg (by linarith : (0 : ℝ) ≤ (n : ℝ)) 4)
      have heq1 : (n : ℝ) ^ 4 * ((3 / 32) * (n : ℝ) ^ 3) = (3 / 32) * (n : ℝ) ^ 7 := by ring
      have heq2 : (n : ℝ) ^ 4 * (((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3)) =
          (n : ℝ) ^ 4 * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) := by ring
      linarith
    calc _ ≤ ((3 / 16) * (n : ℝ) ^ 9) / ((3 / 32) * (n : ℝ) ^ 7) :=
          div_le_div₀ (by positivity) hnum_le (by positivity) hden_lb
      _ = 2 * (n : ℝ) ^ 2 := by field_simp; norm_num
      _ ≤ 9 * (n : ℝ) ^ 2 := by linarith [sq_nonneg (n : ℝ)]

/-- Source: ewens2004, ch. 4; nagylaki1992, ch. 6. -/
noncomputable def overlapTrueDemeRow (n : ℕ) (p q : ℝ) (k j : Fin (n + 1)) : ℝ :=
  let m_surv : ℕ := ⌊p * (n : ℝ)⌋₊
  let m_born : ℕ := n - m_surv
  ∑ s : Fin (m_surv + 1),
    if s.val ≤ j.val ∧ j.val - s.val ≤ m_born then
      hypergeomRow n k.val m_surv s.val * MarkovChain.binomRow m_born q (j.val - s.val)
    else 0

/-- Source: ewens2004, ch. 4; nagylaki1992, ch. 6. -/
theorem overlapTrueDemeRow_nonneg {n : ℕ} {p q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (k j : Fin (n + 1)) : 0 ≤ overlapTrueDemeRow n p q k j := by
  dsimp only [overlapTrueDemeRow]
  refine Finset.sum_nonneg fun s _ => ?_
  split_ifs
  · exact mul_nonneg (hypergeomRow_nonneg _ _ _ _) (MarkovChain.binomRow_nonneg hq0 hq1 _)
  · exact le_rfl

private lemma floor_mul_le_nat {n : ℕ} {p : ℝ} (hp1 : p ≤ 1) : ⌊p * (n : ℝ)⌋₊ ≤ n := by
  have hle : p * (n : ℝ) ≤ (n : ℝ) := mul_le_of_le_one_left (Nat.cast_nonneg _) hp1
  exact Nat.floor_le_of_le hle

/-- Source: ewens2004, ch. 4; nagylaki1992, ch. 6. -/
theorem overlapTrueDemeRow_expect {n : ℕ} {p : ℝ} (hp1 : p ≤ 1) (q : ℝ)
    (k : Fin (n + 1)) (g : Fin (n + 1) → ℝ) :
    let m_surv : ℕ := ⌊p * (n : ℝ)⌋₊
    let m_born : ℕ := n - m_surv
    ∑ j : Fin (n + 1), overlapTrueDemeRow n p q k j * g j =
      ∑ s : Fin (m_surv + 1), ∑ b : Fin (m_born + 1),
        hypergeomRow n k.val m_surv s.val * MarkovChain.binomRow m_born q b.val *
          g ⟨s.val + b.val, by
            have hm : m_surv ≤ n := floor_mul_le_nat hp1
            omega⟩ := by
  intro m_surv m_born
  have hm : m_surv ≤ n := floor_mul_le_nat hp1
  dsimp only [overlapTrueDemeRow]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hite : ∀ j : Fin (n + 1),
      (if s.val ≤ j.val ∧ j.val - s.val ≤ m_born then
        hypergeomRow n k.val m_surv s.val * MarkovChain.binomRow m_born q (j.val - s.val)
      else 0) * g j =
      if s.val ≤ j.val ∧ j.val - s.val ≤ m_born then
        hypergeomRow n k.val m_surv s.val * MarkovChain.binomRow m_born q (j.val - s.val) * g j
      else 0 := fun j => by split_ifs <;> ring
  rw [Finset.sum_congr rfl fun j _ => hite j, ← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun b _ => ⟨s.val + b.val, by omega⟩) ?_ ?_ ?_ ?_
  · intro b _
    simp only [mem_filter, mem_univ, true_and]
    omega
  · intro b₁ _ b₂ _ h
    apply Fin.ext
    have hv := congrArg Fin.val h
    dsimp only at hv
    omega
  · intro j hj
    have hcond := (mem_filter.mp hj).2
    refine ⟨⟨j.val - s.val, by omega⟩, mem_univ _, ?_⟩
    apply Fin.ext
    dsimp only
    omega
  · intro b _
    have hsub : s.val + b.val - s.val = b.val := by omega
    simp only [hsub]

/-- Source: ewens2004, ch. 4; nagylaki1992, ch. 6. -/
theorem overlapTrueDemeRow_sum {n : ℕ} {p : ℝ} (hp1 : p ≤ 1) (q : ℝ) (k : Fin (n + 1)) :
    ∑ j : Fin (n + 1), overlapTrueDemeRow n p q k j = 1 := by
  have hm : ⌊p * (n : ℝ)⌋₊ ≤ n := floor_mul_le_nat hp1
  have hk : k.val ≤ n := Nat.le_of_lt_succ k.isLt
  have hex := overlapTrueDemeRow_expect hp1 q k (fun _ => 1)
  simp only [mul_one] at hex
  rw [hex]
  have hfac : ∀ s : Fin (⌊p * (n : ℝ)⌋₊ + 1),
      ∑ b : Fin (n - ⌊p * (n : ℝ)⌋₊ + 1),
        hypergeomRow n k.val ⌊p * (n : ℝ)⌋₊ s.val *
          MarkovChain.binomRow (n - ⌊p * (n : ℝ)⌋₊) q b.val =
      hypergeomRow n k.val ⌊p * (n : ℝ)⌋₊ s.val := by
    intro s
    rw [← mul_sum,
      Fin.sum_univ_eq_sum_range (fun b => MarkovChain.binomRow (n - ⌊p * (n : ℝ)⌋₊) q b),
      MarkovChain.sum_binomRow, mul_one]
  simp_rw [hfac]
  rw [Fin.sum_univ_eq_sum_range (fun s => hypergeomRow n k.val ⌊p * (n : ℝ)⌋₊ s)]
  exact hypergeomRow_sum_one hk hm

/-- Source: ewens2004, ch. 4; nagylaki1992, ch. 6. -/
noncomputable def overlapTrueDemeMean (n : ℕ) (p q : ℝ) (k : Fin (n + 1)) : ℝ :=
  let m_surv : ℕ := ⌊p * (n : ℝ)⌋₊
  let m_born : ℕ := n - m_surv
  ((m_surv : ℝ) / (n : ℝ)) * (((k : ℕ) : ℝ) / (n : ℝ)) + ((m_born : ℝ) / (n : ℝ)) * q

private theorem overlapTrueDemeRow_centered_one {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp1 : p ≤ 1)
    (q : ℝ) (k : Fin (n + 1)) :
    ∑ j : Fin (n + 1),
      overlapTrueDemeRow n p q k j *
        (((j : ℕ) : ℝ) / (n : ℝ) - overlapTrueDemeMean n p q k) = 0 := by
  have hm : ⌊p * (n : ℝ)⌋₊ ≤ n := floor_mul_le_nat hp1
  have hk : k.val ≤ n := Nat.le_of_lt_succ k.isLt
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [overlapTrueDemeRow_expect hp1 q k]
  set m_surv : ℕ := ⌊p * (n : ℝ)⌋₊
  set m_born : ℕ := n - m_surv
  set x : ℝ := ((k : ℕ) : ℝ) / (n : ℝ)
  have hsplit : ∀ (s : Fin (m_surv + 1)) (b : Fin (m_born + 1)),
      hypergeomRow n k.val m_surv s.val * MarkovChain.binomRow m_born q b.val *
        (((s.val + b.val : ℕ) : ℝ) / (n : ℝ) - overlapTrueDemeMean n p q k) =
      (1 / (n : ℝ)) * (hypergeomRow n k.val m_surv s.val * ((s.val : ℝ) - (m_surv : ℝ) * x)) *
          MarkovChain.binomRow m_born q b.val +
        (1 / (n : ℝ)) * hypergeomRow n k.val m_surv s.val *
          (MarkovChain.binomRow m_born q b.val * ((b.val : ℝ) - (m_born : ℝ) * q)) := by
    intro s b
    dsimp only [overlapTrueDemeMean, m_surv, m_born, x]
    push_cast
    field_simp
    ring
  rw [Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun b _ => hsplit s b]
  simp_rw [sum_add_distrib]
  have hS1 : ∑ s : Fin (m_surv + 1), ∑ b : Fin (m_born + 1),
      (1 / (n : ℝ)) * (hypergeomRow n k.val m_surv s.val * ((s.val : ℝ) - (m_surv : ℝ) * x)) *
        MarkovChain.binomRow m_born q b.val = 0 := by
    have hin : ∀ s : Fin (m_surv + 1), ∑ b : Fin (m_born + 1),
        (1 / (n : ℝ)) * (hypergeomRow n k.val m_surv s.val * ((s.val : ℝ) - (m_surv : ℝ) * x)) *
          MarkovChain.binomRow m_born q b.val =
        (1 / (n : ℝ)) * (hypergeomRow n k.val m_surv s.val * ((s.val : ℝ) - (m_surv : ℝ) * x)) := by
      intro s
      rw [← mul_sum, Fin.sum_univ_eq_sum_range (fun b => MarkovChain.binomRow m_born q b),
        MarkovChain.sum_binomRow, mul_one]
    simp_rw [hin, ← mul_sum]
    rw [Fin.sum_univ_eq_sum_range (fun s => hypergeomRow n k.val m_surv s *
        ((s : ℝ) - (m_surv : ℝ) * x)),
      hypergeom_centered_one hn hk hm, mul_zero]
  have hS2 : ∑ s : Fin (m_surv + 1), ∑ b : Fin (m_born + 1),
      (1 / (n : ℝ)) * hypergeomRow n k.val m_surv s.val *
        (MarkovChain.binomRow m_born q b.val * ((b.val : ℝ) - (m_born : ℝ) * q)) = 0 := by
    refine Finset.sum_eq_zero fun s _ => ?_
    rw [← mul_sum,
      Fin.sum_univ_eq_sum_range (fun b => MarkovChain.binomRow m_born q b *
        ((b : ℝ) - (m_born : ℝ) * q)),
      MarkovChain.sum_binomRow_central, mul_zero]
  rw [hS1, hS2, add_zero]

private theorem overlapTrueDemeRow_centered_two {n : ℕ} (hn : 2 ≤ n) {p : ℝ} (hp1 : p ≤ 1)
    (q : ℝ) (k : Fin (n + 1)) :
    let m_surv : ℕ := ⌊p * (n : ℝ)⌋₊
    let m_born : ℕ := n - m_surv
    let x : ℝ := ((k : ℕ) : ℝ) / (n : ℝ)
    ∑ j : Fin (n + 1),
      overlapTrueDemeRow n p q k j *
        (((j : ℕ) : ℝ) / (n : ℝ) - overlapTrueDemeMean n p q k) ^ 2 =
      ((m_surv : ℝ) * (m_born : ℝ) / ((n - 1 : ℕ) : ℝ) * x * (1 - x) +
        (m_born : ℝ) * q * (1 - q)) / (n : ℝ) ^ 2 := by
  intro m_surv m_born x
  have hm : m_surv ≤ n := floor_mul_le_nat hp1
  have hk : k.val ≤ n := Nat.le_of_lt_succ k.isLt
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [overlapTrueDemeRow_expect hp1 q k]
  have hsplit : ∀ (s : Fin (m_surv + 1)) (b : Fin (m_born + 1)),
      hypergeomRow n k.val m_surv s.val * MarkovChain.binomRow m_born q b.val *
        (((s.val + b.val : ℕ) : ℝ) / (n : ℝ) - overlapTrueDemeMean n p q k) ^ 2 =
      (1 / (n : ℝ) ^ 2) *
          (hypergeomRow n k.val m_surv s.val * ((s.val : ℝ) - (m_surv : ℝ) * x) ^ 2) *
          MarkovChain.binomRow m_born q b.val +
        (2 / (n : ℝ) ^ 2) *
          (hypergeomRow n k.val m_surv s.val * ((s.val : ℝ) - (m_surv : ℝ) * x)) *
          (MarkovChain.binomRow m_born q b.val * ((b.val : ℝ) - (m_born : ℝ) * q)) +
        (1 / (n : ℝ) ^ 2) * hypergeomRow n k.val m_surv s.val *
          (MarkovChain.binomRow m_born q b.val * ((b.val : ℝ) - (m_born : ℝ) * q) ^ 2) := by
    intro s b
    have hdiff : ((s.val + b.val : ℕ) : ℝ) / (n : ℝ) - overlapTrueDemeMean n p q k =
        (((s.val : ℝ) - (m_surv : ℝ) * x) + ((b.val : ℝ) - (m_born : ℝ) * q)) / (n : ℝ) := by
      dsimp only [overlapTrueDemeMean, m_surv, m_born, x]; push_cast; field_simp; ring
    rw [hdiff, div_pow]
    ring
  rw [Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun b _ => hsplit s b]
  simp_rw [sum_add_distrib]
  have hS1 : ∑ s : Fin (m_surv + 1), ∑ b : Fin (m_born + 1),
      (1 / (n : ℝ) ^ 2) *
        (hypergeomRow n k.val m_surv s.val * ((s.val : ℝ) - (m_surv : ℝ) * x) ^ 2) *
        MarkovChain.binomRow m_born q b.val =
      ((m_surv : ℝ) * (m_born : ℝ) / ((n - 1 : ℕ) : ℝ) * x * (1 - x)) / (n : ℝ) ^ 2 := by
    have hin : ∀ s : Fin (m_surv + 1), ∑ b : Fin (m_born + 1),
        (1 / (n : ℝ) ^ 2) *
          (hypergeomRow n k.val m_surv s.val * ((s.val : ℝ) - (m_surv : ℝ) * x) ^ 2) *
          MarkovChain.binomRow m_born q b.val =
        (1 / (n : ℝ) ^ 2) *
          (hypergeomRow n k.val m_surv s.val * ((s.val : ℝ) - (m_surv : ℝ) * x) ^ 2) := by
      intro s
      rw [← mul_sum, Fin.sum_univ_eq_sum_range (fun b => MarkovChain.binomRow m_born q b),
        MarkovChain.sum_binomRow, mul_one]
    simp_rw [hin, ← mul_sum]
    rw [Fin.sum_univ_eq_sum_range (fun s => hypergeomRow n k.val m_surv s *
        ((s : ℝ) - (m_surv : ℝ) * x) ^ 2),
      hypergeom_centered_two hn hk hm]
    ring
  have hS2 : ∑ s : Fin (m_surv + 1), ∑ b : Fin (m_born + 1),
      (2 / (n : ℝ) ^ 2) *
        (hypergeomRow n k.val m_surv s.val * ((s.val : ℝ) - (m_surv : ℝ) * x)) *
        (MarkovChain.binomRow m_born q b.val * ((b.val : ℝ) - (m_born : ℝ) * q)) = 0 := by
    refine Finset.sum_eq_zero fun s _ => ?_
    rw [← mul_sum,
      Fin.sum_univ_eq_sum_range (fun b => MarkovChain.binomRow m_born q b *
        ((b : ℝ) - (m_born : ℝ) * q)),
      MarkovChain.sum_binomRow_central, mul_zero]
  have hS3 : ∑ s : Fin (m_surv + 1), ∑ b : Fin (m_born + 1),
      (1 / (n : ℝ) ^ 2) * hypergeomRow n k.val m_surv s.val *
        (MarkovChain.binomRow m_born q b.val * ((b.val : ℝ) - (m_born : ℝ) * q) ^ 2) =
      ((m_born : ℝ) * q * (1 - q)) / (n : ℝ) ^ 2 := by
    have hin : ∀ s : Fin (m_surv + 1), ∑ b : Fin (m_born + 1),
        (1 / (n : ℝ) ^ 2) * hypergeomRow n k.val m_surv s.val *
          (MarkovChain.binomRow m_born q b.val * ((b.val : ℝ) - (m_born : ℝ) * q) ^ 2) =
        ((1 / (n : ℝ) ^ 2) * ((m_born : ℝ) * q * (1 - q))) *
          hypergeomRow n k.val m_surv s.val := by
      intro s
      rw [← mul_sum,
        Fin.sum_univ_eq_sum_range (fun b => MarkovChain.binomRow m_born q b *
          ((b : ℝ) - (m_born : ℝ) * q) ^ 2),
        MarkovChain.sum_binomRow_central_sq]
      ring
    simp_rw [hin, ← mul_sum,
      Fin.sum_univ_eq_sum_range (fun s => hypergeomRow n k.val m_surv s),
      hypergeomRow_sum_one hk hm, mul_one]
    ring
  rw [hS1, hS2, hS3, add_zero]
  ring

private theorem overlapTrueDemeRow_centered_two_err {n : ℕ} (hn : 2 ≤ n) {p q : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (k : Fin (n + 1)) :
    let x : ℝ := ((k : ℕ) : ℝ) / (n : ℝ)
    |∑ j : Fin (n + 1),
        overlapTrueDemeRow n p q k j *
          (((j : ℕ) : ℝ) / (n : ℝ) - overlapTrueDemeMean n p q k) ^ 2 -
      (p * (1 - p) * x * (1 - x) + (1 - p) * q * (1 - q)) / (n : ℝ)| ≤ 1 / (n : ℝ) ^ 2 := by
  intro x
  rw [overlapTrueDemeRow_centered_two hn hp1 q k]
  set m_surv : ℕ := ⌊p * (n : ℝ)⌋₊
  set m_born : ℕ := n - m_surv
  have hm : m_surv ≤ n := floor_mul_le_nat hp1
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn0 : (n : ℝ) ≠ 0 := hnpos.ne'
  have hn2r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn1pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hn1cast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have hmborn_cast : (m_born : ℝ) = (n : ℝ) - (m_surv : ℝ) := Nat.cast_sub hm
  set pn : ℝ := (m_surv : ℝ) / (n : ℝ)
  have hpn0 : 0 ≤ pn := by dsimp [pn]; positivity
  have hpn1 : pn ≤ 1 := by
    dsimp [pn]; exact (div_le_one hnpos).mpr (by exact_mod_cast hm)
  have hpn_le_p : pn ≤ p := by
    dsimp [pn]
    exact (div_le_iff₀ hnpos).mpr (Nat.floor_le (mul_nonneg hp0 hnpos.le))
  have hp_sub_pn : p - pn ≤ 1 / (n : ℝ) := by
    have hlt := Nat.lt_floor_add_one (p * (n : ℝ))
    have h1 : p * (n : ℝ) - (m_surv : ℝ) ≤ 1 := by dsimp [m_surv]; linarith
    have heq : p - pn = (p * (n : ℝ) - (m_surv : ℝ)) / (n : ℝ) := by
      dsimp [pn]; field_simp
    rw [heq]
    exact div_le_div_of_nonneg_right h1 hnpos.le
  have hpn_err : |pn - p| ≤ 1 / (n : ℝ) :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have hsplit :
      ((m_surv : ℝ) * (m_born : ℝ) / ((n - 1 : ℕ) : ℝ) * x * (1 - x) +
          (m_born : ℝ) * q * (1 - q)) / (n : ℝ) ^ 2 -
        (p * (1 - p) * x * (1 - x) + (1 - p) * q * (1 - q)) / (n : ℝ) =
      (((n : ℝ) / ((n : ℝ) - 1) * pn * (1 - pn) - p * (1 - p)) * (x * (1 - x)) +
        ((1 - pn) - (1 - p)) * (q * (1 - q))) / (n : ℝ) := by
    rw [hn1cast, hmborn_cast]
    dsimp only [pn]
    have hn10 : (n : ℝ) - 1 ≠ 0 := hn1pos.ne'
    field_simp
    ring
  rw [hsplit, abs_div, abs_of_pos hnpos]
  have hx := MarkovChain.freq_mem_Icc (by omega : 1 ≤ n) k
  have hxprod0 : 0 ≤ x * (1 - x) := mul_nonneg hx.1 (by linarith [hx.2])
  have hxprod4 : x * (1 - x) ≤ 1 / 4 := by nlinarith [sq_nonneg (x - 1 / 2)]
  have hqprod0 : 0 ≤ q * (1 - q) := mul_nonneg hq0 (by linarith)
  have hqprod4 : q * (1 - q) ≤ 1 / 4 := by nlinarith [sq_nonneg (q - 1 / 2)]
  have hpnprod0 : 0 ≤ pn * (1 - pn) := mul_nonneg hpn0 (by linarith)
  have hpnprod4 : pn * (1 - pn) ≤ 1 / 4 := by nlinarith [sq_nonneg (pn - 1 / 2)]
  have hpart1 : |(n : ℝ) / ((n : ℝ) - 1) * pn * (1 - pn) - p * (1 - p)| ≤
      (3 / 2) / (n : ℝ) := by
    have heq : (n : ℝ) / ((n : ℝ) - 1) * pn * (1 - pn) - p * (1 - p) =
        (1 / ((n : ℝ) - 1)) * (pn * (1 - pn)) + (1 - pn - p) * (pn - p) := by
      have hn10 : (n : ℝ) - 1 ≠ 0 := hn1pos.ne'
      field_simp; ring
    rw [heq]
    have ha : |(1 / ((n : ℝ) - 1)) * (pn * (1 - pn))| ≤ (1 / 2) / (n : ℝ) := by
      rw [abs_of_nonneg (by positivity)]
      have h1 : 1 / ((n : ℝ) - 1) ≤ 2 / (n : ℝ) := by
        rw [div_le_div_iff₀ hn1pos hnpos]; linarith
      calc _ ≤ (2 / (n : ℝ)) * (1 / 4) :=
            mul_le_mul h1 hpnprod4 hpnprod0 (by positivity)
        _ = (1 / 2) / (n : ℝ) := by ring
    have hb : |(1 - pn - p) * (pn - p)| ≤ 1 / (n : ℝ) := by
      rw [abs_mul]
      have h1 : |1 - pn - p| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      exact (mul_le_of_le_one_left (abs_nonneg _) h1).trans hpn_err
    have htr := abs_add_le ((1 / ((n : ℝ) - 1)) * (pn * (1 - pn))) ((1 - pn - p) * (pn - p))
    linarith [show (1 / 2) / (n : ℝ) + 1 / (n : ℝ) = (3 / 2) / (n : ℝ) by ring]
  have hnum : |((n : ℝ) / ((n : ℝ) - 1) * pn * (1 - pn) - p * (1 - p)) * (x * (1 - x)) +
      ((1 - pn) - (1 - p)) * (q * (1 - q))| ≤ 1 / (n : ℝ) := by
    have ht1 : |((n : ℝ) / ((n : ℝ) - 1) * pn * (1 - pn) - p * (1 - p)) * (x * (1 - x))| ≤
        (3 / 8) / (n : ℝ) := by
      rw [abs_mul, abs_of_nonneg hxprod0]
      calc _ ≤ ((3 / 2) / (n : ℝ)) * (1 / 4) :=
            mul_le_mul hpart1 hxprod4 hxprod0 (by positivity)
        _ = (3 / 8) / (n : ℝ) := by ring
    have ht2 : |((1 - pn) - (1 - p)) * (q * (1 - q))| ≤ (1 / 4) / (n : ℝ) := by
      rw [show (1 - pn) - (1 - p) = -(pn - p) by ring, abs_mul, abs_neg, abs_of_nonneg hqprod0]
      calc _ ≤ (1 / (n : ℝ)) * (1 / 4) :=
            mul_le_mul hpn_err hqprod4 hqprod0 (by positivity)
        _ = (1 / 4) / (n : ℝ) := by ring
    have htr := abs_add_le
      (((n : ℝ) / ((n : ℝ) - 1) * pn * (1 - pn) - p * (1 - p)) * (x * (1 - x)))
      (((1 - pn) - (1 - p)) * (q * (1 - q)))
    have hle : (3 / 8) / (n : ℝ) + (1 / 4) / (n : ℝ) ≤ 1 / (n : ℝ) := by
      have : (3 / 8) / (n : ℝ) + (1 / 4) / (n : ℝ) = (5 / 8) / (n : ℝ) := by ring
      rw [this]
      exact div_le_div_of_nonneg_right (by norm_num) hnpos.le
    linarith
  calc _ ≤ (1 / (n : ℝ)) / (n : ℝ) := div_le_div_of_nonneg_right hnum hnpos.le
    _ = 1 / (n : ℝ) ^ 2 := by rw [div_div, sq]

private theorem overlapTrueDemeRow_centered_three_abs_le {n : ℕ} (hn : 2 ≤ n) {p q : ℝ}
    (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (k : Fin (n + 1)) :
    |∑ j : Fin (n + 1),
      overlapTrueDemeRow n p q k j *
        (((j : ℕ) : ℝ) / (n : ℝ) - overlapTrueDemeMean n p q k) ^ 3| ≤ 5 / (n : ℝ) ^ 2 := by
  set m_surv : ℕ := ⌊p * (n : ℝ)⌋₊
  set m_born : ℕ := n - m_surv
  set x : ℝ := ((k : ℕ) : ℝ) / (n : ℝ)
  have hm : m_surv ≤ n := floor_mul_le_nat hp1
  have hk : k.val ≤ n := Nat.le_of_lt_succ k.isLt
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn0 : (n : ℝ) ≠ 0 := hnpos.ne'
  rw [overlapTrueDemeRow_expect hp1 q k]
  have hsplit : ∀ (s : Fin (m_surv + 1)) (b : Fin (m_born + 1)),
      hypergeomRow n k.val m_surv s.val * MarkovChain.binomRow m_born q b.val *
        (((s.val + b.val : ℕ) : ℝ) / (n : ℝ) - overlapTrueDemeMean n p q k) ^ 3 =
      (1 / (n : ℝ) ^ 3) *
          (hypergeomRow n k.val m_surv s.val * ((s.val : ℝ) - (m_surv : ℝ) * x) ^ 3) *
          MarkovChain.binomRow m_born q b.val +
        (3 / (n : ℝ) ^ 3) *
          (hypergeomRow n k.val m_surv s.val * ((s.val : ℝ) - (m_surv : ℝ) * x) ^ 2) *
          (MarkovChain.binomRow m_born q b.val * ((b.val : ℝ) - (m_born : ℝ) * q)) +
        (3 / (n : ℝ) ^ 3) *
          (hypergeomRow n k.val m_surv s.val * ((s.val : ℝ) - (m_surv : ℝ) * x)) *
          (MarkovChain.binomRow m_born q b.val * ((b.val : ℝ) - (m_born : ℝ) * q) ^ 2) +
        (1 / (n : ℝ) ^ 3) * hypergeomRow n k.val m_surv s.val *
          (MarkovChain.binomRow m_born q b.val * ((b.val : ℝ) - (m_born : ℝ) * q) ^ 3) := by
    intro s b
    have hdiff : ((s.val + b.val : ℕ) : ℝ) / (n : ℝ) - overlapTrueDemeMean n p q k =
        (((s.val : ℝ) - (m_surv : ℝ) * x) + ((b.val : ℝ) - (m_born : ℝ) * q)) / (n : ℝ) := by
      dsimp only [overlapTrueDemeMean, m_surv, m_born, x]; push_cast; field_simp; ring
    rw [hdiff, div_pow]
    ring
  rw [Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun b _ => hsplit s b]
  simp_rw [sum_add_distrib]
  have hS1 : ∑ s : Fin (m_surv + 1), ∑ b : Fin (m_born + 1),
      (1 / (n : ℝ) ^ 3) *
        (hypergeomRow n k.val m_surv s.val * ((s.val : ℝ) - (m_surv : ℝ) * x) ^ 3) *
        MarkovChain.binomRow m_born q b.val =
      (1 / (n : ℝ) ^ 3) * ∑ s ∈ range (m_surv + 1),
        hypergeomRow n k.val m_surv s * ((s : ℝ) - (m_surv : ℝ) * x) ^ 3 := by
    have hin : ∀ s : Fin (m_surv + 1), ∑ b : Fin (m_born + 1),
        (1 / (n : ℝ) ^ 3) *
          (hypergeomRow n k.val m_surv s.val * ((s.val : ℝ) - (m_surv : ℝ) * x) ^ 3) *
          MarkovChain.binomRow m_born q b.val =
        (1 / (n : ℝ) ^ 3) *
          (hypergeomRow n k.val m_surv s.val * ((s.val : ℝ) - (m_surv : ℝ) * x) ^ 3) := by
      intro s
      rw [← mul_sum, Fin.sum_univ_eq_sum_range (fun b => MarkovChain.binomRow m_born q b),
        MarkovChain.sum_binomRow, mul_one]
    simp_rw [hin, ← mul_sum]
    rw [Fin.sum_univ_eq_sum_range (fun s => hypergeomRow n k.val m_surv s *
      ((s : ℝ) - (m_surv : ℝ) * x) ^ 3)]
  have hS2 : ∑ s : Fin (m_surv + 1), ∑ b : Fin (m_born + 1),
      (3 / (n : ℝ) ^ 3) *
        (hypergeomRow n k.val m_surv s.val * ((s.val : ℝ) - (m_surv : ℝ) * x) ^ 2) *
        (MarkovChain.binomRow m_born q b.val * ((b.val : ℝ) - (m_born : ℝ) * q)) = 0 := by
    refine Finset.sum_eq_zero fun s _ => ?_
    rw [← mul_sum,
      Fin.sum_univ_eq_sum_range (fun b => MarkovChain.binomRow m_born q b *
        ((b : ℝ) - (m_born : ℝ) * q)),
      MarkovChain.sum_binomRow_central, mul_zero]
  have hS3 : ∑ s : Fin (m_surv + 1), ∑ b : Fin (m_born + 1),
      (3 / (n : ℝ) ^ 3) *
        (hypergeomRow n k.val m_surv s.val * ((s.val : ℝ) - (m_surv : ℝ) * x)) *
        (MarkovChain.binomRow m_born q b.val * ((b.val : ℝ) - (m_born : ℝ) * q) ^ 2) = 0 := by
    have hin : ∀ s : Fin (m_surv + 1), ∑ b : Fin (m_born + 1),
        (3 / (n : ℝ) ^ 3) *
          (hypergeomRow n k.val m_surv s.val * ((s.val : ℝ) - (m_surv : ℝ) * x)) *
          (MarkovChain.binomRow m_born q b.val * ((b.val : ℝ) - (m_born : ℝ) * q) ^ 2) =
        ((3 / (n : ℝ) ^ 3) * ((m_born : ℝ) * q * (1 - q))) *
          (hypergeomRow n k.val m_surv s.val * ((s.val : ℝ) - (m_surv : ℝ) * x)) := by
      intro s
      rw [← mul_sum,
        Fin.sum_univ_eq_sum_range (fun b => MarkovChain.binomRow m_born q b *
          ((b : ℝ) - (m_born : ℝ) * q) ^ 2),
        MarkovChain.sum_binomRow_central_sq]
      ring
    simp_rw [hin, ← mul_sum]
    rw [Fin.sum_univ_eq_sum_range (fun s => hypergeomRow n k.val m_surv s *
        ((s : ℝ) - (m_surv : ℝ) * x)),
      hypergeom_centered_one (by omega) hk hm, mul_zero]
  have hS4 : ∑ s : Fin (m_surv + 1), ∑ b : Fin (m_born + 1),
      (1 / (n : ℝ) ^ 3) * hypergeomRow n k.val m_surv s.val *
        (MarkovChain.binomRow m_born q b.val * ((b.val : ℝ) - (m_born : ℝ) * q) ^ 3) =
      (1 / (n : ℝ) ^ 3) * ((m_born : ℝ) * q * (1 - q) * (1 - 2 * q)) := by
    have hin : ∀ s : Fin (m_surv + 1), ∑ b : Fin (m_born + 1),
        (1 / (n : ℝ) ^ 3) * hypergeomRow n k.val m_surv s.val *
          (MarkovChain.binomRow m_born q b.val * ((b.val : ℝ) - (m_born : ℝ) * q) ^ 3) =
        ((1 / (n : ℝ) ^ 3) * ((m_born : ℝ) * q * (1 - q) * (1 - 2 * q))) *
          hypergeomRow n k.val m_surv s.val := by
      intro s
      rw [← mul_sum,
        Fin.sum_univ_eq_sum_range (fun b => MarkovChain.binomRow m_born q b *
          ((b : ℝ) - (m_born : ℝ) * q) ^ 3),
        MarkovChain.sum_binomRow_central_cube]
      ring
    simp_rw [hin, ← mul_sum,
      Fin.sum_univ_eq_sum_range (fun s => hypergeomRow n k.val m_surv s),
      hypergeomRow_sum_one hk hm, mul_one]
  rw [hS1, hS2, hS3, hS4, add_zero, add_zero]
  have hA : |(1 / (n : ℝ) ^ 3) * ∑ s ∈ range (m_surv + 1),
      hypergeomRow n k.val m_surv s * ((s : ℝ) - (m_surv : ℝ) * x) ^ 3| ≤ 4 / (n : ℝ) ^ 2 := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    calc _ ≤ (1 / (n : ℝ) ^ 3) * (4 * (n : ℝ)) :=
          mul_le_mul_of_nonneg_left (hypergeom_centered_three_abs_le hn hk hm) (by positivity)
      _ = 4 / (n : ℝ) ^ 2 := by field_simp
  have hB : |(1 / (n : ℝ) ^ 3) * ((m_born : ℝ) * q * (1 - q) * (1 - 2 * q))| ≤ 1 / (n : ℝ) ^ 2 := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    have hmb : (m_born : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n m_surv
    have hqprod0 : 0 ≤ q * (1 - q) := mul_nonneg hq0 (by linarith)
    have hqprod1 : q * (1 - q) ≤ 1 := by nlinarith [sq_nonneg (q - 1 / 2)]
    have h12 : |1 - 2 * q| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hcub : |(m_born : ℝ) * q * (1 - q) * (1 - 2 * q)| ≤ (n : ℝ) := by
      have heq : (m_born : ℝ) * q * (1 - q) * (1 - 2 * q) =
          (m_born : ℝ) * (q * (1 - q)) * (1 - 2 * q) := by ring
      rw [heq, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg hqprod0]
      calc _ ≤ (n : ℝ) * 1 * 1 :=
            mul_le_mul (mul_le_mul hmb hqprod1 hqprod0 hnpos.le) h12 (abs_nonneg _) (by positivity)
        _ = (n : ℝ) := by ring
    calc _ ≤ (1 / (n : ℝ) ^ 3) * (n : ℝ) := mul_le_mul_of_nonneg_left hcub (by positivity)
      _ = 1 / (n : ℝ) ^ 2 := by field_simp
  have htr := abs_add_le
    ((1 / (n : ℝ) ^ 3) * ∑ s ∈ range (m_surv + 1),
      hypergeomRow n k.val m_surv s * ((s : ℝ) - (m_surv : ℝ) * x) ^ 3)
    ((1 / (n : ℝ) ^ 3) * ((m_born : ℝ) * q * (1 - q) * (1 - 2 * q)))
  have h5 : 4 / (n : ℝ) ^ 2 + 1 / (n : ℝ) ^ 2 = 5 / (n : ℝ) ^ 2 := by ring
  linarith

private theorem overlapTrueDemeRow_centered_four_le {n : ℕ} (hn : 2 ≤ n) {p q : ℝ}
    (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (k : Fin (n + 1)) :
    ∑ j : Fin (n + 1),
      overlapTrueDemeRow n p q k j *
        (((j : ℕ) : ℝ) / (n : ℝ) - overlapTrueDemeMean n p q k) ^ 4 ≤ 80 / (n : ℝ) ^ 2 := by
  set m_surv : ℕ := ⌊p * (n : ℝ)⌋₊
  set m_born : ℕ := n - m_surv
  set x : ℝ := ((k : ℕ) : ℝ) / (n : ℝ)
  have hm : m_surv ≤ n := floor_mul_le_nat hp1
  have hk : k.val ≤ n := Nat.le_of_lt_succ k.isLt
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn0 : (n : ℝ) ≠ 0 := hnpos.ne'
  have hpow4 : ∀ a b : ℝ, (a + b) ^ 4 ≤ 8 * (a ^ 4 + b ^ 4) := fun a b => by
    have h1 : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by nlinarith [sq_nonneg (a - b)]
    have h2 : (a ^ 2 + b ^ 2) ^ 2 ≤ 2 * (a ^ 4 + b ^ 4) := by nlinarith [sq_nonneg (a ^ 2 - b ^ 2)]
    have h3 : (a + b) ^ 4 = ((a + b) ^ 2) ^ 2 := by ring
    rw [h3]
    calc ((a + b) ^ 2) ^ 2 ≤ (2 * (a ^ 2 + b ^ 2)) ^ 2 :=
          pow_le_pow_left₀ (sq_nonneg _) h1 2
      _ = 4 * (a ^ 2 + b ^ 2) ^ 2 := by ring
      _ ≤ 4 * (2 * (a ^ 4 + b ^ 4)) := by linarith
      _ = 8 * (a ^ 4 + b ^ 4) := by ring
  rw [overlapTrueDemeRow_expect hp1 q k]
  calc ∑ s : Fin (m_surv + 1), ∑ b : Fin (m_born + 1),
        hypergeomRow n k.val m_surv s.val * MarkovChain.binomRow m_born q b.val *
          (((s.val + b.val : ℕ) : ℝ) / (n : ℝ) - overlapTrueDemeMean n p q k) ^ 4
      ≤ ∑ s : Fin (m_surv + 1), ∑ b : Fin (m_born + 1),
          hypergeomRow n k.val m_surv s.val * MarkovChain.binomRow m_born q b.val *
            (8 / (n : ℝ) ^ 4 * (((s.val : ℝ) - (m_surv : ℝ) * x) ^ 4 +
              ((b.val : ℝ) - (m_born : ℝ) * q) ^ 4)) := by
        refine Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun b _ => ?_
        have hdiff : ((s.val + b.val : ℕ) : ℝ) / (n : ℝ) - overlapTrueDemeMean n p q k =
            (((s.val : ℝ) - (m_surv : ℝ) * x) + ((b.val : ℝ) - (m_born : ℝ) * q)) / (n : ℝ) := by
          dsimp only [overlapTrueDemeMean, m_surv, m_born, x]; push_cast; field_simp; ring
        have hle : (((s.val + b.val : ℕ) : ℝ) / (n : ℝ) - overlapTrueDemeMean n p q k) ^ 4 ≤
            8 / (n : ℝ) ^ 4 * (((s.val : ℝ) - (m_surv : ℝ) * x) ^ 4 +
              ((b.val : ℝ) - (m_born : ℝ) * q) ^ 4) := by
          rw [hdiff, div_pow]
          have h4 := hpow4 ((s.val : ℝ) - (m_surv : ℝ) * x) ((b.val : ℝ) - (m_born : ℝ) * q)
          calc _ ≤ (8 * (((s.val : ℝ) - (m_surv : ℝ) * x) ^ 4 +
                ((b.val : ℝ) - (m_born : ℝ) * q) ^ 4)) / (n : ℝ) ^ 4 :=
                div_le_div_of_nonneg_right h4 (by positivity)
            _ = _ := by ring
        exact mul_le_mul_of_nonneg_left hle
          (mul_nonneg (hypergeomRow_nonneg _ _ _ _) (MarkovChain.binomRow_nonneg hq0 hq1 _))
    _ = 8 / (n : ℝ) ^ 4 *
          ((∑ s ∈ range (m_surv + 1),
            hypergeomRow n k.val m_surv s * ((s : ℝ) - (m_surv : ℝ) * x) ^ 4) +
          (∑ b ∈ range (m_born + 1),
            MarkovChain.binomRow m_born q b * ((b : ℝ) - (m_born : ℝ) * q) ^ 4)) := by
        have hsp : ∀ (s : Fin (m_surv + 1)) (b : Fin (m_born + 1)),
            hypergeomRow n k.val m_surv s.val * MarkovChain.binomRow m_born q b.val *
              (8 / (n : ℝ) ^ 4 * (((s.val : ℝ) - (m_surv : ℝ) * x) ^ 4 +
                ((b.val : ℝ) - (m_born : ℝ) * q) ^ 4)) =
            (8 / (n : ℝ) ^ 4) *
              (hypergeomRow n k.val m_surv s.val * ((s.val : ℝ) - (m_surv : ℝ) * x) ^ 4) *
              MarkovChain.binomRow m_born q b.val +
            (8 / (n : ℝ) ^ 4) * hypergeomRow n k.val m_surv s.val *
              (MarkovChain.binomRow m_born q b.val * ((b.val : ℝ) - (m_born : ℝ) * q) ^ 4) :=
          fun s b => by ring
        simp_rw [hsp, sum_add_distrib]
        have h1 : ∑ s : Fin (m_surv + 1), ∑ b : Fin (m_born + 1),
            (8 / (n : ℝ) ^ 4) *
              (hypergeomRow n k.val m_surv s.val * ((s.val : ℝ) - (m_surv : ℝ) * x) ^ 4) *
              MarkovChain.binomRow m_born q b.val =
            8 / (n : ℝ) ^ 4 * ∑ s ∈ range (m_surv + 1),
              hypergeomRow n k.val m_surv s * ((s : ℝ) - (m_surv : ℝ) * x) ^ 4 := by
          have hin : ∀ s : Fin (m_surv + 1), ∑ b : Fin (m_born + 1),
              (8 / (n : ℝ) ^ 4) *
                (hypergeomRow n k.val m_surv s.val * ((s.val : ℝ) - (m_surv : ℝ) * x) ^ 4) *
                MarkovChain.binomRow m_born q b.val =
              (8 / (n : ℝ) ^ 4) *
                (hypergeomRow n k.val m_surv s.val * ((s.val : ℝ) - (m_surv : ℝ) * x) ^ 4) := by
            intro s
            rw [← mul_sum, Fin.sum_univ_eq_sum_range (fun b => MarkovChain.binomRow m_born q b),
              MarkovChain.sum_binomRow, mul_one]
          simp_rw [hin, ← mul_sum]
          rw [Fin.sum_univ_eq_sum_range (fun s => hypergeomRow n k.val m_surv s *
            ((s : ℝ) - (m_surv : ℝ) * x) ^ 4)]
        have h2 : ∑ s : Fin (m_surv + 1), ∑ b : Fin (m_born + 1),
            (8 / (n : ℝ) ^ 4) * hypergeomRow n k.val m_surv s.val *
              (MarkovChain.binomRow m_born q b.val * ((b.val : ℝ) - (m_born : ℝ) * q) ^ 4) =
            8 / (n : ℝ) ^ 4 * ∑ b ∈ range (m_born + 1),
              MarkovChain.binomRow m_born q b * ((b : ℝ) - (m_born : ℝ) * q) ^ 4 := by
          have hin : ∀ s : Fin (m_surv + 1), ∑ b : Fin (m_born + 1),
              (8 / (n : ℝ) ^ 4) * hypergeomRow n k.val m_surv s.val *
                (MarkovChain.binomRow m_born q b.val * ((b.val : ℝ) - (m_born : ℝ) * q) ^ 4) =
              ((8 / (n : ℝ) ^ 4) * ∑ b ∈ range (m_born + 1),
                MarkovChain.binomRow m_born q b * ((b : ℝ) - (m_born : ℝ) * q) ^ 4) *
                hypergeomRow n k.val m_surv s.val := by
            intro s
            rw [← mul_sum,
              Fin.sum_univ_eq_sum_range (fun b => MarkovChain.binomRow m_born q b *
                ((b : ℝ) - (m_born : ℝ) * q) ^ 4)]
            ring
          simp_rw [hin, ← mul_sum,
            Fin.sum_univ_eq_sum_range (fun s => hypergeomRow n k.val m_surv s),
            hypergeomRow_sum_one hk hm, mul_one]
        rw [h1, h2]
        ring
    _ ≤ 8 / (n : ℝ) ^ 4 * (9 * (n : ℝ) ^ 2 + (n : ℝ) ^ 2) := by
        refine mul_le_mul_of_nonneg_left (add_le_add (hypergeom_centered_four_le hn hk hm) ?_)
          (by positivity)
        rcases Nat.eq_zero_or_pos m_born with hmb0 | hmbpos
        · simp [hmb0]
        · have hf4 := MarkovChain.sum_binomRow_freq_sub_pow_four_le hmbpos hq0 hq1
          rw [MarkovChain.sum_binomRow_freq_sub_pow hmbpos] at hf4
          have hmb_pos : (0 : ℝ) < (m_born : ℝ) := Nat.cast_pos.mpr hmbpos
          have hle1 : ∑ b ∈ range (m_born + 1),
              MarkovChain.binomRow m_born q b * ((b : ℝ) - (m_born : ℝ) * q) ^ 4 ≤
              (3 / 16) * (m_born : ℝ) ^ 2 := by
            have hmul := (div_le_iff₀ (pow_pos hmb_pos 4)).mp hf4
            have heq : 3 / (16 * (m_born : ℝ) ^ 2) * (m_born : ℝ) ^ 4 =
                (3 / 16) * (m_born : ℝ) ^ 2 := by field_simp
            linarith
          have hmb_le : (m_born : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n m_surv
          have hsq : (m_born : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := pow_le_pow_left₀ hmb_pos.le hmb_le 2
          nlinarith
    _ = 80 / (n : ℝ) ^ 2 := by field_simp; ring

/-- Source: ewens2004, ch. 4; nagylaki1992, ch. 6. -/
noncomputable def islandOverlapTrueTrans {d : ℕ} (p M θ₁ θ₂ : ℝ) (ν : Fin d → ℕ) (N : ℕ)
    (k k' : IslandState d ν N) : ℝ :=
  ∏ i : Fin d,
    overlapTrueDemeRow (ν i * N) p (islandProb M θ₁ θ₂ N (islandGrid k) i) (k i) (k' i)

/-- Source: ewens2004, ch. 4; nagylaki1992, ch. 6. -/
noncomputable def islandOverlapTrueWFChain {d : ℕ} (p M θ₁ θ₂ : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p < 1) (ν : Fin d → ℕ) (N : ℕ) :
    MarkovChain.FinChain (IslandState d ν N) where
  P := islandOverlapTrueTrans p M θ₁ θ₂ ν N
  nonneg k k' := Finset.prod_nonneg fun i _ =>
    overlapTrueDemeRow_nonneg
      (islandProb_mem_Icc M θ₁ θ₂ N _ i).1 (islandProb_mem_Icc M θ₁ θ₂ N _ i).2 (k i) (k' i)
  row_sum k := by
    have _ := hp0
    dsimp only [islandOverlapTrueTrans]
    rw [← Fintype.prod_sum]
    exact Finset.prod_eq_one fun i _ => overlapTrueDemeRow_sum hp1.le _ _

private theorem islandOverlapTrueWF_expect_prod {d : ℕ} (p M θ₁ θ₂ : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p < 1) (ν : Fin d → ℕ) (N : ℕ)
    (k : IslandState d ν N) (g : ∀ i : Fin d, Fin (ν i * N + 1) → ℝ) :
    (islandOverlapTrueWFChain p M θ₁ θ₂ hp0 hp1 ν N).expect
      (fun k' => ∏ i : Fin d, g i (k' i)) k =
      ∏ i : Fin d, ∑ j : Fin (ν i * N + 1),
        overlapTrueDemeRow (ν i * N) p (islandProb M θ₁ θ₂ N (islandGrid k) i) (k i) j *
          g i j := by
  simp only [MarkovChain.FinChain.expect_apply, islandOverlapTrueWFChain, islandOverlapTrueTrans,
    ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun (i : Fin d) (j : Fin (ν i * N + 1)) =>
    overlapTrueDemeRow (ν i * N) p (islandProb M θ₁ θ₂ N (islandGrid k) i) (k i) j *
      g i j)).symm

private theorem islandOverlapTrueWF_expect_single {d : ℕ} (p M θ₁ θ₂ : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p < 1) (ν : Fin d → ℕ) (N : ℕ)
    (k : IslandState d ν N) (i₀ : Fin d) (psi : Fin (ν i₀ * N + 1) → ℝ) :
    (islandOverlapTrueWFChain p M θ₁ θ₂ hp0 hp1 ν N).expect (fun k' => psi (k' i₀)) k =
      ∑ j : Fin (ν i₀ * N + 1),
        overlapTrueDemeRow (ν i₀ * N) p (islandProb M θ₁ θ₂ N (islandGrid k) i₀) (k i₀) j *
          psi j := by
  let g : ∀ i : Fin d, Fin (ν i * N + 1) → ℝ := fun i j =>
    if h : i = i₀ then psi (cast (congrArg (fun r => Fin (ν r * N + 1)) h) j) else 1
  have hprod : ∀ k' : IslandState d ν N, (∏ i : Fin d, g i (k' i)) = psi (k' i₀) := by
    intro k'
    rw [Finset.prod_eq_single i₀]
    · simp [g]
    · intro i _ hi; simp [g, hi]
    · simp
  have heq : (fun k' : IslandState d ν N => psi (k' i₀)) =
      (fun k' : IslandState d ν N => ∏ i : Fin d, g i (k' i)) :=
    funext fun k' => (hprod k').symm
  rw [heq, islandOverlapTrueWF_expect_prod, Finset.prod_eq_single i₀]
  · simp [g]
  · intro i _ hi
    simp only [g, dite_eq_right hi, mul_one]
    exact overlapTrueDemeRow_sum hp1.le _ _
  · simp

private noncomputable def islandOverlapTrueMean {d : ℕ} (p M θ₁ θ₂ : ℝ) (ν : Fin d → ℕ) (N : ℕ)
    (k : IslandState d ν N) (i : Fin d) : ℝ :=
  overlapTrueDemeMean (ν i * N) p (islandProb M θ₁ θ₂ N (islandGrid k) i) (k i)

private theorem islandOverlapTrueWF_expect_centered_one {d : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1)
    (M θ₁ θ₂ : ℝ) {ν : Fin d → ℕ} (hν : ∀ i, 0 < ν i) {N : ℕ} (hN : 1 ≤ N)
    (k : IslandState d ν N) (i : Fin d) :
    (islandOverlapTrueWFChain p M θ₁ θ₂ hp0 hp1 ν N).expect
      (fun k' => islandGrid k' i - islandOverlapTrueMean p M θ₁ θ₂ ν N k i) k = 0 := by
  dsimp only [islandGrid, islandOverlapTrueMean]
  rw [islandOverlapTrueWF_expect_single p M θ₁ θ₂ hp0 hp1 ν N k i (fun m =>
    ((m : ℕ) : ℝ) / ((ν i * N : ℕ) : ℝ) -
      overlapTrueDemeMean (ν i * N) p (islandProb M θ₁ θ₂ N (islandGrid k) i) (k i))]
  exact overlapTrueDemeRow_centered_one (Nat.mul_le_mul (hν i) hN) hp1.le _ (k i)

private theorem islandOverlapTrueWF_expect_centered_two_diag_err {d : ℕ} {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p < 1) (M θ₁ θ₂ : ℝ) {ν : Fin d → ℕ} (hν : ∀ i, 0 < ν i)
    {N : ℕ} (hN : 2 ≤ N) (k : IslandState d ν N) (i : Fin d) :
    let x := islandGrid k
    let q := islandProb M θ₁ θ₂ N x
    |(islandOverlapTrueWFChain p M θ₁ θ₂ hp0 hp1 ν N).expect
        (fun k' => (islandGrid k' i - islandOverlapTrueMean p M θ₁ θ₂ ν N k i) ^ 2) k -
      (p * (1 - p) * x i * (1 - x i) + (1 - p) * q i * (1 - q i)) / ((ν i * N : ℕ) : ℝ)| ≤
      1 / ((ν i * N : ℕ) : ℝ) ^ 2 := by
  intro x q
  dsimp only [islandGrid, islandOverlapTrueMean]
  rw [islandOverlapTrueWF_expect_single p M θ₁ θ₂ hp0 hp1 ν N k i (fun m =>
    (((m : ℕ) : ℝ) / ((ν i * N : ℕ) : ℝ) -
      overlapTrueDemeMean (ν i * N) p (islandProb M θ₁ θ₂ N (islandGrid k) i) (k i)) ^ 2)]
  have hq := islandProb_mem_Icc M θ₁ θ₂ N (islandGrid k) i
  have h2 : 2 ≤ ν i * N := le_trans hN (Nat.le_mul_of_pos_left N (hν i))
  exact overlapTrueDemeRow_centered_two_err h2 hp0 hp1.le hq.1 hq.2 (k i)

private theorem islandOverlapTrueWF_expect_centered_two_offdiag {d : ℕ} {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p < 1) (M θ₁ θ₂ : ℝ) {ν : Fin d → ℕ} (hν : ∀ i, 0 < ν i)
    {N : ℕ} (hN : 1 ≤ N) (k : IslandState d ν N) {i j : Fin d} (hij : i ≠ j) :
    (islandOverlapTrueWFChain p M θ₁ θ₂ hp0 hp1 ν N).expect
      (fun k' => (islandGrid k' i - islandOverlapTrueMean p M θ₁ θ₂ ν N k i) *
        (islandGrid k' j - islandOverlapTrueMean p M θ₁ θ₂ ν N k j)) k = 0 := by
  let μ := islandOverlapTrueMean p M θ₁ θ₂ ν N k
  let g : ∀ l : Fin d, Fin (ν l * N + 1) → ℝ := fun l m =>
    if l = i ∨ l = j then ((m : ℕ) : ℝ) / ((ν l * N : ℕ) : ℝ) - μ l else 1
  have hfun : (fun k' : IslandState d ν N => (islandGrid k' i - μ i) * (islandGrid k' j - μ j)) =
      (fun k' => ∏ l : Fin d, g l (k' l)) := by
    funext k'
    rw [← Finset.mul_prod_erase univ (fun l => g l (k' l)) (mem_univ i)]
    have hjmem : j ∈ univ.erase i := mem_erase.mpr ⟨Ne.symm hij, mem_univ j⟩
    rw [← Finset.mul_prod_erase (univ.erase i) (fun l => g l (k' l)) hjmem]
    have hrest : ∏ l ∈ (univ.erase i).erase j, g l (k' l) = 1 := by
      refine Finset.prod_eq_one fun l hl => ?_
      have hlj : l ≠ j := (mem_erase.mp hl).1
      have hli : l ≠ i := (mem_erase.mp (mem_erase.mp hl).2).1
      simp [g, hli, hlj]
    rw [hrest, mul_one]
    simp [g, islandGrid]
  rw [hfun, islandOverlapTrueWF_expect_prod]
  refine Finset.prod_eq_zero (mem_univ i) ?_
  simp only [g, true_or, ite_true]
  exact overlapTrueDemeRow_centered_one (Nat.mul_le_mul (hν i) hN) hp1.le _ (k i)

private theorem islandOverlapTrueWF_expect_centered_three_abs_le {d : ℕ} {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p < 1) (M θ₁ θ₂ : ℝ) {ν : Fin d → ℕ} (hν : ∀ i, 0 < ν i)
    {N : ℕ} (hN : 2 ≤ N) (k : IslandState d ν N) (i j l : Fin d) :
    |(islandOverlapTrueWFChain p M θ₁ θ₂ hp0 hp1 ν N).expect
      (fun k' => (islandGrid k' i - islandOverlapTrueMean p M θ₁ θ₂ ν N k i) *
        (islandGrid k' j - islandOverlapTrueMean p M θ₁ θ₂ ν N k j) *
        (islandGrid k' l - islandOverlapTrueMean p M θ₁ θ₂ ν N k l)) k| ≤
      5 / (N : ℝ) ^ 2 := by
  let μ := islandOverlapTrueMean p M θ₁ θ₂ ν N k
  by_cases h1 : i = j ∧ j = l
  · rcases h1 with ⟨rfl, rfl⟩
    have hcu : (fun k' : IslandState d ν N =>
        (islandGrid k' i - μ i) * (islandGrid k' i - μ i) * (islandGrid k' i - μ i)) =
        (fun k' => (islandGrid k' i - μ i) ^ 3) := funext fun k' => by ring
    rw [hcu]
    dsimp only [islandGrid, μ, islandOverlapTrueMean]
    rw [islandOverlapTrueWF_expect_single p M θ₁ θ₂ hp0 hp1 ν N k i (fun m =>
      (((m : ℕ) : ℝ) / ((ν i * N : ℕ) : ℝ) -
        overlapTrueDemeMean (ν i * N) p (islandProb M θ₁ θ₂ N (islandGrid k) i) (k i)) ^ 3)]
    have hq := islandProb_mem_Icc M θ₁ θ₂ N (islandGrid k) i
    have h2 : 2 ≤ ν i * N := le_trans hN (Nat.le_mul_of_pos_left N (hν i))
    have hle := overlapTrueDemeRow_centered_three_abs_le h2 hp1.le hq.1 hq.2 (k i)
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    have hν1 : (1 : ℝ) ≤ (ν i : ℝ) := by exact_mod_cast hν i
    have hden : (N : ℝ) ^ 2 ≤ ((ν i * N : ℕ) : ℝ) ^ 2 := by
      push_cast; exact pow_le_pow_left₀ hNpos.le (by nlinarith) 2
    exact hle.trans (div_le_div_of_nonneg_left (by norm_num) (by positivity) hden)
  · have hzero : (islandOverlapTrueWFChain p M θ₁ θ₂ hp0 hp1 ν N).expect
        (fun k' => (islandGrid k' i - μ i) * (islandGrid k' j - μ j) *
          (islandGrid k' l - μ l)) k = 0 := by
      let g : ∀ r : Fin d, Fin (ν r * N + 1) → ℝ := fun r m =>
        (if r = i then ((m : ℕ) : ℝ) / ((ν r * N : ℕ) : ℝ) - μ r else 1) *
        (if r = j then ((m : ℕ) : ℝ) / ((ν r * N : ℕ) : ℝ) - μ r else 1) *
        (if r = l then ((m : ℕ) : ℝ) / ((ν r * N : ℕ) : ℝ) - μ r else 1)
      have hfun : (fun k' : IslandState d ν N =>
          (islandGrid k' i - μ i) * (islandGrid k' j - μ j) * (islandGrid k' l - μ l)) =
          (fun k' => ∏ r : Fin d, g r (k' r)) := by
        funext k'
        simp only [g, Finset.prod_mul_distrib, Finset.prod_ite_eq', mem_univ, ite_true, islandGrid]
      rw [hfun, islandOverlapTrueWF_expect_prod]
      have hN1 : 1 ≤ N := by omega
      by_cases hij : i = j
      · refine Finset.prod_eq_zero (mem_univ l) ?_
        have hli : l ≠ i := fun h => h1 ⟨hij, hij ▸ h.symm⟩
        have hlj : l ≠ j := fun h => h1 ⟨hij, h.symm⟩
        simp only [g, ite_eq_right hli, ite_eq_right hlj, ite_true, one_mul]
        exact overlapTrueDemeRow_centered_one (Nat.mul_le_mul (hν l) hN1) hp1.le _ (k l)
      · by_cases hil : i = l
        · refine Finset.prod_eq_zero (mem_univ j) ?_
          have hji : j ≠ i := Ne.symm hij
          have hjl : j ≠ l := fun h => hij (hil.trans h.symm)
          simp only [g, ite_eq_right hji, ite_eq_right hjl, ite_true, one_mul, mul_one]
          exact overlapTrueDemeRow_centered_one (Nat.mul_le_mul (hν j) hN1) hp1.le _ (k j)
        · refine Finset.prod_eq_zero (mem_univ i) ?_
          simp only [g, ite_eq_right hij, ite_eq_right hil, ite_true, mul_one]
          exact overlapTrueDemeRow_centered_one (Nat.mul_le_mul (hν i) hN1) hp1.le _ (k i)
    rw [hzero, abs_zero]
    positivity

private theorem islandOverlapTrueWF_expect_centered_four_le {d : ℕ} {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p < 1) (M θ₁ θ₂ : ℝ) {ν : Fin d → ℕ} (hν : ∀ i, 0 < ν i)
    {N : ℕ} (hN : 2 ≤ N) (k : IslandState d ν N) (i : Fin d) :
    (islandOverlapTrueWFChain p M θ₁ θ₂ hp0 hp1 ν N).expect
      (fun k' => (islandGrid k' i - islandOverlapTrueMean p M θ₁ θ₂ ν N k i) ^ 4) k ≤
      80 / (N : ℝ) ^ 2 := by
  dsimp only [islandGrid, islandOverlapTrueMean]
  rw [islandOverlapTrueWF_expect_single p M θ₁ θ₂ hp0 hp1 ν N k i (fun m =>
    (((m : ℕ) : ℝ) / ((ν i * N : ℕ) : ℝ) -
      overlapTrueDemeMean (ν i * N) p (islandProb M θ₁ θ₂ N (islandGrid k) i) (k i)) ^ 4)]
  have hq := islandProb_mem_Icc M θ₁ θ₂ N (islandGrid k) i
  have h2 : 2 ≤ ν i * N := le_trans hN (Nat.le_mul_of_pos_left N (hν i))
  have hle := overlapTrueDemeRow_centered_four_le h2 hp1.le hq.1 hq.2 (k i)
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hν1 : (1 : ℝ) ≤ (ν i : ℝ) := by exact_mod_cast hν i
  have hden : (N : ℝ) ^ 2 ≤ ((ν i * N : ℕ) : ℝ) ^ 2 := by
    push_cast; exact pow_le_pow_left₀ hNpos.le (by nlinarith) 2
  exact hle.trans (div_le_div_of_nonneg_left (by norm_num) (by positivity) hden)

/-- Source: ewens2004, ch. 4; nagylaki1992, ch. 6. -/
noncomputable def islandOverlapTrueGen {d : ℕ} (p M θ₁ θ₂ : ℝ) (ν : Fin d → ℕ)
    (f : MvPolynomial (Fin d) ℝ) (x : Fin d → ℝ) : ℝ :=
  (∑ i : Fin d, (1 - p) * islandDrift M θ₁ θ₂ x i * eval x (pderiv i f)) +
    ∑ i : Fin d,
      ((1 - p ^ 2) * x i * (1 - x i) / (2 * (ν i : ℝ))) * eval x (pderiv i (pderiv i f))

/-- Source: ewens2004, ch. 4; ethier_kurtz1986, ch. 4. -/
noncomputable def islandOverlapTrueGenFn {d : ℕ} (p M θ₁ θ₂ : ℝ) (ν : Fin d → ℕ)
    (g : (Fin d → ℝ) → ℝ) : (Fin d → ℝ) → ℝ :=
  open scoped Classical in
  if h : g ∈ mvPolyFunctions (Fin d) then
    islandOverlapTrueGen p M θ₁ θ₂ ν (Classical.choose h)
  else 0

/-- Source: ewens2004, ch. 4; ethier_kurtz1986, ch. 4. -/
theorem islandOverlapTrueGenFn_eval {d : ℕ} (p M θ₁ θ₂ : ℝ) (ν : Fin d → ℕ)
    (f : MvPolynomial (Fin d) ℝ) :
    islandOverlapTrueGenFn p M θ₁ θ₂ ν (fun x => eval x f) =
      islandOverlapTrueGen p M θ₁ θ₂ ν f := by
  classical
  have hmem : (fun x => eval x f) ∈ mvPolyFunctions (Fin d) := ⟨f, rfl⟩
  simp only [islandOverlapTrueGenFn, dite_eq_left hmem]
  rw [mvPoly_eval_injective (Classical.choose_spec hmem)]

set_option maxHeartbeats 800000 in
/-- Source: ewens2004, ch. 4; nagylaki1992, ch. 6; ethier_kurtz1986, ch. 4. -/
theorem islandOverlapTrueWF_generatorError_le {d : ℕ} (hd : 0 < d) {p M θ₁ θ₂ : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p < 1) (hM : 0 ≤ M) (hθ₁ : 0 ≤ θ₁) (hθ₂ : 0 ≤ θ₂)
    {ν : Fin d → ℕ} (hν : ∀ i, 0 < ν i) (f : MvPolynomial (Fin d) ℝ) :
    ∃ C ≥ 0, ∀ᶠ N in atTop, ∀ k : IslandState d ν N,
      |(N : ℝ) * ((islandOverlapTrueWFChain p M θ₁ θ₂ hp0 hp1 ν N).expect
          (fun k' => eval (islandGrid k') f) k - eval (islandGrid k) f) -
        islandOverlapTrueGen p M θ₁ θ₂ ν f (islandGrid k)| ≤ C / (N : ℝ) := by
  obtain ⟨C1, hC1, ht1⟩ := mvPoly_taylor1_unitCube f
  obtain ⟨C3, hC3, ht3⟩ := mvPoly_taylor3_unitCube f
  have hLip2 : ∀ i : Fin d, ∃ L ≥ 0, ∀ x ∈ unitCube (Fin d), ∀ y ∈ unitCube (Fin d),
      |eval y (pderiv i (pderiv i f)) - eval x (pderiv i (pderiv i f))| ≤
        L * ∑ j, |y j - x j| := fun i => mvPoly_lipschitz_unitCube (pderiv i (pderiv i f))
  choose L2 hL20 hL2 using hLip2
  obtain ⟨B1, hB1def⟩ : ∃ B1 : ℝ, B1 = ∑ i : Fin d, mvPolyCoeffNorm (pderiv i f) := ⟨_, rfl⟩
  obtain ⟨B2, hB2def⟩ : ∃ B2 : ℝ, B2 = ∑ i : Fin d, mvPolyCoeffNorm (pderiv i (pderiv i f)) :=
    ⟨_, rfl⟩
  obtain ⟨B3, hB3def⟩ : ∃ B3 : ℝ, B3 = ∑ i : Fin d, ∑ j : Fin d, ∑ l : Fin d,
      mvPolyCoeffNorm (pderiv l (pderiv j (pderiv i f))) := ⟨_, rfl⟩
  obtain ⟨L2max, hL2maxdef⟩ : ∃ L2max : ℝ, L2max = ∑ i : Fin d, L2 i := ⟨_, rfl⟩
  obtain ⟨Dmax, hDmaxdef⟩ : ∃ Dmax : ℝ, Dmax = M + θ₁ / 2 + θ₂ / 2 := ⟨_, rfl⟩
  obtain ⟨Kdrift, hKdriftdef⟩ : ∃ Kdrift : ℝ, Kdrift = M * (θ₁ + θ₂) / 2 := ⟨_, rfl⟩
  obtain ⟨Kstep, hKstepdef⟩ : ∃ Kstep : ℝ, Kstep = Dmax + Kdrift := ⟨_, rfl⟩
  have hB1 : 0 ≤ B1 := hB1def ▸ Finset.sum_nonneg fun _ _ => mvPolyCoeffNorm_nonneg _
  have hB2 : 0 ≤ B2 := hB2def ▸ Finset.sum_nonneg fun _ _ => mvPolyCoeffNorm_nonneg _
  have hB3 : 0 ≤ B3 := hB3def ▸ Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => mvPolyCoeffNorm_nonneg _
  have hL2max : 0 ≤ L2max := hL2maxdef ▸ Finset.sum_nonneg fun i _ => hL20 i
  have hDmax : 0 ≤ Dmax := by rw [hDmaxdef]; positivity
  have hKdrift : 0 ≤ Kdrift := by rw [hKdriftdef]; positivity
  have hKstep : 0 ≤ Kstep := by rw [hKstepdef]; positivity
  let C : ℝ :=
    80 * (d : ℝ) * C3 +
    (5 / 6) * B3 +
    (1 / 2) * B2 +
    (1 / 2) * (B2 * Kstep + (1 / 4) * L2max * (d : ℝ) * Kstep) +
    C1 * (d : ℝ) * Kstep ^ 2 +
    B1 * (Kstep + Kdrift)
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  let N₀ : ℕ := max 2 (max ⌈M⌉₊ (max ⌈θ₁ / 2⌉₊ ⌈θ₂ / 2⌉₊))
  filter_upwards [eventually_ge_atTop N₀] with N hN k
  have hN2 : 2 ≤ N := le_trans (le_max_left _ _) hN
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hN0 : (N : ℝ) ≠ 0 := hNpos.ne'
  have hN1r : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hNM : M ≤ (N : ℝ) := (Nat.le_ceil M).trans (by
    exact_mod_cast le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN)
  have hNθ₁ : θ₁ ≤ 2 * (N : ℝ) := by
    have h1 : θ₁ / 2 ≤ (N : ℝ) := (Nat.le_ceil (θ₁ / 2)).trans (by
      exact_mod_cast le_trans
        (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hN)
    linarith
  have hNθ₂ : θ₂ ≤ 2 * (N : ℝ) := by
    have h2 : θ₂ / 2 ≤ (N : ℝ) := (Nat.le_ceil (θ₂ / 2)).trans (by
      exact_mod_cast le_trans
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hN)
    linarith
  let ch := islandOverlapTrueWFChain p M θ₁ θ₂ hp0 hp1 ν N
  let x : Fin d → ℝ := islandGrid k
  let q : Fin d → ℝ := islandProb M θ₁ θ₂ N x
  let μ : Fin d → ℝ := islandOverlapTrueMean p M θ₁ θ₂ ν N k
  have hx : x ∈ unitCube (Fin d) := islandGrid_mem_unitCube hν hN1 k
  have hq : q ∈ unitCube (Fin d) := fun i => islandProb_mem_Icc M θ₁ θ₂ N x i
  have hpn_bounds : ∀ i : Fin d,
      let n : ℕ := ν i * N
      let pn : ℝ := (⌊p * (n : ℝ)⌋₊ : ℝ) / (n : ℝ)
      0 ≤ pn ∧ pn ≤ 1 ∧ |pn - p| ≤ 1 / (N : ℝ) ∧
        μ i = pn * x i + (1 - pn) * q i := by
    intro i n pn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos (hν i) (by omega))
    have hm : ⌊p * (n : ℝ)⌋₊ ≤ n := floor_mul_le_nat hp1.le
    have hpn0 : 0 ≤ pn := by dsimp [pn]; positivity
    have hpn1 : pn ≤ 1 := by
      dsimp [pn]; exact (div_le_one hn_pos).mpr (by exact_mod_cast hm)
    have hpn_le_p : pn ≤ p := by
      dsimp [pn]
      exact (div_le_iff₀ hn_pos).mpr (Nat.floor_le (mul_nonneg hp0 hn_pos.le))
    have hp_sub_pn : p - pn ≤ 1 / (n : ℝ) := by
      have hlt := Nat.lt_floor_add_one (p * (n : ℝ))
      have heq : p - pn = (p * (n : ℝ) - (⌊p * (n : ℝ)⌋₊ : ℝ)) / (n : ℝ) := by
        dsimp [pn]; field_simp
      rw [heq]
      exact div_le_div_of_nonneg_right (by linarith) hn_pos.le
    have hn_ge_N : (N : ℝ) ≤ (n : ℝ) := by
      have hν1 : (1 : ℝ) ≤ (ν i : ℝ) := by exact_mod_cast hν i
      dsimp [n]; push_cast; nlinarith
    have herr : |pn - p| ≤ 1 / (N : ℝ) :=
      (abs_le.mpr ⟨by linarith, by linarith⟩).trans
        (div_le_div_of_nonneg_left zero_le_one hNpos hn_ge_N)
    have hμeq : μ i = pn * x i + (1 - pn) * q i := by
      dsimp only [μ, islandOverlapTrueMean, overlapTrueDemeMean, pn, x, q, islandGrid]
      have hsub : ((ν i * N - ⌊p * ((ν i * N : ℕ) : ℝ)⌋₊ : ℕ) : ℝ) =
          ((ν i * N : ℕ) : ℝ) - (⌊p * ((ν i * N : ℕ) : ℝ)⌋₊ : ℝ) := Nat.cast_sub hm
      dsimp only [n]
      rw [hsub]
      have hne : ((ν i * N : ℕ) : ℝ) ≠ 0 := hn_pos.ne'
      field_simp
    exact ⟨hpn0, hpn1, herr, hμeq⟩
  have hμ : μ ∈ unitCube (Fin d) := fun i => by
    obtain ⟨hpn0, hpn1, _, hμeq⟩ := hpn_bounds i
    rw [hμeq]
    exact ⟨add_nonneg (mul_nonneg hpn0 (hx i).1) (mul_nonneg (by linarith) (hq i).1),
      by nlinarith [(hx i).2, (hq i).2]⟩
  have hq_raw : ∀ i, q i = islandRawProb M θ₁ θ₂ N x i :=
    fun i => islandProb_eq_raw hd hM hθ₁ hθ₂ hN1 hNM hNθ₁ hNθ₂ hx i
  have hxm_diff : ∀ i, |demeMean x - x i| ≤ 1 := by
    intro i
    have hxb := demeMean_mem_Icc hd hx
    exact abs_le.mpr ⟨by linarith [(hx i).2], by linarith [(hx i).1]⟩
  have hdrift_le : ∀ i, |islandDrift M θ₁ θ₂ x i| ≤ Dmax := by
    intro i
    rw [hDmaxdef]; dsimp only [islandDrift]
    have h1 : |M * (demeMean x - x i)| ≤ M := by
      rw [abs_mul, abs_of_nonneg hM]; exact mul_le_of_le_one_right hM (hxm_diff i)
    have h2 : |(θ₁ / 2) * (1 - x i)| ≤ θ₁ / 2 := by
      rw [abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg (by linarith [(hx i).2])]
      exact mul_le_of_le_one_right (by positivity) (by linarith [(hx i).1])
    have h3 : |(θ₂ / 2) * x i| ≤ θ₂ / 2 := by
      rw [abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg (hx i).1]
      exact mul_le_of_le_one_right (by positivity) (hx i).2
    have ht := abs_sub (M * (demeMean x - x i) + θ₁ / 2 * (1 - x i)) (θ₂ / 2 * x i)
    linarith [abs_add_le (M * (demeMean x - x i)) (θ₁ / 2 * (1 - x i))]
  have hqx_err : ∀ i, |(N : ℝ) * (q i - x i) - islandDrift M θ₁ θ₂ x i| ≤ Kdrift / (N : ℝ) := by
    intro i
    rw [hq_raw i, islandRawProb_sub_eq M θ₁ θ₂ hN1 x i]
    have hid : (N : ℝ) * (islandDrift M θ₁ θ₂ x i / (N : ℝ) -
        M * (θ₁ + θ₂) * (demeMean x - x i) / (2 * (N : ℝ) ^ 2)) -
        islandDrift M θ₁ θ₂ x i = -(Kdrift * (demeMean x - x i) / (N : ℝ)) := by
      rw [hKdriftdef]; field_simp; ring
    rw [hid, abs_neg, abs_div, abs_of_nonneg hNpos.le, abs_mul, abs_of_nonneg hKdrift]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_right hKdrift (hxm_diff i)) hNpos.le
  have hqx_le : ∀ i, |q i - x i| ≤ Kstep / (N : ℝ) := by
    intro i
    have htri := abs_sub_abs_le_abs_sub ((N : ℝ) * (q i - x i)) (islandDrift M θ₁ θ₂ x i)
    have h3 : Kdrift / (N : ℝ) ≤ Kdrift := div_le_self hKdrift hN1r
    rw [abs_mul, abs_of_nonneg hNpos.le] at htri
    exact (le_div_iff₀' hNpos).mpr (by rw [hKstepdef]; linarith [hqx_err i, hdrift_le i])
  have hμx_le : ∀ i, |μ i - x i| ≤ Kstep / (N : ℝ) := by
    intro i
    obtain ⟨hpn0, hpn1, _, hμeq⟩ := hpn_bounds i
    have hdiff : μ i - x i = (1 - (⌊p * ((ν i * N : ℕ) : ℝ)⌋₊ : ℝ) / ((ν i * N : ℕ) : ℝ)) *
        (q i - x i) := by rw [hμeq]; ring
    rw [hdiff, abs_mul, abs_of_nonneg (by linarith)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith)).trans (hqx_le i)
  have hμx_err : ∀ i,
      |(N : ℝ) * (μ i - x i) - (1 - p) * islandDrift M θ₁ θ₂ x i| ≤
        (Kstep + Kdrift) / (N : ℝ) := by
    intro i
    obtain ⟨_, _, herr, hμeq⟩ := hpn_bounds i
    set pn : ℝ := (⌊p * ((ν i * N : ℕ) : ℝ)⌋₊ : ℝ) / ((ν i * N : ℕ) : ℝ)
    have hfac : (N : ℝ) * (μ i - x i) - (1 - p) * islandDrift M θ₁ θ₂ x i =
        (p - pn) * ((N : ℝ) * (q i - x i)) +
          (1 - p) * ((N : ℝ) * (q i - x i) - islandDrift M θ₁ θ₂ x i) := by
      rw [hμeq]; ring
    rw [hfac]
    have ha : |(p - pn) * ((N : ℝ) * (q i - x i))| ≤ Kstep / (N : ℝ) := by
      rw [abs_mul, abs_mul, abs_of_nonneg hNpos.le,
        show p - pn = -(pn - p) by ring, abs_neg]
      have hNq : (N : ℝ) * |q i - x i| ≤ Kstep := (le_div_iff₀' hNpos).mp (hqx_le i)
      calc _ ≤ (1 / (N : ℝ)) * Kstep :=
            mul_le_mul herr hNq (by positivity) (by positivity)
        _ = Kstep / (N : ℝ) := by ring
    have hb : |(1 - p) * ((N : ℝ) * (q i - x i) - islandDrift M θ₁ θ₂ x i)| ≤
        Kdrift / (N : ℝ) := by
      rw [abs_mul, abs_of_nonneg (by linarith)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith)).trans (hqx_err i)
    have htr := abs_add_le
      ((p - pn) * ((N : ℝ) * (q i - x i)))
      ((1 - p) * ((N : ℝ) * (q i - x i) - islandDrift M θ₁ θ₂ x i))
    have hsum : Kstep / (N : ℝ) + Kdrift / (N : ℝ) = (Kstep + Kdrift) / (N : ℝ) := by ring
    linarith
  let R3 : IslandState d ν N → ℝ := fun k' =>
    eval (islandGrid k') f - eval μ f -
      ∑ i, (islandGrid k' i - μ i) * eval μ (pderiv i f) -
      (1 / 2) * ∑ i, ∑ j, (islandGrid k' i - μ i) * (islandGrid k' j - μ j) *
        eval μ (pderiv j (pderiv i f)) -
      (1 / 6) * ∑ i, ∑ j, ∑ l, (islandGrid k' i - μ i) * (islandGrid k' j - μ j) *
        (islandGrid k' l - μ l) * eval μ (pderiv l (pderiv j (pderiv i f)))
  have hER3 : |ch.expect R3 k| ≤ 80 * (d : ℝ) * C3 / (N : ℝ) ^ 2 := by
    have hpt : ∀ k', |R3 k'| ≤ C3 * ∑ i : Fin d, (islandGrid k' i - μ i) ^ 4 := fun k' =>
      ht3 μ hμ (islandGrid k') (islandGrid_mem_unitCube hν hN1 k')
    calc |ch.expect R3 k|
        ≤ ∑ k', ch.P k k' * |R3 k'| := by
          rw [ch.expect_apply]
          refine (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k' _ => ?_)
          rw [abs_mul, abs_of_nonneg (ch.nonneg k k')]
      _ ≤ ∑ k', ch.P k k' * (C3 * ∑ i : Fin d, (islandGrid k' i - μ i) ^ 4) :=
          Finset.sum_le_sum fun k' _ => mul_le_mul_of_nonneg_left (hpt k') (ch.nonneg k k')
      _ = C3 * ∑ i : Fin d, ch.expect (fun k' => (islandGrid k' i - μ i) ^ 4) k := by
          simp only [ch.expect_apply, mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k' _ => by ring
      _ ≤ C3 * ∑ _i : Fin d, (80 / (N : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun i _ =>
              islandOverlapTrueWF_expect_centered_four_le hp0 hp1 M θ₁ θ₂ hν hN2 k i) hC3
      _ = 80 * (d : ℝ) * C3 / (N : ℝ) ^ 2 := by
          simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  let vDiag : Fin d → ℝ := fun i => ch.expect (fun k' => (islandGrid k' i - μ i) ^ 2) k
  let vApprox : Fin d → ℝ := fun i =>
    (p * (1 - p) * x i * (1 - x i) + (1 - p) * q i * (1 - q i)) / ((ν i * N : ℕ) : ℝ)
  have hE_decomp : ch.expect (fun k' => eval (islandGrid k') f) k - eval μ f =
      (1 / 2) * ∑ i : Fin d, vDiag i * eval μ (pderiv i (pderiv i f)) +
        (1 / 6) * ∑ i : Fin d, ∑ j : Fin d, ∑ l : Fin d,
          ch.expect (fun k' => (islandGrid k' i - μ i) * (islandGrid k' j - μ j) *
            (islandGrid k' l - μ l)) k * eval μ (pderiv l (pderiv j (pderiv i f))) +
        ch.expect R3 k := by
    have hE1 : ∑ i : Fin d, ch.expect (fun k' => (islandGrid k' i - μ i) * eval μ (pderiv i f)) k =
        0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      have hs : ch.expect (fun k' => (islandGrid k' i - μ i) * eval μ (pderiv i f)) k =
          ch.expect (fun k' => islandGrid k' i - μ i) k * eval μ (pderiv i f) := by
        simp only [ch.expect_apply, sum_mul]
        exact Finset.sum_congr rfl fun k' _ => by ring
      rw [hs, islandOverlapTrueWF_expect_centered_one hp0 hp1 M θ₁ θ₂ hν hN1 k i, zero_mul]
    have hE2 : ∑ i : Fin d, ∑ j : Fin d,
        ch.expect (fun k' => (islandGrid k' i - μ i) * (islandGrid k' j - μ j) *
          eval μ (pderiv j (pderiv i f))) k =
        ∑ i : Fin d, vDiag i * eval μ (pderiv i (pderiv i f)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single i]
      · simp only [vDiag, ch.expect_apply, sum_mul]
        exact Finset.sum_congr rfl fun k' _ => by ring
      · intro j _ hji
        have hs : ch.expect (fun k' => (islandGrid k' i - μ i) * (islandGrid k' j - μ j) *
            eval μ (pderiv j (pderiv i f))) k =
            ch.expect (fun k' => (islandGrid k' i - μ i) * (islandGrid k' j - μ j)) k *
              eval μ (pderiv j (pderiv i f)) := by
          simp only [ch.expect_apply, sum_mul]
          exact Finset.sum_congr rfl fun k' _ => by ring
        rw [hs,
          islandOverlapTrueWF_expect_centered_two_offdiag hp0 hp1 M θ₁ θ₂ hν hN1 k (Ne.symm hji),
          zero_mul]
      · simp
    have hE3 : ∀ i j l, ch.expect (fun k' => (islandGrid k' i - μ i) * (islandGrid k' j - μ j) *
        (islandGrid k' l - μ l) * eval μ (pderiv l (pderiv j (pderiv i f)))) k =
        ch.expect (fun k' => (islandGrid k' i - μ i) * (islandGrid k' j - μ j) *
          (islandGrid k' l - μ l)) k * eval μ (pderiv l (pderiv j (pderiv i f))) := by
      intro i j l
      simp only [ch.expect_apply, sum_mul]
      exact Finset.sum_congr rfl fun k' _ => by ring
    have hR3_eq : ch.expect R3 k =
        ch.expect (fun k' => eval (islandGrid k') f) k - eval μ f -
          (∑ i : Fin d, ch.expect (fun k' => (islandGrid k' i - μ i) * eval μ (pderiv i f)) k) -
          (1 / 2) * (∑ i : Fin d, ∑ j : Fin d,
            ch.expect (fun k' => (islandGrid k' i - μ i) * (islandGrid k' j - μ j) *
              eval μ (pderiv j (pderiv i f))) k) -
          (1 / 6) * (∑ i : Fin d, ∑ j : Fin d, ∑ l : Fin d,
            ch.expect (fun k' => (islandGrid k' i - μ i) * (islandGrid k' j - μ j) *
              (islandGrid k' l - μ l) * eval μ (pderiv l (pderiv j (pderiv i f)))) k) := by
      have hsub4 : ∀ a b : IslandState d ν N → ℝ,
          ch.expect (fun k' => a k' - b k') k = ch.expect a k - ch.expect b k := fun a b =>
        congrFun (ch.expect_sub_fun a b) k
      dsimp only [R3]
      rw [hsub4, hsub4, hsub4, hsub4, congrFun (ch.expect_const (eval μ f)) k,
        finChain_expect_sum ch univ,
        finChain_expect_const_mul ch (1 / 2), finChain_expect_sum ch univ,
        finChain_expect_const_mul ch (1 / 6), finChain_expect_sum ch univ]
      simp_rw [finChain_expect_sum ch univ]
    rw [hE1, hE2] at hR3_eq
    simp_rw [hE3] at hR3_eq
    linarith
  have hT3 : |(N : ℝ) * ((1 / 6) * ∑ i : Fin d, ∑ j : Fin d, ∑ l : Fin d,
      ch.expect (fun k' => (islandGrid k' i - μ i) * (islandGrid k' j - μ j) *
        (islandGrid k' l - μ l)) k * eval μ (pderiv l (pderiv j (pderiv i f))))| ≤
      (5 / 6) * B3 / (N : ℝ) := by
    rw [abs_mul, abs_of_nonneg hNpos.le, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 6)]
    have hsum : |∑ i : Fin d, ∑ j : Fin d, ∑ l : Fin d,
        ch.expect (fun k' => (islandGrid k' i - μ i) * (islandGrid k' j - μ j) *
          (islandGrid k' l - μ l)) k * eval μ (pderiv l (pderiv j (pderiv i f)))| ≤
        (5 / (N : ℝ) ^ 2) * B3 := by
      calc _ ≤ ∑ i, ∑ j, ∑ l,
            |ch.expect (fun k' => (islandGrid k' i - μ i) * (islandGrid k' j - μ j) *
              (islandGrid k' l - μ l)) k * eval μ (pderiv l (pderiv j (pderiv i f)))| := by
            refine (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
            exact (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ =>
              abs_sum_le_sum_abs _ _)
        _ ≤ ∑ i, ∑ j, ∑ l, (5 / (N : ℝ) ^ 2) *
              mvPolyCoeffNorm (pderiv l (pderiv j (pderiv i f))) := by
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
              Finset.sum_le_sum fun l _ => ?_
            rw [abs_mul]
            exact mul_le_mul
              (islandOverlapTrueWF_expect_centered_three_abs_le hp0 hp1 M θ₁ θ₂ hν hN2 k i j l)
              (abs_eval_le_mvPolyCoeffNorm _ hμ) (abs_nonneg _) (by positivity)
        _ = (5 / (N : ℝ) ^ 2) * B3 := by simp only [← mul_sum, hB3def]
    calc (N : ℝ) * ((1 / 6) * _)
        ≤ (N : ℝ) * ((1 / 6) * ((5 / (N : ℝ) ^ 2) * B3)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum (by positivity)) hNpos.le
      _ = (5 / 6) * B3 / (N : ℝ) := by field_simp
  have hT2a : |(N : ℝ) * ((1 / 2) * ∑ i : Fin d, vDiag i * eval μ (pderiv i (pderiv i f))) -
      (N : ℝ) * ((1 / 2) * ∑ i : Fin d, vApprox i * eval μ (pderiv i (pderiv i f)))| ≤
      (1 / 2) * B2 / (N : ℝ) := by
    have heq : (N : ℝ) * ((1 / 2) * ∑ i : Fin d, vDiag i * eval μ (pderiv i (pderiv i f))) -
        (N : ℝ) * ((1 / 2) * ∑ i : Fin d, vApprox i * eval μ (pderiv i (pderiv i f))) =
        ((N : ℝ) / 2) * ∑ i : Fin d,
          (vDiag i - vApprox i) * eval μ (pderiv i (pderiv i f)) := by
      rw [mul_sum, mul_sum, mul_sum, mul_sum, mul_sum, ← sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [heq, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (N : ℝ) / 2)]
    have hsum : |∑ i : Fin d, (vDiag i - vApprox i) * eval μ (pderiv i (pderiv i f))| ≤
        (1 / (N : ℝ) ^ 2) * B2 := by
      calc _ ≤ ∑ i : Fin d, |(vDiag i - vApprox i) * eval μ (pderiv i (pderiv i f))| :=
            abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin d, (1 / (N : ℝ) ^ 2) * mvPolyCoeffNorm (pderiv i (pderiv i f)) := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [abs_mul]
            have herr :=
              islandOverlapTrueWF_expect_centered_two_diag_err hp0 hp1 M θ₁ θ₂ hν hN2 k i
            have hν1 : (1 : ℝ) ≤ (ν i : ℝ) := by exact_mod_cast hν i
            have hden : (N : ℝ) ^ 2 ≤ ((ν i * N : ℕ) : ℝ) ^ 2 := by
              push_cast; exact pow_le_pow_left₀ hNpos.le (by nlinarith) 2
            have herr' := herr.trans (div_le_div_of_nonneg_left zero_le_one (by positivity) hden)
            exact mul_le_mul herr' (abs_eval_le_mvPolyCoeffNorm _ hμ) (abs_nonneg _) (by positivity)
        _ = (1 / (N : ℝ) ^ 2) * B2 := by rw [← mul_sum, hB2def]
    calc ((N : ℝ) / 2) * _ ≤ ((N : ℝ) / 2) * ((1 / (N : ℝ) ^ 2) * B2) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = (1 / 2) * B2 / (N : ℝ) := by field_simp
  have hT2b : |(N : ℝ) * ((1 / 2) * ∑ i : Fin d, vApprox i * eval μ (pderiv i (pderiv i f))) -
      ∑ i : Fin d, ((1 - p ^ 2) * x i * (1 - x i) / (2 * (ν i : ℝ))) *
        eval x (pderiv i (pderiv i f))| ≤
      (1 / 2) * (B2 * Kstep + (1 / 4) * L2max * (d : ℝ) * Kstep) / (N : ℝ) := by
    have heq : (N : ℝ) * ((1 / 2) * ∑ i : Fin d, vApprox i * eval μ (pderiv i (pderiv i f))) -
        ∑ i : Fin d, ((1 - p ^ 2) * x i * (1 - x i) / (2 * (ν i : ℝ))) *
          eval x (pderiv i (pderiv i f)) =
        (1 / 2) * ∑ i : Fin d, (1 / (ν i : ℝ)) *
          ((1 - p) * (q i * (1 - q i) - x i * (1 - x i)) * eval μ (pderiv i (pderiv i f)) +
            (1 - p ^ 2) * x i * (1 - x i) *
              (eval μ (pderiv i (pderiv i f)) - eval x (pderiv i (pderiv i f)))) := by
      rw [mul_sum, mul_sum, mul_sum, ← sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hν0 : (ν i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hν i).ne'
      dsimp only [vApprox]
      push_cast; field_simp; ring
    rw [heq, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have hsum_le : |∑ i : Fin d, (1 / (ν i : ℝ)) *
        ((1 - p) * (q i * (1 - q i) - x i * (1 - x i)) * eval μ (pderiv i (pderiv i f)) +
          (1 - p ^ 2) * x i * (1 - x i) *
            (eval μ (pderiv i (pderiv i f)) - eval x (pderiv i (pderiv i f))))| ≤
        (B2 * Kstep + (1 / 4) * L2max * (d : ℝ) * Kstep) / (N : ℝ) := by
      calc _ ≤ ∑ i : Fin d, |(1 / (ν i : ℝ)) *
            ((1 - p) * (q i * (1 - q i) - x i * (1 - x i)) * eval μ (pderiv i (pderiv i f)) +
              (1 - p ^ 2) * x i * (1 - x i) *
                (eval μ (pderiv i (pderiv i f)) - eval x (pderiv i (pderiv i f))))| :=
            abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin d, (mvPolyCoeffNorm (pderiv i (pderiv i f)) * (Kstep / (N : ℝ)) +
              (1 / 4) * L2 i * ((d : ℝ) * (Kstep / (N : ℝ)))) := by
            refine Finset.sum_le_sum fun i _ => ?_
            have hfac1 : (1 : ℝ) / (ν i : ℝ) ≤ 1 := by
              have hν1 : (1 : ℝ) ≤ (ν i : ℝ) := by exact_mod_cast hν i
              exact (div_le_one (by positivity)).mpr hν1
            rw [abs_mul, abs_of_nonneg (by positivity)]
            refine (mul_le_of_le_one_left (abs_nonneg _) hfac1).trans ?_
            refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
            · rw [abs_mul, abs_mul, abs_of_nonneg (by linarith)]
              have hqdiff : |q i * (1 - q i) - x i * (1 - x i)| ≤ |q i - x i| := by
                have hf : q i * (1 - q i) - x i * (1 - x i) = (1 - q i - x i) * (q i - x i) := by
                  ring
                rw [hf, abs_mul]
                exact mul_le_of_le_one_left (abs_nonneg _)
                  (abs_le.mpr ⟨by linarith [(hq i).2, (hx i).2], by linarith [(hq i).1, (hx i).1]⟩)
              have h1pq : (1 - p) * |q i * (1 - q i) - x i * (1 - x i)| ≤ Kstep / (N : ℝ) :=
                (mul_le_of_le_one_left (abs_nonneg _) (by linarith)).trans (hqdiff.trans (hqx_le i))
              calc _ ≤ (Kstep / (N : ℝ)) * mvPolyCoeffNorm (pderiv i (pderiv i f)) :=
                    mul_le_mul h1pq (abs_eval_le_mvPolyCoeffNorm _ hμ)
                      (abs_nonneg _) (by positivity)
                _ = mvPolyCoeffNorm (pderiv i (pderiv i f)) * (Kstep / (N : ℝ)) := mul_comm _ _
            · rw [abs_mul]
              have h1p2_0 : 0 ≤ 1 - p ^ 2 := by nlinarith
              have h1p2_1 : 1 - p ^ 2 ≤ 1 := by nlinarith [sq_nonneg p]
              have hxprod0 : 0 ≤ x i * (1 - x i) := mul_nonneg (hx i).1 (by linarith [(hx i).2])
              have hxprod4 : x i * (1 - x i) ≤ 1 / 4 := by nlinarith [sq_nonneg (x i - 1 / 2)]
              have hcoef0 : 0 ≤ (1 - p ^ 2) * x i * (1 - x i) := by
                have : (1 - p ^ 2) * x i * (1 - x i) = (1 - p ^ 2) * (x i * (1 - x i)) := by ring
                rw [this]; exact mul_nonneg h1p2_0 hxprod0
              have hcoef4 : (1 - p ^ 2) * x i * (1 - x i) ≤ 1 / 4 := by
                have : (1 - p ^ 2) * x i * (1 - x i) = (1 - p ^ 2) * (x i * (1 - x i)) := by ring
                rw [this]; exact (mul_le_of_le_one_left hxprod0 h1p2_1).trans hxprod4
              rw [abs_of_nonneg hcoef0]
              have hsumμx : ∑ j : Fin d, |μ j - x j| ≤ (d : ℝ) * (Kstep / (N : ℝ)) := by
                calc ∑ j : Fin d, |μ j - x j| ≤ ∑ _j : Fin d, (Kstep / (N : ℝ)) :=
                      Finset.sum_le_sum fun j _ => hμx_le j
                  _ = (d : ℝ) * (Kstep / (N : ℝ)) := by simp
              have hlip : |eval μ (pderiv i (pderiv i f)) - eval x (pderiv i (pderiv i f))| ≤
                  L2 i * ((d : ℝ) * (Kstep / (N : ℝ))) :=
                (hL2 i x hx μ hμ).trans (mul_le_mul_of_nonneg_left hsumμx (hL20 i))
              calc _ ≤ (1 / 4) * (L2 i * ((d : ℝ) * (Kstep / (N : ℝ)))) :=
                    mul_le_mul hcoef4 hlip (abs_nonneg _) (by positivity)
                _ = (1 / 4) * L2 i * ((d : ℝ) * (Kstep / (N : ℝ))) := by ring
        _ = (B2 * Kstep + (1 / 4) * L2max * (d : ℝ) * Kstep) / (N : ℝ) := by
            simp only [sum_add_distrib, ← sum_mul, ← mul_sum, hB2def, hL2maxdef]; ring
    calc (1 / 2) * _ ≤ (1 / 2) * ((B2 * Kstep + (1 / 4) * L2max * (d : ℝ) * Kstep) / (N : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = (1 / 2) * (B2 * Kstep + (1 / 4) * L2max * (d : ℝ) * Kstep) / (N : ℝ) := by ring
  have hT1 : |(N : ℝ) * (eval μ f - eval x f) -
      ∑ i : Fin d, (1 - p) * islandDrift M θ₁ θ₂ x i * eval x (pderiv i f)| ≤
      (C1 * (d : ℝ) * Kstep ^ 2 + B1 * (Kstep + Kdrift)) / (N : ℝ) := by
    have hsplit : (N : ℝ) * (eval μ f - eval x f) -
        ∑ i : Fin d, (1 - p) * islandDrift M θ₁ θ₂ x i * eval x (pderiv i f) =
        (N : ℝ) * (eval μ f - eval x f - ∑ i : Fin d, (μ i - x i) * eval x (pderiv i f)) +
          ∑ i : Fin d, ((N : ℝ) * (μ i - x i) - (1 - p) * islandDrift M θ₁ θ₂ x i) *
            eval x (pderiv i f) := by
      have hsum_eq : ∑ i : Fin d,
            ((N : ℝ) * (μ i - x i) - (1 - p) * islandDrift M θ₁ θ₂ x i) * eval x (pderiv i f) =
          (N : ℝ) * (∑ i : Fin d, (μ i - x i) * eval x (pderiv i f)) -
            ∑ i : Fin d, (1 - p) * islandDrift M θ₁ θ₂ x i * eval x (pderiv i f) := by
        rw [mul_sum, ← sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [hsum_eq]; ring
    rw [hsplit]
    refine (abs_add_le _ _).trans ?_
    have ha : |(N : ℝ) * (eval μ f - eval x f -
        ∑ i : Fin d, (μ i - x i) * eval x (pderiv i f))| ≤ C1 * (d : ℝ) * Kstep ^ 2 / (N : ℝ) := by
      rw [abs_mul, abs_of_nonneg hNpos.le]
      have hsqsum : ∑ i : Fin d, (μ i - x i) ^ 2 ≤ (d : ℝ) * (Kstep / (N : ℝ)) ^ 2 := by
        calc ∑ i : Fin d, (μ i - x i) ^ 2 ≤ ∑ _i : Fin d, (Kstep / (N : ℝ)) ^ 2 := by
              refine Finset.sum_le_sum fun i _ => ?_
              rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hμx_le i) 2
          _ = (d : ℝ) * (Kstep / (N : ℝ)) ^ 2 := by simp
      calc (N : ℝ) * |eval μ f - eval x f - ∑ i : Fin d, (μ i - x i) * eval x (pderiv i f)|
          ≤ (N : ℝ) * (C1 * ∑ i : Fin d, (μ i - x i) ^ 2) :=
            mul_le_mul_of_nonneg_left (ht1 x hx μ hμ) hNpos.le
        _ ≤ (N : ℝ) * (C1 * ((d : ℝ) * (Kstep / (N : ℝ)) ^ 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsqsum hC1) hNpos.le
        _ = C1 * (d : ℝ) * Kstep ^ 2 / (N : ℝ) := by field_simp
    have hb : |∑ i : Fin d, ((N : ℝ) * (μ i - x i) - (1 - p) * islandDrift M θ₁ θ₂ x i) *
        eval x (pderiv i f)| ≤ B1 * (Kstep + Kdrift) / (N : ℝ) := by
      calc _ ≤ ∑ i : Fin d, |((N : ℝ) * (μ i - x i) - (1 - p) * islandDrift M θ₁ θ₂ x i) *
            eval x (pderiv i f)| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin d, ((Kstep + Kdrift) / (N : ℝ)) * mvPolyCoeffNorm (pderiv i f) := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [abs_mul]
            exact mul_le_mul (hμx_err i) (abs_eval_le_mvPolyCoeffNorm _ hx)
              (abs_nonneg _) (by positivity)
        _ = B1 * (Kstep + Kdrift) / (N : ℝ) := by rw [← mul_sum, ← hB1def]; ring
    calc _ ≤ C1 * (d : ℝ) * Kstep ^ 2 / (N : ℝ) + B1 * (Kstep + Kdrift) / (N : ℝ) :=
          add_le_add ha hb
      _ = (C1 * (d : ℝ) * Kstep ^ 2 + B1 * (Kstep + Kdrift)) / (N : ℝ) := by ring
  have hTR3 : |(N : ℝ) * ch.expect R3 k| ≤ 80 * (d : ℝ) * C3 / (N : ℝ) := by
    rw [abs_mul, abs_of_nonneg hNpos.le]
    calc (N : ℝ) * |ch.expect R3 k| ≤ (N : ℝ) * (80 * (d : ℝ) * C3 / (N : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hER3 hNpos.le
      _ = 80 * (d : ℝ) * C3 / (N : ℝ) := by field_simp
  let term1 := (N : ℝ) * (eval μ f - eval x f) -
    ∑ i : Fin d, (1 - p) * islandDrift M θ₁ θ₂ x i * eval x (pderiv i f)
  let term2a := (N : ℝ) * ((1 / 2) * ∑ i : Fin d, vDiag i * eval μ (pderiv i (pderiv i f))) -
    (N : ℝ) * ((1 / 2) * ∑ i : Fin d, vApprox i * eval μ (pderiv i (pderiv i f)))
  let term2b := (N : ℝ) * ((1 / 2) * ∑ i : Fin d, vApprox i * eval μ (pderiv i (pderiv i f))) -
    ∑ i : Fin d, ((1 - p ^ 2) * x i * (1 - x i) / (2 * (ν i : ℝ))) *
      eval x (pderiv i (pderiv i f))
  let term3 := (N : ℝ) * ((1 / 6) * ∑ i : Fin d, ∑ j : Fin d, ∑ l : Fin d,
    ch.expect (fun k' => (islandGrid k' i - μ i) * (islandGrid k' j - μ j) *
      (islandGrid k' l - μ l)) k * eval μ (pderiv l (pderiv j (pderiv i f))))
  let term4 := (N : ℝ) * ch.expect R3 k
  have htotal : (N : ℝ) * (ch.expect (fun k' => eval (islandGrid k') f) k - eval x f) -
      islandOverlapTrueGen p M θ₁ θ₂ ν f x =
      term1 + term2a + term2b + term3 + term4 := by
    have h1 : ch.expect (fun k' => eval (islandGrid k') f) k - eval x f =
        (ch.expect (fun k' => eval (islandGrid k') f) k - eval μ f) + (eval μ f - eval x f) := by
      ring
    rw [h1, hE_decomp]
    dsimp only [islandOverlapTrueGen, term1, term2a, term2b, term3, term4]
    ring
  change |(N : ℝ) * (ch.expect (fun k' => eval (islandGrid k') f) k - eval x f) -
      islandOverlapTrueGen p M θ₁ θ₂ ν f x| ≤ C / (N : ℝ)
  rw [htotal]
  have ha1 := abs_add_le (term1 + term2a + term2b + term3) term4
  have ha2 := abs_add_le (term1 + term2a + term2b) term3
  have ha3 := abs_add_le (term1 + term2a) term2b
  have ha4 := abs_add_le term1 term2a
  have hCeq : C / (N : ℝ) =
      (C1 * (d : ℝ) * Kstep ^ 2 + B1 * (Kstep + Kdrift)) / (N : ℝ) +
      (1 / 2) * B2 / (N : ℝ) +
      (1 / 2) * (B2 * Kstep + (1 / 4) * L2max * (d : ℝ) * Kstep) / (N : ℝ) +
      (5 / 6) * B3 / (N : ℝ) +
      80 * (d : ℝ) * C3 / (N : ℝ) := by dsimp [C]; ring
  linarith

/-- Source: ewens2004, ch. 4; nagylaki1992, ch. 6; ethier_kurtz1986, ch. 4. -/
theorem islandOverlapTrueWF_generatorLimit {d : ℕ} (hd : 0 < d) {p M θ₁ θ₂ : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p < 1) (hM : 0 ≤ M) (hθ₁ : 0 ≤ θ₁) (hθ₂ : 0 ≤ θ₂)
    {ν : Fin d → ℕ} (hν : ∀ i, 0 < ν i) :
    GeneratorLimit (islandOverlapTrueWFChain p M θ₁ θ₂ hp0 hp1 ν)
      (fun N => (N : ℝ)) (fun _ => islandGrid)
      (islandOverlapTrueGenFn p M θ₁ θ₂ ν) (mvPolyFunctions (Fin d)) := by
  refine GeneratorLimit.of_bound fun g hg => ?_
  rcases hg with ⟨f, rfl⟩
  obtain ⟨C, _, hbound⟩ := islandOverlapTrueWF_generatorError_le hd hp0 hp1 hM hθ₁ hθ₂ hν f
  refine ⟨fun N => C / (N : ℝ), tendsto_const_div_atTop_nhds_zero_nat C, ?_⟩
  filter_upwards [hbound] with N hN k
  simpa only [generatorError, Function.comp_def, islandOverlapTrueGenFn_eval] using hN k

/-- Source: ewens2004, ch. 4; nagylaki1992, ch. 6; ethier_kurtz1986, ch. 4. -/
theorem islandOverlapTrueWF_martingale_problem_error_le {d : ℕ} (hd : 0 < d) {p M θ₁ θ₂ : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p < 1) (hM : 0 ≤ M) (hθ₁ : 0 ≤ θ₁) (hθ₂ : 0 ≤ θ₂)
    {ν : Fin d → ℕ} (hν : ∀ i, 0 < ν i) (f : MvPolynomial (Fin d) ℝ) :
    ∃ C ≥ 0, ∀ᶠ N in atTop, ∀ (m : ℕ) (k : IslandState d ν N),
      |(islandOverlapTrueWFChain p M θ₁ θ₂ hp0 hp1 ν N).expectN m
          (fun k' => eval (islandGrid k') f) k -
        eval (islandGrid k) f -
        (1 / (N : ℝ)) * ∑ r ∈ Finset.range m,
          (islandOverlapTrueWFChain p M θ₁ θ₂ hp0 hp1 ν N).expectN r
            (fun k' => islandOverlapTrueGen p M θ₁ θ₂ ν f (islandGrid k')) k| ≤
        (m : ℝ) / (N : ℝ) ^ 2 * C := by
  obtain ⟨C, hC, hbound⟩ := islandOverlapTrueWF_generatorError_le hd hp0 hp1 hM hθ₁ hθ₂ hν f
  refine ⟨C, hC, ?_⟩
  filter_upwards [hbound, eventually_ge_atTop 1] with N hN hN1 m k
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hmp := finChain_martingale_problem_error_le (islandOverlapTrueWFChain p M θ₁ θ₂ hp0 hp1 ν N)
    hNpos islandGrid (fun x => eval x f) (islandOverlapTrueGen p M θ₁ θ₂ ν f) hN m k
  have hrhs : (m : ℝ) / (N : ℝ) * (C / (N : ℝ)) = (m : ℝ) / (N : ℝ) ^ 2 * C := by field_simp
  rwa [hrhs] at hmp

/-- Source: ewens2004, ch. 4; nagylaki1992, ch. 6; ethier_kurtz1986, ch. 4. -/
theorem islandOverlapTrueWF_martingale_problem_tendsto {d : ℕ} (hd : 0 < d) {p M θ₁ θ₂ : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p < 1) (hM : 0 ≤ M) (hθ₁ : 0 ≤ θ₁) (hθ₂ : 0 ≤ θ₂)
    {ν : Fin d → ℕ} (hν : ∀ i, 0 < ν i) (f : MvPolynomial (Fin d) ℝ)
    {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun N : ℕ => ⨆ k : IslandState d ν N,
      |(islandOverlapTrueWFChain p M θ₁ θ₂ hp0 hp1 ν N).expectN ⌊t * (N : ℝ)⌋₊
          (fun k' => eval (islandGrid k') f) k -
        eval (islandGrid k) f -
        (1 / (N : ℝ)) * ∑ r ∈ Finset.range ⌊t * (N : ℝ)⌋₊,
          (islandOverlapTrueWFChain p M θ₁ θ₂ hp0 hp1 ν N).expectN r
            (fun k' => islandOverlapTrueGen p M θ₁ θ₂ ν f (islandGrid k')) k|)
      atTop (𝓝 0) := by
  obtain ⟨C, hC, hbound⟩ :=
    islandOverlapTrueWF_martingale_problem_error_le hd hp0 hp1 hM hθ₁ hθ₂ hν f
  refine squeeze_zero' (Eventually.of_forall fun N => Real.iSup_nonneg fun _ => abs_nonneg _)
    ?_ (tendsto_const_div_atTop_nhds_zero_nat (t * C))
  filter_upwards [hbound, eventually_ge_atTop 1] with N hN hN1
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  refine Real.iSup_le (fun k => (hN ⌊t * (N : ℝ)⌋₊ k).trans ?_) (by positivity)
  have hfl : (⌊t * (N : ℝ)⌋₊ : ℝ) ≤ t * (N : ℝ) := Nat.floor_le (by positivity)
  calc (⌊t * (N : ℝ)⌋₊ : ℝ) / (N : ℝ) ^ 2 * C
      ≤ (t * (N : ℝ)) / (N : ℝ) ^ 2 * C := by gcongr
    _ = t * C / (N : ℝ) := by field_simp

/-- Source: ewens2004, ch. 4. -/
theorem islandOverlapTrue_moran_ratio_eq {p : ℝ} (hp : p ≠ 1) :
    (1 - p ^ 2) / (1 - p) = 1 + p := by
  have h1p : 1 - p ≠ 0 := sub_ne_zero.mpr (Ne.symm hp)
  field_simp
  ring

/-- Source: ewens2004, ch. 4. -/
theorem islandOverlapTrue_moran_ratio_limit :
    Tendsto (fun p : ℝ => (1 - p ^ 2) / (1 - p)) (𝓝[<] 1) (𝓝 2) := by
  have hcont : Tendsto (fun p : ℝ => (1 : ℝ) + p) (𝓝[<] 1) (𝓝 2) := by
    have h1 : Tendsto (fun p : ℝ => (1 : ℝ) + p) (𝓝 (1 : ℝ)) (𝓝 ((1 : ℝ) + 1)) :=
      (continuous_const.add continuous_id).continuousAt.tendsto
    rw [show (1 : ℝ) + 1 = 2 by norm_num] at h1
    exact tendsto_nhdsWithin_of_tendsto_nhds h1
  refine hcont.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with p hp
  exact (islandOverlapTrue_moran_ratio_eq (ne_of_lt hp)).symm

/-- Source: ewens2004, ch. 4; nagylaki1992, ch. 6. -/
theorem islandOverlapTrue_nondegenerate_of_pos {d : ℕ} {p M : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hM : 0 < M) (θ₁ θ₂ : ℝ) {ν : Fin d → ℕ} (hν : ∀ i, 0 < ν i)
    {x : Fin d → ℝ} (hnc : ∃ i j : Fin d, x i ≠ x j)
    (hint : ∃ i : Fin d, 0 < x i ∧ x i < 1) :
    (∃ i : Fin d, (1 - p) * M * (demeMean x - x i) ≠ 0) ∧
    (∃ i : Fin d, islandOverlapTrueGen p M θ₁ θ₂ ν (X i) x ≠
      islandOverlapTrueGen p 0 θ₁ θ₂ ν (X i) x) ∧
    (1 - p) ^ 2 < 1 - p ^ 2 ∧
    (∃ i : Fin d,
      islandOverlapGen p M θ₁ θ₂ ν (X i ^ 2) x <
        islandOverlapTrueGen p M θ₁ θ₂ ν (X i ^ 2) x) := by
  obtain ⟨i, j, hij⟩ := hnc
  have hex : ∃ l : Fin d, demeMean x - x l ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hij ((show x i = demeMean x by linarith [hall i]).trans
      (show x j = demeMean x by linarith [hall j]).symm)
  obtain ⟨l, hl⟩ := hex
  have h1p : 1 - p ≠ 0 := by linarith
  have hsep : (1 - p) ^ 2 < 1 - p ^ 2 := by nlinarith
  obtain ⟨i₀, hx0, hx1⟩ := hint
  refine ⟨⟨l, mul_ne_zero (mul_ne_zero h1p hM.ne') hl⟩, ⟨l, ?_⟩, hsep, ⟨i₀, ?_⟩⟩
  · have hgen : ∀ m : ℝ, islandOverlapTrueGen p m θ₁ θ₂ ν (X l) x =
        (1 - p) * islandDrift m θ₁ θ₂ x l := by
      intro m
      dsimp only [islandOverlapTrueGen]
      have h2 : ∑ r : Fin d, ((1 - p ^ 2) * x r * (1 - x r) / (2 * (ν r : ℝ))) *
          eval x (pderiv r (pderiv r (X l))) = 0 := by
        refine Finset.sum_eq_zero fun r _ => ?_
        by_cases hrl : r = l
        · subst hrl; simp
        · rw [pderiv_X_of_ne (Ne.symm hrl), map_zero, map_zero, mul_zero]
      rw [h2, add_zero, Finset.sum_eq_single l]
      · simp
      · intro r _ hrl; rw [pderiv_X_of_ne (Ne.symm hrl), map_zero, mul_zero]
      · simp
    rw [hgen M, hgen 0]
    intro heq
    have hdiff : (1 - p) * M * (demeMean x - x l) = 0 := by
      dsimp only [islandDrift] at heq; linarith
    exact mul_ne_zero (mul_ne_zero h1p hM.ne') hl hdiff
  · have hpd2 : ∀ r : Fin d,
        eval x (pderiv r (pderiv r ((X i₀ : MvPolynomial (Fin d) ℝ) ^ 2))) =
          if r = i₀ then 2 else 0 := by
      intro r
      have hsq : (X i₀ : MvPolynomial (Fin d) ℝ) ^ 2 = X i₀ * X i₀ := sq _
      rw [hsq]
      by_cases hr : r = i₀
      · subst hr
        simp [Derivation.leibniz]
        norm_num
      · simp [Derivation.leibniz, pderiv_X_of_ne (Ne.symm hr), hr]
    dsimp only [islandOverlapGen, islandOverlapTrueGen]
    have hdiff_pos : 0 < ((1 - p ^ 2) * x i₀ * (1 - x i₀) / (2 * (ν i₀ : ℝ))) * 2 -
        ((1 - p) ^ 2 * x i₀ * (1 - x i₀) / (2 * (ν i₀ : ℝ))) * 2 := by
      have hνpos : (0 : ℝ) < (ν i₀ : ℝ) := Nat.cast_pos.mpr (hν i₀)
      have heq : ((1 - p ^ 2) * x i₀ * (1 - x i₀) / (2 * (ν i₀ : ℝ))) * 2 -
          ((1 - p) ^ 2 * x i₀ * (1 - x i₀) / (2 * (ν i₀ : ℝ))) * 2 =
          (2 * p * (1 - p) * (x i₀ * (1 - x i₀))) / (ν i₀ : ℝ) := by field_simp; ring
      rw [heq]
      have hxprod : 0 < x i₀ * (1 - x i₀) := mul_pos hx0 (by linarith)
      have h1ppos : 0 < 1 - p := by linarith
      positivity
    have hs1 : ∑ r : Fin d, ((1 - p) ^ 2 * x r * (1 - x r) / (2 * (ν r : ℝ))) *
        eval x (pderiv r (pderiv r (X i₀ ^ 2))) =
        ((1 - p) ^ 2 * x i₀ * (1 - x i₀) / (2 * (ν i₀ : ℝ))) * 2 := by
      simp_rw [hpd2]
      rw [Finset.sum_eq_single i₀]
      · simp
      · intro r _ hr; simp [hr]
      · simp
    have hs2 : ∑ r : Fin d, ((1 - p ^ 2) * x r * (1 - x r) / (2 * (ν r : ℝ))) *
        eval x (pderiv r (pderiv r (X i₀ ^ 2))) =
        ((1 - p ^ 2) * x i₀ * (1 - x i₀) / (2 * (ν i₀ : ℝ))) * 2 := by
      simp_rw [hpd2]
      rw [Finset.sum_eq_single i₀]
      · simp
      · intro r _ hr; simp [hr]
      · simp
    rw [hs1, hs2]
    linarith

end IslandOverlapTrue

section IslandVarying

/-- Source: ethier_kurtz1986, ch. 4; berestycki2009. -/
structure InhomChain (S : ℕ → Type*) [∀ t, Fintype (S t)] where
  P : ∀ t : ℕ, S t → S (t + 1) → ℝ
  nonneg : ∀ t k k', 0 ≤ P t k k'
  row_sum : ∀ t k, ∑ k' : S (t + 1), P t k k' = 1

/-- Source: ethier_kurtz1986, ch. 4; berestycki2009. -/
def inhomExpect {S : ℕ → Type*} [∀ t, Fintype (S t)] (C : InhomChain S) (t : ℕ)
    (g : S (t + 1) → ℝ) (k : S t) : ℝ :=
  ∑ k' : S (t + 1), C.P t k k' * g k'

/-- Source: ethier_kurtz1986, ch. 4; berestycki2009. -/
def inhomExpectN {S : ℕ → Type*} [∀ t, Fintype (S t)] (C : InhomChain S) (t : ℕ) :
    ∀ m : ℕ, (S (t + m) → ℝ) → S t → ℝ
  | 0, g, k => g k
  | m + 1, g, k => inhomExpectN C t m (inhomExpect C (t + m) g) k

private theorem inhomExpect_abs_le {S : ℕ → Type*} [∀ t, Fintype (S t)] (C : InhomChain S)
    (t : ℕ) {g : S (t + 1) → ℝ} {ε : ℝ} (hg : ∀ k', |g k'| ≤ ε) (k : S t) :
    |inhomExpect C t g k| ≤ ε := by
  dsimp only [inhomExpect]
  calc |∑ k' : S (t + 1), C.P t k k' * g k'|
      ≤ ∑ k' : S (t + 1), |C.P t k k' * g k'| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ k' : S (t + 1), C.P t k k' * ε := by
        refine Finset.sum_le_sum fun k' _ => ?_
        rw [abs_mul, abs_of_nonneg (C.nonneg t k k')]
        exact mul_le_mul_of_nonneg_left (hg k') (C.nonneg t k k')
    _ = ε := by rw [← sum_mul, C.row_sum, one_mul]

private theorem inhomExpect_sub {S : ℕ → Type*} [∀ t, Fintype (S t)] (C : InhomChain S)
    (t : ℕ) (f g : S (t + 1) → ℝ) (k : S t) :
    inhomExpect C t (fun k' => f k' - g k') k = inhomExpect C t f k - inhomExpect C t g k := by
  simp only [inhomExpect, mul_sub, sum_sub_distrib]

private theorem inhomExpect_smul {S : ℕ → Type*} [∀ t, Fintype (S t)] (C : InhomChain S)
    (t : ℕ) (c : ℝ) (g : S (t + 1) → ℝ) (k : S t) :
    inhomExpect C t (fun k' => c * g k') k = c * inhomExpect C t g k := by
  simp only [inhomExpect, mul_sum]
  exact Finset.sum_congr rfl fun k' _ => by ring

private theorem inhomExpect_sum {S : ℕ → Type*} {α : Type*} [∀ t, Fintype (S t)]
    (C : InhomChain S) (t : ℕ) (s : Finset α) (F : α → S (t + 1) → ℝ) (k : S t) :
    inhomExpect C t (fun k' => ∑ a ∈ s, F a k') k = ∑ a ∈ s, inhomExpect C t (F a) k := by
  simp only [inhomExpect, Finset.mul_sum]
  exact Finset.sum_comm

private theorem inhomExpect_const {S : ℕ → Type*} [∀ t, Fintype (S t)] (C : InhomChain S)
    (t : ℕ) (c : ℝ) (k : S t) :
    inhomExpect C t (fun _ => c) k = c := by
  simp only [inhomExpect, ← sum_mul, C.row_sum, one_mul]

/-- Source: ethier_kurtz1986, ch. 4. -/
theorem inhomExpectN_abs_le {S : ℕ → Type*} [∀ t, Fintype (S t)] (C : InhomChain S)
    (t m : ℕ) {g : S (t + m) → ℝ} {ε : ℝ} (hg : ∀ k', |g k'| ≤ ε) (k : S t) :
    |inhomExpectN C t m g k| ≤ ε := by
  induction m with
  | zero => exact hg k
  | succ m ih => exact ih (fun k' => inhomExpect_abs_le C (t + m) hg k')

private theorem inhomExpectN_sub {S : ℕ → Type*} [∀ t, Fintype (S t)] (C : InhomChain S)
    (t m : ℕ) (f g : S (t + m) → ℝ) (k : S t) :
    inhomExpectN C t m (fun k' => f k' - g k') k =
      inhomExpectN C t m f k - inhomExpectN C t m g k := by
  induction m with
  | zero => rfl
  | succ m ih =>
      dsimp only [inhomExpectN]
      have heq : inhomExpect C (t + m) (fun k' => f k' - g k') =
          fun k' => inhomExpect C (t + m) f k' - inhomExpect C (t + m) g k' :=
        funext fun k' => inhomExpect_sub C (t + m) f g k'
      exact (congrFun (congrArg (inhomExpectN C t m) heq) k).trans (ih _ _)

private theorem inhomExpectN_smul {S : ℕ → Type*} [∀ t, Fintype (S t)] (C : InhomChain S)
    (t m : ℕ) (c : ℝ) (g : S (t + m) → ℝ) (k : S t) :
    inhomExpectN C t m (fun k' => c * g k') k = c * inhomExpectN C t m g k := by
  induction m with
  | zero => rfl
  | succ m ih =>
      dsimp only [inhomExpectN]
      have heq : inhomExpect C (t + m) (fun k' => c * g k') =
          fun k' => c * inhomExpect C (t + m) g k' :=
        funext fun k' => inhomExpect_smul C (t + m) c g k'
      exact (congrFun (congrArg (inhomExpectN C t m) heq) k).trans (ih _)

/-- Source: ethier_kurtz1986, ch. 4. -/
theorem inhomExpectN_telescope {S : ℕ → Type*} [∀ t, Fintype (S t)] (C : InhomChain S)
    (t m : ℕ) (g : ∀ s : ℕ, S s → ℝ) (k : S t) :
    inhomExpectN C t m (g (t + m)) k - g t k =
      ∑ r ∈ Finset.range m, inhomExpectN C t r
        (fun k' => inhomExpect C (t + r) (g (t + r + 1)) k' - g (t + r) k') k := by
  induction m with
  | zero => simp [inhomExpectN]
  | succ m ih =>
      rw [Finset.sum_range_succ, ← ih]
      have hstep : inhomExpectN C t (m + 1) (g (t + (m + 1))) k - inhomExpectN C t m (g (t + m)) k =
          inhomExpectN C t m
            (fun k' => inhomExpect C (t + m) (g (t + m + 1)) k' - g (t + m) k') k := by
        dsimp only [inhomExpectN]
        exact (inhomExpectN_sub C t m (inhomExpect C (t + m) (g (t + m + 1))) (g (t + m)) k).symm
      linarith

/-- Source: ethier_kurtz1986, ch. 4. -/
theorem inhom_martingale_problem_error_le {S : ℕ → Type*} {T : Type*} [∀ t, Fintype (S t)]
    (C : InhomChain S) {τ : ℝ} (hτ : 0 < τ) (σ : ∀ s : ℕ, S s → T)
    (f : T → ℝ) (Lf : ℕ → T → ℝ) {ε : ℝ}
    (herr : ∀ s (x : S s),
      |τ * (inhomExpect C s (fun k' => f (σ (s + 1) k')) x - f (σ s x)) - Lf s (σ s x)| ≤ ε)
    (t m : ℕ) (k : S t) :
    |inhomExpectN C t m (fun k' => f (σ (t + m) k')) k - f (σ t k) -
      (1 / τ) * ∑ r ∈ Finset.range m,
        inhomExpectN C t r (fun k' => Lf (t + r) (σ (t + r) k')) k| ≤
      (m : ℝ) / τ * ε := by
  have hτ0 : τ ≠ 0 := hτ.ne'
  let err : ∀ s, S s → ℝ := fun s x =>
    τ * (inhomExpect C s (fun k' => f (σ (s + 1) k')) x - f (σ s x)) - Lf s (σ s x)
  have hdiff : ∀ r : ℕ,
      inhomExpectN C t r
          (fun k' => inhomExpect C (t + r) (fun k'' => f (σ (t + r + 1) k'')) k' -
            f (σ (t + r) k')) k -
        (1 / τ) * inhomExpectN C t r (fun k' => Lf (t + r) (σ (t + r) k')) k =
      (1 / τ) * inhomExpectN C t r (err (t + r)) k := by
    intro r
    rw [← inhomExpectN_smul, ← inhomExpectN_smul, ← inhomExpectN_sub]
    congr 1
    funext k'
    dsimp only [err]
    field_simp
  have htel : inhomExpectN C t m (fun k' => f (σ (t + m) k')) k - f (σ t k) -
      (1 / τ) * ∑ r ∈ Finset.range m,
        inhomExpectN C t r (fun k' => Lf (t + r) (σ (t + r) k')) k =
      (1 / τ) * ∑ r ∈ Finset.range m, inhomExpectN C t r (err (t + r)) k := by
    rw [inhomExpectN_telescope C t m (fun s k' => f (σ s k')) k, mul_sum, mul_sum,
      ← sum_sub_distrib]
    exact Finset.sum_congr rfl fun r _ => hdiff r
  rw [htel, abs_mul, abs_of_nonneg (by positivity)]
  calc (1 / τ) * |∑ r ∈ Finset.range m, inhomExpectN C t r (err (t + r)) k|
      ≤ (1 / τ) * ∑ r ∈ Finset.range m, |inhomExpectN C t r (err (t + r)) k| :=
        mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ (1 / τ) * ∑ _r ∈ Finset.range m, ε :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun r _ => inhomExpectN_abs_le C t r (herr (t + r)) k) (by positivity)
    _ = (m : ℝ) / τ * ε := by simp only [sum_const, card_range, nsmul_eq_mul]; ring

/-- Source: birkner_blath_mohle_steinrucken_tams2009; berestycki2009; nagylaki1992, ch. 6. -/
noncomputable def varyingDemeSize {d : ℕ} (κ : ℕ → Fin d → ℝ) (N t : ℕ) (i : Fin d) : ℕ :=
  max 1 ⌊κ t i * (N : ℝ)⌋₊

private theorem varyingDemeSize_pos {d : ℕ} (κ : ℕ → Fin d → ℝ) (N t : ℕ) (i : Fin d) :
    1 ≤ varyingDemeSize κ N t i := le_max_left 1 _

/-- Source: birkner_blath_mohle_steinrucken_tams2009; berestycki2009; nagylaki1992, ch. 6. -/
abbrev VaryingIslandState (d : ℕ) (κ : ℕ → Fin d → ℝ) (N t : ℕ) :=
  ∀ i : Fin d, Fin (varyingDemeSize κ N t i + 1)

/-- Source: birkner_blath_mohle_steinrucken_tams2009; berestycki2009; nagylaki1992, ch. 6. -/
noncomputable def varyingGrid {d : ℕ} (κ : ℕ → Fin d → ℝ) (N t : ℕ)
    (k : VaryingIslandState d κ N t) : Fin d → ℝ :=
  fun i => ((k i : ℕ) : ℝ) / ((varyingDemeSize κ N t i : ℕ) : ℝ)

/-- Source: birkner_blath_mohle_steinrucken_tams2009; nagylaki1992, ch. 6. -/
theorem varyingGrid_mem_unitCube {d : ℕ} (κ : ℕ → Fin d → ℝ) (N t : ℕ)
    (k : VaryingIslandState d κ N t) :
    varyingGrid κ N t k ∈ unitCube (Fin d) := fun i =>
  MarkovChain.freq_mem_Icc (varyingDemeSize_pos κ N t i) (k i)

/-- Source: birkner_blath_mohle_steinrucken_tams2009; nagylaki1992, ch. 6. -/
noncomputable def islandVaryingTrans {d : ℕ} (M θ₁ θ₂ : ℝ) (κ : ℕ → Fin d → ℝ) (N t : ℕ)
    (k : VaryingIslandState d κ N t) (k' : VaryingIslandState d κ N (t + 1)) : ℝ :=
  ∏ i : Fin d, MarkovChain.binomRow (varyingDemeSize κ N (t + 1) i)
    (islandProb M θ₁ θ₂ N (varyingGrid κ N t k) i) (k' i)

/-- Source: birkner_blath_mohle_steinrucken_tams2009; nagylaki1992, ch. 6. -/
theorem islandVaryingTrans_nonneg {d : ℕ} (M θ₁ θ₂ : ℝ) (κ : ℕ → Fin d → ℝ) (N t : ℕ)
    (k : VaryingIslandState d κ N t) (k' : VaryingIslandState d κ N (t + 1)) :
    0 ≤ islandVaryingTrans M θ₁ θ₂ κ N t k k' :=
  Finset.prod_nonneg fun i _ =>
    MarkovChain.binomRow_nonneg (islandProb_mem_Icc M θ₁ θ₂ N _ i).1
      (islandProb_mem_Icc M θ₁ θ₂ N _ i).2 (k' i)

/-- Source: birkner_blath_mohle_steinrucken_tams2009; nagylaki1992, ch. 6. -/
theorem islandVaryingTrans_row_sum {d : ℕ} (M θ₁ θ₂ : ℝ) (κ : ℕ → Fin d → ℝ) (N t : ℕ)
    (k : VaryingIslandState d κ N t) :
    ∑ k' : VaryingIslandState d κ N (t + 1), islandVaryingTrans M θ₁ θ₂ κ N t k k' = 1 := by
  dsimp only [islandVaryingTrans]
  have hps := (Fintype.prod_sum
    (fun (i : Fin d) (j : Fin (varyingDemeSize κ N (t + 1) i + 1)) =>
      MarkovChain.binomRow (varyingDemeSize κ N (t + 1) i)
        (islandProb M θ₁ θ₂ N (varyingGrid κ N t k) i) j)).symm
  rw [hps]
  refine Finset.prod_eq_one fun i _ => ?_
  rw [Fin.sum_univ_eq_sum_range (fun j =>
    MarkovChain.binomRow (varyingDemeSize κ N (t + 1) i)
      (islandProb M θ₁ θ₂ N (varyingGrid κ N t k) i) j)]
  exact MarkovChain.sum_binomRow _ _

/-- Source: birkner_blath_mohle_steinrucken_tams2009; berestycki2009; nagylaki1992, ch. 6. -/
noncomputable def islandVaryingChain {d : ℕ} (M θ₁ θ₂ : ℝ) (κ : ℕ → Fin d → ℝ) (N : ℕ) :
    InhomChain (VaryingIslandState d κ N) where
  P := islandVaryingTrans M θ₁ θ₂ κ N
  nonneg := islandVaryingTrans_nonneg M θ₁ θ₂ κ N
  row_sum := islandVaryingTrans_row_sum M θ₁ θ₂ κ N

private theorem islandVarying_expect_prod {d : ℕ} (M θ₁ θ₂ : ℝ) (κ : ℕ → Fin d → ℝ) (N t : ℕ)
    (k : VaryingIslandState d κ N t)
    (g : ∀ i : Fin d, Fin (varyingDemeSize κ N (t + 1) i + 1) → ℝ) :
    inhomExpect (islandVaryingChain M θ₁ θ₂ κ N) t (fun k' => ∏ i : Fin d, g i (k' i)) k =
      ∏ i : Fin d, ∑ j : Fin (varyingDemeSize κ N (t + 1) i + 1),
        MarkovChain.binomRow (varyingDemeSize κ N (t + 1) i)
          (islandProb M θ₁ θ₂ N (varyingGrid κ N t k) i) j * g i j := by
  simp only [inhomExpect, islandVaryingChain, islandVaryingTrans, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun (i : Fin d) (j : Fin (varyingDemeSize κ N (t + 1) i + 1)) =>
    MarkovChain.binomRow (varyingDemeSize κ N (t + 1) i)
      (islandProb M θ₁ θ₂ N (varyingGrid κ N t k) i) j * g i j)).symm

private theorem islandVarying_expect_single {d : ℕ} (M θ₁ θ₂ : ℝ) (κ : ℕ → Fin d → ℝ) (N t : ℕ)
    (k : VaryingIslandState d κ N t) (i₀ : Fin d)
    (psi : Fin (varyingDemeSize κ N (t + 1) i₀ + 1) → ℝ) :
    inhomExpect (islandVaryingChain M θ₁ θ₂ κ N) t (fun k' => psi (k' i₀)) k =
      ∑ j : Fin (varyingDemeSize κ N (t + 1) i₀ + 1),
        MarkovChain.binomRow (varyingDemeSize κ N (t + 1) i₀)
          (islandProb M θ₁ θ₂ N (varyingGrid κ N t k) i₀) j * psi j := by
  let g : ∀ i : Fin d, Fin (varyingDemeSize κ N (t + 1) i + 1) → ℝ := fun i j =>
    if h : i = i₀ then psi (cast (congrArg (fun r => Fin (varyingDemeSize κ N (t + 1) r + 1)) h) j)
    else 1
  have hprod : ∀ k' : VaryingIslandState d κ N (t + 1),
      (∏ i : Fin d, g i (k' i)) = psi (k' i₀) := by
    intro k'
    rw [Finset.prod_eq_single i₀]
    · simp [g]
    · intro i _ hi; simp [g, hi]
    · simp
  have heq : (fun k' : VaryingIslandState d κ N (t + 1) => psi (k' i₀)) =
      (fun k' => ∏ i : Fin d, g i (k' i)) := funext fun k' => (hprod k').symm
  rw [heq, islandVarying_expect_prod, Finset.prod_eq_single i₀]
  · simp [g]
  · intro i _ hi
    simp only [g, dite_eq_right hi, mul_one]
    rw [Fin.sum_univ_eq_sum_range (fun j =>
      MarkovChain.binomRow (varyingDemeSize κ N (t + 1) i)
        (islandProb M θ₁ θ₂ N (varyingGrid κ N t k) i) j)]
    exact MarkovChain.sum_binomRow _ _
  · simp

private theorem islandVarying_expect_centered_one {d : ℕ} (M θ₁ θ₂ : ℝ) (κ : ℕ → Fin d → ℝ)
    (N t : ℕ) (k : VaryingIslandState d κ N t) (i : Fin d) :
    inhomExpect (islandVaryingChain M θ₁ θ₂ κ N) t
      (fun k' => varyingGrid κ N (t + 1) k' i - islandProb M θ₁ θ₂ N (varyingGrid κ N t k) i) k =
      0 := by
  dsimp only [varyingGrid]
  rw [islandVarying_expect_single M θ₁ θ₂ κ N t k i (fun m =>
    ((m : ℕ) : ℝ) / ((varyingDemeSize κ N (t + 1) i : ℕ) : ℝ) -
      islandProb M θ₁ θ₂ N (varyingGrid κ N t k) i)]
  exact binomRow_freq_sum_zero (varyingDemeSize_pos κ N (t + 1) i) _

private theorem islandVarying_expect_centered_two {d : ℕ} (M θ₁ θ₂ : ℝ) (κ : ℕ → Fin d → ℝ)
    (N t : ℕ) (k : VaryingIslandState d κ N t) (i j : Fin d) :
    inhomExpect (islandVaryingChain M θ₁ θ₂ κ N) t
      (fun k' => (varyingGrid κ N (t + 1) k' i - islandProb M θ₁ θ₂ N (varyingGrid κ N t k) i) *
        (varyingGrid κ N (t + 1) k' j - islandProb M θ₁ θ₂ N (varyingGrid κ N t k) j)) k =
      if i = j then
        islandProb M θ₁ θ₂ N (varyingGrid κ N t k) i *
          (1 - islandProb M θ₁ θ₂ N (varyingGrid κ N t k) i) /
          ((varyingDemeSize κ N (t + 1) i : ℕ) : ℝ)
      else 0 := by
  let p := islandProb M θ₁ θ₂ N (varyingGrid κ N t k)
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left rfl]
    have hsq : (fun k' : VaryingIslandState d κ N (t + 1) =>
        (varyingGrid κ N (t + 1) k' i - p i) * (varyingGrid κ N (t + 1) k' i - p i)) =
        (fun k' => (varyingGrid κ N (t + 1) k' i - p i) ^ 2) := funext fun k' => (sq _).symm
    rw [hsq]
    dsimp only [varyingGrid]
    rw [islandVarying_expect_single M θ₁ θ₂ κ N t k i (fun m =>
      (((m : ℕ) : ℝ) / ((varyingDemeSize κ N (t + 1) i : ℕ) : ℝ) - p i) ^ 2)]
    exact binomRow_freq_sum_sq (varyingDemeSize_pos κ N (t + 1) i) _
  · rw [ite_eq_right hij]
    let g : ∀ l : Fin d, Fin (varyingDemeSize κ N (t + 1) l + 1) → ℝ := fun l m =>
      if l = i ∨ l = j then ((m : ℕ) : ℝ) / ((varyingDemeSize κ N (t + 1) l : ℕ) : ℝ) - p l else 1
    have hfun : (fun k' : VaryingIslandState d κ N (t + 1) =>
        (varyingGrid κ N (t + 1) k' i - p i) * (varyingGrid κ N (t + 1) k' j - p j)) =
        (fun k' => ∏ l : Fin d, g l (k' l)) := by
      funext k'
      rw [← Finset.mul_prod_erase univ (fun l => g l (k' l)) (mem_univ i)]
      have hjmem : j ∈ univ.erase i := mem_erase.mpr ⟨Ne.symm hij, mem_univ j⟩
      rw [← Finset.mul_prod_erase (univ.erase i) (fun l => g l (k' l)) hjmem]
      have hrest : ∏ l ∈ (univ.erase i).erase j, g l (k' l) = 1 := by
        refine Finset.prod_eq_one fun l hl => ?_
        have hlj : l ≠ j := (mem_erase.mp hl).1
        have hli : l ≠ i := (mem_erase.mp (mem_erase.mp hl).2).1
        simp [g, hli, hlj]
      rw [hrest, mul_one]
      simp [g, varyingGrid]
    rw [hfun, islandVarying_expect_prod]
    refine Finset.prod_eq_zero (mem_univ i) ?_
    simp only [g, true_or, ite_true]
    exact binomRow_freq_sum_zero (varyingDemeSize_pos κ N (t + 1) i) _

private theorem islandVarying_expect_centered_three_abs_le {d : ℕ} (M θ₁ θ₂ : ℝ)
    (κ : ℕ → Fin d → ℝ) {κ_min : ℝ} (hκ_min : 0 < κ_min) {N t : ℕ} (hN : 1 ≤ N)
    (hsize : ∀ i : Fin d, (κ_min / 2) * (N : ℝ) ≤ (varyingDemeSize κ N (t + 1) i : ℝ))
    (k : VaryingIslandState d κ N t) (i j l : Fin d) :
    |inhomExpect (islandVaryingChain M θ₁ θ₂ κ N) t
      (fun k' => (varyingGrid κ N (t + 1) k' i - islandProb M θ₁ θ₂ N (varyingGrid κ N t k) i) *
        (varyingGrid κ N (t + 1) k' j - islandProb M θ₁ θ₂ N (varyingGrid κ N t k) j) *
        (varyingGrid κ N (t + 1) k' l - islandProb M θ₁ θ₂ N (varyingGrid κ N t k) l)) k| ≤
      (1 / κ_min ^ 2) / (N : ℝ) ^ 2 := by
  let p := islandProb M θ₁ θ₂ N (varyingGrid κ N t k)
  by_cases h1 : i = j ∧ j = l
  · rcases h1 with ⟨rfl, rfl⟩
    have hcu : (fun k' : VaryingIslandState d κ N (t + 1) =>
        (varyingGrid κ N (t + 1) k' i - p i) * (varyingGrid κ N (t + 1) k' i - p i) *
          (varyingGrid κ N (t + 1) k' i - p i)) =
        (fun k' => (varyingGrid κ N (t + 1) k' i - p i) ^ 3) := funext fun k' => by ring
    rw [hcu]
    dsimp only [varyingGrid]
    rw [islandVarying_expect_single M θ₁ θ₂ κ N t k i
        (fun m => (((m : ℕ) : ℝ) / ((varyingDemeSize κ N (t + 1) i : ℕ) : ℝ) - p i) ^ 3),
      binomRow_freq_sum_cube (varyingDemeSize_pos κ N (t + 1) i)]
    have hp := islandProb_mem_Icc M θ₁ θ₂ N (varyingGrid κ N t k) i
    have hprod : p i * (1 - p i) ≤ 1 / 4 := by nlinarith [sq_nonneg (p i - 1 / 2)]
    have hprod0 : 0 ≤ p i * (1 - p i) := mul_nonneg hp.1 (by linarith)
    have h12 : |1 - 2 * p i| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    have hden : ((κ_min / 2) * (N : ℝ)) ^ 2 ≤ ((varyingDemeSize κ N (t + 1) i : ℕ) : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (hsize i) 2
    rw [abs_div, abs_mul, abs_of_nonneg hprod0,
      abs_of_nonneg (sq_nonneg ((varyingDemeSize κ N (t + 1) i : ℕ) : ℝ))]
    calc p i * (1 - p i) * |1 - 2 * p i| / ((varyingDemeSize κ N (t + 1) i : ℕ) : ℝ) ^ 2
        ≤ (1 / 4 * 1) / ((κ_min / 2) * (N : ℝ)) ^ 2 :=
          div_le_div₀ (by positivity) (mul_le_mul hprod h12 (abs_nonneg _) (by positivity))
            (by positivity) hden
      _ = (1 / κ_min ^ 2) / (N : ℝ) ^ 2 := by field_simp; ring
  · have hzero : inhomExpect (islandVaryingChain M θ₁ θ₂ κ N) t
        (fun k' => (varyingGrid κ N (t + 1) k' i - p i) *
          (varyingGrid κ N (t + 1) k' j - p j) * (varyingGrid κ N (t + 1) k' l - p l)) k = 0 := by
      let g : ∀ r : Fin d, Fin (varyingDemeSize κ N (t + 1) r + 1) → ℝ := fun r m =>
        (if r = i then ((m : ℕ) : ℝ) / ((varyingDemeSize κ N (t + 1) r : ℕ) : ℝ) - p r else 1) *
        (if r = j then ((m : ℕ) : ℝ) / ((varyingDemeSize κ N (t + 1) r : ℕ) : ℝ) - p r else 1) *
        (if r = l then ((m : ℕ) : ℝ) / ((varyingDemeSize κ N (t + 1) r : ℕ) : ℝ) - p r else 1)
      have hfun : (fun k' : VaryingIslandState d κ N (t + 1) =>
          (varyingGrid κ N (t + 1) k' i - p i) * (varyingGrid κ N (t + 1) k' j - p j) *
            (varyingGrid κ N (t + 1) k' l - p l)) =
          (fun k' => ∏ r : Fin d, g r (k' r)) := by
        funext k'
        simp only [g, Finset.prod_mul_distrib, Finset.prod_ite_eq', mem_univ, ite_true, varyingGrid]
      rw [hfun, islandVarying_expect_prod]
      by_cases hij : i = j
      · refine Finset.prod_eq_zero (mem_univ l) ?_
        have hli : l ≠ i := fun h => h1 ⟨hij, hij ▸ h.symm⟩
        have hlj : l ≠ j := fun h => h1 ⟨hij, h.symm⟩
        simp only [g, ite_eq_right hli, ite_eq_right hlj, ite_true, one_mul]
        exact binomRow_freq_sum_zero (varyingDemeSize_pos κ N (t + 1) l) _
      · by_cases hil : i = l
        · refine Finset.prod_eq_zero (mem_univ j) ?_
          have hji : j ≠ i := Ne.symm hij
          have hjl : j ≠ l := fun h => hij (hil.trans h.symm)
          simp only [g, ite_eq_right hji, ite_eq_right hjl, ite_true, one_mul, mul_one]
          exact binomRow_freq_sum_zero (varyingDemeSize_pos κ N (t + 1) j) _
        · refine Finset.prod_eq_zero (mem_univ i) ?_
          simp only [g, ite_eq_right hij, ite_eq_right hil, ite_true, mul_one]
          exact binomRow_freq_sum_zero (varyingDemeSize_pos κ N (t + 1) i) _
    rw [hzero, abs_zero]
    positivity

private theorem islandVarying_expect_centered_four_le {d : ℕ} (M θ₁ θ₂ : ℝ)
    (κ : ℕ → Fin d → ℝ) {κ_min : ℝ} (hκ_min : 0 < κ_min) {N t : ℕ} (hN : 1 ≤ N)
    (hsize : ∀ i : Fin d, (κ_min / 2) * (N : ℝ) ≤ (varyingDemeSize κ N (t + 1) i : ℝ))
    (k : VaryingIslandState d κ N t) (i : Fin d) :
    inhomExpect (islandVaryingChain M θ₁ θ₂ κ N) t
      (fun k' => (varyingGrid κ N (t + 1) k' i - islandProb M θ₁ θ₂ N (varyingGrid κ N t k) i) ^ 4)
      k ≤ (3 / (4 * κ_min ^ 2)) / (N : ℝ) ^ 2 := by
  dsimp only [varyingGrid]
  rw [islandVarying_expect_single M θ₁ θ₂ κ N t k i
    (fun m => (((m : ℕ) : ℝ) / ((varyingDemeSize κ N (t + 1) i : ℕ) : ℝ) -
      islandProb M θ₁ θ₂ N (varyingGrid κ N t k) i) ^ 4)]
  have hp := islandProb_mem_Icc M θ₁ θ₂ N (varyingGrid κ N t k) i
  have hle := binomRow_freq_sum_pow_four_le (varyingDemeSize_pos κ N (t + 1) i) hp.1 hp.2
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hden : 16 * ((κ_min / 2) * (N : ℝ)) ^ 2 ≤
      16 * ((varyingDemeSize κ N (t + 1) i : ℕ) : ℝ) ^ 2 := by
    have hsq := pow_le_pow_left₀ (by positivity) (hsize i) 2
    linarith
  calc _ ≤ 3 / (16 * ((κ_min / 2) * (N : ℝ)) ^ 2) :=
        hle.trans (div_le_div_of_nonneg_left (by norm_num) (by positivity) hden)
    _ = (3 / (4 * κ_min ^ 2)) / (N : ℝ) ^ 2 := by field_simp; ring

/-- Source: birkner_blath_mohle_steinrucken_tams2009; berestycki2009; nagylaki1992, ch. 6. -/
noncomputable def islandVaryingGen {d : ℕ} (M θ₁ θ₂ : ℝ) (κ_step : Fin d → ℝ)
    (f : MvPolynomial (Fin d) ℝ) (x : Fin d → ℝ) : ℝ :=
  (∑ i : Fin d, islandDrift M θ₁ θ₂ x i * eval x (pderiv i f)) +
    ∑ i : Fin d, (x i * (1 - x i) / (2 * κ_step i)) * eval x (pderiv i (pderiv i f))

/-- Source: birkner_blath_mohle_steinrucken_tams2009; ethier_kurtz1986, ch. 4. -/
noncomputable def islandVaryingGenFn {d : ℕ} (M θ₁ θ₂ : ℝ) (κ_step : Fin d → ℝ)
    (g : (Fin d → ℝ) → ℝ) : (Fin d → ℝ) → ℝ :=
  open scoped Classical in
  if h : g ∈ mvPolyFunctions (Fin d) then
    islandVaryingGen M θ₁ θ₂ κ_step (Classical.choose h)
  else 0

/-- Source: birkner_blath_mohle_steinrucken_tams2009; ethier_kurtz1986, ch. 4. -/
theorem islandVaryingGenFn_eval {d : ℕ} (M θ₁ θ₂ : ℝ) (κ_step : Fin d → ℝ)
    (f : MvPolynomial (Fin d) ℝ) :
    islandVaryingGenFn M θ₁ θ₂ κ_step (fun x => eval x f) =
      islandVaryingGen M θ₁ θ₂ κ_step f := by
  classical
  have hmem : (fun x => eval x f) ∈ mvPolyFunctions (Fin d) := ⟨f, rfl⟩
  simp only [islandVaryingGenFn, dite_eq_left hmem]
  rw [mvPoly_eval_injective (Classical.choose_spec hmem)]

set_option maxHeartbeats 800000 in
/-- Source: birkner_blath_mohle_steinrucken_tams2009; berestycki2009; nagylaki1992, ch. 6. -/
theorem islandVaryingWF_generatorError_le_uniform {d : ℕ} (hd : 0 < d) {M θ₁ θ₂ : ℝ}
    (hM : 0 ≤ M) (hθ₁ : 0 ≤ θ₁) (hθ₂ : 0 ≤ θ₂)
    {κ_min κ_max : ℝ} (hκ_min : 0 < κ_min)
    (f : MvPolynomial (Fin d) ℝ) :
    ∃ C ≥ 0, ∀ᶠ N in atTop,
      ∀ (κ : ℕ → Fin d → ℝ), (∀ t i, κ_min ≤ κ t i ∧ κ t i ≤ κ_max) →
      ∀ (t : ℕ) (k : VaryingIslandState d κ N t),
        |(N : ℝ) * (inhomExpect (islandVaryingChain M θ₁ θ₂ κ N) t
            (fun k' => eval (varyingGrid κ N (t + 1) k') f) k -
            eval (varyingGrid κ N t k) f) -
          islandVaryingGen M θ₁ θ₂ (κ (t + 1)) f (varyingGrid κ N t k)| ≤ C / (N : ℝ) := by
  obtain ⟨C1, hC1, ht1⟩ := mvPoly_taylor1_unitCube f
  obtain ⟨C3, hC3, ht3⟩ := mvPoly_taylor3_unitCube f
  have hLip2 : ∀ i : Fin d, ∃ L ≥ 0, ∀ x ∈ unitCube (Fin d), ∀ y ∈ unitCube (Fin d),
      |eval y (pderiv i (pderiv i f)) - eval x (pderiv i (pderiv i f))| ≤
        L * ∑ j, |y j - x j| := fun i => mvPoly_lipschitz_unitCube (pderiv i (pderiv i f))
  choose L2 hL20 hL2 using hLip2
  obtain ⟨B1, hB1def⟩ : ∃ B1 : ℝ, B1 = ∑ i : Fin d, mvPolyCoeffNorm (pderiv i f) := ⟨_, rfl⟩
  obtain ⟨B2, hB2def⟩ : ∃ B2 : ℝ, B2 = ∑ i : Fin d, mvPolyCoeffNorm (pderiv i (pderiv i f)) :=
    ⟨_, rfl⟩
  obtain ⟨B3, hB3def⟩ : ∃ B3 : ℝ, B3 = ∑ i : Fin d, ∑ j : Fin d, ∑ l : Fin d,
      mvPolyCoeffNorm (pderiv l (pderiv j (pderiv i f))) := ⟨_, rfl⟩
  obtain ⟨L2max, hL2maxdef⟩ : ∃ L2max : ℝ, L2max = ∑ i : Fin d, L2 i := ⟨_, rfl⟩
  obtain ⟨Dmax, hDmaxdef⟩ : ∃ Dmax : ℝ, Dmax = M + θ₁ / 2 + θ₂ / 2 := ⟨_, rfl⟩
  obtain ⟨Kdrift, hKdriftdef⟩ : ∃ Kdrift : ℝ, Kdrift = M * (θ₁ + θ₂) / 2 := ⟨_, rfl⟩
  obtain ⟨Kstep, hKstepdef⟩ : ∃ Kstep : ℝ, Kstep = Dmax + Kdrift := ⟨_, rfl⟩
  have hB1 : 0 ≤ B1 := hB1def ▸ Finset.sum_nonneg fun _ _ => mvPolyCoeffNorm_nonneg _
  have hB2 : 0 ≤ B2 := hB2def ▸ Finset.sum_nonneg fun _ _ => mvPolyCoeffNorm_nonneg _
  have hB3 : 0 ≤ B3 := hB3def ▸ Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => mvPolyCoeffNorm_nonneg _
  have hL2max : 0 ≤ L2max := hL2maxdef ▸ Finset.sum_nonneg fun i _ => hL20 i
  have hDmax : 0 ≤ Dmax := by rw [hDmaxdef]; positivity
  have hKdrift : 0 ≤ Kdrift := by rw [hKdriftdef]; positivity
  have hKstep : 0 ≤ Kstep := by rw [hKstepdef]; positivity
  let C : ℝ :=
    (3 / (4 * κ_min ^ 2)) * (d : ℝ) * C3 +
    (1 / (6 * κ_min ^ 2)) * B3 +
    (1 / (4 * κ_min ^ 2)) * B2 +
    (1 / (2 * κ_min)) * (B2 * Kstep + (1 / 4) * L2max * (d : ℝ) * Kstep) +
    C1 * (d : ℝ) * Kstep ^ 2 +
    B1 * Kdrift
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  let N₀ : ℕ := max 1 (max ⌈2 / κ_min⌉₊ (max ⌈M⌉₊ (max ⌈θ₁ / 2⌉₊ ⌈θ₂ / 2⌉₊)))
  filter_upwards [eventually_ge_atTop N₀] with N hN κ hκ t k
  have hN1 : 1 ≤ N := le_trans (le_max_left _ _) hN
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hN0 : (N : ℝ) ≠ 0 := hNpos.ne'
  have hN1r : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hNκ : 2 / κ_min ≤ (N : ℝ) := (Nat.le_ceil (2 / κ_min)).trans (by
    exact_mod_cast le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN)
  have hNM : M ≤ (N : ℝ) := (Nat.le_ceil M).trans (by
    exact_mod_cast le_trans
      (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hN)
  have hNθ₁ : θ₁ ≤ 2 * (N : ℝ) := by
    have h1 : θ₁ / 2 ≤ (N : ℝ) := (Nat.le_ceil (θ₁ / 2)).trans (by
      exact_mod_cast le_trans
        (le_trans (le_max_left _ _)
          (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hN)
    linarith
  have hNθ₂ : θ₂ ≤ 2 * (N : ℝ) := by
    have h2 : θ₂ / 2 ≤ (N : ℝ) := (Nat.le_ceil (θ₂ / 2)).trans (by
      exact_mod_cast le_trans
        (le_trans (le_max_right _ _)
          (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hN)
    linarith
  have hsize_eq : ∀ i : Fin d, varyingDemeSize κ N (t + 1) i = ⌊κ (t + 1) i * (N : ℝ)⌋₊ := by
    intro i
    have hκi := (hκ (t + 1) i).1
    have h2 : (2 : ℝ) ≤ κ (t + 1) i * (N : ℝ) := by
      have hmul : (2 / κ_min) * κ_min ≤ (N : ℝ) * κ_min :=
        mul_le_mul_of_nonneg_right hNκ hκ_min.le
      have h2eq : (2 / κ_min) * κ_min = 2 := by field_simp
      nlinarith
    have hfl : 2 ≤ ⌊κ (t + 1) i * (N : ℝ)⌋₊ := Nat.le_floor h2
    dsimp only [varyingDemeSize]
    exact max_eq_right (by omega)
  have hsize_lb : ∀ i : Fin d,
      (κ_min / 2) * (N : ℝ) ≤ (varyingDemeSize κ N (t + 1) i : ℝ) := by
    intro i
    rw [hsize_eq i]
    have hκi := (hκ (t + 1) i).1
    have h2 : (2 : ℝ) ≤ κ (t + 1) i * (N : ℝ) := by
      have hmul : (2 / κ_min) * κ_min ≤ (N : ℝ) * κ_min :=
        mul_le_mul_of_nonneg_right hNκ hκ_min.le
      have h2eq : (2 / κ_min) * κ_min = 2 := by field_simp
      nlinarith
    have hlt := Nat.lt_floor_add_one (κ (t + 1) i * (N : ℝ))
    nlinarith
  have hscale_err : ∀ i : Fin d,
      |(N : ℝ) / ((varyingDemeSize κ N (t + 1) i : ℕ) : ℝ) - 1 / κ (t + 1) i| ≤
        (2 / κ_min ^ 2) / (N : ℝ) := by
    intro i
    have hκi := (hκ (t + 1) i).1
    have hκi_pos : 0 < κ (t + 1) i := lt_of_lt_of_le hκ_min hκi
    set n : ℕ := varyingDemeSize κ N (t + 1) i
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (varyingDemeSize_pos κ N (t + 1) i)
    have hdiff : (N : ℝ) / (n : ℝ) - 1 / κ (t + 1) i =
        (κ (t + 1) i * (N : ℝ) - (n : ℝ)) / ((n : ℝ) * κ (t + 1) i) := by
      field_simp
    have hnum0 : 0 ≤ κ (t + 1) i * (N : ℝ) - (n : ℝ) := by
      have hn_eq : n = ⌊κ (t + 1) i * (N : ℝ)⌋₊ := hsize_eq i
      rw [hn_eq]
      linarith [Nat.floor_le (by positivity : (0 : ℝ) ≤ κ (t + 1) i * (N : ℝ))]
    have hnum1 : κ (t + 1) i * (N : ℝ) - (n : ℝ) ≤ 1 := by
      have hn_eq : n = ⌊κ (t + 1) i * (N : ℝ)⌋₊ := hsize_eq i
      rw [hn_eq]
      linarith [Nat.lt_floor_add_one (κ (t + 1) i * (N : ℝ))]
    rw [hdiff, abs_div, abs_of_nonneg hnum0, abs_of_nonneg (mul_nonneg hn_pos.le hκi_pos.le)]
    have hden : ((κ_min / 2) * (N : ℝ)) * κ_min ≤ (n : ℝ) * κ (t + 1) i :=
      mul_le_mul (hsize_lb i) hκi hκ_min.le (by positivity)
    calc (κ (t + 1) i * (N : ℝ) - (n : ℝ)) / ((n : ℝ) * κ (t + 1) i)
        ≤ 1 / (((κ_min / 2) * (N : ℝ)) * κ_min) :=
          div_le_div₀ zero_le_one hnum1 (by positivity) hden
      _ = (2 / κ_min ^ 2) / (N : ℝ) := by field_simp
  let ch := islandVaryingChain M θ₁ θ₂ κ N
  let x : Fin d → ℝ := varyingGrid κ N t k
  let p : Fin d → ℝ := islandProb M θ₁ θ₂ N x
  have hx : x ∈ unitCube (Fin d) := varyingGrid_mem_unitCube κ N t k
  have hp : p ∈ unitCube (Fin d) := fun i => islandProb_mem_Icc M θ₁ θ₂ N x i
  have hp_raw : ∀ i, p i = islandRawProb M θ₁ θ₂ N x i :=
    fun i => islandProb_eq_raw hd hM hθ₁ hθ₂ hN1 hNM hNθ₁ hNθ₂ hx i
  have hxm_diff : ∀ i, |demeMean x - x i| ≤ 1 := by
    intro i
    have hxb := demeMean_mem_Icc hd hx
    exact abs_le.mpr ⟨by linarith [(hx i).2], by linarith [(hx i).1]⟩
  have hdrift_le : ∀ i, |islandDrift M θ₁ θ₂ x i| ≤ Dmax := by
    intro i
    rw [hDmaxdef]; dsimp only [islandDrift]
    have h1 : |M * (demeMean x - x i)| ≤ M := by
      rw [abs_mul, abs_of_nonneg hM]; exact mul_le_of_le_one_right hM (hxm_diff i)
    have h2 : |(θ₁ / 2) * (1 - x i)| ≤ θ₁ / 2 := by
      rw [abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg (by linarith [(hx i).2])]
      exact mul_le_of_le_one_right (by positivity) (by linarith [(hx i).1])
    have h3 : |(θ₂ / 2) * x i| ≤ θ₂ / 2 := by
      rw [abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg (hx i).1]
      exact mul_le_of_le_one_right (by positivity) (hx i).2
    have ht := abs_sub (M * (demeMean x - x i) + θ₁ / 2 * (1 - x i)) (θ₂ / 2 * x i)
    linarith [abs_add_le (M * (demeMean x - x i)) (θ₁ / 2 * (1 - x i))]
  have hpx_err : ∀ i, |(N : ℝ) * (p i - x i) - islandDrift M θ₁ θ₂ x i| ≤ Kdrift / (N : ℝ) := by
    intro i
    rw [hp_raw i, islandRawProb_sub_eq M θ₁ θ₂ hN1 x i]
    have hid : (N : ℝ) * (islandDrift M θ₁ θ₂ x i / (N : ℝ) -
        M * (θ₁ + θ₂) * (demeMean x - x i) / (2 * (N : ℝ) ^ 2)) -
        islandDrift M θ₁ θ₂ x i = -(Kdrift * (demeMean x - x i) / (N : ℝ)) := by
      rw [hKdriftdef]; field_simp; ring
    rw [hid, abs_neg, abs_div, abs_of_nonneg hNpos.le, abs_mul, abs_of_nonneg hKdrift]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_right hKdrift (hxm_diff i)) hNpos.le
  have hpx_le : ∀ i, |p i - x i| ≤ Kstep / (N : ℝ) := by
    intro i
    have htri := abs_sub_abs_le_abs_sub ((N : ℝ) * (p i - x i)) (islandDrift M θ₁ θ₂ x i)
    have h3 : Kdrift / (N : ℝ) ≤ Kdrift := div_le_self hKdrift hN1r
    rw [abs_mul, abs_of_nonneg hNpos.le] at htri
    exact (le_div_iff₀' hNpos).mpr (by rw [hKstepdef]; linarith [hpx_err i, hdrift_le i])
  let R3 : VaryingIslandState d κ N (t + 1) → ℝ := fun k' =>
    eval (varyingGrid κ N (t + 1) k') f - eval p f -
      ∑ i, (varyingGrid κ N (t + 1) k' i - p i) * eval p (pderiv i f) -
      (1 / 2) * ∑ i, ∑ j, (varyingGrid κ N (t + 1) k' i - p i) *
        (varyingGrid κ N (t + 1) k' j - p j) * eval p (pderiv j (pderiv i f)) -
      (1 / 6) * ∑ i, ∑ j, ∑ l, (varyingGrid κ N (t + 1) k' i - p i) *
        (varyingGrid κ N (t + 1) k' j - p j) * (varyingGrid κ N (t + 1) k' l - p l) *
        eval p (pderiv l (pderiv j (pderiv i f)))
  have hER3 : |inhomExpect ch t R3 k| ≤ (3 / (4 * κ_min ^ 2)) * (d : ℝ) * C3 / (N : ℝ) ^ 2 := by
    have hpt : ∀ k', |R3 k'| ≤ C3 * ∑ i : Fin d, (varyingGrid κ N (t + 1) k' i - p i) ^ 4 :=
      fun k' => ht3 p hp (varyingGrid κ N (t + 1) k') (varyingGrid_mem_unitCube κ N (t + 1) k')
    calc |inhomExpect ch t R3 k|
        ≤ ∑ k', ch.P t k k' * |R3 k'| := by
          dsimp only [inhomExpect]
          refine (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k' _ => ?_)
          rw [abs_mul, abs_of_nonneg (ch.nonneg t k k')]
      _ ≤ ∑ k', ch.P t k k' * (C3 * ∑ i : Fin d, (varyingGrid κ N (t + 1) k' i - p i) ^ 4) :=
          Finset.sum_le_sum fun k' _ => mul_le_mul_of_nonneg_left (hpt k') (ch.nonneg t k k')
      _ = C3 * ∑ i : Fin d,
            inhomExpect ch t (fun k' => (varyingGrid κ N (t + 1) k' i - p i) ^ 4) k := by
          simp only [inhomExpect, mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k' _ => by ring
      _ ≤ C3 * ∑ _i : Fin d, ((3 / (4 * κ_min ^ 2)) / (N : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun i _ =>
              islandVarying_expect_centered_four_le M θ₁ θ₂ κ hκ_min hN1 hsize_lb k i) hC3
      _ = (3 / (4 * κ_min ^ 2)) * (d : ℝ) * C3 / (N : ℝ) ^ 2 := by
          simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hE_decomp : inhomExpect ch t (fun k' => eval (varyingGrid κ N (t + 1) k') f) k - eval p f =
      (1 / 2) * ∑ i : Fin d,
          (p i * (1 - p i) / ((varyingDemeSize κ N (t + 1) i : ℕ) : ℝ)) *
            eval p (pderiv i (pderiv i f)) +
        (1 / 6) * ∑ i : Fin d, ∑ j : Fin d, ∑ l : Fin d,
          inhomExpect ch t (fun k' => (varyingGrid κ N (t + 1) k' i - p i) *
            (varyingGrid κ N (t + 1) k' j - p j) * (varyingGrid κ N (t + 1) k' l - p l)) k *
            eval p (pderiv l (pderiv j (pderiv i f))) +
        inhomExpect ch t R3 k := by
    have hE1 : ∑ i : Fin d, inhomExpect ch t
        (fun k' => (varyingGrid κ N (t + 1) k' i - p i) * eval p (pderiv i f)) k = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      have hs : inhomExpect ch t
            (fun k' => (varyingGrid κ N (t + 1) k' i - p i) * eval p (pderiv i f)) k =
          inhomExpect ch t (fun k' => varyingGrid κ N (t + 1) k' i - p i) k *
            eval p (pderiv i f) := by
        simp only [inhomExpect, sum_mul]
        exact Finset.sum_congr rfl fun k' _ => by ring
      rw [hs, islandVarying_expect_centered_one M θ₁ θ₂ κ N t k i, zero_mul]
    have hE2 : ∑ i : Fin d, ∑ j : Fin d, inhomExpect ch t
        (fun k' => (varyingGrid κ N (t + 1) k' i - p i) * (varyingGrid κ N (t + 1) k' j - p j) *
          eval p (pderiv j (pderiv i f))) k =
        ∑ i : Fin d, (p i * (1 - p i) / ((varyingDemeSize κ N (t + 1) i : ℕ) : ℝ)) *
          eval p (pderiv i (pderiv i f)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have hterm : ∀ j, inhomExpect ch t
          (fun k' => (varyingGrid κ N (t + 1) k' i - p i) * (varyingGrid κ N (t + 1) k' j - p j) *
            eval p (pderiv j (pderiv i f))) k =
          (if i = j then p i * (1 - p i) / ((varyingDemeSize κ N (t + 1) i : ℕ) : ℝ) else 0) *
            eval p (pderiv j (pderiv i f)) := by
        intro j
        have hs : inhomExpect ch t
            (fun k' => (varyingGrid κ N (t + 1) k' i - p i) * (varyingGrid κ N (t + 1) k' j - p j) *
              eval p (pderiv j (pderiv i f))) k =
            inhomExpect ch t (fun k' => (varyingGrid κ N (t + 1) k' i - p i) *
              (varyingGrid κ N (t + 1) k' j - p j)) k * eval p (pderiv j (pderiv i f)) := by
          simp only [inhomExpect, sum_mul]
          exact Finset.sum_congr rfl fun k' _ => by ring
        rw [hs, islandVarying_expect_centered_two M θ₁ θ₂ κ N t k i j]
      simp_rw [hterm]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [Ne.symm hji]
      · simp
    have hE3 : ∀ i j l, inhomExpect ch t
        (fun k' => (varyingGrid κ N (t + 1) k' i - p i) * (varyingGrid κ N (t + 1) k' j - p j) *
          (varyingGrid κ N (t + 1) k' l - p l) * eval p (pderiv l (pderiv j (pderiv i f)))) k =
        inhomExpect ch t (fun k' => (varyingGrid κ N (t + 1) k' i - p i) *
          (varyingGrid κ N (t + 1) k' j - p j) * (varyingGrid κ N (t + 1) k' l - p l)) k *
          eval p (pderiv l (pderiv j (pderiv i f))) := by
      intro i j l
      simp only [inhomExpect, sum_mul]
      exact Finset.sum_congr rfl fun k' _ => by ring
    have hR3_eq : inhomExpect ch t R3 k =
        inhomExpect ch t (fun k' => eval (varyingGrid κ N (t + 1) k') f) k - eval p f -
          (∑ i : Fin d, inhomExpect ch t
            (fun k' => (varyingGrid κ N (t + 1) k' i - p i) * eval p (pderiv i f)) k) -
          (1 / 2) * (∑ i : Fin d, ∑ j : Fin d, inhomExpect ch t
            (fun k' => (varyingGrid κ N (t + 1) k' i - p i) * (varyingGrid κ N (t + 1) k' j - p j) *
              eval p (pderiv j (pderiv i f))) k) -
          (1 / 6) * (∑ i : Fin d, ∑ j : Fin d, ∑ l : Fin d, inhomExpect ch t
            (fun k' => (varyingGrid κ N (t + 1) k' i - p i) * (varyingGrid κ N (t + 1) k' j - p j) *
              (varyingGrid κ N (t + 1) k' l - p l) *
              eval p (pderiv l (pderiv j (pderiv i f)))) k) := by
      dsimp only [R3]
      rw [inhomExpect_sub, inhomExpect_sub, inhomExpect_sub, inhomExpect_sub, inhomExpect_const,
        inhomExpect_sum ch t univ,
        inhomExpect_smul ch t (1 / 2), inhomExpect_sum ch t univ,
        inhomExpect_smul ch t (1 / 6), inhomExpect_sum ch t univ]
      simp_rw [inhomExpect_sum ch t univ]
    rw [hE1, hE2] at hR3_eq
    simp_rw [hE3] at hR3_eq
    linarith
  have hT3 : |(N : ℝ) * ((1 / 6) * ∑ i : Fin d, ∑ j : Fin d, ∑ l : Fin d,
      inhomExpect ch t (fun k' => (varyingGrid κ N (t + 1) k' i - p i) *
        (varyingGrid κ N (t + 1) k' j - p j) * (varyingGrid κ N (t + 1) k' l - p l)) k *
        eval p (pderiv l (pderiv j (pderiv i f))))| ≤ (1 / (6 * κ_min ^ 2)) * B3 / (N : ℝ) := by
    rw [abs_mul, abs_of_nonneg hNpos.le, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 6)]
    have hsum : |∑ i : Fin d, ∑ j : Fin d, ∑ l : Fin d,
        inhomExpect ch t (fun k' => (varyingGrid κ N (t + 1) k' i - p i) *
          (varyingGrid κ N (t + 1) k' j - p j) * (varyingGrid κ N (t + 1) k' l - p l)) k *
          eval p (pderiv l (pderiv j (pderiv i f)))| ≤
        ((1 / κ_min ^ 2) / (N : ℝ) ^ 2) * B3 := by
      calc _ ≤ ∑ i, ∑ j, ∑ l,
            |inhomExpect ch t (fun k' => (varyingGrid κ N (t + 1) k' i - p i) *
              (varyingGrid κ N (t + 1) k' j - p j) * (varyingGrid κ N (t + 1) k' l - p l)) k *
              eval p (pderiv l (pderiv j (pderiv i f)))| := by
            refine (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
            exact (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ =>
              abs_sum_le_sum_abs _ _)
        _ ≤ ∑ i, ∑ j, ∑ l, ((1 / κ_min ^ 2) / (N : ℝ) ^ 2) *
              mvPolyCoeffNorm (pderiv l (pderiv j (pderiv i f))) := by
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
              Finset.sum_le_sum fun l _ => ?_
            rw [abs_mul]
            exact mul_le_mul
              (islandVarying_expect_centered_three_abs_le M θ₁ θ₂ κ hκ_min hN1 hsize_lb k i j l)
              (abs_eval_le_mvPolyCoeffNorm _ hp) (abs_nonneg _) (by positivity)
        _ = ((1 / κ_min ^ 2) / (N : ℝ) ^ 2) * B3 := by simp only [← mul_sum, hB3def]
    calc (N : ℝ) * ((1 / 6) * _)
        ≤ (N : ℝ) * ((1 / 6) * (((1 / κ_min ^ 2) / (N : ℝ) ^ 2) * B3)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum (by positivity)) hNpos.le
      _ = (1 / (6 * κ_min ^ 2)) * B3 / (N : ℝ) := by field_simp
  have hT2a : |(N : ℝ) * ((1 / 2) * ∑ i : Fin d,
      (p i * (1 - p i) / ((varyingDemeSize κ N (t + 1) i : ℕ) : ℝ)) *
        eval p (pderiv i (pderiv i f))) -
      (1 / 2) * ∑ i : Fin d, (p i * (1 - p i) / κ (t + 1) i) *
        eval p (pderiv i (pderiv i f))| ≤ (1 / (4 * κ_min ^ 2)) * B2 / (N : ℝ) := by
    have heq : (N : ℝ) * ((1 / 2) * ∑ i : Fin d,
        (p i * (1 - p i) / ((varyingDemeSize κ N (t + 1) i : ℕ) : ℝ)) *
          eval p (pderiv i (pderiv i f))) -
        (1 / 2) * ∑ i : Fin d, (p i * (1 - p i) / κ (t + 1) i) *
          eval p (pderiv i (pderiv i f)) =
        (1 / 2) * ∑ i : Fin d,
          ((N : ℝ) / ((varyingDemeSize κ N (t + 1) i : ℕ) : ℝ) - 1 / κ (t + 1) i) *
            (p i * (1 - p i)) * eval p (pderiv i (pderiv i f)) := by
      rw [mul_sum, mul_sum, mul_sum, mul_sum, ← sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [heq, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have hsum : |∑ i : Fin d,
        ((N : ℝ) / ((varyingDemeSize κ N (t + 1) i : ℕ) : ℝ) - 1 / κ (t + 1) i) *
          (p i * (1 - p i)) * eval p (pderiv i (pderiv i f))| ≤
        (1 / (2 * κ_min ^ 2)) * B2 / (N : ℝ) := by
      calc _ ≤ ∑ i : Fin d,
            |((N : ℝ) / ((varyingDemeSize κ N (t + 1) i : ℕ) : ℝ) - 1 / κ (t + 1) i) *
              (p i * (1 - p i)) * eval p (pderiv i (pderiv i f))| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin d, ((1 / (2 * κ_min ^ 2)) / (N : ℝ)) *
              mvPolyCoeffNorm (pderiv i (pderiv i f)) := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [abs_mul, abs_mul]
            have hp0 : 0 ≤ p i * (1 - p i) := mul_nonneg (hp i).1 (by linarith [(hp i).2])
            have hp4 : p i * (1 - p i) ≤ 1 / 4 := by nlinarith [sq_nonneg (p i - 1 / 2)]
            rw [abs_of_nonneg hp0]
            have h1 : |(N : ℝ) / ((varyingDemeSize κ N (t + 1) i : ℕ) : ℝ) - 1 / κ (t + 1) i| *
                (p i * (1 - p i)) ≤ (1 / (2 * κ_min ^ 2)) / (N : ℝ) := by
              calc _ ≤ ((2 / κ_min ^ 2) / (N : ℝ)) * (1 / 4) :=
                    mul_le_mul (hscale_err i) hp4 hp0 (by positivity)
                _ = (1 / (2 * κ_min ^ 2)) / (N : ℝ) := by ring
            exact mul_le_mul h1 (abs_eval_le_mvPolyCoeffNorm _ hp) (abs_nonneg _) (by positivity)
        _ = (1 / (2 * κ_min ^ 2)) * B2 / (N : ℝ) := by rw [← mul_sum, ← hB2def]; ring
    calc (1 / 2) * _ ≤ (1 / 2) * ((1 / (2 * κ_min ^ 2)) * B2 / (N : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = (1 / (4 * κ_min ^ 2)) * B2 / (N : ℝ) := by ring
  have hT2b : |(1 / 2) * ∑ i : Fin d, (p i * (1 - p i) / κ (t + 1) i) *
        eval p (pderiv i (pderiv i f)) -
      ∑ i : Fin d, (x i * (1 - x i) / (2 * κ (t + 1) i)) *
        eval x (pderiv i (pderiv i f))| ≤
      (1 / (2 * κ_min)) * (B2 * Kstep + (1 / 4) * L2max * (d : ℝ) * Kstep) / (N : ℝ) := by
    have heq : (1 / 2) * ∑ i : Fin d, (p i * (1 - p i) / κ (t + 1) i) *
          eval p (pderiv i (pderiv i f)) -
        ∑ i : Fin d, (x i * (1 - x i) / (2 * κ (t + 1) i)) *
          eval x (pderiv i (pderiv i f)) =
        (1 / 2) * ∑ i : Fin d, (1 / κ (t + 1) i) *
          ((p i * (1 - p i) - x i * (1 - x i)) * eval p (pderiv i (pderiv i f)) +
            x i * (1 - x i) *
              (eval p (pderiv i (pderiv i f)) - eval x (pderiv i (pderiv i f)))) := by
      rw [mul_sum, mul_sum, ← sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hκi_ne : κ (t + 1) i ≠ 0 := (lt_of_lt_of_le hκ_min (hκ (t + 1) i).1).ne'
      field_simp; ring
    rw [heq, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have hsum_le : |∑ i : Fin d, (1 / κ (t + 1) i) *
        ((p i * (1 - p i) - x i * (1 - x i)) * eval p (pderiv i (pderiv i f)) +
          x i * (1 - x i) *
            (eval p (pderiv i (pderiv i f)) - eval x (pderiv i (pderiv i f))))| ≤
        (1 / κ_min) * ((B2 * Kstep + (1 / 4) * L2max * (d : ℝ) * Kstep) / (N : ℝ)) := by
      calc _ ≤ ∑ i : Fin d, (1 / κ_min) *
            |(p i * (1 - p i) - x i * (1 - x i)) * eval p (pderiv i (pderiv i f)) +
              x i * (1 - x i) *
                (eval p (pderiv i (pderiv i f)) - eval x (pderiv i (pderiv i f)))| := by
            refine (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
            have hκi_pos : 0 < κ (t + 1) i := lt_of_lt_of_le hκ_min (hκ (t + 1) i).1
            rw [abs_mul, abs_of_nonneg (by positivity)]
            exact mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_left zero_le_one hκ_min (hκ (t + 1) i).1) (abs_nonneg _)
        _ = (1 / κ_min) * ∑ i : Fin d,
              |(p i * (1 - p i) - x i * (1 - x i)) * eval p (pderiv i (pderiv i f)) +
                x i * (1 - x i) *
                  (eval p (pderiv i (pderiv i f)) - eval x (pderiv i (pderiv i f)))| := by
            rw [mul_sum]
        _ ≤ (1 / κ_min) * ((B2 * Kstep + (1 / 4) * L2max * (d : ℝ) * Kstep) / (N : ℝ)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            calc _ ≤ ∑ i : Fin d, (mvPolyCoeffNorm (pderiv i (pderiv i f)) * (Kstep / (N : ℝ)) +
                  (1 / 4) * L2 i * ((d : ℝ) * (Kstep / (N : ℝ)))) := by
                  refine Finset.sum_le_sum fun i _ => (abs_add_le _ _).trans (add_le_add ?_ ?_)
                  · rw [abs_mul]
                    have hqdiff : |p i * (1 - p i) - x i * (1 - x i)| ≤ |p i - x i| := by
                      have hf : p i * (1 - p i) - x i * (1 - x i) =
                          (1 - p i - x i) * (p i - x i) := by ring
                      rw [hf, abs_mul]
                      exact mul_le_of_le_one_left (abs_nonneg _)
                        (abs_le.mpr ⟨by linarith [(hp i).2, (hx i).2],
                          by linarith [(hp i).1, (hx i).1]⟩)
                    calc _ ≤ (Kstep / (N : ℝ)) * mvPolyCoeffNorm (pderiv i (pderiv i f)) :=
                          mul_le_mul (hqdiff.trans (hpx_le i)) (abs_eval_le_mvPolyCoeffNorm _ hp)
                            (abs_nonneg _) (by positivity)
                      _ = mvPolyCoeffNorm (pderiv i (pderiv i f)) * (Kstep / (N : ℝ)) :=
                          mul_comm _ _
                  · rw [abs_mul]
                    have hxprod0 : 0 ≤ x i * (1 - x i) :=
                      mul_nonneg (hx i).1 (by linarith [(hx i).2])
                    have hxprod4 : x i * (1 - x i) ≤ 1 / 4 := by nlinarith [sq_nonneg (x i - 1 / 2)]
                    rw [abs_of_nonneg hxprod0]
                    have hsumpx : ∑ j : Fin d, |p j - x j| ≤ (d : ℝ) * (Kstep / (N : ℝ)) := by
                      calc ∑ j : Fin d, |p j - x j| ≤ ∑ _j : Fin d, (Kstep / (N : ℝ)) :=
                            Finset.sum_le_sum fun j _ => hpx_le j
                        _ = (d : ℝ) * (Kstep / (N : ℝ)) := by simp
                    have hlip : |eval p (pderiv i (pderiv i f)) - eval x (pderiv i (pderiv i f))| ≤
                        L2 i * ((d : ℝ) * (Kstep / (N : ℝ))) :=
                      (hL2 i x hx p hp).trans (mul_le_mul_of_nonneg_left hsumpx (hL20 i))
                    calc _ ≤ (1 / 4) * (L2 i * ((d : ℝ) * (Kstep / (N : ℝ)))) :=
                          mul_le_mul hxprod4 hlip (abs_nonneg _) (by positivity)
                      _ = (1 / 4) * L2 i * ((d : ℝ) * (Kstep / (N : ℝ))) := by ring
              _ = (B2 * Kstep + (1 / 4) * L2max * (d : ℝ) * Kstep) / (N : ℝ) := by
                  simp only [sum_add_distrib, ← sum_mul, ← mul_sum, hB2def, hL2maxdef]; ring
    calc (1 / 2) * _ ≤ (1 / 2) * ((1 / κ_min) *
          ((B2 * Kstep + (1 / 4) * L2max * (d : ℝ) * Kstep) / (N : ℝ))) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = (1 / (2 * κ_min)) * (B2 * Kstep + (1 / 4) * L2max * (d : ℝ) * Kstep) / (N : ℝ) := by ring
  have hT1 : |(N : ℝ) * (eval p f - eval x f) -
      ∑ i : Fin d, islandDrift M θ₁ θ₂ x i * eval x (pderiv i f)| ≤
      (C1 * (d : ℝ) * Kstep ^ 2 + B1 * Kdrift) / (N : ℝ) := by
    have hsplit : (N : ℝ) * (eval p f - eval x f) -
        ∑ i : Fin d, islandDrift M θ₁ θ₂ x i * eval x (pderiv i f) =
        (N : ℝ) * (eval p f - eval x f - ∑ i : Fin d, (p i - x i) * eval x (pderiv i f)) +
          ∑ i : Fin d, ((N : ℝ) * (p i - x i) - islandDrift M θ₁ θ₂ x i) *
            eval x (pderiv i f) := by
      have hsum_eq : ∑ i : Fin d, ((N : ℝ) * (p i - x i) - islandDrift M θ₁ θ₂ x i) *
            eval x (pderiv i f) =
          (N : ℝ) * (∑ i : Fin d, (p i - x i) * eval x (pderiv i f)) -
            ∑ i : Fin d, islandDrift M θ₁ θ₂ x i * eval x (pderiv i f) := by
        rw [mul_sum, ← sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [hsum_eq]; ring
    rw [hsplit]
    refine (abs_add_le _ _).trans ?_
    have ha : |(N : ℝ) * (eval p f - eval x f -
        ∑ i : Fin d, (p i - x i) * eval x (pderiv i f))| ≤ C1 * (d : ℝ) * Kstep ^ 2 / (N : ℝ) := by
      rw [abs_mul, abs_of_nonneg hNpos.le]
      have hsqsum : ∑ i : Fin d, (p i - x i) ^ 2 ≤ (d : ℝ) * (Kstep / (N : ℝ)) ^ 2 := by
        calc ∑ i : Fin d, (p i - x i) ^ 2 ≤ ∑ _i : Fin d, (Kstep / (N : ℝ)) ^ 2 := by
              refine Finset.sum_le_sum fun i _ => ?_
              rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hpx_le i) 2
          _ = (d : ℝ) * (Kstep / (N : ℝ)) ^ 2 := by simp
      calc (N : ℝ) * |eval p f - eval x f - ∑ i : Fin d, (p i - x i) * eval x (pderiv i f)|
          ≤ (N : ℝ) * (C1 * ∑ i : Fin d, (p i - x i) ^ 2) :=
            mul_le_mul_of_nonneg_left (ht1 x hx p hp) hNpos.le
        _ ≤ (N : ℝ) * (C1 * ((d : ℝ) * (Kstep / (N : ℝ)) ^ 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsqsum hC1) hNpos.le
        _ = C1 * (d : ℝ) * Kstep ^ 2 / (N : ℝ) := by field_simp
    have hb : |∑ i : Fin d, ((N : ℝ) * (p i - x i) - islandDrift M θ₁ θ₂ x i) *
        eval x (pderiv i f)| ≤ B1 * Kdrift / (N : ℝ) := by
      calc _ ≤ ∑ i : Fin d, |((N : ℝ) * (p i - x i) - islandDrift M θ₁ θ₂ x i) *
            eval x (pderiv i f)| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin d, (Kdrift / (N : ℝ)) * mvPolyCoeffNorm (pderiv i f) := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [abs_mul]
            exact mul_le_mul (hpx_err i) (abs_eval_le_mvPolyCoeffNorm _ hx)
              (abs_nonneg _) (by positivity)
        _ = B1 * Kdrift / (N : ℝ) := by rw [← mul_sum, ← hB1def]; ring
    calc _ ≤ C1 * (d : ℝ) * Kstep ^ 2 / (N : ℝ) + B1 * Kdrift / (N : ℝ) := add_le_add ha hb
      _ = (C1 * (d : ℝ) * Kstep ^ 2 + B1 * Kdrift) / (N : ℝ) := by ring
  have hTR3 : |(N : ℝ) * inhomExpect ch t R3 k| ≤
      (3 / (4 * κ_min ^ 2)) * (d : ℝ) * C3 / (N : ℝ) := by
    rw [abs_mul, abs_of_nonneg hNpos.le]
    calc (N : ℝ) * |inhomExpect ch t R3 k|
        ≤ (N : ℝ) * ((3 / (4 * κ_min ^ 2)) * (d : ℝ) * C3 / (N : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hER3 hNpos.le
      _ = (3 / (4 * κ_min ^ 2)) * (d : ℝ) * C3 / (N : ℝ) := by field_simp
  let term1 := (N : ℝ) * (eval p f - eval x f) -
    ∑ i : Fin d, islandDrift M θ₁ θ₂ x i * eval x (pderiv i f)
  let term2a := (N : ℝ) * ((1 / 2) * ∑ i : Fin d,
      (p i * (1 - p i) / ((varyingDemeSize κ N (t + 1) i : ℕ) : ℝ)) *
        eval p (pderiv i (pderiv i f))) -
    (1 / 2) * ∑ i : Fin d, (p i * (1 - p i) / κ (t + 1) i) * eval p (pderiv i (pderiv i f))
  let term2b := (1 / 2) * ∑ i : Fin d, (p i * (1 - p i) / κ (t + 1) i) *
      eval p (pderiv i (pderiv i f)) -
    ∑ i : Fin d, (x i * (1 - x i) / (2 * κ (t + 1) i)) * eval x (pderiv i (pderiv i f))
  let term3 := (N : ℝ) * ((1 / 6) * ∑ i : Fin d, ∑ j : Fin d, ∑ l : Fin d,
    inhomExpect ch t (fun k' => (varyingGrid κ N (t + 1) k' i - p i) *
      (varyingGrid κ N (t + 1) k' j - p j) * (varyingGrid κ N (t + 1) k' l - p l)) k *
      eval p (pderiv l (pderiv j (pderiv i f))))
  let term4 := (N : ℝ) * inhomExpect ch t R3 k
  have htotal : (N : ℝ) * (inhomExpect ch t (fun k' => eval (varyingGrid κ N (t + 1) k') f) k -
      eval x f) - islandVaryingGen M θ₁ θ₂ (κ (t + 1)) f x =
      term1 + term2a + term2b + term3 + term4 := by
    have h1 : inhomExpect ch t (fun k' => eval (varyingGrid κ N (t + 1) k') f) k - eval x f =
        (inhomExpect ch t (fun k' => eval (varyingGrid κ N (t + 1) k') f) k - eval p f) +
        (eval p f - eval x f) := by ring
    rw [h1, hE_decomp]
    dsimp only [islandVaryingGen, term1, term2a, term2b, term3, term4]
    ring
  change |(N : ℝ) * (inhomExpect ch t (fun k' => eval (varyingGrid κ N (t + 1) k') f) k -
      eval x f) - islandVaryingGen M θ₁ θ₂ (κ (t + 1)) f x| ≤ C / (N : ℝ)
  rw [htotal]
  have ha1 := abs_add_le (term1 + term2a + term2b + term3) term4
  have ha2 := abs_add_le (term1 + term2a + term2b) term3
  have ha3 := abs_add_le (term1 + term2a) term2b
  have ha4 := abs_add_le term1 term2a
  have hCeq : C / (N : ℝ) =
      (C1 * (d : ℝ) * Kstep ^ 2 + B1 * Kdrift) / (N : ℝ) +
      (1 / (4 * κ_min ^ 2)) * B2 / (N : ℝ) +
      (1 / (2 * κ_min)) * (B2 * Kstep + (1 / 4) * L2max * (d : ℝ) * Kstep) / (N : ℝ) +
      (1 / (6 * κ_min ^ 2)) * B3 / (N : ℝ) +
      (3 / (4 * κ_min ^ 2)) * (d : ℝ) * C3 / (N : ℝ) := by dsimp [C]; ring
  linarith

/-- Source: birkner_blath_mohle_steinrucken_tams2009; berestycki2009; nagylaki1992, ch. 6. -/
theorem islandVaryingWF_generatorError_le {d : ℕ} (hd : 0 < d) {M θ₁ θ₂ : ℝ}
    (hM : 0 ≤ M) (hθ₁ : 0 ≤ θ₁) (hθ₂ : 0 ≤ θ₂)
    {κ : ℕ → Fin d → ℝ} {κ_min κ_max : ℝ} (hκ_min : 0 < κ_min)
    (hκ : ∀ t i, κ_min ≤ κ t i ∧ κ t i ≤ κ_max)
    (f : MvPolynomial (Fin d) ℝ) :
    ∃ C ≥ 0, ∀ᶠ N in atTop, ∀ (t : ℕ) (k : VaryingIslandState d κ N t),
      |(N : ℝ) * (inhomExpect (islandVaryingChain M θ₁ θ₂ κ N) t
          (fun k' => eval (varyingGrid κ N (t + 1) k') f) k -
          eval (varyingGrid κ N t k) f) -
        islandVaryingGen M θ₁ θ₂ (κ (t + 1)) f (varyingGrid κ N t k)| ≤ C / (N : ℝ) := by
  obtain ⟨C, hC, hbound⟩ :=
    islandVaryingWF_generatorError_le_uniform (κ_max := κ_max) hd hM hθ₁ hθ₂ hκ_min f
  refine ⟨C, hC, ?_⟩
  filter_upwards [hbound] with N hN t k
  exact hN κ hκ t k

/-- Source: birkner_blath_mohle_steinrucken_tams2009; berestycki2009; ethier_kurtz1986, ch. 4. -/
theorem islandVaryingWF_generatorLimit {d : ℕ} (hd : 0 < d) {M θ₁ θ₂ : ℝ}
    (hM : 0 ≤ M) (hθ₁ : 0 ≤ θ₁) (hθ₂ : 0 ≤ θ₂)
    {κ : ℕ → Fin d → ℝ} {κ_min κ_max : ℝ} (hκ_min : 0 < κ_min)
    (hκ : ∀ t i, κ_min ≤ κ t i ∧ κ t i ≤ κ_max)
    (f : MvPolynomial (Fin d) ℝ) :
    Tendsto (fun N : ℕ => ⨆ t : ℕ, ⨆ k : VaryingIslandState d κ N t,
      |(N : ℝ) * (inhomExpect (islandVaryingChain M θ₁ θ₂ κ N) t
          (fun k' => eval (varyingGrid κ N (t + 1) k') f) k -
          eval (varyingGrid κ N t k) f) -
        islandVaryingGen M θ₁ θ₂ (κ (t + 1)) f (varyingGrid κ N t k)|)
      atTop (𝓝 0) := by
  obtain ⟨C, hC, hbound⟩ := islandVaryingWF_generatorError_le hd hM hθ₁ hθ₂ hκ_min hκ f
  refine squeeze_zero'
    (Eventually.of_forall fun N => Real.iSup_nonneg fun _ => Real.iSup_nonneg fun _ => abs_nonneg _)
    ?_ (tendsto_const_div_atTop_nhds_zero_nat C)
  filter_upwards [hbound, eventually_ge_atTop 1] with N hN hN1
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  exact Real.iSup_le (fun t => Real.iSup_le (fun k => hN t k) (by positivity)) (by positivity)

/-- Source: birkner_blath_mohle_steinrucken_tams2009; berestycki2009; ethier_kurtz1986, ch. 4. -/
theorem islandVaryingWF_martingale_problem_error_le {d : ℕ} (hd : 0 < d) {M θ₁ θ₂ : ℝ}
    (hM : 0 ≤ M) (hθ₁ : 0 ≤ θ₁) (hθ₂ : 0 ≤ θ₂)
    {κ : ℕ → Fin d → ℝ} {κ_min κ_max : ℝ} (hκ_min : 0 < κ_min)
    (hκ : ∀ t i, κ_min ≤ κ t i ∧ κ t i ≤ κ_max)
    (f : MvPolynomial (Fin d) ℝ) :
    ∃ C ≥ 0, ∀ᶠ N in atTop, ∀ (t₀ m : ℕ) (k : VaryingIslandState d κ N t₀),
      |inhomExpectN (islandVaryingChain M θ₁ θ₂ κ N) t₀ m
          (fun k' => eval (varyingGrid κ N (t₀ + m) k') f) k -
        eval (varyingGrid κ N t₀ k) f -
        (1 / (N : ℝ)) * ∑ r ∈ Finset.range m,
          inhomExpectN (islandVaryingChain M θ₁ θ₂ κ N) t₀ r
            (fun k' => islandVaryingGen M θ₁ θ₂ (κ (t₀ + r + 1)) f
              (varyingGrid κ N (t₀ + r) k')) k| ≤
        (m : ℝ) / (N : ℝ) ^ 2 * C := by
  obtain ⟨C, hC, hbound⟩ := islandVaryingWF_generatorError_le hd hM hθ₁ hθ₂ hκ_min hκ f
  refine ⟨C, hC, ?_⟩
  filter_upwards [hbound, eventually_ge_atTop 1] with N hN hN1 t₀ m k
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hmp := inhom_martingale_problem_error_le (islandVaryingChain M θ₁ θ₂ κ N) hNpos
    (varyingGrid κ N) (fun x => eval x f)
    (fun s => islandVaryingGen M θ₁ θ₂ (κ (s + 1)) f) hN t₀ m k
  have hrhs : (m : ℝ) / (N : ℝ) * (C / (N : ℝ)) = (m : ℝ) / (N : ℝ) ^ 2 * C := by field_simp
  rwa [hrhs] at hmp

/-- Source: birkner_blath_mohle_steinrucken_tams2009; berestycki2009; ethier_kurtz1986, ch. 4. -/
theorem islandVaryingWF_martingale_problem_tendsto {d : ℕ} (hd : 0 < d) {M θ₁ θ₂ : ℝ}
    (hM : 0 ≤ M) (hθ₁ : 0 ≤ θ₁) (hθ₂ : 0 ≤ θ₂)
    {κ : ℕ → Fin d → ℝ} {κ_min κ_max : ℝ} (hκ_min : 0 < κ_min)
    (hκ : ∀ t i, κ_min ≤ κ t i ∧ κ t i ≤ κ_max)
    (f : MvPolynomial (Fin d) ℝ) (t₀ : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun N : ℕ => ⨆ k : VaryingIslandState d κ N t₀,
      |inhomExpectN (islandVaryingChain M θ₁ θ₂ κ N) t₀ ⌊t * (N : ℝ)⌋₊
          (fun k' => eval (varyingGrid κ N (t₀ + ⌊t * (N : ℝ)⌋₊) k') f) k -
        eval (varyingGrid κ N t₀ k) f -
        (1 / (N : ℝ)) * ∑ r ∈ Finset.range ⌊t * (N : ℝ)⌋₊,
          inhomExpectN (islandVaryingChain M θ₁ θ₂ κ N) t₀ r
            (fun k' => islandVaryingGen M θ₁ θ₂ (κ (t₀ + r + 1)) f
              (varyingGrid κ N (t₀ + r) k')) k|)
      atTop (𝓝 0) := by
  obtain ⟨C, hC, hbound⟩ :=
    islandVaryingWF_martingale_problem_error_le hd hM hθ₁ hθ₂ hκ_min hκ f
  refine squeeze_zero' (Eventually.of_forall fun N => Real.iSup_nonneg fun _ => abs_nonneg _)
    ?_ (tendsto_const_div_atTop_nhds_zero_nat (t * C))
  filter_upwards [hbound, eventually_ge_atTop 1] with N hN hN1
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  refine Real.iSup_le (fun k => (hN t₀ ⌊t * (N : ℝ)⌋₊ k).trans ?_) (by positivity)
  have hfl : (⌊t * (N : ℝ)⌋₊ : ℝ) ≤ t * (N : ℝ) := Nat.floor_le (by positivity)
  calc (⌊t * (N : ℝ)⌋₊ : ℝ) / (N : ℝ) ^ 2 * C
      ≤ (t * (N : ℝ)) / (N : ℝ) ^ 2 * C := by gcongr
    _ = t * C / (N : ℝ) := by field_simp

/-- Source: birkner_blath_mohle_steinrucken_tams2009; berestycki2009. -/
def bottleneckScale {d : ℕ} (t₁ t₂ : ℕ) (κ_hi κ_lo : ℝ) : ℕ → Fin d → ℝ :=
  fun t _ => if t₁ ≤ t ∧ t < t₂ then κ_lo else κ_hi

/-- Source: birkner_blath_mohle_steinrucken_tams2009; berestycki2009. -/
theorem bottleneckScale_bounds {d : ℕ} (t₁ t₂ : ℕ) {κ_hi κ_lo : ℝ} (hlo : κ_lo ≤ κ_hi) :
    ∀ t i, κ_lo ≤ bottleneckScale (d := d) t₁ t₂ κ_hi κ_lo t i ∧
      bottleneckScale (d := d) t₁ t₂ κ_hi κ_lo t i ≤ κ_hi := by
  intro t i
  dsimp only [bottleneckScale]
  split_ifs
  · exact ⟨le_rfl, hlo⟩
  · exact ⟨hlo, le_rfl⟩

/-- Source: birkner_blath_mohle_steinrucken_tams2009; berestycki2009. -/
theorem bottleneck_variance_amplification {κ_lo κ_hi : ℝ} (hpos : 0 < κ_lo) (hlt : κ_lo < κ_hi) :
    1 / (2 * κ_hi) < 1 / (2 * κ_lo) :=
  one_div_lt_one_div_of_lt (by positivity) (by linarith)

/-- Source: nagylaki1992, ch. 6; birkner_blath_mohle_steinrucken_tams2009. -/
theorem islandVaryingDrift_nondegenerate_of_pos {d : ℕ} {M : ℝ} (hM : 0 < M)
    (θ₁ θ₂ : ℝ) (κ_step : Fin d → ℝ) {x : Fin d → ℝ} (hnc : ∃ i j : Fin d, x i ≠ x j) :
    (∃ i : Fin d, M * (demeMean x - x i) ≠ 0) ∧
    (∃ i : Fin d, islandVaryingGen M θ₁ θ₂ κ_step (X i) x ≠
      islandVaryingGen 0 θ₁ θ₂ κ_step (X i) x) := by
  obtain ⟨i, j, hij⟩ := hnc
  have hex : ∃ l : Fin d, demeMean x - x l ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hij ((show x i = demeMean x by linarith [hall i]).trans
      (show x j = demeMean x by linarith [hall j]).symm)
  obtain ⟨l, hl⟩ := hex
  refine ⟨⟨l, mul_ne_zero hM.ne' hl⟩, ⟨l, ?_⟩⟩
  have hgen : ∀ m : ℝ, islandVaryingGen m θ₁ θ₂ κ_step (X l) x = islandDrift m θ₁ θ₂ x l := by
    intro m
    dsimp only [islandVaryingGen]
    have h2 : ∑ r : Fin d, (x r * (1 - x r) / (2 * κ_step r)) *
        eval x (pderiv r (pderiv r (X l))) = 0 := by
      refine Finset.sum_eq_zero fun r _ => ?_
      by_cases hrl : r = l
      · subst hrl; simp
      · rw [pderiv_X_of_ne (Ne.symm hrl), map_zero, map_zero, mul_zero]
    rw [h2, add_zero, Finset.sum_eq_single l]
    · simp
    · intro r _ hrl; rw [pderiv_X_of_ne (Ne.symm hrl), map_zero, mul_zero]
    · simp
  rw [hgen M, hgen 0]
  intro heq
  have hdiff : M * (demeMean x - x l) = 0 := by
    dsimp only [islandDrift] at heq; linarith
  exact mul_ne_zero hM.ne' hl hdiff

/-- Source: birkner_blath_mohle_steinrucken_tams2009; berestycki2009. -/
noncomputable def macroBottleneckScale {d : ℕ} (f : ℝ → Fin d → ℝ) (N t : ℕ) : Fin d → ℝ :=
  f ((t : ℝ) / (N : ℝ))

/-- Source: birkner_blath_mohle_steinrucken_tams2009; berestycki2009. -/
noncomputable def macroStepBottleneck {d : ℕ} (T₁ T₂ κ_hi κ_lo : ℝ) : ℝ → Fin d → ℝ :=
  fun τ _ => if T₁ ≤ τ ∧ τ < T₂ then κ_lo else κ_hi

/-- Source: birkner_blath_mohle_steinrucken_tams2009; berestycki2009. -/
theorem macroStepBottleneck_bounds {d : ℕ} (T₁ T₂ : ℝ) {κ_hi κ_lo : ℝ} (hlo : κ_lo ≤ κ_hi) :
    ∀ τ i, κ_lo ≤ macroStepBottleneck (d := d) T₁ T₂ κ_hi κ_lo τ i ∧
      macroStepBottleneck (d := d) T₁ T₂ κ_hi κ_lo τ i ≤ κ_hi := by
  intro τ i
  dsimp only [macroStepBottleneck]
  split_ifs
  · exact ⟨le_rfl, hlo⟩
  · exact ⟨hlo, le_rfl⟩

/-- Source: birkner_blath_mohle_steinrucken_tams2009; berestycki2009; nagylaki1992, ch. 6. -/
noncomputable def islandMacroVaryingChain {d : ℕ} (M θ₁ θ₂ : ℝ) (f : ℝ → Fin d → ℝ) (N : ℕ) :
    InhomChain (VaryingIslandState d (macroBottleneckScale f N) N) :=
  islandVaryingChain M θ₁ θ₂ (macroBottleneckScale f N) N

/-- Source: birkner_blath_mohle_steinrucken_tams2009; berestycki2009; nagylaki1992, ch. 6. -/
theorem islandMacroVaryingWF_generatorError_le {d : ℕ} (hd : 0 < d) {M θ₁ θ₂ : ℝ}
    (hM : 0 ≤ M) (hθ₁ : 0 ≤ θ₁) (hθ₂ : 0 ≤ θ₂)
    {g : ℝ → Fin d → ℝ} {κ_min κ_max : ℝ} (hκ_min : 0 < κ_min)
    (hg : ∀ τ i, 0 ≤ τ → κ_min ≤ g τ i ∧ g τ i ≤ κ_max)
    (f : MvPolynomial (Fin d) ℝ) :
    ∃ C ≥ 0, ∀ᶠ N in atTop,
      ∀ (t : ℕ) (k : VaryingIslandState d (macroBottleneckScale g N) N t),
        |(N : ℝ) * (inhomExpect (islandMacroVaryingChain M θ₁ θ₂ g N) t
            (fun k' => eval (varyingGrid (macroBottleneckScale g N) N (t + 1) k') f) k -
            eval (varyingGrid (macroBottleneckScale g N) N t k) f) -
          islandVaryingGen M θ₁ θ₂ (macroBottleneckScale g N (t + 1)) f
            (varyingGrid (macroBottleneckScale g N) N t k)| ≤ C / (N : ℝ) := by
  obtain ⟨C, hC, hbound⟩ :=
    islandVaryingWF_generatorError_le_uniform (κ_max := κ_max) hd hM hθ₁ hθ₂ hκ_min f
  refine ⟨C, hC, ?_⟩
  filter_upwards [hbound] with N hN t k
  exact hN (macroBottleneckScale g N) (fun s i => hg ((s : ℝ) / (N : ℝ)) i (by positivity)) t k

/-- Source: birkner_blath_mohle_steinrucken_tams2009; berestycki2009; ethier_kurtz1986, ch. 4. -/
theorem islandMacroVaryingWF_martingale_problem_error_le {d : ℕ} (hd : 0 < d) {M θ₁ θ₂ : ℝ}
    (hM : 0 ≤ M) (hθ₁ : 0 ≤ θ₁) (hθ₂ : 0 ≤ θ₂)
    {g : ℝ → Fin d → ℝ} {κ_min κ_max : ℝ} (hκ_min : 0 < κ_min)
    (hg : ∀ τ i, 0 ≤ τ → κ_min ≤ g τ i ∧ g τ i ≤ κ_max)
    (f : MvPolynomial (Fin d) ℝ) :
    ∃ C ≥ 0, ∀ᶠ N in atTop,
      ∀ (t₀ m : ℕ) (k : VaryingIslandState d (macroBottleneckScale g N) N t₀),
        |inhomExpectN (islandMacroVaryingChain M θ₁ θ₂ g N) t₀ m
            (fun k' => eval (varyingGrid (macroBottleneckScale g N) N (t₀ + m) k') f) k -
          eval (varyingGrid (macroBottleneckScale g N) N t₀ k) f -
          (1 / (N : ℝ)) * ∑ r ∈ Finset.range m,
            inhomExpectN (islandMacroVaryingChain M θ₁ θ₂ g N) t₀ r
              (fun k' => islandVaryingGen M θ₁ θ₂ (macroBottleneckScale g N (t₀ + r + 1)) f
                (varyingGrid (macroBottleneckScale g N) N (t₀ + r) k')) k| ≤
          (m : ℝ) / (N : ℝ) ^ 2 * C := by
  obtain ⟨C, hC, hbound⟩ :=
    islandMacroVaryingWF_generatorError_le hd hM hθ₁ hθ₂ hκ_min hg f
  refine ⟨C, hC, ?_⟩
  filter_upwards [hbound, eventually_ge_atTop 1] with N hN hN1 t₀ m k
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hmp := inhom_martingale_problem_error_le (islandMacroVaryingChain M θ₁ θ₂ g N) hNpos
    (varyingGrid (macroBottleneckScale g N) N) (fun x => eval x f)
    (fun s => islandVaryingGen M θ₁ θ₂ (macroBottleneckScale g N (s + 1)) f) hN t₀ m k
  have hrhs : (m : ℝ) / (N : ℝ) * (C / (N : ℝ)) = (m : ℝ) / (N : ℝ) ^ 2 * C := by field_simp
  rwa [hrhs] at hmp

/-- Source: birkner_blath_mohle_steinrucken_tams2009; berestycki2009; ethier_kurtz1986, ch. 4. -/
theorem islandMacroVaryingWF_martingale_problem_tendsto {d : ℕ} (hd : 0 < d) {M θ₁ θ₂ : ℝ}
    (hM : 0 ≤ M) (hθ₁ : 0 ≤ θ₁) (hθ₂ : 0 ≤ θ₂)
    {g : ℝ → Fin d → ℝ} {κ_min κ_max : ℝ} (hκ_min : 0 < κ_min)
    (hg : ∀ τ i, 0 ≤ τ → κ_min ≤ g τ i ∧ g τ i ≤ κ_max)
    (f : MvPolynomial (Fin d) ℝ) (t₀ : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun N : ℕ => ⨆ k : VaryingIslandState d (macroBottleneckScale g N) N t₀,
      |inhomExpectN (islandMacroVaryingChain M θ₁ θ₂ g N) t₀ ⌊t * (N : ℝ)⌋₊
          (fun k' => eval
            (varyingGrid (macroBottleneckScale g N) N (t₀ + ⌊t * (N : ℝ)⌋₊) k') f) k -
        eval (varyingGrid (macroBottleneckScale g N) N t₀ k) f -
        (1 / (N : ℝ)) * ∑ r ∈ Finset.range ⌊t * (N : ℝ)⌋₊,
          inhomExpectN (islandMacroVaryingChain M θ₁ θ₂ g N) t₀ r
            (fun k' => islandVaryingGen M θ₁ θ₂ (macroBottleneckScale g N (t₀ + r + 1)) f
              (varyingGrid (macroBottleneckScale g N) N (t₀ + r) k')) k|)
      atTop (𝓝 0) := by
  obtain ⟨C, hC, hbound⟩ :=
    islandMacroVaryingWF_martingale_problem_error_le hd hM hθ₁ hθ₂ hκ_min hg f
  refine squeeze_zero' (Eventually.of_forall fun N => Real.iSup_nonneg fun _ => abs_nonneg _)
    ?_ (tendsto_const_div_atTop_nhds_zero_nat (t * C))
  filter_upwards [hbound, eventually_ge_atTop 1] with N hN hN1
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  refine Real.iSup_le (fun k => (hN t₀ ⌊t * (N : ℝ)⌋₊ k).trans ?_) (by positivity)
  have hfl : (⌊t * (N : ℝ)⌋₊ : ℝ) ≤ t * (N : ℝ) := Nat.floor_le (by positivity)
  calc (⌊t * (N : ℝ)⌋₊ : ℝ) / (N : ℝ) ^ 2 * C
      ≤ (t * (N : ℝ)) / (N : ℝ) ^ 2 * C := by gcongr
    _ = t * C / (N : ℝ) := by field_simp

/-- Source: birkner_blath_mohle_steinrucken_tams2009; berestycki2009. -/
theorem macroStepBottleneck_persistence {T₁ T₂ T : ℝ}
    (hT₁ : 0 ≤ T₁) (hT₁₂ : T₁ < T₂) (hT₂ : T₂ ≤ T) :
    let bottleneckCount : ℕ → ℕ := fun N =>
      ((Finset.range ⌊T * (N : ℝ)⌋₊).filter
        (fun r : ℕ => T₁ ≤ (r : ℝ) / (N : ℝ) ∧ (r : ℝ) / (N : ℝ) < T₂)).card
    Tendsto (fun N : ℕ => (bottleneckCount N : ℝ) / (N : ℝ)) atTop (𝓝 (T₂ - T₁)) := by
  intro bottleneckCount
  have hdiff_pos : 0 < T₂ - T₁ := sub_pos.mpr hT₁₂
  rw [Metric.tendsto_atTop]
  intro ε hε
  refine ⟨max 1 (max ⌈2 / (T₂ - T₁)⌉₊ (⌈2 / ε⌉₊ + 1)), fun N hN => ?_⟩
  have hN1 : 1 ≤ N := le_trans (le_max_left _ _) hN
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN2 : 2 / (T₂ - T₁) ≤ (N : ℝ) := (Nat.le_ceil (2 / (T₂ - T₁))).trans (by
    exact_mod_cast le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN)
  have hNε : 2 / ε < (N : ℝ) := by
    have hle : ⌈2 / ε⌉₊ + 1 ≤ N :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
    have hceil : 2 / ε ≤ (⌈2 / ε⌉₊ : ℝ) := Nat.le_ceil (2 / ε)
    have hlt : (⌈2 / ε⌉₊ : ℝ) < (N : ℝ) := by exact_mod_cast (show ⌈2 / ε⌉₊ < N by omega)
    linarith
  set a : ℕ := ⌈T₁ * (N : ℝ)⌉₊
  set b : ℕ := ⌈T₂ * (N : ℝ)⌉₊
  set c : ℕ := min ⌊T * (N : ℝ)⌋₊ b
  have hset : (Finset.range ⌊T * (N : ℝ)⌋₊).filter
      (fun r : ℕ => T₁ ≤ (r : ℝ) / (N : ℝ) ∧ (r : ℝ) / (N : ℝ) < T₂) = Finset.Ico a c := by
    ext r
    simp only [mem_filter, mem_range, mem_Ico, c, lt_min_iff]
    constructor
    · rintro ⟨hrT, h1, h2⟩
      refine ⟨Nat.ceil_le.mpr ((le_div_iff₀ hNpos).mp h1), hrT,
        Nat.lt_ceil.mpr ((div_lt_iff₀ hNpos).mp h2)⟩
    · rintro ⟨ha, hrT, hb⟩
      exact ⟨hrT, (le_div_iff₀ hNpos).mpr (Nat.ceil_le.mp ha),
        (div_lt_iff₀ hNpos).mpr (Nat.lt_ceil.mp hb)⟩
  have hcard : bottleneckCount N = c - a := by
    dsimp only [bottleneckCount]
    rw [hset, Nat.card_Ico]
  have ha_lo : T₁ * (N : ℝ) ≤ (a : ℝ) := Nat.le_ceil _
  have ha_hi : (a : ℝ) < T₁ * (N : ℝ) + 1 := Nat.ceil_lt_add_one (mul_nonneg hT₁ hNpos.le)
  have hb_lo : T₂ * (N : ℝ) ≤ (b : ℝ) := Nat.le_ceil _
  have hb_hi : (b : ℝ) < T₂ * (N : ℝ) + 1 :=
    Nat.ceil_lt_add_one (mul_nonneg (le_trans hT₁ hT₁₂.le) hNpos.le)
  have hfl_lo : T * (N : ℝ) - 1 < (⌊T * (N : ℝ)⌋₊ : ℝ) := by
    linarith [Nat.lt_floor_add_one (T * (N : ℝ))]
  have hc_lo : T₂ * (N : ℝ) - 1 ≤ (c : ℝ) := by
    dsimp only [c]
    rw [Nat.cast_min]
    exact le_min (by nlinarith) (by linarith)
  have hc_hi : (c : ℝ) ≤ T₂ * (N : ℝ) + 1 := by
    dsimp only [c]
    rw [Nat.cast_min]
    exact (min_le_right _ _).trans hb_hi.le
  have h2le : 2 ≤ (T₂ - T₁) * (N : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hN2 hdiff_pos.le
    have hid : (T₂ - T₁) * (2 / (T₂ - T₁)) = 2 := by field_simp
    linarith
  have hac : a ≤ c := by
    have hreal : (a : ℝ) ≤ (c : ℝ) := by linarith
    exact_mod_cast hreal
  have hcast : (bottleneckCount N : ℝ) = (c : ℝ) - (a : ℝ) := by
    rw [hcard, Nat.cast_sub hac]
  rw [Real.dist_eq, hcast]
  have herr : |((c : ℝ) - (a : ℝ)) / (N : ℝ) - (T₂ - T₁)| ≤ 2 / (N : ℝ) := by
    have hnum : ((c : ℝ) - (a : ℝ)) / (N : ℝ) - (T₂ - T₁) =
        (((c : ℝ) - (a : ℝ)) - (T₂ - T₁) * (N : ℝ)) / (N : ℝ) := by field_simp
    rw [hnum, abs_div, abs_of_pos hNpos]
    refine div_le_div_of_nonneg_right ?_ hNpos.le
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hlt : 2 / (N : ℝ) < ε :=
    (div_lt_iff₀ hNpos).mpr (((div_lt_iff₀ hε).mp hNε).trans_eq (mul_comm _ _))
  exact lt_of_le_of_lt herr hlt

end IslandVarying

end Rhone.Diffusion.InteractingIslandExtended
