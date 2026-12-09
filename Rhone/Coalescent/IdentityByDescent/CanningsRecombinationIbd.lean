/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.CanningsInbreedingEffective
public import Rhone.MarkovChain.HaploidRecombinationHeterozygosity
public import Rhone.MarkovChain.JumpProcesses.WeightedUpdates
public import Rhone.MarkovChain.Trajectory

/-! # Founder identity by descent in multilocus Cannings reproduction with recombination -/

@[expose] public section
noncomputable section

namespace Rhone.Coalescent.CanningsRecombinationIbd

open Finset Rhone.MarkovChain
open Rhone.MarkovChain.EffectiveSize
open Rhone.MarkovChain.HaploidRecombination (sourceSlot)
open Rhone.MarkovChain.DiploidRecombination (switchWeight)

abbrev Arrangement (N : ℕ) (Ω : Type*) := Ω × Equiv.Perm (Fin N)

abbrev RecEvent (N K : ℕ) (Ω : Type*) := (Fin (K + 1) → Arrangement N Ω) × (Fin K → Bool)

abbrev MultilocusRoster (N K : ℕ) (A : Type*) := Fin N → Fin (K + 1) → A

def arrWeight {N : ℕ} {Ω : Type*} [Fintype Ω] (M : CanningsModel N Ω)
    (e : Arrangement N Ω) : ℝ :=
  M.w e.1 / (Fintype.card (Equiv.Perm (Fin N)) : ℝ)

def childParent {N : ℕ} {Ω : Type*} [Fintype Ω] (M : CanningsModel N Ω)
    (e : Arrangement N Ω) (j : Fin N) : Fin N :=
  ((M.offspringCopyEquiv e.1).symm (e.2 j)).1

def recWeight {N K : ℕ} {Ω : Type*} [Fintype Ω] (M : CanningsModel N Ω)
    (r : Fin K → unitInterval) (e : RecEvent N K Ω) : ℝ :=
  (∏ s : Fin (K + 1), arrWeight M (e.1 s)) * switchWeight r e.2

def offspringRoster {N K : ℕ} {Ω A : Type*} [Fintype Ω] (M : CanningsModel N Ω)
    (g : MultilocusRoster N K A) (e : RecEvent N K Ω) : MultilocusRoster N K A :=
  fun j l => g (childParent M (e.1 (sourceSlot e.2 l)) j) l

def locusIbd {N K : ℕ} {A : Type*} [DecidableEq A] (l : Fin (K + 1))
    (g : MultilocusRoster N K A) : ℝ :=
  distinctCopyIbd N (fun j => g j l)

def jointTwoLocusIbd {N : ℕ} {A : Type*} [DecidableEq A]
    (g : MultilocusRoster N 1 A) : ℝ :=
  distinctCopyIbd N (fun j => (g j 0, g j 1))

def nextExpect {N K : ℕ} {Ω A : Type*} [Fintype Ω] (M : CanningsModel N Ω)
    (r : Fin K → unitInterval) (f : MultilocusRoster N K A → ℝ)
    (g : MultilocusRoster N K A) : ℝ :=
  ∑ e : RecEvent N K Ω, recWeight M r e * f (offspringRoster M g e)

private theorem switchWeight_nonneg {K : ℕ} (r : Fin K → unitInterval) (sw : Fin K → Bool) :
    0 ≤ switchWeight r sw := by
  apply prod_nonneg
  intro j _
  split <;> linarith [(r j).property.1, (r j).property.2]

private theorem sum_switchWeight {K : ℕ} (r : Fin K → unitInterval) :
    ∑ sw : Fin K → Bool, switchWeight r sw = 1 := by
  unfold switchWeight
  rw [← Fintype.prod_sum (κ := fun _ : Fin K => Bool)
    (fun j b => if b = true then (r j : ℝ) else 1 - (r j : ℝ))]
  simp

theorem arrWeight_nonneg {N : ℕ} {Ω : Type*} [Fintype Ω] (M : CanningsModel N Ω)
    (e : Arrangement N Ω) : 0 ≤ arrWeight M e :=
  div_nonneg (M.w_nonneg e.1) (Nat.cast_nonneg _)

theorem sum_arrWeight {N : ℕ} {Ω : Type*} [Fintype Ω] (M : CanningsModel N Ω) :
    ∑ e : Arrangement N Ω, arrWeight M e = 1 := by
  have hcard : (Fintype.card (Equiv.Perm (Fin N)) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  rw [Fintype.sum_prod_type]
  simp only [arrWeight, ← sum_div, sum_const, card_univ, nsmul_eq_mul,
    mul_div_cancel_left₀ _ hcard, M.sum_w]

theorem recWeight_nonneg {N K : ℕ} {Ω : Type*} [Fintype Ω] (M : CanningsModel N Ω)
    (r : Fin K → unitInterval) (e : RecEvent N K Ω) : 0 ≤ recWeight M r e :=
  mul_nonneg (prod_nonneg fun _ _ => arrWeight_nonneg M _) (switchWeight_nonneg r e.2)

theorem sum_recWeight {N K : ℕ} {Ω : Type*} [Fintype Ω] (M : CanningsModel N Ω)
    (r : Fin K → unitInterval) : ∑ e : RecEvent N K Ω, recWeight M r e = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [recWeight, ← mul_sum, sum_switchWeight, mul_one]
  rw [← Fintype.prod_sum (κ := fun _ : Fin (K + 1) => Arrangement N Ω)
    (fun _ e => arrWeight M e)]
  simp only [sum_arrWeight, prod_const_one]

theorem distinctCopyIbd_perm {N : ℕ} {A : Type*} [DecidableEq A]
    (σ : Equiv.Perm (Fin N)) (h : Fin N → A) :
    distinctCopyIbd N (fun j => h (σ j)) = distinctCopyIbd N h := by
  unfold distinctCopyIbd
  refine Fintype.sum_equiv (σ.prodCongr σ) _ _ fun ⟨a, b⟩ => ?_
  simp only [Equiv.prodCongr_apply, Prod.map_apply, ne_eq, σ.injective.eq_iff]

theorem perm_pair_average {N : ℕ} (hN : 2 ≤ N) {x y : Fin N} (hxy : x ≠ y)
    (f : Fin N → Fin N → ℝ) :
    (∑ σ : Equiv.Perm (Fin N), f (σ x) (σ y)) /
        (Fintype.card (Equiv.Perm (Fin N)) : ℝ) =
      ∑ ab : Fin N × Fin N, distinctCopyPairMass N ab * f ab.1 ab.2 := by
  have hcard : (Fintype.card (Equiv.Perm (Fin N)) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  let S (u v : Fin N) : ℝ := ∑ σ : Equiv.Perm (Fin N), f (σ u) (σ v)
  have hconst (u v : Fin N) (huv : u ≠ v) : S u v = S x y := by
    let σ₁ := Equiv.swap x u
    let σ₂ := Equiv.swap (σ₁ y) v
    let τ := σ₁.trans σ₂
    have hτx : τ x = u := by
      change σ₂ (σ₁ x) = u
      have h1 : σ₁ x = u := Equiv.swap_apply_left x u
      have h2 : u ≠ σ₁ y := by
        rw [← h1]
        exact fun h => hxy (σ₁.injective h)
      rw [h1]
      exact Equiv.swap_apply_of_ne_of_ne h2 huv
    have hτy : τ y = v := Equiv.swap_apply_left (σ₁ y) v
    exact Fintype.sum_equiv (Equiv.mulRight τ) _ _ fun σ => by
      change f (σ u) (σ v) = f ((σ * τ) x) ((σ * τ) y)
      simp only [Equiv.Perm.mul_apply, hτx, hτy]
  have hL : (∑ ab : Fin N × Fin N, distinctCopyPairMass N ab * S ab.1 ab.2) = S x y := by
    have hpt (ab : Fin N × Fin N) :
        distinctCopyPairMass N ab * S ab.1 ab.2 = distinctCopyPairMass N ab * S x y := by
      by_cases hab : ab.1 = ab.2
      · simp [distinctCopyPairMass, hab]
      · rw [hconst ab.1 ab.2 hab]
    simp_rw [hpt, ← sum_mul, distinct_copy_pair_mass_sum N hN, one_mul]
  have hR : (∑ ab : Fin N × Fin N, distinctCopyPairMass N ab * S ab.1 ab.2) =
      (Fintype.card (Equiv.Perm (Fin N)) : ℝ) *
        (∑ ab : Fin N × Fin N, distinctCopyPairMass N ab * f ab.1 ab.2) := by
    calc
      _ = ∑ ab : Fin N × Fin N, ∑ σ : Equiv.Perm (Fin N),
            distinctCopyPairMass N ab * f (σ ab.1) (σ ab.2) := by
        apply sum_congr rfl
        intro ab _
        simp only [S, mul_sum]
      _ = ∑ σ : Equiv.Perm (Fin N), ∑ ab : Fin N × Fin N,
            distinctCopyPairMass N ab * f (σ ab.1) (σ ab.2) := sum_comm
      _ = ∑ _σ : Equiv.Perm (Fin N), ∑ ab : Fin N × Fin N,
            distinctCopyPairMass N ab * f ab.1 ab.2 := by
        apply sum_congr rfl
        intro σ _
        refine Fintype.sum_equiv (σ.prodCongr σ) _ _ fun ⟨a, b⟩ => ?_
        simp only [Equiv.prodCongr_apply, Prod.map_apply, distinctCopyPairMass,
          ne_eq, σ.injective.eq_iff]
      _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]
  rw [div_eq_iff hcard, mul_comm, ← hR, hL]

private theorem sum_prod_arrWeight {N K : ℕ} {Ω : Type*} [Fintype Ω] (M : CanningsModel N Ω)
    (slot : Fin (K + 1)) (φ : Arrangement N Ω → ℝ) :
    (∑ draws : Fin (K + 1) → Arrangement N Ω,
        (∏ s : Fin (K + 1), arrWeight M (draws s)) * φ (draws slot)) =
      ∑ e : Arrangement N Ω, arrWeight M e * φ e := by
  have hpt (draws : Fin (K + 1) → Arrangement N Ω) :
      (∏ s : Fin (K + 1), arrWeight M (draws s)) * φ (draws slot) =
        ∏ s : Fin (K + 1),
          if s = slot then arrWeight M (draws s) * φ (draws s) else arrWeight M (draws s) := by
    let F (s : Fin (K + 1)) : ℝ :=
      if s = slot then arrWeight M (draws s) * φ (draws s) else arrWeight M (draws s)
    change (∏ s : Fin (K + 1), arrWeight M (draws s)) * φ (draws slot) =
      ∏ s : Fin (K + 1), F s
    rw [← Finset.mul_prod_erase univ F (mem_univ slot),
      ← Finset.mul_prod_erase univ (fun s => arrWeight M (draws s)) (mem_univ slot)]
    have hslot : F slot = arrWeight M (draws slot) * φ (draws slot) := by
      simp [F]
    have hrest :
        (∏ s ∈ univ.erase slot, F s) = ∏ s ∈ univ.erase slot, arrWeight M (draws s) := by
      apply Finset.prod_congr rfl
      intro s hs
      simp only [F, (mem_erase.mp hs).1, ite_false]
    rw [hslot, hrest]
    ring
  simp_rw [hpt]
  rw [← Fintype.prod_sum (κ := fun _ : Fin (K + 1) => Arrangement N Ω)
    (fun s e => if s = slot then arrWeight M e * φ e else arrWeight M e)]
  rw [← Finset.mul_prod_erase univ _ (mem_univ slot)]
  simp only [ite_true]
  have hones : ∀ s ∈ univ.erase slot,
      (∑ e : Arrangement N Ω, if s = slot then arrWeight M e * φ e else arrWeight M e) = 1 := by
    intro s hs
    simp only [(mem_erase.mp hs).1, ite_false, sum_arrWeight]
  rw [Finset.prod_congr rfl hones, prod_const_one, mul_one]

theorem single_arr_expect_ibd {N : ℕ} {Ω A : Type*} [Fintype Ω] [DecidableEq A]
    (M : CanningsModel N Ω) (hN : 2 ≤ N) (g : Fin N → A) :
    (∑ e : Arrangement N Ω, arrWeight M e * distinctCopyIbd N (fun j => g (childParent M e j))) =
      M.pairCoalProb + (1 - M.pairCoalProb) * distinctCopyIbd N g := by
  have hcard : (Fintype.card (Equiv.Perm (Fin N)) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  rw [Fintype.sum_prod_type]
  have hinner (ω : Ω) :
      (∑ σ : Equiv.Perm (Fin N),
          arrWeight M (ω, σ) * distinctCopyIbd N (fun j => g (childParent M (ω, σ) j))) =
        M.w ω * distinctCopyIbd N (M.offspringLabel g ω) := by
    have hpt (σ : Equiv.Perm (Fin N)) :
        arrWeight M (ω, σ) * distinctCopyIbd N (fun j => g (childParent M (ω, σ) j)) =
          (M.w ω * distinctCopyIbd N (M.offspringLabel g ω)) /
            (Fintype.card (Equiv.Perm (Fin N)) : ℝ) := by
      have hp : distinctCopyIbd N (fun j => g (childParent M (ω, σ) j)) =
          distinctCopyIbd N (M.offspringLabel g ω) :=
        distinctCopyIbd_perm σ (M.offspringLabel g ω)
      rw [hp]
      unfold arrWeight
      ring
    simp_rw [hpt]
    rw [← sum_div, sum_const, card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ hcard]
  simp_rw [hinner]
  exact M.offspringDistinctIbd_eq_pairCoalProb hN g

/-- Source: durrett2008, sec. 1.2, proof of Thm. 1.3, p. 7; sec. 5.2, pp. 165–166. -/
theorem focal_locus_ibd_recursion {N K : ℕ} {Ω A : Type*} [Fintype Ω] [DecidableEq A]
    (M : CanningsModel N Ω) (hN : 2 ≤ N) (r : Fin K → unitInterval) (l : Fin (K + 1))
    (g : MultilocusRoster N K A) :
    nextExpect M r (locusIbd l) g =
      M.pairCoalProb + (1 - M.pairCoalProb) * locusIbd l g := by
  unfold nextExpect locusIbd
  rw [Fintype.sum_prod_type, sum_comm]
  have hinner (sw : Fin K → Bool) :
      (∑ draws : Fin (K + 1) → Arrangement N Ω,
          recWeight M r (draws, sw) *
            distinctCopyIbd N (fun j => offspringRoster M g (draws, sw) j l)) =
        switchWeight r sw *
          (M.pairCoalProb + (1 - M.pairCoalProb) * distinctCopyIbd N (fun j => g j l)) := by
    have ht (draws : Fin (K + 1) → Arrangement N Ω) :
        recWeight M r (draws, sw) *
            distinctCopyIbd N (fun j => offspringRoster M g (draws, sw) j l) =
          switchWeight r sw * ((∏ s : Fin (K + 1), arrWeight M (draws s)) *
            distinctCopyIbd N (fun j => g (childParent M (draws (sourceSlot sw l)) j) l)) := by
      unfold recWeight offspringRoster
      ring
    simp_rw [ht, ← mul_sum]
    rw [sum_prod_arrWeight M (sourceSlot sw l)
      (fun e => distinctCopyIbd N (fun j => g (childParent M e j) l)),
      single_arr_expect_ibd M hN (fun j => g j l)]
  simp_rw [hinner, ← sum_mul, sum_switchWeight r, one_mul]

/-- Source: durrett2008, sec. 1.2, proof of Thm. 1.3, p. 7; sec. 5.2, pp. 165–166. -/
theorem two_locus_marker_ibd_recursion {N : ℕ} {Ω A : Type*} [Fintype Ω] [DecidableEq A]
    (M : CanningsModel N Ω) (hN : 2 ≤ N) (r : Fin 1 → unitInterval) (l : Fin 2)
    (g : MultilocusRoster N 1 A) :
    nextExpect M r (locusIbd l) g =
      M.pairCoalProb + (1 - M.pairCoalProb) * locusIbd l g :=
  focal_locus_ibd_recursion M hN r l g

/-- Source: durrett2008, sec. 1.2, proof of Thm. 1.3, p. 7; sec. 5.2, pp. 165–166. -/
theorem multilocus_marker_ibd_recursion {N K : ℕ} {Ω A : Type*} [Fintype Ω] [DecidableEq A]
    (M : CanningsModel N Ω) (hN : 2 ≤ N) (r : Fin (K + 2) → unitInterval)
    (l : Fin (K + 3)) (g : MultilocusRoster N (K + 2) A) :
    nextExpect M r (locusIbd l) g =
      M.pairCoalProb + (1 - M.pairCoalProb) * locusIbd l g :=
  focal_locus_ibd_recursion M hN r l g

def chain {N K : ℕ} {Ω A : Type*} [Fintype Ω] [Fintype A]
    (M : CanningsModel N Ω) (r : Fin K → unitInterval) :
    FinChain (MultilocusRoster N K A) :=
  FinChain.ofWeightedUpdate (recWeight M r) (recWeight_nonneg M r) (sum_recWeight M r)
    (fun g e => offspringRoster M g e)

theorem chain_expect {N K : ℕ} {Ω A : Type*} [Fintype Ω] [Fintype A]
    (M : CanningsModel N Ω) (r : Fin K → unitInterval)
    (f : MultilocusRoster N K A → ℝ) (g : MultilocusRoster N K A) :
    (chain M r).expect f g = nextExpect M r f g :=
  FinChain.expect_ofWeightedUpdate _ _ _ _ f g

theorem chain_expectN_focal_ibd {N K : ℕ} {Ω A : Type*} [Fintype Ω] [Fintype A]
    [DecidableEq A] (M : CanningsModel N Ω) (hN : 2 ≤ N) (r : Fin K → unitInterval)
    (l : Fin (K + 1)) (t : ℕ) (g : MultilocusRoster N K A) :
    (chain M r).expectN t (locusIbd l) g =
      1 - (1 - M.pairCoalProb) ^ t * (1 - locusIbd l g) := by
  let C := chain (A := A) M r
  let f : MultilocusRoster N K A → ℝ := fun h => 1 - locusIbd l h
  have he : C.expect f = (1 - M.pairCoalProb) • f := by
    funext h
    change C.expect ((fun _ => 1) - locusIbd l) h = (1 - M.pairCoalProb) * f h
    rw [FinChain.expect_sub_fun, Pi.sub_apply, FinChain.expect_const, chain_expect,
      focal_locus_ibd_recursion M hN r l h]
    dsimp only [f]
    ring
  have hnon : C.expectN t f g = (1 - M.pairCoalProb) ^ t * f g := by
    induction t with
    | zero => simp [f]
    | succ t ih =>
      rw [FinChain.expectN_succ', he, FinChain.expectN_smul, Pi.smul_apply, smul_eq_mul,
        ih, pow_succ']
      ring
  change C.expectN t ((fun _ => 1) - locusIbd l) g = _ at hnon
  rw [FinChain.expectN_sub_fun, Pi.sub_apply, FinChain.expectN_const] at hnon
  dsimp only [f] at hnon
  linarith

theorem chain_integral_focal_ibd {N K : ℕ} {Ω A : Type*} [Fintype Ω] [Fintype A]
    [DecidableEq A] [MeasurableSpace (MultilocusRoster N K A)]
    [DiscreteMeasurableSpace (MultilocusRoster N K A)]
    (M : CanningsModel N Ω) (hN : 2 ≤ N) (r : Fin K → unitInterval)
    (l : Fin (K + 1)) (t : ℕ) (g : MultilocusRoster N K A) :
    ∫ ω, locusIbd l (ω t) ∂(chain M r).pathLaw g =
      1 - (1 - M.pairCoalProb) ^ t * (1 - locusIbd l g) := by
  rw [FinChain.integral_eval, chain_expectN_focal_ibd M hN r l t g]

theorem single_arr_pair_expect {N : ℕ} {Ω A : Type*} [Fintype Ω] [DecidableEq A]
    (M : CanningsModel N Ω) (hN : 2 ≤ N) (g : Fin N → A) {x y : Fin N} (hxy : x ≠ y) :
    (∑ e : Arrangement N Ω, arrWeight M e *
        (if g (childParent M e x) = g (childParent M e y) then (1 : ℝ) else 0)) =
      M.pairCoalProb + (1 - M.pairCoalProb) * distinctCopyIbd N g := by
  rw [Fintype.sum_prod_type]
  have hinner (ω : Ω) :
      (∑ σ : Equiv.Perm (Fin N), arrWeight M (ω, σ) *
          (if g (childParent M (ω, σ) x) = g (childParent M (ω, σ) y) then (1 : ℝ) else 0)) =
        M.w ω * distinctCopyIbd N (M.offspringLabel g ω) := by
    have hpt (σ : Equiv.Perm (Fin N)) :
        arrWeight M (ω, σ) *
            (if g (childParent M (ω, σ) x) = g (childParent M (ω, σ) y) then (1 : ℝ) else 0) =
          M.w ω * ((if M.offspringLabel g ω (σ x) = M.offspringLabel g ω (σ y)
            then (1 : ℝ) else 0) / (Fintype.card (Equiv.Perm (Fin N)) : ℝ)) := by
      unfold arrWeight childParent CanningsModel.offspringLabel
      ring
    simp_rw [hpt, ← mul_sum, ← sum_div]
    rw [perm_pair_average hN hxy
      (fun a b => if M.offspringLabel g ω a = M.offspringLabel g ω b then (1 : ℝ) else 0)]
    congr 1
    rw [distinct_copy_ibd_pushforward]
    apply sum_congr rfl
    intro ab _
    by_cases h : M.offspringLabel g ω ab.1 = M.offspringLabel g ω ab.2 <;> simp [h]
  simp_rw [hinner]
  exact M.offspringDistinctIbd_eq_pairCoalProb hN g

private theorem sum_fin1_bool (f : (Fin 1 → Bool) → ℝ) :
    (∑ sw : Fin 1 → Bool, f sw) = f (fun _ => false) + f (fun _ => true) := by
  let he : (Fin 1 → Bool) ≃ Bool :=
    { toFun := fun sw => sw 0
      invFun := fun b _ => b
      left_inv := fun sw => by funext i; fin_cases i; rfl
      right_inv := fun _ => rfl }
  rw [← Fintype.sum_equiv he.symm (fun b => f (fun _ => b)) f (fun _ => rfl),
    Fintype.sum_bool, add_comm]

private theorem switchWeight_fin1_false (r : Fin 1 → unitInterval) :
    switchWeight r (fun _ => false) = 1 - (r 0 : ℝ) := by
  rw [switchWeight, Fin.prod_univ_one]
  simp

private theorem switchWeight_fin1_true (r : Fin 1 → unitInterval) :
    switchWeight r (fun _ => true) = (r 0 : ℝ) := by
  rw [switchWeight, Fin.prod_univ_one]
  simp

private theorem sourceSlot_false_zero : sourceSlot (fun _ : Fin 1 => false) 0 = 0 := by decide
private theorem sourceSlot_false_one : sourceSlot (fun _ : Fin 1 => false) 1 = 0 := by decide
private theorem sourceSlot_true_zero : sourceSlot (fun _ : Fin 1 => true) 0 = 0 := by decide
private theorem sourceSlot_true_one : sourceSlot (fun _ : Fin 1 => true) 1 = 1 := by decide

private theorem sum_draws_fin2 {N : ℕ} {Ω : Type*} [Fintype Ω] (M : CanningsModel N Ω)
    (φ : Arrangement N Ω → Arrangement N Ω → ℝ) :
    (∑ draws : Fin 2 → Arrangement N Ω,
        (∏ s : Fin 2, arrWeight M (draws s)) * φ (draws 0) (draws 1)) =
      ∑ e₀ : Arrangement N Ω, ∑ e₁ : Arrangement N Ω,
        arrWeight M e₀ * arrWeight M e₁ * φ e₀ e₁ := by
  let he : (Fin 2 → Arrangement N Ω) ≃ Arrangement N Ω × Arrangement N Ω :=
    { toFun := fun f => (f 0, f 1)
      invFun := fun p i => if i = 0 then p.1 else p.2
      left_inv := fun f => by funext i; fin_cases i <;> rfl
      right_inv := fun p => by simp }
  rw [← Fintype.sum_equiv he.symm
    (fun p : Arrangement N Ω × Arrangement N Ω => arrWeight M p.1 * arrWeight M p.2 * φ p.1 p.2)
    _ (fun p => by simp [he, Fin.prod_univ_two]), Fintype.sum_prod_type]

theorem two_locus_joint_ibd_step {N : ℕ} {Ω A : Type*} [Fintype Ω] [DecidableEq A]
    (M : CanningsModel N Ω) (hN : 2 ≤ N) (r : Fin 1 → unitInterval)
    (g : MultilocusRoster N 1 A) :
    nextExpect M r jointTwoLocusIbd g =
      (1 - (r 0 : ℝ)) * (M.pairCoalProb + (1 - M.pairCoalProb) * jointTwoLocusIbd g) +
        (r 0 : ℝ) * (M.pairCoalProb + (1 - M.pairCoalProb) * locusIbd 0 g) *
          (M.pairCoalProb + (1 - M.pairCoalProb) * locusIbd 1 g) := by
  unfold nextExpect jointTwoLocusIbd
  rw [Fintype.sum_prod_type, sum_comm, sum_fin1_bool]
  have hfalse :
      (∑ draws : Fin 2 → Arrangement N Ω,
          recWeight M r (draws, fun _ => false) *
            distinctCopyIbd N (fun j =>
              (offspringRoster M g (draws, fun _ => false) j 0,
               offspringRoster M g (draws, fun _ => false) j 1))) =
        (1 - (r 0 : ℝ)) * (M.pairCoalProb + (1 - M.pairCoalProb) *
          distinctCopyIbd N (fun j => (g j 0, g j 1))) := by
    have ht (draws : Fin 2 → Arrangement N Ω) :
        recWeight M r (draws, fun _ => false) *
            distinctCopyIbd N (fun j =>
              (offspringRoster M g (draws, fun _ => false) j 0,
               offspringRoster M g (draws, fun _ => false) j 1)) =
          (1 - (r 0 : ℝ)) * ((∏ s : Fin 2, arrWeight M (draws s)) *
            distinctCopyIbd N (fun j =>
              (g (childParent M (draws 0) j) 0, g (childParent M (draws 0) j) 1))) := by
      simp only [recWeight, switchWeight_fin1_false, offspringRoster,
        sourceSlot_false_zero, sourceSlot_false_one]
      ring
    simp_rw [ht, ← mul_sum]
    rw [sum_prod_arrWeight M (0 : Fin 2)
      (fun e => distinctCopyIbd N (fun j => (g (childParent M e j) 0, g (childParent M e j) 1))),
      single_arr_expect_ibd M hN (fun j => (g j 0, g j 1))]
  have htrue :
      (∑ draws : Fin 2 → Arrangement N Ω,
          recWeight M r (draws, fun _ => true) *
            distinctCopyIbd N (fun j =>
              (offspringRoster M g (draws, fun _ => true) j 0,
               offspringRoster M g (draws, fun _ => true) j 1))) =
        (r 0 : ℝ) * (M.pairCoalProb + (1 - M.pairCoalProb) * locusIbd 0 g) *
          (M.pairCoalProb + (1 - M.pairCoalProb) * locusIbd 1 g) := by
    have ht (draws : Fin 2 → Arrangement N Ω) :
        recWeight M r (draws, fun _ => true) *
            distinctCopyIbd N (fun j =>
              (offspringRoster M g (draws, fun _ => true) j 0,
               offspringRoster M g (draws, fun _ => true) j 1)) =
          (r 0 : ℝ) * ((∏ s : Fin 2, arrWeight M (draws s)) *
            distinctCopyIbd N (fun j =>
              (g (childParent M (draws 0) j) 0, g (childParent M (draws 1) j) 1))) := by
      simp only [recWeight, switchWeight_fin1_true, offspringRoster,
        sourceSlot_true_zero, sourceSlot_true_one]
      ring
    simp_rw [ht, ← mul_sum]
    rw [sum_draws_fin2 M
      (fun e₀ e₁ => distinctCopyIbd N (fun j =>
        (g (childParent M e₀ j) 0, g (childParent M e₁ j) 1)))]
    have hsplit (e₀ e₁ : Arrangement N Ω) :
        distinctCopyIbd N (fun j =>
            (g (childParent M e₀ j) 0, g (childParent M e₁ j) 1)) =
          ∑ ab : Fin N × Fin N, distinctCopyPairMass N ab *
            ((if g (childParent M e₀ ab.1) 0 = g (childParent M e₀ ab.2) 0 then (1 : ℝ) else 0) *
             (if g (childParent M e₁ ab.1) 1 = g (childParent M e₁ ab.2) 1
               then (1 : ℝ) else 0)) := by
      rw [distinct_copy_ibd_pushforward]
      apply sum_congr rfl
      intro ab _
      by_cases h0 : g (childParent M e₀ ab.1) 0 = g (childParent M e₀ ab.2) 0 <;>
        by_cases h1 : g (childParent M e₁ ab.1) 1 = g (childParent M e₁ ab.2) 1 <;>
        simp [h0, h1]
    have hdist (e₀ e₁ : Arrangement N Ω) :
        arrWeight M e₀ * arrWeight M e₁ *
            distinctCopyIbd N (fun j =>
              (g (childParent M e₀ j) 0, g (childParent M e₁ j) 1)) =
          ∑ ab : Fin N × Fin N, arrWeight M e₀ * arrWeight M e₁ * (distinctCopyPairMass N ab *
            ((if g (childParent M e₀ ab.1) 0 = g (childParent M e₀ ab.2) 0 then (1 : ℝ) else 0) *
             (if g (childParent M e₁ ab.1) 1 = g (childParent M e₁ ab.2) 1
               then (1 : ℝ) else 0))) := by
      rw [hsplit, mul_sum]
    simp_rw [hdist]
    have hswap :
        (∑ e₀ : Arrangement N Ω, ∑ e₁ : Arrangement N Ω, ∑ ab : Fin N × Fin N,
            arrWeight M e₀ * arrWeight M e₁ * (distinctCopyPairMass N ab *
              ((if g (childParent M e₀ ab.1) 0 = g (childParent M e₀ ab.2) 0
                then (1 : ℝ) else 0) *
               (if g (childParent M e₁ ab.1) 1 = g (childParent M e₁ ab.2) 1
                then (1 : ℝ) else 0)))) =
          ∑ ab : Fin N × Fin N, distinctCopyPairMass N ab *
            ((∑ e₀ : Arrangement N Ω, arrWeight M e₀ *
                (if g (childParent M e₀ ab.1) 0 = g (childParent M e₀ ab.2) 0
                  then (1 : ℝ) else 0)) *
             (∑ e₁ : Arrangement N Ω, arrWeight M e₁ *
                (if g (childParent M e₁ ab.1) 1 = g (childParent M e₁ ab.2) 1
                  then (1 : ℝ) else 0))) := by
      calc
        _ = ∑ e₀ : Arrangement N Ω, ∑ ab : Fin N × Fin N, ∑ e₁ : Arrangement N Ω,
              arrWeight M e₀ * arrWeight M e₁ * (distinctCopyPairMass N ab *
                ((if g (childParent M e₀ ab.1) 0 = g (childParent M e₀ ab.2) 0
                  then (1 : ℝ) else 0) *
                 (if g (childParent M e₁ ab.1) 1 = g (childParent M e₁ ab.2) 1
                  then (1 : ℝ) else 0))) := by
          apply sum_congr rfl
          intro e₀ _
          exact sum_comm
        _ = ∑ ab : Fin N × Fin N, ∑ e₀ : Arrangement N Ω, ∑ e₁ : Arrangement N Ω,
              arrWeight M e₀ * arrWeight M e₁ * (distinctCopyPairMass N ab *
                ((if g (childParent M e₀ ab.1) 0 = g (childParent M e₀ ab.2) 0
                  then (1 : ℝ) else 0) *
                 (if g (childParent M e₁ ab.1) 1 = g (childParent M e₁ ab.2) 1
                  then (1 : ℝ) else 0))) := sum_comm
        _ = _ := by
          apply sum_congr rfl
          intro ab _
          rw [sum_mul, mul_sum]
          apply sum_congr rfl
          intro e₀ _
          rw [mul_sum, mul_sum]
          apply sum_congr rfl
          intro e₁ _
          ring
    rw [hswap]
    have hpair (ab : Fin N × Fin N) :
        distinctCopyPairMass N ab *
            ((∑ e₀ : Arrangement N Ω, arrWeight M e₀ *
                (if g (childParent M e₀ ab.1) 0 = g (childParent M e₀ ab.2) 0
                  then (1 : ℝ) else 0)) *
             (∑ e₁ : Arrangement N Ω, arrWeight M e₁ *
                (if g (childParent M e₁ ab.1) 1 = g (childParent M e₁ ab.2) 1
                  then (1 : ℝ) else 0))) =
          distinctCopyPairMass N ab *
            ((M.pairCoalProb + (1 - M.pairCoalProb) * locusIbd 0 g) *
             (M.pairCoalProb + (1 - M.pairCoalProb) * locusIbd 1 g)) := by
      by_cases hab : ab.1 = ab.2
      · simp [distinctCopyPairMass, hab]
      · rw [single_arr_pair_expect M hN (fun j => g j 0) hab,
          single_arr_pair_expect M hN (fun j => g j 1) hab]
        rfl
    simp_rw [hpair, ← sum_mul, distinct_copy_pair_mass_sum N hN, one_mul]
    ring
  rw [hfalse, htrue]

theorem two_locus_joint_ibd_zero_recomb {N : ℕ} {Ω A : Type*} [Fintype Ω] [DecidableEq A]
    (M : CanningsModel N Ω) (hN : 2 ≤ N) (r : Fin 1 → unitInterval) (hr : (r 0 : ℝ) = 0)
    (g : MultilocusRoster N 1 A) :
    nextExpect M r jointTwoLocusIbd g =
      M.pairCoalProb + (1 - M.pairCoalProb) * jointTwoLocusIbd g := by
  rw [two_locus_joint_ibd_step M hN r g, hr]
  ring

theorem two_locus_joint_ibd_free_recomb {N : ℕ} {Ω A : Type*} [Fintype Ω] [DecidableEq A]
    (M : CanningsModel N Ω) (hN : 2 ≤ N) (r : Fin 1 → unitInterval) (hr : (r 0 : ℝ) = 1)
    (g : MultilocusRoster N 1 A) :
    nextExpect M r jointTwoLocusIbd g =
      (M.pairCoalProb + (1 - M.pairCoalProb) * locusIbd 0 g) *
        (M.pairCoalProb + (1 - M.pairCoalProb) * locusIbd 1 g) := by
  rw [two_locus_joint_ibd_step M hN r g, hr]
  ring

def singleChain {N : ℕ} {Ω A : Type*} [Fintype Ω] [Fintype A]
    (M : CanningsModel N Ω) : FinChain (Fin N → A) :=
  FinChain.ofWeightedUpdate (arrWeight M) (arrWeight_nonneg M) (sum_arrWeight M)
    (fun g e j => g (childParent M e j))

def freeRecomb : Fin 1 → unitInterval := fun _ => ⟨1, by constructor <;> norm_num⟩

theorem free_recomb_expect_prod {N : ℕ} {Ω A : Type*} [Fintype Ω] [Fintype A]
    (M : CanningsModel N Ω) (f₀ f₁ : (Fin N → A) → ℝ) (g : MultilocusRoster N 1 A) :
    (chain M freeRecomb).expect (fun s => f₀ (fun j => s j 0) * f₁ (fun j => s j 1)) g =
      (singleChain M).expect f₀ (fun j => g j 0) *
        (singleChain M).expect f₁ (fun j => g j 1) := by
  rw [chain_expect, singleChain, FinChain.expect_ofWeightedUpdate,
    FinChain.expect_ofWeightedUpdate]
  unfold nextExpect
  rw [Fintype.sum_prod_type, sum_comm, sum_fin1_bool]
  have hfree : (freeRecomb 0 : ℝ) = 1 := rfl
  have hfalse : (∑ draws : Fin 2 → Arrangement N Ω,
      recWeight M freeRecomb (draws, fun _ => false) *
        (f₀ (fun j => offspringRoster M g (draws, fun _ => false) j 0) *
         f₁ (fun j => offspringRoster M g (draws, fun _ => false) j 1))) = 0 := by
    apply sum_eq_zero
    intro draws _
    simp [recWeight, switchWeight_fin1_false, hfree]
  rw [hfalse, zero_add]
  have htrue (draws : Fin 2 → Arrangement N Ω) :
      recWeight M freeRecomb (draws, fun _ => true) *
          (f₀ (fun j => offspringRoster M g (draws, fun _ => true) j 0) *
           f₁ (fun j => offspringRoster M g (draws, fun _ => true) j 1)) =
        (∏ s : Fin 2, arrWeight M (draws s)) *
          (f₀ (fun j => g (childParent M (draws 0) j) 0) *
           f₁ (fun j => g (childParent M (draws 1) j) 1)) := by
    simp only [recWeight, switchWeight_fin1_true, hfree, offspringRoster,
      sourceSlot_true_zero, sourceSlot_true_one, mul_one]
  simp_rw [htrue]
  rw [sum_draws_fin2 M (fun e₀ e₁ =>
    f₀ (fun j => g (childParent M e₀ j) 0) * f₁ (fun j => g (childParent M e₁ j) 1))]
  rw [sum_mul]
  apply sum_congr rfl
  intro e₀ _
  rw [mul_sum]
  apply sum_congr rfl
  intro e₁ _
  ring

theorem free_recomb_expectN_prod {N : ℕ} {Ω A : Type*} [Fintype Ω] [Fintype A]
    [DecidableEq A] (M : CanningsModel N Ω) (t : ℕ) (f₀ f₁ : (Fin N → A) → ℝ)
    (g : MultilocusRoster N 1 A) :
    (chain M freeRecomb).expectN t (fun s => f₀ (fun j => s j 0) * f₁ (fun j => s j 1)) g =
      (singleChain M).expectN t f₀ (fun j => g j 0) *
        (singleChain M).expectN t f₁ (fun j => g j 1) := by
  induction t generalizing f₀ f₁ with
  | zero => simp
  | succ t ih =>
    rw [FinChain.expectN_succ', FinChain.expectN_succ', FinChain.expectN_succ']
    have hstep :
        (chain M freeRecomb).expect (fun s => f₀ (fun j => s j 0) * f₁ (fun j => s j 1)) =
          fun s => (singleChain M).expect f₀ (fun j => s j 0) *
            (singleChain M).expect f₁ (fun j => s j 1) :=
      funext (free_recomb_expect_prod M f₀ f₁)
    rw [hstep]
    exact ih ((singleChain M).expect f₀) ((singleChain M).expect f₁)

private theorem singleChain_expectN_ibd {N : ℕ} {Ω A : Type*} [Fintype Ω] [Fintype A]
    [DecidableEq A] (M : CanningsModel N Ω) (hN : 2 ≤ N) (t : ℕ) (g : Fin N → A) :
    (singleChain M).expectN t (distinctCopyIbd N) g =
      1 - (1 - M.pairCoalProb) ^ t * (1 - distinctCopyIbd N g) := by
  let C := singleChain (A := A) M
  let f : (Fin N → A) → ℝ := fun h => 1 - distinctCopyIbd N h
  have he : C.expect f = (1 - M.pairCoalProb) • f := by
    funext h
    change C.expect ((fun _ => 1) - distinctCopyIbd N) h = (1 - M.pairCoalProb) * f h
    rw [FinChain.expect_sub_fun, Pi.sub_apply, FinChain.expect_const]
    dsimp only [C]
    rw [singleChain, FinChain.expect_ofWeightedUpdate, single_arr_expect_ibd M hN h]
    dsimp only [f]
    ring
  have hnon : C.expectN t f g = (1 - M.pairCoalProb) ^ t * f g := by
    induction t with
    | zero => simp [f]
    | succ t ih =>
      rw [FinChain.expectN_succ', he, FinChain.expectN_smul, Pi.smul_apply, smul_eq_mul,
        ih, pow_succ']
      ring
  change C.expectN t ((fun _ => 1) - distinctCopyIbd N) g = _ at hnon
  rw [FinChain.expectN_sub_fun, Pi.sub_apply, FinChain.expectN_const] at hnon
  dsimp only [f] at hnon
  linarith

theorem free_recomb_expectN_joint_ibd {N : ℕ} {Ω A : Type*} [Fintype Ω] [Fintype A]
    [DecidableEq A] (M : CanningsModel N Ω) (hN : 2 ≤ N) (t : ℕ)
    (g : MultilocusRoster N 1 A) :
    (chain M freeRecomb).expectN (t + 1) jointTwoLocusIbd g =
      (1 - (1 - M.pairCoalProb) ^ (t + 1) * (1 - locusIbd 0 g)) *
        (1 - (1 - M.pairCoalProb) ^ (t + 1) * (1 - locusIbd 1 g)) := by
  have hfn : jointTwoLocusIbd (N := N) (A := A) = fun s =>
      ∑ ab : Fin N × Fin N, distinctCopyPairMass N ab *
        ((if s ab.1 0 = s ab.2 0 then (1 : ℝ) else 0) *
         (if s ab.1 1 = s ab.2 1 then (1 : ℝ) else 0)) := by
    funext s
    unfold jointTwoLocusIbd
    rw [distinct_copy_ibd_pushforward]
    apply sum_congr rfl
    intro ab _
    by_cases h0 : s ab.1 0 = s ab.2 0 <;> by_cases h1 : s ab.1 1 = s ab.2 1 <;> simp [h0, h1]
  rw [hfn, FinChain.expectN_sum_mul]
  have hpair (ab : Fin N × Fin N) :
      distinctCopyPairMass N ab *
          (chain M freeRecomb).expectN (t + 1)
            (fun s => (if s ab.1 0 = s ab.2 0 then (1 : ℝ) else 0) *
              (if s ab.1 1 = s ab.2 1 then (1 : ℝ) else 0)) g =
        distinctCopyPairMass N ab *
          ((1 - (1 - M.pairCoalProb) ^ (t + 1) * (1 - locusIbd 0 g)) *
           (1 - (1 - M.pairCoalProb) ^ (t + 1) * (1 - locusIbd 1 g))) := by
    by_cases hab : ab.1 = ab.2
    · simp [distinctCopyPairMass, hab]
    · rw [free_recomb_expectN_prod M (t + 1)
        (fun h => if h ab.1 = h ab.2 then (1 : ℝ) else 0)
        (fun h => if h ab.1 = h ab.2 then (1 : ℝ) else 0) g]
      have hsame (h₀ : Fin N → A) :
          (singleChain M).expectN (t + 1) (fun h => if h ab.1 = h ab.2 then (1 : ℝ) else 0) h₀ =
            1 - (1 - M.pairCoalProb) ^ (t + 1) * (1 - distinctCopyIbd N h₀) := by
        rw [FinChain.expectN_succ', show
            (singleChain M).expect (fun h => if h ab.1 = h ab.2 then (1 : ℝ) else 0) =
              (singleChain M).expect (distinctCopyIbd N) from by
            funext h
            rw [singleChain, FinChain.expect_ofWeightedUpdate, FinChain.expect_ofWeightedUpdate,
              single_arr_pair_expect M hN h hab, single_arr_expect_ibd M hN h],
          ← FinChain.expectN_succ', singleChain_expectN_ibd M hN (t + 1) h₀]
      rw [hsame (fun j => g j 0), hsame (fun j => g j 1)]
      rfl
  simp_rw [hpair, ← sum_mul, distinct_copy_pair_mass_sum N hN, one_mul]

def distinctFounders (N : ℕ) : MultilocusRoster N 1 (Fin N) := fun i _ => i

theorem two_locus_joint_scalar_fails {N : ℕ} {Ω : Type*} [Fintype Ω]
    (M : CanningsModel N Ω) (hN : 2 ≤ N)
    (hc0 : 0 < M.pairCoalProb) (hc1 : M.pairCoalProb < 1) :
    let F₁ := (chain M freeRecomb).expectN 1 jointTwoLocusIbd (distinctFounders N)
    (chain M freeRecomb).expectN 2 jointTwoLocusIbd (distinctFounders N) ≠
      F₁ + (1 - F₁) * F₁ := by
  dsimp only
  have hF0 : locusIbd 0 (distinctFounders N) = 0 := by
    unfold locusIbd distinctCopyIbd distinctFounders
    apply sum_eq_zero
    intro ab _
    by_cases h : ab.1 = ab.2 <;> simp [h]
  have hF1 : locusIbd 1 (distinctFounders N) = 0 := by
    unfold locusIbd distinctCopyIbd distinctFounders
    apply sum_eq_zero
    intro ab _
    by_cases h : ab.1 = ab.2 <;> simp [h]
  have h2 := free_recomb_expectN_joint_ibd M hN 1 (distinctFounders N)
  have h1 := free_recomb_expectN_joint_ibd M hN 0 (distinctFounders N)
  change (chain M freeRecomb).expectN 2 jointTwoLocusIbd (distinctFounders N) = _ at h2
  change (chain M freeRecomb).expectN 1 jointTwoLocusIbd (distinctFounders N) = _ at h1
  rw [h2, h1, hF0, hF1]
  have hpos : 0 < 2 * M.pairCoalProb ^ 2 * (1 - M.pairCoalProb) ^ 2 := by
    have h1 : 0 < 1 - M.pairCoalProb := by linarith
    positivity
  intro heq
  have hdiff :
      (1 - (1 - M.pairCoalProb) ^ (1 + 1) * (1 - 0)) *
          (1 - (1 - M.pairCoalProb) ^ (1 + 1) * (1 - 0)) -
        ((1 - (1 - M.pairCoalProb) ^ (0 + 1) * (1 - 0)) *
            (1 - (1 - M.pairCoalProb) ^ (0 + 1) * (1 - 0)) +
          (1 - (1 - (1 - M.pairCoalProb) ^ (0 + 1) * (1 - 0)) *
            (1 - (1 - M.pairCoalProb) ^ (0 + 1) * (1 - 0))) *
            ((1 - (1 - M.pairCoalProb) ^ (0 + 1) * (1 - 0)) *
              (1 - (1 - M.pairCoalProb) ^ (0 + 1) * (1 - 0)))) =
        2 * M.pairCoalProb ^ 2 * (1 - M.pairCoalProb) ^ 2 := by ring
  linarith

end Rhone.Coalescent.CanningsRecombinationIbd
