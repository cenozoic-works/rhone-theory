/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.WrightFisherMoran.WrightFisherCopyRecursions
public import Rhone.MarkovChain.Duality
public import Rhone.MarkovChain.HaploidRecombinationHeterozygosity
public import Rhone.MarkovChain.InbreedingEffectiveSampling

/-! # Founder IBD in haploid Wright–Fisher reproduction with parental refresh

Every newborn copy independently draws a seed vector and interval-refresh switches across
`K + 1` loci, matching `HaploidRecombination`. At any single focal locus, the
locus-marginal chain lumps onto the neutral haploid Wright–Fisher founder chain, so the
neutral recursion `1 / N + (1 - 1 / N) * F` holds unchanged for every locus and every
vector of refresh probabilities. For two loci (`K = 1`), the four-slot backward chain is
dual to the forward multi-locus founder chain, yielding exact closed forms
for `t = 1, 2` from distinct founders and a counterexample to scalar iteration.
-/

@[expose] public section
noncomputable section

namespace Rhone.MarkovChain.HaploidRecombinationIbd

open Finset Matrix
open Rhone.MarkovChain.EffectiveSize
open Rhone.MarkovChain.HaploidRecombination (Draw sourceSlot drawWeight)
open Rhone.MarkovChain.DiploidRecombination (switchWeight)
open Rhone.MarkovChain.WrightFisherCopyRecursions

abbrev LabelHaplotype (A : Type*) (K : ℕ) := Fin (K + 1) → A
abbrev LabelRoster (N : ℕ) (A : Type*) (K : ℕ) := Fin N → LabelHaplotype A K

/-- Parent copy inherited at `locus` under one haploid parental-refresh draw. -/
def recombParent {N K : ℕ} (d : Draw N K) (locus : Fin (K + 1)) : Fin N :=
  d.1 (sourceSlot d.2 locus)

/-- Project a multi-locus founder roster onto one focal locus. -/
def locusRoster {N K : ℕ} {A : Type*} (locus : Fin (K + 1))
    (g : LabelRoster N A K) : Fin N → A :=
  fun i => g i locus

/-- Apply a full generation of independent per-child refresh draws to a roster. -/
def inheritRoster {N K : ℕ} {A : Type*} (ω : Fin N → Draw N K)
    (g : LabelRoster N A K) : LabelRoster N A K :=
  fun i locus => g (recombParent (ω i) locus) locus

/-- Independent product probability of a full generation of refresh draws. -/
def genWeight {N K : ℕ} (r : Fin K → unitInterval) (ω : Fin N → Draw N K) : ℝ :=
  ∏ i, drawWeight r (ω i)

private theorem switchWeight_nonneg' {K : ℕ} (r : Fin K → unitInterval)
    (d : Fin K → Bool) : 0 ≤ switchWeight r d := by
  apply prod_nonneg
  intro j _
  split <;> linarith [(r j).property.1, (r j).property.2]

private theorem sum_switchWeight' {K : ℕ} (r : Fin K → unitInterval) :
    ∑ d : Fin K → Bool, switchWeight r d = 1 := by
  unfold switchWeight
  rw [← Fintype.prod_sum (κ := fun _ : Fin K => Bool)
    (fun j b => if b = true then (r j : ℝ) else 1 - (r j : ℝ))]
  simp

private theorem drawWeight_nonneg' {N K : ℕ} (r : Fin K → unitInterval) (d : Draw N K) :
    0 ≤ drawWeight r d :=
  div_nonneg (switchWeight_nonneg' r d.2) (pow_nonneg (Nat.cast_nonneg _) _)

private theorem sum_drawWeight' {N K : ℕ} (hN : 0 < N) (r : Fin K → unitInterval) :
    ∑ d : Draw N K, drawWeight r d = 1 := by
  have hn : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  simp only [Fintype.sum_prod_type, drawWeight, ← sum_div, sum_switchWeight']
  simp [nsmul_eq_mul, Nat.cast_pow, hn]

theorem genWeight_nonneg {N K : ℕ} (r : Fin K → unitInterval) (ω : Fin N → Draw N K) :
    0 ≤ genWeight r ω :=
  prod_nonneg fun i _ => drawWeight_nonneg' r (ω i)

theorem sum_genWeight {N K : ℕ} (hN : 0 < N) (r : Fin K → unitInterval) :
    ∑ ω : Fin N → Draw N K, genWeight r ω = 1 := by
  unfold genWeight
  rw [← Fintype.prod_sum (fun (_ : Fin N) (d : Draw N K) => drawWeight r d)]
  simp [sum_drawWeight' hN r]

private theorem sum_seed_eq {N K : ℕ} (hN : 0 < N) (slot : Fin (K + 1)) (p : Fin N) :
    (∑ seeds : Fin (K + 1) → Fin N,
      if seeds slot = p then (1 : ℝ) / (N : ℝ) ^ (K + 1) else 0) = 1 / (N : ℝ) := by
  classical
  have hn : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hcount :
      (∑ seeds : Fin (K + 1) → Fin N, if seeds slot = p then (1 : ℝ) else 0) =
        (N : ℝ) ^ K := by
    calc
      _ = ∑ seeds : Fin (K + 1) → Fin N,
          ∏ j : Fin (K + 1), if j = slot then (if seeds j = p then (1 : ℝ) else 0) else 1 := by
        refine sum_congr rfl fun seeds _ => ?_
        rw [Finset.prod_eq_single slot]
        · simp
        · intro j _ hj; simp [hj]
        · simp
      _ = ∏ j : Fin (K + 1),
          ∑ u : Fin N, if j = slot then (if u = p then (1 : ℝ) else 0) else 1 :=
        (Fintype.prod_sum (κ := fun _ : Fin (K + 1) => Fin N)
          (fun j u => if j = slot then (if u = p then (1 : ℝ) else 0) else 1)).symm
      _ = _ := by
        rw [← Finset.mul_prod_erase _ _ (mem_univ slot)]
        have hconst (j : Fin (K + 1)) (hj : j ∈ univ.erase slot) :
            (∑ u : Fin N, if j = slot then (if u = p then (1 : ℝ) else 0) else 1) = (N : ℝ) := by
          simp [(mem_erase.mp hj).1, nsmul_eq_mul]
        rw [Finset.prod_congr rfl hconst]
        simp [Finset.card_erase_of_mem (mem_univ slot)]
  have hrew : (∑ seeds : Fin (K + 1) → Fin N,
      if seeds slot = p then (1 : ℝ) / (N : ℝ) ^ (K + 1) else 0) =
      (∑ seeds : Fin (K + 1) → Fin N, if seeds slot = p then (1 : ℝ) else 0) /
        (N : ℝ) ^ (K + 1) := by
    rw [sum_div]
    exact sum_congr rfl fun seeds _ => by split_ifs <;> simp
  rw [hrew, hcount, pow_succ]
  field_simp [hn]

/-- At every focal locus, a recombinant child chooses each parent copy with mass `1 / N`. -/
theorem recombParent_marginal {N K : ℕ} (hN : 0 < N) (r : Fin K → unitInterval)
    (locus : Fin (K + 1)) (p : Fin N) :
    (∑ d : Draw N K, if recombParent d locus = p then drawWeight r d else 0) = 1 / (N : ℝ) := by
  rw [Fintype.sum_prod_type, sum_comm]
  calc
    _ = ∑ sw : Fin K → Bool, switchWeight r sw *
        (∑ seeds : Fin (K + 1) → Fin N,
          if seeds (sourceSlot sw locus) = p then (1 : ℝ) / (N : ℝ) ^ (K + 1) else 0) := by
      refine sum_congr rfl fun sw _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun seeds _ => ?_
      by_cases h : seeds (sourceSlot sw locus) = p <;>
        simp [recombParent, drawWeight, h, div_eq_mul_inv]
    _ = 1 / (N : ℝ) := by
      simp_rw [sum_seed_eq hN, ← sum_mul, sum_switchWeight', one_mul]

/-- The multi-locus haploid founder-label chain under parental refresh. -/
def recombChain {N K : ℕ} {A : Type*} [Fintype A] [DecidableEq A]
    (hN : 0 < N) (r : Fin K → unitInterval) : FinChain (LabelRoster N A K) where
  P g h := ∑ ω : Fin N → Draw N K, if inheritRoster ω g = h then genWeight r ω else 0
  nonneg _ _ := sum_nonneg fun ω _ => by
    split_ifs
    · exact genWeight_nonneg r ω
    · exact le_rfl
  row_sum g := by
    rw [sum_comm]
    simpa using sum_genWeight hN r

/-- The neutral one-locus haploid founder-label chain with iid uniform parents. -/
def neutralChain {N : ℕ} {A : Type*} [Fintype A] [DecidableEq A]
    (hN : 0 < N) : FinChain (Fin N → A) where
  P g h := ∑ e : Fin N → Fin N,
    if g ∘ e = h then assignmentWeight (uniformParentWeights N) e else 0
  nonneg _ _ := sum_nonneg fun e _ => by
    split_ifs
    · exact prod_nonneg fun _ _ => div_nonneg zero_le_one (Nat.cast_nonneg _)
    · exact le_rfl
  row_sum g := by
    rw [sum_comm]
    simpa using assignmentWeight_sum (C := N) (uniformParentWeights N)
      (uniformParentWeights_sum N hN)

theorem neutralChain_expect {N : ℕ} {A : Type*} [Fintype A] [DecidableEq A]
    (hN : 0 < N) (f : (Fin N → A) → ℝ) (g : Fin N → A) :
    (neutralChain hN).expect f g =
      ∑ e : Fin N → Fin N, assignmentWeight (uniformParentWeights N) e * f (g ∘ e) := by
  rw [FinChain.expect_apply]
  simp only [neutralChain, sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  simp

theorem neutralChain_expect_ibd {N : ℕ} {A : Type*} [Fintype A] [DecidableEq A]
    (hN : 2 ≤ N) (g : Fin N → A) :
    (neutralChain (by omega : 0 < N)).expect (distinctCopyIbd N) g =
      1 / (N : ℝ) + (1 - 1 / (N : ℝ)) * distinctCopyIbd N g := by
  rw [neutralChain_expect]
  exact (resized_haploid_founder_ibd hN hN g).1

theorem neutralChain_expectN_ibd {N : ℕ} {A : Type*} [Fintype A] [DecidableEq A]
    (hN : 2 ≤ N) (t : ℕ) (g : Fin N → A) :
    (neutralChain (by omega : 0 < N)).expectN t (distinctCopyIbd N) g =
      1 - (1 - 1 / (N : ℝ)) ^ t * (1 - distinctCopyIbd N g) := by
  let C : FinChain (Fin N → A) := neutralChain (by omega : 0 < N)
  let f : (Fin N → A) → ℝ := fun h => 1 - distinctCopyIbd N h
  have he : C.expect f = (1 - 1 / (N : ℝ)) • f := by
    funext h
    change C.expect ((fun _ => 1) - distinctCopyIbd N) h = (1 - 1 / (N : ℝ)) * f h
    rw [FinChain.expect_sub_fun, Pi.sub_apply, FinChain.expect_const, neutralChain_expect_ibd hN]
    unfold f
    ring
  have hnon : C.expectN t f g = (1 - 1 / (N : ℝ)) ^ t * f g := by
    induction t with
    | zero => simp [f]
    | succ t ih =>
      rw [FinChain.expectN_succ', he, FinChain.expectN_smul, Pi.smul_apply, smul_eq_mul, ih,
        pow_succ']
      ring
  change C.expectN t ((fun _ => 1) - distinctCopyIbd N) g = _ at hnon
  rw [FinChain.expectN_sub_fun, Pi.sub_apply, FinChain.expectN_const] at hnon
  change C.expectN t (distinctCopyIbd N) g = _
  dsimp [f] at hnon
  linarith

/-- Projecting the recombining multi-locus chain onto any focal locus lumps onto the neutral
one-locus haploid founder chain. -/
theorem locusRoster_lumps {N K : ℕ} {A : Type*} [Fintype A] [DecidableEq A]
    (hN : 0 < N) (r : Fin K → unitInterval) (locus : Fin (K + 1)) :
    (recombChain (A := A) hN r).Lumps (locusRoster locus) (neutralChain hN) := by
  intro g h
  change (∑ g' with locusRoster locus g' = h,
    ∑ ω : Fin N → Draw N K, if inheritRoster ω g = g' then genWeight r ω else 0) =
    ∑ e : Fin N → Fin N,
      if locusRoster locus g ∘ e = h then assignmentWeight (uniformParentWeights N) e else 0
  rw [sum_comm]
  have hlhs :
      (∑ ω : Fin N → Draw N K, ∑ g' with locusRoster locus g' = h,
        if inheritRoster ω g = g' then genWeight r ω else 0) =
      ∑ ω : Fin N → Draw N K,
        if locusRoster locus g ∘ (fun i => recombParent (ω i) locus) = h
          then genWeight r ω else 0 := by
    refine sum_congr rfl fun ω _ => ?_
    have hloc : locusRoster locus (inheritRoster ω g) =
        locusRoster locus g ∘ (fun i => recombParent (ω i) locus) := rfl
    by_cases heq : locusRoster locus (inheritRoster ω g) = h
    · rw [← hloc, ite_eq_left heq, sum_eq_single (inheritRoster ω g)]
      · simp
      · intro g' _ hne; simp [Ne.symm hne]
      · intro hnot; exact absurd (mem_filter.mpr ⟨mem_univ (inheritRoster ω g), heq⟩) hnot
    · rw [← hloc, ite_eq_right heq]
      refine sum_eq_zero fun g' hg' => ?_
      have hne : inheritRoster ω g ≠ g' := fun hEq => heq (hEq ▸ (mem_filter.mp hg').2)
      simp [hne]
  rw [hlhs]
  rw [← Finset.sum_fiberwise (univ : Finset (Fin N → Draw N K))
    (fun ω i => recombParent (ω i) locus)]
  refine sum_congr rfl fun e _ => ?_
  have hfib :
      (∑ ω with (fun i => recombParent (ω i) locus) = e, genWeight r ω) =
        assignmentWeight (uniformParentWeights N) e := by
    rw [Finset.sum_filter]
    have hprod (ω : Fin N → Draw N K) :
        (if (fun i => recombParent (ω i) locus) = e then genWeight r ω else 0) =
          ∏ i : Fin N, if recombParent (ω i) locus = e i then drawWeight r (ω i) else 0 := by
      by_cases hwe : (fun i => recombParent (ω i) locus) = e
      · rw [ite_eq_left hwe, genWeight]
        refine prod_congr rfl fun i _ => ?_
        rw [ite_eq_left (congrFun hwe i)]
      · rw [ite_eq_right hwe]
        obtain ⟨i, hi⟩ : ∃ i, recombParent (ω i) locus ≠ e i := by
          by_contra hall
          push Not at hall
          exact hwe (funext hall)
        symm
        exact prod_eq_zero (mem_univ i) (ite_eq_right hi)
    simp_rw [hprod]
    rw [← Fintype.prod_sum
      (fun (i : Fin N) (d : Draw N K) =>
        if recombParent d locus = e i then drawWeight r d else 0)]
    refine prod_congr rfl fun i _ => ?_
    exact recombParent_marginal hN r locus (e i)
  by_cases hge : locusRoster locus g ∘ e = h
  · rw [ite_eq_left hge, ← hfib]
    refine sum_congr rfl fun ω hω => ?_
    rw [(mem_filter.mp hω).2, ite_eq_left hge]
  · rw [ite_eq_right hge]
    refine sum_eq_zero fun ω hω => ?_
    rw [(mem_filter.mp hω).2, ite_eq_right hge]

/-- One-step recursion at any focal locus across `K + 1` loci. -/
theorem focal_ibd_step {N K : ℕ} {A : Type*} [Fintype A] [DecidableEq A]
    (hN : 2 ≤ N) (r : Fin K → unitInterval) (locus : Fin (K + 1)) (g : LabelRoster N A K) :
    (recombChain (A := A) (by omega : 0 < N) r).expect
      (fun pop => distinctCopyIbd N (locusRoster locus pop)) g =
      1 / (N : ℝ) + (1 - 1 / (N : ℝ)) * distinctCopyIbd N (locusRoster locus g) := by
  change (recombChain (A := A) (by omega : 0 < N) r).expect
    (distinctCopyIbd N ∘ locusRoster locus) g = _
  rw [(locusRoster_lumps (A := A) (by omega : 0 < N) r locus).expect_comp,
    Function.comp_apply, neutralChain_expect_ibd hN]

/-- Multi-step recursion at any focal locus across `K + 1` loci. -/
theorem focal_ibd_iterate {N K : ℕ} {A : Type*} [Fintype A] [DecidableEq A]
    (hN : 2 ≤ N) (r : Fin K → unitInterval) (locus : Fin (K + 1))
    (t : ℕ) (g : LabelRoster N A K) :
    (recombChain (A := A) (by omega : 0 < N) r).expectN t
      (fun pop => distinctCopyIbd N (locusRoster locus pop)) g =
      1 - (1 - 1 / (N : ℝ)) ^ t * (1 - distinctCopyIbd N (locusRoster locus g)) := by
  change (recombChain (A := A) (by omega : 0 < N) r).expectN t
    (distinctCopyIbd N ∘ locusRoster locus) g = _
  rw [(locusRoster_lumps (A := A) (by omega : 0 < N) r locus).expectN_comp,
    Function.comp_apply, neutralChain_expectN_ibd hN]

/-- IBD recursion for haploid Wright–Fisher with recombination (marker identity, two loci).
Source: durrett2008, sec. 5.2, proof of Thm. 5.4, pp. 165–166; sec. 1.2, Thm. 1.3, p. 7. -/
theorem ibd_recursion_wf_haploid_recombination {N : ℕ} {A : Type*} [Fintype A] [DecidableEq A]
    (hN : 2 ≤ N) (r : unitInterval) (locus : Fin 2) (t : ℕ) (g : LabelRoster N A 1) :
    (recombChain (A := A) (by omega : 0 < N) (fun _ : Fin 1 => r)).expect
      (fun pop => distinctCopyIbd N (locusRoster locus pop)) g =
      1 / (N : ℝ) + (1 - 1 / (N : ℝ)) * distinctCopyIbd N (locusRoster locus g) ∧
    (recombChain (A := A) (by omega : 0 < N) (fun _ : Fin 1 => r)).expectN t
      (fun pop => distinctCopyIbd N (locusRoster locus pop)) g =
      1 - (1 - 1 / (N : ℝ)) ^ t * (1 - distinctCopyIbd N (locusRoster locus g)) :=
  ⟨focal_ibd_step hN (fun _ => r) locus g, focal_ibd_iterate hN (fun _ => r) locus t g⟩

/-- IBD recursion for haploid Wright–Fisher with `K + 3` loci (marker identity).
Source: durrett2008, sec. 5.2, proof of Thm. 5.4, pp. 165–166; sec. 1.2, Thm. 1.3, p. 7. -/
theorem ibd_recursion_wf_haploid_multilocus {N K : ℕ} {A : Type*} [Fintype A] [DecidableEq A]
    (hN : 2 ≤ N) (r : Fin (K + 2) → unitInterval) (locus : Fin (K + 2 + 1))
    (t : ℕ) (g : LabelRoster N A (K + 2)) :
    (recombChain (A := A) (by omega : 0 < N) r).expect
      (fun pop => distinctCopyIbd N (locusRoster locus pop)) g =
      1 / (N : ℝ) + (1 - 1 / (N : ℝ)) * distinctCopyIbd N (locusRoster locus g) ∧
    (recombChain (A := A) (by omega : 0 < N) r).expectN t
      (fun pop => distinctCopyIbd N (locusRoster locus pop)) g =
      1 - (1 - 1 / (N : ℝ)) ^ t * (1 - distinctCopyIbd N (locusRoster locus g)) :=
  ⟨focal_ibd_step hN r locus g, focal_ibd_iterate hN r locus t g⟩

section TwoLocusJointIbd

abbrev Quad (N : ℕ) := (Fin N × Fin N) × (Fin N × Fin N)

/-- Four-slot joint founder agreement at `(A_a, B_b, A_c, B_d)`. -/
def jointAgreement {N : ℕ} {A : Type*} [DecidableEq A]
    (g : LabelRoster N A 1) (z : Quad N) : ℝ :=
  if g z.1.1 0 = g z.2.1 0 ∧ g z.1.2 1 = g z.2.2 1 then 1 else 0

/-- Trace the four physical slots one generation backward under realized refresh draws. -/
def ancestralQuad {N : ℕ} (ω : Fin N → Draw N 1) (z : Quad N) : Quad N :=
  ((recombParent (ω z.1.1) 0, recombParent (ω z.1.2) 1),
   (recombParent (ω z.2.1) 0, recombParent (ω z.2.2) 1))

/-- Backward four-slot ancestral chain for two-locus haploid parental refresh. -/
def backwardQuadChain {N : ℕ} (hN : 0 < N) (r : unitInterval) : FinChain (Quad N) where
  P z w := ∑ ω : Fin N → Draw N 1,
    if ancestralQuad ω z = w then genWeight (fun _ : Fin 1 => r) ω else 0
  nonneg _ _ := sum_nonneg fun ω _ => by
    split_ifs
    · exact genWeight_nonneg _ ω
    · exact le_rfl
  row_sum z := by
    rw [sum_comm]
    simpa using sum_genWeight hN (fun _ : Fin 1 => r)

private theorem recombChain_expect {N K : ℕ} {A : Type*} [Fintype A] [DecidableEq A]
    (hN : 0 < N) (r : Fin K → unitInterval) (f : LabelRoster N A K → ℝ)
    (g : LabelRoster N A K) :
    (recombChain (A := A) hN r).expect f g =
      ∑ ω : Fin N → Draw N K, genWeight r ω * f (inheritRoster ω g) := by
  rw [FinChain.expect_apply]
  simp only [recombChain, sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  simp

private theorem backwardQuadChain_expect {N : ℕ} (hN : 0 < N) (r : unitInterval)
    (f : Quad N → ℝ) (z : Quad N) :
    (backwardQuadChain hN r).expect f z =
      ∑ ω : Fin N → Draw N 1, genWeight (fun _ : Fin 1 => r) ω * f (ancestralQuad ω z) := by
  rw [FinChain.expect_apply]
  simp only [backwardQuadChain, sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  simp

/-- Exact four-slot duality between forward two-locus founder rosters and the
backward four-slot ancestral chain. -/
theorem twoLocus_quad_duality {N : ℕ} {A : Type*} [Fintype A] [DecidableEq A]
    (hN : 0 < N) (r : unitInterval) :
    (recombChain (A := A) hN (fun _ : Fin 1 => r)).MomentDuality
      (backwardQuadChain hN r) jointAgreement := by
  apply FinChain.MomentDuality.of_step
  ext g z
  have hf := FinChain.expectN_col (recombChain (A := A) hN (fun _ : Fin 1 => r))
    jointAgreement 1 g z
  have hb := FinChain.expectN_row (backwardQuadChain hN r) jointAgreement 1 g z
  rw [FinChain.expectN_one, FinChain.stepN_one] at hf hb
  calc
    _ = (recombChain (A := A) hN (fun _ : Fin 1 => r)).expect
          (fun h => jointAgreement h z) g := hf.symm
    _ = (backwardQuadChain hN r).expect (jointAgreement g) z := by
      rw [recombChain_expect, backwardQuadChain_expect]
      rfl
    _ = _ := hb

/-- Distinct-founder initial two-locus roster where every copy carries its own index. -/
def distinctFounders (N : ℕ) : LabelRoster N (Fin N) 1 := fun i _ => i

/-- Joint probability mass of parental pair `(p, q)` at loci `(0, 1)` for one child draw. -/
def childPairMass (N : ℕ) (r : unitInterval) (p q : Fin N) : ℝ :=
  (if p = q then (1 - (r : ℝ)) / (N : ℝ) else 0) + (r : ℝ) / (N : ℝ) ^ 2

private theorem recombParent_two_zero {N : ℕ} (d : Draw N 1) : recombParent d 0 = d.1 0 := by
  simp [recombParent, sourceSlot]

private theorem recombParent_two_one {N : ℕ} (d : Draw N 1) :
    recombParent d 1 = if d.2 0 then d.1 1 else d.1 0 := by
  by_cases hb : d.2 0 = true
  · have hfilt : (univ.filter fun j : Fin 1 => j.val < (1 : Fin 2).val ∧ d.2 j = true) = {0} := by
      ext j
      fin_cases j
      simp [hb]
    rw [recombParent, sourceSlot]
    simp_rw [hfilt]
    simp [hb]
  · have hfilt : (univ.filter fun j : Fin 1 => j.val < (1 : Fin 2).val ∧ d.2 j = true) = ∅ := by
      ext j
      fin_cases j
      simp [hb]
    rw [recombParent, sourceSlot]
    simp_rw [hfilt]
    simp [hb]

theorem sum_drawWeight_pair {N : ℕ} (hN : 0 < N) (r : unitInterval) (p q : Fin N) :
    (∑ d : Draw N 1,
      if recombParent d 0 = p ∧ recombParent d 1 = q
        then drawWeight (fun _ : Fin 1 => r) d else 0) = childPairMass N r p q := by
  have hn : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [Fintype.sum_prod_type, sum_comm]
  have hsw : ∀ f : (Fin 1 → Bool) → ℝ,
      (∑ sw : Fin 1 → Bool, f sw) = f (fun _ => false) + f (fun _ => true) := by
    intro f
    let e : (Fin 1 → Bool) ≃ Bool :=
      { toFun := fun sw => sw 0
        invFun := fun b _ => b
        left_inv := fun sw => by funext j; fin_cases j; rfl
        right_inv := fun _ => rfl }
    rw [← e.symm.sum_comp, Fintype.sum_bool, add_comm]
    rfl
  rw [hsw]
  have hpair (f : Fin N → Fin N → ℝ) :
      (∑ s : Fin 2 → Fin N, f (s 0) (s 1)) = ∑ a : Fin N, ∑ b : Fin N, f a b := by
    let e : (Fin 2 → Fin N) ≃ Fin N × Fin N :=
      { toFun := fun s => (s 0, s 1)
        invFun := fun ab => ![ab.1, ab.2]
        left_inv := fun s => by funext i; fin_cases i <;> rfl
        right_inv := fun ab => by rfl }
    rw [← e.symm.sum_comp, Fintype.sum_prod_type]
    rfl
  have hfalse :
      (∑ s : Fin 2 → Fin N,
        if recombParent (s, fun _ => false) 0 = p ∧ recombParent (s, fun _ => false) 1 = q
          then drawWeight (fun _ : Fin 1 => r) (s, fun _ => false) else 0) =
        if p = q then (1 - (r : ℝ)) / (N : ℝ) else 0 := by
    simp_rw [recombParent_two_zero, recombParent_two_one]
    have hwt (s : Fin 2 → Fin N) :
        drawWeight (fun _ : Fin 1 => r) (s, fun _ => false) = (1 - (r : ℝ)) / (N : ℝ) ^ 2 := by
      simp [drawWeight, switchWeight]
    simp_rw [hwt]
    simp only [Bool.false_eq_true, ite_false]
    rw [hpair (fun a _ => if a = p ∧ a = q then (1 - (r : ℝ)) / (N : ℝ) ^ 2 else 0)]
    by_cases hpq : p = q
    · subst hpq
      simp only [and_self, ↓reduceIte, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← mul_sum, sum_ite_eq', mem_univ]
      rw [mul_div_assoc', sq, mul_div_mul_left _ _ hn]
    · rw [ite_eq_right hpq]
      refine sum_eq_zero fun a _ => sum_eq_zero fun _ _ => ?_
      have hne : ¬ (a = p ∧ a = q) := fun h => hpq (h.1.symm.trans h.2)
      simp [hne]
  have htrue :
      (∑ s : Fin 2 → Fin N,
        if recombParent (s, fun _ => true) 0 = p ∧ recombParent (s, fun _ => true) 1 = q
          then drawWeight (fun _ : Fin 1 => r) (s, fun _ => true) else 0) =
        (r : ℝ) / (N : ℝ) ^ 2 := by
    simp_rw [recombParent_two_zero, recombParent_two_one]
    have hwt (s : Fin 2 → Fin N) :
        drawWeight (fun _ : Fin 1 => r) (s, fun _ => true) = (r : ℝ) / (N : ℝ) ^ 2 := by
      simp [drawWeight, switchWeight]
    simp_rw [hwt]
    simp only [↓reduceIte]
    rw [hpair (fun a b => if a = p ∧ b = q then (r : ℝ) / (N : ℝ) ^ 2 else 0)]
    have hterm (a b : Fin N) :
        (if a = p ∧ b = q then (r : ℝ) / (N : ℝ) ^ 2 else 0) =
          if a = p then (if b = q then (r : ℝ) / (N : ℝ) ^ 2 else 0) else 0 := by
      by_cases ha : a = p <;> by_cases hb : b = q <;> simp [ha, hb]
    simp_rw [hterm]
    simp
  rw [hfalse, htrue, childPairMass]

private theorem genWeight_two_draws {N : ℕ} (hN : 0 < N) (r : unitInterval)
    {x y : Fin N} (hxy : x ≠ y) (φ : Draw N 1 → Draw N 1 → ℝ) :
    (∑ ω : Fin N → Draw N 1, genWeight (fun _ : Fin 1 => r) ω * φ (ω x) (ω y)) =
      ∑ dx : Draw N 1, ∑ dy : Draw N 1,
        drawWeight (fun _ : Fin 1 => r) dx * drawWeight (fun _ : Fin 1 => r) dy * φ dx dy := by
  let r1 : Fin 1 → unitInterval := fun _ => r
  have hsum := sum_drawWeight' hN r1
  have hsep (f g : Draw N 1 → ℝ) :
      (∑ ω : Fin N → Draw N 1, genWeight r1 ω * (f (ω x) * g (ω y))) =
        (∑ dx, drawWeight r1 dx * f dx) * (∑ dy, drawWeight r1 dy * g dy) := by
    let term (z : Fin N) (d : Draw N 1) : ℝ :=
      drawWeight r1 d * (if z = x then f d else 1) * (if z = y then g d else 1)
    have he (ω : Fin N → Draw N 1) :
        genWeight r1 ω * (f (ω x) * g (ω y)) = ∏ z, term z (ω z) := by
      unfold genWeight term
      simp only [Finset.prod_mul_distrib, Finset.prod_ite_eq', mem_univ, ite_true]
      ring
    rw [sum_congr rfl fun ω _ => he ω, ← Fintype.prod_sum term,
      Finset.prod_eq_mul x y hxy]
    · simp [term, hxy, hxy.symm]
    · intro z _ hz
      simp [term, hz.1, hz.2, hsum]
    · simp
    · simp
  have hdecomp (dx dy : Draw N 1) :
      φ dx dy = ∑ a : Draw N 1, ∑ b : Draw N 1,
        φ a b * ((if dx = a then 1 else 0) * (if dy = b then 1 else 0)) := by
    simp [mul_ite]
  calc
    _ = ∑ ω, ∑ a : Draw N 1, ∑ b : Draw N 1,
        φ a b * (genWeight r1 ω *
          ((if ω x = a then 1 else 0) * (if ω y = b then 1 else 0))) := by
      refine sum_congr rfl fun ω _ => ?_
      rw [hdecomp (ω x) (ω y), mul_sum]
      refine sum_congr rfl fun a _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun b _ => by ring
    _ = ∑ a : Draw N 1, ∑ b : Draw N 1,
        φ a b * (∑ ω, genWeight r1 ω *
          ((if ω x = a then 1 else 0) * (if ω y = b then 1 else 0))) := by
      rw [sum_comm]
      refine sum_congr rfl fun a _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun b _ => by rw [mul_sum]
    _ = _ := by
      refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
      rw [hsep (fun d => if d = a then 1 else 0) (fun d => if d = b then 1 else 0)]
      simp only [mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true]
      dsimp only [r1]
      ring

/-- Expectation of any four-slot observable one generation back from two distinct copies. -/
theorem backwardQuad_expect_distinct {N : ℕ} (hN : 0 < N) (r : unitInterval)
    {x y : Fin N} (hxy : x ≠ y) (f : Quad N → ℝ) :
    (backwardQuadChain hN r).expect f ((x, x), (y, y)) =
      ∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N, ∑ d : Fin N,
        childPairMass N r a b * childPairMass N r c d * f ((a, b), (c, d)) := by
  rw [backwardQuadChain_expect]
  simp only [ancestralQuad]
  rw [genWeight_two_draws hN r hxy (fun dx dy =>
    f ((recombParent dx 0, recombParent dx 1), (recombParent dy 0, recombParent dy 1)))]
  have hpush (g : Fin N → Fin N → ℝ) :
      (∑ dx : Draw N 1, drawWeight (fun _ : Fin 1 => r) dx *
        g (recombParent dx 0) (recombParent dx 1)) =
      ∑ a : Fin N, ∑ b : Fin N, childPairMass N r a b * g a b := by
    have hsplit (dx : Draw N 1) :
        drawWeight (fun _ : Fin 1 => r) dx * g (recombParent dx 0) (recombParent dx 1) =
        ∑ a : Fin N, ∑ b : Fin N,
          (if recombParent dx 0 = a ∧ recombParent dx 1 = b
            then drawWeight (fun _ : Fin 1 => r) dx else 0) * g a b := by
      have hterm (a b : Fin N) :
          (if recombParent dx 0 = a ∧ recombParent dx 1 = b
            then drawWeight (fun _ : Fin 1 => r) dx else 0) * g a b =
          if recombParent dx 0 = a then
            (if recombParent dx 1 = b then drawWeight (fun _ : Fin 1 => r) dx * g a b else 0)
          else 0 := by
        by_cases h0 : recombParent dx 0 = a <;> by_cases h1 : recombParent dx 1 = b <;>
          simp [h0, h1]
      simp_rw [hterm]
      simp
    simp_rw [hsplit]
    rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun b _ => ?_
    rw [← sum_mul, sum_drawWeight_pair hN r a b]
  calc
    _ = ∑ dx : Draw N 1, drawWeight (fun _ : Fin 1 => r) dx *
        (∑ dy : Draw N 1, drawWeight (fun _ : Fin 1 => r) dy *
          f ((recombParent dx 0, recombParent dx 1), (recombParent dy 0, recombParent dy 1))) := by
      refine sum_congr rfl fun dx _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun dy _ => by ring
    _ = ∑ dx : Draw N 1, drawWeight (fun _ : Fin 1 => r) dx *
        (∑ c : Fin N, ∑ d : Fin N, childPairMass N r c d *
          f ((recombParent dx 0, recombParent dx 1), (c, d))) := by
      refine sum_congr rfl fun dx _ => ?_
      rw [hpush (fun c d => f ((recombParent dx 0, recombParent dx 1), (c, d)))]
    _ = ∑ a : Fin N, ∑ b : Fin N, childPairMass N r a b *
        (∑ c : Fin N, ∑ d : Fin N, childPairMass N r c d * f ((a, b), (c, d))) := by
      rw [hpush (fun a b => ∑ c : Fin N, ∑ d : Fin N, childPairMass N r c d * f ((a, b), (c, d)))]
    _ = _ := by
      refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun c _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun d _ => by ring

/-- Exact one-generation joint two-locus IBD probability from distinct founders. -/
def jointIbdStep1 (N : ℕ) (r : unitInterval) : ℝ :=
  (1 - (r : ℝ)) ^ 2 / (N : ℝ) + (1 - (1 - (r : ℝ)) ^ 2) / (N : ℝ) ^ 2

theorem sum_childPairMass_sq {N : ℕ} (hN : 0 < N) (r : unitInterval) :
    (∑ a : Fin N, ∑ b : Fin N, childPairMass N r a b * childPairMass N r a b) =
      jointIbdStep1 N r := by
  have hn : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  let α : ℝ := (1 - (r : ℝ)) / (N : ℝ)
  let β : ℝ := (r : ℝ) / (N : ℝ) ^ 2
  have hterm (a b : Fin N) :
      childPairMass N r a b * childPairMass N r a b =
        (if a = b then α ^ 2 + 2 * α * β else 0) + β ^ 2 := by
    by_cases hab : a = b
    · simp [childPairMass, α, β, hab]; ring
    · simp [childPairMass, β, hab]; ring
  simp_rw [hterm, sum_add_distrib, sum_ite_eq, mem_univ, ite_true, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  dsimp [α, β, jointIbdStep1]
  field_simp [hn]
  ring

/-- One-step joint two-locus IBD from distinct founders equals `jointIbdStep1 N r`. -/
theorem twoLocus_jointIbd_step1_founders {N : ℕ} (hN : 0 < N) (r : unitInterval)
    {x y : Fin N} (hxy : x ≠ y) :
    (recombChain (A := Fin N) hN (fun _ : Fin 1 => r)).expect
      (fun pop => jointAgreement pop ((x, x), (y, y))) (distinctFounders N) =
      jointIbdStep1 N r := by
  have hdual := (twoLocus_quad_duality (A := Fin N) hN r).expectN_eq 1
    (distinctFounders N) ((x, x), (y, y))
  simp only [FinChain.expectN_one] at hdual
  rw [hdual, backwardQuad_expect_distinct hN r hxy]
  have hcol (a b : Fin N) :
      (∑ c : Fin N, ∑ d : Fin N, childPairMass N r a b * childPairMass N r c d *
        jointAgreement (distinctFounders N) ((a, b), (c, d))) =
        childPairMass N r a b * childPairMass N r a b := by
    have hterm (c d : Fin N) :
        childPairMass N r a b * childPairMass N r c d *
          jointAgreement (distinctFounders N) ((a, b), (c, d)) =
        if a = c then (if b = d then childPairMass N r a b * childPairMass N r c d else 0)
        else 0 := by
      by_cases hc : a = c <;> by_cases hd : b = d <;>
        simp [jointAgreement, distinctFounders, hc, hd]
    simp_rw [hterm]
    simp
  simp_rw [hcol]
  exact sum_childPairMass_sq hN r

/-- Closed-form one-step backward four-slot IBD value from distinct founders for any quad `z`. -/
theorem backwardQuad_step1_founders {N : ℕ} (hN : 0 < N) (r : unitInterval) (z : Quad N) :
    (backwardQuadChain hN r).expect (jointAgreement (distinctFounders N)) z =
      if z.1.1 = z.2.1 ∧ z.1.2 = z.2.2 then 1
      else if z.1.1 = z.2.1 ∨ z.1.2 = z.2.2 then 1 / (N : ℝ)
      else if (z.1.1 = z.1.2 ∧ z.2.1 = z.2.2) ∨ (z.1.1 = z.2.2 ∧ z.2.1 = z.1.2) then
        jointIbdStep1 N r
      else 1 / (N : ℝ) ^ 2 := by
  rcases z with ⟨⟨a, b⟩, ⟨c, d⟩⟩
  let r1 : Fin 1 → unitInterval := fun _ => r
  have hsum := sum_drawWeight' hN r1
  have hmarg (l : Fin 2) (p : Fin N) :
      (∑ dw : Draw N 1, if recombParent dw l = p then drawWeight r1 dw else 0) = 1 / (N : ℝ) :=
    recombParent_marginal hN r1 l p
  have hsingle (u v : Fin N) (huv : u ≠ v) (l : Fin 2) :
      (∑ ω : Fin N → Draw N 1, genWeight r1 ω *
        (if recombParent (ω u) l = recombParent (ω v) l then (1 : ℝ) else 0)) = 1 / (N : ℝ) := by
    rw [genWeight_two_draws hN r huv (fun du dv =>
      if recombParent du l = recombParent dv l then (1 : ℝ) else 0)]
    have hinner (du : Draw N 1) :
        (∑ dv : Draw N 1, drawWeight r1 du * drawWeight r1 dv *
          (if recombParent du l = recombParent dv l then (1 : ℝ) else 0)) =
          drawWeight r1 du * (1 / (N : ℝ)) := by
      have he (dv : Draw N 1) :
          drawWeight r1 du * drawWeight r1 dv *
            (if recombParent du l = recombParent dv l then (1 : ℝ) else 0) =
          drawWeight r1 du *
            (if recombParent dv l = recombParent du l then drawWeight r1 dv else 0) := by
        by_cases h : recombParent dv l = recombParent du l
        · simp [h]
        · simp [h, Ne.symm h]
      simp_rw [he, ← mul_sum, hmarg]
    change (∑ dx : Draw N 1, ∑ dy : Draw N 1, drawWeight r1 dx * drawWeight r1 dy *
      (if recombParent dx l = recombParent dy l then (1 : ℝ) else 0)) = 1 / (N : ℝ)
    simp_rw [hinner]
    rw [← sum_mul, hsum, one_mul]
  rw [backwardQuadChain_expect]
  change (∑ ω : Fin N → Draw N 1, genWeight r1 ω *
    (if recombParent (ω a) 0 = recombParent (ω c) 0 ∧
        recombParent (ω b) 1 = recombParent (ω d) 1 then (1 : ℝ) else 0)) = _
  by_cases hac : a = c
  · subst hac
    by_cases hbd : b = d
    · subst hbd
      simp only [true_and, ↓reduceIte, mul_one, sum_genWeight hN r1]
    · simp only [true_and, hbd, ↓reduceIte, true_or]
      exact hsingle b d hbd 1
  · by_cases hbd : b = d
    · subst hbd
      simp only [hac, and_true, ↓reduceIte, or_true]
      exact hsingle a c hac 0
    · simp only [hac, hbd, and_false, or_self, ↓reduceIte]
      by_cases h2 : (a = b ∧ c = d) ∨ (a = d ∧ c = b)
      · rw [ite_eq_left h2]
        rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have h := twoLocus_jointIbd_step1_founders hN r hac
          have hd := (twoLocus_quad_duality (A := Fin N) hN r).expectN_eq 1
            (distinctFounders N) ((a, a), (c, c))
          simp only [FinChain.expectN_one] at hd
          rw [hd, backwardQuadChain_expect] at h
          exact h
        · have h := twoLocus_jointIbd_step1_founders hN r hac
          have hd := (twoLocus_quad_duality (A := Fin N) hN r).expectN_eq 1
            (distinctFounders N) ((a, a), (c, c))
          simp only [FinChain.expectN_one] at hd
          rw [hd, backwardQuadChain_expect] at h
          refine (sum_congr rfl fun ω _ => ?_).trans h
          dsimp only [jointAgreement, distinctFounders, ancestralQuad, r1]
          congr 1
          by_cases h0 : recombParent (ω a) 0 = recombParent (ω c) 0 <;>
            by_cases h1 : recombParent (ω c) 1 = recombParent (ω a) 1
          · simp [h0, h1]
          · simp [h0, h1, Ne.symm h1]
          · simp [h0]
          · simp [h0]
      · rw [ite_eq_right h2]
        have h3_or_4 : (b ≠ a ∧ b ≠ c) ∨ (d ≠ a ∧ d ≠ c) := by
          by_contra hnone
          push Not at hnone
          rcases hnone with ⟨hb, hd⟩
          by_cases hba : b = a
          · subst hba
            have hdb : d ≠ b := Ne.symm hbd
            exact h2 (Or.inl ⟨rfl, (hd hdb).symm⟩)
          · have hbc : b = c := hb hba
            subst hbc
            by_cases hda : d = a
            · exact h2 (Or.inr ⟨hda.symm, rfl⟩)
            · exact hbd (hd hda).symm
        have hfactor (u : Fin N) (p : (Fin N → Draw N 1) → Fin N)
            (hp : ∀ ω ω', (∀ k ≠ u, ω k = ω' k) → p ω = p ω')
            (q : (Fin N → Draw N 1) → ℝ)
            (hq : ∀ ω ω', (∀ k ≠ u, ω k = ω' k) → q ω = q ω') (l : Fin 2) :
            (∑ ω : Fin N → Draw N 1, genWeight r1 ω *
              (if recombParent (ω u) l = p ω then q ω else 0)) =
            (1 / (N : ℝ)) * ∑ ω : Fin N → Draw N 1, genWeight r1 ω * q ω := by
          let E : (Fin N → Draw N 1) ≃ Draw N 1 × ({k : Fin N // k ≠ u} → Draw N 1) :=
            { toFun := fun ω => (ω u, fun k => ω k.1)
              invFun := fun pair k => if hk : k = u then pair.1 else pair.2 ⟨k, hk⟩
              left_inv := fun ω => by
                funext k
                dsimp only
                split_ifs with hk
                · rw [hk]
                · rfl
              right_inv := fun ⟨du, rest⟩ => by
                apply Prod.ext
                · simp
                · funext k
                  dsimp only
                  rw [dite_eq_right k.property] }
          rw [← E.symm.sum_comp, Fintype.sum_prod_type, sum_comm]
          have hwt (du : Draw N 1) (rest : {k : Fin N // k ≠ u} → Draw N 1) :
              genWeight r1 (E.symm (du, rest)) =
                drawWeight r1 du * ∏ k : {k : Fin N // k ≠ u}, drawWeight r1 (rest k) := by
            unfold genWeight
            rw [← Finset.mul_prod_erase _ _ (mem_univ u)]
            have h1 : E.symm (du, rest) u = du := by simp [E]
            rw [h1]
            congr 1
            refine Finset.prod_bij (fun k hk => ⟨k, (mem_erase.mp hk).1⟩)
              (fun _ _ => mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
              (fun ⟨k, hk⟩ _ => ⟨k, mem_erase.mpr ⟨hk, mem_univ _⟩, rfl⟩) (fun k hk => ?_)
            simp [E, (mem_erase.mp hk).1]
          let d0 : Draw N 1 := (fun _ => u, fun _ => false)
          have hconst (rest : {k : Fin N // k ≠ u} → Draw N 1) (du : Draw N 1) :
              p (E.symm (du, rest)) = p (E.symm (d0, rest)) ∧
              q (E.symm (du, rest)) = q (E.symm (d0, rest)) := by
            have hne : ∀ k ≠ u, E.symm (du, rest) k = E.symm (d0, rest) k :=
              fun k hk => by simp [E, hk]
            exact ⟨hp _ _ hne, hq _ _ hne⟩
          have hinner (rest : {k : Fin N // k ≠ u} → Draw N 1) :
              (∑ du : Draw N 1, genWeight r1 (E.symm (du, rest)) *
                if recombParent (E.symm (du, rest) u) l = p (E.symm (du, rest))
                  then q (E.symm (du, rest)) else 0) =
              (1 / (N : ℝ)) * (∑ du : Draw N 1, genWeight r1 (E.symm (du, rest)) *
                q (E.symm (du, rest))) := by
            have h1 : ∀ du : Draw N 1,
                genWeight r1 (E.symm (du, rest)) *
                  (if recombParent (E.symm (du, rest) u) l = p (E.symm (du, rest))
                    then q (E.symm (du, rest)) else 0) =
                (∏ k : {k : Fin N // k ≠ u}, drawWeight r1 (rest k)) *
                  q (E.symm (d0, rest)) *
                  (if recombParent du l = p (E.symm (d0, rest)) then drawWeight r1 du else 0) := by
              intro du
              rw [hwt, (hconst rest du).1, (hconst rest du).2]
              have hu : E.symm (du, rest) u = du := by simp [E]
              rw [hu]
              by_cases hcond : recombParent du l = p (E.symm (d0, rest))
              · rw [ite_eq_left hcond, ite_eq_left hcond]; ring
              · rw [ite_eq_right hcond, ite_eq_right hcond, mul_zero, mul_zero]
            have h2 : ∀ du : Draw N 1,
                genWeight r1 (E.symm (du, rest)) * q (E.symm (du, rest)) =
                (∏ k : {k : Fin N // k ≠ u}, drawWeight r1 (rest k)) *
                  q (E.symm (d0, rest)) * drawWeight r1 du := by
              intro du
              rw [hwt, (hconst rest du).2]
              ring
            simp_rw [h1, h2, ← mul_sum, hmarg, hsum, mul_one]
            ring
          simp_rw [hinner, ← mul_sum]
          congr 1
          rw [sum_comm, ← Fintype.sum_prod_type
            (fun z : Draw N 1 × ({k : Fin N // k ≠ u} → Draw N 1) =>
              genWeight r1 (E.symm z) * q (E.symm z))]
          exact E.symm.sum_comp (fun ω => genWeight r1 ω * q ω)
        rcases h3_or_4 with ⟨hba, hbc⟩ | ⟨hda, hdc⟩
        · have hstep := hfactor b (fun ω => recombParent (ω d) 1)
            (fun ω ω' h => by rw [h d (Ne.symm hbd)])
            (fun ω => if recombParent (ω a) 0 = recombParent (ω c) 0 then (1 : ℝ) else 0)
            (fun ω ω' h => by rw [h a (Ne.symm hba), h c (Ne.symm hbc)]) 1
          have hrew : ∀ ω : Fin N → Draw N 1,
              (if recombParent (ω a) 0 = recombParent (ω c) 0 ∧
                  recombParent (ω b) 1 = recombParent (ω d) 1 then (1 : ℝ) else 0) =
              if recombParent (ω b) 1 = recombParent (ω d) 1 then
                (if recombParent (ω a) 0 = recombParent (ω c) 0 then (1 : ℝ) else 0) else 0 := by
            intro ω; by_cases h1 : recombParent (ω a) 0 = recombParent (ω c) 0 <;>
              by_cases h2' : recombParent (ω b) 1 = recombParent (ω d) 1 <;> simp [h1, h2']
          simp_rw [hrew]
          rw [hstep, hsingle a c hac 0]
          ring
        · have hstep := hfactor d (fun ω => recombParent (ω b) 1)
            (fun ω ω' h => by rw [h b hbd])
            (fun ω => if recombParent (ω a) 0 = recombParent (ω c) 0 then (1 : ℝ) else 0)
            (fun ω ω' h => by rw [h a (Ne.symm hda), h c (Ne.symm hdc)]) 1
          have hrew : ∀ ω : Fin N → Draw N 1,
              (if recombParent (ω a) 0 = recombParent (ω c) 0 ∧
                  recombParent (ω b) 1 = recombParent (ω d) 1 then (1 : ℝ) else 0) =
              if recombParent (ω d) 1 = recombParent (ω b) 1 then
                (if recombParent (ω a) 0 = recombParent (ω c) 0 then (1 : ℝ) else 0) else 0 := by
            intro ω; by_cases h1 : recombParent (ω a) 0 = recombParent (ω c) 0 <;>
              by_cases h2' : recombParent (ω b) 1 = recombParent (ω d) 1
            · simp [h1, h2']
            · simp [h1, h2', Ne.symm h2']
            · simp [h1]
            · simp [h1]
          simp_rw [hrew]
          rw [hstep, hsingle a c hac 0]
          ring

/-- Exact two-generation joint two-locus IBD probability from distinct founders. -/
def jointIbdStep2 (N : ℕ) (r : unitInterval) : ℝ :=
  let q := jointIbdStep1 N r
  let α := (1 - (r : ℝ)) + (r : ℝ) / (N : ℝ)
  let pOne := 2 * (1 / (N : ℝ) - q)
  let pTwo := (α ^ 2 + (r : ℝ) ^ 2 / (N : ℝ) ^ 2) * (1 - 1 / (N : ℝ))
  let pRest := 1 - q - pOne - pTwo
  q + pOne / (N : ℝ) + pTwo * q + pRest / (N : ℝ) ^ 2

private theorem sum_childPairMass_row {N : ℕ} (hN : 0 < N) (r : unitInterval) (a : Fin N) :
    (∑ b : Fin N, childPairMass N r a b) = 1 / (N : ℝ) := by
  have hn : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  simp [childPairMass, sum_add_distrib, nsmul_eq_mul]
  field_simp [hn]
  ring

private theorem sum_childPairMass_col {N : ℕ} (hN : 0 < N) (r : unitInterval) (b : Fin N) :
    (∑ a : Fin N, childPairMass N r a b) = 1 / (N : ℝ) := by
  have hn : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  simp [childPairMass, sum_add_distrib, nsmul_eq_mul]
  field_simp [hn]
  ring

/-- Two-step joint two-locus IBD from distinct founders equals `jointIbdStep2 N r`. -/
theorem twoLocus_jointIbd_step2_founders {N : ℕ} (hN : 0 < N) (r : unitInterval)
    {x y : Fin N} (hxy : x ≠ y) :
    (recombChain (A := Fin N) hN (fun _ : Fin 1 => r)).expectN 2
      (fun pop => jointAgreement pop ((x, x), (y, y))) (distinctFounders N) =
      jointIbdStep2 N r := by
  have hn : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hdual := (twoLocus_quad_duality (A := Fin N) hN r).expectN_eq 2
    (distinctFounders N) ((x, x), (y, y))
  rw [hdual, FinChain.expectN_succ, FinChain.expectN_one, backwardQuad_expect_distinct hN r hxy]
  simp_rw [backwardQuad_step1_founders hN r]
  let w (a b : Fin N) : ℝ := childPairMass N r a b
  let q : ℝ := jointIbdStep1 N r
  let invN : ℝ := 1 / (N : ℝ)
  let invN2 : ℝ := 1 / (N : ℝ) ^ 2
  have hrow (a : Fin N) : ∑ b : Fin N, w a b = invN := sum_childPairMass_row hN r a
  have hcol (b : Fin N) : ∑ a : Fin N, w a b = invN := sum_childPairMass_col hN r b
  have htot : ∑ a : Fin N, ∑ b : Fin N, w a b = 1 := by
    simp [hrow, invN, nsmul_eq_mul, hn]
  have hsq : ∑ a : Fin N, ∑ b : Fin N, w a b * w a b = q := sum_childPairMass_sq hN r
  -- Decompose the indicator sum into: base invN2 + (1 - invN2) on (a=c ∧ b=d)
  -- + (invN - invN2) on (a=c ∧ b≠d) + (invN - invN2) on (a≠c ∧ b=d)
  -- + (q - invN2) on (a≠c ∧ b≠d ∧ ((a=b ∧ c=d) ∨ (a=d ∧ c=b))).
  have hpt (a b c d : Fin N) :
      (if a = c ∧ b = d then (1 : ℝ)
        else if a = c ∨ b = d then invN
        else if (a = b ∧ c = d) ∨ (a = d ∧ c = b) then q
        else invN2) =
      invN2 +
      (if a = c ∧ b = d then 1 - invN2 else 0) +
      (if a = c ∧ b ≠ d then invN - invN2 else 0) +
      (if a ≠ c ∧ b = d then invN - invN2 else 0) +
      (if a ≠ c ∧ b ≠ d ∧ ((a = b ∧ c = d) ∨ (a = d ∧ c = b)) then q - invN2 else 0) := by
    by_cases hac : a = c <;> by_cases hbd : b = d
    · simp [hac, hbd]
    · simp [hac, hbd]
    · simp [hac, hbd]
    · by_cases h2 : (a = b ∧ c = d) ∨ (a = d ∧ c = b) <;> simp [hac, hbd, h2]
  change (∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N, ∑ d : Fin N, w a b * w c d *
    (if a = c ∧ b = d then (1 : ℝ)
      else if a = c ∨ b = d then invN
      else if (a = b ∧ c = d) ∨ (a = d ∧ c = b) then q
      else invN2)) = jointIbdStep2 N r
  simp_rw [hpt, mul_add, sum_add_distrib]
  have s0 : (∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N, ∑ d : Fin N, w a b * w c d * invN2) =
      invN2 := by
    have h1 : ∀ a b : Fin N, (∑ c : Fin N, ∑ d : Fin N, w a b * w c d * invN2) =
        w a b * invN2 := fun a b => by
      have he : ∀ c d : Fin N, w a b * w c d * invN2 = w a b * invN2 * w c d := fun c d => by ring
      simp_rw [he, ← mul_sum, htot, mul_one]
    simp_rw [h1, ← sum_mul, htot, one_mul]
  have s1 : (∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N, ∑ d : Fin N,
      w a b * w c d * (if a = c ∧ b = d then 1 - invN2 else 0)) = q * (1 - invN2) := by
    have h1 (a b : Fin N) :
        (∑ c : Fin N, ∑ d : Fin N, w a b * w c d * (if a = c ∧ b = d then 1 - invN2 else 0)) =
          w a b * w a b * (1 - invN2) := by
      have he (c d : Fin N) :
          w a b * w c d * (if a = c ∧ b = d then 1 - invN2 else 0) =
            if c = a then (if d = b then w a b * w a b * (1 - invN2) else 0) else 0 := by
        by_cases hc : c = a
        · subst hc
          by_cases hd : d = b
          · subst hd; simp
          · simp [hd, Ne.symm hd]
        · simp [hc, Ne.symm hc]
      simp_rw [he]
      simp
    simp_rw [h1, ← sum_mul, hsq]
  have s2 : (∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N, ∑ d : Fin N,
      w a b * w c d * (if a = c ∧ b ≠ d then invN - invN2 else 0)) =
      (invN - q) * (invN - invN2) := by
    have h1 (a b : Fin N) :
        (∑ c : Fin N, ∑ d : Fin N, w a b * w c d * (if a = c ∧ b ≠ d then invN - invN2 else 0)) =
          (w a b * invN - w a b * w a b) * (invN - invN2) := by
      have he (c d : Fin N) :
          w a b * w c d * (if a = c ∧ b ≠ d then invN - invN2 else 0) =
            if c = a then (if d = b then 0 else w a b * w a d * (invN - invN2)) else 0 := by
        by_cases hc : c = a
        · subst hc
          by_cases hd : d = b
          · subst hd; simp
          · simp [hd, Ne.symm hd]
        · simp [hc, Ne.symm hc]
      simp_rw [he]
      simp only [sum_ite_irrel, sum_const_zero, sum_ite_eq', mem_univ, ite_true]
      have hsub : (∑ d : Fin N, if d = b then (0 : ℝ) else w a b * w a d * (invN - invN2)) =
          (∑ d : Fin N, w a b * w a d * (invN - invN2)) - w a b * w a b * (invN - invN2) := by
        rw [← Finset.add_sum_erase _ _ (mem_univ b)]
        have hrest : (∑ d ∈ univ.erase b,
            if d = b then (0 : ℝ) else w a b * w a d * (invN - invN2)) =
            ∑ d ∈ univ.erase b, w a b * w a d * (invN - invN2) :=
          sum_congr rfl fun d hd => ite_eq_right (mem_erase.mp hd).1
        rw [ite_eq_left rfl, zero_add, hrest, ← Finset.add_sum_erase _ _ (mem_univ b)]
        ring
      rw [hsub]
      have hsumd : (∑ d : Fin N, w a b * w a d * (invN - invN2)) =
          w a b * invN * (invN - invN2) := by
        have hre : ∀ d : Fin N, w a b * w a d * (invN - invN2) =
            w a b * (invN - invN2) * w a d := fun d => by ring
        simp_rw [hre, ← mul_sum, hrow]
        ring
      rw [hsumd]
      ring
    simp_rw [h1, ← sum_mul, sum_sub_distrib, ← sum_mul, htot, hsq]
    ring
  have s3 : (∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N, ∑ d : Fin N,
      w a b * w c d * (if a ≠ c ∧ b = d then invN - invN2 else 0)) =
      (invN - q) * (invN - invN2) := by
    have h1 (a b : Fin N) :
        (∑ c : Fin N, ∑ d : Fin N, w a b * w c d * (if a ≠ c ∧ b = d then invN - invN2 else 0)) =
          (w a b * invN - w a b * w a b) * (invN - invN2) := by
      have he (c d : Fin N) :
          w a b * w c d * (if a ≠ c ∧ b = d then invN - invN2 else 0) =
            if d = b then (if c = a then 0 else w a b * w c b * (invN - invN2)) else 0 := by
        by_cases hd : d = b
        · subst hd
          by_cases hc : c = a
          · subst hc; simp
          · simp [hc, Ne.symm hc]
        · simp [hd, Ne.symm hd]
      simp_rw [he]
      rw [sum_comm]
      simp only [sum_ite_irrel, sum_const_zero, sum_ite_eq', mem_univ, ite_true]
      have hsub : (∑ c : Fin N, if c = a then (0 : ℝ) else w a b * w c b * (invN - invN2)) =
          (∑ c : Fin N, w a b * w c b * (invN - invN2)) - w a b * w a b * (invN - invN2) := by
        rw [← Finset.add_sum_erase _ _ (mem_univ a)]
        have hrest : (∑ c ∈ univ.erase a,
            if c = a then (0 : ℝ) else w a b * w c b * (invN - invN2)) =
            ∑ c ∈ univ.erase a, w a b * w c b * (invN - invN2) :=
          sum_congr rfl fun c hc => ite_eq_right (mem_erase.mp hc).1
        rw [ite_eq_left rfl, zero_add, hrest, ← Finset.add_sum_erase _ _ (mem_univ a)]
        ring
      rw [hsub]
      have hsumc : (∑ c : Fin N, w a b * w c b * (invN - invN2)) =
          w a b * invN * (invN - invN2) := by
        have hre : ∀ c : Fin N, w a b * w c b * (invN - invN2) =
            w a b * (invN - invN2) * w c b := fun c => by ring
        simp_rw [hre, ← mul_sum, hcol]
        ring
      rw [hsumc]
      ring
    simp_rw [h1, ← sum_mul, sum_sub_distrib, ← sum_mul, htot, hsq]
    ring
  have s4 : (∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N, ∑ d : Fin N,
      w a b * w c d *
        (if a ≠ c ∧ b ≠ d ∧ ((a = b ∧ c = d) ∨ (a = d ∧ c = b)) then q - invN2 else 0)) =
      (((1 - (r : ℝ)) + (r : ℝ) / (N : ℝ)) ^ 2 + (r : ℝ) ^ 2 / (N : ℝ) ^ 2) *
        (1 - invN) * (q - invN2) := by
    have hdisj (a b c d : Fin N) :
        (if a ≠ c ∧ b ≠ d ∧ ((a = b ∧ c = d) ∨ (a = d ∧ c = b)) then q - invN2 else 0) =
        (if a ≠ c ∧ a = b ∧ c = d then q - invN2 else 0) +
        (if a ≠ c ∧ a = d ∧ c = b then q - invN2 else 0) := by
      by_cases hac : a = c
      · simp [hac]
      · by_cases h1 : a = b ∧ c = d
        · rcases h1 with ⟨rfl, rfl⟩
          simp [hac, Ne.symm hac]
        · by_cases h2 : a = d ∧ c = b
          · rcases h2 with ⟨rfl, rfl⟩
            simp [hac, Ne.symm hac]
          · simp [hac, h1, h2]
    simp_rw [hdisj, mul_add, sum_add_distrib]
    have hsum_ne :
        (∑ a : Fin N, ∑ c : Fin N, if a ≠ c then (1 : ℝ) else 0) =
          (N : ℝ) * ((N : ℝ) - 1) := by
      have hi (a : Fin N) : (∑ c : Fin N, if a ≠ c then (1 : ℝ) else 0) = (N : ℝ) - 1 := by
        rw [← Finset.add_sum_erase _ _ (mem_univ a)]
        simp only [ne_eq, not_true_eq_false, ↓reduceIte, zero_add]
        have hr : (∑ c ∈ univ.erase a, if a ≠ c then (1 : ℝ) else 0) =
            ((univ.erase a).card : ℝ) := by
          rw [Finset.sum_congr rfl fun c hc => ite_eq_left (Ne.symm (mem_erase.mp hc).1)]
          simp
        rw [hr, Finset.card_erase_of_mem (mem_univ a), card_univ, Fintype.card_fin]
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      simp_rw [hi, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hdiag : (∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N, ∑ d : Fin N,
        w a b * w c d * (if a ≠ c ∧ a = b ∧ c = d then q - invN2 else 0)) =
        ((1 - (r : ℝ)) + (r : ℝ) / (N : ℝ)) ^ 2 * (1 - invN) * (q - invN2) := by
      have h1 (a : Fin N) :
          (∑ b : Fin N, ∑ c : Fin N, ∑ d : Fin N,
            w a b * w c d * (if a ≠ c ∧ a = b ∧ c = d then q - invN2 else 0)) =
          ∑ c : Fin N, if a ≠ c then w a a * w c c * (q - invN2) else 0 := by
        have he (b c d : Fin N) :
            w a b * w c d * (if a ≠ c ∧ a = b ∧ c = d then q - invN2 else 0) =
              if b = a then (if d = c then (if a ≠ c then w a a * w c c * (q - invN2) else 0)
                else 0) else 0 := by
          by_cases hb : b = a
          · subst hb
            by_cases hd : d = c
            · subst hd
              by_cases hc : b = d
              · subst hc; simp
              · simp [hc]
            · simp [hd, Ne.symm hd]
          · simp [hb, Ne.symm hb]
        simp_rw [he]
        simp
      simp_rw [h1]
      have hconst (a : Fin N) : w a a = ((1 - (r : ℝ)) + (r : ℝ) / (N : ℝ)) / (N : ℝ) := by
        simp only [w, childPairMass, ↓reduceIte]
        field_simp [hn]
      simp_rw [hconst]
      have hpull :
          (∑ a : Fin N, ∑ c : Fin N,
            if a ≠ c then (((1 - (r : ℝ)) + (r : ℝ) / (N : ℝ)) / (N : ℝ)) *
              (((1 - (r : ℝ)) + (r : ℝ) / (N : ℝ)) / (N : ℝ)) * (q - invN2) else 0) =
          ((((1 - (r : ℝ)) + (r : ℝ) / (N : ℝ)) / (N : ℝ)) ^ 2 * (q - invN2)) *
            (∑ a : Fin N, ∑ c : Fin N, if a ≠ c then (1 : ℝ) else 0) := by
        rw [mul_sum]
        refine sum_congr rfl fun a _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun c _ => ?_
        by_cases hc : a = c
        · simp [hc]
        · rw [ite_eq_left hc, ite_eq_left hc]; ring
      rw [hpull, hsum_ne]
      dsimp [invN]
      field_simp [hn]
    have hswap : (∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N, ∑ d : Fin N,
        w a b * w c d * (if a ≠ c ∧ a = d ∧ c = b then q - invN2 else 0)) =
        ((r : ℝ) ^ 2 / (N : ℝ) ^ 2) * (1 - invN) * (q - invN2) := by
      have h1 (a : Fin N) :
          (∑ b : Fin N, ∑ c : Fin N, ∑ d : Fin N,
            w a b * w c d * (if a ≠ c ∧ a = d ∧ c = b then q - invN2 else 0)) =
          ∑ c : Fin N, if a ≠ c then w a c * w c a * (q - invN2) else 0 := by
        have he (b c d : Fin N) :
            w a b * w c d * (if a ≠ c ∧ a = d ∧ c = b then q - invN2 else 0) =
              if d = a then (if b = c then (if a ≠ c then w a c * w c a * (q - invN2) else 0)
                else 0) else 0 := by
          by_cases hd : d = a
          · subst hd
            by_cases hb : b = c
            · subst hb
              by_cases hc : d = b
              · subst hc; simp
              · simp [hc]
            · simp [hb, Ne.symm hb]
          · simp [hd, Ne.symm hd]
        simp_rw [he]
        rw [sum_comm]
        refine sum_congr rfl fun c _ => ?_
        rw [sum_comm]
        simp
      simp_rw [h1]
      have hconst (a c : Fin N) (hac : a ≠ c) :
          w a c * w c a = ((r : ℝ) / (N : ℝ) ^ 2) ^ 2 := by
        simp [w, childPairMass, hac, Ne.symm hac, pow_two]
      have hpull :
          (∑ a : Fin N, ∑ c : Fin N, if a ≠ c then w a c * w c a * (q - invN2) else 0) =
          (((r : ℝ) / (N : ℝ) ^ 2) ^ 2 * (q - invN2)) *
            (∑ a : Fin N, ∑ c : Fin N, if a ≠ c then (1 : ℝ) else 0) := by
        rw [mul_sum]
        refine sum_congr rfl fun a _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun c _ => ?_
        by_cases hc : a = c
        · simp [hc]
        · rw [ite_eq_left hc, ite_eq_left hc, hconst a c hc]; ring
      rw [hpull, hsum_ne]
      dsimp [invN]
      field_simp [hn]
    rw [hdiag, hswap]
    ring
  rw [s0, s1, s2, s3, s4]
  dsimp [jointIbdStep2, q, invN, invN2]
  ring

/-- Scalar-iteration counterexample at `N = 3`, `r = 1 / 3`, `t = 2`:
`F_AB(1) = 17 / 81`, whereas `F_AB(2)` differs strictly from `F_AB(1) + (1 - F_AB(1)) * F_AB(1)`. -/
theorem twoLocus_jointIbd_scalar_iterate_fails :
    let r : unitInterval := ⟨1 / 3, by constructor <;> norm_num⟩
    let x : Fin 3 := 0
    let y : Fin 3 := 1
    let C := recombChain (N := 3) (A := Fin 3) (by decide) (fun _ : Fin 1 => r)
    let f1 := C.expect (fun pop => jointAgreement pop ((x, x), (y, y))) (distinctFounders 3)
    let f2 := C.expectN 2 (fun pop => jointAgreement pop ((x, x), (y, y))) (distinctFounders 3)
    f1 = 17 / 81 ∧ f2 ≠ f1 + (1 - f1) * f1 := by
  dsimp only
  let r : unitInterval := ⟨1 / 3, by constructor <;> norm_num⟩
  have hxy : (0 : Fin 3) ≠ 1 := by decide
  have h1 := twoLocus_jointIbd_step1_founders (N := 3) (by decide) r hxy
  have h2 := twoLocus_jointIbd_step2_founders (N := 3) (by decide) r hxy
  rw [h1, h2]
  norm_num [jointIbdStep1, jointIbdStep2, r]

end TwoLocusJointIbd

end Rhone.MarkovChain.HaploidRecombinationIbd
