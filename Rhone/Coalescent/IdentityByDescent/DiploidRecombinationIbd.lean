/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.MarkovChain.Diploid.RecombinationHeterozygosity
public import Rhone.Coalescent.IdentityByDescent.HaploidRecombinationIbd

/-! # Founder IBD in individual-level diploid Wright–Fisher reproduction with recombination

Each of the `2 * N` offspring gametes independently chooses a parent individual uniformly in
`Fin N`, a starting homolog uniformly in `Fin 2`, and interval-switch indicators across `K`
intervals (`K + 1` loci), matching `DiploidRecombination`.

At any focal locus, the locus-marginal founder chain lumps onto the neutral
`2 * N`-copy Wright–Fisher chain, giving `1 / (2 * N) + (1 - 1 / (2 * N)) * F` for every
locus and every vector of recombination probabilities. For two loci (`K = 1`), the four-slot
backward chain is dual to the forward founder chain; from distinct founders,
one-generation joint IBD equals `(r ^ 2 + (1 - r) ^ 2) / (2 * N)`, which at free
recombination `r = 1 / 2` equals `1 / (4 * N) > (1 / (2 * N)) ^ 2` for `2 ≤ N` because both
loci of a gamete come from the same parent individual.
-/

@[expose] public section
noncomputable section

namespace Rhone.MarkovChain.DiploidRecombinationIbd

open Finset Matrix
open Rhone.MarkovChain.EffectiveSize
open Rhone.MarkovChain.DiploidRecombination (Meiosis homolog switchWeight meiosisWeight)
open Rhone.MarkovChain.HaploidRecombinationIbd
  (LabelHaplotype neutralChain neutralChain_expect_ibd neutralChain_expectN_ibd)
open Rhone.MarkovChain.WrightFisherCopyRecursions

abbrev LabelRoster (N : ℕ) (A : Type*) (K : ℕ) := Fin (N * 2) → LabelHaplotype A K

/-- Parent copy in `Fin (N * 2)` inherited at `locus` under one diploid meiosis draw. -/
def meiosisParent {N K : ℕ} (d : Meiosis N K) (locus : Fin (K + 1)) : Fin (N * 2) :=
  finProdFinEquiv (d.1, homolog d.2.1 d.2.2 locus)

/-- Project a diploid multi-locus founder roster onto one focal locus. -/
def locusRoster {N K : ℕ} {A : Type*} (locus : Fin (K + 1))
    (g : LabelRoster N A K) : Fin (N * 2) → A :=
  fun i => g i locus

/-- Apply one generation of independent diploid meiosis draws to a founder roster. -/
def inheritRoster {N K : ℕ} {A : Type*} (ω : Fin (N * 2) → Meiosis N K)
    (g : LabelRoster N A K) : LabelRoster N A K :=
  fun i locus => g (meiosisParent (ω i) locus) locus

/-- Independent product probability of a full generation of `2 * N` meiosis draws. -/
def genWeight {N K : ℕ} (r : Fin K → unitInterval) (ω : Fin (N * 2) → Meiosis N K) : ℝ :=
  ∏ i, meiosisWeight r (ω i)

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

private theorem meiosisWeight_nonneg' {N K : ℕ} (r : Fin K → unitInterval)
    (d : Meiosis N K) : 0 ≤ meiosisWeight r d :=
  div_nonneg (switchWeight_nonneg' r d.2.2) (Nat.cast_nonneg _)

private theorem sum_meiosisWeight' {N K : ℕ} (hN : 0 < N) (r : Fin K → unitInterval) :
    ∑ d : Meiosis N K, meiosisWeight r d = 1 := by
  simp only [Fintype.sum_prod_type, meiosisWeight, ← sum_div, sum_switchWeight']
  simp [nsmul_eq_mul, div_self (by positivity : ((N : ℝ) * 2) ≠ 0)]

theorem genWeight_nonneg {N K : ℕ} (r : Fin K → unitInterval)
    (ω : Fin (N * 2) → Meiosis N K) : 0 ≤ genWeight r ω :=
  prod_nonneg fun i _ => meiosisWeight_nonneg' r (ω i)

theorem sum_genWeight {N K : ℕ} (hN : 0 < N) (r : Fin K → unitInterval) :
    ∑ ω : Fin (N * 2) → Meiosis N K, genWeight r ω = 1 := by
  unfold genWeight
  rw [← Fintype.prod_sum (fun (_ : Fin (N * 2)) (d : Meiosis N K) => meiosisWeight r d)]
  simp [sum_meiosisWeight' hN r]

private def homologEquiv {K : ℕ} (sw : Fin K → Bool) (locus : Fin (K + 1)) : Fin 2 ≃ Fin 2 where
  toFun b := homolog b sw locus
  invFun b := homolog b sw locus
  left_inv b := by
    unfold homolog
    split_ifs <;> fin_cases b <;> decide
  right_inv b := by
    unfold homolog
    split_ifs <;> fin_cases b <;> decide

/-- At every focal locus, a diploid recombinant gamete draws each parent copy with mass
`1 / (2 * N)`. -/
theorem meiosisParent_marginal {N K : ℕ} (r : Fin K → unitInterval)
    (locus : Fin (K + 1)) (q : Fin (N * 2)) :
    (∑ d : Meiosis N K, if meiosisParent d locus = q then meiosisWeight r d else 0) =
      1 / ((N * 2 : ℕ) : ℝ) := by
  simp only [Fintype.sum_prod_type]
  have hswap :
      (∑ p : Fin N, ∑ b : Fin 2, ∑ sw : Fin K → Bool,
        if meiosisParent (p, b, sw) locus = q then meiosisWeight r (p, b, sw) else 0) =
      ∑ sw : Fin K → Bool, ∑ p : Fin N, ∑ b : Fin 2,
        if finProdFinEquiv (p, homolog b sw locus) = q
          then switchWeight r sw / ((N * 2 : ℕ) : ℝ) else 0 := by
    have h1 : (∑ p : Fin N, ∑ b : Fin 2, ∑ sw : Fin K → Bool,
        if meiosisParent (p, b, sw) locus = q then meiosisWeight r (p, b, sw) else 0) =
        ∑ p : Fin N, ∑ sw : Fin K → Bool, ∑ b : Fin 2,
          if meiosisParent (p, b, sw) locus = q then meiosisWeight r (p, b, sw) else 0 :=
      sum_congr rfl fun p _ => sum_comm
    rw [h1, sum_comm]
    rfl
  rw [hswap]
  have hinner (sw : Fin K → Bool) :
      (∑ p : Fin N, ∑ b : Fin 2,
        if finProdFinEquiv (p, homolog b sw locus) = q
          then switchWeight r sw / ((N * 2 : ℕ) : ℝ) else 0) =
        switchWeight r sw / ((N * 2 : ℕ) : ℝ) := by
    let E : Fin N × Fin 2 ≃ Fin (N * 2) :=
      ((Equiv.refl (Fin N)).prodCongr (homologEquiv sw locus)).trans finProdFinEquiv
    have hE : ∀ p b, E (p, b) = finProdFinEquiv (p, homolog b sw locus) := fun _ _ => rfl
    simp_rw [← hE]
    rw [← Fintype.sum_prod_type (fun x : Fin N × Fin 2 =>
      if E x = q then switchWeight r sw / ((N * 2 : ℕ) : ℝ) else 0)]
    rw [Equiv.sum_comp E (fun u => if u = q then switchWeight r sw / ((N * 2 : ℕ) : ℝ) else 0)]
    simp
  simp_rw [hinner, ← sum_div, sum_switchWeight']

/-- The multi-locus individual-level diploid founder-label chain under meiosis recombination. -/
def recombChain {N K : ℕ} {A : Type*} [Fintype A] [DecidableEq A]
    (hN : 0 < N) (r : Fin K → unitInterval) : FinChain (LabelRoster N A K) where
  P g h := ∑ ω : Fin (N * 2) → Meiosis N K,
    if inheritRoster ω g = h then genWeight r ω else 0
  nonneg _ _ := sum_nonneg fun ω _ => by
    split_ifs
    · exact genWeight_nonneg r ω
    · exact le_rfl
  row_sum g := by
    rw [sum_comm]
    simpa using sum_genWeight hN r

/-- Projecting the diploid recombining multi-locus chain onto any focal locus lumps onto the
neutral `(N * 2)`-copy founder-label chain. -/
theorem locusRoster_lumps {N K : ℕ} {A : Type*} [Fintype A] [DecidableEq A]
    (hN : 0 < N) (r : Fin K → unitInterval) (locus : Fin (K + 1)) :
    (recombChain (A := A) hN r).Lumps (locusRoster locus)
      (neutralChain (N := N * 2) (by omega)) := by
  intro g h
  change (∑ g' with locusRoster locus g' = h,
    ∑ ω : Fin (N * 2) → Meiosis N K, if inheritRoster ω g = g' then genWeight r ω else 0) =
    ∑ e : Fin (N * 2) → Fin (N * 2),
      if locusRoster locus g ∘ e = h
        then assignmentWeight (uniformParentWeights (N * 2)) e else 0
  rw [sum_comm]
  have hlhs :
      (∑ ω : Fin (N * 2) → Meiosis N K, ∑ g' with locusRoster locus g' = h,
        if inheritRoster ω g = g' then genWeight r ω else 0) =
      ∑ ω : Fin (N * 2) → Meiosis N K,
        if locusRoster locus g ∘ (fun i => meiosisParent (ω i) locus) = h
          then genWeight r ω else 0 := by
    refine sum_congr rfl fun ω _ => ?_
    have hloc : locusRoster locus (inheritRoster ω g) =
        locusRoster locus g ∘ (fun i => meiosisParent (ω i) locus) := rfl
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
  rw [← Finset.sum_fiberwise (univ : Finset (Fin (N * 2) → Meiosis N K))
    (fun ω i => meiosisParent (ω i) locus)]
  refine sum_congr rfl fun e _ => ?_
  have hfib :
      (∑ ω with (fun i => meiosisParent (ω i) locus) = e, genWeight r ω) =
        assignmentWeight (uniformParentWeights (N * 2)) e := by
    rw [Finset.sum_filter]
    have hprod (ω : Fin (N * 2) → Meiosis N K) :
        (if (fun i => meiosisParent (ω i) locus) = e then genWeight r ω else 0) =
          ∏ i : Fin (N * 2),
            if meiosisParent (ω i) locus = e i then meiosisWeight r (ω i) else 0 := by
      by_cases hwe : (fun i => meiosisParent (ω i) locus) = e
      · rw [ite_eq_left hwe, genWeight]
        refine prod_congr rfl fun i _ => ?_
        rw [ite_eq_left (congrFun hwe i)]
      · rw [ite_eq_right hwe]
        obtain ⟨i, hi⟩ : ∃ i, meiosisParent (ω i) locus ≠ e i := by
          by_contra hall
          push Not at hall
          exact hwe (funext hall)
        symm
        exact prod_eq_zero (mem_univ i) (ite_eq_right hi)
    simp_rw [hprod]
    rw [← Fintype.prod_sum
      (fun (i : Fin (N * 2)) (d : Meiosis N K) =>
        if meiosisParent d locus = e i then meiosisWeight r d else 0)]
    refine prod_congr rfl fun i _ => ?_
    exact meiosisParent_marginal r locus (e i)
  by_cases hge : locusRoster locus g ∘ e = h
  · rw [ite_eq_left hge, ← hfib]
    refine sum_congr rfl fun ω hω => ?_
    rw [(mem_filter.mp hω).2, ite_eq_left hge]
  · rw [ite_eq_right hge]
    refine sum_eq_zero fun ω hω => ?_
    rw [(mem_filter.mp hω).2, ite_eq_right hge]

/-- One-step recursion at any focal locus across `K + 1` loci in diploid WF. -/
theorem focal_ibd_step {N K : ℕ} {A : Type*} [Fintype A] [DecidableEq A]
    (hN : 0 < N) (r : Fin K → unitInterval) (locus : Fin (K + 1)) (g : LabelRoster N A K) :
    (recombChain (A := A) hN r).expect
      (fun pop => distinctCopyIbd (N * 2) (locusRoster locus pop)) g =
      1 / (2 * (N : ℝ)) + (1 - 1 / (2 * (N : ℝ))) * distinctCopyIbd (N * 2) (locusRoster locus g)
      := by
  change (recombChain (A := A) hN r).expect (distinctCopyIbd (N * 2) ∘ locusRoster locus) g = _
  rw [(locusRoster_lumps (A := A) hN r locus).expect_comp, Function.comp_apply,
    neutralChain_expect_ibd (by omega : 2 ≤ N * 2)]
  push_cast
  ring

/-- Multi-step recursion at any focal locus across `K + 1` loci in diploid WF. -/
theorem focal_ibd_iterate {N K : ℕ} {A : Type*} [Fintype A] [DecidableEq A]
    (hN : 0 < N) (r : Fin K → unitInterval) (locus : Fin (K + 1))
    (t : ℕ) (g : LabelRoster N A K) :
    (recombChain (A := A) hN r).expectN t
      (fun pop => distinctCopyIbd (N * 2) (locusRoster locus pop)) g =
      1 - (1 - 1 / (2 * (N : ℝ))) ^ t * (1 - distinctCopyIbd (N * 2) (locusRoster locus g)) := by
  change (recombChain (A := A) hN r).expectN t (distinctCopyIbd (N * 2) ∘ locusRoster locus) g = _
  rw [(locusRoster_lumps (A := A) hN r locus).expectN_comp, Function.comp_apply,
    neutralChain_expectN_ibd (by omega : 2 ≤ N * 2)]
  push_cast
  ring

/-- IBD recursion for diploid Wright–Fisher with recombination (marker identity, two loci).
Source: durrett2008, sec. 5.2, proof of Thm. 5.4, pp. 165–166; sec. 1.2, Thm. 1.3, p. 7. -/
theorem ibd_recursion_wf_diploid_recombination {N : ℕ} {A : Type*} [Fintype A] [DecidableEq A]
    (hN : 0 < N) (r : unitInterval) (locus : Fin 2) (t : ℕ) (g : LabelRoster N A 1) :
    (recombChain (A := A) hN (fun _ : Fin 1 => r)).expect
      (fun pop => distinctCopyIbd (N * 2) (locusRoster locus pop)) g =
      1 / (2 * (N : ℝ)) +
        (1 - 1 / (2 * (N : ℝ))) * distinctCopyIbd (N * 2) (locusRoster locus g) ∧
    (recombChain (A := A) hN (fun _ : Fin 1 => r)).expectN t
      (fun pop => distinctCopyIbd (N * 2) (locusRoster locus pop)) g =
      1 - (1 - 1 / (2 * (N : ℝ))) ^ t * (1 - distinctCopyIbd (N * 2) (locusRoster locus g)) :=
  ⟨focal_ibd_step hN (fun _ => r) locus g, focal_ibd_iterate hN (fun _ => r) locus t g⟩

/-- IBD recursion for diploid Wright–Fisher with `K + 3` loci (marker identity).
Source: durrett2008, sec. 5.2, proof of Thm. 5.4, pp. 165–166; sec. 1.2, Thm. 1.3, p. 7. -/
theorem ibd_recursion_wf_diploid_multilocus {N K : ℕ} {A : Type*} [Fintype A] [DecidableEq A]
    (hN : 0 < N) (r : Fin (K + 2) → unitInterval) (locus : Fin (K + 2 + 1))
    (t : ℕ) (g : LabelRoster N A (K + 2)) :
    (recombChain (A := A) hN r).expect
      (fun pop => distinctCopyIbd (N * 2) (locusRoster locus pop)) g =
      1 / (2 * (N : ℝ)) +
        (1 - 1 / (2 * (N : ℝ))) * distinctCopyIbd (N * 2) (locusRoster locus g) ∧
    (recombChain (A := A) hN r).expectN t
      (fun pop => distinctCopyIbd (N * 2) (locusRoster locus pop)) g =
      1 - (1 - 1 / (2 * (N : ℝ))) ^ t * (1 - distinctCopyIbd (N * 2) (locusRoster locus g)) :=
  ⟨focal_ibd_step hN r locus g, focal_ibd_iterate hN r locus t g⟩

section TwoLocusJointIbd

abbrev Quad (N : ℕ) := (Fin (N * 2) × Fin (N * 2)) × (Fin (N * 2) × Fin (N * 2))

/-- Four-slot joint founder agreement at `(A_a, B_b, A_c, B_d)`. -/
def jointAgreement {N : ℕ} {A : Type*} [DecidableEq A]
    (g : LabelRoster N A 1) (z : Quad N) : ℝ :=
  if g z.1.1 0 = g z.2.1 0 ∧ g z.1.2 1 = g z.2.2 1 then 1 else 0

/-- Trace four physical diploid slots one generation backward under realized meiosis draws. -/
def ancestralQuad {N : ℕ} (ω : Fin (N * 2) → Meiosis N 1) (z : Quad N) : Quad N :=
  ((meiosisParent (ω z.1.1) 0, meiosisParent (ω z.1.2) 1),
   (meiosisParent (ω z.2.1) 0, meiosisParent (ω z.2.2) 1))

/-- Backward four-slot ancestral chain for two-locus diploid meiosis recombination. -/
def backwardQuadChain {N : ℕ} (hN : 0 < N) (r : unitInterval) : FinChain (Quad N) where
  P z w := ∑ ω : Fin (N * 2) → Meiosis N 1,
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
      ∑ ω : Fin (N * 2) → Meiosis N K, genWeight r ω * f (inheritRoster ω g) := by
  rw [FinChain.expect_apply]
  simp only [recombChain, sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  simp

private theorem backwardQuadChain_expect {N : ℕ} (hN : 0 < N) (r : unitInterval)
    (f : Quad N → ℝ) (z : Quad N) :
    (backwardQuadChain hN r).expect f z =
      ∑ ω : Fin (N * 2) → Meiosis N 1,
        genWeight (fun _ : Fin 1 => r) ω * f (ancestralQuad ω z) := by
  rw [FinChain.expect_apply]
  simp only [backwardQuadChain, sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  simp

/-- Exact four-slot duality for two-locus diploid meiosis. -/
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

/-- Distinct-founder initial two-locus diploid roster. -/
def distinctFounders (N : ℕ) : LabelRoster N (Fin (N * 2)) 1 := fun i _ => i

private theorem genWeight_two_draws {N : ℕ} (hN : 0 < N) (r : unitInterval)
    {x y : Fin (N * 2)} (hxy : x ≠ y) (φ : Meiosis N 1 → Meiosis N 1 → ℝ) :
    (∑ ω : Fin (N * 2) → Meiosis N 1, genWeight (fun _ : Fin 1 => r) ω * φ (ω x) (ω y)) =
      ∑ dx : Meiosis N 1, ∑ dy : Meiosis N 1,
        meiosisWeight (fun _ : Fin 1 => r) dx * meiosisWeight (fun _ : Fin 1 => r) dy *
          φ dx dy := by
  let r1 : Fin 1 → unitInterval := fun _ => r
  have hsum := sum_meiosisWeight' hN r1
  have hsep (f g : Meiosis N 1 → ℝ) :
      (∑ ω : Fin (N * 2) → Meiosis N 1, genWeight r1 ω * (f (ω x) * g (ω y))) =
        (∑ dx, meiosisWeight r1 dx * f dx) * (∑ dy, meiosisWeight r1 dy * g dy) := by
    let term (z : Fin (N * 2)) (d : Meiosis N 1) : ℝ :=
      meiosisWeight r1 d * (if z = x then f d else 1) * (if z = y then g d else 1)
    have he (ω : Fin (N * 2) → Meiosis N 1) :
        genWeight r1 ω * (f (ω x) * g (ω y)) = ∏ z, term z (ω z) := by
      unfold genWeight term
      simp only [Finset.prod_mul_distrib, Finset.prod_ite_eq', mem_univ, ite_true]
      ring
    rw [sum_congr rfl fun ω _ => he ω, ← Fintype.prod_sum term, Finset.prod_eq_mul x y hxy]
    · simp [term, hxy, hxy.symm]
    · intro z _ hz
      simp [term, hz.1, hz.2, hsum]
    · simp
    · simp
  have hdecomp (dx dy : Meiosis N 1) :
      φ dx dy = ∑ a : Meiosis N 1, ∑ b : Meiosis N 1,
        φ a b * ((if dx = a then 1 else 0) * (if dy = b then 1 else 0)) := by
    simp [mul_ite]
  calc
    _ = ∑ ω, ∑ a : Meiosis N 1, ∑ b : Meiosis N 1,
        φ a b * (genWeight r1 ω *
          ((if ω x = a then 1 else 0) * (if ω y = b then 1 else 0))) := by
      refine sum_congr rfl fun ω _ => ?_
      rw [hdecomp (ω x) (ω y), mul_sum]
      refine sum_congr rfl fun a _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun b _ => by ring
    _ = ∑ a : Meiosis N 1, ∑ b : Meiosis N 1,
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

/-- Two gametes drawn from two-locus meiosis agree at both loci iff their meiosis draws coincide. -/
private theorem meiosisParent_two_eq_iff {N : ℕ} (dx dy : Meiosis N 1) :
    (meiosisParent dx 0 = meiosisParent dy 0 ∧ meiosisParent dx 1 = meiosisParent dy 1) ↔
      dx = dy := by
  rcases dx with ⟨px, bx, swx⟩
  rcases dy with ⟨py, by_, swy⟩
  have h0 (b : Fin 2) (sw : Fin 1 → Bool) : homolog b sw 0 = b := by
    simp [homolog]
  have h1 (b : Fin 2) (sw : Fin 1 → Bool) : homolog b sw 1 = if sw 0 then 1 - b else b := by
    by_cases h : sw 0 = true
    · have hf : (univ.filter fun j : Fin 1 => j.val < (1 : Fin 2).val ∧ sw j = true) = {0} := by
        ext j; fin_cases j; simp [h]
      rw [homolog]
      simp_rw [hf]
      simp [h]
    · have hf : (univ.filter fun j : Fin 1 => j.val < (1 : Fin 2).val ∧ sw j = true) = ∅ := by
        ext j; fin_cases j; simp [h]
      rw [homolog]
      simp_rw [hf]
      simp [h]
  constructor
  · rintro ⟨he0, he1⟩
    simp only [meiosisParent, Equiv.apply_eq_iff_eq, Prod.mk.injEq, h0, h1] at he0 he1
    rcases he0 with ⟨rfl, rfl⟩
    have hsw : swx = swy := by
      funext j
      fin_cases j
      change swx 0 = swy 0
      have hne : (1 : Fin 2) - bx ≠ bx := by fin_cases bx <;> decide
      cases hx : swx 0 <;> cases hy : swy 0
      · rfl
      · simp [hx, hy, hne.symm] at he1
      · simp [hx, hy, hne] at he1
      · rfl
    subst hsw
    rfl
  · intro h
    simp [h]

/-- Exact one-step joint two-locus IBD from distinct founders in diploid WF:
`F_AB(1) = (r ^ 2 + (1 - r) ^ 2) / (2 * N)`. -/
theorem twoLocus_jointIbd_step1_founders {N : ℕ} (hN : 0 < N) (r : unitInterval)
    {x y : Fin (N * 2)} (hxy : x ≠ y) :
    (recombChain (A := Fin (N * 2)) hN (fun _ : Fin 1 => r)).expect
      (fun pop => jointAgreement pop ((x, x), (y, y))) (distinctFounders N) =
      ((r : ℝ) ^ 2 + (1 - (r : ℝ)) ^ 2) / (2 * (N : ℝ)) := by
  have hn : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hdual := (twoLocus_quad_duality (A := Fin (N * 2)) hN r).expectN_eq 1
    (distinctFounders N) ((x, x), (y, y))
  simp only [FinChain.expectN_one] at hdual
  rw [hdual, backwardQuadChain_expect]
  simp only [ancestralQuad]
  rw [genWeight_two_draws hN r hxy (fun dx dy =>
    jointAgreement (distinctFounders N)
      ((meiosisParent dx 0, meiosisParent dx 1), (meiosisParent dy 0, meiosisParent dy 1)))]
  have hagree (dx dy : Meiosis N 1) :
      jointAgreement (distinctFounders N)
        ((meiosisParent dx 0, meiosisParent dx 1), (meiosisParent dy 0, meiosisParent dy 1)) =
      if dx = dy then 1 else 0 := by
    simp [jointAgreement, distinctFounders, meiosisParent_two_eq_iff]
  simp_rw [hagree, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, ite_true]
  simp only [Fintype.sum_prod_type]
  have hmw (p : Fin N) (b : Fin 2) (sw : Fin 1 → Bool) :
      meiosisWeight (fun _ : Fin 1 => r) (p, b, sw) =
        (if sw 0 = true then (r : ℝ) else 1 - (r : ℝ)) / ((N * 2 : ℕ) : ℝ) := by
    have hsw1 : switchWeight (fun _ : Fin 1 => r) sw =
        if sw 0 = true then (r : ℝ) else 1 - (r : ℝ) := by
      rw [switchWeight, Fintype.prod_unique]
      rfl
    rw [meiosisWeight, hsw1]
  simp_rw [hmw]
  have hsw :
      (∑ sw : Fin 1 → Bool,
        ((if sw 0 = true then (r : ℝ) else 1 - (r : ℝ)) / ((N * 2 : ℕ) : ℝ)) *
        ((if sw 0 = true then (r : ℝ) else 1 - (r : ℝ)) / ((N * 2 : ℕ) : ℝ))) =
      ((r : ℝ) ^ 2 + (1 - (r : ℝ)) ^ 2) / ((N * 2 : ℕ) : ℝ) ^ 2 := by
    let e : (Fin 1 → Bool) ≃ Bool :=
      { toFun := fun sw => sw 0
        invFun := fun b _ => b
        left_inv := fun sw => by funext j; fin_cases j; rfl
        right_inv := fun _ => rfl }
    rw [← e.symm.sum_comp, Fintype.sum_bool]
    change (((if true = true then (r : ℝ) else 1 - (r : ℝ)) / ((N * 2 : ℕ) : ℝ)) *
        ((if true = true then (r : ℝ) else 1 - (r : ℝ)) / ((N * 2 : ℕ) : ℝ))) +
      (((if false = true then (r : ℝ) else 1 - (r : ℝ)) / ((N * 2 : ℕ) : ℝ)) *
        ((if false = true then (r : ℝ) else 1 - (r : ℝ)) / ((N * 2 : ℕ) : ℝ))) = _
    rw [ite_eq_left rfl, ite_eq_right Bool.false_ne_true]
    ring
  simp_rw [hsw, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  have h2N : (N : ℝ) * 2 ≠ 0 := mul_ne_zero hn two_ne_zero
  rw [show (N : ℝ) * (2 * (((r : ℝ) ^ 2 + (1 - (r : ℝ)) ^ 2) / ((N : ℝ) * 2) ^ 2)) =
      ((N : ℝ) * 2) * (((r : ℝ) ^ 2 + (1 - (r : ℝ)) ^ 2) / (((N : ℝ) * 2) * ((N : ℝ) * 2))) by
        ring,
    mul_div_assoc', mul_div_mul_left _ _ h2N, mul_comm (N : ℝ) 2]

/-- At free recombination `r = 1 / 2` with `2 ≤ N`, diploid joint IBD `F_AB(1) = 1 / (4 * N)`
strictly exceeds `F_A(1) ^ 2 = (1 / (2 * N)) ^ 2`, because both loci of a gamete come from the
same parent individual. -/
theorem twoLocus_jointIbd_free_recomb_gt_sq {N : ℕ} (hN : 2 ≤ N)
    {x y : Fin (N * 2)} (hxy : x ≠ y) :
    let r : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
    (1 / (2 * (N : ℝ))) ^ 2 <
      (recombChain (A := Fin (N * 2)) (by omega : 0 < N) (fun _ : Fin 1 => r)).expect
        (fun pop => jointAgreement pop ((x, x), (y, y))) (distinctFounders N) := by
  dsimp only
  let r : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
  rw [twoLocus_jointIbd_step1_founders (by omega : 0 < N) r hxy]
  have hNr : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hval : ((r : ℝ) ^ 2 + (1 - (r : ℝ)) ^ 2) / (2 * (N : ℝ)) = 1 / (4 * (N : ℝ)) := by
    dsimp [r]; ring
  rw [hval]
  have hpos : (0 : ℝ) < 4 * (N : ℝ) ^ 2 := by positivity
  rw [show (1 / (2 * (N : ℝ))) ^ 2 = 1 / (4 * (N : ℝ) ^ 2) by ring]
  rw [div_lt_div_iff₀ hpos (by positivity : (0 : ℝ) < 4 * (N : ℝ))]
  nlinarith

end TwoLocusJointIbd

end Rhone.MarkovChain.DiploidRecombinationIbd
