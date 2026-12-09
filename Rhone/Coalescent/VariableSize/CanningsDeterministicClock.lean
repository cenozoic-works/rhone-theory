/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.MoranBlockDuality
public import Rhone.Coalescent.CanningsBlockDuality
public import Rhone.Coalescent.Structured.IslandWrightFisherFactorialDuality

/-! # Deterministic-clock duality readings for Cannings models -/

@[expose] public section

namespace Rhone.Coalescent

open Finset Matrix MarkovChain

noncomputable def samplingFF (M : ℕ) (i n : Fin (M + 1)) : ℝ :=
  (((i : ℕ).descFactorial (n : ℕ) : ℕ) : ℝ) / ((M.descFactorial (n : ℕ) : ℕ) : ℝ)

theorem samplingFF_eq_hypergeomDual (M : ℕ) : samplingFF M = hypergeomDual M := by
  ext i n
  simp only [samplingFF, hypergeomDual, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
  exact mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))

theorem moran_M4_power_lhs :
    (moranChain 4 1 one_pos).expectN 1
        (fun j => (((j : ℕ) : ℝ) / (4 : ℕ)) ^ ((4 : Fin 5) : ℕ)) (1 : Fin 5) = 29 / 2048 := by
  rw [FinChain.expectN_one, FinChain.expect_apply]
  simp [Fin.sum_univ_succ, moranChain, CountKernel.toFinChain, moran_apply, moranRow, moranUp,
    moranDown]
  norm_num

theorem moran_M4_power_rhs :
    ∑ m : Fin 5, (moranBlockChain 4).stepN 1 (4 : Fin 5) m *
        (((1 : Fin 5) : ℕ) / ((4 : ℕ) : ℝ)) ^ (m : ℕ) = 13 / 1024 := by
  rw [FinChain.stepN_one]
  simp [Fin.sum_univ_succ, moranBlockChain_apply]
  norm_num

/-- Source: berestycki2009, Thm. 2.7, eq. (34), pp. 50–51. -/
theorem duality_pairs_moran_varying_n_factorial (R : ℕ → ℕ) (_hR : StrictMono R)
    (N t : ℕ) (i n : Fin (N + 1)) :
    (moranChain N 1 one_pos).expectN (R t)
        (fun j => (((j : ℕ).descFactorial n : ℕ) : ℝ) / ((N.descFactorial n : ℕ) : ℝ)) i =
      ∑ m, (moranBlockChain N).stepN (R t) n m *
        ((((i : ℕ).descFactorial m : ℕ) : ℝ) / ((N.descFactorial m : ℕ) : ℝ)) := by
  have h := (moran_blockCount_duality N).expectN_eq (R t) i n
  rw [FinChain.expectN_apply] at h
  have e : ∀ a b : Fin (N + 1), hypergeomDual N a b =
      (((a : ℕ).descFactorial b : ℕ) : ℝ) / ((N.descFactorial b : ℕ) : ℝ) := fun a b =>
    (congrFun (congrFun (samplingFF_eq_hypergeomDual N) a) b).symm
  simp only [e] at h
  rw [FinChain.expectN_apply]
  exact h

/-- Source: berestycki2009, Thm. 2.7, eq. (34), pp. 50–51. -/
theorem duality_pairs_moran_varying_n_not_power :
    ¬ ∀ (R : ℕ → ℕ), StrictMono R → ∀ (N t : ℕ) (i n : Fin (N + 1)),
      (moranChain N 1 one_pos).expectN (R t) (fun j => (((j : ℕ) : ℝ) / N) ^ (n : ℕ)) i =
        ∑ m, (moranBlockChain N).stepN (R t) n m * (((i : ℕ) : ℝ) / N) ^ (m : ℕ) := by
  intro h
  have h1 := h id strictMono_id 4 1 (1 : Fin 5) (4 : Fin 5)
  simp only [id] at h1
  rw [moran_M4_power_lhs, moran_M4_power_rhs] at h1
  norm_num at h1

/-- Source: mohle1999, Thm 1; etheridge2011, sec. 3.2. -/
theorem duality_pairs_cannings_varying_n_factorial {N : ℕ} {Ω : Type*} [Fintype Ω]
    (M : CanningsModel N Ω) (R : ℕ → ℕ) (_hR : StrictMono R) (t : ℕ) (i n : Fin (N + 1)) :
    M.countChain.expectN (R t)
        (fun j => (((j : ℕ).descFactorial n : ℕ) : ℝ) / ((N.descFactorial n : ℕ) : ℝ)) i =
      ∑ m, (canningsAncestralChain M).stepN (R t) n m *
        ((((i : ℕ).descFactorial m : ℕ) : ℝ) / ((N.descFactorial m : ℕ) : ℝ)) := by
  have h := (cannings_blockCount_duality M).expectN_eq (R t) i n
  rw [FinChain.expectN_apply, FinChain.expectN_apply] at h
  have e : ∀ a b : Fin (N + 1), canningsHypergeom N a b =
      (((a : ℕ).descFactorial b : ℕ) : ℝ) / ((N.descFactorial b : ℕ) : ℝ) := fun a b =>
    (congrFun (congrFun (samplingFF_eq_hypergeomDual N) a) b).symm
  simp only [e] at h
  rw [FinChain.expectN_apply]
  exact h

noncomputable def moranModel4 : CanningsModel 4 (Fin 4 × Fin 4) :=
  moranModel 4 (by norm_num)

theorem moranModel4_kernel_col (i : Fin 5) :
    moranModel4.countKernel i 4 = if i = 3 then 3 / 16 else if i = 4 then 1 else 0 := by
  fin_cases i <;>
  simp [moranModel4, CanningsModel.countKernel, moranModel, moranOffspring, Fintype.sum_prod_type,
    Fin.sum_univ_succ, Finset.sum_filter] <;> norm_num

theorem moranModel4_kernel_row (j : Fin 5) :
    moranModel4.countKernel 1 j =
      if j = 0 then 3 / 16 else if j = 1 then 5 / 8 else if j = 2 then 3 / 16 else 0 := by
  fin_cases j <;>
  simp [moranModel4, CanningsModel.countKernel, moranModel, moranOffspring, Fintype.sum_prod_type,
    Fin.sum_univ_succ, Finset.sum_filter] <;> norm_num

theorem moranModel4_ancestral_row :
    (canningsAncestralChain moranModel4).P 4 3 = 3 / 4 ∧
    (canningsAncestralChain moranModel4).P 4 4 = 1 / 4 ∧
    (canningsAncestralChain moranModel4).P 4 0 = 0 ∧
    (canningsAncestralChain moranModel4).P 4 1 = 0 ∧
    (canningsAncestralChain moranModel4).P 4 2 = 0 := by
  have hd := (cannings_blockCount_duality moranModel4).step
  have e : ∀ i : Fin 5, moranModel4.countKernel i 4 =
      ∑ m : Fin 5, canningsHypergeom 4 i m * (canningsAncestralChain moranModel4).P 4 m := by
    intro i
    have h := congrFun (congrFun hd i) 4
    rw [Matrix.mul_apply, Matrix.mul_apply] at h
    have hl : ∑ j : Fin 5, moranModel4.countChain.P i j * canningsHypergeom 4 j 4 =
        moranModel4.countKernel i 4 := by
      norm_num [Fin.sum_univ_succ, canningsHypergeom, CanningsModel.countChain_P, Nat.choose]
    rw [hl] at h
    rw [h]
    simp [Matrix.transpose_apply]
  have n0 := (canningsAncestralChain moranModel4).nonneg 4 0
  have n1 := (canningsAncestralChain moranModel4).nonneg 4 1
  have n2 := (canningsAncestralChain moranModel4).nonneg 4 2
  have n3 := (canningsAncestralChain moranModel4).nonneg 4 3
  have n4 := (canningsAncestralChain moranModel4).nonneg 4 4
  have e0 := e 0
  have e1 := e 1
  have e2 := e 2
  have e3 := e 3
  have e4 := e 4
  rw [moranModel4_kernel_col] at e0 e1 e2 e3 e4
  simp [Fin.sum_univ_succ, canningsHypergeom, Nat.choose] at e0 e1 e2 e3 e4
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> norm_num at e0 e1 e2 e3 e4 ⊢ <;> linarith

/-- Source: berestycki2009, Thm. 2.7, eq. (34), pp. 50–51. -/
theorem duality_pairs_cannings_varying_n_not_power :
    ¬ ∀ (N : ℕ) (Ω : Type) [Fintype Ω] (M : CanningsModel N Ω) (R : ℕ → ℕ), StrictMono R →
      ∀ (t : ℕ) (i n : Fin (N + 1)),
      M.countChain.expectN (R t) (fun j => (((j : ℕ) : ℝ) / N) ^ (n : ℕ)) i =
        ∑ m, (canningsAncestralChain M).stepN (R t) n m * (((i : ℕ) : ℝ) / N) ^ (m : ℕ) := by
  intro h
  have h1 := h 4 (Fin 4 × Fin 4) moranModel4 id strictMono_id 1 (1 : Fin 5) (4 : Fin 5)
  simp only [id] at h1
  rw [FinChain.expectN_one, FinChain.expect_apply, FinChain.stepN_one] at h1
  obtain ⟨a3, a4, a0, a1, a2⟩ := moranModel4_ancestral_row
  simp only [CanningsModel.countChain_P] at h1
  simp [Fin.sum_univ_succ, moranModel4_kernel_row, a0, a1, a2, a3, a4] at h1
  norm_num at h1

/-- Source: mohle1999, Thm 1; cannings1974, sec. 3. -/
theorem duality_pairs_cannings_varying_n_ew_heavy_tail (N : ℕ) (hN : 0 < N)
    (ψ : ℝ) (hψ0 : 0 ≤ ψ) (hψ1 : ψ ≤ 1) (R : ℕ → ℕ) (hR : StrictMono R)
    (t : ℕ) (i n : Fin (N + 1)) :
    (ewSweepMoranModel N hN ψ hψ0 hψ1).countChain.expectN (R t)
        (fun j => (((j : ℕ).descFactorial n : ℕ) : ℝ) / ((N.descFactorial n : ℕ) : ℝ)) i =
      ∑ m, (canningsAncestralChain (ewSweepMoranModel N hN ψ hψ0 hψ1)).stepN (R t) n m *
        ((((i : ℕ).descFactorial m : ℕ) : ℝ) / ((N.descFactorial m : ℕ) : ℝ)) :=
  duality_pairs_cannings_varying_n_factorial (ewSweepMoranModel N hN ψ hψ0 hψ1) R hR t i n

section VaryingCensus

open Polynomial

structure VaryingCanningsStep (N_curr N_next : ℕ) (Ω : Type*) [Fintype Ω] where
  w : Ω → ℝ
  ν : Ω → Fin N_curr → ℕ
  w_nonneg : ∀ ω, 0 ≤ w ω
  sum_w : ∑ ω, w ω = 1
  sum_ν : ∀ ω, ∑ i : Fin N_curr, ν ω i = N_next
  exchangeable : ∀ (σ : Equiv.Perm (Fin N_curr)) (f : (Fin N_curr → ℕ) → ℝ),
    ∑ ω, w ω * f (ν ω ∘ σ) = ∑ ω, w ω * f (ν ω)

namespace VaryingCanningsStep

variable {N_curr N_next : ℕ} {Ω : Type*} [Fintype Ω]

theorem sum_firstParents_lt (M : VaryingCanningsStep N_curr N_next Ω) (m : ℕ) (ω : Ω) :
    ∑ k ∈ firstParents N_curr m, M.ν ω k < N_next + 1 := by
  have h : (∑ k ∈ firstParents N_curr m, M.ν ω k) ≤ ∑ k : Fin N_curr, M.ν ω k :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.zero_le _
  have := M.sum_ν ω
  omega

noncomputable def countP (M : VaryingCanningsStep N_curr N_next Ω) :
    Matrix (Fin (N_curr + 1)) (Fin (N_next + 1)) ℝ :=
  fun i j => ∑ ω : Ω,
    if (∑ k ∈ firstParents N_curr i, M.ν ω k) = (j : ℕ) then M.w ω else 0

theorem countP_nonneg (M : VaryingCanningsStep N_curr N_next Ω)
    (i : Fin (N_curr + 1)) (j : Fin (N_next + 1)) : 0 ≤ M.countP i j := by
  refine sum_nonneg fun ω _ => ?_
  split_ifs
  · exact M.w_nonneg ω
  · exact le_rfl

theorem countP_mul_apply (M : VaryingCanningsStep N_curr N_next Ω)
    (f : Fin (N_next + 1) → ℝ) (i : Fin (N_curr + 1)) :
    ∑ j : Fin (N_next + 1), M.countP i j * f j =
      ∑ ω, M.w ω * f ⟨∑ k ∈ firstParents N_curr i, M.ν ω k, M.sum_firstParents_lt i ω⟩ := by
  classical
  simp only [countP, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun ω _ => ?_
  let j0 : Fin (N_next + 1) :=
    ⟨∑ k ∈ firstParents N_curr i, M.ν ω k, M.sum_firstParents_lt i ω⟩
  change (∑ j : Fin (N_next + 1), (if j0.val = j.val then M.w ω else 0) * f j) = M.w ω * f j0
  simp only [← Fin.ext_iff]
  simp [ite_mul]

theorem countP_row_sum (M : VaryingCanningsStep N_curr N_next Ω) (i : Fin (N_curr + 1)) :
    ∑ j : Fin (N_next + 1), M.countP i j = 1 := by
  have h := M.countP_mul_apply (fun _ => 1) i
  simpa only [mul_one, M.sum_w] using h

noncomputable def sampleHit (M : VaryingCanningsStep N_curr N_next Ω)
    (n : ℕ) (P : Finset (Fin N_curr)) : ℝ :=
  ∑ ω, M.w ω * (familyHit (M.ν ω) P n : ℝ)

theorem sampleHit_nonneg (M : VaryingCanningsStep N_curr N_next Ω)
    (n : ℕ) (P : Finset (Fin N_curr)) : 0 ≤ M.sampleHit n P :=
  sum_nonneg fun ω _ => mul_nonneg (M.w_nonneg ω) (Nat.cast_nonneg _)

theorem sampleHit_map (M : VaryingCanningsStep N_curr N_next Ω)
    (n : ℕ) (σ : Equiv.Perm (Fin N_curr)) (P : Finset (Fin N_curr)) :
    M.sampleHit n (P.map σ.toEmbedding) = M.sampleHit n P := by
  have h := M.exchangeable σ (fun v => (familyHit v P n : ℝ))
  unfold sampleHit
  rw [← h]
  refine sum_congr rfl fun ω _ => ?_
  change M.w ω * (familyHit (M.ν ω) (P.map σ.toEmbedding) n : ℝ) =
    M.w ω * (familyHit (fun k => M.ν ω (σ k)) P n : ℝ)
  rw [familyHit_perm (M.ν ω) σ P n]

theorem sampleHit_eq_of_card_eq (M : VaryingCanningsStep N_curr N_next Ω)
    (n : ℕ) {P Q : Finset (Fin N_curr)} (h : #P = #Q) :
    M.sampleHit n P = M.sampleHit n Q := by
  obtain ⟨σ, rfl⟩ := exists_perm_map_eq h
  exact (M.sampleHit_map n σ P).symm

theorem sampleHit_eq_firstParents (M : VaryingCanningsStep N_curr N_next Ω)
    (n : ℕ) (P : Finset (Fin N_curr)) :
    M.sampleHit n P = M.sampleHit n (firstParents N_curr #P) := by
  refine M.sampleHit_eq_of_card_eq n ?_
  rw [card_firstParents]
  simpa using card_le_univ P

theorem sum_powerset_sampleHit (M : VaryingCanningsStep N_curr N_next Ω)
    (n : ℕ) (I : Finset (Fin N_curr)) :
    ∑ P ∈ I.powerset, M.sampleHit n P =
      ∑ ω, M.w ω * ((∑ k ∈ I, M.ν ω k).choose n : ℝ) := by
  simp only [sampleHit]
  rw [sum_comm]
  refine sum_congr rfl fun ω _ => ?_
  rw [← mul_sum, ← sum_powerset_familyHit, Nat.cast_sum]

noncomputable def ancestralQ (M : VaryingCanningsStep N_curr N_next Ω) :
    Matrix (Fin (N_next + 1)) (Fin (N_curr + 1)) ℝ :=
  fun n m =>
    (∑ P ∈ powersetCard (m : ℕ) (univ : Finset (Fin N_curr)), M.sampleHit n P) /
      (N_next.choose n : ℝ)

theorem ancestralQ_nonneg (M : VaryingCanningsStep N_curr N_next Ω)
    (n : Fin (N_next + 1)) (m : Fin (N_curr + 1)) : 0 ≤ M.ancestralQ n m :=
  div_nonneg (sum_nonneg fun P _ => M.sampleHit_nonneg n P) (Nat.cast_nonneg _)

theorem ancestralQ_row_sum (M : VaryingCanningsStep N_curr N_next Ω) (n : Fin (N_next + 1)) :
    ∑ m : Fin (N_curr + 1), M.ancestralQ n m = 1 := by
  simp only [ancestralQ]
  rw [← sum_div, sum_fin_sum_powersetCard, M.sum_powerset_sampleHit]
  simp only [M.sum_ν, ← sum_mul, M.sum_w, one_mul]
  exact div_self (choose_pos_of_fin n).ne'

theorem ancestralQ_apply (M : VaryingCanningsStep N_curr N_next Ω)
    (n : Fin (N_next + 1)) (m : Fin (N_curr + 1)) :
    M.ancestralQ n m =
      (N_curr.choose m : ℝ) * M.sampleHit n (firstParents N_curr m) /
        (N_next.choose n : ℝ) := by
  change (∑ P ∈ powersetCard (m : ℕ) (univ : Finset (Fin N_curr)), M.sampleHit n P) / _ = _
  have h : ∀ P ∈ powersetCard (m : ℕ) (univ : Finset (Fin N_curr)),
      M.sampleHit n P = M.sampleHit n (firstParents N_curr m) := by
    intro P hP
    rw [M.sampleHit_eq_firstParents, (mem_powersetCard.1 hP).2]
  rw [sum_congr rfl h, sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Source: mohle1999, Thm 1; etheridge2011, sec. 3.2. -/
theorem step_duality (M : VaryingCanningsStep N_curr N_next Ω) :
    M.countP * canningsHypergeom N_next = canningsHypergeom N_curr * M.ancestralQ.transpose := by
  ext i n
  rw [Matrix.mul_apply, Matrix.mul_apply]
  have hL : ∑ j : Fin (N_next + 1), M.countP i j * canningsHypergeom N_next j n =
      (∑ P ∈ (firstParents N_curr i).powerset, M.sampleHit n P) / (N_next.choose n : ℝ) := by
    rw [M.countP_mul_apply, M.sum_powerset_sampleHit, sum_div]
    refine sum_congr rfl fun ω _ => ?_
    simp only [canningsHypergeom]
    ring
  have hR : ∑ m : Fin (N_curr + 1), canningsHypergeom N_curr i m * M.ancestralQᵀ m n =
      (∑ m : Fin (N_curr + 1),
        ((i : ℕ).choose m : ℝ) * M.sampleHit n (firstParents N_curr m)) /
        (N_next.choose n : ℝ) := by
    rw [sum_div]
    refine sum_congr rfl fun m _ => ?_
    rw [Matrix.transpose_apply, M.ancestralQ_apply, canningsHypergeom]
    have hNm := (choose_pos_of_fin m).ne'
    field_simp
  rw [hL, hR]
  congr 1
  have hcard : #(firstParents N_curr i) = (i : ℕ) := card_firstParents (Fin.is_le i)
  have h1 : ∑ P ∈ (firstParents N_curr i).powerset, M.sampleHit n P =
      ∑ P ∈ (firstParents N_curr i).powerset, M.sampleHit n (firstParents N_curr #P) :=
    sum_congr rfl fun P _ => M.sampleHit_eq_firstParents n P
  have h2 := sum_powerset_apply_card (fun m : ℕ => M.sampleHit n (firstParents N_curr m))
    (x := firstParents N_curr i)
  rw [h1, h2, hcard]
  simp only [nsmul_eq_mul]
  rw [Fin.sum_univ_eq_sum_range
    (fun m => ((i : ℕ).choose m : ℝ) * M.sampleHit n (firstParents N_curr m))]
  refine sum_subset (range_subset_range.2 (by have := Fin.is_le i; omega)) fun m _ hm' => ?_
  rw [mem_range] at hm'
  rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul]

end VaryingCanningsStep

abbrev CanningsCensusPath (N : ℕ → ℕ) (Ω : ℕ → Type*) [∀ t, Fintype (Ω t)] :=
  ∀ t, VaryingCanningsStep (N t) (N (t + 1)) (Ω t)

noncomputable def forwardProd {N : ℕ → ℕ} {Ω : ℕ → Type*} [∀ t, Fintype (Ω t)]
    (P : CanningsCensusPath N Ω) : ∀ t, Matrix (Fin (N 0 + 1)) (Fin (N t + 1)) ℝ
  | 0 => 1
  | t + 1 => forwardProd P t * (P t).countP

noncomputable def backwardProd {N : ℕ → ℕ} {Ω : ℕ → Type*} [∀ t, Fintype (Ω t)]
    (P : CanningsCensusPath N Ω) : ∀ t, Matrix (Fin (N t + 1)) (Fin (N 0 + 1)) ℝ
  | 0 => 1
  | t + 1 => (P t).ancestralQ * backwardProd P t

/-- Source: mohle1999, Thm 1; etheridge2011, sec. 3.2. -/
theorem varyingCensusCannings_block_duality {N : ℕ → ℕ} {Ω : ℕ → Type*} [∀ t, Fintype (Ω t)]
    (P : CanningsCensusPath N Ω) (t : ℕ) :
    forwardProd P t * canningsHypergeom (N t) =
      canningsHypergeom (N 0) * (backwardProd P t).transpose := by
  induction t with
  | zero => simp [forwardProd, backwardProd]
  | succ t ih =>
    simp only [forwardProd, backwardProd]
    rw [Matrix.mul_assoc, (P t).step_duality, ← Matrix.mul_assoc, ih, Matrix.mul_assoc,
      ← Matrix.transpose_mul]

theorem familyPoly_coeff_zero (a : ℕ) : (familyPoly a).coeff 0 = 0 := by
  simp [familyPoly, finsetSum_coeff]

theorem familyHit_eq_zero_of_lt {N : ℕ} (v : Fin N → ℕ) (P : Finset (Fin N)) :
    ∀ {n : ℕ}, n < #P → familyHit v P n = 0 := by
  classical
  induction P using Finset.induction_on with
  | empty => intro n hn; simp at hn
  | @insert a s ha ih =>
    intro n hn
    rw [card_insert_of_notMem ha] at hn
    unfold familyHit
    rw [prod_insert ha, Polynomial.coeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    have hsum : x.1 + x.2 = n := Finset.mem_antidiagonal.mp hx
    rcases Nat.eq_zero_or_pos x.1 with h0 | hpos
    · rw [h0, familyPoly_coeff_zero, zero_mul]
    · have hlt : x.2 < #s := by omega
      change (familyPoly (v a)).coeff x.1 * familyHit v s x.2 = 0
      rw [ih hlt, mul_zero]

theorem familyHit_empty_of_pos {N : ℕ} (v : Fin N → ℕ) {n : ℕ} (hn : 0 < n) :
    familyHit v ∅ n = 0 := by
  simp [familyHit, Polynomial.coeff_one, hn.ne']

theorem VaryingCanningsStep.ancestralQ_eq_zero_of_lt {N_curr N_next : ℕ} {Ω : Type*} [Fintype Ω]
    (M : VaryingCanningsStep N_curr N_next Ω) {n : Fin (N_next + 1)} {m : Fin (N_curr + 1)}
    (h : (n : ℕ) < (m : ℕ)) : M.ancestralQ n m = 0 := by
  simp only [VaryingCanningsStep.ancestralQ]
  rw [Finset.sum_eq_zero, zero_div]
  intro P hP
  have hcard : #P = (m : ℕ) := (mem_powersetCard.mp hP).2
  simp only [VaryingCanningsStep.sampleHit]
  refine Finset.sum_eq_zero fun ω _ => ?_
  rw [familyHit_eq_zero_of_lt (M.ν ω) P (hcard ▸ h), Nat.cast_zero, mul_zero]

theorem VaryingCanningsStep.ancestralQ_zero_of_pos {N_curr N_next : ℕ} {Ω : Type*} [Fintype Ω]
    (M : VaryingCanningsStep N_curr N_next Ω) {n : Fin (N_next + 1)} (hn : 0 < (n : ℕ)) :
    M.ancestralQ n ⟨0, Nat.zero_lt_succ _⟩ = 0 := by
  simp only [VaryingCanningsStep.ancestralQ]
  rw [Finset.sum_eq_zero, zero_div]
  intro P hP
  have hP0 : P = ∅ := card_eq_zero.mp (mem_powersetCard.mp hP).2
  subst hP0
  simp only [VaryingCanningsStep.sampleHit]
  refine Finset.sum_eq_zero fun ω _ => ?_
  rw [familyHit_empty_of_pos (M.ν ω) hn, Nat.cast_zero, mul_zero]

theorem backwardProd_eq_zero_of_lt {N : ℕ → ℕ} {Ω : ℕ → Type*} [∀ t, Fintype (Ω t)]
    (P : CanningsCensusPath N Ω) : ∀ (t : ℕ) {n : Fin (N t + 1)} {m : Fin (N 0 + 1)},
    (n : ℕ) < (m : ℕ) → backwardProd P t n m = 0
  | 0, n, m, h => by
    simp only [backwardProd, Matrix.one_apply]
    have hne : n ≠ m := fun heq => by omega
    simp [hne]
  | t + 1, n, m, h => by
    simp only [backwardProd, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    rcases lt_or_ge (n : ℕ) (k : ℕ) with hnk | hkn
    · rw [(P t).ancestralQ_eq_zero_of_lt hnk, zero_mul]
    · rw [backwardProd_eq_zero_of_lt P t (by omega : (k : ℕ) < (m : ℕ)), mul_zero]

noncomputable def pairCoalProb {N_curr N_next : ℕ} {Ω : Type*} [Fintype Ω]
    (M : VaryingCanningsStep N_curr N_next Ω) : ℝ :=
  if h : 1 ≤ N_curr ∧ 2 ≤ N_next then
    M.ancestralQ ⟨2, by omega⟩ ⟨1, by omega⟩
  else 0

theorem pairCoalProb_eq {N_curr N_next : ℕ} {Ω : Type*} [Fintype Ω]
    (M : VaryingCanningsStep N_curr N_next Ω) (hcurr : 1 ≤ N_curr) (hnext : 2 ≤ N_next) :
    pairCoalProb M = M.ancestralQ ⟨2, by omega⟩ ⟨1, by omega⟩ := by
  simp [pairCoalProb, hcurr, hnext]

theorem VaryingCanningsStep.ancestralQ_two_two {N_curr N_next : ℕ} {Ω : Type*} [Fintype Ω]
    (M : VaryingCanningsStep N_curr N_next Ω) (hcurr : 2 ≤ N_curr) (hnext : 2 ≤ N_next) :
    M.ancestralQ ⟨2, by omega⟩ ⟨2, by omega⟩ = 1 - pairCoalProb M := by
  have hsum := M.ancestralQ_row_sum ⟨2, by omega⟩
  let m1 : Fin (N_curr + 1) := ⟨1, by omega⟩
  let m2 : Fin (N_curr + 1) := ⟨2, by omega⟩
  have h12 : m1 ≠ m2 := by simp [m1, m2]
  have hrest : ∀ m : Fin (N_curr + 1), m ∉ ({m1, m2} : Finset (Fin (N_curr + 1))) →
      M.ancestralQ ⟨2, by omega⟩ m = 0 := by
    intro m hm
    simp only [mem_insert, mem_singleton, not_or] at hm
    rcases Nat.eq_zero_or_pos (m : ℕ) with h0 | hpos
    · have hm0 : m = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext h0
      rw [hm0]
      exact M.ancestralQ_zero_of_pos Nat.zero_lt_two
    · have hgt : 2 < (m : ℕ) := by
        have h1 : (m : ℕ) ≠ 1 := fun h => hm.1 (Fin.ext h)
        have h2 : (m : ℕ) ≠ 2 := fun h => hm.2 (Fin.ext h)
        omega
      exact M.ancestralQ_eq_zero_of_lt hgt
  rw [← Finset.sum_subset (subset_univ ({m1, m2} : Finset _)) (fun m _ hm => hrest m hm),
    Finset.sum_pair h12] at hsum
  rw [pairCoalProb_eq M (by omega) hnext]
  linarith

/-- Source: mohle1999, Thm 1; etheridge2011, sec. 3.2. -/
theorem varyingCensusCannings_pair_survival_prod {N : ℕ → ℕ} {Ω : ℕ → Type*} [∀ t, Fintype (Ω t)]
    (P : CanningsCensusPath N Ω) (t : ℕ) (hN : ∀ s ≤ t, 2 ≤ N s) :
    backwardProd P t ⟨2, by have := hN t le_rfl; omega⟩
        ⟨2, by have := hN 0 (Nat.zero_le t); omega⟩ =
      ∏ s ∈ Finset.range t, (1 - pairCoalProb (P s)) := by
  induction t with
  | zero => simp [backwardProd]
  | succ t ih =>
    have hNt : ∀ s ≤ t, 2 ≤ N s := fun s hs => hN s (Nat.le_succ_of_le hs)
    have h2t : 2 ≤ N t := hN t (Nat.le_succ t)
    have h2s : 2 ≤ N (t + 1) := hN (t + 1) le_rfl
    have h20 : 2 ≤ N 0 := hN 0 (Nat.zero_le _)
    rw [Finset.prod_range_succ, ← ih hNt]
    simp only [backwardProd, Matrix.mul_apply]
    let k2 : Fin (N t + 1) := ⟨2, by omega⟩
    rw [Finset.sum_eq_single k2]
    · rw [(P t).ancestralQ_two_two h2t h2s, mul_comm]
    · intro k _ hk
      rcases lt_or_gt_of_ne (fun heq : (k : ℕ) = 2 => hk (Fin.ext heq)) with hlt | hgt
      · rw [backwardProd_eq_zero_of_lt P t hlt, mul_zero]
      · rw [(P t).ancestralQ_eq_zero_of_lt hgt, zero_mul]
    · intro hmem; exact absurd (mem_univ k2) hmem

noncomputable def wfVaryingStep (N_curr N_next : ℕ) (hcurr : 0 < N_curr) :
    VaryingCanningsStep N_curr N_next (Fin N_next → Fin N_curr) where
  w := fun _ => 1 / (N_curr : ℝ) ^ N_next
  ν := fun ω i => #(univ.filter fun c : Fin N_next => ω c = i)
  w_nonneg _ := div_nonneg zero_le_one (pow_nonneg (Nat.cast_nonneg _) _)
  sum_w := by
    have hN : (N_curr : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hcurr.ne'
    simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    exact mul_one_div_cancel (pow_ne_zero N_next hN)
  sum_ν ω := by
    have h := Finset.card_eq_sum_card_fiberwise
      (f := ω) (s := (univ : Finset (Fin N_next))) (t := (univ : Finset (Fin N_curr)))
      (fun c _ => mem_univ (ω c))
    simpa only [card_univ, Fintype.card_fin] using h.symm
  exchangeable σ f := by
    refine Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl (Fin N_next)) σ.symm) _ _ fun ω => ?_
    refine congrArg (fun g => (1 / (N_curr : ℝ) ^ N_next) * f g) (funext fun i => ?_)
    simp only [Function.comp_apply, Equiv.arrowCongr_apply, Equiv.refl_symm, Equiv.refl_apply,
      Equiv.symm_apply_eq]

theorem familyHit_singleton_two {N : ℕ} (v : Fin N → ℕ) (i : Fin N) :
    familyHit v {i} 2 = (v i).choose 2 := by
  have h := congrArg (fun p : ℕ[X] => p.coeff 2) (X_add_one_pow_eq (v i))
  simp only [coeff_X_add_one_pow, Polynomial.coeff_add, Polynomial.coeff_one,
    show (2 : ℕ) ≠ 0 by decide, ↓reduceIte, zero_add] at h
  simpa only [familyHit, prod_singleton, Nat.cast_id] using h.symm

theorem pairCoalProb_wfVaryingStep (N_curr N_next : ℕ) (hcurr : 1 ≤ N_curr) (hnext : 2 ≤ N_next) :
    pairCoalProb (wfVaryingStep N_curr N_next (by omega)) = 1 / (N_curr : ℝ) := by
  let M := wfVaryingStep N_curr N_next (by omega)
  let p0 : Fin N_curr := ⟨0, by omega⟩
  have hfp : firstParents N_curr 1 = {p0} := by
    ext k
    simp only [firstParents, mem_filter, mem_univ, true_and, mem_singleton, Fin.ext_iff, p0]
    omega
  rw [pairCoalProb_eq M hcurr hnext, M.ancestralQ_apply, hfp]
  have hhit : ∀ ω : Fin N_next → Fin N_curr,
      familyHit (M.ν ω) {p0} 2 =
        ∑ S ∈ powersetCard 2 (univ : Finset (Fin N_next)),
          if ∀ c ∈ S, ω c = p0 then 1 else 0 := by
    intro ω
    rw [familyHit_singleton_two]
    change (#(univ.filter fun c : Fin N_next => ω c = p0)).choose 2 = _
    rw [← card_powersetCard, Finset.sum_boole, Nat.cast_id]
    congr 1
    ext S
    simp only [mem_powersetCard, mem_filter, mem_univ, true_and, subset_iff]
    tauto
  have hcardS : ∀ S ∈ powersetCard 2 (univ : Finset (Fin N_next)),
      #(univ.filter fun ω : Fin N_next → Fin N_curr => ∀ c ∈ S, ω c = p0) =
        N_curr ^ (N_next - 2) := by
    intro S hS
    have hScard : #S = 2 := (mem_powersetCard.mp hS).2
    let e : {ω : Fin N_next → Fin N_curr // ∀ c ∈ S, ω c = p0} ≃
        ({c : Fin N_next // c ∉ S} → Fin N_curr) :=
      { toFun := fun ω c => ω.1 c.1
        invFun := fun g => ⟨fun c => if hc : c ∈ S then p0 else g ⟨c, hc⟩,
          fun c hc => by simp [hc]⟩
        left_inv := fun ω => Subtype.ext (funext fun c => by
          by_cases hc : c ∈ S
          · simp [hc, ω.2 c hc]
          · simp [hc])
        right_inv := fun g => funext fun c => by simp [c.2] }
    rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hScard]
  have hsum : M.sampleHit 2 {p0} =
      (N_next.choose 2 : ℝ) * (N_curr : ℝ) ^ (N_next - 2) / (N_curr : ℝ) ^ N_next := by
    simp only [VaryingCanningsStep.sampleHit, hhit, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
      Nat.cast_zero]
    change ∑ ω : Fin N_next → Fin N_curr,
      (1 / (N_curr : ℝ) ^ N_next) *
        ∑ S ∈ powersetCard 2 (univ : Finset (Fin N_next)),
          (if ∀ c ∈ S, ω c = p0 then (1 : ℝ) else 0) = _
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hinner : ∑ S ∈ powersetCard 2 (univ : Finset (Fin N_next)),
        ∑ ω : Fin N_next → Fin N_curr, (if ∀ c ∈ S, ω c = p0 then (1 : ℝ) else 0) =
        (N_next.choose 2 : ℝ) * (N_curr : ℝ) ^ (N_next - 2) := by
      have hterm : ∀ S ∈ powersetCard 2 (univ : Finset (Fin N_next)),
          ∑ ω : Fin N_next → Fin N_curr, (if ∀ c ∈ S, ω c = p0 then (1 : ℝ) else 0) =
            (N_curr : ℝ) ^ (N_next - 2) := by
        intro S hS
        rw [Finset.sum_boole]
        exact_mod_cast hcardS S hS
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_powersetCard, card_univ,
        Fintype.card_fin, nsmul_eq_mul]
    rw [hinner]
    ring
  rw [hsum]
  have hNc : (N_curr : ℝ) ≠ 0 := by exact_mod_cast (by omega : N_curr ≠ 0)
  have hCh : (N_next.choose 2 : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hnext).ne'
  have hpow : (N_curr : ℝ) ^ N_next = (N_curr : ℝ) ^ (N_next - 2) * (N_curr : ℝ) ^ 2 := by
    rw [← pow_add, Nat.sub_add_cancel hnext]
  simp only [Nat.choose_one_right]
  rw [hpow]
  field_simp

def bottleneckN : ℕ → ℕ
  | 0 => 4
  | 1 => 2
  | _ => 4

theorem bottleneckN_pos (t : ℕ) : 0 < bottleneckN t := by
  rcases t with _ | _ | t <;> simp [bottleneckN]

noncomputable def bottleneckPath :
    CanningsCensusPath bottleneckN (fun t => Fin (bottleneckN (t + 1)) → Fin (bottleneckN t)) :=
  fun t => wfVaryingStep (bottleneckN t) (bottleneckN (t + 1)) (bottleneckN_pos t)

/-- Source: mohle1999, Thm 1; etheridge2011, sec. 3.2. -/
theorem varyingCensusCannings_bottleneck_witness :
    bottleneckN 0 ≠ bottleneckN 1 ∧
    pairCoalProb (bottleneckPath 0) = 1 / 4 ∧
    pairCoalProb (bottleneckPath 1) = 1 / 2 ∧
    pairCoalProb (bottleneckPath 0) ≠ pairCoalProb (bottleneckPath 1) ∧
    backwardProd bottleneckPath 2 ⟨2, by decide⟩ ⟨2, by decide⟩ = 3 / 8 ∧
    forwardProd bottleneckPath 2 * canningsHypergeom (bottleneckN 2) =
      canningsHypergeom (bottleneckN 0) * (backwardProd bottleneckPath 2).transpose := by
  have hp0 : pairCoalProb (bottleneckPath 0) = 1 / 4 :=
    (pairCoalProb_wfVaryingStep (bottleneckN 0) (bottleneckN 1) (by decide) (by decide)).trans
      (by norm_num [bottleneckN])
  have hp1 : pairCoalProb (bottleneckPath 1) = 1 / 2 :=
    (pairCoalProb_wfVaryingStep (bottleneckN 1) (bottleneckN 2) (by decide) (by decide)).trans
      (by norm_num [bottleneckN])
  have hsurv := varyingCensusCannings_pair_survival_prod bottleneckPath 2 (fun s hs => by
    interval_cases s <;> decide)
  rw [Finset.prod_range_succ, Finset.prod_range_one, hp0, hp1] at hsurv
  refine ⟨by decide, hp0, hp1, by rw [hp0, hp1]; norm_num, ?_,
    varyingCensusCannings_block_duality bottleneckPath 2⟩
  simpa using hsurv.trans (by norm_num)

end VaryingCensus

end Rhone.Coalescent
