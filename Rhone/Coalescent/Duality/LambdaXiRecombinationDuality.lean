/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Diffusion.WeakSelectionGenerator
public import Rhone.Coalescent.LambdaPartitionChain
public import Rhone.Coalescent.Xi.BlockCountTreeMoments
public import Rhone.Coalescent.Xi.MoranBridge
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

/-!
# Multi-locus ARG generator duality at the Kingman parameter of Λ- and Ξ-coalescents

Recombination and multilocus duality for Λ- and Ξ-Fleming–Viot processes:
1. Exact polynomial generator identity in `MvPolynomial (Fin L → Bool) ℝ` for arbitrary locus
   count `L` (`L = 2` for two-locus recombination, arbitrary `L ≥ 2` including `L = 3` for
   multilocus), arbitrary number of lineages `n`, arbitrary linear forms `u_k = ∑_h c^k_h X_h`,
   arbitrary pair rate `c0`, breakpoint recombination rates `ρ_b` (split rate `ρ_b / 2`), and
   locus-wise mutation rate matrices `B_s`.
2. Explicit specializations tying `c0 = 1` to `Λ = Measure.dirac 0` (`lambdaRate (dirac 0) 2 2 = 1`
   and `(lambdaPartitionChain (Fin n) (dirac 0)).Q = (partitionChain (Fin n)).Q`) and
   `Ξ = Measure.dirac kingmanMass` (`(xiBlockChain (dirac kingmanMass) 2).rate (Fin.last 2) = 1`
   and `(xiPartitionChain (dirac kingmanMass)).Q = (partitionChain (Fin n)).Q`).
3. Time-doubled `c0 = 2` normalization matching `Rhone.Diffusion.twoLocusGenerator`
   and formal refutation of dual split rate `ρ` against the rate-1 generator.

Source: jenkins_song2012, sec. 3.1, eq. (3.1), p. 9. -/

@[expose] public section

noncomputable section

namespace Rhone.Coalescent

open Finset MvPolynomial MeasureTheory Rhone.Diffusion
open Rhone.Coalescent.ExchangeablePartition Rhone.Coalescent.MohleSagitov.XiExpansion

/-- Binary `L`-locus haplotype space `{0, 1}^L`. -/
abbrev Hap (L : ℕ) := Fin L → Bool

/-- Marginal haplotype frequency polynomial over loci `≤ b`. -/
def leftMarg (L : ℕ) (b : Fin (L - 1)) (h : Hap L) : MvPolynomial (Hap L) ℝ :=
  ∑ g ∈ univ.filter (fun g : Hap L => ∀ s : Fin L, s.val ≤ b.val → g s = h s), X g

/-- Marginal haplotype frequency polynomial over loci `> b`. -/
def rightMarg (L : ℕ) (b : Fin (L - 1)) (h : Hap L) : MvPolynomial (Hap L) ℝ :=
  ∑ g ∈ univ.filter (fun g : Hap L => ∀ s : Fin L, b.val < s.val → g s = h s), X g

/-- Linear form `∑_h c_h X_h` in the `2^L` haplotype frequency indeterminates. -/
def hapLinForm {L : ℕ} (c : Hap L → ℝ) : MvPolynomial (Hap L) ℝ :=
  ∑ h : Hap L, C (c h) * X h

/-- Product of `n` haplotype linear forms `∏_k (∑_h c^k_h X_h)`. -/
def prodHapLinForm {L n : ℕ} (cs : Fin n → Hap L → ℝ) : MvPolynomial (Hap L) ℝ :=
  ∏ k : Fin n, hapLinForm (cs k)

/-- Forward `L`-locus diffusion generator with Kingman coalescence `c0`, recombination rates `ρ`
(split rate `ρ b / 2` per breakpoint `b`), and locus mutation matrices `B`. -/
def multiLocusARGForwardGen (L : ℕ) (c0 : ℝ) (ρ : Fin (L - 1) → ℝ)
    (B : Fin L → Bool → Bool → ℝ) (f : MvPolynomial (Hap L) ℝ) : MvPolynomial (Hap L) ℝ :=
  (C (c0 / 2) * ∑ h : Hap L, ∑ h' : Hap L,
      X h * (C (if h = h' then (1 : ℝ) else 0) - X h') * pderiv h (pderiv h' f)) +
    (∑ h : Hap L, (∑ b : Fin (L - 1),
      C (-(ρ b / 2)) * (X h - leftMarg L b h * rightMarg L b h)) * pderiv h f) +
    (∑ h : Hap L, (∑ s : Fin L, ∑ a : Bool,
      C (B s a (h s)) * X (Function.update h s a)) * pderiv h f)

/-- Dual `L`-locus ARG generator acting on a product of `n` linear forms `cs`. -/
def multiLocusARGDualGen (L : ℕ) (c0 : ℝ) (ρ : Fin (L - 1) → ℝ)
    (B : Fin L → Bool → Bool → ℝ) (n : ℕ) (cs : Fin n → Hap L → ℝ) : MvPolynomial (Hap L) ℝ :=
  (C c0 * ∑ k : Fin n, ∑ l ∈ univ.filter (fun l : Fin n => k < l),
      (hapLinForm (fun h => cs k h * cs l h) - hapLinForm (cs k) * hapLinForm (cs l)) *
        ∏ i ∈ (univ.erase k).erase l, hapLinForm (cs i)) +
    (∑ k : Fin n, (∑ b : Fin (L - 1),
      C (ρ b / 2) * ((∑ h : Hap L, C (cs k h) * (leftMarg L b h * rightMarg L b h)) -
        hapLinForm (cs k))) * ∏ i ∈ univ.erase k, hapLinForm (cs i)) +
    (∑ k : Fin n,
      hapLinForm (fun h => ∑ s : Fin L, ∑ a : Bool, B s (h s) a * cs k (Function.update h s a)) *
        ∏ i ∈ univ.erase k, hapLinForm (cs i))

private theorem pderiv_hapLinForm {L : ℕ} (c : Hap L → ℝ) (h : Hap L) :
    pderiv h (hapLinForm c) = C (c h) := by
  unfold hapLinForm
  rw [map_sum, Finset.sum_eq_single h]
  · rw [pderiv_C_mul, pderiv_X_self, mul_one]
  · intro g _ hgh
    rw [pderiv_C_mul, pderiv_X, Pi.single_eq_of_ne hgh, mul_zero]
  · intro habs; exact absurd (mem_univ h) habs

private theorem pderiv_prodHapLinForm {L n : ℕ} (cs : Fin n → Hap L → ℝ) (h : Hap L) :
    pderiv h (prodHapLinForm cs) =
      ∑ k : Fin n, C (cs k h) * ∏ i ∈ univ.erase k, hapLinForm (cs i) := by
  unfold prodHapLinForm
  rw [derivation_prod]
  refine sum_congr rfl fun k _ => ?_
  rw [pderiv_hapLinForm]

private theorem pderiv_pderiv_prodHapLinForm {L n : ℕ} (cs : Fin n → Hap L → ℝ)
    (h h' : Hap L) :
    pderiv h (pderiv h' (prodHapLinForm cs)) =
      ∑ k : Fin n, ∑ l ∈ univ.erase k,
        C (cs k h' * cs l h) * ∏ i ∈ (univ.erase k).erase l, hapLinForm (cs i) := by
  rw [pderiv_prodHapLinForm, map_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [pderiv_C_mul, derivation_prod, mul_sum]
  refine sum_congr rfl fun l _ => ?_
  rw [pderiv_hapLinForm, map_mul]
  ring

private theorem arg_coal_part {L n : ℕ} (c0 : ℝ) (cs : Fin n → Hap L → ℝ) :
    C (c0 / 2) * (∑ h : Hap L, ∑ h' : Hap L,
        X h * (C (if h = h' then (1 : ℝ) else 0) - X h') *
          pderiv h (pderiv h' (prodHapLinForm cs))) =
      C c0 * ∑ k : Fin n, ∑ l ∈ univ.filter (fun l : Fin n => k < l),
        (hapLinForm (fun h => cs k h * cs l h) - hapLinForm (cs k) * hapLinForm (cs l)) *
          ∏ i ∈ (univ.erase k).erase l, hapLinForm (cs i) := by
  simp_rw [pderiv_pderiv_prodHapLinForm]
  have hdist :
      (∑ h : Hap L, ∑ h' : Hap L, X h * (C (if h = h' then (1 : ℝ) else 0) - X h') *
        ∑ k : Fin n, ∑ l ∈ univ.erase k,
          C (cs k h' * cs l h) * ∏ i ∈ (univ.erase k).erase l, hapLinForm (cs i)) =
      ∑ h : Hap L, ∑ h' : Hap L, ∑ k : Fin n, ∑ l ∈ univ.erase k,
        X h * (C (if h = h' then (1 : ℝ) else 0) - X h') *
          (C (cs k h' * cs l h) * ∏ i ∈ (univ.erase k).erase l, hapLinForm (cs i)) := by
    simp_rw [mul_sum]
  have hswap :
      (∑ h : Hap L, ∑ h' : Hap L, ∑ k : Fin n, ∑ l ∈ univ.erase k,
        X h * (C (if h = h' then (1 : ℝ) else 0) - X h') *
          (C (cs k h' * cs l h) * ∏ i ∈ (univ.erase k).erase l, hapLinForm (cs i))) =
      ∑ k : Fin n, ∑ l ∈ univ.erase k,
        (∑ h : Hap L, ∑ h' : Hap L, X h * (C (if h = h' then (1 : ℝ) else 0) - X h') *
          C (cs k h' * cs l h)) * ∏ i ∈ (univ.erase k).erase l, hapLinForm (cs i) := by
    trans ∑ h' : Hap L, ∑ k : Fin n, ∑ l ∈ univ.erase k, ∑ h : Hap L,
      X h * (C (if h = h' then (1 : ℝ) else 0) - X h') *
        (C (cs k h' * cs l h) * ∏ i ∈ (univ.erase k).erase l, hapLinForm (cs i))
    · rw [Finset.sum_comm]
      refine sum_congr rfl fun h' _ => ?_
      rw [Finset.sum_comm]
      refine sum_congr rfl fun k _ => Finset.sum_comm
    · rw [Finset.sum_comm]
      refine sum_congr rfl fun k _ => ?_
      rw [Finset.sum_comm]
      refine sum_congr rfl fun l _ => ?_
      rw [Finset.sum_comm, sum_mul]
      refine sum_congr rfl fun h _ => ?_
      rw [sum_mul]
      refine sum_congr rfl fun h' _ => by ring
  rw [hdist, hswap]
  have hpair : ∀ k l : Fin n,
      (∑ h : Hap L, ∑ h' : Hap L,
        X h * (C (if h = h' then (1 : ℝ) else 0) - X h') * C (cs k h' * cs l h)) =
      hapLinForm (fun h => cs k h * cs l h) - hapLinForm (cs k) * hapLinForm (cs l) := by
    intro k l
    have hsplit : ∀ h h' : Hap L,
        X h * (C (if h = h' then (1 : ℝ) else 0) - X h') * C (cs k h' * cs l h) =
          (if h = h' then C (cs k h * cs l h) * X h else 0) -
            (C (cs k h') * X h') * (C (cs l h) * X h) := by
      intro h h'
      by_cases hh : h = h'
      · subst hh
        simp only [ite_true, map_one, map_mul]
        ring
      · simp only [hh, ite_false, map_zero, zero_sub, map_mul]
        ring
    simp_rw [hsplit, sum_sub_distrib]
    congr 1
    · unfold hapLinForm
      refine sum_congr rfl fun h _ => ?_
      rw [Finset.sum_ite_eq]
      simp
    · unfold hapLinForm
      rw [mul_sum]
      refine sum_congr rfl fun h _ => ?_
      rw [sum_mul]
  simp_rw [hpair]
  let F (k l : Fin n) : MvPolynomial (Hap L) ℝ :=
    (hapLinForm (fun h => cs k h * cs l h) - hapLinForm (cs k) * hapLinForm (cs l)) *
      ∏ i ∈ (univ.erase k).erase l, hapLinForm (cs i)
  have hFsym : ∀ k l : Fin n, F k l = F l k := fun k l => by
    unfold F
    rw [Finset.erase_right_comm]
    congr 1
    have hlin : hapLinForm (fun h => cs k h * cs l h) = hapLinForm (fun h => cs l h * cs k h) := by
      unfold hapLinForm
      refine sum_congr rfl fun h _ => by dsimp only; rw [mul_comm (cs k h)]
    rw [hlin, mul_comm (hapLinForm (cs k))]
  have hsym : ∑ k : Fin n, ∑ l ∈ univ.erase k, F k l =
      2 * ∑ k : Fin n, ∑ l ∈ univ.filter (fun l : Fin n => k < l), F k l := by
    have hsplit : ∀ k : Fin n,
        ∑ l ∈ univ.erase k, F k l =
          (∑ l ∈ univ.filter (fun l : Fin n => k < l), F k l) +
          (∑ l ∈ univ.filter (fun l : Fin n => l < k), F k l) := by
      intro k
      rw [← sum_union]
      · refine sum_congr ?_ fun _ _ => rfl
        ext l
        simp only [mem_erase, mem_univ, and_true, mem_union, mem_filter, true_and]
        rw [ne_comm]
        exact ne_iff_lt_or_gt
      · rw [disjoint_left]
        intro l h1 h2
        exact lt_asymm (mem_filter.mp h1).2 (mem_filter.mp h2).2
    simp_rw [hsplit, sum_add_distrib]
    have h2 : (∑ k : Fin n, ∑ l ∈ univ.filter (fun l : Fin n => l < k), F k l) =
        ∑ k : Fin n, ∑ l ∈ univ.filter (fun l : Fin n => k < l), F k l := by
      simp_rw [sum_filter]
      rw [Finset.sum_comm]
      refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
      split_ifs
      · exact hFsym l k
      · rfl
    rw [h2, two_mul]
  change C (c0 / 2) * ∑ k : Fin n, ∑ l ∈ univ.erase k, F k l =
    C c0 * ∑ k : Fin n, ∑ l ∈ univ.filter (fun l : Fin n => k < l), F k l
  rw [hsym, ← mul_assoc]
  have hc : C (c0 / 2) * (2 : MvPolynomial (Hap L) ℝ) = C c0 := by
    rw [show (2 : MvPolynomial (Hap L) ℝ) = C (2 : ℝ) from (map_ofNat C 2).symm, ← map_mul]
    congr 1
    ring
  rw [hc]

private theorem arg_recomb_part {L n : ℕ} (ρ : Fin (L - 1) → ℝ) (cs : Fin n → Hap L → ℝ) :
    (∑ h : Hap L, (∑ b : Fin (L - 1),
        C (-(ρ b / 2)) * (X h - leftMarg L b h * rightMarg L b h)) *
          pderiv h (prodHapLinForm cs)) =
      ∑ k : Fin n, (∑ b : Fin (L - 1),
        C (ρ b / 2) * ((∑ h : Hap L, C (cs k h) * (leftMarg L b h * rightMarg L b h)) -
          hapLinForm (cs k))) * ∏ i ∈ univ.erase k, hapLinForm (cs i) := by
  simp_rw [pderiv_prodHapLinForm, mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_mul]
  trans ∑ b : Fin (L - 1),
      (∑ h : Hap L, C (-(ρ b / 2)) * (X h - leftMarg L b h * rightMarg L b h) * C (cs k h)) *
        ∏ i ∈ univ.erase k, hapLinForm (cs i)
  · simp_rw [sum_mul]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun b _ => sum_congr rfl fun h _ => by ring
  · refine sum_congr rfl fun b _ => ?_
    congr 1
    unfold hapLinForm
    rw [mul_sub, mul_sum, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun h _ => ?_
    rw [map_neg]
    ring

private theorem arg_mut_part {L n : ℕ} (B : Fin L → Bool → Bool → ℝ) (cs : Fin n → Hap L → ℝ) :
    (∑ h : Hap L, (∑ s : Fin L, ∑ a : Bool,
        C (B s a (h s)) * X (Function.update h s a)) * pderiv h (prodHapLinForm cs)) =
      ∑ k : Fin n,
        hapLinForm (fun h => ∑ s : Fin L, ∑ a : Bool,
          B s (h s) a * cs k (Function.update h s a)) *
          ∏ i ∈ univ.erase k, hapLinForm (cs i) := by
  simp_rw [pderiv_prodHapLinForm, mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun k _ => ?_
  have hpull :
      (∑ h : Hap L, (∑ s : Fin L, ∑ a : Bool, C (B s a (h s)) * X (Function.update h s a)) *
        (C (cs k h) * ∏ i ∈ univ.erase k, hapLinForm (cs i))) =
      (∑ s : Fin L, ∑ h : Hap L, ∑ a : Bool,
        C (B s a (h s) * cs k h) * X (Function.update h s a)) *
        ∏ i ∈ univ.erase k, hapLinForm (cs i) := by
    simp_rw [sum_mul]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun s _ => sum_congr rfl fun h _ => sum_congr rfl fun a _ => ?_
    rw [map_mul]
    ring
  rw [hpull]
  congr 1
  unfold hapLinForm
  simp_rw [map_sum, sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  refine Finset.sum_nbij'
    (fun p : Hap L × Bool => (Function.update p.1 s p.2, p.1 s))
    (fun p : Hap L × Bool => (Function.update p.1 s p.2, p.1 s))
    (fun _ _ => mem_univ _) (fun _ _ => mem_univ _) ?_ ?_ ?_
  · rintro ⟨h, a⟩ _; apply Prod.ext <;> simp
  · rintro ⟨h, a⟩ _; apply Prod.ext <;> simp
  · rintro ⟨h, a⟩ _
    simp only [Function.update_self, Function.update_idem, Function.update_eq_self]

/-- General `L`-locus ARG generator duality on arbitrary products of linear forms.
Source: jenkins_song2012, sec. 3.1, eq. (3.1), p. 9. -/
theorem multiLocusARG_generator_duality (L : ℕ) (c0 : ℝ) (ρ : Fin (L - 1) → ℝ)
    (B : Fin L → Bool → Bool → ℝ) (n : ℕ) (cs : Fin n → Hap L → ℝ) :
    multiLocusARGForwardGen L c0 ρ B (prodHapLinForm cs) =
      multiLocusARGDualGen L c0 ρ B n cs := by
  unfold multiLocusARGForwardGen multiLocusARGDualGen
  rw [arg_coal_part, arg_recomb_part, arg_mut_part]

/-- Λ-Fleming–Viot recombination duality (`L = 2`, `Λ = δ_0`, pair rate 1,
split rate `ρ / 2`).
Source: jenkins_song2012, sec. 3.1, eq. (3.1), p. 9. -/
theorem lambda_recombination_duality (ρ : Fin 1 → ℝ) (B : Fin 2 → Bool → Bool → ℝ)
    (n : ℕ) (cs : Fin n → Hap 2 → ℝ) :
    lambdaRate (Measure.dirac 0) 2 2 = 1 ∧
      (lambdaPartitionChain (Fin n) (Measure.dirac 0)).Q = (partitionChain (Fin n)).Q ∧
      multiLocusARGForwardGen 2 (lambdaRate (Measure.dirac 0) 2 2) ρ B (prodHapLinForm cs) =
        multiLocusARGDualGen 2 (lambdaRate (Measure.dirac 0) 2 2) ρ B n cs :=
  ⟨lambdaRate_dirac_zero_two 2, lambdaPartitionChain_dirac_zero,
    multiLocusARG_generator_duality 2 _ ρ B n cs⟩

/-- Λ-Fleming–Viot multilocus duality (arbitrary `L` including `L = 2` and `L = 3`,
`Λ = δ_0`, pair rate 1, split rate `ρ_b / 2`).
Source: jenkins_song2012, sec. 3.1, eq. (3.1), p. 9. -/
theorem lambda_multilocus_duality (L : ℕ) (ρ : Fin (L - 1) → ℝ)
    (B : Fin L → Bool → Bool → ℝ) (n : ℕ) (cs : Fin n → Hap L → ℝ) :
    lambdaRate (Measure.dirac 0) 2 2 = 1 ∧
      (lambdaPartitionChain (Fin n) (Measure.dirac 0)).Q = (partitionChain (Fin n)).Q ∧
      multiLocusARGForwardGen L (lambdaRate (Measure.dirac 0) 2 2) ρ B (prodHapLinForm cs) =
        multiLocusARGDualGen L (lambdaRate (Measure.dirac 0) 2 2) ρ B n cs :=
  ⟨lambdaRate_dirac_zero_two 2, lambdaPartitionChain_dirac_zero,
    multiLocusARG_generator_duality L _ ρ B n cs⟩

/-- Ξ-Fleming–Viot recombination duality (`L = 2`, `Ξ = δ_{kingmanMass}`, pair rate 1,
split rate `ρ / 2`).
Source: jenkins_song2012, sec. 3.1, eq. (3.1), p. 9. -/
theorem xi_recombination_duality (ρ : Fin 1 → ℝ) (B : Fin 2 → Bool → Bool → ℝ)
    (n : ℕ) (cs : Fin n → Hap 2 → ℝ) :
    (xiBlockChain (Measure.dirac kingmanMass) 2).rate (Fin.last 2) = 1 ∧
      (xiPartitionChain (α := Fin n) (Measure.dirac kingmanMass)).Q = (partitionChain (Fin n)).Q ∧
      multiLocusARGForwardGen 2 ((xiBlockChain (Measure.dirac kingmanMass) 2).rate (Fin.last 2))
          ρ B (prodHapLinForm cs) =
        multiLocusARGDualGen 2 ((xiBlockChain (Measure.dirac kingmanMass) 2).rate (Fin.last 2))
          ρ B n cs :=
  ⟨by rw [xiBlockChain_pair_rate (Fin.last 2) rfl]; simp,
    xiPartitionChain_dirac_zero_Q kingmanMass kingmanMass_collision,
    multiLocusARG_generator_duality 2 _ ρ B n cs⟩

/-- Ξ-Fleming–Viot multilocus duality (arbitrary `L` including `L = 2` and `L = 3`,
`Ξ = δ_{kingmanMass}`, pair rate 1, split rate `ρ_b / 2`).
Source: jenkins_song2012, sec. 3.1, eq. (3.1), p. 9. -/
theorem xi_multilocus_duality (L : ℕ) (ρ : Fin (L - 1) → ℝ)
    (B : Fin L → Bool → Bool → ℝ) (n : ℕ) (cs : Fin n → Hap L → ℝ) :
    (xiBlockChain (Measure.dirac kingmanMass) 2).rate (Fin.last 2) = 1 ∧
      (xiPartitionChain (α := Fin n) (Measure.dirac kingmanMass)).Q = (partitionChain (Fin n)).Q ∧
      multiLocusARGForwardGen L ((xiBlockChain (Measure.dirac kingmanMass) 2).rate (Fin.last 2))
          ρ B (prodHapLinForm cs) =
        multiLocusARGDualGen L ((xiBlockChain (Measure.dirac kingmanMass) 2).rate (Fin.last 2))
          ρ B n cs :=
  ⟨by rw [xiBlockChain_pair_rate (Fin.last 2) rfl]; simp,
    xiPartitionChain_dirac_zero_Q kingmanMass kingmanMass_collision,
    multiLocusARG_generator_duality L _ ρ B n cs⟩

/-- With time doubled (`c0 = 2`, drift coefficient
`ρ_Lean = ρ / 2` matching `Rhone.Diffusion.twoLocusGenerator`), pair rate is `2` and dual split
rate is `ρ_Lean`. -/
theorem twoLocus_timeDoubled_duality (ρLean : Fin 1 → ℝ) (B : Fin 2 → Bool → Bool → ℝ)
    (n : ℕ) (cs : Fin n → Hap 2 → ℝ) :
    multiLocusARGForwardGen 2 2 (fun b => 2 * ρLean b) B (prodHapLinForm cs) =
      multiLocusARGDualGen 2 2 (fun b => 2 * ρLean b) B n cs :=
  multiLocusARG_generator_duality 2 2 (fun b => 2 * ρLean b) B n cs

/-- Formal refutation of using dual split rate `ρ` instead of `ρ / 2` against the rate-1 generator
-/
theorem twoLocus_wrong_rho_split_fails :
    ∃ (ρ : Fin 1 → ℝ) (cs : Fin 1 → Hap 2 → ℝ),
      multiLocusARGForwardGen 2 1 ρ (fun _ _ _ => 0) (prodHapLinForm cs) ≠
        multiLocusARGDualGen 2 1 (fun b => 2 * ρ b) (fun _ _ _ => 0) 1 cs := by
  let ρ : Fin 1 → ℝ := fun _ => 1
  let h11 : Hap 2 := fun _ => true
  let h00 : Hap 2 := fun _ => false
  let cs : Fin 1 → Hap 2 → ℝ := fun _ h => if h = h11 then 1 else 0
  let x : Hap 2 → ℝ := fun h => if h = h11 ∨ h = h00 then (1 : ℝ) / 2 else 0
  refine ⟨ρ, cs, fun heq => ?_⟩
  have heval := congrArg (eval x) heq
  rw [multiLocusARG_generator_duality] at heval
  have hlin : eval x (hapLinForm (cs 0)) = 1 / 2 := by
    unfold hapLinForm
    rw [map_sum, Finset.sum_eq_single h11]
    · simp [cs, x]
    · intro h _ hh; simp [cs, hh]
    · intro h; exact absurd (mem_univ h11) h
  have hleft : eval x (leftMarg 2 0 h11) = 1 / 2 := by
    unfold leftMarg
    rw [map_sum, Finset.sum_eq_single h11]
    · simp [x]
    · intro g hg hne
      have h0 : g 0 = true := (mem_filter.mp hg).2 0 (by decide)
      have hne00 : g ≠ h00 := fun h => by
        have := congrFun h 0
        simp [h00, h0] at this
      simp [x, hne, hne00]
    · intro h
      exact absurd (mem_filter.mpr ⟨mem_univ h11, fun _ _ => rfl⟩) h
  have hright : eval x (rightMarg 2 0 h11) = 1 / 2 := by
    unfold rightMarg
    rw [map_sum, Finset.sum_eq_single h11]
    · simp [x]
    · intro g hg hne
      have h1 : g 1 = true := (mem_filter.mp hg).2 1 (by decide)
      have hne00 : g ≠ h00 := fun h => by
        have := congrFun h 1
        simp [h00, h1] at this
      simp [x, hne, hne00]
    · intro h
      exact absurd (mem_filter.mpr ⟨mem_univ h11, fun _ _ => rfl⟩) h
  have hsplit : eval x (∑ h : Hap 2, C (cs 0 h) * (leftMarg 2 0 h * rightMarg 2 0 h)) = 1 / 4 := by
    rw [map_sum, Finset.sum_eq_single h11]
    · simp only [map_mul, eval_C, cs, ite_true, one_mul, hleft, hright]
      norm_num
    · intro h _ hh; simp [cs, hh]
    · intro h; exact absurd (mem_univ h11) h
  have hfilt : (univ.filter (fun l : Fin 1 => (0 : Fin 1) < l)) = ∅ := by
    ext l
    simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
    rw [Fin.eq_zero l]
    exact lt_irrefl 0
  have hem : (univ : Finset (Fin 1)).erase 0 = ∅ := by
    ext i; simp [Fin.eq_zero i]
  have hmut : eval x (hapLinForm (fun _ : Hap 2 => (0 : ℝ))) = 0 := by
    simp [hapLinForm]
  have hL : eval x (multiLocusARGDualGen 2 1 ρ (fun _ _ _ => 0) 1 cs) = -(1 / 8 : ℝ) := by
    unfold multiLocusARGDualGen
    simp only [Fin.sum_univ_one, hfilt, hem, sum_empty, prod_empty, mul_zero, mul_one, zero_add,
      zero_mul, sum_const_zero]
    rw [Fin.sum_univ_one, map_add, map_mul, eval_C, map_sub, hsplit, hlin, hmut]
    norm_num [ρ]
  have hR : eval x (multiLocusARGDualGen 2 1 (fun b => 2 * ρ b) (fun _ _ _ => 0) 1 cs) =
      -(1 / 4 : ℝ) := by
    unfold multiLocusARGDualGen
    simp only [Fin.sum_univ_one, hfilt, hem, sum_empty, prod_empty, mul_zero, mul_one, zero_add,
      zero_mul, sum_const_zero]
    rw [Fin.sum_univ_one, map_add, map_mul, eval_C, map_sub, hsplit, hlin, hmut]
    norm_num [ρ]
  rw [hL, hR] at heval
  norm_num at heval

end Rhone.Coalescent

end
