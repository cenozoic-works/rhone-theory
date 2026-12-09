/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Diffusion.WeakSelectionGenerator
public import Rhone.Diffusion.TwoLocusGenerator
public import Rhone.Coalescent.TwoLocus.BudgetDualKernel
public import Rhone.Diffusion.TwoLocus.PathLawUniqueness
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Data.Fin.VecNotation

/-!
# Multi-locus haplotype Wright–Fisher diffusion and ancestral recombination graph duality

Recombination and multilocus duality between the Wright–Fisher diffusion and the Kingman ARG:
- exact polynomial generator duality for arbitrary locus count `L` (in particular `L = 2` and
  `L = 3`), arbitrary finite allele space `E`, arbitrary lineage count `n`, pair rate `c0`,
  breakpoint recombination rates `ρ b / 2`, and locus-wise mutation rate matrices `B s`;
- a witness showing split rate `ρ` fails at `c0 = 1`;
- exact `c0 = 2` time-doubling bridge to `Rhone.Diffusion.neutralDrift` and full path-law
  existence, uniqueness, and duality via `locusBudget_dual_pathLaw_kernel_exists`.

Source: jenkins_song2012, sec. 3.1, eq. (3.1), p. 9. -/

@[expose] public section

noncomputable section

namespace Rhone.Coalescent

open Finset MvPolynomial MeasureTheory Rhone.Diffusion Rhone.MarkovChain
open scoped NNReal BoundedContinuousFunction Matrix

section MultiLocus

variable {L : ℕ} {E : Type*} [Fintype E] [DecidableEq E]

/-- An `L`-locus haplotype over finite allele alphabet `E`. -/
abbrev Haplotype (L : ℕ) (E : Type*) := Fin L → E

/-- Linear form `u_c = ∑_h c(h) X_h` representing a single ancestral lineage.
Source: jenkins_song2012, sec. 3.1, eq. (3.1), p. 9. -/
def linearForm (c : Haplotype L E → ℝ) : MvPolynomial (Haplotype L E) ℝ :=
  ∑ h : Haplotype L E, C (c h) * X h

/-- Left marginal frequency `x_{h ≤ b}` across loci `0 .. b`. -/
def margLeft (b : Fin L) (h : Haplotype L E) : MvPolynomial (Haplotype L E) ℝ :=
  ∑ g : Haplotype L E, if ∀ s : Fin L, s.val ≤ b.val → g s = h s then X g else 0

/-- Right marginal frequency `x_{h > b}` across loci `b + 1 .. L - 1`. -/
def margRight (b : Fin L) (h : Haplotype L E) : MvPolynomial (Haplotype L E) ℝ :=
  ∑ g : Haplotype L E, if ∀ s : Fin L, b.val < s.val → g s = h s then X g else 0

/-- Forward generator of the `L`-locus haplotype Wright–Fisher diffusion with pair rate `c0`,
breakpoint recombination rates `ρ b / 2` (set `ρ (Fin.last _) = 0` for `L - 1` breakpoints),
and locus-wise mutation rate matrices `B s`.
Source: jenkins_song2012, sec. 3.1, eq. (3.1), p. 9. -/
def multiLocusWFGen (c0 : ℝ) (ρ : Fin L → ℝ) (B : Fin L → E → E → ℝ)
    (f : MvPolynomial (Haplotype L E) ℝ) : MvPolynomial (Haplotype L E) ℝ :=
  C (c0 / 2) *
      (∑ h : Haplotype L E, ∑ h' : Haplotype L E,
        X h * (C (if h = h' then (1 : ℝ) else 0) - X h') * pderiv h (pderiv h' f)) +
    (∑ h : Haplotype L E,
      (∑ b : Fin L, C (-(ρ b / 2)) * (X h - margLeft b h * margRight b h)) * pderiv h f) +
    ∑ h : Haplotype L E,
      (∑ s : Fin L, ∑ a : E, C (B s a (h s)) * X (Function.update h s a)) * pderiv h f

/-- Pair coalescence term in the ARG dual for lineages `k` and `l`. -/
def argCoalTerm {n : ℕ} (c : Fin n → Haplotype L E → ℝ) (k l : Fin n) :
    MvPolynomial (Haplotype L E) ℝ :=
  (linearForm (fun h => c k h * c l h) - linearForm (c k) * linearForm (c l)) *
    ∏ m ∈ (univ.erase k).erase l, linearForm (c m)

/-- Dual ancestral recombination graph generator acting on a product of `n` linear forms.
Source: jenkins_song2012, sec. 3.1, eq. (3.1), p. 9. -/
def argDualGen (c0 : ℝ) (ρ : Fin L → ℝ) (B : Fin L → E → E → ℝ) {n : ℕ}
    (c : Fin n → Haplotype L E → ℝ) : MvPolynomial (Haplotype L E) ℝ :=
  C (c0 / 2) * (∑ k : Fin n, ∑ l ∈ univ.erase k, argCoalTerm c k l) +
    (∑ k : Fin n,
      (∑ b : Fin L, C (ρ b / 2) *
        ((∑ h : Haplotype L E, C (c k h) * (margLeft b h * margRight b h)) -
          linearForm (c k))) *
        ∏ m ∈ univ.erase k, linearForm (c m)) +
    ∑ k : Fin n,
      linearForm (fun h => ∑ s : Fin L, ∑ a : E, B s (h s) a * c k (Function.update h s a)) *
        ∏ m ∈ univ.erase k, linearForm (c m)

omit [Fintype E] [DecidableEq E] in
private theorem pderiv_C_mul_hap (h : Haplotype L E) (a : ℝ)
    (f : MvPolynomial (Haplotype L E) ℝ) :
    pderiv h (C a * f) = C a * pderiv h f := by
  rw [Derivation.leibniz, pderiv_C, smul_eq_mul, smul_eq_mul, mul_zero, add_zero]

omit [DecidableEq E] in
private theorem pderiv_linearForm (h : Haplotype L E) (v : Haplotype L E → ℝ) :
    pderiv h (linearForm v) = C (v h) := by
  classical
  unfold linearForm
  rw [map_sum, sum_eq_single h]
  · rw [pderiv_C_mul_hap, pderiv_X_self, mul_one]
  · intro h' _ hh'
    rw [pderiv_C_mul_hap, pderiv_X, Pi.single_apply]
    simp [hh']
  · simp

omit [DecidableEq E] in
private theorem pderiv_prod_linearForm {n : ℕ} (h : Haplotype L E)
    (c : Fin n → Haplotype L E → ℝ) :
    pderiv h (∏ k : Fin n, linearForm (c k)) =
      ∑ k : Fin n, C (c k h) * ∏ m ∈ univ.erase k, linearForm (c m) := by
  rw [Rhone.Diffusion.derivation_prod]
  refine sum_congr rfl fun k _ => ?_
  rw [pderiv_linearForm]

omit [DecidableEq E] in
private theorem pderiv_pderiv_prod_linearForm {n : ℕ} (h h' : Haplotype L E)
    (c : Fin n → Haplotype L E → ℝ) :
    pderiv h (pderiv h' (∏ k : Fin n, linearForm (c k))) =
      ∑ k : Fin n, ∑ l ∈ univ.erase k,
        C (c k h' * c l h) * ∏ m ∈ (univ.erase k).erase l, linearForm (c m) := by
  rw [pderiv_prod_linearForm, map_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [pderiv_C_mul_hap, Rhone.Diffusion.derivation_prod, mul_sum]
  refine sum_congr rfl fun l _ => ?_
  rw [pderiv_linearForm, map_mul]
  ring

private theorem diff_prod_linearForm {n : ℕ} (c : Fin n → Haplotype L E → ℝ) :
    (∑ h : Haplotype L E, ∑ h' : Haplotype L E,
      X h * (C (if h = h' then (1 : ℝ) else 0) - X h') *
        pderiv h (pderiv h' (∏ k : Fin n, linearForm (c k)))) =
      ∑ k : Fin n, ∑ l ∈ univ.erase k, argCoalTerm c k l := by
  simp only [pderiv_pderiv_prod_linearForm, mul_sum]
  conv_lhs => arg 2; ext h; rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  conv_lhs => arg 2; ext h; rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun l _ => ?_
  unfold argCoalTerm
  have hfac :
      (∑ h : Haplotype L E, ∑ h' : Haplotype L E,
        X h * (C (if h = h' then (1 : ℝ) else 0) - X h') *
          (C (c k h' * c l h) * ∏ m ∈ (univ.erase k).erase l, linearForm (c m))) =
      (∑ h : Haplotype L E, ∑ h' : Haplotype L E,
        X h * (C (if h = h' then (1 : ℝ) else 0) - X h') * C (c k h' * c l h)) *
        ∏ m ∈ (univ.erase k).erase l, linearForm (c m) := by
    simp only [sum_mul]
    refine sum_congr rfl fun h _ => sum_congr rfl fun h' _ => by ring
  rw [hfac]
  congr 1
  have hsub :
      (∑ h : Haplotype L E, ∑ h' : Haplotype L E,
        X h * (C (if h = h' then (1 : ℝ) else 0) - X h') * C (c k h' * c l h)) =
      (∑ h : Haplotype L E, ∑ h' : Haplotype L E,
        X h * C (if h = h' then (1 : ℝ) else 0) * C (c k h' * c l h)) -
      (∑ h : Haplotype L E, ∑ h' : Haplotype L E,
        (C (c k h') * X h') * (C (c l h) * X h)) := by
    simp only [← sum_sub_distrib]
    refine sum_congr rfl fun h _ => sum_congr rfl fun h' _ => ?_
    rw [map_mul]
    ring
  rw [hsub]
  congr 1
  · unfold linearForm
    refine sum_congr rfl fun h _ => ?_
    rw [sum_eq_single h]
    · simp only [↓reduceIte, map_one, mul_one]
      ring
    · intro h' _ hh'
      simp [Ne.symm hh']
    · simp
  · unfold linearForm
    rw [sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun h' _ => ?_
    rw [mul_sum]

private theorem recomb_prod_linearForm (ρ : Fin L → ℝ) {n : ℕ}
    (c : Fin n → Haplotype L E → ℝ) :
    (∑ h : Haplotype L E,
      (∑ b : Fin L, C (-(ρ b / 2)) * (X h - margLeft b h * margRight b h)) *
        pderiv h (∏ k : Fin n, linearForm (c k))) =
      ∑ k : Fin n,
        (∑ b : Fin L, C (ρ b / 2) *
          ((∑ h : Haplotype L E, C (c k h) * (margLeft b h * margRight b h)) -
            linearForm (c k))) *
          ∏ m ∈ univ.erase k, linearForm (c m) := by
  simp only [pderiv_prod_linearForm, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  have hfac :
      (∑ h : Haplotype L E,
        (∑ b : Fin L, C (-(ρ b / 2)) * (X h - margLeft b h * margRight b h)) *
          (C (c k h) * ∏ m ∈ univ.erase k, linearForm (c m))) =
      (∑ h : Haplotype L E, ∑ b : Fin L,
        C (-(ρ b / 2)) * (X h - margLeft b h * margRight b h) * C (c k h)) *
        ∏ m ∈ univ.erase k, linearForm (c m) := by
    simp only [sum_mul]
    refine sum_congr rfl fun h _ => sum_congr rfl fun b _ => by ring
  rw [hfac]
  congr 1
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  unfold linearForm
  rw [mul_sub, mul_sum, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun h _ => ?_
  simp only [map_neg]
  ring

private def hapUpdateEquiv (s : Fin L) :
    (Haplotype L E × E) ≃ (Haplotype L E × E) where
  toFun p := (Function.update p.1 s p.2, p.1 s)
  invFun p := (Function.update p.1 s p.2, p.1 s)
  left_inv p := by
    ext : 1
    · simp [Function.update_idem, Function.update_eq_self]
    · simp
  right_inv p := by
    ext : 1
    · simp [Function.update_idem, Function.update_eq_self]
    · simp

omit [DecidableEq E] in
private theorem mut_prod_linearForm (B : Fin L → E → E → ℝ) {n : ℕ}
    (c : Fin n → Haplotype L E → ℝ) :
    (∑ h : Haplotype L E,
      (∑ s : Fin L, ∑ a : E, C (B s a (h s)) * X (Function.update h s a)) *
        pderiv h (∏ k : Fin n, linearForm (c k))) =
      ∑ k : Fin n,
        linearForm (fun h => ∑ s : Fin L, ∑ a : E, B s (h s) a * c k (Function.update h s a)) *
          ∏ m ∈ univ.erase k, linearForm (c m) := by
  simp only [pderiv_prod_linearForm, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  have hfac :
      (∑ h : Haplotype L E,
        (∑ s : Fin L, ∑ a : E, C (B s a (h s)) * X (Function.update h s a)) *
          (C (c k h) * ∏ m ∈ univ.erase k, linearForm (c m))) =
      (∑ s : Fin L, ∑ p : Haplotype L E × E,
        C (B s p.2 (p.1 s) * c k p.1) * X (Function.update p.1 s p.2)) *
        ∏ m ∈ univ.erase k, linearForm (c m) := by
    simp only [sum_mul, Fintype.sum_prod_type]
    rw [sum_comm]
    refine sum_congr rfl fun s _ => sum_congr rfl fun h _ => sum_congr rfl fun a _ => ?_
    rw [map_mul]
    ring
  rw [hfac]
  congr 1
  unfold linearForm
  have hswap : ∀ s : Fin L,
      (∑ p : Haplotype L E × E,
        C (B s p.2 (p.1 s) * c k p.1) * X (Function.update p.1 s p.2)) =
      ∑ h : Haplotype L E,
        (∑ a : E, C (B s (h s) a * c k (Function.update h s a))) * X h := by
    intro s
    rw [Fintype.sum_equiv (hapUpdateEquiv s) _
      (fun p => C (B s (p.1 s) p.2 * c k (Function.update p.1 s p.2)) * X p.1)]
    · rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun h _ => ?_
      rw [sum_mul]
    · intro p
      simp [hapUpdateEquiv, Function.update_idem, Function.update_eq_self]
  simp only [hswap, map_sum, sum_mul]
  rw [sum_comm]

/-- Exact multi-locus generator duality in `MvPolynomial (Fin L → E) ℝ` for arbitrary locus
count `L`, allele space `E`, lineage count `n`, pair rate `c0`, breakpoint rates `ρ b / 2`,
mutation matrices `B s`, and linear forms `c k`.
Source: jenkins_song2012, sec. 3.1, eq. (3.1), p. 9. -/
theorem multiLocusWFGen_prod_linearForm (c0 : ℝ) (ρ : Fin L → ℝ) (B : Fin L → E → E → ℝ)
    {n : ℕ} (c : Fin n → Haplotype L E → ℝ) :
    multiLocusWFGen c0 ρ B (∏ k : Fin n, linearForm (c k)) = argDualGen c0 ρ B c := by
  unfold multiLocusWFGen argDualGen
  rw [diff_prod_linearForm, recomb_prod_linearForm, mut_prod_linearForm]

/-- Two-locus specialization (`L = 2`, Kingman pair rate `c0 = 1`, split rate `ρ / 2`).
Source: jenkins_song2012, sec. 3.1, eq. (3.1), p. 9. -/
theorem twoLocusWFGen_arg_duality (ρ : ℝ) (B : Fin 2 → E → E → ℝ)
    {n : ℕ} (c : Fin n → Haplotype 2 E → ℝ) :
    multiLocusWFGen 1 ![ρ, 0] B (∏ k : Fin n, linearForm (c k)) =
      argDualGen 1 ![ρ, 0] B c :=
  multiLocusWFGen_prod_linearForm 1 ![ρ, 0] B c

/-- Three-locus specialization (`L = 3`, Kingman pair rate `c0 = 1`, two breakpoints with split
rates `ρ₁ / 2` and `ρ₂ / 2`).
Source: jenkins_song2012, sec. 3.1, eq. (3.1), p. 9. -/
theorem threeLocusWFGen_arg_duality (ρ₁ ρ₂ : ℝ) (B : Fin 3 → E → E → ℝ)
    {n : ℕ} (c : Fin n → Haplotype 3 E → ℝ) :
    multiLocusWFGen 1 ![ρ₁, ρ₂, 0] B (∏ k : Fin n, linearForm (c k)) =
      argDualGen 1 ![ρ₁, ρ₂, 0] B c :=
  multiLocusWFGen_prod_linearForm 1 ![ρ₁, ρ₂, 0] B c

end MultiLocus

section RefutationAndBridge

private def hap2Equiv (E : Type*) : Haplotype 2 E ≃ E × E where
  toFun h := (h 0, h 1)
  invFun p := ![p.1, p.2]
  left_inv h := by
    funext i
    fin_cases i <;> rfl
  right_inv p := by
    rcases p with ⟨a, b⟩
    rfl

private theorem sum_hap2_fin2 (f : Haplotype 2 (Fin 2) → ℝ) :
    (∑ h : Haplotype 2 (Fin 2), f h) =
      f ![0, 0] + f ![0, 1] + (f ![1, 0] + f ![1, 1]) := by
  rw [Fintype.sum_equiv (hap2Equiv (Fin 2)) f (fun p => f ![p.1, p.2])]
  · rw [Fintype.sum_prod_type]
    simp [Fin.sum_univ_two]
  · intro h
    congr 1
    exact ((hap2Equiv (Fin 2)).left_inv h).symm

/-- Refutation witness: at `c0 = 1` (diffusion factor `1/2`),
using dual split rate `ρ` (i.e. `2 * ρ / 2`) instead of `ρ / 2` fails at `ρ = 7/3`
(`-7/24 ≠ -7/12`).
Source: jenkins_song2012, sec. 3.1, eq. (3.1), p. 9. -/
theorem tl2_wrong_rho_split_refutation :
    ∃ (c : Fin 1 → Haplotype 2 (Fin 2) → ℝ) (x : Haplotype 2 (Fin 2) → ℝ),
      eval x (multiLocusWFGen 1 ![7 / 3, 0] (fun _ _ _ => 0) (∏ k : Fin 1, linearForm (c k))) =
        -(7 / 24) ∧
      eval x (argDualGen 1 ![14 / 3, 0] (fun _ _ _ => 0) c) = -(7 / 12) ∧
      eval x (multiLocusWFGen 1 ![7 / 3, 0] (fun _ _ _ => 0) (∏ k : Fin 1, linearForm (c k))) ≠
        eval x (argDualGen 1 ![14 / 3, 0] (fun _ _ _ => 0) c) := by
  let c : Fin 1 → Haplotype 2 (Fin 2) → ℝ := fun _ h => if h = ![0, 0] then 1 else 0
  let x : Haplotype 2 (Fin 2) → ℝ :=
    fun h => if h = ![0, 0] ∨ h = ![1, 1] then 1 / 2 else 0
  have herase : (univ : Finset (Fin 1)).erase 0 = ∅ := by
    ext i
    simp [Subsingleton.elim i 0]
  have h01 : (![(0 : Fin 2), 1] : Haplotype 2 (Fin 2)) ≠ ![0, 0] := by
    intro h; have := congrFun h 1; simp at this
  have h10 : (![(1 : Fin 2), 0] : Haplotype 2 (Fin 2)) ≠ ![0, 0] := by
    intro h; have := congrFun h 0; simp at this
  have h11 : (![(1 : Fin 2), 1] : Haplotype 2 (Fin 2)) ≠ ![0, 0] := by
    intro h; have := congrFun h 0; simp at this
  have h01' : (![(0 : Fin 2), 1] : Haplotype 2 (Fin 2)) ≠ ![1, 1] := by
    intro h; have := congrFun h 0; simp at this
  have h10' : (![(1 : Fin 2), 0] : Haplotype 2 (Fin 2)) ≠ ![1, 1] := by
    intro h; have := congrFun h 1; simp at this
  have hL_self : ∀ s : Fin 2, s.val ≤ (0 : Fin 2).val →
      (![(0 : Fin 2), 0] : Fin 2 → Fin 2) s = ![0, 0] s := fun _ _ => rfl
  have hL0 : ∀ s : Fin 2, s.val ≤ (0 : Fin 2).val →
      (![(0 : Fin 2), 1] : Fin 2 → Fin 2) s = ![0, 0] s := by
    intro s hs; fin_cases s <;> simp at hs ⊢
  have hL1 : ¬ (∀ s : Fin 2, s.val ≤ (0 : Fin 2).val →
      (![(1 : Fin 2), 0] : Fin 2 → Fin 2) s = ![0, 0] s) := by
    intro h; have := h 0 (by simp); simp at this
  have hL2 : ¬ (∀ s : Fin 2, s.val ≤ (0 : Fin 2).val →
      (![(1 : Fin 2), 1] : Fin 2 → Fin 2) s = ![0, 0] s) := by
    intro h; have := h 0 (by simp); simp at this
  have hR_self : ∀ s : Fin 2, (0 : Fin 2).val < s.val →
      (![(0 : Fin 2), 0] : Fin 2 → Fin 2) s = ![0, 0] s := fun _ _ => rfl
  have hR0 : ¬ (∀ s : Fin 2, (0 : Fin 2).val < s.val →
      (![(0 : Fin 2), 1] : Fin 2 → Fin 2) s = ![0, 0] s) := by
    intro h; have := h 1 (by simp); simp at this
  have hR1 : ∀ s : Fin 2, (0 : Fin 2).val < s.val →
      (![(1 : Fin 2), 0] : Fin 2 → Fin 2) s = ![0, 0] s := by
    intro s hs; fin_cases s <;> simp at hs ⊢
  have hR2 : ¬ (∀ s : Fin 2, (0 : Fin 2).val < s.val →
      (![(1 : Fin 2), 1] : Fin 2 → Fin 2) s = ![0, 0] s) := by
    intro h; have := h 1 (by simp); simp at this
  have hx00 : eval x (linearForm (c 0)) = 1 / 2 := by
    unfold linearForm
    rw [map_sum, sum_hap2_fin2]
    simp [c, x, h01, h10, h11]
  have hML : eval x (margLeft 0 ![0, 0]) = 1 / 2 := by
    unfold margLeft
    rw [map_sum, sum_hap2_fin2, ite_eq_left_of_eq_true _ _ (eq_true hL_self),
      ite_eq_left_of_eq_true _ _ (eq_true hL0), ite_eq_right_of_eq_false _ _ (eq_false hL1),
      ite_eq_right_of_eq_false _ _ (eq_false hL2), eval_X, eval_X, map_zero]
    simp [x, h01, h01']
  have hMR : eval x (margRight 0 ![0, 0]) = 1 / 2 := by
    unfold margRight
    rw [map_sum, sum_hap2_fin2, ite_eq_left_of_eq_true _ _ (eq_true hR_self),
      ite_eq_right_of_eq_false _ _ (eq_false hR0), ite_eq_left_of_eq_true _ _ (eq_true hR1),
      ite_eq_right_of_eq_false _ _ (eq_false hR2), eval_X, eval_X, map_zero]
    simp [x, h10, h10']
  have hmut0 : eval x (linearForm (fun h : Haplotype 2 (Fin 2) =>
      ∑ s : Fin 2, ∑ a : Fin 2, (0 : ℝ) * c 0 (Function.update h s a))) = 0 := by
    simp [linearForm]
  have heval_dual : ∀ r : ℝ,
      eval x (argDualGen 1 ![r, 0] (fun _ _ _ => 0) c) = -(r / 8) := by
    intro r
    unfold argDualGen
    rw [Fin.sum_univ_one, Fin.sum_univ_one, Fin.sum_univ_one, herase, sum_empty, prod_empty,
      mul_zero, zero_add, mul_one, mul_one, map_add, hmut0, add_zero, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, zero_div, map_zero, zero_mul, add_zero,
      map_mul, map_sub, map_sum, eval_C]
    have hsplit : (∑ h : Haplotype 2 (Fin 2),
        c 0 h * (eval x (margLeft 0 h) * eval x (margRight 0 h))) = 1 / 4 := by
      rw [sum_eq_single ![0, 0]]
      · rw [hML, hMR]
        norm_num [c]
      · intro h _ hh
        simp [c, hh]
      · simp
    rw [hsplit, hx00]
    ring
  refine ⟨c, x, ?_, ?_, ?_⟩
  · rw [multiLocusWFGen_prod_linearForm, heval_dual]; norm_num
  · rw [heval_dual]; norm_num
  · rw [multiLocusWFGen_prod_linearForm, heval_dual, heval_dual]; norm_num

/-- Exact time-doubling drift bridge (`c0 = 2`, `ρ_conv = 2 * ρ_Lean`) between
`multiLocusWFGen` at `L = 2` with parent-independent mutation and
`Rhone.Diffusion.neutralDrift` (time-doubled versus rate-one normalization).
Source: jenkins_song2012, sec. 3.1, eq. (3.1), p. 9. -/
theorem twoLocus_neutralDrift_bridge {K : ℕ} (θA θB ρL : ℝ) (πA πB : Fin K → ℝ)
    (x : Fin K × Fin K → ℝ) (i j : Fin K) :
    let x' : Haplotype 2 (Fin K) → ℝ := fun h => x (h 0, h 1)
    let B : Fin 2 → Fin K → Fin K → ℝ :=
      ![fun a u => θA * (πA u - if a = u then 1 else 0),
        fun a v => θB * (πB v - if a = v then 1 else 0)]
    eval x' (C (-((2 * ρL) / 2)) * (X ![i, j] - margLeft 0 ![i, j] * margRight 0 ![i, j]) +
      ∑ s : Fin 2, ∑ a : Fin K, C (B s a ((![i, j] : Haplotype 2 (Fin K)) s)) *
        X (Function.update ![i, j] s a)) =
      eval x (neutralDrift θA θB ρL πA πB (i, j)) := by
  intro x' B
  have hML : eval x' (margLeft 0 (![i, j] : Haplotype 2 (Fin K))) =
      eval x (margA (KB := K) i) := by
    unfold margLeft margA
    rw [map_sum, map_sum, Fintype.sum_equiv (hap2Equiv (Fin K)) _
      (fun p => if p.1 = i then x p else 0)]
    · rw [Fintype.sum_prod_type]
      simp only [eval_X]
      rw [sum_eq_single i]
      · simp
      · intro a _ ha
        exact sum_eq_zero fun b _ => by simp [ha]
      · simp
    · intro h
      have hiff : (∀ s : Fin 2, s.val ≤ (0 : Fin 2).val →
          h s = (![i, j] : Haplotype 2 (Fin K)) s) ↔ h 0 = i := by
        constructor
        · intro H; simpa using H 0 (by simp)
        · intro H s hs; fin_cases s
          · simpa using H
          · simp at hs
      by_cases hh : h 0 = i
      · simp [hiff.mpr hh, x', hap2Equiv]
      · simp [hh, hap2Equiv]
  have hMR : eval x' (margRight 0 (![i, j] : Haplotype 2 (Fin K))) =
      eval x (margB (KA := K) j) := by
    unfold margRight margB
    rw [map_sum, map_sum, Fintype.sum_equiv (hap2Equiv (Fin K)) _
      (fun p => if p.2 = j then x p else 0)]
    · rw [Fintype.sum_prod_type, sum_comm]
      simp only [eval_X]
      rw [sum_eq_single j]
      · simp
      · intro b _ hb
        exact sum_eq_zero fun a _ => by simp [hb]
      · simp
    · intro h
      have hiff : (∀ s : Fin 2, (0 : Fin 2).val < s.val →
          h s = (![i, j] : Haplotype 2 (Fin K)) s) ↔ h 1 = j := by
        constructor
        · intro H; simpa using H 1 (by simp)
        · intro H s hs; fin_cases s
          · simp at hs
          · simpa using H
      by_cases hh : h 1 = j
      · simp [hiff.mpr hh, x', hap2Equiv]
      · simp [hh, hap2Equiv]
  rw [eval_neutralDrift, map_add, map_mul, map_sub, map_mul, eval_C, eval_X, hML, hMR,
    Fin.sum_univ_two, map_add, map_sum, map_sum]
  have hA : (∑ a : Fin K, eval x' (C (B 0 a ((![i, j] : Haplotype 2 (Fin K)) 0)) *
      X (Function.update ![i, j] 0 a))) =
      θA * (πA i * eval x (margB (KA := K) j) - x (i, j)) := by
    have hupd : ∀ a : Fin K, x' (Function.update (![i, j] : Haplotype 2 (Fin K)) 0 a) =
        x (a, j) := fun a => by simp [x', Function.update]
    simp only [map_mul, eval_C, eval_X, hupd, B, Matrix.cons_val_zero, margB, map_sum, mul_sub]
    have h1 : (∑ a : Fin K, θA * πA i * x (a, j)) = θA * πA i * ∑ a : Fin K, x (a, j) := by
      rw [mul_sum]
    have h2 : (∑ a : Fin K, θA * (if a = i then (1 : ℝ) else 0) * x (a, j)) =
        θA * x (i, j) := by
      rw [sum_eq_single i]
      · simp
      · intro a _ ha; simp [ha]
      · simp
    have hrew : ∀ a : Fin K, (θA * πA i - θA * if a = i then (1 : ℝ) else 0) * x (a, j) =
        θA * πA i * x (a, j) - θA * (if a = i then (1 : ℝ) else 0) * x (a, j) := fun a => by ring
    simp_rw [hrew, sum_sub_distrib, h1, h2]
    ring
  have hB : (∑ a : Fin K, eval x' (C (B 1 a ((![i, j] : Haplotype 2 (Fin K)) 1)) *
      X (Function.update ![i, j] 1 a))) =
      θB * (πB j * eval x (margA (KB := K) i) - x (i, j)) := by
    have hupd : ∀ a : Fin K, x' (Function.update (![i, j] : Haplotype 2 (Fin K)) 1 a) =
        x (i, a) := fun a => by simp [x', Function.update]
    simp only [map_mul, eval_C, eval_X, hupd, B, Matrix.cons_val_one, Matrix.cons_val_zero, margA,
      map_sum, mul_sub]
    have h1 : (∑ a : Fin K, θB * πB j * x (i, a)) = θB * πB j * ∑ a : Fin K, x (i, a) := by
      rw [mul_sum]
    have h2 : (∑ a : Fin K, θB * (if a = j then (1 : ℝ) else 0) * x (i, a)) =
        θB * x (i, j) := by
      rw [sum_eq_single j]
      · simp
      · intro a _ ha; simp [ha]
      · simp
    have hrew : ∀ a : Fin K, (θB * πB j - θB * if a = j then (1 : ℝ) else 0) * x (i, a) =
        θB * πB j * x (i, a) - θB * (if a = j then (1 : ℝ) else 0) * x (i, a) := fun a => by ring
    simp_rw [hrew, sum_sub_distrib, h1, h2]
    ring
  rw [hA, hB]
  simp only [x', Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

open Classical in
/-- Full continuous-time two-locus path-law existence, uniqueness, and finite-budget sampling
duality (under the `c0 = 2` time-doubling normalization of
`Rhone.Diffusion.twoLocusGenerator`).
Source: jenkins_song2012, sec. 3.1, eq. (3.1), p. 9. -/
theorem duality_pairs_two_locus_pathLaw
    {KA KB : ℕ} {θA θB ρ : ℝ} (hθA : 0 ≤ θA) (hθB : 0 ≤ θB) (hρ : 0 ≤ ρ)
    {πA : Fin KA → ℝ} {πB : Fin KB → ℝ}
    (hπA : ∀ i, 0 ≤ πA i) (hsA : ∑ i, πA i = 1)
    (hπB : ∀ j, 0 ≤ πB j) (hsB : ∑ j, πB j = 1)
    (i0 : Fin KA) (x0 : gameteSimplex KA KB) :
    ∃! P : Measure C(ℝ≥0, Fin KA × Fin KB → ℝ),
      (IsProbabilityMeasure P ∧
        (∀ᵐ w ∂P, w 0 = (x0 : Fin KA × Fin KB → ℝ)) ∧
        (∀ᵐ w ∂P, ∀ t : ℝ≥0, w t ∈ gameteSimplex KA KB) ∧
        (∀ f : MvPolynomial (Fin KA × Fin KB) ℝ,
          ∀ s t : ℝ≥0, s ≤ t →
          ∀ (k : ℕ) (r : Fin k → ℝ≥0), (∀ j, r j ≤ s) →
          ∀ h : (Fin k → Fin KA × Fin KB → ℝ) →ᵇ ℝ,
            (∫ w, (eval (w t) f - eval (w s) f -
              ∫ u in (s : ℝ)..t, eval (w u.toNNReal)
                (twoLocusGenerator θA θB ρ πA πB i0 0 f)) *
                h (fun j => w (r j)) ∂P) = 0)) ∧
      (∀ (A B : ℕ) (t : ℝ≥0) (a : Option (LocusBudgetConfig KA KB A B)),
        (∫ w, locusBudgetTest (w t) a ∂P) =
          ((locusBudgetRateChain θA θB ρ hθA hθB hρ πA πB hπA hsA hπB hsB).semigroup
            t *ᵥ locusBudgetTest (x0 : Fin KA × Fin KB → ℝ)) a) := by
  obtain ⟨K, hK⟩ :=
    locusBudget_dual_pathLaw_kernel_exists hθA hθB hρ hπA hsA hπB hsB i0
  have hx := hK x0
  refine ⟨K x0, ⟨⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1⟩, hx.2.2.2.2⟩, ?_⟩
  rintro Q ⟨hQ, -⟩
  exact twoLocus_polynomialDiffusionLaw_unique hQ ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1⟩

end RefutationAndBridge

end Rhone.Coalescent

end
