/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Diffusion.WeakSelectionGenerator
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Data.Matrix.Basic

/-!
# Multilocus haplotype diffusion vs ARG generator duality and ASRG deterministic duality

Covers the exact polynomial generator intertwining on products of arbitrary linear forms
for arbitrary `L` linked binary loci (`Hap L := Fin L → Bool`):
- Kingman coalescence (`c₀`), single-crossover recombination (`ρ b / 2` per breakpoint `b`),
  and locus-wise mutation (`B s`), with or without mutation and recombination, at both
  the unit pair rate (`c₀ = 1`, split `ρ/2`) and the doubled pair rate (`c₀ = 2`, split `ρ`), plus the
  negative control refutation (`arg_twoLocus_wrong_split_rate_fails`).
- Deterministic selection-recombination derivation intertwining and differentiable ODE
  trajectory duality for `L ≥ 1` linked loci.

Source: jenkins_song2012, sec. 3.1 Eq. (3.1), p. 9;
alberti_baake2021, Thm 7.13 p. 35, Cor. 7.15 Eq. (48) p. 36. -/

@[expose] public section

noncomputable section

namespace Rhone.Coalescent.MultilocusARG

open Finset MvPolynomial Rhone.Diffusion

/-- Binary haplotype on `L` linked loci. -/
abbrev Hap (L : ℕ) := Fin L → Bool

/-- Linear form `u_c(x) = ∑ h, c(h) x_h` in `MvPolynomial (Hap L) ℝ`. -/
def linForm {L : ℕ} (c : Hap L → ℝ) : MvPolynomial (Hap L) ℝ :=
  ∑ h : Hap L, C (c h) * X h

/-- Product of `n` linear forms `∏ k, u_{c k}(x)`. -/
def linProd {L n : ℕ} (c : Fin n → Hap L → ℝ) : MvPolynomial (Hap L) ℝ :=
  ∏ k : Fin n, linForm (c k)

/-- Left marginal frequency polynomial matching `h` on loci `s ≤ b`. -/
def leftMarg {L : ℕ} (b : Fin (L - 1)) (h : Hap L) : MvPolynomial (Hap L) ℝ :=
  ∑ g : Hap L, if ∀ s : Fin L, s.val ≤ b.val → g s = h s then X g else 0

/-- Right marginal frequency polynomial matching `h` on loci `s > b`. -/
def rightMarg {L : ℕ} (b : Fin (L - 1)) (h : Hap L) : MvPolynomial (Hap L) ℝ :=
  ∑ g : Hap L, if ∀ s : Fin L, b.val < s.val → g s = h s then X g else 0

/-- Single-crossover split of a linear form `c` at breakpoint `b`. -/
def splitForm {L : ℕ} (b : Fin (L - 1)) (c : Hap L → ℝ) : MvPolynomial (Hap L) ℝ :=
  ∑ h : Hap L, C (c h) * leftMarg b h * rightMarg b h

/-- Pointwise product linear form `∑ h, c₁(h) c₂(h) x_h` (coalescence of two lineages). -/
def coalForm {L : ℕ} (c₁ c₂ : Hap L → ℝ) : MvPolynomial (Hap L) ℝ :=
  linForm (fun h => c₁ h * c₂ h)

/-- Locus-wise mutation action on a haplotype test vector `c`. -/
def mutLocusVec {L : ℕ} (B : Fin L → Matrix Bool Bool ℝ) (s : Fin L) (c : Hap L → ℝ)
    (h : Hap L) : ℝ :=
  ∑ a : Bool, B s (h s) a * c (Function.update h s a)

/-- Kingman resampling operator `(c₀ / 2) ∑_{h,h'} x_h (δ_{hh'} - x_{h'}) ∂_h ∂_{h'}`. -/
def argKingmanOp {L : ℕ} (c₀ : ℝ) (f : MvPolynomial (Hap L) ℝ) : MvPolynomial (Hap L) ℝ :=
  C (c₀ / 2) * ∑ h : Hap L, ∑ h' : Hap L,
    X h * (C (if h = h' then (1 : ℝ) else 0) - X h') * pderiv h (pderiv h' f)

/-- Recombination drift operator `- ∑_b (ρ_b / 2) ∑_h (x_h - x_{h≤b} x_{h>b}) ∂_h`. -/
def argRecombOp {L : ℕ} (ρ : Fin (L - 1) → ℝ) (f : MvPolynomial (Hap L) ℝ) :
    MvPolynomial (Hap L) ℝ :=
  ∑ b : Fin (L - 1), ∑ h : Hap L,
    (-(C (ρ b / 2) * (X h - leftMarg b h * rightMarg b h))) * pderiv h f

/-- Locus-wise mutation drift operator `∑_s ∑_h (∑_a B_s(a, h_s) x_{h[s↦a]}) ∂_h`. -/
def argMutOp {L : ℕ} (B : Fin L → Matrix Bool Bool ℝ) (f : MvPolynomial (Hap L) ℝ) :
    MvPolynomial (Hap L) ℝ :=
  ∑ s : Fin L, ∑ h : Hap L,
    (∑ a : Bool, C (B s a (h s)) * X (Function.update h s a)) * pderiv h f

/-- Combined `L`-locus haplotype diffusion generator. -/
def argDiffOp {L : ℕ} (c₀ : ℝ) (ρ : Fin (L - 1) → ℝ) (B : Fin L → Matrix Bool Bool ℝ)
    (f : MvPolynomial (Hap L) ℝ) : MvPolynomial (Hap L) ℝ :=
  argKingmanOp c₀ f + argRecombOp ρ f + argMutOp B f

/-- Dual ARG operator applied to a product of `n` linear forms `linProd c`. -/
def argDualLinProd {L n : ℕ} (c₀ : ℝ) (ρ : Fin (L - 1) → ℝ)
    (B : Fin L → Matrix Bool Bool ℝ) (c : Fin n → Hap L → ℝ) : MvPolynomial (Hap L) ℝ :=
  (C (c₀ / 2) * ∑ k : Fin n, ∑ l ∈ univ.erase k,
      (coalForm (c k) (c l) - linForm (c k) * linForm (c l)) *
        ∏ j ∈ (univ.erase k).erase l, linForm (c j)) +
  (∑ k : Fin n, ∑ b : Fin (L - 1),
      C (ρ b / 2) * (splitForm b (c k) - linForm (c k)) *
        ∏ j ∈ univ.erase k, linForm (c j)) +
  (∑ k : Fin n, ∑ s : Fin L,
      linForm (mutLocusVec B s (c k)) * ∏ j ∈ univ.erase k, linForm (c j))

theorem pderiv_linForm {L : ℕ} (h : Hap L) (c : Hap L → ℝ) :
    pderiv h (linForm c) = C (c h) := by
  unfold linForm
  rw [map_sum, sum_eq_single h]
  · rw [pderiv_C_mul, pderiv_X_self, mul_one]
  · intro g _ hg
    rw [pderiv_C_mul, pderiv_X, Pi.single_apply]
    simp [hg]
  · simp

theorem pderiv_linProd {L n : ℕ} (h : Hap L) (c : Fin n → Hap L → ℝ) :
    pderiv h (linProd c) =
      ∑ k : Fin n, C (c k h) * ∏ j ∈ univ.erase k, linForm (c j) := by
  unfold linProd
  rw [derivation_prod]
  refine sum_congr rfl fun k _ => by rw [pderiv_linForm]

theorem pderiv_pderiv_linProd {L n : ℕ} (h h' : Hap L) (c : Fin n → Hap L → ℝ) :
    pderiv h (pderiv h' (linProd c)) =
      ∑ k : Fin n, ∑ l ∈ univ.erase k,
        C (c k h') * C (c l h) * ∏ j ∈ (univ.erase k).erase l, linForm (c j) := by
  rw [pderiv_linProd, map_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [pderiv_C_mul, derivation_prod, mul_sum]
  refine sum_congr rfl fun l _ => ?_
  rw [pderiv_linForm]
  ring

theorem argKingmanOp_linProd {L n : ℕ} (c₀ : ℝ) (c : Fin n → Hap L → ℝ) :
    argKingmanOp c₀ (linProd c) =
      C (c₀ / 2) * ∑ k : Fin n, ∑ l ∈ univ.erase k,
        (coalForm (c k) (c l) - linForm (c k) * linForm (c l)) *
          ∏ j ∈ (univ.erase k).erase l, linForm (c j) := by
  unfold argKingmanOp
  congr 1
  simp_rw [pderiv_pderiv_linProd, mul_sum]
  rw [sum_comm]
  have h1 : ∀ h' : Hap L,
      (∑ h : Hap L, ∑ k : Fin n, ∑ l ∈ univ.erase k,
        X h * (C (if h = h' then (1 : ℝ) else 0) - X h') *
          (C (c k h') * C (c l h) * ∏ j ∈ (univ.erase k).erase l, linForm (c j))) =
      ∑ k : Fin n, ∑ l ∈ univ.erase k, ∑ h : Hap L,
        X h * (C (if h = h' then (1 : ℝ) else 0) - X h') *
          (C (c k h') * C (c l h) * ∏ j ∈ (univ.erase k).erase l, linForm (c j)) := by
    intro h'
    rw [sum_comm]
    refine sum_congr rfl fun k _ => sum_comm
  simp_rw [h1]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun l _ => ?_
  have hcore :
      (∑ h' : Hap L, ∑ h : Hap L,
        X h * (C (if h = h' then (1 : ℝ) else 0) - X h') * (C (c k h') * C (c l h))) =
      coalForm (c k) (c l) - linForm (c k) * linForm (c l) := by
    have hsplit : ∀ h' h : Hap L,
        X h * (C (if h = h' then (1 : ℝ) else 0) - X h') * (C (c k h') * C (c l h)) =
        (if h = h' then C (c k h * c l h) * X h else 0) -
          (C (c k h') * X h') * (C (c l h) * X h) := by
      intro h' h
      by_cases hh : h = h'
      · subst hh; simp only [ite_true, map_one, map_mul]; ring
      · simp only [hh, ite_false, map_zero]; ring
    simp_rw [hsplit, sum_sub_distrib]
    congr 1
    · rw [sum_comm]
      unfold coalForm linForm
      refine sum_congr rfl fun h _ => ?_
      rw [sum_eq_single h]
      · simp
      · intro h' _ hh'; simp [Ne.symm hh']
      · simp
    · unfold linForm
      rw [sum_mul]
      refine sum_congr rfl fun h' _ => (mul_sum _ _ _).symm
  rw [← hcore, sum_mul]
  refine sum_congr rfl fun h' _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun h _ => by ring

theorem argRecombOp_linProd {L n : ℕ} (ρ : Fin (L - 1) → ℝ) (c : Fin n → Hap L → ℝ) :
    argRecombOp ρ (linProd c) =
      ∑ k : Fin n, ∑ b : Fin (L - 1),
        C (ρ b / 2) * (splitForm b (c k) - linForm (c k)) *
          ∏ j ∈ univ.erase k, linForm (c j) := by
  unfold argRecombOp
  simp_rw [pderiv_linProd, mul_sum]
  have h1 : ∀ b : Fin (L - 1),
      (∑ h : Hap L, ∑ k : Fin n,
        (-(C (ρ b / 2) * (X h - leftMarg b h * rightMarg b h))) *
          (C (c k h) * ∏ j ∈ univ.erase k, linForm (c j))) =
      ∑ k : Fin n,
        C (ρ b / 2) * (splitForm b (c k) - linForm (c k)) *
          ∏ j ∈ univ.erase k, linForm (c j) := by
    intro b
    rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    unfold splitForm linForm
    rw [← sum_sub_distrib, mul_sum, sum_mul]
    refine sum_congr rfl fun h _ => by ring
  simp_rw [h1]
  rw [sum_comm]

theorem argMutOp_linProd {L n : ℕ} (B : Fin L → Matrix Bool Bool ℝ)
    (c : Fin n → Hap L → ℝ) :
    argMutOp B (linProd c) =
      ∑ k : Fin n, ∑ s : Fin L,
        linForm (mutLocusVec B s (c k)) * ∏ j ∈ univ.erase k, linForm (c j) := by
  unfold argMutOp
  simp_rw [pderiv_linProd, mul_sum]
  have h1 : ∀ s : Fin L,
      (∑ h : Hap L, ∑ k : Fin n,
        (∑ a : Bool, C (B s a (h s)) * X (Function.update h s a)) *
          (C (c k h) * ∏ j ∈ univ.erase k, linForm (c j))) =
      ∑ k : Fin n,
        linForm (mutLocusVec B s (c k)) * ∏ j ∈ univ.erase k, linForm (c j) := by
    intro s
    rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    have hinner :
        (∑ h : Hap L, (∑ a : Bool, C (B s a (h s)) * X (Function.update h s a)) * C (c k h)) =
        linForm (mutLocusVec B s (c k)) := by
      simp_rw [sum_mul]
      have hR : linForm (mutLocusVec B s (c k)) =
          ∑ h' : Hap L, ∑ b : Bool,
            C (B s (h' s) b * c k (Function.update h' s b)) * X h' := by
        unfold linForm mutLocusVec
        refine sum_congr rfl fun h' _ => ?_
        rw [map_sum, sum_mul]
      have hL := (Fintype.sum_prod_type' (fun (h : Hap L) (a : Bool) =>
        C (B s a (h s)) * X (Function.update h s a) * C (c k h))).symm
      have hR' := (Fintype.sum_prod_type' (fun (h' : Hap L) (b : Bool) =>
        C (B s (h' s) b * c k (Function.update h' s b)) * X h')).symm
      rw [hR, hL, hR']
      let e : Hap L × Bool ≃ Hap L × Bool :=
        { toFun := fun p => (Function.update p.1 s p.2, p.1 s)
          invFun := fun p => (Function.update p.1 s p.2, p.1 s)
          left_inv := fun ⟨h, a⟩ => by simp
          right_inv := fun ⟨h, a⟩ => by simp }
      refine Fintype.sum_equiv e _ _ fun ⟨h, a⟩ => ?_
      dsimp only [e, Equiv.coe_fn_mk]
      simp only [Function.update_self, Function.update_idem, Function.update_eq_self, map_mul]
      ring
    rw [← hinner, sum_mul]
    refine sum_congr rfl fun h _ => by ring
  simp_rw [h1]
  rw [sum_comm]

/-- Master `L`-locus haplotype diffusion vs ARG generator intertwining theorem
(arbitrary `L, n, c₀, ρ, B`). -/
theorem argDiffOp_linProd {L n : ℕ} (c₀ : ℝ) (ρ : Fin (L - 1) → ℝ)
    (B : Fin L → Matrix Bool Bool ℝ) (c : Fin n → Hap L → ℝ) :
    argDiffOp c₀ ρ B (linProd c) = argDualLinProd c₀ ρ B c := by
  unfold argDiffOp argDualLinProd
  rw [argKingmanOp_linProd, argRecombOp_linProd, argMutOp_linProd]

/-- Unit pair rate (pair rate 1, split rate `ρ / 2`) two-locus
generator intertwining. -/
theorem arg_twoLocus_unitPairRate_duality {n : ℕ} (ρ : ℝ) (B : Fin 2 → Matrix Bool Bool ℝ)
    (c : Fin n → Hap 2 → ℝ) :
    argDiffOp 1 (fun _ => ρ) B (linProd c) = argDualLinProd 1 (fun _ => ρ) B c :=
  argDiffOp_linProd 1 (fun _ => ρ) B c

/-- Doubled pair rate (time-doubled `Rhone.Diffusion.twoLocusGenerator`: pair rate 2, split rate `ρ`)
two-locus generator intertwining. -/
theorem arg_twoLocus_doublePairRate_duality {n : ℕ} (ρ : ℝ) (B : Fin 2 → Matrix Bool Bool ℝ)
    (c : Fin n → Hap 2 → ℝ) :
    argDiffOp 2 (fun _ => 2 * ρ) B (linProd c) = argDualLinProd 2 (fun _ => 2 * ρ) B c :=
  argDiffOp_linProd 2 (fun _ => 2 * ρ) B c

/-- Three-locus (`L = 3`, two breakpoints) multilocus ARG generator intertwining. -/
theorem arg_threeLocus_duality {n : ℕ} (ρ : Fin 2 → ℝ) (B : Fin 3 → Matrix Bool Bool ℝ)
    (c : Fin n → Hap 3 → ℝ) :
    argDiffOp (L := 3) 1 ρ B (linProd c) = argDualLinProd (L := 3) 1 ρ B c :=
  argDiffOp_linProd (L := 3) 1 ρ B c

/-- Refutation: for the rate-1
two-locus generator with recombination parameter `ρ > 0` (drift `-(ρ / 2)`), using
dual split rate `ρ` (i.e. `argDualLinProd 1 (fun _ => 2 * ρ)`) FAILS on `f(x) = x_{00}`
at `x = (1/2, 0, 0, 1/2)` (`-ρ / 8 ≠ -ρ / 4`). -/
theorem arg_twoLocus_wrong_split_rate_fails {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ (c : Fin 1 → Hap 2 → ℝ) (x : Hap 2 → ℝ),
      (∀ h, 0 ≤ x h) ∧ (∑ h, x h = 1) ∧
      eval x (argDiffOp 1 (fun _ => ρ) (fun _ => 0) (linProd c)) ≠
        eval x (argDualLinProd 1 (fun _ => 2 * ρ) (fun _ => 0) c) := by
  let h00 : Hap 2 := fun _ => false
  let h11 : Hap 2 := fun _ => true
  let c : Fin 1 → Hap 2 → ℝ := fun _ h => if h = h00 then 1 else 0
  let x : Hap 2 → ℝ := fun h => if h = h00 then 1 / 2 else if h = h11 then 1 / 2 else 0
  refine ⟨c, x, ?_, ?_, ?_⟩
  · intro h; dsimp [x]; split_ifs <;> norm_num
  · have h11_ne : h11 ≠ h00 := fun h => Bool.noConfusion (congrFun h 0)
    have hx : ∀ h : Hap 2,
        x h = (if h = h00 then (1 / 2 : ℝ) else 0) +
              (if h = h11 then (1 / 2 : ℝ) else 0) := by
      intro h
      by_cases h1 : h = h00
      · subst h1; simp [x, h11_ne.symm]
      · by_cases h2 : h = h11
        · subst h2; simp [x, h11_ne]
        · simp [x, h1, h2]
    simp_rw [hx]
    rw [sum_add_distrib, sum_ite_eq', sum_ite_eq', ite_eq_left (mem_univ h00),
      ite_eq_left (mem_univ h11)]
    norm_num
  · rw [argDiffOp_linProd]
    have hlin0 : eval x (linForm (c 0)) = 1 / 2 := by
      simp only [linForm, map_sum, map_mul, eval_C, eval_X, c]
      rw [sum_eq_single h00]
      · simp [x]
      · intro h _ hh; simp [hh]
      · simp
    have hleft0 : eval x (leftMarg (0 : Fin (2 - 1)) h00) = 1 / 2 := by
      simp only [leftMarg, map_sum]
      rw [sum_eq_single h00]
      · simp [x, h00]
      · intro g _ hg
        by_cases h0 : g 0 = false
        · have hg11 : g ≠ h11 := fun e => by have := congrFun e 0; simp [h11, h0] at this
          split_ifs <;> simp [x, hg, hg11]
        · simp [h0, h00]
      · simp
    have hright0 : eval x (rightMarg (0 : Fin (2 - 1)) h00) = 1 / 2 := by
      simp only [rightMarg, map_sum]
      rw [sum_eq_single h00]
      · simp [x, h00]
      · intro g _ hg
        by_cases h1 : g 1 = false
        · have hg11 : g ≠ h11 := fun e => by have := congrFun e 1; simp [h11, h1] at this
          split_ifs <;> simp [x, hg, hg11]
        · simp [h1, h00]
      · simp
    have hsplit0 : eval x (splitForm (0 : Fin (2 - 1)) (c 0)) = 1 / 4 := by
      simp only [splitForm, map_sum, map_mul, eval_C, c]
      rw [sum_eq_single h00]
      · rw [ite_eq_left rfl, one_mul, hleft0, hright0]; norm_num
      · intro h _ hh; simp [hh]
      · simp
    have huniv : (univ : Finset (Fin 1)).erase 0 = ∅ := by
      ext j; fin_cases j; simp
    have hdual : ∀ r : ℝ,
        eval x (argDualLinProd 1 (fun _ => r) (fun _ => 0) c) = r / 2 * (1 / 4 - 1 / 2) := by
      intro r
      have hmut0 : ∀ s : Fin 2, eval x (linForm (mutLocusVec (fun _ => 0) s (c 0))) = 0 := by
        intro s
        simp [linForm, mutLocusVec]
      simp only [argDualLinProd, map_add, map_mul, map_sub, map_sum, eval_C,
        Fin.sum_univ_one, huniv, sum_empty, mul_zero, zero_add,
        prod_empty, mul_one, hmut0, sum_const_zero, add_zero]
      have h1 : ∀ f : Fin (2 - 1) → ℝ, ∑ b, f b = f (0 : Fin (2 - 1)) :=
        fun f => Fin.sum_univ_one f
      rw [h1, hsplit0, hlin0]
    rw [hdual ρ, hdual (2 * ρ)]
    linarith

/-! ### Alberti–Baake deterministic selection–recombination derivation duality -/

/-- Frequency polynomial of the favoured allele (`false`) at locus `0`. -/
def selAlleleFreq {L : ℕ} (hL : 0 < L) : MvPolynomial (Hap L) ℝ :=
  ∑ h : Hap L, if h ⟨0, hL⟩ = false then X h else 0

/-- Linear form `c` restricted to haplotypes carrying the favoured allele at locus `0`. -/
def selRestrictForm {L : ℕ} (hL : 0 < L) (c : Hap L → ℝ) : MvPolynomial (Hap L) ℝ :=
  linForm (fun h => if h ⟨0, hL⟩ = false then c h else 0)

/-- Deterministic selection–recombination drift polynomial for haplotype `h`. -/
def asrgDriftPoly {L : ℕ} (hL : 0 < L) (s : ℝ) (ρ : Fin (L - 1) → ℝ)
    (h : Hap L) : MvPolynomial (Hap L) ℝ :=
  C s * X h * (C (if h ⟨0, hL⟩ = false then (1 : ℝ) else 0) - selAlleleFreq hL) -
    ∑ b : Fin (L - 1), C (ρ b) * (X h - leftMarg b h * rightMarg b h)

/-- Deterministic selection–recombination derivation on `MvPolynomial (Hap L) ℝ`
(`alberti_baake2021`). -/
def asrgSelRecombDeriv {L : ℕ} (hL : 0 < L) (s : ℝ) (ρ : Fin (L - 1) → ℝ) :
    Derivation ℝ (MvPolynomial (Hap L) ℝ) (MvPolynomial (Hap L) ℝ) :=
  mkDerivation ℝ (asrgDriftPoly hL s ρ)

/-- Dual weighted branching/splitting operator on products of `n` linear forms. -/
def asrgDualLinProd {L n : ℕ} (hL : 0 < L) (s : ℝ) (ρ : Fin (L - 1) → ℝ)
    (c : Fin n → Hap L → ℝ) : MvPolynomial (Hap L) ℝ :=
  ∑ k : Fin n,
    (C s * (selRestrictForm hL (c k) - linForm (c k) * selAlleleFreq hL) +
      ∑ b : Fin (L - 1), C (ρ b) * (splitForm b (c k) - linForm (c k))) *
    ∏ j ∈ univ.erase k, linForm (c j)

theorem asrgSelRecombDeriv_linForm {L : ℕ} (hL : 0 < L) (s : ℝ) (ρ : Fin (L - 1) → ℝ)
    (c : Hap L → ℝ) :
    asrgSelRecombDeriv hL s ρ (linForm c) =
      C s * (selRestrictForm hL c - linForm c * selAlleleFreq hL) +
        ∑ b : Fin (L - 1), C (ρ b) * (splitForm b c - linForm c) := by
  unfold linForm asrgSelRecombDeriv
  rw [map_sum]
  have hterm : ∀ h : Hap L,
      mkDerivation ℝ (asrgDriftPoly hL s ρ) (C (c h) * X h) =
        C (c h) * asrgDriftPoly hL s ρ h := by
    intro h
    rw [Derivation.leibniz, mkDerivation_X, ← algebraMap_eq, Derivation.map_algebraMap,
      smul_zero, add_zero, smul_eq_mul, algebraMap_eq]
  simp_rw [hterm]
  have hdecomp :
      (∑ h : Hap L, C (c h) * asrgDriftPoly hL s ρ h) =
      (∑ h : Hap L, C (c h) * (C s * X h *
          (C (if h ⟨0, hL⟩ = false then (1 : ℝ) else 0) - selAlleleFreq hL))) -
      (∑ h : Hap L, C (c h) *
          ∑ b : Fin (L - 1), C (ρ b) * (X h - leftMarg b h * rightMarg b h)) := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun h _ => ?_
    unfold asrgDriftPoly
    ring
  have hsel :
      (∑ h : Hap L, C (c h) * (C s * X h *
          (C (if h ⟨0, hL⟩ = false then (1 : ℝ) else 0) - selAlleleFreq hL))) =
      C s * (selRestrictForm hL c - linForm c * selAlleleFreq hL) := by
    unfold selRestrictForm linForm
    rw [sum_mul, ← sum_sub_distrib, mul_sum]
    refine sum_congr rfl fun h _ => ?_
    by_cases hh : h ⟨0, hL⟩ = false <;> simp [hh] <;> ring
  have hrec :
      -(∑ h : Hap L, C (c h) * ∑ b : Fin (L - 1), C (ρ b) * (X h - leftMarg b h * rightMarg b h)) =
      ∑ b : Fin (L - 1), C (ρ b) * (splitForm b c - linForm c) := by
    simp_rw [mul_sum]
    rw [sum_comm, ← sum_neg_distrib]
    refine sum_congr rfl fun b _ => ?_
    unfold splitForm linForm
    rw [← sum_sub_distrib, mul_sum, ← sum_neg_distrib]
    refine sum_congr rfl fun h _ => by ring
  rw [hdecomp, hsel, sub_eq_add_neg, hrec]
  rfl

/-- Exact polynomial derivation intertwining for the deterministic `L`-locus
selection–recombination flow against the weighted branching/splitting dual
-/
theorem asrgSelRecombDeriv_linProd {L n : ℕ} (hL : 0 < L) (s : ℝ) (ρ : Fin (L - 1) → ℝ)
    (c : Fin n → Hap L → ℝ) :
    asrgSelRecombDeriv hL s ρ (linProd c) = asrgDualLinProd hL s ρ c := by
  unfold linProd asrgDualLinProd
  rw [derivation_prod]
  refine sum_congr rfl fun k _ => by rw [asrgSelRecombDeriv_linForm]

private theorem hasDerivAt_finset_prod {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f f' : ι → ℝ → ℝ) (t : ℝ)
    (hf : ∀ i ∈ s, HasDerivAt (f i) (f' i t) t) :
    HasDerivAt (fun u => ∏ i ∈ s, f i u)
      (∑ i ∈ s, f' i t * ∏ j ∈ s.erase i, f j t) t := by
  induction s using Finset.induction_on with
  | empty => simp [hasDerivAt_const]
  | insert a s has ih =>
    have hfa := hf a (mem_insert_self a s)
    have hfs := ih fun i hi => hf i (mem_insert_of_mem hi)
    have hmul := hfa.mul hfs
    have hfun : (fun u => ∏ i ∈ insert a s, f i u) = fun u => f a u * ∏ i ∈ s, f i u := by
      funext u; exact prod_insert has
    rw [hfun]
    convert hmul using 1
    rw [sum_insert has, erase_insert has, mul_sum]
    congr 1
    refine sum_congr rfl fun i hi => ?_
    have hia : i ≠ a := fun h => has (h ▸ hi)
    rw [erase_insert_of_ne hia.symm, prod_insert (fun ha => has (mem_of_mem_erase ha))]
    ring

/-- Differentiable ODE trajectory duality for the `L`-locus deterministic
selection–recombination flow:
along any `C¹` solution `x(t)` of the ODE `x'_h = asrgDriftPoly(x)`,
`d/dt (∏ k, u_k(x(t))) = asrgDualLinProd(x(t))`. -/
theorem asrg_ode_trajectory_duality {L n : ℕ} (hL : 0 < L) (s : ℝ) (ρ : Fin (L - 1) → ℝ)
    (c : Fin n → Hap L → ℝ) (x : ℝ → Hap L → ℝ) (t : ℝ)
    (hode : ∀ h : Hap L, HasDerivAt (fun u => x u h) (eval (x t) (asrgDriftPoly hL s ρ h)) t) :
    HasDerivAt (fun u => eval (x u) (linProd c)) (eval (x t) (asrgDualLinProd hL s ρ c)) t := by
  have hlin : ∀ k : Fin n, HasDerivAt (fun u => eval (x u) (linForm (c k)))
      (eval (x t) (asrgSelRecombDeriv hL s ρ (linForm (c k)))) t := by
    intro k
    have hfun : (fun u => eval (x u) (linForm (c k))) = fun u => ∑ h : Hap L, c k h * x u h := by
      funext u; simp [linForm]
    rw [hfun]
    have hd := HasDerivAt.fun_sum (u := (univ : Finset (Hap L))) fun h _ =>
      (hode h).const_mul (c k h)
    convert hd using 1
    have hform : asrgSelRecombDeriv hL s ρ (linForm (c k)) =
        ∑ h : Hap L, C (c k h) * asrgDriftPoly hL s ρ h := by
      unfold linForm asrgSelRecombDeriv
      rw [map_sum]
      refine sum_congr rfl fun h _ => ?_
      rw [Derivation.leibniz, mkDerivation_X, ← algebraMap_eq, Derivation.map_algebraMap,
        smul_zero, add_zero, smul_eq_mul, algebraMap_eq]
    rw [hform]
    simp [map_sum, map_mul, eval_C]
  have hprod := hasDerivAt_finset_prod (univ : Finset (Fin n))
    (fun k u => eval (x u) (linForm (c k)))
    (fun k u => eval (x u) (asrgSelRecombDeriv hL s ρ (linForm (c k))))
    t (fun k _ => hlin k)
  have hfunP : (fun u => eval (x u) (linProd c)) =
      fun u => ∏ k : Fin n, eval (x u) (linForm (c k)) := by
    funext u; simp [linProd]
  rw [hfunP]
  convert hprod using 1
  rw [← asrgSelRecombDeriv_linProd, linProd, derivation_prod]
  simp [map_sum, map_mul, map_prod]

end Rhone.Coalescent.MultilocusARG

end
