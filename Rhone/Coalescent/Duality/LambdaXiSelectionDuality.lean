/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.Lambda.InfiniteLambdaBlockCount
public import Rhone.Coalescent.DiffusionBlockDuality
public import Rhone.Diffusion.GeneratorC2
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

/-!
# Ancestral selection graph generator duality for Λ- and Ξ-Fleming–Viot processes

Selection duality for Λ- and Ξ-Fleming–Viot processes:
1. Generator-sum form (deleterious allele frequency `x`, drift `-σ x(1 - x) f'`):
   exact generator intertwining and arbitrary-order Taylor iterate intertwining for arbitrary
   finite `Λ` on `[0, 1]` and for Kingman `c0` + finite-atom `Ξ` against the branching-coalescing
   ASG dual (`n → n + 1` at rate `σ n`).
2. Formal refutation of the favoured-allele sign (`+σ x(1 - x) f'`, `wfGeneratorSel`)
   at `n = 1` for every `σ ≠ 0` and `x ∈ (0, 1)`.

Selection acting inside reproduction events (selective jumps) is not considered.

Source: gonzalez_casanova_spano2018, Prop. 2.9, eq. (17), p. 15; Prop. 3.8, pp. 24–25. -/

@[expose] public section

noncomputable section

namespace Rhone.Coalescent

open MeasureTheory Finset Matrix Diffusion MarkovChain

/-! ## Section 1: Deleterious selection drift and ASG branching -/

/-- Deleterious selection drift `-σ x (1 - x) f'(x)` intertwines with branching `n → n + 1` at
rate `σ n` on every monomial `x^n`. -/
theorem deleteriousDrift_pow (σ : ℝ) (n : ℕ) (x : ℝ) :
    -(σ * x * (1 - x) * deriv (fun z : ℝ => z ^ n) x) =
      σ * (n : ℝ) * (x ^ (n + 1) - x ^ n) := by
  have hd : deriv (fun z : ℝ => z ^ n) x = (n : ℝ) * x ^ (n - 1) := by simp
  rw [hd]
  rcases n with _ | n
  · simp
  · simp only [Nat.add_sub_cancel, pow_succ]
    ring

/-! ## Section 2: Λ-Fleming–Viot + selection (generator-sum form) -/

/-- Normalized Λ-FV jump integrand on `x ↦ x^n` (local copy independent of neutral module). -/
def selLambdaEvent (x : ℝ) (n : ℕ) (y : ℝ) : ℝ :=
  ∑ k ∈ Icc 2 n, (n.choose k : ℝ) * (y ^ (k - 2) * (1 - y) ^ (n - k)) *
    (x ^ (n - k + 1) - x ^ n)

/-- Forward generator-sum action (deleterious allele) for Λ-FV + selection on `x ↦ x^n`. -/
def lambdaSelDelAction (Λ : Measure ℝ) (σ : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  (∫ y in Set.Icc (0 : ℝ) 1, selLambdaEvent x n y ∂Λ) -
    σ * x * (1 - x) * deriv (fun z : ℝ => z ^ n) x

/-- Forward favoured-allele generator-sum action (`+σ x(1-x) f'`) for Λ-FV + selection on `x^n`. -/
def lambdaSelFavAction (Λ : Measure ℝ) (σ : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  (∫ y in Set.Icc (0 : ℝ) 1, selLambdaEvent x n y ∂Λ) +
    σ * x * (1 - x) * deriv (fun z : ℝ => z ^ n) x

/-- Dual Λ-ASG generator on functions `u : ℕ → ℝ`: Λ mergers plus branching `n → n + 1` at `σ n`. -/
def lambdaASGDual (Λ : Measure ℝ) (σ : ℝ) (u : ℕ → ℝ) (n : ℕ) : ℝ :=
  (∑ k ∈ Icc 2 n, (n.choose k : ℝ) * lambdaRate Λ n k * (u (n - k + 1) - u n)) +
    σ * (n : ℝ) * (u (n + 1) - u n)

/-- Exact generator intertwining for Λ-Fleming–Viot with selection (generator-sum form).
Source: gonzalez_casanova_spano2018, Prop. 2.9, eq. (17); Prop. 3.8. -/
theorem lambda_selection_asg_duality {Λ : Measure ℝ} (hΛ : Λ (Set.Icc 0 1) ≠ ⊤)
    (σ : ℝ) (n : ℕ) (x : ℝ) :
    lambdaSelDelAction Λ σ n x = lambdaASGDual Λ σ (fun m => x ^ m) n := by
  unfold lambdaSelDelAction lambdaASGDual selLambdaEvent
  rw [integral_finsetSum _ (fun k _ => ((integrableOn_lambdaIntegrand hΛ (k - 2) (n - k)).const_mul
    (n.choose k : ℝ)).mul_const (x ^ (n - k + 1) - x ^ n))]
  have h1 : (∑ k ∈ Icc 2 n, ∫ y in Set.Icc (0 : ℝ) 1,
      (n.choose k : ℝ) * (y ^ (k - 2) * (1 - y) ^ (n - k)) * (x ^ (n - k + 1) - x ^ n) ∂Λ) =
      ∑ k ∈ Icc 2 n, (n.choose k : ℝ) * lambdaRate Λ n k * (x ^ (n - k + 1) - x ^ n) := by
    refine sum_congr rfl fun k _ => ?_
    rw [integral_mul_const, integral_const_mul, lambdaRate]
  rw [h1, sub_eq_add_neg, deleteriousDrift_pow]

/-- Capped `(N + 1) × (N + 1)` matrix of the Λ-ASG generator. -/
def lambdaASGMatrix (Λ : Measure ℝ) (σ : ℝ) (N : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  fun n m =>
    (lambdaBlockChain Λ N).Q n m +
      if n.val < N then
        (if m.val = n.val + 1 then σ * (n.val : ℝ) else 0) -
        (if m = n then σ * (n.val : ℝ) else 0)
      else 0

theorem lambdaASGMatrix_row_mul_pow {Λ : Measure ℝ} (hΛ : Λ (Set.Icc 0 1) ≠ ⊤)
    (σ : ℝ) {N : ℕ} (n : Fin (N + 1)) (hn : n.val < N) (x : ℝ) :
    ∑ m : Fin (N + 1), lambdaASGMatrix Λ σ N n m * x ^ m.val =
      lambdaSelDelAction Λ σ n.val x := by
  rw [lambda_selection_asg_duality hΛ σ n.val x]
  unfold lambdaASGMatrix lambdaASGDual
  simp only [hn, ite_true, add_mul, sum_add_distrib, sub_mul, sum_sub_distrib]
  rw [lambdaBlockChain_generator_eq_mergers Λ N n (fun m => x ^ m)]
  congr 1
  have h1 : (∑ m : Fin (N + 1), (if m.val = n.val + 1 then σ * (n.val : ℝ) else 0) * x ^ m.val) =
      σ * (n.val : ℝ) * x ^ (n.val + 1) := by
    rw [Finset.sum_eq_single (⟨n.val + 1, by omega⟩ : Fin (N + 1))]
    · simp
    · intro m _ hm
      have hne : m.val ≠ n.val + 1 := fun h => hm (Fin.ext h)
      simp [hne]
    · intro h; exact absurd (mem_univ _) h
  have h2 : (∑ m : Fin (N + 1), (if m = n then σ * (n.val : ℝ) else 0) * x ^ m.val) =
      σ * (n.val : ℝ) * x ^ n.val := by
    rw [Finset.sum_eq_single n]
    · simp
    · intro m _ hm; simp [hm]
    · intro h; exact absurd (mem_univ _) h
  rw [h1, h2]
  ring

theorem lambdaASGMatrix_eq_zero_of_succ_lt (Λ : Measure ℝ) (σ : ℝ) {N : ℕ}
    (n m : Fin (N + 1)) (h : n.val + 1 < m.val) : lambdaASGMatrix Λ σ N n m = 0 := by
  unfold lambdaASGMatrix
  have hlt : n < m := Fin.lt_def.mpr (by omega)
  have hq := lambdaBlockChain_Q_eq_zero_of_lt Λ N n m hlt
  have hne1 : m.val ≠ n.val + 1 := by omega
  have hne2 : m ≠ n := ne_of_gt hlt
  rw [hq, zero_add]
  by_cases hltN : n.val < N
  · rw [ite_eq_left hltN, ite_eq_right hne1, ite_eq_right hne2, sub_self]
  · rw [ite_eq_right hltN]

theorem lambdaASGMatrix_pow_eq_zero_of_add_lt (Λ : Measure ℝ) (σ : ℝ) {N : ℕ} :
    ∀ (r : ℕ) (n m : Fin (N + 1)), n.val + r < m.val →
      (lambdaASGMatrix Λ σ N ^ r) n m = 0
  | 0, n, m, h => by
    have hne : n ≠ m := fun heq => by subst heq; omega
    simp [hne]
  | r + 1, n, m, h => by
    rw [pow_succ, Matrix.mul_apply]
    refine sum_eq_zero fun k _ => ?_
    by_cases hk : n.val + r < k.val
    · rw [lambdaASGMatrix_pow_eq_zero_of_add_lt Λ σ r n k hk, zero_mul]
    · rw [lambdaASGMatrix_eq_zero_of_succ_lt Λ σ k m (by omega), mul_zero]

/-- Iterated Taylor intertwining for Λ-FV + selection: whenever `n + r < N`,
one further application of the forward generator equals `(G^{r+1})_n · x^•`. -/
theorem lambda_selection_asg_iter_duality {Λ : Measure ℝ} (hΛ : Λ (Set.Icc 0 1) ≠ ⊤)
    (σ : ℝ) {N : ℕ} (r : ℕ) (n : Fin (N + 1)) (hnr : n.val + r < N) (x : ℝ) :
    ∑ m : Fin (N + 1), (lambdaASGMatrix Λ σ N ^ (r + 1)) n m * x ^ m.val =
      ∑ k : Fin (N + 1), (lambdaASGMatrix Λ σ N ^ r) n k * lambdaSelDelAction Λ σ k.val x := by
  simp only [pow_succ, Matrix.mul_apply, sum_mul]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun k _ => ?_
  by_cases hk : n.val + r < k.val
  · rw [lambdaASGMatrix_pow_eq_zero_of_add_lt Λ σ r n k hk, zero_mul]
    simp
  · rw [← lambdaASGMatrix_row_mul_pow hΛ σ k (by omega) x, mul_sum]
    refine sum_congr rfl fun m _ => by ring

/-- Formal refutation of the favoured-allele sign (`+σ x(1-x) f'`) for Λ-FV + selection:
fails at `n = 1` for every `σ ≠ 0`
and `x ∈ (0, 1)`. -/
theorem lambda_selection_favoured_sign_fails (Λ : Measure ℝ) {σ x : ℝ}
    (hσ : σ ≠ 0) (hx0 : 0 < x) (hx1 : x < 1) :
    lambdaSelFavAction Λ σ 1 x ≠ lambdaASGDual Λ σ (fun m => x ^ m) 1 := by
  have hemp : Icc 2 1 = ∅ := by ext k; simp only [mem_Icc, notMem_empty, iff_false]; omega
  unfold lambdaSelFavAction lambdaASGDual selLambdaEvent
  simp_rw [hemp, sum_empty]
  rw [integral_zero, zero_add, zero_add]
  have hd : deriv (fun z : ℝ => z ^ 1) x = 1 := by simp
  rw [hd]
  intro heq
  have hpos : 0 < x * (1 - x) := mul_pos hx0 (sub_pos.mpr hx1)
  have hzero : 2 * σ * (x * (1 - x)) = 0 := by linear_combination heq
  rcases mul_eq_zero.mp hzero with h1 | h2
  · exact hσ (by linarith)
  · exact hpos.ne' h2

/-- Concrete rational witness (`σ = 1, x = 1/2`): favoured sign gives `1/4` against `-1/4`. -/
theorem wfGeneratorSel_favoured_sign_witness :
    wfGeneratorSel 1 (fun z : ℝ => z ^ 1) (1 / 2) = 1 / 4 ∧
      (1 : ℝ) * ((1 / 2 : ℝ) ^ 2 - (1 / 2 : ℝ)) = -(1 / 4) ∧
      wfGeneratorSel 1 (fun z : ℝ => z ^ 1) (1 / 2) ≠
        (1 : ℝ) * ((1 / 2 : ℝ) ^ 2 - (1 / 2 : ℝ)) := by
  have h1 : wfGeneratorSel 1 (fun z : ℝ => z ^ 1) (1 / 2) = 1 / 4 := by
    have heq : (fun z : ℝ => z ^ 1) = fun z : ℝ => z := funext fun z => pow_one z
    rw [heq, wfGeneratorSel_id]
    norm_num
  rw [h1]
  norm_num

/-! ## Section 3: Ξ-Fleming–Viot + selection (generator-sum form) -/

def selBern (x : ℝ) (b : Bool) : ℝ := if b then x else 1 - x

/-- Single Ξ-atom forward jump operator on `f : ℝ → ℝ`. -/
def xiSelAtomJump (w : ℝ) {m : ℕ} (ζ : Fin m → ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  w * (∑ ξ : Fin m → Bool, (∏ i : Fin m, selBern x (ξ i)) *
      f ((1 - ∑ i : Fin m, ζ i) * x + ∑ i : Fin m, if ξ i then ζ i else 0) - f x)

/-- Paintbox lineage assignment weight for a Ξ-atom `ζ : Fin m → ℝ`. -/
def xiSelLabWeight {m n : ℕ} (ζ : Fin m → ℝ) (lab : Fin n → Option (Fin m)) : ℝ :=
  ∏ k : Fin n, match lab k with
    | none => 1 - ∑ i : Fin m, ζ i
    | some i => ζ i

/-- Resulting block count for `lab : Fin n → Option (Fin m)`. -/
def xiSelBlockCount {m n : ℕ} (lab : Fin n → Option (Fin m)) : ℕ :=
  (univ.filter (fun k : Fin n => lab k = none)).card +
    (univ.filter (fun i : Fin m => ∃ k : Fin n, lab k = some i)).card

private theorem sum_xiSelLabWeight {m n : ℕ} (ζ : Fin m → ℝ) :
    ∑ lab : Fin n → Option (Fin m), xiSelLabWeight ζ lab = 1 := by
  let wt : Option (Fin m) → ℝ := fun o =>
    match o with
    | none => 1 - ∑ i : Fin m, ζ i
    | some i => ζ i
  change ∑ lab : Fin n → Option (Fin m), ∏ k : Fin n, wt (lab k) = 1
  rw [← Fintype.prod_sum (fun (_ : Fin n) => wt)]
  refine prod_eq_one fun _ _ => ?_
  rw [Fintype.sum_option]
  dsimp [wt]
  ring

private theorem xiSelAtomJump_pow (w : ℝ) {m : ℕ} (ζ : Fin m → ℝ) (n : ℕ) (x : ℝ) :
    xiSelAtomJump w ζ (fun z => z ^ n) x =
      ∑ lab : Fin n → Option (Fin m), w * xiSelLabWeight ζ lab *
        (x ^ xiSelBlockCount lab - x ^ n) := by
  classical
  let s : ℝ := ∑ i : Fin m, ζ i
  let term (ξ : Fin m → Bool) (o : Option (Fin m)) : ℝ :=
    match o with
    | none => (1 - s) * x
    | some i => if ξ i then ζ i else 0
  have hpow : ∀ ξ : Fin m → Bool,
      ((1 - s) * x + ∑ i : Fin m, if ξ i then ζ i else 0) ^ n =
        ∑ lab : Fin n → Option (Fin m), ∏ k : Fin n, term ξ (lab k) := by
    intro ξ
    have hsum : ((1 - s) * x + ∑ i : Fin m, if ξ i then ζ i else 0) =
        ∑ o : Option (Fin m), term ξ o := by
      rw [Fintype.sum_option]
    rw [hsum]
    conv_lhs => rw [show n = (univ : Finset (Fin n)).card by simp, ← Finset.prod_const]
    exact Fintype.prod_sum (fun (_ : Fin n) => term ξ)
  have hswap :
      (∑ ξ : Fin m → Bool, (∏ i : Fin m, selBern x (ξ i)) *
        ((1 - s) * x + ∑ i : Fin m, if ξ i then ζ i else 0) ^ n) =
      ∑ lab : Fin n → Option (Fin m), xiSelLabWeight ζ lab * x ^ xiSelBlockCount lab := by
    simp_rw [hpow, mul_sum]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun lab _ => ?_
    let S := univ.filter (fun k : Fin n => lab k = none)
    let H := univ.filter (fun i : Fin m => ∃ k : Fin n, lab k = some i)
    have hfactor : ∀ ξ : Fin m → Bool,
        (∏ k : Fin n, term ξ (lab k)) =
          xiSelLabWeight ζ lab * x ^ S.card *
            ∏ i : Fin m, if i ∈ H then (if ξ i then (1 : ℝ) else 0) else 1 := by
      intro ξ
      have h1 : (∏ k : Fin n, term ξ (lab k)) =
          (∏ k : Fin n, match lab k with | none => 1 - s | some i => ζ i) *
          (∏ k : Fin n, match lab k with | none => x | some i => if ξ i then (1 : ℝ) else 0) := by
        rw [← prod_mul_distrib]
        refine prod_congr rfl fun k _ => ?_
        cases hk : lab k with
        | none => rfl
        | some i => simp only [term]; split_ifs <;> ring
      rw [h1]
      have h2 : (∏ k : Fin n, match lab k with
            | none => x | some i => if ξ i then (1 : ℝ) else 0) =
          x ^ S.card * (∏ i : Fin m, if i ∈ H then (if ξ i then (1 : ℝ) else 0) else 1) := by
        have hsplit : (∏ k : Fin n, match lab k with
              | none => x | some i => if ξ i then (1 : ℝ) else 0) =
            (∏ k ∈ S, x) *
            (∏ k ∈ univ.filter (fun k : Fin n => ¬lab k = none),
              match lab k with | none => x | some i => if ξ i then (1 : ℝ) else 0) := by
          rw [← Finset.prod_filter_mul_prod_filter_not (s := univ)
            (p := fun k : Fin n => lab k = none)]
          congr 1
          refine prod_congr rfl fun k hk => ?_
          rw [(mem_filter.mp hk).2]
        rw [hsplit, prod_const]
        congr 1
        by_cases hall : ∀ i ∈ H, ξ i = true
        · have hL : (∏ k ∈ univ.filter (fun k : Fin n => ¬lab k = none),
              match lab k with | none => x | some i => if ξ i then (1 : ℝ) else 0) = 1 := by
            refine prod_eq_one fun k hk => ?_
            cases hlk : lab k with
            | none => exact absurd hlk (mem_filter.mp hk).2
            | some i => simp [hall i (mem_filter.mpr ⟨mem_univ i, ⟨k, hlk⟩⟩)]
          have hR : (∏ i : Fin m, if i ∈ H then (if ξ i then (1 : ℝ) else 0) else 1) = 1 := by
            refine prod_eq_one fun i _ => ?_
            by_cases hi : i ∈ H
            · simp [hi, hall i hi]
            · simp [hi]
          rw [hL, hR]
        · push Not at hall
          obtain ⟨i₀, hi₀H, hξ₀⟩ := hall
          obtain ⟨k₀, hk₀⟩ := (mem_filter.mp hi₀H).2
          have hξf : ξ i₀ = false := Bool.eq_false_iff.mpr hξ₀
          have hL : (∏ k ∈ univ.filter (fun k : Fin n => ¬lab k = none),
              match lab k with | none => x | some i => if ξ i then (1 : ℝ) else 0) = 0 := by
            refine prod_eq_zero (mem_filter.mpr ⟨mem_univ k₀, by simp [hk₀]⟩) ?_
            simp [hk₀, hξf]
          have hR : (∏ i : Fin m, if i ∈ H then (if ξ i then (1 : ℝ) else 0) else 1) = 0 := by
            refine prod_eq_zero (mem_univ i₀) ?_
            simp [hi₀H, hξf]
          rw [hL, hR]
      rw [h2]
      unfold xiSelLabWeight
      ring
    simp_rw [hfactor]
    have hpull : (∑ ξ : Fin m → Bool, (∏ i : Fin m, selBern x (ξ i)) *
        (xiSelLabWeight ζ lab * x ^ S.card *
          ∏ i : Fin m, if i ∈ H then (if ξ i then (1 : ℝ) else 0) else 1)) =
        xiSelLabWeight ζ lab * x ^ S.card *
          ∑ ξ : Fin m → Bool, ∏ i : Fin m,
            selBern x (ξ i) * (if i ∈ H then (if ξ i then (1 : ℝ) else 0) else 1) := by
      rw [mul_sum]
      refine sum_congr rfl fun ξ _ => ?_
      rw [prod_mul_distrib]
      ring
    let g (i : Fin m) (b : Bool) : ℝ :=
      selBern x b * (if i ∈ H then (if b then (1 : ℝ) else 0) else 1)
    rw [hpull]
    change xiSelLabWeight ζ lab * x ^ S.card *
      (∑ ξ : Fin m → Bool, ∏ i : Fin m, g i (ξ i)) = _
    rw [← Fintype.prod_sum g]
    have hH : (∏ i : Fin m, ∑ b : Bool, g i b) = x ^ H.card := by
      have hterm : ∀ i : Fin m, (∑ b : Bool, g i b) = if i ∈ H then x else 1 := by
        intro i
        rw [Fintype.sum_bool]
        by_cases hi : i ∈ H
        · simp [g, hi, selBern]
        · simp only [g, hi, ite_false, mul_one, selBern, ite_true, Bool.false_eq_true]
          ring
      simp_rw [hterm, prod_ite, prod_const_one, prod_const, mul_one,
        Finset.filter_mem_eq_inter, univ_inter]
    rw [hH, xiSelBlockCount, pow_add]
    ring
  unfold xiSelAtomJump
  change w * ((∑ ξ : Fin m → Bool, (∏ i : Fin m, selBern x (ξ i)) *
      ((1 - s) * x + ∑ i : Fin m, if ξ i then ζ i else 0) ^ n) - x ^ n) = _
  rw [hswap]
  have h1 : x ^ n = (∑ lab : Fin n → Option (Fin m), xiSelLabWeight ζ lab) * x ^ n := by
    rw [sum_xiSelLabWeight, one_mul]
  conv_lhs => rw [h1, sum_mul, ← sum_sub_distrib, mul_sum]
  refine sum_congr rfl fun lab _ => by ring

/-- Forward generator-sum action (deleterious allele) for Ξ-FV + selection on `x ↦ x^n`. -/
def xiSelDelAction {ι : Type*} [Fintype ι] {m : ι → ℕ}
    (c0 : ℝ) (w : ι → ℝ) (ζ : ∀ r : ι, Fin (m r) → ℝ) (σ : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  c0 * wfGenerator (fun z => z ^ n) x +
    (∑ r : ι, xiSelAtomJump (w r) (ζ r) (fun z => z ^ n) x) -
    σ * x * (1 - x) * deriv (fun z : ℝ => z ^ n) x

/-- Forward favoured-allele generator-sum action for Ξ-FV + selection on `x ↦ x^n`. -/
def xiSelFavAction {ι : Type*} [Fintype ι] {m : ι → ℕ}
    (c0 : ℝ) (w : ι → ℝ) (ζ : ∀ r : ι, Fin (m r) → ℝ) (σ : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  c0 * wfGenerator (fun z => z ^ n) x +
    (∑ r : ι, xiSelAtomJump (w r) (ζ r) (fun z => z ^ n) x) +
    σ * x * (1 - x) * deriv (fun z : ℝ => z ^ n) x

/-- Dual Ξ-ASG generator on `u : ℕ → ℝ`: Kingman + Ξ-atom mergers + branching at `σ n`. -/
def xiASGDual {ι : Type*} [Fintype ι] {m : ι → ℕ}
    (c0 : ℝ) (w : ι → ℝ) (ζ : ∀ r : ι, Fin (m r) → ℝ) (σ : ℝ) (u : ℕ → ℝ) (n : ℕ) : ℝ :=
  c0 * (n.choose 2 : ℝ) * (u (n - 1) - u n) +
    (∑ r : ι, ∑ lab : Fin n → Option (Fin (m r)),
      w r * xiSelLabWeight (ζ r) lab * (u (xiSelBlockCount lab) - u n)) +
    σ * (n : ℝ) * (u (n + 1) - u n)

/-- Exact generator intertwining for Ξ-Fleming–Viot with selection (generator-sum form).
Source: gonzalez_casanova_spano2018, Prop. 2.9, eq. (17); Prop. 3.8. -/
theorem xi_selection_asg_duality {ι : Type*} [Fintype ι] {m : ι → ℕ}
    (c0 : ℝ) (w : ι → ℝ) (ζ : ∀ r : ι, Fin (m r) → ℝ) (σ : ℝ) (n : ℕ) (x : ℝ) :
    xiSelDelAction c0 w ζ σ n x = xiASGDual c0 w ζ σ (fun k => x ^ k) n := by
  unfold xiSelDelAction xiASGDual
  rw [wfGenerator_pow, coalRate_cast_eq_choose, sub_eq_add_neg, deleteriousDrift_pow]
  simp_rw [xiSelAtomJump_pow]
  ring

/-- Formal refutation of the favoured-allele sign (`+σ x(1-x) f'`) for Ξ-FV + selection:
fails at `n = 1` for every `σ ≠ 0`
and `x ∈ (0, 1)`. -/
theorem xi_selection_favoured_sign_fails {ι : Type*} [Fintype ι] {m : ι → ℕ}
    (c0 : ℝ) (w : ι → ℝ) (ζ : ∀ r : ι, Fin (m r) → ℝ) {σ x : ℝ}
    (hσ : σ ≠ 0) (hx0 : 0 < x) (hx1 : x < 1) :
    xiSelFavAction c0 w ζ σ 1 x ≠ xiASGDual c0 w ζ σ (fun k => x ^ k) 1 := by
  have hblk : ∀ (r : ι) (lab : Fin 1 → Option (Fin (m r))), xiSelBlockCount lab = 1 := by
    intro r lab
    unfold xiSelBlockCount
    cases h : lab 0 with
    | none =>
      have h1 : (univ.filter (fun k : Fin 1 => lab k = none)).card = 1 := by
        have : univ.filter (fun k : Fin 1 => lab k = none) = {0} := by
          ext k; rw [Fin.eq_zero k]; simp [h]
        rw [this, card_singleton]
      have h2 : (univ.filter (fun i : Fin (m r) => ∃ k : Fin 1, lab k = some i)).card = 0 := by
        rw [card_eq_zero, filter_eq_empty_iff]
        intro i _ ⟨k, hk⟩
        rw [Fin.eq_zero k, h] at hk
        cases hk
      omega
    | some j =>
      have h1 : (univ.filter (fun k : Fin 1 => lab k = none)).card = 0 := by
        rw [card_eq_zero, filter_eq_empty_iff]
        intro k _ hk
        rw [Fin.eq_zero k, h] at hk
        cases hk
      have h2 : (univ.filter (fun i : Fin (m r) => ∃ k : Fin 1, lab k = some i)).card = 1 := by
        have : univ.filter (fun i : Fin (m r) => ∃ k : Fin 1, lab k = some i) = {j} := by
          ext i
          simp only [mem_filter, mem_univ, true_and, mem_singleton]
          constructor
          · rintro ⟨k, hk⟩
            rw [Fin.eq_zero k, h] at hk
            exact (Option.some.inj hk).symm
          · rintro rfl
            exact ⟨0, h⟩
        rw [this, card_singleton]
      omega
  have hjump0 : ∀ r : ι, xiSelAtomJump (w r) (ζ r) (fun z => z ^ 1) x = 0 := by
    intro r
    rw [xiSelAtomJump_pow]
    refine sum_eq_zero fun lab _ => ?_
    rw [hblk r lab, sub_self, mul_zero]
  have hdual0 : ∀ r : ι, (∑ lab : Fin 1 → Option (Fin (m r)),
      w r * xiSelLabWeight (ζ r) lab * (x ^ xiSelBlockCount lab - x ^ 1)) = 0 := by
    intro r
    refine sum_eq_zero fun lab _ => ?_
    rw [hblk r lab, sub_self, mul_zero]
  unfold xiSelFavAction xiASGDual
  simp_rw [hjump0, hdual0, sum_const_zero, add_zero]
  rw [wfGenerator_pow]
  have hd : deriv (fun z : ℝ => z ^ 1) x = 1 := by simp
  rw [hd]
  simp only [coalRate, Nat.choose, Nat.cast_zero, mul_zero, zero_mul, zero_add, Nat.cast_one,
    mul_one, pow_one]
  intro heq
  have hpos : 0 < x * (1 - x) := mul_pos hx0 (sub_pos.mpr hx1)
  have hzero : 2 * σ * (x * (1 - x)) = 0 := by linear_combination heq
  rcases mul_eq_zero.mp hzero with h1 | h2
  · exact hσ (by linarith)
  · exact hpos.ne' h2

end Rhone.Coalescent

end
