module

public import Rhone.MarkovChain.FinChain
public import Rhone.MarkovChain.EffectiveSize

/-! # A two-age diploid model with disjoint ancestral phases -/

@[expose] public section

namespace Rhone.MarkovChain.DiploidTwoAgeCohorts

inductive Pair where
  | newborn | adult | split | merged
  deriving DecidableEq

open Pair

instance : Fintype Pair where
  elems := {newborn, adult, split, merged}
  complete x := by cases x <;> decide

private theorem sum_pair (g : Pair → ℝ) :
    (∑ x, g x) = g newborn + g adult + g split + g merged := by
  change (∑ x ∈ ({newborn, adult, split, merged} : Finset Pair), g x) = _
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

def row (q : ℝ) : Pair → Pair → ℝ
  | newborn, adult => 1-q
  | newborn, merged => q
  | adult, newborn => 1
  | split, split => 1
  | merged, merged => 1
  | _, _ => 0

noncomputable def chain (N : ℕ) (hN : 0 < N) : FinChain Pair where
  P := row (1 / (2 * (N : ℝ)))
  nonneg := by
    have h : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hq : (1 : ℝ) / (2 * (N : ℝ)) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    intro x y
    cases x <;> cases y <;> simp only [row] <;> first | exact sub_nonneg.mpr hq | positivity
  row_sum := by
    intro x
    cases x <;> simp [sum_pair, row]

def nonmerged : Pair → ℝ
  | merged => 0
  | _ => 1

theorem annual_step (N : ℕ) (hN : 0 < N) (g : Pair → ℝ) :
    let C := chain N hN
    C.expect g newborn = (1 - 1 / (2 * (N : ℝ))) * g adult + (1 / (2 * (N : ℝ))) * g merged ∧
    C.expect g adult = g newborn ∧ C.expect g split = g split ∧ C.expect g merged = g merged := by
  simp [FinChain.expect_apply, chain, sum_pair, row]

theorem nonidentity_even (N : ℕ) (hN : 0 < N) (t : ℕ) :
    let C := chain N hN
    let q := (1 : ℝ) / (2 * (N : ℝ))
    C.expectN (2*t) nonmerged newborn = (1-q)^t ∧
    C.expectN (2*t) nonmerged adult = (1-q)^t ∧
    C.expectN (2*t) nonmerged split = 1 ∧ C.expectN (2*t) nonmerged merged = 0 := by
  dsimp only
  induction t with
  | zero => simp [nonmerged]
  | succ t ih =>
      rw [show 2*(t+1)=2*t+1+1 by omega, FinChain.expectN_succ, FinChain.expectN_succ]
      rw [(annual_step N hN _).1, (annual_step N hN _).2.1,
        (annual_step N hN _).2.1, (annual_step N hN _).1,
        (annual_step N hN _).2.2.1, (annual_step N hN _).2.2.1,
        (annual_step N hN _).2.2.2, (annual_step N hN _).2.2.2]
      simp only [ih.1, ih.2.1, ih.2.2.1, ih.2.2.2, mul_zero, add_zero]
      exact ⟨mul_comm _ _, mul_comm _ _, trivial, (annual_step N hN _).2.2.2.trans ih.2.2.2⟩

theorem no_common_generation_multiplier (N : ℕ) (hN : 0 < N) :
    ¬ ∃ r : ℝ, ∀ x : Pair, x ≠ merged → (chain N hN).expectN 2 nonmerged x = r := by
  rintro ⟨r, hr⟩
  have hn := hr newborn (by decide)
  have hs := hr split (by decide)
  have h := nonidentity_even N hN 1
  dsimp only at h
  rw [h.1, pow_one] at hn
  rw [h.2.2.1] at hs
  have hp : (0 : ℝ) < 1/(2*(N : ℝ)) := by positivity
  linarith

theorem cohort_generation_effective (N : ℕ) (hN : 0 < N) :
    EffectiveSize.eigenvalueEffective (1 - 1/(2*(N : ℝ))) = N :=
  EffectiveSize.eigenvalue_effective_diploid hN

end Rhone.MarkovChain.DiploidTwoAgeCohorts
