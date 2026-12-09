/-
Released under Apache 2.0 license as described in the file LICENSE.
Source: sauers2026_descent, LICENSE.
-/
/-
Provenance:
  source: https://github.com/SauersML/Descent
  commit: 28bbf4915b40b80e84ec9354e0bf450b0e4c7120
  path: Descent/Coalescent/ComingDownCriterion.lean, Descent/Coalescent/DecreaseRate.lean,
    Descent/Coalescent/SchweinsbergBound.lean
  license: Apache-2.0
  authors: Sauers
  bib: sauers2026_descent
  declarations: Rhone.Coalescent.ExchangeablePartition.comesDownFromInfinity <-
    Descent.Coalescent.comesDownFromInfinity, Rhone.Coalescent.ExchangeablePartition.decreaseRate <-
    Descent.Coalescent.decreaseRate, Rhone.Coalescent.ExchangeablePartition.sum_inv_diff_ge <-
    Descent.Coalescent.sum_inv_diff_ge, Rhone.Coalescent.ExchangeablePartition.meanTime_le_sum <-
    Descent.Coalescent.meanTime_le_sum, Rhone.Coalescent.ExchangeablePartition.meanTime_bddAbove <-
    Descent.Coalescent.meanTime_bddAbove,
    Rhone.Coalescent.ExchangeablePartition.schweinsberg_comesDownFromInfinity <-
    Descent.Coalescent.schweinsberg_comesDownFromInfinity
  changes: Selected declarations; renamed namespace; ported from Lean v4.24.0; reduced imports;
    Mathlib API names updated; citing docstrings.
-/
module

public import Mathlib.Analysis.PSeries
public import Mathlib.Tactic

/-! # Reciprocal decrease rates and mean descent times -/

@[expose] public section

namespace Rhone.Coalescent.ExchangeablePartition

open Finset

/-- Source: sauers2026_descent, “Descent/Coalescent/ComingDownCriterion.lean:
Descent.Coalescent.comesDownFromInfinity”. -/
def comesDownFromInfinity (γ : ℕ → ℝ) : Prop := Summable fun b : ℕ ↦ 1 / γ (b + 2)

/--
Source: sauers2026_descent, “Descent/Coalescent/DecreaseRate.lean: Descent.Coalescent.decreaseRate”.
-/
noncomputable def decreaseRate (lam : ℕ → ℕ → ℝ) (b : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 2 b, ((k : ℝ) - 1) * (b.choose k : ℝ) * lam b k

/-- Source: sauers2026_descent, “Descent/Coalescent/SchweinsbergBound.lean:
Descent.Coalescent.sum_inv_diff_ge”. -/
theorem sum_inv_diff_ge {gam : ℕ → ℝ} (hpos : ∀ b : ℕ, 2 ≤ b → 0 < gam b)
    (hmono : ∀ i j : ℕ, 2 ≤ i → i ≤ j → gam i ≤ gam j) {c b : ℕ} (hc : 1 ≤ c) (hcb : c ≤ b) :
    ((b : ℝ) - (c : ℝ)) / gam b
      ≤ (∑ j ∈ Finset.Icc 2 b, 1 / gam j) - ∑ j ∈ Finset.Icc 2 c, 1 / gam j := by
  classical
  rcases Nat.eq_or_lt_of_le hcb with hEq | hlt
  · rw [← hEq]
    simp
  · have hb2 : 2 ≤ b := by omega
    have hgb : 0 < gam b := hpos b hb2
    have hsub : Finset.Icc 2 c ⊆ Finset.Icc 2 b := by
      intro x hx
      have := Finset.mem_Icc.mp hx
      exact Finset.mem_Icc.mpr ⟨this.1, by omega⟩
    have hsdiff : Finset.Icc 2 b \ Finset.Icc 2 c = Finset.Icc (c + 1) b := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_Icc]
      omega
    have hsplit : (∑ j ∈ Finset.Icc 2 b, 1 / gam j) - ∑ j ∈ Finset.Icc 2 c, 1 / gam j
        = ∑ j ∈ Finset.Icc (c + 1) b, 1 / gam j := by
      rw [← hsdiff, Finset.sum_sdiff_eq_sub hsub]
    rw [hsplit]
    have hterm : ∀ j ∈ Finset.Icc (c + 1) b, 1 / gam b ≤ 1 / gam j := by
      intro j hj
      have hj' := Finset.mem_Icc.mp hj
      have hj2 : 2 ≤ j := by omega
      exact one_div_le_one_div_of_le (hpos j hj2) (hmono j b hj2 hj'.2)
    have hcard : (Finset.Icc (c + 1) b).card = b - c := by
      rw [Nat.card_Icc]
      omega
    have hlow := Finset.card_nsmul_le_sum (Finset.Icc (c + 1) b) (fun j ↦ 1 / gam j)
      (1 / gam b) hterm
    rw [hcard, nsmul_eq_mul] at hlow
    refine le_trans (le_of_eq ?_) hlow
    have hcast : ((b - c : ℕ) : ℝ) = (b : ℝ) - (c : ℝ) := by
      have : c ≤ b := le_of_lt hlt
      push_cast [Nat.cast_sub this]
      ring
    rw [hcast, div_eq_mul_one_div]

/-- Source: sauers2026_descent, “Descent/Coalescent/SchweinsbergBound.lean:
Descent.Coalescent.meanTime_le_sum”. -/
theorem meanTime_le_sum {h gam lamb : ℕ → ℝ} {p : ℕ → ℕ → ℝ}
    (hpos : ∀ b : ℕ, 2 ≤ b → 0 < gam b) (hmono : ∀ i j : ℕ, 2 ≤ i → i ≤ j → gam i ≤ gam j)
    (hlamb : ∀ b : ℕ, 2 ≤ b → 0 < lamb b)
    (hp0 : ∀ b k : ℕ, 0 ≤ p b k)
    (hp1 : ∀ b : ℕ, 2 ≤ b → ∑ k ∈ Finset.Icc 2 b, p b k = 1)
    (hdrift : ∀ b : ℕ, 2 ≤ b → ∑ k ∈ Finset.Icc 2 b, ((k : ℝ) - 1) * p b k = gam b / lamb b)
    (h1 : h 1 = 0)
    (hrec : ∀ b : ℕ, 2 ≤ b → h b = 1 / lamb b + ∑ k ∈ Finset.Icc 2 b, p b k * h (b - k + 1))
    (b : ℕ) (hb : 1 ≤ b) : h b ≤ ∑ j ∈ Finset.Icc 2 b, 1 / gam j := by
  classical
  induction b using Nat.strong_induction_on with
  | _ b ih =>
    rcases Nat.lt_or_ge b 2 with hb1 | hb2
    · have : b = 1 := by omega
      subst this
      simp [h1]
    · have hstep : ∀ k ∈ Finset.Icc 2 b,
          p b k * h (b - k + 1) ≤ p b k * ∑ j ∈ Finset.Icc 2 (b - k + 1), 1 / gam j := by
        intro k hk
        have hk' := Finset.mem_Icc.mp hk
        have hlt : b - k + 1 < b := by omega
        have hge : 1 ≤ b - k + 1 := by omega
        exact mul_le_mul_of_nonneg_left (ih _ hlt hge) (hp0 b k)
      have hgb : 0 < gam b := hpos b hb2
      have hlb : 0 < lamb b := hlamb b hb2
      set H : ℕ → ℝ := fun c ↦ ∑ j ∈ Finset.Icc 2 c, 1 / gam j with hH
      have hgap : ∀ k ∈ Finset.Icc 2 b,
          p b k * H (b - k + 1) ≤ p b k * H b - p b k * (((k : ℝ) - 1) * (1 / gam b)) := by
        intro k hk
        have hk' := Finset.mem_Icc.mp hk
        have hc1 : 1 ≤ b - k + 1 := by omega
        have hcb : b - k + 1 ≤ b := by omega
        have hd := sum_inv_diff_ge hpos hmono (c := b - k + 1) (b := b) hc1 hcb
        have hcast : (b : ℝ) - ((b - k + 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
          have hbk : b - k + 1 = b + 1 - k := by omega
          rw [hbk]
          have hkb : k ≤ b + 1 := by omega
          push_cast [Nat.cast_sub hkb]
          ring
        rw [hcast] at hd
        have hd' : ((k : ℝ) - 1) * (1 / gam b)
            ≤ (∑ j ∈ Finset.Icc 2 b, 1 / gam j)
              - ∑ j ∈ Finset.Icc 2 (b - k + 1), 1 / gam j := by
          rw [← div_eq_mul_one_div]
          exact hd
        have hres : ((k : ℝ) - 1) * (1 / gam b) ≤ H b - H (b - k + 1) := hd'
        nlinarith [hp0 b k]
      have hsum : ∑ k ∈ Finset.Icc 2 b, p b k * h (b - k + 1)
          ≤ ∑ k ∈ Finset.Icc 2 b, (p b k * H b - p b k * (((k : ℝ) - 1) * (1 / gam b))) := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        exact le_trans (hstep k hk) (hgap k hk)
      have hexp : ∑ k ∈ Finset.Icc 2 b, (p b k * H b - p b k * (((k : ℝ) - 1) * (1 / gam b)))
          = (∑ k ∈ Finset.Icc 2 b, p b k) * H b
            - (∑ k ∈ Finset.Icc 2 b, ((k : ℝ) - 1) * p b k) * (1 / gam b) := by
        rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hexp, hp1 b hb2, hdrift b hb2, one_mul] at hsum
      have hcancel : gam b / lamb b * (1 / gam b) = 1 / lamb b := by
        field_simp
      rw [hcancel] at hsum
      rw [hrec b hb2]
      have : H b = ∑ j ∈ Finset.Icc 2 b, 1 / gam j := rfl
      linarith

/-- Source: sauers2026_descent, “Descent/Coalescent/SchweinsbergBound.lean:
Descent.Coalescent.meanTime_bddAbove”. -/
theorem meanTime_bddAbove {h gam lamb : ℕ → ℝ} {p : ℕ → ℕ → ℝ}
    (hpos : ∀ b : ℕ, 2 ≤ b → 0 < gam b) (hmono : ∀ i j : ℕ, 2 ≤ i → i ≤ j → gam i ≤ gam j)
    (hlamb : ∀ b : ℕ, 2 ≤ b → 0 < lamb b)
    (hp0 : ∀ b k : ℕ, 0 ≤ p b k)
    (hp1 : ∀ b : ℕ, 2 ≤ b → ∑ k ∈ Finset.Icc 2 b, p b k = 1)
    (hdrift : ∀ b : ℕ, 2 ≤ b → ∑ k ∈ Finset.Icc 2 b, ((k : ℝ) - 1) * p b k = gam b / lamb b)
    (h1 : h 1 = 0)
    (hrec : ∀ b : ℕ, 2 ≤ b → h b = 1 / lamb b + ∑ k ∈ Finset.Icc 2 b, p b k * h (b - k + 1))
    (hcdi : comesDownFromInfinity gam) :
    ∀ b, 1 ≤ b → h b ≤ ∑' i : ℕ, 1 / gam (i + 2) := by
  classical
  intro b hb
  refine le_trans (meanTime_le_sum hpos hmono hlamb hp0 hp1 hdrift h1 hrec b hb) ?_
  have hreindex : ∑ j ∈ Finset.Icc 2 b, 1 / gam j
      = ∑ i ∈ Finset.range (b - 1), 1 / gam (i + 2) := by
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
    have hr : b + 1 - 2 = b - 1 := by omega
    rw [hr]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Nat.add_comm]
  rw [hreindex]
  have hnn : ∀ i : ℕ, 0 ≤ 1 / gam (i + 2) := by
    intro i
    have := hpos (i + 2) (by omega)
    positivity
  exact Summable.sum_le_tsum _ (fun i _ ↦ hnn i) hcdi

/-- Source: sauers2026_descent, “Descent/Coalescent/SchweinsbergBound.lean:
Descent.Coalescent.schweinsberg_comesDownFromInfinity”. -/
theorem schweinsberg_comesDownFromInfinity {h lamb : ℕ → ℝ} {lam : ℕ → ℕ → ℝ} {p : ℕ → ℕ → ℝ}
    (hpos : ∀ b : ℕ, 2 ≤ b → 0 < decreaseRate lam b)
    (hmono : ∀ i j : ℕ, 2 ≤ i → i ≤ j → decreaseRate lam i ≤ decreaseRate lam j)
    (hlamb : ∀ b : ℕ, 2 ≤ b → 0 < lamb b)
    (hp0 : ∀ b k : ℕ, 0 ≤ p b k)
    (hp1 : ∀ b : ℕ, 2 ≤ b → ∑ k ∈ Finset.Icc 2 b, p b k = 1)
    (hdrift : ∀ b : ℕ, 2 ≤ b →
      ∑ k ∈ Finset.Icc 2 b, ((k : ℝ) - 1) * p b k = decreaseRate lam b / lamb b)
    (h1 : h 1 = 0)
    (hrec : ∀ b : ℕ, 2 ≤ b → h b = 1 / lamb b + ∑ k ∈ Finset.Icc 2 b, p b k * h (b - k + 1))
    (hcdi : comesDownFromInfinity (decreaseRate lam)) :
    ∃ M : ℝ, ∀ b, 1 ≤ b → h b ≤ M :=
  ⟨_, meanTime_bddAbove hpos hmono hlamb hp0 hp1 hdrift h1 hrec hcdi⟩

end Rhone.Coalescent.ExchangeablePartition
