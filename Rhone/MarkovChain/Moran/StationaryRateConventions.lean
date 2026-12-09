/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.MarkovChain.Moran.FertilityStationary
public import Mathlib.Tactic.FinCases

/-! # Continuous Moran rates and discrete birth-mutation conventions -/

@[expose] public section
noncomputable section

namespace Rhone.MarkovChain.MoranStationaryRates

open Finset MoranFertility

variable {N K : ℕ}

def durrettRateModel (s μ : Fin K → ℝ) (hs : ∀ j, s j < 1) (hμ : ∀ j, 0 < μ j) :
    RateChain (AlleleCounts N K) :=
  model (fertility s) (fun j => N * μ j)
    (fun j => by unfold fertility; linarith [hs j])
    (fun j => mul_nonneg (Nat.cast_nonneg _) (hμ j).le)

theorem durrettRateModel_transfer (hN : 0 < N) (s μ : Fin K → ℝ)
    (hs : ∀ j, s j < 1) (hμ : ∀ j, 0 < μ j)
    {x y : AlleleCounts N K} {i j : Fin K} (h : transfer x y i j) :
    (durrettRateModel s μ hs hμ).Q x y =
      x.val i * (x.val j * (1 - s j) / (2 * N) + μ j) := by
  unfold durrettRateModel
  rw [model_Q_of_transfer _ _ _ _ h]
  unfold intensity fertility
  field_simp [Nat.cast_ne_zero.mpr hN.ne']
  ring

/-- Source: durrett2008, sec. 8.1.2, Thm. 8.4, eq. (8.4), pp. 318–319. -/
theorem durrett_fertility_stationary [Nonempty (AlleleCounts N K)]
    (hN : 0 < N) (s μ : Fin K → ℝ) (hs : ∀ j, s j < 1) (hμ : ∀ j, 0 < μ j) :
    let M := durrettRateModel (N := N) s μ hs hμ
    let π := sourceStationary (N := N) s (fun j => N * μ j)
    M.IsStationary π ∧ ∀ p, M.IsStationary p → p = π := by
  exact fertilitySelection_sourceStationary s (fun j => N * μ j) hs
    (fun j => mul_pos (Nat.cast_pos.mpr hN) (hμ j)) hN

/-- Source: durrett2008, sec. 8.1.2, Thm. 8.4, eq. (8.4), pp. 318–319. -/
theorem durrett_neutral_stationary [Nonempty (AlleleCounts N K)]
    (hN : 0 < N) (μ : Fin K → ℝ) (hμ : ∀ j, 0 < μ j) :
    let M := durrettRateModel (N := N) (fun _ => 0) μ (fun _ => by norm_num) hμ
    let π := sourceStationary (N := N) (fun _ => 0) (fun j => N * μ j)
    M.IsStationary π ∧ ∀ p, M.IsStationary p → p = π :=
  durrett_fertility_stationary hN (fun _ => 0) μ (fun _ => by norm_num) hμ

def newbornA (N : ℕ) (u v r : ℝ) (i : ℕ) : ℝ :=
  (r * i * (1 - u) + ((N : ℝ) - i) * v) / (r * i + ((N : ℝ) - i))

def birthMutationUp (N : ℕ) (u v r : ℝ) (i : ℕ) : ℝ :=
  newbornA N u v r i * ((N : ℝ) - i) / N

def birthMutationDown (N : ℕ) (u v r : ℝ) (i : ℕ) : ℝ :=
  (1 - newbornA N u v r i) * i / N

def birthMutationRow (N : ℕ) (u v r : ℝ) (i j : Fin (N + 1)) : ℝ :=
  (if j = i then 1 - birthMutationUp N u v r i - birthMutationDown N u v r i else 0) +
  (if j.val = i.val + 1 then birthMutationUp N u v r i else 0) +
  (if i.val = j.val + 1 then birthMutationDown N u v r i else 0)

private theorem neutral_three_cut
    (p : Fin 4 → ℝ)
    (h : ∀ j, ∑ i, p i * birthMutationRow 3 (1 / 10) (1 / 5) 1 i j = p j) :
    p 1 = (18 / 17) * p 0 := by
  have h0 := h 0
  norm_num [Fin.sum_univ_succ, birthMutationRow, birthMutationUp, birthMutationDown, newbornA] at h0
  linarith

/-- Source: durrett2008, sec. 8.1.2, eq. (8.4), pp. 318–319. -/
theorem birthMutation_neutral_SM1
    (p : Fin 4 → ℝ) (hp : 0 < p 0)
    (h : ∀ j, ∑ i, p i * birthMutationRow 3 (1 / 10) (1 / 5) 1 i j = p j) :
    p 1 ≠ (18 / 13) * p 0 := by
  intro he
  linarith [neutral_three_cut p h]

private theorem selected_five_cuts
    (p : Fin 6 → ℝ)
    (h : ∀ j, ∑ i, p i * birthMutationRow 5 (1 / 10) (1 / 5) (3 / 2) i j = p j) :
    p 1 = (110 / 67) * p 0 ∧ p 2 = (172 / 99) * p 1 ∧
      p 3 = (143 / 82) * p 2 ∧ p 4 = (89 / 52) * p 3 := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  norm_num [Fin.sum_univ_succ, birthMutationRow, birthMutationUp, birthMutationDown,
    newbornA] at h0 h1 h2 h3
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private theorem cancel_step {x y a b r : ℝ} (hx : 0 < x)
    (hy : y = r * x) (h : y * a = x * b) : r * a = b := by
  apply mul_left_cancel₀ hx.ne'
  calc
    x * (r * a) = y * a := by rw [hy]; ring
    _ = x * b := h

/-- Source: durrett2008, sec. 8.1.2, eq. (8.4), pp. 318–319. -/
theorem birthMutation_selected_SM2
    (p : Fin 6 → ℝ) (hp : ∀ i, 0 < p i)
    (h : ∀ j, ∑ i, p i * birthMutationRow 5 (1 / 10) (1 / 5) (3 / 2) i j = p j) :
    ¬ ∃ A B β : ℝ,
      p 1 * (β + 4) = p 0 * (5 * A) ∧
      p 2 * (2 * (β + 3)) = p 1 * (4 * (A + B)) ∧
      p 3 * (3 * (β + 2)) = p 2 * (3 * (A + 2 * B)) ∧
      p 4 * (4 * (β + 1)) = p 3 * (2 * (A + 3 * B)) := by
  rintro ⟨A, B, β, e0, e1, e2, e3⟩
  obtain ⟨r0, r1, r2, r3⟩ := selected_five_cuts p h
  have q0 := cancel_step (hp 0) r0 e0
  have q1 := cancel_step (hp 1) r1 e1
  have q2 := cancel_step (hp 2) r2 e2
  have q3 := cancel_step (hp 3) r3 e3
  linarith

def scaledSiteWeight (a b : ℝ) (n : ℕ) : ℝ :=
  ∏ k ∈ range n, (a + b * k) / ((k : ℝ) + 1)

def scaledBiallelicWeight (N : ℕ) (A B β : ℝ) (i : ℕ) : ℝ :=
  scaledSiteWeight A B i * scaledSiteWeight β 1 (N - i)

private theorem scaledSiteWeight_step (a b : ℝ) (n : ℕ) :
    scaledSiteWeight a b (n + 1) * ((n : ℝ) + 1) =
      scaledSiteWeight a b n * (a + b * n) := by
  unfold scaledSiteWeight
  rw [prod_range_succ]
  have h : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp

private theorem scaledBiallelicWeight_step {N i : ℕ} (hi : i < N) (c A B β : ℝ) :
    (c * scaledBiallelicWeight N A B β (i + 1)) *
        (((i : ℝ) + 1) * (β + (N - (i + 1) : ℕ))) =
      (c * scaledBiallelicWeight N A B β i) *
        (((N - i : ℕ) : ℝ) * (A + B * i)) := by
  let k := N - (i + 1)
  have hk : N - i = k + 1 := by dsimp [k]; omega
  unfold scaledBiallelicWeight
  rw [hk, Nat.cast_add, Nat.cast_one]
  change _ * (((i : ℝ) + 1) * (β + k)) = _
  calc
    _ = c * (scaledSiteWeight A B (i + 1) * ((i : ℝ) + 1)) *
        (scaledSiteWeight β 1 k * (β + 1 * k)) := by ring
    _ = c * (scaledSiteWeight A B i * (A + B * i)) *
        (scaledSiteWeight β 1 (k + 1) * ((k : ℝ) + 1)) := by
      rw [scaledSiteWeight_step A B i, scaledSiteWeight_step β 1 k]
    _ = _ := by ring

/-- Source: durrett2008, sec. 8.1.2, eq. (8.4), pp. 318–319. -/
theorem birthMutation_neutral_not_durrett_product
    (p : Fin 4 → ℝ) (hp : 0 < p 0)
    (h : ∀ j, ∑ i, p i * birthMutationRow 3 (1 / 10) (1 / 5) 1 i j = p j) :
    ¬ ∃ c : ℝ, ∀ i, p i = c * scaledBiallelicWeight 3 (6 / 5) 1 (3 / 5) i := by
  rintro ⟨c, hc⟩
  apply birthMutation_neutral_SM1 p hp h
  rw [hc 1, hc 0]
  have he := scaledBiallelicWeight_step (N := 3) (i := 0) (by decide) c
    (6 / 5) 1 (3 / 5)
  norm_num at he ⊢
  linarith

/-- Source: durrett2008, sec. 8.1.2, eq. (8.4), pp. 318–319. -/
theorem birthMutation_selected_not_durrett_product
    (p : Fin 6 → ℝ) (hp : ∀ i, 0 < p i)
    (h : ∀ j, ∑ i, p i * birthMutationRow 5 (1 / 10) (1 / 5) (3 / 2) i j = p j) :
    ¬ ∃ c α β w : ℝ, ∀ i, p i = c * scaledBiallelicWeight 5 (w * α) w β i := by
  rintro ⟨c, α, β, w, hc⟩
  apply birthMutation_selected_SM2 p hp h
  refine ⟨w * α, w, β, ?_, ?_, ?_, ?_⟩
  · rw [hc 1, hc 0]
    simpa using scaledBiallelicWeight_step (N := 5) (i := 0) (by decide) c (w * α) w β
  · rw [hc 2, hc 1]
    have he := scaledBiallelicWeight_step (N := 5) (i := 1) (by decide) c (w * α) w β
    norm_num [mul_comm w] at he ⊢
    exact he
  · rw [hc 3, hc 2]
    have he := scaledBiallelicWeight_step (N := 5) (i := 2) (by decide) c (w * α) w β
    norm_num [mul_comm w] at he ⊢
    exact he
  · rw [hc 4, hc 3]
    have he := scaledBiallelicWeight_step (N := 5) (i := 3) (by decide) c (w * α) w β
    norm_num [mul_comm w] at he ⊢
    exact he

theorem birthMutation_neutral_SM1_law :
    let p : Fin 4 → ℝ := ![85 / 552, 90 / 552, 117 / 552, 260 / 552]
    (∀ i, 0 < p i) ∧ (∑ i, p i) = 1 ∧
      ∀ j, ∑ i, p i * birthMutationRow 3 (1 / 10) (1 / 5) 1 i j = p j := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num
  · norm_num [Fin.sum_univ_succ]
  · intro j
    fin_cases j <;>
      norm_num [Fin.sum_univ_succ, birthMutationRow, birthMutationUp, birthMutationDown, newbornA]

theorem birthMutation_selected_SM2_law :
    let p : Fin 6 → ℝ :=
      ![24723 / 806074, 40590 / 806074, 70520 / 806074,
        122980 / 806074, 210485 / 806074, 336776 / 806074]
    (∀ i, 0 < p i) ∧ (∑ i, p i) = 1 ∧
      ∀ j, ∑ i, p i * birthMutationRow 5 (1 / 10) (1 / 5) (3 / 2) i j = p j := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num
  · norm_num [Fin.sum_univ_succ]
  · intro j
    fin_cases j <;>
      norm_num [Fin.sum_univ_succ, birthMutationRow, birthMutationUp, birthMutationDown, newbornA]

end Rhone.MarkovChain.MoranStationaryRates
