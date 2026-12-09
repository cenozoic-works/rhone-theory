/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.Structured.IsolatedRecombiningMoranDuality
public import Rhone.LinearAlgebra.MatrixPowerLimitSequence
public import Rhone.MarkovChain.JumpProcesses.PathLawFiniteDim
public import Rhone.MarkovChain.Semigroup
public import Rhone.MarkovChain.RateScale

/-!
# Scaling limit of the two-locus Moran ancestral partitioning process to the marginal ARG

Source: esser_probst_baake2016, Prop. 2, p. 14 and Def. 2, pp. 13–14. -/

@[expose] public section

namespace Rhone.Coalescent

open Finset Filter Topology Asymptotics Matrix MeasureTheory MarkovChain
open Rhone.Coalescent.IsolatedRecombiningMoranDuality

section FiniteTransition

variable {N : ℕ}

private theorem partitionChain_P_eq_sum_events (hN : 2 ≤ N) (r : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1)
    (a b : Bool) :
    (partitionChain hN r h0 h1).P a b =
      ∑ e : Event N, eventWeight N r e *
        (if partitionOf (ancestralUpdate (representative hN a) e) = b then 1 else 0) := by
  classical
  have hpos : 0 < N := by omega
  have hL := (carrier_lumpable hpos r h0 h1).lumps_lump (representative hN a) b
  rw [partitionOf_representative] at hL
  change ((carrierChain hpos r h0 h1).lump partitionOf).P a b = _
  rw [← hL]
  have hexp : (carrierChain hpos r h0 h1).expect
      (fun y => if partitionOf y = b then (1 : ℝ) else 0) (representative hN a) =
      ∑ y ∈ univ.filter (fun y => partitionOf y = b),
        (carrierChain hpos r h0 h1).P (representative hN a) y := by
    rw [FinChain.expect_apply]
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_filter]
  rw [← hexp, carrierChain, FinChain.expect_ofWeightedUpdate]

/-- Exact one-step split probability `P(true, false) = r (N - 1) / N^2` of the two-locus
    Moran ancestral partitioning chain.
    Source: esser_probst_baake2016, Def. 2, pp. 13–14. -/
theorem partitionChain_P_true_false (hN : 2 ≤ N) (r : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    (partitionChain hN r h0 h1).P true false = r * ((N : ℝ) - 1) / (N : ℝ) ^ 2 := by
  classical
  have hNp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN0 : (N : ℝ) ≠ 0 := hNp.ne'
  rw [partitionChain_P_eq_sum_events hN r h0 h1 true false, Fintype.sum_sum_type]
  have hleft : ∑ e : Fin N × Fin N, eventWeight N r (.inl e) *
      (if partitionOf (ancestralUpdate (representative hN true) (.inl e)) = false
        then (1 : ℝ) else 0) = 0 := by
    refine Finset.sum_eq_zero fun e _ => ?_
    simp [representative, ancestralUpdate, partitionOf]
  have hright : ∑ e : Fin N × Fin N × Fin N, eventWeight N r (.inr e) *
      (if partitionOf (ancestralUpdate (representative hN true) (.inr e)) = false
        then (1 : ℝ) else 0) = r * ((N : ℝ) - 1) / (N : ℝ) ^ 2 := by
    let z0 : Fin N := ⟨0, by omega⟩
    have hinner : ∀ k p q : Fin N,
        (if partitionOf (ancestralUpdate (representative hN true) (.inr (k, p, q))) = false
          then (1 : ℝ) else 0) =
        if k = z0 ∧ p ≠ q then 1 else 0 := by
      intro k p q
      by_cases hk : k = z0
      · subst hk
        simp [representative, ancestralUpdate, partitionOf, z0]
      · have hne : z0 ≠ k := fun h => hk h.symm
        simp [representative, ancestralUpdate, partitionOf, z0, hk, hne]
    simp only [Fintype.sum_prod_type, eventWeight, hinner]
    simp_rw [← Finset.mul_sum]
    have hcard : ∑ k : Fin N, ∑ p : Fin N, ∑ q : Fin N,
        (if k = z0 ∧ p ≠ q then (1 : ℝ) else 0) = (N : ℝ) * ((N : ℝ) - 1) := by
      rw [Finset.sum_eq_single z0]
      · simp only [true_and]
        have hp : ∀ p : Fin N,
            (∑ q : Fin N, if p ≠ q then (1 : ℝ) else 0) = (N : ℝ) - 1 := by
          intro p
          have hsplit : (∑ q : Fin N, (if p ≠ q then (1 : ℝ) else 0)) +
              (∑ q : Fin N, (if p = q then (1 : ℝ) else 0)) = (N : ℝ) := by
            rw [← Finset.sum_add_distrib]
            have hall : ∀ q : Fin N,
                (if p ≠ q then (1 : ℝ) else 0) + (if p = q then (1 : ℝ) else 0) = 1 := by
              intro q; by_cases h : p = q <;> simp [h]
            rw [Finset.sum_congr rfl fun q _ => hall q]
            simp
          have h1' : (∑ q : Fin N, if p = q then (1 : ℝ) else 0) = 1 := by
            simp [Finset.sum_ite_eq]
          linarith
        simp_rw [hp]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      · intro k _ hk
        simp [hk]
      · intro h; exact absurd (Finset.mem_univ z0) h
    rw [hcard, div_mul_eq_mul_div, div_eq_div_iff (pow_ne_zero 3 hN0) (pow_ne_zero 2 hN0)]
    ring
  rw [hleft, zero_add, hright]

/-- Exact one-step coalescence probability `P(false, true) = 2 / N^2` of the two-locus
    Moran ancestral partitioning chain, independent of `r`.
    Source: esser_probst_baake2016, Def. 2, pp. 13–14. -/
theorem partitionChain_P_false_true (hN : 2 ≤ N) (r : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    (partitionChain hN r h0 h1).P false true = 2 / (N : ℝ) ^ 2 := by
  classical
  have hNp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN0 : (N : ℝ) ≠ 0 := hNp.ne'
  let z0 : Fin N := ⟨0, by omega⟩
  let z1 : Fin N := ⟨1, by omega⟩
  have h01 : z0 ≠ z1 := by simp [z0, z1, Fin.ext_iff]
  rw [partitionChain_P_eq_sum_events hN r h0 h1 false true, Fintype.sum_sum_type]
  have hleft : ∑ e : Fin N × Fin N, eventWeight N r (.inl e) *
      (if partitionOf (ancestralUpdate (representative hN false) (.inl e)) = true
        then (1 : ℝ) else 0) = 2 * (1 - r) / (N : ℝ) ^ 2 := by
    have hcond : ∀ k p : Fin N,
        (if partitionOf (ancestralUpdate (representative hN false) (.inl (k, p))) = true
          then (1 : ℝ) else 0) =
        (if k = z0 ∧ p = z1 then (1 : ℝ) else 0) + (if k = z1 ∧ p = z0 then (1 : ℝ) else 0) := by
      intro k p
      by_cases hk0 : k = z0
      · subst hk0
        simp [representative, ancestralUpdate, partitionOf, z0, z1, h01, h01.symm]
      · by_cases hk1 : k = z1
        · subst hk1
          simp [representative, ancestralUpdate, partitionOf, z0, z1, h01, h01.symm, eq_comm]
        · have hne0 : z0 ≠ k := fun h => hk0 h.symm
          have hne1 : z1 ≠ k := fun h => hk1 h.symm
          simp [representative, ancestralUpdate, partitionOf, z0, z1, hk0, hk1, hne0, hne1, h01]
    simp only [Fintype.sum_prod_type, eventWeight, hcond]
    simp_rw [← Finset.mul_sum]
    have hc1 : (∑ k : Fin N, ∑ p : Fin N,
        ((if k = z0 ∧ p = z1 then (1 : ℝ) else 0) +
          (if k = z1 ∧ p = z0 then (1 : ℝ) else 0))) = 2 := by
      simp_rw [Finset.sum_add_distrib]
      have ha : (∑ k : Fin N, ∑ p : Fin N, if k = z0 ∧ p = z1 then (1 : ℝ) else 0) = 1 := by
        rw [Finset.sum_eq_single z0]
        · simp [Finset.sum_ite_eq']
        · intro k _ hk; simp [hk]
        · intro h; exact absurd (Finset.mem_univ z0) h
      have hb : (∑ k : Fin N, ∑ p : Fin N, if k = z1 ∧ p = z0 then (1 : ℝ) else 0) = 1 := by
        rw [Finset.sum_eq_single z1]
        · simp [Finset.sum_ite_eq']
        · intro k _ hk; simp [hk]
        · intro h; exact absurd (Finset.mem_univ z1) h
      rw [ha, hb]; norm_num
    rw [hc1]; ring
  have hright : ∑ e : Fin N × Fin N × Fin N, eventWeight N r (.inr e) *
      (if partitionOf (ancestralUpdate (representative hN false) (.inr e)) = true
        then (1 : ℝ) else 0) = 2 * r / (N : ℝ) ^ 2 := by
    have hcond : ∀ k p q : Fin N,
        (if partitionOf (ancestralUpdate (representative hN false) (.inr (k, p, q))) = true
          then (1 : ℝ) else 0) =
        (if k = z0 ∧ p = z1 then (1 : ℝ) else 0) + (if k = z1 ∧ q = z0 then (1 : ℝ) else 0) := by
      intro k p q
      by_cases hk0 : k = z0
      · subst hk0
        simp [representative, ancestralUpdate, partitionOf, z0, z1, h01, h01.symm]
      · by_cases hk1 : k = z1
        · subst hk1
          simp [representative, ancestralUpdate, partitionOf, z0, z1, h01, h01.symm, eq_comm]
        · have hne0 : z0 ≠ k := fun h => hk0 h.symm
          have hne1 : z1 ≠ k := fun h => hk1 h.symm
          simp [representative, ancestralUpdate, partitionOf, z0, z1, hk0, hk1, hne0, hne1, h01]
    simp only [Fintype.sum_prod_type, eventWeight, hcond]
    have hpull : ∑ k : Fin N, ∑ p : Fin N, ∑ q : Fin N,
        r / (N : ℝ) ^ 3 *
          ((if k = z0 ∧ p = z1 then (1 : ℝ) else 0) +
            (if k = z1 ∧ q = z0 then (1 : ℝ) else 0)) =
        r / (N : ℝ) ^ 3 * ∑ k : Fin N, ∑ p : Fin N, ∑ q : Fin N,
          ((if k = z0 ∧ p = z1 then (1 : ℝ) else 0) +
            (if k = z1 ∧ q = z0 then (1 : ℝ) else 0)) := by
      simp_rw [← Finset.mul_sum]
    rw [hpull]
    have hc2 : (∑ k : Fin N, ∑ p : Fin N, ∑ q : Fin N,
        ((if k = z0 ∧ p = z1 then (1 : ℝ) else 0) +
          (if k = z1 ∧ q = z0 then (1 : ℝ) else 0))) = 2 * (N : ℝ) := by
      simp_rw [Finset.sum_add_distrib]
      have ha : (∑ k : Fin N, ∑ p : Fin N, ∑ _q : Fin N,
          if k = z0 ∧ p = z1 then (1 : ℝ) else 0) = (N : ℝ) := by
        rw [Finset.sum_eq_single z0]
        · rw [Finset.sum_eq_single z1]
          · simp
          · intro p _ hp; simp [hp]
          · intro h; exact absurd (Finset.mem_univ z1) h
        · intro k _ hk; simp [hk]
        · intro h; exact absurd (Finset.mem_univ z0) h
      have hb : (∑ k : Fin N, ∑ _p : Fin N, ∑ q : Fin N,
          if k = z1 ∧ q = z0 then (1 : ℝ) else 0) = (N : ℝ) := by
        rw [Finset.sum_eq_single z1]
        · simp [Finset.sum_ite_eq']
        · intro k _ hk; simp [hk]
        · intro h; exact absurd (Finset.mem_univ z1) h
      rw [ha, hb]; ring
    rw [hc2]
    field_simp
  rw [hleft, hright]
  ring

theorem partitionChain_P_true_true (hN : 2 ≤ N) (r : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    (partitionChain hN r h0 h1).P true true = 1 - r * ((N : ℝ) - 1) / (N : ℝ) ^ 2 := by
  have hsum := (partitionChain hN r h0 h1).row_sum true
  rw [Fintype.sum_bool, partitionChain_P_true_false hN r h0 h1] at hsum
  linarith

theorem partitionChain_P_false_false (hN : 2 ≤ N) (r : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    (partitionChain hN r h0 h1).P false false = 1 - 2 / (N : ℝ) ^ 2 := by
  have hsum := (partitionChain hN r h0 h1).row_sum false
  rw [Fintype.sum_bool, partitionChain_P_false_true hN r h0 h1] at hsum
  linarith

end FiniteTransition

/-- Generator `Theta''` of the two-locus marginal ancestral recombination graph on
    `Bool` (`true` = linked `{{0,1}}`, `false` = unlinked `{{0},{1}}`), with pair
    coalescence rate `1` and split rate `ρ / 2`.
    Source: esser_probst_baake2016, Prop. 2, p. 14 and Def. 2, pp. 13–14. -/
noncomputable def twoLocusMarginalARG (ρ : ℝ) (hρ : 0 ≤ ρ) : RateChain Bool where
  Q a b := match a, b with
    | true, true => -(ρ / 2)
    | true, false => ρ / 2
    | false, true => 1
    | false, false => -1
  off_diag_nonneg a b hab := by
    cases a <;> cases b
    · exact absurd rfl hab
    · norm_num
    · linarith
    · exact absurd rfl hab
  row_sum a := by
    cases a <;> simp

section Limit

variable (N : ℕ → ℕ) (hN2 : ∀ m, 2 ≤ N m) (r : ℕ → ℝ) (hr0 : ∀ m, 0 ≤ r m) (hr1 : ∀ m, r m ≤ 1)

theorem moran_recombination_expansion
    (hN : Tendsto (fun m => (N m : ℝ)) atTop atTop) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hr : Tendsto (fun m => (N m : ℝ) * r m) atTop (𝓝 ρ)) (a b : Bool) :
    (fun m => (partitionChain (hN2 m) (r m) (hr0 m) (hr1 m)).P a b -
        (1 : Matrix Bool Bool ℝ) a b -
        (2 / (N m : ℝ) ^ 2) * (twoLocusMarginalARG ρ hρ).Q a b) =o[atTop]
      (fun m => 2 / (N m : ℝ) ^ 2) := by
  have hinv : Tendsto (fun m => 1 - 1 / (N m : ℝ)) atTop (𝓝 1) := by
    have h0 : Tendsto (fun m => 1 / (N m : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hN
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
  have hrate : Tendsto (fun m => ((N m : ℝ) * r m * (1 - 1 / (N m : ℝ)) - ρ) / 2)
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun m => (N m : ℝ) * r m * (1 - 1 / (N m : ℝ))) atTop (𝓝 (ρ * 1)) :=
      hr.mul hinv
    rw [mul_one] at h1
    simpa only [sub_self, zero_div] using (h1.sub (tendsto_const_nhds (x := ρ))).div_const 2
  have htf : ∀ m, (partitionChain (hN2 m) (r m) (hr0 m) (hr1 m)).P true false -
      (1 : Matrix Bool Bool ℝ) true false -
      (2 / (N m : ℝ) ^ 2) * (twoLocusMarginalARG ρ hρ).Q true false =
      (((N m : ℝ) * r m * (1 - 1 / (N m : ℝ)) - ρ) / 2) * (2 / (N m : ℝ) ^ 2) := by
    intro m
    have hNm : (N m : ℝ) ≠ 0 := by exact_mod_cast (show N m ≠ 0 by have := hN2 m; omega)
    rw [partitionChain_P_true_false (hN2 m) (r m) (hr0 m) (hr1 m)]
    change r m * ((N m : ℝ) - 1) / (N m : ℝ) ^ 2 - 0 - (2 / (N m : ℝ) ^ 2) * (ρ / 2) = _
    field_simp; ring
  cases a <;> cases b
  · -- false, false
    have hzero : (fun m => (partitionChain (hN2 m) (r m) (hr0 m) (hr1 m)).P false false -
        (1 : Matrix Bool Bool ℝ) false false -
        (2 / (N m : ℝ) ^ 2) * (twoLocusMarginalARG ρ hρ).Q false false) = fun _ => 0 := by
      funext m
      rw [partitionChain_P_false_false (hN2 m) (r m) (hr0 m) (hr1 m)]
      change (1 - 2 / (N m : ℝ) ^ 2) - 1 - (2 / (N m : ℝ) ^ 2) * (-1) = 0
      ring
    rw [hzero]
    exact isLittleO_zero _ _
  · -- false, true
    have hzero : (fun m => (partitionChain (hN2 m) (r m) (hr0 m) (hr1 m)).P false true -
        (1 : Matrix Bool Bool ℝ) false true -
        (2 / (N m : ℝ) ^ 2) * (twoLocusMarginalARG ρ hρ).Q false true) = fun _ => 0 := by
      funext m
      rw [partitionChain_P_false_true (hN2 m) (r m) (hr0 m) (hr1 m)]
      change 2 / (N m : ℝ) ^ 2 - 0 - (2 / (N m : ℝ) ^ 2) * 1 = 0
      ring
    rw [hzero]
    exact isLittleO_zero _ _
  · -- true, false
    refine isLittleO_of_tendsto' (Eventually.of_forall fun m h0 => by
      have hNm : (0 : ℝ) < N m := by exact_mod_cast (show 0 < N m by have := hN2 m; omega)
      exact absurd h0 (by positivity)) ?_
    refine hrate.congr fun m => ?_
    have hNm : (0 : ℝ) < N m := by exact_mod_cast (show 0 < N m by have := hN2 m; omega)
    rw [htf m, mul_div_cancel_right₀ _ (by positivity)]
  · -- true, true
    have htt : ∀ m, (partitionChain (hN2 m) (r m) (hr0 m) (hr1 m)).P true true -
        (1 : Matrix Bool Bool ℝ) true true -
        (2 / (N m : ℝ) ^ 2) * (twoLocusMarginalARG ρ hρ).Q true true =
        -(((N m : ℝ) * r m * (1 - 1 / (N m : ℝ)) - ρ) / 2) * (2 / (N m : ℝ) ^ 2) := by
      intro m
      have hNm : (N m : ℝ) ≠ 0 := by exact_mod_cast (show N m ≠ 0 by have := hN2 m; omega)
      rw [partitionChain_P_true_true (hN2 m) (r m) (hr0 m) (hr1 m)]
      change (1 - r m * ((N m : ℝ) - 1) / (N m : ℝ) ^ 2) - 1 -
        (2 / (N m : ℝ) ^ 2) * (-(ρ / 2)) = _
      field_simp; ring
    have hneg : Tendsto (fun m => -(((N m : ℝ) * r m * (1 - 1 / (N m : ℝ)) - ρ) / 2))
        atTop (𝓝 0) := by
      simpa only [neg_zero] using hrate.neg
    refine isLittleO_of_tendsto' (Eventually.of_forall fun m h0 => by
      have hNm : (0 : ℝ) < N m := by exact_mod_cast (show 0 < N m by have := hN2 m; omega)
      exact absurd h0 (by positivity)) ?_
    refine hneg.congr fun m => ?_
    have hNm : (0 : ℝ) < N m := by exact_mod_cast (show 0 < N m by have := hN2 m; omega)
    rw [htt m, mul_div_cancel_right₀ _ (by positivity)]

/-- Discrete matrix-power convergence of the two-locus Moran ancestral partitioning chain
    to the marginal ARG semigroup along any step sequence `n m * (2 / N_m^2) -> t`.
    Source: esser_probst_baake2016, Prop. 2, p. 14. -/
theorem moran_recombination_semigroup_tendsto_sequence
    (hN : Tendsto (fun m => (N m : ℝ)) atTop atTop) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hr : Tendsto (fun m => (N m : ℝ) * r m) atTop (𝓝 ρ))
    {n : ℕ → ℕ} {t : ℝ} (hn : Tendsto (fun m => (n m : ℝ) * (2 / (N m : ℝ) ^ 2)) atTop (𝓝 t))
    (a b : Bool) :
    Tendsto (fun m => ((partitionChain (hN2 m) (r m) (hr0 m) (hr1 m)).P ^ n m) a b) atTop
      (𝓝 ((twoLocusMarginalARG ρ hρ).semigroup t a b)) := by
  have hc : ∀ᶠ m in atTop, 0 < 2 / (N m : ℝ) ^ 2 := Eventually.of_forall fun m => by
    have hNm : (0 : ℝ) < N m := by exact_mod_cast (show 0 < N m by have := hN2 m; omega)
    positivity
  have hc0 : Tendsto (fun m => 2 / (N m : ℝ) ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).comp hN)
  exact Rhone.LinearAlgebra.tendsto_pow_exp_of_mul_tendsto_matrix_apply hc hc0
    (fun x y => moran_recombination_expansion N hN2 r hr0 hr1 hN hρ hr x y) hn a b

private theorem tendsto_floor_mul_moranClock {K : ℕ → ℕ}
    (hK : Tendsto (fun m => (K m : ℝ)) atTop atTop) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun m => (⌊t * ((K m : ℝ) ^ 2 / 2)⌋₊ : ℝ) * (2 / (K m : ℝ) ^ 2)) atTop (𝓝 t) := by
  have hinv : Tendsto (fun m => 2 / (K m : ℝ) ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).comp hK)
  have hlow : Tendsto (fun m => t - 2 / (K m : ℝ) ^ 2) atTop (𝓝 t) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := t)).sub hinv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [hK.eventually_gt_atTop 0] with m hm
    have hfl := Nat.lt_floor_add_one (t * ((K m : ℝ) ^ 2 / 2))
    have hpos : 0 < 2 / (K m : ℝ) ^ 2 := by positivity
    have h1 : (t * ((K m : ℝ) ^ 2 / 2) - 1) * (2 / (K m : ℝ) ^ 2) ≤
        (⌊t * ((K m : ℝ) ^ 2 / 2)⌋₊ : ℝ) * (2 / (K m : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_right (by linarith) hpos.le
    have h2 : (t * ((K m : ℝ) ^ 2 / 2) - 1) * (2 / (K m : ℝ) ^ 2) =
        t - 2 / (K m : ℝ) ^ 2 := by
      have hm0 : (K m : ℝ) ≠ 0 := hm.ne'
      field_simp
    linarith
  · filter_upwards [hK.eventually_gt_atTop 0] with m hm
    have hpos : 0 < 2 / (K m : ℝ) ^ 2 := by positivity
    have h1 : (⌊t * ((K m : ℝ) ^ 2 / 2)⌋₊ : ℝ) * (2 / (K m : ℝ) ^ 2) ≤
        (t * ((K m : ℝ) ^ 2 / 2)) * (2 / (K m : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) hpos.le
    have h2 : (t * ((K m : ℝ) ^ 2 / 2)) * (2 / (K m : ℝ) ^ 2) = t := by
      have hm0 : (K m : ℝ) ≠ 0 := hm.ne'
      field_simp
    linarith

/-- Fixed-time semigroup convergence of the two-locus Moran ancestral partitioning chain
    with strictly positive limiting recombination rate `0 < ρ`.
    Source: esser_probst_baake2016, Prop. 2, p. 14. -/
theorem moran_recombination_semigroup_tendsto
    (hN : Tendsto (fun m => (N m : ℝ)) atTop atTop) {ρ : ℝ} (hρ : 0 < ρ)
    (hr : Tendsto (fun m => (N m : ℝ) * r m) atTop (𝓝 ρ))
    {t : ℝ} (ht : 0 ≤ t) (a b : Bool) :
    Tendsto (fun m => ((partitionChain (hN2 m) (r m) (hr0 m) (hr1 m)).P ^
        ⌊t * ((N m : ℝ) ^ 2 / 2)⌋₊) a b) atTop
      (𝓝 ((twoLocusMarginalARG ρ hρ.le).semigroup t a b)) :=
  moran_recombination_semigroup_tendsto_sequence N hN2 r hr0 hr1 hN hρ.le hr
    (tendsto_floor_mul_moranClock hN ht) a b

/-- Finite-dimensional distribution convergence of the two-locus Moran ancestral
    partitioning chain (and the one-event Moran Cannings recombination subclass)
    to the marginal ARG with generator `Theta''(ρ)` at strictly positive `ρ > 0`.
    Source: esser_probst_baake2016, Prop. 2, p. 14 and Def. 2, pp. 13–14. -/
theorem moran_recombination_fdd_tendsto
    [MeasurableSpace Bool] [DiscreteMeasurableSpace Bool]
    (hN : Tendsto (fun m => (N m : ℝ)) atTop atTop) {ρ : ℝ} (hρ : 0 < ρ)
    (hr : Tendsto (fun m => (N m : ℝ) * r m) atTop (𝓝 ρ))
    {k : ℕ} (t : Fin k → ℝ) (ht : Monotone t) (h0 : ∀ i, 0 ≤ t i)
    (a : Bool) (y : Fin k → Bool) :
    Tendsto (fun m => (((partitionChain (hN2 m) (r m) (hr0 m) (hr1 m)).pathLaw a).map
        fun (ω : ℕ → Bool) (i : Fin k) => ω ⌊t i * ((N m : ℝ) ^ 2 / 2)⌋₊) {y})
      atTop (𝓝 ((twoLocusMarginalARG ρ hρ.le).fdd a t {y})) := by
  cases k with
  | zero =>
    have hmeas : ∀ m, (((partitionChain (hN2 m) (r m) (hr0 m) (hr1 m)).pathLaw a).map
        fun (ω : ℕ → Bool) (i : Fin 0) => ω ⌊t i * ((N m : ℝ) ^ 2 / 2)⌋₊) {y} = 1 := fun m => by
      rw [FinChain.pathLaw_map_fdd_singleton _ (fun i => ⌊t i * ((N m : ℝ) ^ 2 / 2)⌋₊)
        (fun i => i.elim0) a y]
      simp [chainProd]
    rw [RateChain.fdd_apply_singleton]
    simp only [RateChain.fddMass, Finset.univ_eq_empty, Finset.prod_empty, ENNReal.ofReal_one]
    exact tendsto_const_nhds.congr fun m => (hmeas m).symm
  | succ k =>
    let n : ℕ → Fin (k + 1) → ℕ := fun m i => ⌊t i * ((N m : ℝ) ^ 2 / 2)⌋₊
    have hmono : ∀ m, Monotone (n m) := fun m i j hij =>
      Nat.floor_le_floor (mul_le_mul_of_nonneg_right (ht hij) (by positivity))
    have hcons0 : ∀ i : Fin (k + 1), 0 ≤ (Fin.cons 0 t : Fin (k + 2) → ℝ) i.castSucc := fun i => by
      refine Fin.cases ?_ (fun j => ?_) i
      · simp
      · rw [← Fin.succ_castSucc, Fin.cons_succ]
        exact h0 j.castSucc
    have hcons : ∀ m (i : Fin (k + 1)), (Fin.cons 0 (n m) : Fin (k + 2) → ℕ) i.castSucc =
        ⌊(Fin.cons 0 t : Fin (k + 2) → ℝ) i.castSucc * ((N m : ℝ) ^ 2 / 2)⌋₊ := fun m i => by
      refine Fin.cases ?_ (fun j => ?_) i
      · simp
      · rw [← Fin.succ_castSucc, Fin.cons_succ, Fin.cons_succ]
    have hreal : Tendsto (fun m => chainProd
        (fun i => (partitionChain (hN2 m) (r m) (hr0 m) (hr1 m)).stepN
          (n m i - (Fin.cons 0 (n m) : Fin (k + 2) → ℕ) i.castSucc)) a y)
        atTop (𝓝 ((twoLocusMarginalARG ρ hρ.le).fddMass a t y)) := by
      unfold chainProd RateChain.fddMass
      refine tendsto_finsetProd univ fun i _ => ?_
      have hst : (Fin.cons 0 t : Fin (k + 2) → ℝ) i.castSucc ≤ t i := by
        refine Fin.cases ?_ (fun j => ?_) i
        · rw [Fin.castSucc_zero, Fin.cons_zero]
          exact h0 0
        · rw [← Fin.succ_castSucc, Fin.cons_succ]
          exact ht (Fin.castSucc_le_succ j)
      let s := (Fin.cons 0 t : Fin (k + 2) → ℝ) i.castSucc
      have hnum : ∀ m, ((n m i - (Fin.cons 0 (n m) : Fin (k + 2) → ℕ) i.castSucc : ℕ) : ℝ) =
          (⌊t i * ((N m : ℝ) ^ 2 / 2)⌋₊ : ℝ) - ⌊s * ((N m : ℝ) ^ 2 / 2)⌋₊ := by
        intro m
        rw [hcons m i, Nat.cast_sub]
        exact Nat.floor_le_floor (mul_le_mul_of_nonneg_right hst (by positivity))
      have hlim := moran_recombination_semigroup_tendsto_sequence N hN2 r hr0 hr1 hN hρ.le hr
        (n := fun m => n m i - (Fin.cons 0 (n m) : Fin (k + 2) → ℕ) i.castSucc) (t := t i - s)
        (by
          have hsub := (tendsto_floor_mul_moranClock hN (h0 i)).sub
            (tendsto_floor_mul_moranClock hN (hcons0 i))
          refine hsub.congr fun m => ?_
          rw [hnum m]; ring)
        ((Fin.cons a y : Fin (k + 2) → Bool) i.castSucc) (y i)
      exact hlim
    have hmeas : ∀ m, (((partitionChain (hN2 m) (r m) (hr0 m) (hr1 m)).pathLaw a).map
        fun (ω : ℕ → Bool) (i : Fin (k + 1)) => ω (n m i)) {y} =
        ENNReal.ofReal (chainProd (fun i =>
          (partitionChain (hN2 m) (r m) (hr0 m) (hr1 m)).stepN
            (n m i - (Fin.cons 0 (n m) : Fin (k + 2) → ℕ) i.castSucc)) a y) :=
      fun m => FinChain.pathLaw_map_fdd_singleton _ (n m) (hmono m) a y
    rw [RateChain.fdd_apply_singleton]
    exact (ENNReal.tendsto_ofReal hreal).congr fun m => (hmeas m).symm

/-- Continuous-time rescaled semigroup convergence for the Poissonized two-locus Moran
    ancestral partitioning chain at total event rate `N^2 / 2` (calendar rate `N` sped up
    by `N / 2`). Source: esser_probst_baake2016, Prop. 2, p. 14. -/
theorem moran_recombination_continuous_semigroup_tendsto
    (hN : Tendsto (fun m => (N m : ℝ)) atTop atTop) {ρ : ℝ} (hρ : 0 < ρ)
    (hr : Tendsto (fun m => (N m : ℝ) * r m) atTop (𝓝 ρ)) (t : ℝ) (a b : Bool) :
    Tendsto (fun m =>
        (((partitionChain (hN2 m) (r m) (hr0 m) (hr1 m)).discreteGenerator.scaled
          ((N m : ℝ) ^ 2 / 2) (by
            have hNm : (0 : ℝ) < N m := by exact_mod_cast (show 0 < N m by have := hN2 m; omega)
            positivity)).semigroup t) a b)
      atTop (𝓝 ((twoLocusMarginalARG ρ hρ.le).semigroup t a b)) := by
  open scoped Matrix.Norms.Operator in
  have hQ : Tendsto (fun m =>
      ((partitionChain (hN2 m) (r m) (hr0 m) (hr1 m)).discreteGenerator.scaled
        ((N m : ℝ) ^ 2 / 2) (by
          have hNm : (0 : ℝ) < N m := by exact_mod_cast (show 0 < N m by have := hN2 m; omega)
          positivity)).Q)
      atTop (𝓝 (twoLocusMarginalARG ρ hρ.le).Q) := by
    have hinv : Tendsto (fun m => 1 - 1 / (N m : ℝ)) atTop (𝓝 1) := by
      have h0 : Tendsto (fun m => 1 / (N m : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hN
      simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
    have htf : Tendsto (fun m => (N m : ℝ) * r m * (1 - 1 / (N m : ℝ)) / 2)
        atTop (𝓝 (ρ / 2)) := by
      simpa only [mul_one] using (hr.mul hinv).div_const 2
    have hEntry : ∀ x y : Bool, Tendsto (fun m =>
        ((partitionChain (hN2 m) (r m) (hr0 m) (hr1 m)).discreteGenerator.scaled
          ((N m : ℝ) ^ 2 / 2) (by
            have hNm : (0 : ℝ) < N m := by exact_mod_cast (show 0 < N m by have := hN2 m; omega)
            positivity)).Q x y)
        atTop (𝓝 ((twoLocusMarginalARG ρ hρ.le).Q x y)) := by
      intro x y
      cases x <;> cases y
      · apply tendsto_const_nhds.congr
        intro m
        have hNm : (N m : ℝ) ≠ 0 := by exact_mod_cast (show N m ≠ 0 by have := hN2 m; omega)
        change ((twoLocusMarginalARG ρ hρ.le).Q false false) =
          (N m : ℝ) ^ 2 / 2 * ((partitionChain (hN2 m) (r m) (hr0 m) (hr1 m)).P false false - 1)
        rw [partitionChain_P_false_false]
        change -1 = _
        field_simp; ring
      · apply tendsto_const_nhds.congr
        intro m
        have hNm : (N m : ℝ) ≠ 0 := by exact_mod_cast (show N m ≠ 0 by have := hN2 m; omega)
        change ((twoLocusMarginalARG ρ hρ.le).Q false true) =
          (N m : ℝ) ^ 2 / 2 * ((partitionChain (hN2 m) (r m) (hr0 m) (hr1 m)).P false true - 0)
        rw [partitionChain_P_false_true]
        change 1 = _
        field_simp; ring
      · refine htf.congr fun m => ?_
        have hNm : (N m : ℝ) ≠ 0 := by exact_mod_cast (show N m ≠ 0 by have := hN2 m; omega)
        change _ = (N m : ℝ) ^ 2 / 2 *
          ((partitionChain (hN2 m) (r m) (hr0 m) (hr1 m)).P true false - 0)
        rw [partitionChain_P_true_false]
        field_simp; ring
      · refine htf.neg.congr fun m => ?_
        have hNm : (N m : ℝ) ≠ 0 := by exact_mod_cast (show N m ≠ 0 by have := hN2 m; omega)
        change _ = (N m : ℝ) ^ 2 / 2 *
          ((partitionChain (hN2 m) (r m) (hr0 m) (hr1 m)).P true true - 1)
        rw [partitionChain_P_true_true]
        field_simp; ring
    have hsum : ∀ M : Matrix Bool Bool ℝ,
        M = ∑ i : Bool, ∑ j : Bool, M i j • Matrix.single i j (1 : ℝ) := fun M => by
      ext x y
      cases x <;> cases y <;> simp [Matrix.sum_apply, Matrix.single_apply]
    rw [hsum (twoLocusMarginalARG ρ hρ.le).Q]
    refine (tendsto_finsetSum univ fun i _ => tendsto_finsetSum univ fun j _ =>
      (hEntry i j).smul_const (Matrix.single i j (1 : ℝ))).congr fun m => (hsum _).symm
  have hexp : Tendsto (fun m =>
      NormedSpace.exp (t • ((partitionChain (hN2 m) (r m) (hr0 m) (hr1 m)).discreteGenerator.scaled
        ((N m : ℝ) ^ 2 / 2) (by
          have hNm : (0 : ℝ) < N m := by exact_mod_cast (show 0 < N m by have := hN2 m; omega)
          positivity)).Q))
      atTop (𝓝 (NormedSpace.exp (t • (twoLocusMarginalARG ρ hρ.le).Q))) :=
    (NormedSpace.exp_continuous (𝔸 := Matrix Bool Bool ℝ)).tendsto _ |>.comp
      (hQ.const_smul t)
  exact ((LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℝ a b)).continuous.tendsto
    _).comp hexp

end Limit

end Rhone.Coalescent
