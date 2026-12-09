/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.TwoLocusMoran
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.Floor.Semiring

/-!
# Deterministic empirical approximation of gamete frequencies -/

@[expose] public section

namespace Rhone.Diffusion

open Filter Topology Finset

theorem gameteSimplex_exists_moranFreq_tendsto {KA KB : ℕ}
    (x0 : gameteSimplex KA KB) :
    ∃ omega : ∀ N : ℕ, Fin N → Fin KA × Fin KB,
      Tendsto (fun N => moranFreq N (omega N)) atTop
        (𝓝 (x0 : Fin KA × Fin KB → ℝ)) := by
  classical
  let G := Fin KA × Fin KB
  have hne : Nonempty G := by
    by_contra hempty
    have : IsEmpty G := not_nonempty_iff.mp hempty
    have hz := x0.property.2
    simp only [Finset.univ_eq_empty, Finset.sum_empty] at hz
    norm_num at hz
  let : Nonempty G := hne
  let g0 : G := Classical.choice hne
  let f (N : ℕ) (g : G) : ℕ := ⌊(N : ℝ) * x0.val g⌋₊
  have hfloorSum (N : ℕ) : ∑ g, f N g ≤ N := by
    apply (Nat.cast_le (α := ℝ)).mp
    calc
      ((∑ g, f N g : ℕ) : ℝ) = ∑ g, (f N g : ℝ) := by simp
      _ ≤ ∑ g, (N : ℝ) * x0.val g :=
        Finset.sum_le_sum fun g _ => Nat.floor_le (mul_nonneg (Nat.cast_nonneg N) (x0.property.1 g))
      _ = (N : ℝ) := by rw [← Finset.mul_sum, x0.property.2, mul_one]
  let rest (N : ℕ) : ℕ := ∑ g ∈ univ.erase g0, f N g
  have hrest (N : ℕ) : rest N ≤ N := by
    have he := sum_erase_add (s := (univ : Finset G)) (f := f N) (mem_univ g0)
    have hf := hfloorSum N
    dsimp [rest]
    omega
  let count (N : ℕ) (g : G) : ℕ := if g = g0 then N - rest N else f N g
  have hcount (N : ℕ) : ∑ g, count N g = N := by
    rw [← sum_erase_add (s := (univ : Finset G)) (f := count N) (mem_univ g0)]
    have he : ∑ g ∈ univ.erase g0, count N g = rest N := by
      apply sum_congr rfl
      intro g hg
      simp only [count, ne_of_mem_erase hg, ite_false]
    rw [he]
    simp only [count, ite_true]
    have := hrest N
    omega
  let e (N : ℕ) : Fin N ≃ (g : G) × Fin (count N g) :=
    Fintype.equivOfCardEq (by simp only [Fintype.card_fin, Fintype.card_sigma, hcount])
  let omega (N : ℕ) (k : Fin N) : G := (e N k).1
  have hfreq (N : ℕ) (g : G) : moranFreq N (omega N) g = (count N g : ℝ) / N := by
    rw [moranFreq_eq_sum]
    have hs : (∑ k : Fin N, if omega N k = g then (1 : ℝ) else 0) = count N g := by
      change (∑ k : Fin N, if (e N k).1 = g then (1 : ℝ) else 0) = _
      rw [(e N).sum_comp (fun a => if a.1 = g then (1 : ℝ) else 0)]
      simp only [Fintype.sum_sigma]
      simp only [sum_ite_irrel, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one, mul_zero]
      rw [sum_ite_eq' (univ : Finset G) g]
      simp
    rw [hs]
    ring
  have hfloorLimit (g : G) : Tendsto (fun N : ℕ => (f N g : ℝ) / N)
      atTop (𝓝 (x0.val g)) := by
    have he : ∀ᶠ N : ℕ in atTop,
        |(f N g : ℝ) / N - x0.val g| ≤ 1 / (N : ℝ) := by
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hNR : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
      have hlo := Nat.floor_le (mul_nonneg (Nat.cast_nonneg N) (x0.property.1 g))
      have hhi := Nat.lt_floor_add_one ((N : ℝ) * x0.val g)
      have heq : (f N g : ℝ) / N - x0.val g =
          ((f N g : ℝ) - (N : ℝ) * x0.val g) / N := by field_simp
      rw [heq, abs_div, abs_of_pos hNR]
      apply div_le_div_of_nonneg_right _ hNR.le
      rw [abs_le]
      dsimp [f]
      constructor <;> linarith
    have hh := squeeze_zero' (Eventually.of_forall fun N => abs_nonneg
      ((f N g : ℝ) / N - x0.val g)) he
      (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
    exact tendsto_iff_dist_tendsto_zero.mpr (by simpa only [Real.dist_eq] using hh)
  refine ⟨omega, tendsto_pi_nhds.mpr fun g => ?_⟩
  by_cases hg : g = g0
  · subst g
    have hsumLimit : Tendsto (fun N : ℕ => ∑ g ∈ univ.erase g0, (f N g : ℝ) / N)
        atTop (𝓝 (∑ g ∈ univ.erase g0, x0.val g)) :=
      tendsto_finsetSum _ fun g _ => hfloorLimit g
    have hc : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    have hlim := hc.sub hsumLimit
    have hxsum : 1 - ∑ g ∈ univ.erase g0, x0.val g = x0.val g0 := by
      have he := sum_erase_add (s := (univ : Finset G)) (f := x0.val) (mem_univ g0)
      rw [x0.property.2] at he
      linarith
    rw [hxsum] at hlim
    apply hlim.congr'
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hNR : (N : ℝ) ≠ 0 := by positivity
    rw [hfreq]
    simp only [count, ite_true]
    rw [Nat.cast_sub (hrest N)]
    simp only [rest, Nat.cast_sum]
    rw [← sum_div]
    field_simp
  · simpa only [hfreq, count, hg, ite_false] using hfloorLimit g

end Rhone.Diffusion
