/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.MarkovChain.HouseOfCards.OptimumEffectAgeWeights
public import Rhone.MarkovChain.HouseOfCards.OptimumEffectDefect
public import Rhone.MarkovChain.PerronFrobenius.PositiveMatrixPowerMass

/-! # Uniform attraction of normalized triangular transport at and below threshold -/

@[expose] public section
noncomputable section

namespace Rhone.MarkovChain

open Matrix Finset

variable {A : Type*} [Fintype A] [DecidableEq A] [Nonempty A]

theorem exists_optimumEffect_normalized_power_l1_le
    (G : Matrix A A ℝ) {r d : ℝ} {p : A → ℝ} (hp : IsPositiveMatrixEigenlaw G r p)
    (hr : r ≤ 1) (hd : 0 < d) (hd₁ : d < 1)
    (hfloor : ∀ i j, d ≤ G i j) (hrow : ∀ i, ∑ j, G i j ≤ 1)
    (c u : ℝ) (hc : 0 < c) (hcr : c ≤ r) (hu : 0 < u)
    (ν : A → ℝ) (hν₀ : ∀ i, 0 ≤ ν i) (hν : ∑ i, ν i = 1) :
    ∃ H C : ℝ, 0 ≤ H ∧ 0 ≤ C ∧
      ∀ (f : Option A → ℝ), (∀ j, 0 ≤ f j) → (∑ j, f j = 1) → ∀ t : ℕ, 0 < t →
        finiteArrayL1 (normalizedPositiveMatrixStep
          (optimumEffectMatrix c (fun j => u * ν j) G ^ t) f) (Option.elim' 0 p) ≤
            H * (1-d) ^ t + C / (t : ℝ) := by
  classical
  obtain ⟨l, L, hl, hL, hm⟩ :=
    exists_positiveMatrix_power_mass_comparison G hp hd hfloor hrow
  let γ := 1-d
  have hγ : 0 ≤ γ := sub_nonneg.mpr hd₁.le
  have hγ₁ : γ < 1 := by dsimp [γ]; linarith
  let H := max 2 (1 / d^2)
  have hH : 0 ≤ H := by linarith [le_max_left (2 : ℝ) (1/d^2)]
  let C := 2*c/(u*l) + L*H/(l*(1-γ))
  have hC : 0 ≤ C := by
    have hgap : 0 < 1-γ := sub_pos.mpr hγ₁
    dsimp [C]
    positivity
  refine ⟨H, C, hH, hC, ?_⟩
  intro f hf₀ hf t ht
  let x := f none
  let s := 1-x
  have heff : ∑ i : A, f (some i) = s := by
    rw [Fintype.sum_option] at hf
    dsimp [x, s]
    linarith
  have hx : 0 ≤ x := hf₀ none
  have hs : 0 ≤ s := heff ▸ sum_nonneg (fun _ _ => hf₀ _)
  obtain ⟨μ, hμ₀, hμ, hfμ⟩ : ∃ μ : A → ℝ, (∀ i, 0 ≤ μ i) ∧
      (∑ i, μ i = 1) ∧ f = Option.elim' x (fun i => s * μ i) := by
    by_cases h : s = 0
    · refine ⟨p, fun i => (hp.2.1 i).le, hp.2.2.1, ?_⟩
      funext j
      cases j with
      | none => rfl
      | some i =>
        simp only [Option.elim'_some, h, zero_mul]
        have hi : f (some i) ≤ s := heff ▸
          single_le_sum (fun j _ => hf₀ (some j)) (mem_univ i)
        linarith [hf₀ (some i)]
    · let μ (i : A) := f (some i) / s
      refine ⟨μ, fun i => div_nonneg (hf₀ _) hs, ?_, ?_⟩
      · unfold μ
        rw [← sum_div, heff, div_self h]
      · funext j
        cases j with
        | none => rfl
        | some i =>
          change f (some i) = s * (f (some i) / s)
          field_simp [h]
  let m (v : A → ℝ) (k : ℕ) := ∑ i, (v ᵥ* G ^ k) i
  have hmp (v : A → ℝ) (hv₀ : ∀ i, 0 ≤ v i) (hv : ∑ i, v i = 1) (k : ℕ) :
      0 < m v k := (mul_pos hl (pow_pos hp.1 _)).trans_le (hm v hv₀ hv k).1
  have hdef (v : A → ℝ) (hv₀ : ∀ i, 0 ≤ v i) (hv : ∑ i, v i = 1) (k : ℕ) :
      finiteRowDefect p (v ᵥ* G ^ k) ≤ m v k * (H * γ ^ k) := by
    rw [finiteRowDefect_eq_mass_mul_l1 _ _ (hmp v hv₀ hv k)]
    apply mul_le_mul_of_nonneg_left _ (hmp v hv₀ hv k).le
    cases k with
    | zero =>
      simp only [pow_zero, vecMul_one, hv, div_one, mul_one]
      apply LE.le.trans _ (le_max_left _ _)
      unfold finiteArrayL1
      calc
        _ ≤ ∑ i, (v i + p i) := sum_le_sum fun i _ => by
          rw [abs_le]
          constructor <;> linarith [hv₀ i, (hp.2.1 i).le]
        _ = _ := by rw [sum_add_distrib, hv, hp.2.2.1]; norm_num
    | succ n =>
      have he := normalizedPositiveMatrixPower_sum_abs_sub_le G hp hr hd hfloor
        v hv₀ hv (n+1) (Nat.succ_pos n)
      refine he.trans ?_
      rw [div_eq_mul_inv, mul_comm]
      have hh : (d^2)⁻¹ ≤ H := by
        unfold H
        rw [← one_div]
        exact le_max_right _ _
      exact mul_le_mul_of_nonneg_right hh (pow_nonneg hγ _)
  rw [hfμ]
  let raw := Option.elim' x (fun i => s * μ i) ᵥ*
    optimumEffectMatrix c (fun j => u * ν j) G ^ t
  let z := ∑ j, raw j
  let W := ∑ k ∈ range t, optimumEffectAgeWeight c r t k
  let V := ∑ k ∈ range t, optimumEffectAgeWeight c r t k * γ ^ k
  have hz : z = s * m μ t + x * c ^ t +
        x * u * ∑ k ∈ range t, c ^ (t-1-k) * m ν k :=
    optimumEffect_total_mass c u x s ν μ G t
  have hzm : s * m μ t ≤ z := by
    rw [hz]
    have hnon : 0 ≤ ∑ k ∈ range t, c ^ (t-1-k) * m ν k :=
      sum_nonneg fun k _ => mul_nonneg (pow_nonneg hc.le _) (hmp ν hν₀ hν k).le
    linarith [mul_nonneg hx (pow_nonneg hc.le t), mul_nonneg (mul_nonneg hx hu.le) hnon]
  have hzW : x * u * l * W ≤ z := by
    have hW : l * W ≤ ∑ k ∈ range t, c ^ (t-1-k) * m ν k := by
      unfold W
      rw [mul_sum]
      apply sum_le_sum
      intro k _
      unfold optimumEffectAgeWeight
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (hm ν hν₀ hν k).1 (pow_nonneg hc.le _)
    rw [hz, mul_assoc (x*u)]
    linarith [mul_nonneg hs (hmp μ hμ₀ hμ t).le, mul_nonneg hx (pow_nonneg hc.le t),
      mul_le_mul_of_nonneg_left hW (mul_nonneg hx hu.le)]
  have hzpos : 0 < z := by
    by_cases h : 0 < x
    · rw [hz]
      have hnon : 0 ≤ ∑ k ∈ range t, c ^ (t-1-k) * m ν k :=
        sum_nonneg fun k _ => mul_nonneg (pow_nonneg hc.le _) (hmp ν hν₀ hν k).le
      linarith [mul_pos h (pow_pos hc t), mul_nonneg hs (hmp μ hμ₀ hμ t).le,
        mul_nonneg (mul_nonneg hx hu.le) hnon]
    · have hspos : 0 < s := by dsimp [s]; linarith
      exact (mul_pos hspos (hmp μ hμ₀ hμ t)).trans_le hzm
  have hcoh : (∑ k ∈ range t, c ^ (t-1-k) * finiteRowDefect p (ν ᵥ* G ^ k)) ≤
      L * H * V := by
    unfold V
    rw [mul_sum]
    apply sum_le_sum
    intro k _
    calc
      _ ≤ c ^ (t-1-k) * (m ν k * (H * γ^k)) :=
        mul_le_mul_of_nonneg_left (hdef ν hν₀ hν k) (pow_nonneg hc.le _)
      _ ≤ c ^ (t-1-k) * ((L * r^k) * (H * γ^k)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (hm ν hν₀ hν k).2 (mul_nonneg hH (pow_nonneg hγ _)))
          (pow_nonneg hc.le _)
      _ = _ := by unfold optimumEffectAgeWeight; ring
  have ht' : 0 < (t : ℝ) := by exact_mod_cast ht
  have hg : 0 < 1-γ := sub_pos.mpr hγ₁
  have hopt : 2*x*c^t ≤ (2*c/(u*l)/(t : ℝ)) * z := calc
    _ ≤ (2*x) * ((c/(t : ℝ))*W) := mul_le_mul_of_nonneg_left
      (optimumEffect_optimum_mass_le hc.le hcr t ht) (mul_nonneg (by norm_num) hx)
    _ = (2*c/(u*l)/(t : ℝ)) * (x*u*l*W) := by
      field_simp [hu.ne', hl.ne', ht'.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left hzW (by positivity)
  have hmix : x*u*(L*H*V) ≤ (L*H/(l*(1-γ))/(t : ℝ)) * z := calc
    _ ≤ (x*u*(L*H)) * (W / ((t : ℝ)*(1-γ))) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left (optimumEffect_weighted_decay_le hc.le hcr hγ hγ₁ t ht)
        (mul_nonneg (mul_nonneg hx hu.le) (mul_nonneg hL.le hH))
    _ = (L*H/(l*(1-γ))/(t : ℝ)) * (x*u*l*W) := by
      field_simp [hl.ne', ht'.ne', hg.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left hzW (by positivity)
  have hfirst : s * finiteRowDefect p (μ ᵥ* G ^ t) ≤ z * (H * γ^t) := calc
    _ ≤ s * (m μ t * (H * γ^t)) := mul_le_mul_of_nonneg_left (hdef μ hμ₀ hμ t) hs
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hzm (mul_nonneg hH (pow_nonneg hγ _))
  have htotal : finiteRowDefect (Option.elim' 0 p) raw ≤
      z * (H * γ^t + C / (t : ℝ)) := calc
    _ ≤ s * finiteRowDefect p (μ ᵥ* G ^ t) + 2*x*c^t +
        x*u * ∑ k ∈ range t, c ^ (t-1-k) * finiteRowDefect p (ν ᵥ* G ^ k) :=
      optimumEffect_defect_le c u x s ν μ G t p (fun i => (hp.2.1 i).le) hp.2.2.1
        hc.le hu.le hx hs
    _ ≤ z * (H*γ^t) + (2*c/(u*l)/(t : ℝ)) * z + (L*H/(l*(1-γ))/(t : ℝ)) * z :=
      add_le_add (add_le_add hfirst hopt)
        ((mul_le_mul_of_nonneg_left hcoh (mul_nonneg hx hu.le)).trans hmix)
    _ = _ := by unfold C; ring
  rw [finiteRowDefect_eq_mass_mul_l1 _ _ hzpos] at htotal
  exact (mul_le_mul_iff_right₀ hzpos).1 htotal

end Rhone.MarkovChain
