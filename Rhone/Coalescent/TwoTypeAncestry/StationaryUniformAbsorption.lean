/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.TwoTypeAncestry.StationaryAbsorptionTail

/-! # Uniform exponential absorption bounds on the stationary two-type clock -/

@[expose] public section

namespace Rhone.Coalescent

open Filter Finset Matrix MeasureTheory Rhone.MarkovChain TwoTypeAugmented
open scoped Topology

variable {α : Type*} [Fintype α] [DecidableEq α]
local notation "Parts" => Finpartition (univ : Finset α)

private theorem geometric_floor_div_three_le_exp {d c t : ℝ}
    (hd : 0 ≤ d) (hc : 0 < c) (hc₁ : c ≤ 1) (hdc : d * c ≤ 1) :
    (1 - d * c) ^ (⌊t / c⌋₊ / 3) ≤ Real.exp d * Real.exp (-(d / 3) * t) := by
  let m := ⌊t / c⌋₊
  let q := m / 3
  have hf : t < ((m : ℝ) + 1) * c := (div_lt_iff₀ hc).mp (Nat.lt_floor_add_one _)
  have hn : m + 1 ≤ 3 * (q + 1) := by dsimp [q]; omega
  have hn' : (m : ℝ) + 1 ≤ 3 * ((q : ℝ) + 1) := by exact_mod_cast hn
  have ht : t ≤ 3 * ((q : ℝ) + 1) * c :=
    hf.le.trans (mul_le_mul_of_nonneg_right hn' hc.le)
  have he : (q : ℝ) * -(d * c) ≤ d + -(d / 3) * t := by
    have h := mul_le_mul_of_nonneg_left ht (div_nonneg hd (by norm_num : (0 : ℝ) ≤ 3))
    have hs := mul_le_mul_of_nonneg_left hc₁ hd
    linarith only [h, hs]
  change (1 - d * c) ^ q ≤ _
  calc
    _ ≤ Real.exp (-(d * c)) ^ q :=
      pow_le_pow_left₀ (sub_nonneg.mpr hdc) (by linarith [Real.add_one_le_exp (-(d * c))]) _
    _ = Real.exp ((q : ℝ) * -(d * c)) := (Real.exp_nat_mul _ _).symm
    _ ≤ Real.exp (d + -(d / 3) * t) := Real.exp_le_exp.mpr he
    _ = _ := Real.exp_add _ _

variable (w ρ ε : ℕ → ℝ) (hw : ∀ N, 0 ≤ w N)
  (hρ : ∀ N, ρ N ∈ Set.Icc (0 : ℝ) 1) (hε : ∀ N, ε N ∈ Set.Icc (0 : ℝ) 1)
  (π : ∀ N, Fin (N + 1) → ℝ) (hπ₀ : ∀ N j, 0 ≤ π N j)
  (hπsum : ∀ N, ∑ j, π N j = 1)
  (hπ : ∀ N, π N ᵥ* (twoTypeCountChain N (w N) (ρ N) (ε N)
    (hw N) (hρ N) (hε N)).P = π N)

local notation "P" => twoTypeStationaryPhysicalPartitionLaw (α := α) w ρ ε hw hρ hε π hπ₀ hπsum hπ
local notation "C" N => twoTypeCountChain N (w N) (ρ N) (ε N) (hw N) (hρ N) (hε N)

theorem eventually_twoTypeStationaryPhysicalPartitionLaw_survival_le_exp
    {φ r : ℝ} (hφ : 0 < φ) (hr : 0 ≤ r)
    (hwlim : Tendsto (fun N : ℕ => w N / N) atTop (𝓝 φ))
    (hρlim : Tendsto (fun N : ℕ => (N : ℝ) * ρ N) atTop (𝓝 r))
    (hc : Tendsto (fun N : ℕ => (N : ℝ) * ε N) atTop (𝓝 0))
    (hεpos : ∀ᶠ N in atTop, 0 < ε N) :
    ∃ D > 0, ∃ a > 0, ∀ᶠ N in atTop, ∀ t : ℝ, 0 ≤ t →
      (P N).real {ω : ℕ → Parts | ω ⌊t / ((N : ℝ) * ε N)⌋₊ ≠ ⊤} ≤
        D * Real.exp (-(a * t)) := by
  let q := Real.exp (-(r + 1)) / 2
  let z := (φ / (1 + φ)) / 2
  let p := z ^ Fintype.card α
  let a := q ^ 2 / 2
  let d := p * a
  have hq : q ∈ Set.Ioc (0 : ℝ) 1 := by
    have h := Real.exp_le_one_iff.mpr (by linarith : -(r + 1) ≤ 0)
    exact ⟨by dsimp [q]; positivity, by dsimp [q]; linarith⟩
  have hz : z ∈ Set.Ioc (0 : ℝ) 1 := by
    have h := (div_le_one (by positivity : 0 < 1 + φ)).2 (by linarith : φ ≤ 1 + φ)
    exact ⟨by dsimp [z]; positivity, by dsimp [z]; linarith⟩
  have hp : p ∈ Set.Ioc (0 : ℝ) 1 := ⟨pow_pos hz.1 _, pow_le_one₀ hz.1.le hz.2⟩
  have ha : a ∈ Set.Ioc (0 : ℝ) 1 := by
    exact ⟨by dsimp [a]; exact div_pos (pow_pos hq.1 _) (by norm_num),
      by dsimp [a]; linarith [pow_le_one₀ hq.1.le hq.2 (n := 2)]⟩
  have hd : 0 < d := mul_pos hp.1 ha.1
  have hquiet := eventually_twoTypeCountChain_hit_zero w ρ ε hw hρ hε hr hρlim hc
  have hfounder := (tendsto_highParentGivenLow hφ hwlim hρlim hc 1).eventually
    (Ioi_mem_nhds (show z < (1 : ℕ) * φ / (1 + (1 : ℕ) * φ) by
      push_cast
      simp only [one_mul]
      dsimp [z]
      linarith [show 0 < φ / (1 + φ) by positivity]))
  have hadm := eventually_physicalParameters_admissible w ρ ε (Fintype.card α)
    hφ hwlim hρlim hc hεpos
  refine ⟨Real.exp d, Real.exp_pos _, d / 3, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 2, hquiet, hadm, hfounder,
    hc.eventually_le_const (show (0 : ℝ) < 1 / 2 by norm_num)]
    with N hN hqN hadmN hzN hcN
  let c := (N : ℝ) * ε N
  let b := a * c
  have hc₀ : 0 < c := mul_pos (by exact_mod_cast hadmN.1) hadmN.2.2.2.1
  have hc₁ : c ≤ 1 := hcN.trans (by norm_num)
  have hb : b ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg ha.1.le hc₀.le, (mul_le_of_le_one_right ha.1.le hc₁).trans ha.2⟩
  have hroot : p ≤ (highParentGivenLow N (w N) (ρ N) (ε N) 1) ^ Fintype.card α :=
    pow_le_pow_left₀ hz.1.le hzN.le _
  have hf : c / 2 ≤ (C N).P 0 1 := by
    have hval : ((1 : Fin (N + 1)) : ℕ) = 1 := by
      change 1 % (N + 1) = 1
      exact Nat.mod_eq_of_lt (by omega)
    change c / 2 ≤ binomRow N (highChildProb N (w N) (ρ N) (ε N) 0)
      ((1 : Fin (N + 1)) : ℕ)
    rw [hval, highChildProb_zero, binomRow, Nat.choose_one_right, pow_one]
    change c / 2 ≤ c * (1 - ε N) ^ (N - 1)
    have hh : 1 - ((N - 1 : ℕ) : ℝ) * ε N ≤ (1 - ε N) ^ (N - 1) := by
      simpa only [mul_neg, ← sub_eq_add_neg] using
        (one_add_mul_le_pow (a := -ε N) (by linarith [(hε N).2]) (N - 1))
    have hmul : ((N - 1 : ℕ) : ℝ) * ε N ≤ c :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le N 1) (hε N).1
    have hhalf : (1 : ℝ) / 2 ≤ (1 - ε N) ^ (N - 1) := by
      linarith only [hh, hmul, hcN]
    simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hhalf hc₀.le
  have hword (x : Fin (N + 1)) : b ≤ (C N).P x 0 * (C N).P 0 1 * (C N).P 1 0 := by
    have he : b = q * (c / 2) * q := by dsimp [b, a]; ring
    rw [he]
    exact mul_le_mul (mul_le_mul (hqN x) hf (by positivity) ((C N).nonneg _ _))
      (hqN 1) hq.1.le (mul_nonneg ((C N).nonneg _ _) ((C N).nonneg _ _))
  have hdc : d * c ≤ 1 := by
    rw [show d * c = p * b by dsimp [d, b]; ring]
    exact (mul_le_of_le_one_right hp.1.le hb.2).trans hp.2
  intro t _
  have htail := twoTypeStationaryPhysicalPartitionLaw_survival_le_three_step_pow (α := α)
    w ρ ε hw hρ hε π hπ₀ hπsum hπ N (by omega) hadmN ⟨hp.1.le, hp.2⟩ hb hroot hword
    ⌊t / c⌋₊
  rw [show p * b = d * c by dsimp [d, b]; ring] at htail
  exact htail.trans (by
    simpa only [neg_mul] using geometric_floor_div_three_le_exp hd.le hc₀ hc₁ hdc (t := t))

end Rhone.Coalescent
