/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.TwoTypeAncestry.Augmented.Limit
public import Rhone.Coalescent.TwoTypeAncestry.QuietReturn
public import Rhone.MarkovChain.JumpProcesses.QuietExcursionTwoChange
public import Rhone.MarkovChain.TwoTypeAncestry.CountWordReversal

/-! # Multiple changes inside one excursion vanish at zero limiting heredity -/

@[expose] public section

namespace Rhone.Coalescent

open Finset Filter MeasureTheory Matrix Rhone.MarkovChain TwoTypeAugmented TwoTypeLineageState
open scoped Topology

variable {α : Type*} [Fintype α] [DecidableEq α]

def twoTypeBadSingletonWindows (N m : ℕ) : Set (ℕ → TwoTypeLineageState N α) :=
  ⋃ i : Fin m, {ω | (fun k => ω (i.val + k)) ∈
    FinChain.badSingletonExcursion count 0 (clampCount N 1) partition}

theorem measurableSet_twoTypeBadSingletonWindows (N m : ℕ) :
    MeasurableSet (twoTypeBadSingletonWindows (α := α) N m) := by
  refine MeasurableSet.iUnion fun i => ?_
  exact (FinChain.measurableSet_badSingletonExcursion count 0 (clampCount N 1) partition).preimage
    (DiscreteProcess.measurable_shift i.val)

theorem mem_twoTypeBadSingletonWindows_of_twoChanges {N m : ℕ} (ω : ℕ → TwoTypeLineageState N α)
    {i j k l : ℕ} (him : i < m) (hstart : (ω i).count = 0) (hdepart : (ω (i + 1)).count ≠ 0)
    (hnoReturn : ∀ t, i < t → t < j → (ω t).count ≠ 0)
    (hik : i ≤ k) (hkl : k < l) (hlj : l < j)
    (hl : (ω l).partition ≠ (ω (l + 1)).partition) :
    ω ∈ twoTypeBadSingletonWindows N m :=
  Set.mem_iUnion.2 ⟨⟨i, him⟩,
    FinChain.mem_badSingletonExcursion_of_twoChanges count 0 (clampCount N 1) partition
      ω hstart hdepart hnoReturn hik hkl hlj hl⟩

variable (w ρ ε : ℕ → ℝ) (hw : ∀ N, 0 ≤ w N)
  (hρ : ∀ N, ρ N ∈ Set.Icc (0 : ℝ) 1) (hε : ∀ N, ε N ∈ Set.Icc (0 : ℝ) 1)
  (u : ∀ N, Fin (N + 1) → ℝ) (hu₀ : ∀ N i, 0 ≤ u N i)
  (hu : ∀ N, u N ᵥ* (twoTypeCountChain N (w N) (ρ N) (ε N) (hw N) (hρ N) (hε N)).P = u N)

local notation "A" => twoTypeAugmentedChain (α := α) w ρ ε hw hρ hε u hu₀ hu
local notation "c" => fun N : ℕ => (N : ℝ) * ε N

private theorem countReverse_twoStep_return_eq {N : ℕ} (hN : 0 < N) (huq : u N 0 ≠ 0) :
    let F := twoTypeCountChain N (w N) (ρ N) (ε N) (hw N) (hρ N) (hε N)
    let R := F.stationaryReverse (u N) (hu₀ N) (hu N)
    R.P 0 (clampCount N 1) * R.P (clampCount N 1) 0 =
      binomRow N (ε N) 1 * binomRow N (highChildProb N (w N) (ρ N) (ε N) 1) 0 := by
  let F := twoTypeCountChain N (w N) (ρ N) (ε N) (hw N) (hρ N) (hε N)
  let R := F.stationaryReverse (u N) (hu₀ N) (hu N)
  let j := clampCount N 1
  have hval : j.val = 1 := min_eq_left hN
  have hfirst : F.P 0 j = binomRow N (ε N) 1 := by
    change binomRow N (highChildProb N (w N) (ρ N) (ε N) 0) j.val = _
    rw [hval, highChildProb_zero]
  have hsecond : F.P j 0 = binomRow N (highChildProb N (w N) (ρ N) (ε N) 1) 0 := by
    change binomRow N (highChildProb N (w N) (ρ N) (ε N) j.val) 0 = _
    rw [hval]
  change R.P 0 j * R.P j 0 = _
  rw [← hfirst, ← hsecond]
  apply mul_left_cancel₀ huq
  calc
    _ = (u N 0 * R.P 0 j) * R.P j 0 := by ring
    _ = (u N j * R.P j 0) * F.P j 0 := by rw [F.mul_stationaryReverse (hu₀ N) (hu N) 0 j]; ring
    _ = _ := by rw [F.mul_stationaryReverse (hu₀ N) (hu N) j 0]; ring

theorem tendsto_twoType_badSingletonWindows_zero {φ T : ℝ} (hφ : 0 < φ) (hT : 0 ≤ T)
    (husum : ∀ N, ∑ i, u N i = 1)
    (hwlim : Tendsto (fun N : ℕ => w N / N) atTop (𝓝 φ))
    (hρlim : Tendsto (fun N : ℕ => (N : ℝ) * ρ N) atTop (𝓝 0))
    (hc : Tendsto c atTop (𝓝 0)) (hεpos : ∀ᶠ N in atTop, 0 < ε N)
    (x : ∀ N, TwoTypeLineageState N α) :
    Tendsto (fun N => ((A N).pathLaw (x N)).real
      (twoTypeBadSingletonWindows N ⌊T / c N⌋₊)) atTop (𝓝 0) := by
  let F N := twoTypeCountChain N (w N) (ρ N) (ε N) (hw N) (hρ N) (hε N)
  let R N := (F N).stationaryReverse (u N) (hu₀ N) (hu N)
  let ℓ (N : ℕ) := 1 - (1 - ε N) ^ N
  let G (N : ℕ) := binomRow N (ε N) 1 *
    binomRow N (highChildProb N (w N) (ρ N) (ε N) 1) 0
  let δ := neutralReturnBound α
  let b (N : ℕ) := (ℓ N - G N) + ℓ N * δ N
  have he : ∀ᶠ N in atTop, ε N ∈ Set.Ioc (0 : ℝ) 1 :=
    hεpos.mono fun N he => ⟨he, (hε N).2⟩
  have hℓ : Tendsto (fun N => ℓ N / c N) atTop (𝓝 1) := tendsto_twoType_exit_div he hc
  have hF01 : Tendsto (fun N => binomRow N (ε N) 1 / c N) atTop (𝓝 1) := by
    have h := (tendsto_twoType_single_founder_given_exit he hc).mul hℓ
    rw [mul_one] at h
    apply h.congr'
    filter_upwards [he, eventually_ge_atTop 1] with N he hN
    have hz : ℓ N ≠ 0 := by
      exact (sub_pos.2 (pow_lt_one₀ (sub_nonneg.2 he.2) (by linarith [he.1])
        (by omega))).ne'
    have hcN : c N ≠ 0 := (mul_pos (by exact_mod_cast (show 0 < N by omega)) he.1).ne'
    change (binomRow N (ε N) 1 / ℓ N) * (ℓ N / c N) = binomRow N (ε N) 1 / c N
    field_simp
  have hF10 : Tendsto (fun N => binomRow N (highChildProb N (w N) (ρ N) (ε N) 1) 0)
      atTop (𝓝 1) := by
    simpa using tendsto_twoTypeCountRow_poisson hφ hwlim hρlim hc 1 0
  have hG : Tendsto (fun N => G N / c N) atTop (𝓝 1) := by
    have h := hF01.mul hF10
    rw [mul_one] at h
    exact h.congr fun _ => by unfold G; ring
  have hb : Tendsto (fun N => b N / c N) atTop (𝓝 0) := by
    have h := (hℓ.sub hG).add (hℓ.mul (tendsto_neutralReturnBound_zero (α := α)))
    simp only [sub_self, mul_zero, add_zero] at h
    exact h.congr fun _ => by unfold b δ; ring
  have hbAbs : Tendsto (fun N => T * |b N / c N|) atTop (𝓝 0) := by
    simpa only [abs_zero, mul_zero] using hb.abs.const_mul T
  have huq : ∀ᶠ N in atTop, u N 0 ≠ 0 := by
    have h := tendsto_twoTypeCountChain_stationary_nonquiet w ρ ε hw hρ hε u hu₀ hu
      le_rfl husum hρlim hc
    filter_upwards [h.eventually_lt_const (show (0 : ℝ) < 1 by norm_num)] with N hN
    exact ne_of_gt (by linarith : 0 < u N 0)
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ hbAbs
  filter_upwards [huq, he, eventually_ge_atTop 1] with N huN he hNat
  have hN : 0 < N := hNat
  have hcN : 0 < c N := mul_pos (by exact_mod_cast hN) he.1
  let m := ⌊T / c N⌋₊
  let C := chain (α := α) hN (w N) (ρ N) (ε N) (hw N) (hρ N) (hε N) (R N)
  have hA : A N = C := by rw [twoTypeAugmentedChain, chainForAll, dite_eq_left hN]
  have ha : clampCount N 1 ≠ (0 : Fin (N + 1)) := by
    intro hz
    have hv : min 1 N = 0 := congrArg Fin.val hz
    rw [min_eq_left hNat] at hv
    omega
  have hbound := C.pathLaw_real_iUnion_badSingletonExcursion_le (R N) count
    (chain_lumps_count hN (w N) (ρ N) (ε N) (hw N) (hρ N) (hε N) (R N))
    0 (clampCount N 1) ha partition (δ N) (neutralReturnBound_nonneg N)
    (chain_quietReturn_change_le hN (w N) (ρ N) (ε N) (hw N) (hρ N) (hε N) (R N))
    (x N) m
  have hdiag : (R N).P 0 0 = (1 - ε N) ^ N := by
    change ((F N).stationaryReverse _ _ _).P 0 0 = _
    rw [FinChain.stationaryReverse_diag, twoTypeCountChain_quiet_entry]
  rw [hdiag, countReverse_twoStep_return_eq w ρ ε hw hρ hε u hu₀ hu hN huN] at hbound
  rw [hA]
  change (C.pathLaw (x N)).real (twoTypeBadSingletonWindows N m) ≤ T * |b N / c N|
  apply hbound.trans
  have hm : (m : ℝ) * c N ≤ T := (le_div_iff₀ hcN).1 (Nat.floor_le (div_nonneg hT hcN.le))
  change (m : ℝ) * b N ≤ _
  calc
    _ = ((m : ℝ) * c N) * (b N / c N) := by field_simp [he.1.ne']
    _ ≤ ((m : ℝ) * c N) * |b N / c N| :=
      mul_le_mul_of_nonneg_left (le_abs_self _) (mul_nonneg (Nat.cast_nonneg _) hcN.le)
    _ ≤ _ := mul_le_mul_of_nonneg_right hm (abs_nonneg _)

def twoTypeTwoChangesInExcursionBy (N m : ℕ) : Set (ℕ → TwoTypeLineageState N α) :=
  {ω | ∃ i j k l : ℕ, i < m ∧ (ω i).count = 0 ∧ (ω (i + 1)).count ≠ 0 ∧
    (ω j).count = 0 ∧ (∀ t, i < t → t < j → (ω t).count ≠ 0) ∧
    i ≤ k ∧ k < l ∧ l < j ∧
    (ω k).partition ≠ (ω (k + 1)).partition ∧ (ω l).partition ≠ (ω (l + 1)).partition}

theorem tendsto_twoType_twoChangesInExcursionBy_zero {φ T : ℝ} (hφ : 0 < φ) (hT : 0 ≤ T)
    (husum : ∀ N, ∑ i, u N i = 1)
    (hwlim : Tendsto (fun N : ℕ => w N / N) atTop (𝓝 φ))
    (hρlim : Tendsto (fun N : ℕ => (N : ℝ) * ρ N) atTop (𝓝 0))
    (hc : Tendsto c atTop (𝓝 0)) (hεpos : ∀ᶠ N in atTop, 0 < ε N)
    (x : ∀ N, TwoTypeLineageState N α) :
    Tendsto (fun N => ((A N).pathLaw (x N)).real
      (twoTypeTwoChangesInExcursionBy N ⌊T / c N⌋₊)) atTop (𝓝 0) := by
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun N => ?_)
    (tendsto_twoType_badSingletonWindows_zero w ρ ε hw hρ hε u hu₀ hu
      hφ hT husum hwlim hρlim hc hεpos x)
  refine measureReal_mono ?_ (measure_ne_top _ _)
  rintro ω ⟨i, j, k, l, him, hstart, hdep, _, hnoReturn, hik, hkl, hlj, _, hl⟩
  exact mem_twoTypeBadSingletonWindows_of_twoChanges ω him hstart hdep hnoReturn hik hkl hlj hl

end Rhone.Coalescent
