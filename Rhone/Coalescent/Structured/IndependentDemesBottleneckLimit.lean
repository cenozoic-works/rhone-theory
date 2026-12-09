/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.VariableSize.WrightFisherEpochLimit
public import Rhone.Coalescent.VariableSize.BottleneckRange

/-!
# Labelled genealogy scaling limit for two independent bottleneck Wright–Fisher demes

Establishes the finite-dimensional labelled sample-genealogy scaling limit for two independent
isolated Wright–Fisher demes following Birkner–Blath–Möhle–Steinrücken (TAMS 2009, Lemma 6.1,
p. 31) bottleneck schedules, with time-changed Kingman clocks `R(t) = t + ∑ γ_i`.

Also records the Skorokhod `J1` continuity of range indicators on discrete partition spaces via
`Rhone.Coalescent.BottleneckRange`, documenting why finite-dimensional distributions (and not `J1`
path convergence across a clock jump `γ > 0`) are the sharp mode of Lemma 6.1.
-/

@[expose] public section
noncomputable section

namespace Rhone.Coalescent.IndependentDemesBottleneckLimit

open Finset Filter Topology Rhone.MarkovChain Rhone.Coalescent.WrightFisherEpochLimit
open Rhone.Coalescent.BottleneckRange

/-- Parameters of a single Birkner–Blath–Möhle–Steinrücken bottleneck epoch inside a background
Wright–Fisher population of size `N m`: relative size `b m → 0`, relative duration `l m → 0`,
bottleneck census `b m * N m → ∞`, and severity ratio `l m / b m → γ`. -/
structure BottleneckEpoch (N : ℕ → ℕ) where
  b : ℕ → ℝ
  l : ℕ → ℝ
  γ : ℝ
  hγ : 0 ≤ γ
  hb_pos : ∀ᶠ m in atTop, 0 < b m
  hl_nonneg : ∀ᶠ m in atTop, 0 ≤ l m
  hb_zero : Tendsto b atTop (𝓝 0)
  hl_zero : Tendsto l atTop (𝓝 0)
  hsize : Tendsto (fun m => b m * (N m : ℝ)) atTop atTop
  hratio : Tendsto (fun m => l m / b m) atTop (𝓝 γ)

/-- Integer population size `⌊b m * N m⌋₊` during a bottleneck epoch. -/
def BottleneckEpoch.census {N : ℕ → ℕ} (E : BottleneckEpoch N) (m : ℕ) : ℕ :=
  ⌊E.b m * (N m : ℝ)⌋₊

/-- Integer generation count `⌊l m * N m⌋₊` of a bottleneck epoch. -/
def BottleneckEpoch.gens {N : ℕ → ℕ} (E : BottleneckEpoch N) (m : ℕ) : ℕ :=
  ⌊E.l m * (N m : ℝ)⌋₊

theorem tendsto_floor_atTop {f : ℕ → ℝ} (hf : Tendsto f atTop atTop) :
    Tendsto (fun m => (⌊f m⌋₊ : ℝ)) atTop atTop := by
  rw [tendsto_atTop_atTop] at hf ⊢
  intro c
  obtain ⟨M, hM⟩ := hf (c + 1)
  refine ⟨M, fun m hm => ?_⟩
  have hlt := Nat.lt_floor_add_one (f m)
  linarith [hM m hm]

theorem BottleneckEpoch.tendsto_census {N : ℕ → ℕ} (E : BottleneckEpoch N) :
    Tendsto (fun m => (E.census m : ℝ)) atTop atTop :=
  tendsto_floor_atTop E.hsize

theorem tendsto_floor_div_self {f : ℕ → ℝ} (hf : Tendsto f atTop atTop) :
    Tendsto (fun m => (⌊f m⌋₊ : ℝ) / f m) atTop (𝓝 1) := by
  have hinv : Tendsto (fun m => 1 / f m) atTop (𝓝 0) :=
    hf.inv_tendsto_atTop.congr fun m => by simp [one_div]
  have hlow : Tendsto (fun m => 1 - 1 / f m) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hinv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [hf.eventually_gt_atTop 0] with m hm
    have hlt := Nat.lt_floor_add_one (f m)
    have hne : f m ≠ 0 := hm.ne'
    rw [show 1 - 1 / f m = (f m - 1) / f m by field_simp]
    exact div_le_div_of_nonneg_right (by linarith) hm.le
  · filter_upwards [hf.eventually_gt_atTop 0] with m hm
    rw [div_le_one hm]
    exact Nat.floor_le hm.le

theorem BottleneckEpoch.tendsto_gens_div_census {N : ℕ → ℕ} (E : BottleneckEpoch N) :
    Tendsto (fun m => (E.gens m : ℝ) / (E.census m : ℝ)) atTop (𝓝 E.γ) := by
  have hden : Tendsto (fun m => (E.census m : ℝ) / (E.b m * (N m : ℝ))) atTop (𝓝 1) :=
    tendsto_floor_div_self E.hsize
  have hinv : Tendsto (fun m => (E.b m * (N m : ℝ)) / (E.census m : ℝ)) atTop (𝓝 1) := by
    simpa [inv_div] using hden.inv₀ one_ne_zero
  have hnum_low : Tendsto (fun m => E.l m / E.b m - 1 / (E.b m * (N m : ℝ))) atTop (𝓝 E.γ) := by
    have hz : Tendsto (fun m => 1 / (E.b m * (N m : ℝ))) atTop (𝓝 0) :=
      E.hsize.inv_tendsto_atTop.congr fun m => by simp [one_div]
    simpa using E.hratio.sub hz
  have hnum : Tendsto (fun m => (E.gens m : ℝ) / (E.b m * (N m : ℝ))) atTop (𝓝 E.γ) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hnum_low E.hratio ?_ ?_
    · filter_upwards [E.hsize.eventually_gt_atTop 0, E.hb_pos] with m hsz hb
      have hlt := Nat.lt_floor_add_one (E.l m * (N m : ℝ))
      have hNpos : 0 < (N m : ℝ) := by
        by_contra! hle
        have hN0 : (N m : ℝ) = 0 := le_antisymm hle (Nat.cast_nonneg _)
        rw [hN0, mul_zero] at hsz
        exact lt_irrefl 0 hsz
      have hEq : E.l m / E.b m - 1 / (E.b m * (N m : ℝ)) =
          (E.l m * (N m : ℝ) - 1) / (E.b m * (N m : ℝ)) := by
        have hb0 : E.b m ≠ 0 := hb.ne'
        have hN0 : (N m : ℝ) ≠ 0 := hNpos.ne'
        field_simp
      rw [hEq]
      refine div_le_div_of_nonneg_right ?_ hsz.le
      dsimp [BottleneckEpoch.gens]
      linarith
    · filter_upwards [E.hsize.eventually_gt_atTop 0, E.hb_pos, E.hl_nonneg] with m hsz hb hl
      have hNpos : 0 < (N m : ℝ) := by
        by_contra! hle
        have hN0 : (N m : ℝ) = 0 := le_antisymm hle (Nat.cast_nonneg _)
        rw [hN0, mul_zero] at hsz
        exact lt_irrefl 0 hsz
      have hEq : E.l m / E.b m = (E.l m * (N m : ℝ)) / (E.b m * (N m : ℝ)) := by
        have hb0 : E.b m ≠ 0 := hb.ne'
        have hN0 : (N m : ℝ) ≠ 0 := hNpos.ne'
        field_simp
      rw [hEq]
      exact div_le_div_of_nonneg_right (Nat.floor_le (mul_nonneg hl hNpos.le)) hsz.le
  have hprod : Tendsto
      (fun m => ((E.gens m : ℝ) / (E.b m * (N m : ℝ))) *
        ((E.b m * (N m : ℝ)) / (E.census m : ℝ))) atTop (𝓝 (E.γ * 1)) := hnum.mul hinv
  rw [mul_one] at hprod
  refine hprod.congr' ?_
  filter_upwards [E.hsize.eventually_gt_atTop 0] with m h1
  exact div_mul_div_cancel₀ h1.ne'

theorem tendsto_normal_gens_div_N {N : ℕ → ℕ}
    (hN : Tendsto (fun m => (N m : ℝ)) atTop atTop) {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    Tendsto (fun m => (⌊Δ * (N m : ℝ)⌋₊ : ℝ) / (N m : ℝ)) atTop (𝓝 Δ) := by
  have hinv : Tendsto (fun m => 1 / (N m : ℝ)) atTop (𝓝 0) :=
    hN.inv_tendsto_atTop.congr fun m => by simp [one_div]
  have hlow : Tendsto (fun m => Δ - 1 / (N m : ℝ)) atTop (𝓝 Δ) := by
    simpa using (tendsto_const_nhds (x := Δ)).sub hinv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [hN.eventually_gt_atTop 0] with m hm
    have hlt := Nat.lt_floor_add_one (Δ * (N m : ℝ))
    have hne : (N m : ℝ) ≠ 0 := hm.ne'
    rw [show Δ - 1 / (N m : ℝ) = (Δ * (N m : ℝ) - 1) / (N m : ℝ) by field_simp]
    exact div_le_div_of_nonneg_right (by linarith) hm.le
  · filter_upwards [hN.eventually_gt_atTop 0] with m hm
    rw [div_le_iff₀ hm]
    exact Nat.floor_le (mul_nonneg hΔ hm.le)

/-- One observation interval of a variable-size Wright–Fisher bottleneck schedule: a background
normal-size epoch of scaled duration `Δ ≥ 0` followed by `r` bottleneck epochs. -/
structure BottleneckInterval (N : ℕ → ℕ) where
  Δ : ℝ
  hΔ : 0 ≤ Δ
  r : ℕ
  epochs : Fin r → BottleneckEpoch N

/-- Clock increment `Δ + ∑_j γ_j` contributed by a `BottleneckInterval` to `R(t)`. -/
def BottleneckInterval.clockInc {N : ℕ → ℕ} (I : BottleneckInterval N) : ℝ :=
  I.Δ + ∑ j : Fin I.r, (I.epochs j).γ

/-- Epoch population sizes inside a `BottleneckInterval` (index `0` is the background population
`N m`; indices `1, ..., r` are the `r` bottleneck epochs). -/
def BottleneckInterval.sizes {N : ℕ → ℕ} (I : BottleneckInterval N) (m i : ℕ) : ℕ :=
  if i = 0 then N m
  else if h' : i - 1 < I.r then (I.epochs ⟨i - 1, h'⟩).census m
  else N m

/-- Epoch generation counts inside a `BottleneckInterval`. -/
def BottleneckInterval.gens {N : ℕ → ℕ} (I : BottleneckInterval N) (m i : ℕ) : ℕ :=
  if i = 0 then ⌊I.Δ * (N m : ℝ)⌋₊
  else if h' : i - 1 < I.r then (I.epochs ⟨i - 1, h'⟩).gens m
  else 0

/-- Limiting Kingman time increment of sub-epoch `i` inside a `BottleneckInterval`. -/
def BottleneckInterval.subTime {N : ℕ → ℕ} (I : BottleneckInterval N) (i : ℕ) : ℝ :=
  if i = 0 then I.Δ
  else if h' : i - 1 < I.r then (I.epochs ⟨i - 1, h'⟩).γ
  else 0

theorem BottleneckInterval.sum_subTime {N : ℕ → ℕ} (I : BottleneckInterval N) :
    (∑ i ∈ range (I.r + 1), I.subTime i) = I.clockInc := by
  rw [Finset.sum_range_succ']
  simp only [BottleneckInterval.subTime, ↓reduceIte, add_comm I.Δ, BottleneckInterval.clockInc]
  congr 1
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Nat.succ_ne_zero, ↓reduceIte, ↓reduceDIte, Nat.add_sub_cancel, j.isLt]

/-- Ancestral partition transition matrix of one `BottleneckInterval` at scale `m`. -/
def BottleneckInterval.matrix (α : Type*) [Fintype α] [DecidableEq α] {N : ℕ → ℕ}
    (I : BottleneckInterval N) (m : ℕ) :
    Matrix (Finpartition (univ : Finset α)) (Finpartition (univ : Finset α)) ℝ :=
  epochProduct α (I.sizes m) (I.gens m) (I.r + 1)

theorem BottleneckInterval.tendsto_matrix (α : Type*) [Fintype α] [DecidableEq α] {N : ℕ → ℕ}
    (hN : Tendsto (fun m => (N m : ℝ)) atTop atTop) (I : BottleneckInterval N)
    (π σ : Finpartition (univ : Finset α)) :
    Tendsto (fun m => I.matrix α m π σ) atTop
      (𝓝 ((partitionChain α).semigroup I.clockInc π σ)) := by
  rw [← I.sum_subTime]
  refine tendsto_epochProduct α (fun m i => I.sizes m i) (fun m i => I.gens m i)
    I.subTime (I.r + 1) ?_ ?_ π σ
  · intro i hi
    by_cases h0 : i = 0
    · simp only [BottleneckInterval.sizes, h0, ↓reduceIte]
      exact hN
    · have hlt : i - 1 < I.r := by omega
      simp only [BottleneckInterval.sizes, h0, hlt, ↓reduceIte, ↓reduceDIte]
      exact (I.epochs ⟨i - 1, hlt⟩).tendsto_census
  · intro i hi
    by_cases h0 : i = 0
    · simp only [BottleneckInterval.sizes, BottleneckInterval.gens, BottleneckInterval.subTime,
        h0, ↓reduceIte]
      exact tendsto_normal_gens_div_N hN I.hΔ
    · have hlt : i - 1 < I.r := by omega
      simp only [BottleneckInterval.sizes, BottleneckInterval.gens, BottleneckInterval.subTime,
        h0, hlt, ↓reduceIte, ↓reduceDIte]
      exact (I.epochs ⟨i - 1, hlt⟩).tendsto_gens_div_census

/-- Source: birkner_blath_mohle_steinrucken_tams2009, Lemma 6.1, p. 31.
Finite-dimensional labelled sample-genealogy cylinder convergence for a single variable-size
Wright–Fisher deme across a sequence of `k` bottleneck intervals. -/
theorem single_deme_bottleneck_fdd (α : Type*) [Fintype α] [DecidableEq α] {N : ℕ → ℕ}
    (hN : Tendsto (fun m => (N m : ℝ)) atTop atTop) {k : ℕ}
    (sched : Fin k → BottleneckInterval N)
    (π : Finpartition (univ : Finset α)) (y : Fin k → Finpartition (univ : Finset α)) :
    Tendsto (fun m => chainProd (fun i => (sched i).matrix α m) π y) atTop
      (𝓝 (chainProd (fun i => (partitionChain α).semigroup (sched i).clockInc) π y)) := by
  unfold chainProd
  exact tendsto_finsetProd _ fun i _ => (sched i).tendsto_matrix α hN _ _

/-- Source: birkner_blath_mohle_steinrucken_tams2009, Lemma 6.1, p. 31.
Joint labelled sample-genealogy finite-dimensional cylinder convergence for two independent
isolated Wright–Fisher demes following arbitrary finite epoch schedules. -/
theorem independent_demes_epoch_cylinder (α₁ α₂ : Type*) [Fintype α₁] [DecidableEq α₁]
    [Fintype α₂] [DecidableEq α₂] {k : ℕ}
    (K₁ g₁ K₂ g₂ : Fin k → ℕ → ℕ → ℕ) (t₁ t₂ : Fin k → ℕ → ℝ) (n₁ n₂ : Fin k → ℕ)
    (hK₁ : ∀ i j, j < n₁ i → Tendsto (fun m => (K₁ i m j : ℝ)) atTop atTop)
    (hg₁ : ∀ i j, j < n₁ i → Tendsto (fun m => (g₁ i m j : ℝ) / K₁ i m j) atTop (𝓝 (t₁ i j)))
    (hK₂ : ∀ i j, j < n₂ i → Tendsto (fun m => (K₂ i m j : ℝ)) atTop atTop)
    (hg₂ : ∀ i j, j < n₂ i → Tendsto (fun m => (g₂ i m j : ℝ) / K₂ i m j) atTop (𝓝 (t₂ i j)))
    (π₁ : Finpartition (univ : Finset α₁)) (y₁ : Fin k → Finpartition (univ : Finset α₁))
    (π₂ : Finpartition (univ : Finset α₂)) (y₂ : Fin k → Finpartition (univ : Finset α₂)) :
    Tendsto (fun m =>
        chainProd (fun i => epochProduct α₁ (K₁ i m) (g₁ i m) (n₁ i)) π₁ y₁ *
        chainProd (fun i => epochProduct α₂ (K₂ i m) (g₂ i m) (n₂ i)) π₂ y₂) atTop
      (𝓝 (chainProd (fun i => (partitionChain α₁).semigroup (∑ j ∈ range (n₁ i), t₁ i j)) π₁ y₁ *
        chainProd (fun i => (partitionChain α₂).semigroup (∑ j ∈ range (n₂ i), t₂ i j)) π₂ y₂)) :=
  (tendsto_epochCylinder α₁ K₁ g₁ t₁ n₁ hK₁ hg₁ π₁ y₁).mul
    (tendsto_epochCylinder α₂ K₂ g₂ t₂ n₂ hK₂ hg₂ π₂ y₂)

/-- Source: birkner_blath_mohle_steinrucken_tams2009, Lemma 6.1, p. 31.
Main theorem: for two isolated demes independently
following the variable-size Wright–Fisher bottleneck model (with background sizes `N₁ m, N₂ m → ∞`
and bottleneck severities `l_{i,m} / b_{i,m} → γ_i`), the labelled joint sample-genealogy
finite-dimensional cylinder probabilities converge to the product of the two time-changed Kingman
genealogies with clocks `R_d(t) = t + ∑ γ_i`. -/
theorem independent_demes_bottleneck_fdd (α₁ α₂ : Type*) [Fintype α₁] [DecidableEq α₁]
    [Fintype α₂] [DecidableEq α₂] {N₁ N₂ : ℕ → ℕ}
    (hN₁ : Tendsto (fun m => (N₁ m : ℝ)) atTop atTop)
    (hN₂ : Tendsto (fun m => (N₂ m : ℝ)) atTop atTop)
    {k : ℕ} (sched₁ : Fin k → BottleneckInterval N₁) (sched₂ : Fin k → BottleneckInterval N₂)
    (π₁ : Finpartition (univ : Finset α₁)) (y₁ : Fin k → Finpartition (univ : Finset α₁))
    (π₂ : Finpartition (univ : Finset α₂)) (y₂ : Fin k → Finpartition (univ : Finset α₂)) :
    Tendsto (fun m =>
        chainProd (fun i => (sched₁ i).matrix α₁ m) π₁ y₁ *
        chainProd (fun i => (sched₂ i).matrix α₂ m) π₂ y₂) atTop
      (𝓝 (chainProd (fun i => (partitionChain α₁).semigroup (sched₁ i).clockInc) π₁ y₁ *
        chainProd (fun i => (partitionChain α₂).semigroup (sched₂ i).clockInc) π₂ y₂)) :=
  (single_deme_bottleneck_fdd α₁ hN₁ sched₁ π₁ y₁).mul
    (single_deme_bottleneck_fdd α₂ hN₂ sched₂ π₂ y₂)

/-- Companion `J1` continuity diagnostic: on any discrete partition metric space (where distinct
partitions lie at distance `≥ 1`), the visited-state-set indicator `rangeIndicator P` is
`J1`-continuous. Consequently, paths that step `3 → 2 → 1` cannot `J1`-converge to a time-changed
Kingman path that jumps directly `3 → 1` across a bottleneck discontinuity `γ > 0`, confirming
that finite-dimensional convergence is the sharp mode of Lemma 6.1. -/
theorem bottleneck_j1_rangeIndicator_continuous {E : Type*} [MetricSpace E]
    (hsep : ∀ x y : E, dist x y < 1 → x = y) {T : ℝ} (P : Set E → Prop) :
    Continuous (rangeIndicator (T := T) P) :=
  continuous_rangeIndicator one_pos hsep P

end Rhone.Coalescent.IndependentDemesBottleneckLimit
