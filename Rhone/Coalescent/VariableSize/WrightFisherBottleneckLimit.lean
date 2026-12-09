/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.VariableSize.WrightFisherEpochLimit

/-!
# Bottleneck Wright–Fisher ancestral partition scaling limit (Lemma 6.1)

Formalizes the variable-size Wright–Fisher bottleneck schedule of Birkner, Blath, Möhle, and
Steinrücken (2009, Lemma 6.1, p. 31): baseline population size `M_N` interrupted by `r` short
severe bottlenecks at times `0 < τ_0 < ... < τ_{r-1}` with relative sizes `b_{N,i} → 0`,
`b_{N,i} M_N → ∞`, relative lengths `l_{N,i} → 0`, and severity ratios `l_{N,i} / b_{N,i} → γ_i`.
Proves convergence of all finite-dimensional transition cylinder probabilities at continuity
points of the jump clock `R(t) = t + ∑_{τ_i ≤ t} γ_i` to Kingman's coalescent run along `R`,
for both haploid (`M_N = N`) and diploid (`M_N = 2N`) Wright–Fisher models.

Source: birkner_blath_mohle_steinrucken_tams2009, Lemma 6.1, p. 31.
-/

@[expose] public section
noncomputable section

namespace Rhone.Coalescent.WrightFisherBottleneckLimit

open Finset Filter Topology Rhone.MarkovChain Rhone.Coalescent.WrightFisherEpochLimit

/-- Limiting jump clock `R(t) = t + ∑_{τ_i ≤ t} γ_i` for finitely many bottlenecks. -/
def bottleneckClock {r : ℕ} (τ γ : Fin r → ℝ) (t : ℝ) : ℝ :=
  t + ∑ i : Fin r, if τ i ≤ t then γ i else 0

/-- Scaling hypotheses of Birkner–Blath–Möhle–Steinrücken Lemma 6.1 relative to a baseline
gene-copy sequence `M : ℕ → ℕ` (`M_N = N` haploid, `M_N = 2N` diploid). -/
structure BottleneckSchedule (r : ℕ) (M : ℕ → ℕ) where
  τ : Fin r → ℝ
  γ : Fin r → ℝ
  b : ℕ → Fin r → ℝ
  l : ℕ → Fin r → ℝ
  hM : Tendsto (fun N => (M N : ℝ)) atTop atTop
  hτ_pos : ∀ i, 0 < τ i
  hτ_strict : StrictMono τ
  hγ_nonneg : ∀ i, 0 ≤ γ i
  hb_pos : ∀ N i, 0 < b N i
  hl_nonneg : ∀ N i, 0 ≤ l N i
  hb_zero : ∀ i, Tendsto (fun N => b N i) atTop (𝓝 0)
  hl_zero : ∀ i, Tendsto (fun N => l N i) atTop (𝓝 0)
  hbM : ∀ i, Tendsto (fun N => b N i * (M N : ℝ)) atTop atTop
  hγ_lim : ∀ i, Tendsto (fun N => l N i / b N i) atTop (𝓝 (γ i))

private theorem tendsto_natFloor_atTop {f : ℕ → ℝ} (hf : Tendsto f atTop atTop) :
    Tendsto (fun m => (⌊f m⌋₊ : ℝ)) atTop atTop := by
  refine tendsto_atTop.2 fun B => ?_
  filter_upwards [hf.eventually_ge_atTop (B + 1)] with m hm
  have hlt := Nat.lt_floor_add_one (f m)
  linarith

private theorem tendsto_floor_div_self {g : ℕ → ℝ} (hg : Tendsto g atTop atTop) :
    Tendsto (fun m => (⌊g m⌋₊ : ℝ) / g m) atTop (𝓝 1) := by
  have hinv : Tendsto (fun m => 1 / g m) atTop (𝓝 0) :=
    hg.inv_tendsto_atTop.congr fun m => by simp [one_div]
  have hlow : Tendsto (fun m => 1 - 1 / g m) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hinv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [hg.eventually_gt_atTop 0] with m hm
    have hlt := Nat.lt_floor_add_one (g m)
    have hne : g m ≠ 0 := hm.ne'
    rw [show 1 - 1 / g m = (g m - 1) / g m by field_simp]
    exact div_le_div_of_nonneg_right (by linarith) hm.le
  · filter_upwards [hg.eventually_gt_atTop 0] with m hm
    rw [div_le_one hm]
    exact Nat.floor_le hm.le

private theorem tendsto_floor_div_other {f g : ℕ → ℝ} {c : ℝ}
    (hg : Tendsto g atTop atTop) (hfg : Tendsto (fun m => f m / g m) atTop (𝓝 c))
    (hf0 : ∀ᶠ m in atTop, 0 ≤ f m) :
    Tendsto (fun m => (⌊f m⌋₊ : ℝ) / g m) atTop (𝓝 c) := by
  have hinv : Tendsto (fun m => 1 / g m) atTop (𝓝 0) :=
    hg.inv_tendsto_atTop.congr fun m => by simp [one_div]
  have hlow : Tendsto (fun m => f m / g m - 1 / g m) atTop (𝓝 c) := by
    simpa using hfg.sub hinv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hfg ?_ ?_
  · filter_upwards [hg.eventually_gt_atTop 0] with m hm
    have hlt := Nat.lt_floor_add_one (f m)
    rw [← sub_div]
    exact div_le_div_of_nonneg_right (by linarith) hm.le
  · filter_upwards [hg.eventually_gt_atTop 0, hf0] with m hm hf
    exact div_le_div_of_nonneg_right (Nat.floor_le hf) hm.le

private theorem tendsto_floor_div_floor {f g : ℕ → ℝ} {c : ℝ}
    (hg : Tendsto g atTop atTop) (hfg : Tendsto (fun m => f m / g m) atTop (𝓝 c))
    (hf0 : ∀ᶠ m in atTop, 0 ≤ f m) :
    Tendsto (fun m => (⌊f m⌋₊ : ℝ) / (⌊g m⌋₊ : ℝ)) atTop (𝓝 c) := by
  have h1 := tendsto_floor_div_other hg hfg hf0
  have h2 := tendsto_floor_div_self hg
  have hq : Tendsto (fun m => ((⌊f m⌋₊ : ℝ) / g m) / ((⌊g m⌋₊ : ℝ) / g m)) atTop (𝓝 (c / 1)) :=
    h1.div h2 one_ne_zero
  rw [div_one] at hq
  refine hq.congr' ?_
  filter_upwards [hg.eventually_gt_atTop 0] with m hm
  have hne : g m ≠ 0 := hm.ne'
  field_simp

/-- Number of bottleneck times `τ i` at or before `t`. -/
def bottleneckCount {r : ℕ} (τ : Fin r → ℝ) (t : ℝ) : ℕ :=
  (Finset.univ.filter fun i : Fin r => τ i ≤ t).card

theorem bottleneckCount_le {r : ℕ} (τ : Fin r → ℝ) (t : ℝ) : bottleneckCount τ t ≤ r := by
  unfold bottleneckCount
  simpa using card_le_univ (Finset.univ.filter fun i : Fin r => τ i ≤ t)

theorem bottleneckCount_mono {r : ℕ} (τ : Fin r → ℝ) {u v : ℝ} (huv : u ≤ v) :
    bottleneckCount τ u ≤ bottleneckCount τ v := by
  apply card_le_card
  intro i hi
  simp only [mem_filter, mem_univ, true_and] at hi ⊢
  exact hi.trans huv

theorem bottleneckCount_iff_lt {r : ℕ} {τ : Fin r → ℝ} (hτ : StrictMono τ) (t : ℝ) (i : Fin r) :
    τ i ≤ t ↔ (i : ℕ) < bottleneckCount τ t := by
  let S : Finset (Fin r) := Finset.univ.filter fun j => τ j ≤ t
  have hdown : ∀ x ∈ S, ∀ y : Fin r, (y : ℕ) ≤ (x : ℕ) → y ∈ S := by
    intro x hx y hyx
    simp only [S, mem_filter, mem_univ, true_and] at hx ⊢
    exact (hτ.monotone (show y ≤ x from hyx)).trans hx
  have hcard_lt : ∀ x ∈ S, (x : ℕ) < S.card := by
    intro x hx
    have hsub : (Finset.univ.filter fun y : Fin r => (y : ℕ) ≤ (x : ℕ)) ⊆ S :=
      fun y hy => hdown x hx y (mem_filter.1 hy).2
    have hle := card_le_card hsub
    have hcount : (Finset.univ.filter fun y : Fin r => (y : ℕ) ≤ (x : ℕ)).card = (x : ℕ) + 1 := by
      have himg : (Finset.univ.filter fun y : Fin r => (y : ℕ) ≤ (x : ℕ)).image
          (fun y : Fin r => (y : ℕ)) = Finset.range ((x : ℕ) + 1) := by
        ext n
        simp only [mem_image, mem_filter, mem_univ, true_and, mem_range]
        constructor
        · rintro ⟨y, hy, rfl⟩
          omega
        · intro hn
          exact ⟨⟨n, lt_of_lt_of_le hn (Nat.succ_le_of_lt x.isLt)⟩, Nat.le_of_lt_succ hn, rfl⟩
      rw [← card_image_of_injective _ Fin.val_injective, himg, card_range]
    omega
  constructor
  · intro hi
    exact hcard_lt i (by simp [S, hi])
  · intro hlt
    by_contra hnot
    have hgt : t < τ i := lt_of_not_ge hnot
    have hsub : S ⊆ Finset.univ.filter fun y : Fin r => (y : ℕ) < (i : ℕ) := by
      intro y hy
      simp only [S, mem_filter, mem_univ, true_and] at hy ⊢
      by_contra hge
      have hiy : (i : ℕ) ≤ (y : ℕ) := le_of_not_gt hge
      have : τ i ≤ τ y := hτ.monotone (show i ≤ y from hiy)
      linarith
    have hle := card_le_card hsub
    have hcount : (Finset.univ.filter fun y : Fin r => (y : ℕ) < (i : ℕ)).card = (i : ℕ) := by
      have himg : (Finset.univ.filter fun y : Fin r => (y : ℕ) < (i : ℕ)).image
          (fun y : Fin r => (y : ℕ)) = Finset.range (i : ℕ) := by
        ext n
        simp only [mem_image, mem_filter, mem_univ, true_and, mem_range]
        constructor
        · rintro ⟨y, hy, rfl⟩
          exact hy
        · intro hn
          exact ⟨⟨n, hn.trans i.isLt⟩, hn, rfl⟩
      rw [← card_image_of_injective _ Fin.val_injective, himg, card_range]
    change (i : ℕ) < S.card at hlt
    omega

/-- Left endpoint of the `j`-th baseline gap in `[u, v]` (shifted by the preceding bottleneck
duration `l N (a + j - 1)` when `j ≥ 1`). -/
def gapStart {r : ℕ} {M : ℕ → ℕ} (S : BottleneckSchedule r M) (u v : ℝ) (N a j : ℕ) : ℝ :=
  if j = 0 then u
  else if h : a + (j - 1) < r then S.τ ⟨a + (j - 1), h⟩ + S.l N ⟨a + (j - 1), h⟩
  else v

/-- Limiting left endpoint of the `j`-th baseline gap in `[u, v]`. -/
def gapStartLim {r : ℕ} {M : ℕ → ℕ} (S : BottleneckSchedule r M) (u v : ℝ) (a j : ℕ) : ℝ :=
  if j = 0 then u
  else if h : a + (j - 1) < r then S.τ ⟨a + (j - 1), h⟩
  else v

/-- Right endpoint of the `j`-th baseline gap in `[u, v]`. -/
def gapEnd {r : ℕ} {M : ℕ → ℕ} (S : BottleneckSchedule r M) (v : ℝ) (a c j : ℕ) : ℝ :=
  if j < c - a then
    if h : a + j < r then S.τ ⟨a + j, h⟩ else v
  else v

/-- Census size of the `p`-th alternating epoch inside `[u, v]` (`p = 2j` baseline `M N`,
`p = 2j + 1` bottleneck `⌊b N (a + j) * M N⌋₊`). -/
def intervalEpochSize {r : ℕ} {M : ℕ → ℕ} (S : BottleneckSchedule r M) (N a p : ℕ) : ℕ :=
  if p % 2 = 0 then M N
  else if h : a + p / 2 < r then ⌊S.b N ⟨a + p / 2, h⟩ * (M N : ℝ)⌋₊
  else M N

/-- Generation count of the `p`-th alternating epoch inside `[u, v]`. -/
def intervalEpochLen {r : ℕ} {M : ℕ → ℕ} (S : BottleneckSchedule r M) (u v : ℝ)
    (N a c p : ℕ) : ℕ :=
  if p % 2 = 0 then
    ⌊(gapEnd S v a c (p / 2) - gapStart S u v N a (p / 2)) * (M N : ℝ)⌋₊
  else if h : a + p / 2 < r then
    ⌊S.l N ⟨a + p / 2, h⟩ * (M N : ℝ)⌋₊
  else 0

/-- Limiting coalescent duration of the `p`-th alternating epoch inside `[u, v]`. -/
def intervalEpochTime {r : ℕ} {M : ℕ → ℕ} (S : BottleneckSchedule r M) (u v : ℝ)
    (a c p : ℕ) : ℝ :=
  if p % 2 = 0 then
    gapEnd S v a c (p / 2) - gapStartLim S u v a (p / 2)
  else if h : a + p / 2 < r then
    S.γ ⟨a + p / 2, h⟩
  else 0

/-- Number of alternating epochs inside `[u, v]` (baseline gaps plus intervening bottlenecks). -/
def intervalEpochCount {r : ℕ} {M : ℕ → ℕ} (S : BottleneckSchedule r M) (u v : ℝ) : ℕ :=
  2 * (bottleneckCount S.τ v - bottleneckCount S.τ u) + 1

/-- Inhomogeneous variable-size Wright–Fisher ancestral partition transition matrix across
`[u, v]`. -/
def intervalMatrix (α : Type*) [Fintype α] [DecidableEq α]
    {r : ℕ} {M : ℕ → ℕ} (S : BottleneckSchedule r M) (u v : ℝ) (N : ℕ) :
    Matrix (Finpartition (univ : Finset α)) (Finpartition (univ : Finset α)) ℝ :=
  epochProduct α
    (intervalEpochSize S N (bottleneckCount S.τ u))
    (intervalEpochLen S u v N (bottleneckCount S.τ u) (bottleneckCount S.τ v))
    (intervalEpochCount S u v)

private theorem sum_gap_telescope {r : ℕ} {M : ℕ → ℕ} (S : BottleneckSchedule r M)
    (u v : ℝ) (a c : ℕ) (hac : a ≤ c) (hcr : c ≤ r) :
    ∑ j ∈ range (c - a + 1), (gapEnd S v a c j - gapStartLim S u v a j) = v - u := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hac
  rw [Nat.add_sub_cancel_left]
  induction n with
  | zero =>
    simp [gapEnd, gapStartLim]
  | succ n ih =>
    have hlt : a + n < r := by omega
    have ih' := ih (by omega) (by omega)
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have hsplit : ∑ j ∈ range n,
        (gapEnd S v a (a + (n + 1)) j - gapStartLim S u v a j) =
        ∑ j ∈ range n, (gapEnd S v a (a + n) j - gapStartLim S u v a j) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' : j < n := Finset.mem_range.1 hj
      simp [gapEnd, hj', Nat.lt_succ_of_lt hj']
    rw [hsplit]
    rw [Finset.sum_range_succ] at ih'
    have hlast_old : gapEnd S v a (a + n) n = v := by
      simp [gapEnd]
    have hpen_new : gapEnd S v a (a + (n + 1)) n = S.τ ⟨a + n, hlt⟩ := by
      simp [gapEnd, hlt]
    have hlast_new : gapEnd S v a (a + (n + 1)) (n + 1) = v := by
      simp [gapEnd]
    have hstart_new : gapStartLim S u v a (n + 1) = S.τ ⟨a + n, hlt⟩ := by
      simp [gapStartLim, hlt]
    rw [hlast_old] at ih'
    rw [hpen_new, hlast_new, hstart_new]
    linarith

private theorem sum_intervalEpochTime {r : ℕ} {M : ℕ → ℕ} (S : BottleneckSchedule r M)
    {u v : ℝ} (huv : u ≤ v) :
    ∑ p ∈ range (intervalEpochCount S u v),
        intervalEpochTime S u v (bottleneckCount S.τ u) (bottleneckCount S.τ v) p =
      bottleneckClock S.τ S.γ v - bottleneckClock S.τ S.γ u := by
  set a := bottleneckCount S.τ u
  set c := bottleneckCount S.τ v
  have hac : a ≤ c := bottleneckCount_mono S.τ huv
  have hcr : c ≤ r := bottleneckCount_le S.τ v
  set n := c - a
  have hsplit : ∀ m : ℕ,
      ∑ p ∈ range (2 * m + 1), intervalEpochTime S u v a c p =
        (∑ j ∈ range (m + 1), (gapEnd S v a c j - gapStartLim S u v a j)) +
        (∑ j ∈ range m, if h : a + j < r then S.γ ⟨a + j, h⟩ else 0) := by
    intro m
    induction m with
    | zero =>
      simp [intervalEpochTime]
    | succ m ih =>
      have h1 : 2 * (m + 1) + 1 = (2 * m + 1) + 2 := by omega
      have heven : intervalEpochTime S u v a c (2 * m + 1 + 1) =
          gapEnd S v a c (m + 1) - gapStartLim S u v a (m + 1) := by
        unfold intervalEpochTime
        have hmod : (2 * m + 1 + 1) % 2 = 0 := by omega
        have hdiv : (2 * m + 1 + 1) / 2 = m + 1 := by omega
        rw [ite_eq_left hmod, hdiv]
      have hodd : intervalEpochTime S u v a c (2 * m + 1) =
          if h : a + m < r then S.γ ⟨a + m, h⟩ else 0 := by
        unfold intervalEpochTime
        have hmod : ¬ (2 * m + 1) % 2 = 0 := by omega
        have hdiv : (2 * m + 1) / 2 = m := by omega
        rw [ite_eq_right hmod, hdiv]
      have hrhs1 : ∑ j ∈ range (m + 1 + 1), (gapEnd S v a c j - gapStartLim S u v a j) =
          (∑ j ∈ range (m + 1), (gapEnd S v a c j - gapStartLim S u v a j)) +
            (gapEnd S v a c (m + 1) - gapStartLim S u v a (m + 1)) :=
        Finset.sum_range_succ _ (m + 1)
      have hrhs2 : (∑ j ∈ range (m + 1), if h : a + j < r then S.γ ⟨a + j, h⟩ else 0) =
          (∑ j ∈ range m, if h : a + j < r then S.γ ⟨a + j, h⟩ else 0) +
            (if h : a + m < r then S.γ ⟨a + m, h⟩ else 0) :=
        Finset.sum_range_succ _ m
      rw [h1, Finset.sum_range_succ, Finset.sum_range_succ, ih, heven, hodd, hrhs1, hrhs2]
      ring
  change ∑ p ∈ range (2 * n + 1), intervalEpochTime S u v a c p = _
  rw [hsplit n, sum_gap_telescope S u v a c hac hcr]
  have hγdiff :
      (∑ i : Fin r, if S.τ i ≤ v then S.γ i else 0) -
        (∑ i : Fin r, if S.τ i ≤ u then S.γ i else 0) =
      ∑ j ∈ range n, if h : a + j < r then S.γ ⟨a + j, h⟩ else 0 := by
    rw [← Finset.sum_sub_distrib]
    have hterm : ∀ i : Fin r,
        (if S.τ i ≤ v then S.γ i else 0) - (if S.τ i ≤ u then S.γ i else 0) =
        if a ≤ (i : ℕ) ∧ (i : ℕ) < c then S.γ i else 0 := by
      intro i
      by_cases h1 : (i : ℕ) < a
      · have h2 : (i : ℕ) < c := lt_of_lt_of_le h1 hac
        have hu : S.τ i ≤ u := (bottleneckCount_iff_lt S.hτ_strict u i).2 h1
        have hv : S.τ i ≤ v := (bottleneckCount_iff_lt S.hτ_strict v i).2 h2
        simp [hu, hv, not_le.2 h1]
      · have hge : a ≤ (i : ℕ) := not_lt.1 h1
        have hu : ¬ S.τ i ≤ u := fun h => h1 ((bottleneckCount_iff_lt S.hτ_strict u i).1 h)
        by_cases h2 : (i : ℕ) < c
        · have hv : S.τ i ≤ v := (bottleneckCount_iff_lt S.hτ_strict v i).2 h2
          simp [hu, hv, hge, h2]
        · have hv : ¬ S.τ i ≤ v := fun h => h2 ((bottleneckCount_iff_lt S.hτ_strict v i).1 h)
          simp [hu, hv, h2]
    simp_rw [hterm]
    rw [← Finset.sum_filter]
    symm
    refine Finset.sum_bij (fun j (hj : j ∈ range n) =>
        (⟨a + j, by have := Finset.mem_range.1 hj; omega⟩ : Fin r)) ?_ ?_ ?_ ?_
    · intro j hj
      have hj' : j < n := Finset.mem_range.1 hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    · intro j1 _ j2 _ heq
      have := congrArg Fin.val heq
      dsimp at this
      omega
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact ⟨(i : ℕ) - a, Finset.mem_range.2 (by omega), Fin.ext (by dsimp; omega)⟩
    · intro j hj
      have hj' : j < n := Finset.mem_range.1 hj
      have hlt : a + j < r := by omega
      simp [hlt]
  unfold bottleneckClock
  linarith

private theorem gap_pos {r : ℕ} {M : ℕ → ℕ} (S : BottleneckSchedule r M)
    {u v : ℝ} (huv : u ≤ v) (hv_cont : ∀ i, S.τ i ≠ v)
    (j : ℕ) (hj : j ≤ bottleneckCount S.τ v - bottleneckCount S.τ u) :
    0 ≤ gapEnd S v (bottleneckCount S.τ u) (bottleneckCount S.τ v) j -
      gapStartLim S u v (bottleneckCount S.τ u) j ∧
      (j ≠ 0 → 0 < gapEnd S v (bottleneckCount S.τ u) (bottleneckCount S.τ v) j -
        gapStartLim S u v (bottleneckCount S.τ u) j) := by
  set a := bottleneckCount S.τ u
  set c := bottleneckCount S.τ v
  have hac : a ≤ c := bottleneckCount_mono S.τ huv
  have hcr : c ≤ r := bottleneckCount_le S.τ v
  rcases Nat.eq_zero_or_pos j with rfl | hjpos
  · simp only [gapStartLim, ↓reduceIte, ne_eq, not_true_eq_false, IsEmpty.forall_iff, and_true]
    unfold gapEnd
    split_ifs with h1 h2
    · have hlt : ¬ (a + 0 < a) := by omega
      have hnotle : ¬ S.τ ⟨a + 0, h2⟩ ≤ u := by
        rw [bottleneckCount_iff_lt S.hτ_strict u ⟨a + 0, h2⟩]
        exact hlt
      linarith
    · exact sub_nonneg.2 huv
    · exact sub_nonneg.2 huv
  · have hprev : a + (j - 1) < r := by omega
    have hstart : gapStartLim S u v a j = S.τ ⟨a + (j - 1), hprev⟩ := by
      simp [gapStartLim, hjpos.ne', hprev]
    have hstrict : 0 < gapEnd S v a c j - gapStartLim S u v a j := by
      rw [hstart]
      unfold gapEnd
      split_ifs with h1 h2
      · have hlt : (⟨a + (j - 1), hprev⟩ : Fin r) < ⟨a + j, h2⟩ := by
          change a + (j - 1) < a + j
          omega
        exact sub_pos.2 (S.hτ_strict hlt)
      · omega
      · have hle : S.τ ⟨a + (j - 1), hprev⟩ ≤ v := by
          rw [bottleneckCount_iff_lt S.hτ_strict v ⟨a + (j - 1), hprev⟩]
          change a + (j - 1) < c
          omega
        exact sub_pos.2 (lt_of_le_of_ne hle (hv_cont _))
    exact ⟨hstrict.le, fun _ => hstrict⟩

/-- Convergence of the inhomogeneous variable-size Wright–Fisher ancestral partition matrix over
any interval `[u, v]` whose right endpoint avoids the bottleneck times `τ_i` to Kingman's
coalescent run by `R(v) - R(u)`.

Source: birkner_blath_mohle_steinrucken_tams2009, Lemma 6.1, p. 31. -/
theorem wf_bottleneck_interval_tendsto_kingman
    (α : Type*) [Fintype α] [DecidableEq α]
    {r : ℕ} {M : ℕ → ℕ} (S : BottleneckSchedule r M)
    {u v : ℝ} (huv : u ≤ v) (hv_cont : ∀ i, S.τ i ≠ v)
    (π σ : Finpartition (univ : Finset α)) :
    Tendsto (fun N => intervalMatrix α S u v N π σ) atTop
      (𝓝 ((partitionChain α).semigroup
        (bottleneckClock S.τ S.γ v - bottleneckClock S.τ S.γ u) π σ)) := by
  set a := bottleneckCount S.τ u
  set c := bottleneckCount S.τ v
  have hac : a ≤ c := bottleneckCount_mono S.τ huv
  have hcr : c ≤ r := bottleneckCount_le S.τ v
  rw [← sum_intervalEpochTime S huv]
  refine tendsto_epochProduct α
    (fun N p => intervalEpochSize S N a p)
    (fun N p => intervalEpochLen S u v N a c p)
    (intervalEpochTime S u v a c)
    (intervalEpochCount S u v) ?_ ?_ π σ
  · intro p hp
    unfold intervalEpochSize
    split_ifs with hmod hlt
    · exact S.hM
    · exact tendsto_natFloor_atTop (S.hbM ⟨a + p / 2, hlt⟩)
    · exact S.hM
  · intro p hp
    have hp_bound : p / 2 ≤ c - a := by
      unfold intervalEpochCount at hp
      omega
    unfold intervalEpochSize intervalEpochLen intervalEpochTime
    by_cases hmod : p % 2 = 0
    · simp only [hmod, ↓reduceIte]
      have hgap := gap_pos S huv hv_cont (p / 2) hp_bound
      rcases Nat.eq_zero_or_pos (p / 2) with h0 | hjpos
      · simp only [gapStart, gapStartLim, h0, ↓reduceIte] at hgap ⊢
        have hconst : Tendsto (fun N =>
            ((gapEnd S v a c 0 - u) * (M N : ℝ)) / (M N : ℝ)) atTop (𝓝 (gapEnd S v a c 0 - u)) := by
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [S.hM.eventually_gt_atTop 0] with N hN
          have hne : (M N : ℝ) ≠ 0 := hN.ne'
          field_simp
        refine tendsto_floor_div_other S.hM hconst ?_
        filter_upwards [S.hM.eventually_gt_atTop 0] with N hN
        exact mul_nonneg hgap.1 hN.le
      · have hprev : a + (p / 2 - 1) < r := by omega
        have hdiff_lim : Tendsto (fun N =>
            gapEnd S v a c (p / 2) - gapStart S u v N a (p / 2)) atTop
            (𝓝 (gapEnd S v a c (p / 2) - gapStartLim S u v a (p / 2))) := by
          have heq : ∀ N, gapEnd S v a c (p / 2) - gapStart S u v N a (p / 2) =
              (gapEnd S v a c (p / 2) - gapStartLim S u v a (p / 2)) -
                S.l N ⟨a + (p / 2 - 1), hprev⟩ := by
            intro N
            simp only [gapStart, gapStartLim, hjpos.ne', ↓reduceIte, hprev, ↓reduceDIte]
            ring
          simp_rw [heq]
          simpa using tendsto_const_nhds.sub (S.hl_zero ⟨a + (p / 2 - 1), hprev⟩)
        have hdiv : Tendsto (fun N =>
            ((gapEnd S v a c (p / 2) - gapStart S u v N a (p / 2)) * (M N : ℝ)) / (M N : ℝ))
            atTop (𝓝 (gapEnd S v a c (p / 2) - gapStartLim S u v a (p / 2))) := by
          refine hdiff_lim.congr' ?_
          filter_upwards [S.hM.eventually_gt_atTop 0] with N hN
          have hne : (M N : ℝ) ≠ 0 := hN.ne'
          field_simp
        refine tendsto_floor_div_other S.hM hdiv ?_
        filter_upwards [S.hM.eventually_gt_atTop 0,
          hdiff_lim.eventually (lt_mem_nhds (hgap.2 hjpos.ne'))] with N hN hd
        exact mul_nonneg hd.le hN.le
    · simp only [hmod, ↓reduceIte]
      have hlt : a + p / 2 < r := by
        unfold intervalEpochCount at hp
        omega
      simp only [hlt, ↓reduceDIte]
      let i : Fin r := ⟨a + p / 2, hlt⟩
      have hratio : Tendsto (fun N => (S.l N i * (M N : ℝ)) / (S.b N i * (M N : ℝ)))
          atTop (𝓝 (S.γ i)) := by
        refine (S.hγ_lim i).congr' ?_
        filter_upwards [S.hM.eventually_gt_atTop 0] with N hN
        have hne : (M N : ℝ) ≠ 0 := hN.ne'
        field_simp
      refine tendsto_floor_div_floor (S.hbM i) hratio ?_
      filter_upwards [S.hM.eventually_gt_atTop 0] with N hN
      exact mul_nonneg (S.hl_nonneg N i) hN.le

/-- Finite-dimensional cylinder convergence for the variable-size bottleneck Wright–Fisher
ancestral partition process at all continuity points of `R(t) = t + ∑_{τ_i ≤ t} γ_i`.

Source: birkner_blath_mohle_steinrucken_tams2009, Lemma 6.1, p. 31. -/
theorem wf_bottleneck_fdd (α : Type*) [Fintype α] [DecidableEq α]
    {r : ℕ} {M : ℕ → ℕ} (S : BottleneckSchedule r M)
    {k : ℕ} (t : Fin k → ℝ) (ht : Monotone t) (h0 : ∀ j, 0 ≤ t j)
    (hcont : ∀ j i, S.τ i ≠ t j)
    (π : Finpartition (univ : Finset α)) (y : Fin k → Finpartition (univ : Finset α)) :
    Tendsto (fun N =>
        chainProd (fun j : Fin k =>
          intervalMatrix α S ((Fin.cons 0 t : Fin (k + 1) → ℝ) j.castSucc) (t j) N) π y)
      atTop
      (𝓝 ((partitionChain α).fddMass π (fun j => bottleneckClock S.τ S.γ (t j)) y)) := by
  unfold chainProd RateChain.fddMass
  refine tendsto_finsetProd _ fun j _ => ?_
  set s : ℝ := (Fin.cons 0 t : Fin (k + 1) → ℝ) j.castSucc with hs_def
  have hsle : s ≤ t j := by
    have := RateChain.fdd_increment_nonneg ht h0 j
    linarith
  have hR0 : bottleneckClock S.τ S.γ 0 = 0 := by
    unfold bottleneckClock
    have hzero : ∀ i : Fin r, ¬ S.τ i ≤ 0 := fun i => not_le.2 (S.hτ_pos i)
    simp [hzero]
  have hRs : (Fin.cons 0 (fun j => bottleneckClock S.τ S.γ (t j)) : Fin (k + 1) → ℝ) j.castSucc =
      bottleneckClock S.τ S.γ s := by
    rcases Nat.eq_zero_or_pos (j : ℕ) with hj0 | hjpos
    · have hjz : j.castSucc = (0 : Fin (k + 1)) := Fin.ext hj0
      rw [hs_def, hjz, Fin.cons_zero, Fin.cons_zero, hR0]
    · let j' : Fin k := ⟨(j : ℕ) - 1, by have := j.isLt; omega⟩
      have hjs : j.castSucc = j'.succ := Fin.ext (by simp [j']; omega)
      rw [hs_def, hjs, Fin.cons_succ, Fin.cons_succ]
  rw [hRs]
  exact wf_bottleneck_interval_tendsto_kingman α S hsle (hcont j) _ _

/-- Haploid (`M_N = N` baseline gene copies) variable-size bottleneck Wright–Fisher scaling limit:
all finite-dimensional distributions at continuity points of `R(t) = t + ∑_{τ_i ≤ t} γ_i`
converge to Kingman's coalescent run along `R`.

Source: birkner_blath_mohle_steinrucken_tams2009, Lemma 6.1, p. 31. -/
theorem wf_haploid_varying_n_bottleneck_fdd (α : Type*) [Fintype α] [DecidableEq α]
    {r : ℕ} (S : BottleneckSchedule r id)
    {k : ℕ} (t : Fin k → ℝ) (ht : Monotone t) (h0 : ∀ j, 0 ≤ t j)
    (hcont : ∀ j i, S.τ i ≠ t j)
    (π : Finpartition (univ : Finset α)) (y : Fin k → Finpartition (univ : Finset α)) :
    Tendsto (fun N =>
        chainProd (fun j : Fin k =>
          intervalMatrix α S ((Fin.cons 0 t : Fin (k + 1) → ℝ) j.castSucc) (t j) N) π y)
      atTop
      (𝓝 ((partitionChain α).fddMass π (fun j => bottleneckClock S.τ S.γ (t j)) y)) :=
  wf_bottleneck_fdd α S t ht h0 hcont π y

/-- Diploid (`N` individuals, `M_N = 2N` baseline gene copies, coalescent time unit `2N`
generations) variable-size bottleneck Wright–Fisher scaling limit: matches `wfDiploid N` at the
baseline census and converges in all finite-dimensional distributions at continuity points of
`R(t) = t + ∑_{τ_i ≤ t} γ_i` to Kingman's coalescent run along `R`.

Source: birkner_blath_mohle_steinrucken_tams2009, Lemma 6.1, p. 31; ewens2004, sec. 3.2. -/
theorem wf_diploid_varying_n_bottleneck_fdd (α : Type*) [Fintype α] [DecidableEq α]
    {r : ℕ} (S : BottleneckSchedule r (fun N => 2 * N))
    {k : ℕ} (t : Fin k → ℝ) (ht : Monotone t) (h0 : ∀ j, 0 ≤ t j)
    (hcont : ∀ j i, S.τ i ≠ t j)
    (π : Finpartition (univ : Finset α)) (y : Fin k → Finpartition (univ : Finset α)) :
    (∀ N : ℕ, (wfModel (2 * N)).countKernel = wfDiploid N) ∧
    Tendsto (fun N =>
        chainProd (fun j : Fin k =>
          intervalMatrix α S ((Fin.cons 0 t : Fin (k + 1) → ℝ) j.castSucc) (t j) N) π y)
      atTop
      (𝓝 ((partitionChain α).fddMass π (fun j => bottleneckClock S.τ S.γ (t j)) y)) :=
  ⟨fun N => wfModel_countKernel (2 * N), wf_bottleneck_fdd α S t ht h0 hcont π y⟩

end Rhone.Coalescent.WrightFisherBottleneckLimit
