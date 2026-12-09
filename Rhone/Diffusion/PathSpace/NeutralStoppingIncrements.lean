/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Diffusion.PathSpace.CompactJ1Interpolation

/-! # Uniform stopped increments for neutral frequency paths -/

@[expose] public section

namespace Rhone.Diffusion
open Filter Topology MeasureTheory MarkovChain Rhone.Analysis
open Rhone.MarkovChain.External.RandomTrees.Skorokhod
open scoped NNReal

theorem rescaledPath_at_updateIndex {τ : ℝ} (hτ : 0 < τ) (a : ℕ → ℝ) (k : ℕ) :
    rescaledPath τ a ⟨(k : ℝ) / τ, by positivity⟩ = a k := by
  change interpolate a (τ * ((k : ℝ) / τ)) = _
  rw [show τ * ((k : ℝ) / τ) = (k : ℝ) by field_simp, interpolate_natCast]

theorem integerGridPath_at_updateIndex {T τ : ℝ} (hT : 0 < T) (hτ : 0 < τ)
    (a : ℕ → ℝ) (k : ℕ) (hk : (k : ℝ) / τ ≤ T) :
    integerGridPath (1 / τ) hT a ⟨(k : ℝ) / τ, by positivity, hk⟩ = a k := by
  rw [integerGridPath_apply (by positivity) hT]
  have he : ((k : ℝ) / τ) / (1 / τ) = k := by field_simp
  change a ⌊((k : ℝ) / τ) / (1 / τ)⌋₊ = _
  rw [he, Nat.floor_natCast]

theorem grid_increment_le_of_interpolationModulus {T c δ d : ℝ} (hT : 0 < T) (hc : 0 < c)
    {j : ℕ} (hTj : T ≤ (j : ℝ)+1) {a : ℕ → ℝ} (hm : ModulusAt j d (rescaledPath c a))
    (hmesh : δ + 2 / c ≤ d) (s t : Set.Icc (0 : ℝ) T) (hst : dist (s : ℝ) (t : ℝ) ≤ δ) :
    dist (integerGridPath (1/c) hT a s) (integerGridPath (1/c) hT a t) ≤ 1 / (j+1) := by
  let anchor (r : Set.Icc (0 : ℝ) T) : ℝ≥0 :=
    ⟨(⌊c * (r : ℝ)⌋₊ : ℝ) / c, by positivity⟩
  have hn (r : Set.Icc (0 : ℝ) T) : 0 ≤ c * (r : ℝ) := mul_nonneg hc.le r.2.1
  have hhi (r : Set.Icc (0 : ℝ) T) : (anchor r : ℝ) ≤ r := by
    apply (div_le_iff₀ hc).2
    simpa only [mul_comm] using Nat.floor_le (hn r)
  have hlo (r : Set.Icc (0 : ℝ) T) : (r : ℝ) - 1 / c ≤ anchor r := by
    change (r : ℝ) - 1 / c ≤ (⌊c * (r : ℝ)⌋₊ : ℝ) / c
    apply (le_div_iff₀ hc).2
    have he : ((r : ℝ) - 1 / c) * c = c * (r : ℝ) - 1 := by field_simp
    rw [he]
    linarith [Nat.lt_floor_add_one (c * (r : ℝ))]
  have hd (r : Set.Icc (0 : ℝ) T) : dist (anchor r : ℝ) (r : ℝ) ≤ 1 / c := by
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (hhi r))]
    linarith [hlo r]
  have hanchors : dist (anchor s) (anchor t) ≤ d := by
    have hs := hd s
    have ht := hd t
    rw [dist_comm] at ht
    have htri := dist_triangle4 (anchor s : ℝ) (s : ℝ) (t : ℝ) (anchor t : ℝ)
    have he : dist (anchor s) (anchor t) = dist (anchor s : ℝ) (anchor t : ℝ) := rfl
    rw [he]
    linarith [show (2 : ℝ) / c = 1/c + 1/c by ring]
  have hh (r : Set.Icc (0 : ℝ) T) :
      integerGridPath (1/c) hT a r = rescaledPath c a (anchor r) := by
    rw [integerGridPath_apply (by positivity) hT, rescaledPath_at_updateIndex hc]
    have he : (r : ℝ) / (1 / c) = c * (r : ℝ) := by field_simp
    rw [he]
  rw [hh s, hh t]
  exact hm _ _ ((hhi s).trans (s.2.2.trans hTj)) ((hhi t).trans (t.2.2.trans hTj)) hanchors

def GridOscillationExceeds {T : ℝ} (hT : 0 < T) (c δ ε : ℝ) (a : ℕ → ℝ) : Prop :=
  ∃ s t : Set.Icc (0 : ℝ) T, dist (s : ℝ) (t : ℝ) ≤ δ ∧
    ε ≤ dist (integerGridPath (1/c) hT a s) (integerGridPath (1/c) hT a t)

set_option maxHeartbeats 480000 in
theorem grid_aldous_of_interpolationModulus
    {S : ℕ → Type*} [∀ N, MeasurableSpace (S N)]
    (μ : ∀ N, Measure (ℕ → S N)) (y : ∀ N, S N → ℝ) (c : ℕ → ℝ)
    (hclock : Tendsto c atTop atTop)
    (hm : ∀ j : ℕ, ∀ η : ℝ, 0 < η → ∃ d > 0, ∀ N,
      μ N {ω | ¬ ModulusAt j d (rescaledPath (c N) fun k => y N (ω k))} ≤ ENNReal.ofReal η)
    {T ε η : ℝ} (hT : 0 < T) (hε : 0 < ε) (hη : 0 < η) :
    ∃ δ > 0, ∀ᶠ N in atTop,
      μ N {ω | GridOscillationExceeds hT (c N) δ ε (fun k => y N (ω k))} ≤ ENNReal.ofReal η := by
  obtain ⟨j, hj⟩ := exists_nat_gt (max T (1 / ε))
  have hTj : T ≤ (j : ℝ) + 1 := by linarith [(le_max_left T (1/ε)).trans hj.le]
  have hje : 1 / ((j : ℝ) + 1) < ε := by
    apply (div_lt_iff₀ (by positivity)).2
    have he := (div_lt_iff₀ hε).1 ((le_max_right _ _).trans_lt hj)
    linarith
  obtain ⟨d, hd, hmass⟩ := hm j η hη
  refine ⟨d/2, by positivity, ?_⟩
  filter_upwards [(tendsto_atTop.1 hclock) (max 1 (4/d))] with N hN
  have hc : 0 < c N := lt_of_lt_of_le one_pos ((le_max_left _ _).trans hN)
  have hh : 4 / d ≤ c N := (le_max_right _ _).trans hN
  have hmesh : d/2 + 2 / c N ≤ d := by
    have hp := (div_le_iff₀ hd).1 hh
    have he : 2 / c N ≤ d/2 := (div_le_iff₀ hc).2 (by nlinarith)
    linarith
  refine (measure_mono ?_).trans (hmass N)
  rintro ω ⟨s,t,hst,hl⟩ hgood
  have hh' := grid_increment_le_of_interpolationModulus hT hc hTj hgood hmesh s t hst
  exact (not_le.mpr (hh'.trans_lt hje)) hl

theorem grid_aldous_pair_of_oscillation {S : Type*} [MeasurableSpace S]
    (μ : Measure (ℕ → S)) (y : S → ℝ) {T c δ ε η : ℝ} (hT : 0 < T)
    (h : μ {ω | GridOscillationExceeds hT c δ ε (fun k => y (ω k))} ≤ ENNReal.ofReal η)
    (s t : (ℕ → S) → Set.Icc (0 : ℝ) T)
    (hst : ∀ ω, dist (s ω : ℝ) (t ω : ℝ) ≤ δ) :
    μ {ω | ε ≤ dist (integerGridPath (1/c) hT (fun k => y (ω k)) (s ω))
      (integerGridPath (1/c) hT (fun k => y (ω k)) (t ω))} ≤ ENNReal.ofReal η := by
  refine (measure_mono ?_).trans h
  intro ω hω
  exact ⟨s ω, t ω, hst ω, hω⟩

theorem grid_aldous_bounded_update_pairs {S : Type*} [MeasurableSpace S]
    (μ : Measure (ℕ → S)) (y : S → ℝ) {T c δ ε η : ℝ} (hT : 0 < T) (hc : 0 < c)
    (h : μ {ω | GridOscillationExceeds hT c δ ε (fun k => y (ω k))} ≤ ENNReal.ofReal η)
    (σ τ : (ℕ → S) → ℕ)
    (hσ : ∀ ω, (σ ω : ℝ) / c ≤ T) (hτ : ∀ ω, (τ ω : ℝ) / c ≤ T)
    (hgap : ∀ ω, |(σ ω : ℝ) / c - (τ ω : ℝ) / c| ≤ δ) :
    μ {ω | ε ≤ |y (ω (σ ω)) - y (ω (τ ω))|} ≤ ENNReal.ofReal η := by
  refine (measure_mono ?_).trans h
  intro ω hω
  let s : Set.Icc (0 : ℝ) T := ⟨(σ ω : ℝ)/c, by positivity, hσ ω⟩
  let t : Set.Icc (0 : ℝ) T := ⟨(τ ω : ℝ)/c, by positivity, hτ ω⟩
  refine ⟨s,t,?_,?_⟩
  · simpa only [Real.dist_eq] using hgap ω
  · have hs : integerGridPath (1/c) hT (fun k => y (ω k)) s = y (ω (σ ω)) :=
      integerGridPath_at_updateIndex hT hc _ (σ ω) (hσ ω)
    have ht : integerGridPath (1/c) hT (fun k => y (ω k)) t = y (ω (τ ω)) :=
      integerGridPath_at_updateIndex hT hc _ (τ ω) (hτ ω)
    rw [hs, ht, Real.dist_eq]
    exact hω

set_option maxHeartbeats 800000 in
theorem wfChain_grid_aldous (i : ∀ N : ℕ, Fin (N + 1)) {T ε η : ℝ}
    (hT : 0 < T) (hε : 0 < ε) (hη : 0 < η) :
    ∃ δ > 0, ∀ᶠ N : ℕ in atTop, (wfChain N).pathLaw (i N)
      {ω | GridOscillationExceeds hT (N : ℝ) δ ε (fun k => ((ω k : ℕ) : ℝ) / N)}
      ≤ ENNReal.ofReal η := by
  refine grid_aldous_of_interpolationModulus (fun N => (wfChain N).pathLaw (i N))
    (fun N (j : Fin (N+1)) => ((j : ℕ) : ℝ) / N) (fun N => (N : ℝ))
    tendsto_natCast_atTop_atTop ?_ hT hε hη
  intro j η' hη'
  exact exists_modulusAt_of_moments wfChain _ _ i wfChain_isHarmonic_freq freq_mem_Icc'
    tendsto_natCast_atTop_atTop (1/4) _ wf_secondMoment_eventually wf_fourthMoment_eventually
    wf_fourthError_tendsto j hη'

set_option maxHeartbeats 800000 in
theorem moranChain_grid_aldous (i : ∀ N : ℕ, Fin (N + 1)) {T ε η : ℝ}
    (hT : 0 < T) (hε : 0 < ε) (hη : 0 < η) :
    ∃ δ > 0, ∀ᶠ N : ℕ in atTop, (moranChain N 1 one_pos).pathLaw (i N)
      {ω | GridOscillationExceeds hT ((N : ℝ)^2/2) δ ε (fun k => ((ω k : ℕ) : ℝ) / N)}
      ≤ ENNReal.ofReal η := by
  refine grid_aldous_of_interpolationModulus (fun N => (moranChain N 1 one_pos).pathLaw (i N))
    (fun N (j : Fin (N+1)) => ((j : ℕ) : ℝ) / N) (fun N => (N : ℝ)^2 / 2)
    moranClock_tendsto ?_ hT hε hη
  intro j η' hη'
  exact exists_modulusAt_of_moments (fun N => moranChain N 1 one_pos) _ _ i
    moranChain_neutral_isHarmonic_freq freq_mem_Icc' moranClock_tendsto (1/2) _
    moran_secondMoment_eventually moran_fourthMoment_eventually moran_fourthError_tendsto j hη'

set_option maxHeartbeats 800000 in
theorem wfChain_eventually_small_maxJump (i : ∀ N : ℕ, Fin (N + 1)) {T ε η : ℝ}
    (hT : 0 ≤ T) (hε : 0 < ε) (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop, (wfChain N).pathLaw (i N)
      {ω | ∃ k ≤ ⌊(N : ℝ) * T⌋₊,
        ε ≤ |((ω (k+1) : ℕ) : ℝ) / N - ((ω k : ℕ) : ℝ) / N|} ≤ ENNReal.ofReal η := by
  have hH : 0 < T+1 := by positivity
  obtain ⟨δ,hδ,hcontrol⟩ := wfChain_grid_aldous i hH hε hη
  have hmesh := (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).eventually_le_const hδ
  filter_upwards [eventually_ge_atTop 1, hmesh, hcontrol] with N hN hδN hprob
  refine (measure_mono ?_).trans hprob
  rintro ω ⟨k,hk,hjump⟩
  have hNr : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hN₁ : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hkT : (k : ℝ) ≤ (N : ℝ)*T :=
    (Nat.cast_le.mpr hk).trans (Nat.floor_le (mul_nonneg hNr.le hT))
  have hs : (k : ℝ) / N ≤ T+1 := by
    apply (div_le_iff₀ hNr).2
    nlinarith
  have ht : ((k+1 : ℕ) : ℝ) / N ≤ T+1 := by
    apply (div_le_iff₀ hNr).2
    push_cast
    nlinarith
  let s : Set.Icc (0 : ℝ) (T+1) := ⟨(k : ℝ)/N, by positivity, hs⟩
  let t : Set.Icc (0 : ℝ) (T+1) := ⟨((k+1 : ℕ) : ℝ)/N, by positivity, ht⟩
  let a (j : ℕ) : ℝ := ((ω j : ℕ) : ℝ) / N
  refine ⟨t,s,?_,?_⟩
  · rw [Real.dist_eq]
    change |((k+1 : ℕ) : ℝ)/N - (k : ℝ)/N| ≤ δ
    rw [show ((k+1 : ℕ) : ℝ)/N - (k : ℝ)/N = 1/(N : ℝ) by push_cast; ring,
      abs_of_nonneg (by positivity)]
    exact hδN
  · change ε ≤ dist (integerGridPath (1/(N : ℝ)) hH a t)
        (integerGridPath (1/(N : ℝ)) hH a s)
    have hts : integerGridPath (1/(N : ℝ)) hH a t = a (k+1) :=
      integerGridPath_at_updateIndex hH hNr a _ ht
    have hss : integerGridPath (1/(N : ℝ)) hH a s = a k :=
      integerGridPath_at_updateIndex hH hNr a _ hs
    rw [hts, hss, Real.dist_eq]
    exact hjump

end Rhone.Diffusion
