/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.MarkovChain.HouseOfCards.EffectiveSpectrum
public import Rhone.Statistics.Structured.IslandSourceNormalizedEffectiveSize

/-! # Spectral gap and Perron-root limits for lumped two-class island pair chains

For any finite killed pair matrix that lumps onto the two deme-relation classes
(same deme vs. different demes), a positive right eigenvector of the `2 × 2`
lumped kernel lifts to a positive right eigenvector of the full killed matrix,
identifying its Perron root. Scaling the shifted `2 × 2` kernel by the isolated
local-deme pair coalescence probability yields convergence of the spectral gap
and effective-size ratio to `slowDecay` and `(slowDecay)⁻¹`.
-/

@[expose] public section

namespace Rhone.Statistics.FiniteIslandPairSpectrum

open Filter Finset Matrix Rhone.MarkovChain.EffectiveSpectrum
open Rhone.Statistics.IslandEffectiveSize
open Rhone.Statistics.IslandSourceNormalizedEffectiveSize
open scoped Topology

/-- The larger real eigenvalue of a `2 × 2` real matrix with nonnegative discriminant. -/
noncomputable def perronRoot2 (K : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  (K 0 0 + K 1 1 + Real.sqrt ((K 0 0 - K 1 1) ^ 2 + 4 * K 0 1 * K 1 0)) / 2

/-- Positive right eigenvector candidate associated with `perronRoot2`. -/
noncomputable def perronVec2 (K : Matrix (Fin 2) (Fin 2) ℝ) : Fin 2 → ℝ :=
  ![K 0 1, perronRoot2 K - K 0 0]

/-- The source-normalized symmetric-island two-lineage killed generator. -/
noncomputable def sourceQ (k : ℕ) (M : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let g := rejoiningRate k M
  ![![-(1 + M), M], ![g, -g]]

theorem perronRoot2_disc_pos {K : Matrix (Fin 2) (Fin 2) ℝ}
    (h01 : 0 < K 0 1) (h10 : 0 < K 1 0) :
    0 < (K 0 0 - K 1 1) ^ 2 + 4 * K 0 1 * K 1 0 := by
  have hsq : 0 ≤ (K 0 0 - K 1 1) ^ 2 := sq_nonneg _
  have hprod : 0 < 4 * K 0 1 * K 1 0 := by positivity
  linarith

theorem perronRoot2_char_eq {K : Matrix (Fin 2) (Fin 2) ℝ}
    (h01 : 0 < K 0 1) (h10 : 0 < K 1 0) :
    perronRoot2 K ^ 2 - (K 0 0 + K 1 1) * perronRoot2 K +
      (K 0 0 * K 1 1 - K 0 1 * K 1 0) = 0 := by
  have hD : 0 ≤ (K 0 0 - K 1 1) ^ 2 + 4 * K 0 1 * K 1 0 :=
    (perronRoot2_disc_pos h01 h10).le
  have hsq := Real.sq_sqrt hD
  unfold perronRoot2
  nlinarith

theorem perronRoot2_gt_diag {K : Matrix (Fin 2) (Fin 2) ℝ}
    (h01 : 0 < K 0 1) (h10 : 0 < K 1 0) :
    K 0 0 < perronRoot2 K ∧ K 1 1 < perronRoot2 K := by
  have hD : 0 < (K 0 0 - K 1 1) ^ 2 + 4 * K 0 1 * K 1 0 :=
    perronRoot2_disc_pos h01 h10
  have hsq := Real.sq_sqrt hD.le
  have h1 : K 0 0 - K 1 1 < Real.sqrt ((K 0 0 - K 1 1) ^ 2 + 4 * K 0 1 * K 1 0) := by
    by_contra! hge
    have hpow := pow_le_pow_left₀ (Real.sqrt_nonneg _) hge 2
    nlinarith
  have h2 : K 1 1 - K 0 0 < Real.sqrt ((K 0 0 - K 1 1) ^ 2 + 4 * K 0 1 * K 1 0) := by
    by_contra! hge
    have hpow := pow_le_pow_left₀ (Real.sqrt_nonneg _) hge 2
    nlinarith
  unfold perronRoot2
  constructor <;> linarith

theorem perronVec2_pos {K : Matrix (Fin 2) (Fin 2) ℝ}
    (h01 : 0 < K 0 1) (h10 : 0 < K 1 0) (i : Fin 2) :
    0 < perronVec2 K i := by
  have hgt := (perronRoot2_gt_diag h01 h10).1
  fin_cases i
  · simpa [perronVec2] using h01
  · simpa [perronVec2] using sub_pos.mpr hgt

theorem perronVec2_eigen {K : Matrix (Fin 2) (Fin 2) ℝ}
    (h01 : 0 < K 0 1) (h10 : 0 < K 1 0) :
    K *ᵥ perronVec2 K = perronRoot2 K • perronVec2 K := by
  have hchar := perronRoot2_char_eq h01 h10
  ext i
  fin_cases i
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, perronVec2]
    ring
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, perronVec2]
    linear_combination -hchar

theorem perronRoot2_isPerronRoot {K : Matrix (Fin 2) (Fin 2) ℝ}
    (h00 : 0 ≤ K 0 0) (h11 : 0 ≤ K 1 1) (h01 : 0 < K 0 1) (h10 : 0 < K 1 0) :
    IsPerronRoot K (perronRoot2 K) := by
  refine isPerronRoot_of_pos_eigenvector K ?_ (perronVec2 K)
    (perronVec2_pos h01 h10) (perronRoot2 K) (perronVec2_eigen h01 h10)
  intro i j
  fin_cases i <;> fin_cases j <;> first | exact h00 | exact h11 | exact h01.le | exact h10.le

/-- Any nonnegative finite matrix that lumps onto a `2 × 2` matrix with strictly
positive off-diagonal entries shares its `perronRoot2` Perron root. -/
theorem isPerronRoot_of_lumping {α : Type*} [Fintype α] [DecidableEq α]
    (M : Matrix α α ℝ) (hM : ∀ x y, 0 ≤ M x y) (cls : α → Fin 2)
    (K : Matrix (Fin 2) (Fin 2) ℝ)
    (hlump : ∀ x j, (∑ y, if cls y = j then M x y else 0) = K (cls x) j)
    (h01 : 0 < K 0 1) (h10 : 0 < K 1 0) :
    IsPerronRoot M (perronRoot2 K) := by
  let v := perronVec2 K
  refine isPerronRoot_of_pos_eigenvector M hM (fun x => v (cls x))
    (fun x => perronVec2_pos h01 h10 (cls x)) (perronRoot2 K) ?_
  ext x
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
  have hsplit (y : α) :
      M x y * v (cls y) = ∑ j : Fin 2, (if cls y = j then M x y else 0) * v j := by
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp_rw [hsplit]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, hlump]
  have heig := congrFun (perronVec2_eigen h01 h10) (cls x)
  simpa only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, v] using heig

/-- Shifted-and-scaled identity relating `perronRoot2 K` to the generator coordinates. -/
theorem scaled_gap_eq_neg_perronRoot2 {K : Matrix (Fin 2) (Fin 2) ℝ} {c : ℝ} (hc : 0 < c) :
    (1 - perronRoot2 K) / c =
      -perronRoot2 (fun i j => (K i j - (if i = j then 1 else 0)) / c) := by
  have hc0 : c ≠ 0 := hc.ne'
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hdisc :
      ((K 0 0 - 1) / c - (K 1 1 - 1) / c) ^ 2 + 4 * (K 0 1 / c) * (K 1 0 / c) =
        (c⁻¹) ^ 2 * ((K 0 0 - K 1 1) ^ 2 + 4 * K 0 1 * K 1 0) := by
    field_simp [hc0]
    ring
  have hsqrt :
      Real.sqrt (((K 0 0 - 1) / c - (K 1 1 - 1) / c) ^ 2 +
          4 * (K 0 1 / c) * (K 1 0 / c)) =
        Real.sqrt ((K 0 0 - K 1 1) ^ 2 + 4 * K 0 1 * K 1 0) / c := by
    rw [hdisc, Real.sqrt_mul (sq_nonneg c⁻¹), Real.sqrt_sq (inv_nonneg.mpr hc.le),
      div_eq_mul_inv, mul_comm]
  unfold perronRoot2
  simp only [↓reduceIte, h01, h10, sub_zero]
  rw [hsqrt]
  field_simp [hc0]
  ring

/-- Affine mixtures `(1 - p) I + p K` scale the spectral gap linearly by `p`. -/
theorem perronRoot2_affine_mix {p : ℝ} (hp : 0 < p) (K : Matrix (Fin 2) (Fin 2) ℝ) :
    perronRoot2 ((1 - p) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + p • K) =
      1 - p + p * perronRoot2 K := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := (1 - p) • 1 + p • K
  have h00 : A 0 0 = 1 - p + p * K 0 0 := by
    simp [A, Matrix.add_apply, Matrix.smul_apply]
  have h11 : A 1 1 = 1 - p + p * K 1 1 := by
    simp [A, Matrix.add_apply, Matrix.smul_apply]
  have h01 : A 0 1 = p * K 0 1 := by
    simp [A, Matrix.add_apply, Matrix.smul_apply]
  have h10 : A 1 0 = p * K 1 0 := by
    simp [A, Matrix.add_apply, Matrix.smul_apply]
  have hdisc :
      (A 0 0 - A 1 1) ^ 2 + 4 * A 0 1 * A 1 0 =
        p ^ 2 * ((K 0 0 - K 1 1) ^ 2 + 4 * K 0 1 * K 1 0) := by
    rw [h00, h11, h01, h10]
    ring
  change (A 0 0 + A 1 1 + Real.sqrt ((A 0 0 - A 1 1) ^ 2 + 4 * A 0 1 * A 1 0)) / 2 = _
  rw [hdisc, Real.sqrt_mul (sq_nonneg p), Real.sqrt_sq hp.le, h00, h11]
  unfold perronRoot2
  ring

theorem one_sub_perronRoot2_affine_mix {p : ℝ} (hp : 0 < p) (K : Matrix (Fin 2) (Fin 2) ℝ) :
    1 - perronRoot2 ((1 - p) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + p • K) =
      p * (1 - perronRoot2 K) := by
  rw [perronRoot2_affine_mix hp K]
  ring

theorem neg_perronRoot2_sourceQ (k : ℕ) (M : ℝ) :
    -perronRoot2 (sourceQ k M) = slowDecay k M := by
  unfold perronRoot2 sourceQ slowDecay
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have hdisc :
      (-(1 + M) - -rejoiningRate k M) ^ 2 + 4 * M * rejoiningRate k M =
        (1 + M + rejoiningRate k M) ^ 2 - 4 * rejoiningRate k M := by
    ring
  rw [hdisc]
  ring

theorem slowDecay_eq_slowRate (k : ℕ) (M : ℝ) :
    slowDecay k M = slowRate k (rejoiningRate k M) := by
  unfold slowDecay slowRate discriminant sumRates
  have hk : (k : ℝ) + 1 ≠ 0 := by positivity
  have hsep : ((k : ℝ) + 1) * rejoiningRate k M = M := by
    unfold rejoiningRate
    field_simp [hk]
  have hsum : 1 + ((k : ℝ) + 2) * rejoiningRate k M = 1 + M + rejoiningRate k M := by
    linarith
  rw [hsum]

theorem slowDecay_pos (k : ℕ) {M : ℝ} (hM : 0 < M) : 0 < slowDecay k M :=
  (source_island_spectral_effective_size k hM 0).1

/-- The limiting slow decay rate `slowDecay k M` is strictly increasing in `M > 0`. -/
theorem slowDecay_strictMono (k : ℕ) {M₁ M₂ : ℝ} (hM₁ : 0 < M₁) (hlt : M₁ < M₂) :
    slowDecay k M₁ < slowDecay k M₂ := by
  rw [slowDecay_eq_slowRate, slowDecay_eq_slowRate]
  let g₁ := rejoiningRate k M₁
  let g₂ := rejoiningRate k M₂
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hg₁ : 0 < g₁ := div_pos hM₁ hk
  have hg₂ : 0 < g₂ := div_pos (hM₁.trans hlt) hk
  have hglt : g₁ < g₂ := div_lt_div_of_pos_right hlt hk
  let d : ℝ := (k : ℝ) + 2
  have hd2 : (2 : ℝ) ≤ d := by
    dsimp [d]
    have : (0 : ℝ) ≤ k := by positivity
    linarith
  have hdpos : 0 < d := by linarith
  let r₁ := slowRate k g₁
  let r₂ := slowRate k g₂
  have hr₁d : r₁ < 1 / d := slowRate_lt_uniform_hazard k hg₁
  have hr₂d : r₂ < 1 / d := slowRate_lt_uniform_hazard k hg₂
  have hmul₁ : d * r₁ < 1 := by
    have h := (lt_div_iff₀ hdpos).1 hr₁d
    linarith
  have hp₁ : g₁ * (1 - d * r₁) = r₁ * (1 - r₁) := by
    have h := slowRate_polynomial k hg₁
    unfold sumRates at h
    dsimp [r₁, d] at *
    linarith
  have hp₂ : g₂ * (1 - d * r₂) = r₂ * (1 - r₂) := by
    have h := slowRate_polynomial k hg₂
    unfold sumRates at h
    dsimp [r₂, d] at *
    linarith
  by_contra! hge
  have hsum_lt : r₁ + r₂ < 1 := by
    have hinv : 1 / d ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hd2
    linarith
  have hquad : r₂ * (1 - r₂) ≤ r₁ * (1 - r₁) := by
    have hdiff : r₁ * (1 - r₁) - r₂ * (1 - r₂) = (r₁ - r₂) * (1 - (r₁ + r₂)) := by ring
    have hnn : 0 ≤ (r₁ - r₂) * (1 - (r₁ + r₂)) :=
      mul_nonneg (sub_nonneg.mpr hge) (sub_nonneg.mpr hsum_lt.le)
    linarith
  have hfac : 1 - d * r₁ ≤ 1 - d * r₂ := by nlinarith
  have hstrict : g₁ * (1 - d * r₁) < g₂ * (1 - d * r₂) := by
    have h1 : g₁ * (1 - d * r₁) < g₂ * (1 - d * r₁) :=
      mul_lt_mul_of_pos_right hglt (sub_pos.mpr hmul₁)
    have h2 : g₂ * (1 - d * r₁) ≤ g₂ * (1 - d * r₂) :=
      mul_le_mul_of_nonneg_left hfac hg₂.le
    exact h1.trans_le h2
  linarith

/-- Master convergence theorem: entrywise convergence of `(K N - I) / c N` to
`sourceQ k M` implies convergence of the scaled spectral gap to `slowDecay k M`
and of the local-deme-normalized inverse gap to `(slowDecay k M)⁻¹`. -/
theorem tendsto_scaled_gap_and_ratio (k : ℕ) {M : ℝ} (hM : 0 < M)
    (K : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (c : ℕ → ℝ)
    (hc : ∀ᶠ N in atTop, 0 < c N)
    (h00 : Tendsto (fun N => (K N 0 0 - 1) / c N) atTop (𝓝 (-(1 + M))))
    (h01 : Tendsto (fun N => K N 0 1 / c N) atTop (𝓝 M))
    (h10 : Tendsto (fun N => K N 1 0 / c N) atTop (𝓝 (rejoiningRate k M)))
    (h11 : Tendsto (fun N => (K N 1 1 - 1) / c N) atTop (𝓝 (-rejoiningRate k M))) :
    Tendsto (fun N => (1 - perronRoot2 (K N)) / c N) atTop (𝓝 (slowDecay k M)) ∧
    Tendsto (fun N => c N / (1 - perronRoot2 (K N))) atTop (𝓝 (slowDecay k M)⁻¹) := by
  let a (N : ℕ) := (K N 0 0 - 1) / c N
  let b (N : ℕ) := K N 0 1 / c N
  let e (N : ℕ) := K N 1 0 / c N
  let d (N : ℕ) := (K N 1 1 - 1) / c N
  let g := rejoiningRate k M
  have htr : Tendsto (fun N => a N + d N) atTop (𝓝 (-(1 + M) + -g)) := h00.add h11
  have hdiff : Tendsto (fun N => (a N - d N) ^ 2) atTop (𝓝 ((-(1 + M) - -g) ^ 2)) :=
    (h00.sub h11).pow 2
  have hprod : Tendsto (fun N => 4 * b N * e N) atTop (𝓝 (4 * M * g)) :=
    (h01.const_mul 4).mul h10
  have hdisc :
      Tendsto (fun N => (a N - d N) ^ 2 + 4 * b N * e N) atTop
        (𝓝 ((-(1 + M) - -g) ^ 2 + 4 * M * g)) :=
    hdiff.add hprod
  have hsqrt :
      Tendsto (fun N => Real.sqrt ((a N - d N) ^ 2 + 4 * b N * e N)) atTop
        (𝓝 (Real.sqrt ((-(1 + M) - -g) ^ 2 + 4 * M * g))) :=
    (Real.continuous_sqrt.tendsto _).comp hdisc
  have hlim :
      -((-(1 + M) + -g + Real.sqrt ((-(1 + M) - -g) ^ 2 + 4 * M * g)) / 2) =
        slowDecay k M := by
    rw [← neg_perronRoot2_sourceQ k M]
    unfold perronRoot2 sourceQ
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, g]
  have hroot :
      Tendsto (fun N => -((a N + d N + Real.sqrt ((a N - d N) ^ 2 + 4 * b N * e N)) / 2))
        atTop (𝓝 (slowDecay k M)) := by
    rw [← hlim]
    exact ((htr.add hsqrt).div_const 2).neg
  have h01ne : (0 : Fin 2) ≠ 1 := by decide
  have h10ne : (1 : Fin 2) ≠ 0 := by decide
  have hgap :
      Tendsto (fun N => (1 - perronRoot2 (K N)) / c N) atTop (𝓝 (slowDecay k M)) := by
    apply hroot.congr'
    filter_upwards [hc] with N hN
    rw [scaled_gap_eq_neg_perronRoot2 (K := K N) hN]
    unfold perronRoot2
    simp only [a, b, e, d, ↓reduceIte, h01ne, h10ne, sub_zero]
  refine ⟨hgap, ?_⟩
  have hinv := hgap.inv₀ (slowDecay_pos k hM).ne'
  exact hinv.congr (fun N => inv_div (1 - perronRoot2 (K N)) (c N))

end Rhone.Statistics.FiniteIslandPairSpectrum
