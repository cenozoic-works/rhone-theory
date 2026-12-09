/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Rhone.Statistics.ARG.SequentiallyMarkovApproximationBounds

/-!
# Spatial Lambda-Fleming-Viot process, Felsenstein's pain in the torus, and 2D IBD decay

Source: barton_etheridge_veber2010_slfv. -/

@[expose] public section

open scoped BigOperators

namespace Rhone.Statistics.SpatialLambdaFlemingViot

section FelsensteinPainInTheTorus

def branchingMean (N₀ : ℝ) : ℕ → ℝ
  | 0 => N₀
  | t + 1 => branchingMean N₀ t

theorem branchingMean_eq (N₀ : ℝ) (t : ℕ) : branchingMean N₀ t = N₀ := by
  induction t with
  | zero => rfl
  | succ t ih => exact ih

def branchingVarStep (mean var σsq : ℝ) : ℝ :=
  var + mean * σsq

theorem law_of_total_variance_critical_step {n : ℕ} (p N : Fin n → ℝ) (σsq : ℝ)
    (hp : ∑ i, p i = 1) :
    let μ := ∑ i, p i * N i
    (∑ i, p i * (N i * σsq + (N i) ^ 2)) - μ ^ 2 =
      (∑ i, p i * (N i - μ) ^ 2) + μ * σsq := by
  dsimp only
  set μ := ∑ i, p i * N i
  have hlhs :
      ∑ i, p i * (N i * σsq + (N i) ^ 2) =
        μ * σsq + ∑ i, p i * (N i) ^ 2 := by
    calc
      ∑ i, p i * (N i * σsq + (N i) ^ 2)
          = ∑ i, (p i * N i * σsq + p i * (N i) ^ 2) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              ring
      _ = (∑ i, p i * N i * σsq) + ∑ i, p i * (N i) ^ 2 := Finset.sum_add_distrib
      _ = μ * σsq + ∑ i, p i * (N i) ^ 2 := by
            rw [← Finset.sum_mul]
  have hrhs :
      ∑ i, p i * (N i - μ) ^ 2 = (∑ i, p i * (N i) ^ 2) - μ ^ 2 := by
    calc
      ∑ i, p i * (N i - μ) ^ 2
          = ∑ i, (p i * (N i) ^ 2 + (-2 * μ) * (p i * N i) + μ ^ 2 * p i) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              ring
      _ = (∑ i, p i * (N i) ^ 2) + (∑ i, (-2 * μ) * (p i * N i)) + ∑ i, μ ^ 2 * p i := by
            simp only [Finset.sum_add_distrib]
      _ = (∑ i, p i * (N i) ^ 2) + (-2 * μ) * μ + μ ^ 2 * (∑ i, p i) := by
            rw [← Finset.mul_sum, ← Finset.mul_sum]
      _ = (∑ i, p i * (N i) ^ 2) - μ ^ 2 := by
            rw [hp]
            ring
  rw [hlhs, hrhs]
  ring

def branchingVar (N₀ σsq : ℝ) : ℕ → ℝ
  | 0 => 0
  | t + 1 => branchingVarStep (branchingMean N₀ t) (branchingVar N₀ σsq t) σsq

theorem branchingVar_eq (N₀ σsq : ℝ) (t : ℕ) : branchingVar N₀ σsq t = (t : ℝ) * N₀ * σsq := by
  induction t with
  | zero => simp [branchingVar]
  | succ t ih =>
      simp only [branchingVar, branchingVarStep, branchingMean_eq, ih, Nat.cast_succ]
      ring

noncomputable def fanoFactor (N₀ σsq : ℝ) (t : ℕ) : ℝ :=
  branchingVar N₀ σsq t / N₀

theorem fanoFactor_eq {N₀ : ℝ} (hN : N₀ ≠ 0) (σsq : ℝ) (t : ℕ) :
    fanoFactor N₀ σsq t = (t : ℝ) * σsq := by
  rw [fanoFactor, branchingVar_eq]
  field_simp

theorem felsenstein_var_unbounded {N₀ σsq : ℝ} (hN : 0 < N₀) (hσ : 0 < σsq) (M : ℝ) :
    ∃ T : ℕ, ∀ t, T ≤ t → M < branchingVar N₀ σsq t := by
  obtain ⟨T, hT⟩ := exists_nat_gt (M / (N₀ * σsq))
  refine ⟨T, fun t ht => ?_⟩
  rw [branchingVar_eq]
  have hprod : 0 < N₀ * σsq := mul_pos hN hσ
  have hle : (T : ℝ) ≤ (t : ℝ) := Nat.cast_le.mpr ht
  have hM : M < (T : ℝ) * (N₀ * σsq) := (div_lt_iff₀ hprod).mp hT
  nlinarith

theorem felsenstein_fano_unbounded {N₀ σsq : ℝ} (hN : 0 < N₀) (hσ : 0 < σsq) (M : ℝ) :
    ∃ T : ℕ, ∀ t, T ≤ t → M < fanoFactor N₀ σsq t := by
  obtain ⟨T, hT⟩ := exists_nat_gt (M / σsq)
  refine ⟨T, fun t ht => ?_⟩
  rw [fanoFactor_eq hN.ne']
  have hle : (T : ℝ) ≤ (t : ℝ) := Nat.cast_le.mpr ht
  have hM : M < (T : ℝ) * σsq := (div_lt_iff₀ hσ).mp hT
  nlinarith

theorem felsenstein_no_stationary_finite_var {N₀ σsq : ℝ} (hN : 0 < N₀) (hσ : 0 < σsq) :
    ¬ ∃ V : ℝ, ∀ t : ℕ, branchingVar N₀ σsq t ≤ V := by
  rintro ⟨V, hV⟩
  obtain ⟨T, hT⟩ := felsenstein_var_unbounded hN hσ V
  linarith [hT T le_rfl, hV T]

noncomputable def torusMeanDensityVar (ρ σsq : ℝ) (K t : ℕ) : ℝ :=
  branchingVar ((K : ℝ) * ρ) σsq t / ((K : ℝ) ^ 2)

theorem torusMeanDensityVar_eq {K : ℕ} (hK : 0 < K) (ρ σsq : ℝ) (t : ℕ) :
    torusMeanDensityVar ρ σsq K t = (t : ℝ) * ρ * σsq / (K : ℝ) := by
  have hK' : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  rw [torusMeanDensityVar, branchingVar_eq]
  field_simp

theorem felsenstein_pain_in_the_torus {K : ℕ} (hK : 0 < K) {ρ σsq : ℝ} (hρ : 0 < ρ)
    (hσ : 0 < σsq) :
    ¬ ∃ V : ℝ, ∀ t : ℕ, torusMeanDensityVar ρ σsq K t ≤ V := by
  rintro ⟨V, hV⟩
  have hK' : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hprod : 0 < ρ * σsq := mul_pos hρ hσ
  obtain ⟨T, hT⟩ := exists_nat_gt (V * (K : ℝ) / (ρ * σsq))
  have hM : V * (K : ℝ) < (T : ℝ) * (ρ * σsq) := (div_lt_iff₀ hprod).mp hT
  have hle := hV T
  rw [torusMeanDensityVar_eq hK, div_le_iff₀ hK'] at hle
  linarith

theorem local_site_sq_dev_ge_mean_sq_dev {K : ℕ} (hK : 0 < K) (n : Fin K → ℝ) (ρ : ℝ) :
    ((∑ i, n i) / (K : ℝ) - ρ) ^ 2 ≤ (∑ i, (n i - ρ) ^ 2) / (K : ℝ) := by
  have hK' : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hKne : (K : ℝ) ≠ 0 := hK'.ne'
  set m := (∑ i, n i) / (K : ℝ)
  have hcenter : ∑ i, (n i - m) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    dsimp only [m]
    field_simp
    ring
  have hdecomp :
      ∑ i, (n i - ρ) ^ 2 = (∑ i, (n i - m) ^ 2) + (K : ℝ) * (m - ρ) ^ 2 := by
    calc
      ∑ i, (n i - ρ) ^ 2
          = ∑ i, ((n i - m) ^ 2 + 2 * (m - ρ) * (n i - m) + (m - ρ) ^ 2) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              ring
      _ = (∑ i, (n i - m) ^ 2) + (∑ i, 2 * (m - ρ) * (n i - m)) + ∑ _i : Fin K, (m - ρ) ^ 2 := by
            simp only [Finset.sum_add_distrib]
      _ = (∑ i, (n i - m) ^ 2) + 2 * (m - ρ) * (∑ i, (n i - m)) + (K : ℝ) * (m - ρ) ^ 2 := by
            rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul]
      _ = (∑ i, (n i - m) ^ 2) + (K : ℝ) * (m - ρ) ^ 2 := by
            rw [hcenter]
            ring
  have hnonneg : 0 ≤ ∑ i, (n i - m) ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg (n i - m)
  rw [le_div_iff₀ hK']
  nlinarith

noncomputable def bbm2DClumpingIntegral (ρ σbSq σdSq t₀ t : ℝ) : ℝ :=
  ρ * σbSq / (4 * Real.pi * σdSq) * Real.log (t / t₀)

theorem bbm2DClumpingIntegral_strictMono {ρ σbSq σdSq t₀ t₁ t₂ : ℝ} (hρ : 0 < ρ)
    (hσb : 0 < σbSq) (hσd : 0 < σdSq) (ht₀ : 0 < t₀) (ht₁ : t₀ ≤ t₁) (hlt : t₁ < t₂) :
    bbm2DClumpingIntegral ρ σbSq σdSq t₀ t₁ < bbm2DClumpingIntegral ρ σbSq σdSq t₀ t₂ := by
  unfold bbm2DClumpingIntegral
  have hc : 0 < ρ * σbSq / (4 * Real.pi * σdSq) := by
    have hpi : 0 < Real.pi := Real.pi_pos
    positivity
  have ht1pos : 0 < t₁ / t₀ := div_pos (lt_of_lt_of_le ht₀ ht₁) ht₀
  have hdiv : t₁ / t₀ < t₂ / t₀ := div_lt_div_of_pos_right hlt ht₀
  exact mul_lt_mul_of_pos_left (Real.log_lt_log ht1pos hdiv) hc

theorem bbm2DClumpingIntegral_unbounded {ρ σbSq σdSq t₀ : ℝ} (hρ : 0 < ρ)
    (hσb : 0 < σbSq) (hσd : 0 < σdSq) (ht₀ : 0 < t₀) (M : ℝ) :
    ∃ T : ℝ, t₀ < T ∧ ∀ t, T ≤ t → M < bbm2DClumpingIntegral ρ σbSq σdSq t₀ t := by
  set c := ρ * σbSq / (4 * Real.pi * σdSq)
  have hc : 0 < c := by
    have hpi : 0 < Real.pi := Real.pi_pos
    dsimp only [c]
    positivity
  set a := max 1 (M / c + 1)
  refine ⟨t₀ * Real.exp a, ?_, ?_⟩
  · have ha : 0 < a := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
    have hexp : 1 < Real.exp a := Real.one_lt_exp_iff.mpr ha
    nlinarith
  · intro t ht
    unfold bbm2DClumpingIntegral
    have hdiv : Real.exp a ≤ t / t₀ := by
      rw [le_div_iff₀ ht₀]
      linarith
    have hlog : a ≤ Real.log (t / t₀) := by
      rw [← Real.log_exp a]
      exact Real.log_le_log (Real.exp_pos a) hdiv
    have hMc : M / c + 1 ≤ a := le_max_right 1 _
    have hmul : c * (M / c + 1) ≤ c * Real.log (t / t₀) :=
      mul_le_mul_of_nonneg_left (le_trans hMc hlog) hc.le
    have hsimp : c * (M / c + 1) = M + c := by
      field_simp [hc.ne']
    linarith

end FelsensteinPainInTheTorus

section SLFVForwardProcess

structure Point2D where
  x : ℝ
  y : ℝ

def distSq (p q : Point2D) : ℝ :=
  (p.x - q.x) ^ 2 + (p.y - q.y) ^ 2

def inBall (center : Point2D) (R : ℝ) (p : Point2D) : Prop :=
  distSq center p ≤ R ^ 2

theorem distSq_nonneg (p q : Point2D) : 0 ≤ distSq p q := by
  unfold distSq
  positivity

theorem distSq_symm (p q : Point2D) : distSq p q = distSq q p := by
  unfold distSq
  ring

theorem distSq_self (p : Point2D) : distSq p p = 0 := by
  unfold distSq
  ring

theorem distSq_le_four_mul_sq_of_inBall {c p q : Point2D} {R : ℝ}
    (hp : inBall c R p) (hq : inBall c R q) :
    distSq p q ≤ (2 * R) ^ 2 := by
  have hident :
      2 * (distSq c p + distSq c q) - distSq p q =
        ((c.x - p.x) + (c.x - q.x)) ^ 2 + ((c.y - p.y) + (c.y - q.y)) ^ 2 := by
    unfold distSq
    ring
  have hsq : 0 ≤ ((c.x - p.x) + (c.x - q.x)) ^ 2 + ((c.y - p.y) + (c.y - q.y)) ^ 2 := by
    positivity
  unfold inBall at hp hq
  linarith

noncomputable def impactBall {K : ℕ} (coords : Fin K → Point2D) (c : Point2D) (R : ℝ) :
    Finset (Fin K) := by
  classical
  exact Finset.univ.filter (fun i => inBall c R (coords i))

theorem mem_impactBall_iff {K : ℕ} (coords : Fin K → Point2D) (c : Point2D) (R : ℝ)
    (i : Fin K) :
    i ∈ impactBall coords c R ↔ inBall c R (coords i) := by
  classical
  simp [impactBall]

noncomputable def ballMean {K : ℕ} (B : Finset (Fin K)) (w : Fin K → ℝ) : ℝ :=
  (∑ i ∈ B, w i) / (B.card : ℝ)

noncomputable def slfvSiteUpdate {K : ℕ} (B : Finset (Fin K)) (u a : ℝ) (w : Fin K → ℝ)
    (i : Fin K) : ℝ :=
  if i ∈ B then (1 - u) * w i + u * a else w i

noncomputable def slfvDensityUpdate {K : ℕ} (B : Finset (Fin K)) (u ρ₀ : ℝ) (d : Fin K → ℝ)
    (i : Fin K) : ℝ :=
  if i ∈ B then (1 - u) * d i + u * ρ₀ else d i

noncomputable def spatialDensityVar {K : ℕ} (d : Fin K → ℝ) (ρ₀ : ℝ) : ℝ :=
  (∑ i : Fin K, (d i - ρ₀) ^ 2) / (K : ℝ)

theorem slfvDensityUpdate_preserves_uniform {K : ℕ} (B : Finset (Fin K)) (u ρ₀ : ℝ)
    (d : Fin K → ℝ) (hd : ∀ i, d i = ρ₀) (i : Fin K) :
    slfvDensityUpdate B u ρ₀ d i = ρ₀ := by
  unfold slfvDensityUpdate
  split_ifs
  · rw [hd i]
    ring
  · exact hd i

theorem slfvDensityUpdate_zero_clumping {K : ℕ} (events : List (Finset (Fin K) × ℝ)) (ρ₀ : ℝ) :
    spatialDensityVar
      (events.foldl (fun d ev => slfvDensityUpdate ev.1 ev.2 ρ₀ d) (fun _ => ρ₀)) ρ₀ = 0 := by
  have hfold :
      ∀ (evs : List (Finset (Fin K) × ℝ)) (d : Fin K → ℝ),
        (∀ i, d i = ρ₀) →
        ∀ i, evs.foldl (fun d ev => slfvDensityUpdate ev.1 ev.2 ρ₀ d) d i = ρ₀ := by
    intro evs
    induction evs with
    | nil =>
        intro d hd i
        exact hd i
    | cons ev rest ih =>
        intro d hd i
        exact ih _ (slfvDensityUpdate_preserves_uniform ev.1 ev.2 ρ₀ d hd) i
  unfold spatialDensityVar
  simp [hfold events (fun _ => ρ₀) (fun _ => rfl)]

theorem slfvDensityUpdate_contracts_deviation {K : ℕ} (B : Finset (Fin K)) {u : ℝ} (hu : u ≤ 1)
    (ρ₀ : ℝ) (d : Fin K → ℝ) {i : Fin K} (hi : i ∈ B) :
    |slfvDensityUpdate B u ρ₀ d i - ρ₀| = (1 - u) * |d i - ρ₀| := by
  simp only [slfvDensityUpdate, hi, ↓reduceIte]
  have heq : (1 - u) * d i + u * ρ₀ - ρ₀ = (1 - u) * (d i - ρ₀) := by ring
  rw [heq, abs_mul, abs_of_nonneg (by linarith)]

theorem slfvSiteUpdate_mem_Icc {K : ℕ} (B : Finset (Fin K)) {u a : ℝ} (hu0 : 0 ≤ u)
    (hu1 : u ≤ 1) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (w : Fin K → ℝ)
    (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1) (i : Fin K) :
    0 ≤ slfvSiteUpdate B u a w i ∧ slfvSiteUpdate B u a w i ≤ 1 := by
  unfold slfvSiteUpdate
  split_ifs
  · constructor <;> nlinarith [hw i]
  · exact hw i

noncomputable def slfvExpectedNext {K : ℕ} (B : Finset (Fin K)) (u : ℝ) (w : Fin K → ℝ)
    (i : Fin K) : ℝ :=
  ballMean B w * slfvSiteUpdate B u 1 w i + (1 - ballMean B w) * slfvSiteUpdate B u 0 w i

theorem slfvExpectedNext_eq {K : ℕ} (B : Finset (Fin K)) (u : ℝ) (w : Fin K → ℝ) (i : Fin K) :
    slfvExpectedNext B u w i = if i ∈ B then (1 - u) * w i + u * ballMean B w else w i := by
  unfold slfvExpectedNext slfvSiteUpdate
  split_ifs <;> ring

theorem slfv_ball_mean_martingale {K : ℕ} {B : Finset (Fin K)} (hB : B.Nonempty) (u : ℝ)
    (w : Fin K → ℝ) :
    ballMean B (slfvExpectedNext B u w) = ballMean B w := by
  have hcard : (B.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hB.card_pos.ne'
  have hsum :
      ∑ i ∈ B, slfvExpectedNext B u w i = ∑ i ∈ B, w i := by
    calc
      ∑ i ∈ B, slfvExpectedNext B u w i
          = ∑ i ∈ B, ((1 - u) * w i + u * ballMean B w) := by
              refine Finset.sum_congr rfl fun i hi => ?_
              simp only [slfvExpectedNext_eq, hi, ↓reduceIte]
      _ = (∑ i ∈ B, (1 - u) * w i) + ∑ _i ∈ B, u * ballMean B w := Finset.sum_add_distrib
      _ = (1 - u) * (∑ i ∈ B, w i) + (B.card : ℝ) * (u * ballMean B w) := by
            rw [← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      _ = ∑ i ∈ B, w i := by
            unfold ballMean
            field_simp [hcard]
            ring
  unfold ballMean
  rw [hsum]

theorem slfv_global_mean_martingale {K : ℕ} {B : Finset (Fin K)} (hB : B.Nonempty) (u : ℝ)
    (w : Fin K → ℝ) :
    ∑ i : Fin K, slfvExpectedNext B u w i = ∑ i : Fin K, w i := by
  have hcard : (B.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hB.card_pos.ne'
  have hBsum : ∑ i ∈ B, slfvExpectedNext B u w i = ∑ i ∈ B, w i := by
    have hm := slfv_ball_mean_martingale hB u w
    unfold ballMean at hm
    exact (div_left_inj' hcard).mp hm
  have hCsum : ∑ i ∈ Bᶜ, slfvExpectedNext B u w i = ∑ i ∈ Bᶜ, w i := by
    refine Finset.sum_congr rfl fun i hi => ?_
    simp only [slfvExpectedNext_eq, Finset.mem_compl.mp hi, ↓reduceIte]
  calc
    ∑ i : Fin K, slfvExpectedNext B u w i
        = (∑ i ∈ B, slfvExpectedNext B u w i) + ∑ i ∈ Bᶜ, slfvExpectedNext B u w i :=
          (Finset.sum_add_sum_compl B (slfvExpectedNext B u w)).symm
    _ = (∑ i ∈ B, w i) + ∑ i ∈ Bᶜ, w i := by rw [hBsum, hCsum]
    _ = ∑ i : Fin K, w i := Finset.sum_add_sum_compl B w

theorem slfv_pointwise_martingale_uniform {K : ℕ} {B : Finset (Fin K)} (hB : B.Nonempty)
    (u p : ℝ) (i : Fin K) :
    slfvExpectedNext B u (fun _ => p) i = p := by
  have hcard : (B.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hB.card_pos.ne'
  have hbm : ballMean B (fun _ => p) = p := by
    unfold ballMean
    rw [Finset.sum_const, nsmul_eq_mul]
    field_simp [hcard]
  rw [slfvExpectedNext_eq, hbm]
  split_ifs <;> ring

def heterozygosity (p : ℝ) : ℝ :=
  2 * p * (1 - p)

theorem slfv_impact_sq_sum_lt_one {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    (1 - u) ^ 2 + u ^ 2 < 1 := by
  nlinarith

theorem slfv_expected_het_eq {K : ℕ} (B : Finset (Fin K)) (u p : ℝ) {i : Fin K} (hi : i ∈ B)
    (w : Fin K → ℝ) (hwi : w i = p) (hbm : ballMean B w = p) :
    ballMean B w * heterozygosity (slfvSiteUpdate B u 1 w i) +
        (1 - ballMean B w) * heterozygosity (slfvSiteUpdate B u 0 w i) =
      (1 - u ^ 2) * heterozygosity p := by
  simp only [heterozygosity, slfvSiteUpdate, hi, ↓reduceIte, hwi, hbm]
  ring

theorem slfv_expected_het_strict_contraction {K : ℕ} (B : Finset (Fin K)) {u p : ℝ}
    (hu0 : 0 < u) (hu1 : u ≤ 1) (hp0 : 0 < p) (hp1 : p < 1) {i : Fin K} (hi : i ∈ B)
    (w : Fin K → ℝ) (hwi : w i = p) (hbm : ballMean B w = p) :
    ballMean B w * heterozygosity (slfvSiteUpdate B u 1 w i) +
        (1 - ballMean B w) * heterozygosity (slfvSiteUpdate B u 0 w i) <
      heterozygosity p := by
  have _ := hu1
  rw [slfv_expected_het_eq B u p hi w hwi hbm]
  have hhet : 0 < heterozygosity p := by
    unfold heterozygosity
    nlinarith
  have hu2 : 0 < u ^ 2 := by positivity
  nlinarith

noncomputable def ballSpatialVar {K : ℕ} (B : Finset (Fin K)) (w : Fin K → ℝ) : ℝ :=
  (∑ i ∈ B, (w i - ballMean B w) ^ 2) / (B.card : ℝ)

theorem slfv_ball_spatial_variance_contraction {K : ℕ} {B : Finset (Fin K)} (hB : B.Nonempty)
    (u a : ℝ) (w : Fin K → ℝ) :
    ballSpatialVar B (slfvSiteUpdate B u a w) = (1 - u) ^ 2 * ballSpatialVar B w := by
  have hcard : (B.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hB.card_pos.ne'
  have hmean :
      ballMean B (slfvSiteUpdate B u a w) = (1 - u) * ballMean B w + u * a := by
    unfold ballMean
    have hsum :
        ∑ i ∈ B, slfvSiteUpdate B u a w i = (1 - u) * (∑ i ∈ B, w i) + (B.card : ℝ) * (u * a) := by
      calc
        ∑ i ∈ B, slfvSiteUpdate B u a w i
            = ∑ i ∈ B, ((1 - u) * w i + u * a) := by
                refine Finset.sum_congr rfl fun i hi => ?_
                simp [slfvSiteUpdate, hi]
        _ = (∑ i ∈ B, (1 - u) * w i) + ∑ _i ∈ B, u * a := Finset.sum_add_distrib
        _ = (1 - u) * (∑ i ∈ B, w i) + (B.card : ℝ) * (u * a) := by
              rw [← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    rw [hsum]
    field_simp [hcard]
  unfold ballSpatialVar
  have hsumsq :
      ∑ i ∈ B, (slfvSiteUpdate B u a w i - ballMean B (slfvSiteUpdate B u a w)) ^ 2 =
        (1 - u) ^ 2 * ∑ i ∈ B, (w i - ballMean B w) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [hmean]
    simp only [slfvSiteUpdate, hi, ↓reduceIte]
    ring
  rw [hsumsq, mul_div_assoc]

end SLFVForwardProcess

section SLFVForwardBackwardDuality

def pairAllelicId {K : ℕ} (w : Fin K → ℝ) (i j : Fin K) : ℝ :=
  w i * w j + (1 - w i) * (1 - w j)

noncomputable def forwardTwoPointMoment {K : ℕ} (B : Finset (Fin K)) (u : ℝ)
    (w : Fin K → ℝ) (i j : Fin K) : ℝ :=
  ballMean B w * (slfvSiteUpdate B u 1 w i * slfvSiteUpdate B u 1 w j) +
    (1 - ballMean B w) * (slfvSiteUpdate B u 0 w i * slfvSiteUpdate B u 0 w j)

noncomputable def forwardTwoPointIdentity {K : ℕ} (B : Finset (Fin K)) (u : ℝ)
    (w : Fin K → ℝ) (i j : Fin K) : ℝ :=
  ballMean B w * pairAllelicId (slfvSiteUpdate B u 1 w) i j +
    (1 - ballMean B w) * pairAllelicId (slfvSiteUpdate B u 0 w) i j

noncomputable def dualPairCoalProb {K : ℕ} (B : Finset (Fin K)) (u : ℝ)
    (i j : Fin K) : ℝ :=
  if i ∈ B ∧ j ∈ B then u ^ 2 else 0

noncomputable def dualSpatialJump {K : ℕ} (B : Finset (Fin K)) (u : ℝ)
    (i k : Fin K) : ℝ :=
  if i ∈ B then
    (if k = i then 1 - u else 0) + (if k ∈ B then u / (B.card : ℝ) else 0)
  else
    if k = i then 1 else 0

theorem dualSpatialJump_nonneg {K : ℕ} (B : Finset (Fin K)) {u : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (i k : Fin K) :
    0 ≤ dualSpatialJump B u i k := by
  unfold dualSpatialJump
  split_ifs
  · exact add_nonneg (by linarith) (div_nonneg hu0 (Nat.cast_nonneg _))
  · linarith
  · exact add_nonneg le_rfl (div_nonneg hu0 (Nat.cast_nonneg _))
  · norm_num
  · norm_num
  · norm_num

theorem dualSpatialJump_sum_eq_one {K : ℕ} {B : Finset (Fin K)} (hB : B.Nonempty)
    (u : ℝ) (i : Fin K) :
    ∑ k : Fin K, dualSpatialJump B u i k = 1 := by
  unfold dualSpatialJump
  by_cases hi : i ∈ B
  · simp only [hi, ↓reduceIte, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ]
    have hcard : (B.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hB.card_pos.ne'
    have hsum : (∑ k : Fin K, if k ∈ B then u / (B.card : ℝ) else 0) = u := by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
        Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hcard]
    rw [hsum]
    ring
  · simp [hi]

theorem dualSpatialJump_expected_allele {K : ℕ} {B : Finset (Fin K)} (hB : B.Nonempty)
    (u : ℝ) (w : Fin K → ℝ) (i : Fin K) :
    ∑ k : Fin K, dualSpatialJump B u i k * w k =
      if i ∈ B then (1 - u) * w i + u * ballMean B w else w i := by
  unfold dualSpatialJump ballMean
  by_cases hi : i ∈ B
  · simp only [hi, ↓reduceIte, add_mul, Finset.sum_add_distrib]
    have hcard : (B.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hB.card_pos.ne'
    have h1 : (∑ k : Fin K, (if k = i then 1 - u else 0) * w k) = (1 - u) * w i := by
      simp
    have h2 : (∑ k : Fin K, (if k ∈ B then u / (B.card : ℝ) else 0) * w k) =
        u * ((∑ k ∈ B, w k) / (B.card : ℝ)) := by
      have hite : ∀ k : Fin K,
          (if k ∈ B then u / (B.card : ℝ) else 0) * w k =
          if k ∈ B then (u / (B.card : ℝ)) * w k else 0 := by
        intro k
        split_ifs <;> simp
      simp_rw [hite]
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
        ← Finset.mul_sum]
      field_simp [hcard]
    rw [h1, h2]
  · simp [hi]

noncomputable def dualTwoPointMoment {K : ℕ} (B : Finset (Fin K)) (u : ℝ)
    (w : Fin K → ℝ) (i j : Fin K) : ℝ :=
  if i ∈ B then
    if j ∈ B then
      (1 - u) ^ 2 * (w i * w j) +
        (1 - u) * u * (w i * ballMean B w) +
        u * (1 - u) * (ballMean B w * w j) +
        u ^ 2 * ballMean B w
    else
      (1 - u) * (w i * w j) + u * (ballMean B w * w j)
  else
    if j ∈ B then
      (1 - u) * (w i * w j) + u * (w i * ballMean B w)
    else
      w i * w j

noncomputable def dualTwoPointIdentity {K : ℕ} (B : Finset (Fin K)) (u : ℝ)
    (w : Fin K → ℝ) (i j : Fin K) : ℝ :=
  if i ∈ B then
    if j ∈ B then
      (1 - u) ^ 2 * pairAllelicId w i j +
        (1 - u) * u * (w i * ballMean B w + (1 - w i) * (1 - ballMean B w)) +
        u * (1 - u) * (ballMean B w * w j + (1 - ballMean B w) * (1 - w j)) +
        u ^ 2 * 1
    else
      (1 - u) * pairAllelicId w i j +
        u * (ballMean B w * w j + (1 - ballMean B w) * (1 - w j))
  else
    if j ∈ B then
      (1 - u) * pairAllelicId w i j +
        u * (w i * ballMean B w + (1 - w i) * (1 - ballMean B w))
    else
      pairAllelicId w i j

theorem slfv_twoPoint_duality {K : ℕ} (B : Finset (Fin K)) (u : ℝ)
    (w : Fin K → ℝ) (i j : Fin K) :
    forwardTwoPointMoment B u w i j = dualTwoPointMoment B u w i j := by
  unfold forwardTwoPointMoment dualTwoPointMoment slfvSiteUpdate
  by_cases hi : i ∈ B <;> by_cases hj : j ∈ B <;> simp [hi, hj] <;> ring

theorem slfv_twoPoint_identity_duality {K : ℕ} (B : Finset (Fin K)) (u : ℝ)
    (w : Fin K → ℝ) (i j : Fin K) :
    forwardTwoPointIdentity B u w i j = dualTwoPointIdentity B u w i j := by
  unfold forwardTwoPointIdentity dualTwoPointIdentity pairAllelicId slfvSiteUpdate
  by_cases hi : i ∈ B <;> by_cases hj : j ∈ B <;> simp [hi, hj] <;> ring

theorem no_common_ball_of_distSq_gt_four_mul_sq {p q : Point2D} {R : ℝ}
    (h : (2 * R) ^ 2 < distSq p q) :
    ∀ c : Point2D, ¬ (inBall c R p ∧ inBall c R q) := by
  intro c ⟨hp, hq⟩
  linarith [distSq_le_four_mul_sq_of_inBall hp hq]

theorem dualPairCoalProb_zero_of_dist_gt_twoR {K : ℕ} (coords : Fin K → Point2D)
    (c : Point2D) {R : ℝ} (B : Finset (Fin K))
    (hB : ∀ k, k ∈ B ↔ inBall c R (coords k)) (u : ℝ) {i j : Fin K}
    (h : (2 * R) ^ 2 < distSq (coords i) (coords j)) :
    dualPairCoalProb B u i j = 0 := by
  unfold dualPairCoalProb
  have hnot : ¬ (i ∈ B ∧ j ∈ B) := fun ⟨hi, hj⟩ =>
    no_common_ball_of_distSq_gt_four_mul_sq h c ⟨(hB i).mp hi, (hB j).mp hj⟩
  simp only [hnot, ↓reduceIte]

noncomputable def circleLensArea (R d : ℝ) : ℝ :=
  if d ≤ 2 * R then
    2 * R ^ 2 * Real.arccos (d / (2 * R)) - (d / 2) * Real.sqrt (4 * R ^ 2 - d ^ 2)
  else
    0

noncomputable def dualPairCoalRate (R u d : ℝ) : ℝ :=
  u ^ 2 * circleLensArea R d

theorem circleLensArea_zero {R : ℝ} (hR : 0 < R) :
    circleLensArea R 0 = Real.pi * R ^ 2 := by
  unfold circleLensArea
  have hle : (0 : ℝ) ≤ 2 * R := by linarith
  simp only [hle, ↓reduceIte, zero_div, Real.arccos_zero, zero_mul, sub_zero]
  ring

theorem circleLensArea_twoR {R : ℝ} (hR : 0 < R) :
    circleLensArea R (2 * R) = 0 := by
  unfold circleLensArea
  have hle : 2 * R ≤ 2 * R := le_rfl
  simp only [hle, ↓reduceIte]
  have h2R : 2 * R ≠ 0 := by linarith
  rw [div_self h2R, Real.arccos_one]
  have hzero : 4 * R ^ 2 - (2 * R) ^ 2 = 0 := by ring
  rw [hzero, Real.sqrt_zero]
  ring

theorem circleLensArea_eq_zero_of_ge_twoR {R d : ℝ} (hR : 0 < R) (hd : 2 * R ≤ d) :
    circleLensArea R d = 0 := by
  rcases eq_or_lt_of_le hd with rfl | hlt
  · exact circleLensArea_twoR hR
  · unfold circleLensArea
    have hnot : ¬ d ≤ 2 * R := not_le_of_gt hlt
    simp only [hnot, ↓reduceIte]

theorem hasDerivAt_circleLensArea {R d : ℝ} (hR : 0 < R) (hd0 : 0 < d) (hd1 : d < 2 * R) :
    HasDerivAt
      (fun x => 2 * R ^ 2 * Real.arccos (x / (2 * R)) -
        (x / 2) * Real.sqrt (4 * R ^ 2 - x ^ 2))
      (-Real.sqrt (4 * R ^ 2 - d ^ 2)) d := by
  have h2R : (0 : ℝ) < 2 * R := by linarith
  have hrad : 0 < 4 * R ^ 2 - d ^ 2 := by nlinarith
  have hsqrt_pos : 0 < Real.sqrt (4 * R ^ 2 - d ^ 2) := Real.sqrt_pos.mpr hrad
  have hdiv_pos : 0 < d / (2 * R) := div_pos hd0 h2R
  have hdiv_lt : d / (2 * R) < 1 := (div_lt_one h2R).mpr hd1
  have hdiv_ne_neg1 : d / (2 * R) ≠ -1 := by linarith
  have hdiv_ne_1 : d / (2 * R) ≠ 1 := ne_of_lt hdiv_lt
  have h_div : HasDerivAt (fun x => x / (2 * R)) (1 / (2 * R)) d :=
    (hasDerivAt_id d).div_const (2 * R)
  have h_acos : HasDerivAt (fun x => Real.arccos (x / (2 * R)))
      (-(1 / Real.sqrt (1 - (d / (2 * R)) ^ 2)) * (1 / (2 * R))) d :=
    (Real.hasDerivAt_arccos hdiv_ne_neg1 hdiv_ne_1).comp (h₂ := Real.arccos) d h_div
  have h_term1 : HasDerivAt (fun x => 2 * R ^ 2 * Real.arccos (x / (2 * R)))
      (2 * R ^ 2 * (-(1 / Real.sqrt (1 - (d / (2 * R)) ^ 2)) * (1 / (2 * R)))) d :=
    h_acos.const_mul (2 * R ^ 2)
  have h_half : HasDerivAt (fun x => x / 2) (1 / 2) d :=
    (hasDerivAt_id d).div_const 2
  have h_inner : HasDerivAt (fun x => 4 * R ^ 2 - x ^ 2) (-(2 * d)) d := by
    have hsq : HasDerivAt (fun x => x ^ 2) (2 * d) d := by
      simpa using (hasDerivAt_pow 2 d)
    exact hsq.const_sub (4 * R ^ 2)
  have h_sqrt : HasDerivAt (fun x => Real.sqrt (4 * R ^ 2 - x ^ 2))
      (-(2 * d) / (2 * Real.sqrt (4 * R ^ 2 - d ^ 2))) d :=
    h_inner.sqrt (ne_of_gt hrad)
  have h_term2 : HasDerivAt (fun x => (x / 2) * Real.sqrt (4 * R ^ 2 - x ^ 2))
      ((1 / 2) * Real.sqrt (4 * R ^ 2 - d ^ 2) +
        (d / 2) * (-(2 * d) / (2 * Real.sqrt (4 * R ^ 2 - d ^ 2)))) d :=
    h_half.mul h_sqrt
  have h_sub := h_term1.sub h_term2
  have hsqrt_rel : Real.sqrt (1 - (d / (2 * R)) ^ 2) =
      Real.sqrt (4 * R ^ 2 - d ^ 2) / (2 * R) := by
    have hrewrite : 1 - (d / (2 * R)) ^ 2 = (4 * R ^ 2 - d ^ 2) / (2 * R) ^ 2 := by
      field_simp [ne_of_gt h2R]
      ring
    rw [hrewrite, Real.sqrt_div (le_of_lt hrad), Real.sqrt_sq (le_of_lt h2R)]
  convert h_sub using 1
  rw [hsqrt_rel]
  have hsq_eq : Real.sqrt (4 * R ^ 2 - d ^ 2) ^ 2 = 4 * R ^ 2 - d ^ 2 :=
    Real.sq_sqrt (le_of_lt hrad)
  have h2R_ne : (2 * R) ≠ 0 := ne_of_gt h2R
  have hsqrt_ne : Real.sqrt (4 * R ^ 2 - d ^ 2) ≠ 0 := ne_of_gt hsqrt_pos
  field_simp [h2R_ne, hsqrt_ne]
  nlinarith [hsq_eq]

theorem circleLensArea_strictAntiOn {R : ℝ} (hR : 0 < R) :
    StrictAntiOn (circleLensArea R) (Set.Icc 0 (2 * R)) := by
  let g : ℝ → ℝ := fun x =>
    2 * R ^ 2 * Real.arccos (x / (2 * R)) - (x / 2) * Real.sqrt (4 * R ^ 2 - x ^ 2)
  have hg_cont : ContinuousOn g (Set.Icc 0 (2 * R)) := by
    have h1 : Continuous (fun x : ℝ => 2 * R ^ 2 * Real.arccos (x / (2 * R))) :=
      continuous_const.mul (Real.continuous_arccos.comp (continuous_id.div_const (2 * R)))
    have h2 : Continuous (fun x : ℝ => (x / 2) * Real.sqrt (4 * R ^ 2 - x ^ 2)) :=
      (continuous_id.div_const 2).mul
        (Real.continuous_sqrt.comp (continuous_const.sub (continuous_pow 2)))
    exact (h1.sub h2).continuousOn
  have hg_anti : StrictAntiOn g (Set.Icc 0 (2 * R)) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 (2 * R)) hg_cont ?_
    intro x hx
    rw [interior_Icc] at hx
    have hderiv := hasDerivAt_circleLensArea hR hx.1 hx.2
    rw [hderiv.deriv]
    have hrad : 0 < 4 * R ^ 2 - x ^ 2 := by nlinarith [hx.1, hx.2]
    exact neg_lt_zero.mpr (Real.sqrt_pos.mpr hrad)
  intro a ha b hb hab
  have ha_eq : circleLensArea R a = g a := by
    unfold circleLensArea
    simp only [ha.2, ↓reduceIte, g]
  have hb_eq : circleLensArea R b = g b := by
    unfold circleLensArea
    simp only [hb.2, ↓reduceIte, g]
  rw [ha_eq, hb_eq]
  exact hg_anti ha hb hab

theorem dualPairCoalRate_zero {R u : ℝ} (hR : 0 < R) :
    dualPairCoalRate R u 0 = u ^ 2 * (Real.pi * R ^ 2) := by
  unfold dualPairCoalRate
  rw [circleLensArea_zero hR]

theorem dualPairCoalRate_eq_zero_of_ge_twoR {R u d : ℝ} (hR : 0 < R) (hd : 2 * R ≤ d) :
    dualPairCoalRate R u d = 0 := by
  unfold dualPairCoalRate
  rw [circleLensArea_eq_zero_of_ge_twoR hR hd, mul_zero]

theorem dualPairCoalRate_strictAntiOn {R u : ℝ} (hR : 0 < R) (hu : 0 < u) :
    StrictAntiOn (dualPairCoalRate R u) (Set.Icc 0 (2 * R)) := by
  intro a ha b hb hab
  exact mul_lt_mul_of_pos_left (circleLensArea_strictAntiOn hR ha hb hab) (sq_pos_of_pos hu)

theorem dualPairCoalRate_nonneg {R u d : ℝ} (hR : 0 < R) (hd : 0 ≤ d) :
    0 ≤ dualPairCoalRate R u d := by
  by_cases h2R : 2 * R ≤ d
  · rw [dualPairCoalRate_eq_zero_of_ge_twoR hR h2R]
  · have hlt2R : d < 2 * R := lt_of_not_ge h2R
    have harea : 0 ≤ circleLensArea R d := by
      have hlt := circleLensArea_strictAntiOn hR
        ⟨hd, le_of_lt hlt2R⟩ ⟨by linarith, le_rfl⟩ hlt2R
      rw [circleLensArea_twoR hR] at hlt
      exact le_of_lt hlt
    unfold dualPairCoalRate
    exact mul_nonneg (sq_nonneg u) harea

end SLFVForwardBackwardDuality

section WrightMalecot2D

open Rhone.Statistics.DependenceBudget
open Rhone.Statistics.DependentPairedTest
open Rhone.Statistics.InformationLimits

noncomputable def neighborhoodSize2D (ρ σSq : ℝ) : ℝ :=
  4 * Real.pi * ρ * σSq

theorem neighborhoodSize2D_pos {ρ σSq : ℝ} (hρ : 0 < ρ) (hσ : 0 < σSq) :
    0 < neighborhoodSize2D ρ σSq := by
  unfold neighborhoodSize2D
  positivity

theorem neighborhoodSize2D_strictMono_rho {ρ₁ ρ₂ σSq : ℝ} (hσ : 0 < σSq) (h : ρ₁ < ρ₂) :
    neighborhoodSize2D ρ₁ σSq < neighborhoodSize2D ρ₂ σSq := by
  unfold neighborhoodSize2D
  have hpi : 0 < 4 * Real.pi := by positivity
  exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left h hpi) hσ

theorem neighborhoodSize2D_strictMono_sigmaSq {ρ σSq₁ σSq₂ : ℝ} (hρ : 0 < ρ)
    (h : σSq₁ < σSq₂) :
    neighborhoodSize2D ρ σSq₁ < neighborhoodSize2D ρ σSq₂ := by
  unfold neighborhoodSize2D
  have hpos : 0 < 4 * Real.pi * ρ := by positivity
  exact mul_lt_mul_of_pos_left h hpos

noncomputable def slfvEffectiveDensity (R u : ℝ) : ℝ :=
  1 / (Real.pi * R ^ 2 * u)

noncomputable def slfvDispersalVar (R : ℝ) : ℝ :=
  R ^ 2 / 2

noncomputable def slfvNeighborhoodSize (R u : ℝ) : ℝ :=
  neighborhoodSize2D (slfvEffectiveDensity R u) (slfvDispersalVar R)

theorem slfvNeighborhoodSize_eq {R u : ℝ} (hR : 0 < R) (hu : 0 < u) :
    slfvNeighborhoodSize R u = 2 / u := by
  unfold slfvNeighborhoodSize neighborhoodSize2D slfvEffectiveDensity slfvDispersalVar
  have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  have hR0 : R ≠ 0 := ne_of_gt hR
  have hu0 : u ≠ 0 := ne_of_gt hu
  field_simp [hpi, hR0, hu0]
  ring

theorem slfvNeighborhoodSize_independent_of_radius {R₁ R₂ u : ℝ}
    (hR₁ : 0 < R₁) (hR₂ : 0 < R₂) (hu : 0 < u) :
    slfvNeighborhoodSize R₁ u = slfvNeighborhoodSize R₂ u := by
  rw [slfvNeighborhoodSize_eq hR₁ hu, slfvNeighborhoodSize_eq hR₂ hu]

theorem slfvNeighborhoodSize_strictAnti_impact {R u₁ u₂ : ℝ}
    (hR : 0 < R) (hu₁ : 0 < u₁) (hlt : u₁ < u₂) :
    slfvNeighborhoodSize R u₂ < slfvNeighborhoodSize R u₁ := by
  have hu₂ : 0 < u₂ := lt_trans hu₁ hlt
  rw [slfvNeighborhoodSize_eq hR hu₁, slfvNeighborhoodSize_eq hR hu₂]
  exact div_lt_div_of_pos_left (by norm_num) hu₁ hlt

noncomputable def wrightMalecotIBD2D (ρ σSq κ r : ℝ) : ℝ :=
  1 / (1 + Real.log (r / κ) / neighborhoodSize2D ρ σSq)

noncomputable def wrightMalecotIBD1D (ℓ r : ℝ) : ℝ :=
  Real.exp (-(r / ℓ))

theorem wrightMalecotIBD2D_at_cutoff {ρ σSq κ : ℝ} (hκ : κ ≠ 0) :
    wrightMalecotIBD2D ρ σSq κ κ = 1 := by
  unfold wrightMalecotIBD2D
  rw [div_self hκ, Real.log_one, zero_div]
  ring

theorem wrightMalecotIBD2D_pos {ρ σSq κ r : ℝ} (hρ : 0 < ρ) (hσ : 0 < σSq)
    (hκ : 0 < κ) (hr : κ ≤ r) :
    0 < wrightMalecotIBD2D ρ σSq κ r := by
  unfold wrightMalecotIBD2D
  have hNb : 0 < neighborhoodSize2D ρ σSq := neighborhoodSize2D_pos hρ hσ
  have hlog : 0 ≤ Real.log (r / κ) := Real.log_nonneg ((one_le_div hκ).mpr hr)
  have hquot : 0 ≤ Real.log (r / κ) / neighborhoodSize2D ρ σSq := div_nonneg hlog hNb.le
  exact div_pos one_pos (by linarith)

theorem wrightMalecotIBD2D_le_one {ρ σSq κ r : ℝ} (hρ : 0 < ρ) (hσ : 0 < σSq)
    (hκ : 0 < κ) (hr : κ ≤ r) :
    wrightMalecotIBD2D ρ σSq κ r ≤ 1 := by
  unfold wrightMalecotIBD2D
  have hNb : 0 < neighborhoodSize2D ρ σSq := neighborhoodSize2D_pos hρ hσ
  have hlog : 0 ≤ Real.log (r / κ) := Real.log_nonneg ((one_le_div hκ).mpr hr)
  have hquot : 0 ≤ Real.log (r / κ) / neighborhoodSize2D ρ σSq := div_nonneg hlog hNb.le
  exact (div_le_one (by linarith)).mpr (by linarith)

theorem wrightMalecotIBD2D_strictAnti_dist {ρ σSq κ r₁ r₂ : ℝ} (hρ : 0 < ρ)
    (hσ : 0 < σSq) (hκ : 0 < κ) (hr₁ : κ ≤ r₁) (hlt : r₁ < r₂) :
    wrightMalecotIBD2D ρ σSq κ r₂ < wrightMalecotIBD2D ρ σSq κ r₁ := by
  unfold wrightMalecotIBD2D
  have hNb : 0 < neighborhoodSize2D ρ σSq := neighborhoodSize2D_pos hρ hσ
  have hdiv1 : 0 < r₁ / κ := div_pos (lt_of_lt_of_le hκ hr₁) hκ
  have hdiv_lt : r₁ / κ < r₂ / κ := div_lt_div_of_pos_right hlt hκ
  have hlog_lt : Real.log (r₁ / κ) < Real.log (r₂ / κ) :=
    Real.log_lt_log hdiv1 hdiv_lt
  have hlog1 : 0 ≤ Real.log (r₁ / κ) := Real.log_nonneg ((one_le_div hκ).mpr hr₁)
  have hquot1 : 0 ≤ Real.log (r₁ / κ) / neighborhoodSize2D ρ σSq := div_nonneg hlog1 hNb.le
  have hquot_lt :
      Real.log (r₁ / κ) / neighborhoodSize2D ρ σSq <
        Real.log (r₂ / κ) / neighborhoodSize2D ρ σSq :=
    div_lt_div_of_pos_right hlog_lt hNb
  exact one_div_lt_one_div_of_lt (by linarith) (by linarith)

theorem wrightMalecotIBD2D_strictMono_neighborhoodSize {ρ₁ σSq₁ ρ₂ σSq₂ κ r : ℝ}
    (hN₁ : 0 < neighborhoodSize2D ρ₁ σSq₁)
    (hN : neighborhoodSize2D ρ₁ σSq₁ < neighborhoodSize2D ρ₂ σSq₂)
    (hκ : 0 < κ) (hr : κ < r) :
    wrightMalecotIBD2D ρ₁ σSq₁ κ r < wrightMalecotIBD2D ρ₂ σSq₂ κ r := by
  unfold wrightMalecotIBD2D
  have hN₂ : 0 < neighborhoodSize2D ρ₂ σSq₂ := lt_trans hN₁ hN
  have hlog : 0 < Real.log (r / κ) := Real.log_pos ((one_lt_div hκ).mpr hr)
  have hquot₂ : 0 < Real.log (r / κ) / neighborhoodSize2D ρ₂ σSq₂ := div_pos hlog hN₂
  have hquot_lt :
      Real.log (r / κ) / neighborhoodSize2D ρ₂ σSq₂ <
        Real.log (r / κ) / neighborhoodSize2D ρ₁ σSq₁ :=
    div_lt_div_of_pos_left hlog hN₁ hN
  exact one_div_lt_one_div_of_lt (by linarith) (by linarith)

theorem wrightMalecotIBD2D_inv_linear_in_log {ρ σSq κ r : ℝ} (hρ : 0 < ρ)
    (hσ : 0 < σSq) (hκ : 0 < κ) (hr : κ ≤ r) :
    1 / wrightMalecotIBD2D ρ σSq κ r - 1 =
      Real.log (r / κ) / neighborhoodSize2D ρ σSq := by
  have hpos : 0 < wrightMalecotIBD2D ρ σSq κ r := wrightMalecotIBD2D_pos hρ hσ hκ hr
  have hne : wrightMalecotIBD2D ρ σSq κ r ≠ 0 := ne_of_gt hpos
  have hNb : neighborhoodSize2D ρ σSq ≠ 0 := ne_of_gt (neighborhoodSize2D_pos hρ hσ)
  unfold wrightMalecotIBD2D at hne ⊢
  field_simp [hne, hNb]
  ring

theorem wrightMalecotIBD2D_rousset_slope {ρ σSq κ r₁ r₂ : ℝ} (hρ : 0 < ρ)
    (hσ : 0 < σSq) (hκ : 0 < κ) (hr₁ : κ ≤ r₁) (hlt : r₁ < r₂) :
    ((1 / wrightMalecotIBD2D ρ σSq κ r₂ - 1) -
      (1 / wrightMalecotIBD2D ρ σSq κ r₁ - 1)) / Real.log (r₂ / r₁) =
      1 / neighborhoodSize2D ρ σSq := by
  have hr₂ : κ ≤ r₂ := le_trans hr₁ (le_of_lt hlt)
  have hr₁_pos : 0 < r₁ := lt_of_lt_of_le hκ hr₁
  have hr₂_pos : 0 < r₂ := lt_trans hr₁_pos hlt
  have hNb_ne : neighborhoodSize2D ρ σSq ≠ 0 := ne_of_gt (neighborhoodSize2D_pos hρ hσ)
  have hlog_pos : 0 < Real.log (r₂ / r₁) := Real.log_pos ((one_lt_div hr₁_pos).mpr hlt)
  have hlog_ne : Real.log (r₂ / r₁) ≠ 0 := ne_of_gt hlog_pos
  have hlog_sub : Real.log (r₂ / κ) - Real.log (r₁ / κ) = Real.log (r₂ / r₁) := by
    rw [← Real.log_div (ne_of_gt (div_pos hr₂_pos hκ)) (ne_of_gt (div_pos hr₁_pos hκ)),
      div_div_div_cancel_right₀ (ne_of_gt hκ)]
  rw [wrightMalecotIBD2D_inv_linear_in_log hρ hσ hκ hr₂,
    wrightMalecotIBD2D_inv_linear_in_log hρ hσ hκ hr₁, ← sub_div, hlog_sub]
  field_simp [hNb_ne, hlog_ne]

private theorem one_add_add_half_sq_le_exp {y : ℝ} (hy : 0 ≤ y) :
    1 + y + y ^ 2 / 2 ≤ Real.exp y := by
  have h := Real.sum_le_exp_of_nonneg hy 3
  simp [Finset.sum_range_succ, Nat.factorial] at h
  linarith

theorem ibd2D_gt_ibd1D_intermediate_regime {ρ σSq κ ℓ r₀ R_max : ℝ}
    (hρ : 0 < ρ) (hσ : 0 < σSq) (hκ : 0 < κ) (hℓ : 0 < ℓ)
    (hr₀ : κ ≤ r₀) (hr₀_le : r₀ ≤ R_max)
    (hreg : Real.log (R_max / κ) / neighborhoodSize2D ρ σSq < r₀ / ℓ + (r₀ / ℓ) ^ 2 / 2) :
    ∀ r ∈ Set.Icc r₀ R_max,
      wrightMalecotIBD1D ℓ r < wrightMalecotIBD2D ρ σSq κ r := by
  have _ := hr₀_le
  have hNb : 0 < neighborhoodSize2D ρ σSq := neighborhoodSize2D_pos hρ hσ
  have hr₀_pos : 0 < r₀ := lt_of_lt_of_le hκ hr₀
  intro r hr
  have hκr : κ ≤ r := le_trans hr₀ hr.1
  have hr_pos : 0 < r := lt_of_lt_of_le hr₀_pos hr.1
  have hlog_nonneg : 0 ≤ Real.log (r / κ) := Real.log_nonneg ((one_le_div hκ).mpr hκr)
  have hlog_le : Real.log (r / κ) ≤ Real.log (R_max / κ) :=
    Real.log_le_log (div_pos hr_pos hκ) (div_le_div_of_nonneg_right hr.2 hκ.le)
  have hquot_le :
      Real.log (r / κ) / neighborhoodSize2D ρ σSq ≤
        Real.log (R_max / κ) / neighborhoodSize2D ρ σSq :=
    div_le_div_of_nonneg_right hlog_le hNb.le
  have hx_nonneg : 0 ≤ r₀ / ℓ := div_nonneg hr₀_pos.le hℓ.le
  have hx_le : r₀ / ℓ ≤ r / ℓ := div_le_div_of_nonneg_right hr.1 hℓ.le
  have hpoly_le : r₀ / ℓ + (r₀ / ℓ) ^ 2 / 2 ≤ r / ℓ + (r / ℓ) ^ 2 / 2 := by nlinarith
  have hexp_ge : 1 + r / ℓ + (r / ℓ) ^ 2 / 2 ≤ Real.exp (r / ℓ) :=
    one_add_add_half_sq_le_exp (div_nonneg hr_pos.le hℓ.le)
  have hquot_nonneg : 0 ≤ Real.log (r / κ) / neighborhoodSize2D ρ σSq :=
    div_nonneg hlog_nonneg hNb.le
  have hden_pos : 0 < 1 + Real.log (r / κ) / neighborhoodSize2D ρ σSq := by linarith
  have hden_lt : 1 + Real.log (r / κ) / neighborhoodSize2D ρ σSq < Real.exp (r / ℓ) := by
    linarith
  unfold wrightMalecotIBD1D wrightMalecotIBD2D
  rw [Real.exp_neg, inv_eq_one_div]
  exact one_div_lt_one_div_of_lt hden_pos hden_lt

theorem ibd2D_gt_argBetaAlgebraic_intermediate {ρ σSq κ C ρa Δx : ℝ} {M₀ M_max : ℕ}
    (hρ : 0 < ρ) (hσ : 0 < σSq) (hκ : 0 < κ) (hC : 0 < C) (hρa : 0 < ρa) (hΔ : 0 < Δx)
    (hM₀ : 1 ≤ M₀) (hM_le : M₀ ≤ M_max)
    (hreg : C * (1 + Real.log (M_max : ℝ) / neighborhoodSize2D ρ σSq) <
      1 + ρa * (M₀ : ℝ) * Δx) :
    ∀ m ∈ Set.Icc M₀ M_max,
      Rhone.Statistics.ARG.SequentiallyMarkovBounds.argBetaAlgebraic C ρa Δx m <
        wrightMalecotIBD2D ρ σSq κ ((m : ℝ) * κ) := by
  have _ := hM_le
  have hNb : 0 < neighborhoodSize2D ρ σSq := neighborhoodSize2D_pos hρ hσ
  intro m hm
  have hm_ge1 : 1 ≤ m := le_trans hM₀ hm.1
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hm_ge1)
  have hm_ge1_real : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge1
  have hM₀_le_m : (M₀ : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm.1
  have hm_le_Mmax : (m : ℝ) ≤ (M_max : ℝ) := by exact_mod_cast hm.2
  have hlog_nonneg : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg hm_ge1_real
  have hlog_le : Real.log (m : ℝ) ≤ Real.log (M_max : ℝ) :=
    Real.log_le_log hm_pos hm_le_Mmax
  have hquot_le :
      Real.log (m : ℝ) / neighborhoodSize2D ρ σSq ≤
        Real.log (M_max : ℝ) / neighborhoodSize2D ρ σSq :=
    div_le_div_of_nonneg_right hlog_le hNb.le
  have hden2_pos : 0 < 1 + Real.log (m : ℝ) / neighborhoodSize2D ρ σSq := by
    have : 0 ≤ Real.log (m : ℝ) / neighborhoodSize2D ρ σSq := div_nonneg hlog_nonneg hNb.le
    linarith
  have hden1_pos : 0 < 1 + ρa * (m : ℝ) * Δx := by positivity
  have hrho_mono : ρa * (M₀ : ℝ) * Δx ≤ ρa * (m : ℝ) * Δx :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM₀_le_m hρa.le) hΔ.le
  have hcross : C * (1 + Real.log (m : ℝ) / neighborhoodSize2D ρ σSq) <
      1 + ρa * (m : ℝ) * Δx := by nlinarith
  unfold Rhone.Statistics.ARG.SequentiallyMarkovBounds.argBetaAlgebraic wrightMalecotIBD2D
  rw [mul_div_cancel_right₀ (m : ℝ) (ne_of_gt hκ), div_lt_div_iff₀ hden1_pos hden2_pos]
  linarith

theorem slfv_transect_algebraic_mixing_evalue_valid {S : Type*} [Fintype S]
    {m K_eff : ℕ} (hm : 0 < m) (P : Law (Fin (m * K_eff) → S))
    {C ρMix Δx M : ℝ} (hC : 0 ≤ C) (hρMix : 0 ≤ ρMix) (hΔ : 0 ≤ Δx) (hM : 0 ≤ M)
    (hMix : Rhone.Statistics.ARG.SequentiallyMarkovBounds.HasAlgebraicSeqMixing P C ρMix Δx)
    (E : Fin (m * K_eff) → S → ℝ)
    (hBound : ∀ (i : Fin (m * K_eff)) (s : S), 0 ≤ E i s ∧ E i s ≤ M)
    (hMean : ∀ i : Fin (m * K_eff), rejection (coordMarginal P i) (E i) ≤ 1) :
    let β := Rhone.Statistics.ARG.SequentiallyMarkovBounds.argBetaAlgebraic C ρMix Δx m
    (∀ x, 0 ≤ betaMixingStrideEValue m K_eff M β E x) ∧
    rejection P (betaMixingStrideEValue m K_eff M β E) ≤ 1 ∧
    ∀ {α : ℝ}, 0 < α →
      probability P (fun x => 1 / α ≤ betaMixingStrideEValue m K_eff M β E x) ≤ α :=
  Rhone.Statistics.ARG.SequentiallyMarkovBounds.algebraic_mixing_stride_evalue_valid hm P hC hρMix hΔ hM hMix E hBound hMean

def wrightMalecotIBD2DRatLower (NbMin logUpper : ℚ) : ℚ :=
  1 / (1 + logUpper / NbMin)

def wrightMalecotIBD1DRatUpper (x : ℚ) : ℚ :=
  1 / (1 + x + x ^ 2 / 2)

theorem wrightMalecotIBD2DRatLower_le_real {ρ σSq κ r : ℝ} {NbMin logUpper : ℚ}
    (hρ : 0 < ρ) (hσ : 0 < σSq) (hκ : 0 < κ) (hr : κ ≤ r)
    (hNb0 : 0 < (NbMin : ℝ)) (hNb : (NbMin : ℝ) ≤ neighborhoodSize2D ρ σSq)
    (hlog : Real.log (r / κ) ≤ (logUpper : ℝ))
    (hlog0 : 0 ≤ (logUpper : ℝ)) :
    (wrightMalecotIBD2DRatLower NbMin logUpper : ℝ) ≤ wrightMalecotIBD2D ρ σSq κ r := by
  unfold wrightMalecotIBD2DRatLower wrightMalecotIBD2D
  push_cast
  have hNb_pos : 0 < neighborhoodSize2D ρ σSq := neighborhoodSize2D_pos hρ hσ
  have hlog_nonneg : 0 ≤ Real.log (r / κ) := Real.log_nonneg ((one_le_div hκ).mpr hr)
  have hquot_nonneg : 0 ≤ Real.log (r / κ) / neighborhoodSize2D ρ σSq :=
    div_nonneg hlog_nonneg hNb_pos.le
  have hden_pos : 0 < 1 + Real.log (r / κ) / neighborhoodSize2D ρ σSq := by linarith
  have h1 : Real.log (r / κ) / neighborhoodSize2D ρ σSq ≤
      (logUpper : ℝ) / neighborhoodSize2D ρ σSq :=
    div_le_div_of_nonneg_right hlog hNb_pos.le
  have h2 : (logUpper : ℝ) / neighborhoodSize2D ρ σSq ≤ (logUpper : ℝ) / (NbMin : ℝ) :=
    div_le_div_of_nonneg_left hlog0 hNb0 hNb
  exact one_div_le_one_div_of_le hden_pos (by linarith)

theorem real_le_wrightMalecotIBD1DRatUpper {ℓ r : ℝ} {x : ℚ}
    (hℓ : 0 < ℓ) (hx0 : (0 : ℚ) ≤ x) (hx : (x : ℝ) ≤ r / ℓ) :
    wrightMalecotIBD1D ℓ r ≤ (wrightMalecotIBD1DRatUpper x : ℝ) := by
  unfold wrightMalecotIBD1D wrightMalecotIBD1DRatUpper
  push_cast
  have hmul : (x : ℝ) * ℓ ≤ r := (le_div_iff₀ hℓ).mp hx
  have hx' : (x : ℝ) ≤ r / ℓ := (le_div_iff₀ hℓ).mpr hmul
  have hx0_real : (0 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx0
  have hquad : 1 + (x : ℝ) + (x : ℝ) ^ 2 / 2 ≤ Real.exp (x : ℝ) :=
    one_add_add_half_sq_le_exp hx0_real
  have hexp_mono : Real.exp (x : ℝ) ≤ Real.exp (r / ℓ) := Real.exp_le_exp.mpr hx'
  have hden_pos : 0 < 1 + (x : ℝ) + (x : ℝ) ^ 2 / 2 := by positivity
  rw [Real.exp_neg, inv_eq_one_div]
  exact one_div_le_one_div_of_le hden_pos (hquad.trans hexp_mono)

def witnessIBD2DExceeds1D : Bool :=
  decide (wrightMalecotIBD1DRatUpper 16 * 60 < wrightMalecotIBD2DRatLower 2 (14 / 5))

theorem witness_ibd2D_gt_ibd1D_kernel : witnessIBD2DExceeds1D = true := by
  decide +kernel

private theorem log_two_le_seven_tenths : Real.log 2 ≤ 7 / 10 := by
  have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 7 / 10) 4
  simp [Finset.sum_range_succ, Nat.factorial] at hsum
  have htwo : (2 : ℝ) ≤ Real.exp (7 / 10) := by linarith
  exact (Real.log_le_iff_le_exp (by norm_num)).mpr htwo

theorem witness_ibd2D_gt_ibd1D_intermediate_real {ρ σSq κ : ℝ} (hρ : 0 < ρ) (hσ : 0 < σSq)
    (hκ : 0 < κ) (hNb : 2 ≤ neighborhoodSize2D ρ σSq) :
    60 * wrightMalecotIBD1D κ (16 * κ) < wrightMalecotIBD2D ρ σSq κ (16 * κ) := by
  have hrat_q : wrightMalecotIBD1DRatUpper 16 * 60 < wrightMalecotIBD2DRatLower 2 (14 / 5) :=
    of_decide_eq_true witness_ibd2D_gt_ibd1D_kernel
  have hrat_r : (wrightMalecotIBD1DRatUpper 16 : ℝ) * 60 <
      (wrightMalecotIBD2DRatLower 2 (14 / 5) : ℝ) := by
    exact_mod_cast hrat_q
  have h1d : wrightMalecotIBD1D κ (16 * κ) ≤ (wrightMalecotIBD1DRatUpper 16 : ℝ) := by
    refine real_le_wrightMalecotIBD1DRatUpper hκ (by norm_num) ?_
    rw [mul_div_cancel_right₀ (16 : ℝ) (ne_of_gt hκ)]
    norm_num
  have hlog16 : Real.log ((16 * κ) / κ) ≤ ((14 / 5 : ℚ) : ℝ) := by
    rw [mul_div_cancel_right₀ (16 : ℝ) (ne_of_gt hκ)]
    have h16 : (16 : ℝ) = 2 ^ 4 := by norm_num
    rw [h16, Real.log_pow]
    have hlt := log_two_le_seven_tenths
    push_cast
    linarith
  have h2d : (wrightMalecotIBD2DRatLower 2 (14 / 5) : ℝ) ≤
      wrightMalecotIBD2D ρ σSq κ (16 * κ) :=
    wrightMalecotIBD2DRatLower_le_real hρ hσ hκ (by linarith) (by norm_num)
      (by simpa using hNb) hlog16 (by norm_num)
  linarith

end WrightMalecot2D

end Rhone.Statistics.SpatialLambdaFlemingViot
