/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Traveling fitness-wave dynamics, clonal interference, and finite-population cutoff slowdown

Source: desai_fisher2007, eq. (2), (39); brunet_derrida1997, eq. (4). -/

@[expose] public section

namespace Rhone.Dynamics.FitnessWave

open Filter Finset
open scoped Topology

def meanFitness (F : Finset ℤ) (s : ℝ) (p : ℤ → ℝ) : ℝ :=
  ∑ k ∈ F, ((k : ℝ) * s) * p k

def fitnessVar (F : Finset ℤ) (s : ℝ) (p : ℤ → ℝ) : ℝ :=
  ∑ k ∈ F, ((k : ℝ) * s - meanFitness F s p) ^ 2 * p k

def fitnessClassRhs (F : Finset ℤ) (s Ub : ℝ) (p : ℤ → ℝ) (k : ℤ) : ℝ :=
  ((k : ℝ) * s - meanFitness F s p) * p k + Ub * (p (k - 1) - p k)

theorem fitnessVar_nonneg {F : Finset ℤ} {s : ℝ} {p : ℤ → ℝ}
    (hp : ∀ k ∈ F, 0 ≤ p k) : 0 ≤ fitnessVar F s p :=
  Finset.sum_nonneg fun k hk => mul_nonneg (sq_nonneg _) (hp k hk)

private theorem sum_shift_mul {F S : Finset ℤ} {f : ℤ → ℝ} {p : ℤ → ℝ}
    (hshift : ∀ k ∈ F, k + 1 ∈ S) (hsupp : ∀ k, k ∉ F → p k = 0) :
    ∑ k ∈ S, f k * p (k - 1) = ∑ k ∈ F, f (k + 1) * p k := by
  have himg : F.image (· + 1) ⊆ S := by
    intro k hk
    rcases Finset.mem_image.mp hk with ⟨m, hm, rfl⟩
    exact hshift m hm
  rw [← Finset.sum_subset himg]
  · rw [Finset.sum_image (fun a _ b _ h => by omega)]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring_nf
  · intro k _ hk
    have hkm : k - 1 ∉ F := by
      intro hmem
      apply hk
      exact Finset.mem_image.mpr ⟨k - 1, hmem, by omega⟩
    simp [hsupp (k - 1) hkm]

private theorem sum_shift_eq {F S : Finset ℤ} {p : ℤ → ℝ}
    (hshift : ∀ k ∈ F, k + 1 ∈ S) (hsupp : ∀ k, k ∉ F → p k = 0) :
    ∑ k ∈ S, p (k - 1) = ∑ k ∈ F, p k := by
  simpa using sum_shift_mul (f := fun _ => (1 : ℝ)) hshift hsupp

private theorem sum_selection_term_eq_zero {F : Finset ℤ} {s : ℝ} {p : ℤ → ℝ}
    (hmass : ∑ k ∈ F, p k = 1) :
    ∑ k ∈ F, ((k : ℝ) * s - meanFitness F s p) * p k = 0 := by
  calc
    ∑ k ∈ F, ((k : ℝ) * s - meanFitness F s p) * p k
        = ∑ k ∈ F, (((k : ℝ) * s) * p k - meanFitness F s p * p k) := by
          refine Finset.sum_congr rfl fun k _ => by ring
    _ = meanFitness F s p - meanFitness F s p * ∑ k ∈ F, p k := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum]; rfl
    _ = 0 := by rw [hmass]; ring

theorem sum_fitnessClassRhs_eq_zero {F S : Finset ℤ} {s Ub : ℝ} {p : ℤ → ℝ}
    (hFS : F ⊆ S) (hshift : ∀ k ∈ F, k + 1 ∈ S)
    (hsupp : ∀ k, k ∉ F → p k = 0) (hmass : ∑ k ∈ F, p k = 1) :
    ∑ k ∈ S, fitnessClassRhs F s Ub p k = 0 := by
  unfold fitnessClassRhs
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
  have h1 :
      ∑ k ∈ S, ((k : ℝ) * s - meanFitness F s p) * p k =
        ∑ k ∈ F, ((k : ℝ) * s - meanFitness F s p) * p k :=
    (Finset.sum_subset hFS fun k _ hk => by simp [hsupp k hk]).symm
  have h2 : ∑ k ∈ S, p k = ∑ k ∈ F, p k :=
    (Finset.sum_subset hFS fun k _ hk => hsupp k hk).symm
  rw [h1, sum_selection_term_eq_zero hmass, sum_shift_eq hshift hsupp, h2]
  ring

theorem sum_fitness_mul_fitnessClassRhs_eq_var_add_mut {F S : Finset ℤ} {s Ub : ℝ} {p : ℤ → ℝ}
    (hFS : F ⊆ S) (hshift : ∀ k ∈ F, k + 1 ∈ S)
    (hsupp : ∀ k, k ∉ F → p k = 0) (hmass : ∑ k ∈ F, p k = 1) :
    ∑ k ∈ S, ((k : ℝ) * s) * fitnessClassRhs F s Ub p k = fitnessVar F s p + Ub * s := by
  have hsplit :
      ∑ k ∈ S, ((k : ℝ) * s) * fitnessClassRhs F s Ub p k =
        (∑ k ∈ S, ((k : ℝ) * s) * (((k : ℝ) * s - meanFitness F s p) * p k)) +
          Ub * ((∑ k ∈ S, ((k : ℝ) * s) * p (k - 1)) - ∑ k ∈ S, ((k : ℝ) * s) * p k) := by
    have hterm :
        ∀ k ∈ S, ((k : ℝ) * s) * fitnessClassRhs F s Ub p k =
          ((k : ℝ) * s) * (((k : ℝ) * s - meanFitness F s p) * p k) +
            Ub * (((k : ℝ) * s) * p (k - 1) - ((k : ℝ) * s) * p k) := by
      intro k _; unfold fitnessClassRhs; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_sub_distrib]
  rw [hsplit]
  have hselS :
      ∑ k ∈ S, ((k : ℝ) * s) * (((k : ℝ) * s - meanFitness F s p) * p k) =
        ∑ k ∈ F, ((k : ℝ) * s) * (((k : ℝ) * s - meanFitness F s p) * p k) :=
    (Finset.sum_subset hFS fun k _ hk => by simp [hsupp k hk]).symm
  have hsel :
      ∑ k ∈ F, ((k : ℝ) * s) * (((k : ℝ) * s - meanFitness F s p) * p k) =
        fitnessVar F s p := by
    have hdiff :
        fitnessVar F s p =
          (∑ k ∈ F, ((k : ℝ) * s) * (((k : ℝ) * s - meanFitness F s p) * p k)) -
            meanFitness F s p * ∑ k ∈ F, ((k : ℝ) * s - meanFitness F s p) * p k := by
      unfold fitnessVar
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hdiff, sum_selection_term_eq_zero hmass]
    ring
  have hmutS : ∑ k ∈ S, ((k : ℝ) * s) * p k = ∑ k ∈ F, ((k : ℝ) * s) * p k :=
    (Finset.sum_subset hFS fun k _ hk => by simp [hsupp k hk]).symm
  have hmutShift :
      ∑ k ∈ S, ((k : ℝ) * s) * p (k - 1) = ∑ k ∈ F, (((k + 1 : ℤ) : ℝ) * s) * p k :=
    sum_shift_mul (f := fun k => (k : ℝ) * s) hshift hsupp
  have hmut :
      (∑ k ∈ F, (((k + 1 : ℤ) : ℝ) * s) * p k) - ∑ k ∈ F, ((k : ℝ) * s) * p k = s := by
    rw [← Finset.sum_sub_distrib]
    have hcongr :
        ∑ k ∈ F, ((((k + 1 : ℤ) : ℝ) * s) * p k - ((k : ℝ) * s) * p k) =
          ∑ k ∈ F, s * p k := by
      refine Finset.sum_congr rfl fun k _ => by push_cast; ring
    rw [hcongr, ← Finset.mul_sum, hmass, mul_one]
  rw [hselS, hsel, hmutShift, hmutS, hmut]

theorem totalMass_deriv_eq_zero {F S : Finset ℤ} {s Ub t : ℝ} {p : ℝ → ℤ → ℝ}
    (hFS : F ⊆ S) (hshift : ∀ k ∈ F, k + 1 ∈ S)
    (hsupp : ∀ k, k ∉ F → p t k = 0) (hmass : ∑ k ∈ F, p t k = 1)
    (hode : ∀ k ∈ S, HasDerivAt (fun τ => p τ k) (fitnessClassRhs F s Ub (p t) k) t) :
    HasDerivAt (fun τ => ∑ k ∈ S, p τ k) 0 t := by
  have hsum := HasDerivAt.fun_sum hode
  simpa [sum_fitnessClassRhs_eq_zero hFS hshift hsupp hmass] using hsum

theorem meanFitness_deriv_eq_var_add_mut {F S : Finset ℤ} {s Ub t : ℝ} {p : ℝ → ℤ → ℝ}
    (hFS : F ⊆ S) (hshift : ∀ k ∈ F, k + 1 ∈ S)
    (hsupp : ∀ k, k ∉ F → p t k = 0) (hmass : ∑ k ∈ F, p t k = 1)
    (hode : ∀ k ∈ S, HasDerivAt (fun τ => p τ k) (fitnessClassRhs F s Ub (p t) k) t) :
    HasDerivAt (fun τ => ∑ k ∈ S, ((k : ℝ) * s) * p τ k)
      (fitnessVar F s (p t) + Ub * s) t := by
  have hterm : ∀ k ∈ S,
      HasDerivAt (fun τ => ((k : ℝ) * s) * p τ k)
        (((k : ℝ) * s) * fitnessClassRhs F s Ub (p t) k) t :=
    fun k hk => (hode k hk).const_mul ((k : ℝ) * s)
  have hsum := HasDerivAt.fun_sum hterm
  simpa [sum_fitness_mul_fitnessClassRhs_eq_var_add_mut hFS hshift hsupp hmass] using hsum

theorem meanFitness_deriv_ge_mut {F : Finset ℤ} {s Ub : ℝ} {p : ℤ → ℝ}
    (hp : ∀ k ∈ F, 0 ≤ p k) : Ub * s ≤ fitnessVar F s p + Ub * s := by
  linarith [fitnessVar_nonneg (s := s) hp]

theorem travelingWave_var_eq_speed_sub_mut {F : Finset ℤ} {s Ub v : ℝ} {p : ℤ → ℝ}
    (hp : ∀ k ∈ F, 0 ≤ p k) (hv : fitnessVar F s p + Ub * s = v) :
    fitnessVar F s p = v - Ub * s ∧ Ub * s ≤ v :=
  ⟨by linarith, by linarith [fitnessVar_nonneg (s := s) hp]⟩

def discreteStepUpdate (F : Finset ℤ) (s Ub dt : ℝ) (p : ℤ → ℝ) (k : ℤ) : ℝ :=
  p k + dt * fitnessClassRhs F s Ub p k

theorem discreteStepUpdate_mass_eq_one {F S : Finset ℤ} {s Ub dt : ℝ} {p : ℤ → ℝ}
    (hFS : F ⊆ S) (hshift : ∀ k ∈ F, k + 1 ∈ S)
    (hsupp : ∀ k, k ∉ F → p k = 0) (hmass : ∑ k ∈ F, p k = 1) :
    ∑ k ∈ S, discreteStepUpdate F s Ub dt p k = 1 := by
  unfold discreteStepUpdate
  rw [Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_fitnessClassRhs_eq_zero hFS hshift hsupp hmass]
  have hmassS : ∑ k ∈ S, p k = ∑ k ∈ F, p k :=
    (Finset.sum_subset hFS fun k _ hk => hsupp k hk).symm
  rw [hmassS, hmass]
  ring

theorem discreteStepUpdate_meanFitness_increment {F S : Finset ℤ} {s Ub dt : ℝ} {p : ℤ → ℝ}
    (hFS : F ⊆ S) (hshift : ∀ k ∈ F, k + 1 ∈ S)
    (hsupp : ∀ k, k ∉ F → p k = 0) (hmass : ∑ k ∈ F, p k = 1) :
    meanFitness S s (discreteStepUpdate F s Ub dt p) - meanFitness F s p =
      dt * (fitnessVar F s p + Ub * s) := by
  have hmean :
      meanFitness S s (discreteStepUpdate F s Ub dt p) =
        meanFitness S s p + dt * ∑ k ∈ S, ((k : ℝ) * s) * fitnessClassRhs F s Ub p k := by
    unfold meanFitness discreteStepUpdate
    have hterm :
        ∀ k ∈ S, ((k : ℝ) * s) * (p k + dt * fitnessClassRhs F s Ub p k) =
          ((k : ℝ) * s) * p k + dt * (((k : ℝ) * s) * fitnessClassRhs F s Ub p k) := by
      intro k _; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hmeanS : meanFitness S s p = meanFitness F s p :=
    (Finset.sum_subset hFS fun k _ hk => by simp [hsupp k hk]).symm
  rw [hmean, hmeanS, sum_fitness_mul_fitnessClassRhs_eq_var_add_mut hFS hshift hsupp hmass]
  ring

noncomputable def desaiFisherSpeed (N s Ub : ℝ) : ℝ :=
  s ^ 2 * (2 * Real.log (N * s) - Real.log (s / Ub)) / (Real.log (s / Ub)) ^ 2

def freeRecombSpeed (N s Ub : ℝ) : ℝ :=
  2 * N * Ub * s ^ 2

noncomputable def desaiFisherLead (N s Ub : ℝ) : ℝ :=
  2 * Real.log (N * s) / Real.log (s / Ub)

theorem desaiFisherSpeed_eq_lead_formula {N s Ub : ℝ}
    (hs : 0 < s) (hUb : 0 < Ub) (hsu : Ub < s) :
    desaiFisherSpeed N s Ub = s ^ 2 * (desaiFisherLead N s Ub - 1) / Real.log (s / Ub) := by
  have hL : 0 < Real.log (s / Ub) := Real.log_pos ((one_lt_div hUb).mpr hsu)
  have hL0 : Real.log (s / Ub) ≠ 0 := hL.ne'
  unfold desaiFisherSpeed desaiFisherLead
  field_simp [hL0]

theorem desaiFisherSpeed_pos {N s Ub : ℝ}
    (hN : 0 < N) (hs : 0 < s) (hUb : 0 < Ub) (hsu : Ub < s) (hprod : 1 < N ^ 2 * s * Ub) :
    0 < desaiFisherSpeed N s Ub := by
  have hL : 0 < Real.log (s / Ub) := Real.log_pos ((one_lt_div hUb).mpr hsu)
  have hnum : 0 < 2 * Real.log (N * s) - Real.log (s / Ub) := by
    have hlog_eq :
        2 * Real.log (N * s) - Real.log (s / Ub) = Real.log (N ^ 2 * s * Ub) := by
      have h1 : 2 * Real.log (N * s) = Real.log ((N * s) ^ 2) := by
        rw [Real.log_pow]; norm_num
      have h2 : (N * s) ^ 2 / (s / Ub) = N ^ 2 * s * Ub := by
        field_simp [hs.ne', hUb.ne']
      rw [h1, ← Real.log_div (pow_ne_zero 2 (mul_pos hN hs).ne') (div_pos hs hUb).ne', h2]
    rw [hlog_eq]
    exact Real.log_pos hprod
  unfold desaiFisherSpeed
  exact div_pos (mul_pos (sq_pos_of_pos hs) hnum) (sq_pos_of_pos hL)

theorem freeRecombSpeed_pos {N s Ub : ℝ} (hN : 0 < N) (hs : 0 < s) (hUb : 0 < Ub) :
    0 < freeRecombSpeed N s Ub := by
  unfold freeRecombSpeed
  positivity

theorem desaiFisherSpeed_strictMono_N {s Ub : ℝ}
    (hs : 0 < s) (hUb : 0 < Ub) (hsu : Ub < s) :
    StrictMonoOn (fun N => desaiFisherSpeed N s Ub) (Set.Ioi 0) := by
  intro N1 hN1 N2 hN2 hlt
  have hL : 0 < Real.log (s / Ub) := Real.log_pos ((one_lt_div hUb).mpr hsu)
  have hlog : Real.log (N1 * s) < Real.log (N2 * s) :=
    Real.log_lt_log (mul_pos hN1 hs) (mul_lt_mul_of_pos_right hlt hs)
  unfold desaiFisherSpeed
  exact div_lt_div_of_pos_right
    (mul_lt_mul_of_pos_left (by linarith) (sq_pos_of_pos hs))
    (sq_pos_of_pos hL)

theorem clonal_interference_strictly_slower_than_freeRecomb {N s Ub : ℝ}
    (hs : 0 < s) (hUb : 0 < Ub) (hL : 1 ≤ Real.log (s / Ub)) (hNUb : 1 ≤ N * Ub) :
    desaiFisherSpeed N s Ub + s ^ 2 ≤ freeRecombSpeed N s Ub ∧
      desaiFisherSpeed N s Ub < freeRecombSpeed N s Ub := by
  set L : ℝ := Real.log (s / Ub)
  have hLpos : 0 < L := by linarith
  have hNUb_pos : 0 < N * Ub := by linarith
  have hlog_split : Real.log (N * s) = Real.log (N * Ub) + L := by
    have hmul : N * s = (N * Ub) * (s / Ub) := by field_simp [hUb.ne']
    rw [hmul, Real.log_mul hNUb_pos.ne' (div_pos hs hUb).ne']
  have hlog_le : Real.log (N * Ub) ≤ N * Ub - 1 := Real.log_le_sub_one_of_pos hNUb_pos
  have hnum_le : 2 * Real.log (N * s) - L ≤ (2 * (N * Ub) - 1) * L ^ 2 := by
    have hnonneg1 : 0 ≤ (2 * (N * Ub) - 2) * (L ^ 2 - 1) := by
      have h1 : 0 ≤ 2 * (N * Ub) - 2 := by linarith
      have h2 : 0 ≤ L ^ 2 - 1 := by nlinarith
      exact mul_nonneg h1 h2
    have hnonneg2 : 0 ≤ L * (L - 1) := mul_nonneg hLpos.le (by linarith)
    nlinarith [hlog_split, hlog_le, hnonneg1, hnonneg2]
  have hdiv :
      (2 * Real.log (N * s) - L) / L ^ 2 ≤ 2 * (N * Ub) - 1 :=
    (div_le_iff₀ (sq_pos_of_pos hLpos)).mpr hnum_le
  have hle : desaiFisherSpeed N s Ub + s ^ 2 ≤ freeRecombSpeed N s Ub := by
    have hmul := mul_le_mul_of_nonneg_left hdiv (sq_nonneg s)
    unfold desaiFisherSpeed freeRecombSpeed
    calc
      s ^ 2 * (2 * Real.log (N * s) - L) / L ^ 2 + s ^ 2
          = s ^ 2 * ((2 * Real.log (N * s) - L) / L ^ 2) + s ^ 2 := by ring
      _ ≤ s ^ 2 * (2 * (N * Ub) - 1) + s ^ 2 := by linarith
      _ = 2 * N * Ub * s ^ 2 := by ring
  exact ⟨hle, by nlinarith [sq_pos_of_pos hs]⟩

theorem clonal_interference_ratio_tendsto_zero {s Ub : ℝ}
    (hs : 0 < s) (hUb : 0 < Ub) (hsu : Ub < s) :
    Tendsto (fun N : ℝ => desaiFisherSpeed N s Ub / freeRecombSpeed N s Ub) atTop (nhds 0) := by
  set L : ℝ := Real.log (s / Ub)
  have hL : 0 < L := Real.log_pos ((one_lt_div hUb).mpr hsu)
  have hlogN : Tendsto (fun N : ℝ => Real.log N / N) atTop (nhds 0) := by
    have h := (isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with N _
    simp
  have hcomb :
      Tendsto (fun N : ℝ =>
        (1 / (Ub * L ^ 2)) * (Real.log N / N) +
          ((2 * Real.log s - L) / (2 * Ub * L ^ 2)) * N⁻¹) atTop (nhds 0) := by
    have h1 := hlogN.const_mul (1 / (Ub * L ^ 2))
    have h2 := tendsto_inv_atTop_zero.const_mul ((2 * Real.log s - L) / (2 * Ub * L ^ 2))
    simpa using h1.add h2
  refine hcomb.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with N hN
  unfold desaiFisherSpeed freeRecombSpeed
  rw [Real.log_mul hN.ne' hs.ne']
  change 1 / (Ub * L ^ 2) * (Real.log N / N) + (2 * Real.log s - L) / (2 * Ub * L ^ 2) * N⁻¹ =
    s ^ 2 * (2 * (Real.log N + Real.log s) - L) / L ^ 2 / (2 * N * Ub * s ^ 2)
  field_simp [hN.ne', hs.ne', hUb.ne', hL.ne']
  ring

theorem clonal_interference_eventually_lt_fraction {s Ub ε : ℝ}
    (hs : 0 < s) (hUb : 0 < Ub) (hsu : Ub < s) (hε : 0 < ε) :
    ∀ᶠ N in atTop, desaiFisherSpeed N s Ub < ε * freeRecombSpeed N s Ub := by
  have hratio :
      ∀ᶠ N in atTop, desaiFisherSpeed N s Ub / freeRecombSpeed N s Ub < ε :=
    (clonal_interference_ratio_tendsto_zero hs hUb hsu).eventually (Iio_mem_nhds hε)
  filter_upwards [hratio, eventually_gt_atTop (0 : ℝ)] with N hlt hN
  exact (div_lt_iff₀ (freeRecombSpeed_pos hN hs hUb)).mp hlt

noncomputable def brunetDerridaSpeed (c0 N : ℝ) : ℝ :=
  c0 - Real.pi ^ 2 * c0 / (2 * (Real.log N) ^ 2)

theorem brunetDerridaSpeed_lt_c0 {c0 N : ℝ} (hc : 0 < c0) (hN : 1 < N) :
    brunetDerridaSpeed c0 N < c0 := by
  have hlog : 0 < Real.log N := Real.log_pos hN
  have hpos : 0 < Real.pi ^ 2 * c0 / (2 * (Real.log N) ^ 2) := by
    have hpi : 0 < Real.pi := Real.pi_pos
    positivity
  unfold brunetDerridaSpeed
  linarith

theorem brunetDerridaSpeed_pos {c0 N : ℝ} (hc : 0 < c0) (hN : 1 < N)
    (hlog : Real.pi ^ 2 / 2 < (Real.log N) ^ 2) :
    0 < brunetDerridaSpeed c0 N := by
  have hlogpos : 0 < Real.log N := Real.log_pos hN
  have hfrac : Real.pi ^ 2 * c0 / (2 * (Real.log N) ^ 2) < c0 := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  unfold brunetDerridaSpeed
  linarith

theorem brunetDerridaSpeed_strictMono {c0 : ℝ} (hc : 0 < c0) :
    StrictMonoOn (brunetDerridaSpeed c0) (Set.Ioi 1) := by
  intro N1 hN1 N2 hN2 hlt
  have hlog1 : 0 < Real.log N1 := Real.log_pos hN1
  have hlog_lt : Real.log N1 < Real.log N2 :=
    Real.log_lt_log (lt_trans zero_lt_one hN1) hlt
  have hden : 2 * (Real.log N1) ^ 2 < 2 * (Real.log N2) ^ 2 := by nlinarith
  have hnum : 0 < Real.pi ^ 2 * c0 := mul_pos (sq_pos_of_pos Real.pi_pos) hc
  have hdiv :
      Real.pi ^ 2 * c0 / (2 * (Real.log N2) ^ 2) <
        Real.pi ^ 2 * c0 / (2 * (Real.log N1) ^ 2) :=
    div_lt_div_of_pos_left hnum (by positivity) hden
  unfold brunetDerridaSpeed
  linarith

theorem brunetDerridaSpeed_scaled_gap {c0 N : ℝ} (hN : 1 < N) :
    (Real.log N) ^ 2 * (c0 - brunetDerridaSpeed c0 N) = Real.pi ^ 2 * c0 / 2 := by
  have hlog : Real.log N ≠ 0 := (Real.log_pos hN).ne'
  unfold brunetDerridaSpeed
  field_simp [hlog]
  ring

theorem brunetDerridaSpeed_tendsto_c0 (c0 : ℝ) :
    Tendsto (brunetDerridaSpeed c0) atTop (nhds c0) := by
  have hlog2 : Tendsto (fun N : ℝ => 2 * (Real.log N) ^ 2) atTop atTop :=
    ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp Real.tendsto_log_atTop).const_mul_atTop
      zero_lt_two
  have hdiv : Tendsto (fun N : ℝ => Real.pi ^ 2 * c0 / (2 * (Real.log N) ^ 2)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hlog2
  have hsub :
      Tendsto (fun N : ℝ => c0 - Real.pi ^ 2 * c0 / (2 * (Real.log N) ^ 2)) atTop (nhds c0) := by
    simpa using (tendsto_const_nhds (x := c0)).sub hdiv
  exact hsub

theorem brunetDerridaSpeed_isBigO_inv_log_sq (c0 : ℝ) :
    (fun N : ℝ => c0 - brunetDerridaSpeed c0 N) =O[atTop]
      (fun N : ℝ => 1 / (Real.log N) ^ 2) := by
  refine Asymptotics.IsBigO.of_bound |Real.pi ^ 2 * c0 / 2| ?_
  filter_upwards with N
  have heq :
      c0 - brunetDerridaSpeed c0 N = (Real.pi ^ 2 * c0 / 2) * (1 / (Real.log N) ^ 2) := by
    unfold brunetDerridaSpeed
    ring
  rw [heq, Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]

theorem brunetDerrida_slower_than_power_law {c0 α : ℝ} (hc : 0 < c0) (hα : 0 < α) :
    Tendsto (fun N : ℝ => N ^ (-α) / (c0 - brunetDerridaSpeed c0 N)) atTop (nhds 0) := by
  have hhalf : Tendsto (fun N : ℝ => Real.log N / N ^ (α / 2)) atTop (nhds 0) :=
    (isLittleO_log_rpow_atTop (half_pos hα)).tendsto_div_nhds_zero
  have hsq : Tendsto (fun N : ℝ => (Real.log N / N ^ (α / 2)) ^ 2) atTop (nhds 0) := by
    simpa using hhalf.pow 2
  have hscaled :
      Tendsto (fun N : ℝ => (2 / (Real.pi ^ 2 * c0)) * (Real.log N / N ^ (α / 2)) ^ 2)
        atTop (nhds 0) := by
    simpa using hsq.const_mul (2 / (Real.pi ^ 2 * c0))
  refine hscaled.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with N hN
  have hNpos : 0 < N := lt_trans zero_lt_one hN
  have hlog : Real.log N ≠ 0 := (Real.log_pos hN).ne'
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hrpow : (N ^ (α / 2)) ^ 2 = N ^ α := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
    norm_num
  have hpowpos' : N ^ α ≠ 0 := (Real.rpow_pos_of_pos hNpos _).ne'
  unfold brunetDerridaSpeed
  rw [Real.rpow_neg hNpos.le, div_pow, hrpow]
  field_simp [hlog, hpi, hc.ne', hpowpos']
  ring

end Rhone.Dynamics.FitnessWave
