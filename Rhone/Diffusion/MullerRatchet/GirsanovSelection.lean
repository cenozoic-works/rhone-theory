/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Rhone.Diffusion.MullerRatchet.AudiffrenPardouxInfiniteSimplex
public import Rhone.Diffusion.MullerRatchet.AudiffrenPardouxTruncated

/-!
# Finite-dimensional Cameron–Martin–Girsanov tilt, compact Krylov selection, and Muller's ratchet

Source: audiffren_pardoux2013; etheridge_etal2007; haigh1978. -/

@[expose] public section

namespace Rhone.Diffusion.MullerRatchet.Girsanov

section DiscreteGirsanov

open MeasureTheory ProbabilityTheory InformationTheory Finset
open scoped ENNReal NNReal Real

def girsanovAction {n : ℕ} (θ : Fin n → ℝ) (dt : Fin n → ℝ≥0) : ℝ :=
  ∑ k, (θ k) ^ 2 * (dt k : ℝ)

noncomputable def girsanovLogLikelihood {n : ℕ} (θ : Fin n → ℝ) (dt : Fin n → ℝ≥0)
    (ξ : Fin n → ℝ) : ℝ :=
  ∑ k, (θ k * ξ k - (θ k) ^ 2 * (dt k : ℝ) / 2)

noncomputable def girsanovRadonNikodym {n : ℕ} (θ : Fin n → ℝ) (dt : Fin n → ℝ≥0)
    (ξ : Fin n → ℝ) : ℝ :=
  Real.exp (girsanovLogLikelihood θ dt ξ)

noncomputable def girsanovBaseMeasure {n : ℕ} (dt : Fin n → ℝ≥0) : Measure (Fin n → ℝ) :=
  Measure.pi (fun k => ProbabilityTheory.gaussianReal 0 (dt k))

noncomputable def girsanovShiftedMeasure {n : ℕ} (θ : Fin n → ℝ) (dt : Fin n → ℝ≥0) :
    Measure (Fin n → ℝ) :=
  Measure.pi (fun k => ProbabilityTheory.gaussianReal (θ k * (dt k : ℝ)) (dt k))

instance instIsProbabilityMeasureGirsanovBase {n : ℕ} (dt : Fin n → ℝ≥0) :
    IsProbabilityMeasure (girsanovBaseMeasure dt) := by
  unfold girsanovBaseMeasure
  infer_instance

instance instIsProbabilityMeasureGirsanovShifted {n : ℕ} (θ : Fin n → ℝ) (dt : Fin n → ℝ≥0) :
    IsProbabilityMeasure (girsanovShiftedMeasure θ dt) := by
  unfold girsanovShiftedMeasure
  infer_instance

theorem girsanovAction_nonneg {n : ℕ} (θ : Fin n → ℝ) (dt : Fin n → ℝ≥0) :
    0 ≤ girsanovAction θ dt :=
  Finset.sum_nonneg fun k _ => mul_nonneg (sq_nonneg _) (dt k).coe_nonneg

theorem girsanovRadonNikodym_pos {n : ℕ} (θ : Fin n → ℝ) (dt : Fin n → ℝ≥0) (ξ : Fin n → ℝ) :
    0 < girsanovRadonNikodym θ dt ξ :=
  Real.exp_pos _

theorem girsanovRadonNikodym_nonneg {n : ℕ} (θ : Fin n → ℝ) (dt : Fin n → ℝ≥0) (ξ : Fin n → ℝ) :
    0 ≤ girsanovRadonNikodym θ dt ξ :=
  (girsanovRadonNikodym_pos θ dt ξ).le

theorem girsanovRadonNikodym_eq_prod {n : ℕ} (θ : Fin n → ℝ) (dt : Fin n → ℝ≥0) (ξ : Fin n → ℝ) :
    girsanovRadonNikodym θ dt ξ =
      ∏ k, Real.exp (θ k * ξ k - (θ k) ^ 2 * (dt k : ℝ) / 2) := by
  unfold girsanovRadonNikodym girsanovLogLikelihood
  rw [Real.exp_sum]

@[fun_prop]
theorem measurable_girsanovLogLikelihood {n : ℕ} (θ : Fin n → ℝ) (dt : Fin n → ℝ≥0) :
    Measurable (girsanovLogLikelihood θ dt) := by
  unfold girsanovLogLikelihood
  fun_prop

@[fun_prop]
theorem measurable_girsanovRadonNikodym {n : ℕ} (θ : Fin n → ℝ) (dt : Fin n → ℝ≥0) :
    Measurable (girsanovRadonNikodym θ dt) := by
  unfold girsanovRadonNikodym
  fun_prop

theorem gaussianReal_withDensity_tilt (a : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    (ProbabilityTheory.gaussianReal 0 v).withDensity
        (fun x => ENNReal.ofReal (Real.exp (a * x - a ^ 2 * (v : ℝ) / 2))) =
      ProbabilityTheory.gaussianReal (a * (v : ℝ)) v := by
  rw [gaussianReal_of_var_ne_zero 0 hv, gaussianReal_of_var_ne_zero (a * (v : ℝ)) hv]
  rw [← withDensity_mul volume (measurable_gaussianPDF 0 v) (by fun_prop)]
  congr 1
  ext x
  simp only [Pi.mul_apply, gaussianPDF]
  rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 v x)]
  congr 1
  unfold gaussianPDFReal
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  have hv' : (v : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hv
  field_simp
  ring

private lemma integrable_exp_tilt_gaussianReal (a : ℝ) (v : ℝ≥0) :
    Integrable (fun x => Real.exp (a * x - a ^ 2 * (v : ℝ) / 2))
      (ProbabilityTheory.gaussianReal 0 v) := by
  have h : (fun x => Real.exp (a * x - a ^ 2 * (v : ℝ) / 2)) =
      fun x => Real.exp (-(a ^ 2 * (v : ℝ) / 2)) * Real.exp (a * x) := by
    ext x
    rw [← Real.exp_add]
    ring_nf
  rw [h]
  exact (integrable_exp_mul_gaussianReal a).const_mul _

theorem integrable_girsanovRadonNikodym {n : ℕ} (θ : Fin n → ℝ) (dt : Fin n → ℝ≥0) :
    Integrable (girsanovRadonNikodym θ dt) (girsanovBaseMeasure dt) := by
  have h : girsanovRadonNikodym θ dt =
      fun ξ => ∏ k, Real.exp (θ k * ξ k - (θ k) ^ 2 * (dt k : ℝ) / 2) := by
    ext ξ
    exact girsanovRadonNikodym_eq_prod θ dt ξ
  rw [h]
  exact Integrable.fin_nat_prod fun k => integrable_exp_tilt_gaussianReal (θ k) (dt k)

private lemma indicator_univ_pi_prod {n : ℕ} (s : Fin n → Set ℝ) (f : Fin n → ℝ → ℝ)
    (ξ : Fin n → ℝ) :
    (Set.univ.pi s).indicator (fun η => ∏ k, f k (η k)) ξ =
      ∏ k, (s k).indicator (f k) (ξ k) := by
  by_cases hξ : ξ ∈ Set.univ.pi s
  · rw [Set.indicator_of_mem hξ]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [Set.indicator_of_mem (hξ k (Set.mem_univ k))]
  · rw [Set.indicator_of_notMem hξ]
    simp only [Set.mem_univ_pi, not_forall] at hξ
    rcases hξ with ⟨k, hk⟩
    symm
    refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
    rw [Set.indicator_of_notMem hk]

theorem girsanov_withDensity_eq_shiftedMeasure {n : ℕ} (θ : Fin n → ℝ) (dt : Fin n → ℝ≥0)
    (hdt : ∀ k, dt k ≠ 0) :
    (girsanovBaseMeasure dt).withDensity
        (fun ξ => ENNReal.ofReal (girsanovRadonNikodym θ dt ξ)) =
      girsanovShiftedMeasure θ dt := by
  symm
  unfold girsanovShiftedMeasure
  refine Measure.pi_eq fun s hs => ?_
  have hpi_meas : MeasurableSet (Set.univ.pi s) := MeasurableSet.univ_pi fun k => hs k
  rw [withDensity_apply _ hpi_meas, ← lintegral_indicator hpi_meas]
  let f : Fin n → ℝ → ℝ := fun k x => Real.exp (θ k * x - (θ k) ^ 2 * (dt k : ℝ) / 2)
  have hf_nonneg : ∀ k x, 0 ≤ f k x := fun k x => (Real.exp_pos _).le
  have hg_int : ∀ k, Integrable ((s k).indicator (f k)) (ProbabilityTheory.gaussianReal 0 (dt k)) :=
    fun k => (integrable_exp_tilt_gaussianReal (θ k) (dt k)).indicator (hs k)
  have hg_nonneg : ∀ k x, 0 ≤ (s k).indicator (f k) x := fun k x =>
    Set.indicator_nonneg (fun y _ => hf_nonneg k y) x
  have h_eq : (Set.univ.pi s).indicator (fun ξ => ENNReal.ofReal (girsanovRadonNikodym θ dt ξ)) =
      fun ξ => ENNReal.ofReal (∏ k, (s k).indicator (f k) (ξ k)) := by
    ext ξ
    rw [← indicator_univ_pi_prod s f ξ]
    by_cases hξ : ξ ∈ Set.univ.pi s
    · simp [hξ, girsanovRadonNikodym_eq_prod, f]
    · simp [hξ]
  rw [h_eq]
  have hprod_int : Integrable (fun ξ : Fin n → ℝ => ∏ k, (s k).indicator (f k) (ξ k))
      (girsanovBaseMeasure dt) :=
    Integrable.fin_nat_prod hg_int
  have hprod_nonneg : 0 ≤ᵐ[girsanovBaseMeasure dt]
      fun ξ : Fin n → ℝ => ∏ k, (s k).indicator (f k) (ξ k) :=
    ae_of_all _ fun ξ => Finset.prod_nonneg fun k _ => hg_nonneg k (ξ k)
  rw [← ofReal_integral_eq_lintegral_ofReal hprod_int hprod_nonneg]
  unfold girsanovBaseMeasure
  rw [integral_fin_nat_prod_eq_prod]
  rw [ENNReal.ofReal_prod_of_nonneg fun k _ => integral_nonneg (hg_nonneg k)]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [ofReal_integral_eq_lintegral_ofReal (hg_int k) (ae_of_all _ (hg_nonneg k))]
  have hk_ind : (fun x => ENNReal.ofReal ((s k).indicator (f k) x)) =
      (s k).indicator (fun x => ENNReal.ofReal (f k x)) := by
    ext x
    by_cases hx : x ∈ s k <;> simp [hx]
  rw [hk_ind, lintegral_indicator (hs k), ← withDensity_apply _ (hs k)]
  rw [gaussianReal_withDensity_tilt (θ k) (hdt k)]

theorem girsanov_integral_shifted {n : ℕ} (θ : Fin n → ℝ) (dt : Fin n → ℝ≥0)
    (hdt : ∀ k, dt k ≠ 0) (F : (Fin n → ℝ) → ℝ) :
    ∫ ξ, F ξ ∂(girsanovShiftedMeasure θ dt) =
      ∫ ξ, girsanovRadonNikodym θ dt ξ * F ξ ∂(girsanovBaseMeasure dt) := by
  rw [← girsanov_withDensity_eq_shiftedMeasure θ dt hdt]
  rw [integral_withDensity_eq_integral_toReal_smul
    (measurable_girsanovRadonNikodym θ dt).ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (girsanovRadonNikodym_nonneg θ dt ξ), smul_eq_mul]

theorem girsanov_expectation_eq_one {n : ℕ} (θ : Fin n → ℝ) (dt : Fin n → ℝ≥0)
    (hdt : ∀ k, dt k ≠ 0) :
    ∫ ξ, girsanovRadonNikodym θ dt ξ ∂(girsanovBaseMeasure dt) = 1 := by
  have h := girsanov_integral_shifted θ dt hdt (fun _ => (1 : ℝ))
  simp only [integral_const, probReal_univ, one_smul, mul_one] at h
  exact h.symm

private lemma measurePreserving_prefix {m n : ℕ} (hm : m ≤ n)
    (μ : Fin n → Measure ℝ) [∀ k, IsProbabilityMeasure (μ k)] :
    MeasurePreserving (fun (ξ : Fin n → ℝ) (j : Fin m) => ξ (Fin.castLE hm j))
      (Measure.pi μ) (Measure.pi (fun j : Fin m => μ (Fin.castLE hm j))) := by
  refine ⟨by fun_prop, ?_⟩
  symm
  refine Measure.pi_eq fun s hs => ?_
  have hpi_meas : MeasurableSet (Set.univ.pi s) := MeasurableSet.univ_pi hs
  rw [Measure.map_apply (by fun_prop) hpi_meas]
  let t : Fin n → Set ℝ := fun k => if h : k.1 < m then s ⟨k.1, h⟩ else Set.univ
  have hpre : (fun (ξ : Fin n → ℝ) (j : Fin m) => ξ (Fin.castLE hm j)) ⁻¹' Set.univ.pi s =
      Set.univ.pi t := by
    ext ξ
    simp only [Set.mem_preimage, Set.mem_univ_pi, t]
    constructor
    · intro hξ k
      by_cases hk : k.1 < m
      · simp only [dite_eq_left hk]
        exact hξ ⟨k.1, hk⟩
      · simp [dite_eq_right hk]
    · intro hξ j
      have hjk := hξ (Fin.castLE hm j)
      simpa [j.isLt] using hjk
  rw [hpre, Measure.pi_pi]
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun k : Fin n => k.1 < m)]
  have htail : ∏ k ∈ Finset.univ.filter (fun k : Fin n => ¬ k.1 < m), μ k (t k) = 1 := by
    refine Finset.prod_eq_one fun k hk => ?_
    have hnot : ¬ k.1 < m := (Finset.mem_filter.mp hk).2
    simp [t, hnot]
  rw [htail, mul_one]
  refine Finset.prod_bij (fun k hk => ⟨k.1, (Finset.mem_filter.mp hk).2⟩) ?_ ?_ ?_ ?_
  · intro _ _
    exact Finset.mem_univ _
  · intro a _ b _ hab
    exact Fin.ext (congrArg (Fin.val : Fin m → ℕ) hab)
  · intro j _
    refine ⟨Fin.castLE hm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, ?_⟩
    exact Fin.ext rfl
  · intro k hk
    have hlt : k.1 < m := (Finset.mem_filter.mp hk).2
    simp [t, hlt]

theorem girsanov_prefix_martingale {m n : ℕ} (hm : m ≤ n)
    (θ : Fin n → ℝ) (dt : Fin n → ℝ≥0) (hdt : ∀ k, dt k ≠ 0)
    {g : (Fin m → ℝ) → ℝ} (hg : Measurable g) :
    ∫ ξ, girsanovRadonNikodym θ dt ξ * g (fun j : Fin m => ξ (Fin.castLE hm j))
        ∂(girsanovBaseMeasure dt) =
      ∫ ξ, girsanovRadonNikodym (fun j : Fin m => θ (Fin.castLE hm j))
          (fun j : Fin m => dt (Fin.castLE hm j)) (fun j : Fin m => ξ (Fin.castLE hm j)) *
          g (fun j : Fin m => ξ (Fin.castLE hm j))
        ∂(girsanovBaseMeasure dt) := by
  let proj : (Fin n → ℝ) → (Fin m → ℝ) := fun ξ j => ξ (Fin.castLE hm j)
  let θ' : Fin m → ℝ := fun j => θ (Fin.castLE hm j)
  let dt' : Fin m → ℝ≥0 := fun j => dt (Fin.castLE hm j)
  have hdt' : ∀ j, dt' j ≠ 0 := fun j => hdt (Fin.castLE hm j)
  have hmp_shift : MeasurePreserving proj (girsanovShiftedMeasure θ dt)
      (girsanovShiftedMeasure θ' dt') :=
    measurePreserving_prefix hm (fun k => ProbabilityTheory.gaussianReal (θ k * (dt k : ℝ)) (dt k))
  have hmp_base : MeasurePreserving proj (girsanovBaseMeasure dt) (girsanovBaseMeasure dt') :=
    measurePreserving_prefix hm (fun k => ProbabilityTheory.gaussianReal 0 (dt k))
  have h1 : ∫ ξ, girsanovRadonNikodym θ dt ξ * g (proj ξ) ∂(girsanovBaseMeasure dt) =
      ∫ ξ, g (proj ξ) ∂(girsanovShiftedMeasure θ dt) :=
    (girsanov_integral_shifted θ dt hdt (fun ξ => g (proj ξ))).symm
  have h2 : ∫ ξ, g (proj ξ) ∂(girsanovShiftedMeasure θ dt) =
      ∫ η, g η ∂(girsanovShiftedMeasure θ' dt') := by
    rw [← hmp_shift.map_eq, integral_map (by fun_prop) hg.aestronglyMeasurable]
  have h3 : ∫ η, g η ∂(girsanovShiftedMeasure θ' dt') =
      ∫ η, girsanovRadonNikodym θ' dt' η * g η ∂(girsanovBaseMeasure dt') :=
    girsanov_integral_shifted θ' dt' hdt' g
  have h4 : ∫ η, girsanovRadonNikodym θ' dt' η * g η ∂(girsanovBaseMeasure dt') =
      ∫ ξ, girsanovRadonNikodym θ' dt' (proj ξ) * g (proj ξ) ∂(girsanovBaseMeasure dt) := by
    have hfg : Measurable (fun η => girsanovRadonNikodym θ' dt' η * g η) :=
      (measurable_girsanovRadonNikodym θ' dt').mul hg
    rw [← hmp_base.map_eq, integral_map (by fun_prop) hfg.aestronglyMeasurable]
  exact h1.trans (h2.trans (h3.trans h4))

theorem girsanov_drift_shift_expectation {n : ℕ} (θ : Fin n → ℝ) (dt : Fin n → ℝ≥0)
    (hdt : ∀ k, dt k ≠ 0) (k : Fin n) :
    ∫ ξ, ξ k * girsanovRadonNikodym θ dt ξ ∂(girsanovBaseMeasure dt) = θ k * (dt k : ℝ) := by
  have hcomm : (fun ξ : Fin n → ℝ => ξ k * girsanovRadonNikodym θ dt ξ) =
      fun ξ => girsanovRadonNikodym θ dt ξ * ξ k := by
    ext ξ
    ring
  rw [hcomm, ← girsanov_integral_shifted θ dt hdt (fun ξ => ξ k)]
  have hmp : MeasurePreserving (Function.eval k) (girsanovShiftedMeasure θ dt)
      (ProbabilityTheory.gaussianReal (θ k * (dt k : ℝ)) (dt k)) :=
    measurePreserving_eval (fun j => ProbabilityTheory.gaussianReal (θ j * (dt j : ℝ)) (dt j)) k
  have hmap : ∫ ξ, ξ k ∂(girsanovShiftedMeasure θ dt) =
      ∫ x, x ∂(ProbabilityTheory.gaussianReal (θ k * (dt k : ℝ)) (dt k)) := by
    rw [← hmp.map_eq, integral_map (measurable_pi_apply k).aemeasurable (by fun_prop)]
  rw [hmap, integral_id_gaussianReal]

private lemma integrable_coord_girsanovShifted {n : ℕ} (θ : Fin n → ℝ) (dt : Fin n → ℝ≥0)
    (k : Fin n) :
    Integrable (fun ξ : Fin n → ℝ => ξ k) (girsanovShiftedMeasure θ dt) := by
  have hid : Integrable (fun x : ℝ => x)
      (ProbabilityTheory.gaussianReal (θ k * (dt k : ℝ)) (dt k)) :=
    memLp_one_iff_integrable.mp (memLp_id_gaussianReal 1)
  unfold girsanovShiftedMeasure
  exact integrable_comp_eval
    (μ := fun j => ProbabilityTheory.gaussianReal (θ j * (dt j : ℝ)) (dt j)) (i := k) hid

private lemma integrable_girsanovLogLikelihood_shifted {n : ℕ} (θ : Fin n → ℝ) (dt : Fin n → ℝ≥0) :
    Integrable (girsanovLogLikelihood θ dt) (girsanovShiftedMeasure θ dt) := by
  unfold girsanovLogLikelihood
  refine integrable_finsetSum Finset.univ fun k _ => ?_
  exact ((integrable_coord_girsanovShifted θ dt k).const_mul (θ k)).sub (integrable_const _)

theorem girsanov_integral_logLikelihood_shifted {n : ℕ} (θ : Fin n → ℝ) (dt : Fin n → ℝ≥0) :
    ∫ ξ, girsanovLogLikelihood θ dt ξ ∂(girsanovShiftedMeasure θ dt) =
      girsanovAction θ dt / 2 := by
  unfold girsanovLogLikelihood
  have hint_term : ∀ k ∈ (Finset.univ : Finset (Fin n)),
      Integrable (fun ξ => θ k * ξ k - (θ k) ^ 2 * (dt k : ℝ) / 2)
        (girsanovShiftedMeasure θ dt) :=
    fun k _ => ((integrable_coord_girsanovShifted θ dt k).const_mul (θ k)).sub (integrable_const _)
  rw [integral_finsetSum Finset.univ hint_term]
  have hterm : ∀ k : Fin n,
      ∫ ξ, (θ k * ξ k - (θ k) ^ 2 * (dt k : ℝ) / 2) ∂(girsanovShiftedMeasure θ dt) =
        (θ k) ^ 2 * (dt k : ℝ) / 2 := by
    intro k
    rw [integral_sub ((integrable_coord_girsanovShifted θ dt k).const_mul (θ k))
      (integrable_const _)]
    rw [integral_const_mul, integral_const, probReal_univ, one_smul]
    have hmp : MeasurePreserving (Function.eval k) (girsanovShiftedMeasure θ dt)
        (ProbabilityTheory.gaussianReal (θ k * (dt k : ℝ)) (dt k)) :=
      measurePreserving_eval (fun j => ProbabilityTheory.gaussianReal (θ j * (dt j : ℝ)) (dt j)) k
    have hcoord : ∫ ξ, ξ k ∂(girsanovShiftedMeasure θ dt) =
        ∫ x, x ∂(ProbabilityTheory.gaussianReal (θ k * (dt k : ℝ)) (dt k)) := by
      rw [← hmp.map_eq, integral_map (measurable_pi_apply k).aemeasurable (by fun_prop)]
    rw [hcoord, integral_id_gaussianReal]
    ring
  simp_rw [hterm]
  rw [← Finset.sum_div]
  rfl

theorem girsanov_kl_eq_half_action {n : ℕ} (θ : Fin n → ℝ) (dt : Fin n → ℝ≥0)
    (hdt : ∀ k, dt k ≠ 0) :
    ∫ ξ, Real.log (girsanovRadonNikodym θ dt ξ) * girsanovRadonNikodym θ dt ξ
        ∂(girsanovBaseMeasure dt) =
      girsanovAction θ dt / 2 := by
  have hfun : (fun ξ => Real.log (girsanovRadonNikodym θ dt ξ) * girsanovRadonNikodym θ dt ξ) =
      fun ξ => girsanovRadonNikodym θ dt ξ * girsanovLogLikelihood θ dt ξ := by
    ext ξ
    unfold girsanovRadonNikodym
    rw [Real.log_exp, mul_comm]
  rw [hfun, ← girsanov_integral_shifted θ dt hdt (girsanovLogLikelihood θ dt)]
  exact girsanov_integral_logLikelihood_shifted θ dt

theorem girsanov_klDiv_eq_half_action {n : ℕ} (θ : Fin n → ℝ) (dt : Fin n → ℝ≥0)
    (hdt : ∀ k, dt k ≠ 0) :
    InformationTheory.klDiv (girsanovShiftedMeasure θ dt) (girsanovBaseMeasure dt) =
      ENNReal.ofReal (girsanovAction θ dt / 2) := by
  have hdens := girsanov_withDensity_eq_shiftedMeasure θ dt hdt
  have hac : girsanovShiftedMeasure θ dt ≪ girsanovBaseMeasure dt := by
    rw [← hdens]
    exact withDensity_absolutelyContinuous _ _
  have hrn : (girsanovShiftedMeasure θ dt).rnDeriv (girsanovBaseMeasure dt) =ᵐ[
      girsanovBaseMeasure dt] fun ξ => ENNReal.ofReal (girsanovRadonNikodym θ dt ξ) := by
    rw [← hdens]
    exact Measure.rnDeriv_withDensity (girsanovBaseMeasure dt)
      (measurable_girsanovRadonNikodym θ dt).ennreal_ofReal
  have hllr : llr (girsanovShiftedMeasure θ dt) (girsanovBaseMeasure dt) =ᵐ[
      girsanovShiftedMeasure θ dt] girsanovLogLikelihood θ dt := by
    filter_upwards [hac hrn] with ξ hξ
    simp only [llr, hξ]
    rw [ENNReal.toReal_ofReal (girsanovRadonNikodym_nonneg θ dt ξ), girsanovRadonNikodym,
      Real.log_exp]
  have hint : Integrable (llr (girsanovShiftedMeasure θ dt) (girsanovBaseMeasure dt))
      (girsanovShiftedMeasure θ dt) :=
    (integrable_girsanovLogLikelihood_shifted θ dt).congr hllr.symm
  rw [klDiv_of_ac_of_integrable hac hint]
  rw [integral_congr_ae hllr, girsanov_integral_logLikelihood_shifted]
  simp only [probReal_univ, add_sub_cancel_right]

theorem three_sq_sub_one_le_klFun {r : ℝ} (hr : 0 ≤ r) :
    3 * (r - 1) ^ 2 ≤ (2 * r + 4) * (r * Real.log r - r + 1) := by
  rcases eq_or_lt_of_le hr with rfl | hrpos
  · norm_num
  let f : ℝ → ℝ := fun x => (2 * x + 4) * (x * Real.log x - x + 1) - 3 * (x - 1) ^ 2
  let f' : ℝ → ℝ := fun x => 4 * (x + 1) * Real.log x - 8 * (x - 1)
  have hf_deriv : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt f (f' x) x := by
    intro x hx
    have hxne : x ≠ 0 := ne_of_gt hx
    have hlog : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hxne
    have h1 : HasDerivAt (fun t => t * Real.log t - t + 1) (Real.log x) x := by
      have hmul := (hasDerivAt_id' x).fun_mul hlog
      have hsub := hmul.fun_sub (hasDerivAt_id' x)
      have hadd := hsub.fun_add (hasDerivAt_const x (1 : ℝ))
      convert hadd using 1
      field_simp [hxne]
      ring
    have h2 : HasDerivAt (fun t => 2 * t + 4) 2 x := by
      have hmul := (hasDerivAt_id' x).const_mul (2 : ℝ)
      have hadd := hmul.fun_add (hasDerivAt_const x (4 : ℝ))
      convert hadd using 1
      ring
    have h3 : HasDerivAt (fun t => 3 * (t - 1) ^ 2) (6 * (x - 1)) x := by
      have hsq := ((hasDerivAt_id' x).fun_sub (hasDerivAt_const x (1 : ℝ))).fun_pow 2
      have hmul := hsq.const_mul (3 : ℝ)
      convert hmul using 1
      ring
    convert (h2.fun_mul h1).fun_sub h3 using 1
    simp only [f']
    ring
  have hf'_deriv : ∀ x ∈ Set.Ioi (0 : ℝ),
      HasDerivAt f' (4 * (Real.log x + x⁻¹ - 1)) x := by
    intro x hx
    have hxne : x ≠ 0 := ne_of_gt hx
    have hlog : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hxne
    have h1 : HasDerivAt (fun t => 4 * (t + 1)) 4 x := by
      have hadd := (hasDerivAt_id' x).fun_add (hasDerivAt_const x (1 : ℝ))
      have hmul := hadd.const_mul (4 : ℝ)
      convert hmul using 1
      ring
    have h2 : HasDerivAt (fun t => 8 * (t - 1)) 8 x := by
      have hsub := (hasDerivAt_id' x).fun_sub (hasDerivAt_const x (1 : ℝ))
      have hmul := hsub.const_mul (8 : ℝ)
      convert hmul using 1
      ring
    convert (h1.fun_mul hlog).fun_sub h2 using 1
    field_simp [hxne]
    ring
  have hf'_mono : MonotoneOn f' (Set.Ioi 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioi 0) ?_ ?_ ?_
    · exact fun x hx => (hf'_deriv x hx).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ioi] at hx
      exact (hf'_deriv x hx).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ioi] at hx
      rw [(hf'_deriv x hx).deriv]
      have hinv : Real.log x⁻¹ ≤ x⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hx)
      rw [Real.log_inv] at hinv
      linarith
  have hf'_one : f' 1 = 0 := by
    simp [f']
  have hf_one : f 1 = 0 := by
    simp [f]
  have hf_nonneg : 0 ≤ f r := by
    rcases le_total 1 r with h1r | hr1
    · have hf_mono : MonotoneOn f (Set.Ici 1) := by
        refine monotoneOn_of_deriv_nonneg (convex_Ici 1) ?_ ?_ ?_
        · exact fun x hx =>
            (hf_deriv x (lt_of_lt_of_le zero_lt_one hx)).continuousAt.continuousWithinAt
        · intro x hx
          rw [interior_Ici] at hx
          exact (hf_deriv x (lt_trans zero_lt_one hx)).differentiableAt.differentiableWithinAt
        · intro x hx
          rw [interior_Ici] at hx
          have hxpos : (0 : ℝ) < x := lt_trans zero_lt_one hx
          rw [(hf_deriv x hxpos).deriv, ← hf'_one]
          exact hf'_mono zero_lt_one hxpos (le_of_lt hx)
      rw [← hf_one]
      exact hf_mono (Set.mem_Ici.mpr le_rfl) h1r h1r
    · have hf_anti : AntitoneOn f (Set.Ioc 0 1) := by
        refine antitoneOn_of_deriv_nonpos (convex_Ioc 0 1) ?_ ?_ ?_
        · exact fun x hx => (hf_deriv x hx.1).continuousAt.continuousWithinAt
        · intro x hx
          rw [interior_Ioc] at hx
          exact (hf_deriv x hx.1).differentiableAt.differentiableWithinAt
        · intro x hx
          rw [interior_Ioc] at hx
          rw [(hf_deriv x hx.1).deriv, ← hf'_one]
          exact hf'_mono hx.1 zero_lt_one (le_of_lt hx.2)
      rw [← hf_one]
      exact hf_anti ⟨hrpos, hr1⟩ ⟨zero_lt_one, le_rfl⟩ hr1
  dsimp only [f] at hf_nonneg
  linarith

theorem girsanov_l1_le_sqrt_action {n : ℕ} (θ : Fin n → ℝ) (dt : Fin n → ℝ≥0)
    (hdt : ∀ k, dt k ≠ 0) :
    (1 / 2 : ℝ) * ∫ ξ, |girsanovRadonNikodym θ dt ξ - 1| ∂(girsanovBaseMeasure dt) ≤
      Real.sqrt (girsanovAction θ dt / 4) := by
  let P := girsanovBaseMeasure dt
  let Z : (Fin n → ℝ) → ℝ := girsanovRadonNikodym θ dt
  have hZ_int : Integrable Z P := integrable_girsanovRadonNikodym θ dt
  have hZ_one : ∫ ξ, Z ξ ∂P = 1 := girsanov_expectation_eq_one θ dt hdt
  have hZ_log_int : Integrable (fun ξ => Real.log (Z ξ) * Z ξ) P := by
    have hdens := girsanov_withDensity_eq_shiftedMeasure θ dt hdt
    have hL_int : Integrable (girsanovLogLikelihood θ dt)
        (P.withDensity (fun ξ => ENNReal.ofReal (Z ξ))) := by
      rw [hdens]
      exact integrable_girsanovLogLikelihood_shifted θ dt
    rw [integrable_withDensity_iff (measurable_girsanovRadonNikodym θ dt).ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at hL_int
    refine hL_int.congr (ae_of_all _ fun ξ => ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (girsanovRadonNikodym_nonneg θ dt ξ)]
    simp [Z, girsanovRadonNikodym]
  have hZ_log_int' : Integrable (fun ξ => Z ξ * Real.log (Z ξ)) P :=
    hZ_log_int.congr (ae_of_all _ fun ξ => mul_comm _ _)
  have hkl_int : Integrable (fun ξ => Z ξ * Real.log (Z ξ) - Z ξ + 1) P :=
    (hZ_log_int'.sub hZ_int).add (integrable_const 1)
  let A : (Fin n → ℝ) → ℝ := fun ξ => |Z ξ - 1| / Real.sqrt (2 * Z ξ + 4)
  let B : (Fin n → ℝ) → ℝ := fun ξ => Real.sqrt (2 * Z ξ + 4)
  have hden_pos : ∀ ξ, 0 < 2 * Z ξ + 4 := fun ξ => by
    have := girsanovRadonNikodym_pos θ dt ξ
    linarith
  have hA2_le : ∀ ξ, A ξ ^ 2 ≤ (1 / 3 : ℝ) * (Z ξ * Real.log (Z ξ) - Z ξ + 1) := by
    intro ξ
    have hdp := hden_pos ξ
    have hsq : A ξ ^ 2 = (Z ξ - 1) ^ 2 / (2 * Z ξ + 4) := by
      dsimp only [A]
      rw [div_pow, sq_abs, Real.sq_sqrt hdp.le]
    rw [hsq]
    have hkl := three_sq_sub_one_le_klFun (girsanovRadonNikodym_nonneg θ dt ξ)
    rw [div_le_iff₀ hdp]
    linarith
  have hA2_int : Integrable (fun ξ => A ξ ^ 2) P := by
    refine Integrable.mono' (hkl_int.const_mul (1 / 3 : ℝ)) ?_ (ae_of_all _ fun ξ => ?_)
    · have hmeas : Measurable (fun ξ => A ξ ^ 2) := by
        dsimp only [A]
        fun_prop
      exact hmeas.aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact hA2_le ξ
  have hAB_eq : (fun ξ => A ξ * B ξ) = fun ξ => |Z ξ - 1| := by
    ext ξ
    dsimp only [A, B]
    have hsq_pos : 0 < Real.sqrt (2 * Z ξ + 4) := Real.sqrt_pos.mpr (hden_pos ξ)
    exact div_mul_cancel₀ _ hsq_pos.ne'
  have hAB_int : Integrable (fun ξ => A ξ * B ξ) P := by
    rw [hAB_eq]
    exact (hZ_int.sub (integrable_const 1)).abs
  have hB2_eq : (fun ξ => B ξ ^ 2) = fun ξ => 2 * Z ξ + 4 := by
    ext ξ
    dsimp only [B]
    exact Real.sq_sqrt (hden_pos ξ).le
  have hB2_int : Integrable (fun ξ => B ξ ^ 2) P := by
    rw [hB2_eq]
    exact (hZ_int.const_mul 2).add (integrable_const 4)
  have hB2_integral : ∫ ξ, B ξ ^ 2 ∂P = 6 := by
    rw [hB2_eq, integral_add (hZ_int.const_mul 2) (integrable_const 4),
      integral_const_mul, hZ_one, integral_const, probReal_univ, one_smul]
    norm_num
  have hA2_integral_le : ∫ ξ, A ξ ^ 2 ∂P ≤ girsanovAction θ dt / 6 := by
    have hmono := integral_mono hA2_int (hkl_int.const_mul (1 / 3 : ℝ)) hA2_le
    rw [integral_const_mul] at hmono
    have hkl_val : ∫ ξ, (Z ξ * Real.log (Z ξ) - Z ξ + 1) ∂P = girsanovAction θ dt / 2 := by
      have hcomm : (fun ξ => Z ξ * Real.log (Z ξ)) = fun ξ => Real.log (Z ξ) * Z ξ := by
        ext ξ
        ring
      have hsub_int : Integrable (fun ξ => Z ξ * Real.log (Z ξ) - Z ξ) P :=
        hZ_log_int'.sub hZ_int
      rw [integral_add hsub_int (integrable_const 1),
        integral_sub hZ_log_int' hZ_int, hcomm, girsanov_kl_eq_half_action θ dt hdt, hZ_one,
        integral_const, probReal_univ, one_smul]
      ring
    rw [hkl_val] at hmono
    linarith
  let I₁ : ℝ := ∫ ξ, |Z ξ - 1| ∂P
  have hI₁_nonneg : 0 ≤ I₁ := integral_nonneg fun _ => abs_nonneg _
  let t : ℝ := I₁ / 6
  have hquad_nonneg : 0 ≤ ∫ ξ, (A ξ - t * B ξ) ^ 2 ∂P :=
    integral_nonneg fun _ => sq_nonneg _
  have hquad_expand : (fun ξ => (A ξ - t * B ξ) ^ 2) =
      fun ξ => A ξ ^ 2 - (2 * t) * (A ξ * B ξ) + t ^ 2 * B ξ ^ 2 := by
    ext ξ
    ring
  rw [hquad_expand] at hquad_nonneg
  have hsub_quad : Integrable (fun ξ => A ξ ^ 2 - (2 * t) * (A ξ * B ξ)) P :=
    hA2_int.sub (hAB_int.const_mul (2 * t))
  rw [integral_add hsub_quad (hB2_int.const_mul (t ^ 2)),
    integral_sub hA2_int (hAB_int.const_mul (2 * t)),
    integral_const_mul, integral_const_mul, hAB_eq, hB2_integral] at hquad_nonneg
  have hI₁_sq_le : I₁ ^ 2 ≤ girsanovAction θ dt := by
    dsimp only [t, I₁] at hquad_nonneg ⊢
    nlinarith
  have hhalf_sq : ((1 / 2 : ℝ) * I₁) ^ 2 ≤ girsanovAction θ dt / 4 := by
    nlinarith
  calc
    (1 / 2 : ℝ) * I₁ = Real.sqrt (((1 / 2 : ℝ) * I₁) ^ 2) :=
      (Real.sqrt_sq (mul_nonneg (by norm_num) hI₁_nonneg)).symm
    _ ≤ Real.sqrt (girsanovAction θ dt / 4) := Real.sqrt_le_sqrt hhalf_sq

theorem girsanov_tv_le_sqrt_action {n : ℕ} (θ : Fin n → ℝ) (dt : Fin n → ℝ≥0)
    (hdt : ∀ k, dt k ≠ 0) {A : Set (Fin n → ℝ)} (hA : MeasurableSet A) :
    |(girsanovShiftedMeasure θ dt).real A - (girsanovBaseMeasure dt).real A| ≤
      Real.sqrt (girsanovAction θ dt / 4) := by
  let P := girsanovBaseMeasure dt
  let Q := girsanovShiftedMeasure θ dt
  let Z : (Fin n → ℝ) → ℝ := girsanovRadonNikodym θ dt
  have hZ_int : Integrable Z P := integrable_girsanovRadonNikodym θ dt
  have hdiff : ∀ {S : Set (Fin n → ℝ)}, MeasurableSet S →
      Q.real S - P.real S = ∫ ξ in S, (Z ξ - 1) ∂P := by
    intro S hS
    have hQ : Q.real S = ∫ ξ in S, Z ξ ∂P := by
      have hdens := girsanov_withDensity_eq_shiftedMeasure θ dt hdt
      rw [Measure.real, show Q = P.withDensity (fun ξ => ENNReal.ofReal (Z ξ)) from hdens.symm,
        withDensity_apply _ hS]
      rw [← ofReal_integral_eq_lintegral_ofReal hZ_int.integrableOn
        (ae_of_all _ fun ξ => girsanovRadonNikodym_nonneg θ dt ξ)]
      exact ENNReal.toReal_ofReal
        (integral_nonneg fun ξ => girsanovRadonNikodym_nonneg θ dt ξ)
    have hP : P.real S = ∫ _ in S, (1 : ℝ) ∂P := by
      simp
    rw [hQ, hP, integral_sub hZ_int.integrableOn (integrable_const 1).integrableOn]
  have hcompl_eq : Q.real Aᶜ - P.real Aᶜ = -(Q.real A - P.real A) := by
    rw [probReal_compl_eq_one_sub hA, probReal_compl_eq_one_sub hA]
    ring
  have habs_int : Integrable (fun ξ => |Z ξ - 1|) P := (hZ_int.sub (integrable_const 1)).abs
  have h2 : 2 * |Q.real A - P.real A| ≤ ∫ ξ, |Z ξ - 1| ∂P := by
    have hA_le : |Q.real A - P.real A| ≤ ∫ ξ in A, |Z ξ - 1| ∂P := by
      rw [hdiff hA]
      exact abs_integral_le_integral_abs
    have hAc_le : |Q.real A - P.real A| ≤ ∫ ξ in Aᶜ, |Z ξ - 1| ∂P := by
      rw [← abs_neg, ← hcompl_eq, hdiff hA.compl]
      exact abs_integral_le_integral_abs
    have hsum := integral_add_compl hA habs_int
    linarith
  have hl1 := girsanov_l1_le_sqrt_action θ dt hdt
  linarith

def wfSelectionDrift (s x : ℝ) : ℝ :=
  s * x * (1 - x)

noncomputable def wfGirsanovTilt (s x : ℝ) : ℝ :=
  s * Real.sqrt (x * (1 - x))

theorem wfGirsanovTilt_mul_sqrt_eq_drift (s : ℝ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    wfGirsanovTilt s x * Real.sqrt (x * (1 - x)) = wfSelectionDrift s x := by
  unfold wfGirsanovTilt wfSelectionDrift
  have hnn : 0 ≤ x * (1 - x) := mul_nonneg hx.1 (sub_nonneg.mpr hx.2)
  rw [mul_assoc, Real.mul_self_sqrt hnn, mul_assoc]

def wfGirsanovAction {n : ℕ} (s : ℝ) (x : Fin n → ℝ) (dt : Fin n → ℝ≥0) : ℝ :=
  ∑ k, s ^ 2 * (x k * (1 - x k)) * (dt k : ℝ)

theorem wf_girsanov_action_eq {n : ℕ} (s : ℝ) (x : Fin n → ℝ) (dt : Fin n → ℝ≥0)
    (hx : ∀ k, x k ∈ Set.Icc (0 : ℝ) 1) :
    girsanovAction (fun k => wfGirsanovTilt s (x k)) dt = wfGirsanovAction s x dt := by
  unfold girsanovAction wfGirsanovTilt wfGirsanovAction
  refine Finset.sum_congr rfl fun k _ => ?_
  have hnn : 0 ≤ x k * (1 - x k) := mul_nonneg (hx k).1 (sub_nonneg.mpr (hx k).2)
  rw [mul_pow, Real.sq_sqrt hnn]

theorem wf_girsanov_kl_eq_half_action {n : ℕ} (s : ℝ) (x : Fin n → ℝ) (dt : Fin n → ℝ≥0)
    (hdt : ∀ k, dt k ≠ 0) (hx : ∀ k, x k ∈ Set.Icc (0 : ℝ) 1) :
    ∫ ξ, Real.log (girsanovRadonNikodym (fun k => wfGirsanovTilt s (x k)) dt ξ) *
        girsanovRadonNikodym (fun k => wfGirsanovTilt s (x k)) dt ξ
        ∂(girsanovBaseMeasure dt) =
      wfGirsanovAction s x dt / 2 := by
  rw [girsanov_kl_eq_half_action _ dt hdt, wf_girsanov_action_eq s x dt hx]

theorem wf_girsanov_klDiv_eq_half_action {n : ℕ} (s : ℝ) (x : Fin n → ℝ) (dt : Fin n → ℝ≥0)
    (hdt : ∀ k, dt k ≠ 0) (hx : ∀ k, x k ∈ Set.Icc (0 : ℝ) 1) :
    InformationTheory.klDiv
        (girsanovShiftedMeasure (fun k => wfGirsanovTilt s (x k)) dt)
        (girsanovBaseMeasure dt) =
      ENNReal.ofReal (wfGirsanovAction s x dt / 2) := by
  rw [girsanov_klDiv_eq_half_action _ dt hdt, wf_girsanov_action_eq s x dt hx]

theorem wf_girsanov_tv_le_sqrt_action {n : ℕ} (s : ℝ) (x : Fin n → ℝ) (dt : Fin n → ℝ≥0)
    (hdt : ∀ k, dt k ≠ 0) (hx : ∀ k, x k ∈ Set.Icc (0 : ℝ) 1)
    {A : Set (Fin n → ℝ)} (hA : MeasurableSet A) :
    |(girsanovShiftedMeasure (fun k => wfGirsanovTilt s (x k)) dt).real A -
        (girsanovBaseMeasure dt).real A| ≤
      Real.sqrt (wfGirsanovAction s x dt / 4) := by
  rw [← wf_girsanov_action_eq s x dt hx]
  exact girsanov_tv_le_sqrt_action _ dt hdt hA

theorem wf_girsanov_tv_le_quarter_abs_s_sqrt_horizon {n : ℕ} (s : ℝ) (x : Fin n → ℝ)
    (dt : Fin n → ℝ≥0) (hdt : ∀ k, dt k ≠ 0) (hx : ∀ k, x k ∈ Set.Icc (0 : ℝ) 1)
    {A : Set (Fin n → ℝ)} (hA : MeasurableSet A) :
    |(girsanovShiftedMeasure (fun k => wfGirsanovTilt s (x k)) dt).real A -
        (girsanovBaseMeasure dt).real A| ≤
      (|s| / 4) * Real.sqrt (∑ k, (dt k : ℝ)) := by
  have htv := wf_girsanov_tv_le_sqrt_action s x dt hdt hx hA
  have hact_le : wfGirsanovAction s x dt ≤ (s ^ 2 / 4) * ∑ k, (dt k : ℝ) := by
    unfold wfGirsanovAction
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have hvar : x k * (1 - x k) ≤ 1 / 4 := by
      nlinarith [sq_nonneg (x k - 1 / 2)]
    have hcoeff : s ^ 2 * (x k * (1 - x k)) ≤ s ^ 2 / 4 := by
      nlinarith [sq_nonneg s]
    exact mul_le_mul_of_nonneg_right hcoeff (dt k).coe_nonneg
  have hdiv_le : wfGirsanovAction s x dt / 4 ≤ (|s| / 4) ^ 2 * ∑ k, (dt k : ℝ) := by
    have hsq : (|s| / 4) ^ 2 = s ^ 2 / 16 := by
      rw [div_pow, sq_abs]
      norm_num
    rw [hsq]
    linarith
  have hsqrt : Real.sqrt (wfGirsanovAction s x dt / 4) ≤
      (|s| / 4) * Real.sqrt (∑ k, (dt k : ℝ)) := by
    calc
      Real.sqrt (wfGirsanovAction s x dt / 4)
          ≤ Real.sqrt ((|s| / 4) ^ 2 * ∑ k, (dt k : ℝ)) := Real.sqrt_le_sqrt hdiv_le
      _ = Real.sqrt ((|s| / 4) ^ 2) * Real.sqrt (∑ k, (dt k : ℝ)) :=
        Real.sqrt_mul (sq_nonneg _) _
      _ = (|s| / 4) * Real.sqrt (∑ k, (dt k : ℝ)) := by
        rw [Real.sqrt_sq (by positivity)]
  exact htv.trans hsqrt

def girsanovActionQ (θ dt : List ℚ) : ℚ :=
  (List.zipWith (fun a h => a ^ 2 * h) θ dt).sum

def wfGirsanovActionQ (s : ℚ) (x dt : List ℚ) : ℚ :=
  (List.zipWith (fun p h => s ^ 2 * (p * (1 - p)) * h) x dt).sum

private lemma list_zipWith_ofFn {α β γ : Type*} {n : ℕ} (f : α → β → γ)
    (a : Fin n → α) (b : Fin n → β) :
    List.zipWith f (List.ofFn a) (List.ofFn b) = List.ofFn (fun k => f (a k) (b k)) := by
  induction n with
  | zero => simp
  | succ m ih =>
    simp only [List.ofFn_succ, List.zipWith_cons_cons]
    congr 1
    exact ih (fun k => a k.succ) (fun k => b k.succ)

theorem girsanovActionQ_cast_eq {n : ℕ} (θ dt : Fin n → ℚ) (hdt : ∀ k, 0 ≤ dt k) :
    (girsanovActionQ (List.ofFn θ) (List.ofFn dt) : ℝ) =
      girsanovAction (fun k => (θ k : ℝ))
        (fun k => ⟨(dt k : ℝ), Rat.cast_nonneg.mpr (hdt k)⟩) := by
  unfold girsanovActionQ girsanovAction
  rw [list_zipWith_ofFn, List.sum_ofFn, Rat.cast_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  push_cast
  rfl

theorem wfGirsanovActionQ_cast_eq {n : ℕ} (s : ℚ) (x dt : Fin n → ℚ) (hdt : ∀ k, 0 ≤ dt k) :
    (wfGirsanovActionQ s (List.ofFn x) (List.ofFn dt) : ℝ) =
      wfGirsanovAction (s : ℝ) (fun k => (x k : ℝ))
        (fun k => ⟨(dt k : ℝ), Rat.cast_nonneg.mpr (hdt k)⟩) := by
  unfold wfGirsanovActionQ wfGirsanovAction
  rw [list_zipWith_ofFn, List.sum_ofFn, Rat.cast_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  push_cast
  rfl

def expTaylorQ (x : ℚ) : ℕ → ℚ
  | 0 => 1
  | n + 1 => expTaylorQ x n + x ^ (n + 1) / (Nat.factorial (n + 1) : ℚ)

def expUpperQ (x : ℚ) (n : ℕ) : ℚ :=
  expTaylorQ x n + 2 * (x ^ (n + 1) / (Nat.factorial (n + 1) : ℚ))

def expUpperSafeQ (x : ℚ) (n : ℕ) : Option ℚ :=
  if decide (0 ≤ x ∧ 2 * x ≤ (n + 2 : ℚ)) then some (expUpperQ x n) else none

private lemma expTaylorQ_cast_eq_sum (x : ℚ) (n : ℕ) :
    (expTaylorQ x n : ℝ) = ∑ k ∈ Finset.range (n + 1), (x : ℝ) ^ k / (Nat.factorial k : ℝ) := by
  induction n with
  | zero => simp [expTaylorQ]
  | succ m ih =>
    rw [expTaylorQ, Finset.sum_range_succ, Rat.cast_add, Rat.cast_div, Rat.cast_pow,
      Rat.cast_natCast, ih]

theorem expTaylorQ_le_exp {x : ℚ} (hx : 0 ≤ x) (n : ℕ) :
    (expTaylorQ x n : ℝ) ≤ Real.exp (x : ℝ) := by
  rw [expTaylorQ_cast_eq_sum]
  exact Real.sum_le_exp_of_nonneg (Rat.cast_nonneg.mpr hx) (n + 1)

theorem exp_le_expUpperQ {x : ℚ} {n : ℕ} (hx0 : 0 ≤ x) (hx : x ≤ (n + 2 : ℚ) / 2) :
    Real.exp (x : ℝ) ≤ (expUpperQ x n : ℝ) := by
  set y : ℝ := (x : ℝ)
  have hy0 : 0 ≤ y := Rat.cast_nonneg.mpr hx0
  have hy_le : y ≤ ((n + 2 : ℕ) : ℝ) / 2 := by
    have hcast : (x : ℝ) ≤ (((n + 2 : ℚ) / 2 : ℚ) : ℝ) := by exact_mod_cast hx
    simpa [y] using hcast
  have hn2_pos : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
  have hfac_pos : (0 : ℝ) < (Nat.factorial (n + 1) : ℝ) := by positivity
  have hexp : HasSum (fun k : ℕ => y ^ k / (Nat.factorial k : ℝ)) (Real.exp y) := by
    simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp y
  have htail :
      HasSum (fun j : ℕ => y ^ (j + (n + 1)) / (Nat.factorial (j + (n + 1)) : ℝ))
        (Real.exp y - ∑ k ∈ Finset.range (n + 1), y ^ k / (Nat.factorial k : ℝ)) :=
    (hasSum_nat_add_iff' (n + 1)).mpr hexp
  have hfac_nat : ∀ j : ℕ, Nat.factorial (n + 1) * (n + 2) ^ j ≤ Nat.factorial (j + (n + 1)) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.succ_add, Nat.factorial_succ, pow_succ]
      have hle : n + 2 ≤ j + (n + 1) + 1 := by omega
      calc Nat.factorial (n + 1) * ((n + 2) ^ j * (n + 2))
          = (n + 2) * (Nat.factorial (n + 1) * (n + 2) ^ j) := by ring
        _ ≤ (j + (n + 1) + 1) * Nat.factorial (j + (n + 1)) := Nat.mul_le_mul hle ih
  have hratio : y / ((n + 2 : ℕ) : ℝ) ≤ 1 / 2 := by
    rw [div_le_iff₀ hn2_pos]
    linarith
  have hterm_le : ∀ j : ℕ,
      y ^ (j + (n + 1)) / (Nat.factorial (j + (n + 1)) : ℝ) ≤
        (y ^ (n + 1) / (Nat.factorial (n + 1) : ℝ)) * (1 / 2 : ℝ) ^ j := by
    intro j
    have hfac_r :
        (Nat.factorial (n + 1) : ℝ) * ((n + 2 : ℕ) : ℝ) ^ j ≤
          (Nat.factorial (j + (n + 1)) : ℝ) := by
      exact_mod_cast hfac_nat j
    have hden_pos : (0 : ℝ) < (Nat.factorial (n + 1) : ℝ) * ((n + 2 : ℕ) : ℝ) ^ j := by
      positivity
    have hpow_le : (y / ((n + 2 : ℕ) : ℝ)) ^ j ≤ (1 / 2 : ℝ) ^ j :=
      pow_le_pow_left₀ (div_nonneg hy0 hn2_pos.le) hratio j
    calc y ^ (j + (n + 1)) / (Nat.factorial (j + (n + 1)) : ℝ)
        ≤ y ^ (j + (n + 1)) / ((Nat.factorial (n + 1) : ℝ) * ((n + 2 : ℕ) : ℝ) ^ j) :=
          div_le_div_of_nonneg_left (pow_nonneg hy0 _) hden_pos hfac_r
      _ = (y ^ (n + 1) / (Nat.factorial (n + 1) : ℝ)) * (y / ((n + 2 : ℕ) : ℝ)) ^ j := by
          rw [pow_add, mul_comm (y ^ j), div_pow]
          ring
      _ ≤ (y ^ (n + 1) / (Nat.factorial (n + 1) : ℝ)) * (1 / 2 : ℝ) ^ j :=
          mul_le_mul_of_nonneg_left hpow_le (div_nonneg (pow_nonneg hy0 _) hfac_pos.le)
  have hgeom : HasSum (fun j : ℕ => (1 / 2 : ℝ) ^ j) 2 := by
    have h := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    norm_num at h
    exact h
  have hbound_sum :
      HasSum (fun j : ℕ => (y ^ (n + 1) / (Nat.factorial (n + 1) : ℝ)) * (1 / 2 : ℝ) ^ j)
        (2 * (y ^ (n + 1) / (Nat.factorial (n + 1) : ℝ))) := by
    simpa [mul_comm] using hgeom.mul_left (y ^ (n + 1) / (Nat.factorial (n + 1) : ℝ))
  have htail_le :
      Real.exp y - ∑ k ∈ Finset.range (n + 1), y ^ k / (Nat.factorial k : ℝ) ≤
        2 * (y ^ (n + 1) / (Nat.factorial (n + 1) : ℝ)) :=
    hasSum_le hterm_le htail hbound_sum
  have hcast_upper :
      (expUpperQ x n : ℝ) =
        (∑ k ∈ Finset.range (n + 1), y ^ k / (Nat.factorial k : ℝ)) +
          2 * (y ^ (n + 1) / (Nat.factorial (n + 1) : ℝ)) := by
    unfold expUpperQ
    rw [Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_div, Rat.cast_pow, Rat.cast_natCast,
      expTaylorQ_cast_eq_sum]
  rw [hcast_upper]
  linarith

theorem expUpperSafeQ_sound {x : ℚ} {n : ℕ} {q : ℚ} (hq : expUpperSafeQ x n = some q) :
    Real.exp (x : ℝ) ≤ (q : ℝ) := by
  unfold expUpperSafeQ at hq
  split_ifs at hq with hcond
  rw [decide_eq_true_iff] at hcond
  injection hq with hq'
  subst hq'
  exact exp_le_expUpperQ hcond.1 (by linarith [hcond.2])

theorem girsanov_ratchet_rational_witness :
    wfGirsanovActionQ (1 / 5) [1 / 2, 1 / 4, 1 / 2, 3 / 4]
        [1 / 10, 1 / 10, 1 / 10, 1 / 10] = 7 / 2000 ∧
      (1 / 4 : ℚ) *
          wfGirsanovActionQ (1 / 5) [1 / 2, 1 / 4, 1 / 2, 3 / 4]
            [1 / 10, 1 / 10, 1 / 10, 1 / 10] = 7 / 8000 ∧
      (1 / 4 : ℚ) *
          wfGirsanovActionQ (1 / 5) [1 / 2, 1 / 4, 1 / 2, 3 / 4]
            [1 / 10, 1 / 10, 1 / 10, 1 / 10] < 1 / 1000 ∧
      expUpperSafeQ 6 14 = some (expUpperQ 6 14) ∧
      expUpperSafeQ 4 10 = some (expUpperQ 4 10) ∧
      (1 : ℚ) < (500 : ℚ) / expUpperQ 6 14 ∧
      (500 : ℚ) / expTaylorQ 6 14 < 5 / 4 ∧
      (16 : ℚ) < (1000 : ℚ) / expUpperQ 4 10 ∧
      (14 : ℚ) < ((1000 : ℚ) / expUpperQ 4 10) / ((500 : ℚ) / expTaylorQ 6 14) := by
  decide +kernel

end DiscreteGirsanov

section KrylovMarkovSelection

open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal BoundedContinuousFunction

structure MartingaleProblem (E ι : Type*) [TopologicalSpace E] where
  stateSet : Set E
  evalFn : ι → E → ℝ
  genFn : ι → E → ℝ

structure IsMartingaleSolution {E ι : Type*} [TopologicalSpace E] [MeasurableSpace E]
    (MP : MartingaleProblem E ι) (x0 : E) (P : Measure C(ℝ≥0, E)) : Prop where
  isProbabilityMeasure : IsProbabilityMeasure P
  start_ae : ∀ᵐ w ∂P, w 0 = x0
  mem_ae : ∀ᵐ w ∂P, ∀ t : ℝ≥0, w t ∈ MP.stateSet
  martingale_integrable :
    ∀ (f : ι) (s t : ℝ≥0), s ≤ t →
      ∀ (m : ℕ) (r : Fin m → ℝ≥0), (∀ j, r j ≤ s) →
      ∀ h : (Fin m → E) →ᵇ ℝ,
        Integrable (fun w : C(ℝ≥0, E) =>
          (MP.evalFn f (w t) - MP.evalFn f (w s) -
            ∫ u in (s : ℝ)..t, MP.genFn f (w u.toNNReal)) *
            h (fun j => w (r j))) P
  martingale :
    ∀ (f : ι) (s t : ℝ≥0), s ≤ t →
      ∀ (m : ℕ) (r : Fin m → ℝ≥0), (∀ j, r j ≤ s) →
      ∀ h : (Fin m → E) →ᵇ ℝ,
        (∫ w : C(ℝ≥0, E),
          (MP.evalFn f (w t) - MP.evalFn f (w s) -
            ∫ u in (s : ℝ)..t, MP.genFn f (w u.toNNReal)) *
            h (fun j => w (r j)) ∂P) = 0

noncomputable def measureConvexMix {α : Type*} [MeasurableSpace α]
    (a : ℝ) (P Q : Measure α) : Measure α :=
  ENNReal.ofReal a • P + ENNReal.ofReal (1 - a) • Q

theorem isProbabilityMeasure_measureConvexMix {α : Type*} [MeasurableSpace α]
    {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) {P Q : Measure α}
    (hP : IsProbabilityMeasure P) (hQ : IsProbabilityMeasure Q) :
    IsProbabilityMeasure (measureConvexMix a P Q) := by
  let _ := hP
  let _ := hQ
  refine ⟨?_⟩
  simp only [measureConvexMix, Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_add ha.1 (sub_nonneg.mpr ha.2)]
  simp

private theorem ae_smul_measure_of_ae {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : α → Prop} (c : ℝ≥0∞) (h : ∀ᵐ x ∂μ, p x) : ∀ᵐ x ∂(c • μ), p x := by
  rw [ae_iff] at h ⊢
  simp [h]

theorem ae_measureConvexMix {α : Type*} [MeasurableSpace α] {a : ℝ}
    {P Q : Measure α} {p : α → Prop}
    (hP : ∀ᵐ x ∂P, p x) (hQ : ∀ᵐ x ∂Q, p x) :
    ∀ᵐ x ∂(measureConvexMix a P Q), p x := by
  unfold measureConvexMix
  exact ae_add_measure_iff.mpr ⟨ae_smul_measure_of_ae _ hP, ae_smul_measure_of_ae _ hQ⟩

theorem martingaleProblem_solutionSet_convex {E ι : Type*} [TopologicalSpace E] [MeasurableSpace E]
    {MP : MartingaleProblem E ι} {x0 : E} {P Q : Measure C(ℝ≥0, E)}
    (hP : IsMartingaleSolution MP x0 P) (hQ : IsMartingaleSolution MP x0 Q)
    {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    IsMartingaleSolution MP x0 (measureConvexMix a P Q) where
  isProbabilityMeasure :=
    isProbabilityMeasure_measureConvexMix ha hP.isProbabilityMeasure hQ.isProbabilityMeasure
  start_ae := ae_measureConvexMix hP.start_ae hQ.start_ae
  mem_ae := ae_measureConvexMix hP.mem_ae hQ.mem_ae
  martingale_integrable f s t hst m r hr h := by
    unfold measureConvexMix
    exact ((hP.martingale_integrable f s t hst m r hr h).smul_measure
        ENNReal.ofReal_ne_top).add_measure
      ((hQ.martingale_integrable f s t hst m r hr h).smul_measure ENNReal.ofReal_ne_top)
  martingale f s t hst m r hr h := by
    unfold measureConvexMix
    have hIntP :=
      (hP.martingale_integrable f s t hst m r hr h).smul_measure (c := ENNReal.ofReal a)
        ENNReal.ofReal_ne_top
    have hIntQ :=
      (hQ.martingale_integrable f s t hst m r hr h).smul_measure (c := ENNReal.ofReal (1 - a))
        ENNReal.ofReal_ne_top
    rw [integral_add_measure hIntP hIntQ, integral_smul_measure, integral_smul_measure,
      hP.martingale f s t hst m r hr h, hQ.martingale f s t hst m r hr h]
    simp

/-- Source: audiffren_pardoux2013, eq. (1.1), Thm 1. -/
noncomputable def apTruncatedMartingaleProblem (K : ℕ) (α lam : ℝ) :
    MartingaleProblem (Fin (K + 1) → ℝ) (MvPolynomial (Fin (K + 1)) ℝ) where
  stateSet := Rhone.Diffusion.loadSimplex K
  evalFn f x := MvPolynomial.eval x f
  genFn f x := MvPolynomial.eval x (Rhone.Diffusion.apTruncatedGenerator K α lam f)

/-- Source: audiffren_pardoux2013, eq. (1.1), Thm 1. -/
noncomputable def apInfiniteMartingaleProblem (α lam : ℝ) :
    MartingaleProblem (ℕ → ℝ) (Σ K : ℕ, MvPolynomial (Fin (K + 1)) ℝ) where
  stateSet := Rhone.Diffusion.infiniteSimplex
  evalFn p x := MvPolynomial.eval (Rhone.Diffusion.projFin p.1 x) p.2
  genFn p x := Rhone.Diffusion.apInfGenerator α lam p.2 x

/-- Source: audiffren_pardoux2013, eq. (1.1). -/
theorem isCompact_apTruncatedStateSet (K : ℕ) (α lam : ℝ) :
    IsCompact (apTruncatedMartingaleProblem K α lam).stateSet :=
  Rhone.Diffusion.isCompact_loadSimplex K

/-- Source: audiffren_pardoux2013, eq. (1.1), Thm 1. -/
theorem apTruncatedDiffusionLaw_isMartingaleSolution {K : ℕ} {α lam : ℝ}
    {x0 : Fin (K + 1) → ℝ} {P : Measure C(ℝ≥0, Fin (K + 1) → ℝ)}
    (hP : Rhone.Diffusion.IsAPTruncatedDiffusionLaw K α lam x0 P) :
    IsMartingaleSolution (apTruncatedMartingaleProblem K α lam) x0 P where
  isProbabilityMeasure := hP.isProbabilityMeasure
  start_ae := hP.start_ae
  mem_ae := hP.mem_ae
  martingale_integrable f s t _ m r _ h := by
    let _ := hP.isProbabilityMeasure
    let g := Rhone.Diffusion.apTruncatedGenerator K α lam f
    let Vf : (Fin (K + 1) → ℝ) → ℝ := fun x => MvPolynomial.eval (Rhone.Diffusion.clampVec x) f
    let Vg : (Fin (K + 1) → ℝ) → ℝ := fun x => MvPolynomial.eval (Rhone.Diffusion.clampVec x) g
    have hVfc : Continuous Vf :=
      (MvPolynomial.continuous_eval f).comp Rhone.Diffusion.continuous_clampVec
    have hVgc : Continuous Vg :=
      (MvPolynomial.continuous_eval g).comp Rhone.Diffusion.continuous_clampVec
    obtain ⟨Cf, hCf⟩ := Rhone.Diffusion.isCompact_cube.exists_bound_of_continuousOn
      ((MvPolynomial.continuous_eval f).continuousOn (s := Rhone.Diffusion.cube (Fin (K + 1))))
    obtain ⟨Cg, hCg⟩ := Rhone.Diffusion.isCompact_cube.exists_bound_of_continuousOn
      ((MvPolynomial.continuous_eval g).continuousOn (s := Rhone.Diffusion.cube (Fin (K + 1))))
    have hCf_nn : 0 ≤ Cf := (norm_nonneg _).trans (hCf _ (Rhone.Diffusion.clampVec_mem 0))
    have hCg_nn : 0 ≤ Cg := (norm_nonneg _).trans (hCg _ (Rhone.Diffusion.clampVec_mem 0))
    have hjoint : Continuous (fun p : C(ℝ≥0, Fin (K + 1) → ℝ) × ℝ => Vg (p.1 p.2.toNNReal)) :=
      hVgc.comp (continuous_eval.comp
        (continuous_fst.prodMk (continuous_real_toNNReal.comp continuous_snd)))
    have hintc : Continuous (fun w : C(ℝ≥0, Fin (K + 1) → ℝ) =>
        ∫ u in (s : ℝ)..t, Vg (w u.toNNReal)) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hjoint _ _
    have hhc : Continuous (fun w : C(ℝ≥0, Fin (K + 1) → ℝ) => h (fun j => w (r j))) :=
      h.continuous.comp (continuous_pi fun j => continuous_eval_const (r j))
    have hcont : Continuous (fun w : C(ℝ≥0, Fin (K + 1) → ℝ) =>
        (Vf (w t) - Vf (w s) - ∫ u in (s : ℝ)..t, Vg (w u.toNNReal)) * h (fun j => w (r j))) :=
      (((hVfc.comp (continuous_eval_const t)).sub (hVfc.comp (continuous_eval_const s))).sub
        hintc).mul hhc
    have hIntClamp : Integrable (fun w : C(ℝ≥0, Fin (K + 1) → ℝ) =>
        (Vf (w t) - Vf (w s) - ∫ u in (s : ℝ)..t, Vg (w u.toNNReal)) *
          h (fun j => w (r j))) P := by
      refine Integrable.of_bound (C := (Cf + Cf + Cg * |(t : ℝ) - s|) * ‖h‖)
        hcont.aestronglyMeasurable (Eventually.of_forall fun w => ?_)
      rw [norm_mul]
      have h1 : ‖Vf (w t)‖ ≤ Cf := hCf _ (Rhone.Diffusion.clampVec_mem _)
      have h2 : ‖Vf (w s)‖ ≤ Cf := hCf _ (Rhone.Diffusion.clampVec_mem _)
      have h3 : ‖∫ u in (s : ℝ)..t, Vg (w u.toNNReal)‖ ≤ Cg * |(t : ℝ) - s| :=
        intervalIntegral.norm_integral_le_of_norm_le_const fun u _ =>
          hCg _ (Rhone.Diffusion.clampVec_mem _)
      have h4 : ‖Vf (w t) - Vf (w s) - ∫ u in (s : ℝ)..t, Vg (w u.toNNReal)‖ ≤
          Cf + Cf + Cg * |(t : ℝ) - s| := by
        calc ‖Vf (w t) - Vf (w s) - ∫ u in (s : ℝ)..t, Vg (w u.toNNReal)‖
            ≤ ‖Vf (w t) - Vf (w s)‖ + ‖∫ u in (s : ℝ)..t, Vg (w u.toNNReal)‖ := norm_sub_le _ _
          _ ≤ ‖Vf (w t)‖ + ‖Vf (w s)‖ + ‖∫ u in (s : ℝ)..t, Vg (w u.toNNReal)‖ := by
              linarith [norm_sub_le (Vf (w t)) (Vf (w s))]
          _ ≤ Cf + Cf + Cg * |(t : ℝ) - s| := by linarith
      exact mul_le_mul h4 (h.norm_coe_le_norm _) (norm_nonneg _) (by positivity)
    refine hIntClamp.congr ?_
    filter_upwards [hP.mem_ae] with w hw
    have hcl : ∀ v : ℝ≥0, Rhone.Diffusion.clampVec (w v) = w v := fun v =>
      Rhone.Diffusion.clampVec_of_mem (Rhone.Diffusion.loadSimplex_subset_cube K (hw v))
    simp only [apTruncatedMartingaleProblem, Vf, Vg, g, hcl]
  martingale := hP.martingale

def krylovMaximizers {X : Type*} (S : Set X) (J : X → ℝ) : Set X :=
  {x ∈ S | ∀ y ∈ S, J y ≤ J x}

theorem krylovMaximizers_subset {X : Type*} (S : Set X) (J : X → ℝ) :
    krylovMaximizers S J ⊆ S :=
  fun _ hx => hx.1

theorem krylovMaximizers_isClosed {X : Type*} [TopologicalSpace X] {S : Set X} {J : X → ℝ}
    (hS : IsClosed S) (hJ : Continuous J) : IsClosed (krylovMaximizers S J) := by
  have heq : krylovMaximizers S J = S ∩ ⋂ y ∈ S, J ⁻¹' Set.Ici (J y) := by
    ext x
    simp [krylovMaximizers]
  rw [heq]
  exact hS.inter (isClosed_biInter fun y _ => isClosed_Ici.preimage hJ)

theorem krylovMaximizers_nonempty_isCompact {X : Type*} [TopologicalSpace X]
    {S : Set X} {J : X → ℝ} (hSne : S.Nonempty) (hSc : IsCompact S) (hJ : Continuous J) :
    (krylovMaximizers S J).Nonempty ∧ IsCompact (krylovMaximizers S J) := by
  obtain ⟨x0, hx0S, hx0max⟩ := hSc.exists_isMaxOn hSne hJ.continuousOn
  have hx0 : x0 ∈ krylovMaximizers S J := ⟨hx0S, fun y hy => hx0max hy⟩
  have heq : krylovMaximizers S J = S ∩ J ⁻¹' {J x0} := by
    ext x
    constructor
    · intro hx
      exact ⟨hx.1, le_antisymm (hx0max hx.1) (hx.2 x0 hx0S)⟩
    · rintro ⟨hxS, hxJ⟩
      refine ⟨hxS, fun y hy => ?_⟩
      simpa [Set.mem_preimage, Set.mem_singleton_iff.mp hxJ] using hx0max hy
  refine ⟨⟨x0, hx0⟩, ?_⟩
  rw [heq]
  exact hSc.inter_right (isClosed_singleton.preimage hJ)

theorem krylovMaximizers_preserves_convexity {α : Type*} [MeasurableSpace α]
    {S : Set (Measure α)} {J : Measure α → ℝ}
    (hconv : ∀ P ∈ S, ∀ Q ∈ S, ∀ a ∈ Set.Icc (0 : ℝ) 1, measureConvexMix a P Q ∈ S)
    (haff : ∀ P ∈ S, ∀ Q ∈ S, ∀ a ∈ Set.Icc (0 : ℝ) 1,
      J (measureConvexMix a P Q) = a * J P + (1 - a) * J Q)
    {P Q : Measure α} (hP : P ∈ krylovMaximizers S J) (hQ : Q ∈ krylovMaximizers S J)
    {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    measureConvexMix a P Q ∈ krylovMaximizers S J := by
  refine ⟨hconv P hP.1 Q hQ.1 a ha, fun R hR => ?_⟩
  rw [haff P hP.1 Q hQ.1 a ha]
  have h1 : a * J R ≤ a * J P := mul_le_mul_of_nonneg_left (hP.2 R hR) ha.1
  have h2 : (1 - a) * J R ≤ (1 - a) * J Q :=
    mul_le_mul_of_nonneg_left (hQ.2 R hR) (sub_nonneg.mpr ha.2)
  linarith

theorem krylovMaximizers_isFace {α : Type*} [MeasurableSpace α]
    {S : Set (Measure α)} {J : Measure α → ℝ}
    (haff : ∀ P ∈ S, ∀ Q ∈ S, ∀ a ∈ Set.Icc (0 : ℝ) 1,
      J (measureConvexMix a P Q) = a * J P + (1 - a) * J Q)
    {P Q : Measure α} (hPS : P ∈ S) (hQS : Q ∈ S)
    {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1)
    (hmix : measureConvexMix a P Q ∈ krylovMaximizers S J) :
    P ∈ krylovMaximizers S J ∧ Q ∈ krylovMaximizers S J := by
  have ha' : a ∈ Set.Icc (0 : ℝ) 1 := ⟨ha.1.le, ha.2.le⟩
  have hJmix : J (measureConvexMix a P Q) = a * J P + (1 - a) * J Q := haff P hPS Q hQS a ha'
  have hPle : J P ≤ J (measureConvexMix a P Q) := hmix.2 P hPS
  have hQle : J Q ≤ J (measureConvexMix a P Q) := hmix.2 Q hQS
  rw [hJmix] at hPle hQle
  have ha0 : 0 < a := ha.1
  have h1a : 0 < 1 - a := sub_pos.mpr ha.2
  have hPQ : J P ≤ J Q := by nlinarith
  have hQP : J Q ≤ J P := by nlinarith
  have hJeq : J P = J Q := le_antisymm hPQ hQP
  have hmixP : J (measureConvexMix a P Q) = J P := by rw [hJmix, hJeq]; ring
  have hmixQ : J (measureConvexMix a P Q) = J Q := by rw [hmixP, hJeq]
  exact ⟨⟨hPS, fun R hR => (hmix.2 R hR).trans_eq hmixP⟩,
    ⟨hQS, fun R hR => (hmix.2 R hR).trans_eq hmixQ⟩⟩

def krylovSelectionTower {X : Type*} (S : Set X) (J : ℕ → X → ℝ) : ℕ → Set X
  | 0 => S
  | n + 1 => krylovMaximizers (krylovSelectionTower S J n) (J n)

theorem krylovSelectionTower_antitone {X : Type*} (S : Set X) (J : ℕ → X → ℝ) :
    Antitone (krylovSelectionTower S J) :=
  antitone_nat_of_succ_le fun n => krylovMaximizers_subset (krylovSelectionTower S J n) (J n)

theorem krylovSelectionTower_nonempty_isCompact {X : Type*} [TopologicalSpace X]
    {S : Set X} (hSne : S.Nonempty) (hSc : IsCompact S)
    {J : ℕ → X → ℝ} (hJ : ∀ n, Continuous (J n)) (n : ℕ) :
    (krylovSelectionTower S J n).Nonempty ∧ IsCompact (krylovSelectionTower S J n) := by
  induction n with
  | zero => exact ⟨hSne, hSc⟩
  | succ k ih => exact krylovMaximizers_nonempty_isCompact ih.1 ih.2 (hJ k)

theorem krylovSelection_iInter_nonempty {X : Type*} [TopologicalSpace X] [T2Space X]
    {S : Set X} (hSne : S.Nonempty) (hSc : IsCompact S)
    {J : ℕ → X → ℝ} (hJ : ∀ n, Continuous (J n)) :
    (⋂ n : ℕ, krylovSelectionTower S J n).Nonempty :=
  IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (krylovSelectionTower S J)
    (fun n => krylovMaximizers_subset (krylovSelectionTower S J n) (J n))
    (fun n => (krylovSelectionTower_nonempty_isCompact hSne hSc hJ n).1)
    hSc
    (fun n => (krylovSelectionTower_nonempty_isCompact hSne hSc hJ n).2.isClosed)

theorem krylovSelection_unique_of_separating {X : Type*} [TopologicalSpace X] [T2Space X]
    {S : Set X} (hSne : S.Nonempty) (hSc : IsCompact S)
    {J : ℕ → X → ℝ} (hJ : ∀ n, Continuous (J n))
    (hsep : ∀ x ∈ S, ∀ y ∈ S, (∀ n, J n x = J n y) → x = y) :
    ∃! x, x ∈ ⋂ n : ℕ, krylovSelectionTower S J n := by
  obtain ⟨x, hx⟩ := krylovSelection_iInter_nonempty hSne hSc hJ
  refine ⟨x, hx, fun y hy => ?_⟩
  have hxS : x ∈ S := Set.mem_iInter.mp hx 0
  have hyS : y ∈ S := Set.mem_iInter.mp hy 0
  refine hsep y hyS x hxS fun n => ?_
  have hxn : x ∈ krylovSelectionTower S J n := Set.mem_iInter.mp hx n
  have hyn : y ∈ krylovSelectionTower S J n := Set.mem_iInter.mp hy n
  have hx1 : x ∈ krylovSelectionTower S J (n + 1) := Set.mem_iInter.mp hx (n + 1)
  have hy1 : y ∈ krylovSelectionTower S J (n + 1) := Set.mem_iInter.mp hy (n + 1)
  exact le_antisymm (hx1.2 y hyn) (hy1.2 x hxn)

noncomputable def discountedHorizonResolvent {E : Type*} [TopologicalSpace E]
    (lam T : ℝ) (g : E →ᵇ ℝ) (w : C(ℝ≥0, E)) : ℝ :=
  ∫ u in (0 : ℝ)..T, Real.exp (-lam * u) * g (w u.toNNReal)

noncomputable def krylovHorizonResolvent {E : Type*} [TopologicalSpace E]
    (lam T : ℝ) (g : E →ᵇ ℝ) (P : Measure C(ℝ≥0, E)) : ℝ :=
  ∫ w, discountedHorizonResolvent lam T g w ∂P

private theorem integral_exp_neg_mul {lam : ℝ} (hlam : lam ≠ 0) (a b : ℝ) :
    ∫ u in a..b, Real.exp (-lam * u) = (Real.exp (-lam * a) - Real.exp (-lam * b)) / lam := by
  have hderiv : ∀ u ∈ Set.uIcc a b,
      HasDerivAt (fun x => -Real.exp (-lam * x) / lam) (Real.exp (-lam * u)) u := by
    intro u _
    have h1 : HasDerivAt (fun x => -lam * x) (-lam) u := by
      simpa using (hasDerivAt_id u).const_mul (-lam)
    have h2 : HasDerivAt (fun x => Real.exp (-lam * x)) (Real.exp (-lam * u) * (-lam)) u :=
      (Real.hasDerivAt_exp _).comp u h1
    have h3 : HasDerivAt (fun x => -Real.exp (-lam * x) / lam)
        (-(Real.exp (-lam * u) * (-lam)) / lam) u := (h2.neg).div_const lam
    have hsimp : -(Real.exp (-lam * u) * (-lam)) / lam = Real.exp (-lam * u) := by
      field_simp
    rwa [hsimp] at h3
  have hint : IntervalIntegrable (fun u => Real.exp (-lam * u)) volume a b :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  ring

theorem discountedHorizonResolvent_bound {E : Type*} [TopologicalSpace E]
    {lam T : ℝ} (hlam : 0 < lam) (hT : 0 ≤ T) (g : E →ᵇ ℝ) (w : C(ℝ≥0, E)) :
    |discountedHorizonResolvent lam T g w| ≤ ‖g‖ / lam := by
  unfold discountedHorizonResolvent
  have hcont : Continuous (fun u : ℝ => Real.exp (-lam * u) * g (w u.toNNReal)) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (g.continuous.comp (w.continuous.comp continuous_real_toNNReal))
  have h1 : ‖∫ u in (0 : ℝ)..T, Real.exp (-lam * u) * g (w u.toNNReal)‖ ≤
      ∫ u in (0 : ℝ)..T, ‖Real.exp (-lam * u) * g (w u.toNNReal)‖ :=
    intervalIntegral.norm_integral_le_integral_norm hT
  have h2 : (∫ u in (0 : ℝ)..T, ‖Real.exp (-lam * u) * g (w u.toNNReal)‖) ≤
      ∫ u in (0 : ℝ)..T, Real.exp (-lam * u) * ‖g‖ := by
    refine intervalIntegral.integral_mono_on hT (hcont.norm.intervalIntegrable 0 T)
      (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        continuous_const).intervalIntegrable 0 T) fun u _ => ?_
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact mul_le_mul_of_nonneg_left (g.norm_coe_le_norm _) (Real.exp_nonneg _)
  have h3 : (∫ u in (0 : ℝ)..T, Real.exp (-lam * u) * ‖g‖) =
      ((1 - Real.exp (-lam * T)) / lam) * ‖g‖ := by
    rw [intervalIntegral.integral_mul_const, integral_exp_neg_mul hlam.ne' 0 T]
    simp
  have h4 : ((1 - Real.exp (-lam * T)) / lam) * ‖g‖ ≤ ‖g‖ / lam := by
    have hle : (1 - Real.exp (-lam * T)) / lam ≤ 1 / lam :=
      div_le_div_of_nonneg_right (by linarith [Real.exp_pos (-lam * T)]) hlam.le
    calc ((1 - Real.exp (-lam * T)) / lam) * ‖g‖
        ≤ (1 / lam) * ‖g‖ := mul_le_mul_of_nonneg_right hle (norm_nonneg g)
      _ = ‖g‖ / lam := by ring
  rw [← Real.norm_eq_abs]
  exact h1.trans (h2.trans (h3.le.trans h4))

theorem continuous_discountedHorizonResolvent {E : Type*} [TopologicalSpace E]
    (lam T : ℝ) (g : E →ᵇ ℝ) :
    Continuous (discountedHorizonResolvent lam T g) := by
  have hjoint : Continuous (fun p : C(ℝ≥0, E) × ℝ =>
      Real.exp (-lam * p.2) * g (p.1 p.2.toNNReal)) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_snd)).mul
      (g.continuous.comp (continuous_eval.comp
        (continuous_fst.prodMk (continuous_real_toNNReal.comp continuous_snd))))
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hjoint 0 T

theorem integrable_discountedHorizonResolvent {E : Type*} [TopologicalSpace E]
    (lam T : ℝ) (g : E →ᵇ ℝ) (P : Measure C(ℝ≥0, E)) [IsFiniteMeasure P] :
    Integrable (discountedHorizonResolvent lam T g) P := by
  obtain ⟨C, hC⟩ := isCompact_uIcc.exists_bound_of_continuousOn
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
      (s := Set.uIcc 0 T))
  refine Integrable.of_bound (C := (C * ‖g‖) * |T - 0|)
    (continuous_discountedHorizonResolvent lam T g).aestronglyMeasurable
    (Eventually.of_forall fun w => ?_)
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun u hu => ?_
  rw [norm_mul]
  exact mul_le_mul (hC u (Set.Ioc_subset_Icc_self hu)) (g.norm_coe_le_norm _) (norm_nonneg _)
    ((norm_nonneg _).trans (hC 0 left_mem_uIcc))

theorem krylovHorizonResolvent_affine {E : Type*} [TopologicalSpace E]
    (lam T : ℝ) (g : E →ᵇ ℝ) {P Q : Measure C(ℝ≥0, E)}
    [IsFiniteMeasure P] [IsFiniteMeasure Q] {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    krylovHorizonResolvent lam T g (measureConvexMix a P Q) =
      a * krylovHorizonResolvent lam T g P + (1 - a) * krylovHorizonResolvent lam T g Q := by
  unfold krylovHorizonResolvent measureConvexMix
  have hIntP := (integrable_discountedHorizonResolvent lam T g P).smul_measure
    (c := ENNReal.ofReal a) ENNReal.ofReal_ne_top
  have hIntQ := (integrable_discountedHorizonResolvent lam T g Q).smul_measure
    (c := ENNReal.ofReal (1 - a)) ENNReal.ofReal_ne_top
  rw [integral_add_measure hIntP hIntQ, integral_smul_measure, integral_smul_measure]
  simp [ENNReal.toReal_ofReal ha.1, ENNReal.toReal_ofReal (sub_nonneg.mpr ha.2)]

theorem krylovHorizonResolvent_maximizers_convex_and_face {E ι : Type*}
    [TopologicalSpace E] [MeasurableSpace E]
    (MP : MartingaleProblem E ι) (x0 : E) (lam T : ℝ) (g : E →ᵇ ℝ) :
    let S := {P : Measure C(ℝ≥0, E) | IsMartingaleSolution MP x0 P}
    let J := krylovHorizonResolvent lam T g
    (∀ P ∈ krylovMaximizers S J, ∀ Q ∈ krylovMaximizers S J,
      ∀ a ∈ Set.Icc (0 : ℝ) 1, measureConvexMix a P Q ∈ krylovMaximizers S J) ∧
    (∀ P ∈ S, ∀ Q ∈ S, ∀ a ∈ Set.Ioo (0 : ℝ) 1,
      measureConvexMix a P Q ∈ krylovMaximizers S J →
        P ∈ krylovMaximizers S J ∧ Q ∈ krylovMaximizers S J) := by
  intro S J
  have hconv : ∀ P ∈ S, ∀ Q ∈ S, ∀ a ∈ Set.Icc (0 : ℝ) 1, measureConvexMix a P Q ∈ S :=
    fun _ hP _ hQ _ ha => martingaleProblem_solutionSet_convex hP hQ ha
  have haff : ∀ P ∈ S, ∀ Q ∈ S, ∀ a ∈ Set.Icc (0 : ℝ) 1,
      J (measureConvexMix a P Q) = a * J P + (1 - a) * J Q := by
    intro P hP Q hQ a ha
    let _ := hP.isProbabilityMeasure
    let _ := hQ.isProbabilityMeasure
    exact krylovHorizonResolvent_affine lam T g ha
  exact ⟨fun _ hP _ hQ _ ha => krylovMaximizers_preserves_convexity hconv haff hP hQ ha,
    fun _ hP _ hQ _ ha hmix => krylovMaximizers_isFace haff hP hQ ha hmix⟩

theorem discountedHorizonResolvent_cauchy_tail {E : Type*} [TopologicalSpace E]
    {lam T₁ T₂ : ℝ} (hlam : 0 < lam) (hT : T₁ ≤ T₂) (g : E →ᵇ ℝ) (w : C(ℝ≥0, E)) :
    |discountedHorizonResolvent lam T₂ g w - discountedHorizonResolvent lam T₁ g w| ≤
      ‖g‖ * Real.exp (-lam * T₁) / lam := by
  unfold discountedHorizonResolvent
  have hcont : Continuous (fun u : ℝ => Real.exp (-lam * u) * g (w u.toNNReal)) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (g.continuous.comp (w.continuous.comp continuous_real_toNNReal))
  have hsplit : (∫ u in (0 : ℝ)..T₂, Real.exp (-lam * u) * g (w u.toNNReal)) -
      (∫ u in (0 : ℝ)..T₁, Real.exp (-lam * u) * g (w u.toNNReal)) =
      ∫ u in T₁..T₂, Real.exp (-lam * u) * g (w u.toNNReal) := by
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := volume) 0 T₁)
      (hcont.intervalIntegrable (μ := volume) T₁ T₂)
    linarith
  rw [hsplit, ← Real.norm_eq_abs]
  have h1 : ‖∫ u in T₁..T₂, Real.exp (-lam * u) * g (w u.toNNReal)‖ ≤
      ∫ u in T₁..T₂, ‖Real.exp (-lam * u) * g (w u.toNNReal)‖ :=
    intervalIntegral.norm_integral_le_integral_norm hT
  have h2 : (∫ u in T₁..T₂, ‖Real.exp (-lam * u) * g (w u.toNNReal)‖) ≤
      ∫ u in T₁..T₂, Real.exp (-lam * u) * ‖g‖ := by
    refine intervalIntegral.integral_mono_on hT (hcont.norm.intervalIntegrable T₁ T₂)
      (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        continuous_const).intervalIntegrable T₁ T₂) fun u _ => ?_
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact mul_le_mul_of_nonneg_left (g.norm_coe_le_norm _) (Real.exp_nonneg _)
  have h3 : (∫ u in T₁..T₂, Real.exp (-lam * u) * ‖g‖) =
      ((Real.exp (-lam * T₁) - Real.exp (-lam * T₂)) / lam) * ‖g‖ := by
    rw [intervalIntegral.integral_mul_const, integral_exp_neg_mul hlam.ne' T₁ T₂]
  have h4 : ((Real.exp (-lam * T₁) - Real.exp (-lam * T₂)) / lam) * ‖g‖ ≤
      ‖g‖ * Real.exp (-lam * T₁) / lam := by
    have hle : (Real.exp (-lam * T₁) - Real.exp (-lam * T₂)) / lam ≤
        Real.exp (-lam * T₁) / lam :=
      div_le_div_of_nonneg_right (by linarith [Real.exp_pos (-lam * T₂)]) hlam.le
    calc ((Real.exp (-lam * T₁) - Real.exp (-lam * T₂)) / lam) * ‖g‖
        ≤ (Real.exp (-lam * T₁) / lam) * ‖g‖ := mul_le_mul_of_nonneg_right hle (norm_nonneg g)
      _ = ‖g‖ * Real.exp (-lam * T₁) / lam := by ring
  exact h1.trans (h2.trans (h3.le.trans h4))

theorem martingaleProblem_dynkin_identity {E ι : Type*} [TopologicalSpace E] [MeasurableSpace E]
    {MP : MartingaleProblem E ι} {x0 : E} {P : Measure C(ℝ≥0, E)}
    (hP : IsMartingaleSolution MP x0 P) (f : ι) {s t : ℝ≥0} (hst : s ≤ t)
    (hInt_t : Integrable (fun w : C(ℝ≥0, E) => MP.evalFn f (w t)) P)
    (hInt_s : Integrable (fun w : C(ℝ≥0, E) => MP.evalFn f (w s)) P)
    (hInt_gen :
      Integrable (fun w : C(ℝ≥0, E) => ∫ u in (s : ℝ)..t, MP.genFn f (w u.toNNReal)) P) :
    (∫ w, MP.evalFn f (w t) ∂P) - (∫ w, MP.evalFn f (w s) ∂P) =
      ∫ w, (∫ u in (s : ℝ)..t, MP.genFn f (w u.toNNReal)) ∂P := by
  have hmart := hP.martingale f s t hst 0 Fin.elim0 (fun j => j.elim0)
    (BoundedContinuousFunction.const (Fin 0 → E) (1 : ℝ))
  simp only [BoundedContinuousFunction.const_apply, mul_one] at hmart
  have hInt_ts : Integrable (fun w : C(ℝ≥0, E) => MP.evalFn f (w t) - MP.evalFn f (w s)) P :=
    hInt_t.sub hInt_s
  rw [integral_sub hInt_ts hInt_gen, integral_sub hInt_t hInt_s] at hmart
  linarith

theorem martingaleProblem_harmonic_expectation_eq_init {E ι : Type*}
    [TopologicalSpace E] [MeasurableSpace E] {MP : MartingaleProblem E ι} {x0 : E}
    {P : Measure C(ℝ≥0, E)} (hP : IsMartingaleSolution MP x0 P) (f : ι) (t : ℝ≥0)
    (hharm : ∀ x ∈ MP.stateSet, MP.genFn f x = 0)
    (hInt_t : Integrable (fun w : C(ℝ≥0, E) => MP.evalFn f (w t)) P) :
    (∫ w, MP.evalFn f (w t) ∂P) = MP.evalFn f x0 := by
  let _ := hP.isProbabilityMeasure
  have h0_ae : (fun w : C(ℝ≥0, E) => MP.evalFn f (w 0)) =ᵐ[P] fun _ => MP.evalFn f x0 := by
    filter_upwards [hP.start_ae] with w hw
    simp [hw]
  have hInt_0 : Integrable (fun w : C(ℝ≥0, E) => MP.evalFn f (w 0)) P :=
    (integrable_const (MP.evalFn f x0)).congr h0_ae.symm
  have h0_val : (∫ w, MP.evalFn f (w 0) ∂P) = MP.evalFn f x0 := by
    rw [integral_congr_ae h0_ae, integral_const]
    simp
  have hgen_ae :
      (fun w : C(ℝ≥0, E) => ∫ u in ((0 : ℝ≥0) : ℝ)..t, MP.genFn f (w u.toNNReal)) =ᵐ[P]
        fun _ => (0 : ℝ) := by
    filter_upwards [hP.mem_ae] with w hw
    have hzero : ∀ u : ℝ, MP.genFn f (w u.toNNReal) = 0 := fun u => hharm _ (hw u.toNNReal)
    simp [hzero]
  have hInt_gen :
      Integrable (fun w : C(ℝ≥0, E) => ∫ u in ((0 : ℝ≥0) : ℝ)..t, MP.genFn f (w u.toNNReal)) P :=
    (integrable_const (0 : ℝ)).congr hgen_ae.symm
  have hgen_val :
      (∫ w, (∫ u in ((0 : ℝ≥0) : ℝ)..t, MP.genFn f (w u.toNNReal)) ∂P) = 0 := by
    rw [integral_congr_ae hgen_ae]
    simp
  have hdyn := martingaleProblem_dynkin_identity hP f (show (0 : ℝ≥0) ≤ t from bot_le)
    hInt_t hInt_0 hInt_gen
  rw [h0_val, hgen_val] at hdyn
  linarith

theorem martingaleProblem_harmonic_expectation_eq {E ι : Type*} [TopologicalSpace E]
    [MeasurableSpace E] {MP : MartingaleProblem E ι} {x0 : E}
    {P Q : Measure C(ℝ≥0, E)}
    (hP : IsMartingaleSolution MP x0 P) (hQ : IsMartingaleSolution MP x0 Q)
    (f : ι) (t : ℝ≥0)
    (hharm : ∀ x ∈ MP.stateSet, MP.genFn f x = 0)
    (hIntP : Integrable (fun w : C(ℝ≥0, E) => MP.evalFn f (w t)) P)
    (hIntQ : Integrable (fun w : C(ℝ≥0, E) => MP.evalFn f (w t)) Q) :
    (∫ w, MP.evalFn f (w t) ∂P) = ∫ w, MP.evalFn f (w t) ∂Q :=
  (martingaleProblem_harmonic_expectation_eq_init hP f t hharm hIntP).trans
    (martingaleProblem_harmonic_expectation_eq_init hQ f t hharm hIntQ).symm

theorem martingaleProblem_unique_of_harmonic_separation
    {E ι ι' : Type*} [TopologicalSpace E] [MeasurableSpace E]
    {MP : MartingaleProblem E ι} {x0 : E}
    (f : ι' → ι) (t : ι' → ℝ≥0)
    (hharm : ∀ i : ι', ∀ x ∈ MP.stateSet, MP.genFn (f i) x = 0)
    (hsep : ∀ P Q : Measure C(ℝ≥0, E),
      IsProbabilityMeasure P → IsProbabilityMeasure Q →
      (∀ i : ι', ∫ w, MP.evalFn (f i) (w (t i)) ∂P = ∫ w, MP.evalFn (f i) (w (t i)) ∂Q) →
      P = Q)
    {P Q : Measure C(ℝ≥0, E)}
    (hP : IsMartingaleSolution MP x0 P) (hQ : IsMartingaleSolution MP x0 Q)
    (hIntP : ∀ i : ι', Integrable (fun w : C(ℝ≥0, E) => MP.evalFn (f i) (w (t i))) P)
    (hIntQ : ∀ i : ι', Integrable (fun w : C(ℝ≥0, E) => MP.evalFn (f i) (w (t i))) Q) :
    P = Q :=
  hsep P Q hP.isProbabilityMeasure hQ.isProbabilityMeasure fun i =>
    martingaleProblem_harmonic_expectation_eq hP hQ (f i) (t i) (hharm i) (hIntP i) (hIntQ i)

/-- Source: audiffren_pardoux2013, eq. (1.1), Thm 1. -/
theorem apTruncated_martingaleProblem_unique {K : ℕ} {α lam : ℝ} {x0 : Fin (K + 1) → ℝ}
    {P Q : Measure C(ℝ≥0, Fin (K + 1) → ℝ)}
    (hP : IsMartingaleSolution (apTruncatedMartingaleProblem K α lam) x0 P)
    (hQ : IsMartingaleSolution (apTruncatedMartingaleProblem K α lam) x0 Q) :
    P = Q :=
  Rhone.Diffusion.apTruncatedDiffusionLaw_unique
    ⟨hP.isProbabilityMeasure, hP.start_ae, hP.mem_ae, hP.martingale⟩
    ⟨hQ.isProbabilityMeasure, hQ.start_ae, hQ.mem_ae, hQ.martingale⟩

end KrylovMarkovSelection

section MullerRatchet

open Filter Finset MeasureTheory Set
open scoped BigOperators ENNReal NNReal Topology
open Rhone.Diffusion

noncomputable def haighClassZeroFreq (u s : ℝ) : ℝ :=
  Real.exp (-u / s)

noncomputable def haighClassZeroSize (N u s : ℝ) : ℝ :=
  N * haighClassZeroFreq u s

noncomputable def haighLoadProfile (u s : ℝ) (k : ℕ) : ℝ :=
  Real.exp (-u / s) * (u / s) ^ k / (Nat.factorial k : ℝ)

theorem haighLoadProfile_zero (u s : ℝ) :
    haighLoadProfile u s 0 = haighClassZeroFreq u s := by
  simp [haighLoadProfile, haighClassZeroFreq]

theorem haighLoadProfile_nonneg {u s : ℝ} (hu : 0 ≤ u) (hs : 0 < s) (k : ℕ) :
    0 ≤ haighLoadProfile u s k := by
  unfold haighLoadProfile
  exact div_nonneg (mul_nonneg (Real.exp_nonneg _) (pow_nonneg (div_nonneg hu hs.le) k))
    (Nat.cast_nonneg _)

theorem haighLoadProfile_succ_mul (u s : ℝ) (k : ℕ) :
    ((k + 1 : ℕ) : ℝ) * haighLoadProfile u s (k + 1) = (u / s) * haighLoadProfile u s k := by
  unfold haighLoadProfile
  have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hfac : ((Nat.factorial (k + 1) : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) * (Nat.factorial k : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul]
  rw [hfac, pow_succ]
  field_simp [hk1]

theorem haighLoadProfile_hasSum (u s : ℝ) :
    HasSum (haighLoadProfile u s) 1 := by
  have hexp : HasSum (fun k : ℕ => (u / s) ^ k / (Nat.factorial k : ℝ)) (Real.exp (u / s)) := by
    simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (u / s)
  have hmul := hexp.mul_left (Real.exp (-u / s))
  have hterm : (fun k : ℕ => Real.exp (-u / s) * ((u / s) ^ k / (Nat.factorial k : ℝ))) =
      haighLoadProfile u s := by
    funext k
    simp [haighLoadProfile, mul_div_assoc]
  have hone : Real.exp (-u / s) * Real.exp (u / s) = 1 := by
    rw [← Real.exp_add, neg_div, neg_add_cancel, Real.exp_zero]
  rwa [hterm, hone] at hmul

theorem haighLoadProfile_mem_infiniteSimplex {u s : ℝ} (hu : 0 ≤ u) (hs : 0 < s) :
    haighLoadProfile u s ∈ Rhone.Diffusion.infiniteSimplex :=
  ⟨haighLoadProfile_nonneg hu hs, haighLoadProfile_hasSum u s⟩

theorem haighLoadProfile_mem_apInfiniteStateSet {u s : ℝ} (hu : 0 ≤ u) (hs : 0 < s)
    (α lam : ℝ) :
    haighLoadProfile u s ∈ (apInfiniteMartingaleProblem α lam).stateSet :=
  haighLoadProfile_mem_infiniteSimplex hu hs

theorem haighLoadProfile_firstLoad_hasSum (u s : ℝ) :
    HasSum (fun k : ℕ => (k : ℝ) * haighLoadProfile u s k) (u / s) := by
  have hshift : HasSum (fun k : ℕ => ((k + 1 : ℕ) : ℝ) * haighLoadProfile u s (k + 1)) (u / s) := by
    have h := (haighLoadProfile_hasSum u s).mul_left (u / s)
    simpa only [haighLoadProfile_succ_mul, mul_one] using h
  rw [← hasSum_nat_add_iff' 1]
  simpa only [Finset.sum_range_one, Nat.cast_zero, zero_mul, sub_zero] using hshift

theorem haighLoadProfile_meanLoad {u s : ℝ} (_hu : 0 ≤ u) (_hs : 0 < s) :
    Rhone.Diffusion.meanLoad (haighLoadProfile u s) = u / s :=
  (haighLoadProfile_firstLoad_hasSum u s).tsum_eq

theorem haighLoadProfile_secondLoad_hasSum (u s : ℝ) :
    HasSum (fun k : ℕ => (k : ℝ) ^ 2 * haighLoadProfile u s k) ((u / s) ^ 2 + u / s) := by
  have h1 := (haighLoadProfile_firstLoad_hasSum u s).mul_left (u / s)
  have h0 := (haighLoadProfile_hasSum u s).mul_left (u / s)
  have hadd := h1.add h0
  have hshift :
      HasSum (fun k : ℕ => ((k + 1 : ℕ) : ℝ) ^ 2 * haighLoadProfile u s (k + 1))
        ((u / s) ^ 2 + u / s) := by
    have hfun :
        (fun k : ℕ => ((k + 1 : ℕ) : ℝ) ^ 2 * haighLoadProfile u s (k + 1)) =
          fun k : ℕ =>
            (u / s) * ((k : ℝ) * haighLoadProfile u s k) + (u / s) * haighLoadProfile u s k := by
      funext k
      have hsucc := haighLoadProfile_succ_mul u s k
      calc ((k + 1 : ℕ) : ℝ) ^ 2 * haighLoadProfile u s (k + 1)
          = ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) * haighLoadProfile u s (k + 1)) := by ring
        _ = ((k + 1 : ℕ) : ℝ) * ((u / s) * haighLoadProfile u s k) := by rw [hsucc]
        _ = (u / s) * ((k : ℝ) * haighLoadProfile u s k) + (u / s) * haighLoadProfile u s k := by
            push_cast
            ring
    have hval : (u / s) * (u / s) + (u / s) * 1 = (u / s) ^ 2 + u / s := by ring
    rwa [← hfun, hval] at hadd
  rw [← hasSum_nat_add_iff' 1]
  simpa only [Finset.sum_range_one, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_mul, sub_zero] using hshift

theorem haighLoadProfile_finiteSecondLoad {u s : ℝ} (_hu : 0 ≤ u) (_hs : 0 < s) :
    Rhone.Diffusion.FiniteSecondLoad (haighLoadProfile u s) :=
  (haighLoadProfile_secondLoad_hasSum u s).summable

theorem haighLoadProfile_loadVariance {u s : ℝ} (hu : 0 ≤ u) (hs : 0 < s) :
    Rhone.Diffusion.loadVariance (haighLoadProfile u s) = u / s := by
  have hx := haighLoadProfile_mem_infiniteSimplex hu hs
  have h2 := haighLoadProfile_finiteSecondLoad hu hs
  rw [loadVariance_eq_secondLoad_sub_sq hx h2]
  have hsec : secondLoad (haighLoadProfile u s) = (u / s) ^ 2 + u / s :=
    (haighLoadProfile_secondLoad_hasSum u s).tsum_eq
  rw [hsec, haighLoadProfile_meanLoad hu hs]
  ring

theorem haighLoadProfile_stationary_drift {u s : ℝ} (hu : 0 ≤ u) (hs : 0 < s) (k : ℕ) :
    s * (Rhone.Diffusion.meanLoad (haighLoadProfile u s) - (k : ℝ)) * haighLoadProfile u s k +
        (if k = 0 then 0 else u * haighLoadProfile u s (k - 1)) -
        u * haighLoadProfile u s k = 0 := by
  rw [haighLoadProfile_meanLoad hu hs]
  have hsne : s ≠ 0 := hs.ne'
  cases k with
  | zero =>
    simp only [Nat.cast_zero, sub_zero, ↓reduceIte, add_zero]
    field_simp [hsne]
    ring
  | succ m =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    have hsucc := haighLoadProfile_succ_mul u s m
    have hsmul :
        s * (((m + 1 : ℕ) : ℝ) * haighLoadProfile u s (m + 1)) = u * haighLoadProfile u s m := by
      rw [hsucc]
      field_simp [hsne]
    have hdiv : s * (u / s) = u := mul_div_cancel₀ u hsne
    calc s * (u / s - ((m + 1 : ℕ) : ℝ)) * haighLoadProfile u s (m + 1) +
            u * haighLoadProfile u s m - u * haighLoadProfile u s (m + 1)
        = (s * (u / s) - u) * haighLoadProfile u s (m + 1) +
            (u * haighLoadProfile u s m -
              s * (((m + 1 : ℕ) : ℝ) * haighLoadProfile u s (m + 1))) := by ring
      _ = 0 := by rw [hdiv, hsmul]; ring

theorem haighClassZeroFreq_strictAnti_u {s : ℝ} (hs : 0 < s) :
    StrictAnti fun u => haighClassZeroFreq u s := by
  intro u₁ u₂ hu
  unfold haighClassZeroFreq
  exact Real.exp_lt_exp.mpr (div_lt_div_of_pos_right (neg_lt_neg hu) hs)

theorem haighClassZeroFreq_strictMono_s {u : ℝ} (hu : 0 < u) :
    StrictMonoOn (fun s => haighClassZeroFreq u s) (Set.Ioi 0) := by
  intro s₁ hs₁ s₂ hs₂ hlt
  unfold haighClassZeroFreq
  apply Real.exp_lt_exp.mpr
  rw [neg_div, neg_div]
  exact neg_lt_neg (div_lt_div_of_pos_left hu hs₁ hlt)

theorem haighClassZeroSize_strictMono_N (u : ℝ) {s : ℝ} (_hs : 0 < s) :
    StrictMono fun N => haighClassZeroSize N u s := by
  intro N₁ N₂ hN
  unfold haighClassZeroSize haighClassZeroFreq
  exact mul_lt_mul_of_pos_right hN (Real.exp_pos _)

theorem haighClassZeroSize_strictAnti_u {N s : ℝ} (hN : 0 < N) (hs : 0 < s) :
    StrictAnti fun u => haighClassZeroSize N u s := by
  intro u₁ u₂ hu
  unfold haighClassZeroSize
  exact mul_lt_mul_of_pos_left (haighClassZeroFreq_strictAnti_u hs hu) hN

theorem mullerRatchet_foster_lyapunov_drift {α lam δ : ℝ} (hα : 0 < α) (hlam : 0 < lam)
    (hδ : 0 < δ) {x : ℕ → ℝ} (hx : x ∈ Rhone.Diffusion.infiniteSimplex)
    (h2 : Rhone.Diffusion.FiniteSecondLoad x) (hx0 : δ ≤ x 0) :
    let γ := α * lam / 2
    let K := α * lam * Real.exp (α / 2 * Real.sqrt (4 * lam / (α * δ)))
    0 < γ ∧ 0 < K ∧
      Real.exp (α / 2 * meanLoad x) * (α * lam / 2 - α ^ 2 / 4 * loadVariance x) ≤
        K - γ * Real.exp (α / 2 * meanLoad x) := by
  refine ⟨by positivity, by positivity, ?_⟩
  exact Rhone.Diffusion.apInf_expMean_lyapunov_drift hα hlam hδ hx h2 hx0

theorem mullerRatchet_supermartingale_hitting_bound {v q : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (hv : ∀ n, 0 ≤ v n) (hq : ∀ n, 0 ≤ q n) (hstep : ∀ n, v (n + 1) ≤ v n - c * q n) :
    (∀ N : ℕ, ∑ k ∈ Finset.range N, q k ≤ v 0 / c) ∧
    Summable q ∧
    (∑' k : ℕ, q k ≤ v 0 / c) ∧
    (Antitone q → ∀ n : ℕ, q n ≤ v 0 / (c * (n + 1 : ℝ))) := by
  have htel : ∀ N : ℕ, v N + c * ∑ k ∈ Finset.range N, q k ≤ v 0 := by
    intro N
    induction N with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add]
      linarith [hstep n]
  have hsum : ∀ N : ℕ, ∑ k ∈ Finset.range N, q k ≤ v 0 / c := by
    intro N
    rw [le_div_iff₀ hc]
    linarith [htel N, hv N]
  have hsumm : Summable q := summable_of_sum_range_le hq hsum
  have htsum : ∑' k : ℕ, q k ≤ v 0 / c := Real.tsum_le_of_sum_range_le hq hsum
  refine ⟨hsum, hsumm, htsum, ?_⟩
  intro hanti n
  have hn1 : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  have hlow : (n + 1 : ℝ) * q n ≤ ∑ k ∈ Finset.range (n + 1), q k := by
    calc (n + 1 : ℝ) * q n
        = ∑ _k ∈ Finset.range (n + 1), q n := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      _ ≤ ∑ k ∈ Finset.range (n + 1), q k := by
            refine Finset.sum_le_sum fun k hk => ?_
            exact hanti (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
  have hle : (n + 1 : ℝ) * q n ≤ v 0 / c := hlow.trans (hsum (n + 1))
  rw [le_div_iff₀ (mul_pos hc hn1)]
  have hmul := (le_div_iff₀ hc).mp hle
  linarith

theorem mullerRatchet_lyapunov_return_bound
    {α lam : ℝ} {P : (ℕ → ℝ) → Measure C(ℝ≥0, ℕ → ℝ)}
    (hP : IsAPMarkovFamily α lam P)
    {T₁ T₂ : ℝ≥0} (hT₂ : 0 < T₂) {R p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hp₂1 : p₂ ≤ 1)
    (hreturn : ∀ x ∈ infiniteSimplex, FiniteSecondLoad x →
      ENNReal.ofReal p₁ ≤
        P x {w | apInfClickTime w ≤ (T₁ : ℝ≥0∞) ∨ meanLoad (w T₁) ≤ R})
    (hsublevel : ∀ x ∈ infiniteSimplex, FiniteSecondLoad x → meanLoad x ≤ R →
      ENNReal.ofReal p₂ ≤ P x {w | apInfClickTime w ≤ (T₂ : ℝ≥0∞)})
    {x0 : ℕ → ℝ} (hx0 : x0 ∈ infiniteSimplex) (hx2 : FiniteSecondLoad x0) :
    (∀ n : ℕ, P x0 {w | ((((n : ℝ≥0) * (T₁ + T₂) : ℝ≥0) : ℝ≥0∞) < apInfClickTime w)} ≤
      ENNReal.ofReal ((1 - min (p₁ * p₂) (1 / 2)) ^ n)) ∧
    (∀ᵐ w ∂(P x0), apInfClickTime w < ⊤) ∧
    (∀ η : ℝ, 0 < η → η < -Real.log (1 - min (p₁ * p₂) (1 / 2)) / ((T₁ + T₂ : ℝ≥0) : ℝ) →
      (∫⁻ w, ENNReal.ofReal (Real.exp (η * (apInfClickTime w).toReal)) ∂(P x0)) ≤
        ENNReal.ofReal (Real.exp (η * ((T₁ + T₂ : ℝ≥0) : ℝ)) /
          (1 - Real.exp (η * ((T₁ + T₂ : ℝ≥0) : ℝ)) * (1 - min (p₁ * p₂) (1 / 2))))) ∧
    (∀ η : ℝ, 0 < η → η < -Real.log (1 - min (p₁ * p₂) (1 / 2)) / ((T₁ + T₂ : ℝ≥0) : ℝ) →
      (∫⁻ w, ENNReal.ofReal (apInfClickTime w).toReal ∂(P x0)) ≤
        ENNReal.ofReal ((1 / η) * (Real.exp (η * ((T₁ + T₂ : ℝ≥0) : ℝ)) /
          (1 - Real.exp (η * ((T₁ + T₂ : ℝ≥0) : ℝ)) * (1 - min (p₁ * p₂) (1 / 2)))))) := by
  have hbase := hP.click_exp_moment_of_lyapunov_return hT₂ hp₁ hp₂ hp₂1 hreturn hsublevel hx0 hx2
  refine ⟨hbase.1, hbase.2.1, hbase.2.2, ?_⟩
  intro η hη hηlt
  have hexp := hbase.2.2 η hη hηlt
  have hinv_nn : 0 ≤ (1 : ℝ) / η := by positivity
  have hpt : ∀ w : C(ℝ≥0, ℕ → ℝ),
      ENNReal.ofReal (apInfClickTime w).toReal ≤
        ENNReal.ofReal (1 / η) * ENNReal.ofReal (Real.exp (η * (apInfClickTime w).toReal)) := by
    intro w
    rw [← ENNReal.ofReal_mul hinv_nn]
    apply ENNReal.ofReal_le_ofReal
    have hlin : η * (apInfClickTime w).toReal ≤ Real.exp (η * (apInfClickTime w).toReal) := by
      linarith [Real.add_one_le_exp (η * (apInfClickTime w).toReal)]
    calc (apInfClickTime w).toReal
        = (1 / η) * (η * (apInfClickTime w).toReal) := by field_simp [hη.ne']
      _ ≤ (1 / η) * Real.exp (η * (apInfClickTime w).toReal) :=
          mul_le_mul_of_nonneg_left hlin hinv_nn
  calc ∫⁻ w, ENNReal.ofReal (apInfClickTime w).toReal ∂(P x0)
      ≤ ∫⁻ w, ENNReal.ofReal (1 / η) *
          ENNReal.ofReal (Real.exp (η * (apInfClickTime w).toReal)) ∂(P x0) :=
        lintegral_mono hpt
    _ = ENNReal.ofReal (1 / η) *
          ∫⁻ w, ENNReal.ofReal (Real.exp (η * (apInfClickTime w).toReal)) ∂(P x0) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (1 / η) *
          ENNReal.ofReal (Real.exp (η * ((T₁ + T₂ : ℝ≥0) : ℝ)) /
            (1 - Real.exp (η * ((T₁ + T₂ : ℝ≥0) : ℝ)) * (1 - min (p₁ * p₂) (1 / 2)))) :=
        mul_le_mul_right hexp _
    _ = ENNReal.ofReal ((1 / η) * (Real.exp (η * ((T₁ + T₂ : ℝ≥0) : ℝ)) /
          (1 - Real.exp (η * ((T₁ + T₂ : ℝ≥0) : ℝ)) * (1 - min (p₁ * p₂) (1 / 2))))) :=
        (ENNReal.ofReal_mul hinv_nn).symm

noncomputable def cycleClickHazard (T₁ T₂ : ℝ≥0) (p₁ p₂ : ℝ) : ℝ :=
  -Real.log (1 - min (p₁ * p₂) (1 / 2)) / ((T₁ + T₂ : ℝ≥0) : ℝ)

theorem cycleClickHazard_pos {T₁ T₂ : ℝ≥0} (hT₂ : 0 < T₂) {p₁ p₂ : ℝ} (hp₁ : 0 < p₁)
    (hp₂ : 0 < p₂) :
    0 < cycleClickHazard T₁ T₂ p₁ p₂ := by
  unfold cycleClickHazard
  have hTpos : (0 : ℝ) < ((T₁ + T₂ : ℝ≥0) : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le hT₂ le_add_self)
  have hp0 : 0 < min (p₁ * p₂) (1 / 2 : ℝ) := lt_min (mul_pos hp₁ hp₂) (by norm_num)
  have hp1 : min (p₁ * p₂) (1 / 2 : ℝ) < 1 :=
    lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hlog : Real.log (1 - min (p₁ * p₂) (1 / 2 : ℝ)) < 0 :=
    Real.log_neg (by linarith) (by linarith)
  exact div_pos (neg_pos.mpr hlog) hTpos

theorem mullerRatchet_click_hazard_bound
    {α lam : ℝ} {P : (ℕ → ℝ) → Measure C(ℝ≥0, ℕ → ℝ)}
    (hP : IsAPMarkovFamily α lam P)
    {T₁ T₂ : ℝ≥0} (hT₂ : 0 < T₂) {R p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hp₂1 : p₂ ≤ 1)
    (hreturn : ∀ x ∈ infiniteSimplex, FiniteSecondLoad x →
      ENNReal.ofReal p₁ ≤
        P x {w | apInfClickTime w ≤ (T₁ : ℝ≥0∞) ∨ meanLoad (w T₁) ≤ R})
    (hsublevel : ∀ x ∈ infiniteSimplex, FiniteSecondLoad x → meanLoad x ≤ R →
      ENNReal.ofReal p₂ ≤ P x {w | apInfClickTime w ≤ (T₂ : ℝ≥0∞)})
    {x0 : ℕ → ℝ} (hx0 : x0 ∈ infiniteSimplex) (hx2 : FiniteSecondLoad x0) (n : ℕ) :
    P x0 {w | ((((n : ℝ≥0) * (T₁ + T₂) : ℝ≥0) : ℝ≥0∞) < apInfClickTime w)} ≤
      ENNReal.ofReal (Real.exp (-cycleClickHazard T₁ T₂ p₁ p₂ *
        ((n : ℝ) * ((T₁ + T₂ : ℝ≥0) : ℝ)))) := by
  have htail :=
    (hP.click_exp_moment_of_lyapunov_return hT₂ hp₁ hp₂ hp₂1 hreturn hsublevel hx0 hx2).1 n
  have hTpos : (0 : ℝ) < ((T₁ + T₂ : ℝ≥0) : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le hT₂ le_add_self)
  have hp1 : min (p₁ * p₂) (1 / 2 : ℝ) < 1 :=
    lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hsub_pos : 0 < 1 - min (p₁ * p₂) (1 / 2 : ℝ) := by linarith
  have heq :
      Real.exp (-cycleClickHazard T₁ T₂ p₁ p₂ * ((n : ℝ) * ((T₁ + T₂ : ℝ≥0) : ℝ))) =
        (1 - min (p₁ * p₂) (1 / 2 : ℝ)) ^ n := by
    unfold cycleClickHazard
    have harg :
        -(-Real.log (1 - min (p₁ * p₂) (1 / 2 : ℝ)) / ((T₁ + T₂ : ℝ≥0) : ℝ)) *
            ((n : ℝ) * ((T₁ + T₂ : ℝ≥0) : ℝ)) =
          (n : ℝ) * Real.log (1 - min (p₁ * p₂) (1 / 2 : ℝ)) := by
      field_simp [hTpos.ne']
    rw [harg, Real.exp_nat_mul, Real.exp_log hsub_pos]
  rwa [heq]

/-- Source: etheridge_etal2007. -/
noncomputable def epwRegimeParam (N u s : ℝ) : ℝ :=
  s * haighClassZeroSize N u s

theorem epwRegimeParam_wf_scaling_invariant (N u s : ℝ) {k : ℝ} (hk : k ≠ 0) :
    epwRegimeParam (k * N) (u / k) (s / k) = epwRegimeParam N u s := by
  unfold epwRegimeParam haighClassZeroSize haighClassZeroFreq
  have hdiv : -(u / k) / (s / k) = -u / s := by
    rw [neg_div, neg_div, div_div_div_cancel_right₀ hk]
  rw [hdiv]
  field_simp [hk]

theorem epwRegimeParam_pos {N s : ℝ} (u : ℝ) (hN : 0 < N) (hs : 0 < s) :
    0 < epwRegimeParam N u s := by
  unfold epwRegimeParam haighClassZeroSize haighClassZeroFreq
  exact mul_pos hs (mul_pos hN (Real.exp_pos _))

theorem epwRegimeParam_strictMono_N (u : ℝ) {s : ℝ} (hs : 0 < s) :
    StrictMono fun N => epwRegimeParam N u s := by
  intro N₁ N₂ hN
  unfold epwRegimeParam
  exact mul_lt_mul_of_pos_left (haighClassZeroSize_strictMono_N u hs hN) hs

theorem epwRegimeParam_strictAnti_u {N s : ℝ} (hN : 0 < N) (hs : 0 < s) :
    StrictAnti fun u => epwRegimeParam N u s := by
  intro u₁ u₂ hu
  unfold epwRegimeParam
  exact mul_lt_mul_of_pos_left (haighClassZeroSize_strictAnti_u hN hs hu) hs

theorem epwRegimeParam_strictMono_s {N u : ℝ} (hN : 0 < N) (hu : 0 ≤ u) :
    StrictMonoOn (fun s => epwRegimeParam N u s) (Set.Ioi 0) := by
  intro s₁ hs₁ s₂ hs₂ hlt
  unfold epwRegimeParam haighClassZeroSize haighClassZeroFreq
  have hmul : s₁ * N < s₂ * N := mul_lt_mul_of_pos_right hlt hN
  have hexp : Real.exp (-u / s₁) ≤ Real.exp (-u / s₂) := by
    apply Real.exp_le_exp.mpr
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left hu hs₁ hlt.le
  calc s₁ * (N * Real.exp (-u / s₁))
      = (s₁ * N) * Real.exp (-u / s₁) := by ring
    _ < (s₂ * N) * Real.exp (-u / s₁) := mul_lt_mul_of_pos_right hmul (Real.exp_pos _)
    _ ≤ (s₂ * N) * Real.exp (-u / s₂) :=
        mul_le_mul_of_nonneg_left hexp (mul_pos hs₂ hN).le
    _ = s₂ * (N * Real.exp (-u / s₂)) := by ring

/-- Source: etheridge_etal2007. -/
noncomputable def epwClickRate (N u s c : ℝ) : ℝ :=
  s * Real.exp (-c * epwRegimeParam N u s)

theorem epwClickRate_pos (N u c : ℝ) {s : ℝ} (hs : 0 < s) :
    0 < epwClickRate N u s c :=
  mul_pos hs (Real.exp_pos _)

theorem epwClickRate_strictMono_u {N s c : ℝ} (hN : 0 < N) (hs : 0 < s) (hc : 0 < c) :
    StrictMono fun u => epwClickRate N u s c := by
  intro u₁ u₂ hu
  unfold epwClickRate
  apply mul_lt_mul_of_pos_left _ hs
  apply Real.exp_lt_exp.mpr
  have hanti := epwRegimeParam_strictAnti_u hN hs hu
  nlinarith

theorem epwClickRate_strictAnti_N (u : ℝ) {s c : ℝ} (hs : 0 < s) (hc : 0 < c) :
    StrictAnti fun N => epwClickRate N u s c := by
  intro N₁ N₂ hN
  unfold epwClickRate
  apply mul_lt_mul_of_pos_left _ hs
  apply Real.exp_lt_exp.mpr
  have hmono := epwRegimeParam_strictMono_N u hs hN
  nlinarith

theorem epwClickRate_kramers_lower {N u s c γ : ℝ} (hs : 0 < s) (hc : 0 < c)
    (hγ : epwRegimeParam N u s ≤ γ) :
    s * Real.exp (-c * γ) ≤ epwClickRate N u s c := by
  unfold epwClickRate
  apply mul_le_mul_of_nonneg_left _ hs.le
  apply Real.exp_le_exp.mpr
  nlinarith

theorem epwClickRate_kramers_envelope {N u s c γ₁ γ₂ : ℝ} (hs : 0 < s) (hc : 0 < c)
    (hlo : γ₁ ≤ epwRegimeParam N u s) (hhi : epwRegimeParam N u s ≤ γ₂) :
    s * Real.exp (-c * γ₂) ≤ epwClickRate N u s c ∧
      epwClickRate N u s c ≤ s * Real.exp (-c * γ₁) := by
  refine ⟨epwClickRate_kramers_lower hs hc hhi, ?_⟩
  unfold epwClickRate
  apply mul_le_mul_of_nonneg_left _ hs.le
  apply Real.exp_le_exp.mpr
  nlinarith

theorem epwClickRate_slow_regime_superpoly (u : ℝ) {s c : ℝ} (hs : 0 < s) (hc : 0 < c) (m : ℕ) :
    Filter.Tendsto (fun N : ℝ => (epwRegimeParam N u s) ^ m * epwClickRate N u s c)
      Filter.atTop (nhds 0) := by
  have hca : 0 < c * (s * haighClassZeroFreq u s) :=
    mul_pos hc (mul_pos hs (Real.exp_pos _))
  have hlin :
      Filter.Tendsto (fun N : ℝ => c * epwRegimeParam N u s) Filter.atTop Filter.atTop := by
    have h := Filter.Tendsto.const_mul_atTop hca tendsto_id
    exact h.congr fun N => by
      unfold epwRegimeParam haighClassZeroSize
      dsimp
      ring
  have hpow :
      Filter.Tendsto
        (fun N : ℝ => (c * epwRegimeParam N u s) ^ m *
          Real.exp (-(c * epwRegimeParam N u s)))
        Filter.atTop (nhds 0) :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero m).comp hlin
  have hscaled := hpow.const_mul (s / c ^ m)
  have hfun :
      (fun N : ℝ => (s / c ^ m) * ((c * epwRegimeParam N u s) ^ m *
        Real.exp (-(c * epwRegimeParam N u s)))) =
      fun N : ℝ => (epwRegimeParam N u s) ^ m * epwClickRate N u s c := by
    funext N
    unfold epwClickRate
    have hcm : c ^ m ≠ 0 := pow_ne_zero m hc.ne'
    rw [mul_pow, neg_mul]
    field_simp [hcm]
  simpa only [hfun, mul_zero] using hscaled

theorem epw_click_regime_contrast {N₁ u₁ N₂ u₂ s c γ₁ γ₂ : ℝ} (hs : 0 < s) (hc : 0 < c)
    (h₁ : epwRegimeParam N₁ u₁ s ≤ γ₁) (h₂ : γ₂ ≤ epwRegimeParam N₂ u₂ s) :
    Real.exp (c * (γ₂ - γ₁)) ≤ epwClickRate N₁ u₁ s c / epwClickRate N₂ u₂ s c := by
  unfold epwClickRate
  have hdiv :
      (s * Real.exp (-c * epwRegimeParam N₁ u₁ s)) /
          (s * Real.exp (-c * epwRegimeParam N₂ u₂ s)) =
        Real.exp (c * (epwRegimeParam N₂ u₂ s - epwRegimeParam N₁ u₁ s)) := by
    rw [mul_div_mul_left _ _ hs.ne', ← Real.exp_sub]
    congr 1
    ring
  rw [hdiv]
  apply Real.exp_le_exp.mpr
  nlinarith

theorem girsanov_ratchet_real_witness :
    let x : Fin 4 → ℝ := ![1 / 2, 1 / 4, 1 / 2, 3 / 4]
    let dt : Fin 4 → ℝ≥0 :=
      ![⟨1 / 10, by norm_num⟩, ⟨1 / 10, by norm_num⟩,
        ⟨1 / 10, by norm_num⟩, ⟨1 / 10, by norm_num⟩]
    wfGirsanovAction (1 / 5) x dt = 7 / 2000 ∧
      wfGirsanovAction (1 / 5) x dt / 4 < 1 / 1000 ∧
      1 < epwRegimeParam 5000 (3 / 5) (1 / 10) ∧
      epwRegimeParam 5000 (3 / 5) (1 / 10) < 5 / 4 ∧
      16 < epwRegimeParam 10000 (2 / 5) (1 / 10) ∧
      ∀ c : ℝ, 0 < c →
        Real.exp (c * (59 / 4)) ≤
          epwClickRate 5000 (3 / 5) (1 / 10) c / epwClickRate 10000 (2 / 5) (1 / 10) c := by
  intro x dt
  obtain ⟨hwf, _, hwf_lt, hsafe6, hsafe4, hlo1, hhi1, hlo2, _⟩ := girsanov_ratchet_rational_witness
  let xQ : Fin 4 → ℚ := ![1 / 2, 1 / 4, 1 / 2, 3 / 4]
  let dtQ : Fin 4 → ℚ := ![1 / 10, 1 / 10, 1 / 10, 1 / 10]
  have hdtQ : ∀ k, 0 ≤ dtQ k := fun k => by fin_cases k <;> norm_num [dtQ]
  have hwf_cast := wfGirsanovActionQ_cast_eq (1 / 5) xQ dtQ hdtQ
  have hx_eq : (fun k : Fin 4 => (xQ k : ℝ)) = x := by
    funext k
    fin_cases k <;> norm_num [xQ, x]
  have hdt_eq :
      (fun k : Fin 4 => (⟨(dtQ k : ℝ), Rat.cast_nonneg.mpr (hdtQ k)⟩ : ℝ≥0)) = dt := by
    funext k
    fin_cases k <;> ext <;> norm_num [dtQ, dt]
  have hlist_x : List.ofFn xQ = [1 / 2, 1 / 4, 1 / 2, 3 / 4] := rfl
  have hlist_dt : List.ofFn dtQ = [1 / 10, 1 / 10, 1 / 10, 1 / 10] := rfl
  have hwf_real : wfGirsanovAction (1 / 5) x dt = 7 / 2000 := by
    rw [← hx_eq, ← hdt_eq, show (1 / 5 : ℝ) = ((1 / 5 : ℚ) : ℝ) by norm_num, ← hwf_cast,
      hlist_x, hlist_dt, hwf]
    norm_num
  have hwf_div_lt : wfGirsanovAction (1 / 5) x dt / 4 < 1 / 1000 := by
    rw [hwf_real]
    norm_num
  have hexp6_up : Real.exp 6 ≤ (expUpperQ 6 14 : ℝ) := by
    simpa using expUpperSafeQ_sound hsafe6
  have hexp6_lo : (expTaylorQ 6 14 : ℝ) ≤ Real.exp 6 := by
    simpa using expTaylorQ_le_exp (by norm_num : (0 : ℚ) ≤ 6) 14
  have hexp4_up : Real.exp 4 ≤ (expUpperQ 4 10 : ℝ) := by
    simpa using expUpperSafeQ_sound hsafe4
  have hlo1_r : (1 : ℝ) < 500 / (expUpperQ 6 14 : ℝ) := by exact_mod_cast hlo1
  have hhi1_r : (500 : ℝ) / (expTaylorQ 6 14 : ℝ) < 5 / 4 := by
    have h : (((500 : ℚ) / expTaylorQ 6 14 : ℚ) : ℝ) < ((5 / 4 : ℚ) : ℝ) :=
      Rat.cast_lt.mpr hhi1
    simpa using h
  have hlo2_r : (16 : ℝ) < 1000 / (expUpperQ 4 10 : ℝ) := by exact_mod_cast hlo2
  have hγ1_eq : epwRegimeParam 5000 (3 / 5) (1 / 10) = 500 / Real.exp 6 := by
    unfold epwRegimeParam haighClassZeroSize haighClassZeroFreq
    rw [show -(3 / 5 : ℝ) / (1 / 10 : ℝ) = -(6 : ℝ) by norm_num, Real.exp_neg]
    ring
  have hγ2_eq : epwRegimeParam 10000 (2 / 5) (1 / 10) = 1000 / Real.exp 4 := by
    unfold epwRegimeParam haighClassZeroSize haighClassZeroFreq
    rw [show -(2 / 5 : ℝ) / (1 / 10 : ℝ) = -(4 : ℝ) by norm_num, Real.exp_neg]
    ring
  have hγ1_lo : 1 < epwRegimeParam 5000 (3 / 5) (1 / 10) := by
    rw [hγ1_eq]
    exact hlo1_r.trans_le
      (div_le_div_of_nonneg_left (by norm_num) (Real.exp_pos 6) hexp6_up)
  have hγ1_hi : epwRegimeParam 5000 (3 / 5) (1 / 10) < 5 / 4 := by
    rw [hγ1_eq]
    have ht_pos : (0 : ℝ) < (expTaylorQ 6 14 : ℝ) := by
      have : (0 : ℚ) < expTaylorQ 6 14 := by decide +kernel
      exact_mod_cast this
    exact (div_le_div_of_nonneg_left (by norm_num) ht_pos hexp6_lo).trans_lt hhi1_r
  have hγ2_lo : 16 < epwRegimeParam 10000 (2 / 5) (1 / 10) := by
    rw [hγ2_eq]
    exact hlo2_r.trans_le
      (div_le_div_of_nonneg_left (by norm_num) (Real.exp_pos 4) hexp4_up)
  refine ⟨hwf_real, hwf_div_lt, hγ1_lo, hγ1_hi, hγ2_lo, fun c hc => ?_⟩
  have hcon := epw_click_regime_contrast (by norm_num : (0 : ℝ) < 1 / 10) hc hγ1_hi.le hγ2_lo.le
  simpa [show (16 : ℝ) - 5 / 4 = 59 / 4 by norm_num] using hcon

end MullerRatchet

end Rhone.Diffusion.MullerRatchet.Girsanov
