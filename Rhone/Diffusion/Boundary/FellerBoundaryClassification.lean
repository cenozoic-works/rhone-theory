/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Feller boundary classification for one-dimensional diffusions

Source: feller1952, sec. 2; ewens2004, ch. 4–5; karlin_taylor1981, ch. 15; crow_kimura1970, ch. 8–9.
-/

@[expose] public section

namespace Rhone.Diffusion

open Set Filter Topology MeasureTheory
open scoped ENNReal

structure DiffCoeff1D where
  a : ℝ → ℝ
  b : ℝ → ℝ

noncomputable def scaleDensity (c : DiffCoeff1D) (x : ℝ) : ℝ :=
  Real.exp (-∫ y in (1 / 2 : ℝ)..x, 2 * c.a y / c.b y)

noncomputable def scaleFunc (c : DiffCoeff1D) (x : ℝ) : ℝ :=
  ∫ y in (1 / 2 : ℝ)..x, scaleDensity c y

noncomputable def speedDensity (c : DiffCoeff1D) (x : ℝ) : ℝ :=
  (c.b x * scaleDensity c x)⁻¹

noncomputable def scaleInt0 (c : DiffCoeff1D) : ℝ≥0∞ :=
  ∫⁻ x in Ioo (0 : ℝ) (1 / 2), ENNReal.ofReal (scaleDensity c x)

noncomputable def speedInt0 (c : DiffCoeff1D) : ℝ≥0∞ :=
  ∫⁻ x in Ioo (0 : ℝ) (1 / 2), ENNReal.ofReal (speedDensity c x)

noncomputable def fellerSigma0 (c : DiffCoeff1D) : ℝ≥0∞ :=
  ∫⁻ x in Ioo (0 : ℝ) (1 / 2),
    ENNReal.ofReal (scaleDensity c x) *
      ∫⁻ y in Ioo x (1 / 2), ENNReal.ofReal (speedDensity c y)

noncomputable def fellerN0 (c : DiffCoeff1D) : ℝ≥0∞ :=
  ∫⁻ x in Ioo (0 : ℝ) (1 / 2),
    ENNReal.ofReal (speedDensity c x) *
      ∫⁻ y in Ioo x (1 / 2), ENNReal.ofReal (scaleDensity c y)

noncomputable def scaleInt1 (c : DiffCoeff1D) : ℝ≥0∞ :=
  ∫⁻ x in Ioo (1 / 2 : ℝ) 1, ENNReal.ofReal (scaleDensity c x)

noncomputable def speedInt1 (c : DiffCoeff1D) : ℝ≥0∞ :=
  ∫⁻ x in Ioo (1 / 2 : ℝ) 1, ENNReal.ofReal (speedDensity c x)

noncomputable def fellerSigma1 (c : DiffCoeff1D) : ℝ≥0∞ :=
  ∫⁻ x in Ioo (1 / 2 : ℝ) 1,
    ENNReal.ofReal (scaleDensity c x) *
      ∫⁻ y in Ioo (1 / 2 : ℝ) x, ENNReal.ofReal (speedDensity c y)

noncomputable def fellerN1 (c : DiffCoeff1D) : ℝ≥0∞ :=
  ∫⁻ x in Ioo (1 / 2 : ℝ) 1,
    ENNReal.ofReal (speedDensity c x) *
      ∫⁻ y in Ioo (1 / 2 : ℝ) x, ENNReal.ofReal (scaleDensity c y)

theorem scaleDensity_pos (c : DiffCoeff1D) (x : ℝ) : 0 < scaleDensity c x :=
  Real.exp_pos _

theorem scaleDensity_half (c : DiffCoeff1D) : scaleDensity c (1 / 2) = 1 := by
  simp [scaleDensity]

theorem scaleFunc_half (c : DiffCoeff1D) : scaleFunc c (1 / 2) = 0 := by
  simp [scaleFunc]

theorem speedDensity_pos {c : DiffCoeff1D} {x : ℝ} (hb : 0 < c.b x) :
    0 < speedDensity c x :=
  inv_pos.mpr (mul_pos hb (scaleDensity_pos c x))

inductive FellerBoundaryClass
  | regular
  | exit
  | entrance
  | natural
  deriving DecidableEq, Repr

def HasFellerClass0 (c : DiffCoeff1D) : FellerBoundaryClass → Prop
  | .regular => fellerSigma0 c < ⊤ ∧ fellerN0 c < ⊤
  | .exit => fellerSigma0 c < ⊤ ∧ fellerN0 c = ⊤
  | .entrance => fellerSigma0 c = ⊤ ∧ fellerN0 c < ⊤
  | .natural => fellerSigma0 c = ⊤ ∧ fellerN0 c = ⊤

def HasFellerClass1 (c : DiffCoeff1D) : FellerBoundaryClass → Prop
  | .regular => fellerSigma1 c < ⊤ ∧ fellerN1 c < ⊤
  | .exit => fellerSigma1 c < ⊤ ∧ fellerN1 c = ⊤
  | .entrance => fellerSigma1 c = ⊤ ∧ fellerN1 c < ⊤
  | .natural => fellerSigma1 c = ⊤ ∧ fellerN1 c = ⊤

theorem existsUnique_hasFellerClass0 (c : DiffCoeff1D) :
    ∃! cls, HasFellerClass0 c cls := by
  rcases eq_or_lt_of_le (le_top : fellerSigma0 c ≤ ⊤) with hS | hS <;>
  rcases eq_or_lt_of_le (le_top : fellerN0 c ≤ ⊤) with hN | hN
  · refine ⟨.natural, ⟨hS, hN⟩, ?_⟩
    rintro (_ | _ | _ | _) ⟨h1, h2⟩ <;> simp_all
  · refine ⟨.entrance, ⟨hS, hN⟩, ?_⟩
    rintro (_ | _ | _ | _) ⟨h1, h2⟩ <;> simp_all
  · refine ⟨.exit, ⟨hS, hN⟩, ?_⟩
    rintro (_ | _ | _ | _) ⟨h1, h2⟩ <;> simp_all
  · refine ⟨.regular, ⟨hS, hN⟩, ?_⟩
    rintro (_ | _ | _ | _) ⟨h1, h2⟩ <;> simp_all

theorem existsUnique_hasFellerClass1 (c : DiffCoeff1D) :
    ∃! cls, HasFellerClass1 c cls := by
  rcases eq_or_lt_of_le (le_top : fellerSigma1 c ≤ ⊤) with hS | hS <;>
  rcases eq_or_lt_of_le (le_top : fellerN1 c ≤ ⊤) with hN | hN
  · refine ⟨.natural, ⟨hS, hN⟩, ?_⟩
    rintro (_ | _ | _ | _) ⟨h1, h2⟩ <;> simp_all
  · refine ⟨.entrance, ⟨hS, hN⟩, ?_⟩
    rintro (_ | _ | _ | _) ⟨h1, h2⟩ <;> simp_all
  · refine ⟨.exit, ⟨hS, hN⟩, ?_⟩
    rintro (_ | _ | _ | _) ⟨h1, h2⟩ <;> simp_all
  · refine ⟨.regular, ⟨hS, hN⟩, ?_⟩
    rintro (_ | _ | _ | _) ⟨h1, h2⟩ <;> simp_all

def reflectCoeff (c : DiffCoeff1D) : DiffCoeff1D where
  a := fun x => -c.a (1 - x)
  b := fun x => c.b (1 - x)

theorem reflectCoeff_reflectCoeff (c : DiffCoeff1D) :
    reflectCoeff (reflectCoeff c) = c := by
  cases c
  simp [reflectCoeff]

private theorem setLIntegral_comp_one_sub (g : ℝ → ℝ≥0∞) (a b : ℝ) :
    ∫⁻ x in Ioo a b, g (1 - x) = ∫⁻ u in Ioo (1 - b) (1 - a), g u := by
  have hmp : Measure.map (fun x : ℝ => 1 - x) volume = volume :=
    (Measure.measurePreserving_sub_left volume (1 : ℝ)).map_eq
  have hemb : MeasurableEmbedding (fun x : ℝ => 1 - x) :=
    (MeasurableEquiv.subLeft (1 : ℝ)).measurableEmbedding
  calc
    ∫⁻ x in Ioo a b, g (1 - x)
      = ∫⁻ x, (Ioo a b).indicator (fun x => g (1 - x)) x :=
          (lintegral_indicator measurableSet_Ioo _).symm
    _ = ∫⁻ x, (Ioo (1 - b) (1 - a)).indicator g (1 - x) := by
          congr 1
          funext x
          by_cases hx : x ∈ Ioo a b
          · have hx' : 1 - x ∈ Ioo (1 - b) (1 - a) := ⟨by linarith [hx.2], by linarith [hx.1]⟩
            simp [hx, hx']
          · have hx' : 1 - x ∉ Ioo (1 - b) (1 - a) := fun h =>
              hx ⟨by linarith [h.2], by linarith [h.1]⟩
            simp [hx, hx']
    _ = ∫⁻ u, (Ioo (1 - b) (1 - a)).indicator g u ∂(Measure.map (fun x : ℝ => 1 - x) volume) :=
          (hemb.lintegral_map _).symm
    _ = ∫⁻ u in Ioo (1 - b) (1 - a), g u := by
          rw [hmp, lintegral_indicator measurableSet_Ioo]

theorem scaleDensity_reflectCoeff (c : DiffCoeff1D) (x : ℝ) :
    scaleDensity (reflectCoeff c) x = scaleDensity c (1 - x) := by
  unfold scaleDensity reflectCoeff
  congr 2
  have h1 : (fun y : ℝ => 2 * -c.a (1 - y) / c.b (1 - y)) =
      fun y => -(2 * c.a (1 - y) / c.b (1 - y)) := by
    funext y
    ring
  rw [h1, intervalIntegral.integral_neg,
    intervalIntegral.integral_comp_sub_left (fun u => 2 * c.a u / c.b u) (1 : ℝ),
    ← intervalIntegral.integral_symm]
  norm_num

theorem speedDensity_reflectCoeff (c : DiffCoeff1D) (x : ℝ) :
    speedDensity (reflectCoeff c) x = speedDensity c (1 - x) := by
  rw [speedDensity, speedDensity, scaleDensity_reflectCoeff]
  rfl

theorem scaleInt0_reflectCoeff (c : DiffCoeff1D) :
    scaleInt0 (reflectCoeff c) = scaleInt1 c := by
  unfold scaleInt0 scaleInt1
  have h := setLIntegral_comp_one_sub (fun u => ENNReal.ofReal (scaleDensity c u)) 0 (1 / 2)
  norm_num at h
  simpa [scaleDensity_reflectCoeff] using h

theorem speedInt0_reflectCoeff (c : DiffCoeff1D) :
    speedInt0 (reflectCoeff c) = speedInt1 c := by
  unfold speedInt0 speedInt1
  have h := setLIntegral_comp_one_sub (fun u => ENNReal.ofReal (speedDensity c u)) 0 (1 / 2)
  norm_num at h
  simpa [speedDensity_reflectCoeff] using h

theorem fellerSigma0_reflectCoeff (c : DiffCoeff1D) :
    fellerSigma0 (reflectCoeff c) = fellerSigma1 c := by
  unfold fellerSigma0 fellerSigma1
  have h := setLIntegral_comp_one_sub
    (fun u => ENNReal.ofReal (scaleDensity c u) *
      ∫⁻ y in Ioo (1 / 2 : ℝ) u, ENNReal.ofReal (speedDensity c y)) 0 (1 / 2)
  norm_num at h
  rw [← h]
  refine setLIntegral_congr_fun measurableSet_Ioo fun x _ => ?_
  rw [scaleDensity_reflectCoeff]
  congr 1
  have h' := setLIntegral_comp_one_sub (fun u => ENNReal.ofReal (speedDensity c u)) x (1 / 2)
  norm_num at h'
  simpa [speedDensity_reflectCoeff] using h'

theorem fellerN0_reflectCoeff (c : DiffCoeff1D) :
    fellerN0 (reflectCoeff c) = fellerN1 c := by
  unfold fellerN0 fellerN1
  have h := setLIntegral_comp_one_sub
    (fun u => ENNReal.ofReal (speedDensity c u) *
      ∫⁻ y in Ioo (1 / 2 : ℝ) u, ENNReal.ofReal (scaleDensity c y)) 0 (1 / 2)
  norm_num at h
  rw [← h]
  refine setLIntegral_congr_fun measurableSet_Ioo fun x _ => ?_
  rw [speedDensity_reflectCoeff]
  congr 1
  have h' := setLIntegral_comp_one_sub (fun u => ENNReal.ofReal (scaleDensity c u)) x (1 / 2)
  norm_num at h'
  simpa [scaleDensity_reflectCoeff] using h'

theorem hasFellerClass1_iff_hasFellerClass0_reflectCoeff (c : DiffCoeff1D)
    (cls : FellerBoundaryClass) :
    HasFellerClass1 c cls ↔ HasFellerClass0 (reflectCoeff c) cls := by
  cases cls <;>
    simp [HasFellerClass0, HasFellerClass1, fellerSigma0_reflectCoeff, fellerN0_reflectCoeff]

private theorem fellerDouble0_le_mul (f g : ℝ → ℝ≥0∞) (hg : ∫⁻ y in Ioo (0 : ℝ) (1 / 2), g y < ⊤) :
    (∫⁻ x in Ioo (0 : ℝ) (1 / 2), f x * ∫⁻ y in Ioo x (1 / 2), g y) ≤
      (∫⁻ x in Ioo (0 : ℝ) (1 / 2), f x) * (∫⁻ y in Ioo (0 : ℝ) (1 / 2), g y) := by
  calc
    (∫⁻ x in Ioo (0 : ℝ) (1 / 2), f x * ∫⁻ y in Ioo x (1 / 2), g y)
      ≤ ∫⁻ x in Ioo (0 : ℝ) (1 / 2), f x * ∫⁻ y in Ioo (0 : ℝ) (1 / 2), g y := by
          refine setLIntegral_mono' measurableSet_Ioo fun x hx => ?_
          exact mul_le_mul' le_rfl (lintegral_mono_set (Ioo_subset_Ioo hx.1.le le_rfl))
    _ = (∫⁻ x in Ioo (0 : ℝ) (1 / 2), f x) * (∫⁻ y in Ioo (0 : ℝ) (1 / 2), g y) :=
          lintegral_mul_const' _ _ hg.ne

theorem fellerSigma0_le_scaleInt0_mul_speedInt0 {c : DiffCoeff1D} (hm : speedInt0 c < ⊤) :
    fellerSigma0 c ≤ scaleInt0 c * speedInt0 c :=
  fellerDouble0_le_mul _ _ hm

theorem fellerN0_le_speedInt0_mul_scaleInt0 {c : DiffCoeff1D} (hs : scaleInt0 c < ⊤) :
    fellerN0 c ≤ speedInt0 c * scaleInt0 c :=
  fellerDouble0_le_mul _ _ hs

theorem fellerSigma0_and_fellerN0_lt_top_of_scaleInt0_and_speedInt0 {c : DiffCoeff1D}
    (hs : scaleInt0 c < ⊤) (hm : speedInt0 c < ⊤) :
    fellerSigma0 c < ⊤ ∧ fellerN0 c < ⊤ :=
  ⟨lt_of_le_of_lt (fellerSigma0_le_scaleInt0_mul_speedInt0 hm) (ENNReal.mul_lt_top hs hm),
    lt_of_le_of_lt (fellerN0_le_speedInt0_mul_scaleInt0 hs) (ENNReal.mul_lt_top hm hs)⟩

theorem hasFellerClass0_regular_of_scaleInt0_and_speedInt0 {c : DiffCoeff1D}
    (hs : scaleInt0 c < ⊤) (hm : speedInt0 c < ⊤) :
    HasFellerClass0 c .regular :=
  fellerSigma0_and_fellerN0_lt_top_of_scaleInt0_and_speedInt0 hs hm

theorem fellerSigma1_and_fellerN1_lt_top_of_scaleInt1_and_speedInt1 {c : DiffCoeff1D}
    (hs : scaleInt1 c < ⊤) (hm : speedInt1 c < ⊤) :
    fellerSigma1 c < ⊤ ∧ fellerN1 c < ⊤ := by
  rw [← fellerSigma0_reflectCoeff, ← fellerN0_reflectCoeff]
  rw [← scaleInt0_reflectCoeff] at hs
  rw [← speedInt0_reflectCoeff] at hm
  exact fellerSigma0_and_fellerN0_lt_top_of_scaleInt0_and_speedInt0 hs hm

private theorem lintegral_Ioo_zero_half_lt_top_of_double {f g : ℝ → ℝ≥0∞} {δ : ℝ≥0∞}
    (hδ0 : δ ≠ 0) (hδt : δ ≠ ⊤)
    (hg : ∀ y ∈ Ioo (1 / 4 : ℝ) (1 / 2), δ ≤ g y)
    (h1 : ∫⁻ x in Ioo (0 : ℝ) (1 / 2), f x * ∫⁻ y in Ioo x (1 / 2), g y < ⊤)
    (h2 : ∫⁻ x in Ioo (0 : ℝ) (1 / 2), g x * ∫⁻ y in Ioo x (1 / 2), f y < ⊤) :
    ∫⁻ x in Ioo (0 : ℝ) (1 / 2), f x < ⊤ := by
  have hc_pos : δ * ENNReal.ofReal (1 / 8) ≠ 0 :=
    mul_ne_zero hδ0 (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
  have hc_top : δ * ENNReal.ofReal (1 / 8) ≠ ⊤ :=
    ENNReal.mul_ne_top hδt ENNReal.ofReal_ne_top
  have hvol1 : volume (Ioo (3 / 8 : ℝ) (1 / 2)) = ENNReal.ofReal (1 / 8) := by
    rw [Real.volume_Ioo]
    norm_num
  have hvol2 : volume (Ioo (1 / 4 : ℝ) (3 / 8)) = ENNReal.ofReal (1 / 8) := by
    rw [Real.volume_Ioo]
    norm_num
  have hleft : ∫⁻ x in Ioo (0 : ℝ) (3 / 8), f x < ⊤ := by
    have hle : (∫⁻ x in Ioo (0 : ℝ) (3 / 8), f x) * (δ * ENNReal.ofReal (1 / 8)) ≤
        ∫⁻ x in Ioo (0 : ℝ) (1 / 2), f x * ∫⁻ y in Ioo x (1 / 2), g y := by
      rw [← lintegral_mul_const' _ _ hc_top]
      refine le_trans ?_
        (lintegral_mono_set (Ioo_subset_Ioo_right (by norm_num : (3 / 8 : ℝ) ≤ 1 / 2)))
      refine setLIntegral_mono' measurableSet_Ioo fun x hx => ?_
      refine mul_le_mul' le_rfl ?_
      calc
        δ * ENNReal.ofReal (1 / 8)
          = ∫⁻ _ in Ioo (3 / 8 : ℝ) (1 / 2), δ := by
              rw [setLIntegral_const, hvol1]
        _ ≤ ∫⁻ y in Ioo (3 / 8 : ℝ) (1 / 2), g y :=
              setLIntegral_mono' measurableSet_Ioo fun y hy =>
                hg y ⟨by linarith [hy.1], hy.2⟩
        _ ≤ ∫⁻ y in Ioo x (1 / 2), g y :=
              lintegral_mono_set (Ioo_subset_Ioo_left hx.2.le)
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.top_mul hc_pos] at hle
    exact h1.not_ge hle
  have hright : ∫⁻ y in Ioo (3 / 8 : ℝ) (1 / 2), f y < ⊤ := by
    have hle : (δ * ENNReal.ofReal (1 / 8)) * (∫⁻ y in Ioo (3 / 8 : ℝ) (1 / 2), f y) ≤
        ∫⁻ x in Ioo (0 : ℝ) (1 / 2), g x * ∫⁻ y in Ioo x (1 / 2), f y := by
      calc
        (δ * ENNReal.ofReal (1 / 8)) * (∫⁻ y in Ioo (3 / 8 : ℝ) (1 / 2), f y)
          = (∫⁻ _ in Ioo (1 / 4 : ℝ) (3 / 8), δ) * (∫⁻ y in Ioo (3 / 8 : ℝ) (1 / 2), f y) := by
              rw [setLIntegral_const, hvol2]
        _ = ∫⁻ _ in Ioo (1 / 4 : ℝ) (3 / 8), δ * ∫⁻ y in Ioo (3 / 8 : ℝ) (1 / 2), f y := by
              rw [setLIntegral_const, setLIntegral_const, mul_assoc, mul_comm (volume _),
                ← mul_assoc]
        _ ≤ ∫⁻ x in Ioo (1 / 4 : ℝ) (3 / 8), g x * ∫⁻ y in Ioo x (1 / 2), f y := by
              refine setLIntegral_mono' measurableSet_Ioo fun x hx => ?_
              exact mul_le_mul' (hg x ⟨hx.1, by linarith [hx.2]⟩)
                (lintegral_mono_set (Ioo_subset_Ioo_left hx.2.le))
        _ ≤ ∫⁻ x in Ioo (0 : ℝ) (1 / 2), g x * ∫⁻ y in Ioo x (1 / 2), f y :=
              lintegral_mono_set (Ioo_subset_Ioo (by norm_num) (by norm_num))
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.mul_top hc_pos] at hle
    exact h2.not_ge hle
  have hsub : Ioo (0 : ℝ) (1 / 2) ⊆ Ioo 0 (3 / 8) ∪ ({3 / 8} ∪ Ioo (3 / 8) (1 / 2)) := by
    intro x hx
    rcases lt_trichotomy x (3 / 8) with hlt | heq | hgt
    · exact Or.inl ⟨hx.1, hlt⟩
    · exact Or.inr (Or.inl heq)
    · exact Or.inr (Or.inr ⟨hgt, hx.2⟩)
  have hsing : ∫⁻ x in ({3 / 8} : Set ℝ), f x = 0 := by
    have hzero : volume.restrict ({3 / 8} : Set ℝ) = 0 := by
      rw [Measure.restrict_eq_zero]
      exact Real.volume_singleton
    rw [hzero, lintegral_zero_measure]
  calc
    ∫⁻ x in Ioo (0 : ℝ) (1 / 2), f x
      ≤ ∫⁻ x in Ioo 0 (3 / 8) ∪ ({3 / 8} ∪ Ioo (3 / 8) (1 / 2)), f x :=
          lintegral_mono_set hsub
    _ ≤ (∫⁻ x in Ioo 0 (3 / 8), f x) + ∫⁻ x in {3 / 8} ∪ Ioo (3 / 8) (1 / 2), f x :=
          lintegral_union_le _ _ _
    _ ≤ (∫⁻ x in Ioo 0 (3 / 8), f x) +
          ((∫⁻ x in ({3 / 8} : Set ℝ), f x) + ∫⁻ x in Ioo (3 / 8) (1 / 2), f x) :=
          add_le_add le_rfl (lintegral_union_le _ _ _)
    _ = (∫⁻ x in Ioo 0 (3 / 8), f x) + ∫⁻ x in Ioo (3 / 8) (1 / 2), f x := by
          rw [hsing, zero_add]
    _ < ⊤ := ENNReal.add_lt_top.mpr ⟨hleft, hright⟩

theorem fellerRegular0_iff_scaleInt0_and_speedInt0_lt_top {c : DiffCoeff1D}
    {δs δm : ℝ} (hδs : 0 < δs) (hδm : 0 < δm)
    (hs : ∀ y ∈ Ioo (1 / 4 : ℝ) (1 / 2), δs ≤ scaleDensity c y)
    (hm : ∀ y ∈ Ioo (1 / 4 : ℝ) (1 / 2), δm ≤ speedDensity c y) :
    (fellerSigma0 c < ⊤ ∧ fellerN0 c < ⊤) ↔ (scaleInt0 c < ⊤ ∧ speedInt0 c < ⊤) := by
  constructor
  · rintro ⟨hS, hN⟩
    refine ⟨?_, ?_⟩
    · exact lintegral_Ioo_zero_half_lt_top_of_double
        (ENNReal.ofReal_pos.mpr hδm).ne' ENNReal.ofReal_ne_top
        (fun y hy => ENNReal.ofReal_le_ofReal (hm y hy)) hS hN
    · exact lintegral_Ioo_zero_half_lt_top_of_double
        (ENNReal.ofReal_pos.mpr hδs).ne' ENNReal.ofReal_ne_top
        (fun y hy => ENNReal.ofReal_le_ofReal (hs y hy)) hN hS
  · rintro ⟨hS, hM⟩
    exact fellerSigma0_and_fellerN0_lt_top_of_scaleInt0_and_speedInt0 hS hM

theorem fellerRegular1_iff_scaleInt1_and_speedInt1_lt_top {c : DiffCoeff1D}
    {δs δm : ℝ} (hδs : 0 < δs) (hδm : 0 < δm)
    (hs : ∀ y ∈ Ioo (1 / 2 : ℝ) (3 / 4), δs ≤ scaleDensity c y)
    (hm : ∀ y ∈ Ioo (1 / 2 : ℝ) (3 / 4), δm ≤ speedDensity c y) :
    (fellerSigma1 c < ⊤ ∧ fellerN1 c < ⊤) ↔ (scaleInt1 c < ⊤ ∧ speedInt1 c < ⊤) := by
  rw [← fellerSigma0_reflectCoeff, ← fellerN0_reflectCoeff, ← scaleInt0_reflectCoeff,
    ← speedInt0_reflectCoeff]
  refine fellerRegular0_iff_scaleInt0_and_speedInt0_lt_top hδs hδm ?_ ?_
  · intro y hy
    rw [scaleDensity_reflectCoeff]
    exact hs (1 - y) ⟨by linarith [hy.2], by linarith [hy.1]⟩
  · intro y hy
    rw [speedDensity_reflectCoeff]
    exact hm (1 - y) ⟨by linarith [hy.2], by linarith [hy.1]⟩

private theorem double0_ofReal_le_mul {f₁ f₂ g₁ g₂ : ℝ → ℝ} {k₁ k₂ : ℝ}
    (hk₁ : 0 ≤ k₁) (hk₂ : 0 ≤ k₂)
    (hf : ∀ x ∈ Ioo (0 : ℝ) (1 / 2), f₁ x ≤ k₁ * f₂ x)
    (hg : ∀ x ∈ Ioo (0 : ℝ) (1 / 2), g₁ x ≤ k₂ * g₂ x) :
    (∫⁻ x in Ioo (0 : ℝ) (1 / 2), ENNReal.ofReal (f₁ x) *
        ∫⁻ y in Ioo x (1 / 2), ENNReal.ofReal (g₁ y)) ≤
      (ENNReal.ofReal k₁ * ENNReal.ofReal k₂) *
        (∫⁻ x in Ioo (0 : ℝ) (1 / 2), ENNReal.ofReal (f₂ x) *
          ∫⁻ y in Ioo x (1 / 2), ENNReal.ofReal (g₂ y)) := by
  rw [← lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)]
  refine setLIntegral_mono' measurableSet_Ioo fun x hx => ?_
  have hf' : ENNReal.ofReal (f₁ x) ≤ ENNReal.ofReal k₁ * ENNReal.ofReal (f₂ x) := by
    rw [← ENNReal.ofReal_mul hk₁]
    exact ENNReal.ofReal_le_ofReal (hf x hx)
  have hg' : (∫⁻ y in Ioo x (1 / 2), ENNReal.ofReal (g₁ y)) ≤
      ENNReal.ofReal k₂ * ∫⁻ y in Ioo x (1 / 2), ENNReal.ofReal (g₂ y) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' measurableSet_Ioo fun y hy => ?_
    rw [← ENNReal.ofReal_mul hk₂]
    exact ENNReal.ofReal_le_ofReal (hg y ⟨lt_trans hx.1 hy.1, hy.2⟩)
  calc
    ENNReal.ofReal (f₁ x) * ∫⁻ y in Ioo x (1 / 2), ENNReal.ofReal (g₁ y)
      ≤ (ENNReal.ofReal k₁ * ENNReal.ofReal (f₂ x)) *
          (ENNReal.ofReal k₂ * ∫⁻ y in Ioo x (1 / 2), ENNReal.ofReal (g₂ y)) :=
          mul_le_mul' hf' hg'
    _ = (ENNReal.ofReal k₁ * ENNReal.ofReal k₂) *
          (ENNReal.ofReal (f₂ x) * ∫⁻ y in Ioo x (1 / 2), ENNReal.ofReal (g₂ y)) := by
          ring

theorem scaleInt0_lt_top_iff_of_bounds {c₁ c₂ : DiffCoeff1D} {k₁ k₂ : ℝ}
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    (hs : ∀ x ∈ Ioo (0 : ℝ) (1 / 2),
      k₁ * scaleDensity c₂ x ≤ scaleDensity c₁ x ∧
      scaleDensity c₁ x ≤ k₂ * scaleDensity c₂ x) :
    scaleInt0 c₁ < ⊤ ↔ scaleInt0 c₂ < ⊤ := by
  constructor
  · intro h1
    have hle : scaleInt0 c₂ ≤ ENNReal.ofReal k₁⁻¹ * scaleInt0 c₁ := by
      unfold scaleInt0
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_mono' measurableSet_Ioo fun x hx => ?_
      rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hk₁.le)]
      refine ENNReal.ofReal_le_ofReal ?_
      have := (hs x hx).1
      rwa [inv_mul_eq_div, le_div_iff₀' hk₁]
    exact lt_of_le_of_lt hle (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h1)
  · intro h2
    have hle : scaleInt0 c₁ ≤ ENNReal.ofReal k₂ * scaleInt0 c₂ := by
      unfold scaleInt0
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_mono' measurableSet_Ioo fun x hx => ?_
      rw [← ENNReal.ofReal_mul hk₂.le]
      exact ENNReal.ofReal_le_ofReal (hs x hx).2
    exact lt_of_le_of_lt hle (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h2)

theorem speedInt0_lt_top_iff_of_bounds {c₁ c₂ : DiffCoeff1D} {k₃ k₄ : ℝ}
    (hk₃ : 0 < k₃) (hk₄ : 0 < k₄)
    (hm : ∀ x ∈ Ioo (0 : ℝ) (1 / 2),
      k₃ * speedDensity c₂ x ≤ speedDensity c₁ x ∧
      speedDensity c₁ x ≤ k₄ * speedDensity c₂ x) :
    speedInt0 c₁ < ⊤ ↔ speedInt0 c₂ < ⊤ := by
  constructor
  · intro h1
    have hle : speedInt0 c₂ ≤ ENNReal.ofReal k₃⁻¹ * speedInt0 c₁ := by
      unfold speedInt0
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_mono' measurableSet_Ioo fun x hx => ?_
      rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hk₃.le)]
      refine ENNReal.ofReal_le_ofReal ?_
      have := (hm x hx).1
      rwa [inv_mul_eq_div, le_div_iff₀' hk₃]
    exact lt_of_le_of_lt hle (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h1)
  · intro h2
    have hle : speedInt0 c₁ ≤ ENNReal.ofReal k₄ * speedInt0 c₂ := by
      unfold speedInt0
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_mono' measurableSet_Ioo fun x hx => ?_
      rw [← ENNReal.ofReal_mul hk₄.le]
      exact ENNReal.ofReal_le_ofReal (hm x hx).2
    exact lt_of_le_of_lt hle (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h2)

theorem fellerSigma0_lt_top_iff_of_bounds {c₁ c₂ : DiffCoeff1D} {k₁ k₂ k₃ k₄ : ℝ}
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hk₃ : 0 < k₃) (hk₄ : 0 < k₄)
    (hs : ∀ x ∈ Ioo (0 : ℝ) (1 / 2),
      k₁ * scaleDensity c₂ x ≤ scaleDensity c₁ x ∧
      scaleDensity c₁ x ≤ k₂ * scaleDensity c₂ x)
    (hm : ∀ x ∈ Ioo (0 : ℝ) (1 / 2),
      k₃ * speedDensity c₂ x ≤ speedDensity c₁ x ∧
      speedDensity c₁ x ≤ k₄ * speedDensity c₂ x) :
    fellerSigma0 c₁ < ⊤ ↔ fellerSigma0 c₂ < ⊤ := by
  constructor
  · intro h1
    have hle := double0_ofReal_le_mul
      (f₁ := scaleDensity c₂) (f₂ := scaleDensity c₁)
      (g₁ := speedDensity c₂) (g₂ := speedDensity c₁)
      (inv_nonneg.mpr hk₁.le) (inv_nonneg.mpr hk₃.le)
      (fun x hx => by rw [inv_mul_eq_div, le_div_iff₀' hk₁]; exact (hs x hx).1)
      (fun x hx => by rw [inv_mul_eq_div, le_div_iff₀' hk₃]; exact (hm x hx).1)
    exact lt_of_le_of_lt hle
      (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top) h1)
  · intro h2
    have hle := double0_ofReal_le_mul
      (f₁ := scaleDensity c₁) (f₂ := scaleDensity c₂)
      (g₁ := speedDensity c₁) (g₂ := speedDensity c₂)
      hk₂.le hk₄.le
      (fun x hx => (hs x hx).2) (fun x hx => (hm x hx).2)
    exact lt_of_le_of_lt hle
      (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top) h2)

theorem fellerN0_lt_top_iff_of_bounds {c₁ c₂ : DiffCoeff1D} {k₁ k₂ k₃ k₄ : ℝ}
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hk₃ : 0 < k₃) (hk₄ : 0 < k₄)
    (hs : ∀ x ∈ Ioo (0 : ℝ) (1 / 2),
      k₁ * scaleDensity c₂ x ≤ scaleDensity c₁ x ∧
      scaleDensity c₁ x ≤ k₂ * scaleDensity c₂ x)
    (hm : ∀ x ∈ Ioo (0 : ℝ) (1 / 2),
      k₃ * speedDensity c₂ x ≤ speedDensity c₁ x ∧
      speedDensity c₁ x ≤ k₄ * speedDensity c₂ x) :
    fellerN0 c₁ < ⊤ ↔ fellerN0 c₂ < ⊤ := by
  constructor
  · intro h1
    have hle := double0_ofReal_le_mul
      (f₁ := speedDensity c₂) (f₂ := speedDensity c₁)
      (g₁ := scaleDensity c₂) (g₂ := scaleDensity c₁)
      (inv_nonneg.mpr hk₃.le) (inv_nonneg.mpr hk₁.le)
      (fun x hx => by rw [inv_mul_eq_div, le_div_iff₀' hk₃]; exact (hm x hx).1)
      (fun x hx => by rw [inv_mul_eq_div, le_div_iff₀' hk₁]; exact (hs x hx).1)
    exact lt_of_le_of_lt hle
      (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top) h1)
  · intro h2
    have hle := double0_ofReal_le_mul
      (f₁ := speedDensity c₁) (f₂ := speedDensity c₂)
      (g₁ := scaleDensity c₁) (g₂ := scaleDensity c₂)
      hk₄.le hk₂.le
      (fun x hx => (hm x hx).2) (fun x hx => (hs x hx).2)
    exact lt_of_le_of_lt hle
      (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top) h2)

theorem hasFellerClass0_iff_of_density_bounds {c₁ c₂ : DiffCoeff1D} {k₁ k₂ k₃ k₄ : ℝ}
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hk₃ : 0 < k₃) (hk₄ : 0 < k₄)
    (hs : ∀ x ∈ Ioo (0 : ℝ) (1 / 2),
      k₁ * scaleDensity c₂ x ≤ scaleDensity c₁ x ∧
      scaleDensity c₁ x ≤ k₂ * scaleDensity c₂ x)
    (hm : ∀ x ∈ Ioo (0 : ℝ) (1 / 2),
      k₃ * speedDensity c₂ x ≤ speedDensity c₁ x ∧
      speedDensity c₁ x ≤ k₄ * speedDensity c₂ x)
    (cls : FellerBoundaryClass) :
    HasFellerClass0 c₁ cls ↔ HasFellerClass0 c₂ cls := by
  have hS := fellerSigma0_lt_top_iff_of_bounds hk₁ hk₂ hk₃ hk₄ hs hm
  have hN := fellerN0_lt_top_iff_of_bounds hk₁ hk₂ hk₃ hk₄ hs hm
  have hSeq : fellerSigma0 c₁ = ⊤ ↔ fellerSigma0 c₂ = ⊤ := by
    rw [← not_iff_not]
    change fellerSigma0 c₁ ≠ ⊤ ↔ fellerSigma0 c₂ ≠ ⊤
    rw [← lt_top_iff_ne_top, ← lt_top_iff_ne_top]
    exact hS
  have hNeq : fellerN0 c₁ = ⊤ ↔ fellerN0 c₂ = ⊤ := by
    rw [← not_iff_not]
    change fellerN0 c₁ ≠ ⊤ ↔ fellerN0 c₂ ≠ ⊤
    rw [← lt_top_iff_ne_top, ← lt_top_iff_ne_top]
    exact hN
  cases cls <;> simp only [HasFellerClass0, hS, hN, hSeq, hNeq]

theorem hasFellerClass1_iff_of_density_bounds {c₁ c₂ : DiffCoeff1D} {k₁ k₂ k₃ k₄ : ℝ}
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hk₃ : 0 < k₃) (hk₄ : 0 < k₄)
    (hs : ∀ x ∈ Ioo (1 / 2 : ℝ) 1,
      k₁ * scaleDensity c₂ x ≤ scaleDensity c₁ x ∧
      scaleDensity c₁ x ≤ k₂ * scaleDensity c₂ x)
    (hm : ∀ x ∈ Ioo (1 / 2 : ℝ) 1,
      k₃ * speedDensity c₂ x ≤ speedDensity c₁ x ∧
      speedDensity c₁ x ≤ k₄ * speedDensity c₂ x)
    (cls : FellerBoundaryClass) :
    HasFellerClass1 c₁ cls ↔ HasFellerClass1 c₂ cls := by
  rw [hasFellerClass1_iff_hasFellerClass0_reflectCoeff,
    hasFellerClass1_iff_hasFellerClass0_reflectCoeff]
  refine hasFellerClass0_iff_of_density_bounds hk₁ hk₂ hk₃ hk₄ ?_ ?_ cls
  · intro x hx
    rw [scaleDensity_reflectCoeff, scaleDensity_reflectCoeff]
    exact hs (1 - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
  · intro x hx
    rw [speedDensity_reflectCoeff, speedDensity_reflectCoeff]
    exact hm (1 - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩

noncomputable def wfCoeff (θ₁ θ₂ σ : ℝ) : DiffCoeff1D where
  a := fun x => (θ₁ / 2) * (1 - x) - (θ₂ / 2) * x + σ * x * (1 - x)
  b := fun x => x * (1 - x)

theorem reflectCoeff_wfCoeff (θ₁ θ₂ σ : ℝ) :
    reflectCoeff (wfCoeff θ₁ θ₂ σ) = wfCoeff θ₂ θ₁ (-σ) := by
  simp only [reflectCoeff, wfCoeff, DiffCoeff1D.mk.injEq]
  constructor <;> funext x <;> ring

theorem scaleDensity_wfCoeff (θ₁ θ₂ σ : ℝ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    scaleDensity (wfCoeff θ₁ θ₂ σ) x =
      (2 * x) ^ (-θ₁) * (2 * (1 - x)) ^ (-θ₂) * Real.exp (-2 * σ * (x - 1 / 2)) := by
  let F : ℝ → ℝ := fun y =>
    θ₁ * Real.log (2 * y) + θ₂ * Real.log (2 * (1 - y)) + 2 * σ * (y - 1 / 2)
  have hsub : uIcc (1 / 2 : ℝ) x ⊆ Ioo (0 : ℝ) 1 := by
    intro y hy
    rw [mem_uIcc] at hy
    rcases hy with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨by linarith, lt_of_le_of_lt h2 hx.2⟩
    · exact ⟨lt_of_lt_of_le hx.1 h1, by linarith⟩
  have hderiv : ∀ y ∈ uIcc (1 / 2 : ℝ) x,
      HasDerivAt F (2 * (wfCoeff θ₁ θ₂ σ).a y / (wfCoeff θ₁ θ₂ σ).b y) y := by
    intro y hy
    have hy' : y ∈ Ioo (0 : ℝ) 1 := hsub hy
    have hy0 : y ≠ 0 := hy'.1.ne'
    have hy1 : 1 - y ≠ 0 := (sub_pos.mpr hy'.2).ne'
    have h2y : 2 * y ≠ 0 := mul_ne_zero two_ne_zero hy0
    have h21y : 2 * (1 - y) ≠ 0 := mul_ne_zero two_ne_zero hy1
    have hd1 : HasDerivAt (fun t : ℝ => Real.log (2 * t)) ((2 * y)⁻¹ * 2) y := by
      have hlin : HasDerivAt (fun t : ℝ => 2 * t) 2 y := by
        simpa using (hasDerivAt_id y).const_mul 2
      exact (Real.hasDerivAt_log h2y).comp y hlin
    have hd2 : HasDerivAt (fun t => Real.log (2 * (1 - t))) ((2 * (1 - y))⁻¹ * (2 * -1)) y := by
      have hlin : HasDerivAt (fun t : ℝ => 2 * (1 - t)) (2 * -1) y := by
        simpa using ((hasDerivAt_id y).const_sub 1).const_mul 2
      exact (Real.hasDerivAt_log h21y).comp y hlin
    have hd3 : HasDerivAt (fun t : ℝ => 2 * σ * (t - 1 / 2)) (2 * σ) y := by
      simpa using ((hasDerivAt_id y).sub_const (1 / 2 : ℝ)).const_mul (2 * σ)
    have hsum := ((hd1.const_mul θ₁).add (hd2.const_mul θ₂)).add hd3
    refine hsum.congr_deriv ?_
    simp only [wfCoeff]
    field_simp
    ring
  have hcont : ContinuousOn (fun y => 2 * (wfCoeff θ₁ θ₂ σ).a y / (wfCoeff θ₁ θ₂ σ).b y)
      (uIcc (1 / 2 : ℝ) x) := by
    simp only [wfCoeff]
    exact ContinuousOn.div
      (Continuous.continuousOn (by fun_prop))
      (Continuous.continuousOn (by fun_prop))
      (fun z hz => (mul_pos (hsub hz).1 (sub_pos.mpr (hsub hz).2)).ne')
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  have hFhalf : F (1 / 2) = 0 := by
    simp only [F]
    norm_num
  unfold scaleDensity
  rw [hint, hFhalf, sub_zero]
  have h2x : 0 < 2 * x := by linarith [hx.1]
  have h21x : 0 < 2 * (1 - x) := by linarith [hx.2]
  rw [Real.rpow_def_of_pos h2x, Real.rpow_def_of_pos h21x, ← Real.exp_add, ← Real.exp_add]
  congr 1
  simp only [F]
  ring

theorem speedDensity_wfCoeff (θ₁ θ₂ σ : ℝ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    speedDensity (wfCoeff θ₁ θ₂ σ) x =
      2 ^ (θ₁ + θ₂) * x ^ (θ₁ - 1) * (1 - x) ^ (θ₂ - 1) * Real.exp (2 * σ * (x - 1 / 2)) := by
  have hx0 : 0 < x := hx.1
  have h1x : 0 < 1 - x := sub_pos.mpr hx.2
  unfold speedDensity
  rw [scaleDensity_wfCoeff θ₁ θ₂ σ hx]
  simp only [wfCoeff]
  rw [Real.mul_rpow (by norm_num) hx0.le, Real.mul_rpow (by norm_num) h1x.le]
  rw [mul_inv, mul_inv, mul_inv, mul_inv, mul_inv, mul_inv, ← Real.exp_neg]
  rw [← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), neg_neg]
  rw [← Real.rpow_neg hx0.le, neg_neg]
  rw [← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), neg_neg]
  rw [← Real.rpow_neg h1x.le, neg_neg]
  rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  rw [Real.rpow_sub_one hx0.ne', Real.rpow_sub_one h1x.ne']
  have : -(-2 * σ * (x - 1 / 2)) = 2 * σ * (x - 1 / 2) := by ring
  rw [this]
  field_simp

theorem scaleDensity_wfCoeff_selection_bounds (θ₁ θ₂ σ₁ σ₂ : ℝ) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) :
    Real.exp (-2 * |σ₁ - σ₂|) * scaleDensity (wfCoeff θ₁ θ₂ σ₂) x ≤
        scaleDensity (wfCoeff θ₁ θ₂ σ₁) x ∧
      scaleDensity (wfCoeff θ₁ θ₂ σ₁) x ≤
        Real.exp (2 * |σ₁ - σ₂|) * scaleDensity (wfCoeff θ₁ θ₂ σ₂) x := by
  have hratio : scaleDensity (wfCoeff θ₁ θ₂ σ₁) x =
      Real.exp (-2 * (σ₁ - σ₂) * (x - 1 / 2)) * scaleDensity (wfCoeff θ₁ θ₂ σ₂) x := by
    rw [scaleDensity_wfCoeff θ₁ θ₂ σ₁ hx, scaleDensity_wfCoeff θ₁ θ₂ σ₂ hx]
    have hexp : Real.exp (-2 * σ₁ * (x - 1 / 2)) =
        Real.exp (-2 * (σ₁ - σ₂) * (x - 1 / 2)) * Real.exp (-2 * σ₂ * (x - 1 / 2)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hexp]
    ring
  have habs : |-2 * (σ₁ - σ₂) * (x - 1 / 2)| ≤ 2 * |σ₁ - σ₂| := by
    rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hx' : |x - 1 / 2| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [hx.1, hx.2]
    nlinarith [abs_nonneg (σ₁ - σ₂)]
  have hle1 : -2 * |σ₁ - σ₂| ≤ -2 * (σ₁ - σ₂) * (x - 1 / 2) := by
    linarith [(abs_le.mp habs).1]
  have hle2 : -2 * (σ₁ - σ₂) * (x - 1 / 2) ≤ 2 * |σ₁ - σ₂| := (abs_le.mp habs).2
  have hpos := (scaleDensity_pos (wfCoeff θ₁ θ₂ σ₂) x).le
  rw [hratio]
  exact ⟨mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hle1) hpos,
    mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hle2) hpos⟩

theorem speedDensity_wfCoeff_selection_bounds (θ₁ θ₂ σ₁ σ₂ : ℝ) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) :
    Real.exp (-2 * |σ₁ - σ₂|) * speedDensity (wfCoeff θ₁ θ₂ σ₂) x ≤
        speedDensity (wfCoeff θ₁ θ₂ σ₁) x ∧
      speedDensity (wfCoeff θ₁ θ₂ σ₁) x ≤
        Real.exp (2 * |σ₁ - σ₂|) * speedDensity (wfCoeff θ₁ θ₂ σ₂) x := by
  have hratio : speedDensity (wfCoeff θ₁ θ₂ σ₁) x =
      Real.exp (2 * (σ₁ - σ₂) * (x - 1 / 2)) * speedDensity (wfCoeff θ₁ θ₂ σ₂) x := by
    rw [speedDensity_wfCoeff θ₁ θ₂ σ₁ hx, speedDensity_wfCoeff θ₁ θ₂ σ₂ hx]
    have hexp : Real.exp (2 * σ₁ * (x - 1 / 2)) =
        Real.exp (2 * (σ₁ - σ₂) * (x - 1 / 2)) * Real.exp (2 * σ₂ * (x - 1 / 2)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hexp]
    ring
  have habs : |2 * (σ₁ - σ₂) * (x - 1 / 2)| ≤ 2 * |σ₁ - σ₂| := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hx' : |x - 1 / 2| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [hx.1, hx.2]
    nlinarith [abs_nonneg (σ₁ - σ₂)]
  have hle1 : -2 * |σ₁ - σ₂| ≤ 2 * (σ₁ - σ₂) * (x - 1 / 2) := by
    linarith [(abs_le.mp habs).1]
  have hle2 : 2 * (σ₁ - σ₂) * (x - 1 / 2) ≤ 2 * |σ₁ - σ₂| := (abs_le.mp habs).2
  have hpos : 0 ≤ speedDensity (wfCoeff θ₁ θ₂ σ₂) x :=
    (speedDensity_pos (mul_pos hx.1 (sub_pos.mpr hx.2))).le
  rw [hratio]
  exact ⟨mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hle1) hpos,
    mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hle2) hpos⟩

theorem wfCoeff_hasFellerClass0_selection_invariant (θ₁ θ₂ σ₁ σ₂ : ℝ)
    (cls : FellerBoundaryClass) :
    HasFellerClass0 (wfCoeff θ₁ θ₂ σ₁) cls ↔ HasFellerClass0 (wfCoeff θ₁ θ₂ σ₂) cls :=
  hasFellerClass0_iff_of_density_bounds
    (Real.exp_pos _) (Real.exp_pos _) (Real.exp_pos _) (Real.exp_pos _)
    (fun _ hx => scaleDensity_wfCoeff_selection_bounds θ₁ θ₂ σ₁ σ₂ ⟨hx.1, by linarith [hx.2]⟩)
    (fun _ hx => speedDensity_wfCoeff_selection_bounds θ₁ θ₂ σ₁ σ₂ ⟨hx.1, by linarith [hx.2]⟩)
    cls

theorem wfCoeff_hasFellerClass1_selection_invariant (θ₁ θ₂ σ₁ σ₂ : ℝ)
    (cls : FellerBoundaryClass) :
    HasFellerClass1 (wfCoeff θ₁ θ₂ σ₁) cls ↔ HasFellerClass1 (wfCoeff θ₁ θ₂ σ₂) cls :=
  hasFellerClass1_iff_of_density_bounds
    (Real.exp_pos _) (Real.exp_pos _) (Real.exp_pos _) (Real.exp_pos _)
    (fun _ hx => scaleDensity_wfCoeff_selection_bounds θ₁ θ₂ σ₁ σ₂ ⟨by linarith [hx.1], hx.2⟩)
    (fun _ hx => speedDensity_wfCoeff_selection_bounds θ₁ θ₂ σ₁ σ₂ ⟨by linarith [hx.1], hx.2⟩)
    cls

theorem wfCoeff_hasFellerClass1_iff_hasFellerClass0 (θ₁ θ₂ σ : ℝ)
    (cls : FellerBoundaryClass) :
    HasFellerClass1 (wfCoeff θ₁ θ₂ σ) cls ↔ HasFellerClass0 (wfCoeff θ₂ θ₁ (-σ)) cls := by
  rw [hasFellerClass1_iff_hasFellerClass0_reflectCoeff, reflectCoeff_wfCoeff]

private theorem setLIntegral_ofReal_Ioo_eq {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hint : IntervalIntegrable f volume a b) (hnn : ∀ x ∈ Ioo a b, 0 ≤ f x) :
    ∫⁻ x in Ioo a b, ENNReal.ofReal (f x) = ENNReal.ofReal (∫ x in a..b, f x) := by
  have hioc : IntegrableOn f (Ioc a b) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hint
  have hioo : IntegrableOn f (Ioo a b) := hioc.mono_set Ioo_subset_Ioc_self
  have hae : 0 ≤ᵐ[volume.restrict (Ioo a b)] f :=
    (ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall hnn)
  rw [← ofReal_integral_eq_lintegral_ofReal hioo hae,
    setIntegral_congr_set Ioo_ae_eq_Ioc, intervalIntegral.integral_of_le hab]

private theorem lintegral_rpow_Ioo_lt_top {p : ℝ} (hp : -1 < p) :
    ∫⁻ x in Ioo (0 : ℝ) (1 / 2), ENNReal.ofReal (x ^ p) < ⊤ := by
  have hint : IntervalIntegrable (fun x : ℝ => x ^ p) volume 0 (1 / 2) :=
    intervalIntegral.intervalIntegrable_rpow' hp
  rw [setLIntegral_ofReal_Ioo_eq (by norm_num) hint (fun x hx => Real.rpow_nonneg hx.1.le p)]
  exact ENNReal.ofReal_lt_top

private theorem lintegral_inv_Ioo_eq_top {a : ℝ} (ha : 0 < a) :
    ∫⁻ x in Ioo (0 : ℝ) a, ENNReal.ofReal x⁻¹ = ⊤ := by
  rw [eq_top_iff]
  refine le_of_forall_lt_imp_le_of_dense fun r hr => ?_
  have hr' : r ≠ ⊤ := hr.ne
  set M : ℝ := r.toReal
  set ε : ℝ := a * Real.exp (-(max M 0 + 1))
  have hε0 : 0 < ε := mul_pos ha (Real.exp_pos _)
  have hexp_lt : Real.exp (-(max M 0 + 1)) < 1 := by
    rw [Real.exp_lt_one_iff]
    linarith [le_max_right M 0]
  have hεa : ε < a := by
    simpa [ε] using mul_lt_mul_of_pos_left hexp_lt ha
  have hcont : ContinuousOn (fun x : ℝ => x⁻¹) (uIcc ε a) := by
    intro x hx
    rw [uIcc_of_le hεa.le] at hx
    exact (continuousAt_inv₀ (lt_of_lt_of_le hε0 hx.1).ne').continuousWithinAt
  have hval : ∫ x in ε..a, x⁻¹ = max M 0 + 1 := by
    rw [integral_inv_of_pos hε0 ha]
    have : a / ε = Real.exp (max M 0 + 1) := by
      simp only [ε]
      rw [← div_div, div_self ha.ne', one_div, ← Real.exp_neg, neg_neg]
    rw [this, Real.log_exp]
  have hbound : ENNReal.ofReal (max M 0 + 1) ≤ ∫⁻ x in Ioo (0 : ℝ) a, ENNReal.ofReal x⁻¹ := by
    calc
      ENNReal.ofReal (max M 0 + 1)
        = ENNReal.ofReal (∫ x in ε..a, x⁻¹) := by rw [hval]
      _ = ∫⁻ x in Ioo ε a, ENNReal.ofReal x⁻¹ :=
            (setLIntegral_ofReal_Ioo_eq hεa.le hcont.intervalIntegrable
              (fun x hx => inv_nonneg.mpr (lt_trans hε0 hx.1).le)).symm
      _ ≤ ∫⁻ x in Ioo (0 : ℝ) a, ENNReal.ofReal x⁻¹ :=
            lintegral_mono_set (Ioo_subset_Ioo_left hε0.le)
  have hr_le : r ≤ ENNReal.ofReal (max M 0 + 1) := by
    rw [← ENNReal.ofReal_toReal hr']
    exact ENNReal.ofReal_le_ofReal (by linarith [le_max_left M 0])
  exact hr_le.trans hbound

private theorem lintegral_rpow_Ioo_eq_top {p a : ℝ} (hp : p ≤ -1) (ha0 : 0 < a) (ha1 : a ≤ 1) :
    ∫⁻ x in Ioo (0 : ℝ) a, ENNReal.ofReal (x ^ p) = ⊤ := by
  rw [eq_top_iff, ← lintegral_inv_Ioo_eq_top ha0]
  refine setLIntegral_mono' measurableSet_Ioo fun x hx => ?_
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← Real.rpow_neg_one x]
  exact Real.rpow_le_rpow_of_exponent_ge hx.1 (hx.2.le.trans ha1) hp

private theorem lintegral_log_double_lt_top :
    (∫⁻ x in Ioo (0 : ℝ) (1 / 2), ∫⁻ y in Ioo x (1 / 2), ENNReal.ofReal y⁻¹) < ⊤ := by
  have hle : (∫⁻ x in Ioo (0 : ℝ) (1 / 2), ∫⁻ y in Ioo x (1 / 2), ENNReal.ofReal y⁻¹) ≤
      ENNReal.ofReal (2 * (2 : ℝ) ^ (-(1 / 2 : ℝ))) *
        ∫⁻ x in Ioo (0 : ℝ) (1 / 2), ENNReal.ofReal (x ^ (-(1 / 2 : ℝ))) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' measurableSet_Ioo fun x hx => ?_
    have hcont : ContinuousOn (fun y : ℝ => y⁻¹) (uIcc x (1 / 2)) := by
      intro y hy
      rw [uIcc_of_le hx.2.le] at hy
      exact (continuousAt_inv₀ (lt_of_lt_of_le hx.1 hy.1).ne').continuousWithinAt
    rw [setLIntegral_ofReal_Ioo_eq hx.2.le hcont.intervalIntegrable
      (fun y hy => inv_nonneg.mpr (lt_trans hx.1 hy.1).le)]
    rw [integral_inv_of_pos hx.1 (by norm_num)]
    have hc : 0 ≤ 2 * (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by positivity
    rw [← ENNReal.ofReal_mul hc]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2x : 0 < 2 * x := by linarith [hx.1]
    set u : ℝ := (2 * x) ^ (-(1 / 2 : ℝ))
    have hu : 0 < u := Real.rpow_pos_of_pos h2x _
    have hsq : (1 / 2 : ℝ) / x = u ^ 2 := by
      simp only [u]
      rw [← Real.rpow_natCast, ← Real.rpow_mul h2x.le]
      norm_num
      rw [Real.rpow_neg_one]
      field_simp
    have hlog : Real.log ((1 / 2 : ℝ) / x) ≤ 2 * u := by
      rw [hsq, Real.log_pow]
      have h1 : Real.log u ≤ u - 1 := Real.log_le_sub_one_of_pos hu
      push_cast
      linarith
    have hu_eq : u = (2 : ℝ) ^ (-(1 / 2 : ℝ)) * x ^ (-(1 / 2 : ℝ)) := by
      simp only [u]
      exact Real.mul_rpow (by norm_num) hx.1.le
    rw [hu_eq] at hlog
    linarith
  exact lt_of_le_of_lt hle
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lintegral_rpow_Ioo_lt_top (by norm_num)))

private theorem lintegral_power_double_lt_top {θ : ℝ} (hθ : 1 < θ) :
    (∫⁻ x in Ioo (0 : ℝ) (1 / 2),
        ENNReal.ofReal (x ^ (θ - 1)) *
          ∫⁻ y in Ioo x (1 / 2), ENNReal.ofReal (y ^ (-θ))) < ⊤ := by
  have hle : (∫⁻ x in Ioo (0 : ℝ) (1 / 2),
        ENNReal.ofReal (x ^ (θ - 1)) *
          ∫⁻ y in Ioo x (1 / 2), ENNReal.ofReal (y ^ (-θ))) ≤
      ∫⁻ _ in Ioo (0 : ℝ) (1 / 2), ENNReal.ofReal ((θ - 1)⁻¹) := by
    refine setLIntegral_mono' measurableSet_Ioo fun x hx => ?_
    have hcont : ContinuousOn (fun y : ℝ => y ^ (-θ)) (uIcc x (1 / 2)) := by
      intro y hy
      rw [uIcc_of_le hx.2.le] at hy
      exact (Real.continuousAt_rpow_const y (-θ)
        (Or.inl (lt_of_lt_of_le hx.1 hy.1).ne')).continuousWithinAt
    rw [setLIntegral_ofReal_Ioo_eq hx.2.le hcont.intervalIntegrable
      (fun y hy => Real.rpow_nonneg (lt_trans hx.1 hy.1).le _)]
    have h0not : (0 : ℝ) ∉ uIcc x (1 / 2) := by
      rw [uIcc_of_le hx.2.le, mem_Icc]
      rintro ⟨h0, _⟩
      linarith [hx.1]
    rw [integral_rpow (Or.inr ⟨by linarith, h0not⟩)]
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hx.1.le _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hden : 0 < θ - 1 := sub_pos.mpr hθ
    have hrew : ((1 / 2 : ℝ) ^ (-θ + 1) - x ^ (-θ + 1)) / (-θ + 1) =
        (x ^ (1 - θ) - (1 / 2 : ℝ) ^ (1 - θ)) / (θ - 1) := by
      have he : -θ + 1 = 1 - θ := by ring
      rw [he]
      have hne : θ - 1 ≠ 0 := hden.ne'
      have hne' : 1 - θ ≠ 0 := by linarith
      field_simp
      ring
    rw [hrew]
    have hsub : (x ^ (1 - θ) - (1 / 2 : ℝ) ^ (1 - θ)) / (θ - 1) ≤ x ^ (1 - θ) / (θ - 1) := by
      apply div_le_div_of_nonneg_right _ hden.le
      linarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (1 - θ)]
    have hprod : x ^ (θ - 1) * (x ^ (1 - θ) / (θ - 1)) = (θ - 1)⁻¹ := by
      rw [← mul_div_assoc, ← Real.rpow_add hx.1]
      have : θ - 1 + (1 - θ) = 0 := by ring
      rw [this, Real.rpow_zero, one_div]
    calc
      x ^ (θ - 1) * ((x ^ (1 - θ) - (1 / 2 : ℝ) ^ (1 - θ)) / (θ - 1))
        ≤ x ^ (θ - 1) * (x ^ (1 - θ) / (θ - 1)) :=
            mul_le_mul_of_nonneg_left hsub (Real.rpow_nonneg hx.1.le _)
      _ = (θ - 1)⁻¹ := hprod
  refine lt_of_le_of_lt hle ?_
  rw [setLIntegral_const, Real.volume_Ioo]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

private theorem wfCoeff_scaleDensity_power_bounds (θ₁ θ₂ σ : ℝ) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ x ∈ Ioo (0 : ℝ) (1 / 2),
        c₁ * x ^ (-θ₁) ≤ scaleDensity (wfCoeff θ₁ θ₂ σ) x ∧
        scaleDensity (wfCoeff θ₁ θ₂ σ) x ≤ c₂ * x ^ (-θ₁) := by
  refine ⟨2 ^ (-θ₁) * 2 ^ (-|θ₂|) * Real.exp (-|σ|),
    2 ^ (-θ₁) * 2 ^ |θ₂| * Real.exp |σ|,
    by positivity, by positivity, ?_⟩
  intro x hx
  rw [scaleDensity_wfCoeff θ₁ θ₂ σ ⟨hx.1, by linarith [hx.2]⟩]
  rw [Real.mul_rpow (by norm_num) hx.1.le]
  have h12 : (1 : ℝ) < 2 * (1 - x) := by linarith [hx.2]
  have h22 : 2 * (1 - x) < 2 := by linarith [hx.1]
  have hlow2 : (2 : ℝ) ^ (-|θ₂|) ≤ (2 * (1 - x)) ^ (-θ₂) := by
    rcases le_or_gt 0 θ₂ with h | h
    · rw [abs_of_nonneg h]
      exact Real.rpow_le_rpow_of_nonpos (by linarith) h22.le (by linarith)
    · calc
        (2 : ℝ) ^ (-|θ₂|) ≤ (2 : ℝ) ^ (0 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [abs_nonneg θ₂])
        _ = 1 := Real.rpow_zero 2
        _ ≤ (2 * (1 - x)) ^ (-θ₂) :=
            Real.one_le_rpow h12.le (by linarith)
  have hhigh2 : (2 * (1 - x)) ^ (-θ₂) ≤ (2 : ℝ) ^ |θ₂| := by
    rcases le_or_gt 0 θ₂ with h | h
    · calc
        (2 * (1 - x)) ^ (-θ₂) ≤ 1 :=
            Real.rpow_le_one_of_one_le_of_nonpos h12.le (by linarith)
        _ = (2 : ℝ) ^ (0 : ℝ) := (Real.rpow_zero 2).symm
        _ ≤ (2 : ℝ) ^ |θ₂| :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (abs_nonneg θ₂)
    · rw [abs_of_neg h]
      exact Real.rpow_le_rpow (by linarith) h22.le (by linarith)
  have hexp_abs : |-2 * σ * (x - 1 / 2)| ≤ |σ| := by
    rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hx' : |x - 1 / 2| ≤ 1 / 2 := by
      rw [abs_le]
      constructor <;> linarith [hx.1, hx.2]
    nlinarith [abs_nonneg σ]
  have hlow_e : Real.exp (-|σ|) ≤ Real.exp (-2 * σ * (x - 1 / 2)) :=
    Real.exp_le_exp.mpr (abs_le.mp hexp_abs).1
  have hhigh_e : Real.exp (-2 * σ * (x - 1 / 2)) ≤ Real.exp |σ| :=
    Real.exp_le_exp.mpr (abs_le.mp hexp_abs).2
  have hxp : 0 < x ^ (-θ₁) := Real.rpow_pos_of_pos hx.1 _
  have h2p : (0 : ℝ) < 2 ^ (-θ₁) := by positivity
  constructor
  · calc
      2 ^ (-θ₁) * 2 ^ (-|θ₂|) * Real.exp (-|σ|) * x ^ (-θ₁)
        = (2 ^ (-θ₁) * x ^ (-θ₁)) * (2 ^ (-|θ₂|) * Real.exp (-|σ|)) := by ring
      _ ≤ (2 ^ (-θ₁) * x ^ (-θ₁)) * ((2 * (1 - x)) ^ (-θ₂) * Real.exp (-2 * σ * (x - 1 / 2))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hlow2 hlow_e (Real.exp_pos _).le (by positivity))
              (mul_pos h2p hxp).le
      _ = 2 ^ (-θ₁) * x ^ (-θ₁) * (2 * (1 - x)) ^ (-θ₂) * Real.exp (-2 * σ * (x - 1 / 2)) := by
            ring
  · calc
      2 ^ (-θ₁) * x ^ (-θ₁) * (2 * (1 - x)) ^ (-θ₂) * Real.exp (-2 * σ * (x - 1 / 2))
        = (2 ^ (-θ₁) * x ^ (-θ₁)) * ((2 * (1 - x)) ^ (-θ₂) * Real.exp (-2 * σ * (x - 1 / 2))) := by
            ring
      _ ≤ (2 ^ (-θ₁) * x ^ (-θ₁)) * (2 ^ |θ₂| * Real.exp |σ|) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hhigh2 hhigh_e (Real.exp_pos _).le (by positivity))
              (mul_pos h2p hxp).le
      _ = 2 ^ (-θ₁) * 2 ^ |θ₂| * Real.exp |σ| * x ^ (-θ₁) := by ring

private theorem wfCoeff_speedDensity_power_bounds (θ₁ θ₂ σ : ℝ) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ x ∈ Ioo (0 : ℝ) (1 / 2),
        c₁ * x ^ (θ₁ - 1) ≤ speedDensity (wfCoeff θ₁ θ₂ σ) x ∧
        speedDensity (wfCoeff θ₁ θ₂ σ) x ≤ c₂ * x ^ (θ₁ - 1) := by
  obtain ⟨k₁, k₂, hk₁, hk₂, hsc⟩ := wfCoeff_scaleDensity_power_bounds θ₁ θ₂ σ
  refine ⟨k₂⁻¹, 2 * k₁⁻¹, by positivity, by positivity, ?_⟩
  intro x hx
  have h1x_gt : (1 / 2 : ℝ) < 1 - x := by linarith [hx.2]
  have h1x_lt : 1 - x < 1 := by linarith [hx.1]
  have hs_pos : 0 < scaleDensity (wfCoeff θ₁ θ₂ σ) x := scaleDensity_pos _ _
  have hxp : 0 < x ^ (-θ₁) := Real.rpow_pos_of_pos hx.1 _
  have hinv : (x * x ^ (-θ₁))⁻¹ = x ^ (θ₁ - 1) := by
    rw [mul_inv, ← Real.rpow_neg hx.1.le, neg_neg, Real.rpow_sub_one hx.1.ne']
    ring
  unfold speedDensity
  simp only [wfCoeff]
  constructor
  · have hden : x * (1 - x) * scaleDensity (wfCoeff θ₁ θ₂ σ) x ≤ k₂ * (x * x ^ (-θ₁)) := by
      calc
        x * (1 - x) * scaleDensity (wfCoeff θ₁ θ₂ σ) x
          ≤ x * 1 * (k₂ * x ^ (-θ₁)) := by
              refine mul_le_mul ?_ (hsc x hx).2 hs_pos.le (by linarith [hx.1])
              exact mul_le_mul_of_nonneg_left h1x_lt.le hx.1.le
        _ = k₂ * (x * x ^ (-θ₁)) := by ring
    have hpos_l : 0 < x * (1 - x) * scaleDensity (wfCoeff θ₁ θ₂ σ) x :=
      mul_pos (mul_pos hx.1 (by linarith)) hs_pos
    calc
      k₂⁻¹ * x ^ (θ₁ - 1) = (k₂ * (x * x ^ (-θ₁)))⁻¹ := by rw [mul_inv, hinv]
      _ ≤ (x * (1 - x) * scaleDensity (wfCoeff θ₁ θ₂ σ) x)⁻¹ := inv_anti₀ hpos_l hden
  · have hden : (k₁ / 2) * (x * x ^ (-θ₁)) ≤ x * (1 - x) * scaleDensity (wfCoeff θ₁ θ₂ σ) x := by
      calc
        (k₁ / 2) * (x * x ^ (-θ₁))
          = x * (1 / 2) * (k₁ * x ^ (-θ₁)) := by ring
        _ ≤ x * (1 - x) * scaleDensity (wfCoeff θ₁ θ₂ σ) x := by
              refine mul_le_mul ?_ (hsc x hx).1 (mul_pos hk₁ hxp).le (by nlinarith [hx.1, h1x_gt])
              exact mul_le_mul_of_nonneg_left h1x_gt.le hx.1.le
    have hpos_l : 0 < (k₁ / 2) * (x * x ^ (-θ₁)) :=
      mul_pos (by positivity) (mul_pos hx.1 hxp)
    calc
      (x * (1 - x) * scaleDensity (wfCoeff θ₁ θ₂ σ) x)⁻¹
        ≤ ((k₁ / 2) * (x * x ^ (-θ₁)))⁻¹ := inv_anti₀ hpos_l hden
      _ = 2 * k₁⁻¹ * x ^ (θ₁ - 1) := by
            rw [mul_inv, hinv, inv_div]
            ring

theorem wfCoeff_scaleInt0_lt_top {θ₁ : ℝ} (θ₂ σ : ℝ) (hθ₁ : θ₁ < 1) :
    scaleInt0 (wfCoeff θ₁ θ₂ σ) < ⊤ := by
  obtain ⟨_, c₂, _, hc₂, hbd⟩ := wfCoeff_scaleDensity_power_bounds θ₁ θ₂ σ
  have hle : scaleInt0 (wfCoeff θ₁ θ₂ σ) ≤
      ENNReal.ofReal c₂ * ∫⁻ x in Ioo (0 : ℝ) (1 / 2), ENNReal.ofReal (x ^ (-θ₁)) := by
    unfold scaleInt0
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' measurableSet_Ioo fun x hx => ?_
    rw [← ENNReal.ofReal_mul hc₂.le]
    exact ENNReal.ofReal_le_ofReal (hbd x hx).2
  exact lt_of_le_of_lt hle
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lintegral_rpow_Ioo_lt_top (by linarith)))

theorem wfCoeff_scaleInt0_eq_top {θ₁ : ℝ} (θ₂ σ : ℝ) (hθ₁ : 1 ≤ θ₁) :
    scaleInt0 (wfCoeff θ₁ θ₂ σ) = ⊤ := by
  obtain ⟨c₁, _, hc₁, _, hbd⟩ := wfCoeff_scaleDensity_power_bounds θ₁ θ₂ σ
  rw [eq_top_iff]
  have hge : ENNReal.ofReal c₁ * ∫⁻ x in Ioo (0 : ℝ) (1 / 2), ENNReal.ofReal (x ^ (-θ₁)) ≤
      scaleInt0 (wfCoeff θ₁ θ₂ σ) := by
    unfold scaleInt0
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' measurableSet_Ioo fun x hx => ?_
    rw [← ENNReal.ofReal_mul hc₁.le]
    exact ENNReal.ofReal_le_ofReal (hbd x hx).1
  rw [lintegral_rpow_Ioo_eq_top (by linarith) (by norm_num) (by norm_num),
    ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc₁).ne'] at hge
  exact hge

theorem wfCoeff_speedInt0_lt_top {θ₁ : ℝ} (θ₂ σ : ℝ) (hθ₁ : 0 < θ₁) :
    speedInt0 (wfCoeff θ₁ θ₂ σ) < ⊤ := by
  obtain ⟨_, c₂, _, hc₂, hbd⟩ := wfCoeff_speedDensity_power_bounds θ₁ θ₂ σ
  have hle : speedInt0 (wfCoeff θ₁ θ₂ σ) ≤
      ENNReal.ofReal c₂ * ∫⁻ x in Ioo (0 : ℝ) (1 / 2), ENNReal.ofReal (x ^ (θ₁ - 1)) := by
    unfold speedInt0
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' measurableSet_Ioo fun x hx => ?_
    rw [← ENNReal.ofReal_mul hc₂.le]
    exact ENNReal.ofReal_le_ofReal (hbd x hx).2
  exact lt_of_le_of_lt hle
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lintegral_rpow_Ioo_lt_top (by linarith)))

theorem wfCoeff_speedInt0_eq_top {θ₁ : ℝ} (θ₂ σ : ℝ) (hθ₁ : θ₁ ≤ 0) :
    speedInt0 (wfCoeff θ₁ θ₂ σ) = ⊤ := by
  obtain ⟨c₁, _, hc₁, _, hbd⟩ := wfCoeff_speedDensity_power_bounds θ₁ θ₂ σ
  rw [eq_top_iff]
  have hge : ENNReal.ofReal c₁ * ∫⁻ x in Ioo (0 : ℝ) (1 / 2), ENNReal.ofReal (x ^ (θ₁ - 1)) ≤
      speedInt0 (wfCoeff θ₁ θ₂ σ) := by
    unfold speedInt0
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' measurableSet_Ioo fun x hx => ?_
    rw [← ENNReal.ofReal_mul hc₁.le]
    exact ENNReal.ofReal_le_ofReal (hbd x hx).1
  rw [lintegral_rpow_Ioo_eq_top (by linarith) (by norm_num) (by norm_num),
    ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc₁).ne'] at hge
  exact hge

theorem wfCoeff_hasFellerClass0_exit (θ₂ σ : ℝ) :
    HasFellerClass0 (wfCoeff 0 θ₂ σ) .exit := by
  obtain ⟨s₁, s₂, hs₁, hs₂, hsbd⟩ := wfCoeff_scaleDensity_power_bounds 0 θ₂ σ
  obtain ⟨m₁, m₂, hm₁, hm₂, hmbd⟩ := wfCoeff_speedDensity_power_bounds 0 θ₂ σ
  refine ⟨?_, ?_⟩
  · have hle := double0_ofReal_le_mul
      (f₁ := scaleDensity (wfCoeff 0 θ₂ σ)) (f₂ := fun _ => (1 : ℝ))
      (g₁ := speedDensity (wfCoeff 0 θ₂ σ)) (g₂ := fun y => y⁻¹)
      hs₂.le hm₂.le
      (fun x hx => by simpa using (hsbd x hx).2)
      (fun x hx => by simpa [Real.rpow_neg_one] using (hmbd x hx).2)
    have hfin : (∫⁻ x in Ioo (0 : ℝ) (1 / 2), ENNReal.ofReal 1 *
        ∫⁻ y in Ioo x (1 / 2), ENNReal.ofReal y⁻¹) < ⊤ := by
      simpa using lintegral_log_double_lt_top
    exact lt_of_le_of_lt hle
      (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top) hfin)
  · rw [eq_top_iff]
    have hge : ENNReal.ofReal (m₁ * s₁ * (1 / 4)) *
        ∫⁻ x in Ioo (0 : ℝ) (1 / 4), ENNReal.ofReal x⁻¹ ≤ fellerN0 (wfCoeff 0 θ₂ σ) := by
      unfold fellerN0
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine le_trans ?_
        (lintegral_mono_set (Ioo_subset_Ioo_right (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2)))
      refine setLIntegral_mono' measurableSet_Ioo fun x hx => ?_
      have hx' : x ∈ Ioo (0 : ℝ) (1 / 2) := ⟨hx.1, by linarith [hx.2]⟩
      have hm_le : ENNReal.ofReal (m₁ * x⁻¹) ≤ ENNReal.ofReal (speedDensity (wfCoeff 0 θ₂ σ) x) :=
        ENNReal.ofReal_le_ofReal (by simpa [Real.rpow_neg_one] using (hmbd x hx').1)
      have hs_inner : ENNReal.ofReal (s₁ * (1 / 4)) ≤
          ∫⁻ y in Ioo x (1 / 2), ENNReal.ofReal (scaleDensity (wfCoeff 0 θ₂ σ) y) := by
        calc
          ENNReal.ofReal (s₁ * (1 / 4))
            = ENNReal.ofReal s₁ * volume (Ioo (1 / 4 : ℝ) (1 / 2)) := by
                rw [Real.volume_Ioo, ENNReal.ofReal_mul hs₁.le]
                norm_num
          _ = ∫⁻ _ in Ioo (1 / 4 : ℝ) (1 / 2), ENNReal.ofReal s₁ :=
                (setLIntegral_const _ _).symm
          _ ≤ ∫⁻ y in Ioo (1 / 4 : ℝ) (1 / 2), ENNReal.ofReal (scaleDensity (wfCoeff 0 θ₂ σ) y) :=
                setLIntegral_mono' measurableSet_Ioo fun y hy =>
                  ENNReal.ofReal_le_ofReal (by
                    simpa using (hsbd y ⟨by linarith [hy.1], hy.2⟩).1)
          _ ≤ ∫⁻ y in Ioo x (1 / 2), ENNReal.ofReal (scaleDensity (wfCoeff 0 θ₂ σ) y) :=
                lintegral_mono_set (Ioo_subset_Ioo_left hx.2.le)
      calc
        ENNReal.ofReal (m₁ * s₁ * (1 / 4)) * ENNReal.ofReal x⁻¹
          = ENNReal.ofReal (m₁ * x⁻¹) * ENNReal.ofReal (s₁ * (1 / 4)) := by
              rw [← ENNReal.ofReal_mul (by positivity),
                ← ENNReal.ofReal_mul (mul_nonneg hm₁.le (inv_nonneg.mpr hx.1.le))]
              congr 1
              ring
        _ ≤ ENNReal.ofReal (speedDensity (wfCoeff 0 θ₂ σ) x) *
              ∫⁻ y in Ioo x (1 / 2), ENNReal.ofReal (scaleDensity (wfCoeff 0 θ₂ σ) y) :=
              mul_le_mul' hm_le hs_inner
    rw [lintegral_inv_Ioo_eq_top (by norm_num),
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne'] at hge
    exact hge

theorem wfCoeff_hasFellerClass0_regular {θ₁ : ℝ} (θ₂ σ : ℝ) (hθ₁0 : 0 < θ₁) (hθ₁1 : θ₁ < 1) :
    HasFellerClass0 (wfCoeff θ₁ θ₂ σ) .regular :=
  hasFellerClass0_regular_of_scaleInt0_and_speedInt0
    (wfCoeff_scaleInt0_lt_top θ₂ σ hθ₁1) (wfCoeff_speedInt0_lt_top θ₂ σ hθ₁0)

theorem wfCoeff_hasFellerClass0_entrance {θ₁ : ℝ} (θ₂ σ : ℝ) (hθ₁ : 1 ≤ θ₁) :
    HasFellerClass0 (wfCoeff θ₁ θ₂ σ) .entrance := by
  obtain ⟨s₁, s₂, hs₁, hs₂, hsbd⟩ := wfCoeff_scaleDensity_power_bounds θ₁ θ₂ σ
  obtain ⟨m₁, m₂, hm₁, hm₂, hmbd⟩ := wfCoeff_speedDensity_power_bounds θ₁ θ₂ σ
  refine ⟨?_, ?_⟩
  · rw [eq_top_iff]
    have hδ : 0 < m₁ * (1 / 4 : ℝ) ^ (θ₁ - 1) := by positivity
    have hge : ENNReal.ofReal (s₁ * (m₁ * (1 / 4 : ℝ) ^ (θ₁ - 1)) * (1 / 4)) *
        ∫⁻ x in Ioo (0 : ℝ) (1 / 4), ENNReal.ofReal (x ^ (-θ₁)) ≤
        fellerSigma0 (wfCoeff θ₁ θ₂ σ) := by
      unfold fellerSigma0
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine le_trans ?_
        (lintegral_mono_set (Ioo_subset_Ioo_right (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2)))
      refine setLIntegral_mono' measurableSet_Ioo fun x hx => ?_
      have hx' : x ∈ Ioo (0 : ℝ) (1 / 2) := ⟨hx.1, by linarith [hx.2]⟩
      have hs_le : ENNReal.ofReal (s₁ * x ^ (-θ₁)) ≤
          ENNReal.ofReal (scaleDensity (wfCoeff θ₁ θ₂ σ) x) :=
        ENNReal.ofReal_le_ofReal (hsbd x hx').1
      have hm_inner : ENNReal.ofReal (m₁ * (1 / 4 : ℝ) ^ (θ₁ - 1) * (1 / 4)) ≤
          ∫⁻ y in Ioo x (1 / 2), ENNReal.ofReal (speedDensity (wfCoeff θ₁ θ₂ σ) y) := by
        calc
          ENNReal.ofReal (m₁ * (1 / 4 : ℝ) ^ (θ₁ - 1) * (1 / 4))
            = ENNReal.ofReal (m₁ * (1 / 4 : ℝ) ^ (θ₁ - 1)) * volume (Ioo (1 / 4 : ℝ) (1 / 2)) := by
                rw [Real.volume_Ioo, ENNReal.ofReal_mul hδ.le]
                norm_num
          _ = ∫⁻ _ in Ioo (1 / 4 : ℝ) (1 / 2), ENNReal.ofReal (m₁ * (1 / 4 : ℝ) ^ (θ₁ - 1)) :=
                (setLIntegral_const _ _).symm
          _ ≤ ∫⁻ y in Ioo (1 / 4 : ℝ) (1 / 2), ENNReal.ofReal (speedDensity (wfCoeff θ₁ θ₂ σ) y) :=
                setLIntegral_mono' measurableSet_Ioo fun y hy => by
                  refine ENNReal.ofReal_le_ofReal ?_
                  have hpow : (1 / 4 : ℝ) ^ (θ₁ - 1) ≤ y ^ (θ₁ - 1) :=
                    Real.rpow_le_rpow (by norm_num) hy.1.le (by linarith)
                  exact (mul_le_mul_of_nonneg_left hpow hm₁.le).trans
                    (hmbd y ⟨by linarith [hy.1], hy.2⟩).1
          _ ≤ ∫⁻ y in Ioo x (1 / 2), ENNReal.ofReal (speedDensity (wfCoeff θ₁ θ₂ σ) y) :=
                lintegral_mono_set (Ioo_subset_Ioo_left hx.2.le)
      calc
        ENNReal.ofReal (s₁ * (m₁ * (1 / 4 : ℝ) ^ (θ₁ - 1)) * (1 / 4)) * ENNReal.ofReal (x ^ (-θ₁))
          = ENNReal.ofReal (s₁ * x ^ (-θ₁)) *
              ENNReal.ofReal (m₁ * (1 / 4 : ℝ) ^ (θ₁ - 1) * (1 / 4)) := by
              rw [← ENNReal.ofReal_mul (by positivity),
                ← ENNReal.ofReal_mul (mul_nonneg hs₁.le (Real.rpow_nonneg hx.1.le _))]
              congr 1
              ring
        _ ≤ ENNReal.ofReal (scaleDensity (wfCoeff θ₁ θ₂ σ) x) *
              ∫⁻ y in Ioo x (1 / 2), ENNReal.ofReal (speedDensity (wfCoeff θ₁ θ₂ σ) y) :=
              mul_le_mul' hs_le hm_inner
    rw [lintegral_rpow_Ioo_eq_top (by linarith) (by norm_num) (by norm_num),
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne'] at hge
    exact hge
  · rcases hθ₁.eq_or_lt with rfl | hgt
    · have hle := double0_ofReal_le_mul
        (f₁ := speedDensity (wfCoeff 1 θ₂ σ)) (f₂ := fun _ => (1 : ℝ))
        (g₁ := scaleDensity (wfCoeff 1 θ₂ σ)) (g₂ := fun y => y⁻¹)
        hm₂.le hs₂.le
        (fun x hx => by simpa using (hmbd x hx).2)
        (fun x hx => by simpa [Real.rpow_neg_one] using (hsbd x hx).2)
      have hfin : (∫⁻ x in Ioo (0 : ℝ) (1 / 2), ENNReal.ofReal 1 *
          ∫⁻ y in Ioo x (1 / 2), ENNReal.ofReal y⁻¹) < ⊤ := by
        simpa using lintegral_log_double_lt_top
      exact lt_of_le_of_lt hle
        (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top) hfin)
    · have hle := double0_ofReal_le_mul hm₂.le hs₂.le
        (fun x hx => (hmbd x hx).2) (fun x hx => (hsbd x hx).2)
      exact lt_of_le_of_lt hle
        (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
          (lintegral_power_double_lt_top hgt))

theorem wfCoeff_hasFellerClass1_exit (θ₁ σ : ℝ) :
    HasFellerClass1 (wfCoeff θ₁ 0 σ) .exit := by
  rw [wfCoeff_hasFellerClass1_iff_hasFellerClass0]
  exact wfCoeff_hasFellerClass0_exit θ₁ (-σ)

theorem wfCoeff_hasFellerClass1_regular (θ₁ : ℝ) {θ₂ : ℝ} (σ : ℝ)
    (hθ₂0 : 0 < θ₂) (hθ₂1 : θ₂ < 1) :
    HasFellerClass1 (wfCoeff θ₁ θ₂ σ) .regular := by
  rw [wfCoeff_hasFellerClass1_iff_hasFellerClass0]
  exact wfCoeff_hasFellerClass0_regular θ₁ (-σ) hθ₂0 hθ₂1

theorem wfCoeff_hasFellerClass1_entrance (θ₁ : ℝ) {θ₂ : ℝ} (σ : ℝ) (hθ₂ : 1 ≤ θ₂) :
    HasFellerClass1 (wfCoeff θ₁ θ₂ σ) .entrance := by
  rw [wfCoeff_hasFellerClass1_iff_hasFellerClass0]
  exact wfCoeff_hasFellerClass0_entrance θ₁ (-σ) hθ₂

def geometricBrownianCoeff : DiffCoeff1D where
  a := fun _ => 0
  b := fun x => x ^ 2

theorem scaleDensity_geometricBrownianCoeff (x : ℝ) :
    scaleDensity geometricBrownianCoeff x = 1 := by
  unfold scaleDensity geometricBrownianCoeff
  simp

theorem speedDensity_geometricBrownianCoeff (x : ℝ) :
    speedDensity geometricBrownianCoeff x = (x ^ 2)⁻¹ := by
  unfold speedDensity
  rw [scaleDensity_geometricBrownianCoeff]
  simp [geometricBrownianCoeff]

theorem geometricBrownianCoeff_fellerSigma0_eq_top :
    fellerSigma0 geometricBrownianCoeff = ⊤ := by
  rw [eq_top_iff]
  have hge : ENNReal.ofReal (2⁻¹ : ℝ) *
      ∫⁻ x in Ioo (0 : ℝ) (1 / 4), ENNReal.ofReal x⁻¹ ≤
      fellerSigma0 geometricBrownianCoeff := by
    unfold fellerSigma0
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine le_trans ?_
      (lintegral_mono_set (Ioo_subset_Ioo_right (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2)))
    refine setLIntegral_mono' measurableSet_Ioo fun x hx => ?_
    rw [scaleDensity_geometricBrownianCoeff, ENNReal.ofReal_one, one_mul]
    have hEq : ∫⁻ y in Ioo x (1 / 2),
        ENNReal.ofReal (speedDensity geometricBrownianCoeff y) =
        ENNReal.ofReal (x⁻¹ - 2) := by
      have hcongr : ∫⁻ y in Ioo x (1 / 2),
          ENNReal.ofReal (speedDensity geometricBrownianCoeff y) =
          ∫⁻ y in Ioo x (1 / 2), ENNReal.ofReal ((y ^ 2)⁻¹) :=
        setLIntegral_congr_fun measurableSet_Ioo fun y _ => by
          rw [speedDensity_geometricBrownianCoeff]
      rw [hcongr]
      have hx2 : x ≤ 1 / 2 := by linarith [hx.2]
      have hcont : ContinuousOn (fun y : ℝ => (y ^ 2)⁻¹) (uIcc x (1 / 2)) :=
        (Continuous.continuousOn (by fun_prop)).inv₀ fun y hy => by
          rw [uIcc_of_le hx2] at hy
          exact pow_ne_zero 2 (lt_of_lt_of_le hx.1 hy.1).ne'
      rw [setLIntegral_ofReal_Ioo_eq hx2 hcont.intervalIntegrable
        (fun y _ => inv_nonneg.mpr (sq_nonneg y))]
      have hderiv : ∀ y ∈ uIcc x (1 / 2), HasDerivAt (fun t : ℝ => -t⁻¹) ((y ^ 2)⁻¹) y := by
        intro y hy
        rw [uIcc_of_le hx2] at hy
        have hy0 : y ≠ 0 := (lt_of_lt_of_le hx.1 hy.1).ne'
        simpa using (hasDerivAt_inv hy0).fun_neg
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
      congr 1
      norm_num
      ring
    rw [hEq, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2⁻¹)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : (2⁻¹ * x⁻¹) * x ≤ (x⁻¹ - 2) * x := by
      have hx0 : x ≠ 0 := hx.1.ne'
      rw [mul_assoc, inv_mul_cancel₀ hx0, mul_one, sub_mul, inv_mul_cancel₀ hx0]
      linarith [hx.2]
    exact le_of_mul_le_mul_right h1 hx.1
  rw [lintegral_inv_Ioo_eq_top (by norm_num),
    ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by norm_num)).ne'] at hge
  exact hge

theorem geometricBrownianCoeff_fellerN0_eq_top :
    fellerN0 geometricBrownianCoeff = ⊤ := by
  rw [eq_top_iff]
  have hge : ENNReal.ofReal (1 / 4 : ℝ) *
      ∫⁻ x in Ioo (0 : ℝ) (1 / 4), ENNReal.ofReal x⁻¹ ≤
      fellerN0 geometricBrownianCoeff := by
    unfold fellerN0
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine le_trans ?_
      (lintegral_mono_set (Ioo_subset_Ioo_right (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2)))
    refine setLIntegral_mono' measurableSet_Ioo fun x hx => ?_
    have hm_le : ENNReal.ofReal x⁻¹ ≤
        ENNReal.ofReal (speedDensity geometricBrownianCoeff x) := by
      rw [speedDensity_geometricBrownianCoeff]
      refine ENNReal.ofReal_le_ofReal ?_
      exact inv_anti₀ (sq_pos_of_pos hx.1) (by nlinarith [hx.1, hx.2])
    have hs_inner : ENNReal.ofReal (1 / 4 : ℝ) ≤
        ∫⁻ y in Ioo x (1 / 2), ENNReal.ofReal (scaleDensity geometricBrownianCoeff y) := by
      calc
        ENNReal.ofReal (1 / 4 : ℝ)
          = volume (Ioo (1 / 4 : ℝ) (1 / 2)) := by
              rw [Real.volume_Ioo]
              norm_num
        _ = ∫⁻ _ in Ioo (1 / 4 : ℝ) (1 / 2), ENNReal.ofReal 1 := by
              rw [setLIntegral_const, ENNReal.ofReal_one, one_mul]
        _ = ∫⁻ y in Ioo (1 / 4 : ℝ) (1 / 2),
              ENNReal.ofReal (scaleDensity geometricBrownianCoeff y) :=
              setLIntegral_congr_fun measurableSet_Ioo fun y _ => by
                rw [scaleDensity_geometricBrownianCoeff]
        _ ≤ ∫⁻ y in Ioo x (1 / 2),
              ENNReal.ofReal (scaleDensity geometricBrownianCoeff y) :=
              lintegral_mono_set (Ioo_subset_Ioo_left hx.2.le)
    rw [mul_comm]
    exact mul_le_mul' hm_le hs_inner
  rw [lintegral_inv_Ioo_eq_top (by norm_num),
    ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by norm_num)).ne'] at hge
  exact hge

theorem geometricBrownianCoeff_hasFellerClass0_natural :
    HasFellerClass0 geometricBrownianCoeff .natural :=
  ⟨geometricBrownianCoeff_fellerSigma0_eq_top, geometricBrownianCoeff_fellerN0_eq_top⟩

noncomputable def logBrownianCoeff : DiffCoeff1D where
  a := fun x => x / 2
  b := fun x => x ^ 2

theorem scaleDensity_logBrownianCoeff {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    scaleDensity logBrownianCoeff x = (2 * x)⁻¹ := by
  have hsub : uIcc (1 / 2 : ℝ) x ⊆ Ioo (0 : ℝ) 1 := by
    intro y hy
    rw [mem_uIcc] at hy
    rcases hy with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨by linarith, lt_of_le_of_lt h2 hx.2⟩
    · exact ⟨lt_of_lt_of_le hx.1 h1, by linarith⟩
  have hcongr : ∫ y in (1 / 2 : ℝ)..x, 2 * logBrownianCoeff.a y / logBrownianCoeff.b y =
      ∫ y in (1 / 2 : ℝ)..x, y⁻¹ := by
    refine intervalIntegral.integral_congr fun y hy => ?_
    have hy0 : y ≠ 0 := (hsub hy).1.ne'
    simp only [logBrownianCoeff]
    field_simp
  unfold scaleDensity
  rw [hcongr, integral_inv_of_pos (by norm_num) hx.1]
  have hdiv : x / (1 / 2 : ℝ) = 2 * x := by ring
  rw [hdiv, Real.exp_neg, Real.exp_log (by linarith [hx.1])]

theorem speedDensity_logBrownianCoeff {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    speedDensity logBrownianCoeff x = 2 * x⁻¹ := by
  unfold speedDensity
  rw [scaleDensity_logBrownianCoeff hx]
  have hx0 : x ≠ 0 := hx.1.ne'
  simp only [logBrownianCoeff]
  field_simp

theorem logBrownianCoeff_scaleInt0_eq_top :
    scaleInt0 logBrownianCoeff = ⊤ := by
  rw [eq_top_iff]
  have hge : ENNReal.ofReal (2⁻¹ : ℝ) *
      ∫⁻ x in Ioo (0 : ℝ) (1 / 2), ENNReal.ofReal x⁻¹ ≤
      scaleInt0 logBrownianCoeff := by
    unfold scaleInt0
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' measurableSet_Ioo fun x hx => ?_
    rw [scaleDensity_logBrownianCoeff ⟨hx.1, by linarith [hx.2]⟩,
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2⁻¹), mul_inv]
  rw [lintegral_inv_Ioo_eq_top (by norm_num),
    ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by norm_num)).ne'] at hge
  exact hge

theorem logBrownianCoeff_speedInt0_eq_top :
    speedInt0 logBrownianCoeff = ⊤ := by
  rw [eq_top_iff]
  have hge : ENNReal.ofReal (2 : ℝ) *
      ∫⁻ x in Ioo (0 : ℝ) (1 / 2), ENNReal.ofReal x⁻¹ ≤
      speedInt0 logBrownianCoeff := by
    unfold speedInt0
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' measurableSet_Ioo fun x hx => ?_
    rw [speedDensity_logBrownianCoeff ⟨hx.1, by linarith [hx.2]⟩,
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
  rw [lintegral_inv_Ioo_eq_top (by norm_num),
    ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by norm_num)).ne'] at hge
  exact hge

theorem logBrownianCoeff_fellerSigma0_eq_top :
    fellerSigma0 logBrownianCoeff = ⊤ := by
  rw [eq_top_iff]
  have hge : ENNReal.ofReal (2⁻¹ : ℝ) *
      ∫⁻ x in Ioo (0 : ℝ) (1 / 4), ENNReal.ofReal x⁻¹ ≤
      fellerSigma0 logBrownianCoeff := by
    unfold fellerSigma0
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine le_trans ?_
      (lintegral_mono_set (Ioo_subset_Ioo_right (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2)))
    refine setLIntegral_mono' measurableSet_Ioo fun x hx => ?_
    have hs_eq : ENNReal.ofReal (2⁻¹ : ℝ) * ENNReal.ofReal x⁻¹ =
        ENNReal.ofReal (scaleDensity logBrownianCoeff x) := by
      rw [scaleDensity_logBrownianCoeff ⟨hx.1, by linarith [hx.2]⟩,
        ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2⁻¹), mul_inv]
    have hm_inner : (1 : ℝ≥0∞) ≤
        ∫⁻ y in Ioo x (1 / 2), ENNReal.ofReal (speedDensity logBrownianCoeff y) := by
      calc
        (1 : ℝ≥0∞) = ENNReal.ofReal 4 * volume (Ioo (1 / 4 : ℝ) (1 / 2)) := by
            rw [Real.volume_Ioo, ← ENNReal.ofReal_mul (by norm_num)]
            norm_num
        _ = ∫⁻ _ in Ioo (1 / 4 : ℝ) (1 / 2), ENNReal.ofReal 4 :=
            (setLIntegral_const _ _).symm
        _ ≤ ∫⁻ y in Ioo (1 / 4 : ℝ) (1 / 2),
              ENNReal.ofReal (speedDensity logBrownianCoeff y) := by
            refine setLIntegral_mono' measurableSet_Ioo fun y hy => ?_
            rw [speedDensity_logBrownianCoeff ⟨by linarith [hy.1], by linarith [hy.2]⟩]
            refine ENNReal.ofReal_le_ofReal ?_
            have hy0 : 0 < y := by linarith [hy.1]
            have h1 : (4 : ℝ) * y ≤ (2 * y⁻¹) * y := by
              have hne : y ≠ 0 := hy0.ne'
              field_simp
              linarith [hy.2]
            exact le_of_mul_le_mul_right h1 hy0
        _ ≤ ∫⁻ y in Ioo x (1 / 2),
              ENNReal.ofReal (speedDensity logBrownianCoeff y) :=
            lintegral_mono_set (Ioo_subset_Ioo_left hx.2.le)
    rw [hs_eq]
    simpa using mul_le_mul' le_rfl hm_inner
  rw [lintegral_inv_Ioo_eq_top (by norm_num),
    ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by norm_num)).ne'] at hge
  exact hge

theorem logBrownianCoeff_fellerN0_eq_top :
    fellerN0 logBrownianCoeff = ⊤ := by
  rw [eq_top_iff]
  have hge : ENNReal.ofReal (1 / 2 : ℝ) *
      ∫⁻ x in Ioo (0 : ℝ) (1 / 4), ENNReal.ofReal x⁻¹ ≤
      fellerN0 logBrownianCoeff := by
    unfold fellerN0
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine le_trans ?_
      (lintegral_mono_set (Ioo_subset_Ioo_right (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2)))
    refine setLIntegral_mono' measurableSet_Ioo fun x hx => ?_
    have hm_eq : ENNReal.ofReal (speedDensity logBrownianCoeff x) =
        ENNReal.ofReal 2 * ENNReal.ofReal x⁻¹ := by
      rw [speedDensity_logBrownianCoeff ⟨hx.1, by linarith [hx.2]⟩,
        ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have hs_inner : ENNReal.ofReal (1 / 4 : ℝ) ≤
        ∫⁻ y in Ioo x (1 / 2), ENNReal.ofReal (scaleDensity logBrownianCoeff y) := by
      calc
        ENNReal.ofReal (1 / 4 : ℝ)
          = volume (Ioo (1 / 4 : ℝ) (1 / 2)) := by
              rw [Real.volume_Ioo]
              norm_num
        _ = ∫⁻ _ in Ioo (1 / 4 : ℝ) (1 / 2), ENNReal.ofReal 1 := by
              rw [setLIntegral_const, ENNReal.ofReal_one, one_mul]
        _ ≤ ∫⁻ y in Ioo (1 / 4 : ℝ) (1 / 2),
              ENNReal.ofReal (scaleDensity logBrownianCoeff y) := by
            refine setLIntegral_mono' measurableSet_Ioo fun y hy => ?_
            rw [scaleDensity_logBrownianCoeff ⟨by linarith [hy.1], by linarith [hy.2]⟩]
            refine ENNReal.ofReal_le_ofReal ?_
            have h2y : 0 < 2 * y := by linarith [hy.1]
            have h1 : (1 : ℝ) * (2 * y) ≤ (2 * y)⁻¹ * (2 * y) := by
              rw [inv_mul_cancel₀ h2y.ne']
              linarith [hy.2]
            exact le_of_mul_le_mul_right h1 h2y
        _ ≤ ∫⁻ y in Ioo x (1 / 2),
              ENNReal.ofReal (scaleDensity logBrownianCoeff y) :=
            lintegral_mono_set (Ioo_subset_Ioo_left hx.2.le)
    calc
      ENNReal.ofReal (1 / 2 : ℝ) * ENNReal.ofReal x⁻¹
        = (ENNReal.ofReal 2 * ENNReal.ofReal x⁻¹) * ENNReal.ofReal (1 / 4 : ℝ) := by
            rw [mul_right_comm, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
            norm_num
      _ ≤ ENNReal.ofReal (speedDensity logBrownianCoeff x) *
            ∫⁻ y in Ioo x (1 / 2), ENNReal.ofReal (scaleDensity logBrownianCoeff y) := by
            rw [hm_eq]
            exact mul_le_mul' le_rfl hs_inner
  rw [lintegral_inv_Ioo_eq_top (by norm_num),
    ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by norm_num)).ne'] at hge
  exact hge

theorem logBrownianCoeff_hasFellerClass0_natural :
    HasFellerClass0 logBrownianCoeff .natural :=
  ⟨logBrownianCoeff_fellerSigma0_eq_top, logBrownianCoeff_fellerN0_eq_top⟩

theorem fellerBoundaryClass_all_four_inhabited :
    ∀ cls : FellerBoundaryClass, ∃ c : DiffCoeff1D, HasFellerClass0 c cls
  | .regular =>
      ⟨wfCoeff (1 / 2) 0 0, wfCoeff_hasFellerClass0_regular 0 0 (by norm_num) (by norm_num)⟩
  | .exit => ⟨wfCoeff 0 0 0, wfCoeff_hasFellerClass0_exit 0 0⟩
  | .entrance => ⟨wfCoeff 1 0 0, wfCoeff_hasFellerClass0_entrance 0 0 le_rfl⟩
  | .natural => ⟨geometricBrownianCoeff, geometricBrownianCoeff_hasFellerClass0_natural⟩

end Rhone.Diffusion
