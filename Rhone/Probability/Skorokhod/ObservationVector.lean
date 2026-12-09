/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Probability.Skorokhod.TimeL1

/-! # Joint convergence of time-integrated finite-state path observations -/

@[expose] public section

namespace Rhone.MarkovChain

open Filter MeasureTheory Topology External.RandomTrees.Skorokhod
open scoped NNReal ENNReal

private theorem exists_lipschitz_state_decoder {S : Type*} [Finite S] {I : Type*}
    (g : I → S → ℝ) (C : ℝ) (hC : ∀ i s, ‖g i s‖ ≤ C) :
    ∃ code : S → ℝ, ∃ B : ℝ, (∀ s, ‖code s‖ ≤ B) ∧
      ∃ (K : ℝ≥0) (d : I → ℝ → ℝ), (∀ i, LipschitzWith K (d i)) ∧
        ∀ i s, d i (code s) = g i s := by
  classical
  let : Fintype S := Fintype.ofFinite S
  let e := Fintype.equivFin S
  let code (s : S) : ℝ := ((e s).val : ℝ)
  have hsep (s t : S) (hne : s ≠ t) : 1 ≤ dist (code s) (code t) := by
    have hd : (e s).val ≠ (e t).val := fun h => hne (e.injective (Fin.ext h))
    rcases lt_or_gt_of_ne hd with h | h
    · have h1 : ((e s).val : ℝ) + 1 ≤ ((e t).val : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt h
      rw [dist_comm, Real.dist_eq, abs_of_nonneg (by dsimp [code]; linarith)]
      dsimp [code]
      linarith
    · have h1 : ((e t).val : ℝ) + 1 ≤ ((e s).val : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt h
      rw [Real.dist_eq, abs_of_nonneg (by dsimp [code]; linarith)]
      dsimp [code]
      linarith
  have hcode : Function.Injective code := by
    intro s t h
    by_contra hne
    have hh := hsep s t hne
    rw [h, dist_self] at hh
    norm_num at hh
  refine ⟨code, Fintype.card S, fun s => ?_, ?_⟩
  · rw [show ‖code s‖ = ((e s).val : ℝ) by simp [code]]
    exact_mod_cast (e s).isLt.le
  · let K := Real.toNNReal (max 0 (2 * C))
    let f (i : I) (x : ℝ) :=
      if hx : x ∈ Set.range code then g i (Classical.choose hx) else 0
    have hf (i : I) (s : S) : f i (code s) = g i s := by
      have hs : code s ∈ Set.range code := Set.mem_range_self s
      change (if hx : code s ∈ Set.range code then g i (Classical.choose hx) else 0) = g i s
      rw [dite_eq_left hs, hcode (Classical.choose_spec hs)]
    have hL (i : I) : LipschitzOnWith K (f i) (Set.range code) := by
      apply LipschitzOnWith.of_dist_le_mul
      intro x hx y hy
      obtain ⟨s, rfl⟩ := hx
      obtain ⟨t, rfl⟩ := hy
      by_cases hst : s = t
      · subst t
        simp
      · rw [hf, hf]
        calc
          dist (g i s) (g i t) ≤ 2 * C :=
            (dist_le_norm_add_norm _ _).trans (by linarith [hC i s, hC i t])
          _ ≤ K := by
            rw [show (K : ℝ) = max 0 (2 * C) from Real.coe_toNNReal _ (le_max_left _ _)]
            exact le_max_right _ _
          _ ≤ (K : ℝ) * dist (code s) (code t) :=
            le_mul_of_one_le_right K.coe_nonneg (hsep s t hst)
    choose d hd he using fun i => (hL i).extend_real
    exact ⟨K, d, hd, fun i s => (he i (Set.mem_range_self s)).symm.trans (hf i s)⟩

variable {T : ℝ} {S : Type*} [MetricSpace S] [Finite S] [MeasurableSpace S] [BorelSpace S]
  [MeasurableSpace (D T S)] [BorelSpace (D T S)]

/-- Source: ethier_kurtz1986, ch. 3, sec. 5. -/
theorem tendsto_integrated_pathVector_of_orderedFDD
    (hT : 0 ≤ T) (κ : Measure (Set.Icc (0 : ℝ) T)) [IsFiniteMeasure κ]
    {I : Type*} [Finite I] (g : I → S → ℝ) (C : ℝ) (hC : ∀ i s, ‖g i s‖ ≤ C)
    (μ : ℕ → ProbabilityMeasure (D T S)) (ν : ProbabilityMeasure (D T S))
    (hfdd : ∀ {m : ℕ} (t : Fin m → Set.Icc (0 : ℝ) T), Monotone t → ∀ z : Fin m → S,
      Tendsto (fun N => (μ N).toMeasure.real {p | ∀ i, p (t i) = z i}) atTop
        (𝓝 (ν.toMeasure.real {p | ∀ i, p (t i) = z i}))) :
    Tendsto (fun N => (μ N).map (fun (p : D T S) i => ∫ t, g i (p t) ∂κ))
      atTop (𝓝 (ν.map (fun (p : D T S) i => ∫ t, g i (p t) ∂κ))) := by
  classical
  let : MeasurableSpace (Lp ℝ 1 κ) := borel _
  let : BorelSpace (Lp ℝ 1 κ) := ⟨rfl⟩
  obtain ⟨code, B, hB, K, d, hd, he⟩ := exists_lipschitz_state_decoder g C hC
  let E := pathTimeL1 hT κ code B hB
  have hE : Measurable E := measurable_pathTimeL1 hT κ code B hB
  let d₀ (i : I) (x : ℝ) := d i x - d i 0
  have hd₀ (i : I) : LipschitzWith K (d₀ i) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa only [d₀, dist_sub_right] using (hd i).dist_le_mul x y
  have h0 (i : I) : d₀ i 0 = 0 := sub_self _
  let F (u : Lp ℝ 1 κ) (i : I) :=
    L1.integral ((hd₀ i).compLp (h0 i) u) + κ.real Set.univ * d i 0
  have hF : Continuous F := continuous_pi fun i =>
    (L1.continuous_integral.comp ((hd₀ i).continuous_compLp (h0 i))).add_const _
  have hFE : F ∘ E = fun (p : D T S) i => ∫ t, g i (p t) ∂κ := by
    funext p i
    have hi : Integrable (fun t => g i (p t)) κ :=
      integrable_pathTimeCode hT κ (g i) C (hC i) p
    have hc : Integrable (fun _ : Set.Icc (0 : ℝ) T => d i 0) κ := integrable_const _
    have hcomp : ((hd₀ i).compLp (h0 i) (E p)) =ᵐ[κ]
        fun t => g i (p t) - d i 0 := by
      filter_upwards [(hd₀ i).coeFn_compLp (h0 i) (E p),
        (integrable_pathTimeCode hT κ code B hB p).coeFn_toL1] with t h1 h2
      change E p t = code (p t) at h2
      simp only [h1, Function.comp_apply, h2, d₀, he]
    change L1.integral ((hd₀ i).compLp (h0 i) (E p)) + _ = _
    rw [L1.integral_eq_integral, integral_congr_ae hcomp, integral_sub hi hc,
      integral_const, smul_eq_mul, sub_add_cancel]
  have h := (ProbabilityMeasure.continuous_map hF).continuousAt.tendsto.comp
    (tendsto_pathTimeL1_of_orderedFDD hT κ code B hB μ ν hfdd)
  have hm (P : ProbabilityMeasure (D T S)) : (P.map E).map F = P.map (F ∘ E) :=
    Subtype.ext (Measure.map_map hF.measurable hE)
  change Tendsto (fun N => ((μ N).map E).map F) atTop (𝓝 ((ν.map E).map F)) at h
  simpa only [hm, hFE] using h

end Rhone.MarkovChain
