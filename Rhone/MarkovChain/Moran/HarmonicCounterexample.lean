/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.MarkovChain.HouseOfCards.EffectiveSpectrum
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Census harmonic mean does not determine the effective size of Moran cycles -/

@[expose] public section

namespace Rhone.MarkovChain.IsolatedDemes

open Finset Rhone.MarkovChain Rhone.MarkovChain.EffectiveSpectrum

noncomputable def birthOp (N : ℕ) (f : ℕ → ℝ) (i : ℕ) : ℝ :=
  ((i : ℝ) / N) * f (i + 1) + (1 - (i : ℝ) / N) * f i

noncomputable def deathOp (N : ℕ) (f : ℕ → ℝ) (i : ℕ) : ℝ :=
  ((i : ℝ) / N) * f (i - 1) + (1 - (i : ℝ) / N) * f i

noncomputable def h1Cycle (f : ℕ → ℝ) : ℕ → ℝ :=
  moranOp 2 (birthOp 2 (moranOp 3 (deathOp 3 f)))

noncomputable def harmonicMean (l : List ℝ) : ℝ := l.length / (l.map (fun x => x⁻¹)).sum

theorem birthOp_good : Good 2 3 (birthOp 2) := by
  refine ⟨fun i j => (if j = i + 1 then (i : ℝ) / 2 else 0) +
    (if j = i then 1 - (i : ℝ) / 2 else 0), ?_, ?_, ?_⟩
  · intro i hi j hj
    interval_cases i <;> (dsimp only; split_ifs <;> norm_num)
  · intro i hi
    interval_cases i <;> simp [Finset.sum_range_succ]
  · intro f i hi
    interval_cases i
    · simp [birthOp]
    · simp [birthOp, Finset.sum_range_succ]; ring
    · simp [birthOp]

theorem deathOp_good : Good 3 2 (deathOp 3) := by
  refine ⟨fun i j => (if j + 1 = i then (i : ℝ) / 3 else 0) +
    (if j = i then 1 - (i : ℝ) / 3 else 0), ?_, ?_, ?_⟩
  · intro i hi j hj
    interval_cases i <;> (dsimp only; split_ifs <;> norm_num)
  · intro i hi
    interval_cases i <;> simp [Finset.sum_range_succ]
  · intro f i hi
    interval_cases i <;> simp [deathOp, Finset.sum_range_succ]

theorem moran_two_Hfun : ∀ i ≤ 2, moranOp 2 (Hfun 2) i = (1 / 2) * Hfun 2 i := by
  intro i hi
  rw [moranOp_Hfun 2 i hi]; norm_num

theorem moran_three_Hfun : ∀ i ≤ 3, moranOp 3 (Hfun 3) i = (7 / 9) * Hfun 3 i := by
  intro i hi
  rw [moranOp_Hfun 3 i hi]; norm_num

theorem birth_two_Hfun : ∀ i ≤ 2, birthOp 2 (Hfun 3) i = (8 / 9) * Hfun 2 i := by
  intro i hi
  interval_cases i <;> norm_num [birthOp, Hfun]

theorem death_three_Hfun : ∀ i ≤ 3, deathOp 3 (Hfun 2) i = (3 / 4) * Hfun 3 i := by
  intro i hi
  interval_cases i <;> simp [deathOp, Hfun] <;> norm_num

theorem h1Cycle_good : Good 2 2 h1Cycle :=
  (moranOp_good 2).comp (birthOp_good.comp ((moranOp_good 3).comp deathOp_good))

theorem h1Cycle_Hfun : ∀ i ≤ 2, h1Cycle (Hfun 2) i = (7 / 27) * Hfun 2 i := by
  intro i hi
  have h3 := (moranOp_good 3).eig_comp (T' := deathOp 3) (f := Hfun 2) (g := Hfun 3)
    (h := Hfun 3) (a := 3 / 4) (b := 7 / 9) death_three_Hfun moran_three_Hfun
  have h2 := birthOp_good.eig_comp (T' := fun f => moranOp 3 (deathOp 3 f)) (f := Hfun 2)
    (g := Hfun 3) (h := Hfun 2) (a := 3 / 4 * (7 / 9)) (b := 8 / 9) h3 birth_two_Hfun
  have h1 := (moranOp_good 2).eig_comp (T' := fun f => birthOp 2 (moranOp 3 (deathOp 3 f)))
    (f := Hfun 2) (g := Hfun 2) (h := Hfun 2) (a := 3 / 4 * (7 / 9) * (8 / 9)) (b := 1 / 2) h2
    moran_two_Hfun
  have := h1 i hi
  unfold h1Cycle
  rw [this]; ring

theorem h1Cycle_perron :
    IsPerronRoot (killed 2 (fun i j => h1Cycle (fun y => if y = j then 1 else 0) i)) (7 / 27) := by
  refine perron_interior 2 _ _ (fun i hi j hj => ?_) (fun i hi => ?_)
  · exact h1Cycle_good.nonneg _ (fun l _ => by split_ifs <;> norm_num) i hi
  · have := h1Cycle_good.expand (Hfun 2) i hi
    rw [← h1Cycle_Hfun i hi, this]

theorem harmonicMean_h1 : harmonicMean [2, 2, 3, 3] = 12 / 5 := by
  unfold harmonicMean; norm_num

theorem census_harmonic_prediction_ne_cycle_multiplier :
    (1 - 1 / harmonicMean [2, 2, 3, 3]) ^ 4 ≠ (7 / 27 : ℝ) := by
  rw [harmonicMean_h1]; norm_num

/-- Source: felsenstein_teg2019, sec. VI.8, pp. 273–274, eq. (VI-55)–(VI-57). -/
theorem harmonic_mean_not_determine_moran_cycle :
    (∀ i ≤ 2, moranOp 2 (Hfun 2) i = (1 / 2) * Hfun 2 i) ∧
    (∀ i ≤ 2, birthOp 2 (Hfun 3) i = (8 / 9) * Hfun 2 i) ∧
    (∀ i ≤ 3, moranOp 3 (Hfun 3) i = (7 / 9) * Hfun 3 i) ∧
    (∀ i ≤ 3, deathOp 3 (Hfun 2) i = (3 / 4) * Hfun 3 i) ∧
    (∀ i ≤ 2, h1Cycle (Hfun 2) i = (7 / 27) * Hfun 2 i) ∧
    IsPerronRoot (killed 2 (fun i j => h1Cycle (fun y => if y = j then 1 else 0) i)) (7 / 27) ∧
    harmonicMean [2, 2, 3, 3] = 12 / 5 ∧
    (1 - 1 / harmonicMean [2, 2, 3, 3]) ^ 4 ≠ (7 / 27 : ℝ) ∧
    (1 - 1 / cycleNe (7 / 27) 4) ^ 4 = (7 / 27 : ℝ) ∧
    cycleNe (7 / 27) 4 ≠ harmonicMean [2, 2, 3, 3] := by
  refine ⟨moran_two_Hfun, birth_two_Hfun, moran_three_Hfun, death_three_Hfun, h1Cycle_Hfun,
    h1Cycle_perron, harmonicMean_h1, census_harmonic_prediction_ne_cycle_multiplier,
    cycleNe_spec (by norm_num) (by norm_num), ?_⟩
  intro h
  have := cycleNe_spec (L := (7 / 27 : ℝ)) (by norm_num) (T := 4) (by norm_num)
  rw [h] at this
  exact census_harmonic_prediction_ne_cycle_multiplier this

noncomputable def v6M1 : ℕ → ℕ := fun j => if j % 2 = 0 then 2 else 3
def v6k1 : ℕ → ℕ := fun j => if j % 2 = 0 then 1 else 2
noncomputable def v6M2 : ℕ → ℕ := fun j => if j % 2 = 0 then 2 else 4
def v6k2 : ℕ → ℕ := fun j => if j % 2 = 0 then 2 else 1

theorem v6_controls_periodic :
    (∀ j, 2 ≤ v6M1 j ∧ v6M1 (j + 2) = v6M1 j ∧ v6k1 (j + 2) = v6k1 j) ∧
    (∀ j, 2 ≤ v6M2 j ∧ v6M2 (j + 2) = v6M2 j ∧ v6k2 (j + 2) = v6k2 j) := by
  have hmod (j : ℕ) : (j + 2) % 2 = j % 2 := by omega
  constructor <;> intro j <;> simp only [v6M1, v6M2, v6k1, v6k2, hmod] <;>
    split <;> norm_num

theorem v6_multipliers :
    cycleMult v6M1 v6k1 2 = 49 / 486 ∧ cycleMult v6M2 v6k2 2 = 21 / 256 ∧
    cycleSteps v6k1 2 = 5 ∧ cycleSteps v6k2 2 = 5 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · norm_num [cycleMult, Finset.prod_range_succ, v6M1, v6k1]
  · norm_num [cycleMult, Finset.prod_range_succ, v6M2, v6k2]
  · simp [cycleSteps, Finset.sum_range_succ, v6k1]
  · simp [cycleSteps, Finset.sum_range_succ, v6k2]

theorem same_harmonic_mean_different_cycle_multiplier :
    harmonicMean [2, 2, 3, 3, 3] = 5 / 2 ∧ harmonicMean [2, 2, 2, 4, 4] = 5 / 2 ∧
    (∀ i ≤ 2, cycleOp v6M1 v6k1 2 (Hfun (v6M1 2)) i = (49 / 486) * Hfun 2 i) ∧
    (∀ i ≤ 2, cycleOp v6M2 v6k2 2 (Hfun (v6M2 2)) i = (21 / 256) * Hfun 2 i) ∧
    cycleSteps v6k1 2 = cycleSteps v6k2 2 ∧
    cycleMult v6M1 v6k1 2 ≠ cycleMult v6M2 v6k2 2 ∧
    cycleNe (cycleMult v6M1 v6k1 2) 5 ≠ cycleNe (cycleMult v6M2 v6k2 2) 5 := by
  obtain ⟨m1, m2, s1, s2⟩ := v6_multipliers
  have p1 := periodic_eigen v6M1 v6k1 2 (by decide)
    (fun j => (v6_controls_periodic.1 j).1) (fun j => (v6_controls_periodic.1 j).2)
  have p2 := periodic_eigen v6M2 v6k2 2 (by decide)
    (fun j => (v6_controls_periodic.2 j).1) (fun j => (v6_controls_periodic.2 j).2)
  have hne : cycleMult v6M1 v6k1 2 ≠ cycleMult v6M2 v6k2 2 := by rw [m1, m2]; norm_num
  refine ⟨?_, ?_, ?_, ?_, by rw [s1, s2], hne, ?_⟩
  · unfold harmonicMean; norm_num
  · unfold harmonicMean; norm_num
  · intro i hi
    have h := p1.1 i (by simpa [v6M1] using hi)
    simpa [m1, v6M1] using h
  · intro i hi
    have h := p2.1 i (by simpa [v6M2] using hi)
    simpa [m2, v6M2] using h
  · intro h
    have a := cycleNe_spec (L := cycleMult v6M1 v6k1 2) (by rw [m1]; norm_num) (T := 5)
      (by norm_num)
    have b := cycleNe_spec (L := cycleMult v6M2 v6k2 2) (by rw [m2]; norm_num) (T := 5)
      (by norm_num)
    rw [h] at a
    exact hne (a.symm.trans b)

noncomputable def poisOp (r : ℝ) (N : ℕ) (f : ℕ → ℝ) (i : ℕ) : ℝ :=
  ∑' k : ℕ, Real.exp (-r) * (r ^ k / (k.factorial : ℝ)) * moranIter N k f i

theorem pois_eig (r : ℝ) (N : ℕ) (f : ℕ → ℝ) (c : ℝ) (hf : ∀ j ≤ N, f j = c * Hfun N j) :
    ∀ i ≤ N, poisOp r N f i = Real.exp (-(2 * r / (N : ℝ) ^ 2)) * c * Hfun N i := by
  intro i hi
  have hg := good_iterate (moranOp_good N)
  have step : ∀ k : ℕ, moranIter N k f i = c * ((1 - 2 / (N : ℝ) ^ 2) ^ k * Hfun N i) := by
    intro k
    have h1 : moranIter N k f i = moranIter N k (fun j => c * Hfun N j) i :=
      (hg k).congr hf i hi
    have h2 := (hg k).smul c (Hfun N) i hi
    have h3 := iter_eig (moranOp_good N) (Hfun N) _ (moranOp_Hfun N) k i hi
    unfold moranIter at h1 h2 h3 ⊢
    rw [h1, h2, h3]
  unfold poisOp
  simp_rw [step]
  have hs : ∑' k : ℕ, Real.exp (-r) * (r ^ k / (k.factorial : ℝ)) *
      (c * ((1 - 2 / (N : ℝ) ^ 2) ^ k * Hfun N i)) =
      (Real.exp (-r) * c * Hfun N i) *
        ∑' k : ℕ, (r * (1 - 2 / (N : ℝ) ^ 2)) ^ k / (k.factorial : ℝ) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun k => ?_
    rw [mul_pow]; ring
  have hx : ∀ x : ℝ, ∑' k : ℕ, x ^ k / (k.factorial : ℝ) = Real.exp x := fun x => by
    rw [Real.exp_eq_exp_ℝ, congrFun NormedSpace.exp_eq_tsum_div x]
  rw [hs, hx]
  have : Real.exp (-r) * c * Hfun N i * Real.exp (r * (1 - 2 / (N : ℝ) ^ 2)) =
      Real.exp (-r + r * (1 - 2 / (N : ℝ) ^ 2)) * c * Hfun N i := by
    rw [Real.exp_add]; ring
  rw [this]
  congr 3
  ring

noncomputable def ctCycle (r : ℝ) (f : ℕ → ℝ) : ℕ → ℝ :=
  poisOp r 2 (birthOp 2 (poisOp r 3 (deathOp 3 f)))

theorem ctCycle_multiplier (r : ℝ) :
    ∀ i ≤ 2, ctCycle r (Hfun 2) i = ((2 / 3) * Real.exp (-(13 * r / 18))) * Hfun 2 i := by
  intro i hi
  have h4 : ∀ j ≤ 3, poisOp r 3 (deathOp 3 (Hfun 2)) j =
      (Real.exp (-(2 * r / (3 : ℝ) ^ 2)) * (3 / 4)) * Hfun 3 j := by
    intro j hj
    have := pois_eig r 3 (deathOp 3 (Hfun 2)) (3 / 4) death_three_Hfun j hj
    simpa using this
  have h3 : ∀ j ≤ 2, birthOp 2 (poisOp r 3 (deathOp 3 (Hfun 2))) j =
      (Real.exp (-(2 * r / (3 : ℝ) ^ 2)) * (3 / 4) * (8 / 9)) * Hfun 2 j :=
    birthOp_good.eig_comp (T' := fun f => poisOp r 3 (deathOp 3 f)) (f := Hfun 2) (g := Hfun 3)
      (h := Hfun 2) (a := Real.exp (-(2 * r / (3 : ℝ) ^ 2)) * (3 / 4)) (b := 8 / 9) h4
      birth_two_Hfun
  have h2 := pois_eig r 2 _ _ h3 i hi
  unfold ctCycle
  rw [h2]
  have : Real.exp (-(2 * r / ((2 : ℕ) : ℝ) ^ 2)) *
      (Real.exp (-(2 * r / (3 : ℝ) ^ 2)) * (3 / 4) * (8 / 9)) =
      (2 / 3) * Real.exp (-(13 * r / 18)) := by
    have e : -(2 * r / ((2 : ℕ) : ℝ) ^ 2) + -(2 * r / (3 : ℝ) ^ 2) = -(13 * r / 18) := by
      push_cast; ring
    rw [← e, Real.exp_add]; ring
  rw [this]

theorem ctCycle_rates_differ :
    (2 / 3) * Real.exp (-(13 * (1 : ℝ) / 18)) ≠ (2 / 3) * Real.exp (-(13 * (2 : ℝ) / 18)) := by
  intro h
  have h2 : Real.exp (-(13 * (1 : ℝ) / 18)) = Real.exp (-(13 * (2 : ℝ) / 18)) := by
    linarith
  have := Real.exp_injective h2
  norm_num at this

/-- Source: felsenstein_teg2019, sec. VI.8, pp. 273–274, eq. (VI-55)–(VI-57). -/
theorem harmonic_mean_not_determine_poissonized_moran_cycle :
    (∀ r : ℝ, ∀ i ≤ 2, ctCycle r (Hfun 2) i =
        ((2 / 3) * Real.exp (-(13 * r / 18))) * Hfun 2 i) ∧
    (2 / 3) * Real.exp (-(13 * (1 : ℝ) / 18)) ≠ (2 / 3) * Real.exp (-(13 * (2 : ℝ) / 18)) :=
  ⟨ctCycle_multiplier, ctCycle_rates_differ⟩

theorem corrected_moran_cycle_effective_size :
    (1 - 1 / cycleNe (7 / 27) 4) ^ 4 = (7 / 27 : ℝ) ∧
      cycleNe (7 / 27) 4 = 1 / (1 - (7 / 27 : ℝ) ^ (1 / (4 : ℝ))) :=
  ⟨cycleNe_spec (by norm_num) (by norm_num), by unfold cycleNe; norm_num⟩

theorem corrected_poissonized_moran_cycle_effective_size (r Ne : ℝ) (hr : 0 ≤ r) :
    (0 < Ne ∧ ∀ i ≤ 2, ctCycle r (Hfun 2) i = Real.exp (-(2 / Ne)) * Hfun 2 i) ↔
      Ne = 2 / (Real.log (3 / 2) + 13 * r / 18) := by
  have hden : 0 < Real.log (3 / 2) + 13 * r / 18 := by
    have hlog : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
    linarith
  have hmult : Real.exp (-(Real.log (3 / 2) + 13 * r / 18)) =
      (2 / 3) * Real.exp (-(13 * r / 18)) := by
    rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 3 / 2)]
    norm_num
  constructor
  · rintro ⟨hNe, hmatch⟩
    have h := (hmatch 1 (by decide)).symm.trans (ctCycle_multiplier r 1 (by decide))
    rw [← hmult] at h
    have hInterior : Hfun 2 1 = 1 / 4 := by norm_num [Hfun]
    rw [hInterior] at h
    have hexp : Real.exp (-(2 / Ne)) =
        Real.exp (-(Real.log (3 / 2) + 13 * r / 18)) := by linarith
    have hrate := Real.exp_injective hexp
    have hdiv : 2 / Ne = Real.log (3 / 2) + 13 * r / 18 := neg_injective hrate
    apply (eq_div_iff hden.ne').2
    linarith only [(div_eq_iff hNe.ne').1 hdiv]
  · rintro rfl
    refine ⟨div_pos (by norm_num) hden, ?_⟩
    intro i hi
    have hrate : 2 / (2 / (Real.log (3 / 2) + 13 * r / 18)) =
        Real.log (3 / 2) + 13 * r / 18 := by
      field_simp [hden.ne']
    rw [hrate, hmult]
    exact ctCycle_multiplier r i hi

end Rhone.MarkovChain.IsolatedDemes
