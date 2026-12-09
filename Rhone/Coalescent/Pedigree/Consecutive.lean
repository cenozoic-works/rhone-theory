/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.Pedigree.AlmostSure
public import Mathlib.Analysis.PSeries
public import Mathlib.Probability.BorelCantelli
public import Mathlib.Probability.Independence.InfinitePi

/-! # A first-generation obstruction to consecutive-size quenched convergence -/

@[expose] public section

namespace Rhone.Coalescent.PedigreeConditioning

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

section FirstLayer

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Source: diamantidis_fan_birkner_wakeley2024, eq. (16). -/
theorem pedigreePairSurvival_one (G : ℕ → PedigreeLayer I) (start : ℕ) (x : GenePair I) :
    pedigreePairSurvival G start 1 x =
      if x.1 = x.2 then 0 else if G start x.1 = G start x.2 then 1 / 2 else 1 := by
  simp only [pedigreePairSurvival_eq_segregationAverage, segregationAverage]
  rw [← mendelPairChain_expect_eq_coinAverage, mendelPairChain_expect_survives]

/-- Source: diamantidis_fan_birkner_wakeley2024, eq. (16). -/
theorem pedigreePairSurvival_le_half_of_same_first_parent
    (G : ℕ → PedigreeLayer I) (start t : ℕ) (ht : 1 ≤ t)
    (x : GenePair I) (hx : x.1 ≠ x.2) (hParent : G start x.1 = G start x.2) :
    pedigreePairSurvival G start t x ≤ 1 / 2 := by
  calc
    _ ≤ pedigreePairSurvival G start 1 x := pedigreePairSurvival_antitone G start x ht
    _ = _ := by simp [pedigreePairSurvival_one, hx, hParent]

variable [Nonempty I] [MeasurableSpace I] [DiscreteMeasurableSpace I]

theorem uniformPedigreeLayer_real_same_parent (x : GenePair I) (hx : x.1 ≠ x.2) :
    (PMF.uniformOfFintype (PedigreeLayer I)).toMeasure.real {P | P x.1 = P x.2} =
      1 / (Fintype.card I : ℝ) := by
  classical
  rw [uniformProbability_real_eq_uniformAverage]
  calc
    _ = uniformAverage (fun P : PedigreeLayer I => if P x.1 = P x.2 then (1 : ℝ) else 0) := by
      apply congrArg uniformAverage
      funext P
      by_cases hp : P x.1 = P x.2 <;> simp [hp]
    _ = _ := by
      rw [uniformAverage_eval_pair hx.symm (fun a b : I => if a = b then (1 : ℝ) else 0)]
      simp [uniformAverage]

end FirstLayer

section IndependentFirstLayers

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
  (I : ℕ → Type*) [∀ n, Fintype (I n)] [∀ n, Nonempty (I n)] [∀ n, DecidableEq (I n)]
  [∀ n, MeasurableSpace (I n)] [∀ n, DiscreteMeasurableSpace (I n)]
  (G : (n : ℕ) → Ω → ℕ → PedigreeLayer (I n))
  (hG : ∀ n, Measurable (fun ω => G n ω 0))
  (hUniform : ∀ n, μ.map (fun ω => G n ω 0) =
    (PMF.uniformOfFintype (PedigreeLayer (I n))).toMeasure)
  (hIndep : iIndepFun (fun n ω => G n ω 0) μ)
  (x : (n : ℕ) → GenePair (I n)) (hx : ∀ n, (x n).1 ≠ (x n).2)

include hG hUniform hIndep hx in
theorem ae_frequently_same_first_parent_of_not_summable
    (hDiverge : ¬ Summable (fun n => 1 / (Fintype.card (I n) : ℝ))) :
    ∀ᵐ ω ∂μ, ∃ᶠ n in atTop, G n ω 0 (x n).1 = G n ω 0 (x n).2 := by
  let s (n : ℕ) : Set (PedigreeLayer (I n)) := {P | P (x n).1 = P (x n).2}
  let B (n : ℕ) : Set Ω := (fun ω => G n ω 0) ⁻¹' (s n)
  have hMeas (n : ℕ) : MeasurableSet (B n) := (hG n) MeasurableSet.of_discrete
  have hI : iIndepSet B μ := (iIndepSet_iff_meas_biInter hMeas).2 fun J =>
    hIndep.measure_inter_preimage_eq_mul J (sets := s) (fun _ _ => MeasurableSet.of_discrete)
  have hProb (n : ℕ) : (μ (B n)).toReal = 1 / (Fintype.card (I n) : ℝ) := by
    change μ.real ((fun ω => G n ω 0) ⁻¹' (s n)) = _
    rw [← map_measureReal_apply (hG n) MeasurableSet.of_discrete, hUniform n]
    exact uniformPedigreeLayer_real_same_parent (x n) (hx n)
  have hSum : (∑' n, μ (B n)) = ∞ := by
    by_contra! ht
    exact hDiverge ((ENNReal.summable_toReal ht).congr hProb)
  have hL : ∀ᵐ ω ∂μ, ω ∈ limsup B atTop :=
    (ae_mem_iff_measure_eq (MeasurableSet.measurableSet_limsup hMeas).nullMeasurableSet).2 (by
      rw [measure_univ]
      exact measure_limsup_eq_one hMeas hI hSum)
  filter_upwards [hL] with ω hω
  exact mem_limsup_iff_frequently_mem.mp hω

include hG hUniform hIndep hx in
theorem ae_frequently_pedigreePairSurvival_le_half_of_not_summable
    (hDiverge : ¬ Summable (fun n => 1 / (Fintype.card (I n) : ℝ))) :
    ∀ᵐ ω ∂μ, ∃ᶠ n in atTop, ∀ t : ℕ, 1 ≤ t → pedigreePairSurvival (G n ω) 0 t (x n) ≤ 1 / 2 := by
  filter_upwards [ae_frequently_same_first_parent_of_not_summable μ I G hG hUniform hIndep x hx
    hDiverge] with ω hω
  exact hω.mono fun n hp t ht => pedigreePairSurvival_le_half_of_same_first_parent
    (G n ω) 0 t ht (x n) (hx n) hp

include hG hUniform hIndep hx in
theorem ae_frequently_pedigreePairSurvival_compact_deviation_ge_quarter
    (hDiverge : ¬ Summable (fun n => 1 / (Fintype.card (I n) : ℝ)))
    (hN : ∀ n, 2 ≤ Fintype.card (I n))
    (hGrow : Tendsto (fun n => (Fintype.card (I n) : ℝ)) atTop atTop) :
    ∀ᵐ ω ∂μ, ∀ S > (0 : ℝ), ∃ᶠ n in atTop,
      ∃ s ∈ Set.Icc 0 S, (1 / 4 : ℝ) ≤
        |pedigreePairSurvival (G n ω) 0 ⌊s * (Fintype.card (I n) : ℝ)⌋₊ (x n) -
          Real.exp (-s / 2)| := by
  filter_upwards [ae_frequently_pedigreePairSurvival_le_half_of_not_summable μ I G hG hUniform
    hIndep x hx hDiverge] with ω hω S hS
  have hEventually : ∀ᶠ n in atTop, 1 / S ≤ (Fintype.card (I n) : ℝ) :=
    hGrow.eventually_ge_atTop _
  refine (hω.and_eventually hEventually).mono fun n hn => ?_
  let M : ℝ := Fintype.card (I n)
  have hM₂ : 2 ≤ M := by dsimp [M]; exact_mod_cast hN n
  have hM : 0 < M := by linarith
  let s : ℝ := 1 / M
  have hsS : s ≤ S := (div_le_iff₀ hM).mpr
    ((div_le_iff₀ hS).mp hn.2 |>.trans_eq (mul_comm _ _))
  have hs : s ≤ 1 / 2 := by
    apply div_le_div_of_nonneg_left zero_le_one (by norm_num) hM₂
  refine ⟨s, ⟨by positivity, hsS⟩, ?_⟩
  have ht : ⌊s * M⌋₊ = 1 := by
    rw [show s * M = 1 from div_mul_cancel₀ 1 hM.ne']
    norm_num
  change 1 / 4 ≤ |pedigreePairSurvival (G n ω) 0 ⌊s * M⌋₊ (x n) - Real.exp (-s / 2)|
  rw [ht]
  have hf := hn.1 1 le_rfl
  have hexp := Real.one_sub_le_exp_neg (s / 2)
  rw [← neg_div] at hexp
  rw [abs_of_nonpos (by linarith)]
  linarith

end IndependentFirstLayers

theorem ae_not_tendsto_pedigreePairSurvival_consecutive_at_one
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (G : (n : ℕ) → Ω → ℕ → PedigreeLayer (Fin (n + 2)))
    (hG : ∀ n, Measurable (fun ω => G n ω 0))
    (hUniform : ∀ n, μ.map (fun ω => G n ω 0) =
      (PMF.uniformOfFintype (PedigreeLayer (Fin (n + 2)))).toMeasure)
    (hIndep : iIndepFun (fun n ω => G n ω 0) μ)
    (x : (n : ℕ) → GenePair (Fin (n + 2))) (hx : ∀ n, (x n).1 ≠ (x n).2) :
    ∀ᵐ ω ∂μ, ¬ Tendsto (fun n => pedigreePairSurvival (G n ω) 0 (n + 2) (x n))
      atTop (nhds (Real.exp (-(1 / 2 : ℝ)))) := by
  have hDiverge : ¬ Summable (fun n : ℕ => 1 / ((n + 2 : ℕ) : ℝ)) := by
    intro h
    exact Real.not_summable_one_div_natCast
      ((summable_nat_add_iff (f := fun n : ℕ => 1 / (n : ℝ)) 2).1 h)
  have hFrequently := ae_frequently_pedigreePairSurvival_le_half_of_not_summable μ
    (fun n => Fin (n + 2)) G hG hUniform hIndep x hx
    (by simpa only [Fintype.card_fin] using hDiverge)
  filter_upwards [hFrequently] with ω hω
  intro h
  have hhalf : (1 / 2 : ℝ) < Real.exp (-(1 / 2 : ℝ)) := by
    linarith [Real.one_sub_lt_exp_neg (show (1 / 2 : ℝ) ≠ 0 by norm_num)]
  have hLarge : ∀ᶠ n in atTop, (1 / 2 : ℝ) < pedigreePairSurvival (G n ω) 0 (n + 2) (x n) :=
    h.eventually_const_lt hhalf
  exact frequently_false _ ((hω.and_eventually hLarge).mono fun n hn =>
    (not_lt_of_ge (hn.1 (n + 2) (by omega))) hn.2)

abbrev ConsecutivePedigrees := (n : ℕ) → ℕ → PedigreeLayer (Fin (n + 2))

noncomputable def independentConsecutivePedigreeLaw : Measure ConsecutivePedigrees :=
  Measure.infinitePi fun n : ℕ => Measure.infinitePi fun _ : ℕ =>
    (PMF.uniformOfFintype (PedigreeLayer (Fin (n + 2)))).toMeasure

noncomputable instance : IsProbabilityMeasure independentConsecutivePedigreeLaw :=
  inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi _))

theorem ae_independentConsecutivePedigreeLaw_not_tendsto_at_one
    (x : (n : ℕ) → GenePair (Fin (n + 2))) (hx : ∀ n, (x n).1 ≠ (x n).2) :
    ∀ᵐ ω ∂independentConsecutivePedigreeLaw,
      ¬ Tendsto (fun n => pedigreePairSurvival (ω n) 0 (n + 2) (x n))
        atTop (nhds (Real.exp (-(1 / 2 : ℝ)))) := by
  apply ae_not_tendsto_pedigreePairSurvival_consecutive_at_one independentConsecutivePedigreeLaw
    (fun n (ω : ConsecutivePedigrees) => ω n) _ _ _ x hx
  · exact fun n => (measurable_pi_apply 0).comp (measurable_pi_apply n)
  · intro n
    let ν (i : ℕ) := (PMF.uniformOfFintype (PedigreeLayer (Fin (i + 2)))).toMeasure
    let P (i : ℕ) := Measure.infinitePi (fun _ : ℕ => ν i)
    change (Measure.infinitePi P).map ((fun p : ℕ → PedigreeLayer (Fin (n + 2)) => p 0) ∘
      (fun ω : ConsecutivePedigrees => ω n)) = ν n
    rw [← Measure.map_map (measurable_pi_apply 0) (measurable_pi_apply n),
      Measure.infinitePi_map_eval, show P n = _ from rfl, Measure.infinitePi_map_eval]
  · exact iIndepFun_infinitePi
      (P := fun n : ℕ => Measure.infinitePi (fun _ : ℕ =>
        (PMF.uniformOfFintype (PedigreeLayer (Fin (n + 2)))).toMeasure))
      (X := fun _ p => p 0) fun _ => measurable_pi_apply 0

end Rhone.Coalescent.PedigreeConditioning
