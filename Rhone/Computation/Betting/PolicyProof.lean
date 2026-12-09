/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Computation.Betting.StoppingProof
public import Rhone.Computation.Betting.MixtureProof

/-! # Exact transcript decisions refine anytime betting confidence sets -/

@[expose] public section
open MeasureTheory Finset
open scoped NNReal ENNReal
namespace Rhone.Computation.BettingTranscript

noncomputable def family {Ω : Type*} (stakes : List ℚ)
    (observations : ℕ → Ω → ℝ) (direction : ℚ) : ℝ → ℕ → Ω → ℝ :=
  fun mean => Betting.mixture (fun _ : Fin stakes.length => 1 / (stakes.length : ℝ))
    (fun i => Betting.wealth observations ((direction * stakes[i.val] : ℚ) : ℝ) mean)

theorem component_cast_path {Ω : Type*} (samples : List ℚ) (stake mean direction : ℚ)
    (observations : ℕ → Ω → ℝ) (ω : Ω)
    (hdata : ∀ i < samples.length, observations i ω = ((samples[i]?.getD 0 : ℚ) : ℝ)) :
    (((samples.map fun x => 1 + direction * stake * (x - mean)).prod : ℚ) : ℝ) =
      Betting.wealth observations (direction * stake : ℚ) mean samples.length ω := by
  rw [component_cast]
  unfold Betting.wealth
  apply Finset.prod_congr rfl
  intro i hi
  rw [hdata i (Finset.mem_range.mp hi)]

theorem mixture_cast_path {Ω : Type*} (stakes samples : List ℚ) (mean direction : ℚ)
    (observations : ℕ → Ω → ℝ) (ω : Ω)
    (hdata : ∀ i < samples.length, observations i ω = ((samples[i]?.getD 0 : ℚ) : ℝ)) :
    ((average (products stakes samples mean direction) : ℚ) : ℝ) =
      family stakes observations direction mean samples.length ω := by
  rw [average_cast]
  simp only [products, List.map_map, List.length_map]
  rw [← List.ofFn_getElem_eq_map stakes, List.sum_ofFn]
  unfold family Betting.mixture
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Function.comp_apply]
  rw [component_cast_path samples stakes[i.val] mean direction observations ω hdata]
  ring

theorem crossed_products {p : Parameters} {samples : List ℚ} {s : State}
    (heval : evaluate p samples = some s) (mean direction : ℚ)
    (hcross : crossed p s mean direction = true) :
    2 / p.alpha ≤ average (products p.stakes samples mean (if direction = 1 then 1 else -1)) := by
  have hex : ∃ probe ∈ s.probes, probe.mean = mean ∧
      2 / p.alpha ≤ average (if direction = 1 then probe.plus else probe.minus) := by
    simpa only [crossed, List.any_eq_true, Bool.and_eq_true, beq_iff_eq,
      decide_eq_true_eq] using hcross
  obtain ⟨probe, hprobe, hmean, hbound⟩ := hex
  rw [evaluate_products heval] at hprobe
  obtain ⟨m, _, rfl⟩ := List.mem_map.mp hprobe
  change m = mean at hmean
  subst m
  split <;> simp_all only [exactProbe, ite_true, ite_false]

theorem crossed_family {Ω : Type*} {p : Parameters} {samples : List ℚ} {s : State}
    (heval : evaluate p samples = some s) (mean direction : ℚ)
    (hcross : crossed p s mean direction = true)
    (observations : ℕ → Ω → ℝ) (ω : Ω)
    (hdata : ∀ i < samples.length, observations i ω = ((samples[i]?.getD 0 : ℚ) : ℝ)) :
    2 / (p.alpha : ℝ) ≤ family p.stakes observations (if direction = 1 then 1 else -1)
      mean samples.length ω := by
  have hq := crossed_products heval mean direction hcross
  have hr : ((2 / p.alpha : ℚ) : ℝ) ≤
      ((average (products p.stakes samples mean (if direction = 1 then 1 else -1)) : ℚ) : ℝ) := by
    exact_mod_cast hq
  rw [mixture_cast_path p.stakes samples mean _ observations ω hdata] at hr
  simpa only [Rat.cast_div, Rat.cast_ofNat] using hr

theorem family_plus_antitone {Ω : Type*} (stakes : List ℚ) (observations : ℕ → Ω → ℝ)
    (hs : ∀ stake ∈ stakes, 0 ≤ stake ∧ stake ≤ 1)
    (hx : ∀ n ω, 0 ≤ observations n ω ∧ observations n ω ≤ 1) (n : ℕ) (ω : Ω) :
    AntitoneOn (fun mean => family stakes observations 1 mean n ω) (Set.Icc 0 1) := by
  intro p hp q hq hpq
  have hstakes : ∀ i : Fin stakes.length,
      0 ≤ ((stakes[i.val] : ℚ) : ℝ) ∧ ((stakes[i.val] : ℚ) : ℝ) ≤ 1 := by
    intro i
    obtain ⟨hl, hu⟩ := hs stakes[i.val] (List.getElem_mem _)
    exact ⟨by exact_mod_cast hl, by exact_mod_cast hu⟩
  simpa only [family, one_mul] using
    Betting.plus_mixture_antitone (fun _ : Fin stakes.length => 1 / (stakes.length : ℝ))
      (fun i => ((stakes[i.val] : ℚ) : ℝ)) observations (fun _ => by positivity)
      hstakes hp hq hpq hx n ω

theorem family_minus_monotone {Ω : Type*} (stakes : List ℚ) (observations : ℕ → Ω → ℝ)
    (hs : ∀ stake ∈ stakes, 0 ≤ stake ∧ stake ≤ 1)
    (hx : ∀ n ω, 0 ≤ observations n ω ∧ observations n ω ≤ 1) (n : ℕ) (ω : Ω) :
    MonotoneOn (fun mean => family stakes observations (-1) mean n ω) (Set.Icc 0 1) := by
  intro p hp q hq hpq
  have hstakes : ∀ i : Fin stakes.length,
      -1 ≤ -((stakes[i.val] : ℚ) : ℝ) ∧ -((stakes[i.val] : ℚ) : ℝ) ≤ 0 := by
    intro i
    obtain ⟨hl, hu⟩ := hs stakes[i.val] (List.getElem_mem _)
    constructor
    · exact_mod_cast (show -1 ≤ -stakes[i.val] by linarith)
    · exact_mod_cast (show -stakes[i.val] ≤ 0 by linarith)
  simpa only [family, neg_one_mul, Rat.cast_neg] using
    Betting.minus_mixture_monotone (fun _ : Fin stakes.length => 1 / (stakes.length : ℝ))
      (fun i => -((stakes[i.val] : ℚ) : ℝ)) observations (fun _ => by positivity)
      hstakes hp hq hpq hx n ω

theorem acceptance_confidence {Ω : Type*} {p : Parameters} {samples : List ℚ} {s : State}
    (heval : evaluate p samples = some s)
    (hdecision : decision p s = .accept ∨ decision p s = .contradictory)
    (observations : ℕ → Ω → ℝ) (ω : Ω)
    (hdata : ∀ i < samples.length, observations i ω = ((samples[i]?.getD 0 : ℚ) : ℝ))
    (hx : ∀ n ω, 0 ≤ observations n ω ∧ observations n ω ≤ 1) :
    Betting.confidenceAt (family p.stakes observations 1) (family p.stakes observations (-1))
      (2 / (p.alpha : ℝ)) samples.length ω ⊆
      Set.Icc ((p.target - p.margin : ℚ) : ℝ) ((p.target + p.margin : ℚ) : ℝ) := by
  obtain ⟨_, _, ht0, ht1, hm0, _, _, _, hs, _⟩ :=
    parameters_sound (evaluate_exact heval).1
  have hstakes : ∀ stake ∈ p.stakes, 0 ≤ stake ∧ stake ≤ 1 := by
    intro stake hstake
    exact ⟨le_of_lt (hs stake hstake).1, (hs stake hstake).2⟩
  obtain ⟨hlow, hhigh⟩ := acceptance_conditions ((decision_accepts p s).mp hdecision)
  apply Betting.confidence_subset_band
  · intro k _
    exact family_plus_antitone p.stakes observations hstakes hx k ω
  · intro k _
    exact family_minus_monotone p.stakes observations hstakes hx k ω
  · by_cases hl : p.target - p.margin ≤ 0
    · exact Or.inl (by exact_mod_cast hl)
    · right
      refine ⟨⟨by exact_mod_cast (le_of_lt (lt_of_not_ge hl)), ?_⟩, samples.length, le_rfl, ?_⟩
      · exact_mod_cast (show p.target - p.margin ≤ 1 by linarith)
      · have hc := crossed_family heval (p.target - p.margin) 1 (hlow.resolve_left hl)
          observations ω hdata
        simpa only [↓reduceIte] using hc
  · by_cases hh : 1 ≤ p.target + p.margin
    · exact Or.inl (by exact_mod_cast hh)
    · right
      refine ⟨⟨?_, by exact_mod_cast (le_of_lt (lt_of_not_ge hh))⟩, samples.length, le_rfl, ?_⟩
      · exact_mod_cast (show 0 ≤ p.target + p.margin by linarith)
      · have hc := crossed_family heval (p.target + p.margin) (-1) (hhigh.resolve_left hh)
          observations ω hdata
        have hne : (-1 : ℚ) ≠ 1 := by norm_num
        simpa only [ite_eq_right hne] using hc

theorem rejection_confidence {Ω : Type*} {p : Parameters} {samples : List ℚ} {s : State}
    (heval : evaluate p samples = some s)
    (hdecision : decision p s = .reject ∨ decision p s = .contradictory)
    (observations : ℕ → Ω → ℝ) (ω : Ω)
    (hdata : ∀ i < samples.length, observations i ω = ((samples[i]?.getD 0 : ℚ) : ℝ))
    (hx : ∀ n ω, 0 ≤ observations n ω ∧ observations n ω ≤ 1) :
    Disjoint
      (Betting.confidenceAt (family p.stakes observations 1) (family p.stakes observations (-1))
        (2 / (p.alpha : ℝ)) samples.length ω)
      (Set.Icc ((p.target - p.margin : ℚ) : ℝ) ((p.target + p.margin : ℚ) : ℝ)) := by
  obtain ⟨_, _, ht0, ht1, hm0, _, _, _, hs, _⟩ :=
    parameters_sound (evaluate_exact heval).1
  have hstakes : ∀ stake ∈ p.stakes, 0 ≤ stake ∧ stake ≤ 1 := by
    intro stake hstake
    exact ⟨le_of_lt (hs stake hstake).1, (hs stake hstake).2⟩
  have hcross := rejection_conditions ((decision_rejects p s).mp hdecision)
  apply Betting.confidence_disjoint_band
  · intro k _
    exact family_plus_antitone p.stakes observations hstakes hx k ω
  · intro k _
    exact family_minus_monotone p.stakes observations hstakes hx k ω
  · rcases hcross with ⟨hhigh, hc⟩ | ⟨hlow, hc⟩
    · left
      refine ⟨⟨?_, by exact_mod_cast (le_of_lt hhigh)⟩, samples.length, le_rfl, ?_⟩
      · exact_mod_cast (show 0 ≤ p.target + p.margin by linarith)
      · have hb := crossed_family heval (p.target + p.margin) 1 hc observations ω hdata
        simpa only [↓reduceIte] using hb
    · right
      refine ⟨⟨by exact_mod_cast (le_of_lt hlow), ?_⟩, samples.length, le_rfl, ?_⟩
      · exact_mod_cast (show p.target - p.margin ≤ 1 by linarith)
      · have hb := crossed_family heval (p.target - p.margin) (-1) hc observations ω hdata
        have hne : (-1 : ℚ) ≠ 1 := by norm_num
        simpa only [ite_eq_right hne] using hb

theorem family_stake_bound (stakes : List ℚ)
    (hs : ∀ stake ∈ stakes, 0 ≤ stake ∧ stake ≤ 1)
    (direction : ℚ) (hd : |(direction : ℝ)| ≤ 1) (i : Fin stakes.length) :
    |((direction * stakes[i.val] : ℚ) : ℝ)| ≤ 1 := by
  obtain ⟨hl, hu⟩ := hs stakes[i.val] (List.getElem_mem _)
  have hunit : |((stakes[i.val] : ℚ) : ℝ)| ≤ 1 := by
    rw [abs_of_nonneg (by exact_mod_cast hl)]
    exact_mod_cast hu
  rw [Rat.cast_mul, abs_mul]
  exact (mul_le_mul hd hunit (abs_nonneg _) (by norm_num)).trans_eq (one_mul 1)

theorem family_martingale {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (filtration : Filtration ℕ ‹MeasurableSpace Ω›)
    (stakes : List ℚ) (hs : ∀ stake ∈ stakes, 0 ≤ stake ∧ stake ≤ 1)
    (observations : ℕ → Ω → ℝ)
    (hobs : ∀ n, StronglyMeasurable[filtration (n + 1)] (observations n))
    (direction : ℚ) (hd : |(direction : ℝ)| ≤ 1)
    {mean : ℝ} (hm : 0 ≤ mean ∧ mean ≤ 1)
    (hx : ∀ n ω, 0 ≤ observations n ω ∧ observations n ω ≤ 1)
    (hnull : ∀ n, μ[observations n | filtration n] =ᵐ[μ] fun _ => mean) :
    Martingale (family stakes observations direction mean) filtration μ := by
  apply Betting.mixture_martingale
  intro i
  exact Betting.wealth_martingale filtration observations hobs
    (family_stake_bound stakes hs direction hd i) hm hx hnull

theorem family_nonneg {Ω : Type*} (stakes : List ℚ)
    (hs : ∀ stake ∈ stakes, 0 ≤ stake ∧ stake ≤ 1)
    (observations : ℕ → Ω → ℝ) (direction : ℚ) (hd : |(direction : ℝ)| ≤ 1)
    {mean : ℝ} (hm : 0 ≤ mean ∧ mean ≤ 1)
    (hx : ∀ n ω, 0 ≤ observations n ω ∧ observations n ω ≤ 1) :
    0 ≤ family stakes observations direction mean := by
  apply Betting.mixture_nonneg
  · intro i
    positivity
  · intro i n ω
    exact (Betting.wealth_bounds observations (family_stake_bound stakes hs direction hd i)
      hm hx n ω).1

theorem family_init {Ω : Type*} (stakes : List ℚ) (hne : stakes ≠ [])
    (observations : ℕ → Ω → ℝ) (direction : ℚ) (mean : ℝ) (ω : Ω) :
    family stakes observations direction mean 0 ω = 1 := by
  apply Betting.mixture_init
  · have hlen : (stakes.length : ℝ) ≠ 0 := by
      exact_mod_cast (List.length_pos_iff_ne_nil.mpr hne).ne'
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  · intro i ω
    simp only [Betting.wealth, Finset.range_zero, Finset.prod_empty]

theorem family_confidence_error {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (filtration : Filtration ℕ ‹MeasurableSpace Ω›)
    (stakes : List ℚ) (hne : stakes ≠ [])
    (hs : ∀ stake ∈ stakes, 0 ≤ stake ∧ stake ≤ 1)
    (observations : ℕ → Ω → ℝ)
    (hobs : ∀ n, StronglyMeasurable[filtration (n + 1)] (observations n))
    {mean : ℝ} (hm : 0 ≤ mean ∧ mean ≤ 1)
    (hx : ∀ n ω, 0 ≤ observations n ω ∧ observations n ω ≤ 1)
    (hnull : ∀ n, μ[observations n | filtration n] =ᵐ[μ] fun _ => mean)
    (alpha : ℝ≥0) (ha : 0 < alpha) :
    μ {ω | ∃ n, mean ∉ Betting.confidenceAt (family stakes observations 1)
      (family stakes observations (-1)) (2 / alpha : ℝ≥0) n ω} ≤ alpha := by
  apply Betting.confidence_error_alpha
  · exact hm
  · exact family_martingale filtration stakes hs observations hobs 1 (by norm_num) hm hx hnull
  · exact family_martingale filtration stakes hs observations hobs (-1) (by norm_num) hm hx hnull
  · exact family_nonneg stakes hs observations 1 (by norm_num) hm hx
  · exact family_nonneg stakes hs observations (-1) (by norm_num) hm hx
  · exact family_init stakes hne observations 1 mean
  · exact family_init stakes hne observations (-1) mean
  · exact ha

def acceptedOnPrefix {Ω : Type*} (p : Parameters) (observations : ℕ → Ω → ℝ) : Set Ω :=
  {ω | ∃ samples s, evaluate p samples = some s ∧
    (decision p s = .accept ∨ decision p s = .contradictory) ∧
    ∀ i < samples.length, observations i ω = ((samples[i]?.getD 0 : ℚ) : ℝ)}

def rejectedOnPrefix {Ω : Type*} (p : Parameters) (observations : ℕ → Ω → ℝ) : Set Ω :=
  {ω | ∃ samples s, evaluate p samples = some s ∧
    (decision p s = .reject ∨ decision p s = .contradictory) ∧
    ∀ i < samples.length, observations i ω = ((samples[i]?.getD 0 : ℚ) : ℝ)}

theorem acceptance_error_subset {Ω : Type*} (p : Parameters) (observations : ℕ → Ω → ℝ)
    {mean : ℝ} (houtside : mean ∉ Set.Icc ((p.target - p.margin : ℚ) : ℝ)
      ((p.target + p.margin : ℚ) : ℝ))
    (hx : ∀ n ω, 0 ≤ observations n ω ∧ observations n ω ≤ 1) :
    acceptedOnPrefix p observations ⊆
      {ω | ∃ n, mean ∉ Betting.confidenceAt (family p.stakes observations 1)
        (family p.stakes observations (-1)) (2 / (p.alpha : ℝ)) n ω} := by
  rintro ω ⟨samples, s, heval, hd, hdata⟩
  refine ⟨samples.length, ?_⟩
  intro hmean
  exact houtside (acceptance_confidence heval hd observations ω hdata hx hmean)

theorem rejection_error_subset {Ω : Type*} (p : Parameters) (observations : ℕ → Ω → ℝ)
    {mean : ℝ} (hinside : mean ∈ Set.Icc ((p.target - p.margin : ℚ) : ℝ)
      ((p.target + p.margin : ℚ) : ℝ))
    (hx : ∀ n ω, 0 ≤ observations n ω ∧ observations n ω ≤ 1) :
    rejectedOnPrefix p observations ⊆
      {ω | ∃ n, mean ∉ Betting.confidenceAt (family p.stakes observations 1)
        (family p.stakes observations (-1)) (2 / (p.alpha : ℝ)) n ω} := by
  rintro ω ⟨samples, s, heval, hd, hdata⟩
  refine ⟨samples.length, ?_⟩
  intro hmean
  exact Set.disjoint_left.mp (rejection_confidence heval hd observations ω hdata hx) hmean hinside

theorem false_acceptance_probability {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (filtration : Filtration ℕ ‹MeasurableSpace Ω›)
    (p : Parameters) (hp : validParameters p = true)
    (observations : ℕ → Ω → ℝ)
    (hobs : ∀ n, StronglyMeasurable[filtration (n + 1)] (observations n))
    {mean : ℝ} (hm : 0 ≤ mean ∧ mean ≤ 1)
    (houtside : mean ∉ Set.Icc ((p.target - p.margin : ℚ) : ℝ)
      ((p.target + p.margin : ℚ) : ℝ))
    (hx : ∀ n ω, 0 ≤ observations n ω ∧ observations n ω ≤ 1)
    (hnull : ∀ n, μ[observations n | filtration n] =ᵐ[μ] fun _ => mean)
    (alpha : ℝ≥0) (ha : 0 < alpha) (halpha : (p.alpha : ℝ) = alpha) :
    μ (acceptedOnPrefix p observations) ≤ alpha := by
  obtain ⟨_, _, _, _, _, _, hne, _, hs, _⟩ := parameters_sound hp
  have hstakes : ∀ stake ∈ p.stakes, 0 ≤ stake ∧ stake ≤ 1 :=
    fun stake hstake => ⟨le_of_lt (hs stake hstake).1, (hs stake hstake).2⟩
  apply (measure_mono (acceptance_error_subset p observations houtside hx)).trans
  have hb := family_confidence_error filtration p.stakes hne hstakes observations hobs
    hm hx hnull alpha ha
  simpa only [NNReal.coe_div, NNReal.coe_ofNat, ← halpha] using hb

theorem false_rejection_probability {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (filtration : Filtration ℕ ‹MeasurableSpace Ω›)
    (p : Parameters) (hp : validParameters p = true)
    (observations : ℕ → Ω → ℝ)
    (hobs : ∀ n, StronglyMeasurable[filtration (n + 1)] (observations n))
    {mean : ℝ} (hm : 0 ≤ mean ∧ mean ≤ 1)
    (hinside : mean ∈ Set.Icc ((p.target - p.margin : ℚ) : ℝ)
      ((p.target + p.margin : ℚ) : ℝ))
    (hx : ∀ n ω, 0 ≤ observations n ω ∧ observations n ω ≤ 1)
    (hnull : ∀ n, μ[observations n | filtration n] =ᵐ[μ] fun _ => mean)
    (alpha : ℝ≥0) (ha : 0 < alpha) (halpha : (p.alpha : ℝ) = alpha) :
    μ (rejectedOnPrefix p observations) ≤ alpha := by
  obtain ⟨_, _, _, _, _, _, hne, _, hs, _⟩ := parameters_sound hp
  have hstakes : ∀ stake ∈ p.stakes, 0 ≤ stake ∧ stake ≤ 1 :=
    fun stake hstake => ⟨le_of_lt (hs stake hstake).1, (hs stake hstake).2⟩
  apply (measure_mono (rejection_error_subset p observations hinside hx)).trans
  have hb := family_confidence_error filtration p.stakes hne hstakes observations hobs
    hm hx hnull alpha ha
  simpa only [NNReal.coe_div, NNReal.coe_ofNat, ← halpha] using hb

end Rhone.Computation.BettingTranscript
