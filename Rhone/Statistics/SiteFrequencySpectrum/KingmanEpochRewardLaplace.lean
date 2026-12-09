/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Statistics.SiteFrequencySpectrum.KingmanEpochDiversity
public import Rhone.Statistics.SegregatingGeneratingFunction
public import Rhone.Statistics.TajimaDNumerator
public import Rhone.Probability.PoissonDenominatorSizeBias

/-! # Tilted embedded-epoch rewards in the marked Kingman law -/

@[expose] public section

namespace Rhone.Statistics

open MeasureTheory ProbabilityTheory Finset Coalescent MarkovChain Rhone.Probability
open scoped NNReal ENNReal

noncomputable section

private abbrev Partition (n : ℕ) := Finpartition (Finset.univ : Finset (Fin n))
private abbrev Marked (n : ℕ) := KingmanMutationHistory n × (KingmanMutationBranch n → ℕ)
private noncomputable abbrev jump (n : ℕ) := (partitionChain (Fin n)).jumpChain
private noncomputable abbrev path (n : ℕ) := (jump n).pathLaw (⊥ : Partition n)
private def epochRate (n : ℕ) (i : Fin (n - 1)) : ℝ := (coalRate (n - i.val) : ℝ)

private def markRate {n : ℕ} (θ : ℝ≥0) (i : Fin (n - 1)) : ℝ :=
  (θ : ℝ) / ((n : ℝ) - 1 - (i : ℕ))

private theorem markRate_nonneg {n : ℕ} (θ : ℝ≥0) (i : Fin (n - 1)) : 0 ≤ markRate θ i := by
  have hi := i.isLt
  have hlt : (i.val : ℝ) + 1 < n := by exact_mod_cast (by omega : i.val + 1 < n)
  exact div_nonneg θ.2 (by linarith)

private theorem reward_clock (n : ℕ) {c : Partition n → ℝ} :
    ∀ᵐ h ∂(partitionChain (Fin n)).jumpHoldLaw ⊥,
      kingmanFiniteReward n c h =
        ∑ i : Fin (n - 1), c (h.1 i.val) / epochRate n i * max 0 (h.2 i.val) := by
  have hcount := Measure.quasiMeasurePreserving_fst
    (ν := clockLaw) |>.ae (partition_path_countdown_general n)
  change ∀ᵐ h ∂(path n).prod clockLaw, _ at hcount ⊢
  filter_upwards [hcount] with h hh
  unfold kingmanFiniteReward
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi := i.isLt
  have hc : (h.1 i.val).parts.card = n - i.val := by rw [hh]; omega
  have hnot : h.1 i.val ∉ coalescedPartitions (Fin n) := by
    rw [mem_coalescedPartitions, hc]
    omega
  simp only [ite_eq_right hnot, RateChain.holdTime, partitionChain_rate, hc]
  have hr : 0 < epochRate n i := by
    change (0 : ℝ) < (coalRate (n - i.val) : ℝ)
    exact_mod_cast coalRate_pos (by omega : 2 ≤ n - i.val)
  change c (h.1 i.val) * max 0 (h.2 i.val / epochRate n i) = _
  rcases le_total 0 (h.2 i.val) with he | he
  · rw [max_eq_right he, max_eq_right (div_nonneg he hr.le)]
    ring
  · rw [max_eq_left he, max_eq_left (div_nonpos_of_nonpos_of_nonneg he hr.le)]
    ring

private noncomputable def clockMass (n : ℕ) (θ : ℝ≥0) : ℝ :=
  ∏ i : Fin (n - 1), 1 / (1 + markRate θ i)

private noncomputable def clockDiscount (n : ℕ) (θ : ℝ≥0) (e : ℕ → ℝ) : ℝ :=
  Real.exp (-(∑ i : Fin (n - 1), markRate θ i * max 0 (e i.val)))

private theorem integral_clockDiscount_mul (n : ℕ) (θ : ℝ≥0) (i : Fin (n - 1)) :
    (∫ e, clockDiscount n θ e * max 0 (e i.val) ∂clockLaw) =
      clockMass n θ / (1 + markRate θ i) := by
  let f (j : Fin (n - 1)) (t : ℝ) : ℝ :=
    (max 0 t) ^ (if j = i then (1 : ℕ) else 0) *
      Real.exp (-(markRate θ j * max 0 t))
  have hf (j : Fin (n - 1)) : Measurable (f j) := by unfold f; fun_prop
  have hprod (e : ℕ → ℝ) : clockDiscount n θ e * max 0 (e i.val) =
      ∏ j : Fin (n - 1), f j (e j.val) := by
    unfold clockDiscount f
    rw [prod_mul_distrib, ← Real.exp_sum, ← Finset.sum_neg_distrib, mul_comm]
    congr 1
    simp
  simp_rw [hprod]
  have hind : iIndepFun (fun (j : Fin (n - 1)) (e : ℕ → ℝ) => e j.val) clockLaw :=
    (iIndepFun_infinitePi (P := fun _ : ℕ => expMeasure 1) (X := fun _ => id)
      (fun _ => measurable_id)).precomp Fin.val_injective
  have hh := hind.integral_prod_comp (𝕜 := ℝ) (f := f)
    (fun j => (measurable_pi_apply j.val).aemeasurable)
    (fun j => (hf j).aestronglyMeasurable)
  simp only [Finset.prod_apply, Function.comp_apply] at hh
  rw [hh]
  let p (j : Fin (n - 1)) : ℝ := 1 / (1 + markRate θ j)
  have hfac (j : Fin (n - 1)) :
      (∫ e : ℕ → ℝ, f j (e j.val) ∂clockLaw) = Function.update p i (p i * p i) j := by
    rw [integral_clockLaw_eval j.val (hf j)]
    unfold f
    rw [integral_pow_mul_exp_expMeasure_one (markRate_nonneg θ j)]
    by_cases hij : j = i
    · subst j
      simp [p, pow_two]
    · simp [p, hij, Function.update_of_ne]
  rw [Finset.prod_congr rfl (fun j _ => hfac j), Finset.prod_update_of_mem (mem_univ i)]
  change (p i * p i) * ∏ j ∈ univ \ {i}, p j = (∏ j, p j) / (1 + markRate θ i)
  rw [show (univ : Finset (Fin (n - 1))) \ {i} = univ.erase i by ext j; simp, div_eq_mul_inv,
    ← Finset.mul_prod_erase univ p (mem_univ i)]
  unfold p
  ring

private theorem integrable_clockDiscount_mul (n : ℕ) (θ : ℝ≥0) (i : Fin (n - 1)) :
    Integrable (fun e => clockDiscount n θ e * max 0 (e i.val)) clockLaw := by
  have hbase : Integrable (fun e : ℕ → ℝ => max 0 (e i.val)) clockLaw := by
    apply (lintegral_ofReal_ne_top_iff_integrable
      (by fun_prop : Measurable (fun e : ℕ → ℝ => max 0 (e i.val))).aestronglyMeasurable
      (ae_of_all _ fun e => le_max_left 0 (e i.val))).mp
    simp_rw [show ∀ x : ℝ, ENNReal.ofReal (max 0 x) = ENNReal.ofReal x by
      intro x; simp [ENNReal.ofReal_max], lintegral_ofReal_clockLaw]
    exact ENNReal.one_ne_top
  have hsum (e : ℕ → ℝ) :
      0 ≤ ∑ j : Fin (n - 1), markRate θ j * max 0 (e j.val) :=
    Finset.sum_nonneg fun j _ => mul_nonneg (markRate_nonneg θ j) (le_max_left _ _)
  have hm : Measurable (fun e => clockDiscount n θ e * max 0 (e i.val)) := by
    unfold clockDiscount
    fun_prop
  refine Integrable.mono' hbase hm.aestronglyMeasurable ?_
  refine ae_of_all _ fun e => ?_
  unfold clockDiscount
  rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (le_max_left _ _))]
  exact mul_le_of_le_one_left (le_max_left _ _)
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hsum e)))

private theorem exposure_clock (n : ℕ) (θ : ℝ≥0) :
    ∀ᵐ h ∂(partitionChain (Fin n)).jumpHoldLaw ⊥,
      (θ : ℝ) / 2 * kingmanFiniteReward n (fun π => (π.parts.card : ℝ)) h =
        ∑ i : Fin (n - 1), markRate θ i * max 0 (h.2 i.val) := by
  filter_upwards [kingmanFiniteLength_ae_eq_clock_sum n] with h hh
  rw [hh, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  unfold markRate
  ring

private theorem discountedRewardIntegral (n : ℕ) (θ : ℝ≥0) (c : Partition n → ℝ) :
    (∫ h, Real.exp (-((θ : ℝ) / 2 *
        kingmanFiniteReward n (fun π => (π.parts.card : ℝ)) h)) *
      ((θ : ℝ) / 2 * kingmanFiniteReward n c h)
      ∂(partitionChain (Fin n)).jumpHoldLaw ⊥) =
    clockMass n θ * ∑ i : Fin (n - 1),
      ((θ : ℝ) / 2 * ((∫ ω, c (ω i.val) ∂(path n)) / epochRate n i)) /
        (1 + markRate θ i) := by
  have heq : ∀ᵐ h ∂(partitionChain (Fin n)).jumpHoldLaw ⊥,
      Real.exp (-((θ : ℝ) / 2 *
        kingmanFiniteReward n (fun π => (π.parts.card : ℝ)) h)) *
        ((θ : ℝ) / 2 * kingmanFiniteReward n c h) =
      ∑ i : Fin (n - 1),
        ((θ : ℝ) / 2 * (c (h.1 i.val) / epochRate n i)) *
          (clockDiscount n θ h.2 * max 0 (h.2 i.val)) := by
    filter_upwards [exposure_clock n θ, reward_clock n (c := c)] with h hl hr
    rw [hl, hr, ← clockDiscount, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [integral_congr_ae heq, RateChain.jumpHoldLaw]
  let g (i : Fin (n - 1)) (ω : ℕ → Partition n) := (θ : ℝ) / 2 * (c (ω i.val) / epochRate n i)
  have hg (i : Fin (n - 1)) : Integrable (g i) (path n) :=
    (((jump n).integrable_eval c i.val ⊥).div_const _).const_mul _
  rw [integral_finsetSum _ (fun i _ => (hg i).mul_prod (integrable_clockDiscount_mul n θ i)),
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_prod_mul (μ := path n) (ν := clockLaw) (g i)
    (fun e => clockDiscount n θ e * max 0 (e i.val)), integral_clockDiscount_mul]
  unfold g
  simp_rw [integral_const_mul, integral_div]
  ring

private abbrev length (n : ℕ) :=
  kingmanFiniteReward n (fun π => (π.parts.card : ℝ))

private def centeredReward (n : ℕ) (π : Partition n) : ℝ :=
  kingmanDiversityReward n π - (π.parts.card : ℝ) / (tajimaA1 n : ℝ)

private theorem centeredReward_finite (n : ℕ) (h : KingmanMutationHistory n) :
    kingmanFiniteReward n (centeredReward n) h =
      kingmanFiniteReward n (kingmanDiversityReward n) h -
        length n h / (tajimaA1 n : ℝ) := by
  simp only [kingmanFiniteReward, centeredReward, length]
  rw [Finset.sum_div, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  split <;> ring

private theorem marked_numerator_clock_tilt {n : ℕ} (hn : 2 ≤ n) (θ : ℝ≥0)
    {z : ℝ} (hz : z ∈ Set.Icc 0 1) :
    (∫ x : Marked n, markedKingmanTajimaNumerator n x * z ^ (∑ b, x.2 b)
      ∂markedKingmanLaw n θ) =
    ∫ h, Real.exp (-((θ : ℝ) / 2 * (1 - z) * length n h)) *
      (z * ((θ : ℝ) / 2 * kingmanFiniteReward n (centeredReward n) h))
      ∂(partitionChain (Fin n)).jumpHoldLaw ⊥ := by
  have hb (k : ℕ) : ‖z ^ k‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (pow_nonneg hz.1 _)]
    exact pow_le_one₀ hz.1 hz.2
  have hm : Measurable (fun x : Marked n => z ^ (∑ b, x.2 b)) := by
    apply (Measurable.of_discrete (f := fun k : ℕ => z^k)).comp
    fun_prop
  have hi := (integrable_markedKingmanTajimaNumerator hn θ).mul_bdd
    hm.aestronglyMeasurable (ae_of_all _ fun x => hb (∑ b, x.2 b))
  rw [markedKingmanLaw, Measure.integral_compProd hi]
  apply integral_congr_ae
  refine ae_of_all _ fun h => ?_
  let r := kingmanBranchMutationRate n θ h
  let w (b : KingmanMutationBranch n) := kingmanBranchPairWeight n b.2 - 1 / (tajimaA1 n : ℝ)
  have hw (m : KingmanMutationBranch n → ℕ) :
      markedKingmanTajimaNumerator n (h, m) = ∑ b, w b * (m b : ℝ) := by
    unfold markedKingmanTajimaNumerator markedKingmanPi markedKingmanWatterson
      markedKingmanSegregating
    simp_rw [w, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
    ring
  simp_rw [hw]
  change (∫ m, (∑ b, w b * (m b : ℝ)) * z ^ (∑ b, m b)
      ∂Measure.pi (fun b => poissonMeasure (r b))) = _
  rw [pi_poisson_weighted_total_sizeBias r w (fun k => z ^ k) 1 hb]
  simp_rw [pow_succ, integral_mul_const, poisson_integral_pow, NNReal.coe_sum]
  have hcenter : (∑ b, w b * (r b : ℝ)) =
      (θ : ℝ) / 2 * kingmanFiniteReward n (centeredReward n) h := by
    simp_rw [w, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
    change _ - (1 / (tajimaA1 n : ℝ)) * (∑ b, (r b : ℝ)) = _
    rw [sum_kingmanBranchMutationRate, sum_kingmanBranchMutationRate_weight hn,
      centeredReward_finite]
    unfold length
    ring
  rw [hcenter, sum_kingmanBranchMutationRate]
  rw [show (θ : ℝ) / 2 * kingmanFiniteReward n (fun π => (π.parts.card : ℝ)) h * (1-z) =
    (θ : ℝ) / 2 * (1-z) * length n h by unfold length; ring]
  ring

/-- The mean centered site contribution from the epoch with k active lineages.
The diversity part averages over the k branches receiving marks at equal rates. -/
def kingmanEpochTajimaSiteContrast (n k : ℕ) : ℝ :=
  2 * ((k : ℝ) - 1) * ((n : ℝ) + 1) /
    ((k : ℝ) * ((k : ℝ) + 1) * ((n : ℝ) - 1)) - 1 / (tajimaA1 n : ℝ)

private theorem integral_centeredReward_epoch {n : ℕ} (hn : 2 ≤ n) (i : Fin (n - 1)) :
    (∫ ω, centeredReward n (ω i.val) ∂(path n)) =
      ((n - i.val : ℕ) : ℝ) * kingmanEpochTajimaSiteContrast n (n - i.val) := by
  have hi := i.isLt
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hkR : (2 : ℝ) ≤ ((n - i.val : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ n - i.val)
  have hcard : (∫ ω, ((ω i.val).parts.card : ℝ) ∂(path n)) = ((n - i.val : ℕ) : ℝ) := by
    have hc : (∫ _ : ℕ → Partition n, ((n - i.val : ℕ) : ℝ) ∂(path n)) =
        ((n - i.val : ℕ) : ℝ) := by simp
    rw [← hc]
    apply integral_congr_ae
    filter_upwards [partition_path_countdown_general n] with ω hω
    rw [hω]
    simp only [Nat.cast_inj]
    omega
  unfold centeredReward kingmanEpochTajimaSiteContrast
  rw [integral_sub ((jump n).integrable_eval _ _ ⊥)
    (((jump n).integrable_eval (fun π => (π.parts.card : ℝ)) i.val ⊥).div_const _),
    integral_div, hcard, kingmanDiversityReward_epoch_mean hn _ hi.le]
  have hk : (0 : ℝ) < ((n - i.val : ℕ) : ℝ) := by linarith
  have hkp : (0 : ℝ) < ((n - i.val : ℕ) : ℝ) + 1 := by positivity
  have hnm : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have ha := tajimaA1_real_pos hn
  field_simp [hk.ne', hkp.ne', hnm.ne', ha.ne']

/-- Centered-numerator generating function under the actual marked Kingman law.
The first product is the segregating-site PGF. The sum marks the epoch
contributing one count, with its expected centered site contribution. -/
theorem markedKingman_tajima_centered_pgf {n : ℕ} (hn : 2 ≤ n) (θ : ℝ≥0)
    {z : ℝ} (hz : z ∈ Set.Ioo 0 1) :
    (∫ x : KingmanMutationHistory n × (KingmanMutationBranch n → ℕ),
      markedKingmanTajimaNumerator n x * z ^ (∑ b, x.2 b) ∂markedKingmanLaw n θ) =
    (∏ i : Fin (n - 1), (1 : ℝ) / (1 + (θ : ℝ) * (1 - z) / ((n : ℝ) - 1 - (i : ℕ)))) *
      (z * ∑ i : Fin (n - 1),
        (θ : ℝ) * kingmanEpochTajimaSiteContrast n (n - i.val) /
          ((n : ℝ) - 1 - (i : ℕ) + (θ : ℝ) * (1 - z))) := by
  let t : ℝ≥0 := ⟨(θ : ℝ) * (1 - z), mul_nonneg θ.2 (sub_nonneg.mpr hz.2.le)⟩
  have ht : (t : ℝ) = (θ : ℝ) * (1 - z) := rfl
  have hz' : 0 < 1 - z := sub_pos.mpr hz.2
  rw [marked_numerator_clock_tilt hn θ ⟨hz.1.le, hz.2.le⟩]
  have H (h : KingmanMutationHistory n) :
      Real.exp (-((θ : ℝ) / 2 * (1 - z) * length n h)) *
        (z * ((θ : ℝ) / 2 * kingmanFiniteReward n (centeredReward n) h)) =
      (z / (1 - z)) *
        (Real.exp (-((t : ℝ) / 2 * length n h)) *
          ((t : ℝ) / 2 * kingmanFiniteReward n (centeredReward n) h)) := by
    rw [ht, show (θ : ℝ) / 2 * (1-z) * length n h = ((θ : ℝ) * (1-z)) / 2 * length n h by ring]
    field_simp [hz'.ne']
  simp_rw [H]
  rw [integral_const_mul, discountedRewardIntegral]
  unfold clockMass
  simp_rw [integral_centeredReward_epoch hn, markRate, ht]
  rw [mul_left_comm (z / (1-z))]
  congr 1
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hi := i.isLt
  have hcast : ((n - i.val : ℕ) : ℝ) = (n : ℝ) - (i : ℕ) := by
    rw [Nat.cast_sub (by omega)]
  have hk : (0 : ℝ) < ((n - i.val : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - i.val)
  have hm : (0 : ℝ) < (n : ℝ) - 1 - (i : ℕ) := by
    have h : (i.val : ℝ) + 1 < n := by exact_mod_cast (by omega : i.val + 1 < n)
    linarith
  have hd : (0 : ℝ) ≤ (θ : ℝ) * (1-z) := mul_nonneg θ.2 hz'.le
  have hsum : 0 < (n : ℝ) - 1 - (i : ℕ) + (θ : ℝ) * (1-z) := add_pos_of_pos_of_nonneg hm hd
  have hone : 0 < 1 + (θ : ℝ) * (1-z) / ((n : ℝ) - 1 - (i : ℕ)) :=
    add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg hd hm.le)
  unfold epochRate coalRate
  push_cast
  rw [hcast] at hk ⊢
  have hkm : (0 : ℝ) < (n : ℝ) - (i : ℕ) - 1 := by linarith
  field_simp [hz'.ne', hk.ne', hkm.ne', hm.ne', hsum.ne', hone.ne']
  ring

end

end Rhone.Statistics
