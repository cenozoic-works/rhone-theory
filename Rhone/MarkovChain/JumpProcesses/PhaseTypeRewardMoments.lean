/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.MarkovChain.JumpHoldLaplace
public import Rhone.MarkovChain.AbsorptionProb
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! # Moments of the accumulated reward of a finite absorbing continuous-time chain -/

@[expose] public section

namespace Rhone.MarkovChain.PhaseType

open MeasureTheory ProbabilityTheory Finset Matrix
open scoped ENNReal

def clockCons (z : ℝ × (ℕ → ℝ)) : ℕ → ℝ
  | 0 => z.1
  | k + 1 => z.2 k

theorem measurable_clockCons : Measurable clockCons := by
  refine measurable_pi_iff.2 fun n => ?_
  cases n with
  | zero => exact measurable_fst
  | succ k => exact (measurable_pi_apply k).comp measurable_snd

theorem map_clockCons : ((expMeasure 1).prod clockLaw).map clockCons = clockLaw := by
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  classical
  obtain ⟨M, hM⟩ : ∃ M, s ⊆ range (M + 1) :=
    ⟨s.sup id, fun i hi => mem_range.2 (Nat.lt_succ_of_le (le_sup (f := id) hi))⟩
  set T : ℕ → Set ℝ := fun i => if i ∈ s then t i else Set.univ with hT
  have hTm : ∀ i, MeasurableSet (T i) := fun i => by
    simp only [hT]
    split_ifs
    · exact ht i
    · exact .univ
  have hpre : clockCons ⁻¹' (Set.pi s t) =
      T 0 ×ˢ Set.pi (range M) (fun i => T (i + 1)) := by
    ext z
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, mem_range, hT,
      clockCons]
    constructor
    · intro h
      refine ⟨?_, fun i _ => ?_⟩
      · split_ifs with h0
        · exact h 0 h0
        · trivial
      · split_ifs with h1
        · exact h (i + 1) h1
        · trivial
    · rintro ⟨h0, h1⟩ i hi
      cases i with
      | zero => simpa [hi] using h0
      | succ k =>
        have hk : k < M := by
          have := mem_range.1 (hM hi)
          omega
        simpa [hi] using h1 k hk
  have hprod : ∏ i ∈ s, expMeasure 1 (t i) = ∏ i ∈ range (M + 1), expMeasure 1 (T i) := by
    rw [← Finset.prod_subset hM]
    · exact Finset.prod_congr rfl fun i hi => by simp [hT, hi]
    · intro i _ hi
      simp [hT, hi]
  rw [Measure.map_apply measurable_clockCons (MeasurableSet.pi s.countable_toSet
    fun i _ => ht i), hpre, Measure.prod_prod, clockLaw,
    Measure.infinitePi_pi (μ := fun _ : ℕ => expMeasure 1) (mt := fun i _ => hTm (i + 1)), hprod,
    prod_range_succ', mul_comm]

theorem lintegral_clockLaw_split {G : ℝ × (ℕ → ℝ) → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ e, G (e 0, fun k => e (k + 1)) ∂clockLaw =
      ∫⁻ t, ∫⁻ e, G (t, e) ∂clockLaw ∂expMeasure 1 := by
  have hm : Measurable fun e : ℕ → ℝ => G (e 0, fun k => e (k + 1)) :=
    hG.comp ((measurable_pi_apply 0).prodMk (measurable_pi_iff.2 fun k =>
      measurable_pi_apply (k + 1)))
  conv_lhs => rw [← map_clockCons]
  rw [lintegral_map hm measurable_clockCons]
  change ∫⁻ z, G z ∂(expMeasure 1).prod clockLaw = _
  rw [lintegral_prod _ hG.aemeasurable]

theorem lintegral_pow_expMeasure_one (j : ℕ) :
    ∫⁻ t, ENNReal.ofReal t ^ j ∂expMeasure 1 = j.factorial := by
  have hpt : ∀ t : ℝ, gammaPDF 1 1 t * ENNReal.ofReal t ^ j =
      (j.factorial : ℝ≥0∞) * gammaPDF (j + 1) 1 t := by
    intro t
    rw [gammaPDF_eq, gammaPDF_eq]
    by_cases ht : 0 ≤ t
    · simp only [ht, ↓reduceIte]
      rw [← ENNReal.ofReal_pow ht, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have hj : ((j : ℝ) + 1) - 1 = (j : ℝ) := by ring
      rw [hj, Real.rpow_natCast, Real.Gamma_nat_eq_factorial, Real.Gamma_one, Real.one_rpow,
        Real.one_rpow, sub_self, Real.rpow_zero]
      have hf : (j.factorial : ℝ) ≠ 0 := by positivity
      field_simp
    · have hn : t < 0 := not_le.1 ht
      simp [ht]
  have hm : Measurable (gammaPDF 1 1) := (measurable_gammaPDFReal 1 1).ennreal_ofReal
  rw [expMeasure, gammaMeasure,
    lintegral_withDensity_eq_lintegral_mul _ hm (ENNReal.measurable_ofReal.pow_const j)]
  simp only [Pi.mul_apply, hpt]
  have hm' : Measurable (gammaPDF ((j : ℝ) + 1) 1) :=
    (measurable_gammaPDFReal _ 1).ennreal_ofReal
  rw [lintegral_const_mul (f := gammaPDF ((j : ℝ) + 1) 1) _ hm',
    lintegral_gammaPDF_eq_one (by positivity) one_pos, mul_one]

variable {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S] [DiscreteMeasurableSpace S]

def shiftPath (p : (ℕ → S) × (ℕ → ℝ)) : (ℕ → S) × (ℕ → ℝ) :=
  (fun k => p.1 (k + 1), fun k => p.2 (k + 1))

omit [Fintype S] [DecidableEq S] [DiscreteMeasurableSpace S] in
theorem measurable_shiftPath : Measurable (shiftPath (S := S)) :=
  ((measurable_pi_iff.2 fun k => measurable_pi_apply (k + 1)).comp measurable_fst).prodMk
    ((measurable_pi_iff.2 fun k => measurable_pi_apply (k + 1)).comp measurable_snd)

theorem lintegral_jumpHoldLaw_firstStep (R : RateChain S) (x : S)
    {F : ℝ × ((ℕ → S) × (ℕ → ℝ)) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ p, F (p.2 0, shiftPath p) ∂R.jumpHoldLaw x =
      ∑ y, ENNReal.ofReal (R.jumpChain.P x y) *
        ∫⁻ t, ∫⁻ p, F (t, p) ∂R.jumpHoldLaw y ∂expMeasure 1 := by
  have hm0 : Measurable fun p : (ℕ → S) × (ℕ → ℝ) => F (p.2 0, shiftPath p) :=
    hF.comp (((measurable_pi_apply 0).comp measurable_snd).prodMk measurable_shiftPath)
  set H : (ℕ → S) → ℝ≥0∞ := fun ω => ∫⁻ t, ∫⁻ e, F (t, (ω, e)) ∂clockLaw ∂expMeasure 1 with hH
  have h1 : Measurable fun q : ((ℕ → S) × ℝ) => ∫⁻ e, F (q.2, (q.1, e)) ∂clockLaw :=
    Measurable.lintegral_prod_right'
      (f := fun z : ((ℕ → S) × ℝ) × (ℕ → ℝ) => F (z.1.2, (z.1.1, z.2)))
      (hF.comp ((measurable_snd.comp measurable_fst).prodMk
        ((measurable_fst.comp measurable_fst).prodMk measurable_snd)))
  have hHm : Measurable H := by
    exact Measurable.lintegral_prod_right' (f := fun q : (ℕ → S) × ℝ =>
      ∫⁻ e, F (q.2, (q.1, e)) ∂clockLaw) h1
  have hinner : ∀ ω : ℕ → S,
      ∫⁻ e, F (e 0, shiftPath (ω, e)) ∂clockLaw = H (fun k => ω (1 + k)) := by
    intro ω
    have hG : Measurable fun z : ℝ × (ℕ → ℝ) => F (z.1, ((fun k => ω (k + 1)), z.2)) :=
      hF.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
    have := lintegral_clockLaw_split hG
    simp only [hH]
    rw [show (fun k => ω (1 + k)) = fun k => ω (k + 1) from funext fun k => by rw [add_comm]]
    exact this
  rw [RateChain.jumpHoldLaw, lintegral_prod _ hm0.aemeasurable]
  simp only [hinner]
  rw [FinChain.lintegral_shift_one _ x hHm]
  refine Finset.sum_congr rfl fun y _ => ?_
  congr 1
  simp only [hH]
  rw [lintegral_lintegral_swap]
  · refine lintegral_congr fun t => ?_
    rw [RateChain.jumpHoldLaw, lintegral_prod (fun p => F (t, p))
      (hF.comp (measurable_const.prodMk measurable_id)).aemeasurable]
  · exact h1.aemeasurable

variable (R : RateChain S) (A : Finset S)

noncomputable def weight (c : S → ℝ) (y : S) : ℝ := if y ∈ A then 0 else c y / R.rate y

noncomputable def rewardUpTo (c : S → ℝ) (N : ℕ) (p : (ℕ → S) × (ℕ → ℝ)) : ℝ≥0∞ :=
  ∑ k ∈ range N, ENNReal.ofReal (weight R A c (p.1 k)) * ENNReal.ofReal (p.2 k)

variable {R A}

omit [MeasurableSpace S] [DiscreteMeasurableSpace S] in
theorem weight_nonneg {c : S → ℝ} (hc : ∀ y, 0 ≤ c y) (y : S) : 0 ≤ weight R A c y := by
  unfold weight
  split_ifs
  · exact le_rfl
  · exact div_nonneg (hc y) (R.rate_nonneg y)

omit [MeasurableSpace S] [DiscreteMeasurableSpace S] in
theorem costBefore_eq_tsum {c : S → ℝ} (hc : ∀ y, 0 ≤ c y) (p : (ℕ → S) × (ℕ → ℝ)) :
    R.costBefore A c p =
      ∑' k, ENNReal.ofReal (weight R A c (p.1 k)) * ENNReal.ofReal (p.2 k) := by
  unfold RateChain.costBefore
  refine tsum_congr fun k => ?_
  unfold weight
  split_ifs
  · simp
  · rw [← ENNReal.ofReal_mul (div_nonneg (hc _) (R.rate_nonneg _)), RateChain.holdTime]
    congr 1
    ring

omit [MeasurableSpace S] [DiscreteMeasurableSpace S] in
theorem costBefore_eq_iSup {c : S → ℝ} (hc : ∀ y, 0 ≤ c y) (p : (ℕ → S) × (ℕ → ℝ)) :
    R.costBefore A c p = ⨆ N, rewardUpTo R A c N p := by
  rw [costBefore_eq_tsum hc, ENNReal.tsum_eq_iSup_nat]
  rfl

omit [MeasurableSpace S] [DiscreteMeasurableSpace S] in
theorem rewardUpTo_le {c : S → ℝ} (hc : ∀ y, 0 ≤ c y) (N : ℕ) (p : (ℕ → S) × (ℕ → ℝ)) :
    rewardUpTo R A c N p ≤ R.costBefore A c p := by
  rw [costBefore_eq_iSup hc]
  exact le_iSup (fun N => rewardUpTo R A c N p) N

omit [MeasurableSpace S] [DiscreteMeasurableSpace S] in
theorem rewardUpTo_mono (c : S → ℝ) (p : (ℕ → S) × (ℕ → ℝ)) :
    Monotone fun N => rewardUpTo R A c N p := by
  refine monotone_nat_of_le_succ fun N => ?_
  simp only [rewardUpTo, sum_range_succ]
  exact le_self_add

omit [MeasurableSpace S] [DiscreteMeasurableSpace S] in
theorem rewardUpTo_succ (c : S → ℝ) (N : ℕ) (p : (ℕ → S) × (ℕ → ℝ)) :
    rewardUpTo R A c (N + 1) p =
      ENNReal.ofReal (weight R A c (p.1 0)) * ENNReal.ofReal (p.2 0) +
        rewardUpTo R A c N (shiftPath p) := by
  simp only [rewardUpTo, shiftPath]
  rw [sum_range_succ', add_comm]

omit [MeasurableSpace S] [DiscreteMeasurableSpace S] in
theorem costBefore_succ {c : S → ℝ} (hc : ∀ y, 0 ≤ c y) (p : (ℕ → S) × (ℕ → ℝ)) :
    R.costBefore A c p =
      ENNReal.ofReal (weight R A c (p.1 0)) * ENNReal.ofReal (p.2 0) +
        R.costBefore A c (shiftPath p) := by
  rw [costBefore_eq_tsum hc, costBefore_eq_tsum hc, tsum_eq_zero_add' ENNReal.summable]
  rfl

theorem measurable_rewardUpTo (c : S → ℝ) (N : ℕ) : Measurable (rewardUpTo R A c N) := by
  unfold rewardUpTo
  refine Finset.measurable_sum _ fun k _ => ?_
  exact ((Measurable.of_discrete (f := fun y => ENNReal.ofReal (weight R A c y))).comp
    ((measurable_pi_apply k).comp measurable_fst)).mul
    (ENNReal.measurable_ofReal.comp ((measurable_pi_apply k).comp measurable_snd))

theorem ae_jumpHoldLaw_start (x : S) : ∀ᵐ p ∂R.jumpHoldLaw x, p.1 0 = x :=
  Measure.quasiMeasurePreserving_fst.ae (R.jumpChain.ae_eval_zero x)

theorem lintegral_pow_firstStep (c : S → ℝ) (x : S) {g g' : (ℕ → S) × (ℕ → ℝ) → ℝ≥0∞}
    (hg' : Measurable g')
    (hg : ∀ p, g p = ENNReal.ofReal (weight R A c (p.1 0)) * ENNReal.ofReal (p.2 0) +
      g' (shiftPath p)) (m : ℕ) :
    ∫⁻ p, g p ^ m ∂R.jumpHoldLaw x =
      ∑ j ∈ range (m + 1), (m.choose j : ℝ≥0∞) * ENNReal.ofReal (weight R A c x) ^ j *
        (j.factorial : ℝ≥0∞) *
        ∑ y, ENNReal.ofReal (R.jumpChain.P x y) * ∫⁻ p, g' p ^ (m - j) ∂R.jumpHoldLaw y := by
  set a : ℝ≥0∞ := ENNReal.ofReal (weight R A c x) with ha
  set F : ℝ × ((ℕ → S) × (ℕ → ℝ)) → ℝ≥0∞ := fun z =>
    ∑ j ∈ range (m + 1), ((m.choose j : ℝ≥0∞) * (a * ENNReal.ofReal z.1) ^ j) *
      g' z.2 ^ (m - j) with hF
  have hFm : Measurable F := by
    refine Finset.measurable_sum _ fun j _ => ?_
    exact (measurable_const.mul ((measurable_const.mul
      (ENNReal.measurable_ofReal.comp measurable_fst)).pow_const j)).mul
      ((hg'.comp measurable_snd).pow_const _)
  have hae : (fun p => g p ^ m) =ᵐ[R.jumpHoldLaw x] fun p => F (p.2 0, shiftPath p) := by
    filter_upwards [ae_jumpHoldLaw_start (R := R) x] with p hp
    rw [hg p, hp, add_pow]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [ha]
    ring
  have hinner : ∀ y, ∫⁻ t, ∫⁻ q, F (t, q) ∂R.jumpHoldLaw y ∂expMeasure 1 =
      ∑ j ∈ range (m + 1), (m.choose j : ℝ≥0∞) * a ^ j * (j.factorial : ℝ≥0∞) *
        ∫⁻ q, g' q ^ (m - j) ∂R.jumpHoldLaw y := by
    intro y
    have h1 : ∀ t : ℝ, ∫⁻ q, F (t, q) ∂R.jumpHoldLaw y =
        ∑ j ∈ range (m + 1), ((m.choose j : ℝ≥0∞) * a ^ j *
          ∫⁻ q, g' q ^ (m - j) ∂R.jumpHoldLaw y) * ENNReal.ofReal t ^ j := by
      intro t
      simp only [hF]
      rw [lintegral_finsetSum _ fun j _ => (hg'.pow_const _).const_mul _]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [lintegral_const_mul _ (hg'.pow_const _)]
      ring
    simp only [h1]
    rw [lintegral_finsetSum _ fun j _ => (ENNReal.measurable_ofReal.pow_const j).const_mul _]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [lintegral_const_mul _ (ENNReal.measurable_ofReal.pow_const j),
      lintegral_pow_expMeasure_one]
    ring
  rw [lintegral_congr_ae hae, lintegral_jumpHoldLaw_firstStep R x hFm]
  simp only [hinner, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun y _ => ?_
  ring

variable (R A)

abbrev Tr (A : Finset S) : Type _ := {x : S // x ∉ A}

def subGen : Matrix (Tr A) (Tr A) ℝ := fun x y => R.Q x y

noncomputable def occ : Matrix (Tr A) (Tr A) ℝ := -(subGen R A)⁻¹

def rew (r : S → ℝ) : Tr A → ℝ := fun x => r x

noncomputable def momentVec (r : S → ℝ) (m : ℕ) : Tr A → ℝ :=
  (m.factorial : ℝ) • ((occ R A * diagonal (rew A r)) ^ m *ᵥ 1)

noncomputable def momentExt (r : S → ℝ) (m : ℕ) (y : S) : ℝ :=
  if h : y ∈ A then 0 ^ m else momentVec R A r m ⟨y, h⟩

variable {R A}

omit [MeasurableSpace S] [DiscreteMeasurableSpace S] in
theorem rate_ne_zero_of_reaches (hR : R.jumpChain.Reaches A) {x : S} (hx : x ∉ A) :
    R.rate x ≠ 0 := by
  intro h
  have hab := RateChain.jumpChain_isAbsorbing h
  obtain ⟨n, a, ha, hpos⟩ := hR x
  rw [hab.stepN_apply] at hpos
  by_cases hxa : x = a
  · exact hx (hxa ▸ ha)
  · simp [hxa] at hpos

omit [MeasurableSpace S] [DiscreteMeasurableSpace S] in
theorem subGen_det_ne_zero (hA : R.jumpChain.IsAbsorbingSet A) (hR : R.jumpChain.Reaches A) :
    (subGen R A).det ≠ 0 := by
  intro hdet
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  apply hv0
  let u : S → ℝ := fun y => if h : y ∉ A then v ⟨y, h⟩ else 0
  have hq := fun x (hx : x ∉ A) => rate_ne_zero_of_reaches hR hx
  have h1 : u = R.expectedCost A (fun _ => 0) :=
    RateChain.eq_expectedCost_of_generator hA hR hq (c := fun _ => 0)
      (fun a ha => by simp [u, ha]) (fun x hx => by
        have := congrFun hv ⟨x, hx⟩
        rw [← Fintype.sum_subtype_add_sum_subtype (fun y => y ∉ A)]
        have h0 : ∑ y : {y // ¬ (y ∉ A)}, R.Q x y.1 * u y.1 = 0 :=
          Finset.sum_eq_zero fun y _ => by simp [u, not_not.1 y.2]
        rw [h0, add_zero]
        have h' : ∑ y : Tr A, R.Q x y.1 * u y.1 = ∑ y : Tr A, R.Q x y.1 * v y :=
          Finset.sum_congr rfl fun y _ => by simp [u, y.2]
        rw [h']
        simpa [Matrix.mulVec, dotProduct, subGen] using this)
  have h2 : (0 : S → ℝ) = R.expectedCost A (fun _ => 0) :=
    RateChain.eq_expectedCost_of_generator hA hR hq (c := fun _ => 0) (u := 0)
      (fun a ha => rfl) (fun x hx => by simp)
  funext x
  have := congrFun (h1.trans h2.symm) x.1
  simpa [u, x.2] using this

omit [MeasurableSpace S] [DiscreteMeasurableSpace S] in
theorem subGen_mul_occ (hA : R.jumpChain.IsAbsorbingSet A) (hR : R.jumpChain.Reaches A) :
    subGen R A * occ R A = -1 := by
  rw [occ, Matrix.mul_neg, Matrix.mul_nonsing_inv _
    (isUnit_iff_ne_zero.2 (subGen_det_ne_zero hA hR))]

omit [MeasurableSpace S] [DiscreteMeasurableSpace S] in
theorem momentVec_zero (r : S → ℝ) : momentVec R A r 0 = 1 := by
  simp [momentVec]

omit [MeasurableSpace S] [DiscreteMeasurableSpace S] in
theorem momentVec_succ (r : S → ℝ) (m : ℕ) :
    momentVec R A r (m + 1) =
      ((m + 1 : ℕ) : ℝ) • (occ R A *ᵥ (diagonal (rew A r) *ᵥ momentVec R A r m)) := by
  simp only [momentVec, pow_succ', Matrix.mulVec_smul, smul_smul, ← Matrix.mulVec_mulVec,
    Nat.factorial_succ, Nat.cast_mul]

omit [MeasurableSpace S] [DiscreteMeasurableSpace S] in
theorem subGen_mulVec_momentVec_succ (hA : R.jumpChain.IsAbsorbingSet A)
    (hR : R.jumpChain.Reaches A) (r : S → ℝ) (m : ℕ) :
    subGen R A *ᵥ momentVec R A r (m + 1) =
      -(((m + 1 : ℕ) : ℝ) • (diagonal (rew A r) *ᵥ momentVec R A r m)) := by
  rw [momentVec_succ, Matrix.mulVec_smul, Matrix.mulVec_mulVec, subGen_mul_occ hA hR,
    Matrix.neg_mulVec, Matrix.one_mulVec, smul_neg]

omit [MeasurableSpace S] [DiscreteMeasurableSpace S] in
theorem momentExt_zero (r : S → ℝ) (y : S) : momentExt R A r 0 y = 1 := by
  unfold momentExt
  split_ifs
  · simp
  · simp [momentVec_zero]

omit [MeasurableSpace S] [DiscreteMeasurableSpace S] in
theorem momentExt_of_mem (r : S → ℝ) (m : ℕ) {a : S} (ha : a ∈ A) :
    momentExt R A r (m + 1) a = 0 := by
  simp [momentExt, ha]

omit [MeasurableSpace S] [DiscreteMeasurableSpace S] in
theorem sum_Q_momentExt_succ (hA : R.jumpChain.IsAbsorbingSet A) (hR : R.jumpChain.Reaches A)
    (r : S → ℝ) (m : ℕ) {x : S} (hx : x ∉ A) :
    ∑ y, R.Q x y * momentExt R A r (m + 1) y =
      -(((m + 1 : ℕ) : ℝ) * r x * momentExt R A r m x) := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun y => y ∉ A)]
  have h0 : ∑ y : {y // ¬ (y ∉ A)}, R.Q x y.1 * momentExt R A r (m + 1) y.1 = 0 :=
    Finset.sum_eq_zero fun y _ => by rw [momentExt_of_mem r m (not_not.1 y.2), mul_zero]
  rw [h0, add_zero]
  have h := congrFun (subGen_mulVec_momentVec_succ hA hR r m) ⟨x, hx⟩
  simp only [Pi.neg_apply, Pi.smul_apply, Matrix.mulVec_diagonal, smul_eq_mul, rew] at h
  simp only [Matrix.mulVec, dotProduct, subGen] at h
  have h' : ∑ y : Tr A, R.Q x y.1 * momentExt R A r (m + 1) y.1 =
      ∑ y : Tr A, R.Q x y.1 * momentVec R A r (m + 1) y :=
    Finset.sum_congr rfl fun y _ => by simp [momentExt, y.2]
  rw [h', h]
  simp only [momentExt, hx, dite_false]
  ring

omit [MeasurableSpace S] [DiscreteMeasurableSpace S] in
theorem momentExt_step (hA : R.jumpChain.IsAbsorbingSet A) (hR : R.jumpChain.Reaches A)
    (r : S → ℝ) (m : ℕ) {x : S} (hx : x ∉ A) :
    momentExt R A r (m + 1) x =
      ∑ y, R.jumpChain.P x y * momentExt R A r (m + 1) y +
        ((m + 1 : ℕ) : ℝ) * weight R A r x * momentExt R A r m x := by
  have hq := rate_ne_zero_of_reaches hR hx
  rw [RateChain.jumpChain_P, R.sum_jumpMatrix_mul hq, sum_Q_momentExt_succ hA hR r m hx]
  simp only [weight, hx, ite_false]
  field_simp
  ring

omit [MeasurableSpace S] [DiscreteMeasurableSpace S] in
theorem sum_P_of_mem (hA : R.jumpChain.IsAbsorbingSet A) {a : S} (ha : a ∈ A) (u : S → ℝ) :
    ∑ y, R.jumpChain.P a y * u y = u a := by
  simp [(hA a ha).P_apply]

omit [DecidableEq S] [MeasurableSpace S] [DiscreteMeasurableSpace S] in
theorem choose_mul_factorial_succ (m j : ℕ) :
    (((m + 1).choose (j + 1) : ℝ) * ((j + 1).factorial : ℝ)) =
      ((m + 1 : ℕ) : ℝ) * ((m.choose j : ℝ) * (j.factorial : ℝ)) := by
  have h := Nat.add_one_mul_choose_eq m j
  have h2 : (m + 1).choose (j + 1) * (j + 1).factorial = (m + 1) * (m.choose j * j.factorial) := by
    rw [Nat.factorial_succ, ← mul_assoc, ← h]
    ring
  exact_mod_cast h2

omit [MeasurableSpace S] [DiscreteMeasurableSpace S] in
theorem momentExt_binomial (hA : R.jumpChain.IsAbsorbingSet A) (hR : R.jumpChain.Reaches A)
    (r : S → ℝ) (m : ℕ) (x : S) :
    momentExt R A r m x =
      ∑ j ∈ range (m + 1), ((m.choose j : ℝ) * (j.factorial : ℝ)) * weight R A r x ^ j *
        ∑ y, R.jumpChain.P x y * momentExt R A r (m - j) y := by
  by_cases hx : x ∈ A
  · rw [sum_range_succ', sum_P_of_mem hA hx]
    have hw : weight R A r x = 0 := by simp [weight, hx]
    simp [hw]
  · induction m with
    | zero =>
      simp only [zero_add, range_one, sum_singleton, Nat.choose_self, Nat.factorial_zero,
        Nat.cast_one, mul_one, pow_zero, Nat.sub_zero, momentExt_zero, one_mul]
      exact (R.jumpChain.row_sum x).symm
    | succ m ih =>
      rw [momentExt_step hA hR r m hx, ih, sum_range_succ' _ (m + 1)]
      simp only [Nat.choose_zero_right, Nat.factorial_zero, Nat.cast_one, mul_one, pow_zero,
        Nat.sub_zero, one_mul]
      rw [add_comm]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [show m + 1 - (j + 1) = m - j by omega, choose_mul_factorial_succ, pow_succ]
      ring

omit [MeasurableSpace S] [DiscreteMeasurableSpace S] in
theorem ofReal_binomial {r : S → ℝ} (hr : ∀ y, 0 ≤ r y) (m : ℕ) (x : S) (V : ℕ → S → ℝ)
    (hV : ∀ j ∈ range (m + 1), ∀ y, 0 ≤ V j y) :
    ∑ j ∈ range (m + 1), (m.choose j : ℝ≥0∞) * ENNReal.ofReal (weight R A r x) ^ j *
        (j.factorial : ℝ≥0∞) *
        ∑ y, ENNReal.ofReal (R.jumpChain.P x y) * ENNReal.ofReal (V j y) =
      ENNReal.ofReal (∑ j ∈ range (m + 1), ((m.choose j : ℝ) * (j.factorial : ℝ)) *
        weight R A r x ^ j * ∑ y, R.jumpChain.P x y * V j y) := by
  have hw := weight_nonneg (R := R) (A := A) hr x
  have hs : ∀ j ∈ range (m + 1), 0 ≤ ∑ y, R.jumpChain.P x y * V j y := fun j hj =>
    Finset.sum_nonneg fun y _ => mul_nonneg (R.jumpChain.nonneg x y) (hV j hj y)
  rw [ENNReal.ofReal_sum_of_nonneg fun j hj =>
    mul_nonneg (mul_nonneg (by positivity) (pow_nonneg hw j)) (hs j hj)]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [ENNReal.ofReal_mul (mul_nonneg (by positivity) (pow_nonneg hw j)),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, ENNReal.ofReal_pow hw,
    ENNReal.ofReal_sum_of_nonneg fun y _ => mul_nonneg (R.jumpChain.nonneg x y) (hV j hj y)]
  simp only [ENNReal.ofReal_mul (R.jumpChain.nonneg x _)]
  ring

theorem measurable_costBefore' {r : S → ℝ} (hr : ∀ y, 0 ≤ r y) :
    Measurable (R.costBefore A r) := by
  rw [show R.costBefore A r = fun p => ⨆ N, rewardUpTo R A r N p from
    funext (costBefore_eq_iSup hr)]
  exact Measurable.iSup fun N => measurable_rewardUpTo r N

theorem ae_costBefore_eq_zero (hA : R.jumpChain.IsAbsorbingSet A) (r : S → ℝ) {a : S}
    (ha : a ∈ A) : ∀ᵐ p ∂R.jumpHoldLaw a, R.costBefore A r p = 0 := by
  have h1 : ∀ᵐ p ∂R.jumpHoldLaw a, ∀ n, p.1 n ∈ A → p.1 (n + 1) ∈ A :=
    Measure.quasiMeasurePreserving_fst.ae (FinChain.ae_stays_mem hA a)
  filter_upwards [h1, ae_jumpHoldLaw_start (R := R) a] with p hp hp0
  have hall : ∀ k, p.1 k ∈ A := by
    intro k
    induction k with
    | zero => rw [hp0]; exact ha
    | succ k ih => exact hp k ih
  unfold RateChain.costBefore
  simp [hall]

theorem lintegral_costBefore_pow_and_nonneg (hA : R.jumpChain.IsAbsorbingSet A)
    (hR : R.jumpChain.Reaches A) {r : S → ℝ} (hr : ∀ y, 0 ≤ r y) (m : ℕ) :
    ∀ y, ∫⁻ p, R.costBefore A r p ^ m ∂R.jumpHoldLaw y = ENNReal.ofReal (momentExt R A r m y) ∧
      0 ≤ momentExt R A r m y := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · intro y
    simp [momentExt_zero]
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  set b : S → ℝ := fun x => if x ∈ A then 0 else
    ∑ j ∈ range (n + 1), (((n + 1).choose (j + 1) : ℝ) * ((j + 1).factorial : ℝ)) *
      weight R A r x ^ (j + 1) *
        ∑ y, R.jumpChain.P x y * momentExt R A r (n + 1 - (j + 1)) y with hb
  have hlow : ∀ j ∈ range (n + 1), ∀ y, 0 ≤ momentExt R A r (n + 1 - (j + 1)) y :=
    fun j _ y => (ih _ (by omega) y).2
  have hb0 : ∀ x, 0 ≤ b x := by
    intro x
    simp only [hb]
    split_ifs
    · exact le_rfl
    · exact Finset.sum_nonneg fun j hj => mul_nonneg (mul_nonneg (by positivity)
        (pow_nonneg (weight_nonneg hr x) _)) (Finset.sum_nonneg fun y _ =>
          mul_nonneg (R.jumpChain.nonneg x y) (hlow j hj y))
  have hstep : ∀ x, x ∉ A → momentExt R A r (n + 1) x =
      b x + ∑ y, R.jumpChain.P x y * momentExt R A r (n + 1) y := by
    intro x hx
    rw [momentExt_binomial hA hR r (n + 1) x, sum_range_succ']
    simp only [hb, hx, ite_false, Nat.choose_zero_right, Nat.factorial_zero, Nat.cast_one,
      mul_one, pow_zero, Nat.sub_zero, one_mul]
  have hpot : momentExt R A r (n + 1) = R.jumpChain.potential A b :=
    FinChain.eq_potential_of_step hA hR (fun a ha => momentExt_of_mem r n ha) hstep
  have hnn : ∀ y, 0 ≤ momentExt R A r (n + 1) y := fun y => by
    rw [hpot]
    exact FinChain.potential_nonneg _ A hb0 y
  have hall : ∀ j ∈ range (n + 2), ∀ y, 0 ≤ momentExt R A r (n + 1 - j) y := by
    intro j hj y
    rcases j with _ | j
    · simpa using hnn y
    · exact (ih _ (by simp only [mem_range] at hj; omega) y).2
  have hup : ∀ N y, ∫⁻ p, rewardUpTo R A r N p ^ (n + 1) ∂R.jumpHoldLaw y ≤
      ENNReal.ofReal (momentExt R A r (n + 1) y) := by
    intro N
    induction N with
    | zero => intro y; simp [rewardUpTo]
    | succ N ihN =>
      intro y
      rw [lintegral_pow_firstStep r y (measurable_rewardUpTo r N) (rewardUpTo_succ r N),
        momentExt_binomial hA hR r (n + 1) y,
        ← ofReal_binomial hr (n + 1) y (fun j => momentExt R A r (n + 1 - j)) hall]
      refine Finset.sum_le_sum fun j hj => ?_
      gcongr with z
      rcases j with _ | j
      · simpa using ihN z
      · rw [← (ih (n + 1 - (j + 1)) (by omega) z).1]
        exact lintegral_mono fun p => pow_le_pow_left' (rewardUpTo_le hr N p) _
  have hM : ∀ y, ∫⁻ p, R.costBefore A r p ^ (n + 1) ∂R.jumpHoldLaw y ≤
      ENNReal.ofReal (momentExt R A r (n + 1) y) := by
    intro y
    have hfun : (fun p => R.costBefore A r p ^ (n + 1)) =
        fun p => ⨆ N, rewardUpTo R A r N p ^ (n + 1) :=
      funext fun p => by rw [costBefore_eq_iSup hr, ENNReal.iSup_pow]
    rw [hfun, lintegral_iSup (fun N => (measurable_rewardUpTo r N).pow_const _)
      (fun N N' h p => pow_le_pow_left' (rewardUpTo_mono r p h) _)]
    exact iSup_le fun N => hup N y
  set V : ℕ → S → ℝ := fun j y =>
    (∫⁻ p, R.costBefore A r p ^ (n + 1 - j) ∂R.jumpHoldLaw y).toReal with hV
  have hle : ∀ j ∈ range (n + 2), ∀ y, ∫⁻ p, R.costBefore A r p ^ (n + 1 - j) ∂R.jumpHoldLaw y ≤
      ENNReal.ofReal (momentExt R A r (n + 1 - j) y) := by
    intro j hj y
    rcases j with _ | j
    · simpa using hM y
    · exact (ih _ (by simp only [mem_range] at hj; omega) y).1.le
  have hVeq : ∀ j ∈ range (n + 2), ∀ y,
      ∫⁻ p, R.costBefore A r p ^ (n + 1 - j) ∂R.jumpHoldLaw y = ENNReal.ofReal (V j y) :=
    fun j hj y => (ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (hle j hj y))).symm
  have hVlow : ∀ j ∈ range (n + 1), ∀ y, V (j + 1) y = momentExt R A r (n + 1 - (j + 1)) y := by
    intro j hj y
    simp only [hV]
    rw [(ih _ (by omega) y).1, ENNReal.toReal_ofReal (ih _ (by omega) y).2]
  have hVnn : ∀ j ∈ range (n + 2), ∀ y, 0 ≤ V j y := fun _ _ _ => ENNReal.toReal_nonneg
  have hreal : ∀ x, x ∉ A → V 0 x = b x + ∑ y, R.jumpChain.P x y * V 0 y := by
    intro x hx
    have h := lintegral_pow_firstStep (R := R) (A := A) r x (measurable_costBefore' hr)
      (costBefore_succ hr) (n + 1)
    have h3 : ENNReal.ofReal (V 0 x) = ENNReal.ofReal (∑ j ∈ range (n + 1 + 1),
        (((n + 1).choose j : ℝ) * (j.factorial : ℝ)) * weight R A r x ^ j *
          ∑ y, R.jumpChain.P x y * V j y) := by
      rw [← ofReal_binomial hr (n + 1) x V hVnn, ← hVeq 0 (by simp) x, Nat.sub_zero, h]
      refine Finset.sum_congr rfl fun j hj => ?_
      simp only [hVeq j hj]
    have h2 := (ENNReal.ofReal_eq_ofReal_iff (hVnn 0 (by simp) x)
      (Finset.sum_nonneg fun j hj => mul_nonneg (mul_nonneg (by positivity)
        (pow_nonneg (weight_nonneg hr x) _)) (Finset.sum_nonneg fun y _ =>
          mul_nonneg (R.jumpChain.nonneg x y) (hVnn j hj y)))).1 h3
    rw [h2, sum_range_succ']
    simp only [hb, hx, ite_false, Nat.choose_zero_right, Nat.factorial_zero, Nat.cast_one,
      mul_one, pow_zero, one_mul]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    congr 1
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [hVlow j hj y]
  have hV0A : ∀ a ∈ A, V 0 a = 0 := by
    intro a ha
    simp only [hV, Nat.sub_zero]
    rw [lintegral_congr_ae (g := fun _ => 0) (by
      filter_upwards [ae_costBefore_eq_zero hA r ha] with p hp
      simp [hp])]
    simp
  have hfin : V 0 = momentExt R A r (n + 1) := by
    rw [hpot]
    exact FinChain.eq_potential_of_step hA hR hV0A hreal
  intro y
  refine ⟨?_, hnn y⟩
  have := hVeq 0 (by simp) y
  simp only [Nat.sub_zero] at this
  rw [this, hfin]

/-- Source: hobolth_siri_jegousse_bladt2018, sec. 2.4, Thm 2.5, eq. 7–11, p. 11. -/
theorem lintegral_costBefore_pow (hA : R.jumpChain.IsAbsorbingSet A)
    (hR : R.jumpChain.Reaches A) {r : S → ℝ} (hr : ∀ y, 0 ≤ r y) (m : ℕ) (x : Tr A) :
    ∫⁻ p, R.costBefore A r p ^ m ∂R.jumpHoldLaw x.1 =
      ENNReal.ofReal (momentVec R A r m x) := by
  have h := (lintegral_costBefore_pow_and_nonneg hA hR hr m x.1).1
  simpa [momentExt, x.2] using h

theorem momentVec_nonneg (hA : R.jumpChain.IsAbsorbingSet A)
    (hR : R.jumpChain.Reaches A) {r : S → ℝ} (hr : ∀ y, 0 ≤ r y) (m : ℕ) (x : Tr A) :
    0 ≤ momentVec R A r m x := by
  have h := (lintegral_costBefore_pow_and_nonneg hA hR hr m x.1).2
  simpa [momentExt, x.2] using h

omit [MeasurableSpace S] [DiscreteMeasurableSpace S] in
theorem momentVec_one (r : S → ℝ) : momentVec R A r 1 = occ R A *ᵥ rew A r := by
  rw [momentVec, pow_one, Nat.factorial_one, Nat.cast_one, one_smul, ← Matrix.mulVec_mulVec]
  congr 1
  ext i
  simp [Matrix.mulVec_diagonal]

omit [MeasurableSpace S] [DiscreteMeasurableSpace S] in
theorem momentVec_two (r : S → ℝ) :
    momentVec R A r 2 = (2 : ℝ) • (occ R A *ᵥ (diagonal (rew A r) *ᵥ (occ R A *ᵥ rew A r))) := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, momentVec_succ, momentVec_one]
  norm_num

/-- Source: hobolth_siri_jegousse_bladt2018, sec. 2.4, Thm 2.5, eq. 7–11, p. 11. -/
theorem phaseType_moment (hA : R.jumpChain.IsAbsorbingSet A) (hR : R.jumpChain.Reaches A)
    {r : S → ℝ} (hr : ∀ y, 0 ≤ r y) (m : ℕ) (α : Tr A → ℝ) (hα : ∀ x, 0 ≤ α x) :
    ∑ x : Tr A, ENNReal.ofReal (α x) * ∫⁻ p, R.costBefore A r p ^ m ∂R.jumpHoldLaw x.1 =
      ENNReal.ofReal (α ⬝ᵥ momentVec R A r m) := by
  simp only [lintegral_costBefore_pow hA hR hr m]
  unfold dotProduct
  rw [ENNReal.ofReal_sum_of_nonneg fun x _ => mul_nonneg (hα x) (momentVec_nonneg hA hR hr m x)]
  exact Finset.sum_congr rfl fun x _ => by rw [ENNReal.ofReal_mul (hα x)]

/-- Source: hobolth_siri_jegousse_bladt2018, sec. 2.4, Thm 2.5, eq. 7–11, p. 11. -/
theorem phaseType_first_moment (hA : R.jumpChain.IsAbsorbingSet A)
    (hR : R.jumpChain.Reaches A) {r : S → ℝ} (hr : ∀ y, 0 ≤ r y) (x : Tr A) :
    ∫⁻ p, R.costBefore A r p ∂R.jumpHoldLaw x.1 = ENNReal.ofReal ((occ R A *ᵥ rew A r) x) := by
  have h := lintegral_costBefore_pow hA hR hr 1 x
  simp only [pow_one] at h
  rw [h, momentVec_one]

/-- Source: hobolth_siri_jegousse_bladt2018, sec. 2.4, Thm 2.5, eq. 7–11, p. 11. -/
theorem phaseType_second_moment (hA : R.jumpChain.IsAbsorbingSet A)
    (hR : R.jumpChain.Reaches A) {r : S → ℝ} (hr : ∀ y, 0 ≤ r y) (x : Tr A) :
    ∫⁻ p, R.costBefore A r p ^ 2 ∂R.jumpHoldLaw x.1 =
      ENNReal.ofReal (2 * (occ R A *ᵥ (diagonal (rew A r) *ᵥ (occ R A *ᵥ rew A r))) x) := by
  rw [lintegral_costBefore_pow hA hR hr 2 x, momentVec_two]
  rfl

omit [MeasurableSpace S] [DiscreteMeasurableSpace S] in
theorem costBefore_add {r s : S → ℝ} (hr : ∀ y, 0 ≤ r y) (hs : ∀ y, 0 ≤ s y)
    (p : (ℕ → S) × (ℕ → ℝ)) :
    R.costBefore A (r + s) p = R.costBefore A r p + R.costBefore A s p := by
  have hrs : ∀ y, 0 ≤ (r + s) y := fun y => add_nonneg (hr y) (hs y)
  rw [costBefore_eq_tsum hrs, costBefore_eq_tsum hr, costBefore_eq_tsum hs,
    ← ENNReal.tsum_add]
  refine tsum_congr fun k => ?_
  have hw : weight R A (r + s) (p.1 k) = weight R A r (p.1 k) + weight R A s (p.1 k) := by
    unfold weight
    split_ifs
    · simp
    · simp only [Pi.add_apply]
      ring
  rw [hw, ENNReal.ofReal_add (weight_nonneg hr _) (weight_nonneg hs _), add_mul]

omit [Fintype S] [DecidableEq S] [MeasurableSpace S] [DiscreteMeasurableSpace S] in
theorem rew_add (r s : S → ℝ) : rew A (r + s) = rew A r + rew A s := rfl

omit [MeasurableSpace S] [DiscreteMeasurableSpace S] in
theorem momentVec_two_add (r s : S → ℝ) (x : Tr A) :
    momentVec R A (r + s) 2 x = momentVec R A r 2 x + momentVec R A s 2 x +
      2 * ((occ R A *ᵥ (diagonal (rew A r) *ᵥ (occ R A *ᵥ rew A s))) x +
        (occ R A *ᵥ (diagonal (rew A s) *ᵥ (occ R A *ᵥ rew A r))) x) := by
  have hd : ∀ v : Tr A → ℝ, diagonal (rew A r + rew A s) *ᵥ v =
      diagonal (rew A r) *ᵥ v + diagonal (rew A s) *ᵥ v := fun v => by
    ext i
    simp [Matrix.mulVec_diagonal, add_mul]
  simp only [momentVec_two, rew_add, hd, Matrix.mulVec_add, Pi.smul_apply, Pi.add_apply,
    smul_eq_mul]
  ring

/-- Source: hobolth_siri_jegousse_bladt2018, sec. 2.4, Thm 2.5, eq. 7–11, p. 11. -/
theorem phaseType_cross_moment (hA : R.jumpChain.IsAbsorbingSet A)
    (hR : R.jumpChain.Reaches A) {r s : S → ℝ} (hr : ∀ y, 0 ≤ r y) (hs : ∀ y, 0 ≤ s y)
    (x : Tr A) :
    ∫⁻ p, R.costBefore A r p * R.costBefore A s p ∂R.jumpHoldLaw x.1 =
      ENNReal.ofReal ((occ R A *ᵥ (diagonal (rew A r) *ᵥ (occ R A *ᵥ rew A s))) x +
        (occ R A *ᵥ (diagonal (rew A s) *ᵥ (occ R A *ᵥ rew A r))) x) := by
  have hrs : ∀ y, 0 ≤ (r + s) y := fun y => add_nonneg (hr y) (hs y)
  have hmr := measurable_costBefore' (R := R) (A := A) hr
  have hms := measurable_costBefore' (R := R) (A := A) hs
  set X := ∫⁻ p, R.costBefore A r p * R.costBefore A s p ∂R.jumpHoldLaw x.1 with hX
  have hexp : ∫⁻ p, R.costBefore A (r + s) p ^ 2 ∂R.jumpHoldLaw x.1 =
      ∫⁻ p, R.costBefore A r p ^ 2 ∂R.jumpHoldLaw x.1 + 2 * X +
        ∫⁻ p, R.costBefore A s p ^ 2 ∂R.jumpHoldLaw x.1 := by
    simp only [costBefore_add hr hs, add_sq, mul_assoc]
    rw [lintegral_add_right _ (hms.pow_const 2), lintegral_add_left (hmr.pow_const 2),
      lintegral_const_mul (f := fun a => R.costBefore A r a * R.costBefore A s a) _
        (hmr.mul hms)]
  rw [lintegral_costBefore_pow hA hR hrs, lintegral_costBefore_pow hA hR hr,
    lintegral_costBefore_pow hA hR hs] at hexp
  have hXfin : X ≠ ⊤ := by
    intro htop
    rw [htop] at hexp
    simp at hexp
  have hXeq : X = ENNReal.ofReal X.toReal := (ENNReal.ofReal_toReal hXfin).symm
  have hreal := congrArg ENNReal.toReal hexp
  rw [ENNReal.toReal_ofReal (momentVec_nonneg hA hR hrs 2 x), ENNReal.toReal_add
    (by finiteness) ENNReal.ofReal_ne_top, ENNReal.toReal_add ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top (by simp) hXfin), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (momentVec_nonneg hA hR hr 2 x),
    ENNReal.toReal_ofReal (momentVec_nonneg hA hR hs 2 x)] at hreal
  rw [hXeq]
  congr 1
  rw [momentVec_two_add] at hreal
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  rw [h2] at hreal
  linarith

end Rhone.MarkovChain.PhaseType
