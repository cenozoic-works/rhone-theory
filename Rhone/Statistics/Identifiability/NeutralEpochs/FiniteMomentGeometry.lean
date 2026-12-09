/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Rhone.Statistics.Identifiability.NeutralEpochs.ClockEpochCorrection
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Normed.Affine.AddTorsorBases

/-! # Convex geometry of the finite neutral clock-moment region -/

@[expose] public section

namespace Rhone.Statistics.Identifiability

open Coalescent Filter Finset Matrix MeasureTheory Set
open scoped Topology

/-- Source: myers_fefferman_patterson2008, secs. 3–5. -/
theorem interior_convexHull_exists_prescribed_atoms {m j : ℕ}
    {S : Set (Fin m → ℝ)} {y : Fin m → ℝ} (hy : y ∈ interior (convexHull ℝ S))
    (p : Fin j → ℝ) (z : Fin j → Fin m → ℝ)
    (hp : ∀ i, 0 < p i) (hp₁ : ∑ i, p i = 1) :
    ∃ e : ℝ, 0 < e ∧ e < 1 ∧ ∃ (ι : Type) (_ : Fintype ι)
      (w : ι → ℝ) (v : ι → Fin m → ℝ),
        (∀ i, 0 ≤ w i) ∧ (∀ i, v i ∈ S) ∧
        (∑ i, e * p i) + (∑ i, w i) = 1 ∧
        (∀ i, 0 < e * p i) ∧
        (∑ i, (e * p i) • z i) + (∑ i, w i • v i) = y := by
  let a := ∑ i, p i • z i
  let f (e : ℝ) := (1 - e)⁻¹ • (y - e • a)
  have hsub : Continuous (fun e : ℝ => 1 - e) := continuous_const.sub continuous_id
  have hcont : ContinuousAt f 0 := by
    unfold f
    exact (hsub.continuousAt.inv₀ (by norm_num : (1 : ℝ) - 0 ≠ 0)).smul
      (show ContinuousAt (fun e : ℝ => y - e • a) 0 by fun_prop)
  have hf₀ : f 0 = y := by simp [f]
  have hn : ∀ᶠ e : ℝ in 𝓝 0, f e ∈ convexHull ℝ S :=
    hcont.tendsto.eventually (hf₀ ▸ mem_interior_iff_mem_nhds.mp hy)
  have hn' : ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < e ∧ e < 1 ∧ f e ∈ convexHull ℝ S := by
    have hpos : ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < e := self_mem_nhdsWithin
    have hlt : ∀ᶠ e : ℝ in 𝓝[>] 0, e < 1 :=
      (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds
    exact hpos.and (hlt.and (hn.filter_mono nhdsWithin_le_nhds))
  obtain ⟨e, he, he₁, hfe⟩ := hn'.exists
  obtain ⟨ι, inst, w, v, hw, hw₁, hv, hsum⟩ := mem_convexHull_iff_exists_fintype.mp hfe
  refine ⟨e, he, he₁, ι, inst, fun i => (1 - e) * w i, v,
    fun i => mul_nonneg (sub_nonneg.mpr he₁.le) (hw i), hv, ?_,
    fun i => mul_pos he (hp i), ?_⟩
  · rw [← mul_sum, ← mul_sum, hp₁, hw₁]
    ring
  · simp_rw [mul_smul, ← smul_sum]
    rw [hsum]
    change e • a + (1 - e) • ((1 - e)⁻¹ • (y - e • a)) = y
    rw [smul_smul, mul_inv_cancel₀ (sub_pos.mpr he₁).ne', one_smul]
    abel

/-- Source: myers_fefferman_patterson2008, secs. 3–5. -/
theorem det_monomial_clock_geometric_ne_zero {m : ℕ} (r : Fin m → ℕ)
    (hr : Function.Injective r) {q : ℝ} (hq : 0 < q) (hq' : q < 1) :
    (Matrix.of fun i j : Fin m => (q ^ (j : ℕ)) ^ r i).det ≠ 0 := by
  let z (i : Fin m) : ℝ := q ^ r i
  have hz : Function.Injective z := by
    intro i j hij
    exact hr ((pow_right_strictAnti₀ hq hq').injective hij)
  have hM : (Matrix.of fun i j : Fin m => (q ^ (j : ℕ)) ^ r i) = Matrix.vandermonde z := by
    ext i j
    simp only [Matrix.of_apply, Matrix.vandermonde_apply, z, ← pow_mul]
    rw [Nat.mul_comm]
  rw [hM]
  exact Matrix.det_vandermonde_ne_zero_iff.mpr hz

/-- Source: griffiths_tavare1994, sec. 2. -/
theorem exp_neg_cumIntensity_surj_on_unit_interval {ν : ℝ → ℝ} (hν : IsSizeFunction ν) :
    MapsTo (fun t => Real.exp (-cumIntensity ν t)) (Ioi 0) (Ioo 0 1) ∧
      SurjOn (fun t => Real.exp (-cumIntensity ν t)) (Ioi 0) (Ioo 0 1) := by
  have hpos (t : ℝ) (ht : 0 < t) : 0 < cumIntensity ν t := by
    have h := hν.strictMonoOn (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) ht.le ht
    rwa [cumIntensity_zero] at h
  constructor
  · intro t ht
    exact ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_neg_of_pos (hpos t ht))⟩
  · intro x hx
    let t := cumIntensityInv ν (-Real.log x)
    have hlog : 0 < -Real.log x := neg_pos.mpr (Real.log_neg hx.1 hx.2)
    have ht₀ := cumIntensityInv_nonneg ν (-Real.log x)
    have ht : cumIntensity ν t = -Real.log x := hν.cumIntensity_cumIntensityInv hlog.le
    have ht' : 0 < t := by
      refine lt_of_le_of_ne ht₀ ?_
      intro h
      rw [← h, cumIntensity_zero] at ht
      exact hlog.ne' ht.symm
    refine ⟨t, ht', ?_⟩
    change Real.exp (-cumIntensity ν t) = x
    rw [ht, neg_neg, Real.exp_log hx.1]

/-- Source: myers_fefferman_patterson2008, secs. 3–5. -/
theorem neutral_clock_strict_polynomial_support {m : ℕ} {ν : ℝ → ℝ}
    (hν : IsSizeFunction ν)
    (hI : IntegrableOn (fun t => Real.exp (-cumIntensity ν t)) (Set.Ioi 0))
    (p : Fin m → ℕ) (c : Fin m → ℝ) (a : ℝ)
    (hP : ∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ a + ∑ i, c i * x ^ p i)
    (hpos : ∃ x ∈ Set.Ioo (0 : ℝ) 1, 0 < a + ∑ i, c i * x ^ p i) :
    0 < a * clockLaplace ν 1 + ∑ i, c i * clockLaplace ν ((p i : ℝ) + 1) := by
  let E (t : ℝ) := Real.exp (-cumIntensity ν t)
  let P (x : ℝ) := a + ∑ i, c i * x ^ p i
  let F (i : Fin m) (t : ℝ) := c i * Real.exp (-(((p i : ℝ) + 1) * cumIntensity ν t))
  let f (t : ℝ) := a * E t + ∑ i, F i t
  have hF (i : Fin m) : IntegrableOn (F i) (Set.Ioi 0) :=
    (integrableOn_exp_neg_mul_cumIntensity hν hI
      (le_add_of_nonneg_left (Nat.cast_nonneg _))).const_mul _
  have hf : IntegrableOn f (Set.Ioi 0) :=
    (hI.const_mul _).add (integrable_finsetSum _ (fun i _ => hF i))
  have hfactor (t : ℝ) : f t = E t * P (E t) := by
    have hterm (i : Fin m) : F i t = E t * (c i * E t ^ p i) := by
      unfold F E
      rw [show -(((p i : ℝ) + 1) * cumIntensity ν t) =
        (p i : ℝ) * (-cumIntensity ν t) + (-cumIntensity ν t) by ring,
        Real.exp_add, Real.exp_nat_mul]
      ring
    simp only [f, P, hterm, mul_add, mul_sum]
    ring
  obtain ⟨hmap, hsurj⟩ := exp_neg_cumIntensity_surj_on_unit_interval hν
  have hnon : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    change 0 ≤ f t
    rw [hfactor]
    exact mul_nonneg (Real.exp_pos _).le (hP _ (hmap ht))
  obtain ⟨x, hx, hx'⟩ := hpos
  obtain ⟨t, ht, htx⟩ := hsurj hx
  have ht' : 0 < f t := by
    rw [hfactor, show E t = x from htx]
    exact mul_pos hx.1 hx'
  have hcontE : ContinuousOn E (Set.Ici 0) :=
    Real.continuous_exp.comp_continuousOn hν.continuousOn.neg
  have hcontP : Continuous P := by
    unfold P
    exact continuous_const.add (continuous_finsetSum _ fun i _ =>
      continuous_const.mul (continuous_id.pow _))
  have hcont : ContinuousOn f (Set.Ici 0) := by
    rw [show f = fun t => E t * P (E t) from funext hfactor]
    exact hcontE.mul (hcontP.comp_continuousOn hcontE)
  have hN := (hcont t (show t ∈ Set.Ici 0 from ht.le)).tendsto.eventually (lt_mem_nhds ht')
  change {u | 0 < f u} ∈ 𝓝[Set.Ici 0] t at hN
  obtain ⟨ε, hε, hlarge⟩ := Metric.mem_nhdsWithin_iff.mp hN
  have hsmall : Set.Ioo t (t + ε) ⊆ Function.support f ∩ Set.Ioi 0 := by
    intro u hu
    have hu₀ : 0 < u := ht.trans hu.1
    have hball : u ∈ Metric.ball t ε := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hu.1)]
      linarith only [hu.2]
    exact ⟨ne_of_gt (hlarge ⟨hball, hu₀.le⟩), hu₀⟩
  have hJ : 0 < ∫ t in Set.Ioi 0, f t := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae hnon hf]
    have hv : 0 < volume (Set.Ioo t (t + ε)) := by
      rw [Real.volume_Ioo, add_sub_cancel_left]
      exact ENNReal.ofReal_pos.mpr hε
    exact hv.trans_le (measure_mono hsmall)
  change 0 < ∫ t in Set.Ioi 0, a * E t + ∑ i, F i t at hJ
  rw [integral_add (hI.const_mul _) (integrable_finsetSum _ (fun i _ => hF i)),
    integral_finsetSum _ (fun i _ => hF i)] at hJ
  simpa only [F, E, integral_const_mul, clockLaplace, one_mul] using hJ

private noncomputable def unitCellEndpoint (n e : ℕ) : ℝ := 1 - (e : ℝ) / (n + 1 : ℕ)

private noncomputable def unitCellIndex (n : ℕ) (x : ℝ) : ℕ :=
  min n ⌊(1 - x) * (n + 1 : ℕ)⌋₊

private theorem unitCellIndex_le (n : ℕ) (x : ℝ) : unitCellIndex n x ≤ n := min_le_left ..

private theorem unitCell_contains {x : ℝ} (hx : x ∈ Set.Icc 0 1) (n : ℕ) :
    unitCellEndpoint n (unitCellIndex n x + 1) ≤ x ∧
      x ≤ unitCellEndpoint n (unitCellIndex n x) := by
  let N : ℝ := (n + 1 : ℕ)
  let y := (1 - x) * N
  have hN : 0 < N := by unfold N; positivity
  have hy : 0 ≤ y := mul_nonneg (sub_nonneg.mpr hx.2) hN.le
  have hyN : y ≤ N := by
    apply mul_le_of_le_one_left hN.le
    linarith only [hx.1]
  have hlo : (unitCellIndex n x : ℝ) ≤ y := by
    exact (Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.floor_le hy)
  have hhi : y ≤ (unitCellIndex n x : ℝ) + 1 := by
    change y ≤ (↑(min n ⌊y⌋₊) : ℝ) + 1
    by_cases h : ⌊y⌋₊ ≤ n
    · rw [min_eq_right h]
      exact (Nat.lt_floor_add_one y).le
    · rw [min_eq_left (by omega)]
      simpa only [N, Nat.cast_add, Nat.cast_one] using hyN
  change 1 - ((unitCellIndex n x + 1 : ℕ) : ℝ) / N ≤ x ∧
    x ≤ 1 - (unitCellIndex n x : ℝ) / N
  constructor
  · rw [Nat.cast_add, Nat.cast_one]
    have hh := (le_div_iff₀ hN).mpr hhi
    linarith only [hh]
  · have hh := (div_le_iff₀ hN).mpr hlo
    linarith only [hh]

private theorem unitCellWidth (n e : ℕ) :
    unitCellEndpoint n e - unitCellEndpoint n (e + 1) = 1 / ((n + 1 : ℕ) : ℝ) := by
  unfold unitCellEndpoint
  rw [Nat.cast_add e 1, Nat.cast_one]
  ring

private theorem tendsto_unitCell_upper_lower {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    Tendsto (fun n => unitCellEndpoint n (unitCellIndex n x)) atTop (𝓝 x) ∧
      Tendsto (fun n => unitCellEndpoint n (unitCellIndex n x + 1)) atTop (𝓝 x) := by
  have hz : Tendsto (fun n : ℕ => 1 / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 (0 : ℝ)) := by
    simpa only [Nat.cast_add, Nat.cast_one] using tendsto_one_div_add_atTop_nhds_zero_nat
  constructor
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (show Tendsto (fun n : ℕ => x + 1 / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 x) by
        simpa only [add_zero] using tendsto_const_nhds.add hz)
    · exact fun n => (unitCell_contains hx n).2
    · intro n
      linarith only [(unitCell_contains hx n).1, unitCellWidth n (unitCellIndex n x)]
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le
      (show Tendsto (fun n : ℕ => x - 1 / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 x) by
        simpa only [sub_zero] using tendsto_const_nhds.sub hz) tendsto_const_nhds
    · intro n
      linarith only [(unitCell_contains hx n).2, unitCellWidth n (unitCellIndex n x)]
    · exact fun n => (unitCell_contains hx n).1

private noncomputable def unitCellAverage (r n e : ℕ) : ℝ :=
  (∑ k ∈ range r, (unitCellEndpoint n e) ^ k *
    (unitCellEndpoint n (e + 1)) ^ (r - 1 - k)) / r

private theorem unitCellAverage_eq (r n e : ℕ) :
    unitCellAverage r n e = ((n + 1 : ℕ) : ℝ) *
      ((unitCellEndpoint n e) ^ r - (unitCellEndpoint n (e + 1)) ^ r) / r := by
  have hN : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have h := geom_sum₂_mul (unitCellEndpoint n e) (unitCellEndpoint n (e + 1)) r
  rw [unitCellWidth] at h
  unfold unitCellAverage
  rw [← h, div_eq_mul_inv (1 : ℝ), one_mul]
  field_simp [hN]

private theorem tendsto_unitCellAverage {r : ℕ} (hr : 0 < r)
    {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    Tendsto (fun n => unitCellAverage r n (unitCellIndex n x)) atTop (𝓝 (x ^ (r - 1))) := by
  obtain ⟨hup, hdown⟩ := tendsto_unitCell_upper_lower hx
  have hs : Tendsto (fun n : ℕ => ∑ k ∈ range r, (unitCellEndpoint n (unitCellIndex n x)) ^ k *
      (unitCellEndpoint n (unitCellIndex n x + 1)) ^ (r - 1 - k)) atTop
      (𝓝 (∑ k ∈ range r, x ^ k * x ^ (r - 1 - k))) := by
    exact tendsto_finsetSum _ fun k _ => (hup.pow _).mul (hdown.pow _)
  have h := hs.div_const (r : ℝ)
  rw [geom_sum₂_self, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hr.ne')] at h
  exact h

private theorem unitCellEndpoint_zero (n : ℕ) : unitCellEndpoint n 0 = 1 := by
  simp [unitCellEndpoint]

private theorem unitCellEndpoint_last (n : ℕ) : unitCellEndpoint n (n + 1) = 0 := by
  unfold unitCellEndpoint
  rw [div_self (by positivity), sub_self]

private theorem unitCellEndpoint_pos (n e : ℕ) (he : e ≤ n) :
    0 < unitCellEndpoint n e := by
  apply sub_pos.mpr ((div_lt_one (by positivity)).mpr _)
  exact_mod_cast (show e < n + 1 by omega)

private theorem unitCellAverage_sum (n : ℕ) {r : ℕ} (hr : 0 < r) :
    ∑ e ∈ range (n + 1), unitCellAverage r n e = ((n + 1 : ℕ) : ℝ) / r := by
  simp_rw [unitCellAverage_eq, mul_div_assoc]
  rw [← mul_sum, ← sum_div, Finset.sum_range_sub' (fun e => (unitCellEndpoint n e) ^ r),
    unitCellEndpoint_zero, unitCellEndpoint_last, one_pow, zero_pow hr.ne', sub_zero, mul_one_div]

private theorem unitCell_exact_epoch {m : ℕ} (r : Fin m → ℕ) (hr : ∀ i, 0 < r i)
    (n : ℕ) (w : ℕ → ℝ) (hw : ∀ e ≤ n, 0 < w e) :
    ∃ c a : ℕ → ℝ, IsEpochSchedule n c a ∧ ∀ i : Fin m,
      clockLaplace (piecewiseSize n c a) (r i) =
        ∑ e ∈ range (n + 1), w e * unitCellAverage (r i) n e := by
  let N : ℝ := (n + 1 : ℕ)
  let a (e : ℕ) := N * w e
  let z := unitCellEndpoint n
  let x (e : ℕ) := -Real.log (z e)
  have ha (e : ℕ) (he : e ≤ n) : 0 < a e := mul_pos (by unfold N; positivity) (hw e he)
  have hx0 : x 0 = 0 := by simp [x, z, unitCellEndpoint_zero]
  have hx (e : ℕ) (he : e < n) : x e < x (e + 1) := by
    have hpos : 0 < z (e + 1) := unitCellEndpoint_pos n _ (by omega)
    have hlt : z (e + 1) < z e :=
      sub_pos.mp (by rw [unitCellWidth]; positivity)
    exact neg_lt_neg (Real.log_lt_log hpos hlt)
  let c := gridChangePoint x a
  have hs := isEpochSchedule_gridChangePoint hx ha
  refine ⟨c, a, hs, fun i => ?_⟩
  rw [clockLaplace_piecewiseSize hs (by exact_mod_cast hr i), mul_sum]
  apply sum_congr rfl
  intro e he
  have he' : e ≤ n := Nat.le_of_lt_succ (mem_range.mp he)
  have hexp (k : ℕ) (hk : k ≤ n) :
      Real.exp (-((r i : ℝ) * x k)) = z k ^ r i := by
    have hz : 0 < z k := unitCellEndpoint_pos n k hk
    rw [← Real.exp_log hz, ← Real.exp_nat_mul]
    congr 1
    simp [x, z]
  have hepoch : epochWeight n (epochIntensity c a) (r i) e = z e ^ r i - z (e + 1) ^ r i := by
    rw [epochWeight_congr (fun j hj => epochIntensity_gridChangePoint hx0 ha hj) _ he']
    unfold epochWeight
    split_ifs with h
    · rw [hexp e he', hexp (e + 1) (by omega)]
    · have heq : e = n := by omega
      rw [heq, hexp n le_rfl, show z (n + 1) = 0 from unitCellEndpoint_last n,
        zero_pow (hr i).ne', sub_zero]
  rw [hepoch, unitCellAverage_eq]
  unfold a N z
  ring

private theorem sum_weighted_unitCellAverage {ι : Type*} [Fintype ι] (n : ℕ) (r : ℕ)
    (z : ι → ℝ) (w : ι → ℝ) :
    (∑ e ∈ range (n + 1),
      (∑ j, if unitCellIndex n (z j) = e then w j else 0) * unitCellAverage r n e) =
      ∑ j, w j * unitCellAverage r n (unitCellIndex n (z j)) := by
  classical
  simp_rw [sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [sum_ite_eq, ite_eq_left (mem_range.mpr (Nat.lt_succ_of_le (unitCellIndex_le n _)))]

private theorem unitCell_sum_with_background {m : ℕ} {ι : Type*} [Fintype ι]
    {r : Fin m → ℕ} (hr : ∀ i, 0 < r i) (n : ℕ)
    (v : Fin m → ℝ) (z : Fin m → ℝ) (w : ι → ℝ) (s : ι → ℝ)
    (hv : ∀ j, 0 < v j) (hw : ∀ j, 0 ≤ w j) :
    ∃ c a : ℕ → ℝ, IsEpochSchedule n c a ∧
      ∀ i : Fin m, clockLaplace (piecewiseSize n c a) (r i) =
        (1 / ((n + 1 : ℕ) : ℝ)) / r i +
        (∑ j, v j * unitCellAverage (r i) n (unitCellIndex n (z j))) +
        (∑ j, w j * unitCellAverage (r i) n (unitCellIndex n (s j))) := by
  classical
  let weight (e : ℕ) : ℝ := 1 / (((n + 1 : ℕ) : ℝ) ^ 2) +
    (∑ j, if unitCellIndex n (z j) = e then v j else 0) +
    (∑ j, if unitCellIndex n (s j) = e then w j else 0)
  have hp (e : ℕ) (_he : e ≤ n) : 0 < weight e := by
    have h₁ : 0 < (1 : ℝ) / (((n + 1 : ℕ) : ℝ) ^ 2) := by positivity
    have h₂ : 0 ≤ ∑ j, if unitCellIndex n (z j) = e then v j else 0 :=
      sum_nonneg (fun j _ => by split_ifs <;> first | exact (hv j).le | exact le_rfl)
    have h₃ : 0 ≤ ∑ j, if unitCellIndex n (s j) = e then w j else 0 :=
      sum_nonneg (fun j _ => by split_ifs <;> first | exact hw j | exact le_rfl)
    dsimp [weight]
    linarith only [h₁, h₂, h₃]
  obtain ⟨c, a, hs, h⟩ := unitCell_exact_epoch r hr n weight hp
  refine ⟨c, a, hs, fun i => ?_⟩
  rw [h i]
  simp only [weight, add_mul, sum_add_distrib, ← mul_sum, unitCellAverage_sum n (hr i)]
  rw [sum_weighted_unitCellAverage, sum_weighted_unitCellAverage]
  have hN : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp [hN]

/-- Source: myers_fefferman_patterson2008, secs. 3–5. -/
theorem exists_positive_epochs_of_finite_clock_atoms {m : ℕ} {ι : Type*} [Fintype ι]
    (r : Fin m → ℕ) (hr : ∀ i, 0 < r i)
    (z : Fin m → ℝ) (s : ι → ℝ) (v : Fin m → ℝ) (w : ι → ℝ)
    (hz : ∀ j, z j ∈ Set.Icc 0 1) (hs : ∀ j, s j ∈ Set.Icc 0 1)
    (hv : ∀ j, 0 < v j) (hw : ∀ j, 0 ≤ w j)
    (hdet : (Matrix.of fun i j : Fin m => z j ^ (r i - 1)).det ≠ 0) :
    ∃ (n : ℕ) (c a : ℕ → ℝ), IsEpochSchedule n c a ∧
      ∀ i : Fin m, clockLaplace (piecewiseSize n c a) (r i) =
        (∑ j, v j * z j ^ (r i - 1)) + (∑ j, w j * s j ^ (r i - 1)) := by
  let W (n : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
    .of fun i j => unitCellAverage (r i) n (unitCellIndex n (z j))
  let W₀ : Matrix (Fin m) (Fin m) ℝ := .of fun i j => z j ^ (r i - 1)
  let y (n : ℕ) (i : Fin m) := (1 / ((n + 1 : ℕ) : ℝ)) / r i +
    (∑ j, v j * unitCellAverage (r i) n (unitCellIndex n (z j))) +
    (∑ j, w j * unitCellAverage (r i) n (unitCellIndex n (s j)))
  let y₀ (i : Fin m) := (∑ j, v j * z j ^ (r i - 1)) + (∑ j, w j * s j ^ (r i - 1))
  have hW : Tendsto W atTop (𝓝 W₀) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    exact tendsto_unitCellAverage (hr i) (hz j)
  have hy : Tendsto y atTop (𝓝 y₀) := by
    apply tendsto_pi_nhds.mpr
    intro i
    have hb : Tendsto (fun n : ℕ => (1 / ((n + 1 : ℕ) : ℝ)) / r i) atTop (𝓝 0) := by
      simpa only [Nat.cast_add, Nat.cast_one, zero_div] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).div_const (r i : ℝ)
    have hv' := tendsto_finsetSum univ (fun j _ =>
      tendsto_const_nhds.mul (tendsto_unitCellAverage (hr i) (hz j)) (f := fun _ : ℕ => v j))
    have hw' := tendsto_finsetSum univ (fun j _ =>
      tendsto_const_nhds.mul (tendsto_unitCellAverage (hr i) (hs j)) (f := fun _ : ℕ => w j))
    simpa only [zero_add] using (hb.add hv').add hw'
  obtain ⟨n, b, hb, hby⟩ :=
    (eventually_exists_positive_moment_correction_of_tendsto hW hdet hy v hv).exists
  obtain ⟨c, a, ha, hag⟩ := unitCell_sum_with_background hr n (v + b) z w s hb hw
  refine ⟨n, c, a, ha, fun i => ?_⟩
  have hi := congrFun hby i
  change y n i + ∑ j, unitCellAverage (r i) n (unitCellIndex n (z j)) * b j = y₀ i at hi
  rw [hag i]
  change _ = y₀ i
  rw [← hi]
  simp only [Pi.add_apply, add_mul, sum_add_distrib, y]
  simp_rw [mul_comm (unitCellAverage (r i) n _) (b _)]
  abel

/-- Source: myers_fefferman_patterson2008, secs. 3–5. -/
def neutralMonomialCurve {m : ℕ} (p : Fin m → ℕ) (x : ℝ) : Fin m → ℝ :=
  fun i => x ^ p i

/-- Source: myers_fefferman_patterson2008, secs. 3–5. -/
theorem exists_positive_epochs_of_interior_clock_curve {m : ℕ}
    (p : Fin m → ℕ) (hp : ∀ i, 0 < p i) (hinj : Function.Injective p)
    {A : ℝ} (hA : 0 < A) {y : Fin m → ℝ}
    (hy : y ∈ interior (convexHull ℝ (neutralMonomialCurve p '' Set.Icc 0 1))) :
    ∃ (n : ℕ) (c a : ℕ → ℝ), IsEpochSchedule n c a ∧
      clockLaplace (piecewiseSize n c a) 1 = A ∧
      ∀ i : Fin m, clockLaplace (piecewiseSize n c a) ((p i : ℝ) + 1) = A * y i := by
  let rates : Fin (m + 1) → ℕ := Fin.cons 1 (fun i => p i + 1)
  let z (j : Fin (m + 1)) : ℝ := (1 / 2 : ℝ) ^ (j : ℕ)
  let v (_j : Fin (m + 1)) : ℝ := 1 / (m + 1 : ℕ)
  have hv₀ : ∀ j, 0 < v j := by intro j; unfold v; positivity
  have hv₁ : ∑ j, v j = 1 := by simp [v, div_eq_mul_inv]; field_simp
  have hz (j : Fin (m + 1)) : z j ∈ Set.Icc 0 1 :=
    ⟨pow_nonneg (by norm_num) _, pow_le_one₀ (by norm_num) (by norm_num)⟩
  obtain ⟨e, _, _, ι, inst, w, f, hw, hf, hmass, he, hy'⟩ :=
    interior_convexHull_exists_prescribed_atoms hy v (neutralMonomialCurve p ∘ z) hv₀ hv₁
  choose s hs hfs using hf
  have hr (i : Fin (m + 1)) : 0 < rates i := by
    refine Fin.cases ?_ (fun j => ?_) i
    · exact Nat.one_pos
    · simp [rates]
  have hpowerZero : rates 0 - 1 = 0 := rfl
  have hpowerSucc (i : Fin m) : rates i.succ - 1 = p i := by simp [rates]
  have hinj' : Function.Injective (fun i => rates i - 1) := by
    intro i j
    refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
    · intro _; rfl
    · change rates 0 - 1 = rates j'.succ - 1 → _
      rw [hpowerZero, hpowerSucc]
      exact fun h => ((hp j').ne' h.symm).elim
    · change rates i'.succ - 1 = rates 0 - 1 → _
      rw [hpowerSucc, hpowerZero]
      exact fun h => ((hp i').ne' h).elim
    · change rates i'.succ - 1 = rates j'.succ - 1 → _
      rw [hpowerSucc, hpowerSucc]
      exact fun h => congrArg Fin.succ (hinj h)
  have hd : (Matrix.of fun i j : Fin (m + 1) => z j ^ (rates i - 1)).det ≠ 0 :=
    det_monomial_clock_geometric_ne_zero _ hinj' (by norm_num) (by norm_num)
  obtain ⟨n, c, a, hsa, h⟩ := exists_positive_epochs_of_finite_clock_atoms rates hr z s
    (fun j => A * (e * v j)) (fun j => A * w j) hz hs
    (fun j => mul_pos hA (he j)) (fun j => mul_nonneg hA.le (hw j)) hd
  refine ⟨n, c, a, hsa, ?_, fun i => ?_⟩
  · have h₀ := h 0
    simp only [hpowerZero, pow_zero, mul_one] at h₀
    simp only [← mul_sum, ← mul_add] at h₀ hmass
    rw [hmass, mul_one] at h₀
    simpa [rates] using h₀
  · have hi := congrFun hy' i
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply,
      neutralMonomialCurve] at hi
    have h₀ := h i.succ
    rw [hpowerSucc] at h₀
    simp only [show rates i.succ = p i + 1 by simp [rates], Nat.cast_add, Nat.cast_one] at h₀
    rw [h₀, ← hi]
    simp_rw [← hfs, neutralMonomialCurve, mul_assoc]
    simp only [← mul_sum, ← mul_add]

private theorem affineSpan_neutral_curve_open_eq_top {m : ℕ} (p : Fin m → ℕ)
    (hp : ∀ i, 0 < p i) (hinj : Function.Injective p) :
    affineSpan ℝ (neutralMonomialCurve p '' Set.Ioo 0 1) = ⊤ := by
  let q : ℝ := 1 / 2
  let r : Fin (m + 1) → ℕ := Fin.cons 0 p
  let x (j : Fin (m + 1)) := q * q ^ (j : ℕ)
  let z (j : Fin (m + 1)) := neutralMonomialCurve p (x j)
  let M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := .of fun i j => x j ^ r i
  let B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := .of fun i j => (q ^ (j : ℕ)) ^ r i
  have hq : 0 < q := by norm_num [q]
  have hq' : q < 1 := by norm_num [q]
  have hr : Function.Injective r := by
    intro i j
    refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
    · intro _; rfl
    · intro h
      exact ((hp j').ne' (show 0 = p j' from h).symm).elim
    · intro h
      exact ((hp i').ne' (show p i' = 0 from h)).elim
    · exact fun h => congrArg Fin.succ (hinj (show p i' = p j' from h))
  have hM : M = Matrix.diagonal (fun i => q ^ r i) * B := by
    ext i j
    rw [Matrix.diagonal_mul]
    change (q * q ^ (j : ℕ)) ^ r i = _
    rw [mul_pow]
    rfl
  have hdet : M.det ≠ 0 := by
    rw [hM, Matrix.det_mul, Matrix.det_diagonal]
    exact mul_ne_zero (prod_ne_zero_iff.mpr (fun i _ => (pow_pos hq (r i)).ne'))
      (det_monomial_clock_geometric_ne_zero _ hr hq hq')
  have hAffine : AffineIndependent ℝ z := by
    apply affineIndependent_iff.mpr
    intro S w hw hsum j hj
    let w' (k : Fin (m + 1)) := if k ∈ S then w k else 0
    have hvec : M *ᵥ w' = 0 := by
      funext i
      change (∑ k, x k ^ r i * w' k) = 0
      simp_rw [w', mul_ite, mul_zero]
      rw [← sum_filter, filter_mem_eq_inter, Finset.univ_inter]
      refine Fin.cases ?_ (fun i' => ?_) i
      · simpa [r] using hw
      · have hi := congrFun hsum i'
        simpa [r, z, neutralMonomialCurve, Finset.sum_apply, mul_comm] using hi
    have hi := congrArg (fun u => M⁻¹ *ᵥ u) hvec
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet),
      Matrix.one_mulVec, Matrix.mulVec_zero] at hi
    simpa [w', hj] using congrFun hi j
  have hspan : affineSpan ℝ (Set.range z) = ⊤ :=
    hAffine.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp)
  have hsubset : Set.range z ⊆ neutralMonomialCurve p '' Set.Ioo 0 1 := by
    rintro _ ⟨j, rfl⟩
    refine ⟨x j, ⟨mul_pos hq (pow_pos hq _), ?_⟩, rfl⟩
    exact (mul_le_of_le_one_right hq.le (pow_le_one₀ hq.le hq'.le)).trans_lt hq'
  apply top_unique
  rw [← hspan]
  exact affineSpan_mono ℝ hsubset

private theorem continuousLinearMap_apply_sum_coordinates {m : ℕ}
    (ℓ : (Fin m → ℝ) →L[ℝ] ℝ) (v : Fin m → ℝ) :
    ℓ v = ∑ i, v i * ℓ (Pi.single i 1) := by
  classical
  have h : (∑ i, v i • Pi.single i (1 : ℝ)) = v := by
    simp only [← Pi.single_smul', smul_eq_mul, mul_one]
    funext j
    rw [Finset.sum_apply, Finset.sum_eq_single j]
    · simp
    · intro k _ hk
      simp [Ne.symm hk]
    · simp
  calc
    _ = ℓ (∑ i, v i • Pi.single i (1 : ℝ)) := congrArg ℓ h.symm
    _ = _ := by simp

/-- Source: myers_fefferman_patterson2008, secs. 3–5. -/
theorem interior_clock_curve_of_strict_polynomial_support {m : ℕ}
    (p : Fin m → ℕ) (hp : ∀ i, 0 < p i) (hinj : Function.Injective p)
    (y : Fin m → ℝ)
    (hstrict : ∀ (a : ℝ) (c : Fin m → ℝ),
      (∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ a + ∑ i, c i * x ^ p i) →
      (∃ x ∈ Set.Ioo (0 : ℝ) 1, 0 < a + ∑ i, c i * x ^ p i) →
      0 < a + ∑ i, c i * y i) :
    y ∈ interior (convexHull ℝ (neutralMonomialCurve p '' Set.Icc 0 1)) := by
  let S := neutralMonomialCurve p '' Set.Icc 0 1
  have hspan := affineSpan_neutral_curve_open_eq_top p hp hinj
  have hspanS : affineSpan ℝ S = ⊤ := by
    apply top_unique
    have hsubset : neutralMonomialCurve p '' Set.Ioo 0 1 ⊆ S :=
      Set.image_mono Ioo_subset_Icc_self
    rw [← hspan]
    exact affineSpan_mono ℝ hsubset
  have hI : (interior (convexHull ℝ S)).Nonempty :=
    interior_convexHull_nonempty_iff_affineSpan_eq_top.mpr hspanS
  by_contra hn
  obtain ⟨ℓ, hℓ, hmax⟩ :=
    geometric_hahn_banach_of_nonempty_interior_point (convex_convexHull ℝ S) hn hI
  have hmax' (x : ℝ) (hx : x ∈ Set.Ioo 0 1) : ℓ (neutralMonomialCurve p x) ≤ ℓ y :=
    hmax _ (subset_convexHull ℝ S ⟨x, Ioo_subset_Icc_self hx, rfl⟩)
  have hlt : ∃ x ∈ Set.Ioo 0 1, ℓ (neutralMonomialCurve p x) < ℓ y := by
    by_contra! hn'
    let P : AffineSubspace ℝ (Fin m → ℝ) :=
      (affineSpan ℝ ({ℓ y} : Set ℝ)).comap ℓ.toLinearMap.toAffineMap
    have hP : neutralMonomialCurve p '' Set.Ioo 0 1 ⊆ P := by
      rintro _ ⟨x, hx, rfl⟩
      apply AffineSubspace.mem_comap.mpr
      exact (AffineSubspace.mem_affineSpan_singleton ℝ ℝ).mpr ((hmax' x hx).antisymm (hn' x hx))
    have hall (v : Fin m → ℝ) : ℓ v = ℓ y := by
      have ht : (⊤ : AffineSubspace ℝ (Fin m → ℝ)) ≤ P := by
        rw [← hspan]
        exact affineSpan_le.mpr hP
      have hv : v ∈ P := ht trivial
      exact (AffineSubspace.mem_affineSpan_singleton ℝ ℝ).mp (AffineSubspace.mem_comap.mp hv)
    apply hℓ
    ext v
    simpa using (hall v).trans (hall 0).symm
  let c (i : Fin m) := -ℓ (Pi.single i 1)
  have he (v : Fin m → ℝ) : ℓ y + ∑ i, c i * v i = ℓ y - ℓ v := by
    rw [continuousLinearMap_apply_sum_coordinates ℓ v, sub_eq_add_neg, ← sum_neg_distrib]
    congr 1
    apply sum_congr rfl
    intro i _
    simp [c, mul_comm]
  have hnon (x : ℝ) (hx : x ∈ Set.Ioo 0 1) : 0 ≤ ℓ y + ∑ i, c i * x ^ p i := by
    change 0 ≤ ℓ y + ∑ i, c i * (neutralMonomialCurve p x) i
    rw [he]
    exact sub_nonneg.mpr (hmax' x hx)
  obtain ⟨x, hx, hxl⟩ := hlt
  have hpos : 0 < ℓ y + ∑ i, c i * x ^ p i := by
    change 0 < ℓ y + ∑ i, c i * (neutralMonomialCurve p x) i
    rw [he]
    exact sub_pos.mpr hxl
  have := hstrict (ℓ y) c hnon ⟨x, hx, hpos⟩
  rw [he, sub_self] at this
  exact lt_irrefl _ this

/-- Source: myers_fefferman_patterson2008, secs. 3–5. -/
theorem neutral_clock_normalized_mem_interior {m : ℕ}
    (p : Fin m → ℕ) (hp : ∀ i, 0 < p i) (hinj : Function.Injective p)
    {ν : ℝ → ℝ} (hν : IsSizeFunction ν)
    (hI : IntegrableOn (fun t => Real.exp (-cumIntensity ν t)) (Set.Ioi 0)) :
    let A := clockLaplace ν 1
    0 < A ∧ (fun i => clockLaplace ν ((p i : ℝ) + 1) / A) ∈
      interior (convexHull ℝ (neutralMonomialCurve p '' Set.Icc 0 1)) := by
  let A := clockLaplace ν 1
  have hA : 0 < A := by
    have h := neutral_clock_strict_polynomial_support hν hI p (fun _ => 0) 1
      (by simp) (by exact ⟨1 / 2, by norm_num, by simp⟩)
    simpa [A] using h
  refine ⟨hA, interior_clock_curve_of_strict_polynomial_support p hp hinj _ ?_⟩
  intro a c hnon hpos
  have h := neutral_clock_strict_polynomial_support hν hI p c a hnon hpos
  change 0 < a + ∑ i, c i * (clockLaplace ν ((p i : ℝ) + 1) / A)
  apply pos_of_mul_pos_right _ hA.le
  have he : A * (a + ∑ i, c i * (clockLaplace ν ((p i : ℝ) + 1) / A)) =
      a * A + ∑ i, c i * clockLaplace ν ((p i : ℝ) + 1) := by
    rw [mul_add, mul_comm A a, mul_sum]
    congr 1
    apply sum_congr rfl
    intro i _
    field_simp [hA.ne']
  rw [he]
  exact h

/-- Source: myers_fefferman_patterson2008, secs. 3–5. -/
theorem exists_positive_epochs_clock_curve_iff {m : ℕ}
    (p : Fin m → ℕ) (hp : ∀ i, 0 < p i) (hinj : Function.Injective p)
    (A : ℝ) (y : Fin m → ℝ) :
    (∃ (n : ℕ) (c a : ℕ → ℝ), IsEpochSchedule n c a ∧
      clockLaplace (piecewiseSize n c a) 1 = A ∧
      ∀ i : Fin m, clockLaplace (piecewiseSize n c a) ((p i : ℝ) + 1) = A * y i) ↔
    0 < A ∧ y ∈ interior (convexHull ℝ (neutralMonomialCurve p '' Set.Icc 0 1)) := by
  constructor
  · rintro ⟨n, c, a, hs, hA, hy⟩
    have hI := (integral_exp_neg_cumIntensity_piecewiseSize hs (one_pos : (0 : ℝ) < 1)).1
    simp only [one_mul] at hI
    have hc := neutral_clock_normalized_mem_interior p hp hinj (isSizeFunction_piecewiseSize hs) hI
    dsimp only at hc
    rw [hA] at hc
    have hfun : (fun i => clockLaplace (piecewiseSize n c a) ((p i : ℝ) + 1) / A) = y := by
      funext i
      rw [hy i, mul_div_cancel_left₀ _ hc.1.ne']
    exact ⟨hc.1, hfun ▸ hc.2⟩
  · rintro ⟨hA, hy⟩
    exact exists_positive_epochs_of_interior_clock_curve p hp hinj hA hy

/-- Source: myers_fefferman_patterson2008, secs. 3–5. -/
theorem interior_clock_curve_iff_strict_polynomial_support {m : ℕ}
    (p : Fin m → ℕ) (hp : ∀ i, 0 < p i) (hinj : Function.Injective p)
    (y : Fin m → ℝ) :
    y ∈ interior (convexHull ℝ (neutralMonomialCurve p '' Set.Icc 0 1)) ↔
    ∀ (a : ℝ) (c : Fin m → ℝ),
      (∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ a + ∑ i, c i * x ^ p i) →
      (∃ x ∈ Set.Ioo (0 : ℝ) 1, 0 < a + ∑ i, c i * x ^ p i) →
      0 < a + ∑ i, c i * y i := by
  refine ⟨?_, interior_clock_curve_of_strict_polynomial_support p hp hinj y⟩
  intro hy b w hn hpos
  obtain ⟨n, c, a, hs, hA, hm⟩ := exists_positive_epochs_of_interior_clock_curve p hp hinj
    (by norm_num : (0 : ℝ) < 1) hy
  have hI := (integral_exp_neg_cumIntensity_piecewiseSize hs (one_pos : (0 : ℝ) < 1)).1
  simp only [one_mul] at hI
  have h := neutral_clock_strict_polynomial_support
    (isSizeFunction_piecewiseSize hs) hI p w b hn hpos
  simpa only [hA, hm, mul_one, one_mul] using h

/-- Source: wakeley2009, sec. 3.2. -/
def kingmanMomentPower {m : ℕ} (i : Fin m) : ℕ := (i.val + 3).choose 2 - 1

private theorem strictMono_shifted_choose_two : StrictMono (fun j : ℕ => (j + 3).choose 2) := by
  apply strictMono_nat_of_lt_succ
  intro j
  change (j + 3).choose 2 < (j + 1 + 3).choose 2
  rw [show j + 1 + 3 = (j + 3) + 1 by omega, Nat.choose_succ_succ' (j + 3) 1,
    Nat.choose_one_right]
  change (j + 3).choose 2 < j + 3 + (j + 3).choose 2
  omega

private theorem shifted_choose_two_ge_three (j : ℕ) : 3 ≤ (j + 3).choose 2 := by
  have h := strictMono_shifted_choose_two.monotone (Nat.zero_le j)
  change (0 + 3).choose 2 ≤ (j + 3).choose 2 at h
  simpa [Nat.choose] using h

/-- Source: wakeley2009, sec. 3.2; myers_fefferman_patterson2008, secs. 3–5. -/
theorem exists_positive_epochs_kingman_moments_iff {m : ℕ} (A : ℝ) (y : Fin m → ℝ) :
    (∃ (n : ℕ) (c a : ℕ → ℝ), IsEpochSchedule n c a ∧
      clockLaplace (piecewiseSize n c a) 1 = A ∧
      ∀ i : Fin m, clockLaplace (piecewiseSize n c a) (coalRate (i.val + 3)) = A * y i) ↔
    0 < A ∧
      y ∈ interior (convexHull ℝ (neutralMonomialCurve kingmanMomentPower '' Set.Icc 0 1)) := by
  have hp (i : Fin m) : 0 < kingmanMomentPower i := by
    have := shifted_choose_two_ge_three i.val
    unfold kingmanMomentPower
    omega
  have hmono : StrictMono (kingmanMomentPower : Fin m → ℕ) := by
    intro i j hij
    have hi := shifted_choose_two_ge_three i.val
    have h := strictMono_shifted_choose_two (show i.val < j.val from hij)
    change (i.val + 3).choose 2 < (j.val + 3).choose 2 at h
    unfold kingmanMomentPower
    omega
  have hrate (i : Fin m) : (kingmanMomentPower i : ℝ) + 1 = (coalRate (i.val + 3) : ℝ) := by
    rw [coalRate_cast_eq_choose]
    unfold kingmanMomentPower
    have hi := shifted_choose_two_ge_three i.val
    rw [Nat.cast_sub (by omega : 1 ≤ (i.val + 3).choose 2), Nat.cast_one, sub_add_cancel]
  simpa only [hrate] using exists_positive_epochs_clock_curve_iff
    kingmanMomentPower hp hmono.injective A y

end Rhone.Statistics.Identifiability
