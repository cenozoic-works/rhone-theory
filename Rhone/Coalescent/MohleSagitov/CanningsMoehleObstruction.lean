/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.MohleLimit
public import Rhone.Coalescent.ScalingLimits.WrightFisherGenealogyFiniteDim

/-!
# Heavy-tailed Cannings Moehle-ratio obstruction and two-phase varying-size Moran semigroup

1. An explicit exchangeable sweep Cannings sequence (`halfSweepCannings m`, population size
   `2 m`) whose Moehle ratio `tripleCoalProb / pairCoalProb = (m - 2) / (2 m - 2)` tends to
   `1 / 2 ≠ 0` (general Cannings models do not converge to Kingman without the Moehle
   condition).
2. A two-phase varying-size Moran ancestral semigroup limit with operational time
   `t1 / ν1^2 + t2 / ν2^2` (stepping-stone verification of the `ν^{-2}` clock in
   freund2020, Prop. 2.6, p. 7).

Source: mohle_sagitov2001, Thm 2.1; freund2020, Prop. 2.6, p. 7. -/

@[expose] public section

namespace Rhone.Coalescent

open Finset Filter Topology MarkovChain

section HalfSweepObstruction

/-- Offspring vector on `2 m` gene copies under permutation `σ`: one parent receives `m`
    offspring, `m - 1` parents receive `0`, and `m` parents receive `1`. -/
def halfSweepOffspring (m : ℕ) (σ : Equiv.Perm (Fin (2 * m))) (k : Fin (2 * m)) : ℕ :=
  if (σ k).val = 0 then m else if (σ k).val < m then 0 else 1

theorem sum_halfSweepOffspring (m : ℕ) (hm : 1 ≤ m)
    (σ : Equiv.Perm (Fin (2 * m))) :
    ∑ k : Fin (2 * m), halfSweepOffspring m σ k = 2 * m := by
  have hbij : ∑ k : Fin (2 * m), halfSweepOffspring m σ k =
      ∑ j : Fin (2 * m), if j.val = 0 then m else if j.val < m then 0 else 1 :=
    Fintype.sum_equiv σ _ _ fun _ => rfl
  rw [hbij]
  let z0 : Fin (2 * m) := ⟨0, by omega⟩
  rw [← Finset.add_sum_erase _ _ (mem_univ z0)]
  have h0 : (if z0.val = 0 then m else if z0.val < m then 0 else 1) = m := by simp [z0]
  rw [h0]
  have hrest : ∑ j ∈ univ.erase z0, (if j.val = 0 then m else if j.val < m then 0 else 1) =
      ∑ j ∈ univ.filter (fun j : Fin (2 * m) => m ≤ j.val), 1 := by
    have hsub : (univ.erase z0).filter (fun j : Fin (2 * m) => ¬ j.val < m) =
        univ.filter (fun j : Fin (2 * m) => m ≤ j.val) := by
      ext j
      simp only [mem_filter, mem_erase, mem_univ, true_and, and_true, not_lt]
      constructor
      · exact fun h => h.2
      · intro hle
        exact ⟨by intro h; rw [h] at hle; simp [z0] at hle; omega, hle⟩
    have hcon : ∑ j ∈ univ.erase z0, (if j.val = 0 then m else if j.val < m then 0 else 1) =
        ∑ j ∈ univ.erase z0, (if ¬ j.val < m then 1 else 0) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hne : j.val ≠ 0 := fun h => Finset.ne_of_mem_erase hj (Fin.ext h)
      simp only [hne, ↓reduceIte]
      by_cases hlt : j.val < m <;> simp [hlt]
    rw [hcon, ← Finset.sum_filter, hsub]
  rw [hrest, Finset.sum_const, smul_eq_mul, mul_one]
  have hcard : (univ.filter (fun j : Fin (2 * m) => m ≤ j.val)).card = m := by
    have hsplit : (univ.filter (fun j : Fin (2 * m) => j.val < m)).card +
        (univ.filter (fun j : Fin (2 * m) => m ≤ j.val)).card = 2 * m := by
      have hdisj : Disjoint (univ.filter (fun j : Fin (2 * m) => j.val < m))
          (univ.filter (fun j : Fin (2 * m) => m ≤ j.val)) :=
        Finset.disjoint_filter.2 fun _ _ h1 h2 => by omega
      rw [← Finset.card_union_of_disjoint hdisj]
      have hunion : univ.filter (fun j : Fin (2 * m) => j.val < m) ∪
          univ.filter (fun j : Fin (2 * m) => m ≤ j.val) = univ := by
        ext j
        simp only [mem_union, mem_filter, mem_univ, true_and, iff_true]
        exact lt_or_ge j.val m
      rw [hunion, card_univ, Fintype.card_fin]
    have hlt : (univ.filter (fun j : Fin (2 * m) => j.val < m)).card = m := by
      rw [Fin.card_filter_val_lt, min_eq_right (by omega)]
    omega
  rw [hcard]
  omega

/-- Exchangeable sweep Cannings model on `2 m` gene copies: a uniform permutation assigns
    `m` offspring to one parent, `0` to `m - 1` parents, and `1` to `m` parents. -/
noncomputable def halfSweepCannings (m : ℕ) (hm : 2 ≤ m) :
    CanningsModel (2 * m) (Equiv.Perm (Fin (2 * m))) where
  w _ := (Fintype.card (Equiv.Perm (Fin (2 * m))) : ℝ)⁻¹
  ν := halfSweepOffspring m
  w_nonneg _ := by positivity
  sum_w := by
    have hpos : (0 : ℝ) < Fintype.card (Equiv.Perm (Fin (2 * m))) :=
      Nat.cast_pos.mpr Fintype.card_pos
    rw [Finset.sum_const, card_univ, nsmul_eq_mul, mul_inv_cancel₀ hpos.ne']
  sum_ν σ := sum_halfSweepOffspring m (by omega) σ
  exchangeable τ f := Fintype.sum_equiv (Equiv.mulRight τ) _ _ fun _ => rfl

theorem halfSweepCannings_pairCount (m : ℕ) (hm : 2 ≤ m)
    (σ : Equiv.Perm (Fin (2 * m))) :
    (halfSweepCannings m hm).pairCount σ = m.descFactorial 2 := by
  unfold CanningsModel.pairCount
  change ∑ k : Fin (2 * m), (halfSweepOffspring m σ k).descFactorial 2 = m.descFactorial 2
  have hbij : ∑ k : Fin (2 * m), (halfSweepOffspring m σ k).descFactorial 2 =
      ∑ j : Fin (2 * m), (if j.val = 0 then m else if j.val < m then 0 else 1).descFactorial 2 :=
    Fintype.sum_equiv σ _ _ fun _ => rfl
  rw [hbij]
  let z0 : Fin (2 * m) := ⟨0, by omega⟩
  rw [Finset.sum_eq_single z0]
  · simp [z0]
  · intro j _ hj
    have hne : j.val ≠ 0 := fun h => hj (Fin.ext h)
    simp only [hne, ↓reduceIte]
    split_ifs <;> simp [Nat.descFactorial]
  · intro h; exact absurd (mem_univ z0) h

theorem halfSweepCannings_tripleCount (m : ℕ) (hm : 2 ≤ m)
    (σ : Equiv.Perm (Fin (2 * m))) :
    (halfSweepCannings m hm).tripleCount σ = m.descFactorial 3 := by
  unfold CanningsModel.tripleCount
  change ∑ k : Fin (2 * m), (halfSweepOffspring m σ k).descFactorial 3 = m.descFactorial 3
  have hbij : ∑ k : Fin (2 * m), (halfSweepOffspring m σ k).descFactorial 3 =
      ∑ j : Fin (2 * m), (if j.val = 0 then m else if j.val < m then 0 else 1).descFactorial 3 :=
    Fintype.sum_equiv σ _ _ fun _ => rfl
  rw [hbij]
  let z0 : Fin (2 * m) := ⟨0, by omega⟩
  rw [Finset.sum_eq_single z0]
  · simp [z0]
  · intro j _ hj
    have hne : j.val ≠ 0 := fun h => hj (Fin.ext h)
    simp only [hne, ↓reduceIte]
    split_ifs <;> simp [Nat.descFactorial]
  · intro h; exact absurd (mem_univ z0) h

theorem halfSweepCannings_pairCoalProb (m : ℕ) (hm : 2 ≤ m) :
    (halfSweepCannings m hm).pairCoalProb = ((m : ℝ) - 1) / (4 * (m : ℝ) - 2) := by
  rw [CanningsModel.pairCoalProb_eq_sum]
  simp_rw [halfSweepCannings_pairCount m hm]
  rw [← Finset.sum_mul, (halfSweepCannings m hm).sum_w, one_mul]
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hnum : ((m.descFactorial 2 : ℕ) : ℝ) = (m : ℝ) * ((m : ℝ) - 1) := by
    rw [Nat.descFactorial_succ, Nat.descFactorial_one, Nat.cast_mul, Nat.cast_sub (by omega)]
    push_cast; ring
  have hden : (((2 * m).descFactorial 2 : ℕ) : ℝ) = (2 * (m : ℝ)) * (2 * (m : ℝ) - 1) := by
    rw [Nat.descFactorial_succ, Nat.descFactorial_one, Nat.cast_mul, Nat.cast_sub (by omega)]
    push_cast; ring
  rw [hnum, hden]
  have hm0 : (m : ℝ) ≠ 0 := by linarith
  have h2m1 : 2 * (m : ℝ) - 1 ≠ 0 := by linarith
  have h4m2 : 4 * (m : ℝ) - 2 ≠ 0 := by linarith
  rw [div_eq_div_iff (mul_ne_zero (mul_ne_zero two_ne_zero hm0) h2m1) h4m2]
  ring

theorem halfSweepCannings_tripleCoalProb (m : ℕ) (hm : 2 ≤ m) :
    (halfSweepCannings m hm).tripleCoalProb = ((m : ℝ) - 2) / (4 * (2 * (m : ℝ) - 1)) := by
  rw [CanningsModel.tripleCoalProb_eq_sum]
  simp_rw [halfSweepCannings_tripleCount m hm]
  rw [← Finset.sum_mul, (halfSweepCannings m hm).sum_w, one_mul]
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hnum : ((m.descFactorial 3 : ℕ) : ℝ) = (m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) := by
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_one]
    push_cast [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_sub (by omega : 2 ≤ m)]
    ring
  have hden : (((2 * m).descFactorial 3 : ℕ) : ℝ) =
      (2 * (m : ℝ)) * (2 * (m : ℝ) - 1) * (2 * (m : ℝ) - 2) := by
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_one]
    push_cast [Nat.cast_sub (by omega : 1 ≤ 2 * m), Nat.cast_sub (by omega : 2 ≤ 2 * m)]
    ring
  rw [hnum, hden]
  have hm0 : (m : ℝ) ≠ 0 := by linarith
  have hm1 : (m : ℝ) - 1 ≠ 0 := by linarith
  have h2m1 : 2 * (m : ℝ) - 1 ≠ 0 := by linarith
  have h2m2 : 2 * (m : ℝ) - 2 ≠ 0 := by linarith
  field_simp; ring

/-- Formal Moehle-ratio obstruction: the exchangeable
    `halfSweepCannings` sequence has `tripleCoalProb / pairCoalProb -> 1 / 2 ≠ 0`, so
    general Cannings models fail the Kingman Moehle condition.
    Source: mohle_sagitov2001, Thm 2.1. -/
theorem halfSweepCannings_moehle_ratio_tendsto_half :
    Tendsto (fun n : ℕ =>
        (halfSweepCannings (n + 2) (by omega)).tripleCoalProb /
          (halfSweepCannings (n + 2) (by omega)).pairCoalProb)
      atTop (𝓝 (1 / 2 : ℝ)) := by
  have hlim : Tendsto (fun n : ℕ => (1 / 2 : ℝ) * (1 - 1 / ((n : ℝ) + 1))) atTop (𝓝 (1 / 2)) := by
    have h0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have h1 : Tendsto (fun n : ℕ => 1 - 1 / ((n : ℝ) + 1)) atTop (𝓝 1) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
    simpa only [mul_one] using h1.const_mul (1 / 2 : ℝ)
  refine hlim.congr fun n => ?_
  rw [halfSweepCannings_tripleCoalProb (n + 2) (by omega),
    halfSweepCannings_pairCoalProb (n + 2) (by omega)]
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h1 : (n : ℝ) + 1 ≠ 0 := by linarith
  have h2 : 4 * (2 * ((n : ℝ) + 2) - 1) ≠ 0 := by linarith
  push_cast
  rw [div_div_div_eq]
  have hden : 4 * (2 * ((n : ℝ) + 2) - 1) * ((n : ℝ) + 2 - 1) ≠ 0 :=
    mul_ne_zero h2 (by linarith)
  rw [eq_div_iff hden]
  field_simp [h1]; ring

end HalfSweepObstruction

section VaryingSizeMoranTwoPhase

/-- Exact two-phase varying-size Moran ancestral transition matrix limit: phase 1 at census
    `K1 m ~ ν1 * m` for `⌊t1 * m^2 / 2⌋` steps followed by phase 2 at census `K2 m ~ ν2 * m`
    for `⌊t2 * m^2 / 2⌋` steps converges to the Kingman semigroup at operational time
    `t1 / ν1^2 + t2 / ν2^2` (stepping-stone verification of the `ν^{-2}` clock in
    freund2020, Prop. 2.6, p. 7). -/
theorem moran_twoPhase_semigroup_tendsto (α : Type*) [Fintype α] [DecidableEq α]
    {ν1 ν2 t1 t2 : ℝ} (hν1 : 0 < ν1) (hν2 : 0 < ν2) (ht1 : 0 ≤ t1) (ht2 : 0 ≤ t2)
    (K1 K2 : ℕ → ℕ) (hK1_pos : ∀ m, 0 < K1 m) (hK2_pos : ∀ m, 0 < K2 m)
    (hK1_lim : Tendsto (fun m => (K1 m : ℝ) / (m + 1 : ℕ)) atTop (𝓝 ν1))
    (hK2_lim : Tendsto (fun m => (K2 m : ℝ) / (m + 1 : ℕ)) atTop (𝓝 ν2))
    (π σ : Finpartition (univ : Finset α)) :
    Tendsto (fun m : ℕ =>
        (((moranModel (K1 m) (hK1_pos m)).ancestralMatrix α ^
            ⌊t1 * (((m + 1 : ℕ) : ℝ) ^ 2 / 2)⌋₊) *
          ((moranModel (K2 m) (hK2_pos m)).ancestralMatrix α ^
            ⌊t2 * (((m + 1 : ℕ) : ℝ) ^ 2 / 2)⌋₊)) π σ)
      atTop (𝓝 ((partitionChain α).semigroup (t1 / ν1 ^ 2 + t2 / ν2 ^ 2) π σ)) := by
  have hphase : ∀ (ν t : ℝ) (hν : 0 < ν) (ht : 0 ≤ t) (K : ℕ → ℕ) (hK_pos : ∀ m, 0 < K m)
      (hK_lim : Tendsto (fun m => (K m : ℝ) / (m + 1 : ℕ)) atTop (𝓝 ν))
      (a b : Finpartition (univ : Finset α)),
      Tendsto (fun m : ℕ =>
          ((moranModel (K m) (hK_pos m)).ancestralMatrix α ^
            ⌊t * (((m + 1 : ℕ) : ℝ) ^ 2 / 2)⌋₊) a b)
        atTop (𝓝 ((partitionChain α).semigroup (t / ν ^ 2) a b)) := by
    intro ν t hν ht K hK_pos hK_lim a b
    have hm_top : Tendsto (fun m : ℕ => ((m + 1 : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
    have hK_top : Tendsto (fun m : ℕ => (K m : ℝ)) atTop atTop := by
      have hprod := Tendsto.pos_mul_atTop hν hK_lim hm_top
      refine hprod.congr' ?_
      filter_upwards [eventually_ge_atTop 0] with m _
      have hm0 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      exact div_mul_cancel₀ _ hm0
    have hpair : ∀ᶠ m in atTop, (moranModel (K m) (hK_pos m)).pairCoalProb =
        2 / (K m : ℝ) ^ 2 := by
      filter_upwards [hK_top.eventually_ge_atTop 2] with m hm
      have h2 : 2 ≤ K m := by exact_mod_cast hm
      exact moranModel_pairCoalProb (K m) h2
    have hclock : Tendsto (fun m : ℕ =>
        (⌊t * (((m + 1 : ℕ) : ℝ) ^ 2 / 2)⌋₊ : ℝ) *
          (moranModel (K m) (hK_pos m)).pairCoalProb)
        atTop (𝓝 (t / ν ^ 2)) := by
      have hratio : Tendsto (fun m : ℕ =>
          (((m + 1 : ℕ) : ℝ) / (K m : ℝ)) ^ 2) atTop (𝓝 (ν⁻¹ ^ 2)) :=
        ((hK_lim.inv₀ hν.ne').congr fun m => inv_div _ _).pow 2
      have hfl : Tendsto (fun m : ℕ =>
          (⌊t * (((m + 1 : ℕ) : ℝ) ^ 2 / 2)⌋₊ : ℝ) * (2 / ((m + 1 : ℕ) : ℝ) ^ 2))
          atTop (𝓝 t) := by
        have hinv : Tendsto (fun m : ℕ => 2 / ((m + 1 : ℕ) : ℝ) ^ 2) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            ((tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).comp hm_top)
        have hlow : Tendsto (fun m : ℕ => t - 2 / ((m + 1 : ℕ) : ℝ) ^ 2) atTop (𝓝 t) := by
          simpa only [sub_zero] using (tendsto_const_nhds (x := t)).sub hinv
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
        · filter_upwards with m
          have hpos : 0 < 2 / ((m + 1 : ℕ) : ℝ) ^ 2 := by positivity
          have hm0 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          have hfl_le : t * (((m + 1 : ℕ) : ℝ) ^ 2 / 2) - 1 ≤
              (⌊t * (((m + 1 : ℕ) : ℝ) ^ 2 / 2)⌋₊ : ℝ) := by
            linarith [Nat.lt_floor_add_one (t * (((m + 1 : ℕ) : ℝ) ^ 2 / 2))]
          have h1 := mul_le_mul_of_nonneg_right hfl_le hpos.le
          have h2 : (t * (((m + 1 : ℕ) : ℝ) ^ 2 / 2) - 1) * (2 / ((m + 1 : ℕ) : ℝ) ^ 2) =
              t - 2 / ((m + 1 : ℕ) : ℝ) ^ 2 := by field_simp
          linarith
        · filter_upwards with m
          have hpos : 0 < 2 / ((m + 1 : ℕ) : ℝ) ^ 2 := by positivity
          have hm0 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          have h1 := mul_le_mul_of_nonneg_right
            (Nat.floor_le (by positivity : 0 ≤ t * (((m + 1 : ℕ) : ℝ) ^ 2 / 2))) hpos.le
          have h2 : (t * (((m + 1 : ℕ) : ℝ) ^ 2 / 2)) * (2 / ((m + 1 : ℕ) : ℝ) ^ 2) = t := by
            field_simp
          linarith
      have hmul : Tendsto (fun m : ℕ =>
          ((⌊t * (((m + 1 : ℕ) : ℝ) ^ 2 / 2)⌋₊ : ℝ) * (2 / ((m + 1 : ℕ) : ℝ) ^ 2)) *
            (((m + 1 : ℕ) : ℝ) / (K m : ℝ)) ^ 2) atTop (𝓝 (t * ν⁻¹ ^ 2)) :=
        hfl.mul hratio
      rw [show t * ν⁻¹ ^ 2 = t / ν ^ 2 by rw [div_eq_mul_inv, inv_pow]] at hmul
      refine hmul.congr' ?_
      filter_upwards [hpair] with m hp
      rw [hp]
      have hm0 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hK0 : (K m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hK_pos m).ne'
      field_simp
    refine mohle_limit_sequence K (fun m => moranModel (K m) (hK_pos m)) α hK_top ?_ ?_ hclock a b
    · simp only [moranModel_tripleCoalProb, zero_div]
      exact tendsto_const_nhds
    · filter_upwards [hpair] with m hp
      rw [hp]
      have hKp : (0 : ℝ) < K m := Nat.cast_pos.mpr (hK_pos m)
      positivity
  rw [RateChain.semigroup_add, Matrix.mul_apply]
  simp_rw [Matrix.mul_apply]
  refine tendsto_finsetSum univ fun τ _ => ?_
  exact (hphase ν1 t1 hν1 ht1 K1 hK1_pos hK1_lim π τ).mul
    (hphase ν2 t2 hν2 ht2 K2 hK2_pos hK2_lim τ σ)

end VaryingSizeMoranTwoPhase

end Rhone.Coalescent
