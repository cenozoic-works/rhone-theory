/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Rhone.Statistics.Identifiability.NeutralEpochs.ClockEpochApproximation
public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-! # A sample-size bound on the number of positive neutral epochs -/

@[expose] public section

namespace Rhone.Statistics.Identifiability

open Coalescent Finset MeasureTheory
open scoped NNReal

private theorem epochWeight_eq_power_difference {K : ℕ} {x z : ℕ → ℝ}
    (h : ∀ e ≤ K, z e = Real.exp (-x e)) (hz : z (K + 1) = 0)
    {r e : ℕ} (hr : 0 < r) (he : e ≤ K) :
    epochWeight K x r e = z e ^ r - z (e + 1) ^ r := by
  have hp (j : ℕ) (hj : j ≤ K) : Real.exp (-((r : ℝ) * x j)) = z j ^ r := by
    rw [h j hj, ← Real.exp_nat_mul, mul_neg]
  unfold epochWeight
  split_ifs with he'
  · rw [hp e he, hp (e + 1) (by omega)]
  · have heq : e = K := by omega
    rw [heq, hp K le_rfl, hz, zero_pow hr.ne', sub_zero]

private theorem clockLaplace_from_power_grid {K : ℕ} (z a : ℕ → ℝ)
    (hz₀ : z 0 = 1) (hzlast : z (K + 1) = 0)
    (hz : StrictAntiOn z (Set.Iic (K + 1))) (ha : ∀ e ≤ K, 0 < a e) :
    ∃ c : ℕ → ℝ, IsEpochSchedule K c a ∧ ∀ r : ℕ, 0 < r →
      clockLaplace (piecewiseSize K c a) r =
        (1 / r) * ∑ e ∈ range (K + 1), a e * (z e ^ r - z (e + 1) ^ r) := by
  let x (e : ℕ) := -Real.log (z e)
  have hzpos (e : ℕ) (he : e ≤ K) : 0 < z e := by
    rw [← hzlast]
    exact hz (show e ≤ K + 1 by omega) (Set.mem_Iic.mpr le_rfl) (by omega)
  have hx0 : x 0 = 0 := by simp [x, hz₀]
  have hx (e : ℕ) (he : e < K) : x e < x (e + 1) :=
    neg_lt_neg (Real.log_lt_log (hzpos _ (by omega))
      (hz (show e ≤ K + 1 by omega) (show e + 1 ≤ K + 1 by omega) (by omega)))
  let c := gridChangePoint x a
  have h := isEpochSchedule_gridChangePoint hx ha
  refine ⟨c, h, fun r hr => ?_⟩
  rw [clockLaplace_piecewiseSize h (by exact_mod_cast hr)]
  congr 1
  apply sum_congr rfl
  intro e he
  have he' : e ≤ K := Nat.le_of_lt_succ (mem_range.mp he)
  rw [epochWeight_congr (fun _ hj => epochIntensity_gridChangePoint hx0 ha hj) _ he']
  have hExp (j : ℕ) (hj : j ≤ K) : z j = Real.exp (-x j) := by
    simp only [x, neg_neg, Real.exp_log (hzpos j hj)]
  rw [epochWeight_eq_power_difference hExp hzlast hr he']

private theorem select_cell_endpoints {K : ℕ} {ι : Type*} [Fintype ι] (j : ι → Fin (K + 1)) :
    ∃ (L : ℕ) (u : ℕ → ℕ) (v : ι → ℕ), L ≤ 2 * Fintype.card ι ∧
      u 0 = 0 ∧ u (L + 1) = K + 1 ∧ (∀ e ≤ L + 1, u e ≤ K + 1) ∧
      StrictMonoOn u (Set.Iic (L + 1)) ∧
      ∀ i, v i ≤ L ∧ u (v i) = (j i : ℕ) ∧ u (v i + 1) = (j i : ℕ) + 1 := by
  classical
  let J₀ : Finset ℕ := univ.image (fun i => (j i : ℕ))
  let J₁ : Finset ℕ := univ.image (fun i => (j i : ℕ) + 1)
  let B : Finset ℕ := insert 0 (insert (K + 1) (J₀ ∪ J₁))
  have h0 : 0 ∈ B := mem_insert_self ..
  have hK : K + 1 ∈ B := mem_insert_of_mem (mem_insert_self ..)
  have hpair : ({0, K + 1} : Finset ℕ) ⊆ B := by
    intro e he
    simp only [mem_insert, mem_singleton] at he
    rcases he with rfl | rfl
    · exact h0
    · exact hK
  have hB₀ : 2 ≤ B.card := by
    have hcard : ({0, K + 1} : Finset ℕ).card = 2 :=
      card_pair_eq_two_iff.mpr (by omega)
    simpa only [hcard] using card_le_card hpair
  have hB₁ : B.card ≤ 2 * Fintype.card ι + 2 := by
    have h₀ : J₀.card ≤ Fintype.card ι := card_image_le.trans_eq card_univ
    have h₁ : J₁.card ≤ Fintype.card ι := card_image_le.trans_eq card_univ
    have h₂ := card_union_le J₀ J₁
    have h₃ := card_insert_le (K + 1) (J₀ ∪ J₁)
    have h₄ := card_insert_le 0 (insert (K + 1) (J₀ ∪ J₁))
    change B.card ≤ _
    change B.card ≤ (insert (K + 1) (J₀ ∪ J₁)).card + 1 at h₄
    omega
  have hB_le {e : ℕ} (he : e ∈ B) : e ≤ K + 1 := by
    simp only [B, mem_insert, mem_union, J₀, J₁, mem_image, mem_univ, true_and] at he
    rcases he with rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> omega
  let L := B.card - 2
  have hL : B.card = L + 2 := by unfold L; omega
  let P := B.orderIsoOfFin hL
  let u (e : ℕ) : ℕ := if he : e < L + 2 then (P ⟨e, he⟩ : ℕ) else K + 1
  have hu (e : ℕ) (he : e ≤ L + 1) : u e = (P ⟨e, by omega⟩ : ℕ) := dite_eq_left (by omega)
  have hu_mono : StrictMonoOn u (Set.Iic (L + 1)) := by
    intro a ha b hb hab
    change a ≤ L + 1 at ha
    change b ≤ L + 1 at hb
    rw [hu a ha, hu b hb]
    exact P.strictMono (show (⟨a, by omega⟩ : Fin (L + 2)) < ⟨b, by omega⟩ from hab)
  let toRank (e : ℕ) (he : e ∈ B) : Fin (L + 2) := P.symm ⟨e, he⟩
  have rank_image (e : ℕ) (he : e ∈ B) : u (toRank e he).val = e := by
    have hp := (toRank e he).isLt
    rw [hu _ (by omega)]
    change (P (P.symm ⟨e, he⟩) : ℕ) = e
    rw [P.apply_symm_apply]
  have hu0 : u 0 = 0 := by
    have h := rank_image 0 h0
    have hr := (toRank 0 h0).isLt
    by_cases hp : (toRank 0 h0).val = 0
    · rwa [hp] at h
    · have hlt := hu_mono (show 0 ≤ L + 1 by omega)
        (show (toRank 0 h0).val ≤ L + 1 by omega) (show 0 < (toRank 0 h0).val by omega)
      omega
  have huK : u (L + 1) = K + 1 := by
    have h := rank_image (K + 1) hK
    have hr := (toRank (K + 1) hK).isLt
    by_cases hp : (toRank (K + 1) hK).val = L + 1
    · rwa [hp] at h
    · have hlt := hu_mono (show (toRank (K + 1) hK).val ≤ L + 1 by omega)
        (Set.mem_Iic.mpr le_rfl) (show (toRank (K + 1) hK).val < L + 1 by omega)
      have hu_le : u (L + 1) ≤ K + 1 := by
        rw [hu _ le_rfl]
        exact hB_le (P _).property
      omega
  have hj₀ (i : ι) : (j i : ℕ) ∈ B :=
    mem_insert_of_mem (mem_insert_of_mem (mem_union_left _ (mem_image.mpr ⟨i, mem_univ _, rfl⟩)))
  have hj₁ (i : ι) : (j i : ℕ) + 1 ∈ B :=
    mem_insert_of_mem (mem_insert_of_mem (mem_union_right _ (mem_image.mpr ⟨i, mem_univ _, rfl⟩)))
  let v (i : ι) := (toRank (j i : ℕ) (hj₀ i)).val
  refine ⟨L, u, v, (by unfold L; omega), hu0, huK, ?_, hu_mono, fun i => ?_⟩
  · intro e he
    rw [hu e he]
    exact hB_le (P _).property
  · let w := (toRank ((j i : ℕ) + 1) (hj₁ i)).val
    have hv : u (v i) = (j i : ℕ) := rank_image _ (hj₀ i)
    have hw : u w = (j i : ℕ) + 1 := rank_image _ (hj₁ i)
    have hvb : v i ≤ L + 1 := Nat.le_of_lt_succ (toRank (j i : ℕ) (hj₀ i)).isLt
    have hwb : w ≤ L + 1 := Nat.le_of_lt_succ (toRank ((j i : ℕ) + 1) (hj₁ i)).isLt
    have hvw : v i < w := by
      by_contra! hn
      have hh := hu_mono.monotoneOn hwb hvb hn
      omega
    have hstep : v i + 1 = w := by
      by_contra! hn
      have h₀ := hu_mono hvb (show v i + 1 ≤ L + 1 by omega) (Nat.lt_succ_self _)
      have h₁ := hu_mono (show v i + 1 ≤ L + 1 by omega) hwb
        (show v i + 1 < w by omega)
      omega
    exact ⟨by omega, hv, by rw [hstep]; exact hw⟩

private theorem exists_sparse_epoch_grid {K : ℕ} {ι : Type*} [Fintype ι]
    (z : ℕ → ℝ) (hz₀ : z 0 = 1) (hzlast : z (K + 1) = 0)
    (hz : StrictAntiOn z (Set.Iic (K + 1)))
    (j : ι → Fin (K + 1)) (g : ι → ℝ) (hg : ∀ i, 0 ≤ g i) {b : ℝ} (hb : 0 < b) :
    ∃ (L : ℕ) (c a : ℕ → ℝ), L ≤ 2 * Fintype.card ι ∧ IsEpochSchedule L c a ∧
      ∀ r : ℕ, 0 < r →
        clockLaplace (piecewiseSize L c a) r =
          (1 / r) * (b + ∑ i, g i * (z (j i).val ^ r - z ((j i).val + 1) ^ r)) := by
  obtain ⟨L, u, v, hL, hu₀, hulast, hu, hm, hmatch⟩ := select_cell_endpoints j
  let z' (e : ℕ) := z (u e)
  have hz'₀ : z' 0 = 1 := by simp [z', hu₀, hz₀]
  have hz'last : z' (L + 1) = 0 := by simp [z', hulast, hzlast]
  have hh : StrictAntiOn z' (Set.Iic (L + 1)) :=
    fun _ ha _ hb hab => hz (hu _ ha) (hu _ hb) (hm ha hb hab)
  let a (e : ℕ) := b + ∑ i, if v i = e then g i else 0
  have ha (e : ℕ) (_ : e ≤ L) : 0 < a e := by
    apply add_pos_of_pos_of_nonneg hb
    exact sum_nonneg fun i _ => by split_ifs <;> first | exact hg i | rfl
  obtain ⟨c, hs, hmom⟩ := clockLaplace_from_power_grid z' a hz'₀ hz'last hh ha
  refine ⟨L, c, a, hL, hs, fun r hr => ?_⟩
  let D (e : ℕ) := z' e ^ r - z' (e + 1) ^ r
  have htel : ∑ e ∈ range (L + 1), D e = 1 := by
    unfold D
    rw [Finset.sum_range_sub' (fun e => z' e ^ r),
      hz'₀, hz'last, one_pow, zero_pow hr.ne', sub_zero]
  have hspikes : ∑ e ∈ range (L + 1), (∑ i, if v i = e then g i else 0) * D e =
      ∑ i, g i * (z (j i).val ^ r - z ((j i).val + 1) ^ r) := by
    simp_rw [sum_mul, ite_mul, zero_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    obtain ⟨hv, hiz, his⟩ := hmatch i
    rw [sum_ite_eq, ite_eq_left (mem_range.mpr (Nat.lt_succ_of_le hv))]
    simp [D, z', hiz, his]
  rw [hmom r hr]
  change (1 / (r : ℝ)) * (∑ e ∈ range (L + 1), a e * D e) = _
  simp only [a, add_mul, sum_add_distrib, ← mul_sum, htel, mul_one, hspikes]

private theorem epoch_power_grid {K : ℕ} {c a : ℕ → ℝ} (h : IsEpochSchedule K c a) :
    ∃ z : ℕ → ℝ, z 0 = 1 ∧ z (K + 1) = 0 ∧ StrictAntiOn z (Set.Iic (K + 1)) ∧
      ∀ r : ℕ, 0 < r → clockLaplace (piecewiseSize K c a) r =
        (1 / r) * ∑ e ∈ range (K + 1), a e * (z e ^ r - z (e + 1) ^ r) := by
  let z (e : ℕ) := if e ≤ K then Real.exp (-epochIntensity c a e) else 0
  have hz₀ : z 0 = 1 := by simp [z, epochIntensity]
  have hzlast : z (K + 1) = 0 := ite_eq_right (by omega)
  have hzpos (e : ℕ) (he : e ≤ K) : 0 < z e := by
    unfold z
    rw [ite_eq_left he]
    exact Real.exp_pos _
  have hz : StrictAntiOn z (Set.Iic (K + 1)) := by
    apply strictAntiOn_Iic_of_succ_lt
    intro e he
    change z (e + 1) < z e
    have heK : e ≤ K := by omega
    by_cases hlt : e < K
    · have hinc : epochIntensity c a e < epochIntensity c a (e + 1) := by
        rw [epochIntensity_succ]
        exact lt_add_of_pos_right _ (div_pos (sub_pos.mpr (h.lt_succ e hlt)) (h.size_pos e heK))
      unfold z
      rw [ite_eq_left heK, ite_eq_left (by omega : e + 1 ≤ K)]
      exact Real.exp_lt_exp.mpr (neg_lt_neg hinc)
    · have heq : e = K := by omega
      rw [heq, hzlast]
      exact hzpos K le_rfl
  refine ⟨z, hz₀, hzlast, hz, fun r hr => ?_⟩
  rw [clockLaplace_piecewiseSize h (by exact_mod_cast hr)]
  congr 1
  apply sum_congr rfl
  intro e he
  rw [epochWeight_eq_power_difference (fun _ hj => ite_eq_left hj) hzlast hr
    (Nat.le_of_lt_succ (mem_range.mp he))]

/-- Source: myers_fefferman_patterson2008, secs. 3–5. -/
theorem exists_bounded_epoch_clock_match {m K : ℕ} {c a : ℕ → ℝ}
    (h : IsEpochSchedule K c a) (r : Fin m → ℕ) (hr : ∀ i, 0 < r i) :
    ∃ (L : ℕ) (c' a' : ℕ → ℝ), L ≤ 2 * (m + 1) ∧ IsEpochSchedule L c' a' ∧
      clockLaplace (piecewiseSize L c' a') 1 = clockLaplace (piecewiseSize K c a) 1 ∧
      ∀ i : Fin m, clockLaplace (piecewiseSize L c' a') (r i) =
        clockLaplace (piecewiseSize K c a) (r i) := by
  classical
  obtain ⟨z, hz₀, hzK, hz, hclock⟩ := epoch_power_grid h
  let S : Finset ℝ := univ.image (fun j : Fin (K + 1) => a j.val)
  have hS : S.Nonempty := ⟨a 0, mem_image.mpr ⟨0, mem_univ _, rfl⟩⟩
  let b₀ := S.min' hS
  have hb₀ : 0 < b₀ := by
    obtain ⟨j, _, hj⟩ := mem_image.mp (S.min'_mem hS)
    change 0 < S.min' hS
    rw [← hj]
    exact h.size_pos _ (Nat.le_of_lt_succ j.isLt)
  let b := b₀ / 2
  have hb : 0 < b := half_pos hb₀
  have hba (j : Fin (K + 1)) : b < a j.val := by
    have hl : b₀ ≤ a j.val := S.min'_le _ (mem_image.mpr ⟨j, mem_univ _, rfl⟩)
    exact (half_lt_self hb₀).trans_le hl
  let D (r e : ℕ) := z e ^ r - z (e + 1) ^ r
  let W (j : Fin (K + 1)) := (a j.val - b) * D 1 j.val
  have hD (j : Fin (K + 1)) : 0 < D 1 j.val := by
    have hlt : j.val < K + 1 := j.isLt
    have hp := hz (show j.val ≤ K + 1 by omega) (show j.val + 1 ≤ K + 1 by omega)
      (Nat.lt_succ_self j.val)
    simpa [D] using sub_pos.mpr hp
  have hW (j : Fin (K + 1)) : 0 < W j := mul_pos (sub_pos.mpr (hba j)) (hD j)
  let T := ∑ j, W j
  have hT : 0 < T := sum_pos (fun j _ => hW j) univ_nonempty
  let F (j : Fin (K + 1)) (i : Fin m) := D (r i) j.val / D 1 j.val
  let y : Fin m → ℝ := ∑ j, (W j / T) • F j
  have hy : y ∈ convexHull ℝ (Set.range F) :=
    mem_convexHull_of_exists_fintype (fun j => W j / T) F (fun j => div_nonneg (hW j).le hT.le)
      (by rw [← sum_div, div_self hT.ne']) (fun j => Set.mem_range_self j) rfl
  obtain ⟨ι, inst, f, w, hf, hAff, hw, hTot, hF⟩ := eq_pos_convex_span_of_mem_convexHull hy
  have hdim : Fintype.card ι ≤ m + 1 := by
    have h := hAff.card_le_finrank_succ
    have h' : Module.finrank ℝ (vectorSpan ℝ (Set.range f)) ≤ m := by
      convert Submodule.finrank_le (vectorSpan ℝ (Set.range f)) using 1
      simp
    omega
  have hsubs (i : ι) : ∃ j, F j = f i := hf (Set.mem_range_self i)
  choose j hj using hsubs
  let g (i : ι) := T * w i / D 1 (j i).val
  have hg (i : ι) : 0 ≤ g i := (div_pos (mul_pos hT (hw i)) (hD (j i))).le
  obtain ⟨L, c', a', hL, hs, hmatch⟩ := exists_sparse_epoch_grid z hz₀ hzK hz j g hg hb
  have hdecomp (r' : ℕ) (hr' : 0 < r') :
      clockLaplace (piecewiseSize K c a) r' =
        (1 / (r' : ℝ)) * (b + ∑ j : Fin (K + 1), (a j.val - b) * D r' j.val) := by
    rw [hclock r' hr']
    congr 1
    change ∑ e ∈ range (K + 1), a e * D r' e = _
    have htel : ∑ e ∈ range (K + 1), D r' e = 1 := by
      unfold D
      rw [sum_range_sub' (fun e => z e ^ r'), hz₀, hzK, one_pow, zero_pow hr'.ne', sub_zero]
    calc
      _ = (∑ e ∈ range (K + 1), b * D r' e) +
          (∑ e ∈ range (K + 1), (a e - b) * D r' e) := by
        rw [← sum_add_distrib]
        apply sum_congr rfl
        intro e _
        ring
      _ = _ := by
        rw [← mul_sum, htel, mul_one,
          Fin.sum_univ_eq_sum_range (f := fun e => (a e - b) * D r' e)]
  have hbase : (∑ i, g i * D 1 (j i).val) = ∑ j : Fin (K + 1), (a j.val - b) * D 1 j.val := by
    have hterm (i : ι) : g i * D 1 (j i).val = T * w i :=
      div_mul_cancel₀ _ (hD (j i)).ne'
    simp_rw [hterm]
    rw [← mul_sum, hTot, mul_one]
  have hmoment (i : Fin m) :
      (∑ x, g x * D (r i) (j x).val) = ∑ j : Fin (K + 1), (a j.val - b) * D (r i) j.val := by
    have hi := congrFun hF i
    change (∑ x, w x • f x) i = (∑ e, (W e / T) • F e) i at hi
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← hj] at hi
    have hterm₀ (x : ι) : g x * D (r i) (j x).val = T * (w x * F (j x) i) := by
      unfold g F
      ring
    have hterm₁ (j : Fin (K + 1)) : (a j.val - b) * D (r i) j.val =
        T * ((W j / T) * F j i) := by
      unfold W F
      field_simp [hT.ne', (hD j).ne']
    simp only [hterm₀, hterm₁, ← mul_sum, hi]
  refine ⟨L, c', a', by omega, hs, ?_, fun i => ?_⟩
  · have hnew := hmatch 1 Nat.one_pos
    have hold := hdecomp 1 Nat.one_pos
    simp only [Nat.cast_one] at hnew hold
    rw [hnew, hold]
    exact congrArg (fun x : ℝ => (1 / (1 : ℝ)) * (b + x)) hbase
  · rw [hmatch (r i) (hr i), hdecomp (r i) (hr i)]
    exact congrArg (fun x : ℝ => (1 / (r i : ℝ)) * (b + x)) (hmoment i)

/-- Source: wakeley2009, sec. 3.2; myers_fefferman_patterson2008, secs. 3–5. -/
theorem exists_bounded_positive_epochs_exact_neutral_sfs_up_to {n : ℕ} (hn : 2 ≤ n)
    {ν : ℝ → ℝ} (hν : IsSizeFunction ν)
    (hI : IntegrableOn (fun t => Real.exp (-cumIntensity ν t)) (Set.Ioi 0)) :
    ∃ (L : ℕ) (c a : ℕ → ℝ), L + 1 ≤ 2 * n - 1 ∧ IsEpochSchedule L c a ∧
      ∀ {m : ℕ}, m ≤ n → ∀ (θ : ℝ≥0) {i : ℕ}, 1 ≤ i → i < m →
        (∫ x, markedKingmanSfs m i x ∂variableSizeMarkedLaw m (piecewiseSize L c a) θ) =
          ∫ x, markedKingmanSfs m i x ∂variableSizeMarkedLaw m ν θ := by
  obtain ⟨K, c, a, hs, hexact⟩ := exists_positive_epochs_exact_neutral_sfs_up_to hn hν hI
  let r (i : Fin (n - 2)) := (i.val + 3).choose 2
  have hr (i : Fin (n - 2)) : 0 < r i := Nat.choose_pos (by omega)
  obtain ⟨L, c', a', hL, hs', hbase, hmom⟩ := exists_bounded_epoch_clock_match hs r hr
  have hclock (k : ℕ) (hk : 2 ≤ k) (hkn : k ≤ n) :
      clockLaplace (piecewiseSize L c' a') (coalRate k) =
        clockLaplace (piecewiseSize K c a) (coalRate k) := by
    by_cases hk2 : k = 2
    · subst k
      have htwo : (coalRate 2 : ℝ) = 1 := by norm_num [coalRate]
      rw [htwo]
      exact hbase
    · let j : Fin (n - 2) := ⟨k - 3, by omega⟩
      have hrate : (r j : ℝ) = (coalRate k : ℝ) := by
        unfold r
        rw [coalRate_cast_eq_choose]
        have hj : j.val + 3 = k := by unfold j; simp; omega
        rw [hj]
      simpa only [hrate] using hmom j
  have hIold : IntegrableOn (fun t => Real.exp (-cumIntensity (piecewiseSize K c a) t))
      (Set.Ioi 0) := by
    simpa only [one_mul] using
      (integral_exp_neg_cumIntensity_piecewiseSize hs (one_pos : (0 : ℝ) < 1)).1
  have hInew : IntegrableOn (fun t => Real.exp (-cumIntensity (piecewiseSize L c' a') t))
      (Set.Ioi 0) := by
    simpa only [one_mul] using
      (integral_exp_neg_cumIntensity_piecewiseSize hs' (one_pos : (0 : ℝ) < 1)).1
  refine ⟨L, c', a', by omega, hs', fun {m} hmn θ {i} hi him => ?_⟩
  rw [← hexact hmn θ hi him,
    variableSizeMarkedLaw_sfs_mean_clockLaplace (isSizeFunction_piecewiseSize hs') hInew hi him,
    variableSizeMarkedLaw_sfs_mean_clockLaplace (isSizeFunction_piecewiseSize hs) hIold hi him]
  congr 1
  apply sum_congr rfl
  intro k hk
  congr 1
  apply sum_congr rfl
  intro j hj
  rw [hclock j ((mem_Icc.mp hk).1.trans (mem_Icc.mp hj).1) ((mem_Icc.mp hj).2.trans hmn)]

end Rhone.Statistics.Identifiability
