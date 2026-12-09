/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Dynamics.TwoLocusSelection.LewontinKojima
public import Mathlib.Topology.Order.MonotoneConvergence
public import Mathlib.Dynamics.FixedPoints.Topology

@[expose] public section
noncomputable section
namespace Rhone.Dynamics.LewontinKojima
open Filter Set Function
open scoped Topology

private def assocMap (A B K x : ℝ) : ℝ := K*x/(A+B*x^2)

private theorem assoc_den_pos {A B : ℝ} (hA : 0 < A) (hB : 0 < B) (x : ℝ) :
    0 < A+B*x^2 := by positivity

private theorem assoc_cont {A B K : ℝ} (hA : 0 < A) (hB : 0 < B) :
    Continuous (assocMap A B K) := by
  unfold assocMap
  refine (continuous_const.mul continuous_id).div (by fun_prop) ?_
  exact fun x => (assoc_den_pos hA hB x).ne'

private theorem assoc_mono {A B K L : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hK : 0 < K) (hL : 0 ≤ L) (hAL : B*L^2 < A) :
    MonotoneOn (assocMap A B K) (Icc 0 L) := by
  intro x hx y hy hxy
  have hprod : x*y ≤ L^2 := by
    simpa [pow_two] using mul_le_mul hx.2 hy.2 hy.1 hL
  have hpos : 0 ≤ A-B*(x*y) := by nlinarith [mul_le_mul_of_nonneg_left hprod hB.le]
  unfold assocMap
  apply (div_le_div_iff₀ (assoc_den_pos hA hB x) (assoc_den_pos hA hB y)).2
  nlinarith [mul_nonneg hK.le (mul_nonneg (sub_nonneg.mpr hxy) hpos)]

private theorem assoc_fixed_iff {A B K : ℝ} (hA : 0 < A) (hB : 0 < B) (x : ℝ) :
    assocMap A B K x = x ↔ x = 0 ∨ K = A+B*x^2 := by
  unfold assocMap
  rw [div_eq_iff (assoc_den_pos hA hB x).ne', ← sub_eq_zero]
  have h : K*x - x*(A+B*x^2) = x*(K-(A+B*x^2)) := by ring
  rw [h, mul_eq_zero, sub_eq_zero]

private theorem assoc_self_le {A B K x : ℝ} (hA : 0 < A) (hB : 0 < B) (hx : 0 ≤ x)
    (h : A+B*x^2 ≤ K) : x ≤ assocMap A B K x := by
  apply (le_div_iff₀ (assoc_den_pos hA hB x)).2
  simpa [mul_comm] using mul_le_mul_of_nonneg_right h hx

private theorem assoc_le_self {A B K x : ℝ} (hA : 0 < A) (hB : 0 < B) (hx : 0 ≤ x)
    (h : K ≤ A+B*x^2) : assocMap A B K x ≤ x := by
  apply (div_le_iff₀ (assoc_den_pos hA hB x)).2
  simpa [mul_comm] using mul_le_mul_of_nonneg_right h hx

private theorem limit_fixed_in_interval {F : ℝ → ℝ} {x l u : ℝ}
    (hF : Continuous F) (hmono : MonotoneOn F (Icc l u))
    (hmap : MapsTo F (Icc l u) (Icc l u)) (hx : x ∈ Icc l u) :
    ∃ z ∈ Icc l u, F z = z ∧ Tendsto (fun n : ℕ => F^[n] x) atTop (𝓝 z) := by
  let s (n : ℕ) := F^[n] x
  have hs (n : ℕ) : s (n+1) = F (s n) := iterate_succ_apply' F n x
  have hmem (n : ℕ) : s n ∈ Icc l u := by
    induction n with
    | zero => exact hx
    | succ n ih => rw [hs]; exact hmap ih
  have hlimit : ∃ z : ℝ, Tendsto s atTop (𝓝 z) := by
    rcases le_total (s 0) (s 1) with h | h
    · have hm : Monotone s := monotone_nat_of_le_succ (fun n => by
        induction n with
        | zero => exact h
        | succ n ih =>
          calc
            s (n+1) = F (s n) := hs n
            _ ≤ F (s (n+1)) := hmono (hmem n) (hmem (n+1)) ih
            _ = s (n+2) := (hs (n+1)).symm)
      exact ⟨_, tendsto_atTop_ciSup hm ⟨u, fun _ ⟨n, hn⟩ => hn ▸ (hmem n).2⟩⟩
    · have hm : Antitone s := antitone_nat_of_succ_le (fun n => by
        induction n with
        | zero => exact h
        | succ n ih =>
          calc
            s (n+2) = F (s (n+1)) := hs (n+1)
            _ ≤ F (s n) := hmono (hmem (n+1)) (hmem n) ih
            _ = s (n+1) := (hs n).symm)
      exact ⟨_, tendsto_atTop_ciInf hm ⟨l, fun _ ⟨n, hn⟩ => hn ▸ (hmem n).1⟩⟩
  obtain ⟨z, hz⟩ := hlimit
  have hshift : Tendsto (fun n : ℕ => s (n+1)) atTop (𝓝 z) :=
    hz.comp (tendsto_add_atTop_nat 1)
  have hcomp : Tendsto (fun n : ℕ => F (s n)) atTop (𝓝 (F z)) :=
    (hF.tendsto z).comp hz
  simp_rw [hs] at hshift
  exact ⟨z, isClosed_Icc.mem_of_tendsto hz (Eventually.of_forall hmem),
    tendsto_nhds_unique hcomp hshift, hz⟩

private theorem assoc_converges_positive {A B K L x : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hK : 0 < K) (hL : 0 ≤ L) (hAL : B*L^2 < A) (hKL : K ≤ A+B*L^2)
    (hx : 0 < x) (hxL : x ≤ L) :
    Tendsto (fun n : ℕ => (assocMap A B K)^[n] x) atTop
      (𝓝 (Real.sqrt (max 0 ((K-A)/B)))) ∧
      (∀ n : ℕ, |(assocMap A B K)^[n] x - Real.sqrt (max 0 ((K-A)/B))| ≤
        |x - Real.sqrt (max 0 ((K-A)/B))|) := by
  let q := Real.sqrt (max 0 ((K-A)/B))
  let F := assocMap A B K
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hq2 : q^2 = max 0 ((K-A)/B) := Real.sq_sqrt (le_max_left _ _)
  have hqL : q ≤ L := by
    have hsq : q^2 ≤ L^2 := by
      rw [hq2]
      exact max_le (sq_nonneg _) ((div_le_iff₀ hB).2 (by linarith [hKL]))
    by_contra! h
    nlinarith [sq_nonneg (q-L)]
  have hF : MonotoneOn F (Icc 0 L) := assoc_mono hA hB hK hL hAL
  have hfix : F q = q := by
    apply (assoc_fixed_iff hA hB q).2
    by_cases h : K ≤ A
    · left
      simp [q, max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hB.le)]
    · right
      rw [hq2, max_eq_right (div_nonneg (sub_nonneg.mpr (le_of_not_ge h)) hB.le)]
      field_simp [hB.ne']
      ring
  have hxI : x ∈ Icc 0 L := ⟨hx.le, hxL⟩
  have hqI : q ∈ Icc 0 L := ⟨hq0, hqL⟩
  have hplus (h : x ≤ q) : x ≤ F x := by
    by_cases hh : K ≤ A
    · have hz : q = 0 := by simp [q, max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hh) hB.le)]
      linarith
    · apply assoc_self_le hA hB hx.le
      have hs : x^2 ≤ q^2 := by nlinarith [sq_nonneg (q-x)]
      have hqk := (assoc_fixed_iff hA hB q).1 hfix
      rcases hqk with hz | he
      · linarith
      · nlinarith [mul_le_mul_of_nonneg_left hs hB.le]
  have hminus (h : q ≤ x) : F x ≤ x := by
    apply assoc_le_self hA hB hx.le
    by_cases hh : K ≤ A
    · nlinarith [mul_nonneg hB.le (sq_nonneg x)]
    · have he : K = A+B*q^2 := by
        rw [hq2, max_eq_right (div_nonneg (sub_nonneg.mpr (le_of_not_ge hh)) hB.le)]
        field_simp [hB.ne']
        ring
      have hs : q^2 ≤ x^2 := by nlinarith [sq_nonneg (x-q)]
      nlinarith [mul_le_mul_of_nonneg_left hs hB.le]
  let l := min x q
  let u := max x q
  have hsub : Icc l u ⊆ Icc 0 L := by
    intro y hy
    exact ⟨(le_min hx.le hq0).trans hy.1, hy.2.trans (max_le hxL hqL)⟩
  have hfli : F l ∈ Icc l u := by
    rcases le_total x q with h | h
    · simpa [l, u, min_eq_left h, max_eq_right h] using
        (show F x ∈ Icc x q from ⟨hplus h, hfix ▸ hF hxI hqI h⟩)
    · simpa [l, u, min_eq_right h, max_eq_left h, hfix] using (show q ∈ Icc q x from ⟨le_rfl, h⟩)
  have hfui : F u ∈ Icc l u := by
    rcases le_total x q with h | h
    · simpa [l, u, min_eq_left h, max_eq_right h, hfix] using (show q ∈ Icc x q from ⟨h, le_rfl⟩)
    · simpa [l, u, min_eq_right h, max_eq_left h] using
        (show F x ∈ Icc q x from ⟨hfix ▸ hF hqI hxI h, hminus h⟩)
  have hl : l ∈ Icc l u := ⟨le_rfl, (min_le_left _ _).trans (le_max_left _ _)⟩
  have hu : u ∈ Icc l u := ⟨hl.2, le_rfl⟩
  have hmap : MapsTo F (Icc l u) (Icc l u) := by
    intro y hy
    exact ⟨hfli.1.trans (hF (hsub hl) (hsub hy) hy.1),
      (hF (hsub hy) (hsub hu) hy.2).trans hfui.2⟩
  obtain ⟨z, hz, hzfix, hzlim⟩ := limit_fixed_in_interval (assoc_cont hA hB)
    (fun _ ha _ hb hab => hF (hsub ha) (hsub hb) hab) hmap
    (show x ∈ Icc l u from ⟨min_le_left _ _, le_max_left _ _⟩)
  have hEq : z = q := by
    rcases (assoc_fixed_iff hA hB z).1 hzfix with h0 | hE
    · have hqz : q = 0 := by
        by_contra hne
        have hlp : 0 < l := lt_min hx (lt_of_le_of_ne hq0 (Ne.symm hne))
        linarith [hz.1]
      exact h0.trans hqz.symm
    · have hs : (K-A)/B = z^2 := (div_eq_iff hB.ne').2 (by linarith [hE])
      have hsq : q^2 = z^2 := by rw [hq2, hs, max_eq_right (sq_nonneg z)]
      have hz0 := (hsub hz).1
      nlinarith [sq_nonneg (z-q)]
  rw [hEq] at hzlim
  refine ⟨hzlim, ?_⟩
  intro n
  have hm : F^[n] x ∈ Icc l u := by
    induction n with
    | zero => exact ⟨min_le_left _ _, le_max_left _ _⟩
    | succ n ih => rw [iterate_succ_apply']; exact hmap ih
  change |F^[n] x-q| ≤ |x-q|
  rcases le_total x q with h | h
  · have hm' : F^[n] x ∈ Icc x q := by simpa [l, u, min_eq_left h, max_eq_right h] using hm
    rw [abs_of_nonpos (sub_nonpos.mpr hm'.2), abs_of_nonpos (sub_nonpos.mpr h)]
    linarith [hm'.1]
  · have hm' : F^[n] x ∈ Icc q x := by simpa [l, u, min_eq_right h, max_eq_left h] using hm
    rw [abs_of_nonneg (sub_nonneg.mpr hm'.1), abs_of_nonneg (sub_nonneg.mpr h)]
    linarith [hm'.2]

def basinMagnitude (a b c d r : ℝ) : ℝ :=
  Real.sqrt (max 0 ((interaction a b c d / 4-r*d)/(4*interaction a b c d)))

def basinD (a b c d r D : ℝ) : ℝ :=
  if 0 < D then basinMagnitude a b c d r
  else if D < 0 then -basinMagnitude a b c d r else 0

theorem basinMagnitude_pos_iff (a b c d r : ℝ) (he : 0 < interaction a b c d) :
    0 < basinMagnitude a b c d r ↔ r*d < interaction a b c d/4 := by
  rw [basinMagnitude, Real.sqrt_pos, lt_max_iff]
  simp [show 0 < 4*interaction a b c d by positivity, sub_pos]

private theorem nextD_odd (a b c d r x : ℝ) :
    nextD a b c d r (-x) = -nextD a b c d r x := by
  simp [nextD, mean, neg_mul, neg_div]

theorem slice_basin (a b c d r D : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (he : 0 < interaction a b c d) (hr : 0 ≤ r) (hr' : r ≤ 1/2)
    (hD : |D| ≤ 1/4) :
    Tendsto (fun n : ℕ => ((TwoLocusSelection.step (fitness a b c d) r)^[n] (slice D)).D)
      atTop (𝓝 (basinD a b c d r D)) ∧
      (∀ n : ℕ, |((TwoLocusSelection.step (fitness a b c d) r)^[n] (slice D)).D -
          basinD a b c d r D| ≤ |D - basinD a b c d r D|) := by
  let A := (a+b+c+d)/4
  let B := 4*interaction a b c d
  let K := (a+d)/2-r*d
  let g := nextD a b c d r
  have hA : 0 < A := by dsimp [A]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  have hK : 0 < K := by
    dsimp [K]
    nlinarith [mul_le_mul_of_nonneg_right hr' hd.le]
  have hAL : B * (1/4 : ℝ)^2 < A := by
    dsimp [A, B, interaction]
    linarith
  have hKL : K ≤ A+B*(1/4 : ℝ)^2 := by
    dsimp [A, B, K, interaction]
    nlinarith [mul_nonneg hr hd.le]
  have hg : g = assocMap A B K := by
    funext x
    unfold g nextD mean assocMap A B K
    rw [mul_comm x]
  have hq : Real.sqrt (max 0 ((K-A)/B)) = basinMagnitude a b c d r := by
    have hh : K-A = interaction a b c d/4-r*d := by
      dsimp [A, K, interaction]
      ring
    rw [hh]
    rfl
  have hpos (x : ℝ) (hx : 0 < x) (hxL : x ≤ 1/4) :
      Tendsto (fun n : ℕ => g^[n] x) atTop (𝓝 (basinMagnitude a b c d r)) ∧
        (∀ n : ℕ, |g^[n] x-basinMagnitude a b c d r| ≤ |x-basinMagnitude a b c d r|) := by
    rw [hg, ← hq]
    exact assoc_converges_positive hA hB hK (by norm_num) hAL hKL hx hxL
  have hIter (x : ℝ) (n : ℕ) : g^[n] (-x) = -(g^[n] x) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [iterate_succ_apply', iterate_succ_apply', ih]
      exact nextD_odd a b c d r (g^[n] x)
  have hOrbit (n : ℕ) :
      (TwoLocusSelection.step (fitness a b c d) r)^[n] (slice D) = slice (g^[n] D) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [iterate_succ_apply', iterate_succ_apply', ih]
      exact step_slice a b c d r (g^[n] D) (slice_mean_pos a b c d (g^[n] D) ha hb hc hd he).ne'
  simp_rw [hOrbit, slice_ld]
  rcases lt_trichotomy D 0 with hn | hz | hp
  · have hAbs : -D ≤ 1/4 := (abs_le.mp hD).1 |> neg_le.mp
    have hp := hpos (-D) (neg_pos.mpr hn) hAbs
    have hbase : basinD a b c d r D = -basinMagnitude a b c d r := by
      simp [basinD, not_lt.mpr hn.le, hn]
    rw [hbase]
    refine ⟨?_, ?_⟩
    · simpa only [← hIter, neg_neg] using hp.1.neg
    · intro n
      have h₁ : g^[n] D - -basinMagnitude a b c d r =
          -(g^[n] (-D) - basinMagnitude a b c d r) := by rw [hIter]; ring
      have h₂ : D - -basinMagnitude a b c d r = -(-D - basinMagnitude a b c d r) := by ring
      rw [h₁, h₂, abs_neg, abs_neg]
      exact hp.2 n
  · have hzero : g 0 = 0 := by simp [g, nextD]
    have hz' (n : ℕ) : g^[n] D = 0 := by
      subst D
      induction n with
      | zero => rfl
      | succ n ih => rw [iterate_succ_apply', ih, hzero]
    simp_rw [hz', basinD, hz, lt_irrefl, ite_false]
    exact ⟨tendsto_const_nhds, fun _ => le_rfl⟩
  · simpa [basinD, hp] using hpos D hp (abs_le.mp hD).2

end Rhone.Dynamics.LewontinKojima
