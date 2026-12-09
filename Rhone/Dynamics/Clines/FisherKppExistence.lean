/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Mathlib.Analysis.ODE.ExistUnique
public import Rhone.Dynamics.Clines.FisherKppWaveTheory

/-!
# Existence of Fisher–KPP traveling waves

Source: fisher1937_wave, pp. 355–369; etheridge2011, ch. 6. -/

@[expose] public section
noncomputable section

namespace Rhone.Dynamics.FisherKppExistence

open Filter Metric Set
open scoped NNReal Topology

section GlobalFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private lemma global_ode_exists_Icc {F : E → E} {L K : ℝ≥0}
    (hLip : LipschitzWith K F) (hBound : ∀ x, ‖F x‖ ≤ L) (x₀ : E) (n : ℕ) :
    ∃ α : ℝ → E, α 0 = x₀ ∧
      ∀ t ∈ Icc (-(n + 1 : ℝ)) (n + 1 : ℝ),
        HasDerivWithinAt α (F (α t)) (Icc (-(n + 1 : ℝ)) (n + 1 : ℝ)) t := by
  have h0 : (0 : ℝ) ∈ Icc (-(n + 1 : ℝ)) (n + 1 : ℝ) :=
    ⟨by linarith [Nat.cast_nonneg (α := ℝ) n], by positivity⟩
  have hPL : IsPicardLindelof (fun _ : ℝ ↦ F) ⟨0, h0⟩ x₀ (L * (n + 1 : ℕ)) 0 L K :=
    { lipschitzOnWith := fun _ _ ↦ hLip.lipschitzOnWith
      continuousOn := fun _ _ ↦ continuousOn_const
      norm_le := fun _ _ x _ ↦ hBound x
      mul_max_le := by
        simp only [sub_zero, zero_sub, neg_neg, max_self, NNReal.coe_mul, NNReal.coe_natCast,
          NNReal.coe_zero]
        push_cast
        linarith }
  exact hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀

private lemma global_ode_exists {F : E → E} {L K : ℝ≥0}
    (hLip : LipschitzWith K F) (hBound : ∀ x, ‖F x‖ ≤ L) (x₀ : E) :
    ∃ γ : ℝ → E, γ 0 = x₀ ∧ ∀ t : ℝ, HasDerivAt γ (F (γ t)) t := by
  have hEx : ∀ n : ℕ, ∃ α : ℝ → E, α 0 = x₀ ∧
      ∀ t ∈ Icc (-(n + 1 : ℝ)) (n + 1 : ℝ),
        HasDerivWithinAt α (F (α t)) (Icc (-(n + 1 : ℝ)) (n + 1 : ℝ)) t :=
    global_ode_exists_Icc hLip hBound x₀
  choose α hα0 hαd using hEx
  have hAgree : ∀ n m : ℕ, n ≤ m → ∀ t ∈ Ioo (-(n + 1 : ℝ)) (n + 1 : ℝ), α n t = α m t := by
    intro n m hnm t ht
    have h0 : (0 : ℝ) ∈ Ioo (-(n + 1 : ℝ)) (n + 1 : ℝ) :=
      ⟨by linarith [Nat.cast_nonneg (α := ℝ) n], by positivity⟩
    have hsub : Ioo (-(n + 1 : ℝ)) (n + 1 : ℝ) ⊆ Ioo (-(m + 1 : ℝ)) (m + 1 : ℝ) := by
      intro s hs
      have hcast : (n : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hnm
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    refine ODE_solution_unique_of_mem_Ioo (v := fun _ ↦ F) (s := fun _ ↦ univ) (K := K)
      (fun _ _ ↦ hLip.lipschitzOnWith) h0
      (fun s hs ↦ ⟨(hαd n s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2),
        trivial⟩)
      (fun s hs ↦ ?_) ((hα0 n).trans (hα0 m).symm) ht
    have hsm := hsub hs
    exact ⟨(hαd m s (Ioo_subset_Icc_self hsm)).hasDerivAt (Icc_mem_nhds hsm.1 hsm.2), trivial⟩
  let γ : ℝ → E := fun t ↦ α (Nat.ceil |t|) t
  have hEqOn : ∀ N : ℕ, ∀ s ∈ Ioo (-(N + 1 : ℝ)) (N + 1 : ℝ), γ s = α N s := by
    intro N s hs
    set M := Nat.ceil |s|
    have hsm : s ∈ Ioo (-(M + 1 : ℝ)) (M + 1 : ℝ) := by
      have hle : |s| ≤ (M : ℝ) := Nat.le_ceil |s|
      have h1 : -|s| ≤ s := neg_abs_le s
      have h2 : s ≤ |s| := le_abs_self s
      exact ⟨by linarith, by linarith⟩
    rcases le_total M N with hMN | hNM
    · exact hAgree M N hMN s hsm
    · exact (hAgree N M hNM s hs).symm
  refine ⟨γ, ?_, ?_⟩
  · have h0 : (0 : ℝ) ∈ Ioo (-((0 : ℕ) + 1 : ℝ)) ((0 : ℕ) + 1 : ℝ) := by norm_num
    rw [hEqOn 0 0 h0, hα0 0]
  · intro t
    set N := Nat.ceil |t|
    have ht : t ∈ Ioo (-(N + 1 : ℝ)) (N + 1 : ℝ) := by
      have hle : |t| ≤ (N : ℝ) := Nat.le_ceil |t|
      have h1 : -|t| ≤ t := neg_abs_le t
      have h2 : t ≤ |t| := le_abs_self t
      exact ⟨by linarith, by linarith⟩
    have hd : HasDerivAt (α N) (F (α N t)) t :=
      (hαd N t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    have hev : γ =ᶠ[𝓝 t] α N := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      exact hEqOn N s hs
    rw [hEqOn N t ht]
    exact hd.congr_of_eventuallyEq hev

omit [CompleteSpace E] in
private lemma global_ode_dist_le {F : E → E} {K : ℝ≥0}
    (hLip : LipschitzWith K F) {f g : ℝ → E}
    (hf : ∀ t, HasDerivAt f (F (f t)) t) (hg : ∀ t, HasDerivAt g (F (g t)) t)
    (t : ℝ) :
    dist (f t) (g t) ≤ dist (f 0) (g 0) * Real.exp ((K : ℝ) * |t|) := by
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht]
    have h := dist_le_of_trajectories_ODE (v := fun _ ↦ F) (K := K)
      (fun _ ↦ hLip)
      (fun s _ ↦ (hf s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hf s).hasDerivWithinAt)
      (fun s _ ↦ (hg s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hg s).hasDerivWithinAt)
      le_rfl t ⟨ht, le_rfl⟩
    simpa only [sub_zero] using h
  · rw [abs_of_nonpos ht]
    have hLipNeg : LipschitzWith K (fun x : E ↦ -F x) :=
      LipschitzWith.of_dist_le_mul fun x y ↦ by
        simpa only [dist_neg_neg] using hLip.dist_le_mul x y
    have hf' : ∀ s, HasDerivAt (fun τ ↦ f (-τ)) (-F (f (-s))) s := by
      intro s
      simpa only [Function.comp_def, neg_one_smul] using
        (hf (-s)).scomp s (hasDerivAt_neg s)
    have hg' : ∀ s, HasDerivAt (fun τ ↦ g (-τ)) (-F (g (-s))) s := by
      intro s
      simpa only [Function.comp_def, neg_one_smul] using
        (hg (-s)).scomp s (hasDerivAt_neg s)
    have h := dist_le_of_trajectories_ODE (v := fun _ x ↦ -F x) (K := K)
      (fun _ ↦ hLipNeg)
      (fun s _ ↦ (hf' s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hf' s).hasDerivWithinAt)
      (fun s _ ↦ (hg' s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hg' s).hasDerivWithinAt)
      (by simp only [neg_zero]; exact le_rfl) (-t) ⟨neg_nonneg.mpr ht, le_rfl⟩
    simpa only [neg_neg, neg_zero, sub_zero] using h

end GlobalFlow

section Shooting

private def clip (a b x : ℝ) : ℝ :=
  max a (min b x)

private lemma clip_mem_Icc {a b : ℝ} (hab : a ≤ b) (x : ℝ) :
    clip a b x ∈ Icc a b := by
  unfold clip
  exact ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩

private lemma clip_eq_self {a b x : ℝ} (hx : x ∈ Icc a b) :
    clip a b x = x := by
  unfold clip
  rw [min_eq_right hx.2, max_eq_right hx.1]

private lemma abs_clip_sub_le (a b x y : ℝ) :
    |clip a b x - clip a b y| ≤ |x - y| := by
  unfold clip
  have hmin : |min b x - min b y| ≤ |x - y| := by
    rcases le_total b x with hbx | hxb <;> rcases le_total b y with hby | hyb
    · rw [min_eq_left hbx, min_eq_left hby, sub_self, abs_zero]; exact abs_nonneg _
    · rw [min_eq_left hbx, min_eq_right hyb, abs_of_nonneg (by linarith),
        abs_of_nonneg (by linarith)]
      linarith
    · rw [min_eq_right hxb, min_eq_left hby, abs_of_nonpos (by linarith),
        abs_of_nonpos (by linarith)]
      linarith
    · rw [min_eq_right hxb, min_eq_right hyb]
  have hmax : ∀ u v : ℝ, |max a u - max a v| ≤ |u - v| := by
    intro u v
    rcases le_total a u with hau | hua <;> rcases le_total a v with hav | hva
    · rw [max_eq_right hau, max_eq_right hav]
    · rw [max_eq_right hau, max_eq_left hva, abs_of_nonneg (by linarith),
        abs_of_nonneg (by linarith)]
      linarith
    · rw [max_eq_left hua, max_eq_right hav, abs_of_nonpos (by linarith),
        abs_of_nonpos (by linarith)]
      linarith
    · rw [max_eq_left hua, max_eq_left hva, sub_self, abs_zero]; exact abs_nonneg _
  exact (hmax (min b x) (min b y)).trans hmin

private def clippedField (D r c : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  let μ : ℝ := c / (2 * D)
  let cu : ℝ := clip (-1) 2 p.1
  let cv : ℝ := clip (-(μ + 1)) (μ + 1) p.2
  (cv, -(c / D) * cv - (r / D) * cu * (1 - cu))

private lemma clippedField_eq_exact {D r c : ℝ} {p : ℝ × ℝ}
    (hu : p.1 ∈ Icc (-1 : ℝ) 2)
    (hv : p.2 ∈ Icc (-(c / (2 * D) + 1)) (c / (2 * D) + 1)) :
    clippedField D r c p = (p.2, -(c / D) * p.2 - (r / D) * p.1 * (1 - p.1)) := by
  unfold clippedField
  simp only [clip_eq_self hu, clip_eq_self hv]

private lemma clippedField_lipschitz {D r c : ℝ} (hD : 0 < D) (hr : 0 < r) (hc : 0 < c) :
    ∃ K : ℝ≥0, LipschitzWith K (clippedField D r c) := by
  set K0 : ℝ := max 1 (c / D + 3 * (r / D))
  have hK0 : 0 ≤ K0 := le_trans zero_le_one (le_max_left _ _)
  refine ⟨⟨K0, hK0⟩, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  rw [Prod.dist_eq, Prod.dist_eq]
  set μ : ℝ := c / (2 * D)
  have h1 : dist (clippedField D r c x).1 (clippedField D r c y).1 ≤
      K0 * max (dist x.1 y.1) (dist x.2 y.2) := by
    rw [Real.dist_eq]
    have hc1 : |clip (-(μ + 1)) (μ + 1) x.2 - clip (-(μ + 1)) (μ + 1) y.2| ≤ |x.2 - y.2| :=
      abs_clip_sub_le _ _ _ _
    have hle1 : 1 ≤ K0 := le_max_left _ _
    have hle2 : |x.2 - y.2| ≤ max (dist x.1 y.1) (dist x.2 y.2) := by
      rw [← Real.dist_eq]
      exact le_max_right _ _
    have hnn : 0 ≤ max (dist x.1 y.1) (dist x.2 y.2) := le_trans dist_nonneg (le_max_left _ _)
    calc
      |clip (-(μ + 1)) (μ + 1) x.2 - clip (-(μ + 1)) (μ + 1) y.2|
          ≤ |x.2 - y.2| := hc1
      _ ≤ 1 * max (dist x.1 y.1) (dist x.2 y.2) := by linarith
      _ ≤ K0 * max (dist x.1 y.1) (dist x.2 y.2) := mul_le_mul_of_nonneg_right hle1 hnn
  have h2 : dist (clippedField D r c x).2 (clippedField D r c y).2 ≤
      K0 * max (dist x.1 y.1) (dist x.2 y.2) := by
    rw [Real.dist_eq]
    set u1 := clip (-1) 2 x.1
    set u2 := clip (-1) 2 y.1
    set v1 := clip (-(μ + 1)) (μ + 1) x.2
    set v2 := clip (-(μ + 1)) (μ + 1) y.2
    have hu1 : u1 ∈ Icc (-1 : ℝ) 2 := clip_mem_Icc (by norm_num) x.1
    have hu2 : u2 ∈ Icc (-1 : ℝ) 2 := clip_mem_Icc (by norm_num) y.1
    have hfac : (-(c / D) * v1 - (r / D) * u1 * (1 - u1)) -
        (-(c / D) * v2 - (r / D) * u2 * (1 - u2)) =
        -(c / D) * (v1 - v2) - (r / D) * ((u1 - u2) * (1 - u1 - u2)) := by ring
    change |(-(c / D) * v1 - (r / D) * u1 * (1 - u1)) -
      (-(c / D) * v2 - (r / D) * u2 * (1 - u2))| ≤ _
    rw [hfac]
    have htri : |-(c / D) * (v1 - v2) - (r / D) * ((u1 - u2) * (1 - u1 - u2))| ≤
        |-(c / D) * (v1 - v2)| + |(r / D) * ((u1 - u2) * (1 - u1 - u2))| := abs_sub _ _
    have hcd : 0 ≤ c / D := by positivity
    have hrd : 0 ≤ r / D := by positivity
    have hterm1 : |-(c / D) * (v1 - v2)| ≤ (c / D) * |x.2 - y.2| := by
      rw [abs_mul, abs_neg, abs_of_nonneg hcd]
      exact mul_le_mul_of_nonneg_left (abs_clip_sub_le _ _ _ _) hcd
    have hmid : |1 - u1 - u2| ≤ 3 := by
      rw [abs_le]
      exact ⟨by linarith [hu1.2, hu2.2], by linarith [hu1.1, hu2.1]⟩
    have hterm2 : |(r / D) * ((u1 - u2) * (1 - u1 - u2))| ≤ 3 * (r / D) * |x.1 - y.1| := by
      rw [abs_mul, abs_mul, abs_of_nonneg hrd]
      have hprod : |u1 - u2| * |1 - u1 - u2| ≤ |x.1 - y.1| * 3 :=
        mul_le_mul (abs_clip_sub_le _ _ _ _) hmid (abs_nonneg _) (abs_nonneg _)
      calc
        (r / D) * (|u1 - u2| * |1 - u1 - u2|) ≤ (r / D) * (|x.1 - y.1| * 3) :=
          mul_le_mul_of_nonneg_left hprod hrd
        _ = 3 * (r / D) * |x.1 - y.1| := by ring
    have hle1 : |x.1 - y.1| ≤ max (dist x.1 y.1) (dist x.2 y.2) := by
      rw [← Real.dist_eq]; exact le_max_left _ _
    have hle2 : |x.2 - y.2| ≤ max (dist x.1 y.1) (dist x.2 y.2) := by
      rw [← Real.dist_eq]; exact le_max_right _ _
    have hKge : c / D + 3 * (r / D) ≤ K0 := le_max_right _ _
    have hnn : 0 ≤ max (dist x.1 y.1) (dist x.2 y.2) := le_trans dist_nonneg (le_max_left _ _)
    calc
      |-(c / D) * (v1 - v2) - (r / D) * ((u1 - u2) * (1 - u1 - u2))|
          ≤ (c / D) * |x.2 - y.2| + 3 * (r / D) * |x.1 - y.1| := by linarith
      _ ≤ (c / D) * max (dist x.1 y.1) (dist x.2 y.2) +
            3 * (r / D) * max (dist x.1 y.1) (dist x.2 y.2) := by
          gcongr
      _ = (c / D + 3 * (r / D)) * max (dist x.1 y.1) (dist x.2 y.2) := by ring
      _ ≤ K0 * max (dist x.1 y.1) (dist x.2 y.2) := mul_le_mul_of_nonneg_right hKge hnn
  exact max_le h1 h2

private lemma clippedField_bounded {D r c : ℝ} (hD : 0 < D) (hr : 0 < r) (hc : 0 < c) :
    ∃ L : ℝ≥0, ∀ x : ℝ × ℝ, ‖clippedField D r c x‖ ≤ L := by
  set μ : ℝ := c / (2 * D)
  set L0 : ℝ := max (μ + 1) ((c / D) * (μ + 1) + 4 * (r / D))
  have hμ : 0 < μ := by positivity
  have hL0 : 0 ≤ L0 := le_trans (by positivity) (le_max_left _ _)
  refine ⟨⟨L0, hL0⟩, fun x ↦ ?_⟩
  rw [Prod.norm_def]
  set cu := clip (-1) 2 x.1
  set cv := clip (-(μ + 1)) (μ + 1) x.2
  have hcu : cu ∈ Icc (-1 : ℝ) 2 := clip_mem_Icc (by norm_num) x.1
  have hcv : cv ∈ Icc (-(μ + 1)) (μ + 1) := clip_mem_Icc (by linarith) x.2
  have hcv_abs : |cv| ≤ μ + 1 := abs_le.mpr hcv
  have hcu_abs : |cu| ≤ 2 := abs_le.mpr ⟨by linarith [hcu.1], hcu.2⟩
  have h1cu_abs : |1 - cu| ≤ 2 := abs_le.mpr ⟨by linarith [hcu.2], by linarith [hcu.1]⟩
  have h1 : ‖(clippedField D r c x).1‖ ≤ L0 := by
    rw [Real.norm_eq_abs]
    exact hcv_abs.trans (le_max_left _ _)
  have h2 : ‖(clippedField D r c x).2‖ ≤ L0 := by
    rw [Real.norm_eq_abs]
    change |-(c / D) * cv - (r / D) * cu * (1 - cu)| ≤ L0
    have htri : |-(c / D) * cv - (r / D) * cu * (1 - cu)| ≤
        |-(c / D) * cv| + |(r / D) * cu * (1 - cu)| := abs_sub _ _
    have hcd : 0 ≤ c / D := by positivity
    have hrd : 0 ≤ r / D := by positivity
    have ha : |-(c / D) * cv| ≤ (c / D) * (μ + 1) := by
      rw [abs_mul, abs_neg, abs_of_nonneg hcd]
      exact mul_le_mul_of_nonneg_left hcv_abs hcd
    have hb : |(r / D) * cu * (1 - cu)| ≤ 4 * (r / D) := by
      rw [abs_mul, abs_mul, abs_of_nonneg hrd]
      have hprod : |cu| * |1 - cu| ≤ 2 * 2 :=
        mul_le_mul hcu_abs h1cu_abs (abs_nonneg _) (by norm_num)
      calc
        (r / D) * |cu| * |1 - cu| = (r / D) * (|cu| * |1 - cu|) := by ring
        _ ≤ (r / D) * (2 * 2) := mul_le_mul_of_nonneg_left hprod hrd
        _ = 4 * (r / D) := by ring
    exact (htri.trans (add_le_add ha hb)).trans (le_max_right _ _)
  exact max_le h1 h2

private def OpenTri (D c : ℝ) (p : ℝ × ℝ) : Prop :=
  0 < p.1 ∧ p.1 < 1 ∧ -(c / (2 * D)) * p.1 < p.2 ∧ p.2 < 0

private lemma isOpen_openTri (D c : ℝ) : IsOpen {p : ℝ × ℝ | OpenTri D c p} := by
  have h1 : IsOpen {p : ℝ × ℝ | (0 : ℝ) < p.1} := isOpen_lt continuous_const continuous_fst
  have h2 : IsOpen {p : ℝ × ℝ | p.1 < (1 : ℝ)} := isOpen_lt continuous_fst continuous_const
  have h3 : IsOpen {p : ℝ × ℝ | -(c / (2 * D)) * p.1 < p.2} :=
    isOpen_lt (continuous_const.mul continuous_fst) continuous_snd
  have h4 : IsOpen {p : ℝ × ℝ | p.2 < (0 : ℝ)} := isOpen_lt continuous_snd continuous_const
  have hEq : {p : ℝ × ℝ | OpenTri D c p} =
      ({p : ℝ × ℝ | (0 : ℝ) < p.1} ∩ {p : ℝ × ℝ | p.1 < (1 : ℝ)}) ∩
        ({p : ℝ × ℝ | -(c / (2 * D)) * p.1 < p.2} ∩ {p : ℝ × ℝ | p.2 < (0 : ℝ)}) := by
    ext p
    simp [OpenTri, and_assoc]
  rw [hEq]
  exact ((h1.inter h2).inter (h3.inter h4))

private lemma openTri_mem_box {D c : ℝ} (hD : 0 < D) (hc : 0 < c) {p : ℝ × ℝ}
    (hp : 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ -(c / (2 * D)) * p.1 ≤ p.2 ∧ p.2 ≤ 0) :
    p.1 ∈ Icc (-1 : ℝ) 2 ∧ p.2 ∈ Icc (-(c / (2 * D) + 1)) (c / (2 * D) + 1) := by
  have hμ : 0 < c / (2 * D) := by positivity
  refine ⟨⟨by linarith [hp.1], by linarith [hp.2.1]⟩, ?_, ?_⟩
  · nlinarith [hp.2.1, hp.2.2.1]
  · linarith [hp.2.2.2]

private lemma forward_invariance_openTri {D r c : ℝ}
    (hD : 0 < D) (hr : 0 < r) (hc : 2 * Real.sqrt (D * r) ≤ c)
    {γ : ℝ → ℝ × ℝ} (hγ : ∀ t, HasDerivAt γ (clippedField D r c (γ t)) t)
    (h0 : OpenTri D c (γ 0)) :
    ∀ t ≥ 0, OpenTri D c (γ t) := by
  have hcpos : 0 < c := by
    have hsq : 0 < Real.sqrt (D * r) := Real.sqrt_pos.mpr (mul_pos hD hr)
    linarith
  have hdisc : 0 ≤ c ^ 2 - 4 * r * D := by
    have hsq : (2 * Real.sqrt (D * r)) ^ 2 = 4 * r * D := by
      calc
        (2 * Real.sqrt (D * r)) ^ 2 = 4 * (Real.sqrt (D * r)) ^ 2 := by ring
        _ = 4 * (D * r) := by rw [Real.sq_sqrt (mul_nonneg hD.le hr.le)]
        _ = 4 * r * D := by ring
    nlinarith [Real.sqrt_nonneg (D * r)]
  set μ : ℝ := c / (2 * D)
  have hu_diff : ∀ t, HasDerivAt (fun s ↦ (γ s).1) (clippedField D r c (γ t)).1 t :=
    fun t ↦ (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).comp_hasDerivAt t (hγ t)
  have hv_diff : ∀ t, HasDerivAt (fun s ↦ (γ s).2) (clippedField D r c (γ t)).2 t :=
    fun t ↦ (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)).comp_hasDerivAt t (hγ t)
  have hγ_cont : Continuous γ := continuous_iff_continuousAt.mpr fun t ↦ (hγ t).continuousAt
  by_contra hnot
  push Not at hnot
  let S : Set ℝ := {t | 0 ≤ t ∧ ¬OpenTri D c (γ t)}
  have hSne : S.Nonempty := by
    rcases hnot with ⟨t, ht, hfail⟩
    exact ⟨t, ht, hfail⟩
  have hSbdd : BddBelow S := ⟨0, fun t ht ↦ ht.1⟩
  set t₁ := sInf S
  have ht₁_nonneg : 0 ≤ t₁ := le_csInf hSne fun t ht ↦ ht.1
  have hIco : ∀ t ∈ Ico 0 t₁, OpenTri D c (γ t) := by
    intro t ht
    by_contra hfail
    exact (not_le_of_gt ht.2) (csInf_le hSbdd ⟨ht.1, hfail⟩)
  have hClosed : ∀ t ∈ Icc 0 t₁,
      0 ≤ (γ t).1 ∧ (γ t).1 ≤ 1 ∧ -μ * (γ t).1 ≤ (γ t).2 ∧ (γ t).2 ≤ 0 := by
    intro t ht
    rcases eq_or_lt_of_le ht.2 with rfl | hlt
    · rcases eq_or_lt_of_le ht₁_nonneg with hzero | hpos
      · rw [← hzero]
        exact ⟨h0.1.le, h0.2.1.le, h0.2.2.1.le, h0.2.2.2.le⟩
      · have hLim : Tendsto γ (𝓝[<] t₁) (𝓝 (γ t₁)) :=
          (hγ_cont.tendsto t₁).mono_left nhdsWithin_le_nhds
        have hEv : ∀ᶠ s in 𝓝[<] t₁, OpenTri D c (γ s) := by
          filter_upwards [Ioo_mem_nhdsLT hpos] with s hs
          exact hIco s ⟨hs.1.le, hs.2⟩
        refine ⟨?_, ?_, ?_, ?_⟩
        · exact ge_of_tendsto (continuous_fst.continuousAt.tendsto.comp hLim)
            (hEv.mono fun s hs ↦ hs.1.le)
        · exact le_of_tendsto (continuous_fst.continuousAt.tendsto.comp hLim)
            (hEv.mono fun s hs ↦ hs.2.1.le)
        · have hsub : Tendsto (fun s ↦ (γ s).2 + μ * (γ s).1) (𝓝[<] t₁)
              (𝓝 ((γ t₁).2 + μ * (γ t₁).1)) :=
            (continuous_snd.add (continuous_const.mul continuous_fst)).continuousAt.tendsto.comp
              hLim
          have hge : 0 ≤ (γ t₁).2 + μ * (γ t₁).1 :=
            ge_of_tendsto hsub (hEv.mono fun s hs ↦ by linarith [hs.2.2.1])
          linarith
        · exact le_of_tendsto (continuous_snd.continuousAt.tendsto.comp hLim)
            (hEv.mono fun s hs ↦ hs.2.2.2.le)
    · have ho := hIco t ⟨ht.1, hlt⟩
      exact ⟨ho.1.le, ho.2.1.le, ho.2.2.1.le, ho.2.2.2.le⟩
  have hExact : ∀ t ∈ Icc 0 t₁,
      HasDerivAt (fun s ↦ (γ s).1) (γ t).2 t ∧
      HasDerivAt (fun s ↦ (γ s).2) (-(c / D) * (γ t).2 - (r / D) * (γ t).1 * (1 - (γ t).1)) t := by
    intro t ht
    have hbox := openTri_mem_box hD hcpos (hClosed t ht)
    have heq := clippedField_eq_exact (r := r) hbox.1 hbox.2
    refine ⟨?_, ?_⟩
    · simpa only [heq] using hu_diff t
    · simpa only [heq] using hv_diff t
  let e1 : ℝ → ℝ := fun x ↦ Real.exp (μ * x)
  let e2 : ℝ → ℝ := fun x ↦ Real.exp ((c / D) * x)
  let g1 : ℝ → ℝ := fun x ↦ e1 x * ((γ x).2 + μ * (γ x).1)
  let g2 : ℝ → ℝ := fun x ↦ e1 x * (γ x).1
  let g3 : ℝ → ℝ := fun x ↦ e2 x * (γ x).2
  have he1 (x : ℝ) : HasDerivAt e1 (μ * e1 x) x := by
    have h := ((hasDerivAt_id x).const_mul μ).exp
    simp only [id_eq, mul_one] at h
    simpa only [e1, mul_comm] using h
  have he2 (x : ℝ) : HasDerivAt e2 ((c / D) * e2 x) x := by
    have h := ((hasDerivAt_id x).const_mul (c / D)).exp
    simp only [id_eq, mul_one] at h
    simpa only [e2, mul_comm] using h
  have hg1_diff : Differentiable ℝ g1 := fun x ↦
    ((he1 x).mul ((hv_diff x).add ((hu_diff x).const_mul μ))).differentiableAt
  have hg2_diff : Differentiable ℝ g2 := fun x ↦ ((he1 x).mul (hu_diff x)).differentiableAt
  have hg3_diff : Differentiable ℝ g3 := fun x ↦ ((he2 x).mul (hv_diff x)).differentiableAt
  have hu_diff_all : Differentiable ℝ (fun x ↦ (γ x).1) := fun x ↦ (hu_diff x).differentiableAt
  have hg1_mono : MonotoneOn g1 (Icc 0 t₁) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 t₁)
      hg1_diff.continuous.continuousOn hg1_diff.differentiableOn
    intro x hx
    have hx' : x ∈ Icc 0 t₁ := interior_subset hx
    have hex := hExact x hx'
    have hmul := (he1 x).mul (hex.2.add (hex.1.const_mul μ))
    have hderiv : HasDerivAt g1
        (e1 x * ((c ^ 2 - 4 * r * D) / (4 * D ^ 2) * (γ x).1 + (r / D) * (γ x).1 ^ 2)) x := by
      convert hmul using 1
      have hDne : D ≠ 0 := hD.ne'
      dsimp only [Pi.add_apply, μ]
      field_simp [hDne]
      ring
    rw [hderiv.deriv]
    have hcl := hClosed x hx'
    have hterm1 : 0 ≤ (c ^ 2 - 4 * r * D) / (4 * D ^ 2) * (γ x).1 :=
      mul_nonneg (div_nonneg hdisc (by positivity)) hcl.1
    have hterm2 : 0 ≤ (r / D) * (γ x).1 ^ 2 := by positivity
    exact mul_nonneg (Real.exp_pos _).le (add_nonneg hterm1 hterm2)
  have hg2_mono : MonotoneOn g2 (Icc 0 t₁) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 t₁)
      hg2_diff.continuous.continuousOn hg2_diff.differentiableOn
    intro x hx
    have hx' : x ∈ Icc 0 t₁ := interior_subset hx
    have hex := hExact x hx'
    have hderiv : HasDerivAt g2 (e1 x * ((γ x).2 + μ * (γ x).1)) x := by
      convert (he1 x).mul hex.1 using 1
      ring
    rw [hderiv.deriv]
    have hcl := hClosed x hx'
    exact mul_nonneg (Real.exp_pos _).le (by linarith [hcl.2.2.1])
  have hu_anti : AntitoneOn (fun x ↦ (γ x).1) (Icc 0 t₁) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 t₁)
      hu_diff_all.continuous.continuousOn hu_diff_all.differentiableOn
    intro x hx
    have hx' : x ∈ Icc 0 t₁ := interior_subset hx
    rw [(hExact x hx').1.deriv]
    exact (hClosed x hx').2.2.2
  have hg3_anti : AntitoneOn g3 (Icc 0 t₁) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 t₁)
      hg3_diff.continuous.continuousOn hg3_diff.differentiableOn
    intro x hx
    have hx' : x ∈ Icc 0 t₁ := interior_subset hx
    have hex := hExact x hx'
    have hderiv : HasDerivAt g3 (-e2 x * (r / D) * (γ x).1 * (1 - (γ x).1)) x := by
      convert (he2 x).mul hex.2 using 1
      ring
    rw [hderiv.deriv]
    have hcl := hClosed x hx'
    have hnn : 0 ≤ e2 x * (r / D) * (γ x).1 * (1 - (γ x).1) :=
      mul_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le (by positivity)) hcl.1)
        (sub_nonneg.mpr hcl.2.1)
    linarith
  have hm0 : (0 : ℝ) ∈ Icc 0 t₁ := ⟨le_rfl, ht₁_nonneg⟩
  have hmt : t₁ ∈ Icc 0 t₁ := ⟨ht₁_nonneg, le_rfl⟩
  have ht₁_open : OpenTri D c (γ t₁) := by
    have h1 : 0 < (γ t₁).1 := by
      have hg20 : 0 < g2 0 := mul_pos (Real.exp_pos _) h0.1
      have hg2t : 0 < g2 t₁ := hg20.trans_le (hg2_mono hm0 hmt ht₁_nonneg)
      exact pos_of_mul_pos_right hg2t (Real.exp_pos _).le
    have h2 : (γ t₁).1 < 1 := (hu_anti hm0 hmt ht₁_nonneg).trans_lt h0.2.1
    have h3 : -μ * (γ t₁).1 < (γ t₁).2 := by
      have hg10 : 0 < g1 0 := mul_pos (Real.exp_pos _) (by linarith [h0.2.2.1])
      have hg1t : 0 < g1 t₁ := hg10.trans_le (hg1_mono hm0 hmt ht₁_nonneg)
      have hpos : 0 < (γ t₁).2 + μ * (γ t₁).1 := pos_of_mul_pos_right hg1t (Real.exp_pos _).le
      linarith
    have h4 : (γ t₁).2 < 0 := by
      have hg30 : g3 0 < 0 := mul_neg_of_pos_of_neg (Real.exp_pos _) h0.2.2.2
      have hg3t : g3 t₁ < 0 := (hg3_anti hm0 hmt ht₁_nonneg).trans_lt hg30
      by_contra hge
      push Not at hge
      linarith [mul_nonneg (Real.exp_pos ((c / D) * t₁)).le hge]
    exact ⟨h1, h2, h3, h4⟩
  have hnhds : ∀ᶠ t in 𝓝 t₁, OpenTri D c (γ t) :=
    (hγ_cont.tendsto t₁).eventually ((isOpen_openTri D c).mem_nhds ht₁_open)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hnhds
  have hlb : t₁ + δ ≤ t₁ := by
    apply le_csInf hSne
    intro t htS
    by_contra hlt
    push Not at hlt
    rcases lt_or_ge t t₁ with hleft | hright
    · exact htS.2 (hIco t ⟨htS.1, hleft⟩)
    · have hd : dist t t₁ < δ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hright)]
        linarith
      exact htS.2 (hball hd)
  linarith

private lemma exists_neg_pos_of_hasDerivAt_neg {f : ℝ → ℝ} {t₀ d : ℝ}
    (hf : HasDerivAt f d t₀) (hf0 : f t₀ = 0) (hd : d < 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ t ∈ Ioo (t₀ - δ) t₀, 0 < f t := by
  have hslope := hasDerivAt_iff_tendsto_slope.mp hf
  have hEv : ∀ᶠ t in 𝓝[≠] t₀, slope f t₀ t < 0 := hslope.eventually (Iio_mem_nhds hd)
  rw [eventually_nhdsWithin_iff] at hEv
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hEv
  set η : ℝ := min δ ε / 2
  have hη : 0 < η := by positivity
  refine ⟨t₀ - η, ⟨by dsimp only [η]; linarith [min_le_left δ ε], by linarith⟩, ?_⟩
  have hdist : dist (t₀ - η) t₀ < ε := by
    rw [Real.dist_eq]
    have : t₀ - η - t₀ = -η := by ring
    rw [this, abs_neg, abs_of_pos hη]
    dsimp only [η]
    linarith [min_le_right δ ε]
  have hne : t₀ - η ≠ t₀ := by linarith
  have hlt := hball hdist hne
  rw [slope_def_field, hf0, sub_zero] at hlt
  have hden : t₀ - η - t₀ = -η := by ring
  rw [hden] at hlt
  have hmul : 0 < f (t₀ - η) / η := by
    rw [div_neg] at hlt
    linarith
  exact (div_pos_iff_of_pos_right hη).mp hmul

private lemma exists_neg_neg_of_hasDerivAt_pos {f : ℝ → ℝ} {t₀ d : ℝ}
    (hf : HasDerivAt f d t₀) (hf0 : f t₀ = 0) (hd : 0 < d) {δ : ℝ} (hδ : 0 < δ) :
    ∃ t ∈ Ioo (t₀ - δ) t₀, f t < 0 := by
  have h := exists_neg_pos_of_hasDerivAt_neg hf.neg (by simp [hf0]) (neg_lt_zero.mpr hd) hδ
  rcases h with ⟨t, ht, hpos⟩
  simp only [Pi.neg_apply] at hpos
  exact ⟨t, ht, by linarith⟩

end Shooting

/-- Source: fisher1937_wave, pp. 355–369; etheridge2011, ch. 6. -/
theorem exists_fisherKpp_travelingWave {D r c : ℝ}
    (hD : 0 < D) (hr : 0 < r) (hc : 2 * Real.sqrt (D * r) ≤ c) :
    ∃ u : ℝ → ℝ,
      FisherKppWaveTheory.IsFisherKppWaveOde D r c u ∧
      (∀ ξ, 0 < u ξ ∧ u ξ < 1) ∧
      (∀ ξ, deriv u ξ < 0) ∧
      Tendsto u atBot (𝓝 1) ∧
      Tendsto u atTop (𝓝 0) := by
  have hcpos : 0 < c := by
    have hsq : 0 < Real.sqrt (D * r) := Real.sqrt_pos.mpr (mul_pos hD hr)
    linarith
  have hcrit : FisherKppWaveTheory.criticalSpeed D r ≤ c := by
    unfold FisherKppWaveTheory.criticalSpeed
    rwa [mul_comm r D]
  have hdisc : 0 ≤ c ^ 2 - 4 * r * D := by
    have hsq : (2 * Real.sqrt (D * r)) ^ 2 = 4 * r * D := by
      calc
        (2 * Real.sqrt (D * r)) ^ 2 = 4 * (Real.sqrt (D * r)) ^ 2 := by ring
        _ = 4 * (D * r) := by rw [Real.sq_sqrt (mul_nonneg hD.le hr.le)]
        _ = 4 * r * D := by ring
    nlinarith [Real.sqrt_nonneg (D * r)]
  set μ : ℝ := c / (2 * D)
  have hμ : 0 < μ := by positivity
  obtain ⟨K, hLip⟩ := clippedField_lipschitz hD hr hcpos
  obtain ⟨L, hBound⟩ := clippedField_bounded hD hr hcpos
  have hFlowEx : ∀ x₀ : ℝ × ℝ, ∃ γ : ℝ → ℝ × ℝ, γ 0 = x₀ ∧
      ∀ t : ℝ, HasDerivAt γ (clippedField D r c (γ t)) t :=
    fun x₀ ↦ global_ode_exists hLip hBound x₀
  choose Φ hΦ0 hΦd using hFlowEx
  have hΦ_cont : ∀ x₀ : ℝ × ℝ, Continuous (Φ x₀) :=
    fun x₀ ↦ continuous_iff_continuousAt.mpr fun t ↦ (hΦd x₀ t).continuousAt
  have hΦ_dist : ∀ x y : ℝ × ℝ, ∀ t : ℝ,
      dist (Φ x t) (Φ y t) ≤ dist x y * Real.exp ((K : ℝ) * |t|) :=
    fun x y t ↦ by
      have h := global_ode_dist_le hLip (hΦd x) (hΦd y) t
      rwa [hΦ0 x, hΦ0 y] at h
  let uOf : ℝ → ℝ → ℝ := fun v t ↦ (Φ (1 / 2, v) t).1
  let wOf : ℝ → ℝ → ℝ := fun v t ↦ (Φ (1 / 2, v) t).2
  let A : Set ℝ := {v | ∃ t < 0, 0 < wOf v t ∧
    ∀ s ∈ Icc t 0, uOf v s < 1 ∧ 0 < wOf v s + μ * uOf v s}
  let B : Set ℝ := {v | ∃ t < 0, (1 < uOf v t ∨ wOf v t + μ * uOf v t < 0) ∧
    ∀ s ∈ Icc t 0, wOf v s < 0}
  have hA_open : IsOpen A := by
    rw [Metric.isOpen_iff]
    rintro v₀ ⟨t, ht, hwt, hIcc⟩
    have hcomp : IsCompact (Icc t 0) := isCompact_Icc
    have hne : (Icc t 0).Nonempty := ⟨0, ht.le, le_rfl⟩
    have hcu : Continuous (fun s ↦ 1 - uOf v₀ s) :=
      continuous_const.sub (continuous_fst.comp (hΦ_cont (1 / 2, v₀)))
    have hcw : Continuous (fun s ↦ wOf v₀ s + μ * uOf v₀ s) :=
      (continuous_snd.comp (hΦ_cont (1 / 2, v₀))).add
        (continuous_const.mul (continuous_fst.comp (hΦ_cont (1 / 2, v₀))))
    obtain ⟨s1, hs1, hmin1⟩ := hcomp.exists_isMinOn hne hcu.continuousOn
    obtain ⟨s2, hs2, hmin2⟩ := hcomp.exists_isMinOn hne hcw.continuousOn
    have hε1 : 0 < 1 - uOf v₀ s1 := sub_pos.mpr (hIcc s1 hs1).1
    have hε2 : 0 < wOf v₀ s2 + μ * uOf v₀ s2 := (hIcc s2 hs2).2
    set ε : ℝ := min (wOf v₀ t) (min (1 - uOf v₀ s1) (wOf v₀ s2 + μ * uOf v₀ s2))
    have hε : 0 < ε := lt_min hwt (lt_min hε1 hε2)
    set C : ℝ := (1 + μ) * Real.exp ((K : ℝ) * (-t))
    have hC : 0 < C := by positivity
    refine ⟨ε / C, div_pos hε hC, fun v hv ↦ ?_⟩
    rw [Metric.mem_ball, Real.dist_eq] at hv
    have hEst : ∀ s ∈ Icc t 0,
        |uOf v s - uOf v₀ s| < ε / (1 + μ) ∧ |wOf v s - wOf v₀ s| < ε / (1 + μ) := by
      intro s hs
      have habs : |s| ≤ -t := abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have hd := hΦ_dist (1 / 2, v) (1 / 2, v₀) s
      have hd0 : dist ((1 / 2 : ℝ), v) ((1 / 2 : ℝ), v₀) = |v - v₀| := by
        rw [Prod.dist_eq, dist_self, Real.dist_eq, max_eq_right (abs_nonneg _)]
      rw [hd0] at hd
      have hexp : Real.exp ((K : ℝ) * |s|) ≤ Real.exp ((K : ℝ) * (-t)) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left habs K.coe_nonneg)
      have hbd : dist (Φ (1 / 2, v) s) (Φ (1 / 2, v₀) s) < ε / (1 + μ) := by
        have h1 : |v - v₀| * Real.exp ((K : ℝ) * |s|) ≤
            |v - v₀| * Real.exp ((K : ℝ) * (-t)) :=
          mul_le_mul_of_nonneg_left hexp (abs_nonneg _)
        have h2 : |v - v₀| * Real.exp ((K : ℝ) * (-t)) < (ε / C) * Real.exp ((K : ℝ) * (-t)) :=
          mul_lt_mul_of_pos_right hv (Real.exp_pos _)
        have h3 : (ε / C) * Real.exp ((K : ℝ) * (-t)) = ε / (1 + μ) := by
          dsimp only [C]
          field_simp [Real.exp_ne_zero, (show (1 : ℝ) + μ ≠ 0 by positivity)]
        linarith
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hbd
      exact ⟨lt_of_le_of_lt (le_max_left _ _) hbd, lt_of_le_of_lt (le_max_right _ _) hbd⟩
    refine ⟨t, ht, ?_, fun s hs ↦ ?_⟩
    · have hst := (hEst t ⟨le_rfl, ht.le⟩).2
      have hle1 : ε / (1 + μ) ≤ ε := div_le_self hε.le (by linarith)
      have hle2 : ε ≤ wOf v₀ t := min_le_left _ _
      linarith [(abs_lt.mp hst).1]
    · have hss := hEst s hs
      have hle1 : ε / (1 + μ) ≤ ε := div_le_self hε.le (by linarith)
      have hu0 : ε ≤ 1 - uOf v₀ s :=
        ((min_le_right _ _).trans (min_le_left _ _)).trans (hmin1 hs)
      have hw0 : ε ≤ wOf v₀ s + μ * uOf v₀ s :=
        ((min_le_right _ _).trans (min_le_right _ _)).trans (hmin2 hs)
      refine ⟨by linarith [(abs_lt.mp hss.1).2], ?_⟩
      have hmul : (1 + μ) * (ε / (1 + μ)) = ε := mul_div_cancel₀ ε (by positivity)
      have ha1 : -(ε / (1 + μ)) < wOf v s - wOf v₀ s := (abs_lt.mp hss.2).1
      have ha2 : -(ε / (1 + μ)) < uOf v s - uOf v₀ s := (abs_lt.mp hss.1).1
      nlinarith
  have hB_open : IsOpen B := by
    rw [Metric.isOpen_iff]
    rintro v₀ ⟨t, ht, hExit, hIcc⟩
    have hcomp : IsCompact (Icc t 0) := isCompact_Icc
    have hne : (Icc t 0).Nonempty := ⟨0, ht.le, le_rfl⟩
    have hcw : Continuous (fun s ↦ -wOf v₀ s) :=
      (continuous_snd.comp (hΦ_cont (1 / 2, v₀))).neg
    obtain ⟨s1, hs1, hmin1⟩ := hcomp.exists_isMinOn hne hcw.continuousOn
    have hε1 : 0 < -wOf v₀ s1 := neg_pos.mpr (hIcc s1 hs1)
    set C : ℝ := (1 + μ) * Real.exp ((K : ℝ) * (-t))
    have hC : 0 < C := by positivity
    rcases hExit with huExit | hbotExit
    · set ε : ℝ := min (uOf v₀ t - 1) (-wOf v₀ s1)
      have hε : 0 < ε := lt_min (sub_pos.mpr huExit) hε1
      refine ⟨ε / C, div_pos hε hC, fun v hv ↦ ?_⟩
      rw [Metric.mem_ball, Real.dist_eq] at hv
      have hEst : ∀ s ∈ Icc t 0,
          |uOf v s - uOf v₀ s| < ε / (1 + μ) ∧ |wOf v s - wOf v₀ s| < ε / (1 + μ) := by
        intro s hs
        have habs : |s| ≤ -t := abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
        have hd := hΦ_dist (1 / 2, v) (1 / 2, v₀) s
        have hd0 : dist ((1 / 2 : ℝ), v) ((1 / 2 : ℝ), v₀) = |v - v₀| := by
          rw [Prod.dist_eq, dist_self, Real.dist_eq, max_eq_right (abs_nonneg _)]
        rw [hd0] at hd
        have hexp : Real.exp ((K : ℝ) * |s|) ≤ Real.exp ((K : ℝ) * (-t)) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left habs K.coe_nonneg)
        have hbd : dist (Φ (1 / 2, v) s) (Φ (1 / 2, v₀) s) < ε / (1 + μ) := by
          have h1 : |v - v₀| * Real.exp ((K : ℝ) * |s|) ≤
              |v - v₀| * Real.exp ((K : ℝ) * (-t)) :=
            mul_le_mul_of_nonneg_left hexp (abs_nonneg _)
          have h2 : |v - v₀| * Real.exp ((K : ℝ) * (-t)) <
              (ε / C) * Real.exp ((K : ℝ) * (-t)) :=
            mul_lt_mul_of_pos_right hv (Real.exp_pos _)
          have h3 : (ε / C) * Real.exp ((K : ℝ) * (-t)) = ε / (1 + μ) := by
            dsimp only [C]
            field_simp [Real.exp_ne_zero, (show (1 : ℝ) + μ ≠ 0 by positivity)]
          linarith
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hbd
        exact ⟨lt_of_le_of_lt (le_max_left _ _) hbd, lt_of_le_of_lt (le_max_right _ _) hbd⟩
      refine ⟨t, ht, Or.inl ?_, fun s hs ↦ ?_⟩
      · have hst := (hEst t ⟨le_rfl, ht.le⟩).1
        have hle1 : ε / (1 + μ) ≤ ε := div_le_self hε.le (by linarith)
        have hle2 : ε ≤ uOf v₀ t - 1 := min_le_left _ _
        linarith [(abs_lt.mp hst).1]
      · have hss := (hEst s hs).2
        have hle1 : ε / (1 + μ) ≤ ε := div_le_self hε.le (by linarith)
        have hw0 : ε ≤ -wOf v₀ s := (min_le_right _ _).trans (hmin1 hs)
        linarith [(abs_lt.mp hss).2]
    · set ε : ℝ := min (-(wOf v₀ t + μ * uOf v₀ t)) (-wOf v₀ s1)
      have hε : 0 < ε := lt_min (neg_pos.mpr hbotExit) hε1
      refine ⟨ε / C, div_pos hε hC, fun v hv ↦ ?_⟩
      rw [Metric.mem_ball, Real.dist_eq] at hv
      have hEst : ∀ s ∈ Icc t 0,
          |uOf v s - uOf v₀ s| < ε / (1 + μ) ∧ |wOf v s - wOf v₀ s| < ε / (1 + μ) := by
        intro s hs
        have habs : |s| ≤ -t := abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
        have hd := hΦ_dist (1 / 2, v) (1 / 2, v₀) s
        have hd0 : dist ((1 / 2 : ℝ), v) ((1 / 2 : ℝ), v₀) = |v - v₀| := by
          rw [Prod.dist_eq, dist_self, Real.dist_eq, max_eq_right (abs_nonneg _)]
        rw [hd0] at hd
        have hexp : Real.exp ((K : ℝ) * |s|) ≤ Real.exp ((K : ℝ) * (-t)) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left habs K.coe_nonneg)
        have hbd : dist (Φ (1 / 2, v) s) (Φ (1 / 2, v₀) s) < ε / (1 + μ) := by
          have h1 : |v - v₀| * Real.exp ((K : ℝ) * |s|) ≤
              |v - v₀| * Real.exp ((K : ℝ) * (-t)) :=
            mul_le_mul_of_nonneg_left hexp (abs_nonneg _)
          have h2 : |v - v₀| * Real.exp ((K : ℝ) * (-t)) <
              (ε / C) * Real.exp ((K : ℝ) * (-t)) :=
            mul_lt_mul_of_pos_right hv (Real.exp_pos _)
          have h3 : (ε / C) * Real.exp ((K : ℝ) * (-t)) = ε / (1 + μ) := by
            dsimp only [C]
            field_simp [Real.exp_ne_zero, (show (1 : ℝ) + μ ≠ 0 by positivity)]
          linarith
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hbd
        exact ⟨lt_of_le_of_lt (le_max_left _ _) hbd, lt_of_le_of_lt (le_max_right _ _) hbd⟩
      refine ⟨t, ht, Or.inr ?_, fun s hs ↦ ?_⟩
      · have hst := hEst t ⟨le_rfl, ht.le⟩
        have hle2 : ε ≤ -(wOf v₀ t + μ * uOf v₀ t) := min_le_left _ _
        have hmul : (1 + μ) * (ε / (1 + μ)) = ε := mul_div_cancel₀ ε (by positivity)
        have ha1 : wOf v t - wOf v₀ t < ε / (1 + μ) := (abs_lt.mp hst.2).2
        have ha2 : uOf v t - uOf v₀ t < ε / (1 + μ) := (abs_lt.mp hst.1).2
        nlinarith
      · have hss := (hEst s hs).2
        have hle1 : ε / (1 + μ) ≤ ε := div_le_self hε.le (by linarith)
        have hw0 : ε ≤ -wOf v₀ s := (min_le_right _ _).trans (hmin1 hs)
        linarith [(abs_lt.mp hss).2]
  have hAB_disj : A ∩ B = ∅ := by
    ext v
    simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
    rintro ⟨tA, _, hwA, hIccA⟩ ⟨tB, _, hExitB, hIccB⟩
    rcases le_total tA tB with hle | hle
    · have hmem := hIccA tB ⟨hle, by linarith⟩
      rcases hExitB with h1 | h2 <;> linarith [hmem.1, hmem.2]
    · have hmem := hIccB tA ⟨hle, by linarith⟩
      linarith
  have h0_mem_A : (0 : ℝ) ∈ A := by
    have hcont_u : Continuous (uOf 0) := continuous_fst.comp (hΦ_cont (1 / 2, 0))
    have hcont_w : Continuous (wOf 0) := continuous_snd.comp (hΦ_cont (1 / 2, 0))
    have hu0 : uOf 0 0 = 1 / 2 := by simp only [uOf, hΦ0]
    have hw0 : wOf 0 0 = 0 := by simp only [wOf, hΦ0]
    have hEv : ∀ᶠ s in 𝓝 (0 : ℝ), uOf 0 s < 1 ∧ 0 < wOf 0 s + μ * uOf 0 s := by
      have h1 : ∀ᶠ s in 𝓝 (0 : ℝ), uOf 0 s < 1 :=
        (hcont_u.tendsto 0).eventually (Iio_mem_nhds (by rw [hu0]; norm_num))
      have h2 : ∀ᶠ s in 𝓝 (0 : ℝ), 0 < wOf 0 s + μ * uOf 0 s :=
        ((hcont_w.add (continuous_const.mul hcont_u)).tendsto 0).eventually
          (Ioi_mem_nhds (by change 0 < wOf 0 0 + μ * uOf 0 0; rw [hw0, hu0]; positivity))
      exact h1.and h2
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hEv
    have hbox : ((1 / 2 : ℝ) ∈ Icc (-1 : ℝ) 2) ∧
        ((0 : ℝ) ∈ Icc (-(μ + 1)) (μ + 1)) :=
      openTri_mem_box hD hcpos (p := (1 / 2, 0)) ⟨by norm_num, by norm_num, by linarith, le_rfl⟩
    have hdw0 : HasDerivAt (wOf 0) (-(r / D) * (1 / 2) * (1 - 1 / 2)) 0 := by
      have h := (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)).comp_hasDerivAt 0
        (hΦd (1 / 2, 0) 0)
      rw [hΦ0 (1 / 2, 0), clippedField_eq_exact hbox.1 hbox.2] at h
      exact h.congr_deriv (by
        change -(c / D) * 0 - r / D * (1 / 2) * (1 - 1 / 2) = -(r / D) * (1 / 2) * (1 - 1 / 2)
        ring)
    have hdneg : -(r / D) * (1 / 2) * (1 - 1 / 2) < 0 := by
      have : 0 < (r / D) * (1 / 2) * (1 - 1 / 2) := by positivity
      linarith
    obtain ⟨t, ht, hwt⟩ := exists_neg_pos_of_hasDerivAt_neg hdw0 hw0 hdneg hδ
    refine ⟨t, ht.2, hwt, fun s hs ↦ hball ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonpos hs.2]
    linarith [ht.1, hs.1]
  have hbot_mem_B : -(μ / 2) ∈ B := by
    have hcont_w : Continuous (wOf (-(μ / 2))) :=
      continuous_snd.comp (hΦ_cont (1 / 2, -(μ / 2)))
    have hu0 : uOf (-(μ / 2)) 0 = 1 / 2 := by simp only [uOf, hΦ0]
    have hw0 : wOf (-(μ / 2)) 0 = -(μ / 2) := by simp only [wOf, hΦ0]
    have hEv : ∀ᶠ s in 𝓝 (0 : ℝ), wOf (-(μ / 2)) s < 0 :=
      (hcont_w.tendsto 0).eventually (Iio_mem_nhds (by rw [hw0]; linarith))
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hEv
    have hbox : ((1 / 2 : ℝ) ∈ Icc (-1 : ℝ) 2) ∧
        ((-(μ / 2) : ℝ) ∈ Icc (-(μ + 1)) (μ + 1)) :=
      openTri_mem_box hD hcpos (p := (1 / 2, -(μ / 2)))
        ⟨by norm_num, by norm_num, by dsimp only [μ]; linarith, by linarith⟩
    have hdu0 : HasDerivAt (uOf (-(μ / 2))) (-(μ / 2)) 0 := by
      have h := (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).comp_hasDerivAt 0
        (hΦd (1 / 2, -(μ / 2)) 0)
      rw [hΦ0, clippedField_eq_exact hbox.1 hbox.2] at h
      exact h
    have hdw0 : HasDerivAt (wOf (-(μ / 2)))
        (-(c / D) * (-(μ / 2)) - (r / D) * (1 / 2) * (1 - 1 / 2)) 0 := by
      have h := (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)).comp_hasDerivAt 0
        (hΦd (1 / 2, -(μ / 2)) 0)
      rw [hΦ0, clippedField_eq_exact hbox.1 hbox.2] at h
      exact h
    have hdcomb : HasDerivAt (fun s ↦ wOf (-(μ / 2)) s + μ * uOf (-(μ / 2)) s)
        ((c ^ 2 - 4 * r * D) / (8 * D ^ 2) + r / (4 * D)) 0 := by
      convert hdw0.add (hdu0.const_mul μ) using 1
      have hDne : D ≠ 0 := hD.ne'
      dsimp only [μ]
      field_simp [hDne]
      ring
    have hdpos : 0 < (c ^ 2 - 4 * r * D) / (8 * D ^ 2) + r / (4 * D) := by
      have h1 : 0 ≤ (c ^ 2 - 4 * r * D) / (8 * D ^ 2) := div_nonneg hdisc (by positivity)
      have h2 : 0 < r / (4 * D) := by positivity
      linarith
    have hcomb0 : wOf (-(μ / 2)) 0 + μ * uOf (-(μ / 2)) 0 = 0 := by
      rw [hw0, hu0]; ring
    obtain ⟨t, ht, hneg⟩ := exists_neg_neg_of_hasDerivAt_pos hdcomb hcomb0 hdpos hδ
    refine ⟨t, ht.2, Or.inr hneg, fun s hs ↦ hball ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonpos hs.2]
    linarith [ht.1, hs.1]
  have hExists_v : ∃ v ∈ Icc (-(μ / 2)) 0, v ∉ A ∧ v ∉ B := by
    by_contra hAll
    push Not at hAll
    have hsub : Icc (-(μ / 2)) 0 ⊆ A ∪ B := by
      intro v hv
      by_cases hvA : v ∈ A
      · exact Or.inl hvA
      · exact Or.inr (hAll v hv hvA)
    have hneA : (Icc (-(μ / 2)) 0 ∩ A).Nonempty := ⟨0, ⟨by linarith, le_rfl⟩, h0_mem_A⟩
    have hneB : (Icc (-(μ / 2)) 0 ∩ B).Nonempty := ⟨-(μ / 2), ⟨le_rfl, by linarith⟩, hbot_mem_B⟩
    have hInter := isPreconnected_Icc (a := -(μ / 2)) (b := 0) A B hA_open hB_open hsub hneA hneB
    rw [hAB_disj, inter_empty] at hInter
    exact Set.not_nonempty_empty hInter
  obtain ⟨vStar, hvStar_mem, hvStar_notA, hvStar_notB⟩ := hExists_v
  have hvStar_gt : -(μ / 2) < vStar :=
    lt_of_le_of_ne hvStar_mem.1 (fun h ↦ hvStar_notB (h ▸ hbot_mem_B))
  have hvStar_lt : vStar < 0 :=
    lt_of_le_of_ne hvStar_mem.2 (fun h ↦ hvStar_notA (h ▸ h0_mem_A))
  have h0_tri : OpenTri D c (Φ (1 / 2, vStar) 0) := by
    rw [hΦ0]
    refine ⟨by norm_num, by norm_num, ?_, hvStar_lt⟩
    dsimp only [μ] at hvStar_gt
    linarith
  have hFwd : ∀ t ≥ 0, OpenTri D c (Φ (1 / 2, vStar) t) :=
    forward_invariance_openTri hD hr hc (hΦd (1 / 2, vStar)) h0_tri
  have hBwd : ∀ t ≤ 0, OpenTri D c (Φ (1 / 2, vStar) t) := by
    by_contra hnot
    push Not at hnot
    let S : Set ℝ := {t | t ≤ 0 ∧ ¬OpenTri D c (Φ (1 / 2, vStar) t)}
    have hSne : S.Nonempty := by
      rcases hnot with ⟨t, ht, hfail⟩
      exact ⟨t, ht, hfail⟩
    have hSbdd : BddAbove S := ⟨0, fun t ht ↦ ht.1⟩
    set t₁ := sSup S
    have ht₁_le : t₁ ≤ 0 := csSup_le hSne fun t ht ↦ ht.1
    have hIoc : ∀ s ∈ Ioc t₁ 0, OpenTri D c (Φ (1 / 2, vStar) s) := by
      intro s hs
      by_contra hfail
      exact (not_le_of_gt hs.1) (le_csSup hSbdd ⟨hs.2, hfail⟩)
    have hnotOpen_t₁ : ¬OpenTri D c (Φ (1 / 2, vStar) t₁) := by
      intro hOpen
      have hnhds : ∀ᶠ s in 𝓝 t₁, OpenTri D c (Φ (1 / 2, vStar) s) :=
        ((hΦ_cont (1 / 2, vStar)).tendsto t₁).eventually ((isOpen_openTri D c).mem_nhds hOpen)
      obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hnhds
      have hub : t₁ ≤ t₁ - δ := by
        apply csSup_le hSne
        intro s hs
        by_contra hgt
        push Not at hgt
        rcases le_or_gt s t₁ with hle | hgt'
        · have hd : dist s t₁ < δ := by
            rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hle)]
            linarith
          exact hs.2 (hball hd)
        · exact hs.2 (hIoc s ⟨hgt', hs.1⟩)
      linarith
    have ht₁_lt : t₁ < 0 := lt_of_le_of_ne ht₁_le (fun h ↦ hnotOpen_t₁ (h ▸ h0_tri))
    have hLim : Tendsto (Φ (1 / 2, vStar)) (𝓝[>] t₁) (𝓝 (Φ (1 / 2, vStar) t₁)) :=
      ((hΦ_cont (1 / 2, vStar)).tendsto t₁).mono_left nhdsWithin_le_nhds
    have hEv : ∀ᶠ s in 𝓝[>] t₁, OpenTri D c (Φ (1 / 2, vStar) s) := by
      filter_upwards [Ioo_mem_nhdsGT ht₁_lt] with s hs
      exact hIoc s ⟨hs.1, hs.2.le⟩
    have hu_t₁_le1 : uOf vStar t₁ ≤ 1 :=
      le_of_tendsto (continuous_fst.continuousAt.tendsto.comp hLim)
        (hEv.mono fun s hs ↦ hs.2.1.le)
    have hw_t₁_le0 : wOf vStar t₁ ≤ 0 :=
      le_of_tendsto (continuous_snd.continuousAt.tendsto.comp hLim)
        (hEv.mono fun s hs ↦ hs.2.2.2.le)
    have hbot_t₁ : -μ * uOf vStar t₁ ≤ wOf vStar t₁ := by
      have hsub : Tendsto (fun s ↦ wOf vStar s + μ * uOf vStar s) (𝓝[>] t₁)
          (𝓝 (wOf vStar t₁ + μ * uOf vStar t₁)) :=
        (continuous_snd.add (continuous_const.mul continuous_fst)).continuousAt.tendsto.comp hLim
      have hge : 0 ≤ wOf vStar t₁ + μ * uOf vStar t₁ :=
        ge_of_tendsto hsub (hEv.mono fun s hs ↦ by linarith [hs.2.2.1])
      linarith
    have hu_diff : Differentiable ℝ (uOf vStar) := fun s ↦
      ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).comp_hasDerivAt s
        (hΦd (1 / 2, vStar) s)).differentiableAt
    have hu_anti : StrictAntiOn (uOf vStar) (Icc t₁ 0) := by
      apply strictAntiOn_of_deriv_neg (convex_Icc t₁ 0) hu_diff.continuous.continuousOn
      intro s hs
      rw [interior_Icc] at hs
      have ho := hIoc s ⟨hs.1, hs.2.le⟩
      have hbox := openTri_mem_box hD hcpos ⟨ho.1.le, ho.2.1.le, ho.2.2.1.le, ho.2.2.2.le⟩
      have hd : HasDerivAt (uOf vStar) (wOf vStar s) s := by
        have h := (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).comp_hasDerivAt s
          (hΦd (1 / 2, vStar) s)
        rw [clippedField_eq_exact hbox.1 hbox.2] at h
        exact h
      rw [hd.deriv]
      exact ho.2.2.2
    have hu_t₁_gt : (1 / 2 : ℝ) < uOf vStar t₁ := by
      have hlt := hu_anti ⟨le_rfl, ht₁_lt.le⟩ ⟨ht₁_lt.le, le_rfl⟩ ht₁_lt
      simpa only [uOf, hΦ0] using hlt
    have hbox_t₁ := openTri_mem_box hD hcpos
      ⟨by linarith, hu_t₁_le1, hbot_t₁, hw_t₁_le0⟩
    have hdu_t₁ : HasDerivAt (uOf vStar) (wOf vStar t₁) t₁ := by
      have h := (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).comp_hasDerivAt t₁
        (hΦd (1 / 2, vStar) t₁)
      rw [clippedField_eq_exact hbox_t₁.1 hbox_t₁.2] at h
      exact h
    have hdw_t₁ : HasDerivAt (wOf vStar)
        (-(c / D) * wOf vStar t₁ - (r / D) * uOf vStar t₁ * (1 - uOf vStar t₁)) t₁ := by
      have h := (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)).comp_hasDerivAt t₁
        (hΦd (1 / 2, vStar) t₁)
      rw [clippedField_eq_exact hbox_t₁.1 hbox_t₁.2] at h
      exact h
    rcases eq_or_lt_of_le hu_t₁_le1 with hu1 | hu_lt1
    · rcases eq_or_lt_of_le hw_t₁_le0 with hw0 | hw_lt0
      · have hEq : Φ (1 / 2, vStar) = fun _ : ℝ ↦ ((1 : ℝ), (0 : ℝ)) := by
          refine ODE_solution_unique_univ (v := fun _ ↦ clippedField D r c)
            (s := fun _ ↦ univ) (K := K) (t₀ := t₁)
            (fun _ ↦ hLip.lipschitzOnWith)
            (fun s ↦ ⟨hΦd (1 / 2, vStar) s, trivial⟩)
            (fun s ↦ ⟨?_, trivial⟩) ?_
          · have hbox10 : (1 : ℝ) ∈ Icc (-1 : ℝ) 2 ∧ (0 : ℝ) ∈ Icc (-(μ + 1)) (μ + 1) :=
              openTri_mem_box hD hcpos (p := (1, 0)) ⟨by norm_num, le_rfl, by linarith, le_rfl⟩
            have hF0 : clippedField D r c (1, 0) = (0, 0) := by
              rw [clippedField_eq_exact hbox10.1 hbox10.2]
              ext <;> simp
            rw [hF0]
            exact hasDerivAt_const s ((1 : ℝ), (0 : ℝ))
          · exact Prod.ext hu1 hw0
        have h0eq := congrFun hEq 0
        rw [hΦ0] at h0eq
        have h12 : (1 / 2 : ℝ) = 1 := congrArg Prod.fst h0eq
        norm_num at h12
      · have hEvW : ∀ᶠ s in 𝓝 t₁, wOf vStar s < 0 :=
          ((continuous_snd.comp (hΦ_cont (1 / 2, vStar))).tendsto t₁).eventually
            (Iio_mem_nhds hw_lt0)
        obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hEvW
        have hdu_sub : HasDerivAt (fun s ↦ uOf vStar s - 1) (wOf vStar t₁) t₁ :=
          hdu_t₁.sub_const 1
        obtain ⟨t, ht, htpos⟩ := exists_neg_pos_of_hasDerivAt_neg hdu_sub
          (by simp [hu1]) hw_lt0 hδ
        apply hvStar_notB
        refine ⟨t, lt_trans ht.2 ht₁_lt, Or.inl (by linarith), fun s hs ↦ ?_⟩
        rcases le_or_gt s t₁ with hle | hgt
        · apply hball
          rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hle)]
          linarith [ht.1, hs.1]
        · exact (hIoc s ⟨hgt, hs.2⟩).2.2.2
    · rcases eq_or_lt_of_le hw_t₁_le0 with hw0 | hw_lt0
      · have hbot_pos : 0 < wOf vStar t₁ + μ * uOf vStar t₁ := by
          rw [hw0, zero_add]
          positivity
        have hEvA : ∀ᶠ s in 𝓝 t₁, uOf vStar s < 1 ∧ 0 < wOf vStar s + μ * uOf vStar s := by
          have h1 : ∀ᶠ s in 𝓝 t₁, uOf vStar s < 1 :=
            ((continuous_fst.comp (hΦ_cont (1 / 2, vStar))).tendsto t₁).eventually
              (Iio_mem_nhds hu_lt1)
          have h2 : ∀ᶠ s in 𝓝 t₁, 0 < wOf vStar s + μ * uOf vStar s :=
            (((continuous_snd.comp (hΦ_cont (1 / 2, vStar))).add
              (continuous_const.mul (continuous_fst.comp (hΦ_cont (1 / 2, vStar))))).tendsto
                t₁).eventually (Ioi_mem_nhds hbot_pos)
          exact h1.and h2
        obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hEvA
        have hdw_neg :
            -(c / D) * wOf vStar t₁ - (r / D) * uOf vStar t₁ * (1 - uOf vStar t₁) < 0 := by
          rw [hw0, mul_zero, zero_sub]
          have : 0 < (r / D) * uOf vStar t₁ * (1 - uOf vStar t₁) :=
            mul_pos (mul_pos (div_pos hr hD) (by linarith)) (sub_pos.mpr hu_lt1)
          linarith
        obtain ⟨t, ht, htpos⟩ := exists_neg_pos_of_hasDerivAt_neg hdw_t₁ hw0 hdw_neg hδ
        apply hvStar_notA
        refine ⟨t, lt_trans ht.2 ht₁_lt, htpos, fun s hs ↦ ?_⟩
        rcases le_or_gt s t₁ with hle | hgt
        · apply hball
          rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hle)]
          linarith [ht.1, hs.1]
        · have ho := hIoc s ⟨hgt, hs.2⟩
          exact ⟨ho.2.1, by linarith [ho.2.2.1]⟩
      · have hbot_eq : wOf vStar t₁ + μ * uOf vStar t₁ = 0 := by
          rcases eq_or_lt_of_le hbot_t₁ with heq | hlt
          · linarith
          · exact False.elim (hnotOpen_t₁ ⟨by linarith, hu_lt1, hlt, hw_lt0⟩)
        have hEvW : ∀ᶠ s in 𝓝 t₁, wOf vStar s < 0 :=
          ((continuous_snd.comp (hΦ_cont (1 / 2, vStar))).tendsto t₁).eventually
            (Iio_mem_nhds hw_lt0)
        obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hEvW
        have hdcomb : HasDerivAt (fun s ↦ wOf vStar s + μ * uOf vStar s)
            ((c ^ 2 - 4 * r * D) / (4 * D ^ 2) * uOf vStar t₁ +
              (r / D) * uOf vStar t₁ ^ 2) t₁ := by
          convert hdw_t₁.add (hdu_t₁.const_mul μ) using 1
          have hDne : D ≠ 0 := hD.ne'
          have hwt : wOf vStar t₁ = -μ * uOf vStar t₁ := by linarith
          rw [hwt]
          dsimp only [μ]
          field_simp [hDne]
          ring
        have hdpos : 0 < (c ^ 2 - 4 * r * D) / (4 * D ^ 2) * uOf vStar t₁ +
            (r / D) * uOf vStar t₁ ^ 2 := by
          have h1 : 0 ≤ (c ^ 2 - 4 * r * D) / (4 * D ^ 2) * uOf vStar t₁ :=
            mul_nonneg (div_nonneg hdisc (by positivity)) (by linarith)
          have h2 : 0 < (r / D) * uOf vStar t₁ ^ 2 :=
            mul_pos (div_pos hr hD) (sq_pos_of_pos (by linarith))
          linarith
        obtain ⟨t, ht, htneg⟩ := exists_neg_neg_of_hasDerivAt_pos hdcomb hbot_eq hdpos hδ
        apply hvStar_notB
        refine ⟨t, lt_trans ht.2 ht₁_lt, Or.inr htneg, fun s hs ↦ ?_⟩
        rcases le_or_gt s t₁ with hle | hgt
        · apply hball
          rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hle)]
          linarith [ht.1, hs.1]
        · exact (hIoc s ⟨hgt, hs.2⟩).2.2.2
  have hAllTri : ∀ t : ℝ, OpenTri D c (Φ (1 / 2, vStar) t) := fun t ↦ by
    rcases le_total 0 t with ht | ht
    · exact hFwd t ht
    · exact hBwd t ht
  refine ⟨uOf vStar, ?_, ?_, ?_, ?_, ?_⟩
  · intro ξ
    have ho := hAllTri ξ
    have hbox := openTri_mem_box hD hcpos ⟨ho.1.le, ho.2.1.le, ho.2.2.1.le, ho.2.2.2.le⟩
    have hdu : ∀ s, HasDerivAt (uOf vStar) (wOf vStar s) s := by
      intro s
      have hos := hAllTri s
      have hboxs := openTri_mem_box hD hcpos ⟨hos.1.le, hos.2.1.le, hos.2.2.1.le, hos.2.2.2.le⟩
      have h := (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).comp_hasDerivAt s
        (hΦd (1 / 2, vStar) s)
      rw [clippedField_eq_exact hboxs.1 hboxs.2] at h
      exact h
    have hderiv_eq : deriv (uOf vStar) = wOf vStar := funext fun s ↦ (hdu s).deriv
    have hdw : HasDerivAt (wOf vStar)
        (-(c / D) * wOf vStar ξ - (r / D) * uOf vStar ξ * (1 - uOf vStar ξ)) ξ := by
      have h := (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)).comp_hasDerivAt ξ
        (hΦd (1 / 2, vStar) ξ)
      rw [clippedField_eq_exact hbox.1 hbox.2] at h
      exact h
    refine ⟨(hdu ξ).differentiableAt, ?_, ?_⟩
    · rw [hderiv_eq]
      exact hdw.differentiableAt
    · rw [hderiv_eq, hdw.deriv]
      have hDne : D ≠ 0 := hD.ne'
      field_simp [hDne]
      ring
  · intro ξ
    exact ⟨(hAllTri ξ).1, (hAllTri ξ).2.1⟩
  · intro ξ
    have ho := hAllTri ξ
    have hbox := openTri_mem_box hD hcpos ⟨ho.1.le, ho.2.1.le, ho.2.2.1.le, ho.2.2.2.le⟩
    have h : HasDerivAt (uOf vStar) (wOf vStar ξ) ξ := by
      have h' := (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).comp_hasDerivAt ξ
        (hΦd (1 / 2, vStar) ξ)
      rw [clippedField_eq_exact hbox.1 hbox.2] at h'
      exact h'
    rw [h.deriv]
    exact ho.2.2.2
  · have hode : FisherKppWaveTheory.IsFisherKppWaveOde D r c (uOf vStar) := by
      intro ξ
      have ho := hAllTri ξ
      have hbox := openTri_mem_box hD hcpos ⟨ho.1.le, ho.2.1.le, ho.2.2.1.le, ho.2.2.2.le⟩
      have hdu : ∀ s, HasDerivAt (uOf vStar) (wOf vStar s) s := by
        intro s
        have hos := hAllTri s
        have hboxs := openTri_mem_box hD hcpos ⟨hos.1.le, hos.2.1.le, hos.2.2.1.le, hos.2.2.2.le⟩
        have h := (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).comp_hasDerivAt s
          (hΦd (1 / 2, vStar) s)
        rw [clippedField_eq_exact hboxs.1 hboxs.2] at h
        exact h
      have hderiv_eq : deriv (uOf vStar) = wOf vStar := funext fun s ↦ (hdu s).deriv
      have hdw : HasDerivAt (wOf vStar)
          (-(c / D) * wOf vStar ξ - (r / D) * uOf vStar ξ * (1 - uOf vStar ξ)) ξ := by
        have h := (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)).comp_hasDerivAt ξ
          (hΦd (1 / 2, vStar) ξ)
        rw [clippedField_eq_exact hbox.1 hbox.2] at h
        exact h
      refine ⟨(hdu ξ).differentiableAt, ?_, ?_⟩
      · rw [hderiv_eq]; exact hdw.differentiableAt
      · rw [hderiv_eq, hdw.deriv]
        have hDne : D ≠ 0 := hD.ne'
        field_simp [hDne]
        ring
    have hdu_all : ∀ s, HasDerivAt (uOf vStar) (wOf vStar s) s := by
      intro s
      have hos := hAllTri s
      have hboxs := openTri_mem_box hD hcpos ⟨hos.1.le, hos.2.1.le, hos.2.2.1.le, hos.2.2.2.le⟩
      have h := (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).comp_hasDerivAt s
        (hΦd (1 / 2, vStar) s)
      rw [clippedField_eq_exact hboxs.1 hboxs.2] at h
      exact h
    have hU_diff : Differentiable ℝ (uOf vStar) := fun s ↦ (hdu_all s).differentiableAt
    have hU_anti : Antitone (uOf vStar) := by
      apply antitone_of_deriv_nonpos hU_diff
      intro s
      rw [(hdu_all s).deriv]
      exact (hAllTri s).2.2.2.le
    let T : Set ℝ := uOf vStar '' Iic 0
    have hTne : T.Nonempty := ⟨uOf vStar 0, 0, le_rfl, rfl⟩
    have hTbdd : BddAbove T := ⟨1, by rintro _ ⟨s, _, rfl⟩; exact (hAllTri s).2.1.le⟩
    set Lsup := sSup T
    have hLsup_le1 : Lsup ≤ 1 := csSup_le hTne (by rintro _ ⟨s, _, rfl⟩; exact (hAllTri s).2.1.le)
    have hLsup_ge : ∀ s ≤ 0, uOf vStar s ≤ Lsup := fun s hs ↦ le_csSup hTbdd ⟨s, hs, rfl⟩
    have hLsup_one : Lsup = 1 := by
      by_contra hne
      have hLsup_lt1 : Lsup < 1 := lt_of_le_of_ne hLsup_le1 hne
      set m : ℝ := r * (1 / 2) * (1 - Lsup)
      have hm_pos : 0 < m := mul_pos (mul_pos hr (by norm_num)) (sub_pos.mpr hLsup_lt1)
      let h : ℝ → ℝ := fun s ↦ D * deriv (uOf vStar) s + c * uOf vStar s
      have hh : ∀ s, HasDerivAt h (-r * uOf vStar s * (1 - uOf vStar s)) s := by
        intro s
        have hd := ((hode s).2.1.hasDerivAt.const_mul D).add ((hode s).1.hasDerivAt.const_mul c)
        convert hd using 1
        linarith [(hode s).2.2]
      have hh_diff : Differentiable ℝ h := fun s ↦ (hh s).differentiableAt
      have hderiv_le : ∀ s ≤ 0, deriv h s ≤ -m := by
        intro s hs
        rw [(hh s).deriv]
        have h1 : (1 / 2 : ℝ) ≤ uOf vStar s := by
          have := hU_anti hs
          simpa only [uOf, hΦ0] using this
        have h2 : uOf vStar s ≤ Lsup := hLsup_ge s hs
        have hprod : (1 / 2 : ℝ) * (1 - Lsup) ≤ uOf vStar s * (1 - uOf vStar s) := by
          nlinarith [hLsup_lt1]
        dsimp only [m]
        nlinarith
      set ξ₁ : ℝ := -((|h 0| + c + 1) / m)
      have hξ₁ : ξ₁ ≤ 0 := neg_nonpos.mpr (div_nonneg (by positivity) hm_pos.le)
      have hmvt : h 0 - h ξ₁ ≤ (-m) * (0 - ξ₁) := by
        apply (convex_Iic (0 : ℝ)).image_sub_le_mul_sub_of_deriv_le
          hh_diff.continuous.continuousOn hh_diff.differentiableOn _ ξ₁ (mem_Iic.mpr hξ₁)
          0 (mem_Iic.mpr le_rfl) hξ₁
        intro s hs
        exact hderiv_le s (mem_Iic.mp (interior_subset hs))
      have hstep : (-m) * (0 - ξ₁) = -(|h 0| + c + 1) := by
        dsimp only [ξ₁]
        field_simp [hm_pos.ne']
        ring
      have hh_gt : c < h ξ₁ := by
        rw [hstep] at hmvt
        have habs : -|h 0| ≤ h 0 := neg_abs_le (h 0)
        linarith
      have hh_le : h ξ₁ ≤ c := by
        dsimp only [h]
        rw [(hdu_all ξ₁).deriv]
        have h1 : D * wOf vStar ξ₁ < 0 := mul_neg_of_pos_of_neg hD (hAllTri ξ₁).2.2.2
        have h2 : c * uOf vStar ξ₁ < c * 1 := mul_lt_mul_of_pos_left (hAllTri ξ₁).2.1 hcpos
        linarith
      linarith
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hgt : Lsup - ε < Lsup := sub_lt_self Lsup hε
    obtain ⟨_, ⟨ξ₁, hξ₁, rfl⟩, hUξ₁⟩ := exists_lt_of_lt_csSup hTne hgt
    filter_upwards [eventually_le_atBot ξ₁] with ξ hξ
    have h1 : uOf vStar ξ < 1 := (hAllTri ξ).2.1
    have h2 : uOf vStar ξ₁ ≤ uOf vStar ξ := hU_anti hξ
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr h1)]
    linarith [hLsup_one]
  · have hode : FisherKppWaveTheory.IsFisherKppWaveOde D r c (uOf vStar) := by
      intro ξ
      have ho := hAllTri ξ
      have hbox := openTri_mem_box hD hcpos ⟨ho.1.le, ho.2.1.le, ho.2.2.1.le, ho.2.2.2.le⟩
      have hdu : ∀ s, HasDerivAt (uOf vStar) (wOf vStar s) s := by
        intro s
        have hos := hAllTri s
        have hboxs := openTri_mem_box hD hcpos ⟨hos.1.le, hos.2.1.le, hos.2.2.1.le, hos.2.2.2.le⟩
        have h := (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).comp_hasDerivAt s
          (hΦd (1 / 2, vStar) s)
        rw [clippedField_eq_exact hboxs.1 hboxs.2] at h
        exact h
      have hderiv_eq : deriv (uOf vStar) = wOf vStar := funext fun s ↦ (hdu s).deriv
      have hdw : HasDerivAt (wOf vStar)
          (-(c / D) * wOf vStar ξ - (r / D) * uOf vStar ξ * (1 - uOf vStar ξ)) ξ := by
        have h := (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)).comp_hasDerivAt ξ
          (hΦd (1 / 2, vStar) ξ)
        rw [clippedField_eq_exact hbox.1 hbox.2] at h
        exact h
      refine ⟨(hdu ξ).differentiableAt, ?_, ?_⟩
      · rw [hderiv_eq]; exact hdw.differentiableAt
      · rw [hderiv_eq, hdw.deriv]
        have hDne : D ≠ 0 := hD.ne'
        field_simp [hDne]
        ring
    have h0_in :
        FisherKppWaveTheory.InTrappingTriangle D c (uOf vStar 0) (deriv (uOf vStar) 0) := by
      have ho := hAllTri 0
      have hbox := openTri_mem_box hD hcpos ⟨ho.1.le, ho.2.1.le, ho.2.2.1.le, ho.2.2.2.le⟩
      have h : HasDerivAt (uOf vStar) (wOf vStar 0) 0 := by
        have h' := (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).comp_hasDerivAt 0
          (hΦd (1 / 2, vStar) 0)
        rw [clippedField_eq_exact hbox.1 hbox.2] at h'
        exact h'
      rw [h.deriv]
      exact ⟨ho.1, ho.2.1, ho.2.2.1.le, ho.2.2.2⟩
    exact FisherKppWaveTheory.trapping_triangle_tendsto_zero hD hr hcrit hode h0_in

/-- Source: fisher1937_wave, pp. 355–369; etheridge2011, ch. 6. -/
theorem exists_fisherKpp_pde_travelingWave {D r c : ℝ}
    (hD : 0 < D) (hr : 0 < r) (hc : 2 * Real.sqrt (D * r) ≤ c) :
    ∃ u : ℝ → ℝ,
      FisherKppWaveTheory.IsFisherKppPdeSol D r (fun x t ↦ u (x - c * t)) ∧
      (∀ x t, 0 < u (x - c * t) ∧ u (x - c * t) < 1) ∧
      (∀ t, StrictAnti (fun x ↦ u (x - c * t))) ∧
      (∀ t, Tendsto (fun x ↦ u (x - c * t)) atBot (𝓝 1)) ∧
      (∀ t, Tendsto (fun x ↦ u (x - c * t)) atTop (𝓝 0)) := by
  obtain ⟨u, hode, hmem, hderiv, hbot, htop⟩ := exists_fisherKpp_travelingWave hD hr hc
  have hpde : FisherKppWaveTheory.IsFisherKppPdeSol D r (fun x t ↦ u (x - c * t)) :=
    (FisherKppWaveTheory.traveling_wave_pde_iff_ode D r c u).mpr hode
  have hu_anti : StrictAnti u := strictAnti_of_deriv_neg hderiv
  refine ⟨u, hpde, fun x t ↦ hmem (x - c * t), fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_⟩
  · intro x y hxy
    exact hu_anti (by linarith)
  · have hshift : Tendsto (fun x : ℝ ↦ x - c * t) atBot atBot := by
      simpa only [sub_eq_add_neg, id_eq] using
        tendsto_id.atBot_add (tendsto_const_nhds (x := -(c * t)))
    exact hbot.comp hshift
  · have hshift : Tendsto (fun x : ℝ ↦ x - c * t) atTop atTop := by
      simpa only [sub_eq_add_neg, id_eq] using
        tendsto_id.atTop_add (tendsto_const_nhds (x := -(c * t)))
    exact htop.comp hshift

end Rhone.Dynamics.FisherKppExistence
