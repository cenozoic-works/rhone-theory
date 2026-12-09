/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.Structured.SteppingStoneIBD
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import Mathlib.Analysis.Normed.Ring.Finite
public import Mathlib.Data.ZMod.Basic

/-! # Finite stepping-stone identity by descent in Fourier coordinates -/

@[expose] public section

namespace Rhone.Coalescent.SteppingStoneIBD

open Finset

variable {S : Type*} [Fintype S] [DecidableEq S]

private theorem survivorStep_contract (C : Rhone.MarkovChain.FinChain S)
    (q a D : ℝ) (hq : 0 ≤ q) (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (f g : Matrix S S ℝ) (hD : ∀ i j, |f i j - g i j| ≤ D) (x y : S) :
    |survivorStep C q a f x y - survivorStep C q a g x y| ≤ q * D := by
  let parent (f : Matrix S S ℝ) (i j : S) : ℝ :=
    f i j + if i = j then a * (1 - f i i) else 0
  have hp (i j : S) : |parent f i j - parent g i j| ≤ D := by
    by_cases h : i = j
    · subst j
      have e : parent f i i - parent g i i = (1 - a) * (f i i - g i i) := by
        simp [parent]
        ring
      rw [e, abs_mul, abs_of_nonneg (sub_nonneg.mpr ha.2)]
      calc
        _ ≤ (1 - a) * D := mul_le_mul_of_nonneg_left (hD i i) (sub_nonneg.mpr ha.2)
        _ ≤ D := by
          have hD0 := (abs_nonneg (f i i - g i i)).trans (hD i i)
          exact mul_le_of_le_one_left hD0 (by linarith [ha.1])
    · simpa [parent, h] using hD i j
  change |q * (∑ i, ∑ j, C.P x i * C.P y j * parent f i j) -
      q * (∑ i, ∑ j, C.P x i * C.P y j * parent g i j)| ≤ q * D
  simp_rw [← mul_sub, ← sum_sub_distrib, ← mul_sub]
  rw [abs_mul, abs_of_nonneg hq]
  apply mul_le_mul_of_nonneg_left _ hq
  calc
    _ ≤ ∑ i, |∑ j, C.P x i * C.P y j * (parent f i j - parent g i j)| := abs_sum_le_sum_abs ..
    _ ≤ ∑ i, ∑ j, C.P x i * C.P y j * D := by
      apply sum_le_sum
      intro i _
      refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun j _ => ?_)
      rw [abs_mul, abs_of_nonneg (mul_nonneg (C.nonneg x i) (C.nonneg y j))]
      exact mul_le_mul_of_nonneg_left (hp i j) (mul_nonneg (C.nonneg x i) (C.nonneg y j))
    _ = D := by
      simp_rw [mul_assoc, ← mul_sum, ← sum_mul, C.row_sum, one_mul]

theorem identityByDescent_unique [Nonempty S] (C : Rhone.MarkovChain.FinChain S) (q a : ℝ)
    (hq : q ∈ Set.Ico (0 : ℝ) 1) (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    ∃! f : Matrix S S ℝ, f = survivorStep C q a f := by
  refine ⟨identityByDescent C q a, identityByDescent_step C q a ⟨hq.1, hq.2.le⟩ ha, ?_⟩
  intro f hf
  let g := identityByDescent C q a
  have hg : g = survivorStep C q a g := identityByDescent_step C q a ⟨hq.1, hq.2.le⟩ ha
  obtain ⟨p, -, hp⟩ := exists_max_image (univ : Finset (S × S))
    (fun p => |f p.1 p.2 - g p.1 p.2|) univ_nonempty
  let D := |f p.1 p.2 - g p.1 p.2|
  have hD (i j : S) : |f i j - g i j| ≤ D := hp (i,j) (mem_univ _)
  have h : D ≤ q * D := by
    have h' := survivorStep_contract C q a D hq.1 ha f g hD p.1 p.2
    rwa [← hf, ← hg] at h'
  have h0 : D = 0 := by
    have hD0 : 0 ≤ D := abs_nonneg _
    by_contra he
    exact (not_lt_of_ge h) (mul_lt_of_lt_one_left (lt_of_le_of_ne hD0 (Ne.symm he)) hq.2)
  ext i j
  have h' := hD i j
  rw [h0, abs_nonpos_iff, sub_eq_zero] at h'
  exact h'

variable [AddCommGroup S]

noncomputable def steppingFourier (f : S → ℝ) (χ : AddChar S ℂ) : ℂ :=
  ∑ x, (f x : ℂ) * χ x

omit [DecidableEq S] in
private theorem sum_character_shift (g : S → ℝ) (χ : AddChar S ℂ) (t : S) :
    (∑ z, (g (z + t) : ℂ) * χ z) = steppingFourier g χ * χ (-t) := by
  unfold steppingFourier
  rw [sum_mul]
  trans ∑ z, ((g (z + t) : ℂ) * χ (z + t)) * χ (-t)
  · apply sum_congr rfl
    intro z _
    rw [mul_assoc, ← χ.map_add_eq_mul, add_neg_cancel_right]
  · exact Equiv.sum_comp (shift t) (fun z => (g z : ℂ) * χ z * χ (-t))

omit [DecidableEq S] in
private theorem migration_fourier_norm_le_one (w : S → ℝ) (hw : ∀ x, 0 ≤ w x)
    (hmass : ∑ x, w x = 1) (χ : AddChar S ℂ) :
    ‖steppingFourier w χ‖ ≤ 1 := by
  calc
    _ ≤ ∑ x, ‖(w x : ℂ) * χ x‖ := norm_sum_le ..
    _ = 1 := by simp [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw _), hmass]

private theorem identityByDescent_displacement (w : S → ℝ) (hw : ∀ x, 0 ≤ w x)
    (hmass : ∑ x, w x = 1) (q a : ℝ) (i j : S) :
    identityByDescent (migration w hw hmass) q a i j =
      identityByDescent (migration w hw hmass) q a 0 (j - i) := by
  have h := identityByDescent_invariant (migration w hw hmass) q a (shift (-i))
    (fun x y => by
      change w ((y + -i) - (x + -i)) = w (y - x)
      congr 1
      abel) i j
  simpa [shift, sub_eq_add_neg] using h.symm

private theorem steppingFourier_recurrence (w : S → ℝ) (hw : ∀ x, 0 ≤ w x)
    (hmass : ∑ x, w x = 1) (hs : ∀ x, w (-x) = w x) (q a : ℝ)
    (hq : q ∈ Set.Ico (0 : ℝ) 1) (ha : a ∈ Set.Icc (0 : ℝ) 1) (χ : AddChar S ℂ) :
    let F := identityByDescent (migration w hw hmass) q a 0
    steppingFourier F χ = (q : ℂ) * steppingFourier w χ ^ 2 *
      (steppingFourier F χ + (a * (1 - F 0) : ℝ)) := by
  let C := migration w hw hmass
  let F := identityByDescent C q a 0
  let G : S → ℝ := fun z => F z + if z = 0 then a * (1 - F 0) else 0
  have hFg (z : S) : F z = q * ∑ u, ∑ v, w u * w v * G (z + v - u) := by
    have hstep := congrFun (congrFun (identityByDescent_step C q a ⟨hq.1,hq.2.le⟩ ha) 0) z
    change _ = q * ∑ u, ∑ v, w (u - 0) * w (v - z) *
      (identityByDescent C q a u v + if u = v then a * (1 - identityByDescent C q a u u)
        else 0) at hstep
    simp only [sub_zero] at hstep
    change F z = _ at hstep
    rw [hstep]
    congr 1
    apply sum_congr rfl
    intro u _
    rw [← Equiv.sum_comp (shift z)]
    apply sum_congr rfl
    intro v _
    have hd : (v + z) - u = z + v - u := by abel
    have h' : identityByDescent C q a u (v + z) = F (z + v - u) := by
      simpa only [hd] using identityByDescent_displacement w hw hmass q a u (v + z)
    have h'' : identityByDescent C q a u u = F 0 := by
      simpa only [sub_self] using identityByDescent_displacement w hw hmass q a u u
    change w u * w ((v + z) - z) *
      (identityByDescent C q a u (v + z) +
        if u = v + z then a * (1 - identityByDescent C q a u u) else 0) = _
    rw [add_sub_cancel_right, h', h'']
    simp [G, sub_eq_zero, add_comm z v, eq_comm]
  have hGF : steppingFourier G χ = steppingFourier F χ + (a * (1 - F 0) : ℝ) := by
    unfold steppingFourier
    simp only [G, Complex.ofReal_add, add_mul, sum_add_distrib]
    congr 1
    rw [sum_eq_single 0]
    · simp
    · intro x _ hx
      simp [hx]
    · simp
  have hsymχ : (∑ v, (w v : ℂ) * χ (-v)) = steppingFourier w χ := by
    rw [← Equiv.sum_comp (Equiv.neg S)]
    simp [hs, steppingFourier]
  have hterm (u v : S) :
      (∑ z, (G (z + v - u) : ℂ) * χ z) = steppingFourier G χ * χ (u - v) := by
    have he (z : S) : z + v - u = z + (v-u) := by abel
    simpa only [he, neg_sub] using sum_character_shift G χ (v-u)
  change steppingFourier F χ = _
  calc
    steppingFourier F χ =
        ∑ z, ∑ u, ∑ v, ((q : ℂ) * w u * w v) * ((G (z + v - u) : ℂ) * χ z) := by
      unfold steppingFourier
      simp_rw [hFg, Complex.ofReal_mul, Complex.ofReal_sum, mul_sum, sum_mul]
      apply sum_congr rfl
      intro z _
      apply sum_congr rfl
      intro u _
      exact sum_congr rfl fun v _ => by push_cast; ring
    _ = ∑ u, ∑ v, ((q : ℂ) * w u * w v) * (steppingFourier G χ * χ (u-v)) := by
      rw [sum_comm]
      apply sum_congr rfl
      intro u _
      rw [sum_comm]
      apply sum_congr rfl
      intro v _
      rw [← mul_sum, hterm]
    _ = (q : ℂ) * steppingFourier w χ ^ 2 *
        (steppingFourier F χ + (a * (1 - F 0) : ℝ)) := by
      have e (u v : S) : χ (u-v) = χ u * χ (-v) := by
        rw [sub_eq_add_neg, χ.map_add_eq_mul]
      rw [← hGF]
      simp_rw [e]
      let g := steppingFourier G χ
      change (∑ u, ∑ v, ((q : ℂ) * w u * w v) * (g * (χ u * χ (-v)))) = _
      have hwχ : (∑ u, (w u : ℂ) * χ u) = steppingFourier w χ := rfl
      calc
        _ = (q : ℂ) * ((∑ u, (w u : ℂ) * χ u) * (∑ v, (w v : ℂ) * χ (-v))) * g := by
          simp only [mul_sum, sum_mul]
          rw [sum_comm]
          apply sum_congr rfl
          intro u _
          exact sum_congr rfl fun v _ => by ring
        _ = _ := by rw [hwχ, hsymχ, pow_two]

theorem steppingFourier_identityByDescent (w : S → ℝ) (hw : ∀ x, 0 ≤ w x)
    (hmass : ∑ x, w x = 1) (hs : ∀ x, w (-x) = w x) (q a : ℝ)
    (hq : q ∈ Set.Ico (0 : ℝ) 1) (ha : a ∈ Set.Icc (0 : ℝ) 1) (χ : AddChar S ℂ) :
    let F := identityByDescent (migration w hw hmass) q a 0
    steppingFourier F χ =
      (a * (1 - F 0) : ℝ) * ((q : ℂ) * steppingFourier w χ ^ 2) /
        (1 - (q : ℂ) * steppingFourier w χ ^ 2) := by
  let F := identityByDescent (migration w hw hmass) q a 0
  let r := (q : ℂ) * steppingFourier w χ ^ 2
  have hr : ‖r‖ < 1 := by
    dsimp [r]
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hq.1]
    exact (mul_le_of_le_one_right hq.1
      (pow_le_one₀ (norm_nonneg _) (migration_fourier_norm_le_one w hw hmass χ))).trans_lt hq.2
  have hden : 1 - r ≠ 0 := by
    intro h
    rw [sub_eq_zero.mp h |>.symm, norm_one] at hr
    exact (lt_irrefl _ hr)
  change steppingFourier F χ = _ / (1-r)
  apply (eq_div_iff hden).2
  have h := steppingFourier_recurrence w hw hmass hs q a hq ha χ
  change steppingFourier F χ = r * (steppingFourier F χ + (a * (1 - F 0) : ℝ)) at h
  linear_combination h

noncomputable def steppingFourierTransfer (q : ℝ) (z : ℂ) : ℂ :=
  ((q : ℂ) * z ^ 2) / (1 - (q : ℂ) * z ^ 2)

theorem steppingFourier_identityByDescent_normalized (w : S → ℝ) (hw : ∀ x, 0 ≤ w x)
    (hmass : ∑ x, w x = 1) (hs : ∀ x, w (-x) = w x) (q a : ℝ)
    (hq : q ∈ Set.Ico (0 : ℝ) 1) (ha : a ∈ Set.Ioc (0 : ℝ) 1) (χ : AddChar S ℂ) :
    let F := identityByDescent (migration w hw hmass) q a 0
    let R (ψ : AddChar S ℂ) := steppingFourierTransfer q (steppingFourier w ψ)
    steppingFourier F χ = (a : ℂ) * R χ /
      (1 + (a : ℂ) * ((∑ ψ, R ψ) / (Fintype.card S : ℂ))) := by
  let F := identityByDescent (migration w hw hmass) q a 0
  let R (ψ : AddChar S ℂ) := steppingFourierTransfer q (steppingFourier w ψ)
  let c : ℂ := (a * (1 - F 0) : ℝ)
  let b : ℂ := (∑ ψ, R ψ) / (Fintype.card S : ℂ)
  have hf (ψ : AddChar S ℂ) : steppingFourier F ψ = c * R ψ := by
    simpa only [c, R, steppingFourierTransfer, mul_div_assoc] using
      steppingFourier_identityByDescent w hw hmass hs q a hq ⟨ha.1.le, ha.2⟩ ψ
  have hsum : (∑ ψ : AddChar S ℂ, steppingFourier F ψ) =
      (Fintype.card S : ℂ) * (F 0 : ℂ) := by
    unfold steppingFourier
    rw [sum_comm]
    simp_rw [← mul_sum, AddChar.sum_apply_eq_ite]
    rw [sum_eq_single 0]
    · simp [mul_comm]
    · intro x _ hx
      simp [hx]
    · simp
  have hsum' : (∑ ψ : AddChar S ℂ, steppingFourier F ψ) = c * ∑ ψ, R ψ := by
    simp_rw [hf, mul_sum]
  have hcard : (Fintype.card S : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hF0 : (F 0 : ℂ) = c * b := by
    dsimp only [b]
    rw [← mul_div_assoc]
    apply (eq_div_iff hcard).2
    rw [mul_comm, ← hsum, hsum']
  have hc : c = (a : ℂ) * (1 - (F 0 : ℂ)) := by simp [c]
  have hnorm : c * (1 + (a : ℂ) * b) = a := by
    linear_combination hc - (a : ℂ) * hF0
  have hden : 1 + (a : ℂ) * b ≠ 0 := by
    intro e
    rw [e, mul_zero] at hnorm
    exact ha.1.ne' (by exact_mod_cast hnorm.symm)
  change steppingFourier F χ = (a : ℂ) * R χ / (1 + (a : ℂ) * b)
  rw [hf]
  apply (eq_div_iff hden).2
  rw [mul_right_comm, hnorm]

section Torus

abbrev FiniteTorus (d L : ℕ) := Fin d → ZMod L

def torusUnit (d L : ℕ) (i : Fin d) : FiniteTorus d L := fun j => if j = i then 1 else 0

noncomputable def nearestNeighborWeight (d L : ℕ) (m : ℝ) (z : FiniteTorus d L) : ℝ :=
  (if z = 0 then 1 - m else 0) + m / (2 * d) * ∑ i : Fin d,
    ((if z = torusUnit d L i then 1 else 0) + (if z = -torusUnit d L i then 1 else 0))

theorem nearestNeighborWeight_nonneg {d L : ℕ} (m : ℝ)
    (hm : m ∈ Set.Icc (0 : ℝ) 1) (z : FiniteTorus d L) : 0 ≤ nearestNeighborWeight d L m z := by
  unfold nearestNeighborWeight
  apply add_nonneg
  · split <;> linarith [hm.2]
  · apply mul_nonneg (div_nonneg hm.1 (by positivity))
    exact sum_nonneg fun i _ => add_nonneg (by split <;> norm_num) (by split <;> norm_num)

theorem nearestNeighborWeight_sum {d L : ℕ} [NeZero L] (hd : 0 < d) (m : ℝ) :
    ∑ z, nearestNeighborWeight d L m z = 1 := by
  unfold nearestNeighborWeight
  rw [sum_add_distrib, ← mul_sum, sum_comm]
  simp only [sum_add_distrib, sum_ite_eq', mem_univ, ite_true, sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  field_simp
  ring

theorem nearestNeighborWeight_symmetric {d L : ℕ} (m : ℝ) (z : FiniteTorus d L) :
    nearestNeighborWeight d L m (-z) = nearestNeighborWeight d L m z := by
  unfold nearestNeighborWeight
  congr 2
  · simp
  · apply sum_congr rfl
    intro i _
    have he (a : FiniteTorus d L) : -z = a ↔ z = -a := by
      constructor <;> intro h <;> simpa using congrArg Neg.neg h
    simp only [he, neg_neg]
    exact add_comm _ _

noncomputable def nearestNeighborSymbol (d L : ℕ) (m : ℝ)
    (χ : AddChar (FiniteTorus d L) ℂ) : ℂ :=
  (1 - m : ℝ) + (m / (2 * d) : ℝ) * ∑ i : Fin d,
    (χ (torusUnit d L i) + χ (-torusUnit d L i))

theorem nearestNeighborWeight_fourier {d L : ℕ} [NeZero L] (m : ℝ)
    (χ : AddChar (FiniteTorus d L) ℂ) :
    steppingFourier (nearestNeighborWeight d L m) χ = nearestNeighborSymbol d L m χ := by
  have hpoint (u : FiniteTorus d L) (c : ℝ) :
      (∑ z, ((if z = u then c else 0 : ℝ) : ℂ) * χ z) = (c : ℂ) * χ u := by
    rw [sum_eq_single u]
    · simp
    · intro z _ hz
      simp [hz]
    · simp
  unfold steppingFourier nearestNeighborWeight nearestNeighborSymbol
  simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_sum, add_mul, sum_add_distrib]
  congr 1
  · simpa using hpoint 0 (1 - m)
  · simp_rw [mul_assoc, ← mul_sum]
    congr 1
    simp_rw [add_mul, sum_mul, sum_add_distrib]
    congr 1
    · rw [sum_comm]
      apply sum_congr rfl
      intro i _
      simpa using hpoint (torusUnit d L i) 1
    · rw [sum_comm]
      apply sum_congr rfl
      intro i _
      simpa using hpoint (-torusUnit d L i) 1

noncomputable def torusMigration {d L : ℕ} [NeZero L] (hd : 0 < d) (m : ℝ)
    (hm : m ∈ Set.Icc (0 : ℝ) 1) : Rhone.MarkovChain.FinChain (FiniteTorus d L) :=
  migration (nearestNeighborWeight d L m) (nearestNeighborWeight_nonneg m hm)
    (nearestNeighborWeight_sum hd m)

theorem finiteTorus_identityByDescent_fourier {d L : ℕ} [NeZero L]
    (hd : 0 < d) (m : ℝ) (hm : m ∈ Set.Icc (0 : ℝ) 1)
    (μ : ℝ) (hμ : μ ∈ Set.Ioc (0 : ℝ) 1) (M : ℕ) (hM : 2 ≤ M)
    (χ : AddChar (FiniteTorus d L) ℂ) :
    let C := torusMigration hd m hm (L := L)
    let q := (1 - μ) ^ 2
    let a := 1 / (M : ℝ)
    let F := identityByDescent C q a 0
    let R (ψ : AddChar (FiniteTorus d L) ℂ) :=
      steppingFourierTransfer q (nearestNeighborSymbol d L m ψ)
    (∃! ψ : Matrix (FiniteTorus d L) (FiniteTorus d L) ℝ, ψ = survivorStep C q a ψ) ∧
      steppingFourier F χ = (a : ℂ) * R χ /
        (1 + (a : ℂ) * ((∑ ψ, R ψ) / (Fintype.card (FiniteTorus d L) : ℂ))) := by
  have hq : (1 - μ) ^ 2 ∈ Set.Ico (0 : ℝ) 1 :=
    ⟨sq_nonneg _, pow_lt_one₀ (sub_nonneg.mpr hμ.2) (by linarith [hμ.1]) (by decide)⟩
  have ha : 1 / (M : ℝ) ∈ Set.Ioc (0 : ℝ) 1 := by
    have hcast : (1 : ℝ) ≤ M := by exact_mod_cast (by omega : 1 ≤ M)
    exact ⟨by positivity, (div_le_one (by positivity)).mpr hcast⟩
  refine ⟨identityByDescent_unique (torusMigration hd m hm) _ _ hq ⟨ha.1.le, ha.2⟩, ?_⟩
  have h := steppingFourier_identityByDescent_normalized (nearestNeighborWeight d L m)
    (nearestNeighborWeight_nonneg m hm) (nearestNeighborWeight_sum hd m)
    (nearestNeighborWeight_symmetric m) _ _ hq ha χ
  simpa only [torusMigration, nearestNeighborWeight_fourier] using h

end Torus

end Rhone.Coalescent.SteppingStoneIBD
