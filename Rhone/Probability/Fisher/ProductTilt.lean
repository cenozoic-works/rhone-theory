/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Probability.Fisher.ChainRule
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Field

/-! # Product likelihoods and Fisher information for finite tilted slots -/

@[expose] public section

namespace Rhone.Probability.Fisher
open Rhone.Probability.FiniteDivergence
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {C : ι → Type*} [∀ i, Fintype (C i)]

noncomputable def slotProductLaw (q : ∀ i, FiniteLaw (C i)) : FiniteLaw (∀ i, C i) where
  mass g := ∏ i, (q i).mass (g i)
  nonneg g := Finset.prod_nonneg (fun i _ => (q i).nonneg (g i))
  total := by rw [← Fintype.prod_sum]; simp only [FiniteLaw.total, Finset.prod_const_one]

noncomputable def slotTiltNormalizer {A : Type*} [Fintype A]
    (q : FiniteLaw A) (f : A → ℝ) : ℝ :=
  ∑ a, f a * q.mass a

noncomputable def tiltSlotLaw {A : Type*} [Fintype A]
    (q : FiniteLaw A) (f : A → ℝ) (hf : ∀ a, 0 ≤ f a) (hz : 0 < slotTiltNormalizer q f) :
    FiniteLaw A where
  mass a := f a * q.mass a / slotTiltNormalizer q f
  nonneg a := div_nonneg (mul_nonneg (hf a) (q.nonneg a)) hz.le
  total := by rw [← Finset.sum_div]; exact div_self hz.ne'

noncomputable def productTiltNormalizer
    (q : ∀ i, FiniteLaw (C i)) (f : ∀ i, C i → ℝ) : ℝ :=
  ∑ g : ∀ i, C i, (∏ i, f i (g i)) * (slotProductLaw q).mass g

theorem productTiltNormalizer_eq_prod (q : ∀ i, FiniteLaw (C i))
    (f : ∀ i, C i → ℝ) :
    productTiltNormalizer q f = ∏ i, slotTiltNormalizer (q i) (f i) := by
  unfold productTiltNormalizer slotTiltNormalizer
  rw [Fintype.prod_sum]
  exact Finset.sum_congr rfl fun g _ => (Finset.prod_mul_distrib).symm

theorem productTilt_mass (q : ∀ i, FiniteLaw (C i))
    (f : ∀ i, C i → ℝ) (hf : ∀ i a, 0 ≤ f i a)
    (hz : ∀ i, 0 < slotTiltNormalizer (q i) (f i)) (g : ∀ i, C i) :
    (∏ i, f i (g i)) / productTiltNormalizer q f * (slotProductLaw q).mass g =
      (slotProductLaw fun i => tiltSlotLaw (q i) (f i) (hf i) (hz i)).mass g := by
  rw [productTiltNormalizer_eq_prod]
  change (∏ i, f i (g i)) / (∏ i, slotTiltNormalizer (q i) (f i)) *
    (∏ i, (q i).mass (g i)) =
    ∏ i, f i (g i) * (q i).mass (g i) / slotTiltNormalizer (q i) (f i)
  rw [Finset.prod_div_distrib, Finset.prod_mul_distrib]
  ring

theorem productTilt_mean_one (q : ∀ i, FiniteLaw (C i))
    (f : ∀ i, C i → ℝ) (hz : 0 < productTiltNormalizer q f) :
    (∑ g : ∀ i, C i, (∏ i, f i (g i)) / productTiltNormalizer q f *
      (slotProductLaw q).mass g) = 1 := by
  calc
    _ = (∑ g : ∀ i, C i, ((∏ i, f i (g i)) * (slotProductLaw q).mass g) /
        productTiltNormalizer q f) := Finset.sum_congr rfl fun _ _ => by ring
    _ = 1 := by rw [← Finset.sum_div]; exact div_self hz.ne'

private theorem fisherScore_slotProductLaw_fin (n : ℕ) {A : Fin n → Type*}
    [∀ i, Fintype (A i)] (p : ℝ → ∀ i, FiniteLaw (A i)) (θ : ℝ)
    (hd : ∀ i a, DifferentiableAt ℝ (fun t => (p t i).mass a) θ) :
    fisherScore (fun t g => (slotProductLaw (p t)).mass g) θ =
      ∑ i, fisherScore (fun t a => (p t i).mass a) θ := by
  induction n with
  | zero => simp [fisherScore, slotProductLaw]
  | succ n ih =>
    let tail (t : ℝ) := slotProductLaw (fun i : Fin n => p t i.succ)
    have htail (g : ∀ i : Fin n, A i.succ) :
        DifferentiableAt ℝ (fun t => (tail t).mass g) θ := by
      exact DifferentiableAt.fun_finsetProd (u := Finset.univ) (fun i _ => hd i.succ (g i))
    have hj : fisherScore (fun t g => (slotProductLaw (p t)).mass g) θ =
        fisherScore (fun t z => (jointLaw (p t 0) (fun _ => tail t)).mass z) θ := by
      unfold fisherScore
      rw [← Equiv.sum_comp (Fin.consEquiv A)]
      refine Finset.sum_congr rfl fun z _ => ?_
      obtain ⟨a, g⟩ := z
      have h (s : ℝ) : (slotProductLaw (p s)).mass (Fin.consEquiv A (a, g)) =
          (jointLaw (p s 0) (fun _ => tail s)).mass (a, g) := by
        simp [slotProductLaw, Fin.consEquiv, Fin.prod_univ_succ, jointLaw, tail]
      simp only [h]
    rw [hj, fisherScore_jointLaw _ _ _ (hd 0) (fun _ g => htail g)]
    rw [← Finset.sum_mul, (p θ 0).total, one_mul, Fin.sum_univ_succ]
    congr 1
    exact ih (fun t i => p t i.succ) (fun i a => hd i.succ a)

theorem fisherScore_slotProductLaw (p : ℝ → ∀ i, FiniteLaw (C i)) (θ : ℝ)
    (hd : ∀ i a, DifferentiableAt ℝ (fun t => (p t i).mass a) θ) :
    fisherScore (fun t g => (slotProductLaw (p t)).mass g) θ =
      ∑ i, fisherScore (fun t a => (p t i).mass a) θ := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let pFin (t : ℝ) (i : Fin (Fintype.card ι)) := p t (e i)
  have hmass (t : ℝ) (g : ∀ i, C (e i)) :
      (slotProductLaw (p t)).mass ((Equiv.piCongrLeft C e) g) =
        (slotProductLaw (pFin t)).mass g := by
    change (∏ i, (p t i).mass ((Equiv.piCongrLeft C e) g i)) =
      ∏ i, (p t (e i)).mass (g i)
    rw [← Equiv.prod_comp e]
    exact Finset.prod_congr rfl fun i _ => by rw [Equiv.piCongrLeft_apply_apply]
  calc
    _ = fisherScore (fun t g => (slotProductLaw (pFin t)).mass g) θ := by
      unfold fisherScore
      rw [← Equiv.sum_comp (Equiv.piCongrLeft C e)]
      exact Finset.sum_congr rfl fun g _ => by simp only [hmass]
    _ = ∑ i, fisherScore (fun t a => (pFin t i).mass a) θ :=
      fisherScore_slotProductLaw_fin _ pFin θ (fun i a => hd (e i) a)
    _ = _ := Equiv.sum_comp e (fun i => fisherScore (fun t a => (p t i).mass a) θ)

section Slot
variable {A : Type*} [Fintype A]

theorem slotTiltNormalizer_pos (q : FiniteLaw A) (f : A → ℝ) (hf : ∀ a, 0 < f a) :
    0 < slotTiltNormalizer q f := by
  classical
  obtain ⟨a, ha⟩ : ∃ a, 0 < q.mass a := by
    by_contra! hz
    have hzero : (∑ a, q.mass a) = 0 :=
      Finset.sum_eq_zero (fun a _ => le_antisymm (hz a) (q.nonneg a))
    rw [q.total] at hzero
    norm_num at hzero
  exact Finset.sum_pos' (fun a _ => mul_nonneg (hf a).le (q.nonneg a))
    ⟨a, Finset.mem_univ a, mul_pos (hf a) ha⟩

noncomputable def tiltSlotFamily (q : FiniteLaw A) (f : ℝ → A → ℝ)
    (hf : ∀ t a, 0 < f t a) (t : ℝ) : FiniteLaw A :=
  tiltSlotLaw q (f t) (fun a => (hf t a).le) (slotTiltNormalizer_pos q (f t) (hf t))

noncomputable def slotScoreVariance (p : FiniteLaw A) (s : A → ℝ) : ℝ :=
  (∑ a, p.mass a * (s a)^2) - (∑ a, p.mass a * s a)^2

theorem hasDerivAt_tiltSlotFamily_mass (q : FiniteLaw A) (f : ℝ → A → ℝ)
    (hf : ∀ t a, 0 < f t a) (θ : ℝ)
    (hd : ∀ a, DifferentiableAt ℝ (fun t => f t a) θ) (a : A) :
    HasDerivAt (fun t => (tiltSlotFamily q f hf t).mass a)
      ((tiltSlotFamily q f hf θ).mass a *
        (deriv (fun t => Real.log (f t a)) θ -
          ∑ x, (tiltSlotFamily q f hf θ).mass x * deriv (fun t => Real.log (f t x)) θ)) θ := by
  let z := fun t => slotTiltNormalizer q (f t)
  let score := fun x => deriv (fun t => Real.log (f t x)) θ
  let mean := ∑ x, (tiltSlotFamily q f hf θ).mass x * score x
  have hz : z θ ≠ 0 := (slotTiltNormalizer_pos q _ (hf θ)).ne'
  have hdf (x : A) : HasDerivAt (fun t => f t x) (f θ x * score x) θ := by
    have hscore : score x = deriv (fun t => f t x) θ / f θ x :=
      ((hd x).hasDerivAt.log (hf θ x).ne').deriv
    rw [hscore, mul_div_cancel₀ _ (hf θ x).ne']
    exact (hd x).hasDerivAt
  have hdz : HasDerivAt z (z θ * mean) θ := by
    have hd' : HasDerivAt z (∑ x, (f θ x * score x) * q.mass x) θ := by
      apply HasDerivAt.fun_sum
      exact fun x _ => (hdf x).mul_const _
    convert hd' using 1
    unfold mean
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    change z θ * (f θ x * q.mass x / z θ * score x) = _
    field_simp
  have hh := ((hdf a).mul_const (q.mass a)).div hdz hz
  have hvalue : (f θ a * score a * q.mass a * z θ - f θ a * q.mass a * (z θ * mean)) /
      (z θ)^2 = (f θ a * q.mass a / z θ) * (score a - mean) := by
    field_simp
  rw [hvalue] at hh
  exact hh

theorem fisherScore_tiltSlotFamily (q : FiniteLaw A) (f : ℝ → A → ℝ)
    (hf : ∀ t a, 0 < f t a) (θ : ℝ)
    (hd : ∀ a, DifferentiableAt ℝ (fun t => f t a) θ) :
    fisherScore (fun t a => (tiltSlotFamily q f hf t).mass a) θ =
      slotScoreVariance (tiltSlotFamily q f hf θ)
        (fun a => deriv (fun t => Real.log (f t a)) θ) := by
  let p := tiltSlotFamily q f hf θ
  let s := fun a => deriv (fun t => Real.log (f t a)) θ
  let m := ∑ x, p.mass x * s x
  have hpoint (a : A) : deriv (fun t => (tiltSlotFamily q f hf t).mass a) θ ^ 2 /
      p.mass a = p.mass a * (s a - m)^2 := by
    rw [(hasDerivAt_tiltSlotFamily_mass q f hf θ hd a).deriv]
    change (p.mass a * (s a - m))^2 / p.mass a = _
    by_cases h : p.mass a = 0
    · simp [h]
    · field_simp
  unfold fisherScore
  change (∑ a, deriv (fun t => (tiltSlotFamily q f hf t).mass a) θ ^ 2 / p.mass a) = _
  simp_rw [hpoint]
  change (∑ a, p.mass a * (s a - m)^2) = (∑ a, p.mass a * (s a)^2) - m^2
  have he (a : A) : p.mass a * (s a - m)^2 =
      p.mass a * (s a)^2 - 2*m*(p.mass a*s a) + m^2*p.mass a := by ring
  simp_rw [he]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, p.total]
  change _ - 2*m*m + m^2*1 = _
  ring
end Slot

theorem fisherScore_productTilt
    (q : ∀ i, FiniteLaw (C i)) (f : ℝ → ∀ i, C i → ℝ)
    (hf : ∀ t i a, 0 < f t i a) (θ : ℝ)
    (hd : ∀ i a, DifferentiableAt ℝ (fun t => f t i a) θ) :
    fisherScore (fun t g => (∏ i, f t i (g i)) / productTiltNormalizer q (f t) *
      (slotProductLaw q).mass g) θ =
      ∑ i, slotScoreVariance
        (tiltSlotFamily (q i) (fun t => f t i) (fun t => hf t i) θ)
        (fun a => deriv (fun t => Real.log (f t i a)) θ) := by
  let p (t : ℝ) (i : ι) := tiltSlotFamily (q i) (fun t => f t i) (fun t => hf t i) t
  have he : (fun t g => (∏ i, f t i (g i)) / productTiltNormalizer q (f t) *
      (slotProductLaw q).mass g) = fun t g => (slotProductLaw (p t)).mass g := by
    funext t g
    exact productTilt_mass q (f t) (fun i a => (hf t i a).le)
      (fun i => slotTiltNormalizer_pos (q i) (f t i) (hf t i)) g
  rw [he, fisherScore_slotProductLaw p θ (fun i a =>
    (hasDerivAt_tiltSlotFamily_mass (q i) (fun t => f t i) (fun t => hf t i) θ (hd i)
      a).differentiableAt)]
  exact Finset.sum_congr rfl fun i _ =>
    fisherScore_tiltSlotFamily (q i) (fun t => f t i) (fun t => hf t i) θ (hd i)

end Rhone.Probability.Fisher
