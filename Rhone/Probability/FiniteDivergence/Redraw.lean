/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Probability.FiniteDivergence.Basic
public import Rhone.Probability.FiniteDivergence.Gibbs
public import Rhone.Probability.FiniteDivergence.Tensorisation

/-! # Mixtures: KL of a mixture is at most the mean KL of its components -/

@[expose] public section

namespace Rhone.Probability.FiniteDivergence

open Finset

variable {Z X : Type*} [Fintype Z] [Fintype X]

noncomputable def mixture (w : FiniteLaw Z) (Q : Z → FiniteLaw X) : FiniteLaw X where
  mass := fun x => ∑ z, w.mass z * (Q z).mass x
  nonneg := by
    intro x
    exact Finset.sum_nonneg (fun z _ => mul_nonneg (w.nonneg z) ((Q z).nonneg x))
  total := by
    rw [Finset.sum_comm]
    have h : ∀ z, ∑ x, w.mass z * (Q z).mass x = w.mass z := by
      intro z
      rw [← Finset.mul_sum, (Q z).total, mul_one]
    simp_rw [h]
    exact w.total

private theorem le_mixture (w : FiniteLaw Z) (Q : Z → FiniteLaw X) (z : Z) (x : X) :
    w.mass z * (Q z).mass x ≤ (mixture w Q).mass x := by
  change w.mass z * (Q z).mass x ≤ ∑ z', w.mass z' * (Q z').mass x
  exact Finset.single_le_sum (f := fun z' => w.mass z' * (Q z').mass x)
    (fun z' _ => mul_nonneg (w.nonneg z') ((Q z').nonneg x)) (Finset.mem_univ z)

private theorem absCont_mixture (w : FiniteLaw Z) (Q : Z → FiniteLaw X) (z : Z) (hz : 0 < w.mass z)
    :
    AbsCont (Q z) (mixture w Q) := by
  intro x hx
  have h := le_mixture w Q z x
  rw [hx] at h
  have h0 : w.mass z * (Q z).mass x = 0 := le_antisymm h (mul_nonneg (w.nonneg z) ((Q z).nonneg x))
  rcases mul_eq_zero.mp h0 with h1 | h1
  · exact absurd h1 hz.ne'
  · exact h1

theorem compensation (w : FiniteLaw Z) (Q : Z → FiniteLaw X) (p : FiniteLaw X)
    (hac : ∀ z, 0 < w.mass z → AbsCont (Q z) p) :
    ∑ z, w.mass z * kl (Q z) p
      = ∑ z, w.mass z * kl (Q z) (mixture w Q) + kl (mixture w Q) p := by
  have hpt : ∀ z x, w.mass z * ((Q z).mass x * Real.log ((Q z).mass x / p.mass x))
      = w.mass z * ((Q z).mass x * Real.log ((Q z).mass x / (mixture w Q).mass x))
        + w.mass z * (Q z).mass x * Real.log ((mixture w Q).mass x / p.mass x) := by
    intro z x
    rcases (w.nonneg z).lt_or_eq with hz | hz
    · rcases ((Q z).nonneg x).lt_or_eq with hQ | hQ
      · have hm : 0 < (mixture w Q).mass x :=
          lt_of_lt_of_le (mul_pos hz hQ) (le_mixture w Q z x)
        have hp : 0 < p.mass x := by
          rcases (p.nonneg x).lt_or_eq with h | h
          · exact h
          · exact absurd (hac z hz x h.symm) hQ.ne'
        rw [Real.log_div hQ.ne' hp.ne', Real.log_div hQ.ne' hm.ne', Real.log_div hm.ne' hp.ne']
        ring
      · rw [← hQ]
        simp
    · rw [← hz]
      simp
  have hz : ∀ z, w.mass z * kl (Q z) p
      = w.mass z * kl (Q z) (mixture w Q)
        + ∑ x, w.mass z * (Q z).mass x * Real.log ((mixture w Q).mass x / p.mass x) := by
    intro z
    unfold kl
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun x _ => hpt z x)
  have hlast : ∑ z, ∑ x, w.mass z * (Q z).mass x * Real.log ((mixture w Q).mass x / p.mass x)
      = kl (mixture w Q) p := by
    rw [Finset.sum_comm]
    unfold kl
    apply Finset.sum_congr rfl
    intro x _
    rw [← Finset.sum_mul]
    rfl
  rw [Finset.sum_congr rfl (fun z _ => hz z), Finset.sum_add_distrib, hlast]

private theorem wkl_nonneg (w : FiniteLaw Z) (Q : Z → FiniteLaw X) (z : Z) :
    0 ≤ w.mass z * kl (Q z) (mixture w Q) := by
  rcases (w.nonneg z).lt_or_eq with hz | hz
  · exact mul_nonneg hz.le (gibbs _ _ (absCont_mixture w Q z hz))
  · rw [← hz, zero_mul]

theorem kl_mixture_le (w : FiniteLaw Z) (Q : Z → FiniteLaw X) (p : FiniteLaw X)
    (hac : ∀ z, 0 < w.mass z → AbsCont (Q z) p) :
    kl (mixture w Q) p ≤ ∑ z, w.mass z * kl (Q z) p := by
  have h := compensation w Q p hac
  have hnn : 0 ≤ ∑ z, w.mass z * kl (Q z) (mixture w Q) :=
    Finset.sum_nonneg (fun z _ => wkl_nonneg w Q z)
  linarith

private theorem redraw_prodN_absCont {q p : FiniteLaw X} (hac : AbsCont q p) (N : ℕ) :
    AbsCont (prodN q N) (prodN p N) := by
  intro v hv0
  have hv0' : (∏ i : Fin N, p.mass (v i)) = 0 := hv0
  obtain ⟨i0, _, hi0⟩ := Finset.prod_eq_zero_iff.mp hv0'
  exact Finset.prod_eq_zero (Finset.mem_univ i0) (hac (v i0) hi0)

theorem kept_secret (w : FiniteLaw Z) (Q : Z → FiniteLaw X) (p : FiniteLaw X) (N : ℕ)
    (hac : ∀ z, 0 < w.mass z → AbsCont (Q z) p) :
    kl (mixture w (fun z => prodN (Q z) N)) (prodN p N)
      = (N : ℝ) * ∑ z, w.mass z * kl (Q z) p
        - ∑ z, w.mass z * kl (prodN (Q z) N) (mixture w (fun z => prodN (Q z) N)) := by
  have hK : ∀ z, 0 < w.mass z → AbsCont (prodN (Q z) N) (prodN p N) :=
    fun z hz => redraw_prodN_absCont (hac z hz) N
  have h : ∑ z, w.mass z * kl (prodN (Q z) N) (prodN p N)
      = ∑ z, w.mass z * kl (prodN (Q z) N) (mixture w (fun z => prodN (Q z) N))
        + kl (mixture w (fun z => prodN (Q z) N)) (prodN p N) :=
    compensation w (fun z => prodN (Q z) N) (prodN p N) hK
  have hterm : ∀ z, w.mass z * kl (prodN (Q z) N) (prodN p N) = (N : ℝ) * (w.mass z * kl (Q z) p)
      := by
    intro z
    rcases (w.nonneg z).lt_or_eq with hz | hz
    · rw [kl_prodN (Q z) p N (hac z hz)]
      ring
    · rw [← hz]
      ring
  rw [Finset.sum_congr rfl (fun z _ => hterm z), ← Finset.mul_sum] at h
  linarith

private theorem mixture_absCont {Y : Type*} [Fintype Y] (w : FiniteLaw Z) (K : Z → FiniteLaw Y)
    (r : FiniteLaw Y) (hK : ∀ z, 0 < w.mass z → AbsCont (K z) r) : AbsCont (mixture w K) r := by
  intro y hy
  change ∑ z, w.mass z * (K z).mass y = 0
  apply Finset.sum_eq_zero
  intro z _
  rcases (w.nonneg z).lt_or_eq with hz | hz
  · rw [hK z hz y hy, mul_zero]
  · rw [← hz, zero_mul]

private theorem redraw_prod2_absCont {A B : Type*} [Fintype A] [Fintype B] {q1 p1 : FiniteLaw A}
    {q2 p2 : FiniteLaw B} (h1 : AbsCont q1 p1) (h2 : AbsCont q2 p2) :
    AbsCont (prod2 q1 q2) (prod2 p1 p2) := by
  rintro ⟨a, b⟩ h0
  have h0' : p1.mass a * p2.mass b = 0 := h0
  change q1.mass a * q2.mass b = 0
  rcases mul_eq_zero.mp h0' with h | h
  · rw [h1 a h, zero_mul]
  · rw [h2 b h, mul_zero]

private theorem kl_superadd {A B : Type*} [Fintype A] [Fintype B]
    (M : FiniteLaw (A × B)) (M₁ p : FiniteLaw A) (M₂ P : FiniteLaw B)
    (h₁ : ∀ a, M₁.mass a = ∑ b, M.mass (a, b)) (h₂ : ∀ b, M₂.mass b = ∑ a, M.mass (a, b))
    (hac : AbsCont M (prod2 p P)) :
    kl M₁ p + kl M₂ P ≤ kl M (prod2 p P) := by
  have hle₁ : ∀ a b, M.mass (a, b) ≤ M₁.mass a := by
    intro a b
    rw [h₁ a]
    exact Finset.single_le_sum (f := fun b' => M.mass (a, b')) (fun b' _ => M.nonneg (a, b'))
      (Finset.mem_univ b)
  have hle₂ : ∀ a b, M.mass (a, b) ≤ M₂.mass b := by
    intro a b
    rw [h₂ b]
    exact Finset.single_le_sum (f := fun a' => M.mass (a', b)) (fun a' _ => M.nonneg (a', b))
      (Finset.mem_univ a)
  have hacM : AbsCont M (prod2 M₁ M₂) := by
    rintro ⟨a, b⟩ h0
    have h0' : M₁.mass a * M₂.mass b = 0 := h0
    rcases mul_eq_zero.mp h0' with h | h
    · have hle := hle₁ a b
      rw [h] at hle
      exact le_antisymm hle (M.nonneg (a, b))
    · have hle := hle₂ a b
      rw [h] at hle
      exact le_antisymm hle (M.nonneg (a, b))
  have hpt : ∀ a b, M.mass (a, b) * Real.log (M.mass (a, b) / (prod2 p P).mass (a, b))
      = M.mass (a, b) * Real.log (M.mass (a, b) / (prod2 M₁ M₂).mass (a, b))
        + M.mass (a, b) * Real.log (M₁.mass a / p.mass a) + M.mass (a, b) * Real.log (M₂.mass b /
        P.mass b) := by
    intro a b
    change M.mass (a, b) * Real.log (M.mass (a, b) / (p.mass a * P.mass b))
      = M.mass (a, b) * Real.log (M.mass (a, b) / (M₁.mass a * M₂.mass b))
        + M.mass (a, b) * Real.log (M₁.mass a / p.mass a) + M.mass (a, b) * Real.log (M₂.mass b /
        P.mass b)
    rcases (M.nonneg (a, b)).lt_or_eq with hm | hm
    · have hm1 : M₁.mass a ≠ 0 := (lt_of_lt_of_le hm (hle₁ a b)).ne'
      have hm2 : M₂.mass b ≠ 0 := (lt_of_lt_of_le hm (hle₂ a b)).ne'
      have hpP : p.mass a * P.mass b ≠ 0 := fun h => hm.ne' (hac (a, b) h)
      have hp : p.mass a ≠ 0 := left_ne_zero_of_mul hpP
      have hP : P.mass b ≠ 0 := right_ne_zero_of_mul hpP
      rw [Real.log_div hm.ne' hpP, Real.log_div hm.ne' (mul_ne_zero hm1 hm2),
        Real.log_div hm1 hp, Real.log_div hm2 hP, Real.log_mul hp hP, Real.log_mul hm1 hm2]
      ring
    · rw [← hm]
      simp
  have e1 : kl M (prod2 p P)
      = ∑ a, ∑ b, M.mass (a, b) * Real.log (M.mass (a, b) / (prod2 p P).mass (a, b)) := by
    change (∑ ab : A × B, M.mass ab * Real.log (M.mass ab / (prod2 p P).mass ab)) = _
    rw [Fintype.sum_prod_type]
  have e2 : kl M (prod2 M₁ M₂)
      = ∑ a, ∑ b, M.mass (a, b) * Real.log (M.mass (a, b) / (prod2 M₁ M₂).mass (a, b)) := by
    change (∑ ab : A × B, M.mass ab * Real.log (M.mass ab / (prod2 M₁ M₂).mass ab)) = _
    rw [Fintype.sum_prod_type]
  have e3 : ∑ a, ∑ b, M.mass (a, b) * Real.log (M₁.mass a / p.mass a) = kl M₁ p := by
    unfold kl
    apply Finset.sum_congr rfl
    intro a _
    rw [← Finset.sum_mul, ← h₁ a]
  have e4 : ∑ a, ∑ b, M.mass (a, b) * Real.log (M₂.mass b / P.mass b) = kl M₂ P := by
    rw [Finset.sum_comm]
    unfold kl
    apply Finset.sum_congr rfl
    intro b _
    rw [← Finset.sum_mul, ← h₂ b]
  have e5 : ∑ a, ∑ b, M.mass (a, b) * Real.log (M.mass (a, b) / (prod2 p P).mass (a, b))
      = ∑ a, ∑ b, M.mass (a, b) * Real.log (M.mass (a, b) / (prod2 M₁ M₂).mass (a, b))
        + ∑ a, ∑ b, M.mass (a, b) * Real.log (M₁.mass a / p.mass a)
        + ∑ a, ∑ b, M.mass (a, b) * Real.log (M₂.mass b / P.mass b) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun b _ => hpt a b)
  have hg := gibbs M (prod2 M₁ M₂) hacM
  linarith [e1, e2, e3, e4, e5, hg]

private theorem redraw_prodN_cons (q : FiniteLaw X) (n : ℕ) (a : X) (v' : Fin n → X) :
    (prodN q (n + 1)).mass (Fin.cons a v') = (prod2 q (prodN q n)).mass (a, v') := by
  change (∏ i : Fin (n + 1), q.mass ((Fin.cons a v' : Fin (n + 1) → X) i))
      = q.mass a * ∏ i : Fin n, q.mass (v' i)
  rw [Fin.prod_univ_succ]
  simp

private theorem mixture_prodN_cons (w : FiniteLaw Z) (Q : Z → FiniteLaw X) (n : ℕ) (a : X)
    (v' : Fin n → X) :
    (mixture w (fun z => prodN (Q z) (n + 1))).mass (Fin.cons a v')
      = (mixture w (fun z => prod2 (Q z) (prodN (Q z) n))).mass (a, v') := by
  change (∑ z, w.mass z * (prodN (Q z) (n + 1)).mass (Fin.cons a v'))
      = ∑ z, w.mass z * (prod2 (Q z) (prodN (Q z) n)).mass (a, v')
  apply Finset.sum_congr rfl
  intro z _
  rw [redraw_prodN_cons]

private theorem kl_cons_reindex {n : ℕ} (F G : FiniteLaw (Fin (n + 1) → X))
    (F' G' : FiniteLaw (X × (Fin n → X)))
    (hF : ∀ (a : X) (v' : Fin n → X), F.mass (Fin.cons a v') = F'.mass (a, v'))
    (hG : ∀ (a : X) (v' : Fin n → X), G.mass (Fin.cons a v') = G'.mass (a, v')) :
    kl F G = kl F' G' := by
  change (∑ v : Fin (n + 1) → X, F.mass v * Real.log (F.mass v / G.mass v))
      = ∑ xy : X × (Fin n → X), F'.mass xy * Real.log (F'.mass xy / G'.mass xy)
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n + 1) => X))
      (fun v : Fin (n + 1) → X => F.mass v * Real.log (F.mass v / G.mass v))]
  apply Finset.sum_congr rfl
  rintro ⟨a, v'⟩ _
  change F.mass (Fin.cons a v') * Real.log (F.mass (Fin.cons a v') / G.mass (Fin.cons a v'))
      = F'.mass (a, v') * Real.log (F'.mass (a, v') / G'.mass (a, v'))
  rw [hF a v', hG a v']

private theorem fresh_step (w : FiniteLaw Z) (Q : Z → FiniteLaw X) (p : FiniteLaw X) (n : ℕ)
    (hac : ∀ z, 0 < w.mass z → AbsCont (Q z) p) :
    kl (mixture w Q) p + kl (mixture w (fun z => prodN (Q z) n)) (prodN p n)
      ≤ kl (mixture w (fun z => prodN (Q z) (n + 1))) (prodN p (n + 1)) := by
  have hre : kl (mixture w (fun z => prodN (Q z) (n + 1))) (prodN p (n + 1))
      = kl (mixture w (fun z => prod2 (Q z) (prodN (Q z) n))) (prod2 p (prodN p n)) :=
    kl_cons_reindex _ _ _ _ (fun a v' => mixture_prodN_cons w Q n a v')
      (fun a v' => redraw_prodN_cons p n a v')
  have h₁ : ∀ a, (mixture w Q).mass a
      = ∑ v' : Fin n → X, (mixture w (fun z => prod2 (Q z) (prodN (Q z) n))).mass (a, v') := by
    intro a
    change ∑ z, w.mass z * (Q z).mass a
      = ∑ v' : Fin n → X, ∑ z, w.mass z * ((Q z).mass a * (prodN (Q z) n).mass v')
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro z _
    rw [← Finset.mul_sum, ← Finset.mul_sum, (prodN (Q z) n).total, mul_one]
  have h₂ : ∀ v' : Fin n → X, (mixture w (fun z => prodN (Q z) n)).mass v'
      = ∑ a, (mixture w (fun z => prod2 (Q z) (prodN (Q z) n))).mass (a, v') := by
    intro v'
    change ∑ z, w.mass z * (prodN (Q z) n).mass v'
      = ∑ a : X, ∑ z, w.mass z * ((Q z).mass a * (prodN (Q z) n).mass v')
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro z _
    rw [← Finset.mul_sum, ← Finset.sum_mul, (Q z).total, one_mul]
  have hacM : AbsCont (mixture w (fun z => prod2 (Q z) (prodN (Q z) n))) (prod2 p (prodN p n)) :=
    mixture_absCont w _ _
      (fun z hz => redraw_prod2_absCont (hac z hz) (redraw_prodN_absCont (hac z hz) n))
  rw [hre]
  exact kl_superadd _ (mixture w Q) p (mixture w (fun z => prodN (Q z) n)) (prodN p n) h₁ h₂ hacM

theorem fresh_le_kept (w : FiniteLaw Z) (Q : Z → FiniteLaw X) (p : FiniteLaw X) (N : ℕ)
    (hac : ∀ z, 0 < w.mass z → AbsCont (Q z) p) :
    (N : ℝ) * kl (mixture w Q) p ≤ kl (mixture w (fun z => prodN (Q z) N)) (prodN p N) := by
  induction N with
  | zero =>
    have h0 := gibbs _ _ (mixture_absCont w (fun z => prodN (Q z) 0) (prodN p 0)
      (fun z hz => redraw_prodN_absCont (hac z hz) 0))
    rw [Nat.cast_zero, zero_mul]
    exact h0
  | succ n ih =>
    have hstep := fresh_step w Q p n hac
    push_cast
    linarith

end Rhone.Probability.FiniteDivergence
