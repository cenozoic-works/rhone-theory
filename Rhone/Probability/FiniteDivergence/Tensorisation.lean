/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Probability.FiniteDivergence.Basic

/-! # Tensorization of the Bhattacharyya coefficient and of KL -/

@[expose] public section

namespace Rhone.Probability.FiniteDivergence

open Finset

variable {α β : Type*} [Fintype α] [Fintype β]

noncomputable def prod2 (q1 : FiniteLaw α) (q2 : FiniteLaw β) : FiniteLaw (α × β) where
  mass := fun xy => q1.mass xy.1 * q2.mass xy.2
  nonneg := fun xy => mul_nonneg (q1.nonneg xy.1) (q2.nonneg xy.2)
  total := by
    rw [Fintype.sum_prod_type]
    have h : ∀ x, (∑ y, q1.mass x * q2.mass y) = q1.mass x := by
      intro x
      rw [← Finset.mul_sum, q2.total, mul_one]
    simp_rw [h]
    exact q1.total

theorem bc_prod2 (q1 p1 : FiniteLaw α) (q2 p2 : FiniteLaw β) :
    bc (prod2 q1 q2) (prod2 p1 p2) = bc q1 p1 * bc q2 p2 := by
  change (∑ xy : α × β, Real.sqrt ((prod2 q1 q2).mass xy * (prod2 p1 p2).mass xy))
    = bc q1 p1 * bc q2 p2
  rw [Fintype.sum_prod_type]
  have heq : ∀ x y, Real.sqrt ((prod2 q1 q2).mass (x, y) * (prod2 p1 p2).mass (x, y))
      = Real.sqrt (q1.mass x * p1.mass x) * Real.sqrt (q2.mass y * p2.mass y) := by
    intro x y
    change Real.sqrt ((q1.mass x * q2.mass y) * (p1.mass x * p2.mass y)) = _
    rw [show (q1.mass x * q2.mass y) * (p1.mass x * p2.mass y)
        = (q1.mass x * p1.mass x) * (q2.mass y * p2.mass y) from by ring]
    exact Real.sqrt_mul (mul_nonneg (q1.nonneg x) (p1.nonneg x)) _
  calc (∑ x, ∑ y, Real.sqrt ((prod2 q1 q2).mass (x, y) * (prod2 p1 p2).mass (x, y)))
      = ∑ x, ∑ y, Real.sqrt (q1.mass x * p1.mass x) * Real.sqrt (q2.mass y * p2.mass y) := by
        apply Finset.sum_congr rfl; intro x _; apply Finset.sum_congr rfl; intro y _
        exact heq x y
    _ = ∑ x, Real.sqrt (q1.mass x * p1.mass x) * bc q2 p2 := by
        apply Finset.sum_congr rfl; intro x _
        rw [← Finset.mul_sum]
        rfl
    _ = (∑ x, Real.sqrt (q1.mass x * p1.mass x)) * bc q2 p2 := by rw [← Finset.sum_mul]
    _ = bc q1 p1 * bc q2 p2 := rfl

theorem min_le_sqrt_mul (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    min a b ≤ Real.sqrt (a * b) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h]
    have : a * a ≤ a * b := mul_le_mul_of_nonneg_left h ha
    calc a = Real.sqrt (a * a) := by rw [Real.sqrt_mul_self ha]
      _ ≤ Real.sqrt (a * b) := Real.sqrt_le_sqrt this
  · rw [min_eq_right h]
    have : b * b ≤ a * b := mul_le_mul_of_nonneg_right h hb
    calc b = Real.sqrt (b * b) := by rw [Real.sqrt_mul_self hb]
      _ ≤ Real.sqrt (a * b) := Real.sqrt_le_sqrt this

theorem sum_min_eq_one_sub_tv (q p : FiniteLaw α) :
    (∑ x, min (q.mass x) (p.mass x)) = 1 - tv q p := by
  classical
  have hminmax : ∀ x, min (q.mass x) (p.mass x) + |q.mass x - p.mass x| / 2 + |q.mass x - p.mass x|
      / 2
      = q.mass x + p.mass x - min (q.mass x) (p.mass x) := by
    intro x
    rcases le_total (q.mass x) (p.mass x) with h | h
    · rw [min_eq_left h, abs_of_nonpos (by linarith)]; ring
    · rw [min_eq_right h, abs_of_nonneg (by linarith)]; ring
  have hminplus : ∀ x, 2 * min (q.mass x) (p.mass x) + |q.mass x - p.mass x| = q.mass x + p.mass x
      := by
    intro x
    rcases le_total (q.mass x) (p.mass x) with h | h
    · rw [min_eq_left h, abs_of_nonpos (by linarith)]; ring
    · rw [min_eq_right h, abs_of_nonneg (by linarith)]; ring
  have hsum : (∑ x, (2 * min (q.mass x) (p.mass x) + |q.mass x - p.mass x|)) = ∑ x, (q.mass x +
      p.mass x) := by
    apply Finset.sum_congr rfl; intro x _; exact hminplus x
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, q.total, p.total, ← Finset.mul_sum]
    at hsum
  unfold tv
  linarith [hsum]

theorem one_sub_bc_le_tv (q p : FiniteLaw α) : 1 - bc q p ≤ tv q p := by
  have hpoint : ∀ x, min (q.mass x) (p.mass x) ≤ Real.sqrt (q.mass x * p.mass x) :=
    fun x => min_le_sqrt_mul (q.mass x) (p.mass x) (q.nonneg x) (p.nonneg x)
  have hstep : (∑ x, min (q.mass x) (p.mass x)) ≤ bc q p := Finset.sum_le_sum (fun x _ => hpoint x)
  rw [sum_min_eq_one_sub_tv] at hstep
  linarith

theorem bc_pow_bound (b : ℝ) (hb0 : 0 ≤ b) (_hb1 : b ≤ 1) (N : ℕ) :
    1 - Real.exp (-(N : ℝ) * (1 - b)) ≤ 1 - b ^ N := by
  have hstep : b ≤ Real.exp (b - 1) := by
    have := Real.add_one_le_exp (b - 1)
    linarith
  have hpow : b ^ N ≤ Real.exp (b - 1) ^ N :=
    pow_le_pow_left₀ hb0 hstep N
  have hexp : Real.exp (b - 1) ^ N = Real.exp ((N : ℝ) * (b - 1)) := by
    rw [← Real.exp_nat_mul]
  rw [hexp] at hpow
  have hrw : (N : ℝ) * (b - 1) = -(N : ℝ) * (1 - b) := by ring
  rw [hrw] at hpow
  linarith

noncomputable def prodN (q : FiniteLaw α) (N : ℕ) : FiniteLaw (Fin N → α) where
  mass := fun v => ∏ i, q.mass (v i)
  nonneg := fun v => Finset.prod_nonneg (fun i _ => q.nonneg (v i))
  total := by
    have hsum : (1 : ℝ) = ∑ v : Fin N → α, ∏ i, q.mass (v i) := by
      have h := Finset.sum_pow' (Finset.univ : Finset α) q.mass N
      rw [q.total, one_pow, Fintype.piFinset_univ] at h
      exact h
    exact hsum.symm

theorem bc_prodN (q p : FiniteLaw α) (N : ℕ) :
    bc (prodN q N) (prodN p N) = bc q p ^ N := by
  have hsum : bc q p ^ N = ∑ v : Fin N → α, ∏ i, Real.sqrt (q.mass (v i) * p.mass (v i)) := by
    change (∑ x, Real.sqrt (q.mass x * p.mass x)) ^ N = _
    rw [Finset.sum_pow' (Finset.univ : Finset α) (fun x => Real.sqrt (q.mass x * p.mass x)) N,
      Fintype.piFinset_univ]
  rw [hsum]
  change (∑ v : Fin N → α, Real.sqrt ((prodN q N).mass v * (prodN p N).mass v))
      = ∑ v : Fin N → α, ∏ i, Real.sqrt (q.mass (v i) * p.mass (v i))
  apply Finset.sum_congr rfl
  intro v _
  change Real.sqrt ((∏ i, q.mass (v i)) * (∏ i, p.mass (v i))) = ∏ i, Real.sqrt (q.mass (v i) *
      p.mass (v i))
  rw [← Finset.prod_mul_distrib]
  exact Real.sqrt_prod _ (fun i _ => mul_nonneg (q.nonneg (v i)) (p.nonneg (v i)))

theorem tv_prodN_ge (q p : FiniteLaw α) (N : ℕ) :
    1 - bc q p ^ N ≤ tv (prodN q N) (prodN p N) := by
  rw [← bc_prodN]
  exact one_sub_bc_le_tv (prodN q N) (prodN p N)

theorem kl_prod2 (q1 p1 : FiniteLaw α) (q2 p2 : FiniteLaw β)
    (hac1 : AbsCont q1 p1) (hac2 : AbsCont q2 p2) :
    kl (prod2 q1 q2) (prod2 p1 p2) = kl q1 p1 + kl q2 p2 := by
  have hpoint : ∀ x y, (prod2 q1 q2).mass (x, y)
      * Real.log ((prod2 q1 q2).mass (x, y) / (prod2 p1 p2).mass (x, y))
      = q2.mass y * (q1.mass x * Real.log (q1.mass x / p1.mass x))
        + q1.mass x * (q2.mass y * Real.log (q2.mass y / p2.mass y)) := by
    intro x y
    change (q1.mass x * q2.mass y) * Real.log ((q1.mass x * q2.mass y) / (p1.mass x * p2.mass y))
        = q2.mass y * (q1.mass x * Real.log (q1.mass x / p1.mass x))
          + q1.mass x * (q2.mass y * Real.log (q2.mass y / p2.mass y))
    rcases eq_or_ne (q1.mass x) 0 with hq1 | hq1
    · simp [hq1]
    rcases eq_or_ne (q2.mass y) 0 with hq2 | hq2
    · simp [hq2]
    have hp1 : p1.mass x ≠ 0 := fun h => hq1 (hac1 x h)
    have hp2 : p2.mass y ≠ 0 := fun h => hq2 (hac2 y h)
    have hlog : Real.log ((q1.mass x * q2.mass y) / (p1.mass x * p2.mass y))
        = Real.log (q1.mass x / p1.mass x) + Real.log (q2.mass y / p2.mass y) := by
      rw [Real.log_div (mul_ne_zero hq1 hq2) (mul_ne_zero hp1 hp2),
        Real.log_mul hq1 hq2, Real.log_mul hp1 hp2,
        Real.log_div hq1 hp1, Real.log_div hq2 hp2]
      ring
    rw [hlog]; ring
  have hsplit : ∀ x, (∑ y, ((prod2 q1 q2).mass (x, y)
      * Real.log ((prod2 q1 q2).mass (x, y) / (prod2 p1 p2).mass (x, y))))
      = q1.mass x * Real.log (q1.mass x / p1.mass x) + q1.mass x * kl q2 p2 := by
    intro x
    have hcongr : (∑ y, ((prod2 q1 q2).mass (x, y)
        * Real.log ((prod2 q1 q2).mass (x, y) / (prod2 p1 p2).mass (x, y))))
        = ∑ y, (q2.mass y * (q1.mass x * Real.log (q1.mass x / p1.mass x))
            + q1.mass x * (q2.mass y * Real.log (q2.mass y / p2.mass y))) :=
      Finset.sum_congr rfl (fun y _ => hpoint x y)
    rw [hcongr, Finset.sum_add_distrib]
    have ha : (∑ y, q2.mass y * (q1.mass x * Real.log (q1.mass x / p1.mass x)))
        = q1.mass x * Real.log (q1.mass x / p1.mass x) := by
      rw [← Finset.sum_mul, q2.total, one_mul]
    have hb : (∑ y, q1.mass x * (q2.mass y * Real.log (q2.mass y / p2.mass y))) = q1.mass x * kl q2
        p2 := by
      unfold kl
      rw [← Finset.mul_sum]
    rw [ha, hb]
  calc kl (prod2 q1 q2) (prod2 p1 p2)
      = ∑ x, ∑ y, (prod2 q1 q2).mass (x, y)
          * Real.log ((prod2 q1 q2).mass (x, y) / (prod2 p1 p2).mass (x, y)) := by
        change (∑ xy : α × β,
            (prod2 q1 q2).mass xy * Real.log ((prod2 q1 q2).mass xy / (prod2 p1 p2).mass xy)) = _
        rw [Fintype.sum_prod_type]
    _ = ∑ x, (q1.mass x * Real.log (q1.mass x / p1.mass x) + q1.mass x * kl q2 p2) :=
        Finset.sum_congr rfl (fun x _ => hsplit x)
    _ = (∑ x, q1.mass x * Real.log (q1.mass x / p1.mass x)) + (∑ x, q1.mass x * kl q2 p2) := by
        rw [Finset.sum_add_distrib]
    _ = kl q1 p1 + kl q2 p2 := by
        unfold kl
        rw [← Finset.sum_mul, q1.total, one_mul]

theorem kl_prodN (q p : FiniteLaw α) (N : ℕ) (hac : AbsCont q p) :
    kl (prodN q N) (prodN p N) = (N : ℝ) * kl q p := by
  induction N with
  | zero =>
    have hone : ∀ v : Fin 0 → α, (prodN q 0).mass v = 1 := fun v => by
      change (∏ i : Fin 0, q.mass (v i)) = 1
      simp
    have hone' : ∀ v : Fin 0 → α, (prodN p 0).mass v = 1 := fun v => by
      change (∏ i : Fin 0, p.mass (v i)) = 1
      simp
    have hzero : kl (prodN q 0) (prodN p 0) = 0 := by
      change (∑ v : Fin 0 → α,
          (prodN q 0).mass v * Real.log ((prodN q 0).mass v / (prodN p 0).mass v)) = 0
      apply Finset.sum_eq_zero
      intro v _
      rw [hone v, hone' v]
      simp
    rw [hzero]
    push_cast
    ring
  | succ n ih =>
    have habs : AbsCont (prodN q n) (prodN p n) := by
      intro v hv0
      have hv0' : (∏ i : Fin n, p.mass (v i)) = 0 := hv0
      obtain ⟨i0, _, hi0⟩ := Finset.prod_eq_zero_iff.mp hv0'
      exact Finset.prod_eq_zero (Finset.mem_univ i0) (hac (v i0) hi0)
    have hcons : ∀ a : α, ∀ v' : Fin n → α,
        (prodN q (n + 1)).mass (Fin.cons a v') = (prod2 q (prodN q n)).mass (a, v') := by
      intro a v'
      change (∏ i : Fin (n + 1), q.mass ((Fin.cons a v' : Fin (n + 1) → α) i))
          = q.mass a * ∏ i : Fin n, q.mass (v' i)
      rw [Fin.prod_univ_succ]
      simp
    have hcons' : ∀ a : α, ∀ v' : Fin n → α,
        (prodN p (n + 1)).mass (Fin.cons a v') = (prod2 p (prodN p n)).mass (a, v') := by
      intro a v'
      change (∏ i : Fin (n + 1), p.mass ((Fin.cons a v' : Fin (n + 1) → α) i))
          = p.mass a * ∏ i : Fin n, p.mass (v' i)
      rw [Fin.prod_univ_succ]
      simp
    have hreindex : kl (prodN q (n + 1)) (prodN p (n + 1))
        = kl (prod2 q (prodN q n)) (prod2 p (prodN p n)) := by
      change (∑ v : Fin (n + 1) → α, (prodN q (n + 1)).mass v
          * Real.log ((prodN q (n + 1)).mass v / (prodN p (n + 1)).mass v))
        = ∑ xy : α × (Fin n → α), (prod2 q (prodN q n)).mass xy
            * Real.log ((prod2 q (prodN q n)).mass xy / (prod2 p (prodN p n)).mass xy)
      rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n + 1) => α))
          (fun v : Fin (n + 1) → α => (prodN q (n + 1)).mass v
            * Real.log ((prodN q (n + 1)).mass v / (prodN p (n + 1)).mass v))]
      apply Finset.sum_congr rfl
      rintro ⟨a, v'⟩ _
      change (prodN q (n + 1)).mass (Fin.cons a v')
          * Real.log ((prodN q (n + 1)).mass (Fin.cons a v') / (prodN p (n + 1)).mass (Fin.cons a
              v'))
        = (prod2 q (prodN q n)).mass (a, v')
          * Real.log ((prod2 q (prodN q n)).mass (a, v') / (prod2 p (prodN p n)).mass (a, v'))
      rw [hcons a v', hcons' a v']
    rw [hreindex, kl_prod2 q p (prodN q n) (prodN p n) hac habs, ih]
    push_cast
    ring

end Rhone.Probability.FiniteDivergence
