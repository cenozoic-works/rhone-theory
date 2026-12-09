/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Statistics.InformationLimits.Horizons
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Finset.Powerset

/-!
# Unconditional Wright-Fisher count-path ceiling, life-cycle reversal, and detection thresholds
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace Rhone.Statistics.InformationLimits

open DependenceBudget DependentPairedTest

section FiniteLawHelpers

variable {X Y Z D : Type*} [Fintype X] [Fintype Y] [Fintype Z] [Fintype D]

private lemma law_eq_of_mass_eq {P Q : Law X} (h : ∀ x, P.mass x = Q.mass x) : P = Q := by
  cases P
  cases Q
  simp only [Law.mk.injEq]
  exact funext h

def piFinSnocEquiv (T : ℕ) (α : Type*) : (Fin (T + 1) → α) ≃ (Fin T → α) × α where
  toFun f := (fun t => f t.castSucc, f (Fin.last T))
  invFun p := Fin.snoc p.1 p.2
  left_inv f := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp
    · simp
  right_inv p := by
    rcases p with ⟨pre, last⟩
    ext i
    · simp
    · simp

theorem mapLaw_comp (P : Law X) (f : X → Y) (g : Y → D) :
    mapLaw (mapLaw P f) g = mapLaw P (g ∘ f) := by
  classical
  apply law_eq_of_mass_eq
  intro d
  unfold mapLaw
  dsimp only [Function.comp_apply]
  have h1 : ∀ y : Y,
      (if g y = d then ∑ x : X, if f x = y then P.mass x else 0 else 0) =
        ∑ x : X, if g y = d then (if f x = y then P.mass x else 0) else 0 := by
    intro y
    split_ifs <;> simp
  simp_rw [h1]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  have h2 : (∑ y : Y, if g y = d then (if f x = y then P.mass x else 0) else 0) =
      if g (f x) = d then P.mass x else 0 := by
    have hrewrite : ∀ y : Y,
        (if g y = d then (if f x = y then P.mass x else 0) else 0) =
          if y = f x then (if g (f x) = d then P.mass x else 0) else 0 := by
      intro y
      by_cases hy : y = f x
      · subst hy
        simp
      · have hne : f x ≠ y := Ne.symm hy
        simp [hy, hne]
    simp_rw [hrewrite]
    simp
  exact h2

theorem mapLaw_id (P : Law X) : mapLaw P id = P := by
  classical
  apply law_eq_of_mass_eq
  intro x
  simp [mapLaw]

theorem mapLaw_equiv_mass (P : Law X) (e : X ≃ Y) (y : Y) :
    (mapLaw P e).mass y = P.mass (e.symm y) := by
  classical
  unfold mapLaw
  dsimp only
  have h : ∀ x : X, (if e x = y then P.mass x else 0) =
      if x = e.symm y then P.mass x else 0 := by
    intro x
    by_cases hx : x = e.symm y
    · subst hx
      simp
    · have hne : e x ≠ y := fun heq => hx (by rw [← heq, e.symm_apply_apply])
      simp [hx, hne]
  simp_rw [h]
  simp

theorem klDiv_equiv (P Q : Law X) (e : X ≃ Y) :
    klDiv (mapLaw P e) (mapLaw Q e) = klDiv P Q := by
  unfold klDiv
  simp_rw [mapLaw_equiv_mass]
  exact Fintype.sum_equiv e.symm _ _ fun y => rfl

theorem klDiv_mapLaw_injective (P Q : Law X) (f : X → D) (hf : Function.Injective f) :
    klDiv (mapLaw P f) (mapLaw Q f) = klDiv P Q := by
  classical
  have hmass : ∀ (R : Law X) (d : D),
      (mapLaw R f).mass d = ∑ x : X, if f x = d then R.mass x else 0 := fun _ _ => rfl
  have hterm : ∀ d : D,
      (mapLaw P f).mass d * Real.log ((mapLaw P f).mass d / (mapLaw Q f).mass d) =
        ∑ x : X, if f x = d then P.mass x * Real.log (P.mass x / Q.mass x) else 0 := by
    intro d
    by_cases hex : ∃ x : X, f x = d
    · rcases hex with ⟨x₀, hx₀⟩
      have huniq : ∀ x : X, (f x = d) ↔ (x = x₀) := fun x =>
        ⟨fun h => hf (h.trans hx₀.symm), fun h => h ▸ hx₀⟩
      simp only [hmass, huniq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    · push Not at hex
      have hP0 : (mapLaw P f).mass d = 0 := by
        simp [hmass, hex]
      have hR0 : (∑ x : X, if f x = d then P.mass x * Real.log (P.mass x / Q.mass x) else 0) = 0 :=
        Finset.sum_eq_zero fun x _ => by simp [hex x]
      rw [hP0, zero_mul, hR0]
  unfold klDiv
  simp_rw [hterm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  simp

theorem klDiv_self (P : Law X) : klDiv P P = 0 := by
  unfold klDiv
  apply Finset.sum_eq_zero
  intro x _
  by_cases hx : P.mass x = 0
  · simp [hx]
  · rw [div_self hx, Real.log_one, mul_zero]

theorem klDiv_mapLaw_eq_of_const_ratio (P Q : Law X) (f : X → D) (r : D → ℝ)
    (hr : ∀ x, P.mass x = Q.mass x * r (f x)) :
    klDiv (mapLaw P f) (mapLaw Q f) = klDiv P Q := by
  classical
  have hfiber : ∀ d : D,
      (mapLaw P f).mass d * Real.log ((mapLaw P f).mass d / (mapLaw Q f).mass d) =
        ∑ x ∈ Finset.univ.filter (fun x => f x = d),
          P.mass x * Real.log (P.mass x / Q.mass x) := by
    intro d
    have hP : (mapLaw P f).mass d = ∑ x ∈ Finset.univ.filter (fun x => f x = d), P.mass x := by
      simp [mapLaw, Finset.sum_filter]
    have hQ : (mapLaw Q f).mass d = ∑ x ∈ Finset.univ.filter (fun x => f x = d), Q.mass x := by
      simp [mapLaw, Finset.sum_filter]
    have hratio : (mapLaw P f).mass d = (mapLaw Q f).mass d * r d := by
      rw [hP, hQ, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro x hx
      have hfx : f x = d := (Finset.mem_filter.mp hx).2
      rw [hr x, hfx]
    by_cases hPd : (mapLaw P f).mass d = 0
    · rw [hPd, zero_mul]
      have hall0 : ∀ x ∈ Finset.univ.filter (fun x => f x = d), P.mass x = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun x _ => P.nonneg x).mp (hP ▸ hPd)
      symm
      exact Finset.sum_eq_zero fun x hx => by simp [hall0 x hx]
    · have hQd : (mapLaw Q f).mass d ≠ 0 := by
        intro hq
        rw [hq, zero_mul] at hratio
        exact hPd hratio
      have hdiv : (mapLaw P f).mass d / (mapLaw Q f).mass d = r d := by
        rw [hratio, mul_div_cancel_left₀ _ hQd]
      rw [hdiv, hP, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro x hx
      have hfx : f x = d := (Finset.mem_filter.mp hx).2
      by_cases hPx : P.mass x = 0
      · simp [hPx]
      · have hQx : Q.mass x ≠ 0 := by
          intro hqx
          have hx0 := hr x
          rw [hqx, zero_mul] at hx0
          exact hPx hx0
        have hdivx : P.mass x / Q.mass x = r d := by
          rw [hr x, hfx, mul_div_cancel_left₀ _ hQx]
        rw [hdivx]
  unfold klDiv
  calc
    ∑ d : D, (mapLaw P f).mass d * Real.log ((mapLaw P f).mass d / (mapLaw Q f).mass d)
        = ∑ d : D, ∑ x ∈ Finset.univ.filter (fun x => f x = d),
            P.mass x * Real.log (P.mass x / Q.mass x) :=
          Finset.sum_congr rfl fun d _ => hfiber d
    _ = ∑ x : X, P.mass x * Real.log (P.mass x / Q.mass x) := by
          simp only [Finset.sum_filter]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro x _
          simp

theorem klDiv_jointLaw_chain (P Q : Law X) (K L : X → Law Y)
    (hPQ : ∀ x, Q.mass x = 0 → P.mass x = 0)
    (hKL : ∀ x y, (L x).mass y = 0 → (K x).mass y = 0) :
    klDiv (jointLaw P K) (jointLaw Q L) =
      klDiv P Q + rejection P (fun x => klDiv (K x) (L x)) := by
  unfold klDiv jointLaw rejection
  rw [Fintype.sum_prod_type]
  have hinner : ∀ x : X,
      ∑ y : Y, P.mass x * (K x).mass y *
          Real.log ((P.mass x * (K x).mass y) / (Q.mass x * (L x).mass y)) =
        P.mass x * Real.log (P.mass x / Q.mass x) +
          P.mass x * ∑ y : Y, (K x).mass y * Real.log ((K x).mass y / (L x).mass y) := by
    intro x
    have hsplit : ∀ y : Y,
        P.mass x * (K x).mass y *
            Real.log ((P.mass x * (K x).mass y) / (Q.mass x * (L x).mass y)) =
          (K x).mass y * (P.mass x * Real.log (P.mass x / Q.mass x)) +
            P.mass x * ((K x).mass y * Real.log ((K x).mass y / (L x).mass y)) := by
      intro y
      by_cases hPx : P.mass x = 0
      · simp [hPx]
      · by_cases hKy : (K x).mass y = 0
        · simp [hKy]
        · have hQx : Q.mass x ≠ 0 := fun hq => hPx (hPQ x hq)
          have hLy : (L x).mass y ≠ 0 := fun hl => hKy (hKL x y hl)
          have hdiv : (P.mass x * (K x).mass y) / (Q.mass x * (L x).mass y) =
              (P.mass x / Q.mass x) * ((K x).mass y / (L x).mass y) := by
            field_simp [hQx, hLy]
          rw [hdiv, Real.log_mul (div_ne_zero hPx hQx) (div_ne_zero hKy hLy)]
          ring
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, (K x).total, one_mul, ← Finset.mul_sum]
  simp_rw [hinner]
  rw [Finset.sum_add_distrib]

theorem mapLaw_iid_comp (P : Law X) (N : ℕ) (f : X → Y) :
    mapLaw (iid P N) (fun x i => f (x i)) = iid (mapLaw P f) N := by
  classical
  apply law_eq_of_mass_eq
  intro y
  unfold mapLaw iid
  dsimp only
  have hpoint : ∀ x : Fin N → X,
      (if (fun i => f (x i)) = y then ∏ i : Fin N, P.mass (x i) else 0) =
        ∏ i : Fin N, if f (x i) = y i then P.mass (x i) else 0 := by
    intro x
    by_cases h : (fun i => f (x i)) = y
    · rw [ite_eq_left h]
      apply Finset.prod_congr rfl
      intro i _
      have hi : f (x i) = y i := congrFun h i
      rw [ite_eq_left hi]
    · rw [ite_eq_right h]
      have hex : ∃ i : Fin N, f (x i) ≠ y i := by
        by_contra hall
        push Not at hall
        exact h (funext hall)
      rcases hex with ⟨i, hi⟩
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)
  trans (∑ x : Fin N → X, ∏ i : Fin N, if f (x i) = y i then P.mass (x i) else 0)
  · apply Finset.sum_congr rfl
    intro x _
    rw [← hpoint x]
    split_ifs <;> rfl
  · trans (∏ i : Fin N, ∑ u : X, if f u = y i then P.mass u else 0)
    · exact (Fintype.prod_sum (fun i u => if f u = y i then P.mass u else 0)).symm
    · apply Finset.prod_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro u _
      split_ifs <;> rfl

theorem rejection_kernelPushforward (P : Law X) (K : X → Law Y) (φ : Y → ℝ) :
    rejection (kernelPushforward P K) φ = rejection P (fun x => rejection (K x) φ) :=
  readoutRejection_eq P K φ

def boolCount {N : ℕ} (a : Fin N → Bool) : Fin (N + 1) :=
  ⟨(Finset.univ.filter (fun i : Fin N => a i = true)).card,
    Nat.lt_succ_of_le (by
      simpa using Finset.card_filter_le (Finset.univ : Finset (Fin N)) (fun i => a i = true))⟩

private lemma card_filter_boolCount {N : ℕ} (k : Fin (N + 1)) :
    (Finset.univ.filter (fun a : Fin N → Bool => boolCount a = k)).card = N.choose k.val := by
  have hbij :
      (Finset.univ.filter (fun a : Fin N → Bool => boolCount a = k)).card =
        ((Finset.univ : Finset (Fin N)).powersetCard k.val).card := by
    refine Finset.card_bij
      (fun a _ => Finset.univ.filter (fun i : Fin N => a i = true)) ?_ ?_ ?_
    · intro a ha
      rw [Finset.mem_powersetCard]
      refine ⟨Finset.subset_univ _, ?_⟩
      have hk := (Finset.mem_filter.mp ha).2
      exact congrArg Fin.val hk
    · intro a₁ _ a₂ _ h
      funext i
      have hi : (i ∈ Finset.univ.filter (fun j : Fin N => a₁ j = true)) ↔
          (i ∈ Finset.univ.filter (fun j : Fin N => a₂ j = true)) := by rw [h]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      cases h1 : a₁ i <;> cases h2 : a₂ i <;> simp_all
    · intro s hs
      rw [Finset.mem_powersetCard] at hs
      refine ⟨fun i => decide (i ∈ s), ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, Fin.ext ?_⟩
        dsimp [boolCount]
        have hfilt : Finset.univ.filter (fun i : Fin N => decide (i ∈ s) = true) = s := by
          ext i
          simp
        rw [hfilt, hs.2]
      · ext i
        simp
  rw [hbij, Finset.card_powersetCard, Finset.card_fin]

end FiniteLawHelpers

section BinomialAndMarkov

def bernoulliLaw (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : Law Bool where
  mass b := if b then p else 1 - p
  nonneg b := by
    cases b
    · exact sub_nonneg.mpr hp1
    · exact hp0
  total := by
    rw [Fintype.sum_bool]
    simp

def binomialLaw (N : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : Law (Fin (N + 1)) where
  mass k := (N.choose k.val : ℝ) * p ^ k.val * (1 - p) ^ (N - k.val)
  nonneg k := by
    have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp1
    positivity
  total := by
    rw [Fin.sum_univ_eq_sum_range (fun k => (N.choose k : ℝ) * p ^ k * (1 - p) ^ (N - k))]
    have hpow := add_pow p (1 - p) N
    rw [add_sub_cancel, one_pow] at hpow
    trans (∑ m ∈ Finset.range (N + 1), p ^ m * (1 - p) ^ (N - m) * (N.choose m : ℝ))
    · apply Finset.sum_congr rfl
      intro k _
      ring
    · exact hpow.symm

theorem mapLaw_iid_bernoulli_boolCount (N : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    mapLaw (iid (bernoulliLaw p hp0 hp1) N) boolCount = binomialLaw N p hp0 hp1 := by
  classical
  apply law_eq_of_mass_eq
  intro k
  have hprod : ∀ a : Fin N → Bool, boolCount a = k →
      (iid (bernoulliLaw p hp0 hp1) N).mass a = p ^ k.val * (1 - p) ^ (N - k.val) := by
    intro a ha
    have htrue : (Finset.univ.filter (fun i : Fin N => a i = true)).card = k.val :=
      congrArg Fin.val ha
    have hfalse : (Finset.univ.filter (fun i : Fin N => ¬ a i = true)).card = N - k.val := by
      have hadd := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin N)))
        (p := fun i : Fin N => a i = true)
      rw [Finset.card_fin, htrue] at hadd
      omega
    dsimp [iid, bernoulliLaw]
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin N => a i = true)]
    have h1 : ∏ i ∈ Finset.univ.filter (fun i : Fin N => a i = true), (if a i then p else 1 - p) =
        p ^ k.val := by
      calc
        ∏ i ∈ Finset.univ.filter (fun i : Fin N => a i = true), (if a i then p else 1 - p)
            = ∏ _i ∈ Finset.univ.filter (fun i : Fin N => a i = true), p := by
              apply Finset.prod_congr rfl
              intro i hi
              simp [(Finset.mem_filter.mp hi).2]
        _ = p ^ k.val := by rw [Finset.prod_const, htrue]
    have h2 : ∏ i ∈ Finset.univ.filter (fun i : Fin N => ¬ a i = true),
        (if a i then p else 1 - p) = (1 - p) ^ (N - k.val) := by
      calc
        ∏ i ∈ Finset.univ.filter (fun i : Fin N => ¬ a i = true), (if a i then p else 1 - p)
            = ∏ _i ∈ Finset.univ.filter (fun i : Fin N => ¬ a i = true), (1 - p) := by
              apply Finset.prod_congr rfl
              intro i hi
              simp [(Finset.mem_filter.mp hi).2]
        _ = (1 - p) ^ (N - k.val) := by rw [Finset.prod_const, hfalse]
    rw [h1, h2]
  have hsum : (mapLaw (iid (bernoulliLaw p hp0 hp1) N) boolCount).mass k =
      ∑ a ∈ Finset.univ.filter (fun a : Fin N → Bool => boolCount a = k),
        (iid (bernoulliLaw p hp0 hp1) N).mass a := by
    rw [Finset.sum_filter]
    unfold mapLaw
    dsimp only
    apply Finset.sum_congr rfl
    intro a _
    split_ifs <;> rfl
  rw [hsum]
  calc
    ∑ a ∈ Finset.univ.filter (fun a : Fin N → Bool => boolCount a = k),
        (iid (bernoulliLaw p hp0 hp1) N).mass a
        = ∑ _a ∈ Finset.univ.filter (fun a : Fin N → Bool => boolCount a = k),
            p ^ k.val * (1 - p) ^ (N - k.val) := by
          apply Finset.sum_congr rfl
          intro a ha
          exact hprod a (Finset.mem_filter.mp ha).2
    _ = (N.choose k.val : ℝ) * (p ^ k.val * (1 - p) ^ (N - k.val)) := by
          rw [Finset.sum_const, card_filter_boolCount, nsmul_eq_mul]
    _ = (binomialLaw N p hp0 hp1).mass k := by
          dsimp [binomialLaw]
          ring

theorem klDiv_binomial (N : ℕ) {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (h0 : q = 0 → p = 0) (h1 : q = 1 → p = 1) :
    klDiv (binomialLaw N p hp0 hp1) (binomialLaw N q hq0 hq1) =
      (N : ℝ) * (p * Real.log (p / q) + (1 - p) * Real.log ((1 - p) / (1 - q))) := by
  rcases hq0.eq_or_lt with rfl | hq_pos
  · have hp : p = 0 := h0 rfl
    subst hp
    rw [klDiv_self]
    simp
  · rcases hq1.eq_or_lt with rfl | hq_lt1
    · have hp : p = 1 := h1 rfl
      subst hp
      rw [klDiv_self]
      simp
    · have h1q_pos : 0 < 1 - q := sub_pos.mpr hq_lt1
      have hr : ∀ a : Fin N → Bool,
          (iid (bernoulliLaw p hp0 hp1) N).mass a =
            (iid (bernoulliLaw q hq0 hq1) N).mass a *
              ((p / q) ^ (boolCount a).val * ((1 - p) / (1 - q)) ^ (N - (boolCount a).val)) := by
        intro a
        have htrue : (Finset.univ.filter (fun i : Fin N => a i = true)).card = (boolCount a).val :=
          rfl
        have hfalse : (Finset.univ.filter (fun i : Fin N => ¬ a i = true)).card =
            N - (boolCount a).val := by
          have hadd := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin N)))
            (p := fun i : Fin N => a i = true)
          rw [Finset.card_fin, htrue] at hadd
          omega
        have hratio_prod :
            (p / q) ^ (boolCount a).val * ((1 - p) / (1 - q)) ^ (N - (boolCount a).val) =
              ∏ i : Fin N, if a i then p / q else (1 - p) / (1 - q) := by
          rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin N => a i = true)]
          have h1' : ∏ i ∈ Finset.univ.filter (fun i : Fin N => a i = true),
              (if a i then p / q else (1 - p) / (1 - q)) = (p / q) ^ (boolCount a).val := by
            calc
              ∏ i ∈ Finset.univ.filter (fun i : Fin N => a i = true),
                  (if a i then p / q else (1 - p) / (1 - q))
                  = ∏ _i ∈ Finset.univ.filter (fun i : Fin N => a i = true), (p / q) := by
                    apply Finset.prod_congr rfl
                    intro i hi
                    simp [(Finset.mem_filter.mp hi).2]
              _ = (p / q) ^ (boolCount a).val := by rw [Finset.prod_const, htrue]
          have h2' : ∏ i ∈ Finset.univ.filter (fun i : Fin N => ¬ a i = true),
              (if a i then p / q else (1 - p) / (1 - q)) =
              ((1 - p) / (1 - q)) ^ (N - (boolCount a).val) := by
            calc
              ∏ i ∈ Finset.univ.filter (fun i : Fin N => ¬ a i = true),
                  (if a i then p / q else (1 - p) / (1 - q))
                  = ∏ _i ∈ Finset.univ.filter (fun i : Fin N => ¬ a i = true),
                      ((1 - p) / (1 - q)) := by
                    apply Finset.prod_congr rfl
                    intro i hi
                    simp [(Finset.mem_filter.mp hi).2]
              _ = ((1 - p) / (1 - q)) ^ (N - (boolCount a).val) := by
                    rw [Finset.prod_const, hfalse]
          rw [h1', h2']
        rw [hratio_prod]
        dsimp [iid, bernoulliLaw]
        rw [← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl
        intro i _
        cases a i
        · simp only [Bool.false_eq_true, ↓reduceIte]
          field_simp [h1q_pos.ne']
        · simp only [↓reduceIte]
          field_simp [hq_pos.ne']
      rw [← mapLaw_iid_bernoulli_boolCount N hp0 hp1,
        ← mapLaw_iid_bernoulli_boolCount N hq0 hq1]
      rw [klDiv_mapLaw_eq_of_const_ratio _ _ boolCount
        (fun k => (p / q) ^ k.val * ((1 - p) / (1 - q)) ^ (N - k.val)) hr]
      have hAC : ∀ b : Bool, (bernoulliLaw q hq0 hq1).mass b = 0 →
          (bernoulliLaw p hp0 hp1).mass b = 0 := by
        intro b hb
        cases b
        · simp only [bernoulliLaw, Bool.false_eq_true, ↓reduceIte] at hb
          linarith
        · simp only [bernoulliLaw, ↓reduceIte] at hb
          linarith
      rw [klDiv_iid _ _ N hAC]
      congr 1
      unfold klDiv bernoulliLaw
      rw [Fintype.sum_bool]
      simp

section MarkovChain

variable {S : Type*} [Fintype S]

lemma wfMarkovPathLaw_total (μ₀ : Law S) (K : S → Law S) (T : ℕ) :
    ∑ path : Fin (T + 1) → S,
      μ₀.mass (path 0) * ∏ t : Fin T, (K (path t.castSucc)).mass (path t.succ) = 1 := by
  induction T with
  | zero =>
    let e : (Fin 1 → S) ≃ S :=
      { toFun := fun f => f 0
        invFun := fun s _ => s
        left_inv := fun f => by funext i; fin_cases i; rfl
        right_inv := fun _ => rfl }
    rw [Fintype.sum_equiv e _ (fun s => μ₀.mass s) (fun f => by simp [e])]
    exact μ₀.total
  | succ T ih =>
    rw [Fintype.sum_equiv (piFinSnocEquiv (T + 1) S) _
      (fun p => (μ₀.mass (p.1 0) *
        ∏ t : Fin T, (K (p.1 t.castSucc)).mass (p.1 t.succ)) *
        (K (p.1 (Fin.last T))).mass p.2)]
    · rw [Fintype.sum_prod_type]
      have hinner : ∀ pre : Fin (T + 1) → S,
          ∑ last : S,
              (μ₀.mass (pre 0) * ∏ t : Fin T, (K (pre t.castSucc)).mass (pre t.succ)) *
                (K (pre (Fin.last T))).mass last =
            μ₀.mass (pre 0) * ∏ t : Fin T, (K (pre t.castSucc)).mass (pre t.succ) := by
        intro pre
        rw [← Finset.mul_sum, (K (pre (Fin.last T))).total, mul_one]
      simp_rw [hinner]
      exact ih
    · intro path
      dsimp [piFinSnocEquiv]
      rw [Fin.prod_univ_castSucc, mul_assoc]
      simp [Fin.succ_last]

def wfMarkovPathLaw (μ₀ : Law S) (K : S → Law S) (T : ℕ) : Law (Fin (T + 1) → S) where
  mass path := μ₀.mass (path 0) * ∏ t : Fin T, (K (path t.castSucc)).mass (path t.succ)
  nonneg _path := mul_nonneg (μ₀.nonneg _) (Finset.prod_nonneg fun _t _ => (K _).nonneg _)
  total := wfMarkovPathLaw_total μ₀ K T

def markovStateLaw (μ₀ : Law S) (K : S → Law S) : ℕ → Law S
  | 0 => μ₀
  | t + 1 => kernelPushforward (markovStateLaw μ₀ K t) K

def markovMarginal (μ₀ : Law S) (K : S → Law S) (T : ℕ) (t : Fin (T + 1)) : Law S :=
  mapLaw (wfMarkovPathLaw μ₀ K T) (fun path => path t)

private lemma wfMarkovPathLaw_snoc (μ₀ : Law S) (K : S → Law S) (T : ℕ) :
    mapLaw (wfMarkovPathLaw μ₀ K (T + 1)) (piFinSnocEquiv (T + 1) S) =
      jointLaw (wfMarkovPathLaw μ₀ K T) (fun pre => K (pre (Fin.last T))) := by
  apply law_eq_of_mass_eq
  rintro ⟨pre, last⟩
  rw [mapLaw_equiv_mass]
  dsimp [wfMarkovPathLaw, jointLaw, piFinSnocEquiv]
  rw [Fin.prod_univ_castSucc, mul_assoc]
  have h0 : Fin.snoc (α := fun _ => S) pre last (0 : Fin (T + 2)) = pre 0 := by
    change Fin.snoc (α := fun _ => S) pre last (0 : Fin (T + 1)).castSucc = pre 0
    simp
  rw [h0]
  congr 1
  congr 1
  · apply Finset.prod_congr rfl
    intro t _
    have h1 : Fin.snoc (α := fun _ => S) pre last t.castSucc.castSucc = pre t.castSucc := by
      simp
    have h2 : Fin.snoc (α := fun _ => S) pre last t.castSucc.succ = pre t.succ := by
      have hidx : t.castSucc.succ = t.succ.castSucc := Fin.ext rfl
      have h2' : Fin.snoc (α := fun _ => S) pre last t.succ.castSucc = pre t.succ := by
        rw [Fin.snoc_castSucc]
      exact (congrArg (Fin.snoc (α := fun _ => S) pre last) hidx).trans h2'
    rw [h1, h2]
  · have h1 : Fin.snoc (α := fun _ => S) pre last (Fin.last T).castSucc = pre (Fin.last T) := by
      simp
    have h2 : Fin.snoc (α := fun _ => S) pre last (Fin.last T).succ = last := by
      rw [Fin.succ_last]
      simp
    rw [h1, h2]

theorem markovMarginal_eq_markovStateLaw (μ₀ : Law S) (K : S → Law S) (T : ℕ)
    (t : Fin (T + 1)) :
    markovMarginal μ₀ K T t = markovStateLaw μ₀ K t.val := by
  induction T with
  | zero =>
    fin_cases t
    apply law_eq_of_mass_eq
    intro x
    classical
    unfold markovMarginal mapLaw wfMarkovPathLaw markovStateLaw
    dsimp only
    let e : (Fin 1 → S) ≃ S :=
      { toFun := fun f => f 0
        invFun := fun s _ => s
        left_inv := fun f => by funext i; fin_cases i; rfl
        right_inv := fun _ => rfl }
    rw [Fintype.sum_equiv e _ (fun s => if s = x then μ₀.mass s else 0) (fun f => by simp [e])]
    simp
  | succ T ih =>
    refine Fin.lastCases ?_ (fun j => ?_) t
    · apply law_eq_of_mass_eq
      intro y
      have hcomp : markovMarginal μ₀ K (T + 1) (Fin.last (T + 1)) =
          mapLaw (mapLaw (wfMarkovPathLaw μ₀ K (T + 1)) (piFinSnocEquiv (T + 1) S)) Prod.snd := by
        rw [mapLaw_comp]
        rfl
      rw [hcomp, wfMarkovPathLaw_snoc]
      classical
      unfold mapLaw jointLaw markovStateLaw kernelPushforward
      dsimp only
      rw [Fintype.sum_prod_type]
      have hinner : ∀ pre : Fin (T + 1) → S,
          (∑ z : S, if z = y then (wfMarkovPathLaw μ₀ K T).mass pre *
              (K (pre (Fin.last T))).mass z else 0) =
            (wfMarkovPathLaw μ₀ K T).mass pre * (K (pre (Fin.last T))).mass y := by
        intro pre
        simp
      simp_rw [hinner]
      change rejection (wfMarkovPathLaw μ₀ K T) (fun pre => (K (pre (Fin.last T))).mass y) = _
      rw [← rejection_mapLaw (wfMarkovPathLaw μ₀ K T) (fun pre => pre (Fin.last T))
        (fun x => (K x).mass y)]
      change rejection (markovMarginal μ₀ K T (Fin.last T)) (fun x => (K x).mass y) = _
      rw [ih (Fin.last T)]
      rfl
    · have hcomp : markovMarginal μ₀ K (T + 1) j.castSucc =
          mapLaw (mapLaw (wfMarkovPathLaw μ₀ K (T + 1)) (piFinSnocEquiv (T + 1) S))
            (fun p => p.1 j) := by
        rw [mapLaw_comp]
        rfl
      rw [hcomp, wfMarkovPathLaw_snoc]
      have hproj : mapLaw (jointLaw (wfMarkovPathLaw μ₀ K T) (fun pre => K (pre (Fin.last T))))
          (fun p => p.1 j) = markovMarginal μ₀ K T j := by
        classical
        apply law_eq_of_mass_eq
        intro y
        unfold mapLaw jointLaw markovMarginal
        dsimp only
        rw [Fintype.sum_prod_type]
        apply Finset.sum_congr rfl
        intro pre _
        by_cases h : pre j = y
        · simp only [ite_eq_left h, ← Finset.mul_sum, (K _).total, mul_one]
        · simp [h]
      rw [hproj, ih j]
      rfl

private lemma wfMarkovPathLaw_absCont (μ₀ : Law S) (K₀ K₁ : S → Law S)
    (hAC : ∀ x y, (K₁ x).mass y = 0 → (K₀ x).mass y = 0) (T : ℕ) :
    ∀ path : Fin (T + 1) → S,
      (wfMarkovPathLaw μ₀ K₁ T).mass path = 0 → (wfMarkovPathLaw μ₀ K₀ T).mass path = 0 := by
  intro path h1
  dsimp [wfMarkovPathLaw] at h1 ⊢
  rcases mul_eq_zero.mp h1 with hμ | hprod
  · rw [hμ, zero_mul]
  · rw [Finset.prod_eq_zero_iff] at hprod
    rcases hprod with ⟨t, ht, hkt⟩
    rw [Finset.prod_eq_zero ht (hAC _ _ hkt), mul_zero]

theorem klDiv_markovChain (μ₀ : Law S) (K₀ K₁ : S → Law S)
    (hAC : ∀ x y, (K₁ x).mass y = 0 → (K₀ x).mass y = 0) (T : ℕ) :
    klDiv (wfMarkovPathLaw μ₀ K₀ T) (wfMarkovPathLaw μ₀ K₁ T) =
      ∑ t : Fin T,
        rejection (markovMarginal μ₀ K₀ T t.castSucc) (fun x => klDiv (K₀ x) (K₁ x)) := by
  have hstate : klDiv (wfMarkovPathLaw μ₀ K₀ T) (wfMarkovPathLaw μ₀ K₁ T) =
      ∑ t : Fin T, rejection (markovStateLaw μ₀ K₀ t.val) (fun x => klDiv (K₀ x) (K₁ x)) := by
    induction T with
    | zero =>
      have heq : wfMarkovPathLaw μ₀ K₀ 0 = wfMarkovPathLaw μ₀ K₁ 0 := by
        apply law_eq_of_mass_eq
        intro path
        simp [wfMarkovPathLaw]
      rw [heq, klDiv_self]
      simp
    | succ T ih =>
      rw [← klDiv_equiv _ _ (piFinSnocEquiv (T + 1) S),
        wfMarkovPathLaw_snoc, wfMarkovPathLaw_snoc]
      rw [klDiv_jointLaw_chain _ _ _ _ (wfMarkovPathLaw_absCont μ₀ K₀ K₁ hAC T)
        (fun pre y hy => hAC (pre (Fin.last T)) y hy)]
      rw [ih, Fin.sum_univ_castSucc]
      congr 1
      have hlast : rejection (wfMarkovPathLaw μ₀ K₀ T)
          (fun pre => klDiv (K₀ (pre (Fin.last T))) (K₁ (pre (Fin.last T)))) =
          rejection (markovMarginal μ₀ K₀ T (Fin.last T)) (fun x => klDiv (K₀ x) (K₁ x)) :=
        (rejection_mapLaw (wfMarkovPathLaw μ₀ K₀ T) (fun pre => pre (Fin.last T))
          (fun x => klDiv (K₀ x) (K₁ x))).symm
      rw [hlast, markovMarginal_eq_markovStateLaw]
  rw [hstate]
  apply Finset.sum_congr rfl
  intro t _
  rw [markovMarginal_eq_markovStateLaw]
  rfl

end MarkovChain

end BinomialAndMarkov

section WFLifeCycleA

abbrev GenStep (N : ℕ) (Pat : Type*) : Type _ :=
  (Fin N → Fin N) × (Fin N → Fin N) × (Fin N → Pat)

abbrev WFHistory (N T : ℕ) (Pat : Type*) : Type _ :=
  (Fin N → Bool) × (Fin T → GenStep N Pat)

def focalAllelesAt {N T : ℕ} {Pat : Type*} (a₀ : Fin N → Bool)
    (steps : Fin T → GenStep N Pat) : ∀ n : ℕ, n ≤ T → (Fin N → Bool)
  | 0, _ => a₀
  | n + 1, hn => fun i =>
      focalAllelesAt a₀ steps n (Nat.le_of_succ_le hn) ((steps ⟨n, hn⟩).1 i)

def focalAlleles {N T : ℕ} {Pat : Type*} (h : WFHistory N T Pat)
    (t : Fin (T + 1)) : Fin N → Bool :=
  focalAllelesAt h.1 h.2 t.val (Nat.le_of_lt_succ t.isLt)

private lemma focalAlleles_zero {N T : ℕ} {Pat : Type*} (h : WFHistory N T Pat) :
    focalAlleles h 0 = h.1 := rfl

private lemma focalAlleles_succ {N T : ℕ} {Pat : Type*} (h : WFHistory N T Pat) (t : Fin T) :
    focalAlleles h t.succ = fun i => focalAlleles h t.castSucc ((h.2 t).1 i) := rfl

private lemma focalAllelesAt_snoc {N T : ℕ} {Pat : Type*} (a₀ : Fin N → Bool)
    (steps : Fin T → GenStep N Pat) (last : GenStep N Pat) :
    ∀ (n : ℕ) (hn : n ≤ T),
      focalAllelesAt a₀ (Fin.snoc steps last) n (Nat.le_succ_of_le hn) =
        focalAllelesAt a₀ steps n hn
  | 0, _ => rfl
  | n + 1, hn => by
    funext i
    have hstep :
        (Fin.snoc (α := fun _ => GenStep N Pat) steps last ⟨n, Nat.le_succ_of_le hn⟩) =
          steps ⟨n, hn⟩ := by
      have hidx : (⟨n, Nat.le_succ_of_le hn⟩ : Fin (T + 1)) = (⟨n, hn⟩ : Fin T).castSucc := rfl
      rw [hidx, Fin.snoc_castSucc]
    dsimp only [focalAllelesAt]
    rw [hstep, focalAllelesAt_snoc a₀ steps last n (Nat.le_of_succ_le hn)]

private lemma focalAlleles_snoc_castSucc {N T : ℕ} {Pat : Type*} (a₀ : Fin N → Bool)
    (steps : Fin T → GenStep N Pat) (last : GenStep N Pat) (t : Fin (T + 1)) :
    focalAlleles (a₀, Fin.snoc steps last) t.castSucc = focalAlleles (a₀, steps) t :=
  focalAllelesAt_snoc a₀ steps last t.val (Nat.le_of_lt_succ t.isLt)

def countPath {N T : ℕ} {Pat : Type*} (h : WFHistory N T Pat) :
    Fin (T + 1) → Fin (N + 1) :=
  fun t => boolCount (focalAlleles h t)

def wfWeight (N : ℕ) (k : Fin (N + 1)) (s : ℝ) : ℝ :=
  ((N : ℝ) - (k.val : ℝ)) + (k.val : ℝ) * Real.exp s

theorem wfWeight_pos {N : ℕ} (hN : 0 < N) (k : Fin (N + 1)) (s : ℝ) :
    0 < wfWeight N k s := by
  unfold wfWeight
  have hk_le : (k.val : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.le_of_lt_succ k.isLt
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  by_cases hk : k.val = 0
  · simp [hk, hN_pos]
  · have hk_pos : (0 : ℝ) < (k.val : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk
    have hexp : 0 < (k.val : ℝ) * Real.exp s := mul_pos hk_pos (Real.exp_pos s)
    linarith

theorem wfWeight_zero (N : ℕ) (k : Fin (N + 1)) : wfWeight N k 0 = (N : ℝ) := by
  unfold wfWeight
  simp

private lemma sum_focalWeight {N : ℕ} (a : Fin N → Bool) (s : ℝ) :
    ∑ j : Fin N, (if a j then Real.exp s else 1) = wfWeight N (boolCount a) s := by
  have htrue : (Finset.univ.filter (fun j : Fin N => a j = true)).card = (boolCount a).val := rfl
  have hfalse : (Finset.univ.filter (fun j : Fin N => ¬ a j = true)).card =
      N - (boolCount a).val := by
    have hadd := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin N)))
      (p := fun j : Fin N => a j = true)
    rw [Finset.card_fin, htrue] at hadd
    omega
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin N => a j = true)]
  have h1 : ∑ j ∈ Finset.univ.filter (fun j : Fin N => a j = true),
      (if a j then Real.exp s else 1) = ((boolCount a).val : ℝ) * Real.exp s := by
    calc
      ∑ j ∈ Finset.univ.filter (fun j : Fin N => a j = true),
          (if a j then Real.exp s else 1)
          = ∑ _j ∈ Finset.univ.filter (fun j : Fin N => a j = true), Real.exp s := by
            apply Finset.sum_congr rfl
            intro j hj
            simp [(Finset.mem_filter.mp hj).2]
      _ = ((boolCount a).val : ℝ) * Real.exp s := by
            rw [Finset.sum_const, htrue, nsmul_eq_mul]
  have h2 : ∑ j ∈ Finset.univ.filter (fun j : Fin N => ¬ a j = true),
      (if a j then Real.exp s else 1) = (N : ℝ) - ((boolCount a).val : ℝ) := by
    calc
      ∑ j ∈ Finset.univ.filter (fun j : Fin N => ¬ a j = true),
          (if a j then Real.exp s else 1)
          = ∑ _j ∈ Finset.univ.filter (fun j : Fin N => ¬ a j = true), (1 : ℝ) := by
            apply Finset.sum_congr rfl
            intro j hj
            simp [(Finset.mem_filter.mp hj).2]
      _ = ((N - (boolCount a).val : ℕ) : ℝ) := by
            rw [Finset.sum_const, hfalse, nsmul_eq_mul, mul_one]
      _ = (N : ℝ) - ((boolCount a).val : ℝ) := by
            rw [Nat.cast_sub (Nat.le_of_lt_succ (boolCount a).isLt)]
  rw [h1, h2]
  unfold wfWeight
  ring

private lemma prod_focalWeight {N : ℕ} (b : Fin N → Bool) (s : ℝ) :
    ∏ i : Fin N, (if b i then Real.exp s else 1) = Real.exp (s * ((boolCount b).val : ℝ)) := by
  have hpt : ∀ i : Fin N, (if b i then Real.exp s else 1) = Real.exp (if b i then s else 0) := by
    intro i
    cases b i <;> simp
  simp_rw [hpt, ← Real.exp_sum]
  congr 1
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  dsimp [boolCount]
  ring

def wfParentLaw (N : ℕ) (hN : 0 < N) (a : Fin N → Bool) (s : ℝ) : Law (Fin N) where
  mass j := (if a j then Real.exp s else 1) / wfWeight N (boolCount a) s
  nonneg j := by
    apply div_nonneg _ (wfWeight_pos hN (boolCount a) s).le
    split_ifs
    · exact (Real.exp_pos s).le
    · norm_num
  total := by
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul, sum_focalWeight, mul_inv_cancel₀ (wfWeight_pos hN (boolCount a) s).ne']

def wfUnifParentLaw (N : ℕ) (hN : 0 < N) : Law (Fin N) where
  mass _ := 1 / (N : ℝ)
  nonneg _ := by
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    positivity
  total := by
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    simp [Finset.sum_const, hNpos.ne']

def wfStepLawA (N : ℕ) (hN : 0 < N) {Pat : Type*} [Fintype Pat]
    (recombLaw : Law Pat) (a : Fin N → Bool) (s : ℝ) : Law (GenStep N Pat) where
  mass step :=
    ∏ i : Fin N,
      ((if a (step.1 i) then Real.exp s else 1) / wfWeight N (boolCount a) s) *
        (1 / (N : ℝ)) * recombLaw.mass (step.2.2 i)
  nonneg step := by
    apply Finset.prod_nonneg
    intro i _
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have h1 : 0 ≤ (if a (step.1 i) then Real.exp s else 1) / wfWeight N (boolCount a) s :=
      (wfParentLaw N hN a s).nonneg (step.1 i)
    have h2 : 0 ≤ 1 / (N : ℝ) := by positivity
    exact mul_nonneg (mul_nonneg h1 h2) (recombLaw.nonneg _)
  total := by
    have hfac : ∀ step : GenStep N Pat,
        (∏ i : Fin N,
          ((if a (step.1 i) then Real.exp s else 1) / wfWeight N (boolCount a) s) *
            (1 / (N : ℝ)) * recombLaw.mass (step.2.2 i)) =
          (iid (wfParentLaw N hN a s) N).mass step.1 *
            ((iid (wfUnifParentLaw N hN) N).mass step.2.1 *
              (iid recombLaw N).mass step.2.2) := by
      intro step
      dsimp [iid, wfParentLaw, wfUnifParentLaw]
      simp only [Finset.prod_mul_distrib, mul_assoc]
    simp_rw [hfac]
    rw [Fintype.sum_prod_type]
    have h2 : ∀ π₁ : Fin N → Fin N,
        (∑ p : (Fin N → Fin N) × (Fin N → Pat),
          (iid (wfParentLaw N hN a s) N).mass π₁ *
            ((iid (wfUnifParentLaw N hN) N).mass p.1 * (iid recombLaw N).mass p.2)) =
          (iid (wfParentLaw N hN a s) N).mass π₁ := by
      intro π₁
      rw [← Finset.mul_sum, Fintype.sum_prod_type]
      simp only [← Finset.mul_sum, (iid recombLaw N).total, mul_one,
        (iid (wfUnifParentLaw N hN) N).total]
    simp_rw [h2]
    exact (iid (wfParentLaw N hN a s) N).total

lemma wfHistoryLawA_total (N T : ℕ) (hN : 0 < N) {Pat : Type*} [Fintype Pat]
    (initLaw : Law (Fin N → Bool)) (recombLaw : Law Pat) (s : ℝ) :
    ∑ h : WFHistory N T Pat,
      initLaw.mass h.1 *
        ∏ t : Fin T,
          (wfStepLawA N hN recombLaw (focalAlleles h t.castSucc) s).mass (h.2 t) = 1 := by
  induction T with
  | zero =>
    rw [Fintype.sum_prod_type]
    have h0 : ∀ a₀ : Fin N → Bool,
        (∑ _steps : Fin 0 → GenStep N Pat, initLaw.mass a₀ * 1) = initLaw.mass a₀ := by
      intro a₀
      simp
    simpa [h0] using initLaw.total
  | succ T ih =>
    let e : WFHistory N (T + 1) Pat ≃ WFHistory N T Pat × GenStep N Pat :=
      { toFun := fun h => ((h.1, (piFinSnocEquiv T (GenStep N Pat) h.2).1),
          (piFinSnocEquiv T (GenStep N Pat) h.2).2)
        invFun := fun p => (p.1.1, Fin.snoc p.1.2 p.2)
        left_inv := fun h => by
          rcases h with ⟨a₀, steps⟩
          exact Prod.ext rfl ((piFinSnocEquiv T (GenStep N Pat)).left_inv steps)
        right_inv := fun p => by
          rcases p with ⟨⟨a₀, steps⟩, last⟩
          simp [piFinSnocEquiv] }
    rw [Fintype.sum_equiv e _
      (fun p =>
        (initLaw.mass p.1.1 *
          ∏ t : Fin T,
            (wfStepLawA N hN recombLaw (focalAlleles p.1 t.castSucc) s).mass (p.1.2 t)) *
        (wfStepLawA N hN recombLaw (focalAlleles p.1 (Fin.last T)) s).mass p.2)]
    · rw [Fintype.sum_prod_type]
      have hinner : ∀ hpre : WFHistory N T Pat,
          ∑ last : GenStep N Pat,
              (initLaw.mass hpre.1 *
                ∏ t : Fin T,
                  (wfStepLawA N hN recombLaw (focalAlleles hpre t.castSucc) s).mass (hpre.2 t)) *
                (wfStepLawA N hN recombLaw (focalAlleles hpre (Fin.last T)) s).mass last =
            initLaw.mass hpre.1 *
              ∏ t : Fin T,
                (wfStepLawA N hN recombLaw (focalAlleles hpre t.castSucc) s).mass (hpre.2 t) := by
        intro hpre
        rw [← Finset.mul_sum, (wfStepLawA N hN recombLaw _ s).total, mul_one]
      simp_rw [hinner]
      exact ih
    · intro h
      rcases h with ⟨a₀, steps⟩
      have hsnoc : steps = Fin.snoc (fun t : Fin T => steps t.castSucc) (steps (Fin.last T)) :=
        ((piFinSnocEquiv T (GenStep N Pat)).left_inv steps).symm
      change initLaw.mass a₀ *
          ∏ t : Fin (T + 1),
            (wfStepLawA N hN recombLaw (focalAlleles (a₀, steps) t.castSucc) s).mass (steps t) =
        (initLaw.mass a₀ *
          ∏ t : Fin T,
            (wfStepLawA N hN recombLaw
              (focalAlleles (a₀, fun u : Fin T => steps u.castSucc) t.castSucc) s).mass
              (steps t.castSucc)) *
          (wfStepLawA N hN recombLaw
            (focalAlleles (a₀, fun u : Fin T => steps u.castSucc) (Fin.last T)) s).mass
            (steps (Fin.last T))
      rw [Fin.prod_univ_castSucc, mul_assoc]
      congr 1
      congr 1
      · apply Finset.prod_congr rfl
        intro t _
        have hf : focalAlleles (a₀, steps) t.castSucc.castSucc =
            focalAlleles (a₀, fun u : Fin T => steps u.castSucc) t.castSucc := by
          conv_lhs => rw [hsnoc]
          exact focalAlleles_snoc_castSucc a₀ _ _ t.castSucc
        rw [hf]
      · have hf : focalAlleles (a₀, steps) (Fin.last T).castSucc =
            focalAlleles (a₀, fun u : Fin T => steps u.castSucc) (Fin.last T) := by
          conv_lhs => rw [hsnoc]
          exact focalAlleles_snoc_castSucc a₀ _ _ (Fin.last T)
        rw [hf]

def wfHistoryLawA (N T : ℕ) (hN : 0 < N) {Pat : Type*} [Fintype Pat]
    (initLaw : Law (Fin N → Bool)) (recombLaw : Law Pat) (s : ℝ) :
    Law (WFHistory N T Pat) where
  mass h :=
    initLaw.mass h.1 *
      ∏ t : Fin T, (wfStepLawA N hN recombLaw (focalAlleles h t.castSucc) s).mass (h.2 t)
  nonneg _h := mul_nonneg (initLaw.nonneg _)
    (Finset.prod_nonneg fun _t _ => (wfStepLawA _ _ _ _ _).nonneg _)
  total := wfHistoryLawA_total N T hN initLaw recombLaw s

def wfPathLikelihoodRatio (N T : ℕ) (path : Fin (T + 1) → Fin (N + 1)) (s : ℝ) : ℝ :=
  ∏ t : Fin T,
    Real.exp (s * ((path t.succ).val : ℝ)) *
      ((N : ℝ) / wfWeight N (path t.castSucc) s) ^ N

theorem wfPathLikelihoodRatio_pos {N T : ℕ} (hN : 0 < N)
    (path : Fin (T + 1) → Fin (N + 1)) (s : ℝ) :
    0 < wfPathLikelihoodRatio N T path s := by
  unfold wfPathLikelihoodRatio
  apply Finset.prod_pos
  intro t _
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hWpos : 0 < wfWeight N (path t.castSucc) s := wfWeight_pos hN (path t.castSucc) s
  positivity

private lemma wfStepLawA_factorization (N : ℕ) (hN : 0 < N) {Pat : Type*} [Fintype Pat]
    (recombLaw : Law Pat) (a : Fin N → Bool) (step : GenStep N Pat) (s : ℝ) :
    (wfStepLawA N hN recombLaw a s).mass step =
      (wfStepLawA N hN recombLaw a 0).mass step *
        (Real.exp (s * ((boolCount (fun i => a (step.1 i))).val : ℝ)) *
          ((N : ℝ) / wfWeight N (boolCount a) s) ^ N) := by
  have hNne : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hWne : wfWeight N (boolCount a) s ≠ 0 := (wfWeight_pos hN (boolCount a) s).ne'
  dsimp [wfStepLawA]
  have h0 : ∀ i : Fin N,
      ((if a (step.1 i) then Real.exp 0 else 1) / wfWeight N (boolCount a) 0) =
        1 / (N : ℝ) := by
    intro i
    rw [Real.exp_zero, ite_self, wfWeight_zero]
  simp_rw [h0]
  rw [← prod_focalWeight (fun i => a (step.1 i)) s]
  have hpow : ((N : ℝ) / wfWeight N (boolCount a) s) ^ N =
      ∏ _i : Fin N, ((N : ℝ) / wfWeight N (boolCount a) s) := by
    rw [Finset.prod_const, Finset.card_fin]
  rw [hpow, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  field_simp [hNne, hWne]

theorem wfHistoryLawA_factorization (N T : ℕ) (hN : 0 < N) {Pat : Type*} [Fintype Pat]
    (initLaw : Law (Fin N → Bool)) (recombLaw : Law Pat) (s : ℝ)
    (h : WFHistory N T Pat) :
    (wfHistoryLawA N T hN initLaw recombLaw s).mass h =
      (wfHistoryLawA N T hN initLaw recombLaw 0).mass h *
        wfPathLikelihoodRatio N T (countPath h) s := by
  dsimp [wfHistoryLawA, wfPathLikelihoodRatio, countPath]
  rw [mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  apply Finset.prod_congr rfl
  intro t _
  exact wfStepLawA_factorization N hN recombLaw (focalAlleles h t.castSucc) (h.2 t) s

def pathLawA (N T : ℕ) (hN : 0 < N) {Pat : Type*} [Fintype Pat]
    (initLaw : Law (Fin N → Bool)) (recombLaw : Law Pat) (s : ℝ) :
    Law (Fin (T + 1) → Fin (N + 1)) :=
  mapLaw (wfHistoryLawA N T hN initLaw recombLaw s) countPath

theorem pathLawA_factorization (N T : ℕ) (hN : 0 < N) {Pat : Type*} [Fintype Pat]
    (initLaw : Law (Fin N → Bool)) (recombLaw : Law Pat) (s : ℝ)
    (path : Fin (T + 1) → Fin (N + 1)) :
    (pathLawA N T hN initLaw recombLaw s).mass path =
      (pathLawA N T hN initLaw recombLaw 0).mass path *
        wfPathLikelihoodRatio N T path s := by
  classical
  unfold pathLawA mapLaw
  dsimp only
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro h _
  by_cases hp : countPath h = path
  · rw [ite_eq_left hp, ite_eq_left hp, ← hp]
    exact wfHistoryLawA_factorization N T hN initLaw recombLaw s h
  · simp [hp]

theorem wfHistoryLawA_absCont (N T : ℕ) (hN : 0 < N) {Pat : Type*} [Fintype Pat]
    (initLaw : Law (Fin N → Bool)) (recombLaw : Law Pat) (s : ℝ)
    (h : WFHistory N T Pat) :
    (wfHistoryLawA N T hN initLaw recombLaw s).mass h = 0 ↔
      (wfHistoryLawA N T hN initLaw recombLaw 0).mass h = 0 := by
  rw [wfHistoryLawA_factorization N T hN initLaw recombLaw s h]
  have hpos := wfPathLikelihoodRatio_pos hN (countPath h) s
  exact ⟨fun hm => (mul_eq_zero.mp hm).resolve_right hpos.ne',
    fun h0 => by rw [h0, zero_mul]⟩

theorem pathLawA_absCont (N T : ℕ) (hN : 0 < N) {Pat : Type*} [Fintype Pat]
    (initLaw : Law (Fin N → Bool)) (recombLaw : Law Pat) (s : ℝ)
    (path : Fin (T + 1) → Fin (N + 1)) :
    (pathLawA N T hN initLaw recombLaw s).mass path = 0 ↔
      (pathLawA N T hN initLaw recombLaw 0).mass path = 0 := by
  rw [pathLawA_factorization N T hN initLaw recombLaw s path]
  have hpos := wfPathLikelihoodRatio_pos hN path s
  exact ⟨fun hm => (mul_eq_zero.mp hm).resolve_right hpos.ne',
    fun h0 => by rw [h0, zero_mul]⟩

def wfCondKernelA (N T : ℕ) (hN : 0 < N) {Pat : Type*} [Fintype Pat]
    (initLaw : Law (Fin N → Bool)) (recombLaw : Law Pat)
    (path : Fin (T + 1) → Fin (N + 1)) : Law (WFHistory N T Pat) :=
  let P₀ := wfHistoryLawA N T hN initLaw recombLaw 0
  let M₀ := pathLawA N T hN initLaw recombLaw 0
  if hm : M₀.mass path = 0 then P₀
  else
    { mass := fun h => by
        classical
        exact if countPath h = path then P₀.mass h / M₀.mass path else 0
      nonneg := fun h => by
        classical
        split_ifs
        · exact div_nonneg (P₀.nonneg h) (M₀.nonneg path)
        · exact le_rfl
      total := by
        classical
        have hsum : (∑ h : WFHistory N T Pat,
            if countPath h = path then P₀.mass h / M₀.mass path else 0) =
            (∑ h : WFHistory N T Pat, if countPath h = path then P₀.mass h else 0) *
              (M₀.mass path)⁻¹ := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro h _
          split_ifs <;> simp [div_eq_mul_inv]
        have hM₀ : (∑ h : WFHistory N T Pat, if countPath h = path then P₀.mass h else 0) =
            M₀.mass path := by
          unfold M₀ pathLawA mapLaw
          dsimp only
          apply Finset.sum_congr rfl
          intro h _
          split_ifs <;> rfl
        rw [hsum, hM₀, mul_inv_cancel₀ hm] }

theorem wfHistoryLawA_eq_mapLaw_joint (N T : ℕ) (hN : 0 < N) {Pat : Type*} [Fintype Pat]
    (initLaw : Law (Fin N → Bool)) (recombLaw : Law Pat) (s : ℝ) :
    wfHistoryLawA N T hN initLaw recombLaw s =
      mapLaw (jointLaw (pathLawA N T hN initLaw recombLaw s)
        (wfCondKernelA N T hN initLaw recombLaw)) Prod.snd := by
  classical
  apply law_eq_of_mass_eq
  intro h
  set P₀ := wfHistoryLawA N T hN initLaw recombLaw 0
  set M₀ := pathLawA N T hN initLaw recombLaw 0
  have hrhs :
      (mapLaw (jointLaw (pathLawA N T hN initLaw recombLaw s)
        (wfCondKernelA N T hN initLaw recombLaw)) Prod.snd).mass h =
        ∑ path : Fin (T + 1) → Fin (N + 1),
          (pathLawA N T hN initLaw recombLaw s).mass path *
            (wfCondKernelA N T hN initLaw recombLaw path).mass h := by
    unfold mapLaw jointLaw
    dsimp only
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro path _
    trans (∑ x : WFHistory N T Pat,
      if x = h then
        (pathLawA N T hN initLaw recombLaw s).mass path *
          (wfCondKernelA N T hN initLaw recombLaw path).mass x
      else 0)
    · apply Finset.sum_congr rfl
      intro x _
      split_ifs <;> rfl
    · rw [Finset.sum_eq_single h]
      · simp
      · intro x _ hxh
        simp [hxh]
      · intro hh
        exact (hh (Finset.mem_univ h)).elim
  rw [hrhs]
  have hterm : ∀ path : Fin (T + 1) → Fin (N + 1),
      (pathLawA N T hN initLaw recombLaw s).mass path *
          (wfCondKernelA N T hN initLaw recombLaw path).mass h =
        if path = countPath h then (wfHistoryLawA N T hN initLaw recombLaw s).mass h else 0 := by
    intro path
    by_cases hm : M₀.mass path = 0
    · have hms : (pathLawA N T hN initLaw recombLaw s).mass path = 0 :=
        (pathLawA_absCont N T hN initLaw recombLaw s path).mpr hm
      rw [hms, zero_mul]
      by_cases hp : path = countPath h
      · rw [ite_eq_left hp]
        have hP0h : P₀.mass h = 0 := by
          have hle : P₀.mass h ≤ M₀.mass (countPath h) := by
            have hmem : h ∈ (Finset.univ : Finset (WFHistory N T Pat)) := Finset.mem_univ h
            have hle' := Finset.single_le_sum
              (f := fun x : WFHistory N T Pat =>
                @ite ℝ (countPath x = countPath h) (Classical.propDecidable _) (P₀.mass x) 0)
              (fun x _ => by split_ifs <;> [exact P₀.nonneg x; exact le_rfl]) hmem
            simpa [M₀, pathLawA, mapLaw] using hle'
          rw [← hp, hm] at hle
          exact le_antisymm hle (P₀.nonneg h)
        symm
        exact (wfHistoryLawA_absCont N T hN initLaw recombLaw s h).mpr hP0h
      · rw [ite_eq_right hp]
    · dsimp only [wfCondKernelA]
      rw [dite_eq_right hm]
      dsimp only
      by_cases hp : path = countPath h
      · rw [ite_eq_left hp, ite_eq_left hp.symm,
          pathLawA_factorization N T hN initLaw recombLaw s path,
          wfHistoryLawA_factorization N T hN initLaw recombLaw s h, hp]
        change M₀.mass (countPath h) * wfPathLikelihoodRatio N T (countPath h) s *
          (P₀.mass h / M₀.mass (countPath h)) =
          P₀.mass h * wfPathLikelihoodRatio N T (countPath h) s
        rw [hp] at hm
        field_simp [hm]
      · have hne : countPath h ≠ path := Ne.symm hp
        rw [ite_eq_right hp, ite_eq_right hne, mul_zero]
  simp_rw [hterm]
  simp

theorem wf_recomb_before_sel_tv_ceiling (N T : ℕ) (hN : 0 < N) {Pat D : Type*}
    [Fintype Pat] [Fintype D]
    (initLaw : Law (Fin N → Bool)) (recombLaw : Law Pat)
    (obs : WFHistory N T Pat → D) (s : ℝ) :
    totalVariation (mapLaw (wfHistoryLawA N T hN initLaw recombLaw s) obs)
        (mapLaw (wfHistoryLawA N T hN initLaw recombLaw 0) obs) ≤
      totalVariation (pathLawA N T hN initLaw recombLaw s)
        (pathLawA N T hN initLaw recombLaw 0) := by
  rw [wfHistoryLawA_eq_mapLaw_joint N T hN initLaw recombLaw s,
    wfHistoryLawA_eq_mapLaw_joint N T hN initLaw recombLaw 0,
    mapLaw_comp, mapLaw_comp]
  exact count_path_tv_ceiling (pathLawA N T hN initLaw recombLaw)
    (wfCondKernelA N T hN initLaw recombLaw) (obs ∘ Prod.snd) s

theorem wf_recomb_before_sel_kl_ceiling (N T : ℕ) (hN : 0 < N) {Pat D : Type*}
    [Fintype Pat] [Fintype D]
    (initLaw : Law (Fin N → Bool)) (recombLaw : Law Pat)
    (obs : WFHistory N T Pat → D) (s : ℝ) :
    klDiv (mapLaw (wfHistoryLawA N T hN initLaw recombLaw 0) obs)
        (mapLaw (wfHistoryLawA N T hN initLaw recombLaw s) obs) ≤
      klDiv (pathLawA N T hN initLaw recombLaw 0)
        (pathLawA N T hN initLaw recombLaw s) := by
  rw [wfHistoryLawA_eq_mapLaw_joint N T hN initLaw recombLaw 0,
    wfHistoryLawA_eq_mapLaw_joint N T hN initLaw recombLaw s,
    mapLaw_comp, mapLaw_comp]
  exact kl_joint_map_le (pathLawA N T hN initLaw recombLaw 0)
    (pathLawA N T hN initLaw recombLaw s) (wfCondKernelA N T hN initLaw recombLaw)
    (obs ∘ Prod.snd) (fun path h => (pathLawA_absCont N T hN initLaw recombLaw s path).mp h)

theorem wfHistoryLawA_kl_eq_pathLawA (N T : ℕ) (hN : 0 < N) {Pat : Type*} [Fintype Pat]
    (initLaw : Law (Fin N → Bool)) (recombLaw : Law Pat) (s : ℝ) :
    klDiv (wfHistoryLawA N T hN initLaw recombLaw 0)
        (wfHistoryLawA N T hN initLaw recombLaw s) =
      klDiv (pathLawA N T hN initLaw recombLaw 0)
        (pathLawA N T hN initLaw recombLaw s) := by
  have hr : ∀ h : WFHistory N T Pat,
      (wfHistoryLawA N T hN initLaw recombLaw 0).mass h =
        (wfHistoryLawA N T hN initLaw recombLaw s).mass h *
          (wfPathLikelihoodRatio N T (countPath h) s)⁻¹ := by
    intro h
    rw [wfHistoryLawA_factorization N T hN initLaw recombLaw s h, mul_assoc,
      mul_inv_cancel₀ (wfPathLikelihoodRatio_pos hN (countPath h) s).ne', mul_one]
  exact (klDiv_mapLaw_eq_of_const_ratio _ _ countPath
    (fun path => (wfPathLikelihoodRatio N T path s)⁻¹) hr).symm

end WFLifeCycleA

section WFLifeCycleBReversal

def wfSingleChildLawB (N : ℕ) (hN : 0 < N) (a : Fin N → Bool)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (s : ℝ) : Law (Fin N × Fin N × Bool) where
  mass c :=
    (wfParentLaw N hN a s).mass c.1 *
      ((bernoulliLaw r hr0 hr1).mass c.2.2 *
        (if c.2.2 then (wfParentLaw N hN a s).mass c.2.1
          else (wfUnifParentLaw N hN).mass c.2.1))
  nonneg c := by
    have h1 := (wfParentLaw N hN a s).nonneg c.1
    have h2 := (bernoulliLaw r hr0 hr1).nonneg c.2.2
    have h3 : 0 ≤ (if c.2.2 then (wfParentLaw N hN a s).mass c.2.1
        else (wfUnifParentLaw N hN).mass c.2.1) := by
      split_ifs
      · exact (wfParentLaw N hN a s).nonneg c.2.1
      · exact (wfUnifParentLaw N hN).nonneg c.2.1
    exact mul_nonneg h1 (mul_nonneg h2 h3)
  total := by
    rw [Fintype.sum_prod_type]
    have hinner : ∀ j₁ : Fin N,
        ∑ p : Fin N × Bool,
            (wfParentLaw N hN a s).mass j₁ *
              ((bernoulliLaw r hr0 hr1).mass p.2 *
                (if p.2 then (wfParentLaw N hN a s).mass p.1
                  else (wfUnifParentLaw N hN).mass p.1)) =
          (wfParentLaw N hN a s).mass j₁ := by
      intro j₁
      rw [← Finset.mul_sum, Fintype.sum_prod_type, Finset.sum_comm]
      have h2 : ∀ b : Bool,
          ∑ j₂ : Fin N,
              (bernoulliLaw r hr0 hr1).mass b *
                (if b then (wfParentLaw N hN a s).mass j₂
                  else (wfUnifParentLaw N hN).mass j₂) =
            (bernoulliLaw r hr0 hr1).mass b := by
        intro b
        rw [← Finset.mul_sum]
        cases b
        · simp [(wfUnifParentLaw N hN).total]
        · simp [(wfParentLaw N hN a s).total]
      simp_rw [h2]
      rw [(bernoulliLaw r hr0 hr1).total, mul_one]
    simp_rw [hinner]
    exact (wfParentLaw N hN a s).total

def genStepChildrenEquiv (N : ℕ) : GenStep N Bool ≃ (Fin N → Fin N × Fin N × Bool) where
  toFun step i := (step.1 i, step.2.1 i, step.2.2 i)
  invFun f := (fun i => (f i).1, fun i => (f i).2.1, fun i => (f i).2.2)
  left_inv step := by
    rcases step with ⟨π₁, π₂, χ⟩
    rfl
  right_inv f := by
    funext i
    rfl

def wfOneGenLawB (N : ℕ) (hN : 0 < N) (a : Fin N → Bool)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (s : ℝ) : Law (GenStep N Bool) where
  mass step :=
    ∏ i : Fin N,
      (wfParentLaw N hN a s).mass (step.1 i) *
        ((bernoulliLaw r hr0 hr1).mass (step.2.2 i) *
          (if step.2.2 i then (wfParentLaw N hN a s).mass (step.2.1 i)
            else (wfUnifParentLaw N hN).mass (step.2.1 i)))
  nonneg step := Finset.prod_nonneg fun i _ =>
    (wfSingleChildLawB N hN a hr0 hr1 s).nonneg (genStepChildrenEquiv N step i)
  total := by
    have h := (iid (wfSingleChildLawB N hN a hr0 hr1 s) N).total
    rw [← h]
    exact Fintype.sum_equiv (genStepChildrenEquiv N) _ _ fun _ => rfl

def oneGenCountPath {N : ℕ} (a₀ : Fin N → Bool) (step : GenStep N Bool) :
    Fin 2 → Fin (N + 1) :=
  ![boolCount a₀, boolCount (fun i => a₀ (step.1 i))]

def pathLawB (N : ℕ) (hN : 0 < N) (a₀ : Fin N → Bool)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (s : ℝ) : Law (Fin 2 → Fin (N + 1)) :=
  mapLaw (wfOneGenLawB N hN a₀ hr0 hr1 s) (oneGenCountPath a₀)

lemma wfSelectedFreq_mem_Icc {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (s : ℝ) :
    0 ≤ wfSelectedFreq p s ∧ wfSelectedFreq p s ≤ 1 := by
  unfold wfSelectedFreq
  have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  have hexp : 0 < Real.exp s := Real.exp_pos s
  have hden : 0 < 1 - p + p * Real.exp s := by
    rcases hp0.eq_or_lt with rfl | hp_pos
    · simp
    · linarith [mul_pos hp_pos hexp]
  refine ⟨div_nonneg (mul_nonneg hp0 hexp.le) hden.le, ?_⟩
  rw [div_le_one hden]
  linarith

private lemma wfSelectedFreq_eq_ratio {N : ℕ} (hN : 0 < N) (k : Fin (N + 1)) (s : ℝ) :
    wfSelectedFreq ((k.val : ℝ) / (N : ℝ)) s =
      ((k.val : ℝ) * Real.exp s) / wfWeight N k s := by
  have hNne : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hWne : wfWeight N k s ≠ 0 := (wfWeight_pos hN k s).ne'
  unfold wfSelectedFreq wfWeight
  have hden : 1 - (k.val : ℝ) / (N : ℝ) + (k.val : ℝ) / (N : ℝ) * Real.exp s =
      (((N : ℝ) - (k.val : ℝ)) + (k.val : ℝ) * Real.exp s) / (N : ℝ) := by
    field_simp [hNne]
  rw [hden]
  field_simp [hNne, hWne]

private lemma mapLaw_wfParentLaw_allele (N : ℕ) (hN : 0 < N) (a : Fin N → Bool) (s : ℝ) :
    mapLaw (wfParentLaw N hN a s) a =
      bernoulliLaw (wfSelectedFreq (((boolCount a).val : ℝ) / (N : ℝ)) s)
        (wfSelectedFreq_mem_Icc
          (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
          (div_le_one_of_le₀ (by exact_mod_cast Nat.le_of_lt_succ (boolCount a).isLt)
            (Nat.cast_nonneg _)) s).1
        (wfSelectedFreq_mem_Icc
          (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
          (div_le_one_of_le₀ (by exact_mod_cast Nat.le_of_lt_succ (boolCount a).isLt)
            (Nat.cast_nonneg _)) s).2 := by
  classical
  apply law_eq_of_mass_eq
  intro b
  have hWne : wfWeight N (boolCount a) s ≠ 0 := (wfWeight_pos hN (boolCount a) s).ne'
  have htrue : (Finset.univ.filter (fun j : Fin N => a j = true)).card = (boolCount a).val := rfl
  have hfalse : (Finset.univ.filter (fun j : Fin N => a j = false)).card =
      N - (boolCount a).val := by
    have hadd := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin N)))
      (p := fun j : Fin N => a j = true)
    have hneg : Finset.univ.filter (fun j : Fin N => ¬ a j = true) =
        Finset.univ.filter (fun j : Fin N => a j = false) := by
      ext j
      cases a j <;> simp
    rw [Finset.card_fin, htrue, hneg] at hadd
    omega
  cases b
  · dsimp only [mapLaw, wfParentLaw, bernoulliLaw]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [wfSelectedFreq_eq_ratio hN (boolCount a) s]
    have hsub : 1 - ((boolCount a).val : ℝ) * Real.exp s / wfWeight N (boolCount a) s =
        ((N : ℝ) - ((boolCount a).val : ℝ)) / wfWeight N (boolCount a) s := by
      have hWdef : wfWeight N (boolCount a) s =
          ((N : ℝ) - ((boolCount a).val : ℝ)) + ((boolCount a).val : ℝ) * Real.exp s := rfl
      field_simp [hWne]
      linarith [hWdef]
    rw [hsub]
    trans (∑ j ∈ Finset.univ.filter (fun j : Fin N => a j = false),
        (if a j then Real.exp s else 1) / wfWeight N (boolCount a) s)
    · rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro j _
      split_ifs <;> rfl
    · calc
        ∑ j ∈ Finset.univ.filter (fun j : Fin N => a j = false),
            (if a j then Real.exp s else 1) / wfWeight N (boolCount a) s
            = ∑ _j ∈ Finset.univ.filter (fun j : Fin N => a j = false),
                1 / wfWeight N (boolCount a) s := by
              apply Finset.sum_congr rfl
              intro j hj
              simp [(Finset.mem_filter.mp hj).2]
        _ = ((N - (boolCount a).val : ℕ) : ℝ) / wfWeight N (boolCount a) s := by
              rw [Finset.sum_const, hfalse, nsmul_eq_mul, mul_one_div]
        _ = ((N : ℝ) - ((boolCount a).val : ℝ)) / wfWeight N (boolCount a) s := by
              rw [Nat.cast_sub (Nat.le_of_lt_succ (boolCount a).isLt)]
  · dsimp only [mapLaw, wfParentLaw, bernoulliLaw]
    simp only [↓reduceIte]
    rw [wfSelectedFreq_eq_ratio hN (boolCount a) s]
    trans (∑ j ∈ Finset.univ.filter (fun j : Fin N => a j = true),
        (if a j then Real.exp s else 1) / wfWeight N (boolCount a) s)
    · rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro j _
      split_ifs <;> rfl
    · calc
        ∑ j ∈ Finset.univ.filter (fun j : Fin N => a j = true),
            (if a j then Real.exp s else 1) / wfWeight N (boolCount a) s
            = ∑ _j ∈ Finset.univ.filter (fun j : Fin N => a j = true),
                Real.exp s / wfWeight N (boolCount a) s := by
              apply Finset.sum_congr rfl
              intro j hj
              simp [(Finset.mem_filter.mp hj).2]
        _ = ((boolCount a).val : ℝ) * Real.exp s / wfWeight N (boolCount a) s := by
              rw [Finset.sum_const, htrue, nsmul_eq_mul, mul_div_assoc]

private lemma wfParentLaw_kl_eq_bernoulli (N : ℕ) (hN : 0 < N) (a : Fin N → Bool) (s : ℝ) :
    klDiv (wfParentLaw N hN a 0) (wfParentLaw N hN a s) =
      klDiv (mapLaw (wfParentLaw N hN a 0) a) (mapLaw (wfParentLaw N hN a s) a) := by
  have hNne : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hWne : wfWeight N (boolCount a) s ≠ 0 := (wfWeight_pos hN (boolCount a) s).ne'
  have hr : ∀ j : Fin N,
      (wfParentLaw N hN a 0).mass j =
        (wfParentLaw N hN a s).mass j *
          ((wfWeight N (boolCount a) s / (N : ℝ)) * (if a j then Real.exp (-s) else 1)) := by
    intro j
    dsimp [wfParentLaw]
    rw [Real.exp_zero, ite_self, wfWeight_zero]
    cases a j
    · simp only [Bool.false_eq_true, ↓reduceIte, mul_one]
      field_simp [hNne, hWne]
    · simp only [↓reduceIte]
      have hmul : Real.exp s * Real.exp (-s) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      field_simp [hNne, hWne]
      linarith
  exact (klDiv_mapLaw_eq_of_const_ratio _ _ a
    (fun b => (wfWeight N (boolCount a) s / (N : ℝ)) * (if b then Real.exp (-s) else 1)) hr).symm

private lemma wfSingleChildLawB_kl_eq (N : ℕ) (hN : 0 < N) (a : Fin N → Bool)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (s : ℝ) :
    klDiv (wfSingleChildLawB N hN a hr0 hr1 0) (wfSingleChildLawB N hN a hr0 hr1 s) =
      (1 + r) * klDiv (wfParentLaw N hN a 0) (wfParentLaw N hN a s) := by
  let K : ℝ → Fin N → Law (Fin N × Bool) := fun u _ =>
    { mass := fun p =>
        (bernoulliLaw r hr0 hr1).mass p.2 *
          (if p.2 then (wfParentLaw N hN a u).mass p.1 else (wfUnifParentLaw N hN).mass p.1)
      nonneg := fun p => mul_nonneg ((bernoulliLaw r hr0 hr1).nonneg p.2)
        (by
          split_ifs
          · exact (wfParentLaw N hN a u).nonneg p.1
          · exact (wfUnifParentLaw N hN).nonneg p.1)
      total := by
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        have h : ∀ b : Bool,
            ∑ j₂ : Fin N,
                (bernoulliLaw r hr0 hr1).mass b *
                  (if b then (wfParentLaw N hN a u).mass j₂
                    else (wfUnifParentLaw N hN).mass j₂) =
              (bernoulliLaw r hr0 hr1).mass b := by
          intro b
          rw [← Finset.mul_sum]
          cases b <;> simp [(wfUnifParentLaw N hN).total, (wfParentLaw N hN a u).total]
        simp_rw [h]
        exact (bernoulliLaw r hr0 hr1).total }
  have hEq : ∀ u : ℝ, wfSingleChildLawB N hN a hr0 hr1 u =
      jointLaw (wfParentLaw N hN a u) (K u) := by
    intro u
    apply law_eq_of_mass_eq
    intro c
    rfl
  have hACp : ∀ j : Fin N, (wfParentLaw N hN a s).mass j = 0 →
      (wfParentLaw N hN a 0).mass j = 0 := by
    intro j hj
    have hpos : 0 < (wfParentLaw N hN a s).mass j := by
      dsimp [wfParentLaw]
      apply div_pos _ (wfWeight_pos hN (boolCount a) s)
      split_ifs
      · exact Real.exp_pos s
      · norm_num
    linarith
  have hACK : ∀ (j : Fin N) (p : Fin N × Bool), (K s j).mass p = 0 → (K 0 j).mass p = 0 := by
    intro j p hp
    dsimp [K] at hp ⊢
    rcases mul_eq_zero.mp hp with hb | h2
    · rw [hb, zero_mul]
    · cases hp2 : p.2
      · rw [hp2] at h2
        simp only [Bool.false_eq_true, ↓reduceIte] at h2 ⊢
        rw [h2, mul_zero]
      · rw [hp2] at h2
        simp only [↓reduceIte] at h2 ⊢
        rw [hACp p.1 h2, mul_zero]
  have hKkl : ∀ j : Fin N,
      klDiv (K 0 j) (K s j) = r * klDiv (wfParentLaw N hN a 0) (wfParentLaw N hN a s) := by
    intro j
    let swap : Fin N × Bool ≃ Bool × Fin N := Equiv.prodComm (Fin N) Bool
    have hKswap : ∀ u : ℝ, mapLaw (K u j) swap =
        jointLaw (bernoulliLaw r hr0 hr1)
          (fun b => if b then wfParentLaw N hN a u else wfUnifParentLaw N hN) := by
      intro u
      apply law_eq_of_mass_eq
      rintro ⟨b, j₂⟩
      rw [mapLaw_equiv_mass]
      cases b <;> rfl
    rw [← klDiv_equiv _ _ swap, hKswap 0, hKswap s]
    rw [klDiv_jointLaw_chain _ _ _ _ (fun _ h => h) (fun b j₂ h => by
      cases b
      · simpa using h
      · exact hACp j₂ (by simpa using h))]
    rw [klDiv_self, zero_add]
    unfold rejection bernoulliLaw
    rw [Fintype.sum_bool]
    simp [klDiv_self]
  rw [hEq 0, hEq s, klDiv_jointLaw_chain _ _ _ _ hACp hACK]
  simp_rw [hKkl]
  unfold rejection
  rw [← Finset.sum_mul, (wfParentLaw N hN a 0).total, one_mul]
  ring

private lemma pathLawB_kl_eq (N : ℕ) (hN : 0 < N) (a₀ : Fin N → Bool)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (s : ℝ) :
    klDiv (pathLawB N hN a₀ hr0 hr1 0) (pathLawB N hN a₀ hr0 hr1 s) =
      (N : ℝ) * klDiv (wfParentLaw N hN a₀ 0) (wfParentLaw N hN a₀ s) := by
  have hmap : ∀ u : ℝ,
      mapLaw (wfOneGenLawB N hN a₀ hr0 hr1 u) (fun step => boolCount (fun i => a₀ (step.1 i))) =
        mapLaw (iid (mapLaw (wfParentLaw N hN a₀ u) a₀) N) boolCount := by
    intro u
    have hstep1 : mapLaw (wfOneGenLawB N hN a₀ hr0 hr1 u) (fun step => step.1) =
        iid (wfParentLaw N hN a₀ u) N := by
      have hgen : mapLaw (wfOneGenLawB N hN a₀ hr0 hr1 u) (genStepChildrenEquiv N) =
          iid (wfSingleChildLawB N hN a₀ hr0 hr1 u) N := by
        apply law_eq_of_mass_eq
        intro f
        rw [mapLaw_equiv_mass]
        rfl
      have hcomp : mapLaw (wfOneGenLawB N hN a₀ hr0 hr1 u) (fun step => step.1) =
          mapLaw (mapLaw (wfOneGenLawB N hN a₀ hr0 hr1 u) (genStepChildrenEquiv N))
            (fun f i => (f i).1) := by
        rw [mapLaw_comp]
        rfl
      rw [hcomp, hgen, mapLaw_iid_comp]
      congr 1
      apply law_eq_of_mass_eq
      intro j₁
      classical
      unfold mapLaw wfSingleChildLawB
      dsimp only
      rw [Fintype.sum_prod_type]
      have hsum : ∀ x : Fin N,
          (∑ p : Fin N × Bool,
            if x = j₁ then (wfParentLaw N hN a₀ u).mass x *
              ((bernoulliLaw r hr0 hr1).mass p.2 *
                (if p.2 then (wfParentLaw N hN a₀ u).mass p.1
                  else (wfUnifParentLaw N hN).mass p.1)) else 0) =
            if x = j₁ then (wfParentLaw N hN a₀ u).mass x else 0 := by
        intro x
        by_cases hx : x = j₁
        · simp only [ite_eq_left hx, ← Finset.mul_sum]
          rw [Fintype.sum_prod_type, Finset.sum_comm]
          have hb : ∀ b : Bool,
              ∑ j₂ : Fin N,
                  (bernoulliLaw r hr0 hr1).mass b *
                    (if b then (wfParentLaw N hN a₀ u).mass j₂
                      else (wfUnifParentLaw N hN).mass j₂) =
                (bernoulliLaw r hr0 hr1).mass b := by
            intro b
            rw [← Finset.mul_sum]
            cases b <;> simp [(wfUnifParentLaw N hN).total, (wfParentLaw N hN a₀ u).total]
          simp_rw [hb]
          rw [(bernoulliLaw r hr0 hr1).total, mul_one]
        · simp [hx]
      simp_rw [hsum]
      simp
    have hcomp1 : mapLaw (wfOneGenLawB N hN a₀ hr0 hr1 u)
        (fun step => boolCount (fun i => a₀ (step.1 i))) =
        mapLaw (mapLaw (mapLaw (wfOneGenLawB N hN a₀ hr0 hr1 u) (fun step => step.1))
          (fun π₁ i => a₀ (π₁ i))) boolCount := by
      rw [mapLaw_comp, mapLaw_comp]
      rfl
    rw [hcomp1, hstep1, mapLaw_iid_comp]
  have hinj : Function.Injective (fun k : Fin (N + 1) => ![boolCount a₀, k]) := by
    intro k₁ k₂ h
    have h1 := congrFun h 1
    simpa using h1
  have hpath : ∀ u : ℝ, pathLawB N hN a₀ hr0 hr1 u =
      mapLaw (mapLaw (wfOneGenLawB N hN a₀ hr0 hr1 u)
        (fun step => boolCount (fun i => a₀ (step.1 i))))
        (fun k => ![boolCount a₀, k]) := by
    intro u
    rw [mapLaw_comp]
    rfl
  rw [hpath 0, hpath s, klDiv_mapLaw_injective _ _ _ hinj, hmap 0, hmap s]
  rw [mapLaw_wfParentLaw_allele N hN a₀ 0, mapLaw_wfParentLaw_allele N hN a₀ s]
  rw [mapLaw_iid_bernoulli_boolCount, mapLaw_iid_bernoulli_boolCount]
  set p₀ : ℝ := ((boolCount a₀).val : ℝ) / (N : ℝ)
  have hp0 : 0 ≤ p₀ := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hp1 : p₀ ≤ 1 := div_le_one_of_le₀
    (by exact_mod_cast Nat.le_of_lt_succ (boolCount a₀).isLt) (Nat.cast_nonneg _)
  have h0_eq : wfSelectedFreq p₀ 0 = p₀ := by
    unfold wfSelectedFreq
    simp
  have hs0 : wfSelectedFreq p₀ s = 0 → wfSelectedFreq p₀ 0 = 0 := by
    rw [h0_eq]
    intro h
    unfold wfSelectedFreq at h
    have hexp : 0 < Real.exp s := Real.exp_pos s
    have hden : 0 < 1 - p₀ + p₀ * Real.exp s := by
      rcases hp0.eq_or_lt with h0' | hp_pos
      · simp [← h0']
      · linarith [mul_pos hp_pos hexp, sub_nonneg.mpr hp1]
    have hnum : p₀ * Real.exp s = 0 := (div_eq_zero_iff.mp h).resolve_right hden.ne'
    exact (mul_eq_zero.mp hnum).resolve_right hexp.ne'
  have hs1 : wfSelectedFreq p₀ s = 1 → wfSelectedFreq p₀ 0 = 1 := by
    rw [h0_eq]
    intro h
    unfold wfSelectedFreq at h
    have hexp : 0 < Real.exp s := Real.exp_pos s
    have hden : 0 < 1 - p₀ + p₀ * Real.exp s := by
      rcases hp0.eq_or_lt with h0' | hp_pos
      · simp [← h0']
      · linarith [mul_pos hp_pos hexp, sub_nonneg.mpr hp1]
    have heq := (div_eq_one_iff_eq hden.ne').mp h
    linarith
  rw [klDiv_binomial N _ _ _ _ hs0 hs1]
  rw [wfParentLaw_kl_eq_bernoulli N hN a₀ s, mapLaw_wfParentLaw_allele N hN a₀ 0,
    mapLaw_wfParentLaw_allele N hN a₀ s]
  congr 1
  unfold klDiv bernoulliLaw
  rw [Fintype.sum_bool]
  simp [p₀]

theorem wfOneGenLawB_full_kl_eq (N : ℕ) (hN : 0 < N) (a₀ : Fin N → Bool)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (s : ℝ) :
    klDiv (wfOneGenLawB N hN a₀ hr0 hr1 0) (wfOneGenLawB N hN a₀ hr0 hr1 s) =
      (1 + r) * klDiv (pathLawB N hN a₀ hr0 hr1 0) (pathLawB N hN a₀ hr0 hr1 s) := by
  have hgen : ∀ u : ℝ, mapLaw (wfOneGenLawB N hN a₀ hr0 hr1 u) (genStepChildrenEquiv N) =
      iid (wfSingleChildLawB N hN a₀ hr0 hr1 u) N := by
    intro u
    apply law_eq_of_mass_eq
    intro f
    rw [mapLaw_equiv_mass]
    rfl
  have hAC : ∀ c : Fin N × Fin N × Bool,
      (wfSingleChildLawB N hN a₀ hr0 hr1 s).mass c = 0 →
        (wfSingleChildLawB N hN a₀ hr0 hr1 0).mass c = 0 := by
    intro c hc
    have hACp : ∀ j : Fin N, (wfParentLaw N hN a₀ s).mass j = 0 →
        (wfParentLaw N hN a₀ 0).mass j = 0 := by
      intro j hj
      have hpos : 0 < (wfParentLaw N hN a₀ s).mass j := by
        dsimp [wfParentLaw]
        apply div_pos _ (wfWeight_pos hN (boolCount a₀) s)
        split_ifs
        · exact Real.exp_pos s
        · norm_num
      linarith
    dsimp [wfSingleChildLawB] at hc ⊢
    rcases mul_eq_zero.mp hc with h1 | h23
    · rw [hACp c.1 h1, zero_mul]
    · rcases mul_eq_zero.mp h23 with h2 | h3
      · rw [h2, zero_mul, mul_zero]
      · cases hc2 : c.2.2
        · rw [hc2] at h3
          simp only [Bool.false_eq_true, ↓reduceIte] at h3 ⊢
          rw [h3, mul_zero, mul_zero]
        · rw [hc2] at h3
          simp only [↓reduceIte] at h3 ⊢
          rw [hACp c.2.1 h3, mul_zero, mul_zero]
  rw [← klDiv_equiv _ _ (genStepChildrenEquiv N), hgen 0, hgen s,
    klDiv_iid _ _ N hAC, wfSingleChildLawB_kl_eq N hN a₀ hr0 hr1 s,
    pathLawB_kl_eq N hN a₀ hr0 hr1 s]
  ring

private lemma wfSelectedFreq_half_ne {s : ℝ} (hs : s ≠ 0) :
    wfSelectedFreq (1 / 2) s ≠ 1 / 2 := by
  unfold wfSelectedFreq
  have hexp : 0 < Real.exp s := Real.exp_pos s
  have hden : 0 < 1 - (1 / 2 : ℝ) + (1 / 2 : ℝ) * Real.exp s := by linarith
  intro h
  have h1 := (div_eq_iff hden.ne').mp h
  have h2 : Real.exp s = 1 := by linarith
  have hlog := congrArg Real.log h2
  rw [Real.log_exp, Real.log_one] at hlog
  exact hs hlog

theorem wfOneGenLawB_full_kl_gt_path {r s : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hs : s ≠ 0) :
    klDiv (pathLawB 2 (by norm_num) ![false, true] hr0.le hr1.le 0)
        (pathLawB 2 (by norm_num) ![false, true] hr0.le hr1.le s) <
      klDiv (wfOneGenLawB 2 (by norm_num) ![false, true] hr0.le hr1.le 0)
        (wfOneGenLawB 2 (by norm_num) ![false, true] hr0.le hr1.le s) := by
  rw [wfOneGenLawB_full_kl_eq 2 (by norm_num) ![false, true] hr0.le hr1.le s]
  have hcount : (boolCount (![false, true] : Fin 2 → Bool)).val = 1 := by decide
  have hkl_pos :
      0 < klDiv (pathLawB 2 (by norm_num) ![false, true] hr0.le hr1.le 0)
        (pathLawB 2 (by norm_num) ![false, true] hr0.le hr1.le s) := by
    have hfrac : (((boolCount (![false, true] : Fin 2 → Bool)).val : ℝ) / (2 : ℝ)) = 1 / 2 := by
      rw [hcount]
      norm_num
    have h0 : wfSelectedFreq (1 / 2) 0 = 1 / 2 := by
      unfold wfSelectedFreq
      simp
    have hps := wfSelectedFreq_mem_Icc (p := (1 / 2 : ℝ)) (by norm_num) (by norm_num) s
    have hps_pos : 0 < wfSelectedFreq (1 / 2) s := by
      unfold wfSelectedFreq
      have hexp : 0 < Real.exp s := Real.exp_pos s
      have hden : 0 < 1 - (1 / 2 : ℝ) + (1 / 2 : ℝ) * Real.exp s := by linarith
      positivity
    have hps_lt1 : wfSelectedFreq (1 / 2) s < 1 := by
      unfold wfSelectedFreq
      have hexp : 0 < Real.exp s := Real.exp_pos s
      have hden : 0 < 1 - (1 / 2 : ℝ) + (1 / 2 : ℝ) * Real.exp s := by linarith
      rw [div_lt_one hden]
      linarith
    have hpin := binary_pinsker (a := 1 / 2) (b := wfSelectedFreq (1 / 2) s)
      (by norm_num) (by norm_num) hps.1 hps.2 (fun h => by linarith) (fun h => by linarith)
    have hne : (1 / 2 : ℝ) - wfSelectedFreq (1 / 2) s ≠ 0 :=
      sub_ne_zero.mpr (Ne.symm (wfSelectedFreq_half_ne hs))
    have hsq : 0 < ((1 / 2 : ℝ) - wfSelectedFreq (1 / 2) s) ^ 2 := sq_pos_of_ne_zero hne
    have hbern :
        klDiv (mapLaw (wfParentLaw 2 (by norm_num) ![false, true] 0) ![false, true])
          (mapLaw (wfParentLaw 2 (by norm_num) ![false, true] s) ![false, true]) =
        (1 / 2) * Real.log ((1 / 2) / wfSelectedFreq (1 / 2) s) +
          (1 - 1 / 2) * Real.log ((1 - 1 / 2) / (1 - wfSelectedFreq (1 / 2) s)) := by
      rw [mapLaw_wfParentLaw_allele, mapLaw_wfParentLaw_allele]
      unfold klDiv bernoulliLaw
      rw [Fintype.sum_bool]
      have hfrac2 :
          (((boolCount (![false, true] : Fin 2 → Bool)).val : ℝ) / ((2 : ℕ) : ℝ)) = 1 / 2 := by
        simpa using hfrac
      simp only [↓reduceIte, Bool.false_eq_true]
      rw [hfrac2, h0]
    rw [pathLawB_kl_eq, wfParentLaw_kl_eq_bernoulli, hbern]
    norm_num at hpin ⊢
    nlinarith
  nlinarith

def childGametesB (step : GenStep 2 Bool) : Fin 2 → Bool × Bool :=
  fun i => (![false, true] (step.1 i),
    if step.2.2 i then ![false, true] (step.2.1 i) else ![false, true] (step.1 i))

def gameteCountObs (step : GenStep 2 Bool) : Bool × Bool → Fin 3 :=
  fun g =>
    ⟨(Finset.univ.filter (fun i : Fin 2 => childGametesB step i = g)).card,
      Nat.lt_succ_of_le (by
        simpa using Finset.card_filter_le (Finset.univ : Finset (Fin 2))
          (fun i => childGametesB step i = g))⟩

def singleGameteLawB {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (s : ℝ) : Law (Bool × Bool) :=
  mapLaw (wfSingleChildLawB 2 (by norm_num) ![false, true] hr0 hr1 s)
    (fun c => (![false, true] c.1, if c.2.2 then ![false, true] c.2.1 else ![false, true] c.1))

private lemma singleGameteLawB_mass {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (s : ℝ) :
    let p := wfSelectedFreq (1 / 2) s
    (singleGameteLawB hr0 hr1 s).mass (false, false) = (1 - p) * (1 - r * p) ∧
    (singleGameteLawB hr0 hr1 s).mass (false, true) = (1 - p) * (r * p) ∧
    (singleGameteLawB hr0 hr1 s).mass (true, false) = p * (r * (1 - p)) ∧
    (singleGameteLawB hr0 hr1 s).mass (true, true) = p * (1 - r + r * p) := by
  intro p
  have hcount : (boolCount (![false, true] : Fin 2 → Bool)).val = 1 := by decide
  have hW : wfWeight 2 (boolCount (![false, true] : Fin 2 → Bool)) s = 1 + Real.exp s := by
    unfold wfWeight
    rw [hcount]
    norm_num
  have hWpos : 0 < 1 + Real.exp s := by linarith [Real.exp_pos s]
  have hp_eq : p = Real.exp s / (1 + Real.exp s) := by
    dsimp [p, wfSelectedFreq]
    field_simp [hWpos.ne']
    ring
  have h1p_eq : 1 - p = 1 / (1 + Real.exp s) := by
    rw [hp_eq]
    field_simp [hWpos.ne']
    ring
  have hP0 : (wfParentLaw 2 (by norm_num) ![false, true] s).mass 0 = 1 - p := by
    dsimp [wfParentLaw]
    rw [hW, h1p_eq]
  have hP1 : (wfParentLaw 2 (by norm_num) ![false, true] s).mass 1 = p := by
    dsimp [wfParentLaw]
    rw [hW, hp_eq]
  have hunif : ∀ j : Fin 2, (wfUnifParentLaw 2 (by norm_num)).mass j = 1 / 2 := by
    intro j
    dsimp [wfUnifParentLaw]
  have hsum : ∀ g : Bool × Bool,
      (singleGameteLawB hr0 hr1 s).mass g =
        ∑ j₁ : Fin 2, ∑ j₂ : Fin 2, ∑ b : Bool,
          if ((![false, true] j₁, if b then ![false, true] j₂ else ![false, true] j₁) = g)
          then (wfParentLaw 2 (by norm_num) ![false, true] s).mass j₁ *
            ((bernoulliLaw r hr0 hr1).mass b *
              (if b then (wfParentLaw 2 (by norm_num) ![false, true] s).mass j₂
                else (wfUnifParentLaw 2 (by norm_num)).mass j₂)) else 0 := by
    intro g
    classical
    unfold singleGameteLawB mapLaw wfSingleChildLawB
    dsimp only
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro j₁ _
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro j₂ _
    apply Finset.sum_congr rfl
    intro b _
    split_ifs <;> rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hsum, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two,
      Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
    simp [bernoulliLaw, hP0, hunif]
    ring
  · rw [hsum, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two,
      Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
    simp [bernoulliLaw, hP0, hP1]
  · rw [hsum, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two,
      Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
    simp [bernoulliLaw, hP0, hP1]
  · rw [hsum, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two,
      Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
    simp [bernoulliLaw, hP1, hunif]
    ring

theorem wfOneGenLawB_gamete_kl_gt_path {r s : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hs : s ≠ 0) :
    klDiv (pathLawB 2 (by norm_num) ![false, true] hr0.le hr1.le 0)
        (pathLawB 2 (by norm_num) ![false, true] hr0.le hr1.le s) <
      klDiv (mapLaw (wfOneGenLawB 2 (by norm_num) ![false, true] hr0.le hr1.le 0) gameteCountObs)
        (mapLaw (wfOneGenLawB 2 (by norm_num) ![false, true] hr0.le hr1.le s) gameteCountObs) := by
  let hist : (Fin 2 → Bool × Bool) → (Bool × Bool → Fin 3) := fun f g =>
    ⟨(Finset.univ.filter (fun i : Fin 2 => f i = g)).card,
      Nat.lt_succ_of_le (by
        simpa using Finset.card_filter_le (Finset.univ : Finset (Fin 2)) (fun i => f i = g))⟩
  have hgam : ∀ u : ℝ,
      mapLaw (wfOneGenLawB 2 (by norm_num) ![false, true] hr0.le hr1.le u) childGametesB =
        iid (singleGameteLawB hr0.le hr1.le u) 2 := by
    intro u
    have hgen : mapLaw (wfOneGenLawB 2 (by norm_num) ![false, true] hr0.le hr1.le u)
        (genStepChildrenEquiv 2) =
        iid (wfSingleChildLawB 2 (by norm_num) ![false, true] hr0.le hr1.le u) 2 := by
      apply law_eq_of_mass_eq
      intro f
      rw [mapLaw_equiv_mass]
      rfl
    let gmap : Fin 2 × Fin 2 × Bool → Bool × Bool :=
      fun c => (![false, true] c.1, if c.2.2 then ![false, true] c.2.1 else ![false, true] c.1)
    have hcomp : mapLaw (wfOneGenLawB 2 (by norm_num) ![false, true] hr0.le hr1.le u)
        childGametesB =
        mapLaw (mapLaw (wfOneGenLawB 2 (by norm_num) ![false, true] hr0.le hr1.le u)
          (genStepChildrenEquiv 2)) (fun f i => gmap (f i)) := by
      rw [mapLaw_comp]
      rfl
    rw [hcomp, hgen, mapLaw_iid_comp _ 2 gmap]
    rfl
  have hobs_comp : ∀ u : ℝ,
      mapLaw (wfOneGenLawB 2 (by norm_num) ![false, true] hr0.le hr1.le u) gameteCountObs =
        mapLaw (iid (singleGameteLawB hr0.le hr1.le u) 2) hist := by
    intro u
    rw [← hgam u, mapLaw_comp]
    rfl
  set p : ℝ := wfSelectedFreq (1 / 2) s
  have hp_pos : 0 < p := by
    dsimp [p, wfSelectedFreq]
    have hexp : 0 < Real.exp s := Real.exp_pos s
    have hden : 0 < 1 - (1 / 2 : ℝ) + (1 / 2 : ℝ) * Real.exp s := by linarith
    positivity
  have hp_lt1 : p < 1 := by
    dsimp [p, wfSelectedFreq]
    have hexp : 0 < Real.exp s := Real.exp_pos s
    have hden : 0 < 1 - (1 / 2 : ℝ) + (1 / 2 : ℝ) * Real.exp s := by linarith
    rw [div_lt_one hden]
    linarith
  have h1p_pos : 0 < 1 - p := sub_pos.mpr hp_lt1
  have hqpos : ∀ g : Bool × Bool, 0 < (singleGameteLawB hr0.le hr1.le s).mass g := by
    have hm := singleGameteLawB_mass hr0.le hr1.le s
    dsimp only at hm
    rintro ⟨a, b⟩
    cases a <;> cases b
    · rw [hm.1]
      exact mul_pos h1p_pos (by nlinarith)
    · rw [hm.2.1]; positivity
    · rw [hm.2.2.1]; positivity
    · rw [hm.2.2.2]
      exact mul_pos hp_pos (by nlinarith)
  have hratio_hist : ∀ f : Fin 2 → Bool × Bool,
      (iid (singleGameteLawB hr0.le hr1.le 0) 2).mass f =
        (iid (singleGameteLawB hr0.le hr1.le s) 2).mass f *
          ∏ g : Bool × Bool,
            ((singleGameteLawB hr0.le hr1.le 0).mass g /
              (singleGameteLawB hr0.le hr1.le s).mass g) ^ (hist f g).val := by
    intro f
    have hprod_fib : ∀ u : ℝ, (iid (singleGameteLawB hr0.le hr1.le u) 2).mass f =
        ∏ g : Bool × Bool, ((singleGameteLawB hr0.le hr1.le u).mass g) ^ (hist f g).val := by
      intro u
      dsimp [iid, hist]
      rw [← Finset.prod_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin 2)))
        (t := (Finset.univ : Finset (Bool × Bool))) (g := f) (fun _ _ => Finset.mem_univ _)]
      apply Finset.prod_congr rfl
      intro g _
      calc
        ∏ i ∈ Finset.univ.filter (fun x : Fin 2 => f x = g),
            (singleGameteLawB hr0.le hr1.le u).mass (f i)
            = ∏ _i ∈ Finset.univ.filter (fun x : Fin 2 => f x = g),
                (singleGameteLawB hr0.le hr1.le u).mass g := by
              apply Finset.prod_congr rfl
              intro i hi
              rw [(Finset.mem_filter.mp hi).2]
        _ = ((singleGameteLawB hr0.le hr1.le u).mass g) ^
              (Finset.univ.filter (fun x : Fin 2 => f x = g)).card := by
              rw [Finset.prod_const]
    rw [hprod_fib 0, hprod_fib s, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro g _
    rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero _ (hqpos g).ne')]
  rw [hobs_comp 0, hobs_comp s, klDiv_mapLaw_eq_of_const_ratio _ _ hist
    (fun c => ∏ g : Bool × Bool,
      ((singleGameteLawB hr0.le hr1.le 0).mass g /
        (singleGameteLawB hr0.le hr1.le s).mass g) ^ (c g).val) hratio_hist]
  rw [klDiv_iid _ _ 2 (fun g hg => by linarith [hqpos g])]
  let marg : ℝ → Law Bool := fun u =>
    bernoulliLaw (wfSelectedFreq (1 / 2) u)
      (wfSelectedFreq_mem_Icc (by norm_num) (by norm_num) u).1
      (wfSelectedFreq_mem_Icc (by norm_num) (by norm_num) u).2
  let cond : ℝ → Bool → Law Bool := fun u focal =>
    if focal then
      bernoulliLaw (1 - r + r * wfSelectedFreq (1 / 2) u)
        (by
          have h := wfSelectedFreq_mem_Icc (p := 1 / 2) (by norm_num) (by norm_num) u
          nlinarith)
        (by
          have h := wfSelectedFreq_mem_Icc (p := 1 / 2) (by norm_num) (by norm_num) u
          nlinarith)
    else
      bernoulliLaw (r * wfSelectedFreq (1 / 2) u)
        (by
          have h := wfSelectedFreq_mem_Icc (p := 1 / 2) (by norm_num) (by norm_num) u
          nlinarith)
        (by
          have h := wfSelectedFreq_mem_Icc (p := 1 / 2) (by norm_num) (by norm_num) u
          nlinarith)
  have hjoint : ∀ u : ℝ, singleGameteLawB hr0.le hr1.le u = jointLaw (marg u) (cond u) := by
    intro u
    have hm := singleGameteLawB_mass hr0.le hr1.le u
    apply law_eq_of_mass_eq
    rintro ⟨a, b⟩
    cases a <;> cases b
    · rw [hm.1]; dsimp [jointLaw, marg, cond, bernoulliLaw]
    · rw [hm.2.1]; dsimp [jointLaw, marg, cond, bernoulliLaw]
    · rw [hm.2.2.1]; dsimp [jointLaw, marg, cond, bernoulliLaw]; ring
    · rw [hm.2.2.2]; dsimp [jointLaw, marg, cond, bernoulliLaw]
  have hACm : ∀ b : Bool, (marg s).mass b = 0 → (marg 0).mass b = 0 := by
    intro b hb
    cases b <;> dsimp [marg, bernoulliLaw] at hb <;> linarith
  have hACc : ∀ a b : Bool, (cond s a).mass b = 0 → (cond 0 a).mass b = 0 := by
    intro a b hab
    cases a <;> cases b <;> dsimp [cond, bernoulliLaw] at hab <;> nlinarith
  rw [hjoint 0, hjoint s, klDiv_jointLaw_chain _ _ _ _ hACm hACc]
  have hpath_eq : klDiv (pathLawB 2 (by norm_num) ![false, true] hr0.le hr1.le 0)
      (pathLawB 2 (by norm_num) ![false, true] hr0.le hr1.le s) =
      (2 : ℝ) * klDiv (marg 0) (marg s) := by
    have hcount : (boolCount (![false, true] : Fin 2 → Bool)).val = 1 := by decide
    have hfrac : (((boolCount (![false, true] : Fin 2 → Bool)).val : ℝ) / (2 : ℝ)) = 1 / 2 := by
      rw [hcount]
      norm_num
    rw [pathLawB_kl_eq, wfParentLaw_kl_eq_bernoulli, mapLaw_wfParentLaw_allele,
      mapLaw_wfParentLaw_allele]
    norm_num
    congr 1
    · apply law_eq_of_mass_eq
      intro b
      simp [marg, bernoulliLaw, hfrac]
    · apply law_eq_of_mass_eq
      intro b
      simp [marg, bernoulliLaw, hfrac]
  rw [hpath_eq]
  have h0_half : wfSelectedFreq (1 / 2) 0 = 1 / 2 := by
    unfold wfSelectedFreq
    simp
  have hcond_false_nonneg : 0 ≤ klDiv (cond 0 false) (cond s false) := by
    have hpin := binary_pinsker (a := r * (1 / 2)) (b := r * p)
      (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith)
      (fun h => by nlinarith) (fun h => by nlinarith)
    have hkl : klDiv (cond 0 false) (cond s false) =
        r * (1 / 2) * Real.log ((r * (1 / 2)) / (r * p)) +
          (1 - r * (1 / 2)) * Real.log ((1 - r * (1 / 2)) / (1 - r * p)) := by
      unfold klDiv cond bernoulliLaw
      rw [Fintype.sum_bool]
      simp only [Bool.false_eq_true, ↓reduceIte, h0_half, p]
    rw [hkl]
    nlinarith [sq_nonneg (r * (1 / 2) - r * p)]
  have hcond_true_pos : 0 < klDiv (cond 0 true) (cond s true) := by
    have hpin := binary_pinsker (a := 1 - r + r * (1 / 2)) (b := 1 - r + r * p)
      (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith)
      (fun h => by nlinarith) (fun h => by nlinarith)
    have hkl : klDiv (cond 0 true) (cond s true) =
        (1 - r + r * (1 / 2)) * Real.log ((1 - r + r * (1 / 2)) / (1 - r + r * p)) +
          (1 - (1 - r + r * (1 / 2))) *
            Real.log ((1 - (1 - r + r * (1 / 2))) / (1 - (1 - r + r * p))) := by
      unfold klDiv cond bernoulliLaw
      rw [Fintype.sum_bool]
      simp only [↓reduceIte, Bool.false_eq_true, h0_half, p]
    have hne : (1 - r + r * (1 / 2)) - (1 - r + r * p) ≠ 0 := by
      have hpne : p ≠ 1 / 2 := wfSelectedFreq_half_ne hs
      intro heq
      apply hpne
      have : r * (1 / 2 - p) = 0 := by linarith
      have h0' := (mul_eq_zero.mp this).resolve_left hr0.ne'
      linarith
    have hsq : 0 < ((1 - r + r * (1 / 2)) - (1 - r + r * p)) ^ 2 := sq_pos_of_ne_zero hne
    rw [hkl]
    nlinarith
  have hrej_pos : 0 < rejection (marg 0) (fun a => klDiv (cond 0 a) (cond s a)) := by
    unfold rejection marg bernoulliLaw
    rw [Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true, h0_half]
    nlinarith
  norm_num
  linarith

end WFLifeCycleBReversal

section UnconditionalWFThresholds

def wfBinomialKernel (N : ℕ) (hN : 0 < N) (s : ℝ) (k : Fin (N + 1)) : Law (Fin (N + 1)) :=
  binomialLaw N (wfSelectedFreq ((k.val : ℝ) / (N : ℝ)) s)
    (wfSelectedFreq_mem_Icc
      (div_nonneg (Nat.cast_nonneg _) (by exact_mod_cast hN.le))
      (div_le_one_of_le₀ (by exact_mod_cast Nat.le_of_lt_succ k.isLt)
        (by exact_mod_cast hN.le)) s).1
    (wfSelectedFreq_mem_Icc
      (div_nonneg (Nat.cast_nonneg _) (by exact_mod_cast hN.le))
      (div_le_one_of_le₀ (by exact_mod_cast Nat.le_of_lt_succ k.isLt)
        (by exact_mod_cast hN.le)) s).2

private lemma wfStepLawA_pushforward_count (N : ℕ) (hN : 0 < N) {Pat : Type*} [Fintype Pat]
    (recombLaw : Law Pat) (a : Fin N → Bool) (s : ℝ) :
    mapLaw (wfStepLawA N hN recombLaw a s) (fun step => boolCount (fun i => a (step.1 i))) =
      wfBinomialKernel N hN s (boolCount a) := by
  have hstep1 : mapLaw (wfStepLawA N hN recombLaw a s) (fun step => step.1) =
      iid (wfParentLaw N hN a s) N := by
    classical
    apply law_eq_of_mass_eq
    intro π₁
    unfold mapLaw wfStepLawA
    dsimp only
    rw [Fintype.sum_prod_type]
    have hfac : ∀ (p₁ : Fin N → Fin N) (p₂ : (Fin N → Fin N) × (Fin N → Pat)),
        (∏ i : Fin N,
          ((if a (p₁ i) then Real.exp s else 1) / wfWeight N (boolCount a) s) *
            (1 / (N : ℝ)) * recombLaw.mass (p₂.2 i)) =
          (iid (wfParentLaw N hN a s) N).mass p₁ *
            ((iid (wfUnifParentLaw N hN) N).mass p₂.1 * (iid recombLaw N).mass p₂.2) := by
      intro p₁ p₂
      dsimp [iid, wfParentLaw, wfUnifParentLaw]
      simp only [Finset.prod_mul_distrib, mul_assoc]
    have hinner : ∀ p₁ : Fin N → Fin N,
        (∑ p₂ : (Fin N → Fin N) × (Fin N → Pat),
          if p₁ = π₁ then
            ∏ i : Fin N,
              ((if a (p₁ i) then Real.exp s else 1) / wfWeight N (boolCount a) s) *
                (1 / (N : ℝ)) * recombLaw.mass (p₂.2 i)
          else 0) =
          if p₁ = π₁ then (iid (wfParentLaw N hN a s) N).mass p₁ else 0 := by
      intro p₁
      by_cases hp : p₁ = π₁
      · simp only [ite_eq_left hp, hfac, ← Finset.mul_sum, Fintype.sum_prod_type,
          (iid recombLaw N).total, mul_one, (iid (wfUnifParentLaw N hN) N).total]
      · simp [hp]
    simp_rw [hinner]
    simp
  have hcomp : mapLaw (wfStepLawA N hN recombLaw a s)
      (fun step => boolCount (fun i => a (step.1 i))) =
      mapLaw (mapLaw (mapLaw (wfStepLawA N hN recombLaw a s) (fun step => step.1))
        (fun π₁ i => a (π₁ i))) boolCount := by
    rw [mapLaw_comp, mapLaw_comp]
    rfl
  rw [hcomp, hstep1, mapLaw_iid_comp, mapLaw_wfParentLaw_allele, mapLaw_iid_bernoulli_boolCount]
  rfl

theorem pathLawA_eq_wfMarkovPathLaw (N T : ℕ) (hN : 0 < N) {Pat : Type*} [Fintype Pat]
    (initLaw : Law (Fin N → Bool)) (recombLaw : Law Pat) (s : ℝ) :
    pathLawA N T hN initLaw recombLaw s =
      wfMarkovPathLaw (mapLaw initLaw boolCount) (wfBinomialKernel N hN s) T := by
  induction T with
  | zero =>
    classical
    apply law_eq_of_mass_eq
    intro path
    unfold pathLawA mapLaw wfHistoryLawA wfMarkovPathLaw
    dsimp only
    rw [Fintype.sum_prod_type]
    have hinner : ∀ a₀ : Fin N → Bool,
        (∑ steps : Fin 0 → GenStep N Pat,
          if countPath (a₀, steps) = path then initLaw.mass a₀ * 1 else 0) =
          if boolCount a₀ = path 0 then initLaw.mass a₀ else 0 := by
      intro a₀
      have huniq : ∀ steps : Fin 0 → GenStep N Pat,
          (countPath (a₀, steps) = path) ↔ (boolCount a₀ = path 0) := by
        intro steps
        constructor
        · intro h
          exact congrFun h 0
        · intro h
          funext t
          fin_cases t
          exact h
      simp [huniq]
    have hsum_eq :
        (∑ a₀ : Fin N → Bool,
          ∑ steps : Fin 0 → GenStep N Pat,
            if countPath (a₀, steps) = path then initLaw.mass a₀ * 1 else 0) =
          ∑ a₀ : Fin N → Bool, if boolCount a₀ = path 0 then initLaw.mass a₀ else 0 := by
      apply Finset.sum_congr rfl
      intro a₀ _
      convert hinner a₀ using 1
    simp only [Fin.prod_univ_zero, mul_one] at hsum_eq ⊢
    rw [hsum_eq]
    apply Finset.sum_congr rfl
    intro a₀ _
    split_ifs <;> rfl
  | succ T ih =>
    classical
    apply law_eq_of_mass_eq
    intro path
    set pre : Fin (T + 1) → Fin (N + 1) := fun t => path t.castSucc
    set last : Fin (N + 1) := path (Fin.last (T + 1))
    have hpath_snoc : path = Fin.snoc pre last :=
      ((piFinSnocEquiv (T + 1) (Fin (N + 1))).left_inv path).symm
    let e : WFHistory N (T + 1) Pat ≃ WFHistory N T Pat × GenStep N Pat :=
      { toFun := fun h => ((h.1, (piFinSnocEquiv T (GenStep N Pat) h.2).1),
          (piFinSnocEquiv T (GenStep N Pat) h.2).2)
        invFun := fun p => (p.1.1, Fin.snoc p.1.2 p.2)
        left_inv := fun h => by
          rcases h with ⟨a₀, steps⟩
          exact Prod.ext rfl ((piFinSnocEquiv T (GenStep N Pat)).left_inv steps)
        right_inv := fun p => by
          rcases p with ⟨⟨a₀, steps⟩, l⟩
          simp [piFinSnocEquiv] }
    have hlhs : (pathLawA N (T + 1) hN initLaw recombLaw s).mass path =
        ∑ hpre : WFHistory N T Pat, ∑ l : GenStep N Pat,
          if countPath hpre = pre ∧
              boolCount (fun i => focalAlleles hpre (Fin.last T) (l.1 i)) = last then
            (wfHistoryLawA N T hN initLaw recombLaw s).mass hpre *
              (wfStepLawA N hN recombLaw (focalAlleles hpre (Fin.last T)) s).mass l
          else 0 := by
      unfold pathLawA mapLaw
      dsimp only
      rw [Fintype.sum_equiv e _ (fun p =>
        if countPath p.1 = pre ∧
            boolCount (fun i => focalAlleles p.1 (Fin.last T) (p.2.1 i)) = last then
          (wfHistoryLawA N T hN initLaw recombLaw s).mass p.1 *
            (wfStepLawA N hN recombLaw (focalAlleles p.1 (Fin.last T)) s).mass p.2
        else 0)]
      · rw [Fintype.sum_prod_type]
      · intro h
        rcases h with ⟨a₀, steps⟩
        have hsnoc : steps = Fin.snoc (fun t : Fin T => steps t.castSucc) (steps (Fin.last T)) :=
          ((piFinSnocEquiv T (GenStep N Pat)).left_inv steps).symm
        have hmass : (wfHistoryLawA N (T + 1) hN initLaw recombLaw s).mass (a₀, steps) =
            (wfHistoryLawA N T hN initLaw recombLaw s).mass
              (a₀, fun t : Fin T => steps t.castSucc) *
              (wfStepLawA N hN recombLaw
                (focalAlleles (a₀, fun t : Fin T => steps t.castSucc) (Fin.last T)) s).mass
                (steps (Fin.last T)) := by
          dsimp only [wfHistoryLawA]
          rw [Fin.prod_univ_castSucc, mul_assoc]
          congr 1
          congr 1
          · apply Finset.prod_congr rfl
            intro t _
            have hf : focalAlleles (a₀, steps) t.castSucc.castSucc =
                focalAlleles (a₀, fun u : Fin T => steps u.castSucc) t.castSucc := by
              conv_lhs => rw [hsnoc]
              exact focalAlleles_snoc_castSucc a₀ _ _ t.castSucc
            rw [hf]
          · have hf : focalAlleles (a₀, steps) (Fin.last T).castSucc =
                focalAlleles (a₀, fun u : Fin T => steps u.castSucc) (Fin.last T) := by
              conv_lhs => rw [hsnoc]
              exact focalAlleles_snoc_castSucc a₀ _ _ (Fin.last T)
            rw [hf]
        have hcp : countPath (a₀, steps) =
            Fin.snoc (countPath (a₀, fun t : Fin T => steps t.castSucc))
              (boolCount (fun i =>
                focalAlleles (a₀, fun t : Fin T => steps t.castSucc) (Fin.last T)
                  ((steps (Fin.last T)).1 i))) := by
          funext t
          refine Fin.lastCases ?_ (fun j => ?_) t
          · rw [Fin.snoc_last]
            dsimp only [countPath]
            have hlast_eq : (Fin.last (T + 1)) = (Fin.last T).succ := (Fin.succ_last T).symm
            rw [hlast_eq, focalAlleles_succ]
            have hf : focalAlleles (a₀, steps) (Fin.last T).castSucc =
                focalAlleles (a₀, fun u : Fin T => steps u.castSucc) (Fin.last T) := by
              conv_lhs => rw [hsnoc]
              exact focalAlleles_snoc_castSucc a₀ _ _ (Fin.last T)
            rw [hf]
          · rw [Fin.snoc_castSucc]
            dsimp only [countPath]
            have hf : focalAlleles (a₀, steps) j.castSucc =
                focalAlleles (a₀, fun u : Fin T => steps u.castSucc) j := by
              conv_lhs => rw [hsnoc]
              exact focalAlleles_snoc_castSucc a₀ _ _ j
            rw [hf]
        have hcond : (countPath (a₀, steps) = path) ↔
            (countPath (a₀, fun t : Fin T => steps t.castSucc) = pre ∧
              boolCount (fun i =>
                focalAlleles (a₀, fun t : Fin T => steps t.castSucc) (Fin.last T)
                  ((steps (Fin.last T)).1 i)) = last) := by
          rw [hcp, hpath_snoc]
          constructor
          · intro heq
            have hpair := congrArg (piFinSnocEquiv (T + 1) (Fin (N + 1))) heq
            simp only [piFinSnocEquiv, Equiv.coe_fn_mk, Fin.snoc_castSucc, Fin.snoc_last,
              Prod.mk.injEq] at hpair
            exact hpair
          · rintro ⟨h1, h2⟩
            rw [h1, h2]
        have he1 : (e (a₀, steps)).1 = (a₀, fun t : Fin T => steps t.castSucc) := rfl
        have he2 : (e (a₀, steps)).2 = steps (Fin.last T) := rfl
        rw [he1, he2, hmass]
        by_cases hc : countPath (a₀, steps) = path
        · rw [ite_eq_left hc, ite_eq_left (hcond.mp hc)]
        · rw [ite_eq_right hc, ite_eq_right (mt hcond.mpr hc)]
    rw [hlhs]
    have hinner : ∀ hpre : WFHistory N T Pat,
        (∑ l : GenStep N Pat,
          if countPath hpre = pre ∧
              boolCount (fun i => focalAlleles hpre (Fin.last T) (l.1 i)) = last then
            (wfHistoryLawA N T hN initLaw recombLaw s).mass hpre *
              (wfStepLawA N hN recombLaw (focalAlleles hpre (Fin.last T)) s).mass l
          else 0) =
          (if countPath hpre = pre then (wfHistoryLawA N T hN initLaw recombLaw s).mass hpre
            else 0) * (wfBinomialKernel N hN s (pre (Fin.last T))).mass last := by
      intro hpre
      by_cases hpre_eq : countPath hpre = pre
      · rw [ite_eq_left hpre_eq]
        have hpull : (∑ l : GenStep N Pat,
            if countPath hpre = pre ∧
                boolCount (fun i => focalAlleles hpre (Fin.last T) (l.1 i)) = last then
              (wfHistoryLawA N T hN initLaw recombLaw s).mass hpre *
                (wfStepLawA N hN recombLaw (focalAlleles hpre (Fin.last T)) s).mass l
            else 0) =
            (wfHistoryLawA N T hN initLaw recombLaw s).mass hpre *
              (mapLaw (wfStepLawA N hN recombLaw (focalAlleles hpre (Fin.last T)) s)
                (fun l => boolCount (fun i => focalAlleles hpre (Fin.last T) (l.1 i)))).mass
                  last := by
          unfold mapLaw
          dsimp only
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro l _
          by_cases hl : boolCount (fun i => focalAlleles hpre (Fin.last T) (l.1 i)) = last
          · simp [hpre_eq, hl]
          · simp [hpre_eq, hl]
        rw [hpull, wfStepLawA_pushforward_count]
        have hlast_cnt : boolCount (focalAlleles hpre (Fin.last T)) = pre (Fin.last T) :=
          congrFun hpre_eq (Fin.last T)
        rw [hlast_cnt]
      · simp [hpre_eq]
    simp_rw [hinner]
    rw [← Finset.sum_mul]
    have hpre_mass : (∑ hpre : WFHistory N T Pat,
        if countPath hpre = pre then (wfHistoryLawA N T hN initLaw recombLaw s).mass hpre else 0) =
        (wfMarkovPathLaw (mapLaw initLaw boolCount) (wfBinomialKernel N hN s) T).mass pre := by
      rw [← ih]
      unfold pathLawA mapLaw
      dsimp only
      apply Finset.sum_congr rfl
      intro hpre _
      split_ifs <;> rfl
    rw [hpre_mass]
    dsimp [wfMarkovPathLaw]
    rw [Fin.prod_univ_castSucc, mul_assoc]
    simp [pre, last, Fin.succ_last]

theorem binomial_het_decay {N : ℕ} (hN : 1 ≤ N) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    rejection (binomialLaw N p hp0 hp1)
      (fun j => ((j.val : ℝ) / (N : ℝ)) * (1 - (j.val : ℝ) / (N : ℝ))) =
      (1 - 1 / (N : ℝ)) * (p * (1 - p)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  rw [← mapLaw_iid_bernoulli_boolCount N hp0 hp1, rejection_mapLaw]
  let ind : Bool → ℝ := fun b => if b then 1 else 0
  have hcnt : ∀ a : Fin N → Bool, ((boolCount a).val : ℝ) = ∑ i : Fin N, ind (a i) := by
    intro a
    dsimp [boolCount, ind]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hdecomp : ∀ a : Fin N → Bool,
      (((boolCount a).val : ℝ) / (N : ℝ)) * (1 - ((boolCount a).val : ℝ) / (N : ℝ)) =
        (1 / (N : ℝ)) * (∑ i : Fin N, ind (a i)) -
          (1 / (N : ℝ) ^ 2) * (∑ i : Fin N, ∑ j : Fin N, ind (a i) * ind (a j)) := by
    intro a
    rw [hcnt a]
    have hsq : (∑ i : Fin N, ind (a i)) * (∑ j : Fin N, ind (a j)) =
        ∑ i : Fin N, ∑ j : Fin N, ind (a i) * ind (a j) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
    rw [← hsq]
    field_simp [hNpos.ne']
  have hEind : rejection (bernoulliLaw p hp0 hp1) ind = p := by
    unfold rejection bernoulliLaw ind
    rw [Fintype.sum_bool]
    simp
  have hE1 : rejection (iid (bernoulliLaw p hp0 hp1) N) (fun a => ∑ i : Fin N, ind (a i)) =
      (N : ℝ) * p := by
    unfold rejection
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hcoord : ∀ i : Fin N,
        ∑ a : Fin N → Bool, (iid (bernoulliLaw p hp0 hp1) N).mass a * ind (a i) = p := by
      intro i
      change rejection (iid (bernoulliLaw p hp0 hp1) N) (fun a => ind (a i)) = p
      rw [expectation_coordinate, hEind]
    simp_rw [hcoord]
    simp
  have hE2 : rejection (iid (bernoulliLaw p hp0 hp1) N)
      (fun a => ∑ i : Fin N, ∑ j : Fin N, ind (a i) * ind (a j)) =
      (N : ℝ) * p + (N : ℝ) * ((N : ℝ) - 1) * p ^ 2 := by
    unfold rejection
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hinner : ∀ i : Fin N,
        ∑ a : Fin N → Bool,
            ∑ j : Fin N, (iid (bernoulliLaw p hp0 hp1) N).mass a * (ind (a i) * ind (a j)) =
          p + ((N : ℝ) - 1) * p ^ 2 := by
      intro i
      rw [Finset.sum_comm]
      have hterm : ∀ j : Fin N,
          ∑ a : Fin N → Bool, (iid (bernoulliLaw p hp0 hp1) N).mass a * (ind (a i) * ind (a j)) =
            if j = i then p else p ^ 2 := by
        intro j
        by_cases hji : j = i
        · subst hji
          rw [ite_eq_left rfl]
          have hsq : ∀ a : Fin N → Bool, ind (a j) * ind (a j) = ind (a j) := by
            intro a
            cases a j <;> simp [ind]
          simp_rw [hsq]
          change rejection (iid (bernoulliLaw p hp0 hp1) N) (fun a => ind (a j)) = p
          rw [expectation_coordinate, hEind]
        · rw [ite_eq_right hji]
          change rejection (iid (bernoulliLaw p hp0 hp1) N) (fun a => ind (a i) * ind (a j)) = p ^ 2
          rw [expectation_two_coordinates _ _ ind ind i j (Ne.symm hji), hEind, sq]
      simp_rw [hterm]
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const]
      have hfilt1 : Finset.univ.filter (fun j : Fin N => j = i) = {i} := by
        ext j
        simp
      have hcard1 : (Finset.univ.filter (fun j : Fin N => j = i)).card = 1 := by
        rw [hfilt1]
        simp
      have hcard2 : (Finset.univ.filter (fun j : Fin N => ¬ j = i)).card = N - 1 := by
        have hadd := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin N)))
          (p := fun j : Fin N => j = i)
        rw [Finset.card_fin, hcard1] at hadd
        omega
      rw [hcard1, hcard2, one_nsmul, nsmul_eq_mul, Nat.cast_sub hN, Nat.cast_one]
    simp_rw [hinner]
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    ring
  have hlin : rejection (iid (bernoulliLaw p hp0 hp1) N)
      (fun a => (((boolCount a).val : ℝ) / (N : ℝ)) * (1 - ((boolCount a).val : ℝ) / (N : ℝ))) =
      (1 / (N : ℝ)) * rejection (iid (bernoulliLaw p hp0 hp1) N)
        (fun a => ∑ i : Fin N, ind (a i)) -
      (1 / (N : ℝ) ^ 2) * rejection (iid (bernoulliLaw p hp0 hp1) N)
        (fun a => ∑ i : Fin N, ∑ j : Fin N, ind (a i) * ind (a j)) := by
    unfold rejection
    simp_rw [hdecomp, mul_sub, Finset.sum_sub_distrib, ← mul_assoc, mul_comm _ (1 / (N : ℝ)),
      mul_comm _ (1 / (N : ℝ) ^ 2), mul_assoc, ← Finset.mul_sum]
  rw [hlin, hE1, hE2]
  field_simp [hNpos.ne']
  ring

theorem neutral_wf_het_decay {N : ℕ} (hN : 1 ≤ N) (k : Fin (N + 1)) :
    rejection (wfBinomialKernel N (Nat.lt_of_lt_of_le Nat.zero_lt_one hN) 0 k)
      (fun j => ((j.val : ℝ) / (N : ℝ)) * (1 - (j.val : ℝ) / (N : ℝ))) =
      (1 - 1 / (N : ℝ)) * (((k.val : ℝ) / (N : ℝ)) * (1 - (k.val : ℝ) / (N : ℝ))) := by
  have h0 : wfSelectedFreq ((k.val : ℝ) / (N : ℝ)) 0 = (k.val : ℝ) / (N : ℝ) := by
    unfold wfSelectedFreq
    simp
  have h := binomial_het_decay hN
    (wfSelectedFreq_mem_Icc (p := (k.val : ℝ) / (N : ℝ))
      (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (div_le_one_of_le₀ (by exact_mod_cast Nat.le_of_lt_succ k.isLt) (Nat.cast_nonneg _)) 0).1
    (wfSelectedFreq_mem_Icc (p := (k.val : ℝ) / (N : ℝ))
      (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (div_le_one_of_le₀ (by exact_mod_cast Nat.le_of_lt_succ k.isLt) (Nat.cast_nonneg _)) 0).2
  simpa [wfBinomialKernel, h0] using h

theorem neutral_wf_het_decay_iter {N : ℕ} (hN : 1 ≤ N)
    (μ₀ : Law (Fin (N + 1))) (t : ℕ) :
    rejection (markovStateLaw μ₀ (wfBinomialKernel N (Nat.lt_of_lt_of_le Nat.zero_lt_one hN) 0) t)
      (fun j => ((j.val : ℝ) / (N : ℝ)) * (1 - (j.val : ℝ) / (N : ℝ))) =
      (1 - 1 / (N : ℝ)) ^ t *
        rejection μ₀ (fun j => ((j.val : ℝ) / (N : ℝ)) * (1 - (j.val : ℝ) / (N : ℝ))) := by
  induction t with
  | zero =>
    simp [markovStateLaw]
  | succ t ih =>
    rw [markovStateLaw, rejection_kernelPushforward]
    simp_rw [neutral_wf_het_decay hN]
    have hpull :
        rejection
          (markovStateLaw μ₀ (wfBinomialKernel N (Nat.lt_of_lt_of_le Nat.zero_lt_one hN) 0) t)
          (fun x => (1 - 1 / (N : ℝ)) *
            (((x.val : ℝ) / (N : ℝ)) * (1 - (x.val : ℝ) / (N : ℝ)))) =
        (1 - 1 / (N : ℝ)) *
          rejection
            (markovStateLaw μ₀ (wfBinomialKernel N (Nat.lt_of_lt_of_le Nat.zero_lt_one hN) 0) t)
            (fun x => ((x.val : ℝ) / (N : ℝ)) * (1 - (x.val : ℝ) / (N : ℝ))) := by
      unfold rejection
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      ring
    rw [hpull, ih, pow_succ]
    ring

private lemma wfBinomialKernel_kl_le {N : ℕ} (hN : 0 < N) (k : Fin (N + 1)) (s : ℝ) :
    klDiv (wfBinomialKernel N hN 0 k) (wfBinomialKernel N hN s k) ≤
      (1 / 2) * (N : ℝ) * (((k.val : ℝ) / (N : ℝ)) * (1 - (k.val : ℝ) / (N : ℝ))) *
        s ^ 2 * Real.exp |s| := by
  set p : ℝ := (k.val : ℝ) / (N : ℝ)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hp0 : 0 ≤ p := div_nonneg (Nat.cast_nonneg _) hNpos.le
  have hp1 : p ≤ 1 := div_le_one_of_le₀
    (by exact_mod_cast Nat.le_of_lt_succ k.isLt) hNpos.le
  have h0_eq : wfSelectedFreq p 0 = p := by
    unfold wfSelectedFreq
    simp
  rcases hp0.eq_or_lt with hp_eq0 | hp_pos
  · have hwf0 : wfSelectedFreq p s = 0 := by
      unfold wfSelectedFreq
      rw [← hp_eq0]
      simp
    have hkl0 : klDiv (wfBinomialKernel N hN 0 k) (wfBinomialKernel N hN s k) = 0 := by
      have heq : wfBinomialKernel N hN 0 k = wfBinomialKernel N hN s k := by
        apply law_eq_of_mass_eq
        intro j
        dsimp [wfBinomialKernel, binomialLaw]
        rw [h0_eq, ← hp_eq0, hwf0]
      rw [heq, klDiv_self]
    rw [hkl0, ← hp_eq0]
    simp
  · rcases hp1.eq_or_lt with hp_eq1 | hp_lt1
    · have hwf1 : wfSelectedFreq p s = 1 := by
        unfold wfSelectedFreq
        rw [hp_eq1]
        have hexp : Real.exp s ≠ 0 := (Real.exp_pos s).ne'
        field_simp [hexp]
        ring
      have hkl0 : klDiv (wfBinomialKernel N hN 0 k) (wfBinomialKernel N hN s k) = 0 := by
        have heq : wfBinomialKernel N hN 0 k = wfBinomialKernel N hN s k := by
          apply law_eq_of_mass_eq
          intro j
          dsimp [wfBinomialKernel, binomialLaw]
          rw [h0_eq, hp_eq1, hwf1]
        rw [heq, klDiv_self]
      rw [hkl0, hp_eq1]
      simp
    · have hps_pos : 0 < wfSelectedFreq p s := by
        unfold wfSelectedFreq
        have hexp : 0 < Real.exp s := Real.exp_pos s
        have hden : 0 < 1 - p + p * Real.exp s := by
          linarith [mul_pos hp_pos hexp, sub_pos.mpr hp_lt1]
        positivity
      have hps_lt1 : wfSelectedFreq p s < 1 := by
        unfold wfSelectedFreq
        have hexp : 0 < Real.exp s := Real.exp_pos s
        have hden : 0 < 1 - p + p * Real.exp s := by
          linarith [mul_pos hp_pos hexp, sub_pos.mpr hp_lt1]
        rw [div_lt_one hden]
        linarith
      rw [wfBinomialKernel, wfBinomialKernel, klDiv_binomial N _ _ _ _
        (fun h => by linarith) (fun h => by linarith)]
      rw [h0_eq]
      have hbern := bernoulli_kl_wfSelected_le ⟨hp_pos, hp_lt1⟩ s
      have hmul := mul_le_mul_of_nonneg_left hbern hNpos.le
      linarith

private lemma wfBinomialKernel_absCont {N : ℕ} (hN : 0 < N) (s : ℝ)
    (k j : Fin (N + 1)) :
    (wfBinomialKernel N hN s k).mass j = 0 → (wfBinomialKernel N hN 0 k).mass j = 0 := by
  set p : ℝ := (k.val : ℝ) / (N : ℝ)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hp0 : 0 ≤ p := div_nonneg (Nat.cast_nonneg _) hNpos.le
  have hp1 : p ≤ 1 := div_le_one_of_le₀
    (by exact_mod_cast Nat.le_of_lt_succ k.isLt) hNpos.le
  have h0_eq : wfSelectedFreq p 0 = p := by
    unfold wfSelectedFreq
    simp
  intro hj
  dsimp [wfBinomialKernel, binomialLaw] at hj ⊢
  rw [h0_eq]
  rcases hp0.eq_or_lt with hp_eq0 | hp_pos
  · have hwf0 : wfSelectedFreq p s = 0 := by
      unfold wfSelectedFreq
      rw [← hp_eq0]
      simp
    rw [hwf0] at hj
    rwa [← hp_eq0]
  · rcases hp1.eq_or_lt with hp_eq1 | hp_lt1
    · have hwf1 : wfSelectedFreq p s = 1 := by
        unfold wfSelectedFreq
        rw [hp_eq1]
        have hexp : Real.exp s ≠ 0 := (Real.exp_pos s).ne'
        field_simp [hexp]
        ring
      rw [hwf1] at hj
      rwa [hp_eq1]
    · exfalso
      have hps_pos : 0 < wfSelectedFreq p s := by
        unfold wfSelectedFreq
        have hexp : 0 < Real.exp s := Real.exp_pos s
        have hden : 0 < 1 - p + p * Real.exp s := by
          linarith [mul_pos hp_pos hexp, sub_pos.mpr hp_lt1]
        positivity
      have hps_lt1 : wfSelectedFreq p s < 1 := by
        unfold wfSelectedFreq
        have hexp : 0 < Real.exp s := Real.exp_pos s
        have hden : 0 < 1 - p + p * Real.exp s := by
          linarith [mul_pos hp_pos hexp, sub_pos.mpr hp_lt1]
        rw [div_lt_one hden]
        linarith
      have hch : 0 < (N.choose j.val : ℝ) := by
        exact_mod_cast Nat.choose_pos (Nat.le_of_lt_succ j.isLt)
      have h1 : 0 < 1 - wfSelectedFreq p s := sub_pos.mpr hps_lt1
      have hpos : 0 < (N.choose j.val : ℝ) * (wfSelectedFreq p s) ^ j.val *
          (1 - wfSelectedFreq p s) ^ (N - j.val) := by positivity
      linarith

theorem wf_path_kl_le_unconditional (L N T : ℕ) (hN : 1 ≤ N) {Pat : Type*} [Fintype Pat]
    (k₀ : Fin (N + 1)) (initLaw : Law (Fin N → Bool))
    (hinit : ∀ a : Fin N → Bool, initLaw.mass a ≠ 0 → boolCount a = k₀)
    (recombLaw : Law Pat) (s : ℝ) :
    let hNpos := Nat.lt_of_lt_of_le Nat.zero_lt_one hN
    let p₀ : ℝ := (k₀.val : ℝ) / (N : ℝ)
    klDiv (iid (pathLawA N T hNpos initLaw recombLaw 0) L)
        (iid (pathLawA N T hNpos initLaw recombLaw s) L) ≤
      (1 / 2) * (L : ℝ) * (N : ℝ) * min (T : ℝ) (N : ℝ) *
        p₀ * (1 - p₀) * s ^ 2 * Real.exp |s| := by
  intro hNpos p₀
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hAC : ∀ path, (pathLawA N T hNpos initLaw recombLaw s).mass path = 0 →
      (pathLawA N T hNpos initLaw recombLaw 0).mass path = 0 :=
    fun path h => (pathLawA_absCont N T hNpos initLaw recombLaw s path).mp h
  rw [klDiv_iid _ _ L hAC, pathLawA_eq_wfMarkovPathLaw, pathLawA_eq_wfMarkovPathLaw,
    klDiv_markovChain _ _ _ (wfBinomialKernel_absCont hNpos s) T]
  have hinit_het :
      rejection (mapLaw initLaw boolCount)
        (fun j => ((j.val : ℝ) / (N : ℝ)) * (1 - (j.val : ℝ) / (N : ℝ))) =
        p₀ * (1 - p₀) := by
    rw [rejection_mapLaw]
    unfold rejection
    have hpt : ∀ a : Fin N → Bool,
        initLaw.mass a * (((boolCount a).val : ℝ) / (N : ℝ) *
            (1 - ((boolCount a).val : ℝ) / (N : ℝ))) =
          initLaw.mass a * (p₀ * (1 - p₀)) := by
      intro a
      by_cases ha : initLaw.mass a = 0
      · simp [ha]
      · rw [hinit a ha]
    simp_rw [hpt]
    rw [← Finset.sum_mul, initLaw.total, one_mul]
  have hstep_le : ∀ t : Fin T,
      rejection
        (markovMarginal (mapLaw initLaw boolCount) (wfBinomialKernel N hNpos 0) T t.castSucc)
        (fun k => klDiv (wfBinomialKernel N hNpos 0 k) (wfBinomialKernel N hNpos s k)) ≤
        ((1 / 2) * (N : ℝ) * s ^ 2 * Real.exp |s|) *
          ((1 - 1 / (N : ℝ)) ^ t.val * (p₀ * (1 - p₀))) := by
    intro t
    rw [markovMarginal_eq_markovStateLaw]
    have h1 :
        rejection (markovStateLaw (mapLaw initLaw boolCount) (wfBinomialKernel N hNpos 0) t.val)
          (fun k => klDiv (wfBinomialKernel N hNpos 0 k) (wfBinomialKernel N hNpos s k)) ≤
        rejection (markovStateLaw (mapLaw initLaw boolCount) (wfBinomialKernel N hNpos 0) t.val)
          (fun k => ((1 / 2) * (N : ℝ) * s ^ 2 * Real.exp |s|) *
            (((k.val : ℝ) / (N : ℝ)) * (1 - (k.val : ℝ) / (N : ℝ)))) := by
      unfold rejection
      apply Finset.sum_le_sum
      intro k _
      apply mul_le_mul_of_nonneg_left _ ((markovStateLaw _ _ _).nonneg k)
      have hkl := wfBinomialKernel_kl_le hNpos k s
      linarith
    have h2 :
        rejection (markovStateLaw (mapLaw initLaw boolCount) (wfBinomialKernel N hNpos 0) t.val)
          (fun k => ((1 / 2) * (N : ℝ) * s ^ 2 * Real.exp |s|) *
            (((k.val : ℝ) / (N : ℝ)) * (1 - (k.val : ℝ) / (N : ℝ)))) =
        ((1 / 2) * (N : ℝ) * s ^ 2 * Real.exp |s|) *
          rejection (markovStateLaw (mapLaw initLaw boolCount) (wfBinomialKernel N hNpos 0) t.val)
            (fun k => ((k.val : ℝ) / (N : ℝ)) * (1 - (k.val : ℝ) / (N : ℝ))) := by
      unfold rejection
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      ring
    rw [h2, neutral_wf_het_decay_iter hN, hinit_het] at h1
    exact h1
  have hsingle :
      ∑ t : Fin T,
        rejection
          (markovMarginal (mapLaw initLaw boolCount) (wfBinomialKernel N hNpos 0) T t.castSucc)
          (fun k => klDiv (wfBinomialKernel N hNpos 0 k) (wfBinomialKernel N hNpos s k)) ≤
        (1 / 2) * (N : ℝ) * min (T : ℝ) (N : ℝ) * p₀ * (1 - p₀) * s ^ 2 * Real.exp |s| := by
    have hsum_le := Finset.sum_le_sum fun t (_ : t ∈ Finset.univ) => hstep_le t
    rw [← Finset.mul_sum, ← Finset.sum_mul,
      Fin.sum_univ_eq_sum_range (fun t => (1 - 1 / (N : ℝ)) ^ t)] at hsum_le
    have hgeom := neutral_het_decay_sum_le hN1 T
    have hp0_nonneg : 0 ≤ p₀ := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hp1_nonneg : 0 ≤ 1 - p₀ :=
      sub_nonneg.mpr (div_le_one_of_le₀ (by exact_mod_cast Nat.le_of_lt_succ k₀.isLt)
        (Nat.cast_nonneg _))
    have hcoeff_nonneg : 0 ≤ (1 / 2) * (N : ℝ) * s ^ 2 * Real.exp |s| := by positivity
    have hhet_nonneg : 0 ≤ p₀ * (1 - p₀) := mul_nonneg hp0_nonneg hp1_nonneg
    have hbound : ((1 / 2) * (N : ℝ) * s ^ 2 * Real.exp |s|) *
        ((∑ t ∈ Finset.range T, (1 - 1 / (N : ℝ)) ^ t) * (p₀ * (1 - p₀))) ≤
        ((1 / 2) * (N : ℝ) * s ^ 2 * Real.exp |s|) * (min (T : ℝ) (N : ℝ) * (p₀ * (1 - p₀))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hgeom hhet_nonneg) hcoeff_nonneg
    linarith [hsum_le.trans hbound]
  have hLnonneg : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
  have hmul := mul_le_mul_of_nonneg_left hsingle hLnonneg
  linarith

theorem unconditional_wf_linked_detection_necessary_T
    (L N T : ℕ) (hL : 1 ≤ L) (hN : 1 ≤ N) (hT : 1 ≤ T)
    {Pat D : Type*} [Fintype Pat] [Fintype D]
    (k₀ : Fin (N + 1)) (hk0 : 0 < k₀.val) (hkN : k₀.val < N)
    (initLaw : Law (Fin N → Bool))
    (hinit : ∀ a : Fin N → Bool, initLaw.mass a ≠ 0 → boolCount a = k₀)
    (recombLaw : Law Pat)
    (obs : (Fin L → WFHistory N T Pat) → D)
    (s : ℝ) (φ : D → ℝ) (hφ : ∀ d, 0 ≤ φ d ∧ φ d ≤ 1)
    (herr :
      rejection (mapLaw (iid (wfHistoryLawA N T (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
        initLaw recombLaw 0) L) obs) φ +
      (1 - rejection (mapLaw (iid (wfHistoryLawA N T (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
        initLaw recombLaw s) L) obs) φ) ≤ 2 / 3) :
    let p₀ : ℝ := (k₀.val : ℝ) / (N : ℝ)
    4 / 9 ≤ (L : ℝ) * (N : ℝ) * (T : ℝ) * p₀ * (1 - p₀) * s ^ 2 * Real.exp |s| ∧
      (2 / 3) * Real.exp (-|s| / 2) / Real.sqrt ((L : ℝ) * (N : ℝ) * (T : ℝ) * p₀ * (1 - p₀)) ≤
        |s| := by
  intro p₀
  set hNpos := Nat.lt_of_lt_of_le Nat.zero_lt_one hN
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hL)
  have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
  have hTpos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hT)
  have hp : p₀ ∈ Set.Ioo (0 : ℝ) 1 := by
    refine ⟨div_pos (by exact_mod_cast hk0) hNposR, ?_⟩
    rw [div_lt_one hNposR]
    exact_mod_cast hkN
  have hAC_hist : ∀ h : WFHistory N T Pat,
      (wfHistoryLawA N T hNpos initLaw recombLaw s).mass h = 0 →
        (wfHistoryLawA N T hNpos initLaw recombLaw 0).mass h = 0 :=
    fun h hm => (wfHistoryLawA_absCont N T hNpos initLaw recombLaw s h).mp hm
  have hAC_iid : ∀ hs : Fin L → WFHistory N T Pat,
      (iid (wfHistoryLawA N T hNpos initLaw recombLaw s) L).mass hs = 0 →
        (iid (wfHistoryLawA N T hNpos initLaw recombLaw 0) L).mass hs = 0 := by
    intro hs hzero
    dsimp [iid] at hzero ⊢
    rw [Finset.prod_eq_zero_iff] at hzero
    rcases hzero with ⟨i, hi, hzi⟩
    exact Finset.prod_eq_zero hi (hAC_hist (hs i) hzi)
  have hAC_obs := absCont_mapLaw obs hAC_iid
  have hAC_path : ∀ path, (pathLawA N T hNpos initLaw recombLaw s).mass path = 0 →
      (pathLawA N T hNpos initLaw recombLaw 0).mass path = 0 :=
    fun path h => (pathLawA_absCont N T hNpos initLaw recombLaw s path).mp h
  have hkl_obs :
      klDiv (mapLaw (iid (wfHistoryLawA N T hNpos initLaw recombLaw 0) L) obs)
          (mapLaw (iid (wfHistoryLawA N T hNpos initLaw recombLaw s) L) obs) ≤
        (1 / 2) * (L : ℝ) * (N : ℝ) * (T : ℝ) * p₀ * (1 - p₀) * s ^ 2 * Real.exp |s| := by
    have h1 := dpi_kl_map _ _ obs hAC_iid
    have h2 : klDiv (iid (wfHistoryLawA N T hNpos initLaw recombLaw 0) L)
        (iid (wfHistoryLawA N T hNpos initLaw recombLaw s) L) =
        klDiv (iid (pathLawA N T hNpos initLaw recombLaw 0) L)
          (iid (pathLawA N T hNpos initLaw recombLaw s) L) := by
      rw [klDiv_iid _ _ L hAC_hist, klDiv_iid _ _ L hAC_path, wfHistoryLawA_kl_eq_pathLawA]
    have h3 := wf_path_kl_le_unconditional L N T hN k₀ initLaw hinit recombLaw s
    have hmin : min (T : ℝ) (N : ℝ) ≤ (T : ℝ) := min_le_left _ _
    have hp1 : 0 ≤ 1 - p₀ := (sub_pos.mpr hp.2).le
    have h4 : (1 / 2) * (L : ℝ) * (N : ℝ) * min (T : ℝ) (N : ℝ) *
        p₀ * (1 - p₀) * s ^ 2 * Real.exp |s| ≤
        (1 / 2) * (L : ℝ) * (N : ℝ) * (T : ℝ) * p₀ * (1 - p₀) * s ^ 2 * Real.exp |s| := by
      have hfactor : 0 ≤ (1 / 2) * (L : ℝ) * (N : ℝ) * p₀ * (1 - p₀) * s ^ 2 * Real.exp |s| := by
        have hp0' : 0 < p₀ := hp.1
        positivity
      have hm := mul_le_mul_of_nonneg_right hmin hfactor
      linarith
    exact (h1.trans_eq h2).trans (h3.trans h4)
  exact wf_selection_detection_necessary_T hLpos hNposR hTpos hp hAC_obs hkl_obs φ hφ herr

theorem unconditional_wf_linked_detection_necessary_absorption
    (L N T : ℕ) (hL : 1 ≤ L) (hN : 1 ≤ N)
    {Pat D : Type*} [Fintype Pat] [Fintype D]
    (k₀ : Fin (N + 1)) (hk0 : 0 < k₀.val) (hkN : k₀.val < N)
    (initLaw : Law (Fin N → Bool))
    (hinit : ∀ a : Fin N → Bool, initLaw.mass a ≠ 0 → boolCount a = k₀)
    (recombLaw : Law Pat)
    (obs : (Fin L → WFHistory N T Pat) → D)
    (s : ℝ) (φ : D → ℝ) (hφ : ∀ d, 0 ≤ φ d ∧ φ d ≤ 1)
    (herr :
      rejection (mapLaw (iid (wfHistoryLawA N T (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
        initLaw recombLaw 0) L) obs) φ +
      (1 - rejection (mapLaw (iid (wfHistoryLawA N T (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
        initLaw recombLaw s) L) obs) φ) ≤ 2 / 3) :
    let p₀ : ℝ := (k₀.val : ℝ) / (N : ℝ)
    4 / 9 ≤ (L : ℝ) * (N : ℝ) * (N : ℝ) * p₀ * (1 - p₀) * s ^ 2 * Real.exp |s| ∧
      (2 / 3) * Real.exp (-|s| / 2) / Real.sqrt ((L : ℝ) * p₀ * (1 - p₀)) ≤ (N : ℝ) * |s| := by
  intro p₀
  set hNpos := Nat.lt_of_lt_of_le Nat.zero_lt_one hN
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hL)
  have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
  have hp : p₀ ∈ Set.Ioo (0 : ℝ) 1 := by
    refine ⟨div_pos (by exact_mod_cast hk0) hNposR, ?_⟩
    rw [div_lt_one hNposR]
    exact_mod_cast hkN
  have hAC_hist : ∀ h : WFHistory N T Pat,
      (wfHistoryLawA N T hNpos initLaw recombLaw s).mass h = 0 →
        (wfHistoryLawA N T hNpos initLaw recombLaw 0).mass h = 0 :=
    fun h hm => (wfHistoryLawA_absCont N T hNpos initLaw recombLaw s h).mp hm
  have hAC_iid : ∀ hs : Fin L → WFHistory N T Pat,
      (iid (wfHistoryLawA N T hNpos initLaw recombLaw s) L).mass hs = 0 →
        (iid (wfHistoryLawA N T hNpos initLaw recombLaw 0) L).mass hs = 0 := by
    intro hs hzero
    dsimp [iid] at hzero ⊢
    rw [Finset.prod_eq_zero_iff] at hzero
    rcases hzero with ⟨i, hi, hzi⟩
    exact Finset.prod_eq_zero hi (hAC_hist (hs i) hzi)
  have hAC_obs := absCont_mapLaw obs hAC_iid
  have hAC_path : ∀ path, (pathLawA N T hNpos initLaw recombLaw s).mass path = 0 →
      (pathLawA N T hNpos initLaw recombLaw 0).mass path = 0 :=
    fun path h => (pathLawA_absCont N T hNpos initLaw recombLaw s path).mp h
  have hkl_obs :
      klDiv (mapLaw (iid (wfHistoryLawA N T hNpos initLaw recombLaw 0) L) obs)
          (mapLaw (iid (wfHistoryLawA N T hNpos initLaw recombLaw s) L) obs) ≤
        (1 / 2) * (L : ℝ) * (N : ℝ) * (N : ℝ) * p₀ * (1 - p₀) * s ^ 2 * Real.exp |s| := by
    have h1 := dpi_kl_map _ _ obs hAC_iid
    have h2 : klDiv (iid (wfHistoryLawA N T hNpos initLaw recombLaw 0) L)
        (iid (wfHistoryLawA N T hNpos initLaw recombLaw s) L) =
        klDiv (iid (pathLawA N T hNpos initLaw recombLaw 0) L)
          (iid (pathLawA N T hNpos initLaw recombLaw s) L) := by
      rw [klDiv_iid _ _ L hAC_hist, klDiv_iid _ _ L hAC_path, wfHistoryLawA_kl_eq_pathLawA]
    have h3 := wf_path_kl_le_unconditional L N T hN k₀ initLaw hinit recombLaw s
    have hmin : min (T : ℝ) (N : ℝ) ≤ (N : ℝ) := min_le_right _ _
    have hp1 : 0 ≤ 1 - p₀ := (sub_pos.mpr hp.2).le
    have h4 : (1 / 2) * (L : ℝ) * (N : ℝ) * min (T : ℝ) (N : ℝ) *
        p₀ * (1 - p₀) * s ^ 2 * Real.exp |s| ≤
        (1 / 2) * (L : ℝ) * (N : ℝ) * (N : ℝ) * p₀ * (1 - p₀) * s ^ 2 * Real.exp |s| := by
      have hfactor : 0 ≤ (1 / 2) * (L : ℝ) * (N : ℝ) * p₀ * (1 - p₀) * s ^ 2 * Real.exp |s| := by
        have hp0' : 0 < p₀ := hp.1
        positivity
      have hm := mul_le_mul_of_nonneg_right hmin hfactor
      linarith
    exact (h1.trans_eq h2).trans (h3.trans h4)
  exact wf_selection_detection_necessary_absorption hLpos hNposR hp hAC_obs hkl_obs φ hφ herr

end UnconditionalWFThresholds

end Rhone.Statistics.InformationLimits
