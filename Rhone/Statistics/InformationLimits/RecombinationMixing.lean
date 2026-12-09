/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Statistics.InformationLimits.LinkageCorrelation
public import Rhone.MarkovChain.GeiringerPairwiseLD
public import Rhone.Analysis.SmcPrimeTwoSampleFormulas
public import Mathlib.Data.Fin.Tuple.Basic

/-!
# Renewal-resetting recombination mixing budgets and SMC′ decay contrast

Source: marjoram_wall2006; wilton_carmi_hobolth2015, eq. (7). -/

@[expose] public section

open scoped BigOperators

namespace Rhone.Statistics.InformationLimits

open DependenceBudget DependentPairedTest

section FiniteLawHelpers

theorem law_ext {X : Type*} [Fintype X] {P Q : Law X}
    (h : ∀ x, P.mass x = Q.mass x) : P = Q := by
  cases P
  cases Q
  simp only [Law.mk.injEq]
  exact funext h

private theorem tv_le_one {X : Type*} [Fintype X] (P Q : Law X) :
    totalVariation P Q ≤ 1 := by
  unfold totalVariation
  have hsum : ∑ x : X, |P.mass x - Q.mass x| ≤ 2 := by
    calc
      ∑ x : X, |P.mass x - Q.mass x|
          ≤ ∑ x : X, (P.mass x + Q.mass x) := by
            refine Finset.sum_le_sum fun x _ => ?_
            calc
              |P.mass x - Q.mass x| ≤ |P.mass x| + |Q.mass x| := abs_sub _ _
              _ = P.mass x + Q.mass x := by
                rw [abs_of_nonneg (P.nonneg x), abs_of_nonneg (Q.nonneg x)]
      _ = (∑ x : X, P.mass x) + ∑ x : X, Q.mass x := Finset.sum_add_distrib
      _ = 2 := by rw [P.total, Q.total]; norm_num
  linarith

noncomputable def pushforwardLaw {X Y : Type*} [Fintype X] [Fintype Y]
    (P : Law X) (g : X → Y) : Law Y where
  mass y := by
    classical
    exact ∑ x : X, if g x = y then P.mass x else 0
  nonneg y := by
    classical
    exact Finset.sum_nonneg fun x _ => by split_ifs <;> [exact P.nonneg x; exact le_rfl]
  total := by
    classical
    rw [Finset.sum_comm]
    simp [P.total]

theorem rejection_pushforwardLaw {X Y : Type*} [Fintype X] [Fintype Y]
    (P : Law X) (g : X → Y) (f : Y → ℝ) :
    rejection (pushforwardLaw P g) f = rejection P (fun x => f (g x)) := by
  classical
  unfold rejection pushforwardLaw
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  have hterm : ∀ y : Y,
      (if g x = y then P.mass x else 0) * f y =
        if g x = y then P.mass x * f (g x) else 0 := by
    intro y
    by_cases h : g x = y <;> simp [h]
  simp_rw [hterm]
  simp

theorem pushforwardLaw_comp {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    (P : Law X) (g : X → Y) (h : Y → Z) :
    pushforwardLaw (pushforwardLaw P g) h = pushforwardLaw P (h ∘ g) := by
  classical
  apply law_ext
  intro z
  unfold pushforwardLaw
  dsimp only
  have h1 :
      (∑ y : Y, if h y = z then ∑ x : X, if g x = y then P.mass x else 0 else 0) =
      ∑ y : Y, ∑ x : X, if h y = z ∧ g x = y then P.mass x else 0 := by
    apply Finset.sum_congr rfl
    intro y _
    by_cases hy : h y = z
    · simp [hy]
    · simp [hy]
  rw [h1, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  have h2 :
      (∑ y : Y, if h y = z ∧ g x = y then P.mass x else 0) =
      ∑ y : Y, if y = g x then (if h (g x) = z then P.mass x else 0) else 0 := by
    apply Finset.sum_congr rfl
    intro y _
    by_cases hgx : y = g x
    · subst hgx
      simp
    · have hne : g x ≠ y := Ne.symm hgx
      simp [hgx, hne]
  rw [h2]
  simp

theorem pushforwardLaw_id {X : Type*} [Fintype X] (P : Law X) :
    pushforwardLaw P id = P := by
  classical
  apply law_ext
  intro x
  unfold pushforwardLaw
  simp

def snocVec {S : Type*} {K : ℕ} (h : Fin K → S) (s : S) : Fin (K + 1) → S :=
  Fin.snoc (α := fun _ => S) h s

theorem snocVec_castSucc {S : Type*} {K : ℕ} (h : Fin K → S) (s : S) (i : Fin K) :
    snocVec h s i.castSucc = h i :=
  Fin.snoc_castSucc (α := fun _ => S) s h i

theorem snocVec_last {S : Type*} {K : ℕ} (h : Fin K → S) (s : S) :
    snocVec h s (Fin.last K) = s :=
  Fin.snoc_last (α := fun _ => S) s h

theorem init_snocVec {S : Type*} {K : ℕ} (h : Fin K → S) (s : S) :
    Fin.init (snocVec h s) = h :=
  Fin.init_snoc (α := fun _ => S) s h

theorem snocVec_init {S : Type*} {K : ℕ} (x : Fin (K + 1) → S) :
    snocVec (Fin.init x) (x (Fin.last K)) = x :=
  Fin.snoc_init_self (α := fun _ => S) x

private def piFinSnocEquiv (S : Type*) (K : ℕ) :
    (Fin K → S) × S ≃ (Fin (K + 1) → S) where
  toFun p := snocVec p.1 p.2
  invFun x := (Fin.init x, x (Fin.last K))
  left_inv p := by
    ext i
    · exact congrFun (init_snocVec p.1 p.2) i
    · exact snocVec_last p.1 p.2
  right_inv x := snocVec_init x

private theorem sum_pi_fin_succ {S : Type*} [Fintype S] {K : ℕ}
    (f : (Fin (K + 1) → S) → ℝ) :
    ∑ x : Fin (K + 1) → S, f x = ∑ h : Fin K → S, ∑ s : S, f (snocVec h s) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (piFinSnocEquiv S K) _ f fun _ => rfl).symm

noncomputable def coordMarginal {S : Type*} [Fintype S] {K : ℕ}
    (P : Law (Fin K → S)) (b : Fin K) : Law S :=
  pushforwardLaw P (fun x => x b)

noncomputable def initLaw {S : Type*} [Fintype S] {K : ℕ}
    (P : Law (Fin (K + 1) → S)) : Law (Fin K → S) :=
  pushforwardLaw P Fin.init

theorem initLaw_mass {S : Type*} [Fintype S] {K : ℕ}
    (P : Law (Fin (K + 1) → S)) (h : Fin K → S) :
    (initLaw P).mass h = ∑ s : S, P.mass (snocVec h s) := by
  classical
  unfold initLaw pushforwardLaw
  dsimp only
  rw [sum_pi_fin_succ]
  simp only [init_snocVec]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  simp

private theorem coordMarginal_initLaw {S : Type*} [Fintype S] {K : ℕ}
    (P : Law (Fin (K + 1) → S)) (b : Fin K) :
    coordMarginal (initLaw P) b = coordMarginal P b.castSucc := by
  unfold coordMarginal initLaw
  rw [pushforwardLaw_comp]
  rfl

end FiniteLawHelpers

section SequentialBetaMixing

variable {S : Type*} [Fintype S]

noncomputable def prefixMass {K : ℕ} (P : Law (Fin K → S))
    (b : Fin K) (h : Fin b.1 → S) : ℝ := by
  classical
  exact ∑ x : Fin K → S,
    if (∀ j : Fin b.1, x ⟨j.1, Nat.lt_trans j.2 b.2⟩ = h j) then P.mass x else 0

noncomputable def prefixMassStep {K : ℕ} (P : Law (Fin K → S))
    (b : Fin K) (h : Fin b.1 → S) (s : S) : ℝ := by
  classical
  exact ∑ x : Fin K → S,
    if (∀ j : Fin b.1, x ⟨j.1, Nat.lt_trans j.2 b.2⟩ = h j) ∧ x b = s
    then P.mass x else 0

theorem prefixMass_nonneg {K : ℕ} (P : Law (Fin K → S))
    (b : Fin K) (h : Fin b.1 → S) : 0 ≤ prefixMass P b h := by
  classical
  unfold prefixMass
  exact Finset.sum_nonneg fun x _ => by split_ifs <;> [exact P.nonneg x; exact le_rfl]

theorem sum_prefixMassStep_eq_prefixMass {K : ℕ} (P : Law (Fin K → S))
    (b : Fin K) (h : Fin b.1 → S) :
    ∑ s : S, prefixMassStep P b h s = prefixMass P b h := by
  classical
  unfold prefixMassStep prefixMass
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hpre : ∀ j : Fin b.1, x ⟨j.1, Nat.lt_trans j.2 b.2⟩ = h j
  · simp [hpre]
  · simp [hpre]

def HasSeqBetaMixing {K : ℕ} (P : Law (Fin K → S)) (β : ℝ) : Prop :=
  ∀ (b : Fin K) (h : Fin b.1 → S),
    (1 / 2 : ℝ) * ∑ s : S,
      |prefixMassStep P b h s - prefixMass P b h * (coordMarginal P b).mass s| ≤
      β * prefixMass P b h

theorem seq_beta_mixing_step_expect_le {K : ℕ} (P : Law (Fin K → S))
    (b : Fin K) (h : Fin b.1 → S) {M β : ℝ} (hM : 0 ≤ M)
    (f : S → ℝ) (hf : ∀ s : S, 0 ≤ f s ∧ f s ≤ M)
    (hmean : rejection (coordMarginal P b) f ≤ 1)
    (hmix : (1 / 2 : ℝ) * ∑ s : S,
      |prefixMassStep P b h s - prefixMass P b h * (coordMarginal P b).mass s| ≤
      β * prefixMass P b h) :
    ∑ s : S, prefixMassStep P b h s * f s ≤ (1 + M * β) * prefixMass P b h := by
  set p := prefixMass P b h
  set μ := coordMarginal P b
  have hp_nonneg : 0 ≤ p := prefixMass_nonneg P b h
  have hzero : ∑ s : S, (prefixMassStep P b h s - p * μ.mass s) = 0 := by
    rw [Finset.sum_sub_distrib, sum_prefixMassStep_eq_prefixMass,
      ← Finset.mul_sum, μ.total, mul_one, sub_self]
  have hdiff :
      (∑ s : S, prefixMassStep P b h s * f s) - p * rejection μ f =
      ∑ s : S, (prefixMassStep P b h s - p * μ.mass s) * (f s - M / 2) := by
    have h1 :
        ∑ s : S, (prefixMassStep P b h s - p * μ.mass s) * (f s - M / 2) =
        (∑ s : S, (prefixMassStep P b h s - p * μ.mass s) * f s) -
          (∑ s : S, (prefixMassStep P b h s - p * μ.mass s)) * (M / 2) := by
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
    rw [h1, hzero, zero_mul, sub_zero]
    simp_rw [sub_mul]
    rw [Finset.sum_sub_distrib]
    congr 1
    unfold rejection
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    ring
  have hbound :
      (∑ s : S, prefixMassStep P b h s * f s) - p * rejection μ f ≤
      M * (β * p) := by
    rw [hdiff]
    calc
      ∑ s : S, (prefixMassStep P b h s - p * μ.mass s) * (f s - M / 2)
          ≤ ∑ s : S, |(prefixMassStep P b h s - p * μ.mass s) * (f s - M / 2)| :=
            Finset.sum_le_sum fun s _ => le_abs_self _
      _ ≤ ∑ s : S, |prefixMassStep P b h s - p * μ.mass s| * (M / 2) := by
            apply Finset.sum_le_sum
            intro s _
            rw [abs_mul]
            apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
            rw [abs_le]
            have hfs := hf s
            constructor <;> linarith
      _ = M * ((1 / 2 : ℝ) * ∑ s : S, |prefixMassStep P b h s - p * μ.mass s|) := by
            rw [← Finset.sum_mul]
            ring
      _ ≤ M * (β * p) := mul_le_mul_of_nonneg_left hmix hM
  have hmean_mul : p * rejection μ f ≤ p := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hmean hp_nonneg
  linarith

private theorem prefixMass_last_eq_initLaw {K : ℕ} (P : Law (Fin (K + 1) → S))
    (h : Fin K → S) :
    prefixMass P (Fin.last K) h = (initLaw P).mass h := by
  classical
  rw [initLaw_mass]
  unfold prefixMass
  rw [sum_pi_fin_succ]
  have hcond : ∀ (h' : Fin K → S) (s : S),
      (∀ j : Fin K, snocVec h' s ⟨j.1, Nat.lt_trans j.2 (Fin.last K).2⟩ = h j) ↔
        h' = h := by
    intro h' s
    constructor
    · intro hall
      funext j
      have hj : snocVec h' s j.castSucc = h j := hall j
      simpa [snocVec_castSucc] using hj
    · rintro rfl j
      exact snocVec_castSucc h' s j
  trans (∑ h' : Fin K → S, ∑ s : S, if h' = h then P.mass (snocVec h' s) else 0)
  · apply Finset.sum_congr rfl
    intro h' _
    apply Finset.sum_congr rfl
    intro s _
    split_ifs with h1 h2 h3
    · rfl
    · exact (h2 ((hcond h' s).mp h1)).elim
    · exact (h1 ((hcond h' s).mpr h3)).elim
    · rfl
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro s _
    simp

private theorem prefixMassStep_last_eq_snoc {K : ℕ} (P : Law (Fin (K + 1) → S))
    (h : Fin K → S) (s : S) :
    prefixMassStep P (Fin.last K) h s = P.mass (snocVec h s) := by
  classical
  unfold prefixMassStep
  rw [sum_pi_fin_succ]
  have hcond : ∀ (h' : Fin K → S) (s' : S),
      ((∀ j : Fin K, snocVec h' s' ⟨j.1, Nat.lt_trans j.2 (Fin.last K).2⟩ = h j) ∧
        snocVec h' s' (Fin.last K) = s) ↔ h' = h ∧ s' = s := by
    intro h' s'
    constructor
    · rintro ⟨hall, hlast⟩
      refine ⟨?_, ?_⟩
      · funext j
        have hj : snocVec h' s' j.castSucc = h j := hall j
        simpa [snocVec_castSucc] using hj
      · simpa [snocVec_last] using hlast
    · rintro ⟨rfl, rfl⟩
      refine ⟨fun j => snocVec_castSucc h' s' j, snocVec_last h' s'⟩
  trans (∑ h' : Fin K → S, ∑ s' : S,
    if h' = h ∧ s' = s then P.mass (snocVec h' s') else 0)
  · apply Finset.sum_congr rfl
    intro h' _
    apply Finset.sum_congr rfl
    intro s' _
    split_ifs with h1 h2 h3
    · rfl
    · exact (h2 ((hcond h' s').mp h1)).elim
    · exact (h1 ((hcond h' s').mpr h3)).elim
    · rfl
  · have hinner : ∀ h' : Fin K → S,
        (∑ s' : S, if h' = h ∧ s' = s then P.mass (snocVec h' s') else 0) =
        if h' = h then P.mass (snocVec h s) else 0 := by
      intro h'
      by_cases hh : h' = h
      · subst hh
        simp
      · simp [hh]
    simp_rw [hinner]
    simp

private theorem prefixMass_initLaw {K : ℕ} (P : Law (Fin (K + 1) → S))
    (b : Fin K) (h : Fin b.1 → S) :
    prefixMass (initLaw P) b h = prefixMass P b.castSucc h := by
  classical
  unfold prefixMass
  rw [sum_pi_fin_succ]
  apply Finset.sum_congr rfl
  intro h' _
  rw [initLaw_mass]
  have hcond : ∀ s : S,
      (∀ j : Fin b.1, snocVec h' s ⟨j.1, Nat.lt_trans j.2 b.castSucc.2⟩ = h j) ↔
        (∀ j : Fin b.1, h' ⟨j.1, Nat.lt_trans j.2 b.2⟩ = h j) := by
    intro s
    apply forall_congr'
    intro j
    have hidx : (⟨j.1, Nat.lt_trans j.2 b.castSucc.2⟩ : Fin (K + 1)) =
        (⟨j.1, Nat.lt_trans j.2 b.2⟩ : Fin K).castSucc := rfl
    rw [hidx, snocVec_castSucc]
  symm
  trans (∑ s : S,
    if (∀ j : Fin b.1, h' ⟨j.1, Nat.lt_trans j.2 b.2⟩ = h j)
    then P.mass (snocVec h' s) else 0)
  · apply Finset.sum_congr rfl
    intro s _
    by_cases hp : ∀ j : Fin b.1, h' ⟨j.1, Nat.lt_trans j.2 b.2⟩ = h j
    · simp [hp, (hcond s).mpr hp]
    · have hp' : ¬ ∀ j : Fin b.1,
          snocVec h' s ⟨j.1, Nat.lt_trans j.2 b.castSucc.2⟩ = h j :=
        fun ha => hp ((hcond s).mp ha)
      simp [hp, hp']
  · by_cases hp : ∀ j : Fin b.1, h' ⟨j.1, Nat.lt_trans j.2 b.2⟩ = h j
    · simp [hp]
    · simp [hp]

private theorem prefixMassStep_initLaw {K : ℕ} (P : Law (Fin (K + 1) → S))
    (b : Fin K) (h : Fin b.1 → S) (s : S) :
    prefixMassStep (initLaw P) b h s = prefixMassStep P b.castSucc h s := by
  classical
  unfold prefixMassStep
  rw [sum_pi_fin_succ]
  apply Finset.sum_congr rfl
  intro h' _
  rw [initLaw_mass]
  have hcond : ∀ s' : S,
      ((∀ j : Fin b.1, snocVec h' s' ⟨j.1, Nat.lt_trans j.2 b.castSucc.2⟩ = h j) ∧
        snocVec h' s' b.castSucc = s) ↔
      ((∀ j : Fin b.1, h' ⟨j.1, Nat.lt_trans j.2 b.2⟩ = h j) ∧ h' b = s) := by
    intro s'
    rw [snocVec_castSucc]
    apply and_congr_left'
    apply forall_congr'
    intro j
    have hidx : (⟨j.1, Nat.lt_trans j.2 b.castSucc.2⟩ : Fin (K + 1)) =
        (⟨j.1, Nat.lt_trans j.2 b.2⟩ : Fin K).castSucc := rfl
    rw [hidx, snocVec_castSucc]
  symm
  trans (∑ s' : S,
    if (∀ j : Fin b.1, h' ⟨j.1, Nat.lt_trans j.2 b.2⟩ = h j) ∧ h' b = s
    then P.mass (snocVec h' s') else 0)
  · apply Finset.sum_congr rfl
    intro s' _
    by_cases hp : (∀ j : Fin b.1, h' ⟨j.1, Nat.lt_trans j.2 b.2⟩ = h j) ∧ h' b = s
    · simp [hp, (hcond s').mpr hp]
    · have hp' : ¬ ((∀ j : Fin b.1,
          snocVec h' s' ⟨j.1, Nat.lt_trans j.2 b.castSucc.2⟩ = h j) ∧
          snocVec h' s' b.castSucc = s) := fun ha => hp ((hcond s').mp ha)
      simp [hp, hp']
  · by_cases hp : (∀ j : Fin b.1, h' ⟨j.1, Nat.lt_trans j.2 b.2⟩ = h j) ∧ h' b = s
    · simp [hp]
    · simp [hp]

private theorem hasSeqBetaMixing_initLaw {K : ℕ} {P : Law (Fin (K + 1) → S)} {β : ℝ}
    (hmix : HasSeqBetaMixing P β) : HasSeqBetaMixing (initLaw P) β := by
  intro b h
  rw [prefixMass_initLaw, coordMarginal_initLaw]
  simp_rw [prefixMassStep_initLaw]
  exact hmix b.castSucc h

theorem beta_mixing_product_expect_le :
    ∀ {K : ℕ} (P : Law (Fin K → S)) {M β : ℝ} (_hM : 0 ≤ M) (_hβ : 0 ≤ β)
      (_hmix : HasSeqBetaMixing P β) (E : Fin K → S → ℝ)
      (_hBound : ∀ (b : Fin K) (s : S), 0 ≤ E b s ∧ E b s ≤ M)
      (_hMean : ∀ b : Fin K, rejection (coordMarginal P b) (E b) ≤ 1),
      rejection P (fun x => ∏ b : Fin K, E b (x b) / (1 + M * β)) ≤ 1
  | 0, P, _, _, _, _, _, _, _, _ => by
    unfold rejection
    simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one, P.total, le_rfl]
  | K + 1, P, M, β, hM, hβ, hmix, E, hBound, hMean => by
    have hdenom : 0 < 1 + M * β := by nlinarith
    let G : (Fin K → S) → ℝ := fun h =>
      ∏ b : Fin K, E b.castSucc (h b) / (1 + M * β)
    have hG_nonneg : ∀ h : Fin K → S, 0 ≤ G h := fun h =>
      Finset.prod_nonneg fun b _ => div_nonneg (hBound b.castSucc (h b)).1 hdenom.le
    have hsplit :
        rejection P (fun x => ∏ b : Fin (K + 1), E b (x b) / (1 + M * β)) =
        ∑ h : Fin K → S, G h *
          ((∑ s : S, prefixMassStep P (Fin.last K) h s * E (Fin.last K) s) / (1 + M * β)) := by
      unfold rejection
      rw [sum_pi_fin_succ]
      apply Finset.sum_congr rfl
      intro h _
      rw [Finset.sum_div, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      dsimp only
      rw [Fin.prod_univ_castSucc, prefixMassStep_last_eq_snoc]
      simp only [snocVec_castSucc, snocVec_last, G]
      ring
    rw [hsplit]
    have hstep :
        ∑ h : Fin K → S, G h *
          ((∑ s : S, prefixMassStep P (Fin.last K) h s * E (Fin.last K) s) / (1 + M * β)) ≤
        rejection (initLaw P) G := by
      unfold rejection
      apply Finset.sum_le_sum
      intro h _
      have hcond := seq_beta_mixing_step_expect_le P (Fin.last K) h hM (E (Fin.last K))
        (hBound (Fin.last K)) (hMean (Fin.last K)) (hmix (Fin.last K) h)
      have hdiv :
          (∑ s : S, prefixMassStep P (Fin.last K) h s * E (Fin.last K) s) / (1 + M * β) ≤
          (initLaw P).mass h := by
        rw [div_le_iff₀ hdenom, mul_comm, ← prefixMass_last_eq_initLaw]
        exact hcond
      have hmul := mul_le_mul_of_nonneg_left hdiv (hG_nonneg h)
      linarith
    have hih : rejection (initLaw P) G ≤ 1 :=
      beta_mixing_product_expect_le (initLaw P) hM hβ (hasSeqBetaMixing_initLaw hmix)
        (fun b => E b.castSucc) (fun b => hBound b.castSucc)
        (fun b => by rw [coordMarginal_initLaw]; exact hMean b.castSucc)
    exact hstep.trans hih

def strideIdx {m K_eff : ℕ} (r : Fin m) (b : Fin K_eff) : Fin (m * K_eff) :=
  ⟨m * b.1 + r.1, by
    calc
      m * b.1 + r.1 < m * b.1 + m := Nat.add_lt_add_left r.2 _
      _ = m * (b.1 + 1) := by ring
      _ ≤ m * K_eff := Nat.mul_le_mul_left m b.2⟩

noncomputable def subchainLaw {m K_eff : ℕ} (P : Law (Fin (m * K_eff) → S))
    (r : Fin m) : Law (Fin K_eff → S) :=
  pushforwardLaw P (fun x b => x (strideIdx r b))

theorem coordMarginal_subchainLaw {m K_eff : ℕ} (P : Law (Fin (m * K_eff) → S))
    (r : Fin m) (b : Fin K_eff) :
    coordMarginal (subchainLaw P r) b = coordMarginal P (strideIdx r b) := by
  unfold coordMarginal subchainLaw
  rw [pushforwardLaw_comp]
  rfl

noncomputable def betaMixingStrideEValue (m K_eff : ℕ) (M β : ℝ)
    (E : Fin (m * K_eff) → S → ℝ) (x : Fin (m * K_eff) → S) : ℝ :=
  (m : ℝ)⁻¹ * ∑ r : Fin m, ∏ b : Fin K_eff,
    (E (strideIdx r b) (x (strideIdx r b)) / (1 + M * β))

theorem beta_mixing_stride_thinned_evalue_valid {m K_eff : ℕ} (hm : 0 < m)
    (P : Law (Fin (m * K_eff) → S)) {M β : ℝ} (hM : 0 ≤ M) (hβ : 0 ≤ β)
    (E : Fin (m * K_eff) → S → ℝ)
    (hMix : ∀ r : Fin m, HasSeqBetaMixing (subchainLaw P r) β)
    (hBound : ∀ (i : Fin (m * K_eff)) (s : S), 0 ≤ E i s ∧ E i s ≤ M)
    (hMean : ∀ i : Fin (m * K_eff), rejection (coordMarginal P i) (E i) ≤ 1) :
    (∀ x, 0 ≤ betaMixingStrideEValue m K_eff M β E x) ∧
    rejection P (betaMixingStrideEValue m K_eff M β E) ≤ 1 ∧
    ∀ {α : ℝ}, 0 < α →
      probability P (fun x => 1 / α ≤ betaMixingStrideEValue m K_eff M β E x) ≤ α := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hdenom : 0 < 1 + M * β := by nlinarith
  let w : Fin m → ℝ := fun _ => (m : ℝ)⁻¹
  let E_cls : Fin m → (Fin (m * K_eff) → S) → ℝ := fun r x =>
    ∏ b : Fin K_eff, (E (strideIdx r b) (x (strideIdx r b)) / (1 + M * β))
  have hw_nonneg : ∀ r : Fin m, 0 ≤ w r := fun _ => inv_nonneg.mpr hm_pos.le
  have hw_sum : ∑ r : Fin m, w r = 1 := by
    simp [w, mul_inv_cancel₀ (ne_of_gt hm_pos)]
  have hE_nonneg : ∀ r x, 0 ≤ E_cls r x := fun r x =>
    Finset.prod_nonneg fun b _ => div_nonneg (hBound (strideIdx r b) _).1 hdenom.le
  have hE_mean : ∀ r : Fin m, rejection P (E_cls r) ≤ 1 := by
    intro r
    have hpush :
        rejection P (E_cls r) =
        rejection (subchainLaw P r)
          (fun y => ∏ b : Fin K_eff, E (strideIdx r b) (y b) / (1 + M * β)) := by
      unfold subchainLaw
      rw [rejection_pushforwardLaw]
    rw [hpush]
    exact beta_mixing_product_expect_le (subchainLaw P r) hM hβ (hMix r)
      (fun b => E (strideIdx r b))
      (fun b s => hBound (strideIdx r b) s)
      (fun b => by rw [coordMarginal_subchainLaw]; exact hMean (strideIdx r b))
  have hEq : betaMixingStrideEValue m K_eff M β E = convexEValue w E_cls := by
    funext x
    unfold betaMixingStrideEValue convexEValue
    simp [w, E_cls, Finset.mul_sum]
  rw [hEq]
  exact vovk_wang_convex_evalue_finite P w E_cls hw_nonneg hw_sum hE_nonneg hE_mean

omit [Fintype S] in
theorem beta_mixing_stride_log_growth_lower {m K_eff : ℕ} (hm : 0 < m)
    {M β : ℝ} (hM : 0 ≤ M) (hβ : 0 ≤ β)
    (E : Fin (m * K_eff) → S → ℝ) (x : Fin (m * K_eff) → S) (g : ℝ)
    (hNonneg : ∀ i : Fin (m * K_eff), 0 ≤ E i (x i))
    (hclass : ∃ r₀ : Fin m,
      (∀ b : Fin K_eff, 0 < E (strideIdx r₀ b) (x (strideIdx r₀ b))) ∧
      (K_eff : ℝ) * g ≤ ∑ b : Fin K_eff, Real.log (E (strideIdx r₀ b) (x (strideIdx r₀ b)))) :
    (K_eff : ℝ) * (g - Real.log (1 + M * β)) - Real.log (m : ℝ) ≤
      Real.log (betaMixingStrideEValue m K_eff M β E x) := by
  rcases hclass with ⟨r₀, hpos, hgrowth⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hdenom : 0 < 1 + M * β := by nlinarith
  have hterm_pos : ∀ b : Fin K_eff,
      0 < E (strideIdx r₀ b) (x (strideIdx r₀ b)) / (1 + M * β) :=
    fun b => div_pos (hpos b) hdenom
  have hprod_pos :
      0 < ∏ b : Fin K_eff, (E (strideIdx r₀ b) (x (strideIdx r₀ b)) / (1 + M * β)) :=
    Finset.prod_pos fun b _ => hterm_pos b
  have hsum_ge :
      ∏ b : Fin K_eff, (E (strideIdx r₀ b) (x (strideIdx r₀ b)) / (1 + M * β)) ≤
      ∑ r : Fin m, ∏ b : Fin K_eff, (E (strideIdx r b) (x (strideIdx r b)) / (1 + M * β)) :=
    Finset.single_le_sum
      (f := fun r : Fin m =>
        ∏ b : Fin K_eff, (E (strideIdx r b) (x (strideIdx r b)) / (1 + M * β)))
      (fun r _ => Finset.prod_nonneg fun b _ => div_nonneg (hNonneg (strideIdx r b)) hdenom.le)
      (Finset.mem_univ r₀)
  have hval_ge :
      (∏ b : Fin K_eff, (E (strideIdx r₀ b) (x (strideIdx r₀ b)) / (1 + M * β))) / (m : ℝ) ≤
      betaMixingStrideEValue m K_eff M β E x := by
    unfold betaMixingStrideEValue
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left hsum_ge (inv_nonneg.mpr hm_pos.le)
  have hlog_mono :
      Real.log ((∏ b : Fin K_eff,
        (E (strideIdx r₀ b) (x (strideIdx r₀ b)) / (1 + M * β))) / (m : ℝ)) ≤
      Real.log (betaMixingStrideEValue m K_eff M β E x) :=
    Real.log_le_log (div_pos hprod_pos hm_pos) hval_ge
  have hlog_prod :
      Real.log (∏ b : Fin K_eff, (E (strideIdx r₀ b) (x (strideIdx r₀ b)) / (1 + M * β))) =
      (∑ b : Fin K_eff, Real.log (E (strideIdx r₀ b) (x (strideIdx r₀ b)))) -
        (K_eff : ℝ) * Real.log (1 + M * β) := by
    rw [Real.log_prod fun b _ => ne_of_gt (hterm_pos b)]
    have hdiv_log : ∀ b : Fin K_eff,
        Real.log (E (strideIdx r₀ b) (x (strideIdx r₀ b)) / (1 + M * β)) =
        Real.log (E (strideIdx r₀ b) (x (strideIdx r₀ b))) - Real.log (1 + M * β) :=
      fun b => Real.log_div (ne_of_gt (hpos b)) (ne_of_gt hdenom)
    simp_rw [hdiv_log]
    rw [Finset.sum_sub_distrib]
    simp
  have hlog_div :
      Real.log ((∏ b : Fin K_eff,
        (E (strideIdx r₀ b) (x (strideIdx r₀ b)) / (1 + M * β))) / (m : ℝ)) =
      (∑ b : Fin K_eff, Real.log (E (strideIdx r₀ b) (x (strideIdx r₀ b)))) -
        (K_eff : ℝ) * Real.log (1 + M * β) - Real.log (m : ℝ) := by
    rw [Real.log_div (ne_of_gt hprod_pos) (ne_of_gt hm_pos), hlog_prod]
  linarith

end SequentialBetaMixing

section MarkovDoeblinRecombination

variable {S : Type*} [Fintype S]

structure MarkovKernel (S : Type*) [Fintype S] where
  step : S → Law S

noncomputable def diracLaw (s : S) : Law S where
  mass t := by
    classical
    exact if t = s then 1 else 0
  nonneg t := by
    classical
    split_ifs <;> norm_num
  total := by
    classical
    simp

noncomputable def kernelBind (μ : Law S) (K : MarkovKernel S) : Law S where
  mass t := ∑ u : S, μ.mass u * (K.step u).mass t
  nonneg t := Finset.sum_nonneg fun u _ => mul_nonneg (μ.nonneg u) ((K.step u).nonneg t)
  total := by
    rw [Finset.sum_comm]
    have h : ∀ u : S, ∑ t : S, μ.mass u * (K.step u).mass t = μ.mass u := fun u => by
      rw [← Finset.mul_sum, (K.step u).total, mul_one]
    simp_rw [h]
    exact μ.total

def IsStationary (K : MarkovKernel S) (π : Law S) : Prop :=
  ∀ t : S, (kernelBind π K).mass t = π.mass t

noncomputable def nStepKernel (K : MarkovKernel S) : ℕ → S → Law S
  | 0, s => diracLaw s
  | d + 1, s => kernelBind (nStepKernel K d s) K

theorem nStepKernel_zero (K : MarkovKernel S) (s : S) :
    nStepKernel K 0 s = diracLaw s := rfl

theorem nStepKernel_one (K : MarkovKernel S) (s : S) :
    nStepKernel K 1 s = K.step s := by
  classical
  apply law_ext
  intro t
  simp only [nStepKernel, kernelBind, diracLaw]
  simp

theorem nStepKernel_stationary {K : MarkovKernel S} {π : Law S}
    (hstat : IsStationary K π) :
    ∀ d : ℕ, IsStationary ⟨nStepKernel K d⟩ π
  | 0 => by
    classical
    intro t
    unfold kernelBind nStepKernel diracLaw
    simp
  | d + 1 => by
    intro t
    have ih := nStepKernel_stationary hstat d
    unfold kernelBind nStepKernel
    dsimp only
    calc
      ∑ u : S, π.mass u * ∑ v : S, (nStepKernel K d u).mass v * (K.step v).mass t
          = ∑ u : S, ∑ v : S, π.mass u * (nStepKernel K d u).mass v * (K.step v).mass t := by
            apply Finset.sum_congr rfl
            intro u _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro v _
            ring
      _ = ∑ v : S, (∑ u : S, π.mass u * (nStepKernel K d u).mass v) * (K.step v).mass t := by
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro v _
            rw [Finset.sum_mul]
      _ = ∑ v : S, π.mass v * (K.step v).mass t := by
            apply Finset.sum_congr rfl
            intro v _
            rw [show ∑ u : S, π.mass u * (nStepKernel K d u).mass v = π.mass v from ih v]
      _ = π.mass t := hstat t

def HasDoeblinContraction (K : MarkovKernel S) (π : Law S) (η : ℝ) : Prop :=
  0 ≤ η ∧ η ≤ 1 ∧ ∀ s t : S, (1 - η) * π.mass t ≤ (K.step s).mass t

theorem doeblin_one_step_tv_le {K : MarkovKernel S} {π : Law S} {η : ℝ}
    (hstat : IsStationary K π) (hdoeb : HasDoeblinContraction K π η) (μ : Law S) :
    totalVariation (kernelBind μ K) π ≤ η * totalVariation μ π := by
  rcases hdoeb with ⟨_, _, hmin⟩
  let R : S → S → ℝ := fun u t => (K.step u).mass t - (1 - η) * π.mass t
  have hR_nonneg : ∀ u t : S, 0 ≤ R u t := fun u t => sub_nonneg.mpr (hmin u t)
  have hR_sum : ∀ u : S, ∑ t : S, R u t = η := fun u => by
    unfold R
    rw [Finset.sum_sub_distrib, (K.step u).total, ← Finset.mul_sum, π.total]
    ring
  have hdiff : ∀ t : S,
      (kernelBind μ K).mass t - π.mass t =
      ∑ u : S, (μ.mass u - π.mass u) * R u t := by
    intro t
    have hzero : ∑ u : S, (μ.mass u - π.mass u) = 0 := by
      rw [Finset.sum_sub_distrib, μ.total, π.total, sub_self]
    rw [← hstat t]
    unfold kernelBind R
    dsimp only
    calc
      (∑ u : S, μ.mass u * (K.step u).mass t) - ∑ u : S, π.mass u * (K.step u).mass t
          = ∑ u : S, (μ.mass u - π.mass u) * (K.step u).mass t := by
            rw [← Finset.sum_sub_distrib]
            apply Finset.sum_congr rfl
            intro u _
            ring
      _ = (∑ u : S, (μ.mass u - π.mass u) * (K.step u).mass t) -
            (∑ u : S, (μ.mass u - π.mass u)) * ((1 - η) * π.mass t) := by
            rw [hzero, zero_mul, sub_zero]
      _ = ∑ u : S, (μ.mass u - π.mass u) * ((K.step u).mass t - (1 - η) * π.mass t) := by
            rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
            apply Finset.sum_congr rfl
            intro u _
            ring
  have hsum_le :
      ∑ t : S, |(kernelBind μ K).mass t - π.mass t| ≤
      η * ∑ u : S, |μ.mass u - π.mass u| := by
    calc
      ∑ t : S, |(kernelBind μ K).mass t - π.mass t|
          = ∑ t : S, |∑ u : S, (μ.mass u - π.mass u) * R u t| := by
            apply Finset.sum_congr rfl
            intro t _
            rw [hdiff t]
      _ ≤ ∑ t : S, ∑ u : S, |(μ.mass u - π.mass u) * R u t| :=
            Finset.sum_le_sum fun t _ => Finset.abs_sum_le_sum_abs _ _
      _ = ∑ t : S, ∑ u : S, |μ.mass u - π.mass u| * R u t := by
            apply Finset.sum_congr rfl
            intro t _
            apply Finset.sum_congr rfl
            intro u _
            rw [abs_mul, abs_of_nonneg (hR_nonneg u t)]
      _ = ∑ u : S, ∑ t : S, |μ.mass u - π.mass u| * R u t := Finset.sum_comm
      _ = ∑ u : S, |μ.mass u - π.mass u| * η := by
            apply Finset.sum_congr rfl
            intro u _
            rw [← Finset.mul_sum, hR_sum u]
      _ = η * ∑ u : S, |μ.mass u - π.mass u| := by
            rw [← Finset.sum_mul, mul_comm]
  unfold totalVariation
  linarith

theorem doeblin_nStep_tv_le {K : MarkovKernel S} {π : Law S} {η : ℝ}
    (hstat : IsStationary K π) (hdoeb : HasDoeblinContraction K π η) :
    ∀ (d : ℕ) (s : S), totalVariation (nStepKernel K d s) π ≤ η ^ d
  | 0, s => by
    simpa [nStepKernel] using tv_le_one (diracLaw s) π
  | d + 1, s => by
    have ih := doeblin_nStep_tv_le hstat hdoeb d s
    have hstep := doeblin_one_step_tv_le hstat hdoeb (nStepKernel K d s)
    calc
      totalVariation (nStepKernel K (d + 1) s) π
          ≤ η * totalVariation (nStepKernel K d s) π := hstep
      _ ≤ η * η ^ d := mul_le_mul_of_nonneg_left ih hdoeb.1
      _ = η ^ (d + 1) := by rw [pow_succ']

noncomputable def recombKernel (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (π : Law S) : MarkovKernel S where
  step s :=
    { mass := fun t => by
        classical
        exact (1 - r) * (if t = s then 1 else 0) + r * π.mass t
      nonneg := fun t => by
        classical
        have h1 : 0 ≤ (1 - r) * (if t = s then (1 : ℝ) else 0) := by
          split_ifs <;> nlinarith
        exact add_nonneg h1 (mul_nonneg hr0 (π.nonneg t))
      total := by
        classical
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, π.total]
        simp }

theorem recombKernel_stationary (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (π : Law S) :
    IsStationary (recombKernel r hr0 hr1 π) π := by
  classical
  intro t
  unfold kernelBind recombKernel
  dsimp only
  simp_rw [mul_add]
  rw [Finset.sum_add_distrib]
  have h1 :
      (∑ u : S, π.mass u * ((1 - r) * if t = u then (1 : ℝ) else 0)) =
      (1 - r) * π.mass t := by
    have hrew : ∀ u : S,
        π.mass u * ((1 - r) * if t = u then (1 : ℝ) else 0) =
        if u = t then (1 - r) * π.mass t else 0 := by
      intro u
      by_cases h : u = t
      · subst h
        simp [mul_comm]
      · have h' : t ≠ u := Ne.symm h
        simp [h, h']
    simp_rw [hrew]
    simp
  have h2 : (∑ u : S, π.mass u * (r * π.mass t)) = r * π.mass t := by
    calc
      ∑ u : S, π.mass u * (r * π.mass t)
          = (∑ u : S, π.mass u) * (r * π.mass t) := (Finset.sum_mul _ _ _).symm
      _ = r * π.mass t := by rw [π.total, one_mul]
  rw [h1, h2]
  ring

theorem recombKernel_doeblin (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (π : Law S) :
    HasDoeblinContraction (recombKernel r hr0 hr1 π) π (1 - r) := by
  refine ⟨by linarith, by linarith, fun s t => ?_⟩
  classical
  unfold recombKernel
  dsimp only
  have h1 : 0 ≤ (1 - r) * (if t = s then (1 : ℝ) else 0) := by
    split_ifs <;> nlinarith
  linarith

theorem recombKernel_nStep_tv_le (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (π : Law S) (d : ℕ) (s : S) :
    totalVariation (nStepKernel (recombKernel r hr0 hr1 π) d s) π ≤ (1 - r) ^ d :=
  doeblin_nStep_tv_le (recombKernel_stationary r hr0 hr1 π)
    (recombKernel_doeblin r hr0 hr1 π) d s

theorem recombKernel_nStep_mass (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (π : Law S) :
    ∀ (d : ℕ) (s t : S),
      (nStepKernel (recombKernel r hr0 hr1 π) d s).mass t =
        (1 - r) ^ d * (by classical exact if t = s then (1 : ℝ) else 0) +
          (1 - (1 - r) ^ d) * π.mass t
  | 0, s, t => by
    classical
    simp [nStepKernel, diracLaw]
  | d + 1, s, t => by
    classical
    have ih := recombKernel_nStep_mass r hr0 hr1 π d s
    have hstat := recombKernel_stationary r hr0 hr1 π t
    unfold nStepKernel kernelBind
    dsimp only
    simp_rw [ih, add_mul]
    rw [Finset.sum_add_distrib]
    have h1 :
        (∑ u : S, (1 - r) ^ d * (if u = s then (1 : ℝ) else 0) *
            ((recombKernel r hr0 hr1 π).step u).mass t) =
          (1 - r) ^ d * ((recombKernel r hr0 hr1 π).step s).mass t := by
      have hrew : ∀ u : S,
          (1 - r) ^ d * (if u = s then (1 : ℝ) else 0) *
              ((recombKernel r hr0 hr1 π).step u).mass t =
            if u = s then (1 - r) ^ d * ((recombKernel r hr0 hr1 π).step s).mass t else 0 := by
        intro u
        by_cases hu : u = s
        · subst hu; simp
        · simp [hu]
      simp_rw [hrew]
      simp
    have h2 :
        (∑ u : S, (1 - (1 - r) ^ d) * π.mass u *
            ((recombKernel r hr0 hr1 π).step u).mass t) =
          (1 - (1 - r) ^ d) * π.mass t := by
      calc
        ∑ u : S, (1 - (1 - r) ^ d) * π.mass u *
            ((recombKernel r hr0 hr1 π).step u).mass t
            = (1 - (1 - r) ^ d) *
                ∑ u : S, π.mass u * ((recombKernel r hr0 hr1 π).step u).mass t := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun u _ => ?_
              ring
        _ = (1 - (1 - r) ^ d) * π.mass t := by
              rw [show ∑ u : S, π.mass u * ((recombKernel r hr0 hr1 π).step u).mass t =
                π.mass t from hstat]
    rw [h1, h2]
    unfold recombKernel
    dsimp only
    rw [pow_succ]
    ring

theorem separationProbability_nonneg {κ : Type*} [Fintype κ] [DecidableEq κ]
    (ρ : Finset κ → ℝ) (i j : κ) (hρ0 : ∀ mask, 0 ≤ ρ mask) :
    0 ≤ Rhone.MarkovChain.Geiringer.separationProbability ρ i j := by
  unfold Rhone.MarkovChain.Geiringer.separationProbability
  exact Finset.sum_nonneg fun mask _ =>
    mul_nonneg (hρ0 mask) (by split_ifs <;> norm_num)

theorem separationProbability_le_one {κ : Type*} [Fintype κ] [DecidableEq κ]
    (ρ : Finset κ → ℝ) (i j : κ)
    (hρ0 : ∀ mask, 0 ≤ ρ mask) (hρ : ∑ mask, ρ mask = 1) :
    Rhone.MarkovChain.Geiringer.separationProbability ρ i j ≤ 1 := by
  calc
    Rhone.MarkovChain.Geiringer.separationProbability ρ i j
        ≤ ∑ mask, ρ mask := by
          unfold Rhone.MarkovChain.Geiringer.separationProbability
          refine Finset.sum_le_sum fun mask _ => ?_
          split_ifs
          · rw [mul_one]
          · rw [mul_zero]
            exact hρ0 mask
    _ = 1 := hρ

theorem geiringer_ld_matches_recomb_contraction
    {κ Ω : Type*} [Fintype κ] [DecidableEq κ] [Fintype Ω] [DecidableEq Ω]
    (ρ : Finset κ → ℝ) (p : (κ → Ω) → ℝ) (i j : κ) (h : κ → Ω)
    (hρ0 : ∀ mask, 0 ≤ ρ mask) (hρ : ∑ mask, ρ mask = 1)
    (hp0 : ∀ x, 0 ≤ p x) (hp : ∑ x, p x = 1)
    (π : Law S) (s : S) (d : ℕ) :
    let r := Rhone.MarkovChain.Geiringer.separationProbability ρ i j
    let hr0 := separationProbability_nonneg ρ i j hρ0
    let hr1 := separationProbability_le_one ρ i j hρ0 hρ
    Rhone.MarkovChain.Geiringer.pairwiseLD
        ((Rhone.MarkovChain.Geiringer.recombination ρ)^[d] p) i j h =
      (1 - r) ^ d * Rhone.MarkovChain.Geiringer.pairwiseLD p i j h ∧
    totalVariation (nStepKernel (recombKernel r hr0 hr1 π) d s) π ≤ (1 - r) ^ d := by
  refine ⟨?_, ?_⟩
  · exact Rhone.MarkovChain.Geiringer.pairwiseLD_recombination_iterate
      ρ p i j h hρ0 hρ hp0 hp d
  · exact recombKernel_nStep_tv_le
      (Rhone.MarkovChain.Geiringer.separationProbability ρ i j)
      (separationProbability_nonneg ρ i j hρ0)
      (separationProbability_le_one ρ i j hρ0 hρ) π d s

noncomputable def renewalResetKernel (ρ Δx : ℝ) (hρ : 0 ≤ ρ) (hΔ : 0 ≤ Δx)
    (π : Law S) : MarkovKernel S :=
  recombKernel (1 - Real.exp (-(ρ * Δx)))
    (by
      have hle : Real.exp (-(ρ * Δx)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      linarith)
    (by
      have hpos : 0 ≤ Real.exp (-(ρ * Δx)) := (Real.exp_pos _).le
      linarith)
    π

theorem renewalResetKernel_stationary (ρ Δx : ℝ) (hρ : 0 ≤ ρ) (hΔ : 0 ≤ Δx) (π : Law S) :
    IsStationary (renewalResetKernel ρ Δx hρ hΔ π) π :=
  recombKernel_stationary _ _ _ π

theorem renewalResetKernel_doeblin (ρ Δx : ℝ) (hρ : 0 ≤ ρ) (hΔ : 0 ≤ Δx) (π : Law S) :
    HasDoeblinContraction (renewalResetKernel ρ Δx hρ hΔ π) π (Real.exp (-(ρ * Δx))) := by
  have h := recombKernel_doeblin (1 - Real.exp (-(ρ * Δx)))
    (by
      have hle : Real.exp (-(ρ * Δx)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      linarith)
    (by
      have hpos : 0 ≤ Real.exp (-(ρ * Δx)) := (Real.exp_pos _).le
      linarith)
    π
  simpa [renewalResetKernel, sub_sub_cancel] using h

theorem renewalResetKernel_nStep_mass (ρ Δx : ℝ) (hρ : 0 ≤ ρ) (hΔ : 0 ≤ Δx)
    (π : Law S) (d : ℕ) (s t : S) :
    (nStepKernel (renewalResetKernel ρ Δx hρ hΔ π) d s).mass t =
      Real.exp (-ρ * (d : ℝ) * Δx) * (by classical exact if t = s then (1 : ℝ) else 0) +
        (1 - Real.exp (-ρ * (d : ℝ) * Δx)) * π.mass t := by
  have hpow : (Real.exp (-(ρ * Δx))) ^ d = Real.exp (-ρ * (d : ℝ) * Δx) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hm := recombKernel_nStep_mass (1 - Real.exp (-(ρ * Δx)))
    (by
      have hle : Real.exp (-(ρ * Δx)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      linarith)
    (by
      have hpos : 0 ≤ Real.exp (-(ρ * Δx)) := (Real.exp_pos _).le
      linarith)
    π d s t
  simpa [renewalResetKernel, sub_sub_cancel, hpow] using hm

theorem renewalResetKernel_nStep_dobrushin (ρ Δx : ℝ) (hρ : 0 ≤ ρ) (hΔ : 0 ≤ Δx)
    (π : Law S) (d : ℕ) {s₁ s₂ : S} (hne : s₁ ≠ s₂) :
    totalVariation
        (nStepKernel (renewalResetKernel ρ Δx hρ hΔ π) d s₁)
        (nStepKernel (renewalResetKernel ρ Δx hρ hΔ π) d s₂) =
      Real.exp (-ρ * (d : ℝ) * Δx) := by
  classical
  unfold totalVariation
  have hterm : ∀ t : S,
      |(nStepKernel (renewalResetKernel ρ Δx hρ hΔ π) d s₁).mass t -
        (nStepKernel (renewalResetKernel ρ Δx hρ hΔ π) d s₂).mass t| =
      Real.exp (-ρ * (d : ℝ) * Δx) *
        ((if t = s₁ then (1 : ℝ) else 0) + (if t = s₂ then (1 : ℝ) else 0)) := by
    intro t
    rw [renewalResetKernel_nStep_mass ρ Δx hρ hΔ π d s₁ t,
      renewalResetKernel_nStep_mass ρ Δx hρ hΔ π d s₂ t]
    have hsub :
        (Real.exp (-ρ * (d : ℝ) * Δx) * (if t = s₁ then (1 : ℝ) else 0) +
            (1 - Real.exp (-ρ * (d : ℝ) * Δx)) * π.mass t) -
          (Real.exp (-ρ * (d : ℝ) * Δx) * (if t = s₂ then (1 : ℝ) else 0) +
            (1 - Real.exp (-ρ * (d : ℝ) * Δx)) * π.mass t) =
        Real.exp (-ρ * (d : ℝ) * Δx) *
          ((if t = s₁ then (1 : ℝ) else 0) - (if t = s₂ then (1 : ℝ) else 0)) := by ring
    rw [hsub, abs_mul, abs_of_pos (Real.exp_pos _)]
    congr 1
    by_cases h1 : t = s₁
    · subst h1
      simp [hne]
    · by_cases h2 : t = s₂
      · subst h2
        simp [hne.symm]
      · simp [h1, h2]
  simp_rw [hterm]
  rw [← Finset.mul_sum, Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

theorem renewalResetKernel_nStep_tv_le (ρ Δx : ℝ) (hρ : 0 ≤ ρ) (hΔ : 0 ≤ Δx)
    (π : Law S) (d : ℕ) (s : S) :
    totalVariation (nStepKernel (renewalResetKernel ρ Δx hρ hΔ π) d s) π ≤
      Real.exp (-ρ * (d : ℝ) * Δx) := by
  have h := doeblin_nStep_tv_le (renewalResetKernel_stationary ρ Δx hρ hΔ π)
    (renewalResetKernel_doeblin ρ Δx hρ hΔ π) d s
  refine h.trans_eq ?_
  rw [← Real.exp_nat_mul]
  congr 1
  ring

noncomputable abbrev smcPrimeKernel (ρ Δx : ℝ) (hρ : 0 ≤ ρ) (hΔ : 0 ≤ Δx)
    (π : Law S) : MarkovKernel S :=
  renewalResetKernel ρ Δx hρ hΔ π

theorem smcPrimeKernel_eq_renewalResetKernel (ρ Δx : ℝ) (hρ : 0 ≤ ρ) (hΔ : 0 ≤ Δx)
    (π : Law S) :
    smcPrimeKernel ρ Δx hρ hΔ π = renewalResetKernel ρ Δx hρ hΔ π := rfl

theorem smcPrimeKernel_stationary (ρ Δx : ℝ) (hρ : 0 ≤ ρ) (hΔ : 0 ≤ Δx) (π : Law S) :
    IsStationary (smcPrimeKernel ρ Δx hρ hΔ π) π :=
  renewalResetKernel_stationary ρ Δx hρ hΔ π

theorem smcPrimeKernel_doeblin (ρ Δx : ℝ) (hρ : 0 ≤ ρ) (hΔ : 0 ≤ Δx) (π : Law S) :
    HasDoeblinContraction (smcPrimeKernel ρ Δx hρ hΔ π) π (Real.exp (-(ρ * Δx))) :=
  renewalResetKernel_doeblin ρ Δx hρ hΔ π

theorem smcPrimeKernel_nStep_tv_le (ρ Δx : ℝ) (hρ : 0 ≤ ρ) (hΔ : 0 ≤ Δx)
    (π : Law S) (d : ℕ) (s : S) :
    totalVariation (nStepKernel (smcPrimeKernel ρ Δx hρ hΔ π) d s) π ≤
      Real.exp (-ρ * (d : ℝ) * Δx) :=
  renewalResetKernel_nStep_tv_le ρ Δx hρ hΔ π d s

omit [Fintype S] in
theorem exp_neg_lt_one_div_one_add {r : ℝ} (hr : 0 < r) :
    Real.exp (-r) < 1 / (1 + r) := by
  have hlt : r + 1 < Real.exp r := Real.add_one_lt_exp (ne_of_gt hr)
  rw [Real.exp_neg, one_div]
  exact (inv_lt_inv₀ (Real.exp_pos r) (by linarith)).mpr (by linarith)

omit [Fintype S] in
theorem exp_neg_lt_one_div_two_mul_one_add {r : ℝ} (hr : 3 ≤ r) :
    Real.exp (-r) < 1 / (2 * (1 + r)) := by
  have hsum : 1 + r + r ^ 2 / 2 ≤ Real.exp r := by
    simpa [Finset.sum_range_succ, Nat.factorial] using
      Real.sum_le_exp_of_nonneg (by linarith : 0 ≤ r) 3
  have hlt : 2 * (1 + r) < Real.exp r := by nlinarith
  rw [Real.exp_neg, one_div]
  exact (inv_lt_inv₀ (Real.exp_pos r) (by linarith)).mpr hlt

/-- Source: wilton_carmi_hobolth2015, eq. (7). -/
theorem renewal_vs_true_smcPrime_decay_contrast (ρ Δx : ℝ) (hρ : 0 ≤ ρ) (hΔ : 0 ≤ Δx)
    (π : Law S) (d : ℕ) :
    (∀ s : S,
      totalVariation (nStepKernel (renewalResetKernel ρ Δx hρ hΔ π) d s) π ≤
        Real.exp (-ρ * (d : ℝ) * Δx)) ∧
    (∀ s₁ s₂ : S, s₁ ≠ s₂ →
      totalVariation
          (nStepKernel (renewalResetKernel ρ Δx hρ hΔ π) d s₁)
          (nStepKernel (renewalResetKernel ρ Δx hρ hΔ π) d s₂) =
        Real.exp (-ρ * (d : ℝ) * Δx)) ∧
    (∀ h : ℝ, 0 ≤ h → h / 2 ≤ Rhone.Analysis.SmcPrime.smcPrimeLambda h) ∧
    (∀ r : ℝ, 0 ≤ r →
      1 / (2 * (1 + r)) ≤ 1 / (1 + r) ∧
      1 / (1 + r) ≤ Rhone.Analysis.SmcPrime.smcPrimeAgreementProb r ∧
      Rhone.Analysis.SmcPrime.smcPrimeAgreementProb r ≤ 2 / (2 + r)) ∧
    (∀ r : ℝ, 0 < r →
      Real.exp (-r) < 1 / (1 + r) ∧
      1 / (1 + r) ≤ Rhone.Analysis.SmcPrime.smcPrimeAgreementProb r) ∧
    (∀ r : ℝ, 3 ≤ r →
      Real.exp (-r) < 1 / (2 * (1 + r)) ∧
      1 / (2 * (1 + r)) ≤ Rhone.Analysis.SmcPrime.smcPrimeAgreementProb r) ∧
    (3 ≤ ρ * (d : ℝ) * Δx →
      Real.exp (-ρ * (d : ℝ) * Δx) < 1 / (2 * (1 + ρ * (d : ℝ) * Δx)) ∧
      1 / (2 * (1 + ρ * (d : ℝ) * Δx)) ≤
        Rhone.Analysis.SmcPrime.smcPrimeAgreementProb (ρ * (d : ℝ) * Δx)) := by
  have hhalf : ∀ r : ℝ, 0 ≤ r → 1 / (2 * (1 + r)) ≤ 1 / (1 + r) := fun r hr =>
    one_div_le_one_div_of_le (by linarith) (by linarith)
  refine ⟨fun s => renewalResetKernel_nStep_tv_le ρ Δx hρ hΔ π d s,
    fun s₁ s₂ hne => renewalResetKernel_nStep_dobrushin ρ Δx hρ hΔ π d hne,
    fun _ hh => Rhone.Analysis.SmcPrime.half_le_smcPrimeLambda hh,
    fun r hr => ⟨hhalf r hr,
      Rhone.Analysis.SmcPrime.one_div_one_add_le_smcPrimeAgreementProb hr,
      Rhone.Analysis.SmcPrime.smcPrimeAgreementProb_le_two_div hr⟩,
    fun r hr => ⟨exp_neg_lt_one_div_one_add hr,
      Rhone.Analysis.SmcPrime.one_div_one_add_le_smcPrimeAgreementProb hr.le⟩,
    fun r hr => ⟨exp_neg_lt_one_div_two_mul_one_add hr,
      (hhalf r (by linarith)).trans
        (Rhone.Analysis.SmcPrime.one_div_one_add_le_smcPrimeAgreementProb (by linarith))⟩,
    fun hR => ?_⟩
  have harg : -ρ * (d : ℝ) * Δx = -(ρ * (d : ℝ) * Δx) := by ring
  rw [harg]
  exact ⟨exp_neg_lt_one_div_two_mul_one_add hR,
    (hhalf _ (by linarith)).trans
      (Rhone.Analysis.SmcPrime.one_div_one_add_le_smcPrimeAgreementProb (by linarith))⟩

end MarkovDoeblinRecombination

section MarkovPathLawAndConstructiveBudget

variable {S : Type*} [Fintype S]

noncomputable def markovPathMass (π : Law S) (K : MarkovKernel S) :
    ∀ N : ℕ, (Fin N → S) → ℝ
  | 0, _ => 1
  | n + 1, x => π.mass (x 0) * ∏ i : Fin n, (K.step (x i.castSucc)).mass (x i.succ)

theorem markovPathMass_nonneg (π : Law S) (K : MarkovKernel S) :
    ∀ (N : ℕ) (x : Fin N → S), 0 ≤ markovPathMass π K N x
  | 0, _ => by simp [markovPathMass]
  | _ + 1, x =>
    mul_nonneg (π.nonneg (x 0))
      (Finset.prod_nonneg fun i _ => (K.step (x i.castSucc)).nonneg (x i.succ))

theorem markovPathMass_snoc (π : Law S) (K : MarkovKernel S) (n : ℕ)
    (h : Fin (n + 1) → S) (s : S) :
    markovPathMass π K (n + 2) (snocVec h s) =
      markovPathMass π K (n + 1) h * (K.step (h (Fin.last n))).mass s := by
  simp only [markovPathMass]
  have h0 : snocVec h s 0 = h 0 := by
    change snocVec h s (0 : Fin (n + 1)).castSucc = h 0
    exact snocVec_castSucc h s 0
  rw [h0, Fin.prod_univ_castSucc]
  have hprod :
      (∏ i : Fin n,
        (K.step (snocVec h s i.castSucc.castSucc)).mass (snocVec h s i.castSucc.succ)) =
      ∏ i : Fin n, (K.step (h i.castSucc)).mass (h i.succ) := by
    apply Finset.prod_congr rfl
    intro i _
    have hs1 : snocVec h s i.castSucc.castSucc = h i.castSucc :=
      snocVec_castSucc h s i.castSucc
    have hs2 : snocVec h s i.castSucc.succ = h i.succ := by
      have heq : (i.castSucc.succ : Fin (n + 2)) = i.succ.castSucc := rfl
      rw [heq, snocVec_castSucc]
    rw [hs1, hs2]
  have hlast1 : snocVec h s (Fin.last n).castSucc = h (Fin.last n) :=
    snocVec_castSucc h s (Fin.last n)
  have hlast2 : snocVec h s (Fin.last n).succ = s := by
    have heq : ((Fin.last n).succ : Fin (n + 2)) = Fin.last (n + 1) := rfl
    rw [heq, snocVec_last]
  rw [hprod, hlast1, hlast2]
  ring

theorem markovPathMass_total (π : Law S) (K : MarkovKernel S) :
    ∀ N : ℕ, ∑ x : Fin N → S, markovPathMass π K N x = 1
  | 0 => by simp [markovPathMass]
  | 1 => by
    rw [sum_pi_fin_succ]
    have h0 : ∀ (h : Fin 0 → S) (s : S), snocVec h s 0 = s := fun h s => by
      change snocVec h s (Fin.last 0) = s
      exact snocVec_last h s
    simp [markovPathMass, h0, π.total]
  | n + 2 => by
    rw [sum_pi_fin_succ]
    have hinner : ∀ h : Fin (n + 1) → S,
        ∑ s : S, markovPathMass π K (n + 2) (snocVec h s) =
          markovPathMass π K (n + 1) h := by
      intro h
      simp_rw [markovPathMass_snoc]
      rw [← Finset.mul_sum, (K.step (h (Fin.last n))).total, mul_one]
    simp_rw [hinner]
    exact markovPathMass_total π K (n + 1)

noncomputable def markovPathLaw (π : Law S) (K : MarkovKernel S) (N : ℕ) :
    Law (Fin N → S) where
  mass := markovPathMass π K N
  nonneg := markovPathMass_nonneg π K N
  total := markovPathMass_total π K N

theorem markovPathLaw_snoc (π : Law S) (K : MarkovKernel S) (n : ℕ)
    (h : Fin (n + 1) → S) (s : S) :
    (markovPathLaw π K (n + 2)).mass (snocVec h s) =
      (markovPathLaw π K (n + 1)).mass h * (K.step (h (Fin.last n))).mass s :=
  markovPathMass_snoc π K n h s

theorem initLaw_markovPathLaw (π : Law S) (K : MarkovKernel S) :
    ∀ n : ℕ, initLaw (markovPathLaw π K (n + 1)) = markovPathLaw π K n
  | 0 => by
    apply law_ext
    intro h
    rw [initLaw_mass]
    have h0 : ∀ s : S, snocVec h s 0 = s := fun s => by
      change snocVec h s (Fin.last 0) = s
      exact snocVec_last h s
    simp [markovPathLaw, markovPathMass, h0, π.total]
  | n + 1 => by
    apply law_ext
    intro h
    rw [initLaw_mass]
    simp_rw [markovPathLaw_snoc]
    rw [← Finset.mul_sum, (K.step (h (Fin.last n))).total, mul_one]

def truncProj (k N : ℕ) (hk : k ≤ N) (x : Fin N → S) : Fin k → S :=
  fun i => x ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩

theorem pushforwardLaw_truncProj_markovPathLaw (π : Law S) (K : MarkovKernel S) :
    ∀ (N k : ℕ) (hk : k ≤ N),
      pushforwardLaw (markovPathLaw π K N) (truncProj k N hk) = markovPathLaw π K k
  | 0, k, hk => by
    have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
    subst hk0
    have hid : truncProj (S := S) 0 0 hk = id := by
      funext x i
      rfl
    rw [hid, pushforwardLaw_id]
  | m + 1, k, hk => by
    by_cases hkm : k = m + 1
    · subst hkm
      have hid : truncProj (S := S) (m + 1) (m + 1) hk = id := by
        funext x i
        rfl
      rw [hid, pushforwardLaw_id]
    · have hle : k ≤ m := Nat.lt_succ_iff.mp (Nat.lt_of_le_of_ne hk hkm)
      have hcomp : truncProj (S := S) k (m + 1) hk = truncProj (S := S) k m hle ∘ Fin.init := by
        funext x i
        rfl
      rw [hcomp, ← pushforwardLaw_comp]
      change pushforwardLaw (initLaw (markovPathLaw π K (m + 1))) (truncProj k m hle) = _
      rw [initLaw_markovPathLaw]
      exact pushforwardLaw_truncProj_markovPathLaw π K m k hle

theorem markovPathLaw_gap_marginal (π : Law S) (K : MarkovKernel S) (a : ℕ) :
    ∀ (d : ℕ) (h : Fin (a + 1) → S) (s : S),
      (by
        classical
        exact ∑ x : Fin (a + d + 1) → S,
          if truncProj (a + 1) (a + d + 1) (by omega) x = h ∧ x (Fin.last (a + d)) = s
          then (markovPathLaw π K (a + d + 1)).mass x else 0) =
      (markovPathLaw π K (a + 1)).mass h * (nStepKernel K d (h (Fin.last a))).mass s
  | 0, h, s => by
    classical
    trans (∑ x : Fin (a + 1) → S,
      if x = h then
        (if s = h (Fin.last a) then (markovPathLaw π K (a + 1)).mass h else 0)
      else 0)
    · apply Finset.sum_congr rfl
      intro x _
      have htr : truncProj (a + 1) (a + 1) (by omega) x = x := rfl
      rw [htr]
      by_cases hxh : x = h
      · subst hxh
        by_cases hs : s = x (Fin.last a)
        · simp [hs]
        · have hs' : x (Fin.last a) ≠ s := Ne.symm hs
          simp [hs, hs']
      · simp [hxh]
    · simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, nStepKernel, diracLaw]
      by_cases hs : s = h (Fin.last a) <;> simp [hs]
  | d + 1, h, s => by
    classical
    rw [sum_pi_fin_succ]
    have hstep : ∀ x_init : Fin (a + d + 1) → S,
        (∑ s' : S,
          if truncProj (a + 1) (a + (d + 1) + 1) (by omega) (snocVec x_init s') = h ∧
              snocVec x_init s' (Fin.last (a + (d + 1))) = s
          then (markovPathLaw π K (a + (d + 1) + 1)).mass (snocVec x_init s') else 0) =
        if truncProj (a + 1) (a + d + 1) (by omega) x_init = h
        then (markovPathLaw π K (a + d + 1)).mass x_init *
          (K.step (x_init (Fin.last (a + d)))).mass s
        else 0 := by
      intro x_init
      have htr : ∀ s' : S,
          truncProj (a + 1) (a + (d + 1) + 1) (by omega) (snocVec x_init s') =
            truncProj (a + 1) (a + d + 1) (by omega) x_init := by
        intro s'
        funext i
        change snocVec x_init s'
          (⟨i.1, Nat.lt_of_lt_of_le i.2 (by omega)⟩ : Fin (a + d + 1)).castSucc = _
        exact snocVec_castSucc x_init s' _
      have hlst : ∀ s' : S,
          snocVec x_init s' (Fin.last (a + (d + 1))) = s' := fun s' => snocVec_last x_init s'
      trans (∑ s' : S,
        if truncProj (a + 1) (a + d + 1) (by omega) x_init = h ∧ s' = s
        then (markovPathLaw π K (a + d + 1)).mass x_init *
          (K.step (x_init (Fin.last (a + d)))).mass s'
        else 0)
      · apply Finset.sum_congr rfl
        intro s' _
        rw [htr s', hlst s']
        by_cases hc : truncProj (a + 1) (a + d + 1) (by omega) x_init = h ∧ s' = s
        · rw [ite_eq_left hc, ite_eq_left hc]
          exact markovPathLaw_snoc π K (a + d) x_init s'
        · rw [ite_eq_right hc, ite_eq_right hc]
      · by_cases hp : truncProj (a + 1) (a + d + 1) (by omega) x_init = h
        · simp [hp]
        · simp [hp]
    trans (∑ x_init : Fin (a + d + 1) → S,
      if truncProj (a + 1) (a + d + 1) (by omega) x_init = h
      then (markovPathLaw π K (a + d + 1)).mass x_init *
        (K.step (x_init (Fin.last (a + d)))).mass s
      else 0)
    · apply Finset.sum_congr rfl
      intro x_init _
      exact hstep x_init
    have hpart :
        (∑ x_init : Fin (a + d + 1) → S,
          if truncProj (a + 1) (a + d + 1) (by omega) x_init = h
          then (markovPathLaw π K (a + d + 1)).mass x_init *
            (K.step (x_init (Fin.last (a + d)))).mass s
          else 0) =
        ∑ u : S,
          (by
            classical
            exact ∑ x_init : Fin (a + d + 1) → S,
              if truncProj (a + 1) (a + d + 1) (by omega) x_init = h ∧
                  x_init (Fin.last (a + d)) = u
              then (markovPathLaw π K (a + d + 1)).mass x_init else 0) * (K.step u).mass s := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x_init _
      by_cases hp : truncProj (a + 1) (a + d + 1) (by omega) x_init = h
      · trans (∑ u : S,
          if x_init (Fin.last (a + d)) = u
          then (markovPathLaw π K (a + d + 1)).mass x_init *
            (K.step (x_init (Fin.last (a + d)))).mass s
          else 0)
        · simp [hp]
        · apply Finset.sum_congr rfl
          intro u _
          by_cases hu : x_init (Fin.last (a + d)) = u
          · rw [← hu]
            simp [hp]
          · simp [hp, hu]
      · symm
        trans (∑ u : S, (0 : ℝ))
        · apply Finset.sum_congr rfl
          intro u _
          simp [hp]
        · simp [hp]
    rw [hpart]
    have hih : ∀ u : S,
        (by
          classical
          exact ∑ x_init : Fin (a + d + 1) → S,
            if truncProj (a + 1) (a + d + 1) (by omega) x_init = h ∧
                x_init (Fin.last (a + d)) = u
            then (markovPathLaw π K (a + d + 1)).mass x_init else 0) =
        (markovPathLaw π K (a + 1)).mass h * (nStepKernel K d (h (Fin.last a))).mass u :=
      fun u => markovPathLaw_gap_marginal π K a d h u
    simp_rw [hih, mul_assoc, ← Finset.mul_sum]
    rfl

private theorem markovPathLaw_last_stationary_marginal {π : Law S} {K : MarkovKernel S}
    (hstat : IsStationary K π) :
    ∀ n : ℕ, coordMarginal (markovPathLaw π K (n + 1)) (Fin.last n) = π
  | 0 => by
    classical
    apply law_ext
    intro s
    unfold coordMarginal pushforwardLaw
    dsimp only
    rw [sum_pi_fin_succ]
    have h0 : ∀ (h : Fin 0 → S) (s' : S), snocVec h s' 0 = s' := fun h s' => by
      change snocVec h s' (Fin.last 0) = s'
      exact snocVec_last h s'
    simp [markovPathLaw, markovPathMass, h0]
  | n + 1 => by
    classical
    have ih := markovPathLaw_last_stationary_marginal hstat n
    apply law_ext
    intro s
    unfold coordMarginal pushforwardLaw
    dsimp only
    rw [sum_pi_fin_succ]
    have hinner : ∀ h : Fin (n + 1) → S,
        (∑ s' : S,
          if snocVec h s' (Fin.last (n + 1)) = s
          then (markovPathLaw π K (n + 2)).mass (snocVec h s') else 0) =
        (markovPathLaw π K (n + 1)).mass h * (K.step (h (Fin.last n))).mass s := by
      intro h
      trans (∑ s' : S,
        if s' = s
        then (markovPathLaw π K (n + 1)).mass h * (K.step (h (Fin.last n))).mass s'
        else 0)
      · apply Finset.sum_congr rfl
        intro s' _
        rw [snocVec_last, markovPathLaw_snoc]
      · simp
    trans (∑ h : Fin (n + 1) → S,
      (markovPathLaw π K (n + 1)).mass h * (K.step (h (Fin.last n))).mass s)
    · apply Finset.sum_congr rfl
      intro h _
      exact hinner h
    have hgroup :
        (∑ h : Fin (n + 1) → S,
          (markovPathLaw π K (n + 1)).mass h * (K.step (h (Fin.last n))).mass s) =
        ∑ u : S,
          (coordMarginal (markovPathLaw π K (n + 1)) (Fin.last n)).mass u * (K.step u).mass s := by
      unfold coordMarginal pushforwardLaw
      dsimp only
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro h _
      trans (∑ u : S,
        if h (Fin.last n) = u
        then (markovPathLaw π K (n + 1)).mass h * (K.step (h (Fin.last n))).mass s
        else 0)
      · simp
      · apply Finset.sum_congr rfl
        intro u _
        by_cases hu : h (Fin.last n) = u
        · rw [← hu]
          simp
        · simp [hu]
    rw [hgroup, ih]
    exact hstat s

theorem markovPathLaw_stationary_marginal {π : Law S} {K : MarkovKernel S}
    (hstat : IsStationary K π) {N : ℕ} (i : Fin N) :
    coordMarginal (markovPathLaw π K N) i = π := by
  have hcomp : (fun x : Fin N → S => x i) =
      (fun y : Fin (i.1 + 1) → S => y (Fin.last i.1)) ∘ truncProj (i.1 + 1) N i.2 := by
    funext x
    rfl
  unfold coordMarginal
  rw [hcomp, ← pushforwardLaw_comp, pushforwardLaw_truncProj_markovPathLaw]
  exact markovPathLaw_last_stationary_marginal hstat i.1

theorem subchainLaw_markovPathLaw {π : Law S} {K : MarkovKernel S}
    (hstat : IsStationary K π) {m : ℕ} (r : Fin m) :
    ∀ K_eff : ℕ,
      subchainLaw (markovPathLaw π K (m * K_eff)) r =
        markovPathLaw π ⟨nStepKernel K m⟩ K_eff
  | 0 => by
    apply law_ext
    intro y
    have hy : ∀ z : Fin 0 → S, z = y := fun z => Subsingleton.elim z y
    have h1 : (subchainLaw (markovPathLaw π K (m * 0)) r).mass y = 1 := by
      have htot := (subchainLaw (markovPathLaw π K (m * 0)) r).total
      have hcard :
          ∑ z : Fin 0 → S, (subchainLaw (markovPathLaw π K (m * 0)) r).mass z =
          (subchainLaw (markovPathLaw π K (m * 0)) r).mass y := by
        rw [Finset.sum_eq_single y]
        · intro z _ hz
          exact (hz (hy z)).elim
        · intro hmem
          exact (hmem (Finset.mem_univ y)).elim
      linarith
    have h2 : (markovPathLaw π ⟨nStepKernel K m⟩ 0).mass y = 1 := rfl
    rw [h1, h2]
  | 1 => by
    classical
    apply law_ext
    intro y
    have hcond : ∀ x : Fin (m * 1) → S,
        ((fun b : Fin 1 => x (strideIdx r b)) = y) ↔ x (strideIdx r 0) = y 0 := by
      intro x
      constructor
      · intro h
        exact congrFun h 0
      · intro h
        funext b
        fin_cases b
        exact h
    trans (coordMarginal (markovPathLaw π K (m * 1)) (strideIdx r 0)).mass (y 0)
    · unfold subchainLaw coordMarginal pushforwardLaw
      dsimp only
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : x (strideIdx r 0) = y 0
      · simp [(hcond x).mpr hx, hx]
      · have hx' : ¬ (fun b : Fin 1 => x (strideIdx r b)) = y := fun h => hx ((hcond x).mp h)
        simp [hx', hx]
    · rw [markovPathLaw_stationary_marginal hstat]
      simp [markovPathLaw, markovPathMass]
  | k + 2 => by
    classical
    have ih := subchainLaw_markovPathLaw hstat r (k + 1)
    apply law_ext
    intro y
    set y_init : Fin (k + 1) → S := Fin.init y
    set s : S := y (Fin.last (k + 1))
    have hy_snoc : snocVec y_init s = y := snocVec_init y
    let a : ℕ := m * k + r.1
    have ha_def : a = m * k + r.1 := rfl
    have ha_le1 : a + 1 ≤ m * (k + 1) := by
      rw [ha_def, Nat.mul_succ]
      have hr : r.1 < m := r.2
      omega
    have ha_le2 : a + m + 1 ≤ m * (k + 2) := by
      rw [ha_def, Nat.mul_succ, Nat.mul_succ]
      have hr : r.1 < m := r.2
      omega
    let proj2 : (Fin (a + m + 1) → S) → (Fin (k + 2) → S) := fun x b =>
      x ⟨m * b.1 + r.1, by
        have hb : b.1 ≤ k + 1 := Nat.lt_succ_iff.mp b.2
        have hmul : m * b.1 ≤ m * (k + 1) := Nat.mul_le_mul_left m hb
        rw [Nat.mul_succ] at hmul
        omega⟩
    let proj1 : (Fin (a + 1) → S) → (Fin (k + 1) → S) := fun h b =>
      h ⟨m * b.1 + r.1, by
        have hb : b.1 ≤ k := Nat.lt_succ_iff.mp b.2
        have hmul : m * b.1 ≤ m * k := Nat.mul_le_mul_left m hb
        omega⟩
    have hsub2 :
        subchainLaw (markovPathLaw π K (m * (k + 2))) r =
        pushforwardLaw (markovPathLaw π K (a + m + 1)) proj2 := by
      have hcomp :
          (fun x (b : Fin (k + 2)) => x (strideIdx r b)) =
          proj2 ∘ truncProj (a + m + 1) (m * (k + 2)) ha_le2 := by
        funext x b
        rfl
      unfold subchainLaw
      rw [hcomp, ← pushforwardLaw_comp, pushforwardLaw_truncProj_markovPathLaw]
    have hsub1 :
        subchainLaw (markovPathLaw π K (m * (k + 1))) r =
        pushforwardLaw (markovPathLaw π K (a + 1)) proj1 := by
      have hcomp :
          (fun x (b : Fin (k + 1)) => x (strideIdx r b)) =
          proj1 ∘ truncProj (a + 1) (m * (k + 1)) ha_le1 := by
        funext x b
        rfl
      unfold subchainLaw
      rw [hcomp, ← pushforwardLaw_comp, pushforwardLaw_truncProj_markovPathLaw]
    rw [hsub2]
    have hsplit_cond : ∀ x : Fin (a + m + 1) → S,
        (proj2 x = y) ↔
        proj1 (truncProj (a + 1) (a + m + 1) (by omega) x) = y_init ∧
          x (Fin.last (a + m)) = s := by
      intro x
      rw [← hy_snoc]
      have hidx_last : (⟨m * (k + 1) + r.1, by
          rw [Nat.mul_succ]; omega⟩ : Fin (a + m + 1)) = Fin.last (a + m) := by
        apply Fin.ext
        change m * (k + 1) + r.1 = a + m
        rw [ha_def, Nat.mul_succ]
        omega
      constructor
      · intro hx
        refine ⟨?_, ?_⟩
        · funext b
          have hb := congrFun hx b.castSucc
          simpa [proj2, proj1, truncProj, snocVec_castSucc] using hb
        · have hl := congrFun hx (Fin.last (k + 1))
          simpa [proj2, hidx_last, snocVec_last] using hl
      · rintro ⟨hpre, hlast⟩
        funext b
        refine Fin.lastCases ?_ ?_ b
        · simpa [proj2, hidx_last, snocVec_last] using hlast
        · intro b'
          have hb := congrFun hpre b'
          simpa [proj2, proj1, truncProj, snocVec_castSucc] using hb
    trans (∑ x : Fin (a + m + 1) → S,
      if proj1 (truncProj (a + 1) (a + m + 1) (by omega) x) = y_init ∧
          x (Fin.last (a + m)) = s
      then (markovPathLaw π K (a + m + 1)).mass x else 0)
    · unfold pushforwardLaw
      dsimp only
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : proj2 x = y
      · simp [hx, (hsplit_cond x).mp hx]
      · have hx' : ¬ (proj1 (truncProj (a + 1) (a + m + 1) (by omega) x) = y_init ∧
            x (Fin.last (a + m)) = s) := fun h => hx ((hsplit_cond x).mpr h)
        simp [hx, hx']
    have hgroup :
        (∑ x : Fin (a + m + 1) → S,
          if proj1 (truncProj (a + 1) (a + m + 1) (by omega) x) = y_init ∧
              x (Fin.last (a + m)) = s
          then (markovPathLaw π K (a + m + 1)).mass x else 0) =
        ∑ h : Fin (a + 1) → S,
          if proj1 h = y_init then
            (by
              classical
              exact ∑ x : Fin (a + m + 1) → S,
                if truncProj (a + 1) (a + m + 1) (by omega) x = h ∧
                    x (Fin.last (a + m)) = s
                then (markovPathLaw π K (a + m + 1)).mass x else 0)
          else 0 := by
      symm
      trans (∑ h : Fin (a + 1) → S, ∑ x : Fin (a + m + 1) → S,
        if proj1 h = y_init ∧ truncProj (a + 1) (a + m + 1) (by omega) x = h ∧
            x (Fin.last (a + m)) = s
        then (markovPathLaw π K (a + m + 1)).mass x else 0)
      · apply Finset.sum_congr rfl
        intro h _
        by_cases hh : proj1 h = y_init
        · simp only [hh, ↓reduceIte, true_and]
        · simp [hh]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      trans (∑ h : Fin (a + 1) → S,
        if h = truncProj (a + 1) (a + m + 1) (by omega) x then
          (if proj1 (truncProj (a + 1) (a + m + 1) (by omega) x) = y_init ∧
              x (Fin.last (a + m)) = s
           then (markovPathLaw π K (a + m + 1)).mass x else 0)
        else 0)
      · apply Finset.sum_congr rfl
        intro h _
        by_cases hh : h = truncProj (a + 1) (a + m + 1) (by omega) x
        · subst hh
          simp
        · have hh' : truncProj (a + 1) (a + m + 1) (by omega) x ≠ h := Ne.symm hh
          simp [hh, hh']
      · simp
    rw [hgroup]
    have hgap : ∀ h : Fin (a + 1) → S,
        (if proj1 h = y_init then
          (by
            classical
            exact ∑ x : Fin (a + m + 1) → S,
              if truncProj (a + 1) (a + m + 1) (by omega) x = h ∧
                  x (Fin.last (a + m)) = s
              then (markovPathLaw π K (a + m + 1)).mass x else 0)
         else 0) =
        (if proj1 h = y_init then (markovPathLaw π K (a + 1)).mass h else 0) *
          (nStepKernel K m (y_init (Fin.last k))).mass s := by
      intro h
      by_cases hh : proj1 h = y_init
      · simp only [hh, ↓reduceIte]
        rw [markovPathLaw_gap_marginal π K a m h s]
        have hlast : h (Fin.last a) = y_init (Fin.last k) := by
          have hk := congrFun hh (Fin.last k)
          have hidx : (⟨m * k + r.1, by omega⟩ : Fin (a + 1)) = Fin.last a := by
            ext
            exact ha_def.symm
          simpa [proj1, hidx] using hk
        rw [hlast]
      · simp [hh]
    simp_rw [hgap]
    rw [← Finset.sum_mul]
    have hfirst :
        (∑ h : Fin (a + 1) → S,
          if proj1 h = y_init then (markovPathLaw π K (a + 1)).mass h else 0) =
        (markovPathLaw π ⟨nStepKernel K m⟩ (k + 1)).mass y_init := by
      rw [← ih, hsub1]
      unfold pushforwardLaw
      dsimp only
      apply Finset.sum_congr rfl
      intro h _
      by_cases hh : proj1 h = y_init <;> simp [hh]
    rw [hfirst, ← hy_snoc]
    exact (markovPathLaw_snoc π ⟨nStepKernel K m⟩ k y_init s).symm

private theorem prefixMass_markovPathLaw (π : Law S) (L : MarkovKernel S)
    {K_eff : ℕ} (b : Fin K_eff) (h : Fin b.1 → S) :
    prefixMass (markovPathLaw π L K_eff) b h = (markovPathLaw π L b.1).mass h := by
  classical
  have htr :
      prefixMass (markovPathLaw π L K_eff) b h =
      (pushforwardLaw (markovPathLaw π L K_eff) (truncProj b.1 K_eff (le_of_lt b.2))).mass h := by
    unfold prefixMass pushforwardLaw truncProj
    dsimp only
    apply Finset.sum_congr rfl
    intro x _
    have hiff :
        (∀ j : Fin b.1, x ⟨j.1, Nat.lt_trans j.2 b.2⟩ = h j) ↔
          (fun j : Fin b.1 => x ⟨j.1, Nat.lt_of_lt_of_le j.2 (le_of_lt b.2)⟩) = h := by
      constructor
      · intro hall
        exact funext hall
      · intro heq j
        exact congrFun heq j
    by_cases hp : ∀ j : Fin b.1, x ⟨j.1, Nat.lt_trans j.2 b.2⟩ = h j
    · simp [hp]
    · have hp' : ¬ (fun j : Fin b.1 => x ⟨j.1, Nat.lt_of_lt_of_le j.2 (le_of_lt b.2)⟩) = h :=
        fun heq => hp (hiff.mpr heq)
      simp [hp, hp']
  rw [htr, pushforwardLaw_truncProj_markovPathLaw]

private theorem prefixMassStep_markovPathLaw (π : Law S) (L : MarkovKernel S)
    {K_eff : ℕ} (b : Fin K_eff) (h : Fin b.1 → S) (s : S) :
    prefixMassStep (markovPathLaw π L K_eff) b h s =
      (markovPathLaw π L (b.1 + 1)).mass (snocVec h s) := by
  classical
  have htr :
      prefixMassStep (markovPathLaw π L K_eff) b h s =
      (pushforwardLaw (markovPathLaw π L K_eff)
        (truncProj (b.1 + 1) K_eff b.2)).mass (snocVec h s) := by
    unfold prefixMassStep pushforwardLaw truncProj
    dsimp only
    apply Finset.sum_congr rfl
    intro x _
    have hiff :
        ((∀ j : Fin b.1, x ⟨j.1, Nat.lt_trans j.2 b.2⟩ = h j) ∧ x b = s) ↔
          (fun j : Fin (b.1 + 1) => x ⟨j.1, Nat.lt_of_lt_of_le j.2 b.2⟩) = snocVec h s := by
      constructor
      · rintro ⟨hall, hxb⟩
        funext j
        refine Fin.lastCases ?_ ?_ j
        · have hb : (⟨b.1, Nat.lt_of_lt_of_le (Fin.last b.1).2 b.2⟩ : Fin K_eff) = b :=
            Fin.ext rfl
          simpa [hb, snocVec_last] using hxb
        · intro j'
          simpa [snocVec_castSucc] using hall j'
      · intro heq
        refine ⟨fun j => ?_, ?_⟩
        · have hj := congrFun heq j.castSucc
          simpa [snocVec_castSucc] using hj
        · have hl := congrFun heq (Fin.last b.1)
          have hb : (⟨b.1, Nat.lt_of_lt_of_le (Fin.last b.1).2 b.2⟩ : Fin K_eff) = b :=
            Fin.ext rfl
          simpa [hb, snocVec_last] using hl
    by_cases hp : (∀ j : Fin b.1, x ⟨j.1, Nat.lt_trans j.2 b.2⟩ = h j) ∧ x b = s
    · simp [hp, hiff.mp hp]
    · have hp' : ¬ (fun j : Fin (b.1 + 1) => x ⟨j.1, Nat.lt_of_lt_of_le j.2 b.2⟩) =
          snocVec h s := fun heq => hp (hiff.mpr heq)
      simp [hp, hp']
  rw [htr, pushforwardLaw_truncProj_markovPathLaw]

private theorem markovPathLaw_beta_step {π : Law S} {L : MarkovKernel S} {β : ℝ}
    (hβ : 0 ≤ β) (htv : ∀ s : S, totalVariation (L.step s) π ≤ β) :
    ∀ (n : ℕ) (h : Fin n → S),
      (1 / 2 : ℝ) * ∑ s : S,
        |(markovPathLaw π L (n + 1)).mass (snocVec h s) -
          (markovPathLaw π L n).mass h * π.mass s| ≤
      β * (markovPathLaw π L n).mass h
  | 0, h => by
    have h1 : ∀ s : S, (markovPathLaw π L 1).mass (snocVec h s) = π.mass s := by
      intro s
      have h0 : snocVec h s 0 = s := by
        change snocVec h s (Fin.last 0) = s
        exact snocVec_last h s
      simp [markovPathLaw, markovPathMass, h0]
    have h0 : (markovPathLaw π L 0).mass h = 1 := rfl
    simp_rw [h1, h0]
    simpa using hβ
  | k + 1, h => by
    have hsnoc : ∀ s : S,
        (markovPathLaw π L (k + 2)).mass (snocVec h s) =
        (markovPathLaw π L (k + 1)).mass h * (L.step (h (Fin.last k))).mass s :=
      fun s => markovPathLaw_snoc π L k h s
    have hcalc :
        (1 / 2 : ℝ) * ∑ s : S,
          |(markovPathLaw π L (k + 2)).mass (snocVec h s) -
            (markovPathLaw π L (k + 1)).mass h * π.mass s| =
        (markovPathLaw π L (k + 1)).mass h *
          totalVariation (L.step (h (Fin.last k))) π := by
      simp_rw [hsnoc, ← mul_sub, abs_mul,
        abs_of_nonneg ((markovPathLaw π L (k + 1)).nonneg h), ← Finset.mul_sum]
      unfold totalVariation
      ring
    rw [hcalc]
    have hle := mul_le_mul_of_nonneg_left (htv (h (Fin.last k)))
      ((markovPathLaw π L (k + 1)).nonneg h)
    linarith

theorem markovPathLaw_hasSeqBetaMixing {π : Law S} {L : MarkovKernel S} {β : ℝ}
    (hβ : 0 ≤ β) (hstat : IsStationary L π)
    (htv : ∀ s : S, totalVariation (L.step s) π ≤ β) (K_eff : ℕ) :
    HasSeqBetaMixing (markovPathLaw π L K_eff) β := by
  intro b h
  rw [markovPathLaw_stationary_marginal hstat b, prefixMass_markovPathLaw]
  simp_rw [prefixMassStep_markovPathLaw]
  exact markovPathLaw_beta_step hβ htv b.1 h

theorem markovPathLaw_stride_beta_mixing {π : Law S} {K : MarkovKernel S} {η : ℝ}
    (hstat : IsStationary K π) (hdoeb : HasDoeblinContraction K π η)
    {m K_eff : ℕ} (r : Fin m) :
    HasSeqBetaMixing (subchainLaw (markovPathLaw π K (m * K_eff)) r) (η ^ m) := by
  rw [subchainLaw_markovPathLaw hstat r K_eff]
  exact markovPathLaw_hasSeqBetaMixing (L := ⟨nStepKernel K m⟩) (pow_nonneg hdoeb.1 m)
    (nStepKernel_stationary hstat m)
    (fun s => doeblin_nStep_tv_le hstat hdoeb m s) K_eff

private theorem iid_snoc_mass (π : Law S) (k : ℕ) (h : Fin k → S) (s : S) :
    (iid π (k + 1)).mass (snocVec h s) = (iid π k).mass h * π.mass s := by
  unfold iid
  dsimp only
  rw [Fin.prod_univ_castSucc]
  simp [snocVec_castSucc, snocVec_last]

theorem markovPathLaw_one_eq_iid (π : Law S) (L : MarkovKernel S) :
    markovPathLaw π L 1 = iid π 1 := by
  apply law_ext
  intro x
  simp [markovPathLaw, markovPathMass, iid]

theorem markovPathLaw_tv_iid_one (π : Law S) (L : MarkovKernel S) :
    totalVariation (markovPathLaw π L 1) (iid π 1) = 0 := by
  rw [markovPathLaw_one_eq_iid]
  unfold totalVariation
  simp

theorem markovPathLaw_tv_iid_le {π : Law S} {L : MarkovKernel S} {β : ℝ}
    (htv : ∀ s : S, totalVariation (L.step s) π ≤ β) :
    ∀ K_eff : ℕ,
      totalVariation (markovPathLaw π L K_eff) (iid π K_eff) ≤ ((K_eff - 1 : ℕ) : ℝ) * β
  | 0 => by
    unfold totalVariation
    have h0 : ∀ x : Fin 0 → S,
        |(markovPathLaw π L 0).mass x - (iid π 0).mass x| = 0 := by
      intro x
      simp [markovPathLaw, markovPathMass, iid]
    simp_rw [h0]
    simp
  | 1 => by
    rw [markovPathLaw_tv_iid_one]
    simp
  | k + 2 => by
    have ih := markovPathLaw_tv_iid_le htv (k + 1)
    unfold totalVariation
    rw [sum_pi_fin_succ]
    have htri : ∀ (h : Fin (k + 1) → S) (s : S),
        |(markovPathLaw π L (k + 2)).mass (snocVec h s) -
            (iid π (k + 2)).mass (snocVec h s)| ≤
        (markovPathLaw π L (k + 1)).mass h * |(L.step (h (Fin.last k))).mass s - π.mass s| +
        |(markovPathLaw π L (k + 1)).mass h - (iid π (k + 1)).mass h| * π.mass s := by
      intro h s
      rw [markovPathLaw_snoc, iid_snoc_mass]
      have hdecomp :
          (markovPathLaw π L (k + 1)).mass h * (L.step (h (Fin.last k))).mass s -
            (iid π (k + 1)).mass h * π.mass s =
          (markovPathLaw π L (k + 1)).mass h * ((L.step (h (Fin.last k))).mass s - π.mass s) +
          ((markovPathLaw π L (k + 1)).mass h - (iid π (k + 1)).mass h) * π.mass s := by
        ring
      rw [hdecomp]
      calc
        |(markovPathLaw π L (k + 1)).mass h * ((L.step (h (Fin.last k))).mass s - π.mass s) +
            ((markovPathLaw π L (k + 1)).mass h - (iid π (k + 1)).mass h) * π.mass s|
            ≤ |(markovPathLaw π L (k + 1)).mass h *
                ((L.step (h (Fin.last k))).mass s - π.mass s)| +
              |((markovPathLaw π L (k + 1)).mass h - (iid π (k + 1)).mass h) * π.mass s| :=
              abs_add_le _ _
        _ = (markovPathLaw π L (k + 1)).mass h * |(L.step (h (Fin.last k))).mass s - π.mass s| +
              |(markovPathLaw π L (k + 1)).mass h - (iid π (k + 1)).mass h| * π.mass s := by
              rw [abs_mul, abs_mul,
                abs_of_nonneg ((markovPathLaw π L (k + 1)).nonneg h),
                abs_of_nonneg (π.nonneg s)]
    have hsum :
        (∑ h : Fin (k + 1) → S, ∑ s : S,
          |(markovPathLaw π L (k + 2)).mass (snocVec h s) -
            (iid π (k + 2)).mass (snocVec h s)|) / 2 ≤
        β + totalVariation (markovPathLaw π L (k + 1)) (iid π (k + 1)) := by
      have h1 :
          ∑ h : Fin (k + 1) → S, ∑ s : S,
            |(markovPathLaw π L (k + 2)).mass (snocVec h s) -
              (iid π (k + 2)).mass (snocVec h s)| ≤
          (∑ h : Fin (k + 1) → S,
            (markovPathLaw π L (k + 1)).mass h *
              ∑ s : S, |(L.step (h (Fin.last k))).mass s - π.mass s|) +
          ∑ h : Fin (k + 1) → S,
            |(markovPathLaw π L (k + 1)).mass h - (iid π (k + 1)).mass h| := by
        calc
          ∑ h : Fin (k + 1) → S, ∑ s : S,
              |(markovPathLaw π L (k + 2)).mass (snocVec h s) -
                (iid π (k + 2)).mass (snocVec h s)|
              ≤ ∑ h : Fin (k + 1) → S, ∑ s : S,
                  ((markovPathLaw π L (k + 1)).mass h *
                      |(L.step (h (Fin.last k))).mass s - π.mass s| +
                    |(markovPathLaw π L (k + 1)).mass h -
                      (iid π (k + 1)).mass h| * π.mass s) :=
                Finset.sum_le_sum fun h _ => Finset.sum_le_sum fun s _ => htri h s
          _ = (∑ h : Fin (k + 1) → S,
                (markovPathLaw π L (k + 1)).mass h *
                  ∑ s : S, |(L.step (h (Fin.last k))).mass s - π.mass s|) +
              ∑ h : Fin (k + 1) → S,
                |(markovPathLaw π L (k + 1)).mass h - (iid π (k + 1)).mass h| := by
                simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, π.total, mul_one]
      have h2 :
          (∑ h : Fin (k + 1) → S,
            (markovPathLaw π L (k + 1)).mass h *
              ∑ s : S, |(L.step (h (Fin.last k))).mass s - π.mass s|) ≤ 2 * β := by
        calc
          ∑ h : Fin (k + 1) → S,
              (markovPathLaw π L (k + 1)).mass h *
                ∑ s : S, |(L.step (h (Fin.last k))).mass s - π.mass s|
              ≤ ∑ h : Fin (k + 1) → S,
                  (markovPathLaw π L (k + 1)).mass h * (2 * β) := by
                refine Finset.sum_le_sum fun h _ =>
                  mul_le_mul_of_nonneg_left ?_ ((markovPathLaw π L (k + 1)).nonneg h)
                have htv' := htv (h (Fin.last k))
                unfold totalVariation at htv'
                linarith
          _ = 2 * β := by
                rw [← Finset.sum_mul, (markovPathLaw π L (k + 1)).total, one_mul]
      unfold totalVariation
      linarith
    have hcast : ((k + 2 - 1 : ℕ) : ℝ) * β = β + ((k + 1 - 1 : ℕ) : ℝ) * β := by
      have hk1 : k + 2 - 1 = k + 1 := rfl
      have hk0 : k + 1 - 1 = k := rfl
      rw [hk1, hk0]
      push_cast
      ring
    linarith

theorem markovPathLaw_stride_tv_iid_le {π : Law S} {K : MarkovKernel S} {η : ℝ}
    (hstat : IsStationary K π) (hdoeb : HasDoeblinContraction K π η)
    {m K_eff : ℕ} (r : Fin m) :
    totalVariation (subchainLaw (markovPathLaw π K (m * K_eff)) r) (iid π K_eff) ≤
      ((K_eff - 1 : ℕ) : ℝ) * η ^ m := by
  rw [subchainLaw_markovPathLaw hstat r K_eff]
  exact markovPathLaw_tv_iid_le (L := ⟨nStepKernel K m⟩)
    (fun s => doeblin_nStep_tv_le hstat hdoeb m s) K_eff

theorem markovPathLaw_stride_tv_iid_le_all {π : Law S} {K : MarkovKernel S} {η : ℝ}
    (hstat : IsStationary K π) (hdoeb : HasDoeblinContraction K π η)
    {m K_eff : ℕ} (hm : 0 < m) :
    Nonempty (Fin m) ∧
    ∀ r : Fin m,
      totalVariation (subchainLaw (markovPathLaw π K (m * K_eff)) r) (iid π K_eff) ≤
        ((K_eff - 1 : ℕ) : ℝ) * η ^ m :=
  ⟨⟨⟨0, hm⟩⟩, fun r => markovPathLaw_stride_tv_iid_le hstat hdoeb r⟩

noncomputable def recombDeltaLD (ρ Δx : ℝ) (m K_eff : ℕ) : ℝ :=
  (K_eff : ℝ) * Real.exp (-ρ * (m : ℝ) * Δx)

noncomputable def recombDeltaLDTight (ρ Δx : ℝ) (m K_eff : ℕ) : ℝ :=
  ((K_eff - 1 : ℕ) : ℝ) * Real.exp (-ρ * (m : ℝ) * Δx)

theorem recombDeltaLDTight_le_recombDeltaLD (ρ Δx : ℝ) (m K_eff : ℕ) :
    recombDeltaLDTight ρ Δx m K_eff ≤ recombDeltaLD ρ Δx m K_eff := by
  unfold recombDeltaLDTight recombDeltaLD
  have hnat : ((K_eff - 1 : ℕ) : ℝ) ≤ (K_eff : ℝ) := by
    exact_mod_cast Nat.sub_le K_eff 1
  exact mul_le_mul_of_nonneg_right hnat (Real.exp_pos _).le

theorem recombDeltaLDTight_strict_contraction {ρ Δx : ℝ} (hρ : 0 < ρ) (hΔ : 0 < Δx)
    {m K_eff : ℕ} (hm : 0 < m) (hK : 2 ≤ K_eff) :
    recombDeltaLDTight ρ Δx m K_eff < ((K_eff - 1 : ℕ) : ℝ) := by
  unfold recombDeltaLDTight
  have hKpos : (0 : ℝ) < ((K_eff - 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < K_eff - 1)
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hexp : Real.exp (-ρ * (m : ℝ) * Δx) < 1 := by
    rw [Real.exp_lt_one_iff]
    nlinarith [mul_pos hρ hmpos]
  nlinarith

theorem renewalReset_stride_tv_iid_le_tight (ρ Δx : ℝ) (hρ : 0 ≤ ρ) (hΔ : 0 ≤ Δx)
    (π : Law S) {m K_eff : ℕ} (r : Fin m) :
    totalVariation
        (subchainLaw (markovPathLaw π (renewalResetKernel ρ Δx hρ hΔ π) (m * K_eff)) r)
        (iid π K_eff) ≤
      recombDeltaLDTight ρ Δx m K_eff := by
  have h := markovPathLaw_stride_tv_iid_le
    (renewalResetKernel_stationary ρ Δx hρ hΔ π)
    (renewalResetKernel_doeblin ρ Δx hρ hΔ π) (K_eff := K_eff) r
  refine h.trans_eq ?_
  unfold recombDeltaLDTight
  congr 1
  rw [← Real.exp_nat_mul]
  congr 1
  ring

theorem renewalReset_stride_tv_iid_le_all {m K_eff : ℕ} (hm : 0 < m)
    (ρ Δx : ℝ) (hρ : 0 ≤ ρ) (hΔ : 0 ≤ Δx) (π : Law S) :
    Nonempty (Fin m) ∧
    ∀ r : Fin m,
      totalVariation
          (subchainLaw (markovPathLaw π (renewalResetKernel ρ Δx hρ hΔ π) (m * K_eff)) r)
          (iid π K_eff) ≤
        recombDeltaLDTight ρ Δx m K_eff :=
  ⟨⟨⟨0, hm⟩⟩, fun r => renewalReset_stride_tv_iid_le_tight ρ Δx hρ hΔ π r⟩

theorem renewalReset_stride_tv_iid_le (ρ Δx : ℝ) (hρ : 0 ≤ ρ) (hΔ : 0 ≤ Δx)
    (π : Law S) {m K_eff : ℕ} (r : Fin m) :
    totalVariation
        (subchainLaw (markovPathLaw π (renewalResetKernel ρ Δx hρ hΔ π) (m * K_eff)) r)
        (iid π K_eff) ≤
      recombDeltaLD ρ Δx m K_eff :=
  (renewalReset_stride_tv_iid_le_tight ρ Δx hρ hΔ π r).trans
    (recombDeltaLDTight_le_recombDeltaLD ρ Δx m K_eff)

theorem smcPrime_stride_tv_iid_le (ρ Δx : ℝ) (hρ : 0 ≤ ρ) (hΔ : 0 ≤ Δx)
    (π : Law S) {m K_eff : ℕ} (r : Fin m) :
    totalVariation
        (subchainLaw (markovPathLaw π (smcPrimeKernel ρ Δx hρ hΔ π) (m * K_eff)) r)
        (iid π K_eff) ≤
      recombDeltaLD ρ Δx m K_eff :=
  renewalReset_stride_tv_iid_le ρ Δx hρ hΔ π r

theorem renewalReset_stride_evalue_sound {m K_eff : ℕ} (hm : 0 < m)
    (ρ Δx : ℝ) (hρ : 0 ≤ ρ) (hΔ : 0 ≤ Δx) (π : Law S)
    {M : ℝ} (hM : 0 ≤ M) (E : Fin (m * K_eff) → S → ℝ)
    (hBound : ∀ (i : Fin (m * K_eff)) (s : S), 0 ≤ E i s ∧ E i s ≤ M)
    (hMean : ∀ i : Fin (m * K_eff), rejection π (E i) ≤ 1) :
    let P := markovPathLaw π (renewalResetKernel ρ Δx hρ hΔ π) (m * K_eff)
    let β := Real.exp (-ρ * (m : ℝ) * Δx)
    (∀ x, 0 ≤ betaMixingStrideEValue m K_eff M β E x) ∧
    rejection P (betaMixingStrideEValue m K_eff M β E) ≤ 1 ∧
    ∀ {α : ℝ}, 0 < α →
      probability P (fun x => 1 / α ≤ betaMixingStrideEValue m K_eff M β E x) ≤ α := by
  have hβ_nonneg : 0 ≤ Real.exp (-ρ * (m : ℝ) * Δx) := (Real.exp_pos _).le
  have hβ_eq : (Real.exp (-(ρ * Δx))) ^ m = Real.exp (-ρ * (m : ℝ) * Δx) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hMix : ∀ r : Fin m,
      HasSeqBetaMixing
        (subchainLaw (markovPathLaw π (renewalResetKernel ρ Δx hρ hΔ π) (m * K_eff)) r)
        (Real.exp (-ρ * (m : ℝ) * Δx)) := by
    intro r
    rw [← hβ_eq]
    exact markovPathLaw_stride_beta_mixing
      (renewalResetKernel_stationary ρ Δx hρ hΔ π)
      (renewalResetKernel_doeblin ρ Δx hρ hΔ π) r
  have hMean' : ∀ i : Fin (m * K_eff),
      rejection
        (coordMarginal (markovPathLaw π (renewalResetKernel ρ Δx hρ hΔ π) (m * K_eff)) i)
        (E i) ≤ 1 := by
    intro i
    rw [markovPathLaw_stationary_marginal (renewalResetKernel_stationary ρ Δx hρ hΔ π) i]
    exact hMean i
  exact beta_mixing_stride_thinned_evalue_valid hm
    (markovPathLaw π (renewalResetKernel ρ Δx hρ hΔ π) (m * K_eff))
    hM hβ_nonneg E hMix hBound hMean'

theorem recombining_genome_stride_evalue_sound {m K_eff : ℕ} (hm : 0 < m)
    (ρ Δx : ℝ) (hρ : 0 ≤ ρ) (hΔ : 0 ≤ Δx) (π : Law S)
    {M : ℝ} (hM : 0 ≤ M) (E : Fin (m * K_eff) → S → ℝ)
    (hBound : ∀ (i : Fin (m * K_eff)) (s : S), 0 ≤ E i s ∧ E i s ≤ M)
    (hMean : ∀ i : Fin (m * K_eff), rejection π (E i) ≤ 1) :
    let P := markovPathLaw π (smcPrimeKernel ρ Δx hρ hΔ π) (m * K_eff)
    let β := Real.exp (-ρ * (m : ℝ) * Δx)
    (∀ x, 0 ≤ betaMixingStrideEValue m K_eff M β E x) ∧
    rejection P (betaMixingStrideEValue m K_eff M β E) ≤ 1 ∧
    ∀ {α : ℝ}, 0 < α →
      probability P (fun x => 1 / α ≤ betaMixingStrideEValue m K_eff M β E x) ≤ α :=
  renewalReset_stride_evalue_sound hm ρ Δx hρ hΔ π hM E hBound hMean

theorem renewalReset_stride_confidence_set_sound {Θ : Type*} {m K_eff : ℕ} (hm : 0 < m)
    (ρ Δx : ℝ) (hρ : 0 ≤ ρ) (hΔ : 0 ≤ Δx) (π : Law S)
    {M : ℝ} (hM : 0 ≤ M) (E : Θ → Fin (m * K_eff) → S → ℝ) (θ₀ : Θ)
    (hBound : ∀ (i : Fin (m * K_eff)) (s : S), 0 ≤ E θ₀ i s ∧ E θ₀ i s ≤ M)
    (hMean : ∀ i : Fin (m * K_eff), rejection π (E θ₀ i) ≤ 1)
    {α : ℝ} (hα : 0 < α) :
    let P := markovPathLaw π (renewalResetKernel ρ Δx hρ hΔ π) (m * K_eff)
    let β := Real.exp (-ρ * (m : ℝ) * Δx)
    1 - α ≤ probability P (fun x =>
      θ₀ ∈ possibilitySet (fun θ => betaMixingStrideEValue m K_eff M β (E θ)) α x) := by
  have h := renewalReset_stride_evalue_sound hm ρ Δx hρ hΔ π hM (E θ₀) hBound hMean
  exact correlated_confidence_set_soundness
    (markovPathLaw π (renewalResetKernel ρ Δx hρ hΔ π) (m * K_eff))
    (fun θ => betaMixingStrideEValue m K_eff M (Real.exp (-ρ * (m : ℝ) * Δx)) (E θ))
    θ₀ h.1 h.2.1 hα

theorem recombining_genome_stride_confidence_set_sound {Θ : Type*} {m K_eff : ℕ} (hm : 0 < m)
    (ρ Δx : ℝ) (hρ : 0 ≤ ρ) (hΔ : 0 ≤ Δx) (π : Law S)
    {M : ℝ} (hM : 0 ≤ M) (E : Θ → Fin (m * K_eff) → S → ℝ) (θ₀ : Θ)
    (hBound : ∀ (i : Fin (m * K_eff)) (s : S), 0 ≤ E θ₀ i s ∧ E θ₀ i s ≤ M)
    (hMean : ∀ i : Fin (m * K_eff), rejection π (E θ₀ i) ≤ 1)
    {α : ℝ} (hα : 0 < α) :
    let P := markovPathLaw π (smcPrimeKernel ρ Δx hρ hΔ π) (m * K_eff)
    let β := Real.exp (-ρ * (m : ℝ) * Δx)
    1 - α ≤ probability P (fun x =>
      θ₀ ∈ possibilitySet (fun θ => betaMixingStrideEValue m K_eff M β (E θ)) α x) :=
  renewalReset_stride_confidence_set_sound hm ρ Δx hρ hΔ π hM E θ₀ hBound hMean hα

theorem renewalResetCompositeBudgetTight {m K_eff : ℕ}
    (ρ Δx : ℝ) (hρ : 0 ≤ ρ) (hΔ : 0 ≤ Δx)
    (π_ped : Law S) (r : Fin m)
    (P_iid : Law (Fin K_eff → S)) {Δ_ped : ℝ}
    (hPed : totalVariation (iid π_ped K_eff) P_iid ≤ Δ_ped) :
    CompositeBudget
      (subchainLaw (markovPathLaw π_ped (renewalResetKernel ρ Δx hρ hΔ π_ped) (m * K_eff)) r)
      (iid π_ped K_eff)
      P_iid
      (recombDeltaLDTight ρ Δx m K_eff)
      Δ_ped where
  tv_ld := renewalReset_stride_tv_iid_le_tight ρ Δx hρ hΔ π_ped r
  tv_ped := hPed

theorem renewalReset_composite_budget_tight {Θ : Type*} {m K_eff : ℕ}
    (ρ Δx : ℝ) (hρ : 0 ≤ ρ) (hΔ : 0 ≤ Δx)
    (π_ped : Law S) (r : Fin m)
    (P_iid : Law (Fin K_eff → S)) {Δ_ped α : ℝ}
    (hPed : totalVariation (iid π_ped K_eff) P_iid ≤ Δ_ped)
    (E : Θ → (Fin K_eff → S) → ℝ) (θ₀ : Θ)
    (hNonneg : ∀ x, 0 ≤ E θ₀ x)
    (hMean : rejection P_iid (E θ₀) ≤ 1)
    (hα : recombDeltaLDTight ρ Δx m K_eff + Δ_ped < α) :
    1 - α ≤ probability
      (subchainLaw (markovPathLaw π_ped (renewalResetKernel ρ Δx hρ hΔ π_ped) (m * K_eff)) r)
      (fun x => θ₀ ∈ possibilitySet E (α - (recombDeltaLDTight ρ Δx m K_eff + Δ_ped)) x) :=
  correlated_confidence_set_soundness_composite_budget
    (renewalResetCompositeBudgetTight ρ Δx hρ hΔ π_ped r P_iid hPed)
    E θ₀ hNonneg hMean hα

theorem recombiningGenomeCompositeBudget {m K_eff : ℕ}
    (ρ Δx : ℝ) (hρ : 0 ≤ ρ) (hΔ : 0 ≤ Δx)
    (π_ped : Law S) (r : Fin m)
    (P_iid : Law (Fin K_eff → S)) {Δ_ped : ℝ}
    (hPed : totalVariation (iid π_ped K_eff) P_iid ≤ Δ_ped) :
    CompositeBudget
      (subchainLaw (markovPathLaw π_ped (smcPrimeKernel ρ Δx hρ hΔ π_ped) (m * K_eff)) r)
      (iid π_ped K_eff)
      P_iid
      (recombDeltaLD ρ Δx m K_eff)
      Δ_ped where
  tv_ld := smcPrime_stride_tv_iid_le ρ Δx hρ hΔ π_ped r
  tv_ped := hPed

theorem recombining_genome_composite_budget {Θ : Type*} {m K_eff : ℕ}
    (ρ Δx : ℝ) (hρ : 0 ≤ ρ) (hΔ : 0 ≤ Δx)
    (π_ped : Law S) (r : Fin m)
    (P_iid : Law (Fin K_eff → S)) {Δ_ped α : ℝ}
    (hPed : totalVariation (iid π_ped K_eff) P_iid ≤ Δ_ped)
    (E : Θ → (Fin K_eff → S) → ℝ) (θ₀ : Θ)
    (hNonneg : ∀ x, 0 ≤ E θ₀ x)
    (hMean : rejection P_iid (E θ₀) ≤ 1)
    (hα : recombDeltaLD ρ Δx m K_eff + Δ_ped < α) :
    1 - α ≤ probability
      (subchainLaw (markovPathLaw π_ped (smcPrimeKernel ρ Δx hρ hΔ π_ped) (m * K_eff)) r)
      (fun x => θ₀ ∈ possibilitySet E (α - (recombDeltaLD ρ Δx m K_eff + Δ_ped)) x) :=
  correlated_confidence_set_soundness_composite_budget
    (recombiningGenomeCompositeBudget ρ Δx hρ hΔ π_ped r P_iid hPed)
    E θ₀ hNonneg hMean hα

end MarkovPathLawAndConstructiveBudget

end Rhone.Statistics.InformationLimits
