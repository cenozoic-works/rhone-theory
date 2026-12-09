/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Statistics.InformationLimits.PedigreeBreakdown

/-! # Unconditional diploid random pedigree dichotomy and multi-locus coupling -/

@[expose] public section

open scoped BigOperators
open Filter Topology

namespace Rhone.Statistics.InformationLimits

open Rhone.Statistics.DependenceBudget
open Rhone.Statistics.DependentPairedTest

section FiniteLawHelpers

variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]

noncomputable def uniformFinLaw (X : Type*) [Fintype X] [Nonempty X] : Law X where
  mass := fun _ => 1 / (Fintype.card X : ℝ)
  nonneg := fun _ => by positivity
  total := by
    have hpos : (Fintype.card X : ℝ) ≠ 0 := by
      exact_mod_cast Fintype.card_ne_zero
    simp [Finset.sum_const, nsmul_eq_mul, hpos]

noncomputable def prodFinLaw (P : Law α) (Q : Law β) : Law (α × β) where
  mass := fun p => P.mass p.1 * Q.mass p.2
  nonneg := fun p => mul_nonneg (P.nonneg p.1) (Q.nonneg p.2)
  total := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, Q.total, mul_one, P.total]

noncomputable def piFinLaw {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*}
    [∀ i, Fintype (X i)] (P : ∀ i, Law (X i)) : Law (∀ i, X i) where
  mass := fun f => ∏ i, (P i).mass (f i)
  nonneg := fun f => Finset.prod_nonneg fun i _ => (P i).nonneg (f i)
  total := by
    rw [← Fintype.prod_sum]
    simp [(P _).total]

noncomputable def pushforwardFinLaw [DecidableEq β] (P : Law α) (f : α → β) : Law β where
  mass := fun b => ∑ a : α, if f a = b then P.mass a else 0
  nonneg := fun b => Finset.sum_nonneg fun a _ => by
    split_ifs
    · exact P.nonneg a
    · exact le_rfl
  total := by
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    exact P.total

noncomputable def mixFinLaw (P : Law α) (K : α → Law β) : Law β where
  mass := fun b => ∑ a : α, P.mass a * (K a).mass b
  nonneg := fun b => Finset.sum_nonneg fun a _ => mul_nonneg (P.nonneg a) ((K a).nonneg b)
  total := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, (K _).total, mul_one]
    exact P.total

noncomputable def diracFinLaw [DecidableEq α] (a₀ : α) : Law α where
  mass := fun a => if a = a₀ then 1 else 0
  nonneg := fun a => by split_ifs <;> norm_num
  total := by simp

theorem law_mass_le_one (P : Law α) (a : α) : P.mass a ≤ 1 := by
  rw [← P.total]
  exact Finset.single_le_sum (fun x _ => P.nonneg x) (Finset.mem_univ a)

theorem totalVariation_comm (P Q : Law α) : totalVariation P Q = totalVariation Q P := by
  unfold totalVariation
  congr 1
  refine Finset.sum_congr rfl fun x _ => abs_sub_comm _ _

theorem totalVariation_dirac [DecidableEq α] (P : Law α) (a₀ : α) :
    totalVariation P (diracFinLaw a₀) = 1 - P.mass a₀ := by
  unfold totalVariation diracFinLaw
  have hsum :
      ∑ a : α, |P.mass a - if a = a₀ then 1 else 0| =
        |P.mass a₀ - 1| + ∑ a ∈ Finset.univ.erase a₀, |P.mass a - 0| := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a₀)]
    congr 1
    · simp
    · refine Finset.sum_congr rfl fun a ha => ?_
      have hne : a ≠ a₀ := (Finset.mem_erase.mp ha).1
      simp [hne]
  have herase :
      ∑ a ∈ Finset.univ.erase a₀, |P.mass a - 0| = 1 - P.mass a₀ := by
    have h1 :
        ∑ a ∈ Finset.univ.erase a₀, |P.mass a - 0| =
          ∑ a ∈ Finset.univ.erase a₀, P.mass a := by
      refine Finset.sum_congr rfl fun a _ => by
        rw [sub_zero, abs_of_nonneg (P.nonneg a)]
    rw [h1]
    have htot := P.total
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a₀)] at htot
    linarith
  have h0 : |P.mass a₀ - 1| = 1 - P.mass a₀ := by
    rw [abs_of_nonpos (by linarith [law_mass_le_one P a₀])]
    ring
  rw [hsum, h0, herase]
  ring

theorem rejection_pushforwardFinLaw [DecidableEq β] (P : Law α) (f : α → β) (φ : β → ℝ) :
    rejection (pushforwardFinLaw P f) φ = rejection P (fun a => φ (f a)) := by
  unfold rejection pushforwardFinLaw
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

theorem totalVariation_pushforward_le_prob_ne [DecidableEq β]
    (P : Law α) (f g : α → β) :
    totalVariation (pushforwardFinLaw P f) (pushforwardFinLaw P g) ≤
      probability P (fun a => f a ≠ g a) := by
  classical
  let Pf := pushforwardFinLaw P f
  let Pg := pushforwardFinLaw P g
  let φ : β → ℝ := fun b => if Pg.mass b ≤ Pf.mass b then 1 else 0
  have hzero : ∑ b : β, (Pf.mass b - Pg.mass b) = 0 := by
    rw [Finset.sum_sub_distrib, Pf.total, Pg.total, sub_self]
  have habs :
      ∑ b : β, |Pf.mass b - Pg.mass b| =
        2 * ∑ b : β, (if Pg.mass b ≤ Pf.mass b then Pf.mass b - Pg.mass b else 0) := by
    have h1 :
        ∑ b : β, (|Pf.mass b - Pg.mass b| + (Pf.mass b - Pg.mass b)) =
          2 * ∑ b : β, (if Pg.mass b ≤ Pf.mass b then Pf.mass b - Pg.mass b else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases h : Pg.mass b ≤ Pf.mass b
      · rw [ite_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]
        ring
      · rw [ite_eq_right h, abs_of_neg (sub_neg.mpr (lt_of_not_ge h))]
        ring
    rw [Finset.sum_add_distrib, hzero, add_zero] at h1
    exact h1
  have htv : totalVariation Pf Pg = rejection Pf φ - rejection Pg φ := by
    unfold totalVariation rejection
    rw [habs]
    have hsub :
        ∑ b : β, Pf.mass b * φ b - ∑ b : β, Pg.mass b * φ b =
          ∑ b : β, (if Pg.mass b ≤ Pf.mass b then Pf.mass b - Pg.mass b else 0) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases h : Pg.mass b ≤ Pf.mass b <;> simp [φ, h]
    rw [hsub]
    ring
  change totalVariation Pf Pg ≤ probability P (fun a => f a ≠ g a)
  rw [htv, rejection_pushforwardFinLaw P f φ, rejection_pushforwardFinLaw P g φ]
  unfold rejection probability
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  by_cases hfg : f a = g a
  · simp [hfg]
  · simp only [ite_eq_left hfg, ← mul_sub]
    have hdiff : φ (f a) - φ (g a) ≤ 1 := by
      dsimp only [φ]
      split_ifs <;> norm_num
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hdiff (P.nonneg a)

private theorem law_ext {P Q : Law α} (h : ∀ a, P.mass a = Q.mass a) : P = Q := by
  cases P
  cases Q
  congr 1
  funext a
  exact h a

theorem pushforwardFinLaw_comp_invol [DecidableEq β]
    (P : Law α) (f : α → β) (σ : α → α)
    (hinv : Function.Involutive σ) (hmass : ∀ a, P.mass (σ a) = P.mass a) :
    pushforwardFinLaw P (fun a => f (σ a)) = pushforwardFinLaw P f := by
  refine law_ext fun b => ?_
  dsimp only [pushforwardFinLaw]
  exact Fintype.sum_equiv (Equiv.ofBijective σ hinv.bijective) _ _ fun a => by
    simp [hmass a]

theorem probability_comp_invol
    (P : Law α) (E : α → Prop) (σ : α → α)
    (hinv : Function.Involutive σ) (hmass : ∀ a, P.mass (σ a) = P.mass a) :
    probability P (fun a => E (σ a)) = probability P E := by
  classical
  unfold probability
  exact Fintype.sum_equiv (Equiv.ofBijective σ hinv.bijective) _ _ fun a => by
    simp [hmass a]

theorem probability_exists_finset_le {ι : Type*} (s : Finset ι)
    (P : Law α) (A : ι → α → Prop) :
    probability P (fun a => ∃ i ∈ s, A i a) ≤ ∑ i ∈ s, probability P (A i) := by
  classical
  unfold probability
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun a _ => ?_
  by_cases h : ∃ i ∈ s, A i a
  · rw [ite_eq_left h]
    obtain ⟨i₀, hi₀, hA⟩ := h
    have hsingle : (if A i₀ a then P.mass a else 0) ≤
        ∑ i ∈ s, if A i a then P.mass a else 0 :=
      Finset.single_le_sum (f := fun i => if A i a then P.mass a else 0)
        (fun i _ => by split_ifs <;> [exact P.nonneg a; exact le_rfl]) hi₀
    simpa [hA] using hsingle
  · rw [ite_eq_right h]
    exact Finset.sum_nonneg fun i _ => by split_ifs <;> [exact P.nonneg a; exact le_rfl]

theorem probability_exists_le {ι : Type*} [Fintype ι]
    (P : Law α) (A : ι → α → Prop) :
    probability P (fun a => ∃ i : ι, A i a) ≤ ∑ i : ι, probability P (A i) := by
  have h := probability_exists_finset_le (Finset.univ : Finset ι) P A
  simpa using h

theorem probability_mixFinLaw (P : Law α) (K : α → Law β) (E : β → Prop) :
    probability (mixFinLaw P K) E = ∑ a : α, P.mass a * probability (K a) E := by
  classical
  unfold probability mixFinLaw
  have h1 :
      ∑ b : β, (if E b then ∑ a : α, P.mass a * (K a).mass b else 0) =
        ∑ b : β, ∑ a : α, P.mass a * (if E b then (K a).mass b else 0) := by
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hb : E b <;> simp [hb]
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]

theorem piFinLaw_expectation_product {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*}
    [∀ i, Fintype (X i)] (P : ∀ i, Law (X i)) (f : ∀ i, X i → ℝ) :
    rejection (piFinLaw P) (fun x => ∏ i, f i (x i)) = ∏ i, rejection (P i) (f i) := by
  simp only [rejection, piFinLaw, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i x => (P i).mass x * f i x)).symm

theorem probability_eq_rejection_dec {X : Type*} [Fintype X] (P : Law X)
    (E : X → Prop) [DecidablePred E] :
    probability P E = rejection P (fun x => if E x then 1 else 0) := by
  classical
  unfold probability rejection
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : E x <;> simp [hx]

theorem piFinLaw_expectation_coord {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : ι → Type*} [∀ i, Fintype (X i)] (P : ∀ i, Law (X i))
    (i : ι) (f : X i → ℝ) :
    rejection (piFinLaw P) (fun x => f (x i)) = rejection (P i) f := by
  have h := piFinLaw_expectation_product P
    (fun j x => if hji : j = i then f (hji ▸ x) else 1)
  have hlhs :
      (fun x : ∀ j, X j => ∏ j, if hji : j = i then f (hji ▸ x j) else 1) =
        fun x => f (x i) := by
    funext x
    rw [Finset.prod_eq_single i]
    · simp
    · intro j _ hji
      simp [hji]
    · intro hi
      exact (hi (Finset.mem_univ i)).elim
  rw [hlhs] at h
  rw [h, Finset.prod_eq_single i]
  · simp
  · intro j _ hji
    simp [hji, rejection, (P j).total]
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

theorem piFinLaw_expectation_two_coords {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : Type*} [Fintype X] (P : Law X) (i j : ι) (hij : i ≠ j) (f g : X → ℝ) :
    rejection (piFinLaw (fun _ : ι => P)) (fun x => f (x i) * g (x j)) =
      rejection P f * rejection P g := by
  have h := piFinLaw_expectation_product (fun _ : ι => P)
    (fun k x => (if k = i then f x else 1) * (if k = j then g x else 1))
  have hh : ∀ k : ι,
      rejection P (fun x => (if k = i then f x else 1) * (if k = j then g x else 1)) =
        (if k = i then rejection P f else 1) * (if k = j then rejection P g else 1) := by
    intro k
    by_cases hki : k = i <;> by_cases hkj : k = j <;> simp_all [rejection, P.total]
  simpa only [Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ite_true, hh]
    using h

def finHeadTailEquiv (X : Type*) (k : ℕ) : (Fin (k + 1) → X) ≃ X × (Fin k → X) where
  toFun f := (f 0, fun i => f i.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv f := by
    funext i
    refine Fin.cases ?_ ?_ i <;> simp
  right_inv p := by
    rcases p with ⟨a, b⟩
    ext
    · simp
    · simp

def finInitLastEquiv (X : Type*) (k : ℕ) : (Fin (k + 1) → X) ≃ (Fin k → X) × X where
  toFun f := (fun i => f i.castSucc, f (Fin.last k))
  invFun p := Fin.snoc p.1 p.2
  left_inv f := by
    funext i
    refine Fin.lastCases ?_ ?_ i <;> simp
  right_inv p := by
    rcases p with ⟨a, b⟩
    ext
    · simp
    · simp

def finSplitAtEquiv {X : Type*} {T : ℕ} (gp : Fin T) :
    (Fin T → X) ≃ X × ({j : Fin T // j ≠ gp} → X) where
  toFun f := (f gp, fun j => f j.1)
  invFun p j := if h : j = gp then p.1 else p.2 ⟨j, h⟩
  left_inv f := by
    funext j
    by_cases h : j = gp <;> simp [h]
  right_inv p := by
    rcases p with ⟨a, b⟩
    ext
    · simp
    · rename_i j
      simp [j.2]

end FiniteLawHelpers

section DiploidRandomPedigree

abbrev GenPedigree (V : Type*) (k : ℕ) : Type _ := Fin k → V → V × V

def parentSlot {V : Type*} (p : V × V) (b : Bool) : V :=
  if b then p.2 else p.1

noncomputable def parentPairLawSelfing (N : ℕ) (hN : 0 < N) : Law (Fin N × Fin N) where
  mass := fun _ => 1 / ((N : ℝ) * (N : ℝ))
  nonneg := fun _ => by positivity
  total := by
    have hpos : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_mul]
    field_simp [hpos]

noncomputable def parentPairLawMonoecy (N : ℕ) (hN : 2 ≤ N) : Law (Fin N × Fin N) where
  mass := fun p => if p.1 = p.2 then 0 else 1 / ((N : ℝ) * ((N : ℝ) - 1))
  nonneg := fun p => by
    have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    split_ifs
    · exact le_rfl
    · have h1 : (0 : ℝ) < (N : ℝ) - 1 := by linarith
      have h0 : (0 : ℝ) < (N : ℝ) := by linarith
      positivity
  total := by
    have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hN0 : (N : ℝ) ≠ 0 := by linarith
    have hNm1 : (N : ℝ) - 1 ≠ 0 := by linarith
    rw [Fintype.sum_prod_type]
    have hinner : ∀ m : Fin N,
        (∑ f : Fin N, if m = f then (0 : ℝ) else 1 / ((N : ℝ) * ((N : ℝ) - 1))) =
          1 / (N : ℝ) := by
      intro m
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m)]
      simp only [ite_true, zero_add]
      have hconst :
          ∑ f ∈ Finset.univ.erase m,
              (if m = f then (0 : ℝ) else 1 / ((N : ℝ) * ((N : ℝ) - 1))) =
            ∑ _f ∈ Finset.univ.erase m, 1 / ((N : ℝ) * ((N : ℝ) - 1)) := by
        refine Finset.sum_congr rfl fun f hf => ?_
        have hne : m ≠ f := Ne.symm (Finset.mem_erase.mp hf).1
        simp [hne]
      rw [hconst, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ m),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ N),
        Nat.cast_one]
      field_simp [hN0, hNm1]
    simp_rw [hinner]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hN0]

noncomputable def parentPairLawTwoSex (Nf Nm : ℕ) (hNf : 0 < Nf) (hNm : 0 < Nm) :
    Law ((Fin Nf ⊕ Fin Nm) × (Fin Nf ⊕ Fin Nm)) where
  mass := fun p =>
    match p with
    | (Sum.inl _, Sum.inr _) => 1 / ((Nf : ℝ) * (Nm : ℝ))
    | _ => 0
  nonneg := fun p => by
    cases p with
    | mk a b =>
      cases a <;> cases b <;> positivity
  total := by
    have hf : (Nf : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hNf)
    have hm : (Nm : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hNm)
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_sum_type, Finset.sum_const_zero, add_zero, zero_add,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hf, hm]

noncomputable def oneGenLaw {V : Type*} [Fintype V] [DecidableEq V] (parentLaw : Law (V × V)) :
    Law (V → V × V) :=
  piFinLaw fun _ : V => parentLaw

noncomputable def randomPedigreeLaw {V : Type*} [Fintype V] [DecidableEq V]
    (parentLaw : Law (V × V)) (k : ℕ) : Law (GenPedigree V k) :=
  iid (oneGenLaw parentLaw) k

theorem randomPedigreeLaw_mass_cons {V : Type*} [Fintype V] [DecidableEq V]
    (parentLaw : Law (V × V)) {k : ℕ} (G0 : V → V × V) (Gtail : GenPedigree V k) :
    (randomPedigreeLaw parentLaw (k + 1)).mass (Fin.cons G0 Gtail) =
      (oneGenLaw parentLaw).mass G0 * (randomPedigreeLaw parentLaw k).mass Gtail := by
  simp [randomPedigreeLaw, iid, Fin.prod_univ_succ]

theorem randomPedigreeLaw_mass_snoc {V : Type*} [Fintype V] [DecidableEq V]
    (parentLaw : Law (V × V)) {k : ℕ} (Ginit : GenPedigree V k) (Glast : V → V × V) :
    (randomPedigreeLaw parentLaw (k + 1)).mass (Fin.snoc Ginit Glast) =
      (randomPedigreeLaw parentLaw k).mass Ginit * (oneGenLaw parentLaw).mass Glast := by
  simp [randomPedigreeLaw, iid, Fin.prod_univ_castSucc]

def genAncestorsAux {V : Type*} [DecidableEq V] {k : ℕ}
    (G : GenPedigree V k) : (g : ℕ) → g ≤ k → Finset V → Finset V
  | 0, _, S => S
  | g + 1, hg, S =>
    (genAncestorsAux G g (Nat.le_of_succ_le hg) S).biUnion fun v =>
      {(G ⟨g, hg⟩ v).1, (G ⟨g, hg⟩ v).2}

def genAncestors {V : Type*} [DecidableEq V] {k : ℕ}
    (G : GenPedigree V k) (g : Fin (k + 1)) (S : Finset V) : Finset V :=
  genAncestorsAux G g.val (Nat.lt_succ_iff.mp g.isLt) S

theorem genAncestors_zero {V : Type*} [DecidableEq V] {k : ℕ}
    (G : GenPedigree V k) (S : Finset V) :
    genAncestors G 0 S = S :=
  rfl

theorem genAncestors_succ {V : Type*} [DecidableEq V] {k : ℕ}
    (G : GenPedigree V k) (g : Fin k) (S : Finset V) :
    genAncestors G g.succ S =
      (genAncestors G g.castSucc S).biUnion fun v => {(G g v).1, (G g v).2} :=
  rfl

theorem genAncestors_snoc_castSucc {V : Type*} [DecidableEq V] {k : ℕ}
    (Ginit : GenPedigree V k) (Glast : V → V × V) (g : Fin (k + 1)) (S : Finset V) :
    genAncestors (Fin.snoc Ginit Glast) g.castSucc S = genAncestors Ginit g S := by
  rcases g with ⟨gv, hgv⟩
  have hle : gv ≤ k := Nat.lt_succ_iff.mp hgv
  change genAncestorsAux (Fin.snoc Ginit Glast) gv (Nat.le_succ_of_le hle) S =
    genAncestorsAux Ginit gv hle S
  clear hgv
  induction gv with
  | zero => rfl
  | succ m ih =>
    have hm : m ≤ k := Nat.le_of_succ_le hle
    simp only [genAncestorsAux, ih hm]
    refine Finset.biUnion_congr rfl fun v _ => ?_
    have hidx : (⟨m, Nat.le_succ_of_le hle⟩ : Fin (k + 1)) = (⟨m, hle⟩ : Fin k).castSucc := rfl
    rw [hidx, Fin.snoc_castSucc]

theorem card_genAncestors_le {V : Type*} [DecidableEq V] {k : ℕ}
    (G : GenPedigree V k) (g : Fin (k + 1)) (S : Finset V) :
    (genAncestors G g S).card ≤ 2 ^ g.val * S.card := by
  refine Fin.induction ?_ ?_ g
  · simp [genAncestors_zero]
  · intro i ih
    rw [genAncestors_succ]
    calc
      ((genAncestors G i.castSucc S).biUnion fun v => {(G i v).1, (G i v).2}).card
          ≤ ∑ v ∈ genAncestors G i.castSucc S, ({(G i v).1, (G i v).2} : Finset V).card :=
            Finset.card_biUnion_le
      _ ≤ ∑ _v ∈ genAncestors G i.castSucc S, 2 := by
            refine Finset.sum_le_sum fun v _ => ?_
            exact (Finset.card_insert_le _ _).trans (by simp)
      _ = 2 * (genAncestors G i.castSucc S).card := by simp [mul_comm]
      _ ≤ 2 * (2 ^ i.val * S.card) := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ i.succ.val * S.card := by
            simp only [Fin.val_succ]
            ring

end DiploidRandomPedigree

section OneStepCoalescence

noncomputable def parentSlotMarginal {V : Type*} [Fintype V] [DecidableEq V]
    (parentLaw : Law (V × V)) (b : Bool) (w : V) : ℝ :=
  ∑ p : V × V, if parentSlot p b = w then parentLaw.mass p else 0

theorem parentSlotMarginal_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (parentLaw : Law (V × V)) (b : Bool) (w : V) :
    0 ≤ parentSlotMarginal parentLaw b w :=
  Finset.sum_nonneg fun p _ => by split_ifs <;> [exact parentLaw.nonneg p; exact le_rfl]

theorem sum_parentSlotMarginal {V : Type*} [Fintype V] [DecidableEq V]
    (parentLaw : Law (V × V)) (b : Bool) :
    ∑ w : V, parentSlotMarginal parentLaw b w = 1 := by
  unfold parentSlotMarginal
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  exact parentLaw.total

theorem parentSlotMarginal_selfing (N : ℕ) (hN : 0 < N) (b : Bool) (w : Fin N) :
    parentSlotMarginal (parentPairLawSelfing N hN) b w = 1 / (N : ℝ) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  unfold parentSlotMarginal parentPairLawSelfing parentSlot
  rw [Fintype.sum_prod_type]
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [Finset.sum_eq_single w]
    · simp only [ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hN0]
    · intro x _ hxw
      simp [hxw]
    · intro hw
      exact (hw (Finset.mem_univ w)).elim
  · simp only [↓reduceIte, Finset.sum_ite_eq', Finset.mem_univ, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hN0]

theorem parentSlotMarginal_monoecy (N : ℕ) (hN : 2 ≤ N) (b : Bool) (w : Fin N) :
    parentSlotMarginal (parentPairLawMonoecy N hN) b w = 1 / (N : ℝ) := by
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN0 : (N : ℝ) ≠ 0 := by linarith
  have hNm1 : (N : ℝ) - 1 ≠ 0 := by linarith
  unfold parentSlotMarginal parentPairLawMonoecy parentSlot
  rw [Fintype.sum_prod_type]
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [Finset.sum_eq_single w]
    · simp only [ite_true]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ w)]
      simp only [ite_true, zero_add]
      have hconst :
          ∑ f ∈ Finset.univ.erase w,
              (if w = f then (0 : ℝ) else 1 / ((N : ℝ) * ((N : ℝ) - 1))) =
            ∑ _f ∈ Finset.univ.erase w, 1 / ((N : ℝ) * ((N : ℝ) - 1)) := by
        refine Finset.sum_congr rfl fun f hf => ?_
        have hne : w ≠ f := Ne.symm (Finset.mem_erase.mp hf).1
        simp [hne]
      rw [hconst, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ w),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ N),
        Nat.cast_one]
      field_simp [hN0, hNm1]
    · intro x _ hxw
      simp [hxw]
    · intro hw
      exact (hw (Finset.mem_univ w)).elim
  · simp only [↓reduceIte, Finset.sum_ite_eq', Finset.mem_univ]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ w)]
    simp only [ite_true, zero_add]
    have hconst :
        ∑ m ∈ Finset.univ.erase w,
            (if m = w then (0 : ℝ) else 1 / ((N : ℝ) * ((N : ℝ) - 1))) =
          ∑ _m ∈ Finset.univ.erase w, 1 / ((N : ℝ) * ((N : ℝ) - 1)) := by
      refine Finset.sum_congr rfl fun m hm => ?_
      have hne : m ≠ w := (Finset.mem_erase.mp hm).1
      simp [hne]
    rw [hconst, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ w),
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ N),
      Nat.cast_one]
    field_simp [hN0, hNm1]

theorem parentSlotMarginal_twoSex_false_inl (Nf Nm : ℕ) (hNf : 0 < Nf) (hNm : 0 < Nm)
    (w : Fin Nf) :
    parentSlotMarginal (parentPairLawTwoSex Nf Nm hNf hNm) false (Sum.inl w) = 1 / (Nf : ℝ) := by
  have hf : (Nf : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hNf)
  have hm : (Nm : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hNm)
  unfold parentSlotMarginal parentPairLawTwoSex parentSlot
  rw [Fintype.sum_prod_type]
  simp only [Bool.false_eq_true, ↓reduceIte, Fintype.sum_sum_type, reduceCtorEq,
    Finset.sum_const_zero, add_zero, Sum.inl.injEq]
  rw [Finset.sum_eq_single w]
  · simp only [ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hf, hm]
    ring
  · intro x _ hxw
    simp [hxw]
  · intro hw
    exact (hw (Finset.mem_univ w)).elim

theorem parentSlotMarginal_twoSex_false_inr (Nf Nm : ℕ) (hNf : 0 < Nf) (hNm : 0 < Nm)
    (w : Fin Nm) :
    parentSlotMarginal (parentPairLawTwoSex Nf Nm hNf hNm) false (Sum.inr w) = 0 := by
  unfold parentSlotMarginal parentPairLawTwoSex parentSlot
  rw [Fintype.sum_prod_type]
  simp only [Bool.false_eq_true, ↓reduceIte, Fintype.sum_sum_type, reduceCtorEq,
    Finset.sum_const_zero, zero_add, ite_self]

theorem parentSlotMarginal_twoSex_true_inl (Nf Nm : ℕ) (hNf : 0 < Nf) (hNm : 0 < Nm)
    (w : Fin Nf) :
    parentSlotMarginal (parentPairLawTwoSex Nf Nm hNf hNm) true (Sum.inl w) = 0 := by
  unfold parentSlotMarginal parentPairLawTwoSex parentSlot
  rw [Fintype.sum_prod_type]
  simp only [↓reduceIte, Fintype.sum_sum_type, reduceCtorEq, Finset.sum_const_zero,
    add_zero, ite_self]

theorem parentSlotMarginal_twoSex_true_inr (Nf Nm : ℕ) (hNf : 0 < Nf) (hNm : 0 < Nm)
    (w : Fin Nm) :
    parentSlotMarginal (parentPairLawTwoSex Nf Nm hNf hNm) true (Sum.inr w) = 1 / (Nm : ℝ) := by
  have hf : (Nf : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hNf)
  have hm : (Nm : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hNm)
  unfold parentSlotMarginal parentPairLawTwoSex parentSlot
  rw [Fintype.sum_prod_type]
  simp only [↓reduceIte, Fintype.sum_sum_type, Finset.sum_const_zero, add_zero,
    Finset.sum_ite_eq', Finset.mem_univ, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp [hf, hm]

theorem parentSlotMarginal_twoSex_le (Nf Nm : ℕ) (hNf : 0 < Nf) (hNm : 0 < Nm)
    (b : Bool) (w : Fin Nf ⊕ Fin Nm) :
    parentSlotMarginal (parentPairLawTwoSex Nf Nm hNf hNm) b w ≤
      1 / ((min Nf Nm : ℕ) : ℝ) := by
  have hmin_pos : (0 : ℝ) < ((min Nf Nm : ℕ) : ℝ) := by
    exact_mod_cast lt_min hNf hNm
  cases b with
  | false =>
    cases w with
    | inl wf =>
      rw [parentSlotMarginal_twoSex_false_inl]
      exact one_div_le_one_div_of_le hmin_pos (by exact_mod_cast min_le_left Nf Nm)
    | inr wm =>
      rw [parentSlotMarginal_twoSex_false_inr]
      positivity
  | true =>
    cases w with
    | inl wf =>
      rw [parentSlotMarginal_twoSex_true_inl]
      positivity
    | inr wm =>
      rw [parentSlotMarginal_twoSex_true_inr]
      exact one_div_le_one_div_of_le hmin_pos (by exact_mod_cast min_le_right Nf Nm)

theorem oneGenLaw_slot_eq_prob {V : Type*} [Fintype V] [DecidableEq V]
    (parentLaw : Law (V × V)) {u v : V} (huv : u ≠ v) (s t : Bool) :
    probability (oneGenLaw parentLaw)
        (fun G0 => parentSlot (G0 u) s = parentSlot (G0 v) t) =
      ∑ w : V, parentSlotMarginal parentLaw s w * parentSlotMarginal parentLaw t w := by
  rw [probability_eq_rejection_dec]
  have hind :
      (fun G0 : V → V × V => if parentSlot (G0 u) s = parentSlot (G0 v) t then (1 : ℝ) else 0) =
        fun G0 => ∑ w : V,
          (if parentSlot (G0 u) s = w then (1 : ℝ) else 0) *
            (if parentSlot (G0 v) t = w then (1 : ℝ) else 0) := by
    funext G0
    by_cases h : parentSlot (G0 u) s = parentSlot (G0 v) t
    · rw [ite_eq_left h, Finset.sum_eq_single (parentSlot (G0 u) s)]
      · simp [h]
      · intro w _ hw
        simp [Ne.symm hw]
      · intro hmem
        exact (hmem (Finset.mem_univ _)).elim
    · rw [ite_eq_right h]
      symm
      refine Finset.sum_eq_zero fun w _ => ?_
      by_cases hw : parentSlot (G0 u) s = w
      · have hne : parentSlot (G0 v) t ≠ w := fun h2 => h (hw.trans h2.symm)
        simp [hw, hne]
      · simp [hw]
  rw [hind]
  unfold rejection
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  have h2 := piFinLaw_expectation_two_coords parentLaw u v huv
    (fun p => if parentSlot p s = w then (1 : ℝ) else 0)
    (fun p => if parentSlot p t = w then (1 : ℝ) else 0)
  have hm1 : rejection parentLaw (fun p => if parentSlot p s = w then (1 : ℝ) else 0) =
      parentSlotMarginal parentLaw s w := by
    unfold rejection parentSlotMarginal
    refine Finset.sum_congr rfl fun p _ => by by_cases hp : parentSlot p s = w <;> simp [hp]
  have hm2 : rejection parentLaw (fun p => if parentSlot p t = w then (1 : ℝ) else 0) =
      parentSlotMarginal parentLaw t w := by
    unfold rejection parentSlotMarginal
    refine Finset.sum_congr rfl fun p _ => by by_cases hp : parentSlot p t = w <;> simp [hp]
  rw [hm1, hm2] at h2
  simpa [oneGenLaw, rejection] using h2

theorem oneGenLaw_slot_eq_prob_le {V : Type*} [Fintype V] [DecidableEq V]
    (parentLaw : Law (V × V)) {N_min : ℝ}
    (hmarg : ∀ b w, parentSlotMarginal parentLaw b w ≤ 1 / N_min)
    {u v : V} (huv : u ≠ v) (s t : Bool) :
    probability (oneGenLaw parentLaw)
        (fun G0 => parentSlot (G0 u) s = parentSlot (G0 v) t) ≤
      1 / N_min := by
  rw [oneGenLaw_slot_eq_prob parentLaw huv s t]
  calc
    ∑ w : V, parentSlotMarginal parentLaw s w * parentSlotMarginal parentLaw t w
        ≤ ∑ w : V, parentSlotMarginal parentLaw s w * (1 / N_min) := by
          refine Finset.sum_le_sum fun w _ => ?_
          exact mul_le_mul_of_nonneg_left (hmarg t w) (parentSlotMarginal_nonneg parentLaw s w)
    _ = (∑ w : V, parentSlotMarginal parentLaw s w) * (1 / N_min) := (Finset.sum_mul _ _ _).symm
    _ = 1 / N_min := by rw [sum_parentSlotMarginal, one_mul]

theorem oneGenLaw_slot_mem_prob_le {V : Type*} [Fintype V] [DecidableEq V]
    (parentLaw : Law (V × V)) {N_min : ℝ}
    (hmarg : ∀ b w, parentSlotMarginal parentLaw b w ≤ 1 / N_min)
    (u : V) (s : Bool) (S : Finset V) :
    probability (oneGenLaw parentLaw) (fun G0 => parentSlot (G0 u) s ∈ S) ≤
      (S.card : ℝ) / N_min := by
  have h1 :
      probability (oneGenLaw parentLaw) (fun G0 => parentSlot (G0 u) s ∈ S) =
        probability (oneGenLaw parentLaw) (fun G0 => ∃ w ∈ S, parentSlot (G0 u) s = w) := by
    congr 1
    funext G0
    exact propext ⟨fun h => ⟨_, h, rfl⟩, fun ⟨w, hw, hEq⟩ => hEq ▸ hw⟩
  rw [h1]
  refine (probability_exists_finset_le S (oneGenLaw parentLaw)
    (fun w G0 => parentSlot (G0 u) s = w)).trans ?_
  calc
    ∑ w ∈ S, probability (oneGenLaw parentLaw) (fun G0 => parentSlot (G0 u) s = w)
        = ∑ w ∈ S, parentSlotMarginal parentLaw s w := by
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [probability_eq_rejection_dec]
          have hc := piFinLaw_expectation_coord (fun _ : V => parentLaw) u
            (fun p => if parentSlot p s = w then (1 : ℝ) else 0)
          have hm : rejection parentLaw (fun p => if parentSlot p s = w then (1 : ℝ) else 0) =
              parentSlotMarginal parentLaw s w := by
            unfold rejection parentSlotMarginal
            refine Finset.sum_congr rfl fun p _ => by
              by_cases hp : parentSlot p s = w <;> simp [hp]
          simpa [oneGenLaw, hm] using hc
    _ ≤ ∑ _w ∈ S, (1 / N_min) := Finset.sum_le_sum fun w _ => hmarg s w
    _ = (S.card : ℝ) / N_min := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]

noncomputable def oneStepCoalProb {V : Type*} [Fintype V] [DecidableEq V]
    (parentLaw : Law (V × V)) (u v : V) : ℝ :=
  ∑ G0 : V → V × V, (oneGenLaw parentLaw).mass G0 *
    ∑ st : Bool × Bool, (1 / 4 : ℝ) *
      ∑ c : Bool × Bool, (1 / 4 : ℝ) *
        if (parentSlot (G0 u) st.1, c.1) = (parentSlot (G0 v) st.2, c.2) then 1 else 0

theorem oneStepCoalProb_eq {V : Type*} [Fintype V] [DecidableEq V]
    (parentLaw : Law (V × V)) (u v : V) :
    oneStepCoalProb parentLaw u v =
      (1 / 8 : ℝ) * ∑ s : Bool, ∑ t : Bool,
        probability (oneGenLaw parentLaw)
          (fun G0 => parentSlot (G0 u) s = parentSlot (G0 v) t) := by
  unfold oneStepCoalProb
  have hinner : ∀ (G0 : V → V × V) (s t : Bool),
      (∑ c : Bool × Bool, (1 / 4 : ℝ) *
        if (parentSlot (G0 u) s, c.1) = (parentSlot (G0 v) t, c.2) then 1 else 0) =
        if parentSlot (G0 u) s = parentSlot (G0 v) t then (1 / 2 : ℝ) else 0 := by
    intro G0 s t
    rw [Fintype.sum_prod_type]
    by_cases h : parentSlot (G0 u) s = parentSlot (G0 v) t
    · simp only [h, Prod.mk.injEq, true_and, ite_true]
      norm_num
    · simp [h]
  have hstep :
      (∑ G0 : V → V × V, (oneGenLaw parentLaw).mass G0 *
        ∑ st : Bool × Bool, (1 / 4 : ℝ) *
          ∑ c : Bool × Bool, (1 / 4 : ℝ) *
            if (parentSlot (G0 u) st.1, c.1) = (parentSlot (G0 v) st.2, c.2) then 1 else 0) =
      ∑ s : Bool, ∑ t : Bool, (1 / 8 : ℝ) *
        ∑ G0 : V → V × V,
          if parentSlot (G0 u) s = parentSlot (G0 v) t
          then (oneGenLaw parentLaw).mass G0 else 0 := by
    have hinner' : ∀ (G0 : V → V × V) (st : Bool × Bool),
        (∑ c : Bool × Bool, (1 / 4 : ℝ) *
          if (parentSlot (G0 u) st.1, c.1) = (parentSlot (G0 v) st.2, c.2) then 1 else 0) =
          if parentSlot (G0 u) st.1 = parentSlot (G0 v) st.2 then (1 / 2 : ℝ) else 0 :=
      fun G0 st => hinner G0 st.1 st.2
    simp_rw [hinner', Fintype.sum_prod_type, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    refine Finset.sum_congr rfl fun G0 _ => ?_
    by_cases h : parentSlot (G0 u) s = parentSlot (G0 v) t
    · simp [h]
      ring
    · simp [h]
  rw [hstep, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  congr 1
  classical
  unfold probability
  refine Finset.sum_congr rfl fun G0 _ => by
    by_cases h : parentSlot (G0 u) s = parentSlot (G0 v) t <;> simp [h]

theorem annealed_one_step_coal_selfing (N : ℕ) (hN : 0 < N) {u v : Fin N} (huv : u ≠ v) :
    oneStepCoalProb (parentPairLawSelfing N hN) u v = 1 / (2 * (N : ℝ)) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  rw [oneStepCoalProb_eq]
  have hpair : ∀ s t : Bool,
      probability (oneGenLaw (parentPairLawSelfing N hN))
        (fun G0 => parentSlot (G0 u) s = parentSlot (G0 v) t) = 1 / (N : ℝ) := by
    intro s t
    rw [oneGenLaw_slot_eq_prob (parentPairLawSelfing N hN) huv s t]
    simp_rw [parentSlotMarginal_selfing N hN]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hN0]
  simp_rw [hpair]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul, Nat.cast_ofNat]
  field_simp [hN0]
  ring

theorem annealed_one_step_coal_monoecy (N : ℕ) (hN : 2 ≤ N) {u v : Fin N} (huv : u ≠ v) :
    oneStepCoalProb (parentPairLawMonoecy N hN) u v = 1 / (2 * (N : ℝ)) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [oneStepCoalProb_eq]
  have hpair : ∀ s t : Bool,
      probability (oneGenLaw (parentPairLawMonoecy N hN))
        (fun G0 => parentSlot (G0 u) s = parentSlot (G0 v) t) = 1 / (N : ℝ) := by
    intro s t
    rw [oneGenLaw_slot_eq_prob (parentPairLawMonoecy N hN) huv s t]
    simp_rw [parentSlotMarginal_monoecy N hN]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hN0]
  simp_rw [hpair]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul, Nat.cast_ofNat]
  field_simp [hN0]
  ring

theorem annealed_one_step_coal_twoSex (Nf Nm : ℕ) (hNf : 0 < Nf) (hNm : 0 < Nm)
    {u v : Fin Nf ⊕ Fin Nm} (huv : u ≠ v) :
    oneStepCoalProb (parentPairLawTwoSex Nf Nm hNf hNm) u v =
      1 / (8 * (Nf : ℝ)) + 1 / (8 * (Nm : ℝ)) := by
  have hf : (Nf : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hNf)
  have hm : (Nm : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hNm)
  rw [oneStepCoalProb_eq]
  have hff :
      probability (oneGenLaw (parentPairLawTwoSex Nf Nm hNf hNm))
        (fun G0 => parentSlot (G0 u) false = parentSlot (G0 v) false) = 1 / (Nf : ℝ) := by
    rw [oneGenLaw_slot_eq_prob (parentPairLawTwoSex Nf Nm hNf hNm) huv false false,
      Fintype.sum_sum_type]
    simp_rw [parentSlotMarginal_twoSex_false_inl, parentSlotMarginal_twoSex_false_inr]
    simp only [mul_zero, Finset.sum_const_zero, add_zero, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp [hf]
  have htt :
      probability (oneGenLaw (parentPairLawTwoSex Nf Nm hNf hNm))
        (fun G0 => parentSlot (G0 u) true = parentSlot (G0 v) true) = 1 / (Nm : ℝ) := by
    rw [oneGenLaw_slot_eq_prob (parentPairLawTwoSex Nf Nm hNf hNm) huv true true,
      Fintype.sum_sum_type]
    simp_rw [parentSlotMarginal_twoSex_true_inl, parentSlotMarginal_twoSex_true_inr]
    simp only [mul_zero, Finset.sum_const_zero, zero_add, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp [hm]
  have hft :
      probability (oneGenLaw (parentPairLawTwoSex Nf Nm hNf hNm))
        (fun G0 => parentSlot (G0 u) false = parentSlot (G0 v) true) = 0 := by
    rw [oneGenLaw_slot_eq_prob (parentPairLawTwoSex Nf Nm hNf hNm) huv false true,
      Fintype.sum_sum_type]
    simp_rw [parentSlotMarginal_twoSex_false_inl, parentSlotMarginal_twoSex_false_inr,
      parentSlotMarginal_twoSex_true_inl, parentSlotMarginal_twoSex_true_inr]
    simp
  have htf :
      probability (oneGenLaw (parentPairLawTwoSex Nf Nm hNf hNm))
        (fun G0 => parentSlot (G0 u) true = parentSlot (G0 v) false) = 0 := by
    rw [oneGenLaw_slot_eq_prob (parentPairLawTwoSex Nf Nm hNf hNm) huv true false,
      Fintype.sum_sum_type]
    simp_rw [parentSlotMarginal_twoSex_false_inl, parentSlotMarginal_twoSex_false_inr,
      parentSlotMarginal_twoSex_true_inl, parentSlotMarginal_twoSex_true_inr]
    simp
  simp only [Fintype.sum_bool, hff, htt, hft, htf, add_zero, zero_add]
  ring

theorem one_div_two_effectiveSize_twoSex (Nf Nm : ℕ) (hNf : 0 < Nf) (hNm : 0 < Nm) :
    1 / (8 * (Nf : ℝ)) + 1 / (8 * (Nm : ℝ)) =
      1 / (2 * effectiveSize (.twoSex Nf Nm)) := by
  have hf : (Nf : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hNf)
  have hm : (Nm : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hNm)
  have hsum : (Nf : ℝ) + (Nm : ℝ) ≠ 0 := by positivity
  unfold effectiveSize
  field_simp [hf, hm, hsum]
  ring

theorem annealed_one_step_coal_twoSex_eq_effectiveSize (Nf Nm : ℕ) (hNf : 0 < Nf) (hNm : 0 < Nm)
    {u v : Fin Nf ⊕ Fin Nm} (huv : u ≠ v) :
    oneStepCoalProb (parentPairLawTwoSex Nf Nm hNf hNm) u v =
      1 / (2 * effectiveSize (.twoSex Nf Nm)) :=
  (annealed_one_step_coal_twoSex Nf Nm hNf hNm huv).trans
    (one_div_two_effectiveSize_twoSex Nf Nm hNf hNm)

end OneStepCoalescence

section SharedPedigreeAncestorBound

def SharedPedigreeAncestor {V : Type*} [DecidableEq V] {k : ℕ}
    (G : GenPedigree V k) (u₀ v₀ : V) : Prop :=
  ∃ g : Fin (k + 1), ¬ Disjoint (genAncestors G g {u₀}) (genAncestors G g {v₀})

private theorem oneGenLaw_disjoint_step_collision_le {V : Type*} [Fintype V] [DecidableEq V]
    (parentLaw : Law (V × V)) {N_min : ℝ}
    (hmarg : ∀ b w, parentSlotMarginal parentLaw b w ≤ 1 / N_min)
    (A B : Finset V) (hdisj : Disjoint A B) :
    probability (oneGenLaw parentLaw)
        (fun Glast => ¬ Disjoint
          (A.biUnion fun x => {(Glast x).1, (Glast x).2})
          (B.biUnion fun y => {(Glast y).1, (Glast y).2})) ≤
      4 * (A.card : ℝ) * (B.card : ℝ) / N_min := by
  classical
  have himpl : ∀ Glast : V → V × V,
      ¬ Disjoint
        (A.biUnion fun x => {(Glast x).1, (Glast x).2})
        (B.biUnion fun y => {(Glast y).1, (Glast y).2}) →
      ∃ p ∈ (A ×ˢ B) ×ˢ ((Finset.univ : Finset Bool) ×ˢ (Finset.univ : Finset Bool)),
        parentSlot (Glast p.1.1) p.2.1 = parentSlot (Glast p.1.2) p.2.2 := by
    intro Glast hnd
    rw [Finset.not_disjoint_iff] at hnd
    obtain ⟨w, hwA, hwB⟩ := hnd
    rw [Finset.mem_biUnion] at hwA hwB
    obtain ⟨x, hxA, hwx⟩ := hwA
    obtain ⟨y, hyB, hwy⟩ := hwB
    have hb1 : ∃ b₁ : Bool, parentSlot (Glast x) b₁ = w := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hwx
      rcases hwx with rfl | rfl
      · exact ⟨false, rfl⟩
      · exact ⟨true, rfl⟩
    have hb2 : ∃ b₂ : Bool, parentSlot (Glast y) b₂ = w := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hwy
      rcases hwy with rfl | rfl
      · exact ⟨false, rfl⟩
      · exact ⟨true, rfl⟩
    obtain ⟨b₁, hb₁⟩ := hb1
    obtain ⟨b₂, hb₂⟩ := hb2
    refine ⟨((x, y), (b₁, b₂)), ?_, hb₁.trans hb₂.symm⟩
    simp [hxA, hyB]
  refine (probability_mono (oneGenLaw parentLaw) himpl).trans ?_
  refine (probability_exists_finset_le _ (oneGenLaw parentLaw) _).trans ?_
  calc
    ∑ p ∈ (A ×ˢ B) ×ˢ ((Finset.univ : Finset Bool) ×ˢ (Finset.univ : Finset Bool)),
        probability (oneGenLaw parentLaw)
          (fun Glast => parentSlot (Glast p.1.1) p.2.1 = parentSlot (Glast p.1.2) p.2.2)
        ≤ ∑ _p ∈ (A ×ˢ B) ×ˢ ((Finset.univ : Finset Bool) ×ˢ (Finset.univ : Finset Bool)),
            (1 / N_min) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hxA : p.1.1 ∈ A := (Finset.mem_product.mp (Finset.mem_product.mp hp).1).1
          have hyB : p.1.2 ∈ B := (Finset.mem_product.mp (Finset.mem_product.mp hp).1).2
          have hxy : p.1.1 ≠ p.1.2 :=
            Finset.disjoint_left.mp hdisj hxA |> fun h hEq => h (hEq ▸ hyB)
          exact oneGenLaw_slot_eq_prob_le parentLaw hmarg hxy p.2.1 p.2.2
    _ = 4 * (A.card : ℝ) * (B.card : ℝ) / N_min := by
          simp only [Finset.sum_const, Finset.card_product, Finset.card_univ, Fintype.card_bool,
            nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
          ring

private theorem random_pedigree_shared_ancestor_prob_le_exact {V : Type*} [Fintype V]
    [DecidableEq V] (parentLaw : Law (V × V)) {N_min : ℝ} (hN_min : 0 < N_min)
    (hmarg : ∀ b w, parentSlotMarginal parentLaw b w ≤ 1 / N_min)
    {u₀ v₀ : V} (huv : u₀ ≠ v₀) (k : ℕ) :
    probability (randomPedigreeLaw parentLaw k) (fun G => SharedPedigreeAncestor G u₀ v₀) ≤
      (4 / 3 : ℝ) * ((4 : ℝ) ^ k - 1) / N_min := by
  classical
  induction k with
  | zero =>
    have hzero : probability (randomPedigreeLaw parentLaw 0)
        (fun G => SharedPedigreeAncestor G u₀ v₀) = 0 := by
      unfold probability
      refine Finset.sum_eq_zero fun G _ => ?_
      have hnot : ¬ SharedPedigreeAncestor G u₀ v₀ := by
        rintro ⟨g, hg⟩
        have hg0 : g = 0 := Fin.eq_zero g
        subst hg0
        exact hg (by simpa [genAncestors_zero] using huv)
      simp [hnot]
    rw [hzero]
    norm_num
  | succ k ih =>
    have hsplit :
        probability (randomPedigreeLaw parentLaw (k + 1))
            (fun G => SharedPedigreeAncestor G u₀ v₀) =
          ∑ Ginit : GenPedigree V k, (randomPedigreeLaw parentLaw k).mass Ginit *
            ∑ Glast : V → V × V,
              if SharedPedigreeAncestor (Fin.snoc Ginit Glast) u₀ v₀
              then (oneGenLaw parentLaw).mass Glast else 0 := by
      unfold probability
      rw [Fintype.sum_equiv (finInitLastEquiv (V → V × V) k) _
        (fun p => if SharedPedigreeAncestor (Fin.snoc p.1 p.2) u₀ v₀
          then (randomPedigreeLaw parentLaw (k + 1)).mass (Fin.snoc p.1 p.2) else 0)
        (fun G => by
          have h := (finInitLastEquiv (V → V × V) k).left_inv G
          dsimp [finInitLastEquiv] at h ⊢
          simp [h])]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun Ginit _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun Glast _ => ?_
      rw [randomPedigreeLaw_mass_snoc]
      split_ifs <;> ring
    have hbound :
        ∑ Ginit : GenPedigree V k, (randomPedigreeLaw parentLaw k).mass Ginit *
          ∑ Glast : V → V × V,
            (if SharedPedigreeAncestor (Fin.snoc Ginit Glast) u₀ v₀
             then (oneGenLaw parentLaw).mass Glast else 0) ≤
        probability (randomPedigreeLaw parentLaw k) (fun G => SharedPedigreeAncestor G u₀ v₀) +
          (4 : ℝ) ^ (k + 1) / N_min := by
      have hterm : ∀ Ginit : GenPedigree V k,
          (randomPedigreeLaw parentLaw k).mass Ginit *
            (∑ Glast : V → V × V,
              if SharedPedigreeAncestor (Fin.snoc Ginit Glast) u₀ v₀
              then (oneGenLaw parentLaw).mass Glast else 0) ≤
          (if SharedPedigreeAncestor Ginit u₀ v₀
           then (randomPedigreeLaw parentLaw k).mass Ginit else 0) +
          (randomPedigreeLaw parentLaw k).mass Ginit * ((4 : ℝ) ^ (k + 1) / N_min) := by
        intro Ginit
        have hmass_nn := (randomPedigreeLaw parentLaw k).nonneg Ginit
        by_cases hS : SharedPedigreeAncestor Ginit u₀ v₀
        · rw [ite_eq_left hS]
          have hle1 :
              (∑ Glast : V → V × V,
                if SharedPedigreeAncestor (Fin.snoc Ginit Glast) u₀ v₀
                then (oneGenLaw parentLaw).mass Glast else 0) ≤ 1 :=
            probability_le_one (oneGenLaw parentLaw) _
          have hpos4 : (0 : ℝ) ≤ (4 : ℝ) ^ (k + 1) / N_min := by positivity
          nlinarith
        · rw [ite_eq_right hS, zero_add]
          refine mul_le_mul_of_nonneg_left ?_ hmass_nn
          have hdisj : Disjoint
              (genAncestors Ginit (Fin.last k) {u₀})
              (genAncestors Ginit (Fin.last k) {v₀}) := by
            by_contra hnd
            exact hS ⟨Fin.last k, hnd⟩
          have himpl : ∀ Glast : V → V × V,
              SharedPedigreeAncestor (Fin.snoc Ginit Glast) u₀ v₀ →
              ¬ Disjoint
                ((genAncestors Ginit (Fin.last k) {u₀}).biUnion fun x =>
                  {(Glast x).1, (Glast x).2})
                ((genAncestors Ginit (Fin.last k) {v₀}).biUnion fun y =>
                  {(Glast y).1, (Glast y).2}) := by
            intro Glast ⟨g, hg⟩
            refine Fin.lastCases ?_ ?_ g hg
            · intro hlast
              have hEq : Fin.last (k + 1) = (Fin.last k).succ := rfl
              rw [hEq, genAncestors_succ, genAncestors_succ,
                genAncestors_snoc_castSucc, genAncestors_snoc_castSucc] at hlast
              simpa [Fin.snoc_last] using hlast
            · intro i hi
              rw [genAncestors_snoc_castSucc, genAncestors_snoc_castSucc] at hi
              exact (hS ⟨i, hi⟩).elim
          have hprob := (probability_mono (oneGenLaw parentLaw) himpl).trans
            (oneGenLaw_disjoint_step_collision_le parentLaw hmarg _ _ hdisj)
          have hcA : ((genAncestors Ginit (Fin.last k) {u₀}).card : ℝ) ≤ (2 : ℝ) ^ k := by
            exact_mod_cast (by simpa using card_genAncestors_le Ginit (Fin.last k) {u₀})
          have hcB : ((genAncestors Ginit (Fin.last k) {v₀}).card : ℝ) ≤ (2 : ℝ) ^ k := by
            exact_mod_cast (by simpa using card_genAncestors_le Ginit (Fin.last k) {v₀})
          refine hprob.trans ?_
          refine div_le_div_of_nonneg_right ?_ hN_min.le
          have hmul :
              4 * ((genAncestors Ginit (Fin.last k) {u₀}).card : ℝ) *
                ((genAncestors Ginit (Fin.last k) {v₀}).card : ℝ) ≤
              4 * (2 : ℝ) ^ k * (2 : ℝ) ^ k := by
            have h1 := mul_le_mul hcA hcB (Nat.cast_nonneg _) (by positivity)
            linarith
          refine hmul.trans_eq ?_
          have h22 : (2 : ℝ) ^ k * (2 : ℝ) ^ k = (4 : ℝ) ^ k := by
            rw [← mul_pow]
            norm_num
          rw [mul_assoc, h22]
          ring
      calc
        ∑ Ginit : GenPedigree V k, (randomPedigreeLaw parentLaw k).mass Ginit *
          (∑ Glast : V → V × V,
            if SharedPedigreeAncestor (Fin.snoc Ginit Glast) u₀ v₀
            then (oneGenLaw parentLaw).mass Glast else 0)
            ≤ ∑ Ginit : GenPedigree V k,
              ((if SharedPedigreeAncestor Ginit u₀ v₀
                then (randomPedigreeLaw parentLaw k).mass Ginit else 0) +
               (randomPedigreeLaw parentLaw k).mass Ginit * ((4 : ℝ) ^ (k + 1) / N_min)) :=
              Finset.sum_le_sum fun Ginit _ => hterm Ginit
        _ = probability (randomPedigreeLaw parentLaw k) (fun G => SharedPedigreeAncestor G u₀ v₀) +
              (∑ Ginit : GenPedigree V k, (randomPedigreeLaw parentLaw k).mass Ginit) *
                ((4 : ℝ) ^ (k + 1) / N_min) := by
              rw [Finset.sum_add_distrib, ← Finset.sum_mul]
              rfl
        _ = probability (randomPedigreeLaw parentLaw k) (fun G => SharedPedigreeAncestor G u₀ v₀) +
              (4 : ℝ) ^ (k + 1) / N_min := by
              rw [(randomPedigreeLaw parentLaw k).total, one_mul]
    rw [hsplit]
    calc
      ∑ Ginit : GenPedigree V k, (randomPedigreeLaw parentLaw k).mass Ginit *
        ∑ Glast : V → V × V,
          (if SharedPedigreeAncestor (Fin.snoc Ginit Glast) u₀ v₀
           then (oneGenLaw parentLaw).mass Glast else 0)
          ≤ probability (randomPedigreeLaw parentLaw k) (fun G => SharedPedigreeAncestor G u₀ v₀) +
              (4 : ℝ) ^ (k + 1) / N_min := hbound
      _ ≤ (4 / 3 : ℝ) * ((4 : ℝ) ^ k - 1) / N_min + (4 : ℝ) ^ (k + 1) / N_min := by linarith
      _ = (4 / 3 : ℝ) * ((4 : ℝ) ^ (k + 1) - 1) / N_min := by ring

theorem random_pedigree_shared_ancestor_prob_le {V : Type*} [Fintype V] [DecidableEq V]
    (parentLaw : Law (V × V)) {N_min : ℝ} (hN_min : 0 < N_min)
    (hmarg : ∀ b w, parentSlotMarginal parentLaw b w ≤ 1 / N_min)
    {u₀ v₀ : V} (huv : u₀ ≠ v₀) (k : ℕ) :
    probability (randomPedigreeLaw parentLaw k) (fun G => SharedPedigreeAncestor G u₀ v₀) ≤
      (4 / 3 : ℝ) * (4 : ℝ) ^ k / N_min := by
  refine (random_pedigree_shared_ancestor_prob_le_exact parentLaw hN_min hmarg huv k).trans ?_
  refine div_le_div_of_nonneg_right ?_ hN_min.le
  linarith

theorem shared_ancestor_prob_le_selfing (N : ℕ) (hN : 0 < N)
    {u₀ v₀ : Fin N} (huv : u₀ ≠ v₀) (k : ℕ) :
    probability (randomPedigreeLaw (parentPairLawSelfing N hN) k)
        (fun G => SharedPedigreeAncestor G u₀ v₀) ≤
      (4 / 3 : ℝ) * (4 : ℝ) ^ k / (N : ℝ) :=
  random_pedigree_shared_ancestor_prob_le (parentPairLawSelfing N hN) (Nat.cast_pos.mpr hN)
    (fun b w => le_of_eq (parentSlotMarginal_selfing N hN b w)) huv k

theorem shared_ancestor_prob_le_monoecy (N : ℕ) (hN : 2 ≤ N)
    {u₀ v₀ : Fin N} (huv : u₀ ≠ v₀) (k : ℕ) :
    probability (randomPedigreeLaw (parentPairLawMonoecy N hN) k)
        (fun G => SharedPedigreeAncestor G u₀ v₀) ≤
      (4 / 3 : ℝ) * (4 : ℝ) ^ k / (N : ℝ) :=
  random_pedigree_shared_ancestor_prob_le (parentPairLawMonoecy N hN)
    (Nat.cast_pos.mpr (by omega))
    (fun b w => le_of_eq (parentSlotMarginal_monoecy N hN b w)) huv k

theorem shared_ancestor_prob_le_twoSex (Nf Nm : ℕ) (hNf : 0 < Nf) (hNm : 0 < Nm)
    {u₀ v₀ : Fin Nf ⊕ Fin Nm} (huv : u₀ ≠ v₀) (k : ℕ) :
    probability (randomPedigreeLaw (parentPairLawTwoSex Nf Nm hNf hNm) k)
        (fun G => SharedPedigreeAncestor G u₀ v₀) ≤
      (4 / 3 : ℝ) * (4 : ℝ) ^ k / ((min Nf Nm : ℕ) : ℝ) :=
  random_pedigree_shared_ancestor_prob_le (parentPairLawTwoSex Nf Nm hNf hNm)
    (by exact_mod_cast lt_min hNf hNm)
    (parentSlotMarginal_twoSex_le Nf Nm hNf hNm) huv k

end SharedPedigreeAncestorBound

section MendelianGeneDrop

def stepPair {V : Type*} (G0 : V → V × V) (st : (V × Bool) × (V × Bool))
    (c : Bool × Bool) : (V × Bool) × (V × Bool) :=
  ((parentSlot (G0 st.1.1) st.1.2, c.1), (parentSlot (G0 st.2.1) st.2.2, c.2))

def tracePairAux {V : Type*} {k : ℕ} (G : GenPedigree V k)
    (init : (V × Bool) × (V × Bool)) (seg : Fin k → Bool × Bool) :
    (g : ℕ) → g ≤ k → (V × Bool) × (V × Bool)
  | 0, _ => init
  | g + 1, hg =>
    stepPair (G ⟨g, hg⟩) (tracePairAux G init seg g (Nat.le_of_succ_le hg)) (seg ⟨g, hg⟩)

def tracePair {V : Type*} {k : ℕ} (G : GenPedigree V k)
    (init : (V × Bool) × (V × Bool)) (seg : Fin k → Bool × Bool)
    (g : Fin (k + 1)) : (V × Bool) × (V × Bool) :=
  tracePairAux G init seg g.val (Nat.lt_succ_iff.mp g.isLt)

theorem tracePair_zero {V : Type*} {k : ℕ} (G : GenPedigree V k)
    (init : (V × Bool) × (V × Bool)) (seg : Fin k → Bool × Bool) :
    tracePair G init seg 0 = init :=
  rfl

theorem tracePair_succ {V : Type*} {k : ℕ} (G : GenPedigree V k)
    (init : (V × Bool) × (V × Bool)) (seg : Fin k → Bool × Bool) (g : Fin k) :
    tracePair G init seg g.succ =
      stepPair (G g) (tracePair G init seg g.castSucc) (seg g) :=
  rfl

theorem tracePair_cons_succ {V : Type*} {k : ℕ} (G0 : V → V × V) (Gtail : GenPedigree V k)
    (init : (V × Bool) × (V × Bool)) (c0 : Bool × Bool) (segTail : Fin k → Bool × Bool)
    (g : Fin (k + 1)) :
    tracePair (Fin.cons G0 Gtail) init (Fin.cons c0 segTail) g.succ =
      tracePair Gtail (stepPair G0 init c0) segTail g := by
  refine Fin.induction ?_ ?_ g
  · rw [tracePair_succ]
    simp [Fin.castSucc_zero, tracePair_zero]
  · intro i ih
    have hcs : i.succ.castSucc = i.castSucc.succ := rfl
    rw [tracePair_succ, tracePair_succ, hcs, ih]
    simp

theorem tracePair_mem_genAncestors {V : Type*} [DecidableEq V] {k : ℕ}
    (G : GenPedigree V k) (u₀ v₀ : V) (s₀ t₀ : Bool) (seg : Fin k → Bool × Bool)
    (g : Fin (k + 1)) :
    (tracePair G ((u₀, s₀), (v₀, t₀)) seg g).1.1 ∈ genAncestors G g {u₀} ∧
    (tracePair G ((u₀, s₀), (v₀, t₀)) seg g).2.1 ∈ genAncestors G g {v₀} := by
  refine Fin.induction ?_ ?_ g
  · simp [tracePair_zero, genAncestors_zero]
  · intro i ih
    rw [tracePair_succ, genAncestors_succ, genAncestors_succ]
    constructor
    · refine Finset.mem_biUnion.mpr ⟨(tracePair G ((u₀, s₀), (v₀, t₀)) seg i.castSucc).1.1,
        ih.1, ?_⟩
      cases h : (tracePair G ((u₀, s₀), (v₀, t₀)) seg i.castSucc).1.2 <;>
        simp [stepPair, parentSlot, h]
    · refine Finset.mem_biUnion.mpr ⟨(tracePair G ((u₀, s₀), (v₀, t₀)) seg i.castSucc).2.1,
        ih.2, ?_⟩
      cases h : (tracePair G ((u₀, s₀), (v₀, t₀)) seg i.castSucc).2.2 <;>
        simp [stepPair, parentSlot, h]

def coalescedWithin {V : Type*} [DecidableEq V] {k : ℕ}
    (G : GenPedigree V k) (init : (V × Bool) × (V × Bool))
    (seg : Fin k → Bool × Bool) : Bool :=
  decide (∃ g : Fin k, (tracePair G init seg g.succ).1 = (tracePair G init seg g.succ).2)

theorem coalescedWithin_zero {V : Type*} [DecidableEq V]
    (G : GenPedigree V 0) (init : (V × Bool) × (V × Bool)) (seg : Fin 0 → Bool × Bool) :
    coalescedWithin G init seg = false := by
  simp [coalescedWithin]

theorem coalescedWithin_cons_eq_false {V : Type*} [DecidableEq V] {k : ℕ}
    (G0 : V → V × V) (Gtail : GenPedigree V k) (init : (V × Bool) × (V × Bool))
    (c0 : Bool × Bool) (segTail : Fin k → Bool × Bool) :
    coalescedWithin (Fin.cons G0 Gtail) init (Fin.cons c0 segTail) = false ↔
      (stepPair G0 init c0).1 ≠ (stepPair G0 init c0).2 ∧
        coalescedWithin Gtail (stepPair G0 init c0) segTail = false := by
  simp only [coalescedWithin, decide_eq_false_iff_not, not_exists]
  constructor
  · intro h
    constructor
    · have h0 := h 0
      rw [tracePair_cons_succ, tracePair_zero] at h0
      exact h0
    · intro g
      have hg := h g.succ
      rw [tracePair_cons_succ] at hg
      exact hg
  · rintro ⟨h0, htail⟩ g
    refine Fin.cases ?_ ?_ g
    · rw [tracePair_cons_succ, tracePair_zero]
      exact h0
    · intro i
      rw [tracePair_cons_succ]
      exact htail i

theorem coalescedWithin_implies_shared_ancestor {V : Type*} [DecidableEq V] {k : ℕ}
    (G : GenPedigree V k) (u₀ v₀ : V) (s₀ t₀ : Bool) (seg : Fin k → Bool × Bool)
    (hcoal : coalescedWithin G ((u₀, s₀), (v₀, t₀)) seg = true) :
    SharedPedigreeAncestor G u₀ v₀ := by
  simp only [coalescedWithin, decide_eq_true_eq] at hcoal
  obtain ⟨g, hg⟩ := hcoal
  refine ⟨g.succ, ?_⟩
  rw [Finset.not_disjoint_iff]
  have hmem := tracePair_mem_genAncestors G u₀ v₀ s₀ t₀ seg g.succ
  refine ⟨(tracePair G ((u₀, s₀), (v₀, t₀)) seg g.succ).1.1, hmem.1, ?_⟩
  rw [hg]
  exact hmem.2

noncomputable def segLaw (k : ℕ) : Law (Fin k → Bool × Bool) :=
  iid (uniformFinLaw (Bool × Bool)) k

theorem segLaw_mass_cons {k : ℕ} (c0 : Bool × Bool) (segTail : Fin k → Bool × Bool) :
    (segLaw (k + 1)).mass (Fin.cons c0 segTail) = (1 / 4 : ℝ) * (segLaw k).mass segTail := by
  simp only [segLaw, iid, uniformFinLaw, Fin.prod_univ_succ]
  norm_num

noncomputable def quenchedCoalLawFrom {V : Type*} [DecidableEq V] {k : ℕ}
    (G : GenPedigree V k) (init : (V × Bool) × (V × Bool)) : Law Bool :=
  pushforwardFinLaw (segLaw k) (coalescedWithin G init)

noncomputable def quenchedCoalLaw {V : Type*} [DecidableEq V] {k : ℕ}
    (G : GenPedigree V k) (u₀ v₀ : V) : Law Bool :=
  mixFinLaw (uniformFinLaw (Bool × Bool)) fun st =>
    quenchedCoalLawFrom G ((u₀, st.1), (v₀, st.2))

noncomputable def pedigreeMultiLocusCoalLaw {V : Type*} [Fintype V] [DecidableEq V]
    (parentLaw : Law (V × V)) (k L : ℕ) (u₀ v₀ : V) : Law (Fin L → Bool) :=
  mixFinLaw (randomPedigreeLaw parentLaw k) fun G => iid (quenchedCoalLaw G u₀ v₀) L

noncomputable def annealedCoalLaw {V : Type*} [Fintype V] [DecidableEq V]
    (parentLaw : Law (V × V)) (k : ℕ) (u₀ v₀ : V) : Law Bool :=
  mixFinLaw (randomPedigreeLaw parentLaw k) fun G => quenchedCoalLaw G u₀ v₀

theorem no_shared_ancestor_implies_no_coal {V : Type*} [DecidableEq V] {k : ℕ}
    (G : GenPedigree V k) (u₀ v₀ : V) (hno : ¬ SharedPedigreeAncestor G u₀ v₀) :
    (quenchedCoalLaw G u₀ v₀).mass true = 0 := by
  dsimp only [quenchedCoalLaw, mixFinLaw, quenchedCoalLawFrom, pushforwardFinLaw]
  refine Finset.sum_eq_zero fun st _ => ?_
  have hzero :
      (∑ seg : Fin k → Bool × Bool,
        if coalescedWithin G ((u₀, st.1), (v₀, st.2)) seg = true
        then (segLaw k).mass seg else 0) = 0 := by
    refine Finset.sum_eq_zero fun seg _ => ?_
    by_cases hc : coalescedWithin G ((u₀, st.1), (v₀, st.2)) seg = true
    · exact (hno (coalescedWithin_implies_shared_ancestor G u₀ v₀ st.1 st.2 seg hc)).elim
    · simp [hc]
  simp [hzero]

theorem pedigreeMultiLocusCoalLaw_exists_true_le {V : Type*} [Fintype V] [DecidableEq V]
    (parentLaw : Law (V × V)) (k L : ℕ) (u₀ v₀ : V) :
    probability (pedigreeMultiLocusCoalLaw parentLaw k L u₀ v₀)
        (fun ω => ∃ i : Fin L, ω i = true) ≤
      probability (randomPedigreeLaw parentLaw k)
        (fun G => SharedPedigreeAncestor G u₀ v₀) := by
  classical
  unfold pedigreeMultiLocusCoalLaw
  rw [probability_mixFinLaw]
  change ∑ G : GenPedigree V k, (randomPedigreeLaw parentLaw k).mass G *
      probability (iid (quenchedCoalLaw G u₀ v₀) L) (fun ω => ∃ i : Fin L, ω i = true) ≤
    ∑ G : GenPedigree V k,
      if SharedPedigreeAncestor G u₀ v₀ then (randomPedigreeLaw parentLaw k).mass G else 0
  refine Finset.sum_le_sum fun G _ => ?_
  by_cases hS : SharedPedigreeAncestor G u₀ v₀
  · rw [ite_eq_left hS]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left
      (probability_le_one (iid (quenchedCoalLaw G u₀ v₀) L) _)
      ((randomPedigreeLaw parentLaw k).nonneg G)
  · rw [ite_eq_right hS]
    have hq0 : (quenchedCoalLaw G u₀ v₀).mass true = 0 :=
      no_shared_ancestor_implies_no_coal G u₀ v₀ hS
    have hp0 : probability (iid (quenchedCoalLaw G u₀ v₀) L)
        (fun ω => ∃ i : Fin L, ω i = true) = 0 := by
      unfold probability iid
      refine Finset.sum_eq_zero fun ω _ => ?_
      by_cases hex : ∃ i : Fin L, ω i = true
      · obtain ⟨i, hi⟩ := hex
        have hprod : ∏ j : Fin L, (quenchedCoalLaw G u₀ v₀).mass (ω j) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hi, hq0])
        simp [hprod]
      · simp [hex]
    rw [hp0, mul_zero]

theorem annealedCoalLaw_true_eq_one_sub_false {V : Type*} [Fintype V] [DecidableEq V]
    (parentLaw : Law (V × V)) (k : ℕ) (u₀ v₀ : V) :
    (annealedCoalLaw parentLaw k u₀ v₀).mass true =
      1 - (annealedCoalLaw parentLaw k u₀ v₀).mass false := by
  have htot := (annealedCoalLaw parentLaw k u₀ v₀).total
  simp only [Fintype.sum_bool] at htot
  linarith

noncomputable def annealedSurvFrom {V : Type*} [Fintype V] [DecidableEq V]
    (parentLaw : Law (V × V)) (k : ℕ) (init : (V × Bool) × (V × Bool)) : ℝ :=
  ∑ G : GenPedigree V k, (randomPedigreeLaw parentLaw k).mass G *
    (quenchedCoalLawFrom G init).mass false

theorem annealedCoalLaw_false_eq {V : Type*} [Fintype V] [DecidableEq V]
    (parentLaw : Law (V × V)) (k : ℕ) (u₀ v₀ : V) :
    (annealedCoalLaw parentLaw k u₀ v₀).mass false =
      ∑ st : Bool × Bool, (1 / 4 : ℝ) *
        annealedSurvFrom parentLaw k ((u₀, st.1), (v₀, st.2)) := by
  dsimp only [annealedCoalLaw, mixFinLaw, quenchedCoalLaw, uniformFinLaw, annealedSurvFrom]
  have h4 : (1 / (Fintype.card (Bool × Bool) : ℝ)) = (1 / 4 : ℝ) := by norm_num
  simp_rw [h4, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun st _ => ?_
  refine Finset.sum_congr rfl fun G _ => ?_
  ring

theorem annealedSurvFrom_zero {V : Type*} [Fintype V] [DecidableEq V]
    (parentLaw : Law (V × V)) (init : (V × Bool) × (V × Bool)) :
    annealedSurvFrom parentLaw 0 init = 1 := by
  unfold annealedSurvFrom quenchedCoalLawFrom pushforwardFinLaw
  have hseg : ∀ G : GenPedigree V 0,
      (∑ seg : Fin 0 → Bool × Bool,
        if coalescedWithin G init seg = false then (segLaw 0).mass seg else 0) = 1 := by
    intro G
    simp_rw [coalescedWithin_zero, ite_true]
    exact (segLaw 0).total
  simp_rw [hseg, mul_one]
  exact (randomPedigreeLaw parentLaw 0).total

theorem annealedSurvFrom_succ {V : Type*} [Fintype V] [DecidableEq V]
    (parentLaw : Law (V × V)) (k : ℕ) (init : (V × Bool) × (V × Bool)) :
    annealedSurvFrom parentLaw (k + 1) init =
      ∑ G0 : V → V × V, (oneGenLaw parentLaw).mass G0 *
        ∑ c : Bool × Bool, (1 / 4 : ℝ) *
          if (stepPair G0 init c).1 = (stepPair G0 init c).2 then 0
          else annealedSurvFrom parentLaw k (stepPair G0 init c) := by
  unfold annealedSurvFrom quenchedCoalLawFrom pushforwardFinLaw
  rw [Fintype.sum_equiv (finHeadTailEquiv (V → V × V) k) _
    (fun p => (randomPedigreeLaw parentLaw (k + 1)).mass (Fin.cons p.1 p.2) *
      ∑ seg : Fin (k + 1) → Bool × Bool,
        if coalescedWithin (Fin.cons p.1 p.2) init seg = false
        then (segLaw (k + 1)).mass seg else 0)
    (fun G => by
      have h := (finHeadTailEquiv (V → V × V) k).left_inv G
      dsimp [finHeadTailEquiv] at h ⊢
      simp [h])]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun G0 _ => ?_
  have hinner : ∀ Gtail : GenPedigree V k,
      (∑ seg : Fin (k + 1) → Bool × Bool,
        if coalescedWithin (Fin.cons G0 Gtail) init seg = false
        then (segLaw (k + 1)).mass seg else 0) =
      ∑ c : Bool × Bool, (1 / 4 : ℝ) *
        if (stepPair G0 init c).1 = (stepPair G0 init c).2 then 0
        else ∑ segTail : Fin k → Bool × Bool,
          if coalescedWithin Gtail (stepPair G0 init c) segTail = false
          then (segLaw k).mass segTail else 0 := by
    intro Gtail
    rw [Fintype.sum_equiv (finHeadTailEquiv (Bool × Bool) k) _
      (fun q => if coalescedWithin (Fin.cons G0 Gtail) init (Fin.cons q.1 q.2) = false
        then (segLaw (k + 1)).mass (Fin.cons q.1 q.2) else 0)
      (fun seg => by
        have h := (finHeadTailEquiv (Bool × Bool) k).left_inv seg
        dsimp [finHeadTailEquiv] at h ⊢
        simp [h])]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases hcoal : (stepPair G0 init c).1 = (stepPair G0 init c).2
    · rw [ite_eq_left hcoal, mul_zero]
      refine Finset.sum_eq_zero fun segTail _ => ?_
      have hf : coalescedWithin (Fin.cons G0 Gtail) init (Fin.cons c segTail) ≠ false := by
        intro hEq
        exact (coalescedWithin_cons_eq_false G0 Gtail init c segTail |>.mp hEq).1 hcoal
      simp [hf]
    · rw [ite_eq_right hcoal, Finset.mul_sum]
      refine Finset.sum_congr rfl fun segTail _ => ?_
      by_cases ht : coalescedWithin Gtail (stepPair G0 init c) segTail = false
      · have hc : coalescedWithin (Fin.cons G0 Gtail) init (Fin.cons c segTail) = false :=
          (coalescedWithin_cons_eq_false G0 Gtail init c segTail).mpr ⟨hcoal, ht⟩
        simp [hc, ht, segLaw_mass_cons]
      · have hc : coalescedWithin (Fin.cons G0 Gtail) init (Fin.cons c segTail) ≠ false := by
          intro hEq
          exact ht ((coalescedWithin_cons_eq_false G0 Gtail init c segTail).mp hEq).2
        simp [hc, ht]
  simp_rw [randomPedigreeLaw_mass_cons, hinner, mul_assoc, ← Finset.mul_sum]
  congr 1
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases hcoal : (stepPair G0 init c).1 = (stepPair G0 init c).2
  · simp [hcoal]
  · simp only [ite_eq_right hcoal, ← Finset.mul_sum]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun Gtail _ => by ring

noncomputable def survDiff (p_diff p_same : ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => (1 - p_diff) * survDiff p_diff p_same k + (p_diff / 2) * survSame p_diff p_same k
where
  survSame (p_diff p_same : ℝ) : ℕ → ℝ
    | 0 => 1
    | k + 1 => (1 - p_same) * survDiff p_diff p_same k + (p_same / 2) * survSame p_diff p_same k

theorem survDiff_zero (p_diff p_same : ℝ) : survDiff p_diff p_same 0 = 1 := rfl

theorem survSame_zero (p_diff p_same : ℝ) : survDiff.survSame p_diff p_same 0 = 1 := rfl

theorem survDiff_succ (p_diff p_same : ℝ) (k : ℕ) :
    survDiff p_diff p_same (k + 1) =
      (1 - p_diff) * survDiff p_diff p_same k +
        (p_diff / 2) * survDiff.survSame p_diff p_same k :=
  rfl

theorem survSame_succ (p_diff p_same : ℝ) (k : ℕ) :
    survDiff.survSame p_diff p_same (k + 1) =
      (1 - p_same) * survDiff p_diff p_same k +
        (p_same / 2) * survDiff.survSame p_diff p_same k :=
  rfl

theorem annealedSurv_recurrence {V : Type*} [Fintype V] [DecidableEq V]
    (parentLaw : Law (V × V)) (p_diff p_same : ℝ)
    (hdiff : ∀ u v : V, u ≠ v →
      (∑ st : Bool × Bool, (1 / 4 : ℝ) *
        probability (oneGenLaw parentLaw)
          (fun G0 => parentSlot (G0 u) st.1 = parentSlot (G0 v) st.2)) = p_diff)
    (hsame : ∀ (u : V) (s t : Bool), s ≠ t →
      probability (oneGenLaw parentLaw)
        (fun G0 => parentSlot (G0 u) s = parentSlot (G0 u) t) = p_same)
    (k : ℕ) :
    (∀ u v : V, u ≠ v →
      (annealedCoalLaw parentLaw k u v).mass false = survDiff p_diff p_same k) ∧
    (∀ (u : V) (s t : Bool), s ≠ t →
      annealedSurvFrom parentLaw k ((u, s), (u, t)) = survDiff.survSame p_diff p_same k) := by
  classical
  induction k with
  | zero =>
    constructor
    · intro u v _
      rw [annealedCoalLaw_false_eq]
      simp_rw [annealedSurvFrom_zero]
      simp [survDiff_zero]
    · intro u s t _
      exact annealedSurvFrom_zero parentLaw _
  | succ k ih =>
    rcases ih with ⟨ih_diff, ih_same⟩
    have hstep_eval : ∀ (G0 : V → V × V) (u v : V) (s t : Bool),
        (∑ c : Bool × Bool, (1 / 4 : ℝ) *
          if (stepPair G0 ((u, s), (v, t)) c).1 = (stepPair G0 ((u, s), (v, t)) c).2 then 0
          else annealedSurvFrom parentLaw k (stepPair G0 ((u, s), (v, t)) c)) =
        if parentSlot (G0 u) s = parentSlot (G0 v) t
        then (1 / 2 : ℝ) * survDiff.survSame p_diff p_same k
        else survDiff p_diff p_same k := by
      intro G0 u v s t
      by_cases hw : parentSlot (G0 u) s = parentSlot (G0 v) t
      · rw [ite_eq_left hw, Fintype.sum_prod_type]
        simp only [stepPair, hw, Fintype.sum_bool, Prod.mk.injEq, true_and,
          Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte, mul_zero, zero_add, add_zero]
        rw [ih_same (parentSlot (G0 v) t) true false (by decide),
          ih_same (parentSlot (G0 v) t) false true (by decide)]
        ring
      · rw [ite_eq_right hw]
        have hne : ∀ c : Bool × Bool,
            (stepPair G0 ((u, s), (v, t)) c).1 ≠ (stepPair G0 ((u, s), (v, t)) c).2 := by
          intro c hEq
          exact hw (congrArg Prod.fst hEq)
        have hsum :
            (∑ c : Bool × Bool, (1 / 4 : ℝ) *
              if (stepPair G0 ((u, s), (v, t)) c).1 = (stepPair G0 ((u, s), (v, t)) c).2 then 0
              else annealedSurvFrom parentLaw k (stepPair G0 ((u, s), (v, t)) c)) =
            (annealedCoalLaw parentLaw k (parentSlot (G0 u) s)
              (parentSlot (G0 v) t)).mass false := by
          rw [annealedCoalLaw_false_eq]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [ite_eq_right (hne c)]
          rfl
        rw [hsum, ih_diff (parentSlot (G0 u) s) (parentSlot (G0 v) t) hw]
    have hprob_lin : ∀ (E : (V → V × V) → Prop) [DecidablePred E] (a b : ℝ),
        (∑ G0 : V → V × V, (oneGenLaw parentLaw).mass G0 * (if E G0 then a else b)) =
          (1 - probability (oneGenLaw parentLaw) E) * b +
            probability (oneGenLaw parentLaw) E * a := by
      intro E _ a b
      have h1 :
          (∑ G0 : V → V × V, (oneGenLaw parentLaw).mass G0 * (if E G0 then a else b)) =
            (∑ G0 : V → V × V, if E G0 then (oneGenLaw parentLaw).mass G0 else 0) * a +
            (∑ G0 : V → V × V, if ¬ E G0 then (oneGenLaw parentLaw).mass G0 else 0) * b := by
        simp_rw [Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun G0 _ => ?_
        by_cases h : E G0 <;> simp [h]
      have hE1 : (∑ G0 : V → V × V, if E G0 then (oneGenLaw parentLaw).mass G0 else 0) =
          probability (oneGenLaw parentLaw) E := by
        unfold probability
        refine Finset.sum_congr rfl fun G0 _ => by by_cases h : E G0 <;> simp [h]
      have hE2 : (∑ G0 : V → V × V, if ¬ E G0 then (oneGenLaw parentLaw).mass G0 else 0) =
          probability (oneGenLaw parentLaw) (fun G0 => ¬ E G0) := by
        unfold probability
        refine Finset.sum_congr rfl fun G0 _ => by by_cases h : E G0 <;> simp [h]
      rw [h1, hE1, hE2, probability_complement]
      ring
    constructor
    · intro u v huv
      rw [annealedCoalLaw_false_eq, survDiff_succ]
      simp_rw [annealedSurvFrom_succ, hstep_eval, hprob_lin]
      have htot4 : (∑ _st : Bool × Bool, (1 / 4 : ℝ)) = 1 := by norm_num
      calc
        ∑ st : Bool × Bool, (1 / 4 : ℝ) *
            ((1 - probability (oneGenLaw parentLaw)
                (fun G0 => parentSlot (G0 u) st.1 = parentSlot (G0 v) st.2)) *
              survDiff p_diff p_same k +
              probability (oneGenLaw parentLaw)
                (fun G0 => parentSlot (G0 u) st.1 = parentSlot (G0 v) st.2) *
              ((1 / 2 : ℝ) * survDiff.survSame p_diff p_same k))
            = (∑ _st : Bool × Bool, (1 / 4 : ℝ)) * survDiff p_diff p_same k -
              (∑ st : Bool × Bool, (1 / 4 : ℝ) *
                probability (oneGenLaw parentLaw)
                  (fun G0 => parentSlot (G0 u) st.1 = parentSlot (G0 v) st.2)) *
                survDiff p_diff p_same k +
              (∑ st : Bool × Bool, (1 / 4 : ℝ) *
                probability (oneGenLaw parentLaw)
                  (fun G0 => parentSlot (G0 u) st.1 = parentSlot (G0 v) st.2)) *
                ((1 / 2 : ℝ) * survDiff.survSame p_diff p_same k) := by
              simp_rw [Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun st _ => by ring
        _ = (1 - p_diff) * survDiff p_diff p_same k +
              (p_diff / 2) * survDiff.survSame p_diff p_same k := by
              rw [htot4, hdiff u v huv]
              ring
    · intro u s t hst
      rw [annealedSurvFrom_succ, survSame_succ]
      simp_rw [hstep_eval, hprob_lin, hsame u s t hst]
      ring

private theorem survDiff_selfing_eq (q : ℝ) (k : ℕ) :
    survDiff (2 * q) (2 * q) k = (1 - q) ^ k ∧
    survDiff.survSame (2 * q) (2 * q) k = (1 - q) ^ k := by
  induction k with
  | zero =>
    simp [survDiff_zero, survSame_zero]
  | succ k ih =>
    rcases ih with ⟨h1, h2⟩
    constructor
    · rw [survDiff_succ, h1, h2]
      ring
    · rw [survSame_succ, h1, h2]
      ring

private theorem survDiff_noSelf_props {q : ℝ} (hq0 : 0 ≤ q) (hq4 : q ≤ 1 / 4) :
    ∀ k : ℕ,
      0 ≤ survDiff (2 * q) 0 k ∧
      0 ≤ survDiff.survSame (2 * q) 0 k ∧
      survDiff (2 * q) 0 (k + 1) ≤ survDiff (2 * q) 0 k ∧
      survDiff (2 * q) 0 k ≤ survDiff.survSame (2 * q) 0 k := by
  intro k
  induction k with
  | zero =>
    refine ⟨by simp [survDiff_zero], by simp [survSame_zero], ?_, ?_⟩
    · rw [survDiff_succ, survDiff_zero, survSame_zero]
      linarith
    · simp [survDiff_zero, survSame_zero]
  | succ k ih =>
    rcases ih with ⟨hnn, hsnn, hmono, hle⟩
    have hsame_eq : survDiff.survSame (2 * q) 0 (k + 1) = survDiff (2 * q) 0 k := by
      rw [survSame_succ]
      ring
    have hnn1 : 0 ≤ survDiff (2 * q) 0 (k + 1) := by
      rw [survDiff_succ]
      have h1 : 0 ≤ 1 - 2 * q := by linarith
      nlinarith
    have h2ge : survDiff (2 * q) 0 k ≤ 2 * survDiff (2 * q) 0 (k + 1) := by
      rw [survDiff_succ]
      have h1 : 1 ≤ 2 * (1 - 2 * q) := by linarith
      nlinarith
    have hmono1 : survDiff (2 * q) 0 (k + 2) ≤ survDiff (2 * q) 0 (k + 1) := by
      rw [survDiff_succ, hsame_eq]
      have hdiff : survDiff (2 * q) 0 (k + 1) -
          ((1 - 2 * q) * survDiff (2 * q) 0 (k + 1) + 2 * q / 2 * survDiff (2 * q) 0 k) =
          q * (2 * survDiff (2 * q) 0 (k + 1) - survDiff (2 * q) 0 k) := by ring
      nlinarith
    refine ⟨hnn1, hsame_eq ▸ hnn, hmono1, hsame_eq ▸ hmono⟩

private theorem survDiff_noSelf_lower {q : ℝ} (hq0 : 0 ≤ q) (hq4 : q ≤ 1 / 4) (k : ℕ) :
    (1 - q) ^ k ≤ survDiff (2 * q) 0 k := by
  induction k with
  | zero =>
    simp [survDiff_zero]
  | succ k ih =>
    have hle := (survDiff_noSelf_props hq0 hq4 k).2.2.2
    rw [survDiff_succ, pow_succ']
    have hstep : (1 - q) * survDiff (2 * q) 0 k ≤
        (1 - 2 * q) * survDiff (2 * q) 0 k + 2 * q / 2 * survDiff.survSame (2 * q) 0 k := by
      nlinarith
    have h1q : 0 ≤ 1 - q := by linarith
    exact (mul_le_mul_of_nonneg_left ih h1q).trans hstep

private theorem survDiff_noSelf_upper_even {q : ℝ} (hq0 : 0 ≤ q) (hq4 : q ≤ 1 / 4) (m : ℕ) :
    survDiff (2 * q) 0 (2 * m) ≤ (1 - q) ^ m := by
  induction m with
  | zero =>
    simp [survDiff_zero]
  | succ m ih =>
    have hprops := survDiff_noSelf_props hq0 hq4 (2 * m)
    have hsame_eq : survDiff.survSame (2 * q) 0 (2 * m + 1) = survDiff (2 * q) 0 (2 * m) := by
      rw [survSame_succ]
      ring
    have hstep : survDiff (2 * q) 0 (2 * m + 2) ≤ (1 - q) * survDiff (2 * q) 0 (2 * m) := by
      rw [survDiff_succ, hsame_eq]
      have h12q : 0 ≤ 1 - 2 * q := by linarith
      nlinarith [hprops.2.2.1]
    have h1q : 0 ≤ 1 - q := by linarith
    have heq : 2 * (m + 1) = 2 * m + 2 := by ring
    rw [heq, pow_succ']
    exact hstep.trans (mul_le_mul_of_nonneg_left ih h1q)

private theorem survDiff_noSelf_antitone {q : ℝ} (hq0 : 0 ≤ q) (hq4 : q ≤ 1 / 4)
    {a b : ℕ} (hab : a ≤ b) :
    survDiff (2 * q) 0 b ≤ survDiff (2 * q) 0 a := by
  induction b with
  | zero =>
    have ha : a = 0 := Nat.le_zero.mp hab
    subst ha
    exact le_rfl
  | succ b ih =>
    by_cases h : a = b + 1
    · subst h
      exact le_rfl
    · have hab' : a ≤ b := by omega
      exact (survDiff_noSelf_props hq0 hq4 b).2.2.1.trans (ih hab')

private theorem survDiff_noSelf_upper {q : ℝ} (hq0 : 0 ≤ q) (hq4 : q ≤ 1 / 4) (k : ℕ) :
    survDiff (2 * q) 0 k ≤ (1 - q) ^ (k / 2) := by
  have hle : 2 * (k / 2) ≤ k := Nat.mul_div_le k 2
  exact (survDiff_noSelf_antitone hq0 hq4 hle).trans (survDiff_noSelf_upper_even hq0 hq4 (k / 2))

private theorem one_sub_pow_le_mul {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (m : ℕ) :
    1 - (1 - q) ^ m ≤ (m : ℝ) * q := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1q : 0 ≤ 1 - q := by linarith
    have hpow_le : (1 - q) ^ m ≤ 1 := pow_le_one₀ h1q (by linarith)
    rw [pow_succ', Nat.cast_succ]
    nlinarith

private theorem one_add_mul_le_pow_nonneg {q : ℝ} (hq0 : 0 ≤ q) (m : ℕ) :
    1 + (m : ℝ) * q ≤ (1 + q) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', Nat.cast_succ]
    have hmq2 : 0 ≤ (m : ℝ) * q * q := by positivity
    nlinarith

private theorem one_sub_pow_ge_half_mul {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {m : ℕ}
    (hmq : (m : ℝ) * q ≤ 1) :
    (m : ℝ) * q / 2 ≤ 1 - (1 - q) ^ m := by
  have h1q_pos : 0 < 1 + q := by linarith
  have h1mq_pos : 0 < 1 + (m : ℝ) * q := by positivity
  have hprod : (1 - q) * (1 + q) ≤ 1 := by nlinarith
  have hle_inv : 1 - q ≤ 1 / (1 + q) := (le_div_iff₀ h1q_pos).mpr hprod
  have hpow : (1 - q) ^ m ≤ 1 / (1 + q) ^ m := by
    calc
      (1 - q) ^ m ≤ (1 / (1 + q)) ^ m := pow_le_pow_left₀ (by linarith) hle_inv m
      _ = 1 / (1 + q) ^ m := by rw [one_div_pow]
  have hbern := one_add_mul_le_pow_nonneg hq0 m
  have hpow2 : (1 - q) ^ m ≤ 1 / (1 + (m : ℝ) * q) :=
    hpow.trans (one_div_le_one_div_of_le h1mq_pos hbern)
  have hsub : 1 - 1 / (1 + (m : ℝ) * q) = (m : ℝ) * q / (1 + (m : ℝ) * q) := by
    field_simp [ne_of_gt h1mq_pos]
    ring
  have hhalf : (m : ℝ) * q / 2 ≤ (m : ℝ) * q / (1 + (m : ℝ) * q) := by
    have hmq_nn : 0 ≤ (m : ℝ) * q := by positivity
    rw [div_le_div_iff₀ (by norm_num) h1mq_pos]
    nlinarith
  linarith

private theorem oneGenLaw_same_ind_selfing (N : ℕ) (hN : 0 < N)
    (u : Fin N) {s t : Bool} (hst : s ≠ t) :
    probability (oneGenLaw (parentPairLawSelfing N hN))
      (fun G0 => parentSlot (G0 u) s = parentSlot (G0 u) t) = 1 / (N : ℝ) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  rw [probability_eq_rejection_dec]
  have hc := piFinLaw_expectation_coord (fun _ : Fin N => parentPairLawSelfing N hN) u
    (fun p => if parentSlot p s = parentSlot p t then (1 : ℝ) else 0)
  have hself :
      rejection (parentPairLawSelfing N hN)
          (fun p => if parentSlot p s = parentSlot p t then (1 : ℝ) else 0) =
        1 / (N : ℝ) := by
    unfold rejection parentPairLawSelfing parentSlot
    rw [Fintype.sum_prod_type]
    cases s <;> cases t
    · exact (hst rfl).elim
    · simp only [Bool.false_eq_true, ↓reduceIte, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      field_simp [hN0]
    · simp only [Bool.false_eq_true, ↓reduceIte, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      field_simp [hN0]
    · exact (hst rfl).elim
  simpa [oneGenLaw, hself] using hc

private theorem oneGenLaw_same_ind_monoecy (N : ℕ) (hN : 2 ≤ N)
    (u : Fin N) {s t : Bool} (hst : s ≠ t) :
    probability (oneGenLaw (parentPairLawMonoecy N hN))
      (fun G0 => parentSlot (G0 u) s = parentSlot (G0 u) t) = 0 := by
  rw [probability_eq_rejection_dec]
  have hc := piFinLaw_expectation_coord (fun _ : Fin N => parentPairLawMonoecy N hN) u
    (fun p => if parentSlot p s = parentSlot p t then (1 : ℝ) else 0)
  have hzero :
      rejection (parentPairLawMonoecy N hN)
          (fun p => if parentSlot p s = parentSlot p t then (1 : ℝ) else 0) = 0 := by
    unfold rejection parentPairLawMonoecy parentSlot
    refine Finset.sum_eq_zero fun p _ => ?_
    cases s <;> cases t
    · exact (hst rfl).elim
    · by_cases h : p.1 = p.2 <;> simp [h]
    · by_cases h : p.1 = p.2
      · simp [h]
      · simp [h, Ne.symm h]
    · exact (hst rfl).elim
  simpa [oneGenLaw, hzero] using hc

private theorem oneGenLaw_same_ind_twoSex (Nf Nm : ℕ) (hNf : 0 < Nf) (hNm : 0 < Nm)
    (u : Fin Nf ⊕ Fin Nm) {s t : Bool} (hst : s ≠ t) :
    probability (oneGenLaw (parentPairLawTwoSex Nf Nm hNf hNm))
      (fun G0 => parentSlot (G0 u) s = parentSlot (G0 u) t) = 0 := by
  rw [probability_eq_rejection_dec]
  have hc := piFinLaw_expectation_coord
    (fun _ : Fin Nf ⊕ Fin Nm => parentPairLawTwoSex Nf Nm hNf hNm) u
    (fun p => if parentSlot p s = parentSlot p t then (1 : ℝ) else 0)
  have hzero :
      rejection (parentPairLawTwoSex Nf Nm hNf hNm)
          (fun p => if parentSlot p s = parentSlot p t then (1 : ℝ) else 0) = 0 := by
    unfold rejection parentPairLawTwoSex parentSlot
    refine Finset.sum_eq_zero fun p _ => ?_
    rcases p with ⟨a, b⟩
    cases a <;> cases b <;> cases s <;> cases t <;> simp at hst ⊢
  simpa [oneGenLaw, hzero] using hc

private theorem avg_slot_prob_eq_two_mul_oneStep {V : Type*} [Fintype V] [DecidableEq V]
    (parentLaw : Law (V × V)) (u v : V) :
    (∑ st : Bool × Bool, (1 / 4 : ℝ) *
      probability (oneGenLaw parentLaw)
        (fun G0 => parentSlot (G0 u) st.1 = parentSlot (G0 v) st.2)) =
      2 * oneStepCoalProb parentLaw u v := by
  rw [oneStepCoalProb_eq, Fintype.sum_prod_type, ← mul_assoc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => by ring

theorem annealed_coal_selfing_eq (N : ℕ) (hN : 0 < N) (k : ℕ)
    {u₀ v₀ : Fin N} (huv : u₀ ≠ v₀) :
    (annealedCoalLaw (parentPairLawSelfing N hN) k u₀ v₀).mass false =
      (1 - 1 / (2 * (N : ℝ))) ^ k ∧
    (annealedCoalLaw (parentPairLawSelfing N hN) k u₀ v₀).mass true =
      1 - (1 - 1 / (2 * (N : ℝ))) ^ k := by
  have hrec := annealedSurv_recurrence (parentPairLawSelfing N hN)
    (2 * (1 / (2 * (N : ℝ)))) (2 * (1 / (2 * (N : ℝ))))
    (fun u v hne => by
      rw [avg_slot_prob_eq_two_mul_oneStep, annealed_one_step_coal_selfing N hN hne])
    (fun u s t hst => by
      rw [oneGenLaw_same_ind_selfing N hN u hst]
      ring) k
  have hfalse : (annealedCoalLaw (parentPairLawSelfing N hN) k u₀ v₀).mass false =
      (1 - 1 / (2 * (N : ℝ))) ^ k := by
    rw [hrec.1 u₀ v₀ huv, (survDiff_selfing_eq (1 / (2 * (N : ℝ))) k).1]
  refine ⟨hfalse, ?_⟩
  rw [annealedCoalLaw_true_eq_one_sub_false, hfalse]

theorem annealed_pair_recent_coalescence_lower_selfing (N : ℕ) (hN : 0 < N) {k : ℕ}
    (hkN : k ≤ N) {u₀ v₀ : Fin N} (huv : u₀ ≠ v₀) :
    (1 / 4 : ℝ) * (k : ℝ) / (N : ℝ) ≤
      (annealedCoalLaw (parentPairLawSelfing N hN) k u₀ v₀).mass true := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hkN' : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast hkN
  rw [(annealed_coal_selfing_eq N hN k huv).2]
  have hq0 : 0 ≤ 1 / (2 * (N : ℝ)) := by positivity
  have hq1 : 1 / (2 * (N : ℝ)) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  have hmq : (k : ℝ) * (1 / (2 * (N : ℝ))) ≤ 1 := by
    rw [mul_one_div, div_le_one (by positivity)]
    linarith
  have hlb := one_sub_pow_ge_half_mul hq0 hq1 hmq
  refine le_trans ?_ hlb
  apply le_of_eq
  ring

theorem annealed_pair_recent_coalescence_upper_selfing (N : ℕ) (hN : 0 < N) (k : ℕ)
    {u₀ v₀ : Fin N} (huv : u₀ ≠ v₀) :
    (annealedCoalLaw (parentPairLawSelfing N hN) k u₀ v₀).mass true ≤
      (k : ℝ) / (2 * (N : ℝ)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  rw [(annealed_coal_selfing_eq N hN k huv).2]
  have hq0 : 0 ≤ 1 / (2 * (N : ℝ)) := by positivity
  have hq1 : 1 / (2 * (N : ℝ)) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  refine (one_sub_pow_le_mul hq0 hq1 k).trans_eq ?_
  ring

theorem annealed_pair_recent_coalescence_lower_monoecy (N : ℕ) (hN : 2 ≤ N) {k : ℕ}
    (hk2 : 2 ≤ k) (hkN : k ≤ N) {u₀ v₀ : Fin N} (huv : u₀ ≠ v₀) :
    (1 / 16 : ℝ) * (k : ℝ) / (N : ℝ) ≤
      (annealedCoalLaw (parentPairLawMonoecy N hN) k u₀ v₀).mass true := by
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hkN' : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast hkN
  have hrec := annealedSurv_recurrence (parentPairLawMonoecy N hN)
    (2 * (1 / (2 * (N : ℝ)))) 0
    (fun u v hne => by
      rw [avg_slot_prob_eq_two_mul_oneStep, annealed_one_step_coal_monoecy N hN hne])
    (fun u s t hst => oneGenLaw_same_ind_monoecy N hN u hst) k
  rw [annealedCoalLaw_true_eq_one_sub_false, hrec.1 u₀ v₀ huv]
  have hq0 : 0 ≤ 1 / (2 * (N : ℝ)) := by positivity
  have hq4 : 1 / (2 * (N : ℝ)) ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hup := survDiff_noSelf_upper hq0 hq4 k
  have hm_ge : (k : ℝ) / 4 ≤ ((k / 2 : ℕ) : ℝ) := by
    have hnat : k ≤ 4 * (k / 2) := by omega
    have hcast : (k : ℝ) ≤ 4 * ((k / 2 : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith
  have hm_le : ((k / 2 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.div_le_self k 2
  have hmq : ((k / 2 : ℕ) : ℝ) * (1 / (2 * (N : ℝ))) ≤ 1 := by
    rw [mul_one_div, div_le_one (by positivity)]
    linarith
  have hlb := one_sub_pow_ge_half_mul hq0 (by linarith) hmq
  have hstep : (1 / 16 : ℝ) * (k : ℝ) / (N : ℝ) ≤
      ((k / 2 : ℕ) : ℝ) * (1 / (2 * (N : ℝ))) / 2 := by
    have hmul : (k : ℝ) / 4 * (1 / (2 * (N : ℝ))) / 2 ≤
        ((k / 2 : ℕ) : ℝ) * (1 / (2 * (N : ℝ))) / 2 := by
      refine div_le_div_of_nonneg_right ?_ (by norm_num)
      exact mul_le_mul_of_nonneg_right hm_ge hq0
    refine le_trans ?_ hmul
    apply le_of_eq
    ring
  linarith

theorem annealed_pair_recent_coalescence_upper_monoecy (N : ℕ) (hN : 2 ≤ N) (k : ℕ)
    {u₀ v₀ : Fin N} (huv : u₀ ≠ v₀) :
    (annealedCoalLaw (parentPairLawMonoecy N hN) k u₀ v₀).mass true ≤
      (k : ℝ) / (2 * (N : ℝ)) := by
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hrec := annealedSurv_recurrence (parentPairLawMonoecy N hN)
    (2 * (1 / (2 * (N : ℝ)))) 0
    (fun u v hne => by
      rw [avg_slot_prob_eq_two_mul_oneStep, annealed_one_step_coal_monoecy N hN hne])
    (fun u s t hst => oneGenLaw_same_ind_monoecy N hN u hst) k
  rw [annealedCoalLaw_true_eq_one_sub_false, hrec.1 u₀ v₀ huv]
  have hq0 : 0 ≤ 1 / (2 * (N : ℝ)) := by positivity
  have hq4 : 1 / (2 * (N : ℝ)) ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hlow := survDiff_noSelf_lower hq0 hq4 k
  have hup := one_sub_pow_le_mul hq0 (by linarith) k
  have heq : (k : ℝ) * (1 / (2 * (N : ℝ))) = (k : ℝ) / (2 * (N : ℝ)) := by ring
  linarith

theorem two_mul_min_le_effectiveSize_twoSex (Nf Nm : ℕ) (hNf : 0 < Nf) (hNm : 0 < Nm) :
    2 * ((min Nf Nm : ℕ) : ℝ) ≤ effectiveSize (.twoSex Nf Nm) := by
  have hf : (0 : ℝ) < (Nf : ℝ) := Nat.cast_pos.mpr hNf
  have hm : (0 : ℝ) < (Nm : ℝ) := Nat.cast_pos.mpr hNm
  unfold effectiveSize
  rw [le_div_iff₀ (by positivity)]
  by_cases h : Nf ≤ Nm
  · rw [min_eq_left h]
    have h' : (Nf : ℝ) ≤ (Nm : ℝ) := by exact_mod_cast h
    nlinarith
  · rw [min_eq_right (le_of_not_ge h)]
    have h' : (Nm : ℝ) ≤ (Nf : ℝ) := by exact_mod_cast le_of_not_ge h
    nlinarith

theorem annealed_pair_recent_coalescence_lower_twoSex (Nf Nm : ℕ) (hNf : 0 < Nf) (hNm : 0 < Nm)
    {k : ℕ} (hk2 : 2 ≤ k) (hkNe : (k : ℝ) ≤ effectiveSize (.twoSex Nf Nm))
    {u₀ v₀ : Fin Nf ⊕ Fin Nm} (huv : u₀ ≠ v₀) :
    (1 / 16 : ℝ) * (k : ℝ) / effectiveSize (.twoSex Nf Nm) ≤
      (annealedCoalLaw (parentPairLawTwoSex Nf Nm hNf hNm) k u₀ v₀).mass true := by
  set Ne := effectiveSize (.twoSex Nf Nm)
  have hNe_pos : 0 < Ne := effectiveSize_pos (m := .twoSex Nf Nm) ⟨hNf, hNm⟩
  have hmin1 : (1 : ℝ) ≤ ((min Nf Nm : ℕ) : ℝ) := by exact_mod_cast lt_min hNf hNm
  have hNe2 : 2 ≤ Ne := by
    have h := two_mul_min_le_effectiveSize_twoSex Nf Nm hNf hNm
    linarith
  have hrec := annealedSurv_recurrence (parentPairLawTwoSex Nf Nm hNf hNm)
    (2 * (1 / (2 * Ne))) 0
    (fun u v hne => by
      rw [avg_slot_prob_eq_two_mul_oneStep,
        annealed_one_step_coal_twoSex_eq_effectiveSize Nf Nm hNf hNm hne])
    (fun u s t hst => oneGenLaw_same_ind_twoSex Nf Nm hNf hNm u hst) k
  rw [annealedCoalLaw_true_eq_one_sub_false, hrec.1 u₀ v₀ huv]
  have hq0 : 0 ≤ 1 / (2 * Ne) := by positivity
  have hq4 : 1 / (2 * Ne) ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hup := survDiff_noSelf_upper hq0 hq4 k
  have hm_ge : (k : ℝ) / 4 ≤ ((k / 2 : ℕ) : ℝ) := by
    have hnat : k ≤ 4 * (k / 2) := by omega
    have hcast : (k : ℝ) ≤ 4 * ((k / 2 : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith
  have hm_le : ((k / 2 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.div_le_self k 2
  have hmq : ((k / 2 : ℕ) : ℝ) * (1 / (2 * Ne)) ≤ 1 := by
    rw [mul_one_div, div_le_one (by positivity)]
    linarith
  have hlb := one_sub_pow_ge_half_mul hq0 (by linarith) hmq
  have hstep : (1 / 16 : ℝ) * (k : ℝ) / Ne ≤
      ((k / 2 : ℕ) : ℝ) * (1 / (2 * Ne)) / 2 := by
    have hmul : (k : ℝ) / 4 * (1 / (2 * Ne)) / 2 ≤
        ((k / 2 : ℕ) : ℝ) * (1 / (2 * Ne)) / 2 := by
      refine div_le_div_of_nonneg_right ?_ (by norm_num)
      exact mul_le_mul_of_nonneg_right hm_ge hq0
    refine le_trans ?_ hmul
    apply le_of_eq
    ring
  linarith

theorem annealed_pair_recent_coalescence_upper_twoSex (Nf Nm : ℕ) (hNf : 0 < Nf) (hNm : 0 < Nm)
    (k : ℕ) {u₀ v₀ : Fin Nf ⊕ Fin Nm} (huv : u₀ ≠ v₀) :
    (annealedCoalLaw (parentPairLawTwoSex Nf Nm hNf hNm) k u₀ v₀).mass true ≤
      (k : ℝ) / (2 * effectiveSize (.twoSex Nf Nm)) := by
  set Ne := effectiveSize (.twoSex Nf Nm)
  have hNe_pos : 0 < Ne := effectiveSize_pos (m := .twoSex Nf Nm) ⟨hNf, hNm⟩
  have hmin1 : (1 : ℝ) ≤ ((min Nf Nm : ℕ) : ℝ) := by exact_mod_cast lt_min hNf hNm
  have hNe2 : 2 ≤ Ne := by
    have h := two_mul_min_le_effectiveSize_twoSex Nf Nm hNf hNm
    linarith
  have hrec := annealedSurv_recurrence (parentPairLawTwoSex Nf Nm hNf hNm)
    (2 * (1 / (2 * Ne))) 0
    (fun u v hne => by
      rw [avg_slot_prob_eq_two_mul_oneStep,
        annealed_one_step_coal_twoSex_eq_effectiveSize Nf Nm hNf hNm hne])
    (fun u s t hst => oneGenLaw_same_ind_twoSex Nf Nm hNf hNm u hst) k
  rw [annealedCoalLaw_true_eq_one_sub_false, hrec.1 u₀ v₀ huv]
  have hq0 : 0 ≤ 1 / (2 * Ne) := by positivity
  have hq4 : 1 / (2 * Ne) ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hlow := survDiff_noSelf_lower hq0 hq4 k
  have hup := one_sub_pow_le_mul hq0 (by linarith) k
  have heq : (k : ℝ) * (1 / (2 * Ne)) = (k : ℝ) / (2 * Ne) := by ring
  linarith

end MendelianGeneDrop

section UnconditionalDichotomy

private theorem horizonK_le_self (N : ℕ) : horizonK N ≤ N := by
  unfold horizonK
  by_cases hN : N = 0
  · subst hN
    simp
  · have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
    have hlog_le : Real.log (N : ℝ) ≤ (N : ℝ) - 1 := Real.log_le_sub_one_of_pos hNpos
    have hlog4 : 1 ≤ 4 * Real.log 4 := by
      have hneg : (3 / 4 : ℝ) ≤ Real.exp (-(1 / 4 : ℝ)) := by
        linarith [Real.add_one_le_exp (-(1 / 4 : ℝ))]
      have hinv : Real.exp (1 / 4 : ℝ) ≤ 4 := by
        have hpos := Real.exp_pos (1 / 4 : ℝ)
        have hmul : (3 / 4 : ℝ) * Real.exp (1 / 4 : ℝ) ≤ 1 := by
          have h1 := mul_le_mul_of_nonneg_right hneg hpos.le
          rwa [Real.exp_neg, inv_mul_cancel₀ (ne_of_gt hpos)] at h1
        linarith
      have hlog := Real.log_le_log (Real.exp_pos (1 / 4 : ℝ)) hinv
      rw [Real.log_exp] at hlog
      linarith
    have hdiv : Real.log (N : ℝ) / (4 * Real.log 4) ≤ (N : ℝ) := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith [Real.log_nonneg (by exact_mod_cast Nat.pos_of_ne_zero hN : (1 : ℝ) ≤ (N : ℝ))]
    exact Nat.floor_le_of_le hdiv

private theorem horizonK_eventually_ge_two (N : ℕ → ℕ)
    (hN : Tendsto (fun n => (N n : ℝ)) atTop atTop) :
    ∀ᶠ n in atTop, 2 ≤ horizonK (N n) := by
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hlog : ∀ᶠ n in atTop, 8 * Real.log 4 ≤ Real.log (N n : ℝ) :=
    (Real.tendsto_log_atTop.comp hN).eventually_ge_atTop (8 * Real.log 4)
  filter_upwards [hlog] with n hn
  unfold horizonK
  exact Nat.le_floor (by
    rw [Nat.cast_ofNat, le_div_iff₀ (by positivity)]
    linarith)

theorem unconditional_pedigree_breakdown_tendsto_one_selfing
    (L N : ℕ → ℕ) (hN_pos : ∀ n, 0 < N n)
    (u₀ v₀ : ∀ n, Fin (N n)) (huv : ∀ n, u₀ n ≠ v₀ n)
    (hN : Tendsto (fun n => (N n : ℝ)) atTop atTop)
    (h_ratio : Tendsto (fun n => (L n : ℝ) * Real.log (N n : ℝ) / (N n : ℝ)) atTop atTop) :
    Tendsto
      (fun n => totalVariation
        (pedigreeMultiLocusCoalLaw (parentPairLawSelfing (N n) (hN_pos n))
          (horizonK (N n)) (L n) (u₀ n) (v₀ n))
        (iid (annealedCoalLaw (parentPairLawSelfing (N n) (hN_pos n))
          (horizonK (N n)) (u₀ n) (v₀ n)) (L n)))
      atTop (nhds 1) := by
  refine pedigree_law_breakdown_tendsto_one (X := fun _ => Bool) L N (fun n => (N n : ℝ))
    (fun n => pedigreeMultiLocusCoalLaw (parentPairLawSelfing (N n) (hN_pos n))
      (horizonK (N n)) (L n) (u₀ n) (v₀ n))
    (fun n => annealedCoalLaw (parentPairLawSelfing (N n) (hN_pos n))
      (horizonK (N n)) (u₀ n) (v₀ n))
    (fun _ b => b = true) (fun n ω => ∃ i : Fin (L n), ω i = true)
    (C := 4 / 3) (c := 1 / 4) (by norm_num) (by norm_num)
    (Eventually.of_forall fun _ _ h => h)
    (Eventually.of_forall fun n =>
      (pedigreeMultiLocusCoalLaw_exists_true_le _ _ _ _ _).trans
        (shared_ancestor_prob_le_selfing (N n) (hN_pos n) (huv n) (horizonK (N n))))
    (Eventually.of_forall fun n => by
      have hp : probability (annealedCoalLaw (parentPairLawSelfing (N n) (hN_pos n))
          (horizonK (N n)) (u₀ n) (v₀ n)) (fun b => b = true) =
          (annealedCoalLaw (parentPairLawSelfing (N n) (hN_pos n))
            (horizonK (N n)) (u₀ n) (v₀ n)).mass true := by
        simp [probability]
      rw [hp]
      exact annealed_pair_recent_coalescence_lower_selfing (N n) (hN_pos n)
        (horizonK_le_self (N n)) (huv n))
    hN h_ratio

theorem unconditional_pedigree_breakdown_tendsto_one_monoecy
    (L N : ℕ → ℕ) (hN2 : ∀ n, 2 ≤ N n)
    (u₀ v₀ : ∀ n, Fin (N n)) (huv : ∀ n, u₀ n ≠ v₀ n)
    (hN : Tendsto (fun n => (N n : ℝ)) atTop atTop)
    (h_ratio : Tendsto (fun n => (L n : ℝ) * Real.log (N n : ℝ) / (N n : ℝ)) atTop atTop) :
    Tendsto
      (fun n => totalVariation
        (pedigreeMultiLocusCoalLaw (parentPairLawMonoecy (N n) (hN2 n))
          (horizonK (N n)) (L n) (u₀ n) (v₀ n))
        (iid (annealedCoalLaw (parentPairLawMonoecy (N n) (hN2 n))
          (horizonK (N n)) (u₀ n) (v₀ n)) (L n)))
      atTop (nhds 1) := by
  refine pedigree_law_breakdown_tendsto_one (X := fun _ => Bool) L N (fun n => (N n : ℝ))
    (fun n => pedigreeMultiLocusCoalLaw (parentPairLawMonoecy (N n) (hN2 n))
      (horizonK (N n)) (L n) (u₀ n) (v₀ n))
    (fun n => annealedCoalLaw (parentPairLawMonoecy (N n) (hN2 n))
      (horizonK (N n)) (u₀ n) (v₀ n))
    (fun _ b => b = true) (fun n ω => ∃ i : Fin (L n), ω i = true)
    (C := 4 / 3) (c := 1 / 16) (by norm_num) (by norm_num)
    (Eventually.of_forall fun _ _ h => h)
    (Eventually.of_forall fun n =>
      (pedigreeMultiLocusCoalLaw_exists_true_le _ _ _ _ _).trans
        (shared_ancestor_prob_le_monoecy (N n) (hN2 n) (huv n) (horizonK (N n))))
    ?_ hN h_ratio
  filter_upwards [horizonK_eventually_ge_two N hN] with n hk2
  have hp : probability (annealedCoalLaw (parentPairLawMonoecy (N n) (hN2 n))
      (horizonK (N n)) (u₀ n) (v₀ n)) (fun b => b = true) =
      (annealedCoalLaw (parentPairLawMonoecy (N n) (hN2 n))
        (horizonK (N n)) (u₀ n) (v₀ n)).mass true := by
    simp [probability]
  rw [hp]
  exact annealed_pair_recent_coalescence_lower_monoecy (N n) (hN2 n) hk2
    (horizonK_le_self (N n)) (huv n)

theorem unconditional_pedigree_breakdown_tendsto_one_twoSex
    (L Nf Nm : ℕ → ℕ) (hNf : ∀ n, 0 < Nf n) (hNm : ∀ n, 0 < Nm n)
    (u₀ v₀ : ∀ n, Fin (Nf n) ⊕ Fin (Nm n)) (huv : ∀ n, u₀ n ≠ v₀ n)
    (hN_min : Tendsto (fun n => ((min (Nf n) (Nm n) : ℕ) : ℝ)) atTop atTop)
    (h_ratio : Tendsto (fun n =>
      (L n : ℝ) * Real.log ((min (Nf n) (Nm n) : ℕ) : ℝ) /
        effectiveSize (.twoSex (Nf n) (Nm n))) atTop atTop) :
    Tendsto
      (fun n => totalVariation
        (pedigreeMultiLocusCoalLaw (parentPairLawTwoSex (Nf n) (Nm n) (hNf n) (hNm n))
          (horizonK (min (Nf n) (Nm n))) (L n) (u₀ n) (v₀ n))
        (iid (annealedCoalLaw (parentPairLawTwoSex (Nf n) (Nm n) (hNf n) (hNm n))
          (horizonK (min (Nf n) (Nm n))) (u₀ n) (v₀ n)) (L n)))
      atTop (nhds 1) := by
  let Nmin : ℕ → ℕ := fun n => min (Nf n) (Nm n)
  refine pedigree_law_breakdown_tendsto_one (X := fun _ => Bool) L Nmin
    (fun n => effectiveSize (.twoSex (Nf n) (Nm n)))
    (fun n => pedigreeMultiLocusCoalLaw (parentPairLawTwoSex (Nf n) (Nm n) (hNf n) (hNm n))
      (horizonK (Nmin n)) (L n) (u₀ n) (v₀ n))
    (fun n => annealedCoalLaw (parentPairLawTwoSex (Nf n) (Nm n) (hNf n) (hNm n))
      (horizonK (Nmin n)) (u₀ n) (v₀ n))
    (fun _ b => b = true) (fun n ω => ∃ i : Fin (L n), ω i = true)
    (C := 4 / 3) (c := 1 / 16) (by norm_num) (by norm_num)
    (Eventually.of_forall fun _ _ h => h)
    (Eventually.of_forall fun n =>
      (pedigreeMultiLocusCoalLaw_exists_true_le _ _ _ _ _).trans
        (shared_ancestor_prob_le_twoSex (Nf n) (Nm n) (hNf n) (hNm n) (huv n)
          (horizonK (Nmin n))))
    ?_ hN_min h_ratio
  filter_upwards [horizonK_eventually_ge_two Nmin hN_min] with n hk2
  have hp : probability (annealedCoalLaw (parentPairLawTwoSex (Nf n) (Nm n) (hNf n) (hNm n))
      (horizonK (Nmin n)) (u₀ n) (v₀ n)) (fun b => b = true) =
      (annealedCoalLaw (parentPairLawTwoSex (Nf n) (Nm n) (hNf n) (hNm n))
        (horizonK (Nmin n)) (u₀ n) (v₀ n)).mass true := by
    simp [probability]
  rw [hp]
  have hk_le : (horizonK (Nmin n) : ℝ) ≤ effectiveSize (.twoSex (Nf n) (Nm n)) := by
    have h1 : (horizonK (Nmin n) : ℝ) ≤ (Nmin n : ℝ) := by
      exact_mod_cast horizonK_le_self (Nmin n)
    have h2 := two_mul_min_le_effectiveSize_twoSex (Nf n) (Nm n) (hNf n) (hNm n)
    have hnn : (0 : ℝ) ≤ (Nmin n : ℝ) := Nat.cast_nonneg _
    linarith
  exact annealed_pair_recent_coalescence_lower_twoSex (Nf n) (Nm n) (hNf n) (hNm n)
    hk2 hk_le (huv n)

theorem unconditional_pedigree_small_L_tv_le {V : Type*} [Fintype V] [DecidableEq V]
    (parentLaw : Law (V × V)) {N_min N_e : ℝ} (hN_min : 0 < N_min)
    (hmarg : ∀ b w, parentSlotMarginal parentLaw b w ≤ 1 / N_min)
    (k L : ℕ) {u₀ v₀ : V} (huv : u₀ ≠ v₀)
    (hcoal_up : (annealedCoalLaw parentLaw k u₀ v₀).mass true ≤ (k : ℝ) / (2 * N_e)) :
    totalVariation
        (pedigreeMultiLocusCoalLaw parentLaw k L u₀ v₀)
        (iid (annealedCoalLaw parentLaw k u₀ v₀) L) ≤
      (4 / 3 : ℝ) * (4 : ℝ) ^ k / N_min + (L : ℝ) * (k : ℝ) / (2 * N_e) := by
  let δ₀ : Law (Fin L → Bool) := diracFinLaw (fun _ => false)
  have htri := totalVariation_triangle
    (pedigreeMultiLocusCoalLaw parentLaw k L u₀ v₀)
    δ₀
    (iid (annealedCoalLaw parentLaw k u₀ v₀) L)
  have h1 : totalVariation (pedigreeMultiLocusCoalLaw parentLaw k L u₀ v₀) δ₀ ≤
      (4 / 3 : ℝ) * (4 : ℝ) ^ k / N_min := by
    rw [totalVariation_dirac]
    have hcomp : 1 - (pedigreeMultiLocusCoalLaw parentLaw k L u₀ v₀).mass (fun _ => false) =
        probability (pedigreeMultiLocusCoalLaw parentLaw k L u₀ v₀)
          (fun ω => ∃ i : Fin L, ω i = true) := by
      have hnot : (fun ω : Fin L → Bool => ¬ (∃ i : Fin L, ω i = true)) =
          fun ω => ω = fun _ => false := by
        funext ω
        apply propext
        constructor
        · intro h
          funext i
          cases hwi : ω i with
          | false => rfl
          | true => exact (h ⟨i, hwi⟩).elim
        · rintro rfl ⟨i, hi⟩
          exact Bool.false_ne_true hi
      have hc := probability_complement (pedigreeMultiLocusCoalLaw parentLaw k L u₀ v₀)
        (fun ω => ∃ i : Fin L, ω i = true)
      rw [hnot] at hc
      have hpt : probability (pedigreeMultiLocusCoalLaw parentLaw k L u₀ v₀)
          (fun ω => ω = fun _ => false) =
          (pedigreeMultiLocusCoalLaw parentLaw k L u₀ v₀).mass (fun _ => false) := by
        unfold probability
        rw [Finset.sum_eq_single (fun _ : Fin L => false)]
        · simp
        · intro ω _ hne
          simp [hne]
        · intro hmem
          exact (hmem (Finset.mem_univ _)).elim
      linarith
    rw [hcomp]
    exact (pedigreeMultiLocusCoalLaw_exists_true_le parentLaw k L u₀ v₀).trans
      (random_pedigree_shared_ancestor_prob_le parentLaw hN_min hmarg huv k)
  have h2 : totalVariation δ₀ (iid (annealedCoalLaw parentLaw k u₀ v₀) L) ≤
      (L : ℝ) * (k : ℝ) / (2 * N_e) := by
    rw [totalVariation_comm, totalVariation_dirac]
    have hmass : (iid (annealedCoalLaw parentLaw k u₀ v₀) L).mass (fun _ => false) =
        (1 - (annealedCoalLaw parentLaw k u₀ v₀).mass true) ^ L := by
      simp only [iid, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      congr 1
      linarith [annealedCoalLaw_true_eq_one_sub_false parentLaw k u₀ v₀]
    rw [hmass]
    have hq0 : 0 ≤ (annealedCoalLaw parentLaw k u₀ v₀).mass true :=
      (annealedCoalLaw parentLaw k u₀ v₀).nonneg true
    have hq1 : (annealedCoalLaw parentLaw k u₀ v₀).mass true ≤ 1 :=
      law_mass_le_one _ true
    have hbern := one_sub_pow_le_mul hq0 hq1 L
    have hmul : (L : ℝ) * (annealedCoalLaw parentLaw k u₀ v₀).mass true ≤
        (L : ℝ) * ((k : ℝ) / (2 * N_e)) :=
      mul_le_mul_of_nonneg_left hcoal_up (Nat.cast_nonneg L)
    refine (hbern.trans hmul).trans_eq ?_
    ring
  linarith

private theorem tendsto_rpow_neg_three_quarters_seq
    (f : ℕ → ℝ) (hf : Tendsto f atTop atTop) :
    Tendsto (fun n => (f n) ^ (-(3 / 4 : ℝ))) atTop (nhds 0) := by
  have hlog : Tendsto (fun n => Real.log (f n)) atTop atTop :=
    Real.tendsto_log_atTop.comp hf
  have hmul : Tendsto (fun n => Real.log (f n) * (-(3 / 4 : ℝ))) atTop atBot :=
    Tendsto.atTop_mul_const_of_neg (by norm_num : -(3 / 4 : ℝ) < 0) hlog
  have hexp : Tendsto (fun n => Real.exp (Real.log (f n) * (-(3 / 4 : ℝ)))) atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp hmul
  refine hexp.congr' ?_
  filter_upwards [hf.eventually_gt_atTop 0] with n hn
  exact (Real.rpow_def_of_pos hn _).symm

theorem unconditional_pedigree_small_L_tendsto_zero
    {V : ℕ → Type*} [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)]
    (parentLaw : ∀ n, Law (V n × V n)) (L N_min : ℕ → ℕ) (N_e : ℕ → ℝ)
    (u₀ v₀ : ∀ n, V n) (huv : ∀ n, u₀ n ≠ v₀ n)
    (hN_pos : ∀ n, 0 < N_min n) (hNe_pos : ∀ n, 0 < N_e n)
    (hmarg : ∀ n b w, parentSlotMarginal (parentLaw n) b w ≤ 1 / (N_min n : ℝ))
    (hcoal_up : ∀ n,
      (annealedCoalLaw (parentLaw n) (horizonK (N_min n)) (u₀ n) (v₀ n)).mass true ≤
        (horizonK (N_min n) : ℝ) / (2 * N_e n))
    (hN : Tendsto (fun n => (N_min n : ℝ)) atTop atTop)
    (h_ratio : Tendsto (fun n => (L n : ℝ) * Real.log (N_min n : ℝ) / N_e n) atTop (nhds 0)) :
    Tendsto
      (fun n => totalVariation
        (pedigreeMultiLocusCoalLaw (parentLaw n) (horizonK (N_min n)) (L n) (u₀ n) (v₀ n))
        (iid (annealedCoalLaw (parentLaw n) (horizonK (N_min n)) (u₀ n) (v₀ n)) (L n)))
      atTop (nhds 0) := by
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have h1 : Tendsto (fun n => (4 / 3 : ℝ) * (N_min n : ℝ) ^ (-(3 / 4 : ℝ))) atTop (nhds 0) := by
    simpa using (tendsto_rpow_neg_three_quarters_seq (fun n => (N_min n : ℝ)) hN).const_mul
      (4 / 3 : ℝ)
  have h2 : Tendsto (fun n => (1 / (8 * Real.log 4)) *
      ((L n : ℝ) * Real.log (N_min n : ℝ) / N_e n)) atTop (nhds 0) := by
    simpa using h_ratio.const_mul (1 / (8 * Real.log 4))
  have hsum : Tendsto (fun n => (4 / 3 : ℝ) * (N_min n : ℝ) ^ (-(3 / 4 : ℝ)) +
      (1 / (8 * Real.log 4)) * ((L n : ℝ) * Real.log (N_min n : ℝ) / N_e n)) atTop (nhds 0) := by
    simpa using h1.add h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Eventually.of_forall fun n => totalVariation_nonneg _ _) ?_
  filter_upwards [hN.eventually_ge_atTop 1] with n hN1
  have hN1_nat : 1 ≤ N_min n := by exact_mod_cast hN1
  have htv := unconditional_pedigree_small_L_tv_le (parentLaw n) (Nat.cast_pos.mpr (hN_pos n))
    (hmarg n) (horizonK (N_min n)) (L n) (huv n) (hcoal_up n)
  have hpow := four_pow_horizonK_div_le hN1_nat
  have hterm1 : (4 / 3 : ℝ) * (4 : ℝ) ^ (horizonK (N_min n)) / (N_min n : ℝ) ≤
      (4 / 3 : ℝ) * (N_min n : ℝ) ^ (-(3 / 4 : ℝ)) := by
    have hm := mul_le_mul_of_nonneg_left hpow (by norm_num : (0 : ℝ) ≤ 4 / 3)
    linarith [show (4 / 3 : ℝ) * ((4 : ℝ) ^ (horizonK (N_min n)) / (N_min n : ℝ)) =
      (4 / 3 : ℝ) * (4 : ℝ) ^ (horizonK (N_min n)) / (N_min n : ℝ) by ring]
  have hk_le : (horizonK (N_min n) : ℝ) ≤ Real.log (N_min n : ℝ) / (4 * Real.log 4) := by
    unfold horizonK
    exact Nat.floor_le (div_nonneg (Real.log_nonneg hN1) (by positivity))
  have hterm2 : (L n : ℝ) * (horizonK (N_min n) : ℝ) / (2 * N_e n) ≤
      (1 / (8 * Real.log 4)) * ((L n : ℝ) * Real.log (N_min n : ℝ) / N_e n) := by
    have hNe : 0 < N_e n := hNe_pos n
    have hmul : (L n : ℝ) * (horizonK (N_min n) : ℝ) / (2 * N_e n) ≤
        (L n : ℝ) * (Real.log (N_min n : ℝ) / (4 * Real.log 4)) / (2 * N_e n) := by
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      exact mul_le_mul_of_nonneg_left hk_le (Nat.cast_nonneg (L n))
    refine hmul.trans_eq ?_
    ring
  linarith

theorem unconditional_pedigree_small_L_tendsto_zero_selfing
    (L N : ℕ → ℕ) (hN_pos : ∀ n, 0 < N n)
    (u₀ v₀ : ∀ n, Fin (N n)) (huv : ∀ n, u₀ n ≠ v₀ n)
    (hN : Tendsto (fun n => (N n : ℝ)) atTop atTop)
    (h_ratio : Tendsto (fun n => (L n : ℝ) * Real.log (N n : ℝ) / (N n : ℝ)) atTop (nhds 0)) :
    Tendsto
      (fun n => totalVariation
        (pedigreeMultiLocusCoalLaw (parentPairLawSelfing (N n) (hN_pos n))
          (horizonK (N n)) (L n) (u₀ n) (v₀ n))
        (iid (annealedCoalLaw (parentPairLawSelfing (N n) (hN_pos n))
          (horizonK (N n)) (u₀ n) (v₀ n)) (L n)))
      atTop (nhds 0) :=
  unconditional_pedigree_small_L_tendsto_zero
    (fun n => parentPairLawSelfing (N n) (hN_pos n)) L N (fun n => (N n : ℝ))
    u₀ v₀ huv hN_pos (fun n => Nat.cast_pos.mpr (hN_pos n))
    (fun n b w => le_of_eq (parentSlotMarginal_selfing (N n) (hN_pos n) b w))
    (fun n => annealed_pair_recent_coalescence_upper_selfing (N n) (hN_pos n)
      (horizonK (N n)) (huv n))
    hN h_ratio

theorem unconditional_pedigree_small_L_tendsto_zero_monoecy
    (L N : ℕ → ℕ) (hN2 : ∀ n, 2 ≤ N n)
    (u₀ v₀ : ∀ n, Fin (N n)) (huv : ∀ n, u₀ n ≠ v₀ n)
    (hN : Tendsto (fun n => (N n : ℝ)) atTop atTop)
    (h_ratio : Tendsto (fun n => (L n : ℝ) * Real.log (N n : ℝ) / (N n : ℝ)) atTop (nhds 0)) :
    Tendsto
      (fun n => totalVariation
        (pedigreeMultiLocusCoalLaw (parentPairLawMonoecy (N n) (hN2 n))
          (horizonK (N n)) (L n) (u₀ n) (v₀ n))
        (iid (annealedCoalLaw (parentPairLawMonoecy (N n) (hN2 n))
          (horizonK (N n)) (u₀ n) (v₀ n)) (L n)))
      atTop (nhds 0) :=
  unconditional_pedigree_small_L_tendsto_zero
    (fun n => parentPairLawMonoecy (N n) (hN2 n)) L N (fun n => (N n : ℝ))
    u₀ v₀ huv (fun n => by have := hN2 n; omega)
    (fun n => Nat.cast_pos.mpr (by have := hN2 n; omega))
    (fun n b w => le_of_eq (parentSlotMarginal_monoecy (N n) (hN2 n) b w))
    (fun n => annealed_pair_recent_coalescence_upper_monoecy (N n) (hN2 n)
      (horizonK (N n)) (huv n))
    hN h_ratio

theorem unconditional_pedigree_small_L_tendsto_zero_twoSex
    (L Nf Nm : ℕ → ℕ) (hNf : ∀ n, 0 < Nf n) (hNm : ∀ n, 0 < Nm n)
    (u₀ v₀ : ∀ n, Fin (Nf n) ⊕ Fin (Nm n)) (huv : ∀ n, u₀ n ≠ v₀ n)
    (hN_min : Tendsto (fun n => ((min (Nf n) (Nm n) : ℕ) : ℝ)) atTop atTop)
    (h_ratio : Tendsto (fun n =>
      (L n : ℝ) * Real.log ((min (Nf n) (Nm n) : ℕ) : ℝ) /
        effectiveSize (.twoSex (Nf n) (Nm n))) atTop (nhds 0)) :
    Tendsto
      (fun n => totalVariation
        (pedigreeMultiLocusCoalLaw (parentPairLawTwoSex (Nf n) (Nm n) (hNf n) (hNm n))
          (horizonK (min (Nf n) (Nm n))) (L n) (u₀ n) (v₀ n))
        (iid (annealedCoalLaw (parentPairLawTwoSex (Nf n) (Nm n) (hNf n) (hNm n))
          (horizonK (min (Nf n) (Nm n))) (u₀ n) (v₀ n)) (L n)))
      atTop (nhds 0) :=
  unconditional_pedigree_small_L_tendsto_zero
    (fun n => parentPairLawTwoSex (Nf n) (Nm n) (hNf n) (hNm n))
    L (fun n => min (Nf n) (Nm n)) (fun n => effectiveSize (.twoSex (Nf n) (Nm n)))
    u₀ v₀ huv (fun n => lt_min (hNf n) (hNm n))
    (fun n => effectiveSize_pos (m := .twoSex (Nf n) (Nm n)) ⟨hNf n, hNm n⟩)
    (fun n b w => parentSlotMarginal_twoSex_le (Nf n) (Nm n) (hNf n) (hNm n) b w)
    (fun n => annealed_pair_recent_coalescence_upper_twoSex (Nf n) (Nm n) (hNf n) (hNm n)
      (horizonK (min (Nf n) (Nm n))) (huv n))
    hN_min h_ratio

end UnconditionalDichotomy

section MultiLocusFullPathCoupling

abbrev PairPath (V : Type*) (T : ℕ) : Type _ := Fin (T + 1) → (V × Bool) × (V × Bool)

abbrev SegPath (T : ℕ) : Type _ := (Bool × Bool) × (Fin T → Bool × Bool)

noncomputable def segPathLaw (T : ℕ) : Law (SegPath T) :=
  prodFinLaw (uniformFinLaw (Bool × Bool)) (segLaw T)

def runPairPath {V : Type*} {T : ℕ} (G : GenPedigree V T)
    (uv : V × V) (sp : SegPath T) : PairPath V T :=
  tracePair G ((uv.1, sp.1.1), (uv.2, sp.1.2)) sp.2

noncomputable def quenchedPathLaw {V : Type*} [Fintype V] [DecidableEq V] {T : ℕ}
    (G : GenPedigree V T) (uv : V × V) : Law (PairPath V T) :=
  pushforwardFinLaw (segPathLaw T) (runPairPath G uv)

noncomputable def annealedPathLaw {V : Type*} [Fintype V] [DecidableEq V]
    (parentLaw : Law (V × V)) (T : ℕ) (uv : V × V) : Law (PairPath V T) :=
  mixFinLaw (randomPedigreeLaw parentLaw T) fun G => quenchedPathLaw G uv

noncomputable def pedigreeMultiLocusPathLaw {V : Type*} [Fintype V] [DecidableEq V]
    (parentLaw : Law (V × V)) (T L : ℕ) (starts : Fin L → V × V) :
    Law (Fin L → PairPath V T) :=
  mixFinLaw (randomPedigreeLaw parentLaw T) fun G =>
    piFinLaw fun i : Fin L => quenchedPathLaw G (starts i)

noncomputable def indepMultiLocusPathLaw {V : Type*} [Fintype V] [DecidableEq V]
    (parentLaw : Law (V × V)) (T L : ℕ) (starts : Fin L → V × V) :
    Law (Fin L → PairPath V T) :=
  piFinLaw fun i : Fin L => annealedPathLaw parentLaw T (starts i)

def PairwiseDisjointStarts {V : Type*} {L : ℕ} (starts : Fin L → V × V) : Prop :=
  ∀ i j : Fin L, i ≠ j →
    (starts i).1 ≠ (starts j).1 ∧ (starts i).1 ≠ (starts j).2 ∧
    (starts i).2 ≠ (starts j).1 ∧ (starts i).2 ≠ (starts j).2

private def activeVisited {V : Type*} [DecidableEq V] {T L : ℕ}
    (starts : Fin L → V × V) (segs : Fin L → SegPath T) (r : Fin L)
    (G : GenPedigree V T) (g : Fin T) : Finset V :=
  (Finset.univ.filter fun j : Fin L => j.val < r.val).biUnion fun j =>
    {(runPairPath G (starts j) (segs j) g.castSucc).1.1,
     (runPairPath G (starts j) (segs j) g.castSucc).2.1}

private theorem card_activeVisited_le {V : Type*} [DecidableEq V] {T L : ℕ}
    (starts : Fin L → V × V) (segs : Fin L → SegPath T) (r : Fin L)
    (G : GenPedigree V T) (g : Fin T) :
    (activeVisited starts segs r G g).card ≤ 2 * r.val := by
  unfold activeVisited
  calc
    ((Finset.univ.filter fun j : Fin L => j.val < r.val).biUnion fun j =>
        {(runPairPath G (starts j) (segs j) g.castSucc).1.1,
         (runPairPath G (starts j) (segs j) g.castSucc).2.1}).card
        ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin L => j.val < r.val),
            ({(runPairPath G (starts j) (segs j) g.castSucc).1.1,
              (runPairPath G (starts j) (segs j) g.castSucc).2.1} : Finset V).card :=
          Finset.card_biUnion_le
    _ ≤ ∑ _j ∈ Finset.univ.filter (fun j : Fin L => j.val < r.val), 2 :=
          Finset.sum_le_sum fun _ _ => (Finset.card_insert_le _ _).trans (by simp)
    _ = 2 * (Finset.univ.filter (fun j : Fin L => j.val < r.val)).card := by
          simp [mul_comm]
    _ ≤ 2 * r.val := by
          refine Nat.mul_le_mul_left 2 ?_
          have hcard : (Finset.univ.filter (fun j : Fin L => j.val < r.val)).card ≤
              (Finset.range r.val).card := by
            refine Finset.card_le_card_of_injOn Fin.val ?_ ?_
            · intro j hj
              exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
            · intro j₁ _ j₂ _ hEq
              exact Fin.ext hEq
          simpa using hcard

private def swapPedigreePair {V : Type*} [DecidableEq V] {T L : ℕ}
    (starts : Fin L → V × V) (segs : Fin L → SegPath T) (r : Fin L)
    (G₁ G₂ : GenPedigree V T) : GenPedigree V T × GenPedigree V T :=
  (fun g v => if v ∈ activeVisited starts segs r G₁ g then G₁ g v else G₂ g v,
   fun g v => if v ∈ activeVisited starts segs r G₁ g then G₂ g v else G₁ g v)

private theorem runPairPath_swap_left_eq {V : Type*} [DecidableEq V] {T L : ℕ}
    (starts : Fin L → V × V) (segs : Fin L → SegPath T) (r : Fin L)
    (G₁ G₂ : GenPedigree V T) {j : Fin L} (hj : j.val < r.val) (g : Fin (T + 1)) :
    runPairPath (swapPedigreePair starts segs r G₁ G₂).1 (starts j) (segs j) g =
      runPairPath G₁ (starts j) (segs j) g := by
  refine Fin.induction ?_ ?_ g
  · rfl
  · intro i ih
    unfold runPairPath at ih ⊢
    rw [tracePair_succ, tracePair_succ, ih]
    have hmem1 : (runPairPath G₁ (starts j) (segs j) i.castSucc).1.1 ∈
        activeVisited starts segs r G₁ i := by
      refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩, ?_⟩
      simp
    have hmem2 : (runPairPath G₁ (starts j) (segs j) i.castSucc).2.1 ∈
        activeVisited starts segs r G₁ i := by
      refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩, ?_⟩
      simp
    simp only [stepPair, swapPedigreePair, runPairPath] at hmem1 hmem2 ⊢
    rw [ite_eq_left hmem1, ite_eq_left hmem2]

private theorem activeVisited_swap_left_eq {V : Type*} [DecidableEq V] {T L : ℕ}
    (starts : Fin L → V × V) (segs : Fin L → SegPath T) (r : Fin L)
    (G₁ G₂ : GenPedigree V T) (g : Fin T) :
    activeVisited starts segs r (swapPedigreePair starts segs r G₁ G₂).1 g =
      activeVisited starts segs r G₁ g := by
  unfold activeVisited
  refine Finset.biUnion_congr rfl fun j hj => ?_
  have hlt : j.val < r.val := (Finset.mem_filter.mp hj).2
  rw [runPairPath_swap_left_eq starts segs r G₁ G₂ hlt g.castSucc]

private theorem swapPedigreePair_invol {V : Type*} [DecidableEq V] {T L : ℕ}
    (starts : Fin L → V × V) (segs : Fin L → SegPath T) (r : Fin L)
    (G₁ G₂ : GenPedigree V T) :
    swapPedigreePair starts segs r
      (swapPedigreePair starts segs r G₁ G₂).1
      (swapPedigreePair starts segs r G₁ G₂).2 = (G₁, G₂) := by
  refine Prod.ext ?_ ?_
  · funext g v
    change (if v ∈ activeVisited starts segs r (swapPedigreePair starts segs r G₁ G₂).1 g
      then (swapPedigreePair starts segs r G₁ G₂).1 g v
      else (swapPedigreePair starts segs r G₁ G₂).2 g v) = G₁ g v
    rw [activeVisited_swap_left_eq]
    dsimp only [swapPedigreePair]
    split_ifs <;> rfl
  · funext g v
    change (if v ∈ activeVisited starts segs r (swapPedigreePair starts segs r G₁ G₂).1 g
      then (swapPedigreePair starts segs r G₁ G₂).2 g v
      else (swapPedigreePair starts segs r G₁ G₂).1 g v) = G₂ g v
    rw [activeVisited_swap_left_eq]
    dsimp only [swapPedigreePair]
    split_ifs <;> rfl

private theorem swapPedigreePair_mass {V : Type*} [Fintype V] [DecidableEq V] {T L : ℕ}
    (parentLaw : Law (V × V)) (starts : Fin L → V × V) (segs : Fin L → SegPath T) (r : Fin L)
    (G₁ G₂ : GenPedigree V T) :
    (randomPedigreeLaw parentLaw T).mass (swapPedigreePair starts segs r G₁ G₂).1 *
      (randomPedigreeLaw parentLaw T).mass (swapPedigreePair starts segs r G₁ G₂).2 =
    (randomPedigreeLaw parentLaw T).mass G₁ * (randomPedigreeLaw parentLaw T).mass G₂ := by
  simp only [randomPedigreeLaw, iid, oneGenLaw, piFinLaw, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun g _ => ?_
  refine Finset.prod_congr rfl fun v _ => ?_
  dsimp [swapPedigreePair]
  split_ifs
  · rfl
  · exact mul_comm _ _

private theorem runPairPath_agree_of_not_hit {V : Type*} [DecidableEq V] {T L : ℕ}
    (starts : Fin L → V × V) (segs : Fin L → SegPath T) (r : Fin L)
    (G₁ G₂ : GenPedigree V T)
    (hnohit : ∀ g : Fin T,
      (runPairPath (swapPedigreePair starts segs r G₁ G₂).2 (starts r) (segs r) g.castSucc).1.1 ∉
        activeVisited starts segs r G₁ g ∧
      (runPairPath (swapPedigreePair starts segs r G₁ G₂).2 (starts r) (segs r) g.castSucc).2.1 ∉
        activeVisited starts segs r G₁ g) :
    runPairPath (swapPedigreePair starts segs r G₁ G₂).2 (starts r) (segs r) =
      runPairPath G₁ (starts r) (segs r) := by
  funext g
  refine Fin.induction ?_ ?_ g
  · rfl
  · intro i ih
    unfold runPairPath at ih ⊢
    rw [tracePair_succ, tracePair_succ]
    have hni := hnohit i
    simp only [runPairPath] at hni
    have hg1 : (swapPedigreePair starts segs r G₁ G₂).2 i
        (tracePair (swapPedigreePair starts segs r G₁ G₂).2
          (((starts r).1, (segs r).1.1), ((starts r).2, (segs r).1.2))
          (segs r).2 i.castSucc).1.1 =
        G₁ i (tracePair (swapPedigreePair starts segs r G₁ G₂).2
          (((starts r).1, (segs r).1.1), ((starts r).2, (segs r).1.2))
          (segs r).2 i.castSucc).1.1 :=
      ite_eq_right hni.1
    have hg2 : (swapPedigreePair starts segs r G₁ G₂).2 i
        (tracePair (swapPedigreePair starts segs r G₁ G₂).2
          (((starts r).1, (segs r).1.1), ((starts r).2, (segs r).1.2))
          (segs r).2 i.castSucc).2.1 =
        G₁ i (tracePair (swapPedigreePair starts segs r G₁ G₂).2
          (((starts r).1, (segs r).1.1), ((starts r).2, (segs r).1.2))
          (segs r).2 i.castSucc).2.1 :=
      ite_eq_right hni.2
    simp only [stepPair]
    rw [hg1, hg2, ih]

private theorem tracePair_congr_lt {V : Type*} {T : ℕ}
    (G₁ G₂ : GenPedigree V T) (init : (V × Bool) × (V × Bool)) (seg : Fin T → Bool × Bool)
    (g : Fin (T + 1)) (hagree : ∀ j : Fin T, j.val < g.val → G₁ j = G₂ j) :
    tracePair G₁ init seg g = tracePair G₂ init seg g := by
  refine Fin.induction ?_ ?_ g hagree
  · intro _
    rfl
  · intro i ih hlt
    rw [tracePair_succ, tracePair_succ]
    have hi : G₁ i = G₂ i := hlt i (by simp)
    have hprev := ih fun j hj => hlt j (by
      simp only [Fin.val_castSucc] at hj
      simp only [Fin.val_succ]
      omega)
    rw [hi, hprev]

private theorem hit_fixed_sets_prob_le {V : Type*} [Fintype V] [DecidableEq V]
    (parentLaw : Law (V × V)) {N_min : ℝ} (hN_min : 0 < N_min)
    (hmarg : ∀ b w, parentSlotMarginal parentLaw b w ≤ 1 / N_min)
    {T : ℕ} (uv : V × V) (sp : SegPath T) (S : Fin T → Finset V) {r : ℕ}
    (hcard : ∀ g : Fin T, (S g).card ≤ 2 * r)
    (hinit : ∀ (h0 : 0 < T), uv.1 ∉ S ⟨0, h0⟩ ∧ uv.2 ∉ S ⟨0, h0⟩) :
    probability (randomPedigreeLaw parentLaw T)
        (fun G => ∃ g : Fin T,
          (runPairPath G uv sp g.castSucc).1.1 ∈ S g ∨
          (runPairPath G uv sp g.castSucc).2.1 ∈ S g) ≤
      4 * (r : ℝ) * (T : ℝ) / N_min := by
  classical
  refine (probability_exists_le (randomPedigreeLaw parentLaw T) _).trans ?_
  have hterm : ∀ g : Fin T,
      probability (randomPedigreeLaw parentLaw T)
          (fun G => (runPairPath G uv sp g.castSucc).1.1 ∈ S g ∨
            (runPairPath G uv sp g.castSucc).2.1 ∈ S g) ≤
        4 * (r : ℝ) / N_min := by
    intro g
    cases hg : g.val with
    | zero =>
      have h0 : 0 < T := by omega
      have hg0 : g = ⟨0, h0⟩ := Fin.ext hg
      have hni := hinit h0
      have hfalse : ∀ G : GenPedigree V T,
          ¬ ((runPairPath G uv sp g.castSucc).1.1 ∈ S g ∨
             (runPairPath G uv sp g.castSucc).2.1 ∈ S g) := by
        intro G
        have hcast : g.castSucc = 0 := Fin.ext hg
        rw [hcast, hg0]
        simp [runPairPath, tracePair_zero, hni.1, hni.2]
      have hz : probability (randomPedigreeLaw parentLaw T)
          (fun G => (runPairPath G uv sp g.castSucc).1.1 ∈ S g ∨
            (runPairPath G uv sp g.castSucc).2.1 ∈ S g) = 0 := by
        unfold probability
        exact Finset.sum_eq_zero fun G _ => ite_eq_right (hfalse G)
      rw [hz]
      positivity
    | succ m =>
      let gp : Fin T := ⟨m, by omega⟩
      have hg_eq : g.castSucc = gp.succ := by
        ext
        simp [gp, hg]
      let e := finSplitAtEquiv (X := V → V × V) gp
      have hmass_split : ∀ (Ggp : V → V × V) (Grest : {j : Fin T // j ≠ gp} → V → V × V),
          (randomPedigreeLaw parentLaw T).mass (e.symm (Ggp, Grest)) =
            (oneGenLaw parentLaw).mass Ggp *
              ∏ j : {j : Fin T // j ≠ gp}, (oneGenLaw parentLaw).mass (Grest j) := by
        intro Ggp Grest
        simp only [randomPedigreeLaw, iid]
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ gp)]
        congr 1
        · simp [e, finSplitAtEquiv]
        · refine Finset.prod_bij (fun j hj => (⟨j, (Finset.mem_erase.mp hj).1⟩ :
              {j : Fin T // j ≠ gp})) ?_ ?_ ?_ ?_
          · intro _ _
            exact Finset.mem_univ _
          · intro j₁ _ j₂ _ hEq
            exact congrArg Subtype.val hEq
          · intro j _
            exact ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ j.1⟩, rfl⟩
          · intro j hj
            have hjne : j ≠ gp := (Finset.mem_erase.mp hj).1
            simp [e, finSplitAtEquiv, hjne]
      have hrest_total :
          ∑ Grest : {j : Fin T // j ≠ gp} → V → V × V,
            ∏ j : {j : Fin T // j ≠ gp}, (oneGenLaw parentLaw).mass (Grest j) = 1 := by
        rw [← Fintype.prod_sum]
        simp [(oneGenLaw parentLaw).total]
      have hprob_eq :
          probability (randomPedigreeLaw parentLaw T)
            (fun G => (runPairPath G uv sp g.castSucc).1.1 ∈ S g ∨
              (runPairPath G uv sp g.castSucc).2.1 ∈ S g) =
          ∑ Grest : {j : Fin T // j ≠ gp} → V → V × V,
            (∏ j : {j : Fin T // j ≠ gp}, (oneGenLaw parentLaw).mass (Grest j)) *
            probability (oneGenLaw parentLaw) (fun Ggp =>
              (runPairPath (e.symm (Ggp, Grest)) uv sp g.castSucc).1.1 ∈ S g ∨
              (runPairPath (e.symm (Ggp, Grest)) uv sp g.castSucc).2.1 ∈ S g) := by
        unfold probability
        rw [Fintype.sum_equiv e _
          (fun p => if (runPairPath (e.symm p) uv sp g.castSucc).1.1 ∈ S g ∨
              (runPairPath (e.symm p) uv sp g.castSucc).2.1 ∈ S g
            then (randomPedigreeLaw parentLaw T).mass (e.symm p) else 0)
          (fun G => by simp)]
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        refine Finset.sum_congr rfl fun Grest _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun Ggp _ => ?_
        rw [hmass_split]
        split_ifs <;> ring
      rw [hprob_eq]
      have hGrest_le : ∀ Grest : {j : Fin T // j ≠ gp} → V → V × V,
          probability (oneGenLaw parentLaw) (fun Ggp =>
            (runPairPath (e.symm (Ggp, Grest)) uv sp g.castSucc).1.1 ∈ S g ∨
            (runPairPath (e.symm (Ggp, Grest)) uv sp g.castSucc).2.1 ∈ S g) ≤
          4 * (r : ℝ) / N_min := by
        intro Grest
        let Gbase : GenPedigree V T := e.symm (fun v => (v, v), Grest)
        let prev := runPairPath Gbase uv sp gp.castSucc
        have hprev_eq : ∀ Ggp : V → V × V,
            runPairPath (e.symm (Ggp, Grest)) uv sp gp.castSucc = prev := by
          intro Ggp
          refine tracePair_congr_lt _ _ _ _ gp.castSucc fun j hj => ?_
          have hjne : j ≠ gp := fun hEq => by
            subst hEq
            simp [gp] at hj
          simp [e, Gbase, finSplitAtEquiv, hjne]
        have hevent_eq : ∀ Ggp : V → V × V,
            ((runPairPath (e.symm (Ggp, Grest)) uv sp g.castSucc).1.1 ∈ S g ∨
             (runPairPath (e.symm (Ggp, Grest)) uv sp g.castSucc).2.1 ∈ S g) ↔
            (parentSlot (Ggp prev.1.1) prev.1.2 ∈ S g ∨
             parentSlot (Ggp prev.2.1) prev.2.2 ∈ S g) := by
          intro Ggp
          rw [hg_eq]
          unfold runPairPath
          rw [tracePair_succ]
          have h1 : tracePair (e.symm (Ggp, Grest)) ((uv.1, sp.1.1), (uv.2, sp.1.2)) sp.2
              gp.castSucc = prev := hprev_eq Ggp
          rw [h1]
          simp [e, finSplitAtEquiv, stepPair]
        have heq_prob :
            probability (oneGenLaw parentLaw) (fun Ggp =>
              (runPairPath (e.symm (Ggp, Grest)) uv sp g.castSucc).1.1 ∈ S g ∨
              (runPairPath (e.symm (Ggp, Grest)) uv sp g.castSucc).2.1 ∈ S g) =
            probability (oneGenLaw parentLaw) (fun Ggp =>
              parentSlot (Ggp prev.1.1) prev.1.2 ∈ S g ∨
              parentSlot (Ggp prev.2.1) prev.2.2 ∈ S g) := by
          congr 1
          funext Ggp
          exact propext (hevent_eq Ggp)
        rw [heq_prob]
        refine (probability_union_le (oneGenLaw parentLaw) _ _).trans ?_
        have h1 := oneGenLaw_slot_mem_prob_le parentLaw hmarg prev.1.1 prev.1.2 (S g)
        have h2 := oneGenLaw_slot_mem_prob_le parentLaw hmarg prev.2.1 prev.2.2 (S g)
        have hcr : ((S g).card : ℝ) ≤ 2 * (r : ℝ) := by exact_mod_cast hcard g
        have hdiv : 2 * ((S g).card : ℝ) / N_min ≤ 4 * (r : ℝ) / N_min := by
          refine div_le_div_of_nonneg_right ?_ hN_min.le
          linarith
        have hadd : ((S g).card : ℝ) / N_min + ((S g).card : ℝ) / N_min =
            2 * ((S g).card : ℝ) / N_min := by ring
        linarith
      calc
        ∑ Grest : {j : Fin T // j ≠ gp} → V → V × V,
          (∏ j : {j : Fin T // j ≠ gp}, (oneGenLaw parentLaw).mass (Grest j)) *
          probability (oneGenLaw parentLaw) (fun Ggp =>
            (runPairPath (e.symm (Ggp, Grest)) uv sp g.castSucc).1.1 ∈ S g ∨
            (runPairPath (e.symm (Ggp, Grest)) uv sp g.castSucc).2.1 ∈ S g)
            ≤ ∑ Grest : {j : Fin T // j ≠ gp} → V → V × V,
                (∏ j : {j : Fin T // j ≠ gp}, (oneGenLaw parentLaw).mass (Grest j)) *
                  (4 * (r : ℝ) / N_min) := by
              refine Finset.sum_le_sum fun Grest _ => ?_
              exact mul_le_mul_of_nonneg_left (hGrest_le Grest)
                (Finset.prod_nonneg fun j _ => (oneGenLaw parentLaw).nonneg _)
        _ = (∑ Grest : {j : Fin T // j ≠ gp} → V → V × V,
              ∏ j : {j : Fin T // j ≠ gp}, (oneGenLaw parentLaw).mass (Grest j)) *
              (4 * (r : ℝ) / N_min) := (Finset.sum_mul _ _ _).symm
        _ = 4 * (r : ℝ) / N_min := by rw [hrest_total, one_mul]
  calc
    ∑ g : Fin T, probability (randomPedigreeLaw parentLaw T)
        (fun G => (runPairPath G uv sp g.castSucc).1.1 ∈ S g ∨
          (runPairPath G uv sp g.castSucc).2.1 ∈ S g)
        ≤ ∑ _g : Fin T, (4 * (r : ℝ) / N_min) := Finset.sum_le_sum fun g _ => hterm g
    _ = 4 * (r : ℝ) * (T : ℝ) / N_min := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring

private theorem sum_fin_val_real (L : ℕ) :
    ∑ r : Fin L, (r.val : ℝ) = (L : ℝ) * ((L : ℝ) - 1) / 2 := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.cast_succ]
    rw [ih]
    ring

private abbrev HybridSpace (V : Type*) (T L : ℕ) : Type _ :=
  GenPedigree V T × (Fin L → GenPedigree V T) × (Fin L → SegPath T)

private noncomputable def hybridSpaceLaw {V : Type*} [Fintype V] [DecidableEq V]
    (parentLaw : Law (V × V)) (T L : ℕ) : Law (HybridSpace V T L) :=
  prodFinLaw (randomPedigreeLaw parentLaw T)
    (prodFinLaw (iid (randomPedigreeLaw parentLaw T) L) (iid (segPathLaw T) L))

private def hybridOutMap {V : Type*} {T L : ℕ} (starts : Fin L → V × V)
    (r : Fin (L + 1)) (ω : HybridSpace V T L) (j : Fin L) : PairPath V T :=
  runPairPath (if j.val < r.val then ω.1 else ω.2.1 j) (starts j) (ω.2.2 j)

private noncomputable def hybridPathLaw {V : Type*} [Fintype V] [DecidableEq V]
    (parentLaw : Law (V × V)) (T L : ℕ) (starts : Fin L → V × V)
    (r : Fin (L + 1)) : Law (Fin L → PairPath V T) :=
  pushforwardFinLaw (hybridSpaceLaw parentLaw T L) (hybridOutMap starts r)

private theorem hybridPathLaw_zero {V : Type*} [Fintype V] [DecidableEq V]
    (parentLaw : Law (V × V)) (T L : ℕ) (starts : Fin L → V × V) :
    hybridPathLaw parentLaw T L starts 0 = indepMultiLocusPathLaw parentLaw T L starts := by
  have hzero_out : ∀ (G_s : GenPedigree V T) (Gv : Fin L → GenPedigree V T)
      (segs : Fin L → SegPath T),
      hybridOutMap starts 0 (G_s, Gv, segs) =
        fun j : Fin L => runPairPath (Gv j) (starts j) (segs j) := by
    intro G_s Gv segs
    funext j
    simp [hybridOutMap]
  refine law_ext fun paths => ?_
  dsimp only [hybridPathLaw, pushforwardFinLaw, hybridSpaceLaw, prodFinLaw,
    indepMultiLocusPathLaw, annealedPathLaw, mixFinLaw, quenchedPathLaw, piFinLaw, iid]
  rw [Fintype.sum_prod_type]
  have hinner_split : ∀ G_s : GenPedigree V T,
      (∑ p : (Fin L → GenPedigree V T) × (Fin L → SegPath T),
        if hybridOutMap starts 0 (G_s, p) = paths
        then (randomPedigreeLaw parentLaw T).mass G_s *
          ((∏ i : Fin L, (randomPedigreeLaw parentLaw T).mass (p.1 i)) *
           (∏ i : Fin L, (segPathLaw T).mass (p.2 i)))
        else 0) =
      ∑ Gv : Fin L → GenPedigree V T, ∑ segs : Fin L → SegPath T,
        if (fun j : Fin L => runPairPath (Gv j) (starts j) (segs j)) = paths
        then (randomPedigreeLaw parentLaw T).mass G_s *
          ((∏ i : Fin L, (randomPedigreeLaw parentLaw T).mass (Gv i)) *
           (∏ i : Fin L, (segPathLaw T).mass (segs i)))
        else 0 := by
    intro G_s
    rw [Fintype.sum_prod_type]
    simp_rw [hzero_out]
  have hnoG : ∀ G_s : GenPedigree V T,
      (∑ Gv : Fin L → GenPedigree V T, ∑ segs : Fin L → SegPath T,
        if (fun j : Fin L => runPairPath (Gv j) (starts j) (segs j)) = paths
        then (randomPedigreeLaw parentLaw T).mass G_s *
          ((∏ i : Fin L, (randomPedigreeLaw parentLaw T).mass (Gv i)) *
           (∏ i : Fin L, (segPathLaw T).mass (segs i)))
        else 0) =
      (randomPedigreeLaw parentLaw T).mass G_s *
        ∏ i : Fin L, ∑ G : GenPedigree V T, (randomPedigreeLaw parentLaw T).mass G *
          ∑ sp : SegPath T,
            if runPairPath G (starts i) sp = paths i then (segPathLaw T).mass sp else 0 := by
    intro G_s
    have hpull :
        (∑ Gv : Fin L → GenPedigree V T, ∑ segs : Fin L → SegPath T,
          if (fun j : Fin L => runPairPath (Gv j) (starts j) (segs j)) = paths
          then (randomPedigreeLaw parentLaw T).mass G_s *
            ((∏ i : Fin L, (randomPedigreeLaw parentLaw T).mass (Gv i)) *
             (∏ i : Fin L, (segPathLaw T).mass (segs i)))
          else 0) =
        (randomPedigreeLaw parentLaw T).mass G_s *
          ∑ Gv : Fin L → GenPedigree V T, ∑ segs : Fin L → SegPath T,
            ∏ i : Fin L,
              ((randomPedigreeLaw parentLaw T).mass (Gv i) *
                (if runPairPath (Gv i) (starts i) (segs i) = paths i
                 then (segPathLaw T).mass (segs i) else 0)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun Gv _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun segs _ => ?_
      by_cases h : (fun j : Fin L => runPairPath (Gv j) (starts j) (segs j)) = paths
      · rw [ite_eq_left h]
        have hprod : ∏ i : Fin L,
            ((randomPedigreeLaw parentLaw T).mass (Gv i) *
              if runPairPath (Gv i) (starts i) (segs i) = paths i
              then (segPathLaw T).mass (segs i) else 0) =
            (∏ i : Fin L, (randomPedigreeLaw parentLaw T).mass (Gv i)) *
              (∏ i : Fin L, (segPathLaw T).mass (segs i)) := by
          rw [Finset.prod_mul_distrib]
          congr 1
          refine Finset.prod_congr rfl fun i _ => ?_
          have hi : runPairPath (Gv i) (starts i) (segs i) = paths i := congrFun h i
          simp [hi]
        rw [hprod]
      · rw [ite_eq_right h]
        have hne : ∃ i : Fin L, runPairPath (Gv i) (starts i) (segs i) ≠ paths i := by
          by_contra hall
          push Not at hall
          exact h (funext hall)
        obtain ⟨i, hi⟩ := hne
        have hprod : ∏ j : Fin L,
            ((randomPedigreeLaw parentLaw T).mass (Gv j) *
              if runPairPath (Gv j) (starts j) (segs j) = paths j
              then (segPathLaw T).mass (segs j) else 0) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
        rw [hprod, mul_zero]
    rw [hpull]
    congr 1
    let gTerm : Fin L → GenPedigree V T → ℝ := fun i G =>
      ∑ sp : SegPath T,
        (randomPedigreeLaw parentLaw T).mass G *
          (if runPairPath G (starts i) sp = paths i then (segPathLaw T).mass sp else 0)
    calc
      ∑ Gv : Fin L → GenPedigree V T, ∑ segs : Fin L → SegPath T,
          ∏ i : Fin L, ((randomPedigreeLaw parentLaw T).mass (Gv i) *
            if runPairPath (Gv i) (starts i) (segs i) = paths i
            then (segPathLaw T).mass (segs i) else 0)
          = ∑ Gv : Fin L → GenPedigree V T, ∏ i : Fin L, gTerm i (Gv i) := by
            refine Finset.sum_congr rfl fun Gv _ =>
              (Fintype.prod_sum fun i sp => (randomPedigreeLaw parentLaw T).mass (Gv i) *
                if runPairPath (Gv i) (starts i) sp = paths i
                then (segPathLaw T).mass sp else 0).symm
      _ = ∏ i : Fin L, ∑ G : GenPedigree V T, gTerm i G :=
            (Fintype.prod_sum gTerm).symm
      _ = ∏ i : Fin L, ∑ G : GenPedigree V T, (randomPedigreeLaw parentLaw T).mass G *
            ∑ sp : SegPath T,
              if runPairPath G (starts i) sp = paths i
              then (segPathLaw T).mass sp else 0 := by
            refine Finset.prod_congr rfl fun i _ =>
              Finset.sum_congr rfl fun G _ => (Finset.mul_sum _ _ _).symm
  simp_rw [hinner_split, hnoG, ← Finset.sum_mul, (randomPedigreeLaw parentLaw T).total, one_mul]

private theorem hybridPathLaw_last {V : Type*} [Fintype V] [DecidableEq V]
    (parentLaw : Law (V × V)) (T L : ℕ) (starts : Fin L → V × V) :
    hybridPathLaw parentLaw T L starts (Fin.last L) =
      pedigreeMultiLocusPathLaw parentLaw T L starts := by
  have hlast_out : ∀ (G_s : GenPedigree V T) (Gv : Fin L → GenPedigree V T)
      (segs : Fin L → SegPath T),
      hybridOutMap starts (Fin.last L) (G_s, Gv, segs) =
        fun j : Fin L => runPairPath G_s (starts j) (segs j) := by
    intro G_s Gv segs
    funext j
    simp [hybridOutMap, j.isLt]
  refine law_ext fun paths => ?_
  dsimp only [hybridPathLaw, pushforwardFinLaw, hybridSpaceLaw, prodFinLaw,
    pedigreeMultiLocusPathLaw, mixFinLaw, quenchedPathLaw, piFinLaw, iid]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun G_s _ => ?_
  rw [Fintype.sum_prod_type]
  simp_rw [hlast_out]
  have hinner :
      (∑ segs : Fin L → SegPath T,
        if (fun j : Fin L => runPairPath G_s (starts j) (segs j)) = paths
        then ∏ i : Fin L, (segPathLaw T).mass (segs i) else 0) =
      ∏ i : Fin L, ∑ sp : SegPath T,
        if runPairPath G_s (starts i) sp = paths i then (segPathLaw T).mass sp else 0 := by
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun segs _ => ?_
    by_cases h : (fun j : Fin L => runPairPath G_s (starts j) (segs j)) = paths
    · rw [ite_eq_left h]
      refine Finset.prod_congr rfl fun i _ => ?_
      simp [congrFun h i]
    · rw [ite_eq_right h]
      have hne : ∃ i : Fin L, runPairPath G_s (starts i) (segs i) ≠ paths i := by
        by_contra hall
        push Not at hall
        exact h (funext hall)
      obtain ⟨i, hi⟩ := hne
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])).symm
  calc
    ∑ Gv : Fin L → GenPedigree V T, ∑ segs : Fin L → SegPath T,
        (if (fun j : Fin L => runPairPath G_s (starts j) (segs j)) = paths
         then (randomPedigreeLaw parentLaw T).mass G_s *
           ((∏ i : Fin L, (randomPedigreeLaw parentLaw T).mass (Gv i)) *
            (∏ i : Fin L, (segPathLaw T).mass (segs i)))
         else 0)
        = (randomPedigreeLaw parentLaw T).mass G_s *
          (∑ Gv : Fin L → GenPedigree V T,
            ∏ i : Fin L, (randomPedigreeLaw parentLaw T).mass (Gv i)) *
          (∑ segs : Fin L → SegPath T,
            if (fun j : Fin L => runPairPath G_s (starts j) (segs j)) = paths
            then ∏ i : Fin L, (segPathLaw T).mass (segs i) else 0) := by
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun segs _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun Gv _ => ?_
          split_ifs <;> ring
    _ = (randomPedigreeLaw parentLaw T).mass G_s *
          ∏ i : Fin L, ∑ sp : SegPath T,
            if runPairPath G_s (starts i) sp = paths i
            then (segPathLaw T).mass sp else 0 := by
          have htot : (∑ Gv : Fin L → GenPedigree V T,
              ∏ i : Fin L, (randomPedigreeLaw parentLaw T).mass (Gv i)) = 1 :=
            (iid (randomPedigreeLaw parentLaw T) L).total
          rw [htot, mul_one, hinner]

private theorem hybridPathLaw_step_tv_le {V : Type*} [Fintype V] [DecidableEq V]
    (parentLaw : Law (V × V)) {N_min : ℝ} (hN_min : 0 < N_min)
    (hmarg : ∀ b w, parentSlotMarginal parentLaw b w ≤ 1 / N_min)
    (T L : ℕ) (starts : Fin L → V × V) (hdisj : PairwiseDisjointStarts starts) (r : Fin L) :
    totalVariation (hybridPathLaw parentLaw T L starts r.castSucc)
        (hybridPathLaw parentLaw T L starts r.succ) ≤
      4 * (r.val : ℝ) * (T : ℝ) / N_min := by
  classical
  let P_Ω := hybridSpaceLaw parentLaw T L
  let σ : HybridSpace V T L → HybridSpace V T L := fun ω =>
    let p := swapPedigreePair starts ω.2.2 r ω.1 (ω.2.1 r)
    (p.1, Function.update ω.2.1 r p.2, ω.2.2)
  have hσ_invol : Function.Involutive σ := by
    intro ⟨G_s, Gv, segs⟩
    dsimp only [σ]
    have hupd : Function.update Gv r (swapPedigreePair starts segs r G_s (Gv r)).2 r =
        (swapPedigreePair starts segs r G_s (Gv r)).2 := by simp
    rw [hupd, swapPedigreePair_invol]
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    funext j
    by_cases hj : j = r
    · subst hj
      simp
    · simp [Function.update, hj]
  have hσ_mass : ∀ ω : HybridSpace V T L, P_Ω.mass (σ ω) = P_Ω.mass ω := by
    intro ⟨G_s, Gv, segs⟩
    dsimp only [P_Ω, hybridSpaceLaw, prodFinLaw, iid, σ]
    have hprod :
        (randomPedigreeLaw parentLaw T).mass (swapPedigreePair starts segs r G_s (Gv r)).1 *
          (∏ i : Fin L, (randomPedigreeLaw parentLaw T).mass
            (Function.update Gv r (swapPedigreePair starts segs r G_s (Gv r)).2 i)) =
        (randomPedigreeLaw parentLaw T).mass G_s *
          (∏ i : Fin L, (randomPedigreeLaw parentLaw T).mass (Gv i)) := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ r),
        ← Finset.mul_prod_erase Finset.univ
          (fun i => (randomPedigreeLaw parentLaw T).mass (Gv i)) (Finset.mem_univ r)]
      simp only [Function.update_self]
      have herase :
          (∏ i ∈ Finset.univ.erase r, (randomPedigreeLaw parentLaw T).mass
            (Function.update Gv r (swapPedigreePair starts segs r G_s (Gv r)).2 i)) =
          ∏ i ∈ Finset.univ.erase r, (randomPedigreeLaw parentLaw T).mass (Gv i) := by
        refine Finset.prod_congr rfl fun i hi => ?_
        have hne : i ≠ r := (Finset.mem_erase.mp hi).1
        simp [Function.update, hne]
      rw [herase, ← mul_assoc, ← mul_assoc, swapPedigreePair_mass]
    calc
      (randomPedigreeLaw parentLaw T).mass (swapPedigreePair starts segs r G_s (Gv r)).1 *
          ((∏ i : Fin L, (randomPedigreeLaw parentLaw T).mass
            (Function.update Gv r (swapPedigreePair starts segs r G_s (Gv r)).2 i)) *
           ∏ i : Fin L, (segPathLaw T).mass (segs i))
          = ((randomPedigreeLaw parentLaw T).mass (swapPedigreePair starts segs r G_s (Gv r)).1 *
              (∏ i : Fin L, (randomPedigreeLaw parentLaw T).mass
                (Function.update Gv r (swapPedigreePair starts segs r G_s (Gv r)).2 i))) *
              ∏ i : Fin L, (segPathLaw T).mass (segs i) := by ring
      _ = ((randomPedigreeLaw parentLaw T).mass G_s *
            (∏ i : Fin L, (randomPedigreeLaw parentLaw T).mass (Gv i))) *
            ∏ i : Fin L, (segPathLaw T).mass (segs i) := by rw [hprod]
      _ = (randomPedigreeLaw parentLaw T).mass G_s *
            ((∏ i : Fin L, (randomPedigreeLaw parentLaw T).mass (Gv i)) *
             ∏ i : Fin L, (segPathLaw T).mass (segs i)) := by ring
  have hH_swap : hybridPathLaw parentLaw T L starts r.castSucc =
      pushforwardFinLaw P_Ω (fun ω => hybridOutMap starts r.castSucc (σ ω)) :=
    (pushforwardFinLaw_comp_invol P_Ω (hybridOutMap starts r.castSucc) σ hσ_invol hσ_mass).symm
  rw [hH_swap]
  refine (totalVariation_pushforward_le_prob_ne P_Ω _ (hybridOutMap starts r.succ)).trans ?_
  have himpl : ∀ ω : HybridSpace V T L,
      hybridOutMap starts r.castSucc (σ ω) ≠ hybridOutMap starts r.succ ω →
      ∃ g : Fin T,
        (runPairPath (swapPedigreePair starts ω.2.2 r ω.1 (ω.2.1 r)).2
          (starts r) (ω.2.2 r) g.castSucc).1.1 ∈ activeVisited starts ω.2.2 r ω.1 g ∨
        (runPairPath (swapPedigreePair starts ω.2.2 r ω.1 (ω.2.1 r)).2
          (starts r) (ω.2.2 r) g.castSucc).2.1 ∈ activeVisited starts ω.2.2 r ω.1 g := by
    intro ω hne
    by_contra hno
    push Not at hno
    apply hne
    funext j
    dsimp only [hybridOutMap, σ]
    by_cases hlt : j.val < r.val
    · have hlt' : j.val < r.succ.val := by simp [Fin.val_succ]; omega
      simp only [Fin.val_castSucc, ite_eq_left hlt, ite_eq_left hlt']
      funext g
      exact runPairPath_swap_left_eq starts ω.2.2 r ω.1 (ω.2.1 r) hlt g
    · by_cases heq : j = r
      · subst heq
        have hlt' : j.val < j.succ.val := by simp
        simp only [Fin.val_castSucc, ite_eq_right hlt, ite_eq_left hlt', Function.update_self]
        exact runPairPath_agree_of_not_hit starts ω.2.2 j ω.1 (ω.2.1 j) hno
      · have hnotlt' : ¬ j.val < r.succ.val := by
          simp only [Fin.val_succ]
          intro h
          have : j.val = r.val := by omega
          exact heq (Fin.ext this)
        simp only [Fin.val_castSucc, ite_eq_right hlt, ite_eq_right hnotlt',
          Function.update_of_ne heq]
  refine (probability_mono P_Ω himpl).trans ?_
  have hcomp_event :
      probability P_Ω (fun ω =>
        ∃ g : Fin T,
          (runPairPath (swapPedigreePair starts ω.2.2 r ω.1 (ω.2.1 r)).2
            (starts r) (ω.2.2 r) g.castSucc).1.1 ∈ activeVisited starts ω.2.2 r ω.1 g ∨
          (runPairPath (swapPedigreePair starts ω.2.2 r ω.1 (ω.2.1 r)).2
            (starts r) (ω.2.2 r) g.castSucc).2.1 ∈ activeVisited starts ω.2.2 r ω.1 g) =
      probability P_Ω (fun ω =>
        ∃ g : Fin T,
          (runPairPath (ω.2.1 r) (starts r) (ω.2.2 r) g.castSucc).1.1 ∈
            activeVisited starts ω.2.2 r ω.1 g ∨
          (runPairPath (ω.2.1 r) (starts r) (ω.2.2 r) g.castSucc).2.1 ∈
            activeVisited starts ω.2.2 r ω.1 g) := by
    have h := probability_comp_invol P_Ω
      (fun ω => ∃ g : Fin T,
        (runPairPath (ω.2.1 r) (starts r) (ω.2.2 r) g.castSucc).1.1 ∈
          activeVisited starts ω.2.2 r ω.1 g ∨
        (runPairPath (ω.2.1 r) (starts r) (ω.2.2 r) g.castSucc).2.1 ∈
          activeVisited starts ω.2.2 r ω.1 g)
      σ hσ_invol hσ_mass
    rw [← h]
    congr 1
    funext ω
    dsimp only [σ]
    simp only [Function.update_self, activeVisited_swap_left_eq]
  rw [hcomp_event]
  let er := finSplitAtEquiv (X := GenPedigree V T) r
  have hprob_fact :
      probability P_Ω (fun ω =>
        ∃ g : Fin T,
          (runPairPath (ω.2.1 r) (starts r) (ω.2.2 r) g.castSucc).1.1 ∈
            activeVisited starts ω.2.2 r ω.1 g ∨
          (runPairPath (ω.2.1 r) (starts r) (ω.2.2 r) g.castSucc).2.1 ∈
            activeVisited starts ω.2.2 r ω.1 g) =
      ∑ G_s : GenPedigree V T, (randomPedigreeLaw parentLaw T).mass G_s *
        ∑ segs : Fin L → SegPath T, (iid (segPathLaw T) L).mass segs *
          probability (randomPedigreeLaw parentLaw T) (fun Gr =>
            ∃ g : Fin T,
              (runPairPath Gr (starts r) (segs r) g.castSucc).1.1 ∈
                activeVisited starts segs r G_s g ∨
              (runPairPath Gr (starts r) (segs r) g.castSucc).2.1 ∈
                activeVisited starts segs r G_s g) := by
    unfold probability
    dsimp only [P_Ω, hybridSpaceLaw, prodFinLaw]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun G_s _ => ?_
    rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun segs _ => ?_
    rw [Fintype.sum_equiv er _
      (fun p => if (∃ g : Fin T,
          (runPairPath p.1 (starts r) (segs r) g.castSucc).1.1 ∈
            activeVisited starts segs r G_s g ∨
          (runPairPath p.1 (starts r) (segs r) g.castSucc).2.1 ∈
            activeVisited starts segs r G_s g)
        then (randomPedigreeLaw parentLaw T).mass G_s *
          ((iid (randomPedigreeLaw parentLaw T) L).mass (er.symm p) *
           (iid (segPathLaw T) L).mass segs)
        else 0)
      (fun Gv => by
        have h1 : er.symm (er Gv) = Gv := er.left_inv Gv
        have h2 : (er Gv).1 = Gv r := rfl
        dsimp only
        simp [h1, h2])]
    rw [Fintype.sum_prod_type]
    have hrest_tot :
        ∑ Grest : {j : Fin L // j ≠ r} → GenPedigree V T,
          ∏ j : {j : Fin L // j ≠ r}, (randomPedigreeLaw parentLaw T).mass (Grest j) = 1 := by
      rw [← Fintype.prod_sum]
      simp [(randomPedigreeLaw parentLaw T).total]
    have hmass_er : ∀ (Gr : GenPedigree V T) (Grest : {j : Fin L // j ≠ r} → GenPedigree V T),
        (iid (randomPedigreeLaw parentLaw T) L).mass (er.symm (Gr, Grest)) =
          (randomPedigreeLaw parentLaw T).mass Gr *
            ∏ j : {j : Fin L // j ≠ r}, (randomPedigreeLaw parentLaw T).mass (Grest j) := by
      intro Gr Grest
      simp only [iid]
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ r)]
      congr 1
      · simp [er, finSplitAtEquiv]
      · refine Finset.prod_bij (fun j hj => (⟨j, (Finset.mem_erase.mp hj).1⟩ :
            {j : Fin L // j ≠ r})) ?_ ?_ ?_ ?_
        · intro _ _
          exact Finset.mem_univ _
        · intro j₁ _ j₂ _ hEq
          exact congrArg Subtype.val hEq
        · intro j _
          exact ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ j.1⟩, rfl⟩
        · intro j hj
          have hjne : j ≠ r := (Finset.mem_erase.mp hj).1
          simp [er, finSplitAtEquiv, hjne]
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun Gr _ => ?_
    by_cases hE : ∃ g : Fin T,
        (runPairPath Gr (starts r) (segs r) g.castSucc).1.1 ∈
          activeVisited starts segs r G_s g ∨
        (runPairPath Gr (starts r) (segs r) g.castSucc).2.1 ∈
          activeVisited starts segs r G_s g
    · simp_rw [ite_eq_left hE, hmass_er]
      calc
        ∑ Grest : {j : Fin L // j ≠ r} → GenPedigree V T,
            (randomPedigreeLaw parentLaw T).mass G_s *
              ((randomPedigreeLaw parentLaw T).mass Gr *
                (∏ j : {j : Fin L // j ≠ r}, (randomPedigreeLaw parentLaw T).mass (Grest j)) *
               (iid (segPathLaw T) L).mass segs)
            = (randomPedigreeLaw parentLaw T).mass G_s *
                ((iid (segPathLaw T) L).mass segs * (randomPedigreeLaw parentLaw T).mass Gr) *
                (∑ Grest : {j : Fin L // j ≠ r} → GenPedigree V T,
                  ∏ j : {j : Fin L // j ≠ r},
                    (randomPedigreeLaw parentLaw T).mass (Grest j)) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun Grest _ => by ring
        _ = (randomPedigreeLaw parentLaw T).mass G_s *
              ((iid (segPathLaw T) L).mass segs * (randomPedigreeLaw parentLaw T).mass Gr) := by
              rw [hrest_tot, mul_one]
    · simp [hE]
  rw [hprob_fact]
  have hinner_le : ∀ (G_s : GenPedigree V T) (segs : Fin L → SegPath T),
      probability (randomPedigreeLaw parentLaw T) (fun Gr =>
        ∃ g : Fin T,
          (runPairPath Gr (starts r) (segs r) g.castSucc).1.1 ∈
            activeVisited starts segs r G_s g ∨
          (runPairPath Gr (starts r) (segs r) g.castSucc).2.1 ∈
            activeVisited starts segs r G_s g) ≤
      4 * (r.val : ℝ) * (T : ℝ) / N_min := by
    intro G_s segs
    refine hit_fixed_sets_prob_le parentLaw hN_min hmarg (starts r) (segs r)
      (activeVisited starts segs r G_s) (card_activeVisited_le starts segs r G_s) ?_
    intro h0
    have hcast0 : (⟨0, h0⟩ : Fin T).castSucc = 0 := rfl
    constructor
    · intro hmem
      rw [activeVisited, Finset.mem_biUnion] at hmem
      obtain ⟨j, hj, hju⟩ := hmem
      have hjne : r ≠ j := fun hEq => by
        have hlt := (Finset.mem_filter.mp hj).2
        omega
      have hd := hdisj r j hjne
      rw [hcast0] at hju
      simp only [runPairPath, tracePair_zero, Finset.mem_insert, Finset.mem_singleton] at hju
      rcases hju with h1 | h2
      · exact hd.1 h1
      · exact hd.2.1 h2
    · intro hmem
      rw [activeVisited, Finset.mem_biUnion] at hmem
      obtain ⟨j, hj, hju⟩ := hmem
      have hjne : r ≠ j := fun hEq => by
        have hlt := (Finset.mem_filter.mp hj).2
        omega
      have hd := hdisj r j hjne
      rw [hcast0] at hju
      simp only [runPairPath, tracePair_zero, Finset.mem_insert, Finset.mem_singleton] at hju
      rcases hju with h1 | h2
      · exact hd.2.2.1 h1
      · exact hd.2.2.2 h2
  calc
    ∑ G_s : GenPedigree V T, (randomPedigreeLaw parentLaw T).mass G_s *
      ∑ segs : Fin L → SegPath T, (iid (segPathLaw T) L).mass segs *
        probability (randomPedigreeLaw parentLaw T) (fun Gr =>
          ∃ g : Fin T,
            (runPairPath Gr (starts r) (segs r) g.castSucc).1.1 ∈
              activeVisited starts segs r G_s g ∨
            (runPairPath Gr (starts r) (segs r) g.castSucc).2.1 ∈
              activeVisited starts segs r G_s g)
        ≤ ∑ G_s : GenPedigree V T, (randomPedigreeLaw parentLaw T).mass G_s *
            ∑ segs : Fin L → SegPath T, (iid (segPathLaw T) L).mass segs *
              (4 * (r.val : ℝ) * (T : ℝ) / N_min) := by
          refine Finset.sum_le_sum fun G_s _ =>
            mul_le_mul_of_nonneg_left ?_ ((randomPedigreeLaw parentLaw T).nonneg G_s)
          exact Finset.sum_le_sum fun segs _ =>
            mul_le_mul_of_nonneg_left (hinner_le G_s segs) ((iid (segPathLaw T) L).nonneg segs)
    _ = 4 * (r.val : ℝ) * (T : ℝ) / N_min := by
          simp_rw [← Finset.sum_mul, (iid (segPathLaw T) L).total, one_mul]
          rw [(randomPedigreeLaw parentLaw T).total, one_mul]

theorem unconditional_L_locus_path_tv_upper {V : Type*} [Fintype V] [DecidableEq V]
    (parentLaw : Law (V × V)) {N_min : ℝ} (hN_min : 0 < N_min)
    (hmarg : ∀ b w, parentSlotMarginal parentLaw b w ≤ 1 / N_min)
    (T L : ℕ) (starts : Fin L → V × V) (hdisj : PairwiseDisjointStarts starts) :
    totalVariation
        (pedigreeMultiLocusPathLaw parentLaw T L starts)
        (indepMultiLocusPathLaw parentLaw T L starts) ≤
      2 * (L : ℝ) * ((L : ℝ) - 1) * (T : ℝ) / N_min := by
  rw [totalVariation_comm, ← hybridPathLaw_zero parentLaw T L starts,
    ← hybridPathLaw_last parentLaw T L starts]
  have htel := multilocus_tv_telescoping_le L (hybridPathLaw parentLaw T L starts)
    (ε := fun r : Fin L => 4 * (r.val : ℝ) * (T : ℝ) / N_min)
    (hybridPathLaw_step_tv_le parentLaw hN_min hmarg T L starts hdisj)
  refine htel.trans_eq ?_
  have hsum_eq :
      (∑ r : Fin L, 4 * (r.val : ℝ) * (T : ℝ) / N_min) =
        (∑ r : Fin L, (r.val : ℝ)) * (4 * (T : ℝ) / N_min) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => by ring
  rw [hsum_eq, sum_fin_val_real]
  ring

theorem unconditional_L_locus_path_tv_tendsto_zero
    {V : ℕ → Type*} [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)]
    (parentLaw : ∀ n, Law (V n × V n)) (T L : ℕ → ℕ) (N_min : ℕ → ℝ)
    (starts : ∀ n, Fin (L n) → V n × V n)
    (hdisj : ∀ n, PairwiseDisjointStarts (starts n))
    (hN_pos : ∀ n, 0 < N_min n)
    (hmarg : ∀ n b w, parentSlotMarginal (parentLaw n) b w ≤ 1 / N_min n)
    (h_ratio : Tendsto (fun n => (L n : ℝ) ^ 2 * (T n : ℝ) / N_min n) atTop (nhds 0)) :
    Tendsto
      (fun n => totalVariation
        (pedigreeMultiLocusPathLaw (parentLaw n) (T n) (L n) (starts n))
        (indepMultiLocusPathLaw (parentLaw n) (T n) (L n) (starts n)))
      atTop (nhds 0) := by
  have h2 : Tendsto (fun n => 2 * ((L n : ℝ) ^ 2 * (T n : ℝ) / N_min n)) atTop (nhds 0) := by
    simpa using h_ratio.const_mul 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2
    (Eventually.of_forall fun n => totalVariation_nonneg _ _)
    (Eventually.of_forall fun n => ?_)
  have hup := unconditional_L_locus_path_tv_upper (parentLaw n) (hN_pos n) (hmarg n)
    (T n) (L n) (starts n) (hdisj n)
  refine hup.trans ?_
  have hle : 2 * (L n : ℝ) * ((L n : ℝ) - 1) * (T n : ℝ) ≤
      2 * ((L n : ℝ) ^ 2 * (T n : ℝ)) := by
    have hL : (0 : ℝ) ≤ (L n : ℝ) := Nat.cast_nonneg _
    have hT : (0 : ℝ) ≤ (T n : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hdiv := div_le_div_of_nonneg_right hle (hN_pos n).le
  refine hdiv.trans_eq ?_
  ring

theorem unconditional_L_locus_path_tv_upper_selfing
    (N : ℕ) (hN : 0 < N) (T L : ℕ) (starts : Fin L → Fin N × Fin N)
    (hdisj : PairwiseDisjointStarts starts) :
    totalVariation
        (pedigreeMultiLocusPathLaw (parentPairLawSelfing N hN) T L starts)
        (indepMultiLocusPathLaw (parentPairLawSelfing N hN) T L starts) ≤
      2 * (L : ℝ) * ((L : ℝ) - 1) * (T : ℝ) / (N : ℝ) :=
  unconditional_L_locus_path_tv_upper (parentPairLawSelfing N hN) (Nat.cast_pos.mpr hN)
    (fun b w => le_of_eq (parentSlotMarginal_selfing N hN b w)) T L starts hdisj

theorem unconditional_L_locus_path_tv_upper_monoecy
    (N : ℕ) (hN : 2 ≤ N) (T L : ℕ) (starts : Fin L → Fin N × Fin N)
    (hdisj : PairwiseDisjointStarts starts) :
    totalVariation
        (pedigreeMultiLocusPathLaw (parentPairLawMonoecy N hN) T L starts)
        (indepMultiLocusPathLaw (parentPairLawMonoecy N hN) T L starts) ≤
      2 * (L : ℝ) * ((L : ℝ) - 1) * (T : ℝ) / (N : ℝ) :=
  unconditional_L_locus_path_tv_upper (parentPairLawMonoecy N hN) (Nat.cast_pos.mpr (by omega))
    (fun b w => le_of_eq (parentSlotMarginal_monoecy N hN b w)) T L starts hdisj

theorem unconditional_L_locus_path_tv_upper_twoSex
    (Nf Nm : ℕ) (hNf : 0 < Nf) (hNm : 0 < Nm) (T L : ℕ)
    (starts : Fin L → (Fin Nf ⊕ Fin Nm) × (Fin Nf ⊕ Fin Nm))
    (hdisj : PairwiseDisjointStarts starts) :
    totalVariation
        (pedigreeMultiLocusPathLaw (parentPairLawTwoSex Nf Nm hNf hNm) T L starts)
        (indepMultiLocusPathLaw (parentPairLawTwoSex Nf Nm hNf hNm) T L starts) ≤
      2 * (L : ℝ) * ((L : ℝ) - 1) * (T : ℝ) / ((min Nf Nm : ℕ) : ℝ) :=
  unconditional_L_locus_path_tv_upper (parentPairLawTwoSex Nf Nm hNf hNm)
    (by exact_mod_cast lt_min hNf hNm)
    (parentSlotMarginal_twoSex_le Nf Nm hNf hNm) T L starts hdisj

end MultiLocusFullPathCoupling

section AbsorbingCoalescenceAndSamePairCoupling

private theorem totalVariation_pushforwardFinLaw_le {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq β] (P Q : Law α) (f : α → β) :
    totalVariation (pushforwardFinLaw P f) (pushforwardFinLaw Q f) ≤ totalVariation P Q := by
  unfold totalVariation pushforwardFinLaw
  refine div_le_div_of_nonneg_right ?_ (by norm_num)
  calc
    ∑ b : β, |(∑ a : α, if f a = b then P.mass a else 0) -
        ∑ a : α, if f a = b then Q.mass a else 0|
        = ∑ b : β, |∑ a : α, if f a = b then P.mass a - Q.mass a else 0| := by
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [← Finset.sum_sub_distrib]
          congr 1
          refine Finset.sum_congr rfl fun a _ => ?_
          split_ifs <;> ring
    _ ≤ ∑ b : β, ∑ a : α, |if f a = b then P.mass a - Q.mass a else 0| :=
          Finset.sum_le_sum fun b _ => Finset.abs_sum_le_sum_abs _ _
    _ = ∑ a : α, ∑ b : β, if f a = b then |P.mass a - Q.mass a| else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          split_ifs <;> simp
    _ = ∑ a : α, |P.mass a - Q.mass a| := by
          refine Finset.sum_congr rfl fun a _ => by simp

private theorem pushforwardFinLaw_comp {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq β] [DecidableEq γ] (P : Law α) (f : α → β) (g : β → γ) :
    pushforwardFinLaw (pushforwardFinLaw P f) g = pushforwardFinLaw P (fun a => g (f a)) := by
  refine law_ext fun c => ?_
  unfold pushforwardFinLaw
  dsimp only
  have h1 : ∀ b : β,
      (if g b = c then ∑ a : α, if f a = b then P.mass a else 0 else 0) =
        ∑ a : α, if g b = c then (if f a = b then P.mass a else 0) else 0 := fun b => by
    split_ifs <;> simp
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h2 : ∀ b : β,
      (if g b = c then (if f a = b then P.mass a else 0) else 0) =
        if b = f a then (if g (f a) = c then P.mass a else 0) else 0 := by
    intro b
    by_cases hb : b = f a
    · subst hb
      simp
    · have hne : f a ≠ b := Ne.symm hb
      simp [hb, hne]
  simp_rw [h2]
  simp

private theorem pushforwardFinLaw_mixFinLaw {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq γ] (P : Law α) (K : α → Law β) (f : β → γ) :
    pushforwardFinLaw (mixFinLaw P K) f =
      mixFinLaw P (fun a => pushforwardFinLaw (K a) f) := by
  refine law_ext fun c => ?_
  unfold pushforwardFinLaw mixFinLaw
  dsimp only
  have h1 : ∀ b : β,
      (if f b = c then ∑ a : α, P.mass a * (K a).mass b else 0) =
        ∑ a : α, P.mass a * (if f b = c then (K a).mass b else 0) := fun b => by
    by_cases h : f b = c <;> simp [h]
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]

private theorem pushforwardFinLaw_piFinLaw {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X Y : ι → Type*} [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)]
    (P : ∀ i, Law (X i)) (f : ∀ i, X i → Y i) :
    pushforwardFinLaw (piFinLaw P) (fun x i => f i (x i)) =
      piFinLaw (fun i => pushforwardFinLaw (P i) (f i)) := by
  refine law_ext fun y => ?_
  unfold pushforwardFinLaw piFinLaw
  dsimp only
  have hpt : ∀ x : ∀ i, X i,
      (if (fun i => f i (x i)) = y then ∏ i, (P i).mass (x i) else 0) =
        ∏ i, if f i (x i) = y i then (P i).mass (x i) else 0 := by
    intro x
    by_cases h : (fun i => f i (x i)) = y
    · rw [ite_eq_left h]
      refine Finset.prod_congr rfl fun i _ => ?_
      simp [congrFun h i]
    · rw [ite_eq_right h]
      have hex : ∃ i : ι, f i (x i) ≠ y i := by
        by_contra hall
        push Not at hall
        exact h (funext hall)
      obtain ⟨i, hi⟩ := hex
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])).symm
  simp_rw [hpt]
  exact (Fintype.prod_sum fun i u => if f i u = y i then (P i).mass u else 0).symm

def stepPairAbsorbing {V : Type*} [DecidableEq V] (G0 : V → V × V)
    (st : (V × Bool) × (V × Bool)) (c : Bool × Bool) : (V × Bool) × (V × Bool) :=
  if st.1 = st.2 then (st.1, st.1) else stepPair G0 st c

theorem stepPairAbsorbing_of_eq {V : Type*} [DecidableEq V] (G0 : V → V × V)
    {st : (V × Bool) × (V × Bool)} (h : st.1 = st.2) (c : Bool × Bool) :
    stepPairAbsorbing G0 st c = (st.1, st.1) := by
  simp [stepPairAbsorbing, h]

theorem stepPairAbsorbing_of_ne {V : Type*} [DecidableEq V] (G0 : V → V × V)
    {st : (V × Bool) × (V × Bool)} (h : st.1 ≠ st.2) (c : Bool × Bool) :
    stepPairAbsorbing G0 st c = stepPair G0 st c := by
  simp [stepPairAbsorbing, h]

def tracePairAbsorbingAux {V : Type*} [DecidableEq V] {k : ℕ} (G : GenPedigree V k)
    (init : (V × Bool) × (V × Bool)) (seg : Fin k → Bool × Bool) :
    (g : ℕ) → g ≤ k → (V × Bool) × (V × Bool)
  | 0, _ => init
  | g + 1, hg =>
    stepPairAbsorbing (G ⟨g, hg⟩)
      (tracePairAbsorbingAux G init seg g (Nat.le_of_succ_le hg)) (seg ⟨g, hg⟩)

def tracePairAbsorbing {V : Type*} [DecidableEq V] {k : ℕ} (G : GenPedigree V k)
    (init : (V × Bool) × (V × Bool)) (seg : Fin k → Bool × Bool)
    (g : Fin (k + 1)) : (V × Bool) × (V × Bool) :=
  tracePairAbsorbingAux G init seg g.val (Nat.lt_succ_iff.mp g.isLt)

theorem tracePairAbsorbing_zero {V : Type*} [DecidableEq V] {k : ℕ} (G : GenPedigree V k)
    (init : (V × Bool) × (V × Bool)) (seg : Fin k → Bool × Bool) :
    tracePairAbsorbing G init seg 0 = init :=
  rfl

theorem tracePairAbsorbing_succ {V : Type*} [DecidableEq V] {k : ℕ} (G : GenPedigree V k)
    (init : (V × Bool) × (V × Bool)) (seg : Fin k → Bool × Bool) (g : Fin k) :
    tracePairAbsorbing G init seg g.succ =
      stepPairAbsorbing (G g) (tracePairAbsorbing G init seg g.castSucc) (seg g) :=
  rfl

theorem tracePairAbsorbing_absorbing {V : Type*} [DecidableEq V] {k : ℕ}
    (G : GenPedigree V k) (init : (V × Bool) × (V × Bool)) (seg : Fin k → Bool × Bool)
    {g₁ g₂ : Fin (k + 1)} (hle : g₁ ≤ g₂)
    (hcoal : (tracePairAbsorbing G init seg g₁).1 = (tracePairAbsorbing G init seg g₁).2) :
    tracePairAbsorbing G init seg g₂ = tracePairAbsorbing G init seg g₁ ∧
      (tracePairAbsorbing G init seg g₂).1 = (tracePairAbsorbing G init seg g₂).2 := by
  have haux : ∀ (d : ℕ) (hd : g₁.val + d ≤ k),
      tracePairAbsorbingAux G init seg (g₁.val + d) hd = tracePairAbsorbing G init seg g₁ := by
    intro d
    induction d with
    | zero =>
      intro hd
      rfl
    | succ d ih =>
      intro hd
      have hd' : g₁.val + d ≤ k := Nat.le_of_succ_le hd
      change stepPairAbsorbing (G ⟨g₁.val + d, hd⟩)
        (tracePairAbsorbingAux G init seg (g₁.val + d) hd') (seg ⟨g₁.val + d, hd⟩) =
        tracePairAbsorbing G init seg g₁
      rw [ih hd', stepPairAbsorbing_of_eq _ hcoal]
      exact Prod.ext rfl hcoal
  obtain ⟨d, hd⟩ : ∃ d, g₂.val = g₁.val + d := ⟨g₂.val - g₁.val, by omega⟩
  have hdk : g₁.val + d ≤ k := by
    have := Nat.lt_succ_iff.mp g₂.isLt
    omega
  have hg2 : g₂ = ⟨g₁.val + d, Nat.lt_succ_of_le hdk⟩ := Fin.ext hd
  have heq : tracePairAbsorbing G init seg g₂ = tracePairAbsorbing G init seg g₁ := by
    rw [hg2]
    exact haux d hdk
  exact ⟨heq, by rw [heq]; exact hcoal⟩

def coalescedWithinAbsorbing {V : Type*} [DecidableEq V] {k : ℕ}
    (G : GenPedigree V k) (init : (V × Bool) × (V × Bool))
    (seg : Fin k → Bool × Bool) : Bool :=
  decide (∃ g : Fin k,
    (tracePairAbsorbing G init seg g.succ).1 = (tracePairAbsorbing G init seg g.succ).2)

theorem coalescedWithinAbsorbing_iff_last_eq {V : Type*} [DecidableEq V] {k : ℕ}
    (G : GenPedigree V k) {init : (V × Bool) × (V × Bool)} (hinit : init.1 ≠ init.2)
    (seg : Fin k → Bool × Bool) :
    coalescedWithinAbsorbing G init seg = true ↔
      (tracePairAbsorbing G init seg (Fin.last k)).1 =
        (tracePairAbsorbing G init seg (Fin.last k)).2 := by
  simp only [coalescedWithinAbsorbing, decide_eq_true_eq]
  constructor
  · rintro ⟨g, hg⟩
    have hle : g.succ ≤ Fin.last k := Fin.le_last g.succ
    exact (tracePairAbsorbing_absorbing G init seg hle hg).2
  · intro hlast
    cases k with
    | zero =>
      exact (hinit hlast).elim
    | succ m =>
      refine ⟨Fin.last m, ?_⟩
      simpa only [Fin.succ_last] using hlast

def firstCoalIndexAux {V : Type*} [DecidableEq V] {k : ℕ} (p : PairPath V k) :
    (m : ℕ) → m ≤ k → Option (Fin k)
  | 0, _ => none
  | m + 1, hm =>
      match firstCoalIndexAux p m (Nat.le_of_succ_le hm) with
      | some g => some g
      | none =>
          if (p (⟨m, hm⟩ : Fin k).succ).1 = (p (⟨m, hm⟩ : Fin k).succ).2 then
            some ⟨m, hm⟩
          else none

def pathFirstCoalTime {V : Type*} [DecidableEq V] {k : ℕ} (p : PairPath V k) :
    Option (Fin k) :=
  firstCoalIndexAux p k le_rfl

private theorem firstCoalIndexAux_eq_none_iff {V : Type*} [DecidableEq V] {k : ℕ}
    (p : PairPath V k) :
    ∀ (m : ℕ) (hm : m ≤ k),
      firstCoalIndexAux p m hm = none ↔
        ∀ j : Fin k, j.val < m → (p j.succ).1 ≠ (p j.succ).2
  | 0, _ => by
    simp [firstCoalIndexAux]
  | m + 1, hm => by
    have ih := firstCoalIndexAux_eq_none_iff p m (Nat.le_of_succ_le hm)
    dsimp only [firstCoalIndexAux]
    cases hprev : firstCoalIndexAux p m (Nat.le_of_succ_le hm) with
    | some g =>
      simp only [reduceCtorEq, false_iff, not_forall, not_not]
      have hnot : ¬ ∀ j : Fin k, j.val < m → (p j.succ).1 ≠ (p j.succ).2 := by
        intro hall
        have hnone := ih.mpr hall
        rw [hprev] at hnone
        simp at hnone
      push Not at hnot
      obtain ⟨j, hjm, hjEq⟩ := hnot
      exact ⟨j, Nat.lt_succ_of_lt hjm, hjEq⟩
    | none =>
      have hallm : ∀ j : Fin k, j.val < m → (p j.succ).1 ≠ (p j.succ).2 := ih.mp hprev
      by_cases hcur : (p (⟨m, hm⟩ : Fin k).succ).1 = (p (⟨m, hm⟩ : Fin k).succ).2
      · simp only [hcur, ↓reduceIte, reduceCtorEq, false_iff, not_forall, not_not]
        exact ⟨⟨m, hm⟩, Nat.lt_succ_self m, hcur⟩
      · simp only [hcur, ↓reduceIte, true_iff]
        intro j hjm
        rcases Nat.lt_succ_iff_lt_or_eq.mp hjm with hlt | heq
        · exact hallm j hlt
        · have hj : j = ⟨m, hm⟩ := Fin.ext heq
          rw [hj]
          exact hcur

private theorem firstCoalIndexAux_eq_some_iff {V : Type*} [DecidableEq V] {k : ℕ}
    (p : PairPath V k) :
    ∀ (m : ℕ) (hm : m ≤ k) (g : Fin k),
      firstCoalIndexAux p m hm = some g ↔
        g.val < m ∧ (p g.succ).1 = (p g.succ).2 ∧
          ∀ j : Fin k, j.val < g.val → (p j.succ).1 ≠ (p j.succ).2
  | 0, _, g => by
    simp [firstCoalIndexAux]
  | m + 1, hm, g => by
    have ih := firstCoalIndexAux_eq_some_iff p m (Nat.le_of_succ_le hm)
    have ih_none := firstCoalIndexAux_eq_none_iff p m (Nat.le_of_succ_le hm)
    dsimp only [firstCoalIndexAux]
    cases hprev : firstCoalIndexAux p m (Nat.le_of_succ_le hm) with
    | some g₀ =>
      have hg₀ := (ih g₀).mp hprev
      constructor
      · intro hEq
        have : g₀ = g := Option.some.inj hEq
        subst this
        exact ⟨Nat.lt_succ_of_lt hg₀.1, hg₀.2.1, hg₀.2.2⟩
      · rintro ⟨hgm, hgEq, hmin⟩
        have hg_lt_m : g.val < m := by
          by_contra hge
          have hge' : m ≤ g.val := Nat.le_of_not_lt hge
          exact hmin g₀ (lt_of_lt_of_le hg₀.1 hge') hg₀.2.1
        have hEq : some g₀ = some g := hprev.symm.trans ((ih g).mpr ⟨hg_lt_m, hgEq, hmin⟩)
        exact hEq
    | none =>
      have hallm := ih_none.mp hprev
      by_cases hcur : (p (⟨m, hm⟩ : Fin k).succ).1 = (p (⟨m, hm⟩ : Fin k).succ).2
      · simp only [hcur, ↓reduceIte, Option.some.injEq]
        constructor
        · rintro rfl
          exact ⟨Nat.lt_succ_self m, hcur, hallm⟩
        · rintro ⟨hgm, hgEq, _⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hgm with hlt | heq
          · exact (hallm g hlt hgEq).elim
          · exact Fin.ext heq.symm
      · simp only [hcur, ↓reduceIte, reduceCtorEq, false_iff]
        rintro ⟨hgm, hgEq, _⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hgm with hlt | heq
        · exact hallm g hlt hgEq
        · have hj : g = ⟨m, hm⟩ := Fin.ext heq
          rw [hj] at hgEq
          exact hcur hgEq

theorem pathFirstCoalTime_eq_none_iff {V : Type*} [DecidableEq V] {k : ℕ}
    (p : PairPath V k) :
    pathFirstCoalTime p = none ↔ ∀ g : Fin k, (p g.succ).1 ≠ (p g.succ).2 := by
  rw [pathFirstCoalTime, firstCoalIndexAux_eq_none_iff]
  exact ⟨fun h g => h g g.isLt, fun h g _ => h g⟩

theorem pathFirstCoalTime_eq_some_iff {V : Type*} [DecidableEq V] {k : ℕ}
    (p : PairPath V k) (g : Fin k) :
    pathFirstCoalTime p = some g ↔
      (p g.succ).1 = (p g.succ).2 ∧ ∀ j : Fin k, j < g → (p j.succ).1 ≠ (p j.succ).2 := by
  rw [pathFirstCoalTime, firstCoalIndexAux_eq_some_iff]
  simp only [g.isLt, true_and, Fin.lt_def]

theorem pathFirstCoalTime_isSome_eq {V : Type*} [DecidableEq V] {k : ℕ}
    (p : PairPath V k) :
    (pathFirstCoalTime p).isSome = decide (∃ g : Fin k, (p g.succ).1 = (p g.succ).2) := by
  cases h : pathFirstCoalTime p with
  | none =>
    have hall := (pathFirstCoalTime_eq_none_iff p).mp h
    simp [hall]
  | some g =>
    have hg := ((pathFirstCoalTime_eq_some_iff p g).mp h).1
    have hex : ∃ g' : Fin k, (p g'.succ).1 = (p g'.succ).2 := ⟨g, hg⟩
    simp [hex]

def absorbPairPathAux {V : Type*} [DecidableEq V] {T : ℕ} (p : PairPath V T) :
    (g : ℕ) → g ≤ T → (V × Bool) × (V × Bool)
  | 0, _ => p 0
  | g + 1, hg =>
      let prev := absorbPairPathAux p g (Nat.le_of_succ_le hg)
      if prev.1 = prev.2 then (prev.1, prev.1) else p ⟨g + 1, Nat.lt_succ_of_le hg⟩

def absorbPairPath {V : Type*} [DecidableEq V] {T : ℕ} (p : PairPath V T) : PairPath V T :=
  fun g => absorbPairPathAux p g.val (Nat.lt_succ_iff.mp g.isLt)

theorem absorbPairPath_tracePair {V : Type*} [DecidableEq V] {T : ℕ}
    (G : GenPedigree V T) (init : (V × Bool) × (V × Bool)) (seg : Fin T → Bool × Bool) :
    absorbPairPath (tracePair G init seg) = tracePairAbsorbing G init seg := by
  have haux : ∀ (m : ℕ) (hm : m ≤ T),
      absorbPairPathAux (tracePair G init seg) m hm = tracePairAbsorbingAux G init seg m hm ∧
      ((absorbPairPathAux (tracePair G init seg) m hm).1 ≠
          (absorbPairPathAux (tracePair G init seg) m hm).2 →
        absorbPairPathAux (tracePair G init seg) m hm = tracePairAux G init seg m hm) := by
    intro m
    induction m with
    | zero =>
      intro _
      exact ⟨rfl, fun _ => rfl⟩
    | succ m ih =>
      intro hm
      have hm' : m ≤ T := Nat.le_of_succ_le hm
      rcases ih hm' with ⟨heq, hne⟩
      dsimp only [absorbPairPathAux, tracePairAbsorbingAux]
      by_cases hcoal : (absorbPairPathAux (tracePair G init seg) m hm').1 =
          (absorbPairPathAux (tracePair G init seg) m hm').2
      · rw [ite_eq_left hcoal, ← heq, stepPairAbsorbing_of_eq _ hcoal]
        exact ⟨rfl, fun h => (h rfl).elim⟩
      · rw [ite_eq_right hcoal, ← heq, stepPairAbsorbing_of_ne _ hcoal, hne hcoal]
        exact ⟨rfl, fun _ => rfl⟩
  funext g
  exact (haux g.val (Nat.lt_succ_iff.mp g.isLt)).1

private theorem tracePairAbsorbing_eq_tracePair_up_to {V : Type*} [DecidableEq V] {k : ℕ}
    (G : GenPedigree V k) {init : (V × Bool) × (V × Bool)} (hinit : init.1 ≠ init.2)
    (seg : Fin k → Bool × Bool) :
    ∀ (m : ℕ) (hm : m ≤ k),
      (∀ j : Fin k, j.val < m → (tracePair G init seg j.succ).1 ≠ (tracePair G init seg j.succ).2) →
      tracePairAbsorbingAux G init seg m hm = tracePairAux G init seg m hm
  | 0, _, _ => rfl
  | m + 1, hm, hno => by
    have hm' : m ≤ k := Nat.le_of_succ_le hm
    have hprev := tracePairAbsorbing_eq_tracePair_up_to G hinit seg m hm'
      (fun j hj => hno j (Nat.lt_succ_of_lt hj))
    dsimp only [tracePairAbsorbingAux, tracePairAux]
    rw [hprev]
    have hne : (tracePairAux G init seg m hm').1 ≠ (tracePairAux G init seg m hm').2 := by
      cases m with
      | zero => exact hinit
      | succ m' => exact hno ⟨m', hm'⟩ (show (⟨m', hm'⟩ : Fin k).val < m' + 1 + 1 by dsimp; omega)
    exact stepPairAbsorbing_of_ne _ hne _

theorem pathFirstCoalTime_tracePairAbsorbing {V : Type*} [DecidableEq V] {k : ℕ}
    (G : GenPedigree V k) {init : (V × Bool) × (V × Bool)} (hinit : init.1 ≠ init.2)
    (seg : Fin k → Bool × Bool) :
    pathFirstCoalTime (tracePairAbsorbing G init seg) =
      pathFirstCoalTime (tracePair G init seg) := by
  cases h : pathFirstCoalTime (tracePair G init seg) with
  | none =>
    have hall := (pathFirstCoalTime_eq_none_iff _).mp h
    rw [pathFirstCoalTime_eq_none_iff]
    intro g
    have heq := tracePairAbsorbing_eq_tracePair_up_to G hinit seg (g.val + 1) g.isLt
      (fun j _ => hall j)
    change (tracePairAbsorbingAux G init seg (g.val + 1) g.isLt).1 ≠
      (tracePairAbsorbingAux G init seg (g.val + 1) g.isLt).2
    rw [heq]
    exact hall g
  | some g =>
    rcases (pathFirstCoalTime_eq_some_iff _ g).mp h with ⟨hgEq, hmin⟩
    rw [pathFirstCoalTime_eq_some_iff]
    have hlt_eq : ∀ j : Fin k, j < g →
        tracePairAbsorbing G init seg j.succ = tracePair G init seg j.succ := by
      intro j hj
      exact tracePairAbsorbing_eq_tracePair_up_to G hinit seg (j.val + 1) j.isLt
        (fun i hi => hmin i (Fin.lt_def.mpr (by have := Fin.lt_def.mp hj; omega)))
    have hg_prev : tracePairAbsorbing G init seg g.castSucc = tracePair G init seg g.castSucc :=
      tracePairAbsorbing_eq_tracePair_up_to G hinit seg g.val (Nat.le_of_lt g.isLt)
        (fun i hi => hmin i hi)
    have hg_ne : (tracePair G init seg g.castSucc).1 ≠ (tracePair G init seg g.castSucc).2 := by
      cases hv : g.val with
      | zero =>
        have h0 : g.castSucc = 0 := Fin.ext hv
        rw [h0]
        exact hinit
      | succ m =>
        have hlt : (⟨m, by omega⟩ : Fin k) < g := by simp [Fin.lt_def, hv]
        have hcs : g.castSucc = (⟨m, by omega⟩ : Fin k).succ := Fin.ext (by simp [hv])
        rw [hcs]
        exact hmin ⟨m, by omega⟩ hlt
    have hg_eq : tracePairAbsorbing G init seg g.succ = tracePair G init seg g.succ := by
      rw [tracePairAbsorbing_succ, tracePair_succ, hg_prev, stepPairAbsorbing_of_ne _ hg_ne]
    exact ⟨by rw [hg_eq]; exact hgEq, fun j hj => by rw [hlt_eq j hj]; exact hmin j hj⟩

theorem coalescedWithinAbsorbing_eq_coalescedWithin {V : Type*} [DecidableEq V] {k : ℕ}
    (G : GenPedigree V k) {init : (V × Bool) × (V × Bool)} (hinit : init.1 ≠ init.2)
    (seg : Fin k → Bool × Bool) :
    coalescedWithinAbsorbing G init seg = coalescedWithin G init seg := by
  have h1 := pathFirstCoalTime_isSome_eq (tracePairAbsorbing G init seg)
  have h2 := pathFirstCoalTime_isSome_eq (tracePair G init seg)
  rw [pathFirstCoalTime_tracePairAbsorbing G hinit seg] at h1
  exact h1.symm.trans h2

def runPairPathAbsorbing {V : Type*} [DecidableEq V] {T : ℕ} (G : GenPedigree V T)
    (uv : V × V) (sp : SegPath T) : PairPath V T :=
  tracePairAbsorbing G ((uv.1, sp.1.1), (uv.2, sp.1.2)) sp.2

theorem absorbPairPath_runPairPath {V : Type*} [DecidableEq V] {T : ℕ} (G : GenPedigree V T)
    (uv : V × V) (sp : SegPath T) :
    absorbPairPath (runPairPath G uv sp) = runPairPathAbsorbing G uv sp :=
  absorbPairPath_tracePair G ((uv.1, sp.1.1), (uv.2, sp.1.2)) sp.2

noncomputable def quenchedCoalLawFromAbsorbing {V : Type*} [DecidableEq V] {k : ℕ}
    (G : GenPedigree V k) (init : (V × Bool) × (V × Bool)) : Law Bool :=
  pushforwardFinLaw (segLaw k) (coalescedWithinAbsorbing G init)

noncomputable def quenchedCoalLawAbsorbing {V : Type*} [DecidableEq V] {k : ℕ}
    (G : GenPedigree V k) (u₀ v₀ : V) : Law Bool :=
  mixFinLaw (uniformFinLaw (Bool × Bool)) fun st =>
    quenchedCoalLawFromAbsorbing G ((u₀, st.1), (v₀, st.2))

noncomputable def annealedCoalLawAbsorbing {V : Type*} [Fintype V] [DecidableEq V]
    (parentLaw : Law (V × V)) (k : ℕ) (u₀ v₀ : V) : Law Bool :=
  mixFinLaw (randomPedigreeLaw parentLaw k) fun G => quenchedCoalLawAbsorbing G u₀ v₀

noncomputable def quenchedPathLawAbsorbing {V : Type*} [Fintype V] [DecidableEq V] {T : ℕ}
    (G : GenPedigree V T) (uv : V × V) : Law (PairPath V T) :=
  pushforwardFinLaw (segPathLaw T) (runPairPathAbsorbing G uv)

noncomputable def annealedPathLawAbsorbing {V : Type*} [Fintype V] [DecidableEq V]
    (parentLaw : Law (V × V)) (T : ℕ) (uv : V × V) : Law (PairPath V T) :=
  mixFinLaw (randomPedigreeLaw parentLaw T) fun G => quenchedPathLawAbsorbing G uv

noncomputable def pedigreeMultiLocusPathLawAbsorbing {V : Type*} [Fintype V] [DecidableEq V]
    (parentLaw : Law (V × V)) (T L : ℕ) (starts : Fin L → V × V) :
    Law (Fin L → PairPath V T) :=
  mixFinLaw (randomPedigreeLaw parentLaw T) fun G =>
    piFinLaw fun i : Fin L => quenchedPathLawAbsorbing G (starts i)

noncomputable def indepMultiLocusPathLawAbsorbing {V : Type*} [Fintype V] [DecidableEq V]
    (parentLaw : Law (V × V)) (T L : ℕ) (starts : Fin L → V × V) :
    Law (Fin L → PairPath V T) :=
  piFinLaw fun i : Fin L => annealedPathLawAbsorbing parentLaw T (starts i)

theorem coalescedWithin_absorbing_eq {V : Type*} [Fintype V] [DecidableEq V]
    (parentLaw : Law (V × V)) (k : ℕ) {u₀ v₀ : V} (huv : u₀ ≠ v₀) :
    (∀ G : GenPedigree V k, quenchedCoalLawAbsorbing G u₀ v₀ = quenchedCoalLaw G u₀ v₀) ∧
    annealedCoalLawAbsorbing parentLaw k u₀ v₀ = annealedCoalLaw parentLaw k u₀ v₀ ∧
    (∀ G : GenPedigree V k,
      pushforwardFinLaw (quenchedPathLawAbsorbing G (u₀, v₀)) pathFirstCoalTime =
        pushforwardFinLaw (quenchedPathLaw G (u₀, v₀)) pathFirstCoalTime) := by
  have hne : ∀ st : Bool × Bool, ((u₀, st.1) : V × Bool) ≠ (v₀, st.2) := fun st h =>
    huv (congrArg Prod.fst h)
  have hq : ∀ G : GenPedigree V k, quenchedCoalLawAbsorbing G u₀ v₀ = quenchedCoalLaw G u₀ v₀ := by
    intro G
    refine law_ext fun b => ?_
    unfold quenchedCoalLawAbsorbing quenchedCoalLaw mixFinLaw
      quenchedCoalLawFromAbsorbing quenchedCoalLawFrom pushforwardFinLaw
    dsimp only
    refine Finset.sum_congr rfl fun st _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun seg _ => ?_
    rw [coalescedWithinAbsorbing_eq_coalescedWithin G (hne st) seg]
  refine ⟨hq, ?_, ?_⟩
  · refine law_ext fun b => ?_
    unfold annealedCoalLawAbsorbing annealedCoalLaw mixFinLaw
    dsimp only
    refine Finset.sum_congr rfl fun G _ => ?_
    rw [hq G]
  · intro G
    rw [quenchedPathLawAbsorbing, quenchedPathLaw, pushforwardFinLaw_comp, pushforwardFinLaw_comp]
    congr 1
    funext sp
    exact pathFirstCoalTime_tracePairAbsorbing G (hne sp.1) sp.2

theorem unconditional_L_locus_absorbing_path_tv_upper {V : Type*} [Fintype V] [DecidableEq V]
    (parentLaw : Law (V × V)) {N_min : ℝ} (hN_min : 0 < N_min)
    (hmarg : ∀ b w, parentSlotMarginal parentLaw b w ≤ 1 / N_min)
    (T L : ℕ) (starts : Fin L → V × V) (hdisj : PairwiseDisjointStarts starts) :
    totalVariation
        (pedigreeMultiLocusPathLawAbsorbing parentLaw T L starts)
        (indepMultiLocusPathLawAbsorbing parentLaw T L starts) ≤
      2 * (L : ℝ) * ((L : ℝ) - 1) * (T : ℝ) / N_min := by
  have hq : ∀ (G : GenPedigree V T) (uv : V × V),
      quenchedPathLawAbsorbing G uv = pushforwardFinLaw (quenchedPathLaw G uv) absorbPairPath := by
    intro G uv
    rw [quenchedPathLawAbsorbing, quenchedPathLaw, pushforwardFinLaw_comp]
    congr 1
    funext sp
    exact (absorbPairPath_runPairPath G uv sp).symm
  have hped : pedigreeMultiLocusPathLawAbsorbing parentLaw T L starts =
      pushforwardFinLaw (pedigreeMultiLocusPathLaw parentLaw T L starts)
        (fun paths i => absorbPairPath (paths i)) := by
    rw [pedigreeMultiLocusPathLaw, pushforwardFinLaw_mixFinLaw]
    unfold pedigreeMultiLocusPathLawAbsorbing
    congr 1
    funext G
    rw [pushforwardFinLaw_piFinLaw]
    congr 1
    funext i
    exact hq G (starts i)
  have hind : indepMultiLocusPathLawAbsorbing parentLaw T L starts =
      pushforwardFinLaw (indepMultiLocusPathLaw parentLaw T L starts)
        (fun paths i => absorbPairPath (paths i)) := by
    rw [indepMultiLocusPathLaw, pushforwardFinLaw_piFinLaw]
    unfold indepMultiLocusPathLawAbsorbing
    congr 1
    funext i
    rw [annealedPathLaw, pushforwardFinLaw_mixFinLaw]
    unfold annealedPathLawAbsorbing
    congr 1
    funext G
    exact hq G (starts i)
  rw [hped, hind]
  exact (totalVariation_pushforwardFinLaw_le _ _ _).trans
    (unconditional_L_locus_path_tv_upper parentLaw hN_min hmarg T L starts hdisj)

private theorem pair_eq_prob_piFinLaw {ι X V : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype X] [Fintype V] (P : Law X) (f : X → V)
    {i j : ι} (hij : i ≠ j) :
    probability (piFinLaw fun _ : ι => P) (fun x => f (x i) = f (x j)) =
      ∑ w : V, (probability P (fun a => f a = w)) ^ 2 := by
  classical
  rw [probability_eq_rejection_dec]
  have hind : (fun x : ι → X => if f (x i) = f (x j) then (1 : ℝ) else 0) =
      fun x => ∑ w : V, (if f (x i) = w then (1 : ℝ) else 0) *
        (if f (x j) = w then (1 : ℝ) else 0) := by
    funext x
    by_cases h : f (x i) = f (x j)
    · rw [ite_eq_left h, Finset.sum_eq_single (f (x i))]
      · simp [h]
      · intro w _ hw
        simp [Ne.symm hw]
      · intro hmem
        exact (hmem (Finset.mem_univ _)).elim
    · rw [ite_eq_right h]
      symm
      refine Finset.sum_eq_zero fun w _ => ?_
      by_cases hw : f (x i) = w
      · have hne : f (x j) ≠ w := fun h2 => h (hw.trans h2.symm)
        simp [hw, hne]
      · simp [hw]
  rw [hind]
  unfold rejection
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  have h2 := piFinLaw_expectation_two_coords P i j hij
    (fun a => if f a = w then (1 : ℝ) else 0)
    (fun a => if f a = w then (1 : ℝ) else 0)
  have hp : rejection P (fun a => if f a = w then (1 : ℝ) else 0) =
      probability P (fun a => f a = w) := (probability_eq_rejection_dec P _).symm
  rw [hp, ← sq] at h2
  exact h2

private theorem quenchedPathLaw_gen1_prob {V : Type*} [Fintype V] [DecidableEq V]
    {T : ℕ} (hT : 1 ≤ T) (G : GenPedigree V T) (u₀ v₀ w : V) :
    probability (quenchedPathLaw G (u₀, v₀))
        (fun p => (p ⟨1, by omega⟩).1.1 = w) =
      (1 / 2 : ℝ) * (if parentSlot (G ⟨0, hT⟩ u₀) false = w then 1 else 0) +
      (1 / 2 : ℝ) * (if parentSlot (G ⟨0, hT⟩ u₀) true = w then 1 else 0) := by
  rw [probability_eq_rejection_dec, quenchedPathLaw, rejection_pushforwardFinLaw]
  have hgen1 : ∀ sp : SegPath T,
      (runPairPath G (u₀, v₀) sp ⟨1, by omega⟩).1.1 = parentSlot (G ⟨0, hT⟩ u₀) sp.1.1 := by
    intro sp
    have hg1 : (⟨1, by omega⟩ : Fin (T + 1)) = (⟨0, hT⟩ : Fin T).succ := rfl
    rw [hg1]
    unfold runPairPath
    rw [tracePair_succ]
    have hcs0 : (⟨0, hT⟩ : Fin T).castSucc = 0 := rfl
    rw [hcs0, tracePair_zero]
    rfl
  simp_rw [hgen1]
  unfold rejection segPathLaw prodFinLaw uniformFinLaw
  dsimp only
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  have h4 : (1 / (Fintype.card (Bool × Bool) : ℝ)) = (1 / 4 : ℝ) := by norm_num
  simp_rw [h4]
  have hinner : ∀ s : Bool,
      (∑ seg : Fin T → Bool × Bool,
        (1 / 4 : ℝ) * (segLaw T).mass seg *
          if parentSlot (G ⟨0, hT⟩ u₀) s = w then (1 : ℝ) else 0) =
        (1 / 4 : ℝ) * if parentSlot (G ⟨0, hT⟩ u₀) s = w then (1 : ℝ) else 0 := by
    intro s
    have hfact : ∀ seg : Fin T → Bool × Bool,
        (1 / 4 : ℝ) * (segLaw T).mass seg *
          (if parentSlot (G ⟨0, hT⟩ u₀) s = w then (1 : ℝ) else 0) =
        (segLaw T).mass seg *
          ((1 / 4 : ℝ) * if parentSlot (G ⟨0, hT⟩ u₀) s = w then (1 : ℝ) else 0) := by
      intro seg; ring
    simp_rw [hfact, ← Finset.sum_mul, (segLaw T).total, one_mul]
  have houter : ∀ s : Bool,
      (∑ _t : Bool, ∑ seg : Fin T → Bool × Bool,
        (1 / 4 : ℝ) * (segLaw T).mass seg *
          if parentSlot (G ⟨0, hT⟩ u₀) s = w then (1 : ℝ) else 0) =
        (1 / 2 : ℝ) * if parentSlot (G ⟨0, hT⟩ u₀) s = w then (1 : ℝ) else 0 := by
    intro s
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul, Nat.cast_ofNat,
      hinner s]
    ring
  simp_rw [houter, Fintype.sum_bool]
  ring

private theorem same_pair_gen1_proj_tv_lower {V : Type*} [Fintype V] [DecidableEq V]
    (parentLaw : Law (V × V)) {N_min : ℝ}
    (hmarg : ∀ b w, parentSlotMarginal parentLaw b w ≤ 1 / N_min)
    {T L : ℕ} (hT : 1 ≤ T) (hL : 2 ≤ L) (u₀ v₀ : V) :
    let g1 : Fin (T + 1) := ⟨1, by omega⟩
    let proj : (Fin L → PairPath V T) → (Fin L → V) := fun paths i => (paths i g1).1.1
    (1 / 2 : ℝ) - 1 / N_min ≤
      totalVariation
        (pushforwardFinLaw (pedigreeMultiLocusPathLaw parentLaw T L (fun _ => (u₀, v₀))) proj)
        (pushforwardFinLaw (indepMultiLocusPathLaw parentLaw T L (fun _ => (u₀, v₀))) proj) := by
  classical
  intro g1 proj
  let i0 : Fin L := ⟨0, by omega⟩
  let i1 : Fin L := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := fun h => by
    have := congrArg Fin.val h
    simp [i0, i1] at this
  let E : (Fin L → PairPath V T) → Prop := fun paths => (paths i0 g1).1.1 = (paths i1 g1).1.1
  let E' : (Fin L → V) → Prop := fun vs => vs i0 = vs i1
  have hprob_eq : ∀ P : Law (Fin L → PairPath V T),
      probability (pushforwardFinLaw P proj) E' = probability P E := by
    intro P
    rw [probability_eq_rejection_dec, rejection_pushforwardFinLaw, probability_eq_rejection_dec]
  have hdiff :
      probability (pushforwardFinLaw
        (pedigreeMultiLocusPathLaw parentLaw T L (fun _ => (u₀, v₀))) proj) E' -
      probability (pushforwardFinLaw
        (indepMultiLocusPathLaw parentLaw T L (fun _ => (u₀, v₀))) proj) E' ≤
      totalVariation
        (pushforwardFinLaw (pedigreeMultiLocusPathLaw parentLaw T L (fun _ => (u₀, v₀))) proj)
        (pushforwardFinLaw (indepMultiLocusPathLaw parentLaw T L (fun _ => (u₀, v₀))) proj) := by
    rw [probability_eq_rejection_dec, probability_eq_rejection_dec]
    have hφ : ∀ vs : Fin L → V,
        0 ≤ (if E' vs then (1 : ℝ) else 0) ∧ (if E' vs then (1 : ℝ) else 0) ≤ 1 := by
      intro vs; split_ifs <;> norm_num
    exact (le_abs_self _).trans (rejection_difference_le _ _ _ hφ)
  rw [hprob_eq, hprob_eq] at hdiff
  have hped_ge : (1 / 2 : ℝ) ≤
      probability (pedigreeMultiLocusPathLaw parentLaw T L (fun _ => (u₀, v₀))) E := by
    rw [pedigreeMultiLocusPathLaw, probability_mixFinLaw]
    have hG_ge : ∀ G : GenPedigree V T,
        (1 / 2 : ℝ) ≤ probability (piFinLaw fun _ : Fin L => quenchedPathLaw G (u₀, v₀)) E := by
      intro G
      have hsq := pair_eq_prob_piFinLaw (quenchedPathLaw G (u₀, v₀))
        (fun p : PairPath V T => (p g1).1.1) hi01
      change (1 / 2 : ℝ) ≤ probability (piFinLaw fun _ : Fin L => quenchedPathLaw G (u₀, v₀))
        (fun paths => (paths i0 g1).1.1 = (paths i1 g1).1.1)
      rw [hsq]
      let w0 := parentSlot (G ⟨0, hT⟩ u₀) false
      let w1 := parentSlot (G ⟨0, hT⟩ u₀) true
      by_cases hw : w0 = w1
      · have hterm := Finset.single_le_sum
          (f := fun w : V => (probability (quenchedPathLaw G (u₀, v₀))
            (fun p => (p g1).1.1 = w)) ^ 2)
          (fun w _ => sq_nonneg _) (Finset.mem_univ w0)
        have hp0 : probability (quenchedPathLaw G (u₀, v₀)) (fun p => (p g1).1.1 = w0) = 1 := by
          rw [quenchedPathLaw_gen1_prob hT G u₀ v₀ w0]
          dsimp only [w0, w1] at hw ⊢
          rw [← hw]
          norm_num
        rw [hp0] at hterm
        linarith
      · have hpair : ({w0, w1} : Finset V) ⊆ Finset.univ := Finset.subset_univ _
        have hsum_ge := Finset.sum_le_sum_of_subset_of_nonneg hpair
          (f := fun w : V => (probability (quenchedPathLaw G (u₀, v₀))
            (fun p => (p g1).1.1 = w)) ^ 2)
          (fun w _ _ => sq_nonneg _)
        rw [Finset.sum_pair hw] at hsum_ge
        have hp0 : probability (quenchedPathLaw G (u₀, v₀))
            (fun p => (p g1).1.1 = w0) = 1 / 2 := by
          rw [quenchedPathLaw_gen1_prob hT G u₀ v₀ w0]
          have hne : w1 ≠ w0 := Ne.symm hw
          simp [w0, w1, hne]
        have hp1 : probability (quenchedPathLaw G (u₀, v₀))
            (fun p => (p g1).1.1 = w1) = 1 / 2 := by
          rw [quenchedPathLaw_gen1_prob hT G u₀ v₀ w1]
          simp [w0, w1, hw]
        rw [hp0, hp1] at hsum_ge
        linarith
    calc
      (1 / 2 : ℝ) = (∑ G : GenPedigree V T, (randomPedigreeLaw parentLaw T).mass G) * (1 / 2) :=
        by rw [(randomPedigreeLaw parentLaw T).total, one_mul]
      _ = ∑ G : GenPedigree V T, (randomPedigreeLaw parentLaw T).mass G * (1 / 2) :=
        Finset.sum_mul _ _ _
      _ ≤ ∑ G : GenPedigree V T, (randomPedigreeLaw parentLaw T).mass G *
            probability (piFinLaw fun _ : Fin L => quenchedPathLaw G (u₀, v₀)) E :=
        Finset.sum_le_sum fun G _ =>
          mul_le_mul_of_nonneg_left (hG_ge G) ((randomPedigreeLaw parentLaw T).nonneg G)
  have hind_le :
      probability (indepMultiLocusPathLaw parentLaw T L (fun _ => (u₀, v₀))) E ≤ 1 / N_min := by
    have hsq := pair_eq_prob_piFinLaw (annealedPathLaw parentLaw T (u₀, v₀))
      (fun p : PairPath V T => (p g1).1.1) hi01
    change probability (piFinLaw fun _ : Fin L => annealedPathLaw parentLaw T (u₀, v₀))
      (fun paths => (paths i0 g1).1.1 = (paths i1 g1).1.1) ≤ 1 / N_min
    rw [hsq]
    have hq_le : ∀ w : V,
        probability (annealedPathLaw parentLaw T (u₀, v₀)) (fun p => (p g1).1.1 = w) ≤
          1 / N_min := by
      intro w
      rw [annealedPathLaw, probability_mixFinLaw]
      have hqg : ∀ G : GenPedigree V T,
          probability (quenchedPathLaw G (u₀, v₀)) (fun p => (p g1).1.1 = w) =
            (1 / 2 : ℝ) * (if parentSlot (G ⟨0, hT⟩ u₀) false = w then 1 else 0) +
            (1 / 2 : ℝ) * (if parentSlot (G ⟨0, hT⟩ u₀) true = w then 1 else 0) :=
        fun G => quenchedPathLaw_gen1_prob hT G u₀ v₀ w
      simp_rw [hqg]
      have hsplit : ∀ b : Bool,
          (∑ G : GenPedigree V T, (randomPedigreeLaw parentLaw T).mass G *
            if parentSlot (G ⟨0, hT⟩ u₀) b = w then (1 : ℝ) else 0) =
          parentSlotMarginal parentLaw b w := by
        intro b
        have hcoord := piFinLaw_expectation_coord
          (fun _ : Fin T => oneGenLaw parentLaw) (⟨0, hT⟩ : Fin T)
          (fun G0 => if parentSlot (G0 u₀) b = w then (1 : ℝ) else 0)
        have hinner := piFinLaw_expectation_coord
          (fun _ : V => parentLaw) u₀
          (fun p => if parentSlot p b = w then (1 : ℝ) else 0)
        have hmarg_eq : rejection parentLaw (fun p => if parentSlot p b = w then (1 : ℝ) else 0) =
            parentSlotMarginal parentLaw b w := by
          unfold rejection parentSlotMarginal
          refine Finset.sum_congr rfl fun p _ => by by_cases hp : parentSlot p b = w <;> simp [hp]
        rw [hmarg_eq] at hinner
        have hlaw : piFinLaw (fun _ : Fin T => oneGenLaw parentLaw) =
            randomPedigreeLaw parentLaw T := rfl
        rw [hlaw] at hcoord
        exact hcoord.trans hinner
      have hlin :
          (∑ G : GenPedigree V T, (randomPedigreeLaw parentLaw T).mass G *
            ((1 / 2 : ℝ) * (if parentSlot (G ⟨0, hT⟩ u₀) false = w then 1 else 0) +
             (1 / 2 : ℝ) * (if parentSlot (G ⟨0, hT⟩ u₀) true = w then 1 else 0))) =
          (1 / 2 : ℝ) * parentSlotMarginal parentLaw false w +
          (1 / 2 : ℝ) * parentSlotMarginal parentLaw true w := by
        have hrw : ∀ G : GenPedigree V T,
            (randomPedigreeLaw parentLaw T).mass G *
              ((1 / 2 : ℝ) * (if parentSlot (G ⟨0, hT⟩ u₀) false = w then 1 else 0) +
               (1 / 2 : ℝ) * (if parentSlot (G ⟨0, hT⟩ u₀) true = w then 1 else 0)) =
            (1 / 2 : ℝ) * ((randomPedigreeLaw parentLaw T).mass G *
                if parentSlot (G ⟨0, hT⟩ u₀) false = w then 1 else 0) +
            (1 / 2 : ℝ) * ((randomPedigreeLaw parentLaw T).mass G *
                if parentSlot (G ⟨0, hT⟩ u₀) true = w then 1 else 0) := fun G => by ring
        simp_rw [hrw, Finset.sum_add_distrib, ← Finset.mul_sum, hsplit]
      rw [hlin]
      linarith [hmarg false w, hmarg true w]
    have hq_sum : ∑ w : V,
        probability (annealedPathLaw parentLaw T (u₀, v₀)) (fun p => (p g1).1.1 = w) = 1 := by
      unfold probability
      dsimp only
      rw [Finset.sum_comm]
      refine (Finset.sum_congr rfl fun p _ => ?_).trans
        (annealedPathLaw parentLaw T (u₀, v₀)).total
      rw [Finset.sum_eq_single (p g1).1.1]
      · simp
      · intro w _ hw
        simp [Ne.symm hw]
      · intro hmem
        exact (hmem (Finset.mem_univ _)).elim
    calc
      ∑ w : V, (probability (annealedPathLaw parentLaw T (u₀, v₀))
          (fun p => (p g1).1.1 = w)) ^ 2
          ≤ ∑ w : V, probability (annealedPathLaw parentLaw T (u₀, v₀))
              (fun p => (p g1).1.1 = w) * (1 / N_min) := by
            refine Finset.sum_le_sum fun w _ => ?_
            rw [sq]
            exact mul_le_mul_of_nonneg_left (hq_le w) (probability_nonneg _ _)
      _ = (∑ w : V, probability (annealedPathLaw parentLaw T (u₀, v₀))
            (fun p => (p g1).1.1 = w)) * (1 / N_min) := (Finset.sum_mul _ _ _).symm
      _ = 1 / N_min := by rw [hq_sum, one_mul]
  linarith

theorem same_pair_labeled_path_tv_lower {V : Type*} [Fintype V] [DecidableEq V]
    (parentLaw : Law (V × V)) {N_min : ℝ}
    (hmarg : ∀ b w, parentSlotMarginal parentLaw b w ≤ 1 / N_min)
    {T L : ℕ} (hT : 1 ≤ T) (hL : 2 ≤ L) (u₀ v₀ : V) :
    (1 / 2 : ℝ) - 1 / N_min ≤
      totalVariation
        (pedigreeMultiLocusPathLaw parentLaw T L (fun _ => (u₀, v₀)))
        (indepMultiLocusPathLaw parentLaw T L (fun _ => (u₀, v₀))) :=
  (same_pair_gen1_proj_tv_lower parentLaw hmarg hT hL u₀ v₀).trans
    (totalVariation_pushforwardFinLaw_le _ _ _)

theorem same_pair_absorbing_path_tv_lower {V : Type*} [Fintype V] [DecidableEq V]
    (parentLaw : Law (V × V)) {N_min : ℝ}
    (hmarg : ∀ b w, parentSlotMarginal parentLaw b w ≤ 1 / N_min)
    {T L : ℕ} (hT : 1 ≤ T) (hL : 2 ≤ L) {u₀ v₀ : V} (huv : u₀ ≠ v₀) :
    (1 / 2 : ℝ) - 1 / N_min ≤
      totalVariation
        (pedigreeMultiLocusPathLawAbsorbing parentLaw T L (fun _ => (u₀, v₀)))
        (indepMultiLocusPathLawAbsorbing parentLaw T L (fun _ => (u₀, v₀))) := by
  let g1 : Fin (T + 1) := ⟨1, by omega⟩
  let proj : (Fin L → PairPath V T) → (Fin L → V) := fun paths i => (paths i g1).1.1
  have hgen1_eq : ∀ (G : GenPedigree V T) (sp : SegPath T),
      (runPairPathAbsorbing G (u₀, v₀) sp g1).1.1 = (runPairPath G (u₀, v₀) sp g1).1.1 := by
    intro G sp
    have hg1 : g1 = (⟨0, hT⟩ : Fin T).succ := rfl
    rw [hg1]
    unfold runPairPathAbsorbing runPairPath
    rw [tracePairAbsorbing_succ, tracePair_succ]
    have hcs0 : (⟨0, hT⟩ : Fin T).castSucc = 0 := rfl
    rw [hcs0, tracePairAbsorbing_zero, tracePair_zero]
    have hne : ((u₀, sp.1.1) : V × Bool) ≠ (v₀, sp.1.2) := fun h => huv (congrArg Prod.fst h)
    rw [stepPairAbsorbing_of_ne _ hne]
  have hq_proj : ∀ G : GenPedigree V T,
      pushforwardFinLaw (quenchedPathLawAbsorbing G (u₀, v₀)) (fun p => (p g1).1.1) =
        pushforwardFinLaw (quenchedPathLaw G (u₀, v₀)) (fun p => (p g1).1.1) := by
    intro G
    rw [quenchedPathLawAbsorbing, quenchedPathLaw, pushforwardFinLaw_comp, pushforwardFinLaw_comp]
    congr 1
    funext sp
    exact hgen1_eq G sp
  have hped_proj :
      pushforwardFinLaw (pedigreeMultiLocusPathLawAbsorbing parentLaw T L (fun _ => (u₀, v₀)))
        proj =
      pushforwardFinLaw (pedigreeMultiLocusPathLaw parentLaw T L (fun _ => (u₀, v₀))) proj := by
    rw [pedigreeMultiLocusPathLawAbsorbing, pedigreeMultiLocusPathLaw,
      pushforwardFinLaw_mixFinLaw, pushforwardFinLaw_mixFinLaw]
    congr 1
    funext G
    dsimp only [proj]
    rw [pushforwardFinLaw_piFinLaw (f := fun (_ : Fin L) (p : PairPath V T) => (p g1).1.1),
      pushforwardFinLaw_piFinLaw (f := fun (_ : Fin L) (p : PairPath V T) => (p g1).1.1)]
    congr 1
    funext i
    exact hq_proj G
  have hind_proj :
      pushforwardFinLaw (indepMultiLocusPathLawAbsorbing parentLaw T L (fun _ => (u₀, v₀))) proj =
      pushforwardFinLaw (indepMultiLocusPathLaw parentLaw T L (fun _ => (u₀, v₀))) proj := by
    dsimp only [proj]
    rw [indepMultiLocusPathLawAbsorbing, indepMultiLocusPathLaw,
      pushforwardFinLaw_piFinLaw (f := fun (_ : Fin L) (p : PairPath V T) => (p g1).1.1),
      pushforwardFinLaw_piFinLaw (f := fun (_ : Fin L) (p : PairPath V T) => (p g1).1.1)]
    congr 1
    funext i
    rw [annealedPathLawAbsorbing, annealedPathLaw,
      pushforwardFinLaw_mixFinLaw, pushforwardFinLaw_mixFinLaw]
    congr 1
    funext G
    exact hq_proj G
  have htv_ge : totalVariation
        (pushforwardFinLaw (pedigreeMultiLocusPathLaw parentLaw T L (fun _ => (u₀, v₀))) proj)
        (pushforwardFinLaw (indepMultiLocusPathLaw parentLaw T L (fun _ => (u₀, v₀))) proj) ≤
      totalVariation
        (pedigreeMultiLocusPathLawAbsorbing parentLaw T L (fun _ => (u₀, v₀)))
        (indepMultiLocusPathLawAbsorbing parentLaw T L (fun _ => (u₀, v₀))) := by
    rw [← hped_proj, ← hind_proj]
    exact totalVariation_pushforwardFinLaw_le _ _ proj
  exact (same_pair_gen1_proj_tv_lower parentLaw hmarg hT hL u₀ v₀).trans htv_ge

noncomputable def quenchedHitTimeLaw {V : Type*} [Fintype V] [DecidableEq V] {T : ℕ}
    (G : GenPedigree V T) (u₀ v₀ : V) : Law (Option (Fin T)) :=
  pushforwardFinLaw (quenchedPathLawAbsorbing G (u₀, v₀)) pathFirstCoalTime

noncomputable def annealedHitTimeLaw {V : Type*} [Fintype V] [DecidableEq V]
    (parentLaw : Law (V × V)) (T : ℕ) (u₀ v₀ : V) : Law (Option (Fin T)) :=
  mixFinLaw (randomPedigreeLaw parentLaw T) fun G => quenchedHitTimeLaw G u₀ v₀

noncomputable def pedigreeMultiLocusHitTimeLaw {V : Type*} [Fintype V] [DecidableEq V]
    (parentLaw : Law (V × V)) (T L : ℕ) (u₀ v₀ : V) : Law (Fin L → Option (Fin T)) :=
  mixFinLaw (randomPedigreeLaw parentLaw T) fun G => iid (quenchedHitTimeLaw G u₀ v₀) L

noncomputable def indepMultiLocusHitTimeLaw {V : Type*} [Fintype V] [DecidableEq V]
    (parentLaw : Law (V × V)) (T L : ℕ) (u₀ v₀ : V) : Law (Fin L → Option (Fin T)) :=
  iid (annealedHitTimeLaw parentLaw T u₀ v₀) L

theorem pedigreeMultiLocusHitTimeLaw_eq_pushforward {V : Type*} [Fintype V] [DecidableEq V]
    (parentLaw : Law (V × V)) (T L : ℕ) (u₀ v₀ : V) :
    pedigreeMultiLocusHitTimeLaw parentLaw T L u₀ v₀ =
      pushforwardFinLaw (pedigreeMultiLocusPathLawAbsorbing parentLaw T L (fun _ => (u₀, v₀)))
        (fun paths i => pathFirstCoalTime (paths i)) ∧
    indepMultiLocusHitTimeLaw parentLaw T L u₀ v₀ =
      pushforwardFinLaw (indepMultiLocusPathLawAbsorbing parentLaw T L (fun _ => (u₀, v₀)))
        (fun paths i => pathFirstCoalTime (paths i)) := by
  constructor
  · rw [pedigreeMultiLocusPathLawAbsorbing, pushforwardFinLaw_mixFinLaw]
    unfold pedigreeMultiLocusHitTimeLaw
    congr 1
    funext G
    rw [pushforwardFinLaw_piFinLaw]
    rfl
  · rw [indepMultiLocusPathLawAbsorbing, pushforwardFinLaw_piFinLaw]
    unfold indepMultiLocusHitTimeLaw annealedHitTimeLaw
    refine law_ext fun ω => ?_
    dsimp only [iid, piFinLaw]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [annealedPathLawAbsorbing, pushforwardFinLaw_mixFinLaw]
    rfl

private theorem quenchedHitTimeLaw_isSome_eq {V : Type*} [Fintype V] [DecidableEq V] {T : ℕ}
    (G : GenPedigree V T) {u₀ v₀ : V} (huv : u₀ ≠ v₀) :
    probability (quenchedHitTimeLaw G u₀ v₀) (fun o => o ≠ none) =
      (quenchedCoalLaw G u₀ v₀).mass true := by
  have hne : ∀ st : Bool × Bool, ((u₀, st.1) : V × Bool) ≠ (v₀, st.2) := fun st h =>
    huv (congrArg Prod.fst h)
  rw [probability_eq_rejection_dec, quenchedHitTimeLaw, quenchedPathLawAbsorbing,
    pushforwardFinLaw_comp, rejection_pushforwardFinLaw]
  have hpt : ∀ sp : SegPath T,
      (if pathFirstCoalTime (runPairPathAbsorbing G (u₀, v₀) sp) ≠ none then (1 : ℝ) else 0) =
        if coalescedWithin G ((u₀, sp.1.1), (v₀, sp.1.2)) sp.2 = true then 1 else 0 := by
    intro sp
    have h1 := pathFirstCoalTime_isSome_eq (runPairPathAbsorbing G (u₀, v₀) sp)
    have h2 : coalescedWithinAbsorbing G ((u₀, sp.1.1), (v₀, sp.1.2)) sp.2 =
        coalescedWithin G ((u₀, sp.1.1), (v₀, sp.1.2)) sp.2 :=
      coalescedWithinAbsorbing_eq_coalescedWithin G (hne sp.1) sp.2
    have hiff : (pathFirstCoalTime (runPairPathAbsorbing G (u₀, v₀) sp) ≠ none) ↔
        (coalescedWithin G ((u₀, sp.1.1), (v₀, sp.1.2)) sp.2 = true) := by
      rw [← Option.isSome_iff_ne_none, h1]
      change decide (∃ g : Fin T,
        (tracePairAbsorbing G ((u₀, sp.1.1), (v₀, sp.1.2)) sp.2 g.succ).1 =
        (tracePairAbsorbing G ((u₀, sp.1.1), (v₀, sp.1.2)) sp.2 g.succ).2) = true ↔ _
      change coalescedWithinAbsorbing G ((u₀, sp.1.1), (v₀, sp.1.2)) sp.2 = true ↔ _
      rw [h2]
    by_cases hc : coalescedWithin G ((u₀, sp.1.1), (v₀, sp.1.2)) sp.2 = true
    · simp [hiff.mpr hc, hc]
    · have hnot : ¬ pathFirstCoalTime (runPairPathAbsorbing G (u₀, v₀) sp) ≠ none := fun h =>
        hc (hiff.mp h)
      simp [hnot, hc]
  simp_rw [hpt]
  unfold rejection segPathLaw prodFinLaw quenchedCoalLaw mixFinLaw
    quenchedCoalLawFrom pushforwardFinLaw
  dsimp only
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun st _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun seg _ => ?_
  split_ifs <;> ring

theorem same_pair_L_locus_hitTime_tv_upper {V : Type*} [Fintype V] [DecidableEq V]
    (parentLaw : Law (V × V)) (T L : ℕ) {u₀ v₀ : V} (huv : u₀ ≠ v₀) :
    totalVariation
        (pedigreeMultiLocusHitTimeLaw parentLaw T L u₀ v₀)
        (indepMultiLocusHitTimeLaw parentLaw T L u₀ v₀) ≤
      2 * (L : ℝ) * (annealedCoalLaw parentLaw T u₀ v₀).mass true := by
  let δ₀ : Law (Fin L → Option (Fin T)) := diracFinLaw (fun _ => none)
  have htri := totalVariation_triangle
    (pedigreeMultiLocusHitTimeLaw parentLaw T L u₀ v₀)
    δ₀
    (indepMultiLocusHitTimeLaw parentLaw T L u₀ v₀)
  have hcomp_eq : ∀ P : Law (Fin L → Option (Fin T)),
      1 - P.mass (fun _ => none) = probability P (fun ω => ∃ i : Fin L, ω i ≠ none) := by
    intro P
    have hnot : (fun ω : Fin L → Option (Fin T) => ¬ (∃ i : Fin L, ω i ≠ none)) =
        fun ω => ω = fun _ => none := by
      funext ω
      apply propext
      constructor
      · intro h
        funext i
        by_contra hne
        exact h ⟨i, hne⟩
      · rintro rfl ⟨i, hi⟩
        exact hi rfl
    have hc := probability_complement P (fun ω => ∃ i : Fin L, ω i ≠ none)
    rw [hnot] at hc
    have hpt : probability P (fun ω => ω = fun _ => none) = P.mass (fun _ => none) := by
      unfold probability
      rw [Finset.sum_eq_single (fun _ : Fin L => (none : Option (Fin T)))]
      · simp
      · intro ω _ hne
        simp [hne]
      · intro hmem
        exact (hmem (Finset.mem_univ _)).elim
    linarith
  have h1 : totalVariation (pedigreeMultiLocusHitTimeLaw parentLaw T L u₀ v₀) δ₀ ≤
      (L : ℝ) * (annealedCoalLaw parentLaw T u₀ v₀).mass true := by
    rw [totalVariation_dirac, hcomp_eq]
    refine (probability_exists_le (pedigreeMultiLocusHitTimeLaw parentLaw T L u₀ v₀)
      (fun i ω => ω i ≠ none)).trans_eq ?_
    have hcoord : ∀ i : Fin L,
        probability (pedigreeMultiLocusHitTimeLaw parentLaw T L u₀ v₀) (fun ω => ω i ≠ none) =
          (annealedCoalLaw parentLaw T u₀ v₀).mass true := by
      intro i
      rw [pedigreeMultiLocusHitTimeLaw, probability_mixFinLaw]
      have hinner : ∀ G : GenPedigree V T,
          probability (iid (quenchedHitTimeLaw G u₀ v₀) L) (fun ω => ω i ≠ none) =
            (quenchedCoalLaw G u₀ v₀).mass true := by
        intro G
        rw [probability_eq_rejection_dec]
        have hc := piFinLaw_expectation_coord
          (fun _ : Fin L => quenchedHitTimeLaw G u₀ v₀) i
          (fun o => if o ≠ none then (1 : ℝ) else 0)
        have hlaw : piFinLaw (fun _ : Fin L => quenchedHitTimeLaw G u₀ v₀) =
            iid (quenchedHitTimeLaw G u₀ v₀) L := rfl
        rw [hlaw] at hc
        rw [hc, ← probability_eq_rejection_dec]
        exact quenchedHitTimeLaw_isSome_eq G huv
      simp_rw [hinner]
      rfl
    simp_rw [hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h2 : totalVariation δ₀ (indepMultiLocusHitTimeLaw parentLaw T L u₀ v₀) ≤
      (L : ℝ) * (annealedCoalLaw parentLaw T u₀ v₀).mass true := by
    rw [totalVariation_comm, totalVariation_dirac, hcomp_eq]
    refine (probability_exists_le (indepMultiLocusHitTimeLaw parentLaw T L u₀ v₀)
      (fun i ω => ω i ≠ none)).trans_eq ?_
    have hcoord : ∀ i : Fin L,
        probability (indepMultiLocusHitTimeLaw parentLaw T L u₀ v₀) (fun ω => ω i ≠ none) =
          (annealedCoalLaw parentLaw T u₀ v₀).mass true := by
      intro i
      rw [probability_eq_rejection_dec]
      have hc := piFinLaw_expectation_coord
        (fun _ : Fin L => annealedHitTimeLaw parentLaw T u₀ v₀) i
        (fun o => if o ≠ none then (1 : ℝ) else 0)
      have hlaw : piFinLaw (fun _ : Fin L => annealedHitTimeLaw parentLaw T u₀ v₀) =
          indepMultiLocusHitTimeLaw parentLaw T L u₀ v₀ := rfl
      rw [hlaw] at hc
      rw [hc, ← probability_eq_rejection_dec, annealedHitTimeLaw, probability_mixFinLaw]
      simp_rw [quenchedHitTimeLaw_isSome_eq _ huv]
      rfl
    simp_rw [hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  linarith

theorem same_pair_L_locus_hitTime_tv_upper_selfing
    (N : ℕ) (hN : 0 < N) (T L : ℕ) {u₀ v₀ : Fin N} (huv : u₀ ≠ v₀) :
    totalVariation
        (pedigreeMultiLocusHitTimeLaw (parentPairLawSelfing N hN) T L u₀ v₀)
        (indepMultiLocusHitTimeLaw (parentPairLawSelfing N hN) T L u₀ v₀) ≤
      (L : ℝ) * (T : ℝ) / (N : ℝ) := by
  refine (same_pair_L_locus_hitTime_tv_upper (parentPairLawSelfing N hN) T L huv).trans ?_
  have hup := annealed_pair_recent_coalescence_upper_selfing N hN T huv
  have hmul := mul_le_mul_of_nonneg_left hup (by positivity : (0 : ℝ) ≤ 2 * (L : ℝ))
  refine hmul.trans_eq ?_
  ring

theorem same_pair_L_locus_hitTime_tv_upper_monoecy
    (N : ℕ) (hN : 2 ≤ N) (T L : ℕ) {u₀ v₀ : Fin N} (huv : u₀ ≠ v₀) :
    totalVariation
        (pedigreeMultiLocusHitTimeLaw (parentPairLawMonoecy N hN) T L u₀ v₀)
        (indepMultiLocusHitTimeLaw (parentPairLawMonoecy N hN) T L u₀ v₀) ≤
      (L : ℝ) * (T : ℝ) / (N : ℝ) := by
  refine (same_pair_L_locus_hitTime_tv_upper (parentPairLawMonoecy N hN) T L huv).trans ?_
  have hup := annealed_pair_recent_coalescence_upper_monoecy N hN T huv
  have hmul := mul_le_mul_of_nonneg_left hup (by positivity : (0 : ℝ) ≤ 2 * (L : ℝ))
  refine hmul.trans_eq ?_
  ring

theorem same_pair_L_locus_hitTime_tv_upper_twoSex
    (Nf Nm : ℕ) (hNf : 0 < Nf) (hNm : 0 < Nm) (T L : ℕ)
    {u₀ v₀ : Fin Nf ⊕ Fin Nm} (huv : u₀ ≠ v₀) :
    totalVariation
        (pedigreeMultiLocusHitTimeLaw (parentPairLawTwoSex Nf Nm hNf hNm) T L u₀ v₀)
        (indepMultiLocusHitTimeLaw (parentPairLawTwoSex Nf Nm hNf hNm) T L u₀ v₀) ≤
      (L : ℝ) * (T : ℝ) / effectiveSize (.twoSex Nf Nm) := by
  refine (same_pair_L_locus_hitTime_tv_upper (parentPairLawTwoSex Nf Nm hNf hNm) T L huv).trans ?_
  have hup := annealed_pair_recent_coalescence_upper_twoSex Nf Nm hNf hNm T huv
  have hmul := mul_le_mul_of_nonneg_left hup (by positivity : (0 : ℝ) ≤ 2 * (L : ℝ))
  refine hmul.trans_eq ?_
  ring

theorem same_pair_L_locus_hitTime_tv_tendsto_zero
    {V : ℕ → Type*} [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)]
    (parentLaw : ∀ n, Law (V n × V n)) (T L : ℕ → ℕ) (N_e : ℕ → ℝ)
    (u₀ v₀ : ∀ n, V n) (huv : ∀ n, u₀ n ≠ v₀ n)
    (hcoal_up : ∀ n,
      (annealedCoalLaw (parentLaw n) (T n) (u₀ n) (v₀ n)).mass true ≤
        (T n : ℝ) / (2 * N_e n))
    (h_ratio : Tendsto (fun n => (L n : ℝ) * (T n : ℝ) / N_e n) atTop (nhds 0)) :
    Tendsto
      (fun n => totalVariation
        (pedigreeMultiLocusHitTimeLaw (parentLaw n) (T n) (L n) (u₀ n) (v₀ n))
        (indepMultiLocusHitTimeLaw (parentLaw n) (T n) (L n) (u₀ n) (v₀ n)))
      atTop (nhds 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_ratio
    (Eventually.of_forall fun n => totalVariation_nonneg _ _)
    (Eventually.of_forall fun n => ?_)
  refine (same_pair_L_locus_hitTime_tv_upper (parentLaw n) (T n) (L n) (huv n)).trans ?_
  have hmul := mul_le_mul_of_nonneg_left (hcoal_up n) (by positivity : (0 : ℝ) ≤ 2 * (L n : ℝ))
  refine hmul.trans_eq ?_
  ring

theorem same_pair_L_locus_coal_tv_upper {V : Type*} [Fintype V] [DecidableEq V]
    (parentLaw : Law (V × V)) (T L : ℕ) {u₀ v₀ : V} (huv : u₀ ≠ v₀) :
    totalVariation
        (pedigreeMultiLocusCoalLaw parentLaw T L u₀ v₀)
        (iid (annealedCoalLaw parentLaw T u₀ v₀) L) ≤
      2 * (L : ℝ) * (annealedCoalLaw parentLaw T u₀ v₀).mass true := by
  have hq : ∀ G : GenPedigree V T,
      pushforwardFinLaw (quenchedHitTimeLaw G u₀ v₀) Option.isSome = quenchedCoalLaw G u₀ v₀ := by
    intro G
    refine law_ext fun b => ?_
    have htrue : (pushforwardFinLaw (quenchedHitTimeLaw G u₀ v₀) Option.isSome).mass true =
        (quenchedCoalLaw G u₀ v₀).mass true := by
      have h1 : (pushforwardFinLaw (quenchedHitTimeLaw G u₀ v₀) Option.isSome).mass true =
          probability (quenchedHitTimeLaw G u₀ v₀) (fun o => o ≠ none) := by
        unfold pushforwardFinLaw probability
        dsimp only
        refine Finset.sum_congr rfl fun o _ => ?_
        cases o <;> simp
      exact h1.trans (quenchedHitTimeLaw_isSome_eq G huv)
    cases b
    · have ht1 := (pushforwardFinLaw (quenchedHitTimeLaw G u₀ v₀) Option.isSome).total
      have ht2 := (quenchedCoalLaw G u₀ v₀).total
      simp only [Fintype.sum_bool] at ht1 ht2
      linarith
    · exact htrue
  have hped : pedigreeMultiLocusCoalLaw parentLaw T L u₀ v₀ =
      pushforwardFinLaw (pedigreeMultiLocusHitTimeLaw parentLaw T L u₀ v₀)
        (fun ω i => (ω i).isSome) := by
    rw [pedigreeMultiLocusHitTimeLaw, pushforwardFinLaw_mixFinLaw]
    unfold pedigreeMultiLocusCoalLaw
    congr 1
    funext G
    have hlaw : iid (quenchedHitTimeLaw G u₀ v₀) L =
        piFinLaw (fun _ : Fin L => quenchedHitTimeLaw G u₀ v₀) := rfl
    rw [hlaw, pushforwardFinLaw_piFinLaw]
    refine law_ext fun ω => ?_
    dsimp only [iid, piFinLaw]
    exact Finset.prod_congr rfl fun i _ => (congrArg (fun P : Law Bool => P.mass (ω i)) (hq G)).symm
  have hind : iid (annealedCoalLaw parentLaw T u₀ v₀) L =
      pushforwardFinLaw (indepMultiLocusHitTimeLaw parentLaw T L u₀ v₀)
        (fun ω i => (ω i).isSome) := by
    have hlaw : indepMultiLocusHitTimeLaw parentLaw T L u₀ v₀ =
        piFinLaw (fun _ : Fin L => annealedHitTimeLaw parentLaw T u₀ v₀) := rfl
    rw [hlaw, pushforwardFinLaw_piFinLaw]
    have ha : pushforwardFinLaw (annealedHitTimeLaw parentLaw T u₀ v₀) Option.isSome =
        annealedCoalLaw parentLaw T u₀ v₀ := by
      rw [annealedHitTimeLaw, pushforwardFinLaw_mixFinLaw]
      unfold annealedCoalLaw
      congr 1
      funext G
      exact hq G
    refine law_ext fun ω => ?_
    dsimp only [iid, piFinLaw]
    exact Finset.prod_congr rfl fun i _ => (congrArg (fun P : Law Bool => P.mass (ω i)) ha).symm
  rw [hped, hind]
  exact (totalVariation_pushforwardFinLaw_le _ _ _).trans
    (same_pair_L_locus_hitTime_tv_upper parentLaw T L huv)

end AbsorbingCoalescenceAndSamePairCoupling

end Rhone.Statistics.InformationLimits
