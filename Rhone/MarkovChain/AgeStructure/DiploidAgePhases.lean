module
public import Rhone.MarkovChain.FinChain
public import Rhone.MarkovChain.HouseOfCards.EffectiveSpectrum

/-! # Ancestral phase rows for a fixed finite diploid life table -/

@[expose] public section

namespace Rhone.MarkovChain.DiploidAgePhases

open Finset Matrix

abbrev Age (L : ℕ) := Fin (L+1)
abbrev Phase (L : ℕ) := Age L × Age L

def ageRow {L : ℕ} (p : Age L → ℝ) (i j : Age L) : ℝ :=
  if i = 0 then p j else if j.val + 1 = i.val then 1 else 0

theorem age_row_sum {L : ℕ} (p : Age L → ℝ) (i : Age L)
    (hp : ∑ j, p j = 1) : ∑ j, ageRow p i j = 1 := by
  by_cases hi : i = 0
  · simp [ageRow, hi, hp]
  · have hpos : 0 < i.val := Nat.pos_of_ne_zero (fun h => hi (Fin.ext h))
    let b : Age L := ⟨i.val-1, by omega⟩
    have hEq (j : Age L) : j.val+1=i.val ↔ j=b := by
      rw [Fin.ext_iff]
      change j.val+1=i.val ↔ j.val=i.val-1
      omega
    simp [ageRow, hi, hEq]

noncomputable def ageChain {L : ℕ} (p : Age L → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) : FinChain (Age L) where
  P := ageRow p
  nonneg i j := by
    unfold ageRow
    split_ifs
    · exact hp j
    · norm_num
    · norm_num
  row_sum i := age_row_sum p i hs

def liveStep {L : ℕ} (p : Age L → ℝ) (x y : Phase L) : ℝ :=
  ageRow p x.1 y.1 * ageRow p x.2 y.2

def collisionEligible {L : ℕ} (x y : Phase L) : Prop :=
  y.1 = y.2 ∧ (x.1 = 0 ∨ x.2 = 0)

instance {L : ℕ} (x y : Phase L) : Decidable (collisionEligible x y) :=
  inferInstanceAs (Decidable (y.1 = y.2 ∧ (x.1 = 0 ∨ x.2 = 0)))

def eligibleStep {L : ℕ} (p : Age L → ℝ) (x y : Phase L) : ℝ :=
  if collisionEligible x y then liveStep p x y else 0

def killedStep {L : ℕ} (p q : Age L → ℝ) (x y : Phase L) : ℝ :=
  liveStep p x y - q y.1 * eligibleStep p x y

def deathProb {L : ℕ} (p q : Age L → ℝ) (x : Phase L) : ℝ :=
  ∑ y, q y.1 * eligibleStep p x y

theorem live_row_sum {L : ℕ} (p : Age L → ℝ) (hs : ∑ j, p j = 1) (x : Phase L) :
    ∑ y, liveStep p x y = 1 := by
  simp [liveStep, Fintype.sum_prod_type, ← mul_sum, age_row_sum p _ hs]

theorem killed_row_nonneg {L : ℕ} (p : Age L → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hs : ∑ j, p j = 1) (q : Age L → ℝ) (hq : ∀ i, q i ≤ 1) (x y : Phase L) :
    0 ≤ killedStep p q x y := by
  have h0 : 0 ≤ liveStep p x y :=
    mul_nonneg ((ageChain p hp hs).nonneg _ _) ((ageChain p hp hs).nonneg _ _)
  unfold killedStep eligibleStep
  split_ifs
  · rw [← one_sub_mul]
    exact mul_nonneg (sub_nonneg.mpr (hq _)) h0
  · simpa using h0

theorem killed_row_sum {L : ℕ} (p : Age L → ℝ) (hs : ∑ j, p j = 1) (q : Age L → ℝ) (x : Phase L) :
    ∑ y, killedStep p q x y = 1 - deathProb p q x := by
  simp [killedStep, deathProb, sum_sub_distrib, live_row_sum p hs]

theorem eligible_nonneg {L : ℕ} (p : Age L → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hs : ∑ j, p j = 1) (x y : Phase L) :
    0 ≤ eligibleStep p x y := by
  unfold eligibleStep
  split_ifs
  · exact mul_nonneg ((ageChain p hp hs).nonneg _ _) ((ageChain p hp hs).nonneg _ _)
  · exact le_rfl

noncomputable def pairChain {L : ℕ} (p : Age L → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hs : ∑ j, p j = 1) (q : Age L → ℝ) (hq : ∀ i, 0 ≤ q i) (hq' : ∀ i, q i ≤ 1) : FinChain (Option (Phase L)) where
  P
    | none, none => 1
    | none, some _ => 0
    | some x, none => deathProb p q x
    | some x, some y => killedStep p q x y
  nonneg := by
    intro i j
    cases i <;> cases j
    · norm_num
    · norm_num
    · exact sum_nonneg fun y _ => mul_nonneg (hq _) (eligible_nonneg p hp hs _ y)
    · exact killed_row_nonneg p hp hs q hq' _ _
  row_sum := by
    intro i
    cases i
    · rw [Fintype.sum_option]
      simp
    · rw [Fintype.sum_option]
      simp only [killed_row_sum p hs]
      ring

noncomputable def diploidCollision {L : ℕ} (N : Age L → ℕ) (j : Age L) : ℝ :=
  1 / (2 * (N j : ℝ))

noncomputable def diploidLifeTable {L : ℕ} (p : Age L → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hs : ∑ j, p j = 1) (N : Age L → ℕ) (hN : ∀ j, 0 < N j) (_hSurvival : Antitone N) :
    FinChain (Option (Phase L)) :=
  pairChain p hp hs (diploidCollision N)
    (fun j => by unfold diploidCollision; positivity)
    (fun j => by
      have h : (1 : ℝ) ≤ N j := by exact_mod_cast hN j
      unfold diploidCollision
      exact (div_le_one (by positivity)).mpr (by linarith))

def generationLength {L : ℕ} (p : Age L → ℝ) : ℝ :=
  ∑ i, p i * ((i.val : ℝ) + 1)

theorem age_drift {L : ℕ} (p : Age L → ℝ) (hs : ∑ j, p j = 1) (i : Age L) :
    (∑ j, ageRow p i j * (j.val : ℝ)) =
      (i.val : ℝ) - 1 + (if i = 0 then generationLength p else 0) := by
  by_cases hi : i = 0
  · simp [ageRow, hi, generationLength, mul_add, sum_add_distrib, hs]
  · have hpos : 0 < i.val := Nat.pos_of_ne_zero (fun h => hi (Fin.ext h))
    let b : Age L := ⟨i.val-1, by omega⟩
    have hEq (j : Age L) : j.val+1=i.val ↔ j=b := by
      rw [Fin.ext_iff]
      change j.val+1=i.val ↔ j.val=i.val-1
      omega
    simp only [ageRow, hi, ite_false, hEq, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
    change ((i.val - 1 : ℕ) : ℝ) = (i.val : ℝ)-1+0
    rw [Nat.cast_sub hpos, Nat.cast_one, add_zero]

def AgeStationary {L : ℕ} (p u : Age L → ℝ) : Prop :=
  ∀ j, ∑ i, u i * ageRow p i j = u j

theorem newborn_stationary_weight {L : ℕ} (p u : Age L → ℝ) (hs : ∑ j, p j = 1)
    (hu : ∑ i, u i = 1) (hπ : AgeStationary p u) :
    u 0 * generationLength p = 1 := by
  have hsum : (∑ i, u i * ∑ j, ageRow p i j * (j.val : ℝ)) = ∑ j, u j * (j.val : ℝ) := by
    simp only [mul_sum, ← mul_assoc]
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    rw [← sum_mul, hπ j]
  simp only [age_drift p hs, mul_add, mul_sub, sum_add_distrib, sum_sub_distrib, mul_one] at hsum
  have ht : (∑ i, u i * if i = 0 then generationLength p else 0) = u 0 * generationLength p := by
    simp [mul_ite]
  rw [ht, hu] at hsum
  linarith

def survivorMass {L : ℕ} (p u : Age L → ℝ) (j : Age L) : ℝ :=
  ∑ i, if i = 0 then 0 else u i * ageRow p i j

theorem stationary_eligible_target {L : ℕ} (p u : Age L → ℝ) (hu : AgeStationary p u)
    (j : Age L) :
    (∑ x : Phase L, (u x.1 * u x.2) * eligibleStep p x (j,j)) =
      (u j)^2 - (survivorMass p u j)^2 := by
  let f : Age L → ℝ := fun i => u i * ageRow p i j
  let g : Age L → ℝ := fun i => if i = 0 then 0 else f i
  have hterm (x : Phase L) :
      (u x.1 * u x.2) * eligibleStep p x (j,j) =
        f x.1 * f x.2 - g x.1 * g x.2 := by
    unfold f g eligibleStep collisionEligible liveStep
    by_cases h1 : x.1 = 0 <;> by_cases h2 : x.2 = 0 <;> simp [h1,h2] <;> ring
  simp_rw [hterm, sum_sub_distrib, Fintype.sum_prod_type, ← mul_sum, ← sum_mul]
  change (∑ i, f i) * (∑ i, f i) - (∑ i, g i) * (∑ i, g i) = _
  have hf : ∑ i, f i = u j := hu j
  rw [hf]
  change u j * u j - survivorMass p u j * survivorMass p u j = _
  ring

theorem stationary_weighted_killing {L : ℕ} (p u q : Age L → ℝ) (hu : AgeStationary p u) :
    (∑ x : Phase L, (u x.1 * u x.2) * deathProb p q x) =
      ∑ j, q j * ((u j)^2 - (survivorMass p u j)^2) := by
  unfold deathProb
  simp only [mul_sum]
  rw [sum_comm]
  simp_rw [show ∀ y x : Phase L, (u x.1 * u x.2) * (q y.1 * eligibleStep p x y) =
    q y.1 * ((u x.1 * u x.2) * eligibleStep p x y) from fun y x => by ring, ← mul_sum]
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro j hj
  rw [← stationary_eligible_target p u hu j]
  apply sum_eq_single j
  · intro k hk hne
    simp [eligibleStep, collisionEligible, Ne.symm hne]
  · simp

theorem survivorMass_castSucc {L : ℕ} (p u : Age L → ℝ) (j : Fin L) :
    survivorMass p u j.castSucc = u j.succ := by
  have hterm (i : Age L) :
      (if i = 0 then 0 else u i * ageRow p i j.castSucc) =
        if i = j.succ then u i else 0 := by
    have he : j.castSucc.val+1=i.val ↔ i=j.succ := by
      rw [Fin.ext_iff]
      simp [eq_comm]
    by_cases hi : i = 0
    · subst i
      simp [Ne.symm (Fin.succ_ne_zero j)]
    · unfold ageRow
      simp only [hi, ite_false, he]
      split_ifs <;> simp
  unfold survivorMass
  rw [sum_congr rfl (fun i _ => hterm i)]
  simp

theorem survivorMass_last {L : ℕ} (p u : Age L → ℝ) :
    survivorMass p u (Fin.last L) = 0 := by
  unfold survivorMass
  apply sum_eq_zero
  intro i _
  have hn : L+1 ≠ i.val := by have hi := i.isLt; omega
  by_cases hi : i = 0
  · simp [hi]
  · simp [ageRow,hi,hn]

theorem stationary_equal_census_killing {L : ℕ} (p u : Age L → ℝ) (q : ℝ)
    (hu : AgeStationary p u) :
    (∑ x : Phase L, (u x.1 * u x.2) * deathProb p (fun _ => q) x) = q * (u 0)^2 := by
  rw [stationary_weighted_killing p u _ hu]
  simp only [← mul_sum, sum_sub_distrib]
  congr 1
  rw [Fin.sum_univ_castSucc (f := fun j => (survivorMass p u j)^2)]
  simp only [survivorMass_castSucc, survivorMass_last, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero]
  rw [Fin.sum_univ_succ (f := fun j => (u j)^2)]
  ring

theorem deathProb_scale {L : ℕ} (p q : Age L → ℝ) (s : ℝ) (x : Phase L) :
    deathProb p (fun j => s*q j) x = s * deathProb p q x := by
  simp [deathProb, mul_sum, mul_assoc]

theorem eigenlaw_kill_rate {L : ℕ} (p q : Age L → ℝ) (s r : ℝ) (v : Phase L → ℝ)
    (hs : ∑ j, p j = 1) (hv : ∑ x, v x = 1)
    (he : ∀ y, ∑ x, v x * killedStep p (fun j => s*q j) x y = r * v y) :
    1-r = s * ∑ x, v x * deathProb p q x := by
  have h := congrArg (fun f : Phase L → ℝ => ∑ x, f x) (funext he)
  simp only [← mul_sum, hv, mul_one] at h
  have hleft : (∑ y : Phase L, ∑ x, v x * killedStep p (fun j => s*q j) x y) =
      ∑ x, v x * (1 - s * deathProb p q x) := by
    rw [sum_comm]
    simp_rw [← mul_sum, killed_row_sum p hs, deathProb_scale]
  rw [hleft] at h
  have hline : (∑ x, v x * (1 - s * deathProb p q x)) =
      1-s*∑ x, v x * deathProb p q x := by
    simp_rw [mul_sub, mul_one, sum_sub_distrib, hv, mul_left_comm _ s, ← mul_sum]
  rw [hline] at h
  linarith

def ageMinus {L : ℕ} (i : Age L) (n : ℕ) : Age L :=
  ⟨i.val-n, lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩

theorem ageMinus_succ {L : ℕ} (i : Age L) (n : ℕ) :
    ageMinus (ageMinus i 1) n = ageMinus i (n+1) := by
  apply Fin.ext
  change i.val-1-n = i.val-(n+1)
  omega

def phaseMinus {L : ℕ} (x : Phase L) (n : ℕ) : Phase L :=
  (ageMinus x.1 n, ageMinus x.2 n)

theorem ageRow_down_pos {L : ℕ} (p : Age L → ℝ) (hp : 0 < p 0) (i : Age L) :
    0 < ageRow p i (ageMinus i 1) := by
  by_cases hi : i = 0
  · subst i
    simpa [ageRow, ageMinus] using hp
  · have hn : 0 < i.val := Nat.pos_of_ne_zero (fun h => hi (Fin.ext h))
    have hcount : (ageMinus i 1).val + 1 = i.val := by
      change i.val-1+1=i.val
      omega
    simp [ageRow, hi, hcount]

theorem killed_pos_of_live_pos {L : ℕ} (p q : Age L → ℝ) (hq : ∀ j, q j < 1)
    (x y : Phase L) (h : 0 < liveStep p x y) : 0 < killedStep p q x y := by
  unfold killedStep eligibleStep
  split_ifs
  · rw [← one_sub_mul]
    exact mul_pos (sub_pos.mpr (hq _)) h
  · simpa using h

theorem phase_positive_power {L : ℕ} (p q : Age L → ℝ) (hp : ∀ i, 0 < p i)
    (hs : ∑ j, p j = 1) (hq : ∀ j, q j < 1) (x y : Phase L) :
    let K : Matrix (Phase L) (Phase L) ℝ := fun x y => killedStep p q x y
    0 < (K^(L+1)) x y := by
  let K : Matrix (Phase L) (Phase L) ℝ := killedStep p q
  have hn : ∀ i j, 0 ≤ K i j := fun i j =>
    killed_row_nonneg p (fun _ => (hp _).le) hs q (fun _ => (hq _).le) i j
  have hdown (i : Phase L) : 0 < K i (phaseMinus i 1) :=
    killed_pos_of_live_pos p q hq _ _ (mul_pos (ageRow_down_pos p (hp 0) _)
      (ageRow_down_pos p (hp 0) _))
  have hpath (n : ℕ) (i : Phase L) : 0 < (K^n) i (phaseMinus i n) := by
    induction n generalizing i with
    | zero =>
        have he : phaseMinus i 0 = i := by
          ext <;> simp [phaseMinus, ageMinus]
        simp [he]
    | succ n ih =>
        rw [pow_succ', Matrix.mul_apply]
        apply sum_pos' (fun z _ => mul_nonneg (hn _ _) (Matrix.pow_apply_nonneg hn n z _))
        refine ⟨phaseMinus i 1, mem_univ _, mul_pos (hdown i) ?_⟩
        have he : phaseMinus (phaseMinus i 1) n = phaseMinus i (n+1) := by
          simp [phaseMinus, ageMinus_succ]
        rw [← he]
        exact ih _
  have hzero : phaseMinus x L = (0,0) := by
    apply Prod.ext
    · apply Fin.ext
      have hx := x.1.isLt
      change x.1.val-L=0
      omega
    · apply Fin.ext
      have hx := x.2.isLt
      change x.2.val-L=0
      omega
  change 0 < (K^(L+1)) x y
  rw [pow_succ, Matrix.mul_apply]
  apply sum_pos' (fun z _ => mul_nonneg (Matrix.pow_apply_nonneg hn L x z) (hn z _))
  refine ⟨(0,0), mem_univ _, mul_pos (hzero ▸ hpath L x) ?_⟩
  apply killed_pos_of_live_pos p q hq _ _
  simpa [liveStep, ageRow] using mul_pos (hp y.1) (hp y.2)

end Rhone.MarkovChain.DiploidAgePhases
