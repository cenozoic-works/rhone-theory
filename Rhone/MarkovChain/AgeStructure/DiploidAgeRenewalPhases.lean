module
public import Rhone.MarkovChain.AgeStructure.DiploidAgePhases
public import Mathlib.NumberTheory.FrobeniusNumber

/-! # The ancestry period is the gcd of reproductive ages -/

@[expose] public section

namespace Rhone.MarkovChain.DiploidAgePhases

open Finset Matrix

def reproductiveLengths {L : ℕ} (p : Age L → ℝ) : Set ℕ :=
  {n | ∃ i : Age L, 0 < p i ∧ n = i.val+1}

private theorem pow_entry_concat {S : Type*} [Fintype S] [DecidableEq S]
    (A : Matrix S S ℝ) (hA : ∀ i j, 0 ≤ A i j) (n m : ℕ) (x y z : S)
    (hxy : 0 < (A^n) x y) (hyz : 0 < (A^m) y z) :
    0 < (A^(n+m)) x z := by
  rw [pow_add, Matrix.mul_apply]
  exact sum_pos' (fun i _ => mul_nonneg (Matrix.pow_apply_nonneg hA n _ _)
    (Matrix.pow_apply_nonneg hA m _ _)) ⟨y, mem_univ _, mul_pos hxy hyz⟩

theorem countdown_power_pos {L : ℕ} (p : Age L → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hs : ∑ i, p i = 1) (n : ℕ) (i : Age L) (hn : n ≤ i.val) :
    0 < ((ageChain p hp hs).P^n) i (ageMinus i n) := by
  let A := (ageChain p hp hs).P
  change 0 < (A^n) i (ageMinus i n)
  have hA : ∀ i j, 0 ≤ A i j := (ageChain p hp hs).nonneg
  induction n generalizing i with
  | zero =>
      have he : ageMinus i 0 = i := Fin.ext (by simp [ageMinus])
      simp [he]
  | succ n ih =>
      have hi : i ≠ 0 := by
        intro he
        subst i
        simp at hn
      have hzero : 0 < i.val := Nat.pos_of_ne_zero (fun h => hi (Fin.ext h))
      have hP : 0 < (A^1) i (ageMinus i 1) := by
        have hk : (ageMinus i 1).val+1=i.val := by
          change i.val-1+1=i.val
          omega
        rw [pow_one]
        change 0 < ageRow p i (ageMinus i 1)
        simp [ageRow, hi, hk]
      have hb : n ≤ (ageMinus i 1).val := by
        change n ≤ i.val-1
        omega
      rw [← ageMinus_succ, show n+1=1+n by omega]
      exact pow_entry_concat A hA 1 n _ _ _ hP (ih _ hb)

theorem reproductive_loop_pos {L : ℕ} (p : Age L → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hs : ∑ i, p i = 1) {n : ℕ} (hn : n ∈ AddSubmonoid.closure (reproductiveLengths p)) :
    0 < ((ageChain p hp hs).P^n) 0 0 := by
  let A := (ageChain p hp hs).P
  change 0 < (A^n) 0 0
  have hA : ∀ i j, 0 ≤ A i j := (ageChain p hp hs).nonneg
  induction hn using AddSubmonoid.closure_induction with
  | mem k hk =>
      obtain ⟨i,hi,rfl⟩ := hk
      have hP : 0 < (A^1) 0 i := by
        rw [pow_one]
        change 0 < ageRow p 0 i
        simpa [ageRow] using hi
      have hD := countdown_power_pos p hp hs i.val i le_rfl
      have hz : ageMinus i i.val = 0 := Fin.ext (by simp [ageMinus])
      rw [hz] at hD
      rw [show i.val+1=1+i.val by omega]
      exact pow_entry_concat A hA 1 i.val _ _ _ hP hD
  | zero => simp
  | add k m hk hm ihk ihm => exact pow_entry_concat A hA k m 0 0 0 ihk ihm

theorem age_positive_power_of_gcd_one {L : ℕ} (p : Age L → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (hLast : 0 < p (Fin.last L)) (hg : Nat.setGcd (reproductiveLengths p) = 1) :
    ∃ n : ℕ, ∀ i j, 0 < ((ageChain p hp hs).P^n) i j := by
  obtain ⟨b,hb⟩ := Nat.exists_mem_closure_of_ge (reproductiveLengths p)
  refine ⟨b+2*L+1,?_⟩
  intro i j
  let A := (ageChain p hp hs).P
  change 0 < (A^(b+2*L+1)) i j
  have hA : ∀ i j, 0 ≤ A i j := (ageChain p hp hs).nonneg
  let slack := b+2*L+1-i.val-(1+(L-j.val))
  have hi := i.isLt
  have hj := j.isLt
  have hslack : b ≤ slack := by dsimp [slack]; omega
  have hloop := reproductive_loop_pos p hp hs (hb slack hslack (by rw [hg]; exact one_dvd _))
  have hI := countdown_power_pos p hp hs i.val i le_rfl
  have hz : ageMinus i i.val = 0 := Fin.ext (by simp [ageMinus])
  rw [hz] at hI
  have hstep : 0 < (A^1) 0 (Fin.last L) := by
    rw [pow_one]
    change 0 < ageRow p 0 (Fin.last L)
    simpa [ageRow] using hLast
  have hj' : L-j.val ≤ (Fin.last L).val := by simp
  have hJ := countdown_power_pos p hp hs (L-j.val) (Fin.last L) hj'
  have hEnd : ageMinus (Fin.last L) (L-j.val) = j := by
    apply Fin.ext
    change L-(L-j.val)=j.val
    omega
  rw [hEnd] at hJ
  have hTo := pow_entry_concat A hA 1 (L-j.val) 0 (Fin.last L) j hstep hJ
  have hFrom := pow_entry_concat A hA i.val slack i 0 0 hI hloop
  have hTot : i.val+slack+(1+(L-j.val))=b+2*L+1 := by dsimp [slack]; omega
  rw [← hTot]
  exact pow_entry_concat A hA _ _ i 0 j hFrom hTo

theorem pair_power_pos_of_age {L : ℕ} (p q : Age L → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hs : ∑ i, p i = 1) (hq : ∀ i, q i < 1) (n : ℕ) (x y : Phase L)
    (h1 : 0 < ((ageChain p hp hs).P^n) x.1 y.1)
    (h2 : 0 < ((ageChain p hp hs).P^n) x.2 y.2) :
    let K : Matrix (Phase L) (Phase L) ℝ := fun x y => killedStep p q x y
    0 < (K^n) x y := by
  let A := (ageChain p hp hs).P
  let K : Matrix (Phase L) (Phase L) ℝ := killedStep p q
  change 0 < (K^n) x y
  have hA : ∀ i j, 0 ≤ A i j := (ageChain p hp hs).nonneg
  have hK : ∀ i j, 0 ≤ K i j := killed_row_nonneg p hp hs q (fun i => (hq i).le)
  induction n generalizing x y with
  | zero =>
      have h1' : x.1 = y.1 := by by_contra he; simp [he] at h1
      have h2' : x.2 = y.2 := by by_contra he; simp [he] at h2
      simp [Prod.ext h1' h2']
  | succ n ih =>
      change 0 < (A^(n+1)) x.1 y.1 at h1
      change 0 < (A^(n+1)) x.2 y.2 at h2
      rw [pow_succ', Matrix.mul_apply] at h1 h2 ⊢
      obtain ⟨a,_,ha⟩ := (sum_pos_iff_of_nonneg (fun i _ =>
        mul_nonneg (hA _ i) (Matrix.pow_apply_nonneg hA n i _))).mp h1
      obtain ⟨b,_,hb⟩ := (sum_pos_iff_of_nonneg (fun i _ =>
        mul_nonneg (hA _ i) (Matrix.pow_apply_nonneg hA n i _))).mp h2
      have hxa := pos_of_mul_pos_left ha (Matrix.pow_apply_nonneg hA n a y.1)
      have hxb := pos_of_mul_pos_left hb (Matrix.pow_apply_nonneg hA n b y.2)
      have hay := pos_of_mul_pos_right ha (hA x.1 a)
      have hby := pos_of_mul_pos_right hb (hA x.2 b)
      have hpos : 0 < K x (a,b) :=
        killed_pos_of_live_pos p q hq _ _ (mul_pos hxa hxb)
      exact sum_pos' (fun i _ => mul_nonneg (hK _ i) (Matrix.pow_apply_nonneg hK n i _))
        ⟨(a,b),mem_univ _,mul_pos hpos (ih (a,b) y hay hby)⟩

theorem phase_positive_power_of_gcd_one {L : ℕ} (p : Age L → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (hLast : 0 < p (Fin.last L)) (hg : Nat.setGcd (reproductiveLengths p) = 1) :
    ∃ n : ℕ, ∀ q : Age L → ℝ, (∀ i, q i < 1) → ∀ x y : Phase L,
      let K : Matrix (Phase L) (Phase L) ℝ := fun x y => killedStep p q x y
      0 < (K^n) x y := by
  obtain ⟨n,hn⟩ := age_positive_power_of_gcd_one p hp hs hLast hg
  exact ⟨n,fun q hq x y => pair_power_pos_of_age p q hp hs hq n x y (hn _ _) (hn _ _)⟩

theorem age_congruence_of_positive {L d : ℕ} (p : Age L → ℝ)
    (hd : ∀ n ∈ reproductiveLengths p, d ∣ n) {i j : Age L}
    (h : 0 < ageRow p i j) : Nat.ModEq d (j.val+1) i.val := by
  by_cases hi : i = 0
  · subst i
    have hp : 0 < p j := by simpa [ageRow] using h
    exact Nat.modEq_zero_iff_dvd.mpr (hd _ ⟨j,hp,rfl⟩)
  · by_cases hJ : j.val+1=i.val
    · exact hJ ▸ Nat.ModEq.refl _
    · simp [ageRow,hi,hJ] at h

theorem age_power_congruence {L d : ℕ} (p : Age L → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hs : ∑ i, p i = 1) (hd : ∀ n ∈ reproductiveLengths p, d ∣ n)
    (n : ℕ) (i j : Age L) (h : 0 < ((ageChain p hp hs).P^n) i j) :
    Nat.ModEq d (j.val+n) i.val := by
  let A := (ageChain p hp hs).P
  have hn : ∀ x y, 0 ≤ A x y := (ageChain p hp hs).nonneg
  induction n generalizing i j with
  | zero =>
    have he : i = j := by by_contra he; simp [he] at h
    subst j
    simpa only [add_zero] using (Nat.ModEq.refl i.val : Nat.ModEq d i.val i.val)
  | succ n ih =>
    change 0 < (A^(n+1)) i j at h
    rw [pow_succ', Matrix.mul_apply] at h
    obtain ⟨k,_,hk⟩ := (sum_pos_iff_of_nonneg (fun x _ =>
      mul_nonneg (hn i x) (Matrix.pow_apply_nonneg hn n x j))).mp h
    have ha := age_congruence_of_positive p hd (pos_of_mul_pos_left hk (Matrix.pow_apply_nonneg hn n k j))
    have hb := ih k j (pos_of_mul_pos_right hk (hn i k))
    simpa [add_assoc] using (hb.add_right 1).trans ha

theorem newborn_return_period {L : ℕ} (p : Age L → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hs : ∑ i, p i = 1) :
    ∃ b : ℕ, ∀ n ≥ b, (0 < ((ageChain p hp hs).P^n) 0 0) ↔
      Nat.setGcd (reproductiveLengths p) ∣ n := by
  obtain ⟨b,hb⟩ := Nat.exists_mem_closure_of_ge (reproductiveLengths p)
  refine ⟨b,fun n hn => ⟨?_,fun hdiv => reproductive_loop_pos p hp hs (hb n hn hdiv)⟩⟩
  intro h
  have hmod := age_power_congruence p hp hs (fun _ hm => Nat.setGcd_dvd_of_mem hm) n 0 0 h
  apply Nat.modEq_zero_iff_dvd.mp
  simpa using hmod

theorem live_preserves_alignment {L d : ℕ} (p : Age L → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (hd : ∀ n ∈ reproductiveLengths p, d ∣ n) {x y : Phase L}
    (h : 0 < liveStep p x y) :
    Nat.ModEq d x.1.val x.2.val ↔ Nat.ModEq d y.1.val y.2.val := by
  have hA := (ageChain p hp hs).nonneg
  have h1 := age_congruence_of_positive p hd (pos_of_mul_pos_left h (hA x.2 y.2))
  have h2 := age_congruence_of_positive p hd (pos_of_mul_pos_right h (hA x.1 y.1))
  exact ⟨fun hx => Nat.ModEq.add_right_cancel' 1 (h1.trans (hx.trans h2.symm)),
    fun hy => h1.symm.trans ((hy.add_right 1).trans h2)⟩

theorem phase_mismatch_death_zero {L d : ℕ} (p q : Age L → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (hd : ∀ n ∈ reproductiveLengths p, d ∣ n) {x : Phase L}
    (hx : ¬Nat.ModEq d x.1.val x.2.val) : deathProb p q x = 0 := by
  unfold deathProb
  apply sum_eq_zero
  intro y _
  unfold eligibleStep
  split_ifs with hy
  · have hdiag : y.1 = y.2 := hy.1
    have hn : 0 ≤ liveStep p x y :=
      mul_nonneg ((ageChain p hp hs).nonneg _ _) ((ageChain p hp hs).nonneg _ _)
    have hzero : liveStep p x y = 0 := by
      apply le_antisymm _ hn
      by_contra! hpos
      have ha : Nat.ModEq d y.1.val y.2.val := by rw [hdiag]
      exact hx ((live_preserves_alignment p hp hs hd hpos).mpr ha)
    simp [hzero]
  · simp

def unalignedIndicator {L : ℕ} (d : ℕ) : Option (Phase L) → ℝ
  | none => 0
  | some x => if Nat.ModEq d x.1.val x.2.val then 0 else 1

def pairAlive {L : ℕ} : Option (Phase L) → ℝ
  | none => 0
  | some _ => 1

theorem unaligned_harmonic {L d : ℕ} (p q : Age L → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (hq : ∀ i, 0 ≤ q i) (hq' : ∀ i, q i ≤ 1)
    (hd : ∀ n ∈ reproductiveLengths p, d ∣ n) :
    (pairChain p hp hs q hq hq').IsHarmonic (unalignedIndicator d) := by
  let C := pairChain p hp hs q hq hq'
  let g : Option (Phase L) → ℝ := unalignedIndicator d
  change C.expect g = g
  have hprod (x y : Option (Phase L)) : C.P x y * g y = C.P x y * g x := by
    cases x with
    | none =>
      cases y <;> simp [C, pairChain, g, unalignedIndicator]
    | some x =>
      cases y with
      | none =>
        by_cases hx : Nat.ModEq d x.1.val x.2.val
        · simp [g, unalignedIndicator,hx]
        · change deathProb p q x * 0 = deathProb p q x * g (some x)
          rw [phase_mismatch_death_zero p q hp hs hd hx]
          simp
      | some y =>
        by_cases hz : C.P (some x) (some y) = 0
        · simp [hz]
        · have hpos : 0 < killedStep p q x y :=
            lt_of_le_of_ne (C.nonneg (some x) (some y)) (Ne.symm hz)
          have hle : killedStep p q x y ≤ liveStep p x y := by
            unfold killedStep
            exact sub_le_self _ (mul_nonneg (hq _) (eligible_nonneg p hp hs _ _))
          have he := live_preserves_alignment p hp hs hd (hpos.trans_le hle)
          simp [g, unalignedIndicator, ←he]
  ext x
  rw [FinChain.expect_apply]
  simp_rw [hprod]
  rw [← sum_mul, C.row_sum, one_mul]

theorem phase_mismatch_survives {L d : ℕ} (p q : Age L → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (hq : ∀ i, 0 ≤ q i) (hq' : ∀ i, q i ≤ 1)
    (hd : ∀ n ∈ reproductiveLengths p, d ∣ n) (n : ℕ) (x : Phase L)
    (hx : ¬Nat.ModEq d x.1.val x.2.val) :
    (pairChain p hp hs q hq hq').expectN n pairAlive (some x) = 1 := by
  let C := pairChain p hp hs q hq hq'
  have hlow : ∀ y : Option (Phase L), unalignedIndicator d y ≤ pairAlive y := by
    intro y
    cases y with
    | none => simp [unalignedIndicator,pairAlive]
    | some y => by_cases hy : Nat.ModEq d y.1.val y.2.val <;> simp [unalignedIndicator,pairAlive,hy]
  have hhigh : ∀ y : Option (Phase L), pairAlive y ≤ (1 : ℝ) := by
    intro y
    cases y <;> simp [pairAlive]
  apply le_antisymm
  · have h := C.expectN_mono n hhigh (some x)
    rwa [C.expectN_const] at h
  · have h := C.expectN_mono n hlow (some x)
    rw [(unaligned_harmonic p q hp hs hq hq' hd).expectN_eq n] at h
    simpa [unalignedIndicator,hx] using h

theorem age_power_postfertile_bound {L b : ℕ} (p : Age L → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (hsterile : ∀ i, b < i.val → p i = 0) (n : ℕ) (i j : Age L)
    (h : 0 < ((ageChain p hp hs).P^n) i j) : j.val ≤ max b (i.val-n) := by
  let A := (ageChain p hp hs).P
  have hn : ∀ i j, 0 ≤ A i j := (ageChain p hp hs).nonneg
  have hstep (i j : Age L) (h : 0 < A i j) : j.val ≤ max b (i.val-1) := by
    change 0 < ageRow p i j at h
    by_cases hi : i = 0
    · have hj : j.val ≤ b := by
        by_contra! hbad
        simp [ageRow, hi, hsterile j hbad] at h
      exact hj.trans (le_max_left _ _)
    · have hJ : j.val+1=i.val := by
        by_contra hk
        simp [ageRow,hi,hk] at h
      exact (show j.val ≤ i.val-1 by omega).trans (le_max_right _ _)
  induction n generalizing i j with
  | zero =>
    have he : i = j := by by_contra he; simp [he] at h
    subst j
    simp
  | succ n ih =>
    change 0 < (A^(n+1)) i j at h
    rw [pow_succ', Matrix.mul_apply] at h
    obtain ⟨k,_,hk⟩ := (sum_pos_iff_of_nonneg (fun x _ =>
      mul_nonneg (hn i x) (Matrix.pow_apply_nonneg hn n x j))).mp h
    have h₁ := hstep i k (pos_of_mul_pos_left hk (Matrix.pow_apply_nonneg hn n k j))
    have h₂ := ih k j (pos_of_mul_pos_right hk (hn i k))
    have h₃ : k.val-n ≤ max b (i.val-(n+1)) := by
      by_cases hle : i.val-1 ≤ b
      · rw [max_eq_left hle] at h₁
        exact (Nat.sub_le _ _).trans (h₁.trans (le_max_left _ _))
      · rw [max_eq_right (by omega)] at h₁
        apply le_trans _ (le_max_right _ _)
        omega
    exact h₂.trans (max_le (le_max_left _ _) h₃)

theorem killed_power_support_age {L : ℕ} (p q : Age L → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (hq : ∀ i, 0 ≤ q i) (hq' : ∀ i, q i ≤ 1) (n : ℕ) (i j : Phase L)
    (h : let K : Matrix (Phase L) (Phase L) ℝ := fun x y => killedStep p q x y
      0 < (K^n) i j) :
    0 < ((ageChain p hp hs).P^n) i.1 j.1 ∧ 0 < ((ageChain p hp hs).P^n) i.2 j.2 := by
  let A := (ageChain p hp hs).P
  let K : Matrix (Phase L) (Phase L) ℝ := killedStep p q
  have hn : ∀ x y, 0 ≤ A x y := (ageChain p hp hs).nonneg
  have hk : ∀ x y, 0 ≤ K x y := killed_row_nonneg p hp hs q hq'
  induction n generalizing i j with
  | zero =>
    have he : i = j := by
      by_contra he
      change 0 < (K^0) i j at h
      simp [he] at h
    subst j
    simp
  | succ n ih =>
    change 0 < (K^(n+1)) i j at h
    rw [pow_succ', Matrix.mul_apply] at h
    obtain ⟨x,_,hpos⟩ := (sum_pos_iff_of_nonneg (fun z _ =>
      mul_nonneg (hk i z) (Matrix.pow_apply_nonneg hk n z j))).mp h
    have hi : 0 < K i x := pos_of_mul_pos_left hpos (Matrix.pow_apply_nonneg hk n x j)
    have hi' : 0 < liveStep p i x := hi.trans_le
      (sub_le_self _ (mul_nonneg (hq _) (eligible_nonneg p hp hs _ _)))
    have htail := ih x j (pos_of_mul_pos_right hpos (hk i x))
    have h1 : 0 < (A^1) i.1 x.1 := by
      rw [pow_one]
      exact pos_of_mul_pos_left hi' (hn i.2 x.2)
    have h2 : 0 < (A^1) i.2 x.2 := by
      rw [pow_one]
      exact pos_of_mul_pos_right hi' (hn i.1 x.1)
    rw [show n+1=1+n by omega]
    exact ⟨pow_entry_concat A hn 1 n _ _ _ h1 htail.1,
      pow_entry_concat A hn 1 n _ _ _ h2 htail.2⟩

theorem postfertile_pair_transient {L b : ℕ} (p q : Age L → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (hq : ∀ i, 0 ≤ q i) (hq' : ∀ i, q i ≤ 1)
    (hsterile : ∀ i, b < i.val → p i = 0) {n : ℕ} (hn : L-b ≤ n) (i j : Phase L)
    (h : let K : Matrix (Phase L) (Phase L) ℝ := fun x y => killedStep p q x y
      0 < (K^n) i j) : j.1.val ≤ b ∧ j.2.val ≤ b := by
  have hh := killed_power_support_age p q hp hs hq hq' n i j h
  have h₁ := age_power_postfertile_bound p hp hs hsterile n i.1 j.1 hh.1
  have h₂ := age_power_postfertile_bound p hp hs hsterile n i.2 j.2 hh.2
  have hi₁ := i.1.isLt
  have hi₂ := i.2.isLt
  have hb₁ : i.1.val-n ≤ b := by omega
  have hb₂ : i.2.val-n ≤ b := by omega
  exact ⟨by simpa [max_eq_left hb₁] using h₁, by simpa [max_eq_left hb₂] using h₂⟩

theorem aligned_joint_newborn_reachable {L : ℕ} (p q : Age L → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) (hq : ∀ i, q i < 1)
    (hd : 0 < Nat.setGcd (reproductiveLengths p)) (x : Phase L)
    (hx : Nat.ModEq (Nat.setGcd (reproductiveLengths p)) x.1.val x.2.val) :
    ∃ n : ℕ, let K : Matrix (Phase L) (Phase L) ℝ := fun x y => killedStep p q x y
      0 < (K^n) x (0,0) := by
  let d := Nat.setGcd (reproductiveLengths p)
  let A := (ageChain p hp hs).P
  have hn : ∀ i j, 0 ≤ A i j := (ageChain p hp hs).nonneg
  obtain ⟨b,hb⟩ := Nat.exists_mem_closure_of_ge (reproductiveLengths p)
  let t := x.1.val+d*(b+L)
  have hNat : b+L ≤ d*(b+L) := Nat.le_mul_of_pos_left _ hd
  have htime (i : Age L) : b+i.val ≤ t := by
    have hi := i.isLt
    dsimp [t]
    omega
  have hm : Nat.ModEq d t x.1.val := by
    simp [t,add_comm]
  have hreach (i : Age L) (hi : Nat.ModEq d t i.val) : 0 < (A^t) i 0 := by
    have hi' : i.val ≤ t := by linarith [htime i]
    have hdiv : d ∣ t-i.val := hi.symm.dvd'
    have hr : b ≤ t-i.val := by have hh := htime i; omega
    have hLoop := reproductive_loop_pos p hp hs (hb _ hr hdiv)
    have hc := countdown_power_pos p hp hs i.val i le_rfl
    have hc' : ageMinus i i.val = 0 := Fin.ext (by simp [ageMinus])
    rw [hc'] at hc
    have ht : i.val+(t-i.val)=t := by omega
    rw [← ht]
    exact pow_entry_concat A hn _ _ _ _ _ hc hLoop
  exact ⟨t,pair_power_pos_of_age p q hp hs hq t x (0,0)
    (hreach _ hm) (hreach _ (hm.trans hx))⟩

end Rhone.MarkovChain.DiploidAgePhases
