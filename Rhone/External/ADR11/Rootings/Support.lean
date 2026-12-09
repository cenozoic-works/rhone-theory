/-
Provenance:
  source: https://github.com/vltanh/lean4-adr11
  commit: 2db7f81359758bc49f52bc13c51f2640f8f2a7fd
  path: ADR11/Rootings/Support.lean
  license: Apache-2.0
  authors: The-Anh Vu-Le
  bib: vu_le2026_adr11
  declarations: Rhone.ADR11.root_exists_code <- ADR11.root_exists_code, Rhone.ADR11.root_xor_eq <-
    ADR11.root_xor_eq, Rhone.ADR11.root_sameSet <- ADR11.root_sameSet,
    Rhone.ADR11.root_decF_eq_iff_sameSet <- ADR11.root_decF_eq_iff_sameSet,
    Rhone.ADR11.root_famMask <- ADR11.root_famMask, Rhone.ADR11.root_testBit_famMask <-
    ADR11.root_testBit_famMask, Rhone.ADR11.root_famMask_eq_iff_sameSet <-
    ADR11.root_famMask_eq_iff_sameSet, Rhone.ADR11.root_decF_eq_iff_famMask <-
    ADR11.root_decF_eq_iff_famMask, Rhone.ADR11.root_splits <- ADR11.root_splits,
    Rhone.ADR11.root_binEnum <- ADR11.root_binEnum, Rhone.ADR11.root_BinOn <- ADR11.root_BinOn,
    Rhone.ADR11.root_BinOn.eq_singleton <- ADR11.root_BinOn.eq_singleton,
    Rhone.ADR11.root_BinOn.restrict <- ADR11.root_BinOn.restrict, Rhone.ADR11.root_BinOn.decomp <-
    ADR11.root_BinOn.decomp, Rhone.ADR11.root_splits_eq_nil <- ADR11.root_splits_eq_nil,
    Rhone.ADR11.root_mem_splits <- ADR11.root_mem_splits, Rhone.ADR11.root_binEnum_complete <-
    ADR11.root_binEnum_complete, Rhone.ADR11.root_binOn_univ_of_rootedDist <-
    ADR11.root_binOn_univ_of_rootedDist, Rhone.ADR11.root_binOn_univ_of_isBinary <-
    ADR11.root_binOn_univ_of_isBinary, Rhone.ADR11.root_binEnum_complete_univ <-
    ADR11.root_binEnum_complete_univ, Rhone.ADR11.root_rootedDist_support <-
    ADR11.root_rootedDist_support, Rhone.ADR11.root_unrootedDist_eq_sum <-
    ADR11.root_unrootedDist_eq_sum, Rhone.ADR11.root_binHierB <- ADR11.root_binHierB,
    Rhone.ADR11.root_isBinHier_of_binHierB <- ADR11.root_isBinHier_of_binHierB,
    Rhone.ADR11.root_hier5 <- ADR11.root_hier5, Rhone.ADR11.root_T5code <- ADR11.root_T5code,
    Rhone.ADR11.root_decF_T5code_1 <- ADR11.root_decF_T5code_1, Rhone.ADR11.root_decF_T5code_2 <-
    ADR11.root_decF_T5code_2, Rhone.ADR11.root_decF_T5code_3 <- ADR11.root_decF_T5code_3,
    Rhone.ADR11.root_decF_T5code_4 <- ADR11.root_decF_T5code_4, Rhone.ADR11.root_decF_T5code_5 <-
    ADR11.root_decF_T5code_5, Rhone.ADR11.root_decF_T5code_6 <- ADR11.root_decF_T5code_6,
    Rhone.ADR11.root_decF_T5code_7 <- ADR11.root_decF_T5code_7, Rhone.ADR11.root_decF_T5code_8 <-
    ADR11.root_decF_T5code_8, Rhone.ADR11.root_decF_T5code_9 <- ADR11.root_decF_T5code_9,
    Rhone.ADR11.root_decF_T5code_10 <- ADR11.root_decF_T5code_10, Rhone.ADR11.root_decF_T5code_11
    <- ADR11.root_decF_T5code_11, Rhone.ADR11.root_decF_T5code_12 <- ADR11.root_decF_T5code_12,
    Rhone.ADR11.root_decF_T5code_13 <- ADR11.root_decF_T5code_13, Rhone.ADR11.root_decF_T5code_14
    <- ADR11.root_decF_T5code_14, Rhone.ADR11.root_decF_T5code_15 <- ADR11.root_decF_T5code_15,
    Rhone.ADR11.root_decF_T5code <- ADR11.root_decF_T5code, Rhone.ADR11.root_valid_T5code <-
    ADR11.root_valid_T5code, Rhone.ADR11.root_Q4code <- ADR11.root_Q4code,
    Rhone.ADR11.root_decF_Q4code_3 <- ADR11.root_decF_Q4code_3, Rhone.ADR11.root_decF_Q4code_5 <-
    ADR11.root_decF_Q4code_5, Rhone.ADR11.root_decF_Q4code_9 <- ADR11.root_decF_Q4code_9,
    Rhone.ADR11.root_checkT5 <- ADR11.root_checkT5, Rhone.ADR11.root_checkT5_eq <-
    ADR11.root_checkT5_eq, Rhone.ADR11.root_unrootedDist_eq_zero_five <-
    ADR11.root_unrootedDist_eq_zero_five, Rhone.ADR11.root_checkQ4 <- ADR11.root_checkQ4,
    Rhone.ADR11.root_checkQ4_eq <- ADR11.root_checkQ4_eq,
    Rhone.ADR11.root_unrootedDist_eq_zero_four <- ADR11.root_unrootedDist_eq_zero_four,
    Rhone.ADR11.root_valid_of_binHierB <- ADR11.root_valid_of_binHierB, Rhone.ADR11.root_tableB <-
    ADR11.root_tableB, Rhone.ADR11.root_tableB_spec <- ADR11.root_tableB_spec,
    Rhone.ADR11.root_mem_Icc_iff_mem_range' <- ADR11.root_mem_Icc_iff_mem_range',
    Rhone.ADR11.root_table <- ADR11.root_table, Rhone.ADR11.root_sum_filter <-
    ADR11.root_sum_filter, Rhone.ADR11.root_u_eq_sum <- ADR11.root_u_eq_sum
  changes: namespace renamed to Rhone.ADR11; module imports relocated; seven Unicode helper names
    made ASCII; citing docstrings added; tactics restyled
-/
module

public import Rhone.External.ADR11.Computation.Codes
public import Rhone.External.ADR11.Model.History
public import Rhone.External.ADR11.SmallTrees

/-! # ADR11 source port -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

@[expose] public section

namespace Rhone.ADR11

open Finset _root_.Rhone.ADR11.Computation

/-- Source: vu_le2026_adr11, “ADR11/Rootings/Support.lean:38 ADR11.root_exists_code”. -/
theorem root_exists_code {n : ℕ} (A : Finset (Fin n)) : ∃ c, c < 2 ^ n ∧ decC n c = A := by
  induction A using Finset.induction_on with
  | empty => exact ⟨0, Nat.two_pow_pos n, by ext i; simp [mem_decC]⟩
  | insert a A _ ih =>
    obtain ⟨c, hc, rfl⟩ := ih
    refine ⟨2 ^ (a : ℕ) ||| c, Nat.or_lt_two_pow (Nat.pow_lt_pow_right (by norm_num) a.2) hc, ?_⟩
    rw [decC_or, decC_two_pow a.2, Finset.insert_eq]

/-- Source: vu_le2026_adr11, “ADR11/Rootings/Support.lean:46 ADR11.root_xor_eq”. -/
theorem root_xor_eq {c d : ℕ} (h : c &&& d = 0) : (c ||| d) ^^^ c = d := by
  apply Nat.eq_of_testBit_eq
  intro i
  have hi := congrArg (fun x => x.testBit i) h
  simp only [Nat.testBit_and, Nat.zero_testBit] at hi
  simp only [Nat.testBit_xor, Nat.testBit_or]
  cases hc : c.testBit i <;> cases hd : d.testBit i <;> simp_all

/-- Source: vu_le2026_adr11, “ADR11/Rootings/Support.lean:55 ADR11.root_sameSet”. -/
def root_sameSet (a b : List ℕ) : Bool := a.all (· ∈ b) && b.all (· ∈ a)

/-- Source: vu_le2026_adr11, “ADR11/Rootings/Support.lean:57 ADR11.root_decF_eq_iff_sameSet”. -/
theorem root_decF_eq_iff_sameSet {n : ℕ} {a b : List ℕ} (ha : Valid n a) (hb : Valid n b) :
    decF n a = decF n b ↔ root_sameSet a b = true := by
  rw [decF_eq_iff ha hb]
  simp [root_sameSet, List.all_eq_true]

/-- Source: vu_le2026_adr11, “ADR11/Rootings/Support.lean:63 ADR11.root_famMask”. -/
def root_famMask (l : List ℕ) : ℕ := l.foldr (fun c acc => 2 ^ c ||| acc) 0

/-- Source: vu_le2026_adr11, “ADR11/Rootings/Support.lean:65 ADR11.root_testBit_famMask”. -/
theorem root_testBit_famMask (l : List ℕ) (c : ℕ) :
    (root_famMask l).testBit c = decide (c ∈ l) := by
  induction l with
  | nil => simp [root_famMask]
  | cons a l ih =>
    simp only [root_famMask, List.foldr_cons] at ih ⊢
    rw [Nat.testBit_or, ih, Nat.testBit_two_pow]
    by_cases h : a = c
    · subst h
      simp
    · simp [h, Ne.symm h]

/-- Source: vu_le2026_adr11, “ADR11/Rootings/Support.lean:77 ADR11.root_famMask_eq_iff_sameSet”. -/
theorem root_famMask_eq_iff_sameSet (a b : List ℕ) :
    root_famMask a = root_famMask b ↔ root_sameSet a b = true := by
  simp only [root_sameSet, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  constructor
  · intro h
    have hm : ∀ c, c ∈ a ↔ c ∈ b := fun c => by
      have := congrArg (fun x => x.testBit c) h
      simpa [root_testBit_famMask] using this
    exact ⟨fun c hc => (hm c).1 hc, fun c hc => (hm c).2 hc⟩
  · rintro ⟨hab, hba⟩
    apply Nat.eq_of_testBit_eq
    intro c
    rw [root_testBit_famMask, root_testBit_famMask]
    exact decide_eq_decide.2 ⟨hab c, hba c⟩

/-- Source: vu_le2026_adr11, “ADR11/Rootings/Support.lean:92 ADR11.root_decF_eq_iff_famMask”. -/
theorem root_decF_eq_iff_famMask {n : ℕ} {a b : List ℕ} (ha : Valid n a) (hb : Valid n b) :
    decF n a = decF n b ↔ root_famMask a = root_famMask b := by
  rw [root_decF_eq_iff_sameSet ha hb, root_famMask_eq_iff_sameSet]

/-- Source: vu_le2026_adr11, “ADR11/Rootings/Support.lean:100 ADR11.root_splits”. -/
def root_splits (b : ℕ) : List ℕ :=
  (List.range b).filter fun c => c &&& b == c && c != 0 && decide (c < b ^^^ c)

/-- Source: vu_le2026_adr11, “ADR11/Rootings/Support.lean:105 ADR11.root_binEnum”. -/
def root_binEnum : ℕ → ℕ → List (List ℕ)
  | 0, b => [[b]]
  | k + 1, b => if root_splits b = [] then [[b]] else
      (root_splits b).flatMap fun c => (root_binEnum k c).flatMap fun h₁ =>
        (root_binEnum k (b ^^^ c)).map fun h₂ => b :: (h₁ ++ h₂)

/-- Source: vu_le2026_adr11, “ADR11/Rootings/Support.lean:112 ADR11.root_BinOn”. -/
def root_BinOn {n : ℕ} (F : Finset (Finset (Fin n))) (B : Finset (Fin n)) : Prop :=
  B ∈ F ∧ (∀ A ∈ F, A ⊆ B) ∧ (∀ A ∈ F, A.Nonempty) ∧
    (∀ A ∈ F, ∀ A' ∈ F, A ⊆ A' ∨ A' ⊆ A ∨ Disjoint A A') ∧
    ∀ A ∈ F, 2 ≤ #A → ∃ C ∈ F, ∃ D ∈ F, Disjoint C D ∧ C ∪ D = A

/-- Source: vu_le2026_adr11, “ADR11/Rootings/Support.lean:117 ADR11.root_BinOn.eq_singleton”. -/
theorem root_BinOn.eq_singleton {n : ℕ} {F : Finset (Finset (Fin n))} {B : Finset (Fin n)}
    (hF : root_BinOn F B) (hB : #B ≤ 1) : F = {B} := by
  obtain ⟨hBF, hsub, hne, -, -⟩ := hF
  ext A
  rw [mem_singleton]
  constructor
  · intro hA
    have := (hne A hA).card_pos
    exact eq_of_subset_of_card_le (hsub A hA) (by omega)
  · rintro rfl
    exact hBF

/-- Source: vu_le2026_adr11, “ADR11/Rootings/Support.lean:129 ADR11.root_BinOn.restrict”. -/
theorem root_BinOn.restrict {n : ℕ} {F : Finset (Finset (Fin n))} {B C : Finset (Fin n)}
    (hF : root_BinOn F B) (hC : C ∈ F) : root_BinOn (F.filter (· ⊆ C)) C := by
  obtain ⟨-, -, hne, hlam, hbin⟩ := hF
  refine ⟨mem_filter.2 ⟨hC, subset_rfl⟩, fun A hA => (mem_filter.1 hA).2,
    fun A hA => hne A (mem_filter.1 hA).1,
    fun A hA A' hA' => hlam A (mem_filter.1 hA).1 A' (mem_filter.1 hA').1, ?_⟩
  intro A hA h2
  obtain ⟨hA, hAC⟩ := mem_filter.1 hA
  obtain ⟨D, hD, E, hE, hDE, rfl⟩ := hbin A hA h2
  exact ⟨D, mem_filter.2 ⟨hD, subset_union_left.trans hAC⟩, E,
    mem_filter.2 ⟨hE, subset_union_right.trans hAC⟩, hDE, rfl⟩

/-- Source: vu_le2026_adr11, “ADR11/Rootings/Support.lean:143 ADR11.root_BinOn.decomp”. -/
theorem root_BinOn.decomp {n : ℕ} {F : Finset (Finset (Fin n))} {B C D : Finset (Fin n)}
    (hF : root_BinOn F B) (hC : C ∈ F) (hD : D ∈ F) (hCD : Disjoint C D) (hB : C ∪ D = B) :
    F = insert B (F.filter (· ⊆ C) ∪ F.filter (· ⊆ D)) := by
  obtain ⟨hBF, hsub, hne, hlam, -⟩ := hF
  have hside : ∀ A ∈ F, ∀ {E E' : Finset (Fin n)}, E ∪ E' = B → Disjoint A E → A ⊆ E' := by
    intro A hA E E' hEE' hAE x hx
    have hxB := hsub A hA hx
    rw [← hEE'] at hxB
    rcases mem_union.1 hxB with hxE | hxE'
    · exact absurd hxE (disjoint_left.1 hAE hx)
    · exact hxE'
  ext A
  simp only [mem_insert, mem_union, mem_filter]
  constructor
  · intro hA
    by_cases hAB : A = B
    · exact Or.inl hAB
    right
    rcases hlam A hA C hC with h | h | h
    · exact Or.inl ⟨hA, h⟩
    · rcases hlam A hA D hD with h' | h' | h'
      · exfalso
        obtain ⟨x, hx⟩ := hne C hC
        exact disjoint_left.1 hCD hx (h' (h hx))
      · exact absurd (Subset.antisymm (hsub A hA) (hB ▸ union_subset h h')) hAB
      · exact Or.inl ⟨hA, hside A hA (by rw [union_comm, hB]) h'⟩
    · exact Or.inr ⟨hA, hside A hA hB h⟩
  · rintro (rfl | ⟨hA, -⟩ | ⟨hA, -⟩)
    · exact hBF
    · exact hA
    · exact hA

/-- Source: vu_le2026_adr11, “ADR11/Rootings/Support.lean:175 ADR11.root_splits_eq_nil”. -/
theorem root_splits_eq_nil {n b : ℕ} (hb : b < 2 ^ n) (h1 : #(decC n b) ≤ 1) :
    root_splits b = [] := by
  rw [root_splits, List.filter_eq_nil_iff]
  intro c hc
  rw [List.mem_range] at hc
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, decide_eq_true_eq, not_and]
  rintro ⟨hcb, hc0⟩ -
  have hc' : c < 2 ^ n := hc.trans hb
  have hsub : decC n c ⊆ decC n b := (decC_subset_iff hc').2 hcb
  have hne := ((decC_nonempty_iff hc').2 hc0).card_pos
  have h := eq_of_subset_of_card_le hsub (by omega)
  rw [decC_inj hc' hb] at h
  omega

/-- Source: vu_le2026_adr11, “ADR11/Rootings/Support.lean:189 ADR11.root_mem_splits”. -/
theorem root_mem_splits {b c : ℕ} (hcb : c < b) (hsub : c &&& b = c) (hc0 : c ≠ 0)
    (hlt : c < b ^^^ c) : c ∈ root_splits b := by
  simp [root_splits, hcb, hsub, hc0, hlt]

/-- Source: vu_le2026_adr11, “ADR11/Rootings/Support.lean:196 ADR11.root_binEnum_complete”. -/
theorem root_binEnum_complete {n : ℕ} (k : ℕ) : ∀ b : ℕ, b < 2 ^ n → #(decC n b) ≤ k + 1 →
    ∀ F : Finset (Finset (Fin n)), root_BinOn F (decC n b) →
      ∃ l ∈ root_binEnum k b, decF n l = F := by
  induction k with
  | zero =>
    intro b hb hcard F hF
    refine ⟨[b], by simp [root_binEnum], ?_⟩
    rw [hF.eq_singleton hcard]
    simp [decF]
  | succ k ih =>
    intro b hb hcard F hF
    by_cases h1 : #(decC n b) ≤ 1
    · refine ⟨[b], ?_, ?_⟩
      · simp [root_binEnum, root_splits_eq_nil hb h1]
      · rw [hF.eq_singleton h1]
        simp [decF]
    have hF' := hF
    obtain ⟨hBF, hsub, hne, hlam, hbin⟩ := hF'
    obtain ⟨C, hC, D, hD, hCD, hCDB⟩ := hbin _ hBF (by omega)
    obtain ⟨c, hc, rfl⟩ := root_exists_code C
    obtain ⟨d, hd, rfl⟩ := root_exists_code D
    have hcard' := card_union_of_disjoint hCD
    rw [hCDB] at hcard'
    have hCne := hne _ hC
    have hDne := hne _ hD
    have hCc := hCne.card_pos
    have hDc := hDne.card_pos
    obtain ⟨l₁, hl₁, e₁⟩ := ih c hc (by omega) _ (hF.restrict hC)
    obtain ⟨l₂, hl₂, e₂⟩ := ih d hd (by omega) _ (hF.restrict hD)
    have hdec := hF.decomp hC hD hCD hCDB
    have hand : c &&& d = 0 := (decC_disjoint_iff hc).1 hCD
    have hor : c ||| d = b := (decC_inj (Nat.or_lt_two_pow hc hd) hb).1 (by rw [decC_or, hCDB])
    have hc0 : c ≠ 0 := (decC_nonempty_iff hc).1 hCne
    have hd0 : d ≠ 0 := (decC_nonempty_iff hd).1 hDne
    have hxc : b ^^^ c = d := hor ▸ root_xor_eq hand
    have hxd : b ^^^ d = c := by
      rw [← hor, Nat.lor_comm]
      exact root_xor_eq (by rw [Nat.land_comm]; exact hand)
    have hcb : c &&& b = c := (decC_subset_iff hc).1 (hCDB ▸ subset_union_left)
    have hdb : d &&& b = d := (decC_subset_iff hd).1 (hCDB ▸ subset_union_right)
    have hcltb : c < b := by
      refine lt_of_le_of_ne (hcb ▸ Nat.and_le_right) fun h => ?_
      subst h
      have : decC n d ⊆ decC n c := hCDB ▸ subset_union_right
      obtain ⟨x, hx⟩ := hDne
      exact disjoint_left.1 hCD (this hx) hx
    have hdltb : d < b := by
      refine lt_of_le_of_ne (hdb ▸ Nat.and_le_right) fun h => ?_
      subst h
      have : decC n c ⊆ decC n d := hCDB ▸ subset_union_left
      obtain ⟨x, hx⟩ := hCne
      exact disjoint_left.1 hCD hx (this hx)
    have hcd : c ≠ d := by
      rintro rfl
      rw [Nat.and_self] at hand
      exact hc0 hand
    rcases lt_or_gt_of_ne hcd with hlt | hlt
    · have hmem := root_mem_splits hcltb hcb hc0 (hxc ▸ hlt)
      refine ⟨b :: (l₁ ++ l₂), ?_, ?_⟩
      · rw [root_binEnum, ite_eq_right (List.ne_nil_of_mem hmem)]
        exact List.mem_flatMap.2 ⟨c, hmem, List.mem_flatMap.2 ⟨l₁, hl₁,
          List.mem_map.2 ⟨l₂, hxc ▸ hl₂, rfl⟩⟩⟩
      · rw [decF_cons, decF_append, e₁, e₂, ← hdec]
    · have hmem := root_mem_splits hdltb hdb hd0 (hxd ▸ hlt)
      refine ⟨b :: (l₂ ++ l₁), ?_, ?_⟩
      · rw [root_binEnum, ite_eq_right (List.ne_nil_of_mem hmem)]
        exact List.mem_flatMap.2 ⟨d, hmem, List.mem_flatMap.2 ⟨l₂, hl₂,
          List.mem_map.2 ⟨l₁, hxd ▸ hl₁, rfl⟩⟩⟩
      · rw [decF_cons, decF_append, e₁, e₂, union_comm, ← hdec]

/-- Source: vu_le2026_adr11, “ADR11/Rootings/Support.lean:268 ADR11.root_binOn_univ_of_rootedDist”.
-/
theorem root_binOn_univ_of_rootedDist {n : ℕ} [Nonempty (Fin n)] (σ : SpeciesTree (Fin n))
    {G : Finset (Finset (Fin n))} (hG : σ.rootedDist id G ≠ 0) : root_BinOn G univ := by
  obtain ⟨⟨hu, -, hne, hlam⟩, hbin⟩ := model_rootedDist_support σ id hG
  exact ⟨hu, fun A _ => subset_univ A, hne, hlam, hbin⟩

/-- Source: vu_le2026_adr11, “ADR11/Rootings/Support.lean:273 ADR11.root_binOn_univ_of_isBinary”. -/
theorem root_binOn_univ_of_isBinary {n : ℕ} (σ : SpeciesTree (Fin n)) (hσ : σ.IsBinary) :
    root_BinOn σ.clusters univ :=
  ⟨σ.univ_mem, fun A _ => subset_univ A, σ.nonempty_of_mem, σ.laminar, hσ⟩

/-- Source: vu_le2026_adr11, “ADR11/Rootings/Support.lean:277 ADR11.root_binEnum_complete_univ”. -/
theorem root_binEnum_complete_univ {n : ℕ} {G : Finset (Finset (Fin n))}
    (hG : root_BinOn G univ) : ∃ l ∈ root_binEnum (n - 1) (2 ^ n - 1), decF n l = G := by
  apply root_binEnum_complete (n - 1) (2 ^ n - 1) (full_lt n)
  · rw [decC_full, card_univ, Fintype.card_fin]
    omega
  · rw [decC_full]
    exact hG

/-- Source: vu_le2026_adr11, “ADR11/Rootings/Support.lean:287 ADR11.root_rootedDist_support”. -/
theorem root_rootedDist_support {n : ℕ} [Nonempty (Fin n)] (σ : SpeciesTree (Fin n))
    {G : Finset (Finset (Fin n))} (hG : σ.rootedDist id G ≠ 0) :
    ∃ l ∈ root_binEnum (n - 1) (2 ^ n - 1), decF n l = G :=
  root_binEnum_complete_univ (root_binOn_univ_of_rootedDist σ hG)

/-- Source: vu_le2026_adr11, “ADR11/Rootings/Support.lean:294 ADR11.root_unrootedDist_eq_sum”. -/
theorem root_unrootedDist_eq_sum {n : ℕ} [Nonempty (Fin n)] (σ : SpeciesTree (Fin n))
    (Bs : List (List ℕ))
    (hcomp : ∀ l ∈ root_binEnum (n - 1) (2 ^ n - 1), ∃ l' ∈ Bs, decF n l' = decF n l)
    (hnd : (Bs.map (decF n)).Nodup) (T : Finset (Finset (Fin n))) :
    σ.unrootedDist id T =
      (Bs.map fun l => if unroot (decF n l) = T then σ.rootedDist id (decF n l) else 0).sum := by
  rw [SpeciesTree.unrootedDist]
  rw [← Finset.sum_subset (subset_univ (Bs.map (decF n)).toFinset)]
  · rw [List.sum_toFinset _ hnd, List.map_map]
    rfl
  · intro G _ hG
    by_contra hne
    have hr : σ.rootedDist id G ≠ 0 := by
      intro h
      apply hne
      simp [h]
    obtain ⟨l, hl, rfl⟩ := root_rootedDist_support σ hr
    obtain ⟨l', hl', e⟩ := hcomp l hl
    exact hG (List.mem_toFinset.2 (List.mem_map.2 ⟨l', hl', e⟩))

/-- Source: vu_le2026_adr11, “ADR11/Rootings/Support.lean:319 ADR11.root_binHierB”. -/
def root_binHierB (n : ℕ) (l : List ℕ) : Bool :=
  decide (Valid n l) && isForestB l && l.contains (2 ^ n - 1) &&
    (List.range n).all (fun i => l.contains (2 ^ i)) &&
    l.all fun c => (List.range n).any (fun i => c == 2 ^ i) ||
      l.any fun a => l.any fun b => a &&& b == 0 && a ||| b == c

/-- Source: vu_le2026_adr11, “ADR11/Rootings/Support.lean:325 ADR11.root_isBinHier_of_binHierB”. -/
theorem root_isBinHier_of_binHierB {n : ℕ} {l : List ℕ} (h : root_binHierB n l = true) :
    IsHierarchy (decF n l) ∧ ∀ A ∈ decF n l, 2 ≤ #A →
      ∃ B ∈ decF n l, ∃ C ∈ decF n l, Disjoint B C ∧ B ∪ C = A := by
  simp only [root_binHierB, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem,
    List.all_eq_true, List.mem_range, Bool.or_eq_true, List.any_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hv, hF⟩, hu⟩, hs⟩, hb⟩ := h
  have hF' := isForest_of_isForestB hv hF
  refine ⟨⟨?_, fun x => ?_, hF'.1, hF'.2⟩, ?_⟩
  · rw [← decC_full n]
    exact decC_mem_decF hu
  · rw [← decC_two_pow x.2]
    exact decC_mem_decF (hs x x.2)
  · intro A hA h2
    obtain ⟨c, hc, rfl⟩ := mem_decF.1 hA
    rcases hb c hc with ⟨i, hi, rfl⟩ | ⟨a, ha, b, hb', hab, rfl⟩
    · rw [decC_two_pow hi, card_singleton] at h2
      omega
    · exact ⟨decC n a, decC_mem_decF ha, decC n b, decC_mem_decF hb',
        (decC_disjoint_iff (hv a ha)).2 hab, (decC_or n a b).symm⟩

/-- Source: vu_le2026_adr11, “ADR11/Rootings/Support.lean:348 ADR11.root_hier5”. -/
def root_hier5 (a b : ℕ) : List ℕ := [a, b, 1, 2, 4, 8, 16, 31]

/-- Source: vu_le2026_adr11, “ADR11/Rootings/Support.lean:351 ADR11.root_T5code”. -/
def root_T5code : ℕ → List ℕ
  | 1 => unrootL 5 (root_hier5 3 7)
  | 2 => unrootL 5 (root_hier5 3 11)
  | 3 => unrootL 5 (root_hier5 3 19)
  | 4 => unrootL 5 (root_hier5 5 7)
  | 5 => unrootL 5 (root_hier5 5 13)
  | 6 => unrootL 5 (root_hier5 5 21)
  | 7 => unrootL 5 (root_hier5 9 11)
  | 8 => unrootL 5 (root_hier5 9 13)
  | 9 => unrootL 5 (root_hier5 9 25)
  | 10 => unrootL 5 (root_hier5 17 19)
  | 11 => unrootL 5 (root_hier5 17 21)
  | 12 => unrootL 5 (root_hier5 17 25)
  | 13 => unrootL 5 (root_hier5 6 7)
  | 14 => unrootL 5 (root_hier5 10 11)
  | 15 => unrootL 5 (root_hier5 18 19)
  | _ => []

/-- Source: vu_le2026_adr11, “ADR11/Rootings/Support.lean:369 ADR11.root_decF_T5code_1”. -/
theorem root_decF_T5code_1 : decF 5 (root_T5code 1) = T5 1 := by decide +kernel
/-- Source: vu_le2026_adr11, “ADR11/Rootings/Support.lean:370 ADR11.root_decF_T5code_2”. -/
theorem root_decF_T5code_2 : decF 5 (root_T5code 2) = T5 2 := by decide +kernel
/-- Source: vu_le2026_adr11, “ADR11/Rootings/Support.lean:371 ADR11.root_decF_T5code_3”. -/
theorem root_decF_T5code_3 : decF 5 (root_T5code 3) = T5 3 := by decide +kernel
/-- Source: vu_le2026_adr11, “ADR11/Rootings/Support.lean:372 ADR11.root_decF_T5code_4”. -/
theorem root_decF_T5code_4 : decF 5 (root_T5code 4) = T5 4 := by decide +kernel
/-- Source: vu_le2026_adr11, “ADR11/Rootings/Support.lean:373 ADR11.root_decF_T5code_5”. -/
theorem root_decF_T5code_5 : decF 5 (root_T5code 5) = T5 5 := by decide +kernel
/-- Source: vu_le2026_adr11, “ADR11/Rootings/Support.lean:374 ADR11.root_decF_T5code_6”. -/
theorem root_decF_T5code_6 : decF 5 (root_T5code 6) = T5 6 := by decide +kernel
/-- Source: vu_le2026_adr11, “ADR11/Rootings/Support.lean:375 ADR11.root_decF_T5code_7”. -/
theorem root_decF_T5code_7 : decF 5 (root_T5code 7) = T5 7 := by decide +kernel
/-- Source: vu_le2026_adr11, “ADR11/Rootings/Support.lean:376 ADR11.root_decF_T5code_8”. -/
theorem root_decF_T5code_8 : decF 5 (root_T5code 8) = T5 8 := by decide +kernel
/-- Source: vu_le2026_adr11, “ADR11/Rootings/Support.lean:377 ADR11.root_decF_T5code_9”. -/
theorem root_decF_T5code_9 : decF 5 (root_T5code 9) = T5 9 := by decide +kernel
/-- Source: vu_le2026_adr11, “ADR11/Rootings/Support.lean:378 ADR11.root_decF_T5code_10”. -/
theorem root_decF_T5code_10 : decF 5 (root_T5code 10) = T5 10 := by decide +kernel
/-- Source: vu_le2026_adr11, “ADR11/Rootings/Support.lean:379 ADR11.root_decF_T5code_11”. -/
theorem root_decF_T5code_11 : decF 5 (root_T5code 11) = T5 11 := by decide +kernel
/-- Source: vu_le2026_adr11, “ADR11/Rootings/Support.lean:380 ADR11.root_decF_T5code_12”. -/
theorem root_decF_T5code_12 : decF 5 (root_T5code 12) = T5 12 := by decide +kernel
/-- Source: vu_le2026_adr11, “ADR11/Rootings/Support.lean:381 ADR11.root_decF_T5code_13”. -/
theorem root_decF_T5code_13 : decF 5 (root_T5code 13) = T5 13 := by decide +kernel
/-- Source: vu_le2026_adr11, “ADR11/Rootings/Support.lean:382 ADR11.root_decF_T5code_14”. -/
theorem root_decF_T5code_14 : decF 5 (root_T5code 14) = T5 14 := by decide +kernel
/-- Source: vu_le2026_adr11, “ADR11/Rootings/Support.lean:383 ADR11.root_decF_T5code_15”. -/
theorem root_decF_T5code_15 : decF 5 (root_T5code 15) = T5 15 := by decide +kernel

/-- Source: vu_le2026_adr11, “ADR11/Rootings/Support.lean:385 ADR11.root_decF_T5code”. -/
theorem root_decF_T5code {i : ℕ} (hi : i ∈ Icc 1 15) : decF 5 (root_T5code i) = T5 i := by
  rw [mem_Icc] at hi
  obtain ⟨h1, h15⟩ := hi
  interval_cases i
  exacts [root_decF_T5code_1, root_decF_T5code_2, root_decF_T5code_3, root_decF_T5code_4,
    root_decF_T5code_5, root_decF_T5code_6, root_decF_T5code_7, root_decF_T5code_8,
    root_decF_T5code_9, root_decF_T5code_10, root_decF_T5code_11, root_decF_T5code_12,
    root_decF_T5code_13, root_decF_T5code_14, root_decF_T5code_15]

/-- Source: vu_le2026_adr11, “ADR11/Rootings/Support.lean:394 ADR11.root_valid_T5code”. -/
theorem root_valid_T5code {i : ℕ} (hi : i ∈ Icc 1 15) : Valid 5 (root_T5code i) := by
  rw [mem_Icc] at hi
  obtain ⟨h1, h15⟩ := hi
  interval_cases i <;> decide +kernel

/-- Source: vu_le2026_adr11, “ADR11/Rootings/Support.lean:400 ADR11.root_Q4code”. -/
def root_Q4code (a : ℕ) : List ℕ := unrootL 4 [a, 1, 2, 4, 8, 15]

/-- Source: vu_le2026_adr11, “ADR11/Rootings/Support.lean:402 ADR11.root_decF_Q4code_3”. -/
theorem root_decF_Q4code_3 : decF 4 (root_Q4code 3) = treeOfClusters {{0, 1}} := by
  decide +kernel
/-- Source: vu_le2026_adr11, “ADR11/Rootings/Support.lean:404 ADR11.root_decF_Q4code_5”. -/
theorem root_decF_Q4code_5 : decF 4 (root_Q4code 5) = treeOfClusters {{0, 2}} := by
  decide +kernel
/-- Source: vu_le2026_adr11, “ADR11/Rootings/Support.lean:406 ADR11.root_decF_Q4code_9”. -/
theorem root_decF_Q4code_9 : decF 4 (root_Q4code 9) = treeOfClusters {{0, 3}} := by
  decide +kernel

/-- Source: vu_le2026_adr11, “ADR11/Rootings/Support.lean:412 ADR11.root_checkT5”. -/
def root_checkT5 : Bool :=
  (root_binEnum 4 31).all fun l => decide (Valid 5 l) &&
    (List.range' 1 15).any fun i => decide (Valid 5 (root_T5code i)) &&
      root_famMask (unrootL 5 l) == root_famMask (root_T5code i)

/-- Source: vu_le2026_adr11, “ADR11/Rootings/Support.lean:417 ADR11.root_checkT5_eq”. -/
theorem root_checkT5_eq : root_checkT5 = true := by decide +kernel

/-- Source: vu_le2026_adr11, “ADR11/Rootings/Support.lean:419 ADR11.root_unrootedDist_eq_zero_five”.
-/
theorem root_unrootedDist_eq_zero_five (τ : SpeciesTree (Fin 5)) (T : Finset (Finset (Fin 5)))
    (hT : ∀ i ∈ Icc 1 15, T ≠ T5 i) : τ.unrootedDist id T = 0 := by
  rw [SpeciesTree.unrootedDist]
  refine Finset.sum_eq_zero fun G _ => ?_
  split_ifs with hG
  · by_contra hne
    obtain ⟨l, hl, rfl⟩ := root_rootedDist_support τ hne
    have h := root_checkT5_eq
    simp only [root_checkT5, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      List.any_eq_true, List.mem_range'_1, beq_iff_eq] at h
    obtain ⟨hv, i, hi, hvi, hs⟩ := h l hl
    have hi' : i ∈ Icc 1 15 := mem_Icc.2 ⟨hi.1, by omega⟩
    apply hT i hi'
    rw [← hG, ← decF_unrootL hv, (root_decF_eq_iff_famMask (valid_unrootL hv) hvi).2 hs,
      root_decF_T5code hi']
  · rfl

/-- Source: vu_le2026_adr11, “ADR11/Rootings/Support.lean:437 ADR11.root_checkQ4”. -/
def root_checkQ4 : Bool :=
  (root_binEnum 3 15).all fun l => decide (Valid 4 l) &&
    [3, 5, 9].any fun a => decide (Valid 4 (root_Q4code a)) &&
      root_famMask (unrootL 4 l) == root_famMask (root_Q4code a)

/-- Source: vu_le2026_adr11, “ADR11/Rootings/Support.lean:442 ADR11.root_checkQ4_eq”. -/
theorem root_checkQ4_eq : root_checkQ4 = true := by decide +kernel

/-- Source: vu_le2026_adr11, “ADR11/Rootings/Support.lean:444 ADR11.root_unrootedDist_eq_zero_four”.
-/
theorem root_unrootedDist_eq_zero_four (τ : SpeciesTree (Fin 4)) (T : Finset (Finset (Fin 4)))
    (hT : T ≠ treeOfClusters {{0, 1}} ∧ T ≠ treeOfClusters {{0, 2}} ∧
      T ≠ treeOfClusters {{0, 3}}) :
    τ.unrootedDist id T = 0 := by
  rw [SpeciesTree.unrootedDist]
  refine Finset.sum_eq_zero fun G _ => ?_
  split_ifs with hG
  · by_contra hne
    obtain ⟨l, hl, rfl⟩ := root_rootedDist_support τ hne
    have h := root_checkQ4_eq
    simp only [root_checkQ4, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      List.any_eq_true, beq_iff_eq] at h
    obtain ⟨hv, a, ha, hva, hs⟩ := h l hl
    have e : T = decF 4 (root_Q4code a) := by
      rw [← hG, ← decF_unrootL hv, (root_decF_eq_iff_famMask (valid_unrootL hv) hva).2 hs]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl
    · exact hT.1 (e.trans root_decF_Q4code_3)
    · exact hT.2.1 (e.trans root_decF_Q4code_5)
    · exact hT.2.2 (e.trans root_decF_Q4code_9)
  · rfl

/-- Source: vu_le2026_adr11, “ADR11/Rootings/Support.lean:468 ADR11.root_valid_of_binHierB”. -/
theorem root_valid_of_binHierB {n : ℕ} {l : List ℕ} (h : root_binHierB n l = true) :
    Valid n l := by
  simp only [root_binHierB, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1.1

/-- Source: vu_le2026_adr11, “ADR11/Rootings/Support.lean:477 ADR11.root_tableB”. -/
def root_tableB (n : ℕ) (Bs : List (List ℕ)) : Bool :=
  Bs.all (root_binHierB n) && decide (Bs.map root_famMask).Nodup &&
    (root_binEnum (n - 1) (2 ^ n - 1)).all fun l =>
      decide (Valid n l) && (Bs.map root_famMask).contains (root_famMask l)

/-- Source: vu_le2026_adr11, “ADR11/Rootings/Support.lean:482 ADR11.root_tableB_spec”. -/
theorem root_tableB_spec {n : ℕ} {Bs : List (List ℕ)} (h : root_tableB n Bs = true) :
    (∀ l ∈ Bs, IsHierarchy (decF n l) ∧ ∀ A ∈ decF n l, 2 ≤ #A →
      ∃ B ∈ decF n l, ∃ C ∈ decF n l, Disjoint B C ∧ B ∪ C = A) ∧
    (Bs.map (decF n)).Nodup ∧
    ∀ l ∈ root_binEnum (n - 1) (2 ^ n - 1), ∃ l' ∈ Bs, decF n l' = decF n l := by
  simp only [root_tableB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    List.contains_iff_mem, List.mem_map] at h
  obtain ⟨⟨hb, hp⟩, hc⟩ := h
  have hv : ∀ l ∈ Bs, Valid n l := fun l hl => root_valid_of_binHierB (hb l hl)
  refine ⟨fun l hl => root_isBinHier_of_binHierB (hb l hl), ?_, fun l hl => ?_⟩
  · rw [List.Nodup, List.pairwise_map] at hp ⊢
    refine hp.imp_of_mem fun ha hb' hab e => hab ?_
    exact (root_decF_eq_iff_famMask (hv _ ha) (hv _ hb')).1 e
  · obtain ⟨hvl, l', hl', hs⟩ := hc l hl
    exact ⟨l', hl', (root_decF_eq_iff_famMask (hv l' hl') hvl).2 hs⟩

/-- Source: vu_le2026_adr11, “ADR11/Rootings/Support.lean:498 ADR11.root_mem_Icc_iff_mem_range'”. -/
theorem root_mem_Icc_iff_mem_range' {j N : ℕ} : j ∈ Icc 1 N ↔ j ∈ List.range' 1 N := by
  rw [mem_Icc, List.mem_range'_1]
  omega

/-- Source: vu_le2026_adr11, “ADR11/Rootings/Support.lean:503 ADR11.root_table”. -/
theorem root_table {n : ℕ} (R : ℕ → Finset (Finset (Fin n))) (code : ℕ → List ℕ) (N : ℕ)
    (hR : ∀ j ∈ Icc 1 N, R j = decF n (code j))
    (hc : root_tableB n ((List.range' 1 N).map code) = true) :
    Set.InjOn R (Icc 1 N : Finset ℕ) ∧
      ∀ G : Finset (Finset (Fin n)),
        (∃ τ : SpeciesTree (Fin n), τ.clusters = G ∧ τ.IsBinary) ↔ ∃ j ∈ Icc 1 N, R j = G := by
  obtain ⟨hbin, hnd, hcomp⟩ := root_tableB_spec hc
  refine ⟨fun a ha b hb hab => ?_, fun G => ⟨?_, ?_⟩⟩
  · rw [Finset.mem_coe] at ha hb
    rw [hR a ha, hR b hb] at hab
    rw [List.map_map] at hnd
    exact List.inj_on_of_nodup_map hnd (root_mem_Icc_iff_mem_range'.1 ha)
      (root_mem_Icc_iff_mem_range'.1 hb) hab
  · rintro ⟨τ, rfl, hτ⟩
    obtain ⟨l, hl, e⟩ := root_binEnum_complete_univ (root_binOn_univ_of_isBinary τ hτ)
    obtain ⟨l', hl', e'⟩ := hcomp l hl
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hl'
    have hj' := root_mem_Icc_iff_mem_range'.2 hj
    exact ⟨j, hj', by rw [hR j hj', e', e]⟩
  · rintro ⟨j, hj, rfl⟩
    obtain ⟨hH, hb⟩ :=
      hbin (code j) (List.mem_map.2 ⟨j, root_mem_Icc_iff_mem_range'.1 hj, rfl⟩)
    rw [hR j hj]
    exact ⟨⟨decF n (code j), hH.1, hH.2.1, hH.2.2.1, hH.2.2.2, fun _ => 1, fun _ _ _ => one_pos⟩,
      rfl, hb⟩

/-- Source: vu_le2026_adr11, “ADR11/Rootings/Support.lean:529 ADR11.root_sum_filter”. -/
theorem root_sum_filter {α : Type*} (L : List α) (p : α → Bool) (g : α → ℝ) :
    ((L.filter p).map g).sum = (L.map fun j => if p j = true then g j else 0).sum := by
  induction L with
  | nil => simp
  | cons a L ih => by_cases h : p a = true <;> simp [h, ih]

/-- Source: vu_le2026_adr11, “ADR11/Rootings/Support.lean:537 ADR11.root_u_eq_sum”. -/
theorem root_u_eq_sum (σ : SpeciesTree (Fin 5)) (R : ℕ → Finset (Finset (Fin 5)))
    (code : ℕ → List ℕ) (N : ℕ) (hR : ∀ j ∈ Icc 1 N, R j = decF 5 (code j))
    (hc : root_tableB 5 ((List.range' 1 N).map code) = true) {i : ℕ} (hi : i ∈ Icc 1 15)
    {js : List ℕ}
    (hjs : (List.range' 1 N).filter
      (fun j => root_famMask (unrootL 5 (code j)) == root_famMask (root_T5code i)) = js) :
    u σ i = (js.map fun j => σ.rootedDist id (R j)).sum := by
  obtain ⟨hbin, hnd, hcomp⟩ := root_tableB_spec hc
  rw [u, root_unrootedDist_eq_sum σ _ hcomp hnd, List.map_map, ← hjs, root_sum_filter]
  congr 1
  refine List.map_congr_left fun j hj => ?_
  have hj' := root_mem_Icc_iff_mem_range'.2 hj
  have hv : Valid 5 (code j) :=
    root_valid_of_binHierB (List.all_eq_true.1 (by
      simp only [root_tableB, Bool.and_eq_true] at hc; exact hc.1.1) _
        (List.mem_map.2 ⟨j, hj, rfl⟩))
  have e : unroot (decF 5 (code j)) = T5 i ↔
      (root_famMask (unrootL 5 (code j)) == root_famMask (root_T5code i)) = true := by
    rw [← decF_unrootL hv, ← root_decF_T5code hi, beq_iff_eq]
    exact root_decF_eq_iff_famMask (valid_unrootL hv) (root_valid_T5code hi)
  exact if_congr e (by rw [hR j hj']) rfl

end Rhone.ADR11
