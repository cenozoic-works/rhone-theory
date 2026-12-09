/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.SmcPrime.TreeMRCAClades
public import Rhone.Coalescent.SmcPrime.RegraftMeas

/-! # Canonical clade intervals from a finite pairwise MRCA table -/

@[expose] public section
namespace Rhone.Coalescent.SmcPrime

open MeasureTheory Finset IntervalProcess
open scoped ENNReal

abbrev PairMRCATable (N : ℕ) := Fin N → Fin N → ℝ≥0∞

noncomputable def mrcaCladeBirth {N : ℕ} (d : PairMRCATable N) (c : Finset (Fin N)) : ℝ≥0∞ :=
  ⨆ i, ⨆ j, if i ∈ c ∧ j ∈ c then d i j else 0

noncomputable def mrcaCladeDeath {N : ℕ} (d : PairMRCATable N) (c : Finset (Fin N)) : ℝ≥0∞ :=
  ⨅ i, ⨅ j, if i ∈ c ∧ j ∉ c then d i j else ⊤

theorem measurable_mrcaCladeBirth {N : ℕ} (c : Finset (Fin N)) :
    Measurable (fun d : PairMRCATable N => mrcaCladeBirth d c) := by
  unfold mrcaCladeBirth
  refine Measurable.iSup fun i => Measurable.iSup fun j => ?_
  split_ifs
  · exact (measurable_pi_apply j).comp (measurable_pi_apply i)
  · exact measurable_const

theorem measurable_mrcaCladeDeath {N : ℕ} (c : Finset (Fin N)) :
    Measurable (fun d : PairMRCATable N => mrcaCladeDeath d c) := by
  unfold mrcaCladeDeath
  refine Measurable.iInf fun i => Measurable.iInf fun j => ?_
  split_ifs
  · exact (measurable_pi_apply j).comp (measurable_pi_apply i)
  · exact measurable_const

private theorem same_clade_of_member {N : ℕ} (T : Tree N) (hc : TreeChronology T)
    {q : ℝ} (hq : 0 ≤ q) {c c' : Finset (Fin N)}
    (hmc : c ∈ timeClades T q) (hmc' : c' ∈ timeClades T q)
    {i : Fin N} (hi : i ∈ c) (hi' : i ∈ c') : c = c' := by
  by_contra h
  exact Finset.disjoint_left.mp ((hc.1 q hq).2.2 c hmc c' hmc' h) hi hi'

theorem mem_timeClades_iff_mrca_interval {N : ℕ} (T : Tree N) (hn : TreeNormalized T)
    (hp : TreeNonnegative T) (hc : TreeChronology T) {c : Finset (Fin N)}
    (hne : c.Nonempty) {q : ℝ} (hq : 0 ≤ q) :
    c ∈ timeClades T q ↔
      mrcaCladeBirth (treePairMRCA T) c ≤ ENNReal.ofReal q ∧
        ENNReal.ofReal q < mrcaCladeDeath (treePairMRCA T) c := by
  classical
  constructor
  · intro hm
    constructor
    · apply iSup_le fun i => iSup_le fun j => ?_
      split_ifs with h
      · exact (treePairMRCA_le_iff_timeClades T hn hp hc q hq i j).2 ⟨c,hm,h.1,h.2⟩
      · exact zero_le
    · unfold mrcaCladeDeath
      rw [← Finset.inf_univ_eq_iInf, Finset.lt_inf_iff] <;> try exact ENNReal.ofReal_lt_top
      intro i _
      rw [← Finset.inf_univ_eq_iInf, Finset.lt_inf_iff] <;> try exact ENNReal.ofReal_lt_top
      intro j _
      split_ifs with h
      · refine lt_of_not_ge fun hle => ?_
        obtain ⟨e,he,hi,hj⟩ := (treePairMRCA_le_iff_timeClades T hn hp hc q hq i j).1 hle
        exact h.2 ((same_clade_of_member T hc hq hm he h.1 hi) ▸ hj)
      · exact ENNReal.ofReal_lt_top
  · rintro ⟨hlo,hhi⟩
    obtain ⟨i,hi⟩ := hne
    obtain ⟨e,he,hei⟩ := (hc.1 q hq).2.1 i
    suffices c = e by rwa [this]
    ext j
    constructor
    · intro hj
      have hle := le_trans (le_iSup_of_le i (le_iSup_of_le j (by
        simp [hi,hj] : treePairMRCA T i j ≤ _))) hlo
      obtain ⟨f,hf,hfi,hfj⟩ := (treePairMRCA_le_iff_timeClades T hn hp hc q hq i j).1 hle
      exact (same_clade_of_member T hc hq he hf hei hfi) ▸ hfj
    · intro hej
      by_contra hj
      have hlt := hhi.trans_le (iInf_le_of_le i (iInf_le_of_le j (by
        simp [hi,hj] : _ ≤ treePairMRCA T i j)))
      exact (not_le_of_gt hlt)
        ((treePairMRCA_le_iff_timeClades T hn hp hc q hq i j).2 ⟨e,he,hei,hej⟩)

theorem mrcaCladeBirth_ne_top {N : ℕ} {d : PairMRCATable N}
    (hd : ∀ i j, d i j ≠ ⊤) (c : Finset (Fin N)) : mrcaCladeBirth d c ≠ ⊤ := by
  classical
  rw [mrcaCladeBirth, ← Finset.sup_univ_eq_iSup]
  apply ne_of_lt
  rw [Finset.sup_lt_iff (by simp)]
  intro i _
  rw [← Finset.sup_univ_eq_iSup, Finset.sup_lt_iff (by simp)]
  intro j _
  split_ifs
  · exact lt_top_iff_ne_top.mpr (hd i j)
  · simp

theorem mrcaCladeDeath_ne_top {N : ℕ} {d : PairMRCATable N}
    (hd : ∀ i j, d i j ≠ ⊤) {c : Finset (Fin N)} (hc : c.Nonempty) (hproper : c ≠ univ) :
    mrcaCladeDeath d c ≠ ⊤ := by
  classical
  obtain ⟨i,hi⟩ := hc
  obtain ⟨j,_,hj⟩ := exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _,hproper⟩)
  apply ne_top_of_le_ne_top (hd i j)
  exact iInf_le_of_le i (iInf_le_of_le j (by simp [hi,hj]))

noncomputable def mrcaCladeLength {N : ℕ} (d : PairMRCATable N) (c : Finset (Fin N)) : ℝ :=
  if c = ∅ ∨ c = univ then 0
  else max 0 ((mrcaCladeDeath d c).toReal - (mrcaCladeBirth d c).toReal)

theorem measurable_mrcaCladeLength {N : ℕ} (c : Finset (Fin N)) :
    Measurable (fun d : PairMRCATable N => mrcaCladeLength d c) := by
  unfold mrcaCladeLength
  split_ifs
  · exact measurable_const
  · exact measurable_const.max
      ((measurable_mrcaCladeDeath c).ennreal_toReal.sub
        (measurable_mrcaCladeBirth c).ennreal_toReal)

noncomputable def canonicalMRCATree {N : ℕ} (d : PairMRCATable N) : Tree N :=
  ⟨Fintype.card (Finset (Fin N)), fun b =>
    let c := (Fintype.equivFin (Finset (Fin N))).symm b
    finiteBranch c (mrcaCladeBirth d c).toReal (mrcaCladeDeath d c).toReal⟩

theorem measurable_canonicalMRCATree (N : ℕ) : Measurable (canonicalMRCATree (N := N)) := by
  unfold canonicalMRCATree
  apply (measurable_sigma_mk (β := fun m => Fin m → Branch N) _).comp
  apply measurable_pi_iff.mpr
  intro b
  let c := (Fintype.equivFin (Finset (Fin N))).symm b
  exact (finiteBranch_measurable N).comp (measurable_const.prodMk
    ((measurable_mrcaCladeBirth c).ennreal_toReal.prodMk
      (measurable_mrcaCladeDeath c).ennreal_toReal))

theorem canonicalMRCATree_normalized {N : ℕ} (d : PairMRCATable N) :
    TreeNormalized (canonicalMRCATree d) := by
  intro b
  exact finite_branch_normalized _ _ _

theorem canonicalMRCATree_nonnegative {N : ℕ} (d : PairMRCATable N) :
    TreeNonnegative (canonicalMRCATree d) := by
  intro b
  exact ENNReal.toReal_nonneg

theorem canonicalMRCATree_branchLength {N : ℕ} (d : PairMRCATable N)
    (b : Fin (canonicalMRCATree d).1) :
    branchLength ((canonicalMRCATree d).2 b) =
      mrcaCladeLength d ((Fintype.equivFin (Finset (Fin N))).symm b) := by
  classical
  let c := (Fintype.equivFin (Finset (Fin N))).symm b
  let lo := (mrcaCladeBirth d c).toReal
  let hi := (mrcaCladeDeath d c).toReal
  change branchLength (finiteBranch c lo hi) = mrcaCladeLength d c
  by_cases h : c = ∅ ∨ c = univ
  · simp [finiteBranch, branchLength, mrcaCladeLength, h]
  · have hL : mrcaCladeLength d c = max 0 (hi - lo) := ite_eq_right h
    rw [hL]
    by_cases he : lo ≤ hi
    · simp [finiteBranch, branchLength, h, max_eq_right he]
    · have hn := sub_nonpos.mpr (le_of_not_ge he)
      simp [finiteBranch, branchLength, h, max_eq_left (le_of_not_ge he), max_eq_left hn]

private theorem aggregate_proper_clade_length {N : ℕ} (T : Tree N) (hn : TreeNormalized T)
    (hp : TreeNonnegative T) (hc : TreeChronology T) (hu : TreeActiveUnique T)
    {c : Finset (Fin N)} (hne : c.Nonempty) (hfull : c ≠ univ) :
    ∑ b ∈ (univ : Finset (Fin T.1)).filter (fun b => (T.2 b).1 = c),
      branchLength (T.2 b) = mrcaCladeLength (treePairMRCA T) c := by
  classical
  let S : Finset (Fin T.1) :=
    univ.filter fun b => (T.2 b).1 = c ∧ 0 < branchLength (T.2 b)
  let edge : Fin T.1 → Set ℝ := fun b => Set.Ico (T.2 b).2.1 (T.2 b).2.2
  let lo := (mrcaCladeBirth (treePairMRCA T) c).toReal
  let hi := (mrcaCladeDeath (treePairMRCA T) c).toReal
  have hlo : ENNReal.ofReal lo = mrcaCladeBirth (treePairMRCA T) c :=
    ENNReal.ofReal_toReal (mrcaCladeBirth_ne_top (treePairMRCA_ne_top T) c)
  have hhi : ENNReal.ofReal hi = mrcaCladeDeath (treePairMRCA T) c :=
    ENNReal.ofReal_toReal (mrcaCladeDeath_ne_top (treePairMRCA_ne_top T) hne hfull)
  have hmid (q : ℝ) (hq : 0 ≤ q) : c ∈ timeClades T q ↔ lo ≤ q ∧ q < hi := by
    rw [mem_timeClades_iff_mrca_interval T hn hp hc hne hq, ← hlo, ← hhi,
      ENNReal.ofReal_le_ofReal_iff hq, ENNReal.ofReal_lt_ofReal_iff_of_nonneg hq]
  have hs (b : Fin T.1) : b ∈ S ↔ (T.2 b).1 = c ∧ 0 < branchLength (T.2 b) := by simp [S]
  have hU : (⋃ b ∈ S, edge b) = Set.Ico lo hi := by
    ext q
    simp only [Set.mem_iUnion, Set.mem_Ico]
    constructor
    · rintro ⟨b,hb,hq⟩
      have hr := (hs b).mp hb
      have ha : BranchActive (T.2 b) q := ⟨hr.2,hq.1,hq.2⟩
      have hm := branch_active_time_clade T q b ha
      rw [hr.1] at hm
      exact (hmid q ((hp b).trans hq.1)).mp hm
    · rintro ⟨hl,hh⟩
      have hq : 0 ≤ q := ENNReal.toReal_nonneg.trans hl
      have hm := (hmid q hq).mpr ⟨hl,hh⟩
      have hr : ¬rootHeight T ≤ q := by
        intro h
        exact hfull (by simpa [timeClades,h] using hm)
      simp only [timeClades, ite_eq_right hr, mem_image] at hm
      obtain ⟨b,hb,hc'⟩ := hm
      have ha : BranchActive (T.2 b) q := by simpa [activeBranches, BranchActive] using hb
      exact ⟨b,(hs b).mpr ⟨hc',ha.1⟩,ha.2.1,ha.2.2⟩
  have hd : Set.PairwiseDisjoint (↑S) edge := by
    intro b hb b' hb' hne'
    apply Set.disjoint_left.2
    intro q hq hq'
    have hba : b ∈ activeBranches T q := by
      simpa [activeBranches, edge] using And.intro ((hs b).mp hb).2 hq
    have hba' : b' ∈ activeBranches T q := by
      simpa [activeBranches, edge] using And.intro ((hs b').mp hb').2 hq'
    exact hne' (hu q ((hp b).trans hq.1) _ hba _ hba'
      (((hs b).mp hb).1.trans ((hs b').mp hb').1.symm))
  have hmass := measure_biUnion_finset (μ := volume) hd (fun b _ => measurableSet_Ico)
  rw [hU, Real.volume_Ico] at hmass
  have hvol (b : Fin T.1) : volume (edge b) = ENNReal.ofReal (branchLength (T.2 b)) := by
    change volume (Set.Ico (T.2 b).2.1 (T.2 b).2.2) = _
    rw [Real.volume_Ico, branchLength, max_eq_right (sub_nonneg.mpr (hn b).1)]
    split_ifs with hb
    · rw [(hn b).2 hb, sub_self]
    · rfl
  simp_rw [hvol, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => branchLength_nonneg _)] at hmass
  have hL : mrcaCladeLength (treePairMRCA T) c = max 0 (hi - lo) :=
    ite_eq_right (not_or.mpr ⟨hne.ne_empty,hfull⟩)
  have hmax : ENNReal.ofReal (max 0 (hi - lo)) = ENNReal.ofReal (hi - lo) := by simp
  rw [← hmax, ← hL] at hmass
  have hnn : 0 ≤ mrcaCladeLength (treePairMRCA T) c := by
    rw [hL]
    exact le_max_left _ _
  have hsum : 0 ≤ ∑ b ∈ S, branchLength (T.2 b) :=
    sum_nonneg fun b _ => branchLength_nonneg (T.2 b)
  have he := ((ENNReal.ofReal_eq_ofReal_iff hnn hsum).mp hmass).symm
  rw [← he]
  have hS : S = ((univ : Finset (Fin T.1)).filter (fun b => (T.2 b).1 = c)).filter
      (fun b => 0 < branchLength (T.2 b)) := by ext b; simp [S]
  simp only [hS, sum_filter]
  refine sum_congr rfl fun b _ => ?_
  by_cases hb : 0 < branchLength (T.2 b)
  · simp [hb]
  · simp [le_antisymm (not_lt.mp hb) (branchLength_nonneg (T.2 b))]

theorem tree_length_by_clade_eq_mrcaCladeLength {N : ℕ} (T : Tree N) (hn : TreeNormalized T)
    (hp : TreeNonnegative T) (hc : TreeChronology T) (hu : TreeActiveUnique T)
    (c : Finset (Fin N)) :
    ∑ b ∈ (univ : Finset (Fin T.1)).filter (fun b => (T.2 b).1 = c),
      branchLength (T.2 b) = mrcaCladeLength (treePairMRCA T) c := by
  classical
  by_cases h : c = ∅ ∨ c = univ
  · rw [mrcaCladeLength, ite_eq_left h]
    apply sum_eq_zero
    intro i hi
    have he := (mem_filter.mp hi).2
    rw [branchLength, ite_eq_left (he.symm ▸ h)]
  · exact aggregate_proper_clade_length T hn hp hc hu
      (Finset.nonempty_iff_ne_empty.mpr (not_or.mp h).1) (not_or.mp h).2

theorem tree_length_by_clade_eq_of_treePairMRCA_eq {N : ℕ} (T U : Tree N)
    (hnT : TreeNormalized T) (hpT : TreeNonnegative T) (hcT : TreeChronology T)
    (huT : TreeActiveUnique T) (hnU : TreeNormalized U) (hpU : TreeNonnegative U)
    (hcU : TreeChronology U) (huU : TreeActiveUnique U)
    (he : treePairMRCA T = treePairMRCA U) (c : Finset (Fin N)) :
    ∑ b ∈ (univ : Finset (Fin T.1)).filter (fun b => (T.2 b).1 = c),
      branchLength (T.2 b) =
    ∑ b ∈ (univ : Finset (Fin U.1)).filter (fun b => (U.2 b).1 = c),
      branchLength (U.2 b) := by
  rw [tree_length_by_clade_eq_mrcaCladeLength T hnT hpT hcT huT,
    tree_length_by_clade_eq_mrcaCladeLength U hnU hpU hcU huU, he]

theorem tree_length_by_clade_predicate_eq_mrcaCladeLength {N : ℕ} (T : Tree N)
    (hn : TreeNormalized T) (hp : TreeNonnegative T) (hc : TreeChronology T)
    (hu : TreeActiveUnique T) (Q : Finset (Fin N) → Prop) [DecidablePred Q] :
    ∑ b ∈ univ.filter (fun b : Fin T.1 => Q (T.2 b).1), branchLength (T.2 b) =
    ∑ c ∈ univ.filter Q, mrcaCladeLength (treePairMRCA T) c := by
  classical
  rw [← sum_fiberwise_of_maps_to (g := fun b : Fin T.1 => (T.2 b).1)
    (fun b hb => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hb).2⟩)]
  apply sum_congr rfl
  intro c hc'
  rw [← tree_length_by_clade_eq_mrcaCladeLength T hn hp hc hu c]
  apply sum_congr
  · ext b
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨h.symm ▸ (mem_filter.mp hc').2,h⟩⟩
  · intros
    rfl

end Rhone.Coalescent.SmcPrime
