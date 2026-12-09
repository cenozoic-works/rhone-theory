/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Dynamics.PedigreeGeneDrop

/-! # X-linked gene dropping on a finite XY pedigree -/

@[expose] public section

namespace Rhone.Combinatorics

open Dynamics.MendelianIBD Finset Pedigree

structure XPedigree (n : ℕ) extends Pedigree n where
  female : Fin n → Bool
  sexes : ∀ i p, parents i = some p → female p.1 = false ∧ female p.2 = true

namespace XPedigree

variable {n : ℕ}

def drop (P : XPedigree n) (ω : Fin n × Fin 2 → Fin 2) (i : Fin n) :
    Fin 2 → Fin n × Fin 2 :=
  match _h : P.parents i with
  | none => fun c => (i, if P.female i then c else 0)
  | some p => fun c => if P.female i && c == 0 then P.drop ω p.1 0
      else P.drop ω p.2 (ω (i, 1))
termination_by i.val
decreasing_by
  · exact (P.parents_lt _ _ (by assumption)).1
  · exact (P.parents_lt _ _ (by assumption)).2

theorem drop_founder (P : XPedigree n) (ω : Fin n × Fin 2 → Fin 2) {i : Fin n}
    (hi : P.parents i = none) : P.drop ω i = fun c => (i, if P.female i then c else 0) := by
  rw [drop]
  split
  · rfl
  · next p h => rw [hi] at h; cases h

theorem drop_of_parents (P : XPedigree n) (ω : Fin n × Fin 2 → Fin 2)
    {i : Fin n} {p : Fin n × Fin n} (hi : P.parents i = some p) (c : Fin 2) :
    P.drop ω i c = if P.female i && c == 0 then P.drop ω p.1 0
      else P.drop ω p.2 (ω (i, 1)) := by
  have hfun : P.drop ω i = (fun c => if P.female i && c == 0 then P.drop ω p.1 0
      else P.drop ω p.2 (ω (i, 1))) := by
    rw [drop]
    split
    · next h => rw [hi] at h; cases h
    · next q h =>
      rw [hi] at h
      cases h
      rfl
  rw [hfun]

theorem drop_male (P : XPedigree n) (ω : Fin n × Fin 2 → Fin 2)
    {i : Fin n} (hi : P.female i = false) (c : Fin 2) :
    P.drop ω i c = P.drop ω i 0 := by
  cases h : P.parents i with
  | none => simp [drop_founder P ω h, hi]
  | some p => simp [drop_of_parents P ω h, hi]

private theorem drop_congr (P : XPedigree n) {ω ω' : Fin n × Fin 2 → Fin 2} (i : Fin n)
    (h : ∀ k, k ≤ i → ∀ t, ω (k, t) = ω' (k, t)) : P.drop ω i = P.drop ω' i := by
  induction i using WellFoundedLT.induction with
  | _ i ih =>
    cases hi : P.parents i with
    | none => rw [drop_founder P ω hi, drop_founder P ω' hi]
    | some p =>
      have hp := P.parents_lt i p hi
      funext c
      rw [drop_of_parents P ω hi, drop_of_parents P ω' hi,
        ih p.1 hp.1 fun k hk t => h k (hk.trans hp.1.le) t,
        ih p.2 hp.2 fun k hk t => h k (hk.trans hp.2.le) t, h i le_rfl 1]

private theorem drop_fst_le (P : XPedigree n) (ω : Fin n × Fin 2 → Fin 2) (i : Fin n)
    (c : Fin 2) : (P.drop ω i c).1 ≤ i := by
  induction i using WellFoundedLT.induction generalizing c with
  | _ i ih =>
    cases hi : P.parents i with
    | none => rw [drop_founder P ω hi]
    | some p =>
      have hp := P.parents_lt i p hi
      rw [drop_of_parents P ω hi]
      split
      · exact (ih p.1 hp.1 _).trans hp.1.le
      · exact (ih p.2 hp.2 _).trans hp.2.le

private def swapMaternal (j : Fin n) (ω : Fin n × Fin 2 → Fin 2) :=
  Function.update ω (j, 1) (ω (j, 1) + 1)

private theorem swapMaternal_involutive (j : Fin n) : Function.Involutive (swapMaternal j) := by
  intro ω
  funext y
  by_cases h : y = (j, 1)
  · subst y
    have h₂ : ∀ b : Fin 2, b + 1 + 1 = b := by decide
    simp [swapMaternal, h₂]
  · simp [swapMaternal, h]

private theorem drop_swap (P : XPedigree n) {j q : Fin n} (hq : q < j)
    (ω : Fin n × Fin 2 → Fin 2) : P.drop (swapMaternal j ω) q = P.drop ω q := by
  apply drop_congr
  intro k hk t
  have hkj : k ≠ j := ne_of_lt (hk.trans_lt hq)
  simp [swapMaternal, Prod.mk.injEq, hkj]

private theorem maternal_average (P : XPedigree n) {j m : Fin n} (hm : m < j)
    (h : (Fin n × Fin 2 → Fin 2) → Fin n × Fin 2 → ℝ)
    (hh : ∀ ω lab, h (swapMaternal j ω) lab = h ω lab) :
    ∑ ω, geneDropWeight n ω * h ω (P.drop ω m (ω (j, 1))) =
      ∑ ω, geneDropWeight n ω * ((h ω (P.drop ω m 0) + h ω (P.drop ω m 1)) / 2) := by
  have hflip : ∑ ω, geneDropWeight n ω * h ω (P.drop ω m (ω (j, 1))) =
      ∑ ω, geneDropWeight n ω * h ω (P.drop ω m (ω (j, 1) + 1)) := by
    rw [← Equiv.sum_comp (swapMaternal_involutive j).toPerm
      (fun ω => geneDropWeight n ω * h ω (P.drop ω m (ω (j, 1))))]
    refine sum_congr rfl fun ω _ => ?_
    change geneDropWeight n (swapMaternal j ω) *
      h (swapMaternal j ω) (P.drop (swapMaternal j ω) m ((swapMaternal j ω) (j, 1))) = _
    rw [hh, drop_swap P hm]
    simp [swapMaternal, geneDropWeight]
  have havg : (∑ ω, geneDropWeight n ω * h ω (P.drop ω m (ω (j, 1)))) =
      ((∑ ω, geneDropWeight n ω * h ω (P.drop ω m (ω (j, 1)))) +
        ∑ ω, geneDropWeight n ω * h ω (P.drop ω m (ω (j, 1) + 1))) / 2 := by
    rw [← hflip]
    ring
  rw [havg, ← Finset.sum_add_distrib, Finset.sum_div]
  refine sum_congr rfl fun ω _ => ?_
  have htwo (f : Fin 2 → ℝ) : ∀ b, f b + f (b + 1) = f 0 + f 1 := by
    intro b
    fin_cases b
    · rfl
    · exact add_comm _ _
  have ht := htwo (fun c => h ω (P.drop ω m c)) (ω (j, 1))
  rw [← mul_add]
  change h ω (P.drop ω m (ω (j, 1))) + h ω (P.drop ω m (ω (j, 1) + 1)) =
    h ω (P.drop ω m 0) + h ω (P.drop ω m 1) at ht
  rw [ht]
  ring

noncomputable def kinship (P : XPedigree n) (i j : Fin n) : ℝ :=
  founderKinship (geneDropWeight n) (fun ω => P.drop ω i) (fun ω => P.drop ω j)

noncomputable def femaleIbd (P : XPedigree n) (i : Fin n) (_hi : P.female i = true) : ℝ :=
  founderIbd (geneDropWeight n) (fun ω => P.drop ω i)

private noncomputable def matchLabel (X : Fin 2 → Fin n × Fin 2) (a : Fin n × Fin 2) : ℝ :=
  ((if X 0 = a then 1 else 0) + (if X 1 = a then 1 else 0)) / 2

private theorem kinship_eq_avg (P : XPedigree n) (i j : Fin n) :
    P.kinship i j = ∑ ω, geneDropWeight n ω *
      ((matchLabel (P.drop ω i) (P.drop ω j 0) + matchLabel (P.drop ω i) (P.drop ω j 1)) / 2) := by
  unfold kinship founderKinship matchLabel
  refine sum_congr rfl fun ω _ => ?_
  simp only [Fin.sum_univ_two]
  ring

theorem kinship_comm (P : XPedigree n) (i j : Fin n) : P.kinship i j = P.kinship j i :=
  founderKinship_comm _ _ _

theorem kinship_male_self (P : XPedigree n) {i : Fin n} (hi : P.female i = false) :
    P.kinship i i = 1 := by
  rw [kinship_eq_avg]
  have h (ω : Fin n × Fin 2 → Fin 2) : P.drop ω i 1 = P.drop ω i 0 := drop_male P ω hi 1
  simp_rw [h, matchLabel]
  simp_rw [h]
  norm_num
  exact geneDropWeight_sum n

theorem kinship_female_self (P : XPedigree n) {i : Fin n} (hi : P.female i = true) :
    P.kinship i i = (1 + P.femaleIbd i hi) / 2 :=
  founderKinship_self _ _ (geneDropWeight_sum n)

theorem kinship_of_lt_founder (P : XPedigree n) {i j : Fin n} (hij : i < j)
    (hj : P.parents j = none) : P.kinship i j = 0 := by
  have hne (ω : Fin n × Fin 2 → Fin 2) (a b : Fin 2) : P.drop ω i a ≠ P.drop ω j b := by
    intro h
    have hle := drop_fst_le P ω i a
    rw [h, drop_founder P ω hj] at hle
    exact (not_le.mpr hij hle).elim
  rw [kinship_eq_avg]
  refine Finset.sum_eq_zero fun ω _ => ?_
  simp [matchLabel, hne]

theorem kinship_of_lt_parents (P : XPedigree n) {i j : Fin n} {p : Fin n × Fin n}
    (hij : i < j) (hj : P.parents j = some p) :
    P.kinship i j = if P.female j then (P.kinship i p.1 + P.kinship i p.2) / 2
      else P.kinship i p.2 := by
  have hp := P.parents_lt j p hj
  have hf := (P.sexes j p hj).1
  let g ω lab := matchLabel (P.drop ω i) lab
  have hg (ω : Fin n × Fin 2 → Fin 2) (lab : Fin n × Fin 2) :
      g (swapMaternal j ω) lab = g ω lab := by
    simp only [g, drop_swap P hij]
  have hm := maternal_average P hp.2 g hg
  rw [← kinship_eq_avg P i p.2] at hm
  have hfather : (∑ ω, geneDropWeight n ω * g ω (P.drop ω p.1 0)) = P.kinship i p.1 := by
    rw [kinship_eq_avg]
    refine sum_congr rfl fun ω _ => ?_
    simp only [drop_male P ω hf 1, g]
    ring
  cases hsex : P.female j with
  | false =>
    rw [kinship_eq_avg]
    simp only [drop_of_parents P _ hj, hsex, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    rw [← hm]
    refine sum_congr rfl fun ω _ => ?_
    unfold g
    ring
  | true =>
    have hsum : P.kinship i j =
        ((∑ ω, geneDropWeight n ω * g ω (P.drop ω p.1 0)) +
          ∑ ω, geneDropWeight n ω * g ω (P.drop ω p.2 (ω (j, 1)))) / 2 := by
      rw [kinship_eq_avg, ← Finset.sum_add_distrib, Finset.sum_div]
      refine sum_congr rfl fun ω _ => ?_
      simp only [drop_of_parents P _ hj, hsex, Bool.true_and, beq_self_eq_true,
        show ((1 : Fin 2) == 0) = false by decide, Bool.false_eq_true, ↓reduceIte, g]
      ring
    simpa [hfather, hm] using hsum

theorem femaleIbd_founder (P : XPedigree n) {j : Fin n} (hf : P.female j = true)
    (hj : P.parents j = none) : P.femaleIbd j hf = 0 := by
  unfold femaleIbd founderIbd
  simp [drop_founder P _ hj, hf]

theorem femaleIbd_of_parents (P : XPedigree n) {j : Fin n} {p : Fin n × Fin n}
    (hf : P.female j = true) (hj : P.parents j = some p) :
    P.femaleIbd j hf = P.kinship p.1 p.2 := by
  have hlt := P.parents_lt j p hj
  have hm := (P.sexes j p hj).1
  let g (ω : Fin n × Fin 2 → Fin 2) (lab : Fin n × Fin 2) : ℝ :=
    if P.drop ω p.1 0 = lab then 1 else 0
  have hg (ω : Fin n × Fin 2 → Fin 2) (lab : Fin n × Fin 2) :
      g (swapMaternal j ω) lab = g ω lab := by
    simp only [g, drop_swap P hlt.1]
  have h := maternal_average P hlt.2 g hg
  unfold femaleIbd founderIbd
  simp only [drop_of_parents P _ hj, hf, Bool.true_and, beq_self_eq_true,
    show ((1 : Fin 2) == 0) = false by decide, Bool.false_eq_true, ↓reduceIte]
  change _ = P.kinship p.1 p.2
  rw [h, kinship_eq_avg]
  apply sum_congr rfl
  intro ω _
  simp only [g, matchLabel, drop_male P ω hm 1]
  ring

theorem femaleIbd_maternalHalfSibLoop (P : XPedigree n) {b c d e : Fin n}
    {pc pd : Fin n × Fin n} (hc : P.parents c = some pc) (hd : P.parents d = some pd)
    (he : P.parents e = some (d, c)) (hbc : pc.2 = b) (hbd : pd.2 = b)
    (hcd : c < d) (hf_e : P.female e = true) (hu : P.kinship b pc.1 = 0) :
    P.femaleIbd e hf_e = (1 + P.femaleIbd b ((hbc ▸ (P.sexes c pc hc).2))) / 4 := by
  have hb_lt : b < c := hbc ▸ (P.parents_lt c pc hc).2
  have hb_female : P.female b = true := hbc ▸ (P.sexes c pc hc).2
  have hc_female : P.female c = true := (P.sexes e (d, c) he).2
  have hd_male : P.female d = false := (P.sexes e (d, c) he).1
  have h1 := P.kinship_of_lt_parents hcd hd
  rw [hd_male, hbd] at h1
  have h2 := P.kinship_of_lt_parents hb_lt hc
  rw [hc_female, hu, hbc, P.kinship_female_self hb_female] at h2
  rw [P.femaleIbd_of_parents hf_e he, P.kinship_comm d c, h1, P.kinship_comm c b, h2]
  simp
  ring

def figureParents : Fin 10 → Option (Fin 10 × Fin 10) :=
  ![none, none, none, some (1, 0), some (2, 0), some (4, 3), none,
    some (6, 5), some (4, 5), some (8, 7)]

def figureFemale : Fin 10 → Bool :=
  ![true, false, false, true, false, true, false, true, false, true]

def felsensteinFigure54 : XPedigree 10 where
  parents := figureParents
  parents_lt i p hi := by
    fin_cases i
    all_goals
      simp [figureParents, -Prod.mk.injEq] at hi <;> subst p <;> decide
  female := figureFemale
  sexes i p hi := by
    fin_cases i
    all_goals
      simp [figureParents, -Prod.mk.injEq] at hi <;> subst p <;> decide

theorem felsensteinFigure54_inner :
    felsensteinFigure54.femaleIbd 5 (by decide) = 1/4 := by
  let P := felsensteinFigure54
  have hu : P.kinship 0 1 = 0 := P.kinship_of_lt_founder (by decide) (by decide)
  have h := P.femaleIbd_maternalHalfSibLoop
    (b := 0) (c := 3) (d := 4) (e := 5) (pc := (1, 0)) (pd := (2, 0))
    (by decide) (by decide) (by decide) rfl rfl (by decide) (by decide) hu
  rw [P.femaleIbd_founder (j := 0) (by decide) (by decide)] at h
  simpa using h

theorem felsensteinFigure54_outer :
    felsensteinFigure54.femaleIbd 9 (by decide) = 5/16 := by
  let P := felsensteinFigure54
  have hu : P.kinship 5 6 = 0 := P.kinship_of_lt_founder (by decide) (by decide)
  have h := P.femaleIbd_maternalHalfSibLoop
    (b := 5) (c := 7) (d := 8) (e := 9) (pc := (6, 5)) (pd := (4, 5))
    (by decide) (by decide) (by decide) rfl rfl (by decide) (by decide) hu
  rw [show P.femaleIbd 5 (by decide) = 1/4 from felsensteinFigure54_inner] at h
  norm_num at h ⊢
  exact h

end XPedigree
end Rhone.Combinatorics
