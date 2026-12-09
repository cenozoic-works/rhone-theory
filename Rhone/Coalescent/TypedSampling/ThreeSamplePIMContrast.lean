/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.TypedAncestralChain.Link
public import Rhone.Coalescent.TwoLocusGenealogy.Limit
public import Rhone.Coalescent.TypedAncestralChain.Kingman
public import Rhone.Coalescent.TwoLocusCountLumping

/-! # A three-chromosome two-locus mutation contrast -/

@[expose] public section
namespace Rhone.Coalescent.TypedAncestralChain

open Finset TwoLocusGenealogy

def tripleContrastInt (i : Fin 3) (a : Fin 4) : ℤ :=
  ![![1, 1, -1, -1], ![1, -1, 1, -1], ![1, -1, -1, 1]] i a

def tripleContrast (i : Fin 3) (a : Fin 4) : ℝ :=
  tripleContrastInt i a

private theorem sum_tripleContrastInt (S : Finset (Fin 3)) :
    (∑ a : Fin 4, ∏ i ∈ S, tripleContrastInt i a) = if S = ∅ ∨ S = univ then 4 else 0 := by
  revert S
  decide

theorem sum_tripleContrast (S : Finset (Fin 3)) :
    (∑ a : Fin 4, (1 / 4 : ℝ) * ∏ i ∈ S, tripleContrast i a) =
      if S = ∅ ∨ S = univ then 1 else 0 := by
  rw [← mul_sum]
  have h : (∑ a : Fin 4, ∏ i ∈ S, tripleContrast i a) =
      ((if S = ∅ ∨ S = univ then 4 else 0 : ℤ) : ℝ) := by
    unfold tripleContrast
    exact_mod_cast sum_tripleContrastInt S
  rw [h]
  split_ifs <;> norm_num

def assignedTripleContrast (τ : Fin 3 → Option (Fin 4)) : ℝ :=
  ∏ i, (τ i).elim 1 (tripleContrast i)

theorem assignedTripleContrast_setT (τ : Fin 3 → Option (Fin 4))
    (S : Finset (Fin 3)) (h : ∀ i ∈ S, τ i = none) (a : Fin 4) :
    assignedTripleContrast (setT τ S a) =
      assignedTripleContrast τ * ∏ i ∈ S, tripleContrast i a := by
  unfold assignedTripleContrast
  have hS : univ.filter (fun i => i ∈ S) = S := by ext i; simp
  conv_rhs => rw [← hS, prod_filter, ← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  by_cases hi : i ∈ S
  · simp [hi, h i hi]
  · simp [hi]

private theorem contrastMutationSum (τ : Fin 3 → Option (Fin 4))
    (S : Finset (Fin 3)) (hne : S.Nonempty) (h : ∀ i ∈ S, τ i = none) (v : ℝ) :
    (∑ a : Fin 4, (1 / 4 : ℝ) * (assignedTripleContrast (setT τ S a) * v)) =
      if S = univ then assignedTripleContrast τ * v else 0 := by
  simp_rw [assignedTripleContrast_setT τ S h]
  calc
    _ = (assignedTripleContrast τ * v) *
        (∑ a : Fin 4, (1 / 4 : ℝ) * ∏ i ∈ S, tripleContrast i a) := by
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    _ = _ := by
      rw [sum_tripleContrast]
      simp only [hne.ne_empty, false_or, mul_ite, mul_one, mul_zero]

def triplePIMContrastLift (ψ : Finset (Lin 3) → ℝ) (s : TSt 3 4 4) : ℝ :=
  assignedTripleContrast s.2.1 * assignedTripleContrast s.2.2 * ψ s.1

def triplePIMContrastStep (θA θB ρ : ℝ) (ψ : Finset (Lin 3) → ℝ)
    (L : Finset (Lin 3)) : ℝ :=
  stepArg ρ ψ L
    + θA * ∑ p ∈ carA L with p.1 = univ, ψ (mutAL L p)
    + θB * ∑ p ∈ carB L with p.2 = univ, ψ (mutBL L p)

theorem triplePIMContrastStep_eq_stepArg_of_active (θA θB ρ : ℝ)
    (ψ : Finset (Lin 3) → ℝ) {L : Finset (Lin 3)} (hL : WF L)
    (ha : 2 ≤ na L) (hb : 2 ≤ nb L) :
    triplePIMContrastStep θA θB ρ ψ L = stepArg ρ ψ L := by
  classical
  have hA (p : Lin 3) (hp : p ∈ carA L) : p.1 ≠ univ := by
    intro he
    have hcar : carA L = {p} := by
      ext q
      simp only [mem_singleton]
      refine ⟨fun hq => ?_, fun hq => hq.symm ▸ hp⟩
      by_contra hn
      obtain ⟨i,hi⟩ := (mem_carA.mp hq).2
      exact (Finset.disjoint_left.mp (hL.disjA q (mem_carA.mp hq).1 p (mem_carA.mp hp).1 hn))
        hi (he.symm ▸ mem_univ i)
    change 2 ≤ (carA L).card at ha
    rw [hcar, card_singleton] at ha
    omega
  have hB (p : Lin 3) (hp : p ∈ carB L) : p.2 ≠ univ := by
    intro he
    have hcar : carB L = {p} := by
      ext q
      simp only [mem_singleton]
      refine ⟨fun hq => ?_, fun hq => hq.symm ▸ hp⟩
      by_contra hn
      obtain ⟨i,hi⟩ := (mem_carB.mp hq).2
      exact (Finset.disjoint_left.mp (hL.disjB q (mem_carB.mp hq).1 p (mem_carB.mp hp).1 hn))
        hi (he.symm ▸ mem_univ i)
    change 2 ≤ (carB L).card at hb
    rw [hcar, card_singleton] at hb
    omega
  have hAz : (carA L).filter (fun p => p.1 = univ) = ∅ :=
    filter_eq_empty_iff.mpr hA
  have hBz : (carB L).filter (fun p => p.2 = univ) = ∅ :=
    filter_eq_empty_iff.mpr hB
  simp [triplePIMContrastStep, hAz, hBz]

theorem stepT_triplePIMContrastLift (θA θB ρ : ℝ)
    (ψ : Finset (Lin 3) → ℝ) (s : TSt 3 4 4) (hs : WFT s) :
    stepT θA θB ρ (fun _ => 1 / 4) (fun _ => 1 / 4) (triplePIMContrastLift ψ) s =
      assignedTripleContrast s.2.1 * assignedTripleContrast s.2.2 *
        triplePIMContrastStep θA θB ρ ψ s.1 := by
  classical
  let C := assignedTripleContrast s.2.1 * assignedTripleContrast s.2.2
  have hA (p : Lin 3) (hp : p ∈ carA s.1) :
      (∑ i : Fin 4, (1 / 4 : ℝ) *
        triplePIMContrastLift ψ (mutAL s.1 p, setT s.2.1 p.1 i, s.2.2)) =
        if p.1 = univ then C * ψ (mutAL s.1 p) else 0 := by
    obtain ⟨hmem,hne⟩ := mem_carA.mp hp
    have hnone (i : Fin 3) (hi : i ∈ p.1) : s.2.1 i = none :=
      (hs.resA i).2 (mem_coverA.mpr ⟨p,hmem,hi⟩)
    simpa [triplePIMContrastLift, C, mul_assoc] using
      contrastMutationSum s.2.1 p.1 hne hnone (assignedTripleContrast s.2.2 * ψ (mutAL s.1 p))
  have hB (p : Lin 3) (hp : p ∈ carB s.1) :
      (∑ j : Fin 4, (1 / 4 : ℝ) *
        triplePIMContrastLift ψ (mutBL s.1 p, s.2.1, setT s.2.2 p.2 j)) =
        if p.2 = univ then C * ψ (mutBL s.1 p) else 0 := by
    obtain ⟨hmem,hne⟩ := mem_carB.mp hp
    have hnone (i : Fin 3) (hi : i ∈ p.2) : s.2.2 i = none :=
      (hs.resB i).2 (mem_coverB.mpr ⟨p,hmem,hi⟩)
    simpa [triplePIMContrastLift, C, mul_comm (assignedTripleContrast s.2.1),
      mul_assoc] using
      contrastMutationSum s.2.2 p.2 hne hnone (assignedTripleContrast s.2.1 * ψ (mutBL s.1 p))
  have hLA :
      (∑ p ∈ carA s.1, ∑ i : Fin 4, (1 / 4 : ℝ) *
        triplePIMContrastLift ψ (mutAL s.1 p, setT s.2.1 p.1 i, s.2.2)) =
        C * ∑ p ∈ carA s.1 with p.1 = univ, ψ (mutAL s.1 p) := by
    rw [sum_filter, mul_sum]
    refine sum_congr rfl fun p hp => (hA p hp).trans ?_
    split_ifs <;> simp
  have hLB :
      (∑ p ∈ carB s.1, ∑ j : Fin 4, (1 / 4 : ℝ) *
        triplePIMContrastLift ψ (mutBL s.1 p, s.2.1, setT s.2.2 p.2 j)) =
        C * ∑ p ∈ carB s.1 with p.2 = univ, ψ (mutBL s.1 p) := by
    rw [sum_filter, mul_sum]
    refine sum_congr rfl fun p hp => (hB p hp).trans ?_
    split_ifs <;> simp
  unfold stepT triplePIMContrastStep stepArg
  rw [hLA, hLB]
  simp only [triplePIMContrastLift, ← mul_sum]
  change C * _ + θA * (C * _) + θB * (C * _) + ρ * (C * _) = _
  ring

def tripleContrastWeight (w : (Fin 3 → Fin 4) × (Fin 3 → Fin 4)) : ℝ :=
  (∏ i, tripleContrast i (w.1 i)) * (∏ i, tripleContrast i (w.2 i))

noncomputable def triplePIMContrastIterate (θA θB ρ : ℝ) : ℕ → Finset (Lin 3) → ℝ
  | 0, L => if L = ∅ then 1 else 0
  | k + 1, L => if 0 < dtot θA θB ρ L then
      triplePIMContrastStep θA θB ρ (triplePIMContrastIterate θA θB ρ k) L / dtot θA θB ρ L
    else if L = ∅ then 1 else 0

private theorem tripleTerminalSum (s : TSt 3 4 4) (hs : WFT s) :
    (∑ w, tripleContrastWeight w * (if s.1 = ∅ ∧ Fits w.1 w.2 s then 1 else 0)) =
      triplePIMContrastLift (fun L => if L = ∅ then 1 else 0) s := by
  classical
  by_cases he : s.1 = ∅
  · have hA (i : Fin 3) : ∃ a, s.2.1 i = some a := by
      cases h : s.2.1 i with
      | none => simpa [he] using (hs.resA i).1 h
      | some a => exact ⟨a,rfl⟩
    have hB (i : Fin 3) : ∃ a, s.2.2 i = some a := by
      cases h : s.2.2 i with
      | none => simpa [he] using (hs.resB i).1 h
      | some a => exact ⟨a,rfl⟩
    let v : (Fin 3 → Fin 4) × (Fin 3 → Fin 4) :=
      (fun i => (hA i).choose, fun i => (hB i).choose)
    have hfits (w : (Fin 3 → Fin 4) × (Fin 3 → Fin 4)) : Fits w.1 w.2 s ↔ w = v := by
      rw [fits_iff_eq hs he]
      constructor
      · rintro ⟨h1,h2⟩
        exact Prod.ext (funext fun i => Option.some.inj ((h1 i).symm.trans (hA i).choose_spec))
          (funext fun i => Option.some.inj ((h2 i).symm.trans (hB i).choose_spec))
      · rintro rfl
        exact ⟨fun i => (hA i).choose_spec, fun i => (hB i).choose_spec⟩
    have htail : triplePIMContrastLift (fun L => if L = ∅ then 1 else 0) s =
        tripleContrastWeight v := by
      unfold triplePIMContrastLift tripleContrastWeight
      simp only [ite_eq_left he, mul_one]
      congr 1
      · unfold assignedTripleContrast
        exact prod_congr rfl fun i _ => by rw [(hA i).choose_spec]; rfl
      · unfold assignedTripleContrast
        exact prod_congr rfl fun i _ => by rw [(hB i).choose_spec]; rfl
    rw [htail]
    simp only [he, true_and, hfits, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ,
      ↓reduceIte]
  · simp [he, triplePIMContrastLift]

theorem weighted_hitNT_eq_triplePIMContrastIterate (θA θB ρ : ℝ) (k : ℕ)
    (s : TSt 3 4 4) (hs : WFT s) :
    (∑ w, tripleContrastWeight w * hitNT w.1 w.2 θA θB ρ (fun _ => 1 / 4)
      (fun _ => 1 / 4) k s) =
      triplePIMContrastLift (triplePIMContrastIterate θA θB ρ k) s := by
  induction k generalizing s with
  | zero =>
    simpa only [hitNT_zero, triplePIMContrastIterate] using tripleTerminalSum s hs
  | succ k ih =>
    by_cases hd : 0 < dtot θA θB ρ s.1
    · let H (t : TSt 3 4 4) := ∑ w, tripleContrastWeight w *
        hitNT w.1 w.2 θA θB ρ (fun _ => 1 / 4) (fun _ => 1 / 4) k t
      let τ := triplePIMContrastLift (triplePIMContrastIterate θA θB ρ k)
      have hstep : stepT θA θB ρ (fun _ => 1 / 4) (fun _ => 1 / 4) H s =
          stepT θA θB ρ (fun _ => 1 / 4) (fun _ => 1 / 4) τ s := by
        have hc : (∑ p ∈ s.1, ∑ q ∈ s.1.erase p, H (coalL s.1 p q, s.2.1, s.2.2)) =
            ∑ p ∈ s.1, ∑ q ∈ s.1.erase p, τ (coalL s.1 p q, s.2.1, s.2.2) :=
          sum_congr rfl fun p hp => sum_congr rfl fun q hq => ih _ (hs.coal hp hq)
        have ha : (∑ p ∈ carA s.1, ∑ a : Fin 4, (1 / 4 : ℝ) *
            H (mutAL s.1 p, setT s.2.1 p.1 a, s.2.2)) =
            ∑ p ∈ carA s.1, ∑ a : Fin 4, (1 / 4 : ℝ) *
            τ (mutAL s.1 p, setT s.2.1 p.1 a, s.2.2) :=
          sum_congr rfl fun _ hp => sum_congr rfl fun a _ =>
            congrArg ((1 / 4 : ℝ) * ·) (ih _ (hs.mutA (mem_carA.mp hp).1 a))
        have hb : (∑ p ∈ carB s.1, ∑ a : Fin 4, (1 / 4 : ℝ) *
            H (mutBL s.1 p, s.2.1, setT s.2.2 p.2 a)) =
            ∑ p ∈ carB s.1, ∑ a : Fin 4, (1 / 4 : ℝ) *
            τ (mutBL s.1 p, s.2.1, setT s.2.2 p.2 a) :=
          sum_congr rfl fun _ hp => sum_congr rfl fun a _ =>
            congrArg ((1 / 4 : ℝ) * ·) (ih _ (hs.mutB (mem_carB.mp hp).1 a))
        have hr : (∑ p ∈ carC s.1, H (recL s.1 p, s.2.1, s.2.2)) =
            ∑ p ∈ carC s.1, τ (recL s.1 p, s.2.1, s.2.2) :=
          sum_congr rfl fun _ hp =>
            ih _ (hs.recomb (mem_carC.mp hp).1 (mem_carC.mp hp).2.1 (mem_carC.mp hp).2.2)
        rw [stepT,stepT,hc,ha,hb,hr]
      calc
        _ = (∑ w, tripleContrastWeight w * stepT θA θB ρ (fun _ => 1 / 4)
            (fun _ => 1 / 4) (hitNT w.1 w.2 θA θB ρ (fun _ => 1 / 4)
            (fun _ => 1 / 4) k) s) / dtot θA θB ρ s.1 := by
          rw [sum_div]
          exact sum_congr rfl fun w _ => by rw [hitNT_succ_of_pos k hd, mul_div_assoc]
        _ = stepT θA θB ρ (fun _ => 1 / 4) (fun _ => 1 / 4) H s /
            dtot θA θB ρ s.1 := by rw [stepT_sum]
        _ = _ := by
          rw [hstep, stepT_triplePIMContrastLift θA θB ρ _ s hs]
          simp only [triplePIMContrastLift, triplePIMContrastIterate, hd, ↓reduceIte, mul_div_assoc]
    · simp_rw [hitNT_succ_of_nonpos k hd]
      rw [tripleTerminalSum s hs]
      simp [triplePIMContrastLift, triplePIMContrastIterate, hd]

open Filter Topology in
theorem triplePIMContrastIterate_tendsto_weighted_qProb {θA θB ρ : ℝ}
    (hθA : 0 < θA) (hθB : 0 < θB) (hρ : 0 ≤ ρ) :
    Tendsto (fun k => triplePIMContrastIterate θA θB ρ k (fullState 3)) atTop
      (𝓝 (∑ w, tripleContrastWeight w * qProb θA θB ρ (fun _ => 1 / 4)
        (fun _ => 1 / 4) (cSample w.1 w.2))) := by
  have hk (k : ℕ) :
      (∑ w, tripleContrastWeight w * fitN θA θB ρ (fun _ => 1 / 4)
        (fun _ => 1 / 4) k (cSample w.1 w.2)) =
      triplePIMContrastIterate θA θB ρ k (fullState 3) := by
    have hh := weighted_hitNT_eq_triplePIMContrastIterate θA θB ρ k (initT 3 4 4) initT_wft
    have hterm (w : (Fin 3 → Fin 4) × (Fin 3 → Fin 4)) :
        hitNT w.1 w.2 θA θB ρ (fun _ => 1 / 4) (fun _ => 1 / 4) k (initT 3 4 4) =
          fitN θA θB ρ (fun _ => 1 / 4) (fun _ => 1 / 4) k (cSample w.1 w.2) := by
      rw [hitNT_eq hθA hθB hρ k initT_wft, ite_eq_left (initT_fits (σA := w.1) (σB := w.2))]
      change hitN w.1 w.2 θA θB ρ (fun _ => 1 / 4) (fun _ => 1 / 4) k (fullState 3) = _
      rw [hitN_eq_fitN k fullState_wf fullState_clean, cfg_fullState]
    calc
      _ = (∑ w, tripleContrastWeight w * hitNT w.1 w.2 θA θB ρ (fun _ => 1 / 4)
          (fun _ => 1 / 4) k (initT 3 4 4)) :=
        sum_congr rfl fun w _ => congrArg (tripleContrastWeight w * ·) (hterm w).symm
      _ = _ := by
        rw [hh]
        simp only [triplePIMContrastLift, initT, noneT, assignedTripleContrast,
          Option.elim_none, prod_const_one, one_mul]
  simp_rw [← hk]
  apply tendsto_finsetSum
  intro w _
  apply Tendsto.const_mul
  exact tendsto_fitN hθA hθB hρ (fun _ => by norm_num) (by norm_num)
    (fun _ => by norm_num) (by norm_num) _

open IntervalCounts in
theorem triplePIMContrast_firstEvent_eq_ARG {θA θB ρ : ℝ} (hρ : 0 ≤ ρ)
    (g : Counts → ℝ) {L : Finset (Lin 3)} (hL : WF L)
    (ha : 2 ≤ na L) (hb : 2 ≤ nb L) :
    (triplePIMContrastStep θA θB ρ (fun M => g (astCounts M)) L
        - dtot θA θB ρ L * g (astCounts L)) / 2 =
      countGen ρ g (astCounts L) -
        (θA * (na L : ℝ) / 2 + θB * (nb L : ℝ) / 2) * g (astCounts L) := by
  rw [triplePIMContrastStep_eq_stepArg_of_active θA θB ρ _ hL ha hb,
    ← argRateChain_generator ρ hρ hL,
    argRateChain_generator_stepU ρ hρ L (fun M => g (astCounts M))]
  simp only [stepArg, stepU, dtot, zero_mul, add_zero]
  ring

open IntervalCounts in
theorem triplePIMContrast_firstEvent_fullState {θA θB ρ : ℝ} (hρ : 0 ≤ ρ)
    (g : Counts → ℝ) :
    (triplePIMContrastStep θA θB ρ (fun M => g (astCounts M)) (fullState 3)
        - dtot θA θB ρ (fullState 3) * g (0,0,3)) / 2 =
      3 * g (0,0,2) + (3 * ρ / 2) * g (1,1,2) -
        (3 + 3 * ρ / 2 + 3 * (θA + θB) / 2) * g (0,0,3) := by
  have hcounts : astCounts (fullState 3) = (0,0,3) := by decide
  have ha : na (fullState 3) = 3 := by rw [na_eq_astCounts, hcounts]; rfl
  have hb : nb (fullState 3) = 3 := by rw [nb_eq_astCounts, hcounts]; rfl
  rw [← hcounts, triplePIMContrast_firstEvent_eq_ARG hρ g fullState_wf (by omega) (by omega),
    hcounts, ha, hb, countGen]
  norm_num [recCounts]
  ring

end Rhone.Coalescent.TypedAncestralChain
