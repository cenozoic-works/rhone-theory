/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.EsfPair.Final
public import Rhone.Coalescent.TwoLocusChain
public import Rhone.MarkovChain.JumpProcesses.JumpClockMarginals
public import Rhone.MarkovChain.RateLumping

/-! The physical clock of the labelled two-locus ARG with mutation deletion. -/

@[expose] public section

namespace Rhone.Coalescent.EsfPair

open Finset TwoLocusGenealogy TypedAncestralChain MarkovChain MeasureTheory

variable {n : ℕ} {θA θB ρ : ℝ}

abbrev DeletionState (n : ℕ) := {s : PSt n // WFP s}

noncomputable instance : Fintype (DeletionState n) := Fintype.ofFinite _

noncomputable instance : DecidableEq (DeletionState n) := Classical.decEq _

def edgeWeight (θA θB ρ : ℝ) (s : PSt n) (t : DeletionState n) : ℝ :=
  stepP θA θB ρ (fun u => if u = t.1 then 1 else 0) s

private theorem edgeWeight_sum (s : DeletionState n) (f : PSt n → ℝ) :
    (∑ t : DeletionState n, f t.1 * edgeWeight θA θB ρ s.1 t) = stepP θA θB ρ f s.1 := by
  classical
  unfold edgeWeight
  rw [stepP_sum]
  have evaluate (u : PSt n) (hu : WFP u) :
      (∑ t : DeletionState n, f t.1 * (if u = t.1 then 1 else 0)) = f u := by
    rw [Finset.sum_eq_single (⟨u, hu⟩ : DeletionState n)]
    · simp
    · intro t _ ht
      have h : u ≠ t.1 := fun he => ht (Subtype.ext he.symm)
      simp [h]
    · simp
  have coal (p : Lin n) (hp : p ∈ s.1.1) (q : Lin n) (hq : q ∈ s.1.1.erase p) :=
    evaluate (coalP s.1 p q) (s.2.coal hp hq)
  have mutA (p : Lin n) (hp : p ∈ carA s.1.1) := evaluate (mutAP s.1 p) (s.2.mutA hp)
  have mutB (p : Lin n) (hp : p ∈ carB s.1.1) := evaluate (mutBP s.1 p) (s.2.mutB hp)
  have recombine (p : Lin n) (hp : p ∈ carC s.1.1) :=
    evaluate (recP s.1 p) (s.2.recomb (mem_carC.1 hp).1 (mem_carC.1 hp).2.1 (mem_carC.1 hp).2.2)
  simp only [stepP, Finset.sum_congr rfl (fun p hp => Finset.sum_congr rfl (coal p hp)),
    Finset.sum_congr rfl mutA, Finset.sum_congr rfl mutB, Finset.sum_congr rfl recombine]

private theorem edgeWeight_of_same_live (s t : DeletionState n) (hLive : s.1.1 = t.1.1) :
    edgeWeight θA θB ρ s.1 t = 0 := by
  classical
  have coal (p : Lin n) (hp : p ∈ s.1.1) (q : Lin n) (hq : q ∈ s.1.1.erase p) :
      coalP s.1 p q ≠ t.1 :=
    fun h => Rhone.Coalescent.coalL_ne hp hq ((congrArg Prod.fst h).trans hLive.symm)
  have mutA (p : Lin n) (hp : p ∈ carA s.1.1) : mutAP s.1 p ≠ t.1 :=
    fun h => Rhone.Coalescent.mutAL_ne hp ((congrArg Prod.fst h).trans hLive.symm)
  have mutB (p : Lin n) (hp : p ∈ carB s.1.1) : mutBP s.1 p ≠ t.1 :=
    fun h => Rhone.Coalescent.mutBL_ne hp ((congrArg Prod.fst h).trans hLive.symm)
  have recomb (p : Lin n) (hp : p ∈ carC s.1.1) : recP s.1 p ≠ t.1 :=
    fun h => Rhone.Coalescent.recL_ne hp ((congrArg Prod.fst h).trans hLive.symm)
  have hcoal : (∑ p ∈ s.1.1, ∑ q ∈ s.1.1.erase p,
      if coalP s.1 p q = t.1 then (1 : ℝ) else 0) = 0 :=
    sum_eq_zero fun p hp => sum_eq_zero fun q hq => ite_eq_right (coal p hp q hq)
  have hmutA : (∑ p ∈ carA s.1.1, if mutAP s.1 p = t.1 then (1 : ℝ) else 0) = 0 :=
    sum_eq_zero fun p hp => ite_eq_right (mutA p hp)
  have hmutB : (∑ p ∈ carB s.1.1, if mutBP s.1 p = t.1 then (1 : ℝ) else 0) = 0 :=
    sum_eq_zero fun p hp => ite_eq_right (mutB p hp)
  have hrec : (∑ p ∈ carC s.1.1, if recP s.1 p = t.1 then (1 : ℝ) else 0) = 0 :=
    sum_eq_zero fun p hp => ite_eq_right (recomb p hp)
  simp only [edgeWeight, stepP, hcoal, hmutA, hmutB, hrec, mul_zero, add_zero]

private theorem edgeWeight_self (s : DeletionState n) :
    edgeWeight θA θB ρ s.1 s = 0 := edgeWeight_of_same_live s s rfl

/-- The physical generator has half of the ordered-event rates in `stepP`.
Each pair is counted twice and each locus's own mutation acts on its full labelled clade. -/
noncomputable def deletionChain (hA : 0 ≤ θA) (hB : 0 ≤ θB) (hρ : 0 ≤ ρ) :
    RateChain (DeletionState n) where
  Q s t := (edgeWeight θA θB ρ s.1 t - (if s = t then dtot θA θB ρ s.1.1 else 0)) / 2
  off_diag_nonneg s t h := by
    simp only [h, ite_false, sub_zero]
    exact div_nonneg (stepP_nonneg hA hB hρ (by intro u; split <;> norm_num) _) (by norm_num)
  row_sum s := by
    have h := edgeWeight_sum (θA := θA) (θB := θB) (ρ := ρ) s (fun _ => 1)
    simp only [one_mul, stepP_one] at h
    rw [← sum_div, sum_sub_distrib, h, sum_ite_eq, ite_eq_left (mem_univ _), sub_self, zero_div]

def liveAncestry (s : DeletionState n) : ASt n := s.1.1

set_option maxHeartbeats 400000 in
/-- Recording the labelled frozen blocks leaves the mutation-deletion ARG
generator on the live ancestral material. -/
theorem deletionChain_lumps (hA : 0 ≤ θA) (hB : 0 ≤ θB) (hρ : 0 ≤ ρ) :
    (deletionChain (n := n) hA hB hρ).Lumps liveAncestry
      (Rhone.Coalescent.argRateChain θA θB ρ hA hB hρ) := by
  classical
  intro s L
  let labels : Finset (Lin n) := L
  have hfilter :
      (Finset.univ.filter fun t : DeletionState n => liveAncestry t = L) =
        (Finset.univ.filter fun t : DeletionState n => t.1.1 = labels) := by
    ext t
    simp only [mem_filter, mem_univ, true_and]
    rfl
  have hweights := edgeWeight_sum (θA := θA) (θB := θB) (ρ := ρ) s
    (fun t => if t.1 = labels then 1 else 0)
  simp only [ite_mul, one_mul, zero_mul, ← sum_filter] at hweights
  have hstep := stepP_of_fst (θA := θA) (θB := θB) (ρ := ρ)
    (fun t => if t = labels then 1 else 0) s.1
  change (∑ t with liveAncestry t = L,
    (edgeWeight θA θB ρ s.1 t - (if s = t then dtot θA θB ρ s.1.1 else 0)) / 2) =
    (Rhone.Coalescent.argRateChain θA θB ρ hA hB hρ).Q (liveAncestry s) L
  rw [hfilter, ← sum_div, sum_sub_distrib, hweights, hstep, sum_ite_eq]
  simp only [mem_filter, mem_univ, true_and]
  by_cases h : liveAncestry s = L
  · have he : s.1.1 = labels := h
    have hzero : stepU θA θB ρ (fun t => if t = labels then 1 else 0) s.1.1 = 0 := by
      rw [← he, Rhone.Coalescent.stepU_indicator_self]
    have hdiag : (Rhone.Coalescent.argRateChain θA θB ρ hA hB hρ).Q (liveAncestry s) L =
        -(dtot θA θB ρ s.1.1 / 2) :=
      (congrArg ((Rhone.Coalescent.argRateChain θA θB ρ hA hB hρ).Q (liveAncestry s)) h.symm).trans
        (Rhone.Coalescent.argRateChain_Q_self hA hB hρ (liveAncestry s))
    rw [ite_eq_left he, hzero, hdiag]
    ring
  · have hne : s.1.1 ≠ labels := h
    rw [ite_eq_right hne, sub_zero]
    exact (Rhone.Coalescent.argRateChain_Q_of_ne hA hB hρ hne).symm

/-- The map that forgets frozen clades carries the joint jump-and-hold law
to the existing live ARG law. Every actual jump changes the live state. -/
theorem deletionChain_jumpHoldLaw (hA : 0 ≤ θA) (hB : 0 ≤ θB) (hρ : 0 ≤ ρ)
    [MeasurableSpace (DeletionState n)] [DiscreteMeasurableSpace (DeletionState n)]
    (s : DeletionState n) :
    ((deletionChain hA hB hρ).jumpHoldLaw s).map (Prod.map (fun w k => liveAncestry (w k)) id) =
      (Rhone.Coalescent.argRateChain θA θB ρ hA hB hρ).jumpHoldLaw (liveAncestry s) := by
  apply (deletionChain_lumps hA hB hρ).map_jumpHoldLaw _ s
  intro x y hxy hLive
  have hs : x.1.1 = y.1.1 := hLive
  simp [deletionChain, hxy, edgeWeight_of_same_live x y hs]

variable (hA : 0 < θA) (hB : 0 < θB) (hρ : 0 ≤ ρ)

theorem deletionChain_rate (s : DeletionState n) :
    (deletionChain hA.le hB.le hρ).rate s = dtot θA θB ρ s.1.1 / 2 := by
  simp [RateChain.rate, deletionChain, edgeWeight_self]
  ring

/-- The independent unit clock in the joint jump-hold law is rescaled to
the physical exponential at the total coalescence, recombination and mutation rate. -/
theorem deletionChain_clock (s : DeletionState n) (hs : s.1.1 ≠ ∅) :
    (ProbabilityTheory.expMeasure 1).map
      (fun e => e / (deletionChain hA.le hB.le hρ).rate s) =
        ProbabilityTheory.expMeasure (dtot θA θB ρ s.1.1 / 2) := by
  rw [deletionChain_rate hA hB hρ]
  exact expMeasure_one_map_div (half_pos
    (dtot_pos hA hB hρ s.2.wf (Finset.nonempty_iff_ne_empty.2 hs)))

private theorem deletionChain_expect (s : DeletionState n) (hs : s.1.1 ≠ ∅)
    (f : PSt n → ℝ) :
    (deletionChain hA.le hB.le hρ).jumpChain.expect (fun t => f t.1) s =
      stepP θA θB ρ f s.1 / dtot θA θB ρ s.1.1 := by
  classical
  have htotal := dtot_pos hA hB hρ s.2.wf (Finset.nonempty_iff_ne_empty.2 hs)
  have hr : (deletionChain hA.le hB.le hρ).rate s ≠ 0 := by
    rw [deletionChain_rate hA hB hρ]
    exact (half_pos htotal).ne'
  rw [FinChain.expect_apply, ← edgeWeight_sum s f, Finset.sum_div]
  refine sum_congr rfl fun t _ => ?_
  by_cases hst : s = t
  · subst t
    simp [RateChain.jumpChain_P, RateChain.jumpMatrix, hr, edgeWeight_self]
  · rw [RateChain.jumpChain_P_of_ne hr hst, deletionChain_rate hA hB hρ]
    change ((edgeWeight θA θB ρ s.1 t -
      (if s = t then dtot θA θB ρ s.1.1 else 0)) / 2) /
        (dtot θA θB ρ s.1.1 / 2) * f t.1 =
      f t.1 * edgeWeight θA θB ρ s.1 t / dtot θA θB ρ s.1.1
    simp only [hst, ite_false, sub_zero]
    field_simp

private theorem deletionChain_isAbsorbing (a : DeletionState n) (ha : a.1.1 = ∅) :
    (deletionChain hA.le hB.le hρ).jumpChain.IsAbsorbing a := by
  apply RateChain.jumpChain_isAbsorbing
  rw [deletionChain_rate hA hB hρ, ha]
  rw [dtot_empty, zero_div]

theorem deletionChain_stepN (a : DeletionState n) (ha : a.1.1 = ∅) (N : ℕ)
    (s : DeletionState n) :
    (deletionChain hA.le hB.le hρ).jumpChain.stepN N s a =
      hitNP a.1.2.1 a.1.2.2 θA θB ρ N s.1 := by
  classical
  induction N generalizing s with
  | zero =>
    rw [FinChain.stepN_zero, Matrix.one_apply, hitNP_zero, hitAt]
    by_cases hs : s.1.1 = ∅
    · have hEq : s = a ↔ s.1.2.1 = a.1.2.1 ∧ s.1.2.2 = a.1.2.2 := by
        constructor
        · rintro rfl
          exact ⟨rfl, rfl⟩
        · intro h
          exact Subtype.ext (Prod.ext (hs.trans ha.symm) (Prod.ext h.1 h.2))
      simp [hs, hEq]
    · have h : s ≠ a := fun he => hs (he.symm ▸ ha)
      simp [h, hs]
  | succ N ih =>
    rw [FinChain.stepN_succ, Matrix.mul_apply]
    simp only [ih]
    by_cases hs : s.1.1 = ∅
    · have h := deletionChain_isAbsorbing hA hB hρ s hs
      rw [hitNP_of_empty _ hs]
      simp [h.P_apply, hitNP_of_empty _ hs]
    · rw [hitNP_succ_of_ne N hs]
      exact deletionChain_expect hA hB hρ s hs _

/-- The labelled kernel is the absorption law of the rate-one pair-coalescence
ancestral process with the prescribed locus mutation and recombination times. -/
theorem deletionChain_absorbProb (a : DeletionState n) (ha : a.1.1 = ∅) :
    (deletionChain hA.le hB.le hρ).jumpChain.absorbProb a
      ⟨initP n, wfp_initP⟩ = esfKernel θA θB ρ a.1.2.1 a.1.2.2 := by
  simp only [FinChain.absorbProb, deletionChain_stepN hA hB hρ a ha, esfKernel, PPst]

def terminal (ζA ζB : Blocks n)
    (hA : IsPartOf univ ζA) (hB : IsPartOf univ ζB) : DeletionState n :=
  ⟨(∅, ζA, ζB), ⟨by constructor <;> simp, hA.ne, hB.ne, hA.pd, hB.pd,
    by simp [coverA], by simp [coverB]⟩⟩

/-- Joint absorption probabilities of the two frozen labelled partitions,
extended by zero on invalid partitions. -/
noncomputable def markedArgPartitionMass (ζA ζB : Blocks n) : ℝ := by
  classical
  exact if h : IsPartOf univ ζA ∧ IsPartOf univ ζB then
    (deletionChain hA.le hB.le hρ).jumpChain.absorbProb
      (terminal ζA ζB h.1 h.2) ⟨initP n, wfp_initP⟩
    else 0

theorem markedArgPartitionMass_eq (ζA ζB : Blocks n) :
    markedArgPartitionMass hA hB hρ ζA ζB = esfKernel θA θB ρ ζA ζB := by
  classical
  unfold markedArgPartitionMass
  split_ifs with h
  · exact deletionChain_absorbProb hA hB hρ (terminal ζA ζB h.1 h.2) rfl
  · exact (esfKernel_eq_zero_of_not_part h).symm

/-- Both marginal absorption laws are labelled Ewens laws in the neutral two-locus
mutation-deletion ARG, at every sample size and recombination rate. -/
theorem markedArgPartitionMass_marginals (ζA ζB : Blocks n) :
    (∑ v : Blocks n, markedArgPartitionMass hA hB hρ ζA v) = esfPart n θA ζA ∧
    (∑ u : Blocks n, markedArgPartitionMass hA hB hρ u ζB) = esfPart n θB ζB := by
  simp only [markedArgPartitionMass_eq]
  exact ⟨margA_eq_esfPart hA hB hρ ζA, margB_eq_esfPart hA hB hρ ζB⟩

end Rhone.Coalescent.EsfPair
