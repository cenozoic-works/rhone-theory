/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.VariableSize.VariableCanningsIbd
public import Rhone.MarkovChain.Structured.IslandFixation
public import Rhone.MarkovChain.Martingale

/-! # Fixation under exchangeable reproduction on a finite census schedule -/

@[expose] public section
noncomputable section

namespace Rhone.MarkovChain.ChangingCensusCanningsFixation

open Finset MeasureTheory ProbabilityTheory
open Rhone.Coalescent.VariableCanningsIbd

section Offspring

variable {P C : ℕ} {Ω : Type*} [Fintype Ω]

def focalParents (i : Fin (P + 1)) : Finset (Fin P) :=
  univ.filter fun a => a.val < i.val

/-- Number of children whose parent carries the allele, after relabeling the focal parents. -/
def nextCount (W : OffspringLaw P C Ω) (i : Fin (P + 1)) (ω : Ω) : Fin (C + 1) :=
  ⟨∑ a ∈ focalParents i, W.ν ω a, Nat.lt_succ_of_le
    ((sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)).trans_eq
      (W.sum_ν ω))⟩

/-- One count row for different parental and offspring censuses. -/
def countRow (W : OffspringLaw P C Ω) (i : Fin (P + 1)) (j : Fin (C + 1)) : ℝ :=
  ∑ ω, if nextCount W i ω = j then W.w ω else 0

theorem countRow_nonneg (W : OffspringLaw P C Ω) (i : Fin (P + 1)) (j : Fin (C + 1)) :
    0 ≤ countRow W i j := by
  unfold countRow
  exact sum_nonneg fun ω _ => by split_ifs <;> first | exact W.w_nonneg ω | exact le_rfl

theorem sum_countRow_mul (W : OffspringLaw P C Ω) (i : Fin (P + 1))
    (f : Fin (C + 1) → ℝ) :
    (∑ j, countRow W i j * f j) = ∑ ω, W.w ω * f (nextCount W i ω) := by
  classical
  unfold countRow
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  exact sum_congr rfl fun ω _ => by simp [ite_mul]

theorem sum_countRow (W : OffspringLaw P C Ω) (i : Fin (P + 1)) :
    ∑ j, countRow W i j = 1 := by
  simpa only [mul_one, W.sum_w] using sum_countRow_mul W i (fun _ => 1)

theorem expectedOffspring (W : OffspringLaw P C Ω) (a : Fin P) :
    (∑ ω, W.w ω * (W.ν ω a : ℝ)) = (C : ℝ) / P := by
  have hp : (P : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := a.isLt; omega)
  let mean (b : Fin P) : ℝ := ∑ ω, W.w ω * (W.ν ω b : ℝ)
  have hs : ∑ b, mean b = C := by
    dsimp only [mean]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, ← Nat.cast_sum, W.sum_ν]
    rw [← Finset.sum_mul, W.sum_w, one_mul]
  have he (b : Fin P) : mean b = mean a := by
    simpa [mean] using W.exchangeable (Equiv.swap a b) (fun ν => (ν a : ℝ))
  have ht : (∑ b, mean b) = (P : ℝ) * mean a := by
    calc
      _ = ∑ _ : Fin P, mean a := sum_congr rfl fun b _ => he b
      _ = _ := by simp [nsmul_eq_mul]
  change mean a = _
  apply (eq_div_iff hp).2
  calc
    mean a * (P : ℝ) = ∑ b, mean b := by rw [ht, mul_comm]
    _ = _ := hs

theorem countRow_frequency (W : OffspringLaw P C Ω) (hC : 0 < C) (i : Fin (P + 1)) :
    (∑ j, countRow W i j * ((j : ℝ) / C)) = (i : ℝ) / P := by
  have hC' : (C : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hC.ne'
  have hcard : (focalParents i).card = i.val := by
    simp [focalParents, Fin.card_filter_val_lt, min_eq_right (Nat.le_of_lt_succ i.isLt)]
  have hmean : (∑ ω, W.w ω * (nextCount W i ω : ℝ)) = (i : ℝ) * ((C : ℝ) / P) := by
    change (∑ ω, W.w ω * (↑(∑ a ∈ focalParents i, W.ν ω a) : ℝ)) = _
    simp_rw [Nat.cast_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp [expectedOffspring W, nsmul_eq_mul, hcard]
  rw [sum_countRow_mul]
  simp_rw [← mul_div_assoc]
  rw [← Finset.sum_div, hmean]
  calc
    (i : ℝ) * ((C : ℝ) / P) / C = ((i : ℝ) / P) * ((C : ℝ) / C) := by ring
    _ = _ := by rw [div_self hC', mul_one]

/-- Each parental label has a positive-probability outcome producing the entire child census. -/
def HasSweep (W : OffspringLaw P C Ω) : Prop :=
  ∀ a : Fin P, ∃ ω, 0 < W.w ω ∧ ∀ b : Fin P, b ≠ a → W.ν ω b = 0

private theorem countRow_pos_of_outcome (W : OffspringLaw P C Ω) (i : Fin (P + 1))
    (ω : Ω) (hw : 0 < W.w ω) : 0 < countRow W i (nextCount W i ω) := by
  classical
  refine hw.trans_le ?_
  unfold countRow
  calc
    W.w ω = (if nextCount W i ω = nextCount W i ω then W.w ω else 0) := by simp
    _ ≤ _ := single_le_sum
      (f := fun k : Ω => if nextCount W i k = nextCount W i ω then W.w k else 0)
      (fun k _ => by split_ifs <;> first | exact W.w_nonneg k | exact le_rfl) (mem_univ ω)

theorem countRow_zero_pos (W : OffspringLaw P C Ω) (hsweep : HasSweep W)
    (i : Fin (P + 1)) (hi : i.val < P) : 0 < countRow W i 0 := by
  let a : Fin P := ⟨i.val, hi⟩
  obtain ⟨ω, hw, hn⟩ := hsweep a
  have hz : nextCount W i ω = 0 := by
    apply Fin.ext
    change (∑ k ∈ focalParents i, W.ν ω k) = 0
    apply sum_eq_zero
    intro k hk
    apply hn k
    intro he
    have hk' : k.val < i.val := (mem_filter.mp hk).2
    simp [he, a] at hk'
  simpa only [hz] using countRow_pos_of_outcome W i ω hw

theorem countRow_last_pos (W : OffspringLaw P C Ω) (hsweep : HasSweep W)
    (i : Fin (P + 1)) (hi : 0 < i.val) : 0 < countRow W i (Fin.last C) := by
  let a : Fin P := ⟨0, hi.trans_le (Nat.le_of_lt_succ i.isLt)⟩
  obtain ⟨ω, hw, hn⟩ := hsweep a
  have htotal : nextCount W i ω = Fin.last C := by
    apply Fin.ext
    change (∑ k ∈ focalParents i, W.ν ω k) = C
    calc
      _ = ∑ k, W.ν ω k := by
        apply sum_subset (subset_univ _)
        intro k _ hk
        apply hn k
        intro he
        exact hk (by simp [focalParents, he, a, hi])
      _ = C := W.sum_ν ω
  simpa only [htotal] using countRow_pos_of_outcome W i ω hw

end Offspring

section Schedule

variable {Phase : Type*} [Fintype Phase] [DecidableEq Phase]
  {Ω : Phase → Type*} [∀ a, Fintype (Ω a)]

abbrev State (N : Phase → ℕ) := Σ a, Fin (N a + 1)

instance (N : Phase → ℕ) : DiscreteMeasurableSpace (State N) where
  forall_measurableSet s := by
    change @MeasurableSet (State N)
      (⨅ a, (inferInstance : MeasurableSpace (Fin (N a + 1))).map (Sigma.mk a)) s
    exact MeasurableSpace.measurableSet_iInf.2 fun a =>
      show MeasurableSet (Sigma.mk a ⁻¹' s) from MeasurableSet.of_discrete

def frequency {N : Phase → ℕ} (x : State N) : ℝ := IslandFixation.frequency x.2

def fixed (N : Phase → ℕ) : Finset (State N) :=
  univ.filter fun x => x.2 = Fin.last (N x.1)

def lost (N : Phase → ℕ) : Finset (State N) :=
  univ.filter fun x => x.2 = 0

def boundary (N : Phase → ℕ) : Finset (State N) := fixed N ∪ lost N

variable {N : Phase → ℕ} {advance : Phase → Phase}
  (W : ∀ a, OffspringLaw (N a) (N (advance a)) (Ω a))

/-- After either endpoint is observed, the chain stays in that boundary state. -/
def transition (x y : State N) : ℝ :=
  if x ∈ boundary N then if y = x then 1 else 0
  else if hy : y.1 = advance x.1 then
    countRow (W x.1) x.2 (hy ▸ y.2)
  else 0

theorem sum_transition_off (f : State N → ℝ) {x : State N} (hx : x ∉ boundary N) :
    (∑ y, transition W x y * f y) =
      ∑ j : Fin (N (advance x.1) + 1), countRow (W x.1) x.2 j * f ⟨advance x.1, j⟩ := by
  rw [Fintype.sum_sigma]
  have hi (b : Phase) :
      (∑ j : Fin (N b + 1), transition W x ⟨b, j⟩ * f ⟨b, j⟩) =
      if b = advance x.1 then
        ∑ j : Fin (N (advance x.1) + 1), countRow (W x.1) x.2 j * f ⟨advance x.1, j⟩
      else 0 := by
    by_cases h : b = advance x.1
    · subst b
      simp [transition, hx]
    · simp [transition, hx, h]
  simp_rw [hi]
  simp

def chain : FinChain (State N) where
  P := transition W
  nonneg x y := by
    unfold transition
    split_ifs <;> first | positivity | exact countRow_nonneg _ _ _
  row_sum x := by
    by_cases hx : x ∈ boundary N
    · simp [transition, hx, eq_comm]
    · simpa only [mul_one, sum_countRow] using sum_transition_off W (fun _ => 1) hx

theorem boundary_absorbing : (chain W).IsAbsorbingSet (boundary N) := by
  intro x hx
  change transition W x x = 1
  simp [transition, hx]

theorem fixed_absorbing : (chain W).IsAbsorbingSet (fixed N) :=
  fun _ hx => boundary_absorbing W _ (mem_union_left _ hx)

theorem lost_absorbing : (chain W).IsAbsorbingSet (lost N) :=
  fun _ hx => boundary_absorbing W _ (mem_union_right _ hx)

omit [DecidableEq Phase] in
private theorem fixed_lost_disjoint (hN : ∀ a, 0 < N a) : Disjoint (fixed N) (lost N) := by
  rw [disjoint_left]
  intro x hx hy
  have hf : x.2 = Fin.last (N x.1) := (mem_filter.mp hx).2
  have hl : x.2 = 0 := (mem_filter.mp hy).2
  have hv : 0 = N x.1 := by simpa using congrArg Fin.val (hl.symm.trans hf)
  exact (hN x.1).ne' hv.symm

theorem kernel_off_boundary (f : State N → ℝ) {x : State N} (hx : x ∉ boundary N) :
    ∫ y, f y ∂(chain W).kernel x =
      ∑ ω, (W x.1).w ω * f ⟨advance x.1, nextCount (W x.1) x.2 ω⟩ := by
  rw [FinChain.integral_kernel, FinChain.expect_apply]
  change (∑ y, transition W x y * f y) = _
  rw [sum_transition_off W f hx]
  exact sum_countRow_mul (W x.1) x.2 (fun j => f ⟨advance x.1, j⟩)

theorem frequency_harmonic (hN : ∀ a, 0 < N a) : (chain W).IsHarmonic frequency := by
  funext x
  by_cases hx : x ∈ boundary N
  · simpa only [FinChain.expectN_one] using (boundary_absorbing W x hx).expectN_apply 1 frequency
  · rw [FinChain.expect_apply]
    change (∑ y, transition W x y * frequency y) = frequency x
    rw [sum_transition_off W frequency hx]
    exact countRow_frequency (W x.1) (hN (advance x.1)) x.2

theorem frequency_martingale (hN : ∀ a, 0 < N a) (x : State N) :
    Martingale (fun t (ω : ℕ → State N) => frequency (ω t))
      (Filtration.piLE (X := fun _ : ℕ => State N)) ((chain W).pathLaw x) :=
  (frequency_harmonic W hN).martingale x

theorem one_step_endpoints {x : State N} (hx : x ∉ boundary N) (hsweep : HasSweep (W x.1)) :
    (∃ y ∈ fixed N, 0 < (chain W).P x y) ∧ (∃ y ∈ lost N, 0 < (chain W).P x y) := by
  have hn : x.2 ≠ Fin.last (N x.1) := fun he => hx (mem_union_left _ (by simp [fixed, he]))
  have h0 : x.2 ≠ 0 := fun he => hx (mem_union_right _ (by simp [lost, he]))
  have hlt : x.2.val < N x.1 :=
    lt_of_le_of_ne (Nat.le_of_lt_succ x.2.isLt) fun he => hn (Fin.ext (by simpa using he))
  have hpos : 0 < x.2.val := Nat.pos_of_ne_zero fun he => h0 (Fin.ext (by simpa using he))
  refine ⟨⟨⟨advance x.1, Fin.last (N (advance x.1))⟩, by simp [fixed], ?_⟩,
    ⟨⟨advance x.1, 0⟩, by simp [lost], ?_⟩⟩
  · simpa [chain, transition, hx] using countRow_last_pos (W x.1) hsweep x.2 hpos
  · simpa [chain, transition, hx] using countRow_zero_pos (W x.1) hsweep x.2 hlt

theorem reaches_of_sweep (hsweep : ∀ a, HasSweep (W a)) :
    (chain W).Reaches (boundary N) := by
  intro x
  by_cases hx : x ∈ boundary N
  · refine ⟨0, x, hx, ?_⟩
    simp [FinChain.stepN_zero]
  · obtain ⟨y, hy, hp⟩ := (one_step_endpoints W hx (hsweep x.1)).2
    exact ⟨1, y, mem_union_right _ hy, by simpa only [FinChain.stepN_one] using hp⟩

/-- Each forward phase orbit can reach a singleton census or a phase supporting a sweep. -/
theorem reaches_of_eventual_sweep
    (hs : ∀ a, ∃ k : ℕ, N ((advance^[k]) a) = 1 ∨ HasSweep (W ((advance^[k]) a))) :
    (chain W).Reaches (boundary N) := by
  let ready (a : Phase) : Prop := N a = 1 ∨ HasSweep (W a)
  change ∀ a, ∃ k : ℕ, ready ((advance^[k]) a) at hs
  have reach (k : ℕ) (x : State N) (hk : ready ((advance^[k]) x.1)) :
      ∃ t, ∃ y ∈ boundary N, 0 < (chain W).stepN t x y := by
    induction k generalizing x with
    | zero =>
        change N x.1 = 1 ∨ HasSweep (W x.1) at hk
        by_cases hx : x ∈ boundary N
        · exact ⟨0, x, hx, by simp [FinChain.stepN_zero]⟩
        · rcases hk with h1 | hSweep
          · have hb : x.2.val = 0 ∨ x.2.val = N x.1 := by
              have := x.2.isLt
              omega
            rcases hb with hv | hv
            · have hz : x.2 = 0 := Fin.ext (by simpa using hv)
              exact (hx (mem_union_right _ (by simp [lost, hz]))).elim
            · have hf : x.2 = Fin.last (N x.1) := Fin.ext (by simpa using hv)
              exact (hx (mem_union_left _ (by simp [fixed, hf]))).elim
          · obtain ⟨y, hy, hp⟩ := (one_step_endpoints W hx hSweep).2
            exact ⟨1, y, mem_union_right _ hy, by simpa only [FinChain.stepN_one] using hp⟩
    | succ k ih =>
        by_cases hx : x ∈ boundary N
        · exact ⟨0, x, hx, by simp [FinChain.stepN_zero]⟩
        · obtain ⟨ω, hω⟩ : ∃ ω : Ω x.1, 0 < (W x.1).w ω := by
            by_contra h
            push Not at h
            have hsum := Finset.sum_nonpos (s := (Finset.univ : Finset (Ω x.1)))
              (fun ω _ => h ω)
            rw [(W x.1).sum_w] at hsum
            norm_num at hsum
          let y : State N := ⟨advance x.1, nextCount (W x.1) x.2 ω⟩
          have hxy : 0 < (chain W).P x y := by
            simpa [chain, transition, hx, y] using countRow_pos_of_outcome (W x.1) x.2 ω hω
          have hphase : (advance^[k + 1]) x.1 = (advance^[k]) y.1 := by
            change (advance^[k + 1]) x.1 = (advance^[k]) (advance x.1)
            rw [Function.iterate_succ_apply]
          have hyReady : ready ((advance^[k]) y.1) := (congrArg ready hphase).mp hk
          obtain ⟨t, z, hz, hyz⟩ := ih y hyReady
          refine ⟨1 + t, z, hz, ?_⟩
          rw [FinChain.stepN_add_apply, FinChain.stepN_one]
          exact (mul_pos hxy hyz).trans_le
            (single_le_sum (fun v _ => mul_nonneg ((chain W).nonneg x v)
              ((chain W).stepN_nonneg t v z)) (mem_univ y))
  intro x
  obtain ⟨k, hk⟩ := hs x.1
  exact reach k x hk

theorem fixation_spec (hN : ∀ a, 0 < N a) (hR : (chain W).Reaches (boundary N)) :
    FixationProbSpec (chain W) (fixed N) (lost N) :=
  finchain_fixation_prob (fixed_absorbing W) (lost_absorbing W) (fixed_lost_disjoint hN) hR

theorem ae_boundary_entrance (hR : (chain W).Reaches (boundary N)) (x : State N) :
    ∀ᵐ ω ∂(chain W).pathLaw x, ∃ t, ω t ∈ boundary N :=
  FinChain.ae_exists_mem (boundary_absorbing W) hR x

theorem fixation_probability (hN : ∀ a, 0 < N a)
    (hR : (chain W).Reaches (boundary N)) (x : State N) :
    ((chain W).pathLaw x).real {ω | ∃ t, ω t ∈ fixed N} = frequency x := by
  refine FinChain.pathLaw_enter_eq_of_harmonicOff
    (fixed_absorbing W).isClosedSet (lost_absorbing W).isClosedSet (fixed_lost_disjoint hN)
    hR (fun y _ => congrFun (frequency_harmonic W hN) y) ?_ ?_ x
  · intro y hy
    exact (IslandFixation.frequency_eq_one (hN y.1) y.2).2 (mem_filter.mp hy).2
  · intro y hy
    have hl : y.2 = 0 := (mem_filter.mp hy).2
    simp [frequency, IslandFixation.frequency, hl]

theorem eventual_fixation_probability (hN : ∀ a, 0 < N a)
    (hR : (chain W).Reaches (boundary N)) (x : State N) :
    ((chain W).pathLaw x).real {ω | ∃ t, ∀ u, t ≤ u → ω u ∈ fixed N} = frequency x := by
  rw [(fixed_absorbing W).isClosedSet.pathLaw_eventually_mem_eq_enter x,
    fixation_probability W hN hR]

theorem loss_probability (hN : ∀ a, 0 < N a)
    (hR : (chain W).Reaches (boundary N)) (x : State N) :
    ((chain W).pathLaw x).real {ω | ∃ t, ω t ∈ lost N} = 1 - frequency x := by
  have hh : (chain W).IsHarmonic (fun y => 1 - frequency y) :=
    ((chain W).isHarmonic_const 1).sub (frequency_harmonic W hN)
  refine FinChain.pathLaw_enter_eq_of_harmonicOff
    (lost_absorbing W).isClosedSet (fixed_absorbing W).isClosedSet
    (fixed_lost_disjoint hN).symm (by simpa only [boundary, union_comm] using hR)
    (fun y _ => congrFun hh y) ?_ ?_ x
  · intro y hy
    have hl : y.2 = 0 := (mem_filter.mp hy).2
    simp [frequency, IslandFixation.frequency, hl]
  · intro y hy
    have hf := (IslandFixation.frequency_eq_one (hN y.1) y.2).2 (mem_filter.mp hy).2
    change 1 - frequency y = 0
    rw [show frequency y = 1 from hf, sub_self]

private theorem exists_positive_step_of_enterProb_pos {A : Finset (State N)}
    (hA : (chain W).IsClosedSet A) {x : State N} (hp : 0 < (chain W).enterProb A x) :
    ∃ t, ∃ y ∈ A, 0 < (chain W).stepN t x y := by
  by_contra h
  push Not at h
  have hlimit : (chain W).enterProb A x ≤ 0 :=
    le_of_tendsto' (hA.tendsto_enterProb x) fun t => sum_nonpos fun y hy => h t y hy
  exact (not_lt_of_ge hlimit) hp

/-- From any interior state, accessibility of the union implies accessibility of each endpoint. -/
theorem accessible_endpoints (hN : ∀ a, 0 < N a)
    (hR : (chain W).Reaches (boundary N)) {x : State N} (hx : x ∉ boundary N) :
    (∃ t, ∃ y ∈ fixed N, 0 < (chain W).stepN t x y) ∧
      (∃ t, ∃ y ∈ lost N, 0 < (chain W).stepN t x y) := by
  have h0 : x.2 ≠ 0 := fun he => hx (mem_union_right _ (by simp [lost, he]))
  have hpos : 0 < x.2.val := Nat.pos_of_ne_zero fun he => h0 (Fin.ext (by simpa using he))
  have hf0 : 0 < frequency x := div_pos (by exact_mod_cast hpos) (by exact_mod_cast hN x.1)
  have hf1 : frequency x < 1 := by
    refine lt_of_le_of_ne (IslandFixation.frequency_mem (hN x.1) x.2).2 fun he => hx ?_
    have hf := (IslandFixation.frequency_eq_one (hN x.1) x.2).1 he
    exact mem_union_left _ (by simp [fixed, hf])
  have hF := (fixed_absorbing W).isClosedSet
  have hL := (lost_absorbing W).isClosedSet
  constructor
  · apply exists_positive_step_of_enterProb_pos W hF
    rwa [← hF.pathLaw_enter_eq_enterProb x, fixation_probability W hN hR]
  · apply exists_positive_step_of_enterProb_pos W hL
    rw [← hL.pathLaw_enter_eq_enterProb x, loss_probability W hN hR]
    exact sub_pos.mpr hf1

theorem fixation_of_sweep (hN : ∀ a, 0 < N a) (hsweep : ∀ a, HasSweep (W a)) (x : State N) :
    ((chain W).pathLaw x).real {ω | ∃ t, ω t ∈ fixed N} = frequency x :=
  fixation_probability W hN (reaches_of_sweep W hsweep) x

end Schedule

section WeakCompositions

/-- A finite type of ordered weak compositions of the offspring census. -/
abbrev WeakComposition (P C : ℕ) :=
  {ν : Fin P → Fin (C + 1) // ∑ a, (ν a).val = C}

private def singleParentVector {P : ℕ} (C : ℕ) (a : Fin P) : WeakComposition P C :=
  ⟨fun b => if b = a then Fin.last C else 0, by
    have hv (b : Fin P) :
        (if b = a then Fin.last C else (0 : Fin (C + 1))).val = if b = a then C else 0 := by
      split_ifs <;> simp
    simp_rw [hv]
    simp⟩

private def permuteComposition {P C : ℕ} (σ : Equiv.Perm (Fin P)) :
    WeakComposition P C ≃ WeakComposition P C where
  toFun ν := ⟨fun a => ν.val (σ a), (Equiv.sum_comp σ (fun a => (ν.val a).val)).trans ν.property⟩
  invFun ν :=
    ⟨fun a => ν.val (σ.symm a), (Equiv.sum_comp σ.symm
      (fun a => (ν.val a).val)).trans ν.property⟩
  left_inv ν := by
    apply Subtype.ext
    funext a
    change ν.val (σ (σ.symm a)) = ν.val a
    simp
  right_inv ν := by
    apply Subtype.ext
    funext a
    change ν.val (σ.symm (σ a)) = ν.val a
    simp

private theorem card_weakComposition_pos {P C : ℕ} (hP : 0 < P) :
    0 < Fintype.card (WeakComposition P C) := by
  exact Fintype.card_pos_iff.mpr ⟨singleParentVector C ⟨0, hP⟩⟩

/-- The law sampling each ordered weak composition with equal probability. -/
def uniformCompositions (P C : ℕ) (hP : 0 < P) : OffspringLaw P C (WeakComposition P C) where
  w _ := (Fintype.card (WeakComposition P C) : ℝ)⁻¹
  ν ω a := (ω.val a).val
  w_nonneg _ := inv_nonneg.mpr (Nat.cast_nonneg _)
  sum_w := by
    have hcard : (Fintype.card (WeakComposition P C) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (card_weakComposition_pos (C := C) hP).ne'
    simp [nsmul_eq_mul, hcard]
  sum_ν ω := ω.property
  exchangeable σ f := by
    apply Fintype.sum_equiv (permuteComposition σ)
    intro ω
    rfl

theorem uniformCompositions_hasSweep (P C : ℕ) (hP : 0 < P) :
    HasSweep (uniformCompositions P C hP) := by
  intro a
  refine ⟨singleParentVector C a, ?_, ?_⟩
  · exact inv_pos.mpr (by exact_mod_cast card_weakComposition_pos (C := C) hP)
  · intro b hb
    simp [uniformCompositions, singleParentVector, hb]

/-- Censuses two, three, and four, then the census of four repeated. -/
def growingCensus (a : Fin 3) : ℕ := a.val + 2

def growingCensusAdvance (a : Fin 3) : Fin 3 := ⟨min (a.val + 1) 2, by omega⟩

theorem growingCensus_pos (a : Fin 3) : 0 < growingCensus a := by simp [growingCensus]

abbrev GrowingCensusOutcome (a : Fin 3) := WeakComposition (growingCensus a) (growingCensus (growingCensusAdvance a))

def growingCensusLaw (a : Fin 3) : OffspringLaw (growingCensus a) (growingCensus (growingCensusAdvance a)) (GrowingCensusOutcome a) :=
  uniformCompositions _ _ (growingCensus_pos a)

theorem growingCensus_reaches_boundary : (chain growingCensusLaw).Reaches (boundary growingCensus) :=
  reaches_of_sweep growingCensusLaw fun a => uniformCompositions_hasSweep _ _ (growingCensus_pos a)

theorem growingCensus_fixation_spec : FixationProbSpec (chain growingCensusLaw) (fixed growingCensus) (lost growingCensus) :=
  fixation_spec growingCensusLaw growingCensus_pos growingCensus_reaches_boundary

theorem growingCensus_fixation (x : State growingCensus) :
    ((chain growingCensusLaw).pathLaw x).real {ω | ∃ t, ω t ∈ fixed growingCensus} =
      (x.2 : ℝ) / growingCensus x.1 :=
  fixation_probability growingCensusLaw growingCensus_pos growingCensus_reaches_boundary x

end WeakCompositions

end Rhone.MarkovChain.ChangingCensusCanningsFixation
