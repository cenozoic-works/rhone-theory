/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.ARG.TwoLocusParitySystem
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Pi

/-! # A bounded potential for the killed two-locus parity chain -/

@[expose] public section

namespace Rhone.Coalescent.ParityCount

private abbrev Box (N : ℕ) := {s : State // inBox N s}

private theorem box_zero (N : ℕ) : inBox N (0, 0, 0) := by
  simp [inBox, leftCount, rightCount]

private instance (N : ℕ) : Finite (Box N) :=
  Finite.of_injective
    (fun s : Box N => (
      (⟨s.1.1, by have h := s.2.1; unfold leftCount at h; omega⟩,
       ⟨s.1.2.1, by have h := s.2.2.1; unfold rightCount at h; omega⟩,
       ⟨s.1.2.2, by have h := s.2.1; unfold leftCount at h; omega⟩) :
       Fin (N + 1) × Fin (N + 1) × Fin (N + 1)))
    (by
      rintro ⟨⟨u,v,w⟩, hu⟩ ⟨⟨x,y,z⟩, hx⟩ h
      simpa only [Prod.mk.injEq, Fin.mk.injEq, Subtype.mk.injEq] using h)

private noncomputable def extend {N : ℕ} (f : Box N → ℝ) (s : State) : ℝ :=
  open Classical in if h : inBox N s then f ⟨s,h⟩ else 0

private noncomputable def killed {N : ℕ} (ρ a b : ℝ) (f : Box N → ℝ)
    (s : Box N) : ℝ :=
  if s.1 = (0, 0, 0) then f s
  else cost a b s.1 * f s - generator ρ (extend f) s.1

private theorem killed_apply_add {N : ℕ} (ρ a b : ℝ) (f g : Box N → ℝ) (s : Box N) :
    killed ρ a b (f + g) s = killed ρ a b f s + killed ρ a b g s := by
  classical
  by_cases hs : s.1 = (0, 0, 0)
  · simp [killed, hs]
  simp only [killed, hs, ite_false, generator, Pi.add_apply, extend]
  simp_rw [show ∀ j : Fin 7, (if h : inBox N (transitions s.1 j) then f ⟨_,h⟩ + g ⟨_,h⟩
      else 0) = (if h : inBox N (transitions s.1 j) then f ⟨_,h⟩ else 0)
        + (if h : inBox N (transitions s.1 j) then g ⟨_,h⟩ else 0) by
      intro j
      split <;> simp_all]
  simp only [dite_eq_left s.2]
  simp_rw [show ∀ j : Fin 7, rate ρ s.1 j *
    ((if h : inBox N (transitions s.1 j) then f ⟨_,h⟩ else 0) +
      (if h : inBox N (transitions s.1 j) then g ⟨_,h⟩ else 0) - (f s + g s)) =
    rate ρ s.1 j * ((if h : inBox N (transitions s.1 j) then f ⟨_,h⟩ else 0) - f s) +
      rate ρ s.1 j * ((if h : inBox N (transitions s.1 j) then g ⟨_,h⟩ else 0) - g s)
    by intro j; ring]
  rw [Finset.sum_add_distrib]
  ring

private theorem killed_apply_smul {N : ℕ} (ρ a b c : ℝ) (f : Box N → ℝ) (s : Box N) :
    killed ρ a b (c • f) s = c * killed ρ a b f s := by
  classical
  by_cases hs : s.1 = (0, 0, 0)
  · simp [killed, hs, smul_eq_mul]
  simp only [killed, hs, ite_false, generator, Pi.smul_apply, smul_eq_mul, extend, dite_eq_left s.2]
  simp_rw [show ∀ j : Fin 7, (if h : inBox N (transitions s.1 j)
    then c * f ⟨_,h⟩ else 0) = c * (if h : inBox N (transitions s.1 j)
    then f ⟨_,h⟩ else 0) by intro j; split <;> simp_all]
  simp_rw [show ∀ j : Fin 7, rate ρ s.1 j *
    (c * (if h : inBox N (transitions s.1 j) then f ⟨_,h⟩ else 0) - c * f s) =
    c * (rate ρ s.1 j * ((if h : inBox N (transitions s.1 j) then f ⟨_,h⟩ else 0) - f s))
    by intro j; ring]
  rw [← Finset.mul_sum]
  ring

private noncomputable def killedMap (N : ℕ) (ρ a b : ℝ) :
    (Box N → ℝ) →ₗ[ℝ] (Box N → ℝ) where
  toFun f := killed ρ a b f
  map_add' f g := funext (killed_apply_add ρ a b f g)
  map_smul' c f := funext (killed_apply_smul ρ a b c f)

private theorem killed_nonneg {N : ℕ} {ρ a b : ℝ}
    (hρ : 0 ≤ ρ) (ha : 0 < a) (hb : 0 < b) (f : Box N → ℝ)
    (hf : ∀ s, 0 ≤ killed ρ a b f s) : ∀ s, 0 ≤ f s := by
  classical
  let _ : Fintype (Box N) := Fintype.ofFinite _
  obtain ⟨m, _, hm⟩ := (Finset.univ : Finset (Box N)).exists_min_image f
    ⟨⟨(0, 0, 0),box_zero N⟩, Finset.mem_univ _⟩
  suffices hmin : 0 ≤ f m by
    exact fun s => hmin.trans (hm s (Finset.mem_univ _))
  by_contra! hneg
  have hzero : m.1 ≠ (0, 0, 0) := by
    intro h
    exact (not_le_of_gt hneg) (by simpa [killed,h] using hf m)
  have hgen : 0 ≤ generator ρ (extend f) m.1 := by
    unfold generator
    refine Finset.sum_nonneg fun j _ => ?_
    by_cases hr : rate ρ m.1 j = 0
    · simp [hr]
    have hj := inBox_transitions m.2 (active_of_rate_ne_zero hr)
    exact mul_nonneg (rate_nonneg hρ _ _)
      (by simpa [extend, hj, m.2, sub_nonneg] using hm ⟨_,hj⟩ (Finset.mem_univ _))
  have hbad : cost a b m.1 * f m < 0 := mul_neg_of_pos_of_neg (cost_pos ha hb hzero) hneg
  have h := hf m
  simp only [killed, hzero, ite_false] at h
  linarith

theorem globally_bounded_solution_exists (N : ℕ) {ρ a b : ℝ}
    (hρ : 0 ≤ ρ) (ha : 0 < a) (hb : 0 < b) :
    ∃ f : State → ℝ, IsSolution N ρ a b f ∧
      ∀ s, 0 ≤ f s ∧ f s ≤ 1 := by
  classical
  let _ : Fintype (Box N) := Fintype.ofFinite _
  let L := killedMap N ρ a b
  have hker (f : Box N → ℝ) (hf : L f = 0) : f = 0 := by
    have hLf (s : Box N) : killed ρ a b f s = 0 := congrFun hf s
    have hLneg : L (-f) = 0 := by rw [map_neg, hf, neg_zero]
    have hneg (s : Box N) : killed ρ a b (-f) s = 0 := congrFun hLneg s
    funext s
    have hl := killed_nonneg hρ ha hb f (fun t => (hLf t).ge) s
    have hu := killed_nonneg hρ ha hb (-f) (fun t => (hneg t).ge) s
    change 0 ≤ -f s at hu
    change f s = 0
    linarith
  have hinj : Function.Injective L := by
    intro f g hfg
    have hz : L (f - g) = 0 := by rw [map_sub, hfg, sub_self]
    exact sub_eq_zero.mp (hker _ hz)
  let rhs (s : Box N) : ℝ := if s.1 = (0,0,0) then 1 else 0
  obtain ⟨f, hf⟩ := LinearMap.injective_iff_surjective.mp hinj rhs
  have hLf (s : Box N) : killed ρ a b f s = rhs s := congrFun hf s
  have hunit (s : Box N) : rhs s ≤ killed ρ a b (fun _ => 1) s := by
    by_cases hs : s.1 = (0,0,0)
    · simp [rhs, killed, hs]
    have hg : generator ρ (extend (fun _ : Box N => 1)) s.1 = 0 := by
      unfold generator
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hr : rate ρ s.1 j = 0
      · simp [hr]
      have hj := inBox_transitions s.2 (active_of_rate_ne_zero hr)
      simp [extend, hj, s.2]
    simp [rhs, killed, hs, hg, (cost_pos ha hb hs).le]
  have hl := killed_nonneg hρ ha hb f (by intro s; rw [hLf]; unfold rhs; split <;> norm_num)
  have hu := killed_nonneg hρ ha hb ((fun _ => 1) - f) (by
    intro s
    change 0 ≤ L ((fun _ => 1) - f) s
    rw [map_sub, hf]
    exact sub_nonneg.mpr (hunit s))
  refine ⟨extend f, ⟨?_, ?_⟩, ?_⟩
  · simpa [extend, box_zero, killed, rhs] using hLf ⟨(0, 0, 0), box_zero N⟩
  · intro s hs
    by_cases hz : s = (0, 0, 0)
    · subst s
      simp [generator, rate, cost, leftCount, rightCount, Fin.sum_univ_succ]
    have he := hLf ⟨s, hs⟩
    simp [killed, rhs, hz] at he
    simpa [extend, hs] using (sub_eq_zero.mp he).symm
  · intro s
    by_cases hs : inBox N s
    · exact ⟨by simpa [extend, hs] using hl ⟨s, hs⟩,
        by simpa [extend, hs, sub_nonneg] using hu ⟨s, hs⟩⟩
    · simp [extend, hs]

theorem bounded_solution_exists (N : ℕ) {ρ a b : ℝ}
    (hρ : 0 ≤ ρ) (ha : 0 < a) (hb : 0 < b) :
    ∃ f : State → ℝ, IsSolution N ρ a b f ∧
      ∀ s, inBox N s → 0 ≤ f s ∧ f s ≤ 1 := by
  obtain ⟨f, hf, hbnd⟩ := globally_bounded_solution_exists N hρ ha hb
  exact ⟨f, hf, fun s _ => hbnd s⟩

end Rhone.Coalescent.ParityCount
