/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.Structured.TorusFourierGreen
public import Rhone.Coalescent.Structured.TorusCoalescentLimitAux
public import Rhone.Coalescent.KingmanPartition
public import Rhone.MarkovChain.JumpHoldLaplace
public import Rhone.MarkovChain.PathConvergence.SkorokhodTightFDD
public import Rhone.MarkovChain.PathConvergence.SkorokhodMismatchLaw
public import Rhone.Probability.Skorokhod.SeparatedMeshCompactness
public import Rhone.MarkovChain.JumpProcesses.FiniteRatePathLaw
public import Mathlib.Topology.ContinuousMap.Weierstrass
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Rhone.MarkovChain.JumpProcesses.CoarseningJumpBound
public import Rhone.MarkovChain.JumpProcesses.UncappedJumpHoldProjectivity

/-! # Kingman coalescent scaling limit on the 2D discrete torus -/

@[expose] public section

namespace Rhone.Coalescent

open Finset Filter Topology MeasureTheory Rhone.MarkovChain NormedSpace
open Rhone.Coalescent.SteppingStoneIBD Rhone.Coalescent.Torus2DFourierGreen
open Rhone.MarkovChain.External.RandomTrees.Skorokhod
open scoped ENNReal Polynomial Matrix

section MultiLineageBounds

variable {α : Type*} [Fintype α] [DecidableEq α]
variable (L : ℕ) [NeZero L]

/-- Source: berestycki2009, sec. 5.4, Thm. 5.8, pp. 143–144. -/
noncomputable def fiberQ (ν γ : ℝ) (hν : 0 ≤ ν) (π : Finpartition (univ : Finset α)) :
    Matrix (π.parts → FiniteTorus 2 L) (π.parts → FiniteTorus 2 L) ℝ :=
  fun f g =>
    prodWalkQ L π.parts ν hν f g -
      if g = f then ∑ s ∈ powersetCard 2 π.parts, if pairCoLocated L f s then γ else 0 else 0

theorem fiberQ_off_diag_nonneg {ν γ : ℝ} (hν : 0 ≤ ν) (π : Finpartition (univ : Finset α))
    (f g : π.parts → FiniteTorus 2 L) (hfg : f ≠ g) :
    0 ≤ fiberQ L ν γ hν π f g := by
  dsimp [fiberQ]
  rw [ite_eq_right hfg.symm, sub_zero]
  exact prodWalkQ_off_diag_nonneg L hν f g hfg

theorem fiberQ_le_prodWalkQ {ν γ : ℝ} (hν : 0 ≤ ν) (hγ : 0 ≤ γ)
    (π : Finpartition (univ : Finset α)) (f g : π.parts → FiniteTorus 2 L) :
    fiberQ L ν γ hν π f g ≤ prodWalkQ L π.parts ν hν f g := by
  dsimp [fiberQ]
  have hnn : 0 ≤ if g = f then
      ∑ s ∈ powersetCard 2 π.parts, if pairCoLocated L f s then γ else 0 else 0 := by
    split_ifs
    · exact Finset.sum_nonneg fun s _ => by split_ifs <;> linarith
    · exact le_rfl
  linarith

theorem fiberQ_le_singlePairWalkQ {ν γ : ℝ} (hν : 0 ≤ ν) (hγ : 0 ≤ γ)
    (π : Finpartition (univ : Finset α)) {a b : π.parts} (hab : a ≠ b)
    (f g : π.parts → FiniteTorus 2 L) :
    fiberQ L ν γ hν π f g ≤ singlePairWalkQ L ν γ hν a b f g := by
  dsimp [fiberQ, singlePairWalkQ]
  by_cases hgf : g = f
  · subst hgf
    simp only [↓reduceIte, and_true]
    have hmem : ({a.1, b.1} : Finset (Finset α)) ∈ powersetCard 2 π.parts := by
      rw [Finset.mem_powersetCard]
      refine ⟨?_, Finset.card_pair (fun h => hab (Subtype.ext h))⟩
      intro c hc
      rcases Finset.mem_insert.1 hc with rfl | hc
      · exact a.2
      · rw [Finset.mem_singleton.1 hc]; exact b.2
    have hle : (if pairCoLocated L g {a.1, b.1} then γ else 0) ≤
        ∑ s ∈ powersetCard 2 π.parts, if pairCoLocated L g s then γ else 0 :=
      Finset.single_le_sum (f := fun s => if pairCoLocated L g s then γ else 0)
        (fun s _ => by split_ifs <;> linarith) hmem
    by_cases hgab : g a = g b
    · rw [ite_eq_left hgab]
      rw [ite_eq_left ((pairCoLocated_pair_iff L g a b).2 hgab)] at hle
      linarith
    · rw [ite_eq_right hgab]
      rw [ite_eq_right (mt (pairCoLocated_pair_iff L g a b).1 hgab)] at hle
      linarith
  · simp [hgf]

theorem singlePairWalkQ_off_diag_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ν γ : ℝ} (hν : 0 ≤ ν) (i0 i1 : ι) (f g : ι → FiniteTorus 2 L) (hfg : f ≠ g) :
    0 ≤ singlePairWalkQ L ν γ hν i0 i1 f g := by
  dsimp [singlePairWalkQ]
  rw [ite_eq_right (fun h => hfg h.2.symm), sub_zero]
  exact prodWalkQ_off_diag_nonneg L hν f g hfg

omit [NeZero L] in
private theorem mergeConfig_ne_self {π : Finpartition (univ : Finset α)}
    (f : π.parts → FiniteTorus 2 L) {s : Finset (Finset α)}
    (hs : s ∈ powersetCard 2 π.parts) :
    mergeConfig L f s ≠ ⟨π, f⟩ := by
  intro h
  have h1 : mergeBlocks π s = π := congrArg Sigma.fst h
  have hcard := card_parts_mergeBlocks (Finset.mem_powersetCard.1 hs).1
    (Finset.mem_powersetCard.1 hs).2
  rw [h1] at hcard
  omega

theorem torus2CoalChain_Q_same_part {ν γ : ℝ} (hν : 0 ≤ ν) (hγ : 0 ≤ γ)
    (π : Finpartition (univ : Finset α)) (f g : π.parts → FiniteTorus 2 L) :
    (torus2CoalChain α L ν γ hν hγ).Q ⟨π, f⟩ ⟨π, g⟩ = fiberQ L ν γ hν π f g := by
  dsimp [torus2CoalChain, fiberQ]
  have hterm (s : Finset (Finset α)) (hs : s ∈ powersetCard 2 π.parts) :
      (if pairCoLocated L f s then
        (if (⟨π, g⟩ : SpatialConfig α L) = mergeConfig L f s then γ else 0) -
          (if (⟨π, g⟩ : SpatialConfig α L) = ⟨π, f⟩ then γ else 0)
      else 0) =
      -(if g = f then (if pairCoLocated L f s then γ else 0) else 0) := by
    have hne : (⟨π, g⟩ : SpatialConfig α L) ≠ mergeConfig L f s := by
      intro h
      have h1 : π = mergeBlocks π s := congrArg Sigma.fst h
      have hcard := card_parts_mergeBlocks (Finset.mem_powersetCard.1 hs).1
        (Finset.mem_powersetCard.1 hs).2
      rw [← h1] at hcard
      omega
    have heq : ((⟨π, g⟩ : SpatialConfig α L) = ⟨π, f⟩) ↔ g = f := by simp
    rw [ite_eq_right hne, zero_sub]
    by_cases hgf : g = f
    · rw [ite_eq_left (heq.2 hgf), ite_eq_left hgf]
      split_ifs <;> ring
    · rw [ite_eq_right (mt heq.1 hgf), ite_eq_right hgf]
      split_ifs <;> ring
  rw [ite_eq_left rfl, Finset.sum_congr rfl hterm, Finset.sum_neg_distrib, ← sub_eq_add_neg]
  congr 1
  by_cases hgf : g = f
  · rw [ite_eq_left hgf]
    exact Finset.sum_congr rfl fun s _ => ite_eq_left hgf
  · rw [ite_eq_right hgf]
    exact Finset.sum_eq_zero fun s _ => ite_eq_right hgf

theorem torus2CoalChain_semigroup_same_part {ν γ : ℝ} (hν : 0 ≤ ν) (hγ : 0 ≤ γ)
    (t : ℝ) (π : Finpartition (univ : Finset α)) (f g : π.parts → FiniteTorus 2 L) :
    (torus2CoalChain α L ν γ hν hγ).semigroup t ⟨π, f⟩ ⟨π, g⟩ =
      (exp (t • fiberQ L ν γ hν π)) f g := by
  let R := torus2CoalChain α L ν γ hν hγ
  let Adiag : Matrix (SpatialConfig α L) (SpatialConfig α L) ℝ :=
    fun u v => if u.1 = v.1 then R.Q u v else 0
  have h1 := matrix_exp_block_upper_diag (p := Sigma.fst)
    (torus2CoalChain_Q_mono L hν hγ) t ⟨π, f⟩ ⟨π, g⟩ rfl
  change R.semigroup t ⟨π, f⟩ ⟨π, g⟩ = (exp (t • Adiag)) ⟨π, f⟩ ⟨π, g⟩ at h1
  rw [h1]
  let M : ℝ → Matrix (π.parts → FiniteTorus 2 L) (π.parts → FiniteTorus 2 L) ℝ :=
    fun s a b => (exp (s • Adiag)) ⟨π, a⟩ ⟨π, b⟩
  have hM0 : M 0 = 1 := by
    ext a b
    simp [M, Matrix.one_apply]
  have hMd : ∀ s a b, HasDerivAt (fun u => M u a b) ((fiberQ L ν γ hν π * M s) a b) s := by
    intro s a b
    open scoped Matrix.Norms.Operator in
    have hd := ((LinearMap.toContinuousLinearMap
        (Matrix.entryLinearMap ℝ ℝ (⟨π, a⟩ : SpatialConfig α L) ⟨π, b⟩)).hasFDerivAt
        (x := exp (s • Adiag))).comp_hasDerivAt s (hasDerivAt_exp_smul_const' (𝕂 := ℝ) Adiag s)
    have hd' : HasDerivAt (fun u => M u a b) ((Adiag * exp (s • Adiag)) ⟨π, a⟩ ⟨π, b⟩) s := hd
    refine hd'.congr_deriv ?_
    rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_sigma]
    rw [Finset.sum_eq_single π]
    · refine Finset.sum_congr rfl fun c _ => ?_
      dsimp [Adiag, M]
      rw [ite_eq_left rfl, torus2CoalChain_Q_same_part]
    · intro σ _ hσ
      refine Finset.sum_eq_zero fun c _ => ?_
      dsimp [Adiag]
      rw [ite_eq_right hσ.symm, zero_mul]
    · intro h; exact (h (Finset.mem_univ π)).elim
  exact congrFun (congrFun (matrix_exp_ode_unique (fiberQ L ν γ hν π) M hM0 hMd t) f) g

theorem torus2CoalChain_semigroup_diff_part {ν γ : ℝ} (hν : 0 ≤ ν) (hγ : 0 ≤ γ)
    (t : ℝ) (π : Finpartition (univ : Finset α)) (f : π.parts → FiniteTorus 2 L)
    (y : SpatialConfig α L) (hne : π ≠ y.1) :
    (torus2CoalChain α L ν γ hν hγ).semigroup t ⟨π, f⟩ y =
      ∫ u in (0 : ℝ)..t,
        ∑ g : π.parts → FiniteTorus 2 L,
          (exp (u • fiberQ L ν γ hν π)) f g *
            ∑ s ∈ powersetCard 2 π.parts,
              (if pairCoLocated L g s then γ else 0) *
                (torus2CoalChain α L ν γ hν hγ).semigroup (t - u) (mergeConfig L g s) y := by
  let R := torus2CoalChain α L ν γ hν hγ
  let Adiag : Matrix (SpatialConfig α L) (SpatialConfig α L) ℝ :=
    fun u v => if u.1 = v.1 then R.Q u v else 0
  let Aoff : Matrix (SpatialConfig α L) (SpatialConfig α L) ℝ :=
    fun u v => if u.1 = v.1 then 0 else R.Q u v
  have h := matrix_exp_block_upper_off (p := Sigma.fst)
    (torus2CoalChain_Q_mono L hν hγ) t ⟨π, f⟩ y hne
  change R.semigroup t ⟨π, f⟩ y =
    ∫ u in (0 : ℝ)..t, (exp (u • Adiag) * Aoff * R.semigroup (t - u)) ⟨π, f⟩ y at h
  rw [h]
  refine intervalIntegral.integral_congr fun u _ => ?_
  rw [Matrix.mul_apply]
  have hAdiag_eq (v : SpatialConfig α L) :
      (exp (u • Adiag)) ⟨π, f⟩ v =
        if hv : v.1 = π then (exp (u • fiberQ L ν γ hν π)) f (hv ▸ v.2) else 0 := by
    by_cases hv : v.1 = π
    · rcases v with ⟨σ, g⟩
      dsimp at hv
      subst hv
      rw [dite_eq_left rfl]
      have h1 := matrix_exp_block_upper_diag (p := Sigma.fst)
        (torus2CoalChain_Q_mono L hν hγ) u ⟨σ, f⟩ ⟨σ, g⟩ rfl
      change R.semigroup u ⟨σ, f⟩ ⟨σ, g⟩ = (exp (u • Adiag)) ⟨σ, f⟩ ⟨σ, g⟩ at h1
      rw [← h1, torus2CoalChain_semigroup_same_part]
    · rw [dite_eq_right hv]
      exact matrix_exp_eq_zero_of_block_diag (p := Sigma.fst)
        (fun a b hab => by by_contra hne'; exact hab (by dsimp [Adiag]; rw [ite_eq_right hne']))
        u (Ne.symm hv)
  have hmul_w (w : SpatialConfig α L) :
      (exp (u • Adiag) * Aoff) ⟨π, f⟩ w =
        ∑ g : π.parts → FiniteTorus 2 L,
          (exp (u • fiberQ L ν γ hν π)) f g * Aoff ⟨π, g⟩ w := by
    rw [Matrix.mul_apply, Fintype.sum_sigma]
    rw [Finset.sum_eq_single π]
    · refine Finset.sum_congr rfl fun g _ => ?_
      rw [hAdiag_eq ⟨π, g⟩, dite_eq_left rfl]
    · intro σ _ hσ
      refine Finset.sum_eq_zero fun g _ => ?_
      rw [hAdiag_eq ⟨σ, g⟩, dite_eq_right hσ, zero_mul]
    · intro h'; exact (h' (Finset.mem_univ π)).elim
  simp_rw [hmul_w, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => ?_
  have hAoff_g (w : SpatialConfig α L) :
      Aoff ⟨π, g⟩ w =
        ∑ s ∈ powersetCard 2 π.parts,
          if pairCoLocated L g s then (if w = mergeConfig L g s then γ else 0) else 0 := by
    by_cases hw : π = w.1
    · dsimp [Aoff]
      rw [ite_eq_left hw]
      symm
      refine Finset.sum_eq_zero fun s hs => ?_
      have hne_m : w ≠ mergeConfig L g s := by
        intro heq
        have h1 : π = mergeBlocks π s := hw.trans (congrArg Sigma.fst heq)
        have hcard := card_parts_mergeBlocks (Finset.mem_powersetCard.1 hs).1
          (Finset.mem_powersetCard.1 hs).2
        rw [← h1] at hcard
        omega
      simp [hne_m]
    · dsimp [Aoff, R, torus2CoalChain]
      rw [ite_eq_right hw, dite_eq_right hw, zero_add]
      refine Finset.sum_congr rfl fun s _ => ?_
      have hne_x : w ≠ ⟨π, g⟩ := fun heq => hw (congrArg Sigma.fst heq).symm
      simp [hne_x]
  simp_rw [mul_assoc, ← Finset.mul_sum]
  congr 1
  simp_rw [hAoff_g, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases hcol : pairCoLocated L g s
  · simp_rw [ite_eq_left hcol]
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rfl
  · simp_rw [ite_eq_right hcol]
    simp

/-- Source: berestycki2009, sec. 5.4, Thm. 5.8, pp. 143–144. -/
noncomputable def fiberPartProb {ν γ : ℝ} (hν : 0 ≤ ν) (hγ : 0 ≤ γ)
    (π σ : Finpartition (univ : Finset α)) (t : ℝ) : ℝ :=
  (((L : ℝ) ^ 2)⁻¹ ^ π.parts.card) *
    ∑ f : π.parts → FiniteTorus 2 L, ∑ g : σ.parts → FiniteTorus 2 L,
      (torus2CoalChain α L ν γ hν hγ).semigroup t ⟨π, f⟩ ⟨σ, g⟩

theorem fiberPartProb_nonneg {ν γ : ℝ} (hν : 0 ≤ ν) (hγ : 0 ≤ γ)
    (π σ : Finpartition (univ : Finset α)) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ fiberPartProb L hν hγ π σ t :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    (torus2CoalChain α L ν γ hν hγ).semigroup_nonneg ht _ _)

theorem fiberPartProb_sum {ν γ : ℝ} (hν : 0 ≤ ν) (hγ : 0 ≤ γ)
    (π : Finpartition (univ : Finset α)) (t : ℝ) :
    ∑ σ : Finpartition (univ : Finset α), fiberPartProb L hν hγ π σ t = 1 := by
  have hLpos : (0 : ℝ) < (L : ℝ) ^ 2 := by
    have : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
    positivity
  unfold fiberPartProb
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hrow (f : π.parts → FiniteTorus 2 L) :
      ∑ σ : Finpartition (univ : Finset α), ∑ g : σ.parts → FiniteTorus 2 L,
          (torus2CoalChain α L ν γ hν hγ).semigroup t ⟨π, f⟩ ⟨σ, g⟩ = 1 := by
    rw [← Fintype.sum_sigma]
    exact (torus2CoalChain α L ν γ hν hγ).semigroup_row_sum t ⟨π, f⟩
  have hcardT : Fintype.card (FiniteTorus 2 L) = L ^ 2 := by simp [FiniteTorus, ZMod.card]
  simp_rw [hrow]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_coe, hcardT,
    nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_pow, ← mul_pow, inv_mul_cancel₀ hLpos.ne',
    one_pow]

theorem fiberPartProb_eq_zero_of_not_le {ν γ : ℝ} (hν : 0 ≤ ν) (hγ : 0 ≤ γ)
    {π σ : Finpartition (univ : Finset α)} (hnot : ¬ π ≤ σ) (t : ℝ) :
    fiberPartProb L hν hγ π σ t = 0 := by
  unfold fiberPartProb
  have h0 (f : π.parts → FiniteTorus 2 L) (g : σ.parts → FiniteTorus 2 L) :
      (torus2CoalChain α L ν γ hν hγ).semigroup t ⟨π, f⟩ ⟨σ, g⟩ = 0 :=
    matrix_exp_eq_zero_of_preorder (p := Sigma.fst) (torus2CoalChain_Q_mono L hν hγ) t hnot
  simp [h0]

theorem fiberPartProb_eq_uniform_sum {ν γ : ℝ} (hν : 0 ≤ ν) (hγ : 0 ≤ γ)
    (π σ : Finpartition (univ : Finset α)) (t : ℝ) :
    fiberPartProb L hν hγ π σ t =
      ∑ x : SpatialConfig α L, fiberUnif L π x *
        ∑ g : σ.parts → FiniteTorus 2 L,
          (torus2CoalChain α L ν γ hν hγ).semigroup t x ⟨σ, g⟩ := by
  rw [Fintype.sum_sigma, Finset.sum_eq_single π]
  · simp [fiberPartProb, fiberUnif, Finset.mul_sum]
  · intro τ _ hτ
    refine Finset.sum_eq_zero fun f _ => by simp [fiberUnif, hτ]
  · intro h; exact (h (Finset.mem_univ π)).elim

private theorem continuous_fiber_duhamel {ν γ : ℝ} (hν : 0 ≤ ν) (hγ : 0 ≤ γ)
    (t : ℝ) (π : Finpartition (univ : Finset α)) (f : π.parts → FiniteTorus 2 L)
    (y : SpatialConfig α L) :
    Continuous (fun u : ℝ =>
      ∑ g : π.parts → FiniteTorus 2 L,
        (exp (u • fiberQ L ν γ hν π)) f g *
          ∑ s ∈ powersetCard 2 π.parts,
            (if pairCoLocated L g s then γ else 0) *
              (torus2CoalChain α L ν γ hν hγ).semigroup (t - u) (mergeConfig L g s) y) := by
  refine continuous_finsetSum _ fun g _ => ?_
  have hc1 : Continuous (fun u : ℝ => (exp (u • fiberQ L ν γ hν π)) f g) := by
    refine continuous_iff_continuousAt.2 fun u => ?_
    open scoped Matrix.Norms.Operator in
    exact (((LinearMap.toContinuousLinearMap
      (Matrix.entryLinearMap ℝ ℝ f g)).hasFDerivAt
      (x := exp (u • fiberQ L ν γ hν π))).comp_hasDerivAt u
      (hasDerivAt_exp_smul_const (𝕂 := ℝ) (fiberQ L ν γ hν π) u)).continuousAt
  refine hc1.mul (continuous_finsetSum _ fun s _ => continuous_const.mul ?_)
  exact (continuous_iff_continuousAt.2 fun r =>
    ((torus2CoalChain α L ν γ hν hγ).hasDerivAt_semigroup r
      (mergeConfig L g s) y).continuousAt).comp
    (continuous_const.sub continuous_id)

private theorem pair_subset_exists {π : Finpartition (univ : Finset α)} {s : Finset (Finset α)}
    (hs : s ∈ powersetCard 2 π.parts) :
    ∃ a b : π.parts, a ≠ b ∧ s = {a.1, b.1} := by
  obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.1 (Finset.mem_powersetCard.1 hs).2
  have hsub := (Finset.mem_powersetCard.1 hs).1
  have hu : u ∈ π.parts := hsub (by simp)
  have hv : v ∈ π.parts := hsub (by simp)
  exact ⟨⟨u, hu⟩, ⟨v, hv⟩, fun h => huv (congrArg Subtype.val h), rfl⟩

/-- Source: berestycki2009, sec. 5.4, Thm. 5.8, pp. 143–144. -/
theorem torus2Coal_total_exit_le {ν γ t : ℝ} (hν : 0 ≤ ν) (hγ : 0 ≤ γ) (ht : 0 ≤ t)
    (π : Finpartition (univ : Finset α)) :
    let R2 := torus2PairChain L ν γ hν hγ
    let p2 (u : ℝ) : ℝ := ((L : ℝ) ^ 2)⁻¹ * ∑ z : FiniteTorus 2 L, R2.semigroup u (some z) none
    ∑ σ with σ ≠ π, fiberPartProb L hν hγ π σ t ≤
      ((π.parts.card).choose 2 : ℝ) * p2 t := by
  intro R2 p2
  let R := torus2CoalChain α L ν γ hν hγ
  let dens : ℝ → ℝ := fun u =>
    ((L : ℝ) ^ 2)⁻¹ * ∑ w : FiniteTorus 2 L, γ * R2.semigroup u (some w) (some 0)
  have hdens_int : ∫ u in (0 : ℝ)..t, dens u = p2 t := by
    dsimp [dens, p2]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum]
    · congr 1
      exact Finset.sum_congr rfl fun w _ => pairCoalDensity_integral L hν hγ t w
    · intro w _
      exact (continuous_const.mul (continuous_iff_continuousAt.2 fun u =>
        (R2.hasDerivAt_semigroup u (some w) (some 0)).continuousAt)).intervalIntegrable 0 t
  have hsum_eq :
      ∑ σ with σ ≠ π, fiberPartProb L hν hγ π σ t =
        ∫ u in (0 : ℝ)..t, (((L : ℝ) ^ 2)⁻¹ ^ π.parts.card) *
          ∑ f : π.parts → FiniteTorus 2 L, ∑ g : π.parts → FiniteTorus 2 L,
            (exp (u • fiberQ L ν γ hν π)) f g *
              ∑ s ∈ powersetCard 2 π.parts,
                (if pairCoLocated L g s then γ else 0) *
                  ∑ σ with σ ≠ π, ∑ y : σ.parts → FiniteTorus 2 L,
                    R.semigroup (t - u) (mergeConfig L g s) ⟨σ, y⟩ := by
    have h1 (σ : Finpartition (univ : Finset α)) (hσ : σ ∈ Finset.univ.filter (· ≠ π)) :
        fiberPartProb L hν hγ π σ t =
          ∫ u in (0 : ℝ)..t, (((L : ℝ) ^ 2)⁻¹ ^ π.parts.card) *
            ∑ f : π.parts → FiniteTorus 2 L, ∑ y : σ.parts → FiniteTorus 2 L,
              ∑ g : π.parts → FiniteTorus 2 L,
                (exp (u • fiberQ L ν γ hν π)) f g *
                  ∑ s ∈ powersetCard 2 π.parts,
                    (if pairCoLocated L g s then γ else 0) *
                      R.semigroup (t - u) (mergeConfig L g s) ⟨σ, y⟩ := by
      have hne : π ≠ σ := (Finset.mem_filter.1 hσ).2.symm
      unfold fiberPartProb
      have hfg (f : π.parts → FiniteTorus 2 L) :
          ∑ y : σ.parts → FiniteTorus 2 L, R.semigroup t ⟨π, f⟩ ⟨σ, y⟩ =
            ∫ u in (0 : ℝ)..t, ∑ y : σ.parts → FiniteTorus 2 L,
              ∑ g : π.parts → FiniteTorus 2 L,
                (exp (u • fiberQ L ν γ hν π)) f g *
                  ∑ s ∈ powersetCard 2 π.parts,
                    (if pairCoLocated L g s then γ else 0) *
                      R.semigroup (t - u) (mergeConfig L g s) ⟨σ, y⟩ := by
        rw [Finset.sum_congr rfl fun y _ =>
          torus2CoalChain_semigroup_diff_part L hν hγ t π f ⟨σ, y⟩ hne]
        exact (intervalIntegral.integral_finsetSum fun y _ =>
          (continuous_fiber_duhamel L hν hγ t π f ⟨σ, y⟩).intervalIntegrable 0 t).symm
      rw [Finset.sum_congr rfl fun f _ => hfg f]
      rw [← intervalIntegral.integral_finsetSum fun f _ =>
        (continuous_finsetSum _ fun y _ =>
          continuous_fiber_duhamel L hν hγ t π f ⟨σ, y⟩).intervalIntegrable 0 t,
        ← intervalIntegral.integral_const_mul]
    rw [Finset.sum_congr rfl h1, ← intervalIntegral.integral_finsetSum]
    · refine intervalIntegral.integral_congr fun u _ => ?_
      rw [← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun f _ => ?_
      have hswap :
          ∑ σ with σ ≠ π, ∑ y : σ.parts → FiniteTorus 2 L,
            ∑ g : π.parts → FiniteTorus 2 L,
              (exp (u • fiberQ L ν γ hν π)) f g *
                ∑ s ∈ powersetCard 2 π.parts,
                  (if pairCoLocated L g s then γ else 0) *
                    R.semigroup (t - u) (mergeConfig L g s) ⟨σ, y⟩ =
          ∑ g : π.parts → FiniteTorus 2 L,
            (exp (u • fiberQ L ν γ hν π)) f g *
              ∑ s ∈ powersetCard 2 π.parts,
                (if pairCoLocated L g s then γ else 0) *
                  ∑ σ with σ ≠ π, ∑ y : σ.parts → FiniteTorus 2 L,
                    R.semigroup (t - u) (mergeConfig L g s) ⟨σ, y⟩ := by
        have h1' (σ : Finpartition (univ : Finset α)) :
            ∑ y : σ.parts → FiniteTorus 2 L, ∑ g : π.parts → FiniteTorus 2 L,
              (exp (u • fiberQ L ν γ hν π)) f g *
                ∑ s ∈ powersetCard 2 π.parts,
                  (if pairCoLocated L g s then γ else 0) *
                    R.semigroup (t - u) (mergeConfig L g s) ⟨σ, y⟩ =
            ∑ g : π.parts → FiniteTorus 2 L, (exp (u • fiberQ L ν γ hν π)) f g *
              ∑ s ∈ powersetCard 2 π.parts, (if pairCoLocated L g s then γ else 0) *
                ∑ y : σ.parts → FiniteTorus 2 L,
                  R.semigroup (t - u) (mergeConfig L g s) ⟨σ, y⟩ := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun g _ => ?_
          rw [← Finset.mul_sum, Finset.sum_comm]
          congr 1
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [← Finset.mul_sum]
        simp_rw [h1']
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [← Finset.mul_sum]
      exact hswap
    · intro σ _
      exact (continuous_const.mul (continuous_finsetSum _ fun f _ =>
        continuous_finsetSum _ fun y _ =>
          continuous_fiber_duhamel L hν hγ t π f ⟨σ, y⟩)).intervalIntegrable 0 t
  rw [hsum_eq]
  have hbound_u (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) t) :
      (((L : ℝ) ^ 2)⁻¹ ^ π.parts.card) *
        ∑ f : π.parts → FiniteTorus 2 L, ∑ g : π.parts → FiniteTorus 2 L,
          (exp (u • fiberQ L ν γ hν π)) f g *
            ∑ s ∈ powersetCard 2 π.parts,
              (if pairCoLocated L g s then γ else 0) *
                ∑ σ with σ ≠ π, ∑ y : σ.parts → FiniteTorus 2 L,
                  R.semigroup (t - u) (mergeConfig L g s) ⟨σ, y⟩ ≤
        ((π.parts.card).choose 2 : ℝ) * dens u := by
    have htu : 0 ≤ t - u := sub_nonneg.2 hu.2
    have hle1 (g : π.parts → FiniteTorus 2 L) (s : Finset (Finset α)) :
        ∑ σ with σ ≠ π, ∑ y : σ.parts → FiniteTorus 2 L,
            R.semigroup (t - u) (mergeConfig L g s) ⟨σ, y⟩ ≤ 1 := by
      calc
        _ ≤ ∑ σ : Finpartition (univ : Finset α), ∑ y : σ.parts → FiniteTorus 2 L,
              R.semigroup (t - u) (mergeConfig L g s) ⟨σ, y⟩ :=
          Finset.sum_le_univ_sum_of_nonneg fun σ => Finset.sum_nonneg fun y _ =>
            R.semigroup_nonneg htu _ _
        _ = ∑ z : SpatialConfig α L, R.semigroup (t - u) (mergeConfig L g s) z :=
          (Fintype.sum_sigma _).symm
        _ = 1 := R.semigroup_row_sum (t - u) _
    have hstep1 :
        (((L : ℝ) ^ 2)⁻¹ ^ π.parts.card) *
          ∑ f : π.parts → FiniteTorus 2 L, ∑ g : π.parts → FiniteTorus 2 L,
            (exp (u • fiberQ L ν γ hν π)) f g *
              ∑ s ∈ powersetCard 2 π.parts,
                (if pairCoLocated L g s then γ else 0) *
                  ∑ σ with σ ≠ π, ∑ y : σ.parts → FiniteTorus 2 L,
                    R.semigroup (t - u) (mergeConfig L g s) ⟨σ, y⟩ ≤
          ∑ s ∈ powersetCard 2 π.parts,
            (((L : ℝ) ^ 2)⁻¹ ^ π.parts.card) *
              ∑ f : π.parts → FiniteTorus 2 L, ∑ g : π.parts → FiniteTorus 2 L,
                (exp (u • fiberQ L ν γ hν π)) f g *
                  (if pairCoLocated L g s then γ else 0) := by
      have hrew :
          ∑ s ∈ powersetCard 2 π.parts,
            (((L : ℝ) ^ 2)⁻¹ ^ π.parts.card) *
              ∑ f : π.parts → FiniteTorus 2 L, ∑ g : π.parts → FiniteTorus 2 L,
                (exp (u • fiberQ L ν γ hν π)) f g *
                  (if pairCoLocated L g s then γ else 0) =
          (((L : ℝ) ^ 2)⁻¹ ^ π.parts.card) *
            ∑ f : π.parts → FiniteTorus 2 L, ∑ g : π.parts → FiniteTorus 2 L,
              (exp (u • fiberQ L ν γ hν π)) f g *
                ∑ s ∈ powersetCard 2 π.parts,
                  (if pairCoLocated L g s then γ else 0) := by
        rw [← Finset.mul_sum]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun f _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun g _ => by rw [Finset.mul_sum]
      rw [hrew]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun f _ => Finset.sum_le_sum fun g _ =>
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ => ?_)
          (matrix_exp_entry_nonneg_of_off_diag_nonneg (fiberQ_off_diag_nonneg L hν π) hu.1 f g))
        (by positivity)
      calc
        (if pairCoLocated L g s then γ else 0) *
            ∑ σ with σ ≠ π, ∑ y : σ.parts → FiniteTorus 2 L,
              R.semigroup (t - u) (mergeConfig L g s) ⟨σ, y⟩
            ≤ (if pairCoLocated L g s then γ else 0) * 1 :=
          mul_le_mul_of_nonneg_left (hle1 g s) (by split_ifs <;> linarith)
        _ = if pairCoLocated L g s then γ else 0 := mul_one _
    have hterm_s (s : Finset (Finset α)) (hs : s ∈ powersetCard 2 π.parts) :
        (((L : ℝ) ^ 2)⁻¹ ^ π.parts.card) *
          ∑ f : π.parts → FiniteTorus 2 L, ∑ g : π.parts → FiniteTorus 2 L,
            (exp (u • fiberQ L ν γ hν π)) f g * (if pairCoLocated L g s then γ else 0) ≤
          dens u := by
      obtain ⟨a, b, hab, hsab⟩ := pair_subset_exists hs
      have hdom :
          ∑ f : π.parts → FiniteTorus 2 L, ∑ g : π.parts → FiniteTorus 2 L,
            (exp (u • fiberQ L ν γ hν π)) f g * (if pairCoLocated L g s then γ else 0) ≤
          ∑ f : π.parts → FiniteTorus 2 L, ∑ g : π.parts → FiniteTorus 2 L,
            (exp (u • singlePairWalkQ L ν γ hν a b)) f g *
              (if pairCoLocated L g s then γ else 0) * (1 : ℝ) := by
        refine Finset.sum_le_sum fun f _ => Finset.sum_le_sum fun g _ => ?_
        rw [mul_one]
        exact mul_le_mul_of_nonneg_right
          (matrix_exp_le_of_le (fiberQ_off_diag_nonneg L hν π)
            (singlePairWalkQ_off_diag_nonneg L hν a b)
            (fiberQ_le_singlePairWalkQ L hν hγ π hab) hu.1 f g)
          (by split_ifs <;> linarith)
      have heval := uniform_singlePair_merge_eval L hν hγ π hs hab hsab u (fun _ => (1 : ℝ))
      have hLpos : (0 : ℝ) < (L : ℝ) ^ 2 := by
        have : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
        positivity
      have h1_sum : (((L : ℝ) ^ 2)⁻¹ ^ (mergeBlocks π s).parts.card) *
          ∑ _g' : (mergeBlocks π s).parts → FiniteTorus 2 L, (1 : ℝ) = 1 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_coe,
          show Fintype.card (FiniteTorus 2 L) = L ^ 2 by simp [FiniteTorus, ZMod.card],
          nsmul_eq_mul, mul_one, Nat.cast_pow, ← mul_pow, inv_mul_cancel₀ hLpos.ne', one_pow]
      rw [h1_sum, mul_one] at heval
      calc
        _ ≤ (((L : ℝ) ^ 2)⁻¹ ^ π.parts.card) *
              ∑ f : π.parts → FiniteTorus 2 L, ∑ g : π.parts → FiniteTorus 2 L,
                (exp (u • singlePairWalkQ L ν γ hν a b)) f g *
                  (if pairCoLocated L g s then γ else 0) * (1 : ℝ) :=
          mul_le_mul_of_nonneg_left hdom (by positivity)
        _ = dens u := heval
    calc
      _ ≤ ∑ s ∈ powersetCard 2 π.parts, dens u :=
        hstep1.trans (Finset.sum_le_sum fun s hs => hterm_s s hs)
      _ = ((π.parts.card).choose 2 : ℝ) * dens u := by
        rw [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]
  have hcont_L : Continuous (fun u : ℝ =>
      (((L : ℝ) ^ 2)⁻¹ ^ π.parts.card) *
        ∑ f : π.parts → FiniteTorus 2 L, ∑ g : π.parts → FiniteTorus 2 L,
          (exp (u • fiberQ L ν γ hν π)) f g *
            ∑ s ∈ powersetCard 2 π.parts,
              (if pairCoLocated L g s then γ else 0) *
                ∑ σ with σ ≠ π, ∑ y : σ.parts → FiniteTorus 2 L,
                  R.semigroup (t - u) (mergeConfig L g s) ⟨σ, y⟩) := by
    refine continuous_const.mul (continuous_finsetSum _ fun f _ =>
      continuous_finsetSum _ fun g _ => ?_)
    have hc1 : Continuous (fun u : ℝ => (exp (u • fiberQ L ν γ hν π)) f g) := by
      refine continuous_iff_continuousAt.2 fun u => ?_
      open scoped Matrix.Norms.Operator in
      exact (((LinearMap.toContinuousLinearMap
        (Matrix.entryLinearMap ℝ ℝ f g)).hasFDerivAt
        (x := exp (u • fiberQ L ν γ hν π))).comp_hasDerivAt u
        (hasDerivAt_exp_smul_const (𝕂 := ℝ) (fiberQ L ν γ hν π) u)).continuousAt
    refine hc1.mul (continuous_finsetSum _ fun s _ => continuous_const.mul
      (continuous_finsetSum _ fun σ _ => continuous_finsetSum _ fun y _ => ?_))
    exact (continuous_iff_continuousAt.2 fun r =>
      (R.hasDerivAt_semigroup r (mergeConfig L g s) ⟨σ, y⟩).continuousAt).comp
      (continuous_const.sub continuous_id)
  have hcont_R : Continuous (fun u => ((π.parts.card).choose 2 : ℝ) * dens u) :=
    continuous_const.mul (continuous_const.mul (continuous_finsetSum _ fun w _ =>
      continuous_const.mul (continuous_iff_continuousAt.2 fun u =>
        (R2.hasDerivAt_semigroup u (some w) (some 0)).continuousAt)))
  calc
    _ ≤ ∫ u in (0 : ℝ)..t, ((π.parts.card).choose 2 : ℝ) * dens u :=
      intervalIntegral.integral_mono_on ht (hcont_L.intervalIntegrable 0 t)
        (hcont_R.intervalIntegrable 0 t) hbound_u
    _ = ((π.parts.card).choose 2 : ℝ) * p2 t := by
      rw [intervalIntegral.integral_const_mul, hdens_int]

/-- Source: berestycki2009, sec. 5.4, Thm. 5.8, pp. 143–144. -/
theorem torus2Coal_multi_merger_le {ν γ t : ℝ} (hν : 0 ≤ ν) (hγ : 0 ≤ γ) (ht : 0 ≤ t)
    (π : Finpartition (univ : Finset α)) :
    let R2 := torus2PairChain L ν γ hν hγ
    let p2 (u : ℝ) : ℝ := ((L : ℝ) ^ 2)⁻¹ * ∑ z : FiniteTorus 2 L, R2.semigroup u (some z) none
    ∑ σ with σ.parts.card + 2 ≤ π.parts.card, fiberPartProb L hν hγ π σ t ≤
      ((π.parts.card).choose 2 : ℝ) * (((π.parts.card - 1).choose 2 : ℝ) * (p2 t) ^ 2) := by
  intro R2 p2
  let R := torus2CoalChain α L ν γ hν hγ
  let dens : ℝ → ℝ := fun u =>
    ((L : ℝ) ^ 2)⁻¹ * ∑ w : FiniteTorus 2 L, γ * R2.semigroup u (some w) (some 0)
  have hdens_int : ∫ u in (0 : ℝ)..t, dens u = p2 t := by
    dsimp [dens, p2]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum]
    · congr 1
      exact Finset.sum_congr rfl fun w _ => pairCoalDensity_integral L hν hγ t w
    · intro w _
      exact (continuous_const.mul (continuous_iff_continuousAt.2 fun u =>
        (R2.hasDerivAt_semigroup u (some w) (some 0)).continuousAt)).intervalIntegrable 0 t
  have hsum_eq :
      ∑ σ with σ.parts.card + 2 ≤ π.parts.card, fiberPartProb L hν hγ π σ t =
        ∫ u in (0 : ℝ)..t, (((L : ℝ) ^ 2)⁻¹ ^ π.parts.card) *
          ∑ f : π.parts → FiniteTorus 2 L, ∑ g : π.parts → FiniteTorus 2 L,
            (exp (u • fiberQ L ν γ hν π)) f g *
              ∑ s ∈ powersetCard 2 π.parts,
                (if pairCoLocated L g s then γ else 0) *
                  ∑ σ with σ.parts.card + 2 ≤ π.parts.card, ∑ y : σ.parts → FiniteTorus 2 L,
                    R.semigroup (t - u) (mergeConfig L g s) ⟨σ, y⟩ := by
    have h1 (σ : Finpartition (univ : Finset α))
        (hσ : σ ∈ Finset.univ.filter (fun τ : Finpartition (univ : Finset α) =>
          τ.parts.card + 2 ≤ π.parts.card)) :
        fiberPartProb L hν hγ π σ t =
          ∫ u in (0 : ℝ)..t, (((L : ℝ) ^ 2)⁻¹ ^ π.parts.card) *
            ∑ f : π.parts → FiniteTorus 2 L, ∑ y : σ.parts → FiniteTorus 2 L,
              ∑ g : π.parts → FiniteTorus 2 L,
                (exp (u • fiberQ L ν γ hν π)) f g *
                  ∑ s ∈ powersetCard 2 π.parts,
                    (if pairCoLocated L g s then γ else 0) *
                      R.semigroup (t - u) (mergeConfig L g s) ⟨σ, y⟩ := by
      have hne : π ≠ σ := by
        intro heq; subst heq
        have hlt := (Finset.mem_filter.1 hσ).2
        omega
      unfold fiberPartProb
      have hfg (f : π.parts → FiniteTorus 2 L) :
          ∑ y : σ.parts → FiniteTorus 2 L, R.semigroup t ⟨π, f⟩ ⟨σ, y⟩ =
            ∫ u in (0 : ℝ)..t, ∑ y : σ.parts → FiniteTorus 2 L,
              ∑ g : π.parts → FiniteTorus 2 L,
                (exp (u • fiberQ L ν γ hν π)) f g *
                  ∑ s ∈ powersetCard 2 π.parts,
                    (if pairCoLocated L g s then γ else 0) *
                      R.semigroup (t - u) (mergeConfig L g s) ⟨σ, y⟩ := by
        rw [Finset.sum_congr rfl fun y _ =>
          torus2CoalChain_semigroup_diff_part L hν hγ t π f ⟨σ, y⟩ hne]
        exact (intervalIntegral.integral_finsetSum fun y _ =>
          (continuous_fiber_duhamel L hν hγ t π f ⟨σ, y⟩).intervalIntegrable 0 t).symm
      rw [Finset.sum_congr rfl fun f _ => hfg f]
      rw [← intervalIntegral.integral_finsetSum fun f _ =>
        (continuous_finsetSum _ fun y _ =>
          continuous_fiber_duhamel L hν hγ t π f ⟨σ, y⟩).intervalIntegrable 0 t,
        ← intervalIntegral.integral_const_mul]
    rw [Finset.sum_congr rfl h1, ← intervalIntegral.integral_finsetSum]
    · refine intervalIntegral.integral_congr fun u _ => ?_
      rw [← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun f _ => ?_
      have h1' (σ : Finpartition (univ : Finset α)) :
          ∑ y : σ.parts → FiniteTorus 2 L, ∑ g : π.parts → FiniteTorus 2 L,
            (exp (u • fiberQ L ν γ hν π)) f g *
              ∑ s ∈ powersetCard 2 π.parts,
                (if pairCoLocated L g s then γ else 0) *
                  R.semigroup (t - u) (mergeConfig L g s) ⟨σ, y⟩ =
          ∑ g : π.parts → FiniteTorus 2 L, (exp (u • fiberQ L ν γ hν π)) f g *
            ∑ s ∈ powersetCard 2 π.parts, (if pairCoLocated L g s then γ else 0) *
              ∑ y : σ.parts → FiniteTorus 2 L,
                R.semigroup (t - u) (mergeConfig L g s) ⟨σ, y⟩ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [← Finset.mul_sum]
      simp_rw [h1']
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [← Finset.mul_sum, Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [← Finset.mul_sum]
    · intro σ _
      exact (continuous_const.mul (continuous_finsetSum _ fun f _ =>
        continuous_finsetSum _ fun y _ =>
          continuous_fiber_duhamel L hν hγ t π f ⟨σ, y⟩)).intervalIntegrable 0 t
  rw [hsum_eq]
  have hp2_mono (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) t) : p2 (t - u) ≤ p2 t := by
    have htu : 0 ≤ t - u := sub_nonneg.2 hu.2
    dsimp [p2]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ => ?_) (by positivity)
    have hadd : R2.semigroup t (some z) none =
        ∑ w, R2.semigroup (t - u) (some z) w * R2.semigroup u w none := by
      have := R2.semigroup_add (t - u) u
      rw [sub_add_cancel] at this
      rw [this, Matrix.mul_apply]
    rw [hadd]
    calc
      R2.semigroup (t - u) (some z) none
          = R2.semigroup (t - u) (some z) none * R2.semigroup u none none := by
        rw [torus2PairChain_semigroup_none L hν hγ u, mul_one]
      _ ≤ ∑ w, R2.semigroup (t - u) (some z) w * R2.semigroup u w none :=
        Finset.single_le_sum
          (f := fun w => R2.semigroup (t - u) (some z) w * R2.semigroup u w none)
          (fun w _ => mul_nonneg (R2.semigroup_nonneg htu _ _) (R2.semigroup_nonneg hu.1 _ _))
          (Finset.mem_univ none)
  have hbound_u (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) t) :
      (((L : ℝ) ^ 2)⁻¹ ^ π.parts.card) *
        ∑ f : π.parts → FiniteTorus 2 L, ∑ g : π.parts → FiniteTorus 2 L,
          (exp (u • fiberQ L ν γ hν π)) f g *
            ∑ s ∈ powersetCard 2 π.parts,
              (if pairCoLocated L g s then γ else 0) *
                ∑ σ with σ.parts.card + 2 ≤ π.parts.card, ∑ y : σ.parts → FiniteTorus 2 L,
                  R.semigroup (t - u) (mergeConfig L g s) ⟨σ, y⟩ ≤
        ((π.parts.card).choose 2 : ℝ) * (((π.parts.card - 1).choose 2 : ℝ) * (dens u * p2 t)) := by
    have htu : 0 ≤ t - u := sub_nonneg.2 hu.2
    have hswap :
        (((L : ℝ) ^ 2)⁻¹ ^ π.parts.card) *
          ∑ f : π.parts → FiniteTorus 2 L, ∑ g : π.parts → FiniteTorus 2 L,
            (exp (u • fiberQ L ν γ hν π)) f g *
              ∑ s ∈ powersetCard 2 π.parts,
                (if pairCoLocated L g s then γ else 0) *
                  ∑ σ with σ.parts.card + 2 ≤ π.parts.card, ∑ y : σ.parts → FiniteTorus 2 L,
                    R.semigroup (t - u) (mergeConfig L g s) ⟨σ, y⟩ =
          ∑ s ∈ powersetCard 2 π.parts,
            (((L : ℝ) ^ 2)⁻¹ ^ π.parts.card) *
              ∑ f : π.parts → FiniteTorus 2 L, ∑ g : π.parts → FiniteTorus 2 L,
                (exp (u • fiberQ L ν γ hν π)) f g *
                  (if pairCoLocated L g s then γ else 0) *
                  ∑ σ with σ.parts.card + 2 ≤ π.parts.card, ∑ y : σ.parts → FiniteTorus 2 L,
                    R.semigroup (t - u) (mergeConfig L g s) ⟨σ, y⟩ := by
      rw [← Finset.mul_sum]
      congr 1
      have h1 (f g : π.parts → FiniteTorus 2 L) :
          (exp (u • fiberQ L ν γ hν π)) f g *
              ∑ s ∈ powersetCard 2 π.parts,
                (if pairCoLocated L g s then γ else 0) *
                  ∑ σ with σ.parts.card + 2 ≤ π.parts.card, ∑ y : σ.parts → FiniteTorus 2 L,
                    R.semigroup (t - u) (mergeConfig L g s) ⟨σ, y⟩ =
            ∑ s ∈ powersetCard 2 π.parts,
              (exp (u • fiberQ L ν γ hν π)) f g *
                (if pairCoLocated L g s then γ else 0) *
                ∑ σ with σ.parts.card + 2 ≤ π.parts.card, ∑ y : σ.parts → FiniteTorus 2 L,
                  R.semigroup (t - u) (mergeConfig L g s) ⟨σ, y⟩ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => by ring
      have h2 (f : π.parts → FiniteTorus 2 L) :
          ∑ g : π.parts → FiniteTorus 2 L,
            (exp (u • fiberQ L ν γ hν π)) f g *
              ∑ s ∈ powersetCard 2 π.parts,
                (if pairCoLocated L g s then γ else 0) *
                  ∑ σ with σ.parts.card + 2 ≤ π.parts.card, ∑ y : σ.parts → FiniteTorus 2 L,
                    R.semigroup (t - u) (mergeConfig L g s) ⟨σ, y⟩ =
          ∑ s ∈ powersetCard 2 π.parts, ∑ g : π.parts → FiniteTorus 2 L,
            (exp (u • fiberQ L ν γ hν π)) f g *
              (if pairCoLocated L g s then γ else 0) *
              ∑ σ with σ.parts.card + 2 ≤ π.parts.card, ∑ y : σ.parts → FiniteTorus 2 L,
                R.semigroup (t - u) (mergeConfig L g s) ⟨σ, y⟩ := by
        simp_rw [h1]
        exact Finset.sum_comm
      simp_rw [h2]
      exact Finset.sum_comm
    rw [hswap]
    have hterm_s (s : Finset (Finset α)) (hs : s ∈ powersetCard 2 π.parts) :
        (((L : ℝ) ^ 2)⁻¹ ^ π.parts.card) *
          ∑ f : π.parts → FiniteTorus 2 L, ∑ g : π.parts → FiniteTorus 2 L,
            (exp (u • fiberQ L ν γ hν π)) f g *
              (if pairCoLocated L g s then γ else 0) *
              ∑ σ with σ.parts.card + 2 ≤ π.parts.card, ∑ y : σ.parts → FiniteTorus 2 L,
                R.semigroup (t - u) (mergeConfig L g s) ⟨σ, y⟩ ≤
          (((π.parts.card - 1).choose 2 : ℝ) * (dens u * p2 t)) := by
      obtain ⟨a, b, hab, hsab⟩ := pair_subset_exists hs
      let τ := mergeBlocks π s
      have hτ_card : τ.parts.card = π.parts.card - 1 := by
        have h := card_parts_mergeBlocks (Finset.mem_powersetCard.1 hs).1
          (Finset.mem_powersetCard.1 hs).2
        change τ.parts.card + 1 = π.parts.card at h
        omega
      let hfun : (τ.parts → FiniteTorus 2 L) → ℝ := fun g' =>
        ∑ σ with σ ≠ τ, ∑ y : σ.parts → FiniteTorus 2 L, R.semigroup (t - u) ⟨τ, g'⟩ ⟨σ, y⟩
      have hsub_le (g : π.parts → FiniteTorus 2 L) :
          ∑ σ with σ.parts.card + 2 ≤ π.parts.card, ∑ y : σ.parts → FiniteTorus 2 L,
              R.semigroup (t - u) (mergeConfig L g s) ⟨σ, y⟩ ≤
            hfun (mergeLoc L g s) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun σ _ _ =>
          Finset.sum_nonneg fun y _ => R.semigroup_nonneg htu _ _)
        intro σ hσ
        rw [Finset.mem_filter] at hσ ⊢
        refine ⟨Finset.mem_univ _, fun heq => ?_⟩
        rw [heq, hτ_card] at hσ
        omega
      have hdom :
          ∑ f : π.parts → FiniteTorus 2 L, ∑ g : π.parts → FiniteTorus 2 L,
            (exp (u • fiberQ L ν γ hν π)) f g *
              (if pairCoLocated L g s then γ else 0) *
              ∑ σ with σ.parts.card + 2 ≤ π.parts.card, ∑ y : σ.parts → FiniteTorus 2 L,
                R.semigroup (t - u) (mergeConfig L g s) ⟨σ, y⟩ ≤
          ∑ f : π.parts → FiniteTorus 2 L, ∑ g : π.parts → FiniteTorus 2 L,
            (exp (u • singlePairWalkQ L ν γ hν a b)) f g *
              (if pairCoLocated L g s then γ else 0) * hfun (mergeLoc L g s) := by
        refine Finset.sum_le_sum fun f _ => Finset.sum_le_sum fun g _ => ?_
        have h1 : (exp (u • fiberQ L ν γ hν π)) f g ≤
            (exp (u • singlePairWalkQ L ν γ hν a b)) f g :=
          matrix_exp_le_of_le (fiberQ_off_diag_nonneg L hν π)
            (singlePairWalkQ_off_diag_nonneg L hν a b)
            (fiberQ_le_singlePairWalkQ L hν hγ π hab) hu.1 f g
        have hnn1 : 0 ≤ (exp (u • fiberQ L ν γ hν π)) f g :=
          matrix_exp_entry_nonneg_of_off_diag_nonneg (fiberQ_off_diag_nonneg L hν π) hu.1 f g
        have hnn2 : 0 ≤ if pairCoLocated L g s then γ else 0 := by split_ifs <;> linarith
        have hnn3 : 0 ≤ ∑ σ with σ.parts.card + 2 ≤ π.parts.card,
            ∑ y : σ.parts → FiniteTorus 2 L, R.semigroup (t - u) (mergeConfig L g s) ⟨σ, y⟩ :=
          Finset.sum_nonneg fun σ _ => Finset.sum_nonneg fun y _ => R.semigroup_nonneg htu _ _
        calc
          _ ≤ (exp (u • fiberQ L ν γ hν π)) f g * (if pairCoLocated L g s then γ else 0) *
                hfun (mergeLoc L g s) :=
            mul_le_mul_of_nonneg_left (hsub_le g) (mul_nonneg hnn1 hnn2)
          _ ≤ (exp (u • singlePairWalkQ L ν γ hν a b)) f g *
                (if pairCoLocated L g s then γ else 0) * hfun (mergeLoc L g s) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hnn2)
              (hnn3.trans (hsub_le g))
      have heval := uniform_singlePair_merge_eval L hν hγ π hs hab hsab u hfun
      have havg :
          (((L : ℝ) ^ 2)⁻¹ ^ τ.parts.card) * ∑ g' : τ.parts → FiniteTorus 2 L, hfun g' =
            ∑ σ with σ ≠ τ, fiberPartProb L hν hγ τ σ (t - u) := by
        dsimp [hfun, fiberPartProb]
        rw [← Finset.mul_sum]
        congr 1
        exact Finset.sum_comm
      have hexit := torus2Coal_total_exit_le L hν hγ htu τ
      dsimp only at hexit
      rw [hτ_card] at hexit
      have hdens_nn : 0 ≤ dens u :=
        mul_nonneg (by positivity) (Finset.sum_nonneg fun w _ =>
          mul_nonneg hγ (R2.semigroup_nonneg hu.1 _ _))
      calc
        _ ≤ (((L : ℝ) ^ 2)⁻¹ ^ π.parts.card) *
              ∑ f : π.parts → FiniteTorus 2 L, ∑ g : π.parts → FiniteTorus 2 L,
                (exp (u • singlePairWalkQ L ν γ hν a b)) f g *
                  (if pairCoLocated L g s then γ else 0) * hfun (mergeLoc L g s) :=
          mul_le_mul_of_nonneg_left hdom (by positivity)
        _ = dens u * (∑ σ with σ ≠ τ, fiberPartProb L hν hγ τ σ (t - u)) := by
          rw [heval, havg]
        _ ≤ dens u * (((π.parts.card - 1).choose 2 : ℝ) * p2 (t - u)) :=
          mul_le_mul_of_nonneg_left hexit hdens_nn
        _ ≤ dens u * (((π.parts.card - 1).choose 2 : ℝ) * p2 t) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hp2_mono u hu) (Nat.cast_nonneg _)) hdens_nn
        _ = ((π.parts.card - 1).choose 2 : ℝ) * (dens u * p2 t) := by ring
    calc
      _ ≤ ∑ s ∈ powersetCard 2 π.parts,
            (((π.parts.card - 1).choose 2 : ℝ) * (dens u * p2 t)) :=
        Finset.sum_le_sum fun s hs => hterm_s s hs
      _ = ((π.parts.card).choose 2 : ℝ) *
            (((π.parts.card - 1).choose 2 : ℝ) * (dens u * p2 t)) := by
        rw [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]
  have hcont_L : Continuous (fun u : ℝ =>
      (((L : ℝ) ^ 2)⁻¹ ^ π.parts.card) *
        ∑ f : π.parts → FiniteTorus 2 L, ∑ g : π.parts → FiniteTorus 2 L,
          (exp (u • fiberQ L ν γ hν π)) f g *
            ∑ s ∈ powersetCard 2 π.parts,
              (if pairCoLocated L g s then γ else 0) *
                ∑ σ with σ.parts.card + 2 ≤ π.parts.card, ∑ y : σ.parts → FiniteTorus 2 L,
                  R.semigroup (t - u) (mergeConfig L g s) ⟨σ, y⟩) := by
    refine continuous_const.mul (continuous_finsetSum _ fun f _ =>
      continuous_finsetSum _ fun g _ => ?_)
    have hc1 : Continuous (fun u : ℝ => (exp (u • fiberQ L ν γ hν π)) f g) := by
      refine continuous_iff_continuousAt.2 fun u => ?_
      open scoped Matrix.Norms.Operator in
      exact (((LinearMap.toContinuousLinearMap
        (Matrix.entryLinearMap ℝ ℝ f g)).hasFDerivAt
        (x := exp (u • fiberQ L ν γ hν π))).comp_hasDerivAt u
        (hasDerivAt_exp_smul_const (𝕂 := ℝ) (fiberQ L ν γ hν π) u)).continuousAt
    refine hc1.mul (continuous_finsetSum _ fun s _ => continuous_const.mul
      (continuous_finsetSum _ fun σ _ => continuous_finsetSum _ fun y _ => ?_))
    exact (continuous_iff_continuousAt.2 fun r =>
      (R.hasDerivAt_semigroup r (mergeConfig L g s) ⟨σ, y⟩).continuousAt).comp
      (continuous_const.sub continuous_id)
  have hcont_R : Continuous (fun u =>
      ((π.parts.card).choose 2 : ℝ) * (((π.parts.card - 1).choose 2 : ℝ) * (dens u * p2 t))) :=
    continuous_const.mul (continuous_const.mul ((continuous_const.mul (continuous_finsetSum _
      fun w _ => continuous_const.mul (continuous_iff_continuousAt.2 fun u =>
        (R2.hasDerivAt_semigroup u (some w) (some 0)).continuousAt))).mul continuous_const))
  calc
    _ ≤ ∫ u in (0 : ℝ)..t,
          ((π.parts.card).choose 2 : ℝ) *
            (((π.parts.card - 1).choose 2 : ℝ) * (dens u * p2 t)) :=
      intervalIntegral.integral_mono_on ht (hcont_L.intervalIntegrable 0 t)
        (hcont_R.intervalIntegrable 0 t) hbound_u
    _ = ((π.parts.card).choose 2 : ℝ) * (((π.parts.card - 1).choose 2 : ℝ) * (p2 t) ^ 2) := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_mul_const, hdens_int]
      ring

end MultiLineageBounds

section SingleMergerAndMixing

variable {α : Type*} [Fintype α] [DecidableEq α]
variable (L : ℕ) [NeZero L]

private theorem continuous_exp_fiberQ {ν γ : ℝ} (hν : 0 ≤ ν)
    (π : Finpartition (univ : Finset α)) (f g : π.parts → FiniteTorus 2 L) :
    Continuous (fun u : ℝ => (exp (u • fiberQ L ν γ hν π)) f g) := by
  refine continuous_iff_continuousAt.2 fun u => ?_
  open scoped Matrix.Norms.Operator in
  exact (((LinearMap.toContinuousLinearMap
    (Matrix.entryLinearMap ℝ ℝ f g)).hasFDerivAt
    (x := exp (u • fiberQ L ν γ hν π))).comp_hasDerivAt u
    (hasDerivAt_exp_smul_const (𝕂 := ℝ) (fiberQ L ν γ hν π) u)).continuousAt

private theorem sum_exp_singlePairWalkQ_eq {ν γ : ℝ} (hν : 0 ≤ ν) (hγ : 0 ≤ γ)
    {ι : Type*} [Fintype ι] [DecidableEq ι] {a b : ι} (hab : a ≠ b)
    (t : ℝ) (f : ι → FiniteTorus 2 L) :
    ∑ g : ι → FiniteTorus 2 L, (exp (t • singlePairWalkQ L ν γ hν a b)) f g =
      1 - (torus2PairChain L ν γ hν hγ).semigroup t (some (f a - f b)) none := by
  let rest : Finset ι := (Finset.univ.erase a).erase b
  let eSplit : ((FiniteTorus 2 L × FiniteTorus 2 L) × (rest → FiniteTorus 2 L)) ≃
      (ι → FiniteTorus 2 L) :=
    { toFun := fun q i =>
        if hi : i = a then q.1.1
        else if hi' : i = b then q.1.2
        else q.2 ⟨i, Finset.mem_erase.2 ⟨hi', Finset.mem_erase.2 ⟨hi, Finset.mem_univ _⟩⟩⟩
      invFun := fun g => ((g a, g b), fun j => g j.1)
      left_inv := fun q => by
        rcases q with ⟨⟨z1, z2⟩, r⟩
        refine Prod.ext (Prod.ext (by simp) (by simp [hab.symm])) ?_
        ext ⟨j, hj⟩
        have hja : j ≠ a := (Finset.mem_erase.1 (Finset.mem_erase.1 hj).2).1
        have hjb : j ≠ b := (Finset.mem_erase.1 hj).1
        simp [hja, hjb]
      right_inv := fun g => by
        ext i
        by_cases hia : i = a
        · subst hia; simp
        · by_cases hib : i = b
          · subst hib; simp [hia]
          · simp [hia, hib] }
  simp_rw [exp_singlePairWalkQ_eq_prod L hν hab]
  rw [← Equiv.sum_comp eSplit, Fintype.sum_prod_type]
  have hinner (p : FiniteTorus 2 L × FiniteTorus 2 L) :
      ∑ r : rest → FiniteTorus 2 L,
          (exp (t • pairKilledQ L ν γ hν)) (f a, f b)
              (eSplit (p, r) a, eSplit (p, r) b) *
            ∏ j ∈ rest, (torus2WalkChain L ν hν).semigroup t (f j) (eSplit (p, r) j) =
        (exp (t • pairKilledQ L ν γ hν)) (f a, f b) p := by
    have hterm (r : rest → FiniteTorus 2 L) :
        (exp (t • pairKilledQ L ν γ hν)) (f a, f b)
            (eSplit (p, r) a, eSplit (p, r) b) *
          ∏ j ∈ rest, (torus2WalkChain L ν hν).semigroup t (f j) (eSplit (p, r) j) =
        (exp (t • pairKilledQ L ν γ hν)) (f a, f b) p *
          ∏ j : rest, (torus2WalkChain L ν hν).semigroup t (f j.1) (r j) := by
      have ha : eSplit (p, r) a = p.1 := by simp [eSplit]
      have hb : eSplit (p, r) b = p.2 := by simp [eSplit, hab.symm]
      rw [ha, hb, ← Finset.prod_coe_sort rest]
      congr 1
      refine Finset.prod_congr rfl fun j _ => ?_
      have hja : j.1 ≠ a := (Finset.mem_erase.1 (Finset.mem_erase.1 j.2).2).1
      have hjb : j.1 ≠ b := (Finset.mem_erase.1 j.2).1
      simp [eSplit, hja, hjb]
    simp_rw [hterm, ← Finset.mul_sum, ← Fintype.prod_sum]
    have h1 : ∏ j : rest, ∑ z : FiniteTorus 2 L,
        (torus2WalkChain L ν hν).semigroup t (f j.1) z = 1 :=
      Finset.prod_eq_one fun j _ => (torus2WalkChain L ν hν).semigroup_row_sum t (f j.1)
    rw [h1, mul_one]
  rw [Finset.sum_congr rfl fun p _ => hinner p]
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset (FiniteTorus 2 L × FiniteTorus 2 L)))
    (t := (Finset.univ : Finset (FiniteTorus 2 L)))
    (g := fun p => p.1 - p.2) (fun _ _ => Finset.mem_univ _)
    (fun p => (exp (t • pairKilledQ L ν γ hν)) (f a, f b) p)
  rw [← hfib]
  simp_rw [sum_exp_pairKilledQ_eq_torus2PairChain L hν hγ t (f a, f b)]
  have htot := (torus2PairChain L ν γ hν hγ).semigroup_row_sum t (some (f a - f b))
  rw [Fintype.sum_option] at htot
  linarith

private theorem fiberQ_survival_duhamel {ν γ : ℝ} (hν : 0 ≤ ν) (hγ : 0 ≤ γ)
    (t : ℝ) (π : Finpartition (univ : Finset α)) (f : π.parts → FiniteTorus 2 L) :
    1 - ∑ g : π.parts → FiniteTorus 2 L, (exp (t • fiberQ L ν γ hν π)) f g =
      ∫ u in (0 : ℝ)..t, ∑ g : π.parts → FiniteTorus 2 L,
        (exp (u • fiberQ L ν γ hν π)) f g *
          ∑ s ∈ powersetCard 2 π.parts, if pairCoLocated L g s then γ else 0 := by
  let R := torus2CoalChain α L ν γ hν hγ
  have hrow := R.semigroup_row_sum t ⟨π, f⟩
  rw [Fintype.sum_sigma] at hrow
  have hdiff : 1 - ∑ g : π.parts → FiniteTorus 2 L, (exp (t • fiberQ L ν γ hν π)) f g =
      ∑ σ with σ ≠ π, ∑ y : σ.parts → FiniteTorus 2 L, R.semigroup t ⟨π, f⟩ ⟨σ, y⟩ := by
    have hsplit := Finset.add_sum_erase Finset.univ
      (fun σ : Finpartition (univ : Finset α) =>
        ∑ y : σ.parts → FiniteTorus 2 L, R.semigroup t ⟨π, f⟩ ⟨σ, y⟩) (Finset.mem_univ π)
    have hsame : ∑ y : π.parts → FiniteTorus 2 L, R.semigroup t ⟨π, f⟩ ⟨π, y⟩ =
        ∑ g : π.parts → FiniteTorus 2 L, (exp (t • fiberQ L ν γ hν π)) f g :=
      Finset.sum_congr rfl fun g _ => torus2CoalChain_semigroup_same_part L hν hγ t π f g
    have herase : Finset.univ.erase π = Finset.univ.filter (· ≠ π) := by
      ext σ; simp
    rw [herase, hsame] at hsplit
    linarith
  rw [hdiff]
  have h1 (σ : Finpartition (univ : Finset α)) (hσ : σ ∈ Finset.univ.filter (· ≠ π)) :
      ∑ y : σ.parts → FiniteTorus 2 L, R.semigroup t ⟨π, f⟩ ⟨σ, y⟩ =
        ∫ u in (0 : ℝ)..t, ∑ y : σ.parts → FiniteTorus 2 L,
          ∑ g : π.parts → FiniteTorus 2 L,
            (exp (u • fiberQ L ν γ hν π)) f g *
              ∑ s ∈ powersetCard 2 π.parts,
                (if pairCoLocated L g s then γ else 0) *
                  R.semigroup (t - u) (mergeConfig L g s) ⟨σ, y⟩ := by
    have hne : π ≠ σ := (Finset.mem_filter.1 hσ).2.symm
    rw [Finset.sum_congr rfl fun y _ =>
      torus2CoalChain_semigroup_diff_part L hν hγ t π f ⟨σ, y⟩ hne]
    refine (intervalIntegral.integral_finsetSum fun y _ => ?_).symm
    have hcont : Continuous (fun u : ℝ =>
        ∑ g : π.parts → FiniteTorus 2 L,
          (exp (u • fiberQ L ν γ hν π)) f g *
            ∑ s ∈ powersetCard 2 π.parts,
              (if pairCoLocated L g s then γ else 0) *
                R.semigroup (t - u) (mergeConfig L g s) ⟨σ, y⟩) := by
      refine continuous_finsetSum _ fun g _ => ?_
      have hc1 : Continuous (fun u : ℝ => (exp (u • fiberQ L ν γ hν π)) f g) := by
        refine continuous_iff_continuousAt.2 fun u => ?_
        open scoped Matrix.Norms.Operator in
        exact (((LinearMap.toContinuousLinearMap
          (Matrix.entryLinearMap ℝ ℝ f g)).hasFDerivAt
          (x := exp (u • fiberQ L ν γ hν π))).comp_hasDerivAt u
          (hasDerivAt_exp_smul_const (𝕂 := ℝ) (fiberQ L ν γ hν π) u)).continuousAt
      refine hc1.mul (continuous_finsetSum _ fun s _ => continuous_const.mul ?_)
      exact (continuous_iff_continuousAt.2 fun r =>
        (R.hasDerivAt_semigroup r (mergeConfig L g s) ⟨σ, y⟩).continuousAt).comp
        (continuous_const.sub continuous_id)
    exact hcont.intervalIntegrable 0 t
  rw [Finset.sum_congr rfl h1, ← intervalIntegral.integral_finsetSum]
  · refine intervalIntegral.integral_congr fun u _ => ?_
    have hswap :
        ∑ σ with σ ≠ π, ∑ y : σ.parts → FiniteTorus 2 L,
          ∑ g : π.parts → FiniteTorus 2 L,
            (exp (u • fiberQ L ν γ hν π)) f g *
              ∑ s ∈ powersetCard 2 π.parts,
                (if pairCoLocated L g s then γ else 0) *
                  R.semigroup (t - u) (mergeConfig L g s) ⟨σ, y⟩ =
        ∑ g : π.parts → FiniteTorus 2 L,
          (exp (u • fiberQ L ν γ hν π)) f g *
            ∑ s ∈ powersetCard 2 π.parts,
              (if pairCoLocated L g s then γ else 0) *
                ∑ σ with σ ≠ π, ∑ y : σ.parts → FiniteTorus 2 L,
                  R.semigroup (t - u) (mergeConfig L g s) ⟨σ, y⟩ := by
      have h1' (σ : Finpartition (univ : Finset α)) :
          ∑ y : σ.parts → FiniteTorus 2 L, ∑ g : π.parts → FiniteTorus 2 L,
            (exp (u • fiberQ L ν γ hν π)) f g *
              ∑ s ∈ powersetCard 2 π.parts,
                (if pairCoLocated L g s then γ else 0) *
                  R.semigroup (t - u) (mergeConfig L g s) ⟨σ, y⟩ =
          ∑ g : π.parts → FiniteTorus 2 L, (exp (u • fiberQ L ν γ hν π)) f g *
            ∑ s ∈ powersetCard 2 π.parts, (if pairCoLocated L g s then γ else 0) *
              ∑ y : σ.parts → FiniteTorus 2 L,
                R.semigroup (t - u) (mergeConfig L g s) ⟨σ, y⟩ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun s _ => by rw [← Finset.mul_sum]
      simp_rw [h1']
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [← Finset.mul_sum, Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun s _ => by rw [← Finset.mul_sum]
    rw [hswap]
    refine Finset.sum_congr rfl fun g _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun s hs => ?_
    have hsum1 : ∑ σ with σ ≠ π, ∑ y : σ.parts → FiniteTorus 2 L,
        R.semigroup (t - u) (mergeConfig L g s) ⟨σ, y⟩ = 1 := by
      have htot := R.semigroup_row_sum (t - u) (mergeConfig L g s)
      rw [Fintype.sum_sigma] at htot
      have hsplit := Finset.add_sum_erase Finset.univ
        (fun σ : Finpartition (univ : Finset α) =>
          ∑ y : σ.parts → FiniteTorus 2 L, R.semigroup (t - u) (mergeConfig L g s) ⟨σ, y⟩)
        (Finset.mem_univ π)
      have hzero : ∑ y : π.parts → FiniteTorus 2 L,
          R.semigroup (t - u) (mergeConfig L g s) ⟨π, y⟩ = 0 := by
        refine Finset.sum_eq_zero fun y _ => ?_
        refine matrix_exp_eq_zero_of_preorder (p := Sigma.fst)
          (torus2CoalChain_Q_mono L hν hγ) (t - u) ?_
        intro hle
        have hlt := finpartition_card_parts_le_of_le hle
        have hcard := card_parts_mergeBlocks (Finset.mem_powersetCard.1 hs).1
          (Finset.mem_powersetCard.1 hs).2
        dsimp [mergeConfig] at hlt
        omega
      have herase : Finset.univ.erase π = Finset.univ.filter (· ≠ π) := by ext σ; simp
      rw [herase, hzero, zero_add] at hsplit
      rw [hsplit, htot]
    rw [hsum1, mul_one]
  · intro σ _
    refine (continuous_finsetSum _ fun y _ =>
      continuous_finsetSum _ fun g _ => ?_).intervalIntegrable 0 t
    refine (continuous_exp_fiberQ L hν π f g).mul
      (continuous_finsetSum _ fun s _ => continuous_const.mul ?_)
    exact (continuous_iff_continuousAt.2 fun r =>
      (R.hasDerivAt_semigroup r (mergeConfig L g s) ⟨σ, y⟩).continuousAt).comp
      (continuous_const.sub continuous_id)

/-- Source: berestycki2009, sec. 5.4, Thm. 5.8, pp. 143–144. -/
theorem torus2Coal_exit_from_det_le {ν γ t : ℝ} (hν : 0 ≤ ν) (hγ : 0 ≤ γ) (ht : 0 ≤ t)
    (π : Finpartition (univ : Finset α)) (f : π.parts → FiniteTorus 2 L) :
    1 - ∑ g : π.parts → FiniteTorus 2 L,
        (torus2CoalChain α L ν γ hν hγ).semigroup t ⟨π, f⟩ ⟨π, g⟩ ≤
      ∑ s ∈ powersetCard 2 π.parts,
        if h : ∃ a b : π.parts, a ≠ b ∧ s = {a.1, b.1} then
          (torus2PairChain L ν γ hν hγ).semigroup t
            (some (f (Classical.choose h) - f (Classical.choose (Classical.choose_spec h)))) none
        else 0 := by
  have hsame : ∑ g : π.parts → FiniteTorus 2 L,
      (torus2CoalChain α L ν γ hν hγ).semigroup t ⟨π, f⟩ ⟨π, g⟩ =
      ∑ g : π.parts → FiniteTorus 2 L, (exp (t • fiberQ L ν γ hν π)) f g :=
    Finset.sum_congr rfl fun g _ => torus2CoalChain_semigroup_same_part L hν hγ t π f g
  rw [hsame, fiberQ_survival_duhamel L hν hγ t π f]
  have hswap :
      (∫ u in (0 : ℝ)..t, ∑ g : π.parts → FiniteTorus 2 L,
          (exp (u • fiberQ L ν γ hν π)) f g *
            ∑ s ∈ powersetCard 2 π.parts, (if pairCoLocated L g s then γ else 0)) =
        ∑ s ∈ powersetCard 2 π.parts,
          ∫ u in (0 : ℝ)..t, ∑ g : π.parts → FiniteTorus 2 L,
            (exp (u • fiberQ L ν γ hν π)) f g * (if pairCoLocated L g s then γ else 0) := by
    have heq (u : ℝ) :
        (∑ g : π.parts → FiniteTorus 2 L,
          (exp (u • fiberQ L ν γ hν π)) f g *
            ∑ s ∈ powersetCard 2 π.parts, (if pairCoLocated L g s then γ else 0)) =
        ∑ s ∈ powersetCard 2 π.parts, ∑ g : π.parts → FiniteTorus 2 L,
          (exp (u • fiberQ L ν γ hν π)) f g * (if pairCoLocated L g s then γ else 0) := by
      simp_rw [Finset.mul_sum]
      exact Finset.sum_comm
    simp_rw [heq]
    refine intervalIntegral.integral_finsetSum fun s _ => ?_
    refine (continuous_finsetSum _ fun g _ => ?_).intervalIntegrable 0 t
    refine (continuous_iff_continuousAt.2 fun u => ?_).mul continuous_const
    open scoped Matrix.Norms.Operator in
    exact (((LinearMap.toContinuousLinearMap
      (Matrix.entryLinearMap ℝ ℝ f g)).hasFDerivAt
      (x := exp (u • fiberQ L ν γ hν π))).comp_hasDerivAt u
      (hasDerivAt_exp_smul_const (𝕂 := ℝ) (fiberQ L ν γ hν π) u)).continuousAt
  rw [hswap]
  refine Finset.sum_le_sum fun s hs => ?_
  have hex : ∃ a b : π.parts, a ≠ b ∧ s = {a.1, b.1} := by
    obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.1 (Finset.mem_powersetCard.1 hs).2
    have hsub := (Finset.mem_powersetCard.1 hs).1
    exact ⟨⟨u, hsub (by simp)⟩, ⟨v, hsub (by simp)⟩, fun h => huv (congrArg Subtype.val h), rfl⟩
  rw [dite_eq_left hex]
  let a := Classical.choose hex
  let b := Classical.choose (Classical.choose_spec hex)
  have hab : a ≠ b := (Classical.choose_spec (Classical.choose_spec hex)).1
  have hsab : s = {a.1, b.1} := (Classical.choose_spec (Classical.choose_spec hex)).2
  change _ ≤ (torus2PairChain L ν γ hν hγ).semigroup t (some (f a - f b)) none
  have hbound_u (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) t) :
      ∑ g : π.parts → FiniteTorus 2 L,
          (exp (u • fiberQ L ν γ hν π)) f g * (if pairCoLocated L g s then γ else 0) ≤
        γ * (torus2PairChain L ν γ hν hγ).semigroup u (some (f a - f b)) (some 0) := by
    have hdom :
        ∑ g : π.parts → FiniteTorus 2 L,
            (exp (u • fiberQ L ν γ hν π)) f g * (if pairCoLocated L g s then γ else 0) ≤
          ∑ g : π.parts → FiniteTorus 2 L,
            (exp (u • singlePairWalkQ L ν γ hν a b)) f g *
              (if pairCoLocated L g s then γ else 0) := by
      refine Finset.sum_le_sum fun g _ => mul_le_mul_of_nonneg_right
        (matrix_exp_le_of_le (fiberQ_off_diag_nonneg L hν π)
          (singlePairWalkQ_off_diag_nonneg L hν a b)
          (fiberQ_le_singlePairWalkQ L hν hγ π hab) hu.1 f g)
        (by split_ifs <;> linarith)
    have heval :
        ∑ g : π.parts → FiniteTorus 2 L,
            (exp (u • singlePairWalkQ L ν γ hν a b)) f g *
              (if pairCoLocated L g s then γ else 0) =
          γ * (torus2PairChain L ν γ hν hγ).semigroup u (some (f a - f b)) (some 0) := by
      let rest : Finset π.parts := (Finset.univ.erase a).erase b
      let eSplit : ((FiniteTorus 2 L × FiniteTorus 2 L) × (rest → FiniteTorus 2 L)) ≃
          (π.parts → FiniteTorus 2 L) :=
        { toFun := fun q i =>
            if hi : i = a then q.1.1
            else if hi' : i = b then q.1.2
            else q.2 ⟨i, Finset.mem_erase.2 ⟨hi', Finset.mem_erase.2 ⟨hi, Finset.mem_univ _⟩⟩⟩
          invFun := fun g => ((g a, g b), fun j => g j.1)
          left_inv := fun q => by
            rcases q with ⟨⟨z1, z2⟩, r⟩
            refine Prod.ext (Prod.ext (by simp) (by simp [hab.symm])) ?_
            ext ⟨j, hj⟩
            have hja : j ≠ a := (Finset.mem_erase.1 (Finset.mem_erase.1 hj).2).1
            have hjb : j ≠ b := (Finset.mem_erase.1 hj).1
            simp [hja, hjb]
          right_inv := fun g => by
            ext i
            by_cases hia : i = a
            · subst hia; simp
            · by_cases hib : i = b
              · subst hib; simp [hia]
              · simp [hia, hib] }
      simp_rw [exp_singlePairWalkQ_eq_prod L hν hab]
      rw [← Equiv.sum_comp eSplit, Fintype.sum_prod_type]
      have hinner (p : FiniteTorus 2 L × FiniteTorus 2 L) :
          ∑ r : rest → FiniteTorus 2 L,
              (exp (u • pairKilledQ L ν γ hν)) (f a, f b)
                  (eSplit (p, r) a, eSplit (p, r) b) *
                (∏ j ∈ rest, (torus2WalkChain L ν hν).semigroup u (f j) (eSplit (p, r) j)) *
                (if pairCoLocated L (eSplit (p, r)) s then γ else 0) =
            (exp (u • pairKilledQ L ν γ hν)) (f a, f b) p * (if p.1 = p.2 then γ else 0) := by
        have hterm (r : rest → FiniteTorus 2 L) :
            (exp (u • pairKilledQ L ν γ hν)) (f a, f b)
                (eSplit (p, r) a, eSplit (p, r) b) *
              (∏ j ∈ rest, (torus2WalkChain L ν hν).semigroup u (f j) (eSplit (p, r) j)) *
              (if pairCoLocated L (eSplit (p, r)) s then γ else 0) =
            ((exp (u • pairKilledQ L ν γ hν)) (f a, f b) p * (if p.1 = p.2 then γ else 0)) *
              ∏ j : rest, (torus2WalkChain L ν hν).semigroup u (f j.1) (r j) := by
          have ha' : eSplit (p, r) a = p.1 := by simp [eSplit]
          have hb' : eSplit (p, r) b = p.2 := by simp [eSplit, hab.symm]
          have hcol : pairCoLocated L (eSplit (p, r)) s ↔ p.1 = p.2 := by
            rw [hsab, pairCoLocated_pair_iff, ha', hb']
          rw [ha', hb', ← Finset.prod_coe_sort rest]
          have hprod : ∏ j : rest, (torus2WalkChain L ν hν).semigroup u (f j.1)
                (eSplit (p, r) j.1) =
              ∏ j : rest, (torus2WalkChain L ν hν).semigroup u (f j.1) (r j) :=
            Finset.prod_congr rfl fun j _ => by
              have hja : j.1 ≠ a := (Finset.mem_erase.1 (Finset.mem_erase.1 j.2).2).1
              have hjb : j.1 ≠ b := (Finset.mem_erase.1 j.2).1
              simp [eSplit, hja, hjb]
          rw [hprod]
          by_cases hp : p.1 = p.2
          · rw [ite_eq_left (hcol.2 hp), ite_eq_left hp]; ring
          · rw [ite_eq_right (mt hcol.1 hp), ite_eq_right hp]; ring
        simp_rw [hterm, ← Finset.mul_sum, ← Fintype.prod_sum]
        have h1 : ∏ j : rest, ∑ z : FiniteTorus 2 L,
            (torus2WalkChain L ν hν).semigroup u (f j.1) z = 1 :=
          Finset.prod_eq_one fun j _ => (torus2WalkChain L ν hν).semigroup_row_sum u (f j.1)
        rw [h1, mul_one]
      rw [Finset.sum_congr rfl fun p _ => hinner p]
      have hfilt : ∑ p : FiniteTorus 2 L × FiniteTorus 2 L,
            (exp (u • pairKilledQ L ν γ hν)) (f a, f b) p * (if p.1 = p.2 then γ else 0) =
          (∑ p : FiniteTorus 2 L × FiniteTorus 2 L with p.1 - p.2 = 0,
            (exp (u • pairKilledQ L ν γ hν)) (f a, f b) p) * γ := by
        rw [Finset.sum_mul, Finset.sum_filter]
        refine Finset.sum_congr rfl fun p _ => ?_
        by_cases hp : p.1 = p.2
        · simp [hp]
        · simp [hp, sub_ne_zero.2 hp]
      rw [hfilt, sum_exp_pairKilledQ_eq_torus2PairChain L hν hγ u (f a, f b) 0, mul_comm]
    exact hdom.trans heval.le
  have hcont_L : Continuous (fun u : ℝ => ∑ g : π.parts → FiniteTorus 2 L,
      (exp (u • fiberQ L ν γ hν π)) f g * (if pairCoLocated L g s then γ else 0)) :=
    continuous_finsetSum _ fun g _ => (continuous_exp_fiberQ L hν π f g).mul continuous_const
  have hcont_R : Continuous (fun u : ℝ =>
      γ * (torus2PairChain L ν γ hν hγ).semigroup u (some (f a - f b)) (some 0)) :=
    continuous_const.mul (continuous_iff_continuousAt.2 fun u =>
      ((torus2PairChain L ν γ hν hγ).hasDerivAt_semigroup u (some (f a - f b))
        (some 0)).continuousAt)
  calc
    _ ≤ ∫ u in (0 : ℝ)..t,
          γ * (torus2PairChain L ν γ hν hγ).semigroup u (some (f a - f b)) (some 0) :=
      intervalIntegral.integral_mono_on ht (hcont_L.intervalIntegrable 0 t)
        (hcont_R.intervalIntegrable 0 t) hbound_u
    _ = (torus2PairChain L ν γ hν hγ).semigroup t (some (f a - f b)) none :=
      pairCoalDensity_integral L hν hγ t (f a - f b)

private theorem single_merger_fib_int {ν γ t : ℝ} (hν : 0 ≤ ν) (hγ : 0 ≤ γ)
    (π : Finpartition (univ : Finset α)) {s0 : Finset (Finset α)}
    (hs0 : s0 ∈ powersetCard 2 π.parts) :
    fiberPartProb L hν hγ π (mergeBlocks π s0) t =
      ∫ u in (0 : ℝ)..t, (((L : ℝ) ^ 2)⁻¹ ^ π.parts.card) *
        ∑ f : π.parts → FiniteTorus 2 L, ∑ g : π.parts → FiniteTorus 2 L,
          (exp (u • fiberQ L ν γ hν π)) f g * (if pairCoLocated L g s0 then γ else 0) *
            ∑ y : (mergeBlocks π s0).parts → FiniteTorus 2 L,
              (torus2CoalChain α L ν γ hν hγ).semigroup (t - u)
                (mergeConfig L g s0) ⟨mergeBlocks π s0, y⟩ := by
  let R := torus2CoalChain α L ν γ hν hγ
  have hs0_sub : s0 ⊆ π.parts := (Finset.mem_powersetCard.1 hs0).1
  have hs0_card : s0.card = 2 := (Finset.mem_powersetCard.1 hs0).2
  have hσ_card : (mergeBlocks π s0).parts.card + 1 = π.parts.card :=
    card_parts_mergeBlocks hs0_sub hs0_card
  have hne_πσ : π ≠ mergeBlocks π s0 := fun h => by rw [← h] at hσ_card; omega
  have hsingle_term (f : π.parts → FiniteTorus 2 L)
      (y : (mergeBlocks π s0).parts → FiniteTorus 2 L) :
      R.semigroup t ⟨π, f⟩ ⟨mergeBlocks π s0, y⟩ =
        ∫ u in (0 : ℝ)..t, ∑ g : π.parts → FiniteTorus 2 L,
          (exp (u • fiberQ L ν γ hν π)) f g *
            (if pairCoLocated L g s0 then γ else 0) *
              R.semigroup (t - u) (mergeConfig L g s0) ⟨mergeBlocks π s0, y⟩ := by
    rw [torus2CoalChain_semigroup_diff_part L hν hγ t π f ⟨mergeBlocks π s0, y⟩ hne_πσ]
    refine intervalIntegral.integral_congr fun u _ => ?_
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Finset.sum_eq_single s0]
    · ring
    · intro s hs hne_s
      have h0 : R.semigroup (t - u) (mergeConfig L g s) ⟨mergeBlocks π s0, y⟩ = 0 := by
        refine matrix_exp_eq_zero_of_preorder (p := Sigma.fst)
          (torus2CoalChain_Q_mono L hν hγ) (t - u) ?_
        intro hle
        dsimp [mergeConfig] at hle
        have hne_m : mergeBlocks π s ≠ mergeBlocks π s0 := by
          intro heq
          apply hne_s
          rw [← parts_sdiff_parts_mergeBlocks (Finset.mem_powersetCard.1 hs).1
              (Finset.mem_powersetCard.1 hs).2,
            ← parts_sdiff_parts_mergeBlocks hs0_sub hs0_card, heq]
        have hlt := finpartition_card_parts_lt_of_lt (lt_of_le_of_ne hle hne_m)
        have hcs := card_parts_mergeBlocks (Finset.mem_powersetCard.1 hs).1
          (Finset.mem_powersetCard.1 hs).2
        omega
      rw [h0, mul_zero]
    · intro h; exact (h hs0).elim
  have hcont_fy (f : π.parts → FiniteTorus 2 L) (y : (mergeBlocks π s0).parts → FiniteTorus 2 L) :
      Continuous (fun u : ℝ => ∑ g : π.parts → FiniteTorus 2 L,
        (exp (u • fiberQ L ν γ hν π)) f g *
          (if pairCoLocated L g s0 then γ else 0) *
            R.semigroup (t - u) (mergeConfig L g s0) ⟨mergeBlocks π s0, y⟩) := by
    refine continuous_finsetSum _ fun g _ =>
      ((continuous_exp_fiberQ L hν π f g).mul continuous_const).mul ?_
    exact (continuous_iff_continuousAt.2 fun r =>
      (R.hasDerivAt_semigroup r (mergeConfig L g s0) ⟨mergeBlocks π s0, y⟩).continuousAt).comp
      (continuous_const.sub continuous_id)
  unfold fiberPartProb
  rw [Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun y _ => hsingle_term f y]
  have h1 (f : π.parts → FiniteTorus 2 L) :
      ∑ y : (mergeBlocks π s0).parts → FiniteTorus 2 L,
        ∫ u in (0 : ℝ)..t, ∑ g : π.parts → FiniteTorus 2 L,
          (exp (u • fiberQ L ν γ hν π)) f g * (if pairCoLocated L g s0 then γ else 0) *
            R.semigroup (t - u) (mergeConfig L g s0) ⟨mergeBlocks π s0, y⟩ =
      ∫ u in (0 : ℝ)..t, ∑ y : (mergeBlocks π s0).parts → FiniteTorus 2 L,
        ∑ g : π.parts → FiniteTorus 2 L,
          (exp (u • fiberQ L ν γ hν π)) f g * (if pairCoLocated L g s0 then γ else 0) *
            R.semigroup (t - u) (mergeConfig L g s0) ⟨mergeBlocks π s0, y⟩ :=
    (intervalIntegral.integral_finsetSum fun y _ => (hcont_fy f y).intervalIntegrable 0 t).symm
  rw [Finset.sum_congr rfl fun f _ => h1 f]
  rw [← intervalIntegral.integral_finsetSum fun f _ =>
    (continuous_finsetSum _ fun y _ => hcont_fy f y).intervalIntegrable 0 t,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun u _ => ?_
  apply congrArg ((((L : ℝ) ^ 2)⁻¹ ^ π.parts.card) * ·)
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun g _ => (Finset.mul_sum _ _ _).symm

private theorem single_merger_I0_le {ν γ t : ℝ} (hν : 0 ≤ ν) (hγ : 0 ≤ γ) (ht : 0 ≤ t)
    (π : Finpartition (univ : Finset α)) {s0 : Finset (Finset α)}
    (hs0 : s0 ∈ powersetCard 2 π.parts) :
    let R2 := torus2PairChain L ν γ hν hγ
    let p2 (u : ℝ) : ℝ := ((L : ℝ) ^ 2)⁻¹ * ∑ z : FiniteTorus 2 L, R2.semigroup u (some z) none
    ∫ u in (0 : ℝ)..t, (((L : ℝ) ^ 2)⁻¹ ^ π.parts.card) *
      ∑ f : π.parts → FiniteTorus 2 L, ∑ g : π.parts → FiniteTorus 2 L,
        (exp (u • fiberQ L ν γ hν π)) f g * (if pairCoLocated L g s0 then γ else 0) ≤ p2 t := by
  intro R2 p2
  let dens : ℝ → ℝ := fun u =>
    ((L : ℝ) ^ 2)⁻¹ * ∑ w : FiniteTorus 2 L, γ * R2.semigroup u (some w) (some 0)
  have hdens_int : ∫ u in (0 : ℝ)..t, dens u = p2 t := by
    dsimp [dens, p2]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum]
    · congr 1
      exact Finset.sum_congr rfl fun w _ => pairCoalDensity_integral L hν hγ t w
    · intro w _
      exact (continuous_const.mul (continuous_iff_continuousAt.2 fun u =>
        (R2.hasDerivAt_semigroup u (some w) (some 0)).continuousAt)).intervalIntegrable 0 t
  have hs0_sub : s0 ⊆ π.parts := (Finset.mem_powersetCard.1 hs0).1
  have hs0_card : s0.card = 2 := (Finset.mem_powersetCard.1 hs0).2
  obtain ⟨u0, v0, huv0, hs0_eq⟩ := Finset.card_eq_two.1 hs0_card
  let a : π.parts := ⟨u0, hs0_sub (by rw [hs0_eq]; simp)⟩
  let b : π.parts := ⟨v0, hs0_sub (by rw [hs0_eq]; simp)⟩
  have hab : a ≠ b := fun h => huv0 (congrArg Subtype.val h)
  have hs0_ab : s0 = {a.1, b.1} := hs0_eq
  have hcont : Continuous (fun u : ℝ => (((L : ℝ) ^ 2)⁻¹ ^ π.parts.card) *
      ∑ f : π.parts → FiniteTorus 2 L, ∑ g : π.parts → FiniteTorus 2 L,
        (exp (u • fiberQ L ν γ hν π)) f g * (if pairCoLocated L g s0 then γ else 0)) :=
    continuous_const.mul (continuous_finsetSum _ fun f _ =>
      continuous_finsetSum _ fun g _ => (continuous_exp_fiberQ L hν π f g).mul continuous_const)
  have hcont_d : Continuous dens :=
    continuous_const.mul (continuous_finsetSum _ fun w _ => continuous_const.mul
      (continuous_iff_continuousAt.2 fun u =>
        (R2.hasDerivAt_semigroup u (some w) (some 0)).continuousAt))
  have hbd (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) t) :
      (((L : ℝ) ^ 2)⁻¹ ^ π.parts.card) *
        ∑ f : π.parts → FiniteTorus 2 L, ∑ g : π.parts → FiniteTorus 2 L,
          (exp (u • fiberQ L ν γ hν π)) f g * (if pairCoLocated L g s0 then γ else 0) ≤
        dens u := by
    have hdom :
        ∑ f : π.parts → FiniteTorus 2 L, ∑ g : π.parts → FiniteTorus 2 L,
            (exp (u • fiberQ L ν γ hν π)) f g * (if pairCoLocated L g s0 then γ else 0) ≤
          ∑ f : π.parts → FiniteTorus 2 L, ∑ g : π.parts → FiniteTorus 2 L,
            (exp (u • singlePairWalkQ L ν γ hν a b)) f g *
              (if pairCoLocated L g s0 then γ else 0) :=
      Finset.sum_le_sum fun f _ => Finset.sum_le_sum fun g _ =>
        mul_le_mul_of_nonneg_right
          (matrix_exp_le_of_le (fiberQ_off_diag_nonneg L hν π)
            (singlePairWalkQ_off_diag_nonneg L hν a b)
            (fiberQ_le_singlePairWalkQ L hν hγ π hab) hu.1 f g)
          (by split_ifs <;> linarith)
    have heval := uniform_singlePair_merge_eval L hν hγ π hs0 hab hs0_ab u (fun _ => (1 : ℝ))
    have hLpos : (0 : ℝ) < (L : ℝ) ^ 2 := by
      have : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
      positivity
    have hcardT : Fintype.card (FiniteTorus 2 L) = L ^ 2 := by simp [FiniteTorus, ZMod.card]
    have havg1 : (((L : ℝ) ^ 2)⁻¹ ^ (mergeBlocks π s0).parts.card) *
        ∑ _g' : (mergeBlocks π s0).parts → FiniteTorus 2 L, (1 : ℝ) = 1 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_coe, hcardT,
        nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_pow, ← mul_pow,
        inv_mul_cancel₀ hLpos.ne', one_pow]
    have h1 : (((L : ℝ) ^ 2)⁻¹ ^ π.parts.card) *
        ∑ f : π.parts → FiniteTorus 2 L, ∑ g : π.parts → FiniteTorus 2 L,
          (exp (u • singlePairWalkQ L ν γ hν a b)) f g *
            (if pairCoLocated L g s0 then γ else 0) = dens u := by
      simpa [dens, havg1, mul_one] using heval
    calc
      _ ≤ (((L : ℝ) ^ 2)⁻¹ ^ π.parts.card) *
            ∑ f : π.parts → FiniteTorus 2 L, ∑ g : π.parts → FiniteTorus 2 L,
              (exp (u • singlePairWalkQ L ν γ hν a b)) f g *
                (if pairCoLocated L g s0 then γ else 0) :=
        mul_le_mul_of_nonneg_left hdom (by positivity)
      _ = dens u := h1
  calc
    _ ≤ ∫ u in (0 : ℝ)..t, dens u :=
      intervalIntegral.integral_mono_on ht (hcont.intervalIntegrable 0 t)
        (hcont_d.intervalIntegrable 0 t) hbd
    _ = p2 t := hdens_int

private theorem single_merger_deficit1 {ν γ t : ℝ} (hν : 0 ≤ ν) (hγ : 0 ≤ γ) (ht : 0 ≤ t)
    (π : Finpartition (univ : Finset α)) {s0 : Finset (Finset α)}
    (hs0 : s0 ∈ powersetCard 2 π.parts) :
    let R2 := torus2PairChain L ν γ hν hγ
    let p2 (u : ℝ) : ℝ := ((L : ℝ) ^ 2)⁻¹ * ∑ z : FiniteTorus 2 L, R2.semigroup u (some z) none
    (∫ u in (0 : ℝ)..t, (((L : ℝ) ^ 2)⁻¹ ^ π.parts.card) *
      ∑ f : π.parts → FiniteTorus 2 L, ∑ g : π.parts → FiniteTorus 2 L,
        (exp (u • fiberQ L ν γ hν π)) f g * (if pairCoLocated L g s0 then γ else 0)) -
      fiberPartProb L hν hγ π (mergeBlocks π s0) t ≤
      ((π.parts.card - 1).choose 2 : ℝ) * (p2 t) ^ 2 := by
  intro R2 p2
  let R := torus2CoalChain α L ν γ hν hγ
  let dens : ℝ → ℝ := fun u =>
    ((L : ℝ) ^ 2)⁻¹ * ∑ w : FiniteTorus 2 L, γ * R2.semigroup u (some w) (some 0)
  have hdens_int : ∫ u in (0 : ℝ)..t, dens u = p2 t := by
    dsimp [dens, p2]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum]
    · congr 1
      exact Finset.sum_congr rfl fun w _ => pairCoalDensity_integral L hν hγ t w
    · intro w _
      exact (continuous_const.mul (continuous_iff_continuousAt.2 fun u =>
        (R2.hasDerivAt_semigroup u (some w) (some 0)).continuousAt)).intervalIntegrable 0 t
  have hs0_sub : s0 ⊆ π.parts := (Finset.mem_powersetCard.1 hs0).1
  have hs0_card : s0.card = 2 := (Finset.mem_powersetCard.1 hs0).2
  have hσ_card : (mergeBlocks π s0).parts.card + 1 = π.parts.card :=
    card_parts_mergeBlocks hs0_sub hs0_card
  obtain ⟨u0, v0, huv0, hs0_eq⟩ := Finset.card_eq_two.1 hs0_card
  let a : π.parts := ⟨u0, hs0_sub (by rw [hs0_eq]; simp)⟩
  let b : π.parts := ⟨v0, hs0_sub (by rw [hs0_eq]; simp)⟩
  have hab : a ≠ b := fun h => huv0 (congrArg Subtype.val h)
  have hs0_ab : s0 = {a.1, b.1} := hs0_eq
  have hp2_mono (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) t) : p2 (t - u) ≤ p2 t := by
    have htu : 0 ≤ t - u := sub_nonneg.2 hu.2
    dsimp [p2]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ => ?_) (by positivity)
    have hadd : R2.semigroup t (some z) none =
        ∑ w, R2.semigroup (t - u) (some z) w * R2.semigroup u w none := by
      have := R2.semigroup_add (t - u) u
      rw [sub_add_cancel] at this
      rw [this, Matrix.mul_apply]
    rw [hadd]
    calc
      R2.semigroup (t - u) (some z) none
          = R2.semigroup (t - u) (some z) none * R2.semigroup u none none := by
        rw [torus2PairChain_semigroup_none L hν hγ u, mul_one]
      _ ≤ ∑ w, R2.semigroup (t - u) (some z) w * R2.semigroup u w none :=
        Finset.single_le_sum
          (f := fun w => R2.semigroup (t - u) (some z) w * R2.semigroup u w none)
          (fun w _ => mul_nonneg (R2.semigroup_nonneg htu _ _) (R2.semigroup_nonneg hu.1 _ _))
          (Finset.mem_univ none)
  let τ := mergeBlocks π s0
  have hτ_card : τ.parts.card = π.parts.card - 1 := by
    change (mergeBlocks π s0).parts.card = π.parts.card - 1
    omega
  have hcontA : Continuous (fun u : ℝ => (((L : ℝ) ^ 2)⁻¹ ^ π.parts.card) *
      ∑ f : π.parts → FiniteTorus 2 L, ∑ g : π.parts → FiniteTorus 2 L,
        (exp (u • fiberQ L ν γ hν π)) f g * (if pairCoLocated L g s0 then γ else 0)) :=
    continuous_const.mul (continuous_finsetSum _ fun f _ =>
      continuous_finsetSum _ fun g _ => (continuous_exp_fiberQ L hν π f g).mul continuous_const)
  have hcontB : Continuous (fun u : ℝ => (((L : ℝ) ^ 2)⁻¹ ^ π.parts.card) *
      ∑ f : π.parts → FiniteTorus 2 L, ∑ g : π.parts → FiniteTorus 2 L,
        (exp (u • fiberQ L ν γ hν π)) f g * (if pairCoLocated L g s0 then γ else 0) *
          ∑ y : τ.parts → FiniteTorus 2 L, R.semigroup (t - u) (mergeConfig L g s0) ⟨τ, y⟩) := by
    refine continuous_const.mul (continuous_finsetSum _ fun f _ =>
      continuous_finsetSum _ fun g _ =>
        ((continuous_exp_fiberQ L hν π f g).mul continuous_const).mul
          (continuous_finsetSum _ fun y _ => ?_))
    exact (continuous_iff_continuousAt.2 fun r =>
      (R.hasDerivAt_semigroup r (mergeConfig L g s0) ⟨τ, y⟩).continuousAt).comp
      (continuous_const.sub continuous_id)
  have hcontR : Continuous (fun u : ℝ => ((π.parts.card - 1).choose 2 : ℝ) * (dens u * p2 t)) :=
    continuous_const.mul ((continuous_const.mul (continuous_finsetSum _ fun w _ =>
      continuous_const.mul (continuous_iff_continuousAt.2 fun u =>
        (R2.hasDerivAt_semigroup u (some w) (some 0)).continuousAt))).mul continuous_const)
  rw [single_merger_fib_int L hν hγ π hs0,
    ← intervalIntegral.integral_sub (hcontA.intervalIntegrable 0 t)
      (hcontB.intervalIntegrable 0 t)]
  have hbd (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) t) :
      (((L : ℝ) ^ 2)⁻¹ ^ π.parts.card) *
          ∑ f : π.parts → FiniteTorus 2 L, ∑ g : π.parts → FiniteTorus 2 L,
            (exp (u • fiberQ L ν γ hν π)) f g * (if pairCoLocated L g s0 then γ else 0) -
        (((L : ℝ) ^ 2)⁻¹ ^ π.parts.card) *
          ∑ f : π.parts → FiniteTorus 2 L, ∑ g : π.parts → FiniteTorus 2 L,
            (exp (u • fiberQ L ν γ hν π)) f g * (if pairCoLocated L g s0 then γ else 0) *
              ∑ y : τ.parts → FiniteTorus 2 L,
                R.semigroup (t - u) (mergeConfig L g s0) ⟨τ, y⟩ ≤
        ((π.parts.card - 1).choose 2 : ℝ) * (dens u * p2 t) := by
    have htu : 0 ≤ t - u := sub_nonneg.2 hu.2
    let hfun : (τ.parts → FiniteTorus 2 L) → ℝ := fun g' =>
      ∑ ρ with ρ ≠ τ, ∑ y : ρ.parts → FiniteTorus 2 L, R.semigroup (t - u) ⟨τ, g'⟩ ⟨ρ, y⟩
    have h1sub (g : π.parts → FiniteTorus 2 L) :
        1 - ∑ y : τ.parts → FiniteTorus 2 L,
            R.semigroup (t - u) (mergeConfig L g s0) ⟨τ, y⟩ =
          hfun (mergeLoc L g s0) := by
      have htot := R.semigroup_row_sum (t - u) (mergeConfig L g s0)
      rw [Fintype.sum_sigma] at htot
      have hsplit := Finset.add_sum_erase Finset.univ
        (fun ρ : Finpartition (univ : Finset α) =>
          ∑ y : ρ.parts → FiniteTorus 2 L, R.semigroup (t - u) (mergeConfig L g s0) ⟨ρ, y⟩)
        (Finset.mem_univ τ)
      have herase : Finset.univ.erase τ = Finset.univ.filter (· ≠ τ) := by ext ρ; simp
      rw [herase] at hsplit
      change 1 - ∑ y : τ.parts → FiniteTorus 2 L,
          R.semigroup (t - u) (mergeConfig L g s0) ⟨τ, y⟩ =
        ∑ ρ with ρ ≠ τ, ∑ y : ρ.parts → FiniteTorus 2 L,
          R.semigroup (t - u) (mergeConfig L g s0) ⟨ρ, y⟩
      linarith
    have heq_sub :
        (((L : ℝ) ^ 2)⁻¹ ^ π.parts.card) *
            ∑ f : π.parts → FiniteTorus 2 L, ∑ g : π.parts → FiniteTorus 2 L,
              (exp (u • fiberQ L ν γ hν π)) f g * (if pairCoLocated L g s0 then γ else 0) -
          (((L : ℝ) ^ 2)⁻¹ ^ π.parts.card) *
            ∑ f : π.parts → FiniteTorus 2 L, ∑ g : π.parts → FiniteTorus 2 L,
              (exp (u • fiberQ L ν γ hν π)) f g * (if pairCoLocated L g s0 then γ else 0) *
                ∑ y : τ.parts → FiniteTorus 2 L,
                  R.semigroup (t - u) (mergeConfig L g s0) ⟨τ, y⟩ =
        (((L : ℝ) ^ 2)⁻¹ ^ π.parts.card) *
          ∑ f : π.parts → FiniteTorus 2 L, ∑ g : π.parts → FiniteTorus 2 L,
            (exp (u • fiberQ L ν γ hν π)) f g * (if pairCoLocated L g s0 then γ else 0) *
              hfun (mergeLoc L g s0) := by
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      apply congrArg ((((L : ℝ) ^ 2)⁻¹ ^ π.parts.card) * ·)
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [← h1sub g]
      ring
    rw [heq_sub]
    have hdom :
        ∑ f : π.parts → FiniteTorus 2 L, ∑ g : π.parts → FiniteTorus 2 L,
            (exp (u • fiberQ L ν γ hν π)) f g * (if pairCoLocated L g s0 then γ else 0) *
              hfun (mergeLoc L g s0) ≤
          ∑ f : π.parts → FiniteTorus 2 L, ∑ g : π.parts → FiniteTorus 2 L,
            (exp (u • singlePairWalkQ L ν γ hν a b)) f g *
              (if pairCoLocated L g s0 then γ else 0) * hfun (mergeLoc L g s0) := by
      refine Finset.sum_le_sum fun f _ => Finset.sum_le_sum fun g _ => ?_
      have h1 : (exp (u • fiberQ L ν γ hν π)) f g ≤
          (exp (u • singlePairWalkQ L ν γ hν a b)) f g :=
        matrix_exp_le_of_le (fiberQ_off_diag_nonneg L hν π)
          (singlePairWalkQ_off_diag_nonneg L hν a b)
          (fiberQ_le_singlePairWalkQ L hν hγ π hab) hu.1 f g
      have hnn2 : 0 ≤ if pairCoLocated L g s0 then γ else 0 := by split_ifs <;> linarith
      have hnn3 : 0 ≤ hfun (mergeLoc L g s0) :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => R.semigroup_nonneg htu _ _
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hnn2) hnn3
    have heval := uniform_singlePair_merge_eval L hν hγ π hs0 hab hs0_ab u hfun
    have havg :
        (((L : ℝ) ^ 2)⁻¹ ^ τ.parts.card) * ∑ g' : τ.parts → FiniteTorus 2 L, hfun g' =
          ∑ ρ with ρ ≠ τ, fiberPartProb L hν hγ τ ρ (t - u) := by
      dsimp [hfun, fiberPartProb]
      rw [← Finset.mul_sum]
      apply congrArg ((((L : ℝ) ^ 2)⁻¹ ^ τ.parts.card) * ·)
      exact Finset.sum_comm
    have hexit := torus2Coal_total_exit_le L hν hγ htu τ
    dsimp only at hexit
    rw [hτ_card] at hexit
    have hdens_nn : 0 ≤ dens u :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun w _ =>
        mul_nonneg hγ (R2.semigroup_nonneg hu.1 _ _))
    calc
      _ ≤ (((L : ℝ) ^ 2)⁻¹ ^ π.parts.card) *
            ∑ f : π.parts → FiniteTorus 2 L, ∑ g : π.parts → FiniteTorus 2 L,
              (exp (u • singlePairWalkQ L ν γ hν a b)) f g *
                (if pairCoLocated L g s0 then γ else 0) * hfun (mergeLoc L g s0) :=
        mul_le_mul_of_nonneg_left hdom (by positivity)
      _ = dens u * ∑ ρ with ρ ≠ τ, fiberPartProb L hν hγ τ ρ (t - u) := by
        rw [heval, havg]
      _ ≤ dens u * (((π.parts.card - 1).choose 2 : ℝ) * p2 (t - u)) :=
        mul_le_mul_of_nonneg_left hexit hdens_nn
      _ ≤ dens u * (((π.parts.card - 1).choose 2 : ℝ) * p2 t) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hp2_mono u hu) (Nat.cast_nonneg _)) hdens_nn
      _ = ((π.parts.card - 1).choose 2 : ℝ) * (dens u * p2 t) := by ring
  calc
    _ ≤ ∫ u in (0 : ℝ)..t, ((π.parts.card - 1).choose 2 : ℝ) * (dens u * p2 t) :=
      intervalIntegral.integral_mono_on ht ((hcontA.sub hcontB).intervalIntegrable 0 t)
        (hcontR.intervalIntegrable 0 t) hbd
    _ = ((π.parts.card - 1).choose 2 : ℝ) * (p2 t) ^ 2 := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const, hdens_int]
      ring

private theorem single_merger_deficit2 {ν γ t : ℝ} (hν : 0 ≤ ν) (hγ : 0 ≤ γ) (ht : 0 ≤ t)
    (π : Finpartition (univ : Finset α)) {s0 : Finset (Finset α)}
    (hs0 : s0 ∈ powersetCard 2 π.parts) :
    let R2 := torus2PairChain L ν γ hν hγ
    let p2 (u : ℝ) : ℝ := ((L : ℝ) ^ 2)⁻¹ * ∑ z : FiniteTorus 2 L, R2.semigroup u (some z) none
    p2 t - (∫ u in (0 : ℝ)..t, (((L : ℝ) ^ 2)⁻¹ ^ π.parts.card) *
      ∑ f : π.parts → FiniteTorus 2 L, ∑ g : π.parts → FiniteTorus 2 L,
        (exp (u • fiberQ L ν γ hν π)) f g * (if pairCoLocated L g s0 then γ else 0)) ≤
      ((π.parts.card).choose 2 : ℝ) * (p2 t) ^ 2 := by
  intro R2 p2
  let dens : ℝ → ℝ := fun u =>
    ((L : ℝ) ^ 2)⁻¹ * ∑ w : FiniteTorus 2 L, γ * R2.semigroup u (some w) (some 0)
  have hdens_int : ∫ u in (0 : ℝ)..t, dens u = p2 t := by
    dsimp [dens, p2]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum]
    · congr 1
      exact Finset.sum_congr rfl fun w _ => pairCoalDensity_integral L hν hγ t w
    · intro w _
      exact (continuous_const.mul (continuous_iff_continuousAt.2 fun u =>
        (R2.hasDerivAt_semigroup u (some w) (some 0)).continuousAt)).intervalIntegrable 0 t
  have hs0_sub : s0 ⊆ π.parts := (Finset.mem_powersetCard.1 hs0).1
  have hs0_card : s0.card = 2 := (Finset.mem_powersetCard.1 hs0).2
  obtain ⟨u0, v0, huv0, hs0_eq⟩ := Finset.card_eq_two.1 hs0_card
  let a : π.parts := ⟨u0, hs0_sub (by rw [hs0_eq]; simp)⟩
  let b : π.parts := ⟨v0, hs0_sub (by rw [hs0_eq]; simp)⟩
  have hab : a ≠ b := fun h => huv0 (congrArg Subtype.val h)
  have hs0_ab : s0 = {a.1, b.1} := hs0_eq
  have hp2_mono (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) t) : p2 (t - u) ≤ p2 t := by
    have htu : 0 ≤ t - u := sub_nonneg.2 hu.2
    dsimp [p2]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ => ?_) (by positivity)
    have hadd : R2.semigroup t (some z) none =
        ∑ w, R2.semigroup (t - u) (some z) w * R2.semigroup u w none := by
      have := R2.semigroup_add (t - u) u
      rw [sub_add_cancel] at this
      rw [this, Matrix.mul_apply]
    rw [hadd]
    calc
      R2.semigroup (t - u) (some z) none
          = R2.semigroup (t - u) (some z) none * R2.semigroup u none none := by
        rw [torus2PairChain_semigroup_none L hν hγ u, mul_one]
      _ ≤ ∑ w, R2.semigroup (t - u) (some z) w * R2.semigroup u w none :=
        Finset.single_le_sum
          (f := fun w => R2.semigroup (t - u) (some z) w * R2.semigroup u w none)
          (fun w _ => mul_nonneg (R2.semigroup_nonneg htu _ _) (R2.semigroup_nonneg hu.1 _ _))
          (Finset.mem_univ none)
  let I0 : ℝ := ∫ u in (0 : ℝ)..t, (((L : ℝ) ^ 2)⁻¹ ^ π.parts.card) *
    ∑ f : π.parts → FiniteTorus 2 L, ∑ g : π.parts → FiniteTorus 2 L,
      (exp (u • fiberQ L ν γ hν π)) f g * (if pairCoLocated L g s0 then γ else 0)
  have hdef2 : p2 t - I0 ≤ ((π.parts.card).choose 2 : ℝ) * (p2 t) ^ 2 := by
    have hpt (f : π.parts → FiniteTorus 2 L) :
        R2.semigroup t (some (f a - f b)) none -
          ∫ u in (0 : ℝ)..t, ∑ g : π.parts → FiniteTorus 2 L,
            (exp (u • fiberQ L ν γ hν π)) f g * (if pairCoLocated L g s0 then γ else 0) =
        ∫ u in (0 : ℝ)..t, ∑ h : π.parts → FiniteTorus 2 L,
          (exp (u • fiberQ L ν γ hν π)) f h *
            (∑ s ∈ (powersetCard 2 π.parts).erase s0, if pairCoLocated L h s then γ else 0) *
            R2.semigroup (t - u) (some (h a - h b)) none := by
      have hduh_sum :
          (∑ g : π.parts → FiniteTorus 2 L, (exp (t • fiberQ L ν γ hν π)) f g) -
            (∑ g : π.parts → FiniteTorus 2 L, (exp (t • singlePairWalkQ L ν γ hν a b)) f g) =
          ∫ u in (0 : ℝ)..t, ∑ g : π.parts → FiniteTorus 2 L,
            (exp (u • fiberQ L ν γ hν π) * (fiberQ L ν γ hν π - singlePairWalkQ L ν γ hν a b) *
              exp ((t - u) • singlePairWalkQ L ν γ hν a b)) f g := by
        rw [← Finset.sum_sub_distrib]
        simp_rw [matrix_exp_duhamel (fiberQ L ν γ hν π) (singlePairWalkQ L ν γ hν a b) t f]
        refine (intervalIntegral.integral_finsetSum fun g _ => ?_).symm
        have hcont : Continuous (fun u : ℝ =>
            (exp (u • fiberQ L ν γ hν π) * (fiberQ L ν γ hν π - singlePairWalkQ L ν γ hν a b) *
              exp ((t - u) • singlePairWalkQ L ν γ hν a b)) f g) := by
          have heq : (fun u : ℝ =>
              (exp (u • fiberQ L ν γ hν π) * (fiberQ L ν γ hν π - singlePairWalkQ L ν γ hν a b) *
                exp ((t - u) • singlePairWalkQ L ν γ hν a b)) f g) =
              fun u : ℝ => ∑ v, ∑ h, (exp (u • fiberQ L ν γ hν π)) f h *
                (fiberQ L ν γ hν π - singlePairWalkQ L ν γ hν a b) h v *
                (exp ((t - u) • singlePairWalkQ L ν γ hν a b)) v g := by
            funext u; simp only [Matrix.mul_apply, Finset.sum_mul]
          rw [heq]
          refine continuous_finsetSum _ fun v _ => continuous_finsetSum _ fun h _ => ?_
          have hc1 : Continuous (fun u : ℝ => (exp (u • fiberQ L ν γ hν π)) f h) :=
            continuous_exp_fiberQ L hν π f h
          have hc2 : Continuous (fun u : ℝ =>
              (exp ((t - u) • singlePairWalkQ L ν γ hν a b)) v g) := by
            have hinner : Continuous (fun r : ℝ =>
                (exp (r • singlePairWalkQ L ν γ hν a b)) v g) := by
              refine continuous_iff_continuousAt.2 fun r => ?_
              open scoped Matrix.Norms.Operator in
              exact (((LinearMap.toContinuousLinearMap
                (Matrix.entryLinearMap ℝ ℝ v g)).hasFDerivAt
                (x := exp (r • singlePairWalkQ L ν γ hν a b))).comp_hasDerivAt r
                (hasDerivAt_exp_smul_const (𝕂 := ℝ)
                  (singlePairWalkQ L ν γ hν a b) r)).continuousAt
            exact hinner.comp (continuous_const.sub continuous_id)
          exact (hc1.mul continuous_const).mul hc2
        exact hcont.intervalIntegrable 0 t
      have hdiff_q (h v : π.parts → FiniteTorus 2 L) :
          (fiberQ L ν γ hν π - singlePairWalkQ L ν γ hν a b) h v =
            -(if v = h then ∑ s ∈ (powersetCard 2 π.parts).erase s0,
              if pairCoLocated L h s then γ else 0 else 0) := by
        rw [Matrix.sub_apply]
        dsimp [fiberQ, singlePairWalkQ]
        by_cases hvh : v = h
        · subst hvh
          simp only [↓reduceIte, and_true]
          have hsp := Finset.add_sum_erase (powersetCard 2 π.parts)
            (fun s => if pairCoLocated L v s then γ else 0) hs0
          rw [hs0_ab] at hsp
          have hpair_eq : (if pairCoLocated L v {a.1, b.1} then γ else 0) =
              (if v a = v b then γ else 0) := by
            by_cases hv : v a = v b
            · rw [ite_eq_left hv, ite_eq_left ((pairCoLocated_pair_iff L v a b).2 hv)]
            · rw [ite_eq_right hv, ite_eq_right (mt (pairCoLocated_pair_iff L v a b).1 hv)]
          rw [hpair_eq] at hsp
          rw [hs0_ab]
          linarith
        · simp [hvh]
      have hrhs_simp (u : ℝ) :
          ∑ g : π.parts → FiniteTorus 2 L,
              (exp (u • fiberQ L ν γ hν π) * (fiberQ L ν γ hν π - singlePairWalkQ L ν γ hν a b) *
                exp ((t - u) • singlePairWalkQ L ν γ hν a b)) f g =
            -(∑ h : π.parts → FiniteTorus 2 L, (exp (u • fiberQ L ν γ hν π)) f h *
              (∑ s ∈ (powersetCard 2 π.parts).erase s0, if pairCoLocated L h s then γ else 0)) +
            ∑ h : π.parts → FiniteTorus 2 L, (exp (u • fiberQ L ν γ hν π)) f h *
              (∑ s ∈ (powersetCard 2 π.parts).erase s0, if pairCoLocated L h s then γ else 0) *
              R2.semigroup (t - u) (some (h a - h b)) none := by
        have hstep1 :
            ∑ g : π.parts → FiniteTorus 2 L,
              (exp (u • fiberQ L ν γ hν π) * (fiberQ L ν γ hν π - singlePairWalkQ L ν γ hν a b) *
                exp ((t - u) • singlePairWalkQ L ν γ hν a b)) f g =
            ∑ h : π.parts → FiniteTorus 2 L,
              (exp (u • fiberQ L ν γ hν π)) f h *
                (-(∑ s ∈ (powersetCard 2 π.parts).erase s0,
                  if pairCoLocated L h s then γ else 0)) *
                ∑ g : π.parts → FiniteTorus 2 L,
                  (exp ((t - u) • singlePairWalkQ L ν γ hν a b)) h g := by
          simp_rw [Matrix.mul_apply, Finset.sum_mul, hdiff_q]
          rw [Finset.sum_comm]
          have h1 (v : π.parts → FiniteTorus 2 L) :
              ∑ g : π.parts → FiniteTorus 2 L, ∑ h : π.parts → FiniteTorus 2 L,
                (exp (u • fiberQ L ν γ hν π)) f h *
                  -(if v = h then ∑ s ∈ (powersetCard 2 π.parts).erase s0,
                    if pairCoLocated L h s then γ else 0 else 0) *
                  (exp ((t - u) • singlePairWalkQ L ν γ hν a b)) v g =
              (exp (u • fiberQ L ν γ hν π)) f v *
                (-(∑ s ∈ (powersetCard 2 π.parts).erase s0,
                  if pairCoLocated L v s then γ else 0)) *
                ∑ g : π.parts → FiniteTorus 2 L,
                  (exp ((t - u) • singlePairWalkQ L ν γ hν a b)) v g := by
            rw [Finset.sum_comm, Finset.sum_eq_single v]
            · simp [← Finset.mul_sum]
            · intro h _ hne
              refine Finset.sum_eq_zero fun g _ => by simp [hne.symm]
            · intro h'; exact (h' (Finset.mem_univ v)).elim
          exact Finset.sum_congr rfl fun v _ => h1 v
        rw [hstep1]
        simp_rw [sum_exp_singlePairWalkQ_eq L hν hγ hab (t - u)]
        rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun h _ => by ring
      have hsurv := fiberQ_survival_duhamel L hν hγ t π f
      have hsp := sum_exp_singlePairWalkQ_eq L hν hγ hab t f
      have hsplit_surv :
          (∫ u in (0 : ℝ)..t, ∑ g : π.parts → FiniteTorus 2 L,
              (exp (u • fiberQ L ν γ hν π)) f g *
                ∑ s ∈ powersetCard 2 π.parts, (if pairCoLocated L g s then γ else 0)) =
            (∫ u in (0 : ℝ)..t, ∑ g : π.parts → FiniteTorus 2 L,
              (exp (u • fiberQ L ν γ hν π)) f g * (if pairCoLocated L g s0 then γ else 0)) +
            ∫ u in (0 : ℝ)..t, ∑ g : π.parts → FiniteTorus 2 L,
              (exp (u • fiberQ L ν γ hν π)) f g *
                ∑ s ∈ (powersetCard 2 π.parts).erase s0,
                  (if pairCoLocated L g s then γ else 0) := by
        have hcont1 : Continuous (fun u : ℝ => ∑ g : π.parts → FiniteTorus 2 L,
            (exp (u • fiberQ L ν γ hν π)) f g * (if pairCoLocated L g s0 then γ else 0)) := by
          refine continuous_finsetSum _ fun g _ => (continuous_iff_continuousAt.2 fun u => ?_).mul
            continuous_const
          open scoped Matrix.Norms.Operator in
          exact (((LinearMap.toContinuousLinearMap
            (Matrix.entryLinearMap ℝ ℝ f g)).hasFDerivAt
            (x := exp (u • fiberQ L ν γ hν π))).comp_hasDerivAt u
            (hasDerivAt_exp_smul_const (𝕂 := ℝ) (fiberQ L ν γ hν π) u)).continuousAt
        have hcont2 : Continuous (fun u : ℝ => ∑ g : π.parts → FiniteTorus 2 L,
            (exp (u • fiberQ L ν γ hν π)) f g *
              ∑ s ∈ (powersetCard 2 π.parts).erase s0,
                (if pairCoLocated L g s then γ else 0)) := by
          refine continuous_finsetSum _ fun g _ => (continuous_iff_continuousAt.2 fun u => ?_).mul
            continuous_const
          open scoped Matrix.Norms.Operator in
          exact (((LinearMap.toContinuousLinearMap
            (Matrix.entryLinearMap ℝ ℝ f g)).hasFDerivAt
            (x := exp (u • fiberQ L ν γ hν π))).comp_hasDerivAt u
            (hasDerivAt_exp_smul_const (𝕂 := ℝ) (fiberQ L ν γ hν π) u)).continuousAt
        rw [← intervalIntegral.integral_add (hcont1.intervalIntegrable 0 t)
          (hcont2.intervalIntegrable 0 t)]
        refine intervalIntegral.integral_congr fun u _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [← mul_add]
        congr 1
        exact (Finset.add_sum_erase _ _ hs0).symm
      have hcont_e : Continuous (fun u : ℝ => ∑ h : π.parts → FiniteTorus 2 L,
          (exp (u • fiberQ L ν γ hν π)) f h *
            (∑ s ∈ (powersetCard 2 π.parts).erase s0, if pairCoLocated L h s then γ else 0)) :=
        continuous_finsetSum _ fun h _ => (continuous_exp_fiberQ L hν π f h).mul continuous_const
      have hcont_r : Continuous (fun u : ℝ => ∑ h : π.parts → FiniteTorus 2 L,
          (exp (u • fiberQ L ν γ hν π)) f h *
            (∑ s ∈ (powersetCard 2 π.parts).erase s0, if pairCoLocated L h s then γ else 0) *
            R2.semigroup (t - u) (some (h a - h b)) none) := by
        refine continuous_finsetSum _ fun h _ =>
          ((continuous_exp_fiberQ L hν π f h).mul continuous_const).mul ?_
        exact (continuous_iff_continuousAt.2 fun r =>
          (R2.hasDerivAt_semigroup r (some (h a - h b)) none).continuousAt).comp
          (continuous_const.sub continuous_id)
      have hduh2 :
          (∑ g : π.parts → FiniteTorus 2 L, (exp (t • fiberQ L ν γ hν π)) f g) -
            (∑ g : π.parts → FiniteTorus 2 L, (exp (t • singlePairWalkQ L ν γ hν a b)) f g) =
          -(∫ u in (0 : ℝ)..t, ∑ h : π.parts → FiniteTorus 2 L,
              (exp (u • fiberQ L ν γ hν π)) f h *
                ∑ s ∈ (powersetCard 2 π.parts).erase s0, if pairCoLocated L h s then γ else 0) +
            ∫ u in (0 : ℝ)..t, ∑ h : π.parts → FiniteTorus 2 L,
              (exp (u • fiberQ L ν γ hν π)) f h *
                (∑ s ∈ (powersetCard 2 π.parts).erase s0, if pairCoLocated L h s then γ else 0) *
                R2.semigroup (t - u) (some (h a - h b)) none := by
        rw [hduh_sum]
        simp_rw [hrhs_simp]
        have hcont_en : Continuous (fun u : ℝ => -(∑ h : π.parts → FiniteTorus 2 L,
            (exp (u • fiberQ L ν γ hν π)) f h *
              ∑ s ∈ (powersetCard 2 π.parts).erase s0, if pairCoLocated L h s then γ else 0)) :=
          hcont_e.neg
        rw [intervalIntegral.integral_add (hcont_en.intervalIntegrable 0 t)
          (hcont_r.intervalIntegrable 0 t), intervalIntegral.integral_neg]
      linarith
    have havg_R2 :
        (((L : ℝ) ^ 2)⁻¹ ^ π.parts.card) *
          ∑ f : π.parts → FiniteTorus 2 L, R2.semigroup t (some (f a - f b)) none = p2 t := by
      let rest : Finset π.parts := (Finset.univ.erase a).erase b
      let eSplit : ((FiniteTorus 2 L × FiniteTorus 2 L) × (rest → FiniteTorus 2 L)) ≃
          (π.parts → FiniteTorus 2 L) :=
        { toFun := fun q i =>
            if hi : i = a then q.1.1
            else if hi' : i = b then q.1.2
            else q.2 ⟨i, Finset.mem_erase.2 ⟨hi', Finset.mem_erase.2 ⟨hi, Finset.mem_univ _⟩⟩⟩
          invFun := fun f => ((f a, f b), fun j => f j.1)
          left_inv := fun q => by
            rcases q with ⟨⟨z1, z2⟩, r⟩
            refine Prod.ext (Prod.ext (by simp) (by simp [hab.symm])) ?_
            ext ⟨j, hj⟩
            have hja : j ≠ a := (Finset.mem_erase.1 (Finset.mem_erase.1 hj).2).1
            have hjb : j ≠ b := (Finset.mem_erase.1 hj).1
            simp [hja, hjb]
          right_inv := fun f => by
            ext i
            by_cases hia : i = a
            · subst hia; simp
            · by_cases hib : i = b
              · subst hib; simp [hia]
              · simp [hia, hib] }
      have hcard_rest : rest.card + 2 = π.parts.card := by
        have h2 : 2 ≤ π.parts.card := by
          have := Finset.card_le_card hs0_sub
          omega
        have hb_mem : b ∈ Finset.univ.erase a :=
          Finset.mem_erase.2 ⟨hab.symm, Finset.mem_univ b⟩
        rw [show rest = (Finset.univ.erase a).erase b from rfl,
          Finset.card_erase_of_mem hb_mem, Finset.card_erase_of_mem (Finset.mem_univ a),
          Finset.card_univ, Fintype.card_coe]
        omega
      have hLpos : (0 : ℝ) < (L : ℝ) ^ 2 := by
        have : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
        positivity
      rw [← Equiv.sum_comp eSplit, Fintype.sum_prod_type]
      have hcardT : Fintype.card (FiniteTorus 2 L) = L ^ 2 := by simp [FiniteTorus, ZMod.card]
      have hterm (p : FiniteTorus 2 L × FiniteTorus 2 L) :
          ∑ r : rest → FiniteTorus 2 L,
              R2.semigroup t (some (eSplit (p, r) a - eSplit (p, r) b)) none =
            ((L : ℝ) ^ 2) ^ rest.card * R2.semigroup t (some (p.1 - p.2)) none := by
        have ha' (r) : eSplit (p, r) a = p.1 := by simp [eSplit]
        have hb' (r) : eSplit (p, r) b = p.2 := by simp [eSplit, hab.symm]
        simp_rw [ha', hb']
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_coe, hcardT,
          nsmul_eq_mul, Nat.cast_pow, Nat.cast_pow]
      simp_rw [hterm, ← Finset.mul_sum]
      let e2 : (FiniteTorus 2 L × FiniteTorus 2 L) ≃ (FiniteTorus 2 L × FiniteTorus 2 L) :=
        { toFun := fun q => (q.2 + q.1, q.2)
          invFun := fun p => (p.1 - p.2, p.2)
          left_inv := fun q => Prod.ext (add_sub_cancel_left _ _) rfl
          right_inv := fun p => Prod.ext (add_sub_cancel _ _) rfl }
      rw [← Equiv.sum_comp e2, Fintype.sum_prod_type]
      simp only [e2, Equiv.coe_fn_mk, add_sub_cancel_left, Finset.sum_const, Finset.card_univ,
        hcardT, nsmul_eq_mul, Nat.cast_pow, ← Finset.mul_sum, ← hcard_rest]
      dsimp [p2]
      have hpow : (((L : ℝ) ^ 2)⁻¹) ^ (rest.card + 2) =
          (((L : ℝ) ^ 2)⁻¹) ^ rest.card * (((L : ℝ) ^ 2)⁻¹ * ((L : ℝ) ^ 2)⁻¹) := by ring
      rw [hpow]
      have hcancel : (((L : ℝ) ^ 2)⁻¹) ^ rest.card * ((L : ℝ) ^ 2) ^ rest.card = 1 := by
        rw [← mul_pow, inv_mul_cancel₀ hLpos.ne', one_pow]
      have hcancel2 : ((L : ℝ) ^ 2)⁻¹ * (L : ℝ) ^ 2 = 1 := inv_mul_cancel₀ hLpos.ne'
      calc
        (((L : ℝ) ^ 2)⁻¹) ^ rest.card * (((L : ℝ) ^ 2)⁻¹ * ((L : ℝ) ^ 2)⁻¹) *
            (((L : ℝ) ^ 2) ^ rest.card * ((L : ℝ) ^ 2 *
              ∑ x : FiniteTorus 2 L, R2.semigroup t (some x) none))
            = ((((L : ℝ) ^ 2)⁻¹) ^ rest.card * ((L : ℝ) ^ 2) ^ rest.card) *
              (((L : ℝ) ^ 2)⁻¹ * (L : ℝ) ^ 2) *
              (((L : ℝ) ^ 2)⁻¹ * ∑ x : FiniteTorus 2 L, R2.semigroup t (some x) none) := by ring
        _ = ((L : ℝ) ^ 2)⁻¹ * ∑ x : FiniteTorus 2 L, R2.semigroup t (some x) none := by
          rw [hcancel, hcancel2, one_mul, one_mul]
    have hcont_f (f : π.parts → FiniteTorus 2 L) :
        Continuous (fun u : ℝ => ∑ g : π.parts → FiniteTorus 2 L,
          (exp (u • fiberQ L ν γ hν π)) f g * (if pairCoLocated L g s0 then γ else 0)) :=
      continuous_finsetSum _ fun g _ => (continuous_exp_fiberQ L hν π f g).mul continuous_const
    have hcont_rf (f : π.parts → FiniteTorus 2 L) :
        Continuous (fun u : ℝ => ∑ h : π.parts → FiniteTorus 2 L,
          (exp (u • fiberQ L ν γ hν π)) f h *
            (∑ s ∈ (powersetCard 2 π.parts).erase s0, if pairCoLocated L h s then γ else 0) *
            R2.semigroup (t - u) (some (h a - h b)) none) := by
      refine continuous_finsetSum _ fun h _ =>
        ((continuous_exp_fiberQ L hν π f h).mul continuous_const).mul ?_
      exact (continuous_iff_continuousAt.2 fun r =>
        (R2.hasDerivAt_semigroup r (some (h a - h b)) none).continuousAt).comp
        (continuous_const.sub continuous_id)
    have hdiff_eq :
        p2 t - I0 =
          ∫ u in (0 : ℝ)..t, (((L : ℝ) ^ 2)⁻¹ ^ π.parts.card) *
            ∑ f : π.parts → FiniteTorus 2 L, ∑ h : π.parts → FiniteTorus 2 L,
              (exp (u • fiberQ L ν γ hν π)) f h *
                (∑ s ∈ (powersetCard 2 π.parts).erase s0, if pairCoLocated L h s then γ else 0) *
                R2.semigroup (t - u) (some (h a - h b)) none := by
      have hI0_eq : I0 = (((L : ℝ) ^ 2)⁻¹ ^ π.parts.card) *
          ∑ f : π.parts → FiniteTorus 2 L,
            ∫ u in (0 : ℝ)..t, ∑ g : π.parts → FiniteTorus 2 L,
              (exp (u • fiberQ L ν γ hν π)) f g * (if pairCoLocated L g s0 then γ else 0) := by
        dsimp [I0]
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum]
        exact fun f _ => (hcont_f f).intervalIntegrable 0 t
      rw [← havg_R2, hI0_eq, ← mul_sub, ← Finset.sum_sub_distrib,
        Finset.sum_congr rfl fun f _ => hpt f]
      rw [← intervalIntegral.integral_finsetSum fun f _ => (hcont_rf f).intervalIntegrable 0 t,
        ← intervalIntegral.integral_const_mul]
    rw [hdiff_eq]
    have hbound_u (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) t) :
        (((L : ℝ) ^ 2)⁻¹ ^ π.parts.card) *
          ∑ f : π.parts → FiniteTorus 2 L, ∑ h : π.parts → FiniteTorus 2 L,
            (exp (u • fiberQ L ν γ hν π)) f h *
              (∑ s ∈ (powersetCard 2 π.parts).erase s0, if pairCoLocated L h s then γ else 0) *
              R2.semigroup (t - u) (some (h a - h b)) none ≤
          ((π.parts.card).choose 2 : ℝ) * (dens u * p2 t) := by
      have htu : 0 ≤ t - u := sub_nonneg.2 hu.2
      have hswap :
          (((L : ℝ) ^ 2)⁻¹ ^ π.parts.card) *
            ∑ f : π.parts → FiniteTorus 2 L, ∑ h : π.parts → FiniteTorus 2 L,
              (exp (u • fiberQ L ν γ hν π)) f h *
                (∑ s ∈ (powersetCard 2 π.parts).erase s0, if pairCoLocated L h s then γ else 0) *
                R2.semigroup (t - u) (some (h a - h b)) none =
          ∑ s ∈ (powersetCard 2 π.parts).erase s0,
            (((L : ℝ) ^ 2)⁻¹ ^ π.parts.card) *
              ∑ f : π.parts → FiniteTorus 2 L, ∑ h : π.parts → FiniteTorus 2 L,
                (exp (u • fiberQ L ν γ hν π)) f h *
                  (if pairCoLocated L h s then γ else 0) *
                  R2.semigroup (t - u) (some (h a - h b)) none := by
        rw [← Finset.mul_sum]
        congr 1
        have h1 (f : π.parts → FiniteTorus 2 L) :
            ∑ h : π.parts → FiniteTorus 2 L,
              (exp (u • fiberQ L ν γ hν π)) f h *
                (∑ s ∈ (powersetCard 2 π.parts).erase s0, if pairCoLocated L h s then γ else 0) *
                R2.semigroup (t - u) (some (h a - h b)) none =
            ∑ s ∈ (powersetCard 2 π.parts).erase s0, ∑ h : π.parts → FiniteTorus 2 L,
              (exp (u • fiberQ L ν γ hν π)) f h *
                (if pairCoLocated L h s then γ else 0) *
                R2.semigroup (t - u) (some (h a - h b)) none := by
          have h2 (h : π.parts → FiniteTorus 2 L) :
              (exp (u • fiberQ L ν γ hν π)) f h *
                (∑ s ∈ (powersetCard 2 π.parts).erase s0, if pairCoLocated L h s then γ else 0) *
                R2.semigroup (t - u) (some (h a - h b)) none =
              ∑ s ∈ (powersetCard 2 π.parts).erase s0,
                (exp (u • fiberQ L ν γ hν π)) f h *
                  (if pairCoLocated L h s then γ else 0) *
                  R2.semigroup (t - u) (some (h a - h b)) none := by
            rw [Finset.mul_sum, Finset.sum_mul]
          simp_rw [h2]
          exact Finset.sum_comm
        simp_rw [h1]
        exact Finset.sum_comm
      rw [hswap]
      have hterm_s (s : Finset (Finset α)) (hs : s ∈ (powersetCard 2 π.parts).erase s0) :
          (((L : ℝ) ^ 2)⁻¹ ^ π.parts.card) *
            ∑ f : π.parts → FiniteTorus 2 L, ∑ h : π.parts → FiniteTorus 2 L,
              (exp (u • fiberQ L ν γ hν π)) f h *
                (if pairCoLocated L h s then γ else 0) *
                R2.semigroup (t - u) (some (h a - h b)) none ≤ dens u * p2 t := by
        have hne_s : s ≠ s0 := (Finset.mem_erase.1 hs).1
        have hs_mem : s ∈ powersetCard 2 π.parts := (Finset.mem_erase.1 hs).2
        have hs_sub : s ⊆ π.parts := (Finset.mem_powersetCard.1 hs_mem).1
        have hs_card : s.card = 2 := (Finset.mem_powersetCard.1 hs_mem).2
        have hs_ne : s.Nonempty := Finset.card_pos.1 (by omega)
        obtain ⟨u', v', huv', hs_eq⟩ := Finset.card_eq_two.1 hs_card
        let a' : π.parts := ⟨u', hs_sub (by rw [hs_eq]; simp)⟩
        let b' : π.parts := ⟨v', hs_sub (by rw [hs_eq]; simp)⟩
        have hab' : a' ≠ b' := fun h => huv' (congrArg Subtype.val h)
        have hs_ab' : s = {a'.1, b'.1} := hs_eq
        let τ := mergeBlocks π s
        have hparts_τ : τ.parts = insert (s.sup id) (π.parts \ s) := parts_mergeBlocks hs_sub hs_ne
        let supτ : τ.parts := ⟨s.sup id, by rw [hparts_τ]; exact Finset.mem_insert_self _ _⟩
        let mapBlock (c : π.parts) : τ.parts :=
          if hc : c.1 ∈ s then supτ
          else ⟨c.1, by
            rw [hparts_τ]; exact Finset.mem_insert_of_mem (Finset.mem_sdiff.2 ⟨c.2, hc⟩)⟩
        have hmap_ne : mapBlock a ≠ mapBlock b := by
          intro heq
          by_cases ha_s : a.1 ∈ s <;> by_cases hb_s : b.1 ∈ s
          · apply hne_s
            symm
            apply Finset.eq_of_subset_of_card_le
            · intro x hx
              rw [hs0_ab] at hx
              rcases Finset.mem_insert.1 hx with rfl | hx
              · exact ha_s
              · rw [Finset.mem_singleton.1 hx]; exact hb_s
            · omega
          · have h1 : (mapBlock a).1 = (mapBlock b).1 := congrArg Subtype.val heq
            dsimp [mapBlock, supτ] at h1
            rw [dite_eq_left ha_s, dite_eq_right hb_s] at h1
            dsimp at h1
            exact sup_notMem_parts hs_sub hs_card (h1 ▸ b.2)
          · have h1 : (mapBlock a).1 = (mapBlock b).1 := congrArg Subtype.val heq
            dsimp [mapBlock, supτ] at h1
            rw [dite_eq_right ha_s, dite_eq_left hb_s] at h1
            dsimp at h1
            exact sup_notMem_parts hs_sub hs_card (h1.symm ▸ a.2)
          · have h1 : (mapBlock a).1 = (mapBlock b).1 := congrArg Subtype.val heq
            dsimp [mapBlock] at h1
            rw [dite_eq_right ha_s, dite_eq_right hb_s] at h1
            exact hab (Subtype.ext h1)
        have hmerge_eval (h : π.parts → FiniteTorus 2 L) (hcol : pairCoLocated L h s)
            (c : π.parts) : mergeLoc L h s (mapBlock c) = h c := by
          by_cases hc : c.1 ∈ s
          · dsimp [mapBlock]
            rw [dite_eq_left hc]
            exact mergeLoc_sup L hs_sub hs_card hcol c hc
          · dsimp [mapBlock]
            rw [dite_eq_right hc]
            exact mergeLoc_old L h s _ c.2
        let hfun : (τ.parts → FiniteTorus 2 L) → ℝ := fun g' =>
          R2.semigroup (t - u) (some (g' (mapBlock a) - g' (mapBlock b))) none
        have hdom :
            ∑ f : π.parts → FiniteTorus 2 L, ∑ h : π.parts → FiniteTorus 2 L,
              (exp (u • fiberQ L ν γ hν π)) f h *
                (if pairCoLocated L h s then γ else 0) *
                R2.semigroup (t - u) (some (h a - h b)) none ≤
            ∑ f : π.parts → FiniteTorus 2 L, ∑ h : π.parts → FiniteTorus 2 L,
              (exp (u • singlePairWalkQ L ν γ hν a' b')) f h *
                (if pairCoLocated L h s then γ else 0) * hfun (mergeLoc L h s) := by
          refine Finset.sum_le_sum fun f _ => Finset.sum_le_sum fun h _ => ?_
          by_cases hcol : pairCoLocated L h s
          · have hEq : hfun (mergeLoc L h s) = R2.semigroup (t - u) (some (h a - h b)) none := by
              dsimp [hfun]
              rw [hmerge_eval h hcol a, hmerge_eval h hcol b]
            rw [hEq, ite_eq_left hcol]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right
                (matrix_exp_le_of_le (fiberQ_off_diag_nonneg L hν π)
                  (singlePairWalkQ_off_diag_nonneg L hν a' b')
                  (fiberQ_le_singlePairWalkQ L hν hγ π hab') hu.1 f h) hγ)
              (R2.semigroup_nonneg htu _ _)
          · rw [ite_eq_right hcol, mul_zero, zero_mul, mul_zero, zero_mul]
        have heval := uniform_singlePair_merge_eval L hν hγ π hs_mem hab' hs_ab' u hfun
        have havg_hfun :
            (((L : ℝ) ^ 2)⁻¹ ^ τ.parts.card) * ∑ g' : τ.parts → FiniteTorus 2 L, hfun g' =
              p2 (t - u) := by
          let rest' : Finset τ.parts := (Finset.univ.erase (mapBlock a)).erase (mapBlock b)
          let eSplit' : ((FiniteTorus 2 L × FiniteTorus 2 L) × (rest' → FiniteTorus 2 L)) ≃
              (τ.parts → FiniteTorus 2 L) :=
            { toFun := fun q i =>
                if hi : i = mapBlock a then q.1.1
                else if hi' : i = mapBlock b then q.1.2
                else q.2 ⟨i, Finset.mem_erase.2
                  ⟨hi', Finset.mem_erase.2 ⟨hi, Finset.mem_univ _⟩⟩⟩
              invFun := fun g' => ((g' (mapBlock a), g' (mapBlock b)), fun j => g' j.1)
              left_inv := fun q => by
                rcases q with ⟨⟨z1, z2⟩, r⟩
                refine Prod.ext (Prod.ext (by simp) (by simp [hmap_ne.symm])) ?_
                ext ⟨j, hj⟩
                have hja : j ≠ mapBlock a := (Finset.mem_erase.1 (Finset.mem_erase.1 hj).2).1
                have hjb : j ≠ mapBlock b := (Finset.mem_erase.1 hj).1
                simp [hja, hjb]
              right_inv := fun g' => by
                ext i
                by_cases hia : i = mapBlock a
                · subst hia; simp
                · by_cases hib : i = mapBlock b
                  · subst hib; simp [hia]
                  · simp [hia, hib] }
          have hcard_τ : 2 ≤ τ.parts.card := by
            have h1 : ({mapBlock a, mapBlock b} : Finset τ.parts).card = 2 :=
              Finset.card_pair hmap_ne
            have h2 : ({mapBlock a, mapBlock b} : Finset τ.parts).card ≤ τ.parts.card := by
              have := Finset.card_le_univ ({mapBlock a, mapBlock b} : Finset τ.parts)
              simpa using this
            omega
          have hcard_rest' : rest'.card + 2 = τ.parts.card := by
            have hb_mem : mapBlock b ∈ Finset.univ.erase (mapBlock a) :=
              Finset.mem_erase.2 ⟨hmap_ne.symm, Finset.mem_univ _⟩
            rw [show rest' = (Finset.univ.erase (mapBlock a)).erase (mapBlock b) from rfl,
              Finset.card_erase_of_mem hb_mem,
              Finset.card_erase_of_mem (Finset.mem_univ (mapBlock a)),
              Finset.card_univ, Fintype.card_coe]
            omega
          have hLpos : (0 : ℝ) < (L : ℝ) ^ 2 := by
            have : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
            positivity
          rw [← Equiv.sum_comp eSplit', Fintype.sum_prod_type]
          have hterm (p : FiniteTorus 2 L × FiniteTorus 2 L) :
              ∑ r : rest' → FiniteTorus 2 L, hfun (eSplit' (p, r)) =
                ((L : ℝ) ^ 2) ^ rest'.card * R2.semigroup (t - u) (some (p.1 - p.2)) none := by
            have ha' (r) : eSplit' (p, r) (mapBlock a) = p.1 := by simp [eSplit']
            have hb' (r) : eSplit' (p, r) (mapBlock b) = p.2 := by simp [eSplit', hmap_ne.symm]
            dsimp [hfun]
            rw [Finset.sum_congr rfl fun r _ => by rw [ha' r, hb' r], Finset.sum_const,
              Finset.card_univ, Fintype.card_fun, Fintype.card_coe,
              show Fintype.card (FiniteTorus 2 L) = L ^ 2 by simp [FiniteTorus, ZMod.card],
              nsmul_eq_mul, Nat.cast_pow, Nat.cast_pow]
          rw [Finset.sum_congr rfl fun p _ => hterm p, ← Finset.mul_sum]
          let e2 : (FiniteTorus 2 L × FiniteTorus 2 L) ≃ (FiniteTorus 2 L × FiniteTorus 2 L) :=
            { toFun := fun q => (q.2 + q.1, q.2)
              invFun := fun p => (p.1 - p.2, p.2)
              left_inv := fun q => Prod.ext (add_sub_cancel_left _ _) rfl
              right_inv := fun p => Prod.ext (add_sub_cancel _ _) rfl }
          rw [← Equiv.sum_comp e2, Fintype.sum_prod_type]
          have hsum2 :
              ∑ x : FiniteTorus 2 L, ∑ y : FiniteTorus 2 L,
                R2.semigroup (t - u) (some ((e2 (x, y)).1 - (e2 (x, y)).2)) none =
                ((L : ℝ) ^ 2) * ∑ x : FiniteTorus 2 L, R2.semigroup (t - u) (some x) none := by
            have hstep (x : FiniteTorus 2 L) :
                ∑ y : FiniteTorus 2 L,
                  R2.semigroup (t - u) (some ((e2 (x, y)).1 - (e2 (x, y)).2)) none =
                  ((L : ℝ) ^ 2) * R2.semigroup (t - u) (some x) none := by
              have hsub (y : FiniteTorus 2 L) : (e2 (x, y)).1 - (e2 (x, y)).2 = x :=
                add_sub_cancel_left y x
              rw [Finset.sum_congr rfl fun y _ => by rw [hsub y], Finset.sum_const,
                Finset.card_univ,
                show Fintype.card (FiniteTorus 2 L) = L ^ 2 by simp [FiniteTorus, ZMod.card],
                nsmul_eq_mul, Nat.cast_pow]
            rw [Finset.sum_congr rfl fun x _ => hstep x, ← Finset.mul_sum]
          rw [hsum2, ← hcard_rest']
          dsimp [p2]
          have hpow2 :
              (((L : ℝ) ^ 2)⁻¹) ^ (rest'.card + 2) =
                (((L : ℝ) ^ 2)⁻¹) ^ rest'.card * (((L : ℝ) ^ 2)⁻¹ * ((L : ℝ) ^ 2)⁻¹) := by ring
          rw [hpow2]
          have hcancel : (((L : ℝ) ^ 2)⁻¹) ^ rest'.card * ((L : ℝ) ^ 2) ^ rest'.card = 1 := by
            rw [← mul_pow, inv_mul_cancel₀ hLpos.ne', one_pow]
          have hcancel2 : ((L : ℝ) ^ 2)⁻¹ * (L : ℝ) ^ 2 = 1 := inv_mul_cancel₀ hLpos.ne'
          calc
            (((L : ℝ) ^ 2)⁻¹) ^ rest'.card * (((L : ℝ) ^ 2)⁻¹ * ((L : ℝ) ^ 2)⁻¹) *
                (((L : ℝ) ^ 2) ^ rest'.card * ((L : ℝ) ^ 2 *
                  ∑ x : FiniteTorus 2 L, R2.semigroup (t - u) (some x) none))
                = ((((L : ℝ) ^ 2)⁻¹) ^ rest'.card * ((L : ℝ) ^ 2) ^ rest'.card) *
                  (((L : ℝ) ^ 2)⁻¹ * (L : ℝ) ^ 2) *
                  (((L : ℝ) ^ 2)⁻¹ *
                    ∑ x : FiniteTorus 2 L, R2.semigroup (t - u) (some x) none) := by ring
            _ = ((L : ℝ) ^ 2)⁻¹ *
                  ∑ x : FiniteTorus 2 L, R2.semigroup (t - u) (some x) none := by
              rw [hcancel, hcancel2, one_mul, one_mul]
        have hdens_nn : 0 ≤ dens u :=
          mul_nonneg (by positivity) (Finset.sum_nonneg fun w _ =>
            mul_nonneg hγ (R2.semigroup_nonneg hu.1 _ _))
        calc
          _ ≤ (((L : ℝ) ^ 2)⁻¹ ^ π.parts.card) *
                ∑ f : π.parts → FiniteTorus 2 L, ∑ h : π.parts → FiniteTorus 2 L,
                  (exp (u • singlePairWalkQ L ν γ hν a' b')) f h *
                    (if pairCoLocated L h s then γ else 0) * hfun (mergeLoc L h s) :=
            mul_le_mul_of_nonneg_left hdom (by positivity)
          _ = dens u * p2 (t - u) := by rw [heval, havg_hfun]
          _ ≤ dens u * p2 t := mul_le_mul_of_nonneg_left (hp2_mono u hu) hdens_nn
      have hcard_le : (((powersetCard 2 π.parts).erase s0).card : ℝ) ≤
          ((π.parts.card).choose 2 : ℝ) := by
        exact_mod_cast (Finset.card_erase_le.trans (by rw [Finset.card_powersetCard]))
      have hdens_nn : 0 ≤ dens u * p2 t :=
        mul_nonneg
          (mul_nonneg (by positivity) (Finset.sum_nonneg fun w _ =>
            mul_nonneg hγ (R2.semigroup_nonneg hu.1 _ _)))
          (mul_nonneg (by positivity) (Finset.sum_nonneg fun w _ => R2.semigroup_nonneg ht _ _))
      calc
        _ ≤ ∑ _s ∈ (powersetCard 2 π.parts).erase s0, dens u * p2 t :=
          Finset.sum_le_sum fun s hs => hterm_s s hs
        _ = (((powersetCard 2 π.parts).erase s0).card : ℝ) * (dens u * p2 t) := by
          rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((π.parts.card).choose 2 : ℝ) * (dens u * p2 t) :=
          mul_le_mul_of_nonneg_right hcard_le hdens_nn
    have hcont_L : Continuous (fun u : ℝ => (((L : ℝ) ^ 2)⁻¹ ^ π.parts.card) *
        ∑ f : π.parts → FiniteTorus 2 L, ∑ h : π.parts → FiniteTorus 2 L,
          (exp (u • fiberQ L ν γ hν π)) f h *
            (∑ s ∈ (powersetCard 2 π.parts).erase s0, if pairCoLocated L h s then γ else 0) *
            R2.semigroup (t - u) (some (h a - h b)) none) :=
      continuous_const.mul (continuous_finsetSum _ fun f _ => hcont_rf f)
    have hcont_R : Continuous (fun u : ℝ => ((π.parts.card).choose 2 : ℝ) * (dens u * p2 t)) :=
      continuous_const.mul ((continuous_const.mul (continuous_finsetSum _ fun w _ =>
        continuous_const.mul (continuous_iff_continuousAt.2 fun u =>
          (R2.hasDerivAt_semigroup u (some w) (some 0)).continuousAt))).mul continuous_const)
    calc
      _ ≤ ∫ u in (0 : ℝ)..t, ((π.parts.card).choose 2 : ℝ) * (dens u * p2 t) :=
        intervalIntegral.integral_mono_on ht (hcont_L.intervalIntegrable 0 t)
          (hcont_R.intervalIntegrable 0 t) hbound_u
      _ = ((π.parts.card).choose 2 : ℝ) * (p2 t) ^ 2 := by
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const, hdens_int]
        ring
  exact hdef2

/-- Source: berestycki2009, sec. 5.4, Thm. 5.8, pp. 143–144. -/
theorem torus2Coal_single_merger_bounds {ν γ t : ℝ} (hν : 0 ≤ ν) (hγ : 0 ≤ γ) (ht : 0 ≤ t)
    (π : Finpartition (univ : Finset α)) {σ : Finpartition (univ : Finset α)}
    (hσ : σ ∈ merges π) :
    let R2 := torus2PairChain L ν γ hν hγ
    let p2 (u : ℝ) : ℝ := ((L : ℝ) ^ 2)⁻¹ * ∑ z : FiniteTorus 2 L, R2.semigroup u (some z) none
    p2 t - (((π.parts.card).choose 2 : ℝ) + ((π.parts.card - 1).choose 2 : ℝ)) * (p2 t) ^ 2 ≤
      fiberPartProb L hν hγ π σ t ∧
    fiberPartProb L hν hγ π σ t ≤ p2 t := by
  intro R2 p2
  let R := torus2CoalChain α L ν γ hν hγ
  obtain ⟨s0, hs0, rfl⟩ := Finset.mem_image.1 hσ
  have hI0_le := single_merger_I0_le L hν hγ ht π hs0
  have hdef1 := single_merger_deficit1 L hν hγ ht π hs0
  have hdef2 := single_merger_deficit2 L hν hγ ht π hs0
  dsimp only at hI0_le hdef1 hdef2
  have hupper : fiberPartProb L hν hγ π (mergeBlocks π s0) t ≤ p2 t := by
    have hcontA : Continuous (fun u : ℝ => (((L : ℝ) ^ 2)⁻¹ ^ π.parts.card) *
        ∑ f : π.parts → FiniteTorus 2 L, ∑ g : π.parts → FiniteTorus 2 L,
          (exp (u • fiberQ L ν γ hν π)) f g * (if pairCoLocated L g s0 then γ else 0) *
            ∑ y : (mergeBlocks π s0).parts → FiniteTorus 2 L,
              R.semigroup (t - u) (mergeConfig L g s0) ⟨mergeBlocks π s0, y⟩) := by
      refine continuous_const.mul (continuous_finsetSum _ fun f _ =>
        continuous_finsetSum _ fun g _ =>
          ((continuous_exp_fiberQ L hν π f g).mul continuous_const).mul
            (continuous_finsetSum _ fun y _ => ?_))
      exact (continuous_iff_continuousAt.2 fun r =>
        (R.hasDerivAt_semigroup r (mergeConfig L g s0) ⟨mergeBlocks π s0, y⟩).continuousAt).comp
        (continuous_const.sub continuous_id)
    have hcontB : Continuous (fun u : ℝ => (((L : ℝ) ^ 2)⁻¹ ^ π.parts.card) *
        ∑ f : π.parts → FiniteTorus 2 L, ∑ g : π.parts → FiniteTorus 2 L,
          (exp (u • fiberQ L ν γ hν π)) f g * (if pairCoLocated L g s0 then γ else 0)) :=
      continuous_const.mul (continuous_finsetSum _ fun f _ =>
        continuous_finsetSum _ fun g _ => (continuous_exp_fiberQ L hν π f g).mul continuous_const)
    rw [single_merger_fib_int L hν hγ π hs0]
    refine (intervalIntegral.integral_mono_on ht (hcontA.intervalIntegrable 0 t)
      (hcontB.intervalIntegrable 0 t) fun u hu => ?_).trans hI0_le
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun f _ => Finset.sum_le_sum fun g _ => ?_)
      (by positivity)
    have hsum_le1 : ∑ y : (mergeBlocks π s0).parts → FiniteTorus 2 L,
        R.semigroup (t - u) (mergeConfig L g s0) ⟨mergeBlocks π s0, y⟩ ≤ 1 := by
      have htot := R.semigroup_row_sum (t - u) (mergeConfig L g s0)
      rw [Fintype.sum_sigma] at htot
      have hle := Finset.single_le_sum
        (f := fun ρ : Finpartition (univ : Finset α) =>
          ∑ y : ρ.parts → FiniteTorus 2 L, R.semigroup (t - u) (mergeConfig L g s0) ⟨ρ, y⟩)
        (fun ρ _ => Finset.sum_nonneg fun y _ => R.semigroup_nonneg (sub_nonneg.2 hu.2) _ _)
        (Finset.mem_univ (mergeBlocks π s0))
      linarith
    have hnn : 0 ≤ (exp (u • fiberQ L ν γ hν π)) f g * (if pairCoLocated L g s0 then γ else 0) :=
      mul_nonneg
        (matrix_exp_entry_nonneg_of_off_diag_nonneg (fiberQ_off_diag_nonneg L hν π) hu.1 f g)
        (by split_ifs <;> linarith)
    exact mul_le_of_le_one_right hnn hsum_le1
  exact ⟨by linarith, hupper⟩

end SingleMergerAndMixing

section SpatialL1AndSkorokhod

variable {α : Type*} [Fintype α] [DecidableEq α]

private theorem prod_l1_sub_le_finset {ι β : Type*} [DecidableEq ι] [Fintype β]
    (p q : ι → β → ℝ)
    (hp0 : ∀ i b, 0 ≤ p i b) (hq0 : ∀ i b, 0 ≤ q i b)
    (hp1 : ∀ i, ∑ b : β, p i b = 1) (hq1 : ∀ i, ∑ b : β, q i b = 1)
    (s : Finset ι) :
    ∑ g : s → β, |∏ i : s, p i.1 (g i) - ∏ i : s, q i.1 (g i)| ≤
      ∑ i ∈ s, ∑ b : β, |p i b - q i b| := by
  induction s using Finset.induction_on with
  | empty =>
    simp
  | @insert a s ha ih =>
    let e : (β × (s → β)) ≃ (({x // x ∈ insert a s}) → β) :=
      { toFun := fun r j =>
          if hj : j.1 = a then r.1
          else r.2 ⟨j.1, (Finset.mem_insert.1 j.2).resolve_left hj⟩
        invFun := fun g =>
          (g ⟨a, Finset.mem_insert_self a s⟩,
            fun j => g ⟨j.1, Finset.mem_insert_of_mem j.2⟩)
        left_inv := fun r => by
          rcases r with ⟨b, f⟩
          refine Prod.ext (by simp) ?_
          funext j
          have hj : j.1 ≠ a := fun h => ha (h ▸ j.2)
          simp [hj]
        right_inv := fun g => by
          funext j
          by_cases hj : j.1 = a
          · dsimp; rw [ite_eq_left hj]; exact congrArg g (Subtype.ext hj.symm)
          · dsimp; rw [ite_eq_right hj] }
    have hprod_split (p' : ι → β → ℝ) (b : β) (f : s → β) :
        ∏ i : ({x // x ∈ insert a s}), p' i.1 (e (b, f) i) =
          p' a b * ∏ i : s, p' i.1 (f i) := by
      let a' : {x // x ∈ insert a s} := ⟨a, Finset.mem_insert_self a s⟩
      have h1 := Finset.mul_prod_erase (Finset.univ : Finset {x // x ∈ insert a s})
        (fun i => p' i.1 (e (b, f) i)) (Finset.mem_univ a')
      rw [← h1]
      congr 1
      · simp [a', e]
      · refine Finset.prod_bij
          (fun (j : {x // x ∈ insert a s}) (hj : j ∈ Finset.univ.erase a') =>
            (⟨j.1, (Finset.mem_insert.1 j.2).resolve_left
              (fun h => (Finset.mem_erase.1 hj).1 (Subtype.ext h))⟩ : s))
          (fun _ _ => Finset.mem_univ _)
          (fun j1 _ j2 _ h => Subtype.ext (Subtype.mk.inj h))
          (fun k _ => ⟨⟨k.1, Finset.mem_insert_of_mem k.2⟩,
            Finset.mem_erase.2 ⟨fun h => by
              have hval : k.1 = a := Subtype.ext_iff.1 h
              exact ha (hval ▸ k.2), Finset.mem_univ _⟩,
            rfl⟩)
          (fun j hj => ?_)
        have hne : j.1 ≠ a := fun h => (Finset.mem_erase.1 hj).1 (Subtype.ext h)
        simp [e, hne]
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Finset.sum_insert ha]
    have hstep (b : β) (f : s → β) :
        |∏ i : {x // x ∈ insert a s}, p i.1 (e (b, f) i) -
            ∏ i : {x // x ∈ insert a s}, q i.1 (e (b, f) i)| ≤
          |p a b - q a b| * (∏ i : s, p i.1 (f i)) +
            q a b * |∏ i : s, p i.1 (f i) - ∏ i : s, q i.1 (f i)| := by
      rw [hprod_split p, hprod_split q]
      have htri : p a b * ∏ i : s, p i.1 (f i) - q a b * ∏ i : s, q i.1 (f i) =
          (p a b - q a b) * (∏ i : s, p i.1 (f i)) +
            q a b * (∏ i : s, p i.1 (f i) - ∏ i : s, q i.1 (f i)) := by ring
      rw [htri]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (Finset.prod_nonneg fun i _ => hp0 i.1 (f i)),
        abs_of_nonneg (hq0 a b)]
    calc
      ∑ b : β, ∑ f : s → β,
          |∏ i : {x // x ∈ insert a s}, p i.1 (e (b, f) i) -
            ∏ i : {x // x ∈ insert a s}, q i.1 (e (b, f) i)|
          ≤ ∑ b : β, ∑ f : s → β,
              (|p a b - q a b| * (∏ i : s, p i.1 (f i)) +
                q a b * |∏ i : s, p i.1 (f i) - ∏ i : s, q i.1 (f i)|) :=
        Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun f _ => hstep b f
      _ = (∑ b : β, |p a b - q a b|) * (∑ f : s → β, ∏ i : s, p i.1 (f i)) +
            (∑ b : β, q a b) * ∑ f : s → β, |∏ i : s, p i.1 (f i) - ∏ i : s, q i.1 (f i)| := by
        simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
      _ = (∑ b : β, |p a b - q a b|) +
            ∑ f : s → β, |∏ i : s, p i.1 (f i) - ∏ i : s, q i.1 (f i)| := by
        have hsum_p : ∑ f : s → β, ∏ i : s, p i.1 (f i) = 1 := by
          rw [← Fintype.prod_sum (fun (i : s) (b : β) => p i.1 b)]
          exact Finset.prod_eq_one fun i _ => hp1 i.1
        rw [hsum_p, hq1 a, mul_one, one_mul]
      _ ≤ (∑ b : β, |p a b - q a b|) + ∑ i ∈ s, ∑ b : β, |p i b - q i b| :=
        add_le_add le_rfl ih

theorem prod_l1_sub_le {ι β : Type*} [Fintype ι] [DecidableEq ι] [Fintype β]
    (p q : ι → β → ℝ)
    (hp0 : ∀ i b, 0 ≤ p i b) (hq0 : ∀ i b, 0 ≤ q i b)
    (hp1 : ∀ i, ∑ b : β, p i b = 1) (hq1 : ∀ i, ∑ b : β, q i b = 1) :
    ∑ g : ι → β, |∏ i : ι, p i (g i) - ∏ i : ι, q i (g i)| ≤
      ∑ i : ι, ∑ b : β, |p i b - q i b| := by
  let U : Finset ι := Finset.univ
  let e : (U → β) ≃ (ι → β) :=
    { toFun := fun f i => f ⟨i, Finset.mem_univ i⟩
      invFun := fun g j => g j.1
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h := prod_l1_sub_le_finset p q hp0 hq0 hp1 hq1 U
  rw [← Equiv.sum_comp e]
  refine (le_of_eq ?_).trans h
  refine Finset.sum_congr rfl fun g _ => ?_
  congr 1
  have hp_eq : ∏ i : ι, p i (e g i) = ∏ i : U, p i.1 (g i) :=
    (Finset.prod_coe_sort U (fun i => p i (e g i))).symm
  have hq_eq : ∏ i : ι, q i (e g i) = ∏ i : U, q i.1 (g i) :=
    (Finset.prod_coe_sort U (fun i => q i (e g i))).symm
  rw [hp_eq, hq_eq]

theorem stochastic_l1_contraction {S : Type*} [Fintype S]
    (P : Matrix S S ℝ) (hP0 : ∀ x y, 0 ≤ P x y) (hP1 : ∀ x, ∑ y, P x y = 1)
    (u v : S → ℝ) :
    ∑ y : S, |∑ x : S, u x * P x y - ∑ x : S, v x * P x y| ≤ ∑ x : S, |u x - v x| := by
  have hle (y : S) :
      |∑ x : S, u x * P x y - ∑ x : S, v x * P x y| ≤ ∑ x : S, |u x - v x| * P x y := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← sub_mul, abs_mul, abs_of_nonneg (hP0 x y)]
  calc
    ∑ y : S, |∑ x : S, u x * P x y - ∑ x : S, v x * P x y|
        ≤ ∑ y : S, ∑ x : S, |u x - v x| * P x y := Finset.sum_le_sum fun y _ => hle y
    _ = ∑ x : S, |u x - v x| * ∑ y : S, P x y := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
    _ = ∑ x : S, |u x - v x| := by
      refine Finset.sum_congr rfl fun x _ => by rw [hP1 x, mul_one]

/-- Source: berestycki2009, sec. 5.4, Thm. 5.8, pp. 143–144. -/
theorem torus2Coal_point_mixing_le (L : ℕ) [NeZero L] {ν γ s ε : ℝ}
    (hν : 0 ≤ ν) (hγ : 0 ≤ γ) (hs : 0 ≤ s)
    (hmix : ∀ z : FiniteTorus 2 L,
      ∑ w : FiniteTorus 2 L, |(torus2WalkChain L ν hν).semigroup s z w - ((L : ℝ) ^ 2)⁻¹| ≤ ε)
    (x : SpatialConfig α L) :
    ∑ y : SpatialConfig α L,
        |(torus2CoalChain α L ν γ hν hγ).semigroup s x y - fiberUnif L x.1 y| ≤
      2 * (1 - ∑ g : x.1.parts → FiniteTorus 2 L,
        (torus2CoalChain α L ν γ hν hγ).semigroup s x ⟨x.1, g⟩) +
        (x.1.parts.card : ℝ) * ε := by
  let R := torus2CoalChain α L ν γ hν hγ
  let W := (torus2WalkChain L ν hν).semigroup s
  rcases x with ⟨π, f⟩
  rw [Fintype.sum_sigma]
  have hsplit := Finset.add_sum_erase Finset.univ
    (fun σ : Finpartition (univ : Finset α) =>
      ∑ g : σ.parts → FiniteTorus 2 L, |R.semigroup s ⟨π, f⟩ ⟨σ, g⟩ - fiberUnif L π ⟨σ, g⟩|)
    (Finset.mem_univ π)
  rw [← hsplit]
  have hoff : ∑ σ ∈ Finset.univ.erase π, ∑ g : σ.parts → FiniteTorus 2 L,
        |R.semigroup s ⟨π, f⟩ ⟨σ, g⟩ - fiberUnif L π ⟨σ, g⟩| =
      1 - ∑ g : π.parts → FiniteTorus 2 L, R.semigroup s ⟨π, f⟩ ⟨π, g⟩ := by
    have hterm (σ : Finpartition (univ : Finset α)) (hσ : σ ∈ Finset.univ.erase π) :
        ∑ g : σ.parts → FiniteTorus 2 L, |R.semigroup s ⟨π, f⟩ ⟨σ, g⟩ - fiberUnif L π ⟨σ, g⟩| =
          ∑ g : σ.parts → FiniteTorus 2 L, R.semigroup s ⟨π, f⟩ ⟨σ, g⟩ := by
      have hne : σ ≠ π := (Finset.mem_erase.1 hσ).1
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [fiberUnif, ite_eq_right hne, sub_zero, abs_of_nonneg (R.semigroup_nonneg hs _ _)]
    rw [Finset.sum_congr rfl hterm]
    have htot := R.semigroup_row_sum s ⟨π, f⟩
    rw [Fintype.sum_sigma, ← Finset.add_sum_erase Finset.univ
      (fun σ : Finpartition (univ : Finset α) =>
        ∑ g : σ.parts → FiniteTorus 2 L, R.semigroup s ⟨π, f⟩ ⟨σ, g⟩) (Finset.mem_univ π)] at htot
    linarith
  have hon : ∑ g : π.parts → FiniteTorus 2 L,
        |R.semigroup s ⟨π, f⟩ ⟨π, g⟩ - fiberUnif L π ⟨π, g⟩| ≤
      (1 - ∑ g : π.parts → FiniteTorus 2 L, R.semigroup s ⟨π, f⟩ ⟨π, g⟩) +
        (π.parts.card : ℝ) * ε := by
    have hprod_sum : ∑ g : π.parts → FiniteTorus 2 L, ∏ i : π.parts, W (f i) (g i) = 1 := by
      rw [← Fintype.prod_sum (fun (i : π.parts) (z : FiniteTorus 2 L) => W (f i) z)]
      exact Finset.prod_eq_one fun i _ => (torus2WalkChain L ν hν).semigroup_row_sum s (f i)
    have hle_prod (g : π.parts → FiniteTorus 2 L) :
        R.semigroup s ⟨π, f⟩ ⟨π, g⟩ ≤ ∏ i : π.parts, W (f i) (g i) := by
      rw [torus2CoalChain_semigroup_same_part L hν hγ s π f g, ← exp_prodWalkQ_eq_prod L hν s f g]
      exact matrix_exp_le_of_le (fiberQ_off_diag_nonneg L hν π)
        (prodWalkQ_off_diag_nonneg L hν) (fiberQ_le_prodWalkQ L hν hγ π) hs f g
    have htri (g : π.parts → FiniteTorus 2 L) :
        |R.semigroup s ⟨π, f⟩ ⟨π, g⟩ - fiberUnif L π ⟨π, g⟩| ≤
          (∏ i : π.parts, W (f i) (g i) - R.semigroup s ⟨π, f⟩ ⟨π, g⟩) +
            |∏ i : π.parts, W (f i) (g i) - ∏ _i : π.parts, ((L : ℝ) ^ 2)⁻¹| := by
      have hunif : fiberUnif L π ⟨π, g⟩ = ∏ _i : π.parts, ((L : ℝ) ^ 2)⁻¹ := by
        rw [fiberUnif, ite_eq_left rfl, Finset.prod_const, Finset.card_univ, Fintype.card_coe]
      rw [hunif]
      have h1 : R.semigroup s ⟨π, f⟩ ⟨π, g⟩ - ∏ _i : π.parts, ((L : ℝ) ^ 2)⁻¹ =
          -(∏ i : π.parts, W (f i) (g i) - R.semigroup s ⟨π, f⟩ ⟨π, g⟩) +
            (∏ i : π.parts, W (f i) (g i) - ∏ _i : π.parts, ((L : ℝ) ^ 2)⁻¹) := by ring
      rw [h1]
      refine (abs_add_le _ _).trans ?_
      rw [abs_neg, abs_of_nonneg (sub_nonneg.2 (hle_prod g))]
    have hLpos : (0 : ℝ) < (L : ℝ) ^ 2 := by
      have : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
      positivity
    have hunif_sum : ∑ _w : FiniteTorus 2 L, ((L : ℝ) ^ 2)⁻¹ = 1 := by
      rw [Finset.sum_const, Finset.card_univ,
        show Fintype.card (FiniteTorus 2 L) = L ^ 2 by simp [FiniteTorus, ZMod.card],
        nsmul_eq_mul, Nat.cast_pow, mul_inv_cancel₀ hLpos.ne']
    have hprod_err :
        ∑ g : π.parts → FiniteTorus 2 L,
            |∏ i : π.parts, W (f i) (g i) - ∏ _i : π.parts, ((L : ℝ) ^ 2)⁻¹| ≤
          (π.parts.card : ℝ) * ε := by
      have h1 := prod_l1_sub_le (fun (i : π.parts) (z : FiniteTorus 2 L) => W (f i) z)
        (fun (_i : π.parts) (_z : FiniteTorus 2 L) => ((L : ℝ) ^ 2)⁻¹)
        (fun i z => (torus2WalkChain L ν hν).semigroup_nonneg hs (f i) z)
        (fun _ _ => by positivity)
        (fun i => (torus2WalkChain L ν hν).semigroup_row_sum s (f i))
        (fun _ => hunif_sum)
      refine h1.trans ?_
      calc
        ∑ i : π.parts, ∑ z : FiniteTorus 2 L, |W (f i) z - ((L : ℝ) ^ 2)⁻¹|
            ≤ ∑ _i : π.parts, ε := Finset.sum_le_sum fun i _ => hmix (f i)
        _ = (π.parts.card : ℝ) * ε := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
    calc
      ∑ g : π.parts → FiniteTorus 2 L, |R.semigroup s ⟨π, f⟩ ⟨π, g⟩ - fiberUnif L π ⟨π, g⟩|
          ≤ ∑ g : π.parts → FiniteTorus 2 L,
              ((∏ i : π.parts, W (f i) (g i) - R.semigroup s ⟨π, f⟩ ⟨π, g⟩) +
                |∏ i : π.parts, W (f i) (g i) - ∏ _i : π.parts, ((L : ℝ) ^ 2)⁻¹|) :=
        Finset.sum_le_sum fun g _ => htri g
      _ = (1 - ∑ g : π.parts → FiniteTorus 2 L, R.semigroup s ⟨π, f⟩ ⟨π, g⟩) +
            ∑ g : π.parts → FiniteTorus 2 L,
              |∏ i : π.parts, W (f i) (g i) - ∏ _i : π.parts, ((L : ℝ) ^ 2)⁻¹| := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hprod_sum]
      _ ≤ (1 - ∑ g : π.parts → FiniteTorus 2 L, R.semigroup s ⟨π, f⟩ ⟨π, g⟩) +
            (π.parts.card : ℝ) * ε := add_le_add le_rfl hprod_err
  linarith

private theorem mem_merges_of_le_of_card_succ {π σ : Finpartition (univ : Finset α)}
    (hle : π ≤ σ) (hc : σ.parts.card + 1 = π.parts.card) : σ ∈ merges π := by
  have hmap : ∀ b ∈ σ.parts, (π.parts.filter fun a => a ≤ b).Nonempty := by
    intro b hb
    obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.2 (σ.ne_bot hb)
    have hxπ : x ∈ (Finset.univ : Finset α) := Finset.mem_univ x
    rw [← π.sup_parts] at hxπ
    obtain ⟨a, ha, hxa⟩ := Finset.mem_sup.1 hxπ
    obtain ⟨b', hb', hab'⟩ := hle ha
    have hbb' : b' = b := by
      by_contra hne
      exact (Finset.disjoint_left.1 (σ.disjoint hb' hb hne) (hab' hxa)) hx
    exact ⟨a, Finset.mem_filter.2 ⟨ha, hbb' ▸ hab'⟩⟩
  have hsum_card : ∑ b ∈ σ.parts, (π.parts.filter fun a => a ≤ b).card = π.parts.card := by
    have hdisj : Set.PairwiseDisjoint (σ.parts : Set (Finset α))
        (fun b => π.parts.filter fun a => a ≤ b) := by
      intro b1 hb1 b2 hb2 hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro a ha1 ha2
      obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.2 (π.ne_bot (Finset.mem_filter.1 ha1).1)
      exact Finset.disjoint_left.1 (σ.disjoint hb1 hb2 hne)
        ((Finset.mem_filter.1 ha1).2 hx) ((Finset.mem_filter.1 ha2).2 hx)
    rw [← Finset.card_biUnion hdisj]
    congr 1
    ext a
    simp only [Finset.mem_biUnion, Finset.mem_filter]
    exact ⟨fun ⟨_, _, ha, _⟩ => ha, fun ha => by
      obtain ⟨b, hb, hab⟩ := hle ha; exact ⟨b, hb, ha, hab⟩⟩
  have hsum_sub : ∑ b ∈ σ.parts, ((π.parts.filter fun a => a ≤ b).card - 1) = 1 := by
    have hge1 : ∀ b ∈ σ.parts, 1 ≤ (π.parts.filter fun a => a ≤ b).card :=
      fun b hb => Finset.card_pos.2 (hmap b hb)
    have hadd : ∑ b ∈ σ.parts, ((π.parts.filter fun a => a ≤ b).card - 1) +
        σ.parts.card = π.parts.card := by
      rw [show σ.parts.card = ∑ _b ∈ σ.parts, (1 : ℕ) by simp, ← Finset.sum_add_distrib,
        Finset.sum_congr rfl fun b hb => Nat.sub_add_cancel (hge1 b hb), hsum_card]
    omega
  obtain ⟨b0, hb0, hb0_ge⟩ : ∃ b0 ∈ σ.parts, (π.parts.filter fun a => a ≤ b0).card = 2 := by
    by_contra hall
    push Not at hall
    have hcases : ∀ b ∈ σ.parts, (π.parts.filter fun a => a ≤ b).card - 1 = 0 ∨
        2 ≤ (π.parts.filter fun a => a ≤ b).card - 1 := by
      intro b hb
      have hne2 := hall b hb
      have hge1 := Finset.card_pos.2 (hmap b hb)
      omega
    by_cases hex : ∃ b ∈ σ.parts, 2 ≤ (π.parts.filter fun a => a ≤ b).card - 1
    · obtain ⟨b, hb, h2⟩ := hex
      have hle' := Finset.single_le_sum
        (f := fun x => (π.parts.filter fun a => a ≤ x).card - 1) (fun _ _ => Nat.zero_le _) hb
      omega
    · push Not at hex
      have h0 : ∑ b ∈ σ.parts, ((π.parts.filter fun a => a ≤ b).card - 1) = 0 :=
        Finset.sum_eq_zero fun b hb => (hcases b hb).resolve_right (not_le.2 (hex b hb))
      omega
  have hsdiff_eq : π.parts \ σ.parts = π.parts.filter fun a => a ≤ b0 := by
    ext a
    simp only [Finset.mem_sdiff, Finset.mem_filter]
    constructor
    · rintro ⟨ha, hna⟩
      refine ⟨ha, ?_⟩
      obtain ⟨b, hb, hab⟩ := hle ha
      by_cases hbb0 : b = b0
      · exact hbb0 ▸ hab
      · exfalso
        have hcard_b : (π.parts.filter fun c => c ≤ b).card = 1 := by
          have h1' : 1 ≤ (π.parts.filter fun c => c ≤ b).card := Finset.card_pos.2 (hmap b hb)
          have h2' : (π.parts.filter fun c => c ≤ b0).card - 1 +
              ((π.parts.filter fun c => c ≤ b).card - 1) ≤ 1 := by
            have hpair : ({b0, b} : Finset (Finset α)) ⊆ σ.parts := by
              intro z hz
              rcases Finset.mem_insert.1 hz with rfl | hz
              · exact hb0
              · rw [Finset.mem_singleton.1 hz]; exact hb
            have hsum2 := Finset.sum_le_sum_of_subset_of_nonneg
              (f := fun x => (π.parts.filter fun c => c ≤ x).card - 1) hpair
              (fun _ _ _ => Nat.zero_le _)
            rw [Finset.sum_pair (Ne.symm hbb0)] at hsum2
            omega
          omega
        have huniq : ∀ c ∈ π.parts, c ≤ b → c = a := by
          intro c hc hcb
          exact Finset.card_le_one.1 hcard_b.le c (Finset.mem_filter.2 ⟨hc, hcb⟩)
            a (Finset.mem_filter.2 ⟨ha, hab⟩)
        have hba : b = a := by
          apply Finset.Subset.antisymm _ hab
          intro x hx
          have hxπ : x ∈ (Finset.univ : Finset α) := Finset.mem_univ x
          rw [← π.sup_parts] at hxπ
          obtain ⟨c, hc, hxc⟩ := Finset.mem_sup.1 hxπ
          obtain ⟨b', hb', hcb'⟩ := hle hc
          have hbb' : b' = b := by
            by_contra hne
            exact Finset.disjoint_left.1 (σ.disjoint hb' hb hne) (hcb' hxc) hx
          exact (huniq c hc (hbb' ▸ hcb')) ▸ hxc
        exact hna (hba ▸ hb)
    · rintro ⟨ha, hab0⟩
      refine ⟨ha, fun haσ => ?_⟩
      have hne_b0 : a ≠ b0 := by
        intro heq
        subst heq
        obtain ⟨c, hc, hca⟩ := Finset.exists_mem_ne (by omega : 1 <
          (π.parts.filter fun c => c ≤ a).card) a
        obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.2 (π.ne_bot (Finset.mem_filter.1 hc).1)
        exact Finset.disjoint_left.1 (π.disjoint (Finset.mem_filter.1 hc).1 ha hca) hx
          ((Finset.mem_filter.1 hc).2 hx)
      obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.2 (π.ne_bot ha)
      exact Finset.disjoint_left.1 (σ.disjoint haσ hb0 hne_b0) hx (hab0 hx)
  have hcard_sdiff : (π.parts \ σ.parts).card = 2 := by rw [hsdiff_eq, hb0_ge]
  rw [merges, Finset.mem_image]
  refine ⟨π.parts \ σ.parts, Finset.mem_powersetCard.2 ⟨Finset.sdiff_subset, hcard_sdiff⟩, ?_⟩
  apply Finpartition.ext
  rw [parts_mergeBlocks Finset.sdiff_subset (Finset.card_pos.1 (by omega))]
  have hdiff_sdiff : π.parts \ (π.parts \ σ.parts) = π.parts ∩ σ.parts := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_inter]; tauto
  rw [hdiff_sdiff]
  have hsub_inter : π.parts ∩ σ.parts ⊆ σ.parts := Finset.inter_subset_right
  have hcard_sdiff2 : (σ.parts \ (π.parts ∩ σ.parts)).card = 1 := by
    have h1 := Finset.card_sdiff_add_card_inter π.parts σ.parts
    have h2 := Finset.card_sdiff_of_subset hsub_inter
    omega
  obtain ⟨b1, hb1_eq'⟩ := Finset.card_eq_one.1 hcard_sdiff2
  have hb1_mem : b1 ∈ σ.parts \ (π.parts ∩ σ.parts) := by rw [hb1_eq']; simp
  have hb1σ : b1 ∈ σ.parts := (Finset.mem_sdiff.1 hb1_mem).1
  have hsup_eq : (π.parts \ σ.parts).sup id = b1 := by
    apply Finset.Subset.antisymm
    · refine Finset.sup_le fun a ha => ?_
      obtain ⟨b, hb, hab⟩ := hle (Finset.mem_sdiff.1 ha).1
      have hbb1 : b = b1 := by
        by_contra hne
        have hb_in : b ∈ π.parts ∩ σ.parts := by
          by_contra hnot_in
          have : b ∈ ({b1} : Finset (Finset α)) := by
            rw [← hb1_eq']; exact Finset.mem_sdiff.2 ⟨hb, hnot_in⟩
          exact hne (Finset.mem_singleton.1 this)
        have ha_ne_b : a ≠ b := fun h => (Finset.mem_sdiff.1 ha).2 (h ▸ hb)
        obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.2 (π.ne_bot (Finset.mem_sdiff.1 ha).1)
        exact Finset.disjoint_left.1
          (π.disjoint (Finset.mem_sdiff.1 ha).1 (Finset.mem_inter.1 hb_in).1 ha_ne_b)
          hx (hab hx)
      exact hbb1 ▸ hab
    · intro x hx
      have hxπ : x ∈ (Finset.univ : Finset α) := Finset.mem_univ x
      rw [← π.sup_parts] at hxπ
      obtain ⟨a, ha, hxa⟩ := Finset.mem_sup.1 hxπ
      have ha_not : a ∉ σ.parts := by
        intro haσ
        have ha_ne : a ≠ b1 := fun h =>
          (Finset.mem_sdiff.1 hb1_mem).2 (Finset.mem_inter.2 ⟨h ▸ ha, hb1σ⟩)
        exact Finset.disjoint_left.1 (σ.disjoint haσ hb1σ ha_ne) hxa hx
      exact Finset.mem_sup.2 ⟨a, Finset.mem_sdiff.2 ⟨ha, ha_not⟩, hxa⟩
  rw [hsup_eq]
  have hu := Finset.sdiff_union_of_subset hsub_inter
  rw [hb1_eq', Finset.singleton_union] at hu
  exact hu

private theorem kingman_entry_taylor_le (δ : ℝ) (hδ : 0 ≤ δ)
    (π σ : Finpartition (univ : Finset α)) :
    |(partitionChain α).semigroup δ π σ -
        ((if π = σ then (1 : ℝ) else 0) + δ * (partitionChain α).Q π σ)| ≤
      ((∑ τ : Finpartition (univ : Finset α), |((partitionChain α).Q ^ 2) π τ|) / 2) * δ ^ 2 := by
  let K := partitionChain α
  let M : ℝ := ∑ τ : Finpartition (univ : Finset α), |(K.Q ^ 2) π τ|
  have hM_nn : 0 ≤ M := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hQ2_bound (u : ℝ) (hu : 0 ≤ u) : |(K.Q ^ 2 * K.semigroup u) π σ| ≤ M := by
    rw [Matrix.mul_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine Finset.sum_le_sum fun τ _ => ?_
    rw [abs_mul, abs_of_nonneg (K.semigroup_nonneg hu τ σ)]
    have hle1 : K.semigroup u τ σ ≤ 1 := by
      have htot := K.semigroup_row_sum u τ
      have hle := Finset.single_le_sum (f := fun ρ => K.semigroup u τ ρ)
        (fun ρ _ => K.semigroup_nonneg hu τ ρ) (Finset.mem_univ σ)
      linarith
    exact mul_le_of_le_one_right (abs_nonneg _) hle1
  have hderiv1 (u : ℝ) :
      HasDerivAt (fun r => K.semigroup r π σ) ((K.Q * K.semigroup u) π σ) u := by
    have h := K.hasDerivAt_semigroup u π σ
    have hcomm : K.semigroup u * K.Q = K.Q * K.semigroup u := by
      change exp (u • K.Q) * K.Q = K.Q * exp (u • K.Q)
      exact (Commute.exp_left (Commute.smul_left (Commute.refl K.Q) u)).eq
    rw [hcomm] at h
    exact h
  have hderiv2 (u : ℝ) :
      HasDerivAt (fun r => (K.Q * K.semigroup r) π σ) ((K.Q ^ 2 * K.semigroup u) π σ) u := by
    have hfun : (fun r => (K.Q * K.semigroup r) π σ) =
        fun r => ∑ τ, K.Q π τ * K.semigroup r τ σ := by
      funext r; rw [Matrix.mul_apply]
    rw [hfun]
    have hd : HasDerivAt (fun r => ∑ τ, K.Q π τ * K.semigroup r τ σ)
        (∑ τ, K.Q π τ * (K.Q * K.semigroup u) τ σ) u :=
      HasDerivAt.fun_sum fun τ _ => (hderiv1 u |> fun _ =>
        by
          have h := K.hasDerivAt_semigroup u τ σ
          have hcomm : K.semigroup u * K.Q = K.Q * K.semigroup u := by
            change exp (u • K.Q) * K.Q = K.Q * exp (u • K.Q)
            exact (Commute.exp_left (Commute.smul_left (Commute.refl K.Q) u)).eq
          rw [hcomm] at h
          exact h.const_mul (K.Q π τ))
    refine hd.congr_deriv ?_
    rw [sq, Matrix.mul_assoc, Matrix.mul_apply]
  have hcont2 : Continuous (fun u => (K.Q ^ 2 * K.semigroup u) π σ) := by
    have hfun : (fun u => (K.Q ^ 2 * K.semigroup u) π σ) =
        fun u => ∑ τ, (K.Q ^ 2) π τ * K.semigroup u τ σ := by
      funext u; rw [Matrix.mul_apply]
    rw [hfun]
    exact continuous_finsetSum _ fun τ _ => continuous_const.mul
      (continuous_iff_continuousAt.2 fun u => (K.hasDerivAt_semigroup u τ σ).continuousAt)
  have hcont1 : Continuous (fun u => (K.Q * K.semigroup u) π σ) :=
    continuous_iff_continuousAt.2 fun u => (hderiv2 u).continuousAt
  have hftc1 (r : ℝ) :
      (K.Q * K.semigroup r) π σ - K.Q π σ = ∫ u in (0 : ℝ)..r, (K.Q ^ 2 * K.semigroup u) π σ := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hderiv2 u)
      (hcont2.intervalIntegrable 0 r)
    rw [K.semigroup_zero, Matrix.mul_one] at h
    exact h.symm
  have hftc0 :
      K.semigroup δ π σ - (if π = σ then (1 : ℝ) else 0) =
        ∫ r in (0 : ℝ)..δ, (K.Q * K.semigroup r) π σ := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hderiv1 r)
      (hcont1.intervalIntegrable 0 δ)
    rw [K.semigroup_zero, Matrix.one_apply] at h
    exact h.symm
  have hrem :
      K.semigroup δ π σ - ((if π = σ then (1 : ℝ) else 0) + δ * K.Q π σ) =
        ∫ r in (0 : ℝ)..δ, ((K.Q * K.semigroup r) π σ - K.Q π σ) := by
    rw [intervalIntegral.integral_sub (hcont1.intervalIntegrable 0 δ)
      (continuous_const.intervalIntegrable 0 δ), intervalIntegral.integral_const, smul_eq_mul,
      sub_zero, ← hftc0]
    ring
  rw [hrem]
  have hbound_r (r : ℝ) (hr : r ∈ Set.Icc (0 : ℝ) δ) :
      |(K.Q * K.semigroup r) π σ - K.Q π σ| ≤ M * r := by
    rw [hftc1 r]
    calc
      |∫ u in (0 : ℝ)..r, (K.Q ^ 2 * K.semigroup u) π σ|
          ≤ ∫ u in (0 : ℝ)..r, |(K.Q ^ 2 * K.semigroup u) π σ| :=
        intervalIntegral.abs_integral_le_integral_abs hr.1
      _ ≤ ∫ _u in (0 : ℝ)..r, M :=
        intervalIntegral.integral_mono_on hr.1 (hcont2.abs.intervalIntegrable 0 r)
          (continuous_const.intervalIntegrable 0 r) (fun u hu => hQ2_bound u hu.1)
      _ = M * r := by rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm]
  calc
    |∫ r in (0 : ℝ)..δ, ((K.Q * K.semigroup r) π σ - K.Q π σ)|
        ≤ ∫ r in (0 : ℝ)..δ, |(K.Q * K.semigroup r) π σ - K.Q π σ| :=
      intervalIntegral.abs_integral_le_integral_abs hδ
    _ ≤ ∫ r in (0 : ℝ)..δ, M * r :=
      intervalIntegral.integral_mono_on hδ
        ((hcont1.sub continuous_const).abs.intervalIntegrable 0 δ)
        ((continuous_const.mul continuous_id).intervalIntegrable 0 δ) hbound_r
    _ = M / 2 * δ ^ 2 := by
      rw [intervalIntegral.integral_const_mul, integral_id]
      ring

theorem torus2Coal_macroStep_l1_le (L : ℕ) [NeZero L] {ν γ Δ' s δ ε : ℝ}
    (hν : 0 ≤ ν) (hγ : 0 ≤ γ) (hΔ' : 0 ≤ Δ') (hs : 0 ≤ s) (hδ : 0 ≤ δ)
    (hmix : ∀ z : FiniteTorus 2 L,
      ∑ w : FiniteTorus 2 L, |(torus2WalkChain L ν hν).semigroup s z w - ((L : ℝ) ^ 2)⁻¹| ≤ ε)
    (π : Finpartition (univ : Finset α)) :
    let R := torus2CoalChain α L ν γ hν hγ
    let R2 := torus2PairChain L ν γ hν hγ
    let p2 (u : ℝ) : ℝ := ((L : ℝ) ^ 2)⁻¹ * ∑ z : FiniteTorus 2 L, R2.semigroup u (some z) none
    let K := partitionChain α
    let Ck : ℝ := ∑ _σ : Finpartition (univ : Finset α),
      (∑ τ : Finpartition (univ : Finset α), |(K.Q ^ 2) π τ|) / 2
    let C2 : ℝ := (((π.parts.card).choose 2 : ℝ) + ((π.parts.card - 1).choose 2 : ℝ))
    let C3 : ℝ := ((π.parts.card).choose 2 : ℝ) * ((π.parts.card - 1).choose 2 : ℝ)
    ∑ y : SpatialConfig α L,
        |∑ x : SpatialConfig α L, fiberUnif L π x * R.semigroup (Δ' + s) x y -
          ∑ σ : Finpartition (univ : Finset α), K.semigroup δ π σ * fiberUnif L σ y| ≤
      2 * (((π.parts.card).choose 2 : ℝ) * (p2 (Δ' + s) - p2 Δ') +
        ((π.parts.card).choose 2 : ℝ) * C2 * (p2 Δ') ^ 2 +
        (π.parts.card : ℝ) * C3 * (p2 (Δ' + s)) ^ 2) +
      (Fintype.card α : ℝ) * ε +
      2 * (((π.parts.card).choose 2 : ℝ) * (|p2 Δ' - δ| + C2 * (p2 Δ') ^ 2) +
        C3 * (p2 Δ') ^ 2 + Ck * δ ^ 2) := by
  intro R R2 p2 K Ck C2 C3
  let μ : SpatialConfig α L → ℝ := fun x =>
    ∑ x0 : SpatialConfig α L, fiberUnif L π x0 * R.semigroup Δ' x0 x
  let μUnif : SpatialConfig α L → ℝ := fun y =>
    ∑ σ : Finpartition (univ : Finset α), fiberPartProb L hν hγ π σ Δ' * fiberUnif L σ y
  let tgt : SpatialConfig α L → ℝ := fun y =>
    ∑ σ : Finpartition (univ : Finset α), K.semigroup δ π σ * fiberUnif L σ y
  have hμ_nn (x : SpatialConfig α L) : 0 ≤ μ x :=
    Finset.sum_nonneg fun x0 _ => mul_nonneg (by dsimp [fiberUnif]; split_ifs <;> positivity)
      (R.semigroup_nonneg hΔ' x0 x)
  have hμ_ev (y : SpatialConfig α L) :
      ∑ x : SpatialConfig α L, fiberUnif L π x * R.semigroup (Δ' + s) x y =
        ∑ x : SpatialConfig α L, μ x * R.semigroup s x y := by
    simp_rw [R.semigroup_add Δ' s, Matrix.mul_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    dsimp [μ]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x0 _ => by ring
  have hμUnif_eq (y : SpatialConfig α L) :
      μUnif y = ∑ x : SpatialConfig α L, μ x * fiberUnif L x.1 y := by
    rcases y with ⟨τ, g⟩
    dsimp [μUnif]
    rw [Finset.sum_eq_single τ]
    · rw [Fintype.sum_sigma, Finset.sum_eq_single τ]
      · rw [fiberUnif, ite_eq_left rfl,
          Finset.sum_congr rfl fun f _ => by rw [fiberUnif, ite_eq_left rfl]]
        dsimp only
        rw [← Finset.sum_mul]
        congr 1
        dsimp [μ]
        rw [Finset.sum_comm]
        rw [fiberPartProb_eq_uniform_sum L hν hγ π τ Δ']
        refine Finset.sum_congr rfl fun x0 _ => Finset.mul_sum _ _ _
      · intro σ _ hσ
        refine Finset.sum_eq_zero fun f _ => by rw [fiberUnif, ite_eq_right hσ.symm, mul_zero]
      · intro h; exact (h (Finset.mem_univ τ)).elim
    · intro σ _ hσ
      rw [fiberUnif, ite_eq_right hσ.symm, mul_zero]
    · intro h; exact (h (Finset.mem_univ τ)).elim
  have htri_tot :
      ∑ y : SpatialConfig α L, |∑ x : SpatialConfig α L, μ x * R.semigroup s x y - tgt y| ≤
        ∑ y : SpatialConfig α L, |∑ x : SpatialConfig α L, μ x * R.semigroup s x y - μUnif y| +
          ∑ y : SpatialConfig α L, |μUnif y - tgt y| := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun y _ => abs_sub_le _ _ _
  have hmix_part :
      ∑ y : SpatialConfig α L, |∑ x : SpatialConfig α L, μ x * R.semigroup s x y - μUnif y| ≤
        2 * (∑ x : SpatialConfig α L, μ x *
          (1 - ∑ g : x.1.parts → FiniteTorus 2 L, R.semigroup s x ⟨x.1, g⟩)) +
        (Fintype.card α : ℝ) * ε := by
    have hμ_sum : ∑ x : SpatialConfig α L, μ x = 1 := by
      dsimp [μ]
      rw [Finset.sum_comm]
      have hrow (x0 : SpatialConfig α L) :
          ∑ x : SpatialConfig α L, fiberUnif L π x0 * R.semigroup Δ' x0 x = fiberUnif L π x0 := by
        rw [← Finset.mul_sum, R.semigroup_row_sum Δ' x0, mul_one]
      simp_rw [hrow]
      rw [Fintype.sum_sigma, Finset.sum_eq_single π]
      · have hLpos : (0 : ℝ) < (L : ℝ) ^ 2 := by
          have : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
          positivity
        have hcardT : Fintype.card (FiniteTorus 2 L) = L ^ 2 := by simp [FiniteTorus, ZMod.card]
        rw [Finset.sum_congr rfl fun f _ => by rw [fiberUnif, ite_eq_left rfl]]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_coe, hcardT,
          nsmul_eq_mul, Nat.cast_pow, Nat.cast_pow, mul_comm, ← mul_pow,
          inv_mul_cancel₀ hLpos.ne', one_pow]
      · intro σ _ hσ
        refine Finset.sum_eq_zero fun f _ => by rw [fiberUnif, ite_eq_right hσ]
      · intro h; exact (h (Finset.mem_univ π)).elim
    have hle_y (y : SpatialConfig α L) :
        |∑ x : SpatialConfig α L, μ x * R.semigroup s x y - μUnif y| ≤
          ∑ x : SpatialConfig α L, μ x * |R.semigroup s x y - fiberUnif L x.1 y| := by
      rw [hμUnif_eq y, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← mul_sub, abs_mul, abs_of_nonneg (hμ_nn x)]
    calc
      ∑ y : SpatialConfig α L, |∑ x : SpatialConfig α L, μ x * R.semigroup s x y - μUnif y|
          ≤ ∑ y : SpatialConfig α L, ∑ x : SpatialConfig α L,
              μ x * |R.semigroup s x y - fiberUnif L x.1 y| :=
        Finset.sum_le_sum fun y _ => hle_y y
      _ = ∑ x : SpatialConfig α L, μ x * ∑ y : SpatialConfig α L,
            |R.semigroup s x y - fiberUnif L x.1 y| := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ x : SpatialConfig α L, μ x *
            (2 * (1 - ∑ g : x.1.parts → FiniteTorus 2 L, R.semigroup s x ⟨x.1, g⟩) +
              (Fintype.card α : ℝ) * ε) := by
        refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (hμ_nn x)
        refine (torus2Coal_point_mixing_le L hν hγ hs hmix x).trans ?_
        have hε_nn : 0 ≤ ε :=
          (Finset.sum_nonneg fun _ _ => abs_nonneg _).trans (hmix 0)
        have hcard_le : (x.1.parts.card : ℝ) ≤ (Fintype.card α : ℝ) := by
          exact_mod_cast (by simpa using x.1.card_parts_le_card)
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hcard_le hε_nn)
      _ = 2 * (∑ x : SpatialConfig α L, μ x *
            (1 - ∑ g : x.1.parts → FiniteTorus 2 L, R.semigroup s x ⟨x.1, g⟩)) +
          (Fintype.card α : ℝ) * ε := by
        have hre (x : SpatialConfig α L) :
            μ x * (2 * (1 - ∑ g : x.1.parts → FiniteTorus 2 L, R.semigroup s x ⟨x.1, g⟩) +
                (Fintype.card α : ℝ) * ε) =
              2 * (μ x * (1 - ∑ g : x.1.parts → FiniteTorus 2 L, R.semigroup s x ⟨x.1, g⟩)) +
                μ x * ((Fintype.card α : ℝ) * ε) := by ring
        simp_rw [hre, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hμ_sum, one_mul]
  have hexit_bound :
      ∑ x : SpatialConfig α L, μ x *
          (1 - ∑ g : x.1.parts → FiniteTorus 2 L, R.semigroup s x ⟨x.1, g⟩) ≤
        ((π.parts.card).choose 2 : ℝ) * (p2 (Δ' + s) - p2 Δ') +
          ((π.parts.card).choose 2 : ℝ) * C2 * (p2 Δ') ^ 2 +
          (π.parts.card : ℝ) * C3 * (p2 (Δ' + s)) ^ 2 := by
    have hstep_x (x : SpatialConfig α L) :
        1 - ∑ g : x.1.parts → FiniteTorus 2 L, R.semigroup s x ⟨x.1, g⟩ ≤
          ∑ y : SpatialConfig α L, ((x.1.parts.card : ℝ) - (y.1.parts.card : ℝ)) *
            R.semigroup s x y := by
      have htot := R.semigroup_row_sum s x
      rw [Fintype.sum_sigma] at htot ⊢
      have hsplit := Finset.add_sum_erase Finset.univ
        (fun σ : Finpartition (univ : Finset α) =>
          ∑ g : σ.parts → FiniteTorus 2 L, R.semigroup s x ⟨σ, g⟩) (Finset.mem_univ x.1)
      have hlhs : 1 - ∑ g : x.1.parts → FiniteTorus 2 L, R.semigroup s x ⟨x.1, g⟩ =
          ∑ σ ∈ Finset.univ.erase x.1, ∑ g : σ.parts → FiniteTorus 2 L, R.semigroup s x ⟨σ, g⟩ := by
        linarith
      rw [hlhs]
      have hsplit2 := Finset.add_sum_erase Finset.univ
        (fun σ : Finpartition (univ : Finset α) =>
          ∑ g : σ.parts → FiniteTorus 2 L,
            ((x.1.parts.card : ℝ) - (σ.parts.card : ℝ)) * R.semigroup s x ⟨σ, g⟩)
        (Finset.mem_univ x.1)
      rw [← hsplit2]
      have hzero : ∑ g : x.1.parts → FiniteTorus 2 L,
          ((x.1.parts.card : ℝ) - (x.1.parts.card : ℝ)) * R.semigroup s x ⟨x.1, g⟩ = 0 := by
        simp
      rw [hzero, zero_add]
      refine Finset.sum_le_sum fun σ hσ => Finset.sum_le_sum fun g _ => ?_
      by_cases hle : x.1 ≤ σ
      · have hlt : x.1 < σ := lt_of_le_of_ne hle (Finset.mem_erase.1 hσ).1.symm
        have hcard_lt : σ.parts.card < x.1.parts.card := finpartition_card_parts_lt_of_lt hlt
        have hge1 : (1 : ℝ) ≤ (x.1.parts.card : ℝ) - (σ.parts.card : ℝ) := by
          have : σ.parts.card + 1 ≤ x.1.parts.card := hcard_lt
          have : (σ.parts.card : ℝ) + 1 ≤ (x.1.parts.card : ℝ) := by exact_mod_cast this
          linarith
        exact le_mul_of_one_le_left (R.semigroup_nonneg hs x ⟨σ, g⟩) hge1
      · have h0 : R.semigroup s x ⟨σ, g⟩ = 0 :=
          matrix_exp_eq_zero_of_preorder (p := Sigma.fst) (torus2CoalChain_Q_mono L hν hγ) s hle
        rw [h0, mul_zero]
    have hdrop :
        ∑ x : SpatialConfig α L, μ x *
            ∑ y : SpatialConfig α L,
              ((x.1.parts.card : ℝ) - (y.1.parts.card : ℝ)) * R.semigroup s x y =
          (∑ σ : Finpartition (univ : Finset α),
              ((π.parts.card : ℝ) - (σ.parts.card : ℝ)) * fiberPartProb L hν hγ π σ (Δ' + s)) -
          (∑ σ : Finpartition (univ : Finset α),
              ((π.parts.card : ℝ) - (σ.parts.card : ℝ)) * fiberPartProb L hν hγ π σ Δ') := by
      have h1 : ∑ x : SpatialConfig α L, μ x *
            ∑ y : SpatialConfig α L,
              ((x.1.parts.card : ℝ) - (y.1.parts.card : ℝ)) * R.semigroup s x y =
          (∑ x : SpatialConfig α L, μ x * (x.1.parts.card : ℝ)) -
          (∑ y : SpatialConfig α L,
            (∑ x : SpatialConfig α L, μ x * R.semigroup s x y) * (y.1.parts.card : ℝ)) := by
        have hsub (x : SpatialConfig α L) :
            μ x * ∑ y : SpatialConfig α L,
                ((x.1.parts.card : ℝ) - (y.1.parts.card : ℝ)) * R.semigroup s x y =
              μ x * (x.1.parts.card : ℝ) -
                ∑ y : SpatialConfig α L, μ x * R.semigroup s x y * (y.1.parts.card : ℝ) := by
          have hre (y : SpatialConfig α L) :
              ((x.1.parts.card : ℝ) - (y.1.parts.card : ℝ)) * R.semigroup s x y =
                (x.1.parts.card : ℝ) * R.semigroup s x y -
                  R.semigroup s x y * (y.1.parts.card : ℝ) := by ring
          simp_rw [hre, Finset.sum_sub_distrib, ← Finset.mul_sum, R.semigroup_row_sum s x,
            mul_one, mul_sub, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun y _ => by ring
        simp_rw [hsub, Finset.sum_sub_distrib]
        congr 1
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun y _ => (Finset.sum_mul _ _ _).symm
      rw [h1]
      have hE (t : ℝ) :
          ∑ y : SpatialConfig α L,
              (∑ x0 : SpatialConfig α L, fiberUnif L π x0 * R.semigroup t x0 y) *
                (y.1.parts.card : ℝ) =
            ∑ σ : Finpartition (univ : Finset α),
              (σ.parts.card : ℝ) * fiberPartProb L hν hγ π σ t := by
        rw [Fintype.sum_sigma]
        refine Finset.sum_congr rfl fun σ _ => ?_
        dsimp only
        rw [← Finset.sum_mul, mul_comm]
        congr 1
        rw [Finset.sum_comm, fiberPartProb_eq_uniform_sum L hν hγ π σ t]
        exact Finset.sum_congr rfl fun x0 _ => (Finset.mul_sum _ _ _).symm
      have hpart1 : ∑ x : SpatialConfig α L, μ x * (x.1.parts.card : ℝ) =
          ∑ σ : Finpartition (univ : Finset α),
            (σ.parts.card : ℝ) * fiberPartProb L hν hγ π σ Δ' := hE Δ'
      have hpart2 : ∑ y : SpatialConfig α L,
            (∑ x : SpatialConfig α L, μ x * R.semigroup s x y) * (y.1.parts.card : ℝ) =
          ∑ σ : Finpartition (univ : Finset α),
            (σ.parts.card : ℝ) * fiberPartProb L hν hγ π σ (Δ' + s) := by
        simp_rw [← hμ_ev]
        exact hE (Δ' + s)
      rw [hpart1, hpart2]
      have hshift (t : ℝ) :
          ∑ σ : Finpartition (univ : Finset α),
              ((π.parts.card : ℝ) - (σ.parts.card : ℝ)) * fiberPartProb L hν hγ π σ t =
            (π.parts.card : ℝ) -
              ∑ σ : Finpartition (univ : Finset α),
                (σ.parts.card : ℝ) * fiberPartProb L hν hγ π σ t := by
        simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum,
          fiberPartProb_sum L hν hγ π t, mul_one]
      rw [hshift (Δ' + s), hshift Δ']
      ring
    have hupper_Δs :
        ∑ σ : Finpartition (univ : Finset α),
            ((π.parts.card : ℝ) - (σ.parts.card : ℝ)) * fiberPartProb L hν hγ π σ (Δ' + s) ≤
          ((π.parts.card).choose 2 : ℝ) * p2 (Δ' + s) +
            (π.parts.card : ℝ) * C3 * (p2 (Δ' + s)) ^ 2 := by
      have hpos_t : 0 ≤ Δ' + s := add_nonneg hΔ' hs
      have hsplit_all :
          ∑ σ : Finpartition (univ : Finset α),
              ((π.parts.card : ℝ) - (σ.parts.card : ℝ)) * fiberPartProb L hν hγ π σ (Δ' + s) ≤
            ∑ σ ∈ merges π, fiberPartProb L hν hγ π σ (Δ' + s) +
              (π.parts.card : ℝ) *
                ∑ σ with σ.parts.card + 2 ≤ π.parts.card, fiberPartProb L hν hγ π σ (Δ' + s) := by
        rw [Finset.mul_sum]
        have hdisj : Disjoint (merges π)
            (Finset.univ.filter fun σ : Finpartition (univ : Finset α) =>
              σ.parts.card + 2 ≤ π.parts.card) := by
          rw [Finset.disjoint_left]
          intro σ h1 h2
          have hc1 := card_parts_of_mem_merges h1
          have hc2 := (Finset.mem_filter.1 h2).2
          omega
        have hsub_sum :
            ∑ σ ∈ merges π ∪ Finset.univ.filter (fun σ : Finpartition (univ : Finset α) =>
                σ.parts.card + 2 ≤ π.parts.card),
              ((π.parts.card : ℝ) - (σ.parts.card : ℝ)) * fiberPartProb L hν hγ π σ (Δ' + s) =
            ∑ σ : Finpartition (univ : Finset α),
              ((π.parts.card : ℝ) - (σ.parts.card : ℝ)) * fiberPartProb L hν hγ π σ (Δ' + s) := by
          refine Finset.sum_subset (Finset.subset_univ _) fun σ _ hnot => ?_
          by_cases hle : π ≤ σ
          · by_cases heq : π = σ
            · rw [heq, sub_self, zero_mul]
            · have hlt := finpartition_card_parts_lt_of_lt (lt_of_le_of_ne hle heq)
              by_cases hc : σ.parts.card + 1 = π.parts.card
              · exact (hnot (Finset.mem_union_left _ (mem_merges_of_le_of_card_succ hle hc))).elim
              · exact (hnot (Finset.mem_union_right _
                  (Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega⟩))).elim
          · rw [fiberPartProb_eq_zero_of_not_le L hν hγ hle (Δ' + s), mul_zero]
        rw [← hsub_sum, Finset.sum_union hdisj]
        refine add_le_add ?_ ?_
        · refine Finset.sum_le_sum fun σ hσ => ?_
          have hc := card_parts_of_mem_merges hσ
          have h1 : (π.parts.card : ℝ) - (σ.parts.card : ℝ) = 1 := by
            have : (σ.parts.card : ℝ) + 1 = (π.parts.card : ℝ) := by exact_mod_cast hc
            linarith
          rw [h1, one_mul]
        · refine Finset.sum_le_sum fun σ _ => ?_
          exact mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) σ.parts.card])
            (fiberPartProb_nonneg L hν hγ π σ hpos_t)
      refine hsplit_all.trans ?_
      have hsingle : ∑ σ ∈ merges π, fiberPartProb L hν hγ π σ (Δ' + s) ≤
          ((π.parts.card).choose 2 : ℝ) * p2 (Δ' + s) := by
        calc
          ∑ σ ∈ merges π, fiberPartProb L hν hγ π σ (Δ' + s)
              ≤ ∑ _σ ∈ merges π, p2 (Δ' + s) :=
            Finset.sum_le_sum fun σ hσ =>
              (torus2Coal_single_merger_bounds L hν hγ hpos_t π hσ).2
          _ = ((π.parts.card).choose 2 : ℝ) * p2 (Δ' + s) := by
            rw [Finset.sum_const, card_merges, nsmul_eq_mul]
      have hmulti :
          ∑ σ with σ.parts.card + 2 ≤ π.parts.card, fiberPartProb L hν hγ π σ (Δ' + s) ≤
            C3 * (p2 (Δ' + s)) ^ 2 := by
        have h0 := torus2Coal_multi_merger_le L hν hγ hpos_t π
        dsimp only at h0
        simpa only [C3, p2, R2, mul_assoc] using h0
      calc
        _ ≤ ((π.parts.card).choose 2 : ℝ) * p2 (Δ' + s) +
              (π.parts.card : ℝ) * (C3 * (p2 (Δ' + s)) ^ 2) :=
          add_le_add hsingle (mul_le_mul_of_nonneg_left hmulti (Nat.cast_nonneg _))
        _ = ((π.parts.card).choose 2 : ℝ) * p2 (Δ' + s) +
              (π.parts.card : ℝ) * C3 * (p2 (Δ' + s)) ^ 2 := by ring
    have hlower_Δ' :
        ((π.parts.card).choose 2 : ℝ) * (p2 Δ' - C2 * (p2 Δ') ^ 2) ≤
          ∑ σ : Finpartition (univ : Finset α),
            ((π.parts.card : ℝ) - (σ.parts.card : ℝ)) * fiberPartProb L hν hγ π σ Δ' := by
      have hsub : ∑ σ ∈ merges π,
            ((π.parts.card : ℝ) - (σ.parts.card : ℝ)) * fiberPartProb L hν hγ π σ Δ' ≤
          ∑ σ : Finpartition (univ : Finset α),
            ((π.parts.card : ℝ) - (σ.parts.card : ℝ)) * fiberPartProb L hν hγ π σ Δ' := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun σ _ _ => ?_
        by_cases hle : π ≤ σ
        · have hcard_le : (σ.parts.card : ℝ) ≤ (π.parts.card : ℝ) := by
            exact_mod_cast finpartition_card_parts_le_of_le hle
          exact mul_nonneg (sub_nonneg.2 hcard_le) (fiberPartProb_nonneg L hν hγ π σ hΔ')
        · rw [fiberPartProb_eq_zero_of_not_le L hν hγ hle Δ', mul_zero]
      refine le_trans ?_ hsub
      calc
        ((π.parts.card).choose 2 : ℝ) * (p2 Δ' - C2 * (p2 Δ') ^ 2)
            = ∑ _σ ∈ merges π, (p2 Δ' - C2 * (p2 Δ') ^ 2) := by
          rw [Finset.sum_const, card_merges, nsmul_eq_mul]
        _ ≤ ∑ σ ∈ merges π,
              ((π.parts.card : ℝ) - (σ.parts.card : ℝ)) * fiberPartProb L hν hγ π σ Δ' := by
          refine Finset.sum_le_sum fun σ hσ => ?_
          have hc := card_parts_of_mem_merges hσ
          have h1 : (π.parts.card : ℝ) - (σ.parts.card : ℝ) = 1 := by
            have : (σ.parts.card : ℝ) + 1 = (π.parts.card : ℝ) := by exact_mod_cast hc
            linarith
          rw [h1, one_mul]
          exact (torus2Coal_single_merger_bounds L hν hγ hΔ' π hσ).1
    calc
      ∑ x : SpatialConfig α L, μ x *
          (1 - ∑ g : x.1.parts → FiniteTorus 2 L, R.semigroup s x ⟨x.1, g⟩)
          ≤ ∑ x : SpatialConfig α L, μ x *
              ∑ y : SpatialConfig α L,
                ((x.1.parts.card : ℝ) - (y.1.parts.card : ℝ)) * R.semigroup s x y :=
        Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hstep_x x) (hμ_nn x)
      _ = (∑ σ : Finpartition (univ : Finset α),
              ((π.parts.card : ℝ) - (σ.parts.card : ℝ)) * fiberPartProb L hν hγ π σ (Δ' + s)) -
          (∑ σ : Finpartition (univ : Finset α),
              ((π.parts.card : ℝ) - (σ.parts.card : ℝ)) * fiberPartProb L hν hγ π σ Δ') := hdrop
      _ ≤ ((π.parts.card).choose 2 : ℝ) * (p2 (Δ' + s) - p2 Δ') +
            ((π.parts.card).choose 2 : ℝ) * C2 * (p2 Δ') ^ 2 +
            (π.parts.card : ℝ) * C3 * (p2 (Δ' + s)) ^ 2 := by linarith
  have hpart_diff :
      ∑ y : SpatialConfig α L, |μUnif y - tgt y| ≤
        2 * (((π.parts.card).choose 2 : ℝ) * (|p2 Δ' - δ| + C2 * (p2 Δ') ^ 2) +
          C3 * (p2 Δ') ^ 2 + Ck * δ ^ 2) := by
    have hl1_eq : ∑ y : SpatialConfig α L, |μUnif y - tgt y| =
        ∑ σ : Finpartition (univ : Finset α),
          |fiberPartProb L hν hγ π σ Δ' - K.semigroup δ π σ| := by
      rw [Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun σ _ => ?_
      have hterm (g : σ.parts → FiniteTorus 2 L) :
          |μUnif ⟨σ, g⟩ - tgt ⟨σ, g⟩| =
            (((L : ℝ) ^ 2)⁻¹ ^ σ.parts.card) *
              |fiberPartProb L hν hγ π σ Δ' - K.semigroup δ π σ| := by
        have h1 : μUnif ⟨σ, g⟩ =
            fiberPartProb L hν hγ π σ Δ' * (((L : ℝ) ^ 2)⁻¹ ^ σ.parts.card) := by
          dsimp [μUnif]
          rw [Finset.sum_eq_single σ]
          · rw [fiberUnif, ite_eq_left rfl]
          · intro τ _ hτ; rw [fiberUnif, ite_eq_right hτ.symm, mul_zero]
          · intro h; exact (h (Finset.mem_univ σ)).elim
        have h2 : tgt ⟨σ, g⟩ = K.semigroup δ π σ * (((L : ℝ) ^ 2)⁻¹ ^ σ.parts.card) := by
          dsimp [tgt]
          rw [Finset.sum_eq_single σ]
          · rw [fiberUnif, ite_eq_left rfl]
          · intro τ _ hτ; rw [fiberUnif, ite_eq_right hτ.symm, mul_zero]
          · intro h; exact (h (Finset.mem_univ σ)).elim
        have hfac_nn : 0 ≤ (((L : ℝ) ^ 2)⁻¹ ^ σ.parts.card) := by positivity
        rw [h1, h2, ← sub_mul, abs_mul, abs_of_nonneg hfac_nn, mul_comm]
      have hLpos : (0 : ℝ) < (L : ℝ) ^ 2 := by
        have : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
        positivity
      have hcardT : Fintype.card (FiniteTorus 2 L) = L ^ 2 := by simp [FiniteTorus, ZMod.card]
      simp_rw [hterm]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_coe, hcardT,
        nsmul_eq_mul, Nat.cast_pow, Nat.cast_pow, ← mul_assoc, ← mul_pow,
        mul_inv_cancel₀ hLpos.ne', one_pow, one_mul]
    rw [hl1_eq]
    have hdiag_le :
        |fiberPartProb L hν hγ π π Δ' - K.semigroup δ π π| ≤
          ∑ σ ∈ Finset.univ.erase π, |fiberPartProb L hν hγ π σ Δ' - K.semigroup δ π σ| := by
      have hsum1 := fiberPartProb_sum L hν hγ π Δ'
      have hsum2 := K.semigroup_row_sum δ π
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ π)] at hsum1 hsum2
      have hdiff : fiberPartProb L hν hγ π π Δ' - K.semigroup δ π π =
          -(∑ σ ∈ Finset.univ.erase π, (fiberPartProb L hν hγ π σ Δ' - K.semigroup δ π σ)) := by
        rw [Finset.sum_sub_distrib]
        linarith
      rw [hdiff, abs_neg]
      exact Finset.abs_sum_le_sum_abs _ _
    have hsplit := Finset.add_sum_erase Finset.univ
      (fun σ : Finpartition (univ : Finset α) =>
        |fiberPartProb L hν hγ π σ Δ' - K.semigroup δ π σ|) (Finset.mem_univ π)
    have hoff_bound :
        ∑ σ ∈ Finset.univ.erase π, |fiberPartProb L hν hγ π σ Δ' - K.semigroup δ π σ| ≤
          ((π.parts.card).choose 2 : ℝ) * (|p2 Δ' - δ| + C2 * (p2 Δ') ^ 2) +
            C3 * (p2 Δ') ^ 2 + Ck * δ ^ 2 := by
      have hterm_le (σ : Finpartition (univ : Finset α)) (hσ : σ ∈ Finset.univ.erase π) :
          |fiberPartProb L hν hγ π σ Δ' - K.semigroup δ π σ| ≤
            (if σ ∈ merges π then |p2 Δ' - δ| + C2 * (p2 Δ') ^ 2
             else if σ.parts.card + 2 ≤ π.parts.card then fiberPartProb L hν hγ π σ Δ'
             else 0) +
            ((∑ τ : Finpartition (univ : Finset α), |(K.Q ^ 2) π τ|) / 2) * δ ^ 2 := by
        have hne : π ≠ σ := (Finset.mem_erase.1 hσ).1.symm
        have htay := kingman_entry_taylor_le δ hδ π σ
        rw [ite_eq_right hne, zero_add] at htay
        have hQval : K.Q π σ = if σ ∈ merges π then 1 else 0 := by
          dsimp [K]
          rw [partitionChain_Q, partitionQ, ite_eq_right hne.symm, sub_zero]
        rw [hQval] at htay
        by_cases hm : σ ∈ merges π
        · rw [ite_eq_left hm, mul_one] at htay
          rw [ite_eq_left hm]
          have hbd := torus2Coal_single_merger_bounds L hν hγ hΔ' π hm
          dsimp only at hbd
          have hfp_p2 : |fiberPartProb L hν hγ π σ Δ' - p2 Δ'| ≤ C2 * (p2 Δ') ^ 2 := by
            rw [abs_le]
            constructor <;> linarith [hbd.1, hbd.2, mul_nonneg (show 0 ≤ C2 by positivity)
              (sq_nonneg (p2 Δ'))]
          calc
            |fiberPartProb L hν hγ π σ Δ' - K.semigroup δ π σ|
                ≤ |fiberPartProb L hν hγ π σ Δ' - δ| + |δ - K.semigroup δ π σ| :=
              abs_sub_le _ _ _
            _ ≤ (|fiberPartProb L hν hγ π σ Δ' - p2 Δ'| + |p2 Δ' - δ|) +
                  |K.semigroup δ π σ - δ| := by
              rw [abs_sub_comm δ (K.semigroup δ π σ)]
              exact add_le_add (abs_sub_le _ _ _) le_rfl
            _ ≤ |p2 Δ' - δ| + C2 * (p2 Δ') ^ 2 +
                  ((∑ τ, |(K.Q ^ 2) π τ|) / 2) * δ ^ 2 := by linarith
        · rw [ite_eq_right hm, mul_zero, sub_zero] at htay
          rw [ite_eq_right hm]
          by_cases hc2 : σ.parts.card + 2 ≤ π.parts.card
          · rw [ite_eq_left hc2]
            calc
              |fiberPartProb L hν hγ π σ Δ' - K.semigroup δ π σ|
                  ≤ |fiberPartProb L hν hγ π σ Δ'| + |K.semigroup δ π σ| :=
                abs_sub _ _
              _ = fiberPartProb L hν hγ π σ Δ' + |K.semigroup δ π σ| := by
                rw [abs_of_nonneg (fiberPartProb_nonneg L hν hγ π σ hΔ')]
              _ ≤ fiberPartProb L hν hγ π σ Δ' +
                    ((∑ τ, |(K.Q ^ 2) π τ|) / 2) * δ ^ 2 := add_le_add le_rfl htay
          · rw [ite_eq_right hc2, zero_add]
            have h0 : fiberPartProb L hν hγ π σ Δ' = 0 := by
              by_cases hle : π ≤ σ
              · have hlt := finpartition_card_parts_lt_of_lt (lt_of_le_of_ne hle hne)
                exact (hm (mem_merges_of_le_of_card_succ hle (by omega))).elim
              · exact fiberPartProb_eq_zero_of_not_le L hν hγ hle Δ'
            rw [h0, zero_sub, abs_neg]
            exact htay
      calc
        ∑ σ ∈ Finset.univ.erase π, |fiberPartProb L hν hγ π σ Δ' - K.semigroup δ π σ|
            ≤ ∑ σ ∈ Finset.univ.erase π,
                ((if σ ∈ merges π then |p2 Δ' - δ| + C2 * (p2 Δ') ^ 2
                  else if σ.parts.card + 2 ≤ π.parts.card then fiberPartProb L hν hγ π σ Δ'
                  else 0) +
                ((∑ τ, |(K.Q ^ 2) π τ|) / 2) * δ ^ 2) :=
          Finset.sum_le_sum hterm_le
        _ = (∑ σ ∈ Finset.univ.erase π,
              if σ ∈ merges π then |p2 Δ' - δ| + C2 * (p2 Δ') ^ 2
              else if σ.parts.card + 2 ≤ π.parts.card then fiberPartProb L hν hγ π σ Δ'
              else 0) +
            (∑ _σ ∈ Finset.univ.erase π, ((∑ τ, |(K.Q ^ 2) π τ|) / 2) * δ ^ 2) :=
          Finset.sum_add_distrib
        _ ≤ (((π.parts.card).choose 2 : ℝ) * (|p2 Δ' - δ| + C2 * (p2 Δ') ^ 2) +
              C3 * (p2 Δ') ^ 2) + Ck * δ ^ 2 := by
          refine add_le_add ?_ ?_
          · have hsplit_err :
                ∑ σ ∈ Finset.univ.erase π,
                    (if σ ∈ merges π then |p2 Δ' - δ| + C2 * (p2 Δ') ^ 2
                     else if σ.parts.card + 2 ≤ π.parts.card then fiberPartProb L hν hγ π σ Δ'
                     else 0) ≤
                  (∑ _σ ∈ merges π, (|p2 Δ' - δ| + C2 * (p2 Δ') ^ 2)) +
                    ∑ σ with σ.parts.card + 2 ≤ π.parts.card, fiberPartProb L hν hγ π σ Δ' := by
              have hdisj : Disjoint (merges π)
                  (Finset.univ.filter fun σ : Finpartition (univ : Finset α) =>
                    σ.parts.card + 2 ≤ π.parts.card) := by
                rw [Finset.disjoint_left]
                intro σ h1 h2
                have hc1 := card_parts_of_mem_merges h1
                have hc2 := (Finset.mem_filter.1 h2).2
                omega
              have hle_univ :
                  ∑ σ ∈ Finset.univ.erase π,
                      (if σ ∈ merges π then |p2 Δ' - δ| + C2 * (p2 Δ') ^ 2
                       else if σ.parts.card + 2 ≤ π.parts.card then fiberPartProb L hν hγ π σ Δ'
                       else 0) ≤
                    ∑ σ : Finpartition (univ : Finset α),
                      (if σ ∈ merges π then |p2 Δ' - δ| + C2 * (p2 Δ') ^ 2
                       else if σ.parts.card + 2 ≤ π.parts.card then fiberPartProb L hν hγ π σ Δ'
                       else 0) :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun σ _ _ => by
                  split_ifs
                  · exact add_nonneg (abs_nonneg _) (mul_nonneg (by positivity) (sq_nonneg _))
                  · exact fiberPartProb_nonneg L hν hγ π σ hΔ'
                  · exact le_rfl
              refine hle_univ.trans (le_of_eq ?_)
              have hsupp :
                  ∑ σ ∈ merges π ∪ Finset.univ.filter (fun σ : Finpartition (univ : Finset α) =>
                      σ.parts.card + 2 ≤ π.parts.card),
                    (if σ ∈ merges π then |p2 Δ' - δ| + C2 * (p2 Δ') ^ 2
                     else if σ.parts.card + 2 ≤ π.parts.card then fiberPartProb L hν hγ π σ Δ'
                     else 0) =
                  ∑ σ : Finpartition (univ : Finset α),
                    (if σ ∈ merges π then |p2 Δ' - δ| + C2 * (p2 Δ') ^ 2
                     else if σ.parts.card + 2 ≤ π.parts.card then fiberPartProb L hν hγ π σ Δ'
                     else 0) := by
                refine Finset.sum_subset (Finset.subset_univ _) fun σ _ hnot => ?_
                have h1 : σ ∉ merges π := fun h => hnot (Finset.mem_union_left _ h)
                have h2 : ¬ (σ.parts.card + 2 ≤ π.parts.card) := fun h =>
                  hnot (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩))
                rw [ite_eq_right h1, ite_eq_right h2]
              rw [← hsupp, Finset.sum_union hdisj]
              congr 1
              · exact Finset.sum_congr rfl fun σ hσ => ite_eq_left hσ
              · refine Finset.sum_congr rfl fun σ hσ => ?_
                have hnm : σ ∉ merges π := Finset.disjoint_right.1 hdisj hσ
                rw [ite_eq_right hnm, ite_eq_left (Finset.mem_filter.1 hσ).2]
            refine hsplit_err.trans ?_
            rw [Finset.sum_const, card_merges, nsmul_eq_mul]
            have hmulti :
                ∑ σ with σ.parts.card + 2 ≤ π.parts.card, fiberPartProb L hν hγ π σ Δ' ≤
                  C3 * (p2 Δ') ^ 2 := by
              have h0 := torus2Coal_multi_merger_le L hν hγ hΔ' π
              dsimp only at h0
              simpa only [C3, p2, R2, mul_assoc] using h0
            exact add_le_add le_rfl hmulti
          · rw [← Finset.sum_mul]
            refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg δ)
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ =>
              div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by norm_num)
        _ = ((π.parts.card).choose 2 : ℝ) * (|p2 Δ' - δ| + C2 * (p2 Δ') ^ 2) +
              C3 * (p2 Δ') ^ 2 + Ck * δ ^ 2 := by ring
    linarith
  have hfinal :
      ∑ y : SpatialConfig α L,
        |∑ x : SpatialConfig α L, fiberUnif L π x * R.semigroup (Δ' + s) x y - tgt y| ≤
      ∑ y : SpatialConfig α L, |∑ x : SpatialConfig α L, μ x * R.semigroup s x y - μUnif y| +
        ∑ y : SpatialConfig α L, |μUnif y - tgt y| := by
    simp_rw [hμ_ev]
    exact htri_tot
  linarith

end SpatialL1AndSkorokhod

section SpatialSkorokhod

variable {α : Type*} [Fintype α] [DecidableEq α]

private theorem torus2PairChain_cdf_mono (L : ℕ) [NeZero L] {ν γ : ℝ} (hν : 0 ≤ ν) (hγ : 0 ≤ γ)
    {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    ((L : ℝ) ^ 2)⁻¹ * ∑ z : FiniteTorus 2 L,
        (torus2PairChain L ν γ hν hγ).semigroup u (some z) none ≤
      ((L : ℝ) ^ 2)⁻¹ * ∑ z : FiniteTorus 2 L,
        (torus2PairChain L ν γ hν hγ).semigroup v (some z) none := by
  let R2 := torus2PairChain L ν γ hν hγ
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ => ?_) (by positivity)
  have hvu : 0 ≤ v - u := sub_nonneg.2 huv
  have hadd : R2.semigroup v (some z) none =
      ∑ w, R2.semigroup u (some z) w * R2.semigroup (v - u) w none := by
    have := R2.semigroup_add u (v - u)
    rw [add_sub_cancel] at this
    rw [this, Matrix.mul_apply]
  rw [hadd]
  calc
    R2.semigroup u (some z) none
        = R2.semigroup u (some z) none * R2.semigroup (v - u) none none := by
      rw [torus2PairChain_semigroup_none L hν hγ (v - u), mul_one]
    _ ≤ ∑ w, R2.semigroup u (some z) w * R2.semigroup (v - u) w none :=
      Finset.single_le_sum
        (f := fun w => R2.semigroup u (some z) w * R2.semigroup (v - u) w none)
        (fun w _ => mul_nonneg (R2.semigroup_nonneg hu _ _) (R2.semigroup_nonneg hvu _ _))
        (Finset.mem_univ none)

private theorem torus2PairChain_cdf_tendsto_of_ratio
    (L : ℕ → ℕ) [∀ n, NeZero (L n)] (ν γ : ℕ → ℝ)
    (hL : Tendsto (fun n => (L n : ℝ)) atTop atTop)
    (hν : ∀ n, 0 < ν n) (hγ : ∀ n, 0 < γ n)
    {t : ℝ} (ht : 0 ≤ t) (u : ℕ → ℝ)
    (hu_nn : ∀ᶠ n in atTop, 0 ≤ u n)
    (hu_lim : Tendsto (fun n => u n /
      ((L n : ℝ) ^ 2 / γ n + (L n : ℝ) ^ 2 * Real.log (L n : ℝ) / (Real.pi * ν n)))
      atTop (𝓝 t)) :
    Tendsto (fun n => ((L n : ℝ) ^ 2)⁻¹ * ∑ z : FiniteTorus 2 (L n),
        (torus2PairChain (L n) (ν n) (γ n) (hν n).le (hγ n).le).semigroup
          (u n) (some z) none)
      atTop (𝓝 (1 - Real.exp (-t))) := by
  let h (n : ℕ) : ℝ :=
    (L n : ℝ) ^ 2 / γ n + (L n : ℝ) ^ 2 * Real.log (L n : ℝ) / (Real.pi * ν n)
  let p (n : ℕ) (r : ℝ) : ℝ :=
    ((L n : ℝ) ^ 2)⁻¹ * ∑ z : FiniteTorus 2 (L n),
      (torus2PairChain (L n) (ν n) (γ n) (hν n).le (hγ n).le).semigroup r (some z) none
  have hh_pos : ∀ᶠ n in atTop, 0 < h n := by
    filter_upwards [hL.eventually_gt_atTop 2] with n hn
    have hLpos : (0 : ℝ) < (L n : ℝ) := by linarith
    have hlog : 0 < Real.log (L n : ℝ) := Real.log_pos (by linarith)
    dsimp [h]
    have h1 : 0 < (L n : ℝ) ^ 2 / γ n := div_pos (sq_pos_of_pos hLpos) (hγ n)
    have h2 : 0 < (L n : ℝ) ^ 2 * Real.log (L n : ℝ) / (Real.pi * ν n) :=
      div_pos (mul_pos (sq_pos_of_pos hLpos) hlog) (mul_pos Real.pi_pos (hν n))
    linarith
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hcont : ContinuousAt (fun r : ℝ => 1 - Real.exp (-r)) t :=
    (continuous_const.sub (Real.continuous_exp.comp continuous_neg)).continuousAt
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.1 hcont (ε / 2) (half_pos hε)
  let tHi : ℝ := t + δ / 2
  let tLo : ℝ := max 0 (t - δ / 2)
  have htHi_nn : 0 ≤ tHi := by dsimp [tHi]; linarith
  have htLo_nn : 0 ≤ tLo := le_max_left _ _
  have hlim_hi := torus2PairChain_uniform_cdf_tendsto L ν γ hL hν hγ htHi_nn
  have hlim_lo := torus2PairChain_uniform_cdf_tendsto L ν γ hL hν hγ htLo_nn
  have hhi_close : |(1 - Real.exp (-tHi)) - (1 - Real.exp (-t))| < ε / 2 := by
    have hd : dist tHi t < δ := by
      rw [Real.dist_eq]
      have : tHi - t = δ / 2 := by dsimp [tHi]; ring
      rw [this, abs_of_pos (half_pos hδ_pos)]
      linarith
    have h1 := hδ hd
    rwa [Real.dist_eq] at h1
  have hlo_close : |(1 - Real.exp (-tLo)) - (1 - Real.exp (-t))| < ε / 2 := by
    have hd : dist tLo t < δ := by
      rw [Real.dist_eq, abs_lt]
      dsimp [tLo]
      have hle_t : max 0 (t - δ / 2) ≤ t := max_le ht (by linarith)
      have hge_t : t - δ / 2 ≤ max 0 (t - δ / 2) := le_max_right _ _
      constructor <;> linarith
    have h1 := hδ hd
    rwa [Real.dist_eq] at h1
  have hev_hi : ∀ᶠ n in atTop, p n (tHi * h n) < (1 - Real.exp (-t)) + ε := by
    have hlt : 1 - Real.exp (-tHi) < (1 - Real.exp (-t)) + ε := by
      linarith [(abs_lt.1 hhi_close).2]
    filter_upwards [(tendsto_order.1 hlim_hi).2 _ hlt] with n hn
    exact hn
  have hev_lo : ∀ᶠ n in atTop, (1 - Real.exp (-t)) - ε < p n (tLo * h n) := by
    have hgt : (1 - Real.exp (-t)) - ε < 1 - Real.exp (-tLo) := by
      linarith [(abs_lt.1 hlo_close).1]
    filter_upwards [(tendsto_order.1 hlim_lo).1 _ hgt] with n hn
    exact hn
  have hev_ratio : ∀ᶠ n in atTop, u n / h n < tHi ∧ (t - δ / 2 < u n / h n) := by
    have h1 : t < tHi := by dsimp [tHi]; linarith
    have h2 : t - δ / 2 < t := by linarith
    exact ((tendsto_order.1 hu_lim).2 tHi h1).and ((tendsto_order.1 hu_lim).1 (t - δ / 2) h2)
  have hall : ∀ᶠ n in atTop, dist (p n (u n)) (1 - Real.exp (-t)) < ε := by
    filter_upwards [hh_pos, hu_nn, hev_ratio, hev_hi, hev_lo] with n hhn hun hrat hhi hlo
    rw [Real.dist_eq, abs_lt]
    have hle_hi : u n ≤ tHi * h n := (div_lt_iff₀ hhn).1 hrat.1 |>.le
    have hle_lo : tLo * h n ≤ u n := by
      by_cases h0 : t - δ / 2 ≤ 0
      · have : tLo = 0 := max_eq_left h0
        rw [this, zero_mul]; exact hun
      · have : tLo = t - δ / 2 := max_eq_right (le_of_not_ge h0)
        rw [this]
        exact ((lt_div_iff₀ hhn).1 hrat.2).le
    have hmono1 : p n (u n) ≤ p n (tHi * h n) :=
      torus2PairChain_cdf_mono (L n) (hν n).le (hγ n).le hun hle_hi
    have hmono2 : p n (tLo * h n) ≤ p n (u n) :=
      torus2PairChain_cdf_mono (L n) (hν n).le (hγ n).le (mul_nonneg htLo_nn hhn.le) hle_lo
    constructor <;> linarith
  exact eventually_atTop.1 hall

private theorem torus2_burnin_ratio_tendsto_zero
    (L : ℕ → ℕ) [∀ n, NeZero (L n)] (ν γ : ℕ → ℝ)
    (hL : Tendsto (fun n => (L n : ℝ)) atTop atTop)
    (hν : ∀ n, 0 < ν n) (hγ : ∀ n, 0 < γ n) :
    Tendsto (fun n =>
      ((L n : ℝ) ^ 2 * Real.sqrt (Real.log (L n : ℝ)) / ν n) /
      ((L n : ℝ) ^ 2 / γ n + (L n : ℝ) ^ 2 * Real.log (L n : ℝ) / (Real.pi * ν n)))
      atTop (𝓝 0) := by
  have hsqrt_top : Tendsto (fun n => Real.sqrt (Real.log (L n : ℝ))) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp hL)
  have hpi_div : Tendsto (fun n => Real.pi / Real.sqrt (Real.log (L n : ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hsqrt_top
  refine squeeze_zero' ?_ ?_ hpi_div
  · filter_upwards [hL.eventually_gt_atTop 2] with n hn
    have hLpos : (0 : ℝ) < (L n : ℝ) := by linarith
    have hlog : 0 < Real.log (L n : ℝ) := Real.log_pos (by linarith)
    have hνn : 0 < ν n := hν n
    have hγn : 0 < γ n := hγ n
    have hpi : 0 < Real.pi := Real.pi_pos
    positivity
  · filter_upwards [hL.eventually_gt_atTop 2] with n hn
    have hLpos : (0 : ℝ) < (L n : ℝ) := by linarith
    have hlog : 0 < Real.log (L n : ℝ) := Real.log_pos (by linarith)
    have hsqrt_pos : 0 < Real.sqrt (Real.log (L n : ℝ)) := Real.sqrt_pos.2 hlog
    have hνn : 0 < ν n := hν n
    have hdenom_le : (L n : ℝ) ^ 2 * Real.log (L n : ℝ) / (Real.pi * ν n) ≤
        (L n : ℝ) ^ 2 / γ n + (L n : ℝ) ^ 2 * Real.log (L n : ℝ) / (Real.pi * ν n) :=
      le_add_of_nonneg_left (div_nonneg (sq_nonneg _) (hγ n).le)
    have hdenom_pos : 0 < (L n : ℝ) ^ 2 * Real.log (L n : ℝ) / (Real.pi * ν n) :=
      div_pos (mul_pos (sq_pos_of_pos hLpos) hlog) (mul_pos Real.pi_pos (hν n))
    have hnum_nn : 0 ≤ (L n : ℝ) ^ 2 * Real.sqrt (Real.log (L n : ℝ)) / ν n := by positivity
    calc
      ((L n : ℝ) ^ 2 * Real.sqrt (Real.log (L n : ℝ)) / ν n) /
          ((L n : ℝ) ^ 2 / γ n + (L n : ℝ) ^ 2 * Real.log (L n : ℝ) / (Real.pi * ν n))
          ≤ ((L n : ℝ) ^ 2 * Real.sqrt (Real.log (L n : ℝ)) / ν n) /
            ((L n : ℝ) ^ 2 * Real.log (L n : ℝ) / (Real.pi * ν n)) :=
        div_le_div_of_nonneg_left hnum_nn hdenom_pos hdenom_le
      _ = Real.pi / Real.sqrt (Real.log (L n : ℝ)) := by
        field_simp [hLpos.ne', hνn.ne', hsqrt_pos.ne', Real.pi_pos.ne']
        rw [Real.sq_sqrt hlog.le]

private theorem torus2Coal_l1_telescope {L : ℕ} [NeZero L] {ν γ δt δ : ℝ}
    (hν : 0 ≤ ν) (hγ : 0 ≤ γ) (hδt : 0 ≤ δt) (hδ : 0 ≤ δ)
    (E : ℝ)
    (hstep : ∀ π : Finpartition (univ : Finset α),
      ∑ y : SpatialConfig α L,
        |∑ x : SpatialConfig α L, fiberUnif L π x *
            (torus2CoalChain α L ν γ hν hγ).semigroup δt x y -
          ∑ σ : Finpartition (univ : Finset α),
            (partitionChain α).semigroup δ π σ * fiberUnif L σ y| ≤ E)
    (m : ℕ) (π : Finpartition (univ : Finset α)) :
    ∑ y : SpatialConfig α L,
        |∑ x : SpatialConfig α L, fiberUnif L π x *
            (torus2CoalChain α L ν γ hν hγ).semigroup ((m : ℝ) * δt) x y -
          ∑ σ : Finpartition (univ : Finset α),
            (partitionChain α).semigroup ((m : ℝ) * δ) π σ * fiberUnif L σ y| ≤
      (m : ℝ) * E := by
  let R := torus2CoalChain α L ν γ hν hγ
  let K := partitionChain α
  induction m with
  | zero =>
    simp only [Nat.cast_zero, zero_mul]
    change ∑ y : SpatialConfig α L,
        |∑ x : SpatialConfig α L, fiberUnif L π x * R.semigroup 0 x y -
          ∑ σ : Finpartition (univ : Finset α), K.semigroup 0 π σ * fiberUnif L σ y| ≤ 0
    rw [R.semigroup_zero, K.semigroup_zero]
    refine le_of_eq (Finset.sum_eq_zero fun y _ => ?_)
    have h1 : ∑ x : SpatialConfig α L, fiberUnif L π x * (1 : Matrix _ _ ℝ) x y =
        fiberUnif L π y := by
      simp [Matrix.one_apply]
    have h2 : ∑ σ : Finpartition (univ : Finset α),
        (1 : Matrix _ _ ℝ) π σ * fiberUnif L σ y = fiberUnif L π y := by
      simp [Matrix.one_apply]
    rw [h1, h2, sub_self, abs_zero]
  | succ m ih =>
    have hsm : ((m + 1 : ℕ) : ℝ) * δt = (m : ℝ) * δt + δt := by push_cast; ring
    have hsk : ((m + 1 : ℕ) : ℝ) * δ = (m : ℝ) * δ + δ := by push_cast; ring
    rw [hsm, hsk]
    let u1 : SpatialConfig α L → ℝ := fun x =>
      ∑ x0 : SpatialConfig α L, fiberUnif L π x0 * R.semigroup ((m : ℝ) * δt) x0 x
    let v1 : SpatialConfig α L → ℝ := fun x =>
      ∑ τ : Finpartition (univ : Finset α), K.semigroup ((m : ℝ) * δ) π τ * fiberUnif L τ x
    let mid : SpatialConfig α L → ℝ := fun y => ∑ x : SpatialConfig α L, v1 x * R.semigroup δt x y
    have hlhs (y : SpatialConfig α L) :
        ∑ x : SpatialConfig α L, fiberUnif L π x * R.semigroup ((m : ℝ) * δt + δt) x y =
          ∑ x : SpatialConfig α L, u1 x * R.semigroup δt x y := by
      simp_rw [R.semigroup_add, Matrix.mul_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      dsimp [u1]; rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun x0 _ => by ring
    have hrhs (y : SpatialConfig α L) :
        ∑ σ : Finpartition (univ : Finset α), K.semigroup ((m : ℝ) * δ + δ) π σ * fiberUnif L σ y =
          ∑ τ : Finpartition (univ : Finset α), K.semigroup ((m : ℝ) * δ) π τ *
            ∑ σ : Finpartition (univ : Finset α), K.semigroup δ τ σ * fiberUnif L σ y := by
      simp_rw [K.semigroup_add, Matrix.mul_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun σ _ => by ring
    have hmid (y : SpatialConfig α L) :
        mid y = ∑ τ : Finpartition (univ : Finset α), K.semigroup ((m : ℝ) * δ) π τ *
          ∑ x : SpatialConfig α L, fiberUnif L τ x * R.semigroup δt x y := by
      dsimp [mid, v1]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by ring
    have hpart1 :
        ∑ y : SpatialConfig α L, |∑ x : SpatialConfig α L, u1 x * R.semigroup δt x y - mid y| ≤
          (m : ℝ) * E :=
      (stochastic_l1_contraction (R.semigroup δt) (R.semigroup_nonneg hδt)
        (R.semigroup_row_sum δt) u1 v1).trans ih
    have hpart2 :
        ∑ y : SpatialConfig α L,
            |mid y - ∑ σ : Finpartition (univ : Finset α),
              K.semigroup ((m : ℝ) * δ + δ) π σ * fiberUnif L σ y| ≤ E := by
      have hle_y (y : SpatialConfig α L) :
          |mid y - ∑ σ : Finpartition (univ : Finset α),
              K.semigroup ((m : ℝ) * δ + δ) π σ * fiberUnif L σ y| ≤
            ∑ τ : Finpartition (univ : Finset α), K.semigroup ((m : ℝ) * δ) π τ *
              |∑ x : SpatialConfig α L, fiberUnif L τ x * R.semigroup δt x y -
                ∑ σ : Finpartition (univ : Finset α), K.semigroup δ τ σ * fiberUnif L σ y| := by
        rw [hmid y, hrhs y, ← Finset.sum_sub_distrib]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
        refine Finset.sum_congr rfl fun τ _ => ?_
        rw [← mul_sub, abs_mul,
          abs_of_nonneg (K.semigroup_nonneg (mul_nonneg (Nat.cast_nonneg m) hδ) π τ)]
      calc
        _ ≤ ∑ y : SpatialConfig α L, ∑ τ : Finpartition (univ : Finset α),
              K.semigroup ((m : ℝ) * δ) π τ *
                |∑ x : SpatialConfig α L, fiberUnif L τ x * R.semigroup δt x y -
                  ∑ σ : Finpartition (univ : Finset α), K.semigroup δ τ σ * fiberUnif L σ y| :=
          Finset.sum_le_sum fun y _ => hle_y y
        _ = ∑ τ : Finpartition (univ : Finset α), K.semigroup ((m : ℝ) * δ) π τ *
              ∑ y : SpatialConfig α L,
                |∑ x : SpatialConfig α L, fiberUnif L τ x * R.semigroup δt x y -
                  ∑ σ : Finpartition (univ : Finset α), K.semigroup δ τ σ * fiberUnif L σ y| := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun τ _ => (Finset.mul_sum _ _ _).symm
        _ ≤ ∑ τ : Finpartition (univ : Finset α), K.semigroup ((m : ℝ) * δ) π τ * E :=
          Finset.sum_le_sum fun τ _ => mul_le_mul_of_nonneg_left (hstep τ)
            (K.semigroup_nonneg (mul_nonneg (Nat.cast_nonneg m) hδ) π τ)
        _ = E := by rw [← Finset.sum_mul, K.semigroup_row_sum, one_mul]
    have htri :
        ∑ y : SpatialConfig α L,
            |∑ x : SpatialConfig α L, fiberUnif L π x * R.semigroup ((m : ℝ) * δt + δt) x y -
              ∑ σ : Finpartition (univ : Finset α),
                K.semigroup ((m : ℝ) * δ + δ) π σ * fiberUnif L σ y| ≤
          ∑ y : SpatialConfig α L, |∑ x : SpatialConfig α L, u1 x * R.semigroup δt x y - mid y| +
          ∑ y : SpatialConfig α L,
            |mid y - ∑ σ : Finpartition (univ : Finset α),
              K.semigroup ((m : ℝ) * δ + δ) π σ * fiberUnif L σ y| := by
      simp_rw [hlhs]
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun y _ => abs_sub_le _ _ _
    have hcast : ((m + 1 : ℕ) : ℝ) * E = (m : ℝ) * E + E := by push_cast; ring
    linarith

/-- Source: berestycki2009, sec. 5.4, Thm. 5.8, pp. 143–144. -/
theorem torus2Coal_l1_tendsto_kingman_of_ratio
    (L : ℕ → ℕ) [∀ n, NeZero (L n)] (ν γ : ℕ → ℝ)
    (hL : Tendsto (fun n => (L n : ℝ)) atTop atTop)
    (hν : ∀ n, 0 < ν n) (hγ : ∀ n, 0 < γ n)
    {t : ℝ} (ht : 0 ≤ t) (u : ℕ → ℝ)
    (hu_nn : ∀ᶠ n in atTop, 0 ≤ u n)
    (hu_lim : Tendsto (fun n => u n /
      ((L n : ℝ) ^ 2 / γ n + (L n : ℝ) ^ 2 * Real.log (L n : ℝ) / (Real.pi * ν n)))
      atTop (𝓝 t))
    (π : Finpartition (univ : Finset α)) :
    Tendsto (fun n =>
      ∑ y : SpatialConfig α (L n),
        |∑ x : SpatialConfig α (L n), fiberUnif (L n) π x *
            (torus2CoalChain α (L n) (ν n) (γ n) (hν n).le (hγ n).le).semigroup (u n) x y -
          ∑ σ : Finpartition (univ : Finset α),
            (partitionChain α).semigroup t π σ * fiberUnif (L n) σ y|)
      atTop (𝓝 0) := by
  let h (n : ℕ) : ℝ :=
    (L n : ℝ) ^ 2 / γ n + (L n : ℝ) ^ 2 * Real.log (L n : ℝ) / (Real.pi * ν n)
  let s (n : ℕ) : ℝ := (L n : ℝ) ^ 2 * Real.sqrt (Real.log (L n : ℝ)) / ν n
  let R (n : ℕ) := torus2CoalChain α (L n) (ν n) (γ n) (hν n).le (hγ n).le
  let R2 (n : ℕ) := torus2PairChain (L n) (ν n) (γ n) (hν n).le (hγ n).le
  let p2 (n : ℕ) (r : ℝ) : ℝ :=
    ((L n : ℝ) ^ 2)⁻¹ * ∑ z : FiniteTorus 2 (L n), (R2 n).semigroup r (some z) none
  let K := partitionChain α
  by_cases ht0 : t = 0
  · subst ht0
    have hp2_0 : Tendsto (fun n => p2 n (u n)) atTop (𝓝 0) := by
      have h0 := torus2PairChain_cdf_tendsto_of_ratio L ν γ hL hν hγ le_rfl u hu_nn hu_lim
      simpa [p2, R2] using h0
    have hupper (n : ℕ) (hun : 0 ≤ u n) :
        ∑ y : SpatialConfig α (L n),
            |∑ x : SpatialConfig α (L n), fiberUnif (L n) π x * (R n).semigroup (u n) x y -
              ∑ σ : Finpartition (univ : Finset α), K.semigroup 0 π σ * fiberUnif (L n) σ y| ≤
          2 * (((π.parts.card).choose 2 : ℝ) * p2 n (u n)) := by
      have hK0 (y : SpatialConfig α (L n)) :
          ∑ σ : Finpartition (univ : Finset α), K.semigroup 0 π σ * fiberUnif (L n) σ y =
            fiberUnif (L n) π y := by
        simp [K.semigroup_zero, Matrix.one_apply]
      simp_rw [hK0]
      rw [Fintype.sum_sigma]
      have hsplit := Finset.add_sum_erase Finset.univ
        (fun σ : Finpartition (univ : Finset α) =>
          ∑ g : σ.parts → FiniteTorus 2 (L n),
            |∑ x : SpatialConfig α (L n), fiberUnif (L n) π x * (R n).semigroup (u n) x ⟨σ, g⟩ -
              fiberUnif (L n) π ⟨σ, g⟩|)
        (Finset.mem_univ π)
      rw [← hsplit]
      have hoff : ∑ σ ∈ Finset.univ.erase π, ∑ g : σ.parts → FiniteTorus 2 (L n),
            |∑ x : SpatialConfig α (L n), fiberUnif (L n) π x * (R n).semigroup (u n) x ⟨σ, g⟩ -
              fiberUnif (L n) π ⟨σ, g⟩| =
          ∑ σ with σ ≠ π, fiberPartProb (L n) (hν n).le (hγ n).le π σ (u n) := by
        have herase : Finset.univ.erase π = Finset.univ.filter (· ≠ π) := by ext σ; simp
        rw [herase]
        refine Finset.sum_congr rfl fun σ hσ => ?_
        have hne : σ ≠ π := (Finset.mem_filter.1 hσ).2
        have hterm (g : σ.parts → FiniteTorus 2 (L n)) :
            |∑ x : SpatialConfig α (L n), fiberUnif (L n) π x * (R n).semigroup (u n) x ⟨σ, g⟩ -
              fiberUnif (L n) π ⟨σ, g⟩| =
            ∑ x : SpatialConfig α (L n), fiberUnif (L n) π x * (R n).semigroup (u n) x ⟨σ, g⟩ := by
          rw [fiberUnif, ite_eq_right hne, sub_zero, abs_of_nonneg]
          exact Finset.sum_nonneg fun x _ =>
            mul_nonneg (by dsimp [fiberUnif]; split_ifs <;> positivity)
              ((R n).semigroup_nonneg hun _ _)
        simp_rw [hterm]
        rw [Finset.sum_comm, fiberPartProb_eq_uniform_sum (L n) (hν n).le (hγ n).le π σ (u n)]
        exact Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
      have hon : ∑ g : π.parts → FiniteTorus 2 (L n),
            |∑ x : SpatialConfig α (L n), fiberUnif (L n) π x * (R n).semigroup (u n) x ⟨π, g⟩ -
              fiberUnif (L n) π ⟨π, g⟩| ≤
          ∑ σ with σ ≠ π, fiberPartProb (L n) (hν n).le (hγ n).le π σ (u n) := by
        have hle_g (g : π.parts → FiniteTorus 2 (L n)) :
            ∑ x : SpatialConfig α (L n), fiberUnif (L n) π x * (R n).semigroup (u n) x ⟨π, g⟩ ≤
              fiberUnif (L n) π ⟨π, g⟩ := by
          rw [Fintype.sum_sigma, Finset.sum_eq_single π]
          · rw [fiberUnif, ite_eq_left rfl,
              Finset.sum_congr rfl fun f _ => by rw [fiberUnif, ite_eq_left rfl], ← Finset.mul_sum]
            have hcol : ∑ f : π.parts → FiniteTorus 2 (L n),
                (R n).semigroup (u n) ⟨π, f⟩ ⟨π, g⟩ ≤ 1 := by
              calc
                ∑ f : π.parts → FiniteTorus 2 (L n), (R n).semigroup (u n) ⟨π, f⟩ ⟨π, g⟩
                    = ∑ f : π.parts → FiniteTorus 2 (L n),
                        (exp (u n • fiberQ (L n) (ν n) (γ n) (hν n).le π)) f g :=
                  Finset.sum_congr rfl fun f _ =>
                    torus2CoalChain_semigroup_same_part (L n) (hν n).le (hγ n).le (u n) π f g
                _ ≤ ∑ f : π.parts → FiniteTorus 2 (L n),
                      (exp (u n • prodWalkQ (L n) π.parts (ν n) (hν n).le)) f g :=
                  Finset.sum_le_sum fun f _ =>
                    matrix_exp_le_of_le (fiberQ_off_diag_nonneg (L n) (hν n).le π)
                      (prodWalkQ_off_diag_nonneg (L n) (hν n).le)
                      (fiberQ_le_prodWalkQ (L n) (hν n).le (hγ n).le π) hun f g
                _ = ∑ f : π.parts → FiniteTorus 2 (L n),
                      ∏ i : π.parts, (torus2WalkChain (L n) (ν n) (hν n).le).semigroup
                        (u n) (f i) (g i) :=
                  Finset.sum_congr rfl fun f _ =>
                    exp_prodWalkQ_eq_prod (L n) (hν n).le (u n) f g
                _ = 1 := by
                  rw [← Fintype.prod_sum (fun (i : π.parts) (z : FiniteTorus 2 (L n)) =>
                    (torus2WalkChain (L n) (ν n) (hν n).le).semigroup (u n) z (g i))]
                  exact Finset.prod_eq_one fun i _ =>
                    torus2WalkChain_semigroup_col_sum (L n) (hν n).le (u n) (g i)
            exact mul_le_of_le_one_right (by positivity) hcol
          · intro σ _ hσ
            refine Finset.sum_eq_zero fun f _ => by rw [fiberUnif, ite_eq_right hσ, zero_mul]
          · intro h; exact (h (Finset.mem_univ π)).elim
        have habs (g : π.parts → FiniteTorus 2 (L n)) :
            |∑ x : SpatialConfig α (L n), fiberUnif (L n) π x * (R n).semigroup (u n) x ⟨π, g⟩ -
              fiberUnif (L n) π ⟨π, g⟩| =
            fiberUnif (L n) π ⟨π, g⟩ -
              ∑ x : SpatialConfig α (L n),
                fiberUnif (L n) π x * (R n).semigroup (u n) x ⟨π, g⟩ := by
          rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (hle_g g))]
        simp_rw [habs, Finset.sum_sub_distrib]
        have hsum_unif : ∑ g : π.parts → FiniteTorus 2 (L n), fiberUnif (L n) π ⟨π, g⟩ = 1 := by
          have hLpos : (0 : ℝ) < (L n : ℝ) ^ 2 := by
            have : (0 : ℝ) < L n := Nat.cast_pos.2 (NeZero.pos (L n))
            positivity
          have hcardT : Fintype.card (FiniteTorus 2 (L n)) = (L n) ^ 2 := by
            simp [FiniteTorus, ZMod.card]
          rw [Finset.sum_congr rfl fun g _ => by rw [fiberUnif, ite_eq_left rfl]]
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_coe, hcardT,
            nsmul_eq_mul, Nat.cast_pow, Nat.cast_pow, mul_comm, ← mul_pow,
            inv_mul_cancel₀ hLpos.ne', one_pow]
        have hsum_stay :
            ∑ g : π.parts → FiniteTorus 2 (L n),
              ∑ x : SpatialConfig α (L n), fiberUnif (L n) π x * (R n).semigroup (u n) x ⟨π, g⟩ =
            fiberPartProb (L n) (hν n).le (hγ n).le π π (u n) := by
          rw [Finset.sum_comm, fiberPartProb_eq_uniform_sum (L n) (hν n).le (hγ n).le π π (u n)]
          exact Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
        rw [hsum_unif, hsum_stay]
        have htot := fiberPartProb_sum (L n) (hν n).le (hγ n).le π (u n)
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ π)] at htot
        have herase : Finset.univ.erase π = Finset.univ.filter (· ≠ π) := by ext σ; simp
        rw [herase] at htot
        linarith
      have hexit := torus2Coal_total_exit_le (L n) (hν n).le (hγ n).le hun π
      dsimp only at hexit
      linarith
    refine squeeze_zero' (Eventually.of_forall fun n => Finset.sum_nonneg fun _ _ => abs_nonneg _)
      (hu_nn.mono fun n hun => hupper n hun) ?_
    simpa using (hp2_0.const_mul (((π.parts.card).choose 2 : ℝ))).const_mul 2
  · have ht_pos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
    let Cmax : ℝ := ∑ ρ : Finpartition (univ : Finset α),
      (2 * (((ρ.parts.card).choose 2 : ℝ) *
        (((ρ.parts.card).choose 2 : ℝ) + ((ρ.parts.card - 1).choose 2 : ℝ)) +
        (ρ.parts.card : ℝ) * (((ρ.parts.card).choose 2 : ℝ) * ((ρ.parts.card - 1).choose 2 : ℝ))) +
      2 * (((ρ.parts.card).choose 2 : ℝ) *
        (1 + (((ρ.parts.card).choose 2 : ℝ) + ((ρ.parts.card - 1).choose 2 : ℝ))) +
        ((ρ.parts.card).choose 2 : ℝ) * ((ρ.parts.card - 1).choose 2 : ℝ) +
        ∑ _σ : Finpartition (univ : Finset α),
          (∑ τ : Finpartition (univ : Finset α), |(K.Q ^ 2) ρ τ|) / 2))
    have hCmax_nn : 0 ≤ Cmax := Finset.sum_nonneg fun ρ _ => by
      have hq : 0 ≤ ∑ _σ : Finpartition (univ : Finset α),
          (∑ τ : Finpartition (univ : Finset α), |(K.Q ^ 2) ρ τ|) / 2 :=
        Finset.sum_nonneg fun _ _ => div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)
          (by norm_num)
      positivity
    rw [Metric.tendsto_atTop]
    intro η hη
    obtain ⟨m, hm⟩ := exists_nat_gt ((Cmax + 1) * t ^ 2 / (η / 2))
    have hm_pos : 0 < m := by
      have hpos : 0 < (Cmax + 1) * t ^ 2 / (η / 2) := by positivity
      exact_mod_cast hpos.trans hm
    have hm_r : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm_pos
    let δ : ℝ := t / (m : ℝ)
    have hδ_pos : 0 < δ := div_pos ht_pos hm_r
    have hCm_lt : (m : ℝ) * (Cmax * δ ^ 2) < η / 2 := by
      have h1 : (m : ℝ) * ((Cmax + 1) * δ ^ 2) = (Cmax + 1) * t ^ 2 / (m : ℝ) := by
        dsimp [δ]; field_simp [hm_r.ne']
      have h2 : (Cmax + 1) * t ^ 2 / (m : ℝ) < η / 2 := by
        rw [div_lt_iff₀ hm_r]
        have h3 := (div_lt_iff₀ (half_pos hη)).1 hm
        linarith
      have h3 : (m : ℝ) * (Cmax * δ ^ 2) ≤ (m : ℝ) * ((Cmax + 1) * δ ^ 2) := by
        have : 0 ≤ (m : ℝ) * δ ^ 2 := by positivity
        nlinarith
      linarith
    let δt (n : ℕ) : ℝ := u n / (m : ℝ)
    let Δ' (n : ℕ) : ℝ := δt n - s n
    let εmix (n : ℕ) : ℝ := 8 * Real.exp (-(4 * Real.sqrt (Real.log (L n : ℝ))))
    have hδt_lim : Tendsto (fun n => δt n / h n) atTop (𝓝 δ) := by
      have hfun : (fun n => δt n / h n) = fun n => (u n / h n) / (m : ℝ) := by
        funext n; dsimp [δt]; ring
      rw [hfun]
      exact hu_lim.div_const (m : ℝ)
    have hΔ'_lim : Tendsto (fun n => Δ' n / h n) atTop (𝓝 δ) := by
      have hfun : (fun n => Δ' n / h n) = fun n => δt n / h n - s n / h n := by
        funext n; dsimp [Δ']; rw [sub_div]
      rw [hfun]
      simpa using hδt_lim.sub (torus2_burnin_ratio_tendsto_zero L ν γ hL hν hγ)
    have hh_pos : ∀ᶠ n in atTop, 0 < h n := by
      filter_upwards [hL.eventually_gt_atTop 2] with n hn
      have hLpos : (0 : ℝ) < (L n : ℝ) := by linarith
      have hlog : 0 < Real.log (L n : ℝ) := Real.log_pos (by linarith)
      dsimp [h]
      have h1 : 0 < (L n : ℝ) ^ 2 / γ n := div_pos (sq_pos_of_pos hLpos) (hγ n)
      have h2 : 0 < (L n : ℝ) ^ 2 * Real.log (L n : ℝ) / (Real.pi * ν n) :=
        div_pos (mul_pos (sq_pos_of_pos hLpos) hlog) (mul_pos Real.pi_pos (hν n))
      linarith
    have hΔ'_nn : ∀ᶠ n in atTop, 0 ≤ Δ' n := by
      filter_upwards [hh_pos, (tendsto_order.1 hΔ'_lim).1 (δ / 2) (by linarith)] with n hhn hrat
      have : 0 < Δ' n / h n := lt_trans (by positivity) hrat
      exact ((div_pos_iff_of_pos_right hhn).1 this).le
    have hs_nn : ∀ᶠ n in atTop, 0 ≤ s n := by
      filter_upwards [hL.eventually_gt_atTop 2] with n hn
      have hLpos : (0 : ℝ) < (L n : ℝ) := by linarith
      have hlog : 0 ≤ Real.log (L n : ℝ) := (Real.log_pos (by linarith)).le
      have hνn : 0 < ν n := hν n
      dsimp [s]; positivity
    have hmix_ev : ∀ᶠ n in atTop, ∀ z : FiniteTorus 2 (L n),
        ∑ w : FiniteTorus 2 (L n),
          |(torus2WalkChain (L n) (ν n) (hν n).le).semigroup (s n) z w - ((L n : ℝ) ^ 2)⁻¹| ≤
          εmix n := by
      have hsqrt_top : Tendsto (fun n => Real.sqrt (Real.log (L n : ℝ))) atTop atTop :=
        Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp hL)
      filter_upwards [hL.eventually_gt_atTop 2, hsqrt_top.eventually_ge_atTop (Real.log 4 / 8)]
        with n hn hsq z
      have hLpos : (0 : ℝ) < (L n : ℝ) := by linarith
      have hs0 : 0 ≤ s n := by
        dsimp [s]
        exact div_nonneg (mul_nonneg (sq_nonneg _) (Real.sqrt_nonneg _)) (hν n).le
      have hcalc : 8 * ν n * s n / (L n : ℝ) ^ 2 = 8 * Real.sqrt (Real.log (L n : ℝ)) := by
        dsimp [s]; field_simp [hLpos.ne', (hν n).ne']
      have hstep : Real.log 4 ≤ 8 * ν n * s n / (L n : ℝ) ^ 2 := by
        rw [hcalc]; linarith
      have htv := torus2_rw_tv_mixing_le (L n) (hν n) hs0 hstep z
      have hcalc2 : 4 * ν n * s n / (L n : ℝ) ^ 2 = 4 * Real.sqrt (Real.log (L n : ℝ)) := by
        dsimp [s]; field_simp [hLpos.ne', (hν n).ne']
      rw [hcalc2] at htv
      dsimp [εmix]
      linarith
    have hεmix_0 : Tendsto εmix atTop (𝓝 0) := by
      have hsqrt_top : Tendsto (fun n => Real.sqrt (Real.log (L n : ℝ))) atTop atTop :=
        Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp hL)
      have hexp0 : Tendsto (fun n => Real.exp (-(4 * Real.sqrt (Real.log (L n : ℝ)))))
          atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp
          (tendsto_neg_atTop_atBot.comp (hsqrt_top.const_mul_atTop (by norm_num)))
      simpa [εmix] using hexp0.const_mul 8
    have hp2_hi : Tendsto (fun n => p2 n (δt n)) atTop (𝓝 (1 - Real.exp (-δ))) :=
      torus2PairChain_cdf_tendsto_of_ratio L ν γ hL hν hγ hδ_pos.le δt
        (hu_nn.mono fun n hn => div_nonneg hn hm_r.le) hδt_lim
    have hp2_lo : Tendsto (fun n => p2 n (Δ' n)) atTop (𝓝 (1 - Real.exp (-δ))) :=
      torus2PairChain_cdf_tendsto_of_ratio L ν γ hL hν hγ hδ_pos.le Δ' hΔ'_nn hΔ'_lim
    let Ebound (n : ℕ) : ℝ :=
      ∑ ρ : Finpartition (univ : Finset α),
        (2 * (((ρ.parts.card).choose 2 : ℝ) * (p2 n (δt n) - p2 n (Δ' n)) +
          ((ρ.parts.card).choose 2 : ℝ) *
            (((ρ.parts.card).choose 2 : ℝ) + ((ρ.parts.card - 1).choose 2 : ℝ)) *
            (p2 n (Δ' n)) ^ 2 +
          (ρ.parts.card : ℝ) *
            (((ρ.parts.card).choose 2 : ℝ) * ((ρ.parts.card - 1).choose 2 : ℝ)) *
            (p2 n (δt n)) ^ 2) +
        (Fintype.card α : ℝ) * εmix n +
        2 * (((ρ.parts.card).choose 2 : ℝ) *
          (|p2 n (Δ' n) - δ| +
            (((ρ.parts.card).choose 2 : ℝ) + ((ρ.parts.card - 1).choose 2 : ℝ)) *
            (p2 n (Δ' n)) ^ 2) +
          (((ρ.parts.card).choose 2 : ℝ) * ((ρ.parts.card - 1).choose 2 : ℝ)) *
            (p2 n (Δ' n)) ^ 2 +
          (∑ _σ : Finpartition (univ : Finset α),
            (∑ τ : Finpartition (univ : Finset α), |(K.Q ^ 2) ρ τ|) / 2) * δ ^ 2))
    let Elim : ℝ :=
      ∑ ρ : Finpartition (univ : Finset α),
        (2 * (((ρ.parts.card).choose 2 : ℝ) * 0 +
          ((ρ.parts.card).choose 2 : ℝ) *
            (((ρ.parts.card).choose 2 : ℝ) + ((ρ.parts.card - 1).choose 2 : ℝ)) *
            (1 - Real.exp (-δ)) ^ 2 +
          (ρ.parts.card : ℝ) *
            (((ρ.parts.card).choose 2 : ℝ) * ((ρ.parts.card - 1).choose 2 : ℝ)) *
            (1 - Real.exp (-δ)) ^ 2) +
        (Fintype.card α : ℝ) * 0 +
        2 * (((ρ.parts.card).choose 2 : ℝ) *
          (|(1 - Real.exp (-δ)) - δ| +
            (((ρ.parts.card).choose 2 : ℝ) + ((ρ.parts.card - 1).choose 2 : ℝ)) *
            (1 - Real.exp (-δ)) ^ 2) +
          (((ρ.parts.card).choose 2 : ℝ) * ((ρ.parts.card - 1).choose 2 : ℝ)) *
            (1 - Real.exp (-δ)) ^ 2 +
          (∑ _σ : Finpartition (univ : Finset α),
            (∑ τ : Finpartition (univ : Finset α), |(K.Q ^ 2) ρ τ|) / 2) * δ ^ 2))
    have hE_lim : Tendsto Ebound atTop (𝓝 Elim) := by
      refine tendsto_finsetSum _ fun ρ _ => ?_
      have hdiff : Tendsto (fun n => p2 n (δt n) - p2 n (Δ' n)) atTop (𝓝 0) := by
        simpa using hp2_hi.sub hp2_lo
      have hsq_hi : Tendsto (fun n => (p2 n (δt n)) ^ 2) atTop (𝓝 ((1 - Real.exp (-δ)) ^ 2)) :=
        hp2_hi.pow 2
      have hsq_lo : Tendsto (fun n => (p2 n (Δ' n)) ^ 2) atTop (𝓝 ((1 - Real.exp (-δ)) ^ 2)) :=
        hp2_lo.pow 2
      have habs_lo : Tendsto (fun n => |p2 n (Δ' n) - δ|) atTop
          (𝓝 (|(1 - Real.exp (-δ)) - δ|)) := (hp2_lo.sub tendsto_const_nhds).abs
      exact (((((hdiff.const_mul _).add (hsq_lo.const_mul _)).add
        (hsq_hi.const_mul _)).const_mul _).add (hεmix_0.const_mul _)).add
        ((((habs_lo.add (hsq_lo.const_mul _)).const_mul _).add
          (hsq_lo.const_mul _)).add tendsto_const_nhds |>.const_mul _)
    have hElim_le : Elim ≤ Cmax * δ ^ 2 := by
      have h1e_nn : 0 ≤ 1 - Real.exp (-δ) := by
        linarith [Real.exp_le_one_iff.2 (neg_nonpos.2 hδ_pos.le)]
      have h1e_le : 1 - Real.exp (-δ) ≤ δ := by
        linarith [Real.add_one_le_exp (-δ)]
      have h1e_sq : (1 - Real.exp (-δ)) ^ 2 ≤ δ ^ 2 := by nlinarith
      have h1e_diff : |(1 - Real.exp (-δ)) - δ| ≤ δ ^ 2 := by
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h1e_le)]
        have hexp_inv : Real.exp (-δ) ≤ (1 + δ)⁻¹ := by
          rw [Real.exp_neg]
          exact inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp δ])
        have h1 : δ - (1 - Real.exp (-δ)) ≤ δ - (1 - (1 + δ)⁻¹) := by linarith
        have h2 : δ - (1 - (1 + δ)⁻¹) = δ ^ 2 / (1 + δ) := by
          field_simp [show (1 : ℝ) + δ ≠ 0 by linarith]
          ring
        have h3 : δ ^ 2 / (1 + δ) ≤ δ ^ 2 :=
          div_le_self (sq_nonneg δ) (by linarith)
        linarith
      dsimp [Elim, Cmax]
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun ρ _ => ?_
      have hc1 : 0 ≤ ((ρ.parts.card).choose 2 : ℝ) := Nat.cast_nonneg _
      have hc2 : 0 ≤ (((ρ.parts.card).choose 2 : ℝ) + ((ρ.parts.card - 1).choose 2 : ℝ)) := by
        positivity
      have hc3 : 0 ≤ ((ρ.parts.card).choose 2 : ℝ) * ((ρ.parts.card - 1).choose 2 : ℝ) := by
        positivity
      have hc4 : 0 ≤ (ρ.parts.card : ℝ) := Nat.cast_nonneg _
      have ht1 : ((ρ.parts.card).choose 2 : ℝ) *
          (((ρ.parts.card).choose 2 : ℝ) + ((ρ.parts.card - 1).choose 2 : ℝ)) *
          (1 - Real.exp (-δ)) ^ 2 ≤
          ((ρ.parts.card).choose 2 : ℝ) *
          (((ρ.parts.card).choose 2 : ℝ) + ((ρ.parts.card - 1).choose 2 : ℝ)) * δ ^ 2 :=
        mul_le_mul_of_nonneg_left h1e_sq (mul_nonneg hc1 hc2)
      have ht2 : (ρ.parts.card : ℝ) *
          (((ρ.parts.card).choose 2 : ℝ) * ((ρ.parts.card - 1).choose 2 : ℝ)) *
          (1 - Real.exp (-δ)) ^ 2 ≤
          (ρ.parts.card : ℝ) *
          (((ρ.parts.card).choose 2 : ℝ) * ((ρ.parts.card - 1).choose 2 : ℝ)) * δ ^ 2 :=
        mul_le_mul_of_nonneg_left h1e_sq (mul_nonneg hc4 hc3)
      have ht3 : ((ρ.parts.card).choose 2 : ℝ) *
          (|(1 - Real.exp (-δ)) - δ| +
            (((ρ.parts.card).choose 2 : ℝ) + ((ρ.parts.card - 1).choose 2 : ℝ)) *
            (1 - Real.exp (-δ)) ^ 2) ≤
          ((ρ.parts.card).choose 2 : ℝ) *
          (δ ^ 2 + (((ρ.parts.card).choose 2 : ℝ) + ((ρ.parts.card - 1).choose 2 : ℝ)) * δ ^ 2) :=
        mul_le_mul_of_nonneg_left (add_le_add h1e_diff (mul_le_mul_of_nonneg_left h1e_sq hc2)) hc1
      have ht4 : (((ρ.parts.card).choose 2 : ℝ) * ((ρ.parts.card - 1).choose 2 : ℝ)) *
          (1 - Real.exp (-δ)) ^ 2 ≤
          (((ρ.parts.card).choose 2 : ℝ) * ((ρ.parts.card - 1).choose 2 : ℝ)) * δ ^ 2 :=
        mul_le_mul_of_nonneg_left h1e_sq hc3
      linarith
    have hElim_m : (m : ℝ) * Elim < η := by
      have : (m : ℝ) * Elim ≤ (m : ℝ) * (Cmax * δ ^ 2) :=
        mul_le_mul_of_nonneg_left hElim_le hm_r.le
      linarith
    have hmE_lim : Tendsto (fun n => (m : ℝ) * Ebound n) atTop (𝓝 ((m : ℝ) * Elim)) :=
      hE_lim.const_mul (m : ℝ)
    have hall : ∀ᶠ n in atTop,
        dist (∑ y : SpatialConfig α (L n),
          |∑ x : SpatialConfig α (L n), fiberUnif (L n) π x * (R n).semigroup (u n) x y -
            ∑ σ : Finpartition (univ : Finset α), K.semigroup t π σ * fiberUnif (L n) σ y|)
          0 < η := by
      filter_upwards [hu_nn, hΔ'_nn, hs_nn, hmix_ev, (tendsto_order.1 hmE_lim).2 η hElim_m]
        with n hun hΔn hsn hmixn hElt
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)]
      have hstep_all (ρ : Finpartition (univ : Finset α)) :
          ∑ y : SpatialConfig α (L n),
            |∑ x : SpatialConfig α (L n), fiberUnif (L n) ρ x * (R n).semigroup (δt n) x y -
              ∑ σ : Finpartition (univ : Finset α), K.semigroup δ ρ σ * fiberUnif (L n) σ y| ≤
            Ebound n := by
        have hadd : Δ' n + s n = δt n := sub_add_cancel _ _
        have h1 := torus2Coal_macroStep_l1_le (L n) (hν n).le (hγ n).le hΔn hsn hδ_pos.le hmixn ρ
        dsimp only at h1
        rw [hadd] at h1
        let Eterm (ρ' : Finpartition (univ : Finset α)) : ℝ :=
          2 * (((ρ'.parts.card).choose 2 : ℝ) * (p2 n (δt n) - p2 n (Δ' n)) +
            ((ρ'.parts.card).choose 2 : ℝ) *
              (((ρ'.parts.card).choose 2 : ℝ) + ((ρ'.parts.card - 1).choose 2 : ℝ)) *
              (p2 n (Δ' n)) ^ 2 +
            (ρ'.parts.card : ℝ) *
              (((ρ'.parts.card).choose 2 : ℝ) * ((ρ'.parts.card - 1).choose 2 : ℝ)) *
              (p2 n (δt n)) ^ 2) +
          (Fintype.card α : ℝ) * εmix n +
          2 * (((ρ'.parts.card).choose 2 : ℝ) *
            (|p2 n (Δ' n) - δ| +
              (((ρ'.parts.card).choose 2 : ℝ) + ((ρ'.parts.card - 1).choose 2 : ℝ)) *
              (p2 n (Δ' n)) ^ 2) +
            (((ρ'.parts.card).choose 2 : ℝ) * ((ρ'.parts.card - 1).choose 2 : ℝ)) *
              (p2 n (Δ' n)) ^ 2 +
            (∑ _σ : Finpartition (univ : Finset α),
              (∑ τ : Finpartition (univ : Finset α), |(K.Q ^ 2) ρ' τ|) / 2) * δ ^ 2)
        have hsing : Eterm ρ ≤ Ebound n := by
          change Eterm ρ ≤ ∑ ρ' : Finpartition (univ : Finset α), Eterm ρ'
          refine Finset.single_le_sum (f := Eterm) (fun ρ' _ => ?_) (Finset.mem_univ ρ)
          dsimp only [Eterm]
          have hp2_mono : p2 n (Δ' n) ≤ p2 n (δt n) :=
            torus2PairChain_cdf_mono (L n) (hν n).le (hγ n).le hΔn (by linarith)
          have hε_nn : 0 ≤ εmix n := by dsimp [εmix]; positivity
          have hq_nn : 0 ≤ ∑ _σ : Finpartition (univ : Finset α),
              (∑ τ : Finpartition (univ : Finset α), |(K.Q ^ 2) ρ' τ|) / 2 :=
            Finset.sum_nonneg fun _ _ => div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)
              (by norm_num)
          have h1' : 0 ≤ p2 n (δt n) - p2 n (Δ' n) := sub_nonneg.2 hp2_mono
          have hc1 : 0 ≤ ((ρ'.parts.card).choose 2 : ℝ) := Nat.cast_nonneg _
          have hc2 : 0 ≤ ((ρ'.parts.card - 1).choose 2 : ℝ) := Nat.cast_nonneg _
          have hc3 : 0 ≤ (ρ'.parts.card : ℝ) := Nat.cast_nonneg _
          exact add_nonneg
            (add_nonneg
              (mul_nonneg (by norm_num)
                (add_nonneg
                  (add_nonneg (mul_nonneg hc1 h1')
                    (mul_nonneg (mul_nonneg hc1 (add_nonneg hc1 hc2)) (sq_nonneg _)))
                  (mul_nonneg (mul_nonneg hc3 (mul_nonneg hc1 hc2)) (sq_nonneg _))))
              (mul_nonneg (Nat.cast_nonneg _) hε_nn))
            (mul_nonneg (by norm_num)
              (add_nonneg
                (add_nonneg
                  (mul_nonneg hc1
                    (add_nonneg (abs_nonneg _) (mul_nonneg (add_nonneg hc1 hc2) (sq_nonneg _))))
                  (mul_nonneg (mul_nonneg hc1 hc2) (sq_nonneg _)))
                (mul_nonneg hq_nn (sq_nonneg _))))
        exact h1.trans hsing
      have htele := torus2Coal_l1_telescope (hν n).le (hγ n).le (div_nonneg hun hm_r.le)
        hδ_pos.le (Ebound n) hstep_all m π
      have hmu : (m : ℝ) * δt n = u n := by dsimp [δt]; field_simp [hm_r.ne']
      have hmt : (m : ℝ) * δ = t := by dsimp [δ]; field_simp [hm_r.ne']
      rw [hmu, hmt] at htele
      exact htele.trans_lt hElt
    exact eventually_atTop.1 hall

/-- Source: berestycki2009, sec. 5.4, Thm. 5.8, pp. 143–144. -/
theorem torus2Coal_l1_tendsto_kingman
    (L : ℕ → ℕ) [∀ n, NeZero (L n)] (ν γ : ℕ → ℝ)
    (hL : Tendsto (fun n => (L n : ℝ)) atTop atTop)
    (hν : ∀ n, 0 < ν n) (hγ : ∀ n, 0 < γ n)
    {t : ℝ} (ht : 0 ≤ t) (π : Finpartition (univ : Finset α)) :
    let h (n : ℕ) := (L n : ℝ) ^ 2 / γ n + (L n : ℝ) ^ 2 * Real.log (L n : ℝ) / (Real.pi * ν n)
    Tendsto (fun n =>
      ∑ y : SpatialConfig α (L n),
        |∑ x : SpatialConfig α (L n), fiberUnif (L n) π x *
            (torus2CoalChain α (L n) (ν n) (γ n) (hν n).le (hγ n).le).semigroup (t * h n) x y -
          ∑ σ : Finpartition (univ : Finset α),
            (partitionChain α).semigroup t π σ * fiberUnif (L n) σ y|)
      atTop (𝓝 0) := by
  intro h
  have hh_pos : ∀ᶠ n in atTop, 0 < h n := by
    filter_upwards [hL.eventually_gt_atTop 2] with n hn
    have hLpos : (0 : ℝ) < (L n : ℝ) := by linarith
    have hlog : 0 < Real.log (L n : ℝ) := Real.log_pos (by linarith)
    dsimp [h]
    have h1 : 0 < (L n : ℝ) ^ 2 / γ n := div_pos (sq_pos_of_pos hLpos) (hγ n)
    have h2 : 0 < (L n : ℝ) ^ 2 * Real.log (L n : ℝ) / (Real.pi * ν n) :=
      div_pos (mul_pos (sq_pos_of_pos hLpos) hlog) (mul_pos Real.pi_pos (hν n))
    linarith
  refine torus2Coal_l1_tendsto_kingman_of_ratio L ν γ hL hν hγ ht (fun n => t * h n)
    (hh_pos.mono fun n hhn => mul_nonneg ht hhn.le) ?_ π
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hh_pos] with n hhn
  exact (mul_div_cancel_right₀ t hhn.ne').symm

/-- Source: berestycki2009, sec. 5.4, Thm. 5.8, pp. 143–144. -/
theorem torus2Coal_macroscopic_posTime_l1_tendsto
    (L : ℕ → ℕ) [∀ n, NeZero (L n)] (ν γ : ℕ → ℝ)
    (hL : Tendsto (fun n => (L n : ℝ)) atTop atTop)
    (hν : ∀ n, 0 < ν n) (hγ : ∀ n, 0 < γ n)
    {c : ℝ} (hc : 0 < c)
    (f : ∀ n, ((⊥ : Finpartition (univ : Finset α)).parts → FiniteTorus 2 (L n)))
    (hf : ∀ a b : (⊥ : Finpartition (univ : Finset α)).parts, a ≠ b →
      ∀ᶠ n in atTop, c * (L n : ℝ) ≤
        (max (torusDist (L n) ((f n a - f n b) 0)) (torusDist (L n) ((f n a - f n b) 1)) : ℝ))
    {t : ℝ} (ht : 0 < t) :
    let h (n : ℕ) := (L n : ℝ) ^ 2 / γ n + (L n : ℝ) ^ 2 * Real.log (L n : ℝ) / (Real.pi * ν n)
    Tendsto (fun n =>
      ∑ y : SpatialConfig α (L n),
        |(torus2CoalChain α (L n) (ν n) (γ n) (hν n).le (hγ n).le).semigroup
            (t * h n) ⟨⊥, f n⟩ y -
          ∑ σ : Finpartition (univ : Finset α),
            (partitionChain α).semigroup t ⊥ σ * fiberUnif (L n) σ y|)
      atTop (𝓝 0) := by
  intro h
  let s (n : ℕ) : ℝ := (L n : ℝ) ^ 2 * Real.sqrt (Real.log (L n : ℝ)) / ν n
  let R (n : ℕ) := torus2CoalChain α (L n) (ν n) (γ n) (hν n).le (hγ n).le
  let K := partitionChain α
  let εmix (n : ℕ) : ℝ := 8 * Real.exp (-(4 * Real.sqrt (Real.log (L n : ℝ))))
  have hh_pos : ∀ᶠ n in atTop, 0 < h n := by
    filter_upwards [hL.eventually_gt_atTop 2] with n hn
    have hLpos : (0 : ℝ) < (L n : ℝ) := by linarith
    have hlog : 0 < Real.log (L n : ℝ) := Real.log_pos (by linarith)
    dsimp [h]
    have h1 : 0 < (L n : ℝ) ^ 2 / γ n := div_pos (sq_pos_of_pos hLpos) (hγ n)
    have h2 : 0 < (L n : ℝ) ^ 2 * Real.log (L n : ℝ) / (Real.pi * ν n) :=
      div_pos (mul_pos (sq_pos_of_pos hLpos) hlog) (mul_pos Real.pi_pos (hν n))
    linarith
  have hu_lim : Tendsto (fun n => (t * h n - s n) / h n) atTop (𝓝 t) := by
    have h1 : Tendsto (fun n => t - s n / h n) atTop (𝓝 t) := by
      simpa using tendsto_const_nhds.sub (torus2_burnin_ratio_tendsto_zero L ν γ hL hν hγ)
    refine h1.congr' ?_
    filter_upwards [hh_pos] with n hhn
    rw [sub_div, mul_div_cancel_right₀ t hhn.ne']
  have hu_nn : ∀ᶠ n in atTop, 0 ≤ t * h n - s n := by
    filter_upwards [hh_pos, (tendsto_order.1 hu_lim).1 (t / 2) (by linarith)] with n hhn hrat
    have : 0 < (t * h n - s n) / h n := lt_trans (by positivity) hrat
    exact ((div_pos_iff_of_pos_right hhn).1 this).le
  have hpart2 : Tendsto (fun n =>
      ∑ y : SpatialConfig α (L n),
        |∑ x : SpatialConfig α (L n), fiberUnif (L n) ⊥ x *
            (R n).semigroup (t * h n - s n) x y -
          ∑ σ : Finpartition (univ : Finset α), K.semigroup t ⊥ σ * fiberUnif (L n) σ y|)
      atTop (𝓝 0) :=
    torus2Coal_l1_tendsto_kingman_of_ratio L ν γ hL hν hγ ht.le (fun n => t * h n - s n)
      hu_nn hu_lim ⊥
  have hpart1 : Tendsto (fun n =>
      ∑ y : SpatialConfig α (L n),
        |(R n).semigroup (s n) ⟨⊥, f n⟩ y - fiberUnif (L n) ⊥ y|)
      atTop (𝓝 0) := by
    have hs_nn : ∀ᶠ n in atTop, 0 ≤ s n := by
      filter_upwards [hL.eventually_gt_atTop 2] with n hn
      have hLpos : (0 : ℝ) < (L n : ℝ) := by linarith
      have hlog : 0 ≤ Real.log (L n : ℝ) := (Real.log_pos (by linarith)).le
      have hνn : 0 < ν n := hν n
      dsimp [s]; positivity
    have hmix_ev : ∀ᶠ n in atTop, ∀ z : FiniteTorus 2 (L n),
        ∑ w : FiniteTorus 2 (L n),
          |(torus2WalkChain (L n) (ν n) (hν n).le).semigroup (s n) z w - ((L n : ℝ) ^ 2)⁻¹| ≤
          εmix n := by
      have hsqrt_top : Tendsto (fun n => Real.sqrt (Real.log (L n : ℝ))) atTop atTop :=
        Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp hL)
      filter_upwards [hL.eventually_gt_atTop 2, hsqrt_top.eventually_ge_atTop (Real.log 4 / 8)]
        with n hn hsq z
      have hLpos : (0 : ℝ) < (L n : ℝ) := by linarith
      have hs0 : 0 ≤ s n := by
        dsimp [s]
        exact div_nonneg (mul_nonneg (sq_nonneg _) (Real.sqrt_nonneg _)) (hν n).le
      have hcalc : 8 * ν n * s n / (L n : ℝ) ^ 2 = 8 * Real.sqrt (Real.log (L n : ℝ)) := by
        dsimp [s]; field_simp [hLpos.ne', (hν n).ne']
      have htv := torus2_rw_tv_mixing_le (L n) (hν n) hs0 (by rw [hcalc]; linarith) z
      have hcalc2 : 4 * ν n * s n / (L n : ℝ) ^ 2 = 4 * Real.sqrt (Real.log (L n : ℝ)) := by
        dsimp [s]; field_simp [hLpos.ne', (hν n).ne']
      rw [hcalc2] at htv
      dsimp [εmix]; linarith
    have hεmix_0 : Tendsto εmix atTop (𝓝 0) := by
      have hsqrt_top : Tendsto (fun n => Real.sqrt (Real.log (L n : ℝ))) atTop atTop :=
        Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp hL)
      have hexp0 : Tendsto (fun n => Real.exp (-(4 * Real.sqrt (Real.log (L n : ℝ)))))
          atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp
          (tendsto_neg_atTop_atBot.comp (hsqrt_top.const_mul_atTop (by norm_num)))
      simpa [εmix] using hexp0.const_mul 8
    have hexit_0 : Tendsto (fun n =>
        ∑ st ∈ powersetCard 2 (⊥ : Finpartition (univ : Finset α)).parts,
          if hex : ∃ a b : (⊥ : Finpartition (univ : Finset α)).parts, a ≠ b ∧ st = {a.1, b.1} then
            (torus2PairChain (L n) (ν n) (γ n) (hν n).le (hγ n).le).semigroup (s n)
              (some (f n (Classical.choose hex) -
                f n (Classical.choose (Classical.choose_spec hex))))
              none
          else 0) atTop (𝓝 0) := by
      have hzero : (0 : ℝ) =
          ∑ _st ∈ powersetCard 2 (⊥ : Finpartition (univ : Finset α)).parts, (0 : ℝ) := by simp
      conv_rhs => rw [hzero]
      refine tendsto_finsetSum _ fun st _ => ?_
      by_cases hex : ∃ a b : (⊥ : Finpartition (univ : Finset α)).parts, a ≠ b ∧ st = {a.1, b.1}
      · simp_rw [dite_eq_left hex]
        let a := Classical.choose hex
        let b := Classical.choose (Classical.choose_spec hex)
        have hab : a ≠ b := (Classical.choose_spec (Classical.choose_spec hex)).1
        exact torus2PairChain_macroscopic_shortTime_tendsto_zero L ν γ hL hν hγ hc
          (fun n => f n a - f n b) (hf a b hab)
      · simp_rw [dite_eq_right hex]
        exact tendsto_const_nhds
    have hlim_sum : Tendsto (fun n =>
        2 * (∑ st ∈ powersetCard 2 (⊥ : Finpartition (univ : Finset α)).parts,
          if hex : ∃ a b : (⊥ : Finpartition (univ : Finset α)).parts, a ≠ b ∧ st = {a.1, b.1} then
            (torus2PairChain (L n) (ν n) (γ n) (hν n).le (hγ n).le).semigroup (s n)
              (some (f n (Classical.choose hex) -
                f n (Classical.choose (Classical.choose_spec hex))))
              none
          else 0) +
        ((⊥ : Finpartition (univ : Finset α)).parts.card : ℝ) * εmix n) atTop (𝓝 0) := by
      simpa using (hexit_0.const_mul 2).add
        (hεmix_0.const_mul (((⊥ : Finpartition (univ : Finset α)).parts.card : ℝ)))
    refine squeeze_zero' (Eventually.of_forall fun n => Finset.sum_nonneg fun _ _ => abs_nonneg _)
      ?_ hlim_sum
    filter_upwards [hs_nn, hmix_ev] with n hsn hmixn
    have h1 := torus2Coal_point_mixing_le (L n) (hν n).le (hγ n).le hsn hmixn ⟨⊥, f n⟩
    have h2 := torus2Coal_exit_from_det_le (L n) (hν n).le (hγ n).le hsn ⊥ (f n)
    linarith
  refine squeeze_zero' (Eventually.of_forall fun n => Finset.sum_nonneg fun _ _ => abs_nonneg _)
    ?_ (by simpa using hpart1.add hpart2)
  filter_upwards [hu_nn] with n hun
  have hsem (y : SpatialConfig α (L n)) :
      (R n).semigroup (t * h n) ⟨⊥, f n⟩ y =
        ∑ x : SpatialConfig α (L n),
          (R n).semigroup (s n) ⟨⊥, f n⟩ x * (R n).semigroup (t * h n - s n) x y := by
    have hadd : s n + (t * h n - s n) = t * h n := add_sub_cancel _ _
    conv_lhs => rw [← hadd]
    rw [(R n).semigroup_add, Matrix.mul_apply]
  have htri :
      ∑ y : SpatialConfig α (L n),
          |(R n).semigroup (t * h n) ⟨⊥, f n⟩ y -
            ∑ σ : Finpartition (univ : Finset α), K.semigroup t ⊥ σ * fiberUnif (L n) σ y| ≤
        ∑ y : SpatialConfig α (L n),
          |∑ x : SpatialConfig α (L n),
              (R n).semigroup (s n) ⟨⊥, f n⟩ x * (R n).semigroup (t * h n - s n) x y -
            ∑ x : SpatialConfig α (L n),
              fiberUnif (L n) ⊥ x * (R n).semigroup (t * h n - s n) x y| +
        ∑ y : SpatialConfig α (L n),
          |∑ x : SpatialConfig α (L n),
              fiberUnif (L n) ⊥ x * (R n).semigroup (t * h n - s n) x y -
            ∑ σ : Finpartition (univ : Finset α), K.semigroup t ⊥ σ * fiberUnif (L n) σ y| := by
    simp_rw [hsem]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun y _ => abs_sub_le _ _ _
  refine htri.trans (add_le_add ?_ le_rfl)
  exact stochastic_l1_contraction ((R n).semigroup (t * h n - s n))
    ((R n).semigroup_nonneg hun) ((R n).semigroup_row_sum (t * h n - s n))
    (fun x => (R n).semigroup (s n) ⟨⊥, f n⟩ x) (fiberUnif (L n) ⊥)

private theorem fddMass_one {S : Type*} [Fintype S] [DecidableEq S]
    (R : RateChain S) (x : S) (t : Fin 1 → ℝ) (y : Fin 1 → S) :
    R.fddMass x t y = R.semigroup (t 0) x (y 0) := by
  simp [RateChain.fddMass]

private theorem fddMass_snoc {S : Type*} [Fintype S] [DecidableEq S]
    (R : RateChain S) (x : S) {m : ℕ} (t : Fin (m + 2) → ℝ) (y : Fin (m + 2) → S) :
    R.fddMass x t y =
      R.fddMass x (fun i : Fin (m + 1) => t i.castSucc) (fun i : Fin (m + 1) => y i.castSucc) *
        R.semigroup (t (Fin.last (m + 1)) - t (Fin.last m).castSucc)
          (y (Fin.last m).castSucc) (y (Fin.last (m + 1))) := by
  rw [RateChain.fddMass, Fin.prod_univ_castSucc, RateChain.fddMass]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  cases i using Fin.cases with
  | zero => simp
  | succ j =>
    have h1 : (j.succ.castSucc : Fin (m + 2)).castSucc = (j.castSucc.castSucc).succ := by
      ext; simp
    have h2 : (j.succ : Fin (m + 1)).castSucc = j.castSucc.succ := by ext; simp
    rw [h1, h2, Fin.cons_succ, Fin.cons_succ, Fin.cons_succ, Fin.cons_succ]

private noncomputable def condSpatialMass {L : ℕ} [NeZero L] {ν γ : ℝ} (hν : 0 ≤ ν) (hγ : 0 ≤ γ)
    (μ0 : SpatialConfig α L → ℝ) :
    ∀ {m : ℕ}, (Fin m → ℝ) → (Fin m → Finpartition (univ : Finset α)) →
      SpatialConfig α L → ℝ
  | 0, _, _, x => μ0 x
  | 1, t, y, x =>
    if x.1 = y 0 then ∑ x0, μ0 x0 * (torus2CoalChain α L ν γ hν hγ).semigroup (t 0) x0 x else 0
  | m + 2, t, y, x =>
    if x.1 = y (Fin.last (m + 1)) then
      ∑ xprev, condSpatialMass hν hγ μ0 (fun i : Fin (m + 1) => t i.castSucc)
          (fun i : Fin (m + 1) => y i.castSucc) xprev *
        (torus2CoalChain α L ν γ hν hγ).semigroup
          (t (Fin.last (m + 1)) - t (Fin.last m).castSucc) xprev x
    else 0

private theorem sum_condSpatialMass_eq_fddMass {L : ℕ} [NeZero L] {ν γ : ℝ}
    (hν : 0 ≤ ν) (hγ : 0 ≤ γ) (μ0 : SpatialConfig α L → ℝ) :
    ∀ {m : ℕ} (t : Fin (m + 1) → ℝ) (y : Fin (m + 1) → Finpartition (univ : Finset α)),
      ∑ x : SpatialConfig α L, condSpatialMass hν hγ μ0 t y x =
        ∑ x0 : SpatialConfig α L, μ0 x0 *
          ∑ z : Fin (m + 1) → SpatialConfig α L with (∀ i, (z i).1 = y i),
            (torus2CoalChain α L ν γ hν hγ).fddMass x0 t z
  | 0, t, y => by
    let R := torus2CoalChain α L ν γ hν hγ
    have hterm (x : SpatialConfig α L) :
        condSpatialMass hν hγ μ0 t y x =
          ∑ x0, μ0 x0 * (if x.1 = y 0 then R.semigroup (t 0) x0 x else 0) := by
      dsimp [condSpatialMass]
      by_cases hx : x.1 = y 0
      · rw [ite_eq_left hx]
        exact Finset.sum_congr rfl fun x0 _ => by rw [ite_eq_left hx]
      · rw [ite_eq_right hx]
        symm
        exact Finset.sum_eq_zero fun x0 _ => by rw [ite_eq_right hx, mul_zero]
    rw [Finset.sum_congr rfl fun x _ => hterm x, Finset.sum_comm]
    refine Finset.sum_congr rfl fun x0 _ => ?_
    rw [← Finset.mul_sum]
    congr 1
    let e : SpatialConfig α L ≃ (Fin 1 → SpatialConfig α L) :=
      { toFun := fun x _ => x
        invFun := fun z => z 0
        left_inv := fun _ => rfl
        right_inv := fun z => funext fun i => by rw [Fin.fin_one_eq_zero i] }
    rw [← Equiv.sum_comp e.symm, Finset.sum_filter]
    refine Finset.sum_congr rfl fun z _ => ?_
    dsimp [e]
    have hiff : ((z 0).1 = y 0) ↔ ∀ i : Fin 1, (z i).1 = y i :=
      ⟨fun h i => by rw [Fin.fin_one_eq_zero i]; exact h, fun h => h 0⟩
    by_cases h0 : (z 0).1 = y 0
    · rw [ite_eq_left h0, ite_eq_left (hiff.1 h0), fddMass_one]
    · rw [ite_eq_right h0, ite_eq_right (mt hiff.2 h0)]
  | m + 1, t, y => by
    let R := torus2CoalChain α L ν γ hν hγ
    let t' : Fin (m + 1) → ℝ := fun i => t i.castSucc
    let y' : Fin (m + 1) → Finpartition (univ : Finset α) := fun i => y i.castSucc
    let mkSnoc (k : ℕ) : ((Fin (k + 1) → SpatialConfig α L) × SpatialConfig α L) ≃
        (Fin (k + 2) → SpatialConfig α L) :=
      { toFun := fun p => Fin.snoc (α := fun _ => SpatialConfig α L) p.1 p.2
        invFun := fun z => (fun i => z i.castSucc, z (Fin.last (k + 1)))
        left_inv := fun p => Prod.ext
          (funext fun i => Fin.snoc_castSucc (α := fun _ => SpatialConfig α L) p.2 p.1 i)
          (Fin.snoc_last (α := fun _ => SpatialConfig α L) p.2 p.1)
        right_inv := fun z => funext fun i => by
          refine Fin.lastCases ?_ (fun j => ?_) i
          · exact Fin.snoc_last (α := fun _ => SpatialConfig α L) _ _
          · exact Fin.snoc_castSucc (α := fun _ => SpatialConfig α L) _ _ j }
    have hcond_pt : ∀ {k : ℕ} (tk : Fin (k + 1) → ℝ)
        (yk : Fin (k + 1) → Finpartition (univ : Finset α)) (xp : SpatialConfig α L),
        condSpatialMass hν hγ μ0 tk yk xp =
          ∑ x0, μ0 x0 *
            ∑ z : Fin (k + 1) → SpatialConfig α L with
              ((∀ i, (z i).1 = yk i) ∧ z (Fin.last k) = xp),
              R.fddMass x0 tk z := by
      intro k
      induction k with
      | zero =>
        intro tk yk xp
        dsimp [condSpatialMass]
        by_cases hxp : xp.1 = yk 0
        · rw [ite_eq_left hxp]
          refine Finset.sum_congr rfl fun x0 _ => ?_
          congr 1
          let z0 : Fin 1 → SpatialConfig α L := fun _ => xp
          rw [Finset.sum_eq_single z0]
          · rw [fddMass_one]
          · intro z hz hne
            exfalso; apply hne; funext i
            rw [Fin.fin_one_eq_zero i]
            exact (Finset.mem_filter.1 hz).2.2
          · intro hnot
            exfalso; apply hnot
            refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨fun i => ?_, rfl⟩⟩
            rw [Fin.fin_one_eq_zero i]; exact hxp
        · rw [ite_eq_right hxp]
          symm
          refine Finset.sum_eq_zero fun x0 _ => ?_
          rw [Finset.sum_eq_zero, mul_zero]
          intro z hz
          exfalso
          exact hxp ((Finset.mem_filter.1 hz).2.2 ▸ (Finset.mem_filter.1 hz).2.1 0)
      | succ k ihk =>
        intro tk yk xp
        dsimp [condSpatialMass]
        by_cases hxp : xp.1 = yk (Fin.last (k + 1))
        · rw [ite_eq_left hxp]
          simp_rw [ihk, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x0 _ => ?_
          simp_rw [mul_assoc, ← Finset.mul_sum]
          congr 1
          rw [Finset.sum_filter, ← Equiv.sum_comp (mkSnoc k), Fintype.sum_prod_type]
          have hinner (z' : Fin (k + 1) → SpatialConfig α L) :
              ∑ last : SpatialConfig α L,
                  (if (∀ i : Fin (k + 2), (mkSnoc k (z', last) i).1 = yk i) ∧
                      mkSnoc k (z', last) (Fin.last (k + 1)) = xp then
                    R.fddMass x0 tk (mkSnoc k (z', last))
                  else 0) =
                if (∀ i : Fin (k + 1), (z' i).1 = yk i.castSucc) then
                  R.fddMass x0 (fun i => tk i.castSucc) z' *
                    R.semigroup (tk (Fin.last (k + 1)) - tk (Fin.last k).castSucc)
                      (z' (Fin.last k)) xp
                else 0 := by
            rw [Finset.sum_eq_single xp]
            · have hcond_iff :
                  ((∀ i : Fin (k + 2), (mkSnoc k (z', xp) i).1 = yk i) ∧
                    mkSnoc k (z', xp) (Fin.last (k + 1)) = xp) ↔
                  (∀ i : Fin (k + 1), (z' i).1 = yk i.castSucc) := by
                constructor
                · intro h i
                  simpa [mkSnoc, Fin.snoc_castSucc] using h.1 i.castSucc
                · intro h
                  refine ⟨fun i => Fin.lastCases ?_ (fun j => ?_) i,
                    Fin.snoc_last (α := fun _ => SpatialConfig α L) _ _⟩
                  · simpa [mkSnoc, Fin.snoc_last] using hxp
                  · simpa [mkSnoc, Fin.snoc_castSucc] using h j
              by_cases hok : ∀ i : Fin (k + 1), (z' i).1 = yk i.castSucc
              · rw [ite_eq_left (hcond_iff.2 hok), ite_eq_left hok, fddMass_snoc]
                have hcs : (fun i : Fin (k + 1) => mkSnoc k (z', xp) i.castSucc) = z' :=
                  funext fun i => Fin.snoc_castSucc (α := fun _ => SpatialConfig α L) xp z' i
                have hlt : mkSnoc k (z', xp) (Fin.last (k + 1)) = xp :=
                  Fin.snoc_last (α := fun _ => SpatialConfig α L) xp z'
                have hlm : mkSnoc k (z', xp) (Fin.last k).castSucc = z' (Fin.last k) :=
                  Fin.snoc_castSucc (α := fun _ => SpatialConfig α L) xp z' (Fin.last k)
                rw [hcs, hlt, hlm]
              · rw [ite_eq_right (mt hcond_iff.1 hok), ite_eq_right hok]
            · intro last _ hne
              rw [ite_eq_right (fun h => hne (by simpa [mkSnoc, Fin.snoc_last] using h.2))]
            · intro h; exact (h (Finset.mem_univ xp)).elim
          simp_rw [hinner]
          rw [← Finset.sum_filter]
          have hfib := Finset.sum_fiberwise_of_maps_to
            (s := Finset.univ.filter fun z' : Fin (k + 1) → SpatialConfig α L =>
              ∀ i : Fin (k + 1), (z' i).1 = yk i.castSucc)
            (t := (Finset.univ : Finset (SpatialConfig α L)))
            (g := fun z' => z' (Fin.last k)) (fun _ _ => Finset.mem_univ _)
            (fun z' => R.fddMass x0 (fun i => tk i.castSucc) z' *
              R.semigroup (tk (Fin.last (k + 1)) - tk (Fin.last k).castSucc)
                (z' (Fin.last k)) xp)
          rw [← hfib]
          refine Finset.sum_congr rfl fun xprev _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr ?_ (fun z' hz' => ?_)
          · ext z'; simp [Finset.mem_filter]
          · rw [(Finset.mem_filter.1 hz').2]
        · rw [ite_eq_right hxp]
          symm
          refine Finset.sum_eq_zero fun x0 _ => ?_
          rw [Finset.sum_eq_zero, mul_zero]
          intro z hz
          exfalso
          exact hxp ((Finset.mem_filter.1 hz).2.2 ▸ (Finset.mem_filter.1 hz).2.1 (Fin.last _))
    rw [Finset.sum_congr rfl fun x _ => hcond_pt t y x, Finset.sum_comm]
    refine Finset.sum_congr rfl fun x0 _ => ?_
    rw [← Finset.mul_sum]
    congr 1
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := Finset.univ.filter fun z : Fin (m + 2) → SpatialConfig α L =>
        ∀ i : Fin (m + 2), (z i).1 = y i)
      (t := (Finset.univ : Finset (SpatialConfig α L)))
      (g := fun z => z (Fin.last (m + 1))) (fun _ _ => Finset.mem_univ _)
      (fun z => R.fddMass x0 t z)
    rw [← hfib]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr ?_ (fun _ _ => rfl)
    ext z; simp [Finset.mem_filter]

private theorem condSpatialMass_l1_tendsto_of_init
    (L : ℕ → ℕ) [∀ n, NeZero (L n)] (ν γ : ℕ → ℝ)
    (hL : Tendsto (fun n => (L n : ℝ)) atTop atTop)
    (hν : ∀ n, 0 < ν n) (hγ : ∀ n, 0 < γ n)
    (μ0 : ∀ n, SpatialConfig α (L n) → ℝ)
    (hμ0_t0 : ∀ {t0 : ℝ}, 0 ≤ t0 →
      Tendsto (fun n =>
        ∑ y : SpatialConfig α (L n),
          |∑ x0 : SpatialConfig α (L n), μ0 n x0 *
              (torus2CoalChain α (L n) (ν n) (γ n) (hν n).le (hγ n).le).semigroup
                (t0 * ((L n : ℝ) ^ 2 / γ n +
                  (L n : ℝ) ^ 2 * Real.log (L n : ℝ) / (Real.pi * ν n))) x0 y -
            ∑ σ : Finpartition (univ : Finset α),
              (partitionChain α).semigroup t0 ⊥ σ * fiberUnif (L n) σ y|)
        atTop (𝓝 0)) :
    let h (n : ℕ) := (L n : ℝ) ^ 2 / γ n + (L n : ℝ) ^ 2 * Real.log (L n : ℝ) / (Real.pi * ν n)
    ∀ {m : ℕ} (t : Fin (m + 1) → ℝ), Monotone t → (∀ i, 0 ≤ t i) →
      ∀ (y : Fin (m + 1) → Finpartition (univ : Finset α)),
        Tendsto (fun n =>
          ∑ x : SpatialConfig α (L n),
            |condSpatialMass (hν n).le (hγ n).le (μ0 n) (fun i => t i * h n) y x -
              (partitionChain α).fddMass ⊥ t y * fiberUnif (L n) (y (Fin.last m)) x|)
          atTop (𝓝 0) := by
  intro h m
  induction m with
  | zero =>
    intro t _ ht0 y
    have hbase := hμ0_t0 (ht0 0)
    refine squeeze_zero' (Eventually.of_forall fun n => Finset.sum_nonneg fun _ _ => abs_nonneg _)
      (Eventually.of_forall fun n => ?_) hbase
    have hle (x : SpatialConfig α (L n)) :
        |condSpatialMass (hν n).le (hγ n).le (μ0 n) (fun i => t i * h n) y x -
          (partitionChain α).fddMass ⊥ t y * fiberUnif (L n) (y 0) x| ≤
        |∑ x0 : SpatialConfig α (L n), μ0 n x0 *
            (torus2CoalChain α (L n) (ν n) (γ n) (hν n).le (hγ n).le).semigroup (t 0 * h n) x0 x -
          ∑ σ : Finpartition (univ : Finset α),
            (partitionChain α).semigroup (t 0) ⊥ σ * fiberUnif (L n) σ x| := by
      dsimp [condSpatialMass]
      by_cases hx : x.1 = y 0
      · rw [ite_eq_left hx]
        have hsum_σ : ∑ σ : Finpartition (univ : Finset α),
            (partitionChain α).semigroup (t 0) ⊥ σ * fiberUnif (L n) σ x =
          (partitionChain α).fddMass ⊥ t y * fiberUnif (L n) (y 0) x := by
          rw [Finset.sum_eq_single (y 0)]
          · rw [fddMass_one]
          · intro σ _ hσ
            rw [fiberUnif, ite_eq_right (hx.symm ▸ hσ.symm), mul_zero]
          · intro hnot; exact (hnot (Finset.mem_univ _)).elim
        rw [hsum_σ]
      · rw [ite_eq_right hx, fiberUnif, ite_eq_right hx, mul_zero, sub_self, abs_zero]
        exact abs_nonneg _
    exact Finset.sum_le_sum fun x _ => hle x
  | succ m ih =>
    intro t ht_mono ht0 y
    let t' : Fin (m + 1) → ℝ := fun i => t i.castSucc
    let y' : Fin (m + 1) → Finpartition (univ : Finset α) := fun i => y i.castSucc
    let Δt : ℝ := t (Fin.last (m + 1)) - t (Fin.last m).castSucc
    have hΔt_nn : 0 ≤ Δt := sub_nonneg.2 (ht_mono (Fin.le_last _))
    have hih := ih t' (fun i j hij => ht_mono (Fin.castSucc_le_castSucc_iff.2 hij))
      (fun i => ht0 i.castSucc) y'
    have hstep := torus2Coal_l1_tendsto_kingman L ν γ hL hν hγ hΔt_nn (y (Fin.last m).castSucc)
    have hhh : ∀ᶠ n in atTop, 0 ≤ Δt * h n := by
      filter_upwards [hL.eventually_gt_atTop 2] with n hn
      have hLpos : (0 : ℝ) < (L n : ℝ) := by linarith
      have hlog : 0 < Real.log (L n : ℝ) := Real.log_pos (by linarith)
      have hh0 : 0 ≤ h n := by
        dsimp [h]
        exact add_nonneg (div_nonneg (sq_nonneg _) (hγ n).le)
          (div_nonneg (mul_nonneg (sq_nonneg _) hlog.le) (mul_nonneg Real.pi_pos.le (hν n).le))
      exact mul_nonneg hΔt_nn hh0
    have hfdd_nn : 0 ≤ (partitionChain α).fddMass ⊥ t' y' := by
      simp only [RateChain.fddMass]
      refine Finset.prod_nonneg fun i _ => ?_
      refine (partitionChain α).semigroup_nonneg ?_ _ _
      cases i using Fin.cases with
      | zero => simpa [t'] using ht0 0
      | succ j =>
        have h1 : (j.succ : Fin (m + 1)).castSucc = j.castSucc.succ := by ext; simp
        rw [h1, Fin.cons_succ]
        exact sub_nonneg.2 (ht_mono (Fin.castSucc_le_castSucc_iff.2 (Fin.castSucc_le_succ j)))
    have hfdd_rec : (partitionChain α).fddMass ⊥ t y =
        (partitionChain α).fddMass ⊥ t' y' *
          (partitionChain α).semigroup Δt (y (Fin.last m).castSucc) (y (Fin.last (m + 1))) :=
      fddMass_snoc (partitionChain α) ⊥ t y
    refine squeeze_zero' (Eventually.of_forall fun n => Finset.sum_nonneg fun _ _ => abs_nonneg _)
      ?_ (by simpa using hih.add (hstep.const_mul ((partitionChain α).fddMass ⊥ t' y')))
    filter_upwards [hhh] with n hΔhn
    let R := torus2CoalChain α (L n) (ν n) (γ n) (hν n).le (hγ n).le
    have hsub_t : t (Fin.last (m + 1)) * h n - t (Fin.last m).castSucc * h n = Δt * h n := by
      dsimp [Δt]; ring
    have hle_x (x : SpatialConfig α (L n)) :
        |condSpatialMass (hν n).le (hγ n).le (μ0 n) (fun i => t i * h n) y x -
          (partitionChain α).fddMass ⊥ t y * fiberUnif (L n) (y (Fin.last (m + 1))) x| ≤
        |∑ xprev, condSpatialMass (hν n).le (hγ n).le (μ0 n) (fun i => t' i * h n) y' xprev *
            R.semigroup (Δt * h n) xprev x -
          (partitionChain α).fddMass ⊥ t' y' *
            ∑ σ, (partitionChain α).semigroup Δt (y (Fin.last m).castSucc) σ *
              fiberUnif (L n) σ x| := by
      dsimp [condSpatialMass]
      by_cases hx : x.1 = y (Fin.last (m + 1))
      · rw [ite_eq_left hx, hsub_t]
        have hsum_σ :
            (partitionChain α).fddMass ⊥ t' y' *
              ∑ σ, (partitionChain α).semigroup Δt (y (Fin.last m).castSucc) σ *
                fiberUnif (L n) σ x =
            (partitionChain α).fddMass ⊥ t y * fiberUnif (L n) (y (Fin.last (m + 1))) x := by
          rw [Finset.sum_eq_single (y (Fin.last (m + 1)))]
          · rw [hfdd_rec]; ring
          · intro σ _ hσ
            rw [fiberUnif, ite_eq_right (hx.symm ▸ hσ.symm), mul_zero]
          · intro hnot; exact (hnot (Finset.mem_univ _)).elim
        rw [hsum_σ]
      · rw [ite_eq_right hx, fiberUnif, ite_eq_right hx, mul_zero, sub_self, abs_zero]
        exact abs_nonneg _
    refine (Finset.sum_le_sum fun x _ => hle_x x).trans ?_
    let u1 := condSpatialMass (hν n).le (hγ n).le (μ0 n) (fun i => t' i * h n) y'
    let v1 : SpatialConfig α (L n) → ℝ := fun xp =>
      (partitionChain α).fddMass ⊥ t' y' * fiberUnif (L n) (y' (Fin.last m)) xp
    have htri :
        ∑ x : SpatialConfig α (L n),
            |∑ xp, u1 xp * R.semigroup (Δt * h n) xp x -
              (partitionChain α).fddMass ⊥ t' y' *
                ∑ σ, (partitionChain α).semigroup Δt (y (Fin.last m).castSucc) σ *
                  fiberUnif (L n) σ x| ≤
          ∑ x : SpatialConfig α (L n),
            |∑ xp, u1 xp * R.semigroup (Δt * h n) xp x -
              ∑ xp, v1 xp * R.semigroup (Δt * h n) xp x| +
          ∑ x : SpatialConfig α (L n),
            |∑ xp, v1 xp * R.semigroup (Δt * h n) xp x -
              (partitionChain α).fddMass ⊥ t' y' *
                ∑ σ, (partitionChain α).semigroup Δt (y (Fin.last m).castSucc) σ *
                  fiberUnif (L n) σ x| := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun x _ => abs_sub_le _ _ _
    refine htri.trans (add_le_add ?_ ?_)
    · exact stochastic_l1_contraction (R.semigroup (Δt * h n))
        (R.semigroup_nonneg hΔhn) (R.semigroup_row_sum (Δt * h n)) u1 v1
    · have hfactor (x : SpatialConfig α (L n)) :
          |∑ xp, v1 xp * R.semigroup (Δt * h n) xp x -
            (partitionChain α).fddMass ⊥ t' y' *
              ∑ σ, (partitionChain α).semigroup Δt (y (Fin.last m).castSucc) σ *
                fiberUnif (L n) σ x| =
          (partitionChain α).fddMass ⊥ t' y' *
            |∑ xp, fiberUnif (L n) (y (Fin.last m).castSucc) xp * R.semigroup (Δt * h n) xp x -
              ∑ σ, (partitionChain α).semigroup Δt (y (Fin.last m).castSucc) σ *
                fiberUnif (L n) σ x| := by
        dsimp [v1, y']
        rw [Finset.sum_congr rfl fun xp _ => mul_assoc _ _ _, ← Finset.mul_sum, ← mul_sub,
          abs_mul, abs_of_nonneg hfdd_nn]
      rw [Finset.sum_congr rfl fun x _ => hfactor x, ← Finset.mul_sum]

/-- Source: berestycki2009, sec. 5.4, Thm. 5.8, pp. 143–144. -/
theorem torus2Coal_uniform_fdd_tendsto
    (L : ℕ → ℕ) [∀ n, NeZero (L n)] (ν γ : ℕ → ℝ)
    (hL : Tendsto (fun n => (L n : ℝ)) atTop atTop)
    (hν : ∀ n, 0 < ν n) (hγ : ∀ n, 0 < γ n)
    {m : ℕ} (t : Fin (m + 1) → ℝ) (ht_mono : Monotone t) (ht0 : ∀ i, 0 ≤ t i)
    (y : Fin (m + 1) → Finpartition (univ : Finset α)) :
    let h (n : ℕ) := (L n : ℝ) ^ 2 / γ n + (L n : ℝ) ^ 2 * Real.log (L n : ℝ) / (Real.pi * ν n)
    Tendsto (fun n =>
      ∑ x0 : SpatialConfig α (L n), fiberUnif (L n) ⊥ x0 *
        ∑ z : Fin (m + 1) → SpatialConfig α (L n) with (∀ i, (z i).1 = y i),
          (torus2CoalChain α (L n) (ν n) (γ n) (hν n).le (hγ n).le).fddMass
            x0 (fun i => t i * h n) z)
      atTop (𝓝 ((partitionChain α).fddMass ⊥ t y)) := by
  intro h
  have hl1 := condSpatialMass_l1_tendsto_of_init L ν γ hL hν hγ
    (fun n => fiberUnif (L n) ⊥)
    (fun {t0} ht0' => torus2Coal_l1_tendsto_kingman L ν γ hL hν hγ ht0' ⊥)
    t ht_mono ht0 y
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hl1
  rw [Real.norm_eq_abs, ← sum_condSpatialMass_eq_fddMass (hν n).le (hγ n).le (fiberUnif (L n) ⊥)]
  have hsum_unif : ∑ x : SpatialConfig α (L n),
      (partitionChain α).fddMass ⊥ t y * fiberUnif (L n) (y (Fin.last m)) x =
      (partitionChain α).fddMass ⊥ t y := by
    rw [← Finset.mul_sum]
    have hu : ∑ x : SpatialConfig α (L n), fiberUnif (L n) (y (Fin.last m)) x = 1 := by
      rw [Fintype.sum_sigma, Finset.sum_eq_single (y (Fin.last m))]
      · have hLpos : (0 : ℝ) < (L n : ℝ) ^ 2 := by
          have : (0 : ℝ) < L n := Nat.cast_pos.2 (NeZero.pos (L n))
          positivity
        have hcardT : Fintype.card (FiniteTorus 2 (L n)) = (L n) ^ 2 := by
          simp [FiniteTorus, ZMod.card]
        rw [Finset.sum_congr rfl fun _ _ => by rw [fiberUnif, ite_eq_left rfl]]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_coe, hcardT,
          nsmul_eq_mul, Nat.cast_pow, Nat.cast_pow, mul_comm, ← mul_pow,
          inv_mul_cancel₀ hLpos.ne', one_pow]
      · intro σ _ hσ
        refine Finset.sum_eq_zero fun _ _ => by rw [fiberUnif, ite_eq_right hσ]
      · intro hnot; exact (hnot (Finset.mem_univ _)).elim
    rw [hu, mul_one]
  conv_lhs => rw [← hsum_unif, ← Finset.sum_sub_distrib]
  exact Finset.abs_sum_le_sum_abs _ _

private theorem fddMass_all_zero {S : Type*} [Fintype S] [DecidableEq S]
    (R : RateChain S) (x0 : S) {m : ℕ} (t : Fin (m + 1) → ℝ) (ht : ∀ i, t i = 0)
    (z : Fin (m + 1) → S) :
    R.fddMass x0 t z = if z = fun _ => x0 then 1 else 0 := by
  simp only [RateChain.fddMass]
  have hprev_t (i : Fin (m + 1)) : (Fin.cons 0 t : Fin (m + 2) → ℝ) i.castSucc = 0 := by
    cases i using Fin.cases with
    | zero => rfl
    | succ j =>
      have h1 : (j.succ : Fin (m + 1)).castSucc = j.castSucc.succ := by ext; simp
      rw [h1, Fin.cons_succ, ht]
  by_cases hzeq : z = fun _ => x0
  · subst hzeq
    rw [ite_eq_left rfl]
    refine Finset.prod_eq_one fun i _ => ?_
    rw [ht i, hprev_t i, sub_self, R.semigroup_zero]
    have hprev_x : (Fin.cons x0 (fun _ : Fin (m + 1) => x0) : Fin (m + 2) → S) i.castSucc = x0 := by
      cases i using Fin.cases with
      | zero => rfl
      | succ j =>
        have h1 : (j.succ : Fin (m + 1)).castSucc = j.castSucc.succ := by ext; simp
        rw [h1, Fin.cons_succ]
    rw [hprev_x, Matrix.one_apply_eq]
  · rw [ite_eq_right hzeq]
    obtain ⟨i, hi⟩ : ∃ i, z i ≠ x0 := by
      by_contra hall
      push Not at hall
      exact hzeq (funext hall)
    let P : ℕ → Prop := fun k => ∃ hk : k < m + 1, z ⟨k, hk⟩ ≠ x0
    have hP : ∃ k, P k := ⟨i.1, i.2, hi⟩
    let k0 := Nat.find hP
    obtain ⟨hk0, hne0⟩ := Nat.find_spec hP
    refine Finset.prod_eq_zero (Finset.mem_univ ⟨k0, hk0⟩) ?_
    rw [ht ⟨k0, hk0⟩, hprev_t ⟨k0, hk0⟩, sub_self, R.semigroup_zero, Matrix.one_apply_ne]
    rcases Nat.eq_zero_or_pos k0 with hk0_eq | hk0_pos
    · have h0 : (⟨k0, hk0⟩ : Fin (m + 1)) = 0 := Fin.ext hk0_eq
      have hne0' : z 0 ≠ x0 := by rwa [← h0]
      rw [h0]
      exact hne0'.symm
    · have hr_lt : k0 - 1 < m + 1 := by omega
      have hnotP := Nat.find_min hP (by omega : k0 - 1 < k0)
      have hr_eq : z ⟨k0 - 1, hr_lt⟩ = x0 := by by_contra hne'; exact hnotP ⟨hr_lt, hne'⟩
      have hmk : (⟨k0, hk0⟩ : Fin (m + 1)).castSucc = (⟨k0 - 1, hr_lt⟩ : Fin (m + 1)).succ := by
        ext; simp only [Fin.val_castSucc, Fin.val_succ]; omega
      rw [hmk, Fin.cons_succ, hr_eq]
      exact hne0.symm

private theorem fddMass_zero_prefix {S : Type*} [Fintype S] [DecidableEq S]
    (R : RateChain S) (x0 : S) {m k0 r : ℕ} (hkr : k0 + r = m)
    (t : Fin (m + 1) → ℝ) (ht0 : ∀ i : Fin (m + 1), i.1 < k0 → t i = 0)
    (z : Fin (m + 1) → S) :
    R.fddMass x0 t z =
      if ∀ i : Fin (m + 1), i.1 < k0 → z i = x0 then
        R.fddMass x0 (fun j : Fin (r + 1) => t ⟨k0 + j.1, by omega⟩)
          (fun j : Fin (r + 1) => z ⟨k0 + j.1, by omega⟩)
      else 0 := by
  by_cases hz0 : ∀ i : Fin (m + 1), i.1 < k0 → z i = x0
  · rw [ite_eq_left hz0]
    simp only [RateChain.fddMass]
    have hsplit : (Finset.univ : Finset (Fin (m + 1))) =
        (Finset.univ.filter fun i : Fin (m + 1) => i.1 < k0) ∪
        (Finset.univ.filter fun i : Fin (m + 1) => ¬ i.1 < k0) := by
      ext i
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
      exact Classical.em (i.1 < k0)
    have hdisj : Disjoint (Finset.univ.filter fun i : Fin (m + 1) => i.1 < k0)
        (Finset.univ.filter fun i : Fin (m + 1) => ¬ i.1 < k0) := by
      rw [Finset.disjoint_left]
      intro i h1 h2
      exact (Finset.mem_filter.1 h2).2 (Finset.mem_filter.1 h1).2
    rw [hsplit, Finset.prod_union hdisj]
    have hleft_one :
        ∏ i ∈ Finset.univ.filter (fun i : Fin (m + 1) => i.1 < k0),
          R.semigroup (t i - (Fin.cons 0 t : Fin (m + 2) → ℝ) i.castSucc)
            ((Fin.cons x0 z : Fin (m + 2) → S) i.castSucc) (z i) = 1 := by
      refine Finset.prod_eq_one fun i hi => ?_
      have hik : i.1 < k0 := (Finset.mem_filter.1 hi).2
      have hprev_t : (Fin.cons 0 t : Fin (m + 2) → ℝ) i.castSucc = 0 := by
        cases i using Fin.cases with
        | zero => rfl
        | succ j =>
          have h1 : (j.succ : Fin (m + 1)).castSucc = j.castSucc.succ := by ext; simp
          have hjk : j.castSucc.1 < k0 := by
            simp only [Fin.val_castSucc, Fin.val_succ] at hik ⊢; omega
          rw [h1, Fin.cons_succ, ht0 j.castSucc hjk]
      have hprev_z : (Fin.cons x0 z : Fin (m + 2) → S) i.castSucc = x0 := by
        cases i using Fin.cases with
        | zero => rfl
        | succ j =>
          have h1 : (j.succ : Fin (m + 1)).castSucc = j.castSucc.succ := by ext; simp
          have hjk : j.castSucc.1 < k0 := by
            simp only [Fin.val_castSucc, Fin.val_succ] at hik ⊢; omega
          rw [h1, Fin.cons_succ, hz0 j.castSucc hjk]
      rw [ht0 i hik, hprev_t, sub_self, hprev_z, hz0 i hik, R.semigroup_zero, Matrix.one_apply_eq]
    rw [hleft_one, one_mul]
    refine Finset.prod_bij (fun i hi => ⟨i.1 - k0, by have := i.2; omega⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun a ha b hb heq => by
        have ha' := (Finset.mem_filter.1 ha).2
        have hb' := (Finset.mem_filter.1 hb).2
        have hval := congrArg Fin.val heq
        dsimp at hval
        exact Fin.ext (by omega))
      (fun j _ => ⟨⟨k0 + j.1, by have := j.2; omega⟩,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, by dsimp only; omega⟩, by ext; simp⟩)
      (fun i hi => ?_)
    have hik : ¬ i.1 < k0 := (Finset.mem_filter.1 hi).2
    have hi_eq : (⟨k0 + (i.1 - k0), by have := i.2; omega⟩ : Fin (m + 1)) = i :=
      Fin.ext (by dsimp only; omega)
    rw [hi_eq]
    by_cases heq0 : i.1 = k0
    · have hj0 : (⟨i.1 - k0, by have := i.2; omega⟩ : Fin (r + 1)) = 0 :=
        Fin.ext (by simp only [Fin.val_zero]; omega)
      rw [hj0]
      have hprev_t : (Fin.cons 0 t : Fin (m + 2) → ℝ) i.castSucc = 0 := by
        cases i using Fin.cases with
        | zero => rfl
        | succ j =>
          have h1 : (j.succ : Fin (m + 1)).castSucc = j.castSucc.succ := by ext; simp
          have hjk : j.castSucc.1 < k0 := by
            simp only [Fin.val_castSucc, Fin.val_succ] at heq0 ⊢; omega
          rw [h1, Fin.cons_succ, ht0 j.castSucc hjk]
      have hprev_z : (Fin.cons x0 z : Fin (m + 2) → S) i.castSucc = x0 := by
        cases i using Fin.cases with
        | zero => rfl
        | succ j =>
          have h1 : (j.succ : Fin (m + 1)).castSucc = j.castSucc.succ := by ext; simp
          have hjk : j.castSucc.1 < k0 := by
            simp only [Fin.val_castSucc, Fin.val_succ] at heq0 ⊢; omega
          rw [h1, Fin.cons_succ, hz0 j.castSucc hjk]
      rw [hprev_t, hprev_z]
      rfl
    · have hgt : k0 < i.1 := by omega
      let s : Fin r := ⟨i.1 - k0 - 1, by have := i.2; omega⟩
      have hj_cs : (⟨i.1 - k0, by have := i.2; omega⟩ : Fin (r + 1)).castSucc = s.castSucc.succ :=
        Fin.ext (by dsimp [s]; omega)
      have hi_cs : i.castSucc = (⟨i.1 - 1, by have := i.2; omega⟩ : Fin (m + 1)).succ :=
        Fin.ext (by simp only [Fin.val_castSucc, Fin.val_succ]; omega)
      have hidx_eq : (⟨k0 + s.castSucc.1, by have := s.2; omega⟩ : Fin (m + 1)) =
          ⟨i.1 - 1, by have := i.2; omega⟩ :=
        Fin.ext (by dsimp [s]; omega)
      rw [hj_cs, hi_cs, Fin.cons_succ, Fin.cons_succ, Fin.cons_succ, Fin.cons_succ, hidx_eq]
  · rw [ite_eq_right hz0]
    push Not at hz0
    obtain ⟨i, hik, hi_ne⟩ := hz0
    let Q : ℕ → Prop := fun j => ∃ hj : j < k0, z ⟨j, by omega⟩ ≠ x0
    have hQ : ∃ j, Q j := ⟨i.1, hik, hi_ne⟩
    let j0 := Nat.find hQ
    obtain ⟨hj0, hne0⟩ := Nat.find_spec hQ
    let jFin : Fin (m + 1) := ⟨j0, by omega⟩
    simp only [RateChain.fddMass]
    refine Finset.prod_eq_zero (Finset.mem_univ jFin) ?_
    have hprev_t : (Fin.cons 0 t : Fin (m + 2) → ℝ) jFin.castSucc = 0 := by
      rcases Nat.eq_zero_or_pos j0 with hj0_eq | hj0_pos
      · have h0 : jFin = 0 := Fin.ext hj0_eq
        rw [h0]; rfl
      · have hmk : jFin.castSucc = (⟨j0 - 1, by omega⟩ : Fin (m + 1)).succ := by
          ext; simp only [jFin, Fin.val_castSucc, Fin.val_succ]; omega
        rw [hmk, Fin.cons_succ, ht0 ⟨j0 - 1, by omega⟩ (by dsimp only; omega)]
    rw [ht0 jFin hj0, hprev_t, sub_self, R.semigroup_zero, Matrix.one_apply_ne]
    rcases Nat.eq_zero_or_pos j0 with hj0_eq | hj0_pos
    · have h0 : jFin = 0 := Fin.ext hj0_eq
      have hne0' : z 0 ≠ x0 := by rwa [← h0]
      rw [h0]
      exact hne0'.symm
    · have hnotQ := Nat.find_min hQ (by omega : j0 - 1 < j0)
      have hs_lt : j0 - 1 < k0 := by omega
      have hs_eq : z ⟨j0 - 1, by omega⟩ = x0 := by by_contra hne'; exact hnotQ ⟨hs_lt, hne'⟩
      have hmk : jFin.castSucc = (⟨j0 - 1, by omega⟩ : Fin (m + 1)).succ := by
        ext; simp only [jFin, Fin.val_castSucc, Fin.val_succ]; omega
      rw [hmk, Fin.cons_succ, hs_eq]
      exact hne0.symm

/-- Source: berestycki2009, sec. 5.4, Thm. 5.8, pp. 143–144. -/
theorem torus2Coal_macroscopic_fdd_tendsto
    (L : ℕ → ℕ) [∀ n, NeZero (L n)] (ν γ : ℕ → ℝ)
    (hL : Tendsto (fun n => (L n : ℝ)) atTop atTop)
    (hν : ∀ n, 0 < ν n) (hγ : ∀ n, 0 < γ n)
    {c : ℝ} (hc : 0 < c)
    (f : ∀ n, ((⊥ : Finpartition (univ : Finset α)).parts → FiniteTorus 2 (L n)))
    (hf : ∀ a b : (⊥ : Finpartition (univ : Finset α)).parts, a ≠ b →
      ∀ᶠ n in atTop, c * (L n : ℝ) ≤
        (max (torusDist (L n) ((f n a - f n b) 0)) (torusDist (L n) ((f n a - f n b) 1)) : ℝ))
    {m : ℕ} (t : Fin (m + 1) → ℝ) (ht_mono : Monotone t) (ht0 : ∀ i, 0 ≤ t i)
    (y : Fin (m + 1) → Finpartition (univ : Finset α)) :
    let h (n : ℕ) := (L n : ℝ) ^ 2 / γ n + (L n : ℝ) ^ 2 * Real.log (L n : ℝ) / (Real.pi * ν n)
    Tendsto (fun n =>
      ∑ z : Fin (m + 1) → SpatialConfig α (L n) with (∀ i, (z i).1 = y i),
        (torus2CoalChain α (L n) (ν n) (γ n) (hν n).le (hγ n).le).fddMass
          ⟨⊥, f n⟩ (fun i => t i * h n) z)
      atTop (𝓝 ((partitionChain α).fddMass ⊥ t y)) := by
  intro h
  by_cases hall0 : ∀ i : Fin (m + 1), t i = 0
  · have hlhs (n : ℕ) :
        ∑ z : Fin (m + 1) → SpatialConfig α (L n) with (∀ i, (z i).1 = y i),
          (torus2CoalChain α (L n) (ν n) (γ n) (hν n).le (hγ n).le).fddMass
            ⟨⊥, f n⟩ (fun i => t i * h n) z =
        if ∀ i, y i = ⊥ then 1 else 0 := by
      let R := torus2CoalChain α (L n) (ν n) (γ n) (hν n).le (hγ n).le
      let z0 : Fin (m + 1) → SpatialConfig α (L n) := fun _ => ⟨⊥, f n⟩
      have hfdd_val (z : Fin (m + 1) → SpatialConfig α (L n)) :
          R.fddMass ⟨⊥, f n⟩ (fun i => t i * h n) z = if z = z0 then 1 else 0 :=
        fddMass_all_zero R ⟨⊥, f n⟩ (fun i => t i * h n) (fun i => by rw [hall0 i, zero_mul]) z
      rw [Finset.sum_congr rfl fun z _ => hfdd_val z]
      by_cases hy : ∀ i, y i = ⊥
      · rw [ite_eq_left hy, Finset.sum_eq_single z0]
        · rw [ite_eq_left rfl]
        · intro z _ hne; exact ite_eq_right hne
        · intro hnot
          exfalso; apply hnot
          refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun i => ?_⟩
          rw [hy i]
      · rw [ite_eq_right hy]
        refine Finset.sum_eq_zero fun z hz => ?_
        rw [ite_eq_right]
        intro hzeq
        apply hy
        intro i
        have h1 := (Finset.mem_filter.1 hz).2 i
        rw [hzeq] at h1
        exact h1.symm
    have hrhs : (partitionChain α).fddMass ⊥ t y = if ∀ i, y i = ⊥ then 1 else 0 := by
      rw [fddMass_all_zero (partitionChain α) ⊥ t hall0 y]
      have hiff : (y = fun _ => ⊥) ↔ ∀ i, y i = ⊥ := ⟨fun h i => congrFun h i, fun h => funext h⟩
      by_cases hy : ∀ i, y i = ⊥
      · rw [ite_eq_left (hiff.2 hy), ite_eq_left hy]
      · rw [ite_eq_right (mt hiff.1 hy), ite_eq_right hy]
    simp_rw [hlhs, hrhs]
    exact tendsto_const_nhds
  · push Not at hall0
    obtain ⟨i0, hi0⟩ := hall0
    let P : ℕ → Prop := fun k => ∃ hk : k < m + 1, 0 < t ⟨k, hk⟩
    have hP : ∃ k, P k := ⟨i0.1, i0.2, lt_of_le_of_ne (ht0 i0) (Ne.symm hi0)⟩
    let k0 : ℕ := Nat.find hP
    obtain ⟨hk0, hk0_pos⟩ := Nat.find_spec hP
    have hbefore0 : ∀ i : Fin (m + 1), i.1 < k0 → t i = 0 := by
      intro i hi
      by_contra hne
      exact Nat.find_min hP hi ⟨i.2, lt_of_le_of_ne (ht0 i) (Ne.symm hne)⟩
    let r : ℕ := m - k0
    have hkr : k0 + r = m := Nat.add_sub_of_le (Nat.le_of_lt_succ hk0)
    let tShift : Fin (r + 1) → ℝ := fun j => t ⟨k0 + j.1, by have := j.2; omega⟩
    let yShift : Fin (r + 1) → Finpartition (univ : Finset α) :=
      fun j => y ⟨k0 + j.1, by have := j.2; omega⟩
    have htShift_mono : Monotone tShift := fun a b hab =>
      ht_mono (Fin.mk_le_mk.2 (Nat.add_le_add_left hab k0))
    have htShift_nn : ∀ j, 0 ≤ tShift j := fun j => ht0 _
    have htShift_pos : ∀ j, 0 < tShift j := fun j =>
      hk0_pos.trans_le (ht_mono (Fin.mk_le_mk.2 (Nat.le_add_right k0 j.1)))
    have hstep_pos :
        Tendsto (fun n =>
          ∑ z : Fin (r + 1) → SpatialConfig α (L n) with (∀ j, (z j).1 = yShift j),
            (torus2CoalChain α (L n) (ν n) (γ n) (hν n).le (hγ n).le).fddMass
              ⟨⊥, f n⟩ (fun j => tShift j * h n) z)
          atTop (𝓝 ((partitionChain α).fddMass ⊥ tShift yShift)) := by
      let δx (n : ℕ) (x : SpatialConfig α (L n)) : ℝ := if x = ⟨⊥, f n⟩ then 1 else 0
      have hinit :
          Tendsto (fun n =>
            ∑ y' : SpatialConfig α (L n),
              |∑ x0, δx n x0 *
                  (torus2CoalChain α (L n) (ν n) (γ n) (hν n).le (hγ n).le).semigroup
                    (tShift 0 * h n) x0 y' -
                ∑ σ : Finpartition (univ : Finset α),
                  (partitionChain α).semigroup (tShift 0) ⊥ σ * fiberUnif (L n) σ y'|)
            atTop (𝓝 0) := by
        have hpos := torus2Coal_macroscopic_posTime_l1_tendsto L ν γ hL hν hγ hc f hf
          (htShift_pos 0)
        refine hpos.congr fun n => Finset.sum_congr rfl fun y' _ => ?_
        have hsum1 : ∑ x0 : SpatialConfig α (L n), δx n x0 *
            (torus2CoalChain α (L n) (ν n) (γ n) (hν n).le (hγ n).le).semigroup
              (tShift 0 * h n) x0 y' =
            (torus2CoalChain α (L n) (ν n) (γ n) (hν n).le (hγ n).le).semigroup
              (tShift 0 * h n) ⟨⊥, f n⟩ y' := by
          simp [δx]
        rw [hsum1]
      have hl1 :
          Tendsto (fun n =>
            ∑ x : SpatialConfig α (L n),
              |condSpatialMass (hν n).le (hγ n).le (δx n) (fun j => tShift j * h n) yShift x -
                (partitionChain α).fddMass ⊥ tShift yShift *
                  fiberUnif (L n) (yShift (Fin.last r)) x|)
            atTop (𝓝 0) := by
        have hbase : Tendsto (fun n =>
            ∑ x : SpatialConfig α (L n),
              |condSpatialMass (hν n).le (hγ n).le (δx n) (fun _ : Fin 1 => tShift 0 * h n)
                  (fun _ => yShift 0) x -
                (partitionChain α).fddMass ⊥ (fun _ : Fin 1 => tShift 0) (fun _ => yShift 0) *
                  fiberUnif (L n) (yShift 0) x|) atTop (𝓝 0) := by
          refine squeeze_zero'
            (Eventually.of_forall fun n => Finset.sum_nonneg fun _ _ => abs_nonneg _)
            (Eventually.of_forall fun n => ?_) hinit
          refine Finset.sum_le_sum fun x _ => ?_
          dsimp [condSpatialMass]
          by_cases hx : x.1 = yShift 0
          · rw [ite_eq_left hx]
            have hsum_σ : ∑ σ : Finpartition (univ : Finset α),
                (partitionChain α).semigroup (tShift 0) ⊥ σ * fiberUnif (L n) σ x =
              (partitionChain α).fddMass ⊥ (fun _ : Fin 1 => tShift 0) (fun _ => yShift 0) *
                fiberUnif (L n) (yShift 0) x := by
              rw [Finset.sum_eq_single (yShift 0)]
              · rw [fddMass_one]
              · intro σ _ hσ
                rw [fiberUnif, ite_eq_right (hx.symm ▸ hσ.symm), mul_zero]
              · intro hnot; exact (hnot (Finset.mem_univ _)).elim
            rw [hsum_σ]
          · rw [ite_eq_right hx, fiberUnif, ite_eq_right hx, mul_zero, sub_self, abs_zero]
            exact abs_nonneg _
        have hind : ∀ (q : ℕ) (hq : q ≤ r),
            let tq : Fin (q + 1) → ℝ := fun j => tShift ⟨j.1, by have := j.2; omega⟩
            let yq : Fin (q + 1) → Finpartition (univ : Finset α) :=
              fun j => yShift ⟨j.1, by have := j.2; omega⟩
            Tendsto (fun n =>
              ∑ x : SpatialConfig α (L n),
                |condSpatialMass (hν n).le (hγ n).le (δx n) (fun j => tq j * h n) yq x -
                  (partitionChain α).fddMass ⊥ tq yq * fiberUnif (L n) (yq (Fin.last q)) x|)
              atTop (𝓝 0) := by
          intro q
          induction q with
          | zero =>
            intro _
            simpa [Fin.eq_zero] using hbase
          | succ q ihq =>
            intro hq
            have hih := ihq (Nat.le_of_succ_le hq)
            let tq : Fin (q + 2) → ℝ := fun j => tShift ⟨j.1, by have := j.2; omega⟩
            let yq : Fin (q + 2) → Finpartition (univ : Finset α) :=
              fun j => yShift ⟨j.1, by have := j.2; omega⟩
            let tq' : Fin (q + 1) → ℝ := fun j => tq j.castSucc
            let yq' : Fin (q + 1) → Finpartition (univ : Finset α) := fun j => yq j.castSucc
            let Δt : ℝ := tq (Fin.last (q + 1)) - tq (Fin.last q).castSucc
            have hΔt_nn : 0 ≤ Δt := sub_nonneg.2 (htShift_mono (Fin.mk_le_mk.2 (by
              simp only [Fin.val_last, Fin.val_castSucc]; omega)))
            have hstep := torus2Coal_l1_tendsto_kingman L ν γ hL hν hγ hΔt_nn
              (yq (Fin.last q).castSucc)
            have hhh : ∀ᶠ n in atTop, 0 ≤ Δt * h n := by
              filter_upwards [hL.eventually_gt_atTop 2] with n hn
              have hLpos : (0 : ℝ) < (L n : ℝ) := by linarith
              have hlog : 0 < Real.log (L n : ℝ) := Real.log_pos (by linarith)
              have hh0 : 0 ≤ h n := by
                dsimp [h]
                exact add_nonneg (div_nonneg (sq_nonneg _) (hγ n).le)
                  (div_nonneg (mul_nonneg (sq_nonneg _) hlog.le)
                    (mul_nonneg Real.pi_pos.le (hν n).le))
              exact mul_nonneg hΔt_nn hh0
            have hfdd_nn : 0 ≤ (partitionChain α).fddMass ⊥ tq' yq' := by
              simp only [RateChain.fddMass]
              refine Finset.prod_nonneg fun i _ => (partitionChain α).semigroup_nonneg ?_ _ _
              cases i using Fin.cases with
              | zero => simpa [tq'] using htShift_nn _
              | succ j =>
                have h1 : (j.succ : Fin (q + 1)).castSucc = j.castSucc.succ := by ext; simp
                rw [h1, Fin.cons_succ]
                exact sub_nonneg.2 (htShift_mono (Fin.mk_le_mk.2 (by
                  simp only [Fin.val_castSucc, Fin.val_succ]; omega)))
            have hfdd_rec : (partitionChain α).fddMass ⊥ tq yq =
                (partitionChain α).fddMass ⊥ tq' yq' *
                  (partitionChain α).semigroup Δt (yq (Fin.last q).castSucc)
                    (yq (Fin.last (q + 1))) :=
              fddMass_snoc (partitionChain α) ⊥ tq yq
            refine squeeze_zero'
              (Eventually.of_forall fun n => Finset.sum_nonneg fun _ _ => abs_nonneg _)
              ?_ (by simpa using hih.add (hstep.const_mul ((partitionChain α).fddMass ⊥ tq' yq')))
            filter_upwards [hhh] with n hΔhn
            let R := torus2CoalChain α (L n) (ν n) (γ n) (hν n).le (hγ n).le
            have hsub_t : tq (Fin.last (q + 1)) * h n - tq (Fin.last q).castSucc * h n =
                Δt * h n := by dsimp [Δt]; ring
            have hle_x (x : SpatialConfig α (L n)) :
                |condSpatialMass (hν n).le (hγ n).le (δx n) (fun j => tq j * h n) yq x -
                  (partitionChain α).fddMass ⊥ tq yq * fiberUnif (L n) (yq (Fin.last (q + 1))) x| ≤
                |∑ xp, condSpatialMass (hν n).le (hγ n).le (δx n) (fun j => tq' j * h n) yq' xp *
                    R.semigroup (Δt * h n) xp x -
                  (partitionChain α).fddMass ⊥ tq' yq' *
                    ∑ σ, (partitionChain α).semigroup Δt (yq (Fin.last q).castSucc) σ *
                      fiberUnif (L n) σ x| := by
              dsimp [condSpatialMass]
              by_cases hx : x.1 = yq (Fin.last (q + 1))
              · rw [ite_eq_left hx, hsub_t]
                have hsum_σ :
                    (partitionChain α).fddMass ⊥ tq' yq' *
                      ∑ σ, (partitionChain α).semigroup Δt (yq (Fin.last q).castSucc) σ *
                        fiberUnif (L n) σ x =
                    (partitionChain α).fddMass ⊥ tq yq *
                      fiberUnif (L n) (yq (Fin.last (q + 1))) x := by
                  rw [Finset.sum_eq_single (yq (Fin.last (q + 1)))]
                  · rw [hfdd_rec]; ring
                  · intro σ _ hσ
                    rw [fiberUnif, ite_eq_right (hx.symm ▸ hσ.symm), mul_zero]
                  · intro hnot; exact (hnot (Finset.mem_univ _)).elim
                rw [hsum_σ]
              · rw [ite_eq_right hx, fiberUnif, ite_eq_right hx, mul_zero, sub_self, abs_zero]
                exact abs_nonneg _
            refine (Finset.sum_le_sum fun x _ => hle_x x).trans ?_
            let u1 := condSpatialMass (hν n).le (hγ n).le (δx n) (fun j => tq' j * h n) yq'
            let v1 : SpatialConfig α (L n) → ℝ := fun xp =>
              (partitionChain α).fddMass ⊥ tq' yq' * fiberUnif (L n) (yq' (Fin.last q)) xp
            have htri :
                ∑ x : SpatialConfig α (L n),
                    |∑ xp, u1 xp * R.semigroup (Δt * h n) xp x -
                      (partitionChain α).fddMass ⊥ tq' yq' *
                        ∑ σ, (partitionChain α).semigroup Δt (yq (Fin.last q).castSucc) σ *
                          fiberUnif (L n) σ x| ≤
                  ∑ x : SpatialConfig α (L n),
                    |∑ xp, u1 xp * R.semigroup (Δt * h n) xp x -
                      ∑ xp, v1 xp * R.semigroup (Δt * h n) xp x| +
                  ∑ x : SpatialConfig α (L n),
                    |∑ xp, v1 xp * R.semigroup (Δt * h n) xp x -
                      (partitionChain α).fddMass ⊥ tq' yq' *
                        ∑ σ, (partitionChain α).semigroup Δt (yq (Fin.last q).castSucc) σ *
                          fiberUnif (L n) σ x| := by
              rw [← Finset.sum_add_distrib]
              exact Finset.sum_le_sum fun x _ => abs_sub_le _ _ _
            refine htri.trans (add_le_add ?_ ?_)
            · exact stochastic_l1_contraction (R.semigroup (Δt * h n))
                (R.semigroup_nonneg hΔhn) (R.semigroup_row_sum (Δt * h n)) u1 v1
            · have hfactor (x : SpatialConfig α (L n)) :
                  |∑ xp, v1 xp * R.semigroup (Δt * h n) xp x -
                    (partitionChain α).fddMass ⊥ tq' yq' *
                      ∑ σ, (partitionChain α).semigroup Δt (yq (Fin.last q).castSucc) σ *
                        fiberUnif (L n) σ x| =
                  (partitionChain α).fddMass ⊥ tq' yq' *
                    |∑ xp, fiberUnif (L n) (yq (Fin.last q).castSucc) xp *
                        R.semigroup (Δt * h n) xp x -
                      ∑ σ, (partitionChain α).semigroup Δt (yq (Fin.last q).castSucc) σ *
                        fiberUnif (L n) σ x| := by
                dsimp [v1, yq']
                rw [Finset.sum_congr rfl fun xp _ => mul_assoc _ _ _, ← Finset.mul_sum, ← mul_sub,
                  abs_mul, abs_of_nonneg hfdd_nn]
              rw [Finset.sum_congr rfl fun x _ => hfactor x, ← Finset.mul_sum]
        exact hind r le_rfl
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hl1
      rw [Real.norm_eq_abs]
      have hsum_eq :
          ∑ z : Fin (r + 1) → SpatialConfig α (L n) with (∀ j, (z j).1 = yShift j),
              (torus2CoalChain α (L n) (ν n) (γ n) (hν n).le (hγ n).le).fddMass
                ⟨⊥, f n⟩ (fun j => tShift j * h n) z =
            ∑ x : SpatialConfig α (L n),
              condSpatialMass (hν n).le (hγ n).le (δx n) (fun j => tShift j * h n) yShift x := by
        rw [sum_condSpatialMass_eq_fddMass (hν n).le (hγ n).le (δx n)]
        simp [δx]
      rw [hsum_eq]
      have hsum_unif : ∑ x : SpatialConfig α (L n),
          (partitionChain α).fddMass ⊥ tShift yShift *
            fiberUnif (L n) (yShift (Fin.last r)) x =
          (partitionChain α).fddMass ⊥ tShift yShift := by
        rw [← Finset.mul_sum]
        have hu : ∑ x : SpatialConfig α (L n), fiberUnif (L n) (yShift (Fin.last r)) x = 1 := by
          rw [Fintype.sum_sigma, Finset.sum_eq_single (yShift (Fin.last r))]
          · have hLpos : (0 : ℝ) < (L n : ℝ) ^ 2 := by
              have : (0 : ℝ) < L n := Nat.cast_pos.2 (NeZero.pos (L n))
              positivity
            have hcardT : Fintype.card (FiniteTorus 2 (L n)) = (L n) ^ 2 := by
              simp [FiniteTorus, ZMod.card]
            rw [Finset.sum_congr rfl fun _ _ => by rw [fiberUnif, ite_eq_left rfl]]
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_coe, hcardT,
              nsmul_eq_mul, Nat.cast_pow, Nat.cast_pow, mul_comm, ← mul_pow,
              inv_mul_cancel₀ hLpos.ne', one_pow]
          · intro σ _ hσ
            refine Finset.sum_eq_zero fun _ _ => by rw [fiberUnif, ite_eq_right hσ]
          · intro hnot; exact (hnot (Finset.mem_univ _)).elim
        rw [hu, mul_one]
      conv_lhs => rw [← hsum_unif, ← Finset.sum_sub_distrib]
      exact Finset.abs_sum_le_sum_abs _ _
    have hlhs_reduce (n : ℕ) :
        ∑ z : Fin (m + 1) → SpatialConfig α (L n) with (∀ i, (z i).1 = y i),
          (torus2CoalChain α (L n) (ν n) (γ n) (hν n).le (hγ n).le).fddMass
            ⟨⊥, f n⟩ (fun i => t i * h n) z =
        if ∀ i : Fin (m + 1), i.1 < k0 → y i = ⊥ then
          ∑ z : Fin (r + 1) → SpatialConfig α (L n) with (∀ j, (z j).1 = yShift j),
            (torus2CoalChain α (L n) (ν n) (γ n) (hν n).le (hγ n).le).fddMass
              ⟨⊥, f n⟩ (fun j => tShift j * h n) z
        else 0 := by
      let R := torus2CoalChain α (L n) (ν n) (γ n) (hν n).le (hγ n).le
      let eSplit : ((Fin k0 → SpatialConfig α (L n)) × (Fin (r + 1) → SpatialConfig α (L n))) ≃
          (Fin (m + 1) → SpatialConfig α (L n)) :=
        { toFun := fun p i =>
            if hi : i.1 < k0 then p.1 ⟨i.1, hi⟩ else p.2 ⟨i.1 - k0, by have := i.2; omega⟩
          invFun := fun z =>
            (fun i => z ⟨i.1, by have := i.2; omega⟩, fun j => z ⟨k0 + j.1, by have := j.2; omega⟩)
          left_inv := fun p => Prod.ext
            (funext fun i => by dsimp; rw [dite_eq_left i.2])
            (funext fun j => by
              have hnot : ¬ (k0 + j.1 < k0) := by omega
              dsimp; rw [dite_eq_right hnot]
              exact congrArg p.2 (Fin.ext (by simp)))
          right_inv := fun z => funext fun i => by
            by_cases hi : i.1 < k0
            · dsimp; rw [dite_eq_left hi]
            · dsimp; rw [dite_eq_right hi]
              exact congrArg z (Fin.ext (by dsimp only; omega)) }
      rw [Finset.sum_filter, ← Equiv.sum_comp eSplit, Fintype.sum_prod_type]
      let p0 : Fin k0 → SpatialConfig α (L n) := fun _ => ⟨⊥, f n⟩
      have hred (p1 : Fin k0 → SpatialConfig α (L n)) (p2 : Fin (r + 1) → SpatialConfig α (L n)) :
          R.fddMass ⟨⊥, f n⟩ (fun i => t i * h n) (eSplit (p1, p2)) =
            if p1 = p0 then R.fddMass ⟨⊥, f n⟩ (fun j => tShift j * h n) p2 else 0 := by
        rw [fddMass_zero_prefix R ⟨⊥, f n⟩ hkr (fun i => t i * h n)
          (fun i hi => by rw [hbefore0 i hi, zero_mul])]
        have hiff : (∀ i : Fin (m + 1), i.1 < k0 → eSplit (p1, p2) i = ⟨⊥, f n⟩) ↔ p1 = p0 := by
          constructor
          · intro h1; funext i
            have hi := h1 ⟨i.1, by have := i.2; omega⟩ i.2
            dsimp [eSplit] at hi; rw [dite_eq_left i.2] at hi; exact hi
          · intro h1 i hi
            dsimp [eSplit]; rw [dite_eq_left hi, h1]
        by_cases hp1 : p1 = p0
        · rw [ite_eq_left (hiff.2 hp1), ite_eq_left hp1]
          have hp2_eq : (fun j : Fin (r + 1) => eSplit (p1, p2) ⟨k0 + j.1, by have := j.2; omega⟩) =
              p2 := by
            funext j
            have hnot : ¬ (k0 + j.1 < k0) := by omega
            dsimp [eSplit]; rw [dite_eq_right hnot]
            exact congrArg p2 (Fin.ext (by simp))
          rw [hp2_eq]
        · rw [ite_eq_right (mt hiff.1 hp1), ite_eq_right hp1]
      rw [Finset.sum_eq_single p0]
      · by_cases hy0 : ∀ i : Fin (m + 1), i.1 < k0 → y i = ⊥
        · rw [ite_eq_left hy0, Finset.sum_filter]
          refine Finset.sum_congr rfl fun p2 _ => ?_
          have hcond_iff : (∀ i : Fin (m + 1), (eSplit (p0, p2) i).1 = y i) ↔
              (∀ j : Fin (r + 1), (p2 j).1 = yShift j) := by
            constructor
            · intro h1 j
              have hj := h1 ⟨k0 + j.1, by have := j.2; omega⟩
              have hnot : ¬ (k0 + j.1 < k0) := by omega
              dsimp [eSplit] at hj; rw [dite_eq_right hnot] at hj
              have hjeq : (⟨k0 + j.1 - k0, by have := j.2; omega⟩ : Fin (r + 1)) = j := by
                ext; simp
              rw [hjeq] at hj; exact hj
            · intro h1 i
              by_cases hik : i.1 < k0
              · dsimp [eSplit, p0]; rw [dite_eq_left hik, hy0 i hik]
              · dsimp [eSplit]; rw [dite_eq_right hik]
                have hj := h1 ⟨i.1 - k0, by have := i.2; omega⟩
                dsimp [yShift] at hj
                have hi_eq : (⟨k0 + (i.1 - k0), by have := i.2; omega⟩ : Fin (m + 1)) = i :=
                  Fin.ext (by dsimp only; omega)
                rw [hi_eq] at hj
                exact hj
          by_cases hok : ∀ j : Fin (r + 1), (p2 j).1 = yShift j
          · rw [ite_eq_left (hcond_iff.2 hok), ite_eq_left hok, hred p0 p2, ite_eq_left rfl]
          · rw [ite_eq_right (mt hcond_iff.1 hok), ite_eq_right hok]
        · rw [ite_eq_right hy0]
          refine Finset.sum_eq_zero fun p2 _ => ?_
          rw [ite_eq_right]
          intro h1
          apply hy0
          intro i hik
          have hi := h1 i
          dsimp [eSplit, p0] at hi
          rw [dite_eq_left hik] at hi
          exact hi.symm
      · intro p1 _ hp1
        refine Finset.sum_eq_zero fun p2 _ => ?_
        rw [hred p1 p2, ite_eq_right hp1, ite_self]
      · intro hnot; exact (hnot (Finset.mem_univ p0)).elim
    have hrhs_reduce :
        (partitionChain α).fddMass ⊥ t y =
          if ∀ i : Fin (m + 1), i.1 < k0 → y i = ⊥ then
            (partitionChain α).fddMass ⊥ tShift yShift
          else 0 :=
      fddMass_zero_prefix (partitionChain α) ⊥ hkr t hbefore0 y
    simp_rw [hlhs_reduce, hrhs_reduce]
    split_ifs
    · exact hstep_pos
    · exact tendsto_const_nhds

end SpatialSkorokhod

section SpatialJ1

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Source: berestycki2009, sec. 5.4, Thm. 5.8, pp. 143–144. -/
noncomputable def torus2CoalPathLaw
    [MetricSpace (Finpartition (univ : Finset α))]
    [SecondCountableTopology (Finpartition (univ : Finset α))]
    [BorelSpace (Finpartition (univ : Finset α))]
    {L : ℕ} [NeZero L] {ν γ T : ℝ} (hν : 0 ≤ ν) (hγ : 0 ≤ γ) (hT : 0 < T)
    [MeasurableSpace (D T (Finpartition (univ : Finset α)))]
    [BorelSpace (D T (Finpartition (univ : Finset α)))]
    (x : SpatialConfig α L) :
    ProbabilityMeasure (D T (Finpartition (univ : Finset α))) :=
  letI : MeasurableSpace (SpatialConfig α L) := ⊤
  letI : DiscreteMeasurableSpace (SpatialConfig α L) := ⟨fun _ => trivial⟩
  let R := torus2CoalChain α L ν γ hν hγ
  let proj : SpatialConfig α L → Finpartition (univ : Finset α) := fun z => z.1
  ⟨(R.jumpHoldLaw x).map (R.uncappedJumpHoldPath hT proj),
    ⟨by
      rw [Measure.map_apply (R.measurable_uncappedJumpHoldPath hT proj) MeasurableSet.univ,
        Set.preimage_univ, measure_univ]⟩⟩

/-- Source: berestycki2009, sec. 5.4, Thm. 5.8, pp. 143–144. -/
noncomputable def torus2CoalUniformPathLaw
    [MetricSpace (Finpartition (univ : Finset α))]
    [SecondCountableTopology (Finpartition (univ : Finset α))]
    [BorelSpace (Finpartition (univ : Finset α))]
    {L : ℕ} [NeZero L] {ν γ T : ℝ} (hν : 0 ≤ ν) (hγ : 0 ≤ γ) (hT : 0 < T)
    [MeasurableSpace (D T (Finpartition (univ : Finset α)))]
    [BorelSpace (D T (Finpartition (univ : Finset α)))] :
    ProbabilityMeasure (D T (Finpartition (univ : Finset α))) :=
  let w : ℝ≥0∞ :=
    ENNReal.ofReal (((L : ℝ) ^ 2)⁻¹ ^ (⊥ : Finpartition (univ : Finset α)).parts.card)
  ⟨w • ∑ f : (⊥ : Finpartition (univ : Finset α)).parts → FiniteTorus 2 L,
      (torus2CoalPathLaw hν hγ hT ⟨⊥, f⟩ : Measure (D T (Finpartition (univ : Finset α)))),
    ⟨by
      have hLpos : (0 : ℝ) < (L : ℝ) ^ 2 := by
        have : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
        positivity
      have hcardT : Fintype.card (FiniteTorus 2 L) = L ^ 2 := by simp [FiniteTorus, ZMod.card]
      rw [Measure.smul_apply, smul_eq_mul, Measure.finsetSum_apply]
      have hsum :
          ∑ f : (⊥ : Finpartition (univ : Finset α)).parts → FiniteTorus 2 L,
            (torus2CoalPathLaw hν hγ hT ⟨⊥, f⟩ :
              Measure (D T (Finpartition (univ : Finset α)))) Set.univ =
          ((L ^ 2) ^ (⊥ : Finpartition (univ : Finset α)).parts.card : ℝ≥0∞) := by
        trans ∑ _f : (⊥ : Finpartition (univ : Finset α)).parts → FiniteTorus 2 L, (1 : ℝ≥0∞)
        · refine Finset.sum_congr rfl fun f _ => measure_univ
        · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_coe,
            hcardT, nsmul_eq_mul, mul_one]
          push_cast
          rfl
      rw [hsum]
      have hcast : ((L ^ 2) ^ (⊥ : Finpartition (univ : Finset α)).parts.card : ℝ≥0∞) =
          ENNReal.ofReal (((L : ℝ) ^ 2) ^ (⊥ : Finpartition (univ : Finset α)).parts.card) := by
        rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_pow (Nat.cast_nonneg L),
          ENNReal.ofReal_natCast]
      dsimp only [w]
      rw [hcast, ← ENNReal.ofReal_mul (by positivity), ← mul_pow, inv_mul_cancel₀ hLpos.ne',
        one_pow, ENNReal.ofReal_one]⟩⟩

private theorem torus2CoalPathLaw_ae_finiteMesh_monotone
    [MetricSpace (Finpartition (univ : Finset α))]
    [SecondCountableTopology (Finpartition (univ : Finset α))]
    [BorelSpace (Finpartition (univ : Finset α))]
    {L : ℕ} [NeZero L] {ν γ T : ℝ} (hν : 0 ≤ ν) (hγ : 0 ≤ γ) (hT : 0 < T)
    [MeasurableSpace (D T (Finpartition (univ : Finset α)))]
    [BorelSpace (D T (Finpartition (univ : Finset α)))]
    (x : SpatialConfig α L) :
    ∀ᵐ f ∂(torus2CoalPathLaw hν hγ hT x : Measure (D T (Finpartition (univ : Finset α)))),
      f ∈ finiteMeshPaths T (Finpartition (univ : Finset α)) ∧ Monotone (⇑f) := by
  let : MeasurableSpace (SpatialConfig α L) := ⊤
  let : DiscreteMeasurableSpace (SpatialConfig α L) := ⟨fun _ => trivial⟩
  let R := torus2CoalChain α L ν γ hν hγ
  let Parts := Finpartition (univ : Finset α)
  let proj : SpatialConfig α L → Parts := fun z => z.1
  have hX : Measurable (R.uncappedJumpHoldPath hT proj) :=
    R.measurable_uncappedJumpHoldPath hT proj
  have hae_p : ∀ᵐ p ∂R.jumpHoldLaw x,
      R.uncappedJumpHoldPath hT proj p ∈ finiteMeshPaths T Parts ∧
        Monotone (⇑(R.uncappedJumpHoldPath hT proj p)) := by
    have hstep : ∀ᵐ p ∂R.jumpHoldLaw x, ∀ k, R.jumpChain.P (p.1 k) (p.1 (k + 1)) ≠ 0 := by
      unfold RateChain.jumpHoldLaw
      exact Measure.quasiMeasurePreserving_fst.ae (R.jumpChain.ae_pathLaw_step_ne_zero x)
    have hpos : ∀ᵐ p ∂R.jumpHoldLaw x, ∀ k, 0 < p.2 k := by
      unfold RateChain.jumpHoldLaw
      exact Measure.quasiMeasurePreserving_snd.ae ae_clockLaw_pos
    filter_upwards [R.ae_uncappedJumpHoldPath_observation x hT proj, hstep, hpos]
      with p hobs hst hpo
    refine ⟨?_, ?_⟩
    · rw [RateChain.uncappedJumpHoldPath]
      exact finiteArrivalPath_mem_finiteMeshPaths hT _ _
    · have hmono_seq : Monotone (fun k => (p.1 k).1) := by
        refine monotone_nat_of_le_succ fun k => ?_
        have hk := hst k
        by_cases hrate : R.rate (p.1 k) = 0
        · have heq : p.1 (k + 1) = p.1 k := by
            by_contra hne
            exact hk (by rw [(R.jumpChain_isAbsorbing hrate).P_apply, ite_eq_right (Ne.symm hne)])
          rw [heq]
        · by_cases heq : p.1 k = p.1 (k + 1)
          · rw [heq]
          · have hQ : R.Q (p.1 k) (p.1 (k + 1)) ≠ 0 := fun h0 =>
              hk (by rw [R.jumpChain_P_of_ne hrate heq, h0, zero_div])
            exact torus2CoalChain_Q_mono L hν hγ (p.1 k) (p.1 (k + 1)) hQ
      intro t1 t2 ht12
      obtain ⟨a1, ⟨j1, hj1l, hj1u, rfl⟩, he1⟩ := hobs t1
      obtain ⟨a2, ⟨j2, hj2l, hj2u, rfl⟩, he2⟩ := hobs t2
      rw [he1 _ ⟨j1, hj1l, hj1u, rfl⟩, he2 _ ⟨j2, hj2l, hj2u, rfl⟩]
      apply hmono_seq
      by_contra hgt
      have hj21 : j2 + 1 ≤ j1 := Nat.lt_of_not_ge hgt
      have h1 : R.holdArrival p (j2 + 1) ≤ R.holdArrival p j1 :=
        R.monotone_holdArrival p hpo hj21
      have h2 : ((t2 : ℝ) : WithTop ℝ) < R.holdArrival p j1 := hj2u.trans_le h1
      have h3 : ((t2 : ℝ) : WithTop ℝ) < ((t1 : ℝ) : WithTop ℝ) := h2.trans_le hj1l
      have h4 : (t2 : ℝ) < (t1 : ℝ) := WithTop.coe_lt_coe.1 h3
      exact not_lt_of_ge (Subtype.coe_le_coe.2 ht12) h4
  have hmeas_set : MeasurableSet
      {f : D T Parts | f ∈ finiteMeshPaths T Parts ∧ Monotone (⇑f)} := by
    have hmon_set : {f : D T Parts | Monotone (⇑f)} =
        ⋂ p : {q : ℚ × ℚ // q.1 ≤ q.2},
          {f : D T Parts | f ⟨max 0 (min T (p.1.1 : ℝ)), le_max_left _ _,
              max_le hT.le (min_le_left _ _)⟩ ≤
            f ⟨max 0 (min T (p.1.2 : ℝ)), le_max_left _ _,
              max_le hT.le (min_le_left _ _)⟩} := by
      ext f
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      constructor
      · intro hf p
        apply hf
        exact Subtype.mk_le_mk.2 (max_le_max_left 0 (min_le_min_left T (by exact_mod_cast p.2)))
      · intro h t1 t2 ht12
        have h1_rc : Tendsto (fun s : Set.Icc (0 : ℝ) T => f s) (𝓝[>] t1) (𝓝 (f t1)) :=
          ((isCadlag f).isRightContinuous t1).tendsto
        have h2_rc : Tendsto (fun s : Set.Icc (0 : ℝ) T => f s) (𝓝[>] t2) (𝓝 (f t2)) :=
          ((isCadlag f).isRightContinuous t2).tendsto
        have hne1 : ∀ᶠ s in 𝓝[>] t1, f s = f t1 :=
          h1_rc.eventually (isOpen_discrete {f t1} |>.mem_nhds rfl)
        have hne2 : ∀ᶠ s in 𝓝[>] t2, f s = f t2 :=
          h2_rc.eventually (isOpen_discrete {f t2} |>.mem_nhds rfl)
        by_cases ht2T : (t2 : ℝ) = T
        · by_cases ht1T : (t1 : ℝ) = T
          · have : t1 = t2 := Subtype.ext (ht1T.trans ht2T.symm)
            rw [this]
          · obtain ⟨δ1, hδ1, hball1⟩ :=
              Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hne1)
            have hlt1 : (t1 : ℝ) < T := lt_of_le_of_ne t1.2.2 ht1T
            obtain ⟨q1, hq1l, hq1u⟩ :=
              exists_rat_btwn (lt_min (lt_add_of_pos_right (t1 : ℝ) hδ1) hlt1)
            obtain ⟨q2, hq2l⟩ := exists_rat_gt (max (q1 : ℝ) T)
            have hq12 : q1 ≤ q2 := by
              have : (q1 : ℝ) < (q2 : ℝ) := (le_max_left _ _).trans_lt hq2l
              exact_mod_cast this.le
            have hspec := h ⟨(q1, q2), hq12⟩
            have hs1_eq : (⟨max 0 (min T (q1 : ℝ)), le_max_left _ _,
                max_le hT.le (min_le_left _ _)⟩ : Set.Icc (0 : ℝ) T) =
                ⟨(q1 : ℝ), t1.2.1.trans hq1l.le, (hq1u.trans_le (min_le_right _ _)).le⟩ := by
              ext; dsimp
              rw [min_eq_right (hq1u.trans_le (min_le_right _ _)).le,
                max_eq_right (t1.2.1.trans hq1l.le)]
            have hs2_eq : (⟨max 0 (min T (q2 : ℝ)), le_max_left _ _,
                max_le hT.le (min_le_left _ _)⟩ : Set.Icc (0 : ℝ) T) = t2 := by
              ext; dsimp
              rw [min_eq_left ((le_max_right _ _).trans_lt hq2l).le, max_eq_right hT.le, ht2T]
            have hf1 : f ⟨(q1 : ℝ), t1.2.1.trans hq1l.le,
                (hq1u.trans_le (min_le_right _ _)).le⟩ = f t1 := by
              apply hball1
              · rw [Subtype.dist_eq, Real.dist_eq, abs_of_pos (sub_pos.2 hq1l)]
                have := hq1u.trans_le (min_le_left _ _)
                linarith
              · exact Subtype.coe_lt_coe.1 hq1l
            rw [hs1_eq, hs2_eq, hf1] at hspec
            exact hspec
        · obtain ⟨δ1, hδ1, hball1⟩ :=
            Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hne1)
          obtain ⟨δ2, hδ2, hball2⟩ :=
            Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hne2)
          have hlt2 : (t2 : ℝ) < T := lt_of_le_of_ne t2.2.2 ht2T
          obtain ⟨q2, hq2l, hq2u⟩ :=
            exists_rat_btwn (lt_min (lt_add_of_pos_right (t2 : ℝ) hδ2) hlt2)
          have hlt1 : (t1 : ℝ) < min ((t1 : ℝ) + δ1) (q2 : ℝ) :=
            lt_min (lt_add_of_pos_right _ hδ1) (lt_of_le_of_lt (Subtype.coe_le_coe.2 ht12) hq2l)
          obtain ⟨q1, hq1l, hq1u⟩ := exists_rat_btwn hlt1
          have hq12 : q1 ≤ q2 := by
            have : (q1 : ℝ) < (q2 : ℝ) := hq1u.trans_le (min_le_right _ _)
            exact_mod_cast this.le
          have hspec := h ⟨(q1, q2), hq12⟩
          have hq2T : (q2 : ℝ) ≤ T := (hq2u.trans_le (min_le_right _ _)).le
          have hq1T : (q1 : ℝ) ≤ T := (hq1u.trans_le (min_le_right _ _)).le.trans hq2T
          have hs1_eq : (⟨max 0 (min T (q1 : ℝ)), le_max_left _ _,
              max_le hT.le (min_le_left _ _)⟩ : Set.Icc (0 : ℝ) T) =
              ⟨(q1 : ℝ), t1.2.1.trans hq1l.le, hq1T⟩ := by
            ext; dsimp; rw [min_eq_right hq1T, max_eq_right (t1.2.1.trans hq1l.le)]
          have hs2_eq : (⟨max 0 (min T (q2 : ℝ)), le_max_left _ _,
              max_le hT.le (min_le_left _ _)⟩ : Set.Icc (0 : ℝ) T) =
              ⟨(q2 : ℝ), t2.2.1.trans hq2l.le, hq2T⟩ := by
            ext; dsimp; rw [min_eq_right hq2T, max_eq_right (t2.2.1.trans hq2l.le)]
          have hf1 : f ⟨(q1 : ℝ), t1.2.1.trans hq1l.le, hq1T⟩ = f t1 := by
            apply hball1
            · rw [Subtype.dist_eq, Real.dist_eq, abs_of_pos (sub_pos.2 hq1l)]
              have := hq1u.trans_le (min_le_left _ _)
              linarith
            · exact Subtype.coe_lt_coe.1 hq1l
          have hf2 : f ⟨(q2 : ℝ), t2.2.1.trans hq2l.le, hq2T⟩ = f t2 := by
            apply hball2
            · rw [Subtype.dist_eq, Real.dist_eq, abs_of_pos (sub_pos.2 hq2l)]
              have := hq2u.trans_le (min_le_left _ _)
              linarith
            · exact Subtype.coe_lt_coe.1 hq2l
          rw [hs1_eq, hs2_eq, hf1, hf2] at hspec
          exact hspec
    have hmon_meas : MeasurableSet {f : D T Parts | Monotone (⇑f)} := by
      rw [hmon_set]
      refine MeasurableSet.iInter fun p => ?_
      let e1 : D T Parts → Parts := fun f =>
        f ⟨max 0 (min T (p.1.1 : ℝ)), le_max_left _ _, max_le hT.le (min_le_left _ _)⟩
      let e2 : D T Parts → Parts := fun f =>
        f ⟨max 0 (min T (p.1.2 : ℝ)), le_max_left _ _, max_le hT.le (min_le_left _ _)⟩
      have hpair : Measurable (fun f : D T Parts => (e1 f, e2 f)) :=
        (measurable_skorokhod_eval_finite _).prodMk (measurable_skorokhod_eval_finite _)
      have hle_set : MeasurableSet {q : Parts × Parts | q.1 ≤ q.2} :=
        Set.toFinite _ |>.measurableSet
      exact hpair hle_set
    exact (measurableSet_finiteMeshPaths (T := T) (A := Parts)).inter hmon_meas
  change ∀ᵐ f ∂((R.jumpHoldLaw x).map (R.uncappedJumpHoldPath hT proj)), _
  rw [ae_map_iff hX.aemeasurable hmeas_set]
  exact hae_p

private theorem torus2CoalPathLaw_real_cylinder
    [MetricSpace (Finpartition (univ : Finset α))]
    [SecondCountableTopology (Finpartition (univ : Finset α))]
    [BorelSpace (Finpartition (univ : Finset α))]
    {L : ℕ} [NeZero L] {ν γ T : ℝ} (hν : 0 ≤ ν) (hγ : 0 ≤ γ) (hT : 0 < T)
    [MeasurableSpace (D T (Finpartition (univ : Finset α)))]
    [BorelSpace (D T (Finpartition (univ : Finset α)))]
    (x : SpatialConfig α L) {m : ℕ} (v : Fin (m + 1) → Set.Icc (0 : ℝ) T)
    (hv : Monotone v) (y : Fin (m + 1) → Finpartition (univ : Finset α)) :
    (torus2CoalPathLaw hν hγ hT x : Measure (D T (Finpartition (univ : Finset α)))).real
        {f | ∀ i, f (v i) = y i} =
      ∑ z : Fin (m + 1) → SpatialConfig α L with (∀ i, (z i).1 = y i),
        (torus2CoalChain α L ν γ hν hγ).fddMass x (fun i => (v i : ℝ)) z := by
  let : MeasurableSpace (SpatialConfig α L) := ⊤
  let : DiscreteMeasurableSpace (SpatialConfig α L) := ⟨fun _ => trivial⟩
  let R := torus2CoalChain α L ν γ hν hγ
  let Parts := Finpartition (univ : Finset α)
  let proj : SpatialConfig α L → Parts := fun z => z.1
  have hX : Measurable (R.uncappedJumpHoldPath hT proj) :=
    R.measurable_uncappedJumpHoldPath hT proj
  have hcyl_meas : MeasurableSet {f : D T Parts | ∀ i, f (v i) = y i} := by
    have heq : {f : D T Parts | ∀ i, f (v i) = y i} =
        ⋂ i : Fin (m + 1), (fun f : D T Parts => f (v i)) ⁻¹' {y i} := by
      ext f; simp
    rw [heq]
    exact MeasurableSet.iInter fun i =>
      (measurable_skorokhod_eval_finite (v i)) (measurableSet_singleton (y i))
  change ((R.jumpHoldLaw x).map (R.uncappedJumpHoldPath hT proj)).real
      {f | ∀ i, f (v i) = y i} = _
  rw [map_measureReal_apply hX hcyl_meas]
  let S : Finset (Fin (m + 1) → SpatialConfig α L) :=
    Finset.univ.filter fun z => ∀ i, (z i).1 = y i
  let E (z : Fin (m + 1) → SpatialConfig α L) : Set ((ℕ → SpatialConfig α L) × (ℕ → ℝ)) :=
    {p | ∀ i, R.holdObservation p (v i : ℝ) (z i)}
  have hpos : ∀ᵐ p ∂R.jumpHoldLaw x, ∀ k, 0 < p.2 k := by
    unfold RateChain.jumpHoldLaw
    exact Measure.quasiMeasurePreserving_snd.ae ae_clockLaw_pos
  have hae_eq :
      (R.uncappedJumpHoldPath hT proj) ⁻¹' {f | ∀ i, f (v i) = y i} =ᵐ[R.jumpHoldLaw x]
        ⋃ z ∈ S, E z := by
    filter_upwards [R.ae_uncappedJumpHoldPath_observation x hT proj, hpos]
      with p hobs _
    apply propext
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter,
      Finset.mem_univ, true_and, S, E]
    constructor
    · intro h
      have hex : ∀ i, ∃ a : SpatialConfig α L,
          R.holdObservation p (v i : ℝ) a ∧ a.1 = y i := fun i => by
        obtain ⟨a, ha, heval⟩ := hobs (v i)
        exact ⟨a, ha, (heval a ha).symm.trans (h i)⟩
      choose z hz using hex
      exact ⟨z, fun i => (hz i).2, fun i => (hz i).1⟩
    · rintro ⟨z, hz1, hz2⟩ i
      obtain ⟨_, _, heval⟩ := hobs (v i)
      exact (heval (z i) (hz2 i)).trans (hz1 i)
  have hE_meas (z : Fin (m + 1) → SpatialConfig α L) : MeasurableSet (E z) := by
    have heq : E z = ⋂ i : Fin (m + 1), {p | R.holdObservation p (v i : ℝ) (z i)} := by
      ext p; simp [E]
    rw [heq]
    exact MeasurableSet.iInter fun i => R.measurableSet_holdObservation (v i : ℝ) (z i)
  have hsum_union : (R.jumpHoldLaw x).real (⋃ z ∈ S, E z) =
      ∑ z ∈ S, (R.jumpHoldLaw x).real (E z) := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
      have hinter0 : (R.jumpHoldLaw x).real (E a ∩ ⋃ z ∈ s, E z) = 0 := by
        have hzero : E a ∩ ⋃ z ∈ s, E z =ᵐ[R.jumpHoldLaw x] (∅ : Set _) := by
          filter_upwards [hpos] with p hp
          apply propext
          simp only [Set.mem_inter_iff, Set.mem_iUnion, Set.mem_empty_iff_false, iff_false,
            not_and, not_exists, E]
          intro h1 z hz h2
          apply ha
          have heq : a = z := funext fun i => R.holdObservation_unique p hp (h1 i) (h2 i)
          exact heq ▸ hz
        rw [measureReal_congr hzero, measureReal_empty]
      have hm2 : MeasurableSet (⋃ z ∈ s, E z) :=
        Finset.measurableSet_biUnion s fun z _ => hE_meas z
      have hadd := measureReal_union_add_inter (μ := R.jumpHoldLaw x) (s := E a)
        (t := ⋃ z ∈ s, E z) hm2 (measure_ne_top _ _) (measure_ne_top _ _)
      linarith
  rw [measureReal_congr hae_eq, hsum_union]
  refine Finset.sum_congr rfl fun z _ => ?_
  exact (R.jumpHoldLaw_real_holdObservation_cylinder (fun i => (v i : ℝ)) (v 0).property.1
    (fun _ _ hij => hv hij) z x).trans (R.fddMass_eq_initial_mul_lags x (fun i => (v i : ℝ)) z).symm

/-- Source: berestycki2009, sec. 5.4, Thm. 5.8, pp. 143–144. -/
theorem torus2Coal_uniform_skorokhod_tendsto
    [MetricSpace (Finpartition (univ : Finset α))]
    [SecondCountableTopology (Finpartition (univ : Finset α))]
    [BorelSpace (Finpartition (univ : Finset α))]
    {T : ℝ} (hT : 0 < T)
    [MeasurableSpace (D T (Finpartition (univ : Finset α)))]
    [BorelSpace (D T (Finpartition (univ : Finset α)))]
    (L : ℕ → ℕ) [∀ n, NeZero (L n)] (ν γ : ℕ → ℝ)
    (hL : Tendsto (fun n => (L n : ℝ)) atTop atTop)
    (hν : ∀ n, 0 < ν n) (hγ : ∀ n, 0 < γ n) :
    let h (n : ℕ) := (L n : ℝ) ^ 2 / γ n + (L n : ℝ) ^ 2 * Real.log (L n : ℝ) / (Real.pi * ν n)
    Tendsto (fun n =>
      torus2CoalUniformPathLaw (α := α) (L := L n)
        (mul_nonneg (le_max_left 0 (h n)) (hν n).le)
        (mul_nonneg (le_max_left 0 (h n)) (hγ n).le) hT)
      atTop (𝓝 ((partitionChain α).pathProbabilityMeasure ⊥ hT)) := by
  intro h
  let Parts := Finpartition (univ : Finset α)
  have hh_pos : ∀ᶠ n in atTop, 0 < h n := by
    filter_upwards [hL.eventually_gt_atTop 2] with n hn
    have hLpos : (0 : ℝ) < (L n : ℝ) := by linarith
    have hlog : 0 < Real.log (L n : ℝ) := Real.log_pos (by linarith)
    dsimp [h]
    have h1 : 0 < (L n : ℝ) ^ 2 / γ n := div_pos (sq_pos_of_pos hLpos) (hγ n)
    have h2 : 0 < (L n : ℝ) ^ 2 * Real.log (L n : ℝ) / (Real.pi * ν n) :=
      div_pos (mul_pos (sq_pos_of_pos hLpos) hlog) (mul_pos Real.pi_pos (hν n))
    linarith
  refine tendsto_kingman_skorokhod_of_monotone_fdd hT _ ?_ ?_
  · intro n
    rw [ae_iff]
    dsimp [torus2CoalUniformPathLaw]
    rw [Measure.finsetSum_apply]
    have hzero (f : (⊥ : Finpartition (univ : Finset α)).parts → FiniteTorus 2 (L n)) :
        (torus2CoalPathLaw (α := α) (L := L n)
          (mul_nonneg (le_max_left 0 (h n)) (hν n).le)
          (mul_nonneg (le_max_left 0 (h n)) (hγ n).le) hT ⟨⊥, f⟩ :
          Measure (D T (Finpartition (univ : Finset α))))
          {g | ¬ (g ∈ finiteMeshPaths T (Finpartition (univ : Finset α)) ∧ Monotone (⇑g))} = 0 :=
      ae_iff.1 (torus2CoalPathLaw_ae_finiteMesh_monotone
        (mul_nonneg (le_max_left 0 (h n)) (hν n).le)
        (mul_nonneg (le_max_left 0 (h n)) (hγ n).le) hT (⟨⊥, f⟩ : SpatialConfig α (L n)))
    exact mul_eq_zero_of_right _ (Finset.sum_eq_zero fun f _ => hzero f)
  · intro m v hv y
    cases m with
    | zero =>
      have hset : {f : D T Parts | ∀ i : Fin 0, f (v i) = y i} = Set.univ := by
        ext f; simp
      rw [hset]
      simp [Measure.real_def, measure_univ]
    | succ m =>
      rw [(partitionChain α).pathProbabilityMeasure_real_cylinder ⊥ hT v hv y]
      have hlim := torus2Coal_uniform_fdd_tendsto (α := α) L ν γ hL hν hγ
        (fun i => (v i : ℝ)) (fun _ _ hij => hv hij) (fun i => (v i).property.1) y
      refine hlim.congr' ?_
      filter_upwards [hh_pos] with n hhn
      have hmax : max 0 (h n) = h n := max_eq_right hhn.le
      let S : Set (D T Parts) := {f | ∀ i, f (v i) = y i}
      have hreal_unif :
          (torus2CoalUniformPathLaw (α := α) (L := L n)
            (mul_nonneg (le_max_left 0 (h n)) (hν n).le)
            (mul_nonneg (le_max_left 0 (h n)) (hγ n).le) hT : Measure (D T Parts)).real S =
          (((L n : ℝ) ^ 2)⁻¹ ^ (⊥ : Parts).parts.card) *
            ∑ f : (⊥ : Parts).parts → FiniteTorus 2 (L n),
              (torus2CoalPathLaw (α := α) (L := L n)
                (mul_nonneg (le_max_left 0 (h n)) (hν n).le)
                (mul_nonneg (le_max_left 0 (h n)) (hγ n).le) hT ⟨⊥, f⟩ :
                Measure (D T Parts)).real S := by
        dsimp [torus2CoalUniformPathLaw]
        rw [Measure.real_def, Measure.smul_apply, smul_eq_mul, Measure.finsetSum_apply,
          ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
          ENNReal.toReal_sum (fun f _ => measure_ne_top _ _)]
        rfl
      rw [hreal_unif]
      have hcyl (f : (⊥ : Parts).parts → FiniteTorus 2 (L n)) :
          (torus2CoalPathLaw (α := α) (L := L n)
            (mul_nonneg (le_max_left 0 (h n)) (hν n).le)
            (mul_nonneg (le_max_left 0 (h n)) (hγ n).le) hT ⟨⊥, f⟩ : Measure (D T Parts)).real S =
          ∑ z : Fin (m + 1) → SpatialConfig α (L n) with (∀ i, (z i).1 = y i),
            (torus2CoalChain α (L n) (ν n) (γ n) (hν n).le (hγ n).le).fddMass
              ⟨⊥, f⟩ (fun i => (v i : ℝ) * h n) z := by
        rw [torus2CoalPathLaw_real_cylinder _ _ hT ⟨⊥, f⟩ v hv y]
        refine Finset.sum_congr rfl fun z _ => ?_
        simp only [RateChain.fddMass]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [torus2CoalChain_scale_semigroup (L n) (hν n).le (hγ n).le (le_max_left 0 (h n)), hmax]
        congr 1
        cases i using Fin.cases with
        | zero => simp [h]
        | succ j =>
          have h1 : (j.succ : Fin (m + 1)).castSucc = j.castSucc.succ := by ext; simp
          rw [h1, Fin.cons_succ, Fin.cons_succ, sub_mul]
      rw [Finset.sum_congr rfl fun f _ => hcyl f, Fintype.sum_sigma,
        Finset.sum_eq_single (⊥ : Parts)]
      · rw [Finset.sum_congr rfl fun _ _ => by rw [fiberUnif, ite_eq_left rfl], ← Finset.mul_sum]
      · intro σ _ hσ
        refine Finset.sum_eq_zero fun _ _ => by rw [fiberUnif, ite_eq_right hσ, zero_mul]
      · intro hnot; exact (hnot (Finset.mem_univ _)).elim

/-- Source: berestycki2009, sec. 5.4, Thm. 5.8, pp. 143–144. -/
theorem torus2Coal_macroscopic_skorokhod_tendsto
    [MetricSpace (Finpartition (univ : Finset α))]
    [SecondCountableTopology (Finpartition (univ : Finset α))]
    [BorelSpace (Finpartition (univ : Finset α))]
    {T : ℝ} (hT : 0 < T)
    [MeasurableSpace (D T (Finpartition (univ : Finset α)))]
    [BorelSpace (D T (Finpartition (univ : Finset α)))]
    (L : ℕ → ℕ) [∀ n, NeZero (L n)] (ν γ : ℕ → ℝ)
    (hL : Tendsto (fun n => (L n : ℝ)) atTop atTop)
    (hν : ∀ n, 0 < ν n) (hγ : ∀ n, 0 < γ n)
    {c : ℝ} (hc : 0 < c)
    (f : ∀ n, ((⊥ : Finpartition (univ : Finset α)).parts → FiniteTorus 2 (L n)))
    (hf : ∀ a b : (⊥ : Finpartition (univ : Finset α)).parts, a ≠ b →
      ∀ᶠ n in atTop, c * (L n : ℝ) ≤
        (max (torusDist (L n) ((f n a - f n b) 0)) (torusDist (L n) ((f n a - f n b) 1)) : ℝ)) :
    let h (n : ℕ) := (L n : ℝ) ^ 2 / γ n + (L n : ℝ) ^ 2 * Real.log (L n : ℝ) / (Real.pi * ν n)
    Tendsto (fun n =>
      torus2CoalPathLaw (α := α) (L := L n)
        (mul_nonneg (le_max_left 0 (h n)) (hν n).le)
        (mul_nonneg (le_max_left 0 (h n)) (hγ n).le) hT ⟨⊥, f n⟩)
      atTop (𝓝 ((partitionChain α).pathProbabilityMeasure ⊥ hT)) := by
  intro h
  let Parts := Finpartition (univ : Finset α)
  have hh_pos : ∀ᶠ n in atTop, 0 < h n := by
    filter_upwards [hL.eventually_gt_atTop 2] with n hn
    have hLpos : (0 : ℝ) < (L n : ℝ) := by linarith
    have hlog : 0 < Real.log (L n : ℝ) := Real.log_pos (by linarith)
    dsimp [h]
    have h1 : 0 < (L n : ℝ) ^ 2 / γ n := div_pos (sq_pos_of_pos hLpos) (hγ n)
    have h2 : 0 < (L n : ℝ) ^ 2 * Real.log (L n : ℝ) / (Real.pi * ν n) :=
      div_pos (mul_pos (sq_pos_of_pos hLpos) hlog) (mul_pos Real.pi_pos (hν n))
    linarith
  refine tendsto_kingman_skorokhod_of_monotone_fdd hT _ ?_ ?_
  · intro n
    exact torus2CoalPathLaw_ae_finiteMesh_monotone _ _ hT ⟨⊥, f n⟩
  · intro m v hv y
    cases m with
    | zero =>
      have hset : {g : D T Parts | ∀ i : Fin 0, g (v i) = y i} = Set.univ := by
        ext g; simp
      rw [hset]
      simp [Measure.real_def, measure_univ]
    | succ m =>
      rw [(partitionChain α).pathProbabilityMeasure_real_cylinder ⊥ hT v hv y]
      have hlim := torus2Coal_macroscopic_fdd_tendsto (α := α) L ν γ hL hν hγ hc f hf
        (fun i => (v i : ℝ)) (fun _ _ hij => hv hij) (fun i => (v i).property.1) y
      refine hlim.congr' ?_
      filter_upwards [hh_pos] with n hhn
      have hmax : max 0 (h n) = h n := max_eq_right hhn.le
      rw [torus2CoalPathLaw_real_cylinder _ _ hT ⟨⊥, f n⟩ v hv y]
      refine Finset.sum_congr rfl fun z _ => ?_
      simp only [RateChain.fddMass]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [torus2CoalChain_scale_semigroup (L n) (hν n).le (hγ n).le (le_max_left 0 (h n)), hmax]
      congr 1
      cases i using Fin.cases with
      | zero => simp [h]
      | succ j =>
        have h1 : (j.succ : Fin (m + 1)).castSucc = j.castSucc.succ := by ext; simp
        rw [h1, Fin.cons_succ, Fin.cons_succ, sub_mul]

end SpatialJ1

end Rhone.Coalescent
