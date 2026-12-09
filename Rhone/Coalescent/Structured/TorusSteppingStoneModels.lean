/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Coalescent.Structured.TorusCoalescentLimit
public import Rhone.Coalescent.ScalingLimits.WrightFisherGenealogyLimit
public import Rhone.MarkovChain.JumpProcesses.PathLawFiniteDim
public import Rhone.MarkovChain.PathConvergence.IntegerGridPath

/-!
# 2D discrete torus Eq. (141) stepping-stone model instantiations

Source: berestycki2009, sec. 5.4, Thm. 5.8, Eqs. (141)–(142), pp. 143–144. -/

@[expose] public section

namespace Rhone.Coalescent


section

open Finset Filter Topology MeasureTheory Rhone.MarkovChain
open Rhone.Coalescent.SteppingStoneIBD Rhone.Coalescent.Torus2DFourierGreen
open scoped ENNReal

section DiscretePair

lemma two_pos_disc : (0 : ℕ) < 2 := by decide

/-- Source: berestycki2009, sec. 5.4, Thm. 5.8, pp. 143–144. -/
noncomputable def torus2DiscDispWeight (L : ℕ) [NeZero L] (m : ℝ) (z : FiniteTorus 2 L) : ℝ :=
  ∑ u : FiniteTorus 2 L, nearestNeighborWeight 2 L m u * nearestNeighborWeight 2 L m (u + z)

private theorem torus2DiscDispWeight_nonneg (L : ℕ) [NeZero L] {m : ℝ}
    (hm : m ∈ Set.Icc (0 : ℝ) 1) (z : FiniteTorus 2 L) :
    0 ≤ torus2DiscDispWeight L m z :=
  Finset.sum_nonneg fun _ _ =>
    mul_nonneg (nearestNeighborWeight_nonneg m hm _) (nearestNeighborWeight_nonneg m hm _)

theorem torus2DiscDispWeight_sum (L : ℕ) [NeZero L] (m : ℝ) :
    ∑ z : FiniteTorus 2 L, torus2DiscDispWeight L m z = 1 := by
  unfold torus2DiscDispWeight
  rw [Finset.sum_comm]
  have hinner (u : FiniteTorus 2 L) :
      ∑ z : FiniteTorus 2 L, nearestNeighborWeight 2 L m u * nearestNeighborWeight 2 L m (u + z) =
        nearestNeighborWeight 2 L m u := by
    rw [← Finset.mul_sum]
    have hs : ∑ z : FiniteTorus 2 L, nearestNeighborWeight 2 L m (u + z) =
        ∑ z : FiniteTorus 2 L, nearestNeighborWeight 2 L m z :=
      Equiv.sum_comp (Equiv.addLeft u) (nearestNeighborWeight 2 L m)
    rw [hs, nearestNeighborWeight_sum two_pos_disc m, mul_one]
  simp_rw [hinner]
  exact nearestNeighborWeight_sum two_pos_disc m

theorem torus2DiscDispWeight_eq_conv (L : ℕ) [NeZero L] {m : ℝ}
    (hm : m ∈ Set.Icc (0 : ℝ) 1) (x y z' : FiniteTorus 2 L) :
    ∑ u : FiniteTorus 2 L,
        (torusMigration two_pos_disc m hm (L := L)).P x u *
          (torusMigration two_pos_disc m hm (L := L)).P y (u + z') =
      torus2DiscDispWeight L m (z' - (y - x)) := by
  let C := torusMigration two_pos_disc m hm (L := L)
  change ∑ u : FiniteTorus 2 L,
      nearestNeighborWeight 2 L m (u - x) * nearestNeighborWeight 2 L m ((u + z') - y) = _
  rw [← Equiv.sum_comp (Equiv.addRight x)]
  unfold torus2DiscDispWeight
  refine Finset.sum_congr rfl fun u _ => ?_
  change nearestNeighborWeight 2 L m ((u + x) - x) *
      nearestNeighborWeight 2 L m (((u + x) + z') - y) = _
  have h1 : (u + x) - x = u := add_sub_cancel_right u x
  have h2 : (u + x) + z' - y = u + (z' - (y - x)) := by abel
  rw [h1, h2]

/-- Source: berestycki2009, sec. 5.4, Thm. 5.8, pp. 143–144. -/
noncomputable def torus2DiscPairChain (L : ℕ) [NeZero L] {m c : ℝ}
    (hm : m ∈ Set.Icc (0 : ℝ) 1) (hc : c ∈ Set.Icc (0 : ℝ) 1) :
    FinChain (Option (FiniteTorus 2 L)) where
  P
    | none, none => 1
    | none, some _ => 0
    | some z, none => torus2DiscDispWeight L m (-z) * c
    | some z, some z' => torus2DiscDispWeight L m (z' - z) * (if z' = 0 then 1 - c else 1)
  nonneg x y := by
    cases x with
    | none =>
      cases y with
      | none => norm_num
      | some _ => norm_num
    | some z =>
      cases y with
      | none => exact mul_nonneg (torus2DiscDispWeight_nonneg L hm (-z)) hc.1
      | some z' =>
        refine mul_nonneg (torus2DiscDispWeight_nonneg L hm (z' - z)) ?_
        split_ifs
        · linarith [hc.2]
        · norm_num
  row_sum x := by
    cases x with
    | none =>
      rw [Fintype.sum_option]
      simp
    | some z =>
      rw [Fintype.sum_option]
      have hsplit : ∑ z' : FiniteTorus 2 L,
          torus2DiscDispWeight L m (z' - z) * (if z' = 0 then 1 - c else 1) =
          (∑ z' : FiniteTorus 2 L, torus2DiscDispWeight L m (z' - z)) -
            torus2DiscDispWeight L m (0 - z) * c := by
        have hterm (z' : FiniteTorus 2 L) :
            torus2DiscDispWeight L m (z' - z) * (if z' = 0 then 1 - c else 1) =
              torus2DiscDispWeight L m (z' - z) -
                (if z' = 0 then torus2DiscDispWeight L m (z' - z) * c else 0) := by
          split_ifs <;> ring
        simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [hsplit, zero_sub]
      have hsh : ∑ z' : FiniteTorus 2 L, torus2DiscDispWeight L m (z' - z) =
          ∑ z' : FiniteTorus 2 L, torus2DiscDispWeight L m z' :=
        Equiv.sum_comp (Equiv.subRight z) (torus2DiscDispWeight L m)
      rw [hsh, torus2DiscDispWeight_sum L m]
      ring

theorem finChain_pow_nonneg {S : Type*} [Fintype S] [DecidableEq S]
    (C : FinChain S) (k : ℕ) (x y : S) : 0 ≤ (C.P ^ k) x y := by
  induction k generalizing x with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    split_ifs <;> norm_num
  | succ k ih =>
    rw [pow_succ', Matrix.mul_apply]
    exact Finset.sum_nonneg fun z _ => mul_nonneg (C.nonneg x z) (ih z)

theorem finChain_pow_row_sum {S : Type*} [Fintype S] [DecidableEq S]
    (C : FinChain S) (k : ℕ) (x : S) : ∑ y : S, (C.P ^ k) x y = 1 := by
  induction k generalizing x with
  | zero => simp [Matrix.one_apply]
  | succ k ih =>
    simp_rw [pow_succ', Matrix.mul_apply]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, ih, mul_one]
    exact C.row_sum x

/-- Source: berestycki2009, sec. 5.4, Thm. 5.8, pp. 143–144. -/
noncomputable def torus2DiscPairCdf (L : ℕ) [NeZero L] {m c : ℝ}
    (hm : m ∈ Set.Icc (0 : ℝ) 1) (hc : c ∈ Set.Icc (0 : ℝ) 1) (k : ℕ)
    (z : FiniteTorus 2 L) : ℝ :=
  ((torus2DiscPairChain L hm hc).P ^ k) (some z) none

private theorem torus2DiscPair_pow_none_none (L : ℕ) [NeZero L] {m c : ℝ}
    (hm : m ∈ Set.Icc (0 : ℝ) 1) (hc : c ∈ Set.Icc (0 : ℝ) 1) (k : ℕ) :
    ((torus2DiscPairChain L hm hc).P ^ k) none none = 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Matrix.mul_apply, Fintype.sum_option]
    have h0 : ∑ z : FiniteTorus 2 L,
        (torus2DiscPairChain L hm hc).P none (some z) *
          ((torus2DiscPairChain L hm hc).P ^ k) (some z) none = 0 := by
      refine Finset.sum_eq_zero fun z _ => ?_
      change 0 * _ = 0
      ring
    rw [h0, add_zero]
    change 1 * _ = 1
    rw [one_mul, ih]

theorem torus2DiscPairCdf_zero (L : ℕ) [NeZero L] {m c : ℝ}
    (hm : m ∈ Set.Icc (0 : ℝ) 1) (hc : c ∈ Set.Icc (0 : ℝ) 1) (z : FiniteTorus 2 L) :
    torus2DiscPairCdf L hm hc 0 z = 0 := by
  simp [torus2DiscPairCdf]

theorem torus2DiscPairCdf_nonneg (L : ℕ) [NeZero L] {m c : ℝ}
    (hm : m ∈ Set.Icc (0 : ℝ) 1) (hc : c ∈ Set.Icc (0 : ℝ) 1) (k : ℕ)
    (z : FiniteTorus 2 L) : 0 ≤ torus2DiscPairCdf L hm hc k z :=
  finChain_pow_nonneg (torus2DiscPairChain L hm hc) k (some z) none

theorem torus2DiscPairCdf_le_one (L : ℕ) [NeZero L] {m c : ℝ}
    (hm : m ∈ Set.Icc (0 : ℝ) 1) (hc : c ∈ Set.Icc (0 : ℝ) 1) (k : ℕ)
    (z : FiniteTorus 2 L) : torus2DiscPairCdf L hm hc k z ≤ 1 := by
  unfold torus2DiscPairCdf
  have hrow := finChain_pow_row_sum (torus2DiscPairChain L hm hc) k (some z)
  have hle : ((torus2DiscPairChain L hm hc).P ^ k) (some z) none ≤
      ∑ y : Option (FiniteTorus 2 L), ((torus2DiscPairChain L hm hc).P ^ k) (some z) y :=
    Finset.single_le_sum (fun y _ => finChain_pow_nonneg (torus2DiscPairChain L hm hc) k (some z) y)
      (Finset.mem_univ none)
  linarith

theorem torus2DiscPairCdf_succ (L : ℕ) [NeZero L] {m c : ℝ}
    (hm : m ∈ Set.Icc (0 : ℝ) 1) (hc : c ∈ Set.Icc (0 : ℝ) 1) (k : ℕ)
    (z : FiniteTorus 2 L) :
    torus2DiscPairCdf L hm hc (k + 1) z =
      torus2DiscDispWeight L m (-z) * c +
        ∑ z' : FiniteTorus 2 L,
          torus2DiscDispWeight L m (z' - z) * (if z' = 0 then 1 - c else 1) *
            torus2DiscPairCdf L hm hc k z' := by
  unfold torus2DiscPairCdf
  rw [pow_succ', Matrix.mul_apply, Fintype.sum_option, torus2DiscPair_pow_none_none]
  simp [torus2DiscPairChain]

theorem torus2DiscPairCdf_mono (L : ℕ) [NeZero L] {m c : ℝ}
    (hm : m ∈ Set.Icc (0 : ℝ) 1) (hc : c ∈ Set.Icc (0 : ℝ) 1) (z : FiniteTorus 2 L) :
    Monotone (fun k => torus2DiscPairCdf L hm hc k z) := by
  refine monotone_nat_of_le_succ fun k => ?_
  induction k generalizing z with
  | zero =>
    rw [torus2DiscPairCdf_zero]
    exact torus2DiscPairCdf_nonneg L hm hc 1 z
  | succ k ih =>
    rw [torus2DiscPairCdf_succ, torus2DiscPairCdf_succ]
    refine add_le_add le_rfl (Finset.sum_le_sum fun z' _ => ?_)
    refine mul_le_mul_of_nonneg_left (ih z') ?_
    refine mul_nonneg (torus2DiscDispWeight_nonneg L hm (z' - z)) ?_
    split_ifs <;> linarith [hc.2]

private theorem torus2DiscPair_finiteHorizon_eq (L : ℕ) [NeZero L] {m c q : ℝ}
    (hm : m ∈ Set.Icc (0 : ℝ) 1) (hc : c ∈ Set.Icc (0 : ℝ) 1) (k : ℕ)
    (z : FiniteTorus 2 L) :
    finiteHorizon (torusMigration two_pos_disc m hm (L := L)) q c k 0 z =
      ∑ j ∈ Finset.range k,
        q ^ (j + 1) * (torus2DiscPairCdf L hm hc (j + 1) z - torus2DiscPairCdf L hm hc j z) := by
  induction k generalizing z with
  | zero => simp [finiteHorizon]
  | succ k ih =>
    let C := torusMigration two_pos_disc m hm (L := L)
    let f (z' : FiniteTorus 2 L) : ℝ :=
      ∑ j ∈ Finset.range k,
        q ^ (j + 1) * (torus2DiscPairCdf L hm hc (j + 1) z' - torus2DiscPairCdf L hm hc j z')
    have hfh_shift (i j : FiniteTorus 2 L) :
        finiteHorizon C q c k i j = finiteHorizon C q c k 0 (j - i) := by
      have hinv : ∀ n a b, finiteHorizon C q c n a b = finiteHorizon C q c n 0 (b - a) := by
        intro n
        induction n with
        | zero => intro a b; simp [finiteHorizon]
        | succ n ihn =>
          intro a b
          change survivorStep C q c (finiteHorizon C q c n) a b =
            survivorStep C q c (finiteHorizon C q c n) 0 (b - a)
          have hC : ∀ u v, C.P (shift (-a) u) (shift (-a) v) = C.P u v := by
            intro u v
            change nearestNeighborWeight 2 L m ((v + (-a)) - (u + (-a))) =
              nearestNeighborWeight 2 L m (v - u)
            congr 1; abel
          have hψ : ∀ u v, finiteHorizon C q c n (shift (-a) u) (shift (-a) v) =
              finiteHorizon C q c n u v := by
            intro u v
            simp only [shift, Equiv.coe_fn_mk]
            rw [ihn (u + -a) (v + -a), ihn u v]
            congr 1; abel
          have h := survivorStep_invariant C (shift (-a)) hC q c (finiteHorizon C q c n) hψ a b
          have h1 : shift (-a) a = 0 := by simp [shift]
          have h2 : shift (-a) b = b - a := by simp [shift, sub_eq_add_neg]
          rw [h1, h2] at h
          exact h.symm
      exact hinv k i j
    have hstep : finiteHorizon C q c (k + 1) 0 z =
        q * ∑ z' : FiniteTorus 2 L, torus2DiscDispWeight L m (z' - z) *
          (if z' = 0 then c + (1 - c) * f 0 else f z') := by
      change survivorStep C q c (finiteHorizon C q c k) 0 z = _
      unfold survivorStep
      congr 1
      have hre : ∑ i : FiniteTorus 2 L, ∑ j : FiniteTorus 2 L,
          C.P 0 i * C.P z j *
            (finiteHorizon C q c k i j +
              if i = j then c * (1 - finiteHorizon C q c k i i) else 0) =
          ∑ i : FiniteTorus 2 L, ∑ z' : FiniteTorus 2 L,
            C.P 0 i * C.P z (i + z') *
              (if z' = 0 then c + (1 - c) * f 0 else f z') := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Equiv.sum_comp (Equiv.addLeft i)]
        refine Finset.sum_congr rfl fun z' _ => ?_
        change C.P 0 i * C.P z (i + z') *
            (finiteHorizon C q c k i (i + z') +
              if i = i + z' then c * (1 - finiteHorizon C q c k i i) else 0) = _
        congr 1
        rw [parentOutcome_eq]
        have hiz : (i = i + z') ↔ z' = 0 := by
          constructor
          · intro h; simpa using congrArg (fun t => t - i) h.symm
          · intro h; rw [h, add_zero]
        have hsub : (i + z') - i = z' := add_sub_cancel_left i z'
        rw [hfh_shift i (i + z'), hsub, ih z']
        by_cases hz' : z' = 0
        · rw [ite_eq_left (hiz.2 hz'), ite_eq_left hz', hz']
        · rw [ite_eq_right (mt hiz.1 hz'), ite_eq_right hz']
      rw [hre, Finset.sum_comm]
      refine Finset.sum_congr rfl fun z' _ => ?_
      rw [← Finset.sum_mul]
      congr 1
      simpa only [sub_zero] using torus2DiscDispWeight_eq_conv L hm 0 z z'
    have hdiff_succ (j : ℕ) :
        torus2DiscPairCdf L hm hc (j + 2) z - torus2DiscPairCdf L hm hc (j + 1) z =
          ∑ z' : FiniteTorus 2 L,
            torus2DiscDispWeight L m (z' - z) * (if z' = 0 then 1 - c else 1) *
              (torus2DiscPairCdf L hm hc (j + 1) z' - torus2DiscPairCdf L hm hc j z') := by
      rw [torus2DiscPairCdf_succ L hm hc (j + 1) z, torus2DiscPairCdf_succ L hm hc j z]
      have : ∀ a b c_1 : ℝ, (a + b) - (a + c_1) = b - c_1 := fun _ _ _ => by ring
      rw [this, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun z' _ => by ring
    have hdiff_zero :
        torus2DiscPairCdf L hm hc 1 z - torus2DiscPairCdf L hm hc 0 z =
          torus2DiscDispWeight L m (-z) * c := by
      rw [torus2DiscPairCdf_succ L hm hc 0 z, torus2DiscPairCdf_zero]
      simp [torus2DiscPairCdf_zero]
    rw [hstep, Finset.sum_range_succ', hdiff_zero, pow_one]
    simp_rw [hdiff_succ]
    have hswap :
        ∑ j ∈ Finset.range k, q ^ (j + 2) *
          ∑ z' : FiniteTorus 2 L,
            torus2DiscDispWeight L m (z' - z) * (if z' = 0 then 1 - c else 1) *
              (torus2DiscPairCdf L hm hc (j + 1) z' - torus2DiscPairCdf L hm hc j z') =
        q * ∑ z' : FiniteTorus 2 L,
          torus2DiscDispWeight L m (z' - z) * (if z' = 0 then 1 - c else 1) * f z' := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z' _ => ?_
      dsimp only [f]
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hswap]
    have hsplit_ite :
        ∑ z' : FiniteTorus 2 L, torus2DiscDispWeight L m (z' - z) *
            (if z' = 0 then c + (1 - c) * f 0 else f z') =
          torus2DiscDispWeight L m (-z) * c +
            ∑ z' : FiniteTorus 2 L,
              torus2DiscDispWeight L m (z' - z) * (if z' = 0 then 1 - c else 1) * f z' := by
      have hterm (z' : FiniteTorus 2 L) :
          torus2DiscDispWeight L m (z' - z) * (if z' = 0 then c + (1 - c) * f 0 else f z') =
            (if z' = 0 then torus2DiscDispWeight L m (z' - z) * c else 0) +
              torus2DiscDispWeight L m (z' - z) * (if z' = 0 then 1 - c else 1) * f z' := by
        split_ifs with hz'
        · subst hz'; ring
        · ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
        zero_sub]
    rw [hsplit_ite]
    ring

private theorem torus2DiscPair_hasSum_cdf (L : ℕ) [NeZero L] {m c q : ℝ}
    (hm : m ∈ Set.Icc (0 : ℝ) 1) (hc : c ∈ Set.Icc (0 : ℝ) 1)
    (hq : q ∈ Set.Ico (0 : ℝ) 1) (z : FiniteTorus 2 L) :
    HasSum (fun j : ℕ => (1 - q) * q ^ j * torus2DiscPairCdf L hm hc j z)
      (identityByDescent (torusMigration two_pos_disc m hm (L := L)) q c 0 z) := by
  let C := torusMigration two_pos_disc m hm (L := L)
  have hpart (k : ℕ) :
      ∑ j ∈ Finset.range k, (1 - q) * q ^ j * torus2DiscPairCdf L hm hc j z =
        finiteHorizon C q c k 0 z - q ^ k * torus2DiscPairCdf L hm hc k z := by
    rw [torus2DiscPair_finiteHorizon_eq L hm hc k z]
    induction k with
    | zero => simp [torus2DiscPairCdf_zero]
    | succ k ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
      ring
  have hlim_fh : Tendsto (fun k => finiteHorizon C q c k 0 z) atTop
      (𝓝 (identityByDescent C q c 0 z)) :=
    tendsto_finiteHorizon C q c ⟨hq.1, hq.2.le⟩ hc 0 z
  have hlim_rem : Tendsto (fun k => q ^ k * torus2DiscPairCdf L hm hc k z) atTop (𝓝 0) := by
    refine squeeze_zero (fun k => mul_nonneg (pow_nonneg hq.1 k)
        (torus2DiscPairCdf_nonneg L hm hc k z))
      (fun k => mul_le_of_le_one_right (pow_nonneg hq.1 k)
        (torus2DiscPairCdf_le_one L hm hc k z))
      (tendsto_pow_atTop_nhds_zero_of_lt_one hq.1 hq.2)
  have hlim_sum : Tendsto
      (fun k => ∑ j ∈ Finset.range k, (1 - q) * q ^ j * torus2DiscPairCdf L hm hc j z)
      atTop (𝓝 (identityByDescent C q c 0 z)) := by
    simpa only [sub_zero, ← hpart] using hlim_fh.sub hlim_rem
  exact (hasSum_iff_tendsto_nat_of_nonneg (fun j => mul_nonneg
    (mul_nonneg (sub_nonneg.2 hq.2.le) (pow_nonneg hq.1 j))
    (torus2DiscPairCdf_nonneg L hm hc j z)) (identityByDescent C q c 0 z)).2 hlim_sum

private theorem torus2DiscPair_laplace_eq_ibd (L : ℕ) [NeZero L] {m c h lam : ℝ}
    (hm : m ∈ Set.Icc (0 : ℝ) 1) (hc : c ∈ Set.Icc (0 : ℝ) 1)
    (hh : 0 < h) (hlam : 0 < lam) (z : FiniteTorus 2 L) :
    ∫ u in Set.Ioi (0 : ℝ),
        lam * Real.exp (-lam * u) * torus2DiscPairCdf L hm hc ⌊u * h⌋₊ z =
      identityByDescent (torusMigration two_pos_disc m hm (L := L))
        (Real.exp (-lam / h)) c 0 z := by
  let q : ℝ := Real.exp (-lam / h)
  have hq : q ∈ Set.Ico (0 : ℝ) 1 :=
    ⟨(Real.exp_pos _).le, Real.exp_lt_one_iff.2 (div_neg_of_neg_of_pos (neg_lt_zero.2 hlam) hh)⟩
  let g (u : ℝ) : ℝ := lam * Real.exp (-lam * u) * torus2DiscPairCdf L hm hc ⌊u * h⌋₊ z
  let A (j : ℕ) : Set ℝ := Set.Ioc ((j : ℝ) / h) (((j + 1 : ℕ) : ℝ) / h)
  have hUnion : Set.Ioi (0 : ℝ) = ⋃ j : ℕ, A j := by
    ext u
    simp only [Set.mem_Ioi, Set.mem_iUnion, Set.mem_Ioc, A]
    constructor
    · intro hu
      obtain ⟨j, hj⟩ : ∃ j : ℕ, (j : ℝ) < u * h ∧ u * h ≤ (j : ℝ) + 1 := by
        by_cases hint : (⌊u * h⌋₊ : ℝ) = u * h
        · have hpos : 0 < ⌊u * h⌋₊ := by
            by_contra h0
            have h0' : ⌊u * h⌋₊ = 0 := Nat.eq_zero_of_not_pos h0
            rw [h0', Nat.cast_zero] at hint
            have : 0 < u * h := mul_pos hu hh
            linarith
          refine ⟨⌊u * h⌋₊ - 1, ?_, ?_⟩
          · rw [Nat.cast_sub (Nat.succ_le_of_lt hpos), Nat.cast_one, hint]; linarith
          · rw [Nat.cast_sub (Nat.succ_le_of_lt hpos), Nat.cast_one, hint]; linarith
        · refine ⟨⌊u * h⌋₊, ?_, (Nat.lt_floor_add_one (u * h)).le⟩
          exact lt_of_le_of_ne (Nat.floor_le (mul_pos hu hh).le) hint
      refine ⟨j, (div_lt_iff₀ hh).2 hj.1, (le_div_iff₀ hh).2 ?_⟩
      push_cast; exact hj.2
    · rintro ⟨j, hjl, _⟩
      exact (div_nonneg (Nat.cast_nonneg j) hh.le).trans_lt hjl
  have hdisj : Pairwise fun i j => Disjoint (A i) (A j) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro u hi hj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hle : ((i + 1 : ℕ) : ℝ) / h ≤ (j : ℝ) / h :=
        div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hlt) hh.le
      linarith [hi.2, hj.1]
    · have hle : ((j + 1 : ℕ) : ℝ) / h ≤ (i : ℝ) / h :=
        div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hgt) hh.le
      linarith [hj.2, hi.1]
  have hint_piece (j : ℕ) :
      ∫ u in A j, g u = (1 - q) * q ^ j * torus2DiscPairCdf L hm hc j z := by
    have hae : ∀ᵐ u ∂(volume.restrict (A j)),
        g u = lam * Real.exp (-lam * u) * torus2DiscPairCdf L hm hc j z := by
      have hopen : ∀ᵐ u ∂(volume.restrict (A j)),
          u ∈ Set.Ioo ((j : ℝ) / h) (((j + 1 : ℕ) : ℝ) / h) := by
        rw [ae_restrict_iff' measurableSet_Ioc]
        have hdiff : A j \ Set.Ioo ((j : ℝ) / h) (((j + 1 : ℕ) : ℝ) / h) ⊆
            {(((j + 1 : ℕ) : ℝ) / h)} := by
          intro u hu
          have hle : u ≤ ((j + 1 : ℕ) : ℝ) / h := hu.1.2
          have hnot : ¬ u < ((j + 1 : ℕ) : ℝ) / h := fun hlt => hu.2 ⟨hu.1.1, hlt⟩
          exact Set.mem_singleton_iff.2 (le_antisymm hle (le_of_not_gt hnot))
        have hnull : volume (A j \ Set.Ioo ((j : ℝ) / h) (((j + 1 : ℕ) : ℝ) / h)) = 0 :=
          measure_mono_null hdiff (measure_singleton _)
        filter_upwards [compl_mem_ae_iff.2 hnull] with u hu hmem
        by_contra hnot
        exact hu ⟨hmem, hnot⟩
      filter_upwards [hopen] with u hu
      have hfl : ⌊u * h⌋₊ = j := by
        rw [Nat.floor_eq_iff (mul_nonneg ((div_nonneg (Nat.cast_nonneg j) hh.le).trans hu.1.le)
          hh.le)]
        constructor
        · exact ((div_lt_iff₀ hh).1 hu.1).le
        · have := (lt_div_iff₀ hh).1 hu.2
          push_cast at this; exact this
      simp only [g, hfl]
    rw [integral_congr_ae hae, integral_mul_const]
    have hint_exp :
        ∫ u in A j, lam * Real.exp (-lam * u) = (1 - q) * q ^ j := by
      rw [← intervalIntegral.integral_of_le
        (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ j) hh.le)]
      have hderiv : ∀ u ∈ Set.uIcc ((j : ℝ) / h) (((j + 1 : ℕ) : ℝ) / h),
          HasDerivAt (fun x => -Real.exp (-lam * x)) (lam * Real.exp (-lam * u)) u := fun u _ => by
        have h1 : HasDerivAt (fun x : ℝ => -lam * x) (-lam) u := by
          simpa using (hasDerivAt_id u).const_mul (-lam)
        have h2 := ((Real.hasDerivAt_exp (-lam * u)).comp u h1).neg
        have hfn : (fun x : ℝ => -Real.exp (-lam * x)) = -(Real.exp ∘ fun x => -lam * x) := rfl
        have hval : -(Real.exp (-lam * u) * -lam) = lam * Real.exp (-lam * u) := by ring
        rwa [← hfn, hval] at h2
      have hcont : Continuous (fun x => lam * Real.exp (-lam * x)) := by fun_prop
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
      have hq1 : Real.exp (-lam * ((j : ℝ) / h)) = q ^ j := by
        dsimp [q]
        rw [← Real.exp_nat_mul]
        congr 1; ring
      have hq2 : Real.exp (-lam * (((j + 1 : ℕ) : ℝ) / h)) = q ^ (j + 1) := by
        dsimp [q]
        rw [← Real.exp_nat_mul]
        congr 1; push_cast; ring
      rw [hq1, hq2, pow_succ]
      ring
    rw [hint_exp]
  have hg_int : IntegrableOn g (Set.Ioi (0 : ℝ)) volume := by
    have hdom : IntegrableOn (fun u => lam * Real.exp (-lam * u)) (Set.Ioi (0 : ℝ)) volume := by
      simpa [IntegrableOn, mul_comm] using
        (integrableOn_exp_mul_Ioi (neg_lt_zero.2 hlam) 0).const_mul lam
    have hmeas_fl : Measurable (fun u : ℝ => torus2DiscPairCdf L hm hc ⌊u * h⌋₊ z) :=
      (measurable_of_countable (f := fun j : ℕ => torus2DiscPairCdf L hm hc j z)).comp
        (Nat.measurable_floor.comp (measurable_id.mul_const h))
    have hmeas_g : Measurable g :=
      ((measurable_const.mul (Real.measurable_exp.comp (measurable_const.mul measurable_id))).mul
        hmeas_fl)
    refine hdom.mono' hmeas_g.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg hlam.le (Real.exp_pos _).le)
      (torus2DiscPairCdf_nonneg L hm hc _ z))]
    exact mul_le_of_le_one_right (mul_nonneg hlam.le (Real.exp_pos _).le)
      (torus2DiscPairCdf_le_one L hm hc _ z)
  have hg_int' : IntegrableOn g (⋃ j : ℕ, A j) volume := hUnion ▸ hg_int
  change ∫ u in Set.Ioi (0 : ℝ), g u = _
  rw [hUnion, integral_iUnion (fun _ => measurableSet_Ioc) hdisj hg_int']
  have htsum : ∑' j : ℕ, ∫ u in A j, g u =
      ∑' j : ℕ, (1 - q) * q ^ j * torus2DiscPairCdf L hm hc j z := by
    congr 1; ext j; exact hint_piece j
  rw [htsum]
  exact (torus2DiscPair_hasSum_cdf L hm hc hq z).tsum_eq

private theorem torus2_fourier_inversion_plus (L : ℕ) [NeZero L]
    (f : FiniteTorus 2 L → ℂ) (x : FiniteTorus 2 L) :
    ((L : ℂ) ^ 2) * f x =
      ∑ k : FiniteTorus 2 L,
        (∑ y : FiniteTorus 2 L, f y * torus2Char L k y) * torus2Char L k (-x) := by
  rw [torus2_fourier_inversion L f x, ← Equiv.sum_comp (Equiv.neg (FiniteTorus 2 L))]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Equiv.neg_apply]
  have hchar (a b : FiniteTorus 2 L) : torus2Char L (-a) b = torus2Char L a (-b) := by
    rw [torus2Char_symm L (-a) b, torus2Char_neg_right, torus2Char_symm L b a,
      ← torus2Char_neg_right]
  rw [hchar k x]
  congr 1
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [hchar k (-y), neg_neg]

private theorem torus2Disc_ibd_fourier_eq (L : ℕ) [NeZero L] {m c q : ℝ}
    (hm : m ∈ Set.Icc (0 : ℝ) 1) (hc : c ∈ Set.Ioc (0 : ℝ) 1)
    (hq : q ∈ Set.Ico (0 : ℝ) 1) :
    let C := torusMigration two_pos_disc m hm (L := L)
    let F := identityByDescent C q c 0
    let R (k : FiniteTorus 2 L) :=
      (q * (1 - m * torus2Eig L k) ^ 2) / (1 - q * (1 - m * torus2Eig L k) ^ 2)
    (∀ k : FiniteTorus 2 L,
        steppingFourier F (torus2Char L k) = ((c * (1 - F 0) * R k : ℝ) : ℂ)) ∧
      c * (1 - F 0) =
        (L : ℝ) ^ 2 / ((L : ℝ) ^ 2 / c + ∑ k : FiniteTorus 2 L, R k) := by
  intro C F R
  have hL : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  have hL2 : (0 : ℝ) < (L : ℝ) ^ 2 := by positivity
  have hR_nonneg (k : FiniteTorus 2 L) : 0 ≤ R k := by
    have hlam := torus2Eig_nonneg L k
    have hlam2 := torus2Eig_le_two L k
    have hsq_le : (1 - m * torus2Eig L k) ^ 2 ≤ 1 := by
      have habs : |1 - m * torus2Eig L k| ≤ 1 := by
        rw [abs_le]
        constructor <;> nlinarith [hm.1, hm.2]
      nlinarith [sq_abs (1 - m * torus2Eig L k), abs_nonneg (1 - m * torus2Eig L k)]
    have hden : 0 < 1 - q * (1 - m * torus2Eig L k) ^ 2 := by
      have h1 : q * (1 - m * torus2Eig L k) ^ 2 ≤ q :=
        mul_le_of_le_one_right hq.1 hsq_le
      linarith [hq.2]
    exact div_nonneg (mul_nonneg hq.1 (sq_nonneg _)) hden.le
  have hF_hat (k : FiniteTorus 2 L) :
      steppingFourier F (torus2Char L k) = ((c * (1 - F 0) * R k : ℝ) : ℂ) := by
    have h1 := steppingFourier_identityByDescent (nearestNeighborWeight 2 L m)
      (nearestNeighborWeight_nonneg m hm) (nearestNeighborWeight_sum two_pos_disc m)
      (nearestNeighborWeight_symmetric m) q c hq ⟨hc.1.le, hc.2⟩ (torus2Char L k)
    change steppingFourier F (torus2Char L k) = _ at h1
    rw [h1, nearestNeighborWeight_fourier, nearestNeighborSymbol_torus2Char]
    dsimp only [R, F, C, torusMigration]
    push_cast
    rw [mul_div_assoc]
  refine ⟨hF_hat, ?_⟩
  have hinv := torus2_fourier_inversion_plus L (fun z => (F z : ℂ)) 0
  have hsum_char : ∑ k : FiniteTorus 2 L,
      (∑ z : FiniteTorus 2 L, (F z : ℂ) * torus2Char L k z) * torus2Char L k (-0) =
      ∑ k : FiniteTorus 2 L, ((c * (1 - F 0) * R k : ℝ) : ℂ) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [neg_zero, (torus2Char L k).map_zero_eq_one, mul_one]
    exact hF_hat k
  rw [hsum_char, ← Complex.ofReal_sum] at hinv
  have hreal : (L : ℝ) ^ 2 * F 0 = ∑ k : FiniteTorus 2 L, c * (1 - F 0) * R k := by
    have hre := congrArg Complex.re hinv
    have hcast : ((L : ℂ) ^ 2) * (F 0 : ℂ) = (((L : ℝ) ^ 2 * F 0 : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, Complex.ofReal_re, Complex.ofReal_re] at hre
    exact hre
  rw [← Finset.mul_sum] at hreal
  have hsum_R_nn : 0 ≤ ∑ k : FiniteTorus 2 L, R k := Finset.sum_nonneg fun k _ => hR_nonneg k
  have hden_pos : 0 < (L : ℝ) ^ 2 / c + ∑ k : FiniteTorus 2 L, R k :=
    add_pos_of_pos_of_nonneg (div_pos hL2 hc.1) hsum_R_nn
  have hEq : c * (1 - F 0) * ((L : ℝ) ^ 2 / c + ∑ k : FiniteTorus 2 L, R k) = (L : ℝ) ^ 2 := by
    have hc_ne : c ≠ 0 := hc.1.ne'
    field_simp [hc_ne]
    linarith
  exact eq_div_of_mul_eq hden_pos.ne' hEq

private theorem torus2Disc_ibd_avg_eq (L : ℕ) [NeZero L] {m c q : ℝ}
    (hm : m ∈ Set.Icc (0 : ℝ) 1) (hc : c ∈ Set.Ioc (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    let C := torusMigration two_pos_disc m hm (L := L)
    let R (k : FiniteTorus 2 L) :=
      (q * (1 - m * torus2Eig L k) ^ 2) / (1 - q * (1 - m * torus2Eig L k) ^ 2)
    ((L : ℝ) ^ 2)⁻¹ * ∑ z : FiniteTorus 2 L, identityByDescent C q c 0 z =
      1 / (1 + ((1 - q) / q) * ((L : ℝ) ^ 2 / c +
        ∑ k ∈ (Finset.univ : Finset (FiniteTorus 2 L)).erase 0, R k)) := by
  intro C R
  have hL : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  have hL2 : (0 : ℝ) < (L : ℝ) ^ 2 := by positivity
  obtain ⟨hF_hat, hcF0⟩ := torus2Disc_ibd_fourier_eq L hm hc ⟨hq.1.le, hq.2⟩
  have hhat0 := hF_hat 0
  have hsum_F : ∑ z : FiniteTorus 2 L, identityByDescent C q c 0 z =
      c * (1 - identityByDescent C q c 0 0) * R 0 := by
    have hre := congrArg Complex.re hhat0
    have hlhs : (steppingFourier (identityByDescent C q c 0) (torus2Char L 0)).re =
        ∑ z : FiniteTorus 2 L, identityByDescent C q c 0 z := by
      unfold steppingFourier
      have hterm (z : FiniteTorus 2 L) :
          (identityByDescent C q c 0 z : ℂ) * torus2Char L 0 z =
            (identityByDescent C q c 0 z : ℂ) := by
        rw [torus2Char_zero_left, mul_one]
      simp_rw [hterm, ← Complex.ofReal_sum, Complex.ofReal_re]
    rw [hlhs, Complex.ofReal_re] at hre
    exact hre
  have hR0 : R 0 = q / (1 - q) := by
    dsimp only [R]
    rw [torus2Eig_zero L]
    ring
  have hsum_split : ∑ k : FiniteTorus 2 L, R k =
      R 0 + ∑ k ∈ (Finset.univ : Finset (FiniteTorus 2 L)).erase 0, R k := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : FiniteTorus 2 L))]
  have hq0 : q ≠ 0 := hq.1.ne'
  have h1q : 1 - q ≠ 0 := (sub_pos.2 hq.2).ne'
  have hR_nn (k : FiniteTorus 2 L) : 0 ≤ R k := by
    have hlam := torus2Eig_nonneg L k
    have hlam2 := torus2Eig_le_two L k
    have hsq_le : (1 - m * torus2Eig L k) ^ 2 ≤ 1 := by
      have habs : |1 - m * torus2Eig L k| ≤ 1 := by
        rw [abs_le]
        constructor <;> nlinarith [hm.1, hm.2]
      nlinarith [sq_abs (1 - m * torus2Eig L k), abs_nonneg (1 - m * torus2Eig L k)]
    have hden : 0 < 1 - q * (1 - m * torus2Eig L k) ^ 2 := by
      have h1 : q * (1 - m * torus2Eig L k) ^ 2 ≤ q := mul_le_of_le_one_right hq.1.le hsq_le
      linarith [hq.2]
    exact div_nonneg (mul_nonneg hq.1.le (sq_nonneg _)) hden.le
  set S : ℝ := (L : ℝ) ^ 2 / c +
    ∑ k ∈ (Finset.univ : Finset (FiniteTorus 2 L)).erase 0, R k
  have hS_pos : 0 < S :=
    add_pos_of_pos_of_nonneg (div_pos hL2 hc.1) (Finset.sum_nonneg fun k _ => hR_nn k)
  rw [hsum_F, hcF0, hsum_split, hR0]
  have hden1 : (L : ℝ) ^ 2 / c + (q / (1 - q) +
      ∑ k ∈ (Finset.univ : Finset (FiniteTorus 2 L)).erase 0, R k) = q / (1 - q) + S := by
    dsimp only [S]; ring
  rw [hden1]
  have hpos1 : 0 < q / (1 - q) + S := add_pos (div_pos hq.1 (sub_pos.2 hq.2)) hS_pos
  have hpos2 : 0 < 1 + (1 - q) / q * S :=
    add_pos zero_lt_one (mul_pos (div_pos (sub_pos.2 hq.2) hq.1) hS_pos)
  field_simp [hL2.ne', hq0, h1q, hpos1.ne', hpos2.ne']

/-- Source: berestycki2009, sec. 5.4, Thm. 5.8, Eqs. 141–142, pp. 143–144. -/
theorem torus2DiscPair_uniform_cdf_tendsto
    (L : ℕ → ℕ) [∀ n, NeZero (L n)] (m c : ℕ → ℝ) {η : ℝ} (hη : 0 < η)
    (hL : Tendsto (fun n => (L n : ℝ)) atTop atTop)
    (hm : ∀ n, 0 < m n ∧ m n ≤ 1 - η) (hc : ∀ n, 0 < c n ∧ c n ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) :
    let h (n : ℕ) := (L n : ℝ) ^ 2 / c n + (L n : ℝ) ^ 2 * Real.log (L n : ℝ) / (Real.pi * m n)
    Tendsto (fun n =>
      ((L n : ℝ) ^ 2)⁻¹ * ∑ z : FiniteTorus 2 (L n),
        torus2DiscPairCdf (L n) ⟨(hm n).1.le, by linarith [(hm n).2]⟩
          ⟨(hc n).1.le, (hc n).2⟩ ⌊t * h n⌋₊ z)
      atTop (𝓝 (1 - Real.exp (-t))) := by
  intro h
  have hmI : ∀ n, m n ∈ Set.Icc (0 : ℝ) 1 := fun n => ⟨(hm n).1.le, by linarith [(hm n).2]⟩
  have hcI : ∀ n, c n ∈ Set.Icc (0 : ℝ) 1 := fun n => ⟨(hc n).1.le, (hc n).2⟩
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp only [zero_mul, Nat.floor_zero, neg_zero, Real.exp_zero, sub_self]
    refine tendsto_const_nhds.congr fun n => ?_
    symm
    have h0 : ∑ z : FiniteTorus 2 (L n),
        torus2DiscPairCdf (L n) (hmI n) (hcI n) 0 z = 0 :=
      Finset.sum_eq_zero fun z _ => torus2DiscPairCdf_zero _ _ _ z
    rw [h0, mul_zero]
  let hpos (n : ℕ) : ℝ := max 1 (h n)
  let F (n : ℕ) (u : ℝ) : ℝ :=
    ((L n : ℝ) ^ 2)⁻¹ * ∑ z : FiniteTorus 2 (L n),
      torus2DiscPairCdf (L n) (hmI n) (hcI n) ⌊u * hpos n⌋₊ z
  have hh_atTop : Tendsto h atTop atTop := by
    have h1 : Tendsto (fun n => (L n : ℝ) ^ 2) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hL
    refine tendsto_atTop_mono' atTop ?_ h1
    filter_upwards [hL.eventually_ge_atTop 2] with n hn
    have hLpos : (0 : ℝ) < (L n : ℝ) := by linarith
    have hlog : 0 < Real.log (L n : ℝ) := Real.log_pos (by linarith)
    have h1n : (L n : ℝ) ^ 2 ≤ (L n : ℝ) ^ 2 / c n :=
      le_div_iff₀ (hc n).1 |>.2 (mul_le_of_le_one_right (sq_nonneg _) (hc n).2)
    have h2n : 0 ≤ (L n : ℝ) ^ 2 * Real.log (L n : ℝ) / (Real.pi * m n) :=
      div_nonneg (mul_nonneg (sq_nonneg _) hlog.le) (mul_nonneg Real.pi_pos.le (hm n).1.le)
    dsimp only [h]
    linarith
  have hF_lim : Tendsto (fun n => F n t) atTop (𝓝 (1 - Real.exp (-t))) := by
    refine tendsto_cdf_of_laplace_exp F ?_ ?_ ?_ ?_ ht_pos
    · intro n u _ v _ huv
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ =>
        torus2DiscPairCdf_mono (L n) (hmI n) (hcI n) z
          (Nat.floor_mono (mul_le_mul_of_nonneg_right huv (by positivity)))) (by positivity)
    · intro n u _
      have hL2 : (0 : ℝ) < (L n : ℝ) ^ 2 := by
        have : (0 : ℝ) < L n := Nat.cast_pos.2 (NeZero.pos (L n))
        positivity
      constructor
      · exact mul_nonneg (inv_nonneg.2 hL2.le)
          (Finset.sum_nonneg fun z _ => torus2DiscPairCdf_nonneg _ _ _ _ z)
      · have hle : ∑ z : FiniteTorus 2 (L n),
            torus2DiscPairCdf (L n) (hmI n) (hcI n) ⌊u * hpos n⌋₊ z ≤ (L n : ℝ) ^ 2 := by
          calc
            _ ≤ ∑ _z : FiniteTorus 2 (L n), (1 : ℝ) :=
              Finset.sum_le_sum fun z _ => torus2DiscPairCdf_le_one _ _ _ _ z
            _ = (L n : ℝ) ^ 2 := by simp [FiniteTorus, ZMod.card]
        calc
          _ ≤ ((L n : ℝ) ^ 2)⁻¹ * (L n : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_left hle (inv_nonneg.2 hL2.le)
          _ = 1 := inv_mul_cancel₀ hL2.ne'
    · intro n
      have hmeas : Measurable (F n) := by
        refine measurable_const.mul (Finset.measurable_sum _ fun z _ => ?_)
        exact (measurable_of_countable
            (f := fun j : ℕ => torus2DiscPairCdf (L n) (hmI n) (hcI n) j z)).comp
          (Nat.measurable_floor.comp (measurable_id.mul_const (hpos n)))
      exact hmeas.aestronglyMeasurable
    · intro k hk
      have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 (by omega)
      have hres := torus2_discrete_resolvent_tendsto L m c hη hL hm (fun n => (hc n).1) hkpos
      have hratio : Tendsto (fun n =>
          ((1 - Real.exp (-(k : ℝ) / h n)) / Real.exp (-(k : ℝ) / h n)) *
            ((L n : ℝ) ^ 2 / c n +
              ∑ ξ ∈ (Finset.univ : Finset (FiniteTorus 2 (L n))).erase 0,
                (Real.exp (-(k : ℝ) / h n) * (1 - m n * torus2Eig (L n) ξ) ^ 2) /
                  (1 - Real.exp (-(k : ℝ) / h n) * (1 - m n * torus2Eig (L n) ξ) ^ 2)))
          atTop (𝓝 (k : ℝ)) := by
        have hstep1 : Tendsto (fun n =>
            ((1 - Real.exp (-(k : ℝ) / h n)) / Real.exp (-(k : ℝ) / h n)) * h n)
            atTop (𝓝 (k : ℝ)) := by
          have hzero : Tendsto (fun n => (k : ℝ) / h n) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop hh_atTop
          have hderiv : HasDerivAt (fun x : ℝ => Real.exp x - 1) 1 0 := by
            simpa using (Real.hasDerivAt_exp 0).sub_const 1
          have hslope : Tendsto (fun x : ℝ => (Real.exp x - 1) / x) (𝓝[≠] 0) (𝓝 1) := by
            have h1 : Tendsto (fun t : ℝ => t⁻¹ * (Real.exp t - 1)) (𝓝[≠] 0) (𝓝 1) := by
              simpa [hasDerivAt_iff_tendsto_slope_zero, slope] using hderiv
            exact h1.congr fun t => by rw [div_eq_inv_mul]
          have hne0 : ∀ᶠ n in atTop, (k : ℝ) / h n ≠ 0 := by
            filter_upwards [hh_atTop.eventually_gt_atTop 0] with n hn
            exact (div_pos hkpos hn).ne'
          have hcomp : Tendsto (fun n => (Real.exp ((k : ℝ) / h n) - 1) / ((k : ℝ) / h n))
              atTop (𝓝 1) :=
            hslope.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hzero hne0)
          have hmul : Tendsto (fun n =>
              (k : ℝ) * ((Real.exp ((k : ℝ) / h n) - 1) / ((k : ℝ) / h n)))
              atTop (𝓝 ((k : ℝ) * 1)) := tendsto_const_nhds.mul hcomp
          rw [mul_one] at hmul
          refine hmul.congr' ?_
          filter_upwards [hh_atTop.eventually_gt_atTop 0] with n hn
          have hexp : (1 - Real.exp (-(k : ℝ) / h n)) / Real.exp (-(k : ℝ) / h n) =
              Real.exp ((k : ℝ) / h n) - 1 := by
            rw [neg_div, Real.exp_neg, div_inv_eq_mul, sub_mul, one_mul,
              inv_mul_cancel₀ (Real.exp_pos _).ne']
          rw [hexp]
          field_simp [hkpos.ne', hn.ne']
        have hstep2 : Tendsto (fun n =>
            ((L n : ℝ) ^ 2 / c n +
              ∑ ξ ∈ (Finset.univ : Finset (FiniteTorus 2 (L n))).erase 0,
                (Real.exp (-(k : ℝ) / h n) * (1 - m n * torus2Eig (L n) ξ) ^ 2) /
                  (1 - Real.exp (-(k : ℝ) / h n) * (1 - m n * torus2Eig (L n) ξ) ^ 2)) / h n)
            atTop (𝓝 1) := by
          refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero'
            (Eventually.of_forall fun _ => norm_nonneg _) ?_
            (tendsto_iff_norm_sub_tendsto_zero.1 hres))
          filter_upwards [hL.eventually_ge_atTop 4] with n hLn
          have hLpos : (0 : ℝ) < (L n : ℝ) := by linarith
          have hlog : 0 < Real.log (L n : ℝ) := Real.log_pos (by linarith)
          set A : ℝ := (L n : ℝ) ^ 2 / c n
          set D : ℝ := (L n : ℝ) ^ 2 * Real.log (L n : ℝ) / (Real.pi * m n)
          set S : ℝ := ∑ ξ ∈ (Finset.univ : Finset (FiniteTorus 2 (L n))).erase 0,
            (Real.exp (-(k : ℝ) / h n) * (1 - m n * torus2Eig (L n) ξ) ^ 2) /
              (1 - Real.exp (-(k : ℝ) / h n) * (1 - m n * torus2Eig (L n) ξ) ^ 2)
          have hA_pos : 0 < A := div_pos (sq_pos_of_pos hLpos) (hc n).1
          have hD_pos : 0 < D := div_pos (mul_pos (sq_pos_of_pos hLpos) hlog)
            (mul_pos Real.pi_pos (hm n).1)
          have hAD : h n = A + D := rfl
          have heq : (A + S) / h n - 1 = (D / (A + D)) * (S / D - 1) := by
            rw [hAD]
            field_simp [hD_pos.ne', (add_pos hA_pos hD_pos).ne']
            ring
          rw [Real.norm_eq_abs, Real.norm_eq_abs, heq, abs_mul,
            abs_of_pos (div_pos hD_pos (add_pos hA_pos hD_pos))]
          exact mul_le_of_le_one_left (abs_nonneg _)
            ((div_le_one (add_pos hA_pos hD_pos)).2 (by linarith))
        have hprod := hstep1.mul hstep2
        rw [mul_one] at hprod
        refine hprod.congr' ?_
        filter_upwards [hh_atTop.eventually_gt_atTop 0] with n hn
        field_simp [hn.ne']
      have hinv_lim : Tendsto (fun n =>
          1 / (1 + ((1 - Real.exp (-(k : ℝ) / h n)) / Real.exp (-(k : ℝ) / h n)) *
            ((L n : ℝ) ^ 2 / c n +
              ∑ ξ ∈ (Finset.univ : Finset (FiniteTorus 2 (L n))).erase 0,
                (Real.exp (-(k : ℝ) / h n) * (1 - m n * torus2Eig (L n) ξ) ^ 2) /
                  (1 - Real.exp (-(k : ℝ) / h n) * (1 - m n * torus2Eig (L n) ξ) ^ 2))))
          atTop (𝓝 (1 / (1 + (k : ℝ)))) :=
        tendsto_const_nhds.div (tendsto_const_nhds.add hratio) (by positivity)
      refine hinv_lim.congr' ?_
      filter_upwards [hh_atTop.eventually_ge_atTop 1] with n hn
      have hmax : hpos n = h n := max_eq_right hn
      have hhn : 0 < h n := by linarith
      have hq : Real.exp (-(k : ℝ) / h n) ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨Real.exp_pos _, Real.exp_lt_one_iff.2 (div_neg_of_neg_of_pos (neg_lt_zero.2 hkpos) hhn)⟩
      rw [← torus2Disc_ibd_avg_eq (L n) (hmI n) (hc n) hq]
      have hint_term (z : FiniteTorus 2 (L n)) :
          IntegrableOn (fun u => (k : ℝ) * Real.exp (-(k : ℝ) * u) *
            torus2DiscPairCdf (L n) (hmI n) (hcI n) ⌊u * hpos n⌋₊ z) (Set.Ioi (0 : ℝ)) volume := by
        have hdom : IntegrableOn (fun u => (k : ℝ) * Real.exp (-(k : ℝ) * u))
            (Set.Ioi (0 : ℝ)) volume := by
          simpa [IntegrableOn, mul_comm] using
            (integrableOn_exp_mul_Ioi (neg_lt_zero.2 hkpos) 0).const_mul (k : ℝ)
        have hmeas : Measurable (fun u : ℝ => (k : ℝ) * Real.exp (-(k : ℝ) * u) *
            torus2DiscPairCdf (L n) (hmI n) (hcI n) ⌊u * hpos n⌋₊ z) :=
          (measurable_const.mul (Real.measurable_exp.comp (measurable_const.mul measurable_id))).mul
            ((measurable_of_countable
              (f := fun j : ℕ => torus2DiscPairCdf (L n) (hmI n) (hcI n) j z)).comp
              (Nat.measurable_floor.comp (measurable_id.mul_const (hpos n))))
        refine hdom.mono' hmeas.aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg hkpos.le (Real.exp_pos _).le)
          (torus2DiscPairCdf_nonneg _ _ _ _ z))]
        exact mul_le_of_le_one_right (mul_nonneg hkpos.le (Real.exp_pos _).le)
          (torus2DiscPairCdf_le_one _ _ _ _ z)
      have hrew : (fun u : ℝ => (k : ℝ) * Real.exp (-(k : ℝ) * u) * F n u) =
          (fun u : ℝ => ((L n : ℝ) ^ 2)⁻¹ * ∑ z : FiniteTorus 2 (L n),
            ((k : ℝ) * Real.exp (-(k : ℝ) * u) *
              torus2DiscPairCdf (L n) (hmI n) (hcI n) ⌊u * hpos n⌋₊ z)) := by
        ext u; dsimp only [F]; rw [← mul_assoc, mul_comm ((k : ℝ) * Real.exp (-(k : ℝ) * u)),
          mul_assoc, Finset.mul_sum]
      rw [hrew, integral_const_mul, integral_finsetSum _ (fun z _ => hint_term z)]
      congr 1
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [hmax, torus2DiscPair_laplace_eq_ibd (L n) (hmI n) (hcI n) hhn hkpos z]
  refine hF_lim.congr' ?_
  filter_upwards [hh_atTop.eventually_ge_atTop 1] with n hn
  have hmax : hpos n = h n := max_eq_right hn
  simp only [F, hmax]

private theorem abs_disc_transfer_sub_resolvent_le {m lam q : ℝ}
    (hm0 : 0 < m) (hm1 : m ≤ 1 / 2) (hlam0 : 0 ≤ lam) (hlam2 : lam ≤ 2)
    (hq0 : 0 < q) (hq1 : q < 1) :
    |(q * (1 - m * lam) ^ 2) / (1 - q * (1 - m * lam) ^ 2) -
      1 / ((1 - q) / q + 2 * m * lam)| ≤ 3 / 2 := by
  set a : ℝ := m * lam
  set μ : ℝ := (1 - q) / q
  have ha0 : 0 ≤ a := mul_nonneg hm0.le hlam0
  have ha1 : a ≤ 1 := by nlinarith
  have hμ0 : 0 < μ := div_pos (sub_pos.2 hq1) hq0
  have h2a_ge : a ≤ 2 * a - a ^ 2 := by nlinarith
  have h2a_nn : 0 ≤ 2 * a - a ^ 2 := by linarith
  have hden1 : 0 < μ + (2 * a - a ^ 2) := by linarith
  have hden2 : 0 < μ + 2 * a := by linarith
  have hdenq : 1 - q * (1 - a) ^ 2 = q * (μ + (2 * a - a ^ 2)) := by
    dsimp only [μ]
    field_simp [hq0.ne']
    ring
  have hrew : (q * (1 - a) ^ 2) / (1 - q * (1 - a) ^ 2) =
      1 / (μ + (2 * a - a ^ 2)) - (2 * a - a ^ 2) / (μ + (2 * a - a ^ 2)) := by
    rw [hdenq]
    field_simp [hq0.ne', hden1.ne']
    ring
  have h2a_eq : μ + 2 * m * lam = μ + 2 * a := by dsimp only [a]; ring
  rw [hrew, h2a_eq]
  have hterm1 : |1 / (μ + (2 * a - a ^ 2)) - 1 / (μ + 2 * a)| ≤ 1 / 2 := by
    have hdiff : 1 / (μ + (2 * a - a ^ 2)) - 1 / (μ + 2 * a) =
        a ^ 2 / ((μ + (2 * a - a ^ 2)) * (μ + 2 * a)) := by
      rw [div_sub_div _ _ hden1.ne' hden2.ne']
      ring
    rw [hdiff, abs_of_nonneg (div_nonneg (sq_nonneg a) (mul_pos hden1 hden2).le),
      div_le_iff₀ (mul_pos hden1 hden2)]
    nlinarith
  have hterm2 : |(2 * a - a ^ 2) / (μ + (2 * a - a ^ 2))| ≤ 1 := by
    rw [abs_of_nonneg (div_nonneg h2a_nn hden1.le), div_le_one hden1]
    linarith
  have htri : (1 / (μ + (2 * a - a ^ 2)) - (2 * a - a ^ 2) / (μ + (2 * a - a ^ 2))) -
      1 / (μ + 2 * a) =
      (1 / (μ + (2 * a - a ^ 2)) - 1 / (μ + 2 * a)) -
        (2 * a - a ^ 2) / (μ + (2 * a - a ^ 2)) := by ring
  rw [htri]
  calc
    _ ≤ |1 / (μ + (2 * a - a ^ 2)) - 1 / (μ + 2 * a)| +
        |(2 * a - a ^ 2) / (μ + (2 * a - a ^ 2))| := abs_sub _ _
    _ ≤ 1 / 2 + 1 := add_le_add hterm1 hterm2
    _ = 3 / 2 := by norm_num

private theorem sqrt_div_cancel {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    (1 / (2 * (a ^ 2 * Real.sqrt b / c))) * (a ^ 2 * b / (2 * d * c)) =
      Real.sqrt b / (4 * d) := by
  have hs : 0 < Real.sqrt b := Real.sqrt_pos.2 hb
  have hsq : Real.sqrt b * Real.sqrt b = b := Real.mul_self_sqrt hb.le
  field_simp [ha.ne', hc.ne', hd.ne', hs.ne']
  nlinarith

/-- Source: berestycki2009, sec. 5.4, Thm. 5.8, Eqs. 141–142, pp. 143–144. -/
theorem torus2DiscPair_macroscopic_shortTime_tendsto_zero
    (L : ℕ → ℕ) [∀ n, NeZero (L n)] (m c : ℕ → ℝ)
    (hL : Tendsto (fun n => (L n : ℝ)) atTop atTop)
    (hm : ∀ n, 0 < m n ∧ m n ≤ 1 / 2) (hc : ∀ n, 0 < c n ∧ c n ≤ 1)
    {c_dist : ℝ} (hc_dist : 0 < c_dist)
    (z : ∀ n, FiniteTorus 2 (L n))
    (hz : ∀ᶠ n in atTop, c_dist * (L n : ℝ) ≤
      (max (torusDist (L n) (z n 0)) (torusDist (L n) (z n 1)) : ℝ)) :
    let s (n : ℕ) := ⌊(L n : ℝ) ^ 2 * Real.sqrt (Real.log (L n : ℝ)) / m n⌋₊
    Tendsto (fun n =>
      torus2DiscPairCdf (L n) ⟨(hm n).1.le, by linarith [(hm n).2]⟩
        ⟨(hc n).1.le, (hc n).2⟩ (s n) (z n))
      atTop (𝓝 0) := by
  intro s
  have hmI : ∀ n, m n ∈ Set.Icc (0 : ℝ) 1 := fun n => ⟨(hm n).1.le, by linarith [(hm n).2]⟩
  have hcI : ∀ n, c n ∈ Set.Icc (0 : ℝ) 1 := fun n => ⟨(hc n).1.le, (hc n).2⟩
  have hlog_atTop : Tendsto (fun n => Real.log (L n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp hL
  have hsqrt_atTop : Tendsto (fun n => Real.sqrt (Real.log (L n : ℝ))) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp hlog_atTop
  have hinv_sqrt : Tendsto (fun n => (Real.sqrt (Real.log (L n : ℝ)))⁻¹) atTop (𝓝 0) :=
    hsqrt_atTop.inv_tendsto_atTop
  have hinv_log : Tendsto (fun n => (Real.log (L n : ℝ))⁻¹) atTop (𝓝 0) :=
    hlog_atTop.inv_tendsto_atTop
  obtain ⟨Cgreen, hCgreen, hgreen⟩ := torus2_greenSum_asymp
  have hlim_rhs : Tendsto (fun n =>
      Real.exp 1 * ((4 * Real.pi) * (Real.sqrt (Real.log (L n : ℝ)))⁻¹ +
        (2 * Real.pi * (4 / c_dist + 7 / 8)) * (Real.log (L n : ℝ))⁻¹))
      atTop (𝓝 0) := by
    have h1 := (tendsto_const_nhds (x := 4 * Real.pi)).mul hinv_sqrt
    have h2 := (tendsto_const_nhds (x := 2 * Real.pi * (4 / c_dist + 7 / 8))).mul hinv_log
    simpa using (tendsto_const_nhds (x := Real.exp 1)).mul (h1.add h2)
  refine squeeze_zero' (Eventually.of_forall fun n => torus2DiscPairCdf_nonneg _ _ _ _ _)
    ?_ hlim_rhs
  have hev_log : ∀ᶠ n in atTop,
      Real.log (L n : ℝ) ≥ max 16 (4 * Real.pi * Cgreen + 8) :=
    hlog_atTop.eventually_ge_atTop _
  filter_upwards [hL.eventually_ge_atTop 4, hz, hev_log] with n hLn hzn hlogn
  have hL4 : 4 ≤ L n := by exact_mod_cast hLn
  have hL2 : 2 ≤ L n := by omega
  have hLpos : (0 : ℝ) < (L n : ℝ) := by linarith
  have hlog_pos : 0 < Real.log (L n : ℝ) := by
    have : (16 : ℝ) ≤ Real.log (L n : ℝ) := (le_max_left _ _).trans hlogn
    linarith
  have hsqrt_ge4 : 4 ≤ Real.sqrt (Real.log (L n : ℝ)) := by
    have h16 : (16 : ℝ) ≤ Real.log (L n : ℝ) := (le_max_left _ _).trans hlogn
    have := Real.sqrt_le_sqrt h16
    have h4 : Real.sqrt 16 = 4 := by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  have hmn : 0 < m n := (hm n).1
  have hm_half : m n ≤ 1 / 2 := (hm n).2
  have hcn : 0 < c n := (hc n).1
  set Sreal : ℝ := (L n : ℝ) ^ 2 * Real.sqrt (Real.log (L n : ℝ)) / m n
  have hSreal_ge : 1 ≤ Sreal := by
    dsimp only [Sreal]
    rw [le_div_iff₀ hmn]
    nlinarith [sq_nonneg ((L n : ℝ) - 4)]
  set q : ℝ := Real.exp (-(1 : ℝ) / ((s n : ℝ) + 1))
  have hs1_pos : (0 : ℝ) < (s n : ℝ) + 1 := by positivity
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.2 (div_neg_of_neg_of_pos (by norm_num) hs1_pos)
  let C := torusMigration two_pos_disc (m n) (hmI n) (L := L n)
  let F := identityByDescent C q (c n) 0
  have hmarkov : torus2DiscPairCdf (L n) (hmI n) (hcI n) (s n) (z n) ≤ Real.exp 1 * F (z n) := by
    have hq_pow : Real.exp (-1) ≤ q ^ (s n) := by
      dsimp only [q]
      rw [← Real.exp_nat_mul, Real.exp_le_exp]
      have hle : (s n : ℝ) / ((s n : ℝ) + 1) ≤ 1 := (div_le_one hs1_pos).2 (by linarith)
      have heq : (s n : ℝ) * (-1 / ((s n : ℝ) + 1)) = -((s n : ℝ) / ((s n : ℝ) + 1)) := by ring
      rw [heq]; linarith
    have hle_fh : q ^ (s n) * torus2DiscPairCdf (L n) (hmI n) (hcI n) (s n) (z n) ≤
        finiteHorizon C q (c n) (s n) 0 (z n) := by
      rw [torus2DiscPair_finiteHorizon_eq (L n) (hmI n) (hcI n)]
      have hterm_ge (j : ℕ) (hj : j ∈ Finset.range (s n)) :
          q ^ (s n) * (torus2DiscPairCdf (L n) (hmI n) (hcI n) (j + 1) (z n) -
              torus2DiscPairCdf (L n) (hmI n) (hcI n) j (z n)) ≤
            q ^ (j + 1) * (torus2DiscPairCdf (L n) (hmI n) (hcI n) (j + 1) (z n) -
              torus2DiscPairCdf (L n) (hmI n) (hcI n) j (z n)) := by
        have hdiff : 0 ≤ torus2DiscPairCdf (L n) (hmI n) (hcI n) (j + 1) (z n) -
            torus2DiscPairCdf (L n) (hmI n) (hcI n) j (z n) :=
          sub_nonneg.2 (torus2DiscPairCdf_mono _ _ _ _ (Nat.le_succ j))
        have hpow : q ^ (s n) ≤ q ^ (j + 1) :=
          pow_le_pow_of_le_one hq0.le hq1.le (Nat.succ_le_of_lt (Finset.mem_range.1 hj))
        exact mul_le_mul_of_nonneg_right hpow hdiff
      calc
        q ^ (s n) * torus2DiscPairCdf (L n) (hmI n) (hcI n) (s n) (z n) =
            q ^ (s n) * ∑ j ∈ Finset.range (s n),
              (torus2DiscPairCdf (L n) (hmI n) (hcI n) (j + 1) (z n) -
                torus2DiscPairCdf (L n) (hmI n) (hcI n) j (z n)) := by
          rw [Finset.sum_range_sub (fun j => torus2DiscPairCdf (L n) (hmI n) (hcI n) j (z n)),
            torus2DiscPairCdf_zero, sub_zero]
        _ = ∑ j ∈ Finset.range (s n), q ^ (s n) *
              (torus2DiscPairCdf (L n) (hmI n) (hcI n) (j + 1) (z n) -
                torus2DiscPairCdf (L n) (hmI n) (hcI n) j (z n)) := Finset.mul_sum _ _ _
        _ ≤ _ := Finset.sum_le_sum hterm_ge
    have hfh_le' : finiteHorizon C q (c n) (s n) 0 (z n) ≤ F (z n) :=
      (finiteHorizon_monotone C q (c n) ⟨hq0.le, hq1.le⟩ (hcI n) 0 (z n)).ge_of_tendsto
        (tendsto_finiteHorizon C q (c n) ⟨hq0.le, hq1.le⟩ (hcI n) 0 (z n)) (s n)
    have h1 : Real.exp (-1) * torus2DiscPairCdf (L n) (hmI n) (hcI n) (s n) (z n) ≤ F (z n) :=
      (mul_le_mul_of_nonneg_right hq_pow (torus2DiscPairCdf_nonneg _ _ _ _ _)).trans
        (hle_fh.trans hfh_le')
    have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos 1).le
    rwa [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at h2
  refine hmarkov.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos 1).le)
  let R (k : FiniteTorus 2 (L n)) : ℝ :=
    (q * (1 - m n * torus2Eig (L n) k) ^ 2) / (1 - q * (1 - m n * torus2Eig (L n) k) ^ 2)
  set μ : ℝ := (1 - q) / q
  have hμ0 : 0 < μ := div_pos (sub_pos.2 hq1) hq0
  have hμ_le : μ ≤ 2 / Sreal := by
    have h1 : μ = Real.exp (1 / ((s n : ℝ) + 1)) - 1 := by
      dsimp only [μ, q]
      rw [neg_div, Real.exp_neg, div_inv_eq_mul, sub_mul, one_mul,
        inv_mul_cancel₀ (Real.exp_pos _).ne']
    have hx_le : (1 : ℝ) / ((s n : ℝ) + 1) ≤ 1 := (div_le_one hs1_pos).2 (by linarith)
    have hexp_le : Real.exp (1 / ((s n : ℝ) + 1)) - 1 ≤ 2 * (1 / ((s n : ℝ) + 1)) := by
      have hquad := Real.exp_bound (x := 1 / ((s n : ℝ) + 1)) (n := 1)
        (by rw [abs_of_pos (div_pos one_pos hs1_pos)]; exact hx_le) (by decide)
      simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
        pow_one, Nat.factorial_one] at hquad
      have habs := (abs_le.1 hquad).2
      rw [abs_of_pos (div_pos one_pos hs1_pos)] at habs
      norm_num at habs
      rw [one_div]
      linarith
    have hs_ge : Sreal ≤ (s n : ℝ) + 1 := (Nat.lt_floor_add_one Sreal).le
    have hinv_le : 1 / ((s n : ℝ) + 1) ≤ 1 / Sreal :=
      one_div_le_one_div_of_le (by linarith) hs_ge
    rw [h1]
    have h2div : 2 * (1 / Sreal) = 2 / Sreal := by ring
    linarith
  set S_R : ℝ := ∑ k ∈ (Finset.univ : Finset (FiniteTorus 2 (L n))).erase 0, R k
  have hR_sum_lower :
      (L n : ℝ) ^ 2 * Real.log (L n : ℝ) / (2 * Real.pi * m n) ≤ S_R := by
    let B (k : FiniteTorus 2 (L n)) : ℝ := 1 / (μ + 2 * m n * torus2Eig (L n) k)
    have hsum_diff :
        |S_R - ∑ k ∈ (Finset.univ : Finset (FiniteTorus 2 (L n))).erase 0, B k| ≤
        (3 / 2 : ℝ) * (L n : ℝ) ^ 2 := by
      dsimp only [S_R]
      rw [← Finset.sum_sub_distrib]
      calc
        _ ≤ ∑ k ∈ (Finset.univ : Finset (FiniteTorus 2 (L n))).erase 0, |R k - B k| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k ∈ (Finset.univ : Finset (FiniteTorus 2 (L n))).erase 0, (3 / 2 : ℝ) :=
          Finset.sum_le_sum fun k _ => abs_disc_transfer_sub_resolvent_le hmn hm_half
            (torus2Eig_nonneg _ k) (torus2Eig_le_two _ k) hq0 hq1
        _ ≤ ∑ _k : FiniteTorus 2 (L n), (3 / 2 : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (fun _ _ _ => by norm_num)
        _ = (3 / 2 : ℝ) * (L n : ℝ) ^ 2 := by simp [FiniteTorus, ZMod.card, mul_comm]
    have hres_sub := torus2_resolvent_sub_green_le (L n) hμ0.le hmn
    have hgreen_n := hgreen (L n) hL4
    have hB_eq : ∑ k ∈ (Finset.univ : Finset (FiniteTorus 2 (L n))).erase 0, B k =
        ∑ k ∈ (Finset.univ : Finset (FiniteTorus 2 (L n))).erase 0,
          (μ + 2 * m n * torus2Eig (L n) k)⁻¹ := by
      refine Finset.sum_congr rfl fun k _ => by simp [B]
    have hG_lb : (2 / Real.pi) * (L n : ℝ) ^ 2 * Real.log (L n : ℝ) - Cgreen * (L n : ℝ) ^ 2 ≤
        ∑ k ∈ (Finset.univ : Finset (FiniteTorus 2 (L n))).erase 0, (torus2Eig (L n) k)⁻¹ :=
      (abs_sub_le_iff.1 hgreen_n).2 |> fun h => by linarith
    have hB_lb : (L n : ℝ) ^ 2 * Real.log (L n : ℝ) / (Real.pi * m n) -
        Cgreen / (2 * m n) * (L n : ℝ) ^ 2 - 3 * μ * (L n : ℝ) ^ 4 / (8 * (m n) ^ 2) ≤
        ∑ k ∈ (Finset.univ : Finset (FiniteTorus 2 (L n))).erase 0, B k := by
      have h1 : (2 * m n)⁻¹ *
          ((2 / Real.pi) * (L n : ℝ) ^ 2 * Real.log (L n : ℝ) - Cgreen * (L n : ℝ) ^ 2) ≤
          (2 * m n)⁻¹ *
            ∑ k ∈ (Finset.univ : Finset (FiniteTorus 2 (L n))).erase 0, (torus2Eig (L n) k)⁻¹ :=
        mul_le_mul_of_nonneg_left hG_lb (by positivity)
      rw [hB_eq]
      have h2 := hres_sub.2
      have hsum_eq : (2 * m n)⁻¹ *
          ∑ k ∈ (Finset.univ : Finset (FiniteTorus 2 (L n))).erase 0, (torus2Eig (L n) k)⁻¹ =
          ∑ k ∈ (Finset.univ : Finset (FiniteTorus 2 (L n))).erase 0,
            (2 * m n * torus2Eig (L n) k)⁻¹ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by rw [← mul_inv]
      rw [hsum_eq] at h1
      have hlin : (2 * m n)⁻¹ *
          ((2 / Real.pi) * (L n : ℝ) ^ 2 * Real.log (L n : ℝ) - Cgreen * (L n : ℝ) ^ 2) =
          (L n : ℝ) ^ 2 * Real.log (L n : ℝ) / (Real.pi * m n) -
            Cgreen / (2 * m n) * (L n : ℝ) ^ 2 := by
        field_simp [hmn.ne', Real.pi_pos.ne']
      linarith
    have hμ_term : 3 * μ * (L n : ℝ) ^ 4 / (8 * (m n) ^ 2) ≤
        3 * (L n : ℝ) ^ 2 / (4 * m n * Real.sqrt (Real.log (L n : ℝ))) := by
      have h1 : 3 * μ * (L n : ℝ) ^ 4 / (8 * (m n) ^ 2) ≤
          3 * (2 / Sreal) * (L n : ℝ) ^ 4 / (8 * (m n) ^ 2) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hμ_le (by norm_num)) (by positivity)) (by positivity)
      have hsqrt_pos : 0 < Real.sqrt (Real.log (L n : ℝ)) := by linarith
      have heq : 3 * (2 / Sreal) * (L n : ℝ) ^ 4 / (8 * (m n) ^ 2) =
          3 * (L n : ℝ) ^ 2 / (4 * m n * Real.sqrt (Real.log (L n : ℝ))) := by
        dsimp only [Sreal]
        field_simp [hmn.ne', hLpos.ne', hsqrt_pos.ne']
        ring
      linarith
    have hR_lb := (abs_sub_le_iff.1 hsum_diff).2
    have hC_bound : Cgreen / (2 * m n) * (L n : ℝ) ^ 2 +
        3 * (L n : ℝ) ^ 2 / (4 * m n * Real.sqrt (Real.log (L n : ℝ))) +
        (3 / 2 : ℝ) * (L n : ℝ) ^ 2 ≤
        (L n : ℝ) ^ 2 * Real.log (L n : ℝ) / (2 * Real.pi * m n) := by
      have hlogC : 4 * Real.pi * Cgreen + 8 ≤ Real.log (L n : ℝ) :=
        (le_max_right _ _).trans hlogn
      have hpart1 : Cgreen / (2 * m n) * (L n : ℝ) ^ 2 +
          3 * (L n : ℝ) ^ 2 / (4 * m n * Real.sqrt (Real.log (L n : ℝ))) +
          (3 / 2 : ℝ) * (L n : ℝ) ^ 2 ≤
          (Cgreen / 2 + 3 / 16 + 3 / 4) * ((L n : ℝ) ^ 2 / m n) := by
        have h1 : 3 * (L n : ℝ) ^ 2 / (4 * m n * Real.sqrt (Real.log (L n : ℝ))) ≤
            3 / 16 * ((L n : ℝ) ^ 2 / m n) := by
          have hsqrt_pos : 0 < Real.sqrt (Real.log (L n : ℝ)) := by linarith
          rw [div_le_iff₀ (by positivity)]
          have : 3 / 16 * ((L n : ℝ) ^ 2 / m n) * (4 * m n * Real.sqrt (Real.log (L n : ℝ))) =
              (3 / 4) * (L n : ℝ) ^ 2 * Real.sqrt (Real.log (L n : ℝ)) := by
            field_simp [hmn.ne']; ring
          rw [this]
          nlinarith [sq_nonneg (L n : ℝ)]
        have h2 : (3 / 2 : ℝ) * (L n : ℝ) ^ 2 ≤ (3 / 4 : ℝ) * ((L n : ℝ) ^ 2 / m n) := by
          have : (3 / 4 : ℝ) * ((L n : ℝ) ^ 2 / m n) = (3 / (4 * m n)) * (L n : ℝ) ^ 2 := by ring
          rw [this]
          have h3 : (3 / 2 : ℝ) ≤ 3 / (4 * m n) := by
            rw [le_div_iff₀ (by positivity)]; linarith
          exact mul_le_mul_of_nonneg_right h3 (sq_nonneg _)
        have h0 : Cgreen / (2 * m n) * (L n : ℝ) ^ 2 = (Cgreen / 2) * ((L n : ℝ) ^ 2 / m n) := by
          ring
        linarith
      have hpart2 : (Cgreen / 2 + 3 / 16 + 3 / 4) * ((L n : ℝ) ^ 2 / m n) ≤
          (Real.log (L n : ℝ) / (2 * Real.pi)) * ((L n : ℝ) ^ 2 / m n) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rw [le_div_iff₀ (by positivity)]
        have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
        have hpi4 : Real.pi < 4 := Real.pi_lt_four
        nlinarith
      have heq : (Real.log (L n : ℝ) / (2 * Real.pi)) * ((L n : ℝ) ^ 2 / m n) =
          (L n : ℝ) ^ 2 * Real.log (L n : ℝ) / (2 * Real.pi * m n) := by ring
      linarith
    have hsplit_half :
        (L n : ℝ) ^ 2 * Real.log (L n : ℝ) / (Real.pi * m n) -
          (L n : ℝ) ^ 2 * Real.log (L n : ℝ) / (2 * Real.pi * m n) =
        (L n : ℝ) ^ 2 * Real.log (L n : ℝ) / (2 * Real.pi * m n) := by ring
    linarith
  obtain ⟨hF_hat, hcF0⟩ := torus2Disc_ibd_fourier_eq (L n) (hmI n) (hc n) ⟨hq0.le, hq1⟩
  have hinv := torus2_fourier_inversion_plus (L n) (fun x => (F x : ℂ)) (z n)
  have hsum_F : F (z n) = ((L n : ℝ) ^ 2)⁻¹ * ∑ x : FiniteTorus 2 (L n), F x +
      (c n * (1 - F 0) / (L n : ℝ) ^ 2) *
        (∑ k ∈ (Finset.univ : Finset (FiniteTorus 2 (L n))).erase 0,
          (R k : ℂ) * torus2Char (L n) k (-(z n))).re := by
    have hsplit : ∑ k : FiniteTorus 2 (L n),
        (∑ x : FiniteTorus 2 (L n), (F x : ℂ) * torus2Char (L n) k x) *
          torus2Char (L n) k (-(z n)) =
        ((∑ x : FiniteTorus 2 (L n), F x : ℝ) : ℂ) +
          ((c n * (1 - F 0) : ℝ) : ℂ) *
            ∑ k ∈ (Finset.univ : Finset (FiniteTorus 2 (L n))).erase 0,
              (R k : ℂ) * torus2Char (L n) k (-(z n)) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : FiniteTorus 2 (L n)))]
      congr 1
      · rw [torus2Char_zero_left, mul_one]
        have hterm (x : FiniteTorus 2 (L n)) :
            (F x : ℂ) * torus2Char (L n) 0 x = (F x : ℂ) := by
          rw [torus2Char_zero_left, mul_one]
        simp_rw [hterm, Complex.ofReal_sum]
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hk := hF_hat k
        change (∑ x : FiniteTorus 2 (L n), (F x : ℂ) * torus2Char (L n) k x) = _ at hk
        rw [hk, Complex.ofReal_mul, mul_assoc]
    rw [hsplit] at hinv
    have hre := congrArg Complex.re hinv
    have hlhs : (((L n : ℂ) ^ 2) * (F (z n) : ℂ)).re = (L n : ℝ) ^ 2 * F (z n) := by
      have hcast : ((L n : ℂ) ^ 2) * (F (z n) : ℂ) = (((L n : ℝ) ^ 2 * F (z n) : ℝ) : ℂ) := by
        push_cast; rfl
      rw [hcast, Complex.ofReal_re]
    rw [hlhs, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero] at hre
    have hL2_ne : (L n : ℝ) ^ 2 ≠ 0 := (sq_pos_of_pos hLpos).ne'
    have hdiv := congrArg (fun t => ((L n : ℝ) ^ 2)⁻¹ * t) hre
    rw [← mul_assoc, inv_mul_cancel₀ hL2_ne, one_mul] at hdiv
    rw [hdiv]
    ring
  rw [hsum_F]
  have hpart1 : ((L n : ℝ) ^ 2)⁻¹ * ∑ x : FiniteTorus 2 (L n), F x ≤
      4 * Real.pi * (Real.sqrt (Real.log (L n : ℝ)))⁻¹ := by
    have havg := torus2Disc_ibd_avg_eq (L n) (hmI n) (hc n) ⟨hq0, hq1⟩
    change ((L n : ℝ) ^ 2)⁻¹ * ∑ x : FiniteTorus 2 (L n), F x =
      1 / (1 + μ * ((L n : ℝ) ^ 2 / c n + S_R)) at havg
    rw [havg]
    have hsqrt_pos : 0 < Real.sqrt (Real.log (L n : ℝ)) := by linarith
    have hden_lb : Real.sqrt (Real.log (L n : ℝ)) / (4 * Real.pi) ≤
        1 + μ * ((L n : ℝ) ^ 2 / c n + S_R) := by
      have hμ_ge : 1 / (2 * Sreal) ≤ μ := by
        have h1 : μ = Real.exp (1 / ((s n : ℝ) + 1)) - 1 := by
          dsimp only [μ, q]
          rw [neg_div, Real.exp_neg, div_inv_eq_mul, sub_mul, one_mul,
            inv_mul_cancel₀ (Real.exp_pos _).ne']
        have h2 : 1 / ((s n : ℝ) + 1) ≤ Real.exp (1 / ((s n : ℝ) + 1)) - 1 := by
          linarith [Real.add_one_le_exp (1 / ((s n : ℝ) + 1))]
        have hs_le : (s n : ℝ) + 1 ≤ 2 * Sreal := by
          have := Nat.floor_le (by linarith : (0 : ℝ) ≤ Sreal)
          linarith
        have h3 : 1 / (2 * Sreal) ≤ 1 / ((s n : ℝ) + 1) :=
          one_div_le_one_div_of_le hs1_pos hs_le
        linarith
      have hterm : (1 / (2 * Sreal)) *
          ((L n : ℝ) ^ 2 * Real.log (L n : ℝ) / (2 * Real.pi * m n)) ≤
          μ * ((L n : ℝ) ^ 2 / c n + S_R) := by
        refine mul_le_mul hμ_ge ?_ (by positivity) hμ0.le
        have hpos_c : 0 ≤ (L n : ℝ) ^ 2 / c n := by positivity
        linarith
      have hsimp : (1 / (2 * Sreal)) *
          ((L n : ℝ) ^ 2 * Real.log (L n : ℝ) / (2 * Real.pi * m n)) =
          Real.sqrt (Real.log (L n : ℝ)) / (4 * Real.pi) :=
        sqrt_div_cancel hLpos hlog_pos hmn Real.pi_pos
      linarith
    calc
      1 / (1 + μ * ((L n : ℝ) ^ 2 / c n + S_R)) ≤
        1 / (Real.sqrt (Real.log (L n : ℝ)) / (4 * Real.pi)) :=
          one_div_le_one_div_of_le (by positivity) hden_lb
      _ = 4 * Real.pi * (Real.sqrt (Real.log (L n : ℝ)))⁻¹ := by
        field_simp [hsqrt_pos.ne', Real.pi_pos.ne']
  have hpart2 : (c n * (1 - F 0) / (L n : ℝ) ^ 2) *
      (∑ k ∈ (Finset.univ : Finset (FiniteTorus 2 (L n))).erase 0,
        (R k : ℂ) * torus2Char (L n) k (-(z n))).re ≤
      2 * Real.pi * (4 / c_dist + 7 / 8) * (Real.log (L n : ℝ))⁻¹ := by
    have hcF0_nn : 0 ≤ c n * (1 - F 0) / (L n : ℝ) ^ 2 := by
      have hF0_le : F 0 ≤ 1 := (identityByDescent_unit C q (c n) ⟨hq0.le, hq1.le⟩ (hcI n) 0 0).2
      exact div_nonneg (mul_nonneg hcn.le (sub_nonneg.2 hF0_le)) (sq_nonneg _)
    have hcF0_ub : c n * (1 - F 0) / (L n : ℝ) ^ 2 ≤
        2 * Real.pi * m n / ((L n : ℝ) ^ 2 * Real.log (L n : ℝ)) := by
      have hcF0' : c n * (1 - F 0) = (L n : ℝ) ^ 2 / ((L n : ℝ) ^ 2 / c n + (R 0 + S_R)) := by
        change c n * (1 - F 0) = (L n : ℝ) ^ 2 / ((L n : ℝ) ^ 2 / c n + ∑ k, R k) at hcF0
        have hsplit0 : ∑ k : FiniteTorus 2 (L n), R k = R 0 + S_R :=
          (Finset.add_sum_erase _ _ (Finset.mem_univ (0 : FiniteTorus 2 (L n)))).symm
        rwa [hsplit0] at hcF0
      rw [hcF0']
      have hL2_pos : (0 : ℝ) < (L n : ℝ) ^ 2 := sq_pos_of_pos hLpos
      have hden_ge : (L n : ℝ) ^ 2 * Real.log (L n : ℝ) / (2 * Real.pi * m n) ≤
          (L n : ℝ) ^ 2 / c n + (R 0 + S_R) := by
        have hR0 : 0 ≤ R 0 := by
          have h0 : R 0 = q / (1 - q) := by dsimp only [R]; rw [torus2Eig_zero]; ring
          rw [h0]
          exact div_nonneg hq0.le (sub_pos.2 hq1).le
        have hc0 : 0 ≤ (L n : ℝ) ^ 2 / c n := by positivity
        linarith
      calc
        ((L n : ℝ) ^ 2 / ((L n : ℝ) ^ 2 / c n + (R 0 + S_R))) / (L n : ℝ) ^ 2 =
          1 / ((L n : ℝ) ^ 2 / c n + (R 0 + S_R)) := by
            field_simp [hL2_pos.ne']
        _ ≤ 1 / ((L n : ℝ) ^ 2 * Real.log (L n : ℝ) / (2 * Real.pi * m n)) :=
            one_div_le_one_div_of_le (by positivity) hden_ge
        _ = 2 * Real.pi * m n / ((L n : ℝ) ^ 2 * Real.log (L n : ℝ)) := by
            field_simp [hL2_pos.ne', hlog_pos.ne', hmn.ne', Real.pi_pos.ne']
    have hosc_ub : (∑ k ∈ (Finset.univ : Finset (FiniteTorus 2 (L n))).erase 0,
        (R k : ℂ) * torus2Char (L n) k (-(z n))).re ≤
        (4 / c_dist + 7 / 8) * ((L n : ℝ) ^ 2 / m n) := by
      have hre_le : (∑ k ∈ (Finset.univ : Finset (FiniteTorus 2 (L n))).erase 0,
          (R k : ℂ) * torus2Char (L n) k (-(z n))).re ≤
          ‖∑ k ∈ (Finset.univ : Finset (FiniteTorus 2 (L n))).erase 0,
            (R k : ℂ) * torus2Char (L n) k (-(z n))‖ := Complex.re_le_norm _
      refine hre_le.trans ?_
      let B (k : FiniteTorus 2 (L n)) : ℝ := (μ + 2 * m n * torus2Eig (L n) k)⁻¹
      have hsplitC :
          ∑ k ∈ (Finset.univ : Finset (FiniteTorus 2 (L n))).erase 0,
            (R k : ℂ) * torus2Char (L n) k (-(z n)) =
          (∑ k ∈ (Finset.univ : Finset (FiniteTorus 2 (L n))).erase 0,
            ((R k - B k : ℝ) : ℂ) * torus2Char (L n) k (-(z n))) +
          ∑ k ∈ (Finset.univ : Finset (FiniteTorus 2 (L n))).erase 0,
            (B k : ℂ) * torus2Char (L n) k (-(z n)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        push_cast; ring
      rw [hsplitC]
      have hnorm1 :
          ‖∑ k ∈ (Finset.univ : Finset (FiniteTorus 2 (L n))).erase 0,
            ((R k - B k : ℝ) : ℂ) * torus2Char (L n) k (-(z n))‖ ≤
          (3 / 4 : ℝ) * ((L n : ℝ) ^ 2 / m n) := by
        calc
          _ ≤ ∑ k ∈ (Finset.univ : Finset (FiniteTorus 2 (L n))).erase 0,
              ‖((R k - B k : ℝ) : ℂ) * torus2Char (L n) k (-(z n))‖ := norm_sum_le _ _
          _ ≤ ∑ _k ∈ (Finset.univ : Finset (FiniteTorus 2 (L n))).erase 0, (3 / 2 : ℝ) := by
            refine Finset.sum_le_sum fun k _ => ?_
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, torus2Char_norm, mul_one]
            simpa only [B, one_div] using abs_disc_transfer_sub_resolvent_le hmn hm_half
              (torus2Eig_nonneg _ k) (torus2Eig_le_two _ k) hq0 hq1
          _ ≤ ∑ _k : FiniteTorus 2 (L n), (3 / 2 : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
              (fun _ _ _ => by norm_num)
          _ = (3 / 2 : ℝ) * (L n : ℝ) ^ 2 := by simp [FiniteTorus, ZMod.card, mul_comm]
          _ ≤ (3 / 4 : ℝ) * ((L n : ℝ) ^ 2 / m n) := by
            rw [show (3 / 4 : ℝ) * ((L n : ℝ) ^ 2 / m n) = (3 / (4 * m n)) * (L n : ℝ) ^ 2 by ring]
            refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
            rw [le_div_iff₀ (by positivity)]; linarith
      have hnorm2 :
          ‖∑ k ∈ (Finset.univ : Finset (FiniteTorus 2 (L n))).erase 0,
            (B k : ℂ) * torus2Char (L n) k (-(z n))‖ ≤
          (1 / 8 + 4 / c_dist) * ((L n : ℝ) ^ 2 / m n) := by
        have htd (a : ZMod (L n)) : torusDist (L n) (-a) = torusDist (L n) a := by
          unfold torusDist
          by_cases ha : a = 0
          · simp [ha]
          · have hlt : a.val < L n := a.val_lt
            have hneg : (-a).val = L n - a.val := by
              rw [ZMod.neg_val]
              simp [ha]
            rw [hneg, Nat.sub_sub_self hlt.le, min_comm]
        have habel := torus2_abel_resolvent_bound hL2 hμ0.le hmn hc_dist (z := -(z n))
          (by simpa only [Pi.neg_apply, htd] using hzn)
        have hrewB : ∑ k ∈ (Finset.univ : Finset (FiniteTorus 2 (L n))).erase 0,
            (B k : ℂ) * torus2Char (L n) k (-(z n)) =
            ∑ k ∈ (Finset.univ : Finset (FiniteTorus 2 (L n))).erase 0,
              torus2Char (L n) k (-(z n)) / ((μ + 2 * m n * torus2Eig (L n) k : ℝ) : ℂ) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          dsimp only [B]
          rw [Complex.ofReal_inv, div_eq_inv_mul]
        rw [hrewB]
        refine habel.trans ?_
        rw [mul_div_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have h5 : (5 : ℝ) / (16 * c_dist) ≤ 4 / c_dist := by
          rw [div_le_div_iff₀ (by positivity) hc_dist]
          linarith
        linarith
      calc
        _ ≤ ‖∑ k ∈ (Finset.univ : Finset (FiniteTorus 2 (L n))).erase 0,
              ((R k - B k : ℝ) : ℂ) * torus2Char (L n) k (-(z n))‖ +
            ‖∑ k ∈ (Finset.univ : Finset (FiniteTorus 2 (L n))).erase 0,
              (B k : ℂ) * torus2Char (L n) k (-(z n))‖ := norm_add_le _ _
        _ ≤ (3 / 4 : ℝ) * ((L n : ℝ) ^ 2 / m n) +
            (1 / 8 + 4 / c_dist) * ((L n : ℝ) ^ 2 / m n) :=
          add_le_add hnorm1 hnorm2
        _ = (4 / c_dist + 7 / 8) * ((L n : ℝ) ^ 2 / m n) := by ring
    calc
      (c n * (1 - F 0) / (L n : ℝ) ^ 2) *
          (∑ k ∈ (Finset.univ : Finset (FiniteTorus 2 (L n))).erase 0,
            (R k : ℂ) * torus2Char (L n) k (-(z n))).re ≤
        (2 * Real.pi * m n / ((L n : ℝ) ^ 2 * Real.log (L n : ℝ))) *
          ((4 / c_dist + 7 / 8) * ((L n : ℝ) ^ 2 / m n)) := by
          by_cases hre_nn : 0 ≤ (∑ k ∈ (Finset.univ : Finset (FiniteTorus 2 (L n))).erase 0,
              (R k : ℂ) * torus2Char (L n) k (-(z n))).re
          · exact mul_le_mul hcF0_ub hosc_ub hre_nn (by positivity)
          · have h1 : (c n * (1 - F 0) / (L n : ℝ) ^ 2) *
                (∑ k ∈ (Finset.univ : Finset (FiniteTorus 2 (L n))).erase 0,
                  (R k : ℂ) * torus2Char (L n) k (-(z n))).re ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos hcF0_nn (le_of_not_ge hre_nn)
            exact h1.trans (by positivity)
      _ = 2 * Real.pi * (4 / c_dist + 7 / 8) * (Real.log (L n : ℝ))⁻¹ := by
        field_simp [hLpos.ne', hmn.ne', hlog_pos.ne']
  linarith

end DiscretePair

end


section

open Finset Filter Topology MeasureTheory Rhone.MarkovChain
open Rhone.Coalescent.SteppingStoneIBD Rhone.Coalescent.Torus2DFourierGreen
open scoped ENNReal

section DiscretePairwise

variable {α : Type*} [Fintype α] [DecidableEq α]

lemma two_pos_pw : (0 : ℕ) < 2 := by decide

theorem matrix_pow_nonneg_of_nonneg {S : Type*} [Fintype S] [DecidableEq S]
    {A : Matrix S S ℝ} (hA : ∀ x y, 0 ≤ A x y) (k : ℕ) (x y : S) :
    0 ≤ (A ^ k) x y := by
  induction k generalizing x with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    split_ifs <;> norm_num
  | succ k ih =>
    rw [pow_succ', Matrix.mul_apply]
    exact Finset.sum_nonneg fun z _ => mul_nonneg (hA x z) (ih z)

theorem matrix_pow_le_pow {S : Type*} [Fintype S] [DecidableEq S]
    {A B : Matrix S S ℝ} (hA : ∀ x y, 0 ≤ A x y) (hAB : ∀ x y, A x y ≤ B x y)
    (k : ℕ) (x y : S) : (A ^ k) x y ≤ (B ^ k) x y := by
  have hB : ∀ x y, 0 ≤ B x y := fun x y => (hA x y).trans (hAB x y)
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', pow_succ', Matrix.mul_apply, Matrix.mul_apply]
    exact Finset.sum_le_sum fun z _ =>
      mul_le_mul (hAB x z) (ih z) (matrix_pow_nonneg_of_nonneg hA k z y) (hB x z)

theorem matrix_pow_sub_pow {S : Type*} [Fintype S] [DecidableEq S]
    (A B : Matrix S S ℝ) (k : ℕ) :
    B ^ k - A ^ k = ∑ j ∈ Finset.range k, A ^ j * (B - A) * B ^ (k - 1 - j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsplit : B ^ (k + 1) - A ^ (k + 1) =
        A ^ k * (B - A) + (B ^ k - A ^ k) * B := by
      rw [pow_succ, pow_succ, mul_sub, sub_mul]
      abel
    rw [hsplit, ih, Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one,
      Finset.sum_mul, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjlt : j < k := Finset.mem_range.1 hj
    have hsub : k - j = (k - 1 - j) + 1 := by omega
    rw [hsub, pow_succ, Matrix.mul_assoc]

/-- Source: berestycki2009, sec. 5.4, Thm. 5.8, pp. 143–144. -/
noncomputable def torus2DiscFiberWalk (L : ℕ) [NeZero L] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ℝ) (hm : m ∈ Set.Icc (0 : ℝ) 1) :
    Matrix (ι → FiniteTorus 2 L) (ι → FiniteTorus 2 L) ℝ :=
  fun f g => ∏ i : ι, (torusMigration two_pos_pw m hm (L := L)).P (f i) (g i)

theorem torus2DiscFiberWalk_nonneg (L : ℕ) [NeZero L] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {m : ℝ} (hm : m ∈ Set.Icc (0 : ℝ) 1) (f g : ι → FiniteTorus 2 L) :
    0 ≤ torus2DiscFiberWalk L m hm f g :=
  Finset.prod_nonneg fun i _ => (torusMigration two_pos_pw m hm (L := L)).nonneg (f i) (g i)

theorem torus2DiscFiberWalk_row_sum (L : ℕ) [NeZero L] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {m : ℝ} (hm : m ∈ Set.Icc (0 : ℝ) 1) (f : ι → FiniteTorus 2 L) :
    ∑ g : ι → FiniteTorus 2 L, torus2DiscFiberWalk L m hm f g = 1 := by
  unfold torus2DiscFiberWalk
  rw [← Fintype.prod_sum (f := fun i u => (torusMigration two_pos_pw m hm (L := L)).P (f i) u)]
  refine Finset.prod_eq_one fun i _ => (torusMigration two_pos_pw m hm (L := L)).row_sum (f i)

theorem torus2DiscFiberWalk_col_sum (L : ℕ) [NeZero L] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {m : ℝ} (hm : m ∈ Set.Icc (0 : ℝ) 1) (g : ι → FiniteTorus 2 L) :
    ∑ f : ι → FiniteTorus 2 L, torus2DiscFiberWalk L m hm f g = 1 := by
  unfold torus2DiscFiberWalk
  rw [← Fintype.prod_sum (f := fun i u => (torusMigration two_pos_pw m hm (L := L)).P u (g i))]
  refine Finset.prod_eq_one fun i _ => ?_
  have hsym (u : FiniteTorus 2 L) :
      (torusMigration two_pos_pw m hm (L := L)).P u (g i) =
        (torusMigration two_pos_pw m hm (L := L)).P (g i) u := by
    change nearestNeighborWeight 2 L m (g i - u) = nearestNeighborWeight 2 L m (u - g i)
    rw [← nearestNeighborWeight_symmetric m (g i - u), neg_sub]
  simp_rw [hsym]
  exact (torusMigration two_pos_pw m hm (L := L)).row_sum (g i)

theorem torus2DiscFiberWalk_pow (L : ℕ) [NeZero L] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {m : ℝ} (hm : m ∈ Set.Icc (0 : ℝ) 1) (k : ℕ)
    (f g : ι → FiniteTorus 2 L) :
    (torus2DiscFiberWalk L m hm ^ k) f g =
      ∏ i : ι, ((torusMigration two_pos_pw m hm (L := L)).P ^ k) (f i) (g i) := by
  induction k generalizing f with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    by_cases hfg : f = g
    · subst hfg
      simp
    · rw [ite_eq_right hfg]
      have hex : ∃ i : ι, f i ≠ g i := by
        by_contra hall
        push Not at hall
        exact hfg (funext hall)
      obtain ⟨i, hi⟩ := hex
      exact (Finset.prod_eq_zero (f := fun j =>
          ((torusMigration two_pos_pw m hm (L := L)).P ^ 0) (f j) (g j))
        (Finset.mem_univ i) (by rw [pow_zero, Matrix.one_apply, ite_eq_right hi])).symm
  | succ k ih =>
    rw [pow_succ', Matrix.mul_apply]
    rw [Finset.sum_congr rfl fun h _ => by
      rw [torus2DiscFiberWalk, ih h, ← Finset.prod_mul_distrib]]
    rw [← Fintype.prod_sum (f := fun i u =>
      (torusMigration two_pos_pw m hm (L := L)).P (f i) u *
        ((torusMigration two_pos_pw m hm (L := L)).P ^ k) u (g i))]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [pow_succ', Matrix.mul_apply]

/-- Source: berestycki2009, sec. 5.4, Thm. 5.8, pp. 143–144. -/
noncomputable def torus2DiscWalkMatrix (α : Type*) [Fintype α] [DecidableEq α]
    (L : ℕ) [NeZero L] {m : ℝ} (hm : m ∈ Set.Icc (0 : ℝ) 1) :
    Matrix (SpatialConfig α L) (SpatialConfig α L) ℝ :=
  fun x y =>
    if h : x.1 = y.1 then torus2DiscFiberWalk L m hm x.2 (fun B => y.2 ⟨B.1, h ▸ B.2⟩) else 0

theorem torus2DiscWalkMatrix_nonneg (L : ℕ) [NeZero L] {m : ℝ}
    (hm : m ∈ Set.Icc (0 : ℝ) 1) (x y : SpatialConfig α L) :
    0 ≤ torus2DiscWalkMatrix α L hm x y := by
  unfold torus2DiscWalkMatrix
  split_ifs
  · exact torus2DiscFiberWalk_nonneg L hm _ _
  · norm_num

theorem torus2DiscWalkMatrix_row_sum (L : ℕ) [NeZero L] {m : ℝ}
    (hm : m ∈ Set.Icc (0 : ℝ) 1) (x : SpatialConfig α L) :
    ∑ y : SpatialConfig α L, torus2DiscWalkMatrix α L hm x y = 1 := by
  rw [Fintype.sum_sigma, Finset.sum_eq_single x.1]
  · refine (Finset.sum_congr rfl fun g _ => ?_).trans (torus2DiscFiberWalk_row_sum L hm x.2)
    simp [torus2DiscWalkMatrix]
  · intro σ _ hσ
    refine Finset.sum_eq_zero fun g _ => ?_
    simp [torus2DiscWalkMatrix, Ne.symm hσ]
  · intro hnot; exact (hnot (Finset.mem_univ _)).elim

/-- Source: berestycki2009, sec. 5.4, Thm. 5.8, pp. 143–144. -/
noncomputable def colocPairs (L : ℕ) [NeZero L] (x : SpatialConfig α L) :
    Finset (Finset (Finset α)) :=
  open Classical in
  (x.1.parts.powersetCard 2).filter fun s => pairCoLocated L x.2 s

theorem colocPairs_card_le (L : ℕ) [NeZero L] (x : SpatialConfig α L) :
    (colocPairs L x).card ≤ (Fintype.card α).choose 2 := by
  have h1 : (colocPairs L x).card ≤ (x.1.parts.powersetCard 2).card :=
    Finset.card_filter_le _ _
  rw [Finset.card_powersetCard] at h1
  have hle : x.1.parts.card ≤ Fintype.card α := by
    have hbot : (⊥ : Finpartition (univ : Finset α)) ≤ x.1 := bot_le
    have hc := finpartition_card_parts_le_of_le hbot
    simpa using hc
  exact h1.trans (Nat.choose_le_choose 2 hle)

/-- Source: berestycki2009, sec. 5.4, Thm. 5.8, pp. 143–144. -/
noncomputable def torus2DiscPairCoalMatrix (α : Type*) [Fintype α] [DecidableEq α]
    (L : ℕ) [NeZero L] (c : ℝ) : Matrix (SpatialConfig α L) (SpatialConfig α L) ℝ :=
  fun x y =>
    (if y = x then 1 - c * ((colocPairs L x).card : ℝ) else 0) +
      ∑ s ∈ colocPairs L x, if y = mergeConfig L x.2 s then c else 0

theorem torus2DiscPairCoalMatrix_nonneg (L : ℕ) [NeZero L] {c : ℝ}
    (hc0 : 0 ≤ c) (hc_small : ((Fintype.card α).choose 2 : ℝ) * c ≤ 1)
    (x y : SpatialConfig α L) :
    0 ≤ torus2DiscPairCoalMatrix α L c x y := by
  unfold torus2DiscPairCoalMatrix
  refine add_nonneg ?_ (Finset.sum_nonneg fun s _ => by split_ifs <;> linarith)
  split_ifs
  · have hle : ((colocPairs L x).card : ℝ) ≤ ((Fintype.card α).choose 2 : ℝ) := by
      exact_mod_cast colocPairs_card_le L x
    have hmul : c * ((colocPairs L x).card : ℝ) ≤ ((Fintype.card α).choose 2 : ℝ) * c := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right hle hc0
    linarith
  · norm_num

theorem torus2DiscPairCoalMatrix_row_sum (L : ℕ) [NeZero L] (c : ℝ)
    (x : SpatialConfig α L) :
    ∑ y : SpatialConfig α L, torus2DiscPairCoalMatrix α L c x y = 1 := by
  unfold torus2DiscPairCoalMatrix
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ x), Finset.sum_comm]
  have h2 : ∑ s ∈ colocPairs L x,
      ∑ y : SpatialConfig α L, (if y = mergeConfig L x.2 s then c else 0) =
      c * ((colocPairs L x).card : ℝ) := by
    have hinner (s : Finset (Finset α)) :
        ∑ y : SpatialConfig α L, (if y = mergeConfig L x.2 s then c else 0) = c := by
      simp
    simp_rw [hinner, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [h2]
  ring

theorem torus2DiscPairCoalMatrix_mono (L : ℕ) [NeZero L] {c : ℝ}
    (x y : SpatialConfig α L) (h : torus2DiscPairCoalMatrix α L c x y ≠ 0) :
    x.1 ≤ y.1 := by
  by_contra hnot
  apply h
  unfold torus2DiscPairCoalMatrix
  have hne : y ≠ x := fun heq => hnot (by rw [heq])
  rw [ite_eq_right hne, zero_add]
  refine Finset.sum_eq_zero fun s _ => ?_
  have hle : x.1 ≤ (mergeConfig L x.2 s).1 := le_mergeBlocks x.1 s
  have hne_s : y ≠ mergeConfig L x.2 s := fun heq => hnot (heq ▸ hle)
  rw [ite_eq_right hne_s]

/-- Source: berestycki2009, sec. 5.4, Thm. 5.8, pp. 143–144. -/
noncomputable def torus2DiscPairwiseChain (α : Type*) [Fintype α] [DecidableEq α]
    (L : ℕ) [NeZero L] {m c : ℝ} (hm : m ∈ Set.Icc (0 : ℝ) 1)
    (hc0 : 0 ≤ c) (hc_small : ((Fintype.card α).choose 2 : ℝ) * c ≤ 1) :
    FinChain (SpatialConfig α L) where
  P := torus2DiscWalkMatrix α L hm * torus2DiscPairCoalMatrix α L c
  nonneg x y := by
    rw [Matrix.mul_apply]
    exact Finset.sum_nonneg fun z _ =>
      mul_nonneg (torus2DiscWalkMatrix_nonneg L hm x z)
        (torus2DiscPairCoalMatrix_nonneg L hc0 hc_small z y)
  row_sum x := by
    simp_rw [Matrix.mul_apply]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, torus2DiscPairCoalMatrix_row_sum L c, mul_one]
    exact torus2DiscWalkMatrix_row_sum L hm x

theorem torus2DiscPairwiseChain_P_mono (L : ℕ) [NeZero L] {m c : ℝ}
    (hm : m ∈ Set.Icc (0 : ℝ) 1) (hc0 : 0 ≤ c)
    (hc_small : ((Fintype.card α).choose 2 : ℝ) * c ≤ 1)
    (x y : SpatialConfig α L)
    (h : (torus2DiscPairwiseChain α L hm hc0 hc_small).P x y ≠ 0) :
    x.1 ≤ y.1 := by
  by_contra hnot
  apply h
  change (torus2DiscWalkMatrix α L hm * torus2DiscPairCoalMatrix α L c) x y = 0
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun z _ => ?_
  by_cases hxz : x.1 = z.1
  · have hcoal : torus2DiscPairCoalMatrix α L c z y = 0 := by
      by_contra hne
      exact hnot (hxz ▸ torus2DiscPairCoalMatrix_mono L z y hne)
    rw [hcoal, mul_zero]
  · simp [torus2DiscWalkMatrix, hxz]

theorem torus2DiscPairwiseChain_pow_mono (L : ℕ) [NeZero L] {m c : ℝ}
    (hm : m ∈ Set.Icc (0 : ℝ) 1) (hc0 : 0 ≤ c)
    (hc_small : ((Fintype.card α).choose 2 : ℝ) * c ≤ 1) (k : ℕ)
    (x y : SpatialConfig α L)
    (h : ((torus2DiscPairwiseChain α L hm hc0 hc_small).P ^ k) x y ≠ 0) :
    x.1 ≤ y.1 := by
  induction k generalizing x with
  | zero =>
    rw [pow_zero, Matrix.one_apply] at h
    have hxy : x = y := by by_contra hne; exact h (ite_eq_right hne)
    rw [hxy]
  | succ k ih =>
    rw [pow_succ', Matrix.mul_apply] at h
    have hex : ∃ z : SpatialConfig α L,
        (torus2DiscPairwiseChain α L hm hc0 hc_small).P x z *
          ((torus2DiscPairwiseChain α L hm hc0 hc_small).P ^ k) z y ≠ 0 := by
      by_contra hall
      push Not at hall
      exact h (Finset.sum_eq_zero fun z _ => hall z)
    obtain ⟨z, hz⟩ := hex
    exact (torus2DiscPairwiseChain_P_mono L hm hc0 hc_small x z (left_ne_zero_of_mul hz)).trans
      (ih z (right_ne_zero_of_mul hz))

/-- Source: berestycki2009, sec. 5.4, Thm. 5.8, pp. 143–144. -/
noncomputable def torus2DiscFiberOp (L : ℕ) [NeZero L] {m : ℝ} (hm : m ∈ Set.Icc (0 : ℝ) 1)
    (c : ℝ) (π : Finpartition (univ : Finset α)) :
    Matrix (π.parts → FiniteTorus 2 L) (π.parts → FiniteTorus 2 L) ℝ :=
  fun f g => torus2DiscFiberWalk L m hm f g * (1 - c * ((colocPairs L ⟨π, g⟩).card : ℝ))

theorem torus2DiscFiberOp_nonneg (L : ℕ) [NeZero L] {m c : ℝ}
    (hm : m ∈ Set.Icc (0 : ℝ) 1) (hc0 : 0 ≤ c)
    (hc_small : ((Fintype.card α).choose 2 : ℝ) * c ≤ 1)
    (π : Finpartition (univ : Finset α)) (f g : π.parts → FiniteTorus 2 L) :
    0 ≤ torus2DiscFiberOp L hm c π f g := by
  refine mul_nonneg (torus2DiscFiberWalk_nonneg L hm f g) ?_
  have hle : ((colocPairs L ⟨π, g⟩).card : ℝ) ≤ ((Fintype.card α).choose 2 : ℝ) := by
    exact_mod_cast colocPairs_card_le L ⟨π, g⟩
  have hmul : c * ((colocPairs L ⟨π, g⟩).card : ℝ) ≤ ((Fintype.card α).choose 2 : ℝ) * c := by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_right hle hc0
  linarith

theorem torus2DiscPairwiseChain_P_same_part (L : ℕ) [NeZero L] {m c : ℝ}
    (hm : m ∈ Set.Icc (0 : ℝ) 1) (hc0 : 0 ≤ c)
    (hc_small : ((Fintype.card α).choose 2 : ℝ) * c ≤ 1)
    (π : Finpartition (univ : Finset α)) (f g : π.parts → FiniteTorus 2 L) :
    (torus2DiscPairwiseChain α L hm hc0 hc_small).P ⟨π, f⟩ ⟨π, g⟩ =
      torus2DiscFiberOp L hm c π f g := by
  change (torus2DiscWalkMatrix α L hm * torus2DiscPairCoalMatrix α L c) ⟨π, f⟩ ⟨π, g⟩ = _
  rw [Matrix.mul_apply, Fintype.sum_sigma, Finset.sum_eq_single π]
  · rw [Finset.sum_eq_single g]
    · simp only [torus2DiscWalkMatrix, dite_true, torus2DiscPairCoalMatrix, torus2DiscFiberOp]
      have hsum0 : ∑ s ∈ colocPairs L ⟨π, g⟩,
          (if (⟨π, g⟩ : SpatialConfig α L) = mergeConfig L g s then c else 0) = 0 := by
        refine Finset.sum_eq_zero fun s hs => ?_
        have hmem : s ∈ π.parts.powersetCard 2 := by
          unfold colocPairs at hs; exact (Finset.mem_filter.1 hs).1
        rw [Finset.mem_powersetCard] at hmem
        have hne_part : π ≠ mergeBlocks π s := by
          intro heq
          have hmem_sup := sup_notMem_parts hmem.1 hmem.2
          have : s.sup id ∈ (mergeBlocks π s).parts := by
            rw [parts_mergeBlocks hmem.1 (Finset.card_pos.1 (by omega))]
            exact Finset.mem_insert_self _ _
          rw [← heq] at this
          exact hmem_sup this
        rw [ite_eq_right (fun heq => hne_part (congrArg Sigma.fst heq))]
      rw [hsum0, add_zero, ite_true]
    · intro h _ hne
      have hcoal0 : torus2DiscPairCoalMatrix α L c ⟨π, h⟩ ⟨π, g⟩ = 0 := by
        unfold torus2DiscPairCoalMatrix
        have hne_cfg : (⟨π, g⟩ : SpatialConfig α L) ≠ ⟨π, h⟩ := fun heq => hne (by
          have := eq_of_heq (Sigma.mk.inj heq).2
          exact this.symm)
        rw [ite_eq_right hne_cfg, zero_add]
        refine Finset.sum_eq_zero fun s hs => ?_
        have hmem : s ∈ π.parts.powersetCard 2 := by
          unfold colocPairs at hs; exact (Finset.mem_filter.1 hs).1
        rw [Finset.mem_powersetCard] at hmem
        have hne_part : π ≠ mergeBlocks π s := by
          intro heq
          have hmem_sup := sup_notMem_parts hmem.1 hmem.2
          have : s.sup id ∈ (mergeBlocks π s).parts := by
            rw [parts_mergeBlocks hmem.1 (Finset.card_pos.1 (by omega))]
            exact Finset.mem_insert_self _ _
          rw [← heq] at this
          exact hmem_sup this
        rw [ite_eq_right (fun heq => hne_part (congrArg Sigma.fst heq))]
      rw [hcoal0, mul_zero]
    · intro hnot; exact (hnot (Finset.mem_univ _)).elim
  · intro σ _ hσ
    refine Finset.sum_eq_zero fun h _ => ?_
    simp [torus2DiscWalkMatrix, Ne.symm hσ]
  · intro hnot; exact (hnot (Finset.mem_univ _)).elim

theorem torus2DiscPairwiseChain_pow_same_part (L : ℕ) [NeZero L] {m c : ℝ}
    (hm : m ∈ Set.Icc (0 : ℝ) 1) (hc0 : 0 ≤ c)
    (hc_small : ((Fintype.card α).choose 2 : ℝ) * c ≤ 1) (k : ℕ)
    (π : Finpartition (univ : Finset α)) (f g : π.parts → FiniteTorus 2 L) :
    ((torus2DiscPairwiseChain α L hm hc0 hc_small).P ^ k) ⟨π, f⟩ ⟨π, g⟩ =
      (torus2DiscFiberOp L hm c π ^ k) f g := by
  induction k generalizing f with
  | zero =>
    rw [pow_zero, pow_zero, Matrix.one_apply, Matrix.one_apply]
    by_cases hfg : f = g
    · subst hfg; simp
    · rw [ite_eq_right hfg, ite_eq_right (fun h => hfg (eq_of_heq (Sigma.mk.inj h).2))]
  | succ k ih =>
    rw [pow_succ', pow_succ', Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_sigma,
      Finset.sum_eq_single π]
    · refine Finset.sum_congr rfl fun h _ => ?_
      rw [torus2DiscPairwiseChain_P_same_part, ih]
    · intro σ _ hσ
      refine Finset.sum_eq_zero fun h _ => ?_
      by_cases h1 : (torus2DiscPairwiseChain α L hm hc0 hc_small).P ⟨π, f⟩ ⟨σ, h⟩ = 0
      · rw [h1, zero_mul]
      · have hle1 : π ≤ σ := torus2DiscPairwiseChain_P_mono L hm hc0 hc_small ⟨π, f⟩ ⟨σ, h⟩ h1
        have h2 : ((torus2DiscPairwiseChain α L hm hc0 hc_small).P ^ k) ⟨σ, h⟩ ⟨π, g⟩ = 0 := by
          by_contra hne
          have hle2 : σ ≤ π :=
            torus2DiscPairwiseChain_pow_mono L hm hc0 hc_small k ⟨σ, h⟩ ⟨π, g⟩ hne
          exact hσ (le_antisymm hle2 hle1)
        rw [h2, mul_zero]
    · intro hnot; exact (hnot (Finset.mem_univ _)).elim

/-- Source: berestycki2009, sec. 5.4, Thm. 5.8, pp. 143–144. -/
noncomputable def torus2DiscPairOp (L : ℕ) [NeZero L] {m : ℝ} (hm : m ∈ Set.Icc (0 : ℝ) 1)
    (c : ℝ) : Matrix (FiniteTorus 2 L × FiniteTorus 2 L) (FiniteTorus 2 L × FiniteTorus 2 L) ℝ :=
  fun p q =>
    (torusMigration two_pos_pw m hm (L := L)).P p.1 q.1 *
      (torusMigration two_pos_pw m hm (L := L)).P p.2 q.2 *
      (if q.1 = q.2 then 1 - c else 1)

/-- Source: berestycki2009, sec. 5.4, Thm. 5.8, pp. 143–144. -/
noncomputable def torus2DiscSinglePairOp (L : ℕ) [NeZero L] {m : ℝ} (hm : m ∈ Set.Icc (0 : ℝ) 1)
    (c : ℝ) (π : Finpartition (univ : Finset α)) (s : Finset (Finset α)) :
    Matrix (π.parts → FiniteTorus 2 L) (π.parts → FiniteTorus 2 L) ℝ :=
  open Classical in
  fun f g => torus2DiscFiberWalk L m hm f g * (if pairCoLocated L g s then 1 - c else 1)

theorem torus2DiscPairOp_nonneg (L : ℕ) [NeZero L] {m c : ℝ}
    (hm : m ∈ Set.Icc (0 : ℝ) 1) (hc : c ∈ Set.Icc (0 : ℝ) 1)
    (p q : FiniteTorus 2 L × FiniteTorus 2 L) :
    0 ≤ torus2DiscPairOp L hm c p q := by
  refine mul_nonneg (mul_nonneg ((torusMigration two_pos_pw m hm (L := L)).nonneg _ _)
    ((torusMigration two_pos_pw m hm (L := L)).nonneg _ _)) ?_
  split_ifs <;> linarith [hc.2]

theorem torus2DiscPairOp_row_sum (L : ℕ) [NeZero L] {m c : ℝ}
    (hm : m ∈ Set.Icc (0 : ℝ) 1) (hc : c ∈ Set.Icc (0 : ℝ) 1) (k : ℕ)
    (p : FiniteTorus 2 L × FiniteTorus 2 L) :
    ∑ q : FiniteTorus 2 L × FiniteTorus 2 L, (torus2DiscPairOp L hm c ^ k) p q =
      1 - torus2DiscPairCdf L hm hc k (p.2 - p.1) := by
  induction k generalizing p with
  | zero =>
    rw [pow_zero, torus2DiscPairCdf_zero, sub_zero]
    simp [Matrix.one_apply]
  | succ k ih =>
    simp_rw [pow_succ', Matrix.mul_apply]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, ih]
    rw [Fintype.sum_prod_type]
    have hre : ∑ u : FiniteTorus 2 L, ∑ v : FiniteTorus 2 L,
        torus2DiscPairOp L hm c p (u, v) * (1 - torus2DiscPairCdf L hm hc k (v - u)) =
        ∑ u : FiniteTorus 2 L, ∑ z' : FiniteTorus 2 L,
          (torusMigration two_pos_pw m hm (L := L)).P p.1 u *
            (torusMigration two_pos_pw m hm (L := L)).P p.2 (u + z') *
            (if z' = 0 then 1 - c else 1) * (1 - torus2DiscPairCdf L hm hc k z') := by
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Equiv.sum_comp (Equiv.addLeft u)]
      refine Finset.sum_congr rfl fun z' _ => ?_
      change (torusMigration two_pos_pw m hm (L := L)).P p.1 u *
          (torusMigration two_pos_pw m hm (L := L)).P p.2 (u + z') *
          (if u = u + z' then 1 - c else 1) *
          (1 - torus2DiscPairCdf L hm hc k ((u + z') - u)) = _
      rw [add_sub_cancel_left]
      have hiz : (u = u + z') ↔ z' = 0 := by
        constructor
        · intro h; simpa using congrArg (fun t => t - u) h.symm
        · intro h; rw [h, add_zero]
      by_cases hz' : z' = 0
      · rw [ite_eq_left (hiz.2 hz'), ite_eq_left hz']
      · rw [ite_eq_right (mt hiz.1 hz'), ite_eq_right hz']
    rw [hre, Finset.sum_comm]
    have hconv (z' : FiniteTorus 2 L) :
        ∑ u : FiniteTorus 2 L,
            (torusMigration two_pos_pw m hm (L := L)).P p.1 u *
              (torusMigration two_pos_pw m hm (L := L)).P p.2 (u + z') *
              (if z' = 0 then 1 - c else 1) * (1 - torus2DiscPairCdf L hm hc k z') =
          torus2DiscDispWeight L m (z' - (p.2 - p.1)) *
            (if z' = 0 then 1 - c else 1) * (1 - torus2DiscPairCdf L hm hc k z') := by
      rw [← Finset.sum_mul, ← Finset.sum_mul]
      congr 2
      exact torus2DiscDispWeight_eq_conv L hm p.1 p.2 z'
    simp_rw [hconv]
    have hsplit : ∑ z' : FiniteTorus 2 L,
        torus2DiscDispWeight L m (z' - (p.2 - p.1)) * (if z' = 0 then 1 - c else 1) *
          (1 - torus2DiscPairCdf L hm hc k z') =
        (∑ z' : FiniteTorus 2 L,
          torus2DiscDispWeight L m (z' - (p.2 - p.1)) * (if z' = 0 then 1 - c else 1)) -
        ∑ z' : FiniteTorus 2 L,
          torus2DiscDispWeight L m (z' - (p.2 - p.1)) * (if z' = 0 then 1 - c else 1) *
            torus2DiscPairCdf L hm hc k z' := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun z' _ => by ring
    have hfirst : ∑ z' : FiniteTorus 2 L,
        torus2DiscDispWeight L m (z' - (p.2 - p.1)) * (if z' = 0 then 1 - c else 1) =
        1 - torus2DiscDispWeight L m (-(p.2 - p.1)) * c := by
      have hterm (z' : FiniteTorus 2 L) :
          torus2DiscDispWeight L m (z' - (p.2 - p.1)) * (if z' = 0 then 1 - c else 1) =
            torus2DiscDispWeight L m (z' - (p.2 - p.1)) -
              (if z' = 0 then torus2DiscDispWeight L m (z' - (p.2 - p.1)) * c else 0) := by
        split_ifs <;> ring
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
        zero_sub]
      have hsh : ∑ z' : FiniteTorus 2 L, torus2DiscDispWeight L m (z' - (p.2 - p.1)) = 1 := by
        have := Equiv.sum_comp (Equiv.subRight (p.2 - p.1)) (torus2DiscDispWeight L m)
        exact this.trans (torus2DiscDispWeight_sum L m)
      rw [hsh]
    rw [hsplit, hfirst, torus2DiscPairCdf_succ]
    ring

theorem torus2DiscSinglePairOp_pow_factor (L : ℕ) [NeZero L] {m : ℝ}
    (hm : m ∈ Set.Icc (0 : ℝ) 1) (c : ℝ) (π : Finpartition (univ : Finset α))
    (a b : π.parts) (hab : a ≠ b) (k : ℕ) (f g : π.parts → FiniteTorus 2 L) :
    (torus2DiscSinglePairOp L hm c π ({a.1, b.1} : Finset (Finset α)) ^ k) f g =
      (torus2DiscPairOp L hm c ^ k) (f a, f b) (g a, g b) *
        ∏ i ∈ ((Finset.univ : Finset π.parts).erase a).erase b,
          ((torusMigration two_pos_pw m hm (L := L)).P ^ k) (f i) (g i) := by
  let W := torusMigration two_pos_pw m hm (L := L)
  let R : Finset π.parts := ((Finset.univ : Finset π.parts).erase a).erase b
  have hb_in : b ∈ (Finset.univ : Finset π.parts).erase a :=
    Finset.mem_erase.2 ⟨hab.symm, Finset.mem_univ b⟩
  have hsplit_prod (φ : π.parts → ℝ) :
      ∏ i : π.parts, φ i = φ a * φ b * ∏ i ∈ R, φ i := by
    rw [← Finset.mul_prod_erase Finset.univ φ (Finset.mem_univ a),
      ← Finset.mul_prod_erase ((Finset.univ : Finset π.parts).erase a) φ hb_in]
    ring
  induction k generalizing f with
  | zero =>
    rw [pow_zero, pow_zero, Matrix.one_apply, Matrix.one_apply]
    by_cases hfg : f = g
    · subst hfg
      simp
    · rw [ite_eq_right hfg]
      by_cases hab_eq : (f a, f b) = (g a, g b)
      · rw [ite_eq_left hab_eq, one_mul]
        have hex : ∃ i ∈ R, f i ≠ g i := by
          by_contra hall
          push Not at hall
          apply hfg
          funext i
          by_cases hia : i = a
          · subst hia; exact (Prod.mk.inj hab_eq).1
          · by_cases hib : i = b
            · subst hib; exact (Prod.mk.inj hab_eq).2
            · exact hall i (Finset.mem_erase.2 ⟨hib, Finset.mem_erase.2 ⟨hia, Finset.mem_univ i⟩⟩)
        obtain ⟨i, hiR, hne⟩ := hex
        exact (Finset.prod_eq_zero hiR (by rw [pow_zero, Matrix.one_apply, ite_eq_right hne])).symm
      · rw [ite_eq_right hab_eq, zero_mul]
  | succ k ih =>
    rw [pow_succ', Matrix.mul_apply]
    have hstep (h : π.parts → FiniteTorus 2 L) :
        torus2DiscSinglePairOp L hm c π ({a.1, b.1} : Finset (Finset α)) f h *
          (torus2DiscSinglePairOp L hm c π ({a.1, b.1} : Finset (Finset α)) ^ k) h g =
        (torus2DiscPairOp L hm c (f a, f b) (h a, h b) *
            (torus2DiscPairOp L hm c ^ k) (h a, h b) (g a, g b)) *
          ∏ i ∈ R, (W.P (f i) (h i) * (W.P ^ k) (h i) (g i)) := by
      rw [ih h]
      have h1 : torus2DiscSinglePairOp L hm c π ({a.1, b.1} : Finset (Finset α)) f h =
          torus2DiscPairOp L hm c (f a, f b) (h a, h b) * ∏ i ∈ R, W.P (f i) (h i) := by
        unfold torus2DiscSinglePairOp torus2DiscFiberWalk torus2DiscPairOp
        have hite :
            (if pairCoLocated L h ({a.1, b.1} : Finset (Finset α)) then (1 - c : ℝ) else 1) =
            if h a = h b then 1 - c else 1 := by
          by_cases hh : h a = h b
          · rw [ite_eq_left ((pairCoLocated_pair_iff L h a b).2 hh), ite_eq_left hh]
          · rw [ite_eq_right (mt (pairCoLocated_pair_iff L h a b).1 hh), ite_eq_right hh]
        rw [hite, hsplit_prod (fun i => W.P (f i) (h i))]
        change (W.P (f a) (h a) * W.P (f b) (h b) * ∏ i ∈ R, W.P (f i) (h i)) *
            (if h a = h b then 1 - c else 1) =
          (W.P (f a) (h a) * W.P (f b) (h b) * (if h a = h b then 1 - c else 1)) *
            ∏ i ∈ R, W.P (f i) (h i)
        ring
      rw [h1, Finset.prod_mul_distrib]
      ring
    rw [Finset.sum_congr rfl fun h _ => hstep h]
    let e : (π.parts → FiniteTorus 2 L) ≃
        ((FiniteTorus 2 L × FiniteTorus 2 L) × (R → FiniteTorus 2 L)) :=
      { toFun := fun h => ((h a, h b), fun i => h i.1)
        invFun := fun p i =>
          if hia : i = a then p.1.1
          else if hib : i = b then p.1.2
          else p.2 ⟨i, Finset.mem_erase.2 ⟨hib, Finset.mem_erase.2 ⟨hia, Finset.mem_univ i⟩⟩⟩
        left_inv := fun h => by
          funext i
          by_cases hia : i = a
          · subst hia; simp
          · by_cases hib : i = b
            · subst hib; simp [hia]
            · simp [hia, hib]
        right_inv := fun p => by
          refine Prod.ext (Prod.ext ?_ ?_) (funext fun i => ?_)
          · simp
          · simp [hab.symm]
          · have hi1 : i.1 ≠ b := (Finset.mem_erase.1 i.2).1
            have hi2 : i.1 ≠ a := (Finset.mem_erase.1 (Finset.mem_erase.1 i.2).2).1
            simp [hi1, hi2] }
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    have hinner (pq : FiniteTorus 2 L × FiniteTorus 2 L) (r : R → FiniteTorus 2 L) :
        (torus2DiscPairOp L hm c (f a, f b) (e.symm (pq, r) a, e.symm (pq, r) b) *
            (torus2DiscPairOp L hm c ^ k) (e.symm (pq, r) a, e.symm (pq, r) b) (g a, g b)) *
          ∏ i ∈ R, (W.P (f i) (e.symm (pq, r) i) * (W.P ^ k) (e.symm (pq, r) i) (g i)) =
        (torus2DiscPairOp L hm c (f a, f b) pq * (torus2DiscPairOp L hm c ^ k) pq (g a, g b)) *
          ∏ i : R, (W.P (f i.1) (r i) * (W.P ^ k) (r i) (g i.1)) := by
      have ha_eq : e.symm (pq, r) a = pq.1 := by simp [e]
      have hb_eq : e.symm (pq, r) b = pq.2 := by simp [e, hab.symm]
      rw [ha_eq, hb_eq]
      congr 1
      rw [← Finset.prod_coe_sort R]
      refine Finset.prod_congr rfl fun i _ => ?_
      have hi1 : i.1 ≠ b := (Finset.mem_erase.1 i.2).1
      have hi2 : i.1 ≠ a := (Finset.mem_erase.1 (Finset.mem_erase.1 i.2).2).1
      have hi_eq : e.symm (pq, r) i.1 = r i := by simp [e, hi1, hi2]
      rw [hi_eq]
    rw [Finset.sum_congr rfl fun pq _ => Finset.sum_congr rfl fun r _ => hinner pq r]
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    rw [← Fintype.prod_sum (f := fun (i : R) (u : FiniteTorus 2 L) =>
      W.P (f i.1) u * (W.P ^ k) u (g i.1))]
    congr 1
    · rw [pow_succ', Matrix.mul_apply]
    · rw [← Finset.prod_coe_sort R]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [pow_succ', Matrix.mul_apply]

theorem torus2DiscSinglePairOp_row_sum (L : ℕ) [NeZero L] {m c : ℝ}
    (hm : m ∈ Set.Icc (0 : ℝ) 1) (hc : c ∈ Set.Icc (0 : ℝ) 1)
    (π : Finpartition (univ : Finset α)) (a b : π.parts) (hab : a ≠ b) (k : ℕ)
    (f : π.parts → FiniteTorus 2 L) :
    ∑ g : π.parts → FiniteTorus 2 L,
        (torus2DiscSinglePairOp L hm c π ({a.1, b.1} : Finset (Finset α)) ^ k) f g =
      1 - torus2DiscPairCdf L hm hc k (f b - f a) := by
  let W := torusMigration two_pos_pw m hm (L := L)
  let R : Finset π.parts := ((Finset.univ : Finset π.parts).erase a).erase b
  rw [Finset.sum_congr rfl fun g _ => torus2DiscSinglePairOp_pow_factor L hm c π a b hab k f g]
  let e : (π.parts → FiniteTorus 2 L) ≃
      ((FiniteTorus 2 L × FiniteTorus 2 L) × (R → FiniteTorus 2 L)) :=
    { toFun := fun h => ((h a, h b), fun i => h i.1)
      invFun := fun p i =>
        if hia : i = a then p.1.1
        else if hib : i = b then p.1.2
        else p.2 ⟨i, Finset.mem_erase.2 ⟨hib, Finset.mem_erase.2 ⟨hia, Finset.mem_univ i⟩⟩⟩
      left_inv := fun h => by
        funext i
        by_cases hia : i = a
        · subst hia; simp
        · by_cases hib : i = b
          · subst hib; simp [hia]
          · simp [hia, hib]
      right_inv := fun p => by
        refine Prod.ext (Prod.ext ?_ ?_) (funext fun i => ?_)
        · simp
        · simp [hab.symm]
        · have hi1 : i.1 ≠ b := (Finset.mem_erase.1 i.2).1
          have hi2 : i.1 ≠ a := (Finset.mem_erase.1 (Finset.mem_erase.1 i.2).2).1
          simp [hi1, hi2] }
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  have hinner (pq : FiniteTorus 2 L × FiniteTorus 2 L) (r : R → FiniteTorus 2 L) :
      (torus2DiscPairOp L hm c ^ k) (f a, f b) (e.symm (pq, r) a, e.symm (pq, r) b) *
          ∏ i ∈ R, (W.P ^ k) (f i) (e.symm (pq, r) i) =
        (torus2DiscPairOp L hm c ^ k) (f a, f b) pq *
          ∏ i : R, (W.P ^ k) (f i.1) (r i) := by
    have ha_eq : e.symm (pq, r) a = pq.1 := by simp [e]
    have hb_eq : e.symm (pq, r) b = pq.2 := by simp [e, hab.symm]
    rw [ha_eq, hb_eq]
    congr 1
    rw [← Finset.prod_coe_sort R]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hi1 : i.1 ≠ b := (Finset.mem_erase.1 i.2).1
    have hi2 : i.1 ≠ a := (Finset.mem_erase.1 (Finset.mem_erase.1 i.2).2).1
    have hi_eq : e.symm (pq, r) i.1 = r i := by simp [e, hi1, hi2]
    rw [hi_eq]
  rw [Finset.sum_congr rfl fun pq _ => Finset.sum_congr rfl fun r _ => hinner pq r]
  simp_rw [← Finset.mul_sum]
  rw [Finset.sum_congr rfl fun pq _ => by
    rw [← Fintype.prod_sum (f := fun (i : R) (u : FiniteTorus 2 L) => (W.P ^ k) (f i.1) u)]]
  simp_rw [← Finset.sum_mul]
  have hprod1 : ∏ i : R, ∑ y : FiniteTorus 2 L, (W.P ^ k) (f i.1) y = 1 :=
    Finset.prod_eq_one fun i _ => finChain_pow_row_sum W k (f i.1)
  rw [hprod1, mul_one]
  exact torus2DiscPairOp_row_sum L hm hc k (f a, f b)

theorem torus2DiscFiberOp_le_singlePairOp (L : ℕ) [NeZero L] {m c : ℝ}
    (hm : m ∈ Set.Icc (0 : ℝ) 1) (hc0 : 0 ≤ c)
    (π : Finpartition (univ : Finset α)) {s : Finset (Finset α)}
    (hs : s ∈ π.parts.powersetCard 2) (f g : π.parts → FiniteTorus 2 L) :
    torus2DiscFiberOp L hm c π f g ≤ torus2DiscSinglePairOp L hm c π s f g := by
  unfold torus2DiscFiberOp torus2DiscSinglePairOp
  refine mul_le_mul_of_nonneg_left ?_ (torus2DiscFiberWalk_nonneg L hm f g)
  open Classical in
  split_ifs with hcol
  · have hmem : s ∈ colocPairs L ⟨π, g⟩ := by
      unfold colocPairs
      exact Finset.mem_filter.2 ⟨hs, hcol⟩
    have hpos : (1 : ℝ) ≤ ((colocPairs L ⟨π, g⟩).card : ℝ) := by
      exact_mod_cast Finset.card_pos.2 ⟨s, hmem⟩
    nlinarith
  · have hnn : 0 ≤ c * ((colocPairs L ⟨π, g⟩).card : ℝ) := by positivity
    linarith

theorem torus2Disc_exit_from_det_le (L : ℕ) [NeZero L] {m c : ℝ}
    (hm : m ∈ Set.Icc (0 : ℝ) 1) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hc_small : ((Fintype.card α).choose 2 : ℝ) * c ≤ 1) (k : ℕ)
    (π : Finpartition (univ : Finset α)) (f : π.parts → FiniteTorus 2 L) :
    1 - ∑ g : π.parts → FiniteTorus 2 L, (torus2DiscFiberOp L hm c π ^ k) f g ≤
      (1 / 2 : ℝ) * ∑ a : π.parts, ∑ b ∈ (Finset.univ : Finset π.parts).erase a,
        torus2DiscPairCdf L hm ⟨hc0, hc1⟩ k (f b - f a) := by
  let W := torus2DiscFiberWalk L m hm (ι := π.parts)
  let F := torus2DiscFiberOp L hm c π
  let G (s : Finset (Finset α)) := torus2DiscSinglePairOp L hm c π s
  have hF_nn : ∀ u v, 0 ≤ F u v := torus2DiscFiberOp_nonneg L hm hc0 hc_small π
  have hW_nn : ∀ u v, 0 ≤ W u v := torus2DiscFiberWalk_nonneg L hm
  have hW_sub : W - F = ∑ s ∈ π.parts.powersetCard 2, (W - G s) := by
    ext u v
    simp only [Matrix.sub_apply, Matrix.sum_apply, W, F, G, torus2DiscFiberOp,
      torus2DiscSinglePairOp]
    have hterm (s : Finset (Finset α)) :
        torus2DiscFiberWalk L m hm u v -
          torus2DiscFiberWalk L m hm u v * (if pairCoLocated L v s then 1 - c else 1) =
        torus2DiscFiberWalk L m hm u v * c * (if pairCoLocated L v s then 1 else 0) := by
      split_ifs <;> ring
    simp_rw [hterm, ← Finset.mul_sum]
    have hcard : ∑ s ∈ π.parts.powersetCard 2, (if pairCoLocated L v s then (1 : ℝ) else 0) =
        ((colocPairs L ⟨π, v⟩).card : ℝ) := by
      unfold colocPairs
      rw [Finset.sum_boole]
    rw [hcard]
    ring
  have hdiff_le (g : π.parts → FiniteTorus 2 L) :
      (W ^ k - F ^ k) f g ≤ ∑ s ∈ π.parts.powersetCard 2, (W ^ k - G s ^ k) f g := by
    rw [matrix_pow_sub_pow F W k, hW_sub]
    simp_rw [Finset.mul_sum, Finset.sum_mul, Matrix.sum_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun s hs => ?_
    rw [matrix_pow_sub_pow (G s) W k, Matrix.sum_apply]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [Matrix.mul_apply, Matrix.mul_apply]
    refine Finset.sum_le_sum fun h _ => ?_
    refine mul_le_mul_of_nonneg_right ?_ (matrix_pow_nonneg_of_nonneg hW_nn _ h g)
    rw [Matrix.mul_apply, Matrix.mul_apply]
    refine Finset.sum_le_sum fun u _ => ?_
    have hWG_nn : 0 ≤ (W - G s) u h := by
      simp only [Matrix.sub_apply, W, G, torus2DiscSinglePairOp]
      have hW0 := hW_nn u h
      split_ifs <;> nlinarith
    exact mul_le_mul_of_nonneg_right
      (matrix_pow_le_pow hF_nn (torus2DiscFiberOp_le_singlePairOp L hm hc0 π hs) j f u) hWG_nn
  have hsum_W : ∑ g : π.parts → FiniteTorus 2 L, (W ^ k) f g = 1 := by
    rw [Finset.sum_congr rfl fun g _ => torus2DiscFiberWalk_pow L hm k f g, ← Fintype.prod_sum]
    exact Finset.prod_eq_one fun i _ =>
      finChain_pow_row_sum (torusMigration two_pos_pw m hm (L := L)) k (f i)
  have h1 : 1 - ∑ g : π.parts → FiniteTorus 2 L, (F ^ k) f g ≤
      ∑ s ∈ π.parts.powersetCard 2,
        (1 - ∑ g : π.parts → FiniteTorus 2 L, (G s ^ k) f g) := by
    have hlhs : 1 - ∑ g : π.parts → FiniteTorus 2 L, (F ^ k) f g =
        ∑ g : π.parts → FiniteTorus 2 L, (W ^ k - F ^ k) f g := by
      simp only [Matrix.sub_apply, Finset.sum_sub_distrib, hsum_W]
    rw [hlhs]
    calc
      ∑ g : π.parts → FiniteTorus 2 L, (W ^ k - F ^ k) f g ≤
          ∑ g : π.parts → FiniteTorus 2 L,
            ∑ s ∈ π.parts.powersetCard 2, (W ^ k - G s ^ k) f g :=
        Finset.sum_le_sum fun g _ => hdiff_le g
      _ = ∑ s ∈ π.parts.powersetCard 2,
            ∑ g : π.parts → FiniteTorus 2 L, (W ^ k - G s ^ k) f g := Finset.sum_comm
      _ = _ := by
        refine Finset.sum_congr rfl fun s _ => ?_
        simp only [Matrix.sub_apply, Finset.sum_sub_distrib, hsum_W]
  refine h1.trans (le_of_eq ?_)
  have hdouble :
      2 * ∑ s ∈ π.parts.powersetCard 2, (1 - ∑ g : π.parts → FiniteTorus 2 L, (G s ^ k) f g) =
        ∑ a : π.parts, ∑ b ∈ (Finset.univ : Finset π.parts).erase a,
          torus2DiscPairCdf L hm ⟨hc0, hc1⟩ k (f b - f a) := by
    let φ (s : Finset (Finset α)) : ℝ := 1 - ∑ g : π.parts → FiniteTorus 2 L, (G s ^ k) f g
    have hpair_eq (a b : π.parts) (hab : a ≠ b) :
        φ ({a.1, b.1} : Finset (Finset α)) = torus2DiscPairCdf L hm ⟨hc0, hc1⟩ k (f b - f a) := by
      dsimp only [φ, G]
      rw [torus2DiscSinglePairOp_row_sum L hm ⟨hc0, hc1⟩ π a b hab k f]
      ring
    have hrhs_eq :
        ∑ a : π.parts, ∑ b ∈ (Finset.univ : Finset π.parts).erase a,
            torus2DiscPairCdf L hm ⟨hc0, hc1⟩ k (f b - f a) =
          ∑ a : π.parts, ∑ b ∈ (Finset.univ : Finset π.parts).erase a,
            φ ({a.1, b.1} : Finset (Finset α)) := by
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b hb => ?_
      exact (hpair_eq a b (Finset.ne_of_mem_erase hb).symm).symm
    rw [hrhs_eq]
    have hfib :
        ∑ a : π.parts, ∑ b ∈ (Finset.univ : Finset π.parts).erase a,
            φ ({a.1, b.1} : Finset (Finset α)) =
          ∑ s ∈ π.parts.powersetCard 2,
            ∑ a : π.parts, ∑ b ∈ (Finset.univ : Finset π.parts).erase a,
              if ({a.1, b.1} : Finset (Finset α)) = s then φ s else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b hb => ?_
      have hmem : ({a.1, b.1} : Finset (Finset α)) ∈ π.parts.powersetCard 2 := by
        rw [Finset.mem_powersetCard]
        refine ⟨Finset.insert_subset a.2 (Finset.singleton_subset_iff.2 b.2), ?_⟩
        rw [Finset.card_pair (fun heq => (Finset.ne_of_mem_erase hb).symm (Subtype.ext heq))]
      rw [Finset.sum_ite_eq, ite_eq_left hmem]
    rw [hfib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [Finset.mem_powersetCard] at hs
    obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.1 hs.2
    have hu : u ∈ π.parts := hs.1 (by simp)
    have hv : v ∈ π.parts := hs.1 (by simp)
    let a0 : π.parts := ⟨u, hu⟩
    let b0 : π.parts := ⟨v, hv⟩
    have hab0 : a0 ≠ b0 := fun h => huv (congrArg Subtype.val h)
    have hcount :
        ∑ a : π.parts, ∑ b ∈ (Finset.univ : Finset π.parts).erase a,
            (if ({a.1, b.1} : Finset (Finset α)) = {u, v} then φ {u, v} else 0) =
          φ {u, v} + φ {u, v} := by
      have hterm_a (a : π.parts) :
          ∑ b ∈ (Finset.univ : Finset π.parts).erase a,
              (if ({a.1, b.1} : Finset (Finset α)) = {u, v} then φ {u, v} else 0) =
            if a = a0 then φ {u, v} else if a = b0 then φ {u, v} else 0 := by
        by_cases ha1 : a = a0
        · subst ha1
          rw [ite_eq_left rfl, Finset.sum_eq_single b0]
          · simp [a0, b0]
          · intro b hb hne
            have hne_pair : ({a0.1, b.1} : Finset (Finset α)) ≠ {u, v} := by
              intro heq
              have hbv : b.1 ∈ ({u, v} : Finset (Finset α)) :=
                heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
              rcases Finset.mem_insert.1 hbv with hbu | hbv'
              · exact (Finset.ne_of_mem_erase hb) (Subtype.ext hbu)
              · exact hne (Subtype.ext (Finset.mem_singleton.1 hbv'))
            rw [ite_eq_right hne_pair]
          · intro hnot
            exact (hnot (Finset.mem_erase.2 ⟨hab0.symm, Finset.mem_univ _⟩)).elim
        · by_cases ha2 : a = b0
          · subst ha2
            rw [ite_eq_right ha1, ite_eq_left rfl, Finset.sum_eq_single a0]
            · simp [a0, b0, Finset.pair_comm]
            · intro b hb hne
              have hne_pair : ({b0.1, b.1} : Finset (Finset α)) ≠ {u, v} := by
                intro heq
                have hbu : b.1 ∈ ({u, v} : Finset (Finset α)) :=
                  heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
                rcases Finset.mem_insert.1 hbu with hbu' | hbv'
                · exact hne (Subtype.ext hbu')
                · exact (Finset.ne_of_mem_erase hb) (Subtype.ext (Finset.mem_singleton.1 hbv'))
              rw [ite_eq_right hne_pair]
            · intro hnot
              exact (hnot (Finset.mem_erase.2 ⟨hab0, Finset.mem_univ _⟩)).elim
          · rw [ite_eq_right ha1, ite_eq_right ha2]
            refine Finset.sum_eq_zero fun b _ => ?_
            have hne_pair : ({a.1, b.1} : Finset (Finset α)) ≠ {u, v} := by
              intro heq
              have hamem : a.1 ∈ ({u, v} : Finset (Finset α)) := heq ▸ Finset.mem_insert_self _ _
              rcases Finset.mem_insert.1 hamem with h1 | h2
              · exact ha1 (Subtype.ext h1)
              · exact ha2 (Subtype.ext (Finset.mem_singleton.1 h2))
            rw [ite_eq_right hne_pair]
      simp_rw [hterm_a]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a0), ite_eq_left rfl,
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hab0.symm, Finset.mem_univ b0⟩),
        ite_eq_right hab0.symm, ite_eq_left rfl]
      have hrest : ∑ a ∈ ((Finset.univ : Finset π.parts).erase a0).erase b0,
          (if a = a0 then φ {u, v} else if a = b0 then φ {u, v} else 0) = 0 := by
        refine Finset.sum_eq_zero fun a ha => ?_
        have h1 : a ≠ b0 := (Finset.mem_erase.1 ha).1
        have h2 : a ≠ a0 := (Finset.mem_erase.1 (Finset.mem_erase.1 ha).2).1
        rw [ite_eq_right h2, ite_eq_right h1]
      rw [hrest, add_zero]
    rw [hcount]
    ring
  linarith

end DiscretePairwise

end


section

open Finset Filter Topology MeasureTheory Rhone.MarkovChain
open Rhone.Coalescent.SteppingStoneIBD Rhone.Coalescent.Torus2DFourierGreen
open scoped ENNReal

section DiscreteMacro

variable {α : Type*} [Fintype α] [DecidableEq α]

theorem torus2Disc_unif_pair_indep {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : ℕ) [NeZero L] (ν : (ι → FiniteTorus 2 L) → ℝ) (a b : ι) (hab : a ≠ b)
    (hinv : ∀ f y, ν (Function.update f b y) = ν f) (φ : FiniteTorus 2 L → ℝ) :
    ∑ f : ι → FiniteTorus 2 L, ν f * φ (f b - f a) =
      (∑ f : ι → FiniteTorus 2 L, ν f) * (((L : ℝ) ^ 2)⁻¹ * ∑ z : FiniteTorus 2 L, φ z) := by
  let R : Finset ι := (Finset.univ : Finset ι).erase b
  let e : (ι → FiniteTorus 2 L) ≃ (FiniteTorus 2 L × (R → FiniteTorus 2 L)) :=
    { toFun := fun f => (f b, fun i => f i.1)
      invFun := fun p i =>
        if hib : i = b then p.1 else p.2 ⟨i, Finset.mem_erase.2 ⟨hib, Finset.mem_univ i⟩⟩
      left_inv := fun f => by
        funext i
        by_cases hib : i = b
        · subst hib; simp
        · simp [hib]
      right_inv := fun p => by
        refine Prod.ext ?_ (funext fun i => ?_)
        · simp
        · have hib : i.1 ≠ b := (Finset.mem_erase.1 i.2).1
          simp [hib] }
  have hconst (r : R → FiniteTorus 2 L) (y : FiniteTorus 2 L) :
      ν (e.symm (y, r)) = ν (e.symm (0, r)) := by
    have hupd : e.symm (y, r) = Function.update (e.symm (0, r)) b y := by
      funext i
      by_cases hib : i = b
      · subst hib; simp [e]
      · simp [e, hib]
    rw [hupd, hinv]
  have hsum_ν : ∑ f : ι → FiniteTorus 2 L, ν f =
      (L : ℝ) ^ 2 * ∑ r : R → FiniteTorus 2 L, ν (e.symm (0, r)) := by
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type, Finset.sum_comm]
    have hinner (r : R → FiniteTorus 2 L) :
        ∑ y : FiniteTorus 2 L, ν (e.symm (y, r)) = (L : ℝ) ^ 2 * ν (e.symm (0, r)) := by
      simp_rw [hconst r, Finset.sum_const, Finset.card_univ]
      have hcard : Fintype.card (FiniteTorus 2 L) = L ^ 2 := by simp [FiniteTorus, ZMod.card]
      rw [hcard, nsmul_eq_mul]
      push_cast; rfl
    simp_rw [hinner, ← Finset.mul_sum]
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type, Finset.sum_comm, hsum_ν]
  have hinner2 (r : R → FiniteTorus 2 L) :
      ∑ y : FiniteTorus 2 L, ν (e.symm (y, r)) * φ (e.symm (y, r) b - e.symm (y, r) a) =
        ν (e.symm (0, r)) * ∑ z : FiniteTorus 2 L, φ z := by
    have hb_eq (y : FiniteTorus 2 L) : e.symm (y, r) b = y := by simp [e]
    have ha_eq (y : FiniteTorus 2 L) :
        e.symm (y, r) a = r ⟨a, Finset.mem_erase.2 ⟨hab, Finset.mem_univ a⟩⟩ := by simp [e, hab]
    simp_rw [hconst r, hb_eq, ha_eq, ← Finset.mul_sum]
    congr 1
    exact Equiv.sum_comp (Equiv.subRight (r ⟨a, Finset.mem_erase.2 ⟨hab, Finset.mem_univ a⟩⟩)) φ
  simp_rw [hinner2, ← Finset.sum_mul]
  have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
  field_simp [hL0]

theorem mergeBlocks_eq_iff {π : Finpartition (univ : Finset α)} {s1 s2 : Finset (Finset α)}
    (hs1 : s1 ∈ π.parts.powersetCard 2) (hs2 : s2 ∈ π.parts.powersetCard 2) :
    mergeBlocks π s1 = mergeBlocks π s2 ↔ s1 = s2 := by
  constructor
  · intro heq
    rw [Finset.mem_powersetCard] at hs1 hs2
    have hne1 : s1.Nonempty := Finset.card_pos.1 (by omega)
    have hne2 : s2.Nonempty := Finset.card_pos.1 (by omega)
    have hp1 := parts_mergeBlocks hs1.1 hne1
    have hp2 := parts_mergeBlocks hs2.1 hne2
    have hsup1_mem : s1.sup id ∈ (mergeBlocks π s2).parts := by
      rw [← heq, hp1]; exact Finset.mem_insert_self _ _
    rw [hp2, Finset.mem_insert] at hsup1_mem
    have hsup_eq : s1.sup id = s2.sup id := by
      rcases hsup1_mem with h1 | h2
      · exact h1
      · exact (sup_notMem_parts hs1.1 hs1.2 (Finset.mem_sdiff.1 h2).1).elim
    ext B
    constructor
    · intro hB
      have hB_part : B ∈ π.parts := hs1.1 hB
      have hB_ne : B.Nonempty := π.nonempty_of_mem_parts hB_part
      obtain ⟨x, hx⟩ := hB_ne
      have hx_sup : x ∈ s2.sup id := by
        rw [← hsup_eq]
        exact Finset.mem_sup.2 ⟨B, hB, hx⟩
      obtain ⟨C, hC2, hxC⟩ := Finset.mem_sup.1 hx_sup
      have hBC : B = C := by
        by_contra hne
        exact (Finset.disjoint_left.1 (π.supIndep.pairwiseDisjoint hB_part (hs2.1 hC2) hne) hx) hxC
      exact hBC ▸ hC2
    · intro hB
      have hB_part : B ∈ π.parts := hs2.1 hB
      have hB_ne : B.Nonempty := π.nonempty_of_mem_parts hB_part
      obtain ⟨x, hx⟩ := hB_ne
      have hx_sup : x ∈ s1.sup id := by
        rw [hsup_eq]
        exact Finset.mem_sup.2 ⟨B, hB, hx⟩
      obtain ⟨C, hC1, hxC⟩ := Finset.mem_sup.1 hx_sup
      have hBC : B = C := by
        by_contra hne
        exact (Finset.disjoint_left.1 (π.supIndep.pairwiseDisjoint hB_part (hs1.1 hC1) hne) hx) hxC
      exact hBC ▸ hC1
  · intro heq; rw [heq]

theorem torus2DiscPairwiseChain_P_merge (L : ℕ) [NeZero L] {m c : ℝ}
    (hm : m ∈ Set.Icc (0 : ℝ) 1) (hc0 : 0 ≤ c)
    (hc_small : ((Fintype.card α).choose 2 : ℝ) * c ≤ 1)
    {π : Finpartition (univ : Finset α)} {s0 : Finset (Finset α)}
    (hs0 : s0 ∈ π.parts.powersetCard 2) (f : π.parts → FiniteTorus 2 L)
    (g : (mergeBlocks π s0).parts → FiniteTorus 2 L) :
    open Classical in
    (torus2DiscPairwiseChain α L hm hc0 hc_small).P ⟨π, f⟩ ⟨mergeBlocks π s0, g⟩ =
      ∑ h : π.parts → FiniteTorus 2 L,
        torus2DiscFiberWalk L m hm f h *
          (if pairCoLocated L h s0 ∧ mergeLoc L h s0 = g then c else 0) := by
  classical
  change (torus2DiscWalkMatrix α L hm * torus2DiscPairCoalMatrix α L c)
    ⟨π, f⟩ ⟨mergeBlocks π s0, g⟩ = _
  rw [Matrix.mul_apply, Fintype.sum_sigma, Finset.sum_eq_single π]
  · refine Finset.sum_congr rfl fun h _ => ?_
    simp only [torus2DiscWalkMatrix, dite_true]
    congr 1
    unfold torus2DiscPairCoalMatrix
    have hs0' := Finset.mem_powersetCard.1 hs0
    have hne_part : mergeBlocks π s0 ≠ π := by
      intro heq
      have hmem := sup_notMem_parts hs0'.1 hs0'.2
      have h1 : s0.sup id ∈ (mergeBlocks π s0).parts := by
        rw [parts_mergeBlocks hs0'.1 (Finset.card_pos.1 (by omega))]
        exact Finset.mem_insert_self _ _
      rw [heq] at h1
      exact hmem h1
    rw [ite_eq_right (fun heq => hne_part (congrArg Sigma.fst heq)), zero_add]
    by_cases hcol : pairCoLocated L h s0
    · have hs0_col : s0 ∈ colocPairs L ⟨π, h⟩ := by
        unfold colocPairs; exact Finset.mem_filter.2 ⟨hs0, hcol⟩
      rw [Finset.sum_eq_single s0]
      · by_cases hloc : mergeLoc L h s0 = g
        · have hcfg : (⟨mergeBlocks π s0, g⟩ : SpatialConfig α L) = mergeConfig L h s0 := by
            unfold mergeConfig; subst hloc; rfl
          rw [ite_eq_left hcfg, ite_eq_left ⟨hcol, hloc⟩]
        · have hcfg : (⟨mergeBlocks π s0, g⟩ : SpatialConfig α L) ≠ mergeConfig L h s0 := by
            intro heq
            exact hloc (eq_of_heq (Sigma.mk.inj heq).2).symm
          rw [ite_eq_right hcfg, ite_eq_right (fun hp => hloc hp.2)]
      · intro s hs hne
        have hs_pow : s ∈ π.parts.powersetCard 2 := by
          unfold colocPairs at hs; exact (Finset.mem_filter.1 hs).1
        have hne_m : mergeBlocks π s0 ≠ mergeBlocks π s :=
          fun heq => hne ((mergeBlocks_eq_iff hs0 hs_pow).1 heq).symm
        rw [ite_eq_right (fun heq => hne_m (congrArg Sigma.fst heq))]
      · intro hnot; exact (hnot hs0_col).elim
    · rw [ite_eq_right (fun hp => hcol hp.1)]
      refine Finset.sum_eq_zero fun s hs => ?_
      have hs_pow : s ∈ π.parts.powersetCard 2 := by
        unfold colocPairs at hs; exact (Finset.mem_filter.1 hs).1
      have hs_col : pairCoLocated L h s := by
        unfold colocPairs at hs; exact (Finset.mem_filter.1 hs).2
      have hne_s : s ≠ s0 := fun heq => hcol (heq ▸ hs_col)
      have hne_m : mergeBlocks π s0 ≠ mergeBlocks π s :=
        fun heq => hne_s ((mergeBlocks_eq_iff hs0 hs_pow).1 heq).symm
      rw [ite_eq_right (fun heq => hne_m (congrArg Sigma.fst heq))]
  · intro σ _ hσ
    refine Finset.sum_eq_zero fun h _ => ?_
    simp [torus2DiscWalkMatrix, Ne.symm hσ]
  · intro hnot; exact (hnot (Finset.mem_univ _)).elim

theorem torus2DiscPairwiseChain_P_merge_sum (L : ℕ) [NeZero L] {m c : ℝ}
    (hm : m ∈ Set.Icc (0 : ℝ) 1) (hc0 : 0 ≤ c)
    (hc_small : ((Fintype.card α).choose 2 : ℝ) * c ≤ 1)
    {π : Finpartition (univ : Finset α)} {s0 : Finset (Finset α)}
    (hs0 : s0 ∈ π.parts.powersetCard 2) (f : π.parts → FiniteTorus 2 L) :
    ∑ g : (mergeBlocks π s0).parts → FiniteTorus 2 L,
        (torus2DiscPairwiseChain α L hm hc0 hc_small).P ⟨π, f⟩ ⟨mergeBlocks π s0, g⟩ =
      ∑ h : π.parts → FiniteTorus 2 L,
        (torus2DiscFiberWalk (ι := π.parts) L m hm - torus2DiscSinglePairOp L hm c π s0) f h := by
  classical
  simp_rw [torus2DiscPairwiseChain_P_merge L hm hc0 hc_small hs0 f]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [← Finset.mul_sum]
  simp only [Matrix.sub_apply, torus2DiscSinglePairOp]
  by_cases hcol : pairCoLocated L h s0
  · have hsum_g : ∑ g : (mergeBlocks π s0).parts → FiniteTorus 2 L,
        (if pairCoLocated L h s0 ∧ mergeLoc L h s0 = g then c else 0) = c := by
      rw [Finset.sum_eq_single (mergeLoc L h s0)]
      · rw [ite_eq_left ⟨hcol, rfl⟩]
      · intro g _ hne; rw [ite_eq_right (fun hp => hne hp.2.symm)]
      · intro hnot; exact (hnot (Finset.mem_univ _)).elim
    rw [hsum_g, ite_eq_left hcol]
    ring
  · have hsum_g : ∑ g : (mergeBlocks π s0).parts → FiniteTorus 2 L,
        (if pairCoLocated L h s0 ∧ mergeLoc L h s0 = g then c else 0) = 0 :=
      Finset.sum_eq_zero fun g _ => ite_eq_right (fun hp => hcol hp.1)
    rw [hsum_g, ite_eq_right hcol]
    ring

theorem torus2DiscPairwiseChain_pow_merge (L : ℕ) [NeZero L] {m c : ℝ}
    (hm : m ∈ Set.Icc (0 : ℝ) 1) (hc0 : 0 ≤ c)
    (hc_small : ((Fintype.card α).choose 2 : ℝ) * c ≤ 1)
    {π : Finpartition (univ : Finset α)} {s0 : Finset (Finset α)}
    (hs0 : s0 ∈ π.parts.powersetCard 2) (k : ℕ)
    (f : π.parts → FiniteTorus 2 L) (g : (mergeBlocks π s0).parts → FiniteTorus 2 L) :
    let P := (torus2DiscPairwiseChain α L hm hc0 hc_small).P
    let σ := mergeBlocks π s0
    (P ^ k) ⟨π, f⟩ ⟨σ, g⟩ =
      ∑ j ∈ Finset.range k, ∑ u : π.parts → FiniteTorus 2 L, ∑ v : σ.parts → FiniteTorus 2 L,
        (torus2DiscFiberOp L hm c π ^ j) f u * P ⟨π, u⟩ ⟨σ, v⟩ *
          (torus2DiscFiberOp L hm c σ ^ (k - 1 - j)) v g := by
  intro P σ
  have hs0' := Finset.mem_powersetCard.1 hs0
  have hcard_σ : σ.parts.card + 1 = π.parts.card := by
    have hparts := parts_mergeBlocks hs0'.1 (Finset.card_pos.1 (by omega))
    have hnot : s0.sup id ∉ π.parts \ s0 :=
      fun h => sup_notMem_parts hs0'.1 hs0'.2 (Finset.mem_sdiff.1 h).1
    have hcs : (π.parts \ s0).card = π.parts.card - 2 := by
      rw [Finset.card_sdiff_of_subset hs0'.1, hs0'.2]
    have h2le : 2 ≤ π.parts.card := hs0'.2 ▸ Finset.card_le_card hs0'.1
    change (mergeBlocks π s0).parts.card + 1 = π.parts.card
    rw [hparts, Finset.card_insert_of_notMem hnot, hcs]
    omega
  have hbetween (τ : Finpartition (univ : Finset α)) (h1 : π ≤ τ) (h2 : τ ≤ σ) :
      τ = π ∨ τ = σ := by
    by_cases hτ1 : τ = π
    · exact Or.inl hτ1
    · by_cases hτ2 : τ = σ
      · exact Or.inr hτ2
      · exfalso
        have hc1 := finpartition_card_parts_lt_of_lt (lt_of_le_of_ne h1 (Ne.symm hτ1))
        have hc2 := finpartition_card_parts_lt_of_lt (lt_of_le_of_ne h2 hτ2)
        omega
  induction k generalizing f with
  | zero =>
    rw [pow_zero, Matrix.one_apply, Finset.sum_range_zero]
    have hne : (⟨π, f⟩ : SpatialConfig α L) ≠ ⟨σ, g⟩ := fun heq => by
      have hp : π = σ := congrArg Sigma.fst heq
      rw [hp] at hcard_σ; omega
    rw [ite_eq_right hne]
  | succ k ih =>
    rw [pow_succ', Matrix.mul_apply, Fintype.sum_sigma]
    have honly : ∑ τ : Finpartition (univ : Finset α), ∑ w : τ.parts → FiniteTorus 2 L,
        P ⟨π, f⟩ ⟨τ, w⟩ * (P ^ k) ⟨τ, w⟩ ⟨σ, g⟩ =
        (∑ u : π.parts → FiniteTorus 2 L, P ⟨π, f⟩ ⟨π, u⟩ * (P ^ k) ⟨π, u⟩ ⟨σ, g⟩) +
        (∑ v : σ.parts → FiniteTorus 2 L, P ⟨π, f⟩ ⟨σ, v⟩ * (P ^ k) ⟨σ, v⟩ ⟨σ, g⟩) := by
      have hne_πσ : π ≠ σ := fun hp => by rw [hp] at hcard_σ; omega
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ π),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hne_πσ.symm, Finset.mem_univ σ⟩)]
      have hrest : ∑ τ ∈ ((Finset.univ : Finset (Finpartition (univ : Finset α))).erase π).erase σ,
          ∑ w : τ.parts → FiniteTorus 2 L, P ⟨π, f⟩ ⟨τ, w⟩ * (P ^ k) ⟨τ, w⟩ ⟨σ, g⟩ = 0 := by
        refine Finset.sum_eq_zero fun τ hτ => Finset.sum_eq_zero fun w _ => ?_
        have hτ_ne_σ : τ ≠ σ := (Finset.mem_erase.1 hτ).1
        have hτ_ne_π : τ ≠ π := (Finset.mem_erase.1 (Finset.mem_erase.1 hτ).2).1
        by_cases h1 : P ⟨π, f⟩ ⟨τ, w⟩ = 0
        · rw [h1, zero_mul]
        · have hle1 := torus2DiscPairwiseChain_P_mono L hm hc0 hc_small ⟨π, f⟩ ⟨τ, w⟩ h1
          have h2 : (P ^ k) ⟨τ, w⟩ ⟨σ, g⟩ = 0 := by
            by_contra hne
            have hle2 := torus2DiscPairwiseChain_pow_mono L hm hc0 hc_small k ⟨τ, w⟩ ⟨σ, g⟩ hne
            rcases hbetween τ hle1 hle2 with rfl | rfl
            · exact hτ_ne_π rfl
            · exact hτ_ne_σ rfl
          rw [h2, mul_zero]
      rw [hrest, add_zero]
    rw [honly, Finset.sum_range_succ']
    have h0_term :
        ∑ u : π.parts → FiniteTorus 2 L, ∑ v : σ.parts → FiniteTorus 2 L,
            (torus2DiscFiberOp L hm c π ^ 0) f u * P ⟨π, u⟩ ⟨σ, v⟩ *
              (torus2DiscFiberOp L hm c σ ^ (k + 1 - 1 - 0)) v g =
          ∑ v : σ.parts → FiniteTorus 2 L, P ⟨π, f⟩ ⟨σ, v⟩ * (P ^ k) ⟨σ, v⟩ ⟨σ, g⟩ := by
      have hsub0 : k + 1 - 1 - 0 = k := by omega
      rw [hsub0, pow_zero, Finset.sum_eq_single f]
      · refine Finset.sum_congr rfl fun v _ => ?_
        rw [Matrix.one_apply, ite_eq_left rfl, one_mul,
          torus2DiscPairwiseChain_pow_same_part L hm hc0 hc_small k σ v g]
      · intro u _ hne
        refine Finset.sum_eq_zero fun v _ => ?_
        rw [Matrix.one_apply, ite_eq_right hne.symm, zero_mul, zero_mul]
      · intro hnot; exact (hnot (Finset.mem_univ _)).elim
    rw [h0_term]
    congr 1
    rw [Finset.sum_congr rfl fun u _ => by
      rw [show P ⟨π, f⟩ ⟨π, u⟩ = torus2DiscFiberOp L hm c π f u from
        torus2DiscPairwiseChain_P_same_part L hm hc0 hc_small π f u, ih u]]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hpow : (torus2DiscFiberOp L hm c π ^ (j + 1)) f u =
        ∑ w : π.parts → FiniteTorus 2 L,
          torus2DiscFiberOp L hm c π f w * (torus2DiscFiberOp L hm c π ^ j) w u := by
      rw [pow_succ', Matrix.mul_apply]
    have hsub : k + 1 - 1 - (j + 1) = k - 1 - j := by omega
    rw [hpow, hsub, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun w _ => by ring

theorem torus2Disc_singlePair_merge_indep (L : ℕ) [NeZero L] {m c : ℝ}
    (hm : m ∈ Set.Icc (0 : ℝ) 1) (π : Finpartition (univ : Finset α))
    (a b : π.parts) (hab : a ≠ b) (r : ℕ) (d : π.parts) (hda : d ≠ a) (hdb : d ≠ b)
    (h : π.parts → FiniteTorus 2 L) (y : FiniteTorus 2 L) :
    let W := torus2DiscFiberWalk L m hm (ι := π.parts)
    let G := torus2DiscSinglePairOp L hm c π ({a.1, b.1} : Finset (Finset α))
    ∑ f : π.parts → FiniteTorus 2 L, (G ^ r * (W - G)) f (Function.update h d y) =
      ∑ f : π.parts → FiniteTorus 2 L, (G ^ r * (W - G)) f h := by
  intro W G
  let M := torusMigration two_pos_pw m hm (L := L)
  have hcol_M (k : ℕ) (z : FiniteTorus 2 L) : ∑ u : FiniteTorus 2 L, (M.P ^ k) u z = 1 := by
    induction k generalizing z with
    | zero => simp [Matrix.one_apply]
    | succ k ih =>
      simp_rw [pow_succ, Matrix.mul_apply]
      rw [Finset.sum_comm]
      have hsym (w : FiniteTorus 2 L) : M.P w z = M.P z w := by
        change nearestNeighborWeight 2 L m (z - w) = nearestNeighborWeight 2 L m (w - z)
        rw [← nearestNeighborWeight_symmetric m (z - w), neg_sub]
      simp_rw [← Finset.sum_mul, ih, one_mul, hsym]
      exact M.row_sum z
  let R : Finset π.parts := ((Finset.univ : Finset π.parts).erase a).erase b
  have hdR : d ∈ R := Finset.mem_erase.2 ⟨hdb, Finset.mem_erase.2 ⟨hda, Finset.mem_univ d⟩⟩
  have hcol_G (k : ℕ) (v : π.parts → FiniteTorus 2 L) :
      ∑ f : π.parts → FiniteTorus 2 L, (G ^ k) f v =
        ∑ p : FiniteTorus 2 L × FiniteTorus 2 L, (torus2DiscPairOp L hm c ^ k) p (v a, v b) := by
    simp_rw [G, torus2DiscSinglePairOp_pow_factor L hm c π a b hab k]
    let e : (π.parts → FiniteTorus 2 L) ≃
        ((FiniteTorus 2 L × FiniteTorus 2 L) × (R → FiniteTorus 2 L)) :=
      { toFun := fun f => ((f a, f b), fun i => f i.1)
        invFun := fun p i =>
          if hia : i = a then p.1.1
          else if hib : i = b then p.1.2
          else p.2 ⟨i, Finset.mem_erase.2 ⟨hib, Finset.mem_erase.2 ⟨hia, Finset.mem_univ i⟩⟩⟩
        left_inv := fun f => by
          funext i
          by_cases hia : i = a
          · subst hia; simp
          · by_cases hib : i = b
            · subst hib; simp [hia]
            · simp [hia, hib]
        right_inv := fun p => by
          refine Prod.ext (Prod.ext ?_ ?_) (funext fun i => ?_)
          · simp
          · simp [hab.symm]
          · have hi1 : i.1 ≠ b := (Finset.mem_erase.1 i.2).1
            have hi2 : i.1 ≠ a := (Finset.mem_erase.1 (Finset.mem_erase.1 i.2).2).1
            simp [hi1, hi2] }
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    have hinner (pq : FiniteTorus 2 L × FiniteTorus 2 L) (q : R → FiniteTorus 2 L) :
        (torus2DiscPairOp L hm c ^ k) (e.symm (pq, q) a, e.symm (pq, q) b) (v a, v b) *
            ∏ i ∈ R, (M.P ^ k) (e.symm (pq, q) i) (v i) =
          (torus2DiscPairOp L hm c ^ k) pq (v a, v b) *
            ∏ i : R, (M.P ^ k) (q i) (v i.1) := by
      have ha_eq : e.symm (pq, q) a = pq.1 := by simp [e]
      have hb_eq : e.symm (pq, q) b = pq.2 := by simp [e, hab.symm]
      rw [ha_eq, hb_eq]
      congr 1
      rw [← Finset.prod_coe_sort R]
      refine Finset.prod_congr rfl fun i _ => ?_
      have hi1 : i.1 ≠ b := (Finset.mem_erase.1 i.2).1
      have hi2 : i.1 ≠ a := (Finset.mem_erase.1 (Finset.mem_erase.1 i.2).2).1
      have hi_eq : e.symm (pq, q) i.1 = q i := by simp [e, hi1, hi2]
      rw [hi_eq]
    rw [Finset.sum_congr rfl fun pq _ => Finset.sum_congr rfl fun q _ => hinner pq q]
    simp_rw [← Finset.mul_sum]
    rw [Finset.sum_congr rfl fun pq _ => by
      rw [← Fintype.prod_sum (f := fun (i : R) (u : FiniteTorus 2 L) => (M.P ^ k) u (v i.1))]]
    have hprod1 : ∏ i : R, ∑ u : FiniteTorus 2 L, (M.P ^ k) u (v i.1) = 1 :=
      Finset.prod_eq_one fun i _ => hcol_M k (v i.1)
    rw [Finset.sum_congr rfl fun pq _ => by rw [hprod1, mul_one]]
  have heval (v : π.parts → FiniteTorus 2 L) :
      ∑ f : π.parts → FiniteTorus 2 L, (G ^ r * (W - G)) f v =
        (if v a = v b then c else 0) *
          ∑ p : FiniteTorus 2 L × FiniteTorus 2 L,
            ∑ q : FiniteTorus 2 L × FiniteTorus 2 L,
              (torus2DiscPairOp L hm c ^ r) p q * (M.P q.1 (v a) * M.P q.2 (v b)) := by
    simp_rw [Matrix.mul_apply]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, hcol_G r]
    have hWG (u : π.parts → FiniteTorus 2 L) :
        (W - G) u v = (if v a = v b then c else 0) * torus2DiscFiberWalk L m hm u v := by
      simp only [Matrix.sub_apply, W, G, torus2DiscSinglePairOp, pairCoLocated_pair_iff L v a b]
      split_ifs <;> ring
    simp_rw [hWG]
    have hpull :
        ∑ u : π.parts → FiniteTorus 2 L,
            (∑ p : FiniteTorus 2 L × FiniteTorus 2 L, (torus2DiscPairOp L hm c ^ r) p (u a, u b)) *
              ((if v a = v b then c else 0) * torus2DiscFiberWalk L m hm u v) =
          (if v a = v b then c else 0) *
            ∑ u : π.parts → FiniteTorus 2 L,
              (∑ p : FiniteTorus 2 L × FiniteTorus 2 L,
                (torus2DiscPairOp L hm c ^ r) p (u a, u b)) * torus2DiscFiberWalk L m hm u v := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => by ring
    rw [hpull]
    congr 1
    let e : (π.parts → FiniteTorus 2 L) ≃
        ((FiniteTorus 2 L × FiniteTorus 2 L) × (R → FiniteTorus 2 L)) :=
      { toFun := fun u => ((u a, u b), fun i => u i.1)
        invFun := fun p i =>
          if hia : i = a then p.1.1
          else if hib : i = b then p.1.2
          else p.2 ⟨i, Finset.mem_erase.2 ⟨hib, Finset.mem_erase.2 ⟨hia, Finset.mem_univ i⟩⟩⟩
        left_inv := fun u => by
          funext i
          by_cases hia : i = a
          · subst hia; simp
          · by_cases hib : i = b
            · subst hib; simp [hia]
            · simp [hia, hib]
        right_inv := fun p => by
          refine Prod.ext (Prod.ext ?_ ?_) (funext fun i => ?_)
          · simp
          · simp [hab.symm]
          · have hi1 : i.1 ≠ b := (Finset.mem_erase.1 i.2).1
            have hi2 : i.1 ≠ a := (Finset.mem_erase.1 (Finset.mem_erase.1 i.2).2).1
            simp [hi1, hi2] }
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    have hsplit_W (u : π.parts → FiniteTorus 2 L) :
        torus2DiscFiberWalk L m hm u v =
          (M.P (u a) (v a) * M.P (u b) (v b)) * ∏ i ∈ R, M.P (u i) (v i) := by
      unfold torus2DiscFiberWalk
      have hb_in : b ∈ (Finset.univ : Finset π.parts).erase a :=
        Finset.mem_erase.2 ⟨hab.symm, Finset.mem_univ b⟩
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a),
        ← Finset.mul_prod_erase ((Finset.univ : Finset π.parts).erase a) _ hb_in]
      ring
    have hinner (q : FiniteTorus 2 L × FiniteTorus 2 L) (z : R → FiniteTorus 2 L) :
        (∑ p : FiniteTorus 2 L × FiniteTorus 2 L,
            (torus2DiscPairOp L hm c ^ r) p (e.symm (q, z) a, e.symm (q, z) b)) *
            torus2DiscFiberWalk L m hm (e.symm (q, z)) v =
          ((∑ p : FiniteTorus 2 L × FiniteTorus 2 L, (torus2DiscPairOp L hm c ^ r) p q) *
            (M.P q.1 (v a) * M.P q.2 (v b))) *
            ∏ i : R, M.P (z i) (v i.1) := by
      rw [hsplit_W]
      have ha_eq : e.symm (q, z) a = q.1 := by simp [e]
      have hb_eq : e.symm (q, z) b = q.2 := by simp [e, hab.symm]
      rw [ha_eq, hb_eq, ← mul_assoc]
      congr 1
      rw [← Finset.prod_coe_sort R]
      refine Finset.prod_congr rfl fun i _ => ?_
      have hi1 : i.1 ≠ b := (Finset.mem_erase.1 i.2).1
      have hi2 : i.1 ≠ a := (Finset.mem_erase.1 (Finset.mem_erase.1 i.2).2).1
      have hi_eq : e.symm (q, z) i.1 = z i := by simp [e, hi1, hi2]
      rw [hi_eq]
    rw [Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun z _ => hinner q z]
    simp_rw [← Finset.mul_sum]
    rw [Finset.sum_congr rfl fun q _ => by
      rw [← Fintype.prod_sum (f := fun (i : R) (u : FiniteTorus 2 L) => M.P u (v i.1))]]
    have hprod1 : ∏ i : R, ∑ u : FiniteTorus 2 L, M.P u (v i.1) = 1 :=
      Finset.prod_eq_one fun i _ => by simpa [pow_one] using hcol_M 1 (v i.1)
    rw [Finset.sum_congr rfl fun q _ => by rw [hprod1, mul_one, Finset.sum_mul]]
    rw [Finset.sum_comm]
  rw [heval, heval]
  have ha_upd : Function.update h d y a = h a := Function.update_of_ne hda.symm y h
  have hb_upd : Function.update h d y b = h b := Function.update_of_ne hdb.symm y h
  rw [ha_upd, hb_upd]

theorem torus2Disc_postMerge_walk_indep (L : ℕ) [NeZero L] {m c : ℝ}
    (hm : m ∈ Set.Icc (0 : ℝ) 1) (hc0 : 0 ≤ c)
    (hc_small : ((Fintype.card α).choose 2 : ℝ) * c ≤ 1)
    {π : Finpartition (univ : Finset α)} {s0 : Finset (Finset α)}
    (hs0 : s0 ∈ π.parts.powersetCard 2) (a0 b0 : π.parts)
    (hab0 : a0 ≠ b0) (hs0_eq : s0 = {a0.1, b0.1}) (j r : ℕ)
    (d : (mergeBlocks π s0).parts) (hd_ne : d.1 ≠ s0.sup id)
    (g : (mergeBlocks π s0).parts → FiniteTorus 2 L) (y : FiniteTorus 2 L) :
    let σ := mergeBlocks π s0
    let G := torus2DiscSinglePairOp L hm c π s0
    let P := (torus2DiscPairwiseChain α L hm hc0 hc_small).P
    let Wσ := torus2DiscFiberWalk L m hm (ι := σ.parts)
    ∑ f : π.parts → FiniteTorus 2 L, ∑ u : π.parts → FiniteTorus 2 L,
        ∑ v : σ.parts → FiniteTorus 2 L,
          (G ^ j) f u * P ⟨π, u⟩ ⟨σ, v⟩ * (Wσ ^ r) v (Function.update g d y) =
      ∑ f : π.parts → FiniteTorus 2 L, ∑ u : π.parts → FiniteTorus 2 L,
        ∑ v : σ.parts → FiniteTorus 2 L,
          (G ^ j) f u * P ⟨π, u⟩ ⟨σ, v⟩ * (Wσ ^ r) v g := by
  intro σ G P Wσ
  let M := torusMigration two_pos_pw m hm (L := L)
  have hcol_M (k : ℕ) (z : FiniteTorus 2 L) : ∑ w : FiniteTorus 2 L, (M.P ^ k) w z = 1 := by
    induction k generalizing z with
    | zero => simp [Matrix.one_apply]
    | succ k ih =>
      simp_rw [pow_succ, Matrix.mul_apply]
      rw [Finset.sum_comm]
      have hsym (w : FiniteTorus 2 L) : M.P w z = M.P z w := by
        change nearestNeighborWeight 2 L m (z - w) = nearestNeighborWeight 2 L m (w - z)
        rw [← nearestNeighborWeight_symmetric m (z - w), neg_sub]
      simp_rw [← Finset.sum_mul, ih, one_mul, hsym]
      exact M.row_sum z
  have hstep_base (v : σ.parts → FiniteTorus 2 L) (z : FiniteTorus 2 L) :
      ∑ f : π.parts → FiniteTorus 2 L, ∑ u : π.parts → FiniteTorus 2 L,
          (G ^ j) f u * P ⟨π, u⟩ ⟨σ, Function.update v d z⟩ =
        ∑ f : π.parts → FiniteTorus 2 L, ∑ u : π.parts → FiniteTorus 2 L,
          (G ^ j) f u * P ⟨π, u⟩ ⟨σ, v⟩ := by
    have hs0' := Finset.mem_powersetCard.1 hs0
    have hd_old : d.1 ∈ π.parts ∧ d.1 ∉ s0 := by
      have hmem : d.1 ∈ insert (s0.sup id) (π.parts \ s0) :=
        (parts_mergeBlocks hs0'.1 (Finset.card_pos.1 (by omega))) ▸ d.2
      rcases Finset.mem_insert.1 hmem with h1 | h2
      · exact (hd_ne h1).elim
      · exact Finset.mem_sdiff.1 h2
    let d_π : π.parts := ⟨d.1, hd_old.1⟩
    have hd_a : d_π ≠ a0 := fun heq => hd_old.2 (by
      have hval : d.1 = a0.1 := congrArg Subtype.val heq
      have hmem : d.1 ∈ ({a0.1, b0.1} : Finset (Finset α)) := by rw [hval]; simp
      exact hs0_eq.symm ▸ hmem)
    have hd_b : d_π ≠ b0 := fun heq => hd_old.2 (by
      have hval : d.1 = b0.1 := congrArg Subtype.val heq
      have hmem : d.1 ∈ ({a0.1, b0.1} : Finset (Finset α)) := by rw [hval]; simp
      exact hs0_eq.symm ▸ hmem)
    have hP_upd (u : π.parts → FiniteTorus 2 L) (w : FiniteTorus 2 L) :
        P ⟨π, u⟩ ⟨σ, Function.update v d w⟩ =
          ∑ h : π.parts → FiniteTorus 2 L,
            torus2DiscFiberWalk L m hm u h *
              (if pairCoLocated L h s0 ∧ mergeLoc L h s0 = Function.update v d w then c else 0) :=
      torus2DiscPairwiseChain_P_merge L hm hc0 hc_small hs0 u (Function.update v d w)
    have hsum_upd (w : FiniteTorus 2 L) :
        ∑ f : π.parts → FiniteTorus 2 L, ∑ u : π.parts → FiniteTorus 2 L,
            (G ^ j) f u * P ⟨π, u⟩ ⟨σ, Function.update v d w⟩ =
          ∑ h : π.parts → FiniteTorus 2 L,
            (if pairCoLocated L h s0 ∧ mergeLoc L h s0 = Function.update v d w then c else 0) *
              ∑ f : π.parts → FiniteTorus 2 L, ∑ u : π.parts → FiniteTorus 2 L,
                (G ^ j) f u * torus2DiscFiberWalk L m hm u h := by
      simp_rw [hP_upd, Finset.mul_sum]
      conv_lhs =>
        arg 2; ext f
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun h _ => ?_
      refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun u _ => by ring
    have hbi (w : FiniteTorus 2 L) :
        ∑ h : π.parts → FiniteTorus 2 L,
            (if pairCoLocated L h s0 ∧ mergeLoc L h s0 = Function.update v d w then c else 0) *
              (∑ f : π.parts → FiniteTorus 2 L, ∑ u : π.parts → FiniteTorus 2 L,
                (G ^ j) f u * torus2DiscFiberWalk L m hm u h) =
          ∑ h : π.parts → FiniteTorus 2 L,
            (if pairCoLocated L h s0 ∧ mergeLoc L h s0 = v then c else 0) *
              (∑ f : π.parts → FiniteTorus 2 L, ∑ u : π.parts → FiniteTorus 2 L,
                (G ^ j) f u * torus2DiscFiberWalk L m hm u
                  (Function.update h d_π (h d_π + (w - v d)))) := by
      let eShift : (π.parts → FiniteTorus 2 L) ≃ (π.parts → FiniteTorus 2 L) :=
        { toFun := fun h => Function.update h d_π (h d_π + (w - v d))
          invFun := fun h => Function.update h d_π (h d_π - (w - v d))
          left_inv := fun h => by
            funext i
            by_cases hi : i = d_π
            · subst hi; simp
            · simp [hi]
          right_inv := fun h => by
            funext i
            by_cases hi : i = d_π
            · subst hi; simp
            · simp [hi] }
      rw [← Equiv.sum_comp eShift]
      refine Finset.sum_congr rfl fun h _ => ?_
      congr 1
      have hcol_iff : pairCoLocated L (eShift h) s0 ↔ pairCoLocated L h s0 := by
        rw [hs0_eq, pairCoLocated_pair_iff, pairCoLocated_pair_iff]
        have ha1 : eShift h a0 = h a0 := Function.update_of_ne hd_a.symm _ _
        have hb1 : eShift h b0 = h b0 := Function.update_of_ne hd_b.symm _ _
        rw [ha1, hb1]
      have hloc_iff :
          (pairCoLocated L (eShift h) s0 ∧ mergeLoc L (eShift h) s0 = Function.update v d w) ↔
            (pairCoLocated L h s0 ∧ mergeLoc L h s0 = v) := by
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨hcol_iff.1 h1, ?_⟩
          funext c0
          have hc0_eq := congrFun h2 c0
          by_cases hc_d : c0 = d
          · rcases hc_d with rfl
            rw [mergeLoc_old L (eShift h) s0 c0 hd_old.1, Function.update_self] at hc0_eq
            rw [mergeLoc_old L h s0 c0 hd_old.1]
            have hval : eShift h ⟨c0.1, hd_old.1⟩ = h d_π + (w - v c0) := by
              dsimp only [eShift, Equiv.coe_fn_mk]
              exact Function.update_self d_π (h d_π + (w - v c0)) h
            rw [hval] at hc0_eq
            have hsub := congrArg (fun t => t - (w - v c0)) hc0_eq
            simpa [d_π] using hsub
          · rw [Function.update_of_ne hc_d] at hc0_eq
            rw [← hc0_eq]
            by_cases hc_old : c0.1 ∈ π.parts
            · rw [mergeLoc_old L (eShift h) s0 c0 hc_old, mergeLoc_old L h s0 c0 hc_old]
              dsimp only [eShift, Equiv.coe_fn_mk]
              have hne_π : (⟨c0.1, hc_old⟩ : π.parts) ≠ d_π :=
                fun heq => hc_d (Subtype.ext (Subtype.mk.inj heq))
              exact (Function.update_of_ne hne_π _ _).symm
            · have hc_sup : c0 = ⟨s0.sup id, by
                  rw [parts_mergeBlocks hs0'.1 (Finset.card_pos.1 (by omega))]
                  exact Finset.mem_insert_self _ _⟩ := by
                have hmem : c0.1 ∈ insert (s0.sup id) (π.parts \ s0) :=
                  (parts_mergeBlocks hs0'.1 (Finset.card_pos.1 (by omega))) ▸ c0.2
                rcases Finset.mem_insert.1 hmem with h1' | h2'
                · exact Subtype.ext h1'
                · exact (hc_old (Finset.mem_sdiff.1 h2').1).elim
              rw [hc_sup, mergeLoc_sup L hs0'.1 hs0'.2 h1 a0 (by rw [hs0_eq]; simp),
                mergeLoc_sup L hs0'.1 hs0'.2 (hcol_iff.1 h1) a0 (by rw [hs0_eq]; simp)]
              exact (Function.update_of_ne hd_a.symm _ _).symm
        · rintro ⟨h1, h2⟩
          refine ⟨hcol_iff.2 h1, ?_⟩
          funext c0
          by_cases hc_d : c0 = d
          · rcases hc_d with rfl
            rw [mergeLoc_old L (eShift h) s0 c0 hd_old.1, Function.update_self]
            have hv := congrFun h2 c0
            rw [mergeLoc_old L h s0 c0 hd_old.1] at hv
            have hval : eShift h ⟨c0.1, hd_old.1⟩ = h d_π + (w - v c0) := by
              dsimp only [eShift, Equiv.coe_fn_mk]
              exact Function.update_self d_π (h d_π + (w - v c0)) h
            rw [hval]
            change h ⟨c0.1, hd_old.1⟩ + (w - v c0) = w
            rw [hv]
            abel
          · rw [Function.update_of_ne hc_d]
            have hv := congrFun h2 c0
            rw [← hv]
            by_cases hc_old : c0.1 ∈ π.parts
            · rw [mergeLoc_old L (eShift h) s0 c0 hc_old, mergeLoc_old L h s0 c0 hc_old]
              dsimp only [eShift, Equiv.coe_fn_mk]
              have hne_π : (⟨c0.1, hc_old⟩ : π.parts) ≠ d_π :=
                fun heq => hc_d (Subtype.ext (Subtype.mk.inj heq))
              exact Function.update_of_ne hne_π _ _
            · have hc_sup : c0 = ⟨s0.sup id, by
                  rw [parts_mergeBlocks hs0'.1 (Finset.card_pos.1 (by omega))]
                  exact Finset.mem_insert_self _ _⟩ := by
                have hmem : c0.1 ∈ insert (s0.sup id) (π.parts \ s0) :=
                  (parts_mergeBlocks hs0'.1 (Finset.card_pos.1 (by omega))) ▸ c0.2
                rcases Finset.mem_insert.1 hmem with h1' | h2'
                · exact Subtype.ext h1'
                · exact (hc_old (Finset.mem_sdiff.1 h2').1).elim
              rw [hc_sup, mergeLoc_sup L hs0'.1 hs0'.2 (hcol_iff.2 h1) a0 (by rw [hs0_eq]; simp),
                mergeLoc_sup L hs0'.1 hs0'.2 h1 a0 (by rw [hs0_eq]; simp)]
              exact Function.update_of_ne hd_a.symm _ _
      simp only [hloc_iff]
    have hW_indep (h : π.parts → FiniteTorus 2 L) (z' : FiniteTorus 2 L) :
        ∑ f : π.parts → FiniteTorus 2 L, ∑ u : π.parts → FiniteTorus 2 L,
            (G ^ j) f u * torus2DiscFiberWalk L m hm u (Function.update h d_π z') =
          ∑ f : π.parts → FiniteTorus 2 L, ∑ u : π.parts → FiniteTorus 2 L,
            (G ^ j) f u * torus2DiscFiberWalk L m hm u h := by
      have hG_eq : G = torus2DiscSinglePairOp L hm c π ({a0.1, b0.1} : Finset (Finset α)) := by
        dsimp only [G]; rw [hs0_eq]
      have hsum_upd_u (h' : π.parts → FiniteTorus 2 L) :
          ∑ f : π.parts → FiniteTorus 2 L, ∑ u : π.parts → FiniteTorus 2 L,
              (G ^ j) f u * torus2DiscFiberWalk L m hm u h' =
            ∑ p : FiniteTorus 2 L × FiniteTorus 2 L, ∑ q : FiniteTorus 2 L × FiniteTorus 2 L,
              (torus2DiscPairOp L hm c ^ j) p q * (M.P q.1 (h' a0) * M.P q.2 (h' b0)) := by
        rw [Finset.sum_comm]
        simp_rw [← Finset.sum_mul]
        let R : Finset π.parts := ((Finset.univ : Finset π.parts).erase a0).erase b0
        have hcol_G (u : π.parts → FiniteTorus 2 L) :
            ∑ f : π.parts → FiniteTorus 2 L, (G ^ j) f u =
              ∑ p : FiniteTorus 2 L × FiniteTorus 2 L,
                (torus2DiscPairOp L hm c ^ j) p (u a0, u b0) := by
          rw [hG_eq]
          simp_rw [torus2DiscSinglePairOp_pow_factor L hm c π a0 b0 hab0 j]
          let e : (π.parts → FiniteTorus 2 L) ≃
              ((FiniteTorus 2 L × FiniteTorus 2 L) × (R → FiniteTorus 2 L)) :=
            { toFun := fun f => ((f a0, f b0), fun i => f i.1)
              invFun := fun p i =>
                if hia : i = a0 then p.1.1
                else if hib : i = b0 then p.1.2
                else p.2 ⟨i, Finset.mem_erase.2 ⟨hib, Finset.mem_erase.2 ⟨hia, Finset.mem_univ i⟩⟩⟩
              left_inv := fun f => by
                funext i
                by_cases hia : i = a0
                · subst hia; simp
                · by_cases hib : i = b0
                  · subst hib; simp [hia]
                  · simp [hia, hib]
              right_inv := fun p => by
                refine Prod.ext (Prod.ext ?_ ?_) (funext fun i => ?_)
                · simp
                · simp [hab0.symm]
                · have hi1 : i.1 ≠ b0 := (Finset.mem_erase.1 i.2).1
                  have hi2 : i.1 ≠ a0 := (Finset.mem_erase.1 (Finset.mem_erase.1 i.2).2).1
                  simp [hi1, hi2] }
          rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
          have hinner (pq : FiniteTorus 2 L × FiniteTorus 2 L) (q : R → FiniteTorus 2 L) :
              (torus2DiscPairOp L hm c ^ j) (e.symm (pq, q) a0, e.symm (pq, q) b0) (u a0, u b0) *
                  ∏ i ∈ R, (M.P ^ j) (e.symm (pq, q) i) (u i) =
                (torus2DiscPairOp L hm c ^ j) pq (u a0, u b0) *
                  ∏ i : R, (M.P ^ j) (q i) (u i.1) := by
            have ha_eq : e.symm (pq, q) a0 = pq.1 := by simp [e]
            have hb_eq : e.symm (pq, q) b0 = pq.2 := by simp [e, hab0.symm]
            rw [ha_eq, hb_eq]
            congr 1
            rw [← Finset.prod_coe_sort R]
            refine Finset.prod_congr rfl fun i _ => ?_
            have hi1 : i.1 ≠ b0 := (Finset.mem_erase.1 i.2).1
            have hi2 : i.1 ≠ a0 := (Finset.mem_erase.1 (Finset.mem_erase.1 i.2).2).1
            have hi_eq : e.symm (pq, q) i.1 = q i := by simp [e, hi1, hi2]
            rw [hi_eq]
          rw [Finset.sum_congr rfl fun pq _ => Finset.sum_congr rfl fun q _ => hinner pq q]
          simp_rw [← Finset.mul_sum]
          rw [Finset.sum_congr rfl fun pq _ => by
            rw [← Fintype.prod_sum (f := fun (i : R) (w : FiniteTorus 2 L) => (M.P ^ j) w (u i.1))]]
          have hprod1 : ∏ i : R, ∑ w : FiniteTorus 2 L, (M.P ^ j) w (u i.1) = 1 :=
            Finset.prod_eq_one fun i _ => hcol_M j (u i.1)
          rw [Finset.sum_congr rfl fun pq _ => by rw [hprod1, mul_one]]
        simp_rw [hcol_G]
        let e : (π.parts → FiniteTorus 2 L) ≃
            ((FiniteTorus 2 L × FiniteTorus 2 L) × (R → FiniteTorus 2 L)) :=
          { toFun := fun u => ((u a0, u b0), fun i => u i.1)
            invFun := fun p i =>
              if hia : i = a0 then p.1.1
              else if hib : i = b0 then p.1.2
              else p.2 ⟨i, Finset.mem_erase.2 ⟨hib, Finset.mem_erase.2 ⟨hia, Finset.mem_univ i⟩⟩⟩
            left_inv := fun u => by
              funext i
              by_cases hia : i = a0
              · subst hia; simp
              · by_cases hib : i = b0
                · subst hib; simp [hia]
                · simp [hia, hib]
            right_inv := fun p => by
              refine Prod.ext (Prod.ext ?_ ?_) (funext fun i => ?_)
              · simp
              · simp [hab0.symm]
              · have hi1 : i.1 ≠ b0 := (Finset.mem_erase.1 i.2).1
                have hi2 : i.1 ≠ a0 := (Finset.mem_erase.1 (Finset.mem_erase.1 i.2).2).1
                simp [hi1, hi2] }
        rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
        have hsplit_W (u : π.parts → FiniteTorus 2 L) :
            torus2DiscFiberWalk L m hm u h' =
              (M.P (u a0) (h' a0) * M.P (u b0) (h' b0)) * ∏ i ∈ R, M.P (u i) (h' i) := by
          unfold torus2DiscFiberWalk
          have hb_in : b0 ∈ (Finset.univ : Finset π.parts).erase a0 :=
            Finset.mem_erase.2 ⟨hab0.symm, Finset.mem_univ b0⟩
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a0),
            ← Finset.mul_prod_erase ((Finset.univ : Finset π.parts).erase a0) _ hb_in]
          ring
        have hinner (q : FiniteTorus 2 L × FiniteTorus 2 L) (z : R → FiniteTorus 2 L) :
            (∑ p : FiniteTorus 2 L × FiniteTorus 2 L,
                (torus2DiscPairOp L hm c ^ j) p (e.symm (q, z) a0, e.symm (q, z) b0)) *
                torus2DiscFiberWalk L m hm (e.symm (q, z)) h' =
              ((∑ p : FiniteTorus 2 L × FiniteTorus 2 L, (torus2DiscPairOp L hm c ^ j) p q) *
                (M.P q.1 (h' a0) * M.P q.2 (h' b0))) *
                ∏ i : R, M.P (z i) (h' i.1) := by
          rw [hsplit_W]
          have ha_eq : e.symm (q, z) a0 = q.1 := by simp [e]
          have hb_eq : e.symm (q, z) b0 = q.2 := by simp [e, hab0.symm]
          rw [ha_eq, hb_eq, ← mul_assoc]
          congr 1
          rw [← Finset.prod_coe_sort R]
          refine Finset.prod_congr rfl fun i _ => ?_
          have hi1 : i.1 ≠ b0 := (Finset.mem_erase.1 i.2).1
          have hi2 : i.1 ≠ a0 := (Finset.mem_erase.1 (Finset.mem_erase.1 i.2).2).1
          have hi_eq : e.symm (q, z) i.1 = z i := by simp [e, hi1, hi2]
          rw [hi_eq]
        rw [Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun z _ => hinner q z]
        simp_rw [← Finset.mul_sum]
        rw [Finset.sum_congr rfl fun q _ => by
          rw [← Fintype.prod_sum (f := fun (i : R) (w : FiniteTorus 2 L) => M.P w (h' i.1))]]
        have hprod1 : ∏ i : R, ∑ w : FiniteTorus 2 L, M.P w (h' i.1) = 1 :=
          Finset.prod_eq_one fun i _ => by simpa [pow_one] using hcol_M 1 (h' i.1)
        rw [Finset.sum_congr rfl fun q _ => by rw [hprod1, mul_one, Finset.sum_mul]]
        rw [Finset.sum_comm]
      rw [hsum_upd_u, hsum_upd_u, Function.update_of_ne hd_a.symm, Function.update_of_ne hd_b.symm]
    rw [hsum_upd z, hbi z]
    have heq0 : v = Function.update v d (v d) := (Function.update_eq_self d v).symm
    have hsum_v : ∑ f : π.parts → FiniteTorus 2 L, ∑ u : π.parts → FiniteTorus 2 L,
        (G ^ j) f u * P ⟨π, u⟩ ⟨σ, v⟩ =
        ∑ h : π.parts → FiniteTorus 2 L,
          (if pairCoLocated L h s0 ∧ mergeLoc L h s0 = v then c else 0) *
            ∑ f : π.parts → FiniteTorus 2 L, ∑ u : π.parts → FiniteTorus 2 L,
              (G ^ j) f u * torus2DiscFiberWalk L m hm u h := by
      conv_lhs => rw [heq0]
      rw [hsum_upd (v d)]
      simp only [Function.update_eq_self]
    rw [hsum_v]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [hW_indep]
  let ν (v : σ.parts → FiniteTorus 2 L) : ℝ :=
    ∑ f : π.parts → FiniteTorus 2 L, ∑ u : π.parts → FiniteTorus 2 L, (G ^ j) f u * P ⟨π, u⟩ ⟨σ, v⟩
  have hre (g' : σ.parts → FiniteTorus 2 L) :
      ∑ f : π.parts → FiniteTorus 2 L, ∑ u : π.parts → FiniteTorus 2 L,
          ∑ v : σ.parts → FiniteTorus 2 L, (G ^ j) f u * P ⟨π, u⟩ ⟨σ, v⟩ * (Wσ ^ r) v g' =
        ∑ v : σ.parts → FiniteTorus 2 L, ν v * (Wσ ^ r) v g' := by
    conv_lhs =>
      arg 2; ext f
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    dsimp only [ν]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Finset.sum_mul]
  rw [hre, hre]
  let eShift : (σ.parts → FiniteTorus 2 L) ≃ (σ.parts → FiniteTorus 2 L) :=
    { toFun := fun v => Function.update v d (v d + (y - g d))
      invFun := fun v => Function.update v d (v d - (y - g d))
      left_inv := fun v => by
        funext i
        by_cases hi : i = d
        · subst hi; simp
        · simp [hi]
      right_inv := fun v => by
        funext i
        by_cases hi : i = d
        · subst hi; simp
        · simp [hi] }
  rw [← Equiv.sum_comp eShift]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hν_eq : ν (eShift v) = ν v := hstep_base v (v d + (y - g d))
  have hW_eq : (Wσ ^ r) (eShift v) (Function.update g d y) = (Wσ ^ r) v g := by
    simp only [Wσ, torus2DiscFiberWalk_pow]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hi : i = d
    · rcases hi with rfl
      simp only [eShift, Equiv.coe_fn_mk, Function.update_self]
      have htrans (k : ℕ) (a b t : FiniteTorus 2 L) :
          (M.P ^ k) (a + t) (b + t) = (M.P ^ k) a b := by
        induction k generalizing a with
        | zero =>
          simp only [pow_zero, Matrix.one_apply]
          have : (a + t = b + t) ↔ a = b := add_left_inj t
          simp [this]
        | succ k ih =>
          rw [pow_succ', Matrix.mul_apply, Matrix.mul_apply,
            ← Equiv.sum_comp (Equiv.addRight t)]
          refine Finset.sum_congr rfl fun w _ => ?_
          change M.P (a + t) (w + t) * (M.P ^ k) (w + t) (b + t) = M.P a w * (M.P ^ k) w b
          rw [ih w]
          congr 1
          change nearestNeighborWeight 2 L m ((w + t) - (a + t)) =
            nearestNeighborWeight 2 L m (w - a)
          congr 1; abel
      have htr := htrans r (v i) (g i) (y - g i)
      have hsub : g i + (y - g i) = y := by abel
      rw [hsub] at htr
      exact htr
    · simp only [eShift, Equiv.coe_fn_mk, Function.update_of_ne hi]
  rw [hν_eq, hW_eq]

end DiscreteMacro

end


section

open Finset Filter Topology MeasureTheory Rhone.MarkovChain
open Rhone.Coalescent.SteppingStoneIBD Rhone.Coalescent.Torus2DFourierGreen
open scoped ENNReal

section DiscreteMacroStep

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Source: berestycki2009, sec. 5.4, Thm. 5.8, pp. 143–144. -/
noncomputable def torus2DiscPairUnifCdf (L : ℕ) [NeZero L] {m c : ℝ}
    (hm : m ∈ Set.Icc (0 : ℝ) 1) (hc : c ∈ Set.Icc (0 : ℝ) 1) (k : ℕ) : ℝ :=
  ((L : ℝ) ^ 2)⁻¹ * ∑ z : FiniteTorus 2 L, torus2DiscPairCdf L hm hc k z

theorem torus2DiscPairUnifCdf_nonneg (L : ℕ) [NeZero L] {m c : ℝ}
    (hm : m ∈ Set.Icc (0 : ℝ) 1) (hc : c ∈ Set.Icc (0 : ℝ) 1) (k : ℕ) :
    0 ≤ torus2DiscPairUnifCdf L hm hc k :=
  mul_nonneg (inv_nonneg.2 (sq_nonneg _))
    (Finset.sum_nonneg fun z _ => torus2DiscPairCdf_nonneg L hm hc k z)

theorem torus2DiscPairUnifCdf_le_one (L : ℕ) [NeZero L] {m c : ℝ}
    (hm : m ∈ Set.Icc (0 : ℝ) 1) (hc : c ∈ Set.Icc (0 : ℝ) 1) (k : ℕ) :
    torus2DiscPairUnifCdf L hm hc k ≤ 1 := by
  unfold torus2DiscPairUnifCdf
  have hL2 : (0 : ℝ) < (L : ℝ) ^ 2 := by
    have : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L); positivity
  calc
    ((L : ℝ) ^ 2)⁻¹ * ∑ z : FiniteTorus 2 L, torus2DiscPairCdf L hm hc k z ≤
        ((L : ℝ) ^ 2)⁻¹ * ∑ _z : FiniteTorus 2 L, (1 : ℝ) :=
      mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun z _ => torus2DiscPairCdf_le_one L hm hc k z) (inv_nonneg.2 hL2.le)
    _ = 1 := by simp [FiniteTorus, ZMod.card, inv_mul_cancel₀ hL2.ne']

theorem torus2DiscPairUnifCdf_mono (L : ℕ) [NeZero L] {m c : ℝ}
    (hm : m ∈ Set.Icc (0 : ℝ) 1) (hc : c ∈ Set.Icc (0 : ℝ) 1) :
    Monotone (torus2DiscPairUnifCdf L hm hc) := fun _ _ hkl =>
  mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun z _ => torus2DiscPairCdf_mono L hm hc z hkl) (by positivity)

theorem torus2Disc_fiberOp_row_sum_le_one (L : ℕ) [NeZero L] {m c : ℝ}
    (hm : m ∈ Set.Icc (0 : ℝ) 1) (hc0 : 0 ≤ c)
    (hc_small : ((Fintype.card α).choose 2 : ℝ) * c ≤ 1)
    (π : Finpartition (univ : Finset α)) (k : ℕ) (f : π.parts → FiniteTorus 2 L) :
    ∑ g : π.parts → FiniteTorus 2 L, (torus2DiscFiberOp L hm c π ^ k) f g ≤ 1 := by
  have hle : ∀ u v, torus2DiscFiberOp L hm c π u v ≤ torus2DiscFiberWalk L m hm u v := by
    intro u v
    unfold torus2DiscFiberOp
    have hnn : 0 ≤ c * ((colocPairs L ⟨π, v⟩).card : ℝ) := by positivity
    have hW := torus2DiscFiberWalk_nonneg L hm u v
    nlinarith
  calc
    ∑ g : π.parts → FiniteTorus 2 L, (torus2DiscFiberOp L hm c π ^ k) f g ≤
        ∑ g : π.parts → FiniteTorus 2 L, (torus2DiscFiberWalk L m hm ^ k) f g :=
      Finset.sum_le_sum fun g _ =>
        matrix_pow_le_pow (torus2DiscFiberOp_nonneg L hm hc0 hc_small π) hle k f g
    _ = 1 := by
      rw [Finset.sum_congr rfl fun g _ => torus2DiscFiberWalk_pow L hm k f g]
      rw [← Fintype.prod_sum (f := fun i u =>
        ((torusMigration two_pos_pw m hm (L := L)).P ^ k) (f i) u)]
      exact Finset.prod_eq_one fun i _ =>
        finChain_pow_row_sum (torusMigration two_pos_pw m hm (L := L)) k (f i)

theorem torus2DiscPairCdf_neg (L : ℕ) [NeZero L] {m c : ℝ}
    (hm : m ∈ Set.Icc (0 : ℝ) 1) (hc : c ∈ Set.Icc (0 : ℝ) 1)
    (k : ℕ) (z : FiniteTorus 2 L) :
    torus2DiscPairCdf L hm hc k (-z) = torus2DiscPairCdf L hm hc k z := by
  have hsym_w (w : FiniteTorus 2 L) :
      torus2DiscDispWeight L m (-w) = torus2DiscDispWeight L m w := by
    unfold torus2DiscDispWeight
    rw [← Equiv.sum_comp (Equiv.neg (FiniteTorus 2 L))]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Equiv.neg_apply]
    rw [nearestNeighborWeight_symmetric m x, ← nearestNeighborWeight_symmetric m (-x + -w)]
    have : -(-x + -w) = x + w := by abel
    rw [this]
  induction k generalizing z with
  | zero => simp [torus2DiscPairCdf_zero]
  | succ k' ihk =>
    rw [torus2DiscPairCdf_succ, torus2DiscPairCdf_succ, neg_neg, hsym_w z,
      ← Equiv.sum_comp (Equiv.neg (FiniteTorus 2 L))]
    congr 1
    refine Finset.sum_congr rfl fun z' _ => ?_
    simp only [Equiv.neg_apply, neg_eq_zero, ihk z']
    have : -z' - -z = -(z' - z) := by abel
    rw [this, hsym_w]

theorem torus2Disc_singlePair_sum_merge_eq (L : ℕ) [NeZero L] {m c : ℝ}
    (hm : m ∈ Set.Icc (0 : ℝ) 1) (hc : c ∈ Set.Icc (0 : ℝ) 1)
    (π : Finpartition (univ : Finset α)) (a b : π.parts) (hab : a ≠ b) (k : ℕ)
    (f : π.parts → FiniteTorus 2 L) :
    let W := torus2DiscFiberWalk L m hm (ι := π.parts)
    let G := torus2DiscSinglePairOp L hm c π ({a.1, b.1} : Finset (Finset α))
    ∑ j ∈ Finset.range k, ∑ u : π.parts → FiniteTorus 2 L, ∑ h : π.parts → FiniteTorus 2 L,
        (G ^ j) f u * (W - G) u h =
      torus2DiscPairCdf L hm hc k (f b - f a) := by
  intro W G
  have hsum_W (h : π.parts → FiniteTorus 2 L) (r : ℕ) :
      ∑ g : π.parts → FiniteTorus 2 L, (W ^ r) h g = 1 := by
    rw [Finset.sum_congr rfl fun g _ => torus2DiscFiberWalk_pow L hm r h g]
    rw [← Fintype.prod_sum (f := fun i u =>
      ((torusMigration two_pos_pw m hm (L := L)).P ^ r) (h i) u)]
    exact Finset.prod_eq_one fun i _ =>
      finChain_pow_row_sum (torusMigration two_pos_pw m hm (L := L)) r (h i)
  have h1 : ∑ j ∈ Finset.range k, ∑ u : π.parts → FiniteTorus 2 L, ∑ h : π.parts → FiniteTorus 2 L,
      (G ^ j) f u * (W - G) u h =
      ∑ g : π.parts → FiniteTorus 2 L, (W ^ k - G ^ k) f g := by
    rw [matrix_pow_sub_pow G W k]
    simp_rw [Matrix.sum_apply]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp_rw [Matrix.mul_apply]
    conv_rhs => rw [Finset.sum_comm]
    have hre : ∑ h : π.parts → FiniteTorus 2 L,
        ∑ g : π.parts → FiniteTorus 2 L,
          (∑ u : π.parts → FiniteTorus 2 L, (G ^ j) f u * (W - G) u h) *
            (W ^ (k - 1 - j)) h g =
        ∑ u : π.parts → FiniteTorus 2 L, ∑ h : π.parts → FiniteTorus 2 L,
          (G ^ j) f u * (W - G) u h := by
      conv_lhs =>
        arg 2; ext h
        rw [← Finset.mul_sum, hsum_W h (k - 1 - j), mul_one]
      rw [Finset.sum_comm]
    exact hre.symm
  rw [h1]
  simp only [Matrix.sub_apply, Finset.sum_sub_distrib, hsum_W f k]
  dsimp only [G]
  rw [torus2DiscSinglePairOp_row_sum L hm hc π a b hab k f]
  ring

theorem torus2Disc_single_merger_upper (L : ℕ) [NeZero L] {m c : ℝ}
    (hm : m ∈ Set.Icc (0 : ℝ) 1) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hc_small : ((Fintype.card α).choose 2 : ℝ) * c ≤ 1)
    {π : Finpartition (univ : Finset α)} {s0 : Finset (Finset α)}
    (hs0 : s0 ∈ π.parts.powersetCard 2) (a0 b0 : π.parts)
    (hab0 : a0 ≠ b0) (hs0_eq : s0 = {a0.1, b0.1}) (k : ℕ)
    (f : π.parts → FiniteTorus 2 L) :
    let P := (torus2DiscPairwiseChain α L hm hc0 hc_small).P
    let σ := mergeBlocks π s0
    ∑ g : σ.parts → FiniteTorus 2 L, (P ^ k) ⟨π, f⟩ ⟨σ, g⟩ ≤
      torus2DiscPairCdf L hm ⟨hc0, hc1⟩ k (f b0 - f a0) := by
  intro P σ
  let W := torus2DiscFiberWalk L m hm (ι := π.parts)
  let F := torus2DiscFiberOp L hm c π
  let G := torus2DiscSinglePairOp L hm c π s0
  rw [Finset.sum_congr rfl fun g _ => torus2DiscPairwiseChain_pow_merge L hm hc0 hc_small hs0 k f g]
  rw [Finset.sum_comm]
  have h1 :
      ∑ j ∈ Finset.range k, ∑ g : σ.parts → FiniteTorus 2 L,
        ∑ u : π.parts → FiniteTorus 2 L, ∑ v : σ.parts → FiniteTorus 2 L,
          (F ^ j) f u * P ⟨π, u⟩ ⟨σ, v⟩ * (torus2DiscFiberOp L hm c σ ^ (k - 1 - j)) v g ≤
      ∑ j ∈ Finset.range k, ∑ u : π.parts → FiniteTorus 2 L, ∑ v : σ.parts → FiniteTorus 2 L,
          (F ^ j) f u * P ⟨π, u⟩ ⟨σ, v⟩ := by
    refine Finset.sum_le_sum fun j _ => ?_
    rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext u
      rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
    rw [← Finset.mul_sum]
    exact mul_le_of_le_one_right
      (mul_nonneg (matrix_pow_nonneg_of_nonneg (torus2DiscFiberOp_nonneg L hm hc0 hc_small π) j f u)
        ((torus2DiscPairwiseChain α L hm hc0 hc_small).nonneg _ _))
      (torus2Disc_fiberOp_row_sum_le_one L hm hc0 hc_small σ (k - 1 - j) v)
  refine h1.trans ?_
  have h2 :
      ∑ j ∈ Finset.range k, ∑ u : π.parts → FiniteTorus 2 L, ∑ v : σ.parts → FiniteTorus 2 L,
          (F ^ j) f u * P ⟨π, u⟩ ⟨σ, v⟩ =
      ∑ j ∈ Finset.range k, ∑ u : π.parts → FiniteTorus 2 L, ∑ h : π.parts → FiniteTorus 2 L,
          (F ^ j) f u * (W - G) u h := by
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum,
      torus2DiscPairwiseChain_P_merge_sum L hm hc0 hc_small hs0 u]
  rw [h2]
  have h3 :
      ∑ j ∈ Finset.range k, ∑ u : π.parts → FiniteTorus 2 L, ∑ h : π.parts → FiniteTorus 2 L,
          (F ^ j) f u * (W - G) u h ≤
      ∑ j ∈ Finset.range k, ∑ u : π.parts → FiniteTorus 2 L, ∑ h : π.parts → FiniteTorus 2 L,
          (G ^ j) f u * (W - G) u h := by
    refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun h _ => ?_
    have hWG_nn : 0 ≤ (W - G) u h := by
      simp only [Matrix.sub_apply, W, G, torus2DiscSinglePairOp]
      have hW0 := torus2DiscFiberWalk_nonneg L hm u h
      split_ifs <;> nlinarith
    exact mul_le_mul_of_nonneg_right
      (matrix_pow_le_pow (torus2DiscFiberOp_nonneg L hm hc0 hc_small π)
        (torus2DiscFiberOp_le_singlePairOp L hm hc0 π hs0) j f u) hWG_nn
  refine h3.trans (le_of_eq ?_)
  dsimp only [G]
  rw [hs0_eq]
  exact torus2Disc_singlePair_sum_merge_eq L hm ⟨hc0, hc1⟩ π a0 b0 hab0 k f

private theorem torus2Disc_single_merger_term1_le (L : ℕ) [NeZero L] {m c : ℝ}
    (hm : m ∈ Set.Icc (0 : ℝ) 1) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hc_small : ((Fintype.card α).choose 2 : ℝ) * c ≤ 1)
    {π : Finpartition (univ : Finset α)} {s0 : Finset (Finset α)}
    (hs0 : s0 ∈ π.parts.powersetCard 2) (a0 b0 : π.parts)
    (hab0 : a0 ≠ b0) (hs0_eq : s0 = {a0.1, b0.1}) (k : ℕ) :
    let W := torus2DiscFiberWalk L m hm (ι := π.parts)
    let F := torus2DiscFiberOp L hm c π
    let G (s : Finset (Finset α)) := torus2DiscSinglePairOp L hm c π s
    let wπ : ℝ := ((L : ℝ) ^ 2)⁻¹ ^ π.parts.card
    let pk := torus2DiscPairUnifCdf L hm ⟨hc0, hc1⟩ k
    wπ * ∑ f : π.parts → FiniteTorus 2 L, ∑ j ∈ Finset.range k,
        ∑ u : π.parts → FiniteTorus 2 L, ∑ h : π.parts → FiniteTorus 2 L,
          ((G s0 ^ j - F ^ j) f u) * (W - G s0) u h ≤
      ((π.parts.card.choose 2 : ℕ) : ℝ) * pk ^ 2 := by
  intro W F G wπ pk
  have hwπ_nn : 0 ≤ wπ := by positivity
  let Term1 : ℝ :=
    wπ * ∑ f : π.parts → FiniteTorus 2 L, ∑ j ∈ Finset.range k,
      ∑ u : π.parts → FiniteTorus 2 L, ∑ h : π.parts → FiniteTorus 2 L,
        ((G s0 ^ j - F ^ j) f u) * (W - G s0) u h
  change Term1 ≤ ((π.parts.card.choose 2 : ℕ) : ℝ) * pk ^ 2
  have hTerm1_le : Term1 ≤ ((π.parts.card.choose 2 : ℕ) : ℝ) * pk ^ 2 := by
    have hGs0_sub : G s0 - F = ∑ s' ∈ (π.parts.powersetCard 2).erase s0, (W - G s') := by
      ext u v
      simp only [Matrix.sub_apply, Matrix.sum_apply, W, F, G, torus2DiscFiberOp,
        torus2DiscSinglePairOp]
      have hterm (s' : Finset (Finset α)) :
          torus2DiscFiberWalk L m hm u v -
            torus2DiscFiberWalk L m hm u v * (if pairCoLocated L v s' then 1 - c else 1) =
          torus2DiscFiberWalk L m hm u v * c * (if pairCoLocated L v s' then 1 else 0) := by
        split_ifs <;> ring
      simp_rw [hterm, ← Finset.mul_sum]
      have hcard_all : ∑ s' ∈ π.parts.powersetCard 2,
          (if pairCoLocated L v s' then (1 : ℝ) else 0) =
          ((colocPairs L ⟨π, v⟩).card : ℝ) := by
        unfold colocPairs; rw [Finset.sum_boole]
      have hcard_er :
          ∑ s' ∈ (π.parts.powersetCard 2).erase s0, (if pairCoLocated L v s' then (1 : ℝ) else 0) =
            ((colocPairs L ⟨π, v⟩).card : ℝ) - (if pairCoLocated L v s0 then 1 else 0) := by
        have h1 := Finset.add_sum_erase (π.parts.powersetCard 2)
          (fun s' => if pairCoLocated L v s' then (1 : ℝ) else 0) hs0
        linarith
      rw [hcard_er]
      split_ifs <;> ring
    have hF_nn := torus2DiscFiberOp_nonneg L hm hc0 hc_small π
    have hGs0_nn : ∀ u v, 0 ≤ G s0 u v := fun u v =>
      (hF_nn u v).trans (torus2DiscFiberOp_le_singlePairOp L hm hc0 π hs0 u v)
    have hWG_nn (s' : Finset (Finset α)) (u v : π.parts → FiniteTorus 2 L) :
        0 ≤ (W - G s') u v := by
      simp only [Matrix.sub_apply, W, G, torus2DiscSinglePairOp]
      have hW0 := torus2DiscFiberWalk_nonneg L hm u v
      split_ifs <;> nlinarith
    have hbound1 :
        Term1 ≤ ∑ s' ∈ (π.parts.powersetCard 2).erase s0,
          wπ * ∑ r ∈ Finset.range k, ∑ h : π.parts → FiniteTorus 2 L,
            (∑ f : π.parts → FiniteTorus 2 L, (G s' ^ r * (W - G s')) f h) *
              torus2DiscPairCdf L hm ⟨hc0, hc1⟩ k (h b0 - h a0) := by
      dsimp only [Term1]
      have hinner_j (f : π.parts → FiniteTorus 2 L) (j : ℕ) (hj : j ∈ Finset.range k) :
          ∑ u : π.parts → FiniteTorus 2 L, ∑ h : π.parts → FiniteTorus 2 L,
              (G s0 ^ j - F ^ j) f u * (W - G s0) u h ≤
            ∑ s' ∈ (π.parts.powersetCard 2).erase s0, ∑ r ∈ Finset.range j,
              ∑ v : π.parts → FiniteTorus 2 L,
                (G s' ^ r * (W - G s')) f v *
                  ∑ u : π.parts → FiniteTorus 2 L, ∑ h : π.parts → FiniteTorus 2 L,
                    (G s0 ^ (j - 1 - r)) v u * (W - G s0) u h := by
        rw [matrix_pow_sub_pow F (G s0) j, hGs0_sub]
        have hstep_le :
            ∑ u : π.parts → FiniteTorus 2 L, ∑ h : π.parts → FiniteTorus 2 L,
                (∑ r ∈ Finset.range j, F ^ r *
                  (∑ s' ∈ (π.parts.powersetCard 2).erase s0, (W - G s')) *
                  G s0 ^ (j - 1 - r)) f u * (W - G s0) u h ≤
            ∑ u : π.parts → FiniteTorus 2 L, ∑ h : π.parts → FiniteTorus 2 L,
                (∑ s' ∈ (π.parts.powersetCard 2).erase s0, ∑ r ∈ Finset.range j,
                  (G s' ^ r * (W - G s') * G s0 ^ (j - 1 - r)) f u) * (W - G s0) u h := by
          refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun h _ =>
            mul_le_mul_of_nonneg_right ?_ (hWG_nn s0 u h)
          simp_rw [Finset.mul_sum, Finset.sum_mul, Matrix.sum_apply]
          rw [Finset.sum_comm]
          refine Finset.sum_le_sum fun s' hs' => Finset.sum_le_sum fun r _ => ?_
          have hs'_mem : s' ∈ π.parts.powersetCard 2 := Finset.mem_of_mem_erase hs'
          rw [Matrix.mul_apply, Matrix.mul_apply]
          refine Finset.sum_le_sum fun v _ =>
            mul_le_mul_of_nonneg_right ?_ (matrix_pow_nonneg_of_nonneg hGs0_nn _ v u)
          rw [Matrix.mul_apply, Matrix.mul_apply]
          refine Finset.sum_le_sum fun w _ =>
            mul_le_mul_of_nonneg_right
              (matrix_pow_le_pow hF_nn (torus2DiscFiberOp_le_singlePairOp L hm hc0 π hs'_mem) r f w)
              (hWG_nn s' w v)
        refine hstep_le.trans (le_of_eq ?_)
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        conv_lhs =>
          arg 2; ext h
          rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s' _ => ?_
        conv_lhs =>
          arg 2; ext u
          rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => ?_
        have hmul_v (u : π.parts → FiniteTorus 2 L) :
            ((G s' ^ r * (W - G s')) * G s0 ^ (j - 1 - r)) f u =
              ∑ v : π.parts → FiniteTorus 2 L,
                (G s' ^ r * (W - G s')) f v * (G s0 ^ (j - 1 - r)) v u :=
          Matrix.mul_apply
        simp_rw [hmul_v, Finset.sum_mul]
        rw [Finset.sum_comm]
        conv_lhs =>
          arg 2; ext h
          rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun h _ => by ring
      have hsum_all := mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum (s := (Finset.univ : Finset (π.parts → FiniteTorus 2 L))) fun f _ =>
          Finset.sum_le_sum fun j hj => hinner_j f j hj) hwπ_nn
      refine hsum_all.trans ?_
      have hswap_all :
          wπ * ∑ f : π.parts → FiniteTorus 2 L, ∑ j ∈ Finset.range k,
            ∑ s' ∈ (π.parts.powersetCard 2).erase s0, ∑ r ∈ Finset.range j,
              ∑ v : π.parts → FiniteTorus 2 L,
                (G s' ^ r * (W - G s')) f v *
                  ∑ u : π.parts → FiniteTorus 2 L, ∑ h : π.parts → FiniteTorus 2 L,
                    (G s0 ^ (j - 1 - r)) v u * (W - G s0) u h =
          ∑ s' ∈ (π.parts.powersetCard 2).erase s0,
            wπ * ∑ r ∈ Finset.range k, ∑ v : π.parts → FiniteTorus 2 L,
              (∑ f : π.parts → FiniteTorus 2 L, (G s' ^ r * (W - G s')) f v) *
                ∑ t ∈ Finset.range (k - 1 - r),
                  ∑ u : π.parts → FiniteTorus 2 L, ∑ h : π.parts → FiniteTorus 2 L,
                    (G s0 ^ t) v u * (W - G s0) u h := by
        have hstep1 :
            ∑ f : π.parts → FiniteTorus 2 L, ∑ j ∈ Finset.range k,
              ∑ s' ∈ (π.parts.powersetCard 2).erase s0, ∑ r ∈ Finset.range j,
                ∑ v : π.parts → FiniteTorus 2 L,
                  (G s' ^ r * (W - G s')) f v *
                    ∑ u : π.parts → FiniteTorus 2 L, ∑ h : π.parts → FiniteTorus 2 L,
                      (G s0 ^ (j - 1 - r)) v u * (W - G s0) u h =
            ∑ s' ∈ (π.parts.powersetCard 2).erase s0,
              ∑ f : π.parts → FiniteTorus 2 L, ∑ j ∈ Finset.range k, ∑ r ∈ Finset.range j,
                ∑ v : π.parts → FiniteTorus 2 L,
                  (G s' ^ r * (W - G s')) f v *
                    ∑ u : π.parts → FiniteTorus 2 L, ∑ h : π.parts → FiniteTorus 2 L,
                      (G s0 ^ (j - 1 - r)) v u * (W - G s0) u h := by
          conv_lhs =>
            arg 2; ext f
            rw [Finset.sum_comm]
          rw [Finset.sum_comm]
        rw [hstep1, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s' _ => ?_
        congr 1
        have htri (Φ : ℕ → ℕ → ℝ) :
            ∑ j ∈ Finset.range k, ∑ r ∈ Finset.range j, Φ r (j - 1 - r) =
              ∑ r ∈ Finset.range k, ∑ t ∈ Finset.range (k - 1 - r), Φ r t := by
          have h1 : ∑ j ∈ Finset.range k, ∑ r ∈ Finset.range j, Φ r (j - 1 - r) =
              ∑ j ∈ Finset.range k, ∑ r ∈ Finset.range k, if r < j then Φ r (j - 1 - r) else 0 := by
            refine Finset.sum_congr rfl fun j hj => ?_
            rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ (fun _ _ => rfl)
            ext r; simp only [Finset.mem_range, Finset.mem_filter]
            have hjk : j < k := Finset.mem_range.1 hj
            omega
          rw [h1, Finset.sum_comm]
          refine Finset.sum_congr rfl fun r hr => ?_
          have hrk : r < k := Finset.mem_range.1 hr
          rw [← Finset.sum_filter]
          refine Finset.sum_bij (fun j _ => j - 1 - r) ?_ ?_ ?_ ?_
          · intro j hj
            simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
            omega
          · intro j1 hj1 j2 hj2 heq
            simp only [Finset.mem_filter, Finset.mem_range] at hj1 hj2
            omega
          · intro t ht
            simp only [Finset.mem_range] at ht
            refine ⟨t + r + 1, ?_, by omega⟩
            simp only [Finset.mem_filter, Finset.mem_range]
            omega
          · intro j _; rfl
        have hswap_f :
            ∑ f : π.parts → FiniteTorus 2 L, ∑ j ∈ Finset.range k, ∑ r ∈ Finset.range j,
              ∑ v : π.parts → FiniteTorus 2 L,
                (G s' ^ r * (W - G s')) f v *
                  ∑ u : π.parts → FiniteTorus 2 L, ∑ h : π.parts → FiniteTorus 2 L,
                    (G s0 ^ (j - 1 - r)) v u * (W - G s0) u h =
            ∑ j ∈ Finset.range k, ∑ r ∈ Finset.range j,
              ∑ v : π.parts → FiniteTorus 2 L,
                (∑ f : π.parts → FiniteTorus 2 L, (G s' ^ r * (W - G s')) f v) *
                  ∑ u : π.parts → FiniteTorus 2 L, ∑ h : π.parts → FiniteTorus 2 L,
                    (G s0 ^ (j - 1 - r)) v u * (W - G s0) u h := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun v _ => by rw [Finset.sum_mul]
        rw [hswap_f, htri (fun r t =>
          ∑ v : π.parts → FiniteTorus 2 L,
            (∑ f : π.parts → FiniteTorus 2 L, (G s' ^ r * (W - G s')) f v) *
              ∑ u : π.parts → FiniteTorus 2 L, ∑ h : π.parts → FiniteTorus 2 L,
                (G s0 ^ t) v u * (W - G s0) u h)]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ => by rw [Finset.mul_sum]
      rw [hswap_all]
      refine Finset.sum_le_sum fun s' hs' => mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun v _ => ?_) hwπ_nn
      have hGs'_nn : ∀ u w, 0 ≤ G s' u w := fun u w =>
        (hF_nn u w).trans
          (torus2DiscFiberOp_le_singlePairOp L hm hc0 π (Finset.mem_of_mem_erase hs') u w)
      have hcoeff_nn : 0 ≤ ∑ f : π.parts → FiniteTorus 2 L, (G s' ^ r * (W - G s')) f v :=
        Finset.sum_nonneg fun f _ => by
          rw [Matrix.mul_apply]
          exact Finset.sum_nonneg fun w _ =>
            mul_nonneg (matrix_pow_nonneg_of_nonneg hGs'_nn r f w) (hWG_nn s' w v)
      refine mul_le_mul_of_nonneg_left ?_ hcoeff_nn
      have heq_t : ∑ t ∈ Finset.range (k - 1 - r),
          ∑ u : π.parts → FiniteTorus 2 L, ∑ h : π.parts → FiniteTorus 2 L,
            (G s0 ^ t) v u * (W - G s0) u h =
          torus2DiscPairCdf L hm ⟨hc0, hc1⟩ (k - 1 - r) (v b0 - v a0) := by
        dsimp only [G]; rw [hs0_eq]
        exact torus2Disc_singlePair_sum_merge_eq L hm ⟨hc0, hc1⟩ π a0 b0 hab0 (k - 1 - r) v
      rw [heq_t]
      exact torus2DiscPairCdf_mono L hm ⟨hc0, hc1⟩ (v b0 - v a0) (by omega)
    refine hbound1.trans ?_
    have heach (s' : Finset (Finset α)) (hs' : s' ∈ (π.parts.powersetCard 2).erase s0) :
        wπ * ∑ r ∈ Finset.range k, ∑ h : π.parts → FiniteTorus 2 L,
            (∑ f : π.parts → FiniteTorus 2 L, (G s' ^ r * (W - G s')) f h) *
              torus2DiscPairCdf L hm ⟨hc0, hc1⟩ k (h b0 - h a0) = pk ^ 2 := by
      have hs'_ne : s' ≠ s0 := (Finset.mem_erase.1 hs').1
      have hs'_mem := Finset.mem_powersetCard.1 (Finset.mem_of_mem_erase hs')
      obtain ⟨u', v', huv', hs'_eq⟩ := Finset.card_eq_two.1 hs'_mem.2
      let a' : π.parts := ⟨u', hs'_mem.1 (by rw [hs'_eq]; simp)⟩
      let b' : π.parts := ⟨v', hs'_mem.1 (by rw [hs'_eq]; simp)⟩
      have hab' : a' ≠ b' := fun h => huv' (congrArg Subtype.val h)
      have hs'_pair : s' = {a'.1, b'.1} := hs'_eq
      have hnot_both : (b0 ≠ a' ∧ b0 ≠ b') ∨ (a0 ≠ a' ∧ a0 ≠ b') := by
        by_contra hboth
        push Not at hboth
        have hb0_in : b0.1 ∈ s' := by
          rw [hs'_pair]
          by_cases h1 : b0 = a'
          · simp [h1]
          · simp [hboth.1 h1]
        have ha0_in : a0.1 ∈ s' := by
          rw [hs'_pair]
          by_cases h1 : a0 = a'
          · simp [h1]
          · simp [hboth.2 h1]
        have hsub : s0 ⊆ s' := by
          rw [hs0_eq]
          exact Finset.insert_subset ha0_in (Finset.singleton_subset_iff.2 hb0_in)
        have heq_card : s0.card = s'.card := by
          rw [(Finset.mem_powersetCard.1 hs0).2, hs'_mem.2]
        exact hs'_ne (Finset.eq_of_subset_of_card_le hsub heq_card.ge).symm
      have hindep (r : ℕ) :
          ∑ h : π.parts → FiniteTorus 2 L,
              (∑ f : π.parts → FiniteTorus 2 L, (G s' ^ r * (W - G s')) f h) *
                torus2DiscPairCdf L hm ⟨hc0, hc1⟩ k (h b0 - h a0) =
            (∑ h : π.parts → FiniteTorus 2 L,
              ∑ f : π.parts → FiniteTorus 2 L, (G s' ^ r * (W - G s')) f h) * pk := by
        rcases hnot_both with ⟨hb1, hb2⟩ | ⟨ha1, ha2⟩
        · have hinv : ∀ h y,
              (∑ f : π.parts → FiniteTorus 2 L,
                (G s' ^ r * (W - G s')) f (Function.update h b0 y)) =
                ∑ f : π.parts → FiniteTorus 2 L, (G s' ^ r * (W - G s')) f h := by
            intro h y
            dsimp only [G]; rw [hs'_pair]
            exact torus2Disc_singlePair_merge_indep L hm π a' b' hab' r b0 hb1 hb2 h y
          exact torus2Disc_unif_pair_indep L _ a0 b0 hab0 hinv (torus2DiscPairCdf L hm ⟨hc0, hc1⟩ k)
        · have hrew : ∑ h : π.parts → FiniteTorus 2 L,
              (∑ f : π.parts → FiniteTorus 2 L, (G s' ^ r * (W - G s')) f h) *
                torus2DiscPairCdf L hm ⟨hc0, hc1⟩ k (h b0 - h a0) =
              ∑ h : π.parts → FiniteTorus 2 L,
                (∑ f : π.parts → FiniteTorus 2 L, (G s' ^ r * (W - G s')) f h) *
                  torus2DiscPairCdf L hm ⟨hc0, hc1⟩ k (h a0 - h b0) := by
            refine Finset.sum_congr rfl fun h _ => ?_
            rw [← torus2DiscPairCdf_neg L hm ⟨hc0, hc1⟩ k (h b0 - h a0), neg_sub]
          rw [hrew]
          have hinv : ∀ h y,
              (∑ f : π.parts → FiniteTorus 2 L,
                (G s' ^ r * (W - G s')) f (Function.update h a0 y)) =
                ∑ f : π.parts → FiniteTorus 2 L, (G s' ^ r * (W - G s')) f h := by
            intro h y
            dsimp only [G]; rw [hs'_pair]
            exact torus2Disc_singlePair_merge_indep L hm π a' b' hab' r a0 ha1 ha2 h y
          exact torus2Disc_unif_pair_indep L _ b0 a0 hab0.symm hinv
            (torus2DiscPairCdf L hm ⟨hc0, hc1⟩ k)
      simp_rw [hindep, ← Finset.sum_mul, ← mul_assoc]
      rw [sq]
      congr 1
      have hpk' :
          wπ * ∑ r ∈ Finset.range k, ∑ h : π.parts → FiniteTorus 2 L,
              ∑ f : π.parts → FiniteTorus 2 L, (G s' ^ r * (W - G s')) f h = pk := by
        have hswap1 :
            ∑ r ∈ Finset.range k, ∑ h : π.parts → FiniteTorus 2 L,
                ∑ f : π.parts → FiniteTorus 2 L, (G s' ^ r * (W - G s')) f h =
              ∑ f : π.parts → FiniteTorus 2 L, ∑ r ∈ Finset.range k,
                ∑ u : π.parts → FiniteTorus 2 L, ∑ h : π.parts → FiniteTorus 2 L,
                  (G s' ^ r) f u * (W - G s') u h := by
          conv_lhs =>
            arg 2; ext r
            rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun r _ => ?_
          simp_rw [Matrix.mul_apply]
          rw [Finset.sum_comm]
        rw [hswap1]
        have hinner' (f : π.parts → FiniteTorus 2 L) :
            ∑ r ∈ Finset.range k, ∑ u : π.parts → FiniteTorus 2 L, ∑ h : π.parts → FiniteTorus 2 L,
                (G s' ^ r) f u * (W - G s') u h =
              torus2DiscPairCdf L hm ⟨hc0, hc1⟩ k (f b' - f a') := by
          dsimp only [G]; rw [hs'_pair]
          exact torus2Disc_singlePair_sum_merge_eq L hm ⟨hc0, hc1⟩ π a' b' hab' k f
        simp_rw [hinner']
        have hconst := torus2Disc_unif_pair_indep L (fun _ : π.parts → FiniteTorus 2 L => wπ)
          a' b' hab' (fun _ _ => rfl) (torus2DiscPairCdf L hm ⟨hc0, hc1⟩ k)
        have hsum_wπ : ∑ _f : π.parts → FiniteTorus 2 L, wπ = 1 := by
          have hL2 : (0 : ℝ) < (L : ℝ) ^ 2 := by
            have : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L); positivity
          have hcardT : Fintype.card (FiniteTorus 2 L) = L ^ 2 := by simp [FiniteTorus, ZMod.card]
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_coe, hcardT,
            nsmul_eq_mul]
          dsimp only [wπ]; push_cast; rw [← mul_pow, mul_inv_cancel₀ hL2.ne', one_pow]
        rw [Finset.mul_sum, hconst, hsum_wπ, one_mul]
        rfl
      exact hpk'
    rw [Finset.sum_congr rfl heach, Finset.sum_const, nsmul_eq_mul]
    have hcard_le : ((π.parts.powersetCard 2).erase s0).card ≤ π.parts.card.choose 2 :=
      (Finset.card_erase_le).trans (by rw [Finset.card_powersetCard])
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) (sq_nonneg pk)
  exact hTerm1_le

private theorem torus2Disc_single_merger_term2_le (L : ℕ) [NeZero L] {m c : ℝ}
    (hm : m ∈ Set.Icc (0 : ℝ) 1) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hc_small : ((Fintype.card α).choose 2 : ℝ) * c ≤ 1)
    {π : Finpartition (univ : Finset α)} {s0 : Finset (Finset α)}
    (hs0 : s0 ∈ π.parts.powersetCard 2) (a0 b0 : π.parts)
    (hab0 : a0 ≠ b0) (hs0_eq : s0 = {a0.1, b0.1}) (k : ℕ)
    (hpk_eq : torus2DiscPairUnifCdf L hm ⟨hc0, hc1⟩ k =
      (((L : ℝ) ^ 2)⁻¹ ^ π.parts.card) * ∑ f : π.parts → FiniteTorus 2 L,
        ∑ j ∈ Finset.range k, ∑ u : π.parts → FiniteTorus 2 L, ∑ h : π.parts → FiniteTorus 2 L,
          (torus2DiscSinglePairOp L hm c π s0 ^ j) f u *
            (torus2DiscFiberWalk L m hm (ι := π.parts) - torus2DiscSinglePairOp L hm c π s0) u h) :
    let P := (torus2DiscPairwiseChain α L hm hc0 hc_small).P
    let σ := mergeBlocks π s0
    let F := torus2DiscFiberOp L hm c π
    let wπ : ℝ := ((L : ℝ) ^ 2)⁻¹ ^ π.parts.card
    let pk := torus2DiscPairUnifCdf L hm ⟨hc0, hc1⟩ k
    wπ * ∑ f : π.parts → FiniteTorus 2 L, ∑ j ∈ Finset.range k,
        ∑ u : π.parts → FiniteTorus 2 L, ∑ v : σ.parts → FiniteTorus 2 L,
          (F ^ j) f u * P ⟨π, u⟩ ⟨σ, v⟩ *
            (1 - ∑ g : σ.parts → FiniteTorus 2 L, (torus2DiscFiberOp L hm c σ ^ (k - 1 - j)) v g) ≤
      ((π.parts.card.choose 2 : ℕ) : ℝ) * pk ^ 2 := by
  intro P σ F wπ pk
  let W := torus2DiscFiberWalk L m hm (ι := π.parts)
  let G (s : Finset (Finset α)) := torus2DiscSinglePairOp L hm c π s
  have hwπ_nn : 0 ≤ wπ := by positivity
  let Term2 : ℝ :=
    wπ * ∑ f : π.parts → FiniteTorus 2 L, ∑ j ∈ Finset.range k,
      ∑ u : π.parts → FiniteTorus 2 L, ∑ v : σ.parts → FiniteTorus 2 L,
        (F ^ j) f u * P ⟨π, u⟩ ⟨σ, v⟩ *
          (1 - ∑ g : σ.parts → FiniteTorus 2 L, (torus2DiscFiberOp L hm c σ ^ (k - 1 - j)) v g)
  change Term2 ≤ ((π.parts.card.choose 2 : ℕ) : ℝ) * pk ^ 2
  have hTerm2_le : Term2 ≤ ((π.parts.card.choose 2 : ℕ) : ℝ) * pk ^ 2 := by
    dsimp only [Term2]
    have hF_nn := torus2DiscFiberOp_nonneg L hm hc0 hc_small π
    have hstep1 :
        wπ * ∑ f : π.parts → FiniteTorus 2 L, ∑ j ∈ Finset.range k,
          ∑ u : π.parts → FiniteTorus 2 L, ∑ v : σ.parts → FiniteTorus 2 L,
            (F ^ j) f u * P ⟨π, u⟩ ⟨σ, v⟩ *
              (1 - ∑ g : σ.parts → FiniteTorus 2 L,
                (torus2DiscFiberOp L hm c σ ^ (k - 1 - j)) v g) ≤
        wπ * ∑ j ∈ Finset.range k, ∑ v : σ.parts → FiniteTorus 2 L,
          (∑ f : π.parts → FiniteTorus 2 L, ∑ u : π.parts → FiniteTorus 2 L,
            (G s0 ^ j) f u * P ⟨π, u⟩ ⟨σ, v⟩) *
            ((1 / 2 : ℝ) * ∑ a : σ.parts, ∑ b ∈ (Finset.univ : Finset σ.parts).erase a,
              torus2DiscPairCdf L hm ⟨hc0, hc1⟩ k (v b - v a)) := by
      refine mul_le_mul_of_nonneg_left ?_ hwπ_nn
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun j _ => ?_
      have hswap_v :
          ∑ f : π.parts → FiniteTorus 2 L, ∑ u : π.parts → FiniteTorus 2 L,
            ∑ v : σ.parts → FiniteTorus 2 L,
              (F ^ j) f u * P ⟨π, u⟩ ⟨σ, v⟩ *
                (1 - ∑ g : σ.parts → FiniteTorus 2 L,
                  (torus2DiscFiberOp L hm c σ ^ (k - 1 - j)) v g) =
          ∑ v : σ.parts → FiniteTorus 2 L,
            (∑ f : π.parts → FiniteTorus 2 L, ∑ u : π.parts → FiniteTorus 2 L,
              (F ^ j) f u * P ⟨π, u⟩ ⟨σ, v⟩) *
              (1 - ∑ g : σ.parts → FiniteTorus 2 L,
                (torus2DiscFiberOp L hm c σ ^ (k - 1 - j)) v g) := by
        conv_lhs =>
          arg 2; ext f
          rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun f _ => by rw [Finset.sum_mul]
      rw [hswap_v]
      refine Finset.sum_le_sum fun v _ => ?_
      have hcoef_le :
          ∑ f : π.parts → FiniteTorus 2 L, ∑ u : π.parts → FiniteTorus 2 L,
              (F ^ j) f u * P ⟨π, u⟩ ⟨σ, v⟩ ≤
            ∑ f : π.parts → FiniteTorus 2 L, ∑ u : π.parts → FiniteTorus 2 L,
              (G s0 ^ j) f u * P ⟨π, u⟩ ⟨σ, v⟩ :=
        Finset.sum_le_sum fun f _ => Finset.sum_le_sum fun u _ =>
          mul_le_mul_of_nonneg_right
            (matrix_pow_le_pow hF_nn (torus2DiscFiberOp_le_singlePairOp L hm hc0 π hs0) j f u)
            ((torus2DiscPairwiseChain α L hm hc0 hc_small).nonneg _ _)
      have hcoef_nn : 0 ≤ ∑ f : π.parts → FiniteTorus 2 L, ∑ u : π.parts → FiniteTorus 2 L,
          (G s0 ^ j) f u * P ⟨π, u⟩ ⟨σ, v⟩ :=
        Finset.sum_nonneg fun f _ => Finset.sum_nonneg fun u _ =>
          mul_nonneg ((matrix_pow_nonneg_of_nonneg hF_nn j f u).trans
            (matrix_pow_le_pow hF_nn (torus2DiscFiberOp_le_singlePairOp L hm hc0 π hs0) j f u))
            ((torus2DiscPairwiseChain α L hm hc0 hc_small).nonneg _ _)
      have hexit_nn : 0 ≤ 1 - ∑ g : σ.parts → FiniteTorus 2 L,
          (torus2DiscFiberOp L hm c σ ^ (k - 1 - j)) v g :=
        sub_nonneg.2 (torus2Disc_fiberOp_row_sum_le_one L hm hc0 hc_small σ (k - 1 - j) v)
      have hexit_le : 1 - ∑ g : σ.parts → FiniteTorus 2 L,
          (torus2DiscFiberOp L hm c σ ^ (k - 1 - j)) v g ≤
          (1 / 2 : ℝ) * ∑ a : σ.parts, ∑ b ∈ (Finset.univ : Finset σ.parts).erase a,
            torus2DiscPairCdf L hm ⟨hc0, hc1⟩ k (v b - v a) := by
        refine (torus2Disc_exit_from_det_le L hm hc0 hc1 hc_small (k - 1 - j) σ v).trans ?_
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ =>
          Finset.sum_le_sum fun b _ =>
            torus2DiscPairCdf_mono L hm ⟨hc0, hc1⟩ (v b - v a) (by omega)) (by norm_num)
      exact mul_le_mul hcoef_le hexit_le hexit_nn hcoef_nn
    refine hstep1.trans ?_
    have hindep_j (j : ℕ) :
        ∑ v : σ.parts → FiniteTorus 2 L,
          (∑ f : π.parts → FiniteTorus 2 L, ∑ u : π.parts → FiniteTorus 2 L,
            (G s0 ^ j) f u * P ⟨π, u⟩ ⟨σ, v⟩) *
            ((1 / 2 : ℝ) * ∑ a : σ.parts, ∑ b ∈ (Finset.univ : Finset σ.parts).erase a,
              torus2DiscPairCdf L hm ⟨hc0, hc1⟩ k (v b - v a)) =
        ((σ.parts.card.choose 2 : ℕ) : ℝ) * pk *
          ∑ v : σ.parts → FiniteTorus 2 L, ∑ f : π.parts → FiniteTorus 2 L,
            ∑ u : π.parts → FiniteTorus 2 L, (G s0 ^ j) f u * P ⟨π, u⟩ ⟨σ, v⟩ := by
      let ν (v : σ.parts → FiniteTorus 2 L) : ℝ :=
        ∑ f : π.parts → FiniteTorus 2 L, ∑ u : π.parts → FiniteTorus 2 L,
          (G s0 ^ j) f u * P ⟨π, u⟩ ⟨σ, v⟩
      have hν_indep (d : σ.parts) (hd : d.1 ≠ s0.sup id) (v : σ.parts → FiniteTorus 2 L)
          (y : FiniteTorus 2 L) : ν (Function.update v d y) = ν v := by
        have h0 := torus2Disc_postMerge_walk_indep L hm hc0 hc_small hs0 a0 b0 hab0 hs0_eq j 0 d hd
          v y
        dsimp only at h0
        have hrew0 (g' : σ.parts → FiniteTorus 2 L) :
            ∑ f : π.parts → FiniteTorus 2 L, ∑ u : π.parts → FiniteTorus 2 L,
              ∑ w : σ.parts → FiniteTorus 2 L,
                (G s0 ^ j) f u * P ⟨π, u⟩ ⟨σ, w⟩ *
                  (torus2DiscFiberWalk L m hm (ι := σ.parts) ^ 0) w g' = ν g' := by
          dsimp only [ν]
          refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun u _ => ?_
          rw [pow_zero, Finset.sum_eq_single g']
          · rw [Matrix.one_apply, ite_eq_left rfl, mul_one]
          · intro w _ hne; rw [Matrix.one_apply, ite_eq_right hne, mul_zero]
          · intro hnot; exact (hnot (Finset.mem_univ _)).elim
        rwa [hrew0, hrew0] at h0
      have hpair (a b : σ.parts) (hab : a ≠ b) :
          ∑ v : σ.parts → FiniteTorus 2 L, ν v * torus2DiscPairCdf L hm ⟨hc0, hc1⟩ k (v b - v a) =
            (∑ v : σ.parts → FiniteTorus 2 L, ν v) * pk := by
        by_cases hb : b.1 ≠ s0.sup id
        · exact torus2Disc_unif_pair_indep L ν a b hab (hν_indep b hb)
            (torus2DiscPairCdf L hm ⟨hc0, hc1⟩ k)
        · push Not at hb
          have ha : a.1 ≠ s0.sup id := fun ha' => hab (Subtype.ext (ha'.trans hb.symm))
          have hrew : ∑ v : σ.parts → FiniteTorus 2 L,
              ν v * torus2DiscPairCdf L hm ⟨hc0, hc1⟩ k (v b - v a) =
              ∑ v : σ.parts → FiniteTorus 2 L,
                ν v * torus2DiscPairCdf L hm ⟨hc0, hc1⟩ k (v a - v b) := by
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [← torus2DiscPairCdf_neg L hm ⟨hc0, hc1⟩ k (v b - v a), neg_sub]
          rw [hrew]
          exact torus2Disc_unif_pair_indep L ν b a hab.symm (hν_indep a ha)
            (torus2DiscPairCdf L hm ⟨hc0, hc1⟩ k)
      have hpull :
          ∑ v : σ.parts → FiniteTorus 2 L,
            ν v * ((1 / 2 : ℝ) * ∑ a : σ.parts, ∑ b ∈ (Finset.univ : Finset σ.parts).erase a,
              torus2DiscPairCdf L hm ⟨hc0, hc1⟩ k (v b - v a)) =
          (1 / 2 : ℝ) * ∑ a : σ.parts, ∑ b ∈ (Finset.univ : Finset σ.parts).erase a,
            ∑ v : σ.parts → FiniteTorus 2 L,
              ν v * torus2DiscPairCdf L hm ⟨hc0, hc1⟩ k (v b - v a) := by
        have hstep (v : σ.parts → FiniteTorus 2 L) :
            ν v * ((1 / 2 : ℝ) * ∑ a : σ.parts, ∑ b ∈ (Finset.univ : Finset σ.parts).erase a,
              torus2DiscPairCdf L hm ⟨hc0, hc1⟩ k (v b - v a)) =
            (1 / 2 : ℝ) * ∑ a : σ.parts, ∑ b ∈ (Finset.univ : Finset σ.parts).erase a,
              ν v * torus2DiscPairCdf L hm ⟨hc0, hc1⟩ k (v b - v a) := by
          rw [← mul_assoc, mul_comm (ν v), mul_assoc, Finset.mul_sum]
          congr 1; refine Finset.sum_congr rfl fun a _ => by rw [Finset.mul_sum]
        rw [Finset.sum_congr rfl fun v _ => hstep v, ← Finset.mul_sum]
        refine congrArg ((1 / 2 : ℝ) * ·) ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
      rw [hpull]
      have hinner_ab :
          ∑ a : σ.parts, ∑ b ∈ (Finset.univ : Finset σ.parts).erase a,
            ∑ v : σ.parts → FiniteTorus 2 L,
              ν v * torus2DiscPairCdf L hm ⟨hc0, hc1⟩ k (v b - v a) =
          ∑ a : σ.parts, ∑ _b ∈ (Finset.univ : Finset σ.parts).erase a,
            (∑ v : σ.parts → FiniteTorus 2 L, ν v) * pk :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b hb =>
          hpair a b (Finset.ne_of_mem_erase hb).symm
      rw [hinner_ab]
      have hcount_ab :
          ∑ a : σ.parts, ∑ _b ∈ (Finset.univ : Finset σ.parts).erase a,
              ((∑ v : σ.parts → FiniteTorus 2 L, ν v) * pk) =
            (2 * (σ.parts.card.choose 2 : ℕ) : ℝ) *
              ((∑ v : σ.parts → FiniteTorus 2 L, ν v) * pk) := by
        have h1 (a : σ.parts) :
            ∑ _b ∈ (Finset.univ : Finset σ.parts).erase a,
              ((∑ v : σ.parts → FiniteTorus 2 L, ν v) * pk) =
            ((σ.parts.card - 1 : ℕ) : ℝ) * ((∑ v : σ.parts → FiniteTorus 2 L, ν v) * pk) := by
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ,
            Fintype.card_coe, nsmul_eq_mul]
        rw [Finset.sum_congr rfl fun a _ => h1 a, Finset.sum_const, Finset.card_univ,
          Fintype.card_coe, nsmul_eq_mul, ← mul_assoc]
        have hch : σ.parts.card * (σ.parts.card - 1) = 2 * σ.parts.card.choose 2 := by
          have := Nat.choose_two_right σ.parts.card
          have hdvd : 2 ∣ σ.parts.card * (σ.parts.card - 1) :=
            Nat.even_mul_pred_self σ.parts.card |>.two_dvd
          omega
        have hch_r : (σ.parts.card : ℝ) * ((σ.parts.card - 1 : ℕ) : ℝ) =
            (2 * (σ.parts.card.choose 2 : ℕ) : ℝ) := by exact_mod_cast hch
        rw [hch_r]
      rw [hcount_ab]
      ring
    rw [Finset.sum_congr rfl fun j _ => hindep_j j, ← Finset.mul_sum]
    have hsum_j :
        wπ * ∑ j ∈ Finset.range k, ∑ v : σ.parts → FiniteTorus 2 L,
          ∑ f : π.parts → FiniteTorus 2 L, ∑ u : π.parts → FiniteTorus 2 L,
            (G s0 ^ j) f u * P ⟨π, u⟩ ⟨σ, v⟩ = pk := by
      dsimp only [pk]
      rw [hpk_eq]
      refine congrArg (wπ * ·) ?_
      have hswap_j :
          ∑ j ∈ Finset.range k, ∑ v : σ.parts → FiniteTorus 2 L,
            ∑ f : π.parts → FiniteTorus 2 L, ∑ u : π.parts → FiniteTorus 2 L,
              (G s0 ^ j) f u * P ⟨π, u⟩ ⟨σ, v⟩ =
          ∑ f : π.parts → FiniteTorus 2 L, ∑ j ∈ Finset.range k,
            ∑ u : π.parts → FiniteTorus 2 L, ∑ v : σ.parts → FiniteTorus 2 L,
              (G s0 ^ j) f u * P ⟨π, u⟩ ⟨σ, v⟩ := by
        conv_lhs =>
          arg 2; ext j
          rw [Finset.sum_comm]
          arg 2; ext f
          rw [Finset.sum_comm]
        rw [Finset.sum_comm]
      rw [hswap_j]
      refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun u _ => ?_
      rw [← Finset.mul_sum, ← Finset.mul_sum,
        torus2DiscPairwiseChain_P_merge_sum L hm hc0 hc_small hs0 u]
    have hre_mul :
        wπ * (((σ.parts.card.choose 2 : ℕ) : ℝ) * pk *
          ∑ j ∈ Finset.range k, ∑ v : σ.parts → FiniteTorus 2 L,
            ∑ f : π.parts → FiniteTorus 2 L, ∑ u : π.parts → FiniteTorus 2 L,
              (G s0 ^ j) f u * P ⟨π, u⟩ ⟨σ, v⟩) =
        ((σ.parts.card.choose 2 : ℕ) : ℝ) * pk *
          (wπ * ∑ j ∈ Finset.range k, ∑ v : σ.parts → FiniteTorus 2 L,
            ∑ f : π.parts → FiniteTorus 2 L, ∑ u : π.parts → FiniteTorus 2 L,
              (G s0 ^ j) f u * P ⟨π, u⟩ ⟨σ, v⟩) := by ring
    rw [hre_mul, hsum_j, mul_assoc, ← sq]
    have hcard_le : σ.parts.card.choose 2 ≤ π.parts.card.choose 2 :=
      Nat.choose_le_choose 2 (finpartition_card_parts_le_of_le (le_mergeBlocks π s0))
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) (sq_nonneg pk)
  exact hTerm2_le

theorem torus2Disc_single_merger_lower (L : ℕ) [NeZero L] {m c : ℝ}
    (hm : m ∈ Set.Icc (0 : ℝ) 1) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hc_small : ((Fintype.card α).choose 2 : ℝ) * c ≤ 1)
    {π : Finpartition (univ : Finset α)} {s0 : Finset (Finset α)}
    (hs0 : s0 ∈ π.parts.powersetCard 2) (a0 b0 : π.parts)
    (hab0 : a0 ≠ b0) (hs0_eq : s0 = {a0.1, b0.1}) (k : ℕ) :
    let P := (torus2DiscPairwiseChain α L hm hc0 hc_small).P
    let σ := mergeBlocks π s0
    let pk := torus2DiscPairUnifCdf L hm ⟨hc0, hc1⟩ k
    pk - 2 * ((π.parts.card.choose 2 : ℕ) : ℝ) * pk ^ 2 ≤
      (((L : ℝ) ^ 2)⁻¹ ^ π.parts.card) *
        ∑ f : π.parts → FiniteTorus 2 L, ∑ g : σ.parts → FiniteTorus 2 L,
          (P ^ k) ⟨π, f⟩ ⟨σ, g⟩ := by
  intro P σ pk
  let W := torus2DiscFiberWalk L m hm (ι := π.parts)
  let F := torus2DiscFiberOp L hm c π
  let G (s : Finset (Finset α)) := torus2DiscSinglePairOp L hm c π s
  let wπ : ℝ := ((L : ℝ) ^ 2)⁻¹ ^ π.parts.card
  have hwπ_nn : 0 ≤ wπ := by positivity
  have hpk_eq :
      pk = wπ * ∑ f : π.parts → FiniteTorus 2 L,
        ∑ j ∈ Finset.range k, ∑ u : π.parts → FiniteTorus 2 L, ∑ h : π.parts → FiniteTorus 2 L,
          (G s0 ^ j) f u * (W - G s0) u h := by
    have hinner (f : π.parts → FiniteTorus 2 L) :
        ∑ j ∈ Finset.range k, ∑ u : π.parts → FiniteTorus 2 L, ∑ h : π.parts → FiniteTorus 2 L,
            (G s0 ^ j) f u * (W - G s0) u h =
          torus2DiscPairCdf L hm ⟨hc0, hc1⟩ k (f b0 - f a0) := by
      dsimp only [G]; rw [hs0_eq]
      exact torus2Disc_singlePair_sum_merge_eq L hm ⟨hc0, hc1⟩ π a0 b0 hab0 k f
    simp_rw [hinner]
    have hconst := torus2Disc_unif_pair_indep L (fun _ : π.parts → FiniteTorus 2 L => wπ)
      a0 b0 hab0 (fun _ _ => rfl) (torus2DiscPairCdf L hm ⟨hc0, hc1⟩ k)
    have hsum_wπ : ∑ _f : π.parts → FiniteTorus 2 L, wπ = 1 := by
      have hL2 : (0 : ℝ) < (L : ℝ) ^ 2 := by
        have : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L); positivity
      have hcardT : Fintype.card (FiniteTorus 2 L) = L ^ 2 := by simp [FiniteTorus, ZMod.card]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_coe, hcardT,
        nsmul_eq_mul]
      dsimp only [wπ]
      push_cast
      rw [← mul_pow, mul_inv_cancel₀ hL2.ne', one_pow]
    rw [Finset.mul_sum, hconst, hsum_wπ, one_mul]
    rfl
  have hactual_eq :
      wπ * ∑ f : π.parts → FiniteTorus 2 L, ∑ g : σ.parts → FiniteTorus 2 L,
          (P ^ k) ⟨π, f⟩ ⟨σ, g⟩ =
        wπ * ∑ f : π.parts → FiniteTorus 2 L,
          ∑ j ∈ Finset.range k, ∑ u : π.parts → FiniteTorus 2 L, ∑ v : σ.parts → FiniteTorus 2 L,
            (F ^ j) f u * P ⟨π, u⟩ ⟨σ, v⟩ *
              (∑ g : σ.parts → FiniteTorus 2 L,
                (torus2DiscFiberOp L hm c σ ^ (k - 1 - j)) v g) := by
    congr 1
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Finset.sum_congr rfl fun g _ =>
        torus2DiscPairwiseChain_pow_merge L hm hc0 hc_small hs0 k f g,
      Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.mul_sum]
  let Term1 : ℝ :=
    wπ * ∑ f : π.parts → FiniteTorus 2 L, ∑ j ∈ Finset.range k,
      ∑ u : π.parts → FiniteTorus 2 L, ∑ h : π.parts → FiniteTorus 2 L,
        ((G s0 ^ j - F ^ j) f u) * (W - G s0) u h
  let Term2 : ℝ :=
    wπ * ∑ f : π.parts → FiniteTorus 2 L, ∑ j ∈ Finset.range k,
      ∑ u : π.parts → FiniteTorus 2 L, ∑ v : σ.parts → FiniteTorus 2 L,
        (F ^ j) f u * P ⟨π, u⟩ ⟨σ, v⟩ *
          (1 - ∑ g : σ.parts → FiniteTorus 2 L, (torus2DiscFiberOp L hm c σ ^ (k - 1 - j)) v g)
  have hdecomp : pk - wπ * ∑ f : π.parts → FiniteTorus 2 L, ∑ g : σ.parts → FiniteTorus 2 L,
      (P ^ k) ⟨π, f⟩ ⟨σ, g⟩ = Term1 + Term2 := by
    rw [hpk_eq, hactual_eq]
    dsimp only [Term1, Term2]
    rw [← mul_add, ← mul_sub]
    refine congrArg (wπ * ·) ?_
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    have hPsum : ∑ v : σ.parts → FiniteTorus 2 L, (F ^ j) f u * P ⟨π, u⟩ ⟨σ, v⟩ =
        ∑ h : π.parts → FiniteTorus 2 L, (F ^ j) f u * (W - G s0) u h := by
      rw [← Finset.mul_sum, ← Finset.mul_sum,
        torus2DiscPairwiseChain_P_merge_sum L hm hc0 hc_small hs0 u]
    have hT2_eq :
        ∑ v : σ.parts → FiniteTorus 2 L, (F ^ j) f u * P ⟨π, u⟩ ⟨σ, v⟩ *
            (1 - ∑ g : σ.parts → FiniteTorus 2 L, (torus2DiscFiberOp L hm c σ ^ (k - 1 - j)) v g) =
          (∑ h : π.parts → FiniteTorus 2 L, (F ^ j) f u * (W - G s0) u h) -
            ∑ v : σ.parts → FiniteTorus 2 L, (F ^ j) f u * P ⟨π, u⟩ ⟨σ, v⟩ *
              (∑ g : σ.parts → FiniteTorus 2 L,
                (torus2DiscFiberOp L hm c σ ^ (k - 1 - j)) v g) := by
      rw [← hPsum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun v _ => by ring
    have hT1_eq :
        ∑ h : π.parts → FiniteTorus 2 L, (G s0 ^ j - F ^ j) f u * (W - G s0) u h =
          (∑ h : π.parts → FiniteTorus 2 L, (G s0 ^ j) f u * (W - G s0) u h) -
            ∑ h : π.parts → FiniteTorus 2 L, (F ^ j) f u * (W - G s0) u h := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun h _ => by simp only [Matrix.sub_apply]; ring
    rw [hT1_eq, hT2_eq]
    ring
  have hTerm1_le : Term1 ≤ ((π.parts.card.choose 2 : ℕ) : ℝ) * pk ^ 2 :=
    torus2Disc_single_merger_term1_le L hm hc0 hc1 hc_small hs0 a0 b0 hab0 hs0_eq k
  have hTerm2_le : Term2 ≤ ((π.parts.card.choose 2 : ℕ) : ℝ) * pk ^ 2 :=
    torus2Disc_single_merger_term2_le L hm hc0 hc1 hc_small hs0 a0 b0 hab0 hs0_eq k hpk_eq
  linarith

end DiscreteMacroStep

end


section

open Finset Filter Topology MeasureTheory Rhone.MarkovChain
open Rhone.Coalescent.SteppingStoneIBD Rhone.Coalescent.Torus2DFourierGreen
open scoped ENNReal

section DiscreteLimitL1

variable {α : Type*} [Fintype α] [DecidableEq α]

private theorem disc_mem_merges_of_le_of_card_succ {π σ : Finpartition (univ : Finset α)}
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

private theorem disc_kingman_entry_taylor_le (δ : ℝ) (hδ : 0 ≤ δ)
    (π σ : Finpartition (univ : Finset α)) :
    |(partitionChain α).semigroup δ π σ -
        ((if π = σ then (1 : ℝ) else 0) + δ * (partitionChain α).Q π σ)| ≤
      ((∑ τ : Finpartition (univ : Finset α), |((partitionChain α).Q ^ 2) π τ|) / 2) * δ ^ 2 := by
  let K := partitionChain α
  let M : ℝ := ∑ τ : Finpartition (univ : Finset α), |(K.Q ^ 2) π τ|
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
      change NormedSpace.exp (u • K.Q) * K.Q = K.Q * NormedSpace.exp (u • K.Q)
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
      HasDerivAt.fun_sum fun τ _ => by
        have h := K.hasDerivAt_semigroup u τ σ
        have hcomm : K.semigroup u * K.Q = K.Q * K.semigroup u := by
          change NormedSpace.exp (u • K.Q) * K.Q = K.Q * NormedSpace.exp (u • K.Q)
          exact (Commute.exp_left (Commute.smul_left (Commute.refl K.Q) u)).eq
        rw [hcomm] at h
        exact h.const_mul (K.Q π τ)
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

/-- Source: berestycki2009, sec. 5.4, Thm. 5.8, pp. 143–144. -/
noncomputable def torus2DiscFiberPartProb (L : ℕ) [NeZero L] {m c : ℝ}
    (hm : m ∈ Set.Icc (0 : ℝ) 1) (hc0 : 0 ≤ c)
    (hc_small : ((Fintype.card α).choose 2 : ℝ) * c ≤ 1)
    (π σ : Finpartition (univ : Finset α)) (k : ℕ) : ℝ :=
  (((L : ℝ) ^ 2)⁻¹ ^ π.parts.card) *
    ∑ f : π.parts → FiniteTorus 2 L, ∑ g : σ.parts → FiniteTorus 2 L,
      ((torus2DiscPairwiseChain α L hm hc0 hc_small).P ^ k) ⟨π, f⟩ ⟨σ, g⟩

theorem torus2DiscFiberPartProb_nonneg (L : ℕ) [NeZero L] {m c : ℝ}
    (hm : m ∈ Set.Icc (0 : ℝ) 1) (hc0 : 0 ≤ c)
    (hc_small : ((Fintype.card α).choose 2 : ℝ) * c ≤ 1)
    (π σ : Finpartition (univ : Finset α)) (k : ℕ) :
    0 ≤ torus2DiscFiberPartProb L hm hc0 hc_small π σ k :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun f _ => Finset.sum_nonneg fun g _ =>
    finChain_pow_nonneg (torus2DiscPairwiseChain α L hm hc0 hc_small) k ⟨π, f⟩ ⟨σ, g⟩)

theorem torus2DiscFiberPartProb_sum (L : ℕ) [NeZero L] {m c : ℝ}
    (hm : m ∈ Set.Icc (0 : ℝ) 1) (hc0 : 0 ≤ c)
    (hc_small : ((Fintype.card α).choose 2 : ℝ) * c ≤ 1)
    (π : Finpartition (univ : Finset α)) (k : ℕ) :
    ∑ σ : Finpartition (univ : Finset α),
      torus2DiscFiberPartProb L hm hc0 hc_small π σ k = 1 := by
  unfold torus2DiscFiberPartProb
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hrow (f : π.parts → FiniteTorus 2 L) :
      ∑ σ : Finpartition (univ : Finset α), ∑ g : σ.parts → FiniteTorus 2 L,
          ((torus2DiscPairwiseChain α L hm hc0 hc_small).P ^ k) ⟨π, f⟩ ⟨σ, g⟩ = 1 := by
    rw [← Fintype.sum_sigma]
    exact finChain_pow_row_sum (torus2DiscPairwiseChain α L hm hc0 hc_small) k ⟨π, f⟩
  simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_coe]
  have hLpos : (0 : ℝ) < (L : ℝ) ^ 2 := by
    have : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L); positivity
  simp only [ZMod.card, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow]
  rw [mul_comm, ← mul_pow, mul_inv_cancel₀ hLpos.ne', one_pow]

theorem torus2DiscFiberPartProb_eq_zero_of_not_le (L : ℕ) [NeZero L] {m c : ℝ}
    (hm : m ∈ Set.Icc (0 : ℝ) 1) (hc0 : 0 ≤ c)
    (hc_small : ((Fintype.card α).choose 2 : ℝ) * c ≤ 1)
    {π σ : Finpartition (univ : Finset α)} (hnot : ¬ π ≤ σ) (k : ℕ) :
    torus2DiscFiberPartProb L hm hc0 hc_small π σ k = 0 := by
  unfold torus2DiscFiberPartProb
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun f _ => Finset.sum_eq_zero fun g _ => ?_)
  by_contra hne
  exact hnot (torus2DiscPairwiseChain_pow_mono L hm hc0 hc_small k ⟨π, f⟩ ⟨σ, g⟩ hne)

theorem torus2DiscFiberPartProb_eq_uniform_sum (L : ℕ) [NeZero L] {m c : ℝ}
    (hm : m ∈ Set.Icc (0 : ℝ) 1) (hc0 : 0 ≤ c)
    (hc_small : ((Fintype.card α).choose 2 : ℝ) * c ≤ 1)
    (π σ : Finpartition (univ : Finset α)) (k : ℕ) :
    torus2DiscFiberPartProb L hm hc0 hc_small π σ k =
      ∑ x : SpatialConfig α L, fiberUnif L π x *
        ∑ g : σ.parts → FiniteTorus 2 L,
          ((torus2DiscPairwiseChain α L hm hc0 hc_small).P ^ k) x ⟨σ, g⟩ := by
  rw [Fintype.sum_sigma, Finset.sum_eq_single π]
  · unfold torus2DiscFiberPartProb
    dsimp only [fiberUnif]
    conv_rhs => rw [Finset.sum_congr rfl fun f _ => by rw [ite_eq_left rfl], ← Finset.mul_sum]
  · intro τ _ hτ
    refine Finset.sum_eq_zero fun f _ => by rw [fiberUnif, ite_eq_right hτ, zero_mul]
  · intro hnot; exact (hnot (Finset.mem_univ _)).elim

theorem torus2Disc_total_exit_le (L : ℕ) [NeZero L] {m c : ℝ}
    (hm : m ∈ Set.Icc (0 : ℝ) 1) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hc_small : ((Fintype.card α).choose 2 : ℝ) * c ≤ 1)
    (π : Finpartition (univ : Finset α)) (k : ℕ) :
    1 - torus2DiscFiberPartProb L hm hc0 hc_small π π k ≤
      ((π.parts.card.choose 2 : ℕ) : ℝ) * torus2DiscPairUnifCdf L hm ⟨hc0, hc1⟩ k := by
  let wπ : ℝ := ((L : ℝ) ^ 2)⁻¹ ^ π.parts.card
  have hwπ_nn : 0 ≤ wπ := by positivity
  have hsum_wπ : ∑ _f : π.parts → FiniteTorus 2 L, wπ = 1 := by
    have hL2 : (0 : ℝ) < (L : ℝ) ^ 2 := by
      have : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L); positivity
    have hcardT : Fintype.card (FiniteTorus 2 L) = L ^ 2 := by simp [FiniteTorus, ZMod.card]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_coe, hcardT,
      nsmul_eq_mul]
    dsimp only [wπ]; push_cast; rw [← mul_pow, mul_inv_cancel₀ hL2.ne', one_pow]
  have h1 : 1 - torus2DiscFiberPartProb L hm hc0 hc_small π π k =
      ∑ f : π.parts → FiniteTorus 2 L,
        wπ * (1 - ∑ g : π.parts → FiniteTorus 2 L, (torus2DiscFiberOp L hm c π ^ k) f g) := by
    unfold torus2DiscFiberPartProb
    simp_rw [torus2DiscPairwiseChain_pow_same_part L hm hc0 hc_small k π, mul_sub, mul_one,
      Finset.sum_sub_distrib, hsum_wπ, ← Finset.mul_sum]
    rfl
  rw [h1]
  have hle : ∑ f : π.parts → FiniteTorus 2 L,
        wπ * (1 - ∑ g : π.parts → FiniteTorus 2 L, (torus2DiscFiberOp L hm c π ^ k) f g) ≤
      ∑ f : π.parts → FiniteTorus 2 L,
        wπ * ((1 / 2 : ℝ) * ∑ a : π.parts, ∑ b ∈ (Finset.univ : Finset π.parts).erase a,
          torus2DiscPairCdf L hm ⟨hc0, hc1⟩ k (f b - f a)) :=
    Finset.sum_le_sum fun f _ => mul_le_mul_of_nonneg_left
      (torus2Disc_exit_from_det_le L hm hc0 hc1 hc_small k π f) hwπ_nn
  refine hle.trans (le_of_eq ?_)
  have hpull (f : π.parts → FiniteTorus 2 L) :
      wπ * ((1 / 2 : ℝ) * ∑ a : π.parts, ∑ b ∈ (Finset.univ : Finset π.parts).erase a,
        torus2DiscPairCdf L hm ⟨hc0, hc1⟩ k (f b - f a)) =
      (1 / 2 : ℝ) * ∑ a : π.parts, ∑ b ∈ (Finset.univ : Finset π.parts).erase a,
        wπ * torus2DiscPairCdf L hm ⟨hc0, hc1⟩ k (f b - f a) := by
    rw [← mul_assoc, mul_comm wπ, mul_assoc, Finset.mul_sum]
    refine congrArg ((1 / 2 : ℝ) * ·) (Finset.sum_congr rfl fun a _ => by rw [Finset.mul_sum])
  rw [Finset.sum_congr rfl fun f _ => hpull f, ← Finset.mul_sum, Finset.sum_comm]
  have hswap : ∑ a : π.parts, ∑ f : π.parts → FiniteTorus 2 L,
      ∑ b ∈ (Finset.univ : Finset π.parts).erase a,
        wπ * torus2DiscPairCdf L hm ⟨hc0, hc1⟩ k (f b - f a) =
      ∑ a : π.parts, ∑ b ∈ (Finset.univ : Finset π.parts).erase a,
        ∑ f : π.parts → FiniteTorus 2 L, wπ * torus2DiscPairCdf L hm ⟨hc0, hc1⟩ k (f b - f a) :=
    Finset.sum_congr rfl fun a _ => Finset.sum_comm
  rw [hswap]
  have hpair (a : π.parts) (b : π.parts) (hb : b ∈ (Finset.univ : Finset π.parts).erase a) :
      ∑ f : π.parts → FiniteTorus 2 L, wπ * torus2DiscPairCdf L hm ⟨hc0, hc1⟩ k (f b - f a) =
        torus2DiscPairUnifCdf L hm ⟨hc0, hc1⟩ k := by
    have hab : a ≠ b := (Finset.ne_of_mem_erase hb).symm
    have h0 := torus2Disc_unif_pair_indep L (fun _ : π.parts → FiniteTorus 2 L => wπ) a b hab
      (fun _ _ => rfl) (torus2DiscPairCdf L hm ⟨hc0, hc1⟩ k)
    rw [h0, hsum_wπ, one_mul]
    rfl
  rw [Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b hb => hpair a b hb]
  have h1c (a : π.parts) :
      ∑ _b ∈ (Finset.univ : Finset π.parts).erase a, torus2DiscPairUnifCdf L hm ⟨hc0, hc1⟩ k =
        ((π.parts.card - 1 : ℕ) : ℝ) * torus2DiscPairUnifCdf L hm ⟨hc0, hc1⟩ k := by
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ,
      Fintype.card_coe, nsmul_eq_mul]
  rw [Finset.sum_congr rfl fun a _ => h1c a, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
    nsmul_eq_mul, ← mul_assoc]
  have hch : π.parts.card * (π.parts.card - 1) = 2 * π.parts.card.choose 2 := by
    have := Nat.choose_two_right π.parts.card
    have hdvd : 2 ∣ π.parts.card * (π.parts.card - 1) :=
      Nat.even_mul_pred_self π.parts.card |>.two_dvd
    omega
  have hch_r : (π.parts.card : ℝ) * ((π.parts.card - 1 : ℕ) : ℝ) =
      (2 * (π.parts.card.choose 2 : ℕ) : ℝ) := by exact_mod_cast hch
  rw [mul_assoc, ← mul_assoc (π.parts.card : ℝ), hch_r]
  ring

theorem torus2Disc_single_merger_bounds (L : ℕ) [NeZero L] {m c : ℝ}
    (hm : m ∈ Set.Icc (0 : ℝ) 1) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hc_small : ((Fintype.card α).choose 2 : ℝ) * c ≤ 1)
    (π : Finpartition (univ : Finset α)) {σ : Finpartition (univ : Finset α)}
    (hσ : σ ∈ merges π) (k : ℕ) :
    let pk := torus2DiscPairUnifCdf L hm ⟨hc0, hc1⟩ k
    pk - 2 * ((π.parts.card.choose 2 : ℕ) : ℝ) * pk ^ 2 ≤
        torus2DiscFiberPartProb L hm hc0 hc_small π σ k ∧
      torus2DiscFiberPartProb L hm hc0 hc_small π σ k ≤ pk := by
  intro pk
  rcases Finset.mem_image.1 hσ with ⟨s0, hs0, rfl⟩
  have hs0' := Finset.mem_powersetCard.1 hs0
  obtain ⟨A, B, hAB, hs0_eq⟩ := Finset.card_eq_two.1 hs0'.2
  have hA : A ∈ π.parts := hs0'.1 (by rw [hs0_eq]; simp)
  have hB : B ∈ π.parts := hs0'.1 (by rw [hs0_eq]; simp)
  let a0 : π.parts := ⟨A, hA⟩
  let b0 : π.parts := ⟨B, hB⟩
  have hab0 : a0 ≠ b0 := fun heq => hAB (congrArg Subtype.val heq)
  subst hs0_eq
  refine ⟨?_, ?_⟩
  · exact torus2Disc_single_merger_lower L hm hc0 hc1 hc_small hs0 a0 b0 hab0 rfl k
  · unfold torus2DiscFiberPartProb
    let wπ : ℝ := ((L : ℝ) ^ 2)⁻¹ ^ π.parts.card
    have hwπ_nn : 0 ≤ wπ := by positivity
    have hsum_wπ : ∑ _f : π.parts → FiniteTorus 2 L, wπ = 1 := by
      have hL2 : (0 : ℝ) < (L : ℝ) ^ 2 := by
        have : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L); positivity
      have hcardT : Fintype.card (FiniteTorus 2 L) = L ^ 2 := by simp [FiniteTorus, ZMod.card]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_coe, hcardT,
        nsmul_eq_mul]
      dsimp only [wπ]; push_cast; rw [← mul_pow, mul_inv_cancel₀ hL2.ne', one_pow]
    calc
      wπ * ∑ f : π.parts → FiniteTorus 2 L,
          ∑ g : (mergeBlocks π {a0.1, b0.1}).parts → FiniteTorus 2 L,
            ((torus2DiscPairwiseChain α L hm hc0 hc_small).P ^ k) ⟨π, f⟩
              ⟨mergeBlocks π {a0.1, b0.1}, g⟩
          ≤ wπ * ∑ f : π.parts → FiniteTorus 2 L,
              torus2DiscPairCdf L hm ⟨hc0, hc1⟩ k (f b0 - f a0) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun f _ =>
          torus2Disc_single_merger_upper L hm hc0 hc1 hc_small hs0 a0 b0 hab0 rfl k f) hwπ_nn
      _ = pk := by
        have hconst := torus2Disc_unif_pair_indep L (fun _ : π.parts → FiniteTorus 2 L => wπ)
          a0 b0 hab0 (fun _ _ => rfl) (torus2DiscPairCdf L hm ⟨hc0, hc1⟩ k)
        rw [Finset.mul_sum, hconst, hsum_wπ, one_mul]
        rfl

theorem torus2Disc_multi_merger_le (L : ℕ) [NeZero L] {m c : ℝ}
    (hm : m ∈ Set.Icc (0 : ℝ) 1) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hc_small : ((Fintype.card α).choose 2 : ℝ) * c ≤ 1)
    (π : Finpartition (univ : Finset α)) (k : ℕ) :
    let pk := torus2DiscPairUnifCdf L hm ⟨hc0, hc1⟩ k
    ∑ σ : Finpartition (univ : Finset α) with σ.parts.card + 2 ≤ π.parts.card,
        torus2DiscFiberPartProb L hm hc0 hc_small π σ k ≤
      2 * ((π.parts.card.choose 2 : ℕ) : ℝ) ^ 2 * pk ^ 2 := by
  intro pk
  let S2 : Finset (Finpartition (univ : Finset α)) :=
    Finset.univ.filter fun σ => σ.parts.card + 2 ≤ π.parts.card
  have hdisj : Disjoint (merges π) S2 := by
    rw [Finset.disjoint_left]
    intro σ h1 h2
    have hc1' := card_parts_of_mem_merges h1
    have hc2' := (Finset.mem_filter.1 h2).2
    omega
  have hnot_mem : π ∉ merges π ∪ S2 := by
    rw [Finset.mem_union]
    rintro (h1 | h2)
    · have := card_parts_of_mem_merges h1; omega
    · have := (Finset.mem_filter.1 h2).2; omega
  have hsub : insert π (merges π ∪ S2) ⊆ Finset.univ := Finset.subset_univ _
  have hsum_le : torus2DiscFiberPartProb L hm hc0 hc_small π π k +
      (∑ σ ∈ merges π, torus2DiscFiberPartProb L hm hc0 hc_small π σ k +
        ∑ σ ∈ S2, torus2DiscFiberPartProb L hm hc0 hc_small π σ k) ≤ 1 := by
    rw [← Finset.sum_union hdisj,
      ← Finset.sum_insert (f := fun σ => torus2DiscFiberPartProb L hm hc0 hc_small π σ k) hnot_mem,
      ← torus2DiscFiberPartProb_sum L hm hc0 hc_small π k]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun σ _ _ => torus2DiscFiberPartProb_nonneg L hm hc0 hc_small π σ k)
  have hmerges_lo :
      ((π.parts.card.choose 2 : ℕ) : ℝ) * (pk - 2 * ((π.parts.card.choose 2 : ℕ) : ℝ) * pk ^ 2) ≤
        ∑ σ ∈ merges π, torus2DiscFiberPartProb L hm hc0 hc_small π σ k := by
    calc
      ((π.parts.card.choose 2 : ℕ) : ℝ) * (pk - 2 * ((π.parts.card.choose 2 : ℕ) : ℝ) * pk ^ 2)
          = ∑ _σ ∈ merges π, (pk - 2 * ((π.parts.card.choose 2 : ℕ) : ℝ) * pk ^ 2) := by
        rw [Finset.sum_const, card_merges, nsmul_eq_mul]
      _ ≤ ∑ σ ∈ merges π, torus2DiscFiberPartProb L hm hc0 hc_small π σ k :=
        Finset.sum_le_sum fun σ hσ =>
          (torus2Disc_single_merger_bounds L hm hc0 hc1 hc_small π hσ k).1
  have hexit := torus2Disc_total_exit_le L hm hc0 hc1 hc_small π k
  have halg : ((π.parts.card.choose 2 : ℕ) : ℝ) * pk -
      ((π.parts.card.choose 2 : ℕ) : ℝ) * (pk - 2 * ((π.parts.card.choose 2 : ℕ) : ℝ) * pk ^ 2) =
      2 * ((π.parts.card.choose 2 : ℕ) : ℝ) ^ 2 * pk ^ 2 := by ring
  linarith

/-- Source: berestycki2009, sec. 5.4, Thm. 5.8, pp. 143–144. -/
theorem torus2Disc_point_mixing_le (L : ℕ) [NeZero L] {m c ε : ℝ}
    (hm : m ∈ Set.Icc (0 : ℝ) 1) (hc0 : 0 ≤ c)
    (hc_small : ((Fintype.card α).choose 2 : ℝ) * c ≤ 1) (s : ℕ)
    (hmix : ∀ z : FiniteTorus 2 L,
      ∑ w : FiniteTorus 2 L,
        |((torusMigration two_pos_pw m hm (L := L)).P ^ s) z w - ((L : ℝ) ^ 2)⁻¹| ≤ ε)
    (x : SpatialConfig α L) :
    let P := (torus2DiscPairwiseChain α L hm hc0 hc_small).P
    ∑ y : SpatialConfig α L, |(P ^ s) x y - fiberUnif L x.1 y| ≤
      2 * (1 - ∑ g : x.1.parts → FiniteTorus 2 L, (P ^ s) x ⟨x.1, g⟩) +
        (x.1.parts.card : ℝ) * ε := by
  intro P
  let W := (torusMigration two_pos_pw m hm (L := L)).P ^ s
  rcases x with ⟨π, f⟩
  rw [Fintype.sum_sigma]
  have hsplit := Finset.add_sum_erase Finset.univ
    (fun σ : Finpartition (univ : Finset α) =>
      ∑ g : σ.parts → FiniteTorus 2 L, |(P ^ s) ⟨π, f⟩ ⟨σ, g⟩ - fiberUnif L π ⟨σ, g⟩|)
    (Finset.mem_univ π)
  rw [← hsplit]
  have hoff : ∑ σ ∈ Finset.univ.erase π, ∑ g : σ.parts → FiniteTorus 2 L,
        |(P ^ s) ⟨π, f⟩ ⟨σ, g⟩ - fiberUnif L π ⟨σ, g⟩| =
      1 - ∑ g : π.parts → FiniteTorus 2 L, (P ^ s) ⟨π, f⟩ ⟨π, g⟩ := by
    have hterm (σ : Finpartition (univ : Finset α)) (hσ : σ ∈ Finset.univ.erase π) :
        ∑ g : σ.parts → FiniteTorus 2 L, |(P ^ s) ⟨π, f⟩ ⟨σ, g⟩ - fiberUnif L π ⟨σ, g⟩| =
          ∑ g : σ.parts → FiniteTorus 2 L, (P ^ s) ⟨π, f⟩ ⟨σ, g⟩ := by
      have hne : σ ≠ π := (Finset.mem_erase.1 hσ).1
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [fiberUnif, ite_eq_right hne, sub_zero,
        abs_of_nonneg (finChain_pow_nonneg (torus2DiscPairwiseChain α L hm hc0 hc_small) s _ _)]
    rw [Finset.sum_congr rfl hterm]
    have htot := finChain_pow_row_sum (torus2DiscPairwiseChain α L hm hc0 hc_small) s ⟨π, f⟩
    rw [Fintype.sum_sigma, ← Finset.add_sum_erase Finset.univ
      (fun σ : Finpartition (univ : Finset α) =>
        ∑ g : σ.parts → FiniteTorus 2 L, (P ^ s) ⟨π, f⟩ ⟨σ, g⟩) (Finset.mem_univ π)] at htot
    linarith
  have hon : ∑ g : π.parts → FiniteTorus 2 L,
        |(P ^ s) ⟨π, f⟩ ⟨π, g⟩ - fiberUnif L π ⟨π, g⟩| ≤
      (1 - ∑ g : π.parts → FiniteTorus 2 L, (P ^ s) ⟨π, f⟩ ⟨π, g⟩) +
        (π.parts.card : ℝ) * ε := by
    have hprod_sum : ∑ g : π.parts → FiniteTorus 2 L, ∏ i : π.parts, W (f i) (g i) = 1 := by
      rw [← Fintype.prod_sum (f := fun (i : π.parts) (z : FiniteTorus 2 L) => W (f i) z)]
      exact Finset.prod_eq_one fun i _ =>
        finChain_pow_row_sum (torusMigration two_pos_pw m hm (L := L)) s (f i)
    have hle_prod (g : π.parts → FiniteTorus 2 L) :
        (P ^ s) ⟨π, f⟩ ⟨π, g⟩ ≤ ∏ i : π.parts, W (f i) (g i) := by
      rw [torus2DiscPairwiseChain_pow_same_part L hm hc0 hc_small s π f g,
        ← torus2DiscFiberWalk_pow L hm s f g]
      have hF_le : ∀ u v, torus2DiscFiberOp L hm c π u v ≤ torus2DiscFiberWalk L m hm u v := by
        intro u v; unfold torus2DiscFiberOp
        have hnn : 0 ≤ c * ((colocPairs L ⟨π, v⟩).card : ℝ) := by positivity
        have hW := torus2DiscFiberWalk_nonneg L hm u v
        nlinarith
      exact matrix_pow_le_pow (torus2DiscFiberOp_nonneg L hm hc0 hc_small π) hF_le s f g
    have htri (g : π.parts → FiniteTorus 2 L) :
        |(P ^ s) ⟨π, f⟩ ⟨π, g⟩ - fiberUnif L π ⟨π, g⟩| ≤
          (∏ i : π.parts, W (f i) (g i) - (P ^ s) ⟨π, f⟩ ⟨π, g⟩) +
            |∏ i : π.parts, W (f i) (g i) - ∏ _i : π.parts, ((L : ℝ) ^ 2)⁻¹| := by
      have hunif : fiberUnif L π ⟨π, g⟩ = ∏ _i : π.parts, ((L : ℝ) ^ 2)⁻¹ := by
        rw [fiberUnif, ite_eq_left rfl, Finset.prod_const, Finset.card_univ, Fintype.card_coe]
      rw [hunif]
      have h1 : (P ^ s) ⟨π, f⟩ ⟨π, g⟩ - ∏ _i : π.parts, ((L : ℝ) ^ 2)⁻¹ =
          -(∏ i : π.parts, W (f i) (g i) - (P ^ s) ⟨π, f⟩ ⟨π, g⟩) +
            (∏ i : π.parts, W (f i) (g i) - ∏ _i : π.parts, ((L : ℝ) ^ 2)⁻¹) := by ring
      rw [h1]
      refine (abs_add_le _ _).trans ?_
      rw [abs_neg, abs_of_nonneg (sub_nonneg.2 (hle_prod g))]
    have hLpos : (0 : ℝ) < (L : ℝ) ^ 2 := by
      have : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L); positivity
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
        (fun i z => finChain_pow_nonneg (torusMigration two_pos_pw m hm (L := L)) s (f i) z)
        (fun _ _ => by positivity)
        (fun i => finChain_pow_row_sum (torusMigration two_pos_pw m hm (L := L)) s (f i))
        (fun _ => hunif_sum)
      refine h1.trans ?_
      calc
        ∑ i : π.parts, ∑ z : FiniteTorus 2 L, |W (f i) z - ((L : ℝ) ^ 2)⁻¹|
            ≤ ∑ _i : π.parts, ε := Finset.sum_le_sum fun i _ => hmix (f i)
        _ = (π.parts.card : ℝ) * ε := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
    calc
      ∑ g : π.parts → FiniteTorus 2 L, |(P ^ s) ⟨π, f⟩ ⟨π, g⟩ - fiberUnif L π ⟨π, g⟩|
          ≤ ∑ g : π.parts → FiniteTorus 2 L,
              ((∏ i : π.parts, W (f i) (g i) - (P ^ s) ⟨π, f⟩ ⟨π, g⟩) +
                |∏ i : π.parts, W (f i) (g i) - ∏ _i : π.parts, ((L : ℝ) ^ 2)⁻¹|) :=
        Finset.sum_le_sum fun g _ => htri g
      _ = (1 - ∑ g : π.parts → FiniteTorus 2 L, (P ^ s) ⟨π, f⟩ ⟨π, g⟩) +
            ∑ g : π.parts → FiniteTorus 2 L,
              |∏ i : π.parts, W (f i) (g i) - ∏ _i : π.parts, ((L : ℝ) ^ 2)⁻¹| := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hprod_sum]
      _ ≤ (1 - ∑ g : π.parts → FiniteTorus 2 L, (P ^ s) ⟨π, f⟩ ⟨π, g⟩) +
            (π.parts.card : ℝ) * ε := add_le_add le_rfl hprod_err
  linarith

/-- Source: berestycki2009, sec. 5.4, Thm. 5.8, pp. 143–144. -/
theorem torus2Disc_macroStep_l1_le (L : ℕ) [NeZero L] {m c δ ε : ℝ}
    (hm : m ∈ Set.Icc (0 : ℝ) 1) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hc_small : ((Fintype.card α).choose 2 : ℝ) * c ≤ 1)
    (k1 s : ℕ) (hδ : 0 ≤ δ)
    (hmix : ∀ z : FiniteTorus 2 L,
      ∑ w : FiniteTorus 2 L,
        |((torusMigration two_pos_pw m hm (L := L)).P ^ s) z w - ((L : ℝ) ^ 2)⁻¹| ≤ ε)
    (π : Finpartition (univ : Finset α)) :
    let P := (torus2DiscPairwiseChain α L hm hc0 hc_small).P
    let p2 (r : ℕ) : ℝ := torus2DiscPairUnifCdf L hm ⟨hc0, hc1⟩ r
    let K := partitionChain α
    let Ck : ℝ := ∑ _σ : Finpartition (univ : Finset α),
      (∑ τ : Finpartition (univ : Finset α), |(K.Q ^ 2) π τ|) / 2
    let C2 : ℝ := 2 * ((π.parts.card.choose 2 : ℕ) : ℝ)
    let C3 : ℝ := 2 * ((π.parts.card.choose 2 : ℕ) : ℝ) ^ 2
    ∑ y : SpatialConfig α L,
        |∑ x : SpatialConfig α L, fiberUnif L π x * (P ^ (k1 + s)) x y -
          ∑ σ : Finpartition (univ : Finset α), K.semigroup δ π σ * fiberUnif L σ y| ≤
      2 * (((π.parts.card).choose 2 : ℝ) * (p2 (k1 + s) - p2 k1) +
        ((π.parts.card).choose 2 : ℝ) * C2 * (p2 k1) ^ 2 +
        (π.parts.card : ℝ) * C3 * (p2 (k1 + s)) ^ 2) +
      (Fintype.card α : ℝ) * ε +
      2 * (((π.parts.card).choose 2 : ℝ) * (|p2 k1 - δ| + C2 * (p2 k1) ^ 2) +
        C3 * (p2 k1) ^ 2 + Ck * δ ^ 2) := by
  intro P p2 K Ck C2 C3
  let fp (σ : Finpartition (univ : Finset α)) (r : ℕ) : ℝ :=
    torus2DiscFiberPartProb L hm hc0 hc_small π σ r
  let μ : SpatialConfig α L → ℝ := fun x =>
    ∑ x0 : SpatialConfig α L, fiberUnif L π x0 * (P ^ k1) x0 x
  let μUnif : SpatialConfig α L → ℝ := fun y =>
    ∑ σ : Finpartition (univ : Finset α), fp σ k1 * fiberUnif L σ y
  let tgt : SpatialConfig α L → ℝ := fun y =>
    ∑ σ : Finpartition (univ : Finset α), K.semigroup δ π σ * fiberUnif L σ y
  have hμ_nn (x : SpatialConfig α L) : 0 ≤ μ x :=
    Finset.sum_nonneg fun x0 _ => mul_nonneg (fiberUnif_nonneg L π x0)
      (finChain_pow_nonneg (torus2DiscPairwiseChain α L hm hc0 hc_small) k1 x0 x)
  have hμ_ev (y : SpatialConfig α L) :
      ∑ x : SpatialConfig α L, fiberUnif L π x * (P ^ (k1 + s)) x y =
        ∑ x : SpatialConfig α L, μ x * (P ^ s) x y := by
    simp_rw [pow_add, Matrix.mul_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    dsimp only [μ]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x0 _ => by ring
  have hμUnif_eq (y : SpatialConfig α L) :
      μUnif y = ∑ x : SpatialConfig α L, μ x * fiberUnif L x.1 y := by
    rcases y with ⟨τ, g⟩
    dsimp only [μUnif]
    rw [Finset.sum_eq_single τ]
    · rw [Fintype.sum_sigma, Finset.sum_eq_single τ]
      · rw [fiberUnif, ite_eq_left rfl,
          Finset.sum_congr rfl fun f _ => by rw [fiberUnif, ite_eq_left rfl]]
        dsimp only
        rw [← Finset.sum_mul]
        congr 1
        dsimp only [μ, fp]
        rw [Finset.sum_comm, torus2DiscFiberPartProb_eq_uniform_sum L hm hc0 hc_small π τ k1]
        refine Finset.sum_congr rfl fun x0 _ => Finset.mul_sum _ _ _
      · intro σ _ hσ
        refine Finset.sum_eq_zero fun f _ => by rw [fiberUnif, ite_eq_right hσ.symm, mul_zero]
      · intro h; exact (h (Finset.mem_univ τ)).elim
    · intro σ _ hσ
      rw [fiberUnif, ite_eq_right hσ.symm, mul_zero]
    · intro h; exact (h (Finset.mem_univ τ)).elim
  have htri_tot :
      ∑ y : SpatialConfig α L, |∑ x : SpatialConfig α L, μ x * (P ^ s) x y - tgt y| ≤
        ∑ y : SpatialConfig α L, |∑ x : SpatialConfig α L, μ x * (P ^ s) x y - μUnif y| +
          ∑ y : SpatialConfig α L, |μUnif y - tgt y| := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun y _ => abs_sub_le _ _ _
  have hmix_part :
      ∑ y : SpatialConfig α L, |∑ x : SpatialConfig α L, μ x * (P ^ s) x y - μUnif y| ≤
        2 * (∑ x : SpatialConfig α L, μ x *
          (1 - ∑ g : x.1.parts → FiniteTorus 2 L, (P ^ s) x ⟨x.1, g⟩)) +
        (Fintype.card α : ℝ) * ε := by
    have hμ_sum : ∑ x : SpatialConfig α L, μ x = 1 := by
      dsimp only [μ]
      rw [Finset.sum_comm]
      have hrow (x0 : SpatialConfig α L) :
          ∑ x : SpatialConfig α L, fiberUnif L π x0 * (P ^ k1) x0 x = fiberUnif L π x0 := by
        rw [← Finset.mul_sum,
          finChain_pow_row_sum (torus2DiscPairwiseChain α L hm hc0 hc_small) k1 x0, mul_one]
      simp_rw [hrow]
      exact fiberUnif_sum L π
    have hle_y (y : SpatialConfig α L) :
        |∑ x : SpatialConfig α L, μ x * (P ^ s) x y - μUnif y| ≤
          ∑ x : SpatialConfig α L, μ x * |(P ^ s) x y - fiberUnif L x.1 y| := by
      rw [hμUnif_eq y, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← mul_sub, abs_mul, abs_of_nonneg (hμ_nn x)]
    calc
      ∑ y : SpatialConfig α L, |∑ x : SpatialConfig α L, μ x * (P ^ s) x y - μUnif y|
          ≤ ∑ y : SpatialConfig α L, ∑ x : SpatialConfig α L,
              μ x * |(P ^ s) x y - fiberUnif L x.1 y| :=
        Finset.sum_le_sum fun y _ => hle_y y
      _ = ∑ x : SpatialConfig α L, μ x * ∑ y : SpatialConfig α L,
            |(P ^ s) x y - fiberUnif L x.1 y| := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ x : SpatialConfig α L, μ x *
            (2 * (1 - ∑ g : x.1.parts → FiniteTorus 2 L, (P ^ s) x ⟨x.1, g⟩) +
              (Fintype.card α : ℝ) * ε) := by
        refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (hμ_nn x)
        refine (torus2Disc_point_mixing_le L hm hc0 hc_small s hmix x).trans ?_
        have hε_nn : 0 ≤ ε :=
          (Finset.sum_nonneg fun _ _ => abs_nonneg _).trans (hmix 0)
        have hcard_le : (x.1.parts.card : ℝ) ≤ (Fintype.card α : ℝ) := by
          exact_mod_cast (by simpa using x.1.card_parts_le_card)
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hcard_le hε_nn)
      _ = 2 * (∑ x : SpatialConfig α L, μ x *
            (1 - ∑ g : x.1.parts → FiniteTorus 2 L, (P ^ s) x ⟨x.1, g⟩)) +
          (Fintype.card α : ℝ) * ε := by
        have hre (x : SpatialConfig α L) :
            μ x * (2 * (1 - ∑ g : x.1.parts → FiniteTorus 2 L, (P ^ s) x ⟨x.1, g⟩) +
                (Fintype.card α : ℝ) * ε) =
              2 * (μ x * (1 - ∑ g : x.1.parts → FiniteTorus 2 L, (P ^ s) x ⟨x.1, g⟩)) +
                μ x * ((Fintype.card α : ℝ) * ε) := by ring
        simp_rw [hre, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hμ_sum, one_mul]
  have hexit_bound :
      ∑ x : SpatialConfig α L, μ x *
          (1 - ∑ g : x.1.parts → FiniteTorus 2 L, (P ^ s) x ⟨x.1, g⟩) ≤
        ((π.parts.card).choose 2 : ℝ) * (p2 (k1 + s) - p2 k1) +
          ((π.parts.card).choose 2 : ℝ) * C2 * (p2 k1) ^ 2 +
          (π.parts.card : ℝ) * C3 * (p2 (k1 + s)) ^ 2 := by
    have hstep_x (x : SpatialConfig α L) :
        1 - ∑ g : x.1.parts → FiniteTorus 2 L, (P ^ s) x ⟨x.1, g⟩ ≤
          ∑ y : SpatialConfig α L, ((x.1.parts.card : ℝ) - (y.1.parts.card : ℝ)) * (P ^ s) x y := by
      have htot := finChain_pow_row_sum (torus2DiscPairwiseChain α L hm hc0 hc_small) s x
      rw [Fintype.sum_sigma] at htot ⊢
      have hsplit := Finset.add_sum_erase Finset.univ
        (fun σ : Finpartition (univ : Finset α) =>
          ∑ g : σ.parts → FiniteTorus 2 L, (P ^ s) x ⟨σ, g⟩) (Finset.mem_univ x.1)
      have hlhs : 1 - ∑ g : x.1.parts → FiniteTorus 2 L, (P ^ s) x ⟨x.1, g⟩ =
          ∑ σ ∈ Finset.univ.erase x.1, ∑ g : σ.parts → FiniteTorus 2 L, (P ^ s) x ⟨σ, g⟩ := by
        linarith
      rw [hlhs]
      have hsplit2 := Finset.add_sum_erase Finset.univ
        (fun σ : Finpartition (univ : Finset α) =>
          ∑ g : σ.parts → FiniteTorus 2 L,
            ((x.1.parts.card : ℝ) - (σ.parts.card : ℝ)) * (P ^ s) x ⟨σ, g⟩) (Finset.mem_univ x.1)
      rw [← hsplit2]
      have hzero : ∑ g : x.1.parts → FiniteTorus 2 L,
          ((x.1.parts.card : ℝ) - (x.1.parts.card : ℝ)) * (P ^ s) x ⟨x.1, g⟩ = 0 := by simp
      rw [hzero, zero_add]
      refine Finset.sum_le_sum fun σ hσ => Finset.sum_le_sum fun g _ => ?_
      by_cases hle : x.1 ≤ σ
      · have hlt : x.1 < σ := lt_of_le_of_ne hle (Finset.mem_erase.1 hσ).1.symm
        have hcard_lt : σ.parts.card < x.1.parts.card := finpartition_card_parts_lt_of_lt hlt
        have hge1 : (1 : ℝ) ≤ (x.1.parts.card : ℝ) - (σ.parts.card : ℝ) := by
          have : (σ.parts.card : ℝ) + 1 ≤ (x.1.parts.card : ℝ) := by exact_mod_cast hcard_lt
          linarith
        exact le_mul_of_one_le_left
          (finChain_pow_nonneg (torus2DiscPairwiseChain α L hm hc0 hc_small) s x ⟨σ, g⟩) hge1
      · have h0 : (P ^ s) x ⟨σ, g⟩ = 0 := by
          by_contra hne
          exact hle (torus2DiscPairwiseChain_pow_mono L hm hc0 hc_small s x ⟨σ, g⟩ hne)
        rw [h0, mul_zero]
    have hdrop :
        ∑ x : SpatialConfig α L, μ x *
            ∑ y : SpatialConfig α L, ((x.1.parts.card : ℝ) - (y.1.parts.card : ℝ)) * (P ^ s) x y =
          (∑ σ : Finpartition (univ : Finset α),
              ((π.parts.card : ℝ) - (σ.parts.card : ℝ)) * fp σ (k1 + s)) -
          (∑ σ : Finpartition (univ : Finset α),
              ((π.parts.card : ℝ) - (σ.parts.card : ℝ)) * fp σ k1) := by
      have h1 : ∑ x : SpatialConfig α L, μ x *
            ∑ y : SpatialConfig α L, ((x.1.parts.card : ℝ) - (y.1.parts.card : ℝ)) * (P ^ s) x y =
          (∑ x : SpatialConfig α L, μ x * (x.1.parts.card : ℝ)) -
          (∑ y : SpatialConfig α L,
            (∑ x : SpatialConfig α L, μ x * (P ^ s) x y) * (y.1.parts.card : ℝ)) := by
        have hsub (x : SpatialConfig α L) :
            μ x * ∑ y : SpatialConfig α L,
                ((x.1.parts.card : ℝ) - (y.1.parts.card : ℝ)) * (P ^ s) x y =
              μ x * (x.1.parts.card : ℝ) -
                ∑ y : SpatialConfig α L, μ x * (P ^ s) x y * (y.1.parts.card : ℝ) := by
          have hre (y : SpatialConfig α L) :
              ((x.1.parts.card : ℝ) - (y.1.parts.card : ℝ)) * (P ^ s) x y =
                (x.1.parts.card : ℝ) * (P ^ s) x y - (P ^ s) x y * (y.1.parts.card : ℝ) := by ring
          rw [Finset.sum_congr rfl fun y _ => hre y, Finset.sum_sub_distrib, ← Finset.mul_sum,
            finChain_pow_row_sum (torus2DiscPairwiseChain α L hm hc0 hc_small) s x,
            mul_one, mul_sub, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun y _ => by ring
        simp_rw [hsub, Finset.sum_sub_distrib]
        congr 1
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun y _ => (Finset.sum_mul _ _ _).symm
      rw [h1]
      have hE (r : ℕ) :
          ∑ y : SpatialConfig α L,
              (∑ x0 : SpatialConfig α L, fiberUnif L π x0 * (P ^ r) x0 y) * (y.1.parts.card : ℝ) =
            ∑ σ : Finpartition (univ : Finset α), (σ.parts.card : ℝ) * fp σ r := by
        rw [Fintype.sum_sigma]
        refine Finset.sum_congr rfl fun σ _ => ?_
        dsimp only [fp]
        rw [← Finset.sum_mul, mul_comm]
        congr 1
        rw [Finset.sum_comm, torus2DiscFiberPartProb_eq_uniform_sum L hm hc0 hc_small π σ r]
        exact Finset.sum_congr rfl fun x0 _ => (Finset.mul_sum _ _ _).symm
      have hpart1 : ∑ x : SpatialConfig α L, μ x * (x.1.parts.card : ℝ) =
          ∑ σ : Finpartition (univ : Finset α), (σ.parts.card : ℝ) * fp σ k1 := hE k1
      have hpart2 : ∑ y : SpatialConfig α L,
            (∑ x : SpatialConfig α L, μ x * (P ^ s) x y) * (y.1.parts.card : ℝ) =
          ∑ σ : Finpartition (univ : Finset α), (σ.parts.card : ℝ) * fp σ (k1 + s) := by
        rw [Finset.sum_congr rfl fun y _ => by rw [← hμ_ev y]]
        exact hE (k1 + s)
      rw [hpart1, hpart2]
      have hshift (r : ℕ) :
          ∑ σ : Finpartition (univ : Finset α),
              ((π.parts.card : ℝ) - (σ.parts.card : ℝ)) * fp σ r =
            (π.parts.card : ℝ) -
              ∑ σ : Finpartition (univ : Finset α), (σ.parts.card : ℝ) * fp σ r := by
        dsimp only [fp]
        rw [Finset.sum_congr rfl fun σ _ => sub_mul _ _ _, Finset.sum_sub_distrib,
          ← Finset.mul_sum, torus2DiscFiberPartProb_sum L hm hc0 hc_small π r, mul_one]
      rw [hshift (k1 + s), hshift k1]
      ring
    have hupper_ks :
        ∑ σ : Finpartition (univ : Finset α),
            ((π.parts.card : ℝ) - (σ.parts.card : ℝ)) * fp σ (k1 + s) ≤
          ((π.parts.card).choose 2 : ℝ) * p2 (k1 + s) +
            (π.parts.card : ℝ) * C3 * (p2 (k1 + s)) ^ 2 := by
      have hsplit_all :
          ∑ σ : Finpartition (univ : Finset α),
              ((π.parts.card : ℝ) - (σ.parts.card : ℝ)) * fp σ (k1 + s) ≤
            ∑ σ ∈ merges π, fp σ (k1 + s) +
              (π.parts.card : ℝ) *
                ∑ σ with σ.parts.card + 2 ≤ π.parts.card, fp σ (k1 + s) := by
        rw [Finset.mul_sum]
        have hdisj : Disjoint (merges π)
            (Finset.univ.filter fun σ : Finpartition (univ : Finset α) =>
              σ.parts.card + 2 ≤ π.parts.card) := by
          rw [Finset.disjoint_left]
          intro σ h1 h2
          have hc1' := card_parts_of_mem_merges h1
          have hc2' := (Finset.mem_filter.1 h2).2
          omega
        have hsub_sum :
            ∑ σ ∈ merges π ∪ Finset.univ.filter (fun σ : Finpartition (univ : Finset α) =>
                σ.parts.card + 2 ≤ π.parts.card),
              ((π.parts.card : ℝ) - (σ.parts.card : ℝ)) * fp σ (k1 + s) =
            ∑ σ : Finpartition (univ : Finset α),
              ((π.parts.card : ℝ) - (σ.parts.card : ℝ)) * fp σ (k1 + s) := by
          refine Finset.sum_subset (Finset.subset_univ _) fun σ _ hnot => ?_
          by_cases hle : π ≤ σ
          · by_cases heq : π = σ
            · rw [heq, sub_self, zero_mul]
            · have hlt := finpartition_card_parts_lt_of_lt (lt_of_le_of_ne hle heq)
              by_cases hc' : σ.parts.card + 1 = π.parts.card
              · exact (hnot (Finset.mem_union_left _
                  (disc_mem_merges_of_le_of_card_succ hle hc'))).elim
              · exact (hnot (Finset.mem_union_right _
                  (Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega⟩))).elim
          · dsimp only [fp]
            rw [torus2DiscFiberPartProb_eq_zero_of_not_le L hm hc0 hc_small hle (k1 + s), mul_zero]
        rw [← hsub_sum, Finset.sum_union hdisj]
        refine add_le_add ?_ ?_
        · refine Finset.sum_le_sum fun σ hσ => ?_
          have hc' := card_parts_of_mem_merges hσ
          have h1 : (π.parts.card : ℝ) - (σ.parts.card : ℝ) = 1 := by
            have : (σ.parts.card : ℝ) + 1 = (π.parts.card : ℝ) := by exact_mod_cast hc'
            linarith
          rw [h1, one_mul]
        · refine Finset.sum_le_sum fun σ _ => ?_
          exact mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) σ.parts.card])
            (torus2DiscFiberPartProb_nonneg L hm hc0 hc_small π σ (k1 + s))
      refine hsplit_all.trans ?_
      have hsingle : ∑ σ ∈ merges π, fp σ (k1 + s) ≤
          ((π.parts.card).choose 2 : ℝ) * p2 (k1 + s) := by
        calc
          ∑ σ ∈ merges π, fp σ (k1 + s)
              ≤ ∑ _σ ∈ merges π, p2 (k1 + s) :=
            Finset.sum_le_sum fun σ hσ =>
              (torus2Disc_single_merger_bounds L hm hc0 hc1 hc_small π hσ (k1 + s)).2
          _ = ((π.parts.card).choose 2 : ℝ) * p2 (k1 + s) := by
            rw [Finset.sum_const, card_merges, nsmul_eq_mul]
      have hmulti :
          ∑ σ with σ.parts.card + 2 ≤ π.parts.card, fp σ (k1 + s) ≤ C3 * (p2 (k1 + s)) ^ 2 :=
        torus2Disc_multi_merger_le L hm hc0 hc1 hc_small π (k1 + s)
      calc
        _ ≤ ((π.parts.card).choose 2 : ℝ) * p2 (k1 + s) +
              (π.parts.card : ℝ) * (C3 * (p2 (k1 + s)) ^ 2) :=
          add_le_add hsingle (mul_le_mul_of_nonneg_left hmulti (Nat.cast_nonneg _))
        _ = ((π.parts.card).choose 2 : ℝ) * p2 (k1 + s) +
              (π.parts.card : ℝ) * C3 * (p2 (k1 + s)) ^ 2 := by ring
    have hlower_k1 :
        ((π.parts.card).choose 2 : ℝ) * (p2 k1 - C2 * (p2 k1) ^ 2) ≤
          ∑ σ : Finpartition (univ : Finset α),
            ((π.parts.card : ℝ) - (σ.parts.card : ℝ)) * fp σ k1 := by
      have hsub : ∑ σ ∈ merges π, ((π.parts.card : ℝ) - (σ.parts.card : ℝ)) * fp σ k1 ≤
          ∑ σ : Finpartition (univ : Finset α),
            ((π.parts.card : ℝ) - (σ.parts.card : ℝ)) * fp σ k1 := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun σ _ _ => ?_
        by_cases hle : π ≤ σ
        · have hcard_le : (σ.parts.card : ℝ) ≤ (π.parts.card : ℝ) := by
            exact_mod_cast finpartition_card_parts_le_of_le hle
          exact mul_nonneg (sub_nonneg.2 hcard_le)
            (torus2DiscFiberPartProb_nonneg L hm hc0 hc_small π σ k1)
        · dsimp only [fp]
          rw [torus2DiscFiberPartProb_eq_zero_of_not_le L hm hc0 hc_small hle k1, mul_zero]
      refine le_trans ?_ hsub
      calc
        ((π.parts.card).choose 2 : ℝ) * (p2 k1 - C2 * (p2 k1) ^ 2)
            = ∑ _σ ∈ merges π, (p2 k1 - C2 * (p2 k1) ^ 2) := by
          rw [Finset.sum_const, card_merges, nsmul_eq_mul]
        _ ≤ ∑ σ ∈ merges π, ((π.parts.card : ℝ) - (σ.parts.card : ℝ)) * fp σ k1 := by
          refine Finset.sum_le_sum fun σ hσ => ?_
          have hc' := card_parts_of_mem_merges hσ
          have h1 : (π.parts.card : ℝ) - (σ.parts.card : ℝ) = 1 := by
            have : (σ.parts.card : ℝ) + 1 = (π.parts.card : ℝ) := by exact_mod_cast hc'
            linarith
          rw [h1, one_mul]
          exact (torus2Disc_single_merger_bounds L hm hc0 hc1 hc_small π hσ k1).1
    calc
      ∑ x : SpatialConfig α L, μ x *
          (1 - ∑ g : x.1.parts → FiniteTorus 2 L, (P ^ s) x ⟨x.1, g⟩)
          ≤ ∑ x : SpatialConfig α L, μ x *
              ∑ y : SpatialConfig α L,
                ((x.1.parts.card : ℝ) - (y.1.parts.card : ℝ)) * (P ^ s) x y :=
        Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hstep_x x) (hμ_nn x)
      _ = (∑ σ : Finpartition (univ : Finset α),
              ((π.parts.card : ℝ) - (σ.parts.card : ℝ)) * fp σ (k1 + s)) -
          (∑ σ : Finpartition (univ : Finset α),
              ((π.parts.card : ℝ) - (σ.parts.card : ℝ)) * fp σ k1) := hdrop
      _ ≤ ((π.parts.card).choose 2 : ℝ) * (p2 (k1 + s) - p2 k1) +
            ((π.parts.card).choose 2 : ℝ) * C2 * (p2 k1) ^ 2 +
            (π.parts.card : ℝ) * C3 * (p2 (k1 + s)) ^ 2 := by linarith
  have hpart_diff :
      ∑ y : SpatialConfig α L, |μUnif y - tgt y| ≤
        2 * (((π.parts.card).choose 2 : ℝ) * (|p2 k1 - δ| + C2 * (p2 k1) ^ 2) +
          C3 * (p2 k1) ^ 2 + Ck * δ ^ 2) := by
    have hl1_eq : ∑ y : SpatialConfig α L, |μUnif y - tgt y| =
        ∑ σ : Finpartition (univ : Finset α), |fp σ k1 - K.semigroup δ π σ| := by
      rw [Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun σ _ => ?_
      have hterm (g : σ.parts → FiniteTorus 2 L) :
          |μUnif ⟨σ, g⟩ - tgt ⟨σ, g⟩| =
            (((L : ℝ) ^ 2)⁻¹ ^ σ.parts.card) * |fp σ k1 - K.semigroup δ π σ| := by
        have h1 : μUnif ⟨σ, g⟩ = fp σ k1 * (((L : ℝ) ^ 2)⁻¹ ^ σ.parts.card) := by
          dsimp only [μUnif]
          rw [Finset.sum_eq_single σ]
          · rw [fiberUnif, ite_eq_left rfl]
          · intro τ _ hτ; rw [fiberUnif, ite_eq_right hτ.symm, mul_zero]
          · intro h; exact (h (Finset.mem_univ σ)).elim
        have h2 : tgt ⟨σ, g⟩ = K.semigroup δ π σ * (((L : ℝ) ^ 2)⁻¹ ^ σ.parts.card) := by
          dsimp only [tgt]
          rw [Finset.sum_eq_single σ]
          · rw [fiberUnif, ite_eq_left rfl]
          · intro τ _ hτ; rw [fiberUnif, ite_eq_right hτ.symm, mul_zero]
          · intro h; exact (h (Finset.mem_univ σ)).elim
        have hfac_nn : 0 ≤ (((L : ℝ) ^ 2)⁻¹ ^ σ.parts.card) := by positivity
        rw [h1, h2, ← sub_mul, abs_mul, abs_of_nonneg hfac_nn, mul_comm]
      have hLpos : (0 : ℝ) < (L : ℝ) ^ 2 := by
        have : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L); positivity
      have hcardT : Fintype.card (FiniteTorus 2 L) = L ^ 2 := by simp [FiniteTorus, ZMod.card]
      simp_rw [hterm]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_coe, hcardT,
        nsmul_eq_mul, Nat.cast_pow, Nat.cast_pow, ← mul_assoc, ← mul_pow,
        mul_inv_cancel₀ hLpos.ne', one_pow, one_mul]
    rw [hl1_eq]
    have hdiag_le : |fp π k1 - K.semigroup δ π π| ≤
        ∑ σ ∈ Finset.univ.erase π, |fp σ k1 - K.semigroup δ π σ| := by
      have hsum1 := torus2DiscFiberPartProb_sum L hm hc0 hc_small π k1
      have hsum2 := K.semigroup_row_sum δ π
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ π)] at hsum1 hsum2
      have hdiff : fp π k1 - K.semigroup δ π π =
          -(∑ σ ∈ Finset.univ.erase π, (fp σ k1 - K.semigroup δ π σ)) := by
        rw [Finset.sum_sub_distrib]
        linarith
      rw [hdiff, abs_neg]
      exact Finset.abs_sum_le_sum_abs _ _
    have hsplit := Finset.add_sum_erase Finset.univ
      (fun σ : Finpartition (univ : Finset α) => |fp σ k1 - K.semigroup δ π σ|) (Finset.mem_univ π)
    have hoff_bound :
        ∑ σ ∈ Finset.univ.erase π, |fp σ k1 - K.semigroup δ π σ| ≤
          ((π.parts.card).choose 2 : ℝ) * (|p2 k1 - δ| + C2 * (p2 k1) ^ 2) +
            C3 * (p2 k1) ^ 2 + Ck * δ ^ 2 := by
      have hterm_le (σ : Finpartition (univ : Finset α)) (hσ : σ ∈ Finset.univ.erase π) :
          |fp σ k1 - K.semigroup δ π σ| ≤
            (if σ ∈ merges π then |p2 k1 - δ| + C2 * (p2 k1) ^ 2
             else if σ.parts.card + 2 ≤ π.parts.card then fp σ k1
             else 0) +
            ((∑ τ : Finpartition (univ : Finset α), |(K.Q ^ 2) π τ|) / 2) * δ ^ 2 := by
        have hne : π ≠ σ := (Finset.mem_erase.1 hσ).1.symm
        have htay := disc_kingman_entry_taylor_le δ hδ π σ
        rw [ite_eq_right hne, zero_add] at htay
        have hQval : K.Q π σ = if σ ∈ merges π then 1 else 0 := by
          dsimp only [K]
          rw [partitionChain_Q, partitionQ, ite_eq_right hne.symm, sub_zero]
        rw [hQval] at htay
        by_cases hmem : σ ∈ merges π
        · rw [ite_eq_left hmem, mul_one] at htay
          rw [ite_eq_left hmem]
          have hbd := torus2Disc_single_merger_bounds L hm hc0 hc1 hc_small π hmem k1
          dsimp only at hbd
          have hfp_p2 : |fp σ k1 - p2 k1| ≤ C2 * (p2 k1) ^ 2 := by
            rw [abs_le]
            constructor <;> linarith [hbd.1, hbd.2, mul_nonneg (show 0 ≤ C2 by positivity)
              (sq_nonneg (p2 k1))]
          calc
            |fp σ k1 - K.semigroup δ π σ|
                ≤ |fp σ k1 - δ| + |δ - K.semigroup δ π σ| := abs_sub_le _ _ _
            _ ≤ (|fp σ k1 - p2 k1| + |p2 k1 - δ|) + |K.semigroup δ π σ - δ| := by
              rw [abs_sub_comm δ (K.semigroup δ π σ)]
              exact add_le_add (abs_sub_le _ _ _) le_rfl
            _ ≤ |p2 k1 - δ| + C2 * (p2 k1) ^ 2 +
                  ((∑ τ, |(K.Q ^ 2) π τ|) / 2) * δ ^ 2 := by linarith
        · rw [ite_eq_right hmem, mul_zero, sub_zero] at htay
          rw [ite_eq_right hmem]
          by_cases hc2 : σ.parts.card + 2 ≤ π.parts.card
          · rw [ite_eq_left hc2]
            calc
              |fp σ k1 - K.semigroup δ π σ|
                  ≤ |fp σ k1| + |K.semigroup δ π σ| := abs_sub _ _
              _ = fp σ k1 + |K.semigroup δ π σ| := by
                rw [abs_of_nonneg (torus2DiscFiberPartProb_nonneg L hm hc0 hc_small π σ k1)]
              _ ≤ fp σ k1 + ((∑ τ, |(K.Q ^ 2) π τ|) / 2) * δ ^ 2 := add_le_add le_rfl htay
          · rw [ite_eq_right hc2, zero_add]
            have h0 : fp σ k1 = 0 := by
              by_cases hle : π ≤ σ
              · have hlt := finpartition_card_parts_lt_of_lt (lt_of_le_of_ne hle hne)
                exact (hmem (disc_mem_merges_of_le_of_card_succ hle (by omega))).elim
              · exact torus2DiscFiberPartProb_eq_zero_of_not_le L hm hc0 hc_small hle k1
            rw [h0, zero_sub, abs_neg]
            exact htay
      calc
        ∑ σ ∈ Finset.univ.erase π, |fp σ k1 - K.semigroup δ π σ|
            ≤ ∑ σ ∈ Finset.univ.erase π,
                ((if σ ∈ merges π then |p2 k1 - δ| + C2 * (p2 k1) ^ 2
                  else if σ.parts.card + 2 ≤ π.parts.card then fp σ k1
                  else 0) +
                  ((∑ τ, |(K.Q ^ 2) π τ|) / 2) * δ ^ 2) :=
          Finset.sum_le_sum fun σ hσ => hterm_le σ hσ
        _ ≤ ∑ σ : Finpartition (univ : Finset α),
              (if σ ∈ merges π then |p2 k1 - δ| + C2 * (p2 k1) ^ 2
               else if σ.parts.card + 2 ≤ π.parts.card then fp σ k1 else 0) +
            ∑ _σ : Finpartition (univ : Finset α),
              ((∑ τ, |(K.Q ^ 2) π τ|) / 2) * δ ^ 2 := by
          rw [Finset.sum_add_distrib]
          refine add_le_add ?_ ?_
          · refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun σ _ _ => ?_
            split_ifs
            · positivity
            · exact torus2DiscFiberPartProb_nonneg L hm hc0 hc_small π σ k1
            · norm_num
          · refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ => ?_
            exact mul_nonneg (div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)
              (by norm_num)) (sq_nonneg δ)
        _ = ((π.parts.card).choose 2 : ℝ) * (|p2 k1 - δ| + C2 * (p2 k1) ^ 2) +
              (∑ σ with σ.parts.card + 2 ≤ π.parts.card, fp σ k1) + Ck * δ ^ 2 := by
          have hCk : ∑ _σ : Finpartition (univ : Finset α),
              ((∑ τ, |(K.Q ^ 2) π τ|) / 2) * δ ^ 2 = Ck * δ ^ 2 := by
            rw [← Finset.sum_mul]
          rw [hCk]
          congr 1
          have hsplit_ite :
              ∑ σ : Finpartition (univ : Finset α),
                (if σ ∈ merges π then |p2 k1 - δ| + C2 * (p2 k1) ^ 2
                 else if σ.parts.card + 2 ≤ π.parts.card then fp σ k1 else 0) =
              ∑ σ ∈ merges π, (|p2 k1 - δ| + C2 * (p2 k1) ^ 2) +
                ∑ σ with σ.parts.card + 2 ≤ π.parts.card, fp σ k1 := by
            have hdisj : Disjoint (merges π)
                (Finset.univ.filter fun σ : Finpartition (univ : Finset α) =>
                  σ.parts.card + 2 ≤ π.parts.card) := by
              rw [Finset.disjoint_left]
              intro σ h1 h2
              have hc1' := card_parts_of_mem_merges h1
              have hc2' := (Finset.mem_filter.1 h2).2
              omega
            rw [← Finset.sum_subset (Finset.subset_univ
              (merges π ∪ Finset.univ.filter fun σ : Finpartition (univ : Finset α) =>
                σ.parts.card + 2 ≤ π.parts.card))]
            · rw [Finset.sum_union hdisj]
              refine congrArg₂ (· + ·) ?_ ?_
              · exact Finset.sum_congr rfl fun σ hσ => ite_eq_left hσ
              · refine Finset.sum_congr rfl fun σ hσ => ?_
                have hnotm : σ ∉ merges π := Finset.disjoint_right.1 hdisj hσ
                rw [ite_eq_right hnotm, ite_eq_left (Finset.mem_filter.1 hσ).2]
            · intro σ _ hnot
              rw [Finset.mem_union, not_or] at hnot
              have hnot2 : ¬ σ.parts.card + 2 ≤ π.parts.card :=
                fun hc2 => hnot.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hc2⟩)
              rw [ite_eq_right hnot.1, ite_eq_right hnot2]
          rw [hsplit_ite, Finset.sum_const, card_merges, nsmul_eq_mul]
        _ ≤ ((π.parts.card).choose 2 : ℝ) * (|p2 k1 - δ| + C2 * (p2 k1) ^ 2) +
              C3 * (p2 k1) ^ 2 + Ck * δ ^ 2 := by
          have hmu := torus2Disc_multi_merger_le L hm hc0 hc1 hc_small π k1
          linarith
    linarith
  simp_rw [hμ_ev]
  linarith

theorem torus2DiscPairUnifCdf_tendsto_of_ratio
    (L : ℕ → ℕ) [∀ n, NeZero (L n)] (m c : ℕ → ℝ)
    (hL : Tendsto (fun n => (L n : ℝ)) atTop atTop)
    (hm : ∀ n, 0 < m n ∧ m n ≤ 1 / 2) (hc : ∀ n, 0 < c n ∧ c n ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) (k : ℕ → ℕ)
    (hk : Tendsto (fun n => (k n : ℝ) /
      ((L n : ℝ) ^ 2 / c n + (L n : ℝ) ^ 2 * Real.log (L n : ℝ) / (Real.pi * m n)))
      atTop (𝓝 t)) :
    Tendsto (fun n =>
      torus2DiscPairUnifCdf (L n) ⟨(hm n).1.le, by linarith [(hm n).2]⟩
        ⟨(hc n).1.le, (hc n).2⟩ (k n))
      atTop (𝓝 (1 - Real.exp (-t))) := by
  let h (n : ℕ) : ℝ :=
    (L n : ℝ) ^ 2 / c n + (L n : ℝ) ^ 2 * Real.log (L n : ℝ) / (Real.pi * m n)
  have hmI : ∀ n, m n ∈ Set.Icc (0 : ℝ) 1 := fun n => ⟨(hm n).1.le, by linarith [(hm n).2]⟩
  have hcI : ∀ n, c n ∈ Set.Icc (0 : ℝ) 1 := fun n => ⟨(hc n).1.le, (hc n).2⟩
  have hh_atTop : Tendsto h atTop atTop := by
    have h1 : Tendsto (fun n => (L n : ℝ) ^ 2) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hL
    refine tendsto_atTop_mono' atTop ?_ h1
    filter_upwards [hL.eventually_ge_atTop 2] with n hn
    have hlog : 0 < Real.log (L n : ℝ) := Real.log_pos (by linarith)
    have h1n : (L n : ℝ) ^ 2 ≤ (L n : ℝ) ^ 2 / c n :=
      (le_div_iff₀ (hc n).1).2 (mul_le_of_le_one_right (sq_nonneg _) (hc n).2)
    have h2n : 0 ≤ (L n : ℝ) ^ 2 * Real.log (L n : ℝ) / (Real.pi * m n) :=
      div_nonneg (mul_nonneg (sq_nonneg _) hlog.le) (mul_nonneg Real.pi_pos.le (hm n).1.le)
    dsimp only [h]; linarith
  have hbase (u : ℝ) (hu : 0 ≤ u) :
      Tendsto (fun n => torus2DiscPairUnifCdf (L n) (hmI n) (hcI n) ⌊u * h n⌋₊)
        atTop (𝓝 (1 - Real.exp (-u))) := by
    have h0 := torus2DiscPair_uniform_cdf_tendsto L m c (η := 1 / 2) (by norm_num)
      hL (fun n => ⟨(hm n).1, by linarith [(hm n).2]⟩) hc hu
    exact h0
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hcont : Continuous (fun u : ℝ => 1 - Real.exp (-u)) :=
    continuous_const.sub (Real.continuous_exp.comp continuous_neg)
  obtain ⟨δ, hδ, hδ_ball⟩ := Metric.continuousAt_iff.1 hcont.continuousAt (ε / 2) (by positivity)
  have hhi_lim := hbase (t + δ / 2) (by linarith)
  have hhi_ev : ∀ᶠ n in atTop,
      torus2DiscPairUnifCdf (L n) (hmI n) (hcI n) (k n) < (1 - Real.exp (-t)) + ε := by
    filter_upwards [hh_atTop.eventually_gt_atTop (4 / δ),
      (tendsto_order.1 hk).2 (t + δ / 4) (by linarith),
      (tendsto_order.1 hhi_lim).2 ((1 - Real.exp (-(t + δ / 2))) + ε / 2) (by linarith)]
      with n hhn hkn hlimn
    have hh_pos : 0 < h n := lt_trans (by positivity) hhn
    have hk_le_real : (k n : ℝ) ≤ (t + δ / 2) * h n - 1 := by
      have h1 : (k n : ℝ) < (t + δ / 4) * h n := (div_lt_iff₀ hh_pos).1 hkn
      have h2 : 1 < (δ / 4) * h n := by
        have := (div_lt_iff₀ hδ).1 hhn
        linarith
      linarith
    have hk_le_fl : k n ≤ ⌊(t + δ / 2) * h n⌋₊ :=
      Nat.le_floor (by linarith)
    have hmono := torus2DiscPairUnifCdf_mono (L n) (hmI n) (hcI n) hk_le_fl
    have hdist : |(1 - Real.exp (-(t + δ / 2))) - (1 - Real.exp (-t))| < ε / 2 := by
      have hd : dist (t + δ / 2) t < δ := by
        rw [Real.dist_eq, show t + δ / 2 - t = δ / 2 by ring, abs_of_pos (by positivity)]
        linarith
      exact (Real.dist_eq _ _) ▸ hδ_ball hd
    rw [abs_lt] at hdist
    linarith
  have hlo_ev : ∀ᶠ n in atTop,
      (1 - Real.exp (-t)) - ε < torus2DiscPairUnifCdf (L n) (hmI n) (hcI n) (k n) := by
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · refine Eventually.of_forall fun n => ?_
      have hnn := torus2DiscPairUnifCdf_nonneg (L n) (hmI n) (hcI n) (k n)
      simp only [neg_zero, Real.exp_zero, sub_self, zero_sub]
      linarith
    · let u_lo : ℝ := max 0 (t - δ / 2)
      have hu_lo_nn : 0 ≤ u_lo := le_max_left _ _
      have hu_lo_lt : u_lo < t := max_lt ht_pos (by linarith)
      have hdist_lo : |(1 - Real.exp (-u_lo)) - (1 - Real.exp (-t))| < ε / 2 := by
        have hd : dist u_lo t < δ := by
          rw [Real.dist_eq, abs_lt]
          have hge : t - δ / 2 ≤ u_lo := le_max_right _ _
          constructor <;> linarith
        exact (Real.dist_eq _ _) ▸ hδ_ball hd
      rw [abs_lt] at hdist_lo
      have hlo_lim := hbase u_lo hu_lo_nn
      filter_upwards [hh_atTop.eventually_gt_atTop 1,
        (tendsto_order.1 hk).1 u_lo hu_lo_lt,
        (tendsto_order.1 hlo_lim).1 ((1 - Real.exp (-u_lo)) - ε / 2) (by linarith)]
        with n hhn hkn hlimn
      have hh_pos : 0 < h n := lt_trans zero_lt_one hhn
      have hfl_le : ⌊u_lo * h n⌋₊ ≤ k n := by
        have h1 : u_lo * h n < (k n : ℝ) := (lt_div_iff₀ hh_pos).1 hkn
        exact Nat.floor_le_of_le h1.le
      have hmono := torus2DiscPairUnifCdf_mono (L n) (hmI n) (hcI n) hfl_le
      linarith
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hlo_ev.and hhi_ev)
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq, abs_lt]
  have ⟨h1, h2⟩ := hN n hn
  constructor <;> linarith

private theorem disc_macroStep_iterate_l1_le {S : Type*} [Fintype S] [DecidableEq S]
    (P : Matrix S S ℝ) (hP0 : ∀ x y, 0 ≤ P x y) (hP1 : ∀ x, ∑ y, P x y = 1)
    (K : RateChain (Finpartition (univ : Finset α))) (δ E : ℝ)
    (hδ : 0 ≤ δ)
    (u : Finpartition (univ : Finset α) → S → ℝ)
    (hstep : ∀ π : Finpartition (univ : Finset α),
      ∑ y : S, |∑ x : S, u π x * P x y - ∑ σ, K.semigroup δ π σ * u σ y| ≤ E)
    (q : ℕ) (π : Finpartition (univ : Finset α)) :
    ∑ y : S, |∑ x : S, u π x * (P ^ q) x y -
      ∑ σ, K.semigroup ((q : ℝ) * δ) π σ * u σ y| ≤ (q : ℝ) * E := by
  induction q with
  | zero =>
    simp only [pow_zero, Matrix.one_apply, Nat.cast_zero, zero_mul, K.semigroup_zero]
    have h0 (y : S) : ∑ x : S, u π x * (if x = y then (1 : ℝ) else 0) = u π y := by
      rw [Finset.sum_eq_single y]
      · rw [ite_eq_left rfl, mul_one]
      · intro x _ hne; rw [ite_eq_right hne, mul_zero]
      · intro h; exact (h (Finset.mem_univ y)).elim
    have h1 (y : S) : ∑ σ : Finpartition (univ : Finset α),
        (if π = σ then (1 : ℝ) else 0) * u σ y = u π y := by
      rw [Finset.sum_eq_single π]
      · rw [ite_eq_left rfl, one_mul]
      · intro σ _ hne; rw [ite_eq_right hne.symm, zero_mul]
      · intro h; exact (h (Finset.mem_univ π)).elim
    simp_rw [h0, h1, sub_self, abs_zero, Finset.sum_const_zero]
    norm_num
  | succ q ih =>
    let μq : S → ℝ := fun x => ∑ x0 : S, u π x0 * (P ^ q) x0 x
    let νq : S → ℝ := fun x => ∑ τ : Finpartition (univ : Finset α),
      K.semigroup ((q : ℝ) * δ) π τ * u τ x
    have hP_succ (y : S) : ∑ x0 : S, u π x0 * (P ^ (q + 1)) x0 y = ∑ x : S, μq x * P x y := by
      simp_rw [pow_succ, Matrix.mul_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      dsimp only [μq]; rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun x0 _ => by ring
    have hK_succ (y : S) :
        ∑ σ : Finpartition (univ : Finset α),
            K.semigroup (((q + 1 : ℕ) : ℝ) * δ) π σ * u σ y =
          ∑ τ : Finpartition (univ : Finset α), K.semigroup ((q : ℝ) * δ) π τ *
            ∑ σ : Finpartition (univ : Finset α), K.semigroup δ τ σ * u σ y := by
      have hadd : ((q + 1 : ℕ) : ℝ) * δ = (q : ℝ) * δ + δ := by push_cast; ring
      rw [hadd]
      simp_rw [K.semigroup_add, Matrix.mul_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun σ _ => by ring
    have hνP (y : S) : ∑ x : S, νq x * P x y =
        ∑ τ : Finpartition (univ : Finset α), K.semigroup ((q : ℝ) * δ) π τ *
          ∑ x : S, u τ x * P x y := by
      dsimp only [νq]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by ring
    have htri :
        ∑ y : S, |∑ x : S, μq x * P x y -
            ∑ σ, K.semigroup (((q + 1 : ℕ) : ℝ) * δ) π σ * u σ y| ≤
          ∑ y : S, |∑ x : S, μq x * P x y - ∑ x : S, νq x * P x y| +
            ∑ y : S, |∑ x : S, νq x * P x y -
              ∑ σ, K.semigroup (((q + 1 : ℕ) : ℝ) * δ) π σ * u σ y| := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun y _ => abs_sub_le _ _ _
    have h1 : ∑ y : S, |∑ x : S, μq x * P x y - ∑ x : S, νq x * P x y| ≤ (q : ℝ) * E :=
      (stochastic_l1_contraction P hP0 hP1 μq νq).trans ih
    have h2 : ∑ y : S, |∑ x : S, νq x * P x y -
          ∑ σ, K.semigroup (((q + 1 : ℕ) : ℝ) * δ) π σ * u σ y| ≤ E := by
      have hle_y (y : S) :
          |∑ x : S, νq x * P x y - ∑ σ, K.semigroup (((q + 1 : ℕ) : ℝ) * δ) π σ * u σ y| ≤
            ∑ τ : Finpartition (univ : Finset α), K.semigroup ((q : ℝ) * δ) π τ *
              |∑ x : S, u τ x * P x y - ∑ σ, K.semigroup δ τ σ * u σ y| := by
        rw [hνP y, hK_succ y, ← Finset.sum_sub_distrib]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
        refine Finset.sum_congr rfl fun τ _ => ?_
        rw [← mul_sub, abs_mul,
          abs_of_nonneg (K.semigroup_nonneg (mul_nonneg (Nat.cast_nonneg q) hδ) π τ)]
      calc
        ∑ y : S, |∑ x : S, νq x * P x y - ∑ σ, K.semigroup (((q + 1 : ℕ) : ℝ) * δ) π σ * u σ y|
            ≤ ∑ y : S, ∑ τ, K.semigroup ((q : ℝ) * δ) π τ *
                |∑ x : S, u τ x * P x y - ∑ σ, K.semigroup δ τ σ * u σ y| :=
          Finset.sum_le_sum fun y _ => hle_y y
        _ = ∑ τ, K.semigroup ((q : ℝ) * δ) π τ *
              ∑ y : S, |∑ x : S, u τ x * P x y - ∑ σ, K.semigroup δ τ σ * u σ y| := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun τ _ => (Finset.mul_sum _ _ _).symm
        _ ≤ ∑ τ, K.semigroup ((q : ℝ) * δ) π τ * E :=
          Finset.sum_le_sum fun τ _ => mul_le_mul_of_nonneg_left (hstep τ)
            (K.semigroup_nonneg (mul_nonneg (Nat.cast_nonneg q) hδ) π τ)
        _ = E := by
          rw [← Finset.sum_mul, K.semigroup_row_sum, one_mul]
    simp_rw [hP_succ]
    have hcast : ((q + 1 : ℕ) : ℝ) * E = (q : ℝ) * E + E := by push_cast; ring
    linarith

private theorem torus2Disc_l1_zero_step_le (L : ℕ) [NeZero L] {m c : ℝ}
    (hm : m ∈ Set.Icc (0 : ℝ) 1) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hc_small : ((Fintype.card α).choose 2 : ℝ) * c ≤ 1)
    (π : Finpartition (univ : Finset α)) (r : ℕ) :
    let P := (torus2DiscPairwiseChain α L hm hc0 hc_small).P
    ∑ y : SpatialConfig α L,
        |∑ x : SpatialConfig α L, fiberUnif L π x * (P ^ r) x y - fiberUnif L π y| ≤
      2 * (((π.parts.card).choose 2 : ℝ) * torus2DiscPairUnifCdf L hm ⟨hc0, hc1⟩ r) := by
  intro P
  rw [Fintype.sum_sigma]
  have hsplit := Finset.add_sum_erase Finset.univ
    (fun σ : Finpartition (univ : Finset α) =>
      ∑ g : σ.parts → FiniteTorus 2 L,
        |∑ x : SpatialConfig α L, fiberUnif L π x * (P ^ r) x ⟨σ, g⟩ - fiberUnif L π ⟨σ, g⟩|)
    (Finset.mem_univ π)
  rw [← hsplit]
  have hoff : ∑ σ ∈ Finset.univ.erase π, ∑ g : σ.parts → FiniteTorus 2 L,
        |∑ x : SpatialConfig α L, fiberUnif L π x * (P ^ r) x ⟨σ, g⟩ - fiberUnif L π ⟨σ, g⟩| =
      1 - torus2DiscFiberPartProb L hm hc0 hc_small π π r := by
    have hterm (σ : Finpartition (univ : Finset α)) (hσ : σ ∈ Finset.univ.erase π) :
        ∑ g : σ.parts → FiniteTorus 2 L,
          |∑ x : SpatialConfig α L, fiberUnif L π x * (P ^ r) x ⟨σ, g⟩ - fiberUnif L π ⟨σ, g⟩| =
        torus2DiscFiberPartProb L hm hc0 hc_small π σ r := by
      have hne : σ ≠ π := (Finset.mem_erase.1 hσ).1
      have hpt (g : σ.parts → FiniteTorus 2 L) :
          |∑ x : SpatialConfig α L, fiberUnif L π x * (P ^ r) x ⟨σ, g⟩ - fiberUnif L π ⟨σ, g⟩| =
          ∑ x : SpatialConfig α L, fiberUnif L π x * (P ^ r) x ⟨σ, g⟩ := by
        rw [fiberUnif, ite_eq_right hne, sub_zero, abs_of_nonneg]
        exact Finset.sum_nonneg fun x _ => mul_nonneg (fiberUnif_nonneg L π x)
          (finChain_pow_nonneg (torus2DiscPairwiseChain α L hm hc0 hc_small) r x ⟨σ, g⟩)
      simp_rw [hpt]
      rw [Finset.sum_comm, torus2DiscFiberPartProb_eq_uniform_sum L hm hc0 hc_small π σ r]
      exact Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
    rw [Finset.sum_congr rfl hterm]
    have htot := torus2DiscFiberPartProb_sum L hm hc0 hc_small π r
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ π)] at htot
    linarith
  have hon : ∑ g : π.parts → FiniteTorus 2 L,
        |∑ x : SpatialConfig α L, fiberUnif L π x * (P ^ r) x ⟨π, g⟩ - fiberUnif L π ⟨π, g⟩| ≤
      1 - torus2DiscFiberPartProb L hm hc0 hc_small π π r := by
    have hle_g (g : π.parts → FiniteTorus 2 L) :
        ∑ x : SpatialConfig α L, fiberUnif L π x * (P ^ r) x ⟨π, g⟩ ≤ fiberUnif L π ⟨π, g⟩ := by
      rw [Fintype.sum_sigma, Finset.sum_eq_single π]
      · rw [fiberUnif, ite_eq_left rfl,
          Finset.sum_congr rfl fun f _ => by rw [fiberUnif, ite_eq_left rfl], ← Finset.mul_sum]
        have hcol : ∑ f : π.parts → FiniteTorus 2 L, (P ^ r) ⟨π, f⟩ ⟨π, g⟩ ≤ 1 := by
          have hF_le : ∀ u v, torus2DiscFiberOp L hm c π u v ≤ torus2DiscFiberWalk L m hm u v := by
            intro u v; unfold torus2DiscFiberOp
            have hnn : 0 ≤ c * ((colocPairs L ⟨π, v⟩).card : ℝ) := by positivity
            have hW := torus2DiscFiberWalk_nonneg L hm u v
            nlinarith
          calc
            ∑ f : π.parts → FiniteTorus 2 L, (P ^ r) ⟨π, f⟩ ⟨π, g⟩
                = ∑ f : π.parts → FiniteTorus 2 L, (torus2DiscFiberOp L hm c π ^ r) f g :=
              Finset.sum_congr rfl fun f _ =>
                torus2DiscPairwiseChain_pow_same_part L hm hc0 hc_small r π f g
            _ ≤ ∑ f : π.parts → FiniteTorus 2 L, (torus2DiscFiberWalk L m hm ^ r) f g :=
              Finset.sum_le_sum fun f _ =>
                matrix_pow_le_pow (torus2DiscFiberOp_nonneg L hm hc0 hc_small π) hF_le r f g
            _ = ∑ f : π.parts → FiniteTorus 2 L,
                  ∏ i : π.parts,
                    ((torusMigration two_pos_pw m hm (L := L)).P ^ r) (f i) (g i) :=
              Finset.sum_congr rfl fun f _ => torus2DiscFiberWalk_pow L hm r f g
            _ = 1 := by
              rw [← Fintype.prod_sum (f := fun (i : π.parts) (z : FiniteTorus 2 L) =>
                ((torusMigration two_pos_pw m hm (L := L)).P ^ r) z (g i))]
              refine Finset.prod_eq_one fun i _ => ?_
              have hcol_M (j : ℕ) (z : FiniteTorus 2 L) :
                  ∑ w : FiniteTorus 2 L,
                    ((torusMigration two_pos_pw m hm (L := L)).P ^ j) w z = 1 := by
                induction j generalizing z with
                | zero => simp [Matrix.one_apply]
                | succ j ihj =>
                  simp_rw [pow_succ, Matrix.mul_apply]
                  rw [Finset.sum_comm]
                  have hsym (w : FiniteTorus 2 L) :
                      (torusMigration two_pos_pw m hm (L := L)).P w z =
                        (torusMigration two_pos_pw m hm (L := L)).P z w := by
                    change nearestNeighborWeight 2 L m (z - w) = nearestNeighborWeight 2 L m (w - z)
                    rw [← nearestNeighborWeight_symmetric m (z - w), neg_sub]
                  simp_rw [← Finset.sum_mul, ihj, one_mul, hsym]
                  exact (torusMigration two_pos_pw m hm (L := L)).row_sum z
              exact hcol_M r (g i)
        exact mul_le_of_le_one_right (by positivity) hcol
      · intro σ _ hσ
        refine Finset.sum_eq_zero fun f _ => by rw [fiberUnif, ite_eq_right hσ, zero_mul]
      · intro h; exact (h (Finset.mem_univ π)).elim
    have habs (g : π.parts → FiniteTorus 2 L) :
        |∑ x : SpatialConfig α L, fiberUnif L π x * (P ^ r) x ⟨π, g⟩ - fiberUnif L π ⟨π, g⟩| =
          fiberUnif L π ⟨π, g⟩ - ∑ x : SpatialConfig α L, fiberUnif L π x * (P ^ r) x ⟨π, g⟩ := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (hle_g g))]
    simp_rw [habs, Finset.sum_sub_distrib]
    have hsum_unif : ∑ g : π.parts → FiniteTorus 2 L, fiberUnif L π ⟨π, g⟩ = 1 := by
      have h0 := fiberUnif_sum L π
      rw [Fintype.sum_sigma, Finset.sum_eq_single π] at h0
      · exact h0
      · intro σ _ hσ
        refine Finset.sum_eq_zero fun _ _ => by rw [fiberUnif, ite_eq_right hσ]
      · intro h; exact (h (Finset.mem_univ π)).elim
    have hsum_stay : ∑ g : π.parts → FiniteTorus 2 L,
        ∑ x : SpatialConfig α L, fiberUnif L π x * (P ^ r) x ⟨π, g⟩ =
        torus2DiscFiberPartProb L hm hc0 hc_small π π r := by
      rw [Finset.sum_comm, torus2DiscFiberPartProb_eq_uniform_sum L hm hc0 hc_small π π r]
      exact Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
    rw [hsum_unif, hsum_stay]
  have hexit := torus2Disc_total_exit_le L hm hc0 hc1 hc_small π r
  linarith

private theorem torus2Disc_burnin_helpers
    (L : ℕ → ℕ) [∀ n, NeZero (L n)] (m c : ℕ → ℝ)
    (hL : Tendsto (fun n => (L n : ℝ)) atTop atTop)
    (hm : ∀ n, 0 < m n ∧ m n ≤ 1 / 2)
    (hc : ∀ n, 0 < c n ∧ c n ≤ 1) :
    let h (n : ℕ) : ℝ :=
      (L n : ℝ) ^ 2 / c n + (L n : ℝ) ^ 2 * Real.log (L n : ℝ) / (Real.pi * m n)
    let s (n : ℕ) : ℕ := ⌊(L n : ℝ) ^ 2 * Real.sqrt (Real.log (L n : ℝ)) / m n⌋₊
    Tendsto h atTop atTop ∧
      Tendsto (fun n => (s n : ℝ) / h n) atTop (𝓝 0) ∧
      (∀ᶠ n in atTop, ∀ z : FiniteTorus 2 (L n),
        ∑ w : FiniteTorus 2 (L n),
          |((torusMigration two_pos_pw (m n) ⟨(hm n).1.le, by linarith [(hm n).2]⟩
              (L := L n)).P ^ s n) z w - ((L n : ℝ) ^ 2)⁻¹| ≤
          8 * Real.exp (-(4 * (Real.sqrt (Real.log (L n : ℝ)) - 1)))) := by
  intro h s
  have hmI : ∀ n, m n ∈ Set.Icc (0 : ℝ) 1 := fun n => ⟨(hm n).1.le, by linarith [(hm n).2]⟩
  have hlog_atTop : Tendsto (fun n => Real.log (L n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp hL
  have hsqrt_atTop : Tendsto (fun n => Real.sqrt (Real.log (L n : ℝ))) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp hlog_atTop
  have hh_atTop : Tendsto h atTop atTop := by
    have h1 : Tendsto (fun n => (L n : ℝ) ^ 2) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hL
    refine tendsto_atTop_mono' atTop ?_ h1
    filter_upwards [hL.eventually_ge_atTop 2] with n hn
    have hlog : 0 < Real.log (L n : ℝ) := Real.log_pos (by linarith)
    have h1n : (L n : ℝ) ^ 2 ≤ (L n : ℝ) ^ 2 / c n :=
      (le_div_iff₀ (hc n).1).2 (mul_le_of_le_one_right (sq_nonneg _) (hc n).2)
    have h2n : 0 ≤ (L n : ℝ) ^ 2 * Real.log (L n : ℝ) / (Real.pi * m n) :=
      div_nonneg (mul_nonneg (sq_nonneg _) hlog.le) (mul_nonneg Real.pi_pos.le (hm n).1.le)
    dsimp only [h]; linarith
  have hs_ratio_0 : Tendsto (fun n => (s n : ℝ) / h n) atTop (𝓝 0) := by
    have hlim_rhs : Tendsto (fun n => Real.pi / Real.sqrt (Real.log (L n : ℝ))) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using
        (tendsto_const_nhds (x := Real.pi)).mul hsqrt_atTop.inv_tendsto_atTop
    refine squeeze_zero' ?_ ?_ hlim_rhs
    · filter_upwards [hh_atTop.eventually_gt_atTop 0] with n hhn
      exact div_nonneg (Nat.cast_nonneg _) hhn.le
    · filter_upwards [hL.eventually_gt_atTop 2] with n hn
      have hLpos : (0 : ℝ) < (L n : ℝ) := by linarith
      have hlog : 0 < Real.log (L n : ℝ) := Real.log_pos (by linarith)
      have hsq : 0 < Real.sqrt (Real.log (L n : ℝ)) := Real.sqrt_pos.2 hlog
      have hsn_le : (s n : ℝ) ≤ (L n : ℝ) ^ 2 * Real.sqrt (Real.log (L n : ℝ)) / m n :=
        Nat.floor_le (div_nonneg (mul_nonneg (sq_nonneg _) hsq.le) (hm n).1.le)
      have hh_ge : (L n : ℝ) ^ 2 * Real.log (L n : ℝ) / (Real.pi * m n) ≤ h n := by
        dsimp only [h]
        have h1 : 0 ≤ (L n : ℝ) ^ 2 / c n := div_nonneg (sq_nonneg _) (hc n).1.le
        linarith
      have hterm_pos : 0 < (L n : ℝ) ^ 2 * Real.log (L n : ℝ) / (Real.pi * m n) :=
        div_pos (mul_pos (sq_pos_of_pos hLpos) hlog) (mul_pos Real.pi_pos (hm n).1)
      have hquot : ((L n : ℝ) ^ 2 * Real.sqrt (Real.log (L n : ℝ)) / m n) /
          ((L n : ℝ) ^ 2 * Real.log (L n : ℝ) / (Real.pi * m n)) =
          Real.pi / Real.sqrt (Real.log (L n : ℝ)) := by
        have hsq2 : Real.sqrt (Real.log (L n : ℝ)) * Real.sqrt (Real.log (L n : ℝ)) =
            Real.log (L n : ℝ) := Real.mul_self_sqrt hlog.le
        have hm0' : m n ≠ 0 := (hm n).1.ne'
        have hL20 : (L n : ℝ) ^ 2 ≠ 0 := (sq_pos_of_pos hLpos).ne'
        field_simp [hm0', hL20, hsq.ne', Real.pi_pos.ne']
        nlinarith [hsq2]
      calc
        (s n : ℝ) / h n ≤ ((L n : ℝ) ^ 2 * Real.sqrt (Real.log (L n : ℝ)) / m n) / h n :=
          div_le_div_of_nonneg_right hsn_le (hterm_pos.trans_le hh_ge).le
        _ ≤ ((L n : ℝ) ^ 2 * Real.sqrt (Real.log (L n : ℝ)) / m n) /
              ((L n : ℝ) ^ 2 * Real.log (L n : ℝ) / (Real.pi * m n)) :=
          div_le_div_of_nonneg_left (div_nonneg (mul_nonneg (sq_nonneg _) hsq.le) (hm n).1.le)
            hterm_pos hh_ge
        _ = Real.pi / Real.sqrt (Real.log (L n : ℝ)) := hquot
  have hmix_ev : ∀ᶠ n in atTop,
      ∀ z : FiniteTorus 2 (L n),
        ∑ w : FiniteTorus 2 (L n),
          |((torusMigration two_pos_pw (m n) (hmI n) (L := L n)).P ^ s n) z w -
            ((L n : ℝ) ^ 2)⁻¹| ≤
          8 * Real.exp (-(4 * (Real.sqrt (Real.log (L n : ℝ)) - 1))) := by
    filter_upwards [hL.eventually_ge_atTop 2, hsqrt_atTop.eventually_ge_atTop (Real.log 4 + 2)]
      with n hnL hsq_ge z
    have hL2pos : (0 : ℝ) < (L n : ℝ) ^ 2 := by positivity
    have hsn_gt : (L n : ℝ) ^ 2 * Real.sqrt (Real.log (L n : ℝ)) / m n - 1 < (s n : ℝ) :=
      Nat.sub_one_lt_floor _
    have hm_s_ge : Real.sqrt (Real.log (L n : ℝ)) - 1 ≤ m n * (s n : ℝ) / (L n : ℝ) ^ 2 := by
      have h1 : (L n : ℝ) ^ 2 * Real.sqrt (Real.log (L n : ℝ)) - m n < m n * (s n : ℝ) := by
        have := mul_lt_mul_of_pos_left hsn_gt (hm n).1
        rw [mul_sub, mul_div_cancel₀ _ (hm n).1.ne', mul_one] at this
        exact this
      have h2 : m n ≤ (L n : ℝ) ^ 2 := by
        have : (1 : ℝ) ≤ (L n : ℝ) ^ 2 := by nlinarith
        linarith [(hm n).2]
      rw [le_div_iff₀ hL2pos]
      nlinarith
    have hstep : Real.log 4 ≤ 8 * m n * (s n : ℝ) / (L n : ℝ) ^ 2 := by
      have h8 : 8 * (m n * (s n : ℝ) / (L n : ℝ) ^ 2) = 8 * m n * (s n : ℝ) / (L n : ℝ) ^ 2 := by
        ring
      rw [← h8]
      have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
      linarith
    have htv := torus2_discrete_rw_tv_mixing_le (L n) (hm n).1 (hm n).2 (s n) hstep z
    have hexp_le : Real.exp (-(4 * m n * (s n : ℝ) / (L n : ℝ) ^ 2)) ≤
        Real.exp (-(4 * (Real.sqrt (Real.log (L n : ℝ)) - 1))) := by
      refine Real.exp_le_exp.2 ?_
      have h4 : 4 * (m n * (s n : ℝ) / (L n : ℝ) ^ 2) = 4 * m n * (s n : ℝ) / (L n : ℝ) ^ 2 := by
        ring
      linarith
    have htv2 : ∑ w : FiniteTorus 2 (L n),
        |((torusMigration two_pos_pw (m n) (hmI n) (L := L n)).P ^ s n) z w -
          ((L n : ℝ) ^ 2)⁻¹| ≤
        8 * Real.exp (-(4 * m n * (s n : ℝ) / (L n : ℝ) ^ 2)) := by
      dsimp only at htv; linarith
    exact htv2.trans (mul_le_mul_of_nonneg_left hexp_le (by norm_num))
  exact ⟨hh_atTop, hs_ratio_0, hmix_ev⟩

/-- Source: berestycki2009, sec. 5.4, Thm. 5.8, pp. 143–144. -/
theorem torus2Disc_l1_tendsto_kingman_of_ratio
    (L : ℕ → ℕ) [∀ n, NeZero (L n)] (m c : ℕ → ℝ)
    (hL : Tendsto (fun n => (L n : ℝ)) atTop atTop)
    (hm : ∀ n, 0 < m n ∧ m n ≤ 1 / 2)
    (hc : ∀ n, 0 < c n ∧ c n ≤ 1)
    (hc_small : ∀ n, ((Fintype.card α).choose 2 : ℝ) * c n ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) (k : ℕ → ℕ)
    (hk : Tendsto (fun n => (k n : ℝ) /
      ((L n : ℝ) ^ 2 / c n + (L n : ℝ) ^ 2 * Real.log (L n : ℝ) / (Real.pi * m n)))
      atTop (𝓝 t))
    (π : Finpartition (univ : Finset α)) :
    Tendsto (fun n =>
      ∑ y : SpatialConfig α (L n),
        |∑ x : SpatialConfig α (L n), fiberUnif (L n) π x *
            ((torus2DiscPairwiseChain α (L n) ⟨(hm n).1.le, by linarith [(hm n).2]⟩
              (hc n).1.le (hc_small n)).P ^ k n) x y -
          ∑ σ : Finpartition (univ : Finset α),
            (partitionChain α).semigroup t π σ * fiberUnif (L n) σ y|)
      atTop (𝓝 0) := by
  let h (n : ℕ) : ℝ :=
    (L n : ℝ) ^ 2 / c n + (L n : ℝ) ^ 2 * Real.log (L n : ℝ) / (Real.pi * m n)
  let s (n : ℕ) : ℕ := ⌊(L n : ℝ) ^ 2 * Real.sqrt (Real.log (L n : ℝ)) / m n⌋₊
  have hmI : ∀ n, m n ∈ Set.Icc (0 : ℝ) 1 := fun n => ⟨(hm n).1.le, by linarith [(hm n).2]⟩
  have hcI : ∀ n, c n ∈ Set.Icc (0 : ℝ) 1 := fun n => ⟨(hc n).1.le, (hc n).2⟩
  let P (n : ℕ) := (torus2DiscPairwiseChain α (L n) (hmI n) (hc n).1.le (hc_small n)).P
  let p2 (n : ℕ) (r : ℕ) : ℝ := torus2DiscPairUnifCdf (L n) (hmI n) (hcI n) r
  let K := partitionChain α
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · have hp2_0 : Tendsto (fun n => p2 n (k n)) atTop (𝓝 0) := by
      have h0 := torus2DiscPairUnifCdf_tendsto_of_ratio L m c hL hm hc le_rfl k hk
      simpa [p2] using h0
    have hK0 (n : ℕ) (y : SpatialConfig α (L n)) :
        ∑ σ : Finpartition (univ : Finset α), K.semigroup 0 π σ * fiberUnif (L n) σ y =
          fiberUnif (L n) π y := by
      simp [K.semigroup_zero, Matrix.one_apply]
    refine squeeze_zero (fun n => Finset.sum_nonneg fun _ _ => abs_nonneg _)
      (fun n => ?_)
      (by simpa using hp2_0.const_mul (2 * ((π.parts.card).choose 2 : ℝ)))
    rw [Finset.sum_congr rfl fun y _ => by rw [hK0 n y]]
    have h0 := torus2Disc_l1_zero_step_le (L n) (hmI n) (hc n).1.le (hc n).2 (hc_small n) π (k n)
    dsimp only [p2] at h0 ⊢
    linarith
  have hlog_atTop : Tendsto (fun n => Real.log (L n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp hL
  have hsqrt_atTop : Tendsto (fun n => Real.sqrt (Real.log (L n : ℝ))) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp hlog_atTop
  obtain ⟨hh_atTop, hs_ratio_0, hmix_ev⟩ := torus2Disc_burnin_helpers L m c hL hm hc
  have hε_lim : Tendsto (fun n => 8 * Real.exp (-(4 * (Real.sqrt (Real.log (L n : ℝ)) - 1))))
      atTop (𝓝 0) := by
    have hneg : Tendsto (fun n => -(4 * (Real.sqrt (Real.log (L n : ℝ)) - 1))) atTop atBot := by
      refine tendsto_neg_atTop_atBot.comp ?_
      exact (tendsto_atTop_add_const_right atTop (-1) hsqrt_atTop).const_mul_atTop (by norm_num)
    simpa using (Real.tendsto_exp_atBot.comp hneg).const_mul 8
  let A : ℝ := ((Fintype.card α).choose 2 : ℝ)
  let Nα : ℝ := (Fintype.card α : ℝ)
  let CkMax : ℝ := ∑ ρ : Finpartition (univ : Finset α),
    ∑ _σ : Finpartition (univ : Finset α),
      (∑ τ : Finpartition (univ : Finset α), |(K.Q ^ 2) ρ τ|) / 2
  have hCkMax_nn : 0 ≤ CkMax :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by norm_num)
  let C_quad : ℝ := 2 * (A * (2 * A) + Nα * (2 * A ^ 2)) +
    2 * (A * (1 / 2 + 2 * A) + 2 * A ^ 2 + CkMax)
  have hC_quad_nn : 0 ≤ C_quad := by positivity
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M, hM_pos, hM_bound⟩ : ∃ M : ℕ, 0 < M ∧ t * C_quad * (t / (M : ℝ)) < ε / 2 := by
    obtain ⟨M0, hM0⟩ := exists_nat_gt (2 * t ^ 2 * C_quad / ε)
    refine ⟨max 1 M0, Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _), ?_⟩
    have hM_ge1 : (1 : ℝ) ≤ (max 1 M0 : ℕ) := by exact_mod_cast le_max_left 1 M0
    have hM_gt : 2 * t ^ 2 * C_quad / ε < (max 1 M0 : ℕ) :=
      lt_of_lt_of_le hM0 (by exact_mod_cast le_max_right 1 M0)
    have hM_pos' : (0 : ℝ) < (max 1 M0 : ℕ) := by linarith
    have h1 := (div_lt_iff₀ hε).1 hM_gt
    rw [show t * C_quad * (t / (max 1 M0 : ℕ)) = t ^ 2 * C_quad / (max 1 M0 : ℕ) by ring,
      div_lt_iff₀ hM_pos']
    linarith
  let δ : ℝ := t / (M : ℝ)
  have hM_rpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.2 hM_pos
  have hδ_pos : 0 < δ := div_pos ht_pos hM_rpos
  have hMδ : (M : ℝ) * δ = t := mul_div_cancel₀ t hM_rpos.ne'
  let kstep (n : ℕ) : ℕ := k n / M
  let krem (n : ℕ) : ℕ := k n % M
  let k1 (n : ℕ) : ℕ := kstep n - s n
  have hkstep_lim : Tendsto (fun n => (kstep n : ℝ) / h n) atTop (𝓝 δ) := by
    have hlo : Tendsto (fun n => ((k n : ℝ) - (M : ℝ)) / h n / (M : ℝ)) atTop (𝓝 δ) := by
      have h0 : Tendsto (fun n => (k n : ℝ) / h n - (M : ℝ) / h n) atTop (𝓝 (t - 0)) :=
        hk.sub ((tendsto_const_nhds (x := (M : ℝ))).div_atTop hh_atTop)
      have h1 : Tendsto (fun n => ((k n : ℝ) - (M : ℝ)) / h n) atTop (𝓝 t) := by
        simpa [sub_div] using h0
      simpa [δ] using h1.div_const (M : ℝ)
    have hhi : Tendsto (fun n => (k n : ℝ) / h n / (M : ℝ)) atTop (𝓝 δ) :=
      hk.div_const (M : ℝ)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
    · filter_upwards [hh_atTop.eventually_gt_atTop 0] with n hhn
      have hdiv_eq : (k n : ℝ) = (M : ℝ) * (kstep n : ℝ) + (krem n : ℝ) := by
        have hnat := Nat.div_add_mod (k n) M
        exact_mod_cast hnat.symm
      have hrem_lt : (krem n : ℝ) < (M : ℝ) := by exact_mod_cast Nat.mod_lt (k n) hM_pos
      rw [div_div, div_le_div_iff₀ (mul_pos hhn hM_rpos) hhn]
      nlinarith
    · filter_upwards [hh_atTop.eventually_gt_atTop 0] with n hhn
      have hdiv_eq : (k n : ℝ) = (M : ℝ) * (kstep n : ℝ) + (krem n : ℝ) := by
        have hnat := Nat.div_add_mod (k n) M
        exact_mod_cast hnat.symm
      have hrem_nn : (0 : ℝ) ≤ (krem n : ℝ) := Nat.cast_nonneg _
      rw [div_div, div_le_div_iff₀ hhn (mul_pos hhn hM_rpos)]
      nlinarith
  have hkrem_lim : Tendsto (fun n => (krem n : ℝ) / h n) atTop (𝓝 0) := by
    have hhi : Tendsto (fun n => (M : ℝ) / h n) atTop (𝓝 0) :=
      (tendsto_const_nhds (x := (M : ℝ))).div_atTop hh_atTop
    refine squeeze_zero' ?_ ?_ hhi
    · filter_upwards [hh_atTop.eventually_gt_atTop 0] with n hhn
      exact div_nonneg (Nat.cast_nonneg _) hhn.le
    · filter_upwards [hh_atTop.eventually_gt_atTop 0] with n hhn
      have hrem_le : (krem n : ℝ) ≤ (M : ℝ) := by exact_mod_cast (Nat.mod_lt (k n) hM_pos).le
      exact div_le_div_of_nonneg_right hrem_le hhn.le
  have hs_le_kstep : ∀ᶠ n in atTop, s n ≤ kstep n := by
    filter_upwards [hh_atTop.eventually_gt_atTop 0,
      (tendsto_order.1 hkstep_lim).1 (δ / 2) (by linarith),
      (tendsto_order.1 hs_ratio_0).2 (δ / 2) (by linarith)] with n hhn hk1' hs1'
    have h1 : (s n : ℝ) < (δ / 2) * h n := (div_lt_iff₀ hhn).1 hs1'
    have h2 : (δ / 2) * h n < (kstep n : ℝ) := (lt_div_iff₀ hhn).1 hk1'
    exact_mod_cast (h1.trans h2).le
  have hk1_lim : Tendsto (fun n => (k1 n : ℝ) / h n) atTop (𝓝 δ) := by
    have hdiff : Tendsto (fun n => (kstep n : ℝ) / h n - (s n : ℝ) / h n) atTop (𝓝 (δ - 0)) :=
      hkstep_lim.sub hs_ratio_0
    rw [sub_zero] at hdiff
    refine hdiff.congr' ?_
    filter_upwards [hs_le_kstep] with n hle
    dsimp only [k1]
    rw [Nat.cast_sub hle, sub_div]
  have hp2_kstep : Tendsto (fun n => p2 n (kstep n)) atTop (𝓝 (1 - Real.exp (-δ))) :=
    torus2DiscPairUnifCdf_tendsto_of_ratio L m c hL hm hc hδ_pos.le kstep hkstep_lim
  have hp2_k1 : Tendsto (fun n => p2 n (k1 n)) atTop (𝓝 (1 - Real.exp (-δ))) :=
    torus2DiscPairUnifCdf_tendsto_of_ratio L m c hL hm hc hδ_pos.le k1 hk1_lim
  have hp2_krem : Tendsto (fun n => p2 n (krem n)) atTop (𝓝 0) := by
    simpa [p2] using torus2DiscPairUnifCdf_tendsto_of_ratio L m c hL hm hc le_rfl krem hkrem_lim
  let En (n : ℕ) : ℝ :=
    2 * (A * (p2 n (kstep n) - p2 n (k1 n)) + A * (2 * A) * (p2 n (k1 n)) ^ 2 +
      Nα * (2 * A ^ 2) * (p2 n (kstep n)) ^ 2) +
    Nα * (8 * Real.exp (-(4 * (Real.sqrt (Real.log (L n : ℝ)) - 1)))) +
    2 * (A * (|p2 n (k1 n) - δ| + (2 * A) * (p2 n (k1 n)) ^ 2) +
      (2 * A ^ 2) * (p2 n (k1 n)) ^ 2 + CkMax * δ ^ 2)
  let pδ : ℝ := 1 - Real.exp (-δ)
  let Elim : ℝ :=
    2 * (A * (2 * A) * pδ ^ 2 + Nα * (2 * A ^ 2) * pδ ^ 2) +
    2 * (A * (|pδ - δ| + (2 * A) * pδ ^ 2) + (2 * A ^ 2) * pδ ^ 2 + CkMax * δ ^ 2)
  have hEn_lim : Tendsto En atTop (𝓝 Elim) := by
    have hdiff : Tendsto (fun n => p2 n (kstep n) - p2 n (k1 n)) atTop (𝓝 0) := by
      simpa using hp2_kstep.sub hp2_k1
    have hsq1 : Tendsto (fun n => (p2 n (k1 n)) ^ 2) atTop (𝓝 (pδ ^ 2)) := hp2_k1.pow 2
    have hsq2 : Tendsto (fun n => (p2 n (kstep n)) ^ 2) atTop (𝓝 (pδ ^ 2)) := hp2_kstep.pow 2
    have habs : Tendsto (fun n => |p2 n (k1 n) - δ|) atTop (𝓝 |pδ - δ|) :=
      (hp2_k1.sub tendsto_const_nhds).abs
    dsimp only [En, Elim]
    have ht1 : Tendsto (fun n => 2 * (A * (p2 n (kstep n) - p2 n (k1 n)) +
        A * (2 * A) * (p2 n (k1 n)) ^ 2 + Nα * (2 * A ^ 2) * (p2 n (kstep n)) ^ 2))
        atTop (𝓝 (2 * (A * 0 + A * (2 * A) * pδ ^ 2 + Nα * (2 * A ^ 2) * pδ ^ 2))) :=
      (((hdiff.const_mul A).add (hsq1.const_mul (A * (2 * A)))).add
        (hsq2.const_mul (Nα * (2 * A ^ 2)))).const_mul 2
    have ht2 : Tendsto (fun n => Nα * (8 * Real.exp (-(4 * (Real.sqrt (Real.log (L n : ℝ)) - 1)))))
        atTop (𝓝 0) := by simpa using hε_lim.const_mul Nα
    have ht3 : Tendsto (fun n => 2 * (A * (|p2 n (k1 n) - δ| + (2 * A) * (p2 n (k1 n)) ^ 2) +
        (2 * A ^ 2) * (p2 n (k1 n)) ^ 2 + CkMax * δ ^ 2))
        atTop (𝓝 (2 * (A * (|pδ - δ| + (2 * A) * pδ ^ 2) +
          (2 * A ^ 2) * pδ ^ 2 + CkMax * δ ^ 2))) :=
      (((habs.add (hsq1.const_mul (2 * A))).const_mul A).add (hsq1.const_mul (2 * A ^ 2))
        |>.add tendsto_const_nhds).const_mul 2
    simpa [mul_zero, zero_add, add_zero] using (ht1.add ht2).add ht3
  have hElim_le : (M : ℝ) * Elim < ε / 2 := by
    have hpδ_nn : 0 ≤ pδ := by
      dsimp only [pδ]; linarith [Real.exp_le_one_iff.2 (neg_nonpos.2 hδ_pos.le)]
    have hpδ_le : pδ ≤ δ := by
      dsimp only [pδ]; linarith [Real.add_one_le_exp (-δ)]
    have habs_le : |pδ - δ| ≤ (1 / 2 : ℝ) * δ ^ 2 := by
      have hlo : 1 - δ ≤ Real.exp (-δ) := by linarith [Real.add_one_le_exp (-δ)]
      have hhi : Real.exp (-δ) ≤ 1 - δ + δ ^ 2 / 2 := by
        have hexp_pos : Real.exp δ ≥ 1 + δ + δ ^ 2 / 2 := by
          have h1 := Real.sum_le_exp_of_nonneg hδ_pos.le 3
          simp [Finset.sum_range_succ, Nat.factorial] at h1
          linarith
        have hpos_e : 0 < Real.exp δ := Real.exp_pos δ
        have hinv : Real.exp (-δ) = (Real.exp δ)⁻¹ := Real.exp_neg δ
        rw [hinv, inv_le_iff_one_le_mul₀ hpos_e]
        have hprod : 1 ≤ (1 - δ + δ ^ 2 / 2) * (1 + δ + δ ^ 2 / 2) := by
          have : (1 - δ + δ ^ 2 / 2) * (1 + δ + δ ^ 2 / 2) = 1 + δ ^ 4 / 4 := by ring
          rw [this]
          have : 0 ≤ δ ^ 4 / 4 := by positivity
          linarith
        have hpos_f : 0 ≤ 1 - δ + δ ^ 2 / 2 := by
          have : 1 - δ + δ ^ 2 / 2 = (δ - 1) ^ 2 / 2 + 1 / 2 := by ring
          rw [this]; positivity
        exact hprod.trans (mul_le_mul_of_nonneg_left hexp_pos hpos_f)
      rw [abs_le]
      dsimp only [pδ]
      constructor <;> linarith
    have hpδ_sq_le : pδ ^ 2 ≤ δ ^ 2 := by nlinarith
    have hElim_le' : Elim ≤ C_quad * δ ^ 2 := by
      dsimp only [Elim, C_quad]
      have hA_nn : 0 ≤ A := by positivity
      have hN_nn : 0 ≤ Nα := by positivity
      have h1 : A * (2 * A) * pδ ^ 2 ≤ A * (2 * A) * δ ^ 2 :=
        mul_le_mul_of_nonneg_left hpδ_sq_le (by positivity)
      have h2 : Nα * (2 * A ^ 2) * pδ ^ 2 ≤ Nα * (2 * A ^ 2) * δ ^ 2 :=
        mul_le_mul_of_nonneg_left hpδ_sq_le (by positivity)
      have h3 : 2 * A * pδ ^ 2 ≤ 2 * A * δ ^ 2 :=
        mul_le_mul_of_nonneg_left hpδ_sq_le (by positivity)
      have h4 : A * (|pδ - δ| + 2 * A * pδ ^ 2) ≤ A * ((1 / 2) * δ ^ 2 + 2 * A * δ ^ 2) :=
        mul_le_mul_of_nonneg_left (by linarith) hA_nn
      have h5 : 2 * A ^ 2 * pδ ^ 2 ≤ 2 * A ^ 2 * δ ^ 2 :=
        mul_le_mul_of_nonneg_left hpδ_sq_le (by positivity)
      linarith
    calc
      (M : ℝ) * Elim ≤ (M : ℝ) * (C_quad * δ ^ 2) :=
        mul_le_mul_of_nonneg_left hElim_le' hM_rpos.le
      _ = t * C_quad * δ := by
        calc
          (M : ℝ) * (C_quad * δ ^ 2) = ((M : ℝ) * δ) * C_quad * δ := by ring
          _ = t * C_quad * δ := by rw [hMδ]
      _ < ε / 2 := hM_bound
  have htot_lim : Tendsto (fun n => (M : ℝ) * En n + 2 * (A * p2 n (krem n)))
      atTop (𝓝 ((M : ℝ) * Elim)) := by
    have h1 := hEn_lim.const_mul (M : ℝ)
    have h2 : Tendsto (fun n => 2 * (A * p2 n (krem n))) atTop (𝓝 0) := by
      simpa using (hp2_krem.const_mul A).const_mul 2
    simpa using h1.add h2
  have hev_lt : ∀ᶠ n in atTop, (M : ℝ) * En n + 2 * (A * p2 n (krem n)) < ε :=
    (tendsto_order.1 htot_lim).2 ε (by linarith)
  have hev_all := (hs_le_kstep.and hmix_ev).and hev_lt
  obtain ⟨N0, hN0⟩ := eventually_atTop.1 hev_all
  refine ⟨N0, fun n hn => ?_⟩
  obtain ⟨⟨hs_le, hmix_n⟩, hlt_n⟩ := hN0 n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)]
  have hstep_all (ρ : Finpartition (univ : Finset α)) :
      ∑ y : SpatialConfig α (L n),
          |∑ x : SpatialConfig α (L n), fiberUnif (L n) ρ x * (P n ^ kstep n) x y -
            ∑ σ : Finpartition (univ : Finset α), K.semigroup δ ρ σ * fiberUnif (L n) σ y| ≤
        En n := by
    have hk_eq : k1 n + s n = kstep n := Nat.sub_add_cancel hs_le
    have hmacro := torus2Disc_macroStep_l1_le (L n) (hmI n) (hc n).1.le (hc n).2 (hc_small n)
      (k1 n) (s n) hδ_pos.le hmix_n ρ
    dsimp only at hmacro
    rw [hk_eq] at hmacro
    refine hmacro.trans ?_
    have hcard_le : (ρ.parts.card : ℝ) ≤ Nα := by
      dsimp only [Nα]
      exact_mod_cast (by simpa using ρ.card_parts_le_card)
    have hch_le : ((ρ.parts.card).choose 2 : ℝ) ≤ A := by
      have : ρ.parts.card ≤ Fintype.card α := by simpa using ρ.card_parts_le_card
      dsimp only [A]
      exact_mod_cast Nat.choose_le_choose 2 this
    have hCk_le :
        (∑ _σ : Finpartition (univ : Finset α),
          (∑ τ : Finpartition (univ : Finset α), |(K.Q ^ 2) ρ τ|) / 2) ≤ CkMax :=
      Finset.single_le_sum (f := fun ρ' => ∑ _σ : Finpartition (univ : Finset α),
        (∑ τ : Finpartition (univ : Finset α), |(K.Q ^ 2) ρ' τ|) / 2)
        (fun ρ' _ => Finset.sum_nonneg fun _ _ =>
          div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by norm_num))
        (Finset.mem_univ ρ)
    have hp_diff_nn : 0 ≤ p2 n (kstep n) - p2 n (k1 n) :=
      sub_nonneg.2 (torus2DiscPairUnifCdf_mono (L n) (hmI n) (hcI n) (Nat.sub_le _ _))
    have hA_nn : 0 ≤ A := by positivity
    have hρc_nn : 0 ≤ ((ρ.parts.card).choose 2 : ℝ) := by positivity
    have hp1_sq : 0 ≤ (p2 n (k1 n)) ^ 2 := sq_nonneg _
    have hp2_sq : 0 ≤ (p2 n (kstep n)) ^ 2 := sq_nonneg _
    have hρ_nn : 0 ≤ (ρ.parts.card : ℝ) := by positivity
    have hsq_le : ((ρ.parts.card).choose 2 : ℝ) ^ 2 ≤ A ^ 2 := by
      rw [sq, sq]; exact mul_le_mul hch_le hch_le hρc_nn hA_nn
    have h1 : ((ρ.parts.card).choose 2 : ℝ) * (p2 n (kstep n) - p2 n (k1 n)) ≤
        A * (p2 n (kstep n) - p2 n (k1 n)) :=
      mul_le_mul_of_nonneg_right hch_le hp_diff_nn
    have h2 : ((ρ.parts.card).choose 2 : ℝ) * (2 * ((ρ.parts.card).choose 2 : ℝ)) *
        (p2 n (k1 n)) ^ 2 ≤ A * (2 * A) * (p2 n (k1 n)) ^ 2 :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul hch_le (mul_le_mul_of_nonneg_left hch_le (by norm_num))
          (mul_nonneg (by norm_num) hρc_nn) hA_nn) hp1_sq
    have h3 : (ρ.parts.card : ℝ) * (2 * ((ρ.parts.card).choose 2 : ℝ) ^ 2) *
        (p2 n (kstep n)) ^ 2 ≤ Nα * (2 * A ^ 2) * (p2 n (kstep n)) ^ 2 :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul hcard_le (mul_le_mul_of_nonneg_left hsq_le (by norm_num))
          (mul_nonneg (by norm_num) (sq_nonneg _)) (hρ_nn.trans hcard_le)) hp2_sq
    have h4 : ((ρ.parts.card).choose 2 : ℝ) *
        (|p2 n (k1 n) - δ| + 2 * ((ρ.parts.card).choose 2 : ℝ) * (p2 n (k1 n)) ^ 2) ≤
        A * (|p2 n (k1 n) - δ| + 2 * A * (p2 n (k1 n)) ^ 2) :=
      mul_le_mul hch_le
        (add_le_add le_rfl (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hch_le (by norm_num)) hp1_sq))
        (add_nonneg (abs_nonneg _) (mul_nonneg (mul_nonneg (by norm_num) hρc_nn) hp1_sq)) hA_nn
    have h5 : 2 * ((ρ.parts.card).choose 2 : ℝ) ^ 2 * (p2 n (k1 n)) ^ 2 ≤
        2 * A ^ 2 * (p2 n (k1 n)) ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq_le (by norm_num)) hp1_sq
    have h6 : (∑ _σ : Finpartition (univ : Finset α),
        (∑ τ : Finpartition (univ : Finset α), |(K.Q ^ 2) ρ τ|) / 2) * δ ^ 2 ≤
        CkMax * δ ^ 2 := mul_le_mul_of_nonneg_right hCk_le (sq_nonneg δ)
    dsimp only [En]
    linarith [h1, h2, h3, h4, h5, h6]
  have hiter := disc_macroStep_iterate_l1_le (P n ^ kstep n)
    (finChain_pow_nonneg (torus2DiscPairwiseChain α (L n) (hmI n) (hc n).1.le (hc_small n))
      (kstep n))
    (finChain_pow_row_sum (torus2DiscPairwiseChain α (L n) (hmI n) (hc n).1.le (hc_small n))
      (kstep n))
    K δ (En n) hδ_pos.le (fiberUnif (L n)) hstep_all M π
  rw [hMδ, ← pow_mul, mul_comm (kstep n) M] at hiter
  have hsplit_k : k n = M * kstep n + krem n := (Nat.div_add_mod (k n) M).symm
  let μM : SpatialConfig α (L n) → ℝ := fun x =>
    ∑ x0 : SpatialConfig α (L n), fiberUnif (L n) π x0 * (P n ^ (M * kstep n)) x0 x
  let νM : SpatialConfig α (L n) → ℝ := fun x =>
    ∑ σ : Finpartition (univ : Finset α), K.semigroup t π σ * fiberUnif (L n) σ x
  have hev_k (y : SpatialConfig α (L n)) :
      ∑ x0 : SpatialConfig α (L n), fiberUnif (L n) π x0 * (P n ^ k n) x0 y =
        ∑ x : SpatialConfig α (L n), μM x * (P n ^ krem n) x y := by
    rw [hsplit_k]
    simp_rw [pow_add, Matrix.mul_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    dsimp only [μM]; rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun x0 _ => by ring
  have htri_rem :
      ∑ y : SpatialConfig α (L n), |∑ x : SpatialConfig α (L n), μM x * (P n ^ krem n) x y - νM y| ≤
        ∑ y : SpatialConfig α (L n),
          |∑ x : SpatialConfig α (L n), μM x * (P n ^ krem n) x y -
            ∑ x : SpatialConfig α (L n), νM x * (P n ^ krem n) x y| +
        ∑ y : SpatialConfig α (L n),
          |∑ x : SpatialConfig α (L n), νM x * (P n ^ krem n) x y - νM y| := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun y _ => abs_sub_le _ _ _
  have hcontr :
      ∑ y : SpatialConfig α (L n),
          |∑ x : SpatialConfig α (L n), μM x * (P n ^ krem n) x y -
            ∑ x : SpatialConfig α (L n), νM x * (P n ^ krem n) x y| ≤
        (M : ℝ) * En n :=
    (stochastic_l1_contraction (P n ^ krem n)
      (finChain_pow_nonneg (torus2DiscPairwiseChain α (L n) (hmI n) (hc n).1.le (hc_small n))
        (krem n))
      (finChain_pow_row_sum (torus2DiscPairwiseChain α (L n) (hmI n) (hc n).1.le (hc_small n))
        (krem n)) μM νM).trans hiter
  have hrem_err :
      ∑ y : SpatialConfig α (L n),
          |∑ x : SpatialConfig α (L n), νM x * (P n ^ krem n) x y - νM y| ≤
        2 * (A * p2 n (krem n)) := by
    have hle_y (y : SpatialConfig α (L n)) :
        |∑ x : SpatialConfig α (L n), νM x * (P n ^ krem n) x y - νM y| ≤
          ∑ σ : Finpartition (univ : Finset α), K.semigroup t π σ *
            |∑ x : SpatialConfig α (L n), fiberUnif (L n) σ x * (P n ^ krem n) x y -
              fiberUnif (L n) σ y| := by
      have hre : ∑ x : SpatialConfig α (L n), νM x * (P n ^ krem n) x y =
          ∑ σ : Finpartition (univ : Finset α), K.semigroup t π σ *
            ∑ x : SpatialConfig α (L n), fiberUnif (L n) σ x * (P n ^ krem n) x y := by
        dsimp only [νM]
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ => by ring
      rw [hre]
      dsimp only [νM]
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [← mul_sub, abs_mul, abs_of_nonneg (K.semigroup_nonneg ht_pos.le π σ)]
    calc
      ∑ y : SpatialConfig α (L n),
          |∑ x : SpatialConfig α (L n), νM x * (P n ^ krem n) x y - νM y|
          ≤ ∑ y : SpatialConfig α (L n), ∑ σ : Finpartition (univ : Finset α),
              K.semigroup t π σ *
                |∑ x : SpatialConfig α (L n), fiberUnif (L n) σ x * (P n ^ krem n) x y -
                  fiberUnif (L n) σ y| := Finset.sum_le_sum fun y _ => hle_y y
      _ = ∑ σ : Finpartition (univ : Finset α), K.semigroup t π σ *
            ∑ y : SpatialConfig α (L n),
              |∑ x : SpatialConfig α (L n), fiberUnif (L n) σ x * (P n ^ krem n) x y -
                fiberUnif (L n) σ y| := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun σ _ => (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ σ : Finpartition (univ : Finset α), K.semigroup t π σ * (2 * (A * p2 n (krem n))) := by
        refine Finset.sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left ?_
          (K.semigroup_nonneg ht_pos.le π σ)
        refine (torus2Disc_l1_zero_step_le (L n) (hmI n) (hc n).1.le (hc n).2 (hc_small n)
          σ (krem n)).trans ?_
        have hch_le : ((σ.parts.card).choose 2 : ℝ) ≤ A := by
          have : σ.parts.card ≤ Fintype.card α := by simpa using σ.card_parts_le_card
          dsimp only [A]
          exact_mod_cast Nat.choose_le_choose 2 this
        have hp_nn : 0 ≤ p2 n (krem n) := torus2DiscPairUnifCdf_nonneg _ _ _ _
        nlinarith
      _ = 2 * (A * p2 n (krem n)) := by
        rw [← Finset.sum_mul, K.semigroup_row_sum, one_mul]
  have hfinal : ∑ y : SpatialConfig α (L n),
      |∑ x0 : SpatialConfig α (L n), fiberUnif (L n) π x0 * (P n ^ k n) x0 y - νM y| ≤
      (M : ℝ) * En n + 2 * (A * p2 n (krem n)) := by
    simp_rw [hev_k]
    linarith
  exact hfinal.trans_lt hlt_n

/-- Source: berestycki2009, sec. 5.4, Thm. 5.8, pp. 143–144. -/
theorem torus2Disc_l1_tendsto_kingman
    (L : ℕ → ℕ) [∀ n, NeZero (L n)] (m c : ℕ → ℝ)
    (hL : Tendsto (fun n => (L n : ℝ)) atTop atTop)
    (hm : ∀ n, 0 < m n ∧ m n ≤ 1 / 2)
    (hc : ∀ n, 0 < c n ∧ c n ≤ 1)
    (hc_small : ∀ n, ((Fintype.card α).choose 2 : ℝ) * c n ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) (π : Finpartition (univ : Finset α)) :
    let h (n : ℕ) := (L n : ℝ) ^ 2 / c n + (L n : ℝ) ^ 2 * Real.log (L n : ℝ) / (Real.pi * m n)
    Tendsto (fun n =>
      ∑ y : SpatialConfig α (L n),
        |∑ x : SpatialConfig α (L n), fiberUnif (L n) π x *
            ((torus2DiscPairwiseChain α (L n) ⟨(hm n).1.le, by linarith [(hm n).2]⟩
              (hc n).1.le (hc_small n)).P ^ ⌊t * h n⌋₊) x y -
          ∑ σ : Finpartition (univ : Finset α),
            (partitionChain α).semigroup t π σ * fiberUnif (L n) σ y|)
      atTop (𝓝 0) := by
  intro h
  have hh_atTop : Tendsto h atTop atTop := by
    have h1 : Tendsto (fun n => (L n : ℝ) ^ 2) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hL
    refine tendsto_atTop_mono' atTop ?_ h1
    filter_upwards [hL.eventually_ge_atTop 2] with n hn
    have hlog : 0 < Real.log (L n : ℝ) := Real.log_pos (by linarith)
    have h1n : (L n : ℝ) ^ 2 ≤ (L n : ℝ) ^ 2 / c n :=
      (le_div_iff₀ (hc n).1).2 (mul_le_of_le_one_right (sq_nonneg _) (hc n).2)
    have h2n : 0 ≤ (L n : ℝ) ^ 2 * Real.log (L n : ℝ) / (Real.pi * m n) :=
      div_nonneg (mul_nonneg (sq_nonneg _) hlog.le) (mul_nonneg Real.pi_pos.le (hm n).1.le)
    dsimp only [h]; linarith
  have hk_ratio : Tendsto (fun n => (⌊t * h n⌋₊ : ℝ) / h n) atTop (𝓝 t) := by
    have hlo : Tendsto (fun n => t - 1 / h n) atTop (𝓝 t) := by
      have h0 : Tendsto (fun n => t - 1 / h n) atTop (𝓝 (t - 0)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hh_atTop)
      rwa [sub_zero] at h0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
    · filter_upwards [hh_atTop.eventually_gt_atTop 0] with n hhn
      have hgt : t * h n - 1 < (⌊t * h n⌋₊ : ℝ) := Nat.sub_one_lt_floor _
      rw [le_div_iff₀ hhn, sub_mul, div_mul_cancel₀ _ hhn.ne']
      linarith
    · filter_upwards [hh_atTop.eventually_gt_atTop 0] with n hhn
      have hle : (⌊t * h n⌋₊ : ℝ) ≤ t * h n := Nat.floor_le (mul_nonneg ht hhn.le)
      rwa [div_le_iff₀ hhn]
  exact torus2Disc_l1_tendsto_kingman_of_ratio L m c hL hm hc hc_small ht
    (fun n => ⌊t * h n⌋₊) hk_ratio π

/-- Source: berestycki2009, sec. 5.4, Thm. 5.8, pp. 143–144. -/
theorem torus2Disc_macroscopic_posTime_l1_tendsto
    (L : ℕ → ℕ) [∀ n, NeZero (L n)] (m c : ℕ → ℝ)
    (hL : Tendsto (fun n => (L n : ℝ)) atTop atTop)
    (hm : ∀ n, 0 < m n ∧ m n ≤ 1 / 2)
    (hc : ∀ n, 0 < c n ∧ c n ≤ 1)
    (hc_small : ∀ n, ((Fintype.card α).choose 2 : ℝ) * c n ≤ 1)
    {c_dist : ℝ} (hc_dist : 0 < c_dist)
    (f : ∀ n, ((⊥ : Finpartition (univ : Finset α)).parts → FiniteTorus 2 (L n)))
    (hf : ∀ a b : (⊥ : Finpartition (univ : Finset α)).parts, a ≠ b →
      ∀ᶠ n in atTop, c_dist * (L n : ℝ) ≤
        (max (torusDist (L n) ((f n a - f n b) 0)) (torusDist (L n) ((f n a - f n b) 1)) : ℝ))
    {t : ℝ} (ht : 0 < t) :
    let h (n : ℕ) := (L n : ℝ) ^ 2 / c n + (L n : ℝ) ^ 2 * Real.log (L n : ℝ) / (Real.pi * m n)
    Tendsto (fun n =>
      ∑ y : SpatialConfig α (L n),
        |((torus2DiscPairwiseChain α (L n) ⟨(hm n).1.le, by linarith [(hm n).2]⟩
            (hc n).1.le (hc_small n)).P ^ ⌊t * h n⌋₊) ⟨⊥, f n⟩ y -
          ∑ σ : Finpartition (univ : Finset α),
            (partitionChain α).semigroup t ⊥ σ * fiberUnif (L n) σ y|)
      atTop (𝓝 0) := by
  intro h
  have hmI : ∀ n, m n ∈ Set.Icc (0 : ℝ) 1 := fun n => ⟨(hm n).1.le, by linarith [(hm n).2]⟩
  have hcI : ∀ n, c n ∈ Set.Icc (0 : ℝ) 1 := fun n => ⟨(hc n).1.le, (hc n).2⟩
  let s (n : ℕ) : ℕ := ⌊(L n : ℝ) ^ 2 * Real.sqrt (Real.log (L n : ℝ)) / m n⌋₊
  let P (n : ℕ) := (torus2DiscPairwiseChain α (L n) (hmI n) (hc n).1.le (hc_small n)).P
  have hlog_atTop : Tendsto (fun n => Real.log (L n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp hL
  have hsqrt_atTop : Tendsto (fun n => Real.sqrt (Real.log (L n : ℝ))) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp hlog_atTop
  have hh_atTop : Tendsto h atTop atTop := by
    have h1 : Tendsto (fun n => (L n : ℝ) ^ 2) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hL
    refine tendsto_atTop_mono' atTop ?_ h1
    filter_upwards [hL.eventually_ge_atTop 2] with n hn
    have hlog : 0 < Real.log (L n : ℝ) := Real.log_pos (by linarith)
    have h1n : (L n : ℝ) ^ 2 ≤ (L n : ℝ) ^ 2 / c n :=
      (le_div_iff₀ (hc n).1).2 (mul_le_of_le_one_right (sq_nonneg _) (hc n).2)
    have h2n : 0 ≤ (L n : ℝ) ^ 2 * Real.log (L n : ℝ) / (Real.pi * m n) :=
      div_nonneg (mul_nonneg (sq_nonneg _) hlog.le) (mul_nonneg Real.pi_pos.le (hm n).1.le)
    dsimp only [h]; linarith
  have hs_ratio_0 : Tendsto (fun n => (s n : ℝ) / h n) atTop (𝓝 0) := by
    have hlim_rhs : Tendsto (fun n => Real.pi / Real.sqrt (Real.log (L n : ℝ))) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using
        (tendsto_const_nhds (x := Real.pi)).mul hsqrt_atTop.inv_tendsto_atTop
    refine squeeze_zero' ?_ ?_ hlim_rhs
    · filter_upwards [hh_atTop.eventually_gt_atTop 0] with n hhn
      exact div_nonneg (Nat.cast_nonneg _) hhn.le
    · filter_upwards [hL.eventually_gt_atTop 2] with n hn
      have hLpos : (0 : ℝ) < (L n : ℝ) := by linarith
      have hlog : 0 < Real.log (L n : ℝ) := Real.log_pos (by linarith)
      have hsq : 0 < Real.sqrt (Real.log (L n : ℝ)) := Real.sqrt_pos.2 hlog
      have hsn_le : (s n : ℝ) ≤ (L n : ℝ) ^ 2 * Real.sqrt (Real.log (L n : ℝ)) / m n :=
        Nat.floor_le (div_nonneg (mul_nonneg (sq_nonneg _) hsq.le) (hm n).1.le)
      have hh_ge : (L n : ℝ) ^ 2 * Real.log (L n : ℝ) / (Real.pi * m n) ≤ h n := by
        dsimp only [h]
        have h1 : 0 ≤ (L n : ℝ) ^ 2 / c n := div_nonneg (sq_nonneg _) (hc n).1.le
        linarith
      have hterm_pos : 0 < (L n : ℝ) ^ 2 * Real.log (L n : ℝ) / (Real.pi * m n) :=
        div_pos (mul_pos (sq_pos_of_pos hLpos) hlog) (mul_pos Real.pi_pos (hm n).1)
      have hquot : ((L n : ℝ) ^ 2 * Real.sqrt (Real.log (L n : ℝ)) / m n) /
          ((L n : ℝ) ^ 2 * Real.log (L n : ℝ) / (Real.pi * m n)) =
          Real.pi / Real.sqrt (Real.log (L n : ℝ)) := by
        have hsq2 : Real.sqrt (Real.log (L n : ℝ)) * Real.sqrt (Real.log (L n : ℝ)) =
            Real.log (L n : ℝ) := Real.mul_self_sqrt hlog.le
        have hm0' : m n ≠ 0 := (hm n).1.ne'
        have hL20 : (L n : ℝ) ^ 2 ≠ 0 := (sq_pos_of_pos hLpos).ne'
        field_simp [hm0', hL20, hsq.ne', Real.pi_pos.ne']
        nlinarith [hsq2]
      calc
        (s n : ℝ) / h n ≤ ((L n : ℝ) ^ 2 * Real.sqrt (Real.log (L n : ℝ)) / m n) / h n :=
          div_le_div_of_nonneg_right hsn_le (hterm_pos.trans_le hh_ge).le
        _ ≤ ((L n : ℝ) ^ 2 * Real.sqrt (Real.log (L n : ℝ)) / m n) /
              ((L n : ℝ) ^ 2 * Real.log (L n : ℝ) / (Real.pi * m n)) :=
          div_le_div_of_nonneg_left (div_nonneg (mul_nonneg (sq_nonneg _) hsq.le) (hm n).1.le)
            hterm_pos hh_ge
        _ = Real.pi / Real.sqrt (Real.log (L n : ℝ)) := hquot
  have hk_ratio : Tendsto (fun n => (⌊t * h n⌋₊ : ℝ) / h n) atTop (𝓝 t) := by
    have hlo : Tendsto (fun n => t - 1 / h n) atTop (𝓝 t) := by
      have h0 : Tendsto (fun n => t - 1 / h n) atTop (𝓝 (t - 0)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hh_atTop)
      rwa [sub_zero] at h0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
    · filter_upwards [hh_atTop.eventually_gt_atTop 0] with n hhn
      have hgt : t * h n - 1 < (⌊t * h n⌋₊ : ℝ) := Nat.sub_one_lt_floor _
      rw [le_div_iff₀ hhn, sub_mul, div_mul_cancel₀ _ hhn.ne']
      linarith
    · filter_upwards [hh_atTop.eventually_gt_atTop 0] with n hhn
      have hle : (⌊t * h n⌋₊ : ℝ) ≤ t * h n := Nat.floor_le (mul_nonneg ht.le hhn.le)
      rwa [div_le_iff₀ hhn]
  have hs_le_k : ∀ᶠ n in atTop, s n ≤ ⌊t * h n⌋₊ := by
    filter_upwards [hh_atTop.eventually_gt_atTop 0,
      (tendsto_order.1 hk_ratio).1 (t / 2) (by linarith),
      (tendsto_order.1 hs_ratio_0).2 (t / 2) (by linarith)] with n hhn hk' hs'
    have h1 : (s n : ℝ) < (t / 2) * h n := (div_lt_iff₀ hhn).1 hs'
    have h2 : (t / 2) * h n < (⌊t * h n⌋₊ : ℝ) := (lt_div_iff₀ hhn).1 hk'
    exact_mod_cast (h1.trans h2).le
  have hk_sub_lim : Tendsto (fun n => ((⌊t * h n⌋₊ - s n : ℕ) : ℝ) / h n) atTop (𝓝 t) := by
    have h0 : Tendsto (fun n => (⌊t * h n⌋₊ : ℝ) / h n - (s n : ℝ) / h n) atTop (𝓝 (t - 0)) :=
      hk_ratio.sub hs_ratio_0
    rw [sub_zero] at h0
    refine h0.congr' ?_
    filter_upwards [hs_le_k] with n hle
    rw [Nat.cast_sub hle, sub_div]
  have hmain := torus2Disc_l1_tendsto_kingman_of_ratio L m c hL hm hc hc_small ht.le
    (fun n => ⌊t * h n⌋₊ - s n) hk_sub_lim ⊥
  have hexit_lim : Tendsto (fun n =>
      (1 / 2 : ℝ) * ∑ a : (⊥ : Finpartition (univ : Finset α)).parts,
        ∑ b ∈ (Finset.univ : Finset (⊥ : Finpartition (univ : Finset α)).parts).erase a,
          torus2DiscPairCdf (L n) (hmI n) (hcI n) (s n) (f n b - f n a)) atTop (𝓝 0) := by
    have hpair (a : (⊥ : Finpartition (univ : Finset α)).parts)
        (b : (⊥ : Finpartition (univ : Finset α)).parts) (hab : a ≠ b) :
        Tendsto (fun n => torus2DiscPairCdf (L n) (hmI n) (hcI n) (s n) (f n b - f n a))
          atTop (𝓝 0) :=
      torus2DiscPair_macroscopic_shortTime_tendsto_zero L m c hL hm hc hc_dist
        (fun n => f n b - f n a) (hf b a hab.symm)
    have hsum : Tendsto (fun n =>
        ∑ a : (⊥ : Finpartition (univ : Finset α)).parts,
          ∑ b ∈ (Finset.univ : Finset (⊥ : Finpartition (univ : Finset α)).parts).erase a,
            torus2DiscPairCdf (L n) (hmI n) (hcI n) (s n) (f n b - f n a)) atTop (𝓝 0) := by
      have h0 := tendsto_finsetSum
        (Finset.univ : Finset (⊥ : Finpartition (univ : Finset α)).parts)
        fun a _ => tendsto_finsetSum ((Finset.univ : Finset _).erase a)
          fun b hb => hpair a b (Finset.ne_of_mem_erase hb).symm
      simpa using h0
    simpa using hsum.const_mul (1 / 2 : ℝ)
  have hmix_ev : ∀ᶠ n in atTop,
      ∀ z : FiniteTorus 2 (L n),
        ∑ w : FiniteTorus 2 (L n),
          |((torusMigration two_pos_pw (m n) (hmI n) (L := L n)).P ^ s n) z w -
            ((L n : ℝ) ^ 2)⁻¹| ≤
          8 * Real.exp (-(4 * (Real.sqrt (Real.log (L n : ℝ)) - 1))) := by
    filter_upwards [hL.eventually_ge_atTop 2, hsqrt_atTop.eventually_ge_atTop (Real.log 4 + 2)]
      with n hnL hsq_ge z
    have hL2pos : (0 : ℝ) < (L n : ℝ) ^ 2 := by positivity
    have hsn_gt : (L n : ℝ) ^ 2 * Real.sqrt (Real.log (L n : ℝ)) / m n - 1 < (s n : ℝ) :=
      Nat.sub_one_lt_floor _
    have hm_s_ge : Real.sqrt (Real.log (L n : ℝ)) - 1 ≤ m n * (s n : ℝ) / (L n : ℝ) ^ 2 := by
      have h1 : (L n : ℝ) ^ 2 * Real.sqrt (Real.log (L n : ℝ)) - m n < m n * (s n : ℝ) := by
        have := mul_lt_mul_of_pos_left hsn_gt (hm n).1
        rw [mul_sub, mul_div_cancel₀ _ (hm n).1.ne', mul_one] at this
        exact this
      have h2 : m n ≤ (L n : ℝ) ^ 2 := by
        have : (1 : ℝ) ≤ (L n : ℝ) ^ 2 := by nlinarith
        linarith [(hm n).2]
      rw [le_div_iff₀ hL2pos]
      nlinarith
    have hstep : Real.log 4 ≤ 8 * m n * (s n : ℝ) / (L n : ℝ) ^ 2 := by
      have h8 : 8 * (m n * (s n : ℝ) / (L n : ℝ) ^ 2) = 8 * m n * (s n : ℝ) / (L n : ℝ) ^ 2 := by
        ring
      rw [← h8]
      have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
      linarith
    have htv := torus2_discrete_rw_tv_mixing_le (L n) (hm n).1 (hm n).2 (s n) hstep z
    have hexp_le : Real.exp (-(4 * m n * (s n : ℝ) / (L n : ℝ) ^ 2)) ≤
        Real.exp (-(4 * (Real.sqrt (Real.log (L n : ℝ)) - 1))) := by
      refine Real.exp_le_exp.2 ?_
      have h4 : 4 * (m n * (s n : ℝ) / (L n : ℝ) ^ 2) = 4 * m n * (s n : ℝ) / (L n : ℝ) ^ 2 := by
        ring
      linarith
    have htv2 : ∑ w : FiniteTorus 2 (L n),
        |((torusMigration two_pos_pw (m n) (hmI n) (L := L n)).P ^ s n) z w -
          ((L n : ℝ) ^ 2)⁻¹| ≤
        8 * Real.exp (-(4 * m n * (s n : ℝ) / (L n : ℝ) ^ 2)) := by
      dsimp only at htv; linarith
    exact htv2.trans (mul_le_mul_of_nonneg_left hexp_le (by norm_num))
  have hε_lim : Tendsto (fun n =>
      ((⊥ : Finpartition (univ : Finset α)).parts.card : ℝ) *
        (8 * Real.exp (-(4 * (Real.sqrt (Real.log (L n : ℝ)) - 1))))) atTop (𝓝 0) := by
    have hneg : Tendsto (fun n => -(4 * (Real.sqrt (Real.log (L n : ℝ)) - 1))) atTop atBot := by
      refine tendsto_neg_atTop_atBot.comp ?_
      exact (tendsto_atTop_add_const_right atTop (-1) hsqrt_atTop).const_mul_atTop (by norm_num)
    simpa using ((Real.tendsto_exp_atBot.comp hneg).const_mul 8).const_mul
      ((⊥ : Finpartition (univ : Finset α)).parts.card : ℝ)
  have hrhs_lim : Tendsto (fun n =>
      (2 * ((1 / 2 : ℝ) * ∑ a : (⊥ : Finpartition (univ : Finset α)).parts,
        ∑ b ∈ (Finset.univ : Finset (⊥ : Finpartition (univ : Finset α)).parts).erase a,
          torus2DiscPairCdf (L n) (hmI n) (hcI n) (s n) (f n b - f n a)) +
        ((⊥ : Finpartition (univ : Finset α)).parts.card : ℝ) *
          (8 * Real.exp (-(4 * (Real.sqrt (Real.log (L n : ℝ)) - 1))))) +
      ∑ y : SpatialConfig α (L n),
        |∑ x : SpatialConfig α (L n), fiberUnif (L n) ⊥ x * (P n ^ (⌊t * h n⌋₊ - s n)) x y -
          ∑ σ : Finpartition (univ : Finset α),
            (partitionChain α).semigroup t ⊥ σ * fiberUnif (L n) σ y|) atTop (𝓝 0) := by
    simpa using ((hexit_lim.const_mul 2).add hε_lim).add hmain
  refine squeeze_zero' (Eventually.of_forall fun _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
    ?_ hrhs_lim
  filter_upwards [hs_le_k, hmix_ev] with n hle hmix_n
  have hk_eq : ⌊t * h n⌋₊ = s n + (⌊t * h n⌋₊ - s n) := (Nat.add_sub_of_le hle).symm
  have hsplit_p (y : SpatialConfig α (L n)) :
      (P n ^ ⌊t * h n⌋₊) ⟨⊥, f n⟩ y =
        ∑ x : SpatialConfig α (L n), (P n ^ s n) ⟨⊥, f n⟩ x * (P n ^ (⌊t * h n⌋₊ - s n)) x y := by
    conv_lhs => rw [hk_eq]
    rw [pow_add, Matrix.mul_apply]
  rw [Finset.sum_congr rfl fun y _ => by rw [hsplit_p y]]
  have htri :
      ∑ y : SpatialConfig α (L n),
          |∑ x : SpatialConfig α (L n), (P n ^ s n) ⟨⊥, f n⟩ x * (P n ^ (⌊t * h n⌋₊ - s n)) x y -
            ∑ σ : Finpartition (univ : Finset α),
              (partitionChain α).semigroup t ⊥ σ * fiberUnif (L n) σ y| ≤
        ∑ y : SpatialConfig α (L n),
          |∑ x : SpatialConfig α (L n), (P n ^ s n) ⟨⊥, f n⟩ x * (P n ^ (⌊t * h n⌋₊ - s n)) x y -
            ∑ x : SpatialConfig α (L n), fiberUnif (L n) ⊥ x * (P n ^ (⌊t * h n⌋₊ - s n)) x y| +
        ∑ y : SpatialConfig α (L n),
          |∑ x : SpatialConfig α (L n), fiberUnif (L n) ⊥ x * (P n ^ (⌊t * h n⌋₊ - s n)) x y -
            ∑ σ : Finpartition (univ : Finset α),
              (partitionChain α).semigroup t ⊥ σ * fiberUnif (L n) σ y| := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun y _ => abs_sub_le _ _ _
  refine htri.trans (add_le_add ?_ le_rfl)
  have hcontr := stochastic_l1_contraction (P n ^ (⌊t * h n⌋₊ - s n))
    (finChain_pow_nonneg (torus2DiscPairwiseChain α (L n) (hmI n) (hc n).1.le (hc_small n)) _)
    (finChain_pow_row_sum (torus2DiscPairwiseChain α (L n) (hmI n) (hc n).1.le (hc_small n)) _)
    (fun x => (P n ^ s n) ⟨⊥, f n⟩ x) (fiberUnif (L n) ⊥)
  refine hcontr.trans ?_
  have hpm := torus2Disc_point_mixing_le (L n) (hmI n) (hc n).1.le (hc_small n) (s n)
    hmix_n ⟨⊥, f n⟩
  refine hpm.trans (add_le_add ?_ le_rfl)
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have hsame : ∑ g : (⊥ : Finpartition (univ : Finset α)).parts → FiniteTorus 2 (L n),
      (P n ^ s n) ⟨⊥, f n⟩ ⟨⊥, g⟩ =
      ∑ g : (⊥ : Finpartition (univ : Finset α)).parts → FiniteTorus 2 (L n),
        (torus2DiscFiberOp (L n) (hmI n) (c n) ⊥ ^ s n) (f n) g :=
    Finset.sum_congr rfl fun g _ =>
      torus2DiscPairwiseChain_pow_same_part (L n) (hmI n) (hc n).1.le (hc_small n) (s n) ⊥ (f n) g
  rw [hsame]
  exact torus2Disc_exit_from_det_le (L n) (hmI n) (hc n).1.le (hc n).2 (hc_small n) (s n) ⊥ (f n)

end DiscreteLimitL1

end


section

open Finset Filter Topology MeasureTheory Rhone.MarkovChain External.RandomTrees.Skorokhod
open Rhone.Coalescent.SteppingStoneIBD Rhone.Coalescent.Torus2DFourierGreen
open scoped ENNReal

section DiscreteSpatialFDDJ1

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Source: berestycki2009, sec. 5.4, Thm. 5.8, pp. 143–144. -/
noncomputable def condDiscSpatialMass {L : ℕ} [NeZero L]
    (C : FinChain (SpatialConfig α L)) (μ0 : SpatialConfig α L → ℝ) :
    {m : ℕ} → (Fin (m + 1) → ℕ) → (Fin (m + 1) → Finpartition (univ : Finset α)) →
      SpatialConfig α L → ℝ
  | 0, k, y, x =>
    if x.1 = y 0 then ∑ x0 : SpatialConfig α L, μ0 x0 * C.stepN (k 0) x0 x else 0
  | m + 1, k, y, x =>
    if x.1 = y (Fin.last (m + 1)) then
      ∑ xprev : SpatialConfig α L,
        condDiscSpatialMass C μ0 (fun i => k i.castSucc) (fun i => y i.castSucc) xprev *
          C.stepN (k (Fin.last (m + 1)) - k (Fin.last m).castSucc) xprev x
    else 0

private theorem chainProd_snoc {S : Type*} {m : ℕ} (P : Fin (m + 2) → Matrix S S ℝ)
    (x0 : S) (z : Fin (m + 2) → S) :
    chainProd P x0 z =
      chainProd (fun i : Fin (m + 1) => P i.castSucc) x0 (fun i => z i.castSucc) *
        P (Fin.last (m + 1)) (z (Fin.last m).castSucc) (z (Fin.last (m + 1))) := by
  unfold chainProd
  rw [Fin.prod_univ_castSucc]
  congr 1
  · refine Finset.prod_congr rfl fun i _ => ?_
    congr 1
    cases i using Fin.cases with
    | zero => rfl
    | succ j =>
      have h1 : (j.succ : Fin (m + 1)).castSucc.castSucc = j.castSucc.castSucc.succ := by
        ext; simp
      have h2 : (j.succ : Fin (m + 1)).castSucc = j.castSucc.succ := by ext; simp
      rw [h1, h2, Fin.cons_succ, Fin.cons_succ]

private theorem kingman_fddMass_one {S : Type*} [Fintype S] [DecidableEq S]
    (R : RateChain S) (x0 : S) (t : Fin 1 → ℝ) (y : Fin 1 → S) :
    R.fddMass x0 t y = R.semigroup (t 0) x0 (y 0) := by
  simp [RateChain.fddMass]

private theorem kingman_fddMass_snoc {S : Type*} [Fintype S] [DecidableEq S]
    (R : RateChain S) (x0 : S) {m : ℕ} (t : Fin (m + 2) → ℝ) (y : Fin (m + 2) → S) :
    R.fddMass x0 t y =
      R.fddMass x0 (fun i => t i.castSucc) (fun i => y i.castSucc) *
        R.semigroup (t (Fin.last (m + 1)) - t (Fin.last m).castSucc)
          (y (Fin.last m).castSucc) (y (Fin.last (m + 1))) := by
  simp only [RateChain.fddMass]
  rw [Fin.prod_univ_castSucc]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  cases i using Fin.cases with
  | zero => rfl
  | succ j =>
    have h1 : (j.succ : Fin (m + 1)).castSucc.castSucc = j.castSucc.castSucc.succ := by
      ext; simp
    have h2 : (j.succ : Fin (m + 1)).castSucc = j.castSucc.succ := by ext; simp
    rw [h1, h2, Fin.cons_succ, Fin.cons_succ, Fin.cons_succ, Fin.cons_succ]

theorem condDiscSpatialMass_eq_sum {L : ℕ} [NeZero L]
    (C : FinChain (SpatialConfig α L)) (μ0 : SpatialConfig α L → ℝ) :
    ∀ {m : ℕ} (k : Fin (m + 1) → ℕ) (y : Fin (m + 1) → Finpartition (univ : Finset α))
      (x : SpatialConfig α L),
      condDiscSpatialMass C μ0 k y x =
        ∑ x0 : SpatialConfig α L, μ0 x0 *
          ∑ z : Fin (m + 1) → SpatialConfig α L with
              ((∀ i, (z i).1 = y i) ∧ z (Fin.last m) = x),
            chainProd (fun i => C.stepN (k i - (Fin.cons 0 k : Fin (m + 2) → ℕ) i.castSucc))
              x0 z := by
  intro m
  induction m with
  | zero =>
    intro k y x
    dsimp [condDiscSpatialMass]
    by_cases hx : x.1 = y 0
    · rw [ite_eq_left hx]
      refine Finset.sum_congr rfl fun x0 _ => ?_
      congr 1
      let z0 : Fin 1 → SpatialConfig α L := fun _ => x
      have hmem : z0 ∈ Finset.univ.filter
          (fun z : Fin 1 → SpatialConfig α L => (∀ i, (z i).1 = y i) ∧ z (Fin.last 0) = x) := by
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, fun i => ?_, rfl⟩
        rw [Fin.eq_zero i]; exact hx
      rw [Finset.sum_eq_single z0]
      · simp [chainProd, z0]
      · intro z hz hne
        exfalso
        apply hne
        funext i
        rw [Fin.eq_zero i]
        exact (Finset.mem_filter.1 hz).2.2
      · intro hnot; exact (hnot hmem).elim
    · rw [ite_eq_right hx]
      symm
      refine Finset.sum_eq_zero fun x0 _ =>
        mul_eq_zero_of_right _ (Finset.sum_eq_zero fun z hz => ?_)
      exfalso
      have ⟨h1, h2⟩ := (Finset.mem_filter.1 hz).2
      have h0 : z 0 = x := h2
      exact hx (h0 ▸ h1 0)
  | succ m ih =>
    intro k y x
    dsimp [condDiscSpatialMass]
    let k' : Fin (m + 1) → ℕ := fun i => k i.castSucc
    let y' : Fin (m + 1) → Finpartition (univ : Finset α) := fun i => y i.castSucc
    by_cases hx : x.1 = y (Fin.last (m + 1))
    · rw [ite_eq_left hx]
      have hih_sum :
          ∑ xprev : SpatialConfig α L,
              condDiscSpatialMass C μ0 k' y' xprev *
                C.stepN (k (Fin.last (m + 1)) - k (Fin.last m).castSucc) xprev x =
            ∑ xprev : SpatialConfig α L,
              ∑ x0 : SpatialConfig α L,
                μ0 x0 *
                  (∑ z' : Fin (m + 1) → SpatialConfig α L with
                      ((∀ i, (z' i).1 = y' i) ∧ z' (Fin.last m) = xprev),
                    chainProd (fun i =>
                      C.stepN (k' i - (Fin.cons 0 k' : Fin (m + 2) → ℕ) i.castSucc)) x0 z') *
                  C.stepN (k (Fin.last (m + 1)) - k (Fin.last m).castSucc) xprev x := by
        refine Finset.sum_congr rfl fun xprev _ => ?_
        rw [ih k' y' xprev, Finset.sum_mul]
      rw [hih_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x0 _ => ?_
      have hpull :
          ∑ xprev : SpatialConfig α L,
              μ0 x0 *
                (∑ z' : Fin (m + 1) → SpatialConfig α L with
                    ((∀ i, (z' i).1 = y' i) ∧ z' (Fin.last m) = xprev),
                  chainProd (fun i =>
                    C.stepN (k' i - (Fin.cons 0 k' : Fin (m + 2) → ℕ) i.castSucc)) x0 z') *
                C.stepN (k (Fin.last (m + 1)) - k (Fin.last m).castSucc) xprev x =
            μ0 x0 *
              ∑ xprev : SpatialConfig α L,
                ∑ z' : Fin (m + 1) → SpatialConfig α L with
                    ((∀ i, (z' i).1 = y' i) ∧ z' (Fin.last m) = xprev),
                  chainProd (fun i =>
                    C.stepN (k' i - (Fin.cons 0 k' : Fin (m + 2) → ℕ) i.castSucc)) x0 z' *
                    C.stepN (k (Fin.last (m + 1)) - k (Fin.last m).castSucc) xprev x := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun xprev _ => ?_
        rw [mul_assoc, Finset.sum_mul]
      rw [hpull]
      congr 1
      let S1 : Finset (Fin (m + 1) → SpatialConfig α L) :=
        Finset.univ.filter fun z' => ∀ i, (z' i).1 = y' i
      have hfib :
          ∑ xprev : SpatialConfig α L,
              ∑ z' : Fin (m + 1) → SpatialConfig α L with
                  ((∀ i, (z' i).1 = y' i) ∧ z' (Fin.last m) = xprev),
                chainProd (fun i =>
                  C.stepN (k' i - (Fin.cons 0 k' : Fin (m + 2) → ℕ) i.castSucc)) x0 z' *
                  C.stepN (k (Fin.last (m + 1)) - k (Fin.last m).castSucc) xprev x =
            ∑ z' ∈ S1,
              chainProd (fun i =>
                C.stepN (k' i - (Fin.cons 0 k' : Fin (m + 2) → ℕ) i.castSucc)) x0 z' *
                C.stepN (k (Fin.last (m + 1)) - k (Fin.last m).castSucc) (z' (Fin.last m)) x := by
        have h1 : ∀ xprev : SpatialConfig α L,
            ∑ z' : Fin (m + 1) → SpatialConfig α L with
                ((∀ i, (z' i).1 = y' i) ∧ z' (Fin.last m) = xprev),
              chainProd (fun i =>
                C.stepN (k' i - (Fin.cons 0 k' : Fin (m + 2) → ℕ) i.castSucc)) x0 z' *
                C.stepN (k (Fin.last (m + 1)) - k (Fin.last m).castSucc) xprev x =
            ∑ z' ∈ S1, if z' (Fin.last m) = xprev then
              chainProd (fun i =>
                C.stepN (k' i - (Fin.cons 0 k' : Fin (m + 2) → ℕ) i.castSucc)) x0 z' *
                C.stepN (k (Fin.last (m + 1)) - k (Fin.last m).castSucc) (z' (Fin.last m)) x
            else 0 := by
          intro xprev
          rw [← Finset.sum_filter]
          refine Finset.sum_congr (by ext z'; simp [S1]) fun z' hz' => ?_
          rw [(Finset.mem_filter.1 hz').2]
        simp_rw [h1]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z' _ => by simp
      rw [hfib]
      let S2 : Finset (Fin (m + 2) → SpatialConfig α L) :=
        Finset.univ.filter fun z => (∀ i, (z i).1 = y i) ∧ z (Fin.last (m + 1)) = x
      refine Finset.sum_bij (fun z' _ => Fin.snoc z' x) ?_ ?_ ?_ ?_
      · intro z' hz'
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, fun i => ?_, by simp [Fin.snoc_last]⟩
        cases i using Fin.lastCases with
        | last => rw [Fin.snoc_last]; exact hx
        | cast j => rw [Fin.snoc_castSucc]; exact (Finset.mem_filter.1 hz').2 j
      · intro z1 _ z2 _ heq
        funext j
        have := congrFun heq j.castSucc
        simpa [Fin.snoc_castSucc] using this
      · intro z hz
        have ⟨hz1, hz2⟩ := (Finset.mem_filter.1 hz).2
        refine ⟨fun i => z i.castSucc, Finset.mem_filter.2 ⟨Finset.mem_univ _, fun i => hz1 _⟩, ?_⟩
        funext i
        cases i using Fin.lastCases with
        | last => rw [Fin.snoc_last, hz2]
        | cast j => rw [Fin.snoc_castSucc]
      · intro z' _
        rw [chainProd_snoc]
        have hcast_eq :
            (fun i : Fin (m + 1) => (Fin.snoc z' x : Fin (m + 2) → SpatialConfig α L) i.castSucc) =
              z' := by
          funext i; simp [Fin.snoc_castSucc]
        have hfun_eq :
            (fun i : Fin (m + 1) =>
              C.stepN (k i.castSucc - (Fin.cons 0 k : Fin (m + 3) → ℕ) i.castSucc.castSucc)) =
            (fun i : Fin (m + 1) =>
              C.stepN (k' i - (Fin.cons 0 k' : Fin (m + 2) → ℕ) i.castSucc)) := by
          funext i
          cases i using Fin.cases with
          | zero => rfl
          | succ j =>
            have h1 : (j.succ : Fin (m + 1)).castSucc.castSucc = j.castSucc.castSucc.succ := by
              ext; simp
            have h2 : (j.succ : Fin (m + 1)).castSucc = j.castSucc.succ := by ext; simp
            dsimp only [k']
            rw [h1, h2, Fin.cons_succ, Fin.cons_succ]
        have hlast_sub :
            k (Fin.last (m + 1)) - (Fin.cons 0 k : Fin (m + 3) → ℕ) (Fin.last (m + 1)).castSucc =
              k (Fin.last (m + 1)) - k (Fin.last m).castSucc := by
          have hlast : (Fin.last (m + 1)).castSucc = (Fin.last m).castSucc.succ := by ext; simp
          rw [hlast, Fin.cons_succ]
        rw [hcast_eq, hfun_eq, hlast_sub, Fin.snoc_castSucc, Fin.snoc_last]
    · rw [ite_eq_right hx]
      symm
      refine Finset.sum_eq_zero fun x0 _ =>
        mul_eq_zero_of_right _ (Finset.sum_eq_zero fun z hz => ?_)
      exfalso
      have ⟨h1, h2⟩ := (Finset.mem_filter.1 hz).2
      exact hx (h2 ▸ h1 (Fin.last (m + 1)))

theorem sum_condDiscSpatialMass_eq_fddMass {L : ℕ} [NeZero L]
    (C : FinChain (SpatialConfig α L)) (μ0 : SpatialConfig α L → ℝ)
    {m : ℕ} (k : Fin (m + 1) → ℕ) (y : Fin (m + 1) → Finpartition (univ : Finset α)) :
    ∑ x : SpatialConfig α L, condDiscSpatialMass C μ0 k y x =
      ∑ x0 : SpatialConfig α L, μ0 x0 *
        ∑ z : Fin (m + 1) → SpatialConfig α L with (∀ i, (z i).1 = y i),
          chainProd
            (fun i => C.stepN (k i - (Fin.cons 0 k : Fin (m + 2) → ℕ) i.castSucc)) x0 z := by
  simp_rw [condDiscSpatialMass_eq_sum C μ0 k y]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x0 _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  let S : Finset (Fin (m + 1) → SpatialConfig α L) := Finset.univ.filter fun z => ∀ i, (z i).1 = y i
  have h1 (x : SpatialConfig α L) :
      ∑ z : Fin (m + 1) → SpatialConfig α L with ((∀ i, (z i).1 = y i) ∧ z (Fin.last m) = x),
        chainProd (fun i => C.stepN (k i - (Fin.cons 0 k : Fin (m + 2) → ℕ) i.castSucc)) x0 z =
      ∑ z ∈ S, if z (Fin.last m) = x then
        chainProd (fun i => C.stepN (k i - (Fin.cons 0 k : Fin (m + 2) → ℕ) i.castSucc)) x0 z
      else 0 := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr (by ext z; simp [S]) (fun _ _ => rfl)
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => by simp

/-- Source: berestycki2009, sec. 5.4, Thm. 5.8, pp. 143–144. -/
theorem condDiscSpatialMass_l1_tendsto_of_init
    (L : ℕ → ℕ) [∀ n, NeZero (L n)]
    (C : ∀ n, FinChain (SpatialConfig α (L n))) (h : ℕ → ℝ)
    (hh : Tendsto h atTop atTop)
    (hl1_unif : ∀ {t : ℝ}, 0 ≤ t → ∀ (π : Finpartition (univ : Finset α)) (k : ℕ → ℕ),
      Tendsto (fun n => (k n : ℝ) / h n) atTop (𝓝 t) →
      Tendsto (fun n =>
        ∑ y : SpatialConfig α (L n),
          |∑ x : SpatialConfig α (L n), fiberUnif (L n) π x * (C n).stepN (k n) x y -
            ∑ σ : Finpartition (univ : Finset α),
              (partitionChain α).semigroup t π σ * fiberUnif (L n) σ y|)
        atTop (𝓝 0))
    (μ0 : ∀ n, SpatialConfig α (L n) → ℝ) :
    ∀ {m : ℕ} (t : Fin (m + 1) → ℝ), Monotone t → (∀ i, 0 ≤ t i) →
      Tendsto (fun n =>
        ∑ y : SpatialConfig α (L n),
          |∑ x : SpatialConfig α (L n), μ0 n x * (C n).stepN ⌊t 0 * h n⌋₊ x y -
            ∑ σ : Finpartition (univ : Finset α),
              (partitionChain α).semigroup (t 0) ⊥ σ * fiberUnif (L n) σ y|)
        atTop (𝓝 0) →
      ∀ (y : Fin (m + 1) → Finpartition (univ : Finset α)),
        Tendsto (fun n =>
          ∑ x : SpatialConfig α (L n),
            |condDiscSpatialMass (C n) (μ0 n) (fun i => ⌊t i * h n⌋₊) y x -
              (partitionChain α).fddMass ⊥ t y * fiberUnif (L n) (y (Fin.last m)) x|)
          atTop (𝓝 0) := by
  intro m
  induction m with
  | zero =>
    intro t _ _ hμ0_t0 y
    refine squeeze_zero' (Eventually.of_forall fun _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
      (Eventually.of_forall fun n => ?_) hμ0_t0
    refine Finset.sum_le_sum fun x _ => ?_
    dsimp [condDiscSpatialMass]
    by_cases hx : x.1 = y 0
    · rw [ite_eq_left hx]
      have hsum_σ : ∑ σ : Finpartition (univ : Finset α),
          (partitionChain α).semigroup (t 0) ⊥ σ * fiberUnif (L n) σ x =
        (partitionChain α).fddMass ⊥ t y * fiberUnif (L n) (y 0) x := by
        rw [Finset.sum_eq_single (y 0)]
        · rw [kingman_fddMass_one]
        · intro σ _ hσ; rw [fiberUnif, ite_eq_right (hx.symm ▸ hσ.symm), mul_zero]
        · intro hnot; exact (hnot (Finset.mem_univ _)).elim
      rw [hsum_σ]
    · rw [ite_eq_right hx, fiberUnif, ite_eq_right hx, mul_zero, sub_self, abs_zero]
      exact abs_nonneg _
  | succ m ih =>
    intro t ht_mono ht0 hμ0_t0 y
    let t' : Fin (m + 1) → ℝ := fun i => t i.castSucc
    let y' : Fin (m + 1) → Finpartition (univ : Finset α) := fun i => y i.castSucc
    let Δt : ℝ := t (Fin.last (m + 1)) - t (Fin.last m).castSucc
    have hΔt_nn : 0 ≤ Δt := sub_nonneg.2 (ht_mono (Fin.le_last _))
    have hih := ih t' (fun i j hij => ht_mono (Fin.castSucc_le_castSucc_iff.2 hij))
      (fun i => ht0 i.castSucc) hμ0_t0 y'
    have hfl_ratio (u : ℝ) (hu : 0 ≤ u) :
        Tendsto (fun n => (⌊u * h n⌋₊ : ℝ) / h n) atTop (𝓝 u) := by
      have hlo : Tendsto (fun n => u - 1 / h n) atTop (𝓝 u) := by
        have h0 : Tendsto (fun n => u - 1 / h n) atTop (𝓝 (u - 0)) :=
          tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hh)
        rwa [sub_zero] at h0
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
      · filter_upwards [hh.eventually_gt_atTop 0] with n hhn
        have hgt : u * h n - 1 < (⌊u * h n⌋₊ : ℝ) := Nat.sub_one_lt_floor _
        rw [le_div_iff₀ hhn, sub_mul, div_mul_cancel₀ _ hhn.ne']
        linarith
      · filter_upwards [hh.eventually_gt_atTop 0] with n hhn
        have hle : (⌊u * h n⌋₊ : ℝ) ≤ u * h n := Nat.floor_le (mul_nonneg hu hhn.le)
        rwa [div_le_iff₀ hhn]
    have hlag_ratio : Tendsto (fun n =>
        ((⌊t (Fin.last (m + 1)) * h n⌋₊ - ⌊t (Fin.last m).castSucc * h n⌋₊ : ℕ) : ℝ) / h n)
        atTop (𝓝 Δt) := by
      have hdiff : Tendsto (fun n =>
          (⌊t (Fin.last (m + 1)) * h n⌋₊ : ℝ) / h n -
            (⌊t (Fin.last m).castSucc * h n⌋₊ : ℝ) / h n) atTop (𝓝 Δt) :=
        (hfl_ratio _ (ht0 _)).sub (hfl_ratio _ (ht0 _))
      refine hdiff.congr' ?_
      filter_upwards [hh.eventually_gt_atTop 0] with n hhn
      have hle : ⌊t (Fin.last m).castSucc * h n⌋₊ ≤ ⌊t (Fin.last (m + 1)) * h n⌋₊ :=
        Nat.floor_mono (mul_le_mul_of_nonneg_right (ht_mono (Fin.le_last _)) hhn.le)
      rw [Nat.cast_sub hle, sub_div]
    have hstep := hl1_unif hΔt_nn (y (Fin.last m).castSucc)
      (fun n => ⌊t (Fin.last (m + 1)) * h n⌋₊ - ⌊t (Fin.last m).castSucc * h n⌋₊) hlag_ratio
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
      kingman_fddMass_snoc (partitionChain α) ⊥ t y
    refine squeeze_zero' (Eventually.of_forall fun _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
      (Eventually.of_forall fun n => ?_)
      (by simpa using hih.add (hstep.const_mul ((partitionChain α).fddMass ⊥ t' y')))
    let dkn : ℕ := ⌊t (Fin.last (m + 1)) * h n⌋₊ - ⌊t (Fin.last m).castSucc * h n⌋₊
    have hle_x (x : SpatialConfig α (L n)) :
        |condDiscSpatialMass (C n) (μ0 n) (fun i => ⌊t i * h n⌋₊) y x -
          (partitionChain α).fddMass ⊥ t y * fiberUnif (L n) (y (Fin.last (m + 1))) x| ≤
        |∑ xprev, condDiscSpatialMass (C n) (μ0 n) (fun i => ⌊t' i * h n⌋₊) y' xprev *
            (C n).stepN dkn xprev x -
          (partitionChain α).fddMass ⊥ t' y' *
            ∑ σ, (partitionChain α).semigroup Δt (y (Fin.last m).castSucc) σ *
              fiberUnif (L n) σ x| := by
      dsimp [condDiscSpatialMass]
      by_cases hx : x.1 = y (Fin.last (m + 1))
      · rw [ite_eq_left hx]
        have hsum_σ :
            (partitionChain α).fddMass ⊥ t' y' *
              ∑ σ, (partitionChain α).semigroup Δt (y (Fin.last m).castSucc) σ *
                fiberUnif (L n) σ x =
            (partitionChain α).fddMass ⊥ t y * fiberUnif (L n) (y (Fin.last (m + 1))) x := by
          rw [Finset.sum_eq_single (y (Fin.last (m + 1)))]
          · rw [hfdd_rec]; ring
          · intro σ _ hσ; rw [fiberUnif, ite_eq_right (hx.symm ▸ hσ.symm), mul_zero]
          · intro hnot; exact (hnot (Finset.mem_univ _)).elim
        rw [hsum_σ]
      · rw [ite_eq_right hx, fiberUnif, ite_eq_right hx, mul_zero, sub_self, abs_zero]
        exact abs_nonneg _
    refine (Finset.sum_le_sum fun x _ => hle_x x).trans ?_
    let u1 := condDiscSpatialMass (C n) (μ0 n) (fun i => ⌊t' i * h n⌋₊) y'
    let v1 : SpatialConfig α (L n) → ℝ := fun xp =>
      (partitionChain α).fddMass ⊥ t' y' * fiberUnif (L n) (y' (Fin.last m)) xp
    have htri :
        ∑ x : SpatialConfig α (L n),
            |∑ xp, u1 xp * (C n).stepN dkn xp x -
              (partitionChain α).fddMass ⊥ t' y' *
                ∑ σ, (partitionChain α).semigroup Δt (y (Fin.last m).castSucc) σ *
                  fiberUnif (L n) σ x| ≤
          ∑ x : SpatialConfig α (L n),
            |∑ xp, u1 xp * (C n).stepN dkn xp x - ∑ xp, v1 xp * (C n).stepN dkn xp x| +
          ∑ x : SpatialConfig α (L n),
            |∑ xp, v1 xp * (C n).stepN dkn xp x -
              (partitionChain α).fddMass ⊥ t' y' *
                ∑ σ, (partitionChain α).semigroup Δt (y (Fin.last m).castSucc) σ *
                  fiberUnif (L n) σ x| := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun x _ => abs_sub_le _ _ _
    refine htri.trans (add_le_add ?_ ?_)
    · exact stochastic_l1_contraction ((C n).stepN dkn) ((C n).stepN_nonneg dkn)
        ((C n).stepN_row_sum dkn) u1 v1
    · have hfactor (x : SpatialConfig α (L n)) :
          |∑ xp, v1 xp * (C n).stepN dkn xp x -
            (partitionChain α).fddMass ⊥ t' y' *
              ∑ σ, (partitionChain α).semigroup Δt (y (Fin.last m).castSucc) σ *
                fiberUnif (L n) σ x| =
          (partitionChain α).fddMass ⊥ t' y' *
            |∑ xp, fiberUnif (L n) (y (Fin.last m).castSucc) xp * (C n).stepN dkn xp x -
              ∑ σ, (partitionChain α).semigroup Δt (y (Fin.last m).castSucc) σ *
                fiberUnif (L n) σ x| := by
        dsimp only [v1, y']
        rw [Finset.sum_congr rfl fun xp _ => mul_assoc _ _ _, ← Finset.mul_sum, ← mul_sub,
          abs_mul, abs_of_nonneg hfdd_nn]
      rw [Finset.sum_congr rfl fun x _ => hfactor x, ← Finset.mul_sum]

/-- Source: berestycki2009, sec. 5.4, Thm. 5.8, pp. 143–144. -/
theorem discSpatial_uniform_fdd_tendsto
    (L : ℕ → ℕ) [∀ n, NeZero (L n)]
    (C : ∀ n, FinChain (SpatialConfig α (L n))) (h : ℕ → ℝ)
    (hh : Tendsto h atTop atTop)
    (hl1_unif : ∀ {t : ℝ}, 0 ≤ t → ∀ (π : Finpartition (univ : Finset α)) (k : ℕ → ℕ),
      Tendsto (fun n => (k n : ℝ) / h n) atTop (𝓝 t) →
      Tendsto (fun n =>
        ∑ y : SpatialConfig α (L n),
          |∑ x : SpatialConfig α (L n), fiberUnif (L n) π x * (C n).stepN (k n) x y -
            ∑ σ : Finpartition (univ : Finset α),
              (partitionChain α).semigroup t π σ * fiberUnif (L n) σ y|)
        atTop (𝓝 0))
    {m : ℕ} (t : Fin (m + 1) → ℝ) (ht_mono : Monotone t) (ht0 : ∀ i, 0 ≤ t i)
    (y : Fin (m + 1) → Finpartition (univ : Finset α)) :
    Tendsto (fun n =>
      ∑ x0 : SpatialConfig α (L n), fiberUnif (L n) ⊥ x0 *
        ∑ z : Fin (m + 1) → SpatialConfig α (L n) with (∀ i, (z i).1 = y i),
          chainProd (fun i => (C n).stepN (⌊t i * h n⌋₊ -
            (Fin.cons 0 (fun j => ⌊t j * h n⌋₊) : Fin (m + 2) → ℕ) i.castSucc)) x0 z)
      atTop (𝓝 ((partitionChain α).fddMass ⊥ t y)) := by
  have hfl_ratio (u : ℝ) (hu : 0 ≤ u) :
      Tendsto (fun n => (⌊u * h n⌋₊ : ℝ) / h n) atTop (𝓝 u) := by
    have hlo : Tendsto (fun n => u - 1 / h n) atTop (𝓝 u) := by
      have h0 : Tendsto (fun n => u - 1 / h n) atTop (𝓝 (u - 0)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hh)
      rwa [sub_zero] at h0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
    · filter_upwards [hh.eventually_gt_atTop 0] with n hhn
      have hgt : u * h n - 1 < (⌊u * h n⌋₊ : ℝ) := Nat.sub_one_lt_floor _
      rw [le_div_iff₀ hhn, sub_mul, div_mul_cancel₀ _ hhn.ne']
      linarith
    · filter_upwards [hh.eventually_gt_atTop 0] with n hhn
      have hle : (⌊u * h n⌋₊ : ℝ) ≤ u * h n := Nat.floor_le (mul_nonneg hu hhn.le)
      rwa [div_le_iff₀ hhn]
  have hl1 := condDiscSpatialMass_l1_tendsto_of_init L C h hh hl1_unif
    (fun n => fiberUnif (L n) ⊥) t ht_mono ht0 (hl1_unif (ht0 0) ⊥ _ (hfl_ratio (t 0) (ht0 0))) y
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hl1
  rw [Real.norm_eq_abs, ← sum_condDiscSpatialMass_eq_fddMass (C n) (fiberUnif (L n) ⊥)]
  have hsum_unif : ∑ x : SpatialConfig α (L n),
      (partitionChain α).fddMass ⊥ t y * fiberUnif (L n) (y (Fin.last m)) x =
      (partitionChain α).fddMass ⊥ t y := by
    rw [← Finset.mul_sum, fiberUnif_sum, mul_one]
  conv_lhs => rw [← hsum_unif, ← Finset.sum_sub_distrib]
  exact Finset.abs_sum_le_sum_abs _ _

private theorem disc_chainProd_all_zero {S : Type*} [Fintype S] [DecidableEq S]
    (C : FinChain S) (x0 : S) {m : ℕ} (k : Fin (m + 1) → ℕ) (hk : ∀ i, k i = 0)
    (z : Fin (m + 1) → S) :
    chainProd (fun i => C.stepN (k i - (Fin.cons 0 k : Fin (m + 2) → ℕ) i.castSucc)) x0 z =
      if z = fun _ => x0 then 1 else 0 := by
  unfold chainProd
  have hzero (i : Fin (m + 1)) : k i - (Fin.cons 0 k : Fin (m + 2) → ℕ) i.castSucc = 0 := by
    rw [hk i, Nat.zero_sub]
  by_cases hzeq : z = fun _ => x0
  · subst hzeq
    rw [ite_eq_left rfl]
    refine Finset.prod_eq_one fun i _ => ?_
    dsimp only
    rw [hzero i, C.stepN_zero]
    have hprev : (Fin.cons x0 (fun _ : Fin (m + 1) => x0) : Fin (m + 2) → S) i.castSucc = x0 := by
      cases i using Fin.cases with
      | zero => rfl
      | succ j =>
        have h1 : (j.succ : Fin (m + 1)).castSucc = j.castSucc.succ := by ext; simp
        rw [h1, Fin.cons_succ]
    rw [hprev, Matrix.one_apply_eq]
  · rw [ite_eq_right hzeq]
    obtain ⟨i, hi⟩ : ∃ i, z i ≠ x0 := by
      by_contra hall; push Not at hall; exact hzeq (funext hall)
    let P : ℕ → Prop := fun j => ∃ hj : j < m + 1, z ⟨j, hj⟩ ≠ x0
    have hP : ∃ j, P j := ⟨i.1, i.2, hi⟩
    let k0 := Nat.find hP
    obtain ⟨hk0, hne0⟩ := Nat.find_spec hP
    refine Finset.prod_eq_zero (Finset.mem_univ ⟨k0, hk0⟩) ?_
    dsimp only
    rw [hzero ⟨k0, hk0⟩, C.stepN_zero, Matrix.one_apply_ne]
    rcases Nat.eq_zero_or_pos k0 with hk0_eq | hk0_pos
    · have h0 : (⟨k0, hk0⟩ : Fin (m + 1)) = 0 := Fin.ext hk0_eq
      have hne0' : z 0 ≠ x0 := by rwa [← h0]
      rw [h0]; exact hne0'.symm
    · have hr_lt : k0 - 1 < m + 1 := by omega
      have hnotP := Nat.find_min hP (by omega : k0 - 1 < k0)
      have hr_eq : z ⟨k0 - 1, hr_lt⟩ = x0 := by by_contra hne'; exact hnotP ⟨hr_lt, hne'⟩
      have hmk : (⟨k0, hk0⟩ : Fin (m + 1)).castSucc = (⟨k0 - 1, hr_lt⟩ : Fin (m + 1)).succ := by
        ext; simp only [Fin.val_castSucc, Fin.val_succ]; omega
      rw [hmk, Fin.cons_succ, hr_eq]
      exact hne0.symm

private theorem disc_chainProd_zero_prefix {S : Type*} [Fintype S] [DecidableEq S]
    (C : FinChain S) (x0 : S) {m k0 r : ℕ} (hkr : k0 + r = m)
    (k : Fin (m + 1) → ℕ) (hk0 : ∀ i : Fin (m + 1), i.1 < k0 → k i = 0)
    (z : Fin (m + 1) → S) :
    chainProd (fun i => C.stepN (k i - (Fin.cons 0 k : Fin (m + 2) → ℕ) i.castSucc)) x0 z =
      if ∀ i : Fin (m + 1), i.1 < k0 → z i = x0 then
        chainProd (fun j : Fin (r + 1) =>
          C.stepN (k ⟨k0 + j.1, by omega⟩ -
            (Fin.cons 0 (fun l : Fin (r + 1) => k ⟨k0 + l.1, by omega⟩) : Fin (r + 2) → ℕ)
              j.castSucc)) x0 (fun j : Fin (r + 1) => z ⟨k0 + j.1, by omega⟩)
      else 0 := by
  by_cases hz0 : ∀ i : Fin (m + 1), i.1 < k0 → z i = x0
  · rw [ite_eq_left hz0]
    unfold chainProd
    have hsplit : (Finset.univ : Finset (Fin (m + 1))) =
        (Finset.univ.filter fun i : Fin (m + 1) => i.1 < k0) ∪
          (Finset.univ.filter fun i : Fin (m + 1) => k0 ≤ i.1) := by
      ext i; simp; omega
    have hdisj : Disjoint (Finset.univ.filter fun i : Fin (m + 1) => i.1 < k0)
        (Finset.univ.filter fun i : Fin (m + 1) => k0 ≤ i.1) := by
      rw [Finset.disjoint_left]; intro i h1 h2
      have := (Finset.mem_filter.1 h1).2; have := (Finset.mem_filter.1 h2).2; omega
    rw [hsplit, Finset.prod_union hdisj]
    have hpref : ∏ i ∈ Finset.univ.filter (fun i : Fin (m + 1) => i.1 < k0),
        C.stepN (k i - (Fin.cons 0 k : Fin (m + 2) → ℕ) i.castSucc)
          ((Fin.cons x0 z : Fin (m + 2) → S) i.castSucc) (z i) = 1 := by
      refine Finset.prod_eq_one fun i hi => ?_
      have hilt : i.1 < k0 := (Finset.mem_filter.1 hi).2
      have hsub0 : k i - (Fin.cons 0 k : Fin (m + 2) → ℕ) i.castSucc = 0 := by
        rw [hk0 i hilt, Nat.zero_sub]
      have hprev_z : (Fin.cons x0 z : Fin (m + 2) → S) i.castSucc = x0 := by
        cases i using Fin.cases with
        | zero => rfl
        | succ j =>
          have h1 : (j.succ : Fin (m + 1)).castSucc = j.castSucc.succ := by ext; simp
          rw [h1, Fin.cons_succ]
          exact hz0 j.castSucc (by simp only [Fin.val_castSucc, Fin.val_succ] at hilt ⊢; omega)
      rw [hsub0, C.stepN_zero, hprev_z, hz0 i hilt, Matrix.one_apply_eq]
    rw [hpref, one_mul]
    refine Finset.prod_bij (fun i hi => ⟨i.1 - k0, by
      have := (Finset.mem_filter.1 hi).2; omega⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro a ha b hb heq
      have ha' := (Finset.mem_filter.1 ha).2; have hb' := (Finset.mem_filter.1 hb).2
      have hval : a.1 - k0 = b.1 - k0 := congrArg Fin.val heq
      exact Fin.ext (by omega)
    · intro j _
      refine ⟨⟨k0 + j.1, by omega⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, by dsimp; omega⟩, ?_⟩
      ext; dsimp; omega
    · intro i hi
      have hige : k0 ≤ i.1 := (Finset.mem_filter.1 hi).2
      have hi_eq : (⟨k0 + (i.1 - k0), by omega⟩ : Fin (m + 1)) = i := Fin.ext (by dsimp; omega)
      have hprev_k : (Fin.cons 0 k : Fin (m + 2) → ℕ) i.castSucc =
          (Fin.cons 0 (fun l : Fin (r + 1) => k ⟨k0 + l.1, by omega⟩) : Fin (r + 2) → ℕ)
            (⟨i.1 - k0, by omega⟩ : Fin (r + 1)).castSucc := by
        by_cases heq : i.1 = k0
        · have hj0 : (⟨i.1 - k0, by omega⟩ : Fin (r + 1)) = 0 := Fin.ext (by simp; omega)
          rw [hj0, Fin.castSucc_zero, Fin.cons_zero]
          rcases Nat.eq_zero_or_pos k0 with hk0_0 | hk0_pos
          · have hi0 : i = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
            rw [hi0, Fin.castSucc_zero, Fin.cons_zero]
          · have hmk : i.castSucc = (⟨k0 - 1, by omega⟩ : Fin (m + 1)).succ := by
              ext; simp only [Fin.val_castSucc, Fin.val_succ]; omega
            rw [hmk, Fin.cons_succ, hk0 ⟨k0 - 1, by omega⟩ (by dsimp; omega)]
        · have hgt : k0 < i.1 := lt_of_le_of_ne hige (Ne.symm heq)
          have hmk1 : i.castSucc = (⟨i.1 - 1, by omega⟩ : Fin (m + 1)).succ := by
            ext; simp only [Fin.val_castSucc, Fin.val_succ]; omega
          have hmk2 : (⟨i.1 - k0, by omega⟩ : Fin (r + 1)).castSucc =
              (⟨i.1 - k0 - 1, by omega⟩ : Fin (r + 1)).succ := by
            ext; simp only [Fin.val_castSucc, Fin.val_succ]; omega
          rw [hmk1, hmk2, Fin.cons_succ, Fin.cons_succ]
          congr 1; exact Fin.ext (by dsimp; omega)
      have hprev_z : (Fin.cons x0 z : Fin (m + 2) → S) i.castSucc =
          (Fin.cons x0 (fun j : Fin (r + 1) => z ⟨k0 + j.1, by omega⟩) : Fin (r + 2) → S)
            (⟨i.1 - k0, by omega⟩ : Fin (r + 1)).castSucc := by
        by_cases heq : i.1 = k0
        · have hj0 : (⟨i.1 - k0, by omega⟩ : Fin (r + 1)) = 0 := Fin.ext (by simp; omega)
          rw [hj0, Fin.castSucc_zero, Fin.cons_zero]
          rcases Nat.eq_zero_or_pos k0 with hk0_0 | hk0_pos
          · have hi0 : i = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
            rw [hi0, Fin.castSucc_zero, Fin.cons_zero]
          · have hmk : i.castSucc = (⟨k0 - 1, by omega⟩ : Fin (m + 1)).succ := by
              ext; simp only [Fin.val_castSucc, Fin.val_succ]; omega
            rw [hmk, Fin.cons_succ, hz0 ⟨k0 - 1, by omega⟩ (by dsimp; omega)]
        · have hgt : k0 < i.1 := lt_of_le_of_ne hige (Ne.symm heq)
          have hmk1 : i.castSucc = (⟨i.1 - 1, by omega⟩ : Fin (m + 1)).succ := by
            ext; simp only [Fin.val_castSucc, Fin.val_succ]; omega
          have hmk2 : (⟨i.1 - k0, by omega⟩ : Fin (r + 1)).castSucc =
              (⟨i.1 - k0 - 1, by omega⟩ : Fin (r + 1)).succ := by
            ext; simp only [Fin.val_castSucc, Fin.val_succ]; omega
          rw [hmk1, hmk2, Fin.cons_succ, Fin.cons_succ]
          congr 1; exact Fin.ext (by dsimp; omega)
      dsimp only
      rw [hprev_k, hprev_z, hi_eq]
  · rw [ite_eq_right hz0]
    push Not at hz0
    obtain ⟨i, hilt, hne⟩ := hz0
    let P : ℕ → Prop := fun j => ∃ hj : j < m + 1, j < k0 ∧ z ⟨j, hj⟩ ≠ x0
    have hP : ∃ j, P j := ⟨i.1, i.2, hilt, hne⟩
    let j0 := Nat.find hP
    obtain ⟨hj0_lt, hj0_k0, hj0_ne⟩ := Nat.find_spec hP
    unfold chainProd
    refine Finset.prod_eq_zero (Finset.mem_univ ⟨j0, hj0_lt⟩) ?_
    have hsub0 : k ⟨j0, hj0_lt⟩ -
        (Fin.cons 0 k : Fin (m + 2) → ℕ) (⟨j0, hj0_lt⟩ : Fin (m + 1)).castSucc = 0 := by
      rw [hk0 ⟨j0, hj0_lt⟩ hj0_k0, Nat.zero_sub]
    dsimp only
    rw [hsub0, C.stepN_zero, Matrix.one_apply_ne]
    rcases Nat.eq_zero_or_pos j0 with hj0_0 | hj0_pos
    · have h0 : (⟨j0, hj0_lt⟩ : Fin (m + 1)) = 0 := Fin.ext hj0_0
      have hne0' : z 0 ≠ x0 := by rwa [← h0]
      rw [h0]; exact hne0'.symm
    · have hr_lt : j0 - 1 < m + 1 := by omega
      have hnotP := Nat.find_min hP (by omega : j0 - 1 < j0)
      have hr_eq : z ⟨j0 - 1, hr_lt⟩ = x0 := by
        by_contra hne'; exact hnotP ⟨hr_lt, by omega, hne'⟩
      have hmk : (⟨j0, hj0_lt⟩ : Fin (m + 1)).castSucc = (⟨j0 - 1, hr_lt⟩ : Fin (m + 1)).succ := by
        ext; simp only [Fin.val_castSucc, Fin.val_succ]; omega
      rw [hmk, Fin.cons_succ, hr_eq]
      exact hj0_ne.symm

private theorem kingman_fddMass_all_zero {S : Type*} [Fintype S] [DecidableEq S]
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
      by_contra hall; push Not at hall; exact hzeq (funext hall)
    let P : ℕ → Prop := fun j => ∃ hj : j < m + 1, z ⟨j, hj⟩ ≠ x0
    have hP : ∃ j, P j := ⟨i.1, i.2, hi⟩
    let k0 := Nat.find hP
    obtain ⟨hk0, hne0⟩ := Nat.find_spec hP
    refine Finset.prod_eq_zero (Finset.mem_univ ⟨k0, hk0⟩) ?_
    rw [ht ⟨k0, hk0⟩, hprev_t ⟨k0, hk0⟩, sub_self, R.semigroup_zero, Matrix.one_apply_ne]
    rcases Nat.eq_zero_or_pos k0 with hk0_eq | hk0_pos
    · have h0 : (⟨k0, hk0⟩ : Fin (m + 1)) = 0 := Fin.ext hk0_eq
      have hne0' : z 0 ≠ x0 := by rwa [← h0]
      rw [h0]; exact hne0'.symm
    · have hr_lt : k0 - 1 < m + 1 := by omega
      have hnotP := Nat.find_min hP (by omega : k0 - 1 < k0)
      have hr_eq : z ⟨k0 - 1, hr_lt⟩ = x0 := by by_contra hne'; exact hnotP ⟨hr_lt, hne'⟩
      have hmk : (⟨k0, hk0⟩ : Fin (m + 1)).castSucc = (⟨k0 - 1, hr_lt⟩ : Fin (m + 1)).succ := by
        ext; simp only [Fin.val_castSucc, Fin.val_succ]; omega
      rw [hmk, Fin.cons_succ, hr_eq]
      exact hne0.symm

private theorem kingman_fddMass_zero_prefix {S : Type*} [Fintype S] [DecidableEq S]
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
          (Finset.univ.filter fun i : Fin (m + 1) => k0 ≤ i.1) := by
      ext i; simp; omega
    have hdisj : Disjoint (Finset.univ.filter fun i : Fin (m + 1) => i.1 < k0)
        (Finset.univ.filter fun i : Fin (m + 1) => k0 ≤ i.1) := by
      rw [Finset.disjoint_left]; intro i h1 h2
      have := (Finset.mem_filter.1 h1).2; have := (Finset.mem_filter.1 h2).2; omega
    rw [hsplit, Finset.prod_union hdisj]
    have hpref : ∏ i ∈ Finset.univ.filter (fun i : Fin (m + 1) => i.1 < k0),
        R.semigroup (t i - (Fin.cons 0 t : Fin (m + 2) → ℝ) i.castSucc)
          ((Fin.cons x0 z : Fin (m + 2) → S) i.castSucc) (z i) = 1 := by
      refine Finset.prod_eq_one fun i hi => ?_
      have hilt : i.1 < k0 := (Finset.mem_filter.1 hi).2
      have hprev_t : (Fin.cons 0 t : Fin (m + 2) → ℝ) i.castSucc = 0 := by
        cases i using Fin.cases with
        | zero => rfl
        | succ j =>
          have h1 : (j.succ : Fin (m + 1)).castSucc = j.castSucc.succ := by ext; simp
          rw [h1, Fin.cons_succ]
          exact ht0 j.castSucc (by simp only [Fin.val_castSucc, Fin.val_succ] at hilt ⊢; omega)
      have hprev_z : (Fin.cons x0 z : Fin (m + 2) → S) i.castSucc = x0 := by
        cases i using Fin.cases with
        | zero => rfl
        | succ j =>
          have h1 : (j.succ : Fin (m + 1)).castSucc = j.castSucc.succ := by ext; simp
          rw [h1, Fin.cons_succ]
          exact hz0 j.castSucc (by simp only [Fin.val_castSucc, Fin.val_succ] at hilt ⊢; omega)
      rw [ht0 i hilt, hprev_t, sub_self, R.semigroup_zero, hprev_z, hz0 i hilt, Matrix.one_apply_eq]
    rw [hpref, one_mul]
    refine Finset.prod_bij (fun i hi => ⟨i.1 - k0, by
      have := (Finset.mem_filter.1 hi).2; omega⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro a ha b hb heq
      have ha' := (Finset.mem_filter.1 ha).2; have hb' := (Finset.mem_filter.1 hb).2
      have hval : a.1 - k0 = b.1 - k0 := congrArg Fin.val heq
      exact Fin.ext (by omega)
    · intro j _
      refine ⟨⟨k0 + j.1, by omega⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, by dsimp; omega⟩, ?_⟩
      ext; dsimp; omega
    · intro i hi
      have hige : k0 ≤ i.1 := (Finset.mem_filter.1 hi).2
      have hi_eq : (⟨k0 + (i.1 - k0), by omega⟩ : Fin (m + 1)) = i := Fin.ext (by dsimp; omega)
      have hprev_t : (Fin.cons 0 t : Fin (m + 2) → ℝ) i.castSucc =
          (Fin.cons 0 (fun j : Fin (r + 1) => t ⟨k0 + j.1, by omega⟩) : Fin (r + 2) → ℝ)
            (⟨i.1 - k0, by omega⟩ : Fin (r + 1)).castSucc := by
        by_cases heq : i.1 = k0
        · have hj0 : (⟨i.1 - k0, by omega⟩ : Fin (r + 1)) = 0 := Fin.ext (by simp; omega)
          rw [hj0, Fin.castSucc_zero, Fin.cons_zero]
          rcases Nat.eq_zero_or_pos k0 with hk0_0 | hk0_pos
          · have hi0 : i = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
            rw [hi0, Fin.castSucc_zero, Fin.cons_zero]
          · have hmk : i.castSucc = (⟨k0 - 1, by omega⟩ : Fin (m + 1)).succ := by
              ext; simp only [Fin.val_castSucc, Fin.val_succ]; omega
            rw [hmk, Fin.cons_succ, ht0 ⟨k0 - 1, by omega⟩ (by dsimp; omega)]
        · have hgt : k0 < i.1 := lt_of_le_of_ne hige (Ne.symm heq)
          have hmk1 : i.castSucc = (⟨i.1 - 1, by omega⟩ : Fin (m + 1)).succ := by
            ext; simp only [Fin.val_castSucc, Fin.val_succ]; omega
          have hmk2 : (⟨i.1 - k0, by omega⟩ : Fin (r + 1)).castSucc =
              (⟨i.1 - k0 - 1, by omega⟩ : Fin (r + 1)).succ := by
            ext; simp only [Fin.val_castSucc, Fin.val_succ]; omega
          rw [hmk1, hmk2, Fin.cons_succ, Fin.cons_succ]
          congr 1; exact Fin.ext (by dsimp; omega)
      have hprev_z : (Fin.cons x0 z : Fin (m + 2) → S) i.castSucc =
          (Fin.cons x0 (fun j : Fin (r + 1) => z ⟨k0 + j.1, by omega⟩) : Fin (r + 2) → S)
            (⟨i.1 - k0, by omega⟩ : Fin (r + 1)).castSucc := by
        by_cases heq : i.1 = k0
        · have hj0 : (⟨i.1 - k0, by omega⟩ : Fin (r + 1)) = 0 := Fin.ext (by simp; omega)
          rw [hj0, Fin.castSucc_zero, Fin.cons_zero]
          rcases Nat.eq_zero_or_pos k0 with hk0_0 | hk0_pos
          · have hi0 : i = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
            rw [hi0, Fin.castSucc_zero, Fin.cons_zero]
          · have hmk : i.castSucc = (⟨k0 - 1, by omega⟩ : Fin (m + 1)).succ := by
              ext; simp only [Fin.val_castSucc, Fin.val_succ]; omega
            rw [hmk, Fin.cons_succ, hz0 ⟨k0 - 1, by omega⟩ (by dsimp; omega)]
        · have hgt : k0 < i.1 := lt_of_le_of_ne hige (Ne.symm heq)
          have hmk1 : i.castSucc = (⟨i.1 - 1, by omega⟩ : Fin (m + 1)).succ := by
            ext; simp only [Fin.val_castSucc, Fin.val_succ]; omega
          have hmk2 : (⟨i.1 - k0, by omega⟩ : Fin (r + 1)).castSucc =
              (⟨i.1 - k0 - 1, by omega⟩ : Fin (r + 1)).succ := by
            ext; simp only [Fin.val_castSucc, Fin.val_succ]; omega
          rw [hmk1, hmk2, Fin.cons_succ, Fin.cons_succ]
          congr 1; exact Fin.ext (by dsimp; omega)
      rw [hprev_t, hprev_z, hi_eq]
  · rw [ite_eq_right hz0]
    push Not at hz0
    obtain ⟨i, hilt, hne⟩ := hz0
    let P : ℕ → Prop := fun j => ∃ hj : j < m + 1, j < k0 ∧ z ⟨j, hj⟩ ≠ x0
    have hP : ∃ j, P j := ⟨i.1, i.2, hilt, hne⟩
    let j0 := Nat.find hP
    obtain ⟨hj0_lt, hj0_k0, hj0_ne⟩ := Nat.find_spec hP
    simp only [RateChain.fddMass]
    refine Finset.prod_eq_zero (Finset.mem_univ ⟨j0, hj0_lt⟩) ?_
    have hprev_t : (Fin.cons 0 t : Fin (m + 2) → ℝ) (⟨j0, hj0_lt⟩ : Fin (m + 1)).castSucc = 0 := by
      rcases Nat.eq_zero_or_pos j0 with hj0_0 | hj0_pos
      · have h0 : (⟨j0, hj0_lt⟩ : Fin (m + 1)) = 0 := Fin.ext hj0_0
        rw [h0, Fin.castSucc_zero, Fin.cons_zero]
      · have hr_lt : j0 - 1 < m + 1 := by omega
        have hmk : (⟨j0, hj0_lt⟩ : Fin (m + 1)).castSucc =
            (⟨j0 - 1, hr_lt⟩ : Fin (m + 1)).succ := by
          ext; simp only [Fin.val_castSucc, Fin.val_succ]; omega
        rw [hmk, Fin.cons_succ, ht0 ⟨j0 - 1, hr_lt⟩ (by dsimp; omega)]
    rw [ht0 ⟨j0, hj0_lt⟩ hj0_k0, hprev_t, sub_self, R.semigroup_zero, Matrix.one_apply_ne]
    rcases Nat.eq_zero_or_pos j0 with hj0_0 | hj0_pos
    · have h0 : (⟨j0, hj0_lt⟩ : Fin (m + 1)) = 0 := Fin.ext hj0_0
      have hne0' : z 0 ≠ x0 := by rwa [← h0]
      rw [h0]; exact hne0'.symm
    · have hr_lt : j0 - 1 < m + 1 := by omega
      have hnotP := Nat.find_min hP (by omega : j0 - 1 < j0)
      have hr_eq : z ⟨j0 - 1, hr_lt⟩ = x0 := by
        by_contra hne'; exact hnotP ⟨hr_lt, by omega, hne'⟩
      have hmk : (⟨j0, hj0_lt⟩ : Fin (m + 1)).castSucc = (⟨j0 - 1, hr_lt⟩ : Fin (m + 1)).succ := by
        ext; simp only [Fin.val_castSucc, Fin.val_succ]; omega
      rw [hmk, Fin.cons_succ, hr_eq]
      exact hj0_ne.symm

/-- Source: berestycki2009, sec. 5.4, Thm. 5.8, pp. 143–144. -/
theorem discSpatial_macroscopic_fdd_tendsto
    (L : ℕ → ℕ) [∀ n, NeZero (L n)]
    (C : ∀ n, FinChain (SpatialConfig α (L n))) (h : ℕ → ℝ)
    (hh : Tendsto h atTop atTop)
    (hl1_unif : ∀ {t : ℝ}, 0 ≤ t → ∀ (π : Finpartition (univ : Finset α)) (k : ℕ → ℕ),
      Tendsto (fun n => (k n : ℝ) / h n) atTop (𝓝 t) →
      Tendsto (fun n =>
        ∑ y : SpatialConfig α (L n),
          |∑ x : SpatialConfig α (L n), fiberUnif (L n) π x * (C n).stepN (k n) x y -
            ∑ σ : Finpartition (univ : Finset α),
              (partitionChain α).semigroup t π σ * fiberUnif (L n) σ y|)
        atTop (𝓝 0))
    (f : ∀ n, ((⊥ : Finpartition (univ : Finset α)).parts → FiniteTorus 2 (L n)))
    (hl1_macro : ∀ {t : ℝ}, 0 < t →
      Tendsto (fun n =>
        ∑ y : SpatialConfig α (L n),
          |(C n).stepN ⌊t * h n⌋₊ ⟨⊥, f n⟩ y -
            ∑ σ : Finpartition (univ : Finset α),
              (partitionChain α).semigroup t ⊥ σ * fiberUnif (L n) σ y|)
        atTop (𝓝 0))
    {m : ℕ} (t : Fin (m + 1) → ℝ) (ht_mono : Monotone t) (ht0 : ∀ i, 0 ≤ t i)
    (y : Fin (m + 1) → Finpartition (univ : Finset α)) :
    Tendsto (fun n =>
      ∑ z : Fin (m + 1) → SpatialConfig α (L n) with (∀ i, (z i).1 = y i),
        chainProd (fun i => (C n).stepN (⌊t i * h n⌋₊ -
          (Fin.cons 0 (fun j => ⌊t j * h n⌋₊) : Fin (m + 2) → ℕ) i.castSucc)) ⟨⊥, f n⟩ z)
      atTop (𝓝 ((partitionChain α).fddMass ⊥ t y)) := by
  by_cases hall0 : ∀ i : Fin (m + 1), t i = 0
  · have hK := kingman_fddMass_all_zero (partitionChain α) ⊥ t hall0 y
    rw [hK]
    refine tendsto_const_nhds.congr fun n => ?_
    symm
    have hhk0 : ∀ i : Fin (m + 1), ⌊t i * h n⌋₊ = 0 := fun i => by
      rw [hall0 i, zero_mul, Nat.floor_zero]
    simp_rw [disc_chainProd_all_zero (C n) ⟨⊥, f n⟩ _ hhk0]
    by_cases hy : y = fun _ => ⊥
    · subst hy
      rw [ite_eq_left rfl,
        Finset.sum_eq_single (fun _ : Fin (m + 1) => (⟨⊥, f n⟩ : SpatialConfig α (L n)))]
      · rw [ite_eq_left rfl]
      · intro z _ hne; rw [ite_eq_right hne]
      · intro hnot; exact (hnot (Finset.mem_filter.2 ⟨Finset.mem_univ _, fun _ => rfl⟩)).elim
    · rw [ite_eq_right hy]
      refine Finset.sum_eq_zero fun z hz => ?_
      have hne : z ≠ fun _ => ⟨⊥, f n⟩ := fun heq => hy (funext fun i => by
        have := (Finset.mem_filter.1 hz).2 i; rw [heq] at this; exact this.symm)
      rw [ite_eq_right hne]
  · push Not at hall0
    obtain ⟨i0, hi0⟩ := hall0
    let P : ℕ → Prop := fun j => ∃ hj : j < m + 1, t ⟨j, hj⟩ ≠ 0
    have hP : ∃ j, P j := ⟨i0.1, i0.2, hi0⟩
    let k0 := Nat.find hP
    obtain ⟨hk0_lt, hk0_ne⟩ := Nat.find_spec hP
    have hkr : k0 + (m - k0) = m := by omega
    have ht_pref : ∀ i : Fin (m + 1), i.1 < k0 → t i = 0 := fun i hilt => by
      by_contra hne; exact Nat.find_min hP hilt ⟨i.2, hne⟩
    have htk0_pos : 0 < t ⟨k0, hk0_lt⟩ := lt_of_le_of_ne (ht0 _) hk0_ne.symm
    let r := m - k0
    let ts : Fin (r + 1) → ℝ := fun j => t ⟨k0 + j.1, by omega⟩
    let ys : Fin (r + 1) → Finpartition (univ : Finset α) := fun j => y ⟨k0 + j.1, by omega⟩
    have hts_mono : Monotone ts := fun a b hab =>
      ht_mono (Fin.mk_le_mk.2 (Nat.add_le_add_left hab k0))
    have hts_pos : ∀ j : Fin (r + 1), 0 < ts j := fun j =>
      htk0_pos.trans_le (ht_mono (Fin.mk_le_mk.2 (Nat.le_add_right k0 j.1)))
    have hK_pref := kingman_fddMass_zero_prefix (partitionChain α) ⊥ hkr t ht_pref y
    rw [hK_pref]
    by_cases hy_pref : ∀ i : Fin (m + 1), i.1 < k0 → y i = ⊥
    · rw [ite_eq_left hy_pref]
      have hinit_t0 : Tendsto (fun n =>
          ∑ y' : SpatialConfig α (L n),
            |∑ x : SpatialConfig α (L n),
                (if x = ⟨⊥, f n⟩ then (1 : ℝ) else 0) * (C n).stepN ⌊ts 0 * h n⌋₊ x y' -
              ∑ σ : Finpartition (univ : Finset α),
                (partitionChain α).semigroup (ts 0) ⊥ σ * fiberUnif (L n) σ y'|)
          atTop (𝓝 0) := by
        refine (hl1_macro (hts_pos 0)).congr fun n => Finset.sum_congr rfl fun y' _ => ?_
        congr 1
        rw [Finset.sum_eq_single (⟨⊥, f n⟩ : SpatialConfig α (L n))]
        · rw [ite_eq_left rfl, one_mul]
        · intro x0 _ hne; rw [ite_eq_right hne, zero_mul]
        · intro hnot; exact (hnot (Finset.mem_univ _)).elim
      have hl1_suffix := condDiscSpatialMass_l1_tendsto_of_init L C h hh hl1_unif
        (fun n x0 => if x0 = ⟨⊥, f n⟩ then (1 : ℝ) else 0) ts hts_mono
        (fun j => (hts_pos j).le) hinit_t0 ys
      have hsum_reduce (n : ℕ) :
          ∑ z : Fin (m + 1) → SpatialConfig α (L n) with (∀ i, (z i).1 = y i),
            chainProd (fun i => (C n).stepN (⌊t i * h n⌋₊ -
              (Fin.cons 0 (fun j => ⌊t j * h n⌋₊) : Fin (m + 2) → ℕ) i.castSucc)) ⟨⊥, f n⟩ z =
          ∑ x : SpatialConfig α (L n),
            condDiscSpatialMass (C n) (fun x0 => if x0 = ⟨⊥, f n⟩ then 1 else 0)
              (fun j => ⌊ts j * h n⌋₊) ys x := by
        rw [sum_condDiscSpatialMass_eq_fddMass]
        rw [Finset.sum_eq_single (⟨⊥, f n⟩ : SpatialConfig α (L n))]
        · rw [ite_eq_left rfl, one_mul]
          have hk_pref : ∀ i : Fin (m + 1), i.1 < k0 → ⌊t i * h n⌋₊ = 0 := fun i hilt => by
            rw [ht_pref i hilt, zero_mul, Nat.floor_zero]
          simp_rw [disc_chainProd_zero_prefix (C n) ⟨⊥, f n⟩ hkr _ hk_pref]
          rw [← Finset.sum_filter]
          refine Finset.sum_bij (fun z _ (j : Fin (r + 1)) => z ⟨k0 + j.1, by omega⟩) ?_ ?_ ?_ ?_
          · intro z hz
            have hz1 := (Finset.mem_filter.1 (Finset.mem_filter.1 hz).1).2
            exact Finset.mem_filter.2 ⟨Finset.mem_univ _, fun j => hz1 ⟨k0 + j.1, by omega⟩⟩
          · intro z1 hz1 z2 hz2 heq
            have h1 := (Finset.mem_filter.1 hz1).2
            have h2 := (Finset.mem_filter.1 hz2).2
            funext i
            by_cases hilt : i.1 < k0
            · rw [h1 i hilt, h2 i hilt]
            · have hi_eq : (⟨k0 + (i.1 - k0), by omega⟩ : Fin (m + 1)) = i :=
                Fin.ext (by dsimp; omega)
              have := congrFun heq ⟨i.1 - k0, by omega⟩
              simpa [hi_eq] using this
          · intro zs hzs
            let z : Fin (m + 1) → SpatialConfig α (L n) := fun i =>
              if hi : i.1 < k0 then ⟨⊥, f n⟩ else zs ⟨i.1 - k0, by omega⟩
            refine ⟨z, Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, fun i => ?_⟩,
              fun i hilt => by simp [z, hilt]⟩, ?_⟩
            · dsimp only [z]
              split_ifs with hilt
              · exact (hy_pref i hilt).symm
              · have := (Finset.mem_filter.1 hzs).2 ⟨i.1 - k0, by omega⟩
                have hi_eq : (⟨k0 + (i.1 - k0), by omega⟩ : Fin (m + 1)) = i :=
                  Fin.ext (by dsimp; omega)
                simpa [ys, hi_eq] using this
            · funext j
              have hnot : ¬ k0 + j.1 < k0 := by omega
              simp only [z, hnot, ↓reduceDIte]
              congr 1; ext; dsimp; omega
          · intro _ _; rfl
        · intro x0 _ hne; rw [ite_eq_right hne, zero_mul]
        · intro hnot; exact (hnot (Finset.mem_univ _)).elim
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hl1_suffix
      rw [Real.norm_eq_abs, hsum_reduce n]
      have hsum_unif : ∑ x : SpatialConfig α (L n),
          (partitionChain α).fddMass ⊥ ts ys * fiberUnif (L n) (ys (Fin.last r)) x =
          (partitionChain α).fddMass ⊥ ts ys := by
        rw [← Finset.mul_sum, fiberUnif_sum, mul_one]
      conv_lhs => rw [← hsum_unif, ← Finset.sum_sub_distrib]
      exact Finset.abs_sum_le_sum_abs _ _
    · rw [ite_eq_right hy_pref]
      refine tendsto_const_nhds.congr fun n => ?_
      symm
      have hk_pref : ∀ i : Fin (m + 1), i.1 < k0 → ⌊t i * h n⌋₊ = 0 := fun i hilt => by
        rw [ht_pref i hilt, zero_mul, Nat.floor_zero]
      refine Finset.sum_eq_zero fun z hz => ?_
      rw [disc_chainProd_zero_prefix (C n) ⟨⊥, f n⟩ hkr _ hk_pref z]
      have hnot_z : ¬ ∀ i : Fin (m + 1), i.1 < k0 → z i = ⟨⊥, f n⟩ := fun hall =>
        hy_pref fun i hilt => by
          have := (Finset.mem_filter.1 hz).2 i
          rw [hall i hilt] at this
          exact this.symm
      rw [ite_eq_right hnot_z]

/-- Source: berestycki2009, sec. 5.4, Thm. 5.8, pp. 143–144. -/
noncomputable def discSpatialPathLaw
    [MetricSpace (Finpartition (univ : Finset α))]
    [SecondCountableTopology (Finpartition (univ : Finset α))]
    [BorelSpace (Finpartition (univ : Finset α))]
    {L : ℕ} [NeZero L] (C : FinChain (SpatialConfig α L))
    {T : ℝ} (h : ℝ) (hT : 0 < T)
    [MeasurableSpace (D T (Finpartition (univ : Finset α)))]
    [BorelSpace (D T (Finpartition (univ : Finset α)))]
    (x : SpatialConfig α L) :
    ProbabilityMeasure (D T (Finpartition (univ : Finset α))) :=
  letI : MeasurableSpace (SpatialConfig α L) := ⊤
  letI : DiscreteMeasurableSpace (SpatialConfig α L) := ⟨fun _ => trivial⟩
  let step : ℝ := 1 / max 1 h
  let mapFn : (ℕ → SpatialConfig α L) → D T (Finpartition (univ : Finset α)) :=
    fun ω => integerGridPath step hT (fun k => (ω k).1)
  have hmeas : Measurable mapFn :=
    (measurable_integerGridPath step hT).comp
      (measurable_pi_iff.2 fun k =>
        (Measurable.of_discrete (f := fun z : SpatialConfig α L => z.1)).comp
          (measurable_pi_apply k))
  ⟨(C.pathLaw x).map mapFn,
    ⟨by rw [Measure.map_apply hmeas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩⟩

/-- Source: berestycki2009, sec. 5.4, Thm. 5.8, pp. 143–144. -/
noncomputable def discSpatialUniformPathLaw
    [MetricSpace (Finpartition (univ : Finset α))]
    [SecondCountableTopology (Finpartition (univ : Finset α))]
    [BorelSpace (Finpartition (univ : Finset α))]
    {L : ℕ} [NeZero L] (C : FinChain (SpatialConfig α L))
    {T : ℝ} (h : ℝ) (hT : 0 < T)
    [MeasurableSpace (D T (Finpartition (univ : Finset α)))]
    [BorelSpace (D T (Finpartition (univ : Finset α)))] :
    ProbabilityMeasure (D T (Finpartition (univ : Finset α))) :=
  let w : ℝ≥0∞ :=
    ENNReal.ofReal (((L : ℝ) ^ 2)⁻¹ ^ (⊥ : Finpartition (univ : Finset α)).parts.card)
  ⟨w • ∑ f : (⊥ : Finpartition (univ : Finset α)).parts → FiniteTorus 2 L,
      (discSpatialPathLaw C h hT ⟨⊥, f⟩ : Measure (D T (Finpartition (univ : Finset α)))),
    ⟨by
      have hLpos : (0 : ℝ) < (L : ℝ) ^ 2 := by
        have : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L); positivity
      have hcardT : Fintype.card (FiniteTorus 2 L) = L ^ 2 := by simp [FiniteTorus, ZMod.card]
      rw [Measure.smul_apply, smul_eq_mul, Measure.finsetSum_apply]
      have hsum :
          ∑ f : (⊥ : Finpartition (univ : Finset α)).parts → FiniteTorus 2 L,
            (discSpatialPathLaw C h hT ⟨⊥, f⟩ :
              Measure (D T (Finpartition (univ : Finset α)))) Set.univ =
          ((L ^ 2) ^ (⊥ : Finpartition (univ : Finset α)).parts.card : ℝ≥0∞) := by
        trans ∑ _f : (⊥ : Finpartition (univ : Finset α)).parts → FiniteTorus 2 L, (1 : ℝ≥0∞)
        · refine Finset.sum_congr rfl fun _ _ => measure_univ
        · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_coe,
            hcardT, nsmul_eq_mul, mul_one]
          push_cast; rfl
      rw [hsum]
      have hcast : ((L ^ 2) ^ (⊥ : Finpartition (univ : Finset α)).parts.card : ℝ≥0∞) =
          ENNReal.ofReal (((L : ℝ) ^ 2) ^ (⊥ : Finpartition (univ : Finset α)).parts.card) := by
        rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_pow (Nat.cast_nonneg L),
          ENNReal.ofReal_natCast]
      dsimp only [w]
      rw [hcast, ← ENNReal.ofReal_mul (by positivity), ← mul_pow, inv_mul_cancel₀ hLpos.ne',
        one_pow, ENNReal.ofReal_one]⟩⟩

private theorem discSpatialPathLaw_ae_finiteMesh_monotone
    [MetricSpace (Finpartition (univ : Finset α))]
    [SecondCountableTopology (Finpartition (univ : Finset α))]
    [BorelSpace (Finpartition (univ : Finset α))]
    {L : ℕ} [NeZero L] (C : FinChain (SpatialConfig α L))
    (hmono : ∀ x y, C.P x y ≠ 0 → x.1 ≤ y.1)
    {T : ℝ} (h : ℝ) (hT : 0 < T)
    [MeasurableSpace (D T (Finpartition (univ : Finset α)))]
    [BorelSpace (D T (Finpartition (univ : Finset α)))]
    (x : SpatialConfig α L) :
    ∀ᵐ f ∂(discSpatialPathLaw C h hT x : Measure (D T (Finpartition (univ : Finset α)))),
      f ∈ finiteMeshPaths T (Finpartition (univ : Finset α)) ∧ Monotone (⇑f) := by
  let : MeasurableSpace (SpatialConfig α L) := ⊤
  let : DiscreteMeasurableSpace (SpatialConfig α L) := ⟨fun _ => trivial⟩
  let Parts := Finpartition (univ : Finset α)
  let step : ℝ := 1 / max 1 h
  have hstep_pos : 0 < step := by
    have : (0 : ℝ) < max 1 h := lt_of_lt_of_le zero_lt_one (le_max_left 1 h)
    positivity
  let mapFn : (ℕ → SpatialConfig α L) → D T Parts :=
    fun ω => integerGridPath step hT (fun k => (ω k).1)
  have hmeas : Measurable mapFn :=
    (measurable_integerGridPath step hT).comp
      (measurable_pi_iff.2 fun k =>
        (Measurable.of_discrete (f := fun z : SpatialConfig α L => z.1)).comp
          (measurable_pi_apply k))
  have hrange_fin : (Set.range (integerGridPath (S := Parts) step hT)).Finite :=
    finite_integerGridPath_range hT step
  have hset_meas : MeasurableSet
      ({f : D T Parts | f ∈ finiteMeshPaths T Parts ∧ Monotone (⇑f)} ∩
        Set.range (integerGridPath (S := Parts) step hT)) :=
    (hrange_fin.subset Set.inter_subset_right).measurableSet
  have hae_ω : ∀ᵐ ω ∂C.pathLaw x,
      mapFn ω ∈ {f : D T Parts | f ∈ finiteMeshPaths T Parts ∧ Monotone (⇑f)} ∩
        Set.range (integerGridPath (S := Parts) step hT) := by
    filter_upwards [C.ae_pathLaw_step_ne_zero x] with ω hω
    refine ⟨⟨?_, ?_⟩, ⟨fun k => (ω k).1, rfl⟩⟩
    · exact finiteArrivalPath_mem_finiteMeshPaths hT _ _
    · have hmono_seq : Monotone (fun k => (ω k).1) :=
        monotone_nat_of_le_succ fun k => hmono (ω k) (ω (k + 1)) (hω k)
      intro t1 t2 ht12
      dsimp only [mapFn]
      rw [integerGridPath_apply hstep_pos hT _ t1, integerGridPath_apply hstep_pos hT _ t2]
      exact hmono_seq (Nat.floor_mono (div_le_div_of_nonneg_right
        (Subtype.coe_le_coe.2 ht12) hstep_pos.le))
  have hae_map : ∀ᵐ f ∂((C.pathLaw x).map mapFn),
      f ∈ {f : D T Parts | f ∈ finiteMeshPaths T Parts ∧ Monotone (⇑f)} ∩
        Set.range (integerGridPath (S := Parts) step hT) :=
    (ae_map_iff hmeas.aemeasurable hset_meas).2 hae_ω
  filter_upwards [hae_map] with f hf
  exact hf.1

private theorem discSpatialPathLaw_real_cylinder
    [MetricSpace (Finpartition (univ : Finset α))]
    [SecondCountableTopology (Finpartition (univ : Finset α))]
    [BorelSpace (Finpartition (univ : Finset α))]
    {L : ℕ} [NeZero L] (C : FinChain (SpatialConfig α L))
    {T : ℝ} (h : ℝ) (hT : 0 < T)
    [MeasurableSpace (D T (Finpartition (univ : Finset α)))]
    [BorelSpace (D T (Finpartition (univ : Finset α)))]
    (x : SpatialConfig α L) {m : ℕ} (v : Fin (m + 1) → Set.Icc (0 : ℝ) T)
    (hv : Monotone v) (y : Fin (m + 1) → Finpartition (univ : Finset α)) :
    (discSpatialPathLaw C h hT x : Measure (D T (Finpartition (univ : Finset α)))).real
        {f | ∀ i, f (v i) = y i} =
      ∑ z : Fin (m + 1) → SpatialConfig α L with (∀ i, (z i).1 = y i),
        chainProd (fun i => C.stepN (⌊(v i : ℝ) * max 1 h⌋₊ -
          (Fin.cons 0 (fun j => ⌊(v j : ℝ) * max 1 h⌋₊) : Fin (m + 2) → ℕ) i.castSucc)) x z := by
  let : MeasurableSpace (SpatialConfig α L) := ⊤
  let : DiscreteMeasurableSpace (SpatialConfig α L) := ⟨fun _ => trivial⟩
  let Parts := Finpartition (univ : Finset α)
  let step : ℝ := 1 / max 1 h
  have hstep_pos : 0 < step := by
    have : (0 : ℝ) < max 1 h := lt_of_lt_of_le zero_lt_one (le_max_left 1 h)
    positivity
  let mapFn : (ℕ → SpatialConfig α L) → D T Parts :=
    fun ω => integerGridPath step hT (fun k => (ω k).1)
  have hmeas : Measurable mapFn :=
    (measurable_integerGridPath step hT).comp
      (measurable_pi_iff.2 fun k =>
        (Measurable.of_discrete (f := fun z : SpatialConfig α L => z.1)).comp
          (measurable_pi_apply k))
  have hcyl_meas : MeasurableSet {f : D T Parts | ∀ i, f (v i) = y i} := by
    have heq : {f : D T Parts | ∀ i, f (v i) = y i} =
        ⋂ i : Fin (m + 1), (fun f : D T Parts => f (v i)) ⁻¹' {y i} := by ext f; simp
    rw [heq]
    exact MeasurableSet.iInter fun i =>
      (measurable_skorokhod_eval_finite (v i)) (measurableSet_singleton (y i))
  change ((C.pathLaw x).map mapFn).real {f | ∀ i, f (v i) = y i} = _
  rw [map_measureReal_apply hmeas hcyl_meas]
  let k : Fin (m + 1) → ℕ := fun i => ⌊(v i : ℝ) * max 1 h⌋₊
  have hk_mono : Monotone k := fun a b hab =>
    Nat.floor_mono (mul_le_mul_of_nonneg_right (Subtype.coe_le_coe.2 (hv hab))
      (le_trans zero_le_one (le_max_left 1 h)))
  have hpre : mapFn ⁻¹' {f : D T Parts | ∀ i, f (v i) = y i} =
      ⋃ z ∈ Finset.univ.filter (fun z : Fin (m + 1) → SpatialConfig α L => ∀ i, (z i).1 = y i),
        {ω : ℕ → SpatialConfig α L | ∀ i, ω (k i) = z i} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter,
      Finset.mem_univ, true_and, mapFn, integerGridPath_apply hstep_pos hT]
    have hdiv (i : Fin (m + 1)) : (v i : ℝ) / step = (v i : ℝ) * max 1 h := by
      dsimp only [step]; rw [one_div, div_inv_eq_mul]
    simp_rw [hdiv]
    constructor
    · intro h'
      exact ⟨fun i => ω (k i), h', fun _ => rfl⟩
    · rintro ⟨z, hz1, hz2⟩ i
      rw [hz2 i, hz1 i]
  rw [hpre]
  let S : Finset (Fin (m + 1) → SpatialConfig α L) :=
    Finset.univ.filter fun z => ∀ i, (z i).1 = y i
  let E (z : Fin (m + 1) → SpatialConfig α L) : Set (ℕ → SpatialConfig α L) :=
    {ω | ∀ i, ω (k i) = z i}
  have hE_meas (z : Fin (m + 1) → SpatialConfig α L) : MeasurableSet (E z) := by
    have heq : E z = ⋂ i : Fin (m + 1), (fun ω : ℕ → SpatialConfig α L => ω (k i)) ⁻¹' {z i} := by
      ext ω; simp [E]
    rw [heq]
    exact MeasurableSet.iInter fun i => measurable_pi_apply (k i) (measurableSet_singleton _)
  have hdisj : Set.PairwiseDisjoint (S : Set (Fin (m + 1) → SpatialConfig α L)) E := by
    intro z1 _ z2 _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro ω h1 h2
    exact hne (funext fun i => (h1 i).symm.trans (h2 i))
  rw [measureReal_biUnion_finset hdisj (fun z _ => hE_meas z)]
  refine Finset.sum_congr rfl fun z _ => ?_
  exact C.pathLaw_real_fdd k hk_mono x z

/-- Source: berestycki2009, sec. 5.4, Thm. 5.8, pp. 143–144. -/
theorem discSpatial_uniform_skorokhod_tendsto
    [MetricSpace (Finpartition (univ : Finset α))]
    [SecondCountableTopology (Finpartition (univ : Finset α))]
    [BorelSpace (Finpartition (univ : Finset α))]
    {T : ℝ} (hT : 0 < T)
    [MeasurableSpace (D T (Finpartition (univ : Finset α)))]
    [BorelSpace (D T (Finpartition (univ : Finset α)))]
    (L : ℕ → ℕ) [∀ n, NeZero (L n)]
    (C : ∀ n, FinChain (SpatialConfig α (L n))) (h : ℕ → ℝ)
    (hh : Tendsto h atTop atTop)
    (hmono : ∀ n x y, (C n).P x y ≠ 0 → x.1 ≤ y.1)
    (hl1_unif : ∀ {t : ℝ}, 0 ≤ t → ∀ (π : Finpartition (univ : Finset α)) (k : ℕ → ℕ),
      Tendsto (fun n => (k n : ℝ) / h n) atTop (𝓝 t) →
      Tendsto (fun n =>
        ∑ y : SpatialConfig α (L n),
          |∑ x : SpatialConfig α (L n), fiberUnif (L n) π x * (C n).stepN (k n) x y -
            ∑ σ : Finpartition (univ : Finset α),
              (partitionChain α).semigroup t π σ * fiberUnif (L n) σ y|)
        atTop (𝓝 0)) :
    Tendsto (fun n => discSpatialUniformPathLaw (C n) (h n) hT)
      atTop (𝓝 ((partitionChain α).pathProbabilityMeasure ⊥ hT)) := by
  let Parts := Finpartition (univ : Finset α)
  refine tendsto_kingman_skorokhod_of_monotone_fdd hT _ ?_ ?_
  · intro n
    rw [ae_iff]
    dsimp [discSpatialUniformPathLaw]
    rw [Measure.finsetSum_apply]
    have hzero (f : (⊥ : Parts).parts → FiniteTorus 2 (L n)) :
        (discSpatialPathLaw (C n) (h n) hT ⟨⊥, f⟩ : Measure (D T Parts))
          {g | ¬ (g ∈ finiteMeshPaths T Parts ∧ Monotone (⇑g))} = 0 :=
      ae_iff.1 (discSpatialPathLaw_ae_finiteMesh_monotone (C n) (hmono n) (h n) hT ⟨⊥, f⟩)
    exact mul_eq_zero_of_right _ (Finset.sum_eq_zero fun f _ => hzero f)
  · intro m v hv y
    cases m with
    | zero =>
      have hset : {f : D T Parts | ∀ i : Fin 0, f (v i) = y i} = Set.univ := by ext f; simp
      rw [hset]
      simp [Measure.real_def, measure_univ]
    | succ m =>
      rw [(partitionChain α).pathProbabilityMeasure_real_cylinder ⊥ hT v hv y]
      have hlim := discSpatial_uniform_fdd_tendsto L C h hh hl1_unif
        (fun i => (v i : ℝ)) (fun _ _ hij => hv hij) (fun i => (v i).property.1) y
      refine hlim.congr' ?_
      filter_upwards [hh.eventually_ge_atTop 1] with n hhn
      have hmax : max 1 (h n) = h n := max_eq_right hhn
      let S : Set (D T Parts) := {f | ∀ i, f (v i) = y i}
      have hreal_unif :
          (discSpatialUniformPathLaw (C n) (h n) hT : Measure (D T Parts)).real S =
          (((L n : ℝ) ^ 2)⁻¹ ^ (⊥ : Parts).parts.card) *
            ∑ f : (⊥ : Parts).parts → FiniteTorus 2 (L n),
              (discSpatialPathLaw (C n) (h n) hT ⟨⊥, f⟩ : Measure (D T Parts)).real S := by
        dsimp [discSpatialUniformPathLaw]
        rw [Measure.real_def, Measure.smul_apply, smul_eq_mul, Measure.finsetSum_apply,
          ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
          ENNReal.toReal_sum (fun f _ => measure_ne_top _ _)]
        rfl
      rw [hreal_unif]
      have hcyl (f : (⊥ : Parts).parts → FiniteTorus 2 (L n)) :
          (discSpatialPathLaw (C n) (h n) hT ⟨⊥, f⟩ : Measure (D T Parts)).real S =
          ∑ z : Fin (m + 1) → SpatialConfig α (L n) with (∀ i, (z i).1 = y i),
            chainProd (fun i => (C n).stepN (⌊(v i : ℝ) * h n⌋₊ -
              (Fin.cons 0 (fun j => ⌊(v j : ℝ) * h n⌋₊) : Fin (m + 2) → ℕ) i.castSucc))
              ⟨⊥, f⟩ z := by
        rw [discSpatialPathLaw_real_cylinder (C n) (h n) hT ⟨⊥, f⟩ v hv y]
        simp_rw [hmax]
      rw [Finset.sum_congr rfl fun f _ => hcyl f, Fintype.sum_sigma,
        Finset.sum_eq_single (⊥ : Parts)]
      · dsimp only [fiberUnif]
        rw [Finset.sum_congr rfl fun _ _ => by rw [ite_eq_left rfl], ← Finset.mul_sum]
      · intro σ _ hσ
        refine Finset.sum_eq_zero fun _ _ => by rw [fiberUnif, ite_eq_right hσ, zero_mul]
      · intro hnot; exact (hnot (Finset.mem_univ _)).elim

/-- Source: berestycki2009, sec. 5.4, Thm. 5.8, pp. 143–144. -/
theorem discSpatial_macroscopic_skorokhod_tendsto
    [MetricSpace (Finpartition (univ : Finset α))]
    [SecondCountableTopology (Finpartition (univ : Finset α))]
    [BorelSpace (Finpartition (univ : Finset α))]
    {T : ℝ} (hT : 0 < T)
    [MeasurableSpace (D T (Finpartition (univ : Finset α)))]
    [BorelSpace (D T (Finpartition (univ : Finset α)))]
    (L : ℕ → ℕ) [∀ n, NeZero (L n)]
    (C : ∀ n, FinChain (SpatialConfig α (L n))) (h : ℕ → ℝ)
    (hh : Tendsto h atTop atTop)
    (hmono : ∀ n x y, (C n).P x y ≠ 0 → x.1 ≤ y.1)
    (hl1_unif : ∀ {t : ℝ}, 0 ≤ t → ∀ (π : Finpartition (univ : Finset α)) (k : ℕ → ℕ),
      Tendsto (fun n => (k n : ℝ) / h n) atTop (𝓝 t) →
      Tendsto (fun n =>
        ∑ y : SpatialConfig α (L n),
          |∑ x : SpatialConfig α (L n), fiberUnif (L n) π x * (C n).stepN (k n) x y -
            ∑ σ : Finpartition (univ : Finset α),
              (partitionChain α).semigroup t π σ * fiberUnif (L n) σ y|)
        atTop (𝓝 0))
    (f : ∀ n, ((⊥ : Finpartition (univ : Finset α)).parts → FiniteTorus 2 (L n)))
    (hl1_macro : ∀ {t : ℝ}, 0 < t →
      Tendsto (fun n =>
        ∑ y : SpatialConfig α (L n),
          |(C n).stepN ⌊t * h n⌋₊ ⟨⊥, f n⟩ y -
            ∑ σ : Finpartition (univ : Finset α),
              (partitionChain α).semigroup t ⊥ σ * fiberUnif (L n) σ y|)
        atTop (𝓝 0)) :
    Tendsto (fun n => discSpatialPathLaw (C n) (h n) hT ⟨⊥, f n⟩)
      atTop (𝓝 ((partitionChain α).pathProbabilityMeasure ⊥ hT)) := by
  let Parts := Finpartition (univ : Finset α)
  refine tendsto_kingman_skorokhod_of_monotone_fdd hT _ ?_ ?_
  · intro n
    exact discSpatialPathLaw_ae_finiteMesh_monotone (C n) (hmono n) (h n) hT ⟨⊥, f n⟩
  · intro m v hv y
    cases m with
    | zero =>
      have hset : {g : D T Parts | ∀ i : Fin 0, g (v i) = y i} = Set.univ := by ext g; simp
      rw [hset]
      simp [Measure.real_def, measure_univ]
    | succ m =>
      rw [(partitionChain α).pathProbabilityMeasure_real_cylinder ⊥ hT v hv y]
      have hlim := discSpatial_macroscopic_fdd_tendsto L C h hh hl1_unif f hl1_macro
        (fun i => (v i : ℝ)) (fun _ _ hij => hv hij) (fun i => (v i).property.1) y
      refine hlim.congr' ?_
      filter_upwards [hh.eventually_ge_atTop 1] with n hhn
      have hmax : max 1 (h n) = h n := max_eq_right hhn
      rw [discSpatialPathLaw_real_cylinder (C n) (h n) hT ⟨⊥, f n⟩ v hv y]
      simp_rw [hmax]

end DiscreteSpatialFDDJ1

end


section

open Finset Filter Topology MeasureTheory ProbabilityTheory Rhone.MarkovChain Rhone.Combinatorics
open Rhone.Analysis SteppingStoneIBD External.RandomTrees.Skorokhod Torus2DFourierGreen

section DiscreteCanningsReduction

variable {α : Type*} [Fintype α] [DecidableEq α]

private theorem spatialConfig_ext {L : ℕ} [NeZero L] {y1 y2 : SpatialConfig α L}
    (h1 : y1.1 = y2.1)
    (h2 : ∀ (C1 : y1.1.parts) (C2 : y2.1.parts), C1.1 = C2.1 → y1.2 C1 = y2.2 C2) :
    y1 = y2 := by
  cases y1 with
  | mk π1 f1 =>
    cases y2 with
    | mk π2 f2 =>
      dsimp only at h1 h2
      subst h1
      congr 1
      funext C
      exact h2 C C rfl

/-- Source: berestycki2009, sec. 5.4, Thm. 5.8, pp. 143–144. -/
abbrev DemeBlocks (L : ℕ) [NeZero L] (x : SpatialConfig α L) (u : FiniteTorus 2 L) : Type _ :=
  {B : x.1.parts // x.2 B = u}

private theorem card_demeBlocks_le (L : ℕ) [NeZero L] (x : SpatialConfig α L)
    (u : FiniteTorus 2 L) :
    Fintype.card (DemeBlocks L x u) ≤ Fintype.card α := by
  have h1 : Fintype.card (DemeBlocks L x u) ≤ Fintype.card x.1.parts :=
    Fintype.card_le_of_injective (fun d => d.1) (fun _ _ h => Subtype.ext h)
  have h2 : Fintype.card x.1.parts ≤ Fintype.card α := by
    rw [Fintype.card_coe]
    exact x.1.card_parts_le_card.trans_eq Finset.card_univ
  exact h1.trans h2

private theorem card_finpartition_le_pow {β : Type*} [Fintype β] [DecidableEq β] :
    Fintype.card (Finpartition (univ : Finset β)) ≤
      (2 ^ Fintype.card β) ^ Fintype.card β := by
  have hinj : Function.Injective (fun σ : Finpartition (univ : Finset β) => σ.part) := by
    intro σ1 σ2 h
    dsimp only at h
    refine finpartition_eq_of_mem_part_iff fun a b => ?_
    rw [congrFun h a]
  have hle := Fintype.card_le_of_injective _ hinj
  rw [Fintype.card_fun, Fintype.card_finset] at hle
  exact hle

private theorem finpartition_eq_bot_of_card_le_one {β : Type*} [Fintype β] [DecidableEq β]
    (hcard : Fintype.card β ≤ 1) (σ : Finpartition (univ : Finset β)) : σ = ⊥ := by
  have hsub : Subsingleton β := Fintype.card_le_one_iff_subsingleton.1 hcard
  refine finpartition_eq_of_mem_part_iff fun a b => ?_
  have hab : b = a := Subsingleton.elim b a
  subst hab
  simp

private theorem bot_part_eq_singleton {β : Type*} [Fintype β] [DecidableEq β] (b : β) :
    (⊥ : Finpartition (univ : Finset β)).part b = {b} :=
  (⊥ : Finpartition (univ : Finset β)).part_eq_of_mem
    (by simp [Finpartition.parts_bot]) (Finset.mem_singleton_self b)

/-- Source: berestycki2009, sec. 5.4, Thm. 5.8, pp. 143–144. -/
noncomputable def demeParent (L : ℕ) [NeZero L] (x : SpatialConfig α L)
    (τ : ∀ u : FiniteTorus 2 L, Finpartition (univ : Finset (DemeBlocks L x u))) (a : α) :
    Σ u : FiniteTorus 2 L, Finset (DemeBlocks L x u) :=
  ⟨x.2 (blockOf x.1 a), (τ (x.2 (blockOf x.1 a))).part ⟨blockOf x.1 a, rfl⟩⟩

private theorem demeParent_of_blockOf_eq (L : ℕ) [NeZero L] (x : SpatialConfig α L)
    (τ : ∀ u : FiniteTorus 2 L, Finpartition (univ : Finset (DemeBlocks L x u)))
    {a b : α} (h : blockOf x.1 a = blockOf x.1 b) :
    demeParent L x τ a = demeParent L x τ b := by
  let F : x.1.parts → Σ u : FiniteTorus 2 L, Finset (DemeBlocks L x u) :=
    fun B => ⟨x.2 B, (τ (x.2 B)).part ⟨B, rfl⟩⟩
  exact congrArg F h

private theorem demeBlocks_val_eq_of_bot_heq (L : ℕ) [NeZero L] (x : SpatialConfig α L)
    {u v : FiniteTorus 2 L} (huv : u = v) (da : DemeBlocks L x u) (db : DemeBlocks L x v)
    (hheq : HEq ((⊥ : Finpartition (univ : Finset (DemeBlocks L x u))).part da)
      ((⊥ : Finpartition (univ : Finset (DemeBlocks L x v))).part db)) :
    da.1 = db.1 := by
  subst huv
  have heq : ({da} : Finset (DemeBlocks L x u)) = {db} := by
    simpa only [bot_part_eq_singleton] using eq_of_heq hheq
  exact congrArg Subtype.val (Finset.singleton_injective heq)

/-- Source: berestycki2009, sec. 5.4, Thm. 5.8, pp. 143–144. -/
noncomputable def mergeByDeme (L : ℕ) [NeZero L] (x : SpatialConfig α L)
    (τ : ∀ u : FiniteTorus 2 L, Finpartition (univ : Finset (DemeBlocks L x u))) :
    SpatialConfig α L :=
  let π' := kerPartition (demeParent L x τ)
  ⟨π', fun C => (demeParent L x τ (Classical.choose (π'.nonempty_of_mem_parts C.2))).1⟩

private theorem le_mergeByDeme_fst (L : ℕ) [NeZero L] (x : SpatialConfig α L)
    (τ : ∀ u : FiniteTorus 2 L, Finpartition (univ : Finset (DemeBlocks L x u))) :
    x.1 ≤ (mergeByDeme L x τ).1 := by
  intro p hp
  obtain ⟨a, ha⟩ := x.1.nonempty_of_mem_parts hp
  refine ⟨(kerPartition (demeParent L x τ)).part a,
    (kerPartition (demeParent L x τ)).part_mem.2 (Finset.mem_univ a), ?_⟩
  intro b hb
  rw [mem_part_kerPartition]
  have hab : blockOf x.1 a = blockOf x.1 b := by
    apply Subtype.ext
    exact (x.1.part_eq_of_mem hp ha).trans (x.1.part_eq_of_mem hp hb).symm
  exact demeParent_of_blockOf_eq L x τ hab

private theorem mergeByDeme_snd_apply (L : ℕ) [NeZero L] (x : SpatialConfig α L)
    (τ : ∀ u : FiniteTorus 2 L, Finpartition (univ : Finset (DemeBlocks L x u)))
    (C : (mergeByDeme L x τ).1.parts) {a : α} (ha : a ∈ C.1) :
    (mergeByDeme L x τ).2 C = x.2 (blockOf x.1 a) := by
  dsimp only [mergeByDeme]
  set π' := kerPartition (demeParent L x τ)
  set a0 := Classical.choose (π'.nonempty_of_mem_parts C.2)
  have ha0 : a0 ∈ C.1 := Classical.choose_spec (π'.nonempty_of_mem_parts C.2)
  have hmem : a ∈ π'.part a0 := by
    rw [π'.part_eq_of_mem C.2 ha0]
    exact ha
  have heq : demeParent L x τ a0 = demeParent L x τ a := (mem_part_kerPartition _).1 hmem
  rw [heq]
  rfl

private theorem mergeByDeme_bot (L : ℕ) [NeZero L] (x : SpatialConfig α L) :
    mergeByDeme L x (fun _ => ⊥) = x := by
  have hpart : (mergeByDeme L x (fun _ => ⊥)).1 = x.1 := by
    refine finpartition_eq_of_mem_part_iff fun a b => ?_
    change b ∈ (kerPartition (demeParent L x (fun _ => ⊥))).part a ↔ b ∈ x.1.part a
    rw [mem_part_kerPartition, mem_part_iff_part_eq]
    constructor
    · intro h
      have h1 : x.2 (blockOf x.1 a) = x.2 (blockOf x.1 b) := congrArg Sigma.fst h
      have h2 := (Sigma.ext_iff.1 h).2
      have hblk := demeBlocks_val_eq_of_bot_heq L x h1 ⟨blockOf x.1 a, rfl⟩
        ⟨blockOf x.1 b, rfl⟩ h2
      exact (congrArg Subtype.val hblk).symm
    · intro h
      exact demeParent_of_blockOf_eq L x (fun _ => ⊥) (Subtype.ext h.symm)
  refine spatialConfig_ext hpart fun C1 C2 hC => ?_
  obtain ⟨a, ha⟩ := (mergeByDeme L x (fun _ => ⊥)).1.nonempty_of_mem_parts C1.2
  rw [mergeByDeme_snd_apply L x (fun _ => ⊥) C1 ha]
  have ha2 : a ∈ C2.1 := hC ▸ ha
  have hblk : blockOf x.1 a = C2 := Subtype.ext (x.1.part_eq_of_mem C2.2 ha2)
  rw [hblk]

private theorem mergeByDeme_singlePair (L : ℕ) [NeZero L] (x : SpatialConfig α L)
    (u : FiniteTorus 2 L) (d1 d2 : DemeBlocks L x u) (hd : d1 ≠ d2) :
    let τ : ∀ v : FiniteTorus 2 L, Finpartition (univ : Finset (DemeBlocks L x v)) :=
      fun v =>
        if hv : v = u then
          hv ▸ mergeBlocks (⊥ : Finpartition (univ : Finset (DemeBlocks L x u))) {{d1}, {d2}}
        else ⊥
    mergeByDeme L x τ = mergeConfig L x.2 {d1.1.1, d2.1.1} := by
  intro τ
  have hsub_u : ({{d1}, {d2}} : Finset (Finset (DemeBlocks L x u))) ⊆
      (⊥ : Finpartition (univ : Finset (DemeBlocks L x u))).parts := by
    intro s hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl <;> simp [Finpartition.parts_bot]
  have hsub_x : ({d1.1.1, d2.1.1} : Finset (Finset α)) ⊆ x.1.parts :=
    pair_subset_parts d1.1 d2.1
  have hpart : (mergeByDeme L x τ).1 = mergeBlocks x.1 {d1.1.1, d2.1.1} := by
    refine finpartition_eq_of_mem_part_iff fun a b => ?_
    change b ∈ (kerPartition (demeParent L x τ)).part a ↔
      b ∈ (mergeBlocks x.1 {d1.1.1, d2.1.1}).part a
    rw [mem_part_kerPartition, mem_part_mergeBlocks hsub_x (Finset.insert_nonempty _ _)]
    have hmem_pair (c : α) : x.1.part c ∈ ({d1.1.1, d2.1.1} : Finset (Finset α)) ↔
        blockOf x.1 c = d1.1 ∨ blockOf x.1 c = d2.1 := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact or_congr ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
        ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
    rw [hmem_pair, hmem_pair]
    constructor
    · intro h
      have h1 : x.2 (blockOf x.1 a) = x.2 (blockOf x.1 b) := congrArg Sigma.fst h
      have h2 := (Sigma.ext_iff.1 h).2
      by_cases hu : x.2 (blockOf x.1 a) = u
      · have hbu : x.2 (blockOf x.1 b) = u := h1.symm.trans hu
        have hda_mem : (⟨blockOf x.1 b, hbu⟩ : DemeBlocks L x u) ∈
            (mergeBlocks (⊥ : Finpartition (univ : Finset (DemeBlocks L x u))) {{d1}, {d2}}).part
              ⟨blockOf x.1 a, hu⟩ := by
          have heq_part :
              (mergeBlocks (⊥ : Finpartition (univ : Finset (DemeBlocks L x u))) {{d1}, {d2}}).part
                ⟨blockOf x.1 a, hu⟩ =
              (mergeBlocks (⊥ : Finpartition (univ : Finset (DemeBlocks L x u))) {{d1}, {d2}}).part
                ⟨blockOf x.1 b, hbu⟩ := by
            have hτa : HEq ((τ (x.2 (blockOf x.1 a))).part ⟨blockOf x.1 a, rfl⟩)
                ((mergeBlocks (⊥ : Finpartition (univ : Finset (DemeBlocks L x u)))
                  {{d1}, {d2}}).part ⟨blockOf x.1 a, hu⟩) := by
              cases hu; simp [τ]
            have hτb : HEq ((τ (x.2 (blockOf x.1 b))).part ⟨blockOf x.1 b, rfl⟩)
                ((mergeBlocks (⊥ : Finpartition (univ : Finset (DemeBlocks L x u)))
                  {{d1}, {d2}}).part ⟨blockOf x.1 b, hbu⟩) := by
              cases hbu; simp [τ]
            exact eq_of_heq (hτa.symm.trans (h2.trans hτb))
          rw [heq_part]
          exact Finpartition.mem_part _ (Finset.mem_univ _)
        rw [mem_part_mergeBlocks hsub_u (Finset.insert_nonempty _ _),
          bot_part_eq_singleton, bot_part_eq_singleton] at hda_mem
        rcases hda_mem with ⟨ha', hb'⟩ | heq_d
        · refine Or.inl ⟨?_, ?_⟩
          · simp only [Finset.mem_insert, Finset.mem_singleton, Finset.singleton_inj] at ha'
            rcases ha' with ha' | ha'
            · exact Or.inl (congrArg Subtype.val ha')
            · exact Or.inr (congrArg Subtype.val ha')
          · simp only [Finset.mem_insert, Finset.mem_singleton, Finset.singleton_inj] at hb'
            rcases hb' with hb' | hb'
            · exact Or.inl (congrArg Subtype.val hb')
            · exact Or.inr (congrArg Subtype.val hb')
        · have hd_eq := Finset.singleton_injective heq_d
          exact Or.inr (congrArg Subtype.val (congrArg Subtype.val hd_eq))
      · have hτa : τ (x.2 (blockOf x.1 a)) = ⊥ := by dsimp only [τ]; rw [dite_eq_right hu]
        have hτb : τ (x.2 (blockOf x.1 b)) = ⊥ := by
          dsimp only [τ]; rw [dite_eq_right (by rwa [← h1])]
        have h2' : HEq
            ((⊥ : Finpartition (univ : Finset (DemeBlocks L x (x.2 (blockOf x.1 a))))).part
              ⟨blockOf x.1 a, rfl⟩)
            ((⊥ : Finpartition (univ : Finset (DemeBlocks L x (x.2 (blockOf x.1 b))))).part
              ⟨blockOf x.1 b, rfl⟩) := by
          simpa only [demeParent, hτa, hτb] using h2
        have hblk := demeBlocks_val_eq_of_bot_heq L x h1 ⟨blockOf x.1 a, rfl⟩
          ⟨blockOf x.1 b, rfl⟩ h2'
        exact Or.inr (congrArg Subtype.val hblk).symm
    · rintro (⟨ha', hb'⟩ | hba)
      · have hau : x.2 (blockOf x.1 a) = u := by
          rcases ha' with ha' | ha'
          · rw [ha', d1.2]
          · rw [ha', d2.2]
        have hbu : x.2 (blockOf x.1 b) = u := by
          rcases hb' with hb' | hb'
          · rw [hb', d1.2]
          · rw [hb', d2.2]
        have hpart_eq :
            (mergeBlocks (⊥ : Finpartition (univ : Finset (DemeBlocks L x u))) {{d1}, {d2}}).part
              ⟨blockOf x.1 a, hau⟩ =
            (mergeBlocks (⊥ : Finpartition (univ : Finset (DemeBlocks L x u))) {{d1}, {d2}}).part
              ⟨blockOf x.1 b, hbu⟩ := by
          symm
          rw [← mem_part_iff_part_eq, mem_part_mergeBlocks hsub_u (Finset.insert_nonempty _ _),
            bot_part_eq_singleton, bot_part_eq_singleton]
          refine Or.inl ⟨?_, ?_⟩
          · simp only [Finset.mem_insert, Finset.mem_singleton, Finset.singleton_inj]
            rcases ha' with ha' | ha'
            · exact Or.inl (Subtype.ext ha')
            · exact Or.inr (Subtype.ext ha')
          · simp only [Finset.mem_insert, Finset.mem_singleton, Finset.singleton_inj]
            rcases hb' with hb' | hb'
            · exact Or.inl (Subtype.ext hb')
            · exact Or.inr (Subtype.ext hb')
        refine Sigma.ext (hau.trans hbu.symm) ?_
        have hτa : HEq ((τ (x.2 (blockOf x.1 a))).part ⟨blockOf x.1 a, rfl⟩)
            ((mergeBlocks (⊥ : Finpartition (univ : Finset (DemeBlocks L x u))) {{d1}, {d2}}).part
              ⟨blockOf x.1 a, hau⟩) := by
          cases hau; simp [τ]
        have hτb : HEq ((τ (x.2 (blockOf x.1 b))).part ⟨blockOf x.1 b, rfl⟩)
            ((mergeBlocks (⊥ : Finpartition (univ : Finset (DemeBlocks L x u))) {{d1}, {d2}}).part
              ⟨blockOf x.1 b, hbu⟩) := by
          cases hbu; simp [τ]
        exact hτa.trans ((heq_of_eq hpart_eq).trans hτb.symm)
      · exact demeParent_of_blockOf_eq L x τ (Subtype.ext hba.symm)
  refine spatialConfig_ext hpart fun C1 C2 hC => ?_
  obtain ⟨a, ha⟩ := (mergeByDeme L x τ).1.nonempty_of_mem_parts C1.2
  rw [mergeByDeme_snd_apply L x τ C1 ha]
  have ha2 : a ∈ C2.1 := hC ▸ ha
  dsimp only [mergeConfig, mergeLoc]
  split_ifs with hmem hex
  · have hblk : blockOf x.1 a = ⟨C2.1, hmem⟩ := Subtype.ext (x.1.part_eq_of_mem hmem ha2)
    rw [hblk]
  · have hC2_eq : C2.1 = ({d1.1.1, d2.1.1} : Finset (Finset α)).sup id := by
      have hparts := parts_mergeBlocks hsub_x (Finset.insert_nonempty _ _)
      have hC2 : C2.1 ∈ insert (({d1.1.1, d2.1.1} : Finset (Finset α)).sup id)
          (x.1.parts \ {d1.1.1, d2.1.1}) := hparts ▸ C2.2
      rw [Finset.mem_insert, Finset.mem_sdiff] at hC2
      rcases hC2 with h | ⟨h, _⟩
      · exact h
      · exact (hmem h).elim
    rw [hC2_eq, Finset.mem_sup] at ha2
    obtain ⟨B, hB, haB⟩ := ha2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hB
    have hlhs : x.2 (blockOf x.1 a) = u := by
      rcases hB with rfl | rfl
      · have hblk : blockOf x.1 a = d1.1 := Subtype.ext (x.1.part_eq_of_mem d1.1.2 haB)
        rw [hblk, d1.2]
      · have hblk : blockOf x.1 a = d2.1 := Subtype.ext (x.1.part_eq_of_mem d2.1.2 haB)
        rw [hblk, d2.2]
    set b0 := Classical.choose hex
    have hch : b0.1 ∈ ({d1.1.1, d2.1.1} : Finset (Finset α)) := Classical.choose_spec hex
    simp only [Finset.mem_insert, Finset.mem_singleton] at hch
    have hrhs : x.2 b0 = u := by
      rcases hch with h | h
      · have heq : b0 = d1.1 := Subtype.ext h
        rw [heq, d1.2]
      · have heq : b0 = d2.1 := Subtype.ext h
        rw [heq, d2.2]
    exact hlhs.trans hrhs.symm
  · exfalso
    exact hex ⟨d1.1, Finset.mem_insert_self _ _⟩

/-- Source: berestycki2009, sec. 5.4, Thm. 5.8, pp. 143–144. -/
noncomputable def torus2DiscCanningsCoalMatrix (α : Type*) [Fintype α] [DecidableEq α]
    (L : ℕ) [NeZero L] {N : ℕ} {Ω : Type*} [Fintype Ω] (M : CanningsModel N Ω) :
    Matrix (SpatialConfig α L) (SpatialConfig α L) ℝ :=
  fun x y =>
    ∑ τ : ∀ u : FiniteTorus 2 L, Finpartition (univ : Finset (DemeBlocks L x u)),
      if mergeByDeme L x τ = y then
        ∏ u : FiniteTorus 2 L, M.ancestralMatrix (DemeBlocks L x u) ⊥ (τ u)
      else 0

theorem torus2DiscCanningsCoalMatrix_nonneg (L : ℕ) [NeZero L] {N : ℕ} {Ω : Type*}
    [Fintype Ω] (M : CanningsModel N Ω) (x y : SpatialConfig α L) :
    0 ≤ torus2DiscCanningsCoalMatrix α L M x y := by
  unfold torus2DiscCanningsCoalMatrix
  refine Finset.sum_nonneg fun τ _ => ?_
  split_ifs
  · exact Finset.prod_nonneg fun u _ => M.ancestralMatrix_nonneg ⊥ (τ u)
  · norm_num

theorem torus2DiscCanningsCoalMatrix_row_sum (L : ℕ) [NeZero L] {N : ℕ} {Ω : Type*}
    [Fintype Ω] (M : CanningsModel N Ω) (hN : Fintype.card α ≤ N) (x : SpatialConfig α L) :
    ∑ y : SpatialConfig α L, torus2DiscCanningsCoalMatrix α L M x y = 1 := by
  unfold torus2DiscCanningsCoalMatrix
  rw [Finset.sum_comm]
  have h1 :
      ∑ τ : ∀ u : FiniteTorus 2 L, Finpartition (univ : Finset (DemeBlocks L x u)),
          ∑ y : SpatialConfig α L,
            (if mergeByDeme L x τ = y then
              ∏ u : FiniteTorus 2 L, M.ancestralMatrix (DemeBlocks L x u) ⊥ (τ u)
            else 0) =
        ∑ τ : ∀ u : FiniteTorus 2 L, Finpartition (univ : Finset (DemeBlocks L x u)),
          ∏ u : FiniteTorus 2 L, M.ancestralMatrix (DemeBlocks L x u) ⊥ (τ u) := by
    refine Finset.sum_congr rfl fun τ _ => ?_
    simp
  rw [h1, ← Fintype.prod_sum (f := fun u σ => M.ancestralMatrix (DemeBlocks L x u) ⊥ σ)]
  refine Finset.prod_eq_one fun u _ =>
    M.ancestralMatrix_row_sum ((card_demeBlocks_le L x u).trans hN) ⊥

theorem torus2DiscCanningsCoalMatrix_mono (L : ℕ) [NeZero L] {N : ℕ} {Ω : Type*}
    [Fintype Ω] (M : CanningsModel N Ω) {x y : SpatialConfig α L}
    (h : torus2DiscCanningsCoalMatrix α L M x y ≠ 0) : x.1 ≤ y.1 := by
  unfold torus2DiscCanningsCoalMatrix at h
  obtain ⟨τ, _, hτ⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  split_ifs at hτ with hmerge
  · subst hmerge
    exact le_mergeByDeme_fst L x τ
  · exact (hτ rfl).elim

/-- Source: berestycki2009, sec. 5.4, Thm. 5.8, pp. 143–144. -/
noncomputable def torus2DiscCanningsChain (α : Type*) [Fintype α] [DecidableEq α]
    (L : ℕ) [NeZero L] {m : ℝ} (hm : m ∈ Set.Icc (0 : ℝ) 1) {N : ℕ} {Ω : Type*}
    [Fintype Ω] (M : CanningsModel N Ω) (hN : Fintype.card α ≤ N) :
    FinChain (SpatialConfig α L) where
  P := torus2DiscWalkMatrix α L hm * torus2DiscCanningsCoalMatrix α L M
  nonneg x y := by
    rw [Matrix.mul_apply]
    exact Finset.sum_nonneg fun z _ =>
      mul_nonneg (torus2DiscWalkMatrix_nonneg L hm x z)
        (torus2DiscCanningsCoalMatrix_nonneg L M z y)
  row_sum x := by
    simp_rw [Matrix.mul_apply]
    rw [Finset.sum_comm]
    refine (Finset.sum_congr rfl fun z _ => ?_).trans (torus2DiscWalkMatrix_row_sum L hm x)
    rw [← Finset.mul_sum, torus2DiscCanningsCoalMatrix_row_sum L M hN z, mul_one]

theorem torus2DiscCanningsChain_P_mono (L : ℕ) [NeZero L] {m : ℝ}
    (hm : m ∈ Set.Icc (0 : ℝ) 1) {N : ℕ} {Ω : Type*} [Fintype Ω]
    (M : CanningsModel N Ω) (hN : Fintype.card α ≤ N) {x y : SpatialConfig α L}
    (h : (torus2DiscCanningsChain α L hm M hN).P x y ≠ 0) : x.1 ≤ y.1 := by
  change (torus2DiscWalkMatrix α L hm * torus2DiscCanningsCoalMatrix α L M) x y ≠ 0 at h
  rw [Matrix.mul_apply] at h
  obtain ⟨z, _, hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have h1 : torus2DiscWalkMatrix α L hm x z ≠ 0 := left_ne_zero_of_mul hz
  have h2 : torus2DiscCanningsCoalMatrix α L M z y ≠ 0 := right_ne_zero_of_mul hz
  have hxz : x.1 = z.1 := by
    unfold torus2DiscWalkMatrix at h1
    split_ifs at h1 with heq
    · exact heq
    · exact (h1 rfl).elim
  rw [hxz]
  exact torus2DiscCanningsCoalMatrix_mono L M h2

private theorem l1_eq_two_mul_sum_pos_sub {S : Type*} [Fintype S] (a b : S → ℝ)
    (ha : ∑ y, a y = 1) (hb : ∑ y, b y = 1) :
    ∑ y, |a y - b y| = 2 * ∑ y, max (b y - a y) 0 := by
  have hpt (y : S) : |a y - b y| = 2 * max (b y - a y) 0 + (a y - b y) := by
    rcases le_total (a y) (b y) with h | h
    · rw [abs_of_nonpos (sub_nonpos.2 h), max_eq_left (sub_nonneg.2 h)]; ring
    · rw [abs_of_nonneg (sub_nonneg.2 h), max_eq_right (sub_nonpos.2 h)]; ring
  simp_rw [hpt]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, ha, hb, sub_self, add_zero]

private theorem one_sub_sum_le_prod_one_sub {ι : Type*} (s : Finset ι)
    (r : ι → ℝ) (hr : ∀ i ∈ s, 0 ≤ r i ∧ r i ≤ 1) :
    1 - ∑ i ∈ s, r i ≤ ∏ i ∈ s, (1 - r i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have ha0 : 0 ≤ r a := (hr a (Finset.mem_insert_self a s)).1
    have ha1 : r a ≤ 1 := (hr a (Finset.mem_insert_self a s)).2
    have ih' := ih (fun i hi => hr i (Finset.mem_insert_of_mem hi))
    have hsum0 : 0 ≤ ∑ i ∈ s, r i :=
      Finset.sum_nonneg fun i hi => (hr i (Finset.mem_insert_of_mem hi)).1
    have hmul : (1 - r a) * (1 - ∑ i ∈ s, r i) ≤ (1 - r a) * ∏ i ∈ s, (1 - r i) :=
      mul_le_mul_of_nonneg_left ih' (by linarith)
    nlinarith

private theorem pi_prod_l1_sub_le {κ : Type*} [Fintype κ] [DecidableEq κ]
    {β : κ → Type*} [∀ i, Fintype (β i)]
    (p q : ∀ i, β i → ℝ)
    (hp0 : ∀ i x, 0 ≤ p i x) (hp1 : ∀ i, ∑ x, p i x = 1)
    (hq0 : ∀ i x, 0 ≤ q i x) (hq1 : ∀ i, ∑ x, q i x = 1) :
    ∑ τ : ∀ i, β i, |∏ i, p i (τ i) - ∏ i, q i (τ i)| ≤
      ∑ i : κ, ∑ x : β i, |p i x - q i x| := by
  have hgen : ∀ s : Finset κ,
      ∑ τ : ∀ i, β i, (∏ i ∈ sᶜ, p i (τ i)) * |∏ i ∈ s, p i (τ i) - ∏ i ∈ s, q i (τ i)| ≤
        ∑ i ∈ s, ∑ x : β i, |p i x - q i x| := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      have htri (τ : ∀ i, β i) :
          (∏ i ∈ (insert a s)ᶜ, p i (τ i)) *
              |∏ i ∈ insert a s, p i (τ i) - ∏ i ∈ insert a s, q i (τ i)| ≤
            (∏ i : κ, if i = a then |p i (τ i) - q i (τ i)|
              else if i ∈ s then q i (τ i) else p i (τ i)) +
            (∏ i ∈ sᶜ, p i (τ i)) * |∏ i ∈ s, p i (τ i) - ∏ i ∈ s, q i (τ i)| := by
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        have hcomp_nonneg : 0 ≤ ∏ i ∈ (insert a s)ᶜ, p i (τ i) :=
          Finset.prod_nonneg fun i _ => hp0 i (τ i)
        have hq_nonneg : 0 ≤ ∏ i ∈ s, q i (τ i) :=
          Finset.prod_nonneg fun i _ => hq0 i (τ i)
        have hsplit : p a (τ a) * ∏ i ∈ s, p i (τ i) - q a (τ a) * ∏ i ∈ s, q i (τ i) =
            (p a (τ a) - q a (τ a)) * ∏ i ∈ s, q i (τ i) +
              p a (τ a) * (∏ i ∈ s, p i (τ i) - ∏ i ∈ s, q i (τ i)) := by ring
        have habs : |p a (τ a) * ∏ i ∈ s, p i (τ i) - q a (τ a) * ∏ i ∈ s, q i (τ i)| ≤
            |p a (τ a) - q a (τ a)| * (∏ i ∈ s, q i (τ i)) +
              p a (τ a) * |∏ i ∈ s, p i (τ i) - ∏ i ∈ s, q i (τ i)| := by
          rw [hsplit]
          calc |(p a (τ a) - q a (τ a)) * ∏ i ∈ s, q i (τ i) +
                  p a (τ a) * (∏ i ∈ s, p i (τ i) - ∏ i ∈ s, q i (τ i))|
              ≤ |(p a (τ a) - q a (τ a)) * ∏ i ∈ s, q i (τ i)| +
                  |p a (τ a) * (∏ i ∈ s, p i (τ i) - ∏ i ∈ s, q i (τ i))| := abs_add_le _ _
            _ = |p a (τ a) - q a (τ a)| * (∏ i ∈ s, q i (τ i)) +
                  p a (τ a) * |∏ i ∈ s, p i (τ i) - ∏ i ∈ s, q i (τ i)| := by
                rw [abs_mul, abs_mul, abs_of_nonneg hq_nonneg, abs_of_nonneg (hp0 a (τ a))]
        have hmul := mul_le_mul_of_nonneg_left habs hcomp_nonneg
        rw [mul_add] at hmul
        have hterm1 : (∏ i ∈ (insert a s)ᶜ, p i (τ i)) *
              (|p a (τ a) - q a (τ a)| * ∏ i ∈ s, q i (τ i)) =
            ∏ i : κ, if i = a then |p i (τ i) - q i (τ i)|
              else if i ∈ s then q i (τ i) else p i (τ i) := by
          have huniv : (Finset.univ : Finset κ) = insert a (s ∪ (insert a s)ᶜ) := by
            ext i; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union,
              Finset.mem_compl, true_iff]; tauto
          have hna : a ∉ s ∪ (insert a s)ᶜ := by simp [ha]
          have hdisj : Disjoint s (insert a s)ᶜ := by
            rw [Finset.disjoint_left]; intro i hi; simp [hi]
          conv_rhs => rw [huniv, Finset.prod_insert hna, Finset.prod_union hdisj]
          rw [ite_eq_left rfl]
          have hps : ∏ i ∈ s, (if i = a then |p i (τ i) - q i (τ i)|
              else if i ∈ s then q i (τ i) else p i (τ i)) = ∏ i ∈ s, q i (τ i) := by
            refine Finset.prod_congr rfl fun i hi => ?_
            have hne : i ≠ a := fun h => ha (h ▸ hi)
            rw [ite_eq_right hne, ite_eq_left hi]
          have hpc : ∏ i ∈ (insert a s)ᶜ, (if i = a then |p i (τ i) - q i (τ i)|
              else if i ∈ s then q i (τ i) else p i (τ i)) =
              ∏ i ∈ (insert a s)ᶜ, p i (τ i) := by
            refine Finset.prod_congr rfl fun i hi => ?_
            rw [Finset.mem_compl, Finset.mem_insert, not_or] at hi
            rw [ite_eq_right hi.1, ite_eq_right hi.2]
          rw [hps, hpc]; ring
        have hterm2 : (∏ i ∈ (insert a s)ᶜ, p i (τ i)) *
              (p a (τ a) * |∏ i ∈ s, p i (τ i) - ∏ i ∈ s, q i (τ i)|) =
            (∏ i ∈ sᶜ, p i (τ i)) * |∏ i ∈ s, p i (τ i) - ∏ i ∈ s, q i (τ i)| := by
          have hsc : sᶜ = insert a (insert a s)ᶜ := by
            ext i; by_cases hia : i = a <;> simp [hia, ha]
          have hna' : a ∉ (insert a s)ᶜ := by simp
          rw [hsc, Finset.prod_insert hna']; ring
        rw [hterm1, hterm2] at hmul
        exact hmul
      calc ∑ τ : ∀ i, β i, (∏ i ∈ (insert a s)ᶜ, p i (τ i)) *
              |∏ i ∈ insert a s, p i (τ i) - ∏ i ∈ insert a s, q i (τ i)|
          ≤ ∑ τ : ∀ i, β i,
              ((∏ i : κ, if i = a then |p i (τ i) - q i (τ i)|
                else if i ∈ s then q i (τ i) else p i (τ i)) +
              (∏ i ∈ sᶜ, p i (τ i)) * |∏ i ∈ s, p i (τ i) - ∏ i ∈ s, q i (τ i)|) :=
            Finset.sum_le_sum fun τ _ => htri τ
        _ = (∑ τ : ∀ i, β i, ∏ i : κ, if i = a then |p i (τ i) - q i (τ i)|
              else if i ∈ s then q i (τ i) else p i (τ i)) +
            ∑ τ : ∀ i, β i, (∏ i ∈ sᶜ, p i (τ i)) *
              |∏ i ∈ s, p i (τ i) - ∏ i ∈ s, q i (τ i)| := Finset.sum_add_distrib
        _ ≤ (∑ x : β a, |p a x - q a x|) + ∑ i ∈ s, ∑ x : β i, |p i x - q i x| := by
            refine add_le_add ?_ ih
            rw [← Fintype.prod_sum (f := fun i x =>
              if i = a then |p i x - q i x| else if i ∈ s then q i x else p i x)]
            rw [Finset.prod_eq_single a]
            · simp
            · intro i _ hia
              have heq : (∑ x : β i,
                  if i = a then |p i x - q i x| else if i ∈ s then q i x else p i x) =
                  if i ∈ s then ∑ x : β i, q i x else ∑ x : β i, p i x := by
                by_cases his : i ∈ s
                · rw [ite_eq_left his]
                  exact Finset.sum_congr rfl fun x _ => by rw [ite_eq_right hia, ite_eq_left his]
                · rw [ite_eq_right his]
                  exact Finset.sum_congr rfl fun x _ => by rw [ite_eq_right hia, ite_eq_right his]
              rw [heq]
              split_ifs
              · exact hq1 i
              · exact hp1 i
            · intro hnot; exact (hnot (Finset.mem_univ a)).elim
  have h := hgen Finset.univ
  simpa using h

private theorem sum_choose_demeBlocks_eq_colocPairs (L : ℕ) [NeZero L] (x : SpatialConfig α L) :
    ∑ u : FiniteTorus 2 L, (Fintype.card (DemeBlocks L x u)).choose 2 = (colocPairs L x).card := by
  have heq (u : FiniteTorus 2 L) :
      (Fintype.card (DemeBlocks L x u)).choose 2 =
        ((colocPairs L x).filter fun s => ∀ B : x.1.parts, B.1 ∈ s → x.2 B = u).card := by
    have hcard_u : (Fintype.card (DemeBlocks L x u)).choose 2 =
        ((Finset.univ : Finset (DemeBlocks L x u)).powersetCard 2).card := by
      rw [Finset.card_powersetCard, Finset.card_univ]
    rw [hcard_u]
    refine Finset.card_bij (fun t _ => t.image fun d => d.1.1) ?_ ?_ ?_
    · intro t ht
      rw [Finset.mem_powersetCard] at ht
      rw [Finset.mem_filter]
      have hinj : Set.InjOn (fun d : DemeBlocks L x u => d.1.1) t :=
        fun d1 _ d2 _ h => Subtype.ext (Subtype.ext h)
      have hcard_im : (t.image fun d : DemeBlocks L x u => d.1.1).card = 2 := by
        rw [Finset.card_image_of_injOn hinj, ht.2]
      have hsub_im : (t.image fun d : DemeBlocks L x u => d.1.1) ⊆ x.1.parts := by
        intro B hB
        obtain ⟨d, _, rfl⟩ := Finset.mem_image.1 hB
        exact d.1.2
      have hcol : pairCoLocated L x.2 (t.image fun d : DemeBlocks L x u => d.1.1) := by
        intro a ha b hb
        obtain ⟨da, _, hda⟩ := Finset.mem_image.1 ha
        obtain ⟨db, _, hdb⟩ := Finset.mem_image.1 hb
        have ha_eq : a = da.1 := Subtype.ext hda.symm
        have hb_eq : b = db.1 := Subtype.ext hdb.symm
        rw [ha_eq, hb_eq, da.2, db.2]
      refine ⟨?_, fun B hB => ?_⟩
      · rw [colocPairs, Finset.mem_filter, Finset.mem_powersetCard]
        exact ⟨⟨hsub_im, hcard_im⟩, hcol⟩
      · obtain ⟨d, _, hd⟩ := Finset.mem_image.1 hB
        have hBd : B = d.1 := Subtype.ext hd.symm
        rw [hBd, d.2]
    · intro t1 _ t2 _ heq_im
      ext d
      constructor
      · intro hd1
        have hmem : d.1.1 ∈ t2.image (fun d' : DemeBlocks L x u => d'.1.1) :=
          heq_im ▸ Finset.mem_image_of_mem _ hd1
        obtain ⟨d', hd2, heq'⟩ := Finset.mem_image.1 hmem
        have : d' = d := Subtype.ext (Subtype.ext heq')
        rwa [← this]
      · intro hd2
        have hmem : d.1.1 ∈ t1.image (fun d' : DemeBlocks L x u => d'.1.1) :=
          heq_im.symm ▸ Finset.mem_image_of_mem _ hd2
        obtain ⟨d', hd1, heq'⟩ := Finset.mem_image.1 hmem
        have : d' = d := Subtype.ext (Subtype.ext heq')
        rwa [← this]
    · intro s hs
      rw [Finset.mem_filter, colocPairs, Finset.mem_filter, Finset.mem_powersetCard] at hs
      obtain ⟨⟨⟨hsub, hcard2⟩, _⟩, hloc⟩ := hs
      obtain ⟨B1, B2, hne, rfl⟩ := Finset.card_eq_two.1 hcard2
      have hB1 : B1 ∈ x.1.parts := hsub (Finset.mem_insert_self _ _)
      have hB2 : B2 ∈ x.1.parts := hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      let d1 : DemeBlocks L x u := ⟨⟨B1, hB1⟩, hloc ⟨B1, hB1⟩ (Finset.mem_insert_self _ _)⟩
      let d2 : DemeBlocks L x u :=
        ⟨⟨B2, hB2⟩, hloc ⟨B2, hB2⟩ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩
      have hdne : d1 ≠ d2 := fun h => hne (congrArg Subtype.val (congrArg Subtype.val h))
      refine ⟨{d1, d2}, Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, Finset.card_pair hdne⟩,
        by ext B; simp [d1, d2]⟩
  simp_rw [heq]
  have hpart_fib : ∀ s ∈ colocPairs L x,
      ∃! u : FiniteTorus 2 L, ∀ B : x.1.parts, B.1 ∈ s → x.2 B = u := by
    intro s hs
    rw [colocPairs, Finset.mem_filter, Finset.mem_powersetCard] at hs
    obtain ⟨⟨hsub, hcard2⟩, hcol⟩ := hs
    obtain ⟨B1, B2, _, rfl⟩ := Finset.card_eq_two.1 hcard2
    have hB1 : B1 ∈ x.1.parts := hsub (Finset.mem_insert_self _ _)
    refine ⟨x.2 ⟨B1, hB1⟩, fun B hB => hcol B hB ⟨B1, hB1⟩ (Finset.mem_insert_self _ _), ?_⟩
    intro u hu
    exact (hu ⟨B1, hB1⟩ (Finset.mem_insert_self _ _)).symm
  have hsum_eq :
      ∑ u : FiniteTorus 2 L,
          ((colocPairs L x).filter fun s => ∀ B : x.1.parts, B.1 ∈ s → x.2 B = u).card =
        ∑ s ∈ colocPairs L x, 1 := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s hs => ?_
    obtain ⟨u0, hu0, huniq⟩ := hpart_fib s hs
    rw [Finset.sum_eq_single u0]
    · rw [ite_eq_left hu0]
    · intro u _ hne
      rw [ite_eq_right (fun hu => hne (huniq u hu))]
    · intro hnot; exact (hnot (Finset.mem_univ u0)).elim
  rw [hsum_eq, Finset.sum_const, smul_eq_mul, mul_one]

private noncomputable def demePairDist (L : ℕ) [NeZero L] (x : SpatialConfig α L) (c : ℝ)
    (u : FiniteTorus 2 L) (σ : Finpartition (univ : Finset (DemeBlocks L x u))) : ℝ :=
  (1 : Matrix (Finpartition (univ : Finset (DemeBlocks L x u))) _ ℝ) ⊥ σ + c * partitionQ ⊥ σ

private noncomputable def demeProdDist (L : ℕ) [NeZero L] (x : SpatialConfig α L) (c : ℝ)
    (y : SpatialConfig α L) : ℝ :=
  ∑ τ : ∀ u : FiniteTorus 2 L, Finpartition (univ : Finset (DemeBlocks L x u)),
    if mergeByDeme L x τ = y then ∏ u : FiniteTorus 2 L, demePairDist L x c u (τ u) else 0

private theorem demePairDist_nonneg (L : ℕ) [NeZero L] (x : SpatialConfig α L) {c : ℝ}
    (hc0 : 0 ≤ c) (hc_small : ((Fintype.card α).choose 2 : ℝ) * c ≤ 1)
    (u : FiniteTorus 2 L) (σ : Finpartition (univ : Finset (DemeBlocks L x u))) :
    0 ≤ demePairDist L x c u σ := by
  dsimp only [demePairDist]
  by_cases hσ : σ = ⊥
  · subst hσ
    rw [Matrix.one_apply_eq, partitionQ, ite_eq_right (self_notMem_merges ⊥), ite_eq_left rfl,
      coalRate_cast_eq_choose]
    have hcard_bot : (⊥ : Finpartition (univ : Finset (DemeBlocks L x u))).parts.card =
        Fintype.card (DemeBlocks L x u) := by simp
    rw [hcard_bot]
    have hle : ((Fintype.card (DemeBlocks L x u)).choose 2 : ℝ) ≤
        ((Fintype.card α).choose 2 : ℝ) := by
      exact_mod_cast Nat.choose_le_choose 2 (card_demeBlocks_le L x u)
    have hmul : c * ((Fintype.card (DemeBlocks L x u)).choose 2 : ℝ) ≤
        ((Fintype.card α).choose 2 : ℝ) * c := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right hle hc0
    nlinarith
  · rw [Matrix.one_apply_ne (Ne.symm hσ), zero_add, partitionQ, ite_eq_right hσ]
    split_ifs
    · linarith
    · norm_num

private theorem demePairDist_sum (L : ℕ) [NeZero L] (x : SpatialConfig α L) (c : ℝ)
    (u : FiniteTorus 2 L) :
    ∑ σ : Finpartition (univ : Finset (DemeBlocks L x u)), demePairDist L x c u σ = 1 := by
  dsimp only [demePairDist]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have h1 : ∑ σ : Finpartition (univ : Finset (DemeBlocks L x u)),
      (1 : Matrix (Finpartition (univ : Finset (DemeBlocks L x u))) _ ℝ) ⊥ σ = 1 := by
    simp [Matrix.one_apply]
  have hQ : ∑ σ : Finpartition (univ : Finset (DemeBlocks L x u)), partitionQ ⊥ σ = 0 :=
    (partitionChain (DemeBlocks L x u)).row_sum ⊥
  rw [h1, hQ, mul_zero, add_zero]

private theorem demeProdDist_sum (L : ℕ) [NeZero L] (x : SpatialConfig α L) (c : ℝ) :
    ∑ y : SpatialConfig α L, demeProdDist L x c y = 1 := by
  dsimp only [demeProdDist]
  rw [Finset.sum_comm]
  have h1 :
      ∑ τ : ∀ u : FiniteTorus 2 L, Finpartition (univ : Finset (DemeBlocks L x u)),
          ∑ y : SpatialConfig α L,
            (if mergeByDeme L x τ = y then
              ∏ u : FiniteTorus 2 L, demePairDist L x c u (τ u)
            else 0) =
        ∑ τ : ∀ u : FiniteTorus 2 L, Finpartition (univ : Finset (DemeBlocks L x u)),
          ∏ u : FiniteTorus 2 L, demePairDist L x c u (τ u) :=
    Finset.sum_congr rfl fun τ _ => by simp
  rw [h1, ← Fintype.prod_sum (f := demePairDist L x c)]
  exact Finset.prod_eq_one fun u _ => demePairDist_sum L x c u

private theorem torus2DiscPairCoalMatrix_one_sub_diag_eq (L : ℕ) [NeZero L] (c : ℝ)
    (x : SpatialConfig α L) :
    1 - torus2DiscPairCoalMatrix α L c x x = c * ((colocPairs L x).card : ℝ) := by
  unfold torus2DiscPairCoalMatrix
  rw [ite_eq_left rfl]
  have hsum0 : ∑ s ∈ colocPairs L x, (if x = mergeConfig L x.2 s then c else 0) = 0 := by
    refine Finset.sum_eq_zero fun s hs => ?_
    rw [ite_eq_right]
    intro heq
    have hcard_eq : x.1.parts.card = (mergeBlocks x.1 s).parts.card := by
      have h1 : x.1 = (mergeConfig L x.2 s).1 := congrArg Sigma.fst heq
      exact congrArg (fun π : Finpartition (univ : Finset α) => π.parts.card) h1
    rw [colocPairs, Finset.mem_filter, Finset.mem_powersetCard] at hs
    have hdrop : (mergeBlocks x.1 s).parts.card + 1 = x.1.parts.card := by
      have hne : s.Nonempty := Finset.card_pos.1 (by omega)
      rw [parts_mergeBlocks hs.1.1 hne, Finset.card_insert_of_notMem,
        Finset.card_sdiff_of_subset hs.1.1, hs.1.2]
      · have hle : 2 ≤ x.1.parts.card := by have := Finset.card_le_card hs.1.1; omega
        omega
      · intro hmem
        have hmem' := (Finset.mem_sdiff.1 hmem).1
        obtain ⟨B1, B2, hBne, rfl⟩ := Finset.card_eq_two.1 hs.1.2
        have hB1 : B1 ∈ x.1.parts := hs.1.1 (Finset.mem_insert_self _ _)
        have hB2 : B2 ∈ x.1.parts :=
          hs.1.1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        obtain ⟨a1, ha1⟩ := x.1.nonempty_of_mem_parts hB1
        obtain ⟨a2, ha2⟩ := x.1.nonempty_of_mem_parts hB2
        have hsup : ({B1, B2} : Finset (Finset α)).sup id = B1 ∪ B2 := by simp
        rw [hsup] at hmem'
        have h1 : B1 = B1 ∪ B2 := (x.1.part_eq_of_mem hB1 ha1).symm.trans
          (x.1.part_eq_of_mem hmem' (Finset.mem_union_left B2 ha1))
        have h2 : B2 = B1 ∪ B2 := (x.1.part_eq_of_mem hB2 ha2).symm.trans
          (x.1.part_eq_of_mem hmem' (Finset.mem_union_right B1 ha2))
        exact hBne (h1.trans h2.symm)
    omega
  rw [hsum0, add_zero]
  ring

private theorem torus2DiscCannings_oneStep_term1_le (L : ℕ) [NeZero L] {N : ℕ} {Ω : Type*}
    [Fintype Ω] (M : CanningsModel N Ω) (hN : Fintype.card α ≤ N) (hc0 : 0 < M.pairCoalProb)
    (hc_small : ((Fintype.card α).choose 2 : ℝ) * M.pairCoalProb ≤ 1)
    (x : SpatialConfig α L) :
    ∑ y : SpatialConfig α L,
        |torus2DiscCanningsCoalMatrix α L M x y - demeProdDist L x M.pairCoalProb y| ≤
      ((((2 ^ Fintype.card α) ^ Fintype.card α : ℕ) : ℝ) ^ 2 *
        (M.expansionRemainder (Fintype.card α) / M.pairCoalProb)) *
        (1 - torus2DiscPairCoalMatrix α L M.pairCoalProb x x) := by
  let c := M.pairCoalProb
  let B : ℝ := (((2 ^ Fintype.card α) ^ Fintype.card α : ℕ) : ℝ)
  have hle_tau :
      ∑ y : SpatialConfig α L, |torus2DiscCanningsCoalMatrix α L M x y - demeProdDist L x c y| ≤
        ∑ τ : ∀ u : FiniteTorus 2 L, Finpartition (univ : Finset (DemeBlocks L x u)),
          |∏ u : FiniteTorus 2 L, M.ancestralMatrix (DemeBlocks L x u) ⊥ (τ u) -
            ∏ u : FiniteTorus 2 L, demePairDist L x c u (τ u)| := by
    have hpt (y : SpatialConfig α L) :
        |torus2DiscCanningsCoalMatrix α L M x y - demeProdDist L x c y| ≤
          ∑ τ : ∀ u : FiniteTorus 2 L, Finpartition (univ : Finset (DemeBlocks L x u)),
            if mergeByDeme L x τ = y then
              |∏ u : FiniteTorus 2 L, M.ancestralMatrix (DemeBlocks L x u) ⊥ (τ u) -
                ∏ u : FiniteTorus 2 L, demePairDist L x c u (τ u)|
            else 0 := by
      dsimp only [torus2DiscCanningsCoalMatrix, demeProdDist]
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun τ _ => ?_)
      split_ifs <;> simp
    calc ∑ y : SpatialConfig α L, |torus2DiscCanningsCoalMatrix α L M x y - demeProdDist L x c y|
        ≤ ∑ y : SpatialConfig α L,
            ∑ τ : ∀ u : FiniteTorus 2 L, Finpartition (univ : Finset (DemeBlocks L x u)),
              if mergeByDeme L x τ = y then
                |∏ u : FiniteTorus 2 L, M.ancestralMatrix (DemeBlocks L x u) ⊥ (τ u) -
                  ∏ u : FiniteTorus 2 L, demePairDist L x c u (τ u)|
              else 0 := Finset.sum_le_sum fun y _ => hpt y
      _ = ∑ τ : ∀ u : FiniteTorus 2 L, Finpartition (univ : Finset (DemeBlocks L x u)),
            ∑ y : SpatialConfig α L,
              if mergeByDeme L x τ = y then
                |∏ u : FiniteTorus 2 L, M.ancestralMatrix (DemeBlocks L x u) ⊥ (τ u) -
                  ∏ u : FiniteTorus 2 L, demePairDist L x c u (τ u)|
              else 0 := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun τ _ => by simp
  have hpi := pi_prod_l1_sub_le (p := fun u σ => M.ancestralMatrix (DemeBlocks L x u) ⊥ σ)
    (q := demePairDist L x c) (fun u σ => M.ancestralMatrix_nonneg ⊥ σ)
    (fun u => M.ancestralMatrix_row_sum ((card_demeBlocks_le L x u).trans hN) ⊥)
    (fun u σ => demePairDist_nonneg L x hc0.le hc_small u σ) (demePairDist_sum L x c)
  have hu_bound (u : FiniteTorus 2 L) :
      ∑ σ : Finpartition (univ : Finset (DemeBlocks L x u)),
          |M.ancestralMatrix (DemeBlocks L x u) ⊥ σ - demePairDist L x c u σ| ≤
        ((Fintype.card (DemeBlocks L x u)).choose 2 : ℝ) *
          (B ^ 2 * M.expansionRemainder (Fintype.card α)) := by
    by_cases h2 : 2 ≤ Fintype.card (DemeBlocks L x u)
    · have hch1 : (1 : ℝ) ≤ ((Fintype.card (DemeBlocks L x u)).choose 2 : ℝ) := by
        have : 1 ≤ (Fintype.card (DemeBlocks L x u)).choose 2 := by
          have := Nat.choose_le_choose 2 h2
          norm_num at this; exact this
        exact_mod_cast this
      have hpart_le :
          (Fintype.card (Finpartition (univ : Finset (DemeBlocks L x u))) : ℝ) ≤ B := by
        have h1 := card_finpartition_le_pow (β := DemeBlocks L x u)
        have h2' : (2 ^ Fintype.card (DemeBlocks L x u)) ^ Fintype.card (DemeBlocks L x u) ≤
            (2 ^ Fintype.card α) ^ Fintype.card α := by
          have hc := card_demeBlocks_le L x u
          exact (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by omega) hc) _).trans
            (Nat.pow_le_pow_right (by positivity) hc)
        dsimp only [B]
        exact_mod_cast h1.trans h2'
      have hrem_nonneg : 0 ≤ M.expansionRemainder (Fintype.card α) :=
        M.expansionRemainder_nonneg (Fintype.card α)
      have hterm (σ : Finpartition (univ : Finset (DemeBlocks L x u))) :
          |M.ancestralMatrix (DemeBlocks L x u) ⊥ σ - demePairDist L x c u σ| ≤
            B * M.expansionRemainder (Fintype.card α) := by
        have hsub := M.abs_ancestralMatrix_sub_le_card ((card_demeBlocks_le L x u).trans hN) ⊥ σ
        have hsub_eq : M.ancestralMatrix (DemeBlocks L x u) ⊥ σ - demePairDist L x c u σ =
            M.ancestralMatrix (DemeBlocks L x u) ⊥ σ -
              (1 : Matrix (Finpartition (univ : Finset (DemeBlocks L x u))) _ ℝ) ⊥ σ -
              M.pairCoalProb * partitionQ ⊥ σ := by dsimp only [demePairDist, c]; ring
        rw [hsub_eq]
        refine hsub.trans ?_
        have hmono := M.expansionRemainder_mono (card_demeBlocks_le L x u)
        exact (mul_le_mul_of_nonneg_left hmono (Nat.cast_nonneg _)).trans
          (mul_le_mul_of_nonneg_right hpart_le hrem_nonneg)
      calc ∑ σ : Finpartition (univ : Finset (DemeBlocks L x u)),
              |M.ancestralMatrix (DemeBlocks L x u) ⊥ σ - demePairDist L x c u σ|
          ≤ ∑ _σ : Finpartition (univ : Finset (DemeBlocks L x u)),
              B * M.expansionRemainder (Fintype.card α) :=
            Finset.sum_le_sum fun σ _ => hterm σ
        _ = (Fintype.card (Finpartition (univ : Finset (DemeBlocks L x u))) : ℝ) *
              (B * M.expansionRemainder (Fintype.card α)) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ ≤ B * (B * M.expansionRemainder (Fintype.card α)) :=
            mul_le_mul_of_nonneg_right hpart_le (mul_nonneg (Nat.cast_nonneg _) hrem_nonneg)
        _ = 1 * (B ^ 2 * M.expansionRemainder (Fintype.card α)) := by ring
        _ ≤ ((Fintype.card (DemeBlocks L x u)).choose 2 : ℝ) *
              (B ^ 2 * M.expansionRemainder (Fintype.card α)) :=
            mul_le_mul_of_nonneg_right hch1 (mul_nonneg (sq_nonneg _) hrem_nonneg)
    · have hle1 : Fintype.card (DemeBlocks L x u) ≤ 1 := by omega
      have hzero : ∀ σ : Finpartition (univ : Finset (DemeBlocks L x u)),
          M.ancestralMatrix (DemeBlocks L x u) ⊥ σ - demePairDist L x c u σ = 0 := by
        intro σ
        have hσ : σ = ⊥ := finpartition_eq_bot_of_card_le_one hle1 σ
        subst hσ
        have h1 : M.ancestralMatrix (DemeBlocks L x u) ⊥ ⊥ = 1 := by
          have hsum := M.ancestralMatrix_row_sum ((card_demeBlocks_le L x u).trans hN) ⊥
          rw [Finset.sum_eq_single (⊥ : Finpartition (univ : Finset (DemeBlocks L x u)))] at hsum
          · exact hsum
          · intro τ _ hne; exact (hne (finpartition_eq_bot_of_card_le_one hle1 τ)).elim
          · intro hnot; exact (hnot (Finset.mem_univ _)).elim
        have h2' : demePairDist L x c u ⊥ = 1 := by
          have hsum := demePairDist_sum L x c u
          rw [Finset.sum_eq_single (⊥ : Finpartition (univ : Finset (DemeBlocks L x u)))] at hsum
          · exact hsum
          · intro τ _ hne; exact (hne (finpartition_eq_bot_of_card_le_one hle1 τ)).elim
          · intro hnot; exact (hnot (Finset.mem_univ _)).elim
        rw [h1, h2', sub_self]
      simp_rw [hzero, abs_zero, Finset.sum_const_zero]
      exact mul_nonneg (Nat.cast_nonneg _)
        (mul_nonneg (sq_nonneg _) (M.expansionRemainder_nonneg _))
  calc ∑ y : SpatialConfig α L, |torus2DiscCanningsCoalMatrix α L M x y - demeProdDist L x c y|
      ≤ ∑ u : FiniteTorus 2 L, ∑ σ : Finpartition (univ : Finset (DemeBlocks L x u)),
          |M.ancestralMatrix (DemeBlocks L x u) ⊥ σ - demePairDist L x c u σ| := hle_tau.trans hpi
    _ ≤ ∑ u : FiniteTorus 2 L, ((Fintype.card (DemeBlocks L x u)).choose 2 : ℝ) *
          (B ^ 2 * M.expansionRemainder (Fintype.card α)) :=
        Finset.sum_le_sum fun u _ => hu_bound u
    _ = ((colocPairs L x).card : ℝ) * (B ^ 2 * M.expansionRemainder (Fintype.card α)) := by
        rw [← Finset.sum_mul, ← Nat.cast_sum, sum_choose_demeBlocks_eq_colocPairs L x]
    _ = B ^ 2 * (M.expansionRemainder (Fintype.card α) / c) *
          (1 - torus2DiscPairCoalMatrix α L c x x) := by
        rw [torus2DiscPairCoalMatrix_one_sub_diag_eq L c x]
        have hcne : c ≠ 0 := hc0.ne'
        field_simp

private theorem demePairDist_singleMerge_eq (L : ℕ) [NeZero L] (x : SpatialConfig α L) (c : ℝ)
    (u : FiniteTorus 2 L) {d1 d2 : DemeBlocks L x u} (hdne : d1 ≠ d2) :
    demePairDist L x c u
      (mergeBlocks (⊥ : Finpartition (univ : Finset (DemeBlocks L x u))) {{d1}, {d2}}) = c := by
  have hmem_m : mergeBlocks (⊥ : Finpartition (univ : Finset (DemeBlocks L x u)))
      {{d1}, {d2}} ∈ merges (⊥ : Finpartition (univ : Finset (DemeBlocks L x u))) := by
    refine Finset.mem_image.2 ⟨{{d1}, {d2}}, Finset.mem_powersetCard.2 ⟨?_,
      Finset.card_pair fun h => hdne (Finset.singleton_injective h)⟩, rfl⟩
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl <;> simp [Finpartition.parts_bot]
  have hne_bot :
      mergeBlocks (⊥ : Finpartition (univ : Finset (DemeBlocks L x u))) {{d1}, {d2}} ≠ ⊥ :=
    fun h => self_notMem_merges _ (h ▸ hmem_m)
  dsimp only [demePairDist]
  rw [Matrix.one_apply_ne (Ne.symm hne_bot), zero_add, partitionQ, ite_eq_left hmem_m,
    ite_eq_right hne_bot]
  ring

private theorem demePairDist_prod_erase_bot_ge (L : ℕ) [NeZero L] (x : SpatialConfig α L) {c : ℝ}
    (hc0 : 0 ≤ c) (hc_small : ((Fintype.card α).choose 2 : ℝ) * c ≤ 1) (u : FiniteTorus 2 L) :
    1 - ((Fintype.card α).choose 2 : ℝ) * c ≤
      ∏ v ∈ Finset.univ.erase u, demePairDist L x c v ⊥ := by
  have hq_bot (v : FiniteTorus 2 L) :
      demePairDist L x c v ⊥ = 1 - ((Fintype.card (DemeBlocks L x v)).choose 2 : ℝ) * c := by
    dsimp only [demePairDist]
    rw [Matrix.one_apply_eq, partitionQ, ite_eq_right (self_notMem_merges ⊥), ite_eq_left rfl,
      coalRate_cast_eq_choose]
    have hcard_bot : (⊥ : Finpartition (univ : Finset (DemeBlocks L x v))).parts.card =
        Fintype.card (DemeBlocks L x v) := by simp
    rw [hcard_bot]
    ring
  have hr_bounds (v : FiniteTorus 2 L) :
      0 ≤ ((Fintype.card (DemeBlocks L x v)).choose 2 : ℝ) * c ∧
        ((Fintype.card (DemeBlocks L x v)).choose 2 : ℝ) * c ≤ 1 := by
    refine ⟨mul_nonneg (Nat.cast_nonneg _) hc0, ?_⟩
    have hle : ((Fintype.card (DemeBlocks L x v)).choose 2 : ℝ) ≤
        ((Fintype.card α).choose 2 : ℝ) := by
      exact_mod_cast Nat.choose_le_choose 2 (card_demeBlocks_le L x v)
    exact (mul_le_mul_of_nonneg_right hle hc0).trans hc_small
  have h1 := one_sub_sum_le_prod_one_sub (Finset.univ.erase u)
    (fun v : FiniteTorus 2 L => ((Fintype.card (DemeBlocks L x v)).choose 2 : ℝ) * c)
    (fun v _ => hr_bounds v)
  have h2 : ∑ v ∈ Finset.univ.erase u,
      ((Fintype.card (DemeBlocks L x v)).choose 2 : ℝ) * c ≤
      ((Fintype.card α).choose 2 : ℝ) * c := by
    have hle_sum :
        ∑ v ∈ Finset.univ.erase u,
          ((Fintype.card (DemeBlocks L x v)).choose 2 : ℝ) * c ≤
        ∑ v : FiniteTorus 2 L,
          ((Fintype.card (DemeBlocks L x v)).choose 2 : ℝ) * c :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset u Finset.univ)
        (fun v _ _ => (hr_bounds v).1)
    have htot :
        ∑ v : FiniteTorus 2 L, ((Fintype.card (DemeBlocks L x v)).choose 2 : ℝ) * c =
          ((colocPairs L x).card : ℝ) * c := by
      rw [← Finset.sum_mul, ← Nat.cast_sum, sum_choose_demeBlocks_eq_colocPairs L x]
    rw [htot] at hle_sum
    have hcol_le : ((colocPairs L x).card : ℝ) ≤ ((Fintype.card α).choose 2 : ℝ) := by
      exact_mod_cast colocPairs_card_le L x
    exact hle_sum.trans (mul_le_mul_of_nonneg_right hcol_le hc0)
  have hq_eq : ∏ v ∈ Finset.univ.erase u, demePairDist L x c v ⊥ =
      ∏ v ∈ Finset.univ.erase u,
        (1 - ((Fintype.card (DemeBlocks L x v)).choose 2 : ℝ) * c) :=
    Finset.prod_congr rfl fun v _ => hq_bot v
  rw [hq_eq]
  exact (sub_le_sub_left h2 1).trans h1

private theorem demeProdDist_merge_ge (L : ℕ) [NeZero L] (x : SpatialConfig α L) {c : ℝ}
    (hc0 : 0 ≤ c) (hc_small : ((Fintype.card α).choose 2 : ℝ) * c ≤ 1)
    {s : Finset (Finset α)} (hs : s ∈ colocPairs L x) :
    c * (1 - ((Fintype.card α).choose 2 : ℝ) * c) ≤ demeProdDist L x c (mergeConfig L x.2 s) := by
  rw [colocPairs, Finset.mem_filter, Finset.mem_powersetCard] at hs
  obtain ⟨⟨hsub, hcard2⟩, hcol⟩ := hs
  obtain ⟨B1, B2, hne, rfl⟩ := Finset.card_eq_two.1 hcard2
  have hB1 : B1 ∈ x.1.parts := hsub (Finset.mem_insert_self _ _)
  have hB2 : B2 ∈ x.1.parts := hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  let u : FiniteTorus 2 L := x.2 ⟨B1, hB1⟩
  have hloc2 : x.2 ⟨B2, hB2⟩ = u :=
    hcol ⟨B2, hB2⟩ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      ⟨B1, hB1⟩ (Finset.mem_insert_self _ _)
  let d1 : DemeBlocks L x u := ⟨⟨B1, hB1⟩, rfl⟩
  let d2 : DemeBlocks L x u := ⟨⟨B2, hB2⟩, hloc2⟩
  have hdne : d1 ≠ d2 := fun h => hne (congrArg Subtype.val (congrArg Subtype.val h))
  let τ0 : ∀ v : FiniteTorus 2 L, Finpartition (univ : Finset (DemeBlocks L x v)) :=
    fun v =>
      if hv : v = u then
        hv ▸ mergeBlocks (⊥ : Finpartition (univ : Finset (DemeBlocks L x u))) {{d1}, {d2}}
      else ⊥
  have hmerge0 : mergeByDeme L x τ0 = mergeConfig L x.2 {B1, B2} :=
    mergeByDeme_singlePair L x u d1 d2 hdne
  have hsingle : ∏ v : FiniteTorus 2 L, demePairDist L x c v (τ0 v) ≤
      demeProdDist L x c (mergeConfig L x.2 {B1, B2}) := by
    dsimp only [demeProdDist]
    refine le_trans ?_ (Finset.single_le_sum (f := fun τ =>
        if mergeByDeme L x τ = mergeConfig L x.2 {B1, B2} then
          ∏ v, demePairDist L x c v (τ v)
        else 0)
      (fun τ _ => by
        split_ifs
        · exact Finset.prod_nonneg fun v _ => demePairDist_nonneg L x hc0 hc_small v (τ v)
        · norm_num)
      (Finset.mem_univ τ0))
    rw [ite_eq_left hmerge0]
  have hqu : demePairDist L x c u (τ0 u) = c := by
    have hτu : τ0 u =
        mergeBlocks (⊥ : Finpartition (univ : Finset (DemeBlocks L x u))) {{d1}, {d2}} := by
      simp [τ0]
    rw [hτu]
    exact demePairDist_singleMerge_eq L x c u hdne
  have hprod_eq : ∏ v : FiniteTorus 2 L, demePairDist L x c v (τ0 v) =
      c * ∏ v ∈ Finset.univ.erase u, demePairDist L x c v ⊥ := by
    rw [← Finset.mul_prod_erase Finset.univ (fun v => demePairDist L x c v (τ0 v))
      (Finset.mem_univ u), hqu]
    congr 1
    refine Finset.prod_congr rfl fun v hv => ?_
    have hvu : v ≠ u := (Finset.mem_erase.1 hv).1
    have hτv : τ0 v = ⊥ := by dsimp only [τ0]; rw [dite_eq_right hvu]
    rw [hτv]
  have hbern := demePairDist_prod_erase_bot_ge L x hc0 hc_small u
  exact (mul_le_mul_of_nonneg_left hbern hc0).trans (hprod_eq.symm.trans_le hsingle)

private theorem mergeConfig_inj_on_colocPairs (L : ℕ) [NeZero L] (x : SpatialConfig α L)
    {s0 s : Finset (Finset α)} (hs0 : s0 ∈ colocPairs L x) (hs : s ∈ colocPairs L x)
    (heq : mergeConfig L x.2 s0 = mergeConfig L x.2 s) : s = s0 := by
  have h1 : mergeBlocks x.1 s0 = mergeBlocks x.1 s := congrArg Sigma.fst heq
  rw [colocPairs, Finset.mem_filter, Finset.mem_powersetCard] at hs0 hs
  have hcard0 : s0.card = 2 := hs0.1.2
  have hcard1 : s.card = 2 := hs.1.2
  obtain ⟨A1, A2, hAne, rfl⟩ := Finset.card_eq_two.1 hcard0
  obtain ⟨B1, B2, hBne, rfl⟩ := Finset.card_eq_two.1 hcard1
  have hparts := congrArg Finpartition.parts h1
  rw [parts_mergeBlocks hs0.1.1 (Finset.insert_nonempty _ _),
    parts_mergeBlocks hs.1.1 (Finset.insert_nonempty _ _)] at hparts
  have hsup_eq : ({A1, A2} : Finset (Finset α)).sup id =
      ({B1, B2} : Finset (Finset α)).sup id := by
    have hmemA : ({A1, A2} : Finset (Finset α)).sup id ∈
        insert (({B1, B2} : Finset (Finset α)).sup id) (x.1.parts \ {B1, B2}) := by
      rw [← hparts]; exact Finset.mem_insert_self _ _
    rcases Finset.mem_insert.1 hmemA with h | h
    · exact h
    · exfalso
      have hmem' := (Finset.mem_sdiff.1 h).1
      have hA1 := hs0.1.1 (Finset.mem_insert_self _ _)
      have hA2 := hs0.1.1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      obtain ⟨a1, ha1⟩ := x.1.nonempty_of_mem_parts hA1
      obtain ⟨a2, ha2⟩ := x.1.nonempty_of_mem_parts hA2
      have hsup : ({A1, A2} : Finset (Finset α)).sup id = A1 ∪ A2 := by simp
      rw [hsup] at hmem'
      exact hAne (((x.1.part_eq_of_mem hA1 ha1).symm.trans
        (x.1.part_eq_of_mem hmem' (Finset.mem_union_left A2 ha1))).trans
        ((x.1.part_eq_of_mem hA2 ha2).symm.trans
          (x.1.part_eq_of_mem hmem' (Finset.mem_union_right A1 ha2))).symm)
  have hsupA : ({A1, A2} : Finset (Finset α)).sup id = A1 ∪ A2 := by simp
  have hsupB : ({B1, B2} : Finset (Finset α)).sup id = B1 ∪ B2 := by simp
  rw [hsupA, hsupB] at hsup_eq
  have hB_in (B : Finset α) (hB : B ∈ ({B1, B2} : Finset (Finset α))) :
      B ∈ ({A1, A2} : Finset (Finset α)) := by
    have hBp : B ∈ x.1.parts := hs.1.1 hB
    obtain ⟨a, ha⟩ := x.1.nonempty_of_mem_parts hBp
    have haU : a ∈ B1 ∪ B2 := by
      rcases Finset.mem_insert.1 hB with rfl | hB'
      · exact Finset.mem_union_left _ ha
      · rw [Finset.mem_singleton.1 hB'] at ha; exact Finset.mem_union_right _ ha
    rw [← hsup_eq, Finset.mem_union] at haU
    rcases haU with ha1 | ha2
    · have : B = A1 := (x.1.part_eq_of_mem hBp ha).symm.trans
        (x.1.part_eq_of_mem (hs0.1.1 (Finset.mem_insert_self _ _)) ha1)
      rw [this]; exact Finset.mem_insert_self _ _
    · have : B = A2 := (x.1.part_eq_of_mem hBp ha).symm.trans
        (x.1.part_eq_of_mem (hs0.1.1
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))) ha2)
      rw [this]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  exact Finset.eq_of_subset_of_card_le hB_in (by rw [hcard0, hcard1])

private theorem torus2DiscCannings_oneStep_term2_le (L : ℕ) [NeZero L] {c : ℝ}
    (hc0 : 0 ≤ c) (hc_small : ((Fintype.card α).choose 2 : ℝ) * c ≤ 1)
    (x : SpatialConfig α L) :
    ∑ y : SpatialConfig α L, |demeProdDist L x c y - torus2DiscPairCoalMatrix α L c x y| ≤
      2 * ((Fintype.card α).choose 2 : ℝ) * c * (1 - torus2DiscPairCoalMatrix α L c x x) := by
  let A : ℝ := ((Fintype.card α).choose 2 : ℝ)
  rw [l1_eq_two_mul_sum_pos_sub (demeProdDist L x c) (torus2DiscPairCoalMatrix α L c x)
    (demeProdDist_sum L x c) (torus2DiscPairCoalMatrix_row_sum L c x)]
  have hq_bot (u : FiniteTorus 2 L) :
      demePairDist L x c u ⊥ = 1 - ((Fintype.card (DemeBlocks L x u)).choose 2 : ℝ) * c := by
    dsimp only [demePairDist]
    rw [Matrix.one_apply_eq, partitionQ, ite_eq_right (self_notMem_merges ⊥), ite_eq_left rfl,
      coalRate_cast_eq_choose]
    have hcard_bot : (⊥ : Finpartition (univ : Finset (DemeBlocks L x u))).parts.card =
        Fintype.card (DemeBlocks L x u) := by simp
    rw [hcard_bot]
    ring
  have hr_bounds (u : FiniteTorus 2 L) :
      0 ≤ ((Fintype.card (DemeBlocks L x u)).choose 2 : ℝ) * c ∧
        ((Fintype.card (DemeBlocks L x u)).choose 2 : ℝ) * c ≤ 1 := by
    refine ⟨mul_nonneg (Nat.cast_nonneg _) hc0, ?_⟩
    have hle : ((Fintype.card (DemeBlocks L x u)).choose 2 : ℝ) ≤ A := by
      dsimp only [A]
      exact_mod_cast Nat.choose_le_choose 2 (card_demeBlocks_le L x u)
    exact (mul_le_mul_of_nonneg_right hle hc0).trans hc_small
  have hCx_ge : torus2DiscPairCoalMatrix α L c x x ≤ demeProdDist L x c x := by
    have hprod_ge : 1 - c * ((colocPairs L x).card : ℝ) ≤
        ∏ u : FiniteTorus 2 L, demePairDist L x c u ⊥ := by
      simp_rw [hq_bot]
      have hbern := one_sub_sum_le_prod_one_sub Finset.univ
        (fun u : FiniteTorus 2 L => ((Fintype.card (DemeBlocks L x u)).choose 2 : ℝ) * c)
        (fun u _ => hr_bounds u)
      rw [← Finset.sum_mul, ← Nat.cast_sum, sum_choose_demeBlocks_eq_colocPairs L x,
        mul_comm] at hbern
      exact hbern
    have hsingle : ∏ u : FiniteTorus 2 L, demePairDist L x c u ⊥ ≤ demeProdDist L x c x := by
      dsimp only [demeProdDist]
      refine le_trans ?_ (Finset.single_le_sum (f := fun τ =>
          if mergeByDeme L x τ = x then ∏ u, demePairDist L x c u (τ u) else 0)
        (fun τ _ => by
          split_ifs
          · exact Finset.prod_nonneg fun u _ => demePairDist_nonneg L x hc0 hc_small u (τ u)
          · norm_num)
        (Finset.mem_univ (fun _ => ⊥)))
      rw [ite_eq_left (mergeByDeme_bot L x)]
    have hdiag_eq : torus2DiscPairCoalMatrix α L c x x = 1 - c * ((colocPairs L x).card : ℝ) := by
      linarith [torus2DiscPairCoalMatrix_one_sub_diag_eq L c x]
    rw [hdiag_eq]
    exact hprod_ge.trans hsingle
  have hpt_le (y : SpatialConfig α L) :
      max (torus2DiscPairCoalMatrix α L c x y - demeProdDist L x c y) 0 ≤
        ∑ s ∈ colocPairs L x, if y = mergeConfig L x.2 s then A * c ^ 2 else 0 := by
    have hCy0 : 0 ≤ demeProdDist L x c y := Finset.sum_nonneg fun τ _ => by
      split_ifs
      · exact Finset.prod_nonneg fun u _ => demePairDist_nonneg L x hc0 hc_small u (τ u)
      · norm_num
    by_cases hyx : y = x
    · subst hyx
      rw [max_eq_right (sub_nonpos.2 hCx_ge)]
      exact Finset.sum_nonneg fun s _ => by split_ifs <;> positivity
    · by_cases hmerg : ∃ s ∈ colocPairs L x, y = mergeConfig L x.2 s
      · obtain ⟨s0, hs0, rfl⟩ := hmerg
        have hpair_val : torus2DiscPairCoalMatrix α L c x (mergeConfig L x.2 s0) = c := by
          unfold torus2DiscPairCoalMatrix
          rw [ite_eq_right hyx, zero_add, Finset.sum_eq_single s0]
          · rw [ite_eq_left rfl]
          · intro s hs hne
            rw [ite_eq_right (fun heq => hne (mergeConfig_inj_on_colocPairs L x hs0 hs heq))]
          · intro hnot; exact (hnot hs0).elim
        have hrhs_val : ∑ s ∈ colocPairs L x,
            (if mergeConfig L x.2 s0 = mergeConfig L x.2 s then A * c ^ 2 else 0) =
              A * c ^ 2 := by
          rw [Finset.sum_eq_single s0]
          · rw [ite_eq_left rfl]
          · intro s hs hne
            rw [ite_eq_right (fun heq => hne (mergeConfig_inj_on_colocPairs L x hs0 hs heq))]
          · intro hnot; exact (hnot hs0).elim
        rw [hpair_val, hrhs_val]
        have hge := demeProdDist_merge_ge L x hc0 hc_small hs0
        refine max_le ?_ (by positivity)
        dsimp only [A] at hge ⊢
        nlinarith
      · push Not at hmerg
        have hpair_zero : torus2DiscPairCoalMatrix α L c x y = 0 := by
          unfold torus2DiscPairCoalMatrix
          rw [ite_eq_right hyx, zero_add]
          exact Finset.sum_eq_zero fun s hs => ite_eq_right (hmerg s hs)
        rw [hpair_zero, zero_sub, max_eq_right (neg_nonpos.2 hCy0)]
        exact Finset.sum_nonneg fun s _ => by split_ifs <;> positivity
  have hsum_le :
      ∑ y : SpatialConfig α L, max (torus2DiscPairCoalMatrix α L c x y - demeProdDist L x c y) 0 ≤
        ((colocPairs L x).card : ℝ) * (A * c ^ 2) := by
    calc ∑ y : SpatialConfig α L,
            max (torus2DiscPairCoalMatrix α L c x y - demeProdDist L x c y) 0
        ≤ ∑ y : SpatialConfig α L, ∑ s ∈ colocPairs L x,
            if y = mergeConfig L x.2 s then A * c ^ 2 else 0 :=
          Finset.sum_le_sum fun y _ => hpt_le y
      _ = ∑ s ∈ colocPairs L x, ∑ y : SpatialConfig α L,
            if y = mergeConfig L x.2 s then A * c ^ 2 else 0 := Finset.sum_comm
      _ = ∑ _s ∈ colocPairs L x, A * c ^ 2 := Finset.sum_congr rfl fun s _ => by simp
      _ = ((colocPairs L x).card : ℝ) * (A * c ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
  rw [torus2DiscPairCoalMatrix_one_sub_diag_eq L c x]
  dsimp only [A] at hsum_le ⊢
  nlinarith

/-- Source: mohle_sagitov2001, p. 1548, eq. (3); berestycki2009, sec. 5.4, Thm. 5.8, pp. 143–144. -/
theorem torus2DiscCannings_oneStep_l1_le (L : ℕ) [NeZero L] {N : ℕ} {Ω : Type*} [Fintype Ω]
    (M : CanningsModel N Ω) (hN : Fintype.card α ≤ N) (hc0 : 0 < M.pairCoalProb)
    (hc_small : ((Fintype.card α).choose 2 : ℝ) * M.pairCoalProb ≤ 1)
    (x : SpatialConfig α L) :
    ∑ y : SpatialConfig α L,
        |torus2DiscCanningsCoalMatrix α L M x y -
          torus2DiscPairCoalMatrix α L M.pairCoalProb x y| ≤
      ((((2 ^ Fintype.card α) ^ Fintype.card α : ℕ) : ℝ) ^ 2 *
          (M.expansionRemainder (Fintype.card α) / M.pairCoalProb) +
        2 * ((Fintype.card α).choose 2 : ℝ) * M.pairCoalProb) *
      (1 - torus2DiscPairCoalMatrix α L M.pairCoalProb x x) := by
  have htri :
      ∑ y : SpatialConfig α L,
          |torus2DiscCanningsCoalMatrix α L M x y -
            torus2DiscPairCoalMatrix α L M.pairCoalProb x y| ≤
        (∑ y : SpatialConfig α L,
            |torus2DiscCanningsCoalMatrix α L M x y - demeProdDist L x M.pairCoalProb y|) +
          ∑ y : SpatialConfig α L,
            |demeProdDist L x M.pairCoalProb y -
              torus2DiscPairCoalMatrix α L M.pairCoalProb x y| := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun y _ => abs_sub_le _ _ _
  have h1 := torus2DiscCannings_oneStep_term1_le L M hN hc0 hc_small x
  have h2 := torus2DiscCannings_oneStep_term2_le L hc0.le hc_small x
  refine htri.trans ((add_le_add h1 h2).trans_eq ?_)
  ring

private theorem torus2DiscPairCoalMatrix_one_sub_diag_eq_card_drop (L : ℕ) [NeZero L]
    (c : ℝ) (x : SpatialConfig α L) :
    1 - torus2DiscPairCoalMatrix α L c x x =
      ∑ y : SpatialConfig α L,
        ((x.1.parts.card : ℝ) - (y.1.parts.card : ℝ)) * torus2DiscPairCoalMatrix α L c x y := by
  have hdrop_s (s : Finset (Finset α)) (hs : s ∈ colocPairs L x) :
      (x.1.parts.card : ℝ) - ((mergeConfig L x.2 s).1.parts.card : ℝ) = 1 := by
    rw [colocPairs, Finset.mem_filter, Finset.mem_powersetCard] at hs
    have hne : s.Nonempty := Finset.card_pos.1 (by omega)
    have hnat : (mergeBlocks x.1 s).parts.card + 1 = x.1.parts.card := by
      rw [parts_mergeBlocks hs.1.1 hne, Finset.card_insert_of_notMem,
        Finset.card_sdiff_of_subset hs.1.1, hs.1.2]
      · have hle : 2 ≤ x.1.parts.card := by have := Finset.card_le_card hs.1.1; omega
        omega
      · intro hmem
        have hmem' := (Finset.mem_sdiff.1 hmem).1
        obtain ⟨B1, B2, hBne, rfl⟩ := Finset.card_eq_two.1 hs.1.2
        have hB1 := hs.1.1 (Finset.mem_insert_self _ _)
        have hB2 := hs.1.1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        obtain ⟨a1, ha1⟩ := x.1.nonempty_of_mem_parts hB1
        obtain ⟨a2, ha2⟩ := x.1.nonempty_of_mem_parts hB2
        have hsup : ({B1, B2} : Finset (Finset α)).sup id = B1 ∪ B2 := by simp
        rw [hsup] at hmem'
        exact hBne (((x.1.part_eq_of_mem hB1 ha1).symm.trans
          (x.1.part_eq_of_mem hmem' (Finset.mem_union_left B2 ha1))).trans
          ((x.1.part_eq_of_mem hB2 ha2).symm.trans
            (x.1.part_eq_of_mem hmem' (Finset.mem_union_right B1 ha2))).symm)
    have hcast : ((mergeBlocks x.1 s).parts.card : ℝ) + 1 = (x.1.parts.card : ℝ) := by
      exact_mod_cast hnat
    dsimp only [mergeConfig]
    linarith
  have hdiag : 1 - torus2DiscPairCoalMatrix α L c x x = c * ((colocPairs L x).card : ℝ) := by
    unfold torus2DiscPairCoalMatrix
    rw [ite_eq_left rfl]
    have hsum0 : ∑ s ∈ colocPairs L x, (if x = mergeConfig L x.2 s then c else 0) = 0 := by
      refine Finset.sum_eq_zero fun s hs => ?_
      rw [ite_eq_right]
      intro heq
      have hcard := congrArg (fun z : SpatialConfig α L => (z.1.parts.card : ℝ)) heq
      have h1 := hdrop_s s hs
      linarith
    rw [hsum0, add_zero]
    ring
  rw [hdiag]
  symm
  unfold torus2DiscPairCoalMatrix
  simp_rw [mul_add]
  rw [Finset.sum_add_distrib]
  have hterm1 : ∑ y : SpatialConfig α L,
      ((x.1.parts.card : ℝ) - (y.1.parts.card : ℝ)) *
        (if y = x then 1 - c * ((colocPairs L x).card : ℝ) else 0) = 0 := by
    refine Finset.sum_eq_zero fun y _ => ?_
    split_ifs with hy
    · subst hy; ring
    · ring
  rw [hterm1, zero_add]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have hterm2 : ∑ s ∈ colocPairs L x, ∑ y : SpatialConfig α L,
      ((x.1.parts.card : ℝ) - (y.1.parts.card : ℝ)) *
        (if y = mergeConfig L x.2 s then c else 0) =
      ∑ _s ∈ colocPairs L x, c := by
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [Finset.sum_eq_single (mergeConfig L x.2 s)]
    · rw [ite_eq_left rfl, hdrop_s s hs, one_mul]
    · intro y _ hne; rw [ite_eq_right hne, mul_zero]
    · intro hnot; exact (hnot (Finset.mem_univ _)).elim
  rw [hterm2, Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- Source: mohle_sagitov2001, p. 1548, eq. (3); berestycki2009, sec. 5.4, Thm. 5.8, pp. 143–144. -/
theorem torus2DiscCannings_pow_l1_sub_pairwise_le (L : ℕ) [NeZero L] {m : ℝ}
    (hm : m ∈ Set.Icc (0 : ℝ) 1) {N : ℕ} {Ω : Type*} [Fintype Ω]
    (M : CanningsModel N Ω) (hN : Fintype.card α ≤ N) (hc0 : 0 < M.pairCoalProb)
    (hc_small : ((Fintype.card α).choose 2 : ℝ) * M.pairCoalProb ≤ 1)
    (K : ℕ) (x : SpatialConfig α L) :
    ∑ y : SpatialConfig α L,
        |((torus2DiscCanningsChain α L hm M hN).P ^ K) x y -
          ((torus2DiscPairwiseChain α L hm hc0.le hc_small).P ^ K) x y| ≤
      (Fintype.card α : ℝ) *
        ((((2 ^ Fintype.card α) ^ Fintype.card α : ℕ) : ℝ) ^ 2 *
            (M.expansionRemainder (Fintype.card α) / M.pairCoalProb) +
          2 * ((Fintype.card α).choose 2 : ℝ) * M.pairCoalProb) := by
  let PM := (torus2DiscCanningsChain α L hm M hN).P
  let PP := (torus2DiscPairwiseChain α L hm hc0.le hc_small).P
  let W := torus2DiscWalkMatrix α L hm
  let CM := torus2DiscCanningsCoalMatrix α L M
  let CP := torus2DiscPairCoalMatrix α L M.pairCoalProb
  let η : ℝ := (((2 ^ Fintype.card α) ^ Fintype.card α : ℕ) : ℝ) ^ 2 *
      (M.expansionRemainder (Fintype.card α) / M.pairCoalProb) +
    2 * ((Fintype.card α).choose 2 : ℝ) * M.pairCoalProb
  have hη0 : 0 ≤ η := add_nonneg
    (mul_nonneg (sq_nonneg _) (div_nonneg (M.expansionRemainder_nonneg _) hc0.le))
    (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hc0.le)
  have hstep_sum :
      ∑ y : SpatialConfig α L, |(PM ^ K) x y - (PP ^ K) x y| ≤
        ∑ j ∈ Finset.range K,
          ∑ z : SpatialConfig α L, (PP ^ j * W) x z *
            ∑ y : SpatialConfig α L, |CM z y - CP z y| := by
    have htele : ∀ y : SpatialConfig α L,
        (PM ^ K) x y - (PP ^ K) x y =
          ∑ j ∈ Finset.range K,
            (PP ^ j * (PM - PP) * PM ^ (K - 1 - j)) x y := by
      intro y
      have hmat := matrix_pow_sub_pow PP PM K
      have := congrFun (congrFun hmat x) y
      simpa only [Matrix.sub_apply, Matrix.sum_apply] using this
    have hbound_j (j : ℕ) (hj : j ∈ Finset.range K) :
        ∑ y : SpatialConfig α L, |(PP ^ j * (PM - PP) * PM ^ (K - 1 - j)) x y| ≤
          ∑ z : SpatialConfig α L, (PP ^ j * W) x z *
            ∑ y : SpatialConfig α L, |CM z y - CP z y| := by
      have hcont := stochastic_l1_contraction (P := PM ^ (K - 1 - j))
        (fun a b => (torus2DiscCanningsChain α L hm M hN).stepN_nonneg (K - 1 - j) a b)
        (fun a => (torus2DiscCanningsChain α L hm M hN).stepN_row_sum (K - 1 - j) a)
        (fun w => (PP ^ j * (PM - PP)) x w) (fun _ => 0)
      have hcont' :
          ∑ y : SpatialConfig α L, |(PP ^ j * (PM - PP) * PM ^ (K - 1 - j)) x y| ≤
            ∑ w : SpatialConfig α L, |(PP ^ j * (PM - PP)) x w| := by
        simpa only [Matrix.mul_apply, zero_mul, Finset.sum_const_zero, sub_zero] using hcont
      refine hcont'.trans ?_
      have hfac : PP ^ j * (PM - PP) = (PP ^ j * W) * (CM - CP) := by
        change PP ^ j * (W * CM - W * CP) = (PP ^ j * W) * (CM - CP)
        rw [← Matrix.mul_sub, Matrix.mul_assoc]
      rw [hfac]
      have hPPW_nonneg (z : SpatialConfig α L) : 0 ≤ (PP ^ j * W) x z := by
        rw [Matrix.mul_apply]
        exact Finset.sum_nonneg fun w _ =>
          mul_nonneg ((torus2DiscPairwiseChain α L hm hc0.le hc_small).stepN_nonneg j x w)
            (torus2DiscWalkMatrix_nonneg L hm w z)
      calc ∑ w : SpatialConfig α L, |((PP ^ j * W) * (CM - CP)) x w|
          = ∑ w : SpatialConfig α L,
              |∑ z : SpatialConfig α L, (PP ^ j * W) x z * (CM z w - CP z w)| :=
            Finset.sum_congr rfl fun w _ => by rw [Matrix.mul_apply]; simp [Matrix.sub_apply]
        _ ≤ ∑ w : SpatialConfig α L, ∑ z : SpatialConfig α L,
              (PP ^ j * W) x z * |CM z w - CP z w| := by
            refine Finset.sum_le_sum fun w _ =>
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z _ => ?_)
            rw [abs_mul, abs_of_nonneg (hPPW_nonneg z)]
        _ = ∑ z : SpatialConfig α L, ∑ w : SpatialConfig α L,
              (PP ^ j * W) x z * |CM z w - CP z w| := Finset.sum_comm
        _ = ∑ z : SpatialConfig α L, (PP ^ j * W) x z *
              ∑ w : SpatialConfig α L, |CM z w - CP z w| :=
            Finset.sum_congr rfl fun z _ => (Finset.mul_sum _ _ _).symm
    calc ∑ y : SpatialConfig α L, |(PM ^ K) x y - (PP ^ K) x y|
        = ∑ y : SpatialConfig α L,
            |∑ j ∈ Finset.range K, (PP ^ j * (PM - PP) * PM ^ (K - 1 - j)) x y| :=
          Finset.sum_congr rfl fun y _ => by rw [htele y]
      _ ≤ ∑ y : SpatialConfig α L, ∑ j ∈ Finset.range K,
            |(PP ^ j * (PM - PP) * PM ^ (K - 1 - j)) x y| :=
          Finset.sum_le_sum fun y _ => Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j ∈ Finset.range K, ∑ y : SpatialConfig α L,
            |(PP ^ j * (PM - PP) * PM ^ (K - 1 - j)) x y| := Finset.sum_comm
      _ ≤ ∑ j ∈ Finset.range K, ∑ z : SpatialConfig α L, (PP ^ j * W) x z *
            ∑ y : SpatialConfig α L, |CM z y - CP z y| :=
          Finset.sum_le_sum fun j hj => hbound_j j hj
  have hcard_drop (j : ℕ) :
      ∑ z : SpatialConfig α L, (PP ^ j * W) x z * (1 - CP z z) =
        (∑ w : SpatialConfig α L, (PP ^ j) x w * (w.1.parts.card : ℝ)) -
          ∑ y : SpatialConfig α L, (PP ^ (j + 1)) x y * (y.1.parts.card : ℝ) := by
    have h1 : ∑ z : SpatialConfig α L, (PP ^ j * W) x z * (1 - CP z z) =
        (∑ z : SpatialConfig α L, (PP ^ j * W) x z * (z.1.parts.card : ℝ)) -
          ∑ z : SpatialConfig α L, (PP ^ j * W) x z *
            ∑ y : SpatialConfig α L, (y.1.parts.card : ℝ) * CP z y := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [torus2DiscPairCoalMatrix_one_sub_diag_eq_card_drop L M.pairCoalProb z]
      have hsplit :
          ∑ y : SpatialConfig α L, ((z.1.parts.card : ℝ) - (y.1.parts.card : ℝ)) * CP z y =
          (z.1.parts.card : ℝ) - ∑ y : SpatialConfig α L, (y.1.parts.card : ℝ) * CP z y := by
        simp_rw [sub_mul]
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum,
          torus2DiscPairCoalMatrix_row_sum L M.pairCoalProb z, mul_one]
      rw [hsplit, mul_sub]
    have h2 : ∑ z : SpatialConfig α L, (PP ^ j * W) x z * (z.1.parts.card : ℝ) =
        ∑ w : SpatialConfig α L, (PP ^ j) x w * (w.1.parts.card : ℝ) := by
      simp_rw [Matrix.mul_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ => ?_
      have hW_card : ∑ z : SpatialConfig α L, (PP ^ j) x w * W w z * (z.1.parts.card : ℝ) =
          (PP ^ j) x w * (w.1.parts.card : ℝ) * ∑ z : SpatialConfig α L, W w z := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ => ?_
        by_cases hne : W w z = 0
        · rw [hne]; ring
        · have hwz : w.1 = z.1 := by
            dsimp only [W, torus2DiscWalkMatrix] at hne
            split_ifs at hne with heq
            · exact heq
            · exact (hne rfl).elim
          rw [hwz]; ring
      rw [hW_card, torus2DiscWalkMatrix_row_sum L hm w, mul_one]
    have h3 : ∑ z : SpatialConfig α L, (PP ^ j * W) x z *
          ∑ y : SpatialConfig α L, (y.1.parts.card : ℝ) * CP z y =
        ∑ y : SpatialConfig α L, (PP ^ (j + 1)) x y * (y.1.parts.card : ℝ) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      have hpow : PP ^ (j + 1) = (PP ^ j * W) * CP := by
        rw [pow_succ, Matrix.mul_assoc]; rfl
      rw [hpow, Matrix.mul_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun z _ => by ring
    rw [h1, h2, h3]
  have htele_card :
      ∑ j ∈ Finset.range K, ∑ z : SpatialConfig α L, (PP ^ j * W) x z * (1 - CP z z) ≤
        (Fintype.card α : ℝ) := by
    simp_rw [hcard_drop]
    rw [Finset.sum_range_sub'
      (fun j => ∑ w : SpatialConfig α L, (PP ^ j) x w * (w.1.parts.card : ℝ))
      K]
    have h0 :
        ∑ w : SpatialConfig α L, (PP ^ 0) x w * (w.1.parts.card : ℝ) = (x.1.parts.card : ℝ) := by
      simp [Matrix.one_apply]
    have hK_nonneg : 0 ≤ ∑ w : SpatialConfig α L, (PP ^ K) x w * (w.1.parts.card : ℝ) :=
      Finset.sum_nonneg fun w _ => mul_nonneg
        ((torus2DiscPairwiseChain α L hm hc0.le hc_small).stepN_nonneg K x w) (Nat.cast_nonneg _)
    have hx_le : (x.1.parts.card : ℝ) ≤ (Fintype.card α : ℝ) := by
      exact_mod_cast x.1.card_parts_le_card.trans_eq Finset.card_univ
    rw [h0]
    linarith
  have hPPW_nonneg (j : ℕ) (z : SpatialConfig α L) : 0 ≤ (PP ^ j * W) x z := by
    rw [Matrix.mul_apply]
    exact Finset.sum_nonneg fun w _ =>
      mul_nonneg ((torus2DiscPairwiseChain α L hm hc0.le hc_small).stepN_nonneg j x w)
        (torus2DiscWalkMatrix_nonneg L hm w z)
  calc ∑ y : SpatialConfig α L, |(PM ^ K) x y - (PP ^ K) x y|
      ≤ ∑ j ∈ Finset.range K, ∑ z : SpatialConfig α L, (PP ^ j * W) x z *
          ∑ y : SpatialConfig α L, |CM z y - CP z y| := hstep_sum
    _ ≤ ∑ j ∈ Finset.range K, ∑ z : SpatialConfig α L, (PP ^ j * W) x z * (η * (1 - CP z z)) := by
        refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun z _ =>
          mul_le_mul_of_nonneg_left (torus2DiscCannings_oneStep_l1_le L M hN hc0 hc_small z)
            (hPPW_nonneg j z)
    _ = η * ∑ j ∈ Finset.range K, ∑ z : SpatialConfig α L, (PP ^ j * W) x z * (1 - CP z z) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun z _ => by ring
    _ ≤ η * (Fintype.card α : ℝ) := mul_le_mul_of_nonneg_left htele_card hη0
    _ = (Fintype.card α : ℝ) * η := mul_comm _ _

private theorem expansionRemainder_div_pairCoalProb_tendsto_zero
    {Ω : ℕ → Type*} [∀ n, Fintype (Ω n)] (N : ℕ → ℕ)
    (M : ∀ n, CanningsModel (N n) (Ω n))
    (hN : Tendsto (fun n => (N n : ℝ)) atTop atTop)
    (hd : Tendsto (fun n => (M n).tripleCoalProb / (M n).pairCoalProb) atTop (𝓝 0))
    (hc : ∀ n, 0 < (M n).pairCoalProb) (b : ℕ) :
    Tendsto (fun n => (M n).expansionRemainder b / (M n).pairCoalProb) atTop (𝓝 0) := by
  rw [tendsto_order]
  refine ⟨fun a ha => Eventually.of_forall fun n =>
      ha.trans_le (div_nonneg ((M n).expansionRemainder_nonneg b) (hc n).le), fun η hη => ?_⟩
  have hA : 0 ≤ (b : ℝ) ^ 4 := by positivity
  have hB : 0 ≤ (b : ℝ) ^ 3 := by positivity
  let ε : ℝ := (η / 2) / 2 / (4 * (b : ℝ) ^ 4 + 1)
  have hε : 0 < ε := by positivity
  have hAε : 4 * (b : ℝ) ^ 4 * ε ≤ (η / 2) / 2 :=
    mul_div_add_one_le (by positivity) (by positivity)
  have hX : 0 ≤ (b : ℝ) ^ 3 + 2 * (b : ℝ) ^ 4 / ε := by positivity
  let δ : ℝ := (η / 2) / 2 / ((b : ℝ) ^ 3 + 2 * (b : ℝ) ^ 4 / ε + 1)
  have hδ : 0 < δ := by positivity
  have hXδ : ((b : ℝ) ^ 3 + 2 * (b : ℝ) ^ 4 / ε) * δ ≤ (η / 2) / 2 :=
    mul_div_add_one_le hX (by positivity)
  filter_upwards [hN.eventually_ge_atTop (max 6 (1 / ε)),
    (tendsto_order.1 hd).2 δ hδ] with n hn hdn
  have h6 : 6 ≤ N n := by exact_mod_cast (le_max_left _ _).trans hn
  have hεN : 1 ≤ ε * N n := (div_le_iff₀' hε).1 ((le_max_right _ _).trans hn)
  have hq := (M n).doublePairProb_le h6 hε hεN
  have hdc := tripleCoalProb_le_mul (M n) hdn
  have hmain := remainder_le_mul hA hB (hc n).le hε hq hAε hdc hXδ
  have hrem_eq : (M n).expansionRemainder b =
      (b : ℝ) ^ 3 * (M n).tripleCoalProb + (b : ℝ) ^ 4 * (M n).doublePairProb := rfl
  rw [div_lt_iff₀ (hc n), hrem_eq]
  have hlt : η / 2 * (M n).pairCoalProb < η * (M n).pairCoalProb := by nlinarith [hc n]
  exact hmain.trans_lt hlt

private theorem pairCoalProb_le_one {N : ℕ} {Ω : Type*} [Fintype Ω] (M : CanningsModel N Ω) :
    M.pairCoalProb ≤ 1 := by
  by_cases hN : N < 2
  · rw [CanningsModel.pairCoalProb_eq_sum]
    have hzero : ∑ ω, M.w ω * ((M.pairCount ω : ℝ) / (N.descFactorial 2 : ℝ)) = 0 :=
      Finset.sum_eq_zero fun ω _ => by
        rw [Nat.descFactorial_eq_zero_iff_lt.2 hN, Nat.cast_zero, div_zero, mul_zero]
    linarith
  · rw [CanningsModel.pairCoalProb_eq_sum]
    have hD : (0 : ℝ) < (N.descFactorial 2 : ℝ) :=
      Nat.cast_pos.2 (Nat.descFactorial_pos.2 (by omega))
    have h1 : ∑ ω, M.w ω * ((M.pairCount ω : ℝ) / (N.descFactorial 2 : ℝ)) ≤
        ∑ ω, M.w ω * 1 := by
      refine Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ (M.w_nonneg ω)
      rw [div_le_one hD, Nat.cast_descFactorial_two]
      exact M.pairCount_le ω
    simpa [M.sum_w] using h1

/-- Source: berestycki2009, sec. 5.4, Thm. 5.8, pp. 143–144; mohle_sagitov2001, Thm. 2.1. -/
theorem torus2DiscCannings_l1_tendsto_kingman_of_ratio
    (L : ℕ → ℕ) [∀ n, NeZero (L n)] (m : ℕ → ℝ)
    {Ω : ℕ → Type*} [∀ n, Fintype (Ω n)] (N : ℕ → ℕ) (M : ∀ n, CanningsModel (N n) (Ω n))
    (hL : Tendsto (fun n => (L n : ℝ)) atTop atTop)
    (hm : ∀ n, 0 < m n ∧ m n ≤ 1 / 2)
    (hN : Tendsto (fun n => (N n : ℝ)) atTop atTop)
    (hN_card : ∀ n, Fintype.card α ≤ N n)
    (hd : Tendsto (fun n => (M n).tripleCoalProb / (M n).pairCoalProb) atTop (𝓝 0))
    (hc_pos : ∀ n, 0 < (M n).pairCoalProb)
    {t : ℝ} (ht : 0 ≤ t) (k : ℕ → ℕ)
    (hk : Tendsto (fun n =>
      (k n : ℝ) / ((L n : ℝ) ^ 2 / (M n).pairCoalProb +
        (L n : ℝ) ^ 2 * Real.log (L n : ℝ) / (Real.pi * m n))) atTop (𝓝 t))
    (π : Finpartition (univ : Finset α)) :
    Tendsto (fun n =>
      ∑ y : SpatialConfig α (L n),
        |∑ x : SpatialConfig α (L n), fiberUnif (L n) π x *
            (torus2DiscCanningsChain α (L n) ⟨(hm n).1.le, by linarith [(hm n).2]⟩
              (M n) (hN_card n)).stepN (k n) x y -
          ∑ σ : Finpartition (univ : Finset α),
            (partitionChain α).semigroup t π σ * fiberUnif (L n) σ y|)
      atTop (𝓝 0) := by
  let c (n : ℕ) := (M n).pairCoalProb
  have hc0_lim : Tendsto c atTop (𝓝 0) := pairCoalProb_tendsto_zero N M hN hd
  have hrem_lim : Tendsto (fun n => (M n).expansionRemainder (Fintype.card α) / c n)
      atTop (𝓝 0) :=
    expansionRemainder_div_pairCoalProb_tendsto_zero N M hN hd hc_pos (Fintype.card α)
  let A : ℝ := ((Fintype.card α).choose 2 : ℝ)
  let B : ℝ := (((2 ^ Fintype.card α) ^ Fintype.card α : ℕ) : ℝ)
  have hc_ev_small : ∀ᶠ n in atTop, A * c n ≤ 1 := by
    have hmul : Tendsto (fun n => A * c n) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := A)).mul hc0_lim
    filter_upwards [(tendsto_order.1 hmul).2 1 one_pos] with n hn
    exact hn.le
  let c_cap (n : ℕ) := min (c n) (1 / (A + 1))
  have hc_cap_eq : ∀ᶠ n in atTop, c_cap n = c n := by
    filter_upwards [(tendsto_order.1 hc0_lim).2 (1 / (A + 1)) (by positivity)] with n hn
    exact min_eq_left hn.le
  have hc_cap_pos : ∀ n, 0 < c_cap n ∧ c_cap n ≤ 1 := fun n => by
    refine ⟨lt_min (hc_pos n) (by positivity), ?_⟩
    exact (min_le_left _ _).trans (pairCoalProb_le_one (M n))
  have hc_cap_small : ∀ n, A * c_cap n ≤ 1 := fun n => by
    have h1 : c_cap n ≤ 1 / (A + 1) := min_le_right _ _
    have hA0 : 0 ≤ A := Nat.cast_nonneg _
    have h2 : A * c_cap n ≤ A * (1 / (A + 1)) := mul_le_mul_of_nonneg_left h1 hA0
    have h3 : A * (1 / (A + 1)) ≤ 1 := by
      rw [mul_one_div, div_le_one (by linarith)]; linarith
    exact h2.trans h3
  have hk_cap : Tendsto (fun n =>
      (k n : ℝ) / ((L n : ℝ) ^ 2 / c_cap n +
        (L n : ℝ) ^ 2 * Real.log (L n : ℝ) / (Real.pi * m n))) atTop (𝓝 t) := by
    refine hk.congr' ?_
    filter_upwards [hc_cap_eq] with n hn
    rw [hn]
  have hpair_lim := torus2Disc_l1_tendsto_kingman_of_ratio L m c_cap hL hm hc_cap_pos hc_cap_small
    ht k hk_cap π
  let η (n : ℕ) : ℝ :=
    (Fintype.card α : ℝ) * (B ^ 2 * ((M n).expansionRemainder (Fintype.card α) / c n) + 2 * A * c n)
  have hη_lim : Tendsto η atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => B ^ 2 * ((M n).expansionRemainder (Fintype.card α) / c n))
        atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := B ^ 2)).mul hrem_lim
    have h2 : Tendsto (fun n => 2 * A * c n) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := 2 * A)).mul hc0_lim
    simpa [η] using (tendsto_const_nhds (x := (Fintype.card α : ℝ))).mul (h1.add h2)
  refine squeeze_zero' (Eventually.of_forall fun n => Finset.sum_nonneg fun _ _ => abs_nonneg _)
    ?_ (by simpa using hη_lim.add hpair_lim)
  filter_upwards [hc_cap_eq] with n hcap_eq
  have hc_sm_n : A * c n ≤ 1 := hcap_eq ▸ hc_cap_small n
  have htri :
      ∑ y : SpatialConfig α (L n),
          |∑ x : SpatialConfig α (L n), fiberUnif (L n) π x *
              ((torus2DiscCanningsChain α (L n) ⟨(hm n).1.le, by linarith [(hm n).2]⟩
                (M n) (hN_card n)).P ^ k n) x y -
            ∑ σ : Finpartition (univ : Finset α),
              (partitionChain α).semigroup t π σ * fiberUnif (L n) σ y| ≤
        (∑ y : SpatialConfig α (L n),
            |∑ x : SpatialConfig α (L n), fiberUnif (L n) π x *
              (((torus2DiscCanningsChain α (L n) ⟨(hm n).1.le, by linarith [(hm n).2]⟩
                  (M n) (hN_card n)).P ^ k n) x y -
                ((torus2DiscPairwiseChain α (L n) ⟨(hm n).1.le, by linarith [(hm n).2]⟩
                  (hc_pos n).le hc_sm_n).P ^ k n) x y)|) +
          ∑ y : SpatialConfig α (L n),
            |∑ x : SpatialConfig α (L n), fiberUnif (L n) π x *
                ((torus2DiscPairwiseChain α (L n) ⟨(hm n).1.le, by linarith [(hm n).2]⟩
                  (hc_pos n).le hc_sm_n).P ^ k n) x y -
              ∑ σ : Finpartition (univ : Finset α),
                (partitionChain α).semigroup t π σ * fiberUnif (L n) σ y| := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun y _ => ?_
    have hsub :
        (∑ x : SpatialConfig α (L n), fiberUnif (L n) π x *
            (((torus2DiscCanningsChain α (L n) ⟨(hm n).1.le, by linarith [(hm n).2]⟩
                (M n) (hN_card n)).P ^ k n) x y -
              ((torus2DiscPairwiseChain α (L n) ⟨(hm n).1.le, by linarith [(hm n).2]⟩
                (hc_pos n).le hc_sm_n).P ^ k n) x y)) +
          (∑ x : SpatialConfig α (L n), fiberUnif (L n) π x *
              ((torus2DiscPairwiseChain α (L n) ⟨(hm n).1.le, by linarith [(hm n).2]⟩
                (hc_pos n).le hc_sm_n).P ^ k n) x y -
            ∑ σ : Finpartition (univ : Finset α),
              (partitionChain α).semigroup t π σ * fiberUnif (L n) σ y) =
        ∑ x : SpatialConfig α (L n), fiberUnif (L n) π x *
            ((torus2DiscCanningsChain α (L n) ⟨(hm n).1.le, by linarith [(hm n).2]⟩
              (M n) (hN_card n)).P ^ k n) x y -
          ∑ σ : Finpartition (univ : Finset α),
            (partitionChain α).semigroup t π σ * fiberUnif (L n) σ y := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      ring
    rw [← hsub]
    exact abs_add_le _ _
  have h1_le :
      ∑ y : SpatialConfig α (L n),
          |∑ x : SpatialConfig α (L n), fiberUnif (L n) π x *
            (((torus2DiscCanningsChain α (L n) ⟨(hm n).1.le, by linarith [(hm n).2]⟩
                (M n) (hN_card n)).P ^ k n) x y -
              ((torus2DiscPairwiseChain α (L n) ⟨(hm n).1.le, by linarith [(hm n).2]⟩
                (hc_pos n).le hc_sm_n).P ^ k n) x y)| ≤ η n := by
    calc ∑ y : SpatialConfig α (L n),
            |∑ x : SpatialConfig α (L n), fiberUnif (L n) π x *
              (((torus2DiscCanningsChain α (L n) ⟨(hm n).1.le, by linarith [(hm n).2]⟩
                  (M n) (hN_card n)).P ^ k n) x y -
                ((torus2DiscPairwiseChain α (L n) ⟨(hm n).1.le, by linarith [(hm n).2]⟩
                  (hc_pos n).le hc_sm_n).P ^ k n) x y)|
        ≤ ∑ y : SpatialConfig α (L n), ∑ x : SpatialConfig α (L n),
            fiberUnif (L n) π x *
              |((torus2DiscCanningsChain α (L n) ⟨(hm n).1.le, by linarith [(hm n).2]⟩
                  (M n) (hN_card n)).P ^ k n) x y -
                ((torus2DiscPairwiseChain α (L n) ⟨(hm n).1.le, by linarith [(hm n).2]⟩
                  (hc_pos n).le hc_sm_n).P ^ k n) x y| := by
          refine Finset.sum_le_sum fun y _ =>
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
          rw [abs_mul, abs_of_nonneg (fiberUnif_nonneg (L n) π x)]
      _ = ∑ x : SpatialConfig α (L n), fiberUnif (L n) π x *
            ∑ y : SpatialConfig α (L n),
              |((torus2DiscCanningsChain α (L n) ⟨(hm n).1.le, by linarith [(hm n).2]⟩
                  (M n) (hN_card n)).P ^ k n) x y -
                ((torus2DiscPairwiseChain α (L n) ⟨(hm n).1.le, by linarith [(hm n).2]⟩
                  (hc_pos n).le hc_sm_n).P ^ k n) x y| := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ x : SpatialConfig α (L n), fiberUnif (L n) π x * η n :=
          Finset.sum_le_sum fun x _ =>
            mul_le_mul_of_nonneg_left
              (torus2DiscCannings_pow_l1_sub_pairwise_le (L n)
                ⟨(hm n).1.le, by linarith [(hm n).2]⟩ (M n) (hN_card n) (hc_pos n) hc_sm_n (k n) x)
              (fiberUnif_nonneg (L n) π x)
      _ = η n := by rw [← Finset.sum_mul, fiberUnif_sum (L n) π, one_mul]
  have h2_eq :
      ∑ y : SpatialConfig α (L n),
          |∑ x : SpatialConfig α (L n), fiberUnif (L n) π x *
              ((torus2DiscPairwiseChain α (L n) ⟨(hm n).1.le, by linarith [(hm n).2]⟩
                (hc_pos n).le hc_sm_n).P ^ k n) x y -
            ∑ σ : Finpartition (univ : Finset α),
              (partitionChain α).semigroup t π σ * fiberUnif (L n) σ y| =
      ∑ y : SpatialConfig α (L n),
          |∑ x : SpatialConfig α (L n), fiberUnif (L n) π x *
              ((torus2DiscPairwiseChain α (L n) ⟨(hm n).1.le, by linarith [(hm n).2]⟩
                (hc_cap_pos n).1.le (hc_cap_small n)).P ^ k n) x y -
            ∑ σ : Finpartition (univ : Finset α),
              (partitionChain α).semigroup t π σ * fiberUnif (L n) σ y| := by
    have hP_eq :
        (torus2DiscPairwiseChain α (L n) ⟨(hm n).1.le, by linarith [(hm n).2]⟩
          (hc_pos n).le hc_sm_n).P =
        (torus2DiscPairwiseChain α (L n) ⟨(hm n).1.le, by linarith [(hm n).2]⟩
          (hc_cap_pos n).1.le (hc_cap_small n)).P := by
      dsimp only [torus2DiscPairwiseChain]
      rw [hcap_eq]
    simp_rw [hP_eq]
  change ∑ y : SpatialConfig α (L n),
      |∑ x : SpatialConfig α (L n), fiberUnif (L n) π x *
          ((torus2DiscCanningsChain α (L n) ⟨(hm n).1.le, by linarith [(hm n).2]⟩
            (M n) (hN_card n)).P ^ k n) x y -
        ∑ σ : Finpartition (univ : Finset α),
          (partitionChain α).semigroup t π σ * fiberUnif (L n) σ y| ≤ _
  linarith

private theorem torus2DiscCannings_macro_pointwise_le (L : ℕ) [NeZero L] {m : ℝ}
    (hmI : m ∈ Set.Icc (0 : ℝ) 1) {N : ℕ} {Ω : Type*} [Fintype Ω]
    (M : CanningsModel N Ω) (hN : Fintype.card α ≤ N)
    {c_cap : ℝ} (hc0 : 0 < M.pairCoalProb) (hcap_eq : c_cap = M.pairCoalProb)
    (hc_cap0 : 0 ≤ c_cap) (hc_cap_small : ((Fintype.card α).choose 2 : ℝ) * c_cap ≤ 1)
    {k1 k2 : ℕ} (hk : k2 = k1) (x0 : SpatialConfig α L) (target : SpatialConfig α L → ℝ) :
    ∑ y : SpatialConfig α L,
        |(torus2DiscCanningsChain α L hmI M hN).stepN k1 x0 y - target y| ≤
      (Fintype.card α : ℝ) *
          ((((2 ^ Fintype.card α) ^ Fintype.card α : ℕ) : ℝ) ^ 2 *
              (M.expansionRemainder (Fintype.card α) / M.pairCoalProb) +
            2 * ((Fintype.card α).choose 2 : ℝ) * M.pairCoalProb) +
        ∑ y : SpatialConfig α L,
          |((torus2DiscPairwiseChain α L hmI hc_cap0 hc_cap_small).P ^ k2) x0 y - target y| := by
  subst hk
  subst hcap_eq
  dsimp only [FinChain.stepN]
  have htri :
      ∑ y : SpatialConfig α L,
          |((torus2DiscCanningsChain α L hmI M hN).P ^ k2) x0 y - target y| ≤
        (∑ y : SpatialConfig α L,
            |((torus2DiscCanningsChain α L hmI M hN).P ^ k2) x0 y -
              ((torus2DiscPairwiseChain α L hmI hc0.le hc_cap_small).P ^ k2) x0 y|) +
          ∑ y : SpatialConfig α L,
            |((torus2DiscPairwiseChain α L hmI hc0.le hc_cap_small).P ^ k2) x0 y - target y| := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun y _ => abs_sub_le _ _ _
  have h1 := torus2DiscCannings_pow_l1_sub_pairwise_le L hmI M hN hc0 hc_cap_small k2 x0
  exact htri.trans (add_le_add h1 le_rfl)

/-- Source: berestycki2009, sec. 5.4, Thm. 5.8, pp. 143–144; mohle_sagitov2001, Thm. 2.1. -/
theorem torus2DiscCannings_macroscopic_posTime_l1_tendsto
    (L : ℕ → ℕ) [∀ n, NeZero (L n)] (m : ℕ → ℝ)
    {Ω : ℕ → Type*} [∀ n, Fintype (Ω n)] (N : ℕ → ℕ) (M : ∀ n, CanningsModel (N n) (Ω n))
    (hL : Tendsto (fun n => (L n : ℝ)) atTop atTop)
    (hm : ∀ n, 0 < m n ∧ m n ≤ 1 / 2)
    (hN : Tendsto (fun n => (N n : ℝ)) atTop atTop)
    (hN_card : ∀ n, Fintype.card α ≤ N n)
    (hd : Tendsto (fun n => (M n).tripleCoalProb / (M n).pairCoalProb) atTop (𝓝 0))
    (hc_pos : ∀ n, 0 < (M n).pairCoalProb)
    {c_dist : ℝ} (hc_dist : 0 < c_dist)
    (f : ∀ n, ((⊥ : Finpartition (univ : Finset α)).parts → FiniteTorus 2 (L n)))
    (hf : ∀ a b : (⊥ : Finpartition (univ : Finset α)).parts, a ≠ b →
      ∀ᶠ n in atTop, c_dist * (L n : ℝ) ≤
        (max (torusDist (L n) ((f n a - f n b) 0)) (torusDist (L n) ((f n a - f n b) 1)) : ℝ))
    {t : ℝ} (ht : 0 < t) :
    let h (n : ℕ) :=
      (L n : ℝ) ^ 2 / (M n).pairCoalProb + (L n : ℝ) ^ 2 * Real.log (L n : ℝ) / (Real.pi * m n)
    Tendsto (fun n =>
      ∑ y : SpatialConfig α (L n),
        |(torus2DiscCanningsChain α (L n) ⟨(hm n).1.le, by linarith [(hm n).2]⟩
            (M n) (hN_card n)).stepN ⌊t * h n⌋₊ ⟨⊥, f n⟩ y -
          ∑ σ : Finpartition (univ : Finset α),
            (partitionChain α).semigroup t ⊥ σ * fiberUnif (L n) σ y|)
      atTop (𝓝 0) := by
  intro h
  let c (n : ℕ) := (M n).pairCoalProb
  have hc0_lim : Tendsto c atTop (𝓝 0) := pairCoalProb_tendsto_zero N M hN hd
  have hrem_lim : Tendsto (fun n => (M n).expansionRemainder (Fintype.card α) / c n)
      atTop (𝓝 0) :=
    expansionRemainder_div_pairCoalProb_tendsto_zero N M hN hd hc_pos (Fintype.card α)
  let A : ℝ := ((Fintype.card α).choose 2 : ℝ)
  let B : ℝ := (((2 ^ Fintype.card α) ^ Fintype.card α : ℕ) : ℝ)
  let c_cap (n : ℕ) := min (c n) (1 / (A + 1))
  have hc_cap_eq : ∀ᶠ n in atTop, c_cap n = c n := by
    filter_upwards [(tendsto_order.1 hc0_lim).2 (1 / (A + 1)) (by positivity)] with n hn
    exact min_eq_left hn.le
  have hc_cap_pos : ∀ n, 0 < c_cap n ∧ c_cap n ≤ 1 := fun n =>
    ⟨lt_min (hc_pos n) (by positivity), (min_le_left _ _).trans (pairCoalProb_le_one (M n))⟩
  have hc_cap_small : ∀ n, A * c_cap n ≤ 1 := fun n => by
    have h1 : c_cap n ≤ 1 / (A + 1) := min_le_right _ _
    have h2 : A * c_cap n ≤ A * (1 / (A + 1)) := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
    have h3 : A * (1 / (A + 1)) ≤ 1 := by rw [mul_one_div, div_le_one (by positivity)]; linarith
    exact h2.trans h3
  have hpair_lim := torus2Disc_macroscopic_posTime_l1_tendsto L m c_cap hL hm hc_cap_pos
    hc_cap_small hc_dist f hf ht
  let η (n : ℕ) : ℝ :=
    (Fintype.card α : ℝ) * (B ^ 2 * ((M n).expansionRemainder (Fintype.card α) / c n) + 2 * A * c n)
  have hη_lim : Tendsto η atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => B ^ 2 * ((M n).expansionRemainder (Fintype.card α) / c n))
        atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := B ^ 2)).mul hrem_lim
    have h2 : Tendsto (fun n => 2 * A * c n) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := 2 * A)).mul hc0_lim
    simpa [η] using (tendsto_const_nhds (x := (Fintype.card α : ℝ))).mul (h1.add h2)
  have hsum_lim := hη_lim.add hpair_lim
  rw [add_zero] at hsum_lim
  refine squeeze_zero' (Eventually.of_forall fun n => Finset.sum_nonneg fun _ _ => abs_nonneg _)
    ?_ hsum_lim
  filter_upwards [hc_cap_eq] with n hcap_eq
  refine torus2DiscCannings_macro_pointwise_le (L n) ⟨(hm n).1.le, by linarith [(hm n).2]⟩
    (M n) (hN_card n) (hc_pos n) hcap_eq (hc_cap_pos n).1.le (hc_cap_small n) ?_ ⟨⊥, f n⟩ _
  dsimp only [h, c]
  rw [hcap_eq]

private theorem cannings_timescale_tendsto_atTop
    (L : ℕ → ℕ) [∀ n, NeZero (L n)] (m : ℕ → ℝ)
    {Ω : ℕ → Type*} [∀ n, Fintype (Ω n)] (N : ℕ → ℕ) (M : ∀ n, CanningsModel (N n) (Ω n))
    (hL : Tendsto (fun n => (L n : ℝ)) atTop atTop)
    (hm : ∀ n, 0 < m n ∧ m n ≤ 1 / 2)
    (hc_pos : ∀ n, 0 < (M n).pairCoalProb) :
    Tendsto (fun n => (L n : ℝ) ^ 2 / (M n).pairCoalProb +
      (L n : ℝ) ^ 2 * Real.log (L n : ℝ) / (Real.pi * m n)) atTop atTop := by
  have h1 : Tendsto (fun n => (L n : ℝ) ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hL
  refine tendsto_atTop_mono' atTop ?_ h1
  filter_upwards [hL.eventually_ge_atTop 2] with n hn
  have hlog : 0 < Real.log (L n : ℝ) := Real.log_pos (by linarith)
  have h1n : (L n : ℝ) ^ 2 ≤ (L n : ℝ) ^ 2 / (M n).pairCoalProb :=
    (le_div_iff₀ (hc_pos n)).2 (mul_le_of_le_one_right (sq_nonneg _) (pairCoalProb_le_one (M n)))
  have h2n : 0 ≤ (L n : ℝ) ^ 2 * Real.log (L n : ℝ) / (Real.pi * m n) :=
    div_nonneg (mul_nonneg (sq_nonneg _) hlog.le) (mul_nonneg Real.pi_pos.le (hm n).1.le)
  linarith

end DiscreteCanningsReduction

section ModelInstantiations

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Source: berestycki2009, sec. 5.4, Thm. 5.8, Eqs. (141)–(142), pp. 143–144. -/
theorem torus2_structured_neutral_kingman_limit
    [MetricSpace (Finpartition (univ : Finset α))]
    [SecondCountableTopology (Finpartition (univ : Finset α))]
    [BorelSpace (Finpartition (univ : Finset α))]
    {T : ℝ} (hT : 0 < T)
    [MeasurableSpace (D T (Finpartition (univ : Finset α)))]
    [BorelSpace (D T (Finpartition (univ : Finset α)))]
    (L : ℕ → ℕ) [∀ n, NeZero (L n)] (ν γ : ℕ → ℝ)
    (hL : Tendsto (fun n => (L n : ℝ)) atTop atTop)
    (hν : ∀ n, 0 < ν n) (hγ : ∀ n, 0 < γ n) :
    let h (n : ℕ) :=
      (L n : ℝ) ^ 2 / γ n + (L n : ℝ) ^ 2 * Real.log (L n : ℝ) / (Real.pi * ν n)
    Tendsto (fun n =>
        torus2CoalUniformPathLaw (α := α) (L := L n)
          (mul_nonneg (le_max_left 0 (h n)) (hν n).le)
          (mul_nonneg (le_max_left 0 (h n)) (hγ n).le) hT)
        atTop (𝓝 ((partitionChain α).pathProbabilityMeasure ⊥ hT)) ∧
      ∀ {c : ℝ}, 0 < c →
        ∀ (f : ∀ n, ((⊥ : Finpartition (univ : Finset α)).parts → FiniteTorus 2 (L n))),
          (∀ a b : (⊥ : Finpartition (univ : Finset α)).parts, a ≠ b →
            ∀ᶠ n in atTop, c * (L n : ℝ) ≤
              (max (torusDist (L n) ((f n a - f n b) 0))
                (torusDist (L n) ((f n a - f n b) 1)) : ℝ)) →
          Tendsto (fun n =>
              torus2CoalPathLaw (α := α) (L := L n)
                (mul_nonneg (le_max_left 0 (h n)) (hν n).le)
                (mul_nonneg (le_max_left 0 (h n)) (hγ n).le) hT ⟨⊥, f n⟩)
            atTop (𝓝 ((partitionChain α).pathProbabilityMeasure ⊥ hT)) :=
  ⟨torus2Coal_uniform_skorokhod_tendsto hT L ν γ hL hν hγ,
    fun hc f hf => torus2Coal_macroscopic_skorokhod_tendsto hT L ν γ hL hν hγ hc f hf⟩

/-- Source: berestycki2009, sec. 5.4, Thm. 5.8, Eqs. (141)–(142), pp. 143–144. -/
theorem torus2_structured_structure_kingman_limit
    [MetricSpace (Finpartition (univ : Finset α))]
    [SecondCountableTopology (Finpartition (univ : Finset α))]
    [BorelSpace (Finpartition (univ : Finset α))]
    {T : ℝ} (hT : 0 < T)
    [MeasurableSpace (D T (Finpartition (univ : Finset α)))]
    [BorelSpace (D T (Finpartition (univ : Finset α)))]
    (L : ℕ → ℕ) [∀ n, NeZero (L n)] (N ν : ℕ → ℝ)
    (hL : Tendsto (fun n => (L n : ℝ)) atTop atTop)
    (hN : ∀ n, 0 < N n) (hν : ∀ n, 0 < ν n) :
    let h (n : ℕ) :=
      (L n : ℝ) ^ 2 * N n + (L n : ℝ) ^ 2 * Real.log (L n : ℝ) / (Real.pi * ν n)
    Tendsto (fun n =>
        torus2CoalUniformPathLaw (α := α) (L := L n)
          (mul_nonneg (le_max_left 0 (h n)) (hν n).le)
          (mul_nonneg (le_max_left 0 (h n)) (inv_pos.2 (hN n)).le) hT)
        atTop (𝓝 ((partitionChain α).pathProbabilityMeasure ⊥ hT)) ∧
      ∀ {c : ℝ}, 0 < c →
        ∀ (f : ∀ n, ((⊥ : Finpartition (univ : Finset α)).parts → FiniteTorus 2 (L n))),
          (∀ a b : (⊥ : Finpartition (univ : Finset α)).parts, a ≠ b →
            ∀ᶠ n in atTop, c * (L n : ℝ) ≤
              (max (torusDist (L n) ((f n a - f n b) 0))
                (torusDist (L n) ((f n a - f n b) 1)) : ℝ)) →
          Tendsto (fun n =>
              torus2CoalPathLaw (α := α) (L := L n)
                (mul_nonneg (le_max_left 0 (h n)) (hν n).le)
                (mul_nonneg (le_max_left 0 (h n)) (inv_pos.2 (hN n)).le) hT ⟨⊥, f n⟩)
            atTop (𝓝 ((partitionChain α).pathProbabilityMeasure ⊥ hT)) := by
  intro h
  have hh_eq (n : ℕ) :
      (L n : ℝ) ^ 2 / (N n)⁻¹ + (L n : ℝ) ^ 2 * Real.log (L n : ℝ) / (Real.pi * ν n) = h n := by
    dsimp only [h]; rw [div_inv_eq_mul]
  refine ⟨?_, fun hc f hf => ?_⟩
  · have h1 := torus2Coal_uniform_skorokhod_tendsto (α := α) hT L ν (fun n => (N n)⁻¹)
      hL hν (fun n => inv_pos.2 (hN n))
    refine h1.congr fun n => ?_
    simp only [hh_eq n]
  · have h2 := torus2Coal_macroscopic_skorokhod_tendsto (α := α) hT L ν (fun n => (N n)⁻¹)
      hL hν (fun n => inv_pos.2 (hN n)) hc f hf
    refine h2.congr fun n => ?_
    simp only [hh_eq n]

/-- Source: berestycki2009, sec. 5.4, Thm. 5.8, Eqs. (141)–(142), pp. 143–144. -/
theorem torus2_moran_structure_kingman_limit
    [MetricSpace (Finpartition (univ : Finset α))]
    [SecondCountableTopology (Finpartition (univ : Finset α))]
    [BorelSpace (Finpartition (univ : Finset α))]
    {T : ℝ} (hT : 0 < T)
    [MeasurableSpace (D T (Finpartition (univ : Finset α)))]
    [BorelSpace (D T (Finpartition (univ : Finset α)))]
    (L N : ℕ → ℕ) [∀ n, NeZero (L n)] (ν : ℕ → ℝ)
    (hL : Tendsto (fun n => (L n : ℝ)) atTop atTop)
    (hN2 : ∀ n, 2 ≤ N n) (hν : ∀ n, 0 < ν n) :
    let γ (n : ℕ) := ((N n : ℝ) / 2) * (moranModel (N n) (by have := hN2 n; omega)).pairCoalProb
    let h (n : ℕ) :=
      (L n : ℝ) ^ 2 * (N n : ℝ) + (L n : ℝ) ^ 2 * Real.log (L n : ℝ) / (Real.pi * ν n)
    (∀ n, γ n = 1 / (N n : ℝ)) ∧
      Tendsto (fun n =>
          torus2CoalUniformPathLaw (α := α) (L := L n)
            (mul_nonneg (le_max_left 0 (h n)) (hν n).le)
            (mul_nonneg (le_max_left 0 (h n))
              (mul_nonneg (div_nonneg (Nat.cast_nonneg (N n)) (by norm_num : (0 : ℝ) ≤ 2))
                (moranModel (N n) (by have := hN2 n; omega)).pairCoalProb_nonneg)) hT)
          atTop (𝓝 ((partitionChain α).pathProbabilityMeasure ⊥ hT)) ∧
      ∀ {c : ℝ}, 0 < c →
        ∀ (f : ∀ n, ((⊥ : Finpartition (univ : Finset α)).parts → FiniteTorus 2 (L n))),
          (∀ a b : (⊥ : Finpartition (univ : Finset α)).parts, a ≠ b →
            ∀ᶠ n in atTop, c * (L n : ℝ) ≤
              (max (torusDist (L n) ((f n a - f n b) 0))
                (torusDist (L n) ((f n a - f n b) 1)) : ℝ)) →
          Tendsto (fun n =>
              torus2CoalPathLaw (α := α) (L := L n)
                (mul_nonneg (le_max_left 0 (h n)) (hν n).le)
                (mul_nonneg (le_max_left 0 (h n))
                  (mul_nonneg (div_nonneg (Nat.cast_nonneg (N n)) (by norm_num : (0 : ℝ) ≤ 2))
                    (moranModel (N n) (by have := hN2 n; omega)).pairCoalProb_nonneg))
                hT ⟨⊥, f n⟩)
            atTop (𝓝 ((partitionChain α).pathProbabilityMeasure ⊥ hT)) := by
  intro γ h
  have hγ_eq (n : ℕ) : γ n = 1 / (N n : ℝ) := by
    dsimp only [γ]
    rw [moranModel_pairCoalProb (N n) (hN2 n)]
    have hN0 : (N n : ℝ) ≠ 0 := by
      have : (2 : ℝ) ≤ (N n : ℝ) := by exact_mod_cast hN2 n
      linarith
    field_simp
  have hγ_pos (n : ℕ) : 0 < γ n := by
    rw [hγ_eq n]
    have : (0 : ℝ) < (N n : ℝ) := by
      have : (2 : ℝ) ≤ (N n : ℝ) := by exact_mod_cast hN2 n
      linarith
    positivity
  have hh_eq (n : ℕ) :
      (L n : ℝ) ^ 2 / γ n + (L n : ℝ) ^ 2 * Real.log (L n : ℝ) / (Real.pi * ν n) = h n := by
    dsimp only [h]
    rw [hγ_eq n, one_div, div_inv_eq_mul]
  refine ⟨hγ_eq, ?_, fun hc f hf => ?_⟩
  · have h1 := torus2Coal_uniform_skorokhod_tendsto (α := α) hT L ν γ hL hν hγ_pos
    refine h1.congr fun n => ?_
    simp only [hh_eq n]
  · have h2 := torus2Coal_macroscopic_skorokhod_tendsto (α := α) hT L ν γ hL hν hγ_pos hc f hf
    refine h2.congr fun n => ?_
    simp only [hh_eq n]

/-- Source: berestycki2009, sec. 5.4, Thm. 5.8, Eqs. (141)–(142), pp. 143–144;
mohle_sagitov2001, Thm. 2.1. -/
theorem torus2_cannings_structure_kingman_limit
    [MetricSpace (Finpartition (univ : Finset α))]
    [SecondCountableTopology (Finpartition (univ : Finset α))]
    [BorelSpace (Finpartition (univ : Finset α))]
    {T : ℝ} (hT : 0 < T)
    [MeasurableSpace (D T (Finpartition (univ : Finset α)))]
    [BorelSpace (D T (Finpartition (univ : Finset α)))]
    (L : ℕ → ℕ) [∀ n, NeZero (L n)] (m : ℕ → ℝ)
    {Ω : ℕ → Type*} [∀ n, Fintype (Ω n)] (N : ℕ → ℕ) (M : ∀ n, CanningsModel (N n) (Ω n))
    (hL : Tendsto (fun n => (L n : ℝ)) atTop atTop)
    (hm : ∀ n, 0 < m n ∧ m n ≤ 1 / 2)
    (hN : Tendsto (fun n => (N n : ℝ)) atTop atTop)
    (hN_card : ∀ n, Fintype.card α ≤ N n)
    (hd : Tendsto (fun n => (M n).tripleCoalProb / (M n).pairCoalProb) atTop (𝓝 0))
    (hc_pos : ∀ n, 0 < (M n).pairCoalProb) :
    let C (n : ℕ) := torus2DiscCanningsChain α (L n)
      ⟨(hm n).1.le, by linarith [(hm n).2]⟩ (M n) (hN_card n)
    let h (n : ℕ) :=
      (L n : ℝ) ^ 2 / (M n).pairCoalProb + (L n : ℝ) ^ 2 * Real.log (L n : ℝ) / (Real.pi * m n)
    Tendsto (fun n => discSpatialUniformPathLaw (C n) (h n) hT)
        atTop (𝓝 ((partitionChain α).pathProbabilityMeasure ⊥ hT)) ∧
      ∀ {c_dist : ℝ}, 0 < c_dist →
        ∀ (f : ∀ n, ((⊥ : Finpartition (univ : Finset α)).parts → FiniteTorus 2 (L n))),
          (∀ a b : (⊥ : Finpartition (univ : Finset α)).parts, a ≠ b →
            ∀ᶠ n in atTop, c_dist * (L n : ℝ) ≤
              (max (torusDist (L n) ((f n a - f n b) 0))
                (torusDist (L n) ((f n a - f n b) 1)) : ℝ)) →
          Tendsto (fun n => discSpatialPathLaw (C n) (h n) hT ⟨⊥, f n⟩)
            atTop (𝓝 ((partitionChain α).pathProbabilityMeasure ⊥ hT)) := by
  intro C h
  have hh := cannings_timescale_tendsto_atTop L m N M hL hm hc_pos
  have hmono : ∀ n x y, (C n).P x y ≠ 0 → x.1 ≤ y.1 := fun n x y hxy =>
    torus2DiscCanningsChain_P_mono (L n) ⟨(hm n).1.le, by linarith [(hm n).2]⟩ (M n) (hN_card n) hxy
  have hl1_unif : ∀ {t : ℝ}, 0 ≤ t → ∀ (π : Finpartition (univ : Finset α)) (k : ℕ → ℕ),
      Tendsto (fun n => (k n : ℝ) / h n) atTop (𝓝 t) →
      Tendsto (fun n =>
        ∑ y : SpatialConfig α (L n),
          |∑ x : SpatialConfig α (L n), fiberUnif (L n) π x * (C n).stepN (k n) x y -
            ∑ σ : Finpartition (univ : Finset α),
              (partitionChain α).semigroup t π σ * fiberUnif (L n) σ y|)
        atTop (𝓝 0) :=
    fun ht π k hk => torus2DiscCannings_l1_tendsto_kingman_of_ratio L m N M hL hm hN hN_card
      hd hc_pos ht k hk π
  refine ⟨discSpatial_uniform_skorokhod_tendsto hT L C h hh hmono hl1_unif,
    fun hc_dist f hf => discSpatial_macroscopic_skorokhod_tendsto hT L C h hh hmono hl1_unif f
      (fun ht => torus2DiscCannings_macroscopic_posTime_l1_tendsto L m N M hL hm hN hN_card
        hd hc_pos hc_dist f hf ht)⟩

/-- Source: berestycki2009, sec. 5.4, Thm. 5.8, Eqs. (141)–(142), pp. 143–144;
ewens2004, sec. 3.3. -/
theorem torus2_wf_haploid_structure_kingman_limit
    [MetricSpace (Finpartition (univ : Finset α))]
    [SecondCountableTopology (Finpartition (univ : Finset α))]
    [BorelSpace (Finpartition (univ : Finset α))]
    {T : ℝ} (hT : 0 < T)
    [MeasurableSpace (D T (Finpartition (univ : Finset α)))]
    [BorelSpace (D T (Finpartition (univ : Finset α)))]
    (L N : ℕ → ℕ) [∀ n, NeZero (L n)] (m : ℕ → ℝ)
    (hL : Tendsto (fun n => (L n : ℝ)) atTop atTop)
    (hm : ∀ n, 0 < m n ∧ m n ≤ 1 / 2)
    (hN : Tendsto (fun n => (N n : ℝ)) atTop atTop)
    (hN2 : ∀ n, 2 ≤ N n)
    (hN_card : ∀ n, Fintype.card α ≤ N n) :
    let C (n : ℕ) := torus2DiscCanningsChain α (L n)
      ⟨(hm n).1.le, by linarith [(hm n).2]⟩ (wfModel (N n)) (hN_card n)
    let h (n : ℕ) :=
      (L n : ℝ) ^ 2 * (N n : ℝ) + (L n : ℝ) ^ 2 * Real.log (L n : ℝ) / (Real.pi * m n)
    Tendsto (fun n => discSpatialUniformPathLaw (C n) (h n) hT)
        atTop (𝓝 ((partitionChain α).pathProbabilityMeasure ⊥ hT)) ∧
      ∀ {c_dist : ℝ}, 0 < c_dist →
        ∀ (f : ∀ n, ((⊥ : Finpartition (univ : Finset α)).parts → FiniteTorus 2 (L n))),
          (∀ a b : (⊥ : Finpartition (univ : Finset α)).parts, a ≠ b →
            ∀ᶠ n in atTop, c_dist * (L n : ℝ) ≤
              (max (torusDist (L n) ((f n a - f n b) 0))
                (torusDist (L n) ((f n a - f n b) 1)) : ℝ)) →
          Tendsto (fun n => discSpatialPathLaw (C n) (h n) hT ⟨⊥, f n⟩)
            atTop (𝓝 ((partitionChain α).pathProbabilityMeasure ⊥ hT)) := by
  intro C h
  have hpair (n : ℕ) : (wfModel (N n)).pairCoalProb = 1 / (N n : ℝ) :=
    wfModel_pairCoalProb (N n) (hN2 n)
  have hc_pos (n : ℕ) : 0 < (wfModel (N n)).pairCoalProb := by
    rw [hpair n]
    have : (2 : ℝ) ≤ (N n : ℝ) := by exact_mod_cast hN2 n
    positivity
  have hd : Tendsto (fun n => (wfModel (N n)).tripleCoalProb / (wfModel (N n)).pairCoalProb)
      atTop (𝓝 0) := by
    have hinv : Tendsto (fun n => 1 / (N n : ℝ)) atTop (𝓝 0) :=
      hN.inv_tendsto_atTop.congr fun n => by simp [one_div]
    refine hinv.congr' ?_
    filter_upwards [hN.eventually_ge_atTop 3] with n hn
    rw [hpair n, wfModel_tripleCoalProb (N n) (by exact_mod_cast hn)]
    have hN0 : (N n : ℝ) ≠ 0 := by linarith
    field_simp
  have hh_eq (n : ℕ) :
      (L n : ℝ) ^ 2 / (wfModel (N n)).pairCoalProb +
        (L n : ℝ) ^ 2 * Real.log (L n : ℝ) / (Real.pi * m n) = h n := by
    dsimp only [h]; rw [hpair n, one_div, div_inv_eq_mul]
  have hmain := torus2_cannings_structure_kingman_limit (α := α) hT L m N
    (fun n => wfModel (N n)) hL hm hN hN_card hd hc_pos
  refine ⟨hmain.1.congr fun n => by dsimp only [C]; rw [hh_eq n],
    fun hc_dist f hf => (hmain.2 hc_dist f hf).congr fun n => by dsimp only [C]; rw [hh_eq n]⟩

/-- Source: berestycki2009, sec. 5.4, Thm. 5.8, Eqs. (141)–(142), pp. 143–144;
ewens2004, sec. 3.2. -/
theorem torus2_wf_diploid_structure_kingman_limit
    [MetricSpace (Finpartition (univ : Finset α))]
    [SecondCountableTopology (Finpartition (univ : Finset α))]
    [BorelSpace (Finpartition (univ : Finset α))]
    {T : ℝ} (hT : 0 < T)
    [MeasurableSpace (D T (Finpartition (univ : Finset α)))]
    [BorelSpace (D T (Finpartition (univ : Finset α)))]
    (L N : ℕ → ℕ) [∀ n, NeZero (L n)] (m : ℕ → ℝ)
    (hL : Tendsto (fun n => (L n : ℝ)) atTop atTop)
    (hm : ∀ n, 0 < m n ∧ m n ≤ 1 / 2)
    (hN : Tendsto (fun n => (N n : ℝ)) atTop atTop)
    (hN1 : ∀ n, 1 ≤ N n)
    (hN_card : ∀ n, Fintype.card α ≤ 2 * N n) :
    let C (n : ℕ) := torus2DiscCanningsChain α (L n)
      ⟨(hm n).1.le, by linarith [(hm n).2]⟩ (wfModel (2 * N n)) (hN_card n)
    let h (n : ℕ) :=
      2 * (L n : ℝ) ^ 2 * (N n : ℝ) + (L n : ℝ) ^ 2 * Real.log (L n : ℝ) / (Real.pi * m n)
    (∀ k : ℕ, (wfModel (2 * k)).countKernel = wfDiploid k) ∧
      Tendsto (fun n => discSpatialUniformPathLaw (C n) (h n) hT)
        atTop (𝓝 ((partitionChain α).pathProbabilityMeasure ⊥ hT)) ∧
      ∀ {c_dist : ℝ}, 0 < c_dist →
        ∀ (f : ∀ n, ((⊥ : Finpartition (univ : Finset α)).parts → FiniteTorus 2 (L n))),
          (∀ a b : (⊥ : Finpartition (univ : Finset α)).parts, a ≠ b →
            ∀ᶠ n in atTop, c_dist * (L n : ℝ) ≤
              (max (torusDist (L n) ((f n a - f n b) 0))
                (torusDist (L n) ((f n a - f n b) 1)) : ℝ)) →
          Tendsto (fun n => discSpatialPathLaw (C n) (h n) hT ⟨⊥, f n⟩)
            atTop (𝓝 ((partitionChain α).pathProbabilityMeasure ⊥ hT)) := by
  intro C h
  have h2N : Tendsto (fun n => ((2 * N n : ℕ) : ℝ)) atTop atTop := by
    have h2 : Tendsto (fun n => (2 : ℝ) * (N n : ℝ)) atTop atTop :=
      Tendsto.const_mul_atTop (by norm_num) hN
    exact h2.congr fun n => by push_cast; rfl
  have h2N2 : ∀ n, 2 ≤ 2 * N n := fun n => by have := hN1 n; omega
  have hmain := torus2_wf_haploid_structure_kingman_limit (α := α) hT L (fun n => 2 * N n) m
    hL hm h2N h2N2 hN_card
  have hh_eq (n : ℕ) :
      (L n : ℝ) ^ 2 * ((2 * N n : ℕ) : ℝ) +
        (L n : ℝ) ^ 2 * Real.log (L n : ℝ) / (Real.pi * m n) = h n := by
    dsimp only [h]; push_cast; ring
  refine ⟨fun k => wfModel_countKernel (2 * k),
    hmain.1.congr fun n => by dsimp only [C]; rw [hh_eq n],
    fun hc_dist f hf => (hmain.2 hc_dist f hf).congr fun n => by dsimp only [C]; rw [hh_eq n]⟩

end ModelInstantiations

end


end Rhone.Coalescent
