/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Dynamics.HardyWeinberg
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

/-! # Abo gene counting -/

@[expose] public section
noncomputable section
namespace Rhone.Statistics.AboGeneCounting
open Rhone.Dynamics

structure Frequencies where
  a : ℝ
  b : ℝ
  o : ℝ

def IsSimplex (p : Frequencies) : Prop :=
  0 ≤ p.a ∧ 0 ≤ p.b ∧ 0 ≤ p.o ∧ p.a+p.b+p.o = 1

def IsPositive (p : Frequencies) : Prop :=
  0 < p.a ∧ 0 < p.b ∧ 0 < p.o

def mixedClass (x o : ℝ) : ℝ := x*(x+2*o)

def phenotype (p : Frequencies) : Fin 4 → ℝ :=
  ![mixedClass p.a p.o, mixedClass p.b p.o, 2*p.a*p.b, p.o^2]

theorem phenotype_randomMating (g : Fin 3 × Fin 3 → ℝ) :
    let h := randomMating g
    phenotype ⟨alleleFreq g 0, alleleFreq g 1, alleleFreq g 2⟩ =
      ![h (0,0)+h (0,2)+h (2,0), h (1,1)+h (1,2)+h (2,1),
        h (0,1)+h (1,0), h (2,2)] := by
  dsimp
  funext j
  fin_cases j <;> simp [phenotype, mixedClass, randomMating] <;> ring

theorem phenotype_total (p : Frequencies) (hp : IsSimplex p) :
    ∑ j, phenotype p j = 1 := by
  have h : ∑ j, phenotype p j = (p.a+p.b+p.o)^2 := by
    simp [phenotype, mixedClass, Fin.sum_univ_four]
    ring
  rw [h, hp.2.2.2]
  norm_num

theorem phenotype_nonneg (p : Frequencies) (hp : IsSimplex p) (j : Fin 4) :
    0 ≤ phenotype p j := by
  obtain ⟨ha,hb,ho,_⟩ := hp
  fin_cases j <;> simp [phenotype, mixedClass] <;> positivity

theorem phenotype_recover (p : Frequencies) (hp : IsSimplex p) :
    p.a = 1-Real.sqrt (phenotype p 1 + phenotype p 3) ∧
    p.b = 1-Real.sqrt (phenotype p 0 + phenotype p 3) ∧
    p.o = Real.sqrt (phenotype p 3) := by
  obtain ⟨ha,hb,ho,hs⟩ := hp
  have hB : phenotype p 1 + phenotype p 3 = (p.b+p.o)^2 := by
    simp [phenotype, mixedClass]
    ring
  have hA : phenotype p 0 + phenotype p 3 = (p.a+p.o)^2 := by
    simp [phenotype, mixedClass]
    ring
  rw [hB, hA, Real.sqrt_sq (add_nonneg hb ho), Real.sqrt_sq (add_nonneg ha ho)]
  exact ⟨by linarith, by linarith, (Real.sqrt_sq ho).symm⟩

structure Counts where
  a : ℕ
  b : ℕ
  ab : ℕ
  o : ℕ

def Counts.total (n : Counts) : ℝ := (n.a : ℝ)+n.b+n.ab+n.o

def expectedHalfCounts (n : Counts) (p : Frequencies) : Frequencies :=
  ⟨(n.a : ℝ)*(p.a+p.o)/(p.a+2*p.o)+n.ab/2,
   (n.b : ℝ)*(p.b+p.o)/(p.b+2*p.o)+n.ab/2,
   (n.o : ℝ)+(n.a : ℝ)*p.o/(p.a+2*p.o)+(n.b : ℝ)*p.o/(p.b+2*p.o)⟩

def geneCountStep (n : Counts) (p : Frequencies) : Frequencies :=
  let c := expectedHalfCounts n p
  ⟨c.a/n.total, c.b/n.total, c.o/n.total⟩

def logLikelihood (n : Counts) (p : Frequencies) : ℝ :=
  (n.a : ℝ)*Real.log (mixedClass p.a p.o) +
  (n.b : ℝ)*Real.log (mixedClass p.b p.o) +
  (n.ab : ℝ)*Real.log (2*p.a*p.b) + (n.o : ℝ)*Real.log (p.o^2)

theorem geneCountStep_simplex (n : Counts) (p : Frequencies) (hp : IsPositive p)
    (hn : 0 < n.total) : IsSimplex (geneCountStep n p) := by
  obtain ⟨ha,hb,ho⟩ := hp
  unfold IsSimplex geneCountStep expectedHalfCounts
  dsimp only
  refine ⟨by positivity, by positivity, by positivity, ?_⟩
  have hA : p.a+2*p.o ≠ 0 := by positivity
  have hB : p.b+2*p.o ≠ 0 := by positivity
  field_simp [hA,hB,hn.ne']
  unfold Counts.total
  ring

theorem latent_heterozygote_posterior {x o : ℝ} (hx : 0 < x) (ho : 0 < o) :
    (2*x*o)/mixedClass x o = 2*o/(x+2*o) := by
  unfold mixedClass
  have h : x+2*o ≠ 0 := by positivity
  field_simp [hx.ne', h]

private theorem mixed_gain {x o X O : ℝ}
    (hx : 0 < x) (ho : 0 < o) (hX : 0 < X) (hO : 0 < O) :
    2*((x+o)/(x+2*o))*Real.log (X/x) +
      2*(o/(x+2*o))*Real.log (O/o) ≤
    Real.log (mixedClass X O) - Real.log (mixedClass x o) := by
  let t := x/(x+2*o)
  let u := (2*o)/(x+2*o)
  let r := X/x
  let s := O/o
  have hd : x+2*o ≠ 0 := by positivity
  have ht : 0 ≤ t := by unfold t; positivity
  have hu : 0 ≤ u := by unfold u; positivity
  have hsum : t+u=1 := by unfold t u; rw [← add_div, div_self hd]
  have hr : 0 < r := by unfold r; positivity
  have hs : 0 < s := by unfold s; positivity
  have hmix : t*(r*r)+u*(r*s) = mixedClass X O / mixedClass x o := by
    unfold t u r s mixedClass
    field_simp [hd, hx.ne', ho.ne']

  have hJ := strictConcaveOn_log_Ioi.concaveOn.2
    (show r*r ∈ Set.Ioi (0:ℝ) from Set.mem_Ioi.mpr (mul_pos hr hr))
    (show r*s ∈ Set.Ioi (0:ℝ) from Set.mem_Ioi.mpr (mul_pos hr hs)) ht hu hsum
  simp only [smul_eq_mul] at hJ
  have hMX : mixedClass X O ≠ 0 := by unfold mixedClass; positivity
  have hMx : mixedClass x o ≠ 0 := by unfold mixedClass; positivity
  rw [hmix, Real.log_mul hr.ne' hr.ne', Real.log_mul hr.ne' hs.ne', Real.log_div hMX hMx] at hJ
  have h1 : 2*((x+o)/(x+2*o)) = 2*t+u := by
    unfold t u
    field_simp [hd]

  have h2 : 2*(o/(x+2*o)) = u := by unfold u; ring
  rw [h1,h2]
  change (2*t+u)*Real.log r + u*Real.log s ≤ _
  nlinarith only [hJ]

private theorem log_gain {x q : ℝ} (hx : 0 < x) (hq : 0 < q) :
    q-x ≤ q*Real.log (q/x) := by
  have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hx hq)) hq.le
  rw [Real.log_div hx.ne' hq.ne'] at h
  rw [Real.log_div hq.ne' hx.ne']
  have he : q*(x/q-1)=x-q := by field_simp [hq.ne']
  rw [he] at h
  linarith

theorem geneCountStep_logLikelihood_mono (n : Counts) (p : Frequencies)
    (hp : IsSimplex p) (hp' : IsPositive p) (hn : 0 < n.total)
    (hq' : IsPositive (geneCountStep n p)) :
    logLikelihood n p ≤ logLikelihood n (geneCountStep n p) := by
  let q := geneCountStep n p
  have hq := geneCountStep_simplex n p hp' hn
  obtain ⟨ha,hb,ho⟩ := hp'
  obtain ⟨hA,hB,hO⟩ := hq'
  let r := Real.log (q.a/p.a)
  let s := Real.log (q.b/p.b)
  let t := Real.log (q.o/p.o)
  have h₁ := mul_le_mul_of_nonneg_left (mixed_gain ha ho hA hO) (show 0 ≤ (n.a : ℝ) by positivity)
  have h₂ := mul_le_mul_of_nonneg_left (mixed_gain hb ho hB hO) (show 0 ≤ (n.b : ℝ) by positivity)
  have h₃ : Real.log (2*q.a*q.b)-Real.log (2*p.a*p.b) = r+s := by
    unfold r s
    rw [Real.log_mul (by positivity) hB.ne', Real.log_mul (by positivity) hb.ne',
      Real.log_mul (by norm_num) hA.ne', Real.log_mul (by norm_num) ha.ne',
      Real.log_div hA.ne' ha.ne', Real.log_div hB.ne' hb.ne']
    ring
  have h₄ : Real.log (q.o^2)-Real.log (p.o^2) = 2*t := by
    unfold t
    rw [Real.log_pow, Real.log_pow, Real.log_div hO.ne' ho.ne']
    ring
  have haC : n.total*q.a = (expectedHalfCounts n p).a := by
    dsimp [q, geneCountStep]
    field_simp [hn.ne']
  have hbC : n.total*q.b = (expectedHalfCounts n p).b := by
    dsimp [q, geneCountStep]
    field_simp [hn.ne']
  have hoC : n.total*q.o = (expectedHalfCounts n p).o := by
    dsimp [q, geneCountStep]
    field_simp [hn.ne']
  have here : 2*n.total*(q.a*r+q.b*s+q.o*t) ≤
      logLikelihood n q-logLikelihood n p := by
    change 2*n.total*(q.a*r+q.b*s+q.o*t) ≤
      (n.a : ℝ)*Real.log (mixedClass q.a q.o)+(n.b : ℝ)*Real.log (mixedClass q.b q.o)+
        n.ab*Real.log (2*q.a*q.b)+n.o*Real.log (q.o^2)-
      ((n.a : ℝ)*Real.log (mixedClass p.a p.o)+(n.b : ℝ)*Real.log (mixedClass p.b p.o)+
        n.ab*Real.log (2*p.a*p.b)+n.o*Real.log (p.o^2))
    have hf : 2*n.total*(q.a*r+q.b*s+q.o*t) =
        2*((expectedHalfCounts n p).a*r+(expectedHalfCounts n p).b*s+
          (expectedHalfCounts n p).o*t) := by
      rw [← haC, ← hbC, ← hoC]
      ring
    rw [hf]
    dsimp [expectedHalfCounts]
    change (n.a : ℝ)*(2*((p.a+p.o)/(p.a+2*p.o))*r+2*(p.o/(p.a+2*p.o))*t) ≤
      (n.a : ℝ)*(Real.log (mixedClass q.a q.o)-Real.log (mixedClass p.a p.o)) at h₁
    change (n.b : ℝ)*(2*((p.b+p.o)/(p.b+2*p.o))*s+2*(p.o/(p.b+2*p.o))*t) ≤
      (n.b : ℝ)*(Real.log (mixedClass q.b q.o)-Real.log (mixedClass p.b p.o)) at h₂
    calc
      _ = (n.a : ℝ)*(2*((p.a+p.o)/(p.a+2*p.o))*r+2*(p.o/(p.a+2*p.o))*t) +
          (n.b : ℝ)*(2*((p.b+p.o)/(p.b+2*p.o))*s+2*(p.o/(p.b+2*p.o))*t) +
          (n.ab : ℝ)*(r+s) + (n.o : ℝ)*(2*t) := by ring
      _ ≤ (n.a : ℝ)*(Real.log (mixedClass q.a q.o)-Real.log (mixedClass p.a p.o)) +
          (n.b : ℝ)*(Real.log (mixedClass q.b q.o)-Real.log (mixedClass p.b p.o)) +
          (n.ab : ℝ)*(r+s) + (n.o : ℝ)*(2*t) := by
            exact add_le_add (add_le_add (add_le_add h₁ h₂) le_rfl) le_rfl
      _ = _ := by rw [← h₃, ← h₄]; ring
  have hgain : 0 ≤ q.a*r+q.b*s+q.o*t := by
    have e₁ := log_gain ha hA
    have e₂ := log_gain hb hB
    have e₃ := log_gain ho hO
    change q.a-p.a ≤ q.a*r at e₁
    change q.b-p.b ≤ q.b*s at e₂
    change q.o-p.o ≤ q.o*t at e₃
    linarith only [e₁,e₂,e₃,hp.2.2.2,hq.2.2.2]
  linarith only [here, mul_nonneg (show 0 ≤ 2*n.total by positivity) hgain]

theorem geneCountStep_positive_iff (n : Counts) (p : Frequencies) (hp : IsPositive p)
    (hn : 0 < n.total) :
    IsPositive (geneCountStep n p) ↔
      (0 < n.a ∨ 0 < n.ab) ∧ (0 < n.b ∨ 0 < n.ab) ∧
        (0 < n.o ∨ 0 < n.a ∨ 0 < n.b) := by
  rcases hp with ⟨ha,hb,ho⟩
  unfold IsPositive geneCountStep expectedHalfCounts
  dsimp only
  simp only [div_pos_iff_of_pos_right hn]
  have hda : 0 < p.a+2*p.o := by positivity
  have hdb : 0 < p.b+2*p.o := by positivity
  have ha0 : 0 < p.a+p.o := by positivity
  have hb0 : 0 < p.b+p.o := by positivity
  constructor
  · rintro ⟨hA,hB,hO⟩
    exact ⟨by
      by_contra! h
      simp [show n.a=0 by omega, show n.ab=0 by omega] at hA,
      by
        by_contra! h
        simp [show n.b=0 by omega, show n.ab=0 by omega] at hB,
      by
        by_contra! h
        simp [show n.o=0 by omega, show n.a=0 by omega, show n.b=0 by omega] at hO⟩
  · rintro ⟨hA,hB,hO⟩
    refine ⟨?_, ?_, ?_⟩
    · rcases hA with h | h
      · exact add_pos_of_pos_of_nonneg (div_pos (mul_pos (by exact_mod_cast h) ha0) hda)
          (by positivity)
      · exact add_pos_of_nonneg_of_pos (by positivity) (div_pos (by exact_mod_cast h) (by norm_num))
    · rcases hB with h | h
      · exact add_pos_of_pos_of_nonneg (div_pos (mul_pos (by exact_mod_cast h) hb0) hdb)
          (by positivity)
      · exact add_pos_of_nonneg_of_pos (by positivity) (div_pos (by exact_mod_cast h) (by norm_num))
    · rcases hO with h | h | h
      · exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (by exact_mod_cast h)
          (by positivity)) (by positivity)
      · exact add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos (by positivity)
          (div_pos (mul_pos (by exact_mod_cast h) ho) hda)) (by positivity)
      · exact add_pos_of_nonneg_of_pos (by positivity) (div_pos (mul_pos (by exact_mod_cast h) ho) hdb)

end Rhone.Statistics.AboGeneCounting
