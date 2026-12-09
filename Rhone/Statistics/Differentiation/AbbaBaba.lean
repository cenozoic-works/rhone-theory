/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Statistics.EValues.CompositeNullBetting
public import Rhone.Statistics.EValues.BallEnclosure

/-! # ABBA-BABA introgression statistics, biases, and composite-null betting e-processes -/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal MeasureTheory Topology

namespace Rhone.Statistics.Differentiation.AbbaBaba

open Rhone.Statistics.DependenceBudget
open Rhone.Statistics.DependentPairedTest
open Rhone.Statistics.EValues

section SitePatternsAndMSC

inductive SitePattern
  | BBAA
  | ABBA
  | BABA
  | Other
  deriving DecidableEq, Repr

instance : Fintype SitePattern where
  elems := {.BBAA, .ABBA, .BABA, .Other}
  complete x := by cases x <;> simp

instance : MeasurableSpace SitePattern := ⊤

instance : DiscreteMeasurableSpace SitePattern := ⟨fun _ => trivial⟩

lemma sum_sitePattern (f : SitePattern → ℝ) :
    (∑ x : SitePattern, f x) = f .BBAA + f .ABBA + f .BABA + f .Other := by
  change Finset.sum ({.BBAA, .ABBA, .BABA, .Other} : Finset SitePattern) f =
    f .BBAA + f .ABBA + f .BABA + f .Other
  simp [add_assoc]

inductive RootedTree3
  | T12
  | T23
  | T13
  deriving DecidableEq, Repr

instance : Fintype RootedTree3 where
  elems := {.T12, .T23, .T13}
  complete x := by cases x <;> simp

lemma sum_rootedTree3 (f : RootedTree3 → ℝ) :
    (∑ t : RootedTree3, f t) = f .T12 + f .T23 + f .T13 := by
  change Finset.sum ({.T12, .T23, .T13} : Finset RootedTree3) f =
    f .T12 + f .T23 + f .T13
  simp [add_assoc]

lemma card_rootedTree3 : Fintype.card RootedTree3 = 3 := by
  change ({.T12, .T23, .T13} : Finset RootedTree3).card = 3
  simp

def swapP1P2 : Equiv.Perm RootedTree3 where
  toFun
    | .T12 => .T12
    | .T23 => .T13
    | .T13 => .T23
  invFun
    | .T12 => .T12
    | .T23 => .T13
    | .T13 => .T23
  left_inv t := by cases t <;> rfl
  right_inv t := by cases t <;> rfl

theorem exchangeable_three_lineage_coal_uniform (q : Law RootedTree3)
    (hinv : ∀ σ : Equiv.Perm RootedTree3, ∀ t, q.mass (σ t) = q.mass t) :
    ∀ t : RootedTree3, q.mass t = 1 / 3 := by
  have h23 : q.mass .T23 = q.mass .T12 := by
    simpa [Equiv.swap_apply_left] using hinv (Equiv.swap .T12 .T23) .T12
  have h13 : q.mass .T13 = q.mass .T12 := by
    simpa [Equiv.swap_apply_left] using hinv (Equiv.swap .T12 .T13) .T12
  have htot : q.mass .T12 + q.mass .T23 + q.mass .T13 = 1 := by
    rw [← sum_rootedTree3]
    exact q.total
  have h12 : q.mass .T12 = 1 / 3 := by linarith
  intro t
  cases t
  · exact h12
  · rw [h23, h12]
  · rw [h13, h12]

noncomputable def ancestralUniformLaw : Law RootedTree3 where
  mass _ := 1 / (Fintype.card RootedTree3 : ℝ)
  nonneg _ := by positivity
  total := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div, div_self]
    exact Nat.cast_ne_zero.mpr (by rw [card_rootedTree3]; norm_num)

theorem ancestralUniformLaw_swap_invariant (t : RootedTree3) :
    ancestralUniformLaw.mass (swapP1P2 t) = ancestralUniformLaw.mass t :=
  rfl

theorem ancestralUniformLaw_mass (t : RootedTree3) :
    ancestralUniformLaw.mass t = 1 / 3 :=
  exchangeable_three_lineage_coal_uniform ancestralUniformLaw (fun _ _ => rfl) t

noncomputable def mscTreeProb (τ : ℝ) (t : RootedTree3) : ℝ :=
  (1 - Real.exp (-τ)) * (if t = .T12 then 1 else 0) +
    Real.exp (-τ) * ancestralUniformLaw.mass t

theorem mscTreeProb_swap_discordant (τ : ℝ) :
    mscTreeProb τ (swapP1P2 .T23) = mscTreeProb τ .T23 := by
  unfold mscTreeProb
  have hne1 : swapP1P2 .T23 ≠ .T12 := by decide
  have hne2 : (RootedTree3.T23 : RootedTree3) ≠ .T12 := by decide
  rw [ite_eq_right hne1, ite_eq_right hne2, ancestralUniformLaw_swap_invariant .T23]

noncomputable def pBBAA_msc (τ : ℝ) : ℝ :=
  mscTreeProb τ .T12

noncomputable def pABBA_msc (τ : ℝ) : ℝ :=
  mscTreeProb τ .T23

noncomputable def pBABA_msc (τ : ℝ) : ℝ :=
  mscTreeProb τ .T13

theorem pBBAA_msc_eq (τ : ℝ) :
    pBBAA_msc τ = 1 - (2 / 3) * Real.exp (-τ) := by
  unfold pBBAA_msc mscTreeProb
  rw [ite_eq_left rfl, ancestralUniformLaw_mass .T12]
  ring

theorem pABBA_msc_eq (τ : ℝ) :
    pABBA_msc τ = (1 / 3) * Real.exp (-τ) := by
  unfold pABBA_msc mscTreeProb
  rw [ite_eq_right (by decide), ancestralUniformLaw_mass .T23]
  ring

theorem pBABA_msc_eq (τ : ℝ) :
    pBABA_msc τ = (1 / 3) * Real.exp (-τ) := by
  unfold pBABA_msc mscTreeProb
  rw [ite_eq_right (by decide), ancestralUniformLaw_mass .T13]
  ring

theorem pABBA_msc_eq_pBABA_msc (τ : ℝ) : pABBA_msc τ = pBABA_msc τ :=
  (mscTreeProb_swap_discordant τ).symm

theorem msc_probs_sum_one (τ : ℝ) :
    pBBAA_msc τ + pABBA_msc τ + pBABA_msc τ = 1 := by
  rw [pBBAA_msc_eq, pABBA_msc_eq, pBABA_msc_eq]
  ring

theorem msc_probs_nonneg {τ : ℝ} (hτ : 0 ≤ τ) :
    0 ≤ pBBAA_msc τ ∧ 0 ≤ pABBA_msc τ ∧ 0 ≤ pBABA_msc τ := by
  have hexp_pos : 0 < Real.exp (-τ) := Real.exp_pos (-τ)
  have hexp_le : Real.exp (-τ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  rw [pBBAA_msc_eq, pABBA_msc_eq, pBABA_msc_eq]
  refine ⟨by linarith, by linarith, by linarith⟩

theorem pBBAA_msc_gt_pABBA_msc {τ : ℝ} (hτ : 0 < τ) :
    pABBA_msc τ < pBBAA_msc τ := by
  have hexp_lt : Real.exp (-τ) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  rw [pBBAA_msc_eq, pABBA_msc_eq]
  linarith

noncomputable def pattersonD (pABBA pBABA : ℝ) : ℝ :=
  (pABBA - pBABA) / (pABBA + pBABA)

theorem pattersonD_eq_zero_under_ILS (τ : ℝ) :
    pattersonD (pABBA_msc τ) (pBABA_msc τ) = 0 := by
  unfold pattersonD
  rw [pABBA_msc_eq_pBABA_msc, sub_self, zero_div]

theorem pattersonD_mem_Icc {pABBA pBABA : ℝ}
    (hA : 0 ≤ pABBA) (hB : 0 ≤ pBABA) (hsum : 0 < pABBA + pBABA) :
    pattersonD pABBA pBABA ∈ Set.Icc (-1) 1 := by
  unfold pattersonD
  constructor
  · rw [le_div_iff₀ hsum]
    linarith
  · rw [div_le_iff₀ hsum]
    linarith

noncomputable def L_BBAA (τ : ℝ) : ℝ :=
  τ + Real.exp (-τ) * ancestralUniformLaw.mass .T12

theorem L_BBAA_eq (τ : ℝ) :
    L_BBAA τ = τ + (1 / 3) * Real.exp (-τ) := by
  unfold L_BBAA
  rw [ancestralUniformLaw_mass .T12]
  ring

noncomputable def L_ABBA (τ : ℝ) : ℝ :=
  Real.exp (-τ) * ancestralUniformLaw.mass .T23

theorem L_ABBA_eq (τ : ℝ) :
    L_ABBA τ = (1 / 3) * Real.exp (-τ) := by
  unfold L_ABBA
  rw [ancestralUniformLaw_mass .T23]
  ring

noncomputable def L_BABA (τ : ℝ) : ℝ :=
  Real.exp (-τ) * ancestralUniformLaw.mass .T13

theorem L_BABA_eq (τ : ℝ) :
    L_BABA τ = (1 / 3) * Real.exp (-τ) := by
  unfold L_BABA
  rw [ancestralUniformLaw_mass .T13]
  ring

noncomputable def L_total_infSites (τ : ℝ) : ℝ :=
  L_BBAA τ + L_ABBA τ + L_BABA τ

theorem L_total_infSites_eq (τ : ℝ) :
    L_total_infSites τ = τ + Real.exp (-τ) := by
  unfold L_total_infSites
  rw [L_BBAA_eq, L_ABBA_eq, L_BABA_eq]
  ring

theorem L_total_infSites_pos {τ : ℝ} (hτ : 0 ≤ τ) :
    0 < L_total_infSites τ := by
  rw [L_total_infSites_eq]
  linarith [Real.exp_pos (-τ)]

noncomputable def pBBAA_infSites (τ : ℝ) : ℝ :=
  L_BBAA τ / L_total_infSites τ

noncomputable def pABBA_infSites (τ : ℝ) : ℝ :=
  L_ABBA τ / L_total_infSites τ

noncomputable def pBABA_infSites (τ : ℝ) : ℝ :=
  L_BABA τ / L_total_infSites τ

theorem infSites_probs_nonneg {τ : ℝ} (hτ : 0 ≤ τ) :
    0 ≤ pBBAA_infSites τ ∧ 0 ≤ pABBA_infSites τ ∧ 0 ≤ pBABA_infSites τ := by
  have htot : 0 < L_total_infSites τ := L_total_infSites_pos hτ
  have hexp : 0 < Real.exp (-τ) := Real.exp_pos (-τ)
  unfold pBBAA_infSites pABBA_infSites pBABA_infSites
  rw [L_BBAA_eq, L_ABBA_eq, L_BABA_eq]
  exact ⟨div_nonneg (by linarith) htot.le,
    div_nonneg (by linarith) htot.le,
    div_nonneg (by linarith) htot.le⟩

theorem infSites_probs_sum_one {τ : ℝ} (hτ : 0 ≤ τ) :
    pBBAA_infSites τ + pABBA_infSites τ + pBABA_infSites τ = 1 := by
  have htot : L_total_infSites τ ≠ 0 := (L_total_infSites_pos hτ).ne'
  unfold pBBAA_infSites pABBA_infSites pBABA_infSites
  rw [← add_div, ← add_div]
  exact div_self htot

theorem pABBA_infSites_eq_pBABA_infSites (τ : ℝ) :
    pABBA_infSites τ = pBABA_infSites τ := by
  unfold pABBA_infSites pBABA_infSites L_ABBA L_BABA
  have hswap : ancestralUniformLaw.mass .T13 = ancestralUniformLaw.mass .T23 :=
    ancestralUniformLaw_swap_invariant .T23
  rw [hswap]

theorem pattersonD_eq_zero_infSites (τ : ℝ) :
    pattersonD (pABBA_infSites τ) (pBABA_infSites τ) = 0 := by
  unfold pattersonD
  rw [pABBA_infSites_eq_pBABA_infSites, sub_self, zero_div]

theorem pBBAA_infSites_gt_pABBA_infSites {τ : ℝ} (hτ : 0 < τ) :
    pABBA_infSites τ < pBBAA_infSites τ := by
  unfold pABBA_infSites pBBAA_infSites
  apply div_lt_div_of_pos_right _ (L_total_infSites_pos hτ.le)
  rw [L_ABBA_eq, L_BBAA_eq]
  linarith

theorem pABBA_infSites_lt_pABBA_msc {τ : ℝ} (hτ : 0 < τ) :
    pABBA_infSites τ < pABBA_msc τ := by
  unfold pABBA_infSites
  rw [L_ABBA_eq, L_total_infSites_eq, pABBA_msc_eq]
  have h1lt : 1 < τ + Real.exp (-τ) := by
    linarith [Real.add_one_lt_exp (neg_ne_zero.mpr hτ.ne')]
  have htot_pos : 0 < τ + Real.exp (-τ) := by linarith
  have hnum_pos : 0 < (1 / 3 : ℝ) * Real.exp (-τ) := by positivity
  rw [div_lt_iff₀ htot_pos]
  simpa using mul_lt_mul_of_pos_left h1lt hnum_pos

end SitePatternsAndMSC

section IntrogressionAndDInflation

noncomputable def pABBA_introg (f τ τI : ℝ) : ℝ :=
  (1 - f) * pABBA_msc τ + f * pBBAA_msc τI

noncomputable def pBABA_introg (f τ τI : ℝ) : ℝ :=
  (1 - f) * pBABA_msc τ + f * pABBA_msc τI

noncomputable def pBBAA_introg (f τ τI : ℝ) : ℝ :=
  (1 - f) * pBBAA_msc τ + f * pBABA_msc τI

theorem introg_probs_sum_one (f τ τI : ℝ) :
    pBBAA_introg f τ τI + pABBA_introg f τ τI + pBABA_introg f τ τI = 1 := by
  unfold pBBAA_introg pABBA_introg pBABA_introg
  simp only [pBBAA_msc_eq, pABBA_msc_eq, pBABA_msc_eq]
  ring

theorem introg_probs_nonneg {f τ τI : ℝ}
    (hf0 : 0 ≤ f) (hf1 : f ≤ 1) (hτ : 0 ≤ τ) (hτI : 0 ≤ τI) :
    0 ≤ pBBAA_introg f τ τI ∧ 0 ≤ pABBA_introg f τ τI ∧ 0 ≤ pBABA_introg f τ τI := by
  have hm := msc_probs_nonneg hτ
  have hmI := msc_probs_nonneg hτI
  have h1f : 0 ≤ 1 - f := sub_nonneg.mpr hf1
  unfold pBBAA_introg pABBA_introg pBABA_introg
  refine ⟨add_nonneg (mul_nonneg h1f hm.1) (mul_nonneg hf0 hmI.2.2),
    add_nonneg (mul_nonneg h1f hm.2.1) (mul_nonneg hf0 hmI.1),
    add_nonneg (mul_nonneg h1f hm.2.2) (mul_nonneg hf0 hmI.2.1)⟩

theorem pABBA_sub_pBABA_introg (f τ τI : ℝ) :
    pABBA_introg f τ τI - pBABA_introg f τ τI = f * (1 - Real.exp (-τI)) := by
  unfold pABBA_introg pBABA_introg
  simp only [pBBAA_msc_eq, pABBA_msc_eq, pBABA_msc_eq]
  ring

theorem pABBA_add_pBABA_introg (f τ τI : ℝ) :
    pABBA_introg f τ τI + pBABA_introg f τ τI =
      (1 - f) * (2 / 3) * Real.exp (-τ) + f * (1 - (1 / 3) * Real.exp (-τI)) := by
  unfold pABBA_introg pBABA_introg
  simp only [pBBAA_msc_eq, pABBA_msc_eq, pBABA_msc_eq]
  ring

theorem pattersonD_pos_of_introgression {f τ τI : ℝ}
    (hf0 : 0 < f) (hf1 : f ≤ 1) (_hτ : 0 ≤ τ) (hτI : 0 < τI) :
    0 < pattersonD (pABBA_introg f τ τI) (pBABA_introg f τ τI) := by
  unfold pattersonD
  rw [pABBA_sub_pBABA_introg, pABBA_add_pBABA_introg]
  have hexpI : Real.exp (-τI) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hexp_pos : 0 < Real.exp (-τ) := Real.exp_pos (-τ)
  have hnum : 0 < f * (1 - Real.exp (-τI)) := mul_pos hf0 (by linarith)
  have hterm1 : 0 ≤ (1 - f) * (2 / 3) * Real.exp (-τ) := by
    have h1f : 0 ≤ 1 - f := sub_nonneg.mpr hf1
    positivity
  have hterm2 : 0 < f * (1 - (1 / 3) * Real.exp (-τI)) := mul_pos hf0 (by linarith)
  exact div_pos hnum (by linarith)

noncomputable def pattersonD_of_split (f T τ12 τI : ℝ) : ℝ :=
  pattersonD (pABBA_introg f (T - τ12) τI) (pBABA_introg f (T - τ12) τI)

theorem pattersonD_strictMono_in_internalBranch {f τI : ℝ}
    (hf0 : 0 < f) (hf1 : f < 1) (hτI : 0 < τI) :
    StrictMono (fun τ => pattersonD (pABBA_introg f τ τI) (pBABA_introg f τ τI)) := by
  intro τ₁ τ₂ hlt
  dsimp only
  unfold pattersonD
  rw [pABBA_sub_pBABA_introg, pABBA_add_pBABA_introg,
    pABBA_sub_pBABA_introg, pABBA_add_pBABA_introg]
  have hexpI : Real.exp (-τI) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hnum : 0 < f * (1 - Real.exp (-τI)) := mul_pos hf0 (by linarith)
  have hexp_lt : Real.exp (-τ₂) < Real.exp (-τ₁) := Real.exp_lt_exp.mpr (by linarith)
  have h1f_pos : 0 < (1 - f) * (2 / 3) := by linarith
  have hden_lt :
      (1 - f) * (2 / 3) * Real.exp (-τ₂) + f * (1 - (1 / 3) * Real.exp (-τI)) <
      (1 - f) * (2 / 3) * Real.exp (-τ₁) + f * (1 - (1 / 3) * Real.exp (-τI)) := by
    have hmul : (1 - f) * (2 / 3) * Real.exp (-τ₂) < (1 - f) * (2 / 3) * Real.exp (-τ₁) :=
      mul_lt_mul_of_pos_left hexp_lt h1f_pos
    linarith
  have hden2_pos :
      0 < (1 - f) * (2 / 3) * Real.exp (-τ₂) + f * (1 - (1 / 3) * Real.exp (-τI)) := by
    have h1 : 0 < (1 - f) * (2 / 3) * Real.exp (-τ₂) := mul_pos h1f_pos (Real.exp_pos (-τ₂))
    have h2 : 0 < f * (1 - (1 / 3) * Real.exp (-τI)) := mul_pos hf0 (by linarith)
    linarith
  exact div_lt_div_of_pos_left hnum hden2_pos hden_lt

theorem pattersonD_strictAnti_in_tau {f T τI : ℝ}
    (hf0 : 0 < f) (hf1 : f < 1) (hτI : 0 < τI) :
    StrictAnti (fun τ12 => pattersonD_of_split f T τ12 τI) := by
  intro a b hab
  unfold pattersonD_of_split
  exact pattersonD_strictMono_in_internalBranch hf0 hf1 hτI (by linarith : T - b < T - a)

theorem pattersonD_tendsto_one_of_low_Ne {f : ℝ} (hf0 : 0 < f) (_hf1 : f ≤ 1) :
    Tendsto (fun τ => pattersonD (pABBA_introg f τ τ) (pBABA_introg f τ τ)) atTop (𝓝 1) := by
  have hrew :
      (fun τ => pattersonD (pABBA_introg f τ τ) (pBABA_introg f τ τ)) =
      (fun τ => (f * (1 - Real.exp (-τ))) /
        ((1 - f) * (2 / 3) * Real.exp (-τ) + f * (1 - (1 / 3) * Real.exp (-τ)))) := by
    funext τ
    unfold pattersonD
    rw [pABBA_sub_pBABA_introg, pABBA_add_pBABA_introg]
  rw [hrew]
  have hexp0 : Tendsto (fun τ : ℝ => Real.exp (-τ)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have hnum : Tendsto (fun τ : ℝ => f * (1 - Real.exp (-τ))) atTop (𝓝 f) := by
    have h1 : Tendsto (fun τ : ℝ => f * (1 - Real.exp (-τ))) atTop (𝓝 (f * (1 - 0))) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.sub hexp0)
    simpa using h1
  have hden :
      Tendsto (fun τ : ℝ =>
        (1 - f) * (2 / 3) * Real.exp (-τ) + f * (1 - (1 / 3) * Real.exp (-τ)))
        atTop (𝓝 f) := by
    have h1 :
        Tendsto (fun τ : ℝ =>
          (1 - f) * (2 / 3) * Real.exp (-τ) + f * (1 - (1 / 3) * Real.exp (-τ)))
          atTop (𝓝 ((1 - f) * (2 / 3) * 0 + f * (1 - (1 / 3) * 0))) :=
      (tendsto_const_nhds.mul hexp0).add
        (tendsto_const_nhds.mul (tendsto_const_nhds.sub (tendsto_const_nhds.mul hexp0)))
    simpa using h1
  have hdiv :
      Tendsto (fun τ : ℝ => (f * (1 - Real.exp (-τ))) /
        ((1 - f) * (2 / 3) * Real.exp (-τ) + f * (1 - (1 / 3) * Real.exp (-τ))))
        atTop (𝓝 (f / f)) :=
    hnum.div hden hf0.ne'
  rwa [div_self hf0.ne'] at hdiv

end IntrogressionAndDInflation

section FdAndFdM

def abbaFreq (p1 p2 p3 : ℝ) : ℝ :=
  (1 - p1) * p2 * p3

def babaFreq (p1 p2 p3 : ℝ) : ℝ :=
  p1 * (1 - p2) * p3

theorem abbaFreq_sub_babaFreq (p1 p2 p3 : ℝ) :
    abbaFreq p1 p2 p3 - babaFreq p1 p2 p3 = (p2 - p1) * p3 := by
  unfold abbaFreq babaFreq
  ring

noncomputable def fdStat (p1 p2 p3 : ℝ) : ℝ :=
  (abbaFreq p1 p2 p3 - babaFreq p1 p2 p3) /
    (abbaFreq p1 (max p2 p3) (max p2 p3) - babaFreq p1 (max p2 p3) (max p2 p3))

noncomputable def fdMStat (p1 p2 p3 : ℝ) : ℝ :=
  if p1 ≤ p2 then fdStat p1 p2 p3
  else
    (abbaFreq p1 p2 p3 - babaFreq p1 p2 p3) /
      (babaFreq (max p1 p3) p2 (max p1 p3) - abbaFreq (max p1 p3) p2 (max p1 p3))

theorem fd_mem_Icc_zero_one {p1 p2 p3 : ℝ}
    (_hp1 : p1 ∈ Set.Icc (0 : ℝ) 1) (_hp2 : p2 ∈ Set.Icc (0 : ℝ) 1)
    (hp3 : p3 ∈ Set.Icc (0 : ℝ) 1) (h12 : p1 ≤ p2) :
    fdStat p1 p2 p3 ∈ Set.Icc 0 1 := by
  unfold fdStat
  rw [abbaFreq_sub_babaFreq, abbaFreq_sub_babaFreq]
  set m := max p2 p3
  have hp2_le : p2 ≤ m := le_max_left p2 p3
  have hp3_le : p3 ≤ m := le_max_right p2 p3
  have hnum_nonneg : 0 ≤ (p2 - p1) * p3 := mul_nonneg (by linarith) hp3.1
  have hden_nonneg : 0 ≤ (m - p1) * m := mul_nonneg (by linarith) (hp3.1.trans hp3_le)
  have hnum_le_den : (p2 - p1) * p3 ≤ (m - p1) * m :=
    mul_le_mul (by linarith) hp3_le hp3.1 (by linarith)
  constructor
  · exact div_nonneg hnum_nonneg hden_nonneg
  · rcases eq_or_lt_of_le hden_nonneg with hden0 | hden_pos
    · rw [← hden0, div_zero]
      norm_num
    · exact (div_le_one hden_pos).mpr hnum_le_den

theorem fdM_antisymm (p1 p2 p3 : ℝ) :
    fdMStat p2 p1 p3 = -fdMStat p1 p2 p3 := by
  unfold fdMStat fdStat
  rcases lt_trichotomy p1 p2 with hlt | rfl | hgt
  · have h12 : p1 ≤ p2 := hlt.le
    have h21 : ¬ p2 ≤ p1 := not_le.mpr hlt
    simp only [h12, h21, ↓reduceIte]
    rw [abbaFreq_sub_babaFreq, abbaFreq_sub_babaFreq, abbaFreq_sub_babaFreq]
    have hnum : (p1 - p2) * p3 = -((p2 - p1) * p3) := by ring
    have hden :
        babaFreq (max p2 p3) p1 (max p2 p3) - abbaFreq (max p2 p3) p1 (max p2 p3) =
        (max p2 p3 - p1) * max p2 p3 := by
      unfold abbaFreq babaFreq
      ring
    rw [hnum, hden, neg_div]
  · simp only [le_refl, ↓reduceIte, abbaFreq_sub_babaFreq, sub_self, zero_mul, zero_div, neg_zero]
  · have h21 : p2 ≤ p1 := hgt.le
    have h12 : ¬ p1 ≤ p2 := not_le.mpr hgt
    simp only [h12, h21, ↓reduceIte]
    rw [abbaFreq_sub_babaFreq, abbaFreq_sub_babaFreq, abbaFreq_sub_babaFreq]
    have hnum : (p2 - p1) * p3 = -((p1 - p2) * p3) := by ring
    have hden :
        babaFreq (max p1 p3) p2 (max p1 p3) - abbaFreq (max p1 p3) p2 (max p1 p3) =
        (max p1 p3 - p2) * max p1 p3 := by
      unfold abbaFreq babaFreq
      ring
    rw [hden, hnum, neg_div, neg_neg]

theorem fdM_mem_Icc_neg_one_one {p1 p2 p3 : ℝ}
    (hp1 : p1 ∈ Set.Icc (0 : ℝ) 1) (hp2 : p2 ∈ Set.Icc (0 : ℝ) 1)
    (hp3 : p3 ∈ Set.Icc (0 : ℝ) 1) :
    fdMStat p1 p2 p3 ∈ Set.Icc (-1) 1 := by
  by_cases h12 : p1 ≤ p2
  · have hfd := fd_mem_Icc_zero_one hp1 hp2 hp3 h12
    have heq : fdMStat p1 p2 p3 = fdStat p1 p2 p3 := by simp [fdMStat, h12]
    rw [heq]
    exact ⟨by linarith [hfd.1], hfd.2⟩
  · have h21 : p2 ≤ p1 := le_of_not_ge h12
    have hfd := fd_mem_Icc_zero_one hp2 hp1 hp3 h21
    have hswap : fdMStat p1 p2 p3 = -fdMStat p2 p1 p3 := by
      rw [fdM_antisymm]
    have heq : fdMStat p2 p1 p3 = fdStat p2 p1 p3 := by simp [fdMStat, h21]
    rw [hswap, heq]
    exact ⟨by linarith [hfd.2], by linarith [hfd.1]⟩

theorem fd_exact_recovery_under_admixture {p1 p3 f : ℝ}
    (hp1 : 0 ≤ p1) (hp13 : p1 < p3) (_hp3 : p3 ≤ 1) (_hf0 : 0 ≤ f) (hf1 : f ≤ 1) :
    fdStat p1 ((1 - f) * p1 + f * p3) p3 = f := by
  unfold fdStat
  rw [abbaFreq_sub_babaFreq, abbaFreq_sub_babaFreq]
  have hp2_le : (1 - f) * p1 + f * p3 ≤ p3 := by nlinarith
  rw [max_eq_right hp2_le]
  have hden_pos : 0 < (p3 - p1) * p3 := mul_pos (by linarith) (by linarith)
  have hnum : ((1 - f) * p1 + f * p3 - p1) * p3 = f * ((p3 - p1) * p3) := by ring
  rw [hnum, mul_div_cancel_right₀ _ hden_pos.ne']

theorem fd_less_biased_than_D {f : ℝ} (hf0 : 0 < f) (hf1 : f < 1) :
    fdStat 0 f 1 = f ∧
    pattersonD (abbaFreq 0 f 1) (babaFreq 0 f 1) = 1 ∧
    fdStat 0 f 1 < pattersonD (abbaFreq 0 f 1) (babaFreq 0 f 1) ∧
    |fdStat 0 f 1 - f| < |pattersonD (abbaFreq 0 f 1) (babaFreq 0 f 1) - f| := by
  have hfd : fdStat 0 f 1 = f := by
    simpa using fd_exact_recovery_under_admixture (p1 := 0) (p3 := 1) (f := f)
      le_rfl zero_lt_one le_rfl hf0.le hf1.le
  have hD : pattersonD (abbaFreq 0 f 1) (babaFreq 0 f 1) = 1 := by
    unfold pattersonD abbaFreq babaFreq
    have hne : f ≠ 0 := hf0.ne'
    field_simp [hne]
    ring
  refine ⟨hfd, hD, by linarith, ?_⟩
  rw [hfd, hD, sub_self, abs_zero, abs_of_pos (by linarith)]
  linarith

end FdAndFdM

section AncestralStructureCounterexample

noncomputable def pABBA_struct (s : ℝ) : ℝ :=
  s + (1 - s) / 3

noncomputable def pBABA_struct (s : ℝ) : ℝ :=
  (1 - s) / 3

noncomputable def pBBAA_struct (s : ℝ) : ℝ :=
  (1 - s) / 3

theorem struct_probs_sum_one (s : ℝ) :
    pBBAA_struct s + pABBA_struct s + pBABA_struct s = 1 := by
  unfold pBBAA_struct pABBA_struct pBABA_struct
  ring

theorem struct_probs_nonneg {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    0 ≤ pBBAA_struct s ∧ 0 ≤ pABBA_struct s ∧ 0 ≤ pBABA_struct s := by
  unfold pBBAA_struct pABBA_struct pBABA_struct
  refine ⟨by linarith, by linarith, by linarith⟩

theorem pattersonD_struct_eq (s : ℝ) :
    pattersonD (pABBA_struct s) (pBABA_struct s) = 3 * s / (s + 2) := by
  unfold pattersonD pABBA_struct pBABA_struct
  have hnum : s + (1 - s) / 3 - (1 - s) / 3 = s := by ring
  have hden : s + (1 - s) / 3 + (1 - s) / 3 = (s + 2) / 3 := by ring
  rw [hnum, hden]
  by_cases h : s + 2 = 0
  · simp [h]
  · field_simp [h]

theorem ancestral_structure_mimics_introgression_D_pos {s : ℝ} (hs0 : 0 < s) (_hs1 : s ≤ 1) :
    0 < pattersonD (pABBA_struct s) (pBABA_struct s) := by
  rw [pattersonD_struct_eq]
  exact div_pos (by linarith) (by linarith)

end AncestralStructureCounterexample

section AbbaBabaBetting

def abbaScore : SitePattern → ℝ
  | .ABBA => 1
  | .BABA => -1
  | .BBAA => 0
  | .Other => 0

theorem abs_abbaScore_le_one (x : SitePattern) : |abbaScore x| ≤ 1 := by
  cases x <;> simp [abbaScore]

noncomputable def sitePatternLaw (pBBAA pABBA pBABA : ℝ)
    (h0 : 0 ≤ pBBAA ∧ 0 ≤ pABBA ∧ 0 ≤ pBABA)
    (hsum : pBBAA + pABBA + pBABA ≤ 1) : Law SitePattern where
  mass
    | .BBAA => pBBAA
    | .ABBA => pABBA
    | .BABA => pBABA
    | .Other => 1 - (pBBAA + pABBA + pBABA)
  nonneg x := by
    cases x <;> dsimp only
    · exact h0.1
    · exact h0.2.1
    · exact h0.2.2
    · linarith
  total := by
    rw [sum_sitePattern]
    dsimp only
    ring

noncomputable def mscSiteLaw (τ : ℝ) (hτ : 0 ≤ τ) : Law SitePattern :=
  sitePatternLaw (pBBAA_msc τ) (pABBA_msc τ) (pBABA_msc τ)
    (msc_probs_nonneg hτ) (le_of_eq (msc_probs_sum_one τ))

noncomputable def mscSiteLawWithOther (τ qOther : ℝ)
    (hτ : 0 ≤ τ) (hq0 : 0 ≤ qOther) (hq1 : qOther < 1) : Law SitePattern :=
  sitePatternLaw
    ((1 - qOther) * pBBAA_infSites τ)
    ((1 - qOther) * pABBA_infSites τ)
    ((1 - qOther) * pBABA_infSites τ)
    (by
      have h1q : 0 ≤ 1 - qOther := by linarith
      have hp := infSites_probs_nonneg hτ
      exact ⟨mul_nonneg h1q hp.1, mul_nonneg h1q hp.2.1, mul_nonneg h1q hp.2.2⟩)
    (by
      have hsum :
          (1 - qOther) * pBBAA_infSites τ + (1 - qOther) * pABBA_infSites τ +
            (1 - qOther) * pBABA_infSites τ =
          (1 - qOther) * (pBBAA_infSites τ + pABBA_infSites τ + pBABA_infSites τ) := by
        ring
      rw [hsum, infSites_probs_sum_one hτ, mul_one]
      linarith)

theorem mscSiteLawWithOther_mass_other (τ qOther : ℝ)
    (hτ : 0 ≤ τ) (hq0 : 0 ≤ qOther) (hq1 : qOther < 1) :
    (mscSiteLawWithOther τ qOther hτ hq0 hq1).mass .Other = qOther := by
  unfold mscSiteLawWithOther sitePatternLaw
  dsimp only
  have hsum :
      (1 - qOther) * pBBAA_infSites τ + (1 - qOther) * pABBA_infSites τ +
        (1 - qOther) * pBABA_infSites τ =
      (1 - qOther) * (pBBAA_infSites τ + pABBA_infSites τ + pBABA_infSites τ) := by
    ring
  rw [hsum, infSites_probs_sum_one hτ]
  ring

noncomputable def introgSiteLaw (f τ τI : ℝ) (hf0 : 0 ≤ f) (hf1 : f ≤ 1)
    (hτ : 0 ≤ τ) (hτI : 0 ≤ τI) : Law SitePattern :=
  sitePatternLaw (pBBAA_introg f τ τI) (pABBA_introg f τ τI) (pBABA_introg f τ τI)
    (introg_probs_nonneg hf0 hf1 hτ hτI) (le_of_eq (introg_probs_sum_one f τ τI))

theorem rejection_abbaScore_sitePatternLaw (pBBAA pABBA pBABA : ℝ)
    (h0 : 0 ≤ pBBAA ∧ 0 ≤ pABBA ∧ 0 ≤ pBABA)
    (hsum : pBBAA + pABBA + pBABA ≤ 1) :
    rejection (sitePatternLaw pBBAA pABBA pBABA h0 hsum) abbaScore = pABBA - pBABA := by
  unfold rejection
  rw [sum_sitePattern]
  simp [sitePatternLaw, abbaScore]
  ring

theorem rejection_abbaScore_msc_zero (τ : ℝ) (hτ : 0 ≤ τ) :
    rejection (mscSiteLaw τ hτ) abbaScore = 0 := by
  unfold mscSiteLaw
  rw [rejection_abbaScore_sitePatternLaw, pABBA_msc_eq_pBABA_msc, sub_self]

theorem rejection_abbaScore_mscWithOther_zero (τ qOther : ℝ)
    (hτ : 0 ≤ τ) (hq0 : 0 ≤ qOther) (hq1 : qOther < 1) :
    rejection (mscSiteLawWithOther τ qOther hτ hq0 hq1) abbaScore = 0 := by
  unfold mscSiteLawWithOther
  rw [rejection_abbaScore_sitePatternLaw, pABBA_infSites_eq_pBABA_infSites, sub_self]

theorem rejection_abbaScore_introg (f τ τI : ℝ) (hf0 : 0 ≤ f) (hf1 : f ≤ 1)
    (hτ : 0 ≤ τ) (hτI : 0 ≤ τI) :
    rejection (introgSiteLaw f τ τI hf0 hf1 hτ hτI) abbaScore = f * (1 - Real.exp (-τI)) := by
  unfold introgSiteLaw
  rw [rejection_abbaScore_sitePatternLaw, pABBA_sub_pBABA_introg]

noncomputable def abbaBettingProcess (lam : ℝ) : ℕ → (ℕ → SitePattern) → ℝ :=
  bettingProcess abbaScore lam

noncomputable def abbaBettingTestSupermartingale (τ : ℝ) (hτ : 0 ≤ τ)
    {lam : ℝ} (hlam : |lam| ≤ 1) :
    TestSupermartingale (coordFiltration SitePattern) (iidStreamMeasure (mscSiteLaw τ hτ)) :=
  bettingProcess_testSupermartingale (mscSiteLaw τ hτ) abbaScore lam
    (fun x => one_add_mul_nonneg_of_abs_le_one hlam (abs_abbaScore_le_one x))
    (by rw [rejection_abbaScore_msc_zero τ hτ, mul_zero])

noncomputable def abbaBettingFiniteEValue (τ : ℝ) (hτ : 0 ≤ τ)
    {lam : ℝ} (hlam : |lam| ≤ 1) (L : ℕ) :
    FiniteEValue (iid (mscSiteLaw τ hτ) L) :=
  bettingProcess_finiteEValue (mscSiteLaw τ hτ) abbaScore lam L
    (fun x => one_add_mul_nonneg_of_abs_le_one hlam (abs_abbaScore_le_one x))
    (by rw [rejection_abbaScore_msc_zero τ hτ, mul_zero])

theorem abbaBetting_composite_null_valid (τ : ℝ) (hτ : 0 ≤ τ) {lam : ℝ} (hlam : |lam| ≤ 1) :
    let Q := mscSiteLaw τ hτ
    (∀ {α : ℝ}, 0 < α →
      (iidStreamMeasure Q).real
        {ω | ∃ t : ℕ, 1 / α ≤ abbaBettingProcess lam t ω} ≤ α) ∧
    (∀ (σ : (ℕ → SitePattern) → ℕ) {α : ℝ}, 0 < α →
      (iidStreamMeasure Q).real
        {ω | 1 / α ≤ abbaBettingProcess lam (σ ω) ω} ≤ α) ∧
    (∀ L : ℕ, rejection (iid Q L) (bettingFiniteVal abbaScore lam L) = 1) := by
  intro Q
  let M := abbaBettingTestSupermartingale τ hτ hlam
  refine ⟨fun {_α} hα => supermartingale_anytime_ville M hα,
    fun σ {_α} hα => supermartingale_anytime_ville_stopped M σ hα, fun L => ?_⟩
  exact bettingProcess_finite_expect_eq_one Q abbaScore lam L (rejection_abbaScore_msc_zero τ hτ)

noncomputable def abbaBettingTestSupermartingaleWithOther (τ qOther : ℝ)
    (hτ : 0 ≤ τ) (hq0 : 0 ≤ qOther) (hq1 : qOther < 1)
    {lam : ℝ} (hlam : |lam| ≤ 1) :
    TestSupermartingale (coordFiltration SitePattern)
      (iidStreamMeasure (mscSiteLawWithOther τ qOther hτ hq0 hq1)) :=
  bettingProcess_testSupermartingale (mscSiteLawWithOther τ qOther hτ hq0 hq1)
    abbaScore lam
    (fun x => one_add_mul_nonneg_of_abs_le_one hlam (abs_abbaScore_le_one x))
    (by rw [rejection_abbaScore_mscWithOther_zero τ qOther hτ hq0 hq1, mul_zero])

noncomputable def abbaBettingFiniteEValueWithOther (τ qOther : ℝ)
    (hτ : 0 ≤ τ) (hq0 : 0 ≤ qOther) (hq1 : qOther < 1)
    {lam : ℝ} (hlam : |lam| ≤ 1) (L : ℕ) :
    FiniteEValue (iid (mscSiteLawWithOther τ qOther hτ hq0 hq1) L) :=
  bettingProcess_finiteEValue (mscSiteLawWithOther τ qOther hτ hq0 hq1)
    abbaScore lam L
    (fun x => one_add_mul_nonneg_of_abs_le_one hlam (abs_abbaScore_le_one x))
    (by rw [rejection_abbaScore_mscWithOther_zero τ qOther hτ hq0 hq1, mul_zero])

theorem abbaBetting_composite_null_valid_withOther (τ qOther : ℝ)
    (hτ : 0 ≤ τ) (hq0 : 0 ≤ qOther) (hq1 : qOther < 1)
    {lam : ℝ} (hlam : |lam| ≤ 1) :
    let Q := mscSiteLawWithOther τ qOther hτ hq0 hq1
    (∀ {α : ℝ}, 0 < α →
      (iidStreamMeasure Q).real
        {ω | ∃ t : ℕ, 1 / α ≤ abbaBettingProcess lam t ω} ≤ α) ∧
    (∀ (σ : (ℕ → SitePattern) → ℕ) {α : ℝ}, 0 < α →
      (iidStreamMeasure Q).real
        {ω | 1 / α ≤ abbaBettingProcess lam (σ ω) ω} ≤ α) ∧
    (∀ L : ℕ, rejection (iid Q L) (bettingFiniteVal abbaScore lam L) = 1) := by
  intro Q
  let M := abbaBettingTestSupermartingaleWithOther τ qOther hτ hq0 hq1 hlam
  refine ⟨fun {_α} hα => supermartingale_anytime_ville M hα,
    fun σ {_α} hα => supermartingale_anytime_ville_stopped M σ hα, fun L => ?_⟩
  exact bettingProcess_finite_expect_eq_one Q abbaScore lam L
    (rejection_abbaScore_mscWithOther_zero τ qOther hτ hq0 hq1)

theorem abbaBetting_pos_log_growth_introgression {f τ τI : ℝ}
    (hf0 : 0 < f) (hf1 : f ≤ 1) (hτ : 0 ≤ τ) (hτI : 0 < τI) :
    let Q := introgSiteLaw f τ τI hf0.le hf1 hτ hτI.le
    let μ := f * (1 - Real.exp (-τI))
    let lam := μ / 2
    0 < μ ∧ |lam| ≤ 1 ∧
    (∀ x, 0 < 1 + lam * abbaScore x) ∧
    0 < μ ^ 2 / 4 ∧
    μ ^ 2 / 4 ≤ rejection Q (fun x => Real.log (1 + lam * abbaScore x)) ∧
    ∀ L : ℕ, (L : ℝ) * (μ ^ 2 / 4) ≤
      rejection (iid Q L) (fun ω => Real.log (bettingFiniteVal abbaScore lam L ω)) := by
  intro Q μ lam
  have hμ_eq : rejection Q abbaScore = μ :=
    rejection_abbaScore_introg f τ τI hf0.le hf1 hτ hτI.le
  have hexpI : Real.exp (-τI) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hμ_pos : 0 < μ := mul_pos hf0 (by linarith)
  have hμ_ne : rejection Q abbaScore ≠ 0 := by
    rw [hμ_eq]
    exact hμ_pos.ne'
  have hkelly := bettingProcess_kelly_log_growth Q abs_abbaScore_le_one hμ_ne
  rw [hμ_eq] at hkelly
  have hlam : |lam| ≤ 1 := by
    have hμ_abs : |μ| ≤ 1 := by
      rw [← hμ_eq]
      exact abs_rejection_le_one Q abs_abbaScore_le_one
    dsimp only [lam]
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  exact ⟨hμ_pos, hlam, fun x => (hkelly.1 x).2, hkelly.2.1, hkelly.2.2.1, hkelly.2.2.2⟩

def abbaScoreRat : SitePattern → ℚ
  | .ABBA => 1
  | .BABA => -1
  | .BBAA => 0
  | .Other => 0

theorem abbaScoreRat_cast (x : SitePattern) : (abbaScoreRat x : ℝ) = abbaScore x := by
  cases x <;> simp [abbaScoreRat, abbaScore]

def evalAbbaBettingRat (lam : ℚ) (obs : List SitePattern) : RatInterval :=
  evalBettingWealthRat (obs.map fun x => (lam, RatInterval.point (abbaScoreRat x)))

theorem evalAbbaBettingRat_mem (lam : ℚ) (obs : List SitePattern) :
    (evalAbbaBettingRat lam obs).containsReal
      (obs.map fun x => 1 + (lam : ℝ) * abbaScore x).prod := by
  unfold evalAbbaBettingRat
  have hzip :
      List.zipWith (fun p z => 1 + (p.1 : ℝ) * z)
        (obs.map fun x => (lam, RatInterval.point (abbaScoreRat x)))
        (obs.map fun x => abbaScore x) =
      obs.map fun x => 1 + (lam : ℝ) * abbaScore x := by
    induction obs with
    | nil => rfl
    | cons x rest ih => simp [ih]
  rw [← hzip]
  clear hzip
  apply evalBettingWealthRat_mem
  induction obs with
  | nil => exact List.Forall₂.nil
  | cons x rest ih =>
    refine List.Forall₂.cons ?_ ih
    dsimp only
    rw [← abbaScoreRat_cast x]
    exact RatInterval.point_mem (abbaScoreRat x)

theorem evalAbbaBettingRat_ofFn_mem {L : ℕ} (lam : ℚ) (obs : Fin L → SitePattern) :
    (evalAbbaBettingRat lam (List.ofFn obs)).containsReal
      (bettingFiniteVal abbaScore (lam : ℝ) L obs) := by
  unfold evalAbbaBettingRat bettingFiniteVal
  rw [List.map_ofFn]
  exact evalBettingWealthRat_ofFn_mem
    (fun t => (lam, RatInterval.point (abbaScoreRat (obs t))))
    (fun t => abbaScore (obs t))
    (fun t => by
      rw [← abbaScoreRat_cast (obs t)]
      exact RatInterval.point_mem (abbaScoreRat (obs t)))

theorem abbaBetting_computable_confidence_set_sound {L : ℕ} (τ : ℝ) (hτ : 0 ≤ τ)
    (lam : ℚ) (hlam : |(lam : ℝ)| ≤ 1)
    (P : Law (Fin L → SitePattern)) {α δ : ℚ} (hα : 0 ≤ α)
    (hTV : totalVariation P (iid (mscSiteLaw τ hτ) L) ≤ (δ : ℝ)) :
    1 - (α : ℝ) ≤
      probability P
        (fun obs => decideConfidenceSetMembershipRat α δ
          (evalAbbaBettingRat lam (List.ofFn obs)) = true) ∧
    probability P
      (fun obs => decideConfidenceSetRejectionRat α δ
        (evalAbbaBettingRat lam (List.ofFn obs)) = true) ≤ (α : ℝ) := by
  let E := abbaBettingFiniteEValue τ hτ hlam L
  exact computable_ball_confidence_set_sound
    (Θ := Unit)
    (fun _ obs => bettingFiniteVal abbaScore (lam : ℝ) L obs)
    (fun _ obs => evalAbbaBettingRat lam (List.ofFn obs))
    P (iid (mscSiteLaw τ hτ) L) (θ := ())
    (fun obs => evalAbbaBettingRat_ofFn_mem lam obs)
    E.nonneg E.expect_le_one hα hTV

theorem abbaBetting_computable_confidence_set_sound_withOther {L : ℕ} (τ qOther : ℝ)
    (hτ : 0 ≤ τ) (hq0 : 0 ≤ qOther) (hq1 : qOther < 1)
    (lam : ℚ) (hlam : |(lam : ℝ)| ≤ 1)
    (P : Law (Fin L → SitePattern)) {α δ : ℚ} (hα : 0 ≤ α)
    (hTV : totalVariation P (iid (mscSiteLawWithOther τ qOther hτ hq0 hq1) L) ≤ (δ : ℝ)) :
    1 - (α : ℝ) ≤
      probability P
        (fun obs => decideConfidenceSetMembershipRat α δ
          (evalAbbaBettingRat lam (List.ofFn obs)) = true) ∧
    probability P
      (fun obs => decideConfidenceSetRejectionRat α δ
        (evalAbbaBettingRat lam (List.ofFn obs)) = true) ≤ (α : ℝ) := by
  let E := abbaBettingFiniteEValueWithOther τ qOther hτ hq0 hq1 hlam L
  exact computable_ball_confidence_set_sound
    (Θ := Unit)
    (fun _ obs => bettingFiniteVal abbaScore (lam : ℝ) L obs)
    (fun _ obs => evalAbbaBettingRat lam (List.ofFn obs))
    P (iid (mscSiteLawWithOther τ qOther hτ hq0 hq1) L) (θ := ())
    (fun obs => evalAbbaBettingRat_ofFn_mem lam obs)
    E.nonneg E.expect_le_one hα hTV

theorem witness_abba_betting_rejects_ILS :
    decideConfidenceSetRejectionRat (1 / 20) (1 / 100)
      (evalAbbaBettingRat (1 / 2)
        [.ABBA, .ABBA, .BBAA, .ABBA, .ABBA, .BABA, .ABBA,
         .ABBA, .Other, .ABBA, .ABBA, .BBAA, .ABBA, .ABBA]) = true := by
  decide +kernel

end AbbaBabaBetting

end Rhone.Statistics.Differentiation.AbbaBaba
