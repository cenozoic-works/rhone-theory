/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cenozoic Works
-/
module

public import Rhone.Analysis.SmcPrimeTwoSampleFormulas
public import Rhone.Statistics.InformationLimits.RecombinationMixing
public import Rhone.Statistics.InformationLimits.LinkageCorrelation
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Non-Markovian ARG trapped-material separation and algebraic-mixing e-value bounds

Source: mcvean_cardin2005; marjoram_wall2006; wilton_carmi_hobolth2015. -/

@[expose] public section

open scoped BigOperators

namespace Rhone.Statistics.ARG.SequentiallyMarkovBounds

open Rhone.Statistics.DependenceBudget
open Rhone.Statistics.DependentPairedTest
open Rhone.Statistics.InformationLimits

section ThreeLocusTrappedMaterial

abbrev LocusMask := Bool × Bool × Bool

def trappedMask : LocusMask := (true, false, true)

def isTrappedMask (m : LocusMask) : Bool := m.1 && !m.2.1 && m.2.2

theorem isTrappedMask_trappedMask : isTrappedMask trappedMask = true := rfl

inductive ThreeLocusState where
  | intact
  | splitLM
  | splitMR
  | splitAll
  | trappedCoal
  | absorbed
  deriving DecidableEq, Repr

instance : Fintype ThreeLocusState where
  elems := {.intact, .splitLM, .splitMR, .splitAll, .trappedCoal, .absorbed}
  complete := by
    intro s
    cases s <;> simp

private theorem sum_threeLocusState (f : ThreeLocusState → ℝ) :
    ∑ s : ThreeLocusState, f s =
      f .intact + f .splitLM + f .splitMR + f .splitAll + f .trappedCoal + f .absorbed := by
  change ∑ s ∈ ({.intact, .splitLM, .splitMR, .splitAll,
      .trappedCoal, .absorbed} : Finset ThreeLocusState), f s = _
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
    Finset.sum_singleton, reduceCtorEq, or_self, not_false_eq_true]
  ring

def activeMasks : ThreeLocusState → List LocusMask
  | .intact => [(true, true, true)]
  | .splitLM => [(true, false, false), (false, true, true)]
  | .splitMR => [(true, true, false), (false, false, true)]
  | .splitAll => [(true, false, false), (false, true, false), (false, false, true)]
  | .trappedCoal => [trappedMask, (false, true, false)]
  | .absorbed => []

theorem activeMasks_injective : Function.Injective activeMasks := by
  intro s t h
  cases s <;> cases t <;> simp [activeMasks, trappedMask] at h <;> rfl

theorem has_trappedMask_iff (s : ThreeLocusState) :
    trappedMask ∈ activeMasks s ↔ s = .trappedCoal := by
  cases s <;> simp [activeMasks, trappedMask]

noncomputable def fullArgThreeLocusKernel (r c : ℝ) (hr : 0 ≤ r) (hc : 0 ≤ c)
    (h2rc : 2 * r + c ≤ 1) (h3c : 3 * c ≤ 1) : MarkovKernel ThreeLocusState where
  step s :=
    { mass := fun t => match s, t with
        | .intact, .intact => 1 - 2 * r - c
        | .intact, .splitLM => r
        | .intact, .splitMR => r
        | .intact, .absorbed => c
        | .splitLM, .splitLM => 1 - r - c
        | .splitLM, .splitAll => r
        | .splitLM, .intact => c
        | .splitMR, .splitMR => 1 - r - c
        | .splitMR, .splitAll => r
        | .splitMR, .intact => c
        | .splitAll, .splitAll => 1 - 3 * c
        | .splitAll, .splitMR => c
        | .splitAll, .splitLM => c
        | .splitAll, .trappedCoal => c
        | .trappedCoal, .trappedCoal => 1 - c
        | .trappedCoal, .intact => c
        | .absorbed, .absorbed => 1
        | _, _ => 0
      nonneg := fun t => by cases s <;> cases t <;> dsimp <;> linarith
      total := by rw [sum_threeLocusState]; cases s <;> dsimp <;> ring }

noncomputable def smcPrimeThreeLocusKernel (r c : ℝ) (hr : 0 ≤ r) (hc : 0 ≤ c)
    (h2rc : 2 * r + c ≤ 1) (h3c : 3 * c ≤ 1) : MarkovKernel ThreeLocusState where
  step s :=
    { mass := fun t => match s, t with
        | .intact, .intact => 1 - 2 * r - c
        | .intact, .splitLM => r
        | .intact, .splitMR => r
        | .intact, .absorbed => c
        | .splitLM, .splitLM => 1 - r - c
        | .splitLM, .splitAll => r
        | .splitLM, .intact => c
        | .splitMR, .splitMR => 1 - r - c
        | .splitMR, .splitAll => r
        | .splitMR, .intact => c
        | .splitAll, .splitAll => 1 - 2 * c
        | .splitAll, .splitMR => c
        | .splitAll, .splitLM => c
        | .trappedCoal, .trappedCoal => 1 - c
        | .trappedCoal, .intact => c
        | .absorbed, .absorbed => 1
        | _, _ => 0
      nonneg := fun t => by cases s <;> cases t <;> dsimp <;> linarith
      total := by rw [sum_threeLocusState]; cases s <;> dsimp <;> ring }

theorem trappedMaterial_prob_eq (r c : ℝ) (hr : 0 ≤ r) (hc : 0 ≤ c)
    (h2rc : 2 * r + c ≤ 1) (h3c : 3 * c ≤ 1) :
    (nStepKernel (fullArgThreeLocusKernel r c hr hc h2rc h3c) 3 .intact).mass .trappedCoal =
      2 * r ^ 2 * c := by
  let K := fullArgThreeLocusKernel r c hr hc h2rc h3c
  change (kernelBind (kernelBind (nStepKernel K 1 .intact) K) K).mass .trappedCoal =
    2 * r ^ 2 * c
  rw [nStepKernel_one]
  simp only [kernelBind, sum_threeLocusState, K, fullArgThreeLocusKernel]
  ring

theorem trappedMaterial_prob_pos (r c : ℝ) (hr : 0 < r) (hc : 0 < c)
    (h2rc : 2 * r + c ≤ 1) (h3c : 3 * c ≤ 1) :
    0 < (nStepKernel (fullArgThreeLocusKernel r c hr.le hc.le h2rc h3c) 3 .intact).mass
      .trappedCoal := by
  rw [trappedMaterial_prob_eq]
  positivity

theorem trappedMaterial_prob_le_quarter {r c : ℝ} (hr : 0 ≤ r) (hc : 0 ≤ c)
    (h2rc : 2 * r + c ≤ 1) (h3c : 3 * c ≤ 1) :
    2 * r ^ 2 * c ≤ 1 / 4 := by
  have hr2 : r ≤ 1 / 2 := by linarith
  have hc3 : c ≤ 1 / 3 := by linarith
  have hr_sq : r ^ 2 ≤ 1 / 4 := by nlinarith
  nlinarith [sq_nonneg r]

theorem trappedMaterial_mass_le_quarter (r c : ℝ) (hr : 0 ≤ r) (hc : 0 ≤ c)
    (h2rc : 2 * r + c ≤ 1) (h3c : 3 * c ≤ 1) :
    (nStepKernel (fullArgThreeLocusKernel r c hr hc h2rc h3c) 3 .intact).mass .trappedCoal ≤
      1 / 4 := by
  rw [trappedMaterial_prob_eq]
  exact trappedMaterial_prob_le_quarter hr hc h2rc h3c

theorem smcPrime_trappedMaterial_prob_zero_all (r c : ℝ) (hr : 0 ≤ r) (hc : 0 ≤ c)
    (h2rc : 2 * r + c ≤ 1) (h3c : 3 * c ≤ 1) :
    ∀ n : ℕ,
      (nStepKernel (smcPrimeThreeLocusKernel r c hr hc h2rc h3c) n .intact).mass
        .trappedCoal = 0
  | 0 => by
    simp [nStepKernel, diracLaw]
  | n + 1 => by
    have ih := smcPrime_trappedMaterial_prob_zero_all r c hr hc h2rc h3c n
    change (kernelBind (nStepKernel (smcPrimeThreeLocusKernel r c hr hc h2rc h3c) n .intact)
      (smcPrimeThreeLocusKernel r c hr hc h2rc h3c)).mass .trappedCoal = 0
    simp only [kernelBind, sum_threeLocusState]
    rw [ih]
    simp only [smcPrimeThreeLocusKernel]
    ring

theorem smcPrime_trappedMaterial_prob_zero (r c : ℝ) (hr : 0 ≤ r) (hc : 0 ≤ c)
    (h2rc : 2 * r + c ≤ 1) (h3c : 3 * c ≤ 1) :
    (nStepKernel (smcPrimeThreeLocusKernel r c hr hc h2rc h3c) 3 .intact).mass
      .trappedCoal = 0 :=
  smcPrime_trappedMaterial_prob_zero_all r c hr hc h2rc h3c 3

theorem fullArg_ne_smcPrime_threeLocus (r c : ℝ) (hr : 0 < r) (hc : 0 < c)
    (h2rc : 2 * r + c ≤ 1) (h3c : 3 * c ≤ 1) :
    nStepKernel (fullArgThreeLocusKernel r c hr.le hc.le h2rc h3c) 3 .intact ≠
      nStepKernel (smcPrimeThreeLocusKernel r c hr.le hc.le h2rc h3c) 3 .intact := by
  intro heq
  have hmass := congrArg (fun L : Law ThreeLocusState => L.mass .trappedCoal) heq
  rw [trappedMaterial_prob_eq, smcPrime_trappedMaterial_prob_zero] at hmass
  have hpos : 0 < 2 * r ^ 2 * c := by positivity
  linarith

private theorem fullArg_sub_smcPrime_step3 (r c : ℝ) (hr : 0 ≤ r) (hc : 0 ≤ c)
    (h2rc : 2 * r + c ≤ 1) (h3c : 3 * c ≤ 1) (t : ThreeLocusState) :
    (nStepKernel (fullArgThreeLocusKernel r c hr hc h2rc h3c) 3 .intact).mass t -
      (nStepKernel (smcPrimeThreeLocusKernel r c hr hc h2rc h3c) 3 .intact).mass t =
    match t with
    | .splitAll => -(2 * r ^ 2 * c)
    | .trappedCoal => 2 * r ^ 2 * c
    | _ => 0 := by
  let Kf := fullArgThreeLocusKernel r c hr hc h2rc h3c
  let Ks := smcPrimeThreeLocusKernel r c hr hc h2rc h3c
  change (kernelBind (kernelBind (nStepKernel Kf 1 .intact) Kf) Kf).mass t -
    (kernelBind (kernelBind (nStepKernel Ks 1 .intact) Ks) Ks).mass t = _
  rw [nStepKernel_one, nStepKernel_one]
  cases t <;>
    simp only [kernelBind, sum_threeLocusState, Kf, Ks,
      fullArgThreeLocusKernel, smcPrimeThreeLocusKernel] <;>
    ring

theorem fullArg_smcPrime_tv_eq (r c : ℝ) (hr : 0 ≤ r) (hc : 0 ≤ c)
    (h2rc : 2 * r + c ≤ 1) (h3c : 3 * c ≤ 1) :
    totalVariation
        (nStepKernel (fullArgThreeLocusKernel r c hr hc h2rc h3c) 3 .intact)
        (nStepKernel (smcPrimeThreeLocusKernel r c hr hc h2rc h3c) 3 .intact) =
      2 * r ^ 2 * c := by
  unfold totalVariation
  rw [sum_threeLocusState]
  simp only [fullArg_sub_smcPrime_step3]
  have hrc2 : 0 ≤ 2 * r ^ 2 * c := by positivity
  simp [abs_neg, abs_of_nonneg hrc2]

theorem fullArg_smcPrime_tv_pos (r c : ℝ) (hr : 0 < r) (hc : 0 < c)
    (h2rc : 2 * r + c ≤ 1) (h3c : 3 * c ≤ 1) :
    0 < totalVariation
      (nStepKernel (fullArgThreeLocusKernel r c hr.le hc.le h2rc h3c) 3 .intact)
      (nStepKernel (smcPrimeThreeLocusKernel r c hr.le hc.le h2rc h3c) 3 .intact) := by
  rw [fullArg_smcPrime_tv_eq]
  positivity

noncomputable def trappedCouplingLaw (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 4) :
    Law (Bool × Bool × Bool) where
  mass x := match x with
    | (true, false, true) => 1 / 8 + p / 2
    | (false, false, false) => 1 / 8 + p / 2
    | (true, false, false) => 1 / 8 - p / 2
    | (false, false, true) => 1 / 8 - p / 2
    | (_, true, _) => 1 / 8
  nonneg x := by
    rcases x with ⟨l, m, r⟩
    cases l <;> cases m <;> cases r <;> dsimp <;> linarith
  total := by
    simp only [Fintype.sum_prod_type, Fintype.sum_bool]
    ring

theorem threeLocus_trapped_conditional_nonMarkovian {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 4) :
    probability (trappedCouplingLaw p hp0.le hp1) (fun x => x.1 = true ∧ x.2.1 = false) *
      probability (trappedCouplingLaw p hp0.le hp1) (fun x => x.2.1 = false ∧ x.2.2 = true) <
    probability (trappedCouplingLaw p hp0.le hp1)
        (fun x => x.1 = true ∧ x.2.1 = false ∧ x.2.2 = true) *
      probability (trappedCouplingLaw p hp0.le hp1) (fun x => x.2.1 = false) := by
  classical
  unfold probability trappedCouplingLaw
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, Bool.false_eq_true, Bool.true_eq_false,
    and_true, and_false, ↓reduceIte]
  linarith

theorem threeLocus_kernel_trapped_conditional_nonMarkovian (r c : ℝ)
    (hr : 0 < r) (hc : 0 < c) (h2rc : 2 * r + c ≤ 1) (h3c : 3 * c ≤ 1) :
    let L := trappedCouplingLaw
      ((nStepKernel (fullArgThreeLocusKernel r c hr.le hc.le h2rc h3c) 3 .intact).mass
        .trappedCoal)
      (trappedMaterial_prob_pos r c hr hc h2rc h3c).le
      (trappedMaterial_mass_le_quarter r c hr.le hc.le h2rc h3c)
    probability L (fun x => x.1 = true ∧ x.2.1 = false) *
      probability L (fun x => x.2.1 = false ∧ x.2.2 = true) <
    probability L (fun x => x.1 = true ∧ x.2.1 = false ∧ x.2.2 = true) *
      probability L (fun x => x.2.1 = false) :=
  threeLocus_trapped_conditional_nonMarkovian
    (trappedMaterial_prob_pos r c hr hc h2rc h3c)
    (trappedMaterial_mass_le_quarter r c hr.le hc.le h2rc h3c)

theorem argAgreementProb_le_algebraic {ρ : ℝ} (hρ : 0 ≤ ρ) :
    Rhone.Analysis.SmcPrime.argAgreementProb ρ ≤ 2 / (1 + ρ) := by
  refine (Rhone.Analysis.SmcPrime.argAgreementProb_le_two_div hρ).trans ?_
  exact div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)

theorem smcPrimeAgreementProb_le_algebraic {ρ : ℝ} (hρ : 0 ≤ ρ) :
    Rhone.Analysis.SmcPrime.smcPrimeAgreementProb ρ ≤ 2 / (1 + ρ) := by
  refine (Rhone.Analysis.SmcPrime.smcPrimeAgreementProb_le_two_div hρ).trans ?_
  exact div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)

theorem argAgreementProb_gt_smcPrimeAgreementProb {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 2 / 5) :
    Rhone.Analysis.SmcPrime.smcPrimeAgreementProb ρ <
      Rhone.Analysis.SmcPrime.argAgreementProb ρ := by
  have h := Rhone.Analysis.SmcPrime.argAgreementProb_sub_smcPrimeAgreementProb_pos hρ hρ1
  linarith

theorem exp_neg_lt_argAgreementProb {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 2 / 5) :
    Real.exp (-ρ) < Rhone.Analysis.SmcPrime.argAgreementProb ρ := by
  have h1 : Real.exp (-ρ) < 1 / (1 + ρ) := exp_neg_lt_one_div_one_add hρ
  have h2 : 1 / (1 + ρ) ≤ Rhone.Analysis.SmcPrime.smcPrimeAgreementProb ρ :=
    Rhone.Analysis.SmcPrime.one_div_one_add_le_smcPrimeAgreementProb hρ.le
  have h3 := argAgreementProb_gt_smcPrimeAgreementProb hρ hρ1
  linarith

end ThreeLocusTrappedMaterial

section NonMarkovianAlgebraicMixing

private def snocEquiv (S : Type*) (K : ℕ) :
    (Fin K → S) × S ≃ (Fin (K + 1) → S) where
  toFun p := snocVec p.1 p.2
  invFun x := (Fin.init x, x (Fin.last K))
  left_inv p := by
    ext i
    · exact congrFun (init_snocVec p.1 p.2) i
    · exact snocVec_last p.1 p.2
  right_inv x := snocVec_init x

private theorem sum_fin_succ {S : Type*} [Fintype S] {K : ℕ}
    (f : (Fin (K + 1) → S) → ℝ) :
    ∑ x : Fin (K + 1) → S, f x = ∑ h : Fin K → S, ∑ s : S, f (snocVec h s) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (snocEquiv S K) _ f fun _ => rfl).symm

private theorem coordMarginal_init {S : Type*} [Fintype S] {K : ℕ}
    (P : Law (Fin (K + 1) → S)) (b : Fin K) :
    coordMarginal (initLaw P) b = coordMarginal P b.castSucc := by
  unfold coordMarginal initLaw
  rw [pushforwardLaw_comp]
  rfl

private theorem prefixMass_last_eq_init {S : Type*} [Fintype S] {K : ℕ}
    (P : Law (Fin (K + 1) → S)) (h : Fin K → S) :
    prefixMass P (Fin.last K) h = (initLaw P).mass h := by
  classical
  rw [initLaw_mass]
  unfold prefixMass
  rw [sum_fin_succ]
  have hcond : ∀ (h' : Fin K → S) (s : S),
      (∀ j : Fin K, snocVec h' s ⟨j.1, Nat.lt_trans j.2 (Fin.last K).2⟩ = h j) ↔
        h' = h := by
    intro h' s
    constructor
    · intro hall
      funext j
      have hj : snocVec h' s j.castSucc = h j := hall j
      simpa [snocVec_castSucc] using hj
    · rintro rfl j
      exact snocVec_castSucc h' s j
  trans (∑ h' : Fin K → S, ∑ s : S, if h' = h then P.mass (snocVec h' s) else 0)
  · apply Finset.sum_congr rfl
    intro h' _
    apply Finset.sum_congr rfl
    intro s _
    split_ifs with h1 h2 h3
    · rfl
    · exact (h2 ((hcond h' s).mp h1)).elim
    · exact (h1 ((hcond h' s).mpr h3)).elim
    · rfl
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro s _
    simp

private theorem prefixMassStep_last_eq {S : Type*} [Fintype S] {K : ℕ}
    (P : Law (Fin (K + 1) → S)) (h : Fin K → S) (s : S) :
    prefixMassStep P (Fin.last K) h s = P.mass (snocVec h s) := by
  classical
  unfold prefixMassStep
  rw [sum_fin_succ]
  have hcond : ∀ (h' : Fin K → S) (s' : S),
      ((∀ j : Fin K, snocVec h' s' ⟨j.1, Nat.lt_trans j.2 (Fin.last K).2⟩ = h j) ∧
        snocVec h' s' (Fin.last K) = s) ↔ h' = h ∧ s' = s := by
    intro h' s'
    constructor
    · rintro ⟨hall, hlast⟩
      refine ⟨?_, ?_⟩
      · funext j
        have hj : snocVec h' s' j.castSucc = h j := hall j
        simpa [snocVec_castSucc] using hj
      · simpa [snocVec_last] using hlast
    · rintro ⟨rfl, rfl⟩
      exact ⟨fun j => snocVec_castSucc h' s' j, snocVec_last h' s'⟩
  trans (∑ h' : Fin K → S, ∑ s' : S,
    if h' = h ∧ s' = s then P.mass (snocVec h' s') else 0)
  · apply Finset.sum_congr rfl
    intro h' _
    apply Finset.sum_congr rfl
    intro s' _
    split_ifs with h1 h2 h3
    · rfl
    · exact (h2 ((hcond h' s').mp h1)).elim
    · exact (h1 ((hcond h' s').mpr h3)).elim
    · rfl
  · have hinner : ∀ h' : Fin K → S,
        (∑ s' : S, if h' = h ∧ s' = s then P.mass (snocVec h' s') else 0) =
        if h' = h then P.mass (snocVec h s) else 0 := by
      intro h'
      by_cases hh : h' = h
      · subst hh; simp
      · simp [hh]
    simp_rw [hinner]
    simp

private theorem prefixMass_init {S : Type*} [Fintype S] {K : ℕ}
    (P : Law (Fin (K + 1) → S)) (b : Fin K) (h : Fin b.1 → S) :
    prefixMass (initLaw P) b h = prefixMass P b.castSucc h := by
  classical
  unfold prefixMass
  rw [sum_fin_succ]
  apply Finset.sum_congr rfl
  intro h' _
  rw [initLaw_mass]
  have hcond : ∀ s : S,
      (∀ j : Fin b.1, snocVec h' s ⟨j.1, Nat.lt_trans j.2 b.castSucc.2⟩ = h j) ↔
        (∀ j : Fin b.1, h' ⟨j.1, Nat.lt_trans j.2 b.2⟩ = h j) := by
    intro s
    apply forall_congr'
    intro j
    have hidx : (⟨j.1, Nat.lt_trans j.2 b.castSucc.2⟩ : Fin (K + 1)) =
        (⟨j.1, Nat.lt_trans j.2 b.2⟩ : Fin K).castSucc := rfl
    rw [hidx, snocVec_castSucc]
  symm
  trans (∑ s : S,
    if (∀ j : Fin b.1, h' ⟨j.1, Nat.lt_trans j.2 b.2⟩ = h j)
    then P.mass (snocVec h' s) else 0)
  · apply Finset.sum_congr rfl
    intro s _
    by_cases hp : ∀ j : Fin b.1, h' ⟨j.1, Nat.lt_trans j.2 b.2⟩ = h j
    · simp [hp, (hcond s).mpr hp]
    · have hp' : ¬ ∀ j : Fin b.1,
          snocVec h' s ⟨j.1, Nat.lt_trans j.2 b.castSucc.2⟩ = h j :=
        fun ha => hp ((hcond s).mp ha)
      simp [hp, hp']
  · by_cases hp : ∀ j : Fin b.1, h' ⟨j.1, Nat.lt_trans j.2 b.2⟩ = h j <;> simp [hp]

private theorem prefixMassStep_init {S : Type*} [Fintype S] {K : ℕ}
    (P : Law (Fin (K + 1) → S)) (b : Fin K) (h : Fin b.1 → S) (s : S) :
    prefixMassStep (initLaw P) b h s = prefixMassStep P b.castSucc h s := by
  classical
  unfold prefixMassStep
  rw [sum_fin_succ]
  apply Finset.sum_congr rfl
  intro h' _
  rw [initLaw_mass]
  have hcond : ∀ s' : S,
      ((∀ j : Fin b.1, snocVec h' s' ⟨j.1, Nat.lt_trans j.2 b.castSucc.2⟩ = h j) ∧
        snocVec h' s' b.castSucc = s) ↔
      ((∀ j : Fin b.1, h' ⟨j.1, Nat.lt_trans j.2 b.2⟩ = h j) ∧ h' b = s) := by
    intro s'
    rw [snocVec_castSucc]
    apply and_congr_left'
    apply forall_congr'
    intro j
    have hidx : (⟨j.1, Nat.lt_trans j.2 b.castSucc.2⟩ : Fin (K + 1)) =
        (⟨j.1, Nat.lt_trans j.2 b.2⟩ : Fin K).castSucc := rfl
    rw [hidx, snocVec_castSucc]
  symm
  trans (∑ s' : S,
    if (∀ j : Fin b.1, h' ⟨j.1, Nat.lt_trans j.2 b.2⟩ = h j) ∧ h' b = s
    then P.mass (snocVec h' s') else 0)
  · apply Finset.sum_congr rfl
    intro s' _
    by_cases hp : (∀ j : Fin b.1, h' ⟨j.1, Nat.lt_trans j.2 b.2⟩ = h j) ∧ h' b = s
    · simp [hp, (hcond s').mpr hp]
    · have hp' : ¬ ((∀ j : Fin b.1,
          snocVec h' s' ⟨j.1, Nat.lt_trans j.2 b.castSucc.2⟩ = h j) ∧
          snocVec h' s' b.castSucc = s) := fun ha => hp ((hcond s').mp ha)
      simp [hp, hp']
  · by_cases hp : (∀ j : Fin b.1, h' ⟨j.1, Nat.lt_trans j.2 b.2⟩ = h j) ∧ h' b = s <;>
      simp [hp]

private theorem hasSeqBetaMixing_init {S : Type*} [Fintype S] {K : ℕ}
    {P : Law (Fin (K + 1) → S)} {β : ℝ} (hmix : HasSeqBetaMixing P β) :
    HasSeqBetaMixing (initLaw P) β := by
  intro b h
  rw [prefixMass_init, coordMarginal_init]
  simp_rw [prefixMassStep_init]
  exact hmix b.castSucc h

private theorem iid_snoc {S : Type*} [Fintype S] (π : Law S) (k : ℕ)
    (h : Fin k → S) (s : S) :
    (iid π (k + 1)).mass (snocVec h s) = (iid π k).mass h * π.mass s := by
  unfold iid
  dsimp only
  rw [Fin.prod_univ_castSucc]
  simp [snocVec_castSucc, snocVec_last]

noncomputable def argBetaAlgebraic (C ρ Δx : ℝ) (m : ℕ) : ℝ :=
  C / (1 + ρ * (m : ℝ) * Δx)

noncomputable def argDeltaMixing (C ρ Δx : ℝ) (m K_eff : ℕ) : ℝ :=
  ((K_eff - 1 : ℕ) : ℝ) * C / (1 + ρ * (m : ℝ) * Δx)

def HasAlgebraicSeqMixing {S : Type*} [Fintype S] {m K_eff : ℕ}
    (P : Law (Fin (m * K_eff) → S)) (C ρ Δx : ℝ) : Prop :=
  ∀ r : Fin m, HasSeqBetaMixing (subchainLaw P r) (argBetaAlgebraic C ρ Δx m)

noncomputable def requiredArgStride (C ρ Δx ε : ℝ) (K_eff : ℕ) : ℕ :=
  Nat.ceil ((C * ((K_eff - 1 : ℕ) : ℝ) / ε - 1) / (ρ * Δx))

theorem seq_beta_mixing_tv_iid_le {S : Type*} [Fintype S] :
    ∀ {K : ℕ} (Q : Law (Fin K → S)) (π : Law S) {β : ℝ},
      HasSeqBetaMixing Q β →
      (∀ b : Fin K, coordMarginal Q b = π) →
      totalVariation Q (iid π K) ≤ ((K - 1 : ℕ) : ℝ) * β
  | 0, Q, π, β, _, _ => by
    unfold totalVariation
    have h0 : ∀ x : Fin 0 → S, |Q.mass x - (iid π 0).mass x| = 0 := by
      intro x
      have hx : ∀ y : Fin 0 → S, y = x := fun y => Subsingleton.elim y x
      have hQ : Q.mass x = 1 := by
        have htot := Q.total
        have hsum : ∑ y : Fin 0 → S, Q.mass y = Q.mass x := by
          rw [Finset.sum_eq_single x]
          · intro y _ hy
            exact (hy (hx y)).elim
          · intro hm
            exact (hm (Finset.mem_univ x)).elim
        linarith
      simp [hQ, iid]
    simp_rw [h0]
    simp
  | 1, Q, π, β, _, hMarg => by
    classical
    have heq : Q = iid π 1 := by
      apply law_ext
      intro x
      have h0 := congrArg (fun L : Law S => L.mass (x 0)) (hMarg 0)
      have hcond : ∀ y : Fin 1 → S, y 0 = x 0 ↔ y = x := by
        intro y
        constructor
        · intro h
          funext i
          fin_cases i
          exact h
        · intro h
          rw [h]
      have hQ : (coordMarginal Q 0).mass (x 0) = Q.mass x := by
        unfold coordMarginal pushforwardLaw
        dsimp only
        trans (∑ y : Fin 1 → S, if y = x then Q.mass y else 0)
        · apply Finset.sum_congr rfl
          intro y _
          by_cases hy : y = x
          · simp [hy]
          · have hy' : y 0 ≠ x 0 := fun h => hy ((hcond y).mp h)
            simp [hy, hy']
        · simp
      rw [← hQ, h0]
      simp [iid]
    rw [heq]
    unfold totalVariation
    simp
  | k + 2, Q, π, β, hMix, hMarg => by
    have ih := seq_beta_mixing_tv_iid_le (initLaw Q) π
      (hasSeqBetaMixing_init hMix)
      (fun b => by rw [coordMarginal_init]; exact hMarg b.castSucc)
    unfold totalVariation
    rw [sum_fin_succ]
    have htri : ∀ (h : Fin (k + 1) → S) (s : S),
        |Q.mass (snocVec h s) - (iid π (k + 2)).mass (snocVec h s)| ≤
        |Q.mass (snocVec h s) - (initLaw Q).mass h * π.mass s| +
        |(initLaw Q).mass h - (iid π (k + 1)).mass h| * π.mass s := by
      intro h s
      rw [iid_snoc]
      have hdecomp :
          Q.mass (snocVec h s) - (iid π (k + 1)).mass h * π.mass s =
          (Q.mass (snocVec h s) - (initLaw Q).mass h * π.mass s) +
          ((initLaw Q).mass h - (iid π (k + 1)).mass h) * π.mass s := by
        ring
      rw [hdecomp]
      calc
        |(Q.mass (snocVec h s) - (initLaw Q).mass h * π.mass s) +
            ((initLaw Q).mass h - (iid π (k + 1)).mass h) * π.mass s|
            ≤ |Q.mass (snocVec h s) - (initLaw Q).mass h * π.mass s| +
              |((initLaw Q).mass h - (iid π (k + 1)).mass h) * π.mass s| :=
              abs_add_le _ _
        _ = |Q.mass (snocVec h s) - (initLaw Q).mass h * π.mass s| +
              |(initLaw Q).mass h - (iid π (k + 1)).mass h| * π.mass s := by
              rw [abs_mul, abs_of_nonneg (π.nonneg s)]
    have hsum1 :
        ∑ h : Fin (k + 1) → S, ∑ s : S,
          |Q.mass (snocVec h s) - (initLaw Q).mass h * π.mass s| ≤ 2 * β := by
      calc
        ∑ h : Fin (k + 1) → S, ∑ s : S,
            |Q.mass (snocVec h s) - (initLaw Q).mass h * π.mass s|
            ≤ ∑ h : Fin (k + 1) → S, 2 * (β * (initLaw Q).mass h) := by
              refine Finset.sum_le_sum fun h _ => ?_
              have hm := hMix (Fin.last (k + 1)) h
              rw [prefixMass_last_eq_init, hMarg (Fin.last (k + 1))] at hm
              simp_rw [prefixMassStep_last_eq] at hm
              linarith
        _ = 2 * β * ∑ h : Fin (k + 1) → S, (initLaw Q).mass h := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun h _ => ?_
              ring
        _ = 2 * β := by rw [(initLaw Q).total, mul_one]
    have hsum_all :
        (∑ h : Fin (k + 1) → S, ∑ s : S,
          |Q.mass (snocVec h s) - (iid π (k + 2)).mass (snocVec h s)|) / 2 ≤
        β + totalVariation (initLaw Q) (iid π (k + 1)) := by
      have h1 :
          ∑ h : Fin (k + 1) → S, ∑ s : S,
            |Q.mass (snocVec h s) - (iid π (k + 2)).mass (snocVec h s)| ≤
          (∑ h : Fin (k + 1) → S, ∑ s : S,
            |Q.mass (snocVec h s) - (initLaw Q).mass h * π.mass s|) +
          ∑ h : Fin (k + 1) → S, |(initLaw Q).mass h - (iid π (k + 1)).mass h| := by
        calc
          ∑ h : Fin (k + 1) → S, ∑ s : S,
              |Q.mass (snocVec h s) - (iid π (k + 2)).mass (snocVec h s)|
              ≤ ∑ h : Fin (k + 1) → S, ∑ s : S,
                  (|Q.mass (snocVec h s) - (initLaw Q).mass h * π.mass s| +
                    |(initLaw Q).mass h - (iid π (k + 1)).mass h| * π.mass s) :=
                Finset.sum_le_sum fun h _ => Finset.sum_le_sum fun s _ => htri h s
          _ = (∑ h : Fin (k + 1) → S, ∑ s : S,
                |Q.mass (snocVec h s) - (initLaw Q).mass h * π.mass s|) +
              ∑ h : Fin (k + 1) → S, |(initLaw Q).mass h - (iid π (k + 1)).mass h| := by
                simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, π.total, mul_one]
      unfold totalVariation
      linarith
    have hcast : ((k + 2 - 1 : ℕ) : ℝ) * β = β + ((k + 1 - 1 : ℕ) : ℝ) * β := by
      have hk1 : k + 2 - 1 = k + 1 := rfl
      have hk0 : k + 1 - 1 = k := rfl
      rw [hk1, hk0]
      push_cast
      ring
    linarith

theorem algebraic_mixing_subchain_tv_iid_le {S : Type*} [Fintype S] {m K_eff : ℕ}
    (P : Law (Fin (m * K_eff) → S)) (π : Law S) {C ρ Δx : ℝ}
    (hMix : HasAlgebraicSeqMixing P C ρ Δx)
    (hMarg : ∀ i : Fin (m * K_eff), coordMarginal P i = π) (r : Fin m) :
    totalVariation (subchainLaw P r) (iid π K_eff) ≤ argDeltaMixing C ρ Δx m K_eff := by
  have h := seq_beta_mixing_tv_iid_le (subchainLaw P r) π (hMix r)
    (fun b => by rw [coordMarginal_subchainLaw]; exact hMarg (strideIdx r b))
  refine h.trans_eq ?_
  unfold argBetaAlgebraic argDeltaMixing
  ring

theorem algebraic_mixing_stride_evalue_valid {S : Type*} [Fintype S] {m K_eff : ℕ}
    (hm : 0 < m) (P : Law (Fin (m * K_eff) → S)) {C ρ Δx M : ℝ}
    (hC : 0 ≤ C) (hρ : 0 ≤ ρ) (hΔ : 0 ≤ Δx) (hM : 0 ≤ M)
    (hMix : HasAlgebraicSeqMixing P C ρ Δx)
    (E : Fin (m * K_eff) → S → ℝ)
    (hBound : ∀ (i : Fin (m * K_eff)) (s : S), 0 ≤ E i s ∧ E i s ≤ M)
    (hMean : ∀ i : Fin (m * K_eff), rejection (coordMarginal P i) (E i) ≤ 1) :
    let β := argBetaAlgebraic C ρ Δx m
    (∀ x, 0 ≤ betaMixingStrideEValue m K_eff M β E x) ∧
    rejection P (betaMixingStrideEValue m K_eff M β E) ≤ 1 ∧
    ∀ {α : ℝ}, 0 < α →
      probability P (fun x => 1 / α ≤ betaMixingStrideEValue m K_eff M β E x) ≤ α := by
  have hβ : 0 ≤ argBetaAlgebraic C ρ Δx m := by
    unfold argBetaAlgebraic
    exact div_nonneg hC (by positivity)
  exact beta_mixing_stride_thinned_evalue_valid hm P hM hβ E hMix hBound hMean

theorem algebraic_mixing_stride_confidence_set_sound {S Θ : Type*} [Fintype S] {m K_eff : ℕ}
    (hm : 0 < m) (P : Law (Fin (m * K_eff) → S)) {C ρ Δx M : ℝ}
    (hC : 0 ≤ C) (hρ : 0 ≤ ρ) (hΔ : 0 ≤ Δx) (hM : 0 ≤ M)
    (hMix : HasAlgebraicSeqMixing P C ρ Δx)
    (E : Θ → Fin (m * K_eff) → S → ℝ) (θ₀ : Θ)
    (hBound : ∀ (i : Fin (m * K_eff)) (s : S), 0 ≤ E θ₀ i s ∧ E θ₀ i s ≤ M)
    (hMean : ∀ i : Fin (m * K_eff), rejection (coordMarginal P i) (E θ₀ i) ≤ 1)
    {α : ℝ} (hα : 0 < α) :
    let β := argBetaAlgebraic C ρ Δx m
    1 - α ≤ probability P (fun x =>
      θ₀ ∈ possibilitySet (fun θ => betaMixingStrideEValue m K_eff M β (E θ)) α x) := by
  have h := algebraic_mixing_stride_evalue_valid hm P hC hρ hΔ hM hMix (E θ₀) hBound hMean
  exact correlated_confidence_set_soundness P
    (fun θ => betaMixingStrideEValue m K_eff M (argBetaAlgebraic C ρ Δx m) (E θ))
    θ₀ h.1 h.2.1 hα

theorem argDeltaMixing_le_of_stride_ge {C ρ Δx ε : ℝ} {m K_eff : ℕ}
    (_hC : 0 ≤ C) (hρ : 0 < ρ) (hΔ : 0 < Δx) (hε : 0 < ε)
    (hm : requiredArgStride C ρ Δx ε K_eff ≤ m) :
    argDeltaMixing C ρ Δx m K_eff ≤ ε := by
  have hceil : (C * ((K_eff - 1 : ℕ) : ℝ) / ε - 1) / (ρ * Δx) ≤ (m : ℝ) := by
    have h1 : (C * ((K_eff - 1 : ℕ) : ℝ) / ε - 1) / (ρ * Δx) ≤
        (requiredArgStride C ρ Δx ε K_eff : ℝ) := Nat.le_ceil _
    have h2 : (requiredArgStride C ρ Δx ε K_eff : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    exact h1.trans h2
  have hrΔ : 0 < ρ * Δx := mul_pos hρ hΔ
  have hmul : C * ((K_eff - 1 : ℕ) : ℝ) / ε - 1 ≤ (m : ℝ) * (ρ * Δx) :=
    (div_le_iff₀ hrΔ).mp hceil
  have hadd : C * ((K_eff - 1 : ℕ) : ℝ) / ε ≤ 1 + ρ * (m : ℝ) * Δx := by
    linarith
  have hden : 0 < 1 + ρ * (m : ℝ) * Δx := by positivity
  have hnum : ((K_eff - 1 : ℕ) : ℝ) * C ≤ ε * (1 + ρ * (m : ℝ) * Δx) := by
    have hmulε := (div_le_iff₀ hε).mp hadd
    linarith
  unfold argDeltaMixing
  exact (div_le_iff₀ hden).mpr (by linarith)

theorem algebraic_mixing_stride_tv_control {S : Type*} [Fintype S] {m K_eff : ℕ}
    (P : Law (Fin (m * K_eff) → S)) (π : Law S) {C ρ Δx ε : ℝ}
    (hC : 0 ≤ C) (hρ : 0 < ρ) (hΔ : 0 < Δx) (hε : 0 < ε)
    (hm : requiredArgStride C ρ Δx ε K_eff ≤ m)
    (hMix : HasAlgebraicSeqMixing P C ρ Δx)
    (hMarg : ∀ i : Fin (m * K_eff), coordMarginal P i = π) (r : Fin m) :
    totalVariation (subchainLaw P r) (iid π K_eff) ≤ ε :=
  (algebraic_mixing_subchain_tv_iid_le P π hMix hMarg r).trans
    (argDeltaMixing_le_of_stride_ge hC hρ hΔ hε hm)

theorem recombDeltaLDTight_lt_argDeltaMixing {C ρ Δx : ℝ} {m K_eff : ℕ}
    (hK : 2 ≤ K_eff) (hC : 1 ≤ C) (hρ : 0 < ρ) (hΔ : 0 < Δx) (hm : 0 < m) :
    recombDeltaLDTight ρ Δx m K_eff < argDeltaMixing C ρ Δx m K_eff := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hK_pos : (0 : ℝ) < ((K_eff - 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < K_eff - 1)
  have hr_pos : 0 < ρ * (m : ℝ) * Δx := by positivity
  have hexp : Real.exp (-(ρ * (m : ℝ) * Δx)) < 1 / (1 + ρ * (m : ℝ) * Δx) :=
    exp_neg_lt_one_div_one_add hr_pos
  have hCdiv : 1 / (1 + ρ * (m : ℝ) * Δx) ≤ C / (1 + ρ * (m : ℝ) * Δx) :=
    div_le_div_of_nonneg_right hC (by linarith)
  have hlt : Real.exp (-ρ * (m : ℝ) * Δx) < C / (1 + ρ * (m : ℝ) * Δx) := by
    have harg : -ρ * (m : ℝ) * Δx = -(ρ * (m : ℝ) * Δx) := by ring
    rw [harg]
    exact lt_of_lt_of_le hexp hCdiv
  unfold recombDeltaLDTight argDeltaMixing
  rw [mul_div_assoc]
  exact mul_lt_mul_of_pos_left hlt hK_pos

theorem argNonMarkovianCompositeBudget {S : Type*} [Fintype S] {m K_eff : ℕ}
    (P : Law (Fin (m * K_eff) → S)) (π_ped : Law S) {C ρ Δx : ℝ}
    (hMix : HasAlgebraicSeqMixing P C ρ Δx)
    (hMarg : ∀ i : Fin (m * K_eff), coordMarginal P i = π_ped)
    (r : Fin m) (P_iid : Law (Fin K_eff → S)) {Δ_ped : ℝ}
    (hPed : totalVariation (iid π_ped K_eff) P_iid ≤ Δ_ped) :
    CompositeBudget
      (subchainLaw P r)
      (iid π_ped K_eff)
      P_iid
      (argDeltaMixing C ρ Δx m K_eff)
      Δ_ped where
  tv_ld := algebraic_mixing_subchain_tv_iid_le P π_ped hMix hMarg r
  tv_ped := hPed

theorem argNonMarkovian_composite_confidence_set_sound {S Θ : Type*} [Fintype S] {m K_eff : ℕ}
    (P : Law (Fin (m * K_eff) → S)) (π_ped : Law S) {C ρ Δx : ℝ}
    (hMix : HasAlgebraicSeqMixing P C ρ Δx)
    (hMarg : ∀ i : Fin (m * K_eff), coordMarginal P i = π_ped)
    (r : Fin m) (P_iid : Law (Fin K_eff → S)) {Δ_ped α : ℝ}
    (hPed : totalVariation (iid π_ped K_eff) P_iid ≤ Δ_ped)
    (E : Θ → (Fin K_eff → S) → ℝ) (θ₀ : Θ)
    (hNonneg : ∀ x, 0 ≤ E θ₀ x)
    (hMean : rejection P_iid (E θ₀) ≤ 1)
    (hα : argDeltaMixing C ρ Δx m K_eff + Δ_ped < α) :
    1 - α ≤ probability (subchainLaw P r)
      (fun x => θ₀ ∈ possibilitySet E (α - (argDeltaMixing C ρ Δx m K_eff + Δ_ped)) x) :=
  correlated_confidence_set_soundness_composite_budget
    (argNonMarkovianCompositeBudget P π_ped hMix hMarg r P_iid hPed)
    E θ₀ hNonneg hMean hα

end NonMarkovianAlgebraicMixing

end Rhone.Statistics.ARG.SequentiallyMarkovBounds
