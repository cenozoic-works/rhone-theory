module

public import Rhone.Coalescent.OverlappingGenerations.DiploidAdultGenotypeCount
public import Rhone.MarkovChain.Lumping
public import Mathlib.Logic.Equiv.Sum

/-! # Genotype counts are a strong lumping of the actual adult roster chain -/

@[expose] public section
noncomputable section

namespace Rhone.MarkovChain.DiploidAdultRetention
open Finset GlobalPartialReplacement

variable {N B : ℕ}

private theorem equiv_of_fibres {A C : Type*} [Fintype A] [DecidableEq C]
    (f g : A → C) (h : ∀ c, (univ.filter fun a => f a = c).card = (univ.filter fun a => g a = c).card) :
    ∃ σ : Equiv.Perm A, ∀ a, g (σ a) = f a := by
  classical
  let η (c : C) : {a // f a = c} ≃ {a // g a = c} :=
    Fintype.equivOfCardEq (by rw [Fintype.card_subtype,Fintype.card_subtype,h])
  let σ := (Equiv.sigmaFiberEquiv f).symm.trans
    ((Equiv.sigmaCongrRight η).trans (Equiv.sigmaFiberEquiv g))
  exact ⟨σ,fun a => (η (f a) ⟨a,rfl⟩).property⟩

theorem histogram_as_score (g : Roster N) (k : Fin 3) :
    (histogram g k : ℝ) = ∑ i, if genotype (g i)=k then (1 : ℝ) else 0 := by
  simp [histogram]

private theorem donor_true_as_dose (g : Roster N) :
    ((univ.filter fun i : Gene N => donor g i=true).card : ℝ) = ∑ i, dose (g i) := by
  calc
    _ = ∑ i : Gene N, mark (donor g i) := by simp [mark]
    _ = _ := by rw [Fintype.sum_prod_type]; rfl

theorem same_histogram_relabels (hN : 0 < N) (g h : Roster N) (he : count g=count h) :
    (∃ σ : Equiv.Perm (Fin N), ∀ i, genotype (h (σ i))=genotype (g i)) ∧
    (∃ τ : Equiv.Perm (Gene N), ∀ i, donor h (τ i)=donor g i) := by
  refine ⟨equiv_of_fibres (fun i => genotype (g i)) (fun i => genotype (h i)) ?_,?_⟩
  · intro k
    change histogram g k = histogram h k
    exact congrArg (fun (c : GenotypeCount N) => c.val k) he
  apply equiv_of_fibres
  have hX : frequency g=frequency h := by rw [← countFreq_eq,he,countFreq_eq]
  have hA : (univ.filter fun i : Gene N => donor g i=true).card =
      (univ.filter fun i : Gene N => donor h i=true).card := by
    apply Nat.cast_injective (R:=ℝ)
    rw [donor_true_as_dose,donor_true_as_dose,sum_dose_frequency hN,sum_dose_frequency hN,hX]
  intro c
  cases c with
  | true => exact hA
  | false =>
    have hcomp (g : Roster N) := card_filter_add_card_filter_not
      (s := (univ : Finset (Gene N))) (fun i => donor g i=true)
    have h₁ := hcomp g
    have h₂ := hcomp h
    simp only [Bool.not_eq_true] at h₁ h₂
    omega

def eventReassign (σ : Equiv.Perm (Fin N)) (τ : Equiv.Perm (Gene N)) :
    AdultEvent N B ≃ AdultEvent N B :=
  (reassignRetained σ).prodCongr (Equiv.piCongrRight fun _ => τ)

theorem update_count_reassigned (hB : B ≤ N) (g h : Roster N)
    (σ : Equiv.Perm (Fin N)) (τ : Equiv.Perm (Gene N))
    (hσ : ∀ i, genotype (h (σ i))=genotype (g i))
    (hτ : ∀ i, donor h (τ i)=donor g i) (e : AdultEvent N B) :
    count (updateRoster hB g e) = count (updateRoster hB h (eventReassign σ τ e)) := by
  apply Subtype.ext
  funext k
  change histogram _ k = histogram _ k
  apply Nat.cast_injective (R:=ℝ)
  rw [histogram_as_score,histogram_as_score]
  let score (a : Adult) : ℝ := if genotype a=k then 1 else 0
  change (∑ i, score (updateRoster hB g e i)) = ∑ i, score (updateRoster hB h (eventReassign σ τ e) i)
  rw [update_score_sum,update_score_sum]
  congr 1
  · unfold retainedDose
    apply Fintype.sum_equiv σ
    intro i
    change retainedIndicator e.1 i * score (g i) =
      retainedIndicator (reassignRetained σ e.1) (σ i) * score (h (σ i))
    rw [retainedIndicator_reassign]
    simp [score,hσ i]
  · apply sum_congr rfl
    intro j _
    congr 1
    funext c
    change donor g (e.2 (j,c)) = donor h (τ (e.2 (j,c)))
    exact (hτ _).symm

theorem genotype_independent_row (hN : 0 < N) (hB : B ≤ N) (g h : Roster N)
    (he : count g=count h) (f : GenotypeCount N → ℝ) :
    (adultChain hN hB).expect (f ∘ count) g = (adultChain hN hB).expect (f ∘ count) h := by
  obtain ⟨⟨σ,hσ⟩,⟨τ,hτ⟩⟩ := same_histogram_relabels hN g h he
  unfold adultChain
  rw [FinChain.expect_ofWeightedUpdate,FinChain.expect_ofWeightedUpdate]
  apply Fintype.sum_equiv (eventReassign σ τ)
  intro e
  simp [eventWeight,pool,update_count_reassigned hB g h σ τ hσ hτ e]

theorem adult_count_lumps (hN : 0 < N) (hB : B ≤ N) :
    (adultChain hN hB).Lumps count (genotypeChain hN hB) := by
  intro g k
  have h := genotype_independent_row hN hB g (representative (count g))
    (count_representative _).symm (fun c => if c=k then 1 else 0)
  rw [← genotype_expect] at h
  simp only [FinChain.expect_apply,Function.comp_apply,mul_ite,mul_one,mul_zero] at h
  rw [← sum_filter, sum_ite_eq'] at h
  simpa using h

end Rhone.MarkovChain.DiploidAdultRetention
