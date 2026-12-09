module

public import Rhone.Coalescent.OverlappingGenerations.DiploidAdultOverlapPerron
public import Rhone.Coalescent.OverlappingGenerations.DiploidAdultCountLumping
public import Rhone.Coalescent.OverlappingGenerations.GlobalPartialReplacementAbsorption
public import Rhone.MarkovChain.JumpProcesses.FiniteChainAbsorptionSpecs

/-! # Fixation and absorption for neutral intact-adult partial replacement -/

@[expose] public section
noncomputable section

namespace Rhone.MarkovChain.DiploidAdultRetention
open Finset MeasureTheory GlobalPartialReplacement

variable {N B : ℕ}

def monochrome (a : Bool) : Roster N := fun _ _ => a

def monoCount (a : Bool) : GenotypeCount N := count (monochrome a)

def alleleRank (c : GenotypeCount N) : ℕ := ∑ k, c.val k*k.val

theorem rank_eq_frequency (hN : 0 < N) (c : GenotypeCount N) :
    ((alleleRank c : ℕ) : ℝ) = 2*(N : ℝ)*countFreq c := by
  unfold countFreq alleleRank
  push_cast
  have hd : 2*(N : ℝ) ≠ 0 := by positivity
  field_simp

theorem donor_zero_of_frequency_zero (hN : 0 < N) (g : Roster N) (hx : frequency g = 0) :
    ∀ i : Gene N, donor g i = false := by
  have hs : ∑ i : Gene N, mark (donor g i) = 0 := by
    rw [Fintype.sum_prod_type]
    change (∑ i, dose (g i)) = 0
    rw [sum_dose_frequency hN,hx,mul_zero]
  have hpos (i : Gene N) : 0 ≤ mark (donor g i) := by cases donor g i <;> norm_num [mark]
  intro i
  have he := (sum_eq_zero_iff_of_nonneg (fun i _ => hpos i)).mp hs i (mem_univ i)
  cases hc : donor g i <;> simp_all [mark]

theorem donor_true_of_frequency_one (hN : 0 < N) (g : Roster N) (hx : frequency g = 1) :
    ∀ i : Gene N, donor g i = true := by
  have hs : ∑ i : Gene N, (1-mark (donor g i)) = 0 := by
    rw [sum_sub_distrib]
    have hd : ∑ i : Gene N, mark (donor g i) = 2*(N : ℝ) := by
      rw [Fintype.sum_prod_type]
      change (∑ i, dose (g i)) = _
      rw [sum_dose_frequency hN,hx,mul_one]
    simp [hd,Fintype.card_prod,nsmul_eq_mul,Nat.cast_mul,mul_comm]
  have hpos (i : Gene N) : 0 ≤ 1-mark (donor g i) := by cases donor g i <;> norm_num [mark]
  intro i
  have he := (sum_eq_zero_iff_of_nonneg (fun i _ => hpos i)).mp hs i (mem_univ i)
  cases hc : donor g i <;> simp_all [mark]

theorem monoFreq (hN : 0 < N) (a : Bool) : countFreq (monoCount a : GenotypeCount N) = mark a := by
  rw [monoCount,countFreq_eq]
  unfold frequency dose monochrome
  have hn : (N : ℝ) ≠ 0 := by positivity
  cases a <;> simp [mark,nsmul_eq_mul,mul_comm,hn]

theorem count_boundary (hN : 0 < N) (c : GenotypeCount N) :
    (countFreq c = 0 ↔ c = monoCount false) ∧ (countFreq c = 1 ↔ c = monoCount true) := by
  constructor
  · constructor
    · intro h
      rw [← count_representative c,countFreq_eq] at h
      have Hg : representative c = monochrome false := funext fun i => funext fun j =>
        donor_zero_of_frequency_zero hN _ h (i,j)
      rw [← count_representative c,Hg]
      rfl
    · rintro rfl
      exact monoFreq hN false
  · constructor
    · intro h
      rw [← count_representative c,countFreq_eq] at h
      have Hg : representative c = monochrome true := funext fun i => funext fun j =>
        donor_true_of_frequency_one hN _ h (i,j)
      rw [← count_representative c,Hg]
      rfl
    · rintro rfl
      exact monoFreq hN true

theorem representative_monochrome (hN : 0 < N) (a : Bool) :
    representative (monoCount a : GenotypeCount N) = monochrome a := by
  have h := monoFreq hN a
  rw [← count_representative (monoCount a),countFreq_eq] at h
  cases a
  · exact funext fun i => funext fun j => donor_zero_of_frequency_zero hN _ h (i,j)
  · exact funext fun i => funext fun j => donor_true_of_frequency_one hN _ h (i,j)

theorem mono_absorbing (hN : 0 < N) (hB : B ≤ N) (a : Bool) :
    (genotypeChain hN hB).IsAbsorbing (monoCount a) := by
  have h (e : AdultEvent N B) : count (updateRoster hB (representative (monoCount a)) e) = monoCount a := by
    rw [representative_monochrome hN]
    congr 1
    funext i j
    by_cases hi : i ∈ e.1.val <;> simp [updateRoster,hi,monochrome,bornAdult,donor]
  change (∑ e : AdultEvent N B, eventWeight e *
    (if count (updateRoster hB (representative (monoCount a)) e) = monoCount a then 1 else 0)) = 1
  simp only [h,ite_true,mul_one]
  exact eventWeight_sum hN

theorem eventWeight_positive (hN : 0 < N) (e : AdultEvent N B) : 0 < eventWeight e := by
  have hR := retain_card_pos (N:=N) (B:=B)
  unfold eventWeight pool
  positivity

theorem genotype_transition_positive (hN : 0 < N) (hB : B ≤ N)
    (c : GenotypeCount N) (e : AdultEvent N B) :
    0 < (genotypeChain hN hB).P c (count (updateRoster hB (representative c) e)) := by
  change 0 < ∑ f : AdultEvent N B, eventWeight f *
    (if count (updateRoster hB (representative c) f) = count (updateRoster hB (representative c) e) then 1 else 0)
  apply sum_pos' (fun f _ => mul_nonneg (eventWeight_nonneg f) (by split_ifs <;> norm_num))
  refine ⟨e, mem_univ _, ?_⟩
  simpa using eventWeight_positive hN e

theorem genotype_rank_drop (hN : 0 < N) (hB : B ≤ N) (hB₀ : 0 < B)
    (c : GenotypeCount N) (hpoly : isPolymorphic c) :
    ∃ c', 0 < (genotypeChain hN hB).P c c' ∧ alleleRank c' < alleleRank c := by
  let g := representative c
  have hx : 0 < frequency g ∧ frequency g < 1 := by
    have h := hpoly
    unfold isPolymorphic at h
    rw [← count_representative c,countFreq_eq] at h
    exact h
  have hnon (i : Fin N) : 0 ≤ dose (g i) := by
    unfold dose
    exact sum_nonneg fun j _ => by unfold mark; split_ifs <;> norm_num
  have hS : 0 < ∑ i, dose (g i) := by
    rw [sum_dose_frequency hN]
    exact mul_pos (by positivity) hx.1
  obtain ⟨i,_,hi⟩ := (sum_pos_iff_of_nonneg fun i _ => hnon i).mp hS
  have hz : ∃ z : Gene N, donor g z = false := by
    by_contra hh
    have hAll (z : Gene N) : donor g z = true := by
      cases he : donor g z
      · exact (hh ⟨z,he⟩).elim
      · rfl
    have hAll₂ (i : Fin N) : dose (g i) = 2 := by
      unfold dose
      have hh (j : Fin 2) : g i j = true := hAll (i,j)
      simp [hh,mark,nsmul_eq_mul]
    have he := sum_dose_frequency hN g
    simp [hAll₂,nsmul_eq_mul] at he
    have hneg : 0 < (2*(N : ℝ))*(1-frequency g) :=
      mul_pos (by positivity) (sub_pos.mpr hx.2)
    nlinarith
  obtain ⟨z,hz⟩ := hz
  have hS' : (univ.erase i).powersetCard (N-B) |>.Nonempty := by
    rw [← card_pos, card_powersetCard, card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin]
    exact Nat.choose_pos (by omega)
  obtain ⟨ss,hss⟩ := hS'
  have hsub := (mem_powersetCard.mp hss).1
  have hi' : i ∉ ss := fun hi => (ne_of_mem_erase (hsub hi)) rfl
  let s : Retained N B := ⟨ss,mem_powersetCard.mpr ⟨subset_univ _,(mem_powersetCard.mp hss).2⟩⟩
  let y : Newborns N B := fun _ => z
  let e : AdultEvent N B := (s,y)
  let c' := count (updateRoster hB g e)
  have hp : 0 < (genotypeChain hN hB).P c c' := genotype_transition_positive hN hB c e
  refine ⟨c',hp,?_⟩
  have hborn : birthDose g y=0 := by simp [birthDose,y,hz,mark]
  have hret : retainedDose (fun i => dose (g i)) s < ∑ j, dose (g j) := by
    unfold retainedDose
    apply sum_lt_sum
    · intro k _
      by_cases hmem : k ∈ s.val <;> simp [retainedIndicator,hmem,hnon]
    · exact ⟨i,mem_univ _,by simpa [retainedIndicator,s,hi'] using hi⟩
  have hsum := update_totalDose hB g s y
  rw [hborn,add_zero] at hsum
  have ha (g' : Roster N) : ((alleleRank (count g') : ℕ) : ℝ) = ∑ i, dose (g' i) := by
    rw [rank_eq_frequency hN,countFreq_eq,← sum_dose_frequency hN]
  have hc_eq : count g = c := count_representative _
  have hlt : ((alleleRank (count (updateRoster hB g (s,y))) : ℕ) : ℝ) < (alleleRank c : ℝ) := by
    rw [← hc_eq,ha,ha,hsum]
    exact hret
  exact_mod_cast hlt

def fixSet (N : ℕ) : Finset (GenotypeCount N) := {monoCount true}
def lossSet (N : ℕ) : Finset (GenotypeCount N) := {monoCount false}

theorem mono_distinct (hN : 0 < N) : (monoCount true : GenotypeCount N) ≠ monoCount false := by
  intro he
  have hh := congrArg countFreq he
  rw [monoFreq hN,monoFreq hN] at hh
  norm_num [mark] at hh

theorem genotype_reaches_boundary (hN : 0 < N) (hB : B ≤ N) (hB₀ : 0 < B) :
    (genotypeChain hN hB).Reaches (fixSet N ∪ lossSet N) := by
  apply FinChain.reaches_of_rank _ _ alleleRank
  intro c hc
  apply genotype_rank_drop hN hB hB₀ c
  have h := countFreq_bounds hN c
  have h0 : countFreq c ≠ 0 := by
    intro he
    apply hc
    simp [lossSet,(count_boundary hN c).1.mp he]
  have h1 : countFreq c ≠ 1 := by
    intro he
    apply hc
    simp [fixSet,(count_boundary hN c).2.mp he]
  exact ⟨lt_of_le_of_ne h.1 h0.symm,lt_of_le_of_ne h.2 h1⟩

theorem genotype_fixed_absorbing (hN : 0 < N) (hB : B ≤ N) :
    (genotypeChain hN hB).IsAbsorbingSet (fixSet N) :=
  fun _ hc => (mem_singleton.mp hc) ▸ mono_absorbing hN hB true

theorem genotype_loss_absorbing (hN : 0 < N) (hB : B ≤ N) :
    (genotypeChain hN hB).IsAbsorbingSet (lossSet N) :=
  fun _ hc => (mem_singleton.mp hc) ▸ mono_absorbing hN hB false

theorem genotype_boundary_absorbing (hN : 0 < N) (hB : B ≤ N) :
    (genotypeChain hN hB).IsAbsorbingSet (fixSet N ∪ lossSet N) := by
  intro c hc
  rcases mem_union.mp hc with h|h
  · exact genotype_fixed_absorbing hN hB c h
  · exact genotype_loss_absorbing hN hB c h

theorem genotype_frequency_harmonic (hN : 0 < N) (hB : B ≤ N) :
    (genotypeChain hN hB).IsHarmonic countFreq := by
  funext c
  rw [genotype_expect]
  have hEq : countFreq ∘ count = (frequency : Roster N → ℝ) := funext countFreq_eq
  rw [hEq,adult_frequency_mean hN hB,← countFreq_eq,count_representative]

instance : MeasurableSpace (GenotypeCount N) := ⊤
instance : DiscreteMeasurableSpace (GenotypeCount N) := ⟨fun _ => trivial⟩

theorem adult_overlap_fixation_spec (hN : 0 < N) (hB : B ≤ N) (hB₀ : 0 < B) :
    FixationProbSpec (genotypeChain hN hB) (fixSet N) (lossSet N) := by
  apply finchain_fixation_prob (genotype_fixed_absorbing hN hB) (genotype_loss_absorbing hN hB)
  · unfold fixSet lossSet
    simpa using mono_distinct hN
  · exact genotype_reaches_boundary hN hB hB₀

theorem adult_overlap_fixation_frequency (hN : 0 < N) (hB : B ≤ N) (hB₀ : 0 < B)
    (c : GenotypeCount N) :
    ((genotypeChain hN hB).pathLaw c).real {ω | ∃ n, ω n ∈ fixSet N} = countFreq c := by
  have h := adult_overlap_fixation_spec hN hB hB₀
  have hsol : IsFixationSolution (genotypeChain hN hB) (fixSet N) (lossSet N) countFreq := by
    refine ⟨genotype_frequency_harmonic hN hB,?_,?_⟩
    · intro c hc
      rw [mem_singleton.mp hc,monoFreq hN]
      rfl
    · intro c hc
      rw [mem_singleton.mp hc,monoFreq hN]
      rfl
  rw [h.1 c,← h.2.2 _ hsol]

theorem adult_overlap_mean_absorption (hN : 0 < N) (hB : B ≤ N) (hB₀ : 0 < B) :
    MeanTimeSpec (genotypeChain hN hB) (fixSet N ∪ lossSet N) :=
  finchain_mean_time (genotype_boundary_absorbing hN hB) (genotype_reaches_boundary hN hB hB₀)

theorem adult_overlap_absorption_variance (hN : 0 < N) (hB : B ≤ N) (hB₀ : 0 < B) :
    VarianceSpec (genotypeChain hN hB) (fixSet N ∪ lossSet N) :=
  finchain_variance (genotype_boundary_absorbing hN hB) (genotype_reaches_boundary hN hB hB₀)

theorem adult_overlap_conditional_fixation (hN : 0 < N) (hB : B ≤ N) (hB₀ : 0 < B) :
    ConditionalTimeSpec (genotypeChain hN hB) (fixSet N) (lossSet N) :=
  finchain_conditional_time (genotype_fixed_absorbing hN hB) (genotype_loss_absorbing hN hB)
    (genotype_reaches_boundary hN hB hB₀)

theorem diploid_copy_overlap_fixation (hN : 0 < N) (hB : B ≤ N) (hB₀ : 0 < B) :
    FixationProbSpec
      (GlobalPartialReplacement.model (M:=2*N) (B:=2*B) (by omega) (by omega)).countChain
      {Fin.last (2*N)} {0} :=
  partialReplacement_fixation_spec (by omega) ⟨by omega,by omega⟩

theorem diploid_copy_overlap_mean_absorption (hN : 0 < N) (hB : B ≤ N) (hB₀ : 0 < B) :
    MeanTimeSpec
      (GlobalPartialReplacement.model (M:=2*N) (B:=2*B) (by omega) (by omega)).countChain
      (fixationBoundary (2*N)) :=
  partialReplacement_mean_absorption_spec (by omega) ⟨by omega,by omega⟩

end Rhone.MarkovChain.DiploidAdultRetention
