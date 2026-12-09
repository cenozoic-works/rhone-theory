module

public import Rhone.Coalescent.OverlappingGenerations.DiploidAdultRetentionMoments
public import Rhone.MarkovChain.SamplingLaws.FiniteIIDTwoTaggedExpectation

/-! # Whole-adult retention and random gamete pairing -/

@[expose] public section
noncomputable section

namespace Rhone.MarkovChain.DiploidAdultRetention
open Finset GlobalPartialReplacement

variable {N B : ℕ}

abbrev Adult := Fin 2 → Bool
abbrev Roster (N : ℕ) := Fin N → Adult
abbrev Gene (N : ℕ) := Fin N × Fin 2
abbrev Newborns (N B : ℕ) := Gene B → Gene N
abbrev AdultEvent (N B : ℕ) := Retained N B × Newborns N B

def mark (a : Bool) : ℝ := if a then 1 else 0

def dose (a : Adult) : ℝ := ∑ c, mark (a c)

def heterozygote (a : Adult) : ℝ := if a 0 ≠ a 1 then 1 else 0

def frequency (g : Roster N) : ℝ := (∑ i, dose (g i)) / (2*(N : ℝ))

def pool {N : ℕ} (_ : Gene N) : ℝ := (2*(N : ℝ))⁻¹

def donor (g : Roster N) (i : Gene N) : Bool := g i.1 i.2

theorem pool_sum (hN : 0 < N) : ∑ i : Gene N, pool i = 1 := by
  have hden : (2 * (N : ℝ)) ≠ 0 := by positivity
  unfold pool
  simp only [sum_const,card_univ,nsmul_eq_mul,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat]
  rw [mul_comm (N : ℝ) 2,mul_inv_cancel₀ hden]

theorem pool_frequency (g : Roster N) :
    ∑ i : Gene N, pool i * mark (donor g i) = frequency g := by
  simp [pool, donor, Fintype.sum_prod_type, ← mul_sum, frequency, dose, div_eq_mul_inv, mul_comm]

def bornAdult (g : Roster N) (y : Newborns N B) (i : Fin B) : Adult :=
  fun c => donor g (y (i,c))

def updateRoster (hB : B ≤ N) (g : Roster N) (e : AdultEvent N B) (i : Fin N) : Adult :=
  if h : i ∈ e.1.val then g i else
    bornAdult g e.2 (vacancies hB e.1 ⟨i, by simp [vacant,h]⟩)

def eventWeight (e : AdultEvent N B) : ℝ :=
  (Fintype.card (Retained N B) : ℝ)⁻¹ * ∏ i, pool (e.2 i)

theorem eventWeight_nonneg (e : AdultEvent N B) : 0 ≤ eventWeight e := by
  unfold eventWeight pool
  positivity

theorem eventWeight_sum (hN : 0 < N) : ∑ e : AdultEvent N B, eventWeight e = 1 := by
  have h : (Fintype.card (Retained N B) : ℝ) ≠ 0 := by
    exact_mod_cast (retain_card_pos (N:=N) (B:=B)).ne'
  rw [Fintype.sum_prod_type]
  simp only [eventWeight, ← mul_sum]
  have hdraw : (∑ y : Newborns N B, ∏ i, pool (y i)) = 1 := by
    simpa [iidExpect] using (iidExpect_const (I:=Gene B) pool (pool_sum hN) 1)
  simp [hdraw,nsmul_eq_mul,h]

def adultChain (hN : 0 < N) (hB : B ≤ N) : FinChain (Roster N) :=
  FinChain.ofWeightedUpdate eventWeight eventWeight_nonneg (eventWeight_sum hN) (updateRoster hB)

theorem expect_roster (hN : 0 < N) (hB : B ≤ N) (g : Roster N) (f : Roster N → ℝ) :
    (adultChain hN hB).expect f g =
      retainExpect (fun s => iidExpect pool (fun y => f (updateRoster hB g (s,y)))) := by
  unfold adultChain
  rw [FinChain.expect_ofWeightedUpdate, Fintype.sum_prod_type]
  simp only [eventWeight, mul_assoc, ← mul_sum]
  unfold retainExpect iidExpect
  rw [div_eq_mul_inv,mul_comm]

theorem update_score_sum (hB : B ≤ N) (g : Roster N) (e : AdultEvent N B) (f : Adult → ℝ) :
    (∑ i, f (updateRoster hB g e i)) =
      retainedDose (fun i => f (g i)) e.1 + ∑ j, f (bornAdult g e.2 j) := by
  have h := sum_filter_add_sum_filter_not (s := (univ : Finset (Fin N)))
    (p := fun i => i ∈ e.1.val) (f := fun i => f (updateRoster hB g e i))
  rw [← h]
  congr 1
  · rw [show (univ.filter fun i => i ∈ e.1.val) = e.1.val by ext i; simp]
    calc
      _ = ∑ i ∈ e.1.val, f (g i) := sum_congr rfl fun i hi => by simp [updateRoster,hi]
      _ = _ := by
        unfold retainedDose retainedIndicator
        simp only [ite_mul,one_mul,zero_mul]
        rw [← sum_filter]
        simp
  · rw [show (univ.filter fun i => i ∉ e.1.val) = vacant e.1 by ext i; simp [vacant]]
    rw [← sum_coe_sort]
    apply Fintype.sum_equiv (vacancies hB e.1)
    intro v
    have hi : v.val ∉ e.1.val := (mem_sdiff.mp v.property).2
    simp [updateRoster,hi]

def birthDose (g : Roster N) (y : Newborns N B) : ℝ :=
  ∑ i, mark (donor g (y i))

theorem birthDose_paired (g : Roster N) (y : Newborns N B) :
    birthDose g y = ∑ i, dose (bornAdult g y i) := by
  rw [birthDose,Fintype.sum_prod_type]
  rfl

theorem iid_gene_entry (hN : 0 < N) (g : Roster N) (i : Gene B) :
    iidExpect pool (fun y : Newborns N B => mark (donor g (y i))) = frequency g := by
  have z : Gene N := (⟨0,hN⟩,0)
  simpa [iidExpect_const _ (pool_sum hN),pool_frequency] using
    (iidExpect_mul_tagged_update pool (fun z => mark (donor g z)) (pool_sum hN) i z (fun _ => 1))

theorem iid_gene_pair (hN : 0 < N) (g : Roster N) (i j : Gene B) (hij : i ≠ j) :
    iidExpect pool (fun y : Newborns N B => mark (donor g (y i))*mark (donor g (y j))) =
      (frequency g)^2 := by
  have z : Gene N := (⟨0,hN⟩,0)
  simpa [iidExpect_const _ (pool_sum hN),pool_frequency] using
    (iidExpect_mul_two_tagged_update pool (fun z => mark (donor g z)) (pool_sum hN) i j hij z (fun _ => 1))

theorem birthDose_mean (hN : 0 < N) (g : Roster N) :
    iidExpect (I:=Gene B) pool (birthDose g) = 2*(B : ℝ)*frequency g := by
  unfold birthDose
  rw [iidExpect_sum]
  simp_rw [iid_gene_entry hN]
  simp [nsmul_eq_mul,Fintype.card_prod,mul_comm]

theorem born_heterozygote_mean (hN : 0 < N) (g : Roster N) (i : Fin B) :
    iidExpect pool (fun y : Newborns N B => heterozygote (bornAdult g y i)) =
      2*frequency g*(1-frequency g) := by
  have h (y : Newborns N B) :
      heterozygote (bornAdult g y i) = mark (donor g (y (i,0))) + mark (donor g (y (i,1))) -
        2*(mark (donor g (y (i,0)))*mark (donor g (y (i,1)))) := by
    cases e₀ : donor g (y (i,0)) <;> cases e₁ : donor g (y (i,1)) <;>
      norm_num [heterozygote,bornAdult,mark,e₀,e₁]
  simp_rw [h,iidExpect_sub,iidExpect_add,iidExpect_const_mul,iid_gene_entry hN]
  have hne : ((i,0) : Gene B) ≠ (i,1) :=
    fun he => (by decide : (0 : Fin 2) ≠ 1) (congrArg Prod.snd he)
  rw [iid_gene_pair hN g _ _ hne]
  ring

theorem birthDose_second (hN : 0 < N) (g : Roster N) :
    iidExpect (I:=Gene B) pool (fun y => (birthDose g y)^2) =
      (2*(B : ℝ)*frequency g)^2+2*(B : ℝ)*frequency g*(1-frequency g) := by
  let z (i : Gene B) (y : Newborns N B) := mark (donor g (y i))
  let x := frequency g
  have hpair (i j : Gene B) : iidExpect pool (fun y => z i y*z j y) =
      x^2 + if i=j then x-x^2 else 0 := by
    by_cases hij : i=j
    · subst j
      have hz (y : Newborns N B) : z i y*z i y = z i y := by
        cases he : donor g (y i) <;> simp [z,mark,he]
      simp_rw [hz]
      change iidExpect pool (fun y : Newborns N B => mark (donor g (y i))) = _
      rw [iid_gene_entry hN]
      simp [x]
    · change iidExpect pool (fun y : Newborns N B => mark (donor g (y i))*mark (donor g (y j))) = _
      rw [iid_gene_pair hN g i j hij]
      simp [hij,x]
  have hsum (y : Newborns N B) : (birthDose g y)^2 = ∑ i, ∑ j, z i y*z j y := by
    unfold birthDose
    rw [pow_two,sum_mul]
    simp_rw [mul_sum]
    rfl
  simp_rw [hsum,iidExpect_sum,hpair,sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,
    Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat]
  simp [x,nsmul_eq_mul,Fintype.card_prod]
  ring

end Rhone.MarkovChain.DiploidAdultRetention
