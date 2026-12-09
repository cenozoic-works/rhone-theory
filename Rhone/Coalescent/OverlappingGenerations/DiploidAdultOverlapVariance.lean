module

public import Rhone.Coalescent.OverlappingGenerations.DiploidAdultOverlap

/-! # The exact conditional dosage variance under adult partial replacement -/

@[expose] public section
noncomputable section

namespace Rhone.MarkovChain.DiploidAdultRetention
open Finset GlobalPartialReplacement

variable {N B : ℕ}

def dispersion (g : Roster N) : ℝ :=
  (∑ i, (dose (g i)-2*frequency g)^2)/(N : ℝ)

theorem sum_dose_frequency (hN : 0 < N) (g : Roster N) :
    (∑ i, dose (g i)) = 2*(N : ℝ)*frequency g := by
  have hd : 2*(N : ℝ) ≠ 0 := by positivity
  unfold frequency
  field_simp

theorem iidExpect_mul_const' (q : Gene N → ℝ) (f : Newborns N B → ℝ) (a : ℝ) :
    iidExpect q (fun y => f y*a) = iidExpect q f*a := by
  simpa only [mul_comm] using (iidExpect_const_mul q f a)

theorem newborn_center_mean (hN : 0 < N) (g : Roster N) :
    iidExpect (I:=Gene B) pool (fun y => birthDose g y-2*(B : ℝ)*frequency g) = 0 := by
  rw [iidExpect_sub,birthDose_mean hN,iidExpect_const _ (pool_sum hN),sub_self]

theorem newborn_center_second (hN : 0 < N) (g : Roster N) :
    iidExpect (I:=Gene B) pool (fun y => (birthDose g y-2*(B : ℝ)*frequency g)^2) =
      2*(B : ℝ)*frequency g*(1-frequency g) := by
  let c := 2*(B : ℝ)*frequency g
  change iidExpect pool (fun y : Newborns N B => (birthDose g y-c)^2) = _
  have h (y : Newborns N B) :
      (birthDose g y-c)^2 = (birthDose g y)^2-2*c*birthDose g y+c^2 := by ring
  simp_rw [h,iidExpect_add,iidExpect_sub,iidExpect_const_mul,birthDose_mean hN,
    iidExpect_const _ (pool_sum hN),birthDose_second hN]
  unfold c
  ring

theorem retainedDose_center (g : Fin N → ℝ) (c : ℝ) (s : Retained N B) :
    retainedDose (fun i => g i-c) s = retainedDose g s-((N-B : ℕ) : ℝ)*c := by
  unfold retainedDose
  simp_rw [mul_sub,sum_sub_distrib,← sum_mul,retainedIndicator_sum]

theorem retained_center_second (hN : 1 < N) (hB : B ≤ N) (g : Roster N) :
    retainExpect (B:=B) (fun s => (retainedDose (fun i => dose (g i)-2*frequency g) s)^2) =
      (B : ℝ)*(N-B)/(N-1)*dispersion g := by
  have hsum : ∑ i, (dose (g i)-2*frequency g) = 0 := by
    rw [sum_sub_distrib,sum_dose_frequency (by omega),sum_const,card_univ,
      Fintype.card_fin,nsmul_eq_mul]
    ring
  rw [retainedDose_second hN]
  rw [hsum]
  simp only [zero_pow (by decide : (2 : ℕ) ≠ 0),mul_zero,zero_add]
  rw [Nat.cast_sub hB]
  unfold dispersion
  have hn : (N : ℝ) ≠ 0 := by positivity
  have hm : (N : ℝ)-1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hN.ne')
  field_simp
  ring

theorem update_totalDose (hB : B ≤ N) (g : Roster N) (s : Retained N B) (y : Newborns N B) :
    (∑ i, dose (updateRoster hB g (s,y) i)) = retainedDose (fun i => dose (g i)) s+birthDose g y := by
  rw [update_score_sum hB g (s,y) dose,birthDose_paired]

theorem adult_frequency_mean (hN : 0 < N) (hB : B ≤ N) (g : Roster N) :
    (adultChain hN hB).expect frequency g = frequency g := by
  rw [expect_roster]
  have hF (s : Retained N B) (y : Newborns N B) :
      frequency (updateRoster hB g (s,y)) =
        (retainedDose (fun i => dose (g i)) s + birthDose g y)/(2*(N : ℝ)) := by
    unfold frequency
    rw [update_totalDose]
  simp_rw [hF, div_eq_mul_inv]
  simp_rw [iidExpect_mul_const',iidExpect_add,iidExpect_const _ (pool_sum hN),birthDose_mean hN,
    retainExpect_mul_const,retainExpect_add,retainExpect_const,retainedDose_mean hN]
  rw [sum_dose_frequency hN,Nat.cast_sub hB]
  have hd : (N : ℝ) ≠ 0 := by positivity
  field_simp
  ring

theorem adult_frequency_variance (hN : 1 < N) (hB : B ≤ N) (g : Roster N) :
    (adultChain (by omega : 0<N) hB).expect (fun g' => (frequency g'-frequency g)^2) g =
      ((B : ℝ)*(N-B)/(N-1)*dispersion g+2*(B : ℝ)*frequency g*(1-frequency g)) /
        (4*(N : ℝ)^2) := by
  let x := frequency g
  let u (s : Retained N B) := retainedDose (fun i => dose (g i)-2*x) s
  let v (y : Newborns N B) := birthDose g y-2*(B : ℝ)*x
  have hsplit (s : Retained N B) (y : Newborns N B) :
      (frequency (updateRoster hB g (s,y))-x)^2 = (u s+v y)^2*(4*(N : ℝ)^2)⁻¹ := by
    unfold u v
    change (((∑ i, dose (updateRoster hB g (s,y) i))/(2*(N : ℝ)))-x)^2 = _
    rw [update_totalDose,retainedDose_center,Nat.cast_sub hB]
    have hd : (N : ℝ) ≠ 0 := by positivity
    field_simp
    ring
  have hinner (s : Retained N B) :
      iidExpect pool (fun y : Newborns N B => (u s+v y)^2) =
        (u s)^2+2*(B : ℝ)*x*(1-x) := by
    have he (y : Newborns N B) : (u s+v y)^2 = (u s)^2+2*u s*v y+(v y)^2 := by ring
    simp_rw [he,iidExpect_add,iidExpect_const_mul,iidExpect_const _ (pool_sum (by omega : 0<N))]
    unfold v x
    rw [newborn_center_mean (by omega),newborn_center_second (by omega)]
    ring
  rw [expect_roster]
  simp_rw [show frequency g = x from rfl,hsplit,iidExpect_mul_const',hinner,
    retainExpect_mul_const,retainExpect_add,retainExpect_const]
  unfold u x
  rw [retained_center_second hN hB]
  simp only [div_eq_mul_inv]

end Rhone.MarkovChain.DiploidAdultRetention
