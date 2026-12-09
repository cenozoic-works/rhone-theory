module

public import Rhone.Coalescent.OverlappingGenerations.DiploidAdultOverlapVariance
public import Mathlib.Analysis.Real.Sqrt

/-! # Two moment modes for the intact-adult census step -/

@[expose] public section
noncomputable section

namespace Rhone.MarkovChain.DiploidAdultRetention
open Finset GlobalPartialReplacement

variable {N B : ℕ}

def H (g : Roster N) : ℝ := (∑ i, heterozygote (g i))/(N : ℝ)
def D (g : Roster N) : ℝ := 2*frequency g*(1-frequency g)

def beta (N B : ℕ) : ℝ := (B : ℝ)/N
def alpha (N B : ℕ) : ℝ := (B : ℝ)*(N-B)/(2*(N : ℝ)^2*(N-1))
def gamma (N B : ℕ) : ℝ := (B : ℝ)/(2*(N : ℝ)^2)
def delta (N B : ℕ) : ℝ := 1-2*alpha N B-gamma N B

theorem dose_square (a : Adult) : (dose a)^2 = 2*dose a-heterozygote a := by
  simp only [dose, Fin.sum_univ_two]
  cases h₀ : a 0 <;> cases h₁ : a 1 <;> norm_num [mark,heterozygote,h₀,h₁]

theorem dispersion_eq_modes (hN : 0 < N) (g : Roster N) :
    dispersion g = 2*D g-H g := by
  have h (i : Fin N) : (dose (g i)-2*frequency g)^2 =
      (2-4*frequency g)*dose (g i)-heterozygote (g i)+(2*frequency g)^2 := by
    rw [sub_sq,dose_square]
    ring
  unfold dispersion H D
  simp_rw [h,sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
  rw [sum_dose_frequency hN]
  have hpos : (N : ℝ) ≠ 0 := by positivity
  field_simp
  ring

theorem PH (hN : 0 < N) (hB : B ≤ N) (g : Roster N) :
    (adultChain hN hB).expect H g = (1-beta N B)*H g+beta N B*D g := by
  rw [expect_roster]
  have hH (s : Retained N B) (y : Newborns N B) :
      H (updateRoster hB g (s,y)) =
      (retainedDose (fun i => heterozygote (g i)) s+
        ∑ j, heterozygote (bornAdult g y j))/(N : ℝ) := by
    unfold H
    rw [update_score_sum hB g (s,y) heterozygote]
  simp_rw [hH,div_eq_mul_inv,iidExpect_mul_const',iidExpect_add,iidExpect_const _ (pool_sum hN),
    iidExpect_sum,born_heterozygote_mean hN,retainExpect_mul_const,retainExpect_add,
    retainExpect_const,retainedDose_mean hN,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  unfold H D beta
  rw [Nat.cast_sub hB]
  have hd : (N : ℝ) ≠ 0 := by positivity
  field_simp

theorem PD (hN : 1 < N) (hB : B ≤ N) (g : Roster N) :
    (adultChain (by omega : 0<N) hB).expect D g =
      alpha N B*H g+delta N B*D g := by
  let C := adultChain (by omega : 0<N) hB
  let x := frequency g
  have h (y : Roster N) : D y = D g+2*(1-2*x)*(frequency y-x)-2*(frequency y-x)^2 := by
    unfold D x
    ring
  have hE : C.expect D g = D g+2*(1-2*x)*(C.expect frequency g-x)-
      2*C.expect (fun y => (frequency y-x)^2) g := by
    simp only [FinChain.expect_apply]
    calc
      _ = ∑ y, C.P g y * (D g+2*(1-2*x)*(frequency y-x)-2*(frequency y-x)^2) :=
        sum_congr rfl fun y _ => by rw [h y]
      _ = _ := by
        let l (y : Roster N) := frequency y-x
        let k := 2*(1-2*x)
        change (∑ y, C.P g y*(D g+k*l y-2*(l y)^2)) = _
        have hL : (∑ y, C.P g y*l y) = (∑ y, C.P g y*frequency y)-x := by
          unfold l
          simp [mul_sub,sum_sub_distrib,← sum_mul,C.row_sum]
        have hf : (∑ y, C.P g y*(k*l y)) = k*∑ y, C.P g y*l y := by
          rw [mul_sum]
          exact sum_congr rfl fun y _ => by ring
        have hs : (∑ y, C.P g y*(2*(l y)^2)) = 2*∑ y, C.P g y*(l y)^2 := by
          rw [mul_sum]
          exact sum_congr rfl fun y _ => by ring
        simp only [mul_sub,mul_add,sum_sub_distrib,sum_add_distrib,hf,hs,hL,← sum_mul,C.row_sum,one_mul]
        unfold k l
        ring
  change C.expect D g = _
  rw [hE,adult_frequency_mean (by omega),adult_frequency_variance hN hB,dispersion_eq_modes (by omega)]
  unfold delta alpha gamma D x
  have hd : (N : ℝ) ≠ 0 := by positivity
  have hm : (N : ℝ)-1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hN.ne')
  field_simp
  ring

def modeRoot (a b d : ℝ) : ℝ :=
  (1-b+d+Real.sqrt ((1-b-d)^2+4*a*b))/2

theorem modeRoot_bounds {a b c d : ℝ}
    (ha : 0 ≤ a) (hb : 0 < b) (_hb' : b ≤ 1) (hc : 0 < c)
    (hd : 0 < d) (hdEq : d = 1-2*a-c) (hEdge : a=0 → b=1) :
    1-b < modeRoot a b d ∧ modeRoot a b d < 1 ∧
      (modeRoot a b d-(1-b))*(modeRoot a b d-d) = a*b := by
  let z := (1-b-d)^2+4*a*b
  have hz0 : 0 ≤ z := by unfold z; positivity
  have hz : Real.sqrt z ^2=z := Real.sq_sqrt hz0
  have hn := Real.sqrt_nonneg z
  have hgap : 0 < b*(a+c) := mul_pos hb (add_pos_of_nonneg_of_pos ha hc)
  have hs : Real.sqrt z < 1+b-d := by
    apply (sq_lt_sq₀ hn (by linarith)).mp
    rw [hz]
    unfold z
    nlinarith
  have hs' : 1-b-d < Real.sqrt z := by
    rcases eq_or_lt_of_le ha with he | he
    · rw [hEdge he.symm]
      linarith
    · by_cases hpos : 0 ≤ 1-b-d
      · apply (sq_lt_sq₀ hpos hn).mp
        rw [hz]
        unfold z
        nlinarith [mul_pos he hb]
      · linarith
  change 1-b < (1-b+d+Real.sqrt z)/2 ∧ (1-b+d+Real.sqrt z)/2 < 1 ∧ _
  refine ⟨by linarith,by linarith,?_⟩
  unfold modeRoot
  dsimp [z] at hz
  linear_combination hz / 4

end Rhone.MarkovChain.DiploidAdultRetention
