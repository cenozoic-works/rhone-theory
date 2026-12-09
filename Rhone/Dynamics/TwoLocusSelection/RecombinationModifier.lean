module

public import Rhone.Dynamics.TwoLocusSelection.LewontinKojima
public import Rhone.Dynamics.SelectedMeiosisBridge
public import Mathlib.Analysis.Calculus.Deriv.Inv

@[expose] public section
noncomputable section
namespace Rhone.Dynamics.RecombinationModifier
open SelectedMeiosis LewontinKojima TwoLocusSelection Finset Filter
open scoped Topology

def crossed (i j : Fin 4) : Fin 4 :=
  ⟨2*(i.val/2)+j.val%2, by have hi := i.isLt; omega⟩

def taggedTransmission (r : ℝ) (i j k : Fin 4) : ℝ :=
  (if i = k then 1-r else 0) + (if crossed i j = k then r else 0)

theorem tagged_mean_eq_meiosis (r : ℝ) (i j k : Fin 4) :
    (taggedTransmission r i j k+taggedTransmission r j i k)/2 = transmission r i j k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    norm_num [taggedTransmission, crossed, transmission, jointTransmission, firstAllele,
      secondAllele] <;> ring

def birthMass (W : Fin 4 → Fin 4 → ℝ) (r : ℝ)
    (x y : Fin 4 → ℝ) (k : Fin 4) : ℝ :=
  ∑ i, ∑ j, x i*y j*W i j*taggedTransmission r i j k

def totalGametes (x y : Fin 4 → ℝ) (i : Fin 4) : ℝ := x i+y i

def rareStep (W : Fin 4 → Fin 4 → ℝ) (rH rM : ℝ)
    (y x : Fin 4 → ℝ) (k : Fin 4) : ℝ :=
  (birthMass W rH x y k+birthMass W rM x x k)/selectionMass (totalGametes y x) W

def residentStep (W : Fin 4 → Fin 4 → ℝ) (rR rH : ℝ)
    (y x : Fin 4 → ℝ) (k : Fin 4) : ℝ :=
  (birthMass W rR y y k+birthMass W rH y x k)/selectionMass (totalGametes y x) W

def rareLinear (W : Fin 4 → Fin 4 → ℝ) (rH : ℝ)
    (p z : Fin 4 → ℝ) (k : Fin 4) : ℝ :=
  birthMass W rH z p k / selectionMass p W

private theorem birthMass_scale (W : Fin 4 → Fin 4 → ℝ) (r u v : ℝ)
    (x y : Fin 4 → ℝ) (k : Fin 4) :
    birthMass W r (fun i => u*x i) (fun i => v*y i) k = u*v*birthMass W r x y k := by
  unfold birthMass
  simp only [mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

theorem hasDerivAt_rareStep (W : Fin 4 → Fin 4 → ℝ) (rH rM : ℝ)
    (p z : Fin 4 → ℝ) (k : Fin 4) (hM : selectionMass p W ≠ 0) :
    HasDerivAt (fun e : ℝ => rareStep W rH rM (fun i => (1-e)*p i) (fun i => e*z i) k)
      (rareLinear W rH p z k) 0 := by
  let m (e : ℝ) := selectionMass (totalGametes (fun i => (1-e)*p i) (fun i => e*z i)) W
  have hm0 : m 0 = selectionMass p W := by simp [m, selectionMass, totalGametes]
  have hdiff : Differentiable ℝ m := by unfold m selectionMass totalGametes; fun_prop
  let c (e : ℝ) := ((1-e)*birthMass W rH z p k+e*birthMass W rM z z k)/m e
  have hC : DifferentiableAt ℝ c 0 := by
    unfold c
    apply DifferentiableAt.div _ hdiff.differentiableAt (hm0 ▸ hM)
    fun_prop
  have h := (hasDerivAt_id (0 : ℝ)).mul hC.hasDerivAt
  change HasDerivAt (fun e : ℝ => e*c e) _ 0 at h
  have hh : (fun e : ℝ => rareStep W rH rM (fun i => (1-e)*p i) (fun i => e*z i) k) =
      fun e => e*c e := by
    funext e
    unfold rareStep c m
    rw [birthMass_scale, birthMass_scale, ← mul_div_assoc]
    congr 1
    ring
  rw [hh]
  simpa [c, hm0, rareLinear] using h

abbrev witnessFitness := fitness (9/10) (9/10) (9/10) 1
abbrev resident := vector (slice (1/8))

theorem resident_equilibrium :
    step witnessFitness (3/160) (slice (1/8)) = slice (1/8) := rational_example.1

private theorem birthMass_zero (W : Fin 4 → Fin 4 → ℝ) (x y : Fin 4 → ℝ) (k : Fin 4) :
    birthMass W 0 x y k = x k * ∑ j, y j*W k j := by
  unfold birthMass
  have h (i j : Fin 4) : x i*y j*W i j*taggedTransmission 0 i j k =
      if i=k then x k*(y j*W k j) else 0 := by
    by_cases h : i=k <;> simp [taggedTransmission, h, mul_assoc]
  simp_rw [h]
  rw [sum_comm]
  simp only [sum_ite_eq', mem_univ, ite_true, mul_sum]

theorem suppressor_AB_multiplier (z : Fin 4 → ℝ) :
    rareLinear witnessFitness 0 resident z 0 = (150/149)*z 0 := by
  rw [rareLinear, birthMass_zero]
  norm_num [witnessFitness, resident, selectionMass, fitness, slice, vector, Fin.sum_univ_four]
  ring

theorem residentStep_zero_eq_meiosis (W : Fin 4 → Fin 4 → ℝ) (rR rH : ℝ)
    (p : Fin 4 → ℝ) (hW : ∀ i j, W i j = W j i) :
    residentStep W rR rH p (fun _ => 0) = vector (selectedOffspring p W rR) := by
  funext k
  have hFlip : (∑ i, ∑ j, p i*p j*W i j*taggedTransmission rR j i k) =
      birthMass W rR p p k := by
    unfold birthMass
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    rw [hW j i]
    ring
  have hSum : (∑ i, ∑ j, p i*p j*W i j*transmission rR i j k) = birthMass W rR p p k := by
    simp_rw [← tagged_mean_eq_meiosis]
    have eq (i j : Fin 4) :
        p i*p j*W i j*((taggedTransmission rR i j k+taggedTransmission rR j i k)/2) =
        (p i*p j*W i j*taggedTransmission rR i j k +
          p i*p j*W i j*taggedTransmission rR j i k)/2 := by ring
    simp_rw [eq, ← sum_div, sum_add_distrib]
    change (birthMass W rR p p k +
      (∑ i, ∑ j, p i*p j*W i j*taggedTransmission rR j i k))/2 = _
    rw [hFlip]
    ring
  have hs : vector (selectedOffspring p W rR) k =
      (∑ i, ∑ j, p i*p j*W i j*transmission rR i j k)/selectionMass p W := by
    have hh (l : Fin 4) : selectedExpectation p W (fun i j => transmission rR i j l) =
        (∑ i, ∑ j, p i*p j*W i j*transmission rR i j l)/selectionMass p W := by
      unfold selectedExpectation
      have eq (i j : Fin 4) : p i*p j*W i j/selectionMass p W*transmission rR i j l =
          (p i*p j*W i j*transmission rR i j l)/selectionMass p W := by ring
      simp_rw [eq, ← sum_div]
    fin_cases k
    · exact hh 0
    · exact hh 1
    · exact hh 2
    · exact hh 3
  rw [hs, hSum]
  simp [residentStep, selectionMass, totalGametes, birthMass]

theorem witness_resident_tagged_fixed :
    residentStep witnessFitness (3/160) 0 resident (fun _ => 0) = resident := by
  rw [residentStep_zero_eq_meiosis _ _ _ _ (by
    intro i j; fin_cases i <;> fin_cases j <;> norm_num [witnessFitness, fitness])]
  rw [selected_meiosis_eq_viability_step _ _ _ (by
    intro i j; fin_cases i <;> fin_cases j <;> norm_num [witnessFitness, fitness]) (by rfl),
    resident_equilibrium]

def abGrowth (g : Fin 4 → ℝ) : ℝ :=
  (∑ j, g j*witnessFitness 0 j)/selectionMass g witnessFitness

theorem suppressor_AB_update (y x : Fin 4 → ℝ) :
    rareStep witnessFitness 0 0 y x 0 = x 0*abGrowth (totalGametes y x) := by
  rw [rareStep, birthMass_zero, birthMass_zero, abGrowth]
  simp only [totalGametes, add_mul, sum_add_distrib]
  ring

theorem abGrowth_resident : abGrowth resident = 150/149 := by
  norm_num [abGrowth, witnessFitness, resident, selectionMass, fitness, slice, vector,
    Fin.sum_univ_four]

theorem suppressor_escape :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ y x : ℕ → Fin 4 → ℝ, 0 < x 0 0 →
        (∀ n, x (n+1) = rareStep witnessFitness 0 0 (y n) (x n)) →
        ∃ n, δ ≤ dist (totalGametes (y n) (x n)) resident ∨ 1 < x n 0 := by
  have hm : selectionMass resident witnessFitness ≠ 0 := by
    norm_num [resident, selectionMass, witnessFitness, fitness, slice, vector, Fin.sum_univ_four]
  have hC : ContinuousAt abGrowth resident := by
    unfold abGrowth
    have hNum : ContinuousAt (fun g : Fin 4 → ℝ => ∑ j, g j*witnessFitness 0 j) resident := by
      exact (continuous_finsetSum _ fun j _ => (continuous_apply j).mul continuous_const).continuousAt
    have hDen : ContinuousAt (fun g : Fin 4 → ℝ => selectionMass g witnessFitness) resident := by
      unfold selectionMass
      fun_prop
    exact hNum.div hDen hm
  have he := (Metric.continuousAt_iff.mp hC) (1/1000) (by norm_num)
  obtain ⟨δ,hδ,hNear⟩ := he
  refine ⟨δ,hδ,?_⟩
  intro y x hx hstep
  by_contra! h
  have hFactor (n : ℕ) : (1001/1000 : ℝ) ≤ abGrowth (totalGametes (y n) (x n)) := by
    have hh := hNear (h n).1
    rw [Real.dist_eq, abGrowth_resident, abs_lt] at hh
    linarith [hh.1]
  have hg (n : ℕ) : (1001/1000 : ℝ)^n*x 0 0 ≤ x n 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hp : 0 < x n 0 := (mul_pos (by positivity) hx).trans_le ih
      rw [hstep, suppressor_AB_update, pow_succ]
      calc
        _ = (1001/1000 : ℝ)*((1001/1000)^n*x 0 0) := by ring
        _ ≤ (1001/1000 : ℝ)*x n 0 := mul_le_mul_of_nonneg_left ih (by norm_num)
        _ ≤ _ := by simpa only [mul_comm] using mul_le_mul_of_nonneg_right (hFactor n) hp.le
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (1/(x 0 0)) (show 1 < (1001/1000 : ℝ) by norm_num)
  exact (not_lt_of_ge ((hg n).trans (h n).2)) ((div_lt_iff₀ hx).mp hn)

theorem taggedTransmission_total (r : ℝ) (i j : Fin 4) :
    ∑ k, taggedTransmission r i j k = 1 := by
  unfold taggedTransmission
  rw [sum_add_distrib]
  simp

private theorem sum_birthMass (W : Fin 4 → Fin 4 → ℝ) (r : ℝ)
    (x y : Fin 4 → ℝ) :
    (∑ k, birthMass W r x y k) = ∑ i, ∑ j, x i*y j*W i j := by
  unfold birthMass
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [← mul_sum, taggedTransmission_total, mul_one]

theorem tagged_steps_total (W : Fin 4 → Fin 4 → ℝ) (rR rH rM : ℝ)
    (y x : Fin 4 → ℝ) (h : selectionMass (totalGametes y x) W ≠ 0) :
    ∑ k, (residentStep W rR rH y x k+rareStep W rH rM y x k) = 1 := by
  unfold residentStep rareStep
  simp only [sum_add_distrib, add_div, ← sum_div, sum_birthMass]
  simp only [← add_div]
  apply (div_eq_iff h).2
  rw [one_mul]
  unfold selectionMass totalGametes
  simp only [add_mul, mul_add, sum_add_distrib]
  ring

theorem tagged_steps_nonnegative (W : Fin 4 → Fin 4 → ℝ) (rR rH rM : ℝ)
    (y x : Fin 4 → ℝ) (hy : ∀ k, 0 ≤ y k) (hx : ∀ k, 0 ≤ x k)
    (hW : ∀ i j, 0 ≤ W i j)
    (hR : rR ∈ Set.Icc 0 1) (hH : rH ∈ Set.Icc 0 1) (hM : rM ∈ Set.Icc 0 1) :
    (∀ k, 0 ≤ residentStep W rR rH y x k) ∧ (∀ k, 0 ≤ rareStep W rH rM y x k) := by
  have hden : 0 ≤ selectionMass (totalGametes y x) W := by
    unfold selectionMass totalGametes
    exact sum_nonneg fun i _ => sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (add_nonneg (hy i) (hx i)) (add_nonneg (hy j) (hx j))) (hW i j)
  have hBorn (r : ℝ) (hr : r ∈ Set.Icc 0 1) (a b : Fin 4 → ℝ)
      (ha : ∀ k, 0 ≤ a k) (hb : ∀ k, 0 ≤ b k) (k : Fin 4) :
      0 ≤ birthMass W r a b k := by
    apply sum_nonneg
    intro i _
    apply sum_nonneg
    intro j _
    apply mul_nonneg (mul_nonneg (mul_nonneg (ha i) (hb j)) (hW i j))
    unfold taggedTransmission
    split_ifs <;> linarith [hr.1, hr.2]
  exact ⟨fun k => div_nonneg (add_nonneg (hBorn rR hR y y hy hy k) (hBorn rH hH y x hy hx k)) hden,
    fun k => div_nonneg (add_nonneg (hBorn rH hH x y hx hy k) (hBorn rM hM x x hx hx k)) hden⟩

theorem suppressor_invasion :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ y x : ℕ → Fin 4 → ℝ, 0 < x 0 0 →
        (∀ n, x (n+1) = rareStep witnessFitness 0 0 (y n) (x n)) →
        (∀ n k, 0 ≤ y n k ∧ 0 ≤ x n k) →
        (∀ n, ∑ k, (y n k+x n k) = 1) →
        ∃ n, δ ≤ dist (totalGametes (y n) (x n)) resident := by
  obtain ⟨δ,hδ,h⟩ := suppressor_escape
  refine ⟨δ,hδ,?_⟩
  intro y x hx hstep hnon htotal
  obtain ⟨n,hn | hn⟩ := h y x hx hstep
  · exact ⟨n,hn⟩
  · have hb : y n 0+x n 0 ≤ ∑ k, (y n k+x n k) :=
      single_le_sum (fun k _ => add_nonneg (hnon n k).1 (hnon n k).2) (mem_univ 0)
    rw [htotal n] at hb
    linarith [(hnon n 0).1]

end Rhone.Dynamics.RecombinationModifier

namespace Rhone.Dynamics.RecombinationModifier
open Finset TwoLocusSelection SelectedMeiosis

def positiveLinkageTransmission (d r : ℝ) (i j k : Fin 4) : ℝ :=
  (1-d)*taggedTransmission r i j k+d*taggedTransmission r j i k

def positiveLinkageBirth (W : Fin 4 → Fin 4 → ℝ) (d r : ℝ)
    (x y : Fin 4 → ℝ) (k : Fin 4) : ℝ :=
  ∑ i, ∑ j, x i*y j*W i j*positiveLinkageTransmission d r i j k

theorem positiveLinkageTransmission_total (d r : ℝ) (i j : Fin 4) :
    ∑ k, positiveLinkageTransmission d r i j k = 1 := by
  simp [positiveLinkageTransmission, sum_add_distrib, ← mul_sum, taggedTransmission_total]

theorem positiveLinkageBirth_split (W : Fin 4 → Fin 4 → ℝ)
    (hW : ∀ i j, W i j = W j i) (d r : ℝ) (x y : Fin 4 → ℝ) (k : Fin 4) :
    positiveLinkageBirth W d r x y k =
      (1-d)*birthMass W r x y k+d*birthMass W r y x k := by
  unfold positiveLinkageBirth positiveLinkageTransmission birthMass
  have H : (∑ i : Fin 4, ∑ j : Fin 4,
      x i*y j*W i j*(d*taggedTransmission r j i k)) =
      ∑ i : Fin 4, ∑ j : Fin 4, d*(y i*x j*W i j*taggedTransmission r i j k) := by
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    rw [hW j i]
    ring
  simp_rw [mul_add, sum_add_distrib]
  simp_rw [mul_sum]
  rw [H]
  congr 1
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

def positiveLinkageRareStep (d : ℝ) (y x : Fin 4 → ℝ) (k : Fin 4) : ℝ :=
  (positiveLinkageBirth witnessFitness d 0 x y k+
    positiveLinkageBirth witnessFitness d 0 x x k) /
      selectionMass (totalGametes y x) witnessFitness

private theorem witnessFitness_nonneg (i j : Fin 4) : 0 ≤ witnessFitness i j := by
  fin_cases i <;> fin_cases j <;> norm_num [witnessFitness, LewontinKojima.fitness]

private theorem witnessFitness_symm (i j : Fin 4) : witnessFitness i j = witnessFitness j i := by
  fin_cases i <;> fin_cases j <;> norm_num [witnessFitness, LewontinKojima.fitness]

def positiveLinkageLinear (d : ℝ) (z : Fin 4 → ℝ) (k : Fin 4) : ℝ :=
  positiveLinkageBirth witnessFitness d 0 z resident k /
    selectionMass resident witnessFitness

theorem positiveLinkageLinear_AB_diagonal (d : ℝ) :
    positiveLinkageLinear d (fun i => if i = 0 then 1 else 0) 0 =
      (150 - 96*d)/149 := by
  unfold positiveLinkageLinear
  rw [positiveLinkageBirth_split _ witnessFitness_symm, birthMass_zero, birthMass_zero]
  norm_num [witnessFitness, resident, selectionMass, LewontinKojima.fitness,
    LewontinKojima.slice, TwoLocusSelection.vector, Fin.sum_univ_four]
  ring

theorem positiveLinkageLinear_AB_strict (d : ℝ) (hd : d < 1/96) :
    1 < positiveLinkageLinear d (fun i => if i = 0 then 1 else 0) 0 := by
  rw [positiveLinkageLinear_AB_diagonal]
  linarith

theorem positiveLinkageRareStep_split (d : ℝ) (y x : Fin 4 → ℝ) (k : Fin 4) :
    positiveLinkageRareStep d y x k =
      (1-d)*rareStep witnessFitness 0 0 y x k +
      d*((birthMass witnessFitness 0 y x k + birthMass witnessFitness 0 x x k) /
        selectionMass (totalGametes y x) witnessFitness) := by
  unfold positiveLinkageRareStep rareStep
  simp_rw [positiveLinkageBirth_split _ witnessFitness_symm]
  ring

theorem hasDerivAt_positiveLinkageRareStep (d : ℝ) (z : Fin 4 → ℝ) (k : Fin 4) :
    HasDerivAt (fun e : ℝ => positiveLinkageRareStep d
      (fun i => (1-e)*resident i) (fun i => e*z i) k) (positiveLinkageLinear d z k) 0 := by
  let m (e : ℝ) := selectionMass
    (totalGametes (fun i => (1-e)*resident i) (fun i => e*z i)) witnessFitness
  let H := (1-d)*birthMass witnessFitness 0 z resident k +
      d*birthMass witnessFitness 0 resident z k
  let A := birthMass witnessFitness 0 z z k
  let c (e : ℝ) := ((1-e)*H+e*A)/m e
  have hm0 : m 0 = selectionMass resident witnessFitness := by
    simp [m, selectionMass, totalGametes]
  have hm : m 0 ≠ 0 := by
    rw [hm0]
    norm_num [resident, selectionMass, witnessFitness, LewontinKojima.fitness,
      LewontinKojima.slice, TwoLocusSelection.vector, Fin.sum_univ_four]
  have hd : Differentiable ℝ m := by unfold m selectionMass totalGametes; fun_prop
  have hc : DifferentiableAt ℝ c 0 := by
    unfold c
    apply DifferentiableAt.div _ hd.differentiableAt hm
    fun_prop
  have he := (hasDerivAt_id (0 : ℝ)).mul hc.hasDerivAt
  change HasDerivAt (fun e : ℝ => e*c e) _ 0 at he
  have hf : (fun e : ℝ => positiveLinkageRareStep d
      (fun i => (1-e)*resident i) (fun i => e*z i) k) = fun e => e*c e := by
    funext e
    unfold positiveLinkageRareStep c m H A
    simp_rw [positiveLinkageBirth_split _ witnessFitness_symm, birthMass_scale]
    ring
  rw [hf]
  simpa [c, hm0, H, positiveLinkageLinear, positiveLinkageBirth_split _ witnessFitness_symm]
    using he

theorem positiveLinkageRareStep_lower (d : ℝ) (hd : 0 ≤ d)
    (y x : Fin 4 → ℝ) (hy : ∀ k, 0 ≤ y k) (hx : ∀ k, 0 ≤ x k) :
    (1-d)*(x 0*abGrowth (totalGametes y x)) ≤ positiveLinkageRareStep d y x 0 := by
  rw [positiveLinkageRareStep_split, suppressor_AB_update]
  apply le_add_of_nonneg_right
  apply mul_nonneg hd
  simp only [birthMass_zero]
  apply div_nonneg
  · exact add_nonneg (mul_nonneg (hy 0) (sum_nonneg fun j _ =>
        mul_nonneg (hx j) (witnessFitness_nonneg _ _)))
      (mul_nonneg (hx 0) (sum_nonneg fun j _ =>
        mul_nonneg (hx j) (witnessFitness_nonneg _ _)))
  · exact sum_nonneg fun i _ => sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (add_nonneg (hy i) (hx i)) (add_nonneg (hy j) (hx j)))
        (witnessFitness_nonneg _ _)

theorem positiveLinkage_growth (d : ℝ) (hd : d ≤ 1/250) :
    (1001/1000 : ℝ) ≤ (1-d)*(150/149-1/1000) := by
  calc
    (1001/1000 : ℝ) ≤ (1-1/250)*(150/149-1/1000) := by norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by norm_num)

theorem positiveLinkage_invasion :
    ∃ δ : ℝ, 0 < δ ∧ ∀ d : ℝ, 0 ≤ d → d ≤ 1/250 →
      ∀ y x : ℕ → Fin 4 → ℝ, 0 < x 0 0 →
        (∀ n, x (n+1) = positiveLinkageRareStep d (y n) (x n)) →
        (∀ n k, 0 ≤ y n k ∧ 0 ≤ x n k) →
        (∀ n, ∑ k, (y n k+x n k) = 1) →
        ∃ n, δ ≤ dist (totalGametes (y n) (x n)) resident := by
  have hm : selectionMass resident witnessFitness ≠ 0 := by
    norm_num [resident, selectionMass, witnessFitness, LewontinKojima.fitness,
      LewontinKojima.slice, TwoLocusSelection.vector, Fin.sum_univ_four]
  have hC : ContinuousAt abGrowth resident := by
    unfold abGrowth
    have hNum : ContinuousAt (fun g : Fin 4 → ℝ => ∑ j, g j*witnessFitness 0 j) resident :=
      (continuous_finsetSum _ fun j _ => (continuous_apply j).mul continuous_const).continuousAt
    have hDen : ContinuousAt (fun g : Fin 4 → ℝ => selectionMass g witnessFitness) resident := by
      unfold selectionMass
      fun_prop
    exact hNum.div hDen hm
  obtain ⟨δ,hδ,hNear⟩ := (Metric.continuousAt_iff.mp hC) (1/1000) (by norm_num)
  refine ⟨δ,hδ,?_⟩
  intro d hd hd' y x hx hstep hnon htot
  by_contra! h
  have hFactor (n : ℕ) : (1001/1000 : ℝ) ≤
      (1-d)*abGrowth (totalGametes (y n) (x n)) := by
    have hh := hNear (h n)
    rw [Real.dist_eq, abGrowth_resident, abs_lt] at hh
    exact (positiveLinkage_growth d hd').trans
      (mul_le_mul_of_nonneg_left (by linarith [hh.1]) (by linarith))
  have hg (n : ℕ) : (1001/1000 : ℝ)^n*x 0 0 ≤ x n 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [hstep, pow_succ]
      calc
        _ = (1001/1000 : ℝ)*((1001/1000)^n*x 0 0) := by ring
        _ ≤ (1001/1000 : ℝ)*x n 0 := mul_le_mul_of_nonneg_left ih (by norm_num)
        _ ≤ (1-d)*(x n 0*abGrowth (totalGametes (y n) (x n))) := by
          rw [mul_left_comm]
          simpa only [mul_comm, mul_assoc, mul_left_comm] using
            mul_le_mul_of_nonneg_right (hFactor n) (hnon n 0).2
        _ ≤ _ := positiveLinkageRareStep_lower d hd _ _ (fun k => (hnon n k).1)
          (fun k => (hnon n k).2)
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (1/(x 0 0)) (show 1 < (1001/1000 : ℝ) by norm_num)
  have hb : y n 0+x n 0 ≤ ∑ k, (y n k+x n k) :=
    single_le_sum (fun k _ => add_nonneg (hnon n k).1 (hnon n k).2) (mem_univ 0)
  rw [htot n] at hb
  exact (not_lt_of_ge ((hg n).trans (by linarith [(hnon n 0).1]))) ((div_lt_iff₀ hx).mp hn)

end Rhone.Dynamics.RecombinationModifier
