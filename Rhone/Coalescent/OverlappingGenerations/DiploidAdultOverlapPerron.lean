module

public import Rhone.Coalescent.OverlappingGenerations.DiploidAdultGenotypeCount

/-! # Exact two-mode Perron root for the killed diploid genotype chain -/

@[expose] public section
noncomputable section

namespace Rhone.MarkovChain.DiploidAdultRetention
open Finset Matrix EffectiveSpectrum

variable {N B : ℕ}

theorem roster_frequency_bounds (hN : 0 < N) (g : Roster N) :
    0 ≤ frequency g ∧ frequency g ≤ 1 := by
  have ha (a : Adult) : 0 ≤ dose a ∧ dose a ≤ 2 := by
    simp only [dose,Fin.sum_univ_two]
    cases h₀ : a 0 <;> cases h₁ : a 1 <;> norm_num [mark,h₀,h₁]
  unfold frequency
  have hn : 0 < 2*(N : ℝ) := by positivity
  refine ⟨div_nonneg (sum_nonneg fun i _ => (ha (g i)).1) hn.le, (div_le_one hn).2 ?_⟩
  calc
    _ ≤ ∑ _i : Fin N, (2 : ℝ) := sum_le_sum fun i _ => (ha (g i)).2
    _ = _ := by simp [nsmul_eq_mul,mul_comm]

theorem roster_H_bounds (hN : 0 < N) (g : Roster N) :
    0 ≤ H g ∧ H g ≤ 2*frequency g ∧ H g ≤ 2*(1-frequency g) := by
  have ha (a : Adult) : 0 ≤ heterozygote a ∧ heterozygote a ≤ dose a ∧
      heterozygote a ≤ 2-dose a := by
    simp only [dose,Fin.sum_univ_two]
    cases h₀ : a 0 <;> cases h₁ : a 1 <;>
      norm_num [mark,heterozygote,h₀,h₁]
  have hn : 0 < (N : ℝ) := by positivity
  unfold H
  refine ⟨div_nonneg (sum_nonneg fun i _ => (ha (g i)).1) hn.le, ?_, ?_⟩
  · apply (div_le_iff₀ hn).2
    rw [show 2*frequency g*(N : ℝ) = ∑ i, dose (g i) by
      rw [sum_dose_frequency hN]; ring]
    exact sum_le_sum fun i _ => (ha (g i)).2.1
  · apply (div_le_iff₀ hn).2
    calc
      _ ≤ ∑ i, (2-dose (g i)) := sum_le_sum fun i _ => (ha (g i)).2.2
      _ = _ := by
        rw [sum_sub_distrib,sum_dose_frequency hN]
        simp [nsmul_eq_mul]
        ring

theorem countFreq_bounds (hN : 0 < N) (c : GenotypeCount N) :
    0 ≤ countFreq c ∧ countFreq c ≤ 1 := by
  rw [← count_representative c,countFreq_eq]
  exact roster_frequency_bounds hN _

theorem countH_bounds (hN : 0 < N) (c : GenotypeCount N) :
    0 ≤ countH c ∧ countH c ≤ 2*countFreq c ∧ countH c ≤ 2*(1-countFreq c) := by
  rw [← count_representative c,countFreq_eq,countH_eq]
  exact roster_H_bounds hN _

def isPolymorphic (c : GenotypeCount N) : Prop := 0<countFreq c ∧ countFreq c<1

instance : DecidablePred (isPolymorphic (N:=N)) := Classical.decPred _

abbrev Polymorphic (N : ℕ) := {c : GenotypeCount N // isPolymorphic c}

def killedGenotype (hN : 0 < N) (hB : B ≤ N) : Matrix (Polymorphic N) (Polymorphic N) ℝ :=
  fun i j => (genotypeChain hN hB).P i.1 j.1

theorem coefficient_bounds (hN : 1 < N) (hB : B ≤ N) (hB₀ : 0 < B) :
    0 ≤ alpha N B ∧ 0 < beta N B ∧ beta N B ≤ 1 ∧
      0 < gamma N B ∧ 0 < delta N B ∧ (alpha N B=0 → beta N B=1) := by
  have hn : (1 : ℝ) < N := by exact_mod_cast hN
  have hb : (0 : ℝ) < B := by positivity
  have hb' : (B : ℝ) ≤ N := by exact_mod_cast hB
  have hb1 : (1 : ℝ) ≤ B := by exact_mod_cast hB₀
  have hpos : 0 < (N : ℝ) := by linarith
  have hm : 0 < (N : ℝ)-1 := sub_pos.mpr hn
  have ha : 0 ≤ alpha N B := by unfold alpha; positivity
  have hc : 0 < gamma N B := by unfold gamma; positivity
  have hbeta : 0 < beta N B := by unfold beta; positivity
  have hbeta' : beta N B ≤ 1 := (div_le_one hpos).mpr hb'
  refine ⟨ha,hbeta,hbeta',hc,?_,?_⟩
  · have hf : 2*alpha N B = ((B : ℝ)/(N : ℝ)^2)*(((N : ℝ)-B)/(N-1)) := by
      unfold alpha
      field_simp
    have hr : ((N : ℝ)-B)/(N-1) ≤ 1 := by apply (div_le_one hm).mpr; linarith
    have ha' : 2*alpha N B ≤ (B : ℝ)/(N : ℝ)^2 := by
      rw [hf]
      exact (mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ (B : ℝ)/(N : ℝ)^2)).trans_eq (mul_one _)
    have hhalf : (B : ℝ)/(N : ℝ)^2 ≤ 1/2 := by
      calc
        _ ≤ (N : ℝ)/(N : ℝ)^2 := div_le_div_of_nonneg_right hb' (by positivity)
        _ = 1/(N : ℝ) := by field_simp
        _ ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (show 2≤N by omega))
    have hc' : gamma N B ≤ 1/4 := by
      have hh : gamma N B = ((B : ℝ)/(N : ℝ)^2)/2 := by unfold gamma; ring
      linarith [hhalf]
    unfold delta
    linarith
  · intro hz
    have hh := (div_eq_iff (by positivity : 2*(N : ℝ)^2*(N-1) ≠ 0)).mp hz
    have hB' : (N : ℝ)-B=0 := by
      rw [zero_mul] at hh
      exact (mul_eq_zero.mp hh).resolve_left hb.ne'
    unfold beta
    rw [sub_eq_zero.mp hB',div_self hb.ne']

theorem perron_of_restricted_payoff {S : Type*} [Fintype S] [DecidableEq S]
    (C : FinChain S) (inside : S → Prop) [DecidablePred inside]
    (f : S → ℝ) (lam : ℝ) (hpos : ∀ i, inside i → 0 < f i)
    (hzero : ∀ i, ¬inside i → f i = 0) (he : ∀ i, C.expect f i = lam*f i) :
    EffectiveSpectrum.IsPerronRoot (fun (i j : Subtype inside) => C.P i.val j.val) lam := by
  refine isPerronRoot_of_pos_eigenvector (fun (i j : Subtype inside) => C.P i.val j.val)
    (fun i j => C.nonneg i.val j.val) (fun i => f i.val) (fun i => hpos i.val i.property) lam ?_
  ext i
  simp only [Matrix.mulVec,dotProduct,Pi.smul_apply,smul_eq_mul]
  rw [← sum_subtype (univ.filter inside) (by intro j; simp) (fun j : S => C.P i.val j * f j),sum_filter]
  rw [← he i.val,FinChain.expect_apply]
  apply sum_congr rfl
  intro j _
  by_cases hj : inside j
  · simp [hj]
  · simp [hj,hzero j hj]

def modeWeight (N B : ℕ) : ℝ := modeRoot (alpha N B) (beta N B) (delta N B) - (1-beta N B)

def countMode (B : ℕ) (c : GenotypeCount N) : ℝ :=
  alpha N B*countH c+modeWeight N B*countD c

theorem countMode_eigenfunction (hN : 1 < N) (hB : B ≤ N) (hB₀ : 0 < B)
    (c : GenotypeCount N) :
    (genotypeChain (by omega : 0<N) hB).expect (countMode B) c =
      modeRoot (alpha N B) (beta N B) (delta N B)*countMode B c := by
  let C := genotypeChain (by omega : 0<N) hB
  let a := alpha N B
  let w := modeWeight N B
  have hsplit : C.expect (countMode B) c = a*C.expect countH c+w*C.expect countD c := by
    change (∑ y, C.P c y * (a*countH y+w*countD y)) = _
    simp only [mul_add,sum_add_distrib,FinChain.expect_apply]
    congr 1
    · rw [mul_sum]
      exact sum_congr rfl fun y _ => by ring
    · rw [mul_sum]
      exact sum_congr rfl fun y _ => by ring
  obtain ⟨ha,hb,hb',hc,hd,he⟩ := coefficient_bounds hN hB hB₀
  have hq := (modeRoot_bounds ha hb hb' hc hd rfl he).2.2
  change C.expect (countMode B) c = _
  rw [hsplit,genotype_PH (by omega),genotype_PD hN hB]
  unfold countMode a w modeWeight
  linear_combination -(countD c)*hq

theorem countMode_zero_at_boundary (hN : 0 < N) (c : GenotypeCount N) (hc : ¬isPolymorphic c) :
    countMode B c = 0 := by
  have hf := countFreq_bounds hN c
  have hh := countH_bounds hN c
  have he : countFreq c = 0 ∨ countFreq c = 1 := by
    by_cases hz : countFreq c = 0
    · exact Or.inl hz
    · right
      have hpos : 0 < countFreq c := lt_of_le_of_ne hf.1 (Ne.symm hz)
      exact le_antisymm hf.2 (le_of_not_gt fun ht => hc ⟨hpos,ht⟩)
  have hH : countH c=0 := by
    rcases he with he|he <;> rw [he] at hh <;> linarith [hh.1,hh.2.1,hh.2.2]
  unfold countMode countD
  rcases he with he|he <;> simp [hH,he]

theorem polymorphic_eigenvalue (hN : 1 < N) (hB : B ≤ N) (hB₀ : 0 < B) :
    let lam := modeRoot (alpha N B) (beta N B) (delta N B)
    lam ∈ Set.Ioo (0 : ℝ) 1 ∧ EffectiveSpectrum.IsPerronRoot (killedGenotype (by omega) hB) lam := by
  let lam := modeRoot (alpha N B) (beta N B) (delta N B)
  obtain ⟨ha,hb,hb',hc,hd,he⟩ := coefficient_bounds hN hB hB₀
  have hlam := modeRoot_bounds ha hb hb' hc hd rfl he
  have hw : 0 < modeWeight N B := sub_pos.mpr hlam.1
  have hpos (c : GenotypeCount N) (hc : isPolymorphic c) : 0<countMode B c := by
    have hH := (countH_bounds (by omega : 0<N) c).1
    have hD : 0<countD c := by
      unfold countD
      have h₁ := hc.1
      have h₂ := sub_pos.mpr hc.2
      positivity
    exact add_pos_of_nonneg_of_pos (mul_nonneg ha hH) (mul_pos hw hD)
  change (0<lam ∧ lam<1) ∧ _
  refine ⟨⟨by linarith [hlam.1],hlam.2.1⟩,?_⟩
  exact perron_of_restricted_payoff (genotypeChain (by omega) hB) isPolymorphic
    (countMode B) lam hpos (countMode_zero_at_boundary (by omega)) (countMode_eigenfunction hN hB hB₀)

theorem modeRoot_full_replacement (hN : 1 < N) :
    modeRoot (alpha N N) (beta N N) (delta N N) = 1-1/(2*(N : ℝ)) := by
  have hn : (N : ℝ) ≠ 0 := by positivity
  have ha : alpha N N = 0 := by simp [alpha]
  have hb : beta N N = 1 := by simp [beta,hn]
  have hg : gamma N N = 1/(2*(N : ℝ)) := by unfold gamma; field_simp
  have hd : delta N N = 1-1/(2*(N : ℝ)) := by simp [delta,ha,hg]
  have hpos := (coefficient_bounds hN le_rfl (by omega : 0 < N)).2.2.2.2.1
  unfold modeRoot
  rw [ha,hb]
  have hsq : (1-1-delta N N)^2+4*(0 : ℝ)*1 = (delta N N)^2 := by ring
  rw [hsq,Real.sqrt_sq_eq_abs,abs_of_pos hpos]
  rw [hd]
  ring

end Rhone.MarkovChain.DiploidAdultRetention
