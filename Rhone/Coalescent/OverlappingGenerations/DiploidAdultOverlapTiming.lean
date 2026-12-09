module
public import Rhone.Coalescent.OverlappingGenerations.DiploidAdultOverlapAbsorption

/-! # Conditional fixation time and the absorption tail under diploid overlap -/

@[expose] public section
noncomputable section

namespace Rhone.MarkovChain.DiploidAdultRetention
open Finset GlobalPartialReplacement

variable {N B : ℕ}

theorem diploid_copy_overlap_absorption_variance (hN : 0 < N) (hB : B ≤ N) (hB₀ : 0 < B) :
    VarianceSpec
      (GlobalPartialReplacement.model (M:=2*N) (B:=2*B) (by omega) (by omega)).countChain
      (fixationBoundary (2*N)) :=
  fixation_time_variance_cannings_neutral _ (partialReplacement_nonDegenerate (by omega) ⟨by omega,by omega⟩)

theorem diploid_copy_overlap_conditional_fixation (hN : 0 < N) (hB : B ≤ N) (hB₀ : 0 < B) :
    ConditionalTimeSpec
      (GlobalPartialReplacement.model (M:=2*N) (B:=2*B) (by omega) (by omega)).countChain
      {Fin.last (2*N)} {0} :=
  fixation_time_conditional_cannings_neutral _ (partialReplacement_nonDegenerate (by omega) ⟨by omega,by omega⟩)

theorem boundary_complement_iff (hN : 0 < N) (c : GenotypeCount N) :
    c ∉ fixSet N ∪ lossSet N ↔ isPolymorphic c := by
  obtain ⟨h0,h1⟩ := countFreq_bounds hN c
  have he := count_boundary hN c
  simp only [fixSet,lossSet,mem_union,mem_singleton,← he.1,← he.2,not_or,isPolymorphic]
  exact ⟨fun h => ⟨lt_of_le_of_ne h0 (Ne.symm h.2),lt_of_le_of_ne h1 h.1⟩,
    fun h => ⟨h.2.ne,h.1.ne'⟩⟩

theorem adult_overlap_survival_rate (hN : 1 < N) (hB : B ≤ N) (hB₀ : 0 < B)
    (c : GenotypeCount N) (hc : isPolymorphic c) :
    let lam := modeRoot (alpha N B) (beta N B) (delta N B)
    ∃ m M : ℝ, 0 < m ∧ 0 < M ∧ ∀ n : ℕ,
      countMode B c / M * lam^n ≤
        (genotypeChain (by omega : 0<N) hB).survival (fixSet N ∪ lossSet N) n c ∧
      (genotypeChain (by omega : 0<N) hB).survival (fixSet N ∪ lossSet N) n c ≤
        countMode B c / m * lam^n := by
  dsimp only
  let hN₀ : 0<N := by omega
  let C := genotypeChain hN₀ hB
  let A := fixSet N ∪ lossSet N
  let lam := modeRoot (alpha N B) (beta N B) (delta N B)
  let f := countMode (N:=N) B
  let alive : GenotypeCount N → ℝ := fun z => if z∉A then 1 else 0
  obtain ⟨ha,hb,hb',hg,hd,he⟩ := coefficient_bounds hN hB hB₀
  have hw : 0<modeWeight N B := sub_pos.mpr (modeRoot_bounds ha hb hb' hg hd rfl he).1
  have hpos (z : GenotypeCount N) (hz : isPolymorphic z) : 0 < f z := by
    have hH := (countH_bounds hN₀ z).1
    have hD : 0<countD z := mul_pos (mul_pos (by norm_num) hz.1) (sub_pos.mpr hz.2)
    exact add_pos_of_nonneg_of_pos (mul_nonneg ha hH) (mul_pos hw hD)
  have : Nonempty (Polymorphic N) := ⟨⟨c,hc⟩⟩
  obtain ⟨i,hi⟩ := Finite.exists_min (fun z : Polymorphic N => f z.val)
  obtain ⟨j,hj⟩ := Finite.exists_max (fun z : Polymorphic N => f z.val)
  let m := f i.val
  let M := f j.val
  have hm : 0<m := hpos _ i.2
  have hM : 0<M := hpos _ j.2
  have hlow (z : GenotypeCount N) : (m • alive) z ≤ f z := by
    by_cases hz : z∉A
    · have hz' := (boundary_complement_iff hN₀ z).mp hz
      simpa [alive,hz,m] using hi ⟨z,hz'⟩
    · have hz' : ¬isPolymorphic z := fun p => hz ((boundary_complement_iff hN₀ z).mpr p)
      have hmemb : z ∈ A := not_not.mp hz
      simp [alive,hmemb,f,countMode_zero_at_boundary hN₀ z hz']
  have hhigh (z : GenotypeCount N) : f z ≤ (M • alive) z := by
    by_cases hz : z∉A
    · have hz' := (boundary_complement_iff hN₀ z).mp hz
      simpa [alive,hz,M] using hj ⟨z,hz'⟩
    · have hz' : ¬isPolymorphic z := fun p => hz ((boundary_complement_iff hN₀ z).mpr p)
      have hmemb : z ∈ A := not_not.mp hz
      simp [alive,hmemb,f,countMode_zero_at_boundary hN₀ z hz']
  have hEig : C.expect f = lam • f := funext (countMode_eigenfunction hN hB hB₀)
  have hpow (n : ℕ) : C.expectN n f = lam^n • f := by
    induction n with
    | zero => simp
    | succ n ih =>
        rw [FinChain.expectN_succ',hEig,FinChain.expectN_smul,ih,smul_smul,pow_succ,mul_comm]
  have hs (n : ℕ) : C.expectN n alive c = C.survival A n c := by
    rw [FinChain.expectN_apply,FinChain.survival]
    simp only [alive,mul_ite,mul_one,mul_zero,← sum_filter]
    congr 1
    ext z
    simp [mem_compl]
  refine ⟨m,M,hm,hM,fun n => ?_⟩
  have h₁ := C.expectN_mono n hlow c
  have h₂ := C.expectN_mono n hhigh c
  rw [FinChain.expectN_smul,hpow] at h₁ h₂
  simp only [Pi.smul_apply,smul_eq_mul,hs] at h₁ h₂
  change f c/M*lam^n ≤ C.survival A n c ∧ C.survival A n c ≤ f c/m*lam^n
  constructor
  · rw [div_mul_eq_mul_div,div_le_iff₀ hM]
    simpa [mul_comm] using h₂
  · rw [div_mul_eq_mul_div,le_div_iff₀ hm]
    simpa [mul_comm] using h₁

theorem adult_overlap_mean_bounds (hN : 1 < N) (hB : B ≤ N) (hB₀ : 0 < B)
    (c : GenotypeCount N) (hc : isPolymorphic c) :
    let lam := modeRoot (alpha N B) (beta N B) (delta N B)
    ∃ m M : ℝ, 0 < m ∧ 0 < M ∧
      (countMode B c/M) / (1-lam) ≤
        (genotypeChain (by omega : 0<N) hB).absorbTime (fixSet N ∪ lossSet N) c ∧
      (genotypeChain (by omega : 0<N) hB).absorbTime (fixSet N ∪ lossSet N) c ≤
        (countMode B c/m) / (1-lam) := by
  dsimp only
  let lam := modeRoot (alpha N B) (beta N B) (delta N B)
  obtain ⟨m,M,hm,hM,hbound⟩ := adult_overlap_survival_rate hN hB hB₀ c hc
  obtain ⟨h0,h1⟩ := (polymorphic_eigenvalue hN hB hB₀).1
  have hg : Summable (fun n : ℕ => lam^n) := summable_geometric_of_lt_one h0.le h1
  have hs := FinChain.summable_survival (genotype_boundary_absorbing (by omega : 0<N) hB)
    (genotype_reaches_boundary (by omega : 0<N) hB hB₀) c
  have hL := (hg.mul_left (countMode B c/M)).tsum_le_tsum (fun n => (hbound n).1) hs
  have hU := hs.tsum_le_tsum (fun n => (hbound n).2) (hg.mul_left (countMode B c/m))
  refine ⟨m,M,hm,hM,?_⟩
  unfold FinChain.absorbTime
  rw [tsum_mul_left,tsum_geometric_of_lt_one h0.le h1,← div_eq_mul_inv] at hL
  rw [tsum_mul_left,tsum_geometric_of_lt_one h0.le h1,← div_eq_mul_inv] at hU
  exact ⟨hL,hU⟩

end Rhone.MarkovChain.DiploidAdultRetention
