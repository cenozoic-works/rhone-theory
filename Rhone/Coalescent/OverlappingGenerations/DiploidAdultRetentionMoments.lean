module

public import Rhone.Coalescent.OverlappingGenerations.GlobalPartialReplacement

/-! # Moments of uniform retention of whole diploid adults -/

@[expose] public section
noncomputable section

namespace Rhone.MarkovChain.DiploidAdultRetention
open Finset GlobalPartialReplacement

variable {N B : ℕ}

def retainExpect (f : Retained N B → ℝ) : ℝ :=
  (∑ s, f s) / Fintype.card (Retained N B)

theorem retain_card_pos : 0 < Fintype.card (Retained N B) := by
  have h : ((univ : Finset (Fin N)).powersetCard (N-B)).Nonempty := by
    rw [← card_pos, card_powersetCard, card_univ, Fintype.card_fin]
    exact Nat.choose_pos (Nat.sub_le _ _)
  obtain ⟨s,hs⟩ := h
  exact Fintype.card_pos_iff.mpr ⟨⟨s,hs⟩⟩

theorem retainExpect_const (c : ℝ) : retainExpect (fun _ : Retained N B => c) = c := by
  have hd : (Fintype.card (Retained N B) : ℝ) ≠ 0 := by
    exact_mod_cast (retain_card_pos (N:=N) (B:=B)).ne'
  simp [retainExpect,nsmul_eq_mul,hd]

theorem retainExpect_sum {I : Type*} (U : Finset I) (f : I → Retained N B → ℝ) :
    retainExpect (fun s => ∑ i ∈ U, f i s) = ∑ i ∈ U, retainExpect (f i) := by
  unfold retainExpect
  rw [sum_comm, sum_div]

theorem retainExpect_mul_const (f : Retained N B → ℝ) (c : ℝ) :
    retainExpect (fun s => f s * c) = retainExpect f * c := by
  unfold retainExpect
  rw [← sum_mul]
  ring

theorem retainExpect_add (f g : Retained N B → ℝ) :
    retainExpect (fun s => f s + g s) = retainExpect f + retainExpect g := by
  simp [retainExpect,sum_add_distrib,add_div]

theorem retainExpect_sub (f g : Retained N B → ℝ) :
    retainExpect (fun s => f s - g s) = retainExpect f - retainExpect g := by
  simp [retainExpect,sum_sub_distrib,sub_div]

def retainedIndicator (s : Retained N B) (i : Fin N) : ℝ := if i ∈ s.val then 1 else 0

theorem retainedIndicator_sum (s : Retained N B) : ∑ i, retainedIndicator s i = (N-B : ℕ) := by
  unfold retainedIndicator
  rw [← sum_filter]
  simp [(mem_powersetCard.mp s.property).2]

theorem retainedIndicator_reassign (σ : Equiv.Perm (Fin N)) (s : Retained N B) (i : Fin N) :
    retainedIndicator (reassignRetained σ s) (σ i) = retainedIndicator s i := by
  change (if σ i ∈ s.val.map σ.toEmbedding then 1 else 0) =
    (if i ∈ s.val then 1 else 0)
  simp

theorem retainExpect_reassign (σ : Equiv.Perm (Fin N)) (f : Retained N B → ℝ) :
    retainExpect (fun s => f (reassignRetained σ s)) = retainExpect f := by
  unfold retainExpect
  congr 1
  exact (reassignRetained σ).sum_comp f

theorem one_retained (hN : 0 < N) (i : Fin N) :
    retainExpect (fun s : Retained N B => retainedIndicator s i) = (N-B : ℕ)/(N : ℝ) := by
  let a := retainExpect (fun s : Retained N B => retainedIndicator s i)
  have he (j : Fin N) :
      retainExpect (fun s : Retained N B => retainedIndicator s j) = a := by
    let σ := Equiv.swap i j
    have h := retainExpect_reassign (N:=N) (B:=B) σ (fun s => retainedIndicator s (σ i))
    simp_rw [retainedIndicator_reassign] at h
    simpa [a,σ] using h.symm
  have htotal : retainExpect (fun s : Retained N B => ∑ j, retainedIndicator s j) = (N-B : ℕ) := by
    simp_rw [retainedIndicator_sum, retainExpect_const]
  rw [retainExpect_sum] at htotal
  simp only [he,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at htotal
  exact (eq_div_iff (by positivity : (N : ℝ) ≠ 0)).mpr (by linarith)

theorem two_retained (hN : 1 < N) (i j : Fin N) (hij : i ≠ j) :
    retainExpect (fun s : Retained N B => retainedIndicator s i * retainedIndicator s j) =
      (N-B : ℕ)*((N-B : ℕ)-1 : ℝ)/((N : ℝ)*(N-1)) := by
  let a := retainExpect (fun s : Retained N B => retainedIndicator s i * retainedIndicator s j)
  have he (k : Fin N) (hk : k ∈ (univ : Finset (Fin N)).erase i) :
      retainExpect (fun s : Retained N B => retainedIndicator s i * retainedIndicator s k) = a := by
    let σ := Equiv.swap j k
    have hi : σ i = i := Equiv.swap_apply_of_ne_of_ne hij (ne_of_mem_erase hk).symm
    have hj : σ j = k := Equiv.swap_apply_left _ _
    have h := retainExpect_reassign (N:=N) (B:=B) σ
      (fun s => retainedIndicator s (σ i) * retainedIndicator s (σ j))
    simp_rw [retainedIndicator_reassign] at h
    rw [hi,hj] at h
    exact h.symm
  have hpoint (s : Retained N B) : (∑ k ∈ univ.erase i, retainedIndicator s i * retainedIndicator s k) =
      retainedIndicator s i * ((N-B : ℕ)-1 : ℝ) := by
    rw [← mul_sum, sum_erase_eq_sub (mem_univ i), retainedIndicator_sum]
    by_cases hi : i ∈ s.val <;> simp [retainedIndicator,hi]
  have hrow := retainExpect_sum (univ.erase i)
    (fun k s => retainedIndicator s i * retainedIndicator s k : Fin N → Retained N B → ℝ)
  simp_rw [hpoint,retainExpect_mul_const,one_retained (by omega : 0<N)] at hrow
  rw [sum_congr rfl he, sum_const, nsmul_eq_mul, card_erase_of_mem (mem_univ _),
    card_univ,Fintype.card_fin,Nat.cast_sub (by omega : 1≤N),Nat.cast_one] at hrow
  have hN' : (1 : ℝ) < N := by exact_mod_cast hN
  have hn : 0 < (N : ℝ) := by linarith
  apply (eq_div_iff (mul_pos hn (sub_pos.mpr hN')).ne').mpr
  calc
    _ = (N : ℝ) * ((N-1)*a) := by ring
    _ = _ := by rw [← hrow]; field_simp

def retainedDose (g : Fin N → ℝ) (s : Retained N B) : ℝ :=
  ∑ i, retainedIndicator s i * g i

theorem retainedDose_mean (hN : 0 < N) (g : Fin N → ℝ) :
    retainExpect (B:=B) (retainedDose g) = ((N-B : ℕ)/(N : ℝ)) * ∑ i, g i := by
  unfold retainedDose
  simp_rw [retainExpect_sum, retainExpect_mul_const, one_retained hN, ← mul_sum]

theorem retainedDose_second (hN : 1 < N) (g : Fin N → ℝ) :
    let r₁ := ((N-B : ℕ)/(N : ℝ))
    let r₂ := (N-B : ℕ)*((N-B : ℕ)-1 : ℝ)/((N : ℝ)*(N-1))
    retainExpect (B:=B) (fun s => (retainedDose g s)^2) =
      r₂*(∑ i,g i)^2+(r₁-r₂)*∑ i,(g i)^2 := by
  dsimp only
  let r₁ := ((N-B : ℕ)/(N : ℝ))
  let r₂ := (N-B : ℕ)*((N-B : ℕ)-1 : ℝ)/((N : ℝ)*(N-1))
  have hpair (i j : Fin N) :
      retainExpect (fun s : Retained N B => retainedIndicator s i * retainedIndicator s j) =
        r₂ + if i=j then r₁-r₂ else 0 := by
    by_cases he : i=j
    · subst j
      have hsq (s : Retained N B) : retainedIndicator s i * retainedIndicator s i =
          retainedIndicator s i := by by_cases h : i ∈ s.val <;> simp [retainedIndicator,h]
      simp_rw [hsq, one_retained (by omega : 0<N)]
      simp [r₁]
    · rw [two_retained hN i j he]
      simp [he,r₂]
  have hprod (s : Retained N B) : (retainedDose g s)^2 =
      ∑ i, ∑ j, (retainedIndicator s i * retainedIndicator s j) * (g i*g j) := by
    unfold retainedDose
    rw [pow_two,sum_mul]
    apply sum_congr rfl
    intro i _
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    ring
  simp_rw [hprod,retainExpect_sum,retainExpect_mul_const,hpair,add_mul,sum_add_distrib]
  have hdiag (i : Fin N) :
      (∑ j : Fin N, (if i=j then r₁-r₂ else 0)*(g i*g j)) = (r₁-r₂)*(g i)^2 := by
    simp [ite_mul,pow_two]
  simp_rw [hdiag, ← mul_sum]
  simp_rw [← sum_mul]
  dsimp [r₁,r₂]
  ring

end Rhone.MarkovChain.DiploidAdultRetention
