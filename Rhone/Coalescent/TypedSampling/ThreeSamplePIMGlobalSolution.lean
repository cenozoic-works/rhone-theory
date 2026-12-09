/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.TypedSampling.ThreeSamplePIMLocusExchange
public import Rhone.Coalescent.TypedSampling.ThreeSamplePIMPropagation
public import Rhone.Coalescent.ARG.MarkedExposure

/-! # Identification of the marked three-sample contrast with qProb -/

@[expose] public section
namespace Rhone.Coalescent.TypedAncestralChain

open Finset TwoLocusGenealogy IntervalCounts IntervalProcess MeasureTheory
  ProbabilityTheory SmcPrime
open scoped NNReal

private theorem na_swapLoci (L : Finset (Lin 3)) : na (swapLoci L) = nb L := by
  rw [na,carA_swapLoci,swapLoci,card_map]
  rfl

private def FullOrEmpty (L : Finset (Lin 3)) : Prop :=
  (coverA L = univ ∨ coverA L = ∅) ∧ (coverB L = univ ∨ coverB L = ∅)

private def Accepts (L M : Finset (Lin 3)) : Prop :=
  (∃ p ∈ L, ∃ q ∈ L.erase p, M = coalL L p q) ∨
  (∃ p ∈ carC L, M = recL L p) ∨
  (∃ p ∈ carA L, p.1 = univ ∧ M = mutAL L p) ∨
  (∃ p ∈ carB L, p.2 = univ ∧ M = mutBL L p)

private theorem Accepts.wf {L M : Finset (Lin 3)} (hm : Accepts L M) (hL : WF L) : WF M := by
  rcases hm with ⟨p,hp,q,hq,rfl⟩ | ⟨p,hp,rfl⟩ | ⟨p,hp,_,rfl⟩ | ⟨p,hp,_,rfl⟩
  · exact hL.coal hp (mem_of_mem_erase hq)
  · exact hL.recomb (mem_carC.mp hp).1 (mem_carC.mp hp).2.1 (mem_carC.mp hp).2.2
  · exact hL.mutA (mem_carA.mp hp).1
  · exact hL.mutB (mem_carB.mp hp).1

private theorem Accepts.fullOrEmpty {L M : Finset (Lin 3)} (hm : Accepts L M)
    (hL : WF L) : FullOrEmpty M ↔ FullOrEmpty L := by
  rcases hm with ⟨p,hp,q,hq,rfl⟩ | ⟨p,hp,rfl⟩ | ⟨p,hp,he,rfl⟩ | ⟨p,hp,he,rfl⟩
  · simp only [FullOrEmpty,coverA_coal hp hq,coverB_coal hp hq]
  · have hm := (mem_carC.mp hp).1
    simp only [FullOrEmpty,coverA_rec hL hm,coverB_rec hL hm]
  · have hp' := (mem_carA.mp hp).1
    have hs : coverA L = univ := eq_univ_of_forall fun i =>
      mem_coverA.mpr ⟨p,hp',he.symm ▸ mem_univ i⟩
    simp [FullOrEmpty,coverA_mutA hL hp',coverB_mutA hL hp',hs,he]
  · have hp' := (mem_carB.mp hp).1
    have hs : coverB L = univ := eq_univ_of_forall fun i =>
      mem_coverB.mpr ⟨p,hp',he.symm ▸ mem_univ i⟩
    simp [FullOrEmpty,coverA_mutB hL hp',coverB_mutB hL hp',hs,he]

private theorem step_congr_accepted (a b ρ : ℝ) (L : Finset (Lin 3))
    (f g : Finset (Lin 3) → ℝ) (h : ∀ M, Accepts L M → f M = g M) :
    triplePIMContrastStep a b ρ f L = triplePIMContrastStep a b ρ g L := by
  unfold triplePIMContrastStep stepArg
  have hc : (∑ p ∈ L, ∑ q ∈ L.erase p, f (coalL L p q)) =
      ∑ p ∈ L, ∑ q ∈ L.erase p, g (coalL L p q) :=
    sum_congr rfl fun p hp => sum_congr rfl fun q hq => h _ (Or.inl ⟨p,hp,q,hq,rfl⟩)
  have hr : (∑ p ∈ carC L, f (recL L p)) = ∑ p ∈ carC L, g (recL L p) :=
    sum_congr rfl fun p hp => h _ (Or.inr (Or.inl ⟨p,hp,rfl⟩))
  have ha : (∑ p ∈ carA L with p.1 = univ, f (mutAL L p)) =
      ∑ p ∈ carA L with p.1 = univ, g (mutAL L p) :=
    sum_congr rfl fun p hp => h _ (Or.inr (Or.inr (Or.inl ⟨p,(mem_filter.mp hp).1,
      (mem_filter.mp hp).2,rfl⟩)))
  have hb : (∑ p ∈ carB L with p.2 = univ, f (mutBL L p)) =
      ∑ p ∈ carB L with p.2 = univ, g (mutBL L p) :=
    sum_congr rfl fun p hp => h _ (Or.inr (Or.inr (Or.inr ⟨p,(mem_filter.mp hp).1,
      (mem_filter.mp hp).2,rfl⟩)))
  rw [hc,hr,ha,hb]

private theorem na_le_three {L : Finset (Lin 3)} (hL : WF L) : na L ≤ 3 := by
  classical
  have hp (p : ↥(carA L)) : p.val.1.Nonempty := (mem_carA.mp p.property).2
  let f (p : ↥(carA L)) : ↥(univ : Finset (Fin 3)) :=
    ⟨(hp p).choose, mem_univ _⟩
  have hf : Function.Injective f := by
    intro p q he
    apply Subtype.ext
    by_contra hne
    have h := Finset.disjoint_left.mp
      (hL.disjA p.val (mem_carA.mp p.property).1 q.val (mem_carA.mp q.property).1 hne)
    have he' : (hp p).choose = (hp q).choose := congrArg Subtype.val he
    exact h (hp p).choose_spec (he'.symm ▸ (hp q).choose_spec)
  exact (Finset.card_le_card_of_injective hf).trans (by simp)

private theorem nb_le_three {L : Finset (Lin 3)} (hL : WF L) : nb L ≤ 3 := by
  rw [← na_swapLoci]
  exact na_le_three (WF_swapLoci hL)

private def labelBox (L : Finset (Lin 3)) (hL : WF L) : CountBox 3 :=
  let s := astCounts L
  have ha : s.1 + s.2.2 ≤ 3 := by rw [← na_eq_astCounts]; exact na_le_three hL
  have hb : s.2.1 + s.2.2 ≤ 3 := by rw [← nb_eq_astCounts]; exact nb_le_three hL
  (⟨s.1,by omega⟩,⟨s.2.1,by omega⟩,⟨s.2.2,by omega⟩)

private theorem boxVal_labelBox (L : Finset (Lin 3)) (hL : WF L) :
    boxVal (labelBox L hL) = astCounts L := rfl

private theorem carA_empty_of_cover_empty {L : Finset (Lin 3)} (h : coverA L = ∅) :
    carA L = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro p hp
  obtain ⟨i,hi⟩ := (mem_carA.mp hp).2
  have hm := mem_coverA.mpr ⟨p,(mem_carA.mp hp).1,hi⟩
  rw [h] at hm
  exact Finset.notMem_empty _ hm

private theorem carB_empty_of_cover_empty {L : Finset (Lin 3)} (h : coverB L = ∅) :
    carB L = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro p hp
  obtain ⟨i,hi⟩ := (mem_carB.mp hp).2
  have hm := mem_coverB.mpr ⟨p,(mem_carB.mp hp).1,hi⟩
  rw [h] at hm
  exact Finset.notMem_empty _ hm

private def RootA (L : Finset (Lin 3)) := ∀ p ∈ L, p.1 = ∅ ∨ p.1 = univ

private theorem rootA_of_le {L : Finset (Lin 3)} (hh : coverA L = univ ∨ coverA L = ∅)
    (ha : na L ≤ 1) : RootA L := by
  intro p hp
  by_cases he : p.1 = ∅
  · exact Or.inl he
  · right
    have hpa := mem_carA.mpr ⟨hp,nonempty_iff_ne_empty.mpr he⟩
    rcases hh with hf | hf
    · apply eq_univ_of_forall
      intro j
      have hm : j ∈ coverA L := hf.symm ▸ mem_univ j
      obtain ⟨q,hq,hj⟩ := mem_coverA.mp hm
      have hq' := mem_carA.mpr ⟨hq,⟨j,hj⟩⟩
      exact (card_le_one_iff.mp ha hq' hpa) ▸ hj
    · rw [carA_empty_of_cover_empty hf] at hpa
      exact (Finset.notMem_empty _ hpa).elim

private theorem na_le_one_of_rootA {L : Finset (Lin 3)} (hL : WF L) (hA : RootA L) :
    na L ≤ 1 := by
  apply card_le_one_iff.mpr
  intro p q hp hq
  by_contra hn
  have hpf := (hA p (mem_carA.mp hp).1).resolve_left (mem_carA.mp hp).2.ne_empty
  have hqf := (hA q (mem_carA.mp hq).1).resolve_left (mem_carA.mp hq).2.ne_empty
  exact (Finset.disjoint_left.mp (hL.disjA p (mem_carA.mp hp).1 q (mem_carA.mp hq).1 hn))
    (hpf.symm ▸ mem_univ (0 : Fin 3)) (hqf.symm ▸ mem_univ (0 : Fin 3))

private theorem Accepts.rootA {L M : Finset (Lin 3)} (hm : Accepts L M) (hA : RootA L) :
    RootA M := by
  classical
  intro r hr
  rcases hm with ⟨p,hp,q,hq,rfl⟩ | ⟨p,hp,rfl⟩ | ⟨p,hp,he,rfl⟩ | ⟨p,hp,he,rfl⟩
  · rw [coalL,mem_insert] at hr
    rcases hr with rfl | hr
    · rcases hA p hp with e | e <;> rcases hA q (mem_of_mem_erase hq) with f | f <;> simp [e,f]
    · exact hA r (mem_of_mem_erase (mem_of_mem_erase hr))
  · rw [recL,mem_insert,mem_insert] at hr
    rcases hr with rfl | rfl | hr
    · exact hA p (mem_carC.mp hp).1
    · exact Or.inl rfl
    · exact hA r (mem_of_mem_erase hr)
  · unfold mutAL at hr
    split_ifs at hr
    · exact hA r (mem_of_mem_erase hr)
    · rcases mem_insert.mp hr with rfl | hr
      · exact Or.inl rfl
      · exact hA r (mem_of_mem_erase hr)
  · unfold mutBL at hr
    split_ifs at hr
    · exact hA r (mem_of_mem_erase hr)
    · rcases mem_insert.mp hr with rfl | hr
      · exact hA p (mem_carB.mp hp).1
      · exact hA r (mem_of_mem_erase hr)

private theorem Accepts.swap {L M : Finset (Lin 3)} (hm : Accepts L M) :
    Accepts (swapLoci L) (swapLoci M) := by
  rcases hm with ⟨p,hp,q,hq,rfl⟩ | ⟨p,hp,rfl⟩ | ⟨p,hp,he,rfl⟩ | ⟨p,hp,he,rfl⟩
  · apply Or.inl
    refine ⟨(swapLin 3) p,mem_map.mpr ⟨p,hp,rfl⟩,(swapLin 3) q,?_,swapLoci_coal _ _ _⟩
    exact mem_erase.mpr ⟨(swapLin 3).injective.ne (ne_of_mem_erase hq),
      mem_map.mpr ⟨q,mem_of_mem_erase hq,rfl⟩⟩
  · apply Or.inr ∘ Or.inl
    refine ⟨(swapLin 3) p, ?_, swapLoci_rec _ _⟩
    rw [carC_swapLoci]
    exact mem_map.mpr ⟨p,hp,rfl⟩
  · apply Or.inr ∘ Or.inr ∘ Or.inr
    refine ⟨(swapLin 3) p, ?_, he, swapLoci_mutA _ _⟩
    rw [carB_swapLoci]
    exact mem_map.mpr ⟨p,hp,rfl⟩
  · apply Or.inr ∘ Or.inr ∘ Or.inl
    refine ⟨(swapLin 3) p, ?_, he, swapLoci_mutB _ _⟩
    rw [carA_swapLoci]
    exact mem_map.mpr ⟨p,hp,rfl⟩

private theorem coverA_swap (L : Finset (Lin 3)) : coverA (swapLoci L) = coverB L := by
  classical
  ext i
  rw [mem_coverA,mem_coverB]
  constructor
  · rintro ⟨p,hp,hi⟩
    obtain ⟨q,hq,rfl⟩ := mem_map.mp hp
    exact ⟨q,hq,hi⟩
  · rintro ⟨p,hp,hi⟩
    exact ⟨(swapLin 3) p,mem_map.mpr ⟨p,hp,rfl⟩,hi⟩

private theorem branchExposurePotential_after_right {a b ρ : ℝ} (hρ : 0 ≤ ρ)
    (ha : 0 < a) (hb : 0 < b) {L : Finset (Lin 3)} (hL : WF L) (h₁ : nb L ≤ 1) :
    branchExposurePotential ρ hρ 3 a b (astCounts L) =
      marginalContrastContinuation a (na L) := by
  let x := labelBox L hL
  have hx : boxVal x = astCounts L := rfl
  have hA : (boxVal x).1 + (boxVal x).2.2 ≤ 3 := by rw [hx,← na_eq_astCounts]; exact na_le_three hL
  have hB : (boxVal x).2.1 + (boxVal x).2.2 ≤ 1 := by rwa [hx,← nb_eq_astCounts]
  rw [← hx, branchExposurePotential_swap ρ hρ ha hb x hA (hB.trans (by decide))]
  change branchExposurePotential ρ hρ 3 b a (boxVal (swapCountBox x)) = _
  rw [branchExposurePotential_after_left_MRCA ρ hρ hb.le ha (swapCountBox x) hB hA]
  change marginalContrastContinuation a ((boxVal x).1 + (boxVal x).2.2) = _
  rw [hx, ← na_eq_astCounts]

theorem weighted_qProb_tripleContrast_eq_branchExposurePotential {a b ρ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hρ : 0 ≤ ρ) :
    (∑ w, tripleContrastWeight w * qProb a b ρ (fun _ => 1 / 4)
      (fun _ => 1 / 4) (cSample w.1 w.2)) =
      branchExposurePotential ρ hρ 3 a b (0,0,3) := by
  classical
  let P := branchExposurePotential ρ hρ 3 a b
  let ψ (L : Finset (Lin 3)) : ℝ := if FullOrEmpty L then P (astCounts L) else 0
  have hs : FullOrEmpty (fullState 3) := by unfold FullOrEmpty; decide
  have he : astCounts (fullState 3) = (0,0,3) := by decide
  change _ = P (0,0,3)
  rw [← he, ← show ψ (fullState 3) = P (astCounts (fullState 3)) from ite_eq_left hs]
  apply weighted_qProb_eq_of_triplePIMContrast_solution ha hb hρ ψ
  · unfold ψ
    rw [ite_eq_left (show FullOrEmpty ∅ by simp [FullOrEmpty])]
    exact branchExposurePotential_eq_one ρ hρ ha.le hb.le
      (j := ((0,0,0) : CountBox 3)) (by decide) (by decide)
  · intro L hL
    by_cases hg : FullOrEmpty L
    · have hψ (M : Finset (Lin 3)) (hm : Accepts L M) :
          ψ M = P (astCounts M) := ite_eq_left ((hm.fullOrEmpty hL).mpr hg)
      rw [show ψ L = P (astCounts L) from ite_eq_left hg, step_congr_accepted a b ρ L ψ _ hψ]
      by_cases h₁ : 2 ≤ na L
      · by_cases h₂ : 2 ≤ nb L
        · exact triplePIMContrast_active_eq_countPotential hρ ha.le hb.le hL h₁ h₂
            (labelBox L hL) rfl (na_le_three hL) (nb_le_three hL)
        · have h₂' : nb L ≤ 1 := by omega
          have hroot := rootA_of_le (L := swapLoci L) (by rw [coverA_swap]; exact hg.2)
            (by rw [na_swapLoci]; exact h₂')
          have hB : ∀ p ∈ carB L, p.2 = univ := by
            intro p hp
            have hh := hroot ((swapLin 3) p) (mem_map.mpr ⟨p,(mem_carB.mp hp).1,rfl⟩)
            exact hh.resolve_left (mem_carB.mp hp).2.ne_empty
          have hA := hg.1.imp id (fun h => carA_empty_of_cover_empty h)
          rw [step_congr_accepted a b ρ L (fun M => P (astCounts M))
            (fun M => marginalContrastContinuation a (na M)) (fun M hm => by
              apply branchExposurePotential_after_right hρ ha hb (hm.wf hL)
              rw [← na_swapLoci]
              exact na_le_one_of_rootA (WF_swapLoci (hm.wf hL)) (hm.swap.rootA hroot))]
          exact triplePIMContrast_after_right_MRCA_eq_countPotential hρ ha hb hL hB hA
            (labelBox L hL) rfl (na_le_three hL) h₂'
      · have h₁' : na L ≤ 1 := by omega
        have hroot := rootA_of_le hg.1 h₁'
        have hA : ∀ p ∈ carA L, p.1 = univ := fun p hp =>
          (hroot p (mem_carA.mp hp).1).resolve_left (mem_carA.mp hp).2.ne_empty
        have hB := hg.2.imp id (fun h => carB_empty_of_cover_empty h)
        rw [step_congr_accepted a b ρ L (fun M => P (astCounts M))
          (fun M => marginalContrastContinuation b (nb M)) (fun M hm => by
            have hw := hm.wf hL
            let z := labelBox M hw
            have he : boxVal z = astCounts M := rfl
            change branchExposurePotential ρ hρ 3 a b (astCounts M) = _
            rw [← he,branchExposurePotential_after_left_MRCA ρ hρ ha.le hb z
              (by rw [he,← na_eq_astCounts]; exact na_le_one_of_rootA hw (hm.rootA hroot))
              (by rw [he,← nb_eq_astCounts]; exact nb_le_three hw),he,← nb_eq_astCounts])]
        exact triplePIMContrast_after_left_MRCA_eq_countPotential hρ ha.le hb hL hA hB
          (labelBox L hL) rfl h₁' (nb_le_three hL)
    · have hz (M : Finset (Lin 3)) (hm : Accepts L M) : ψ M = 0 :=
        ite_eq_right (fun hh => hg ((hm.fullOrEmpty hL).mp hh))
      rw [step_congr_accepted a b ρ L ψ (fun _ => 0) hz,
        show ψ L = 0 from ite_eq_right hg]
      simp [triplePIMContrastStep,stepArg]

theorem fullARG_integral_tripleContrast_eq_weighted_qProb (R : ℝ) (hR : 0 ≤ R)
    (qx qy : GenomicProbe) (hxy : qx < qy) (a b : ℝ≥0) (ha : 0 < a) (hb : 0 < b) :
    (∫ w, tripleContrastWeight w ∂(fullARGGenealogyLaw 3 R).bind
      (twoProbePIMObservationKernel qx qy
        (PMF.uniformOfFintype (Fin 4))
        (PMF.uniformOfFintype (Fin 4)) a b)) =
    ∑ w, tripleContrastWeight w * qProb (a : ℝ) (b : ℝ)
      (R * ((qy.val : ℝ) - (qx.val : ℝ))) (fun _ => 1 / 4) (fun _ => 1 / 4)
      (cSample w.1 w.2) := by
  rw [Rhone.Coalescent.SmcPrime.fullARG_integral_tripleContrast_eq_countPotential R hR qx qy hxy]
  exact (weighted_qProb_tripleContrast_eq_branchExposurePotential
    (by exact_mod_cast ha) (by exact_mod_cast hb)
    (mul_nonneg hR (sub_nonneg.mpr (Rat.cast_le.mpr hxy.le)))).symm

end Rhone.Coalescent.TypedAncestralChain
