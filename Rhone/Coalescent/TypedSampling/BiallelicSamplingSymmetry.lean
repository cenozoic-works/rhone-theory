/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.TypedSampling.ThreeSampleBiallelicMoments
public import Rhone.Coalescent.TypedAncestralChain.Link
public import Rhone.Coalescent.TwoLocusGenealogy.Limit

/-! # Allele-exchange symmetry of the two-locus sampling recursion -/

@[expose] public section
namespace Rhone.Coalescent.TypedAncestralChain

open Finset TwoLocusGenealogy BiallelicObservation

private def renameT {n K : ℕ} (e : Fin K ≃ Fin K) (τ : Fin n → Option (Fin K)) :
    Fin n → Option (Fin K) := fun i => (τ i).map e

private def renameSt {n KA KB : ℕ} (eA : Fin KA ≃ Fin KA) (eB : Fin KB ≃ Fin KB)
    (s : TSt n KA KB) : TSt n KA KB :=
  (s.1, renameT eA s.2.1, renameT eB s.2.2)

private theorem renameT_setT {n K : ℕ} (e : Fin K ≃ Fin K)
    (τ : Fin n → Option (Fin K)) (S : Finset (Fin n)) (a : Fin K) :
    renameT e (setT τ S a) = setT (renameT e τ) S (e a) := by
  funext i
  by_cases hi : i ∈ S <;> simp [renameT,setT,hi]

private theorem FitsT_rename {n K : ℕ} (e : Fin K ≃ Fin K)
    (σ : Fin n → Fin K) (τ : Fin n → Option (Fin K)) :
    FitsT (e ∘ σ) (renameT e τ) ↔ FitsT σ τ := by
  unfold FitsT
  constructor
  · intro h i a ha
    have hh : renameT e τ i = some (e a) := by simp [renameT,ha]
    exact e.injective (h i (e a) hh)
  · intro h i a ha
    cases he : τ i with
    | none => simp [renameT,he] at ha
    | some b =>
      have h1 : e b = a := by simpa [renameT,he] using ha
      change e (σ i) = a
      rw [h i b he, h1]

private theorem hitNT_rename_uniform {n : ℕ} (a b ρ : ℝ) (eA eB : Fin 2 ≃ Fin 2)
    (σA σB : Fin n → Fin 2) (k : ℕ) (s : TSt n 2 2) :
    hitNT (eA ∘ σA) (eB ∘ σB) a b ρ (fun _ => 1 / 2) (fun _ => 1 / 2) k
        (renameSt eA eB s) =
      hitNT σA σB a b ρ (fun _ => 1 / 2) (fun _ => 1 / 2) k s := by
  have hfits (t : TSt n 2 2) : Fits (eA ∘ σA) (eB ∘ σB) (renameSt eA eB t) ↔ Fits σA σB t := by
    change (FitsT (eA ∘ σA) (renameT eA t.2.1) ∧ FitsT (eB ∘ σB) (renameT eB t.2.2)) ↔ _
    rw [FitsT_rename, FitsT_rename]
    rfl
  induction k generalizing s with
  | zero =>
    simp only [hitNT_zero, hfits, show (renameSt eA eB s).1 = s.1 from rfl]
  | succ k ih =>
    by_cases hd : 0 < dtot a b ρ s.1
    · rw [hitNT_succ_of_pos k (show 0 < dtot a b ρ (renameSt eA eB s).1 from hd),
        hitNT_succ_of_pos k hd]
      congr 1
      let F := hitNT (eA ∘ σA) (eB ∘ σB) a b ρ (fun _ => 1 / 2) (fun _ => 1 / 2) k
      let G := hitNT σA σB a b ρ (fun _ => 1 / 2) (fun _ => 1 / 2) k
      have hA (p : Lin n) :
          (∑ i : Fin 2, (1 / 2 : ℝ) *
            F (mutAL s.1 p, setT (renameT eA s.2.1) p.1 i, renameT eB s.2.2)) =
          ∑ i : Fin 2, (1 / 2 : ℝ) * G (mutAL s.1 p, setT s.2.1 p.1 i, s.2.2) := by
        rw [← eA.sum_comp]
        apply sum_congr rfl
        intro i _
        rw [← renameT_setT]
        exact congrArg (fun x : ℝ => (1 / 2 : ℝ) * x) (ih (mutAL s.1 p, setT s.2.1 p.1 i, s.2.2))
      have hB (p : Lin n) :
          (∑ j : Fin 2, (1 / 2 : ℝ) *
            F (mutBL s.1 p, renameT eA s.2.1, setT (renameT eB s.2.2) p.2 j)) =
          ∑ j : Fin 2, (1 / 2 : ℝ) * G (mutBL s.1 p, s.2.1, setT s.2.2 p.2 j) := by
        rw [← eB.sum_comp]
        apply sum_congr rfl
        intro j _
        rw [← renameT_setT]
        exact congrArg (fun x : ℝ => (1 / 2 : ℝ) * x) (ih (mutBL s.1 p, s.2.1, setT s.2.2 p.2 j))
      unfold stepT
      change (∑ p ∈ s.1, ∑ q ∈ s.1.erase p, F (renameSt eA eB (coalL s.1 p q,s.2.1,s.2.2))) +
          a * (∑ p ∈ carA s.1, ∑ i, (1 / 2 : ℝ) *
            F (mutAL s.1 p, setT (renameT eA s.2.1) p.1 i, renameT eB s.2.2)) +
          b * (∑ p ∈ carB s.1, ∑ j, (1 / 2 : ℝ) *
            F (mutBL s.1 p, renameT eA s.2.1, setT (renameT eB s.2.2) p.2 j)) +
          ρ * (∑ p ∈ carC s.1, F (renameSt eA eB (recL s.1 p,s.2.1,s.2.2))) = _
      simp_rw [hA,hB, show ∀ t, F (renameSt eA eB t) = G t from ih]
      rfl
    · rw [hitNT_succ_of_nonpos k (show ¬ 0 < dtot a b ρ (renameSt eA eB s).1 from hd),
        hitNT_succ_of_nonpos k hd]
      simp only [hfits, show (renameSt eA eB s).1 = s.1 from rfl]

theorem qProb_cSample_rename_uniform {n : ℕ} {a b ρ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hρ : 0 ≤ ρ) (eA eB : Fin 2 ≃ Fin 2)
    (σA σB : Fin n → Fin 2) :
    qProb a b ρ (fun _ => 1 / 2) (fun _ => 1 / 2) (cSample (eA ∘ σA) (eB ∘ σB)) =
      qProb a b ρ (fun _ => 1 / 2) (fun _ => 1 / 2) (cSample σA σB) := by
  have he (k : ℕ) (u v : Fin n → Fin 2) :
      hitNT u v a b ρ (fun _ => 1 / 2) (fun _ => 1 / 2) k (initT n 2 2) =
        fitN a b ρ (fun _ => 1 / 2) (fun _ => 1 / 2) k (cSample u v) := by
    rw [hitNT_eq ha hb hρ k initT_wft, ite_eq_left initT_fits]
    change hitN u v a b ρ (fun _ => 1 / 2) (fun _ => 1 / 2) k (fullState n) = _
    rw [hitN_eq_fitN k fullState_wf fullState_clean, cfg_fullState]
  unfold qProb
  congr 1
  funext k
  rw [← he, ← he]
  exact hitNT_rename_uniform a b ρ eA eB σA σB k (initT n 2 2)

end Rhone.Coalescent.TypedAncestralChain
