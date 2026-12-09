/-
Copyright (c) 2025 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
/-
Provenance:
  source: https://github.com/cameronfreer/exchangeability
  commit: e0532e59ceff23edab44dda9ab0655debbc9cc22
  path: Exchangeability/Tail/TailSigma.lean
  license: Apache-2.0
  authors: Cameron Freer
  bib: freer2026_exchangeability_martingale
  declarations: Rhone.Coalescent.External.Exchangeability.Tail.MeasurableSpace.preimage_injective_of_surjective <- Exchangeability.Tail.MeasurableSpace.preimage_injective_of_surjective, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/Tail/TailSigma.lean]
    Rhone.Coalescent.External.Exchangeability.Tail.nat_add_assoc <- Exchangeability.Tail.nat_add_assoc, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/Tail/TailSigma.lean]
    Rhone.Coalescent.External.Exchangeability.Tail.tailProcess_eq_iInf_revFiltration <- Exchangeability.Tail.tailProcess_eq_iInf_revFiltration, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/Tail/TailSigma.lean]
    Rhone.Coalescent.External.Exchangeability.Tail.tailFamily_antitone <- Exchangeability.Tail.tailFamily_antitone, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/Tail/TailSigma.lean]
    _private.Rhone.Coalescent.External.Exchangeability.Tail.TailSigma.0.Rhone.Coalescent.External.Exchangeability.Tail.measurableSet_comap_iInf_of_canonical <- _private.Exchangeability.Tail.TailSigma.0.Exchangeability.Tail.measurableSet_comap_iInf_of_canonical, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/Tail/TailSigma.lean]
    Rhone.Coalescent.External.Exchangeability.Tail.tailProcess_le_tailFamily <- Exchangeability.Tail.tailProcess_le_tailFamily, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/Tail/TailSigma.lean]
    Rhone.Coalescent.External.Exchangeability.Tail.tailProcess <- Exchangeability.Tail.tailProcess, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/Tail/TailSigma.lean]
    _private.Rhone.Coalescent.External.Exchangeability.Tail.TailSigma.0.Rhone.Coalescent.External.Exchangeability.Tail.comap_witnesses_eq_of_surjective <- _private.Exchangeability.Tail.TailSigma.0.Exchangeability.Tail.comap_witnesses_eq_of_surjective, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/Tail/TailSigma.lean]
    Rhone.Coalescent.External.Exchangeability.Tail.iInf_comap_eq_comap_iInf_of_surjective <- Exchangeability.Tail.iInf_comap_eq_comap_iInf_of_surjective, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/Tail/TailSigma.lean]
    Rhone.Coalescent.External.Exchangeability.Tail.tailProcess_le_ambient <- Exchangeability.Tail.tailProcess_le_ambient, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/Tail/TailSigma.lean]
    Rhone.Coalescent.External.Exchangeability.Tail.tailFamily <- Exchangeability.Tail.tailFamily, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/Tail/TailSigma.lean]
    _private.Rhone.Coalescent.External.Exchangeability.Tail.TailSigma.0.Rhone.Coalescent.External.Exchangeability.Tail.comap_iInf_witnesses <- _private.Exchangeability.Tail.TailSigma.0.Exchangeability.Tail.comap_iInf_witnesses [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/Tail/TailSigma.lean]
  changes: Ported from Lean v4.30.0 to v4.35.0-rc3; wrapped declarations in
    Rhone.Coalescent.External; updated Mathlib proof APIs without changing statements;
    converted to public modules; shortened comments.
Source: freer2026_exchangeability_martingale, “Exchangeability/Tail/TailSigma.lean”.
-/
module
public import Mathlib.MeasureTheory.MeasurableSpace.Pi
public import Mathlib.MeasureTheory.Measure.MeasureSpace
/-! # Imported exchangeability: Tail / TailSigma -/
@[expose] public section
namespace Rhone.Coalescent.External
namespace Exchangeability.Tail
open _root_.MeasureTheory
section Tail
variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
section NatIndexArithmetic
/--
Source: freer2026_exchangeability_martingale, “Exchangeability/Tail/TailSigma.lean: nat_add_assoc”.
-/
@[simp] lemma nat_add_assoc (n m k : ℕ) : n + (m + k) = (n + m) + k := (add_assoc n m k).symm
end NatIndexArithmetic
@[reducible] def tailFamily (X : ℕ → Ω → α) (n : ℕ) : MeasurableSpace Ω :=
  iSup (fun k : ℕ => MeasurableSpace.comap (fun ω => X (n + k) ω) inferInstance)
@[reducible] def tailProcess (X : ℕ → Ω → α) : MeasurableSpace Ω :=
  iInf (tailFamily X)
omit [MeasurableSpace Ω] in
/-- Source: freer2026_exchangeability_martingale, “Exchangeability/Tail/TailSigma.lean:
tailFamily_antitone”. -/
lemma tailFamily_antitone (X : ℕ → Ω → α) :
    Antitone (tailFamily X) := by
  intro n m hnm
  simp only [tailFamily]
  apply iSup_le
  intro k
  have : n + (k + (m - n)) = m + k := by omega
  calc MeasurableSpace.comap (fun ω => X (m + k) ω) inferInstance
      = MeasurableSpace.comap (fun ω => X (n + (k + (m - n))) ω) inferInstance := by rw [← this]
    _ ≤ _ := le_iSup (fun j => MeasurableSpace.comap (fun ω => X (n + j) ω) inferInstance) (k +
        (m - n))
omit [MeasurableSpace Ω] in
/-- Source: freer2026_exchangeability_martingale, “Exchangeability/Tail/TailSigma.lean:
tailProcess_le_tailFamily”. -/
lemma tailProcess_le_tailFamily (X : ℕ → Ω → α) (n : ℕ) :
    tailProcess X ≤ tailFamily X n :=
  iInf_le (tailFamily X) n
namespace MeasurableSpace
/-- Source: freer2026_exchangeability_martingale, “Exchangeability/Tail/TailSigma.lean:
preimage_injective_of_surjective”. -/
lemma preimage_injective_of_surjective {α β} {f : α → β}
    (hf : Function.Surjective f) :
  Function.Injective (fun (s : Set β) => f ⁻¹' s) := by
  intro s t hpre
  have : f ⁻¹' s = f ⁻¹' t := hpre
  ext y
  rcases hf y with ⟨x, rfl⟩
  have := congrArg (fun A => x ∈ A) this
  simpa using this
end MeasurableSpace
omit [MeasurableSpace Ω] [MeasurableSpace α] in
/-- Source: freer2026_exchangeability_martingale, “Exchangeability/Tail/TailSigma.lean:
comap_iInf_witnesses”. -/
private lemma comap_iInf_witnesses {ι : Type*} {α β : Type*} {f : α → β}
    (m : ι → MeasurableSpace β) (s : Set α)
    (hs_all : ∀ i, MeasurableSet[MeasurableSpace.comap f (m i)] s) :
    ∃ (T : ι → Set β), (∀ i, MeasurableSet[m i] (T i)) ∧ (∀ i, s = f ⁻¹' (T i)) := by
  have : ∀ i, ∃ (T : Set β), MeasurableSet[m i] T ∧ s = f ⁻¹' T := by
    intro i
    have hi := hs_all i
    rw [MeasurableSpace.measurableSet_comap] at hi
    rcases hi with ⟨T, hT, hpre⟩
    exact ⟨T, hT, hpre.symm⟩
  choose T hTmeas hspre using this
  exact ⟨T, hTmeas, hspre⟩
/-- Source: freer2026_exchangeability_martingale, “Exchangeability/Tail/TailSigma.lean:
comap_witnesses_eq_of_surjective”. -/
private lemma comap_witnesses_eq_of_surjective {ι : Type*} {α β : Type*} {f : α → β}
    (hf : Function.Surjective f) (T : ι → Set β) (s : Set α)
    (hspre : ∀ i, s = f ⁻¹' (T i)) :
    ∀ i j, T i = T j := by
  intro i j
  have hinj := MeasurableSpace.preimage_injective_of_surjective (α := α) (β := β) hf
  have : f ⁻¹' T i = f ⁻¹' T j := by rw [← hspre i, ← hspre j]
  exact hinj this
/-- Source: freer2026_exchangeability_martingale, “Exchangeability/Tail/TailSigma.lean:
measurableSet_comap_iInf_of_canonical”. -/
private lemma measurableSet_comap_iInf_of_canonical {ι : Type*} [Nonempty ι]
    {α β : Type*} {f : α → β} (m : ι → MeasurableSpace β)
    (T0 : Set β) (hT0 : ∀ i, MeasurableSet[m i] T0) (s : Set α) (hs : s = f ⁻¹' T0) :
    MeasurableSet[MeasurableSpace.comap f (iInf m)] s := by
  refine ⟨T0, ?_, hs.symm⟩
  rw [MeasurableSpace.measurableSet_iInf]
  exact hT0
omit [MeasurableSpace Ω] [MeasurableSpace α] in
/-- Source: freer2026_exchangeability_martingale, “Exchangeability/Tail/TailSigma.lean:
iInf_comap_eq_comap_iInf_of_surjective”. -/
lemma iInf_comap_eq_comap_iInf_of_surjective
    {ι : Type*} [Nonempty ι] {α β : Type*} {f : α → β}
    (hf : Function.Surjective f)
    (m : ι → MeasurableSpace β) :
  iInf (fun i => MeasurableSpace.comap f (m i))
    = MeasurableSpace.comap f (iInf m) := by
  classical
  have hge :
      MeasurableSpace.comap f (iInf m)
        ≤ iInf (fun i => MeasurableSpace.comap f (m i)) := by
    refine le_iInf (fun i => ?_)
    exact MeasurableSpace.comap_mono (iInf_le _ i)
  have hle :
      iInf (fun i => MeasurableSpace.comap f (m i))
        ≤ MeasurableSpace.comap f (iInf m) := by
    intro s hs
    have hs_all : ∀ i, MeasurableSet[MeasurableSpace.comap f (m i)] s := by
      rw [MeasurableSpace.measurableSet_iInf] at hs
      exact hs
    obtain ⟨T, hTmeas, hspre⟩ := comap_iInf_witnesses m s hs_all
    have Tall := comap_witnesses_eq_of_surjective hf T s hspre
    rcases ‹Nonempty ι› with ⟨i₀⟩
    let T0 : Set β := T i₀
    have T_all : ∀ i, T i = T0 := fun i => Tall i i₀
    have s_pre : s = f ⁻¹' T0 := by simpa [T_all i₀] using hspre i₀
    have T0_meas_all : ∀ i, MeasurableSet[m i] T0 := fun i => by simpa [T_all i] using hTmeas i
    exact measurableSet_comap_iInf_of_canonical m T0 T0_meas_all s s_pre
  exact le_antisymm hle hge
omit [MeasurableSpace Ω] in
/-- Source: freer2026_exchangeability_martingale, “Exchangeability/Tail/TailSigma.lean:
tailProcess_eq_iInf_revFiltration”. -/
lemma tailProcess_eq_iInf_revFiltration
    (X : ℕ → Ω → α)
    (revFiltration : (ℕ → Ω → α) → ℕ → MeasurableSpace Ω)
    (hrev :
      ∀ m, revFiltration X m
            =
          iSup (fun k : ℕ =>
            MeasurableSpace.comap (fun ω => X (m + k) ω) inferInstance)) :
    tailProcess X = iInf (fun m => revFiltration X m) := by
  simp only [tailProcess]
  congr 1
  funext m
  simp only [tailFamily]
  rw [hrev m]
/-- Source: freer2026_exchangeability_martingale, “Exchangeability/Tail/TailSigma.lean:
tailProcess_le_ambient”. -/
lemma tailProcess_le_ambient (X : ℕ → Ω → α) (hX : ∀ k, Measurable (X k)) :
    tailProcess X ≤ (inferInstance : MeasurableSpace Ω) := by
  apply iInf_le_of_le 0
  apply iSup_le
  intro k
  rw [MeasurableSpace.comap_le_iff_le_map]
  exact (hX (0 + k)).le_map
end Tail
end Exchangeability.Tail
end Rhone.Coalescent.External
