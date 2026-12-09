/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Coalescent.ExchangeablePartition.FinitePalettePartitionInversion
public import Rhone.Coalescent.CanningsAncestral
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Tactic.FieldSimp

/-! # Exact probabilities of any merger and one binary merger under uniform colouring -/

@[expose] public section

namespace Rhone.Coalescent

open Finset MeasureTheory
open scoped ENNReal

local notation "Parts" b => Finpartition (univ : Finset (Fin b))

theorem card_uniformPaintbox_kernel {b m : ℕ} (π : Parts b) :
    Nat.card {f : Fin b → Fin m // kerPartition f = π} = m.descFactorial π.parts.card := by
  have he (f : Fin b → Fin m) :
      (kerPartition f = π) ↔ ∀ a c, f a = f c ↔ π.part a = π.part c := by
    have hk (a c : Fin b) : f a = f c ↔ (kerPartition f).part a = (kerPartition f).part c :=
      (mem_part_kerPartition f).symm.trans (mem_part_iff_part_eq.trans eq_comm)
    refine ⟨fun h a c => by rw [← h]; exact hk a c, fun h => ?_⟩
    apply finpartition_eq_of_mem_part_iff
    intro a c
    rw [mem_part_kerPartition, h, mem_part_iff_part_eq]
    exact eq_comm
  exact (Nat.card_congr (Equiv.subtypeEquivRight he)).trans (card_exactPaletteColorings π)

theorem card_uniformPaintbox_kernel_mem {b m : ℕ} (S : Finset (Parts b)) :
    Nat.card {f : Fin b → Fin m // kerPartition f ∈ S} =
      ∑ π ∈ S, m.descFactorial π.parts.card := by
  classical
  let e : {f : Fin b → Fin m // kerPartition f ∈ S} ≃
      (Σ π : S, {f : Fin b → Fin m // kerPartition f = π.val}) := by
    refine ⟨fun f => ⟨⟨kerPartition f.val, f.property⟩, ⟨f.val, rfl⟩⟩,
      fun x => ⟨x.2.val, x.2.property.symm ▸ x.1.property⟩, fun _ => rfl, ?_⟩
    rintro ⟨⟨π, hπ⟩, ⟨f, hf⟩⟩
    change kerPartition f = π at hf
    subst π
    rfl
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp_rw [← Nat.card_eq_fintype_card, card_uniformPaintbox_kernel]
  exact sum_attach S (fun π => m.descFactorial π.parts.card)

theorem card_uniformPaintbox_no_loss (b m : ℕ) :
    Nat.card {f : Fin b → Fin m // kerPartition f = (⊥ : Parts b)} = m.descFactorial b := by
  rw [card_uniformPaintbox_kernel, Finpartition.card_bot, card_univ, Fintype.card_fin]

theorem card_uniformPaintbox_one_pair (b m : ℕ) :
    Nat.card {f : Fin b → Fin m // kerPartition f ∈ merges (⊥ : Parts b)} =
      b.choose 2 * m.descFactorial (b - 1) := by
  rw [card_uniformPaintbox_kernel_mem]
  have h (π : Parts b) (hπ : π ∈ merges (⊥ : Parts b)) :
      π.parts.card = b - 1 := by
    have h := card_parts_of_mem_merges hπ
    rw [Finpartition.card_bot, card_univ, Fintype.card_fin] at h
    omega
  rw [sum_congr rfl (fun π hπ => congrArg (m.descFactorial) (h π hπ)),
    sum_const, nsmul_eq_mul, card_merges, Finpartition.card_bot, card_univ, Fintype.card_fin]
  rfl

theorem card_uniformPaintbox_any_loss (b m : ℕ) :
    Nat.card {f : Fin b → Fin m // kerPartition f ≠ (⊥ : Parts b)} =
      m ^ b - m.descFactorial b := by
  classical
  simp only [Nat.card_eq_fintype_card]
  rw [Fintype.card_subtype_compl (fun f : Fin b → Fin m => kerPartition f = (⊥ : Parts b)),
    Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← Nat.card_eq_fintype_card,
    card_uniformPaintbox_no_loss]

noncomputable def uniformPaintboxColorLaw (b m : ℕ) (hm : 0 < m)
    [MeasurableSpace (Fin b → Fin m)] : Measure (Fin b → Fin m) := by
  letI : Nonempty (Fin b → Fin m) := ⟨fun _ => ⟨0, hm⟩⟩
  exact (PMF.uniformOfFintype (Fin b → Fin m)).toMeasure

theorem uniformPaintboxColorLaw_real_eq_card (b m : ℕ) (hm : 0 < m)
    [MeasurableSpace (Fin b → Fin m)] [DiscreteMeasurableSpace (Fin b → Fin m)]
    (E : Set (Fin b → Fin m)) :
    (uniformPaintboxColorLaw b m hm).real E = (Nat.card E : ℝ) / (m : ℝ) ^ b := by
  classical
  let : Nonempty (Fin b → Fin m) := ⟨fun _ => ⟨0, hm⟩⟩
  rw [uniformPaintboxColorLaw, measureReal_def, PMF.toMeasure_uniformOfFintype_apply E
      MeasurableSet.of_discrete, ENNReal.toReal_div, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast, ← Nat.card_eq_fintype_card, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_fin, Nat.cast_pow]

theorem uniformPaintboxColorLaw_any_loss (b m : ℕ) (hm : 0 < m)
    [MeasurableSpace (Fin b → Fin m)] [DiscreteMeasurableSpace (Fin b → Fin m)] :
    (uniformPaintboxColorLaw b m hm).real {f | kerPartition f ≠ (⊥ : Parts b)} =
      1 - (m.descFactorial b : ℝ) / (m : ℝ) ^ b := by
  rw [uniformPaintboxColorLaw_real_eq_card]
  change (Nat.card {f : Fin b → Fin m // kerPartition f ≠ (⊥ : Parts b)} : ℝ) / (m : ℝ)^b = _
  rw [card_uniformPaintbox_any_loss]
  have hc : m.descFactorial b ≤ m ^ b := by
    classical
    rw [← card_uniformPaintbox_no_loss, Nat.card_eq_fintype_card]
    simpa only [Fintype.card_fun, Fintype.card_fin] using
      (Fintype.card_le_of_injective (fun f : {f : Fin b → Fin m // kerPartition f = (⊥ : Parts b)}
        => f.val) Subtype.val_injective)
  rw [Nat.cast_sub hc, Nat.cast_pow, sub_div, div_self (pow_ne_zero _ (by exact_mod_cast hm.ne'))]

theorem uniformPaintboxColorLaw_one_pair (b m : ℕ) (hm : 0 < m)
    [MeasurableSpace (Fin b → Fin m)] [DiscreteMeasurableSpace (Fin b → Fin m)] :
    (uniformPaintboxColorLaw b m hm).real {f | kerPartition f ∈ merges (⊥ : Parts b)} =
      (b.choose 2 : ℝ) * (m.descFactorial (b - 1) : ℝ) / (m : ℝ) ^ b := by
  rw [uniformPaintboxColorLaw_real_eq_card]
  change (Nat.card {f : Fin b → Fin m // kerPartition f ∈ merges (⊥ : Parts b)} : ℝ) /
    (m : ℝ)^b = _
  rw [card_uniformPaintbox_one_pair, Nat.cast_mul]

end Rhone.Coalescent
