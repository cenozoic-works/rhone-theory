/-
Copyright (c) 2025 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
/-
Provenance:
  source: https://github.com/cameronfreer/exchangeability
  commit: e0532e59ceff23edab44dda9ab0655debbc9cc22
  path: Exchangeability/Contractability.lean
  license: Apache-2.0
  authors: Cameron Freer
  bib: freer2026_exchangeability_martingale
  declarations: Rhone.Coalescent.External.Exchangeability.Contractable.shift_segment_eq <- Exchangeability.Contractable.shift_segment_eq, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/Contractability.lean]
    Rhone.Coalescent.External.Exchangeability.Exchangeable.refl <- Exchangeability.Exchangeable.refl, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/Contractability.lean]
    Rhone.Coalescent.External.Exchangeability.FullyExchangeable.exchangeable <- Exchangeability.FullyExchangeable.exchangeable, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/Contractability.lean]
    _private.Rhone.Coalescent.External.Exchangeability.Contractability.0.Rhone.Coalescent.External.Exchangeability.strictMono_all_lt_succ_last <- _private.Exchangeability.Contractability.0.Exchangeability.strictMono_all_lt_succ_last, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/Contractability.lean]
    Rhone.Coalescent.External.Exchangeability.Contractable <- Exchangeability.Contractable, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/Contractability.lean]
    Rhone.Coalescent.External.Exchangeability.FullyExchangeable <- Exchangeability.FullyExchangeable, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/Contractability.lean]
    Rhone.Coalescent.External.Exchangeability.Contractable.comp <- Exchangeability.Contractable.comp, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/Contractability.lean]
    Rhone.Coalescent.External.Exchangeability.Exchangeable.comp <- Exchangeability.Exchangeable.comp, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/Contractability.lean]
    Rhone.Coalescent.External.Exchangeability.extendFinPerm <- Exchangeability.extendFinPerm, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/Contractability.lean]
    Rhone.Coalescent.External.Exchangeability.exists_perm_extending_strictMono <- Exchangeability.exists_perm_extending_strictMono, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/Contractability.lean]
    Rhone.Coalescent.External.Exchangeability.ExchangeableAt.apply <- Exchangeability.ExchangeableAt.apply, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/Contractability.lean]
    Rhone.Coalescent.External.Exchangeability.Exchangeable <- Exchangeability.Exchangeable, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/Contractability.lean]
    Rhone.Coalescent.External.Exchangeability.ExchangeableAt <- Exchangeability.ExchangeableAt, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/Contractability.lean]
    Rhone.Coalescent.External.Exchangeability.Contractable.allStrictMono_eq <- Exchangeability.Contractable.allStrictMono_eq, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/Contractability.lean]
    Rhone.Coalescent.External.Exchangeability.Contractable.determined_by_increasing <- Exchangeability.Contractable.determined_by_increasing, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/Contractability.lean]
    Rhone.Coalescent.External.Exchangeability.Contractable.symm <- Exchangeability.Contractable.symm, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/Contractability.lean]
    Rhone.Coalescent.External.Exchangeability.Contractable.map_pair <- Exchangeability.Contractable.map_pair, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/Contractability.lean]
    Rhone.Coalescent.External.Exchangeability.Contractable.shift_and_select <- Exchangeability.Contractable.shift_and_select, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/Contractability.lean]
    Rhone.Coalescent.External.Exchangeability.Contractable.subsequence_eq <- Exchangeability.Contractable.subsequence_eq, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/Contractability.lean]
    Rhone.Coalescent.External.Exchangeability.Contractable.prefix <- Exchangeability.Contractable.prefix, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/Contractability.lean]
    Rhone.Coalescent.External.Exchangeability.Contractable.map_single <- Exchangeability.Contractable.map_single, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/Contractability.lean]
    Rhone.Coalescent.External.Exchangeability.contractable_of_exchangeable <- Exchangeability.contractable_of_exchangeable, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/Contractability.lean]
    _private.Rhone.Coalescent.External.Exchangeability.Contractability.0.Rhone.Coalescent.External.Exchangeability.strictMono_length_le_max_succ <- _private.Exchangeability.Contractability.0.Exchangeability.strictMono_length_le_max_succ [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/Contractability.lean]
  changes: Ported from Lean v4.30.0 to v4.35.0-rc3; wrapped declarations in
    Rhone.Coalescent.External; updated Mathlib proof APIs without changing statements;
    converted to public modules; shortened comments.
Source: freer2026_exchangeability_martingale, “Exchangeability/Contractability.lean”.
-/
module
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Rhone.External.Exchangeability.Probability.InfiniteProduct
public import Rhone.External.Exchangeability.Util.StrictMono
/-! # Imported exchangeability: Contractability -/
@[expose] public section
namespace Rhone.Coalescent.External
open _root_.MeasureTheory _root_.ProbabilityTheory
variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
namespace Exchangeability
def Exchangeable (μ : Measure Ω) (X : ℕ → Ω → α) : Prop :=
  ∀ n (σ : Equiv.Perm (Fin n)),
    Measure.map (fun ω => fun i : Fin n => X (σ i) ω) μ =
      Measure.map (fun ω => fun i : Fin n => X i ω) μ
def FullyExchangeable (μ : Measure Ω) (X : ℕ → Ω → α) : Prop :=
  ∀ (π : Equiv.Perm ℕ),
    Measure.map (fun ω => fun i : ℕ => X (π i) ω) μ =
      Measure.map (fun ω => fun i : ℕ => X i ω) μ
def extendFinPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) : Equiv.Perm ℕ where
  toFun i := if h : i < n then (σ ⟨i, h⟩).1 else i
  invFun i := if h : i < n then (σ.symm ⟨i, h⟩).1 else i
  left_inv i := by
    by_cases h : i < n <;> simp [h, Fin.eta, Equiv.symm_apply_apply]
  right_inv i := by
    by_cases h : i < n <;> simp [h, Fin.eta, Equiv.apply_symm_apply]
def ExchangeableAt (μ : Measure Ω) (X : ℕ → Ω → α) (n : ℕ) : Prop :=
  ∀ (σ : Equiv.Perm (Fin n)),
    Measure.map (fun ω => fun i : Fin n => X (σ i) ω) μ =
      Measure.map (fun ω => fun i : Fin n => X i ω) μ
/--
Source: freer2026_exchangeability_martingale, “Exchangeability/Contractability.lean: exchangeable”.
-/
lemma FullyExchangeable.exchangeable {μ : Measure Ω} {X : ℕ → Ω → α}
    (hX_meas : ∀ i, Measurable (X i)) (hX : FullyExchangeable μ X) : Exchangeable μ X := by
  classical
  intro n σ
  let π := extendFinPerm σ
  have hπ := hX π
  let proj : (ℕ → α) → (Fin n → α) := fun f i => f i.val
  have hproj_meas : Measurable proj := by fun_prop
  have hmap₁ :=
    Measure.map_map (μ := μ)
      (f := fun ω => fun i : ℕ => X (π i) ω)
      (g := proj)
      hproj_meas
      (by fun_prop)
  have hmap₂ :=
    Measure.map_map (μ := μ)
      (f := fun ω => fun i : ℕ => X i ω)
      (g := proj)
      hproj_meas
      (by fun_prop)
  have hprojσ :
      proj ∘ (fun ω => fun i : ℕ => X (π i) ω)
        = fun ω => fun i : Fin n => X (σ i) ω := by
    funext ω i
    simp [Function.comp, proj, π, extendFinPerm, Fin.is_lt]
  calc Measure.map (fun ω i => X (σ i).val ω) μ
      = Measure.map (proj ∘ fun ω i => X (π i) ω) μ := by rw [hprojσ]
    _ = Measure.map proj (Measure.map (fun ω i => X (π i) ω) μ) := hmap₁.symm
    _ = Measure.map proj (Measure.map (fun ω i => X i ω) μ) := by rw [hπ]
    _ = Measure.map (proj ∘ fun ω i => X i ω) μ := hmap₂
    _ = Measure.map (fun ω i => X i.val ω) μ := rfl
/-- Source: freer2026_exchangeability_martingale, “Exchangeability/Contractability.lean: comp”. -/
lemma Exchangeable.comp {μ : Measure Ω} {X : ℕ → Ω → α} {n : ℕ}
    (hX : Exchangeable μ X) (σ τ : Equiv.Perm (Fin n)) :
    Measure.map (fun ω i => X ((σ.trans τ) i).val ω) μ =
      Measure.map (fun ω i => X i.val ω) μ :=
  hX n (σ.trans τ)
/-- Source: freer2026_exchangeability_martingale, “Exchangeability/Contractability.lean: refl”. -/
lemma Exchangeable.refl {μ : Measure Ω} {X : ℕ → Ω → α} (n : ℕ) :
    Measure.map (fun ω (i : Fin n) => X (Equiv.refl (Fin n) i).val ω) μ =
      Measure.map (fun ω (i : Fin n) => X i.val ω) μ := by
  congr
def Contractable (μ : Measure Ω) (X : ℕ → Ω → α) : Prop :=
  ∀ (m : ℕ) (k : Fin m → ℕ), StrictMono k →
    Measure.map (fun ω i => X (k i) ω) μ =
      Measure.map (fun ω i => X i.val ω) μ
/-- Source: freer2026_exchangeability_martingale, “Exchangeability/Contractability.lean: prefix”. -/
lemma Contractable.prefix {μ : Measure Ω} {X : ℕ → Ω → α}
    (hX : Contractable μ X) (n : ℕ) :
    ∀ (m : ℕ) (k : Fin m → Fin n), StrictMono k →
      Measure.map (fun ω i => X (k i).val ω) μ =
        Measure.map (fun ω i => X i.val ω) μ := by
  intro m k hk_mono
  exact hX m (fun i => (k i).val) (fun i j hij => hk_mono hij)
/-- Source: freer2026_exchangeability_martingale, “Exchangeability/Contractability.lean: apply”. -/
lemma ExchangeableAt.apply {μ : Measure Ω} {X : ℕ → Ω → α} {n : ℕ}
    (hX : ExchangeableAt μ X n) (σ : Equiv.Perm (Fin n)) :
    Measure.map (fun ω i => X (σ i).val ω) μ = Measure.map (fun ω i => X i.val ω) μ :=
  hX σ
/-- Source: freer2026_exchangeability_martingale, “Exchangeability/Contractability.lean:
subsequence_eq”. -/
lemma Contractable.subsequence_eq {μ : Measure Ω} {X : ℕ → Ω → α}
    (hX : Contractable μ X) (m : ℕ) (k : Fin m → ℕ) (hk : StrictMono k) :
    Measure.map (fun ω i => X (k i) ω) μ = Measure.map (fun ω i => X i.val ω) μ :=
  hX m k hk
/-- Source: freer2026_exchangeability_martingale, “Exchangeability/Contractability.lean:
allStrictMono_eq”. -/
lemma Contractable.allStrictMono_eq {μ : Measure Ω} {X : ℕ → Ω → α}
    (hX : Contractable μ X) (m : ℕ) (k₁ k₂ : Fin m → ℕ)
    (hk₁ : StrictMono k₁) (hk₂ : StrictMono k₂) :
    Measure.map (fun ω i => X (k₁ i) ω) μ = Measure.map (fun ω i => X (k₂ i) ω) μ :=
  (hX m k₁ hk₁).trans (hX m k₂ hk₂).symm
/-- Source: freer2026_exchangeability_martingale, “Exchangeability/Contractability.lean:
determined_by_increasing”. -/
lemma Contractable.determined_by_increasing {μ : Measure Ω} {X : ℕ → Ω → α}
    (hX : Contractable μ X) :
    ∀ m : ℕ, ∃! ν : Measure (Fin m → α),
      ∀ k : Fin m → ℕ, StrictMono k →
        Measure.map (fun ω i => X (k i) ω) μ = ν := by
  intro m
  use Measure.map (fun ω i => X i.val ω) μ
  constructor
  · intro k hk; exact hX m k hk
  · intro ν' hν'; exact (hν' (fun i => i.val) (fun i j hij => hij)).symm
/-- Source: freer2026_exchangeability_martingale, “Exchangeability/Contractability.lean: symm”. -/
lemma Contractable.symm {μ : Measure Ω} {X : ℕ → Ω → α}
    (hX : Contractable μ X) (m : ℕ) (k : Fin m → ℕ) (hk : StrictMono k) :
    Measure.map (fun ω i => X i.val ω) μ = Measure.map (fun ω i => X (k i) ω) μ :=
  (hX m k hk).symm
open Util.StrictMono (strictMono_Fin_ge_id)
/-- Source: freer2026_exchangeability_martingale, “Exchangeability/Contractability.lean:
exists_perm_extending_strictMono”. -/
lemma exists_perm_extending_strictMono {m n : ℕ} (k : Fin m → ℕ)
    (hk_mono : StrictMono k) (hk_bound : ∀ i, k i < n) (hmn : m ≤ n) :
    ∃ (σ : Equiv.Perm (Fin n)), ∀ (i : Fin m),
      (σ ⟨i.val, Nat.lt_of_lt_of_le i.isLt hmn⟩).val = k i := by
  let f : Fin m → Fin n := Fin.castLE hmn
  let g : Fin m → Fin n := fun i => ⟨k i, hk_bound i⟩
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair f g (Fin.castLE_injective hmn)
    (fun i j hij => hk_mono.injective (Fin.mk.inj hij))
  exact ⟨σ, fun i => congrArg Fin.val (hσ i)⟩
/-- Source: freer2026_exchangeability_martingale, “Exchangeability/Contractability.lean:
shift_segment_eq”. -/
lemma Contractable.shift_segment_eq {μ : Measure Ω} {X : ℕ → Ω → α}
    (hX : Contractable μ X) (m k : ℕ) :
    Measure.map (fun ω (i : Fin m) => X (k + i.val) ω) μ =
      Measure.map (fun ω (i : Fin m) => X i.val ω) μ :=
  hX m (fun i => k + i.val) (fun _ _ hij => Nat.add_lt_add_left hij k)
/-- Source: freer2026_exchangeability_martingale, “Exchangeability/Contractability.lean:
shift_and_select”. -/
lemma Contractable.shift_and_select {μ : Measure Ω} {X : ℕ → Ω → α}
    (hX : Contractable μ X) (m : ℕ) (k : Fin m → ℕ) (offset : ℕ) (hk : StrictMono k) :
    Measure.map (fun ω i => X (offset + k i) ω) μ =
      Measure.map (fun ω i => X i.val ω) μ :=
  hX m (fun i => offset + k i) (fun _ _ hij => Nat.add_lt_add_left (hk hij) offset)
/--
Source: freer2026_exchangeability_martingale, “Exchangeability/Contractability.lean: map_single”. -/
lemma Contractable.map_single
    {μ : Measure Ω} {X : ℕ → Ω → α}
    (hX : Contractable μ X) (hX_meas : ∀ i, Measurable (X i)) (i : ℕ) :
    Measure.map (X i) μ = Measure.map (X 0) μ := by
  have hk : StrictMono (fun _ : Fin 1 => i) := fun a b hab => by
    simp_all [Fin.eq_zero a, Fin.eq_zero b]
  have h_map := hX 1 (fun _ => i) hk
  have e := congrArg (Measure.map (fun g : Fin 1 → α => g 0)) h_map
  rwa [Measure.map_map (measurable_pi_apply 0) (by fun_prop : Measurable fun ω _ => X i ω),
       Measure.map_map (measurable_pi_apply 0)
         (by fun_prop : Measurable fun ω (j : Fin 1) => X j.val ω)] at e
/-- Source: freer2026_exchangeability_martingale, “Exchangeability/Contractability.lean: map_pair”.
-/
lemma Contractable.map_pair
    {μ : Measure Ω} {X : ℕ → Ω → α}
    (hX : Contractable μ X) (hX_meas : ∀ i, Measurable (X i))
    {i j : ℕ} (hij : i < j) :
    Measure.map (fun ω => (X i ω, X j ω)) μ =
      Measure.map (fun ω => (X 0 ω, X 1 ω)) μ := by
  classical
  let k : Fin 2 → ℕ := fun t => if t.val = 0 then i else j
  have hk : StrictMono k := by
    intro a b hab; fin_cases a <;> fin_cases b <;> simp_all [k]
  have h_map := hX 2 k hk
  have h_eval_meas : Measurable (fun g : Fin 2 → α => (g 0, g 1)) :=
    (measurable_pi_apply 0).prodMk (measurable_pi_apply 1)
  have e := congrArg (Measure.map (fun g : Fin 2 → α => (g 0, g 1))) h_map
  rwa [Measure.map_map h_eval_meas
         (by fun_prop : Measurable fun ω => fun t : Fin 2 => X (k t) ω),
       Measure.map_map h_eval_meas
         (by fun_prop : Measurable fun ω => fun t : Fin 2 => X t.val ω)] at e
/-- Source: freer2026_exchangeability_martingale, “Exchangeability/Contractability.lean: comp”. -/
lemma Contractable.comp
    {μ : Measure Ω} {X : ℕ → Ω → α} {β : Type*} [MeasurableSpace β]
    (hX : Contractable μ X) (hX_meas : ∀ i, Measurable (X i))
    (f : α → β) (hf : Measurable f) :
    Contractable μ (fun n ω => f (X n ω)) := by
  classical
  intro n k hk
  have h_base := hX n k hk
  have hΦ_meas : Measurable (fun g : Fin n → α => fun i => f (g i)) := by fun_prop
  have e := congrArg (Measure.map (fun g : Fin n → α => fun i => f (g i))) h_base
  rwa [Measure.map_map hΦ_meas
         (by fun_prop : Measurable fun ω => fun i : Fin n => X (k i) ω),
       Measure.map_map hΦ_meas
         (by fun_prop : Measurable fun ω => fun i : Fin n => X i.val ω)] at e
/-- Source: freer2026_exchangeability_martingale, “Exchangeability/Contractability.lean:
strictMono_all_lt_succ_last”. -/
private lemma strictMono_all_lt_succ_last {m : ℕ} (k : Fin m → ℕ) (hk : StrictMono k)
    (i : Fin m) (last : Fin m) (h_last : ∀ j, j ≤ last) :
    k i ≤ k last :=
  hk.monotone (h_last i)
/-- Source: freer2026_exchangeability_martingale, “Exchangeability/Contractability.lean:
strictMono_length_le_max_succ”. -/
private lemma strictMono_length_le_max_succ {m : ℕ} (k : Fin m → ℕ) (hk : StrictMono k)
    (last : Fin m) (h_last_is_max : last.val + 1 = m) :
    m ≤ k last + 1 := by
  calc m = last.val + 1 := h_last_is_max.symm
       _ ≤ k last + 1 := Nat.add_le_add_right (strictMono_Fin_ge_id hk last) 1
/-- Source: freer2026_exchangeability_martingale, “Exchangeability/Contractability.lean:
contractable_of_exchangeable”. -/
theorem contractable_of_exchangeable {μ : Measure Ω} {X : ℕ → Ω → α}
    (hX : Exchangeable μ X) (hX_meas : ∀ i, Measurable (X i)) : Contractable μ X := by
  intro m k hk_mono
  cases m with
  | zero =>
    congr; ext ω i; exact Fin.elim0 i
  | succ m' =>
    let last : Fin (m' + 1) := ⟨m', Nat.lt_succ_self m'⟩
    let n := k last + 1
    have hk_bound : ∀ i : Fin (m' + 1), k i < n := by
      intro i
      have : k i ≤ k last := strictMono_all_lt_succ_last k hk_mono i last Fin.le_last
      omega
    have hmn : m' + 1 ≤ n := strictMono_length_le_max_succ k hk_mono last rfl
    obtain ⟨σ, hσ⟩ := exists_perm_extending_strictMono k hk_mono hk_bound hmn
    have hexch := hX n σ
    let ι : Fin (m' + 1) → Fin n := Fin.castLE hmn
    let proj : (Fin n → α) → (Fin (m' + 1) → α) := fun f i => f (ι i)
    have hproj_meas : Measurable proj := by
      fun_prop
    have hproj_eq : Measure.map (proj ∘ fun ω j => X (σ j).val ω) μ =
                     Measure.map (proj ∘ fun ω j => X j.val ω) μ := by
      rw [← Measure.map_map hproj_meas (by fun_prop),
          ← Measure.map_map hproj_meas (by fun_prop)]
      exact congrArg (Measure.map proj) hexch
    have hlhs_eq : (proj ∘ fun ω j => X (σ j).val ω) = (fun ω i => X (k i) ω) := by
      ext ω i
      have hσi : (σ (ι i)).val = k i := by
        simpa [ι, Fin.castLE] using hσ i
      simp [proj, Function.comp_apply, hσi]
    have hrhs_eq : (proj ∘ fun ω j => X j.val ω) = (fun ω i => X i.val ω) := rfl
    rwa [hlhs_eq, hrhs_eq] at hproj_eq
end Exchangeability
end Rhone.Coalescent.External
