/-
Copyright (c) 2025 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
/-
Provenance:
  source: https://github.com/cameronfreer/exchangeability
  commit: e0532e59ceff23edab44dda9ab0655debbc9cc22
  path: Exchangeability/Util/StrictMono.lean
  license: Apache-2.0
  authors: Cameron Freer
  bib: freer2026_exchangeability_martingale
  declarations: Rhone.Coalescent.External.Exchangeability.Util.StrictMono.strictMono_Fin_ge_id <- Exchangeability.Util.StrictMono.strictMono_Fin_ge_id, [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/Util/StrictMono.lean]
    Rhone.Coalescent.External.Exchangeability.Util.StrictMono.injective_implies_strictMono_perm <- Exchangeability.Util.StrictMono.injective_implies_strictMono_perm [https://github.com/cameronfreer/exchangeability/blob/e0532e59ceff23edab44dda9ab0655debbc9cc22/Exchangeability/Util/StrictMono.lean]
  changes: Ported from Lean v4.30.0 to v4.35.0-rc3; wrapped declarations in
    Rhone.Coalescent.External; updated Mathlib proof APIs without changing statements;
    converted to public modules; shortened comments.
Source: freer2026_exchangeability_martingale, “Exchangeability/Util/StrictMono.lean”.
-/
module
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Finset.Sort
/-! # Imported exchangeability: Util / StrictMono -/
@[expose] public section
namespace Rhone.Coalescent.External
namespace Exchangeability.Util.StrictMono
variable {m n : ℕ}
/-- Source: freer2026_exchangeability_martingale, “Exchangeability/Util/StrictMono.lean:
strictMono_Fin_ge_id”. -/
lemma strictMono_Fin_ge_id {k : Fin m → ℕ} (hk : StrictMono k) (i : Fin m) :
    i.val ≤ k i := by
  classical
  have : ∀ n (hn : n < m), n ≤ k ⟨n, hn⟩ := by
    intro n
    induction n with
    | zero => intro _; exact Nat.zero_le _
    | succ n ih =>
        intro hn
        have hn' : n < m := Nat.lt_of_succ_lt hn
        let j : Fin m := ⟨n, hn'⟩
        let j_succ : Fin m := ⟨n.succ, hn⟩
        have hlt : j < j_succ := by simp [Fin.lt_def, j, j_succ]
        have hk_lt : k j < k j_succ := hk hlt
        have ih' : n ≤ k j := ih hn'
        calc n.succ
            = n + 1 := rfl
          _ ≤ k j + 1 := Nat.add_le_add_right ih' 1
          _ ≤ k j_succ := Nat.succ_le_of_lt hk_lt
  exact this i.val i.isLt
/-- Source: freer2026_exchangeability_martingale, “Exchangeability/Util/StrictMono.lean:
injective_implies_strictMono_perm”. -/
lemma injective_implies_strictMono_perm
    (k : Fin m → ℕ) (hk : Function.Injective k) :
    ∃ (σ : Equiv.Perm (Fin m)), StrictMono (fun i => k (σ i)) :=
  ⟨Tuple.sort k, (Tuple.monotone_sort k).strictMono_of_injective
    (hk.comp (Tuple.sort k).injective)⟩
end Exchangeability.Util.StrictMono
end Rhone.Coalescent.External
