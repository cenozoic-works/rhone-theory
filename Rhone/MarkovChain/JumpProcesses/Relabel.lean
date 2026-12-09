/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.MarkovChain.RateChain

/-! # Relabeling finite transition and rate chains -/

@[expose] public section

namespace Rhone.MarkovChain

/-- Source: mohle_sagitov2001, Thm. 2.1, pp. 1551–1552. -/
def FinChain.relabel {A B : Type*} [Fintype A] [Fintype B] (C : FinChain A)
    (e : B ≃ A) : FinChain B where
  P := Matrix.of fun i j => C.P (e i) (e j)
  nonneg i j := C.nonneg (e i) (e j)
  row_sum i := (e.sum_comp (C.P (e i))).trans (C.row_sum (e i))

/-- Source: mohle_sagitov2001, Thm. 2.1, pp. 1551–1552. -/
def RateChain.relabel {A B : Type*} [Fintype A] [Fintype B] (R : RateChain A)
    (e : B ≃ A) : RateChain B where
  Q := Matrix.of fun i j => R.Q (e i) (e j)
  off_diag_nonneg i j hij := R.off_diag_nonneg (e i) (e j) fun h => hij (e.injective h)
  row_sum i := (e.sum_comp (R.Q (e i))).trans (R.row_sum (e i))

end Rhone.MarkovChain
