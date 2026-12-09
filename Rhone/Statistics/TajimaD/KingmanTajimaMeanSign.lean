/-
Copyright (c) 2026 Cenozoic Works. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rhone.Statistics.SiteFrequencySpectrum.KingmanEpochTiltSign
public import Rhone.Statistics.TajimaD.GammaMixture

/-! # Strictly negative mean of marked Kingman Tajima D -/

@[expose] public section

namespace Rhone.Statistics

open MeasureTheory Coalescent
open scoped NNReal

/-- For at least four tips and positive mutation rate, the unconditional mean of
Tajima's D under the actual marked Kingman law is strictly negative. -/
theorem markedKingman_tajimaD_integral_neg {n : ℕ} (hn : 4 ≤ n) (θ : ℝ≥0) (hθ : 0 < θ) :
    (∫ x, markedKingmanTajimaD n x ∂markedKingmanLaw n θ) < 0 :=
  markedKingman_tajimaD_integral_neg_of_centered_pgf hn θ
    (fun _ hz => markedKingman_tajima_centered_pgf_neg hn θ hθ hz)

end Rhone.Statistics
