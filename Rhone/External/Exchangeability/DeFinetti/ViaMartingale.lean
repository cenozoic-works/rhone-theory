/-
Copyright (c) 2025 Cameron Freer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cameron Freer
-/
/-
Provenance:
  source: https://github.com/cameronfreer/exchangeability
  commit: e0532e59ceff23edab44dda9ab0655debbc9cc22
  path: Exchangeability/DeFinetti/ViaMartingale.lean
  license: Apache-2.0
  authors: Cameron Freer
  bib: freer2026_exchangeability_martingale
  declarations: none (import-only module)
  changes: Ported from Lean v4.30.0 to v4.35.0-rc3; wrapped declarations in
    Rhone.Coalescent.External; updated Mathlib proof APIs without changing statements;
    converted to public modules; shortened comments.
Source: freer2026_exchangeability_martingale, “Exchangeability/DeFinetti/ViaMartingale.lean”.
-/
module
public import Mathlib.Probability.ConditionalExpectation
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.MeasureTheory.MeasurableSpace.Prod
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.Probability.Kernel.Condexp
public import Mathlib.Probability.Kernel.Composition.Comp
public import Rhone.External.Exchangeability.Core
public import Rhone.External.Exchangeability.Contractability
public import Rhone.External.Exchangeability.ConditionallyIID
public import Rhone.External.Exchangeability.Probability.CondExp
public import Rhone.External.Exchangeability.Probability.CondIndep
public import Rhone.External.Exchangeability.Probability.Martingale
public import Rhone.External.Exchangeability.Probability.TripleLawDropInfo
public import Rhone.External.Exchangeability.Tail.TailSigma
public import Rhone.External.Exchangeability.DeFinetti.MartingaleHelpers
public import Rhone.External.Exchangeability.DeFinetti.CommonEnding
public import Rhone.External.Exchangeability.DeFinetti.ViaMartingale.LocalInfrastructure
public import Rhone.External.Exchangeability.DeFinetti.ViaMartingale.PairLawEquality
public import Rhone.External.Exchangeability.DeFinetti.ViaMartingale.ShiftOperations
public import Rhone.External.Exchangeability.DeFinetti.ViaMartingale.RevFiltration
public import Rhone.External.Exchangeability.DeFinetti.ViaMartingale.FutureFiltration
public import Rhone.External.Exchangeability.DeFinetti.ViaMartingale.FutureRectangles
public import Rhone.External.Exchangeability.DeFinetti.ViaMartingale.CondExpConvergence
public import Rhone.External.Exchangeability.DeFinetti.ViaMartingale.DirectingMeasure
public import Rhone.External.Exchangeability.DeFinetti.ViaMartingale.IndicatorAlgebra
public import Rhone.External.Exchangeability.DeFinetti.ViaMartingale.Factorization
public import Rhone.External.Exchangeability.DeFinetti.ViaMartingale.FiniteProduct
public import Rhone.External.Exchangeability.Probability.MeasureKernels
/-! # Imported exchangeability: DeFinetti / ViaMartingale -/
@[expose] public section
namespace Rhone.Coalescent.External
noncomputable section
open scoped _root_.MeasureTheory _root_.ProbabilityTheory Topology
namespace Exchangeability
namespace DeFinetti
namespace ViaMartingale
open _root_.MeasureTheory _root_.Filter
open Exchangeability.DeFinetti.MartingaleHelpers
end ViaMartingale
end DeFinetti
end Exchangeability
end
end Rhone.Coalescent.External
