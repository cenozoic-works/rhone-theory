# Palomar registry entries

Results are attributed to models from Google, OpenAI, Anthropic, Meta, internal models, and human experts.

Each entry folder `Palomar/<Entry>/` holds the Challenge (`Challenge.lean`), the Solution
(`Solution.lean`), the Comparator configuration (`comparator.json`), and the registry metadata
(`formalization.yaml`). An alignment source "This project" means the proof was written here; its
novelty is unknown and no priority is claimed.

Other formalizations of overlapping results are listed in `sources` (type `other`,
with the repository at a fixed commit, the files and declarations, and the level of overlap) and
in `related_formalizations` (relationship `independent`). They were developed independently of
this repository. No order of priority is stated in either direction.

The Challenges use `attribute [-instance]`, `clear_aux_proof_cache`, and `set_main_module` so
that generated auxiliary declarations match the library. They change no statement. In 12
Challenges `clear_aux_proof_cache` calls `evalConst`, which is `unsafe`.

Each Challenge sets `maxSynthPendingDepth` to 3, the value in `lakefile.lean`, because Palomar
compiles the Challenge without the Lake configuration. Without it, instance search can elaborate
a statement differently from the library.

    lake comparator --config Palomar/<Entry>/comparator.json
    lake env lean --run tools/palomar/Check.lean Palomar/<Entry>/comparator.json

## Status

Registered in release 1.0 (identifier `PALOMAR-2026-10-29-` followed by the number):

- `CollapsedGenealogy`: 000003
- `ComputeTwoLocus`: 000009
- `ConcreteBettingTest`: 000010
- `DenominatorLaw`: 000011
- `EwensUrn`: 000012
- `ExplicitFormula`: 000017
- `GaloisObstruction`: 000018
- `KingmanSegregatingSites`: 000019
- `KingmanTrees`: 000020
- `LinkedPairPanel`: 000021
- `NeutralFixation`: 000022
- `NoEwensFormula`: 000024
- `PartitionPair`: 000026
- `SamplingRecursion`: 000027
- `SevenSiteSeparator`: 000028
- `SmcPrimeBound`: 000029
- `TajimaD`: 000030
- `WeakRegularSeparation`: 000031
- `SelectionTheorems`: 000032

`FiniteChains`, `FiniteSampleTesting`, `FluctuatingSize`, `IslandPairCoalescence`,
`KnownStrataPairDesign`, and `WrightFisherGeneratorLimit` were submitted in release 1.0 and not
registered.

New in release 2.0, not yet registered:

- `AdaptiveDynamicsCanonicalEquation`
- `AudiffrenPardouxInfiniteRatchet`
- `DfeSfsIdentifiabilityAndResolution`
- `DiploidAgeEffectiveSize`
- `DurrettTwoLocusDiffusionLimit`
- `DyadicBallArithmetic`
- `EpistaticFitnessLandscapes`
- `EvolutionaryStatMechAndSchnakenberg`
- `FisherKppTravelingWaves`
- `GaussianBreederAndBulmerEffect`
- `HalfLineSkorokhodJ1`
- `HausdorffMomentProblem`
- `HillRobertsonRecombinationTheorem`
- `HouseOfCardsPhaseTransition`
- `InfiniteEwens`
- `KingmanPaintbox`
- `KingmanSfsSecondMomentsAndCovariance`
- `LambdaCoalescentCDI`
- `MeasureValuedFlemingViot`
- `MendelianPedigreeQuenchedLimit`
- `MohleSagitovXiCoalescent`
- `MoranHahnSpectralBasis`
- `PhylodynamicCongruenceAndSerialBreaking`
- `PoissonDirichletAndKAlleleEwens`
- `SelectedXiFlemingViotLimit`
- `SfsDemographicIdentifiability`
- `TajimaDNegativeExpectation`
- `TchakaloffCubatureAndPolytopeStability`
- `TwoLocusStationaryLaw`
- `TwoTimeWFSelectionCompleteness`
- `VanTreesAndCoxLAN`
- `VerifiedExactSamplers`
- `VerifiedPBWT`
- `VerifiedTreeSequenceAndWrightPath`
- `WrightFisherDiffusionTheory`
- `WrightFisherDuality`
