# Proofs by source label

[Working paper](theorem-index.md) · [Submission](submission-index.md) · [Verification](verification.md)

Use a LaTeX label to find the relevant calculation, then follow the imports in the linked modules. The location column uses **W** for the working paper, **A** for the submission article and **S** for its supplement. Each location lists the labels that occur literally in that source, including repeated labels across documents. A proof can move even when its label disappears. See the [submission index](submission-index.md) for renumbering, changes in scope and differences in proof strategy.

The three sources contain 97, 64 and 23 labels respectively. The tables group related labels in working paper order. A pointer identifies the mathematics covered by a module and its dependencies. It does not imply line-by-line formalization of the prose.

## Working paper sections 2 and 3

| Source and labels | Calculation | Selected Lean modules |
| --- | --- | --- |
| **W** `sec:model`, `eq:experiment`<br>**A** `sec:model`, `eq:experiment` | Reduction from the original observations, the two Gaussian columns, and the attainable means. | [RawLaw](../CLRT/RawLaw.lean), [RawSplit](../CLRT/RawSplit.lean), [Experiment](../CLRT/Experiment.lean), [Likelihood](../CLRT/Likelihood.lean) |
| **W** `sec:clrt`, `eq:boundary`<br>**A** `sec:clrt`, `eq:boundary`<br>**S** `eq:boundary` | Gram eigenvalues, likelihood, conditional distribution, the ellipsoid and the convention at zero. | [Geometry](../CLRT/Geometry.lean), [Boundary](../CLRT/Boundary.lean), [Statistic](../CLRT/Statistic.lean), [Independence](../CLRT/Independence.lean) |
| **W** `sec:main`, `thm:main`, `eq:size`, `eq:gain`<br>**A** `sec:main`, `thm:main`, `eq:size`, `eq:gain` | Admissibility against arbitrary tests for one instrument. Otherwise one binary rule with agreement, conditional similarity, both symmetries and a uniform gain. | [Main](../CLRT/Main.lean), [TheoremOne](../CLRT/TheoremOne.lean), [Vanishing](../CLRT/Submission/Vanishing.lean), [ScalarUnbiased](../CLRT/ScalarUnbiased.lean) |
| **W** `cor:small`<br>**A** `cor:small` | A uniform bound on the probability of changing a decision. | [Small](../CLRT/Small.lean), [KnownConsequences](../CLRT/KnownConsequences.lean) |
| **W** `cor:inversion`<br>**A** `cor:inversion` | Coverage and expected length on bounded intervals, infinite expected length on the full line, arc length, nonnesting, and both orderings of realized length. | [InversionMain](../CLRT/InversionMain.lean), [InversionRaw](../CLRT/InversionRaw.lean), [InversionNonnesting](../CLRT/InversionNonnesting.lean), [AdditionalResults](../CLRT/Submission/AdditionalResults.lean) |
| **W** `sec:conditional`, `prop:conditional`<br>**A** `sec:conditional`, `prop:conditional` | Admissibility at fixed nonzero $T$ and conditional loss for an arbitrarily weak first stage. The separate loss result conditional on $q$ appears only in the working paper. | [Completeness](../CLRT/Completeness.lean), [FixedT](../CLRT/FixedT.lean), [Proposition](../CLRT/Proposition.lean), [GivenQLoss](../CLRT/GivenQLoss.lean), [Main](../CLRT/Submission/Main.lean) |
| **W** `sec:infinity`, `cor:infinity`<br>**A** `sec:infinity`, `cor:infinity` | A fixed test before choosing weights, positive gain at each radius under the stated mass condition and the distinction from the extended condition. | [KnownConsequences](../CLRT/KnownConsequences.lean), [InfinitySeparated](../CLRT/InfinitySeparated.lean), [ExtendedTV](../CLRT/ExtendedTV.lean) |
| **W** `prop:firstorder`<br>**S** `prop:firstorder` | First-order optimality among all level tests, the relative error, the local band and trimming. | [FirstOptimal](../CLRT/FirstOptimal.lean), [FirstRelative](../CLRT/FirstRelative.lean), [FirstPairBand](../CLRT/FirstPairBand.lean), [FirstPairBandTrim](../CLRT/FirstPairBandTrim.lean) |
| **W** `sec:rates`<br>**S** `sec:rates` | The unrestricted, invariant and average power criteria, absolute disagreement and averaging over rotations. | [RateClasses](../CLRT/RateClasses.lean), [RotationAverage](../CLRT/RotationAverage.lean), [RateOrder](../CLRT/RateOrder.lean), [RateDiscussionWeights](../CLRT/RateDiscussionWeights.lean) |
| **W** `sec:direction`, `cor:rate`<br>**S** `sec:direction`, `cor:rate` | Pointwise and average upper bounds from knowing the direction, with both leading constants. | [OracleGain](../CLRT/OracleGain.lean), [OracleWAP](../CLRT/OracleWAP.lean), [OracleLeading](../CLRT/OracleLeading.lean), [OracleConsequences](../CLRT/OracleConsequences.lean) |
| **W** `thm:log`, `eq:logpower`, `eq:uniformsharp`<br>**S** `thm:log`, `eq:logpower`, `eq:uniformsharp` | The four logarithmic limits, the global upper bound and a single test for both lower bounds. | [TheoremTwo](../CLRT/TheoremTwo.lean), [SwapLower](../CLRT/SwapLower.lean), [UpperReduction](../CLRT/UpperReduction.lean), [RateDiscussion](../CLRT/RateDiscussion.lean) |
| **W** `thm:rates` | At the threshold all inverse powers hold. Above it the unrestricted comparison depends on dimension and permits logarithmic gaps in dimensions two and three. | [Threshold](../CLRT/Threshold.lean), [ReserveRates](../CLRT/ReserveRates.lean), [FavorMix](../CLRT/FavorMix.lean), [RateDiscussionLocal](../CLRT/RateDiscussionLocal.lean) |
| **W** `prop:switch`<br>**S** `prop:switch` | Scaled distance from the LM decision and exclusion of eventual exact agreement. Proposition S.2 uses the strict level restriction. | [Switch](../CLRT/Switch.lean), [SwitchConsequences](../CLRT/SwitchConsequences.lean), [Threshold](../CLRT/Threshold.lean) |
| **W** `cor:setsrate`<br>**S** `cor:setsrate` | Bounds on the symmetric difference, the two logarithmic rates and the CLRT constant. The high-level rate is confined to the working paper. | [ArcBounds](../CLRT/ArcBounds.lean), [ArcSetLog](../CLRT/ArcSetLog.lean), [ArcSetFirst](../CLRT/ArcSetFirst.lean), [HighRateArc](../CLRT/HighRateArc.lean) |

## Working paper sections 4 and 5

| Source and labels | Calculation | Selected Lean modules |
| --- | --- | --- |
| **W** `sec:dual`, `eq:Fseries`, `eq:Fderivative`, `eq:Fasymptotic`<br>**A** `sec:dual`, `eq:Fseries`, `eq:Fasymptotic` | Dual argument and identities for the spherical exponential average. The identities move to Article A.2. | [SphericalSeries](../CLRT/SphericalSeries.lean), [SphereODE](../CLRT/SphereODE.lean), [SphereMarginal](../CLRT/SphereMarginal.lean) |
| **W** `eq:objective`, `lem:positive`<br>**A** `eq:objective`, `lem:positive` | The tilted positive infimum over all finite priors, with all four analytic inputs supplied. | [Mixture](../CLRT/Mixture.lean), [DualSequence](../CLRT/DualSequence.lean), [LemmaOneReduction](../CLRT/LemmaOneReduction.lean), [Main](../CLRT/Main.lean) |
| **W** `eq:floor`<br>**A** `eq:floor`<br>**S** `eq:floor` | Passage from the dual bound to one test and removal of randomization. | [Separation](../CLRT/Separation.lean), [Construction](../CLRT/Construction.lean), [FloorTilt](../CLRT/FloorTilt.lean), [Purification](../CLRT/Purification.lean) |
| **W** `eq:density`, `eq:swap`<br>**A** `sec:realloc`, `eq:density`, `eq:swap` | Signed residual coordinates, balanced boxes and both directions of transfer. | [SignedDensity](../CLRT/SignedDensity.lean), [SignedDensityUniform](../CLRT/SignedDensityUniform.lean), [LocalSwap](../CLRT/LocalSwap.lean), [BoxGeometrySwap](../CLRT/BoxGeometrySwap.lean) |
| **W** `sec:estimated`, `sec:plugin`, `thm:estimated`<br>**A** `sec:estimated`, `sec:plugin`, `thm:estimated` | Residual estimator and classification on the full sample with unknown positive-definite covariance. | [PlugEstimatorLink](../CLRT/PlugEstimatorLink.lean), [PlugSingle](../CLRT/PlugSingle.lean), [TheoremFour](../CLRT/TheoremFour.lean) |
| **W** `sec:recalibration`<br>**A** `sec:recalibration` | Overrejection at a nominal index, the unique lower index and dominance after recalibration. | [PlugSizeRawNull](../CLRT/PlugSizeRawNull.lean), [PlugSizeRaw](../CLRT/PlugSizeRaw.lean), [PlugRecalibrated](../CLRT/PlugRecalibrated.lean) |
| **W** `sec:exchangeidea`<br>**A** `sec:exchangeidea` | Likelihood ordering, null balance and binary angular implementation. | [PlugLikelihood](../CLRT/PlugLikelihood.lean), [PlugPair](../CLRT/PlugPair.lean), [PlugGain](../CLRT/PlugGain.lean), [PlugRawPurify](../CLRT/PlugRawPurify.lean) |

## Appendix A

| Source and labels | Calculation | Selected Lean modules |
| --- | --- | --- |
| **W** `sec:support`, `sec:calproof`<br>**A** `sec:support`, `sec:calproof` | Uniqueness, monotonicity, derivatives, endpoint behavior and expansion of the cutoff. | [Calibration](../CLRT/Calibration.lean), [CalDerivative](../CLRT/CalDerivative.lean), [CalDerivativeEndpoint](../CLRT/CalDerivativeEndpoint.lean), [AnnulusExpandCalibration](../CLRT/AnnulusExpandCalibration.lean) |
| **W** `sec:fixedR` | The angular-prior odds vary along the CLRT boundary at fixed radius. | [AndersonLikelihood](../CLRT/AndersonLikelihood.lean), [AndersonRatio](../CLRT/AndersonRatio.lean), [Anderson](../CLRT/Anderson.lean) |
| **W** `sec:firstproof`<br>**S** `sec:firstproof` | Local change of variable, paired-alternative lower bound, tail control and integral limit. | [FirstDensity](../CLRT/FirstDensity.lean), [FirstPair](../CLRT/FirstPair.lean), [FirstNoise](../CLRT/FirstNoise.lean), [FirstOptimal](../CLRT/FirstOptimal.lean) |
| **W** `sec:chjproof` | The conditional maximizing rule, uniqueness, convergence and the two different strict orderings. | [CHJOptimal](../CLRT/CHJOptimal.lean), [CHJSupport](../CLRT/CHJSupport.lean), [CHJMain](../CLRT/CHJMain.lean) |
| **W** `sec:dirproof` | Zero first variation, projection loss and averaging over directions. | [OracleMoment](../CLRT/OracleMoment.lean), [OracleChord](../CLRT/OracleChord.lean), [OracleSlice](../CLRT/OracleSlice.lean), [OracleAverage](../CLRT/OracleAverage.lean) |
| **W** `sec:setproof` | Integration over candidate coefficients and candidate lines. | [InversionLaw](../CLRT/InversionLaw.lean), [InversionCircular](../CLRT/InversionCircular.lean), [InversionRaw](../CLRT/InversionRaw.lean) |
| **W** `sec:arcproof` | Fixed true line, integrated gains, membership changes and relative length. The conventional-level arguments move to S.5. | [ArcTrueLine](../CLRT/ArcTrueLine.lean), [ArcIntegral](../CLRT/ArcIntegral.lean), [ArcSetRelative](../CLRT/ArcSetRelative.lean), [HighRateArc](../CLRT/HighRateArc.lean) |
| **W** `sec:Fproperties`<br>**A** `sec:Fproperties` | Coordinate moments, beta integral and exponential asymptotics. | [SphereMarginalBeta](../CLRT/SphereMarginalBeta.lean), [SphereMarginalLimit](../CLRT/SphereMarginalLimit.lean), [SphericalSeries](../CLRT/SphericalSeries.lean) |

## Appendices B through E

| Source and labels | Calculation | Selected Lean modules |
| --- | --- | --- |
| **W** `sec:escape`, `lem:exact`, `eq:continuation-sectors`<br>**A** `sec:escape`, `lem:exact`, `eq:continuation-sectors` | Bounded versus escaping normalizers, continuation of the calibration and exclusion of exact vanishing. | [Dichotomy](../CLRT/Dichotomy.lean), [Exact](../CLRT/Exact.lean), [SectorEstimate](../CLRT/SectorEstimate.lean), [SectorFullRate](../CLRT/SectorFullRate.lean) |
| **W** `eq:taylor-real`<br>**A** `eq:taylor-real` | Comparison on the acceptance boundary in the bounded case, including the axes. | [BoundedKernel](../CLRT/BoundedKernel.lean), [BoundaryTaylor](../CLRT/BoundaryTaylor.lean), [RimLimit](../CLRT/RimLimit.lean) |
| **W** `eq:scale`<br>**A** `eq:scale` | Choice of the observation scale and radial concentration of the tilted law. | [Scale](../CLRT/Scale.lean), [Concentration](../CLRT/Concentration.lean), [WeightedConcentration](../CLRT/WeightedConcentration.lean), [ScaleDerivative](../CLRT/ScaleDerivative.lean) |
| **W** `sec:boundary`, `eq:interp`<br>**A** `sec:boundary`, `eq:interp` | Transfer costs and propagation of smallness on a disk. | [BoxGeometrySwap](../CLRT/BoxGeometrySwap.lean), [InterpolationDisk](../CLRT/InterpolationDisk.lean), [ComparisonReduction](../CLRT/ComparisonReduction.lean) |
| **W** `eq:calibration-large`<br>**A** `eq:calibration-large`<br>**S** `eq:calibration-large` | The simple root, sector expansion and the analytic window for the moving boundary. | [WideAverage](../CLRT/WideAverage.lean), [WideCalibration](../CLRT/WideCalibration.lean), [WindowUniform](../CLRT/WindowUniform.lean) |
| **W** `eq:compare`, `eq:tiny`<br>**A** `eq:compare`, `eq:tiny` | Two centers, complex continuation and the exponentially small integral. | [RealComparison](../CLRT/RealComparison.lean), [ComparisonEntire](../CLRT/ComparisonEntire.lean), [ComparisonReduction](../CLRT/ComparisonReduction.lean) |
| **W** `eq:kernel-taylor`, `eq:J`<br>**A** `eq:kernel-taylor`, `eq:J` | The normalized comparison kernel and its Taylor expansion. | [WeightedConcentrationKernel](../CLRT/WeightedConcentrationKernel.lean), [ComparisonAnalytic](../CLRT/ComparisonAnalytic.lean), [AngularKernel](../CLRT/AngularKernel.lean) |
| **W** `eq:tiny-interior`, `eq:kernel-bounds`<br>**A** `eq:tiny-interior`, `eq:kernel-bounds` | Propagation to the interior and uniform kernel estimates in each range. | [Interior](../CLRT/Interior.lean), [ComparisonTable](../CLRT/ComparisonTable.lean), [AngularKernelTail](../CLRT/AngularKernelTail.lean) |
| **W** `sec:angles`, `eq:angulartransform`<br>**A** `sec:angles`, `eq:angulartransform` | Angular identity and the limiting transform. | [AngularKernelLaw](../CLRT/AngularKernelLaw.lean), [AngularKernelIdentity](../CLRT/AngularKernelIdentity.lean), [NuisanceAngle](../CLRT/NuisanceAngle.lean) |
| **W** `eq:inverse`, `eq:scale-growth`<br>**A** `eq:inverse`, `eq:scale-growth` | Weak limit, divergent inverse moment, intermediate scale and polynomial mass bound. | [NuisanceWeak](../CLRT/NuisanceWeak.lean), [NuisanceInverse](../CLRT/NuisanceInverse.lean), [NuisanceSequence](../CLRT/NuisanceSequence.lean), [GaussianGrowth](../CLRT/GaussianGrowth.lean) |
| **W** `eq:gaussian-transform`<br>**A** `eq:gaussian-transform` | Gaussian average, its evolution equation, normalization and both zero boundary values. | [GaussianBoundary](../CLRT/GaussianBoundary.lean), [NuisanceGaussian](../CLRT/NuisanceGaussian.lean), [Evolution](../CLRT/Evolution.lean) |
| **W** `eq:profile`, `eq:fixed-scale`<br>**A** `eq:profile`, `eq:fixed-scale` | Selection of a single mode and the fixed-scale profile. | [EigenProfile](../CLRT/EigenProfile.lean), [SpectralProfile](../CLRT/SpectralProfile.lean), [SpectralSign](../CLRT/SpectralSign.lean), [PoleTailSum](../CLRT/PoleTailSum.lean) |
| **W** `sec:derivative`, `eq:pole-derivative`<br>**A** `sec:derivative`, `eq:pole-derivative` | Limit on the slit plane and incompatible derivative limits with the same exponent. | [PoleBand](../CLRT/PoleBand.lean), [PoleLimit](../CLRT/PoleLimit.lean), [Pole](../CLRT/Pole.lean), [PoleReduction](../CLRT/PoleReduction.lean) |

## Appendices F through I

| Source and labels | Calculation | Selected Lean modules |
| --- | --- | --- |
| **W** `sec:rapid` | Direct annular proof including the critical normalization and all inverse powers. | [AnnulusSelection](../CLRT/AnnulusSelection.lean), [AnnulusControl](../CLRT/AnnulusControl.lean), [AnnulusBandTheorem](../CLRT/AnnulusBandTheorem.lean), [AnnulusSignal](../CLRT/AnnulusSignal.lean) |
| **W** `sec:fisher`, `eq:fisher` | Energy inequality, posterior decomposition, integrated moments and cost of replacing weights. | [EnergyCriterion](../CLRT/EnergyCriterion.lean), [PosteriorLaw](../CLRT/PosteriorLaw.lean), [PosteriorReplaceCost](../CLRT/PosteriorReplaceCost.lean), [PosteriorBoundary](../CLRT/PosteriorBoundary.lean) |
| **W** `eq:complex` | Logarithmic profile, analytic shifts and the low-dimensional directional bounds. | [GeodesicLog](../CLRT/GeodesicLog.lean), [ChartFourier](../CLRT/ChartFourier.lean), [ChartRate](../CLRT/ChartRate.lean), [DirectionUpperThree](../CLRT/DirectionUpperThree.lean) |
| **W** `sec:invariant`, `eq:reserve` | Invariant improvement and the power retained after securing the common lower bound. | [SlopeReserveFixed](../CLRT/SlopeReserveFixed.lean), [ReserveRates](../CLRT/ReserveRates.lean), [HighRateWitness](../CLRT/HighRateWitness.lean) |
| **W** `sec:angular` | Directional fields, their equal mixture, binary rearrangement and the rates along the chosen axis. | [ExactFavor](../CLRT/ExactFavor.lean), [FavorMixRates](../CLRT/FavorMixRates.lean), [PolarReorder](../CLRT/PolarReorder.lean), [FavorMix](../CLRT/FavorMix.lean) |

## Appendix J

| Source and labels | Calculation | Selected Lean modules |
| --- | --- | --- |
| **W** `sec:logproof`<br>**S** `sec:logproof` | Simultaneous lower bounds and conversion of the two integrability estimates to sharp exponents. | [SwapLower](../CLRT/SwapLower.lean), [ABCMoments](../CLRT/ABCMoments.lean), [Uniform](../CLRT/Submission/Uniform.lean), [UpperReduction](../CLRT/UpperReduction.lean), [TheoremTwo](../CLRT/TheoremTwo.lean), [TaylorRates](../CLRT/TaylorRates.lean), [LocalCubeTaylor](../CLRT/LocalCubeTaylor.lean), [UpperProfile](../CLRT/UpperProfile.lean) |
| **W** `lem:cal`<br>**S** `lem:cal` | A common Laplace density for the moving critical value and the truncated transform estimates. | [LaplaceCalibration](../CLRT/LaplaceCalibration.lean), [HalfLineCalibration](../CLRT/HalfLineCalibration.lean), [LaplaceWeights](../CLRT/LaplaceWeights.lean) |
| **W** `eq:Kummerbound`, `lem:angular`<br>**S** `eq:Kummerbound`, `lem:angular` | Uniform growth, the root, finite integrations by parts and the angular integral with its error. | [KummerGrowthUniform](../CLRT/KummerGrowthUniform.lean), [KummerMellinCrossing](../CLRT/KummerMellinCrossing.lean), [AngularEstimate](../CLRT/AngularEstimate.lean), [AngularIter](../CLRT/AngularIter.lean) |
| **W** `lem:flat`, `eq:transport`, `eq:volterra`<br>**S** `lem:flat`, `eq:transport`, `eq:volterra` | Transport identity, compatible solutions to all rows and cancellation at the moving boundary. | [AngularTransport](../CLRT/AngularTransport.lean), [VolterraMain](../CLRT/VolterraMain.lean), [VolterraCancellation](../CLRT/VolterraCancellation.lean), [AngularFlat](../CLRT/AngularFlat.lean) |
| **W** `eq:ABC`<br>**S** `eq:ABC` | The gain identity, convergence and analytic extension. | [ABCIdentity](../CLRT/ABCIdentity.lean), [ABCExistence](../CLRT/ABCExistence.lean), [ABCExtend](../CLRT/ABCExtend.lean), [ABCMoments](../CLRT/ABCMoments.lean) |
| **W** `lem:singularity`<br>**S** `lem:singularity` | Continuation of a finite sum with positive kernels and the moving-saddle calculation. | [Singularity](../CLRT/Singularity.lean), [Saddle](../CLRT/Saddle.lean), [SaddleWindow](../CLRT/SaddleWindow.lean) |
| **W** `eq:tiny-angle`<br>**S** `eq:tiny-angle` | Small-angle estimates, a shrinking interval, both signed shells and the two integrability conclusions. | [TinyAngle](../CLRT/TinyAngle.lean), [SmallAngleSum](../CLRT/SmallAngleSum.lean), [AngularRateShell](../CLRT/AngularRateShell.lean), [ABCMoments](../CLRT/ABCMoments.lean), [Margins](../CLRT/Submission/Margins.lean), [GainTail](../CLRT/GainTail.lean), [LossTailBound](../CLRT/LossTailBound.lean) |

## Appendix K

| Source and labels | Calculation | Selected Lean modules |
| --- | --- | --- |
| **W** `sec:plugproof`, `sec:gram`<br>**A** `sec:plugproof`, `sec:gram` | Projected eigenvalues, whitening signs and the link to the observed residual estimator. | [WhiteningSigns](../CLRT/WhiteningSigns.lean), [PlugGram](../CLRT/PlugGram.lean), [PlugRoots](../CLRT/PlugRoots.lean), [PlugEstimatorLink](../CLRT/PlugEstimatorLink.lean) |
| **W** `sec:plugsize`<br>**A** `sec:plugsize` | The strong-signal F limit, maximization over nuisance length, continuity, strict monotonicity and recalibration. | [ExactPlugLimit](../CLRT/ExactPlugLimit.lean), [PlugSizeF](../CLRT/PlugSizeF.lean), [PlugSizeRaw](../CLRT/PlugSizeRaw.lean), [PlugRecalibrated](../CLRT/PlugRecalibrated.lean) |
| **W** `sec:plugone`<br>**A** `sec:plugone` | Scale identities, radial uniqueness and the one-instrument admissibility argument. | [PlugOne](../CLRT/PlugOne.lean), [PlugSingle](../CLRT/PlugSingle.lean), [PlugSingleLaw](../CLRT/PlugSingleLaw.lean), [PlugRaw](../CLRT/PlugRaw.lean) |
| **W** `sec:pluglik`, `eq:flaglik`<br>**A** `sec:pluglik`, `eq:flaglik` | Independence, scatter density and the likelihood on the reduced coordinates. | [ExactPlugQR](../CLRT/ExactPlugQR.lean), [PlugScatterLaw](../CLRT/PlugScatterLaw.lean), [PlugLikelihood](../CLRT/PlugLikelihood.lean) |
| **W** `sec:plugexchange`, `eq:flagexchange`<br>**A** `sec:plugexchange`, `eq:flagexchange` | A balanced transfer that works at every identified alternative. | [PlugPair](../CLRT/PlugPair.lean), [PlugExchangePatch](../CLRT/PlugExchangePatch.lean), [PlugGain](../CLRT/PlugGain.lean) |
| **W** `sec:plugangle`, `eq:flagcov`<br>**A** `sec:plugangle`, `eq:flagcov` | Angular ordering, covariance sign, a binary decision and the comparison uniform over the covariance. | [ExactPlugTheta](../CLRT/ExactPlugTheta.lean), [PlugAngle](../CLRT/PlugAngle.lean), [PlugRawPurify](../CLRT/PlugRawPurify.lean), [TheoremFour](../CLRT/TheoremFour.lean) |

## Sources compared for v0.2.0

SHA-256 identifies the exact LaTeX sources, including formatting. The manuscripts are distributed separately. A change to a date or footnote also changes the digest.

| Document | Source file | SHA-256 |
| --- | --- | --- |
| Working paper | `clrt-inadmissibility.tex` | `ad686ea183005f96682b0a62781256118462b8dd5caa78a7dc2b7052c8e06447` |
| Article | `clrt-inadmissibility.tex` | `27d6e97e983bdc100d3b50a4ab47fe849854b89e2a3b6f06c0618a1a8f6d3a53` |
| Supplement | `clrt-supplement.tex` | `8187b159b7e914227c6a826fdc5f7f7937543e4274e1f1bc983c13976bdb22e6` |
