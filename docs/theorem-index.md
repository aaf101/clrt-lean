# Working paper results in Lean

[Submission](submission-index.md) · [Proofs by label](proof-map.md) · [Overview](mathematical-overview.md) · [Verification guide](verification.md) · [Repository](../README.md)

The [working paper release](https://github.com/aaf101/clrt-lean/tree/v0.1.0) has four theorems, three propositions, five corollaries and six lemmas. Each link below opens the corresponding declaration. All names are relative to `CLRT`. For example, run `#check CLRT.Raw.theorem_one` after `import CLRT`.

The classification uses $k=n+1$ to cover every positive instrument count. The improvement and rate results use $k=n+2$ to cover every count of at least two. See [admissibility](../CLRT/Decision.lean#L54), [the CLRT](../CLRT/Statistic.lean#L52), [the improvement conditions](../CLRT/Reduction.lean#L39) and [the rate definitions](../CLRT/RateClasses.lean#L80) for the objects in the statements.

## Theorems

| Result | Conclusion | Lean declarations |
| --- | --- | --- |
| Theorem 1 | Known covariance. The CLRT is inadmissible exactly when $k\ge 2$. The improvement is simultaneous over identified alternatives. | [`classification`](../CLRT/Main.lean#L51) in standardized coordinates, [`Raw.theorem_one`](../CLRT/TheoremOne.lean#L71) and [`Raw.improvement_on_sample`](../CLRT/TheoremOne.lean#L84) on the full sample |
| Theorem 2 | Below the threshold, the three power exponents are $-1/4$ and the disagreement exponent is $-1/6$. One fixed binary rule attains the stated lower bounds. | [`Upper.theorem_two`](../CLRT/TheoremTwo.lean#L18) |
| Theorem 3 | At the threshold disagreement decays faster than every inverse power. Above it, the bounds depend on dimension and invariance. | [`Critical.theorem_three_i`](../CLRT/Threshold.lean#L29), [`Favor.theorem_three_ii`](../CLRT/FavorMix.lean#L26), [`High.invariant_rates`](../CLRT/ReserveRates.lean#L15) |
| Theorem 4 | Estimated covariance with $N-k\ge2$. The classification holds at each nominal index and the improvement preserves every null rejection probability. | [`PlugRaw.theorem_four`](../CLRT/TheoremFour.lean#L73), [`PlugRaw.on_sample`](../CLRT/TheoremFour.lean#L90), [`PlugRaw.improvement`](../CLRT/TheoremFour.lean#L48) |

## Propositions

| Result | Conclusion | Lean declarations |
| --- | --- | --- |
| Proposition 1 | Admissibility at fixed nonzero $T$ and conditional losses for every global dominator at arbitrarily weak first stages. | [`conditional_admissibility`](../CLRT/Proposition.lean#L49), [`conditional_loss`](../CLRT/Proposition.lean#L65) |
| Proposition 2 | Under the specified weights the CLRT attains the optimal first-order average type II error among level tests. | [`FirstOrder.proposition_two`](../CLRT/FirstOptimal.lean#L48), [`FirstOrder.chj_limit`](../CLRT/FirstOptimal.lean#L66) |
| Proposition 3 | At or below the threshold no global weak improvement can switch permanently to the two-sided Lagrange multiplier test above a finite cutoff. | [`Critical.proposition_three`](../CLRT/Threshold.lean#L36) |

## Corollaries

| Result | Conclusion | Lean declarations |
| --- | --- | --- |
| Corollary 1 | An improving test can differ from the CLRT with uniformly small probability. | [`small_disagreement`](../CLRT/KnownConsequences.lean#L12) |
| Corollary 2 | Inversion preserves coverage and reduces expected length on bounded intervals of positive length when the first stage is nonzero. | [`Inversion.corollary_two`](../CLRT/InversionMain.lean#L15), [`Inversion.corollary_two_raw`](../CLRT/InversionRaw.lean#L130) |
| Corollary 3 | A single competitor has strictly higher weighted power for every distribution giving identified alternatives positive probability. | [`failure_at_infinity`](../CLRT/KnownConsequences.lean#L25) |
| Corollary 4 | Knowing the first-stage direction gives pointwise and average upper bounds on gains. | [`Oracle.corollary_four_pointwise`](../CLRT/OracleGain.lean#L15), [`Oracle.corollary_four_wap`](../CLRT/OracleWAP.lean#L27) |
| Corollary 5 | Inverted sets inherit bounds on expected length and symmetric difference. The circular model yields the arc length rates. | [`Arc.raw_bound`](../CLRT/ArcBounds.lean#L51), [`Arc.changed_bound`](../CLRT/ArcBounds.lean#L26), [`Arc.conventional`](../CLRT/ArcSetLog.lean#L101), [`Arc.clrt_limit`](../CLRT/ArcSetFirst.lean#L57), [`High.RatesAt`](../CLRT/HighRate.lean#L48) via [`High.invariant_rates`](../CLRT/ReserveRates.lean#L15) |

## Lemmas

| Result | Role in the argument | Lean declarations |
| --- | --- | --- |
| Lemma 1 | Uniform positivity of the normalized dual objective over finitely supported priors for each admissible tilt and cutoff. | [`LemmaOne`](../CLRT/DualSequence.lean#L43) is the statement, [`lemma_one`](../CLRT/Main.lean#L27) its proof |
| Lemma 2 | The transform of a nonzero positive measure with the required exponential moment cannot vanish throughout an open interval of the CLRT boundary. | [`exact_nonvanishing`](../CLRT/Exact.lean#L19) |
| Lemma 3 | A truncated Laplace transform approximates the difference between the calibrated critical value and its limit with exponentially small error. | [`Laplace.lemma_cal`](../CLRT/LaplaceCalibration.lean#L84) |
| Lemma 4 | The angular transform admits a uniform exponential error bound. | [`Kummer.lemma_angular`](../CLRT/AngularEstimate.lean#L108), [`Kummer.density_regular`](../CLRT/AngularDensity.lean#L75) |
| Lemma 5 | The Volterra weights give uniform cancellation along the moving boundary. | [`Volterra.lemma_flat`](../CLRT/AngularFlat.lean#L27) |
| Lemma 6 | Under the stated kernel bounds, analytic continuation of the sum implies convergence of every integral across the endpoint. | [`Singularity.lemma_singularity`](../CLRT/Singularity.lean#L54) |

## Further comparisons

- [`GivenQ.conditional_loss`](../CLRT/GivenQLoss.lean#L97) proves a loss conditional on $q=T'T$ at some identified alternative. Proposition 1 has stronger quantifiers for the full vector $T$.
- [`CHJ.rankings`](../CLRT/CHJMain.lean#L93) compares a fixed improvement to a changing sequence of weighted power maximizers. Both strict comparisons are eventual.
- [`Critical.exponential`](../CLRT/Threshold.lean#L21) gives a stronger upper bound at the threshold for some positive exponent. The optimal exponent remains open.
- [`PlugRaw.estimator_agreement`](../CLRT/PlugEstimatorLink.lean#L79) connects the test with the sample residual covariance. [`PlugRaw.recalibrated_improvement`](../CLRT/PlugRecalibrated.lean#L15) gives the comparison at exact supremum size.
