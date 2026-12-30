# Why the number of instruments matters

[Working paper](theorem-index.md) · [Submission](submission-index.md) · [Verification guide](verification.md) · [Repository](../README.md)

The numbering here follows the working paper. The [submission index](submission-index.md) gives the article and supplemental appendix numbers.

Suppose a researcher tests a coefficient in a Gaussian instrumental variables model. The first stage can be arbitrarily weak. Is there one test that preserves the CLRT's rejection probability at every null and increases power at every identified alternative? The requirement that **one rule work everywhere** is central. A collection of different tests, each tailored to one alternative, would leave the question open.

## The comparison

A [test](../CLRT/Decision.lean#L15) assigns a measurable rejection probability between zero and one to each sample. Its risk is its rejection probability under the null and its acceptance probability under the alternative. A test dominates another if it has weakly smaller risk everywhere and strictly smaller risk somewhere. An admissible test has no such competitor.

The null is $\beta=\beta_0$. At a false null, identification requires a nonzero first-stage vector $\pi$. If $\pi=0$, different values of $\beta$ generate the same distribution, so preserving all null rejection probabilities rules out a strict gain there.

With known covariance, standardization gives two independent Gaussian columns

$$
S\sim N_k(au,I_k),\qquad T\sim N_k(bu,I_k),\qquad \lVert u\rVert=1.
$$

Here $k$ counts instruments. The means share a first-stage direction $u$. Under the null $a=0$, while $b$ is unrestricted. The CLRT compares the largest eigenvalue of the Gram matrix of $(S,T)$, less $q=T'T$, with the conditional critical value $c(q)$. See the [rejection rule](../CLRT/Statistic.lean#L52) and its [calibration](../CLRT/Known.lean#L15).

## One instrument and two instruments

For $k=1$ the statistic reduces to $S^2$. Holding the mean of $T$ fixed, compare the null with an equally weighted mixture of two opposite shifts of $S$. The likelihood ratio $e^{-a^2/2}\cosh(aS)$ increases strictly with $|S|$. A test that respects the size bound and differs from the CLRT with positive null probability must then sacrifice power against the mixture. It cannot weakly improve power at both shifts. See [the one-instrument proof](../CLRT/OneInstrument.lean).

For $k\ge2$ the rejection boundary also depends on the component of $S$ orthogonal to $T$. The proof reallocates rejection probability while keeping conditional size fixed. The [improvement statement](../CLRT/Reduction.lean#L39) gives one binary rule $\psi$ and one $\delta>0$ such that, for all $a\ne0$, all $b$ and all unit vectors $u$,

$$
\mathbb E_{a,b,u}[\psi-\phi]\ \ge\ \delta a^2 e^{-(a^2+b^2)/2},
$$

where $\phi$ denotes the CLRT. The [full-sample result](../CLRT/TheoremOne.lean#L84) allows any fixed finite cutoff $\xi\ge0$. The two tests agree whenever the smaller Gram eigenvalue is at most $\xi$.

### Why this is compatible with conditional admissibility

Fix a nonzero $T=t$. If a competitor has equal conditional size and differs from the CLRT with positive conditional null probability, it loses power at some mean of $S$. Which mean incurs a loss can depend on $t$. When we fix an alternative and average over the distribution of $T$ at that alternative, gains at other values of $t$ can more than offset the losses. The proof distinguishes [losses conditional on the full vector](../CLRT/Proposition.lean#L65) from [losses conditional on its squared length](../CLRT/GivenQLoss.lean#L97).

### Following the proof of Lemma 1

For a finite distribution over alternatives, consider the largest weighted gain available to a feasible reallocation of rejection probability. Lemma 1 gives a positive lower bound after normalizing this objective, uniformly over such distributions for each allowed choice of parameters. Separation and compactness then give a single test that works for every alternative. A monotone rearrangement removes randomization.

The [statement](../CLRT/DualSequence.lean#L43) is called `LemmaOne` and the [proof](../CLRT/Main.lean#L27) is called `lemma_one`. To read the proof by contradiction, follow four steps.

1. [Escape to large means](../CLRT/SectorEstimate.lean). A sequence driving the normalized objective to zero cannot keep positive tilted mass in a bounded region. The [nonvanishing lemma](../CLRT/Exact.lean#L19) explains the obstruction.
2. [Boundary comparisons](../CLRT/BoxGeometrySwap.lean). Moving probability between small regions on opposite sides of the boundary forces the normalized likelihood differences to be small.
3. [Spectral argument](../CLRT/SpectralProfile.lean). A limiting Gaussian average has a boundary zero with nonzero derivative.
4. [Critical-value correction](../CLRT/PoleReduction.lean#L63). The asymptotic correction to the calibrated critical value forces that same derivative to vanish.

Intermediate files often state what a later proof must supply. For instance, [`known_given_lemma_one`](../CLRT/DualSequence.lean) takes the lemma as a hypothesis. [`known_improvement`](../CLRT/Main.lean#L42) applies it to the proved lemma.

## How large can the gain be?

Take known covariance and fix $k\ge2$. Write $R^2=a^2+b^2$. The weighted comparison fixes the signal length, draws the first-stage direction uniformly and independently, and uses a fixed coefficient density continuous and positive at the null. At conventional levels $0<\alpha<2\Phi(-1)\approx0.31731$, [Theorem 2](../CLRT/TheoremTwo.lean#L18) gives distinct rates for power and disagreement. Here $\Phi$ is the standard normal distribution function.

| Largest attainable quantity under global weak improvement | Rate as $R$ grows |
| --- | --- |
| Power gain at the most favorable alternative on the sphere of radius $R$ | $\exp(-R^2/4+o(R^2))$ |
| The same gain restricted to rotation-invariant tests | $\exp(-R^2/4+o(R^2))$ |
| Weighted average power gain under the paper's fixed-length weights | $\exp(-R^2/4+o(R^2))$ |
| Probability of a different decision at the most favorable point | $\exp(-R^2/6+o(R^2))$ |

Changing a rejection into an acceptance and changing an acceptance into a rejection both count toward disagreement. Their contributions to the power gain have opposite signs.

At the threshold, [the formal proof](../CLRT/Threshold.lean#L21) gives an upper bound of the form $M\exp(-cR^2)$ with $c>0$. Above the threshold, the [rotation-invariant and average gains](../CLRT/ReserveRates.lean#L15) have orders $R^{-4}$ and $R^{-5}$. The [unrestricted gain](../CLRT/FavorMix.lean#L26) has order $R^{-2}$ for $k\ge4$. Logarithmic gaps remain for $k=2,3$.

## Estimating covariance

The [plug-in experiment](../CLRT/TheoremFour.lean#L73) estimates covariance from unrestricted residuals with $m=N-k\ge2$. At a fixed nominal index the null rejection probability may vary with the nuisance parameters. The improving test matches it separately at each null. [Recalibration](../CLRT/PlugRecalibrated.lean#L15) chooses a nominal index for which the supremum of those probabilities equals the desired size. The same classification holds in both comparisons.
