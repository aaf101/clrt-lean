# Submission article and supplemental appendix

[Working paper index](theorem-index.md) · [Proofs by label and source digests](proof-map.md) · [Verification](verification.md)

Version 0.2.0 keeps the working paper proof library intact. The article and supplement import its definitions and proofs. Their statements live in `CLRT.Submission` and `CLRT.Submission.Supplement`. The same `import CLRT` exposes all three sets of names.

```lean
import CLRT

#check CLRT.Submission.theorem_one
#check CLRT.Submission.theorem_one_improvement
#check CLRT.Submission.theorem_two
#check CLRT.Submission.Supplement.theorem_s1
#print axioms CLRT.Submission.lemma_one
```

## Article

The classification uses $k=n+1$ and the improvements use $k=n+2$. The rule in Theorem 1 is chosen before the coefficient and first stage. Its size statement conditions on $T$ and its power comparison averages over $T$. Theorem 2 compares the plug-in tests at each nominal index. Section 4.2 treats recalibration separately.

| Submission | Working paper | Statement | Lean declarations |
| --- | --- | --- | --- |
| Theorem 1 | Theorem 1 | With known covariance the CLRT is inadmissible exactly for $k\ge 2$. One binary rule improves power at every identified alternative while preserving conditional size and agreement below the prescribed cutoff. | [`theorem_one`](../CLRT/Submission/Main.lean#L35), [`theorem_one_standardized`](../CLRT/Submission/Main.lean#L44), [`theorem_one_improvement`](../CLRT/Submission/Main.lean#L80) |
| Corollary 1 | Corollary 1 | The probability of a different decision can be made uniformly small. | [`corollary_one`](../CLRT/Submission/Main.lean#L157) |
| Corollary 2 | Corollary 2 | Coverage and expected lengths of the inverted sets on the line and circle. | [`corollary_two`](../CLRT/Submission/Main.lean#L168) |
| Proposition 1 | Proposition 1 | Admissibility at fixed $T$. For every false coefficient a dominator has a conditional loss at some arbitrarily weak nonzero first stage. | [`proposition_one_fixed`](../CLRT/Submission/Main.lean#L189), [`proposition_one_loss`](../CLRT/Submission/Main.lean#L200), [`proposition_one_on_sample`](../CLRT/Submission/Main.lean#L245) |
| Corollary 3 | Corollary 3 | The same test strictly improves weighted average power whenever the weights put positive mass on identified alternatives. | [`corollary_three`](../CLRT/Submission/Main.lean#L287) |
| Lemma 1 | Lemma 1 | Strictly positive infimum of the dual objective over finite priors, for each allowed tilt and cutoff. | [`lemma_one`](../CLRT/Submission/Main.lean#L303) |
| Lemma 2 | Lemma 2 | Nonvanishing on every open interval for the boundary transform of a nonzero positive measure with the stipulated exponential moment. | [`lemma_two`](../CLRT/Submission/Main.lean#L323) |
| Theorem 2 | Theorem 4 | The classification for the plug-in CLRT with at least two residual degrees of freedom. One rule works for every positive-definite covariance. It ties at each null and strictly improves at each identified alternative. The gain can approach zero. | [`theorem_two`](../CLRT/Submission/Main.lean#L360), [`theorem_two_on_sample`](../CLRT/Submission/Main.lean#L339), [`theorem_two_improvement`](../CLRT/Submission/Main.lean#L420) |

## Supplemental appendix

All nine results concern known covariance with $k\ge2$. The threshold is $\alpha_0=2\Phi(-1)$. The restriction $0<\alpha<\alpha_0$ for the sharp logarithmic rates has no bearing on either inadmissibility theorem.

| Submission | Working paper | Statement | Lean declarations |
| --- | --- | --- | --- |
| Proposition S.1 | Proposition 2 | The CLRT and the best level tests have the same leading average type II error under the specified weights. | [`proposition_s1`](../CLRT/Submission/Supplement.lean#L47), [`proposition_s1_chj`](../CLRT/Submission/Supplement.lean#L59) |
| Corollary S.1 | Corollary 4 | Knowing the direction gives pointwise and weighted average power bounds. | [`corollary_s1_pointwise`](../CLRT/Submission/Supplement.lean#L128), [`corollary_s1_wap`](../CLRT/Submission/Supplement.lean#L140) |
| Theorem S.1 | Theorem 2 | Below the threshold, the log gains divided by $R^2$ converge to $-1/4$ and the log disagreement divided by $R^2$ to $-1/6$. A single test attains both rates. | [`theorem_s1`](../CLRT/Submission/Supplement.lean#L194) |
| Lemma S.1 | Lemma 3 | Laplace representation for the critical value with exponentially small remainder. | [`lemma_s1`](../CLRT/Submission/Supplement.lean#L257) |
| Lemma S.2 | Lemma 4 | Angular transform, regularity of its density and uniform geometric bounds. | [`lemma_s2`](../CLRT/Submission/Supplement.lean#L268), [`lemma_s2_density`](../CLRT/Submission/Supplement.lean#L281), [`lemma_s2_geometric`](../CLRT/Submission/Supplement.lean#L295) |
| Lemma S.3 | Lemma 5 | Volterra weights and cancellation along the moving boundary. | [`lemma_s3`](../CLRT/Submission/Supplement.lean#L308) |
| Lemma S.4 | Lemma 6 | Analytic continuation of the sum gives convergence of the separate integrals under the kernel assumptions. | [`lemma_s4`](../CLRT/Submission/Supplement.lean#L328) |
| Proposition S.2 | Proposition 3 | Scaled distance to the LM decision and the impossibility of agreement above a finite cutoff. The supplement excludes the threshold. | [`proposition_s2`](../CLRT/Submission/Supplement.lean#L399) |
| Corollary S.2 | Corollary 5 | General length bounds and CLRT limit. The two sharp arc rates are given below the threshold. | [`corollary_s2_interval`](../CLRT/Submission/Supplement.lean#L422), [`corollary_s2_circle`](../CLRT/Submission/Supplement.lean#L431), [`corollary_s2_rates`](../CLRT/Submission/Supplement.lean#L438), [`corollary_s2_clrt`](../CLRT/Submission/Supplement.lean#L450) |

Fifteen numbered statements agree with the working paper after normalizing whitespace in the statement bodies. The two exceptions are Proposition S.2 and Corollary S.2. The working paper includes the endpoint in Proposition 3 and additional high-level conclusions in Corollary 5. [Working paper Theorem 3](theorem-index.md#theorems) and its supporting Appendices F–I remain available separately. The article uses Appendix F for estimated covariance, formerly Appendix K.

## Supporting arguments

| Location | Additional claim | Lean declarations |
| --- | --- | --- |
| Article §2.3 | One-instrument mixture, conditional size, sign and rotation symmetries, vanishing gain, paired alternatives and the fixed-length comparison. | [`theorem_one_mixture`](../CLRT/Submission/Main.lean#L53), [`theorem_one_size`](../CLRT/Submission/Main.lean#L64), [`theorem_one_invariance`](../CLRT/Submission/Main.lean#L102), [`theorem_one_zero`](../CLRT/Submission/Main.lean#L111), [`paired_alternatives`](../CLRT/Submission/Main.lean#L132), [`bayes_disagreement`](../CLRT/Submission/Main.lean#L149) |
| After Corollary 2 | Either procedure can give the shorter realized set with positive probability under each parameter, on bounded intervals of positive length and on the circle. | [`realized_lengths`](../CLRT/Submission/AdditionalResults.lean#L69) |
| Article §2.4 | Conditional similarity and the integral identity relating conditional power to the original observations. | [`proposition_one_size`](../CLRT/Submission/Main.lean#L179), [`proposition_one_power`](../CLRT/Submission/Main.lean#L214) |
| Article §§2–3 | Uniform convergence of gains to zero at a fixed false coefficient. Both infima exclude the zero first stage. | [`uniform_gain_at_zero`](../CLRT/Submission/Vanishing.lean#L25), [`uniform_gain_on_sample`](../CLRT/Submission/Vanishing.lean#L88), [`identified_gain_infimum`](../CLRT/Submission/Vanishing.lean#L75), [`identified_gain_infimum_on_sample`](../CLRT/Submission/Vanishing.lean#L114) |
| Article §3 and S.3 | Gain bound at a fixed tilt, specialized to the range used in the supplement. | [`fixed_tilt`](../CLRT/Submission/Main.lean#L311), [`fixed_tilt`](../CLRT/Submission/Supplement.lean#L245) |
| Article §4.1 and F | Unrestricted residual estimate and ties at every null and at a zero first stage. | [`theorem_two_estimator`](../CLRT/Submission/Main.lean#L368), [`theorem_two_ties`](../CLRT/Submission/Main.lean#L431) |
| Article §4.2 | Null limit, overrejection, size curve, unique recalibration and the comparison at exact supremum size. | [`plugin_limit`](../CLRT/Submission/Main.lean#L380), [`plugin_no_level_improvement`](../CLRT/Submission/Main.lean#L390), [`plugin_size_curve`](../CLRT/Submission/Main.lean#L398), [`plugin_recalibration`](../CLRT/Submission/Main.lean#L410), [`plugin_recalibration_single`](../CLRT/Submission/Main.lean#L440), [`recalibrated_improvement`](../CLRT/Submission/Main.lean#L453) |
| Article §2.5 and S.1 | Local band, changing maximizer, eventual comparisons and their simultaneous version on a fixed finite set. | [`fixed_band`](../CLRT/Submission/Supplement.lean#L70), [`chj_maximizer`](../CLRT/Submission/Supplement.lean#L86), [`chj_rankings`](../CLRT/Submission/Supplement.lean#L97), [`chj_finite`](../CLRT/Submission/Supplement.lean#L114) |
| S.2 | Local power and the two leading constants for information about direction. | [`local_power`](../CLRT/Submission/Supplement.lean#L150), [`direction_limit`](../CLRT/Submission/Supplement.lean#L161), [`direction_average_limit`](../CLRT/Submission/Supplement.lean#L170) |
| S.3 | Comparison of suprema, weights on a sphere and proportional reduction of average type II error. | [`gain_order`](../CLRT/Submission/Supplement.lean#L185), [`weighted_sphere`](../CLRT/Submission/Supplement.lean#L217), [`proportional_reduction`](../CLRT/Submission/Supplement.lean#L232) |
| S.4.5–S.4.7 | Simultaneous strict margins for the two tails, small-angle bound, continuation and integrability. | [`tail_margins`](../CLRT/Submission/Margins.lean#L15), [`tiny_angle`](../CLRT/Submission/Supplement.lean#L342), [`continuation`](../CLRT/Submission/Supplement.lean#L355), [`integrability`](../CLRT/Submission/Supplement.lean#L369) |
| S.4.5 | At each real scale in the chosen interval one bound controls the sum of the five absolute integrals for every feasible test. The bound can depend on the scale. | [`uniform_abc`](../CLRT/Submission/Uniform.lean#L131) |
| S.5 | Five-instrument design, local exponent and loss from switching to LM. | [`kms_local`](../CLRT/Submission/Supplement.lean#L380), [`kms_switch`](../CLRT/Submission/Supplement.lean#L406) |

## How the proofs correspond

- **Article B.1.** The paper continues the equation along three segments. Lean uses [upper semicircles](../CLRT/Sector.lean) and local contraction. The [full sector estimate](../CLRT/SectorFullRate.lean) also covers the path in the paper. [ProofRoutes](../Checks/ProofRoutes.lean) applies it on all three segments with one common bound.
- **Article D.4.** The main proof of Lemma 1 uses [an energy argument](../CLRT/SpectralProfile.lean) to select the first mode. A separate [eigenfunction argument](../CLRT/EigenProfile.lean) proves the same spectral step using the expansion in the paper. [ProofRoutes](../Checks/ProofRoutes.lean) uses this expansion to derive Lemma 1 and the standardized classification.
- **Supplement S.4.5.** The paper takes the supremum of the interval of convergence. [Lean](../CLRT/ABCExtend.lean) rules out a first failure of integrability and the identity together. The [gain](../CLRT/GainTail.lean) and [loss](../CLRT/LossTailBound.lean) estimates supply local majorants. The simultaneous quarter margins in the text are also proved separately. Neither argument assumes convergence at the endpoint.
- **Supplement Lemma S.4.** The main positivity argument uses a [recurrence for Taylor coefficients](../CLRT/SingularityPositive.lean). The library also proves [positivity by the saddle calculation](../CLRT/Saddle.lean) used in the text.
- **Supplement S.4.6–S.4.7.** [TaylorRates](../CLRT/TaylorRates.lean) obtains the four logarithmic limits and the uniform upper bound via [shrinking cubes](../CLRT/LocalCubeTaylor.lean), a second Taylor estimate for small first means and a shell sum. The library also has a proof via [complex averages](../CLRT/UpperProfile.lean). The cube argument uses the second mean and the ratio of shifts as coordinates.
- **Checking the same test.** [The joint example](../Checks/Submission.lean) takes the witness of Theorem S.1 and applies the realized-length result to it without changing the rule.

## Scope of the comparison

For v0.2.0, two readers independently reconstructed the working paper and submission results from Lean sources with the comments removed. A separate reviewer compared the reconstructions and declarations with all three manuscripts. The comparison covered all 18 working paper statements and the 8 article and 9 supplement statements, including their hypotheses and the order of their quantifiers.

Two distinctions matter when reading the results. In Corollary 1 the projected residual gives a $\chi^2_{k-1}$ upper tail. In Theorem S.1 the CLRT decision is binary, so for a randomized competitor the conditional probability of a different realized decision is $|\psi-\phi|$. The event that the two rejection functions differ can have a larger probability.

The kernel checks the formal declarations. The comparison to the written mathematics is a separate review. The formalization includes stronger statements and alternative derivations in the places described above.
