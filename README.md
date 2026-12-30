# Inadmissibility of the conditional likelihood ratio test

[![Lean verification](https://github.com/aaf101/clrt-lean/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/aaf101/clrt-lean/actions/workflows/lean.yml)
[![Lean 4.37.1](https://img.shields.io/badge/Lean-4.37.1-315b7d)](lean-toolchain)
[![License Apache 2.0](https://img.shields.io/badge/license-Apache%202.0-586953)](LICENSE)

**Andrés Aradillas Fernández** · Massachusetts Institute of Technology

Can a test have strictly higher power than the conditional likelihood ratio test (CLRT) at every identified alternative while preserving its rejection probability at every null?

**Yes, exactly when there are at least two instruments.** This repository contains the Lean 4 proofs for *Inadmissibility of the Conditional Likelihood Ratio Test in Gaussian Instrumental Variables Models*. The model has one endogenous regressor, fixed full-rank instruments and Gaussian errors. The results hold in finite samples at every level $0<\alpha<1$.

| Experiment | One instrument | Two or more instruments |
| --- | --- | --- |
| [Known covariance](CLRT/TheoremOne.lean#L71) | Admissible even among randomized tests | One nonrandomized test preserves conditional size and strictly raises power at every identified alternative. |
| [Estimated covariance](CLRT/TheoremFour.lean#L73) | Admissible even among randomized tests | One nonrandomized test matches every null rejection probability of the plug-in CLRT and strictly raises power at every identified alternative. |

The second row uses the unrestricted residual covariance estimator with at least two residual degrees of freedom. The result also holds [after recalibration to exact size](CLRT/PlugRecalibrated.lean#L15). An identified alternative has a false null and a nonzero first stage.

## Choose the paper version

| Version | Results and navigation |
| --- | --- |
| [v0.1.0](https://github.com/aaf101/clrt-lean/releases/tag/v0.1.0) | [Working paper](docs/theorem-index.md) · 18 numbered results |
| [v0.2.0](https://github.com/aaf101/clrt-lean/releases/tag/v0.2.0) | [Submission article and supplemental appendix](docs/submission-index.md) · 8 and 9 numbered results, with the complete working paper library |

Version 0.2.0 reuses all 1,127 source modules of the working paper unchanged. The submission adds explicit statements in `CLRT.Submission` and `CLRT.Submission.Supplement`, together with proofs for additional claims in the text. **Article Theorem 2** concerns estimated covariance. **Supplement Theorem S.1** gives the sharp power bounds. The [proof map](docs/proof-map.md) traces the source labels in all three documents to Lean.

## Explore the proofs

- **[Mathematical overview](docs/mathematical-overview.md)** explains why conditional admissibility is compatible with an unconditional improvement, and how large that improvement can be.
- **[Working paper index](docs/theorem-index.md)** maps all 18 named results to their Lean statements. Start with [the proof of Lemma 1](CLRT/Main.lean#L27), [the full-sample improvement](CLRT/TheoremOne.lean#L84) or [the power bounds](CLRT/TheoremTwo.lean#L18).
- **[Worked cases](Checks/BoundaryCases.lean)** specialize the proofs to one and two instruments, 5% tests, the critical level and the three dimension regimes above it.

These are existence and comparison results. The project does not supply an executable replacement for the CLRT on empirical data.

## Reproduce the checks

Install [elan](https://github.com/leanprover/elan), Git and Python 3. Run the following in a shell. The project pins Lean and mathlib to v4.37.1.

```sh
git clone https://github.com/aaf101/clrt-lean.git
cd clrt-lean
git switch --detach v0.2.0
lake exe cache get
python3 audit.py
lake env lean -DwarningAsError=true Checks/BoundaryCases.lean
lake env lean -DwarningAsError=true Checks/Submission.lean
lake env lean -DwarningAsError=true Checks/ProofRoutes.lean
LEAN_NUM_THREADS=2 lake env leanchecker --verbose CLRT
```

The [verification guide](docs/verification.md) explains each check and shows how to inspect individual statements and their dependencies.

| Verification | v0.1.0 | v0.2.0 |
| --- | ---: | ---: |
| Project modules including `CLRT.lean` | 1,128 | 1,134 |
| Public theorem and lemma declarations checked by name | 4,159 | 4,229 |
| Compiled declarations checked for axiom dependencies | 13,912 | 14,017 |
| Project axioms or dependencies on unfinished proofs | 0 | 0 |

## How the proofs were developed

OpenAI Codex agents wrote and revised the Lean proofs, searched mathlib and ran the build and dependency checks. Separate agents reconstructed the mathematics from the Lean sources without seeing the papers. An independent reviewer compared the reconstructions and formal statements with both paper versions and the supplemental appendix. The [submission index](docs/submission-index.md) records the scope and differences in derivation. Some formal arguments take a different route to the stated result. Lean checks the formal statements against their hypotheses. The correspondence to the economic model and the paper requires a separate mathematical judgment.

## Citation and license

If you build on these results, please cite both the paper and the formalization. [CITATION.cff](CITATION.cff) provides the software citation and identifies the paper.

- Andrés Aradillas Fernández (2026). *Inadmissibility of the Conditional Likelihood Ratio Test in Gaussian Instrumental Variables Models*. Working paper.
- Andrés Aradillas Fernández (2026). *clrt-lean*, version 0.2.0. [GitHub](https://github.com/aaf101/clrt-lean/releases/tag/v0.2.0).

The formalization is available under the [Apache License, Version 2.0](LICENSE). See [NOTICE](NOTICE) for attribution. The paper is separate from this distribution.
