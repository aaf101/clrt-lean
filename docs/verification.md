# Checking the formalization

[Mathematical overview](mathematical-overview.md) · [Working paper](theorem-index.md) · [Submission](submission-index.md) · [Repository](../README.md)

## Reproduce the release checks

Use [elan](https://github.com/leanprover/elan) to select the version in [lean-toolchain](../lean-toolchain). You will also need Git, Python 3 and a shell. The Python audit uses only the standard library. The first build needs room for the Lean toolchain, mathlib and more than a thousand project modules.

```sh
git clone https://github.com/aaf101/clrt-lean.git
cd clrt-lean
git switch --detach v0.2.0
lean --version
lake exe cache get
python3 audit.py
lake env lean -DwarningAsError=true Checks/BoundaryCases.lean
lake env lean -DwarningAsError=true Checks/Submission.lean
lake env lean -DwarningAsError=true Checks/ProofRoutes.lean
LEAN_NUM_THREADS=2 lake env leanchecker --verbose CLRT
```

To reproduce the original working paper release, select `v0.1.0` and omit the commands for `Checks/Submission.lean` and `Checks/ProofRoutes.lean`. Check the exit status of each command. The project pins Lean 4.37.1 and mathlib v4.37.1. [lake-manifest.json](../lake-manifest.json) records the dependency revisions. The cache command fetches prebuilt dependencies. The project proofs are compiled locally. The [GitHub workflow](../.github/workflows/lean.yml) repeats the checks for pushes to `main` and for pull requests.

## What each step checks

1. [`audit.py`](../audit.py) runs `lake --wfail build`. It checks that [`CLRT.lean`](../CLRT.lean) imports every source module in [`CLRT/`](../CLRT/). It rejects unfinished-proof markers, new axiom declarations and `native_decide` in the scanned source.
2. For each public theorem or lemma detected by the source scan, the script asks Lean for its statement and axiom dependencies. Run `python3 audit.py --verbose` to see these individually.
3. In a separate pass, the script inspects the compiled environment. It enumerates the constants in each `CLRT` module, including private and generated declarations. It rejects project axioms and any dependency outside `propext`, `Classical.choice` and `Quot.sound`. An unfinished proof would introduce `sorryAx`, which is outside this list.
4. [`Checks/BoundaryCases.lean`](../Checks/BoundaryCases.lean) applies the theorems to concrete dimensions and levels. These examples include the change from one instrument to two with exactly two residual degrees of freedom, the power exponents at 5%, the threshold itself and the dimension changes at 50%. The main proofs do not import the examples.
5. [`Checks/Submission.lean`](../Checks/Submission.lean) imports the article and supplement from the root. It uses the same rule to establish the disagreement rate from Theorem S.1 and the two possible realized arc length orderings discussed after Corollary 2.
6. [`Checks/ProofRoutes.lean`](../Checks/ProofRoutes.lean) applies the sector estimate to the three segments in Appendix B.1 and proves Lemma 1 and the standardized classification via the eigenfunction expansion in Appendix D.4. It also applies the annulus argument of working paper Appendix F. These checks print the axioms of all four applications.
7. `leanchecker` replays the compiled declarations in the `CLRT` modules through Lean's kernel against their imports. The uppercase module name matters. Using two threads limits the number of concurrent checks.

## Inspect the conclusions directly

After building, run this example to inspect the decision criterion, the precise gain guarantee and the main results.

```sh
lake env lean --stdin <<'LEAN'
module
import CLRT

#print CLRT.Admissible
#print CLRT.Improvement
#print CLRT.LemmaOne
#check CLRT.lemma_one
#check CLRT.Raw.theorem_one
#check CLRT.Raw.improvement_on_sample
#check CLRT.Upper.theorem_two
#check CLRT.Critical.theorem_three_i
#check CLRT.Favor.theorem_three_ii
#check CLRT.PlugRaw.on_sample
#check CLRT.PlugRaw.recalibrated_improvement
#check CLRT.Submission.theorem_one
#check CLRT.Submission.theorem_two
#check CLRT.Submission.Supplement.theorem_s1
#print axioms CLRT.lemma_one
#print axioms CLRT.Raw.theorem_one
#print axioms CLRT.PlugRaw.theorem_four
LEAN
```

The [theorem index](theorem-index.md) supplies further names. Compare the hypotheses and the order of the quantifiers as well as the conclusion. For example, in [`Raw.improvement_on_sample`](../CLRT/TheoremOne.lean#L84) the improving rule is chosen before the structural parameters. A statement that chose a different rule for each alternative would answer a different question.

## Reading the counts

Version 0.2.0 contains 1,133 modules in `CLRT/` and one root module. The source audit checks 4,229 named theorems and lemmas across 1,103 modules. The compiled environment contains 14,017 project constants including 5,390 private names. Application files in `Checks/` are compiled separately. The 70 new public statements include restatements of existing results with the submission's numbering. They do not count as 70 distinct results in the papers.

The 18 working paper results and the 17 submission results overlap. See the [submission index](submission-index.md) for the correspondence and the [source map](proof-map.md) for the exact versions reviewed.

## Scope

A successful run establishes that Lean accepts the declarations with the stated assumptions and allowed axioms. The verification depends on the pinned Lean toolchain and imports. The replay targets the project modules. Matching a formal definition to an economic model, interpreting a theorem and comparing its assumptions to a paper require reading the statements. The [overview](mathematical-overview.md) explains those choices.
