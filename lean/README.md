<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

All main theorems of the paper are proved given the external results listed below. The classical PDE theory, the large-ball invasion criterion and the dilation result are explicit theorem hypotheses. These external inputs are not proved in this repository. There are no custom Lean axioms.

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | One statement is unconditional and eleven are proved with explicit outside hypotheses. | Passed |
| nanoda | An independent checker verified the exported proofs. | Passed |
| Comparator | The proved theorems match the separate Lean statements. | Passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_dilation_extinction/
<!-- LIVE-LINKS-END -->

# Dilation and extinction in bistable equations

Theorem numbers as in version 1 of the paper.

Lean 4 source: https://github.com/david44hello/paper_dilation_extinction/tree/main/lean

[The paper](https://doi.org/10.5281/zenodo.25770016) constructs a bounded set that leads to invasion at one scale and extinction at a larger scale. The formalization covers Theorem 1.1, both parts of Corollary 1.2, and Lemma 3.1. The [claim map](CLAIM_MAP.tsv) lists twelve compared statements. One is unconditional and eleven have explicit external hypotheses. The external inputs are not proved here.

## Results and hypotheses

* **Theorem 1.1** assumes (1.2) and a [0,1]-valued, 1-periodic profile with mean θ and negative correction. In every dimension N ≥ 1 the proof constructs a finite union of boxes of positive volume, with invasion at one scale and extinction at a larger scale. It gives a threshold dilation below, between and above these two scales. The Borel version `dilation_reversal` and the Lebesgue version `measurable_reversal` both use `CauchyTheory`, `LargeBall` and `AHR`. The latter takes an everywhere [0,1]-valued Lebesgue-measurable function, uses its restriction to [0,1] for the mean and requires negative `kernelPhi`. Under (1.2) and `CauchyTheory`, `correction_integrable` proves absolute convergence for [0,1]-valued, 1-periodic Lebesgue-measurable data of mean θ.
* **Corollary 1.2** gives the same reversal and three thresholds in every positive dimension. Under (1.2), `tangent_reversal` requires strict separation below the tangent in a punctured neighborhood of θ. The abstract’s strict concavity criterion is proved by `strict_concavity_reversal` under (1.2) and strict concavity on a neighborhood of θ. The example `concave_reversal` requires that the second derivative exist and be negative at θ. For the cubic f(x) = x(1−x)(x−θ), `cubic_reversal` applies when 265/608 < θ < 1/2. These four results use `CauchyTheory`, `LargeBall` and `AHR`. In this range `cubic_bistable` establishes (1.2) without outside inputs. Given `HeatTheory`, `cubic_value` computes the correction for θ plus the first three cosines of equal amplitude (1−θ)/3 and `cubic_pattern` verifies admissibility and strict negativity for that profile in this range.
* **Lemma 3.1** assumes f is C¹ on [0,1] and the initial profile is [0,1]-valued, 1-periodic and Lebesgue measurable. For some constants C, p₀ > 0 and all 0 < P ≤ p₀ and s ≥ 0, the deviation from the mean is bounded by C exp(−s). At rescaled time s = t/P² the mean differs from its initial value plus P² times the integral of the free-heat mean reaction from zero to s by at most C P⁴ s². The theorem `small_period` applies to every rescaled `Duhamel` solution under `HeatTheory`. The real-line version `physical_period` uses `CauchyTheory` and rescales space by P and time by P².

The [definitions](Dilation/Basic.lean) spell out each input. `HeatTheory` describes the classical periodic heat kernel, regularity, comparison and uniqueness for bounded periodic C² classical solutions. `CauchyTheory` includes this linear theory, the bounded-data mild Cauchy problem, comparison, scalar solutions and the periodic mild equation. The proof derives the planar lift and the rescaling. `LargeBall` is the Aronson–Weinberger large-ball invasion criterion in the form of [Alfaro, Hamel and Roques (1.6)](https://arxiv.org/pdf/2304.00828v2#page=4) at the initial time. It covers every level α strictly between θ and one, including levels below the more restrictive choice made in Section 4 of the paper. `AHR` gives openness and the small- and large-scale outcomes from [their Prop. 3.2](https://arxiv.org/pdf/2304.00828v2#page=10). These outside results are not proved here. See the [proof guide](WHAT_TO_READ.md) for the precise scope and proof steps.

## Checking the source

Use Lean 4.37.1 with the pinned Mathlib release. From this directory run

```sh
lake exe cache get
bash scripts/check.sh
```

[RegistryChallenge.lean](RegistryChallenge.lean) is the standalone specification. Its twelve proof placeholders are used only for comparison. [RegistrySolution.lean](RegistrySolution.lean) imports the completed proofs. The script builds the solution, checks the axiom reports and runs Comparator. Comparator checks agreement with the formal statements. Matching those statements to the paper requires reading the definitions and hypotheses.

Copyright (C) Dave Goel 2026–now. All rights reserved. See [LICENSE](../LICENSE).
