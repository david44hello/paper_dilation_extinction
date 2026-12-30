# The Unique-Threshold Conjecture Raised by Alfaro–Hamel–Roques (2024) Fails in General: Scaling Up an Invading Set Can Cause Extinction

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v1` (2026-12-29)  
**Permanent record:** https://mathpreprints.org/BXLVV.JRKZH  
**Preprint (Zenodo, v1):** https://doi.org/10.5281/zenodo.25770016  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25770015

## Abstract

Start a bistable reaction–diffusion equation $`u_t=\Delta u+f(u)`$ in $`\mathbb R^N`$, with $`\int_0^1f>0`$, from the indicator function of a bounded set $E$ of positive measure. Small dilations $`\mu E`$ of the set lead to extinction and large ones to invasion. Alfaro, Hamel and Roques wrote that it is tempting to conjecture that exactly one dilation separates the two, as for star-shaped sets, and left the question open. We show that this fails in every dimension, under an explicit condition on $f$. There are a finite union $E$ of boxes and $`\mu_1<\mu_2`$ such that $`\mu_1E`$ leads to invasion and the larger copy $`\mu_2E`$ to extinction, so at least three dilations of $E$ are threshold cases. The condition holds whenever $f$ is strictly concave near its unstable zero $`\theta`$, and also for the cubic $`f(s)=s(1-s)(s-\theta)`$ with $`\frac{265}{608}<\theta<\frac12`$. The reason is that in the larger copy the reaction has time to act before diffusion has evened out the pattern, and this can push the mean density below $`\theta`$.

## Lean 4 verification

- **Lean 4 source:** https://github.com/david44hello/paper_dilation_extinction/tree/main/lean
- **Scope (full conditional formalization of version 1):** All main results of version 1 of the paper (Theorem 1.1, both parts of Corollary 1.2, and Lemma 3.1; 12 compared declarations in total: 1 unconditional and 11 conditional) are proved in Lean 4 (`v4.37.1`) with no custom axioms and no steps of this paper's own proofs assumed. The 11 conditional results take standard outside results (`HeatTheory`, `CauchyTheory`, `LargeBall`, and `AHR`) as explicit theorem hypotheses; those external inputs are not proved in this repository.
- **Independent verification:** Checked by Lean 4, `nanoda`, and `lake comparator` against the standalone specification in `lean/RegistryChallenge.lean`.
- **Guide and claim map:** See [`lean/README.md`](lean/README.md), [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md), and [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv), and [the Lean proof page](https://mathpreprints.org/u/davegoel/lean/repo/paper_dilation_extinction/) for proof news.

## Contents

- `paper/dilation_extinction_v1.pdf`: the paper (v1, 4 pages).
- `paper/dilation_extinction_v1.tex`: its LaTeX source.
- `lean/`: full conditional Lean 4 formalization of version 1 (12 compared declarations: 1 unconditional and 11 conditional on explicit external PDE hypotheses).
- `LICENSE`: terms for the Lean 4 formalization, scripts, and documentation.
- `SHA256SUMS`: checksums of the files.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- Original Lean 4 formalization (`lean/`), scripts, and documentation: Copyright (C) Dave Goel 2026–now. All rights reserved. See [`LICENSE`](LICENSE).
- Third-party dependencies (Lean 4 and Mathlib) retain their own terms.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_dilation_extinction/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_dilation_extinction/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-29 22:05:08 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982218** (`2026-12-29 22:41:59 UTC`)
- **`lean_v1`** — [`timestamps/lean_v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_dilation_extinction/blob/main/timestamps/lean_v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/lean_v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_dilation_extinction/blob/main/timestamps/lean_v1/SHA256SUMS.txt) (49 files under `lean/`) | RFC 3161 (DigiCert): `2026-12-30 04:39:40 UTC` (verified) | Bitcoin (OpenTimestamps): Pending Bitcoin confirmation (submitted `2026-12-30 04:39 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
