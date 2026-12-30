# The Unique-Threshold Conjecture Raised by Alfaro–Hamel–Roques (2024) Fails in General: Scaling Up an Invading Set Can Cause Extinction

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v1` (2026-12-29)  
**Permanent record:** https://mathpreprints.org/BXLVV.JRKZH  
**Preprint (Zenodo, v1):** https://doi.org/10.5281/zenodo.25770016  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25770015

## Abstract

Start a bistable reaction–diffusion equation $`u_t=\Delta u+f(u)`$ in $`\mathbb R^N`$, with $`\int_0^1f>0`$, from the indicator function of a bounded set $E$ of positive measure. Small dilations $`\mu E`$ of the set lead to extinction and large ones to invasion. Alfaro, Hamel and Roques wrote that it is tempting to conjecture that exactly one dilation separates the two, as for star-shaped sets, and left the question open. We show that this fails in every dimension, under an explicit condition on $f$. There are a finite union $E$ of boxes and $`\mu_1<\mu_2`$ such that $`\mu_1E`$ leads to invasion and the larger copy $`\mu_2E`$ to extinction, so at least three dilations of $E$ are threshold cases. The condition holds whenever $f$ is strictly concave near its unstable zero $`\theta`$, and also for the cubic $`f(s)=s(1-s)(s-\theta)`$ with $`\frac{265}{608}<\theta<\frac12`$. The reason is that in the larger copy the reaction has time to act before diffusion has evened out the pattern, and this can push the mean density below $`\theta`$.

## Contents

- `paper/dilation_extinction_v1.pdf`: the paper (v1, 4 pages).
- `paper/dilation_extinction_v1.tex`: its LaTeX source.
- `SHA256SUMS`: checksums of the files.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-29 22:05:08 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982218** (`2026-12-29 22:41:59 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
