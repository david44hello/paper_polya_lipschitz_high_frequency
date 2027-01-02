# Every Drum of Finite Perimeter Obeys Pólya's (1954) Conjecture at High Enough Pitch, and Planar Ones at Every Pitch Once Stretched Enough

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (2026-12-26)  
**Permanent record:** https://mathpreprints.org/CFSWV.JFFWN  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25668187  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25655098

## Abstract

Pólya conjectured that the number of Dirichlet eigenvalues up to any given energy cannot exceed the volume term in Weyl's law. In every dimension from two onwards, we prove a strict inequality at all sufficiently high frequencies on each open set of finite positive volume and finite perimeter, including unbounded sets. The deficit is at least a positive dimensional constant times the perimeter times the frequency raised to the dimension minus one. For any open planar set of finite positive area and finite perimeter, a sufficiently large stretch in any direction gives strict inequality at every positive frequency. One stretch threshold works for all directions on the given set. For bounded open sets whose parallel sections are almost all convex or empty, we obtain a uniform high-frequency bound under a common enclosure and a positive lower bound on volume, even at infinite perimeter. In three dimensions a sufficiently large stretch normal to these sections works at every positive frequency, with the required stretch depending on the set. For convex bodies in dimensions three and higher, the high-frequency estimate requires only that frequency times inradius exceed a dimensional constant. In three dimensions one eigenvalue index threshold works for all convex bodies. We compare phases across changes of section and estimate the deficit using the volumes that change under translations along and across a chosen axis.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_polya_lipschitz_high_frequency/tree/main/lean

The comparison covers all main results through twelve statements on eleven theorem labels. Lean 4 and nanoda checked the proofs. Comparator checked the statements. B1.1 is proved directly. The other eleven statements use named outside inputs listed in [lean/README.md](lean/README.md) and [lean/CLAIM_MAP.tsv](lean/CLAIM_MAP.tsv), including the open-set variation identity from Barchiesi, Cagnetti and Fusco (Prop. 2.3, also argued in §B8). There are no custom Lean axioms. The [guide](lean/WHAT_TO_READ.md) explains the smooth variational spectrum, convex area and transverse variation identifications and the limits of the comparison.

Theorem numbers as in version 2 of the paper.

## Contents

- `paper/polya_lipschitz_high_frequency_v2.pdf`: the paper (v2, 85 pages).
- `paper/polya_lipschitz_high_frequency_v2.tex`: its LaTeX source.
- [Lean source and verification instructions](lean/README.md)
- `LICENSE`: copyright and rights notice.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now. All rights reserved. See [LICENSE](LICENSE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_polya_lipschitz_high_frequency/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_polya_lipschitz_high_frequency/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-26 11:45:24 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981689** (`2026-12-26 13:32:07 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_polya_lipschitz_high_frequency/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_polya_lipschitz_high_frequency/blob/main/timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-26 21:30:25 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981746** (`2026-12-26 22:34:42 UTC`)
- **`lean_v2`** — [`timestamps/lean_v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_polya_lipschitz_high_frequency/blob/main/timestamps/lean_v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/lean_v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_polya_lipschitz_high_frequency/blob/main/timestamps/lean_v2/SHA256SUMS.txt) (794 files: lean/) | RFC 3161 (DigiCert): `2027-01-02 01:51:23 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982698** (`2027-01-02 02:06:20 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
