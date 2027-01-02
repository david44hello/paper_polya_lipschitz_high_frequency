<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

All main results are proved given the cited inputs listed below. Of twelve compared statements, one is proved without additional mathematical inputs and eleven are conditional. No custom Lean axioms are used.

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | The proofs check in Lean’s kernel. | Passed |
| nanoda | An independent kernel checked the exported proofs. | Passed |
| Comparator | The proved theorems match the Lean statements selected for comparison. | Passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_polya_lipschitz_high_frequency/
<!-- LIVE-LINKS-END -->

Theorem numbers as in version 2 of the paper.

# Every Drum of Finite Perimeter Obeys Pólya's (1954) Conjecture at High Enough Pitch, and Planar Ones at Every Pitch Once Stretched Enough

Dave Goel

The paper’s link is on the [front page of this repository](https://github.com/david44hello/paper_polya_lipschitz_high_frequency).

The four parts of the Main theorem use the smooth variational spectrum, convex area as perimeter and the transverse variation formula, as explained in the guide. The selection omits further results, including the general higher-dimensional equivalence in 11.2, the exact limiting profiles in A5.1 and B8.2, the full two-sided Hölder example in A7.1, the general local-direction estimates in B7.1–B7.2 and the continuous shear result in B9. The bounded-frequency inequalities used for stretching suffice for the selected conclusions.

## What the proofs cover

A drum is an open subset of Euclidean space of finite positive volume V. It can be unbounded or disconnected. A convex body here is a bounded, nonempty open convex set. Write r for its inradius, S for normalized boundary area and P for distributional perimeter. Let W(d) be the unit ball volume divided by (2π)^d. At frequency k > 0 the deficit D is W(d) V k^d minus the number of Dirichlet eigenvalues **at most** k², counting multiplicity. Strictness means D > 0.

Fix a unit axis. A(h) and B(h) are the suprema of the volumes of the symmetric differences with translates by at most h along the axis and perpendicular to it, respectively. Q is the transverse variation, or equivalently the integrated perimeter of the sections. An axial stretch of factor L multiplies the coordinate along the axis by L. A and Q in a stretch estimate refer to the original drum. A stack is a bounded nonempty open set whose sections perpendicular to a fixed unit axis are convex or empty at almost every height. In the normalized case its heights lie in (0,1) and its transverse coordinates in a ball of fixed radius.

The [claim map](CLAIM_MAP.tsv) gives the complete list of inputs by declaration. The [statements](RegistryChallenge.lean) and [proofs](DrumProof/Paper/Statements.lean) use the namespace `DrumProof.Paper`. Start with B1.1 for the directional estimate, A4.1 for the perimeter bound and B8.4 for planar images.

| Theorem and Lean name | Conclusion | Additional inputs |
| --- | --- | --- |
| 1.1 · `eccentric` | For a bounded open nonempty convex set in dimension d ≥ 3 and a maximum-volume inscribed ellipsoid in its closure, D ≥ c V k^d/(1 + kr) in three regimes. Either d = 3 and diameter/r is large, or the second longest semiaxis divided by the shortest is large, or both diameter/r and kr are large. The constants and the common cutoff depend only on d. | John’s outer inclusion, convex geometry, the half-order and higher-order inequalities, collapse and the planar count. |
| 8.1 · `surface_asymptotic` | For d ≥ 3 and each ε > 0, D ≥ (W(d−1)/4 − ε) S k^(d−1) on convex bodies when both diameter/r and kr exceed a common threshold depending on d and ε. | Convex geometry and the half-order bound. |
| 9.1 · `surface_uniform` | On convex bodies in d ≥ 3, D ≥ c S k^(d−1) once kr reaches a dimensional threshold. The positive coefficient depends only on d. | Convex geometry and the half-order bound. |
| 10.1 · `lipschitz` | For each bounded nonempty open set with one-sided Lipschitz boundary in d ≥ 2, D ≥ c S k^(d−1) above a set-dependent threshold, with c > 0 dimensional. | Transverse slicing and the Lipschitz area formula. |
| 11.1 · `high_rank` | For convex bodies in d = 3, D ≥ c V k³/(1 + kr) when V k³ is large. For all j above a common rank, eigenvalue j exceeds (j/(W(3)V))^(2/3). The additional consequence of 1.1 gives strictness for large diameter/r at every positive frequency. All cutoffs and c > 0 are absolute. | John’s outer inclusion and existence, convex geometry, both Riesz bounds, collapse and the planar count. |
| A4.1 · `finite_perimeter` | For every drum of finite perimeter in d ≥ 2, D ≥ c P k^(d−1) and D > 0 at sufficiently high frequency. The threshold can depend on the drum and c > 0 only on d. | Transverse slicing. |
| A9.1 · `stack_bounds` | Each normalized stack in d ≥ 2 satisfies the estimate of A10.1 with its own c and K. A10.1 makes these uniform given the radius and volume floor. As a consequence of A9.1 and A10.1, for stacks in a common ball with a positive volume floor, D ≥ c k^(d−1) above a uniform threshold at original scale. In d = 3 sufficiently large axial stretches give strictness at every positive frequency, with a separate stretch threshold for each stack and axis. | Sectional surface monotonicity and parallel coarea, and the planar count. |
| A10.1 · `uniform_stacks` | For normalized stacks in d ≥ 2, the deficit after an axial stretch L ≥ 1 is at least c L k^(d−1) (1 + k A(1/(kL))) at k ≥ K. The positive c and K are uniform given d, the enclosing radius and a positive volume floor. | Sectional surface monotonicity and parallel coarea. |
| B1.1 · `directional` | In d ≥ 2, for every finite-volume open set, every unit axis and every k > 0, D ≥ k^d (c A(1/k) − C B(1/k)). Both constants are positive and dimensional. The right side can be negative. | None. |
| B8.1 · `fixed_stretch` | For a drum in d ≥ 2 and a fixed unit axis of finite transverse variation Q, the deficit after stretching is at least c L k^(d−1) (Q + k A(1/(kL))) at k ≥ K, for every L > 0. The constant c > 0 depends only on d. K can depend on the drum and axis. | Transverse slicing. |
| B8.4 · `uniform_stretch` | In d ≥ 2, for each finite-perimeter drum, the estimate in B8.1 holds with one threshold K for all axes and all L > 0. | Transverse slicing and the full perimeter facts. |
| B8.4 · `planar_stretch` | In d = 2, for each finite-perimeter drum, every invertible linear image has positive deficit at every positive frequency once the largest to smallest singular value ratio reaches a threshold depending only on the drum. | Transverse slicing and the full perimeter facts in dimension two. |

## What is assumed

The external results below are explicit theorem hypotheses. They are not proved in this repository. The claim map names the hypotheses of each conditional statement, and the guide identifies their sources.

- Convex geometry in 1.1, 8.1, 9.1 and 11.1 consists of distance coarea, surface monotonicity in dimensions d and d−1, both parallel layer formulas in dimension d−1, boundary coarea and Cauchy’s projection formula. The inball inequality follows in [InballLayers.lean](DrumProof/InballLayers.lean). In 1.1 a maximizing ellipsoid is given. In 11.1 its existence is an input.
- The half-order estimate is an upper estimate on a convex section at energy one for large inradius. The higher-order hypothesis is strictness at orders q/2 for integers q ≥ 2 on convex bodies. The collapse hypothesis gives a limiting ratio and a bound on the second longest scaled semiaxis along a subsequence in the one-long-direction case. The planar count is the strict bound for bounded nonempty simply connected planar open sets.
- Transverse slicing includes a valid positive dimensional constant for the ball estimate, the sectional translation bound, half-space tangents and an open-set variation identity. The paper also argues this identity under full finite perimeter. B8.1 uses only finite transverse variation. The full perimeter facts add the polar representation, tangent plane estimates and variation on lines. The Lipschitz area formula identifies perimeter with boundary area and gives finiteness.

The [reading guide](WHAT_TO_READ.md) gives sources, proof routes and the relation between the definitions and the paper. It credits the [earlier formalization of Riesz means](https://github.com/david44hello/paper_riesz_means_below_order_one/tree/e37cdfccf75b50a17b35a961a9b2f0bb15f901fa/lean) used for the variational spectrum, exhaustion and variation estimates.

## How to verify

Install [Elan](https://github.com/leanprover/elan), Git, Bash, Python 3 and GNU Coreutils. In this directory run

```sh
bash scripts/check.sh
```

The pinned toolchain is Lean 4.37.1. The first build needs access to the dependencies and Mathlib cache. The script checks hashes, scans the proof sources, builds both modules and examines the twelve axiom reports. It ends with `PASS Build, source scan and 12 axiom reports.` The reference file intentionally has twelve open proof bodies. The solution imports none of them.

For the separate statement comparison run

```sh
lake --no-cache comparator
```

Comparator checks the solution against the Lean reference statements. Comparing those statements with the paper requires reading the definitions and assumptions.

Copyright © Dave Goel 2026–now. All rights reserved. See [LICENSE](../LICENSE).
