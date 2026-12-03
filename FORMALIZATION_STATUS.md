# PC-000631 Lean formalization status

## Scope of this first formal module

`formalization/PC631/Reflection.lean` formalizes exact finite-dimensional
rank-one reflection identities used in the proposed covariance reduction:

- the reflection functional changes sign;
- the reflection is an involution;
- a general bilinear form has an exact reflected expansion;
- the symmetric-bilinear specialization.

The project is pinned to Lean 4.35.0 and Mathlib v4.35.0. A GitHub Actions
workflow is included to compile it remotely and audit its axiom dependencies
against `propext`, `Classical.choice`, and `Quot.sound`.

## What is not formalized

This is not a formal proof of the PC-000631 disproof. In particular, it does
not yet formalize:

1. the finite-dimensional Gaussian-mixture construction and stationary
   covariance equations;
2. the reciprocal network / Gramian identities;
3. the fractional Sobolev form and its discrete-to-continuum convergence;
4. the vanishing conditional-mean covariance estimate;
5. the Poisson-corrector limit and the fourth-order weak equation;
6. the heat-kernel continuity and Baire-category contradiction.

No theorem in this project is claimed to prove or disprove the official
`hcme_stationary_energy_covariance` statement. The official checker expects an
affirmative proof of that theorem, while the current paper draft attempts to
disprove it. A disproof must be formalized as a separate theorem and cannot be
submitted as the official positive `Solution.lean`.

## Verification

The local execution environment does not contain Lean or Lake and has no
network access. The included GitHub Actions workflow is intended to perform
an actual Lean 4.35.0 / Mathlib build and axiom audit. Until that workflow
finishes successfully, this source is an uncompiled Lean draft.
