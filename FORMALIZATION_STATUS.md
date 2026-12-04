# PC-000631 formalization: stage 2

The initial GitHub Actions run installed Lean 4.35.0 but failed before type
checking, because there was no Lake manifest (run 47203969444).
This revision provides a standalone Lake lockfile derived from the public
Mathlib manifest at the precise Mathlib commit used by the official task:
56a005855ea17e0b0958f73ec801ae140b0a1679. It does not redistribute the gated task.

Modules:
- Reflection: rank-one reflection and coordinate exchange.
- FiniteAlgebra: exact ring identities in manuscript equations (2), (3),
  and (12), including centered jump and deterministic square drift.
- SpectralObstruction: the algebraic implication of (27), conditional on
  positive eigenvalues, the weak equation, and non-scalar source coefficients.
- Audit.lean: print axioms for all 14 staged theorems.

These are proof components only. The following are NOT formalized:
stationary process existence and Gaussian mixture, generator moment
identities, actual Gramian marginal derivation, transfer asymptotics,
fractional Sobolev form convergence, covariance decay, Poisson corrector
limits, trace equipartition, source-measure identification, and the Baire
argument identifying the pointwise limit. Neither the official positive
theorem nor its negation has been proven in Lean. The latest revision needs
a successful build and an axiom audit before any individual theorem is
described as machine verified.

## Stage 3: centered moments

Run 47280138984 failed before elaboration because the manifest package
name was not a valid Lean Name. Commit 1780ac210933420c19ece838a7067e5174b95446
fixes the name; run 47283053849 was still in progress when this module was
prepared.

CenteredMoments.lean adds 13 theorem drafts for the finite
weighted averaging model: exact cancellation of cross terms by zero mean,
quadratic source under an affine jump, conjugation of the second map,
continuous drift, the synchronous jump decomposition, and the finite source
total identity. These results do not establish that the actual stationary
distribution is finitely supported. Their transfer to integrals over the
stationary covariance process, construction and stationarity of that
process, the Gramian marginal formulas, and all continuum limits are
still open formalization obligations. No complete disproof or successful
build is claimed by this commit.

## Actual build result

Run 47283053849 reached Lean elaboration. Reflection and FiniteAlgebra
compiled successfully (12 theorems); the full build and axiom audit did
not pass because the diagonal case in SpectralObstruction failed at
linarith after an incompletely simplified conditional. This revision
explicitly simplifies the diagonal condition and rewrites the scalar
identity before linear arithmetic. The fix and CenteredMoments module
require a new successful CI run. No complete proof of the HCME disproof
is claimed.
