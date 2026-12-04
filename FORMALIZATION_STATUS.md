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
