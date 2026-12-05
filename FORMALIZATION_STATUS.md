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

## Stage 4: actual Bochner integration

Verified baseline: commit 0c338e13e4aa22b5eab97e4382ffdb8bdc095e7d,
CI run 47283458557, Lean 4.35.0. lake build passed, all 27 printed
theorems use only allowed axioms, and axiom-audit checked 57 declarations.
IntegratedMoments.lean adds 12 theorem drafts over arbitrary
probability measures on compact second-countable Borel spaces, not
finite-support laws. It attempts to derive the integrated fourth moment
equation from a stated integrated-generator stationarity identity.
The new module is not yet verified. The existence of the HCME invariant
law, its identification with the compact covariance space and the
stationarity identity itself, as well as the entire continuum limit,
remain to be proved. No official or complete disproof is claimed.

PhysicalCentering.lean adds 4 theorem drafts deriving the
zero mean, affine exchange offset, centered drift, and first moment
balance from the original observable W. The integrated generator
stationarity hypotheses remain explicit. These drafts and the refined
finite-sum step in IntegratedMoments require fresh compilation.

## Stage 5: invariance and uniform generator convergence

Run 47284187932 reported two unresolved associativity simplifications and
a finite sum rewriting mismatch. The constant left factors in the
centered shift and drift have been regrouped, retaining all terms.
InvariantGenerator.lean adds 5 theorem drafts: expectation is a
sup-norm bounded linear map, stationarity passes to uniform limits of
difference quotients, and the first and fourth moment equations follow
from invariant approximations. The uniform short-time expansion of the
actual covariance PDMP and existence/identification of its invariant law
are still required, as is the relation to the official phase-space
stationarity predicate. These drafts require fresh CI verification.

## Stage 6: Gramian marginal derivation

GramianMarginal.lean adds 8 theorem drafts deriving the finite source
marginal in Eq. (12) from Lyapunov identities, the partition of unity,
reciprocity and mean representation, instead of assuming the row and
column formulas. A cyclic linear trace abstracts matrix trace. The
physical construction of the Gramians and proofs of these starting
identities, and the continuum source measure convergence, remain open.
The new module is not claimed verified before the CI result.

## Stage 7: deriving Gramian reciprocity and completeness

Verified baseline: run 47284720653, commit 7bf0ddaceb84973bacc7ce9dc6e1ec6f31ad7e94.
The build passed, all 48 printed theorems were within the allowed axioms,
and 112 declarations passed the namespace audit. Run 47284952315 was
still running when this stage was prepared.

GramianIdentities.lean adds 9 theorem drafts deriving the Gramian
partition of unity, mean representation, dual pairing and reciprocity
from the finite Lyapunov equations, injectivity and momentum reversal.
The combined source marginal theorem removes three independent premises
of the earlier version. Stability, construction of the actual solutions,
identification with the HCME covariance, and the continuum limit remain
unproved. The new drafts require CI verification.

Run 47284952315 failed at channelResidual_expand: additive normalization
alone did not distribute a nested scalar multiplication. This revision
uses module normalization and explicitly groups factors in the reversal
identity. Both changes require a fresh successful build.

## Stage 8: Lyapunov uniqueness and existence from strict contraction

LyapunovStability.lean adds 3 theorem drafts using the derivative
of the Banach-algebra exponential, constancy under the homogeneous flow,
a strict contraction norm estimate, and finite-dimensional linear
surjectivity. This reduces existence and uniqueness of the finite
Lyapunov equations to the physical strict-contraction estimate; it does
not prove that estimate for the actual chain, positivity of Gramians,
or any thermodynamic limit. The new source still requires compilation.

## Stage 9: strict dissipative contraction

Verified baseline: commit 39f4da10fa63d3e5438e5aaa5d96813b37a4b74c,
CI run 47285293715. lake build and all 65 theorem axiom prints passed;
134 declarations passed the namespace axiom audit. The Gramian marginal
and reciprocity lemmas are machine-checked under their stated hypotheses.
DampedContraction.lean adds 7 theorem drafts proving the two-observation
energy criterion, the compactness step to strict operator contraction,
and the block momentum observability implication. This criterion covers
the deterministic fully damped chain in principle, but its physical
matrix instantiation, the necessary specific damping estimate (or
rescaling of the observation), and boundary-only observability are
still outstanding. No thermodynamic-limit theorem or full disproof
has been established. The new module awaits actual compilation.

## Stage 10: concrete fixed-end chain coordinate geometry

Verified baseline: commit e1475d906925fabdbfee89d3a3d17eb53958ec61,
run 47285466905: all 68 theorem prints and 142 declaration axiom checks
passed. ChainGeometry.lean adds 6 theorem drafts giving injectivity
of the adjacent-difference force on zero-sum stretches and positive
definiteness of the matched endpoint-plus-bond damping form. These are
concrete finite-chain coordinate statements, not a proof of the physical
operator contraction until the Hilbert space, matrix blocks and a
positive coercivity bound are connected to DampedContraction. Both new
modules still await a successful build. No continuum limit is proved.

Runs 47286074699 and 47286233595 failed in DampedContraction.lean
because of unsupported inner-product notation and a function unfolding
mismatch. ChainGeometry.lean compiled in run 47286233595 (six theorems),
but the whole-project axiom audit did not run. This revision uses the
explicit real inner product and exposes the exponential trajectory in
the derivative proof. Further compilation is needed.

## Stage 11: continuum source obstruction

BoundarySource.lean adds 4 theorem drafts for the boundary argument
after Eq. (13): a square-root temperature deficit envelope implies
separation on [4x,5x]; integrating a positive kernel lower bound yields
a multiple of 1/sqrt(x), which excludes every almost-everywhere constant
marginal. The interval [4x,5x] and nonoptimal constants are chosen for
simple quantitative estimates. The actual cosine-series asymptotic,
continuum kernel identification, integrability, microscopic-to-macroscopic
source convergence, weak equation and final official negation remain
unproved. This module and the contraction fix require fresh CI.

The combined source_density_not_ae_constant theorem states the obstruction
using the 5/2 fractional exponent and the explicit temperature envelope,
with no separate nonconstant-marginal premise. Compilation is pending.
The envelope and kernel/integrability hypotheses still require proof for
the actual continuum objects. This is not the full disproof.

Run 47287247842 failed in the two new analytic modules. The present revision addresses the reported derivative order, square-root and real-power simplifications, arithmetic normalization and the almost-everywhere contradiction. Fresh CI is required.

## Stage 12: actual temperature series estimates

OddTemperature.lean adds 18 theorem drafts for summability, the
explicit odd-mode band lower bound, low-frequency quadratic estimate,
p-series tail estimate and a two-sided bound on the normalized actual
cosine deficit. No exact Riemann-sum asymptotic is assumed. The constants
are deliberately loose; a subsequent source estimate must use a larger
separation ratio than [4x,5x], or sharpen the envelope. The identification
of this normalized series with the continuum variational minimizer,
physical covariance limit, and full conjecture negation remain open.
These new theorem drafts require compilation and axiom checks.

## Stage 13: explicit continuum source

Verified baseline: run 47287578786, commit e31f57aecd9fa28f41c32a19e52d27163e9b39e0,
86 printed theorem checks and 180 audited declarations all passed.
ExplicitSource.lean adds 8 theorem drafts: a fixed larger boundary
band, summability and direct lower bound of the fractional image kernel,
and the nonconstancy of the source for the explicit normalized odd
cosine temperature and image kernel, conditional on integrability.
The new modules remain uncompiled pending CI. Identification of the
variational minimizer, source-integrand integrability, microscopic
source convergence, fourth-order covariance limit and full original
negation remain outstanding.

Run 47287943758 reached OddTemperature elaboration and reported three
errors in arithmetic normalization, p-series integrand nonnegativity,
and matching the negative fractional exponent. This revision addresses
all three. The wide-band source connection still needs its own CI.

## Stage 14: removing the independent integrability premise from the positive obstruction

Run 47288243925 compiled OddTemperature.lean (18 theorem drafts) but
failed at two elaboration details in ExplicitSource.lean. The current
revision factors out the pointwise explicit boundary estimate and
uses the fact that a nonzero Bochner integral implies integrability.
Thus explicit_source_not_ae_positive_constant excludes every positive
constant without assuming integrability as an independent premise.
This does not prove integrability everywhere: that is still needed
for the heat-kernel and covariance-limit analysis. The full original
negation remains unproved. This revision needs fresh CI.

## Stage 15: Baire localization of actual floor grids

GridBaire.lean adds 12 theorem drafts for closed common-bound sets,
the Baire property of the irrational-coordinate interior off-diagonal
subspace, local constancy of the actual floor indices, and dense local
uniform boundedness of an arbitrary pointwise convergent covariance
grid. This is the first step of Section 8. Lifting relative open sets
to ambient rectangles, null rational lines, local dominated convergence,
identification of weak covariance measures, and the microscopic limit
remain separate obligations. New drafts need CI.

Run 47289560011 reported only a noncomputable-definition compilation
error for covarianceGrid, due to the real floor function. The fix marks
the definition noncomputable; the theorem statements are unchanged.
Run 47289235077 is the last confirmed full success: 114 theorem prints
and 232 namespace declarations within the standard axiom allowlist.

## Stage 16: local dominated convergence of actual covariance grids

GridDominatedLimit.lean adds 12 theorem drafts: measurability of
floor-indexed real grids, null rational coordinate lines, the ambient
open lift of common-bound relative interiors, the subsequence Baire
argument, local dominated convergence against bounded test weights,
and equality of tested integrals when the microscopic weak limit is
known. The measure is explicitly the product of restricted Lebesgue
measures. Microscopic weak convergence, cell-average sampling and
identification of continuous kernels from tests remain to be proved.
The new module requires CI; no full disproof is claimed.

Verified baseline: run 47290584775, commit 4f68721319d27fd67405150e7e0a5d89ac3120fe,
126 theorem prints and 253 namespace declarations passed. Run 47290951620
failed at two calls to the product almost-everywhere theorem, which lives
in MeasureTheory.Measure. The qualified identifier is now used; this
revision needs CI. No full disproof has been established.

## Stage 17: discrete Poisson correctors and their exact adjoint lift

Verified baseline: run 47291198753, commit dc2ca02737819288a1db53e2d0d049aa67d042f2,
all 138 theorem prints and 272 namespace declarations passed.
NetworkVariation.lean and PoissonLift.lean add 12 theorem drafts:
finite network Green identity, exact variational difference, Poisson
minimality, rank-one matrix sandwich, swap expansion into damped drift
and reinjection, and the scaled adjoint corrector identity (20).
The lift is conditional on the physical Gramian equations, partition,
unit rank-one channels and discrete Poisson equation, not on the desired
macroscopic weak equation. Physical instantiation, positivity of the
Gramians, conductance asymptotics (8)-(9), compactness (11), convergence
(19)-(22) and the fourth-moment limit remain outstanding.
The new modules require actual compilation and standard-axiom audit.

ShortBondEnergy.lean adds 5 theorem drafts for the actual unordered
near-diagonal lattice sum and bath-incident energy, using the upper
conductance bound (8) and sampled Lipschitz difference. The estimates
are explicit: 2 C L² sqrt(M)/sqrt(N) and 2 C L²/N respectively.
The conductance upper bound is still a premise, and the remaining
Gamma-convergence and fourth-order estimates are not proved.
Compilation is pending.

Run 47292021927 reported an unresolved additive rearrangement in
network_green. The revision adds abelian normalization to that exact
identity, and clarifies the square-root cancellation in the short-bond
bound. New compilation is required. The last full verified baseline
remains 138 theorems / 272 declarations in run 47291198753.

Run 47292273364 compiled NetworkVariation (six theorems). ShortBondEnergy
and PoissonLift failed at a sum distribution, dot-product symmetry,
scalar regrouping, and a redundant simp. This revision corrects those
reported issues with explicit sum normalization. The 138-theorem baseline
is still the most recent confirmed full audit.

## Stage 18: exact scalar Dirichlet resolvent

DirichletResolvent.lean adds 12 theorem drafts: homogeneous
left/right modes, constant discrete Wronskian, Dirichlet boundary
conditions, unit jump at the source, forced physical scalar recurrence
with characteristic equation, and the factorization into image paths.
The argument uses integer indices and applies over any field, including
complex frequency. It does not yet prove uniqueness of the physical
matrix resolvent or its representation of the actual Gramians, the
frequency branch estimates, Parseval, the d^(-5/2) conductance bounds,
or the continuum limit. Compilation and axiom audit are pending.

## Stage 19: exact critical matched-friction characteristic root

Verified baseline: run 47294049492, commit a16bb9574dc34edf8b395500abf3ea7536147086;
167 theorem prints and 373 namespace declarations passed all standard
axiom checks. MatchedRoot.lean adds 29 theorem drafts specializing
the existing admissible counterexample parameters K=lambda=gamma=1.
At these parameters r(iw)=1/(1+iw), k=log(1+iw), exactly. The real
attenuation bounds, quartic error, direct Gaussian bounds, repeated
image denominator estimate, and pointwise internal transfer envelope
are derived from elementary identities instead of a general complex
branch expansion. Identification of the bond transfer with the physical
resolvent, Parseval, phase estimates, frequency integration, lower
conductance bound and continuum limit are still open. No full disproof
or new verified theorem is claimed until CI returns.

MatchedBond.lean adds 7 theorem drafts connecting the matched-root
transfer to the actual normalized mixed difference of four scalar
Dirichlet Green entries. This transfers the small-frequency envelope
to the discrete resolvent, rather than an independently defined kernel.
CI remains pending. Matrix-resolvent identification, actual Gramian
frequency representation, integration and lower bounds are still open.

Runs 47294967334 and 47295212462 failed at a single numeral normalization
(2^2=4) in MatchedRoot.lean. This revision fixes that mismatch. MatchedBond
was blocked by the failed import, so it is not yet verified. The last
full success remains run 47294049492 (167 theorems / 373 declarations).

## Stage 20: full-axis rational frequency estimate

MatchedFrequency.lean adds 6 theorem drafts. The exact prefactor
contributes two extra denominator powers, allowing three Bernoulli
blocks to yield the uniform integrable Cauchy majorant
(36/d²)/(1+d*w²/3) for every 1 <= d <= ell, including adjacent bonds.
The actual squared-transfer integral is bounded by
36*pi/(d²*sqrt(d/3)), with integrability separately proved. This removes
the need for a low/high-frequency split in the internal upper bound.
This module requires fresh compilation. Physical Parseval identification,
bath edges, lower bounds, phase interference and macroscopic limits
remain open; the official conjecture is not closed.

Run 47295769902 successfully built MatchedRoot (29 theorems), but
MatchedBond failed in three integer exponent rewrites. This revision
makes the exact exponent equalities explicit instead of rewriting the
base globally. A full-project audit has not yet been completed after
run 47294049492. MatchedFrequency also awaits its own build.

MatchedPhase.lean and MatchedPhysicalIntegral.lean add 9
theorem drafts for the exact phase arctan(w), derivative bounds, cubic
phase error and the integrated bound for the mixed scalar resolvent.
The zero-frequency equality uses totalized division only at the single
point w=0 and does not alter any integral. All new proofs require CI.
The physical Parseval identity, bath edges, lower conductance bound,
oscillatory cross integrals and macroscopic limits remain outstanding.

Run 47296116901 built MatchedRoot and MatchedBond successfully (36
new theorems typechecked in those modules). MatchedFrequency reported
three elaboration errors: a denominator nonnegativity subgoal, a
rational comparison, and a lambda application not reduced before
rewriting. This revision handles those explicitly. The latest full
axiom audit is still the 167-theorem baseline; the new combined build
and phase/physical-integral modules await verification.

Run 47296423136 reduced the new frequency and phase errors to an
additive comparison and two function/inequality elaborations. This
revision fixes these directly; fresh CI is necessary. MatchedRoot and
MatchedBond compiled, but the project-wide audit did not run.

## Stage 21: classical-to-L2 Parseval and angular normalization

AngularParseval.lean adds 7 theorem drafts to identify the
classical integral Fourier transform with Mathlib's L2 transform via
Schwartz tests and the injective tempered-distribution embedding. It
then derives the 1/pi normalization of twice the time energy, and
transfers the integrated scalar resolvent bound to the time response
under the explicit L1/L2 and classical transfer identity hypotheses.
This is not yet the actual matrix Gramian identity: the causal matrix
exponential integrability, scalar resolvent identification and channel
contraction still require proof. New source awaits CI. The original
conjecture remains unclosed.

Run 47297253221 reached the Parseval module. The classical-to-L2
identification proof elaborated without errors; the remaining reported
errors were the L2.inner_def namespace, a complex cast of a real
square, and an absolute value of the inverse angular scale. These are
addressed in this revision. Fresh CI is necessary. The last complete
success remains run 47296875569 (218 theorem prints, 484 declarations).

## Stage 22: causal resolvent integral from one-step contractivity

CausalResolvent.lean adds 12 theorem drafts. It derives a uniform
continuous-time exponential envelope from one-step operator norm
contractivity, establishes integrability and the zero limit, evaluates
both improper derivative integrals, and constructs a two-sided inverse
of i*w-F. The imaginary shift preserves propagation norms, and applying
an arbitrary continuous complex-linear channel measurement yields the
classical angular Fourier transform of its causal time response.
The concrete HCME complex operator realization and its contraction,
channel L2 bound, scalar block elimination and Gramian identification
are still outstanding. The new module requires actual CI; no complete
original negation is claimed.

Run 47297527588 left one complex cast normalization in the L2 norm
lemma. The angular frequency change of variables elaborated without
errors. This revision fixes the remaining cast and makes the unit-time
shift equality explicit before applying contractivity. CI is pending.

DirichletUniqueness.lean adds 8 theorem drafts proving the
homogeneous Dirichlet problem has zero kernel, nonvanishing of the
matched Wronskian for nonzero real frequency, unique forced momentum
solution, and elimination of position in the matched block equations.
These connect the explicit Green expression to any solution of the
physical block equations, rather than merely checking a candidate.
The concrete matrix/operator instantiation and Gramian identification
remain open. New code requires CI and the full original theorem is
not proved.

Run 47298240241 left a final reflexive-looking complex cast equality in
the norm integral. An explicit definitional equality step is now added.
Neither the Parseval nor the subsequent causal-resolvent module has
passed a complete build after the last 218-theorem verified baseline.

Run 47298537279 successfully built AngularParseval (seven new theorems),
but failed in CausalResolvent and one base case of DirichletUniqueness.
This revision uses the real/complex exponential-series radius directly,
avoids incompatible independently supplied real and complex algebra
structures, explicitly normalizes the time-one shift, uses the
indicator integrability equivalence, and cancels the nonzero Wronskian
factor directly. A full fresh build and audit remain necessary.

## Stage 23: time-integrated positive channel Gramians

IntegratedGramian.lean adds 13 theorem drafts. The actual two-sided
flow integral solves its Lyapunov equation under one-step contraction.
On a complex Hilbert space the rank-one channel sandwich gives the
squared scalar response. The causal response's L2 integrability follows
from the explicit decay bound, not an extra premise. Combined with the
angular Parseval lemma, this yields the internal Gramian coefficient
upper bound conditional on the concrete generator's strict contraction
and its channel resolvent identification. These two physical premises,
boundary bonds, lower bounds, and all macroscopic limits remain open.
No claim of compilation or complete disproof is made pending CI.

## Stage 24: complex matched-friction block dynamics

Runs 49 and 50 narrowed the IntegratedGramian errors to the final
arithmetic equalities; commit 9dda8e0 uses explicit associativity and
multiplication/division identities. A fresh build is required.
ComplexMatchedBlock.lean adds ten theorem drafts, extending the real
strict contraction argument to complex Hilbert spaces and constructing
the deterministic block generator with C, -C† and -C†C. It derives the
energy identity and two-observation injectivity for a bijective C,
then concludes strict one-step operator norm contraction. The concrete
finite-chain incidence realization, resolvent identification, remaining
conductance estimates and macroscopic limits are still open. No new
verified result is claimed until CI and axiom audit succeed.

Verified baseline: run 47313546870, commit 9dda8e0, completed the
full build with 258 theorem prints and 610 audited declarations, all
within the standard axiom allowlist. Run 52 found two missing explicit
derivative evaluation points in ComplexMatchedBlock; commit 954fe7e
supplies them. Stage 24 still requires a successful fresh audit.

## Stage 25: concrete finite-chain energy space

ConcreteChain.lean adds ten theorem drafts. It constructs the zero-sum
stretch subspace, proves the concrete gradient injective and surjective
by a centered discrete primitive, takes its Hilbert adjoint as the
incidence operator, and instantiates the matched-block contraction
criterion. These proofs require fresh CI. Identification of C†C with
the tridiagonal Dirichlet Laplacian, the channel frequency identity,
the boundary-only generator stability and all continuum limits remain
open. The full conjecture is not yet formally disproved.

Verified baseline: run 47314652022, commit 954fe7e, succeeded with
268 theorem prints and 644 audited declarations in the allowlist.
Run 54 exposed missing stretch-space completeness and adjoint type
inference; commit 905f3d3 explicitly supplies both and increases the
elaboration heartbeat budget. These fixes await a new build.

## Stage 26: concrete Dirichlet Laplacian

ConcreteLaplacian.lean adds seven theorem drafts. Zero-padded momentum
on sites 1..n yields an explicit telescoping incidence vector in the
zero-sum stretch space. Discrete summation by parts identifies this
vector with the Hilbert adjoint of the gradient, and taking another
gradient identifies C†C with the actual scalar Dirichlet Laplacian.
Fresh CI and axiom audit are required. The physical resolvent transfer,
boundary-only stability, remaining conductance bounds and continuum
limits are not yet proved in Lean. No full original negation is claimed.

Runs 55 and 56 failed in the same upstream ConcreteChain elaboration;
ConcreteLaplacian was blocked and has not yet been compiled. The
revision isolates adjoint bijectivity in an abstract finite-dimensional
Hilbert-space lemma, uses explicit types in adjoint involutivity, and
prevents expansion of the coordinate carrier during subsequent proofs.
This is a proof refactoring, not a new physical assumption. The last
successful baseline remains run 53 (268 theorem prints / 644 audited
declarations). Fresh CI is required.

## Stage 27: exact causal block momentum equation

MatchedBlockResponse.lean adds three theorem drafts independent of
ConcreteChain. It applies the two-sided causal inverse to the pure
momentum source, derives its physical stretch/momentum equations,
eliminates the stretch without division by frequency, and establishes
zero momentum at zero frequency from injectivity of C. This removes
an independent block-equation premise once CI succeeds. Concrete
Laplacian identification and transfer to the normalized bond vectors
remain separate. The full conjecture is not formally disproved.

Run 59 successfully compiled ConcreteChain and MatchedBlockResponse;
ConcreteLaplacian alone failed on endpoint simplification and Fin
index equality. Commit 2ca3f01 repairs those two goals. The full
namespace axiom audit has not yet run successfully for these modules.

## Stage 28: physical site-to-site momentum transfer

ConcreteMomentumResponse.lean adds three theorem drafts, deriving the
scalar recurrence from the actual causal block inverse, invoking
Dirichlet uniqueness, and identifying the physical site channel
functional with the explicit Green function at all frequencies,
including zero. It assumes no independent transfer identity. The
normalized bond-channel identification and conductance bounds remain
next. Fresh build and audit are required; the original conjecture
is still not formally disproved.

Verified baseline: run 47327944535 (commit 2ca3f01) completed
all imports and axiom checks, with 289 theorem prints and 734
namespace declarations inside the standard allowlist. Run 61 failed
only in the site response recurrence's PiLp.single_apply and if_congr
applications; commit 33d83d0 corrects both.

## Stage 29: physical internal bond conductance upper bound

ConcreteBondConductance.lean adds four theorem drafts, obtaining the
normalized four-entry transfer identity and applying the integrated
Gramian estimate to the actual physical generator. With internal
channel weights 2 it derives a uniform bound 144/(d^2 sqrt(d/3)),
where d is the bond separation. This is a draft until CI succeeds.
It covers only distinct internal/internal pairs and the upper bound,
not bath edges, the lower estimate, the continuum network convergence,
or the covariance limit. The full conjecture is not yet formally
resolved.

Run 62 succeeded with 292 theorem prints and 747 audited declarations.
Run 63 failed only in normalization of the complex scalar in the
internal bond transfer; commit aeba384 repairs those goals.

## Stage 30: all-channel upper estimate, including reservoir edges

ConcreteBoundaryConductance.lean adds 13 theorem drafts.
Zero-padded momentum sites extend the exact Green formula to the
endpoints. Every bath or internal channel is represented by the same
normalized adjacent difference with uniform weight two. The rescaling
identity checks that the bath weight one is exactly recovered, so the
upper estimate applies to actual weighted physical channels. Fresh CI
is required. Lower bounds, continuum conductance convergence and
stochastic covariance limits remain outstanding.

Run 66 compiled ConcreteBondConductance successfully, but failed in
bath endpoint rewriting and the conjugate norm. Commit 71a2583
corrects these errors; fresh full audit still required.

## Stage 31: quantitative reflection-phase lower estimate

MatchedLowerPhase.lean adds 7 theorem drafts. A phase near
cosine -1 has good cosine at both double and quadruple angles.
Consequently two reflection factors cannot obstruct all three scales.
This gives a uniform pointwise lower estimate at good phases, with
an explicit positive constant. Integration over a phase interval
using three tan changes of variables remains to be completed.
No full conductance lower bound or original negation is claimed.

## Stage 32: integrated uniform lower bound

MatchedLowerIntegral.lean adds 4 theorem drafts. It integrates
the three-scale phase estimate on [arctan(1/sqrt(d))/8,
arctan(1/sqrt(d))/4], using the tangent Jacobian bound and the
verified integrability of the transfer. The proposed explicit
positive lower constant is exp(-1)/(3*163840*16^5). The full uniform
lower estimate is still a draft until fresh CI and axiom audit.
It must subsequently be connected to the physical Gramian and
continuum limit; the original conjecture is not yet formally solved.

Verified baseline: run 67, commit 71a2583, passed full build and
axiom audit (309 theorem prints / 815 namespace declarations).
The verified physical upper bound includes both reservoirs.

## Stage 33: exact conductance frequency integral and lower bound

ConcreteConductanceFrequency.lean and ConcreteConductanceLower.lean
add 9 theorem drafts. The exact physical conductance is
4/pi times the squared image-transfer integral. The Green symmetry
implies reciprocal conductance, and Parseval gives nonnegativity.
Applying the new scalar lower estimate gives a positive uniform
lower constant and positivity of every distinct pair of valid
channels. These additions require fresh CI. The continuum image
limit, variational convergence, stochastic moment estimates and
original unconditional negation remain unproved in Lean.

## Stage 34: exact finite image-path truncation

MatchedPaths.lean adds 7 theorem drafts, expanding the four
reflection paths and deriving their exact geometric remainder. The
remainder has a quantitative Gaussian attenuation factor multiplying
the previously verified Cauchy envelope. This is an input for the
conductance continuum limit, not the limit itself. Fresh CI required.

## Stage 35: scaled-frequency quantitative envelopes

MatchedScale.lean adds 6 theorem drafts: an exact scaled
prefactor, an integrable scaled Cauchy envelope for d/N bounded away
from zero, and explicit real attenuation and phase errors for path
length O(N). These are inputs to dominated convergence and the
oscillatory cross-term limit; neither limit is asserted yet.
Fresh CI is required. Run 71 compiled MatchedLowerPhase; the sole
MatchedLowerIntegral error was a definitionally equal composed
function, corrected in a7d18ba. The last full audited baseline remains
run 67 (309 theorem prints and 815 audited declarations).

Run 73 compiled ConcreteConductanceFrequency, including reciprocity
and the exact integral, but the full build remained blocked elsewhere.
Commit 8d4a76e corrects the nested-power rewrite in MatchedPaths.

## Stage 36: exact rescaled physical conductance integral

ScaledConductanceIntegral.lean adds four theorem drafts for the
Lebesgue frequency change of variable, integrability of the scaled
squared transfer and its Cauchy majorant, and the exact identity for
N^2*sqrt(N) times the physical conductance. These still require CI.
The oscillatory cross terms and their continuum limit are not proved.

Run 78 compiled MatchedLowerPhase, MatchedLowerIntegral,
ConcreteConductanceFrequency, ConcreteConductanceLower and MatchedPaths.
Thus the scalar and physical two-sided conductance proofs have compiled;
the aggregate audit was still blocked by the newer MatchedScale module.
Commit 3d200e4 fixes the remaining fourth/cubic power rewrites.

## Stage 37: varying-amplitude oscillatory integrals

OscillatoryIntegral.lean adds 6 theorem drafts, deriving the
angular-frequency Riemann--Lebesgue limit and its robustness under
L1/dominated amplitude perturbations. This is the analytic mechanism
for eliminating cross terms of distinct reflected path lengths.
The concrete amplitude convergence and continuum kernel have not yet
been formalized. Fresh CI is required.

Verified baseline: run 79, commit 3d200e4, passed full build and axiom audit (346 theorem prints / 897 namespace declarations). Both physical conductance bounds, reciprocity, path truncation, scaling and the integrable majorant are verified. Run 80 found a constant-inference error in OscillatoryIntegral, corrected in b775aaf; fresh CI is required.

## Stage 38: exact fourth Gaussian moment

GaussianMoment.lean adds four theorem drafts computing the exact single-path continuum coefficient using the Gamma integral and Lebesgue scaling. The actual continuum image limit and unconditional conjecture negation remain unproved. Fresh CI required.

Run 81 passed full CI (352 theorem prints / 904 audited declarations).
Run 83 reported Gaussian symmetry simplification and cancellation issues;
commit 08abc8f attempts targeted repairs without changing statements.

## Stage 39: actual compensated path amplitude limit

MatchedPathLimit.lean adds 9 theorem drafts: the scaled
prefactor limit, an absolute cubic phase bound on the full real axis,
and convergence of the compensated image root to its Gaussian
amplitude whenever the path length divided by N converges and is
bounded. Exact linear-phase factorization and the norm identity are
included. Fresh CI required; no full continuum kernel asserted.

## Stage 40: integrated individual image-path contribution

MatchedPathDiagonal.lean adds 6 theorem drafts. It bounds each
individual squared path by a transfer with zero auxiliary lengths,
uses the verified Cauchy envelope for dominated convergence, and
computes the exact single-path coefficient. Actual cross-term and
infinite image-sum convergence are still required. Fresh CI required.

Verified baseline: run 84 (356 theorem prints / 908 audited declarations),
including the exact fourth Gaussian moment and coefficient.
Run 85 found two limit/coercion normalization issues in the new
MatchedPathLimit module; commit 45cc429 repairs them.

## Stage 41: actual distinct image-path cross terms

MatchedPathCross.lean adds 9 theorem drafts, extending the
oscillatory lemma to eventual dominated bounds and identifying the
actual complex cross amplitude. Positive distinct limiting lengths
imply a diverging relative frequency. The proposed integrated cross
limit is zero. Fresh CI required. Finite/infinite path assembly and
identification with the macroscopic conductance remain outstanding.

## Stage 42: uniform integrated image tail

MatchedTailUniform.lean adds 7 theorem drafts. The exact
geometric remainder yields a global rational bound using Bernoulli's
inequality, without restricting to low frequency. The proposed uniform
integral truncation error is (108/delta^2)*pi/sqrt(delta*K). This is
the needed quantitative control for sending K to infinity after
finite-image convergence. Fresh CI required.

Run 87 compiled MatchedPathLimit but hit natural-index inference in
MatchedPathDiagonal. Commit d1a3ccf annotates the index; 3fdaf4e does
the same for eventual bounds in MatchedPathCross.

## Stage 43: assembly of a finite image sum

MatchedFinitePathLimit.lean adds 6 theorem drafts. It expands
the finite squared transfer exactly into all complex cross terms,
commutes the finite sum with integration and the limit, and uses the
actual diagonal and cross limits. The result still requires CI and
must be instantiated with the physical reflected lengths. The
infinite image limit and remaining stochastic argument are not yet
formalized.

## Stage 44: physical image lengths and their distinctness

PhysicalImageLengths.lean adds 7 theorem drafts for the actual
four image lengths per period, positivity, pairwise distinctness away
from x+y=1, ratio convergence and the finite path-sum reindexing.
Run 91 compiled both MatchedPathLimit and MatchedPathDiagonal, but
failed on cross and tail modules; commit 8aef957 attempts repairs.
Fresh CI required. The complete physical continuum theorem is not
claimed yet.

Run 93 compiled the compensated path limit, diagonal integral limit,
and uniform image tail. Its only cross-module error was the direction
of the negation limit lemma; commit 9eb4eb5 corrects it.

## Stage 45: scalar continuum image-kernel limit

MatchedContinuum.lean adds 4 theorem drafts combining the
finite physical image limits with the explicit uniform truncation
error and summability of the positive image coefficients. The scalar
continuum limit is stated for sequences with actual physical ratios.
Fresh CI is required. The floor-grid and physical Gramian instantiation,
form convergence, and stochastic covariance proof still remain.

Run 95 compiled the actual distinct-path interference limit. The
remaining failures involved real/complex coercions in finite sum
assembly and finite range reindexing; commits f1c2b7a and 63e68ee
attempt repairs.

## Stage 46: physical floor-grid continuum limit

ConcreteConductanceContinuum.lean adds 9 theorem drafts,
proving the floor-grid ratios, eventual order, and instantiating the
scalar image limit with the exact physical Gramian conductance.
The statement covers 0<x<y<1, x+y!=1 at the selected parameters.
Fresh CI required. The kernel/form identity, network minimizer
convergence, and stochastic covariance argument remain outstanding.

## Stage 47: connect the image limit to the explicit source kernel

MatchedKernelIdentity.lean adds 9 theorem drafts identifying
the four positive image paths per period with the two-sided integer
image series in ExplicitSource. It also applies the already formalized
boundary singularity obstruction to the identified kernel. This is
a key bridge from the scalar conductance limit to the nonconstant
source marginal. Fresh CI required; it does not yet prove variational
convergence or the microscopic covariance weak limit.

## Stage 48: actual conductance control of variational short bonds

ConcreteEnergyBounds.lean adds 5 theorem drafts deriving
the d^(-5/2) majorant from the exact physical upper bound and
instantiating the discrete short-bond energy estimate. Both left and
right reservoir strips are shown to cost O(1/N) for sampled Lipschitz
profiles. This closes the elementary near-diagonal and bath estimates
from Section 2.2, conditional only on the already proved physical
conductance upper bound. Fresh CI required.

The short-bond estimate has also been sharpened to a uniform O(sqrt(delta)) bound whenever M≤delta*N, making the near-diagonal limit passage quantitative. Fresh CI required.

The short-bond O(sqrt(delta)) estimate has now also been instantiated directly for samples of any continuum Lipschitz profile, completing the regularity-to-discrete-energy step. Fresh CI required.

## Stage 49: concrete separated-grid energy limit

ConcreteGridEnergy.lean adds 7 theorem drafts for the
actual rescaled floor-grid conductance: nonnegativity, symmetry,
pointwise convergence off the diagonal and reflection line, an explicit
uniform bound on separated pairs, and the sampled continuous-profile
energy-density limit. Fresh CI required. Dominated integration and the
form-domain compactness and recovery arguments remain outstanding.

## Stage 50: integration of the separated-grid energy limit

ConcreteGridIntegral.lean adds 5 theorem drafts: nullity of
the exceptional reflection line, measurability of the exact energy grid,
its uniform bound on separated rectangles, and a dominated convergence
theorem for sampled continuous profiles. Fresh CI required. The equality
between cell integrals and network sums, global recovery, interpolation
compactness and microscopic covariance limit remain outstanding.

## Stage 51: vanishing total reservoir-strip energy

ConcreteReservoirEnergy.lean adds 5 theorem drafts for the
actual reservoir strips and their convergence to zero along samples of
a fixed Lipschitz profile. Their sum includes the bath-to-bath bond twice,
so it bounds the union of bath-incident edges. Fresh CI required.

## Stage 52: physical discrete fractional coercivity

ConcreteCoercivity.lean adds 5 theorem drafts for the
full rescaled energy, its lower bound by the discrete fractional
seminorm, and the uniform upper bound for sampled Lipschitz profiles.
This supplies the conductance-comparison part of (11), not yet its
interpolation compactness part. Fresh CI required.

Verified baseline: run 132 passed lake build and the namespace axiom
audit (1108 declarations, 455 printed theorem dependencies).

## Stage 53: discrete block-average control

DiscreteBlockMean.lean adds 5 theorem drafts establishing the
ordered block cross-square estimate by an injection into the exact
physical fractional energy and Cauchy--Schwarz for block means.
This is a direct discrete alternative to the Sobolev interpolation
route for compactness; the recursive oscillation estimate and
compactness itself are not yet proved. Fresh CI required.

## Stage 54: recursive discrete Morrey inequality

DiscreteMorrey.lean adds 9 theorem drafts for balanced interval
means, geometric quarter-power contraction, and strong induction down
to singleton blocks. The resulting grid oscillation estimate is
|f(a)-f(b)| <= 120 sqrt(E) sqrt(sqrt(b-a+1)), where E is the unscaled
fractional grid energy. Fresh CI required. The rescaling, continuous
interpolant equicontinuity and compactness are subsequent obligations.

## Stage 55: physical grid quarter-power modulus

ConcreteMorrey.lean adds 9 theorem drafts rescaling the
block-average inequality and applying the physical conductance lower
bound. The target modulus is 240*sqrt(C/c)*|x-y|^(1/4) when the full
rescaled energy is bounded by C and c is the positive physical lower
conductance constant. Fresh CI required. A continuous extension and
uniform subsequential compactness are still required.

## Stage 56: continuous extension with exact grid node values

GridHolderExtension.lean adds 12 theorem drafts for the finite
minimum of quarter-power distance cones. It is intended to preserve
the uniform discrete modulus and all grid values. This is an alternative
to piecewise-linear interpolation; no change is made to physical data
or the conductance energy. Fresh CI required. Compactness on [0,1]
and the liminf/recovery proof still need to be completed.

Run 135 passed the recursive discrete Morrey theorem and namespace
axiom audit (1177 declarations). Run 136 found only an explicit
quarter-root nonnegativity goal in the rescaling module, repaired
in commit ed0dc0d.

## Stage 57: physical grid compactness by Arzela-Ascoli

ConcreteGridCompactness.lean adds 6 theorem drafts including
the exact floor-grid error and uniform subsequential compactness for
energy-bounded profiles with fixed endpoints. The continuous extension
is used only for compactness and reproduces the grid values exactly.
Fresh CI required; liminf, recovery, minimizer convergence and the
microscopic covariance theorem remain outstanding.

## Stage 58: exact physical floor-grid cell integration

PhysicalGridCells.lean adds 10 theorem drafts showing that
half-open cells partition the full-measure interior and have exactly
1/N marginal mass, with the first singleton endpoint null. The grid
integral is then exactly N^-2 times the finite table sum. Fresh CI
required. This will connect the continuum integral to the physical
finite energy rather than only establish a pointwise density limit.

## Stage 59: exact integral representation of the physical energy

PhysicalEnergyIntegral.lean adds 6 theorem drafts reindexing the
actual distance-indexed energy, using reciprocity to pass to the full
square, and identifying the precise right-bath term omitted by floor
cells. Fresh CI required. This is the finite identity for the liminf
and recovery steps, which are not yet proved.

## Stage 60: physical energy liminf by Fatou

ConcreteGridLiminf.lean adds 8 theorem drafts for the exact physical floor energy: nonnegativity, measurability, integrability, diagonal nullity, pointwise convergence along diverging meshes, the extended-real full energy liminf inequality, and finite limiting energy under uniform bounds. The actual bath term is nonnegative. These are pending fresh CI. Recovery, minimizer identification, the stationary measure bridge, and the unconditional original negation remain outstanding.

## Stage 61: global recovery for Lipschitz samples

ConcreteGridRecovery.lean adds 17 theorem drafts: integrability of the inverse square-root diagonal singularity, the global physical floor-energy majorant, dominated convergence on the whole square, exact right-bath reindexing and its vanishing contribution, and full sampled Lipschitz recovery. Pending fresh CI. The density of Lipschitz profiles in the continuum form domain, minimizer convergence and the microscopic covariance bridge are not yet proved.

## Stage 62: physical network minimizers and continuum comparison

ConcreteGridMinimizer.lean adds 9 theorem drafts: finite network energy equality, minimization for solutions of the actual physical harmonic equation, an affine competitor giving uniform energy, and compactness with comparison against every Lipschitz competitor with matching endpoints. The spectral form identification, density extension, actual stationary covariance and unconditional original theorem remain outstanding. Pending fresh CI.

Verified baseline: run 47359322147 passed stage 60 and audited 1289 declarations within the standard allowlist.

## Stage 63: periodic kernel and Fourier shift energy

CircleSpectralEnergy.lean adds 10 theorem drafts for exact two-periodicity of the physical image kernel, the Fourier multiplier of a circle translation, Parseval for increments, and Tonelli's diagonal weighted shift-energy representation. The physical folding/integration identity and the evaluation of its Fourier weights remain to be proved. Pending CI.

## Stage 64: exact real-line fractional Fourier multiplier

FractionalModeMultiplier.lean adds 13 theorem drafts giving integrability and strict positivity of the scalar increment weight at frequency one, exact Lebesgue scaling to every frequency, and the |n*pi|^(3/2) law. Periodization, physical form identification and stationary covariance remain outstanding. Pending fresh CI.

Verified baseline: run 47361588983 passed stage 62, including Lipschitz recovery and minimizer subsequence comparison.

## Stage 65: periodization and actual circle Fourier weights

PhysicalCircleMultiplier.lean adds 12 theorem drafts: partition of the real line into length-two cells, Lebesgue translation, exact nonnegative periodization, physical circle weight, normalized Haar integration and the exact |pi*n|^(3/2) spectral weight. Pending CI. The remaining folding identity, continuum minimizer identification and microscopic covariance proof are not claimed.

## Stage 66: exact physical interval spectral form by folding

PhysicalIntervalSpectral.lean adds 13 theorem drafts: the actual continuous interval profile reflected on the circle, splitting normalized Haar integrals, exact pair energy/shift energy equivalence by translation and Tonelli, and identification of the physical double integral with the Fourier diagonal sum. The form-domain density, minimizer and microscopic covariance remain to be proved. Pending fresh CI.

## Stage 67: sharp odd spectral minimization and normalized finite competitors

OddSpectralMinimization.lean adds 20 theorem drafts for absolute summability from finite weighted energy, exact completion of squares, sharp minimization and equality characterization in the odd Fourier sector, and the actual normalized cosine truncations with exact endpoints and pointwise convergence. The identification of the endpoint Fourier sum and full physical spectral minimization remain to be connected. Pending CI.

Verified baseline: run 47365932040 passed stage 65 with 1410 declarations audited inside the standard allowlist.

## Stage 68: derive actual endpoint constraint by Fourier reconstruction

PhysicalFourierEndpoints.lean adds 26 theorem drafts proving real and even coefficients of the reflected physical profile, summability of actual weighted coefficients and absolute Fourier reconstruction from finite circle energy, and the endpoint constraint that the odd positive-frequency coefficients sum to 1/4. Pending CI. The physical minimizer, energy convergence, source marginal and microscopic covariance remain to be assembled.

## Stage 69: sharp physical spectral lower bound and equality characterization

PhysicalSpectralMinimizer.lean adds 18 theorem drafts splitting the actual folded Fourier energy into even and odd positive frequencies, applying the exact endpoint constraint, proving the sharp lower bound, and reconstructing the explicit temperature from every profile achieving that bound. The normalized finite competitor energy is still needed to establish attainment for the discrete cluster point. Pending CI.

## Stage 70: exact normalized finite Fourier competitor energy

PhysicalSpectralCompetitors.lean adds 17 theorem drafts proving the actual finite cosine competitors are Lipschitz, computing their Fourier coefficients by orthogonality, proving finite spectral energy, and evaluating it as 1/(8*oddPartialWeight N). These competitors retain the exact two endpoints. Pending CI.

## Stage 71: identify actual physical variational cluster point

PhysicalTemperatureLimit.lean adds 10 theorem drafts assembling the actual physical interval energy, normalized finite competitor limit, sharp spectral minimization and explicit temperature profile. In particular the cluster point's finite energy follows from the genuine Lipschitz comparison, and the original finite grid minimizers admit a subsequence tending uniformly to the explicit temperature. Pending CI; full-sequence convergence and the stationary covariance remain to be proved.

## Stage 72: arbitrary meshes and full uniform convergence

PhysicalTemperatureFullLimit.lean adds 4 theorem drafts generalizing compactness and comparison to arbitrary diverging positive meshes, identifying every resulting variational cluster point, and using the subsequence criterion to establish full uniform temperature convergence for the actual physical minimizers. Pending CI. The next independent obligation is the connection to the actual stationary covariance.

## Stage 73: total energy and right-bath mass convergence

PhysicalCurrentLimit.lean adds 10 theorem drafts to squeeze the actual rescaled energy between Fatou and the normalized finite cosine competitors, identify the limiting current as half the full directed energy, prove that the floor-cell energy retains the full limiting mass and the right-bath energy vanishes. Pending CI. These are prerequisites to the source marginal, not the stationary covariance theorem.

## Stage 74: strong energy and source-row convergence

SourceMarginalConvergence.lean adds 9 theorem drafts for nonnegative L1 convergence from a.e. convergence and total masses (Scheffe), exact physical row integration, the right bath contribution, L1 contraction of the marginal, and the interior source-row limit under the explicit total energy and integrability inputs. This module depends on the verified stage 60 grid machinery and can compile independently of the new spectral minimizer modules. Pending CI. The inputs must still be discharged using the physical current proof.

## Stage 75: instantiate the continuum source density and its nonconstancy

PhysicalSourceLimit.lean adds 10 theorem drafts discharging the measurable and integrable density inputs by the actual total energy, computing the positive marginal integral, ruling out all a.e. constants, and assembling the actual L1 convergence of the interior source row. Pending CI. The stationary covariance equation and its continuum operator identification are still open.

## Stage 76: existence of actual finite physical minimizers

ConcreteGridExistence.lean adds 12 theorem drafts for clipping to the unit interval, compact-box minimization of the nonnegative physical network energy and an actual canonical sequence of endpoint minimizers. This supplies existence independently of the pending spectral results; it does not identify the stationary microscopic mean with that sequence. Pending CI.

## Stage 77: concrete Gramian partition

ConcreteGramianPartition.lean derives the damping sum from the actual incidence coordinates, with the physical endpoint and internal channel weights, and applies the integrated Lyapunov and uniqueness proofs to derive both Gramian partitions. This targets a missing concrete microscopic premise rather than adding an independent partition assumption. Pending CI. Stage 69 compiled successfully in run 47403629761; stage 76 also compiled, while the aggregate build still fails in stage 70 and stage 74. Repairs are queued in 47404271134.

## Stage 78: concrete self-consistent Gramian first moment

Stage 70 and stage 77 compiled in runs 47405061698 and 47406776992, respectively. This stage derives the exact harmonic equation of the canonical finite minimizer, adds the full physical source-row L1 limit and unconditional continuum source nonconstancy as pending proof drafts, and constructs the actual weighted Gramian first-moment candidate with exact channel normalization, network row sums and internal self-consistency. No identification with the original stationary measure is claimed. Pending CI.

## Stage 79: concrete cyclic trace and source marginal

Run 47408307848 compiled stages 73 and 75, including the full physical source row limit and unconditional continuum source nonconstancy. The remaining stage 78 elaboration errors were addressed in 1c38b41. ConcreteGramianSource.lean now drafts the actual real-part complex trace, identifies the adjoint pairing directly from dual Lyapunov equations and previously proved concrete conductance symmetry, and instantiates the finite source marginal identity with no independent reversal premise. Pending CI; not yet the stationary-measure covariance theorem.

## Stage 80: exact affine reflection-drift first moment

Verified baseline: run 47498342530 completed the entire stage 78 build and audited 1782 declarations within the three standard axioms. Stage 80 drafts Gramian self-adjointness, real channel quadratic evaluations, rank-one sandwiching and the full affine first-moment equation in the restored bare drift, with the canonical harmonic profile. The exact source row L1 connection is also submitted in 65713ca. Pending CI. Neither the actual invariant probability law nor the weak fourth-order covariance limit has been constructed here.

## Stage 81: identify any affine first moment

The finite Dirichlet profile uniqueness and the actual Gramian source row compiled in run 47499291721; only the endpoint scalar synthesis in ConcreteMeanStationarity remained in that run. Stage 81 drafts the reverse affine-to-Lyapunov implication, exact mean profile harmonicity and uniqueness of every self-adjoint affine first moment, with no extra uniqueness hypothesis. Identification with a stationary law still requires a construction or a derivation from the original generator. Pending CI.

## Stage 82: actual finite Poisson existence

Constructs the scaled finite Dirichlet network linear map, derives injectivity from verified harmonic uniqueness and positivity, and obtains surjectivity from finite dimensionality. This supplies a canonical finite solution for every forcing, without a Poisson existence assumption. Pending CI. The continuum limit of forced minimizers and actual fourth-moment covariance remain separate.

## Stage 83: concrete adjoint Gramian lift

Drafts the exact weighted adjoint Gramian Lyapunov equation and the physical conductance row identity, and instantiates the reflection drift using the sandwich identity only for the actual self-adjoint observable. This restriction is necessary: a real-part trace cannot replace a complex quadratic coefficient for arbitrary complex operators. Pending CI. Forced-profile convergence, stochastic fourth moments and the original theorem are still open.

## Stage 84: positive source entries and exact residual energy

Drafts the rank-one congruence and actual Gramian trace positivity, proves the total source marginal yields the exact residual-energy identity, and bounds each finite-channel residual by the network energy. This targets Eq. (5) and the deterministic source control in the manuscript. Pending CI; stochastic centered-moment bounds are not claimed.

## Stage 85: uniform physical Poisson bounds and exact scaled lift

Run 47500660863 compiled the finite affine mean uniqueness and finite Poisson existence modules, but not the entire build. Stage 85 drafts the scaled Poisson drift with the canonical finite solution and the uniform energy bound from the actual finite pairing and the verified discrete Morrey inequality. Pending CI. No stationary probability measure or weak covariance limit is claimed.

## Stage 86: compactness of forced profiles

Reuses the established grid Morrey and Arzela-Ascoli proof for homogeneous boundary data and applies it to the actual bounded-forcing Poisson solutions on arbitrary diverging meshes. Pending CI. The limit is not yet identified with the continuum forced resolvent.

## Stage 87: match the exact official spectral normalization

Drafts the cosine coefficient identification by integrating the even period-two Fourier extension over the fundamental interval. Derives the exact factor pi^(3/2) between the official quadratic form and the folded weighted Fourier energy and its summability. This prepares the connection of forced limits to the original official inverse-kernel definition. Pending CI.

## Stage 88: forced variational comparison in the continuum

Drafts the exact cell integral identity and convergence of the forcing pairing, specializes the actual finite minimization principle to sampled forcing, and derives the continuum cluster comparison against Lipschitz zero-boundary tests by the established recovery and Fatou inequalities. Pending CI. Identification with the official resolvent and the stochastic limit are not established.

## Stage 89: finite-energy Fourier approximation with exact boundary correction

Drafts absolute coefficient summability, uniform convergence of symmetric trigonometric truncations, their Lipschitz bounds, and correction of both endpoint values using the constant and first cosine modes. Pending CI. Spectral-energy convergence of the corrected truncations is still to be proved.

## Stage 90: exact coefficients of endpoint-corrected approximations

Drafts the exact finite Fourier coefficients of general real cosine polynomials and identifies the corrected approximants: only modes 0 and ±1 change. This is the key coefficient identity for energy convergence of zero-boundary recovery tests. Pending CI.

## Stage 91: recovery in the actual physical form

Verified in the successful aggregate build 47525291214: the exact spectral energy of the corrected Fourier truncations converges using the vanishing first-mode correction and summability of the original energy; this transfers to the actual image-kernel interval form.

## Stage 92: full finite-energy forced comparison

Verified in aggregate build 47525291214: explicit endpoint-corrected Fourier approximants extend the physical Poisson cluster minimization from Lipschitz tests to all continuous zero-boundary finite-energy competitors, without an assumed density theorem. The stochastic fourth-moment limit remains separate.

## Stage 93: reverse official form-domain implication

Verified in aggregate build 47525291214: every original InDirichletH34 profile maps to finite physical energy, and zero physical energy with one zero endpoint forces the zero profile.

## Stage 94: exact original quadratic form variation

Verified in aggregate build 47525291214: the official cosine form is closed under subtraction, nonnegative, definite on zero-boundary profiles, and obeys the exact completion-of-squares identity for any inverse-kernel solution.

## Stage 95: identify the entire forced sequence with the exact official inverse

Verified in aggregate build 47525291214: the exact physical scaling converts the forced functional to the original cosine form, the strict square identity identifies every finite-energy cluster point with the official inverse-kernel solution, and subsequence compactness yields full uniform convergence of sampled finite Poisson profiles. This implication is conditional on the inverse kernel's existence, as in the original conjecture. It is not the stochastic fourth-moment theorem.

## Stage 96: measure-level nonconstant source obstruction

Verified in aggregate build 47525291214: if every measurable-set integral of the actual continuum source density agreed with a constant Lebesgue marginal, the density would be almost everywhere constant, contradicting the verified boundary-singular source result. The missing stochastic weak-limit theorem must still supply this constant-marginal hypothesis from the claimed inverse-kernel limit.

## Stage 97: fourth moments from the original stationary law

Drafts the coordinate and full phase-space fourth-moment integrability directly from Official.IsHCMEStationaryMeasure and positive stiffness, including backward recovery of position moments from the one-sided stretches. This prepares the cutoff extension of compactly supported generator tests. Pending CI.

## Stage 98: exact swap-invariant smooth cutoff

Drafts smooth compactly supported cutoffs from the sum of the squares of the original phase coordinates. These preserve the momentum-exchange jumps exactly and equal one on a neighborhood of each fixed phase point for all sufficiently large radii. Pending CI. Derivative domination and the stationary generator extension remain separate.

## Stage 99: exact generator locality and pointwise cutoff convergence

Drafts locality of the official partial derivatives by eventual equality on the actual coordinate slices. Each smooth cutoff test is stationary under the original law, and the generator of the cutoff test agrees eventually at each phase point with the uncut generator, including the exchange part. Pending CI. Uniform integrable domination is still required before extending stationarity to polynomial tests.

## Stage 100: critical formal-specification defect

The original uploaded Challenge.lean uses ContDiff ℝ ⊤ with Mathlib rev 56a005855ea17e0b0958f73ec801ae140b0a1679. The order ⊤ is omega (analytic), not infty (smooth). Analytic compactly supported tests on a nonzero finite-dimensional real phase space must vanish identically. Therefore Dirac measures satisfy the exact original predicate and have zero covariance. The new module drafts a direct refutation of the unchanged formal proposition by combining this fact with an explicit nonzero Dirichlet test of the inverse kernel. It is a formal-specification defect, not a proof of the intended physical conjecture's negation. Stages 97–99 are unverified drafts preserved outside the build; the smooth cutoff route would require the corrected regularity order and cannot establish the intended physical result from the defective predicate. Pending CI.


## Stage 101: independent single-file negative certificate

Verified baseline: commit `35d60f89b6dbd1c44b9c5958491ce250a2ca51be`, CI run [47528724204](https://github.com/youn34756-ship-it/PC-000631/actions/runs/47528724204), successfully built 9,154 jobs and audited 2,188 declarations. The final theorem `PC631.official_formal_conjecture_false` has exactly the three allowed axiom dependencies. The uploaded original Challenge.lean and verifier configuration were checked again: the stationarity predicate uses the analytic order and the checker demands the affirmative theorem. This stage packages the negative target as a single-file certificate with original global definitions, adds a kernel-level equivalence check against the namespaced target, and explicitly audits the standalone theorem. The new certificate's CI is pending. The intended physical statement, using smooth tests, is still open in this formalization.

## Stage 102: resume the intended smooth physical proof

Verified stage 101: [CI run 47531755563](https://github.com/youn34756-ship-it/PC-000631/actions/runs/47531755563) completed the 9,155-job build and audited 2,241 declarations. Both original negative certificates explicitly depend only on the three allowed standard axioms. Stage 102 separately defines the corrected smooth target (order infinity), restores the coordinate fourth-moment and cutoff modules with the previously diagnosed elaboration repairs, and connects the exact generator-locality and pointwise cutoff limit to the corrected stationarity predicate. No original official definition or checker is changed. Pending CI. Uniform derivative domination, extension of the generator identities to fourth-degree polynomials, stationary law construction and the weak covariance limit are not yet proved.

## Stage 103: uniform cutoff derivative bounds

Drafts exact scalar bump derivative support, bounded first and second derivatives, actual coordinate-slice decompositions, and radius-independent bounds on first, drift-weighted first, and second momentum derivatives for the physical cutoff. Also drafts the dominated-convergence implication using the established phase fourth-moment bound, with measurability and generator domination still explicit premises. Pending CI; the actual polynomial-generator domination must still be discharged before asserting any extended moment equations.

## Stage 104: repair the cutoff norm rewrite

Stage 102 CI run 47538420678 compiled `SmoothTarget` and `OfficialPhaseMoments`. It stopped at two beta-reduction/rewrite errors in `OfficialPhaseCutoff`, before the locality and derivative modules could be checked. Insert explicit definitional changes for the two maximum-coordinate witnesses, following the already compiled phase fourth-moment proof. Also simplify two anticipated elaboration fragilities in stage 103. Pending CI; no new aggregate pass is claimed.

## Stage 105: exact generator differentiation and measurability

Drafts the coordinate slice derivatives, identification with the actual Fréchet derivatives, smoothness of all original partials, continuity and measurability of the physical generator, and exact first and second derivative product rules. This addresses the measurability premise of stage 103 and supplies the algebra for the uniform polynomial-generator bound. Pending CI. No extension to polynomial stationarity is asserted until the bound is verified.

## Stage 106: exact coordinate-update continuity repair

Stage 104 CI run 47538687954 compiled `OfficialPhaseCutoff` and stopped at the first coordinate-update continuity proof in `OfficialGeneratorLocality`. Replace ambiguous dependent `Continuous.update` inference with an explicit pointwise proof using `continuous_pi`, treating the updated coordinate and all other coordinates separately. Pending CI; no new aggregate pass claimed.

## Stage 107: actual generator growth estimate

Drafts the actual coordinate and fixed-boundary force norm bounds, momentum-swap growth bound, uniform quartic control of cutoff products using the exact derivative rules, and an explicit coefficient controlling the physical Hamiltonian, bath and exchange generator. Connects these directly to dominated convergence and the corrected smooth stationary law. The extension theorem retains quartic control as a premise; the next step is to prove it for the specific quadratic and quartic coordinate polynomials. Pending CI; neither that instantiation nor the stochastic weak limit is yet established.

## Stage 108: use Mathlib's exact smooth coordinate update lemma

Stage 106 CI run 47538894345 reached a residual definitional identity mismatch (`id` versus the identity lambda) in the hand-written continuity proof. Replace the entire proof with the pinned Mathlib theorem `contDiff_update` (smooth coordinate update implies continuity), and likewise use it for the coordinate-slice smoothness lemma. Make the absolute-value difference estimates explicit in the new growth module. Pending CI.

## Stage 109: instantiate quartic control for all coordinate polynomials

Drafts degree-weighted bounds for actual position and momentum coordinates, constants, addition and multiplication, with exact first and second derivative product rules. Introduces a concrete finite phase-polynomial syntax and derives the degree bound inductively, converting degree at most four to quartic control. The proposed `PhasePolynomial.stationary_mean` then extends the original generator stationarity identity for the corrected smooth predicate with no extra domination hypothesis. Pending CI; this does not yet construct a stationary probability law or identify the covariance-matrix moment equations and weak limit.

## Stage 110: repair actual product and cutoff derivative elaboration

Stage 108 CI run 47539139291 compiled `OfficialGeneratorLocality` and `OfficialGeneratorDomination`, including the exact pointwise generator cutoff limit and the conditional dominated-convergence bridge. It then reported errors in the derivative modules. This stage replaces the coordinate slice derivative by an affine vector expression, explicitly unfolds composition and uses the lambda-form product rule, proves exchange-generator continuity separately, repairs function-level conversions for the scalar cutoff derivative and spaces absolute-value notation. It also applies the same notation and lambda-form corrections to the later growth and polynomial modules. Pending CI; no new aggregate pass claimed.
