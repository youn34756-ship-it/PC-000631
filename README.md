# PC-000631 — Stationary energy covariance in a harmonic chain with momentum exchange

**Working paper and reproducibility materials | v1.0.0 | 2026-12-04**

[Physics Commons problem PC-631](https://openrsi.foundation/openrsi-physics/#commons/p/PC-631)

## Research claim

The accompanying working paper presents a nonconstructive disproof candidate for the universal inverse-fractional-kernel conjecture posed by Kundu et al. (2018). The proposed argument fixes the admissible parameters `K = lambda = gamma = 1`, `T_L = 2`, and `T_R = 1`. It aims to rule out a single positive amplitude that produces the conjectured pointwise limit at every distinct interior pair.

The argument derives an exact reciprocal network and finite-dimensional covariance equations, uses discrete Poisson correctors to identify a limiting weak covariance equation, and then compares its nonconstant source marginal with the constant marginal required by the conjecture. The final step addresses the pointwise quantifier using kernel continuity and Baire category. No numerical fit is used as a proof of the asymptotic claim.

**Verification status (2026-12-05):** the full formalization builds successfully at commit [`3faac92`](https://github.com/youn34756-ship-it/PC-000631/commit/3faac928b0a020c7076197ff2ee7338c9243a7bd). [CI run 47525291214](https://github.com/youn34756-ship-it/PC-000631/actions/runs/47525291214) completed the aggregate build and axiom audit. The audited declarations, including the new forced-Poisson recovery, original inverse-kernel identification, and nonconstant source-marginal obstruction, depend only on `propext`, `Classical.choice`, and `Quot.sound`. The finite affine mean uniqueness, finite Poisson existence, adjoint Gramian lift, residual-energy identity, official Fourier normalization, endpoint-corrected spectral recovery, and exact original-form completion of squares are also compiled. This is still not a Lean formalization of the full conjecture's negation: the physical stationary probability law and its generator identities, the fourth-order weak covariance limit, the global kernel identification/Baire step, and the final contradiction are not yet proved. The official checker remains configured for the affirmative statement; no official acceptance is claimed.

## Exact formal target versus intended physical conjecture

The original pinned formal statement is refuted in [OfficialAnalyticDefect.lean](formalization/PC631/OfficialAnalyticDefect.lean). At commit [35d60f8](https://github.com/youn34756-ship-it/PC-000631/commit/35d60f89b6dbd1c44b9c5958491ce250a2ca51be), [CI run 47528724204](https://github.com/youn34756-ship-it/PC-000631/actions/runs/47528724204) passed the full build (9,154 jobs), audited 2,188 declarations within the standard axiom allowlist, and explicitly printed the three allowed dependencies of `PC631.official_formal_conjecture_false`. This is a **formal-specification defect**, not a proof of the intended physical conjecture's negation. See [FORMAL_SPECIFICATION_DEFECT.md](FORMAL_SPECIFICATION_DEFECT.md).

A single-file negative certificate, [StandaloneNegative.lean](formalization/PC631/StandaloneNegative.lean), preserves the original global definition names and states the original quantified proposition under negation. Its independent CI [run 47531755563](https://github.com/youn34756-ship-it/PC-000631/actions/runs/47531755563) passed 9,155 build jobs and audited 2,241 declarations; the standalone main theorem explicitly depends only on the three allowed standard axioms. The official checker targets the affirmative theorem; it needs a negative-target configuration to accept this certificate.

The corrected smooth physical target is now explicitly isolated in `PC631.SmoothTarget`. The resumed cutoff and moment proof modules are undergoing CI; the original analytic target remains unchanged.

## Files

| Path | Contents |
| --- | --- |
| [submission/PROOF.md](submission/PROOF.md) | Complete analytical working paper, including proof dependencies, limitations and references |
| [submission/audit.py](submission/audit.py) | Finite-chain fourth-moment and Poisson-corrector checks |
| [submission/network_check.py](submission/network_check.py) | Reciprocal network construction and frequency-response utilities |
| [submission/audit_log.txt](submission/audit_log.txt) | Completed baseline verification run |
| [submission/matched_checks.txt](submission/matched_checks.txt) | Re-run of the five small-chain checks at the proposed counterexample parameters |
| [submission/audit_results.csv](submission/audit_results.csv) | Larger-chain diagnostic data |
| [supplementary/](supplementary/) | Supporting computations, earlier intermediate derivations and datasets |
| [VERIFICATION.md](VERIFICATION.md) | Scope and limitations of the verification |
| [FORMALIZATION_STATUS.md](FORMALIZATION_STATUS.md) | Exact scope of the staged Lean formalization |
| [formalization/](formalization/) | Lean 4.35.0 staged formalization library (see status and CI) |
| [.github/workflows/lean-formalization.yml](.github/workflows/lean-formalization.yml) | Remote Mathlib build and standard-axiom audit |
| [requirements.txt](requirements.txt) | Reproduction dependencies |

The working paper in `submission/PROOF.md` is the authoritative argument. Supplementary materials preserve the research development and should not be read as independently certified asymptotic theorems or as superseding the main proof.

## Reproduce the finite-chain checks

Python 3.13.5 was used for the packaged run. From the repository root:

```sh
python -m pip install -r requirements.txt
cd submission
OPENBLAS_NUM_THREADS=1 python audit.py
OPENBLAS_NUM_THREADS=1 python matched_checks.py
```

On Windows PowerShell, set `$env:OPENBLAS_NUM_THREADS = "1"` before `python audit.py`. The program prints residuals and regenerates `audit_results.csv`. Floating-point residuals check finite identities only.

## Related work and credit

- Kundu, Bernardin, Saito, Kundu and Dhar, [Fractional diffusion equation description of an open anomalous heat conduction set-up](https://arxiv.org/abs/1808.10870), 2018; J. Stat. Mech. (2019), [DOI](https://doi.org/10.1088/1742-5468/aaf630).
- Yohtaro Soga, [Physics Commons issue #17](https://github.com/OpenRSI-Foundation/physics-commons/issues/17): prior partial result on bath-temperature reduction and continuous inverse-kernel construction, explicitly leaving the microscopic covariance conjecture open.
- Bernardin, Kannan, Lebowitz and Lukkarinen, [Harmonic systems with bulk noises](https://arxiv.org/abs/1110.5432).

No novelty claim is made for the known temperature profile, mean heat-flow formulas, Gaussian-mixture methods, or previously published temperature reduction. A 2026-12-05 search of the official issues and pull requests found only the above partial submission; no competing complete disproof was located in the additional public searches. This is not a guarantee of priority or correctness.

Research and drafting were assisted by ChatGPT. This archive does not assert any unconfirmed personal author name or grant a license on behalf of its owner.
