# PC-000631 — Stationary energy covariance in a harmonic chain with momentum exchange

**Working paper and reproducibility materials | v1.0.0 | 2026-12-04**

[Physics Commons problem PC-631](https://openrsi.foundation/openrsi-physics/#commons/p/PC-631)

## Research claim

The accompanying working paper presents a nonconstructive disproof candidate for the universal inverse-fractional-kernel conjecture posed by Kundu et al. (2018). The proposed argument fixes the admissible parameters `K = lambda = gamma = 1`, `T_L = 2`, and `T_R = 1`. It aims to rule out a single positive amplitude that produces the conjectured pointwise limit at every distinct interior pair.

The argument derives an exact reciprocal network and finite-dimensional covariance equations, uses discrete Poisson correctors to identify a limiting weak covariance equation, and then compares its nonconstant source marginal with the constant marginal required by the conjecture. The final step addresses the pointwise quantifier using kernel continuity and Baire category. No numerical fit is used as a proof of the asymptotic claim.

**Verification status (2026-12-05):** research-stage analytical counterexample candidate, not a completed Lean disproof. The entire stage-80 library compiled successfully at commit [`754a52f`](https://github.com/youn34756-ship-it/PC-000631/commit/754a52f26b92453caf305a9f18e98b0dfeafc43b). [CI run 47500259519](https://github.com/youn34756-ship-it/PC-000631/actions/runs/47500259519) audited 1896 declarations under PC631, with dependencies restricted to propext, Classical.choice, and Quot.sound. The finite affine first-moment identification and the finite Poisson existence modules subsequently compiled in [run 47500660863](https://github.com/youn34756-ship-it/PC-000631/actions/runs/47500660863), the unscaled adjoint Gramian lift in [run 47502173526](https://github.com/youn34756-ship-it/PC-000631/actions/runs/47502173526), and the nonnegative Gramian source and residual-energy identity in [run 47502427737](https://github.com/youn34756-ship-it/PC-000631/actions/runs/47502427737); these later runs did not pass the aggregate build. The exact scaled adjoint lift subsequently compiled in run [47502729963](https://github.com/youn34756-ship-it/PC-000631/actions/runs/47502729963), the uniform forced bounds and zero-boundary compactness in [47505303844](https://github.com/youn34756-ship-it/PC-000631/actions/runs/47505303844), and the continuous forced variational comparison, official spectral normalization and uniform endpoint-corrected Fourier approximation in [47506026074](https://github.com/youn34756-ship-it/PC-000631/actions/runs/47506026074). These were module-level successes, not a successful aggregate build. The later strengthened variational inequality, official domain identification, exact corrected Fourier coefficients and convergence in physical energy are still under CI. The actual stochastic stationary probability law, fourth-order weak covariance limit, and negation of the full original conjecture are not formally established. The official checker is configured for the affirmative theorem, not its negation; no official acceptance is claimed.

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
