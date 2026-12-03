# Verification record

Version 1.0.0 (2026-12-04)

## Executed numerical checks

The complete baseline run in `submission/audit_log.txt` covers finite-chain covariance identities for N=2,...,6 with (K, lambda, gamma)=(1.3,0.8,1.1), and larger-chain Poisson corrector/source diagnostics for N=8,16,32,48,64,96 at matched parameters. The five small-chain checks were rerun at (1,1,1) during packaging; their full output is in `submission/matched_checks.txt`. Each small-chain case passed the assertions in `run_small` (tolerance 1e-8). These are numerical finite-dimensional consistency checks, not proofs of infinite-volume convergence.

A combined repeat of both parameter sets and the large-chain diagnostics exceeded the execution window. The package therefore retains the earlier completed baseline log and the five completed new matched-parameter checks separately; it does not label the interrupted combined run as passing.

## Scope of the analytical review

The working paper preserves the complete nine-section argument, including the matched-friction network estimates, uniform conditional covariance bound, Poisson corrector, trace equipartition lemma, weak limiting equation, continuous-kernel representation and Baire-category argument. The proposed disproof is nonconstructive. Internal mathematical review found no decisive contradiction in the proposed proof, but this is not an independent certification. Sections 2.1--2.2 and 3--8 are particularly important for external review; the finite-dimensional checks do not verify their limiting claims.

## Formal and publication status

A first-stage Lean 4.35.0 project is now provided in `formalization/`. It proves only finite-dimensional reflection/bilinear identities used in the proposed reduction; it does not prove the infinite-volume disproof or the official affirmative conjecture. The GitHub Actions build and axiom audit are configured but have not yet returned a verdict. No `submission/Solution.lean` for the official affirmative theorem is supplied, and the official checker has not been run. A successful Python check is not a Lean check. No official acceptance or comprehensive novelty finding is claimed. The earlier partial result by Yohtaro Soga (Physics Commons issue #17) is cited in the main manuscript. No automated official issue submission is included.
