# PC-000631: analytic versus smooth test functions

## Exact specification and pinned environment

Both copies of the original `Challenge.lean` in the official problem archive (including the verifier copy) define `IsHCMEStationaryMeasure` using

```lean
(∀ f : PhaseSpace N → ℝ, ContDiff ℝ ⊤ f → HasCompactSupport f →
  ∫ z, hcmeGenerator N K lam gam TL TR f z ∂μ = 0)
```

The archive pins Lean v4.35.0 and Mathlib commit `56a005855ea17e0b0958f73ec801ae140b0a1679`. In that version the regularity argument to `ContDiff` has type `ℕ∞ω = WithTop ℕ∞`. The top element is the analytic order, whereas the order `∞` specifies infinite differentiability. See [the pinned Mathlib definition](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Analysis/Calculus/ContDiff/Defs.lean) and [analytic uniqueness](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Analysis/Analytic/Uniqueness.lean).

## Consequence

For N ≥ 2, the phase space is a connected, noncompact real vector space. An analytic function with compact support is zero on a nonempty open set, and hence everywhere. Consequently the generator condition imposes no restriction. In particular the Dirac probability measure concentrated at the zero phase point satisfies the formal definition (its local-energy second moments are finite). All its local-energy covariances are zero.

If the stated conjecture held, the positive universal constant and this family of Dirac measures would force the proposed inverse kernel G to vanish at every distinct pair of interior points. That is incompatible with the defining inverse-form identity. For example, the nonzero admissible test v(x)=1−cos(2πx) has finite cosine expansion, vanishes at both endpoints, and has integral 1 on [0,1]. The solution for the constant forcing 1 would have to vanish on (0,1), and the variational identity would give 0=1.

The module `formalization/PC631/OfficialAnalyticDefect.lean` implements this argument against the unchanged formal proposition `PC631.Official.HCMEConjecture`. Its final theorem is `PC631.official_formal_conjecture_false`. The full build and axiom audit passed at commit `35d60f8` ([CI run 47528724204](https://github.com/youn34756-ship-it/PC-000631/actions/runs/47528724204)): the final theorem depends only on `propext`, `Classical.choice`, and `Quot.sound`. The original uploaded verifier was rechecked: its target is the affirmative `hcme_stationary_energy_covariance`, and its single-file checker does not accept a negative target. The separate `formalization/PC631/StandaloneNegative.lean` is prepared for a negative-target verifier; its independent CI [run 47531755563](https://github.com/youn34756-ship-it/PC-000631/actions/runs/47531755563) completed successfully with the exact allowed axiom dependencies.

## Proposed correction and scope

Use the smooth regularity order explicitly (with the appropriate notation scope):

```lean
open scoped ContDiff
-- In the stationary-measure predicate:
ContDiff ℝ ∞ f
```

The above counterexample is a **formal-specification defect**, not a counterexample to the intended physical stationary-state conjecture. No scientific solution, novelty priority, or acceptance by the Physics Commons checker is claimed on this basis. The original research proof and its verified deterministic components are retained separately. The official checker in the archive requests the affirmative statement, so it cannot validate the negative target without a suitable checker change.
