# PC-000631 staged Lean formalization

Lean 4.35.0, Mathlib pinned to 56a005855ea17e0b0958f73ec801ae140b0a1679, the revision used in the
official task. This is a standalone project for the proposed disproof,
not a submission to the official affirmative checker.

Run:
```sh
lake build
lake env lean Audit.lean
```

The GitHub Actions workflow also audits the PC631 namespace, allowing only
propext, Classical.choice, Quot.sound. See FORMALIZATION_STATUS.md at the
repository root for open obligations. A successful build here verifies
individual auxiliary theorems, not the physical disproof.
