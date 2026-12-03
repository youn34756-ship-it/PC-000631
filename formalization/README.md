# PC-000631 finite-dimensional Lean formalization

Lean 4.35.0 + Mathlib v4.35.0.

This is a staged formalization of exact algebraic identities from the proposed
PC-000631 disproof. It is not the complete disproof and is not an official
solution to the positive theorem in Challenge.lean.

Build with lake build. The repository GitHub Actions workflow also runs an
axiom audit allowing only propext, Classical.choice, and Quot.sound.
