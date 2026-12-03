import Mathlib

/-!
# PC-000631: finite-dimensional algebraic formalization

This module formalizes an exact reflection identity used in the proposed
finite-dimensional covariance reduction. It does NOT formalize the
thermodynamic limit, the proposed disproof, or the official affirmative
conjecture.
-/

namespace PC631

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Reflection in the hyperplane `ℓ(x) = 0`, when `ℓ(v) = 1`. -/
def reflect (ℓ : V →ₗ[ℝ] ℝ) (v x : V) : V :=
  x - (2 * ℓ x) • v

/-- The defining functional changes sign under reflection. -/
theorem reflect_functional (ℓ : V →ₗ[ℝ] ℝ) (v x : V)
    (hv : ℓ v = 1) :
    ℓ (reflect ℓ v x) = -ℓ x := by
  simp [reflect, map_sub, map_smul, hv]
  ring

/-- Reflection is an involution when `ℓ(v) = 1`. -/
theorem reflect_involutive (ℓ : V →ₗ[ℝ] ℝ) (v x : V)
    (hv : ℓ v = 1) :
    reflect ℓ v (reflect ℓ v x) = x := by
  simp only [reflect]
  rw [reflect_functional ℓ v x hv]
  simp [smul_eq_mul]
  module

/-- Exact expansion of a bilinear form under a rank-one reflection.

No symmetry or positivity assumption on `B` is needed for this identity.
-/
theorem reflect_bilinear_expansion
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (ℓ : V →ₗ[ℝ] ℝ) (v x y : V) :
    B (reflect ℓ v x) (reflect ℓ v y) - B x y =
      -2 * (ℓ x * (B v y - B v v * ℓ y) +
        (B x v - B v v * ℓ x) * ℓ y) := by
  simp only [reflect, map_sub, map_smul, smul_eq_mul]
  ring

/-- Symmetric-bilinear specialization of the reflection identity. -/
theorem reflect_bilinear_symmetric_expansion
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (ℓ : V →ₗ[ℝ] ℝ) (v x y : V)
    (hB : ∀ a b, B a b = B b a) :
    B (reflect ℓ v x) (reflect ℓ v y) - B x y =
      -2 * (ℓ x * (B v y - B v v * ℓ y) +
        (B v x - B v v * ℓ x) * ℓ y) := by
  rw [reflect_bilinear_expansion, hB x v]

end PC631
