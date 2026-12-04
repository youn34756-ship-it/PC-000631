import Mathlib

/-! Finite-dimensional reflection identities used in PROOF.md, Sections 1 and 2. -/

namespace PC631
noncomputable section

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

def reflect (ℓ : V →ₗ[ℝ] ℝ) (v x : V) : V :=
  x - (2 * ℓ x) • v

theorem reflect_functional (ℓ : V →ₗ[ℝ] ℝ) (v x : V)
    (hv : ℓ v = 1) :
    ℓ (reflect ℓ v x) = -ℓ x := by
  simp [reflect, hv, smul_eq_mul] <;> ring

theorem reflect_involutive (ℓ : V →ₗ[ℝ] ℝ) (v x : V)
    (hv : ℓ v = 1) :
    reflect ℓ v (reflect ℓ v x) = x := by
  change reflect ℓ v x - (2 * ℓ (reflect ℓ v x)) • v = x
  rw [reflect_functional ℓ v x hv]
  unfold reflect
  module

theorem reflect_bilinear_expansion
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (ℓ : V →ₗ[ℝ] ℝ) (v x y : V) :
    B (reflect ℓ v x) (reflect ℓ v y) - B x y =
      -2 * (ℓ x * (B v y - B v v * ℓ y) +
        (B x v - B v v * ℓ x) * ℓ y) := by
  simp [reflect, smul_eq_mul] <;> ring

theorem reflect_bilinear_symmetric_expansion
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (ℓ : V →ₗ[ℝ] ℝ) (v x y : V)
    (hB : ∀ a b, B a b = B b a) :
    B (reflect ℓ v x) (reflect ℓ v y) - B x y =
      -2 * (ℓ x * (B v y - B v v * ℓ y) +
        (B v x - B v v * ℓ x) * ℓ y) := by
  calc
    _ = -2 * (ℓ x * (B v y - B v v * ℓ y) +
        (B x v - B v v * ℓ x) * ℓ y) :=
      reflect_bilinear_expansion B ℓ v x y
    _ = _ := by rw [hB x v]

/-- The unnormalised direction e_i-e_j gives exactly a coordinate swap. -/
def exchangeDirection {ι : Type*} [DecidableEq ι] (i j : ι) : ι → ℝ :=
  fun k => if k = i then 1 else if k = j then -1 else 0

def exchangeCoords {ι : Type*} [DecidableEq ι] (i j : ι)
    (p : ι → ℝ) : ι → ℝ :=
  fun k => if k = i then p j else if k = j then p i else p k

theorem exchange_rank_one {ι : Type*} [DecidableEq ι] (i j : ι)
    (p : ι → ℝ) (hij : i ≠ j) (k : ι) :
    exchangeCoords i j p k =
      p k - (p i - p j) * exchangeDirection i j k := by
  by_cases hki : k = i
  · subst k
    simp [exchangeCoords, exchangeDirection] <;> ring
  · by_cases hkj : k = j
    · subst k
      simp [exchangeCoords, exchangeDirection, hki] <;> ring
    · simp [exchangeCoords, exchangeDirection, hki, hkj]

end
end PC631
