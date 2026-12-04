import Mathlib

/-!
# Lyapunov uniqueness from a contractive matrix exponential

The homogeneous equation is invariant under the exponential evolution.
One strictly contractive time therefore forces its solution to vanish.
In finite dimension injectivity gives existence and uniqueness for
all inhomogeneous right-hand sides. The physical proof of strict
contractivity for the HCME damped generator, and positivity of its
Gramians, are not asserted here.
-/

open NormedSpace

namespace PC631
noncomputable section

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]

/-- A homogeneous Lyapunov solution is fixed by the two-sided flow. -/
theorem lyapunov_homogeneous_flow (F Ft H : R)
    (hzero : F * H + H * Ft = 0) (t : ℝ) :
    exp (t • F) * H * exp (t • Ft) = H := by
  let f : ℝ → R := fun s => exp (s • F) * H * exp (s • Ft)
  have hder (s : ℝ) : HasDerivAt f 0 s := by
    have h := ((hasDerivAt_exp_smul_const F s).mul_const H).mul
      (hasDerivAt_exp_smul_const' Ft s)
    have he : exp (s • F) * F * H * exp (s • Ft) +
        exp (s • F) * H * (Ft * exp (s • Ft)) = 0 := by
      calc
        _ = exp (s • F) * (F * H + H * Ft) * exp (s • Ft) := by
          noncomm_ring
        _ = 0 := by rw [hzero, mul_zero, zero_mul]
    rw [he] at h
    exact h
  have hc := is_const_of_deriv_eq_zero
    (fun s => (hder s).differentiableAt)
    (fun s => (hder s).deriv) t 0
  simpa [f, zero_smul, NormedSpace.exp_zero] using hc

theorem lyapunov_injective_of_exp_contraction (F Ft : R) (t : ℝ)
    (hc : ‖exp (t • F)‖ * ‖exp (t • Ft)‖ < 1) :
    Function.Injective (fun H : R => F * H + H * Ft) := by
  intro X Y hXY
  have hz : F * (X - Y) + (X - Y) * Ft = 0 := by
    calc
      _ = (F * X + X * Ft) - (F * Y + Y * Ft) := by noncomm_ring
      _ = 0 := sub_eq_zero.mpr hXY
  have hfix := lyapunov_homogeneous_flow F Ft (X - Y) hz t
  have hb : ‖X - Y‖ ≤ (‖exp (t • F)‖ * ‖exp (t • Ft)‖) * ‖X - Y‖ := by
    calc
      _ = ‖exp (t • F) * (X - Y) * exp (t • Ft)‖ := congrArg norm hfix.symm
      _ ≤ ‖exp (t • F) * (X - Y)‖ * ‖exp (t • Ft)‖ := norm_mul_le _ _
      _ ≤ (‖exp (t • F)‖ * ‖X - Y‖) * ‖exp (t • Ft)‖ :=
        mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ = _ := by ring
  by_contra hne
  have hp : 0 < ‖X - Y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hlt := mul_lt_mul_of_pos_right hc hp
  rw [one_mul] at hlt
  exact (not_lt_of_ge hb) hlt

/-- The Lyapunov operator is a real-linear endomorphism. -/
def lyapunovMap (F Ft : R) : R →ₗ[ℝ] R where
  toFun H := F * H + H * Ft
  map_add' X Y := by
    simp only [mul_add, add_mul]
    abel
  map_smul' a X := by
    simp only [RingHom.id_apply, mul_smul_comm, smul_mul_assoc, smul_add]

/-- In finite dimensions every forced Lyapunov equation then has a
unique solution, without assuming the Gramians exist independently. -/
theorem lyapunov_exists_unique_of_exp_contraction [FiniteDimensional ℝ R]
    (F Ft Q : R) (t : ℝ)
    (hc : ‖exp (t • F)‖ * ‖exp (t • Ft)‖ < 1) :
    ∃! X : R, F * X + X * Ft = Q := by
  have hi : Function.Injective (lyapunovMap F Ft) :=
    lyapunov_injective_of_exp_contraction F Ft t hc
  have hs := LinearMap.injective_iff_surjective.mp hi
  obtain ⟨X, hX⟩ := hs Q
  refine ⟨X, hX, ?_⟩
  intro Y hY
  apply hi
  exact hY.trans hX.symm

end
end PC631
