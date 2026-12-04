import Mathlib

/-! Exact noncommutative algebra for Sections 1.1 and 2.2 of the manuscript.
These theorems apply to real square matrices and to endomorphism rings.
They do not assert probabilistic stationarity or convergence. -/

namespace PC631

section Ring
variable {R : Type*} [Ring R]

/-- The exchange reflection is involutive for any idempotent projection. -/
theorem projection_reflection_square (P : R) (hP : P * P = P) :
    (1 - 2 * P) * (1 - 2 * P) = 1 := by
  calc
    (1 - 2 * P) * (1 - 2 * P) = 1 - 4 * P + 4 * (P * P) := by
      noncomm_ring
    _ = 1 := by rw [hP]; noncomm_ring

/-- Exact reflection expansion, underlying the mean drift in (2). -/
theorem exchange_conjugation (P H : R) :
    (1 - 2 * P) * H * (1 - 2 * P) - H =
      -2 * (P * H + H * P) + 4 * (P * H * P) := by
  noncomm_ring

/-- The synchronous term in the two-sided fourth-moment equation (3). -/
theorem synchronous_expansion (D T : R) :
    (1 + D) * T * (1 + D) - T = D * T + T * D + D * T * D := by
  noncomm_ring

/-- Centered jump expansion before averaging. The mixed terms vanish
only after proving the appropriate zero-mean identities. -/
theorem centered_jump_expansion (Z d H : R) :
    (Z + d) * H * (Z + d) - Z * H * Z =
      Z * H * d + d * H * Z + d * H * d := by
  noncomm_ring

/-- Exact square drift, used to derive the source marginal (12). -/
theorem square_drift (F Ft M : R) :
    F * (M * M) + (M * M) * Ft =
      (F * M + M * Ft) * M + M * (F * M + M * Ft) -
        M * (F + Ft) * M := by
  noncomm_ring

/-- Substitution of the two deterministic Lyapunov identities.
No claim about the existence of such a stationary covariance is made here. -/
theorem source_lyapunov_algebra (F Ft M Rd E : R)
    (hM : F * M + M * Ft = -2 * E)
    (hF : F + Ft = -2 * Rd) :
    F * (M * M) + (M * M) * Ft =
      2 * (M * Rd * M - M * E - E * M) := by
  rw [square_drift, hM, hF]
  noncomm_ring

end Ring

/-- Row and column marginal cancellation in (12), at a fixed channel.
The Gramian marginal identities are hypotheses and remain to be derived
from the stationary dynamics. -/
theorem source_marginal_scalar (c θ μ m₂ t₂ row col : ℝ)
    (hrow : row = c * (m₂ - 2 * θ * μ + θ ^ 2))
    (hcol : col = c * (t₂ - m₂)) :
    row + col = c * (t₂ - 2 * θ * μ + θ ^ 2) := by
  rw [hrow, hcol]
  ring

end PC631
