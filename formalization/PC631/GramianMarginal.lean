import PC631.FiniteAlgebra

/-!
# Reciprocal-network source marginal (manuscript Eq. (12))

Here P_a = c_a u_a u_aᵀ includes the channel weight, and
W_a = (M-θ_a I) P_a (M-θ_a I). With a cyclic trace τ, the entries
q_ab = τ(G_b W_a), g_ab = τ(G_b P_a) reproduce the manuscript.
The exact sum identity is derived from the finite Lyapunov equations,
the Gramian partition of unity, reciprocity and the first-moment
representation. No continuum approximation or fitted constant is used.
Existence and verification of those Gramian hypotheses for HCME are
separate obligations.
-/

open scoped BigOperators

namespace PC631
noncomputable section

variable {ι R : Type*} [Fintype ι] [Ring R] [Algebra ℝ R]

def channelWeighted (P : ι → R) (θ : ι → ℝ) : R :=
  ∑ a, θ a • P a

def channelResidual (P : ι → R) (θ : ι → ℝ) (M : R) (a : ι) : R :=
  (M - θ a • (1 : R)) * P a * (M - θ a • (1 : R))

theorem channelResidual_expand (P : ι → R) (θ : ι → ℝ) (M : R) (a : ι) :
    channelResidual P θ M a =
      M * P a * M - M * (θ a • P a) - (θ a • P a) * M +
        (θ a ^ 2) • P a := by
  simp only [channelResidual, sub_mul, mul_sub, smul_mul_assoc,
    mul_smul_comm, one_mul, mul_one, smul_smul, pow_two, smul_add, smul_sub]
  module

theorem channelResidual_sum (P : ι → R) (θ : ι → ℝ) (M : R) :
    (∑ a, channelResidual P θ M a) =
      M * (∑ a, P a) * M - M * channelWeighted P θ -
        channelWeighted P θ * M + channelWeighted P (fun a => θ a ^ 2) := by
  simp only [channelResidual_expand, channelWeighted,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]

theorem channelResidual_lyapunov (P : ι → R) (θ : ι → ℝ) (M F Ft : R)
    (hM : F * M + M * Ft = (-2 : ℝ) • channelWeighted P θ)
    (hF : F + Ft = (-2 : ℝ) • (∑ a, P a)) :
    (∑ a, channelResidual P θ M a) =
      (1 / 2 : ℝ) • (F * (M * M) + (M * M) * Ft) +
        channelWeighted P (fun a => θ a ^ 2) := by
  have hd : F * (M * M) + (M * M) * Ft =
      (2 : ℝ) • (M * (∑ a, P a) * M -
        M * channelWeighted P θ - channelWeighted P θ * M) := by
    rw [square_drift, hM, hF]
    simp only [smul_mul_assoc, mul_smul_comm, smul_sub]
    module
  rw [channelResidual_sum, hd, smul_smul]
  norm_num

/-- Adjoint drift identity under a cyclic trace. -/
theorem trace_lyapunov_transfer (τ : R →ₗ[ℝ] ℝ)
    (hcyc : ∀ A B : R, τ (A * B) = τ (B * A))
    (G F Ft X : R) :
    τ (G * (F * X + X * Ft)) =
      τ ((Ft * G + G * F) * X) := by
  calc
    _ = τ ((G * F) * X) + τ ((G * X) * Ft) := by
      simp only [mul_add, map_add, mul_assoc]
    _ = τ ((G * F) * X) + τ ((Ft * G) * X) := by
      rw [hcyc (G * X) Ft]
      simp only [mul_assoc]
    _ = _ := by
      simp only [add_mul, map_add]
      abel

/-- Row sum from the partition of unity. -/
theorem gramian_source_row (τ : R →ₗ[ℝ] ℝ)
    (P G : ι → R) (θ : ι → ℝ) (M : R)
    (hGsum : (∑ b, G b) = 1) (a : ι) :
    (∑ b, τ (G b * channelResidual P θ M a)) =
      τ (channelResidual P θ M a) := by
  calc
    _ = τ ((∑ b, G b) * channelResidual P θ M a) := by
      simp only [Finset.sum_mul, map_sum]
    _ = _ := by rw [hGsum, one_mul]

/-- Column sum derived from the adjoint Lyapunov equation, not assumed. -/
theorem gramian_source_column (τ : R →ₗ[ℝ] ℝ)
    (hcyc : ∀ A B : R, τ (A * B) = τ (B * A))
    (P G : ι → R) (θ : ι → ℝ) (M F Ft : R)
    (hM : F * M + M * Ft = (-2 : ℝ) • channelWeighted P θ)
    (hF : F + Ft = (-2 : ℝ) • (∑ a, P a))
    (hG : ∀ b, Ft * G b + G b * F = (-2 : ℝ) • P b) (b : ι) :
    (∑ a, τ (G b * channelResidual P θ M a)) =
      (∑ a, θ a ^ 2 * τ (G b * P a)) - τ (P b * (M * M)) := by
  calc
    _ = τ (G b * (∑ a, channelResidual P θ M a)) := by
      simp only [Finset.mul_sum, map_sum]
    _ = τ (G b * ((1 / 2 : ℝ) • (F * (M * M) + (M * M) * Ft) +
        channelWeighted P (fun a => θ a ^ 2))) := by
      rw [channelResidual_lyapunov P θ M F Ft hM hF]
    _ = (1 / 2 : ℝ) * τ (G b * (F * (M * M) + (M * M) * Ft)) +
        (∑ a, θ a ^ 2 * τ (G b * P a)) := by
      simp only [mul_add, map_add, mul_smul_comm, map_smul, smul_eq_mul,
        channelWeighted, Finset.mul_sum, map_sum]
    _ = _ := by
      rw [trace_lyapunov_transfer τ hcyc, hG b]
      simp only [smul_mul_assoc, map_smul, smul_eq_mul]
      ring

theorem trace_channelResidual (τ : R →ₗ[ℝ] ℝ)
    (hcyc : ∀ A B : R, τ (A * B) = τ (B * A))
    (P : ι → R) (θ : ι → ℝ) (M : R) (a : ι) :
    τ (channelResidual P θ M a) =
      τ (P a * (M * M)) - 2 * θ a * τ (P a * M) + θ a ^ 2 * τ (P a) := by
  rw [channelResidual_expand]
  simp only [map_add, map_sub, mul_smul_comm, smul_mul_assoc, map_smul, smul_eq_mul]
  have hc : τ (M * P a * M) = τ (P a * (M * M)) := by
    rw [mul_assoc, hcyc M (P a * M), mul_assoc]
  rw [hc, hcyc M (P a)]
  ring

/-- Full finite source marginal from Lyapunov equations and reciprocity.
The mean hypothesis is the scalar consequence of the physical identity
M=Σ θ_a X_a together with the X/G reciprocity relation. -/
theorem gramian_source_marginal (τ : R →ₗ[ℝ] ℝ)
    (hcyc : ∀ A B : R, τ (A * B) = τ (B * A))
    (P G : ι → R) (θ : ι → ℝ) (M F Ft : R)
    (hM : F * M + M * Ft = (-2 : ℝ) • channelWeighted P θ)
    (hF : F + Ft = (-2 : ℝ) • (∑ a, P a))
    (hG : ∀ b, Ft * G b + G b * F = (-2 : ℝ) • P b)
    (hGsum : (∑ b, G b) = 1)
    (hsym : ∀ a b, τ (G a * P b) = τ (G b * P a))
    (hmean : ∀ a, τ (P a * M) = ∑ b, θ b * τ (G b * P a))
    (a : ι) :
    (∑ b, (τ (G b * channelResidual P θ M a) +
      τ (G a * channelResidual P θ M b))) =
      ∑ b, (θ a - θ b)^2 * τ (G b * P a) := by
  have hmass : (∑ b, τ (G b * P a)) = τ (P a) := by
    calc
      _ = τ ((∑ b, G b) * P a) := by simp only [Finset.sum_mul, map_sum]
      _ = _ := by rw [hGsum, one_mul]
  have hcol : (∑ b, τ (G a * channelResidual P θ M b)) =
      (∑ b, θ b ^ 2 * τ (G b * P a)) - τ (P a * (M * M)) := by
    rw [gramian_source_column τ hcyc P G θ M F Ft hM hF hG a]
    simp_rw [hsym a]
  have he : (∑ b, (θ a - θ b)^2 * τ (G b * P a)) =
      θ a ^ 2 * (∑ b, τ (G b * P a)) -
      2 * θ a * (∑ b, θ b * τ (G b * P a)) +
      (∑ b, θ b ^ 2 * τ (G b * P a)) := by
    calc
      _ = ∑ b, (θ a ^ 2 * τ (G b * P a) -
          2 * θ a * (θ b * τ (G b * P a)) +
          θ b ^ 2 * τ (G b * P a)) := by
        apply Finset.sum_congr rfl
        intro b _
        ring
      _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
  rw [Finset.sum_add_distrib, gramian_source_row τ P G θ M hGsum a,
    trace_channelResidual τ hcyc P θ M a, hcol, he, hmass, ← hmean a]
  ring

end
end PC631
