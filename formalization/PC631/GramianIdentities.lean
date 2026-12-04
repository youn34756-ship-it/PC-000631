import PC631.GramianMarginal

/-!
# Gramian identities from the finite Lyapunov equations

This module eliminates the independent partition-of-unity, reciprocity,
and scalar mean-representation assumptions in the source marginal
formula. It uses uniqueness for the two finite Lyapunov maps and
momentum reversal. Stability, existence of the Lyapunov solutions,
and their realization in the original harmonic chain remain separate
analytic obligations.
-/

open scoped BigOperators

namespace PC631
noncomputable section

variable {ι R : Type*} [Fintype ι] [Ring R] [Algebra ℝ R]

/-- A finite weighted sum of Lyapunov solutions solves the weighted equation. -/
theorem weighted_lyapunov (P X : ι → R) (θ : ι → ℝ) (F Ft : R)
    (hX : ∀ a, F * X a + X a * Ft = (-2 : ℝ) • P a) :
    F * channelWeighted X θ + channelWeighted X θ * Ft =
      (-2 : ℝ) • channelWeighted P θ := by
  calc
    _ = ∑ a, θ a • (F * X a + X a * Ft) := by
      simp only [channelWeighted, Finset.mul_sum, Finset.sum_mul,
        mul_smul_comm, smul_mul_assoc, smul_add, Finset.sum_add_distrib]
    _ = ∑ a, (-2 : ℝ) • (θ a • P a) := by
      apply Finset.sum_congr rfl
      intro a _
      rw [hX a, smul_comm (θ a) (-2 : ℝ)]
    _ = _ := by
      rw [channelWeighted, Finset.smul_sum]

/-- Uniqueness of the forward Lyapunov equation identifies the mean
matrix with the Gramian expansion, rather than assuming this expansion. -/
theorem gramian_mean_representation (P X : ι → R) (θ : ι → ℝ)
    (M F Ft : R)
    (hX : ∀ a, F * X a + X a * Ft = (-2 : ℝ) • P a)
    (hM : F * M + M * Ft = (-2 : ℝ) • channelWeighted P θ)
    (huniq : Function.Injective (fun H : R => F * H + H * Ft)) :
    M = channelWeighted X θ := by
  apply huniq
  exact hM.trans (weighted_lyapunov P X θ F Ft hX).symm

/-- The partition of unity follows from the sum equation and uniqueness.
The same lemma applies to the adjoint Lyapunov equation. -/
theorem gramian_partition (P X : ι → R) (F Ft : R)
    (hX : ∀ a, F * X a + X a * Ft = (-2 : ℝ) • P a)
    (hF : F + Ft = (-2 : ℝ) • (∑ a, P a))
    (huniq : Function.Injective (fun H : R => F * H + H * Ft)) :
    (∑ a, X a) = 1 := by
  have h := weighted_lyapunov P X (fun _ => 1) F Ft hX
  simp only [channelWeighted, one_smul] at h
  apply huniq
  change F * (∑ a, X a) + (∑ a, X a) * Ft = F * 1 + 1 * Ft
  rw [h, mul_one, one_mul, hF]

/-- Pairing the forward and adjoint Lyapunov equations yields the
two-family reciprocity identity. -/
theorem gramian_dual_pairing (τ : R →ₗ[ℝ] ℝ)
    (hcyc : ∀ A B : R, τ (A * B) = τ (B * A))
    (P X G : ι → R) (F Ft : R)
    (hX : ∀ a, F * X a + X a * Ft = (-2 : ℝ) • P a)
    (hG : ∀ a, Ft * G a + G a * F = (-2 : ℝ) • P a)
    (a b : ι) :
    τ (G a * P b) = τ (P a * X b) := by
  have h := trace_lyapunov_transfer τ hcyc (G a) F Ft (X b)
  rw [hX b, hG a] at h
  simp only [mul_smul_comm, smul_mul_assoc, map_smul, smul_eq_mul] at h
  linarith

/-- Momentum reversal S with S²=1 sends forward Gramians to adjoint
Gramians. Only the forward-to-adjoint conjugation of the drift is needed. -/
theorem gramian_reversal (P X G : ι → R) (F Ft S : R)
    (hS : S * S = 1)
    (hSF : S * F * S = Ft)
    (hSP : ∀ a, S * P a * S = P a)
    (hX : ∀ a, F * X a + X a * Ft = (-2 : ℝ) • P a)
    (hG : ∀ a, Ft * G a + G a * F = (-2 : ℝ) • P a)
    (huniq : Function.Injective (fun H : R => Ft * H + H * F))
    (a : ι) :
    G a = S * X a * S := by
  have hleft : Ft * S = S * F := by
    rw [← hSF, mul_assoc (S * F) S S, hS, mul_one]
  apply huniq
  change Ft * G a + G a * F =
    Ft * (S * X a * S) + (S * X a * S) * F
  rw [hG a]
  symm
  calc
    _ = (Ft * S) * X a * S + S * X a * (S * F) := by noncomm_ring
    _ = (S * F) * X a * S + S * X a * (Ft * S) := by rw [hleft]
    _ = S * (F * X a + X a * Ft) * S := by noncomm_ring
    _ = _ := by
      rw [hX a, mul_smul_comm, smul_mul_assoc, hSP a]

/-- A cyclic trace is unchanged by the reversal on a reversal-invariant
channel. -/
theorem trace_reversal_channel (τ : R →ₗ[ℝ] ℝ)
    (hcyc : ∀ A B : R, τ (A * B) = τ (B * A))
    (P X S : R) (hSP : S * P * S = P) :
    τ (P * (S * X * S)) = τ (P * X) := by
  calc
    _ = τ ((P * S * X) * S) := by congr 1; noncomm_ring
    _ = τ (S * (P * S * X)) := hcyc _ _
    _ = τ ((S * P * S) * X) := by congr 1; noncomm_ring
    _ = _ := by rw [hSP]

/-- The reciprocal conductance symmetry is a consequence of the two
Lyapunov equations, uniqueness and reversal, not an extra network axiom. -/
theorem gramian_reciprocity (τ : R →ₗ[ℝ] ℝ)
    (hcyc : ∀ A B : R, τ (A * B) = τ (B * A))
    (P X G : ι → R) (F Ft S : R)
    (hS : S * S = 1) (hSF : S * F * S = Ft)
    (hSP : ∀ a, S * P a * S = P a)
    (hX : ∀ a, F * X a + X a * Ft = (-2 : ℝ) • P a)
    (hG : ∀ a, Ft * G a + G a * F = (-2 : ℝ) • P a)
    (huniq : Function.Injective (fun H : R => Ft * H + H * F))
    (a b : ι) :
    τ (G a * P b) = τ (G b * P a) := by
  calc
    _ = τ (P a * X b) := gramian_dual_pairing τ hcyc P X G F Ft hX hG a b
    _ = τ (P a * G b) := by
      rw [gramian_reversal P X G F Ft S hS hSF hSP hX hG huniq b,
        trace_reversal_channel τ hcyc (P a) (X b) S (hSP a)]
    _ = _ := hcyc _ _

/-- The scalar mean representation required by the source marginal
is deduced from the same Lyapunov equations. -/
theorem gramian_scalar_mean (τ : R →ₗ[ℝ] ℝ)
    (hcyc : ∀ A B : R, τ (A * B) = τ (B * A))
    (P X G : ι → R) (θ : ι → ℝ) (M F Ft S : R)
    (hS : S * S = 1) (hSF : S * F * S = Ft)
    (hSP : ∀ a, S * P a * S = P a)
    (hX : ∀ a, F * X a + X a * Ft = (-2 : ℝ) • P a)
    (hG : ∀ a, Ft * G a + G a * F = (-2 : ℝ) • P a)
    (hM : F * M + M * Ft = (-2 : ℝ) • channelWeighted P θ)
    (huniqX : Function.Injective (fun H : R => F * H + H * Ft))
    (huniqG : Function.Injective (fun H : R => Ft * H + H * F))
    (a : ι) :
    τ (P a * M) = ∑ b, θ b * τ (G b * P a) := by
  rw [gramian_mean_representation P X θ M F Ft hX hM huniqX]
  simp only [channelWeighted, Finset.mul_sum, mul_smul_comm, map_sum,
    map_smul, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro b _
  rw [gramian_reversal P X G F Ft S hS hSF hSP hX hG huniqG b,
    hcyc (S * X b * S) (P a),
    trace_reversal_channel τ hcyc (P a) (X b) S (hSP a)]

/-- Source marginal with partition, reciprocity and mean representation
all removed as independent assumptions. The remaining finite Lyapunov
and reversal hypotheses are explicit. -/
theorem gramian_source_marginal_from_lyapunov (τ : R →ₗ[ℝ] ℝ)
    (hcyc : ∀ A B : R, τ (A * B) = τ (B * A))
    (P X G : ι → R) (θ : ι → ℝ) (M F Ft S : R)
    (hS : S * S = 1) (hSF : S * F * S = Ft)
    (hSP : ∀ a, S * P a * S = P a)
    (hX : ∀ a, F * X a + X a * Ft = (-2 : ℝ) • P a)
    (hG : ∀ a, Ft * G a + G a * F = (-2 : ℝ) • P a)
    (hM : F * M + M * Ft = (-2 : ℝ) • channelWeighted P θ)
    (hF : F + Ft = (-2 : ℝ) • (∑ a, P a))
    (huniqX : Function.Injective (fun H : R => F * H + H * Ft))
    (huniqG : Function.Injective (fun H : R => Ft * H + H * F))
    (a : ι) :
    (∑ b, (τ (G b * channelResidual P θ M a) +
      τ (G a * channelResidual P θ M b))) =
      ∑ b, (θ a - θ b)^2 * τ (G b * P a) := by
  have hFt : Ft + F = (-2 : ℝ) • (∑ a, P a) := by
    rw [add_comm Ft F, hF]
  exact gramian_source_marginal τ hcyc P G θ M F Ft hM hF hG
    (gramian_partition P G Ft F hG hFt huniqG)
    (gramian_reciprocity τ hcyc P X G F Ft S hS hSF hSP hX hG huniqG)
    (gramian_scalar_mean τ hcyc P X G θ M F Ft S hS hSF hSP hX hG hM
      huniqX huniqG) a

end
end PC631
