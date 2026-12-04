import PC631.GramianIdentities
import PC631.NetworkVariation

/-! Exact finite Poisson lift (Eq. (20)).
Here R_a is the unweighted projection u_a u_aᵀ. Internal weights are
2γ and boundary f values vanish. F is the bare drift (bath damping
included), and Fd is the deterministically damped drift. The matrix
sandwich identity is proved for actual rank-one matrices. Physical
construction of the Gramians and the continuum corrector convergence
are separate obligations. -/

open scoped BigOperators Matrix

namespace PC631
noncomputable section

theorem rankOne_sandwich {d : Type*} [Fintype d]
    (u : d → ℝ) (H : Matrix d d ℝ) :
    Matrix.vecMulVec u u * H * Matrix.vecMulVec u u =
      Matrix.trace (Matrix.vecMulVec u u * H) • Matrix.vecMulVec u u := by
  calc
    _ = Matrix.vecMulVec u (u ᵥ* H) * Matrix.vecMulVec u u := by
      rw [Matrix.vecMulVec_mul]
    _ = ((u ᵥ* H) ⬝ᵥ u) • Matrix.vecMulVec u u := by
      rw [Matrix.vecMulVec_mul_vecMulVec, Matrix.vecMulVec_smul]
    _ = _ := by rw [Matrix.vecMulVec_mul, Matrix.trace_vecMulVec, dotProduct_comm]

section Algebra
variable {ι R : Type*} [Fintype ι] [Ring R] [Algebra ℝ R]

def exchangeAdjoint (F Ft : R) (P : ι → R) (internal : Finset ι)
    (γ : ℝ) (H : R) : R :=
  Ft*H + H*F + γ • ∑ a ∈ internal,
    ((1-2*P a)*H*(1-2*P a)-H)

theorem exchangeAdjoint_smul (F Ft : R) (P : ι → R)
    (internal : Finset ι) (γ r : ℝ) (H : R) :
    exchangeAdjoint F Ft P internal γ (r • H) =
      r • exchangeAdjoint F Ft P internal γ H := by
  unfold exchangeAdjoint
  simp only [mul_smul_comm, smul_mul_assoc, ← smul_sub, ← Finset.smul_sum,
    smul_add]
  rw [smul_comm γ r]

/-- Expanding a swap produces the deterministic damping and the
sandwich reinjection, with the coefficient 4γ. -/
theorem exchangeAdjoint_damped (F Ft : R) (P : ι → R)
    (internal : Finset ι) (γ : ℝ) (H : R) :
    exchangeAdjoint F Ft P internal γ H =
      (Ft-(2*γ) • ∑ a ∈ internal, P a)*H +
      H*(F-(2*γ) • ∑ a ∈ internal, P a) +
      (4*γ) • ∑ a ∈ internal, P a*H*P a := by
  unfold exchangeAdjoint
  have hex (a : ι) :
      (1-2*P a)*H*(1-2*P a)-H =
      (-2 : ℝ) • (P a*H + H*P a) + (4 : ℝ) • (P a*H*P a) := by
    rw [exchange_conjugation]
    simp only [Algebra.smul_def, map_ofNat, map_neg]
  have hsum : (∑ a ∈ internal, ((1-2*P a)*H*(1-2*P a)-H)) =
      (-2 : ℝ) • ((∑ a ∈ internal, P a)*H + H*(∑ a ∈ internal, P a)) +
        (4 : ℝ) • ∑ a ∈ internal, P a*H*P a := by
    simp_rw [hex]
    rw [Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum,
      Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  rw [hsum]
  simp only [smul_add, smul_smul, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm]
  module

/-- The scalar weight of the Gramian sandwich is exactly the reciprocal
network row, by trace linearity and the partition of unity. -/
theorem gramian_row_laplacian (τ : R →ₗ[ℝ] ℝ) (P G : ι → R)
    (c f : ι → ℝ) (hpart : ∑ b, G b = 1)
    (hunit : ∀ a, τ (P a) = 1) (a : ι) :
    networkLaplacian (fun a b => c a * τ (P a * G b)) f a =
      c a * (f a - τ (P a * channelWeighted G f)) := by
  have hmass : ∑ b, τ (P a * G b) = 1 := by
    calc
      _ = τ (P a * (∑ b, G b)) := by simp only [Finset.mul_sum, map_sum]
      _ = _ := by rw [hpart, mul_one, hunit]
  have hf : τ (P a * channelWeighted G f) =
      ∑ b, f b * τ (P a * G b) := by
    simp only [channelWeighted, Finset.mul_sum, mul_smul_comm, map_sum,
      map_smul, smul_eq_mul]
  rw [hf, networkLaplacian]
  calc
    _ = c a * ∑ b, (f a * τ (P a*G b) - f b*τ (P a*G b)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b _
      ring
    _ = _ := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hmass, mul_one]

/-- Exact Gramian lift of the network Laplacian. This is the unscaled
first identity in Eq. (20), with the row coefficient derived above. -/
theorem gramian_adjoint_lift (τ : R →ₗ[ℝ] ℝ) (P G : ι → R)
    (F Ft : R) (internal : Finset ι) (γ : ℝ) (c f : ι → ℝ)
    (hpart : ∑ b, G b = 1)
    (hunit : ∀ a, τ (P a) = 1)
    (hsand : ∀ a H, P a*H*P a = τ (P a*H) • P a)
    (hc : ∀ a ∈ internal, c a = 2*γ)
    (hboundary : ∀ a ∉ internal, f a = 0)
    (hG : ∀ a,
      (Ft-(2*γ) • ∑ i ∈ internal, P i)*G a +
        G a*(F-(2*γ) • ∑ i ∈ internal, P i) =
        (-2 : ℝ) • (c a • P a)) :
    exchangeAdjoint F Ft P internal γ (channelWeighted G f) =
      (-2 : ℝ) • ∑ a ∈ internal,
        networkLaplacian (fun a b => c a*τ (P a*G b)) f a • P a := by
  classical
  let H := channelWeighted G f
  have hlyap := weighted_lyapunov (fun a => c a • P a) G f
    (Ft-(2*γ) • ∑ i ∈ internal, P i)
    (F-(2*γ) • ∑ i ∈ internal, P i) hG
  have hweight : channelWeighted (fun a => c a • P a) f =
      ∑ a ∈ internal, ((2*γ)*f a) • P a := by
    unfold channelWeighted
    calc
      _ = ∑ a ∈ internal, f a • (c a • P a) := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro a _ ha
        simp [hboundary a ha]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro a ha
        rw [hc a ha, smul_smul, mul_comm (f a)]
  rw [exchangeAdjoint_damped, hlyap, hweight]
  simp only [hsand, gramian_row_laplacian τ P G c f hpart hunit]
  rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  rw [hc a ha]
  simp only [smul_smul]
  module

/-- The scaled lift in Eq. (20). Here scale=N^(3/2), rootN=√N.
The exact finite Poisson equation is the only forcing premise. -/
theorem poisson_adjoint_corrector (τ : R →ₗ[ℝ] ℝ) (P G : ι → R)
    (F Ft : R) (internal : Finset ι) (γ scale rootN : ℝ)
    (c f h : ι → ℝ) (hscale : scale ≠ 0) (hroot : rootN ≠ 0)
    (hpart : ∑ b, G b = 1)
    (hunit : ∀ a, τ (P a) = 1)
    (hsand : ∀ a H, P a*H*P a = τ (P a*H) • P a)
    (hc : ∀ a ∈ internal, c a = 2*γ)
    (hboundary : ∀ a ∉ internal, f a = 0)
    (hG : ∀ a,
      (Ft-(2*γ) • ∑ i ∈ internal, P i)*G a +
        G a*(F-(2*γ) • ∑ i ∈ internal, P i) =
        (-2 : ℝ) • (c a • P a))
    (hpoisson : ∀ a ∈ internal,
      scale * networkLaplacian (fun a b => c a*τ (P a*G b)) f a = h a) :
    scale • exchangeAdjoint F Ft P internal γ
      ((1/(2*rootN)) • channelWeighted G f) =
        -(1/rootN) • (∑ a ∈ internal, h a • P a) := by
  rw [exchangeAdjoint_smul,
    gramian_adjoint_lift τ P G F Ft internal γ c f hpart hunit hsand hc
      hboundary hG]
  simp only [smul_smul, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  have he := hpoisson a ha
  congr 1
  rw [← he]
  field_simp <;> ring

end Algebra
end
end PC631
