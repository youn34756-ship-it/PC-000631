import PC631.ConcreteGramianMean
import PC631.GramianMarginal

/-!
# Actual trace and reciprocal source marginal

The finite complexified energy space has an ordinary real-part trace.
The dual Lyapunov pairing and the already verified symmetry of the
actual conductances supply the adjoint scalar identities. This avoids
introducing momentum reversal as an additional hypothesis.
-/

open InnerProductSpace NormedSpace
open scoped BigOperators ComplexInnerProductSpace

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 2000
set_option backward.isDefEq.respectTransparency false

namespace PC631
noncomputable section

section Abstract

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] [FiniteDimensional ℂ E]

def pc631_realTrace : (E →L[ℂ] E) →ₗ[ℝ] ℝ where
  toFun A := (LinearMap.trace ℂ E A.toLinearMap).re
  map_add' A B := by
    rw [ContinuousLinearMap.toLinearMap_add,map_add,Complex.add_re]
  map_smul' c A := by
    change (LinearMap.trace ℂ E (c • A).toLinearMap).re =
      c*(LinearMap.trace ℂ E A.toLinearMap).re
    rw [ContinuousLinearMap.toLinearMap_smul]
    have he : c • A.toLinearMap=(c:ℂ) • A.toLinearMap := by
      ext x
      rfl
    rw [he,map_smul,smul_eq_mul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

theorem pc631_realTrace_cyclic (A B : E →L[ℂ] E) :
    pc631_realTrace (A*B)=pc631_realTrace (B*A) := by
  change (LinearMap.trace ℂ E (A*B).toLinearMap).re =
    (LinearMap.trace ℂ E (B*A).toLinearMap).re
  rw [ContinuousLinearMap.toLinearMap_mul,ContinuousLinearMap.toLinearMap_mul,
    LinearMap.trace_mul_comm]

theorem pc631_realTrace_mul_rankOne (A : E →L[ℂ] E) (u : E) :
    pc631_realTrace (A*rankOne ℂ u u)=(channelFunctional u u A).re := by
  have he : A*rankOne ℂ u u=rankOne ℂ (A u) u := by
    apply ContinuousLinearMap.ext
    intro x
    change A (rankOne ℂ u u x)=rankOne ℂ (A u) u x
    rw [rankOne_apply,rankOne_apply,map_smul]
  rw [he]
  change (LinearMap.trace ℂ E (rankOne ℂ (A u) u).toLinearMap).re = _
  rw [toLinearMap_rankOne,LinearMap.trace_smulRight]
  rfl

theorem pc631_realTrace_weightedProjector (A : E →L[ℂ] E) (u : E) (c : ℝ) :
    pc631_realTrace ((c • rankOne ℂ u u)*A)=c*(channelFunctional u u A).re := by
  rw [pc631_realTrace_cyclic, mul_smul_comm,map_smul,smul_eq_mul,
    pc631_realTrace_mul_rankOne]

end Abstract

def concreteRealTrace (n : ℕ) : ConcreteChannelOperator n →ₗ[ℝ] ℝ :=
  pc631_realTrace

theorem concreteRealTrace_cyclic (n : ℕ) (A B : ConcreteChannelOperator n) :
    concreteRealTrace n (A*B)=concreteRealTrace n (B*A) :=
  pc631_realTrace_cyclic A B

theorem concreteTrace_projector_forward (n : ℕ) (a b : Fin (n+2)) :
    concreteRealTrace n (concreteWeightedProjector n a*concreteForwardGramian n b)=
      concretePhysicalConductance n a.val b.val :=
  pc631_realTrace_weightedProjector (concreteForwardGramian n b)
    (chainPhysicalChannel n a.val) (chainPhysicalWeight n a.val)

theorem concreteTrace_adjoint_projector (n : ℕ) (a b : Fin (n+2)) :
    concreteRealTrace n (concreteAdjointGramian n b*concreteWeightedProjector n a)=
      concretePhysicalConductance n a.val b.val := by
  calc
    _ = concreteRealTrace n (concreteWeightedProjector n b*concreteForwardGramian n a) :=
      gramian_dual_pairing (concreteRealTrace n) (concreteRealTrace_cyclic n)
        (concreteWeightedProjector n) (concreteForwardGramian n) (concreteAdjointGramian n)
        (concreteMatchedGenerator (n+1)) (star (concreteMatchedGenerator (n+1)))
        (concreteForwardGramian_lyapunov n) (concreteAdjointGramian_lyapunov n) b a
    _ = concretePhysicalConductance n b.val a.val := concreteTrace_projector_forward n b a
    _ = _ := concretePhysicalConductance_symm n b.val a.val
      (by have := b.isLt; omega) (by have := a.isLt; omega)

theorem concreteTrace_adjoint_reciprocal (n : ℕ) (a b : Fin (n+2)) :
    concreteRealTrace n (concreteAdjointGramian n a*concreteWeightedProjector n b)=
    concreteRealTrace n (concreteAdjointGramian n b*concreteWeightedProjector n a) := by
  rw [concreteTrace_adjoint_projector,concreteTrace_adjoint_projector]
  exact concretePhysicalConductance_symm n b.val a.val
    (by have := b.isLt; omega) (by have := a.isLt; omega)

theorem concreteTrace_mean (n : ℕ) (θ : Fin (n+2) → ℝ) (a : Fin (n+2)) :
    concreteRealTrace n (concreteWeightedProjector n a*concreteGramianMean n θ)=
      ∑ b,θ b*concreteRealTrace n (concreteAdjointGramian n b*concreteWeightedProjector n a) := by
  unfold concreteGramianMean
  simp only [Finset.mul_sum,mul_smul_comm,map_sum,map_smul,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro b _
  rw [concreteTrace_projector_forward,concreteTrace_adjoint_projector]

def concreteGramianSource (n : ℕ) (θ : Fin (n+2) → ℝ) (a b : Fin (n+2)) : ℝ :=
  concreteRealTrace n (concreteAdjointGramian n b*
    channelResidual (concreteWeightedProjector n) θ (concreteGramianMean n θ) a)

/-- Exact source marginal for the actual finite channel system. -/
theorem concreteGramianSource_marginal (n : ℕ) (θ : Fin (n+2) → ℝ) (a : Fin (n+2)) :
    (∑ b,concreteGramianSource n θ a b+concreteGramianSource n θ b a)=
      ∑ b,(θ a-θ b)^2*concretePhysicalConductance n a.val b.val := by
  have hm := gramian_source_marginal (concreteRealTrace n) (concreteRealTrace_cyclic n)
    (concreteWeightedProjector n) (concreteAdjointGramian n) θ (concreteGramianMean n θ)
    (concreteMatchedGenerator (n+1)) (star (concreteMatchedGenerator (n+1)))
    (concreteGramianMean_lyapunov n θ) (concreteGenerator_adjoint_sum n)
    (concreteAdjointGramian_lyapunov n) (concreteAdjointGramian_partition n)
    (concreteTrace_adjoint_reciprocal n) (concreteTrace_mean n θ) a
  simp_rw [concreteTrace_adjoint_projector] at hm
  exact hm

end
end PC631
