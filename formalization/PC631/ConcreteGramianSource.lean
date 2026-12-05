import PC631.ConcreteGramianMean
import PC631.GramianMarginal
import PC631.PhysicalSourceLimit

/-!
# Actual trace and reciprocal source marginal

The finite complexified energy space has an ordinary real-part trace.
The dual Lyapunov pairing and the already verified symmetry of the
actual conductances supply the adjoint scalar identities. This avoids
introducing momentum reversal as an additional hypothesis.
-/

open InnerProductSpace NormedSpace MeasureTheory Filter Set
open scoped BigOperators ComplexInnerProductSpace Topology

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


/-- Keep the real algebra synthesis on the abstract Hilbert space,
rather than repeatedly unfolding the concrete stretch subtype. -/
theorem pc631_trace_dual_pairing {ι : Type*} [Fintype ι]
    (P X G : ι → E →L[ℂ] E) (F Ft : E →L[ℂ] E)
    (hX : ∀ a,F*X a+X a*Ft=(-2:ℝ) • P a)
    (hG : ∀ a,Ft*G a+G a*F=(-2:ℝ) • P a) (a b : ι) :
    pc631_realTrace (G a*P b)=pc631_realTrace (P a*X b) :=
  gramian_dual_pairing pc631_realTrace pc631_realTrace_cyclic P X G F Ft hX hG a b

theorem pc631_trace_source_marginal {ι : Type*} [Fintype ι]
    (P G : ι → E →L[ℂ] E) (θ : ι → ℝ) (M F Ft : E →L[ℂ] E)
    (hM : F*M+M*Ft=(-2:ℝ) • channelWeighted P θ)
    (hF : F+Ft=(-2:ℝ) • (∑ a,P a))
    (hG : ∀ b,Ft*G b+G b*F=(-2:ℝ) • P b)
    (hGsum : (∑ b,G b)=1)
    (hsym : ∀ a b,pc631_realTrace (G a*P b)=pc631_realTrace (G b*P a))
    (hmean : ∀ a,pc631_realTrace (P a*M)=∑ b,θ b*pc631_realTrace (G b*P a))
    (a : ι) :
    (∑ b : ι,(pc631_realTrace (G b*channelResidual P θ M a)+
      pc631_realTrace (G a*channelResidual P θ M b)))=
      ∑ b : ι,(θ a-θ b)^2*pc631_realTrace (G b*P a) :=
  gramian_source_marginal pc631_realTrace pc631_realTrace_cyclic
    P G θ M F Ft hM hF hG hGsum hsym hmean a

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
      pc631_trace_dual_pairing (concreteWeightedProjector n) (concreteForwardGramian n) (concreteAdjointGramian n)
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
    (∑ b : Fin (n+2),(concreteGramianSource n θ a b+concreteGramianSource n θ b a))=
      ∑ b : Fin (n+2),(θ a-θ b)^2*concretePhysicalConductance n a.val b.val := by
  have hm := pc631_trace_source_marginal (concreteWeightedProjector n) (concreteAdjointGramian n) θ (concreteGramianMean n θ)
    (concreteMatchedGenerator (n+1)) (star (concreteMatchedGenerator (n+1)))
    (concreteGramianMean_lyapunov n θ) (concreteGenerator_adjoint_sum n)
    (concreteAdjointGramian_lyapunov n) (concreteAdjointGramian_partition n)
    (concreteTrace_adjoint_reciprocal n) (concreteTrace_mean n θ) a
  change (∑ b : Fin (n+2),(concreteGramianSource n θ a b+concreteGramianSource n θ b a)) =
    ∑ b : Fin (n+2),(θ a-θ b)^2*concreteRealTrace n
      (concreteAdjointGramian n b*concreteWeightedProjector n a) at hm
  simp_rw [concreteTrace_adjoint_projector] at hm
  exact hm


/-- The scaled symmetrized microscopic source row, with the precise
interior floor-cell convention and the full set of bath and bond
channels in the sum. -/
def canonicalConcreteGramianSourceRow (n : ℕ) (x : ℝ) : ℝ :=
  if hx : x∈Set.Ioo (0:ℝ) 1 then
    let a : Fin (n+2) := ⟨conductanceFloor (n+1) x,
      lt_trans (conductanceFloor_lt_mesh (n+1) x (by omega) hx.1.le hx.2) (by omega)⟩
    let θ : Fin (n+2) → ℝ := fun b => canonicalPhysicalGridTemperature n b.val
    ((n+1:ℕ):ℝ)*Real.sqrt ((n+1:ℕ):ℝ)*
      (∑ b : Fin (n+2),(concreteGramianSource n θ a b+concreteGramianSource n θ b a))
  else 0

theorem canonicalConcreteGramianSourceRow_eq (n : ℕ) (x : ℝ)
    (hx : x∈Set.Ioo (0:ℝ) 1) :
    canonicalConcreteGramianSourceRow n x=
      physicalFullRowDensity (n+1) (canonicalPhysicalGridTemperature n) x := by
  unfold canonicalConcreteGramianSourceRow
  rw [dif_pos hx]
  dsimp only
  rw [concreteGramianSource_marginal]
  unfold physicalFullRowDensity
  congr 1
  let f := canonicalPhysicalGridTemperature n
  let a := conductanceFloor (n+1) x
  change (∑ b : Fin (n+2),(f a-f b.val)^2*concretePhysicalConductance n a b.val)=
    ∑ b ∈ Finset.range (n+1+1),concreteEdgeEnergy (n+1) f a b
  rw [pc631_sum_fin_eq_range (n+2) (fun b => (f a-f b)^2*concretePhysicalConductance n a b)]
  apply Finset.sum_congr rfl
  intro b _
  unfold concreteEdgeEnergy
  rw [Nat.add_sub_cancel]
  ring

/-- A full source marginal limit with no externally supplied network
or continuum source assumptions, for the canonical self-consistent
finite first moment. This is not yet the stochastic fourth moment. -/
theorem canonicalConcreteGramianSourceRow_L1_limit :
    Filter.Tendsto (fun n => ∫ x in Set.Ioo (0:ℝ) 1,
      |canonicalConcreteGramianSourceRow n x-physicalSourceDensity x|)
      Filter.atTop (𝓝 0) := by
  apply Filter.Tendsto.congr' _ canonicalPhysicalFullRowDensity_limit
  apply Filter.Eventually.of_forall
  intro n
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  rw [canonicalConcreteGramianSourceRow_eq n x hx]

end
end PC631
