import PC631.ConcreteGramianSource
import PC631.ConcreteMeanStationarity

/-! Finite energy identity for the actual Gramian mean and positivity
of every microscopic source entry. In particular Eq. (5) of the
manuscript follows from the already proved finite source marginal.
This supplies the deterministic source bound but not the stochastic
covariance limit. -/

open InnerProductSpace NormedSpace MeasureTheory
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

theorem pc631_selfadjoint_shift (M : E →L[ℂ] E) (t : ℝ)
    (hM : star M=M) : star (M-t • (1:E →L[ℂ] E))=M-t • (1:E →L[ℂ] E) := by
  simp only [star_sub,star_smul,star_trivial,star_one,hM]

theorem pc631_rankOne_congruence (H : E →L[ℂ] E) (u : E) (c : ℝ)
    (hH : star H=H) :
    H*(c • rankOne ℂ u u)*H=c • rankOne ℂ (H u) (H u) := by
  have h (x : E) : inner ℂ u (H x)=inner ℂ (H u) x := by
    rw [← ContinuousLinearMap.adjoint_inner_left H x u,
      ← ContinuousLinearMap.star_eq_adjoint,hH]
  apply ContinuousLinearMap.ext
  intro x
  change H (c • rankOne ℂ u u (H x))=c • rankOne ℂ (H u) (H u) x
  simp only [rankOne_apply,h]
  change H ((c:ℂ) • (inner ℂ (H u) x • u))=
    (c:ℂ) • (inner ℂ (H u) x • H u)
  rw [map_smul,map_smul]

theorem pc631_trace_rankOne_right (A : E →L[ℂ] E) (u : E) (c : ℝ) :
    pc631_realTrace (A*(c • rankOne ℂ u u))=c*(channelFunctional u u A).re := by
  rw [pc631_realTrace_cyclic,pc631_realTrace_weightedProjector]

theorem pc631_trace_residual_quadratic (M A : E →L[ℂ] E) (u : E) (c t : ℝ)
    (hM : star M=M) :
    pc631_realTrace (A*((M-t • (1:E →L[ℂ] E))*(c • rankOne ℂ u u)*
      (M-t • (1:E →L[ℂ] E))))=
      c*(channelFunctional ((M-t • (1:E →L[ℂ] E)) u)
        ((M-t • (1:E →L[ℂ] E)) u) A).re := by
  rw [pc631_rankOne_congruence _ _ _ (pc631_selfadjoint_shift M t hM),
    pc631_trace_rankOne_right]

theorem pc631_trace_residual_norm [Nontrivial E] (M : E →L[ℂ] E) (u : E) (c t : ℝ)
    (hM : star M=M) :
    pc631_realTrace ((M-t • (1:E →L[ℂ] E))*(c • rankOne ℂ u u)*
      (M-t • (1:E →L[ℂ] E)))=c*‖(M-t • (1:E →L[ℂ] E)) u‖^2 := by
  have h := pc631_trace_residual_quadratic M 1 u c t hM
  rw [one_mul,channelFunctional_apply] at h
  change _=c*(inner ℂ ((M-t • (1:E →L[ℂ] E)) u)
    ((M-t • (1:E →L[ℂ] E)) u)).re at h
  rw [show (inner ℂ ((M-t • (1:E →L[ℂ] E)) u) ((M-t • (1:E →L[ℂ] E)) u)).re = ‖(M-t • (1:E →L[ℂ] E)) u‖^2 from inner_self_eq_norm_sq (𝕜 := ℂ) _] at h
  exact h

theorem pc631_trace_gramian_source_nonneg [Nontrivial E]
    (M F : E →L[ℂ] E) (u v : E) (c d t : ℝ)
    (hM : star M=M) (hF : ‖exp F‖<1) (hc : 0≤c) (hd : 0≤d) :
    0≤pc631_realTrace (channelGramian F v d*
      ((M-t • (1:E →L[ℂ] E))*(c • rankOne ℂ u u)*(M-t • (1:E →L[ℂ] E)))) := by
  rw [pc631_trace_residual_quadratic M _ u c t hM,
    channelGramian_quadratic F _ v d hF]
  exact mul_nonneg hc (mul_nonneg (mul_nonneg (by norm_num) hd)
    (integral_nonneg (fun x => sq_nonneg _)))

theorem pc631_trace_gramian_row {ι : Type*} [Fintype ι]
    (P G : ι → E →L[ℂ] E) (θ : ι → ℝ) (M : E →L[ℂ] E)
    (hGsum : (∑ b,G b)=1) (a : ι) :
    (∑ b,pc631_realTrace (G b*channelResidual P θ M a))=
      pc631_realTrace (channelResidual P θ M a) :=
  gramian_source_row pc631_realTrace P G θ M hGsum a

end Abstract

theorem source_marginal_total_energy {ι : Type*} [Fintype ι]
    (g q : ι → ι → ℝ) (f r : ι → ℝ)
    (hrow : ∀ a,(∑ b,q a b)=r a)
    (hmarg : ∀ a,(∑ b,(q a b+q b a))=∑ b,(f a-f b)^2*g a b) :
    (∑ a,r a)=networkEnergy g f := by
  have hs : (∑ a,∑ b,(q a b+q b a))=2*(∑ a,r a) := by
    simp only [Finset.sum_add_distrib]
    rw [show (∑ a,∑ b,q b a)=(∑ a,∑ b,q a b) from Finset.sum_comm]
    simp_rw [hrow]
    ring
  have he : (∑ a,∑ b,(f a-f b)^2*g a b)=2*(∑ a,r a) := by
    simpa only [hmarg] using hs
  unfold networkEnergy
  have hcomm : (∑ a,∑ b,g a b*(f a-f b)^2)=(∑ a,∑ b,(f a-f b)^2*g a b) := by
    simp only [mul_comm]
  rw [hcomm,he]
  ring

def concreteResidualVector (n : ℕ) (θ : Fin (n+2) → ℝ) (a : Fin (n+2)) :
    ChainEnergySpace (n+1) :=
  (concreteGramianMean n θ-θ a • (1:ConcreteChannelOperator n)) (chainPhysicalChannel n a.val)

theorem concreteGramianSource_nonneg (n : ℕ) (θ : Fin (n+2) → ℝ) (a b : Fin (n+2)) :
    0≤concreteGramianSource n θ a b := by
  exact pc631_trace_gramian_source_nonneg (concreteGramianMean n θ)
    (star (concreteMatchedGenerator (n+1)))
    (chainPhysicalChannel n a.val) (chainPhysicalChannel n b.val)
    (chainPhysicalWeight n a.val) (chainPhysicalWeight n b.val) (θ a)
    (concreteGramianMean_selfadjoint n θ)
    (adjoint_exp_contraction _ (concreteMatchedGenerator_exp_contraction (n+1)))
    (chainPhysicalWeight_pos n a.val).le (chainPhysicalWeight_pos n b.val).le

theorem concreteGramianSource_row_norm (n : ℕ) (θ : Fin (n+2) → ℝ) (a : Fin (n+2)) :
    (∑ b,concreteGramianSource n θ a b)=
      chainPhysicalWeight n a.val*‖concreteResidualVector n θ a‖^2 := by
  calc
    _ = concreteRealTrace n (channelResidual (concreteWeightedProjector n) θ
        (concreteGramianMean n θ) a) :=
      pc631_trace_gramian_row (concreteWeightedProjector n) (concreteAdjointGramian n)
        θ (concreteGramianMean n θ) (concreteAdjointGramian_partition n) a
    _ = _ := pc631_trace_residual_norm (concreteGramianMean n θ)
      (chainPhysicalChannel n a.val) (chainPhysicalWeight n a.val) (θ a)
      (concreteGramianMean_selfadjoint n θ)

theorem concreteGramianResidual_energy (n : ℕ) (θ : Fin (n+2) → ℝ) :
    (∑ a : Fin (n+2),chainPhysicalWeight n a.val*‖concreteResidualVector n θ a‖^2)=
      networkEnergy (physicalGridConductance (n+1)) θ := by
  apply source_marginal_total_energy _ (concreteGramianSource n θ)
  · exact concreteGramianSource_row_norm n θ
  · intro a
    simpa only [physicalGridConductance,Nat.add_sub_cancel] using concreteGramianSource_marginal n θ a

theorem concreteGramianResidual_bound (n : ℕ) (θ : Fin (n+2) → ℝ) (a : Fin (n+2)) :
    chainPhysicalWeight n a.val*‖concreteResidualVector n θ a‖^2≤
      networkEnergy (physicalGridConductance (n+1)) θ := by
  rw [← concreteGramianResidual_energy]
  exact Finset.single_le_sum
    (f := fun b : Fin (n+2) => chainPhysicalWeight n b.val*‖concreteResidualVector n θ b‖^2)
    (fun b _ => mul_nonneg (chainPhysicalWeight_pos n b.val).le (sq_nonneg _))
    (Finset.mem_univ a)

end
end PC631
