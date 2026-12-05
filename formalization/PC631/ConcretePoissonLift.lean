import PC631.ConcreteGramianSource
import PC631.ConcreteMeanStationarity
import PC631.ConcretePoissonExistence

/-! The actual adjoint Gramian lift of the finite Poisson equation.
The sandwich identity is restricted to the self-adjoint lifted
observable; the real-part trace is not used as a sandwich identity
for arbitrary complex operators. -/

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
  [CompleteSpace E] [Nontrivial E]

theorem pc631_adjoint_lift_of_sandwich {ι : Type*} [Fintype ι]
    (F Ft H : E →L[ℂ] E) (P : ι → E →L[ℂ] E) (I : Finset ι)
    (f q ell : ι → ℝ)
    (hH : Ft*H+H*F=(-4:ℝ) • ∑ a ∈ I,f a • P a)
    (hsand : ∀ a∈I,P a*H*P a=q a • P a)
    (hell : ∀ a∈I,ell a=2*(f a-q a)) :
    exchangeAdjoint (F+(2:ℝ) • ∑ a ∈ I,P a)
      (Ft+(2:ℝ) • ∑ a ∈ I,P a) P I 1 H=
      (-2:ℝ) • ∑ a ∈ I,ell a • P a := by
  have hsum : (∑ a ∈ I,P a*H*P a)=∑ a ∈ I,q a • P a :=
    Finset.sum_congr rfl hsand
  rw [exchangeAdjoint_damped]
  simp only [mul_one,add_sub_cancel_right]
  rw [hsum,hH]
  simp only [Finset.smul_sum,smul_smul]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a ha
  rw [← add_smul,hell a ha]
  congr 1
  ring

theorem pc631_weighted_gramians_zero_boundary {ι : Type*} [Fintype ι]
    (P Q : ι → E →L[ℂ] E) (I : Finset ι) (f : ι → ℝ)
    (hboundary : ∀ a∉I,f a=0) (hP : ∀ a∈I,P a=(2:ℝ) • Q a) :
    (∑ a,f a • P a)=(2:ℝ) • ∑ a ∈ I,f a • Q a := by
  classical
  calc
    _ = ∑ a ∈ I,f a • P a := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro a _ ha
      rw [hboundary a ha,zero_smul]
    _ = _ := by
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro a ha
      rw [hP a ha,smul_comm]

theorem pc631_double_negative_smul (H : E →L[ℂ] E) :
    (-2:ℝ) • ((2:ℝ) • H)=(-4:ℝ) • H := by
  rw [smul_smul]
  norm_num

end Abstract

section Trace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] [FiniteDimensional ℂ E]

theorem pc631_trace_projector_right (A : E →L[ℂ] E) (u : E) (c : ℝ) :
    pc631_realTrace (A*(c • rankOne ℂ u u))=c*(channelFunctional u u A).re := by
  rw [pc631_realTrace_cyclic,pc631_realTrace_weightedProjector]

end Trace

def concreteAdjointWeighted (n : ℕ) (f : Fin (n+2) → ℝ) : ConcreteChannelOperator n :=
  ∑ b,f b • concreteAdjointGramian n b

theorem concreteAdjointWeighted_selfadjoint (n : ℕ) (f : Fin (n+2) → ℝ) :
    star (concreteAdjointWeighted n f)=concreteAdjointWeighted n f :=
  pc631_gramian_weighted_selfadjoint (star (concreteMatchedGenerator (n+1)))
    (fun a : Fin (n+2) => chainPhysicalChannel n a.val)
    (fun a => chainPhysicalWeight n a.val) f
    (adjoint_exp_contraction _ (concreteMatchedGenerator_exp_contraction (n+1)))

theorem concreteAdjointWeighted_lyapunov (n : ℕ) (f : Fin (n+2) → ℝ) :
    star (concreteMatchedGenerator (n+1))*concreteAdjointWeighted n f+
      concreteAdjointWeighted n f*concreteMatchedGenerator (n+1)=
      (-2:ℝ) • (∑ b,f b • concreteWeightedProjector n b) := by
  have h := pc631_weighted_gramians_lyapunov (star (concreteMatchedGenerator (n+1)))
    (fun a : Fin (n+2) => chainPhysicalChannel n a.val)
    (fun a => chainPhysicalWeight n a.val) f
    (adjoint_exp_contraction _ (concreteMatchedGenerator_exp_contraction (n+1)))
  rw [star_star] at h
  change star (concreteMatchedGenerator (n+1))*concreteAdjointWeighted n f+
    concreteAdjointWeighted n f*concreteMatchedGenerator (n+1)=
    (-2:ℝ) • (∑ b,f b • concreteWeightedProjector n b) at h
  exact h

theorem concreteAdjointChannel_scalar (n : ℕ) (a b : Fin (n+2)) :
    chainPhysicalWeight n a.val*
      (channelFunctional (chainPhysicalChannel n a.val) (chainPhysicalChannel n a.val)
        (concreteAdjointGramian n b)).re=concretePhysicalConductance n a.val b.val := by
  have ht := pc631_trace_projector_right (concreteAdjointGramian n b)
    (chainPhysicalChannel n a.val) (chainPhysicalWeight n a.val)
  change concreteRealTrace n (concreteAdjointGramian n b*concreteWeightedProjector n a)=_ at ht
  exact ht.symm.trans (concreteTrace_adjoint_projector n a b)

theorem concreteAdjointWeighted_scalar (n : ℕ) (f : Fin (n+2) → ℝ) (a : Fin (n+2)) :
    chainPhysicalWeight n a.val*
      (channelFunctional (chainPhysicalChannel n a.val) (chainPhysicalChannel n a.val)
        (concreteAdjointWeighted n f)).re=
      ∑ b,f b*concretePhysicalConductance n a.val b.val := by
  unfold concreteAdjointWeighted
  rw [pc631_channelFunctional_weighted_re,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [← concreteAdjointChannel_scalar n a b]
  ring

theorem concreteAdjointWeighted_row (n : ℕ) (f : Fin (n+2) → ℝ) (a : Fin (n+2)) :
    networkLaplacian (physicalGridConductance (n+1)) f a=
      chainPhysicalWeight n a.val*(f a-
        (channelFunctional (chainPhysicalChannel n a.val) (chainPhysicalChannel n a.val)
          (concreteAdjointWeighted n f)).re) := by
  unfold networkLaplacian physicalGridConductance
  simp only [Nat.add_sub_cancel]
  calc
    _ = f a*(∑ b : Fin (n+2),concretePhysicalConductance n a.val b.val)-
      ∑ b,f b*concretePhysicalConductance n a.val b.val := by
      rw [Finset.mul_sum,← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro b _
      ring
    _ = _ := by
      rw [concretePhysicalConductance_row_sum,← concreteAdjointWeighted_scalar]
      ring

theorem concreteAdjointWeighted_lift (n : ℕ) (f : Fin (n+2) → ℝ)
    (hboundary : ∀ a∉concreteInternalChannels n,f a=0) :
    exchangeAdjoint (concreteBareGenerator n) (star (concreteBareGenerator n))
      (concreteUnitProjector n) (concreteInternalChannels n) 1
      (concreteAdjointWeighted n f)=
      (-2:ℝ) • ∑ a ∈ concreteInternalChannels n,
        networkLaplacian (physicalGridConductance (n+1)) f a • concreteUnitProjector n a := by
  let F := concreteMatchedGenerator (n+1)
  let H := concreteAdjointWeighted n f
  let P := concreteUnitProjector n
  let I := concreteInternalChannels n
  let q : Fin (n+2) → ℝ := fun a =>
    (channelFunctional (chainPhysicalChannel n a.val) (chainPhysicalChannel n a.val) H).re
  have hself : star H=H := concreteAdjointWeighted_selfadjoint n f
  have hsand (a : Fin (n+2)) (ha : a∈I) : P a*H*P a=q a • P a :=
    pc631_rankOne_sandwich_selfadjoint (chainPhysicalChannel n a.val) H hself
  have hweight := pc631_weighted_gramians_zero_boundary (concreteWeightedProjector n)
    P I f hboundary (concreteWeightedProjector_internal n)
  have hlyap := concreteAdjointWeighted_lyapunov n f
  change star F*H+H*F=(-2:ℝ) • (∑ b,f b • concreteWeightedProjector n b) at hlyap
  rw [hweight] at hlyap
  have hlyap' : star F*H+H*F=(-4:ℝ) • ∑ a ∈ I,f a • P a := by
    rw [hlyap]
    exact pc631_double_negative_smul (∑ a ∈ I,f a • P a)
  have hell (a : Fin (n+2)) (ha : a∈I) :
      networkLaplacian (physicalGridConductance (n+1)) f a=2*(f a-q a) := by
    have hi := (Finset.mem_filter.mp ha).2
    rw [concreteAdjointWeighted_row]
    have hw : chainPhysicalWeight n a.val=2 := by
      unfold chainPhysicalWeight
      rw [if_neg (by omega : ¬(a.val=0 ∨ a.val=n+1))]
    rw [hw]
  rw [concreteBareGenerator_adjoint,concreteBareGenerator]
  exact pc631_adjoint_lift_of_sandwich F (star F) H P I f q
    (networkLaplacian (physicalGridConductance (n+1)) f) hlyap' hsand hell


theorem pc631_scaled_lift {ι R : Type*} [Fintype ι] [Ring R] [Algebra ℝ R]
    (F Ft H : R) (P : ι → R) (I : Finset ι) (ell h : ι → ℝ)
    (s r : ℝ) (hs : s≠0) (hr : r≠0)
    (hH : exchangeAdjoint F Ft P I 1 H=(-2:ℝ) • ∑ a ∈ I,ell a • P a)
    (hpoisson : ∀ a∈I,s*ell a=h a) :
    s • exchangeAdjoint F Ft P I 1 ((1/(2*r)) • H)=
      -(1/r) • ∑ a ∈ I,h a • P a := by
  rw [exchangeAdjoint_smul,hH]
  simp only [smul_smul,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  rw [← hpoisson a ha]
  congr 1
  field_simp <;> ring

theorem canonicalConcretePoisson_boundary (n : ℕ) (h : Fin (n+2) → ℝ)
    (a : Fin (n+2)) (ha : a∉concreteInternalChannels n) :
    canonicalConcretePoisson n h a=0 := by
  have hnot : ¬(0 < a.val ∧ a.val < n+1) := by
    intro hh
    exact ha (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩)
  have hval := a.isLt
  have hend : a.val=0 ∨ a.val=n+1 := by omega
  rcases hend with he | he
  · have ha0 : a=0 := Fin.ext he
    rw [ha0]
    exact (canonicalConcretePoisson_spec n h).1
  · have ha1 : a=Fin.last (n+1) := Fin.ext he
    rw [ha1]
    exact (canonicalConcretePoisson_spec n h).2.1

def concretePoissonCorrector (n : ℕ) (h : Fin (n+2) → ℝ) : ConcreteChannelOperator n :=
  (1/(2*Real.sqrt ((n+1:ℕ):ℝ))) •
    concreteAdjointWeighted n (canonicalConcretePoisson n h)

def concreteMomentumLift (n : ℕ) (h : Fin (n+2) → ℝ) : ConcreteChannelOperator n :=
  (1/Real.sqrt ((n+1:ℕ):ℝ)) •
    ∑ a ∈ concreteInternalChannels n,h a • concreteUnitProjector n a

theorem concretePoissonCorrector_exact_drift (n : ℕ) (h : Fin (n+2) → ℝ) :
    physicalPoissonScale n • exchangeAdjoint
      (concreteBareGenerator n) (star (concreteBareGenerator n))
      (concreteUnitProjector n) (concreteInternalChannels n) 1
      (concretePoissonCorrector n h)=-concreteMomentumLift n h := by
  let f := canonicalConcretePoisson n h
  have hr : (Real.sqrt ((n+1:ℕ):ℝ))≠0 := by positivity
  have hh (a : Fin (n+2)) (ha : a∈concreteInternalChannels n) :
      physicalPoissonScale n*networkLaplacian (physicalGridConductance (n+1)) f a=h a := by
    have hi := (Finset.mem_filter.mp ha).2
    exact (canonicalConcretePoisson_spec n h).2.2 a hi.1 hi.2
  have hl := pc631_scaled_lift (concreteBareGenerator n) (star (concreteBareGenerator n))
    (concreteAdjointWeighted n f) (concreteUnitProjector n) (concreteInternalChannels n)
    (networkLaplacian (physicalGridConductance (n+1)) f) h
    (physicalPoissonScale n) (Real.sqrt ((n+1:ℕ):ℝ))
    (physicalPoissonScale_pos n).ne' hr
    (concreteAdjointWeighted_lift n f (canonicalConcretePoisson_boundary n h)) hh
  change physicalPoissonScale n • exchangeAdjoint
    (concreteBareGenerator n) (star (concreteBareGenerator n))
    (concreteUnitProjector n) (concreteInternalChannels n) 1 (concretePoissonCorrector n h)=_ at hl
  rw [hl]
  unfold concreteMomentumLift
  exact neg_smul _ _

end
end PC631
