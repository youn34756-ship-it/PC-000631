import PC631.ConcreteMeanStationarity

/-! Identification of every self-adjoint solution of the finite affine
first-moment equation with the canonical Gramian mean. The actual
stationary probability law and its fourth moments are separate. -/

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

theorem pc631_affine_lyapunov_of_equation {ι : Type*} [Fintype ι]
    (F Ft M : E →L[ℂ] E) (P : ι → E →L[ℂ] E) (I : Finset ι)
    (L : ι) (θ : ι → ℝ)
    (hsand : ∀ a ∈ I,P a*M*P a=θ a • P a)
    (hstat : exchangeAdjoint (Ft+(2:ℝ) • ∑ a ∈ I,P a)
      (F+(2:ℝ) • ∑ a ∈ I,P a) P I 1 M+(2:ℝ) • P L=0) :
    F*M+M*Ft=(-2:ℝ) • (P L+(2:ℝ) • ∑ a ∈ I,θ a • P a) := by
  have hsum : (∑ a ∈ I,P a*M*P a)=∑ a ∈ I,θ a • P a :=
    Finset.sum_congr rfl hsand
  rw [exchangeAdjoint_damped] at hstat
  simp only [mul_one,add_sub_cancel_right] at hstat
  rw [hsum] at hstat
  let S := ∑ a ∈ I,θ a • P a
  change F*M+M*Ft+(4:ℝ) • S+(2:ℝ) • P L=0 at hstat
  calc
    F*M+M*Ft = (F*M+M*Ft+(4:ℝ) • S+(2:ℝ) • P L)-(4:ℝ) • S-(2:ℝ) • P L := by abel
    _ = 0-(4:ℝ) • S-(2:ℝ) • P L := by rw [hstat]
    _ = _ := by
      change _=(-2:ℝ) • (P L+(2:ℝ) • S)
      simp only [smul_add,smul_smul]
      module

end Abstract

def concreteMeanProfile (n : ℕ) (M : ConcreteChannelOperator n) (a : Fin (n+2)) : ℝ :=
  if a.val=0 then 1 else if a.val=n+1 then 0 else
    (channelFunctional (chainPhysicalChannel n a.val) (chainPhysicalChannel n a.val) M).re

theorem concreteMeanProfile_left (n : ℕ) (M : ConcreteChannelOperator n) :
    concreteMeanProfile n M 0=1 := by
  unfold concreteMeanProfile
  rw [if_pos (show (0:Fin (n+2)).val=0 from rfl)]

theorem concreteMeanProfile_right (n : ℕ) (M : ConcreteChannelOperator n) :
    concreteMeanProfile n M (Fin.last (n+1))=0 := by
  unfold concreteMeanProfile
  rw [if_neg (show (Fin.last (n+1)).val≠0 by simp),if_pos (show (Fin.last (n+1)).val=n+1 from rfl)]

theorem concreteMeanProfile_interior (n : ℕ) (M : ConcreteChannelOperator n)
    (a : Fin (n+2)) (ha : 0 < a.val) (hb : a.val < n+1) :
    concreteMeanProfile n M a=
      (channelFunctional (chainPhysicalChannel n a.val) (chainPhysicalChannel n a.val) M).re := by
  unfold concreteMeanProfile
  rw [if_neg (by omega : a.val≠0),if_neg (by omega : a.val≠n+1)]

theorem concreteWeightedProjector_endpoint_decomposition (n : ℕ)
    (θ : Fin (n+2) → ℝ) (hleft : θ 0=1) (hright : θ (Fin.last (n+1))=0) :
    (∑ a,θ a • concreteWeightedProjector n a)=concreteUnitProjector n 0+
      (2:ℝ) • ∑ a ∈ concreteInternalChannels n,θ a • concreteUnitProjector n a := by
  classical
  let I := concreteInternalChannels n
  let L : Fin (n+2) := 0
  let R : Fin (n+2) := Fin.last (n+1)
  have h0 : L∉I := by simp [L,I,concreteInternalChannels]
  have h1 : R∉insert L I := by
    have hne : R≠L := by
      intro he
      have hv := congrArg Fin.val he
      change n+1=0 at hv
      omega
    simp [I,R,L,concreteInternalChannels,hne]
  have hall : Finset.univ=insert R (insert L I) := by
    ext a
    simp only [Finset.mem_univ,Finset.mem_insert,true_iff]
    by_cases ha0 : a.val=0
    · exact Or.inr (Or.inl (Fin.ext ha0))
    by_cases ha1 : a.val=n+1
    · exact Or.inl (Fin.ext ha1)
    right
    right
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _,by have := a.isLt; omega⟩
  exact pc631_weighted_projector_endpoint_sum I L R (concreteWeightedProjector n)
    (concreteUnitProjector n) θ h0 h1 hall hleft hright
    (concreteWeightedProjector_left n) (concreteWeightedProjector_internal n)

theorem concreteAffineMean_representation (n : ℕ) (M : ConcreteChannelOperator n)
    (hself : star M=M)
    (hstat : exchangeAdjoint (star (concreteBareGenerator n)) (concreteBareGenerator n)
      (concreteUnitProjector n) (concreteInternalChannels n) 1 M+
      (2:ℝ) • concreteUnitProjector n 0=0) :
    M=concreteGramianMean n (concreteMeanProfile n M) := by
  let θ := concreteMeanProfile n M
  let P := concreteUnitProjector n
  let I := concreteInternalChannels n
  let F := concreteMatchedGenerator (n+1)
  have hsand (a : Fin (n+2)) (ha : a∈I) : P a*M*P a=θ a • P a := by
    have hh := (Finset.mem_filter.mp ha).2
    unfold P concreteUnitProjector
    rw [pc631_rankOne_sandwich_selfadjoint _ M hself]
    have ht : θ a=(channelFunctional (chainPhysicalChannel n a.val)
      (chainPhysicalChannel n a.val) M).re := concreteMeanProfile_interior n M a hh.1 hh.2
    rw [ht]
  have hstat' := hstat
  rw [concreteBareGenerator_adjoint,concreteBareGenerator] at hstat'
  have hlyap := pc631_affine_lyapunov_of_equation F (star F) M P I 0 θ hsand hstat'
  have hθ := concreteWeightedProjector_endpoint_decomposition n θ
    (concreteMeanProfile_left n M) (concreteMeanProfile_right n M)
  change (∑ a,θ a • concreteWeightedProjector n a)=P 0+(2:ℝ) • ∑ a ∈ I,θ a • P a at hθ
  rw [← hθ] at hlyap
  apply concreteLyapunov_injective n
  exact hlyap.trans (concreteGramianMean_lyapunov n θ).symm

theorem concreteMeanProfile_harmonic (n : ℕ) (M : ConcreteChannelOperator n)
    (hrep : M=concreteGramianMean n (concreteMeanProfile n M))
    (a : Fin (n+2)) (ha : 0 < a.val) (hb : a.val < n+1) :
    networkLaplacian (physicalGridConductance (n+1)) (concreteMeanProfile n M) a=0 := by
  let θ := concreteMeanProfile n M
  let c := chainPhysicalWeight n a.val
  have hq : θ a=(channelFunctional (chainPhysicalChannel n a.val)
      (chainPhysicalChannel n a.val) M).re := concreteMeanProfile_interior n M a ha hb
  have hs := concreteGramianMean_scalar n θ a
  rw [← hrep,← hq] at hs
  change c*θ a=∑ b,θ b*concretePhysicalConductance n a.val b.val at hs
  unfold networkLaplacian physicalGridConductance
  simp only [Nat.add_sub_cancel]
  change (∑ b,concretePhysicalConductance n a.val b.val*(θ a-θ b))=0
  have he : (∑ b,concretePhysicalConductance n a.val b.val*(θ a-θ b))=
      θ a*(∑ b : Fin (n+2),concretePhysicalConductance n a.val b.val)-
        ∑ b,θ b*concretePhysicalConductance n a.val b.val := by
    rw [Finset.mul_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro b _
    ring
  rw [he,concretePhysicalConductance_row_sum,← hs]
  ring

/-- Uniqueness of the finite self-adjoint affine first moment.
No assumption that the stationary probability law exists is made. -/
theorem concreteAffineMean_unique (n : ℕ) (M : ConcreteChannelOperator n)
    (hself : star M=M)
    (hstat : exchangeAdjoint (star (concreteBareGenerator n)) (concreteBareGenerator n)
      (concreteUnitProjector n) (concreteInternalChannels n) 1 M+
      (2:ℝ) • concreteUnitProjector n 0=0) :
    M=concreteGramianMean n (fun a => canonicalPhysicalGridTemperature n a.val) := by
  have hrep := concreteAffineMean_representation n M hself hstat
  have hp := canonicalPhysicalGridTemperature_unique n (concreteMeanProfile n M)
    (concreteMeanProfile_left n M) (concreteMeanProfile_right n M)
    (concreteMeanProfile_harmonic n M hrep)
  rw [hp] at hrep
  exact hrep

end
end PC631
