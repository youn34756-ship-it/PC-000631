import PC631.ConcreteGramianMean
import PC631.PoissonLift

/-!
# Physical affine first-moment equation

The canonical weighted Gramian is self-adjoint and obeys the full
finite affine reflection-drift first-moment equation at the matched
parameters. The bare drift is obtained by restoring the internal
friction removed by the reflection expansion. This constructs the
algebraic first-moment candidate; it does not prove existence of the
stochastic stationary process or identify its fourth moments.
-/

open NormedSpace InnerProductSpace
open scoped BigOperators ComplexInnerProductSpace ComplexConjugate

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 2000
set_option backward.isDefEq.respectTransparency false

namespace PC631
noncomputable section

section Abstract
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] [Nontrivial E]

theorem pc631_rankOne_selfadjoint (u : E) :
    star (rankOne ℂ u u)=rankOne ℂ u u := by
  rw [ContinuousLinearMap.star_eq_adjoint,adjoint_rankOne]

theorem pc631_gramian_selfadjoint (F : E →L[ℂ] E) (u : E) (c : ℝ)
    (hc : ‖exp F‖<1) :
    star (channelGramian F u c)=channelGramian F u c := by
  let X := channelGramian F u c
  have h := pc631_weighted_channel_lyapunov F u c hc
  change F*X+X*star F=(-2:ℝ) • (c • rankOne ℂ u u) at h
  have hs := congrArg star h
  simp only [star_add,star_mul,star_star,star_smul,star_trivial,
    pc631_rankOne_selfadjoint] at hs
  apply pc631_channel_lyapunov_injective F hc
  change F*star X+star X*star F=F*X+X*star F
  rw [add_comm] at hs
  exact hs.trans h.symm

theorem pc631_gramian_weighted_selfadjoint {ι : Type*} [Fintype ι]
    (F : E →L[ℂ] E) (u : ι → E) (c θ : ι → ℝ)
    (hc : ‖exp F‖<1) :
    star (∑ a,θ a • channelGramian F (u a) (c a))=
      ∑ a,θ a • channelGramian F (u a) (c a) := by
  simp only [star_sum,star_smul,star_trivial,pc631_gramian_selfadjoint F _ _ hc]

theorem pc631_channelFunctional_real_of_selfadjoint (u : E) (H : E →L[ℂ] E)
    (hH : star H=H) :
    (((channelFunctional u u H).re:ℝ):ℂ)=channelFunctional u u H := by
  rw [channelFunctional_apply]
  have h : star (inner ℂ u (H u))=inner ℂ u (H u) := by
    calc
      _ = inner ℂ (H u) u := inner_conj_symm _ _
      _ = inner ℂ u ((star H) u) := by
        rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right]
      _ = _ := by rw [hH]
  have hi := congrArg Complex.im h
  change -(inner ℂ u (H u)).im=(inner ℂ u (H u)).im at hi
  apply Complex.ext
  · exact Complex.ofReal_re _
  · rw [Complex.ofReal_im]
    linarith only [hi]

theorem pc631_rankOne_sandwich_selfadjoint (u : E) (H : E →L[ℂ] E)
    (hH : star H=H) :
    rankOne ℂ u u*H*rankOne ℂ u u=
      (channelFunctional u u H).re • rankOne ℂ u u := by
  have hh := pc631_channelFunctional_real_of_selfadjoint u H hH
  rw [channelFunctional_apply] at hh
  apply ContinuousLinearMap.ext
  intro x
  change rankOne ℂ u u (H (rankOne ℂ u u x))=
    (channelFunctional u u H).re • rankOne ℂ u u x
  simp only [rankOne_apply,map_smul,inner_smul_right,channelFunctional_apply]
  change (inner ℂ u x*inner ℂ u (H u)) • u=
    (((inner ℂ u (H u)).re:ℝ):ℂ) • (inner ℂ u x • u)
  rw [smul_smul,hh,mul_comm]

end Abstract

theorem concreteGramianMean_selfadjoint (n : ℕ) (θ : Fin (n+2) → ℝ) :
    star (concreteGramianMean n θ)=concreteGramianMean n θ :=
  pc631_gramian_weighted_selfadjoint (concreteMatchedGenerator (n+1))
    (fun a : Fin (n+2) => chainPhysicalChannel n a.val)
    (fun a => chainPhysicalWeight n a.val) θ
    (concreteMatchedGenerator_exp_contraction (n+1))

def concreteInternalChannels (n : ℕ) : Finset (Fin (n+2)) :=
  Finset.univ.filter (fun a => 0 < a.val ∧ a.val < n+1)

def concreteUnitProjector (n : ℕ) (a : Fin (n+2)) : ConcreteChannelOperator n :=
  rankOne ℂ (chainPhysicalChannel n a.val) (chainPhysicalChannel n a.val)

def concreteBareGenerator (n : ℕ) : ConcreteChannelOperator n :=
  concreteMatchedGenerator (n+1)+(2:ℝ) •
    (∑ a ∈ concreteInternalChannels n,concreteUnitProjector n a)

theorem concreteBareGenerator_adjoint (n : ℕ) :
    star (concreteBareGenerator n)=star (concreteMatchedGenerator (n+1))+
      (2:ℝ) • (∑ a ∈ concreteInternalChannels n,concreteUnitProjector n a) := by
  simp only [concreteBareGenerator,star_add,star_smul,star_trivial,star_sum,
    concreteUnitProjector,pc631_rankOne_selfadjoint]

theorem concreteWeightedProjector_internal (n : ℕ) (a : Fin (n+2))
    (ha : a∈concreteInternalChannels n) :
    concreteWeightedProjector n a=(2:ℝ) • concreteUnitProjector n a := by
  have he := (Finset.mem_filter.mp ha).2
  unfold concreteWeightedProjector chainPhysicalWeight concreteUnitProjector
  rw [if_neg (by omega : ¬(a.val=0 ∨ a.val=n+1))]

theorem concreteWeightedProjector_left (n : ℕ) :
    concreteWeightedProjector n 0=concreteUnitProjector n 0 := by
  unfold concreteWeightedProjector chainPhysicalWeight concreteUnitProjector
  rw [if_pos (Or.inl rfl),one_smul]

theorem concreteWeightedProjector_right (n : ℕ) :
    concreteWeightedProjector n (Fin.last (n+1))=
      concreteUnitProjector n (Fin.last (n+1)) := by
  unfold concreteWeightedProjector chainPhysicalWeight concreteUnitProjector
  rw [if_pos (Or.inr rfl),one_smul]

theorem concreteCanonicalMean_weighted_decomposition (n : ℕ) :
    (∑ a : Fin (n+2),canonicalPhysicalGridTemperature n a.val •
      concreteWeightedProjector n a)=concreteUnitProjector n 0+
      (2:ℝ) • ∑ a ∈ concreteInternalChannels n,
        canonicalPhysicalGridTemperature n a.val • concreteUnitProjector n a := by
  classical
  let I := concreteInternalChannels n
  let L : Fin (n+2) := 0
  let R : Fin (n+2) := Fin.last (n+1)
  let θ : Fin (n+2) → ℝ := fun a => canonicalPhysicalGridTemperature n a.val
  let P := concreteWeightedProjector n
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
  change (∑ a,θ a • P a)=_
  rw [hall,Finset.sum_insert h1,Finset.sum_insert h0]
  have hθ0 : θ L=1 := (canonicalPhysicalGridTemperature_spec n).1
  have hθ1 : θ R=0 := (canonicalPhysicalGridTemperature_spec n).2.1
  rw [hθ1,zero_smul,zero_add,hθ0,one_smul]
  change P 0+(∑ a ∈ I,θ a • P a)=_
  rw [show P 0=concreteUnitProjector n 0 from concreteWeightedProjector_left n,
    Finset.smul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro a ha
  rw [show P a=(2:ℝ) • concreteUnitProjector n a from
    concreteWeightedProjector_internal n a ha,smul_comm]

/-- The exact finite first moment of the affine reflected dynamics,
at contrast one, is self-consistent with the physical network. -/
theorem concreteCanonicalMean_affine_equation (n : ℕ) :
    let M := concreteGramianMean n (fun a => canonicalPhysicalGridTemperature n a.val)
    exchangeAdjoint (star (concreteBareGenerator n)) (concreteBareGenerator n)
      (concreteUnitProjector n) (concreteInternalChannels n) 1 M+
      (2:ℝ) • concreteUnitProjector n 0=0 := by
  dsimp only
  let θ : Fin (n+2) → ℝ := fun a => canonicalPhysicalGridTemperature n a.val
  let M := concreteGramianMean n θ
  let P := concreteUnitProjector n
  let I := concreteInternalChannels n
  let F := concreteMatchedGenerator (n+1)
  change exchangeAdjoint (star (concreteBareGenerator n)) (concreteBareGenerator n)
    P I 1 M+(2:ℝ) • P 0=0
  have hM : star M=M := concreteGramianMean_selfadjoint n θ
  have hleft : concreteBareGenerator n-(2*1:ℝ) • (∑ a ∈ I,P a)=F := by
    change F+(2:ℝ) • (∑ a ∈ I,P a)-(2*1:ℝ) • (∑ a ∈ I,P a)=F
    rw [mul_one,add_sub_cancel_right]
  have hright : star (concreteBareGenerator n)-(2*1:ℝ) • (∑ a ∈ I,P a)=star F := by
    rw [concreteBareGenerator_adjoint]
    change star F+(2:ℝ) • (∑ a ∈ I,P a)-(2*1:ℝ) • (∑ a ∈ I,P a)=star F
    rw [mul_one,add_sub_cancel_right]
  have hsand (a : Fin (n+2)) (ha : a∈I) :
      P a*M*P a=θ a • P a := by
    have hh := (Finset.mem_filter.mp ha).2
    unfold P concreteUnitProjector
    rw [pc631_rankOne_sandwich_selfadjoint _ M hM]
    congr 1
    exact canonicalConcreteGramianMean_self_consistent n a hh.1 hh.2
  have hsum : (∑ a ∈ I,P a*M*P a)=∑ a ∈ I,θ a • P a :=
    Finset.sum_congr rfl hsand
  rw [exchangeAdjoint_damped,hleft,hright,hsum]
  have hd := concreteGramianMean_lyapunov n θ
  change F*M+M*star F=(-2:ℝ) •
    (∑ a,θ a • concreteWeightedProjector n a) at hd
  rw [hd,show (∑ a,θ a • concreteWeightedProjector n a)=
    P 0+(2:ℝ) • (∑ a ∈ I,θ a • P a) from concreteCanonicalMean_weighted_decomposition n]
  simp only [smul_add,smul_smul]
  module

end
end PC631
