import PC631.ConcreteBoundaryConductance

/-!
# Partition of the actual matched-chain Gramians

The damped generator identity is proved from the exact zero-padded
incidence coordinates, including the endpoint channels with weight 1
and the internal channels with weight 2. The integrated forward and
adjoint Gramians consequently sum to the identity. This removes the
partition assumption in the microscopic source-marginal algebra.
-/

open NormedSpace InnerProductSpace
open scoped BigOperators ComplexInnerProductSpace ComplexConjugate

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 2000
set_option backward.isDefEq.respectTransparency false

namespace PC631
noncomputable section

abbrev ConcreteChannelOperator (n : ℕ) :=
  ChainEnergySpace (n+1) →L[ℂ] ChainEnergySpace (n+1)

def concreteWeightedProjector (n : ℕ) (a : Fin (n+2)) : ConcreteChannelOperator n :=
  chainPhysicalWeight n a.val • rankOne ℂ (chainPhysicalChannel n a.val) (chainPhysicalChannel n a.val)

def concreteForwardGramian (n : ℕ) (a : Fin (n+2)) : ConcreteChannelOperator n :=
  channelGramian (concreteMatchedGenerator (n+1)) (chainPhysicalChannel n a.val)
    (chainPhysicalWeight n a.val)

def concreteAdjointGramian (n : ℕ) (a : Fin (n+2)) : ConcreteChannelOperator n :=
  channelGramian (star (concreteMatchedGenerator (n+1))) (chainPhysicalChannel n a.val)
    (chainPhysicalWeight n a.val)

theorem concreteSite_inner (n : ℕ) (i : Fin (n+1)) (x : ChainEnergySpace (n+1)) :
    inner ℂ (chainMomentumSite n i) x=(WithLp.ofLp x).2 i := by
  rw [WithLp.prod_inner_apply]
  change inner ℂ (0:ChainStretch (n+1)) (WithLp.ofLp x).1+
    inner ℂ (EuclideanSpace.single i (1:ℂ)) (WithLp.ofLp x).2=_
  rw [inner_zero_left,zero_add,EuclideanSpace.inner_single_left]
  simp

theorem concretePaddedSite_inner (n a : ℕ) (ha : a≤n+2) (x : ChainEnergySpace (n+1)) :
    inner ℂ (chainPaddedSite n a) x=chainZeroPad (WithLp.ofLp x).2 (a:ℤ) := by
  by_cases h0 : a=0
  · subst a
    simp only [chainPaddedSite_left,inner_zero_left,Nat.cast_zero,chainZeroPad_left]
  by_cases hr : a=n+2
  · subst a
    rw [chainPaddedSite_right,inner_zero_left,
      show ((n+2:ℕ):ℤ)=((n+1:ℕ):ℤ)+1 by omega,chainZeroPad_right]
  have hp : 0<a := Nat.pos_of_ne_zero h0
  have hp' : a<n+2 := lt_of_le_of_ne ha hr
  rw [chainPaddedSite_interior n a hp hp',concreteSite_inner]
  let i : Fin (n+1) := ⟨a-1,by omega⟩
  change (WithLp.ofLp x).2 i=_
  have hi : (i.val:ℤ)+1=(a:ℤ) := by dsimp [i]; omega
  rw [← hi,chainZeroPad_site]

theorem concretePaddedBond_inner (n : ℕ) (a : Fin (n+2)) (x : ChainEnergySpace (n+1)) :
    inner ℂ (chainPaddedBond n a.val) x=
      (((Real.sqrt 2)⁻¹:ℝ):ℂ)*(chainIncidence (n+1) (WithLp.ofLp x).2).val a := by
  unfold chainPaddedBond normalizedDifference
  rw [inner_smul_left,inner_sub_left,
    concretePaddedSite_inner n a.val (by omega),
    concretePaddedSite_inner n (a.val+1) (by omega),
    chainIncidence_eq_coordinates,chainIncidenceCoordinates_apply]
  have hstar : star (((Real.sqrt 2)⁻¹:ℝ):ℂ)=(((Real.sqrt 2)⁻¹:ℝ):ℂ) := by simp
  change star (((Real.sqrt 2)⁻¹:ℝ):ℂ)*_ = _
  rw [hstar,Nat.cast_add,Nat.cast_one]

section Hilbert
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem pc631_rankOne_weighted_inner (x y u v : E) (s : ℂ) (c : ℝ)
    (hv : v=s • u) (hs : ‖s‖^2=c/2) :
    inner ℂ x ((c • rankOne ℂ u u) y)=2*inner ℂ x (rankOne ℂ v v y) := by
  subst v
  rw [ContinuousLinearMap.smul_apply,inner_smul_right_eq_smul,
    inner_right_rankOne_apply,inner_right_rankOne_apply,inner_smul_right,inner_smul_left]
  change (c:ℂ)*(inner ℂ x u*inner ℂ u y)=
    (2:ℂ)*((s*inner ℂ x u)*(star s*inner ℂ u y))
  have h : s*star s=(c:ℂ)/2 := by
    change s*conj s=_
    rw [Complex.mul_conj',← Complex.ofReal_pow,hs]
    push_cast
    rfl
  calc
    _ = (2*(s*star s))*(inner ℂ x u*inner ℂ u y) := by rw [h]; ring
    _ = _ := by ring

end Hilbert

theorem concreteWeightedProjector_inner (n : ℕ) (a : Fin (n+2))
    (x y : ChainEnergySpace (n+1)) :
    inner ℂ x (concreteWeightedProjector n a y)=
      inner ℂ ((chainIncidence (n+1) (WithLp.ofLp x).2).val a)
        ((chainIncidence (n+1) (WithLp.ofLp y).2).val a) := by
  unfold concreteWeightedProjector
  rw [pc631_rankOne_weighted_inner x y
    (chainPhysicalChannel n a.val) (chainPaddedBond n a.val)
    (chainChannelScale n a.val) (chainPhysicalWeight n a.val)
    (chainPaddedBond_eq_scaled n a.val) (chainChannelScale_sq n a.val)]
  rw [inner_right_rankOne_apply,← inner_conj_symm x (chainPaddedBond n a.val),
    concretePaddedBond_inner,concretePaddedBond_inner]
  let s : ℂ := (((Real.sqrt 2)⁻¹:ℝ):ℂ)
  let p : ℂ := (chainIncidence (n+1) (WithLp.ofLp x).2).val a
  let q : ℂ := (chainIncidence (n+1) (WithLp.ofLp y).2).val a
  rw [RCLike.inner_apply']
  change 2*(star (s*p)*(s*q))=star p*q
  have hs : star s=s := by simp [s]
  have hsq : s*s=(1:ℂ)/2 := by
    have h : ((Real.sqrt 2)⁻¹)^2=(1:ℝ)/2 := by
      rw [inv_pow,Real.sq_sqrt (by norm_num)]
      norm_num
    rw [← pow_two]
    dsimp only [s]
    rw [← Complex.ofReal_pow,h]
    push_cast
    rfl
  calc
    _ = 2*(s*s)*(star p*q) := by rw [star_mul,hs]; ring
    _ = _ := by rw [hsq]; ring

theorem concreteWeightedProjector_sum_inner (n : ℕ) (x y : ChainEnergySpace (n+1)) :
    inner ℂ x ((∑ a : Fin (n+2),concreteWeightedProjector n a) y)=
      inner ℂ (chainIncidence (n+1) (WithLp.ofLp x).2)
        (chainIncidence (n+1) (WithLp.ofLp y).2) := by
  rw [ContinuousLinearMap.sum_apply,inner_sum,Submodule.coe_inner,PiLp.inner_apply]
  exact Finset.sum_congr rfl (fun a _ => concreteWeightedProjector_inner n a x y)

theorem concreteGenerator_adjoint_sum (n : ℕ) :
    concreteMatchedGenerator (n+1)+star (concreteMatchedGenerator (n+1))=
      (-2:ℝ) • (∑ a : Fin (n+2),concreteWeightedProjector n a) := by
  apply ContinuousLinearMap.ext
  intro y
  apply ext_inner_left ℂ
  intro x
  rw [ContinuousLinearMap.add_apply,inner_add_right,ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right,ContinuousLinearMap.smul_apply,
    inner_smul_right_eq_smul,concreteWeightedProjector_sum_inner]
  simp only [concreteMatchedGenerator,WithLp.prod_inner_apply,
    matchedBlockGenerator_fst,matchedBlockGenerator_snd,inner_sub_left,
    inner_sub_right,inner_neg_left,inner_neg_right]
  simp only [ContinuousLinearMap.adjoint_inner_left,ContinuousLinearMap.adjoint_inner_right]
  rw [Algebra.smul_def]
  norm_num <;> ring

section AbstractGramian
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] [Nontrivial E]

theorem pc631_weighted_channel_lyapunov (F : E →L[ℂ] E) (u : E) (c : ℝ)
    (hc : ‖exp F‖<1) :
    F*channelGramian F u c+channelGramian F u c*star F =
      (-2:ℝ) • (c • rankOne ℂ u u) := by
  rw [channelGramian_lyapunov F u c hc,smul_smul]

theorem pc631_star_channel_lyapunov (F : E →L[ℂ] E) (u : E) (c : ℝ)
    (hc : ‖exp F‖<1) :
    star F*channelGramian (star F) u c+channelGramian (star F) u c*F =
      (-2:ℝ) • (c • rankOne ℂ u u) := by
  simpa only [star_star] using
    pc631_weighted_channel_lyapunov (star F) u c (adjoint_exp_contraction F hc)

theorem pc631_channel_lyapunov_injective (F : E →L[ℂ] E) (hc : ‖exp F‖<1) :
    Function.Injective (fun H : E →L[ℂ] E => F*H+H*star F) := by
  apply lyapunov_injective_of_exp_contraction F (star F) 1
  simp only [one_smul,← star_exp,norm_star]
  exact (mul_le_mul_of_nonneg_left hc.le (norm_nonneg _)).trans_lt (by simpa only [mul_one] using hc)

theorem pc631_star_lyapunov_injective (F : E →L[ℂ] E) (hc : ‖exp F‖<1) :
    Function.Injective (fun H : E →L[ℂ] E => star F*H+H*F) := by
  simpa only [star_star] using
    pc631_channel_lyapunov_injective (star F) (adjoint_exp_contraction F hc)

theorem pc631_channel_partition {ι : Type*} [Fintype ι]
    (F : E →L[ℂ] E) (u : ι → E) (c : ι → ℝ)
    (hc : ‖exp F‖<1)
    (hF : F+star F=(-2:ℝ) • (∑ a, c a • rankOne ℂ (u a) (u a))) :
    (∑ a, channelGramian F (u a) (c a))=1 :=
  gramian_partition (fun a => c a • rankOne ℂ (u a) (u a))
    (fun a => channelGramian F (u a) (c a)) F (star F)
    (fun a => pc631_weighted_channel_lyapunov F (u a) (c a) hc) hF
    (pc631_channel_lyapunov_injective F hc)

theorem pc631_star_channel_partition {ι : Type*} [Fintype ι]
    (F : E →L[ℂ] E) (u : ι → E) (c : ι → ℝ)
    (hc : ‖exp F‖<1)
    (hF : F+star F=(-2:ℝ) • (∑ a, c a • rankOne ℂ (u a) (u a))) :
    (∑ a, channelGramian (star F) (u a) (c a))=1 := by
  apply pc631_channel_partition (star F) u c (adjoint_exp_contraction F hc)
  rw [star_star,add_comm]
  exact hF

end AbstractGramian

theorem concreteForwardGramian_lyapunov (n : ℕ) (a : Fin (n+2)) :
    concreteMatchedGenerator (n+1)*concreteForwardGramian n a+
      concreteForwardGramian n a*star (concreteMatchedGenerator (n+1))=
      (-2:ℝ) • concreteWeightedProjector n a :=
  pc631_weighted_channel_lyapunov (concreteMatchedGenerator (n+1))
    (chainPhysicalChannel n a.val) (chainPhysicalWeight n a.val)
    (concreteMatchedGenerator_exp_contraction (n+1))

theorem concreteAdjointGramian_lyapunov (n : ℕ) (a : Fin (n+2)) :
    star (concreteMatchedGenerator (n+1))*concreteAdjointGramian n a+
      concreteAdjointGramian n a*concreteMatchedGenerator (n+1)=
      (-2:ℝ) • concreteWeightedProjector n a :=
  pc631_star_channel_lyapunov (concreteMatchedGenerator (n+1))
    (chainPhysicalChannel n a.val) (chainPhysicalWeight n a.val)
    (concreteMatchedGenerator_exp_contraction (n+1))

theorem concreteLyapunov_injective (n : ℕ) :
    Function.Injective (fun H : ConcreteChannelOperator n =>
      concreteMatchedGenerator (n+1)*H+H*star (concreteMatchedGenerator (n+1))) :=
  pc631_channel_lyapunov_injective (concreteMatchedGenerator (n+1))
    (concreteMatchedGenerator_exp_contraction (n+1))

theorem concreteAdjointLyapunov_injective (n : ℕ) :
    Function.Injective (fun H : ConcreteChannelOperator n =>
      star (concreteMatchedGenerator (n+1))*H+H*concreteMatchedGenerator (n+1)) :=
  pc631_star_lyapunov_injective (concreteMatchedGenerator (n+1))
    (concreteMatchedGenerator_exp_contraction (n+1))

theorem concreteForwardGramian_partition (n : ℕ) :
    (∑ a : Fin (n+2),concreteForwardGramian n a)=1 :=
  pc631_channel_partition (concreteMatchedGenerator (n+1))
    (fun a : Fin (n+2) => chainPhysicalChannel n a.val)
    (fun a => chainPhysicalWeight n a.val)
    (concreteMatchedGenerator_exp_contraction (n+1)) (concreteGenerator_adjoint_sum n)

theorem concreteAdjointGramian_partition (n : ℕ) :
    (∑ a : Fin (n+2),concreteAdjointGramian n a)=1 :=
  pc631_star_channel_partition (concreteMatchedGenerator (n+1))
    (fun a : Fin (n+2) => chainPhysicalChannel n a.val)
    (fun a => chainPhysicalWeight n a.val)
    (concreteMatchedGenerator_exp_contraction (n+1)) (concreteGenerator_adjoint_sum n)

end
end PC631
