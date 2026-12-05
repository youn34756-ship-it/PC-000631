import PC631.ConcreteGramianPartition
import PC631.ConcreteGridExistence

/-!
# Actual Gramian first-moment construction

The channels have unit norm, and the integrated Gramian partition
gives the exact row sums of the physical network. Its harmonic
solution therefore supplies a self-consistent weighted Gramian
first moment. Identification with the stationary stochastic process
still requires the stationary moment equation.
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

theorem pc631_normalizedDifference_self (u v : E)
    (hu : inner ℂ u u=1) (hv : inner ℂ v v=1)
    (huv : inner ℂ u v=0) (hvu : inner ℂ v u=0) :
    inner ℂ (normalizedDifference u v) (normalizedDifference u v)=1 := by
  have hd : inner ℂ (u-v) (u-v)=2 := by
    simp only [inner_sub_left,inner_sub_right,hu,hv,huv,hvu]
    norm_num
  let s : ℂ := (((Real.sqrt 2)⁻¹:ℝ):ℂ)
  unfold normalizedDifference
  rw [inner_smul_left,inner_smul_right,hd]
  change star s*(s*2)=1
  have hs : star s=s := by simp [s]
  have hss : s*s=(1:ℂ)/2 := by
    have h : ((Real.sqrt 2)⁻¹)^2=(1:ℝ)/2 := by
      rw [inv_pow,Real.sq_sqrt (by norm_num)]
      norm_num
    rw [← pow_two]
    dsimp only [s]
    rw [← Complex.ofReal_pow,h]
    push_cast
    rfl
  rw [hs,← mul_assoc,hss]
  norm_num

theorem pc631_channelFunctional_sum_re {ι : Type*} [Fintype ι]
    (u : E) (X : ι → E →L[ℂ] E) :
    (channelFunctional u u (∑ a,X a)).re =
      ∑ a,(channelFunctional u u (X a)).re := by
  let L := Complex.reCLM.comp ((channelFunctional u u).restrictScalars ℝ)
  change L (∑ a,X a)=∑ a,L (X a)
  exact map_sum L X Finset.univ

theorem pc631_channelFunctional_weighted_re {ι : Type*} [Fintype ι]
    (u : E) (X : ι → E →L[ℂ] E) (θ : ι → ℝ) :
    (channelFunctional u u (∑ a,θ a • X a)).re =
      ∑ a,θ a*(channelFunctional u u (X a)).re := by
  let L := Complex.reCLM.comp ((channelFunctional u u).restrictScalars ℝ)
  change L (∑ a,θ a • X a)=∑ a,θ a*L (X a)
  simp only [map_sum,map_smul,smul_eq_mul]

theorem pc631_weighted_gramians_lyapunov {ι : Type*} [Fintype ι]
    (F : E →L[ℂ] E) (u : ι → E) (c θ : ι → ℝ) (hc : ‖exp F‖<1) :
    F*(∑ a,θ a • channelGramian F (u a) (c a))+
      (∑ a,θ a • channelGramian F (u a) (c a))*star F =
      (-2:ℝ) • (∑ a,θ a • (c a • rankOne ℂ (u a) (u a))) :=
  weighted_lyapunov (fun a => c a • rankOne ℂ (u a) (u a))
    (fun a => channelGramian F (u a) (c a)) θ F (star F)
    (fun a => pc631_weighted_channel_lyapunov F (u a) (c a) hc)

end Abstract

theorem concreteSite_inner_site (n : ℕ) (i j : Fin (n+1)) :
    inner ℂ (chainMomentumSite n i) (chainMomentumSite n j)=
      if i=j then 1 else 0 := by
  rw [concreteSite_inner]
  change EuclideanSpace.single j (1:ℂ) i=_
  simp [PiLp.single_apply,eq_comm]

theorem chainPhysicalChannel_self_inner (n a : ℕ) (ha : a≤n+1) :
    inner ℂ (chainPhysicalChannel n a) (chainPhysicalChannel n a)=1 := by
  by_cases h0 : a=0
  · subst a
    rw [chainPhysicalChannel,if_pos rfl,concreteSite_inner_site,if_pos rfl]
  by_cases hN : a=n+1
  · rw [chainPhysicalChannel,if_neg h0,if_pos hN,concreteSite_inner_site,if_pos rfl]
  simp only [chainPhysicalChannel,if_neg h0,if_neg hN,chainPaddedBond]
  rw [chainPaddedSite_interior n a (by omega) (by omega),
    chainPaddedSite_interior n (a+1) (by omega) (by omega)]
  let i : Fin (n+1) := ⟨a-1,by omega⟩
  let j : Fin (n+1) := ⟨a+1-1,by omega⟩
  have hij : i≠j := by
    intro h
    have he := congrArg Fin.val h
    change a-1=a+1-1 at he
    omega
  change inner ℂ (normalizedDifference (chainMomentumSite n i) (chainMomentumSite n j))
    (normalizedDifference (chainMomentumSite n i) (chainMomentumSite n j))=1
  apply pc631_normalizedDifference_self
  · rw [concreteSite_inner_site,if_pos rfl]
  · rw [concreteSite_inner_site,if_pos rfl]
  · rw [concreteSite_inner_site,if_neg hij]
  · rw [concreteSite_inner_site,if_neg (Ne.symm hij)]

theorem chainPhysicalWeight_pos (n a : ℕ) : 0<chainPhysicalWeight n a := by
  unfold chainPhysicalWeight
  split <;> norm_num

theorem concretePhysicalConductance_row_sum (n : ℕ) (a : Fin (n+2)) :
    (∑ b : Fin (n+2),concretePhysicalConductance n a.val b.val)=
      chainPhysicalWeight n a.val := by
  let u := chainPhysicalChannel n a.val
  have h : (∑ b : Fin (n+2),(channelFunctional u u (concreteForwardGramian n b)).re)=1 := by
    rw [← pc631_channelFunctional_sum_re,concreteForwardGramian_partition]
    change (inner ℂ u u).re=1
    rw [show inner ℂ u u=1 from chainPhysicalChannel_self_inner n a.val (by have := a.isLt; omega),
      Complex.one_re]
  change (∑ b : Fin (n+2),chainPhysicalWeight n a.val*
    (channelFunctional u u (concreteForwardGramian n b)).re)=_
  rw [← Finset.mul_sum,h,mul_one]

def concreteGramianMean (n : ℕ) (θ : Fin (n+2) → ℝ) : ConcreteChannelOperator n :=
  ∑ b,θ b • concreteForwardGramian n b

theorem concreteGramianMean_lyapunov (n : ℕ) (θ : Fin (n+2) → ℝ) :
    concreteMatchedGenerator (n+1)*concreteGramianMean n θ+
      concreteGramianMean n θ*star (concreteMatchedGenerator (n+1))=
      (-2:ℝ) • (∑ b,θ b • concreteWeightedProjector n b) :=
  pc631_weighted_gramians_lyapunov (concreteMatchedGenerator (n+1))
    (fun b : Fin (n+2) => chainPhysicalChannel n b.val) (fun b => chainPhysicalWeight n b.val)
    θ (concreteMatchedGenerator_exp_contraction (n+1))

theorem concreteGramianMean_scalar (n : ℕ) (θ : Fin (n+2) → ℝ) (a : Fin (n+2)) :
    chainPhysicalWeight n a.val*
      (channelFunctional (chainPhysicalChannel n a.val) (chainPhysicalChannel n a.val)
        (concreteGramianMean n θ)).re =
      ∑ b,θ b*concretePhysicalConductance n a.val b.val := by
  unfold concreteGramianMean
  rw [pc631_channelFunctional_weighted_re,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  unfold concretePhysicalConductance concreteForwardGramian
  ring

theorem concreteGramianMean_self_consistent (n : ℕ) (θ : Fin (n+2) → ℝ) (a : Fin (n+2))
    (h : (∑ b,concretePhysicalConductance n a.val b.val*(θ a-θ b))=0) :
    (channelFunctional (chainPhysicalChannel n a.val) (chainPhysicalChannel n a.val)
      (concreteGramianMean n θ)).re=θ a := by
  let c := chainPhysicalWeight n a.val
  let q := (channelFunctional (chainPhysicalChannel n a.val) (chainPhysicalChannel n a.val)
      (concreteGramianMean n θ)).re
  have hsum : (∑ b,concretePhysicalConductance n a.val b.val*(θ a-θ b)) =
      θ a*(∑ b : Fin (n+2),concretePhysicalConductance n a.val b.val)-
        ∑ b,θ b*concretePhysicalConductance n a.val b.val := by
    rw [Finset.mul_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro b _
    ring
  rw [hsum,concretePhysicalConductance_row_sum,← concreteGramianMean_scalar] at h
  change θ a*c-c*q=0 at h
  have hz : c*(q-θ a)=0 := by linarith only [h]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (chainPhysicalWeight_pos n a.val).ne')

/-- The canonical harmonic network supplies the consistent internal
channel moments, with the exact endpoint bath contrast. -/
theorem canonicalConcreteGramianMean_self_consistent (n : ℕ) (a : Fin (n+2))
    (ha : 0 < a.val) (hb : a.val < n+1) :
    (channelFunctional (chainPhysicalChannel n a.val) (chainPhysicalChannel n a.val)
      (concreteGramianMean n (fun b => canonicalPhysicalGridTemperature n b.val))).re=
      canonicalPhysicalGridTemperature n a.val := by
  apply concreteGramianMean_self_consistent
  have h := canonicalPhysicalGridTemperature_harmonic n a ha hb
  unfold networkLaplacian physicalGridConductance at h
  simpa only [Nat.add_sub_cancel] using h

end
end PC631
