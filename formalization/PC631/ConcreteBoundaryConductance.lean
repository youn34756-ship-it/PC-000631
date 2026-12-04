import PC631.ConcreteBondConductance

/-!
# Uniform conductance upper bound, including the baths

Use zero momentum at the two fictitious endpoint sites. The normalized
difference between two successive padded sites is a common channel
representation for every edge, including the reservoirs. The physical
weight one on a bath unit vector is exactly weight two on its padded
difference, up to an immaterial sign.
-/

open NormedSpace InnerProductSpace MeasureTheory
open scoped ComplexInnerProductSpace

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 2000
set_option backward.isDefEq.respectTransparency false

namespace PC631
noncomputable section

theorem matchedMomentumTransfer_symm (w : ℝ) (ell i j : ℤ) :
    matchedMomentumTransfer w ell i j = matchedMomentumTransfer w ell j i := by
  unfold matchedMomentumTransfer
  rcases le_total i j with h | h
  · rw [scalarGreen_of_le _ _ _ _ h, scalarGreen_of_ge _ _ _ _ h]
  · rw [scalarGreen_of_ge _ _ _ _ h, scalarGreen_of_le _ _ _ _ h]

def chainPaddedSite (n a : ℕ) : ChainEnergySpace (n+1) :=
  if h : 0 < a ∧ a < n+2 then
    chainMomentumSite n ⟨a-1, by omega⟩
  else 0

theorem chainPaddedSite_left (n : ℕ) : chainPaddedSite n 0 = 0 := by
  simp [chainPaddedSite]

theorem chainPaddedSite_right (n : ℕ) : chainPaddedSite n (n+2) = 0 := by
  simp [chainPaddedSite]

theorem chainPaddedSite_interior (n a : ℕ) (ha : 0 < a) (ha' : a < n+2) :
    chainPaddedSite n a = chainMomentumSite n ⟨a-1, by omega⟩ := by
  unfold chainPaddedSite
  rw [dif_pos ⟨ha,ha'⟩]

/-- The physical site transfer extends by zero to the two endpoints. -/
theorem concretePaddedSite_transfer (n a b : ℕ) (w : ℝ)
    (ha : a ≤ n+2) (hb : b ≤ n+2) :
    channelFunctional (chainPaddedSite n a) (chainPaddedSite n b)
      (causalResolvent (concreteMatchedGenerator (n+1)) w) =
      matchedMomentumTransfer w ((n+2 : ℕ) : ℤ) (a : ℤ) (b : ℤ) := by
  by_cases ha0 : a = 0
  · subst a
    rw [chainPaddedSite_left, channelFunctional_apply, inner_zero_left,
      Nat.cast_zero, matchedMomentumTransfer_left _ _ _ (by positivity)]
  by_cases haN : a = n+2
  · subst a
    rw [chainPaddedSite_right, channelFunctional_apply, inner_zero_left,
      matchedMomentumTransfer_right _ _ _ (by exact_mod_cast hb)]
  by_cases hb0 : b = 0
  · subst b
    rw [chainPaddedSite_left, channelFunctional_apply, map_zero, inner_zero_right,
      Nat.cast_zero, matchedMomentumTransfer_symm w _ (a : ℤ) 0,
      matchedMomentumTransfer_left _ _ _ (by positivity)]
  by_cases hbN : b = n+2
  · subst b
    rw [chainPaddedSite_right, channelFunctional_apply, map_zero, inner_zero_right,
      matchedMomentumTransfer_symm w _ (a : ℤ) _,
      matchedMomentumTransfer_right _ _ _ (by exact_mod_cast ha)]
  rw [chainPaddedSite_interior n a (by omega) (by omega),
    chainPaddedSite_interior n b (by omega) (by omega),
    concreteSite_transfer]
  change matchedMomentumTransfer w ((n+2 : ℕ) : ℤ)
    (((a-1 : ℕ) : ℤ)+1) (((b-1 : ℕ) : ℤ)+1) = _
  rw [show (((a-1 : ℕ) : ℤ)+1) = (a : ℤ) by omega,
    show (((b-1 : ℕ) : ℤ)+1) = (b : ℤ) by omega]

def chainPaddedBond (n a : ℕ) : ChainEnergySpace (n+1) :=
  normalizedDifference (chainPaddedSite n a) (chainPaddedSite n (a+1))

theorem concretePaddedBond_transfer (n a b : ℕ) (w : ℝ)
    (ha : a ≤ n+1) (hb : b ≤ n+1) :
    channelFunctional (chainPaddedBond n a) (chainPaddedBond n b)
      (causalResolvent (concreteMatchedGenerator (n+1)) w) =
      matchedPhysicalBond w ((n+2 : ℕ) : ℤ) (a : ℤ) (b : ℤ) := by
  unfold chainPaddedBond
  rw [normalizedDifference_transfer,
    concretePaddedSite_transfer n a b w (by omega) (by omega),
    concretePaddedSite_transfer n (a+1) b w (by omega) (by omega),
    concretePaddedSite_transfer n a (b+1) w (by omega) (by omega),
    concretePaddedSite_transfer n (a+1) (b+1) w (by omega) (by omega)]
  simp only [Nat.cast_succ, matchedPhysicalBond]

def concretePaddedConductance (n a b : ℕ) : ℝ :=
  2*(channelFunctional (chainPaddedBond n a) (chainPaddedBond n a)
    (channelGramian (concreteMatchedGenerator (n+1)) (chainPaddedBond n b) 2)).re

theorem concretePaddedConductance_upper (n a b : ℕ) (hab : a < b) (hb : b ≤ n+1) :
    concretePaddedConductance n a b ≤
      144/(((b-a : ℕ):ℝ)^2*Real.sqrt (((b-a : ℕ):ℝ)/3)) := by
  unfold concretePaddedConductance
  have h := channelGramian_internal_upper (concreteMatchedGenerator (n+1))
    (chainPaddedBond n a) (chainPaddedBond n b) 2 (n+2) a b
    (concreteMatchedGenerator_exp_contraction (n+1)) (by norm_num)
    hab (by omega) (fun w => concretePaddedBond_transfer n a b w (by omega) hb)
  have hh := mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2)
  calc
    _ ≤ 2*(2*36/(((b-a : ℕ):ℝ)^2*Real.sqrt (((b-a : ℕ):ℝ)/3))) := hh
    _ = _ := by rw [← mul_div_assoc]; norm_num

/-- Actual physical channel (weight one at a bath, two internally). -/
def chainPhysicalChannel (n a : ℕ) : ChainEnergySpace (n+1) :=
  if a = 0 then chainMomentumSite n 0
  else if a = n+1 then chainMomentumSite n (Fin.last n)
  else chainPaddedBond n a

def chainPhysicalWeight (n a : ℕ) : ℝ :=
  if a = 0 ∨ a = n+1 then 1 else 2

def chainChannelScale (n a : ℕ) : ℂ :=
  if a = 0 then -(((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
  else if a = n+1 then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else 1

theorem chainPaddedBond_eq_scaled (n a : ℕ) :
    chainPaddedBond n a = chainChannelScale n a • chainPhysicalChannel n a := by
  by_cases h0 : a = 0
  · subst a
    rw [chainPaddedBond, chainPaddedSite_left, chainPaddedSite_interior n 1 (by omega) (by omega)]
    simp [chainChannelScale, chainPhysicalChannel, normalizedDifference, smul_neg, neg_smul]
  by_cases hN : a = n+1
  · subst a
    have hs : chainPaddedSite n (n+1) = chainMomentumSite n (Fin.last n) := by
      rw [chainPaddedSite_interior n (n+1) (by omega) (by omega)]
      congr 1
    have hz : chainPaddedSite n (n+1+1) = 0 := chainPaddedSite_right n
    rw [chainPaddedBond, hs, hz]
    simp [chainChannelScale, chainPhysicalChannel, normalizedDifference]
  simp [chainChannelScale, chainPhysicalChannel, h0, hN]

theorem chainChannelScale_sq (n a : ℕ) :
    ‖chainChannelScale n a‖^2 = chainPhysicalWeight n a/2 := by
  have hs : ((Real.sqrt 2)⁻¹)^2 = (1:ℝ)/2 := by
    rw [inv_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hnon : 0 ≤ (Real.sqrt 2)⁻¹ := by positivity
  by_cases h0 : a = 0
  · simp [chainChannelScale, chainPhysicalWeight, h0, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hnon, hs]
  by_cases hN : a = n+1
  · simp [chainChannelScale, chainPhysicalWeight, h0, hN, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hnon, hs]
  simp [chainChannelScale, chainPhysicalWeight, h0, hN]

section Scale
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] [Nontrivial E]

theorem channelFunctional_scaled_norm_sq (u v : E) (s t : ℂ) (U : E →L[ℂ] E) :
    ‖channelFunctional (s • u) (t • v) U‖^2 =
      (‖s‖^2*‖t‖^2)*‖channelFunctional u v U‖^2 := by
  simp only [channelFunctional_apply, map_smul, inner_smul_left, inner_smul_right,
    norm_mul]
  rw [show ‖(starRingEnd ℂ) s‖ = ‖s‖ from norm_star s]
  ring

theorem channelGramian_weight_rescale (F : E →L[ℂ] E) (u v : E) (s t : ℂ)
    (c d : ℝ) (hc : ‖NormedSpace.exp F‖ < 1)
    (hs : ‖s‖^2 = c/2) (ht : ‖t‖^2 = d/2) :
    2*(channelFunctional (s • u) (s • u) (channelGramian F (t • v) 2)).re =
      c*(channelFunctional u u (channelGramian F v d)).re := by
  rw [channelGramian_quadratic F (s • u) (t • v) 2 hc,
    channelGramian_quadratic F u v d hc]
  simp_rw [channelFunctional_scaled_norm_sq, hs, ht, integral_const_mul]
  ring

end Scale

def concretePhysicalConductance (n a b : ℕ) : ℝ :=
  chainPhysicalWeight n a*
    (channelFunctional (chainPhysicalChannel n a) (chainPhysicalChannel n a)
      (channelGramian (concreteMatchedGenerator (n+1))
        (chainPhysicalChannel n b) (chainPhysicalWeight n b))).re

theorem concretePhysicalConductance_eq_padded (n a b : ℕ) :
    concretePhysicalConductance n a b = concretePaddedConductance n a b := by
  unfold concretePhysicalConductance concretePaddedConductance
  rw [chainPaddedBond_eq_scaled, chainPaddedBond_eq_scaled n b]
  symm
  exact channelGramian_weight_rescale _ _ _ _ _ _ _
    (concreteMatchedGenerator_exp_contraction (n+1))
    (chainChannelScale_sq n a) (chainChannelScale_sq n b)

/-- Uniform upper estimate for all distinct ordered channels,
including the two baths, with their actual weights. -/
theorem concretePhysicalConductance_upper (n a b : ℕ) (hab : a < b) (hb : b ≤ n+1) :
    concretePhysicalConductance n a b ≤
      144/(((b-a : ℕ):ℝ)^2*Real.sqrt (((b-a : ℕ):ℝ)/3)) := by
  rw [concretePhysicalConductance_eq_padded]
  exact concretePaddedConductance_upper n a b hab hb

end
end PC631
