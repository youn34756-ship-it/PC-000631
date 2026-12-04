import PC631.ConcreteMomentumResponse

/-!
# Physical internal-bond Gramian bound

For K = lambda = gamma = 1, each internal channel is
(b_i - b_(i+1))/sqrt(2) and its channel weight is 2. The four-entry
identity derives the scalar mixed difference from the actual physical
causal resolvent. The existing integral estimate then applies without
an independent transfer or contraction hypothesis. The constant here
need not be sharp. This is the internal/internal upper estimate only;
bath edges, lower bounds, and the continuum limit remain separate.
-/

open NormedSpace InnerProductSpace
open scoped ComplexInnerProductSpace

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 2000
set_option backward.isDefEq.respectTransparency false

namespace PC631
noncomputable section

section Abstract
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] [Nontrivial E]

def normalizedDifference (u v : E) : E :=
  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (u-v)

theorem normalizedDifference_transfer (a b c d : E) (U : E →L[ℂ] E) :
    channelFunctional (normalizedDifference a b) (normalizedDifference c d) U =
      (channelFunctional a c U - channelFunctional b c U -
        channelFunctional a d U + channelFunctional b d U)/2 := by
  let s : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
  have hsq : ((Real.sqrt 2)⁻¹)^2 = (1:ℝ)/2 := by
    rw [inv_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hs : star s * s = (1:ℂ)/2 := by
    have ht : star s = s := by simp [s]
    rw [ht, ← pow_two]
    dsimp only [s]
    rw [← Complex.ofReal_pow, hsq] <;> norm_num
  simp only [normalizedDifference, channelFunctional_apply, map_smul, map_sub,
    inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right]
  change s * (star s * (inner ℂ a (U c) - inner ℂ b (U c)) -
    star s * (inner ℂ a (U d) - inner ℂ b (U d))) = _
  rw [mul_sub, ← mul_assoc, ← mul_assoc, mul_comm s (star s), hs]
  ring

end Abstract

/-- Bond i connects physical momentum sites i+1 and i+2. -/
def chainMomentumBond (n : ℕ) (i : Fin n) : ChainEnergySpace (n+1) :=
  normalizedDifference (chainMomentumSite n i.castSucc) (chainMomentumSite n i.succ)

theorem concreteBond_transfer (n : ℕ) (w : ℝ) (i j : Fin n) :
    channelFunctional (chainMomentumBond n i) (chainMomentumBond n j)
      (causalResolvent (concreteMatchedGenerator (n+1)) w) =
        matchedPhysicalBond w ((n+2 : ℕ) : ℤ)
          ((i.val : ℤ)+1) ((j.val : ℤ)+1) := by
  unfold chainMomentumBond
  rw [normalizedDifference_transfer]
  simp only [concreteSite_transfer, Fin.val_castSucc, Fin.val_succ, Nat.cast_succ,
    matchedPhysicalBond]

/-- A physical integrated Gramian coefficient for every ordered pair
of distinct internal bonds. The estimate is uniform in chain length. -/
theorem concreteBond_gramian_upper (n : ℕ) (i j : Fin n) (hij : i < j)
    (c : ℝ) (hc : 0 ≤ c) :
    (channelFunctional (chainMomentumBond n i) (chainMomentumBond n i)
      (channelGramian (concreteMatchedGenerator (n+1)) (chainMomentumBond n j) c)).re ≤
      c*36/(((j.val-i.val : ℕ):ℝ)^2*Real.sqrt (((j.val-i.val : ℕ):ℝ)/3)) := by
  have h := channelGramian_internal_upper (concreteMatchedGenerator (n+1))
    (chainMomentumBond n i) (chainMomentumBond n j) c (n+2) (i.val+1) (j.val+1)
    (concreteMatchedGenerator_exp_contraction (n+1)) hc
    (by change i.val < j.val at hij; omega) (by omega)
    (by intro w; simpa only [Nat.cast_succ] using concreteBond_transfer n w i j)
  rw [show j.val+1-(i.val+1)=j.val-i.val by omega] at h
  exact h

/-- Actual reciprocal-network conductance for the internal channels
at the selected mechanical parameters: c_i = c_j = 2. -/
def concreteInternalConductance (n : ℕ) (i j : Fin n) : ℝ :=
  2*(channelFunctional (chainMomentumBond n i) (chainMomentumBond n i)
    (channelGramian (concreteMatchedGenerator (n+1)) (chainMomentumBond n j) 2)).re

theorem concreteInternalConductance_upper (n : ℕ) (i j : Fin n) (hij : i < j) :
    concreteInternalConductance n i j ≤
      144/(((j.val-i.val : ℕ):ℝ)^2*Real.sqrt (((j.val-i.val : ℕ):ℝ)/3)) := by
  unfold concreteInternalConductance
  have h := mul_le_mul_of_nonneg_left
    (concreteBond_gramian_upper n i j hij 2 (by norm_num)) (by norm_num : (0:ℝ) ≤ 2)
  calc
    _ ≤ 2*(2*36/(((j.val-i.val : ℕ):ℝ)^2*Real.sqrt (((j.val-i.val : ℕ):ℝ)/3))) := h
    _ = _ := by rw [← mul_div_assoc]; norm_num

end
end PC631
