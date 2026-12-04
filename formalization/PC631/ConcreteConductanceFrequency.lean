import PC631.ConcreteBoundaryConductance

/-!
# Exact physical conductance frequency integral and reciprocity

The padded channels all carry weight two, including the rescaled bath
channels. Parseval therefore gives the exact factor 4/pi in front of
the squared scalar transfer integral. Symmetry of the explicit Green
function then implies reciprocal physical conductance.
-/

open NormedSpace MeasureTheory
open scoped ComplexInnerProductSpace

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 2000
set_option backward.isDefEq.respectTransparency false

namespace PC631
noncomputable section

theorem matchedPhysicalBond_symm (w : ℝ) (ell i j : ℤ) :
    matchedPhysicalBond w ell i j = matchedPhysicalBond w ell j i := by
  unfold matchedPhysicalBond
  rw [matchedMomentumTransfer_symm w ell j i,
    matchedMomentumTransfer_symm w ell (j+1) i,
    matchedMomentumTransfer_symm w ell j (i+1),
    matchedMomentumTransfer_symm w ell (j+1) (i+1)]
  ring

theorem matchedPhysicalBond_measurable (ell a b : ℕ) (hab : a < b) (hb : b < ell) :
    Measurable (fun w : ℝ => matchedPhysicalBond w (ell:ℤ) (a:ℤ) (b:ℤ)) := by
  simp_rw [matchedPhysicalBond_eq_transfer_all _ ell a b hab hb]
  unfold matchedBondTransfer matchedBondPrefactor matchedR matchedA matchedZ
  fun_prop

theorem concretePaddedConductance_frequency (n a b : ℕ) (H : ℝ → ℂ)
    (hm : Measurable H) (hi : Integrable (fun w => ‖H w‖^2))
    (hH : ∀ w, channelFunctional (chainPaddedBond n a) (chainPaddedBond n b)
      (causalResolvent (concreteMatchedGenerator (n+1)) w) = H w) :
    concretePaddedConductance n a b =
      (4/Real.pi)*(∫ w : ℝ, ‖H w‖^2) := by
  let F := concreteMatchedGenerator (n+1)
  let u := chainPaddedBond n a
  let v := chainPaddedBond n b
  let f := causalChannel F (channelFunctional u v)
  have hc : ‖NormedSpace.exp F‖ < 1 := concreteMatchedGenerator_exp_contraction (n+1)
  have hT (w : ℝ) : angularFourier f w = H w :=
    (causalChannel_fourier F (channelFunctional u v) w hc).trans (hH w)
  have h := angular_parseval_of_transfer f H
    (causalChannel_integrable F (channelFunctional u v) hc)
    (causalChannel_memLp_two F u v hc) hm hi hT
  unfold concretePaddedConductance
  rw [channelGramian_causal_energy F u v 2 hc]
  change 2*(2*2*(∫ t : ℝ, ‖f t‖^2)) = _
  calc
    _ = 4*(2*(∫ t : ℝ, ‖f t‖^2)) := by ring
    _ = _ := by rw [h]; ring

theorem concretePhysicalConductance_frequency_of_lt (n a b : ℕ)
    (hab : a < b) (hb : b ≤ n+1) :
    concretePhysicalConductance n a b =
      (4/Real.pi)*matchedFrequencyIntegral (n+2) (b-a) (2*a+1) (2*(n+2-b)-1) := by
  rw [concretePhysicalConductance_eq_padded]
  let H : ℝ → ℂ := fun w => matchedPhysicalBond w ((n+2:ℕ):ℤ) (a:ℤ) (b:ℤ)
  have hm : Measurable H := matchedPhysicalBond_measurable (n+2) a b hab (by omega)
  have hi : Integrable (fun w => ‖H w‖^2) := matchedPhysicalBond_integrable (n+2) a b hab (by omega)
  rw [concretePaddedConductance_frequency n a b H hm hi
    (fun w => concretePaddedBond_transfer n a b w (by omega) hb)]
  have he : H = fun w => matchedBondTransfer w (n+2) (b-a) (2*a+1) (2*(n+2-b)-1) :=
    funext (fun w => matchedPhysicalBond_eq_transfer_all w (n+2) a b hab (by omega))
  rw [he]
  rfl

theorem concretePhysicalConductance_nonneg (n a b : ℕ) :
    0 ≤ concretePhysicalConductance n a b := by
  rw [concretePhysicalConductance_eq_padded]
  unfold concretePaddedConductance
  rw [channelGramian_causal_energy _ _ _ _ (concreteMatchedGenerator_exp_contraction (n+1))]
  positivity

theorem concretePhysicalConductance_symm (n a b : ℕ) (ha : a ≤ n+1) (hb : b ≤ n+1) :
    concretePhysicalConductance n a b = concretePhysicalConductance n b a := by
  suffices h : ∀ i j : ℕ, i < j → j ≤ n+1 →
      concretePhysicalConductance n i j = concretePhysicalConductance n j i by
    rcases lt_trichotomy a b with hab | hab | hab
    · exact h a b hab hb
    · subst b; rfl
    · exact (h b a hab ha).symm
  intro i j hij hj
  simp only [concretePhysicalConductance_eq_padded]
  let H : ℝ → ℂ := fun w => matchedPhysicalBond w ((n+2:ℕ):ℤ) (i:ℤ) (j:ℤ)
  have hm : Measurable H := matchedPhysicalBond_measurable (n+2) i j hij (by omega)
  have hi : Integrable (fun w => ‖H w‖^2) := matchedPhysicalBond_integrable (n+2) i j hij (by omega)
  have h1 := concretePaddedConductance_frequency n i j H hm hi
    (fun w => concretePaddedBond_transfer n i j w (by omega) hj)
  have h2 := concretePaddedConductance_frequency n j i H hm hi
    (fun w => (concretePaddedBond_transfer n j i w hj (by omega)).trans
      (matchedPhysicalBond_symm w _ _ _))
  exact h1.trans h2.symm

end
end PC631
