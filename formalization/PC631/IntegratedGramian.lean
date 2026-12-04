import PC631.CausalResolvent
import PC631.GramianIdentities
import PC631.LyapunovStability

/-!
# Time-integrated Gramians and channel Parseval

The forward Gramian is the Bochner integral of the two-sided flow,
not an independently assumed solution of its Lyapunov equation.
Strict one-step contraction supplies integrability. The rank-one
channel sandwich identifies its quadratic form with the squared
causal response, and the angular Parseval lemma supplies the exact
frequency prefactor.

The concrete complex HCME generator, contraction of that generator,
and matching its channel resolvent with the explicit scalar block
solution remain to be instantiated.
-/

open MeasureTheory Filter Set NormedSpace InnerProductSpace
open scoped Topology ComplexInnerProductSpace ComplexConjugate

namespace PC631
noncomputable section

section Algebra
variable {R : Type*} [NormedRing R] [NormOneClass R]
  [NormedAlgebra ℝ R] [CompleteSpace R]

def gramianIntegrand (F Ft Q : R) (t : ℝ) : R :=
  timePropagator F t * Q * timePropagator Ft t

def integratedGramian (F Ft Q : R) : R :=
  ∫ t in Ioi (0 : ℝ), gramianIntegrand F Ft Q t

theorem gramianIntegrand_integrable (F Ft Q : R)
    (hF : ‖exp F‖ < 1) (hFt : ‖exp Ft‖ < 1) :
    IntegrableOn (gramianIntegrand F Ft Q) (Ioi (0 : ℝ)) := by
  obtain ⟨C,a,hC,ha,hb⟩ := timePropagator_exp_decay F hF
  obtain ⟨D,b,hD,hb',hd⟩ := timePropagator_exp_decay Ft hFt
  have hi := (integrableOn_exp_mul_Ioi
    (show a+b < 0 by linarith) 0).const_mul (C*‖Q‖*D)
  have hm : Continuous (gramianIntegrand F Ft Q) :=
    ((timePropagator_continuous F).mul continuous_const).mul
      (timePropagator_continuous Ft)
  apply hi.mono' hm.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ))
    (s := Ioi (0 : ℝ)) measurableSet_Ioi] with t ht
  calc
    _ ≤ (‖timePropagator F t‖*‖Q‖)*‖timePropagator Ft t‖ :=
      (norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ (C*Real.exp (a*t)*‖Q‖)*(D*Real.exp (b*t)) := by
      gcongr
      · exact hb t ht.le
      · exact hd t ht.le
    _ = _ := by
      rw [add_mul, Real.exp_add]
      ring

theorem gramianIntegrand_tendsto_zero (F Ft Q : R)
    (hF : ‖exp F‖ < 1) (hFt : ‖exp Ft‖ < 1) :
    Tendsto (gramianIntegrand F Ft Q) atTop (𝓝 0) := by
  have h := ((timePropagator_tendsto_zero F hF).mul
    (tendsto_const_nhds : Tendsto (fun _ : ℝ => Q) atTop (𝓝 Q))).mul
    (timePropagator_tendsto_zero Ft hFt)
  change Tendsto (fun t => timePropagator F t * Q * timePropagator Ft t) atTop (𝓝 0)
  simpa using h

theorem integratedGramian_lyapunov (F Ft Q : R)
    (hF : ‖exp F‖ < 1) (hFt : ‖exp Ft‖ < 1) :
    F*integratedGramian F Ft Q+integratedGramian F Ft Q*Ft = -Q := by
  let L := ContinuousLinearMap.mul ℝ R F +
    (ContinuousLinearMap.mul ℝ R).flip Ft
  have hi := gramianIntegrand_integrable F Ft Q hF hFt
  have hz := gramianIntegrand_tendsto_zero F Ft Q hF hFt
  have hder (t : ℝ) : HasDerivAt (gramianIntegrand F Ft Q)
      (L (gramianIntegrand F Ft Q t)) t := by
    have h := ((hasDerivAt_exp_smul_const' F t).mul_const Q).mul
      (hasDerivAt_exp_smul_const Ft t)
    convert h using 1 <;> try rfl
    change F * (exp (t • F) * Q * exp (t • Ft)) +
      (exp (t • F) * Q * exp (t • Ft)) * Ft = _
    noncomm_ring
  have h := integral_Ioi_of_hasDerivAt_of_tendsto'
    (f := gramianIntegrand F Ft Q)
    (fun t _ => hder t) (L.integrable_comp hi) hz
  rw [L.integral_comp_comm hi] at h
  change F*integratedGramian F Ft Q+integratedGramian F Ft Q*Ft =
    0-gramianIntegrand F Ft Q 0 at h
  simpa [gramianIntegrand, timePropagator, NormedSpace.exp_zero] using h

end Algebra

section Hilbert
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] [Nontrivial E]

def channelFunctional (u v : E) : (E →L[ℂ] E) →L[ℂ] ℂ :=
  (innerSL ℂ u).comp (ContinuousLinearMap.apply ℂ E v)

theorem channelFunctional_apply (u v : E) (U : E →L[ℂ] E) :
    channelFunctional u v U = inner ℂ u (U v) := rfl

theorem adjoint_timePropagator (F : E →L[ℂ] E) (t : ℝ) :
    star (timePropagator F t) = timePropagator (star F) t := by
  unfold timePropagator
  rw [star_exp, star_smul]
  simp

theorem adjoint_exp_contraction (F : E →L[ℂ] E) (hc : ‖exp F‖ < 1) :
    ‖exp (star F)‖ < 1 := by rw [← star_exp, norm_star]; exact hc

/-- Actual positive Gramian with the manuscript's factor 2c_b. -/
def channelGramian (F : E →L[ℂ] E) (v : E) (c : ℝ) : E →L[ℂ] E :=
  (2*c) • integratedGramian F (star F) (rankOne ℂ v v)

theorem channelGramian_lyapunov (F : E →L[ℂ] E) (v : E) (c : ℝ)
    (hc : ‖exp F‖ < 1) :
    F*channelGramian F v c+channelGramian F v c*star F =
      (-2*c) • rankOne ℂ v v := by
  unfold channelGramian
  rw [mul_smul_comm, smul_mul_assoc, ← smul_add,
    integratedGramian_lyapunov F (star F) _ hc (adjoint_exp_contraction F hc)]
  rw [smul_neg, ← neg_smul]
  congr 1
  ring

theorem rankOne_channel_square (U : E →L[ℂ] E) (u v : E) :
    channelFunctional u u (U*rankOne ℂ v v*star U) =
      ((‖channelFunctional u v U‖^2 : ℝ) : ℂ) := by
  rw [ContinuousLinearMap.star_eq_adjoint]
  simp only [ContinuousLinearMap.mul_def, comp_rankOne, rankOne_comp,
    ContinuousLinearMap.adjoint_adjoint, channelFunctional_apply]
  rw [inner_right_rankOne_apply, ← inner_conj_symm (U v) u, Complex.mul_conj'] <;> norm_cast

theorem channelGramian_quadratic (F : E →L[ℂ] E) (u v : E) (c : ℝ)
    (hc : ‖exp F‖ < 1) :
    (channelFunctional u u (channelGramian F v c)).re =
      2*c*(∫ t in Ioi (0 : ℝ), ‖channelFunctional u v (timePropagator F t)‖^2) := by
  let L := (Complex.reCLM).comp ((channelFunctional u u).restrictScalars ℝ)
  have hi := gramianIntegrand_integrable F (star F) (rankOne ℂ v v)
    hc (adjoint_exp_contraction F hc)
  have hL := L.integral_comp_comm hi
  change (∫ t in Ioi (0 : ℝ),
      (channelFunctional u u (gramianIntegrand F (star F) (rankOne ℂ v v) t)).re) =
    (channelFunctional u u (integratedGramian F (star F) (rankOne ℂ v v))).re at hL
  unfold channelGramian
  change L ((2*c) • integratedGramian F (star F) (rankOne ℂ v v)) = _
  rw [map_smul]
  change (2*c)*((channelFunctional u u
    (integratedGramian F (star F) (rankOne ℂ v v))).re) = _
  rw [← hL]
  congr 1
  apply integral_congr_ae
  filter_upwards [] with t
  unfold gramianIntegrand
  rw [← adjoint_timePropagator F t, rankOne_channel_square]
  exact Complex.ofReal_re _

theorem causalChannel_square_integrable (F : E →L[ℂ] E) (u v : E)
    (hc : ‖exp F‖ < 1) :
    Integrable (fun t : ℝ => ‖causalChannel F (channelFunctional u v) t‖^2) := by
  let L := channelFunctional u v
  obtain ⟨C,a,hC,ha,hb⟩ := timePropagator_exp_decay F hc
  have hi := (integrableOn_exp_mul_Ioi (show 2*a < 0 by linarith) 0).const_mul
    ((‖L‖*C)^2)
  have hm : Continuous (fun t : ℝ => ‖L (timePropagator F t)‖^2) :=
    (L.continuous.comp (timePropagator_continuous F)).norm.pow 2
  have hs : IntegrableOn (fun t : ℝ => ‖L (timePropagator F t)‖^2) (Ioi 0) := by
    apply hi.mono' hm.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ))
      (s := Ioi (0 : ℝ)) measurableSet_Ioi] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have h := (L.le_opNorm (timePropagator F t)).trans
      (mul_le_mul_of_nonneg_left (hb t ht.le) (norm_nonneg L))
    calc
      _ ≤ (‖L‖*(C*Real.exp (a*t)))^2 :=
        pow_le_pow_left₀ (norm_nonneg _) h 2
      _ = _ := by rw [show 2*a*t=a*t+a*t by ring, Real.exp_add]; ring
  have he : (fun t : ℝ => ‖causalChannel F L t‖^2) =
      (Ioi (0 : ℝ)).indicator (fun t : ℝ => ‖L (timePropagator F t)‖^2) := by
    funext t
    by_cases ht : t ∈ Ioi (0 : ℝ) <;> simp [causalChannel, ht]
  change Integrable (fun t : ℝ => ‖causalChannel F L t‖^2)
  rw [he]
  exact (integrable_indicator_iff measurableSet_Ioi).2 hs

theorem causalChannel_memLp_two (F : E →L[ℂ] E) (u v : E)
    (hc : ‖exp F‖ < 1) :
    MemLp (causalChannel F (channelFunctional u v)) 2 volume :=
  (memLp_two_iff_integrable_sq_norm
    (causalChannel_integrable F (channelFunctional u v) hc).aestronglyMeasurable).2
    (causalChannel_square_integrable F u v hc)

/-- A genuine Gramian coefficient is the squared causal channel
integral. Unlike a pointwise Green identity, this identifies the
time-integrated physical observable. -/
theorem channelGramian_causal_energy (F : E →L[ℂ] E) (u v : E) (c : ℝ)
    (hc : ‖exp F‖ < 1) :
    (channelFunctional u u (channelGramian F v c)).re =
      2*c*(∫ t : ℝ, ‖causalChannel F (channelFunctional u v) t‖^2) := by
  rw [channelGramian_quadratic F u v c hc]
  congr 1
  have he : (fun t : ℝ => ‖causalChannel F (channelFunctional u v) t‖^2) =
      (Ioi (0 : ℝ)).indicator
        (fun t : ℝ => ‖channelFunctional u v (timePropagator F t)‖^2) := by
    funext t
    by_cases ht : t ∈ Ioi (0 : ℝ) <;> simp [causalChannel, ht]
  rw [he, integral_indicator measurableSet_Ioi]

/-- Transfer the already verified internal frequency estimate to the
Gramian without assuming the time integrability or Parseval identity.
Only the concrete channel resolvent identification and contraction
remain as premises. -/
theorem channelGramian_internal_upper (F : E →L[ℂ] E) (u v : E) (c : ℝ)
    (ell i j : ℕ) (hc : ‖exp F‖ < 1) (hc' : 0 ≤ c)
    (hij : i < j) (hj : j < ell)
    (htransfer : ∀ w, channelFunctional u v (causalResolvent F w) =
      matchedPhysicalBond w (ell : ℤ) (i : ℤ) (j : ℤ)) :
    (channelFunctional u u (channelGramian F v c)).re ≤
      c*36/(((j-i : ℕ):ℝ)^2*Real.sqrt (((j-i : ℕ):ℝ)/3)) := by
  let f := causalChannel F (channelFunctional u v)
  have hT (w : ℝ) : angularFourier f w =
      matchedPhysicalBond w (ell : ℤ) (i : ℤ) (j : ℤ) :=
    (causalChannel_fourier F (channelFunctional u v) w hc).trans (htransfer w)
  have h := matched_response_time_energy_upper ell i j f hij hj
    (causalChannel_integrable F (channelFunctional u v) hc)
    (causalChannel_memLp_two F u v hc) hT
  rw [channelGramian_causal_energy F u v c hc]
  have hh := mul_le_mul_of_nonneg_left h hc'
  calc
    2*c*(∫ t : ℝ, ‖f t‖^2) = c*(2*(∫ t : ℝ, ‖f t‖^2)) :=
      (mul_assoc 2 c _).trans (mul_left_comm 2 c _)
    _ ≤ c*(36/(((j-i : ℕ):ℝ)^2*Real.sqrt (((j-i : ℕ):ℝ)/3))) := hh
    _ = _ := (mul_div_assoc c 36 _).symm

end Hilbert
end
end PC631
