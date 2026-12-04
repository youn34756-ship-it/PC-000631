import PC631.AngularParseval
import PC631.DampedContraction

/-!
# Causal resolvent from contractivity

A one-step strict contraction gives a continuous-time exponential
envelope via the semigroup law and the integer part of time. This
proves the integrability and vanishing boundary term in the resolvent
integral, rather than assuming them.

For a complex Banach algebra with compatible real scalars, a purely
imaginary scalar shift preserves the norm of the propagator. The
Laplace integral is then a genuine two-sided inverse at every real
frequency. Applying a continuous complex-linear channel functional
gives the angular Fourier transform of the zero-extended response.

The physical HCME generator's concrete complex realization, strict
contraction for that realization, and its scalar block-resolvent
identification still have to be proved. These are not new axioms.
-/

open MeasureTheory Filter Set NormedSpace
open scoped Topology

namespace PC631
noncomputable section

section RealAlgebra
variable {R : Type*} [NormedRing R] [NormOneClass R]
  [NormedAlgebra ℝ R] [CompleteSpace R]

def timePropagator (F : R) (t : ℝ) : R := exp (t • F)

theorem timePropagator_continuous (F : R) :
    Continuous (timePropagator F) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  exact (hasDerivAt_exp_smul_const F t).continuousAt

theorem timePropagator_add (F : R) (s t : ℝ) :
    timePropagator F (s+t) = timePropagator F s * timePropagator F t := by
  unfold timePropagator
  rw [add_smul]
  exact exp_add_of_commute_of_mem_ball (𝕂 := ℝ)
    (((Commute.refl F).smul_left s).smul_right t)
    ((expSeries_radius_eq_top ℝ R).symm ▸ edist_lt_top _ _)
    ((expSeries_radius_eq_top ℝ R).symm ▸ edist_lt_top _ _)

theorem timePropagator_nat (F : R) (n : ℕ) :
    timePropagator F (n : ℝ) = (exp F)^n := by
  induction n with
  | zero => simp [timePropagator, exp_zero]
  | succ n ih =>
    rw [Nat.cast_succ, timePropagator_add, ih, pow_succ]
    simp [timePropagator]

/-- No spectral decay assumption beyond the one-step norm contraction. -/
theorem timePropagator_exp_decay (F : R) (hc : ‖exp F‖ < 1) :
    ∃ C a : ℝ, 0 < C ∧ a < 0 ∧
      ∀ t : ℝ, 0 ≤ t → ‖timePropagator F t‖ ≤ C * Real.exp (a*t) := by
  let q : ℝ := (1+‖exp F‖)/2
  have hq : 0 < q := by dsimp [q]; positivity
  have hq1 : q < 1 := by dsimp [q]; linarith
  have hEq : ‖exp F‖ ≤ q := by dsimp [q]; linarith
  let a := Real.log q
  have ha : a < 0 := Real.log_neg hq hq1
  obtain ⟨s, hs, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc (0 : ℝ) 1).Nonempty from ⟨0, by norm_num⟩)
    (timePropagator_continuous F).norm.continuousOn
  let B : ℝ := ‖timePropagator F s‖+1
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨B/q, a, by positivity, ha, ?_⟩
  intro t ht
  let n := ⌊t⌋₊
  let u := t-(n : ℝ)
  have hnle : (n : ℝ) ≤ t := Nat.floor_le ht
  have hnlt : t < (n : ℝ)+1 := Nat.lt_floor_add_one t
  have hu : u ∈ Icc (0 : ℝ) 1 := ⟨by dsimp [u]; linarith, by dsimp [u]; linarith⟩
  have hBu : ‖timePropagator F u‖ ≤ B := (hmax hu).trans (by dsimp [B]; linarith)
  have ht' : t = (n : ℝ)+u := by dsimp [u]; ring
  have hp : q^n = Real.exp (a*(n : ℝ)) := by
    dsimp [a]
    rw [mul_comm, Real.exp_nat_mul, Real.exp_log hq]
  have hphase : Real.exp (a*(n : ℝ)) ≤ Real.exp (a*t)/q := by
    have hh : a*(n : ℝ) ≤ a*t-a := by
      have h := mul_le_mul_of_nonpos_left (show t-1 ≤ (n : ℝ) by linarith) ha.le
      linarith
    apply (Real.exp_le_exp.mpr hh).trans_eq
    rw [Real.exp_sub]
    dsimp [a]
    rw [Real.exp_log hq]
  calc
    _ = ‖timePropagator F (n : ℝ) * timePropagator F u‖ := by
      rw [← timePropagator_add, ← ht']
    _ ≤ ‖timePropagator F (n : ℝ)‖ * ‖timePropagator F u‖ := norm_mul_le _ _
    _ ≤ q^n*B := by
      apply mul_le_mul _ hBu (norm_nonneg _) (by positivity)
      rw [timePropagator_nat]
      exact (norm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) hEq _)
    _ = B*Real.exp (a*(n : ℝ)) := by rw [hp]; ring
    _ ≤ B*(Real.exp (a*t)/q) := mul_le_mul_of_nonneg_left hphase hB.le
    _ = _ := by ring

theorem timePropagator_integrableOn (F : R) (hc : ‖exp F‖ < 1) :
    IntegrableOn (timePropagator F) (Ioi (0 : ℝ)) := by
  obtain ⟨C,a,hC,ha,hb⟩ := timePropagator_exp_decay F hc
  have hi := (integrableOn_exp_mul_Ioi ha 0).const_mul C
  apply hi.mono' (timePropagator_continuous F).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ))
    (s := Ioi (0 : ℝ)) measurableSet_Ioi] with t ht
  exact hb t ht.le

theorem timePropagator_tendsto_zero (F : R) (hc : ‖exp F‖ < 1) :
    Tendsto (timePropagator F) atTop (𝓝 0) := by
  obtain ⟨C,a,hC,ha,hb⟩ := timePropagator_exp_decay F hc
  have h := Real.tendsto_exp_atBot.comp
    ((tendsto_const_mul_atBot_of_neg ha).2
      (tendsto_id : Tendsto (id : ℝ → ℝ) atTop atTop))
  have hh : Tendsto (fun t : ℝ => C*Real.exp (a*t)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, id_eq, mul_zero] using
      tendsto_const_nhds.mul h
  apply squeeze_zero_norm' _ hh
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  exact hb t ht

/-- The improper integral has exactly the derivative boundary term
-1, on both sides of the generator. -/
theorem timePropagator_integral_inverse (F : R) (hc : ‖exp F‖ < 1) :
    (-F)*(∫ t in Ioi (0 : ℝ), timePropagator F t) = 1 ∧
    (∫ t in Ioi (0 : ℝ), timePropagator F t)*(-F) = 1 := by
  have hi := timePropagator_integrableOn F hc
  have hz := timePropagator_tendsto_zero F hc
  let L := ContinuousLinearMap.mul ℝ R F
  let M := (ContinuousLinearMap.mul ℝ R).flip F
  have hl : (∫ t in Ioi (0 : ℝ), F * timePropagator F t) = -1 := by
    have h := integral_Ioi_of_hasDerivAt_of_tendsto'
      (f := timePropagator F)
      (fun t _ => hasDerivAt_exp_smul_const' F t)
      (L.integrable_comp hi) hz
    simpa [timePropagator, exp_zero] using h
  have hr : (∫ t in Ioi (0 : ℝ), timePropagator F t * F) = -1 := by
    have h := integral_Ioi_of_hasDerivAt_of_tendsto'
      (f := timePropagator F)
      (fun t _ => hasDerivAt_exp_smul_const F t)
      (M.integrable_comp hi) hz
    simpa [timePropagator, exp_zero] using h
  have hL := L.integral_comp_comm hi
  have hM := M.integral_comp_comm hi
  change (∫ t in Ioi (0 : ℝ), F * timePropagator F t) =
    F*(∫ t in Ioi (0 : ℝ), timePropagator F t) at hL
  change (∫ t in Ioi (0 : ℝ), timePropagator F t * F) =
    (∫ t in Ioi (0 : ℝ), timePropagator F t)*F at hM
  rw [hl] at hL
  rw [hr] at hM
  constructor
  · rw [neg_mul, ← hL, neg_neg]
  · rw [mul_neg, ← hM, neg_neg]

end RealAlgebra

section ComplexAlgebra
variable {R : Type*} [NormedRing R] [NormOneClass R] [NormedAlgebra ℂ R] [CompleteSpace R]

def shiftedGenerator (F : R) (w : ℝ) : R :=
  F-algebraMap ℂ R (matchedZ w)

theorem timePropagator_imag_shift (F : R) (w t : ℝ) :
    timePropagator (shiftedGenerator F w) t =
      Complex.exp (-(t:ℂ)*(w:ℂ)*Complex.I) • timePropagator F t := by
  let z : ℂ := -(t:ℂ)*(w:ℂ)*Complex.I
  have he : t • shiftedGenerator F w = algebraMap ℂ R z + t • F := by
    change (t:ℂ) • (F-algebraMap ℂ R (matchedZ w)) =
      algebraMap ℂ R z + (t:ℂ) • F
    rw [smul_sub, sub_eq_add_neg, add_comm]
    congr 1
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
      smul_smul, ← neg_smul]
    congr 1
    dsimp [z, matchedZ]
    ring
  unfold timePropagator
  rw [he, exp_add_of_commute_of_mem_ball (𝕂 := ℂ)
    (Algebra.commute_algebraMap_left z (t • F))
    ((expSeries_radius_eq_top ℂ R).symm ▸ edist_lt_top _ _)
    ((expSeries_radius_eq_top ℂ R).symm ▸ edist_lt_top _ _),
    ← algebraMap_exp_comm, ← Complex.exp_eq_exp_ℂ, ← Algebra.smul_def]

theorem timePropagator_imag_shift_norm (F : R) (w t : ℝ) :
    ‖timePropagator (shiftedGenerator F w) t‖ = ‖timePropagator F t‖ := by
  rw [timePropagator_imag_shift, norm_smul, Complex.norm_exp]
  have hz : (-(t:ℂ)*(w:ℂ)*Complex.I).re = 0 := by
    simp [Complex.mul_re, Complex.mul_im]
  rw [hz, Real.exp_zero, one_mul]

def causalResolvent (F : R) (w : ℝ) : R :=
  ∫ t in Ioi (0 : ℝ), timePropagator (shiftedGenerator F w) t

theorem causalResolvent_two_sided (F : R) (w : ℝ) (hc : ‖exp F‖ < 1) :
    (algebraMap ℂ R (matchedZ w)-F)*causalResolvent F w = 1 ∧
    causalResolvent F w*(algebraMap ℂ R (matchedZ w)-F) = 1 := by
  have he := timePropagator_imag_shift_norm F w 1
  have hs : ‖exp (shiftedGenerator F w)‖ < 1 := by
    change ‖exp ((1 : ℝ) • shiftedGenerator F w)‖ =
      ‖exp ((1 : ℝ) • F)‖ at he
    rw [one_smul, one_smul] at he
    exact he.trans_lt hc
  have h := timePropagator_integral_inverse (shiftedGenerator F w) hs
  simpa [causalResolvent, shiftedGenerator, neg_sub] using h

/-- Channel measurement of the time-domain propagator, extended by
zero on negative times. The value at zero does not affect integration. -/
def causalChannel (F : R) (L : R →L[ℂ] ℂ) : ℝ → ℂ :=
  (Ioi (0 : ℝ)).indicator (fun t => L (timePropagator F t))

theorem causalChannel_integrable (F : R) (L : R →L[ℂ] ℂ)
    (hc : ‖exp F‖ < 1) : Integrable (causalChannel F L) := by
  unfold causalChannel
  exact (integrable_indicator_iff measurableSet_Ioi).2
    (L.integrable_comp (timePropagator_integrableOn F hc))

theorem causalChannel_fourier (F : R) (L : R →L[ℂ] ℂ)
    (w : ℝ) (hc : ‖exp F‖ < 1) :
    angularFourier (causalChannel F L) w = L (causalResolvent F w) := by
  have he := timePropagator_imag_shift_norm F w 1
  have hs : ‖exp (shiftedGenerator F w)‖ < 1 := by
    change ‖exp ((1 : ℝ) • shiftedGenerator F w)‖ =
      ‖exp ((1 : ℝ) • F)‖ at he
    rw [one_smul, one_smul] at he
    exact he.trans_lt hc
  have hi := timePropagator_integrableOn (shiftedGenerator F w) hs
  rw [angularFourier_integral]
  have hh (t : ℝ) :
      Complex.exp (-(t:ℂ)*(w:ℂ)*Complex.I)*causalChannel F L t =
      (Ioi (0 : ℝ)).indicator
        (fun s => L (timePropagator (shiftedGenerator F w) s)) t := by
    by_cases ht : t ∈ Ioi (0 : ℝ)
    · simp [causalChannel, ht, timePropagator_imag_shift, smul_eq_mul]
    · simp [causalChannel, ht]
  simp_rw [hh]
  rw [integral_indicator measurableSet_Ioi, L.integral_comp_comm hi]
  rfl

end ComplexAlgebra
end
end PC631
