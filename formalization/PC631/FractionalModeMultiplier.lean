import PC631.ConcreteGridRecovery
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# The scalar fractional Fourier multiplier

The real-line increment density has a finite strictly positive
integral at frequency one. Exact Lebesgue scaling shows that the
multiplier is proportional to |q|^(3/2), including negative and zero
frequencies. Periodization into the physical circle is a separate step.
-/

open MeasureTheory Set
open scoped Topology

namespace PC631
noncomputable section

def fractionalModeDensity (q t : ℝ) : ℝ :=
  (1-Real.cos (q*t))/|t|^(5/2:ℝ)

def fractionalModeConstant : ℝ := ∫ t : ℝ, fractionalModeDensity 1 t

theorem fractionalModeDensity_nonneg (q t : ℝ) :
    0 ≤ fractionalModeDensity q t := by
  unfold fractionalModeDensity
  exact div_nonneg (sub_nonneg.mpr (Real.cos_le_one _))
    (Real.rpow_nonneg (abs_nonneg _) _)

theorem fractionalModeDensity_measurable (q : ℝ) :
    Measurable (fractionalModeDensity q) := by
  unfold fractionalModeDensity
  fun_prop

theorem fractionalModeDensity_even (q t : ℝ) :
    fractionalModeDensity q (-t) = fractionalModeDensity q t := by
  simp [fractionalModeDensity, mul_neg, Real.cos_neg, abs_neg]

theorem fractionalModeDensity_zero (q : ℝ) :
    fractionalModeDensity q 0 = 0 := by
  simp [fractionalModeDensity]

theorem fractionalModeDensity_near_upper (t : ℝ) (ht : 0 < t) :
    fractionalModeDensity 1 t ≤ (1/2:ℝ)*t^(-(1/2):ℝ) := by
  have hc := Real.one_sub_sq_div_two_le_cos (x := t)
  have hp : 0 < t^(5/2:ℝ) := Real.rpow_pos_of_pos ht _
  unfold fractionalModeDensity
  rw [one_mul, abs_of_pos ht]
  calc
    _ ≤ (t^2/2)/t^(5/2:ℝ) := div_le_div_of_nonneg_right (by linarith) hp.le
    _ = _ := by
      rw [show (-(1/2):ℝ)=2-5/2 by norm_num, Real.rpow_sub ht, Real.rpow_two]
      ring

theorem fractionalModeDensity_far_upper (t : ℝ) (ht : 0 < t) :
    fractionalModeDensity 1 t ≤ 2*t^(-(5/2):ℝ) := by
  unfold fractionalModeDensity
  rw [one_mul,abs_of_pos ht,Real.rpow_neg ht.le]
  have hc := Real.neg_one_le_cos t
  simpa only [div_eq_mul_inv] using
    (mul_le_mul_of_nonneg_right (by linarith : 1-Real.cos t ≤ 2)
      (inv_nonneg.mpr (Real.rpow_nonneg ht.le (5/2:ℝ))))

theorem fractionalModeDensity_one_pos_integrable :
    IntegrableOn (fractionalModeDensity 1) (Ioi (0:ℝ)) := by
  have hn : IntegrableOn (fun t : ℝ => (1/2:ℝ)*t^(-(1/2):ℝ)) (Ioo 0 1) :=
    ((intervalIntegral.integrableOn_Ioo_rpow_iff (by norm_num : (0:ℝ)<1)).2
      (by norm_num : -1 < (-(1/2):ℝ))).const_mul _
  have hn' : IntegrableOn (fractionalModeDensity 1) (Ioo 0 1) := by
    apply Integrable.mono' hn (fractionalModeDensity_measurable 1).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Real.norm_eq_abs,abs_of_nonneg (fractionalModeDensity_nonneg 1 t)]
    exact fractionalModeDensity_near_upper t ht.1
  have hf : IntegrableOn (fun t : ℝ => 2*t^(-(5/2):ℝ)) (Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-(5/2):ℝ)< -1)
      (by norm_num : (0:ℝ)<1)).const_mul _
  have hf' : IntegrableOn (fractionalModeDensity 1) (Ioi 1) := by
    apply Integrable.mono' hf (fractionalModeDensity_measurable 1).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_eq_abs,abs_of_nonneg (fractionalModeDensity_nonneg 1 t)]
    exact fractionalModeDensity_far_upper t (lt_trans (by norm_num : (0:ℝ)<1) ht)
  have hc : IntegrableOn (fractionalModeDensity 1) (Ioc (0:ℝ) 1) :=
    (integrableOn_Ioc_iff_integrableOn_Ioo).2 hn'
  have hu : Ioc (0:ℝ) 1 ∪ Ioi 1 = Ioi 0 := by
    ext t
    simp only [mem_union,mem_Ioc,mem_Ioi]
    constructor
    · rintro (⟨h,_⟩ | h)
      · exact h
      · linarith
    · intro ht
      rcases le_or_gt t 1 with h | h
      · exact Or.inl ⟨ht,h⟩
      · exact Or.inr h
  rw [← hu]
  exact hc.union hf'

theorem fractionalModeDensity_one_integrable :
    Integrable (fractionalModeDensity 1) := by
  let g : ℝ → ℝ := (Ioi (0:ℝ)).indicator (fractionalModeDensity 1)
  have hg : Integrable g :=
    (integrable_indicator_iff measurableSet_Ioi).2 fractionalModeDensity_one_pos_integrable
  have hgneg : Integrable (fun t : ℝ => g (-t)) := by
    simpa only [neg_one_mul] using hg.comp_mul_left' (by norm_num : (-1:ℝ) ≠ 0)
  have he : fractionalModeDensity 1 = fun t => g t+g (-t) := by
    funext t
    rcases lt_trichotomy t 0 with ht | ht | ht
    · have hp : 0 < -t := by linarith
      simp [g,not_lt.mpr ht.le,hp,fractionalModeDensity_even]
    · subst t
      simp [fractionalModeDensity_zero,g]
    · have hn : ¬ 0 < -t := by linarith
      simp [g,ht,hn]
  rw [he]
  exact hg.add hgneg

/-- An actual integrable, nonzero density, not a formal spectral
normalization parameter. -/
theorem fractionalModeConstant_pos : 0 < fractionalModeConstant := by
  unfold fractionalModeConstant
  apply (integral_pos_iff_support_of_nonneg
    (fractionalModeDensity_nonneg 1) fractionalModeDensity_one_integrable).2
  have hs : Ioo (Real.pi/2) Real.pi ⊆ Function.support (fractionalModeDensity 1) := by
    intro t ht
    have ht0 : 0 < t := by linarith [ht.1,Real.pi_pos]
    have hc : Real.cos t ≤ 0 :=
      Real.cos_nonpos_of_pi_div_two_le_of_le ht.1.le (by linarith [ht.2,Real.pi_pos])
    change fractionalModeDensity 1 t ≠ 0
    unfold fractionalModeDensity
    rw [one_mul,abs_of_pos ht0]
    exact ne_of_gt (div_pos (by linarith) (Real.rpow_pos_of_pos ht0 _))
  have hm : 0 < (volume : Measure ℝ) (Ioo (Real.pi/2) Real.pi) := by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (by linarith [Real.pi_pos])
  exact hm.trans_le (measure_mono hs)

theorem fractionalModeDensity_scale (q : ℝ) (hq : q ≠ 0) (t : ℝ) :
    fractionalModeDensity q t =
      |q|^(5/2:ℝ)*fractionalModeDensity 1 (q*t) := by
  by_cases ht : t=0
  · subst t
    simp [fractionalModeDensity_zero]
  · have hq' : 0 < |q|^(5/2:ℝ) :=
      Real.rpow_pos_of_pos (abs_pos.mpr hq) _
    have ht' : 0 < |t|^(5/2:ℝ) :=
      Real.rpow_pos_of_pos (abs_pos.mpr ht) _
    unfold fractionalModeDensity
    rw [one_mul,abs_mul,Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
    field_simp

theorem fractionalModeDensity_integrable (q : ℝ) :
    Integrable (fractionalModeDensity q) := by
  by_cases hq : q=0
  · subst q
    have he : fractionalModeDensity 0 = (fun _ : ℝ => (0:ℝ)) := by
      funext t
      simp [fractionalModeDensity]
    rw [he]
    exact integrable_zero _ _ _
  · have h := (fractionalModeDensity_one_integrable.comp_mul_left' hq).const_mul
      (|q|^(5/2:ℝ))
    convert h using 1
    funext t
    exact fractionalModeDensity_scale q hq t

/-- Exact fractional exponent for every real frequency. The
normalizing constant is separately proved finite and positive. -/
theorem fractionalModeDensity_integral (q : ℝ) :
    (∫ t : ℝ, fractionalModeDensity q t) =
      |q|^(3/2:ℝ)*fractionalModeConstant := by
  by_cases hq : q=0
  · subst q
    simp [fractionalModeDensity,Real.zero_rpow (by norm_num : (3/2:ℝ) ≠ 0)]
  · have he : fractionalModeDensity q =
        fun t => |q|^(5/2:ℝ)*fractionalModeDensity 1 (q*t) := by
      funext t
      exact fractionalModeDensity_scale q hq t
    rw [he,integral_const_mul,
      Measure.integral_comp_mul_left (fractionalModeDensity 1) q,smul_eq_mul,abs_inv]
    unfold fractionalModeConstant
    have hpow : |q|^(5/2:ℝ)*|q|⁻¹ = |q|^(3/2:ℝ) := by
      rw [← Real.rpow_neg_one,← Real.rpow_add (abs_pos.mpr hq)]
      norm_num
    rw [← mul_assoc,hpow]

theorem fractionalIntegerMode_integral (n : ℤ) :
    (∫ t : ℝ, fractionalModeDensity (Real.pi*(n:ℝ)) t) =
      (Real.pi*|(n:ℝ)|)^(3/2:ℝ)*fractionalModeConstant := by
  rw [fractionalModeDensity_integral, abs_mul,abs_of_pos Real.pi_pos]

end
end PC631
