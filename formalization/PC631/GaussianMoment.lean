import PC631.ScaledConductanceIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Fourth Gaussian moment
Exact normalization of one incoherent image-path contribution.
-/

open MeasureTheory Set

namespace PC631
noncomputable section

theorem gaussianFourth_integrable (b : ℝ) (hb : 0 < b) :
    Integrable (fun s : ℝ => s^4 * Real.exp (-b*s^2)) := by
  simpa only [Real.rpow_natCast] using
    (integrable_rpow_mul_exp_neg_mul_sq (b := b) hb (s := (4:ℕ)) (by norm_num))

theorem gaussianFourth_one :
    (∫ s : ℝ, s^4 * Real.exp (-s^2)) = 3*Real.sqrt Real.pi/4 := by
  let f : ℝ → ℝ := fun s => s^4*Real.exp (-s^2)
  have h := Real.Gamma_eq_integral (show 0 < (5:ℝ)/2 by norm_num)
  rw [← integral_comp_rpow_Ioi_of_pos (p := 2) (by norm_num)] at h
  have hhalf : Real.Gamma ((5:ℝ)/2) = 2*(∫ s in Ioi (0:ℝ), f s) := by
    rw [h, ← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    have hx0 : 0 < x := hx
    have hp : (x^(2:ℝ))^((5:ℝ)/2-1) = x^3 := by
      rw [← Real.rpow_mul hx0.le, show (2:ℝ)*(5/2-1)=3 by norm_num]
      exact_mod_cast Real.rpow_natCast x 3
    dsimp only
    rw [smul_eq_mul, hp, Real.rpow_two]
    norm_num [f, Real.rpow_one]
    <;> ring
  have hgamma : Real.Gamma ((5:ℝ)/2) = 3*Real.sqrt Real.pi/4 := by
    rw [show (5:ℝ)/2=3/2+1 by norm_num, Real.Gamma_add_one (by norm_num),
        show (3:ℝ)/2=1/2+1 by norm_num, Real.Gamma_add_one (by norm_num),
        Real.Gamma_one_half_eq]
    ring
  have hf : Integrable f := by simpa [f] using gaussianFourth_integrable 1 (by norm_num)
  have he : (∫ s in Iic (0:ℝ), f s) = ∫ s in Ioi (0:ℝ), f s := by
    calc
      (∫ s in Iic (0:ℝ), f s) = ∫ s in Ioi (0:ℝ), f (-s) := by
        simpa only [neg_zero] using (integral_comp_neg_Ioi 0 f).symm
      _ = _ := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro x hx
        change (-x)^4 * Real.exp (-(-x)^2) = x^4 * Real.exp (-x^2)
        rw [show (-x)^4 = x^4 by ring, neg_sq]
  change (∫ s : ℝ, f s) = _
  rw [← integral_add_compl (s := Ioi 0) measurableSet_Ioi hf, compl_Ioi, he]
  linarith [hhalf, hgamma]

theorem gaussianFourth_integral (b : ℝ) (hb : 0 < b) :
    (∫ s : ℝ, s^4 * Real.exp (-b*s^2)) =
      3*Real.sqrt Real.pi/(4*b^2*Real.sqrt b) := by
  let q := Real.sqrt b
  have hq : 0 < q := Real.sqrt_pos.2 hb
  have hq2 : q^2=b := Real.sq_sqrt hb.le
  have hq4 : q^4=b^2 := by
    rw [show (4:ℕ)=2*2 by norm_num, pow_mul, hq2]
  have he : (fun s : ℝ => (q*s)^4 * Real.exp (-(q*s)^2)) =
      fun s => q^4*(s^4*Real.exp (-b*s^2)) := by
    funext s
    rw [mul_pow, mul_pow, hq2]
    ring
  have h := Measure.integral_comp_mul_left
    (fun s : ℝ => s^4*Real.exp (-s^2)) q
  rw [he, integral_const_mul, abs_of_pos (inv_pos.mpr hq), smul_eq_mul, gaussianFourth_one] at h
  calc
    _ = (q^4)⁻¹*(q^4*(∫ s : ℝ, s^4*Real.exp (-b*s^2))) := by
      exact (inv_mul_cancel_left₀ (pow_ne_zero 4 hq.ne') _).symm
    _ = _ := by
      rw [h, hq4]
      change (b^2)⁻¹*(q⁻¹*(3*Real.sqrt Real.pi/4)) = 3*Real.sqrt Real.pi/(4*b^2*q)
      field_simp

theorem matchedImage_continuum_coefficient (b : ℝ) (hb : 0 < b) :
    (4/Real.pi)*(∫ s : ℝ, s^4/16 * Real.exp (-b*s^2)) =
      3/(16*Real.sqrt Real.pi*b^2*Real.sqrt b) := by
  have he : (fun s : ℝ => s^4/16 * Real.exp (-b*s^2)) =
      fun s => (1/16:ℝ)*(s^4*Real.exp (-b*s^2)) := by
    funext s
    ring
  rw [he, integral_const_mul, gaussianFourth_integral b hb]
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.2 Real.pi_pos
  have hpi2 : (Real.sqrt Real.pi)^2=Real.pi := Real.sq_sqrt Real.pi_pos.le
  field_simp
  nlinarith only [hpi2]

end
end PC631
