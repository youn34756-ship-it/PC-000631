import PC631.MatchedScale
import PC631.ConcreteConductanceFrequency

/-!
# Exact scaled conductance integral

The change of frequency variable is a Lebesgue scaling identity.
It introduces exactly the factor N^2*sqrt(N). Together with the
global Cauchy envelope, this reduces the physical conductance
asymptotic to a single rescaled squared-transfer integral.
-/

open MeasureTheory

namespace PC631
noncomputable section

def scaledMatchedDensity (N ell d m n : ℕ) (s : ℝ) : ℝ :=
  (N:ℝ)^2*‖matchedBondTransfer (s/Real.sqrt (N:ℝ)) ell d m n‖^2

theorem scaledMatchedDensity_integrable (N ell d m n : ℕ)
    (hN : 0 < N) (hd : 0 < d) (hde : d ≤ ell) :
    Integrable (scaledMatchedDensity N ell d m n) := by
  have hN0 : 0 < (N:ℝ) := by exact_mod_cast hN
  have hs : 0 < (Real.sqrt (N:ℝ))⁻¹ := inv_pos.mpr (Real.sqrt_pos.2 hN0)
  have hi := ((matchedBondTransfer_integrable ell d m n hd hde).comp_mul_left' hs.ne').const_mul ((N:ℝ)^2)
  convert hi using 1
  funext s
  unfold scaledMatchedDensity
  rw [div_eq_mul_inv, mul_comm s]

theorem scaledMatchedDensity_integral (N ell d m n : ℕ) (hN : 0 < N) :
    (∫ s : ℝ, scaledMatchedDensity N ell d m n s) =
      (N:ℝ)^2*Real.sqrt (N:ℝ)*matchedFrequencyIntegral ell d m n := by
  have hN0 : 0 < (N:ℝ) := by exact_mod_cast hN
  have hs : 0 < Real.sqrt (N:ℝ) := Real.sqrt_pos.2 hN0
  unfold scaledMatchedDensity
  rw [integral_const_mul]
  have he : (fun s : ℝ => ‖matchedBondTransfer (s/Real.sqrt (N:ℝ)) ell d m n‖^2) =
      fun s => ‖matchedBondTransfer ((Real.sqrt (N:ℝ))⁻¹*s) ell d m n‖^2 := by
    funext s
    rw [div_eq_mul_inv, mul_comm s]
  rw [he, Measure.integral_comp_mul_left
    (fun w : ℝ => ‖matchedBondTransfer w ell d m n‖^2) ((Real.sqrt (N:ℝ))⁻¹)]
  rw [inv_inv, abs_of_pos hs, smul_eq_mul]
  unfold matchedFrequencyIntegral
  ring

theorem scaledMatchedDensity_majorant_integrable (δ : ℝ) (hδ : 0 < δ) :
    Integrable (fun s : ℝ => (36/δ^2)*(1+δ*s^2/3)⁻¹) := by
  let q := Real.sqrt (δ/3)
  have hq : 0 < q := by dsimp [q]; positivity
  have hq2 : q^2=δ/3 := Real.sq_sqrt (by positivity)
  have h := (integrable_inv_one_add_mul_sq hq.ne').const_mul (36/δ^2)
  convert h using 1
  funext s
  rw [mul_pow, hq2]
  congr 2
  ring

/-- The exact rescaled physical conductance, with no limit assumed. -/
theorem concretePhysicalConductance_scaled_integral (N n a b : ℕ)
    (hN : 0 < N) (hab : a < b) (hb : b ≤ n+1) :
    (N:ℝ)^2*Real.sqrt (N:ℝ)*concretePhysicalConductance n a b =
      (4/Real.pi)*(∫ s : ℝ,
        scaledMatchedDensity N (n+2) (b-a) (2*a+1) (2*(n+2-b)-1) s) := by
  rw [concretePhysicalConductance_frequency_of_lt n a b hab hb,
    scaledMatchedDensity_integral N (n+2) (b-a) (2*a+1) (2*(n+2-b)-1) hN]
  ring

end
end PC631
