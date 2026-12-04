import PC631.MatchedKernelIdentity
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# Periodic kernel and Fourier increments

The physical image sum is genuinely even and two-periodic.
On the circle of length two, translation differences of continuous
profiles have an exact Fourier Parseval decomposition. Integrating
that decomposition against any nonnegative measurable shift weight
is justified in extended nonnegative reals by Tonelli.
-/

open MeasureTheory Filter Set ContinuousMap
open scoped Topology ENNReal BigOperators

namespace PC631
noncomputable section

theorem imageSum_add_period (z : ℝ) (k : ℤ) :
    imageSum (z+2*(k:ℝ)) = imageSum z := by
  unfold imageSum
  calc
    _ = ∑' j : ℤ, 1/|z+2*((j+k:ℤ):ℝ)|^(5/2:ℝ) := by
      apply tsum_congr
      intro j
      have he : z+2*(k:ℝ)+2*(j:ℝ)=z+2*((j+k:ℤ):ℝ) := by
        push_cast
        ring
      rw [he]
    _ = _ := Equiv.tsum_eq (Equiv.addRight k)
      (fun j : ℤ => 1/|z+2*(j:ℝ)|^(5/2:ℝ))

theorem imageSum_two_periodic : Function.Periodic imageSum 2 := by
  intro z
  simpa using imageSum_add_period z 1

theorem imageKernel_fold (b x y : ℝ) :
    imageKernel b x y = b*(imageSum (x-y)+imageSum (x-(-y))) := by
  unfold imageKernel
  rw [sub_neg_eq_add]

abbrev PhysicalCircle := AddCircle (2:ℝ)

local instance physicalCirclePeriod : Fact (0 < (2:ℝ)) := ⟨by norm_num⟩

def physicalCircleMeasure : Measure PhysicalCircle :=
  AddCircle.haarAddCircle

instance physicalCircleMeasure_rightInvariant :
    physicalCircleMeasure.IsAddRightInvariant := by
  unfold physicalCircleMeasure
  infer_instance

instance physicalCircleMeasure_probability : IsProbabilityMeasure physicalCircleMeasure := by
  unfold physicalCircleMeasure
  infer_instance

def circleShift (f : C(PhysicalCircle,ℂ)) (t : PhysicalCircle) :
    C(PhysicalCircle,ℂ) :=
  ⟨fun x => f (x+t), f.continuous.comp (continuous_id.add continuous_const)⟩

def circleIncrement (f : C(PhysicalCircle,ℂ)) (t : PhysicalCircle) :
    C(PhysicalCircle,ℂ) := circleShift f t-f

theorem circleFourier_at_add (n : ℤ) (x t : PhysicalCircle) :
    fourier n (x+t) = fourier n x * fourier n t := by
  simp only [fourier_apply, zsmul_add, AddCircle.toCircle_add, Circle.coe_mul]

theorem circleFourier_mul_neg (n : ℤ) (t : PhysicalCircle) :
    fourier n t * fourier (-n) t = 1 := by
  rw [← fourier_add,add_neg_cancel,fourier_zero]

/-- The exact multiplier of translation, with the normalized Haar
measure and the Fourier convention of Mathlib. -/
theorem circleShift_fourierCoeff (f : C(PhysicalCircle,ℂ))
    (t : PhysicalCircle) (n : ℤ) :
    fourierCoeff (circleShift f t) n = fourier n t * fourierCoeff f n := by
  unfold fourierCoeff
  change (∫ x, fourier (-n) x * f (x+t) ∂physicalCircleMeasure) =
    fourier n t * (∫ x, fourier (-n) x * f x ∂physicalCircleMeasure)
  rw [← integral_const_mul]
  have h := integral_add_right_eq_self (μ := physicalCircleMeasure)
    (fun x : PhysicalCircle => fourier n t * (fourier (-n) x * f x)) t
  rw [← h]
  apply integral_congr_ae
  filter_upwards [] with x
  rw [circleFourier_at_add]
  have hn := circleFourier_mul_neg n t
  calc
    _ = fourier (-n) x * (1:ℂ) * f (x+t) := by ring
    _ = _ := by rw [← hn]; ring

theorem circleIncrement_fourierCoeff (f : C(PhysicalCircle,ℂ))
    (t : PhysicalCircle) (n : ℤ) :
    fourierCoeff (circleIncrement f t) n =
      (fourier n t-1)*fourierCoeff f n := by
  have h1 : Integrable (fun x : PhysicalCircle => fourier (-n) x * f (x+t))
      physicalCircleMeasure :=
    (((fourier (-n) : C(PhysicalCircle,ℂ)).continuous).mul (f.continuous.comp (continuous_id.add continuous_const))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h2 : Integrable (fun x : PhysicalCircle => fourier (-n) x * f x)
      physicalCircleMeasure :=
    (((fourier (-n) : C(PhysicalCircle,ℂ)).continuous).mul f.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h : fourierCoeff (circleIncrement f t) n =
      fourierCoeff (circleShift f t) n-fourierCoeff f n := by
    unfold fourierCoeff
    change (∫ x, fourier (-n) x*(f (x+t)-f x) ∂physicalCircleMeasure) = _
    simp_rw [mul_sub]
    rw [integral_sub h1 h2]
    rfl
  rw [h,circleShift_fourierCoeff]
  ring

theorem circle_continuous_parseval (g : C(PhysicalCircle,ℂ)) :
    HasSum (fun n : ℤ => ‖fourierCoeff g n‖^2)
      (∫ x, ‖g x‖^2 ∂physicalCircleMeasure) := by
  let G := ContinuousMap.toLp (E := ℂ) 2
    (AddCircle.haarAddCircle : Measure PhysicalCircle) ℂ g
  have h := hasSum_sq_fourierCoeff G
  have hc : ∀ n : ℤ, fourierCoeff G n = fourierCoeff g n :=
    fourierCoeff_toLp g
  simp_rw [hc] at h
  have he : (∫ x, ‖G x‖^2 ∂physicalCircleMeasure) =
      ∫ x, ‖g x‖^2 ∂physicalCircleMeasure := by
    apply integral_congr_ae
    filter_upwards [ContinuousMap.coeFn_toAEEqFun
      (AddCircle.haarAddCircle : Measure PhysicalCircle) g] with x hx
    change G x = g x at hx
    rw [hx]
  change HasSum (fun n : ℤ => ‖fourierCoeff g n‖^2)
    (∫ x, ‖G x‖^2 ∂physicalCircleMeasure) at h
  rw [he] at h
  exact h

theorem circleIncrement_parseval (f : C(PhysicalCircle,ℂ)) (t : PhysicalCircle) :
    HasSum (fun n : ℤ => ‖fourier n t-1‖^2 * ‖fourierCoeff f n‖^2)
      (∫ x, ‖f (x+t)-f x‖^2 ∂physicalCircleMeasure) := by
  have h := circle_continuous_parseval (circleIncrement f t)
  simp_rw [circleIncrement_fourierCoeff,norm_mul,mul_pow] at h
  exact h

/-- Tonelli yields the exact diagonal spectral representation of
the nonnegative shift energy for every measurable kernel weight.
No finite-energy assumption or convergence of Fourier truncations
has been inserted into the conclusion. -/
theorem circle_weighted_increment_spectral
    (f : C(PhysicalCircle,ℂ)) (W : PhysicalCircle → ℝ≥0∞)
    (hW : Measurable W) :
    (∫⁻ t, W t * ENNReal.ofReal
      (∫ x, ‖f (x+t)-f x‖^2 ∂physicalCircleMeasure)
        ∂physicalCircleMeasure) =
      ∑' n : ℤ, (∫⁻ t, W t * ENNReal.ofReal (‖fourier n t-1‖^2)
        ∂physicalCircleMeasure) * ENNReal.ofReal (‖fourierCoeff f n‖^2) := by
  have hpoint (t : PhysicalCircle) :
      ENNReal.ofReal (∫ x, ‖f (x+t)-f x‖^2 ∂physicalCircleMeasure) =
        ∑' n : ℤ, ENNReal.ofReal (‖fourier n t-1‖^2) *
          ENNReal.ofReal (‖fourierCoeff f n‖^2) := by
    have h := circleIncrement_parseval f t
    rw [← h.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) h.summable]
    apply tsum_congr
    intro n
    rw [ENNReal.ofReal_mul (by positivity : 0 ≤ ‖fourier n t-1‖^2)]
  have hm (n : ℤ) : Measurable (fun t : PhysicalCircle =>
      ENNReal.ofReal (‖fourier n t-1‖^2)) :=
    ENNReal.continuous_ofReal.measurable.comp
      (((fourier n).continuous.sub continuous_const).norm.pow 2).measurable
  calc
    _ = ∫⁻ t, ∑' n : ℤ, (W t * ENNReal.ofReal (‖fourier n t-1‖^2)) *
        ENNReal.ofReal (‖fourierCoeff f n‖^2) ∂physicalCircleMeasure := by
      apply lintegral_congr
      intro t
      rw [hpoint,← ENNReal.tsum_mul_left]
      apply tsum_congr
      intro n
      rw [mul_assoc]
    _ = _ := by
      let H : ℤ → PhysicalCircle → ℝ≥0∞ := fun n t =>
        (W t * ENNReal.ofReal (‖fourier n t-1‖^2)) *
          ENNReal.ofReal (‖fourierCoeff f n‖^2)
      have hH (n : ℤ) : AEMeasurable (H n) physicalCircleMeasure :=
        ((hW.mul (hm n)).mul_const _).aemeasurable
      change (∫⁻ t, ∑' n : ℤ, H n t ∂physicalCircleMeasure) = _
      rw [lintegral_tsum hH]
      apply tsum_congr
      intro n
      exact lintegral_mul_const _ (hW.mul (hm n))

end
end PC631
