import PC631.CircleSpectralEnergy
import PC631.FractionalModeMultiplier

/-!
# Periodization of the actual fractional kernel

The half-open real cells of width two partition the line.
Tonelli and exact translation of Lebesgue measure identify the
periodized image weight with the real-line integral of a periodic
amplitude. For Fourier increments this gives the actual circle
multiplier, including its normalization relative to Haar measure.
-/

open MeasureTheory Set Filter
open scoped Topology ENNReal BigOperators

namespace PC631
noncomputable section

local instance : Fact (0 < (2:ℝ)) := ⟨by norm_num⟩

def imagePeriodCell (k : ℤ) : Set ℝ := Ioc (2*(k:ℝ)) (2*(k:ℝ)+2)

theorem imagePeriodCell_measurable (k : ℤ) : MeasurableSet (imagePeriodCell k) :=
  measurableSet_Ioc

theorem imagePeriodCell_cover : (⋃ k : ℤ, imagePeriodCell k) = univ := by
  ext t
  simp only [mem_iUnion,mem_univ,iff_true]
  let k := ⌈t/2⌉-1
  refine ⟨k,?_⟩
  have h1 := Int.le_ceil (t/2)
  have h2 := Int.ceil_lt_add_one (t/2)
  unfold imagePeriodCell
  change 2*(k:ℝ)<t ∧ t≤2*(k:ℝ)+2
  dsimp [k]
  push_cast
  constructor <;> linarith

theorem imagePeriodCell_disjoint : Pairwise (fun j k : ℤ => Disjoint (imagePeriodCell j) (imagePeriodCell k)) := by
  intro j k hjk
  apply Set.disjoint_left.2
  intro t hj hk
  change 2*(j:ℝ)<t ∧ t≤2*(j:ℝ)+2 at hj
  change 2*(k:ℝ)<t ∧ t≤2*(k:ℝ)+2 at hk
  rcases lt_or_gt_of_ne hjk with h | h
  · have h' : (j:ℝ)+1 ≤ (k:ℝ) := by exact_mod_cast (by omega : j+1≤k)
    linarith [hj.2,hk.1]
  · have h' : (k:ℝ)+1 ≤ (j:ℝ) := by exact_mod_cast (by omega : k+1≤j)
    linarith [hk.2,hj.1]

theorem imagePeriodCell_translate (f : ℝ → ℝ≥0∞) (hf : Measurable f) (k : ℤ) :
    (∫⁻ t in imagePeriodCell k, f t) =
      ∫⁻ t in Ioc (0:ℝ) 2, f (t+2*(k:ℝ)) := by
  let d := 2*(k:ℝ)
  have hm : MeasurePreserving (fun t : ℝ => t+d) volume volume :=
    measurePreserving_add_right volume d
  have h := setLIntegral_map (μ := (volume : Measure ℝ))
    (s := imagePeriodCell k) (f := f) (g := fun t : ℝ => t+d)
    (imagePeriodCell_measurable k) hf hm.measurable
  rw [hm.map_eq] at h
  have he : (fun t : ℝ => t+d) ⁻¹' imagePeriodCell k = Ioc (0:ℝ) 2 := by
    ext t
    simp only [mem_preimage,imagePeriodCell,mem_Ioc,d]
    constructor
    · intro h
      exact ⟨by linarith [h.1],by linarith [h.2]⟩
    · intro h
      exact ⟨by linarith [h.1],by linarith [h.2]⟩
  rw [he] at h
  exact h

theorem imageSum_ofReal_measurable :
    Measurable (fun t : ℝ => ENNReal.ofReal (imageSum t)) := by
  have he : (fun t : ℝ => ENNReal.ofReal (imageSum t)) =
      fun t => ∑' k : ℤ, ENNReal.ofReal (1/|t+2*(k:ℝ)|^(5/2:ℝ)) := by
    funext t
    exact ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) (imageSummands_summable t)
  rw [he]
  apply Measurable.tsum
  intro k
  apply ENNReal.continuous_ofReal.measurable.comp
  fun_prop

/-- Exact periodization, with no integrability assumed in advance. -/
theorem imageSum_periodization (H : ℝ → ℝ≥0∞)
    (hH : Measurable H)
    (hperiod : ∀ t : ℝ, ∀ k : ℤ, H (t+2*(k:ℝ)) = H t) :
    (∫⁻ t in Ioc (0:ℝ) 2, ENNReal.ofReal (imageSum t)*H t) =
      ∫⁻ t : ℝ, ENNReal.ofReal (1/|t|^(5/2:ℝ))*H t := by
  let F : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (1/|t|^(5/2:ℝ))*H t
  have hm : Measurable F := by
    apply Measurable.mul _ hH
    apply ENNReal.continuous_ofReal.measurable.comp
    fun_prop
  calc
    _ = ∫⁻ t in Ioc (0:ℝ) 2, ∑' k : ℤ, F (t+2*(k:ℝ)) := by
      apply lintegral_congr
      intro t
      unfold imageSum
      rw [ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) (imageSummands_summable t),
        ← ENNReal.tsum_mul_right]
      apply tsum_congr
      intro k
      simp only [F,hperiod]
    _ = ∑' k : ℤ, ∫⁻ t in Ioc (0:ℝ) 2, F (t+2*(k:ℝ)) := by
      let G : ℤ → ℝ → ℝ≥0∞ := fun k t => F (t+2*(k:ℝ))
      change (∫⁻ t in Ioc (0:ℝ) 2, ∑' k : ℤ, G k t) =
        ∑' k : ℤ, ∫⁻ t in Ioc (0:ℝ) 2, G k t
      exact lintegral_tsum (fun k => (hm.comp (measurable_id.add measurable_const)).aemeasurable)
    _ = ∑' k : ℤ, ∫⁻ t in imagePeriodCell k, F t := by
      apply tsum_congr
      intro k
      exact (imagePeriodCell_translate F hm k).symm
    _ = _ := by
      rw [← lintegral_iUnion imagePeriodCell_measurable imagePeriodCell_disjoint F,
        imagePeriodCell_cover,Measure.restrict_univ] <;> rfl

def physicalCircleWeight : PhysicalCircle → ℝ≥0∞ :=
  AddCircle.liftIoc 2 0 (fun t : ℝ => ENNReal.ofReal (imageSum t))

theorem physicalCircleWeight_measurable : Measurable physicalCircleWeight := by
  change Measurable (fun x : PhysicalCircle =>
    ENNReal.ofReal (imageSum ((AddCircle.measurableEquivIoc 2 0 x : Ioc (0:ℝ) (0+2)):ℝ)))
  exact imageSum_ofReal_measurable.comp
    (measurable_subtype_coe.comp (AddCircle.measurableEquivIoc 2 0).measurable)

theorem physicalCircle_add_period (t : ℝ) (k : ℤ) :
    ((t+2*(k:ℝ):ℝ) : PhysicalCircle) = (t : PhysicalCircle) := by
  rw [AddCircle.coe_add]
  have he : ((2*(k:ℝ):ℝ):PhysicalCircle) = 0 := by
    rw [mul_comm,← zsmul_eq_mul,AddCircle.coe_zsmul,AddCircle.coe_period,zsmul_zero]
  rw [he,add_zero]

theorem physicalCircleWeight_coe (t : ℝ) :
    physicalCircleWeight (t : PhysicalCircle) = ENNReal.ofReal (imageSum t) := by
  let k : ℤ := ⌈t/2⌉-1
  have h1 := Int.le_ceil (t/2)
  have h2 := Int.ceil_lt_add_one (t/2)
  have ht : t-2*(k:ℝ) ∈ Ioc (0:ℝ) 2 := by
    change 0 < t-2*(k:ℝ) ∧ t-2*(k:ℝ)≤2
    dsimp [k]
    push_cast
    constructor <;> linarith
  have he : ((t-2*(k:ℝ):ℝ):PhysicalCircle) = (t:PhysicalCircle) := by
    simpa only [Int.cast_neg,mul_neg,sub_eq_add_neg] using physicalCircle_add_period t (-k)
  rw [← he]
  unfold physicalCircleWeight
  rw [AddCircle.liftIoc_zero_coe_apply ht]
  congr 1
  simpa only [Int.cast_neg,mul_neg,sub_eq_add_neg] using imageSum_add_period t (-k)

theorem physicalCircle_lintegral_fundamental (f : PhysicalCircle → ℝ≥0∞) :
    (∫⁻ t in Ioc (0:ℝ) 2, f (t:PhysicalCircle)) =
      (2:ℝ≥0∞)*(∫⁻ t, f t ∂physicalCircleMeasure) := by
  have h := AddCircle.lintegral_preimage (T := (2:ℝ)) 0 f
  rw [AddCircle.volume_eq_smul_haarAddCircle,lintegral_smul_measure] at h
  simpa [physicalCircleMeasure,smul_eq_mul] using h

theorem circleFourier_increment_norm_sq (n : ℤ) (t : ℝ) :
    ‖fourier n (t:PhysicalCircle)-1‖^2 =
      2*(1-Real.cos (Real.pi*(n:ℝ)*t)) := by
  rw [fourier_coe_apply]
  have he : (2:ℂ)*(Real.pi:ℂ)*Complex.I*(n:ℂ)*(t:ℂ)/((2:ℝ):ℂ) =
      ((Real.pi*(n:ℝ)*t:ℝ):ℂ)*Complex.I := by
    push_cast
    ring
  rw [he,Complex.sq_norm,Complex.normSq_apply]
  simp only [Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,
    Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im,sub_zero]
  nlinarith [Real.sin_sq_add_cos_sq (Real.pi*(n:ℝ)*t)]

def physicalCircleModeWeight (n : ℤ) : ℝ≥0∞ :=
  ∫⁻ t, physicalCircleWeight t*ENNReal.ofReal (‖fourier n t-1‖^2)
    ∂physicalCircleMeasure

/-- The actual periodized circle multiplier is precisely the
real-line fractional multiplier, not merely a comparable weight. -/
theorem physicalCircleModeWeight_eq (n : ℤ) :
    physicalCircleModeWeight n =
      ENNReal.ofReal ((Real.pi*|(n:ℝ)|)^(3/2:ℝ)*fractionalModeConstant) := by
  let H : ℝ → ℝ≥0∞ := fun t =>
    ENNReal.ofReal (‖fourier n (t:PhysicalCircle)-1‖^2)
  have hm : Measurable H := by
    unfold H
    exact ENNReal.continuous_ofReal.measurable.comp
      ((((fourier n).continuous.comp (AddCircle.continuous_mk' (2:ℝ))).sub continuous_const).norm.pow 2).measurable
  have hp : ∀ t : ℝ, ∀ k : ℤ, H (t+2*(k:ℝ)) = H t := by
    intro t k
    change ENNReal.ofReal (‖fourier n ((t+2*(k:ℝ):ℝ):PhysicalCircle)-1‖^2) =
      ENNReal.ofReal (‖fourier n (t:PhysicalCircle)-1‖^2)
    rw [physicalCircle_add_period]
  have hperiod := imageSum_periodization H hm hp
  have hfund := physicalCircle_lintegral_fundamental
    (fun t => physicalCircleWeight t*ENNReal.ofReal (‖fourier n t-1‖^2))
  simp_rw [physicalCircleWeight_coe] at hfund
  change (∫⁻ t in Ioc (0:ℝ) 2, ENNReal.ofReal (imageSum t)*H t) =
    (2:ℝ≥0∞)*physicalCircleModeWeight n at hfund
  have hreal : (∫⁻ t : ℝ, ENNReal.ofReal (1/|t|^(5/2:ℝ))*H t) =
      (2:ℝ≥0∞)*ENNReal.ofReal ((Real.pi*|(n:ℝ)|)^(3/2:ℝ)*fractionalModeConstant) := by
    calc
      _ = ∫⁻ t : ℝ, ENNReal.ofReal (2*fractionalModeDensity (Real.pi*(n:ℝ)) t) := by
        apply lintegral_congr
        intro t
        change ENNReal.ofReal (1/|t|^(5/2:ℝ))*ENNReal.ofReal (‖fourier n (t:PhysicalCircle)-1‖^2) = _
        rw [circleFourier_increment_norm_sq,← ENNReal.ofReal_mul (by positivity)]
        congr 1
        unfold fractionalModeDensity
        ring
      _ = _ := by
        rw [← ofReal_integral_eq_lintegral_ofReal
          ((fractionalModeDensity_integrable _).const_mul 2)
          (ae_of_all _ (fun t => mul_nonneg (by norm_num) (fractionalModeDensity_nonneg _ t))),
          integral_const_mul,fractionalIntegerMode_integral,ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2)]
        norm_num
  have he := hfund.symm.trans (hperiod.trans hreal)
  have he' := congrArg (fun x : ℝ≥0∞ => (2:ℝ≥0∞)⁻¹*x) he
  simpa only [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num : (2:ℝ≥0∞) ≠ 0)
    (by norm_num : (2:ℝ≥0∞) ≠ ∞),one_mul] using he'

end
end PC631
