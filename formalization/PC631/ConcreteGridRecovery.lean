import PC631.ConcreteGridLiminf
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Global recovery for sampled Lipschitz profiles

The discrete conductance upper bound gives an integrable majorant
proportional to |x-y|^(-1/2) even when the floor cells meet near the
diagonal. The same full physical energy includes the right bath;
that omitted cell contribution is estimated separately.
-/

open MeasureTheory Set Filter
open scoped Topology BigOperators

namespace PC631
noncomputable section

def recoverySingularity (t : ℝ) : ℝ := (Real.sqrt |t|)⁻¹

theorem recoverySingularity_nonneg (t : ℝ) :
    0 ≤ recoverySingularity t := inv_nonneg.mpr (Real.sqrt_nonneg _)

theorem recoverySingularity_neg (t : ℝ) :
    recoverySingularity (-t) = recoverySingularity t := by
  simp [recoverySingularity, abs_neg]

theorem recoverySingularity_measurable : Measurable recoverySingularity := by
  exact (Real.continuous_sqrt.measurable.comp continuous_abs.measurable).inv

theorem recoverySingularity_intervalIntegrable :
    IntervalIntegrable recoverySingularity volume (-1:ℝ) 1 := by
  have hp : IntervalIntegrable (fun t : ℝ => t ^ (-(1/2):ℝ)) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hpos : IntervalIntegrable recoverySingularity volume 0 1 := by
    apply hp.congr_uIoo
    intro t ht
    rw [uIoo_of_le (by norm_num : (0:ℝ) ≤ 1)] at ht
    change t ^ (-(1/2):ℝ) = (Real.sqrt |t|)⁻¹
    rw [abs_of_nonneg ht.1.le, Real.sqrt_eq_rpow, Real.rpow_neg ht.1.le]
  have hn := hpos.comp_sub_left (0:ℝ)
  have he : (fun t : ℝ => recoverySingularity (0-t)) = recoverySingularity := by
    funext t
    simp [recoverySingularity_neg]
  rw [he] at hn
  have hneg : IntervalIntegrable recoverySingularity volume (-1:ℝ) 0 := by
    simpa using hn.symm
  exact hneg.trans hpos

theorem recoverySingularity_slice_integrable (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) :
    Integrable (fun y => recoverySingularity (y-x))
      (volume.restrict (Ioo (0:ℝ) 1)) := by
  have hs : IntervalIntegrable recoverySingularity volume (-x) (1-x) := by
    apply recoverySingularity_intervalIntegrable.mono_set
    rw [uIcc_of_le (by linarith : -x ≤ 1-x),
      uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)]
    exact Icc_subset_Icc (by linarith [hx.2]) (by linarith [hx.1])
  have ht := hs.comp_sub_right x
  have ht' : IntervalIntegrable (fun y => recoverySingularity (y-x)) volume 0 1 := by
    simpa using ht
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (0:ℝ) ≤ 1)).1 ht'

theorem recoverySingularity_slice_bound (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) :
    (∫ y, recoverySingularity (y-x) ∂(volume.restrict (Ioo (0:ℝ) 1))) ≤
      ∫ t in (-1:ℝ)..1, recoverySingularity t := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),
    intervalIntegral.integral_comp_sub_right]
  apply intervalIntegral.integral_mono_interval
  · linarith [hx.2]
  · linarith
  · linarith [hx.1]
  · exact ae_of_all _ recoverySingularity_nonneg
  · exact recoverySingularity_intervalIntegrable

/-- The full square singularity is integrable: the translated
one-dimensional integral is bounded uniformly by the fixed interval
[-1,1] integral. No bound at diagonal points is needed. -/
theorem recoverySingularity_square_integrable :
    Integrable (fun z : ℝ × ℝ => recoverySingularity (z.2-z.1))
      (rectangleMeasure 0 1 0 1) := by
  unfold rectangleMeasure
  let μ : Measure ℝ := volume.restrict (Ioo (0:ℝ) 1)
  let H : ℝ × ℝ → ℝ := fun z => recoverySingularity (z.2-z.1)
  change Integrable H (μ.prod μ)
  have hm : Measurable H :=
    recoverySingularity_measurable.comp (measurable_snd.sub measurable_fst)
  have hms : AEStronglyMeasurable H (μ.prod μ) := hm.aestronglyMeasurable
  have hmem : ∀ᵐ x ∂μ, x ∈ Ioo (0:ℝ) 1 :=
    ae_restrict_mem measurableSet_Ioo
  apply (integrable_prod_iff hms).2
  constructor
  · filter_upwards [hmem] with x hx
    exact recoverySingularity_slice_integrable x hx
  · let B := ∫ t in (-1:ℝ)..1, recoverySingularity t
    apply Integrable.mono' (integrable_const B) hms.norm.integral_prod_right'
    filter_upwards [hmem] with x hx
    change ‖∫ y, ‖recoverySingularity (y-x)‖ ∂μ‖ ≤ B
    have he : (fun y : ℝ => ‖recoverySingularity (y-x)‖) =
        fun y => recoverySingularity (y-x) := by
      funext y
      rw [Real.norm_eq_abs, abs_of_nonneg (recoverySingularity_nonneg _)]
    rw [he, Real.norm_eq_abs, abs_of_nonneg (integral_nonneg
      (fun y => recoverySingularity_nonneg (y-x)))]
    exact recoverySingularity_slice_bound x hx

theorem sampledGridEnergyDensity_symm (F : ℝ → ℝ) (N : ℕ) (x y : ℝ)
    (hN : 0 < N) (hx : x ≤ 1) (hy : y ≤ 1) :
    sampledGridEnergyDensity F N x y = sampledGridEnergyDensity F N y x := by
  unfold sampledGridEnergyDensity
  rw [scaledConductanceGrid_symm N x y hN hx hy]
  ring

theorem sampledGridEnergyDensity_nonneg (F : ℝ → ℝ) (N : ℕ) (x y : ℝ) :
    0 ≤ sampledGridEnergyDensity F N x y :=
  mul_nonneg (scaledConductanceGrid_nonneg N x y) (sq_nonneg _)

/-- Ordered pairs: even arbitrarily close distinct cells satisfy a
common integrable singularity estimate. Equal cells contribute zero. -/
theorem sampledGridEnergyDensity_global_upper_ordered (F : ℝ → ℝ) (L : NNReal)
    (hLip : LipschitzWith L F) (N : ℕ) (x y : ℝ)
    (hN : 0 < N) (hx : 0 ≤ x) (hy : y ≤ 1) (hxy : x ≤ y) :
    sampledGridEnergyDensity F N x y ≤
      physicalConductanceUpperConstant*(L:ℝ)^2*Real.sqrt 3*recoverySingularity (y-x) := by
  let a := conductanceFloor N x
  let b := conductanceFloor N y
  have hab : a ≤ b := conductanceFloor_mono N hxy
  have hb : b ≤ N := conductanceFloor_le N y hy
  have hR : 0 < (N:ℝ) := by exact_mod_cast hN
  have hC : 0 ≤ physicalConductanceUpperConstant := physicalConductanceUpperConstant_nonneg
  have hcoef : 0 ≤ physicalConductanceUpperConstant*(L:ℝ)^2 := mul_nonneg hC (sq_nonneg _)
  rcases eq_or_lt_of_le hab with he | hlt
  · unfold sampledGridEnergyDensity
    change scaledConductanceGrid N x y *
      (F ((a:ℝ)/(N:ℝ))-F ((b:ℝ)/(N:ℝ)))^2 ≤ _
    rw [he, sub_self, zero_pow (by norm_num : (2:ℕ) ≠ 0), mul_zero]
    exact mul_nonneg (mul_nonneg hcoef (Real.sqrt_nonneg _)) (recoverySingularity_nonneg _)
  · let d : ℝ := ((b-a:ℕ):ℝ)
    have hd : 0 < d := by dsimp [d]; exact_mod_cast Nat.sub_pos_of_lt hlt
    have hd1 : 1 ≤ d := by
      dsimp [d]
      exact_mod_cast (by omega : 1 ≤ b-a)
    have hxy' : x < y := by
      apply lt_of_le_of_ne hxy
      intro he
      have : a = b := by dsimp [a,b]; rw [he]
      exact (ne_of_lt hlt) this
    have hgap := conductanceFloor_gap_lower N x y hx hxy
    change (N:ℝ)*(y-x)-2 ≤ d at hgap
    have hratio : (N:ℝ)/d ≤ 3/(y-x) := by
      apply (div_le_div_iff₀ hd (sub_pos.mpr hxy')).2
      linarith
    have hdom : Real.sqrt (N:ℝ)/Real.sqrt d ≤
        Real.sqrt 3*recoverySingularity (y-x) := by
      rw [← Real.sqrt_div hR.le]
      calc
        _ ≤ Real.sqrt (3/(y-x)) := Real.sqrt_le_sqrt hratio
        _ = _ := by
          rw [Real.sqrt_div (by norm_num : (0:ℝ) ≤ 3)]
          simp [recoverySingularity, abs_of_nonneg (sub_nonneg.mpr hxy), div_eq_mul_inv]
    have hg := concretePhysicalConductance_upper_rpow N a b hN hlt hb
    change concretePhysicalConductance (N-1) a b ≤
      physicalConductanceUpperConstant/(d^(5/2:ℝ)) at hg
    rw [fractional_distance_power d hd] at hg
    let D := F ((a:ℝ)/(N:ℝ))-F ((b:ℝ)/(N:ℝ))
    have hdiff : |D| ≤ (L:ℝ)*d/(N:ℝ) :=
      sampledGrid_difference_bound F L hLip N a b hN hab
    have hsq : D^2 ≤ ((L:ℝ)*d/(N:ℝ))^2 := by
      have hs : |D|^2 ≤ ((L:ℝ)*d/(N:ℝ))^2 := by gcongr
      simpa only [sq_abs] using hs
    unfold sampledGridEnergyDensity scaledConductanceGrid
    change (N:ℝ)^2*Real.sqrt (N:ℝ)*concretePhysicalConductance (N-1) a b*D^2 ≤ _
    calc
      _ ≤ (N:ℝ)^2*Real.sqrt (N:ℝ)*
          (physicalConductanceUpperConstant/(d^2*Real.sqrt d))*
          (((L:ℝ)*d/(N:ℝ))^2) := by
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_left hg (by positivity)
        · exact hsq
        · exact sq_nonneg _
        · positivity
      _ = physicalConductanceUpperConstant*(L:ℝ)^2*
          (Real.sqrt (N:ℝ)/Real.sqrt d) := by
        have hs : 0 < Real.sqrt d := Real.sqrt_pos.2 hd
        field_simp
        <;> ring
      _ ≤ _ := by
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hdom hcoef

theorem sampledGridEnergyDensity_global_upper (F : ℝ → ℝ) (L : NNReal)
    (hLip : LipschitzWith L F) (N : ℕ) (x y : ℝ)
    (hN : 0 < N) (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    ‖sampledGridEnergyDensity F N x y‖ ≤
      physicalConductanceUpperConstant*(L:ℝ)^2*Real.sqrt 3*recoverySingularity (y-x) := by
  rw [Real.norm_eq_abs, abs_of_nonneg (sampledGridEnergyDensity_nonneg F N x y)]
  rcases le_total x y with h | h
  · exact sampledGridEnergyDensity_global_upper_ordered F L hLip N x y hN hx.1 hy.2 h
  · rw [sampledGridEnergyDensity_symm F N x y hN hx.2 hy.2,
      show y-x = -(x-y) by ring, recoverySingularity_neg]
    exact sampledGridEnergyDensity_global_upper_ordered F L hLip N y x hN hy.1 hx.2 h

theorem sampledGridEnergyDensity_full_integral_limit (F : ℝ → ℝ) (L : NNReal)
    (hLip : LipschitzWith L F) :
    Tendsto (fun N : ℕ => ∫ z, sampledGridEnergyDensity F N z.1 z.2
      ∂rectangleMeasure 0 1 0 1) atTop
      (𝓝 (∫ z, imageKernel matchedKernelPrefactor z.1 z.2*(F z.1-F z.2)^2
        ∂rectangleMeasure 0 1 0 1)) := by
  apply tendsto_integral_filter_of_dominated_convergence
    (fun z : ℝ × ℝ => physicalConductanceUpperConstant*(L:ℝ)^2*Real.sqrt 3*
      recoverySingularity (z.2-z.1))
  · filter_upwards [] with N
    exact (sampledGridEnergyDensity_measurable F N).aestronglyMeasurable
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
    filter_upwards [rectangleMeasure_ae_mem 0 1 0 1] with z hz
    have hx : z.1 ∈ Ioo (0:ℝ) 1 := hz.1
    have hy : z.2 ∈ Ioo (0:ℝ) 1 := hz.2
    exact sampledGridEnergyDensity_global_upper F L hLip N z.1 z.2 hN
      ⟨hx.1.le,hx.2.le⟩ ⟨hy.1.le,hy.2.le⟩
  · exact recoverySingularity_square_integrable.const_mul
      (physicalConductanceUpperConstant*(L:ℝ)^2*Real.sqrt 3)
  · filter_upwards [rectangleMeasure_ae_mem 0 1 0 1,
      rectangleMeasure_ae_off_diagonal 0 1 0 1,
      rectangleMeasure_ae_off_reflection 0 1 0 1] with z hz hd hr
    have hx : z.1 ∈ Ioo (0:ℝ) 1 := hz.1
    have hy : z.2 ∈ Ioo (0:ℝ) 1 := hz.2
    exact sampledGridEnergyDensity_limit F hLip.continuous z.1 z.2 hx.1 hx.2 hy.1 hy.2 hd hr

def concreteRightBathRemainder (N : ℕ) (f : ℕ → ℝ) : ℝ :=
  Real.sqrt (N:ℝ)*(∑ a ∈ Finset.range N, concreteEdgeEnergy N f a N)

theorem concreteRightBathRemainder_nonneg (N : ℕ) (f : ℕ → ℝ) :
    0 ≤ concreteRightBathRemainder N f := by
  unfold concreteRightBathRemainder concreteEdgeEnergy
  exact mul_nonneg (Real.sqrt_nonneg _) (Finset.sum_nonneg
    (fun a _ => mul_nonneg (concretePhysicalConductance_nonneg _ _ _) (sq_nonneg _)))

theorem concreteRightBathRemainder_eq_distance (N : ℕ) (f : ℕ → ℝ) :
    concreteRightBathRemainder N f =
      Real.sqrt (N:ℝ)*(∑ d ∈ Finset.range N,
        concretePhysicalConductance (N-1) (N-(d+1)) N*(f N-f (N-(d+1)))^2) := by
  unfold concreteRightBathRemainder
  congr 1
  symm
  apply Finset.sum_nbij (fun d : ℕ => N-(d+1))
  · intro d hd
    have h := Finset.mem_range.mp hd
    apply Finset.mem_range.mpr
    omega
  · intro d hd e he h
    have hd' := Finset.mem_range.mp hd
    have he' := Finset.mem_range.mp he
    change N-(d+1) = N-(e+1) at h
    omega
  · intro a ha
    have ha' := Finset.mem_range.mp ha
    refine ⟨N-(a+1), Finset.mem_range.mpr (by omega), ?_⟩
    change N-((N-(a+1))+1) = a
    omega
  · intro d hd
    unfold concreteEdgeEnergy
    ring

theorem concreteRightBathRemainder_le_reservoir (N : ℕ) (f : ℕ → ℝ) :
    concreteRightBathRemainder N f ≤ concreteReservoirEnergy N f := by
  rw [concreteRightBathRemainder_eq_distance]
  unfold concreteReservoirEnergy
  have hl : 0 ≤ Real.sqrt (N:ℝ)*(∑ d ∈ Finset.range N,
      concretePhysicalConductance (N-1) 0 (d+1)*(f 0-f (d+1))^2) :=
    mul_nonneg (Real.sqrt_nonneg _) (Finset.sum_nonneg
      (fun d _ => mul_nonneg (concretePhysicalConductance_nonneg _ _ _) (sq_nonneg _)))
  linarith

theorem concreteSampledRightBathRemainder_tendsto_zero (F : ℝ → ℝ) (L : NNReal)
    (hLip : LipschitzWith L F) :
    Tendsto (fun N : ℕ => concreteRightBathRemainder N (fun a => F ((a:ℝ)/(N:ℝ))))
      atTop (𝓝 0) := by
  apply squeeze_zero_norm' _ (concreteSampledReservoirEnergy_tendsto_zero F L hLip)
  filter_upwards [] with N
  rw [Real.norm_eq_abs, abs_of_nonneg (concreteRightBathRemainder_nonneg N _)]
  exact concreteRightBathRemainder_le_reservoir N _

/-- Global recovery for every fixed Lipschitz profile, including the
actual microscopic right bath. Smooth approximation of the full
form domain is a separate remaining obligation. -/
theorem concreteSampledFullGridEnergy_limit (F : ℝ → ℝ) (L : NNReal)
    (hLip : LipschitzWith L F) :
    Tendsto (fun N : ℕ => concreteFullGridEnergy N (fun a => F ((a:ℝ)/(N:ℝ))))
      atTop (𝓝 ((1/2:ℝ)*(∫ z, imageKernel matchedKernelPrefactor z.1 z.2*
        (F z.1-F z.2)^2 ∂rectangleMeasure 0 1 0 1))) := by
  have h := ((tendsto_const_nhds : Tendsto (fun _ : ℕ => (1/2:ℝ)) atTop
    (𝓝 (1/2:ℝ))).mul (sampledGridEnergyDensity_full_integral_limit F L hLip)).add
    (concreteSampledRightBathRemainder_tendsto_zero F L hLip)
  have h' : Tendsto (fun N : ℕ =>
      (1/2:ℝ)*(∫ z, sampledGridEnergyDensity F N z.1 z.2 ∂rectangleMeasure 0 1 0 1)+
        concreteRightBathRemainder N (fun a => F ((a:ℝ)/(N:ℝ))))
      atTop (𝓝 ((1/2:ℝ)*(∫ z, imageKernel matchedKernelPrefactor z.1 z.2*
        (F z.1-F z.2)^2 ∂rectangleMeasure 0 1 0 1))) := by
    simpa only [add_zero] using h
  apply Tendsto.congr' _ h'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
  have he : actualFloorEnergyDensity N (fun a => F ((a:ℝ)/(N:ℝ))) =
      (fun z => sampledGridEnergyDensity F N z.1 z.2) := by
    funext z
    simp only [actualFloorEnergyDensity, concreteEdgeEnergy,
      sampledGridEnergyDensity, scaledConductanceGrid, mul_assoc]
  rw [concreteFullGridEnergy_eq_integral_plus_bath N _ hN,he] <;> rfl

end
end PC631
