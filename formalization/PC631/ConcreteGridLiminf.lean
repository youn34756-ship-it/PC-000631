import PC631.PhysicalEnergyIntegral
import PC631.ConcreteGridCompactness
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# Lower semicontinuity for the physical network energy

Fatou's lemma applies to the actual nonnegative floor-cell energy.
The diagonal and the reflection line are null for the product measure.
The conclusion is stated in extended nonnegative reals so that no
integrability of an unknown limit is silently assumed.
-/

open MeasureTheory Set Filter
open scoped Topology ENNReal BigOperators

namespace PC631
noncomputable section

theorem actualFloorEnergyDensity_nonneg (N : ℕ) (f : ℕ → ℝ) (z : ℝ × ℝ) :
    0 ≤ actualFloorEnergyDensity N f z := by
  unfold actualFloorEnergyDensity concreteEdgeEnergy
  exact mul_nonneg (by positivity)
    (mul_nonneg (concretePhysicalConductance_nonneg _ _ _) (sq_nonneg _))

theorem actualFloorEnergyDensity_measurable (N : ℕ) (f : ℕ → ℝ) :
    Measurable (actualFloorEnergyDensity N f) := by
  let A : ℕ → ℕ → ℕ → ℝ := fun n a b =>
    (n:ℝ)^2 * Real.sqrt (n:ℝ) * concreteEdgeEnergy n f a b
  exact realCovarianceGrid_measurable A N

theorem actualFloorEnergyDensity_integrable (N : ℕ) (f : ℕ → ℝ)
    (hN : 0 < N) :
    Integrable (actualFloorEnergyDensity N f) (rectangleMeasure 0 1 0 1) := by
  exact (floorGridTable_integrable N (concreteEdgeEnergy N f) hN).const_mul
    ((N:ℝ)^2 * Real.sqrt (N:ℝ))

theorem rectangleMeasure_ae_off_diagonal (a b c d : ℝ) :
    ∀ᵐ z ∂rectangleMeasure a b c d, z.1 ≠ z.2 := by
  unfold rectangleMeasure
  have hm : MeasurableSet {z : ℝ × ℝ | z.1 ≠ z.2} :=
    (isClosed_eq continuous_fst continuous_snd).isOpen_compl.measurableSet
  apply (Measure.ae_prod_iff_ae_ae hm).2
  filter_upwards [] with x
  have hy : ∀ᵐ y ∂(volume : Measure ℝ).restrict (Ioo c d), y ≠ x :=
    (ae_ne_singleton_real x).filter_mono ae_restrict_le
  filter_upwards [hy] with y hy
  exact Ne.symm hy

theorem actualFloorEnergyDensity_le_full (N : ℕ) (f : ℕ → ℝ)
    (hN : 0 < N) :
    (∫ z, actualFloorEnergyDensity N f z ∂rectangleMeasure 0 1 0 1) ≤
      2 * concreteFullGridEnergy N f := by
  rw [concreteFullGridEnergy_eq_integral_plus_bath N f hN]
  have hb : 0 ≤ Real.sqrt (N:ℝ) *
      (∑ a ∈ Finset.range N, concreteEdgeEnergy N f a N) := by
    apply mul_nonneg (Real.sqrt_nonneg _)
    exact Finset.sum_nonneg (fun a _ =>
      mul_nonneg (concretePhysicalConductance_nonneg _ _ _) (sq_nonneg _))
  linarith

/-- Pointwise convergence of the actual grid energies along any
diverging sequence of meshes and convergent profiles. -/
theorem actualFloorEnergyDensity_limit_profile (M : ℕ → ℕ)
    (F : ℕ → ℕ → ℝ) (u : ℝ → ℝ)
    (hM : Tendsto M atTop atTop)
    (hF : ∀ x ∈ Ioo (0:ℝ) 1,
      Tendsto (fun n => F n (conductanceFloor (M n) x)) atTop (𝓝 (u x)))
    (z : ℝ × ℝ) (hz : z ∈ rectangle 0 1 0 1)
    (hd : z.1 ≠ z.2) (hr : z.1+z.2 ≠ 1) :
    Tendsto (fun n => actualFloorEnergyDensity (M n) (F n) z) atTop
      (𝓝 (imageKernel matchedKernelPrefactor z.1 z.2 * (u z.1-u z.2)^2)) := by
  have hx : z.1 ∈ Ioo (0:ℝ) 1 := hz.1
  have hy : z.2 ∈ Ioo (0:ℝ) 1 := hz.2
  have hg := (scaledConductanceGrid_limit z.1 z.2 hx.1 hx.2 hy.1 hy.2 hd hr).comp hM
  have he := ((hF z.1 hx).sub (hF z.2 hy)).pow 2
  simpa only [Function.comp_apply, scaledConductanceGrid, actualFloorEnergyDensity,
    concreteEdgeEnergy, mul_assoc] using hg.mul he

/-- Full physical liminf inequality. The integrand uses the identified
image kernel and the same conductance energy as the finite chain.
The right-hand side is twice the unordered-edge energy. -/
theorem concreteGridEnergy_liminf (M : ℕ → ℕ)
    (F : ℕ → ℕ → ℝ) (u : ℝ → ℝ)
    (hMpos : ∀ n, 0 < M n) (hM : Tendsto M atTop atTop)
    (hF : ∀ x ∈ Ioo (0:ℝ) 1,
      Tendsto (fun n => F n (conductanceFloor (M n) x)) atTop (𝓝 (u x))) :
    (∫⁻ z, ENNReal.ofReal
      (imageKernel matchedKernelPrefactor z.1 z.2 * (u z.1-u z.2)^2)
        ∂rectangleMeasure 0 1 0 1) ≤
      liminf (fun n => ENNReal.ofReal (2 * concreteFullGridEnergy (M n) (F n))) atTop := by
  let μ := rectangleMeasure 0 1 0 1
  let A : ℕ → ℝ × ℝ → ℝ≥0∞ := fun n z =>
    ENNReal.ofReal (actualFloorEnergyDensity (M n) (F n) z)
  have hm : ∀ n, Measurable (A n) := fun n =>
    ENNReal.continuous_ofReal.measurable.comp
      (actualFloorEnergyDensity_measurable (M n) (F n))
  have hae : (fun z : ℝ × ℝ => ENNReal.ofReal
      (imageKernel matchedKernelPrefactor z.1 z.2 * (u z.1-u z.2)^2)) =ᵐ[μ]
      (fun z => liminf (fun n => A n z) atTop) := by
    filter_upwards [rectangleMeasure_ae_mem 0 1 0 1,
      rectangleMeasure_ae_off_diagonal 0 1 0 1,
      rectangleMeasure_ae_off_reflection 0 1 0 1] with z hz hd hr
    exact (ENNReal.tendsto_ofReal
      (actualFloorEnergyDensity_limit_profile M F u hM hF z hz hd hr)).liminf_eq.symm
  have hbound (n : ℕ) :
      (∫⁻ z, A n z ∂μ) ≤ ENNReal.ofReal (2 * concreteFullGridEnergy (M n) (F n)) := by
    change (∫⁻ z, ENNReal.ofReal (actualFloorEnergyDensity (M n) (F n) z) ∂μ) ≤ _
    rw [← ofReal_integral_eq_lintegral_ofReal
      (actualFloorEnergyDensity_integrable (M n) (F n) (hMpos n))
      (ae_of_all μ (actualFloorEnergyDensity_nonneg (M n) (F n)))]
    exact ENNReal.ofReal_le_ofReal (actualFloorEnergyDensity_le_full (M n) (F n) (hMpos n))
  calc
    _ = ∫⁻ z, liminf (fun n => A n z) atTop ∂μ := lintegral_congr_ae hae
    _ ≤ liminf (fun n => ∫⁻ z, A n z ∂μ) atTop :=
      lintegral_liminf_le hm
    _ ≤ _ := by
      rw [liminf_eq_iSup_iInf_of_nat, liminf_eq_iSup_iInf_of_nat]
      exact iSup_mono (fun j => iInf_mono (fun k => iInf_mono (fun _ => hbound k)))

/-- The limit of any bounded-energy subsequence has finite extended
image energy. This is a direct consequence of the physical liminf
inequality, without a separate continuum regularity assumption. -/
theorem concreteGridEnergy_limit_bounded (M : ℕ → ℕ)
    (F : ℕ → ℕ → ℝ) (u : ℝ → ℝ) (C : ℝ)
    (hMpos : ∀ n, 0 < M n) (hM : Tendsto M atTop atTop)
    (hF : ∀ x ∈ Ioo (0:ℝ) 1,
      Tendsto (fun n => F n (conductanceFloor (M n) x)) atTop (𝓝 (u x)))
    (hE : ∀ n, concreteFullGridEnergy (M n) (F n) ≤ C) :
    (∫⁻ z, ENNReal.ofReal
      (imageKernel matchedKernelPrefactor z.1 z.2 * (u z.1-u z.2)^2)
        ∂rectangleMeasure 0 1 0 1) ≤ ENNReal.ofReal (2*C) := by
  apply (concreteGridEnergy_liminf M F u hMpos hM hF).trans
  rw [liminf_eq_iSup_iInf_of_nat]
  apply iSup_le
  intro j
  exact (iInf_le_of_le j (iInf_le_of_le (le_refl j) le_rfl)).trans
    (ENNReal.ofReal_le_ofReal (by linarith [hE j]))

end
end PC631
