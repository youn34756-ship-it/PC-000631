import PC631.PhysicalCurrentLimit
import PC631.SourceMarginalConvergence

/-!
# Actual source marginal and its nonconstancy

The spectral current limit supplies integrability and total mass,
and the physical temperature convergence supplies pointwise
convergence. The exact row density converges in L1 to the source
in the original proof. Its positive integral and established
boundary obstruction rule out every constant, including zero.
-/

open MeasureTheory Filter Set
open scoped Topology ENNReal BigOperators

namespace PC631
noncomputable section

theorem oddTemperature_measurable : Measurable oddTemperature := by
  apply measurable_of_tendsto_metrizable (f := fun n : ℕ => oddPartialTemperature (n+1))
  · intro n
    exact (oddPartialTemperature_lipschitz (n+1) (by omega)).continuous.measurable
  · rw [tendsto_pi_nhds]
    intro x
    have h : Tendsto (fun n : ℕ => n+1) atTop atTop := by
      apply tendsto_atTop_mono' atTop _ tendsto_id
      exact Eventually.of_forall (fun n => Nat.le_succ n)
    exact (oddPartialTemperature_limit x).comp h

theorem imageSum_measurable : Measurable imageSum := by
  have h := imageSum_ofReal_measurable.ennreal_toReal
  simpa only [ENNReal.toReal_ofReal (imageSum_nonneg _)] using h

theorem physicalTemperatureEnergyDensity_measurable : Measurable physicalTemperatureEnergyDensity := by
  unfold physicalTemperatureEnergyDensity imageKernel
  exact (measurable_const.mul
    ((imageSum_measurable.comp (measurable_fst.sub measurable_snd)).add
      (imageSum_measurable.comp (measurable_fst.add measurable_snd)))).mul
    (((oddTemperature_measurable.comp measurable_fst).sub
      (oddTemperature_measurable.comp measurable_snd)).pow_const 2)

theorem physicalTemperatureEnergyDensity_integrable_of_total
    (h : (∫⁻ z,ENNReal.ofReal (physicalTemperatureEnergyDensity z)
      ∂rectangleMeasure 0 1 0 1)=ENNReal.ofReal physicalSharpEnergy) :
    Integrable physicalTemperatureEnergyDensity (rectangleMeasure 0 1 0 1) := by
  refine ⟨physicalTemperatureEnergyDensity_measurable.aestronglyMeasurable,?_⟩
  apply (hasFiniteIntegral_iff_ofReal (ae_of_all _ physicalTemperatureEnergyDensity_nonneg)).2
  rw [h]
  exact ENNReal.ofReal_lt_top

theorem physicalTemperatureEnergyDensity_integral_of_total
    (h : (∫⁻ z,ENNReal.ofReal (physicalTemperatureEnergyDensity z)
      ∂rectangleMeasure 0 1 0 1)=ENNReal.ofReal physicalSharpEnergy) :
    (∫ z,physicalTemperatureEnergyDensity z ∂rectangleMeasure 0 1 0 1)=physicalSharpEnergy := by
  have he := (ofReal_integral_eq_lintegral_ofReal
    (physicalTemperatureEnergyDensity_integrable_of_total h)
    (ae_of_all _ physicalTemperatureEnergyDensity_nonneg)).trans h
  have hr := congrArg ENNReal.toReal he
  simpa only [ENNReal.toReal_ofReal (integral_nonneg physicalTemperatureEnergyDensity_nonneg),
    ENNReal.toReal_ofReal physicalSharpEnergy_pos.le] using hr

def physicalSourceDensity : ℝ → ℝ :=
  sourceDensity oddTemperature (imageKernel matchedKernelPrefactor)

theorem physicalSourceDensity_eq_open (x : ℝ) :
    physicalSourceDensity x=∫ y in Ioo (0:ℝ) 1,physicalTemperatureEnergyDensity (x,y) := by
  unfold physicalSourceDensity sourceDensity physicalTemperatureEnergyDensity
  rw [restrict_Ioo_eq_restrict_Icc]

theorem physicalSourceDensity_integrable_of_total
    (h : (∫⁻ z,ENNReal.ofReal (physicalTemperatureEnergyDensity z)
      ∂rectangleMeasure 0 1 0 1)=ENNReal.ofReal physicalSharpEnergy) :
    IntegrableOn physicalSourceDensity (Ioo (0:ℝ) 1) := by
  have hi := physicalTemperatureEnergyDensity_integrable_of_total h
  unfold rectangleMeasure at hi
  have hj := hi.integral_prod_left
  apply hj.congr
  exact ae_of_all _ (fun x => (physicalSourceDensity_eq_open x).symm)

theorem physicalSourceDensity_integral_of_total
    (h : (∫⁻ z,ENNReal.ofReal (physicalTemperatureEnergyDensity z)
      ∂rectangleMeasure 0 1 0 1)=ENNReal.ofReal physicalSharpEnergy) :
    (∫ x in Ioo (0:ℝ) 1,physicalSourceDensity x)=physicalSharpEnergy := by
  have hi := physicalTemperatureEnergyDensity_integrable_of_total h
  have he := physicalTemperatureEnergyDensity_integral_of_total h
  unfold rectangleMeasure at hi he
  rw [integral_prod _ hi] at he
  simp_rw [physicalSourceDensity_eq_open]
  exact he

theorem physicalSourceDensity_not_constant_of_total
    (h : (∫⁻ z,ENNReal.ofReal (physicalTemperatureEnergyDensity z)
      ∂rectangleMeasure 0 1 0 1)=ENNReal.ofReal physicalSharpEnergy) (k : ℝ) :
    ¬ (∀ᵐ x ∂volume.restrict (Ioo (0:ℝ) 1),physicalSourceDensity x=k) := by
  intro hk
  have hI := physicalSourceDensity_integral_of_total h
  rw [integral_congr_ae hk, setIntegral_const, Real.volume_real_Ioo] at hI
  norm_num [smul_eq_mul] at hI
  have hkpos : 0<k := hI.symm ▸ physicalSharpEnergy_pos
  exact explicit_source_not_ae_positive_constant matchedKernelPrefactor k
    (by unfold matchedKernelPrefactor; positivity) hkpos hk

theorem physicalInteriorRowDensity_actual_L1_limit
    (M : ℕ → ℕ) (F : ℕ → ℕ → ℝ)
    (hpos : ∀ n,0<M n) (hM : Tendsto M atTop atTop)
    (hleft : ∀ n,F n 0=1) (hright : ∀ n,F n (M n)=0)
    (hmin : ∀ n (g : ℕ → ℝ),g 0=1 → g (M n)=0 →
      concreteFullGridEnergy (M n) (F n)≤concreteFullGridEnergy (M n) g) :
    Tendsto (fun n => ∫ x in Ioo (0:ℝ) 1,
      |physicalInteriorRowDensity (M n) (F n) x-physicalSourceDensity x|)
      atTop (𝓝 0) := by
  have hU := concreteGrid_minimizer_temperature_limit M F hpos hM hleft hright hmin
  have hF (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) :
      Tendsto (fun n => F n (conductanceFloor (M n) x)) atTop (𝓝 (oddTemperature x)) :=
    hU.tendsto_at (⟨x,⟨hx.1.le,hx.2.le⟩⟩ : PC631UnitInterval)
  have htotal := physicalTemperatureEnergyDensity_total M F hpos hM hleft hright hmin
  have hi := physicalTemperatureEnergyDensity_integrable_of_total htotal
  have hmass := physicalFloorEnergy_integral_limit M F hpos hM hleft hright hmin
  rw [← physicalTemperatureEnergyDensity_integral_of_total htotal] at hmass
  simp_rw [physicalSourceDensity_eq_open]
  exact physicalInteriorRowDensity_L1_limit M F oddTemperature hpos hM hF
    physicalTemperatureEnergyDensity_measurable hi hmass

end
end PC631
