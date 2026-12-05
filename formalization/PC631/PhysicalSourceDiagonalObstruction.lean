import PC631.PhysicalSourceLimit

/-! The continuum source marginal cannot be the first marginal of
any constant multiple of Lebesgue measure on the diagonal. This is the
measure-theoretic obstruction needed after the weak covariance equation
has identified the source with a scalar identity. -/

open MeasureTheory Set
open scoped Topology

namespace PC631
noncomputable section

def physicalInteriorMeasure : Measure ℝ :=
  (volume : Measure ℝ).restrict (Ioo (0:ℝ) 1)

/-- If all measurable-set integrals of the physical source density
were those of a constant density, the densities would agree a.e.
The established inverse-square-root boundary lower bound rules this out. -/
theorem physicalSourceDensity_no_constant_marginal (a : ℝ)
    (hfirst : ∀ s : Set ℝ,
      (∫ x in s,physicalSourceDensity x ∂physicalInteriorMeasure)=
        a*physicalInteriorMeasure.real s) : False := by
  let μ := physicalInteriorMeasure
  letI : Fact ((volume : Measure ℝ) (Ioo (0:ℝ) 1) < ∞) := ⟨by simp⟩
  letI : IsFiniteMeasure μ := by
    dsimp [μ,physicalInteriorMeasure]
    infer_instance
  have hsrc : Integrable physicalSourceDensity μ := by
    change IntegrableOn physicalSourceDensity (Ioo (0:ℝ) 1) volume
    exact physicalSourceDensity_integrable_of_total
      physicalTemperatureEnergyDensity_total_unconditional
  let f : ℝ → ℝ := fun x => physicalSourceDensity x-a
  have hf : Integrable f μ := hsrc.sub (integrable_const a)
  have hzero (s : Set ℝ) : (∫ x in s,f x ∂μ)=0 := by
    calc
      _ = (∫ x in s,physicalSourceDensity x ∂μ)-
          ∫ x in s,a ∂μ := by
        exact integral_sub hsrc.integrableOn (integrable_const a)
      _ = a*μ.real s-μ.real s*a := by
        rw [hfirst s,setIntegral_const]
        simp only [smul_eq_mul]
        change a*μ.real s-μ.real s*a=0
      _ = 0 := by ring
  let g : ℝ → ℝ := hf.1.mk f
  have hfg : f=ᵐ[μ] g := hf.1.ae_eq_mk
  have hg : Integrable g μ := hf.congr hfg
  have hgm : StronglyMeasurable g := hf.1.stronglyMeasurable_mk
  let S : Set ℝ := {x | 0≤g x}
  have hS : MeasurableSet S := stronglyMeasurable_const.measurableSet_le hgm
  have hSc : MeasurableSet Sᶜ := hS.compl
  have hzeroG (s : Set ℝ) (hs : MeasurableSet s) :
      (∫ x in s,g x ∂μ)=0 := by
    calc
      _ = ∫ x in s,f x ∂μ := by
        apply setIntegral_congr_ae hs
        filter_upwards [hfg] with x hx hxs
        exact hx.symm
      _ = 0 := hzero s
  have hpos : 0≤ᵐ[μ.restrict S] g := by
    filter_upwards [ae_restrict_mem hS] with x hx
    exact hx
  have hposZero : g=ᵐ[μ.restrict S] 0 :=
    (setIntegral_eq_zero_iff_of_nonneg_ae hpos hg.integrableOn).mp
      (hzeroG S hS)
  have hneg : 0≤ᵐ[μ.restrict Sᶜ] (fun x => -g x) := by
    filter_upwards [ae_restrict_mem hSc] with x hx
    exact neg_nonneg.mpr (le_of_lt (lt_of_not_ge hx))
  have hnegIntegral : (∫ x in Sᶜ,-g x ∂μ)=0 := by
    rw [integral_neg,hzeroG Sᶜ hSc]
  have hnegZero : (fun x => -g x)=ᵐ[μ.restrict Sᶜ] 0 :=
    (setIntegral_eq_zero_iff_of_nonneg_ae hneg hg.neg.integrableOn).mp
      hnegIntegral
  have hneg' : g=ᵐ[μ.restrict Sᶜ] 0 := by
    filter_upwards [hnegZero] with x hx
    exact neg_eq_zero.mp hx
  have hg0 : g=ᵐ[μ] 0 :=
    ae_of_ae_restrict_of_ae_restrict_compl S hposZero hneg'
  have hf0 : f=ᵐ[μ] 0 := by
    filter_upwards [hfg,hg0] with x hx hz
    rw [hx,hz]
  have hconst : ∀ᵐ x ∂μ,physicalSourceDensity x=a := by
    filter_upwards [hf0] with x hx
    dsimp [f] at hx
    linarith
  exact physicalSourceDensity_not_ae_constant a hconst

end
end PC631
