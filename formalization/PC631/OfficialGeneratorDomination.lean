import PC631.OfficialGeneratorLocality

/-! The actual dominated-convergence implication for the corrected smooth
stationary law. The bound and measurable generator are explicit premises
here, not asserted for arbitrary smooth functions. -/

open MeasureTheory Filter
open scoped Topology ContDiff

namespace PC631
noncomputable section

theorem official_phase_growth_integrable (N : ℕ) (K lam gam TL TR C : ℝ)
    (μ : Measure (Official.PhaseSpace N))
    (hμ : Smooth.IsSmoothHCMEStationaryMeasure N K lam gam TL TR μ)
    (hK : 0 < K) (hN : 0 < N) :
    Integrable (fun z => C*(1+‖z‖^4)) μ := by
  letI : IsProbabilityMeasure μ := hμ.1
  exact ((integrable_const (1:ℝ)).add
    (official_phase_norm_fourth_integrable N K lam gam TL TR μ hμ hK hN)).const_mul C

theorem official_generator_mean_of_cutoff_domination (N : ℕ)
    (K lam gam TL TR C : ℝ) (μ : Measure (Official.PhaseSpace N))
    (hμ : Smooth.IsSmoothHCMEStationaryMeasure N K lam gam TL TR μ)
    (hK : 0 < K) (hN : 0 < N)
    (f : Official.PhaseSpace N → ℝ) (hf : ContDiff ℝ ∞ f)
    (hmeas : ∀ n : ℕ, AEStronglyMeasurable
      (fun z => Official.hcmeGenerator N K lam gam TL TR
        (officialCutoffTest ((n:ℝ)+1) f) z) μ)
    (hdom : ∀ n : ℕ, ∀ᵐ z ∂μ,
      ‖Official.hcmeGenerator N K lam gam TL TR
        (officialCutoffTest ((n:ℝ)+1) f) z‖ ≤ C*(1+‖z‖^4)) :
    (∫ z, Official.hcmeGenerator N K lam gam TL TR f z ∂μ) = 0 := by
  have hlim : Tendsto (fun n : ℕ => ∫ z,
      Official.hcmeGenerator N K lam gam TL TR
        (officialCutoffTest ((n:ℝ)+1) f) z ∂μ) atTop
      (𝓝 (∫ z, Official.hcmeGenerator N K lam gam TL TR f z ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun z => C*(1+‖z‖^4))
    · exact hmeas
    · exact official_phase_growth_integrable N K lam gam TL TR C μ hμ hK hN
    · exact hdom
    · exact Filter.Eventually.of_forall
        (official_cutoff_generator_pointwise_limit K lam gam TL TR f)
  have he : (fun n : ℕ => ∫ z, Official.hcmeGenerator N K lam gam TL TR
      (officialCutoffTest ((n:ℝ)+1) f) z ∂μ) = fun _ => (0:ℝ) := by
    funext n
    exact officialCutoffTest_stationary N K lam gam TL TR μ hμ hN _ (by positivity) f hf
  rw [he] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

end
end PC631
