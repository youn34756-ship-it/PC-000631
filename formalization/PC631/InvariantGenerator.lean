import PC631.PhysicalCentering

/-!
# Passing invariance to the infinitesimal generator

For a probability measure on a compact state space, expectation is a
continuous linear map for the supremum norm. Consequently a generator
defined by a uniform limit of stationary difference quotients has zero
expectation. The short-time expansion of the actual HCME covariance
transition semigroup and the existence of its invariant measure remain
separate requirements.
-/

open MeasureTheory Filter
open scoped Topology BigOperators

namespace PC631
noncomputable section

variable {Ω R : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
  [SecondCountableTopology Ω] [MeasurableSpace Ω] [BorelSpace Ω]
  [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]

theorem probabilityMean_norm_le (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ContinuousMap Ω R) :
    ‖probabilityMean μ X‖ ≤ ‖X‖ := by
  change ‖∫ s, X s ∂μ‖ ≤ ‖X‖
  have h := norm_integral_le_of_norm_le_const (μ := μ)
    (f := fun s => X s) (C := ‖X‖)
    (Filter.Eventually.of_forall fun s => X.norm_coe_le_norm s)
  simpa only [probReal_univ, mul_one] using h

def probabilityMeanCLM (μ : Measure Ω) [IsProbabilityMeasure μ] :
    ContinuousMap Ω R →L[ℝ] R :=
  (probabilityMean μ).mkContinuous 1
    (fun X => by simpa only [one_mul] using probabilityMean_norm_le μ X)

/-- Invariance at each finite step gives exact zero mean of the
difference quotients, for every choice of real scale factor. -/
theorem stationary_difference_mean (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X Y : ContinuousMap Ω R) (a : ℝ)
    (hinv : probabilityMean μ Y = probabilityMean μ X) :
    probabilityMean μ (a • (Y - X)) = 0 := by
  simp only [map_smul, map_sub, hinv, sub_self, smul_zero]

/-- Uniform convergence of invariant difference quotients implies the
infinitesimal stationarity identity, without a finite-support assumption
and without assuming the limiting identity as an extra axiom. -/
theorem stationary_generator_mean_of_uniform_limit
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X G : ContinuousMap Ω R) (Y : ℕ → ContinuousMap Ω R)
    (a : ℕ → ℝ)
    (hinv : ∀ n, probabilityMean μ (Y n) = probabilityMean μ X)
    (hlim : Tendsto (fun n => a n • (Y n - X)) atTop (𝓝 G)) :
    probabilityMean μ G = 0 := by
  have hcont : Tendsto
      (fun n => probabilityMeanCLM μ (a n • (Y n - X))) atTop
      (𝓝 (probabilityMeanCLM μ G)) :=
    (probabilityMeanCLM μ).continuous.continuousAt.tendsto.comp hlim
  have hz : (fun n => probabilityMeanCLM μ (a n • (Y n - X))) =
      (fun _ : ℕ => (0 : R)) := by
    funext n
    exact stationary_difference_mean μ X (Y n) (a n) (hinv n)
  rw [hz] at hcont
  have hc : Tendsto (fun _ : ℕ => (0 : R)) atTop (𝓝 0) := tendsto_const_nhds
  exact tendsto_nhds_unique hcont hc

/-- The first moment equation follows from invariance and a uniform
generator expansion for the original covariance observable. -/
theorem first_moment_of_invariant_approximation {ι : Type*} [Fintype ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (W : ContinuousMap Ω R) (F Ft Q : R) (J : ι → R) (γ : ℝ)
    (Y : ℕ → ContinuousMap Ω R) (a : ℕ → ℝ)
    (hinv : ∀ n, probabilityMean μ (Y n) = probabilityMean μ W)
    (hlim : Tendsto (fun n => a n • (Y n - W)) atTop
      (𝓝 (firstMomentGenerator W F Ft Q J γ))) :
    F * probabilityMean μ W + probabilityMean μ W * Ft + Q +
      γ • (∑ i, (J i * probabilityMean μ W * J i -
        probabilityMean μ W)) = 0 := by
  exact averaged_first_moment_equation μ W F Ft Q J γ
    (stationary_generator_mean_of_uniform_limit μ W _ Y a hinv hlim)

/-- The integrated quadratic generator equation follows from invariance
of the quadratic observable and its uniform short-time expansion. -/
theorem fourth_moment_of_invariant_approximation {ι : Type*} [Fintype ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (Z : ContinuousMap Ω R)
    (F Ft b H : R) (J d : ι → R) (γ : ℝ)
    (Y : ℕ → ContinuousMap Ω R) (a : ℕ → ℝ)
    (hZ : probabilityMean μ Z = 0)
    (hinv : ∀ n, probabilityMean μ (Y n) =
      probabilityMean μ (Z * ContinuousMap.const Ω H * Z))
    (hlim : Tendsto
      (fun n => a n • (Y n - Z * ContinuousMap.const Ω H * Z)) atTop
      (𝓝 (quadraticGenerator Z F Ft b H J d γ))) :
    F * integralSecondMap μ Z H + integralSecondMap μ Z H * Ft +
      integralSecondMap μ Z (Ft * H + H * F) +
      γ • (∑ i, ((J i * integralSecondMap μ Z H * J i - integralSecondMap μ Z H) +
        integralSecondMap μ Z (J i * H * J i - H) +
        (J i * integralSecondMap μ Z (J i * H * J i - H) * J i -
          integralSecondMap μ Z (J i * H * J i - H)))) =
      -(γ • (∑ i, d i * H * d i)) := by
  exact integrated_fourth_moment_equation μ Z F Ft b H J d γ hZ
    (stationary_generator_mean_of_uniform_limit μ
      (Z * ContinuousMap.const Ω H * Z) _ Y a hinv hlim)

end
end PC631
