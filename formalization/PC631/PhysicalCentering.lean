import PC631.IntegratedMoments

/-! Centering the covariance observable and rewriting the physical affine
drift and exchange jump. The existence and invariant law of the actual
HCME process are not assumed to follow from these algebraic statements. -/

open MeasureTheory
open scoped BigOperators

namespace PC631
noncomputable section

variable {Ω R : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
  [SecondCountableTopology Ω] [MeasurableSpace Ω] [BorelSpace Ω]
  [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]

def centeredObservable (μ : Measure Ω) [IsFiniteMeasure μ]
    (W : ContinuousMap Ω R) : ContinuousMap Ω R :=
  W - ContinuousMap.const Ω (probabilityMean μ W)

theorem centeredObservable_mean (μ : Measure Ω) [IsProbabilityMeasure μ]
    (W : ContinuousMap Ω R) :
    probabilityMean μ (centeredObservable μ W) = 0 := by
  simp only [centeredObservable, map_sub, probabilityMean_const, sub_self]

/-- In the centered coordinate, the exchange W ↦ J W J has the affine
offset Δ = J M J - M, with M the actual mean of W. -/
theorem centeredObservable_jump (μ : Measure Ω) [IsFiniteMeasure μ]
    (W : ContinuousMap Ω R) (J : R) :
    ContinuousMap.const Ω J * W * ContinuousMap.const Ω J -
        ContinuousMap.const Ω (probabilityMean μ W) =
      ContinuousMap.const Ω J * centeredObservable μ W *
        ContinuousMap.const Ω J +
        ContinuousMap.const Ω (J * probabilityMean μ W * J -
          probabilityMean μ W) := by
  ext s
  simp only [centeredObservable, ContinuousMap.mul_apply,
    ContinuousMap.add_apply, ContinuousMap.sub_apply, ContinuousMap.const_apply]
  noncomm_ring

/-- The deterministic affine drift in the centered coordinate is
FZ+ZFt+b with b=FM+MFt+Q. -/
theorem centeredObservable_drift (μ : Measure Ω) [IsFiniteMeasure μ]
    (W : ContinuousMap Ω R) (F Ft Q : R) :
    ContinuousMap.const Ω F * W + W * ContinuousMap.const Ω Ft +
        ContinuousMap.const Ω Q =
      ContinuousMap.const Ω F * centeredObservable μ W +
        centeredObservable μ W * ContinuousMap.const Ω Ft +
        ContinuousMap.const Ω (F * probabilityMean μ W +
          probabilityMean μ W * Ft + Q) := by
  ext s
  simp only [centeredObservable, ContinuousMap.mul_apply,
    ContinuousMap.add_apply, ContinuousMap.sub_apply, ContinuousMap.const_apply]
  noncomm_ring

/-- The generator of the original affine covariance dynamics applied to
the identity observable. Its mean vanishes for an invariant law, once
that stationarity result has been established. -/
def firstMomentGenerator {ι : Type*} [Fintype ι]
    (W : ContinuousMap Ω R) (F Ft Q : R) (J : ι → R) (γ : ℝ) :
    ContinuousMap Ω R :=
  ContinuousMap.const Ω F * W + W * ContinuousMap.const Ω Ft +
    ContinuousMap.const Ω Q +
      γ • (∑ i, (ContinuousMap.const Ω (J i) * W *
        ContinuousMap.const Ω (J i) - W))

theorem averaged_first_moment_equation {ι : Type*} [Fintype ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (W : ContinuousMap Ω R) (F Ft Q : R) (J : ι → R) (γ : ℝ)
    (hstat : probabilityMean μ (firstMomentGenerator W F Ft Q J γ) = 0) :
    F * probabilityMean μ W + probabilityMean μ W * Ft + Q +
      γ • (∑ i, (J i * probabilityMean μ W * J i -
        probabilityMean μ W)) = 0 := by
  simpa only [firstMomentGenerator, map_add, map_smul, map_sum, map_sub,
    probabilityMean_mul_left, probabilityMean_mul_right,
    probabilityMean_const] using hstat

end
end PC631
