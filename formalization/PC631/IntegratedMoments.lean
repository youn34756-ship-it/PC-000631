import Mathlib

/-!
# Continuous probability averages of centered moments

The underlying sample space is a compact second-countable topological space
with its Borel sigma algebra. The measure is an arbitrary probability
measure, not necessarily atomic. Continuous observables on the compact
space are integrable. A real normed algebra models matrix operators with
the operator norm. These lemmas derive the stationary moment equation from
the vanishing of the integrated quadratic generator; construction of the
physical invariant law and its stationarity identity are not proved here.
-/

open MeasureTheory
open scoped BigOperators

namespace PC631
noncomputable section

variable {Ω R : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
  [SecondCountableTopology Ω] [MeasurableSpace Ω] [BorelSpace Ω]
  [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]

theorem compact_observable_integrable (μ : Measure Ω) [IsFiniteMeasure μ]
    (X : ContinuousMap Ω R) : Integrable (fun s => X s) μ := by
  have hc : IsCompact ((fun s : Ω => ‖X s‖) '' Set.univ) :=
    isCompact_univ.image X.continuous.norm
  obtain ⟨b, hb⟩ := hc.bddAbove
  exact (integrable_const b).mono' X.continuous.stronglyMeasurable.aestronglyMeasurable
    (Filter.Eventually.of_forall fun s => hb ⟨s, Set.mem_univ s, rfl⟩)

/-- The Bochner expectation is a linear map on continuous observables. -/
def probabilityMean (μ : Measure Ω) [IsFiniteMeasure μ] :
    ContinuousMap Ω R →ₗ[ℝ] R where
  toFun X := ∫ s, X s ∂μ
  map_add' X Y := by
    exact integral_add (compact_observable_integrable μ X)
      (compact_observable_integrable μ Y)
  map_smul' a X := by
    exact integral_smul a (fun s => X s)

theorem probabilityMean_const (μ : Measure Ω) [IsProbabilityMeasure μ] (a : R) :
    probabilityMean μ (ContinuousMap.const Ω a) = a := by
  change (∫ _ : Ω, a ∂μ) = a
  rw [integral_const, probReal_univ, one_smul]

theorem probabilityMean_mul_left (μ : Measure Ω) [IsFiniteMeasure μ]
    (a : R) (X : ContinuousMap Ω R) :
    probabilityMean μ (ContinuousMap.const Ω a * X) = a * probabilityMean μ X := by
  exact integral_const_mul_of_integrable (compact_observable_integrable μ X)

theorem probabilityMean_mul_right (μ : Measure Ω) [IsFiniteMeasure μ]
    (a : R) (X : ContinuousMap Ω R) :
    probabilityMean μ (X * ContinuousMap.const Ω a) = probabilityMean μ X * a := by
  exact integral_mul_const_of_integrable (compact_observable_integrable μ X)

def integralSecondMap (μ : Measure Ω) [IsFiniteMeasure μ]
    (Z : ContinuousMap Ω R) (H : R) : R :=
  probabilityMean μ (Z * ContinuousMap.const Ω H * Z)

theorem integralSecondMap_add (μ : Measure Ω) [IsFiniteMeasure μ]
    (Z : ContinuousMap Ω R) (H G : R) :
    integralSecondMap μ Z (H + G) =
      integralSecondMap μ Z H + integralSecondMap μ Z G := by
  have hc : ContinuousMap.const Ω (H + G) =
      ContinuousMap.const Ω H + ContinuousMap.const Ω G := by
    ext s
    rfl
  simp only [integralSecondMap, hc, mul_add, add_mul, map_add]

theorem integralSecondMap_sub (μ : Measure Ω) [IsFiniteMeasure μ]
    (Z : ContinuousMap Ω R) (H G : R) :
    integralSecondMap μ Z (H - G) =
      integralSecondMap μ Z H - integralSecondMap μ Z G := by
  have hc : ContinuousMap.const Ω (H - G) =
      ContinuousMap.const Ω H - ContinuousMap.const Ω G := by
    ext s
    rfl
  simp only [integralSecondMap, hc, mul_sub, sub_mul, map_sub]

/-- Centering cancels the mixed terms for arbitrary compactly supported
probability laws, without a finite-support hypothesis. -/
theorem integral_centered_shift (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z : ContinuousMap Ω R) (d H : R) (hZ : probabilityMean μ Z = 0) :
    integralSecondMap μ (Z + ContinuousMap.const Ω d) H =
      integralSecondMap μ Z H + d * H * d := by
  unfold integralSecondMap
  calc
    _ = probabilityMean μ
      (Z * ContinuousMap.const Ω H * Z +
        Z * ContinuousMap.const Ω H * ContinuousMap.const Ω d +
        (ContinuousMap.const Ω d * (ContinuousMap.const Ω H * Z) +
          ContinuousMap.const Ω d * ContinuousMap.const Ω H *
            ContinuousMap.const Ω d)) := by
      congr 1
      noncomm_ring
    _ = _ := by
      simp only [map_add, probabilityMean_mul_left, probabilityMean_mul_right,
        probabilityMean_const, hZ, mul_zero, zero_mul, zero_add, add_zero]

theorem integral_conjugation (μ : Measure Ω) [IsFiniteMeasure μ]
    (Z : ContinuousMap Ω R) (J H : R) :
    integralSecondMap μ (ContinuousMap.const Ω J * Z * ContinuousMap.const Ω J) H =
      J * integralSecondMap μ Z (J * H * J) * J := by
  unfold integralSecondMap
  have hc : ContinuousMap.const Ω (J * H * J) =
      ContinuousMap.const Ω J * ContinuousMap.const Ω H * ContinuousMap.const Ω J := by
    ext s
    rfl
  rw [hc]
  calc
    _ = probabilityMean μ (ContinuousMap.const Ω J *
        (Z * (ContinuousMap.const Ω J * ContinuousMap.const Ω H *
          ContinuousMap.const Ω J) * Z) * ContinuousMap.const Ω J) := by
      congr 1
      noncomm_ring
    _ = _ := by rw [probabilityMean_mul_right, probabilityMean_mul_left]

theorem integral_centered_conjugation_jump (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z : ContinuousMap Ω R) (J d H : R) (hZ : probabilityMean μ Z = 0) :
    integralSecondMap μ (ContinuousMap.const Ω J * Z * ContinuousMap.const Ω J +
      ContinuousMap.const Ω d) H - integralSecondMap μ Z H =
      J * integralSecondMap μ Z (J * H * J) * J -
        integralSecondMap μ Z H + d * H * d := by
  have hz : probabilityMean μ (ContinuousMap.const Ω J * Z *
      ContinuousMap.const Ω J) = 0 := by
    simp only [probabilityMean_mul_right, probabilityMean_mul_left, hZ,
      mul_zero, zero_mul]
  rw [integral_centered_shift μ _ d H hz, integral_conjugation]
  abel

/-- Quadratic continuous drift, with the constant affine term removed
only by the vanishing of the first centered moment. -/
theorem integral_centered_continuous_drift (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z : ContinuousMap Ω R) (F Ft b H : R) (hZ : probabilityMean μ Z = 0) :
    probabilityMean μ
      ((ContinuousMap.const Ω F * Z + Z * ContinuousMap.const Ω Ft +
        ContinuousMap.const Ω b) * ContinuousMap.const Ω H * Z +
        Z * ContinuousMap.const Ω H * (ContinuousMap.const Ω F * Z +
          Z * ContinuousMap.const Ω Ft + ContinuousMap.const Ω b)) =
      F * integralSecondMap μ Z H + integralSecondMap μ Z H * Ft +
        integralSecondMap μ Z (Ft * H + H * F) := by
  unfold integralSecondMap
  have hc : ContinuousMap.const Ω (Ft * H + H * F) =
      ContinuousMap.const Ω Ft * ContinuousMap.const Ω H +
      ContinuousMap.const Ω H * ContinuousMap.const Ω F := by
    ext s
    rfl
  rw [hc]
  calc
    _ = probabilityMean μ (ContinuousMap.const Ω F *
        (Z * ContinuousMap.const Ω H * Z) +
        (Z * ContinuousMap.const Ω H * Z) * ContinuousMap.const Ω Ft +
        (Z * (ContinuousMap.const Ω Ft * ContinuousMap.const Ω H +
          ContinuousMap.const Ω H * ContinuousMap.const Ω F) * Z +
          (ContinuousMap.const Ω b * (ContinuousMap.const Ω H * Z) +
            Z * (ContinuousMap.const Ω H * ContinuousMap.const Ω b)))) := by
      congr 1
      noncomm_ring
    _ = _ := by
      have hconst : ContinuousMap.const Ω H * ContinuousMap.const Ω b =
          ContinuousMap.const Ω (H * b) := by ext s; rfl
      rw [hconst]
      simp only [map_add, probabilityMean_mul_left, probabilityMean_mul_right,
        hZ, zero_mul, mul_zero, add_zero, zero_add]

/-- The synchronous contribution is kept in the integrated jump identity. -/
theorem integral_centered_jump_split (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z : ContinuousMap Ω R) (J d H : R) (hZ : probabilityMean μ Z = 0) :
    integralSecondMap μ (ContinuousMap.const Ω J * Z * ContinuousMap.const Ω J +
      ContinuousMap.const Ω d) H - integralSecondMap μ Z H =
      (J * integralSecondMap μ Z H * J - integralSecondMap μ Z H) +
      integralSecondMap μ Z (J * H * J - H) +
      (J * integralSecondMap μ Z (J * H * J - H) * J -
        integralSecondMap μ Z (J * H * J - H)) + d * H * d := by
  rw [integral_centered_conjugation_jump μ Z J d H hZ, integralSecondMap_sub]
  simp only [integralSecondMap_sub, mul_sub, sub_mul]
  abel

/-- The pointwise quadratic generator for the centered matrix dynamics
with drift FZ+ZFt+b and jumps Z ↦ J_i Z J_i+d_i. -/
def quadraticGenerator {ι : Type*} [Fintype ι]
    (Z : ContinuousMap Ω R) (F Ft b H : R) (J d : ι → R) (γ : ℝ) :
    ContinuousMap Ω R :=
  let drift := ContinuousMap.const Ω F * Z + Z * ContinuousMap.const Ω Ft +
    ContinuousMap.const Ω b
  drift * ContinuousMap.const Ω H * Z + Z * ContinuousMap.const Ω H * drift +
    γ • (∑ i, ((ContinuousMap.const Ω (J i) * Z *
      ContinuousMap.const Ω (J i) + ContinuousMap.const Ω (d i)) *
      ContinuousMap.const Ω H *
      (ContinuousMap.const Ω (J i) * Z *
        ContinuousMap.const Ω (J i) + ContinuousMap.const Ω (d i)) -
      Z * ContinuousMap.const Ω H * Z))

/-- Equation (3), evaluated at a test operator H, follows from the
integrated quadratic generator stationarity identity. The latter is
an explicit hypothesis about the physical stationary process. -/
theorem integrated_fourth_moment_equation {ι : Type*} [Fintype ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (Z : ContinuousMap Ω R)
    (F Ft b H : R) (J d : ι → R) (γ : ℝ)
    (hZ : probabilityMean μ Z = 0)
    (hstat : probabilityMean μ (quadraticGenerator Z F Ft b H J d γ) = 0) :
    F * integralSecondMap μ Z H + integralSecondMap μ Z H * Ft +
      integralSecondMap μ Z (Ft * H + H * F) +
      γ • (∑ i, ((J i * integralSecondMap μ Z H * J i - integralSecondMap μ Z H) +
        integralSecondMap μ Z (J i * H * J i - H) +
        (J i * integralSecondMap μ Z (J i * H * J i - H) * J i -
          integralSecondMap μ Z (J i * H * J i - H)))) =
      -(γ • (∑ i, d i * H * d i)) := by
  have h := hstat
  simp only [quadraticGenerator, map_add, map_smul, map_sum, map_sub] at h
  -- The drift terms must be kept together to apply the centered drift lemma.
  have hdrift := integral_centered_continuous_drift μ Z F Ft b H hZ
  simp only [map_add] at hdrift
  rw [hdrift] at h
  have hj : ∀ i, probabilityMean μ
      ((ContinuousMap.const Ω (J i) * Z * ContinuousMap.const Ω (J i) +
        ContinuousMap.const Ω (d i)) * ContinuousMap.const Ω H *
        (ContinuousMap.const Ω (J i) * Z * ContinuousMap.const Ω (J i) +
          ContinuousMap.const Ω (d i))) -
        probabilityMean μ (Z * ContinuousMap.const Ω H * Z) =
      (J i * integralSecondMap μ Z H * J i - integralSecondMap μ Z H) +
      integralSecondMap μ Z (J i * H * J i - H) +
      (J i * integralSecondMap μ Z (J i * H * J i - H) * J i -
        integralSecondMap μ Z (J i * H * J i - H)) + d i * H * d i := by
    intro i
    exact integral_centered_jump_split μ Z (J i) (d i) H hZ
  simp_rw [hj] at h
  rw [Finset.sum_add_distrib, smul_add] at h
  apply eq_neg_of_add_eq_zero_left
  simpa only [add_assoc] using h

end
end PC631
