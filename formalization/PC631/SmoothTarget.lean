import PC631.OfficialTarget

/-! Explicit smooth version of the physical target, kept separate from the
unchanged original formal target. Only the regularity order of stationary
tests is changed. The negative certificate for the analytic version does
not prove this conjecture false. -/

open scoped ContDiff
namespace PC631.Smooth
open PC631.Official

def IsSmoothHCMEStationaryMeasure (N : ℕ) (K lam gam TL TR : ℝ)
    (μ : MeasureTheory.Measure (PhaseSpace N)) : Prop :=
  MeasureTheory.IsProbabilityMeasure μ ∧
  (∀ f : PhaseSpace N → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
    ∫ z, hcmeGenerator N K lam gam TL TR f z ∂μ = 0) ∧
  (∀ i : ℕ, 1 ≤ i → i ≤ N →
    MeasureTheory.Integrable (fun z => (localEnergy N K i z) ^ 2) μ)


/-- Every smooth stationary measure also satisfies the original, weaker
analytic test predicate. The reverse implication is not asserted. -/
theorem smooth_stationary_is_original (N : ℕ) (K lam gam TL TR : ℝ)
    (μ : MeasureTheory.Measure (PhaseSpace N))
    (hμ : IsSmoothHCMEStationaryMeasure N K lam gam TL TR μ) :
    IsHCMEStationaryMeasure N K lam gam TL TR μ := by
  refine ⟨hμ.1, ?_, hμ.2.2⟩
  intro g hg hs
  exact hμ.2.1 g (hg.of_le le_top) hs

def SmoothHCMEConjecture : Prop :=
    ∃ c : ℝ, c > 0 ∧
      (∃ G : ℝ → ℝ → ℝ, IsInvFracKernel G) ∧
      ∀ (K lam gam TL TR : ℝ),
        K > 0 → lam > 0 → gam > 0 → TL > 0 → TR > 0 → TL ≠ TR →
        (∀ N : ℕ, 2 ≤ N → ∃ μ, IsSmoothHCMEStationaryMeasure N K lam gam TL TR μ) ∧
        ∀ (μ : (N : ℕ) → MeasureTheory.Measure (PhaseSpace N)),
          (∀ N : ℕ, 2 ≤ N → IsSmoothHCMEStationaryMeasure N K lam gam TL TR (μ N)) →
          ∀ (G : ℝ → ℝ → ℝ), IsInvFracKernel G →
            ∀ x y : ℝ, x ∈ Set.Ioo 0 1 → y ∈ Set.Ioo 0 1 → x ≠ y →
              Filter.Tendsto
                (fun N : ℕ =>
                  (N : ℝ) *
                    measureCov (μ N)
                      (localEnergy N K ⌊(N : ℝ) * x⌋₊)
                      (localEnergy N K ⌊(N : ℝ) * y⌋₊))
                Filter.atTop
                (nhds (c * (TL - TR) ^ 2 * G x y))

/-- The exact fixed-parameter consequence, retaining both existence
and the universal stationary-family and pointwise quantifiers. -/
def SmoothMatchedCaseClaim (c : ℝ) : Prop :=
  (∀ N : ℕ, 2 ≤ N → ∃ μ, IsSmoothHCMEStationaryMeasure N 1 1 1 2 1 μ) ∧
  ∀ (μ : (N : ℕ) → MeasureTheory.Measure (PhaseSpace N)),
    (∀ N : ℕ, 2 ≤ N → IsSmoothHCMEStationaryMeasure N 1 1 1 2 1 (μ N)) →
    ∀ (G : ℝ → ℝ → ℝ), IsInvFracKernel G →
      ∀ x y : ℝ, x ∈ Set.Ioo 0 1 → y ∈ Set.Ioo 0 1 → x ≠ y →
        Filter.Tendsto
          (fun N : ℕ => (N : ℝ)*measureCov (μ N)
            (localEnergy N 1 ⌊(N : ℝ)*x⌋₊) (localEnergy N 1 ⌊(N : ℝ)*y⌋₊))
          Filter.atTop (nhds (c*G x y))

theorem smooth_conjecture_matched_case (h : SmoothHCMEConjecture) :
    ∃ c : ℝ,0<c ∧ (∃ G : ℝ → ℝ → ℝ,IsInvFracKernel G) ∧ SmoothMatchedCaseClaim c := by
  obtain ⟨c,hc,hG,hall⟩ := h
  refine ⟨c,hc,hG,?_⟩
  have hm := hall 1 1 1 2 1 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  refine ⟨hm.1,?_⟩
  intro μ hμ G hG' x y hx hy hxy
  simpa only [show (2:ℝ)-1=1 by norm_num,one_pow,mul_one] using
    hm.2 μ hμ G hG' x y hx hy hxy

/-- A reduction of the original target, not an assertion of the
unproved fixed-case refutation. -/
theorem smooth_refutation_of_matched_refutation
    (h : ∀ c : ℝ,0<c → (∃ G : ℝ → ℝ → ℝ,IsInvFracKernel G) →
      ¬SmoothMatchedCaseClaim c) : ¬SmoothHCMEConjecture := by
  intro hc
  obtain ⟨c,hpos,hG,hm⟩ := smooth_conjecture_matched_case hc
  exact h c hpos hG hm


end PC631.Smooth
