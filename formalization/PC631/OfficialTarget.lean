import Mathlib

/-!
# Exact official statement retained as a proposition

The definitions and quantified statement below are taken from the
uploaded PC-000631 Challenge.lean. Only namespace qualification and the
conversion of its unsolved theorem declaration to a Prop definition
are made. No placeholder theorem or axiom is introduced.

The official checker currently requests the affirmative conjecture.
The intended research target is the negation of this same proposition.
-/

namespace PC631.Official

abbrev PhaseSpace (N : ℕ) : Type := (Fin N → ℝ) × (Fin N → ℝ)

def qFixed (N : ℕ) (q : Fin N → ℝ) (i : ℕ) : ℝ :=
  if h : 1 ≤ i ∧ i ≤ N then q ⟨i - 1, by omega⟩ else 0

noncomputable def localEnergy (N : ℕ) (K : ℝ) (i : ℕ) (z : PhaseSpace N) : ℝ :=
  if h : 1 ≤ i ∧ i ≤ N then
    (z.2 ⟨i - 1, by omega⟩) ^ 2 / 2 + K * (qFixed N z.1 (i + 1) - qFixed N z.1 i) ^ 2 / 2
  else 0

noncomputable def partialQ {N : ℕ} (k : Fin N) (f : PhaseSpace N → ℝ) (z : PhaseSpace N) : ℝ :=
  deriv (fun t : ℝ => f (Function.update z.1 k t, z.2)) (z.1 k)

noncomputable def partialP {N : ℕ} (k : Fin N) (f : PhaseSpace N → ℝ) (z : PhaseSpace N) : ℝ :=
  deriv (fun t : ℝ => f (z.1, Function.update z.2 k t)) (z.2 k)

noncomputable def partialPP {N : ℕ} (k : Fin N) (f : PhaseSpace N → ℝ) (z : PhaseSpace N) : ℝ :=
  deriv (deriv (fun t : ℝ => f (z.1, Function.update z.2 k t))) (z.2 k)

def swapAdjMomenta (N : ℕ) (j : Fin (N - 1)) (p : Fin N → ℝ) : Fin N → ℝ :=
  p ∘ Equiv.swap ⟨j.1, by omega⟩ ⟨j.1 + 1, by omega⟩

noncomputable def hcmeGenerator (N : ℕ) (K lam gam TL TR : ℝ)
    (f : PhaseSpace N → ℝ) (z : PhaseSpace N) : ℝ :=
  let hamPart := ∑ k : Fin N,
    (z.2 k * partialQ k f z +
      K * (qFixed N z.1 (k.1 + 2) - 2 * qFixed N z.1 (k.1 + 1) + qFixed N z.1 k.1) *
        partialP k f z)
  let bathPart := if h : 1 ≤ N then
    let kL : Fin N := ⟨0, by omega⟩
    let kR : Fin N := ⟨N - 1, by omega⟩
    lam * (-z.2 kL * partialP kL f z + TL * partialPP kL f z) +
    lam * (-z.2 kR * partialP kR f z + TR * partialPP kR f z)
  else 0
  let exchPart := gam * ∑ j : Fin (N - 1), (f (z.1, swapAdjMomenta N j z.2) - f z)
  hamPart + bathPart + exchPart

def IsHCMEStationaryMeasure (N : ℕ) (K lam gam TL TR : ℝ)
    (μ : MeasureTheory.Measure (PhaseSpace N)) : Prop :=
  MeasureTheory.IsProbabilityMeasure μ ∧
  (∀ f : PhaseSpace N → ℝ, ContDiff ℝ ⊤ f → HasCompactSupport f →
    ∫ z, hcmeGenerator N K lam gam TL TR f z ∂μ = 0) ∧
  (∀ i : ℕ, 1 ≤ i → i ≤ N →
    MeasureTheory.Integrable (fun z => (localEnergy N K i z) ^ 2) μ)

noncomputable def measureCov {α : Type*} [MeasurableSpace α]
    (μ : MeasureTheory.Measure α) (X Y : α → ℝ) : ℝ :=
  ∫ z, (X z - ∫ w, X w ∂μ) * (Y z - ∫ w, Y w ∂μ) ∂μ

noncomputable def neumannCosCoeff (m : ℕ) (u : ℝ → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, u t * (Real.sqrt 2 * Real.cos ((m : ℝ) * Real.pi * t))

def InDirichletH34 (u : ℝ → ℝ) : Prop :=
  ContinuousOn u (Set.Icc 0 1) ∧
  u 0 = 0 ∧
  u 1 = 0 ∧
  Summable (fun m : ℕ =>
    (((m + 1 : ℕ) : ℝ) * Real.pi) ^ ((3 : ℝ) / 2) * (neumannCosCoeff (m + 1) u) ^ 2)

noncomputable def neumannFracForm (u v : ℝ → ℝ) : ℝ :=
  ∑' m : ℕ,
    (((m + 1 : ℕ) : ℝ) * Real.pi) ^ ((3 : ℝ) / 2) *
      neumannCosCoeff (m + 1) u * neumannCosCoeff (m + 1) v

def IsInvFracKernel (G : ℝ → ℝ → ℝ) : Prop :=
  ContinuousOn (Function.uncurry G) (Set.Icc 0 1 ×ˢ Set.Icc 0 1) ∧
  ∀ f : ℝ → ℝ, ContinuousOn f (Set.Icc 0 1) →
    let u := fun x : ℝ => ∫ y in (0 : ℝ)..1, G x y * f y
    InDirichletH34 u ∧
      ∀ v : ℝ → ℝ, InDirichletH34 v → neumannFracForm u v = ∫ x in (0 : ℝ)..1, f x * v x

def HCMEConjecture : Prop :=
    ∃ c : ℝ, c > 0 ∧
      (∃ G : ℝ → ℝ → ℝ, IsInvFracKernel G) ∧
      ∀ (K lam gam TL TR : ℝ),
        K > 0 → lam > 0 → gam > 0 → TL > 0 → TR > 0 → TL ≠ TR →
        (∀ N : ℕ, 2 ≤ N → ∃ μ, IsHCMEStationaryMeasure N K lam gam TL TR μ) ∧
        ∀ (μ : (N : ℕ) → MeasureTheory.Measure (PhaseSpace N)),
          (∀ N : ℕ, 2 ≤ N → IsHCMEStationaryMeasure N K lam gam TL TR (μ N)) →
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
def MatchedCaseClaim (c : ℝ) : Prop :=
  (∀ N : ℕ, 2 ≤ N → ∃ μ, IsHCMEStationaryMeasure N 1 1 1 2 1 μ) ∧
  ∀ (μ : (N : ℕ) → MeasureTheory.Measure (PhaseSpace N)),
    (∀ N : ℕ, 2 ≤ N → IsHCMEStationaryMeasure N 1 1 1 2 1 (μ N)) →
    ∀ (G : ℝ → ℝ → ℝ), IsInvFracKernel G →
      ∀ x y : ℝ, x ∈ Set.Ioo 0 1 → y ∈ Set.Ioo 0 1 → x ≠ y →
        Filter.Tendsto
          (fun N : ℕ => (N : ℝ)*measureCov (μ N)
            (localEnergy N 1 ⌊(N : ℝ)*x⌋₊) (localEnergy N 1 ⌊(N : ℝ)*y⌋₊))
          Filter.atTop (nhds (c*G x y))

theorem official_conjecture_matched_case (h : HCMEConjecture) :
    ∃ c : ℝ,0<c ∧ (∃ G : ℝ → ℝ → ℝ,IsInvFracKernel G) ∧ MatchedCaseClaim c := by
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
theorem official_refutation_of_matched_refutation
    (h : ∀ c : ℝ,0<c → (∃ G : ℝ → ℝ → ℝ,IsInvFracKernel G) →
      ¬MatchedCaseClaim c) : ¬HCMEConjecture := by
  intro hc
  obtain ⟨c,hpos,hG,hm⟩ := official_conjecture_matched_case hc
  exact h c hpos hG hm

end PC631.Official
