import Mathlib

/-! The algebraic implication of the weak equation (27).
This is a conditional reduction, NOT a proof of the microscopic conjecture
or its negation. The derivation of the weak equation and the spectral
measure identification are separate analytic obligations. -/

namespace PC631

/-- If the covariance coefficients equal those of c L⁻¹, the weak
equation forces the source coefficients to equal those of κ c I. -/
theorem source_diagonal_coefficients {ι : Type*} [DecidableEq ι]
    (κ c : ℝ) (lam : ι → ℝ) (C nu : ι → ι → ℝ)
    (hlam : ∀ i, 0 < lam i)
    (hweak : ∀ i j, κ * (lam i + lam j) * C i j = 2 * nu i j)
    (hgreen : ∀ i j, C i j = if i = j then c / lam i else 0) :
    ∀ i j, nu i j = if i = j then κ * c else 0 := by
  intro i j
  have h := hweak i j
  rw [hgreen i j] at h
  by_cases hij : i = j
  · subst j
    simp only [if_pos rfl] at h ⊢
    have hne : lam i ≠ 0 := ne_of_gt (hlam i)
    have he : κ * (lam i + lam i) * (c / lam i) = 2 * (κ * c) := by
      field_simp [hne] <;> ring
    linarith
  · simp only [if_neg hij, mul_zero] at h ⊢
    linarith

/-- Exact obstruction once a source is known not to be a scalar identity
in this eigenbasis. The source's nonconstant physical marginal still
has to be connected to this hypothesis. -/
theorem no_inverse_amplitude_of_source_nonscalar {ι : Type*} [DecidableEq ι]
    (κ : ℝ) (lam : ι → ℝ) (C nu : ι → ι → ℝ)
    (hlam : ∀ i, 0 < lam i)
    (hweak : ∀ i j, κ * (lam i + lam j) * C i j = 2 * nu i j)
    (hnonscalar : ∀ a : ℝ, ¬ (∀ i j, nu i j = if i = j then a else 0)) :
    ¬ ∃ c : ℝ, 0 < c ∧
      ∀ i j, C i j = if i = j then c / lam i else 0 := by
  rintro ⟨c, _, hc⟩
  exact hnonscalar (κ * c)
    (source_diagonal_coefficients κ c lam C nu hlam hweak hc)

end PC631
