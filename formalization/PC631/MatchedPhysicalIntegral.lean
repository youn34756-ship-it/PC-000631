import PC631.MatchedBond
import PC631.MatchedFrequency

/-! Integrated upper bound for the mixed differences of the exact
scalar resolvent. Identification with the physical matrix Gramian
still requires the finite matrix frequency representation. -/

open MeasureTheory

namespace PC631
noncomputable section

theorem matchedPhysicalBond_eq_transfer_all (w : ℝ) (ell i j : ℕ)
    (hij : i < j) (hj : j < ell) :
    matchedPhysicalBond w (ell : ℤ) (i : ℤ) (j : ℤ) =
      matchedBondTransfer w ell (j-i) (2*i+1) (2*(ell-j)-1) := by
  by_cases hw : w = 0
  · subst w
    simp [matchedPhysicalBond, matchedMomentumTransfer, matchedBondTransfer,
      matchedBondPrefactor, matchedZ]
  · exact matchedPhysicalBond_eq_transfer w ell i j hw hij hj

theorem matchedPhysicalBond_integrable (ell i j : ℕ)
    (hij : i < j) (hj : j < ell) :
    Integrable (fun w : ℝ => ‖matchedPhysicalBond w
      (ell : ℤ) (i : ℤ) (j : ℤ)‖^2) := by
  simp_rw [matchedPhysicalBond_eq_transfer_all _ ell i j hij hj]
  exact matchedBondTransfer_integrable ell (j-i) (2*i+1) (2*(ell-j)-1)
    (by omega) (by omega)

theorem matchedPhysicalBond_frequency_upper (ell i j : ℕ)
    (hij : i < j) (hj : j < ell) :
    (∫ w : ℝ, ‖matchedPhysicalBond w (ell : ℤ) (i : ℤ) (j : ℤ)‖^2) ≤
      (36*Real.pi)/(((j-i : ℕ) : ℝ)^2*Real.sqrt (((j-i : ℕ) : ℝ)/3)) := by
  simp_rw [matchedPhysicalBond_eq_transfer_all _ ell i j hij hj]
  exact matchedFrequencyIntegral_upper ell (j-i) (2*i+1) (2*(ell-j)-1)
    (by omega) (by omega)

end
end PC631
