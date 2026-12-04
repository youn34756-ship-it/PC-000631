import PC631.MatchedPathLimit
import PC631.ScaledConductanceIntegral
import PC631.GaussianMoment

/-!
# Integrated single-path limit

An individual image is controlled by the same global Cauchy
majorant as the full transfer (using zero auxiliary image lengths).
Dominated convergence yields the exact diagonal path contribution.
-/

open Filter MeasureTheory
open scoped Topology

namespace PC631
noncomputable section

def scaledPathDiagonal (N L : ℕ) (s : ℝ) : ℝ :=
  (N:ℝ)^2*‖matchedBondPrefactor (s/Real.sqrt (N:ℝ))‖^2 *
    ‖matchedR (s/Real.sqrt (N:ℝ))^L‖^2

theorem scaledPathDiagonal_nonneg (N L : ℕ) (s : ℝ) :
    0 ≤ scaledPathDiagonal N L s := by unfold scaledPathDiagonal; positivity

theorem scaledPathDiagonal_measurable (N L : ℕ) :
    Measurable (scaledPathDiagonal N L) := by
  unfold scaledPathDiagonal matchedBondPrefactor matchedR matchedA matchedZ
  fun_prop

theorem matchedSinglePath_le_transfer (w : ℝ) (L : ℕ) (hL : 0 < L) :
    ‖matchedBondPrefactor w‖^2*‖matchedR w^L‖^2 ≤
      ‖matchedBondTransfer w L L 0 0‖^2 := by
  by_cases hw : w = 0
  · subst w
    simp [matchedBondPrefactor, matchedZ]
  let A := ‖matchedBondPrefactor w‖^2*‖matchedR w^L‖^2
  let D := ‖1-matchedR w^(2*L)‖^2
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hD : 0 < D :=
    sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (matchedDenominator_ne_zero w L hw hL))
  have hD4 : D ≤ 4 := matchedDenominator_sq_upper w L
  have hf : ‖matchedBondTransfer w L L 0 0‖^2 = 16*A/D := by
    unfold matchedBondTransfer
    simp only [norm_div, norm_mul, div_pow, mul_pow, pow_zero]
    change _ = 16*(‖matchedBondPrefactor w‖^2*‖matchedR w^L‖^2)/_
    norm_num
    <;> ring
  rw [hf]
  apply (le_div_iff₀ hD).2
  calc
    A*D ≤ A*4 := mul_le_mul_of_nonneg_left hD4 hA
    _ ≤ 16*A := by linarith

theorem scaledPathDiagonal_upper (N L : ℕ) (s δ : ℝ)
    (hN : 0 < N) (hδ : 0 < δ) (hL : δ*(N:ℝ) ≤ (L:ℝ)) :
    scaledPathDiagonal N L s ≤ (36/δ^2)*(1+δ*s^2/3)⁻¹ := by
  have hN0 : 0 < (N:ℝ) := by exact_mod_cast hN
  have hL0 : 0 < (L:ℝ) := (mul_pos hδ hN0).trans_le hL
  have hLnat : 0 < L := by exact_mod_cast hL0
  unfold scaledPathDiagonal
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left
    (matchedSinglePath_le_transfer (s/Real.sqrt (N:ℝ)) L hLnat)
    (sq_nonneg (N:ℝ))).trans
    (matchedScaledTransfer_rational_upper N L L 0 0 s δ hN hδ hLnat le_rfl hL)

theorem scaledPathDiagonal_tendsto (L : ℕ → ℕ) (b s C : ℝ)
    (hC : 0 ≤ C) (hL : ∀ᶠ N : ℕ in atTop, (L N:ℝ) ≤ C*(N:ℝ))
    (hb : Tendsto (fun N : ℕ => (L N:ℝ)/(N:ℝ)) atTop (𝓝 b)) :
    Tendsto (fun N => scaledPathDiagonal N (L N) s)
      atTop (𝓝 (s^4/16*Real.exp (-b*s^2))) := by
  have hroot := (compensatedPathRoot_tendsto L b s C hC hL hb).norm.pow 2
  have he : ‖((Real.exp (-b*s^2/2):ℝ):ℂ)‖^2 = Real.exp (-b*s^2) := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
      pow_two, ← Real.exp_add]
    congr 1
    ring
  rw [he] at hroot
  have h := (matchedScaledPrefactor_tendsto s).mul hroot
  simpa only [scaledPathDiagonal, compensatedPathRoot_norm] using h

theorem scaledPathDiagonal_integral_tendsto (L : ℕ → ℕ) (b C δ : ℝ)
    (hbpos : 0 < b) (hC : 0 ≤ C) (hδ : 0 < δ)
    (hlo : ∀ᶠ N : ℕ in atTop, δ*(N:ℝ) ≤ (L N:ℝ))
    (hhi : ∀ᶠ N : ℕ in atTop, (L N:ℝ) ≤ C*(N:ℝ))
    (hb : Tendsto (fun N : ℕ => (L N:ℝ)/(N:ℝ)) atTop (𝓝 b)) :
    Tendsto (fun N => (4/Real.pi)*(∫ s : ℝ, scaledPathDiagonal N (L N) s))
      atTop (𝓝 (3/(16*Real.sqrt Real.pi*b^2*Real.sqrt b))) := by
  have h := tendsto_integral_filter_of_dominated_convergence
    (F := fun N : ℕ => scaledPathDiagonal N (L N))
    (f := fun s : ℝ => s^4/16*Real.exp (-b*s^2))
    (fun s : ℝ => (36/δ^2)*(1+δ*s^2/3)⁻¹)
    (Eventually.of_forall (fun N => (scaledPathDiagonal_measurable N (L N)).aestronglyMeasurable))
    (by
      filter_upwards [hlo, eventually_gt_atTop (0:ℕ)] with N hLN hN
      filter_upwards [] with s
      rw [Real.norm_eq_abs, abs_of_nonneg (scaledPathDiagonal_nonneg N (L N) s)]
      exact scaledPathDiagonal_upper N (L N) s δ hN hδ hLN)
    (scaledMatchedDensity_majorant_integrable δ hδ)
    (Eventually.of_forall (fun s => scaledPathDiagonal_tendsto L b s C hC hhi hb))
  have hs := h.const_mul (4/Real.pi)
  rw [matchedImage_continuum_coefficient b hbpos] at hs
  exact hs

end
end PC631
