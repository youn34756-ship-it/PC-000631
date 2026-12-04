import PC631.MatchedFrequency
import PC631.MatchedPhase

/-!
# Diffusive frequency scaling

The global Cauchy envelope remains integrable after the scaling
w=s/sqrt(N) whenever d/N is bounded below. The prefactor and the
errors of the real attenuation and phase are expressed quantitatively
in the scaled variables. These estimates are preparation for the
oscillatory image-path limit, not a proof of that limit.
-/

namespace PC631
noncomputable section

theorem scaledFrequency_sq (N : ℕ) (s : ℝ) :
    (s/Real.sqrt (N:ℝ))^2 = s^2/(N:ℝ) := by
  rw [div_pow, Real.sq_sqrt (by positivity)]

theorem scaledFrequency_fourth (N : ℕ) (s : ℝ) :
    (s/Real.sqrt (N:ℝ))^4 = s^4/(N:ℝ)^2 := by
  rw [show (4:ℕ)=2*2 by norm_num, pow_mul, scaledFrequency_sq, div_pow, ← pow_mul]

/-- Exact scaled prefactor, whose limit is s^4/16. -/
theorem matchedScaledPrefactor (N : ℕ) (s : ℝ) (hN : 0 < N) :
    (N:ℝ)^2*‖matchedBondPrefactor (s/Real.sqrt (N:ℝ))‖^2 =
      s^4/(4*(1+s^2/(N:ℝ))*(4+s^2/(N:ℝ))) := by
  have hN0 : 0 < (N:ℝ) := by exact_mod_cast hN
  rw [matchedBondPrefactor_norm_sq, scaledFrequency_fourth, scaledFrequency_sq]
  have hden : 4*(1+s^2/(N:ℝ))*(4+s^2/(N:ℝ)) ≠ 0 := by positivity
  field_simp <;> ring

/-- Uniform integrable majorant for the rescaled squared transfer. -/
theorem matchedScaledTransfer_rational_upper (N ell d m n : ℕ) (s δ : ℝ)
    (hN : 0 < N) (hδ : 0 < δ) (hd : 0 < d) (hde : d ≤ ell)
    (hdδ : δ*(N:ℝ) ≤ (d:ℝ)) :
    (N:ℝ)^2*‖matchedBondTransfer (s/Real.sqrt (N:ℝ)) ell d m n‖^2 ≤
      (36/δ^2)*(1+δ*s^2/3)⁻¹ := by
  let w := s/Real.sqrt (N:ℝ)
  have hN0 : 0 < (N:ℝ) := by exact_mod_cast hN
  have hd0 : 0 < (d:ℝ) := by exact_mod_cast hd
  have hsq : (δ*(N:ℝ))^2 ≤ (d:ℝ)^2 :=
    pow_le_pow_left₀ (by positivity) hdδ 2
  have hcoef : (N:ℝ)^2*(36/(d:ℝ)^2) ≤ 36/δ^2 := by
    calc
      _ ≤ (N:ℝ)^2*(36/(δ*(N:ℝ))^2) := by
        gcongr
      _ = _ := by field_simp <;> ring
  have hw2 : w^2 = s^2/(N:ℝ) := scaledFrequency_sq N s
  have hlin : δ*s^2 ≤ (d:ℝ)*w^2 := by
    rw [hw2]
    have h := mul_le_mul_of_nonneg_right hdδ (show 0 ≤ s^2/(N:ℝ) by positivity)
    have he : δ*(N:ℝ)*(s^2/(N:ℝ)) = δ*s^2 := by field_simp
    rw [he] at h
    exact h
  have hdec : (1+(d:ℝ)*w^2/3)⁻¹ ≤ (1+δ*s^2/3)⁻¹ := by
    simpa only [one_div] using
      one_div_le_one_div_of_le (show 0 < 1+δ*s^2/3 by positivity)
        (show 1+δ*s^2/3 ≤ 1+(d:ℝ)*w^2/3 by linarith)
  calc
    _ ≤ (N:ℝ)^2*((36/(d:ℝ)^2)*(1+(d:ℝ)*w^2/3)⁻¹) :=
      mul_le_mul_of_nonneg_left (matchedBondTransfer_rational_upper w ell d m n hd hde)
        (sq_nonneg _)
    _ = ((N:ℝ)^2*(36/(d:ℝ)^2))*(1+(d:ℝ)*w^2/3)⁻¹ := by ring
    _ ≤ _ := mul_le_mul hcoef hdec (by positivity) (by positivity)

/-- Quantitative real-part error for a path whose length is O(N). -/
theorem matchedScaledPath_real_error (N L : ℕ) (s C : ℝ)
    (hN : 0 < N) (hC : 0 ≤ C) (hL : (L:ℝ) ≤ C*(N:ℝ)) :
    0 ≤ ((L:ℝ)/(N:ℝ))*s^2/2 -
      (L:ℝ)*(matchedK (s/Real.sqrt (N:ℝ))).re ∧
    ((L:ℝ)/(N:ℝ))*s^2/2 -
      (L:ℝ)*(matchedK (s/Real.sqrt (N:ℝ))).re ≤ C*s^4/(2*(N:ℝ)) := by
  let w := s/Real.sqrt (N:ℝ)
  have hN0 : 0 < (N:ℝ) := by exact_mod_cast hN
  have h := matchedK_re_quadratic_error w
  have he : ((L:ℝ)/(N:ℝ))*s^2/2-(L:ℝ)*(matchedK w).re =
      (L:ℝ)*(w^2/2-(matchedK w).re) := by
    rw [show w^2=s^2/(N:ℝ) from scaledFrequency_sq N s]
    ring
  change 0 ≤ ((L:ℝ)/(N:ℝ))*s^2/2-(L:ℝ)*(matchedK w).re ∧ _
  rw [he]
  constructor
  · exact mul_nonneg (Nat.cast_nonneg L) h.1
  · calc
      _ ≤ (L:ℝ)*(w^4/2) := mul_le_mul_of_nonneg_left h.2 (Nat.cast_nonneg L)
      _ ≤ C*(N:ℝ)*(w^4/2) := mul_le_mul_of_nonneg_right hL (by positivity)
      _ = _ := by
        rw [show w^4=s^4/(N:ℝ)^2 from scaledFrequency_fourth N s]
        field_simp <;> ring

/-- Quantitative phase error after subtracting the linear oscillation. -/
theorem matchedScaledPath_phase_error (N L : ℕ) (s C : ℝ)
    (hN : 0 < N) (hs : 0 ≤ s) (hC : 0 ≤ C)
    (hL : (L:ℝ) ≤ C*(N:ℝ)) :
    let w := s/Real.sqrt (N:ℝ)
    0 ≤ (L:ℝ)*w-(L:ℝ)*(matchedK w).im ∧
      (L:ℝ)*w-(L:ℝ)*(matchedK w).im ≤ C*s^3/(3*Real.sqrt (N:ℝ)) := by
  dsimp only
  let w := s/Real.sqrt (N:ℝ)
  have hN0 : 0 < (N:ℝ) := by exact_mod_cast hN
  have hroot : 0 < Real.sqrt (N:ℝ) := Real.sqrt_pos.2 hN0
  have hw : 0 ≤ w := by dsimp [w]; positivity
  have h := matchedPhase_cubic_error w hw
  have he : (L:ℝ)*w-(L:ℝ)*(matchedK w).im = (L:ℝ)*(w-(matchedK w).im) := by ring
  change 0 ≤ (L:ℝ)*w-(L:ℝ)*(matchedK w).im ∧ _
  rw [he]
  constructor
  · exact mul_nonneg (Nat.cast_nonneg L) h.1
  · calc
      _ ≤ (L:ℝ)*(w^3/3) := mul_le_mul_of_nonneg_left h.2 (Nat.cast_nonneg L)
      _ ≤ C*(N:ℝ)*(w^3/3) := mul_le_mul_of_nonneg_right hL (by positivity)
      _ = _ := by
        have hcube : w^3=s^3/((N:ℝ)*Real.sqrt (N:ℝ)) := by
          dsimp [w]
          have hroot3 : (Real.sqrt (N:ℝ))^3 = (N:ℝ)*Real.sqrt (N:ℝ) := by
            rw [show (3:ℕ)=2+1 by norm_num, pow_succ, Real.sq_sqrt hN0.le]
          rw [div_pow, hroot3]
        rw [hcube]
        field_simp <;> ring

end
end PC631
