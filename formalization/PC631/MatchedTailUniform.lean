import PC631.MatchedPaths
import PC631.ScaledConductanceIntegral

/-!
# Uniform integrated reflected-image tail

The exact geometric remainder and the exact matched root give a
global rational tail bound, including arbitrarily high frequencies.
The resulting integrated error is O(K^(-1/2)), uniformly in the
chain length when the direct length is bounded below by delta*N.
-/

open MeasureTheory

namespace PC631
noncomputable section

def scaledTruncatedDensity (N ell d m n K : ℕ) (s : ℝ) : ℝ :=
  let w := s/Real.sqrt (N:ℝ)
  (N:ℝ)^2*‖matchedBondPrefactor w*matchedPathSum (matchedR w) ell d m n K‖^2

theorem matchedPathTruncation_all (w : ℝ) (ell d m n K : ℕ) (hell : 0 < ell) :
    matchedBondPrefactor w*matchedPathSum (matchedR w) ell d m n K =
      (1-matchedR w^(2*ell*K))*matchedBondTransfer w ell d m n := by
  by_cases hw : w = 0
  · subst w
    simp [matchedBondPrefactor, matchedZ, matchedBondTransfer]
  · have h := matchedBondTransfer_path_truncation w ell d m n K hw hell
    rw [sub_mul, one_mul]
    linear_combination -h

theorem scaledTruncatedDensity_factor (N ell d m n K : ℕ) (s : ℝ)
    (hell : 0 < ell) :
    scaledTruncatedDensity N ell d m n K s =
      ‖1-matchedR (s/Real.sqrt (N:ℝ))^(2*ell*K)‖^2 *
        scaledMatchedDensity N ell d m n s := by
  unfold scaledTruncatedDensity scaledMatchedDensity
  dsimp only
  rw [matchedPathTruncation_all _ _ _ _ _ _ hell, norm_mul, mul_pow]
  ring

theorem norm_one_sub_sq_error (q : ℂ) (hq : ‖q‖ ≤ 1) :
    |1-‖1-q‖^2| ≤ 3*‖q‖ := by
  have h1 : ‖1-q‖ ≤ 1+‖q‖ := by
    simpa using norm_sub_le (1:ℂ) q
  have h2 : 1-‖q‖ ≤ ‖1-q‖ := by
    simpa using norm_sub_norm_le (1:ℂ) q
  have h3 : |1-‖1-q‖| ≤ ‖q‖ := by
    apply abs_le.mpr
    constructor <;> linarith
  have h4 : 0 ≤ 1+‖1-q‖ := by positivity
  have h5 : 1+‖1-q‖ ≤ 3 := by linarith
  rw [show (1:ℝ)-‖1-q‖^2 = (1-‖1-q‖)*(1+‖1-q‖) by ring,
    abs_mul, abs_of_nonneg h4]
  rw [mul_comm (3:ℝ) ‖q‖]
  exact mul_le_mul h3 h5 h4 (norm_nonneg _)

theorem matchedScaledImageTail_upper (N ell K : ℕ) (s δ : ℝ)
    (hN : 0 < N) (hδ : 0 < δ) (hE : δ*(N:ℝ) ≤ (ell:ℝ)) :
    ‖matchedR (s/Real.sqrt (N:ℝ))^(2*ell*K)‖ ≤
      (1+δ*(K:ℝ)*s^2)⁻¹ := by
  let w := s/Real.sqrt (N:ℝ)
  have hN0 : 0 < (N:ℝ) := by exact_mod_cast hN
  have he : 2*ell*K=2*(ell*K) := by ring
  rw [he, matchedR_even_pow_norm]
  have hw : w^2=s^2/(N:ℝ) := scaledFrequency_sq N s
  have hlin : δ*(K:ℝ)*s^2 ≤ ((ell*K:ℕ):ℝ)*w^2 := by
    rw [hw, Nat.cast_mul]
    have h := mul_le_mul_of_nonneg_right hE (show 0 ≤ (K:ℝ)*(s^2/(N:ℝ)) by positivity)
    have hEq : δ*(N:ℝ)*((K:ℝ)*(s^2/(N:ℝ)))=δ*(K:ℝ)*s^2 := by
      field_simp
    rw [hEq] at h
    linarith only [h]
  have hB : 1+((ell*K:ℕ):ℝ)*w^2 ≤ (1+w^2)^(ell*K) :=
    one_add_mul_le_pow (by nlinarith : (-2:ℝ) ≤ w^2) (ell*K)
  change 1/(1+w^2)^(ell*K) ≤ (1+δ*(K:ℝ)*s^2)⁻¹
  rw [← one_div]
  apply one_div_le_one_div_of_le (by positivity)
  exact (by linarith : 1+δ*(K:ℝ)*s^2 ≤ 1+((ell*K:ℕ):ℝ)*w^2).trans hB

theorem scaledTruncatedDensity_error (N ell d m n K : ℕ) (s δ : ℝ)
    (hN : 0 < N) (hδ : 0 < δ) (hd : 0 < d) (hde : d ≤ ell)
    (hlo : δ*(N:ℝ) ≤ (d:ℝ)) :
    |scaledMatchedDensity N ell d m n s - scaledTruncatedDensity N ell d m n K s| ≤
      (108/δ^2)*(1+δ*(K:ℝ)*s^2)⁻¹ := by
  let w := s/Real.sqrt (N:ℝ)
  let q := matchedR w^(2*ell*K)
  let D := scaledMatchedDensity N ell d m n s
  have hD : 0 ≤ D := by unfold D scaledMatchedDensity; positivity
  have hq : ‖q‖ ≤ 1 := by
    unfold q
    rw [norm_pow]
    simpa using pow_le_pow_left₀ (norm_nonneg (matchedR w)) (matchedR_norm_le_one w) (2*ell*K)
  have hE : δ*(N:ℝ) ≤ (ell:ℝ) := hlo.trans (by exact_mod_cast hde)
  have ht : ‖q‖ ≤ (1+δ*(K:ℝ)*s^2)⁻¹ :=
    matchedScaledImageTail_upper N ell K s δ hN hδ hE
  have hU : D ≤ 36/δ^2 := by
    have h := matchedScaledTransfer_rational_upper N ell d m n s δ hN hδ hd hde hlo
    change D ≤ _ at h
    calc
      D ≤ (36/δ^2)*(1+δ*s^2/3)⁻¹ := h
      _ ≤ 36/δ^2*1 := by
        gcongr
        exact (inv_le_one₀ (by positivity)).2 (by nlinarith [mul_nonneg hδ.le (sq_nonneg s)])
      _ = _ := mul_one _
  rw [scaledTruncatedDensity_factor N ell d m n K s (hd.trans_le hde)]
  change |D-‖1-q‖^2*D| ≤ _
  rw [show D-‖1-q‖^2*D = (1-‖1-q‖^2)*D by ring, abs_mul, abs_of_nonneg hD]
  calc
    _ ≤ (3*‖q‖)*D := mul_le_mul_of_nonneg_right (norm_one_sub_sq_error q hq) hD
    _ ≤ (3*(1+δ*(K:ℝ)*s^2)⁻¹)*(36/δ^2) := by gcongr
    _ = _ := by ring

theorem scaledTruncatedDensity_integrable (N ell d m n K : ℕ)
    (hN : 0 < N) (hd : 0 < d) (hde : d ≤ ell) :
    Integrable (scaledTruncatedDensity N ell d m n K) := by
  have hm : Measurable (scaledTruncatedDensity N ell d m n K) := by
    unfold scaledTruncatedDensity matchedPathSum matchedBondPrefactor matchedR matchedA matchedZ
    fun_prop
  apply ((scaledMatchedDensity_integrable N ell d m n hN hd hde).const_mul 4).mono' hm.aestronglyMeasurable
  filter_upwards [] with s
  rw [scaledTruncatedDensity_factor N ell d m n K s (hd.trans_le hde)]
  let w := s/Real.sqrt (N:ℝ)
  let q := matchedR w^(2*ell*K)
  have hq : ‖q‖ ≤ 1 := by
    unfold q
    rw [norm_pow]
    simpa using pow_le_pow_left₀ (norm_nonneg (matchedR w)) (matchedR_norm_le_one w) (2*ell*K)
  have h1 : ‖1-q‖ ≤ 2 := by
    calc
      _ ≤ ‖(1:ℂ)‖+‖q‖ := norm_sub_le _ _
      _ ≤ 2 := by rw [norm_one]; linarith
  have hD : 0 ≤ scaledMatchedDensity N ell d m n s := by unfold scaledMatchedDensity; positivity
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  change ‖1-q‖^2*scaledMatchedDensity N ell d m n s ≤
    4*scaledMatchedDensity N ell d m n s
  have hs : ‖1-q‖^2 ≤ (2:ℝ)^2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  norm_num at hs
  exact mul_le_mul_of_nonneg_right hs hD

/-- Uniform integral truncation bound: no limit interchange is assumed. -/
theorem scaledTruncatedDensity_integral_error (N ell d m n K : ℕ) (δ : ℝ)
    (hN : 0 < N) (hδ : 0 < δ) (hd : 0 < d) (hde : d ≤ ell)
    (hlo : δ*(N:ℝ) ≤ (d:ℝ)) (hK : 0 < K) :
    |(∫ s : ℝ, scaledMatchedDensity N ell d m n s) -
      (∫ s : ℝ, scaledTruncatedDensity N ell d m n K s)| ≤
      (108/δ^2)*Real.pi/Real.sqrt (δ*(K:ℝ)) := by
  let F := scaledMatchedDensity N ell d m n
  let G := scaledTruncatedDensity N ell d m n K
  have hF : Integrable F := scaledMatchedDensity_integrable N ell d m n hN hd hde
  have hG : Integrable G := scaledTruncatedDensity_integrable N ell d m n K hN hd hde
  let a := Real.sqrt (δ*(K:ℝ))
  have ha : 0 < a := by
    have h : 0 < (K:ℝ) := by exact_mod_cast hK
    dsimp [a]
    positivity
  have ha2 : a^2=δ*(K:ℝ) := Real.sq_sqrt (by positivity)
  change |(∫ s : ℝ, F s)-(∫ s : ℝ, G s)| ≤ _
  rw [← integral_sub hF hG]
  calc
    _ ≤ ∫ s : ℝ, |F s-G s| := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun s => F s-G s)
    _ ≤ ∫ s : ℝ, (108/δ^2)*(1+(a*s)^2)⁻¹ := by
      apply integral_mono ((hF.sub hG).abs)
        ((integrable_inv_one_add_mul_sq ha.ne').const_mul _)
      intro s
      change |F s-G s| ≤ (108/δ^2)*(1+(a*s)^2)⁻¹
      rw [mul_pow, ha2]
      exact scaledTruncatedDensity_error N ell d m n K s δ hN hδ hd hde hlo
    _ = _ := by
      rw [integral_const_mul, integral_univ_inv_one_add_mul_sq, abs_of_pos ha]
      change (108/δ^2)*(Real.pi/a) = (108/δ^2)*Real.pi/a
      ring

end
end PC631
