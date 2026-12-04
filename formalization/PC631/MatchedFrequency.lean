import PC631.MatchedRoot

/-!
# Global rational envelope and integrated transfer bound

At the already selected admissible parameters K=lambda=gamma=1,
the exact prefactor gives two additional powers of (1+w²) in the
denominator. Bernoulli's inequality on three blocks then gives an
integrable Cauchy envelope uniformly in ell and image lengths:

  |H(w)|² ≤ (36/d²) / (1+d*w²/3),   1 ≤ d ≤ ell.

Its integral is 36π/(d² sqrt(d/3)). This controls all frequencies,
including the high-frequency tail, without a Taylor remainder
or a Gaussian integral estimate.

The actual internal bond is connected by MatchedBond.lean. The
physical Gramian frequency identity (Parseval), bath edges, lower
conductance bound, and continuum asymptotic still require proof.
-/

open MeasureTheory

namespace PC631
noncomputable section

theorem matchedBondTransfer_full_envelope (w : ℝ) (ell d m n : ℕ)
    (hw : w ≠ 0) (hell : 0 < ell) :
    ‖matchedBondTransfer w ell d m n‖^2 ≤
      4*(w^2+1/(ell : ℝ))^2/(1+w^2)^(d+2) := by
  have hE : 0 < (ell : ℝ) := by exact_mod_cast hell
  let a : ℝ := (ell : ℝ)*w^2/(1+(ell : ℝ)*w^2)
  have ha : 0 < a := by dsimp [a]; positivity [sq_pos_of_ne_zero hw]
  have hden : a ≤ ‖1-matchedR w^(2*ell)‖ := matchedDenominator_lower w ell
  have hden2 : a^2 ≤ ‖1-matchedR w^(2*ell)‖^2 := by gcongr
  have hm : ‖1+matchedR w^m‖^2 ≤ (4 : ℝ) := by
    have h : ‖1+matchedR w^m‖^2 ≤ (2 : ℝ)^2 := by
      gcongr
      exact matchedImageFactor_norm w m
    norm_num at h
    exact h
  have hn : ‖1+matchedR w^n‖^2 ≤ (4 : ℝ) := by
    have h : ‖1+matchedR w^n‖^2 ≤ (2 : ℝ)^2 := by
      gcongr
      exact matchedImageFactor_norm w n
    norm_num at h
    exact h
  have hnum :
      ‖matchedBondPrefactor w * matchedR w^d *
        (1+matchedR w^m)*(1+matchedR w^n)‖^2 ≤
        (w^4/(4*(1+w^2)*(4+w^2)))*‖matchedR w^d‖^2*4*4 := by
    simp only [norm_mul, mul_pow, matchedBondPrefactor_norm_sq]
    gcongr
  unfold matchedBondTransfer
  rw [norm_div, div_pow]
  calc
    _ ≤ ((w^4/(4*(1+w^2)*(4+w^2)))*‖matchedR w^d‖^2*4*4)/a^2 := by
      gcongr
    _ = 4*(w^2+1/(ell : ℝ))^2 /
        ((1+w^2)^d*(1+w^2)*(4+w^2)) := by
      rw [matchedR_pow_sq]
      dsimp [a]
      field_simp <;> ring
    _ ≤ _ := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      rw [pow_add, pow_two (1+w^2)]
      calc
        _ = ((1+w^2)^d*(1+w^2))*(1+w^2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- Three Bernoulli blocks, with m=ceil(d/3), control the denominator
for every positive distance, including adjacent bonds. -/
theorem three_block_bernoulli (w : ℝ) (d : ℕ) :
    (1+(d : ℝ)*w^2/3)^3 ≤ (1+w^2)^(d+2) := by
  let m : ℕ := (d+2)/3
  have hdm : d ≤ 3*m := by dsimp [m]; omega
  have hmd : 3*m ≤ d+2 := by dsimp [m]; omega
  have hdmR : (d : ℝ) ≤ 3*(m : ℝ) := by exact_mod_cast hdm
  have hlin : 1+(d : ℝ)*w^2/3 ≤ 1+(m : ℝ)*w^2 := by
    have h := mul_le_mul_of_nonneg_right hdmR (sq_nonneg w)
    linarith
  have hb : 1+(m : ℝ)*w^2 ≤ (1+w^2)^m :=
    one_add_mul_le_pow (by nlinarith : (-2 : ℝ) ≤ w^2) m
  calc
    _ ≤ ((1+w^2)^m)^3 := pow_le_pow_left₀ (by positivity) (hlin.trans hb) 3
    _ = (1+w^2)^(m*3) := by rw [pow_mul]
    _ ≤ _ := by
      apply pow_le_pow_right₀ (by nlinarith : 1 ≤ 1+w^2)
      omega

/-- Uniform Cauchy envelope on the full real frequency axis. -/
theorem matchedBondTransfer_rational_upper (w : ℝ) (ell d m n : ℕ)
    (hd : 0 < d) (hde : d ≤ ell) :
    ‖matchedBondTransfer w ell d m n‖^2 ≤
      (36/(d : ℝ)^2)*(1+(d : ℝ)*w^2/3)⁻¹ := by
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  have hell : 0 < ell := hd.trans_le hde
  have heR : 0 < (ell : ℝ) := by exact_mod_cast hell
  have hdeR : (d : ℝ) ≤ (ell : ℝ) := by exact_mod_cast hde
  by_cases hw : w = 0
  · subst w
    simp [matchedBondTransfer, matchedBondPrefactor, matchedZ] <;> positivity
  · let q : ℝ := 1+(d : ℝ)*w^2/3
    have hq : 0 < q := by dsimp [q]; positivity
    have h1 : 1/(ell : ℝ) ≤ 1/(d : ℝ) := one_div_le_one_div_of_le hdR hdeR
    have h2 : w^2+1/(ell : ℝ) ≤ (3/(d : ℝ))*q := by
      have he : (3/(d : ℝ))*q = w^2+3/(d : ℝ) := by
        dsimp [q]
        field_simp <;> ring
      rw [he]
      have h3 : 1/(d : ℝ) ≤ 3/(d : ℝ) :=
        div_le_div_of_nonneg_right (by norm_num) hdR.le
      exact add_le_add (le_refl (w^2)) (h1.trans h3)
    have hs : (w^2+1/(ell : ℝ))^2 ≤ ((3/(d : ℝ))*q)^2 := by
      gcongr
    have hp : q^3 ≤ (1+w^2)^(d+2) := three_block_bernoulli w d
    calc
      _ ≤ 4*(w^2+1/(ell : ℝ))^2/(1+w^2)^(d+2) :=
        matchedBondTransfer_full_envelope w ell d m n hw hell
      _ ≤ 4*((3/(d : ℝ))*q)^2/q^3 := by
        gcongr
      _ = _ := by
        change 4*(3/(d : ℝ)*q)^2/q^3 = (36/(d : ℝ)^2)*q⁻¹
        field_simp <;> ring

def matchedFrequencyIntegral (ell d m n : ℕ) : ℝ :=
  ∫ w : ℝ, ‖matchedBondTransfer w ell d m n‖^2

theorem matchedBondTransfer_measurable (ell d m n : ℕ) :
    Measurable (fun w : ℝ => ‖matchedBondTransfer w ell d m n‖^2) := by
  unfold matchedBondTransfer matchedBondPrefactor matchedR matchedA matchedZ
  fun_prop

/-- Integrability is obtained from an explicit integrable majorant,
not assumed or inferred merely from a totalized Bochner integral. -/
theorem matchedBondTransfer_integrable (ell d m n : ℕ)
    (hd : 0 < d) (hde : d ≤ ell) :
    Integrable (fun w : ℝ => ‖matchedBondTransfer w ell d m n‖^2) := by
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  let s : ℝ := Real.sqrt ((d : ℝ)/3)
  have hs : 0 < s := by dsimp [s]; positivity
  have hs2 : s^2 = (d : ℝ)/3 := Real.sq_sqrt (by positivity)
  have hi := (integrable_inv_one_add_mul_sq (ne_of_gt hs)).const_mul
    (36/(d : ℝ)^2)
  apply hi.mono' (matchedBondTransfer_measurable ell d m n).aestronglyMeasurable
  filter_upwards [] with w
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  rw [mul_pow, hs2, show (d : ℝ)/3*w^2 = (d : ℝ)*w^2/3 by ring]
  exact matchedBondTransfer_rational_upper w ell d m n hd hde

/-- Global integrated d^(-5/2) upper bound for the exact transfer. -/
theorem matchedFrequencyIntegral_upper (ell d m n : ℕ)
    (hd : 0 < d) (hde : d ≤ ell) :
    matchedFrequencyIntegral ell d m n ≤
      (36*Real.pi)/((d : ℝ)^2*Real.sqrt ((d : ℝ)/3)) := by
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  let s : ℝ := Real.sqrt ((d : ℝ)/3)
  have hs : 0 < s := by dsimp [s]; positivity
  have hs2 : s^2 = (d : ℝ)/3 := Real.sq_sqrt (by positivity)
  have hi := (integrable_inv_one_add_mul_sq (ne_of_gt hs)).const_mul
    (36/(d : ℝ)^2)
  unfold matchedFrequencyIntegral
  calc
    _ ≤ ∫ w : ℝ, (36/(d : ℝ)^2)*(1+(s*w)^2)⁻¹ := by
      apply integral_mono (matchedBondTransfer_integrable ell d m n hd hde) hi
      intro w
      change ‖matchedBondTransfer w ell d m n‖^2 ≤
        (36/(d : ℝ)^2)*(1+(s*w)^2)⁻¹
      rw [mul_pow, hs2, show (d : ℝ)/3*w^2 = (d : ℝ)*w^2/3 by ring]
      exact matchedBondTransfer_rational_upper w ell d m n hd hde
    _ = _ := by
      rw [integral_const_mul, integral_univ_inv_one_add_mul_sq, abs_of_pos hs]
      change 36/(d : ℝ)^2*(Real.pi/s) = 36*Real.pi/((d : ℝ)^2*s)
      ring

end
end PC631
