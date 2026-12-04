import PC631.DirichletResolvent

/-!
# Exact matched-friction root at K = lambda = gamma = 1

The counterexample in PROOF.md Section 1 already fixes these admissible
parameters. The discriminant is the perfect square (z+2)^2, so the
contractive characteristic root is exactly 1/(1+z) on the imaginary
axis. No complex square-root branch or Taylor expansion is necessary
for the real attenuation estimates below.

These are pointwise transfer estimates, not yet the integrated
conductance bound (8) or its continuum limit (9).
-/

namespace PC631
noncomputable section

def matchedZ (w : ℝ) : ℂ := (w : ℂ) * Complex.I

def matchedA (w : ℝ) : ℂ := 1 + matchedZ w

def matchedR (w : ℝ) : ℂ := (matchedA w)⁻¹

def matchedK (w : ℝ) : ℂ := Complex.log (matchedA w)

theorem matchedA_ne_zero (w : ℝ) : matchedA w ≠ 0 := by
  intro h
  have he := congrArg Complex.re h
  simp [matchedA, matchedZ, Complex.mul_re] at he

theorem matchedR_ne_zero (w : ℝ) : matchedR w ≠ 0 :=
  inv_ne_zero (matchedA_ne_zero w)

theorem matchedZ_ne_zero (w : ℝ) (hw : w ≠ 0) : matchedZ w ≠ 0 := by
  unfold matchedZ
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hw) Complex.I_ne_zero

theorem matchedDiscriminant (w : ℝ) :
    (matchedZ w)^2 + 4*matchedA w = (matchedZ w+2)^2 := by
  unfold matchedA
  ring

theorem matchedCharacteristic (w : ℝ) :
    (matchedZ w)^2 + 2*matchedA w =
      matchedA w*(matchedR w+(matchedR w)⁻¹) := by
  have ha := matchedA_ne_zero w
  rw [matchedR, inv_inv, mul_add, mul_inv_cancel₀ ha]
  unfold matchedA
  ring

theorem matchedCharacteristicDifference (w : ℝ) :
    matchedA w*((matchedR w)⁻¹-matchedR w) =
      matchedZ w*(matchedZ w+2) := by
  rw [matchedR, inv_inv, mul_sub, mul_inv_cancel₀ (matchedA_ne_zero w)]
  unfold matchedA
  ring

theorem matchedReflectionPrefactor (w : ℝ) :
    (1-matchedR w)^2 / matchedR w = (matchedZ w)^2 / matchedA w := by
  have ha := matchedA_ne_zero w
  unfold matchedR
  field_simp
  unfold matchedA
  ring

theorem matchedA_normSq (w : ℝ) :
    Complex.normSq (matchedA w) = 1+w^2 := by
  simpa only [matchedA, matchedZ, Complex.ofReal_one, one_pow] using
    Complex.normSq_add_mul_I 1 w

theorem matchedA_norm (w : ℝ) : ‖matchedA w‖ = Real.sqrt (1+w^2) := by
  rw [Complex.norm_def, matchedA_normSq]

theorem matchedR_norm_sq (w : ℝ) : ‖matchedR w‖^2 = 1/(1+w^2) := by
  rw [Complex.sq_norm, matchedR, Complex.normSq_inv, matchedA_normSq, one_div]

theorem matchedR_norm_le_one (w : ℝ) : ‖matchedR w‖ ≤ 1 := by
  have hh := matchedR_norm_sq w
  have hle : 1/(1+w^2) ≤ 1 := (div_le_iff₀ (by positivity)).2 (by nlinarith)
  nlinarith [norm_nonneg (matchedR w)]

theorem matchedR_norm_lt_one (w : ℝ) (hw : w ≠ 0) : ‖matchedR w‖ < 1 := by
  have hh := matchedR_norm_sq w
  have hlt : 1/(1+w^2) < 1 := (div_lt_iff₀ (by positivity)).2
    (by nlinarith [sq_pos_of_ne_zero hw])
  nlinarith [norm_nonneg (matchedR w)]

theorem matchedR_exp (w : ℝ) : Complex.exp (-matchedK w) = matchedR w := by
  rw [Complex.exp_neg, matchedK, Complex.exp_log (matchedA_ne_zero w), matchedR]

/-- The real attenuation is elementary, exactly, at the selected parameters. -/
theorem matchedK_re (w : ℝ) : (matchedK w).re = Real.log (1+w^2)/2 := by
  rw [matchedK, Complex.log_re, matchedA_norm, Real.log_sqrt (by positivity)]

theorem matchedLog_bounds (w : ℝ) :
    w^2/(1+w^2) ≤ Real.log (1+w^2) ∧ Real.log (1+w^2) ≤ w^2 := by
  have hp : 0 < 1+w^2 := by positivity
  have hl := Real.one_sub_inv_le_log_of_pos hp
  have hu := Real.log_le_sub_one_of_pos hp
  have he : 1-(1+w^2)⁻¹ = w^2/(1+w^2) := by field_simp <;> ring
  rw [he] at hl
  exact ⟨hl, by linarith⟩

theorem matchedK_re_bounds (w : ℝ) (hw : |w| ≤ 1) :
    w^2/4 ≤ (matchedK w).re ∧ (matchedK w).re ≤ w^2/2 := by
  have hh := matchedLog_bounds w
  have hs : w^2 ≤ 1 := by
    have hb : |w|^2 ≤ (1 : ℝ)^2 := by gcongr
    simpa using hb
  have hl : w^2/2 ≤ w^2/(1+w^2) := by
    apply (le_div_iff₀ (by positivity)).2
    have h := mul_le_mul_of_nonneg_left (show 1+w^2 ≤ 2 by linarith)
      (show 0 ≤ w^2/2 by positivity)
    linarith
  rw [matchedK_re]
  constructor <;> linarith [hh.1, hh.2]

/-- Stronger than the O(w^3) real-part expansion needed in the paper:
the error after the quadratic term is at most w^4/2. -/
theorem matchedK_re_quadratic_error (w : ℝ) :
    0 ≤ w^2/2-(matchedK w).re ∧
      w^2/2-(matchedK w).re ≤ w^4/2 := by
  have hh := matchedLog_bounds w
  have he : w^2-w^2/(1+w^2) = w^4/(1+w^2) := by
    field_simp <;> ring
  have hu : w^4/(1+w^2) ≤ w^4 := by
    apply (div_le_iff₀ (by positivity)).2
    nlinarith [mul_nonneg (sq_nonneg w) (show 0 ≤ w^4 by positivity)]
  rw [matchedK_re]
  constructor <;> linarith [hh.1, hh.2]

theorem matchedR_pow_sq (w : ℝ) (d : ℕ) :
    ‖matchedR w ^ d‖^2 = 1/(1+w^2)^d := by
  rw [norm_pow, ← pow_mul, mul_comm d 2, pow_mul, matchedR_norm_sq,
    div_pow, one_pow]

theorem matchedR_even_pow_norm (w : ℝ) (ell : ℕ) :
    ‖matchedR w ^ (2*ell)‖ = 1/(1+w^2)^ell := by
  rw [norm_pow, pow_mul, matchedR_norm_sq, div_pow, one_pow]

theorem matchedR_pow_sq_exp (w : ℝ) (d : ℕ) :
    ‖matchedR w ^ d‖^2 = Real.exp (- (d : ℝ)*Real.log (1+w^2)) := by
  rw [matchedR_pow_sq, neg_mul, Real.exp_neg, Real.exp_nat_mul,
    Real.exp_log (by positivity), one_div]

/-- Both Gaussian bounds on the direct propagation factor. -/
theorem matchedR_gaussian_bounds (w : ℝ) (d : ℕ) (hw : |w| ≤ 1) :
    Real.exp (-(d : ℝ)*w^2) ≤ ‖matchedR w ^ d‖^2 ∧
      ‖matchedR w ^ d‖^2 ≤ Real.exp (-(d : ℝ)*w^2/2) := by
  have h := matchedK_re_bounds w hw
  rw [matchedK_re] at h
  rw [matchedR_pow_sq_exp]
  constructor
  · apply Real.exp_le_exp.mpr
    have hh := mul_le_mul_of_nonneg_left
      (show Real.log (1+w^2) ≤ w^2 by linarith [h.2])
      (Nat.cast_nonneg d)
    linarith
  · apply Real.exp_le_exp.mpr
    have hh := mul_le_mul_of_nonneg_left
      (show w^2/2 ≤ Real.log (1+w^2) by linarith [h.1])
      (Nat.cast_nonneg d)
    linarith

/-- Control of the entire repeated-image denominator uniformly in
chain length by Bernoulli's inequality. -/
theorem matchedDenominator_lower (w : ℝ) (ell : ℕ) :
    (ell : ℝ)*w^2/(1+(ell : ℝ)*w^2) ≤
      ‖1-matchedR w ^ (2*ell)‖ := by
  have h := norm_sub_norm_le (1 : ℂ) (matchedR w ^ (2*ell))
  rw [norm_one, matchedR_even_pow_norm] at h
  have hp : 0 < 1+(ell : ℝ)*w^2 := by positivity
  have hb : 1+(ell : ℝ)*w^2 ≤ (1+w^2)^ell :=
    one_add_mul_le_pow (by nlinarith : (-2 : ℝ) ≤ w^2) ell
  have hi := one_div_le_one_div_of_le hp hb
  have he : (ell : ℝ)*w^2/(1+(ell : ℝ)*w^2) =
      1-1/(1+(ell : ℝ)*w^2) := by field_simp <;> ring
  rw [he]
  linarith

theorem matchedDenominator_ne_zero (w : ℝ) (ell : ℕ)
    (hw : w ≠ 0) (hell : 0 < ell) : 1-matchedR w ^ (2*ell) ≠ 0 := by
  have hp : 0 < (ell : ℝ)*w^2/(1+(ell : ℝ)*w^2) := by
    have he : 0 < (ell : ℝ) := by exact_mod_cast hell
    positivity [sq_pos_of_ne_zero hw]
  exact norm_pos_iff.mp (hp.trans_le (matchedDenominator_lower w ell))

theorem matchedImageFactor_norm (w : ℝ) (m : ℕ) :
    ‖1+matchedR w ^ m‖ ≤ 2 := by
  calc
    _ ≤ ‖(1 : ℂ)‖+‖matchedR w ^ m‖ := norm_add_le _ _
    _ ≤ 2 := by
      rw [norm_one, norm_pow]
      have hh := pow_le_pow_left₀ (norm_nonneg (matchedR w))
        (matchedR_norm_le_one w) m
      rw [one_pow] at hh
      linarith

def matchedBondPrefactor (w : ℝ) : ℂ :=
  -(matchedZ w)^2/(2*matchedA w*(2+matchedZ w))

theorem matchedBondPrefactor_norm_sq (w : ℝ) :
    ‖matchedBondPrefactor w‖^2 = w^4/(4*(1+w^2)*(4+w^2)) := by
  have hz : Complex.normSq (matchedZ w) = w^2 := by
    simp [matchedZ, Complex.normSq_mul, Complex.normSq_ofReal, pow_two]
  have h2 : Complex.normSq (2+matchedZ w) = 4+w^2 := by
    have h := Complex.normSq_add_mul_I 2 w
    norm_num [matchedZ] at h ⊢
    exact h
  rw [Complex.sq_norm, matchedBondPrefactor, Complex.normSq_div,
    Complex.normSq_neg, map_pow, hz, Complex.normSq_mul, Complex.normSq_mul,
    matchedA_normSq, h2]
  norm_num [Complex.normSq_ofNat]
  <;> ring

theorem matchedBondPrefactor_small_bound (w : ℝ) :
    ‖matchedBondPrefactor w‖^2 ≤ w^4/16 := by
  rw [matchedBondPrefactor_norm_sq]
  apply div_le_div_of_nonneg_left (by positivity) (by norm_num)
  nlinarith [sq_nonneg (w^2)]

theorem matchedBondPrefactor_global_bound (w : ℝ) :
    ‖matchedBondPrefactor w‖^2 ≤ 1/4 := by
  rw [matchedBondPrefactor_norm_sq]
  apply (div_le_iff₀ (by positivity)).2
  nlinarith

/-- Exact expression for the off-diagonal internal bond transfer
after the image factorization. d,m,n are the integer path lengths.
The identification with the mixed differences of the actual scalar
resolvent is proved in the next stage, not built into this definition. -/
def matchedBondTransfer (w : ℝ) (ell d m n : ℕ) : ℂ :=
  matchedBondPrefactor w * matchedR w^d *
    (1+matchedR w^m)*(1+matchedR w^n)/(1-matchedR w^(2*ell))

/-- Pointwise integrable small-frequency envelope from the exact root,
including the finite-size image denominator. -/
theorem matchedBondTransfer_envelope (w : ℝ) (ell d m n : ℕ)
    (hw : w ≠ 0) (hell : 0 < ell) :
    ‖matchedBondTransfer w ell d m n‖^2 ≤
      (w^2+1/(ell : ℝ))^2 * ‖matchedR w^d‖^2 := by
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
        w^4*‖matchedR w^d‖^2 := by
    simp only [norm_mul, mul_pow]
    calc
      _ ≤ (w^4/16)*‖matchedR w^d‖^2*4*4 := by
        gcongr
        exact matchedBondPrefactor_small_bound w
      _ = _ := by ring
  unfold matchedBondTransfer
  rw [norm_div, div_pow]
  calc
    _ ≤ (w^4*‖matchedR w^d‖^2)/a^2 := by gcongr
    _ = _ := by
      dsimp [a]
      field_simp <;> ring

theorem matchedBondTransfer_gaussian_upper (w : ℝ) (ell d m n : ℕ)
    (hw : w ≠ 0) (hell : 0 < ell) (hsmall : |w| ≤ 1) :
    ‖matchedBondTransfer w ell d m n‖^2 ≤
      (w^2+1/(ell : ℝ))^2 * Real.exp (-(d : ℝ)*w^2/2) :=
  (matchedBondTransfer_envelope w ell d m n hw hell).trans
    (mul_le_mul_of_nonneg_left (matchedR_gaussian_bounds w d hsmall).2
      (sq_nonneg _))

end
end PC631
