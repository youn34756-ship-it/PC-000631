import PC631.MatchedPhase
import PC631.MatchedFrequency

/-!
# A quantitative lower bound without counting oscillatory arcs

If a cosine is close to -1, its double and quadruple angles have
positive cosine. Among three phase scales 1,2,4, two independent
reflection phases cannot both obstruct every scale. This replaces
the bad-arc counting step of the manuscript at K=lambda=gamma=1.
-/

namespace PC631
noncomputable section

def goodReflectionPhase (x : ℝ) : Prop := (-31/32 : ℝ) ≤ Real.cos x

theorem badReflectionPhase_doubles (x : ℝ) (hx : ¬ goodReflectionPhase x) :
    goodReflectionPhase (2*x) ∧ goodReflectionPhase (4*x) := by
  have hbad : Real.cos x < (-31/32 : ℝ) := not_le.mp hx
  have hsq : (31/32 : ℝ)^2 ≤ Real.cos x^2 := by
    nlinarith [mul_nonneg (show 0 ≤ -Real.cos x-31/32 by linarith)
      (show 0 ≤ -Real.cos x+31/32 by linarith)]
  have htwo : (7/8 : ℝ) ≤ Real.cos (2*x) := by
    rw [Real.cos_two_mul]
    linarith
  constructor
  · unfold goodReflectionPhase
    linarith
  · unfold goodReflectionPhase
    rw [show 4*x = 2*(2*x) by ring, Real.cos_two_mul]
    have hsq' : (7/8 : ℝ)^2 ≤ Real.cos (2*x)^2 := by
      nlinarith [mul_nonneg (show 0 ≤ Real.cos (2*x)-7/8 by linarith)
        (show 0 ≤ Real.cos (2*x)+7/8 by linarith)]
    linarith

/-- Each of two phases can spoil at most one of the three scales. -/
theorem goodReflectionPhase_pair (x y : ℝ) :
    (goodReflectionPhase x ∧ goodReflectionPhase y) ∨
    (goodReflectionPhase (2*x) ∧ goodReflectionPhase (2*y)) ∨
    (goodReflectionPhase (4*x) ∧ goodReflectionPhase (4*y)) := by
  classical
  have hx := badReflectionPhase_doubles x
  have hy := badReflectionPhase_doubles y
  have hx2 : ¬goodReflectionPhase (2*x) → goodReflectionPhase (4*x) := by
    intro h
    simpa only [show 2*(2*x)=4*x by ring] using (badReflectionPhase_doubles (2*x) h).1
  have hy2 : ¬goodReflectionPhase (2*y) → goodReflectionPhase (4*y) := by
    intro h
    simpa only [show 2*(2*y)=4*y by ring] using (badReflectionPhase_doubles (2*y) h).1
  tauto

theorem matchedR_pow_phase (w : ℝ) (m : ℕ) :
    matchedR w^m = Complex.exp (-(m:ℂ)*matchedK w) := by
  rw [← matchedR_exp, ← Complex.exp_nat_mul]
  congr 1
  ring

theorem matchedImageFactor_norm_sq_lower (w : ℝ) (m : ℕ)
    (h : goodReflectionPhase ((m:ℝ)*Real.arctan w)) :
    (1/32 : ℝ) ≤ ‖1+matchedR w^m‖^2 := by
  let q := matchedR w^m
  let ρ := Real.exp (-(m:ℝ)*(matchedK w).re)
  have hphase : (-(m:ℂ)*matchedK w).im = -(m:ℝ)*Real.arctan w := by
    simp [Complex.mul_im, matchedK_im]
  have hreal : (-(m:ℂ)*matchedK w).re = -(m:ℝ)*(matchedK w).re := by
    simp [Complex.mul_re]
  have hr : q.re = ρ*Real.cos ((m:ℝ)*Real.arctan w) := by
    dsimp [q,ρ]
    rw [matchedR_pow_phase, Complex.exp_re, hreal, hphase]
    simp only [neg_mul, Real.cos_neg]
  have hn : ‖q‖ = ρ := by
    dsimp [q,ρ]
    rw [matchedR_pow_phase, Complex.norm_exp, hreal]
  have he : ‖1+q‖^2 = 1+‖q‖^2+2*q.re := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re,
      Complex.add_im, Complex.one_re, Complex.one_im, zero_add]
    ring
  change (1/32 : ℝ) ≤ ‖1+q‖^2
  rw [he, hn, hr]
  have hp : 0 ≤ ρ := (Real.exp_pos _).le
  unfold goodReflectionPhase at h
  nlinarith [sq_nonneg (ρ-31/32),
    mul_nonneg hp (show 0 ≤ Real.cos ((m:ℝ)*Real.arctan w)+31/32 by linarith)]

theorem matchedBondPrefactor_lower (w : ℝ) (hw : |w| ≤ 1) :
    w^4/40 ≤ ‖matchedBondPrefactor w‖^2 := by
  have hw2 : w^2 ≤ 1 := by
    have h : |w|^2 ≤ (1:ℝ)^2 := by gcongr
    simpa using h
  rw [matchedBondPrefactor_norm_sq]
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  have h := mul_le_mul (show 1+w^2 ≤ 2 by linarith)
    (show 4+w^2 ≤ 5 by linarith) (by positivity : 0 ≤ 4+w^2) (by norm_num : (0:ℝ) ≤ 2)
  linarith

theorem matchedDenominator_sq_upper (w : ℝ) (ell : ℕ) :
    ‖1-matchedR w^(2*ell)‖^2 ≤ 4 := by
  have h : ‖1-matchedR w^(2*ell)‖ ≤ 2 := by
    calc
      _ ≤ ‖(1:ℂ)‖+‖matchedR w^(2*ell)‖ := norm_sub_le _ _
      _ ≤ 2 := by
        rw [norm_one, norm_pow]
        have h := pow_le_pow_left₀ (norm_nonneg (matchedR w))
          (matchedR_norm_le_one w) (2*ell)
        rw [one_pow] at h
        linarith
  have h' := pow_le_pow_left₀ (norm_nonneg _) h 2
  norm_num at h' ⊢
  exact h'

/-- Pointwise lower estimate when both reflected phases are good.
The only size restriction on the frequency is d*w^2 ≤ 1. -/
theorem matchedBondTransfer_good_lower (w : ℝ) (ell d m n : ℕ)
    (hw : w ≠ 0) (hell : 0 < ell) (hsmall : |w| ≤ 1)
    (hd : (d:ℝ)*w^2 ≤ 1)
    (hm : goodReflectionPhase ((m:ℝ)*Real.arctan w))
    (hn : goodReflectionPhase ((n:ℝ)*Real.arctan w)) :
    w^4*Real.exp (-1)/163840 ≤ ‖matchedBondTransfer w ell d m n‖^2 := by
  have hprop : Real.exp (-1) ≤ ‖matchedR w^d‖^2 :=
    (Real.exp_le_exp.mpr (by linarith : (-1:ℝ) ≤ -(d:ℝ)*w^2)).trans
      (matchedR_gaussian_bounds w d hsmall).1
  have hden : 0 < ‖1-matchedR w^(2*ell)‖^2 := by
    exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (matchedDenominator_ne_zero w ell hw hell))
  calc
    _ = (w^4/40*Real.exp (-1)*(1/32)*(1/32))/4 := by ring
    _ ≤ (‖matchedBondPrefactor w‖^2*‖matchedR w^d‖^2*
      ‖1+matchedR w^m‖^2*‖1+matchedR w^n‖^2)/‖1-matchedR w^(2*ell)‖^2 := by
      gcongr <;> first
        | exact matchedBondPrefactor_lower w hsmall
        | exact hprop
        | exact matchedImageFactor_norm_sq_lower w m hm
        | exact matchedImageFactor_norm_sq_lower w n hn
        | exact matchedDenominator_sq_upper w ell
    _ = _ := by simp only [matchedBondTransfer, norm_div, norm_mul, div_pow, mul_pow]

end
end PC631
