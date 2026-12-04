import PC631.MatchedRoot

/-! Exact phase and quantitative error for the critical matched root.
The cubic error and derivative bounds are the inputs needed for the
lower conductance bound and disappearance of distinct image cross terms.
Neither of those integrated statements is asserted here. -/

namespace PC631

theorem matchedA_re (w : ℝ) : (matchedA w).re = 1 := by
  simp [matchedA, matchedZ, Complex.mul_re]

theorem matchedA_im (w : ℝ) : (matchedA w).im = w := by
  simp [matchedA, matchedZ, Complex.mul_im]

theorem matchedK_im (w : ℝ) : (matchedK w).im = Real.arctan w := by
  have hp : 0 ≤ (matchedA w).re := by rw [matchedA_re]; norm_num
  rw [matchedK, Complex.log_im, Complex.arg_of_re_nonneg hp,
    matchedA_im, matchedA_norm, ← Real.arctan_eq_arcsin]

theorem matchedPhase_deriv (w : ℝ) :
    HasDerivAt (fun t : ℝ => (matchedK t).im) (1/(1+w^2)) w := by
  simp_rw [matchedK_im]
  exact Real.hasDerivAt_arctan w

theorem matchedPhase_deriv_bounds (w : ℝ) (hw : |w| ≤ 1) :
    (1/2 : ℝ) ≤ deriv (fun t : ℝ => (matchedK t).im) w ∧
      deriv (fun t : ℝ => (matchedK t).im) w ≤ 1 := by
  rw [(matchedPhase_deriv w).deriv]
  have hs : w^2 ≤ 1 := by
    have hh : |w|^2 ≤ (1 : ℝ)^2 := by gcongr
    simpa using hh
  constructor
  · apply (le_div_iff₀ (by positivity)).2
    linarith
  · apply (div_le_iff₀ (by positivity)).2
    nlinarith

theorem matchedPhase_cubic_error (w : ℝ) (hw : 0 ≤ w) :
    0 ≤ w-(matchedK w).im ∧ w-(matchedK w).im ≤ w^3/3 := by
  have h1 (x : ℝ) : HasDerivAt (fun t : ℝ => t-Real.arctan t)
      (1-1/(1+x^2)) x :=
    (hasDerivAt_id x).sub (Real.hasDerivAt_arctan x)
  have h2 (x : ℝ) : HasDerivAt (fun t : ℝ => t^3/3-t+Real.arctan t)
      (x^2-1+1/(1+x^2)) x := by
    have h := (((hasDerivAt_pow 3 x).div_const 3).sub
      (hasDerivAt_id x)).add (Real.hasDerivAt_arctan x)
    change HasDerivAt (fun t : ℝ => t^3/3-t+Real.arctan t) _ x at h
    convert h using 1 <;> norm_num <;> ring
  have hm1 : Monotone (fun t : ℝ => t-Real.arctan t) := by
    apply monotone_of_deriv_nonneg (fun x => (h1 x).differentiableAt)
    intro x
    rw [(h1 x).deriv, sub_nonneg]
    apply (div_le_iff₀ (by positivity)).2
    nlinarith
  have hm2 : Monotone (fun t : ℝ => t^3/3-t+Real.arctan t) := by
    apply monotone_of_deriv_nonneg (fun x => (h2 x).differentiableAt)
    intro x
    rw [(h2 x).deriv]
    have he : x^2-1+1/(1+x^2) = x^4/(1+x^2) := by
      field_simp <;> ring
    rw [he]
    positivity
  have hl := hm1 hw
  have hu := hm2 hw
  norm_num at hl hu
  rw [matchedK_im]
  exact ⟨sub_nonneg.mpr hl, by linarith⟩

end PC631
