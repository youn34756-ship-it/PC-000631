import PC631.MatchedScale
import PC631.MatchedLowerPhase
import PC631.OscillatoryIntegral

/-!
# Actual pointwise limits of the scaled image-path amplitudes

Remove the exact linear oscillation from each path before taking its
limit. The remaining amplitude has a real Gaussian limit, including
negative frequencies. No continuum conductance limit is assumed.
-/

open Filter
open scoped Topology

namespace PC631
noncomputable section

theorem matchedScale_nat_tendsto :
    Tendsto (fun N : ℕ => (N:ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop

theorem matchedScale_sqrt_tendsto :
    Tendsto (fun N : ℕ => Real.sqrt (N:ℝ)) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp matchedScale_nat_tendsto

theorem matchedScaledPrefactor_tendsto (s : ℝ) :
    Tendsto (fun N : ℕ =>
      (N:ℝ)^2*‖matchedBondPrefactor (s/Real.sqrt (N:ℝ))‖^2)
      atTop (𝓝 (s^4/16)) := by
  have hq : Tendsto (fun N : ℕ => s^2/(N:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop matchedScale_nat_tendsto
  have h1 := (tendsto_const_nhds (x := (1:ℝ))).add hq
  have h4 := (tendsto_const_nhds (x := (4:ℝ))).add hq
  have hden := ((tendsto_const_nhds (x := (4:ℝ))).mul h1).mul h4
  have h := (tendsto_const_nhds (x := s^4)).div hden
    (by norm_num : (4*(1+0)*(4+0):ℝ) ≠ 0)
  have he : (fun N : ℕ => s^4/(4*(1+s^2/(N:ℝ))*(4+s^2/(N:ℝ)))) =ᶠ[atTop]
      (fun N : ℕ => (N:ℝ)^2*‖matchedBondPrefactor (s/Real.sqrt (N:ℝ))‖^2) := by
    filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
    exact (matchedScaledPrefactor N s hN).symm
  have ht : Tendsto (fun N : ℕ => s^4/(4*(1+s^2/(N:ℝ))*(4+s^2/(N:ℝ))))
      atTop (𝓝 (s^4/16)) := by
    convert h using 1 <;> norm_num
  exact Tendsto.congr' he ht

theorem matchedScaledPath_phase_error_abs (N L : ℕ) (s C : ℝ)
    (hN : 0 < N) (hC : 0 ≤ C) (hL : (L:ℝ) ≤ C*(N:ℝ)) :
    |(L:ℝ)*(s/Real.sqrt (N:ℝ)) -
      (L:ℝ)*(matchedK (s/Real.sqrt (N:ℝ))).im| ≤
      C*|s|^3/(3*Real.sqrt (N:ℝ)) := by
  rcases le_or_gt 0 s with hs | hs
  · have h := matchedScaledPath_phase_error N L s C hN hs hC hL
    rw [abs_of_nonneg h.1, abs_of_nonneg hs]
    exact h.2
  · have h := matchedScaledPath_phase_error N L (-s) C hN (by linarith) hC hL
    dsimp only at h
    rw [neg_div, matchedK_im, Real.arctan_neg] at h
    rw [matchedK_im, abs_of_neg hs]
    have he : (L:ℝ)*(-(s/Real.sqrt (N:ℝ))) -
        (L:ℝ)*(-Real.arctan (s/Real.sqrt (N:ℝ))) =
      -((L:ℝ)*(s/Real.sqrt (N:ℝ))-(L:ℝ)*Real.arctan (s/Real.sqrt (N:ℝ))) := by ring
    rw [he] at h
    rw [abs_of_nonpos (by linarith [h.1])]
    exact h.2

theorem matchedScaledPath_real_tendsto (L : ℕ → ℕ) (b s C : ℝ)
    (hC : 0 ≤ C)
    (hL : ∀ᶠ N in atTop, (L N:ℝ) ≤ C*(N:ℝ))
    (hb : Tendsto (fun N : ℕ => (L N:ℝ)/(N:ℝ)) atTop (𝓝 b)) :
    Tendsto (fun N : ℕ =>
      (L N:ℝ)*(matchedK (s/Real.sqrt (N:ℝ))).re)
      atTop (𝓝 (b*s^2/2)) := by
  let A : ℕ → ℝ := fun N => (L N:ℝ)/(N:ℝ)*s^2/2
  let B : ℕ → ℝ := fun N => (L N:ℝ)*(matchedK (s/Real.sqrt (N:ℝ))).re
  have hA : Tendsto A atTop (𝓝 (b*s^2/2)) :=
    (hb.mul_const (s^2)).div_const 2
  have hbound : ∀ᶠ N in atTop, ‖A N-B N‖ ≤ C*s^4/(2*(N:ℝ)) := by
    filter_upwards [hL, eventually_gt_atTop (0:ℕ)] with N hLN hN
    have h := matchedScaledPath_real_error N (L N) s C hN hC hLN
    change |A N-B N| ≤ _
    rw [abs_of_nonneg h.1]
    exact h.2
  have hden := matchedScale_nat_tendsto.const_mul_atTop (by norm_num : (0:ℝ) < 2)
  have hzero : Tendsto (fun N : ℕ => C*s^4/(2*(N:ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hden
  have hdiff : Tendsto (fun N => A N-B N) atTop (𝓝 0) :=
    squeeze_zero_norm' hbound hzero
  have h := hA.sub hdiff
  convert h using 1
  · funext N
    dsimp [A,B]
    ring
  · ring_nf

theorem matchedScaledPath_phase_tendsto (L : ℕ → ℕ) (s C : ℝ)
    (hC : 0 ≤ C)
    (hL : ∀ᶠ N in atTop, (L N:ℝ) ≤ C*(N:ℝ)) :
    Tendsto (fun N : ℕ => (L N:ℝ)*(s/Real.sqrt (N:ℝ)) -
      (L N:ℝ)*(matchedK (s/Real.sqrt (N:ℝ))).im) atTop (𝓝 0) := by
  apply squeeze_zero_norm'
    (a := fun N : ℕ => C*|s|^3/(3*Real.sqrt (N:ℝ)))
  · filter_upwards [hL, eventually_gt_atTop (0:ℕ)] with N hLN hN
    rw [Real.norm_eq_abs]
    exact matchedScaledPath_phase_error_abs N (L N) s C hN hC hLN
  · exact tendsto_const_nhds.div_atTop
      (matchedScale_sqrt_tendsto.const_mul_atTop (by norm_num : (0:ℝ) < 3))

def compensatedPathRoot (N L : ℕ) (s : ℝ) : ℂ :=
  let w := s/Real.sqrt (N:ℝ)
  Complex.exp ((-((L:ℝ)*(matchedK w).re):ℝ):ℂ) *
    Complex.exp (((L:ℝ)*w-(L:ℝ)*(matchedK w).im:ℝ)*Complex.I)

theorem compensatedPathRoot_factor (N L : ℕ) (s : ℝ) :
    matchedR (s/Real.sqrt (N:ℝ))^L =
      angularPhase s ((L:ℝ)/Real.sqrt (N:ℝ))*compensatedPathRoot N L s := by
  rw [matchedR_pow_phase]
  unfold angularPhase compensatedPathRoot
  dsimp only
  rw [← Complex.exp_add, ← Complex.exp_add]
  congr 1
  apply Complex.ext <;>
    simp [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.neg_re, Complex.neg_im, div_eq_mul_inv] <;> ring

theorem compensatedPathRoot_norm (N L : ℕ) (s : ℝ) :
    ‖compensatedPathRoot N L s‖ =
      ‖matchedR (s/Real.sqrt (N:ℝ))^L‖ := by
  rw [compensatedPathRoot_factor N L s, norm_mul, angularPhase_norm, one_mul]

theorem compensatedPathRoot_tendsto (L : ℕ → ℕ) (b s C : ℝ)
    (hC : 0 ≤ C)
    (hL : ∀ᶠ N in atTop, (L N:ℝ) ≤ C*(N:ℝ))
    (hb : Tendsto (fun N : ℕ => (L N:ℝ)/(N:ℝ)) atTop (𝓝 b)) :
    Tendsto (fun N : ℕ => compensatedPathRoot N (L N) s)
      atTop (𝓝 ((Real.exp (-b*s^2/2):ℝ):ℂ)) := by
  have hreal := (matchedScaledPath_real_tendsto L b s C hC hL hb).neg
  have him := matchedScaledPath_phase_tendsto L s C hC hL
  have hr := Complex.continuous_exp.continuousAt.tendsto.comp
    (tendsto_ofReal_iff.mpr hreal)
  have hi := Complex.continuous_exp.continuousAt.tendsto.comp
    ((tendsto_ofReal_iff.mpr him).mul_const Complex.I)
  have h := hr.mul hi
  rw [Complex.ofReal_exp]
  simpa [compensatedPathRoot, Function.comp_def, neg_mul, neg_div] using h

end
end PC631
