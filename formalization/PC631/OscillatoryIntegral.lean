import PC631.AngularParseval
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma

/-!
# Oscillatory integrals with varying amplitudes

Riemann--Lebesgue in the angular-frequency convention and a uniform
L1 perturbation estimate. Once the rescaled path amplitudes converge
in L1, the cross terms of distinct limiting path lengths vanish.
The physical path amplitude convergence is a separate obligation.
-/

open Filter MeasureTheory FourierTransform
open scoped Topology

namespace PC631
noncomputable section

def angularPhase (s w : ℝ) : ℂ :=
  Complex.exp (-(s:ℂ)*(w:ℂ)*Complex.I)

theorem angularPhase_norm (s w : ℝ) : ‖angularPhase s w‖ = 1 := by
  unfold angularPhase
  rw [Complex.norm_exp]
  simp [Complex.mul_re, Complex.mul_im]

theorem angularPhase_mul_integrable (f : ℝ → ℂ) (hf : Integrable f) (w : ℝ) :
    Integrable (fun s => angularPhase s w*f s) := by
  apply hf.norm.mono'
  · have hc : Continuous (fun s => angularPhase s w) := by
      unfold angularPhase
      fun_prop
    exact hc.aestronglyMeasurable.mul hf.aestronglyMeasurable
  · filter_upwards [] with s
    rw [norm_mul, angularPhase_norm, one_mul]

theorem angularFourier_L1_difference (f g : ℝ → ℂ)
    (hf : Integrable f) (hg : Integrable g) (w : ℝ) :
    ‖angularFourier f w-angularFourier g w‖ ≤ ∫ s : ℝ, ‖f s-g s‖ := by
  rw [angularFourier_integral, angularFourier_integral]
  change ‖(∫ s : ℝ, angularPhase s w*f s) -
    (∫ s : ℝ, angularPhase s w*g s)‖ ≤ _
  rw [← integral_sub (angularPhase_mul_integrable f hf w)
    (angularPhase_mul_integrable g hg w)]
  calc
    _ ≤ ∫ s : ℝ, ‖angularPhase s w*f s-angularPhase s w*g s‖ :=
      norm_integral_le_integral_norm _
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [] with s
      rw [← mul_sub, norm_mul, angularPhase_norm, one_mul]

theorem angularFourier_vanishes_at_infinity (f : ℝ → ℂ) (ω : ℕ → ℝ)
    (hω : Tendsto ω atTop atTop ∨ Tendsto ω atTop atBot) :
    Tendsto (fun N => angularFourier f (ω N)) atTop (𝓝 0) := by
  have hp : 0 < 2*Real.pi := by positivity
  have hdiv : Tendsto (fun N => ω N/(2*Real.pi)) atTop (cocompact ℝ) := by
    rcases hω with h | h
    · exact ((tendsto_div_const_atTop_of_pos hp).2 h).mono_right atTop_le_cocompact
    · exact ((tendsto_div_const_atBot_of_pos hp).2 h).mono_right atBot_le_cocompact
  exact (Real.zero_at_infty_fourier f).comp hdiv

/-- The oscillatory integral of a sequence of amplitudes converging
in L1 to a fixed amplitude vanishes at diverging frequencies. -/
theorem angularFourier_varying_amplitude (F : ℕ → ℝ → ℂ) (f : ℝ → ℂ)
    (hF : ∀ N, Integrable (F N)) (hf : Integrable f)
    (hL1 : Tendsto (fun N => ∫ s : ℝ, ‖F N s-f s‖) atTop (𝓝 0))
    (ω : ℕ → ℝ) (hω : Tendsto ω atTop atTop ∨ Tendsto ω atTop atBot) :
    Tendsto (fun N => ∫ s : ℝ, angularPhase s (ω N)*F N s) atTop (𝓝 0) := by
  have hd : Tendsto (fun N => angularFourier (F N) (ω N)-angularFourier f (ω N))
      atTop (𝓝 0) :=
    squeeze_zero_norm (fun N => angularFourier_L1_difference (F N) f (hF N) hf (ω N)) hL1
  have hz := angularFourier_vanishes_at_infinity f ω hω
  have h := hd.add hz
  simp only [sub_add_cancel, zero_add] at h
  convert h using 1
  funext N
  exact (angularFourier_integral (F N) (ω N)).symm

/-- A dominated pointwise-convergent amplitude perturbation gives
the needed L1 convergence without an independent L1 hypothesis. -/
theorem angularFourier_dominated_amplitude (F : ℕ → ℝ → ℂ) (f : ℝ → ℂ)
    (hF : ∀ N, Integrable (F N)) (hf : Integrable f)
    (g : ℝ → ℝ) (hg : Integrable g)
    (hbound : ∀ N, ∀ᵐ s, ‖F N s-f s‖ ≤ g s)
    (hlim : ∀ᵐ s, Tendsto (fun N => F N s) atTop (𝓝 (f s)))
    (ω : ℕ → ℝ) (hω : Tendsto ω atTop atTop ∨ Tendsto ω atTop atBot) :
    Tendsto (fun N => ∫ s : ℝ, angularPhase s (ω N)*F N s) atTop (𝓝 0) := by
  apply angularFourier_varying_amplitude F f hF hf _ ω hω
  have h := tendsto_integral_of_dominated_convergence
    (F := fun N s => ‖F N s-f s‖) (f := fun _ => (0:ℝ)) g
    (fun N => ((hF N).sub hf).norm.aestronglyMeasurable) hg
    (fun N => by
      filter_upwards [hbound N] with s hs
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
      exact hs)
    (by
      filter_upwards [hlim] with s hs
      have hconst : Tendsto (fun _ : ℕ => f s) atTop (𝓝 (f s)) := tendsto_const_nhds
      simpa using (hs.sub hconst).norm)
  simpa using h

end
end PC631
