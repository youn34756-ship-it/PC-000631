import PC631.MatchedPhysicalIntegral

/-!
# Parseval in angular frequency

Mathlib's L² Fourier transform is an isometry and agrees with the
distributional transform. To apply this to the causal time response,
we first identify the classical integral transform with the L²
transform via testing against Schwartz functions and Fubini.

The 2π normalization is then derived by Lebesgue change of variables.
This module does not assume Parseval as a hypothesis. The actual
matrix exponential response's L¹/L² integrability and its Fourier
identity with the scalar resolvent remain to be established.
-/

open MeasureTheory FourierTransform SchwartzMap
open scoped RealInnerProductSpace ComplexInnerProductSpace

namespace PC631
noncomputable section

theorem classical_fourier_agrees_L2 (f : ℝ → ℂ)
    (h1 : Integrable f) (h2 : MemLp f 2 volume)
    (hF : MemLp (𝓕 f) 2 volume) :
    𝓕 (h2.toLp f) = hF.toLp (𝓕 f) := by
  let T := Lp.toTemperedDistributionCLM ℂ (volume : Measure ℝ) 2
  have hker : T.ker = ⊥ := Lp.ker_toTemperedDistributionCLM_eq_bot
  have hi : Function.Injective T :=
    LinearMap.ker_eq_bot.mp hker
  apply hi
  change ((𝓕 (h2.toLp f) : Lp ℂ 2 (volume : Measure ℝ)) : 𝓢'(ℝ, ℂ)) =
    ((hF.toLp (𝓕 f) : Lp ℂ 2 (volume : Measure ℝ)) : 𝓢'(ℝ, ℂ))
  rw [← Lp.fourier_toTemperedDistribution_eq]
  ext g
  rw [TemperedDistribution.fourier_apply,
    Lp.toTemperedDistribution_apply, Lp.toTemperedDistribution_apply]
  calc
    _ = ∫ x : ℝ, (𝓕 g) x • f x := by
      apply integral_congr_ae
      filter_upwards [h2.coeFn_toLp] with x hx
      rw [hx]
    _ = ∫ x : ℝ, g x • (𝓕 f) x := by
      simpa [SchwartzMap.fourier_coe] using!
        VectorFourier.integral_fourierIntegral_smul_eq_flip
          (L := innerₗ ℝ) Real.continuous_fourierChar continuous_inner
          g.integrable h1
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [hF.coeFn_toLp] with x hx
      rw [hx]

theorem lp_two_norm_sq_integral (f : ℝ → ℂ) (hf : MemLp f 2 volume) :
    ‖hf.toLp f‖^2 = ∫ x : ℝ, ‖f x‖^2 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow]
  calc
    _ = inner ℂ (hf.toLp f) (hf.toLp f) :=
      (inner_self_eq_norm_sq_to_K _).symm
    _ = ∫ x : ℝ, inner ℂ ((hf.toLp f) x) ((hf.toLp f) x) :=
      L2.inner_def _ _
    _ = ∫ x : ℝ, ((‖f x‖^2 : ℝ) : ℂ) := by
      apply integral_congr_ae
      filter_upwards [hf.coeFn_toLp] with x hx
      rw [hx, inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
      rfl
    _ = _ := integral_ofReal

theorem classical_parseval_L1_L2 (f : ℝ → ℂ)
    (h1 : Integrable f) (h2 : MemLp f 2 volume)
    (hF : MemLp (𝓕 f) 2 volume) :
    (∫ x : ℝ, ‖f x‖^2) = ∫ w : ℝ, ‖(𝓕 f) w‖^2 := by
  rw [← lp_two_norm_sq_integral f h2,
    ← lp_two_norm_sq_integral (𝓕 f) hF,
    ← classical_fourier_agrees_L2 f h1 h2 hF, Lp.norm_fourier_eq]

def angularFourier (f : ℝ → ℂ) (w : ℝ) : ℂ :=
  𝓕 f (w/(2*Real.pi))

theorem angularFourier_integral (f : ℝ → ℂ) (w : ℝ) :
    angularFourier f w = ∫ t : ℝ, Complex.exp (-(t:ℂ)*(w:ℂ)*Complex.I)*f t := by
  unfold angularFourier
  rw [Real.fourier_real_eq_integral_exp_smul]
  apply integral_congr_ae
  filter_upwards [] with t
  rw [smul_eq_mul]
  congr 2
  have hp : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  have he : -2*Real.pi*t*(w/(2*Real.pi)) = -t*w := by
    field_simp <;> ring
  rw [he]
  push_cast
  ring

theorem angularFourier_at_scaled (f : ℝ → ℂ) (w : ℝ) :
    angularFourier f ((2*Real.pi)*w) = 𝓕 f w := by
  unfold angularFourier
  congr 1
  field_simp

/-- With a classical time-frequency identity and square-integrability
on both sides, derive the angular-frequency Parseval factor. -/
theorem angular_parseval_of_transfer (f H : ℝ → ℂ)
    (h1 : Integrable f) (h2 : MemLp f 2 volume)
    (hHm : Measurable H) (hH : Integrable (fun w => ‖H w‖^2))
    (htransfer : ∀ w, angularFourier f w = H w) :
    2*(∫ t : ℝ, ‖f t‖^2) = (1/Real.pi)*(∫ w : ℝ, ‖H w‖^2) := by
  have hscale : 0 < 2*Real.pi := by positivity
  have he (w : ℝ) : (𝓕 f) w = H ((2*Real.pi)*w) := by
    rw [← htransfer, angularFourier_at_scaled]
  have hFm : Measurable (𝓕 f) := by
    have hh : (𝓕 f) = fun w => H ((2*Real.pi)*w) := funext he
    rw [hh]
    exact hHm.comp (measurable_const.mul measurable_id)
  have hFi : Integrable (fun w => ‖(𝓕 f) w‖^2) := by
    simp_rw [he]
    exact hH.comp_mul_left' (ne_of_gt hscale)
  have hF : MemLp (𝓕 f) 2 volume :=
    (memLp_two_iff_integrable_sq_norm hFm.aestronglyMeasurable).2 hFi
  rw [classical_parseval_L1_L2 f h1 h2 hF]
  simp_rw [he]
  rw [Measure.integral_comp_mul_left (fun w : ℝ => ‖H w‖^2) (2*Real.pi)]
  rw [abs_of_pos (inv_pos.mpr hscale)]
  simp only [smul_eq_mul]
  field_simp <;> ring

/-- Once the causal scalar time response is identified with the
explicit resolvent, the bound is transferred to its time energy
with exactly the manuscript's factor 1/π. -/
theorem matched_response_time_energy_upper (ell i j : ℕ) (f : ℝ → ℂ)
    (hij : i < j) (hj : j < ell)
    (h1 : Integrable f) (h2 : MemLp f 2 volume)
    (htransfer : ∀ w, angularFourier f w =
      matchedPhysicalBond w (ell : ℤ) (i : ℤ) (j : ℤ)) :
    2*(∫ t : ℝ, ‖f t‖^2) ≤
      36/(((j-i : ℕ):ℝ)^2*Real.sqrt (((j-i : ℕ):ℝ)/3)) := by
  let H : ℝ → ℂ := fun w => matchedPhysicalBond w (ell : ℤ) (i : ℤ) (j : ℤ)
  have hm : Measurable H := by
    have he : H = fun w => matchedBondTransfer w ell (j-i)
        (2*i+1) (2*(ell-j)-1) := by
      funext w
      exact matchedPhysicalBond_eq_transfer_all w ell i j hij hj
    rw [he]
    unfold matchedBondTransfer matchedBondPrefactor matchedR matchedA matchedZ
    fun_prop
  have hi : Integrable (fun w => ‖H w‖^2) :=
    matchedPhysicalBond_integrable ell i j hij hj
  rw [angular_parseval_of_transfer f H h1 h2 hm hi htransfer]
  have hb := matchedPhysicalBond_frequency_upper ell i j hij hj
  have hh := mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 1/Real.pi)
  exact hh.trans_eq (by field_simp <;> ring)

end
end PC631
