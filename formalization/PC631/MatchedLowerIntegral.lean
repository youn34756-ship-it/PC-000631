import PC631.MatchedLowerPhase

/-!
# Integrating the three-scale lower bound

On a positive phase interval of length comparable to d^(-1/2),
the three scaled tangent frequencies stay in the same low-frequency
window. At least one of the three squared transfers is bounded below
by a constant times d^(-2). Each of their phase integrals is bounded
by the full frequency integral, since the tangent change of variables
has derivative at least one. Thus no oscillatory arc counting,
asymptotic hypothesis, or measure estimate is needed for the uniform
lower bound.
-/

open Set MeasureTheory
open scoped Interval

set_option maxHeartbeats 2000000

namespace PC631
noncomputable section

/-- A positive rescaling of phase has a tangent Jacobian at least one. -/
theorem scaledTan_integral_bound (f : ℝ → ℝ) (hf : Integrable f)
    (hc : ContinuousOn f (Ioi 0)) (hn : ∀ w, 0 ≤ f w)
    (a b k : ℝ) (ha : 0 < a) (hab : a ≤ b) (hk : 1 ≤ k)
    (hkb : k*b < Real.pi/2) :
    IntervalIntegrable (fun θ => f (Real.tan (k*θ))) volume a b ∧
    (∫ θ in a..b, f (Real.tan (k*θ))) ≤ ∫ w : ℝ, f w := by
  let g : ℝ → ℝ := fun θ => Real.tan (k*θ)
  let D : ℝ → ℝ := fun θ => k/Real.cos (k*θ)^2
  have hk0 : 0 < k := by linarith
  have hphase (x : ℝ) (hx : x ∈ uIcc a b) :
      0 < k*x ∧ k*x < Real.pi/2 := by
    rw [uIcc_of_le hab] at hx
    exact ⟨mul_pos hk0 (ha.trans_le hx.1),
      (mul_le_mul_of_nonneg_left hx.2 hk0.le).trans_lt hkb⟩
  have hcos (x : ℝ) (hx : x ∈ uIcc a b) :
      0 < Real.cos (k*x) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [(hphase x hx).1, Real.pi_pos], (hphase x hx).2⟩
  have hd (x : ℝ) (hx : x ∈ uIcc a b) : HasDerivAt g (D x) x := by
    have h := (Real.hasDerivAt_tan (hcos x hx).ne').comp x
      ((hasDerivAt_id x).const_mul k)
    have he : D x = 1 / Real.cos (k*x)^2 * (k*1) := by
      change k / Real.cos (k*x)^2 = _
      ring
    rw [he]
    exact h
  have hg : ContinuousOn g (uIcc a b) := fun x hx =>
    (hd x hx).continuousAt.continuousWithinAt
  have hD : ContinuousOn D (uIcc a b) := by
    apply continuousOn_const.div
      ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).pow 2).continuousOn
    intro x hx
    exact pow_ne_zero 2 (hcos x hx).ne'
  have himage : g '' uIcc a b ⊆ Ioi 0 := by
    rintro y ⟨x,hx,rfl⟩
    exact Real.tan_pos_of_pos_of_lt_pi_div_two (hphase x hx).1 (hphase x hx).2
  have hcomp : ContinuousOn (f ∘ g) (uIcc a b) :=
    hc.comp hg (fun x hx => himage ⟨x,hx,rfl⟩)
  have hI : IntervalIntegrable (f ∘ g) volume a b := hcomp.intervalIntegrable
  have hID : IntervalIntegrable (fun x => (f ∘ g) x * D x) volume a b :=
    (hcomp.mul hD).intervalIntegrable
  have hDge (x : ℝ) (hx : x ∈ Icc a b) : 1 ≤ D x := by
    have hxu : x ∈ uIcc a b := by rwa [uIcc_of_le hab]
    apply (le_div_iff₀ (sq_pos_of_pos (hcos x hxu))).2
    have hsq := Real.cos_sq_le_one (k*x)
    linarith
  refine ⟨hI, ?_⟩
  change (∫ θ in a..b, (f ∘ g) θ) ≤ ∫ w : ℝ, f w
  calc
    _ ≤ ∫ θ in a..b, (f ∘ g) θ * D θ := by
      apply intervalIntegral.integral_mono_on hab hI hID
      intro x hx
      exact le_mul_of_one_le_right (hn (g x)) (hDge x hx)
    _ = ∫ w in g a..g b, f w :=
      intervalIntegral.integral_comp_mul_deriv' hd hD (hc.mono himage)
    _ ≤ _ := by
      have hgab : g a ≤ g b := by
        apply Real.strictMonoOn_tan.monotoneOn
        · exact ⟨by linarith [mul_pos hk0 ha, Real.pi_pos],
            (mul_le_mul_of_nonneg_left hab hk0.le).trans_lt hkb⟩
        · exact ⟨by linarith [mul_pos hk0 (ha.trans_le hab), Real.pi_pos], hkb⟩
        · exact mul_le_mul_of_nonneg_left hab hk0.le
      rw [intervalIntegral.integral_of_le hgab]
      exact setIntegral_le_integral hf (Filter.Eventually.of_forall hn)

/-- The squared transfer is continuous away from zero frequency. -/
theorem matchedBondTransfer_continuousOn_pos (ell d m n : ℕ) (hell : 0 < ell) :
    ContinuousOn (fun w : ℝ => ‖matchedBondTransfer w ell d m n‖^2) (Ioi 0) := by
  have hZ : Continuous matchedZ := by unfold matchedZ; fun_prop
  have hA : Continuous matchedA := by unfold matchedA; fun_prop
  have hR : Continuous matchedR := hA.inv₀ (fun w => matchedA_ne_zero w)
  have h2 (w : ℝ) : 2+matchedZ w ≠ 0 := by
    intro h
    have hr := congrArg Complex.re h
    norm_num [matchedZ, Complex.mul_re] at hr
  have hP : Continuous matchedBondPrefactor := by
    unfold matchedBondPrefactor
    apply (hZ.pow 2).neg.div
      ((continuous_const.mul hA).mul (continuous_const.add hZ))
    intro w
    exact mul_ne_zero (mul_ne_zero (by norm_num) (matchedA_ne_zero w)) (h2 w)
  unfold matchedBondTransfer
  apply ContinuousOn.pow
  apply ContinuousOn.norm
  apply ContinuousOn.div
  · exact ((((hP.mul (hR.pow d)).mul (continuous_const.add (hR.pow m))).mul
      (continuous_const.add (hR.pow n)))).continuousOn
  · exact (continuous_const.sub (hR.pow (2*ell))).continuousOn
  · intro w hw
    exact matchedDenominator_ne_zero w ell (ne_of_gt hw) hell

def matchedLowerConstant : ℝ := Real.exp (-1)/(3*163840*16^5)

theorem matchedLowerConstant_pos : 0 < matchedLowerConstant := by
  unfold matchedLowerConstant
  positivity

/-- Uniform d^(-5/2) integrated lower bound for every pair of reflection
lengths, including those close to the baths. -/
theorem matchedFrequencyIntegral_lower (ell d m n : ℕ)
    (hd : 0 < d) (hde : d ≤ ell) :
    matchedLowerConstant/((d:ℝ)^2*Real.sqrt (d:ℝ)) ≤
      matchedFrequencyIntegral ell d m n := by
  let s : ℝ := 1/Real.sqrt (d:ℝ)
  let T := Real.arctan s
  let a := T/8
  let b := T/4
  let f : ℝ → ℝ := fun w => ‖matchedBondTransfer w ell d m n‖^2
  let L : ℝ := (s/16)^4*Real.exp (-1)/163840
  have hdR : 0 < (d:ℝ) := by exact_mod_cast hd
  have hs : 0 < s := by dsimp [s]; positivity
  have hs2 : (d:ℝ)*s^2 = 1 := by
    dsimp [s]
    rw [div_pow, one_pow, Real.sq_sqrt hdR.le]
    field_simp
  have hsle : s ≤ 1 := by
    dsimp [s]
    apply (div_le_iff₀ (Real.sqrt_pos.2 hdR)).2
    have h := Real.sqrt_le_sqrt (show (1:ℝ) ≤ d by exact_mod_cast hd)
    simpa using h
  have hT : s/2 ≤ T := by
    have h := (matchedPhase_cubic_error s hs.le).2
    rw [matchedK_im] at h
    change s- T ≤ s^3/3 at h
    have h2 : s^2 ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr hsle) (show 0 ≤ 1+s by positivity)]
    have h3 : s^3 ≤ s := by nlinarith [mul_nonneg hs.le (sub_nonneg.mpr h2)]
    linarith
  have hTpos : 0 < T := by linarith
  have hTpi : T < Real.pi/2 := (Real.arctan_mem_Ioo s).2
  have ha : 0 < a := by dsimp [a]; positivity
  have hab : a ≤ b := by dsimp [a,b]; linarith
  have hlen : s/16 ≤ b-a := by dsimp [a,b]; linarith
  have hf : Integrable f := matchedBondTransfer_integrable ell d m n hd hde
  have hfc : ContinuousOn f (Ioi 0) := matchedBondTransfer_continuousOn_pos ell d m n (hd.trans_le hde)
  have hfn (w : ℝ) : 0 ≤ f w := sq_nonneg _
  have hwindow (k θ : ℝ) (hk : 1 ≤ k) (hk' : k ≤ 4) (hθ : θ ∈ Icc a b) :
      s/16 ≤ Real.tan (k*θ) ∧ Real.tan (k*θ) ≤ s ∧
      Real.arctan (Real.tan (k*θ)) = k*θ := by
    have hθp : 0 < θ := ha.trans_le hθ.1
    have hlo : s/16 ≤ k*θ := by
      have hka : a ≤ k*θ := hθ.1.trans (le_mul_of_one_le_left hθp.le hk)
      dsimp [a] at hka
      linarith
    have hhi : k*θ ≤ T := by
      calc
        _ ≤ 4*θ := mul_le_mul_of_nonneg_right hk' hθp.le
        _ ≤ 4*b := mul_le_mul_of_nonneg_left hθ.2 (by norm_num)
        _ = _ := by dsimp [b]; ring
    have hp : 0 < k*θ := by positivity
    have hlt : k*θ < Real.pi/2 := hhi.trans_lt hTpi
    have ht := Real.arctan_tan (show -(Real.pi/2)<k*θ by linarith [Real.pi_pos]) hlt
    refine ⟨hlo.trans (Real.lt_tan hp hlt).le, ?_, ht⟩
    apply Real.arctan_le_arctan_iff.mp
    rw [ht]
    exact hhi
  have hgood (k θ : ℝ) (hk : 1 ≤ k) (hk' : k ≤ 4) (hθ : θ ∈ Icc a b)
      (hm : goodReflectionPhase ((m:ℝ)*(k*θ)))
      (hn : goodReflectionPhase ((n:ℝ)*(k*θ))) :
      L ≤ f (Real.tan (k*θ)) := by
    let w := Real.tan (k*θ)
    obtain ⟨hlo,hhi,hphase⟩ := hwindow k θ hk hk' hθ
    have hw : 0 < w := (by positivity : 0 < s/16).trans_le hlo
    have hw1 : |w| ≤ 1 := by rw [abs_of_pos hw]; exact hhi.trans hsle
    have hdw : (d:ℝ)*w^2 ≤ 1 := by
      rw [← hs2]
      gcongr
    have h := matchedBondTransfer_good_lower w ell d m n hw.ne' (hd.trans_le hde)
      hw1 hdw (by change goodReflectionPhase ((m:ℝ)*Real.arctan w); rw [hphase]; exact hm)
      (by change goodReflectionPhase ((n:ℝ)*Real.arctan w); rw [hphase]; exact hn)
    calc
      L ≤ w^4*Real.exp (-1)/163840 := by dsimp [L]; gcongr
      _ ≤ f w := h
  have hpoint (θ : ℝ) (hθ : θ ∈ Icc a b) :
      L ≤ f (Real.tan (1*θ)) + f (Real.tan (2*θ)) + f (Real.tan (4*θ)) := by
    rcases goodReflectionPhase_pair ((m:ℝ)*θ) ((n:ℝ)*θ) with h | h | h
    · have hh := hgood 1 θ (by norm_num) (by norm_num) hθ
        (by simpa using h.1) (by simpa using h.2)
      linarith [hfn (Real.tan (2*θ)), hfn (Real.tan (4*θ))]
    · have hh := hgood 2 θ (by norm_num) (by norm_num) hθ
        (by convert h.1 using 1 <;> ring) (by convert h.2 using 1 <;> ring)
      linarith [hfn (Real.tan (1*θ)), hfn (Real.tan (4*θ))]
    · have hh := hgood 4 θ (by norm_num) (by norm_num) hθ
        (by convert h.1 using 1 <;> ring) (by convert h.2 using 1 <;> ring)
      linarith [hfn (Real.tan (1*θ)), hfn (Real.tan (2*θ))]
  have hk (k : ℝ) (hk1 : 1 ≤ k) (hk4 : k ≤ 4) : k*b < Real.pi/2 := by
    have hb0 : 0 ≤ b := ha.le.trans hab
    have hkb := mul_le_mul_of_nonneg_right hk4 hb0
    have he : 4*b=T := by dsimp [b]; ring
    rw [he] at hkb
    exact hkb.trans_lt hTpi
  obtain ⟨hI1, hB1⟩ := scaledTan_integral_bound f hf hfc hfn a b 1 ha hab (by norm_num) (hk 1 (by norm_num) (by norm_num))
  obtain ⟨hI2, hB2⟩ := scaledTan_integral_bound f hf hfc hfn a b 2 ha hab (by norm_num) (hk 2 (by norm_num) (by norm_num))
  obtain ⟨hI4, hB4⟩ := scaledTan_integral_bound f hf hfc hfn a b 4 ha hab (by norm_num) (hk 4 (by norm_num) (by norm_num))
  have hsum := intervalIntegral.integral_mono_on hab
    (continuous_const.intervalIntegrable a b : IntervalIntegrable (fun _ : ℝ => L) volume a b)
    ((hI1.add hI2).add hI4) hpoint
  rw [intervalIntegral.integral_const, smul_eq_mul,
    intervalIntegral.integral_add (hI1.add hI2) hI4,
    intervalIntegral.integral_add hI1 hI2] at hsum
  have hmass : (b-a)*L ≤ 3*(∫ w : ℝ, f w) := by linarith
  have hmass' : s/16*L ≤ 3*(∫ w : ℝ, f w) :=
    (mul_le_mul_of_nonneg_right hlen (by dsimp [L]; positivity)).trans hmass
  have hpow : s^5 = 1/((d:ℝ)^2*Real.sqrt (d:ℝ)) := by
    dsimp [s]
    rw [div_pow, one_pow, show (5:ℕ)=2*2+1 by norm_num, pow_succ, pow_mul,
      Real.sq_sqrt hdR.le]
  have hfinal : matchedLowerConstant/((d:ℝ)^2*Real.sqrt (d:ℝ)) = (s/16*L)/3 := by
    unfold matchedLowerConstant
    dsimp [L]
    rw [show (s/16*((s/16)^4*Real.exp (-1)/163840))/3 =
      Real.exp (-1)/(3*163840*16^5)*s^5 by ring, hpow]
    ring
  rw [hfinal]
  change _ ≤ ∫ w : ℝ, f w
  linarith

end
end PC631
