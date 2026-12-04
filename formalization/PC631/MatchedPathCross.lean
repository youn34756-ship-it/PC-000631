import PC631.MatchedPathDiagonal

/-!
# Actual distinct-path interference limit

The cross amplitude, after removal of the linear phase, converges
pointwise and is dominated by the same integrable majorant as each
diagonal path. Distinct limiting lengths force the relative angular
frequency to infinity. Thus their integrated interference vanishes.
-/

open Filter MeasureTheory Set
open scoped Topology

namespace PC631
noncomputable section

theorem angularFourier_eventually_dominated (F : ℕ → ℝ → ℂ) (f : ℝ → ℂ)
    (g : ℝ → ℝ) (hg : Integrable g) (hf : Integrable f)
    (hF : ∀ᶠ N : ℕ in atTop, AEStronglyMeasurable (F N) volume)
    (hbound : ∀ᶠ N : ℕ in atTop, ∀ᵐ s, ‖F N s‖ ≤ g s)
    (hlim : ∀ᵐ s, Tendsto (fun N => F N s) atTop (𝓝 (f s)))
    (ω : ℕ → ℝ) (hω : Tendsto ω atTop atTop ∨ Tendsto ω atTop atBot) :
    Tendsto (fun N => ∫ s : ℝ, angularPhase s (ω N)*F N s)
      atTop (𝓝 0) := by
  have hFi : ∀ᶠ N : ℕ in atTop, Integrable (F N) := by
    filter_upwards [hF,hbound] with N hm hb
    exact hg.mono' hm hb
  have hL1 := tendsto_integral_filter_of_dominated_convergence
    (F := fun N s => ‖F N s-f s‖) (f := fun _ => (0:ℝ))
    (fun s => g s+‖f s‖)
    (hFi.mono fun N hN => ((hN.sub hf).norm).aestronglyMeasurable)
    (by
      filter_upwards [hbound] with N hN
      filter_upwards [hN] with s hs
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
      exact (norm_sub_le _ _).trans (add_le_add hs (le_refl _)))
    (hg.add hf.norm)
    (by
      filter_upwards [hlim] with s hs
      have hc : Tendsto (fun _ : ℕ => f s) atTop (𝓝 (f s)) := tendsto_const_nhds
      simpa using (hs.sub hc).norm)
  simp only [integral_zero] at hL1
  have hd : Tendsto (fun N => angularFourier (F N) (ω N)-angularFourier f (ω N))
      atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ hL1
    filter_upwards [hFi] with N hN
    exact angularFourier_L1_difference (F N) f hN hf (ω N)
  have hz := angularFourier_vanishes_at_infinity f ω hω
  have h := hd.add hz
  simp only [sub_add_cancel, zero_add] at h
  convert h using 1
  funext N
  exact (angularFourier_integral (F N) (ω N)).symm

def scaledPathCrossAmplitude (N L M : ℕ) (s : ℝ) : ℂ :=
  (((N:ℝ)^2*‖matchedBondPrefactor (s/Real.sqrt (N:ℝ))‖^2:ℝ):ℂ) *
    compensatedPathRoot N L s * star (compensatedPathRoot N M s)

def scaledPathCross (N L M : ℕ) (s : ℝ) : ℂ :=
  (((N:ℝ)^2*‖matchedBondPrefactor (s/Real.sqrt (N:ℝ))‖^2:ℝ):ℂ) *
    matchedR (s/Real.sqrt (N:ℝ))^L * star (matchedR (s/Real.sqrt (N:ℝ))^M)

theorem angularPhase_star (s w : ℝ) : star (angularPhase s w) = angularPhase s (-w) := by
  unfold angularPhase
  change (starRingEnd ℂ) (Complex.exp _) = _
  rw [← Complex.exp_conj]
  simp only [map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  congr 1
  ring

theorem angularPhase_add (s v w : ℝ) :
    angularPhase s v * angularPhase s w = angularPhase s (v+w) := by
  unfold angularPhase
  rw [← Complex.exp_add]
  push_cast
  congr 1
  ring

theorem scaledPathCross_factor (N L M : ℕ) (s : ℝ) :
    scaledPathCross N L M s =
      angularPhase s ((L:ℝ)/Real.sqrt (N:ℝ)-(M:ℝ)/Real.sqrt (N:ℝ)) *
        scaledPathCrossAmplitude N L M s := by
  unfold scaledPathCross scaledPathCrossAmplitude
  rw [compensatedPathRoot_factor N L s, compensatedPathRoot_factor N M s,
    star_mul, angularPhase_star]
  rw [show ((L:ℝ)/Real.sqrt (N:ℝ)-(M:ℝ)/Real.sqrt (N:ℝ)) =
    (L:ℝ)/Real.sqrt (N:ℝ)+(-((M:ℝ)/Real.sqrt (N:ℝ))) by ring,
    ← angularPhase_add]
  ring

theorem scaledPathCrossAmplitude_upper (N L M : ℕ) (s δ : ℝ)
    (hN : 0 < N) (hδ : 0 < δ)
    (hL : δ*(N:ℝ) ≤ (L:ℝ)) (hM : δ*(N:ℝ) ≤ (M:ℝ)) :
    ‖scaledPathCrossAmplitude N L M s‖ ≤ (36/δ^2)*(1+δ*s^2/3)⁻¹ := by
  let p := (N:ℝ)^2*‖matchedBondPrefactor (s/Real.sqrt (N:ℝ))‖^2
  let x := ‖matchedR (s/Real.sqrt (N:ℝ))^L‖
  let y := ‖matchedR (s/Real.sqrt (N:ℝ))^M‖
  have hp : 0 ≤ p := by dsimp [p]; positivity
  have h1 : p*x^2 ≤ (36/δ^2)*(1+δ*s^2/3)⁻¹ :=
    scaledPathDiagonal_upper N L s δ hN hδ hL
  have h2 : p*y^2 ≤ (36/δ^2)*(1+δ*s^2/3)⁻¹ :=
    scaledPathDiagonal_upper N M s δ hN hδ hM
  unfold scaledPathCrossAmplitude
  change ‖(p:ℂ)*compensatedPathRoot N L s*star (compensatedPathRoot N M s)‖ ≤ _
  rw [norm_mul, norm_mul, norm_star, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg hp, compensatedPathRoot_norm,
    compensatedPathRoot_norm]
  change p*x*y ≤ _
  nlinarith [mul_nonneg hp (sq_nonneg (x-y))]

theorem scaledPathCrossAmplitude_measurable (N L M : ℕ) :
    Measurable (scaledPathCrossAmplitude N L M) := by
  unfold scaledPathCrossAmplitude compensatedPathRoot
  simp_rw [matchedK_re, matchedK_im]
  unfold matchedBondPrefactor matchedA matchedZ
  fun_prop

theorem scaledPathCrossAmplitude_tendsto (L M : ℕ → ℕ) (b c C s : ℝ)
    (hC : 0 ≤ C)
    (hL : ∀ᶠ N : ℕ in atTop, (L N:ℝ) ≤ C*(N:ℝ))
    (hM : ∀ᶠ N : ℕ in atTop, (M N:ℝ) ≤ C*(N:ℝ))
    (hb : Tendsto (fun N : ℕ => (L N:ℝ)/(N:ℝ)) atTop (𝓝 b))
    (hc : Tendsto (fun N : ℕ => (M N:ℝ)/(N:ℝ)) atTop (𝓝 c)) :
    Tendsto (fun N => scaledPathCrossAmplitude N (L N) (M N) s)
      atTop (𝓝 ((s^4/16*Real.exp (-(b+c)*s^2/2):ℝ):ℂ)) := by
  have hp := tendsto_ofReal_iff.mpr (matchedScaledPrefactor_tendsto s)
  have hl := compensatedPathRoot_tendsto L b s C hC hL hb
  have hm := (compensatedPathRoot_tendsto M c s C hC hM hc).star
  have h := (hp.mul hl).mul hm
  have he : ((s^4/16:ℝ):ℂ)*((Real.exp (-b*s^2/2):ℝ):ℂ)*
      star ((Real.exp (-c*s^2/2):ℝ):ℂ) =
      ((s^4/16*Real.exp (-(b+c)*s^2/2):ℝ):ℂ) := by
    rw [show star ((Real.exp (-c*s^2/2):ℝ):ℂ) =
      ((Real.exp (-c*s^2/2):ℝ):ℂ) by
        exact Complex.conj_ofReal _,
      ← Complex.ofReal_mul, ← Complex.ofReal_mul]
    congr 1
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  rw [he] at h
  exact h

theorem pathRelativeFrequency_diverges (L M : ℕ → ℕ) (b c : ℝ)
    (hb : Tendsto (fun N : ℕ => (L N:ℝ)/(N:ℝ)) atTop (𝓝 b))
    (hc : Tendsto (fun N : ℕ => (M N:ℝ)/(N:ℝ)) atTop (𝓝 c))
    (hne : b ≠ c) :
    Tendsto (fun N => (L N:ℝ)/Real.sqrt (N:ℝ)-(M N:ℝ)/Real.sqrt (N:ℝ))
      atTop atTop ∨
    Tendsto (fun N => (L N:ℝ)/Real.sqrt (N:ℝ)-(M N:ℝ)/Real.sqrt (N:ℝ))
      atTop atBot := by
  have hpos (P Q : ℕ → ℕ) (p q : ℝ)
      (hp : Tendsto (fun N : ℕ => (P N:ℝ)/(N:ℝ)) atTop (𝓝 p))
      (hq : Tendsto (fun N : ℕ => (Q N:ℝ)/(N:ℝ)) atTop (𝓝 q))
      (hpq : q < p) :
      Tendsto (fun N => (P N:ℝ)/Real.sqrt (N:ℝ)-(Q N:ℝ)/Real.sqrt (N:ℝ)) atTop atTop := by
    have hr := hp.sub hq
    have hlow : ∀ᶠ N : ℕ in atTop, (p-q)/2 < (P N:ℝ)/(N:ℝ)-(Q N:ℝ)/(N:ℝ) :=
      hr.eventually (Ioi_mem_nhds (by linarith : (p-q)/2 < p-q))
    have hdiv := matchedScale_sqrt_tendsto.const_mul_atTop (by linarith : 0 < (p-q)/2)
    apply tendsto_atTop_mono' atTop _ hdiv
    filter_upwards [hlow, eventually_gt_atTop (0:ℕ)] with N hN hn
    have hnR : 0 < (N:ℝ) := by exact_mod_cast hn
    have hs : 0 < Real.sqrt (N:ℝ) := Real.sqrt_pos.2 hnR
    have he : ((P N:ℝ)/(N:ℝ)-(Q N:ℝ)/(N:ℝ))*Real.sqrt (N:ℝ) =
        (P N:ℝ)/Real.sqrt (N:ℝ)-(Q N:ℝ)/Real.sqrt (N:ℝ) := by
      let z := Real.sqrt (N:ℝ)
      have hz : z^2 = (N:ℝ) := Real.sq_sqrt hnR.le
      change ((P N:ℝ)/(N:ℝ)-(Q N:ℝ)/(N:ℝ))*z = (P N:ℝ)/z-(Q N:ℝ)/z
      rw [← hz]
      field_simp <;> ring
    rw [← he]
    exact mul_le_mul_of_nonneg_right hN.le hs.le
  rcases lt_or_gt_of_ne hne with h | h
  · right
    have ht := tendsto_neg_atBot_iff.mpr (hpos M L c b hc hb h)
    simpa only [neg_sub] using ht
  · left
    exact hpos L M b c hb hc h

/-- Integrated interference between two actual image paths with
distinct positive macroscopic lengths tends to zero. -/
theorem scaledPathCross_integral_tendsto_zero (L M : ℕ → ℕ) (b c C δ : ℝ)
    (hbpos : 0 < b) (hcpos : 0 < c) (hC : 0 ≤ C) (hδ : 0 < δ)
    (hloL : ∀ᶠ N : ℕ in atTop, δ*(N:ℝ) ≤ (L N:ℝ))
    (hloM : ∀ᶠ N : ℕ in atTop, δ*(N:ℝ) ≤ (M N:ℝ))
    (hhiL : ∀ᶠ N : ℕ in atTop, (L N:ℝ) ≤ C*(N:ℝ))
    (hhiM : ∀ᶠ N : ℕ in atTop, (M N:ℝ) ≤ C*(N:ℝ))
    (hb : Tendsto (fun N : ℕ => (L N:ℝ)/(N:ℝ)) atTop (𝓝 b))
    (hc : Tendsto (fun N : ℕ => (M N:ℝ)/(N:ℝ)) atTop (𝓝 c))
    (hne : b ≠ c) :
    Tendsto (fun N => ∫ s : ℝ, scaledPathCross N (L N) (M N) s) atTop (𝓝 0) := by
  let F : ℕ → ℝ → ℂ := fun N => scaledPathCrossAmplitude N (L N) (M N)
  let f : ℝ → ℂ := fun s => ((s^4/16*Real.exp (-(b+c)*s^2/2):ℝ):ℂ)
  let g : ℝ → ℝ := fun s => (36/δ^2)*(1+δ*s^2/3)⁻¹
  let ω : ℕ → ℝ := fun N => (L N:ℝ)/Real.sqrt (N:ℝ)-(M N:ℝ)/Real.sqrt (N:ℝ)
  have hg : Integrable g := scaledMatchedDensity_majorant_integrable δ hδ
  have hmeas : Measurable f := by dsimp [f]; fun_prop
  have hlim (s : ℝ) : Tendsto (fun N => F N s) atTop (𝓝 (f s)) :=
    scaledPathCrossAmplitude_tendsto L M b c C s hC hhiL hhiM hb hc
  have hbound : ∀ᶠ N : ℕ in atTop, ∀ s, ‖F N s‖ ≤ g s := by
    filter_upwards [hloL,hloM,eventually_gt_atTop (0:ℕ)] with N hl hm hn
    intro s
    exact scaledPathCrossAmplitude_upper N (L N) (M N) s δ hn hδ hl hm
  have hf : Integrable f := by
    apply hg.mono' hmeas.aestronglyMeasurable
    filter_upwards [] with s
    exact le_of_tendsto (hlim s).norm (hbound.mono fun N hN => hN s)
  have h := angularFourier_eventually_dominated F f g hg hf
    (Eventually.of_forall fun N => (scaledPathCrossAmplitude_measurable N (L N) (M N)).aestronglyMeasurable)
    (hbound.mono fun N hN => Eventually.of_forall hN)
    (Eventually.of_forall hlim) ω (pathRelativeFrequency_diverges L M b c hb hc hne)
  convert h using 1
  funext N
  apply integral_congr_ae
  filter_upwards [] with s
  exact scaledPathCross_factor N (L N) (M N) s

end
end PC631
