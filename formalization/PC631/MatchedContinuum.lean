import PC631.MatchedFinitePathLimit
import PC631.PhysicalImageLengths
import Mathlib.Analysis.PSeries

/-!
# Scalar continuum conductance limit

The finite physical path limits and the uniform all-frequency
truncation estimate are combined with summability of the explicit
positive image coefficients. No convergence of the covariance or
of the network minimizer is used.
-/

open Filter MeasureTheory Set
open scoped Topology BigOperators

namespace PC631
noncomputable section

def physicalImagePeriodCoefficient (x y : ℝ) (k : ℕ) : ℝ :=
  ∑ j : Fin 4, matchedImageCoefficient (physicalImageLimitLength x y k j)

def matchedContinuumImageKernel (x y : ℝ) : ℝ :=
  ∑' k : ℕ, physicalImagePeriodCoefficient x y k

theorem pc631_uniform_truncation_limit (F : ℕ → ℝ) (G : ℕ → ℕ → ℝ)
    (a E : ℕ → ℝ) (A : ℝ)
    (hE : Tendsto E atTop (𝓝 0))
    (hG : ∀ K, Tendsto (G K) atTop (𝓝 (a K)))
    (ha : Tendsto a atTop (𝓝 A))
    (hbound : ∀ K, 0 < K → ∀ᶠ N in atTop, |F N-G K N| ≤ E K) :
    Tendsto F atTop (𝓝 A) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  have hK : ∀ᶠ K : ℕ in atTop, 0 < K ∧
      dist (E K) 0 < ε/3 ∧ dist (a K) A < ε/3 := by
    filter_upwards [eventually_gt_atTop (0:ℕ),
      Metric.tendsto_nhds.1 hE (ε/3) (by positivity),
      Metric.tendsto_nhds.1 ha (ε/3) (by positivity)] with K h1 h2 h3
    exact ⟨h1,h2,h3⟩
  obtain ⟨K,hKpos,hEK,haK⟩ := hK.exists
  filter_upwards [hbound K hKpos,
    Metric.tendsto_nhds.1 (hG K) (ε/3) (by positivity)] with N h1 h2
  have h1' : dist (F N) (G K N) ≤ E K := by simpa only [Real.dist_eq] using h1
  have hE' : E K < ε/3 := by
    rw [Real.dist_eq,sub_zero] at hEK
    exact (le_abs_self _).trans_lt hEK
  have ht := dist_triangle (F N) (G K N) A
  have ht' := dist_triangle (G K N) (a K) A
  linarith

theorem physicalImagePeriodCoefficient_summable (x y : ℝ)
    (hx : 0 < x) (hxy : x < y) (hy : y < 1) :
    Summable (physicalImagePeriodCoefficient x y) := by
  let B : ℝ := 3/(16*Real.sqrt Real.pi)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hs : Summable (fun k : ℕ => (4*B)*((k:ℝ)^2)⁻¹) :=
    (Real.summable_nat_pow_inv (p := 2)).2 (by norm_num) |>.mul_left (4*B)
  apply hs.of_norm_bounded_eventually_nat
  filter_upwards [eventually_ge_atTop (1:ℕ)] with k hk
  have hkR : (1:ℝ) ≤ (k:ℝ) := by exact_mod_cast hk
  have hbound (j : Fin 4) :
      matchedImageCoefficient (physicalImageLimitLength x y k j) ≤ B*((k:ℝ)^2)⁻¹ := by
    let b := physicalImageLimitLength x y k j
    have hb : 0 < b := physicalImageLimitLength_positive x y hx hxy hy k j
    have hkb : (k:ℝ) ≤ b := by
      unfold b physicalImageLimitLength
      linarith [(physicalImageBase_bounds x y hx hxy hy j).1]
    have hsqrt : 1 ≤ Real.sqrt b := by
      have h := Real.sqrt_le_sqrt (hkR.trans hkb)
      simpa using h
    have hden : (k:ℝ)^2 ≤ b^2*Real.sqrt b := by
      calc
        _ ≤ b^2 := pow_le_pow_left₀ (by positivity) hkb 2
        _ ≤ _ := le_mul_of_one_le_right (sq_nonneg _) hsqrt
    change matchedImageCoefficient b ≤ _
    unfold matchedImageCoefficient
    calc
      _ = B/(b^2*Real.sqrt b) := by dsimp [B]; ring
      _ ≤ B/(k:ℝ)^2 := div_le_div_of_nonneg_left hB (by positivity) hden
      _ = _ := by rw [div_eq_mul_inv]
  have hnon : 0 ≤ physicalImagePeriodCoefficient x y k := by
    unfold physicalImagePeriodCoefficient
    apply Finset.sum_nonneg
    intro j hj
    have hb := physicalImageLimitLength_positive x y hx hxy hy k j
    unfold matchedImageCoefficient
    positivity
  rw [Real.norm_eq_abs, abs_of_nonneg hnon]
  unfold physicalImagePeriodCoefficient
  calc
    _ ≤ ∑ _j : Fin 4, B*((k:ℝ)^2)⁻¹ := Finset.sum_le_sum (fun j _ => hbound j)
    _ = _ := by simp; ring

theorem physicalTruncated_integral_tendsto (ell d m n : ℕ → ℕ)
    (x y : ℝ) (hx : 0 < x) (hxy : x < y) (hy : y < 1) (hne : x+y ≠ 1)
    (he : Tendsto (fun N : ℕ => (ell N:ℝ)/(N:ℝ)) atTop (𝓝 1))
    (hd : Tendsto (fun N : ℕ => (d N:ℝ)/(N:ℝ)) atTop (𝓝 (y-x)))
    (hm : Tendsto (fun N : ℕ => (m N:ℝ)/(N:ℝ)) atTop (𝓝 (2*x)))
    (hn : Tendsto (fun N : ℕ => (n N:ℝ)/(N:ℝ)) atTop (𝓝 (2*(1-y))))
    (K : ℕ) :
    Tendsto (fun N => (4/Real.pi)*(∫ s : ℝ,
      scaledTruncatedDensity N (ell N) (d N) (m N) (n N) K s))
      atTop (𝓝 (∑ k ∈ Finset.range K, physicalImagePeriodCoefficient x y k)) := by
  let L : ℕ → (Fin K × Fin 4) → ℕ := fun N p =>
    physicalImageLength (ell N) (d N) (m N) (n N) p.1 p.2
  let b : (Fin K × Fin 4) → ℝ := fun p => physicalImageLimitLength x y p.1 p.2
  let δ := (y-x)/2
  let C : ℝ := 2*(K:ℝ)+2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hrat (p : Fin K × Fin 4) : Tendsto (fun N : ℕ => (L N p:ℝ)/(N:ℝ))
      atTop (𝓝 (b p)) :=
    physicalImageLengthRatio_tendsto ell d m n x y he hd hm hn p.1 p.2
  have hinj : Function.Injective b := by
    intro p q hpq
    change physicalImageLimitLength x y p.1 p.2 =
      physicalImageLimitLength x y q.1 q.2 at hpq
    have h : ((p.1:ℕ),p.2) = ((q.1:ℕ),q.2) :=
      @physicalImageLimitLength_injective x y hx hxy hy hne
        ((p.1:ℕ),p.2) ((q.1:ℕ),q.2) hpq
    have h1 : (p.1:ℕ) = (q.1:ℕ) := congrArg (fun t : ℕ × Fin 4 => t.1) h
    have h2 : p.2 = q.2 := congrArg (fun t : ℕ × Fin 4 => t.2) h
    exact Prod.ext (Fin.ext h1) h2
  have hlo : ∀ᶠ N : ℕ in atTop, ∀ p, δ*(N:ℝ) ≤ (L N p:ℝ) := by
    have hlow : ∀ᶠ N : ℕ in atTop, δ < (d N:ℝ)/(N:ℝ) :=
      hd.eventually (Ioi_mem_nhds (by dsimp [δ]; linarith : δ < y-x))
    filter_upwards [hlow,eventually_gt_atTop (0:ℕ)] with N hN hnpos
    have hNR : 0 < (N:ℝ) := by exact_mod_cast hnpos
    intro p
    exact ((lt_div_iff₀ hNR).1 hN).le.trans (by
      exact_mod_cast physicalImageLength_ge_direct (ell N) (d N) (m N) (n N) p.1 p.2)
  have hhi : ∀ᶠ N : ℕ in atTop, ∀ p, (L N p:ℝ) ≤ C*(N:ℝ) := by
    apply eventually_all.2
    intro p
    have hbC : b p < C := by
      have hk : ((p.1:ℕ):ℝ) ≤ (K:ℝ) := by exact_mod_cast p.1.isLt.le
      dsimp [b,C,physicalImageLimitLength]
      linarith [(physicalImageBase_bounds x y hx hxy hy p.2).2]
    filter_upwards [(hrat p).eventually (Iio_mem_nhds hbC),
      eventually_gt_atTop (0:ℕ)] with N hp hnpos
    have hNR : 0 < (N:ℝ) := by exact_mod_cast hnpos
    exact ((div_lt_iff₀ hNR).1 hp).le
  have h := scaledFinitePathDensity_integral_tendsto L b C δ hC hδ
    (fun p => physicalImageLimitLength_positive x y hx hxy hy p.1 p.2)
    hinj hlo hhi hrat
  have hsum : (∑ p, matchedImageCoefficient (b p)) =
      ∑ k ∈ Finset.range K, physicalImagePeriodCoefficient x y k := by
    calc
      _ = ∑ k : Fin K, physicalImagePeriodCoefficient x y (k:ℕ) := by
        simp only [Fintype.sum_prod_type]
        apply Finset.sum_congr rfl
        intro k hk
        dsimp [b, physicalImagePeriodCoefficient]
      _ = _ := by rw [Fin.sum_univ_eq_sum_range]
  rw [hsum] at h
  convert h using 1
  funext N
  congr 1
  apply integral_congr_ae
  filter_upwards [] with s
  unfold scaledFinitePathDensity scaledTruncatedDensity
  dsimp [L]
  rw [Fintype.sum_prod_type, physicalImageLength_sum_eq, norm_mul, mul_pow]
  ring

/-- The full scalar image-kernel limit for actual physical path-length
sequences. The floor-grid instantiation is a subsequent lemma. -/
theorem matchedScalarContinuum_limit (ell d m n : ℕ → ℕ)
    (x y : ℝ) (hx : 0 < x) (hxy : x < y) (hy : y < 1) (hne : x+y ≠ 1)
    (hde : ∀ᶠ N in atTop, d N ≤ ell N)
    (he : Tendsto (fun N : ℕ => (ell N:ℝ)/(N:ℝ)) atTop (𝓝 1))
    (hd : Tendsto (fun N : ℕ => (d N:ℝ)/(N:ℝ)) atTop (𝓝 (y-x)))
    (hm : Tendsto (fun N : ℕ => (m N:ℝ)/(N:ℝ)) atTop (𝓝 (2*x)))
    (hn : Tendsto (fun N : ℕ => (n N:ℝ)/(N:ℝ)) atTop (𝓝 (2*(1-y)))) :
    Tendsto (fun N => (4/Real.pi)*(∫ s : ℝ,
      scaledMatchedDensity N (ell N) (d N) (m N) (n N) s))
      atTop (𝓝 (matchedContinuumImageKernel x y)) := by
  let δ := (y-x)/2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  let F : ℕ → ℝ := fun N => (4/Real.pi)*(∫ s : ℝ,
    scaledMatchedDensity N (ell N) (d N) (m N) (n N) s)
  let G : ℕ → ℕ → ℝ := fun K N => (4/Real.pi)*(∫ s : ℝ,
    scaledTruncatedDensity N (ell N) (d N) (m N) (n N) K s)
  let A : ℕ → ℝ := fun K => ∑ k ∈ Finset.range K, physicalImagePeriodCoefficient x y k
  let E : ℕ → ℝ := fun K => (4/Real.pi)*((108/δ^2)*Real.pi/Real.sqrt (δ*(K:ℝ)))
  have hroot : Tendsto (fun K : ℕ => Real.sqrt (δ*(K:ℝ))) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (matchedScale_nat_tendsto.const_mul_atTop hδ)
  have hE : Tendsto E atTop (𝓝 0) := by
    have h : Tendsto (fun K : ℕ => (108/δ^2)*Real.pi/Real.sqrt (δ*(K:ℝ)))
      atTop (𝓝 0) := tendsto_const_nhds.div_atTop hroot
    simpa [E] using h.const_mul (4/Real.pi)
  have hA : Tendsto A atTop (𝓝 (matchedContinuumImageKernel x y)) :=
    (physicalImagePeriodCoefficient_summable x y hx hxy hy).hasSum.tendsto_sum_nat
  have hG (K : ℕ) : Tendsto (G K) atTop (𝓝 (A K)) :=
    physicalTruncated_integral_tendsto ell d m n x y hx hxy hy hne he hd hm hn K
  have hbound (K : ℕ) (hK : 0 < K) : ∀ᶠ N in atTop, |F N-G K N| ≤ E K := by
    have hlow : ∀ᶠ N : ℕ in atTop, δ < (d N:ℝ)/(N:ℝ) :=
      hd.eventually (Ioi_mem_nhds (by dsimp [δ]; linarith : δ < y-x))
    filter_upwards [hde,hlow,eventually_gt_atTop (0:ℕ)] with N hdell hl hN
    have hNR : 0 < (N:ℝ) := by exact_mod_cast hN
    have hδd : δ*(N:ℝ) ≤ (d N:ℝ) := ((lt_div_iff₀ hNR).1 hl).le
    have hdpos : 0 < d N := by
      exact_mod_cast (mul_pos hδ hNR).trans_le hδd
    have h := scaledTruncatedDensity_integral_error N (ell N) (d N) (m N) (n N) K δ
      hN hδ hdpos hdell hδd hK
    dsimp [F,G,E]
    rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 4/Real.pi)]
    exact mul_le_mul_of_nonneg_left h (by positivity)
  exact pc631_uniform_truncation_limit F G A E _ hE hG hA hbound

end
end PC631
