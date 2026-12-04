import PC631.BoundarySource
import PC631.OddTemperature

/-! The larger separation band accommodates the coarse explicit bounds
on the actual odd temperature series. The kernel is the two-image sum in
equation (9), with positive prefactor b. Integrability of the physical
source integrand and the variational/thermodynamic limits remain open. -/

open MeasureTheory Set Filter
open scoped Topology BigOperators

namespace PC631
noncomputable section

theorem temperature_boundary_separation_wide (t : ℝ → ℝ) (a δ x y : ℝ)
    (ha : 0 < a) (hx : 0 < x) (hxy : 65536*x ≤ y) (hy : y ≤ 65537*x)
    (hδ : 65537*x < δ)
    (ht : ∀ z ∈ Ioo (0 : ℝ) δ,
      a * Real.sqrt z ≤ 1 - t z ∧ 1 - t z ≤ 128*a*Real.sqrt z) :
    a*Real.sqrt x ≤ t x - t y := by
  have hxδ : x ∈ Ioo (0 : ℝ) δ := ⟨hx, by linarith⟩
  have hyδ : y ∈ Ioo (0 : ℝ) δ := ⟨by linarith, by linarith⟩
  have hs : 256 * Real.sqrt x ≤ Real.sqrt y := by
    have h := Real.sqrt_le_sqrt hxy
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 65536)] at h
    simpa only [show Real.sqrt (65536 : ℝ) = 256 by norm_num] using h
  have h := mul_le_mul_of_nonneg_left hs ha.le
  have hpos : 0 ≤ a * Real.sqrt x := by positivity
  linarith [(ht x hxδ).2, (ht y hyδ).1]


theorem source_density_boundary_lower_wide (t : ℝ → ℝ) (B : ℝ → ℝ → ℝ)
    (a b δ x : ℝ) (ha : 0 < a) (hb : 0 < b) (hx : 0 < x)
    (hδ : 65537*x < δ) (hx1 : 65537*x < 1)
    (ht : ∀ z ∈ Ioo (0 : ℝ) δ,
      a * Real.sqrt z ≤ 1 - t z ∧ 1 - t z ≤ 128*a*Real.sqrt z)
    (hB : ∀ y ∈ Icc (65536*x) (65537*x),
      b ≤ B x y * ((y-x)^2 * Real.sqrt (y-x)))
    (hn : ∀ y ∈ Icc (0 : ℝ) 1, 0 ≤ B x y * (t x - t y)^2)
    (hi : IntegrableOn (fun y => B x y * (t x - t y)^2)
      (Icc (0 : ℝ) 1)) :
    b*a^2/(1099511627776*Real.sqrt x) ≤ sourceDensity t B x := by
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.2 hx
  have hsx : (Real.sqrt x)^2 = x := Real.sq_sqrt hx.le
  let K : ℝ := b*a^2/(1099511627776*x*Real.sqrt x)
  let f : ℝ → ℝ := fun y => B x y * (t x - t y)^2
  have hsub : Icc (65536*x) (65537*x) ⊆ Icc (0 : ℝ) 1 := by
    intro y hy
    exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hpoint : ∀ y ∈ Icc (65536*x) (65537*x), K ≤ f y := by
    intro y hy
    have hd : 0 < y-x := by linarith [hy.1]
    have hd4 : y-x ≤ 65536*x := by linarith [hy.2]
    have hr : Real.sqrt (y-x) ≤ 256*Real.sqrt x := by
      have h := Real.sqrt_le_sqrt hd4
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 65536)] at h
      simpa only [show Real.sqrt (65536 : ℝ) = 256 by norm_num] using h
    have hd2 : (y-x)^2 ≤ (65536*x)^2 := by
      gcongr
    have hden : 0 < (y-x)^2 * Real.sqrt (y-x) := by positivity
    have hBp : 0 < B x y :=
      pos_of_mul_pos_left (hb.trans_le (hB y hy)) hden.le
    have hmax : (y-x)^2 * Real.sqrt (y-x) ≤ 1099511627776*x^2*Real.sqrt x := by
      calc
        _ ≤ (65536*x)^2 * (256*Real.sqrt x) := by gcongr
        _ = _ := by ring
    have hbig : b ≤ B x y * (1099511627776*x^2*Real.sqrt x) :=
      (hB y hy).trans (mul_le_mul_of_nonneg_left hmax hBp.le)
    have hBl : b/(1099511627776*x^2*Real.sqrt x) ≤ B x y :=
      (div_le_iff₀ (by positivity)).2 hbig
    have hT := temperature_boundary_separation_wide t a δ x y ha hx hy.1 hy.2 hδ ht
    have hT2 : (a*Real.sqrt x)^2 ≤ (t x - t y)^2 := by
      gcongr
    have hT3 : a^2*x ≤ (t x - t y)^2 := by
      calc
        _ = (a*Real.sqrt x)^2 := by rw [mul_pow, hsx]
        _ ≤ _ := hT2
    change K ≤ B x y * (t x - t y)^2
    calc
      K = (b/(1099511627776*x^2*Real.sqrt x))*(a^2*x) := by
        dsimp [K]
        field_simp <;> norm_num
      _ ≤ _ := mul_le_mul hBl hT3 (by positivity) hBp.le
  have hI : IntegrableOn f (Icc (0 : ℝ) 1) := hi
  have hsmall : (∫ _ in Icc (65536*x) (65537*x), K) ≤
      ∫ y in Icc (65536*x) (65537*x), f y :=
    setIntegral_mono_on (integrableOn_const (by simp))
      (hI.mono_set hsub) measurableSet_Icc hpoint
  have hlarge : (∫ y in Icc (65536*x) (65537*x), f y) ≤
      ∫ y in Icc (0 : ℝ) 1, f y :=
    setIntegral_mono_set hI
      (ae_restrict_of_forall_mem measurableSet_Icc hn)
      (Eventually.of_forall fun _ hy => hsub hy)
  have hconst : (∫ _ in Icc (65536*x) (65537*x), K) = b*a^2/(1099511627776*Real.sqrt x) := by
    rw [setIntegral_const, Real.volume_real_Icc, smul_eq_mul]
    rw [show 65537*x - 65536*x = x by ring, max_eq_left hx.le]
    dsimp [K]
    field_simp
  rw [← hconst]
  exact hsmall.trans hlarge



/-- Periodic fractional image sum of the continuum network. -/
def imageSum (z : ℝ) : ℝ :=
  ∑' j : ℤ, 1 / |z + 2*(j : ℝ)| ^ (5/2 : ℝ)

def imageKernel (b x y : ℝ) : ℝ :=
  b * (imageSum (x-y) + imageSum (x+y))

theorem imageSummands_summable (z : ℝ) :
    Summable (fun j : ℤ => 1 / |z + 2*(j : ℝ)| ^ (5/2 : ℝ)) := by
  have h := (Real.summable_one_div_int_add_rpow (z/2) (5/2 : ℝ)).mpr
    (by norm_num)
  have hh := h.mul_left (1/(2 : ℝ)^(5/2 : ℝ))
  convert hh using 1
  funext j
  rw [show z + 2*(j : ℝ) = 2*((j : ℝ)+z/2) by ring, abs_mul,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
    Real.mul_rpow (by norm_num) (abs_nonneg _)]
  rw [one_div_mul_one_div]

theorem imageSum_nonneg (z : ℝ) : 0 ≤ imageSum z :=
  tsum_nonneg (fun _ => by positivity)

theorem imageSum_direct_lower (z : ℝ) :
    1 / |z| ^ (5/2 : ℝ) ≤ imageSum z := by
  have h := (imageSummands_summable z).sum_le_tsum ({0} : Finset ℤ)
    (fun j _ => by positivity)
  simpa [imageSum] using h

theorem imageKernel_nonneg (b x y : ℝ) (hb : 0 ≤ b) :
    0 ≤ imageKernel b x y :=
  mul_nonneg hb (add_nonneg (imageSum_nonneg _) (imageSum_nonneg _))

/-- The exact image kernel contains the direct singular term, so the
lower bound no longer needs to be postulated independently. -/
theorem imageKernel_direct_lower (b x y : ℝ) (hb : 0 ≤ b) (hxy : x < y) :
    b ≤ imageKernel b x y * (y-x) ^ (5/2 : ℝ) := by
  have hd : 0 < (y-x) ^ (5/2 : ℝ) :=
    Real.rpow_pos_of_pos (sub_pos.mpr hxy) _
  have hh := imageSum_direct_lower (x-y)
  rw [abs_of_neg (sub_neg.mpr hxy), neg_sub] at hh
  have hsum : 1/(y-x) ^ (5/2 : ℝ) ≤ imageSum (x-y) + imageSum (x+y) :=
    hh.trans (le_add_of_nonneg_right (imageSum_nonneg _))
  have h := mul_le_mul_of_nonneg_left hsum hb
  unfold imageKernel
  have he : b * (1/(y-x)^(5/2 : ℝ)) = b / (y-x)^(5/2 : ℝ) := by ring
  rw [he] at h
  exact (div_le_iff₀ hd).mp h

/-- The quantitative bound for the explicit source on the boundary
strip, needing integrability only at the particular evaluation point. -/
theorem explicit_source_boundary_lower (b x : ℝ) (hb : 0 < b)
    (hx : x ∈ Ioo (0 : ℝ) (1/12/65537))
    (hi : IntegrableOn (fun y => imageKernel b x y *
      (oddTemperature x - oddTemperature y)^2) (Icc (0 : ℝ) 1)) :
    (b*(1/(16*oddWeightSum))^2/1099511627776)/Real.sqrt x ≤
      sourceDensity oddTemperature (imageKernel b) x := by
  let a : ℝ := 1/(16*oddWeightSum)
  let δ : ℝ := 1/12
  have hS := oddWeightSum_pos
  have ha : 0 < a := by dsimp [a]; positivity
  have ht (z : ℝ) (hz : z ∈ Ioo (0 : ℝ) δ) :
      a*Real.sqrt z ≤ 1-oddTemperature z ∧
      1-oddTemperature z ≤ 128*a*Real.sqrt z := by
    have h := oddTemperature_boundary_bounds z hz.1 hz.2.le
    have he : 128*a = 8/oddWeightSum := by dsimp [a]; ring
    rw [he]
    exact h
  have hsmall : 65537*x < δ := by
    have hh : x < δ/65537 := hx.2
    have h := (lt_div_iff₀ (by norm_num : (0 : ℝ) < 65537)).mp hh
    simpa only [mul_comm] using h
  have h1x : 65537*x < 1 := by dsimp [δ] at hsmall; linarith
  have hK (y : ℝ) (hy : y ∈ Icc (65536*x) (65537*x)) :
      b ≤ imageKernel b x y * ((y-x)^2 * Real.sqrt (y-x)) := by
    have hxy : x < y := by linarith [hx.1, hy.1]
    have hh := imageKernel_direct_lower b x y hb.le hxy
    rw [fractional_distance_power (y-x) (sub_pos.mpr hxy)] at hh
    exact hh
  change (b*a^2/1099511627776)/Real.sqrt x ≤ _
  calc
    (b*a^2/1099511627776)/Real.sqrt x =
        b*a^2/(1099511627776*Real.sqrt x) := by ring
    _ ≤ _ := source_density_boundary_lower_wide oddTemperature (imageKernel b)
      a b δ x ha hb hx.1 hsmall h1x ht hK
      (fun y _ => mul_nonneg (imageKernel_nonneg b x y hb.le) (sq_nonneg _)) hi

/-- Nonconstancy for the explicit odd cosine temperature and two-image
fractional kernel, assuming source-integrand integrability. -/
theorem explicit_source_not_ae_constant (b : ℝ) (hb : 0 < b)
    (hi : ∀ x ∈ Ioo (0 : ℝ) 1,
      IntegrableOn (fun y => imageKernel b x y *
        (oddTemperature x - oddTemperature y)^2) (Icc (0 : ℝ) 1)) :
    ∀ k : ℝ, ¬ (∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1),
      sourceDensity oddTemperature (imageKernel b) x = k) := by
  have hS := oddWeightSum_pos
  apply inverse_sqrt_lower_not_ae_const
    (sourceDensity oddTemperature (imageKernel b))
    (b*(1/(16*oddWeightSum))^2/1099511627776) (1/12/65537)
    (by positivity) (by norm_num)
  intro x hx
  have hxi : x ∈ Ioo (0 : ℝ) 1 := ⟨hx.1, hx.2.trans (by norm_num)⟩
  exact explicit_source_boundary_lower b x hb hx (hi x hxi)

/-- The positive-constant obstruction, which is all the original
conjecture's positive amplitude requires, has NO integrability premise.
A nonzero Bochner integral already entails integrability at that point.
No claim is made here that every point's integrand is integrable. -/
theorem explicit_source_not_ae_positive_constant (b k : ℝ)
    (hb : 0 < b) (hk : 0 < k) :
    ¬ (∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1),
      sourceDensity oddTemperature (imageKernel b) x = k) := by
  classical
  intro hae
  have hS := oddWeightSum_pos
  let c : ℝ := b*(1/(16*oddWeightSum))^2/1099511627776
  have hc : 0 < c := by dsimp [c]; positivity
  let δ : ℝ := 1/12/65537
  have hδ : 0 < δ := by norm_num [δ]
  let e : ℝ → ℝ := fun x =>
    if IntegrableOn (fun y => imageKernel b x y *
      (oddTemperature x - oddTemperature y)^2) (Icc (0 : ℝ) 1)
    then sourceDensity oddTemperature (imageKernel b) x
    else c / Real.sqrt x
  have hbound : ∀ x ∈ Ioo (0 : ℝ) δ, c / Real.sqrt x ≤ e x := by
    intro x hx
    dsimp [e]
    split_ifs with hi
    · exact explicit_source_boundary_lower b x hb hx hi
    · exact le_rfl
  apply inverse_sqrt_lower_not_ae_const e c δ hc hδ hbound k
  filter_upwards [hae] with x h
  have hi : IntegrableOn (fun y => imageKernel b x y *
      (oddTemperature x - oddTemperature y)^2) (Icc (0 : ℝ) 1) := by
    by_contra hn
    have hz : sourceDensity oddTemperature (imageKernel b) x = 0 := by
      unfold sourceDensity
      exact integral_undef hn
    exact (ne_of_gt hk) (h.symm.trans hz)
  simpa only [e, if_pos hi] using h

end
end PC631
