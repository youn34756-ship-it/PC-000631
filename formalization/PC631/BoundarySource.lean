import Mathlib

/-!
# Nonconstant continuum source marginal

This is the boundary argument immediately after Eq. (13) in PROOF.md.
It uses a two-sided square-root envelope for the temperature deficit,
the positive lower bound on the fractional jump kernel, and integrability.
These analytic premises must still be established for the actual cosine
series and the continuum kernel in the manuscript. The conclusion is
nonconstancy almost everywhere, not merely at one point.
-/

open MeasureTheory Set Filter
open scoped Topology

namespace PC631
noncomputable section

def sourceDensity (t : ℝ → ℝ) (B : ℝ → ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y in Icc (0 : ℝ) 1, B x y * (t x - t y)^2

/-- A quantitative square-root envelope implies separation on a
whole interval of y, rather than at a single comparison point. -/
theorem temperature_boundary_separation (t : ℝ → ℝ) (a δ x y : ℝ)
    (ha : 0 < a) (hx : 0 < x) (hxy : 4*x ≤ y) (hy : y ≤ 5*x)
    (hδ : 5*x < δ)
    (ht : ∀ z ∈ Ioo (0 : ℝ) δ,
      a * Real.sqrt z ≤ 1 - t z ∧ 1 - t z ≤ (3/2 : ℝ)*a*Real.sqrt z) :
    (a/2)*Real.sqrt x ≤ t x - t y := by
  have hxδ : x ∈ Ioo (0 : ℝ) δ := ⟨hx, by linarith⟩
  have hyδ : y ∈ Ioo (0 : ℝ) δ := ⟨by linarith, by linarith⟩
  have hs : 2 * Real.sqrt x ≤ Real.sqrt y := by
    have h := Real.sqrt_le_sqrt hxy
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)] at h
    simpa only [show Real.sqrt (4 : ℝ) = 2 by norm_num] using h
  have h := mul_le_mul_of_nonneg_left hs ha.le
  linarith [(ht x hxδ).2, (ht y hyδ).1]

/-- Rewrite the fractional power in the kernel lower bound without
changing its exponent 5/2. -/
theorem fractional_distance_power (d : ℝ) (hd : 0 < d) :
    d ^ (5/2 : ℝ) = d^2 * Real.sqrt d := by
  rw [show (5/2 : ℝ) = (2 : ℝ) + 1/2 by norm_num,
    Real.rpow_add hd]
  norm_num [Real.sqrt_eq_rpow]

/-- Integrating the lower bound on [4x,5x] yields C/sqrt(x).
The constants are deliberately nonoptimal. -/
theorem source_density_boundary_lower (t : ℝ → ℝ) (B : ℝ → ℝ → ℝ)
    (a b δ x : ℝ) (ha : 0 < a) (hb : 0 < b) (hx : 0 < x)
    (hδ : 5*x < δ) (hx1 : 5*x < 1)
    (ht : ∀ z ∈ Ioo (0 : ℝ) δ,
      a * Real.sqrt z ≤ 1 - t z ∧ 1 - t z ≤ (3/2 : ℝ)*a*Real.sqrt z)
    (hB : ∀ y ∈ Icc (4*x) (5*x),
      b ≤ B x y * ((y-x)^2 * Real.sqrt (y-x)))
    (hn : ∀ y ∈ Icc (0 : ℝ) 1, 0 ≤ B x y * (t x - t y)^2)
    (hi : IntegrableOn (fun y => B x y * (t x - t y)^2)
      (Icc (0 : ℝ) 1)) :
    b*a^2/(128*Real.sqrt x) ≤ sourceDensity t B x := by
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.2 hx
  have hsx : (Real.sqrt x)^2 = x := Real.sq_sqrt hx.le
  let K : ℝ := b*a^2/(128*x*Real.sqrt x)
  let f : ℝ → ℝ := fun y => B x y * (t x - t y)^2
  have hsub : Icc (4*x) (5*x) ⊆ Icc (0 : ℝ) 1 := by
    intro y hy
    exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hpoint : ∀ y ∈ Icc (4*x) (5*x), K ≤ f y := by
    intro y hy
    have hd : 0 < y-x := by linarith [hy.1]
    have hd4 : y-x ≤ 4*x := by linarith [hy.2]
    have hr : Real.sqrt (y-x) ≤ 2*Real.sqrt x := by
      have h := Real.sqrt_le_sqrt hd4
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)] at h
      simpa only [show Real.sqrt (4 : ℝ) = 2 by norm_num] using h
    have hd2 : (y-x)^2 ≤ (4*x)^2 := by
      gcongr
    have hden : 0 < (y-x)^2 * Real.sqrt (y-x) := by positivity
    have hBp : 0 < B x y :=
      pos_of_mul_pos_left (hb.trans_le (hB y hy)) hden.le
    have hmax : (y-x)^2 * Real.sqrt (y-x) ≤ 32*x^2*Real.sqrt x := by
      calc
        _ ≤ (4*x)^2 * (2*Real.sqrt x) := by gcongr
        _ = _ := by ring
    have hbig : b ≤ B x y * (32*x^2*Real.sqrt x) :=
      (hB y hy).trans (mul_le_mul_of_nonneg_left hmax hBp.le)
    have hBl : b/(32*x^2*Real.sqrt x) ≤ B x y :=
      (div_le_iff₀ (by positivity)).2 hbig
    have hT := temperature_boundary_separation t a δ x y ha hx hy.1 hy.2 hδ ht
    have hT2 : ((a/2)*Real.sqrt x)^2 ≤ (t x - t y)^2 := by
      gcongr
    have hT3 : a^2*x/4 ≤ (t x - t y)^2 := by
      calc
        _ = ((a/2)*Real.sqrt x)^2 := by rw [mul_pow, hsx]; ring
        _ ≤ _ := hT2
    change K ≤ B x y * (t x - t y)^2
    calc
      K = (b/(32*x^2*Real.sqrt x))*(a^2*x/4) := by
        dsimp [K]
        field_simp <;> norm_num
      _ ≤ _ := mul_le_mul hBl hT3 (by positivity) hBp.le
  have hI : IntegrableOn f (Icc (0 : ℝ) 1) := hi
  have hsmall : (∫ _ in Icc (4*x) (5*x), K) ≤
      ∫ y in Icc (4*x) (5*x), f y :=
    setIntegral_mono_on (integrableOn_const (by simp))
      (hI.mono_set hsub) measurableSet_Icc hpoint
  have hlarge : (∫ y in Icc (4*x) (5*x), f y) ≤
      ∫ y in Icc (0 : ℝ) 1, f y :=
    setIntegral_mono_set hI
      (ae_restrict_of_forall_mem measurableSet_Icc hn)
      (Eventually.of_forall fun _ hy => hsub hy)
  have hconst : (∫ _ in Icc (4*x) (5*x), K) = b*a^2/(128*Real.sqrt x) := by
    rw [setIntegral_const, Real.volume_real_Icc, smul_eq_mul]
    rw [show 5*x - 4*x = x by ring, max_eq_left hx.le]
    dsimp [K]
    field_simp
  rw [← hconst]
  exact hsmall.trans hlarge

/-- A boundary lower bound of order 1/sqrt(x) prevents the density
from agreeing almost everywhere with any real constant. -/
theorem inverse_sqrt_lower_not_ae_const (e : ℝ → ℝ) (c δ : ℝ)
    (hc : 0 < c) (hδ : 0 < δ)
    (h : ∀ x ∈ Ioo (0 : ℝ) δ, c / Real.sqrt x ≤ e x) (k : ℝ) :
    ¬ (∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1), e x = k) := by
  intro hae
  let r : ℝ := c / (2*(|k|+1))
  have hr : 0 < r := by dsimp [r]; positivity
  let ε : ℝ := min (min δ 1) (r^2)
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hεδ : ε ≤ δ := (min_le_left _ _).trans (min_le_left _ _)
  have hε1 : ε ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hεr : ε ≤ r^2 := min_le_right _ _
  have hsub : Ioo (0 : ℝ) ε ⊆ Ioo (0 : ℝ) 1 :=
    fun _ hx => ⟨hx.1, hx.2.trans_le hε1⟩
  have hae' : ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) ε), e x = k :=
    (ae_mono (Measure.restrict_mono hsub le_rfl)) hae
  have hfalse : ∀ᵐ _x ∂volume.restrict (Ioo (0 : ℝ) ε), False := by
    filter_upwards [hae', ae_restrict_mem measurableSet_Ioo] with x hk hx
    have hs : 0 < Real.sqrt x := Real.sqrt_pos.2 hx.1
    have hsr : Real.sqrt x ≤ r := by
      have hh := Real.sqrt_le_sqrt (hx.2.le.trans hεr)
      simpa [Real.sqrt_sq hr.le] using hh
    have hlow := h x ⟨hx.1, hx.2.trans_le hεδ⟩
    rw [hk] at hlow
    have hk' : c ≤ k * Real.sqrt x := (div_le_iff₀ hs).1 hlow
    have hkabs : k * Real.sqrt x ≤ (|k|+1)*r :=
      mul_le_mul (by linarith [le_abs_self k]) hsr hs.le (by positivity)
    have heq : (|k|+1)*r = c/2 := by
      dsimp [r]
      field_simp
      <;> ring
    linarith
  have hz : (volume.restrict (Ioo (0 : ℝ) ε)) univ = 0 := by
    rw [ae_iff] at hfalse
    have hset : {x : ℝ | ¬ False} = (Set.univ : Set ℝ) := by ext x; simp
    rw [hset] at hfalse
    exact hfalse
  have hp : 0 < (volume.restrict (Ioo (0 : ℝ) ε)) univ := by
    rw [Measure.restrict_apply_univ, Real.volume_Ioo]
    simp [hε]
  exact (ne_of_gt hp) hz


/-- Combined continuum obstruction with the exact fractional exponent.
The actual temperature and kernel must be shown to satisfy the stated
envelope and kernel estimates. No equality of the microscopic
covariance with this continuum density is claimed. -/
theorem source_density_not_ae_constant (t : ℝ → ℝ) (B : ℝ → ℝ → ℝ)
    (a b δ : ℝ) (ha : 0 < a) (hb : 0 < b) (hδ : 0 < δ)
    (ht : ∀ z ∈ Ioo (0 : ℝ) δ,
      a * Real.sqrt z ≤ 1 - t z ∧
        1 - t z ≤ (3/2 : ℝ)*a*Real.sqrt z)
    (hB : ∀ x ∈ Ioo (0 : ℝ) 1, ∀ y ∈ Ioo (0 : ℝ) 1,
      x < y → b ≤ B x y * (y-x) ^ (5/2 : ℝ))
    (hn : ∀ x ∈ Ioo (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      0 ≤ B x y * (t x - t y)^2)
    (hi : ∀ x ∈ Ioo (0 : ℝ) 1,
      IntegrableOn (fun y => B x y * (t x - t y)^2)
        (Icc (0 : ℝ) 1)) :
    ∀ k : ℝ, ¬ (∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1),
      sourceDensity t B x = k) := by
  let η : ℝ := min δ 1 / 5
  have hη : 0 < η := by dsimp [η]; positivity
  apply inverse_sqrt_lower_not_ae_const (sourceDensity t B)
    (b*a^2/128) η (by positivity) hη
  intro x hx
  have hsmall : 5*x < min δ 1 := by
    have hh : x < min δ 1 / 5 := hx.2
    linarith
  have hδx : 5*x < δ := hsmall.trans_le (min_le_left _ _)
  have h1x : 5*x < 1 := hsmall.trans_le (min_le_right _ _)
  have hxI : x ∈ Ioo (0 : ℝ) 1 := ⟨hx.1, by linarith [hx.1]⟩
  have hK (y : ℝ) (hy : y ∈ Icc (4*x) (5*x)) :
      b ≤ B x y * ((y-x)^2 * Real.sqrt (y-x)) := by
    have hyI : y ∈ Ioo (0 : ℝ) 1 :=
      ⟨by linarith [hx.1, hy.1], hy.2.trans_lt h1x⟩
    have hxy : x < y := by linarith [hx.1, hy.1]
    have hh := hB x hxI y hyI hxy
    rw [fractional_distance_power (y-x) (sub_pos.mpr hxy)] at hh
    exact hh
  calc
    (b*a^2/128)/Real.sqrt x = b*a^2/(128*Real.sqrt x) := by ring
    _ ≤ _ := source_density_boundary_lower t B a b δ x ha hb hx.1 hδx h1x
      ht hK (hn x hxI) (hi x hxI)

end
end PC631
