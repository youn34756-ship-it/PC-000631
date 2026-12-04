import PC631.MatchedContinuum
import PC631.ExplicitSource
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Identification of the image-series limit with the fractional image kernel

The four positive reflected path families in one period are exactly
the positive and negative integer images of x-y and x+y. This connects
the frequency-limit calculation to the kernel used in the source
marginal and in the final nonconstancy contradiction.
-/

open MeasureTheory
open scoped BigOperators

namespace PC631
noncomputable section

def matchedKernelPrefactor : ℝ := 3/(16*Real.sqrt Real.pi)

def imagePathTerm (b : ℝ) (k : ℕ) : ℝ :=
  1/(b+2*(k:ℝ))^(5/2:ℝ)

theorem matchedImageCoefficient_eq_pathTerm (b : ℝ) (hb : 0 < b) :
    matchedImageCoefficient b = matchedKernelPrefactor/(b^(5/2:ℝ)) := by
  rw [fractional_distance_power b hb]
  unfold matchedImageCoefficient matchedKernelPrefactor
  ring

theorem imagePathTerm_summable (b : ℝ) (hb0 : 0 < b) (hb2 : b < 2) :
    Summable (imagePathTerm b) ∧ Summable (imagePathTerm (2-b)) := by
  let f : ℤ → ℝ := fun j => 1/|b+2*(j:ℝ)|^(5/2:ℝ)
  have hf := imageSummands_summable b
  have hnat : Summable (fun k : ℕ => f (k:ℤ)) :=
    hf.comp_injective Int.natCast_injective
  have hneg : Summable (fun k : ℕ => f (-(k:ℤ+1))) :=
    hf.comp_injective Int.negSucc.inj
  have hpos (k : ℕ) : 0 ≤ b+2*(k:ℝ) := by positivity
  have hnegarg (k : ℕ) : b-2*((k:ℝ)+1) < 0 := by
    have hk : 1 ≤ (k:ℝ)+1 := by positivity
    nlinarith
  constructor
  · apply hnat.congr
    intro k
    dsimp [imagePathTerm,f]
    rw [abs_of_nonneg (hpos k)]
    simp only [Int.cast_natCast]
  · apply hneg.congr
    intro k
    dsimp [imagePathTerm,f]
    rw [show b+2*((-(k:ℤ+1):ℤ):ℝ) = b-2*((k:ℝ)+1) by push_cast; ring,
      abs_of_neg (hnegarg k)]
    ring

theorem imageSum_positive_decomposition (b : ℝ) (hb0 : 0 < b) (hb2 : b < 2) :
    imageSum b = (∑' k : ℕ, imagePathTerm b k) +
      (∑' k : ℕ, imagePathTerm (2-b) k) := by
  let f : ℤ → ℝ := fun j => 1/|b+2*(j:ℝ)|^(5/2:ℝ)
  have hf := imageSummands_summable b
  have hnat : Summable (fun k : ℕ => f (k:ℤ)) :=
    hf.comp_injective Int.natCast_injective
  have hneg : Summable (fun k : ℕ => f (-(k:ℤ+1))) :=
    hf.comp_injective Int.negSucc.inj
  have hpos (k : ℕ) : 0 ≤ b+2*(k:ℝ) := by positivity
  have hnegarg (k : ℕ) : b-2*((k:ℝ)+1) < 0 := by
    have hk : 1 ≤ (k:ℝ)+1 := by positivity
    nlinarith
  change (∑' j : ℤ, f j) = _
  rw [tsum_of_nat_of_neg_add_one hnat hneg]
  congr 1
  · apply tsum_congr
    intro k
    dsimp [f,imagePathTerm]
    rw [abs_of_nonneg (hpos k)]
    simp only [Int.cast_natCast]
  · apply tsum_congr
    intro k
    dsimp [f,imagePathTerm]
    rw [show b+2*((-(k:ℤ+1):ℤ):ℝ) = b-2*((k:ℝ)+1) by push_cast; ring,
      abs_of_neg (hnegarg k)]
    ring

theorem imageSum_neg (b : ℝ) : imageSum (-b) = imageSum b := by
  unfold imageSum
  simpa only [neg_add, neg_mul, Int.cast_neg, abs_neg, neg_neg] using
    (Equiv.tsum_eq (Equiv.neg ℤ)
      (fun j : ℤ => 1/|b+2*(j:ℝ)|^(5/2:ℝ)))

theorem matchedImageCoefficient_path_summable (b : ℝ)
    (hb0 : 0 < b) (hb2 : b < 2) :
    Summable (fun k : ℕ => matchedImageCoefficient (b+2*(k:ℝ))) ∧
    Summable (fun k : ℕ => matchedImageCoefficient (2-b+2*(k:ℝ))) := by
  obtain ⟨h1,h2⟩ := imagePathTerm_summable b hb0 hb2
  have h1' := h1.mul_left matchedKernelPrefactor
  have h2' := h2.mul_left matchedKernelPrefactor
  constructor
  · apply h1'.congr
    intro k
    rw [matchedImageCoefficient_eq_pathTerm (b+2*(k:ℝ)) (by positivity)]
    simp [matchedKernelPrefactor,imagePathTerm]
  · apply h2'.congr
    intro k
    rw [matchedImageCoefficient_eq_pathTerm (2-b+2*(k:ℝ)) (by linarith [hb2])]
    simp [matchedKernelPrefactor,imagePathTerm]

theorem matchedImageCoefficient_path_decomposition (b : ℝ)
    (hb0 : 0 < b) (hb2 : b < 2) :
    matchedKernelPrefactor*imageSum b =
      (∑' k : ℕ, matchedImageCoefficient (b+2*(k:ℝ))) +
      (∑' k : ℕ, matchedImageCoefficient (2-b+2*(k:ℝ))) := by
  have h := imageSum_positive_decomposition b hb0 hb2
  obtain ⟨h1,h2⟩ := matchedImageCoefficient_path_summable b hb0 hb2
  rw [h]
  have h1' : (∑' k : ℕ, matchedImageCoefficient (b+2*(k:ℝ))) =
      matchedKernelPrefactor*(∑' k : ℕ, imagePathTerm b k) := by
    have he : (fun k : ℕ => matchedImageCoefficient (b+2*(k:ℝ))) =
        fun k => matchedKernelPrefactor*imagePathTerm b k := by
      funext k
      rw [matchedImageCoefficient_eq_pathTerm (b+2*(k:ℝ)) (by positivity)]
      simp [imagePathTerm]
    rw [he, tsum_mul_left]
  have h2' : (∑' k : ℕ, matchedImageCoefficient (2-b+2*(k:ℝ))) =
      matchedKernelPrefactor*(∑' k : ℕ, imagePathTerm (2-b) k) := by
    have he : (fun k : ℕ => matchedImageCoefficient (2-b+2*(k:ℝ))) =
        fun k => matchedKernelPrefactor*imagePathTerm (2-b) k := by
      funext k
      rw [matchedImageCoefficient_eq_pathTerm (2-b+2*(k:ℝ)) (by linarith [hb2])]
      simp [imagePathTerm]
    rw [he, tsum_mul_left]
  rw [h1',h2']
  ring

theorem physicalImagePeriodCoefficient_eq_paths (x y : ℝ)
    (hx : 0 < x) (hxy : x < y) (hy : y < 1) (k : ℕ) :
    physicalImagePeriodCoefficient x y k =
      matchedImageCoefficient (y-x+2*(k:ℝ)) +
      matchedImageCoefficient (x+y+2*(k:ℝ)) +
      matchedImageCoefficient (2-x-y+2*(k:ℝ)) +
      matchedImageCoefficient (2-y+x+2*(k:ℝ)) := by
  unfold physicalImagePeriodCoefficient
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ]
  simp [physicalImageLimitLength,physicalImageBase]
  <;> ring

theorem matchedContinuumImageKernel_eq_imageKernel (x y : ℝ)
    (hx : 0 < x) (hxy : x < y) (hy : y < 1) :
    matchedContinuumImageKernel x y =
      imageKernel matchedKernelPrefactor x y := by
  have hA := matchedImageCoefficient_path_summable (y-x)
    (sub_pos.mpr hxy) (by linarith [hy])
  have hD := matchedImageCoefficient_path_summable (y-x)
    (sub_pos.mpr hxy) (by linarith [hy])
  have hB := matchedImageCoefficient_path_summable (x+y)
    (add_pos hx (by linarith [hxy])) (by linarith [hy])
  have hC := matchedImageCoefficient_path_summable (x+y)
    (add_pos hx (by linarith [hxy])) (by linarith [hy])
  let A : ℕ → ℝ := fun k => matchedImageCoefficient (y-x+2*(k:ℝ))
  let B : ℕ → ℝ := fun k => matchedImageCoefficient (x+y+2*(k:ℝ))
  let C : ℕ → ℝ := fun k => matchedImageCoefficient (2-x-y+2*(k:ℝ))
  let D : ℕ → ℝ := fun k => matchedImageCoefficient (2-y+x+2*(k:ℝ))
  have hsum : (∑' k : ℕ, physicalImagePeriodCoefficient x y k) =
      (∑' k : ℕ, A k) + (∑' k : ℕ, B k) +
        (∑' k : ℕ, C k) + (∑' k : ℕ, D k) := by
    have hper (k : ℕ) :
        physicalImagePeriodCoefficient x y k = A k+B k+C k+D k := by
      simpa [A,B,C,D] using physicalImagePeriodCoefficient_eq_paths x y hx hxy hy k
    have hA' : Summable A := by simpa [A] using hA.1
    have hB' : Summable B := by simpa [B] using hB.1
    have hC' : Summable C := by
      have h := matchedImageCoefficient_path_summable (2-x-y)
        (by linarith [hy]) (by linarith [hx])
      simpa [C] using h.1
    have hD' : Summable D := by
      have h := matchedImageCoefficient_path_summable (2-y+x)
        (by positivity) (by linarith [hy])
      simpa [D] using h.1
    calc
      _ = ∑' k : ℕ, (A k+B k+C k+D k) := tsum_congr hper
      _ = _ := by
        rw [tsum_add hA' (hB'.add (hC'.add hD'))]
        rw [tsum_add hB' (hC'.add hD')]
        rw [tsum_add hC' hD']
        ring
  have hAD := matchedImageCoefficient_path_decomposition (y-x)
    (sub_pos.mpr hxy) (by linarith [hy])
  have hBC := matchedImageCoefficient_path_decomposition (x+y)
    (add_pos hx (by linarith [hxy])) (by linarith [hy])
  have hneg := imageSum_neg (y-x)
  unfold matchedContinuumImageKernel imageKernel
  rw [hsum, ← hAD, ← hBC, show x-y = -(y-x) by ring, hneg]
  ring

/-- Symmetric extension of the ordered-pair image limit to the full square. -/
def matchedPhysicalImageKernel (x y : ℝ) : ℝ :=
  if x<y then matchedContinuumImageKernel x y
  else if y<x then matchedContinuumImageKernel y x
  else imageKernel matchedKernelPrefactor x y

theorem matchedPhysicalImageKernel_eq_imageKernel (x y : ℝ)
    (hx0 : 0 < x) (hx1 : x < 1) (hy0 : 0 < y) (hy1 : y < 1) :
    matchedPhysicalImageKernel x y = imageKernel matchedKernelPrefactor x y := by
  by_cases hxy : x<y
  · simp [matchedPhysicalImageKernel,hxy,
      matchedContinuumImageKernel_eq_imageKernel x y hx0 hxy hy1]
  · by_cases hyx : y<x
    · have h := matchedContinuumImageKernel_eq_imageKernel y x hy0 hyx hx1
      have hs : imageKernel matchedKernelPrefactor y x =
          imageKernel matchedKernelPrefactor x y := by
        unfold imageKernel
        rw [show x-y=-(y-x) by ring, imageSum_neg, add_comm]
      simp [matchedPhysicalImageKernel,hxy,hyx]
      exact h.trans hs
    · have he : x=y := le_antisymm (le_of_not_gt hyx) (le_of_not_gt hxy)
      subst y
      simp [matchedPhysicalImageKernel]

theorem ae_ne_singleton_real (a : ℝ) :
    ∀ᵐ x ∂(volume : Measure ℝ), x ≠ a := by
  rw [ae_iff]
  have hset : {x : ℝ | ¬ x ≠ a} = ({a} : Set ℝ) := by
    ext x
    simp
  rw [hset]
  exact measure_singleton a

theorem ae_interior_of_restrict_Icc :
    ∀ᵐ y ∂(volume : Measure ℝ).restrict (Icc (0:ℝ) 1),
      y ∈ Ioo (0:ℝ) 1 := by
  filter_upwards [ (ae_ne_singleton_real 0).filter_mono ae_restrict_le,
    (ae_ne_singleton_real 1).filter_mono ae_restrict_le,
    ae_restrict_mem (μ := (volume : Measure ℝ))
      (s := Icc (0:ℝ) 1) measurableSet_Icc] with y h0 h1 hy
  exact ⟨lt_of_le_of_ne hy.1 (Ne.symm h0),
    lt_of_le_of_ne hy.2 h1⟩

theorem matchedSourceDensity_eq_explicit (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) :
    sourceDensity oddTemperature (matchedPhysicalImageKernel) x =
      sourceDensity oddTemperature (imageKernel matchedKernelPrefactor) x := by
  unfold sourceDensity
  apply setIntegral_congr_ae
  filter_upwards [ae_interior_of_restrict_Icc,
    (ae_ne_singleton_real x).filter_mono ae_restrict_le] with y hy hxy
  rw [matchedPhysicalImageKernel_eq_imageKernel x y hx.1 hx.2 hy.1 hy.2]

/-- The source marginal built from the actual continuum image limit
cannot be a positive constant almost everywhere. This is the precise
source-side obstruction needed in the final covariance contradiction. -/
theorem matchedSource_not_ae_positive_constant (k : ℝ) (hk : 0 < k) :
    ¬ (∀ᵐ z ∂volume.restrict (Ioo (0 : ℝ) 1),
      sourceDensity oddTemperature matchedPhysicalImageKernel z = k) := by
  have hb : 0 < matchedKernelPrefactor := by
    unfold matchedKernelPrefactor
    positivity
  have h := explicit_source_not_ae_positive_constant matchedKernelPrefactor k hb hk
  intro hae
  apply h
  filter_upwards [hae, ae_restrict_mem measurableSet_Ioo] with z hz hzi
  rw [matchedSourceDensity_eq_explicit z hzi] at hz
  exact hz

end
end PC631
