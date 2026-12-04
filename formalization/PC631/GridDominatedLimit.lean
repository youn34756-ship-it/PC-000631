import PC631.GridBaire

/-!
# Local dominated convergence for the actual covariance grids

The irrational-coordinate restriction is not a replacement of the
physical grid by another model: rational coordinate lines are null for
the product Lebesgue measure. The Baire bound transfers to each
ambient rectangle in the relative interior. This yields convergence
against bounded measurable weights, without a global uniform bound.

The separate microscopic weak covariance limit and the cell-average
sampling error must still be established.
-/

open Set Filter MeasureTheory
open scoped Topology

namespace PC631
noncomputable section

def realCovarianceGrid (A : ℕ → ℕ → ℕ → ℝ) (N : ℕ) (z : ℝ × ℝ) : ℝ :=
  A N ⌊(N : ℝ)*z.1⌋₊ ⌊(N : ℝ)*z.2⌋₊

theorem realCovarianceGrid_measurable (A : ℕ → ℕ → ℕ → ℝ) (N : ℕ) :
    Measurable (realCovarianceGrid A N) := by
  have h1 : Measurable (fun z : ℝ × ℝ => ⌊(N : ℝ)*z.1⌋₊) :=
    Nat.measurable_floor.comp (measurable_const.mul measurable_fst)
  have h2 : Measurable (fun z : ℝ × ℝ => ⌊(N : ℝ)*z.2⌋₊) :=
    Nat.measurable_floor.comp (measurable_const.mul measurable_snd)
  exact (measurable_of_countable (fun ij : ℕ × ℕ => A N ij.1 ij.2)).comp
    (h1.prodMk h2)

theorem realCovarianceGrid_restrict (A : ℕ → ℕ → ℕ → ℝ) (N : ℕ)
    (z : IrrInteriorPair) :
    realCovarianceGrid A N (interiorPairPoint z) = covarianceGrid A N z := rfl

/-- Countably many rational coordinates have zero Lebesgue measure. -/
theorem ae_irrational_real : ∀ᵐ x ∂(volume : Measure ℝ), Irrational x := by
  rw [ae_iff]
  have hset : {x : ℝ | ¬ Irrational x} = ⋃ q : ℚ, ({(q : ℝ)} : Set ℝ) := by
    ext x
    simp [Irrational, eq_comm]
  rw [hset]
  exact measure_iUnion_null (fun q : ℚ => measure_singleton (q : ℝ))

def rectangle (a b c d : ℝ) : Set (ℝ × ℝ) :=
  Ioo a b ×ˢ Ioo c d

def rectangleMeasure (a b c d : ℝ) : Measure (ℝ × ℝ) :=
  (volume.restrict (Ioo a b)).prod (volume.restrict (Ioo c d))

instance rectangleMeasure_finite (a b c d : ℝ) :
    IsFiniteMeasure (rectangleMeasure a b c d) := by
  unfold rectangleMeasure
  infer_instance

theorem rectangleMeasure_ae_mem (a b c d : ℝ) :
    ∀ᵐ z ∂rectangleMeasure a b c d, z ∈ rectangle a b c d := by
  unfold rectangleMeasure
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_Ioo.prod measurableSet_Ioo)).2
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ))
    (s := Ioo a b) measurableSet_Ioo] with x hx
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ))
    (s := Ioo c d) measurableSet_Ioo] with y hy
  exact ⟨hx, hy⟩

theorem rectangleMeasure_ae_irr (a b c d : ℝ) :
    ∀ᵐ z ∂rectangleMeasure a b c d, Irrational z.1 ∧ Irrational z.2 := by
  unfold rectangleMeasure
  apply (Measure.ae_prod_iff_ae_ae (show MeasurableSet irrPairSet from
    irrPairSet_gdelta.measurableSet)).2
  have h1 : ∀ᵐ x ∂(volume : Measure ℝ).restrict (Ioo a b), Irrational x :=
    ae_irrational_real.filter_mono ae_restrict_le
  have h2 : ∀ᵐ y ∂(volume : Measure ℝ).restrict (Ioo c d), Irrational y :=
    ae_irrational_real.filter_mono ae_restrict_le
  filter_upwards [h1] with x hx
  filter_upwards [h2] with y hy
  exact ⟨hx, hy⟩

def realOffDiagonalInterior : Set (ℝ × ℝ) :=
  {z | z.1 ∈ Ioo (0 : ℝ) 1 ∧ z.2 ∈ Ioo (0 : ℝ) 1 ∧ z.1 ≠ z.2}

theorem realOffDiagonalInterior_open : IsOpen realOffDiagonalInterior :=
  (isOpen_Ioo.preimage continuous_fst).inter
    ((isOpen_Ioo.preimage continuous_snd).inter
      (isClosed_eq continuous_fst continuous_snd).isOpen_compl)

/-- Lift a point in the real off-diagonal square with irrational
coordinates to the relative Baire domain. -/
def liftInteriorPair (z : ℝ × ℝ) (hi : Irrational z.1 ∧ Irrational z.2)
    (hd : z ∈ realOffDiagonalInterior) : IrrInteriorPair :=
  ⟨⟨z, hi⟩, hd⟩

theorem liftInteriorPair_point (z : ℝ × ℝ) (hi : Irrational z.1 ∧ Irrational z.2)
    (hd : z ∈ realOffDiagonalInterior) :
    interiorPairPoint (liftInteriorPair z hi hd) = z := rfl

/-- Each relatively open patch is the inverse image of an ambient
open set. The two nested subtype topologies introduce no extra
continuity or geometric assumption. -/
theorem interiorPair_open_lift (V : Set IrrInteriorPair) (hV : IsOpen V) :
    ∃ U : Set (ℝ × ℝ), IsOpen U ∧ interiorPairPoint ⁻¹' U = V := by
  obtain ⟨W, hW, hWV⟩ := isOpen_induced_iff.mp hV
  obtain ⟨U, hU, hUW⟩ := isOpen_induced_iff.mp hW
  refine ⟨U, hU, ?_⟩
  rw [← hWV, ← hUW]
  rfl

/-- From any common-bound interior, obtain an actual ambient open
neighborhood inside the physical off-diagonal square, with the
uniform bound at every irrational-coordinate point in it. -/
theorem commonBound_ambient_patch (A : ℕ → ℕ → ℕ → ℝ) (s : ℕ → ℕ)
    (m : ℕ) (z : IrrInteriorPair)
    (hz : z ∈ interior (commonBoundSet (fun n => covarianceGrid A (s n)) m)) :
    ∃ U : Set (ℝ × ℝ), IsOpen U ∧ interiorPairPoint z ∈ U ∧
      U ⊆ realOffDiagonalInterior ∧
      ∀ w ∈ U, Irrational w.1 → Irrational w.2 →
        ∀ n, |realCovarianceGrid A (s n) w| ≤ (m : ℝ) := by
  obtain ⟨V, hV, hv⟩ := interiorPair_open_lift _ isOpen_interior
  let U := V ∩ realOffDiagonalInterior
  have hzV : interiorPairPoint z ∈ V := by
    change z ∈ interiorPairPoint ⁻¹' V
    rw [hv]
    exact hz
  refine ⟨U, hV.inter realOffDiagonalInterior_open,
    ⟨hzV, z.2⟩, inter_subset_right, ?_⟩
  intro w hw h1 h2 n
  let q := liftInteriorPair w ⟨h1,h2⟩ hw.2
  have hq : q ∈ interior (commonBoundSet (fun n => covarianceGrid A (s n)) m) := by
    rw [← hv]
    exact hw.1
  exact bound_on_commonBound_interior (fun n => covarianceGrid A (s n)) m q hq n

/-- The actual subsequence, rather than merely a full-sequence
simplification, has a dense union of common-bound interiors. -/
theorem covarianceSubsequence_dense_local_bound (A : ℕ → ℕ → ℕ → ℝ)
    (s : ℕ → ℕ) (g : IrrInteriorPair → ℝ)
    (hlim : ∀ z, Tendsto (fun n => covarianceGrid A (s n) z) atTop (𝓝 (g z))) :
    Dense (⋃ m : ℕ, interior (commonBoundSet (fun n => covarianceGrid A (s n)) m)) := by
  letI : BaireSpace IrrInteriorPair := irrInteriorPair_baire
  exact dense_commonBound_interiors (fun n => covarianceGrid A (s n)) g
    (fun n => covarianceGrid_continuous A (s n)) hlim

/-- Local convergence of the physical grids against an arbitrary
bounded measurable test weight on an ambient rectangle.
The almost-everywhere bound is a consequence of the irrational-grid
bound, not an assumption of global uniform boundedness. -/
theorem rectangle_grid_integral_limit (A : ℕ → ℕ → ℕ → ℝ) (s : ℕ → ℕ)
    (G w : ℝ × ℝ → ℝ) (a b c d C : ℝ) (m : ℕ)
    (hC : 0 ≤ C) (hw : Measurable w)
    (hwb : ∀ z ∈ rectangle a b c d, |w z| ≤ C)
    (hrect : rectangle a b c d ⊆ realOffDiagonalInterior)
    (hbound : ∀ z ∈ rectangle a b c d, Irrational z.1 → Irrational z.2 →
      ∀ n, |realCovarianceGrid A (s n) z| ≤ (m : ℝ))
    (hlim : ∀ z ∈ realOffDiagonalInterior, Irrational z.1 → Irrational z.2 →
      Tendsto (fun n => realCovarianceGrid A (s n) z) atTop (𝓝 (G z))) :
    Tendsto (fun n => ∫ z, w z * realCovarianceGrid A (s n) z
      ∂rectangleMeasure a b c d) atTop
      (𝓝 (∫ z, w z * G z ∂rectangleMeasure a b c d)) := by
  apply tendsto_integral_of_dominated_convergence (fun _ => C * (m : ℝ))
  · intro n
    exact (hw.mul (realCovarianceGrid_measurable A (s n))).aestronglyMeasurable
  · exact integrable_const _
  · intro n
    filter_upwards [rectangleMeasure_ae_mem a b c d,
      rectangleMeasure_ae_irr a b c d] with z hz hi
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hwb z hz) (hbound z hz hi.1 hi.2 n)
      (abs_nonneg _) hC
  · filter_upwards [rectangleMeasure_ae_mem a b c d,
      rectangleMeasure_ae_irr a b c d] with z hz hi
    exact tendsto_const_nhds.mul (hlim z (hrect hz) hi.1 hi.2)

/-- On each Baire rectangle the weak limit and the conjectured
pointwise limit must give the same tested integral. The weak-limit
hypothesis here is an explicit remaining microscopic obligation. -/
theorem rectangle_grid_test_identification (A : ℕ → ℕ → ℕ → ℝ) (s : ℕ → ℕ)
    (G K w : ℝ × ℝ → ℝ) (a b c d C : ℝ) (m : ℕ)
    (hC : 0 ≤ C) (hw : Measurable w)
    (hwb : ∀ z ∈ rectangle a b c d, |w z| ≤ C)
    (hrect : rectangle a b c d ⊆ realOffDiagonalInterior)
    (hbound : ∀ z ∈ rectangle a b c d, Irrational z.1 → Irrational z.2 →
      ∀ n, |realCovarianceGrid A (s n) z| ≤ (m : ℝ))
    (hlim : ∀ z ∈ realOffDiagonalInterior, Irrational z.1 → Irrational z.2 →
      Tendsto (fun n => realCovarianceGrid A (s n) z) atTop (𝓝 (G z)))
    (hweak : Tendsto (fun n => ∫ z, w z * realCovarianceGrid A (s n) z
      ∂rectangleMeasure a b c d) atTop
      (𝓝 (∫ z, w z * K z ∂rectangleMeasure a b c d))) :
    (∫ z, w z * G z ∂rectangleMeasure a b c d) =
      ∫ z, w z * K z ∂rectangleMeasure a b c d :=
  tendsto_nhds_unique
    (rectangle_grid_integral_limit A s G w a b c d C m
      hC hw hwb hrect hbound hlim) hweak

end
end PC631
