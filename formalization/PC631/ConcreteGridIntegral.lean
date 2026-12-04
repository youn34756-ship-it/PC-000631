import PC631.ConcreteGridEnergy
import PC631.GridDominatedLimit

/-! Dominated convergence on an actual ordered separated rectangle.
The exceptional reflection line is product-Lebesgue null, rather
than being removed as an additional physical assumption. -/

open Set Filter MeasureTheory
open scoped Topology

namespace PC631
noncomputable section

theorem rectangleMeasure_ae_off_reflection (a b c d : ℝ) :
    ∀ᵐ z ∂rectangleMeasure a b c d, z.1+z.2 ≠ 1 := by
  unfold rectangleMeasure
  have hm : MeasurableSet {z : ℝ × ℝ | z.1+z.2 ≠ 1} :=
    (isClosed_eq (continuous_fst.add continuous_snd) continuous_const).isOpen_compl.measurableSet
  apply (Measure.ae_prod_iff_ae_ae hm).2
  filter_upwards [] with x
  have hy : ∀ᵐ y ∂(volume : Measure ℝ).restrict (Ioo c d), y ≠ 1-x :=
    (ae_ne_singleton_real (1-x)).filter_mono ae_restrict_le
  filter_upwards [hy] with y hy
  intro h
  apply hy
  linarith

theorem sampledGridEnergyDensity_measurable (F : ℝ → ℝ) (N : ℕ) :
    Measurable (fun z : ℝ × ℝ => sampledGridEnergyDensity F N z.1 z.2) := by
  let A : ℕ → ℕ → ℕ → ℝ := fun n a b =>
    (n:ℝ)^2*Real.sqrt (n:ℝ)*concretePhysicalConductance (n-1) a b *
      (F ((a:ℝ)/(n:ℝ))-F ((b:ℝ)/(n:ℝ)))^2
  exact realCovarianceGrid_measurable A N

theorem conductanceFloor_sample_mem_Icc (N : ℕ) (x : ℝ)
    (hN : 0 < N) (hx : x ≤ 1) :
    (conductanceFloor N x:ℝ)/(N:ℝ) ∈ Icc (0:ℝ) 1 := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  refine ⟨by positivity, (div_le_one₀ hn).2 ?_⟩
  exact_mod_cast conductanceFloor_le N x hx

theorem sampledGridEnergyDensity_separated_upper (F : ℝ → ℝ) (B : ℝ)
    (hB : 0 ≤ B) (hFb : ∀ u ∈ Icc (0:ℝ) 1, |F u| ≤ B)
    (N : ℕ) (x y δ : ℝ) (hN : 0 < N) (hx : 0 ≤ x) (hy : y ≤ 1)
    (hδ : 0 < δ) (hsep : δ ≤ y-x) (hmesh : 4 ≤ (N:ℝ)*δ) :
    ‖sampledGridEnergyDensity F N x y‖ ≤
      (physicalConductanceUpperConstant / ((δ/2)^2*Real.sqrt (δ/2))) * (2*B)^2 := by
  let K := physicalConductanceUpperConstant / ((δ/2)^2*Real.sqrt (δ/2))
  have hK : 0 ≤ K := by
    dsimp [K]
    exact div_nonneg physicalConductanceUpperConstant_nonneg (by positivity)
  have hx1 : x ≤ 1 := by linarith
  have hu := hFb _ (conductanceFloor_sample_mem_Icc N x hN hx1)
  have hv := hFb _ (conductanceFloor_sample_mem_Icc N y hN hy)
  let u := F ((conductanceFloor N x:ℝ)/(N:ℝ))
  let v := F ((conductanceFloor N y:ℝ)/(N:ℝ))
  change |u| ≤ B at hu
  change |v| ≤ B at hv
  have habs : |u-v| ≤ 2*B := by
    have h1 := abs_le.mp hu
    have h2 := abs_le.mp hv
    exact abs_le.mpr ⟨by linarith [h1.1,h2.2], by linarith [h1.2,h2.1]⟩
  have hsq : (u-v)^2 ≤ (2*B)^2 := by
    have hh : |u-v|^2 ≤ (2*B)^2 := by gcongr
    simpa only [sq_abs] using hh
  have hg := scaledConductanceGrid_separated_upper N x y δ hN hx hy hδ hsep hmesh
  change scaledConductanceGrid N x y ≤ K at hg
  unfold sampledGridEnergyDensity
  change ‖scaledConductanceGrid N x y*(u-v)^2‖ ≤ K*(2*B)^2
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg
    (scaledConductanceGrid_nonneg N x y) (sq_nonneg _))]
  exact mul_le_mul hg hsq (sq_nonneg _) hK

/-- Full dominated convergence on any ordered rectangle of positive
separation inside (0,1)^2. The reflection line is handled a.e.
The bound B can be obtained from continuity on the compact interval. -/
theorem sampledGridEnergyDensity_rectangle_limit (F : ℝ → ℝ)
    (hF : Continuous F) (B : ℝ) (hB : 0 ≤ B)
    (hFb : ∀ u ∈ Icc (0:ℝ) 1, |F u| ≤ B)
    (a b c d δ : ℝ) (hδ : 0 < δ)
    (hrect : ∀ z ∈ rectangle a b c d,
      0 < z.1 ∧ z.2 < 1 ∧ δ ≤ z.2-z.1) :
    Tendsto (fun N : ℕ => ∫ z, sampledGridEnergyDensity F N z.1 z.2
        ∂rectangleMeasure a b c d) atTop
      (𝓝 (∫ z, imageKernel matchedKernelPrefactor z.1 z.2 *
        (F z.1-F z.2)^2 ∂rectangleMeasure a b c d)) := by
  let K := (physicalConductanceUpperConstant / ((δ/2)^2*Real.sqrt (δ/2))) * (2*B)^2
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => K)
  · filter_upwards [] with N
    exact (sampledGridEnergyDensity_measurable F N).aestronglyMeasurable
  · have hmesh : ∀ᶠ N : ℕ in atTop, 4/δ ≤ (N:ℝ) :=
      matchedScale_nat_tendsto.eventually (eventually_ge_atTop (4/δ))
    filter_upwards [eventually_gt_atTop (0:ℕ), hmesh] with N hN hm
    filter_upwards [rectangleMeasure_ae_mem a b c d] with z hz
    obtain ⟨hx,hy,hs⟩ := hrect z hz
    exact sampledGridEnergyDensity_separated_upper F B hB hFb N
      z.1 z.2 δ hN hx.le hy.le hδ hs ((div_le_iff₀ hδ).1 hm)
  · exact integrable_const K
  · filter_upwards [rectangleMeasure_ae_mem a b c d,
      rectangleMeasure_ae_off_reflection a b c d] with z hz hr
    obtain ⟨hx,hy,hs⟩ := hrect z hz
    have hxy : z.1 < z.2 := by linarith
    exact sampledGridEnergyDensity_limit F hF z.1 z.2 hx
      (hxy.trans hy) (hx.trans hxy) hy (ne_of_lt hxy) hr

end
end PC631
