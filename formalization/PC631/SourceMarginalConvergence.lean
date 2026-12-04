import PC631.ConcreteGridLiminf
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Strong convergence and exact marginal of a nonnegative grid energy

The elementary Scheffe argument uses min(f_n,f) as a common
dominated integrand. In particular, pointwise convergence plus
total mass convergence of the actual grid densities implies L1
convergence, and the marginal inherits that convergence. No
uniform pointwise bound at the singular diagonal is needed.
-/

open MeasureTheory Filter Set
open scoped Topology ENNReal BigOperators

namespace PC631
noncomputable section

theorem pc631_nonnegative_scheffe {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (A : ℕ → X → ℝ) (a : X → ℝ)
    (hAm : ∀ n,Measurable (A n)) (ham : Measurable a)
    (hAi : ∀ n,Integrable (A n) μ) (hai : Integrable a μ)
    (hAn : ∀ n x,0≤A n x) (han : ∀ x,0≤a x)
    (hpt : ∀ᵐ x ∂μ,Tendsto (fun n => A n x) atTop (𝓝 (a x)))
    (hmass : Tendsto (fun n => ∫ x,A n x ∂μ) atTop (𝓝 (∫ x,a x ∂μ))) :
    Tendsto (fun n => ∫ x,|A n x-a x| ∂μ) atTop (𝓝 0) := by
  let B : ℕ → X → ℝ := fun n x => min (A n x) (a x)
  have hBm (n : ℕ) : Measurable (B n) := (hAm n).min ham
  have hBn (n : ℕ) (x : X) : 0≤B n x := le_min (hAn n x) (han x)
  have hbound (n : ℕ) (x : X) : ‖B n x‖≤a x := by
    rw [Real.norm_eq_abs,abs_of_nonneg (hBn n x)]
    exact min_le_right _ _
  have hBi (n : ℕ) : Integrable (B n) μ :=
    hai.mono' (hBm n).aestronglyMeasurable (ae_of_all _ (hbound n))
  have hBlim : Tendsto (fun n => ∫ x,B n x ∂μ) atTop (𝓝 (∫ x,a x ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence a
    · exact Eventually.of_forall (fun n => (hBm n).aestronglyMeasurable)
    · exact Eventually.of_forall (fun n => ae_of_all _ (hbound n))
    · exact hai
    · filter_upwards [hpt] with x hx
      simpa only [min_self] using hx.min (tendsto_const_nhds (x := a x))
  have hident (n : ℕ) : (∫ x,|A n x-a x| ∂μ) =
      (∫ x,A n x ∂μ)+(∫ x,a x ∂μ)-2*(∫ x,B n x ∂μ) := by
    have he (x : X) : |A n x-a x|=A n x+a x-2*B n x := by
      rcases le_total (A n x) (a x) with h | h
      · dsimp only [B]
        rw [min_eq_left h,abs_of_nonpos (sub_nonpos.mpr h)]
        ring
      · dsimp only [B]
        rw [min_eq_right h,abs_of_nonneg (sub_nonneg.mpr h)]
        ring
    simp_rw [he]
    have hsum : Integrable (fun x => A n x+a x) μ := (hAi n).add hai
    have htwo : Integrable (fun x => 2*B n x) μ := (hBi n).const_mul 2
    rw [integral_sub hsum htwo,integral_add (hAi n) hai,integral_const_mul]
  have h := (hmass.add (tendsto_const_nhds (x := (∫ x,a x ∂μ)))).sub
    ((tendsto_const_nhds (x := (2:ℝ))).mul hBlim)
  have hz : (∫ x,a x ∂μ)+(∫ x,a x ∂μ)-2*(∫ x,a x ∂μ)=0 := by ring
  rw [hz] at h
  apply Tendsto.congr' _ h
  exact Eventually.of_forall (fun n => (hident n).symm)

theorem conductanceCell_restricted_real_mass (N a : ℕ) (hN : 0<N) (ha : a<N) :
    ((volume : Measure ℝ).restrict (Ioo (0:ℝ) 1)).real (conductanceCell N a)=1/(N:ℝ) := by
  rw [measureReal_def,conductanceCell_restricted_mass N a hN ha,
    ENNReal.toReal_ofReal (by positivity : 0≤1/(N:ℝ))]

/-- One-dimensional floor integration with the exact mesh factor. -/
theorem floorGridRow_integrable (N : ℕ) (A : ℕ → ℝ) (hN : 0<N) :
    IntegrableOn (fun y => A (conductanceFloor N y)) (Ioo (0:ℝ) 1) := by
  let μ : Measure ℝ := volume.restrict (Ioo (0:ℝ) 1)
  let C : ℕ → ℝ → ℝ := fun b => (conductanceCell N b).indicator (fun _ => A b)
  have hC (b : ℕ) : Integrable (C b) μ :=
    (integrable_const _).indicator (conductanceCell_measurable N b)
  have hAe : (fun y => A (conductanceFloor N y)) =ᵐ[μ]
      (fun y => ∑ b ∈ Finset.range N,C b y) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    let b := conductanceFloor N y
    have hb : b∈Finset.range N :=
      Finset.mem_range.mpr (conductanceFloor_lt_mesh N y hN hy.1.le hy.2)
    have hmem : y∈conductanceCell N b :=
      (conductanceFloor_mem_cell_iff N b y hN hy.1.le).1 rfl
    rw [Finset.sum_eq_single b]
    · exact (Set.indicator_of_mem hmem (fun _ => A b)).symm
    · intro k hk hkb
      apply Set.indicator_of_notMem
      intro hyk
      have he := (conductanceFloor_mem_cell_iff N k y hN hy.1.le).2 hyk
      exact hkb he.symm
    · intro h
      exact (h hb).elim
  exact (integrable_finsetSum (Finset.range N) (fun b _ => hC b)).congr hAe.symm

theorem floorGridRow_integral (N : ℕ) (A : ℕ → ℝ) (hN : 0<N) :
    (∫ y in Ioo (0:ℝ) 1,A (conductanceFloor N y))=
      (1/(N:ℝ))*∑ b ∈ Finset.range N,A b := by
  let μ : Measure ℝ := volume.restrict (Ioo (0:ℝ) 1)
  let C : ℕ → ℝ → ℝ := fun b => (conductanceCell N b).indicator (fun _ => A b)
  have hC (b : ℕ) : Integrable (C b) μ :=
    (integrable_const _).indicator (conductanceCell_measurable N b)
  have hAe : (fun y => A (conductanceFloor N y)) =ᵐ[μ]
      (fun y => ∑ b ∈ Finset.range N,C b y) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    let b := conductanceFloor N y
    have hb : b∈Finset.range N :=
      Finset.mem_range.mpr (conductanceFloor_lt_mesh N y hN hy.1.le hy.2)
    have hmem : y∈conductanceCell N b :=
      (conductanceFloor_mem_cell_iff N b y hN hy.1.le).1 rfl
    rw [Finset.sum_eq_single b]
    · exact (Set.indicator_of_mem hmem (fun _ => A b)).symm
    · intro k hk hkb
      apply Set.indicator_of_notMem
      intro hyk
      have he := (conductanceFloor_mem_cell_iff N k y hN hy.1.le).2 hyk
      exact hkb he.symm
    · intro h
      exact (h hb).elim
  change (∫ y,A (conductanceFloor N y) ∂μ)=_
  rw [integral_congr_ae hAe,integral_finsetSum _ (fun b _ => hC b),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b hb
  unfold C
  rw [integral_indicator_const _ (conductanceCell_measurable N b),
    conductanceCell_restricted_real_mass N b hN (Finset.mem_range.mp hb),smul_eq_mul]

def physicalInteriorRowDensity (N : ℕ) (f : ℕ → ℝ) (x : ℝ) : ℝ :=
  (N:ℝ)*Real.sqrt (N:ℝ)*
    ∑ b ∈ Finset.range N,concreteEdgeEnergy N f (conductanceFloor N x) b

theorem actualFloorEnergy_marginal_eq (N : ℕ) (f : ℕ → ℝ) (hN : 0<N) (x : ℝ) :
    (∫ y in Ioo (0:ℝ) 1,actualFloorEnergyDensity N f (x,y))=
      physicalInteriorRowDensity N f x := by
  have hn : (N:ℝ)≠0 := by exact_mod_cast hN.ne'
  unfold actualFloorEnergyDensity physicalInteriorRowDensity
  rw [integral_const_mul,floorGridRow_integral N (concreteEdgeEnergy N f (conductanceFloor N x)) hN]
  field_simp <;> ring

def physicalFullRowDensity (N : ℕ) (f : ℕ → ℝ) (x : ℝ) : ℝ :=
  (N:ℝ)*Real.sqrt (N:ℝ)*
    ∑ b ∈ Finset.range (N+1),concreteEdgeEnergy N f (conductanceFloor N x) b

theorem concreteEdgeEnergy_nonneg (N : ℕ) (f : ℕ → ℝ) (a b : ℕ) :
    0≤concreteEdgeEnergy N f a b :=
  mul_nonneg (concretePhysicalConductance_nonneg _ _ _) (sq_nonneg _)

theorem physicalFullRowDensity_sub_interior (N : ℕ) (f : ℕ → ℝ) (x : ℝ) :
    physicalFullRowDensity N f x-physicalInteriorRowDensity N f x =
      (N:ℝ)*Real.sqrt (N:ℝ)*concreteEdgeEnergy N f (conductanceFloor N x) N := by
  unfold physicalFullRowDensity physicalInteriorRowDensity
  rw [Finset.sum_range_succ]
  ring

theorem physicalFullRowDensity_error_integral (N : ℕ) (f : ℕ → ℝ) (hN : 0<N) :
    (∫ x in Ioo (0:ℝ) 1,|physicalFullRowDensity N f x-physicalInteriorRowDensity N f x|)=
      Real.sqrt (N:ℝ)*(∑ a ∈ Finset.range N,concreteEdgeEnergy N f a N) := by
  have hn : (N:ℝ)≠0 := by exact_mod_cast hN.ne'
  simp_rw [physicalFullRowDensity_sub_interior,
    abs_of_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _))
      (concreteEdgeEnergy_nonneg _ _ _ _))]
  rw [integral_const_mul,floorGridRow_integral N (fun a => concreteEdgeEnergy N f a N) hN]
  field_simp <;> ring

/-- Projection onto the first coordinate contracts the L1 distance. -/
theorem pc631_marginal_L1_contract {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [SFinite μ] [SFinite ν]
    (f g : X × Y → ℝ) (hf : Integrable f (μ.prod ν)) (hg : Integrable g (μ.prod ν)) :
    (∫ x,|(∫ y,f (x,y) ∂ν)-(∫ y,g (x,y) ∂ν)| ∂μ) ≤
      ∫ z,|f z-g z| ∂(μ.prod ν) := by
  have hfg : Integrable (fun z => f z-g z) (μ.prod ν) := hf.sub hg
  have hfi := (integrable_prod_iff hf.aestronglyMeasurable).1 hf
  have hgi := (integrable_prod_iff hg.aestronglyMeasurable).1 hg
  rw [integral_prod _ hfg.abs]
  apply integral_mono_ae (hf.integral_prod_left.sub hg.integral_prod_left).abs
    hfg.abs.integral_prod_left
  filter_upwards [hfi.1,hgi.1] with x hx hgx
  change |(∫ y,f (x,y) ∂ν)-(∫ y,g (x,y) ∂ν)|≤∫ y,|f (x,y)-g (x,y)| ∂ν
  rw [← integral_sub hx hgx]
  simpa only [Real.norm_eq_abs] using
    (norm_integral_le_integral_norm (μ := ν) (fun y => f (x,y)-g (x,y)))

/-- Concrete convergence of the interior row density follows from
the converging masses and the already established pointwise limit
of the real physical floor energy. -/
theorem physicalInteriorRowDensity_L1_limit
    (M : ℕ → ℕ) (F : ℕ → ℕ → ℝ) (u : ℝ → ℝ)
    (hpos : ∀ n,0<M n) (hM : Tendsto M atTop atTop)
    (hF : ∀ x ∈ Ioo (0:ℝ) 1,
      Tendsto (fun n => F n (conductanceFloor (M n) x)) atTop (𝓝 (u x)))
    (ha : Measurable (fun z : ℝ × ℝ => imageKernel matchedKernelPrefactor z.1 z.2*(u z.1-u z.2)^2))
    (hi : Integrable (fun z : ℝ × ℝ => imageKernel matchedKernelPrefactor z.1 z.2*(u z.1-u z.2)^2)
      (rectangleMeasure 0 1 0 1))
    (hmass : Tendsto (fun n => ∫ z,actualFloorEnergyDensity (M n) (F n) z ∂rectangleMeasure 0 1 0 1)
      atTop (𝓝 (∫ z,imageKernel matchedKernelPrefactor z.1 z.2*(u z.1-u z.2)^2
        ∂rectangleMeasure 0 1 0 1))) :
    Tendsto (fun n => ∫ x in Ioo (0:ℝ) 1,
      |physicalInteriorRowDensity (M n) (F n) x-
        (∫ y in Ioo (0:ℝ) 1,imageKernel matchedKernelPrefactor x y*(u x-u y)^2)|)
      atTop (𝓝 0) := by
  let μ : Measure ℝ := volume.restrict (Ioo (0:ℝ) 1)
  let a : ℝ × ℝ → ℝ := fun z => imageKernel matchedKernelPrefactor z.1 z.2*(u z.1-u z.2)^2
  let A : ℕ → ℝ × ℝ → ℝ := fun n => actualFloorEnergyDensity (M n) (F n)
  have hAi (n : ℕ) : Integrable (A n) (μ.prod μ) :=
    actualFloorEnergyDensity_integrable (M n) (F n) (hpos n)
  have hpt : ∀ᵐ z ∂(μ.prod μ),Tendsto (fun n => A n z) atTop (𝓝 (a z)) := by
    change ∀ᵐ z ∂rectangleMeasure 0 1 0 1,Tendsto (fun n => A n z) atTop (𝓝 (a z))
    filter_upwards [rectangleMeasure_ae_mem 0 1 0 1,rectangleMeasure_ae_off_diagonal 0 1 0 1,
      rectangleMeasure_ae_off_reflection 0 1 0 1] with z hz hd hr
    exact actualFloorEnergyDensity_limit_profile M F u hM hF z hz hd hr
  have hA := pc631_nonnegative_scheffe (μ.prod μ) A a
    (fun n => actualFloorEnergyDensity_measurable (M n) (F n)) ha hAi hi
    (fun n => actualFloorEnergyDensity_nonneg (M n) (F n))
    (fun z => mul_nonneg (imageKernel_nonneg _ _ _ (by unfold matchedKernelPrefactor; positivity))
      (sq_nonneg _)) hpt hmass
  apply squeeze_zero (fun n => integral_nonneg (fun x => abs_nonneg _)) _ hA
  intro n
  have h := pc631_marginal_L1_contract μ μ (A n) a (hAi n) hi
  change (∫ x,|(∫ y,actualFloorEnergyDensity (M n) (F n) (x,y) ∂μ)-
    (∫ y,a (x,y) ∂μ)| ∂μ)≤_ at h
  have he (x : ℝ) : (∫ y,actualFloorEnergyDensity (M n) (F n) (x,y) ∂μ)=
      physicalInteriorRowDensity (M n) (F n) x :=
    actualFloorEnergy_marginal_eq (M n) (F n) (hpos n) x
  simp_rw [he] at h
  exact h

end
end PC631
