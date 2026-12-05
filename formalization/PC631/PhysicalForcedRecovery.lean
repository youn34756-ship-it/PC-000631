import PC631.ConcreteForcedVariational
import PC631.FoldedCorrectedEnergy
import PC631.OfficialSpectralNormalization

/-! Extend the forced continuum variational comparison from Lipschitz
competitors to every finite-energy zero-boundary continuous profile.
The recovery profiles are the explicit endpoint-corrected Fourier
truncations, not a new form-density assumption. -/

open MeasureTheory Filter Set
open scoped Topology ENNReal BigOperators

namespace PC631
noncomputable section

theorem foldedCorrectedTruncation_lipschitz_exists
    (u : BoundedContinuousFunction PC631UnitInterval ℝ) (N : ℕ) :
    ∃ L : NNReal,LipschitzWith L (foldedCorrectedTruncation u N) := by
  let A := foldedTruncationLipConstant u N
  let d := correctedFirstMode u N
  let L : NNReal := ⟨A + |d| * Real.pi,
    add_nonneg (foldedTruncationLipConstant_nonneg u N)
      (mul_nonneg (abs_nonneg _) Real.pi_pos.le)⟩
  refine ⟨L,LipschitzWith.of_dist_le_mul ?_⟩
  intro x y
  let p := foldedSpectralTruncation u N
  have hp := (foldedSpectralTruncation_lipschitz u N).dist_le_mul x y
  change dist (p x) (p y)≤A*dist x y at hp
  rw [Real.dist_eq,Real.dist_eq] at hp
  have hc := Real.abs_cos_sub_cos_le (Real.pi*x) (Real.pi*y)
  rw [show Real.pi*x-Real.pi*y=Real.pi*(x-y) by ring,abs_mul,
    abs_of_nonneg Real.pi_pos.le] at hc
  have hd : |d*(Real.cos (Real.pi*x)-Real.cos (Real.pi*y))|≤
      (|d| * Real.pi) * |x-y| := by
    rw [abs_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left hc (abs_nonneg d)
  rw [Real.dist_eq,Real.dist_eq]
  change |foldedCorrectedTruncation u N x-foldedCorrectedTruncation u N y|≤
    (A + |d| * Real.pi)*|x-y|
  have he : foldedCorrectedTruncation u N x-foldedCorrectedTruncation u N y=
      (p x-p y)-d*(Real.cos (Real.pi*x)-Real.cos (Real.pi*y)) := by
    unfold foldedCorrectedTruncation
    dsimp only [p,d,correctedFirstMode]
    ring
  rw [he]
  calc
    _ ≤ |p x-p y|+|d*(Real.cos (Real.pi*x)-Real.cos (Real.pi*y))| := by
      simpa only [sub_zero,zero_sub,abs_neg] using
        abs_sub_le (p x-p y) 0 (d*(Real.cos (Real.pi*x)-Real.cos (Real.pi*y)))
    _ ≤ A*|x-y|+(|d| * Real.pi) * |x-y| := add_le_add hp hd
    _ = _ := by ring

/-- Any real representative agreeing on the closed interval has
Bochner energy no larger than the real finite physical energy. -/
theorem physicalRepresentative_integral_le
    (u : BoundedContinuousFunction PC631UnitInterval ℝ) (v : ℝ → ℝ)
    (hv : ∀ x : PC631UnitInterval,v x.val=u x)
    (hE : physicalIntervalEnergy u≠ ∞) :
    (∫ z, imageKernel matchedKernelPrefactor z.1 z.2*(v z.1-v z.2)^2
      ∂rectangleMeasure 0 1 0 1)≤(physicalIntervalEnergy u).toReal := by
  let μ := rectangleMeasure 0 1 0 1
  let F : ℝ × ℝ → ℝ := fun z =>
    imageKernel matchedKernelPrefactor z.1 z.2*(v z.1-v z.2)^2
  have he : (∫⁻ z,ENNReal.ofReal (F z) ∂μ)=physicalIntervalEnergy u := by
    unfold physicalIntervalEnergy
    apply lintegral_congr_ae
    filter_upwards [rectangleMeasure_ae_mem 0 1 0 1] with z hz
    let x : PC631UnitInterval := ⟨z.1,⟨hz.1.1.le,hz.1.2.le⟩⟩
    let y : PC631UnitInterval := ⟨z.2,⟨hz.2.1.le,hz.2.2.le⟩⟩
    have hx : unitIntervalProfileExtension u z.1=u x :=
      unitIntervalProfileExtension_apply u x
    have hy : unitIntervalProfileExtension u z.2=u y :=
      unitIntervalProfileExtension_apply u y
    change ENNReal.ofReal (imageKernel matchedKernelPrefactor z.1 z.2*
      (v z.1-v z.2)^2)=_
    rw [hx,hy,show v z.1=u x from hv x,show v z.2=u y from hv y]
  change (∫ z,F z ∂μ)≤_
  have hn (z : ℝ × ℝ) : 0≤F z :=
    mul_nonneg (imageKernel_nonneg _ _ _ (by unfold matchedKernelPrefactor; positivity))
      (sq_nonneg _)
  by_cases hI : Integrable F μ
  · have h := (ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ hn)).trans he
    have hr := congrArg ENNReal.toReal h
    rw [ENNReal.toReal_ofReal (integral_nonneg hn)] at hr
    exact hr.le
  · rw [integral_undef hI]
    exact ENNReal.toReal_nonneg

theorem foldedCorrectedProfile_finite (u : BoundedContinuousFunction PC631UnitInterval ℝ)
    (N : ℕ) (hN : 0<N) :
    physicalIntervalEnergy (foldedCorrectedProfile u N)≠ ∞ := by
  rw [physicalIntervalEnergy_eq_ofReal _ (foldedCorrectedProfile_mode_summable u N hN)]
  exact ENNReal.ofReal_ne_top

theorem foldedCorrected_forcing_limit
    (v : BoundedContinuousFunction PC631UnitInterval ℝ) (h : ℝ → ℝ) (B : ℝ)
    (hh : Continuous h) (hB : 0≤B)
    (hb : ∀ x∈Icc (0:ℝ) 1,|h x|≤B)
    (hE : physicalIntervalEnergy v≠ ∞) (h0 : v gridUnitZero=0) (h1 : v gridUnitOne=0) :
    Tendsto (fun N : ℕ => ∫ x in Ioo (0:ℝ) 1,h x*foldedCorrectedTruncation v N x)
      atTop (𝓝 (∫ x in Ioo (0:ℝ) 1,h x*unitIntervalProfileExtension v x)) := by
  have hU := foldedCorrectedTruncation_uniform v (physicalIntervalEnergy_finite_circle v hE) h0 h1
  apply tendsto_integral_filter_of_dominated_convergence (fun _ : ℝ => B*(‖v‖+1))
  · filter_upwards [] with N
    obtain ⟨L,hL⟩ := foldedCorrectedTruncation_lipschitz_exists v N
    exact (hh.mul hL.continuous).aestronglyMeasurable
  · filter_upwards [Metric.tendstoUniformly_iff.1 hU 1 zero_lt_one] with N hN
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo] with x hx
    let a : PC631UnitInterval := ⟨x,⟨hx.1.le,hx.2.le⟩⟩
    have hd := hN a
    change dist (v a) (foldedCorrectedTruncation v N x)<1 at hd
    rw [Real.dist_eq,abs_sub_comm] at hd
    have hv : |v a|≤‖v‖ := by simpa only [Real.norm_eq_abs] using v.norm_coe_le_norm a
    have ht : |foldedCorrectedTruncation v N x|≤‖v‖+1 := by
      calc
        _ = |(foldedCorrectedTruncation v N x-v a)+v a| := by rw [sub_add_cancel]
        _ ≤ _ := abs_add_le _ _
        _ ≤ _ := by linarith only [hd,hv]
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul (hb x a.property) ht (abs_nonneg _) hB
  · exact integrable_const _
  · filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo] with x hx
    let a : PC631UnitInterval := ⟨x,⟨hx.1.le,hx.2.le⟩⟩
    have ht := hU.tendsto_at a
    rw [show unitIntervalProfileExtension v x=v a from unitIntervalProfileExtension_apply v a]
    exact (tendsto_const_nhds (x := h x)).mul ht

def physicalForcedFunctional (h : ℝ → ℝ)
    (u : BoundedContinuousFunction PC631UnitInterval ℝ) : ℝ :=
  (physicalIntervalEnergy u).toReal-4*(∫ x in Ioo (0:ℝ) 1,h x*unitIntervalProfileExtension u x)

/-- The factor four is inherited from the directed double-integral
energy and the exact finite Poisson normalization. -/
theorem physicalForced_all_finite_competitors
    (h : ℝ → ℝ) (B : ℝ) (hh : Continuous h) (hB : 0≤B)
    (hb : ∀ x∈Icc (0:ℝ) 1,|h x|≤B)
    (u v : BoundedContinuousFunction PC631UnitInterval ℝ)
    (hu : physicalIntervalEnergy u≠ ∞) (hv : physicalIntervalEnergy v≠ ∞)
    (hv0 : v gridUnitZero=0) (hv1 : v gridUnitOne=0)
    (hcomp : ∀ (w : ℝ → ℝ) (L : NNReal),LipschitzWith L w → w 0=0 → w 1=0 →
      0≤(∫ z, imageKernel matchedKernelPrefactor z.1 z.2*(w z.1-w z.2)^2 ∂rectangleMeasure 0 1 0 1)+
        4*((∫ x in Ioo (0:ℝ) 1,h x*unitIntervalProfileExtension u x)-
          ∫ x in Ioo (0:ℝ) 1,h x*w x) ∧
      physicalIntervalEnergy u≤ENNReal.ofReal
        ((∫ z, imageKernel matchedKernelPrefactor z.1 z.2*(w z.1-w z.2)^2 ∂rectangleMeasure 0 1 0 1)+
        4*((∫ x in Ioo (0:ℝ) 1,h x*unitIntervalProfileExtension u x)-
          ∫ x in Ioo (0:ℝ) 1,h x*w x))) :
    physicalForcedFunctional h u≤physicalForcedFunctional h v := by
  let A := ∫ x in Ioo (0:ℝ) 1,h x*unitIntervalProfileExtension u x
  let D := ∫ x in Ioo (0:ℝ) 1,h x*unitIntervalProfileExtension v x
  let G : ℕ → ℝ := fun N =>
    (physicalIntervalEnergy (foldedCorrectedProfile v N)).toReal-
      4*(∫ x in Ioo (0:ℝ) 1,h x*foldedCorrectedTruncation v N x)
  have hlim : Tendsto G atTop (𝓝 (physicalForcedFunctional h v)) := by
    exact ((ENNReal.tendsto_toReal hv).comp
      (foldedCorrectedProfile_intervalEnergy_limit v hv hv0 hv1)).sub
      ((tendsto_const_nhds (x := (4:ℝ))).mul
        (foldedCorrected_forcing_limit v h B hh hB hb hv hv0 hv1))
  apply ge_of_tendsto hlim
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
  let w := foldedCorrectedTruncation v N
  obtain ⟨L,hL⟩ := foldedCorrectedTruncation_lipschitz_exists v N
  obtain ⟨hn,he⟩ := hcomp w L hL (foldedCorrectedTruncation_zero v N)
    (foldedCorrectedTruncation_one v N)
  have ht := ENNReal.toReal_mono ENNReal.ofReal_ne_top he
  rw [ENNReal.toReal_ofReal hn] at ht
  have hi := physicalRepresentative_integral_le (foldedCorrectedProfile v N) w
    (fun x => (foldedCorrectedProfile_apply v N x).symm)
    (foldedCorrectedProfile_finite v N hN)
  change (physicalIntervalEnergy u).toReal-4*A≤G N
  unfold G
  linarith only [ht,hi]

end
end PC631
