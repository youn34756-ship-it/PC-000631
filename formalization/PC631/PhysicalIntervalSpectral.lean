import PC631.PhysicalCircleMultiplier
import PC631.ConcreteGridMinimizer
import Mathlib.MeasureTheory.Group.LIntegral

/-!
# Folding the actual physical interval onto the circle

The even reflection of every continuous profile on [0,1] is a
continuous function on the circle of length two. The folding identity
uses normalized Haar measure and counts the direct and reflected
image kernels exactly. All energies are extended nonnegative integrals,
so no unproved finiteness or form-domain density is used.
-/

open MeasureTheory Set Filter ContinuousMap
open scoped Topology ENNReal BigOperators

set_option maxHeartbeats 1800000

namespace PC631
noncomputable section

local instance : Fact (0 < (2:ℝ)) := ⟨by norm_num⟩

def foldedUnitPoint (x : ℝ) : PC631UnitInterval :=
  ⟨min |x| 1, ⟨le_min (abs_nonneg _) zero_le_one, min_le_right _ _⟩⟩

def foldedUnitReal (u : BoundedContinuousFunction PC631UnitInterval ℝ)
    (x : ℝ) : ℝ := u (foldedUnitPoint x)

theorem foldedUnitReal_continuous (u : BoundedContinuousFunction PC631UnitInterval ℝ) :
    Continuous (foldedUnitReal u) := by
  apply u.continuous.comp
  exact (continuous_abs.min continuous_const).subtype_mk _

theorem foldedUnitReal_neg (u : BoundedContinuousFunction PC631UnitInterval ℝ) (x : ℝ) :
    foldedUnitReal u (-x) = foldedUnitReal u x := by
  unfold foldedUnitReal
  congr 1
  apply Subtype.ext
  simp [foldedUnitPoint]

theorem foldedUnitReal_eq (u : BoundedContinuousFunction PC631UnitInterval ℝ)
    (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    foldedUnitReal u x = unitIntervalProfileExtension u x := by
  rw [show unitIntervalProfileExtension u x = u ⟨x,hx⟩ from
    unitIntervalProfileExtension_apply u ⟨x,hx⟩]
  unfold foldedUnitReal
  congr 1
  apply Subtype.ext
  change min |x| 1 = x
  rw [abs_of_nonneg hx.1,min_eq_left hx.2]

def foldedCircle (u : BoundedContinuousFunction PC631UnitInterval ℝ) :
    C(PhysicalCircle,ℂ) :=
  ⟨AddCircle.liftIoc 2 (-1) (fun x : ℝ => (foldedUnitReal u x : ℂ)),
    AddCircle.liftIoc_continuous
      (by rw [show (-1:ℝ)+2=1 by norm_num,foldedUnitReal_neg])
      ((Complex.continuous_ofReal.comp (foldedUnitReal_continuous u)).continuousOn)⟩

theorem foldedCircle_coe (u : BoundedContinuousFunction PC631UnitInterval ℝ)
    (x : ℝ) (hx : x ∈ Ioc (-1:ℝ) 1) :
    foldedCircle u (x:PhysicalCircle) = (foldedUnitReal u x:ℂ) := by
  change AddCircle.liftIoc 2 (-1) (fun t : ℝ => (foldedUnitReal u t:ℂ))
    (x:PhysicalCircle) = _
  apply AddCircle.liftIoc_coe_apply
  change -1 < x ∧ x ≤ (-1:ℝ)+2
  exact ⟨hx.1,by linarith [hx.2]⟩

theorem foldedCircle_coe_closed (u : BoundedContinuousFunction PC631UnitInterval ℝ)
    (x : ℝ) (hx : x ∈ Icc (-1:ℝ) 1) :
    foldedCircle u (x:PhysicalCircle) = (foldedUnitReal u x:ℂ) := by
  rcases eq_or_lt_of_le hx.1 with h | h
  · subst x
    have he : ((1:ℝ):PhysicalCircle) = ((-1:ℝ):PhysicalCircle) := by
      have h := physicalCircle_add_period (-1) 1
      rw [show (-1:ℝ)+2*(1:ℤ)=1 by norm_num] at h
      exact h
    rw [← he,foldedCircle_coe u 1 (by norm_num : (1:ℝ) ∈ Ioc (-1:ℝ) 1),
      foldedUnitReal_neg]
  · exact foldedCircle_coe u x ⟨h,hx.2⟩

theorem circle_lintegral_fold (f : PhysicalCircle → ℝ≥0∞) (hf : Measurable f) :
    (2:ℝ≥0∞)*(∫⁻ t, f t ∂physicalCircleMeasure) =
      ∫⁻ x in Ioo (0:ℝ) 1, (f (x:PhysicalCircle)+f ((-x:ℝ):PhysicalCircle)) := by
  have hfund := AddCircle.lintegral_preimage (T := (2:ℝ)) (-1) f
  rw [AddCircle.volume_eq_smul_haarAddCircle,lintegral_smul_measure] at hfund
  have hfund' : (∫⁻ t in Ioc (-1:ℝ) 1, f (t:PhysicalCircle)) =
      (2:ℝ≥0∞)*(∫⁻ t, f t ∂physicalCircleMeasure) := by
    rw [show (-1:ℝ)+2=1 by norm_num] at hfund
    simpa [physicalCircleMeasure,smul_eq_mul] using hfund
  have hu : Ioc (0:ℝ) 1 ∪ Ioc (-1:ℝ) 0 = Ioc (-1:ℝ) 1 := by
    ext x
    simp only [mem_union,mem_Ioc]
    constructor
    · rintro (⟨ha,hb⟩ | ⟨ha,hb⟩)
      · exact ⟨by linarith,hb⟩
      · exact ⟨ha,by linarith⟩
    · rintro ⟨ha,hb⟩
      rcases le_or_gt x 0 with hx | hx
      · exact Or.inr ⟨ha,hx⟩
      · exact Or.inl ⟨hx,hb⟩
  have hd : Disjoint (Ioc (0:ℝ) 1) (Ioc (-1:ℝ) 0) := by
    apply Set.disjoint_left.2
    intro x hx hy
    exact (not_lt_of_ge hy.2) hx.1
  have hm : Measurable (fun t : ℝ => f (t:PhysicalCircle)) :=
    hf.comp (AddCircle.continuous_mk' (2:ℝ)).measurable
  have hn : MeasurePreserving (fun t : ℝ => -t) volume volume :=
    Measure.measurePreserving_neg volume
  have hneg := setLIntegral_map (μ := (volume : Measure ℝ))
    (s := Ioc (-1:ℝ) 0) (f := fun t : ℝ => f (t:PhysicalCircle))
    (g := fun t : ℝ => -t) measurableSet_Ioc hm hn.measurable
  rw [hn.map_eq] at hneg
  have hpre : (fun t : ℝ => -t) ⁻¹' Ioc (-1:ℝ) 0 = Ico (0:ℝ) 1 := by
    ext x
    simp only [mem_preimage,mem_Ioc,mem_Ico]
    constructor <;> rintro ⟨h1,h2⟩ <;> exact ⟨by linarith,by linarith⟩
  rw [hpre,← restrict_Ioo_eq_restrict_Ico] at hneg
  calc
    _ = ∫⁻ t in Ioc (-1:ℝ) 1, f (t:PhysicalCircle) := hfund'.symm
    _ = (∫⁻ t in Ioc (0:ℝ) 1, f (t:PhysicalCircle))+
        (∫⁻ t in Ioc (-1:ℝ) 0, f (t:PhysicalCircle)) := by
      rw [← hu,lintegral_union measurableSet_Ioc hd]
    _ = _ := by
      rw [hneg,← restrict_Ioo_eq_restrict_Ioc]
      exact (lintegral_add_right _ (hm.comp measurable_neg)).symm

def circlePairDensity (f : C(PhysicalCircle,ℂ)) (x y : PhysicalCircle) : ℝ≥0∞ :=
  physicalCircleWeight (y-x)*ENNReal.ofReal (‖f y-f x‖^2)

def circlePairEnergy (f : C(PhysicalCircle,ℂ)) : ℝ≥0∞ :=
  ∫⁻ x, ∫⁻ y, circlePairDensity f x y ∂physicalCircleMeasure ∂physicalCircleMeasure

theorem circlePairDensity_measurable (f : C(PhysicalCircle,ℂ)) :
    Measurable (fun z : PhysicalCircle × PhysicalCircle => circlePairDensity f z.1 z.2) := by
  unfold circlePairDensity
  exact (physicalCircleWeight_measurable.comp (measurable_snd.sub measurable_fst)).mul
    (ENNReal.continuous_ofReal.measurable.comp
      ((((f.continuous.comp continuous_snd).sub (f.continuous.comp continuous_fst)).norm).pow 2).measurable)

theorem circlePairEnergy_spectral (f : C(PhysicalCircle,ℂ)) :
    circlePairEnergy f =
      ∑' n : ℤ, physicalCircleModeWeight n * ENNReal.ofReal (‖fourierCoeff f n‖^2) := by
  let A : PhysicalCircle → PhysicalCircle → ℝ≥0∞ := fun t x =>
    physicalCircleWeight t*ENNReal.ofReal (‖f (x+t)-f x‖^2)
  have hm : Measurable (fun z : PhysicalCircle × PhysicalCircle => A z.1 z.2) := by
    exact (physicalCircleWeight_measurable.comp measurable_fst).mul
      (ENNReal.continuous_ofReal.measurable.comp
        ((((f.continuous.comp (continuous_snd.add continuous_fst)).sub
          (f.continuous.comp continuous_snd)).norm).pow 2).measurable)
  have hrow (t : PhysicalCircle) :
      (∫⁻ x, A t x ∂physicalCircleMeasure) =
        physicalCircleWeight t*ENNReal.ofReal
          (∫ x, ‖f (x+t)-f x‖^2 ∂physicalCircleMeasure) := by
    have hc : Continuous (fun x : PhysicalCircle => ‖f (x+t)-f x‖^2) :=
      ((f.continuous.comp (continuous_id.add continuous_const)).sub f.continuous).norm.pow 2
    have hi : Integrable (fun x : PhysicalCircle => ‖f (x+t)-f x‖^2) physicalCircleMeasure :=
      hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    change (∫⁻ x, physicalCircleWeight t*ENNReal.ofReal (‖f (x+t)-f x‖^2)
      ∂physicalCircleMeasure) = _
    let B : PhysicalCircle → ℝ≥0∞ := fun x => ENNReal.ofReal (‖f (x+t)-f x‖^2)
    have hB : Measurable B := ENNReal.continuous_ofReal.measurable.comp hc.measurable
    change (∫⁻ x, physicalCircleWeight t*B x ∂physicalCircleMeasure) = _
    calc
      _ = physicalCircleWeight t*(∫⁻ x, B x ∂physicalCircleMeasure) :=
        lintegral_const_mul _ hB
      _ = _ := by
        dsimp only [B]
        rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (fun _ => sq_nonneg _))]
  calc
    circlePairEnergy f = ∫⁻ x, ∫⁻ t, A t x ∂physicalCircleMeasure ∂physicalCircleMeasure := by
      unfold circlePairEnergy
      apply lintegral_congr
      intro x
      have he := lintegral_add_right_eq_self (μ := physicalCircleMeasure)
        (circlePairDensity f x) x
      calc
        _ = ∫⁻ t, circlePairDensity f x (t+x) ∂physicalCircleMeasure := he.symm
        _ = _ := by
          apply lintegral_congr
          intro t
          change physicalCircleWeight (t+x-x)*ENNReal.ofReal (‖f (t+x)-f x‖^2) = _
          rw [add_sub_cancel_right,add_comm t x] <;> rfl
    _ = ∫⁻ t, ∫⁻ x, A t x ∂physicalCircleMeasure ∂physicalCircleMeasure := by
      symm
      exact lintegral_lintegral_swap hm.aemeasurable
    _ = ∫⁻ t, physicalCircleWeight t*ENNReal.ofReal
        (∫ x, ‖f (x+t)-f x‖^2 ∂physicalCircleMeasure)
        ∂physicalCircleMeasure := by
      apply lintegral_congr
      exact hrow
    _ = _ := circle_weighted_increment_spectral f physicalCircleWeight
      physicalCircleWeight_measurable

/-- The two reflected points on the circle yield the two exact
image terms on the unit interval. -/
theorem foldedCirclePairDensity_pos (u : BoundedContinuousFunction PC631UnitInterval ℝ)
    (x y : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) (hy : y ∈ Ioo (0:ℝ) 1) :
    circlePairDensity (foldedCircle u) (x:PhysicalCircle) (y:PhysicalCircle) +
      circlePairDensity (foldedCircle u) (x:PhysicalCircle) ((-y:ℝ):PhysicalCircle) =
      ENNReal.ofReal ((imageSum (x-y)+imageSum (x+y))*
        (foldedUnitReal u x-foldedUnitReal u y)^2) := by
  have hx' : x ∈ Ioc (-1:ℝ) 1 := ⟨by linarith [hx.1],hx.2.le⟩
  have hy' : y ∈ Ioc (-1:ℝ) 1 := ⟨by linarith [hy.1],hy.2.le⟩
  have hyn : -y ∈ Ioc (-1:ℝ) 1 := ⟨by linarith [hy.2],by linarith [hy.1]⟩
  unfold circlePairDensity
  rw [← AddCircle.coe_sub,← AddCircle.coe_sub,physicalCircleWeight_coe,
    physicalCircleWeight_coe,foldedCircle_coe u x hx',foldedCircle_coe u y hy',
    foldedCircle_coe u (-y) hyn,foldedUnitReal_neg]
  rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  have h1 : imageSum (y-x)=imageSum (x-y) := by
    rw [show y-x= -(x-y) by ring,imageSum_neg]
  have h2 : imageSum (-y-x)=imageSum (x+y) := by
    rw [show -y-x= -(x+y) by ring,imageSum_neg]
  rw [h1,h2,← ENNReal.ofReal_mul (imageSum_nonneg _),
    ← ENNReal.ofReal_mul (imageSum_nonneg _),
    ← ENNReal.ofReal_add (mul_nonneg (imageSum_nonneg (x-y)) (sq_nonneg (foldedUnitReal u y-foldedUnitReal u x)))
      (mul_nonneg (imageSum_nonneg (x+y)) (sq_nonneg (foldedUnitReal u y-foldedUnitReal u x)))]
  congr 1
  ring

theorem foldedCirclePairDensity_reflect (u : BoundedContinuousFunction PC631UnitInterval ℝ)
    (x y : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) (hy : y ∈ Ioo (0:ℝ) 1) :
    circlePairDensity (foldedCircle u) ((-x:ℝ):PhysicalCircle) (y:PhysicalCircle) +
      circlePairDensity (foldedCircle u) ((-x:ℝ):PhysicalCircle) ((-y:ℝ):PhysicalCircle) =
    circlePairDensity (foldedCircle u) (x:PhysicalCircle) (y:PhysicalCircle) +
      circlePairDensity (foldedCircle u) (x:PhysicalCircle) ((-y:ℝ):PhysicalCircle) := by
  have hx' : x ∈ Ioc (-1:ℝ) 1 := ⟨by linarith [hx.1],hx.2.le⟩
  have hy' : y ∈ Ioc (-1:ℝ) 1 := ⟨by linarith [hy.1],hy.2.le⟩
  have hxn : -x ∈ Ioc (-1:ℝ) 1 := ⟨by linarith [hx.2],by linarith [hx.1]⟩
  have hyn : -y ∈ Ioc (-1:ℝ) 1 := ⟨by linarith [hy.2],by linarith [hy.1]⟩
  unfold circlePairDensity
  simp_rw [← AddCircle.coe_sub,physicalCircleWeight_coe]
  rw [foldedCircle_coe u x hx',foldedCircle_coe u (-x) hxn,
    foldedCircle_coe u y hy',foldedCircle_coe u (-y) hyn,
    foldedUnitReal_neg,foldedUnitReal_neg]
  rw [show y-(-x)= -(-y-x) by ring,imageSum_neg,
    show -y-(-x)= -(y-x) by ring,imageSum_neg,add_comm]

def foldedUnitDensity (u : BoundedContinuousFunction PC631UnitInterval ℝ)
    (x y : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((imageSum (x-y)+imageSum (x+y))*
    (foldedUnitReal u x-foldedUnitReal u y)^2)

theorem foldedUnitDensity_measurable (u : BoundedContinuousFunction PC631UnitInterval ℝ) :
    Measurable (fun z : ℝ × ℝ => foldedUnitDensity u z.1 z.2) := by
  have h1 : Measurable (fun z : ℝ × ℝ => ENNReal.ofReal (imageSum (z.1-z.2))) :=
    imageSum_ofReal_measurable.comp (measurable_fst.sub measurable_snd)
  have h2 : Measurable (fun z : ℝ × ℝ => ENNReal.ofReal (imageSum (z.1+z.2))) :=
    imageSum_ofReal_measurable.comp (measurable_fst.add measurable_snd)
  have h3 : Measurable (fun z : ℝ × ℝ => ENNReal.ofReal
      ((foldedUnitReal u z.1-foldedUnitReal u z.2)^2)) :=
    ENNReal.continuous_ofReal.measurable.comp
      ((((foldedUnitReal_continuous u).comp continuous_fst).sub
        ((foldedUnitReal_continuous u).comp continuous_snd)).pow 2).measurable
  have he : (fun z : ℝ × ℝ => foldedUnitDensity u z.1 z.2) =
      fun z => (ENNReal.ofReal (imageSum (z.1-z.2))+ENNReal.ofReal (imageSum (z.1+z.2)))*
        ENNReal.ofReal ((foldedUnitReal u z.1-foldedUnitReal u z.2)^2) := by
    funext z
    unfold foldedUnitDensity
    rw [ENNReal.ofReal_mul (add_nonneg (imageSum_nonneg _) (imageSum_nonneg _)),
      ENNReal.ofReal_add (imageSum_nonneg _) (imageSum_nonneg _)]
  rw [he]
  exact (h1.add h2).mul h3

/-- Folding of a nonnegative pair density. The general measurable statement
keeps the measure-theoretic elaboration independent of the concrete profile. -/
theorem circlePair_folding_aux
    (P : PhysicalCircle → PhysicalCircle → ℝ≥0∞) (G : ℝ → ℝ → ℝ≥0∞)
    (hm : Measurable (fun z : PhysicalCircle × PhysicalCircle => P z.1 z.2))
    (hpos : ∀ x ∈ Ioo (0:ℝ) 1, ∀ y ∈ Ioo (0:ℝ) 1,
      P (x:PhysicalCircle) (y:PhysicalCircle)+P (x:PhysicalCircle) ((-y:ℝ):PhysicalCircle)=G x y)
    (href : ∀ x ∈ Ioo (0:ℝ) 1, ∀ y ∈ Ioo (0:ℝ) 1,
      P ((-x:ℝ):PhysicalCircle) (y:PhysicalCircle)+P ((-x:ℝ):PhysicalCircle) ((-y:ℝ):PhysicalCircle)=G x y) :
    (2:ℝ≥0∞)*(∫⁻ x, ∫⁻ y, P x y ∂physicalCircleMeasure ∂physicalCircleMeasure) =
      ∫⁻ x in Ioo (0:ℝ) 1, ∫⁻ y in Ioo (0:ℝ) 1, G x y := by
  let R : PhysicalCircle → ℝ≥0∞ := fun x => ∫⁻ y, P x y ∂physicalCircleMeasure
  let J : ℝ → ℝ≥0∞ := fun x => ∫⁻ y in Ioo (0:ℝ) 1, G x y
  have hR : Measurable R := hm.lintegral_prod_right'
  have hP (z : PhysicalCircle) : Measurable (P z) := by
    have hz : Measurable (fun y : PhysicalCircle => (z,y)) :=
      measurable_const.prodMk measurable_id
    exact hm.comp hz
  have hrow (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) :
      (2:ℝ≥0∞)*R (x:PhysicalCircle) = J x := by
    have h := circle_lintegral_fold (P (x:PhysicalCircle)) (hP _)
    change (2:ℝ≥0∞)*R (x:PhysicalCircle) =
      ∫⁻ y in Ioo (0:ℝ) 1, P (x:PhysicalCircle) (y:PhysicalCircle)+
        P (x:PhysicalCircle) ((-y:ℝ):PhysicalCircle) at h
    rw [h]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    exact hpos x hx y hy
  have hrowNeg (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) :
      (2:ℝ≥0∞)*R ((-x:ℝ):PhysicalCircle) = J x := by
    have h := circle_lintegral_fold (P ((-x:ℝ):PhysicalCircle)) (hP _)
    change (2:ℝ≥0∞)*R ((-x:ℝ):PhysicalCircle) =
      ∫⁻ y in Ioo (0:ℝ) 1, P ((-x:ℝ):PhysicalCircle) (y:PhysicalCircle)+
        P ((-x:ℝ):PhysicalCircle) ((-y:ℝ):PhysicalCircle) at h
    rw [h]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    exact href x hx y hy
  have houter := circle_lintegral_fold R hR
  change (2:ℝ≥0∞)*(∫⁻ x, R x ∂physicalCircleMeasure) = _
  rw [houter]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  change R (x:PhysicalCircle)+R ((-x:ℝ):PhysicalCircle)=J x
  have h : (2:ℝ≥0∞)*(R (x:PhysicalCircle)+R ((-x:ℝ):PhysicalCircle))=2*J x := by
    rw [mul_add,hrow x hx,hrowNeg x hx,two_mul]
  have he := congrArg (fun z : ℝ≥0∞ => (2:ℝ≥0∞)⁻¹*z) h
  simpa only [← mul_assoc,ENNReal.inv_mul_cancel
    (by norm_num : (2:ℝ≥0∞)≠0) (by norm_num : (2:ℝ≥0∞)≠∞),one_mul] using he

theorem foldedCircleEnergy_fold (u : BoundedContinuousFunction PC631UnitInterval ℝ) :
    (2:ℝ≥0∞)*circlePairEnergy (foldedCircle u) =
      ∫⁻ x in Ioo (0:ℝ) 1, ∫⁻ y in Ioo (0:ℝ) 1, foldedUnitDensity u x y := by
  unfold circlePairEnergy
  apply circlePair_folding_aux (circlePairDensity (foldedCircle u)) (foldedUnitDensity u)
  · exact circlePairDensity_measurable _
  · intro x hx y hy
    exact foldedCirclePairDensity_pos u x y hx hy
  · intro x hx y hy
    exact (foldedCirclePairDensity_reflect u x y hx hy).trans
      (foldedCirclePairDensity_pos u x y hx hy)

/-- Exact spectral form of the actual physical energy of every
continuous interval profile, including the physical prefactor. -/
theorem physicalIntervalEnergy_spectral (u : BoundedContinuousFunction PC631UnitInterval ℝ) :
    (∫⁻ z, ENNReal.ofReal (imageKernel matchedKernelPrefactor z.1 z.2*
      (unitIntervalProfileExtension u z.1-unitIntervalProfileExtension u z.2)^2)
      ∂rectangleMeasure 0 1 0 1) =
      ENNReal.ofReal (2*matchedKernelPrefactor) *
        ∑' n : ℤ, physicalCircleModeWeight n*ENNReal.ofReal (‖fourierCoeff (foldedCircle u) n‖^2) := by
  have hb : 0 ≤ matchedKernelPrefactor := by unfold matchedKernelPrefactor; positivity
  have he : (∫⁻ z, ENNReal.ofReal (imageKernel matchedKernelPrefactor z.1 z.2*
      (unitIntervalProfileExtension u z.1-unitIntervalProfileExtension u z.2)^2)
      ∂rectangleMeasure 0 1 0 1) =
      ∫⁻ z, ENNReal.ofReal matchedKernelPrefactor*foldedUnitDensity u z.1 z.2
        ∂rectangleMeasure 0 1 0 1 := by
    apply lintegral_congr_ae
    filter_upwards [rectangleMeasure_ae_mem 0 1 0 1] with z hz
    have hx : z.1 ∈ Ioo (0:ℝ) 1 := hz.1
    have hy : z.2 ∈ Ioo (0:ℝ) 1 := hz.2
    rw [← foldedUnitReal_eq u z.1 ⟨hx.1.le,hx.2.le⟩,
      ← foldedUnitReal_eq u z.2 ⟨hy.1.le,hy.2.le⟩]
    unfold imageKernel foldedUnitDensity
    rw [← ENNReal.ofReal_mul hb]
    congr 1
    ring
  rw [he,lintegral_const_mul _ (foldedUnitDensity_measurable u)]
  unfold rectangleMeasure
  rw [lintegral_prod _ (foldedUnitDensity_measurable u).aemeasurable,
    ← foldedCircleEnergy_fold u,circlePairEnergy_spectral]
  have htwo : ENNReal.ofReal (2*matchedKernelPrefactor) =
      (2:ℝ≥0∞)*ENNReal.ofReal matchedKernelPrefactor := by
    rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2)]
    norm_num
  rw [htwo,← mul_assoc,mul_comm (ENNReal.ofReal matchedKernelPrefactor) (2:ℝ≥0∞)]

end
end PC631
