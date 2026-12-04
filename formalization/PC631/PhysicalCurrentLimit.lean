import PC631.PhysicalTemperatureFullLimit

/-!
# Total physical energy convergence

The sharp finite competitor bound and Fatou squeeze the rescaled
network current to the actual continuum energy. The same argument
shows that the floor-cell density retains all limiting mass and
that the right bath remainder vanishes. The limiting constant is
expressed by the actual Fourier multiplier integral.
-/

open MeasureTheory Filter Set
open scoped Topology ENNReal BigOperators

namespace PC631
noncomputable section

def physicalSharpEnergy : ℝ :=
  physicalSpectralScale*(1/(8*oddWeightSum))

theorem physicalSharpEnergy_pos : 0<physicalSharpEnergy := by
  unfold physicalSharpEnergy
  exact mul_pos physicalSpectralScale_pos (one_div_pos.mpr (mul_pos (by norm_num) oddWeightSum_pos))

theorem physicalIntervalEnergy_eq_sharp_of_comparison
    (u : BoundedContinuousFunction PC631UnitInterval ℝ)
    (h0 : u gridUnitZero=1) (h1 : u gridUnitOne=0)
    (hcomp : ∀ (v : ℝ → ℝ) (L : NNReal), LipschitzWith L v → v 0=1 → v 1=0 →
      physicalIntervalEnergy u ≤ ENNReal.ofReal
        (∫ z, imageKernel matchedKernelPrefactor z.1 z.2*(v z.1-v z.2)^2
          ∂rectangleMeasure 0 1 0 1)) :
    physicalIntervalEnergy u=ENNReal.ofReal physicalSharpEnergy := by
  have hb (n : ℕ) : physicalIntervalEnergy u ≤
      physicalIntervalEnergy (partialTemperatureProfile (n+1) (by omega)) :=
    (hcomp (oddPartialTemperature (n+1)) (partialLipschitz (n+1))
      (oddPartialTemperature_lipschitz (n+1) (by omega))
      (oddPartialTemperature_zero _) (oddPartialTemperature_one _ (by omega))).trans
      (partialTemperature_integral_le_intervalEnergy (n+1) (by omega))
  have hu : physicalIntervalEnergy u ≤ ENNReal.ofReal physicalSharpEnergy :=
    ge_of_tendsto' partialTemperature_intervalEnergy_limit hb
  have hfin : physicalIntervalEnergy u≠∞ :=
    ne_of_lt (hu.trans_lt ENNReal.ofReal_lt_top)
  have hE := physicalIntervalEnergy_finite_circle u hfin
  apply le_antisymm hu
  rw [physicalIntervalEnergy_eq_ofReal u (foldedModeEnergy_summable u hE)]
  apply ENNReal.ofReal_le_ofReal
  exact mul_le_mul_of_nonneg_left (foldedSpectralEnergy_lower u hE h0 h1)
    physicalSpectralScale_pos.le

def physicalTemperatureEnergyDensity (z : ℝ × ℝ) : ℝ :=
  imageKernel matchedKernelPrefactor z.1 z.2*
    (oddTemperature z.1-oddTemperature z.2)^2

theorem physicalTemperatureEnergyDensity_nonneg (z : ℝ × ℝ) :
    0≤physicalTemperatureEnergyDensity z := by
  unfold physicalTemperatureEnergyDensity
  exact mul_nonneg (imageKernel_nonneg _ _ _ (by unfold matchedKernelPrefactor; positivity)) (sq_nonneg _)

theorem physicalTemperatureEnergyDensity_total
    (M : ℕ → ℕ) (F : ℕ → ℕ → ℝ)
    (hpos : ∀ n,0<M n) (hM : Tendsto M atTop atTop)
    (hleft : ∀ n,F n 0=1) (hright : ∀ n,F n (M n)=0)
    (hmin : ∀ n (g : ℕ → ℝ),g 0=1 → g (M n)=0 →
      concreteFullGridEnergy (M n) (F n)≤concreteFullGridEnergy (M n) g) :
    (∫⁻ z, ENNReal.ofReal (physicalTemperatureEnergyDensity z) ∂rectangleMeasure 0 1 0 1)=
      ENNReal.ofReal physicalSharpEnergy := by
  obtain ⟨u,s,hs,hU,h0,h1,hcomp⟩ :=
    concreteGrid_minimizer_subseq_mesh M F hpos hM hleft hright hmin
  have hu := physicalVariationalCluster_temperature u h0 h1 hcomp
  have hE := physicalIntervalEnergy_eq_sharp_of_comparison u h0 h1 hcomp
  rw [← hE]
  unfold physicalIntervalEnergy
  apply lintegral_congr_ae
  filter_upwards [rectangleMeasure_ae_mem 0 1 0 1] with z hz
  have hx : z.1 ∈ Ioo (0:ℝ) 1 := hz.1
  have hy : z.2 ∈ Ioo (0:ℝ) 1 := hz.2
  let x : PC631UnitInterval := ⟨z.1,⟨hx.1.le,hx.2.le⟩⟩
  let y : PC631UnitInterval := ⟨z.2,⟨hy.1.le,hy.2.le⟩⟩
  have hX := (unitIntervalProfileExtension_apply u x).trans (hu x)
  have hY := (unitIntervalProfileExtension_apply u y).trans (hu y)
  change unitIntervalProfileExtension u z.1=oddTemperature z.1 at hX
  change unitIntervalProfileExtension u z.2=oddTemperature z.2 at hY
  rw [hX,hY]
  rfl

theorem physicalGridEnergy_limsup_upper
    (M : ℕ → ℕ) (F : ℕ → ℕ → ℝ)
    (hpos : ∀ n,0<M n) (hM : Tendsto M atTop atTop)
    (hmin : ∀ n (g : ℕ → ℝ),g 0=1 → g (M n)=0 →
      concreteFullGridEnergy (M n) (F n)≤concreteFullGridEnergy (M n) g) :
    limsup (fun n => ENNReal.ofReal (2*concreteFullGridEnergy (M n) (F n))) atTop ≤
      ENNReal.ofReal physicalSharpEnergy := by
  let A : ℝ≥0∞ := limsup (fun n => ENNReal.ofReal (2*concreteFullGridEnergy (M n) (F n))) atTop
  have hb (k : ℕ) : A ≤ physicalIntervalEnergy (partialTemperatureProfile (k+1) (by omega)) := by
    let v := oddPartialTemperature (k+1)
    let G : ℕ → ℕ → ℝ := fun n a => v ((a:ℝ)/(M n:ℝ))
    have hG0 (n : ℕ) : G n 0=1 := by
      simp only [G,Nat.cast_zero,zero_div,v,oddPartialTemperature_zero]
    have hGN (n : ℕ) : G n (M n)=0 := by
      have hn : (M n:ℝ)≠0 := by exact_mod_cast (hpos n).ne'
      simp only [G,div_self hn,v,oddPartialTemperature_one (k+1) (by omega)]
    have hg (n : ℕ) := hmin n (G n) (hG0 n) (hGN n)
    have hlim := (concreteSampledFullGridEnergy_limit v (partialLipschitz (k+1))
      (oddPartialTemperature_lipschitz _ (by omega))).comp hM
    have hdouble : Tendsto (fun n => 2*concreteFullGridEnergy (M n) (G n)) atTop
        (𝓝 (∫ z, imageKernel matchedKernelPrefactor z.1 z.2*
          (v z.1-v z.2)^2 ∂rectangleMeasure 0 1 0 1)) := by
      have h := (tendsto_const_nhds (x := (2:ℝ))).mul hlim
      change Tendsto (fun n => 2*concreteFullGridEnergy (M n) (G n)) atTop
        (𝓝 (2*((1/2:ℝ)*(∫ z, imageKernel matchedKernelPrefactor z.1 z.2*
          (v z.1-v z.2)^2 ∂rectangleMeasure 0 1 0 1)))) at h
      have he : ∀ q : ℝ,2*((1/2:ℝ)*q)=q := by intro q; ring
      rwa [he] at h
    calc
      A ≤ limsup (fun n => ENNReal.ofReal (2*concreteFullGridEnergy (M n) (G n))) atTop := by
        unfold A
        rw [limsup_eq_iInf_iSup_of_nat,limsup_eq_iInf_iSup_of_nat]
        exact iInf_mono (fun j => iSup_mono (fun k => iSup_mono (fun _ =>
          ENNReal.ofReal_le_ofReal (by linarith [hg k]))))
      _ = ENNReal.ofReal (∫ z, imageKernel matchedKernelPrefactor z.1 z.2*
          (v z.1-v z.2)^2 ∂rectangleMeasure 0 1 0 1) :=
        (ENNReal.tendsto_ofReal hdouble).limsup_eq
      _ ≤ _ := partialTemperature_integral_le_intervalEnergy (k+1) (by omega)
  exact ge_of_tendsto' partialTemperature_intervalEnergy_limit hb

theorem physicalGridEnergy_total_limit
    (M : ℕ → ℕ) (F : ℕ → ℕ → ℝ)
    (hpos : ∀ n,0<M n) (hM : Tendsto M atTop atTop)
    (hleft : ∀ n,F n 0=1) (hright : ∀ n,F n (M n)=0)
    (hmin : ∀ n (g : ℕ → ℝ),g 0=1 → g (M n)=0 →
      concreteFullGridEnergy (M n) (F n)≤concreteFullGridEnergy (M n) g) :
    Tendsto (fun n => ENNReal.ofReal (2*concreteFullGridEnergy (M n) (F n)))
      atTop (𝓝 (ENNReal.ofReal physicalSharpEnergy)) := by
  have hU := concreteGrid_minimizer_temperature_limit M F hpos hM hleft hright hmin
  have hF (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) :
      Tendsto (fun n => F n (conductanceFloor (M n) x)) atTop (𝓝 (oddTemperature x)) :=
    hU.tendsto_at (⟨x,⟨hx.1.le,hx.2.le⟩⟩ : PC631UnitInterval)
  have hlo := concreteGridEnergy_liminf M F oddTemperature hpos hM hF
  change (∫⁻ z, ENNReal.ofReal (physicalTemperatureEnergyDensity z) ∂rectangleMeasure 0 1 0 1) ≤ _ at hlo
  rw [physicalTemperatureEnergyDensity_total M F hpos hM hleft hright hmin] at hlo
  exact tendsto_of_le_liminf_of_limsup_le hlo (physicalGridEnergy_limsup_upper M F hpos hM hmin)

theorem concreteFullGridEnergy_nonneg (N : ℕ) (f : ℕ → ℝ) :
    0≤concreteFullGridEnergy N f := by
  unfold concreteFullGridEnergy shortBondEnergy
  exact mul_nonneg (Real.sqrt_nonneg _)
    (Finset.sum_nonneg fun d _ => Finset.sum_nonneg fun a _ =>
      mul_nonneg (concretePhysicalConductance_nonneg _ _ _) (sq_nonneg _))

theorem physicalGridCurrent_limit
    (M : ℕ → ℕ) (F : ℕ → ℕ → ℝ)
    (hpos : ∀ n,0<M n) (hM : Tendsto M atTop atTop)
    (hleft : ∀ n,F n 0=1) (hright : ∀ n,F n (M n)=0)
    (hmin : ∀ n (g : ℕ → ℝ),g 0=1 → g (M n)=0 →
      concreteFullGridEnergy (M n) (F n)≤concreteFullGridEnergy (M n) g) :
    Tendsto (fun n => concreteFullGridEnergy (M n) (F n)) atTop
      (𝓝 (physicalSharpEnergy/2)) := by
  have h := (ENNReal.continuousAt_toReal ENNReal.ofReal_ne_top).tendsto.comp
    (physicalGridEnergy_total_limit M F hpos hM hleft hright hmin)
  have h' : Tendsto (fun n => 2*concreteFullGridEnergy (M n) (F n)) atTop
      (𝓝 physicalSharpEnergy) := by
    change Tendsto (fun n => (ENNReal.ofReal (2*concreteFullGridEnergy (M n) (F n))).toReal)
      atTop (𝓝 (ENNReal.ofReal physicalSharpEnergy).toReal) at h
    have he (n : ℕ) : (ENNReal.ofReal (2*concreteFullGridEnergy (M n) (F n))).toReal=
        2*concreteFullGridEnergy (M n) (F n) :=
      ENNReal.toReal_ofReal (mul_nonneg (by norm_num : (0:ℝ)≤2)
        (concreteFullGridEnergy_nonneg _ _))
    simp_rw [he,ENNReal.toReal_ofReal physicalSharpEnergy_pos.le] at h
    exact h
  have hh := h'.div_const (2:ℝ)
  simpa only [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ)≠0)] using hh

theorem physicalFloorEnergy_integral_limit
    (M : ℕ → ℕ) (F : ℕ → ℕ → ℝ)
    (hpos : ∀ n,0<M n) (hM : Tendsto M atTop atTop)
    (hleft : ∀ n,F n 0=1) (hright : ∀ n,F n (M n)=0)
    (hmin : ∀ n (g : ℕ → ℝ),g 0=1 → g (M n)=0 →
      concreteFullGridEnergy (M n) (F n)≤concreteFullGridEnergy (M n) g) :
    Tendsto (fun n => ∫ z, actualFloorEnergyDensity (M n) (F n) z
      ∂rectangleMeasure 0 1 0 1) atTop (𝓝 physicalSharpEnergy) := by
  let μ := rectangleMeasure 0 1 0 1
  let A : ℕ → ℝ × ℝ → ℝ≥0∞ := fun n z => ENNReal.ofReal (actualFloorEnergyDensity (M n) (F n) z)
  have hU := concreteGrid_minimizer_temperature_limit M F hpos hM hleft hright hmin
  have hF (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) :
      Tendsto (fun n => F n (conductanceFloor (M n) x)) atTop (𝓝 (oddTemperature x)) :=
    hU.tendsto_at (⟨x,⟨hx.1.le,hx.2.le⟩⟩ : PC631UnitInterval)
  have hae : (fun z => ENNReal.ofReal (physicalTemperatureEnergyDensity z)) =ᵐ[μ]
      (fun z => liminf (fun n => A n z) atTop) := by
    filter_upwards [rectangleMeasure_ae_mem 0 1 0 1,rectangleMeasure_ae_off_diagonal 0 1 0 1,
      rectangleMeasure_ae_off_reflection 0 1 0 1] with z hz hd hr
    exact (ENNReal.tendsto_ofReal (actualFloorEnergyDensity_limit_profile M F oddTemperature
      hM hF z hz hd hr)).liminf_eq.symm
  have hm (n : ℕ) : Measurable (A n) :=
    ENNReal.continuous_ofReal.measurable.comp (actualFloorEnergyDensity_measurable (M n) (F n))
  have hlo := lintegral_liminf_le (μ := μ) hm (u := atTop)
  rw [← lintegral_congr_ae hae,physicalTemperatureEnergyDensity_total M F hpos hM hleft hright hmin] at hlo
  have he (n : ℕ) : (∫⁻ z,A n z ∂μ)=ENNReal.ofReal
      (∫ z, actualFloorEnergyDensity (M n) (F n) z ∂μ) :=
    (ofReal_integral_eq_lintegral_ofReal (actualFloorEnergyDensity_integrable (M n) (F n) (hpos n))
      (ae_of_all _ (actualFloorEnergyDensity_nonneg (M n) (F n)))).symm
  have hhi : limsup (fun n => ∫⁻ z,A n z ∂μ) atTop ≤ ENNReal.ofReal physicalSharpEnergy := by
    calc
      _ ≤ limsup (fun n => ENNReal.ofReal (2*concreteFullGridEnergy (M n) (F n))) atTop := by
        rw [limsup_eq_iInf_iSup_of_nat,limsup_eq_iInf_iSup_of_nat]
        exact iInf_mono (fun j => iSup_mono (fun k => iSup_mono (fun _ =>
          (he k).le.trans (ENNReal.ofReal_le_ofReal
            (actualFloorEnergyDensity_le_full (M k) (F k) (hpos k))))))
      _ = _ := (physicalGridEnergy_total_limit M F hpos hM hleft hright hmin).limsup_eq
  have h := tendsto_of_le_liminf_of_limsup_le hlo hhi
  simp_rw [he] at h
  have ht := (ENNReal.continuousAt_toReal ENNReal.ofReal_ne_top).tendsto.comp h
  have hnonneg (n : ℕ) : 0≤∫ z, actualFloorEnergyDensity (M n) (F n) z ∂μ :=
    integral_nonneg (actualFloorEnergyDensity_nonneg (M n) (F n))
  change Tendsto (fun n => (ENNReal.ofReal
    (∫ z, actualFloorEnergyDensity (M n) (F n) z ∂μ)).toReal)
    atTop (𝓝 (ENNReal.ofReal physicalSharpEnergy).toReal) at ht
  have hr (n : ℕ) : (ENNReal.ofReal (∫ z, actualFloorEnergyDensity (M n) (F n) z ∂μ)).toReal =
      ∫ z, actualFloorEnergyDensity (M n) (F n) z ∂μ :=
    ENNReal.toReal_ofReal (hnonneg n)
  simp_rw [hr,ENNReal.toReal_ofReal physicalSharpEnergy_pos.le] at ht
  exact ht

theorem physicalGridRightBath_limit
    (M : ℕ → ℕ) (F : ℕ → ℕ → ℝ)
    (hpos : ∀ n,0<M n) (hM : Tendsto M atTop atTop)
    (hleft : ∀ n,F n 0=1) (hright : ∀ n,F n (M n)=0)
    (hmin : ∀ n (g : ℕ → ℝ),g 0=1 → g (M n)=0 →
      concreteFullGridEnergy (M n) (F n)≤concreteFullGridEnergy (M n) g) :
    Tendsto (fun n => concreteRightBathRemainder (M n) (F n)) atTop (𝓝 0) := by
  have h := (physicalGridCurrent_limit M F hpos hM hleft hright hmin).sub
    ((tendsto_const_nhds (x := (1/2:ℝ))).mul (physicalFloorEnergy_integral_limit M F hpos hM hleft hright hmin))
  have hval : physicalSharpEnergy/2-(1/2:ℝ)*physicalSharpEnergy=0 := by ring
  rw [hval] at h
  apply Tendsto.congr' _ h
  filter_upwards [] with n
  rw [concreteFullGridEnergy_eq_integral_plus_bath (M n) (F n) (hpos n)]
  unfold concreteRightBathRemainder
  ring

end
end PC631
