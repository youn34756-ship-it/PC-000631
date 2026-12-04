import PC631.PhysicalSpectralCompetitors

/-!
# Identification of the physical variational cluster point

The exact normalized finite cosine competitors converge in energy to
the sharp lower bound. The actual interval energy, not just a formal
spectral expression, therefore forces every continuous variational
cluster point to equal the explicit temperature. This closes the
spectral minimizer identification once the imported proofs compile.
-/

open MeasureTheory Filter Set
open scoped Topology ENNReal BigOperators

namespace PC631
noncomputable section

def physicalIntervalEnergy (u : BoundedContinuousFunction PC631UnitInterval ℝ) : ℝ≥0∞ :=
  ∫⁻ z, ENNReal.ofReal (imageKernel matchedKernelPrefactor z.1 z.2*
    (unitIntervalProfileExtension u z.1-unitIntervalProfileExtension u z.2)^2)
    ∂rectangleMeasure 0 1 0 1

theorem physicalIntervalEnergy_eq_circle (u : BoundedContinuousFunction PC631UnitInterval ℝ) :
    physicalIntervalEnergy u =
      ENNReal.ofReal (2*matchedKernelPrefactor)*circlePairEnergy (foldedCircle u) := by
  unfold physicalIntervalEnergy
  rw [physicalIntervalEnergy_spectral,← circlePairEnergy_spectral]

theorem physicalEnergyPrefactor_pos : 0<2*matchedKernelPrefactor := by
  unfold matchedKernelPrefactor
  positivity

def physicalSpectralScale : ℝ := (2*matchedKernelPrefactor)*circleSpectralConstant

theorem physicalSpectralScale_pos : 0<physicalSpectralScale :=
  mul_pos physicalEnergyPrefactor_pos circleSpectralConstant_pos

theorem physicalIntervalEnergy_eq_ofReal (u : BoundedContinuousFunction PC631UnitInterval ℝ)
    (hs : Summable (foldedModeEnergy u)) :
    physicalIntervalEnergy u=ENNReal.ofReal (physicalSpectralScale*foldedSpectralEnergy u) := by
  rw [physicalIntervalEnergy_eq_circle,circlePairEnergy_eq_ofReal_spectral u hs,
    ← ENNReal.ofReal_mul physicalEnergyPrefactor_pos.le]
  congr 1
  unfold physicalSpectralScale
  ring

theorem physicalIntervalEnergy_finite_circle (u : BoundedContinuousFunction PC631UnitInterval ℝ)
    (h : physicalIntervalEnergy u≠∞) :
    circlePairEnergy (foldedCircle u)≠∞ := by
  intro he
  apply h
  rw [physicalIntervalEnergy_eq_circle,he,ENNReal.mul_top
    (ne_of_gt (ENNReal.ofReal_pos.mpr physicalEnergyPrefactor_pos))]

theorem partialTemperature_intervalEnergy (N : ℕ) (hN : 0<N) :
    physicalIntervalEnergy (partialTemperatureProfile N hN)=
      ENNReal.ofReal (physicalSpectralScale*(1/(8*oddPartialWeight N))) := by
  rw [physicalIntervalEnergy_eq_ofReal _ (partialTemperature_mode_summable N hN),
    partialTemperature_spectralEnergy N hN]

/-- The Bochner energy of a finite competitor is at most its actual
nonnegative extended energy. In particular this comparison does not
assume finiteness for the unknown minimizing limit. -/
theorem partialTemperature_integral_le_intervalEnergy (N : ℕ) (hN : 0<N) :
    ENNReal.ofReal (∫ z, imageKernel matchedKernelPrefactor z.1 z.2*
      (oddPartialTemperature N z.1-oddPartialTemperature N z.2)^2
      ∂rectangleMeasure 0 1 0 1) ≤ physicalIntervalEnergy (partialTemperatureProfile N hN) := by
  let μ := rectangleMeasure 0 1 0 1
  let F : ℝ × ℝ → ℝ := fun z => imageKernel matchedKernelPrefactor z.1 z.2*
      (oddPartialTemperature N z.1-oddPartialTemperature N z.2)^2
  have he : (∫⁻ z, ENNReal.ofReal (F z) ∂μ)=physicalIntervalEnergy (partialTemperatureProfile N hN) := by
    unfold physicalIntervalEnergy
    apply lintegral_congr_ae
    filter_upwards [rectangleMeasure_ae_mem 0 1 0 1] with z hz
    have hx : z.1 ∈ Ioo (0:ℝ) 1 := hz.1
    have hy : z.2 ∈ Ioo (0:ℝ) 1 := hz.2
    let x : PC631UnitInterval := ⟨z.1,⟨hx.1.le,hx.2.le⟩⟩
    let y : PC631UnitInterval := ⟨z.2,⟨hy.1.le,hy.2.le⟩⟩
    have hX := unitIntervalProfileExtension_apply (partialTemperatureProfile N hN) x
    have hY := unitIntervalProfileExtension_apply (partialTemperatureProfile N hN) y
    change unitIntervalProfileExtension (partialTemperatureProfile N hN) z.1 =
      oddPartialTemperature N z.1 at hX
    change unitIntervalProfileExtension (partialTemperatureProfile N hN) z.2 =
      oddPartialTemperature N z.2 at hY
    rw [hX,hY]
  change ENNReal.ofReal (∫ z,F z ∂μ) ≤ _
  rw [← he]
  by_cases hI : Integrable F μ
  · rw [ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ (fun z =>
      mul_nonneg (imageKernel_nonneg _ _ _ (by unfold matchedKernelPrefactor; positivity)) (sq_nonneg _)))]
  · rw [integral_undef hI,ENNReal.ofReal_zero]
    exact bot_le

theorem partialTemperature_intervalEnergy_limit :
    Tendsto (fun n : ℕ => physicalIntervalEnergy (partialTemperatureProfile (n+1) (by omega)))
      atTop (𝓝 (ENNReal.ofReal (physicalSpectralScale*(1/(8*oddWeightSum))))) := by
  have hM : Tendsto (fun n : ℕ => n+1) atTop atTop := by
    apply tendsto_atTop_mono' atTop _ tendsto_id
    exact Eventually.of_forall (fun n => Nat.le_succ n)
  have hW := oddPartialWeight_limit.comp hM
  have hd : Tendsto (fun n : ℕ => 8*oddPartialWeight (n+1)) atTop (𝓝 (8*oddWeightSum)) :=
    (tendsto_const_nhds (x := (8:ℝ))).mul hW
  have hv := (tendsto_const_nhds (x := (1:ℝ))).div hd
    (mul_ne_zero (by norm_num) oddWeightSum_pos.ne')
  have h := ENNReal.tendsto_ofReal ((tendsto_const_nhds (x := physicalSpectralScale)).mul hv)
  apply Tendsto.congr' _ h
  filter_upwards [] with n
  exact (partialTemperature_intervalEnergy (n+1) (by omega)).symm

/-- Every actual interval profile beating all endpoint-preserving
Lipschitz competitors equals the explicit odd-series temperature.
The comparison itself supplies the missing finite-energy premise. -/
theorem physicalVariationalCluster_temperature
    (u : BoundedContinuousFunction PC631UnitInterval ℝ)
    (h0 : u gridUnitZero=1) (h1 : u gridUnitOne=0)
    (hcomp : ∀ (v : ℝ → ℝ) (L : NNReal), LipschitzWith L v → v 0=1 → v 1=0 →
      physicalIntervalEnergy u ≤ ENNReal.ofReal
        (∫ z, imageKernel matchedKernelPrefactor z.1 z.2*(v z.1-v z.2)^2
          ∂rectangleMeasure 0 1 0 1)) :
    ∀ x : PC631UnitInterval,u x=oddTemperature x.val := by
  have hbound (n : ℕ) : physicalIntervalEnergy u ≤
      physicalIntervalEnergy (partialTemperatureProfile (n+1) (by omega)) :=
    (hcomp (oddPartialTemperature (n+1)) (partialLipschitz (n+1))
      (oddPartialTemperature_lipschitz (n+1) (by omega))
      (oddPartialTemperature_zero _) (oddPartialTemperature_one _ (by omega))).trans
      (partialTemperature_integral_le_intervalEnergy (n+1) (by omega))
  have hlim : physicalIntervalEnergy u ≤ ENNReal.ofReal (physicalSpectralScale*(1/(8*oddWeightSum))) :=
    ge_of_tendsto' partialTemperature_intervalEnergy_limit hbound
  have hfinite : physicalIntervalEnergy u≠∞ :=
    ne_of_lt (hlim.trans_lt ENNReal.ofReal_lt_top)
  have hE := physicalIntervalEnergy_finite_circle u hfinite
  rw [physicalIntervalEnergy_eq_ofReal u (foldedModeEnergy_summable u hE)] at hlim
  have hnonneg : 0≤foldedSpectralEnergy u :=
    tsum_nonneg (foldedModeEnergy_nonneg u)
  have hright : 0≤physicalSpectralScale*(1/(8*oddWeightSum)) := by positivity [physicalSpectralScale_pos,oddWeightSum_pos]
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlim
  rw [ENNReal.toReal_ofReal (mul_nonneg physicalSpectralScale_pos.le hnonneg),
    ENNReal.toReal_ofReal hright] at hreal
  have hsharp : foldedSpectralEnergy u≤1/(8*oddWeightSum) := by
    by_contra! hbad
    exact (not_lt_of_ge hreal) (mul_lt_mul_of_pos_left hbad physicalSpectralScale_pos)
  exact foldedSpectralEnergy_sharp_temperature u hE h0 h1 hsharp

/-- There exists a subsequence of the genuine finite-grid minimizers
converging uniformly to the explicit continuum temperature. -/
theorem concreteGrid_minimizer_temperature_subseq (F : ℕ → ℕ → ℝ)
    (hleft : ∀ n,F n 0=1) (hright : ∀ n,F n (n+1)=0)
    (hmin : ∀ n (g : ℕ → ℝ), g 0=1 → g (n+1)=0 →
      concreteFullGridEnergy (n+1) (F n)≤concreteFullGridEnergy (n+1) g) :
    ∃ s : ℕ → ℕ, StrictMono s ∧
      TendstoUniformly (fun n (x : PC631UnitInterval) =>
        F (s n) (conductanceFloor (s n+1) x.val))
        (fun x => oddTemperature x.val) atTop := by
  obtain ⟨u,s,hs,hU,h0,h1,hcomp⟩ := concreteGrid_minimizer_subseq F hleft hright hmin
  have he : (⇑u)=(fun x : PC631UnitInterval => oddTemperature x.val) :=
    funext (physicalVariationalCluster_temperature u h0 h1 hcomp)
  rw [he] at hU
  exact ⟨s,hs,hU⟩

end
end PC631
