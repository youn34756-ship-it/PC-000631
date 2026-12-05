import PC631.OfficialSpectralNormalization

/-! The reverse form-domain implication, and definiteness on the
zero-boundary subspace. These permit using the inverse kernel promised
by the original conjecture as a genuine finite-energy competitor. -/

open MeasureTheory Filter Set
open scoped Topology ENNReal BigOperators

namespace PC631
noncomputable section

def officialContinuousProfile (f : ℝ → ℝ) (hf : ContinuousOn f (Icc (0:ℝ) 1)) :
    BoundedContinuousFunction PC631UnitInterval ℝ := by
  letI : CompactSpace PC631UnitInterval := isCompact_iff_compactSpace.mp isCompact_Icc
  exact BoundedContinuousFunction.mkOfCompact
    ⟨fun x => f x.val,continuousOn_iff_continuous_restrict.mp hf⟩

theorem officialContinuousProfile_apply (f : ℝ → ℝ)
    (hf : ContinuousOn f (Icc (0:ℝ) 1)) (x : PC631UnitInterval) :
    officialContinuousProfile f hf x=f x.val := rfl

theorem officialContinuousProfile_folded_eq (f : ℝ → ℝ)
    (hf : ContinuousOn f (Icc (0:ℝ) 1)) (x : ℝ) (hx : x∈Icc (0:ℝ) 1) :
    foldedUnitReal (officialContinuousProfile f hf) x=f x := by
  rw [foldedUnitReal_eq _ _ hx,
    show unitIntervalProfileExtension (officialContinuousProfile f hf) x=
      officialContinuousProfile f hf ⟨x,hx⟩ from unitIntervalProfileExtension_apply _ ⟨x,hx⟩]
  rfl

theorem officialContinuousProfile_coeff (f : ℝ → ℝ)
    (hf : ContinuousOn f (Icc (0:ℝ) 1)) (n : ℕ) :
    Official.neumannCosCoeff n (foldedUnitReal (officialContinuousProfile f hf))=
      Official.neumannCosCoeff n f := by
  unfold Official.neumannCosCoeff
  apply intervalIntegral.integral_congr
  intro x hx
  have hx' : x∈Icc (0:ℝ) 1 := by
    simpa only [uIcc_of_le (by norm_num : (0:ℝ)≤1)] using hx
  change foldedUnitReal (officialContinuousProfile f hf) x * (Real.sqrt 2 * Real.cos ((n:ℝ)*Real.pi*x)) =
    f x * (Real.sqrt 2 * Real.cos ((n:ℝ)*Real.pi*x))
  rw [officialContinuousProfile_folded_eq f hf x hx']

theorem official_domain_mode_summable (u : BoundedContinuousFunction PC631UnitInterval ℝ)
    (hs : Summable (fun m : ℕ =>
      (((m+1:ℕ):ℝ)*Real.pi)^(3/2:ℝ)*
        (Official.neumannCosCoeff (m+1) (foldedUnitReal u))^2)) :
    Summable (foldedModeEnergy u) := by
  simp_rw [official_neumann_energy_term] at hs
  let c : ℝ := 2*Real.pi^(3/2:ℝ)
  have hc : c≠0 := ne_of_gt (by dsimp [c]; positivity)
  have hpos : Summable (fun n : ℕ => foldedModeEnergy u ((n:ℤ)+1)) := by
    have hm := hs.mul_left c⁻¹
    apply hm.congr
    intro n
    change c⁻¹*(c*foldedModeEnergy u ((n+1:ℕ):ℤ))=_
    rw [← mul_assoc,inv_mul_cancel₀ hc,one_mul]
    push_cast
    rfl
  apply Summable.of_add_one_of_neg_add_one hpos
  simpa only [foldedModeEnergy_even] using hpos

theorem officialContinuousProfile_finite (f : ℝ → ℝ) (hf : Official.InDirichletH34 f) :
    physicalIntervalEnergy (officialContinuousProfile f hf.1)≠ ∞ := by
  let u := officialContinuousProfile f hf.1
  have hs : Summable (fun m : ℕ =>
      (((m+1:ℕ):ℝ)*Real.pi)^(3/2:ℝ)*
        (Official.neumannCosCoeff (m+1) (foldedUnitReal u))^2) := by
    simp_rw [show ∀ n : ℕ,Official.neumannCosCoeff n (foldedUnitReal u)=
      Official.neumannCosCoeff n f from officialContinuousProfile_coeff f hf.1]
    exact hf.2.2.2
  rw [physicalIntervalEnergy_eq_ofReal u (official_domain_mode_summable u hs)]
  exact ENNReal.ofReal_ne_top

theorem officialContinuousProfile_zero (f : ℝ → ℝ) (hf : Official.InDirichletH34 f) :
    officialContinuousProfile f hf.1 gridUnitZero=0 := hf.2.1

theorem officialContinuousProfile_one (f : ℝ → ℝ) (hf : Official.InDirichletH34 f) :
    officialContinuousProfile f hf.1 gridUnitOne=0 := hf.2.2.1

theorem foldedSpectralEnergy_zero_profile
    (u : BoundedContinuousFunction PC631UnitInterval ℝ)
    (hE : circlePairEnergy (foldedCircle u)≠ ∞) (h0 : u gridUnitZero=0)
    (hz : foldedSpectralEnergy u=0) :
    ∀ x : PC631UnitInterval,u x=0 := by
  have hc (n : ℤ) (hn : n≠0) : foldedRealCoeff u n=0 := by
    have he := (foldedModeEnergy_summable u hE).sum_le_tsum ({n}:Finset ℤ)
      (fun i _ => foldedModeEnergy_nonneg u i)
    rw [Finset.sum_singleton] at he
    change foldedModeEnergy u n≤foldedSpectralEnergy u at he
    rw [hz] at he
    unfold foldedModeEnergy at he
    by_contra hbad
    exact (not_lt_of_ge he) (mul_pos (integerFractionalWeight_pos n hn) (sq_pos_of_ne_zero hbad))
  have hconst (x : PC631UnitInterval) : u x=foldedRealCoeff u 0 := by
    have h := (foldedRealSeries_hasSum u hE x).tsum_eq
    have hs : (∑' n : ℤ,foldedRealSeriesTerm u x.val n)=
        foldedRealSeriesTerm u x.val 0 := by
      rw [tsum_eq_sum (s := ({0}:Finset ℤ))]
      · rw [Finset.sum_singleton]
      · intro n hn
        unfold foldedRealSeriesTerm
        rw [hc n (by simpa only [Finset.mem_singleton] using hn),zero_mul]
    rw [hs] at h
    unfold foldedRealSeriesTerm at h
    simp only [Int.cast_zero,mul_zero,zero_mul,Real.cos_zero,mul_one] at h
    exact h.symm
  have hzero : foldedRealCoeff u 0=0 := (hconst gridUnitZero).symm.trans h0
  intro x
  exact (hconst x).trans hzero

theorem physicalIntervalEnergy_zero_profile
    (u : BoundedContinuousFunction PC631UnitInterval ℝ)
    (h0 : u gridUnitZero=0) (hz : physicalIntervalEnergy u=0) :
    ∀ x : PC631UnitInterval,u x=0 := by
  have hfin : physicalIntervalEnergy u≠ ∞ := by rw [hz]; exact ENNReal.zero_ne_top
  have hc := physicalIntervalEnergy_finite_circle u hfin
  have he := physicalIntervalEnergy_eq_ofReal u (foldedModeEnergy_summable u hc)
  rw [hz] at he
  have hn : 0≤foldedSpectralEnergy u := tsum_nonneg (foldedModeEnergy_nonneg u)
  have hreal := congrArg ENNReal.toReal he
  rw [ENNReal.toReal_zero,ENNReal.toReal_ofReal (mul_nonneg physicalSpectralScale_pos.le hn)] at hreal
  exact foldedSpectralEnergy_zero_profile u hc h0
    ((mul_eq_zero.mp hreal.symm).resolve_left physicalSpectralScale_pos.ne')

end
end PC631
