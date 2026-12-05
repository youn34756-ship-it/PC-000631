import PC631.FoldedCorrectedCoefficients
import PC631.PhysicalTemperatureLimit

/-! Strong approximation of the physical form on its zero-trace
domain. The endpoint correction is explicitly a two-mode correction;
no Sobolev density theorem is assumed. -/

open MeasureTheory Filter Set
open scoped Topology ENNReal BigOperators

namespace PC631
noncomputable section

def correctedEnergyDelta (u : BoundedContinuousFunction PC631UnitInterval ℝ) (N : ℕ) : ℝ :=
  (foldedRealCoeff u 1-correctedFirstMode u N/2)^2-(foldedRealCoeff u 1)^2

theorem foldedCorrectedProfile_mode_energy (u : BoundedContinuousFunction PC631UnitInterval ℝ)
    (N : ℕ) (hN : 0<N) (m : ℤ) :
    foldedModeEnergy (foldedCorrectedProfile u N) m =
      (if m∈Finset.Icc (-(N:ℤ)) (N:ℤ) then foldedModeEnergy u m else 0)+
      (if m=1 ∨ m= -1 then correctedEnergyDelta u N else 0) := by
  by_cases hm0 : m=0
  · subst m
    simp only [foldedModeEnergy_zero]
    simp
  by_cases hm1 : m=1
  · subst m
    have he : (1:ℤ)∈Finset.Icc (-(N:ℤ)) (N:ℤ) := by rw [Finset.mem_Icc]; omega
    unfold foldedModeEnergy
    rw [foldedCorrectedProfile_coeff]
    simp only [he,if_true,one_ne_zero,if_false,true_or,sub_zero,
      integerFractionalWeight,Int.cast_one,abs_one,Real.one_rpow,one_mul]
    unfold correctedEnergyDelta
    ring
  by_cases hmn : m= -1
  · subst m
    have he : (-1:ℤ)∈Finset.Icc (-(N:ℤ)) (N:ℤ) := by rw [Finset.mem_Icc]; omega
    have hcoeff : foldedRealCoeff u (-1)=foldedRealCoeff u 1 :=
      congrArg Complex.re (foldedCircleCoeff_even u 1)
    unfold foldedModeEnergy
    rw [foldedCorrectedProfile_coeff]
    simp only [if_pos he, if_neg (by norm_num : (-1:ℤ) ≠ 0),
      if_true, or_true, Int.cast_neg, Int.cast_one, abs_neg, abs_one,
      Real.one_rpow, one_mul, sub_zero]
    rw [hcoeff]
    unfold correctedEnergyDelta
    simp only [integerFractionalWeight, Int.cast_one, abs_one, Real.one_rpow, one_mul]
    ring
  unfold foldedModeEnergy
  rw [foldedCorrectedProfile_coeff]
  simp only [hm0,hm1,hmn,or_self,if_false,sub_zero,add_zero]
  split_ifs <;> ring

theorem foldedCorrectedProfile_mode_summable (u : BoundedContinuousFunction PC631UnitInterval ℝ)
    (N : ℕ) (hN : 0<N) :
    Summable (foldedModeEnergy (foldedCorrectedProfile u N)) := by
  apply summable_of_ne_finset_zero (s := Finset.Icc (-(N:ℤ)) (N:ℤ))
  intro m hm
  have hne : ¬(m=1 ∨ m= -1) := by
    intro h
    apply hm
    rw [Finset.mem_Icc]
    rcases h with rfl | rfl <;> omega
  rw [foldedCorrectedProfile_mode_energy u N hN,if_neg hm,if_neg hne,zero_add]

theorem foldedCorrectedProfile_spectralEnergy (u : BoundedContinuousFunction PC631UnitInterval ℝ)
    (N : ℕ) (hN : 0<N) :
    foldedSpectralEnergy (foldedCorrectedProfile u N)=
      (∑ m ∈ Finset.Icc (-(N:ℤ)) (N:ℤ),foldedModeEnergy u m)+2*correctedEnergyDelta u N := by
  classical
  let S := Finset.Icc (-(N:ℤ)) (N:ℤ)
  let d := correctedEnergyDelta u N
  have hsum : (∑' m : ℤ,if m∈S then foldedModeEnergy u m else 0)=
      ∑ m ∈ S,foldedModeEnergy u m := by
    rw [tsum_eq_sum (s := S) (fun m hm => if_neg hm)]
    exact Finset.sum_congr rfl (fun m hm => if_pos hm)
  let T : Finset ℤ := {1,-1}
  have hT (m : ℤ) : m∈T ↔ m=1 ∨ m= -1 := by simp [T]
  have hsum' : (∑' m : ℤ,if m=1 ∨ m= -1 then d else 0)=2*d := by
    rw [tsum_eq_sum (s := T) (fun m hm => if_neg (fun he => hm ((hT m).2 he)))]
    rw [Finset.sum_congr rfl (fun m hm => if_pos ((hT m).1 hm))]
    norm_num [T] <;> ring
  have hs : Summable (fun m : ℤ => if m∈S then foldedModeEnergy u m else 0) :=
    summable_of_ne_finset_zero (s := S) (fun m hm => if_neg hm)
  have hs' : Summable (fun m : ℤ => if m=1 ∨ m= -1 then d else 0) :=
    summable_of_ne_finset_zero (s := T) (fun m hm => if_neg (fun he => hm ((hT m).2 he)))
  have hfun : (fun m : ℤ => foldedModeEnergy (foldedCorrectedProfile u N) m) =
      (fun m => (if m∈S then foldedModeEnergy u m else 0)+
        (if m=1 ∨ m= -1 then d else 0)) := by
    funext m
    exact foldedCorrectedProfile_mode_energy u N hN m
  unfold foldedSpectralEnergy
  rw [hfun, hs.tsum_add hs', hsum, hsum']

theorem correctedFirstMode_limit (u : BoundedContinuousFunction PC631UnitInterval ℝ)
    (hE : circlePairEnergy (foldedCircle u)≠ ∞)
    (hu0 : u gridUnitZero=0) (hu1 : u gridUnitOne=0) :
    Tendsto (correctedFirstMode u) atTop (𝓝 0) := by
  have h := foldedSpectralTruncation_uniform u hE
  have h0 := h.tendsto_at gridUnitZero
  have h1 := h.tendsto_at gridUnitOne
  rw [hu0] at h0
  rw [hu1] at h1
  change Tendsto (fun n => foldedSpectralTruncation u n 0) atTop (𝓝 0) at h0
  change Tendsto (fun n => foldedSpectralTruncation u n 1) atTop (𝓝 0) at h1
  have ht := (h0.sub h1).div_const (2:ℝ)
  change Tendsto (fun n : ℕ => (foldedSpectralTruncation u n 0-foldedSpectralTruncation u n 1)/2) atTop (𝓝 0)
  simpa [correctedFirstMode] using ht

theorem foldedCorrectedProfile_spectralEnergy_limit
    (u : BoundedContinuousFunction PC631UnitInterval ℝ)
    (hE : circlePairEnergy (foldedCircle u)≠ ∞)
    (hu0 : u gridUnitZero=0) (hu1 : u gridUnitOne=0) :
    Tendsto (fun N : ℕ => foldedSpectralEnergy (foldedCorrectedProfile u N)) atTop
      (𝓝 (foldedSpectralEnergy u)) := by
  have hs := (foldedModeEnergy_summable u hE).hasSum
  change Tendsto (fun S : Finset ℤ => ∑ m ∈ S,foldedModeEnergy u m) atTop
    (𝓝 (foldedSpectralEnergy u)) at hs
  have ht := hs.comp pc631_symmetric_intervals_tendsto
  have hd := (correctedFirstMode_limit u hE hu0 hu1).div_const (2:ℝ)
  have hdelta : Tendsto (correctedEnergyDelta u) atTop (𝓝 0) := by
    have h := (((tendsto_const_nhds (x := foldedRealCoeff u 1)).sub hd).pow 2).sub
      (tendsto_const_nhds (x := (foldedRealCoeff u 1)^2))
    change Tendsto (fun n : ℕ =>
      (foldedRealCoeff u 1 - correctedFirstMode u n / (2:ℝ))^2 -
        (foldedRealCoeff u 1)^2) atTop (𝓝 0)
    simpa only [zero_div, sub_zero, sub_self] using h
  have h := ht.add ((tendsto_const_nhds (x := (2:ℝ))).mul hdelta)
  rw [mul_zero,add_zero] at h
  apply Tendsto.congr' _ h
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
  exact (foldedCorrectedProfile_spectralEnergy u N hN).symm

theorem foldedCorrectedProfile_intervalEnergy_limit
    (u : BoundedContinuousFunction PC631UnitInterval ℝ)
    (hE : physicalIntervalEnergy u≠ ∞) (hu0 : u gridUnitZero=0) (hu1 : u gridUnitOne=0) :
    Tendsto (fun N : ℕ => physicalIntervalEnergy (foldedCorrectedProfile u N)) atTop
      (𝓝 (physicalIntervalEnergy u)) := by
  have hc := physicalIntervalEnergy_finite_circle u hE
  rw [physicalIntervalEnergy_eq_ofReal u (foldedModeEnergy_summable u hc)]
  have h := ENNReal.tendsto_ofReal ((tendsto_const_nhds (x := physicalSpectralScale)).mul
    (foldedCorrectedProfile_spectralEnergy_limit u hc hu0 hu1))
  apply Tendsto.congr' _ h
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
  exact (physicalIntervalEnergy_eq_ofReal _ (foldedCorrectedProfile_mode_summable u N hN)).symm

end
end PC631
