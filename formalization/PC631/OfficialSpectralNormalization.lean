import PC631.PhysicalSpectralMinimizer
import PC631.OfficialTarget

/-! Match the Fourier normalization used in the physical network
with the cosine coefficients in the exact original statement.
This identity is needed for the forced continuum resolvent.
-/

open MeasureTheory Filter Set
open scoped Topology BigOperators ComplexConjugate ENNReal

namespace PC631
noncomputable section

local instance : Fact (0 < (2:ℝ)) := ⟨by norm_num⟩

theorem foldedRealCoeff_cosine_integral
    (u : BoundedContinuousFunction PC631UnitInterval ℝ) (n : ℤ) :
    foldedRealCoeff u n =
      ∫ x in (0:ℝ)..1,foldedUnitReal u x*Real.cos (Real.pi*(n:ℝ)*x) := by
  let f : ℝ → ℂ := fun x =>
    fourier (-n) (x:PhysicalCircle)*foldedCircle u (x:PhysicalCircle)
  let g : ℝ → ℝ := fun x => foldedUnitReal u x*Real.cos (Real.pi*(n:ℝ)*x)
  have hf : Continuous f :=
    (((fourier (-n) : C(PhysicalCircle,ℂ)).continuous.comp
      (AddCircle.continuous_mk' (2:ℝ))).mul
      ((foldedCircle u).continuous.comp (AddCircle.continuous_mk' (2:ℝ))))
  have hg : Continuous g := (foldedUnitReal_continuous u).mul
    (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  have he : (∫ x in (-1:ℝ)..1,(f x).re)=∫ x in (-1:ℝ)..1,g x := by
    apply intervalIntegral.integral_congr
    intro x hx
    have hx' : x∈Icc (-1:ℝ) 1 := by simpa only [uIcc_of_le (by norm_num : (-1:ℝ)≤1)] using hx
    change (fourier (-n) (x:PhysicalCircle)*foldedCircle u (x:PhysicalCircle)).re=
      foldedUnitReal u x*Real.cos (Real.pi*(n:ℝ)*x)
    rw [foldedCircle_coe_closed u x hx',Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,mul_zero,sub_zero,circleFourier_coe_real,Int.cast_neg]
    rw [show Real.pi*(-(n:ℝ))*x=-(Real.pi*(n:ℝ)*x) by ring,Real.cos_neg]
    ring
  have hneg : (∫ x in (-1:ℝ)..0,g x)=∫ x in (0:ℝ)..1,g x := by
    have h := intervalIntegral.integral_comp_neg (f := g) (a := (0:ℝ)) (b := 1)
    have hgneg (x : ℝ) : g (-x)=g x := by
      unfold g
      rw [foldedUnitReal_neg,show Real.pi*(n:ℝ)*(-x)=-(Real.pi*(n:ℝ)*x) by ring,Real.cos_neg]
    simpa only [hgneg,neg_zero] using h.symm
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hg.intervalIntegrable (μ := volume) (-1) 0) (hg.intervalIntegrable (μ := volume) 0 1)
  rw [hneg] at hsplit
  unfold foldedRealCoeff
  rw [fourierCoeff_eq_intervalIntegral (foldedCircle u) n (-1)]
  norm_num only [show (-1:ℝ)+2=1 by norm_num]
  change ((1/2:ℝ) • (∫ x in (-1:ℝ)..1,f x)).re=_
  rw [show ((1/2:ℝ) • (∫ x in (-1:ℝ)..1,f x)).re=
      (1/2:ℝ)*(∫ x in (-1:ℝ)..1,f x).re by
    simpa only [Complex.reCLM_apply,smul_eq_mul] using
      Complex.reCLM.map_smul (1/2:ℝ) (∫ x in (-1:ℝ)..1,f x)]
  have hre := Complex.reCLM.intervalIntegral_comp_comm (hf.intervalIntegrable (μ := volume) (-1) 1)
  change (∫ x in (-1:ℝ)..1,(f x).re)=(∫ x in (-1:ℝ)..1,f x).re at hre
  rw [← hre,he,← hsplit]
  change (1/2:ℝ)*((∫ x in (0:ℝ)..1,g x)+(∫ x in (0:ℝ)..1,g x))=∫ x in (0:ℝ)..1,g x
  ring

theorem official_neumannCosCoeff_folded (u : BoundedContinuousFunction PC631UnitInterval ℝ)
    (n : ℕ) :
    Official.neumannCosCoeff n (foldedUnitReal u)=
      Real.sqrt 2*foldedRealCoeff u (n:ℤ) := by
  rw [foldedRealCoeff_cosine_integral,← intervalIntegral.integral_const_mul]
  unfold Official.neumannCosCoeff
  apply intervalIntegral.integral_congr
  intro x _
  change foldedUnitReal u x*(Real.sqrt 2*Real.cos ((n:ℝ)*Real.pi*x))=
    Real.sqrt 2*(foldedUnitReal u x*Real.cos (Real.pi*(n:ℝ)*x))
  rw [show (n:ℝ)*Real.pi*x=Real.pi*(n:ℝ)*x by ring]
  ring

theorem official_neumann_energy_term (u : BoundedContinuousFunction PC631UnitInterval ℝ)
    (n : ℕ) :
    (((n:ℝ)*Real.pi)^(3/2:ℝ))*(Official.neumannCosCoeff n (foldedUnitReal u))^2=
      (2*Real.pi^(3/2:ℝ))*foldedModeEnergy u (n:ℤ) := by
  rw [official_neumannCosCoeff_folded,mul_pow,Real.sq_sqrt (by norm_num)]
  unfold foldedModeEnergy integerFractionalWeight
  rw [Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg n),
    Real.mul_rpow (Nat.cast_nonneg n) Real.pi_pos.le]
  ring

theorem official_neumann_energy_summable (u : BoundedContinuousFunction PC631UnitInterval ℝ)
    (hE : circlePairEnergy (foldedCircle u)≠ ∞) :
    Summable (fun m : ℕ =>
      (((m+1:ℕ):ℝ)*Real.pi)^(3/2:ℝ)*
        (Official.neumannCosCoeff (m+1) (foldedUnitReal u))^2) := by
  simp_rw [official_neumann_energy_term]
  apply Summable.mul_left
  exact (foldedModeEnergy_summable u hE).comp_injective
    (by intro a b hab; change ((a+1:ℕ):ℤ)=((b+1:ℕ):ℤ) at hab; omega)

theorem official_neumann_energy_eq (u : BoundedContinuousFunction PC631UnitInterval ℝ)
    (hE : circlePairEnergy (foldedCircle u)≠ ∞) :
    Official.neumannFracForm (foldedUnitReal u) (foldedUnitReal u)=
      Real.pi^(3/2:ℝ)*foldedSpectralEnergy u := by
  unfold Official.neumannFracForm foldedSpectralEnergy
  simp_rw [show ∀ a b : ℝ,a*b*b=a*b^2 by intro a b; ring,official_neumann_energy_term]
  rw [tsum_mul_left]
  rw [pc631_even_int_tsum (foldedModeEnergy u) (foldedModeEnergy_summable u hE)
    (foldedModeEnergy_even u),foldedModeEnergy_zero,zero_add]
  have he : (fun n : ℕ => foldedModeEnergy u ((n+1:ℕ):ℤ))=
      fun n : ℕ => foldedModeEnergy u ((n:ℤ)+1) := by funext n; push_cast; rfl
  rw [he]
  ring

end
end PC631
