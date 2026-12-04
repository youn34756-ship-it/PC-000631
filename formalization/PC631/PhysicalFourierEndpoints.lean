import PC631.PhysicalIntervalSpectral
import PC631.OddSpectralMinimization

/-!
# Endpoint constraints in the actual Fourier coordinates

A finite physical circle energy implies absolute convergence of its
Fourier coefficients. The reflected real profile has real, even
coefficients. Evaluating its absolutely convergent Fourier expansion
at the two endpoints then gives the exact odd-frequency sum, without
assuming a spectral representation of the profile as an extra axiom.
-/

open MeasureTheory Filter Set ContinuousMap
open scoped Topology ENNReal BigOperators ComplexConjugate

set_option maxHeartbeats 1200000

namespace PC631
noncomputable section

local instance : Fact (0 < (2:ℝ)) := ⟨by norm_num⟩

local instance : physicalCircleMeasure.IsNegInvariant := by
  unfold physicalCircleMeasure
  infer_instance

theorem foldedCircle_real_representative (x : PhysicalCircle) :
    ∃ t : ℝ, t ∈ Icc (-1:ℝ) 1 ∧ (t:PhysicalCircle)=x := by
  let t := AddCircle.equivIoc (2:ℝ) (-1) x
  have ht := t.property
  change -1 < (t:ℝ) ∧ (t:ℝ) ≤ (-1:ℝ)+2 at ht
  exact ⟨t.val,⟨ht.1.le,by linarith [ht.2]⟩,AddCircle.coe_equivIoc⟩

theorem foldedCircle_even (u : BoundedContinuousFunction PC631UnitInterval ℝ)
    (x : PhysicalCircle) :
    foldedCircle u (-x)=foldedCircle u x := by
  obtain ⟨t,ht,htx⟩ := foldedCircle_real_representative x
  rw [← htx,← AddCircle.coe_neg]
  have hn : -t ∈ Icc (-1:ℝ) 1 := ⟨by linarith [ht.2],by linarith [ht.1]⟩
  rw [foldedCircle_coe_closed u (-t) hn,foldedCircle_coe_closed u t ht,foldedUnitReal_neg]

theorem foldedCircle_conj (u : BoundedContinuousFunction PC631UnitInterval ℝ)
    (x : PhysicalCircle) :
    conj (foldedCircle u x)=foldedCircle u x := by
  obtain ⟨t,ht,htx⟩ := foldedCircle_real_representative x
  rw [← htx,foldedCircle_coe_closed u t ht]
  simp

theorem circleFourier_neg_argument (n : ℤ) (x : PhysicalCircle) :
    fourier n (-x)=fourier (-n) x := by
  simp only [fourier_apply,zsmul_neg,neg_zsmul]

theorem foldedCircleCoeff_even (u : BoundedContinuousFunction PC631UnitInterval ℝ)
    (n : ℤ) :
    fourierCoeff (foldedCircle u) (-n)=fourierCoeff (foldedCircle u) n := by
  unfold fourierCoeff
  change (∫ x, fourier (-(-n)) x*foldedCircle u x ∂physicalCircleMeasure) =
    ∫ x, fourier (-n) x*foldedCircle u x ∂physicalCircleMeasure
  rw [neg_neg]
  have h := integral_neg_eq_self
    (fun x : PhysicalCircle => fourier (-n) x*foldedCircle u x) physicalCircleMeasure
  rw [← h]
  apply integral_congr_ae
  filter_upwards [] with x
  rw [circleFourier_neg_argument,neg_neg,foldedCircle_even]

theorem foldedCircleCoeff_conj (u : BoundedContinuousFunction PC631UnitInterval ℝ)
    (n : ℤ) :
    conj (fourierCoeff (foldedCircle u) n)=fourierCoeff (foldedCircle u) n := by
  -- Use the conjugate of the original n coefficient, not an assumed reality of c_n.
  have he : conj (fourierCoeff (foldedCircle u) n) =
      fourierCoeff (foldedCircle u) (-n) := by
    unfold fourierCoeff
    change conj (∫ x, fourier (-n) x*foldedCircle u x ∂physicalCircleMeasure) =
      ∫ x, fourier (-(-n)) x*foldedCircle u x ∂physicalCircleMeasure
    rw [← integral_conj,neg_neg]
    apply integral_congr_ae
    filter_upwards [] with x
    rw [map_mul,← fourier_neg,neg_neg,foldedCircle_conj]
  exact he.trans (foldedCircleCoeff_even u n)

theorem foldedCircleCoeff_im_zero (u : BoundedContinuousFunction PC631UnitInterval ℝ)
    (n : ℤ) : (fourierCoeff (foldedCircle u) n).im=0 := by
  have h := congrArg Complex.im (foldedCircleCoeff_conj u n)
  simp only [Complex.conj_im] at h
  linarith

theorem foldedCircleCoeff_norm_sq (u : BoundedContinuousFunction PC631UnitInterval ℝ)
    (n : ℤ) :
    ‖fourierCoeff (foldedCircle u) n‖^2=(fourierCoeff (foldedCircle u) n).re^2 := by
  rw [Complex.sq_norm,Complex.normSq_apply,foldedCircleCoeff_im_zero]
  ring

theorem circleFourier_at_one (n : ℤ) :
    fourier n ((1:ℝ):PhysicalCircle)=(-1:ℂ)^n := by
  rw [fourier_coe_apply]
  have he : (2:ℂ)*(Real.pi:ℂ)*Complex.I*(n:ℂ)*((1:ℝ):ℂ)/((2:ℝ):ℂ) =
      (n:ℂ)*((Real.pi:ℂ)*Complex.I) := by norm_num; ring
  rw [he,Complex.exp_int_mul,Complex.exp_pi_mul_I]

theorem circleFourier_at_one_even (n : ℕ) :
    fourier (2*(n:ℤ)) ((1:ℝ):PhysicalCircle)=1 := by
  rw [circleFourier_at_one,zpow_mul]
  norm_num

theorem circleFourier_at_one_odd (n : ℕ) :
    fourier (2*(n:ℤ)+1) ((1:ℝ):PhysicalCircle)=-1 := by
  rw [circleFourier_at_one,zpow_add₀ (by norm_num : (-1:ℂ)≠0),zpow_mul]
  norm_num

theorem foldedCircle_left_endpoint (u : BoundedContinuousFunction PC631UnitInterval ℝ) :
    foldedCircle u 0 = (u gridUnitZero:ℂ) := by
  have h := foldedCircle_coe_closed u 0 (by norm_num : (0:ℝ) ∈ Icc (-1) 1)
  have h0 : foldedUnitPoint 0=gridUnitZero := by
    apply Subtype.ext
    norm_num [foldedUnitPoint,gridUnitZero]
  rw [AddCircle.coe_zero,foldedUnitReal,h0] at h
  exact h

theorem foldedCircle_right_endpoint (u : BoundedContinuousFunction PC631UnitInterval ℝ) :
    foldedCircle u ((1:ℝ):PhysicalCircle) = (u gridUnitOne:ℂ) := by
  have h := foldedCircle_coe_closed u 1 (by norm_num : (1:ℝ) ∈ Icc (-1) 1)
  have h1 : foldedUnitPoint 1=gridUnitOne := by
    apply Subtype.ext
    norm_num [foldedUnitPoint,gridUnitOne]
  rw [foldedUnitReal,h1] at h
  exact h

def integerFractionalWeight (n : ℤ) : ℝ := |(n:ℝ)|^(3/2:ℝ)

theorem integerFractionalWeight_nonneg (n : ℤ) : 0 ≤ integerFractionalWeight n :=
  Real.rpow_nonneg (abs_nonneg _) _

theorem integerFractionalWeight_pos (n : ℤ) (hn : n≠0) :
    0 < integerFractionalWeight n := by
  unfold integerFractionalWeight
  exact Real.rpow_pos_of_pos (abs_pos.mpr (by exact_mod_cast hn)) _

theorem integerInverseFractionalWeight_summable :
    Summable (fun n : ℤ => 1/integerFractionalWeight n) := by
  unfold integerFractionalWeight
  simpa only [zero_add,add_zero] using
    (Real.summable_one_div_int_add_rpow 0 (3/2:ℝ)).mpr (by norm_num)

def circleSpectralConstant : ℝ := Real.pi^(3/2:ℝ)*fractionalModeConstant

theorem circleSpectralConstant_pos : 0 < circleSpectralConstant := by
  unfold circleSpectralConstant
  exact mul_pos (Real.rpow_pos_of_pos Real.pi_pos _) fractionalModeConstant_pos

theorem physicalCircleModeWeight_factored (n : ℤ) :
    physicalCircleModeWeight n =
      ENNReal.ofReal (circleSpectralConstant*integerFractionalWeight n) := by
  rw [physicalCircleModeWeight_eq]
  unfold circleSpectralConstant integerFractionalWeight
  rw [Real.mul_rpow Real.pi_pos.le (abs_nonneg _)]
  congr 1
  ring

theorem circle_energy_weighted_coeff_summable (f : C(PhysicalCircle,ℂ))
    (hE : circlePairEnergy f≠∞) :
    Summable (fun n : ℤ => integerFractionalWeight n*‖fourierCoeff f n‖^2) := by
  have hfin : (∑' n : ℤ, physicalCircleModeWeight n*
      ENNReal.ofReal (‖fourierCoeff f n‖^2)) ≠ ∞ := by
    rw [← circlePairEnergy_spectral]
    exact hE
  have hs := ENNReal.summable_toReal hfin
  have he (n : ℤ) : (physicalCircleModeWeight n*ENNReal.ofReal (‖fourierCoeff f n‖^2)).toReal =
      circleSpectralConstant*(integerFractionalWeight n*‖fourierCoeff f n‖^2) := by
    rw [physicalCircleModeWeight_factored,ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (mul_nonneg circleSpectralConstant_pos.le (integerFractionalWeight_nonneg n)),
      ENNReal.toReal_ofReal (sq_nonneg _)]
    ring
  simp_rw [he] at hs
  apply (hs.mul_left circleSpectralConstant⁻¹).congr
  intro n
  rw [← mul_assoc,inv_mul_cancel₀ circleSpectralConstant_pos.ne',one_mul]

theorem circle_weighted_coeff_norm_bound (f : C(PhysicalCircle,ℂ))
    (n : ℤ) (hn : n≠0) :
    ‖fourierCoeff f n‖ ≤ (1/2:ℝ)*
      (integerFractionalWeight n*‖fourierCoeff f n‖^2+1/integerFractionalWeight n) := by
  let d := integerFractionalWeight n
  let a := ‖fourierCoeff f n‖
  have hd : 0<d := integerFractionalWeight_pos n hn
  have h : 0 ≤ (d*a-1)^2/d := div_nonneg (sq_nonneg _) hd.le
  have he : (d*a-1)^2/d=d*a^2+1/d-2*a := by
    field_simp [hd.ne'] <;> ring
  rw [he] at h
  change a ≤ (1/2:ℝ)*(d*a^2+1/d)
  linarith

/-- Finite nonlocal physical energy implies absolute Fourier convergence. -/
theorem circle_energy_coeff_summable (f : C(PhysicalCircle,ℂ))
    (hE : circlePairEnergy f≠∞) :
    Summable (fourierCoeff f) := by
  apply Summable.of_norm_bounded_eventually
    (((circle_energy_weighted_coeff_summable f hE).add
      integerInverseFractionalWeight_summable).mul_left (1/2:ℝ))
  filter_upwards [eventually_cofinite_ne (0:ℤ)] with n hn
  exact circle_weighted_coeff_norm_bound f n hn

def oddEndpointDifference (u : BoundedContinuousFunction PC631UnitInterval ℝ)
    (n : ℤ) : ℝ :=
  (fourierCoeff (foldedCircle u) n*(1-fourier n ((1:ℝ):PhysicalCircle))).re

theorem oddEndpointDifference_even (u : BoundedContinuousFunction PC631UnitInterval ℝ)
    (n : ℤ) :
    oddEndpointDifference u (-n)=oddEndpointDifference u n := by
  have hone : ((-1:ℝ):PhysicalCircle)=((1:ℝ):PhysicalCircle) := by
    have h := physicalCircle_add_period (-1) 1
    rw [show (-1:ℝ)+2*((1:ℤ):ℝ)=1 by norm_num] at h
    exact h.symm
  unfold oddEndpointDifference
  rw [foldedCircleCoeff_even,← circleFourier_neg_argument,← AddCircle.coe_neg,hone]

theorem oddEndpointDifference_even_nat (u : BoundedContinuousFunction PC631UnitInterval ℝ)
    (n : ℕ) :
    oddEndpointDifference u (2*(n:ℤ))=0 := by
  unfold oddEndpointDifference
  rw [circleFourier_at_one_even,sub_self,mul_zero]
  rfl

theorem oddEndpointDifference_odd_nat (u : BoundedContinuousFunction PC631UnitInterval ℝ)
    (n : ℕ) :
    oddEndpointDifference u (2*(n:ℤ)+1)=
      2*(fourierCoeff (foldedCircle u) (2*(n:ℤ)+1)).re := by
  unfold oddEndpointDifference
  rw [circleFourier_at_one_odd]
  norm_num [Complex.mul_re,Complex.sub_re,Complex.sub_im]
  <;> ring

theorem oddEndpointDifference_hasSum (u : BoundedContinuousFunction PC631UnitInterval ℝ)
    (hE : circlePairEnergy (foldedCircle u)≠∞)
    (h0 : u gridUnitZero=1) (h1 : u gridUnitOne=0) :
    HasSum (oddEndpointDifference u) 1 := by
  let f := foldedCircle u
  have hs := circle_energy_coeff_summable f hE
  have hleft := has_pointwise_sum_fourier_series_of_summable hs (0:PhysicalCircle)
  have hright := has_pointwise_sum_fourier_series_of_summable hs ((1:ℝ):PhysicalCircle)
  have h := hleft.sub hright
  simp only [smul_eq_mul,fourier_eval_zero,mul_one] at h
  have he : (fun n : ℤ => fourierCoeff f n-fourierCoeff f n*fourier n ((1:ℝ):PhysicalCircle)) =
      fun n => fourierCoeff f n*(1-fourier n ((1:ℝ):PhysicalCircle)) := by
    funext n
    ring
  rw [he] at h
  have hl : f 0=1 := by
    change foldedCircle u 0=1
    rw [foldedCircle_left_endpoint,h0,Complex.ofReal_one]
  have hr : f ((1:ℝ):PhysicalCircle)=0 := by
    change foldedCircle u ((1:ℝ):PhysicalCircle)=0
    rw [foldedCircle_right_endpoint,h1,Complex.ofReal_zero]
  rw [hl,hr,sub_zero] at h
  have hre := Complex.reCLM.hasSum h
  exact hre

/-- The exact endpoint constraint on the odd positive-frequency
coefficients of the actual folded profile. -/
theorem foldedCircle_odd_endpoint_sum (u : BoundedContinuousFunction PC631UnitInterval ℝ)
    (hE : circlePairEnergy (foldedCircle u)≠∞)
    (h0 : u gridUnitZero=1) (h1 : u gridUnitOne=0) :
    (∑' n : ℕ, (fourierCoeff (foldedCircle u) (2*(n:ℤ)+1)).re)=1/4 := by
  let D := oddEndpointDifference u
  have hD : HasSum D 1 := oddEndpointDifference_hasSum u hE h0 h1
  have hnat : Summable (fun n : ℕ => D (n:ℤ)) :=
    hD.summable.comp_injective Nat.cast_injective
  have hsucc : Summable (fun n : ℕ => D ((n:ℤ)+1)) := by
    simpa only [Nat.cast_add,Nat.cast_one] using (summable_nat_add_iff 1).2 hnat
  have hd0 : D 0=0 := by
    simpa using oddEndpointDifference_even_nat u 0
  have hshift : (∑' n : ℕ,D ((n:ℤ)+1))=∑' n : ℕ,D (n:ℤ) := by
    have h := hnat.tsum_eq_zero_add
    simp only [Nat.cast_zero,Nat.cast_add,Nat.cast_one,hd0,zero_add] at h
    exact h.symm
  have hpair : (∑' n : ℤ,D n)=2*∑' n : ℕ,D (n:ℤ) := by
    rw [← tsum_nat_add_neg_add_one hD.summable]
    simp_rw [show ∀ n : ℤ,D (-n)=D n from oddEndpointDifference_even u]
    rw [hnat.tsum_add hsucc,hshift,two_mul]
  have heven : Summable (fun n : ℕ => D ((2*n:ℕ):ℤ)) :=
    hnat.comp_injective (by intro a b h; change 2*a=2*b at h; omega)
  have hodd : Summable (fun n : ℕ => D ((2*n+1:ℕ):ℤ)) :=
    hnat.comp_injective (by intro a b h; change 2*a+1=2*b+1 at h; omega)
  have hnatSplit : (∑' n : ℕ,D (n:ℤ)) =
      2*∑' n : ℕ,(fourierCoeff (foldedCircle u) (2*(n:ℤ)+1)).re := by
    rw [← tsum_even_add_odd heven hodd]
    have hzero : (fun n : ℕ => D ((2*n:ℕ):ℤ))=fun _ => (0:ℝ) := by
      funext n
      push_cast
      exact oddEndpointDifference_even_nat u n
    have hoddEq : (fun n : ℕ => D ((2*n+1:ℕ):ℤ)) =
        fun n : ℕ => 2*(fourierCoeff (foldedCircle u) (2*(n:ℤ)+1)).re := by
      funext n
      push_cast
      exact oddEndpointDifference_odd_nat u n
    rw [hzero,hoddEq,tsum_zero,zero_add,tsum_mul_left]
  rw [hD.tsum_eq,hnatSplit] at hpair
  linarith

end
end PC631
