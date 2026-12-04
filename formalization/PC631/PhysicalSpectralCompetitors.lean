import PC631.PhysicalSpectralMinimizer

/-!
# Normalized finite cosine competitors

Every normalized finite truncation is a genuine Lipschitz competitor
with the two exact endpoint values. Orthogonality of the actual
circle characters computes its physical energy without invoking a
density theorem or assuming that the infinite minimizer is Lipschitz.
-/

open MeasureTheory Filter Set ContinuousMap
open scoped Topology ENNReal BigOperators ComplexConjugate

set_option maxHeartbeats 1800000

namespace PC631
noncomputable section

local instance : Fact (0 < (2:ℝ)) := ⟨by norm_num⟩

def partialOddAmplitude (N n : ℕ) : ℝ :=
  (1/4:ℝ)/oddPartialWeight N*oddWeight n

theorem oddPartialTemperature_cosine (N : ℕ) (hN : 0<N) (x : ℝ) :
    oddPartialTemperature N x=1/2+
      ∑ n ∈ Finset.range N, 2*partialOddAmplitude N n*Real.cos (Real.pi*oddMode n*x) := by
  have hW := (oddPartialWeight_pos N hN).ne'
  have hsum : (∑ n ∈ Finset.range N, oddTerm x n) =
      oddPartialWeight N-(∑ n ∈ Finset.range N, Real.cos (Real.pi*oddMode n*x)*oddWeight n) := by
    unfold oddPartialWeight
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro n _
    unfold oddTerm
    ring
  unfold oddPartialTemperature
  rw [hsum]
  have hcos : (∑ n ∈ Finset.range N, 2*partialOddAmplitude N n*Real.cos (Real.pi*oddMode n*x)) =
      (1/(2*oddPartialWeight N))*(∑ n ∈ Finset.range N, Real.cos (Real.pi*oddMode n*x)*oddWeight n) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n _
    unfold partialOddAmplitude
    field_simp <;> ring
  rw [hcos]
  generalize (∑ n ∈ Finset.range N, Real.cos (Real.pi*oddMode n*x)*oddWeight n)=C
  field_simp [hW] <;> ring

def partialLipschitzReal (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.range N, |2*partialOddAmplitude N n| *(Real.pi*oddMode n)

theorem partialLipschitzReal_nonneg (N : ℕ) : 0≤partialLipschitzReal N :=
  Finset.sum_nonneg (fun n _ => mul_nonneg (abs_nonneg _)
    (mul_nonneg Real.pi_pos.le (oddMode_pos n).le))

def partialLipschitz (N : ℕ) : NNReal :=
  ⟨partialLipschitzReal N,partialLipschitzReal_nonneg N⟩

theorem oddPartialTemperature_lipschitz (N : ℕ) (hN : 0<N) :
    LipschitzWith (partialLipschitz N) (oddPartialTemperature N) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq,Real.dist_eq,oddPartialTemperature_cosine N hN x,
    oddPartialTemperature_cosine N hN y]
  rw [show (1/2:ℝ)+(∑ n ∈ Finset.range N,2*partialOddAmplitude N n*
      Real.cos (Real.pi*oddMode n*x))-(1/2+∑ n ∈ Finset.range N,
        2*partialOddAmplitude N n*Real.cos (Real.pi*oddMode n*y)) =
      ∑ n ∈ Finset.range N, (2*partialOddAmplitude N n*
        Real.cos (Real.pi*oddMode n*x)-2*partialOddAmplitude N n*
        Real.cos (Real.pi*oddMode n*y)) by rw [Finset.sum_sub_distrib]; ring]
  calc
    _ ≤ ∑ n ∈ Finset.range N, |2*partialOddAmplitude N n*
        Real.cos (Real.pi*oddMode n*x)-2*partialOddAmplitude N n*
        Real.cos (Real.pi*oddMode n*y)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ n ∈ Finset.range N, (|2*partialOddAmplitude N n| *(Real.pi*oddMode n))*|x-y| := by
      apply Finset.sum_le_sum
      intro n _
      rw [← mul_sub,abs_mul]
      have h := Real.abs_cos_sub_cos_le (Real.pi*oddMode n*x) (Real.pi*oddMode n*y)
      rw [show Real.pi*oddMode n*x-Real.pi*oddMode n*y=Real.pi*oddMode n*(x-y) by ring,
        abs_mul,abs_of_nonneg (mul_nonneg Real.pi_pos.le (oddMode_pos n).le)] at h
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left h (abs_nonneg (2*partialOddAmplitude N n))
    _ = _ := by
      rw [← Finset.sum_mul]
      rfl

theorem oddPartialTemperature_neg (N : ℕ) (x : ℝ) :
    oddPartialTemperature N (-x)=oddPartialTemperature N x := by
  unfold oddPartialTemperature
  congr 2
  apply Finset.sum_congr rfl
  intro n _
  unfold oddTerm
  rw [mul_neg,Real.cos_neg]

def partialTemperatureProfile (N : ℕ) (hN : 0<N) :
    BoundedContinuousFunction PC631UnitInterval ℝ := by
  letI : CompactSpace PC631UnitInterval := isCompact_iff_compactSpace.mp isCompact_Icc
  exact BoundedContinuousFunction.mkOfCompact
    ⟨fun x => oddPartialTemperature N x.val,
      (oddPartialTemperature_lipschitz N hN).continuous.comp continuous_subtype_val⟩

theorem partialTemperatureProfile_apply (N : ℕ) (hN : 0<N) (x : PC631UnitInterval) :
    partialTemperatureProfile N hN x=oddPartialTemperature N x.val := rfl

def partialCircleTerm (N n : ℕ) : PhysicalCircle → ℂ :=
  fun x => (partialOddAmplitude N n:ℂ)*
    (fourier (2*(n:ℤ)+1) x+fourier (-(2*(n:ℤ)+1)) x)

def partialCircleFunction (N : ℕ) : PhysicalCircle → ℂ :=
  fun x => (1/2:ℂ)+∑ n ∈ Finset.range N, partialCircleTerm N n x

theorem partialCircleTerm_continuous (N n : ℕ) :
    Continuous (partialCircleTerm N n) :=
  continuous_const.mul (((fourier (2*(n:ℤ)+1) : C(PhysicalCircle,ℂ)).continuous).add
    ((fourier (-(2*(n:ℤ)+1)) : C(PhysicalCircle,ℂ)).continuous))

theorem partialCircleFunction_coe (N : ℕ) (hN : 0<N) (x : ℝ) :
    partialCircleFunction N (x:PhysicalCircle)=(oddPartialTemperature N x:ℂ) := by
  have hterm (n : ℕ) :
      partialCircleTerm N n (x:PhysicalCircle) =
        ((2*partialOddAmplitude N n*Real.cos (Real.pi*oddMode n*x):ℝ):ℂ) := by
    let c : ℝ := partialOddAmplitude N n
    let z : ℂ := fourier (2*(n:ℤ)+1) (x:PhysicalCircle)
    have hz : z.re=Real.cos (Real.pi*oddMode n*x) := by
      unfold z
      rw [circleFourier_coe_real]
      push_cast
      rfl
    unfold partialCircleTerm
    rw [fourier_neg]
    change (c:ℂ)*(z+conj z)=((2*c*Real.cos (Real.pi*oddMode n*x):ℝ):ℂ)
    apply Complex.ext
    · simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.add_re,
        Complex.conj_re,zero_mul,sub_zero,hz]
      ring
    · simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.add_im,
        Complex.conj_im]
      ring
  unfold partialCircleFunction
  simp_rw [hterm]
  rw [oddPartialTemperature_cosine N hN x]
  push_cast
  norm_num

theorem foldedPartialTemperature_eq (N : ℕ) (hN : 0<N) :
    (⇑(foldedCircle (partialTemperatureProfile N hN)))=partialCircleFunction N := by
  funext x
  obtain ⟨t,ht,htx⟩ := foldedCircle_real_representative x
  rw [← htx,foldedCircle_coe_closed _ _ ht,partialCircleFunction_coe N hN]
  congr 1
  unfold foldedUnitReal
  rw [partialTemperatureProfile_apply]
  have habs : |t|≤1 := abs_le.mpr ⟨ht.1,ht.2⟩
  change oddPartialTemperature N (min |t| 1)=oddPartialTemperature N t
  rw [min_eq_left habs]
  rcases le_or_gt 0 t with hp | hn
  · rw [abs_of_nonneg hp]
  · rw [abs_of_neg hn,oddPartialTemperature_neg]

theorem partialCircleTerm_coeff (N n : ℕ) (m : ℤ) :
    fourierCoeff (partialCircleTerm N n) m =
      (partialOddAmplitude N n:ℂ)*
        ((if m=2*(n:ℤ)+1 then 1 else 0)+(if m= -(2*(n:ℤ)+1) then 1 else 0)) := by
  let k : ℤ := 2*(n:ℤ)+1
  let f : PhysicalCircle → ℂ := fourier k
  let g : PhysicalCircle → ℂ := fourier (-k)
  have hf : Integrable f (AddCircle.haarAddCircle : Measure PhysicalCircle) :=
    (fourier k).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hg : Integrable g (AddCircle.haarAddCircle : Measure PhysicalCircle) :=
    (fourier (-k)).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change fourierCoeff (fun x => (partialOddAmplitude N n:ℂ)*(f+g) x) m=_
  rw [fourierCoeff.const_mul,fourierCoeff.add hf hg]
  change (partialOddAmplitude N n:ℂ)*(fourierCoeff (fourier k) m+
    fourierCoeff (fourier (-k)) m)=_
  rw [fourierCoeff_fourier,fourierCoeff_fourier]
  simp only [Pi.single_apply]
  rfl

theorem partialCircleFunction_coeff (N : ℕ) (m : ℤ) :
    fourierCoeff (partialCircleFunction N) m =
      (if m=0 then (1/2:ℂ) else 0)+∑ n ∈ Finset.range N, fourierCoeff (partialCircleTerm N n) m := by
  let μ : Measure PhysicalCircle := AddCircle.haarAddCircle
  let f : PhysicalCircle → ℂ := fun _ => 1/2
  let g : PhysicalCircle → ℂ := ∑ n ∈ Finset.range N, partialCircleTerm N n
  have hf : Integrable f μ := integrable_const _
  have hterm (n : ℕ) : Integrable (partialCircleTerm N n) μ :=
    (partialCircleTerm_continuous N n).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hg : Integrable g μ := by
    unfold g
    convert integrable_finsetSum (Finset.range N) (fun n _ => hterm n) using 1
    funext x
    rw [Finset.sum_apply]
  have hfg : partialCircleFunction N=f+g := by
    funext x
    simp [partialCircleFunction,f,g,Finset.sum_apply]
  have hc : f=fun x => (1/2:ℂ)*fourier 0 x := by
    funext x
    rw [fourier_zero,mul_one]
  rw [hfg,fourierCoeff.add hf hg]
  have hs := fourierCoeff.sum (Finset.range N) (partialCircleTerm N) (fun n _ => hterm n)
  change fourierCoeff f m+fourierCoeff g m=_
  change fourierCoeff g=∑ n ∈ Finset.range N, fourierCoeff (partialCircleTerm N n) at hs
  rw [hs,hc,fourierCoeff.const_mul,fourierCoeff_fourier]
  simp only [Finset.sum_apply,Pi.single_apply]
  split <;> simp_all

theorem partialCircleFunction_coeff_odd (N j : ℕ) :
    fourierCoeff (partialCircleFunction N) (2*(j:ℤ)+1) =
      if j<N then (partialOddAmplitude N j:ℂ) else 0 := by
  rw [partialCircleFunction_coeff]
  have hne : (2*(j:ℤ)+1)≠0 := by omega
  rw [if_neg hne,zero_add]
  simp_rw [partialCircleTerm_coeff]
  have hterm (n : ℕ) : (partialOddAmplitude N n:ℂ)*
      ((if 2*(j:ℤ)+1=2*(n:ℤ)+1 then 1 else 0)+
        (if 2*(j:ℤ)+1= -(2*(n:ℤ)+1) then 1 else 0)) =
      if n=j then (partialOddAmplitude N j:ℂ) else 0 := by
    by_cases h : n=j
    · subst n
      rw [if_neg (show (2*(j:ℤ)+1)≠ -(2*(j:ℤ)+1) by omega)]
      simp
    · rw [if_neg h,if_neg (by omega : 2*(j:ℤ)+1≠2*(n:ℤ)+1),
        if_neg (by omega : 2*(j:ℤ)+1≠ -(2*(n:ℤ)+1))]
      ring
  simp_rw [hterm]
  rw [Finset.sum_ite_eq' ]
  simp [Finset.mem_range]

theorem partialCircleFunction_coeff_even (N j : ℕ) (hj : 0<j) :
    fourierCoeff (partialCircleFunction N) (2*(j:ℤ))=0 := by
  rw [partialCircleFunction_coeff,if_neg (by omega : 2*(j:ℤ)≠0),zero_add]
  apply Finset.sum_eq_zero
  intro n _
  rw [partialCircleTerm_coeff,if_neg (by omega : 2*(j:ℤ)≠2*(n:ℤ)+1),
    if_neg (by omega : 2*(j:ℤ)≠ -(2*(n:ℤ)+1))]
  ring

theorem partialCircleFunction_coeff_outside (N : ℕ) (m : ℤ)
    (hm : m∉ Finset.Icc (-(2*(N:ℤ))) (2*(N:ℤ))) :
    fourierCoeff (partialCircleFunction N) m=0 := by
  have hm0 : m≠0 := by
    intro h
    subst m
    apply hm
    rw [Finset.mem_Icc]
    omega
  rw [partialCircleFunction_coeff,if_neg hm0,zero_add]
  apply Finset.sum_eq_zero
  intro n hn
  have hlt := Finset.mem_range.mp hn
  have hp : m≠2*(n:ℤ)+1 := by
    intro h
    apply hm
    rw [Finset.mem_Icc,h]
    omega
  have hneg : m≠ -(2*(n:ℤ)+1) := by
    intro h
    apply hm
    rw [Finset.mem_Icc,h]
    omega
  rw [partialCircleTerm_coeff,if_neg hp,if_neg hneg]
  ring

theorem partialTemperature_mode_summable (N : ℕ) (hN : 0<N) :
    Summable (foldedModeEnergy (partialTemperatureProfile N hN)) := by
  apply summable_of_ne_finset_zero (s := Finset.Icc (-(2*(N:ℤ))) (2*(N:ℤ)))
  intro n hn
  unfold foldedModeEnergy foldedRealCoeff
  rw [foldedPartialTemperature_eq N hN,partialCircleFunction_coeff_outside N n hn]
  simp

theorem circlePairEnergy_eq_ofReal_spectral (u : BoundedContinuousFunction PC631UnitInterval ℝ)
    (hs : Summable (foldedModeEnergy u)) :
    circlePairEnergy (foldedCircle u)=ENNReal.ofReal (circleSpectralConstant*foldedSpectralEnergy u) := by
  rw [circlePairEnergy_spectral]
  have he (n : ℤ) : physicalCircleModeWeight n*ENNReal.ofReal (‖fourierCoeff (foldedCircle u) n‖^2)=
      ENNReal.ofReal (circleSpectralConstant*foldedModeEnergy u n) := by
    rw [physicalCircleModeWeight_factored,← ENNReal.ofReal_mul
      (mul_nonneg circleSpectralConstant_pos.le (integerFractionalWeight_nonneg n)),
      foldedCircleCoeff_norm_sq]
    congr 1
    unfold foldedModeEnergy foldedRealCoeff
    ring
  simp_rw [he]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg circleSpectralConstant_pos.le
    (foldedModeEnergy_nonneg u n)) (hs.mul_left _),tsum_mul_left]
  rfl

theorem partialTemperature_circleEnergy_finite (N : ℕ) (hN : 0<N) :
    circlePairEnergy (foldedCircle (partialTemperatureProfile N hN))≠∞ := by
  rw [circlePairEnergy_eq_ofReal_spectral _ (partialTemperature_mode_summable N hN)]
  exact ENNReal.ofReal_ne_top

theorem partialTemperature_spectralEnergy (N : ℕ) (hN : 0<N) :
    foldedSpectralEnergy (partialTemperatureProfile N hN)=1/(8*oddPartialWeight N) := by
  let u := partialTemperatureProfile N hN
  have hE := partialTemperature_circleEnergy_finite N hN
  have heven : (fun n : ℕ => foldedModeEnergy u (2*(n:ℤ)))=fun _ => (0:ℝ) := by
    funext n
    rcases Nat.eq_zero_or_pos n with h | h
    · subst n
      simpa only [Nat.cast_zero,mul_zero] using foldedModeEnergy_zero u
    · unfold foldedModeEnergy foldedRealCoeff u
      rw [foldedPartialTemperature_eq N hN,partialCircleFunction_coeff_even N n h]
      simp
  have hodd (n : ℕ) :
      (foldedOddCoeff u n)^2/oddWeight n =
        if n<N then ((1/4:ℝ)/oddPartialWeight N)^2*oddWeight n else 0 := by
    unfold foldedOddCoeff foldedRealCoeff u
    rw [foldedPartialTemperature_eq N hN,partialCircleFunction_coeff_odd]
    split
    · rw [Complex.ofReal_re]
      unfold partialOddAmplitude
      field_simp [(oddWeight_pos n).ne'] <;> ring
    · simp
  rw [foldedSpectralEnergy_split u hE,heven,tsum_zero,zero_add]
  simp_rw [hodd]
  rw [tsum_eq_sum (s := Finset.range N) (fun n hn => if_neg (fun h => hn (Finset.mem_range.mpr h)))]
  rw [Finset.sum_congr rfl (fun n hn => if_pos (Finset.mem_range.mp hn)),← Finset.mul_sum]
  change 2*(((1/4:ℝ)/oddPartialWeight N)^2*oddPartialWeight N)=_
  field_simp [(oddPartialWeight_pos N hN).ne'] <;> ring

end
end PC631
