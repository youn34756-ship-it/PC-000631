import PC631.PhysicalFourierEndpoints

/-!
# Sharp minimization of the actual physical spectral energy

Finite energy and the exact endpoint sum are now consequences of the
actual folded profile. Splitting positive and negative modes and the
even and odd sectors gives the sharp lower bound and characterizes
every profile attaining it. No form-domain density is assumed.
-/

open MeasureTheory Filter Set ContinuousMap
open scoped Topology ENNReal BigOperators ComplexConjugate

set_option maxHeartbeats 1600000

namespace PC631
noncomputable section

local instance : Fact (0 < (2:ℝ)) := ⟨by norm_num⟩

def foldedRealCoeff (u : BoundedContinuousFunction PC631UnitInterval ℝ) (n : ℤ) : ℝ :=
  (fourierCoeff (foldedCircle u) n).re

def foldedModeEnergy (u : BoundedContinuousFunction PC631UnitInterval ℝ) (n : ℤ) : ℝ :=
  integerFractionalWeight n*(foldedRealCoeff u n)^2

def foldedSpectralEnergy (u : BoundedContinuousFunction PC631UnitInterval ℝ) : ℝ :=
  ∑' n : ℤ, foldedModeEnergy u n

def foldedOddCoeff (u : BoundedContinuousFunction PC631UnitInterval ℝ) (n : ℕ) : ℝ :=
  foldedRealCoeff u (2*(n:ℤ)+1)

theorem foldedModeEnergy_nonneg (u : BoundedContinuousFunction PC631UnitInterval ℝ) (n : ℤ) :
    0 ≤ foldedModeEnergy u n :=
  mul_nonneg (integerFractionalWeight_nonneg n) (sq_nonneg _)

theorem foldedModeEnergy_even (u : BoundedContinuousFunction PC631UnitInterval ℝ) (n : ℤ) :
    foldedModeEnergy u (-n)=foldedModeEnergy u n := by
  unfold foldedModeEnergy foldedRealCoeff integerFractionalWeight
  rw [Int.cast_neg,abs_neg,foldedCircleCoeff_even]

theorem foldedModeEnergy_zero (u : BoundedContinuousFunction PC631UnitInterval ℝ) :
    foldedModeEnergy u 0=0 := by
  unfold foldedModeEnergy integerFractionalWeight
  simp [Real.zero_rpow (by norm_num : (3/2:ℝ)≠0)]

theorem foldedModeEnergy_summable (u : BoundedContinuousFunction PC631UnitInterval ℝ)
    (hE : circlePairEnergy (foldedCircle u)≠∞) :
    Summable (foldedModeEnergy u) := by
  have h := circle_energy_weighted_coeff_summable (foldedCircle u) hE
  simp_rw [foldedCircleCoeff_norm_sq] at h
  exact h

theorem integerFractionalWeight_odd (n : ℕ) :
    integerFractionalWeight (2*(n:ℤ)+1) = 1/oddWeight n := by
  have h : |((2*(n:ℤ)+1:ℤ):ℝ)|=oddMode n := by
    push_cast
    rw [show (2:ℝ)*(n:ℝ)+1=oddMode n from rfl,abs_of_pos (oddMode_pos n)]
  unfold integerFractionalWeight
  rw [h]
  unfold oddWeight
  rw [one_div_one_div,show (3/2:ℝ)=1+1/2 by norm_num,
    Real.rpow_add (oddMode_pos n),Real.rpow_one,← Real.sqrt_eq_rpow]

theorem foldedModeEnergy_odd (u : BoundedContinuousFunction PC631UnitInterval ℝ) (n : ℕ) :
    foldedModeEnergy u (2*(n:ℤ)+1)=(foldedOddCoeff u n)^2/oddWeight n := by
  unfold foldedModeEnergy foldedOddCoeff
  rw [integerFractionalWeight_odd]
  ring

theorem pc631_even_int_tsum (g : ℤ → ℝ) (hg : Summable g)
    (he : ∀ n, g (-n)=g n) :
    (∑' n : ℤ,g n)=g 0+2*(∑' n : ℕ,g ((n:ℤ)+1)) := by
  have hnat : Summable (fun n : ℕ => g (n:ℤ)) :=
    hg.comp_injective Nat.cast_injective
  have hsucc : Summable (fun n : ℕ => g ((n:ℤ)+1)) := by
    simpa only [Nat.cast_add,Nat.cast_one] using (summable_nat_add_iff 1).2 hnat
  rw [← tsum_nat_add_neg_add_one hg]
  simp_rw [he]
  rw [hnat.tsum_add hsucc,hnat.tsum_eq_zero_add]
  simp only [Nat.cast_zero,Nat.cast_add,Nat.cast_one]
  ring

theorem pc631_even_int_tsum_split (g : ℤ → ℝ) (hg : Summable g)
    (he : ∀ n, g (-n)=g n) (h0 : g 0=0) :
    (∑' n : ℤ,g n)=2*((∑' n : ℕ,g (2*(n:ℤ)))+
      ∑' n : ℕ,g (2*(n:ℤ)+1)) := by
  have hnat : Summable (fun n : ℕ => g (n:ℤ)) :=
    hg.comp_injective Nat.cast_injective
  have hshift : (∑' n : ℕ,g ((n:ℤ)+1))=∑' n : ℕ,g (n:ℤ) := by
    have h := hnat.tsum_eq_zero_add
    simp only [Nat.cast_zero,Nat.cast_add,Nat.cast_one,h0,zero_add] at h
    exact h.symm
  have heven : Summable (fun n : ℕ => g ((2*n:ℕ):ℤ)) :=
    hnat.comp_injective (by intro a b h; change 2*a=2*b at h; omega)
  have hodd : Summable (fun n : ℕ => g ((2*n+1:ℕ):ℤ)) :=
    hnat.comp_injective (by intro a b h; change 2*a+1=2*b+1 at h; omega)
  rw [pc631_even_int_tsum g hg he,h0,zero_add,hshift,← tsum_even_add_odd heven hodd] <;>
    push_cast <;> rfl

theorem foldedOddEnergy_summable (u : BoundedContinuousFunction PC631UnitInterval ℝ)
    (hE : circlePairEnergy (foldedCircle u)≠∞) :
    Summable (fun n => (foldedOddCoeff u n)^2/oddWeight n) := by
  have hinj : Function.Injective (fun n : ℕ => 2*(n:ℤ)+1) := by
    intro a b h
    change 2*(a:ℤ)+1=2*(b:ℤ)+1 at h
    omega
  have h : Summable (fun n : ℕ => foldedModeEnergy u (2*(n:ℤ)+1)) :=
    (foldedModeEnergy_summable u hE).comp_injective hinj
  simpa only [foldedModeEnergy_odd] using h

theorem foldedEvenEnergy_summable (u : BoundedContinuousFunction PC631UnitInterval ℝ)
    (hE : circlePairEnergy (foldedCircle u)≠∞) :
    Summable (fun n : ℕ => foldedModeEnergy u (2*(n:ℤ))) :=
  (foldedModeEnergy_summable u hE).comp_injective
    (by intro a b h; change 2*(a:ℤ)=2*(b:ℤ) at h; omega)

theorem foldedSpectralEnergy_split (u : BoundedContinuousFunction PC631UnitInterval ℝ)
    (hE : circlePairEnergy (foldedCircle u)≠∞) :
    foldedSpectralEnergy u =
      2*((∑' n : ℕ,foldedModeEnergy u (2*(n:ℤ)))+
        ∑' n : ℕ,(foldedOddCoeff u n)^2/oddWeight n) := by
  unfold foldedSpectralEnergy
  rw [pc631_even_int_tsum_split _ (foldedModeEnergy_summable u hE)
    (foldedModeEnergy_even u) (foldedModeEnergy_zero u)]
  simp_rw [foldedModeEnergy_odd]

theorem foldedSpectralEnergy_lower (u : BoundedContinuousFunction PC631UnitInterval ℝ)
    (hE : circlePairEnergy (foldedCircle u)≠∞)
    (h0 : u gridUnitZero=1) (h1 : u gridUnitOne=0) :
    1/(8*oddWeightSum) ≤ foldedSpectralEnergy u := by
  have hs : (∑' n,foldedOddCoeff u n)=1/4 :=
    foldedCircle_odd_endpoint_sum u hE h0 h1
  have h := oddEndpointSpectral_lower (foldedOddCoeff u) (foldedOddEnergy_summable u hE) hs
  have he : 0 ≤ ∑' n : ℕ,foldedModeEnergy u (2*(n:ℤ)) :=
    tsum_nonneg (fun n => foldedModeEnergy_nonneg u _)
  rw [foldedSpectralEnergy_split u hE]
  rw [show 1/(8*oddWeightSum)=2*(1/(16*oddWeightSum)) by ring]
  linarith

/-- Equality requires the exact minimizing odd coefficients and
zero energy in every nonconstant even mode. -/
theorem foldedSpectralEnergy_sharp_coeff (u : BoundedContinuousFunction PC631UnitInterval ℝ)
    (hE : circlePairEnergy (foldedCircle u)≠∞)
    (h0 : u gridUnitZero=1) (h1 : u gridUnitOne=0)
    (hsharp : foldedSpectralEnergy u ≤ 1/(8*oddWeightSum)) :
    (∀ n,foldedOddCoeff u n=optimalOddCoefficient (1/4) n) ∧
      ∀ n : ℕ, 0<n → foldedRealCoeff u (2*(n:ℤ))=0 := by
  have hs : (∑' n,foldedOddCoeff u n)=1/4 :=
    foldedCircle_odd_endpoint_sum u hE h0 h1
  have ho := oddEndpointSpectral_lower (foldedOddCoeff u) (foldedOddEnergy_summable u hE) hs
  have he : 0 ≤ ∑' n : ℕ,foldedModeEnergy u (2*(n:ℤ)) :=
    tsum_nonneg (fun n => foldedModeEnergy_nonneg u _)
  rw [foldedSpectralEnergy_split u hE,
    show 1/(8*oddWeightSum)=2*(1/(16*oddWeightSum)) by ring] at hsharp
  have hoeq : (∑' n,(foldedOddCoeff u n)^2/oddWeight n)=(1/4:ℝ)^2/oddWeightSum := by
    rw [show (1/4:ℝ)^2/oddWeightSum=1/(16*oddWeightSum) by ring]
    linarith
  have hezero : (∑' n : ℕ,foldedModeEnergy u (2*(n:ℤ)))=0 := by linarith
  constructor
  · exact oddSpectralEnergy_equality _ _ (foldedOddEnergy_summable u hE) hs hoeq
  · intro n hn
    have hz := (foldedEvenEnergy_summable u hE).sum_le_tsum ({n}:Finset ℕ)
      (fun i _ => foldedModeEnergy_nonneg u _)
    rw [Finset.sum_singleton,hezero] at hz
    have hpos := integerFractionalWeight_pos (2*(n:ℤ)) (by omega)
    unfold foldedModeEnergy at hz
    by_contra hc
    exact (not_lt_of_ge hz) (mul_pos hpos (sq_pos_of_ne_zero hc))

theorem circleFourier_coe_real (n : ℤ) (x : ℝ) :
    (fourier n (x:PhysicalCircle)).re=Real.cos (Real.pi*(n:ℝ)*x) := by
  rw [fourier_coe_apply]
  have he : (2:ℂ)*(Real.pi:ℂ)*Complex.I*(n:ℂ)*(x:ℂ)/((2:ℝ):ℂ) =
      ((Real.pi*(n:ℝ)*x:ℝ):ℂ)*Complex.I := by push_cast; ring
  rw [he,Complex.exp_ofReal_mul_I_re]

def foldedRealSeriesTerm (u : BoundedContinuousFunction PC631UnitInterval ℝ)
    (x : ℝ) (n : ℤ) : ℝ :=
  foldedRealCoeff u n*Real.cos (Real.pi*(n:ℝ)*x)

theorem foldedRealSeriesTerm_even (u : BoundedContinuousFunction PC631UnitInterval ℝ)
    (x : ℝ) (n : ℤ) :
    foldedRealSeriesTerm u x (-n)=foldedRealSeriesTerm u x n := by
  unfold foldedRealSeriesTerm foldedRealCoeff
  rw [foldedCircleCoeff_even,Int.cast_neg,
    show Real.pi*(-(n:ℝ))*x= -(Real.pi*(n:ℝ)*x) by ring,Real.cos_neg]

theorem foldedRealSeries_hasSum (u : BoundedContinuousFunction PC631UnitInterval ℝ)
    (hE : circlePairEnergy (foldedCircle u)≠∞) (x : PC631UnitInterval) :
    HasSum (foldedRealSeriesTerm u x.val) (u x) := by
  have h := has_pointwise_sum_fourier_series_of_summable
    (circle_energy_coeff_summable (foldedCircle u) hE) (x.val:PhysicalCircle)
  have hx : x.val ∈ Icc (-1:ℝ) 1 := ⟨by linarith [x.property.1],x.property.2⟩
  have hval : foldedCircle u (x.val:PhysicalCircle)=(u x:ℂ) := by
    rw [foldedCircle_coe_closed u _ hx,foldedUnitReal_eq u _ x.property,
      unitIntervalProfileExtension_apply]
  rw [hval] at h
  have hr := Complex.reCLM.hasSum h
  have he : (fun n : ℤ => Complex.reCLM
      (fourierCoeff (foldedCircle u) n • fourier n (x.val:PhysicalCircle))) =
      foldedRealSeriesTerm u x.val := by
    funext n
    change (fourierCoeff (foldedCircle u) n*fourier n (x.val:PhysicalCircle)).re=_
    rw [Complex.mul_re,foldedCircleCoeff_im_zero,zero_mul,sub_zero,circleFourier_coe_real]
    rfl
  rw [he] at hr
  exact hr

/-- A purely scalar reindexing lemma keeps parity summation separate
from the reducible Fourier and physical energy definitions. -/
theorem pc631_even_int_tsum_odd_only (g : ℤ → ℝ) (p : ℕ → ℝ)
    (hg : Summable g) (he : ∀ n,g (-n)=g n)
    (hz : ∀ n : ℕ,0<n → g (2*(n:ℤ))=0)
    (hp : ∀ n : ℕ,g (2*(n:ℤ)+1)=p n) :
    (∑' n : ℤ,g n)=g 0+2*(∑' n : ℕ,p n) := by
  have hnat : Summable (fun n : ℕ => g (n:ℤ)) :=
    hg.comp_injective Nat.cast_injective
  have heven : Summable (fun n : ℕ => g ((2*n:ℕ):ℤ)) :=
    hnat.comp_injective (by intro a b h; change 2*a=2*b at h; omega)
  have hodd : Summable (fun n : ℕ => g ((2*n+1:ℕ):ℤ)) :=
    hnat.comp_injective (by intro a b h; change 2*a+1=2*b+1 at h; omega)
  have hevenSum : (∑' n : ℕ,g ((2*n:ℕ):ℤ))=g 0 := by
    rw [heven.tsum_eq_zero_add]
    have ht : (fun n : ℕ => g ((2*(n+1):ℕ):ℤ))=fun _ => (0:ℝ) := by
      funext n
      have hh := hz (n+1) (by omega)
      push_cast at hh ⊢
      exact hh
    rw [ht,tsum_zero,add_zero]
    simp
  have hoddSum : (∑' n : ℕ,g ((2*n+1:ℕ):ℤ))=∑' n : ℕ,p n := by
    apply tsum_congr
    intro n
    push_cast
    exact hp n
  have hshift : (∑' n : ℕ,g (n:ℤ))=g 0+∑' n : ℕ,g ((n:ℤ)+1) := by
    simpa only [Nat.cast_zero,Nat.cast_add,Nat.cast_one] using hnat.tsum_eq_zero_add
  have hsplit := tsum_even_add_odd (f := fun n : ℕ => g (n:ℤ)) heven hodd
  rw [hevenSum,hoddSum] at hsplit
  have htail : (∑' n : ℕ,g ((n:ℤ)+1))=∑' n : ℕ,p n := by
    linarith only [hshift,hsplit]
  rw [pc631_even_int_tsum g hg he,htail]

theorem foldedRealSeries_sharp (u : BoundedContinuousFunction PC631UnitInterval ℝ)
    (hE : circlePairEnergy (foldedCircle u)≠∞)
    (h0 : u gridUnitZero=1) (h1 : u gridUnitOne=0)
    (hsharp : foldedSpectralEnergy u ≤ 1/(8*oddWeightSum))
    (x : PC631UnitInterval) :
    u x=foldedRealCoeff u 0+
      2*(∑' n : ℕ, optimalOddCoefficient (1/4) n*Real.cos (Real.pi*oddMode n*x.val)) := by
  obtain ⟨ho,he⟩ := foldedSpectralEnergy_sharp_coeff u hE h0 h1 hsharp
  let g : ℤ → ℝ := foldedRealSeriesTerm u x.val
  let p : ℕ → ℝ := fun n => optimalOddCoefficient (1/4) n*Real.cos (Real.pi*oddMode n*x.val)
  have hg : HasSum g (u x) := foldedRealSeries_hasSum u hE x
  have hge : ∀ n,g (-n)=g n := foldedRealSeriesTerm_even u x.val
  have hgz (n : ℕ) (hn : 0<n) : g (2*(n:ℤ))=0 := by
    change foldedRealCoeff u (2*(n:ℤ))*Real.cos (Real.pi*((2*(n:ℤ):ℤ):ℝ)*x.val)=0
    rw [he n hn,zero_mul]
  have hgp (n : ℕ) : g (2*(n:ℤ)+1)=p n := by
    change foldedRealCoeff u (2*(n:ℤ)+1)*Real.cos (Real.pi*((2*(n:ℤ)+1:ℤ):ℝ)*x.val)=_
    rw [show foldedRealCoeff u (2*(n:ℤ)+1)=optimalOddCoefficient (1/4) n from ho n]
    push_cast
    rfl
  have hz : g 0=foldedRealCoeff u 0 := by simp [g,foldedRealSeriesTerm]
  have htotal := pc631_even_int_tsum_odd_only g p hg.summable hge hgz hgp
  rw [hg.tsum_eq,hz] at htotal
  exact htotal

/-- The actual unique sharp profile is the explicit odd cosine
temperature already used in the boundary source obstruction. -/
theorem foldedSpectralEnergy_sharp_temperature
    (u : BoundedContinuousFunction PC631UnitInterval ℝ)
    (hE : circlePairEnergy (foldedCircle u)≠∞)
    (h0 : u gridUnitZero=1) (h1 : u gridUnitOne=0)
    (hsharp : foldedSpectralEnergy u ≤ 1/(8*oddWeightSum)) :
    ∀ x : PC631UnitInterval,u x=oddTemperature x.val := by
  have h := foldedRealSeries_sharp u hE h0 h1 hsharp gridUnitZero
  change u gridUnitZero=foldedRealCoeff u 0+
    2*(∑' n : ℕ,optimalOddCoefficient (1/4) n*Real.cos (Real.pi*oddMode n*0)) at h
  simp only [mul_zero,Real.cos_zero,mul_one,h0,(optimalOddCoefficient_sum (1/4)).tsum_eq] at h
  have hc : foldedRealCoeff u 0=1/2 := by linarith
  intro x
  rw [foldedRealSeries_sharp u hE h0 h1 hsharp x,hc,oddTemperature_cosine_series]
  have he : (fun n : ℕ => optimalOddCoefficient (1/4) n*Real.cos (Real.pi*oddMode n*x.val)) =
      fun n => ((1/4:ℝ)/oddWeightSum)*(Real.cos (Real.pi*oddMode n*x.val)*oddWeight n) := by
    funext n
    unfold optimalOddCoefficient
    ring
  rw [he,tsum_mul_left]
  ring

end
end PC631
