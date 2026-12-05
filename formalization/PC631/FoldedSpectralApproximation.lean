import PC631.PhysicalSpectralCompetitors
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-! Finite-energy approximation by trigonometric polynomials.
The endpoint correction uses the constant and first cosine modes, so
it preserves the finite-dimensional spectral support. -/

open MeasureTheory Filter Set ContinuousMap
open scoped Topology ENNReal BigOperators ComplexConjugate

namespace PC631
noncomputable section

theorem foldedRealCoeff_abs_summable (u : BoundedContinuousFunction PC631UnitInterval ℝ)
    (hE : circlePairEnergy (foldedCircle u)≠ ∞) :
    Summable (fun n : ℤ => |foldedRealCoeff u n|) := by
  apply Summable.of_norm_bounded_eventually
    (((circle_energy_weighted_coeff_summable (foldedCircle u) hE).add
      integerInverseFractionalWeight_summable).mul_left (1/2:ℝ))
  filter_upwards [eventually_cofinite_ne (0:ℤ)] with n hn
  rw [Real.norm_eq_abs,abs_abs]
  exact (Complex.abs_re_le_norm _).trans
    (circle_weighted_coeff_norm_bound (foldedCircle u) n hn)

def foldedSpectralTruncation (u : BoundedContinuousFunction PC631UnitInterval ℝ)
    (N : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc (-(N:ℤ)) (N:ℤ), foldedRealSeriesTerm u x k

theorem pc631_symmetric_intervals_tendsto :
    Tendsto (fun N : ℕ => Finset.Icc (-(N:ℤ)) (N:ℤ)) atTop atTop := by
  classical
  apply tendsto_atTop.2
  intro S
  induction S using Finset.induction_on with
  | empty => exact Eventually.of_forall (fun _ => Finset.empty_subset _)
  | @insert k S hk ih =>
    filter_upwards [ih,eventually_ge_atTop k.natAbs] with N hS hN
    apply Finset.insert_subset_iff.mpr
    refine ⟨?_,hS⟩
    rw [Finset.mem_Icc]
    omega

theorem foldedSpectralTruncation_uniform (u : BoundedContinuousFunction PC631UnitInterval ℝ)
    (hE : circlePairEnergy (foldedCircle u)≠ ∞) :
    TendstoUniformly (fun N (x : PC631UnitInterval) => foldedSpectralTruncation u N x.val) u atTop := by
  have hs := foldedRealCoeff_abs_summable u hE
  have hb (n : ℤ) (x : PC631UnitInterval) :
      ‖foldedRealSeriesTerm u x.val n‖≤|foldedRealCoeff u n| := by
    unfold foldedRealSeriesTerm
    rw [Real.norm_eq_abs,abs_mul]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left
      (Real.abs_cos_le_one _) (abs_nonneg (foldedRealCoeff u n))
  have ht := tendstoUniformly_tsum hs hb
  have he : (fun x : PC631UnitInterval => ∑' n : ℤ,foldedRealSeriesTerm u x.val n)=⇑u :=
    funext (fun x => (foldedRealSeries_hasSum u hE x).tsum_eq)
  rw [he] at ht
  apply Metric.tendstoUniformly_iff.2
  intro ε hε
  exact pc631_symmetric_intervals_tendsto.eventually (Metric.tendstoUniformly_iff.1 ht ε hε)

theorem foldedSpectralTruncation_continuous (u : BoundedContinuousFunction PC631UnitInterval ℝ)
    (N : ℕ) : Continuous (foldedSpectralTruncation u N) := by
  unfold foldedSpectralTruncation
  apply continuous_finsetSum
  intro k _
  unfold foldedRealSeriesTerm
  exact continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))

theorem foldedSpectralTruncation_even (u : BoundedContinuousFunction PC631UnitInterval ℝ)
    (N : ℕ) (x : ℝ) :
    foldedSpectralTruncation u N (-x)=foldedSpectralTruncation u N x := by
  unfold foldedSpectralTruncation
  apply Finset.sum_congr rfl
  intro k _
  unfold foldedRealSeriesTerm
  rw [show Real.pi*(k:ℝ)*(-x)=-(Real.pi*(k:ℝ)*x) by ring,Real.cos_neg]

def foldedTruncationLipConstant (u : BoundedContinuousFunction PC631UnitInterval ℝ)
    (N : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc (-(N:ℤ)) (N:ℤ), |foldedRealCoeff u k| * |Real.pi*(k:ℝ)|

theorem foldedTruncationLipConstant_nonneg (u : BoundedContinuousFunction PC631UnitInterval ℝ)
    (N : ℕ) : 0≤foldedTruncationLipConstant u N :=
  Finset.sum_nonneg (fun _ _ => mul_nonneg (abs_nonneg _) (abs_nonneg _))

theorem foldedSpectralTruncation_lipschitz (u : BoundedContinuousFunction PC631UnitInterval ℝ)
    (N : ℕ) :
    LipschitzWith ⟨foldedTruncationLipConstant u N,foldedTruncationLipConstant_nonneg u N⟩
      (foldedSpectralTruncation u N) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [Real.dist_eq,NNReal.coe_mk,foldedSpectralTruncation,← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ k ∈ Finset.Icc (-(N:ℤ)) (N:ℤ),|foldedRealSeriesTerm u x k-foldedRealSeriesTerm u y k| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.Icc (-(N:ℤ)) (N:ℤ),(|foldedRealCoeff u k| * |Real.pi*(k:ℝ)|)*|x-y| := by
      apply Finset.sum_le_sum
      intro k _
      unfold foldedRealSeriesTerm
      rw [← mul_sub,abs_mul]
      have hc := Real.abs_cos_sub_cos_le (Real.pi*(k:ℝ)*x) (Real.pi*(k:ℝ)*y)
      rw [show Real.pi*(k:ℝ)*x-Real.pi*(k:ℝ)*y=Real.pi*(k:ℝ)*(x-y) by ring,
        abs_mul] at hc
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hc (abs_nonneg (foldedRealCoeff u k))
    _ = _ := by rw [foldedTruncationLipConstant,Finset.sum_mul]

def foldedCorrectedTruncation (u : BoundedContinuousFunction PC631UnitInterval ℝ)
    (N : ℕ) (x : ℝ) : ℝ :=
  let p := foldedSpectralTruncation u N
  p x-(p 0+p 1)/2-(p 0-p 1)/2*Real.cos (Real.pi*x)

theorem foldedCorrectedTruncation_zero (u : BoundedContinuousFunction PC631UnitInterval ℝ)
    (N : ℕ) : foldedCorrectedTruncation u N 0=0 := by
  unfold foldedCorrectedTruncation
  simp only [mul_zero,Real.cos_zero,mul_one]
  ring

theorem foldedCorrectedTruncation_one (u : BoundedContinuousFunction PC631UnitInterval ℝ)
    (N : ℕ) : foldedCorrectedTruncation u N 1=0 := by
  unfold foldedCorrectedTruncation
  simp only [mul_one,Real.cos_pi]
  ring

theorem foldedCorrectedTruncation_uniform (u : BoundedContinuousFunction PC631UnitInterval ℝ)
    (hE : circlePairEnergy (foldedCircle u)≠ ∞)
    (hu0 : u gridUnitZero=0) (hu1 : u gridUnitOne=0) :
    TendstoUniformly (fun N (x : PC631UnitInterval) => foldedCorrectedTruncation u N x.val) u atTop := by
  have h := foldedSpectralTruncation_uniform u hE
  apply Metric.tendstoUniformly_iff.2
  intro ε hε
  filter_upwards [Metric.tendstoUniformly_iff.1 h (ε/4) (by positivity)] with N hN
  have h0 := hN gridUnitZero
  have h1 := hN gridUnitOne
  rw [hu0,Real.dist_eq,zero_sub,abs_neg] at h0
  rw [hu1,Real.dist_eq,zero_sub,abs_neg] at h1
  change |foldedSpectralTruncation u N 0|<ε/4 at h0
  change |foldedSpectralTruncation u N 1|<ε/4 at h1
  intro x
  let p := foldedSpectralTruncation u N
  have hx := hN x
  rw [Real.dist_eq] at hx
  change |u x-p x.val|<ε/4 at hx
  have ha : |(p 0+p 1)/2|<ε/4 := by
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    have hb := abs_add_le (p 0) (p 1)
    linarith only [hb,h0,h1]
  have hb : |(p 0-p 1)/2|<ε/4 := by
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    have hc := abs_sub_le (p 0) 0 (p 1)
    rw [sub_zero,zero_sub,abs_neg] at hc
    linarith only [hc,h0,h1]
  have hc : |(p 0-p 1)/2*Real.cos (Real.pi*x.val)|≤|(p 0-p 1)/2| := by
    rw [abs_mul]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _)
  rw [Real.dist_eq]
  change |u x-(p x.val-(p 0+p 1)/2-(p 0-p 1)/2*Real.cos (Real.pi*x.val))|<ε
  rw [show u x-(p x.val-(p 0+p 1)/2-(p 0-p 1)/2*Real.cos (Real.pi*x.val))=
    (u x-p x.val)+(p 0+p 1)/2+(p 0-p 1)/2*Real.cos (Real.pi*x.val) by ring]
  have hd := abs_add_le ((u x-p x.val)+(p 0+p 1)/2) ((p 0-p 1)/2*Real.cos (Real.pi*x.val))
  have he := abs_add_le (u x-p x.val) ((p 0+p 1)/2)
  exact hd.trans_lt ((add_le_add he hc).trans_lt (by linarith only [hx,ha,hb,hε]))

end
end PC631
