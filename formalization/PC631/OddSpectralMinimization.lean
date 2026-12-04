import PC631.OddTemperature
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Normed.Group.InfiniteSum

/-!
# Exact minimization in the odd spectral sector

The weights are the actual inverse odd fractional frequencies already
used in the explicit temperature. The energy controls absolute
summability, and completion of squares gives both the sharp lower
bound and its unique equality case. Normalized finite cosine
polynomials satisfy the boundary data exactly.
-/

open Filter Set
open scoped Topology BigOperators

namespace PC631
noncomputable section

theorem oddWeight_pos (n : ℕ) : 0 < oddWeight n := by
  unfold oddWeight
  positivity [oddMode_pos n]

theorem oddSpectral_abs_le (a : ℝ) (n : ℕ) :
    |a| ≤ (1/2:ℝ)*(a^2/oddWeight n+oddWeight n) := by
  have hw := oddWeight_pos n
  have he : a^2/oddWeight n+oddWeight n-2*|a| =
      (|a|-oddWeight n)^2/oddWeight n := by
    field_simp [hw.ne']
    nlinarith only [sq_abs a]
  have h := div_nonneg (sq_nonneg (|a|-oddWeight n)) hw.le
  linarith

theorem oddSpectral_abs_summable (a : ℕ → ℝ)
    (hE : Summable (fun n => (a n)^2/oddWeight n)) :
    Summable (fun n => |a n|) := by
  apply Summable.of_nonneg_of_le (fun n => abs_nonneg _)
    (fun n => oddSpectral_abs_le (a n) n)
  exact (hE.add oddWeight_summable).mul_left (1/2:ℝ)

theorem oddSpectral_coeff_summable (a : ℕ → ℝ)
    (hE : Summable (fun n => (a n)^2/oddWeight n)) :
    Summable a := by
  apply Summable.of_norm
  simpa only [Real.norm_eq_abs] using oddSpectral_abs_summable a hE

theorem oddSpectralResidual_expand (a k : ℝ) (n : ℕ) :
    (a-k*oddWeight n)^2/oddWeight n =
      a^2/oddWeight n-2*k*a+k^2*oddWeight n := by
  have hw := (oddWeight_pos n).ne'
  field_simp
  <;> ring

theorem oddSpectralResidual_summable (a : ℕ → ℝ) (k : ℝ)
    (hE : Summable (fun n => (a n)^2/oddWeight n)) :
    Summable (fun n => (a n-k*oddWeight n)^2/oddWeight n) := by
  have ha := oddSpectral_coeff_summable a hE
  simp_rw [oddSpectralResidual_expand]
  exact (hE.sub (ha.mul_left (2*k))).add (oddWeight_summable.mul_left (k^2))

theorem oddSpectralResidual_tsum (a : ℕ → ℝ) (k : ℝ)
    (hE : Summable (fun n => (a n)^2/oddWeight n)) :
    (∑' n, (a n-k*oddWeight n)^2/oddWeight n) =
      (∑' n, (a n)^2/oddWeight n)-2*k*(∑' n,a n)+k^2*oddWeightSum := by
  have ha := oddSpectral_coeff_summable a hE
  simp_rw [oddSpectralResidual_expand]
  rw [Summable.tsum_add (hE.sub (ha.mul_left (2*k))) (oddWeight_summable.mul_left (k^2)),
    Summable.tsum_sub hE (ha.mul_left (2*k)),tsum_mul_left,tsum_mul_left]
  rfl

/-- Completion of squares with the exact inverse-frequency weights. -/
theorem oddSpectralEnergy_identity (a : ℕ → ℝ) (s : ℝ)
    (hE : Summable (fun n => (a n)^2/oddWeight n))
    (hs : (∑' n,a n)=s) :
    (∑' n, (a n-(s/oddWeightSum)*oddWeight n)^2/oddWeight n) =
      (∑' n,(a n)^2/oddWeight n)-s^2/oddWeightSum := by
  rw [oddSpectralResidual_tsum a _ hE,hs]
  have hw := oddWeightSum_pos.ne'
  field_simp
  <;> ring

theorem oddSpectralEnergy_lower (a : ℕ → ℝ) (s : ℝ)
    (hE : Summable (fun n => (a n)^2/oddWeight n))
    (hs : (∑' n,a n)=s) :
    s^2/oddWeightSum ≤ ∑' n,(a n)^2/oddWeight n := by
  have h : 0 ≤ ∑' n,(a n-(s/oddWeightSum)*oddWeight n)^2/oddWeight n :=
    tsum_nonneg (fun n => div_nonneg (sq_nonneg _) (oddWeight_nonneg n))
  rw [oddSpectralEnergy_identity a s hE hs] at h
  linarith

theorem oddSpectralEnergy_equality (a : ℕ → ℝ) (s : ℝ)
    (hE : Summable (fun n => (a n)^2/oddWeight n))
    (hs : (∑' n,a n)=s)
    (he : (∑' n,(a n)^2/oddWeight n)=s^2/oddWeightSum) :
    ∀ n, a n=(s/oddWeightSum)*oddWeight n := by
  have hR := oddSpectralResidual_summable a (s/oddWeightSum) hE
  have hz : (∑' n,(a n-(s/oddWeightSum)*oddWeight n)^2/oddWeight n)=0 := by
    rw [oddSpectralEnergy_identity a s hE hs,he,sub_self]
  intro n
  have h := hR.sum_le_tsum ({n}:Finset ℕ)
    (fun i _ => div_nonneg (sq_nonneg _) (oddWeight_nonneg i))
  rw [Finset.sum_singleton,hz] at h
  have h' := (div_le_iff₀ (oddWeight_pos n)).1 h
  rw [zero_mul] at h'
  have hsq : (a n-(s/oddWeightSum)*oddWeight n)^2=0 :=
    le_antisymm h' (sq_nonneg _)
  by_contra hn
  exact (pow_ne_zero 2 (sub_ne_zero.mpr hn)) hsq

def optimalOddCoefficient (s : ℝ) (n : ℕ) : ℝ :=
  (s/oddWeightSum)*oddWeight n

theorem optimalOddCoefficient_sum (s : ℝ) :
    HasSum (optimalOddCoefficient s) s := by
  have h := oddWeight_summable.hasSum.mul_left (s/oddWeightSum)
  have he : s/oddWeightSum*oddWeightSum=s :=
    div_mul_cancel₀ _ oddWeightSum_pos.ne'
  change HasSum (optimalOddCoefficient s) (s/oddWeightSum*oddWeightSum) at h
  rw [he] at h
  exact h

theorem optimalOddCoefficient_energy (s : ℝ) :
    HasSum (fun n => (optimalOddCoefficient s n)^2/oddWeight n)
      (s^2/oddWeightSum) := by
  have he (n : ℕ) : (optimalOddCoefficient s n)^2/oddWeight n =
      (s/oddWeightSum)^2*oddWeight n := by
    unfold optimalOddCoefficient
    field_simp [(oddWeight_pos n).ne'] <;> ring
  simp_rw [he]
  have h := oddWeight_summable.hasSum.mul_left ((s/oddWeightSum)^2)
  have hscalar : (s/oddWeightSum)^2*oddWeightSum=s^2/oddWeightSum := by
    field_simp [oddWeightSum_pos.ne'] <;> ring
  change HasSum (fun n => (s/oddWeightSum)^2*oddWeight n) ((s/oddWeightSum)^2*oddWeightSum) at h
  rw [hscalar] at h
  exact h

/-- Positive-frequency odd Fourier coefficients of the normalized
temperature must sum to 1/4: both signs contribute to the endpoint
difference. This is the resulting sharp odd-sector lower bound. -/
theorem oddEndpointSpectral_lower (a : ℕ → ℝ)
    (hE : Summable (fun n => (a n)^2/oddWeight n))
    (hs : (∑' n,a n)=1/4) :
    1/(16*oddWeightSum) ≤ ∑' n,(a n)^2/oddWeight n := by
  have h := oddSpectralEnergy_lower a (1/4) hE hs
  convert h using 1
  ring

theorem oddTemperature_cosine_series (x : ℝ) :
    oddTemperature x = 1/2+
      (∑' n, Real.cos (Real.pi*oddMode n*x)*oddWeight n)/(2*oddWeightSum) := by
  let c : ℕ → ℝ := fun n => Real.cos (Real.pi*oddMode n*x)*oddWeight n
  have hc : Summable c := by
    apply Summable.of_norm_bounded oddWeight_summable
    intro n
    change ‖Real.cos (Real.pi*oddMode n*x)*oddWeight n‖ ≤ oddWeight n
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (oddWeight_nonneg n)]
    exact mul_le_of_le_one_left (oddWeight_nonneg n) (abs_le.mpr
      ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩)
  have he : oddTerm x = fun n => oddWeight n-c n := by
    funext n
    unfold oddTerm c
    ring
  unfold oddTemperature oddDeficit
  rw [he,oddWeight_summable.tsum_sub hc]
  change 1-(oddWeightSum-(∑' n,c n))/(2*oddWeightSum) =
      1/2+(∑' n,c n)/(2*oddWeightSum)
  field_simp [oddWeightSum_pos.ne'] <;> ring

def oddPartialWeight (N : ℕ) : ℝ := ∑ n ∈ Finset.range N, oddWeight n

theorem oddPartialWeight_pos (N : ℕ) (hN : 0<N) :
    0 < oddPartialWeight N := by
  unfold oddPartialWeight
  exact Finset.sum_pos' (fun n _ => oddWeight_nonneg n)
    ⟨0,Finset.mem_range.mpr hN,oddWeight_pos 0⟩

theorem oddPartialWeight_limit :
    Tendsto oddPartialWeight atTop (𝓝 oddWeightSum) :=
  oddWeight_summable.hasSum.tendsto_sum_nat

def oddPartialTemperature (N : ℕ) (x : ℝ) : ℝ :=
  1-(∑ n ∈ Finset.range N, oddTerm x n)/(2*oddPartialWeight N)

theorem oddPartialTemperature_zero (N : ℕ) :
    oddPartialTemperature N 0 = 1 := by
  simp [oddPartialTemperature,oddTerm]

theorem oddMode_cos_one (n : ℕ) :
    Real.cos (Real.pi*oddMode n*1) = -1 := by
  rw [show Real.pi*oddMode n*1=(n:ℝ)*(2*Real.pi)+Real.pi by
    unfold oddMode; ring]
  exact Real.cos_nat_mul_two_pi_add_pi n

theorem oddPartialTemperature_one (N : ℕ) (hN : 0<N) :
    oddPartialTemperature N 1 = 0 := by
  have he : (∑ n ∈ Finset.range N, oddTerm 1 n)=2*oddPartialWeight N := by
    unfold oddPartialWeight
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n _
    unfold oddTerm
    rw [oddMode_cos_one]
    ring
  unfold oddPartialTemperature
  rw [he,div_self (mul_ne_zero (by norm_num) (oddPartialWeight_pos N hN).ne')]
  ring

theorem oddPartialTemperature_limit (x : ℝ) :
    Tendsto (fun N => oddPartialTemperature N x) atTop (𝓝 (oddTemperature x)) := by
  have h := (oddTerm_summable x).hasSum.tendsto_sum_nat
  have hd : Tendsto (fun N => 2*oddPartialWeight N) atTop (𝓝 (2*oddWeightSum)) :=
    (tendsto_const_nhds (x := (2:ℝ))).mul oddPartialWeight_limit
  have hdiv := h.div hd (mul_ne_zero (by norm_num) oddWeightSum_pos.ne')
  exact (tendsto_const_nhds (x := (1:ℝ))).sub hdiv

end
end PC631
