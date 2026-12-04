import Mathlib

/-!
# Centered covariance identities (manuscript Section 1.1, Eq. (3))

The finite weighted mean below is an exact model of the averaging algebra.
No assertion is made that the HCME stationary covariance has finite support.
Passage to the actual stationary probability measure and derivation of the
generator stationarity identity remain separate obligations.
-/

open scoped BigOperators

namespace PC631

section Weighted
variable {Ω R : Type*} [Fintype Ω] [Ring R] [Algebra ℝ R]

noncomputable def weightedMean (w : Ω → ℝ) (X : Ω → R) : R :=
  ∑ s, w s • X s

theorem weightedMean_add (w : Ω → ℝ) (X Y : Ω → R) :
    weightedMean w (fun s => X s + Y s) =
      weightedMean w X + weightedMean w Y := by
  simp only [weightedMean, smul_add, Finset.sum_add_distrib]

theorem weightedMean_sub (w : Ω → ℝ) (X Y : Ω → R) :
    weightedMean w (fun s => X s - Y s) =
      weightedMean w X - weightedMean w Y := by
  simp only [weightedMean, smul_sub, Finset.sum_sub_distrib]

theorem weightedMean_const (w : Ω → ℝ) (a : R)
    (hw : ∑ s, w s = 1) :
    weightedMean w (fun _ => a) = a := by
  simp only [weightedMean, ← Finset.sum_smul, hw, one_smul]

theorem weightedMean_mul_left (w : Ω → ℝ) (X : Ω → R) (a : R) :
    weightedMean w (fun s => a * X s) = a * weightedMean w X := by
  simp only [weightedMean, Finset.mul_sum, mul_smul_comm]

theorem weightedMean_mul_right (w : Ω → ℝ) (X : Ω → R) (a : R) :
    weightedMean w (fun s => X s * a) = weightedMean w X * a := by
  simp only [weightedMean, Finset.sum_mul, smul_mul_assoc]

noncomputable def secondMap (w : Ω → ℝ) (X : Ω → R) (H : R) : R :=
  weightedMean w (fun s => X s * H * X s)

/-- Linearity in the test matrix; no probabilistic assumption is used. -/
theorem secondMap_add (w : Ω → ℝ) (X : Ω → R) (H G : R) :
    secondMap w X (H + G) =
      secondMap w X H + secondMap w X G := by
  simp only [secondMap, mul_add, add_mul, weightedMean_add]

theorem secondMap_sub (w : Ω → ℝ) (X : Ω → R) (H G : R) :
    secondMap w X (H - G) =
      secondMap w X H - secondMap w X G := by
  simp only [secondMap, mul_sub, sub_mul, weightedMean_sub]

/-- Exact averaging of a centered affine shift, including the inhomogeneous
quadratic source. The two mixed terms vanish by the stated centering. -/
theorem centered_shift_average (w : Ω → ℝ) (X : Ω → R) (d H : R)
    (hw : ∑ s, w s = 1) (hX : weightedMean w X = 0) :
    secondMap w (fun s => X s + d) H =
      secondMap w X H + d * H * d := by
  unfold secondMap
  calc
    _ = weightedMean w (fun s =>
          X s * H * X s + X s * H * d +
            (d * H * X s + d * H * d)) := by
      congr 1
      funext s
      noncomm_ring
    _ = _ := by
      simp only [weightedMean_add, weightedMean_mul_left,
        weightedMean_mul_right, weightedMean_const w _ hw, hX,
        zero_mul, mul_zero, add_zero, zero_add]

/-- Conjugation on both arguments of the centered quadratic map. -/
theorem secondMap_conjugation (w : Ω → ℝ) (X : Ω → R) (J H : R) :
    secondMap w (fun s => J * X s * J) H =
      J * secondMap w X (J * H * J) * J := by
  unfold secondMap
  calc
    _ = weightedMean w (fun s => J * (X s * (J * H * J) * X s) * J) := by
      congr 1
      funext s
      noncomm_ring
    _ = _ := by
      rw [weightedMean_mul_right, weightedMean_mul_left]

/-- The exact averaged jump of Eq. (3), before splitting P = I+D.
For a symmetric exchange matrix J, the conjugation is precisely the
jump action in the manuscript. -/
theorem centered_conjugation_jump (w : Ω → ℝ) (X : Ω → R) (J d H : R)
    (hw : ∑ s, w s = 1) (hX : weightedMean w X = 0) :
    secondMap w (fun s => J * X s * J + d) H - secondMap w X H =
      J * secondMap w X (J * H * J) * J -
        secondMap w X H + d * H * d := by
  have hz : weightedMean w (fun s => J * X s * J) = 0 := by
    simp only [weightedMean_mul_right, weightedMean_mul_left, hX,
      mul_zero, zero_mul]
  rw [centered_shift_average w (fun s => J * X s * J) d H hw hz,
    secondMap_conjugation]
  abel

/-- Averaged continuous part of the centered drift. The constant drift
contribution vanishes by centering, rather than being discarded. -/
theorem centered_continuous_drift (w : Ω → ℝ) (X : Ω → R)
    (F Ft b H : R) (hX : weightedMean w X = 0) :
    weightedMean w (fun s =>
        (F * X s + X s * Ft + b) * H * X s +
        X s * H * (F * X s + X s * Ft + b)) =
      F * secondMap w X H + secondMap w X H * Ft +
        secondMap w X (Ft * H + H * F) := by
  unfold secondMap
  calc
    _ = weightedMean w (fun s =>
          F * (X s * H * X s) + (X s * H * X s) * Ft +
          (X s * (Ft * H + H * F) * X s +
            (b * H * X s + X s * (H * b)))) := by
      congr 1
      funext s
      noncomm_ring
    _ = _ := by
      simp only [weightedMean_add, weightedMean_mul_left,
        weightedMean_mul_right, hX, mul_zero, zero_mul,
        add_zero, zero_add]

/-- Expansion of the jump contribution into two separate drift actions
and a synchronous term, with T the actual finite weighted second map. -/
theorem centered_jump_split (w : Ω → ℝ) (X : Ω → R) (J d H : R)
    (hw : ∑ s, w s = 1) (hX : weightedMean w X = 0) :
    secondMap w (fun s => J * X s * J + d) H - secondMap w X H =
      (J * secondMap w X H * J - secondMap w X H) +
      secondMap w X (J * H * J - H) +
      (J * secondMap w X (J * H * J - H) * J -
        secondMap w X (J * H * J - H)) + d * H * d := by
  rw [centered_conjugation_jump w X J d H hw hX, secondMap_sub]
  simp only [secondMap_sub, mul_sub, sub_mul]
  abel

end Weighted

/-- The source marginal total in Eq. (12) follows from its local
row-plus-column identity, by exchanging two finite sums. -/
theorem source_total_of_marginal {ι : Type*} [Fintype ι]
    (q : ι → ι → ℝ) (d : ι → ℝ)
    (h : ∀ a, ∑ b, (q a b + q b a) = d a) :
    (∑ a, ∑ b, q a b) = (∑ a, d a) / 2 := by
  have hh : (∑ a, ∑ b, (q a b + q b a)) = ∑ a, d a := by
    exact Finset.sum_congr rfl (fun a _ => h a)
  simp only [Finset.sum_add_distrib] at hh
  have hswap : (∑ a, ∑ b, q b a) = ∑ a, ∑ b, q a b :=
    Finset.sum_comm
  rw [hswap] at hh
  linarith

end PC631
