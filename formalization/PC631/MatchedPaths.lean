import PC631.MatchedFrequency

/-!
# Exact finite reflected-path expansion

The four direct/reflected paths are repeated at increments of twice
the Dirichlet length. The finite geometric expansion keeps the tail
exact, so the subsequent asymptotic proof may truncate at a fixed
number of images before using oscillatory integral estimates.
-/

open scoped BigOperators

namespace PC631
noncomputable section

def matchedPathSum (r : ℂ) (ell d m n K : ℕ) : ℂ :=
  ∑ k ∈ Finset.range K,
    (r^(d+2*ell*k)+r^(d+m+2*ell*k)+
      r^(d+n+2*ell*k)+r^(d+m+n+2*ell*k))

theorem matchedPath_term_factor (r : ℂ) (ell d m n k : ℕ) :
    r^(d+2*ell*k)+r^(d+m+2*ell*k)+
      r^(d+n+2*ell*k)+r^(d+m+n+2*ell*k) =
      r^d*(1+r^m)*(1+r^n)*(r^(2*ell))^k := by
  simp only [pow_add, pow_mul]
  ring

theorem matchedPathSum_factor (r : ℂ) (ell d m n K : ℕ) :
    matchedPathSum r ell d m n K =
      r^d*(1+r^m)*(1+r^n) * (∑ k ∈ Finset.range K, (r^(2*ell))^k) := by
  unfold matchedPathSum
  simp_rw [matchedPath_term_factor]
  rw [Finset.mul_sum]

theorem geom_sum_one_sub_mul (r : ℂ) (K : ℕ) :
    (∑ k ∈ Finset.range K, r^k)*(1-r) = 1-r^K := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, add_mul, ih, pow_succ]
    ring

theorem matchedPathSum_denominator (r : ℂ) (ell d m n K : ℕ) :
    matchedPathSum r ell d m n K*(1-r^(2*ell)) =
      r^d*(1+r^m)*(1+r^n)*(1-r^(2*ell*K)) := by
  rw [matchedPathSum_factor, mul_assoc, geom_sum_one_sub_mul, ← pow_mul]

/-- Exact path truncation, including the finite-size remainder. -/
theorem matchedBondTransfer_path_truncation (w : ℝ) (ell d m n K : ℕ)
    (hw : w ≠ 0) (hell : 0 < ell) :
    matchedBondTransfer w ell d m n =
      matchedBondPrefactor w*matchedPathSum (matchedR w) ell d m n K +
        matchedR w^(2*ell*K)*matchedBondTransfer w ell d m n := by
  let r := matchedR w
  have hd : 1-r^(2*ell) ≠ 0 := matchedDenominator_ne_zero w ell hw hell
  have hg := matchedPathSum_denominator r ell d m n K
  have hs : matchedPathSum r ell d m n K =
      r^d*(1+r^m)*(1+r^n)*(1-r^(2*ell*K))/(1-r^(2*ell)) :=
    (eq_div_iff hd).2 hg
  change matchedBondPrefactor w*r^d*(1+r^m)*(1+r^n)/(1-r^(2*ell)) =
    matchedBondPrefactor w*matchedPathSum r ell d m n K +
      r^(2*ell*K)*(matchedBondPrefactor w*r^d*(1+r^m)*(1+r^n)/(1-r^(2*ell)))
  rw [hs]
  simp only [div_eq_mul_inv]
  ring

theorem matchedBondTransfer_path_tail_sq (w : ℝ) (ell d m n K : ℕ)
    (hw : w ≠ 0) (hell : 0 < ell) :
    ‖matchedBondTransfer w ell d m n -
      matchedBondPrefactor w*matchedPathSum (matchedR w) ell d m n K‖^2 =
      ‖matchedR w^(2*ell*K)‖^2*‖matchedBondTransfer w ell d m n‖^2 := by
  have h := matchedBondTransfer_path_truncation w ell d m n K hw hell
  have he : matchedBondTransfer w ell d m n -
      matchedBondPrefactor w*matchedPathSum (matchedR w) ell d m n K =
        matchedR w^(2*ell*K)*matchedBondTransfer w ell d m n := by
    linear_combination h
  rw [he, norm_mul, mul_pow]

/-- The finite image tail has an explicit small-frequency Gaussian
factor multiplying the already established global transfer bound. -/
theorem matchedBondTransfer_path_tail_upper (w : ℝ) (ell d m n K : ℕ)
    (hw : w ≠ 0) (hd : 0 < d) (hde : d ≤ ell) (hsmall : |w| ≤ 1) :
    ‖matchedBondTransfer w ell d m n -
      matchedBondPrefactor w*matchedPathSum (matchedR w) ell d m n K‖^2 ≤
      Real.exp (-((ell:ℝ)*(K:ℝ))*w^2) *
        ((36/(d:ℝ)^2)*(1+(d:ℝ)*w^2/3)⁻¹) := by
  rw [matchedBondTransfer_path_tail_sq w ell d m n K hw (hd.trans_le hde)]
  have hr := (matchedR_gaussian_bounds w (2*ell*K) hsmall).2
  push_cast at hr
  have he : -(2*(ell:ℝ)*(K:ℝ))*w^2/2 = -((ell:ℝ)*(K:ℝ))*w^2 := by ring
  rw [he] at hr
  exact mul_le_mul hr (matchedBondTransfer_rational_upper w ell d m n hd hde)
    (sq_nonneg _) (Real.exp_pos _).le

end
end PC631
