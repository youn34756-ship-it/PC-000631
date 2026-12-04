import Mathlib

/-!
# Fixed-end chain geometry

A stretch vector has n+1 entries and sum zero. Its n adjacent
differences are the momentum equation's stretch force, up to sign
and the positive spring coefficient. Their simultaneous vanishing
forces the stretch vector to vanish.

For a momentum vector with n+1 entries (one or more sites), the
matched-friction damping form is the sum of its two endpoint squares
and the n squared adjacent differences. It is positive definite.
The Hilbert-space identification of these coordinate formulas with
the actual deterministic generator still needs to be made.
-/

open scoped BigOperators

namespace PC631
noncomputable section

def chainDifferences {n : ℕ} (r : Fin (n + 1) → ℝ) (i : Fin n) : ℝ :=
  r i.succ - r i.castSucc

theorem chain_constant_of_differences_zero {n : ℕ} (r : Fin (n + 1) → ℝ)
    (h : ∀ i : Fin n, chainDifferences r i = 0) :
    ∀ j : Fin (n + 1), r j = r 0 := by
  intro j
  induction j using Fin.induction with
  | zero => rfl
  | succ i hi =>
    have he : r i.succ = r i.castSucc := sub_eq_zero.mp (h i)
    exact he.trans hi

/-- The force on the zero-sum physical stretch subspace has no kernel. -/
theorem stretch_zero_of_force_zero {n : ℕ} (r : Fin (n + 1) → ℝ)
    (hsum : ∑ j, r j = 0)
    (hforce : ∀ i : Fin n, chainDifferences r i = 0) :
    r = 0 := by
  have hc := chain_constant_of_differences_zero r hforce
  have ht : (∑ j, r j) = (n + 1 : ℝ) * r 0 := by
    calc
      _ = ∑ _j : Fin (n + 1), r 0 :=
        Finset.sum_congr rfl (fun j _ => hc j)
      _ = _ := by simp [nsmul_eq_mul]
  rw [hsum] at ht
  have hz : r 0 = 0 :=
    (mul_eq_zero.mp ht.symm).resolve_left (by positivity)
  funext j
  exact (hc j).trans hz

/-- The adjacent-difference map is injective on zero-sum stretches. -/
theorem stretch_force_injective {n : ℕ} (r s : Fin (n + 1) → ℝ)
    (hr : ∑ j, r j = 0) (hs : ∑ j, s j = 0)
    (h : ∀ i : Fin n, chainDifferences r i = chainDifferences s i) :
    r = s := by
  have hz : r - s = 0 := by
    apply stretch_zero_of_force_zero
    · simp [Pi.sub_apply, Finset.sum_sub_distrib, hr, hs]
    · intro i
      have he := h i
      simp only [chainDifferences] at he
      simp only [chainDifferences, Pi.sub_apply]
      linarith
  exact sub_eq_zero.mp hz

def chainDamping {n : ℕ} (p : Fin (n + 1) → ℝ) : ℝ :=
  (p 0)^2 + (p (Fin.last n))^2 +
    ∑ i : Fin n, (chainDifferences p i)^2

theorem chainDamping_nonneg {n : ℕ} (p : Fin (n + 1) → ℝ) :
    0 ≤ chainDamping p := by
  unfold chainDamping
  positivity

/-- The matched boundary and exchange damping vanishes only at zero.
This includes both endpoints and every nearest-neighbor bond. -/
theorem chainDamping_zero_iff {n : ℕ} (p : Fin (n + 1) → ℝ) :
    chainDamping p = 0 ↔ p = 0 := by
  constructor
  · intro h
    have hs : 0 ≤ ∑ i : Fin n, (chainDifferences p i)^2 := by positivity
    have hp0 : p 0 = 0 := by
      by_contra hn
      have hpos : 0 < (p 0)^2 := sq_pos_of_ne_zero hn
      unfold chainDamping at h
      linarith [sq_nonneg (p (Fin.last n))]
    have hsum : (∑ i : Fin n, (chainDifferences p i)^2) = 0 := by
      unfold chainDamping at h
      linarith [sq_nonneg (p 0), sq_nonneg (p (Fin.last n))]
    have hgrad (i : Fin n) : chainDifferences p i = 0 := by
      have hle : (chainDifferences p i)^2 ≤
          ∑ j : Fin n, (chainDifferences p j)^2 := by
        exact Finset.single_le_sum (f := fun j : Fin n => (chainDifferences p j)^2)
          (fun j _ => sq_nonneg _) (Finset.mem_univ i)
      rw [hsum] at hle
      by_contra hn
      exact (not_lt_of_ge hle) (sq_pos_of_ne_zero hn)
    funext j
    exact (chain_constant_of_differences_zero p hgrad j).trans hp0
  · rintro rfl
    simp [chainDamping, chainDifferences]

theorem chainDamping_pos {n : ℕ} (p : Fin (n + 1) → ℝ) (hp : p ≠ 0) :
    0 < chainDamping p :=
  lt_of_le_of_ne (chainDamping_nonneg p)
    (Ne.symm (fun h => hp ((chainDamping_zero_iff p).mp h)))

end
end PC631
