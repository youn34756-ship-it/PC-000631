import PC631.MatchedBond

/-!
# Uniqueness of the matched Dirichlet resolvent

Checking the Green recurrence alone does not identify an inverse.
This file proves uniqueness of the finite Dirichlet problem, and
derives the momentum recurrence by eliminating position from the
actual matched-friction block equations at K=lambda=gamma=1.

The block equations must still be instantiated with the concrete
causal operator resolvent. No equality with the physical Gramian is
assumed or asserted here.
-/

namespace PC631
noncomputable section

section General
variable {R : Type*} [Field R]

theorem homogeneous_dirichlet_zero (r : R) (ell : ℕ) (u : ℤ → R)
    (hr : r ≠ 0) (hell : 0 < ell)
    (hW : modeWronskian r (ell : ℤ) ≠ 0)
    (h0 : u 0 = 0) (hend : u (ell : ℤ) = 0)
    (hrec : ∀ i : ℤ, 0 < i → i < (ell : ℤ) →
      (r+r⁻¹)*u i-u (i-1)-u (i+1) = 0) :
    ∀ n : ℕ, n ≤ ell → u (n : ℤ) = 0 := by
  have hA : r-r⁻¹ ≠ 0 := by
    intro h
    apply hW
    simp [modeWronskian, h]
  have hB : leftMode r (ell : ℤ) ≠ 0 := by
    intro h
    apply hW
    simp [modeWronskian, h]
  let c : R := u 1/(r-r⁻¹)
  have hmode1 : leftMode r 1 = r-r⁻¹ := by simp [leftMode]
  have hprod : ∀ n : ℕ, n ≤ ell →
      u (n : ℤ) = c*leftMode r (n : ℤ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      by_cases hz : n = 0
      · subst n
        simp [h0, leftMode_zero]
      by_cases h1 : n = 1
      · subst n
        rw [Nat.cast_one, hmode1]
        dsimp [c]
        exact (div_mul_cancel₀ (u 1) hA).symm
      have hn2 : 2 ≤ n := by omega
      have hp := ih (n-1) (by omega) (by omega)
      have hpp := ih (n-2) (by omega) (by omega)
      have e1 : ((n-1 : ℕ) : ℤ) = (n : ℤ)-1 := by omega
      have e2 : ((n-2 : ℕ) : ℤ) = (n : ℤ)-2 := by omega
      rw [e1] at hp
      rw [e2] at hpp
      have hu := hrec ((n : ℤ)-1) (by omega) (by omega)
      have hm := leftMode_recurrence r hr ((n : ℤ)-1)
      rw [show (n : ℤ)-1-1 = (n : ℤ)-2 by omega,
        show (n : ℤ)-1+1 = (n : ℤ) by omega] at hu hm
      calc
        _ = (r+r⁻¹)*u ((n : ℤ)-1)-u ((n : ℤ)-2) := by
          linear_combination -hu
        _ = _ := by
          rw [hp, hpp]
          linear_combination c*hm
  have he := hprod ell le_rfl
  rw [hend] at he
  have hc : c = 0 := (mul_eq_zero.mp he.symm).resolve_right hB
  intro n hn
  rw [hprod n hn, hc, zero_mul]

end General

theorem matchedWronskian_ne_zero (w : ℝ) (ell : ℕ)
    (hw : w ≠ 0) (hell : 0 < ell) :
    modeWronskian (matchedR w) (ell : ℤ) ≠ 0 := by
  let r := matchedR w
  let z := matchedZ w
  have hr : r ≠ 0 := matchedR_ne_zero w
  have hz : z ≠ 0 := matchedZ_ne_zero w hw
  have hz2 : z+2 ≠ 0 := by
    intro h
    have hreal := congrArg Complex.re h
    simp [z, matchedZ, Complex.mul_re] at hreal
  have hdiff : r-r⁻¹ ≠ 0 := by
    intro h
    have hr' : r⁻¹-r = 0 := neg_eq_zero.mp (by rw [neg_sub]; exact h)
    have hc : matchedA w*(r⁻¹-r)=z*(z+2) :=
      matchedCharacteristicDifference w
    rw [hr', mul_zero] at hc
    exact mul_ne_zero hz hz2 hc.symm
  have hmode : leftMode r (ell : ℤ) =
      -(r^(-(ell : ℤ)))*(1-r^(2*(ell : ℤ))) := by
    unfold leftMode
    rw [neg_mul, mul_sub, mul_one, ← zpow_add₀ hr,
      show -(ell : ℤ)+2*(ell : ℤ)=(ell : ℤ) by omega]
    ring
  have hd : 1-r^(2*(ell : ℤ)) ≠ 0 := by
    rw [show 2*(ell : ℤ) = ((2*ell : ℕ) : ℤ) by omega, zpow_natCast]
    exact matchedDenominator_ne_zero w ell hw hell
  change (r-r⁻¹)*leftMode r (ell : ℤ) ≠ 0
  rw [hmode]
  exact mul_ne_zero hdiff (mul_ne_zero (neg_ne_zero.mpr (zpow_ne_zero _ hr)) hd)

theorem matchedMomentumTransfer_left (w : ℝ) (ell j : ℤ) (hj : 0 ≤ j) :
    matchedMomentumTransfer w ell 0 j = 0 := by
  unfold matchedMomentumTransfer
  rw [scalarGreen_left_boundary _ _ _ hj, mul_zero]

theorem matchedMomentumTransfer_right (w : ℝ) (ell j : ℤ) (hj : j ≤ ell) :
    matchedMomentumTransfer w ell ell j = 0 := by
  unfold matchedMomentumTransfer
  rw [scalarGreen_right_boundary _ _ _ hj, mul_zero]

theorem matchedMomentumTransfer_equation (w : ℝ) (ell : ℕ) (i j : ℤ)
    (hw : w ≠ 0) (hell : 0 < ell) :
    ((matchedZ w)^2+2*matchedA w)*matchedMomentumTransfer w ell i j -
      matchedA w*matchedMomentumTransfer w ell (i-1) j -
      matchedA w*matchedMomentumTransfer w ell (i+1) j =
        if i=j then matchedZ w else 0 :=
  momentumTransfer_recurrence (matchedR w) (matchedA w) (matchedZ w)
    (matchedR_ne_zero w) (matchedA_ne_zero w) ell i j
    (matchedWronskian_ne_zero w ell hw hell) (matchedCharacteristic w)

/-- Any momentum solution of the forced tridiagonal equation with
physical zero endpoints equals the explicit Green expression. -/
theorem matchedMomentum_unique (w : ℝ) (ell j : ℕ) (p : ℤ → ℂ)
    (hw : w ≠ 0) (hell : 0 < ell) (hj : j ≤ ell)
    (h0 : p 0 = 0) (hend : p ell = 0)
    (hrec : ∀ i : ℤ, 0 < i → i < (ell : ℤ) →
      ((matchedZ w)^2+2*matchedA w)*p i -
        matchedA w*p (i-1)-matchedA w*p (i+1) =
          if i=(j : ℤ) then matchedZ w else 0) :
    ∀ i : ℕ, i ≤ ell → p i = matchedMomentumTransfer w ell i j := by
  let H : ℤ → ℂ := fun i => matchedMomentumTransfer w ell i j
  let u : ℤ → ℂ := fun i => p i-H i
  have h0' : u 0 = 0 := by
    dsimp [u,H]
    rw [h0, matchedMomentumTransfer_left _ _ _ (by positivity), sub_self]
  have hE' : u ell = 0 := by
    dsimp [u,H]
    rw [hend, matchedMomentumTransfer_right _ _ _ (by exact_mod_cast hj), sub_self]
  have hu (i : ℤ) (hi : 0 < i) (hi' : i < (ell : ℤ)) :
      (matchedR w+(matchedR w)⁻¹)*u i-u (i-1)-u (i+1) = 0 := by
    have hp := hrec i hi hi'
    have hg := matchedMomentumTransfer_equation w ell i j hw hell
    have he : matchedA w*((matchedR w+(matchedR w)⁻¹)*u i-
        u (i-1)-u (i+1)) = 0 := by
      calc
        _ = ((matchedZ w)^2+2*matchedA w)*u i -
              matchedA w*u (i-1)-matchedA w*u (i+1) := by
          rw [matchedCharacteristic]
          ring
        _ = _ := by
          dsimp [u,H]
          linear_combination hp-hg
    exact (mul_eq_zero.mp he).resolve_left (matchedA_ne_zero w)
  intro i hi
  have h := homogeneous_dirichlet_zero (matchedR w) ell u
    (matchedR_ne_zero w) hell (matchedWronskian_ne_zero w ell hw hell)
    h0' hE' hu i hi
  exact sub_eq_zero.mp h

def scalarDirichletLaplacian (f : ℤ → ℂ) (i : ℤ) : ℂ :=
  2*f i-f (i-1)-f (i+1)

/-- Exact elimination of the position variable from the resolvent
block equations z*q=p and z*p+L_D(q+p)=source. -/
theorem matched_block_eliminate (w : ℝ) (ell j : ℕ) (q p : ℤ → ℂ)
    (hQ : ∀ i : ℤ, 0 ≤ i → i ≤ (ell : ℤ) → matchedZ w*q i=p i)
    (hP : ∀ i : ℤ, 0 < i → i < (ell : ℤ) →
      matchedZ w*p i+scalarDirichletLaplacian (q+p) i =
        if i=(j : ℤ) then 1 else 0) :
    ∀ i : ℤ, 0 < i → i < (ell : ℤ) →
      ((matchedZ w)^2+2*matchedA w)*p i -
        matchedA w*p (i-1)-matchedA w*p (i+1) =
          if i=(j : ℤ) then matchedZ w else 0 := by
  intro i hi hi'
  have hp := hP i hi hi'
  have h0 := hQ i hi.le hi'.le
  have hL := hQ (i-1) (by omega) (by omega)
  have hR := hQ (i+1) (by omega) (by omega)
  simp only [scalarDirichletLaplacian, Pi.add_apply] at hp
  unfold matchedA
  split_ifs at hp ⊢ <;>
    linear_combination matchedZ w*hp-2*h0+hL+hR

/-- The actual block equations now determine every entry of the
momentum resolvent. The physical construction of those equations
from a concrete operator remains separate. -/
theorem matched_block_momentum_identification (w : ℝ) (ell j : ℕ)
    (q p : ℤ → ℂ) (hw : w ≠ 0) (hell : 0 < ell) (hj : j ≤ ell)
    (h0 : p 0 = 0) (hend : p ell = 0)
    (hQ : ∀ i : ℤ, 0 ≤ i → i ≤ (ell : ℤ) → matchedZ w*q i=p i)
    (hP : ∀ i : ℤ, 0 < i → i < (ell : ℤ) →
      matchedZ w*p i+scalarDirichletLaplacian (q+p) i =
        if i=(j : ℤ) then 1 else 0) :
    ∀ i : ℕ, i ≤ ell → p i = matchedMomentumTransfer w ell i j :=
  matchedMomentum_unique w ell j p hw hell hj h0 hend
    (matched_block_eliminate w ell j q p hQ hP)

end
end PC631
