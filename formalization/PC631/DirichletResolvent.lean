import Mathlib

/-!
# Exact scalar Dirichlet resolvent

The transfer function in manuscript Section 2.1 is obtained from the
second-order recurrence with characteristic roots r and 1/r. We use
integer indices, so the boundary conditions and both nearest-neighbor
steps have no truncated-subtraction conventions.

The characteristic-root choice and bounds for r(iω), the Fourier /
Laplace transform representation of the actual matrix Gramians,
and the conductance asymptotics are still separate obligations.
-/

namespace PC631
noncomputable section

variable {R : Type*} [Field R]

def leftMode (r : R) (i : ℤ) : R := r^i - r^(-i)

def rightMode (r : R) (ell i : ℤ) : R := leftMode r (ell-i)

def modeWronskian (r : R) (ell : ℤ) : R :=
  (r-r⁻¹)*leftMode r ell

theorem leftMode_zero (r : R) : leftMode r 0 = 0 := by
  simp [leftMode]

theorem rightMode_end (r : R) (ell : ℤ) : rightMode r ell ell = 0 := by
  simp [rightMode, leftMode_zero]

theorem leftMode_recurrence (r : R) (hr : r ≠ 0) (i : ℤ) :
    (r+r⁻¹)*leftMode r i = leftMode r (i-1) + leftMode r (i+1) := by
  unfold leftMode
  rw [show -(i-1) = -i+1 by omega, show -(i+1) = -i-1 by omega]
  simp only [zpow_add₀ hr, zpow_sub₀ hr, zpow_one, div_eq_mul_inv]
  ring

theorem rightMode_recurrence (r : R) (hr : r ≠ 0) (ell i : ℤ) :
    (r+r⁻¹)*rightMode r ell i =
      rightMode r ell (i-1)+rightMode r ell (i+1) := by
  unfold rightMode
  rw [show ell-(i-1) = ell-i+1 by omega,
    show ell-(i+1) = ell-i-1 by omega]
  rw [leftMode_recurrence r hr (ell-i), add_comm]

/-- Constant discrete Wronskian of the two homogeneous solutions. -/
theorem modeWronskian_identity (r : R) (hr : r ≠ 0) (ell i : ℤ) :
    leftMode r (i+1)*rightMode r ell i -
      leftMode r i*rightMode r ell (i+1) = modeWronskian r ell := by
  have hpow : r^ell = r^i*r^(ell-i) := by
    rw [← zpow_add₀ hr]
    congr 1
    omega
  have hneg : r^(-ell) = r^(-i)*r^(-(ell-i)) := by
    rw [← zpow_add₀ hr]
    congr 1
    omega
  unfold rightMode modeWronskian leftMode
  rw [show ell-(i+1) = ell-i-1 by omega,
    show -(i+1) = -i-1 by omega,
    show -(ell-i-1) = -(ell-i)+1 by omega,
    hpow, hneg]
  simp only [zpow_add₀ hr, zpow_sub₀ hr, zpow_one, div_eq_mul_inv]
  field_simp
  <;> ring

def scalarDirichletGreen (r : R) (ell i j : ℤ) : R :=
  if i ≤ j then
    leftMode r i*rightMode r ell j/modeWronskian r ell
  else leftMode r j*rightMode r ell i/modeWronskian r ell

theorem scalarGreen_of_le (r : R) (ell i j : ℤ) (h : i ≤ j) :
    scalarDirichletGreen r ell i j =
      leftMode r i*rightMode r ell j/modeWronskian r ell := by
  simp [scalarDirichletGreen, h]

theorem scalarGreen_of_ge (r : R) (ell i j : ℤ) (h : j ≤ i) :
    scalarDirichletGreen r ell i j =
      leftMode r j*rightMode r ell i/modeWronskian r ell := by
  rcases lt_or_eq_of_le h with hlt | heq
  · simp [scalarDirichletGreen, not_le.mpr hlt]
  · subst i
    simp [scalarDirichletGreen]

theorem scalarGreen_left_boundary (r : R) (ell j : ℤ) (hj : 0 ≤ j) :
    scalarDirichletGreen r ell 0 j = 0 := by
  rw [scalarGreen_of_le r ell 0 j hj, leftMode_zero, zero_mul, zero_div]

theorem scalarGreen_right_boundary (r : R) (ell j : ℤ) (hj : j ≤ ell) :
    scalarDirichletGreen r ell ell j = 0 := by
  rw [scalarGreen_of_ge r ell ell j hj, rightMode_end, mul_zero, zero_div]

/-- The exact inhomogeneous recurrence, including the unit jump at j. -/
theorem scalarGreen_recurrence (r : R) (hr : r ≠ 0) (ell i j : ℤ)
    (hW : modeWronskian r ell ≠ 0) :
    (r+r⁻¹)*scalarDirichletGreen r ell i j -
      scalarDirichletGreen r ell (i-1) j -
      scalarDirichletGreen r ell (i+1) j =
        if i = j then 1 else 0 := by
  rcases lt_trichotomy i j with hij | heq | hji
  · rw [if_neg (ne_of_lt hij), scalarGreen_of_le r ell i j hij.le,
      scalarGreen_of_le r ell (i-1) j (by omega),
      scalarGreen_of_le r ell (i+1) j (by omega)]
    calc
      _ = ((r+r⁻¹)*leftMode r i -
          (leftMode r (i-1)+leftMode r (i+1)))*rightMode r ell j /
          modeWronskian r ell := by ring
      _ = 0 := by rw [leftMode_recurrence r hr i, sub_self, zero_mul, zero_div]
  · subst i
    rw [if_pos rfl, scalarGreen_of_le r ell j j le_rfl,
      scalarGreen_of_le r ell (j-1) j (by omega),
      scalarGreen_of_ge r ell (j+1) j (by omega)]
    calc
      _ = (((r+r⁻¹)*leftMode r j-leftMode r (j-1))*rightMode r ell j -
          leftMode r j*rightMode r ell (j+1))/modeWronskian r ell := by ring
      _ = (leftMode r (j+1)*rightMode r ell j -
          leftMode r j*rightMode r ell (j+1))/modeWronskian r ell := by
        rw [leftMode_recurrence r hr j]
        ring
      _ = 1 := by rw [modeWronskian_identity r hr ell j, div_self hW]
  · rw [if_neg (ne_of_gt hji), scalarGreen_of_ge r ell i j hji.le,
      scalarGreen_of_ge r ell (i-1) j (by omega),
      scalarGreen_of_ge r ell (i+1) j (by omega)]
    calc
      _ = leftMode r j * ((r+r⁻¹)*rightMode r ell i -
          (rightMode r ell (i-1)+rightMode r ell (i+1))) /
          modeWronskian r ell := by ring
      _ = 0 := by rw [rightMode_recurrence r hr ell i, sub_self, mul_zero, zero_div]

/-- The finite physical scalar resolvent satisfies the exact forced
Dirichlet recurrence when r solves the characteristic equation.
This is valid over ℂ and in particular at nonzero imaginary frequency
whenever the root and denominator hypotheses hold. -/
theorem momentumTransfer_recurrence (r a z : R) (hr : r ≠ 0) (ha : a ≠ 0)
    (ell i j : ℤ) (hW : modeWronskian r ell ≠ 0)
    (hroot : z^2 + 2*a = a*(r+r⁻¹)) :
    (z^2+2*a)*((z/a)*scalarDirichletGreen r ell i j) -
      a*((z/a)*scalarDirichletGreen r ell (i-1) j) -
      a*((z/a)*scalarDirichletGreen r ell (i+1) j) =
        if i = j then z else 0 := by
  rw [hroot]
  calc
    _ = z*((r+r⁻¹)*scalarDirichletGreen r ell i j -
        scalarDirichletGreen r ell (i-1) j -
        scalarDirichletGreen r ell (i+1) j) := by field_simp <;> ring
    _ = _ := by rw [scalarGreen_recurrence r hr ell i j hW]; split_ifs <;> simp

/-- Factorization into the direct and reflected paths used in the
internal bond formula. The proof is a pure algebraic consequence of
the ordered Green branch; it does not assume the transfer asymptotic. -/
theorem scalarGreen_image_factor (r : R) (hr : r ≠ 0)
    (ell i j : ℤ) (hij : i ≤ j) :
    scalarDirichletGreen r ell i j =
      (r^(j-i)*(1-r^(2*i))*(1-r^(2*(ell-j)))) /
        ((r⁻¹-r)*(1-r^(2*ell))) := by
  rw [scalarGreen_of_le r ell i j hij]
  have hmode (k : ℤ) : leftMode r k = -(r^(-k))*(1-r^(2*k)) := by
    unfold leftMode
    rw [neg_mul, mul_sub, mul_one, ← zpow_add₀ hr]
    rw [show -k+2*k=k by omega]
    ring
  rw [rightMode, modeWronskian, hmode i, hmode (ell-j), hmode ell]
  have hn : (-(r^(-i))*(1-r^(2*i)))*
      (-(r^(-(ell-j)))*(1-r^(2*(ell-j)))) =
      r^(-ell)*(r^(j-i)*(1-r^(2*i))*(1-r^(2*(ell-j)))) := by
    have hpow : r^(-i)*r^(-(ell-j)) = r^(-ell)*r^(j-i) := by
      rw [← zpow_add₀ hr, ← zpow_add₀ hr]
      congr 1
      omega
    calc
      _ = (r^(-i)*r^(-(ell-j)))*(1-r^(2*i))*(1-r^(2*(ell-j))) := by ring
      _ = _ := by rw [hpow]; ring
  rw [hn]
  have hd : (r-r⁻¹)*(-(r^(-ell))*(1-r^(2*ell))) =
      r^(-ell)*((r⁻¹-r)*(1-r^(2*ell))) := by ring
  rw [hd, mul_div_mul_left _ _ (zpow_ne_zero _ hr)]

end
end PC631
