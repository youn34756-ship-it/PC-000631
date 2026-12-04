import PC631.MatchedRoot

/-!
# Identification of the internal-bond transfer

The scalar momentum resolvent from DirichletResolvent.lean is
multiplied by z/a. The mixed difference of its four entries, divided
by two for the normalized bond vectors, gives the internal transfer
in PROOF.md Section 2.1. The ordered branch is valid for adjacent
bonds as well (i+1=j). No continuum approximation is made here.
Identification of this scalar resolvent with the matrix propagator
and Parseval for the physical Gramian are separate obligations.
-/

namespace PC631
noncomputable section

def leftPath {R : Type*} [Field R] (r : R) (i : ℤ) : R :=
  r^(-i)-r^i

def rightPath {R : Type*} [Field R] (r : R) (ell j : ℤ) : R :=
  r^j-r^(2*ell-j)

theorem imageNumerator_separable {R : Type*} [Field R]
    (r : R) (hr : r ≠ 0) (ell i j : ℤ) :
    r^(j-i)*(1-r^(2*i))*(1-r^(2*(ell-j))) =
      leftPath r i*rightPath r ell j := by
  have hA : r^(-i)*(1-r^(2*i)) = leftPath r i := by
    unfold leftPath
    rw [mul_sub, mul_one, ← zpow_add₀ hr, show -i+2*i=i by omega]
  have hB : r^j*(1-r^(2*(ell-j))) = rightPath r ell j := by
    unfold rightPath
    rw [mul_sub, mul_one, ← zpow_add₀ hr,
      show j+2*(ell-j)=2*ell-j by omega]
  rw [← hA, ← hB]
  have hp : r^(j-i)=r^(-i)*r^j := by
    rw [← zpow_add₀ hr]
    congr 1
    omega
  rw [hp]
  ring

theorem leftPath_difference {R : Type*} [Field R]
    (r : R) (hr : r ≠ 0) (i : ℤ) :
    leftPath r (i+1)-leftPath r i =
      (1-r)*(r^(-i-1)*(1+r^(2*i+1))) := by
  have h1 : r^(-i-1)*r^(2*i+1)=r^i := by
    rw [← zpow_add₀ hr]
    congr 1
    omega
  have h2 : r^(-i-1)*r=r^(-i) := by
    calc
      _ = r^(-i-1)*r^(1:ℤ) := by rw [zpow_one]
      _ = _ := by rw [← zpow_add₀ hr]; congr 1; omega
  unfold leftPath
  rw [show -(i+1) = -i-1 by omega, zpow_add₀ hr i 1, zpow_one,
    mul_add, mul_one, h1, ← h2]
  ring

theorem rightPath_difference {R : Type*} [Field R]
    (r : R) (hr : r ≠ 0) (ell j : ℤ) :
    rightPath r ell (j+1)-rightPath r ell j =
      (r-1)*(r^j*(1+r^(2*(ell-j)-1))) := by
  have h1 : r^j*r^(2*(ell-j)-1)=r^(2*ell-j-1) := by
    rw [← zpow_add₀ hr]
    congr 1
    omega
  have h2 : r^(2*ell-j-1)*r=r^(2*ell-j) := by
    calc
      _ = r^(2*ell-j-1)*r^(1:ℤ) := by rw [zpow_one]
      _ = _ := by rw [← zpow_add₀ hr]; congr 1; omega
  unfold rightPath
  rw [show 2*ell-(j+1)=2*ell-j-1 by omega,
    zpow_add₀ hr j 1, zpow_one, mul_add, mul_one, h1, ← h2]
  ring

def matchedMomentumTransfer (w : ℝ) (ell i j : ℤ) : ℂ :=
  (matchedZ w/matchedA w)*scalarDirichletGreen (matchedR w) ell i j

theorem matchedMomentumTransfer_separable (w : ℝ) (ell i j : ℤ)
    (hw : w ≠ 0) (hij : i ≤ j) :
    matchedMomentumTransfer w ell i j =
      leftPath (matchedR w) i*rightPath (matchedR w) ell j /
        ((2+matchedZ w)*(1-matchedR w^(2*ell))) := by
  let r := matchedR w
  let z := matchedZ w
  let a := matchedA w
  have hr : r ≠ 0 := matchedR_ne_zero w
  have hz : z ≠ 0 := matchedZ_ne_zero w hw
  have hc : a*(r⁻¹-r)=z*(z+2) := matchedCharacteristicDifference w
  change (z/a)*scalarDirichletGreen r ell i j = _
  rw [scalarGreen_image_factor r hr ell i j hij,
    imageNumerator_separable r hr ell i j]
  change (z/a)*((leftPath r i*rightPath r ell j)/
    ((r⁻¹-r)*(1-r^(2*ell)))) =
      (leftPath r i*rightPath r ell j)/((2+z)*(1-r^(2*ell)))
  rw [div_mul_div_comm]
  have hd : a*((r⁻¹-r)*(1-r^(2*ell))) =
      z*((2+z)*(1-r^(2*ell))) := by
    rw [← mul_assoc, hc]
    ring
  rw [hd, mul_div_mul_left _ _ hz]

/-- The actual normalized mixed difference of four momentum entries. -/
def matchedPhysicalBond (w : ℝ) (ell i j : ℤ) : ℂ :=
  (matchedMomentumTransfer w ell i j -
    matchedMomentumTransfer w ell (i+1) j -
    matchedMomentumTransfer w ell i (j+1) +
    matchedMomentumTransfer w ell (i+1) (j+1))/2

theorem matchedPhysicalBond_formula (w : ℝ) (ell i j : ℤ)
    (hw : w ≠ 0) (hij : i < j) :
    matchedPhysicalBond w ell i j =
      matchedBondPrefactor w * matchedR w^(j-i) *
        (1+matchedR w^(2*i+1))*(1+matchedR w^(2*(ell-j)-1)) /
          (1-matchedR w^(2*ell)) := by
  let r := matchedR w
  let z := matchedZ w
  let a := matchedA w
  let D := (2+z)*(1-r^(2*ell))
  have hr : r ≠ 0 := matchedR_ne_zero w
  have hA : a ≠ 0 := matchedA_ne_zero w
  have hrel : (1-r)^2/r = z^2/a := matchedReflectionPrefactor w
  unfold matchedPhysicalBond
  rw [matchedMomentumTransfer_separable w ell i j hw hij.le,
    matchedMomentumTransfer_separable w ell (i+1) j hw (by omega),
    matchedMomentumTransfer_separable w ell i (j+1) hw (by omega),
    matchedMomentumTransfer_separable w ell (i+1) (j+1) hw (by omega)]
  change ((leftPath r i*rightPath r ell j)/D -
      (leftPath r (i+1)*rightPath r ell j)/D -
      (leftPath r i*rightPath r ell (j+1))/D +
      (leftPath r (i+1)*rightPath r ell (j+1))/D)/2 = _
  have hmix : ((leftPath r i*rightPath r ell j)/D -
      (leftPath r (i+1)*rightPath r ell j)/D -
      (leftPath r i*rightPath r ell (j+1))/D +
      (leftPath r (i+1)*rightPath r ell (j+1))/D)/2 =
      ((leftPath r (i+1)-leftPath r i)*
        (rightPath r ell (j+1)-rightPath r ell j)/D)/2 := by ring
  rw [hmix, leftPath_difference r hr i, rightPath_difference r hr ell j]
  have hp : r^(-i-1)*r^j = r^(j-i)/r := by
    calc
      _ = r^(-i-1+j) := (zpow_add₀ hr _ _).symm
      _ = r^(j-i-1) := by rw [show -i-1+j=j-i-1 by omega]
      _ = _ := by rw [zpow_sub₀ hr, zpow_one]
  have hn : ((1-r)*(r^(-i-1)*(1+r^(2*i+1))))*
        ((r-1)*(r^j*(1+r^(2*(ell-j)-1)))) =
      -((1-r)^2/r)*r^(j-i)*(1+r^(2*i+1))*
        (1+r^(2*(ell-j)-1)) := by
    calc
      _ = -(1-r)^2*(r^(-i-1)*r^j)*(1+r^(2*i+1))*
          (1+r^(2*(ell-j)-1)) := by ring
      _ = _ := by rw [hp]; ring
  rw [hn, hrel]
  unfold matchedBondPrefactor
  change ((-(z^2/a)*r^(j-i)*(1+r^(2*i+1))*
      (1+r^(2*(ell-j)-1)))/D)/2 =
    (-(z^2)/(2*a*(2+z)))*r^(j-i)*(1+r^(2*i+1))*
      (1+r^(2*(ell-j)-1))/(1-r^(2*ell))
  dsimp [D]
  -- Division by zero is total in Lean; the physical nonzero
  -- denominator is established separately for ell>0 and w≠0.
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- Reindex the physical formula with natural path lengths, precisely
the exponents used in MatchedRoot's uniform transfer envelope. -/
theorem matchedPhysicalBond_eq_transfer (w : ℝ) (ell i j : ℕ)
    (hw : w ≠ 0) (hij : i < j) (hj : j < ell) :
    matchedPhysicalBond w (ell : ℤ) (i : ℤ) (j : ℤ) =
      matchedBondTransfer w ell (j-i) (2*i+1) (2*(ell-j)-1) := by
  rw [matchedPhysicalBond_formula w _ _ _ hw (by exact_mod_cast hij)]
  have hd : (j : ℤ)-(i : ℤ) = ((j-i : ℕ) : ℤ) := by omega
  have hm : 2*(i : ℤ)+1 = ((2*i+1 : ℕ) : ℤ) := by omega
  have hn : 2*((ell : ℤ)-(j : ℤ))-1 =
      ((2*(ell-j)-1 : ℕ) : ℤ) := by omega
  have he : 2*(ell : ℤ) = ((2*ell : ℕ) : ℤ) := by omega
  rw [hd, hm, hn, he]
  simp only [zpow_natCast, matchedBondTransfer]

/-- The small-frequency upper estimate is now an estimate of the
actual mixed difference of the scalar Dirichlet transfer. -/
theorem matchedPhysicalBond_gaussian_upper (w : ℝ) (ell i j : ℕ)
    (hw : w ≠ 0) (hij : i < j) (hj : j < ell) (hsmall : |w| ≤ 1) :
    ‖matchedPhysicalBond w (ell : ℤ) (i : ℤ) (j : ℤ)‖^2 ≤
      (w^2+1/(ell : ℝ))^2 * Real.exp (-((j-i : ℕ) : ℝ)*w^2/2) := by
  rw [matchedPhysicalBond_eq_transfer w ell i j hw hij hj]
  exact matchedBondTransfer_gaussian_upper w ell (j-i) (2*i+1)
    (2*(ell-j)-1) hw (by omega) hsmall

end
end PC631
