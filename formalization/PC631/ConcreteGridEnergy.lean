import PC631.ConcreteConductanceContinuum
import PC631.MatchedKernelIdentity
import PC631.ConcreteEnergyBounds
import PC631.ConcreteConductanceFrequency

/-!
# From the microscopic conductances to separated-grid energy densities

The rescaled floor-grid kernel converges to the explicit image kernel.
For a fixed separation from the diagonal, it also admits a uniform
upper bound independent of the mesh size. The sampled continuous
profile therefore has the corresponding pointwise energy limit.
-/

open Filter Set
open scoped Topology

namespace PC631
noncomputable section

def scaledConductanceGrid (N : ℕ) (x y : ℝ) : ℝ :=
  (N:ℝ)^2 * Real.sqrt (N:ℝ) *
    concretePhysicalConductance (N-1) (conductanceFloor N x) (conductanceFloor N y)

theorem scaledConductanceGrid_nonneg (N : ℕ) (x y : ℝ) :
    0 ≤ scaledConductanceGrid N x y := by
  unfold scaledConductanceGrid
  exact mul_nonneg (by positivity) (concretePhysicalConductance_nonneg _ _ _)

theorem scaledConductanceGrid_symm (N : ℕ) (x y : ℝ)
    (hN : 0 < N) (hx : x ≤ 1) (hy : y ≤ 1) :
    scaledConductanceGrid N x y = scaledConductanceGrid N y x := by
  have ha := conductanceFloor_le N x hx
  have hb := conductanceFloor_le N y hy
  unfold scaledConductanceGrid
  rw [concretePhysicalConductance_symm (N-1) _ _ (by omega) (by omega)]

theorem scaledConductanceGrid_limit_ordered (x y : ℝ)
    (hx : 0 < x) (hxy : x < y) (hy : y < 1) (hne : x+y ≠ 1) :
    Tendsto (fun N : ℕ => scaledConductanceGrid N x y) atTop
      (𝓝 (imageKernel matchedKernelPrefactor x y)) := by
  rw [← matchedContinuumImageKernel_eq_imageKernel x y hx hxy hy]
  exact concretePhysicalConductance_continuum x y hx hxy hy hne

theorem scaledConductanceGrid_limit (x y : ℝ)
    (hx0 : 0 < x) (hx1 : x < 1) (hy0 : 0 < y) (hy1 : y < 1)
    (hne : x ≠ y) (hreflect : x+y ≠ 1) :
    Tendsto (fun N : ℕ => scaledConductanceGrid N x y) atTop
      (𝓝 (imageKernel matchedKernelPrefactor x y)) := by
  rcases lt_or_gt_of_ne hne with hxy | hyx
  · exact scaledConductanceGrid_limit_ordered x y hx0 hxy hy1 hreflect
  · have h := scaledConductanceGrid_limit_ordered y x hy0 hyx hx1
      (by simpa [add_comm] using hreflect)
    have hk : imageKernel matchedKernelPrefactor y x =
        imageKernel matchedKernelPrefactor x y := by
      unfold imageKernel
      rw [show x-y = -(y-x) by ring, imageSum_neg, add_comm y x]
    rw [hk] at h
    apply Tendsto.congr' _ h
    filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
    exact scaledConductanceGrid_symm N y x hN hy1.le hx1.le

theorem conductanceFloor_gap_lower (N : ℕ) (x y : ℝ)
    (hx : 0 ≤ x) (hxy : x ≤ y) :
    (N:ℝ)*(y-x)-2 ≤ ((conductanceFloor N y-conductanceFloor N x:ℕ):ℝ) := by
  have hx' := Nat.abs_floor_sub_le (mul_nonneg (Nat.cast_nonneg N) hx)
  have hy' := Nat.abs_floor_sub_le (mul_nonneg (Nat.cast_nonneg N) (hx.trans hxy))
  have hax := (abs_le.mp hx').2
  have hay := (abs_le.mp hy').1
  rw [Nat.cast_sub (conductanceFloor_mono N hxy)]
  unfold conductanceFloor
  linarith

/-- A bound uniform over all ordered pairs separated by at least δ,
for every mesh fine enough that Nδ≥4. -/
theorem scaledConductanceGrid_separated_upper (N : ℕ) (x y δ : ℝ)
    (hN : 0 < N) (hx : 0 ≤ x) (hy : y ≤ 1)
    (hδ : 0 < δ) (hsep : δ ≤ y-x) (hmesh : 4 ≤ (N:ℝ)*δ) :
    scaledConductanceGrid N x y ≤
      physicalConductanceUpperConstant / ((δ/2)^2*Real.sqrt (δ/2)) := by
  have hNR : 0 < (N:ℝ) := by exact_mod_cast hN
  have hxy : x ≤ y := by linarith
  let a := conductanceFloor N x
  let b := conductanceFloor N y
  let d : ℝ := ((b-a:ℕ):ℝ)
  have hgap : (N:ℝ)*(y-x)-2 ≤ d := conductanceFloor_gap_lower N x y hx hxy
  have hmul := mul_le_mul_of_nonneg_left hsep hNR.le
  have hdlo : (δ/2)*(N:ℝ) ≤ d := by
    nlinarith
  have hd0 : 0 < d := (by positivity : 0 < (δ/2)*(N:ℝ)).trans_le hdlo
  have hab : a < b := by
    have h : 0 < b-a := by
      dsimp [d] at hd0
      exact_mod_cast hd0
    omega
  have hb : b ≤ N := conductanceFloor_le N y hy
  have hu := concretePhysicalConductance_upper_rpow N a b hN hab hb
  change concretePhysicalConductance (N-1) a b ≤
    physicalConductanceUpperConstant/(d^(5/2:ℝ)) at hu
  rw [fractional_distance_power d hd0] at hu
  have hden : ((δ/2)*(N:ℝ))^2*Real.sqrt ((δ/2)*(N:ℝ)) ≤
      d^2*Real.sqrt d := by gcongr
  have hp : 0 < ((δ/2)*(N:ℝ))^2*Real.sqrt ((δ/2)*(N:ℝ)) := by positivity
  have hc := div_le_div_of_nonneg_left physicalConductanceUpperConstant_nonneg hp hden
  have hs : 0 ≤ (N:ℝ)^2*Real.sqrt (N:ℝ) := by positivity
  unfold scaledConductanceGrid
  change (N:ℝ)^2*Real.sqrt (N:ℝ)*concretePhysicalConductance (N-1) a b ≤ _
  calc
    _ ≤ (N:ℝ)^2*Real.sqrt (N:ℝ)*
        (physicalConductanceUpperConstant/(d^2*Real.sqrt d)) :=
      mul_le_mul_of_nonneg_left hu hs
    _ ≤ (N:ℝ)^2*Real.sqrt (N:ℝ)*
        (physicalConductanceUpperConstant/
          (((δ/2)*(N:ℝ))^2*Real.sqrt ((δ/2)*(N:ℝ)))) :=
      mul_le_mul_of_nonneg_left hc hs
    _ = _ := by
      rw [Real.sqrt_mul (by positivity : 0 ≤ δ/2)]
      have hδs : 0 < Real.sqrt (δ/2) := by positivity
      have hNs : 0 < Real.sqrt (N:ℝ) := by positivity
      field_simp
      <;> ring

def sampledGridEnergyDensity (F : ℝ → ℝ) (N : ℕ) (x y : ℝ) : ℝ :=
  scaledConductanceGrid N x y *
    (F ((conductanceFloor N x:ℝ)/(N:ℝ)) -
      F ((conductanceFloor N y:ℝ)/(N:ℝ)))^2

theorem sampledGridEnergyDensity_limit (F : ℝ → ℝ) (hF : Continuous F)
    (x y : ℝ) (hx0 : 0 < x) (hx1 : x < 1) (hy0 : 0 < y) (hy1 : y < 1)
    (hne : x ≠ y) (hreflect : x+y ≠ 1) :
    Tendsto (fun N : ℕ => sampledGridEnergyDensity F N x y) atTop
      (𝓝 (imageKernel matchedKernelPrefactor x y * (F x-F y)^2)) := by
  have hx := hF.continuousAt.tendsto.comp (conductanceFloor_ratio x hx0.le)
  have hy := hF.continuousAt.tendsto.comp (conductanceFloor_ratio y hy0.le)
  exact (scaledConductanceGrid_limit x y hx0 hx1 hy0 hy1 hne hreflect).mul
    ((hx.sub hy).pow 2)

end
end PC631
