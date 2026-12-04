import PC631.ConcreteEnergyBounds
import PC631.ConcreteConductanceContinuum
import PC631.ConcreteConductanceFrequency

/-! Vanishing rescaled reservoir-strip energy for sampled Lipschitz
profiles. The two strips count the bath-to-bath edge twice; their
nonnegative sum thus also bounds the energy of the union. -/

open Filter
open scoped Topology BigOperators

namespace PC631
noncomputable section

def concreteReservoirEnergy (N : ℕ) (f : ℕ → ℝ) : ℝ :=
  Real.sqrt (N:ℝ)*
    (∑ d ∈ Finset.range N,
      concretePhysicalConductance (N-1) 0 (d+1)*(f 0-f (d+1))^2) +
  Real.sqrt (N:ℝ)*
    (∑ d ∈ Finset.range N,
      concretePhysicalConductance (N-1) (N-(d+1)) N*
        (f N-f (N-(d+1)))^2)

theorem concreteReservoirEnergy_nonneg (N : ℕ) (f : ℕ → ℝ) :
    0 ≤ concreteReservoirEnergy N f := by
  unfold concreteReservoirEnergy
  apply add_nonneg
  · apply mul_nonneg (Real.sqrt_nonneg _)
    exact Finset.sum_nonneg (fun d _ =>
      mul_nonneg (concretePhysicalConductance_nonneg _ _ _) (sq_nonneg _))
  · apply mul_nonneg (Real.sqrt_nonneg _)
    exact Finset.sum_nonneg (fun d _ =>
      mul_nonneg (concretePhysicalConductance_nonneg _ _ _) (sq_nonneg _))

theorem concreteReservoirEnergy_bound (N : ℕ) (f : ℕ → ℝ) (L : ℝ)
    (hN : 0 < N) (hL : 0 ≤ L)
    (hleft : ∀ d ∈ Finset.range N,
      |f 0-f (d+1)| ≤ L*((d:ℝ)+1)/(N:ℝ))
    (hright : ∀ d ∈ Finset.range N,
      |f N-f (N-(d+1))| ≤ L*((d:ℝ)+1)/(N:ℝ)) :
    concreteReservoirEnergy N f ≤
      4*physicalConductanceUpperConstant*L^2/(N:ℝ) := by
  have hl := concreteLeftBathEnergy_bound N f L hN hL hleft
  have hr := concreteRightBathEnergy_bound N f L hN hL hright
  unfold concreteReservoirEnergy
  calc
    _ ≤ 2*physicalConductanceUpperConstant*L^2/(N:ℝ) +
        2*physicalConductanceUpperConstant*L^2/(N:ℝ) := add_le_add hl hr
    _ = _ := by ring

theorem concreteReservoirEnergy_tendsto_zero (F : ℕ → ℕ → ℝ) (L : ℝ)
    (hL : 0 ≤ L)
    (hleft : ∀ N, 0 < N → ∀ d ∈ Finset.range N,
      |F N 0-F N (d+1)| ≤ L*((d:ℝ)+1)/(N:ℝ))
    (hright : ∀ N, 0 < N → ∀ d ∈ Finset.range N,
      |F N N-F N (N-(d+1))| ≤ L*((d:ℝ)+1)/(N:ℝ)) :
    Tendsto (fun N : ℕ => concreteReservoirEnergy N (F N)) atTop (𝓝 0) := by
  have hbound : ∀ᶠ N : ℕ in atTop,
      ‖concreteReservoirEnergy N (F N)‖ ≤
        4*physicalConductanceUpperConstant*L^2/(N:ℝ) := by
    filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
    rw [Real.norm_eq_abs, abs_of_nonneg (concreteReservoirEnergy_nonneg N (F N))]
    exact concreteReservoirEnergy_bound N (F N) L hN hL
      (hleft N hN) (hright N hN)
  have hz : Tendsto
      (fun N : ℕ => 4*physicalConductanceUpperConstant*L^2/(N:ℝ))
      atTop (𝓝 0) := tendsto_const_nhds.div_atTop matchedScale_nat_tendsto
  exact squeeze_zero_norm' hbound hz

theorem sampledGrid_difference_bound (F : ℝ → ℝ) (L : NNReal)
    (hLip : LipschitzWith L F) (N a b : ℕ) (hN : 0 < N) (hab : a ≤ b) :
    |F ((a:ℝ)/(N:ℝ))-F ((b:ℝ)/(N:ℝ))| ≤
      (L:ℝ)*((b-a:ℕ):ℝ)/(N:ℝ) := by
  have hNR : 0 < (N:ℝ) := by exact_mod_cast hN
  have hle : (a:ℝ)/(N:ℝ) ≤ (b:ℝ)/(N:ℝ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast hab) hNR.le
  have hdist : dist ((a:ℝ)/(N:ℝ)) ((b:ℝ)/(N:ℝ)) =
      ((b-a:ℕ):ℝ)/(N:ℝ) := by
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hle), Nat.cast_sub hab]
    ring
  have h := hLip.dist_le_mul ((a:ℝ)/(N:ℝ)) ((b:ℝ)/(N:ℝ))
  rw [hdist, Real.dist_eq] at h
  simpa only [mul_div_assoc] using h

theorem concreteSampledReservoirEnergy_tendsto_zero (F : ℝ → ℝ)
    (L : NNReal) (hLip : LipschitzWith L F) :
    Tendsto (fun N : ℕ =>
      concreteReservoirEnergy N (fun a => F ((a:ℝ)/(N:ℝ)))) atTop (𝓝 0) := by
  apply concreteReservoirEnergy_tendsto_zero
    (fun N a => F ((a:ℝ)/(N:ℝ))) (L:ℝ) L.property
  · intro N hN d hd
    have h := sampledGrid_difference_bound F L hLip N 0 (d+1) hN (by omega)
    simpa only [Nat.sub_zero, Nat.cast_add, Nat.cast_one] using h
  · intro N hN d hd
    have hdlt := Finset.mem_range.mp hd
    have h := sampledGrid_difference_bound F L hLip N (N-(d+1)) N hN (by omega)
    have hdist : N-(N-(d+1)) = d+1 := by omega
    rw [hdist, abs_sub_comm] at h
    simpa only [Nat.cast_add, Nat.cast_one] using h

end
end PC631
