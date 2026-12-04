import PC631.ConcreteEnergyBounds
import PC631.ConcreteConductanceLower

/-! Discrete fractional coercivity for the exact physical network.
The conductance lower bound provides the second inequality in (11)
without assuming a continuum embedding or interpolation theorem. -/

open scoped BigOperators

namespace PC631
noncomputable section

def fractionalGridEnergy (N : ℕ) (f : ℕ → ℝ) : ℝ :=
  shortBondEnergy N N
    (fun a b => 1/(((b-a:ℕ):ℝ)^(5/2:ℝ))) f

def concreteFullGridEnergy (N : ℕ) (f : ℕ → ℝ) : ℝ :=
  shortBondEnergy N N
    (fun a b => concretePhysicalConductance (N-1) a b) f

theorem fractionalGridEnergy_nonneg (N : ℕ) (f : ℕ → ℝ) :
    0 ≤ fractionalGridEnergy N f := by
  unfold fractionalGridEnergy shortBondEnergy
  exact mul_nonneg (Real.sqrt_nonneg _)
    (Finset.sum_nonneg fun d _ => Finset.sum_nonneg fun a _ =>
      mul_nonneg (by positivity) (sq_nonneg _))

theorem concretePhysicalConductance_lower_rpow (N a b : ℕ)
    (hN : 0 < N) (hab : a < b) (hb : b ≤ N) :
    concreteConductanceLowerConstant/(((b-a:ℕ):ℝ)^(5/2:ℝ)) ≤
      concretePhysicalConductance (N-1) a b := by
  have hd : 0 < ((b-a:ℕ):ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hab
  rw [fractional_distance_power _ hd]
  exact concretePhysicalConductance_lower (N-1) a b hab (by omega)

theorem concreteFullGridEnergy_coercive (N : ℕ) (f : ℕ → ℝ)
    (hN : 0 < N) :
    concreteConductanceLowerConstant * fractionalGridEnergy N f ≤
      concreteFullGridEnergy N f := by
  unfold fractionalGridEnergy concreteFullGridEnergy shortBondEnergy
  rw [mul_left_comm concreteConductanceLowerConstant, Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  apply Finset.sum_le_sum
  intro d hd
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a ha
  have hlt : a < N-d := Finset.mem_range.mp ha
  have htop : a+d+1 ≤ N := by omega
  have hg := concretePhysicalConductance_lower_rpow N a (a+d+1) hN
    (by omega) htop
  calc
    _ = (concreteConductanceLowerConstant/
          (((a+d+1-a:ℕ):ℝ)^(5/2:ℝ)))*
          (f a-f (a+d+1))^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hg (sq_nonneg _)

theorem fractionalGridEnergy_le_concrete (N : ℕ) (f : ℕ → ℝ)
    (hN : 0 < N) :
    fractionalGridEnergy N f ≤
      concreteFullGridEnergy N f / concreteConductanceLowerConstant := by
  apply (le_div_iff₀ concreteConductanceLowerConstant_pos).2
  rw [mul_comm]
  exact concreteFullGridEnergy_coercive N f hN

theorem concreteSampledFullGridEnergy_uniform (N : ℕ)
    (F : ℝ → ℝ) (L : NNReal) (hN : 0 < N) (hLip : LipschitzWith L F) :
    concreteFullGridEnergy N (fun a => F ((a:ℝ)/(N:ℝ))) ≤
      2*physicalConductanceUpperConstant*(L:ℝ)^2 := by
  have h := concreteSampledShortBondEnergy_small_fraction N N F L 1 hN
    (by norm_num) (by simp) hLip
  simpa [concreteFullGridEnergy] using h

end
end PC631
