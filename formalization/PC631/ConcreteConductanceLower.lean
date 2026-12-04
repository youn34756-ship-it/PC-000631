import PC631.ConcreteConductanceFrequency
import PC631.MatchedLowerIntegral

/-! Apply the exact frequency identity to the uniform scalar lower
bound. This establishes the two-sided conductance inequality for the
actual fixed-end matched-friction network, including the reservoirs. -/

namespace PC631
noncomputable section

def concreteConductanceLowerConstant : ℝ :=
  (4/Real.pi)*matchedLowerConstant

theorem concreteConductanceLowerConstant_pos : 0 < concreteConductanceLowerConstant := by
  unfold concreteConductanceLowerConstant
  positivity [matchedLowerConstant_pos]

theorem concretePhysicalConductance_lower (n a b : ℕ)
    (hab : a < b) (hb : b ≤ n+1) :
    concreteConductanceLowerConstant/(((b-a:ℕ):ℝ)^2*Real.sqrt ((b-a:ℕ):ℝ)) ≤
      concretePhysicalConductance n a b := by
  rw [concretePhysicalConductance_frequency_of_lt n a b hab hb]
  have h := matchedFrequencyIntegral_lower (n+2) (b-a) (2*a+1) (2*(n+2-b)-1)
    (by omega) (by omega)
  have h' := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 4/Real.pi)
  unfold concreteConductanceLowerConstant
  rw [mul_div_assoc]
  exact h'

theorem concretePhysicalConductance_pos (n a b : ℕ)
    (ha : a ≤ n+1) (hb : b ≤ n+1) (hne : a ≠ b) :
    0 < concretePhysicalConductance n a b := by
  rcases lt_or_gt_of_ne hne with hab | hab
  · have h : 0 < ((b-a:ℕ):ℝ) := by exact_mod_cast (Nat.sub_pos_of_lt hab)
    exact (by positivity [concreteConductanceLowerConstant_pos] :
      0 < concreteConductanceLowerConstant/(((b-a:ℕ):ℝ)^2*Real.sqrt ((b-a:ℕ):ℝ))).trans_le
      (concretePhysicalConductance_lower n a b hab hb)
  · rw [concretePhysicalConductance_symm n a b ha hb]
    have h : 0 < ((a-b:ℕ):ℝ) := by exact_mod_cast (Nat.sub_pos_of_lt hab)
    exact (by positivity [concreteConductanceLowerConstant_pos] :
      0 < concreteConductanceLowerConstant/(((a-b:ℕ):ℝ)^2*Real.sqrt ((a-b:ℕ):ℝ))).trans_le
      (concretePhysicalConductance_lower n b a hab ha)

end
end PC631
