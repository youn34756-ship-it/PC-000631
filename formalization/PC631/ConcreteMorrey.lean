import PC631.DiscreteMorrey

/-!
# Uniform physical-grid Hölder bound

Rescale the discrete Morrey inequality into a bound uniform in the
mesh size. The exact conductance lower bound then gives a quarter-power
modulus for every energy-bounded physical network profile.
-/

namespace PC631
noncomputable section

def quarterRoot (r : ℝ) : ℝ := Real.sqrt (Real.sqrt r)

theorem quarterRoot_nonneg (r : ℝ) : 0 ≤ quarterRoot r :=
  Real.sqrt_nonneg _

theorem quarterRoot_mono : Monotone quarterRoot := fun _ _ h =>
  Real.sqrt_le_sqrt (Real.sqrt_le_sqrt h)

theorem quarterRoot_zero : quarterRoot 0 = 0 := by simp [quarterRoot]

theorem quarterRoot_mul (a b : ℝ) (ha : 0 ≤ a) :
    quarterRoot (a*b) = quarterRoot a*quarterRoot b := by
  unfold quarterRoot
  rw [Real.sqrt_mul ha, Real.sqrt_mul (Real.sqrt_nonneg a)]

theorem quarterRoot_div (a b : ℝ) (ha : 0 ≤ a) :
    quarterRoot (a/b) = quarterRoot a/quarterRoot b := by
  unfold quarterRoot
  rw [Real.sqrt_div ha, Real.sqrt_div (Real.sqrt_nonneg a)]

theorem quarterRoot_two_le : quarterRoot 2 ≤ 2 := by
  unfold quarterRoot
  apply (Real.sqrt_le_left (by norm_num)).2
  apply (Real.sqrt_le_left (by norm_num)).2
  norm_num

theorem fractionalBlockRadius_rescale (N n : ℕ) (f : ℕ → ℝ) (hN : 0 < N) :
    fractionalBlockRadius (unscaledFractionalGridEnergy N f) n =
      Real.sqrt (fractionalGridEnergy N f)*quarterRoot ((n:ℝ)/(N:ℝ)) := by
  have hNR : 0 < (N:ℝ) := by exact_mod_cast hN
  have hQ : 0 < quarterRoot (N:ℝ) := by unfold quarterRoot; positivity
  rw [fractionalGridEnergy_eq_unscaled, Real.sqrt_mul (Real.sqrt_nonneg _),
    quarterRoot_div _ _ (Nat.cast_nonneg n)]
  unfold fractionalBlockRadius quarterRoot at *
  field_simp
  <;> ring

theorem fractionalGrid_pointwise_morrey_scaled (N : ℕ) (f : ℕ → ℝ)
    (a b : ℕ) (hN : 0 < N) (hab : a ≤ b) (hb : b ≤ N) :
    |f a-f b| ≤ 240*Real.sqrt (fractionalGridEnergy N f) *
      quarterRoot (((b-a:ℕ):ℝ)/(N:ℝ)) := by
  by_cases he : a=b
  · subst b
    simp [quarterRoot,sub_self]
  · have hlt : a < b := lt_of_le_of_ne hab he
    have h := fractionalGrid_pointwise_morrey N f a b hab hb
    rw [fractionalBlockRadius_rescale N _ f hN] at h
    have hd : (1:ℝ) ≤ ((b-a:ℕ):ℝ) := by
      exact_mod_cast (show 1 ≤ b-a by omega)
    have hNR : 0 < (N:ℝ) := by exact_mod_cast hN
    have harg : ((b-a+1:ℕ):ℝ)/(N:ℝ) ≤ 2*(((b-a:ℕ):ℝ)/(N:ℝ)) := by
      rw [Nat.cast_add, Nat.cast_one, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by linarith) hNR.le
    have hroot := quarterRoot_mono harg
    rw [quarterRoot_mul _ _ (by norm_num)] at hroot
    have hroot' := hroot.trans
      (mul_le_mul_of_nonneg_right quarterRoot_two_le (quarterRoot_nonneg _))
    calc
      _ ≤ 120*(Real.sqrt (fractionalGridEnergy N f)*
          quarterRoot (((b-a+1:ℕ):ℝ)/(N:ℝ))) := h
      _ ≤ 120*(Real.sqrt (fractionalGridEnergy N f)*
          (2*quarterRoot (((b-a:ℕ):ℝ)/(N:ℝ)))) := by
        gcongr
      _ = _ := by ring

/-- A uniform modulus of continuity on the actual physical nodes.
C is a bound on the rescaled network energy, not on any individual
microscopic conductance. -/
theorem concreteGrid_morrey_bound (N : ℕ) (f : ℕ → ℝ) (C : ℝ)
    (hN : 0 < N) (hC : 0 ≤ C)
    (hE : concreteFullGridEnergy N f ≤ C)
    (a b : ℕ) (ha : a ≤ N) (hb : b ≤ N) :
    |f a-f b| ≤
      (240*Real.sqrt (C/concreteConductanceLowerConstant))*
        quarterRoot (|(a:ℝ)/(N:ℝ)-(b:ℝ)/(N:ℝ)|) := by
  have hNR : 0 < (N:ℝ) := by exact_mod_cast hN
  have hfrac := (fractionalGridEnergy_le_concrete N f hN).trans
    (div_le_div_of_nonneg_right hE concreteConductanceLowerConstant_pos.le)
  have hroot := Real.sqrt_le_sqrt hfrac
  have hord (i j : ℕ) (hij : i ≤ j) (hj : j ≤ N) :
      |f i-f j| ≤ (240*Real.sqrt (C/concreteConductanceLowerConstant))*
        quarterRoot (|(i:ℝ)/(N:ℝ)-(j:ℝ)/(N:ℝ)|) := by
    have h := fractionalGrid_pointwise_morrey_scaled N f i j hN hij hj
    have hle : (i:ℝ)/(N:ℝ) ≤ (j:ℝ)/(N:ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hij) hNR.le
    have he : |(i:ℝ)/(N:ℝ)-(j:ℝ)/(N:ℝ)| = ((j-i:ℕ):ℝ)/(N:ℝ) := by
      rw [abs_of_nonpos (sub_nonpos.mpr hle), Nat.cast_sub hij]
      ring
    rw [he]
    exact h.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hroot (by norm_num)) (quarterRoot_nonneg _))
  rcases le_total a b with hab | hba
  · exact hord a b hab hb
  · simpa only [abs_sub_comm (f b) (f a),
      abs_sub_comm ((b:ℝ)/(N:ℝ)) ((a:ℝ)/(N:ℝ))] using hord b a hba ha

end
end PC631
