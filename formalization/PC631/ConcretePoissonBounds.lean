import PC631.ConcretePoissonExistence

/-!
# Uniform estimates and variational principle for actual Poisson tests

The finite solutions are the ones already constructed from the physical
conductances. The discrete Morrey bound yields a uniform scaled energy
bound for arbitrary uniformly bounded forcing, and hence a uniform
bound on the grid values. No continuum covariance statement is made.
-/

open scoped BigOperators

namespace PC631
noncomputable section

def concretePoissonExtension (n : ℕ) (h : Fin (n+2) → ℝ) (a : ℕ) : ℝ :=
  if ha : a<n+2 then canonicalConcretePoisson n h ⟨a,ha⟩ else 0

theorem concretePoissonExtension_node (n : ℕ) (h : Fin (n+2) → ℝ) (a : Fin (n+2)) :
    concretePoissonExtension n h a.val=canonicalConcretePoisson n h a := by
  unfold concretePoissonExtension
  rw [dif_pos a.isLt]

theorem concretePoissonExtension_zero (n : ℕ) (h : Fin (n+2) → ℝ) :
    concretePoissonExtension n h 0=0 := by
  have he := concretePoissonExtension_node n h (0:Fin (n+2))
  exact he.trans (canonicalConcretePoisson_spec n h).1

theorem concretePoissonExtension_right (n : ℕ) (h : Fin (n+2) → ℝ) :
    concretePoissonExtension n h (n+1)=0 := by
  have he := concretePoissonExtension_node n h (Fin.last (n+1))
  exact he.trans (canonicalConcretePoisson_spec n h).2.1

theorem concretePoissonEnergy_pairing (n : ℕ) (h : Fin (n+2) → ℝ) :
    ((n+1:ℕ):ℝ)*concreteFullGridEnergy (n+1) (concretePoissonExtension n h)=
      ∑ a : Fin (n+2),canonicalConcretePoisson n h a*h a := by
  let f := canonicalConcretePoisson n h
  let g := physicalGridConductance (n+1)
  have he : (fun a : Fin (n+2) => concretePoissonExtension n h a.val)=f :=
    funext (concretePoissonExtension_node n h)
  rw [concreteFullGridEnergy_eq_networkEnergy _ _ (by omega),he,
    ← mul_assoc,← physicalPoissonScale,network_energy_pairing g f
      (physicalGridConductance_symm (n+1) (by omega)),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  change physicalPoissonScale n*(f a*networkLaplacian g f a)=f a*h a
  by_cases ha0 : a.val=0
  · have ha : a=0 := Fin.ext ha0
    have hz : f a=0 := by rw [ha]; exact (canonicalConcretePoisson_spec n h).1
    simp only [hz,zero_mul,mul_zero]
  by_cases ha1 : a.val=n+1
  · have ha : a=Fin.last (n+1) := Fin.ext ha1
    have hz : f a=0 := by rw [ha]; exact (canonicalConcretePoisson_spec n h).2.1
    rw [hz,mul_zero,mul_zero,mul_zero]
  have hh := (canonicalConcretePoisson_spec n h).2.2 a
    (by omega) (by have := a.isLt; omega)
  calc
    _ = f a*(physicalPoissonScale n*networkLaplacian g f a) := by ring
    _ = _ := by rw [hh]

theorem concretePoisson_node_bound (n : ℕ) (h : Fin (n+2) → ℝ) (a : Fin (n+2)) :
    |canonicalConcretePoisson n h a|≤
      240*Real.sqrt (concreteFullGridEnergy (n+1) (concretePoissonExtension n h)/
        concreteConductanceLowerConstant) := by
  let E := concreteFullGridEnergy (n+1) (concretePoissonExtension n h)
  have hE : 0≤E := concreteFullGridEnergy_nonneg _ _
  have ha : a.val ≤ n+1 := by have := a.isLt; omega
  have hm := concreteGrid_morrey_bound (n+1) (concretePoissonExtension n h) E
    (by omega) hE le_rfl a.val 0 ha (by omega)
  rw [concretePoissonExtension_node,concretePoissonExtension_zero,sub_zero,
    Nat.cast_zero,zero_div,sub_zero] at hm
  have hratio : |(a.val:ℝ)/((n+1:ℕ):ℝ)|≤1 := by
    rw [abs_of_nonneg (by positivity)]
    apply (div_le_iff₀ (by positivity : (0:ℝ)<((n+1:ℕ):ℝ))).2
    simpa only [one_mul] using (show (a.val:ℝ)≤((n+1:ℕ):ℝ) by exact_mod_cast ha)
  have hquarter : quarterRoot (|(a.val:ℝ)/((n+1:ℕ):ℝ)|)≤1 :=
    (quarterRoot_mono hratio).trans_eq quarterRoot_one
  exact hm.trans (by simpa only [mul_one] using
    mul_le_mul_of_nonneg_left hquarter
      (mul_nonneg (by norm_num : (0:ℝ)≤240) (Real.sqrt_nonneg _)))

theorem pc631_energy_sqrt_bound (E L B : ℝ) (hE : 0≤E) (hL : 0<L)
    (hB : 0≤B) (h : E≤B*Real.sqrt (E/L)) : E≤B^2/L := by
  have hs : 0≤Real.sqrt (E/L) := Real.sqrt_nonneg _
  have hsq : (Real.sqrt (E/L))^2=E/L := Real.sq_sqrt (div_nonneg hE hL.le)
  have he : E=L*(Real.sqrt (E/L))^2 := by rw [hsq]; field_simp
  by_cases hz : Real.sqrt (E/L)=0
  · rw [hz] at he
    have he0 : E=0 := by simpa using he
    rw [he0]
    positivity
  have hp : 0<Real.sqrt (E/L) := lt_of_le_of_ne hs (Ne.symm hz)
  have hlin : L*Real.sqrt (E/L)≤B := by
    by_contra! hbad
    have hmul := mul_lt_mul_of_pos_right hbad hp
    nlinarith only [hmul,h,he]
  apply (le_div_iff₀ hL).2
  have hn : 0≤L*Real.sqrt (E/L) := mul_nonneg hL.le hs
  have hmul := mul_le_mul hlin hlin hn hB
  nlinarith only [hmul,he]

theorem concretePoisson_uniform_energy (n : ℕ) (h : Fin (n+2) → ℝ)
    (B : ℝ) (hB : 0≤B) (hbound : ∀ a,|h a|≤B) :
    concreteFullGridEnergy (n+1) (concretePoissonExtension n h)≤
      (480*B)^2/concreteConductanceLowerConstant := by
  let E := concreteFullGridEnergy (n+1) (concretePoissonExtension n h)
  let S := Real.sqrt (E/concreteConductanceLowerConstant)
  let N : ℝ := ((n+1:ℕ):ℝ)
  let f := canonicalConcretePoisson n h
  have hN : 0<N := by dsimp [N]; positivity
  have hE : 0≤E := concreteFullGridEnergy_nonneg _ _
  have hS : 0≤S := Real.sqrt_nonneg _
  have he : N*E=∑ a,f a*h a := concretePoissonEnergy_pairing n h
  have ht (a : Fin (n+2)) : f a*h a≤240*S*B := by
    calc
      _ ≤ |f a*h a| := le_abs_self _
      _ = |f a|*|h a| := abs_mul _ _
      _ ≤ _ := mul_le_mul (concretePoisson_node_bound n h a) (hbound a)
        (abs_nonneg _) (mul_nonneg (by norm_num) hS)
  have hsum : (∑ a,f a*h a)≤∑ _a : Fin (n+2),240*S*B :=
    Finset.sum_le_sum (fun a _ => ht a)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hsum
  have hc : ((n+2:ℕ):ℝ)≤2*N := by dsimp [N]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hc' := mul_le_mul_of_nonneg_right hc (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤240) hS) hB)
  have hE' : E≤480*B*S := by
    by_contra! hbad
    have hm := mul_lt_mul_of_pos_left hbad hN
    nlinarith only [he,hsum,hc',hm]
  exact pc631_energy_sqrt_bound E concreteConductanceLowerConstant (480*B)
    hE concreteConductanceLowerConstant_pos (by positivity) hE'

end
end PC631
