import PC631.ConcretePoissonExistence
import PC631.PhysicalCurrentLimit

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
    simp only [hz,zero_mul,mul_zero]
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
  have hp : 0≤240*Real.sqrt (E/concreteConductanceLowerConstant) :=
    mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
  have hm' := mul_le_mul_of_nonneg_left hquarter hp
  rw [mul_one] at hm'
  exact hm.trans hm'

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
  have hprod : E*L=(L*Real.sqrt (E/L))*(L*Real.sqrt (E/L)) := by
    calc
      E*L = (L*(Real.sqrt (E/L))^2)*L := congrArg (fun t : ℝ => t*L) he
      _ = _ := by ring
  rw [hprod,pow_two]
  exact hmul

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
      _ = |f a| * |h a| := abs_mul _ _
      _ ≤ _ := mul_le_mul (concretePoisson_node_bound n h a) (hbound a)
        (abs_nonneg _) (mul_nonneg (by norm_num) hS)
  have hsum : (∑ a,f a*h a)≤∑ _a : Fin (n+2),240*S*B :=
    Finset.sum_le_sum (fun a _ => ht a)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hsum
  have hc : ((n+2:ℕ):ℝ)≤2*N := by dsimp [N]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hc' := mul_le_mul_of_nonneg_right hc (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤240) hS) hB)
  have hprod : N*E≤N*(480*B*S) := calc
    _ = ∑ a,f a*h a := he
    _ ≤ ((n+2:ℕ):ℝ)*(240*S*B) := hsum
    _ ≤ 2*N*(240*S*B) := hc'
    _ = _ := by ring
  have hE' : E≤480*B*S := by
    by_contra! hbad
    exact (not_lt_of_ge hprod) (mul_lt_mul_of_pos_left hbad hN)
  exact pc631_energy_sqrt_bound E concreteConductanceLowerConstant (480*B)
    hE concreteConductanceLowerConstant_pos (by positivity) hE'


/-- The exact minimization principle for the forced Dirichlet network.
The perturbation vanishes at the two reservoir nodes. -/
theorem concretePoisson_minimizes (n : ℕ) (h v : Fin (n+2) → ℝ)
    (hv0 : v 0=0) (hv1 : v (Fin.last (n+1))=0) :
    physicalPoissonScale n*networkEnergy (physicalGridConductance (n+1))
      (canonicalConcretePoisson n h)-2*(∑ a,h a*canonicalConcretePoisson n h a) ≤
    physicalPoissonScale n*networkEnergy (physicalGridConductance (n+1)) v-
      2*(∑ a,h a*v a) := by
  classical
  let g := physicalGridConductance (n+1)
  let f := canonicalConcretePoisson n h
  let I : Finset (Fin (n+2)) := Finset.univ.filter (fun a => 0 < a.val ∧ a.val < n+1)
  let w := v-f
  have hstat (a : Fin (n+2)) (ha : a∈I) :
      physicalPoissonScale n*networkLaplacian g f a=h a := by
    have hi := (Finset.mem_filter.mp ha).2
    exact (canonicalConcretePoisson_spec n h).2.2 a hi.1 hi.2
  have hboundary (a : Fin (n+2)) (ha : a∉I) : w a=0 := by
    have hnot : ¬(0 < a.val ∧ a.val < n+1) := by
      intro hh
      exact ha (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩)
    have hval := a.isLt
    have he : a.val=0 ∨ a.val=n+1 := by omega
    rcases he with he | he
    · have ha0 : a=0 := Fin.ext he
      rw [ha0]
      change v 0-canonicalConcretePoisson n h 0=0
      rw [hv0,(canonicalConcretePoisson_spec n h).1,sub_self]
    · have ha1 : a=Fin.last (n+1) := Fin.ext he
      rw [ha1]
      change v (Fin.last (n+1))-canonicalConcretePoisson n h (Fin.last (n+1))=0
      rw [hv1,(canonicalConcretePoisson_spec n h).2.1,sub_self]
  have hm := network_poisson_minimizes g f w h I (physicalPoissonScale n)
    (physicalPoissonScale_pos n).le (physicalGridConductance_nonneg (n+1))
    (physicalGridConductance_symm (n+1) (by omega)) hstat hboundary
  have hw : f+w=v := by dsimp [w]; abel
  rw [hw] at hm
  exact hm

/-- The finite sum in the forcing term has exactly the normalization
used in the continuum variational functional. -/
theorem concretePoissonExtension_minimizes (n : ℕ) (h : Fin (n+2) → ℝ)
    (v : ℕ → ℝ) (hv0 : v 0=0) (hv1 : v (n+1)=0) :
    concreteFullGridEnergy (n+1) (concretePoissonExtension n h)-
      (2/((n+1:ℕ):ℝ))*(∑ a : Fin (n+2),h a*concretePoissonExtension n h a.val) ≤
    concreteFullGridEnergy (n+1) v-
      (2/((n+1:ℕ):ℝ))*(∑ a : Fin (n+2),h a*v a.val) := by
  let N : ℝ := ((n+1:ℕ):ℝ)
  have hN : 0<N := by dsimp [N]; positivity
  have hf : (fun a : Fin (n+2) => concretePoissonExtension n h a.val)=
      canonicalConcretePoisson n h := funext (concretePoissonExtension_node n h)
  have hm := concretePoisson_minimizes n h (fun a => v a.val) hv0 hv1
  rw [concreteFullGridEnergy_eq_networkEnergy _ _ (by omega),
      concreteFullGridEnergy_eq_networkEnergy _ _ (by omega),hf]
  simp_rw [concretePoissonExtension_node]
  let A := networkEnergy (physicalGridConductance (n+1)) (canonicalConcretePoisson n h)
  let B := networkEnergy (physicalGridConductance (n+1)) (fun a => v a.val)
  let C := ∑ a,h a*canonicalConcretePoisson n h a
  let D := ∑ a : Fin (n+2),h a*v a.val
  change Real.sqrt N*A-2/N*C≤Real.sqrt N*B-2/N*D
  have hscale : physicalPoissonScale n=N*Real.sqrt N := rfl
  rw [hscale] at hm
  change N*Real.sqrt N*A-2*C≤N*Real.sqrt N*B-2*D at hm
  have he (a b : ℝ) : N*(Real.sqrt N*a-2/N*b)=N*Real.sqrt N*a-2*b := by
    field_simp [hN.ne'] <;> ring
  by_contra! hbad
  have hlt := mul_lt_mul_of_pos_left hbad hN
  rw [he,he] at hlt
  exact (not_lt_of_ge hm) hlt

end
end PC631
