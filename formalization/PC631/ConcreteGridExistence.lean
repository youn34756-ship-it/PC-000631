import PC631.ConcreteGridMinimizer

/-!
# Actual existence of the physical finite-grid minimizers

Minimization is on a finite compact box with the exact two
endpoint values. Clipping to [0,1] reduces every edge energy,
so a compact-box minimizer is an unconstrained endpoint minimizer.
This is an existence theorem for the actual network, not an
assumption about stationary measures.
-/

open MeasureTheory Filter Set
open scoped Topology BigOperators

namespace PC631
noncomputable section

def clampUnit (x : ℝ) : ℝ := max 0 (min 1 x)

theorem clampUnit_mem (x : ℝ) : clampUnit x ∈ Icc (0:ℝ) 1 := by
  unfold clampUnit
  exact ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩

theorem clampUnit_zero : clampUnit 0=0 := by norm_num [clampUnit]

theorem clampUnit_one : clampUnit 1=1 := by norm_num [clampUnit]

theorem clampUnit_mono : Monotone clampUnit := by
  intro x y h
  unfold clampUnit
  exact max_le_max_left 0 (min_le_min_left 1 h)

theorem clampUnit_sub_le (x y : ℝ) (hxy : x≤y) :
    clampUnit y-clampUnit x≤y-x := by
  unfold clampUnit
  simp only [min_def,max_def]
  split_ifs <;> linarith

theorem clampUnit_abs_sub_le (x y : ℝ) :
    |clampUnit x-clampUnit y|≤|x-y| := by
  rcases le_total x y with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr (clampUnit_mono h)),abs_of_nonpos (sub_nonpos.mpr h)]
    linarith [clampUnit_sub_le x y h]
  · rw [abs_of_nonneg (sub_nonneg.mpr (clampUnit_mono h)),abs_of_nonneg (sub_nonneg.mpr h)]
    exact clampUnit_sub_le y x h

theorem clampUnit_square_sub_le (x y : ℝ) :
    (clampUnit x-clampUnit y)^2≤(x-y)^2 := by
  have h := clampUnit_abs_sub_le x y
  have h' : |clampUnit x-clampUnit y|^2≤|x-y|^2 := by gcongr
  simpa only [sq_abs] using h'

theorem networkEnergy_clamp_le {ι : Type*} [Fintype ι]
    (g : ι → ι → ℝ) (hg : ∀ i j,0≤g i j) (f : ι → ℝ) :
    networkEnergy g (fun i => clampUnit (f i))≤networkEnergy g f := by
  unfold networkEnergy
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  exact mul_le_mul_of_nonneg_left (clampUnit_square_sub_le (f i) (f j)) (hg i j)

theorem networkEnergy_continuous {ι : Type*} [Fintype ι] (g : ι → ι → ℝ) :
    Continuous (networkEnergy g) := by
  unfold networkEnergy
  apply continuous_const.mul
  apply continuous_finset_sum
  intro i _
  apply continuous_finset_sum
  intro j _
  exact continuous_const.mul (((continuous_apply i).sub (continuous_apply j)).pow 2)

theorem network_endpoint_minimizer_exists {ι : Type*} [Fintype ι]
    (g : ι → ι → ℝ) (hg : ∀ i j,0≤g i j) (a b : ι) (hab : a≠b) :
    ∃ f : ι → ℝ, f a=1 ∧ f b=0 ∧ (∀ i, f i∈Icc (0:ℝ) 1) ∧
      ∀ v : ι → ℝ, v a=1 → v b=0 → networkEnergy g f≤networkEnergy g v := by
  classical
  let B : Set (ι → ℝ) := {f | ∀ i, f i∈Icc (0:ℝ) 1}
  let S : Set (ι → ℝ) := {f | f a=1 ∧ f b=0}
  have hB : IsCompact B := isCompact_pi_infinite (fun _ => isCompact_Icc)
  have hS : IsClosed S :=
    (isClosed_eq (continuous_apply a) continuous_const).inter
      (isClosed_eq (continuous_apply b) continuous_const)
  let K := B∩S
  have hK : IsCompact K := hB.inter_right hS
  let v : ι → ℝ := fun i => if i=a then 1 else 0
  have hv : v∈K := by
    refine ⟨?_,?_⟩
    · intro i
      change v i∈Icc (0:ℝ) 1
      unfold v
      split <;> norm_num
    · change v a=1 ∧ v b=0
      simp [v,Ne.symm hab]
  obtain ⟨f,hf,hmin⟩ := hK.exists_isMinOn ⟨v,hv⟩ (networkEnergy_continuous g).continuousOn
  have hends : f a=1 ∧ f b=0 := hf.2
  refine ⟨f,hends.1,hends.2,hf.1,?_⟩
  intro w hw0 hw1
  let u : ι → ℝ := fun i => clampUnit (w i)
  have hu : u∈K := by
    refine ⟨fun i => clampUnit_mem (w i),?_⟩
    change clampUnit (w a)=1 ∧ clampUnit (w b)=0
    rw [hw0,hw1,clampUnit_one,clampUnit_zero]
    <;> trivial
  exact (hmin hu).trans (networkEnergy_clamp_le g hg w)

theorem concreteGrid_minimizer_exists (N : ℕ) (hN : 0<N) :
    ∃ f : ℕ → ℝ, f 0=1 ∧ f N=0 ∧ (∀ a, f a∈Icc (0:ℝ) 1) ∧
      ∀ g : ℕ → ℝ,g 0=1 → g N=0 →
        concreteFullGridEnergy N f≤concreteFullGridEnergy N g := by
  classical
  have hends : (0:Fin (N+1))≠Fin.last N := by
    intro h
    have he := congrArg Fin.val h
    have hzero : 0=N := by simpa only [Fin.val_zero,Fin.val_last] using he
    exact hN.ne' hzero.symm
  obtain ⟨u,hu0,huN,huB,hmin⟩ := network_endpoint_minimizer_exists
    (physicalGridConductance N) (physicalGridConductance_nonneg N)
    (0:Fin (N+1)) (Fin.last N) hends
  let f : ℕ → ℝ := fun a => if ha : a<N+1 then u ⟨a,ha⟩ else 0
  have hnode (a : Fin (N+1)) : f a.val=u a := by
    unfold f
    rw [dif_pos a.isLt]
  have h0 : f 0=1 := by
    have h := hnode (0:Fin (N+1))
    simpa only [Fin.val_zero,hu0] using h
  have hN' : f N=0 := by
    have h := hnode (Fin.last N)
    simpa only [Fin.val_last,huN] using h
  refine ⟨f,h0,hN',?_,?_⟩
  · intro a
    unfold f
    split
    · exact huB _
    · norm_num
  · intro g hg0 hgN
    rw [concreteFullGridEnergy_eq_networkEnergy N f hN,
      concreteFullGridEnergy_eq_networkEnergy N g hN]
    apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
    have hf : (fun a : Fin (N+1) => f a.val)=u := funext hnode
    rw [hf]
    apply hmin
    · simpa only [Fin.val_zero] using hg0
    · simpa only [Fin.val_last] using hgN

def canonicalPhysicalGridTemperature (n : ℕ) : ℕ → ℝ :=
  Classical.choose (concreteGrid_minimizer_exists (n+1) (by omega))

theorem canonicalPhysicalGridTemperature_spec (n : ℕ) :
    canonicalPhysicalGridTemperature n 0=1 ∧
      canonicalPhysicalGridTemperature n (n+1)=0 ∧
      (∀ a,canonicalPhysicalGridTemperature n a∈Icc (0:ℝ) 1) ∧
      ∀ g : ℕ → ℝ,g 0=1 → g (n+1)=0 →
        concreteFullGridEnergy (n+1) (canonicalPhysicalGridTemperature n)≤concreteFullGridEnergy (n+1) g :=
  Classical.choose_spec (concreteGrid_minimizer_exists (n+1) (by omega))


/-- Exact homogeneity of the finite Dirichlet energy. -/
theorem network_energy_smul {ι : Type*} [Fintype ι]
    (g : ι → ι → ℝ) (v : ι → ℝ) (t : ℝ) :
    networkEnergy g (t • v)=t^2*networkEnergy g v := by
  unfold networkEnergy
  have he : (∑ a,∑ b,g a b*((t • v) a-(t • v) b)^2) =
      t^2*(∑ a,∑ b,g a b*(v a-v b)^2) := by
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    simp only [Pi.smul_apply,smul_eq_mul]
    ring
  rw [he]
  ring

/-- A quadratic whose value at zero is minimal has no linear term. -/
theorem pc631_quadratic_variation_zero (a b : ℝ) (hb : 0≤b)
    (h : ∀ t : ℝ,0≤2*t*a+t^2*b) : a=0 := by
  by_contra ha
  have hb1 : 0<b+1 := by linarith
  have hneg : 0<a^2*(b+2) := mul_pos (sq_pos_of_ne_zero ha) (by linarith)
  have he : 2*(-a/(b+1))*a+(-a/(b+1))^2*b =
      -(a^2*(b+2))/(b+1)^2 := by
    field_simp [hb1.ne'] <;> ring
  have ht := h (-a/(b+1))
  rw [he] at ht
  exact (not_lt_of_ge ht) (div_neg_of_neg_of_pos (neg_neg_of_pos hneg) (sq_pos_of_pos hb1))

/-- Endpoint-constrained energy minimization implies the interior
Euler-Lagrange equation without assuming differentiability of a solver. -/
theorem network_endpoint_minimizer_harmonic {ι : Type*} [Fintype ι]
    (g : ι → ι → ℝ) (f : ι → ℝ) (a b : ι)
    (hg : ∀ i j,0≤g i j) (hsym : ∀ i j,g i j=g j i)
    (hmin : ∀ w : ι → ℝ,w a=f a → w b=f b → networkEnergy g f≤networkEnergy g w)
    (i : ι) (hia : i≠a) (hib : i≠b) : networkLaplacian g f i=0 := by
  classical
  let v : ι → ℝ := fun j => if j=i then 1 else 0
  have hcross (t : ℝ) : (∑ j,(t • v) j*networkLaplacian g f j)=
      t*networkLaplacian g f i := by
    rw [Finset.sum_eq_single i]
    · simp [v,Pi.smul_apply,smul_eq_mul]
    · intro j _ hj
      simp [v,hj,Pi.smul_apply,smul_eq_mul]
    · simp
  apply pc631_quadratic_variation_zero (networkLaplacian g f i) (networkEnergy g v)
    (network_energy_nonneg g v hg)
  intro t
  have ha : (f+t • v) a=f a := by simp [v,Ne.symm hia,Pi.smul_apply,smul_eq_mul]
  have hb : (f+t • v) b=f b := by simp [v,Ne.symm hib,Pi.smul_apply,smul_eq_mul]
  have h := hmin (f+t • v) ha hb
  rw [network_energy_expand g f (t • v) hsym,hcross,network_energy_smul] at h
  linarith only [h]

/-- A genuine physical-grid minimizer solves the physical harmonic
equation on every internal channel. -/
theorem concreteGrid_minimizer_harmonic (N : ℕ) (f : ℕ → ℝ)
    (hN : 0<N) (h0 : f 0=1) (h1 : f N=0)
    (hmin : ∀ g : ℕ → ℝ,g 0=1 → g N=0 →
      concreteFullGridEnergy N f≤concreteFullGridEnergy N g)
    (i : Fin (N+1)) (hi : 0 < i.val) (hj : i.val < N) :
    networkLaplacian (physicalGridConductance N) (fun j : Fin (N+1) => f j.val) i=0 := by
  let F : Fin (N+1) → ℝ := fun j => f j.val
  have hmin' (w : Fin (N+1) → ℝ) (hw0 : w 0=F 0)
      (hw1 : w (Fin.last N)=F (Fin.last N)) :
      networkEnergy (physicalGridConductance N) F≤networkEnergy (physicalGridConductance N) w := by
    let W : ℕ → ℝ := fun a => if ha : a<N+1 then w ⟨a,ha⟩ else 0
    have hnode (j : Fin (N+1)) : W j.val=w j := by
      unfold W
      rw [dif_pos j.isLt]
    have he0 : W 0=1 := by
      simpa only [Fin.val_zero,F,h0,hw0] using hnode (0:Fin (N+1))
    have he1 : W N=0 := by
      simpa only [Fin.val_last,F,h1,hw1] using hnode (Fin.last N)
    have hh := hmin W he0 he1
    rw [concreteFullGridEnergy_eq_networkEnergy N f hN,
      concreteFullGridEnergy_eq_networkEnergy N W hN,show (fun j : Fin (N+1) => W j.val)=w from funext hnode] at hh
    have hp : 0<Real.sqrt (N:ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hN)
    by_contra! hbad
    exact (not_lt_of_ge hh) (mul_lt_mul_of_pos_left hbad hp)
  have hi0 : i≠(0:Fin (N+1)) := by
    intro h
    rw [h,Fin.val_zero] at hi
    omega
  have hi1 : i≠Fin.last N := by
    intro h
    rw [h,Fin.val_last] at hj
    omega
  exact network_endpoint_minimizer_harmonic (physicalGridConductance N) F
    0 (Fin.last N) (physicalGridConductance_nonneg N)
    (physicalGridConductance_symm N hN) hmin' i hi0 hi1

theorem canonicalPhysicalGridTemperature_harmonic (n : ℕ) (i : Fin (n+2))
    (hi : 0 < i.val) (hj : i.val < n+1) :
    networkLaplacian (physicalGridConductance (n+1))
      (fun j : Fin (n+2) => canonicalPhysicalGridTemperature n j.val) i=0 := by
  obtain ⟨h0,h1,hbox,hmin⟩ := canonicalPhysicalGridTemperature_spec n
  exact concreteGrid_minimizer_harmonic (n+1) (canonicalPhysicalGridTemperature n)
    (by omega) h0 h1 hmin i hi hj


theorem networkLaplacian_sub {ι : Type*} [Fintype ι]
    (g : ι → ι → ℝ) (f v : ι → ℝ) (a : ι) :
    networkLaplacian g (f-v) a=networkLaplacian g f a-networkLaplacian g v a := by
  unfold networkLaplacian
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro b _
  simp only [Pi.sub_apply]
  ring

/-- Connectedness to the left boundary suffices for uniqueness of
a finite harmonic Dirichlet profile. -/
theorem network_dirichlet_harmonic_unique {ι : Type*} [Fintype ι]
    (g : ι → ι → ℝ) (f v : ι → ℝ) (a b : ι)
    (hg : ∀ i j,0≤g i j) (hsym : ∀ i j,g i j=g j i)
    (hconn : ∀ i,i≠a → 0<g a i)
    (h0 : f a=v a) (h1 : f b=v b)
    (hf : ∀ i,i≠a → i≠b → networkLaplacian g f i=0)
    (hv : ∀ i,i≠a → i≠b → networkLaplacian g v i=0) : f=v := by
  classical
  let w := f-v
  have hwa : w a=0 := sub_eq_zero.mpr h0
  have hwb : w b=0 := sub_eq_zero.mpr h1
  have hpair (i : ι) : w i*networkLaplacian g w i=0 := by
    by_cases ha : i=a
    · rw [ha,hwa,zero_mul]
    by_cases hb : i=b
    · rw [hb,hwb,zero_mul]
    unfold w
    rw [networkLaplacian_sub,hf i ha hb,hv i ha hb,sub_self,mul_zero]
  have he : networkEnergy g w=0 := by
    rw [network_energy_pairing g w hsym]
    simp_rw [hpair]
    simp
  let T : ι → ι → ℝ := fun i j => g i j*(w i-w j)^2
  have hT (i j : ι) : 0≤T i j := mul_nonneg (hg i j) (sq_nonneg _)
  have hsum : (∑ i,∑ j,T i j)=0 := by
    change (1/2:ℝ)*(∑ i,∑ j,T i j)=0 at he
    linarith only [he]
  funext i
  by_cases hi : i=a
  · simpa only [hi] using h0
  have hle1 : T a i≤∑ j,T a j :=
    Finset.single_le_sum (fun j _ => hT a j) (Finset.mem_univ i)
  have hle2 : (∑ j,T a j)≤∑ k,∑ j,T k j :=
    Finset.single_le_sum (fun k _ => Finset.sum_nonneg (fun j _ => hT k j)) (Finset.mem_univ a)
  have hzero : T a i=0 := le_antisymm ((hle1.trans hle2).trans_eq hsum) (hT a i)
  change g a i*(w a-w i)^2=0 at hzero
  rw [hwa,zero_sub,neg_sq] at hzero
  have hw : w i=0 := by
    have hs := (mul_eq_zero.mp hzero).resolve_left (hconn i hi).ne'
    have hmul : w i*w i=0 := by simpa only [pow_two] using hs
    exact (mul_eq_zero.mp hmul).elim (fun h => h) (fun h => h)
  exact sub_eq_zero.mp hw

theorem physicalGridConductance_left_pos (N : ℕ) (hN : 0<N)
    (i : Fin (N+1)) (hi : i≠0) :
    0<physicalGridConductance N 0 i := by
  have hi' : 0 < i.val := by
    by_contra! h
    apply hi
    apply Fin.ext
    change i.val=0
    omega
  have hb : i.val ≤ N := by have := i.isLt; omega
  have hr : 0<((i.val-0:ℕ):ℝ) := by exact_mod_cast (Nat.sub_pos_of_lt hi')
  have hpos : 0<concreteConductanceLowerConstant/(((i.val-0:ℕ):ℝ)^(5/2:ℝ)) :=
    div_pos concreteConductanceLowerConstant_pos (Real.rpow_pos_of_pos hr _)
  exact hpos.trans_le (concretePhysicalConductance_lower_rpow N 0 i.val hN hi' hb)

theorem canonicalPhysicalGridTemperature_unique (n : ℕ) (f : Fin (n+2) → ℝ)
    (h0 : f 0=1) (h1 : f (Fin.last (n+1))=0)
    (hf : ∀ i : Fin (n+2),0 < i.val → i.val < n+1 →
      networkLaplacian (physicalGridConductance (n+1)) f i=0) :
    f=(fun i : Fin (n+2) => canonicalPhysicalGridTemperature n i.val) := by
  let v : Fin (n+2) → ℝ := fun i => canonicalPhysicalGridTemperature n i.val
  apply network_dirichlet_harmonic_unique (physicalGridConductance (n+1)) f v
    0 (Fin.last (n+1)) (physicalGridConductance_nonneg (n+1))
    (physicalGridConductance_symm (n+1) (by omega))
    (physicalGridConductance_left_pos (n+1) (by omega))
  · exact h0.trans (canonicalPhysicalGridTemperature_spec n).1.symm
  · exact h1.trans (canonicalPhysicalGridTemperature_spec n).2.1.symm
  · intro i hi hj
    have ha : 0 < i.val := by
      by_contra! h
      exact hi (Fin.ext (by change i.val=0; omega))
    have hb : i.val < n+1 := by
      by_contra! h
      have := i.isLt
      exact hj (Fin.ext (by rw [Fin.val_last]; omega))
    exact hf i ha hb
  · intro i hi hj
    have ha : 0 < i.val := by
      by_contra! h
      exact hi (Fin.ext (by change i.val=0; omega))
    have hb : i.val < n+1 := by
      by_contra! h
      have := i.isLt
      exact hj (Fin.ext (by rw [Fin.val_last]; omega))
    exact canonicalPhysicalGridTemperature_harmonic n i ha hb

end
end PC631
