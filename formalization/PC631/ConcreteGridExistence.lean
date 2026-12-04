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

end
end PC631
