import PC631.ConcreteGridRecovery
import PC631.NetworkVariation

/-!
# Physical harmonic profiles and variational cluster points

The finite network variational identity is instantiated with the
actual conductances and the exact mesh energy. Uniform compactness
then applies, and every cluster point beats every fixed Lipschitz
competitor of the same endpoint values. The full form-domain density
and spectral identification are separate obligations.
-/

open MeasureTheory Set Filter
open scoped Topology BigOperators ENNReal

namespace PC631
noncomputable section

theorem pc631_sum_fin_eq_range (N : ℕ) (f : ℕ → ℝ) :
    (∑ a : Fin N, f a.val) = ∑ a ∈ Finset.range N, f a := by
  apply Finset.sum_nbij Fin.val
  · intro a ha
    exact Finset.mem_range.mpr a.isLt
  · intro a ha b hb h
    exact Fin.ext h
  · intro a ha
    exact ⟨⟨a,Finset.mem_range.mp ha⟩,Finset.mem_univ _,rfl⟩
  · intro a ha
    rfl

def physicalGridConductance (N : ℕ) (a b : Fin (N+1)) : ℝ :=
  concretePhysicalConductance (N-1) a.val b.val

theorem physicalGridConductance_symm (N : ℕ) (hN : 0 < N)
    (a b : Fin (N+1)) :
    physicalGridConductance N a b = physicalGridConductance N b a := by
  exact concretePhysicalConductance_symm (N-1) a.val b.val
    (by have := a.isLt; omega) (by have := b.isLt; omega)

theorem physicalGridConductance_nonneg (N : ℕ) (a b : Fin (N+1)) :
    0 ≤ physicalGridConductance N a b :=
  concretePhysicalConductance_nonneg _ _ _

theorem concreteFullGridEnergy_eq_networkEnergy (N : ℕ) (f : ℕ → ℝ)
    (hN : 0 < N) :
    concreteFullGridEnergy N f =
      Real.sqrt (N:ℝ)*networkEnergy (physicalGridConductance N)
        (fun a : Fin (N+1) => f a.val) := by
  rw [concreteFullGridEnergy_eq_double_sum N f hN]
  unfold networkEnergy
  change Real.sqrt (N:ℝ)/2*
    (∑ a ∈ Finset.range (N+1), ∑ b ∈ Finset.range (N+1), concreteEdgeEnergy N f a b) =
      Real.sqrt (N:ℝ)*((1/2:ℝ)*∑ a : Fin (N+1), ∑ b : Fin (N+1),
        concreteEdgeEnergy N f a.val b.val)
  have hs : (∑ a : Fin (N+1), ∑ b : Fin (N+1),
      concreteEdgeEnergy N f a.val b.val) =
      ∑ a ∈ Finset.range (N+1), ∑ b ∈ Finset.range (N+1),
        concreteEdgeEnergy N f a b := by
    calc
      _ = ∑ a : Fin (N+1), ∑ b ∈ Finset.range (N+1),
          concreteEdgeEnergy N f a.val b := by
        apply Finset.sum_congr rfl
        intro a _
        exact pc631_sum_fin_eq_range (N+1) (concreteEdgeEnergy N f a.val)
      _ = _ := pc631_sum_fin_eq_range (N+1)
        (fun a => ∑ b ∈ Finset.range (N+1), concreteEdgeEnergy N f a b)
  rw [hs]
  ring

/-- A solution of the actual physical network harmonic equation with
the prescribed endpoints minimizes the full physical grid energy. -/
theorem concretePhysicalHarmonic_minimizes (N : ℕ) (f g : ℕ → ℝ)
    (hN : 0 < N) (hf0 : f 0 = 1) (hfN : f N = 0)
    (hg0 : g 0 = 1) (hgN : g N = 0)
    (hpoisson : ∀ a : Fin (N+1), 0 < a.val → a.val < N →
      networkLaplacian (physicalGridConductance N)
        (fun b : Fin (N+1) => f b.val) a = 0) :
    concreteFullGridEnergy N f ≤ concreteFullGridEnergy N g := by
  let V := physicalGridConductance N
  let F : Fin (N+1) → ℝ := fun a => f a.val
  let G : Fin (N+1) → ℝ := fun a => g a.val
  let I : Finset (Fin (N+1)) := Finset.univ.filter (fun a => 0 < a.val ∧ a.val < N)
  have hp : ∀ a ∈ I, Real.sqrt (N:ℝ)*networkLaplacian V F a = (0:ℝ) := by
    intro a ha
    have ha' := (Finset.mem_filter.mp ha).2
    change Real.sqrt (N:ℝ)*networkLaplacian (physicalGridConductance N)
      (fun b : Fin (N+1) => f b.val) a = 0
    rw [hpoisson a ha'.1 ha'.2,mul_zero]
  have hb : ∀ a ∉ I, (G-F) a = 0 := by
    intro a ha
    have hn : ¬ (0 < a.val ∧ a.val < N) := by simpa [I] using ha
    have hal := a.isLt
    have hcases : a.val=0 ∨ a.val=N := by omega
    change g a.val-f a.val = 0
    rcases hcases with h0 | hN'
    · rw [h0,hf0,hg0,sub_self]
    · rw [hN',hfN,hgN,sub_self]
  have h := network_poisson_minimizes V F (G-F) (fun _ => 0) I (Real.sqrt (N:ℝ))
    (Real.sqrt_nonneg _) (physicalGridConductance_nonneg N)
    (physicalGridConductance_symm N hN) hp hb
  have he : F+(G-F)=G := by
    funext a
    change F a+(G a-F a)=G a
    ring
  rw [he] at h
  simp only [zero_mul, Finset.sum_const_zero, mul_zero, sub_zero] at h
  rw [concreteFullGridEnergy_eq_networkEnergy N f hN,
    concreteFullGridEnergy_eq_networkEnergy N g hN]
  exact h

theorem affineTemperature_lipschitz :
    LipschitzWith 1 (fun x : ℝ => 1-x) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [Real.dist_eq, NNReal.coe_one, one_mul]
  rw [show (1:ℝ)-x-(1-y)=y-x by ring,abs_sub_comm]

theorem concreteGrid_minimizer_uniform (N : ℕ) (f : ℕ → ℝ)
    (hN : 0 < N)
    (hmin : ∀ g : ℕ → ℝ, g 0 = 1 → g N = 0 →
      concreteFullGridEnergy N f ≤ concreteFullGridEnergy N g) :
    concreteFullGridEnergy N f ≤ 2*physicalConductanceUpperConstant := by
  have hn : (N:ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hN
  let g : ℕ → ℝ := fun a => 1-(a:ℝ)/(N:ℝ)
  have hg0 : g 0 = 1 := by simp [g]
  have hgN : g N = 0 := by simp [g,hn]
  apply (hmin g hg0 hgN).trans
  simpa only [NNReal.coe_one,one_pow,mul_one] using
    concreteSampledFullGridEnergy_uniform N (fun x : ℝ => 1-x) 1 hN affineTemperature_lipschitz

def unitIntervalProfileExtension (u : BoundedContinuousFunction PC631UnitInterval ℝ)
    (x : ℝ) : ℝ :=
  if hx : x ∈ Icc (0:ℝ) 1 then u ⟨x,hx⟩ else 0

theorem unitIntervalProfileExtension_apply
    (u : BoundedContinuousFunction PC631UnitInterval ℝ) (x : PC631UnitInterval) :
    unitIntervalProfileExtension u x.val = u x := by
  simp [unitIntervalProfileExtension,x.property]

/-- Every compactness subsequence of actual finite energy minimizers
beats every Lipschitz competitor with the correct boundary data.
The comparison uses Fatou on the full physical energy, not an
assumption of continuum minimizer convergence. -/
theorem concreteGrid_minimizer_subseq (F : ℕ → ℕ → ℝ)
    (hleft : ∀ n, F n 0 = 1) (hright : ∀ n, F n (n+1) = 0)
    (hmin : ∀ n (g : ℕ → ℝ), g 0 = 1 → g (n+1) = 0 →
      concreteFullGridEnergy (n+1) (F n) ≤ concreteFullGridEnergy (n+1) g) :
    ∃ u : BoundedContinuousFunction PC631UnitInterval ℝ, ∃ s : ℕ → ℕ, StrictMono s ∧
      TendstoUniformly (fun n (x : PC631UnitInterval) =>
        F (s n) (conductanceFloor (s n+1) x.val)) u atTop ∧
      u gridUnitZero = 1 ∧ u gridUnitOne = 0 ∧
      ∀ (v : ℝ → ℝ) (L : NNReal), LipschitzWith L v → v 0 = 1 → v 1 = 0 →
        (∫⁻ z, ENNReal.ofReal (imageKernel matchedKernelPrefactor z.1 z.2*
          (unitIntervalProfileExtension u z.1-unitIntervalProfileExtension u z.2)^2)
          ∂rectangleMeasure 0 1 0 1) ≤
          ENNReal.ofReal (∫ z, imageKernel matchedKernelPrefactor z.1 z.2*
            (v z.1-v z.2)^2 ∂rectangleMeasure 0 1 0 1) := by
  let C := 2*physicalConductanceUpperConstant
  have hC : 0 ≤ C := mul_nonneg (by norm_num) physicalConductanceUpperConstant_nonneg
  have hE (n : ℕ) : concreteFullGridEnergy (n+1) (F n) ≤ C :=
    concreteGrid_minimizer_uniform (n+1) (F n) (by omega) (hmin n)
  obtain ⟨u,s,hs,hU,hu0,hu1⟩ :=
    concreteGrid_uniform_subseq F C hC hE hleft hright
  refine ⟨u,s,hs,hU,hu0,hu1,?_⟩
  intro v L hLip hv0 hv1
  let M : ℕ → ℕ := fun n => s n+1
  have hM : Tendsto M atTop atTop := by
    apply tendsto_atTop_mono' atTop _ hs.tendsto_atTop
    exact Eventually.of_forall (fun n => Nat.le_succ (s n))
  have hMpos : ∀ n, 0 < M n := fun n => Nat.succ_pos _
  have hF : ∀ x ∈ Ioo (0:ℝ) 1,
      Tendsto (fun n => F (s n) (conductanceFloor (M n) x)) atTop
        (𝓝 (unitIntervalProfileExtension u x)) := by
    intro x hx
    let a : PC631UnitInterval := ⟨x,⟨hx.1.le,hx.2.le⟩⟩
    have ht := hU.tendsto_at a
    have he := unitIntervalProfileExtension_apply u a
    change unitIntervalProfileExtension u x = u a at he
    rw [he]
    exact ht
  let G : ℕ → ℕ → ℝ := fun n a => v ((a:ℝ)/(M n:ℝ))
  have hG0 (n : ℕ) : G n 0 = 1 := by simp [G,hv0]
  have hGN (n : ℕ) : G n (M n) = 0 := by
    have hn : (M n:ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (hMpos n)
    simp [G,hn,hv1]
  have hb (n : ℕ) :
      concreteFullGridEnergy (M n) (F (s n)) ≤ concreteFullGridEnergy (M n) (G n) :=
    hmin (s n) (G n) (hG0 n) (hGN n)
  have hlim := (concreteSampledFullGridEnergy_limit v L hLip).comp hM
  have hdouble : Tendsto (fun n => 2*concreteFullGridEnergy (M n) (G n)) atTop
      (𝓝 (∫ z, imageKernel matchedKernelPrefactor z.1 z.2*
        (v z.1-v z.2)^2 ∂rectangleMeasure 0 1 0 1)) := by
    have h := (tendsto_const_nhds (x := (2:ℝ))).mul hlim
    change Tendsto (fun n => 2*concreteFullGridEnergy (M n) (G n)) atTop
      (𝓝 (2*((1/2:ℝ)*(∫ z, imageKernel matchedKernelPrefactor z.1 z.2*
        (v z.1-v z.2)^2 ∂rectangleMeasure 0 1 0 1)))) at h
    have he : ∀ q : ℝ, 2*((1/2:ℝ)*q)=q := by intro q; ring
    rwa [he] at h
  calc
    _ ≤ liminf (fun n => ENNReal.ofReal (2*concreteFullGridEnergy (M n) (F (s n)))) atTop :=
      concreteGridEnergy_liminf M (fun n => F (s n)) (unitIntervalProfileExtension u)
        hMpos hM hF
    _ ≤ liminf (fun n => ENNReal.ofReal (2*concreteFullGridEnergy (M n) (G n))) atTop := by
      rw [liminf_eq_iSup_iInf_of_nat,liminf_eq_iSup_iInf_of_nat]
      exact iSup_mono (fun j => iInf_mono (fun k => iInf_mono (fun _ =>
        ENNReal.ofReal_le_ofReal (by linarith [hb k]))))
    _ = _ := (ENNReal.tendsto_ofReal hdouble).liminf_eq

end
end PC631
