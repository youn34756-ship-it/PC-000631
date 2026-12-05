import PC631.ConcretePoissonBounds
import PC631.PhysicalTemperatureFullLimit

/-! Compactness for the forced Dirichlet profiles. The original
temperature compactness proof is reused with homogeneous endpoint
data; the bound on the actual Poisson energy was derived separately. -/

open MeasureTheory Filter Set
open scoped Topology ENNReal BigOperators

namespace PC631
noncomputable section

theorem concreteGrid_zero_boundary_uniform_subseq_mesh (M : ℕ → ℕ) (F : ℕ → ℕ → ℝ) (C : ℝ)
    (hpos : ∀ n, 0 < M n) (hM : Tendsto M atTop atTop) (hC : 0 ≤ C)
    (hE : ∀ n, concreteFullGridEnergy (M n) (F n) ≤ C)
    (hleft : ∀ n, F n 0 = 0) (hright : ∀ n, F n (M n) = 0) :
    ∃ u : BoundedContinuousFunction PC631UnitInterval ℝ, ∃ s : ℕ → ℕ, StrictMono s ∧
      TendstoUniformly (fun n (x : PC631UnitInterval) => F (s n) (conductanceFloor (M (s n)) x.1)) u atTop ∧
      u gridUnitZero = 0 ∧ u gridUnitOne = 0 := by
  letI : CompactSpace PC631UnitInterval :=
    isCompact_iff_compactSpace.mp isCompact_Icc
  let K := 240*Real.sqrt (C/concreteConductanceLowerConstant)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  let A : ℕ → BoundedContinuousFunction PC631UnitInterval ℝ := fun n =>
    gridHolderMap (M n) (F n) K hK
  have hmod (n : ℕ) := concreteGrid_morrey_bound (M n) (F n) C
    (hpos n) hC (hE n)
  have hzero (n : ℕ) : A n gridUnitZero = 0 := by
    have h := gridHolderExtension_at_node (M n) (F n) K (hmod n) 0 (hpos n).le
    change gridHolderExtension (M n) (F n) K 0 = 0
    simpa only [Nat.cast_zero,zero_div,hleft] using h
  have hone (n : ℕ) : A n gridUnitOne = 0 := by
    have hn : ((M n:ℕ):ℝ) ≠ 0 := by exact_mod_cast (hpos n).ne'
    have h := gridHolderExtension_at_node (M n) (F n) K (hmod n) (M n) le_rfl
    change gridHolderExtension (M n) (F n) K 1 = 0
    simpa only [div_self hn,hright] using h
  have hb : ∀ (g : BoundedContinuousFunction PC631UnitInterval ℝ) (x : PC631UnitInterval),
      g ∈ Set.range A → g x ∈ Icc (-K) K := by
    intro g x hg
    obtain ⟨n,rfl⟩ := hg
    have h := gridHolderExtension_modulus (M n) (F n) K x.1 0 hK
    change |A n x-A n gridUnitZero| ≤ K*quarterRoot |x.1-0| at h
    simp only [hzero,sub_zero,abs_of_nonneg x.2.1] at h
    have hq : quarterRoot x.1 ≤ 1 := by
      simpa only [quarterRoot_one] using quarterRoot_mono x.2.2
    have h' : |A n x| ≤ K := h.trans (by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hq hK)
    have hab := abs_le.mp h'
    exact ⟨by linarith [hab.1],by linarith [hab.2]⟩
  have heq : Equicontinuous ((↑) : Set.range A → PC631UnitInterval → ℝ) := by
    apply Metric.equicontinuous_of_continuity_modulus
      (fun r => K*quarterRoot r) (quarterRoot_scaled_tendsto_zero K)
    intro x y g
    obtain ⟨n,hn⟩ := g.2
    change dist (g.1 x) (g.1 y) ≤ K*quarterRoot (dist x y)
    rw [← hn]
    change dist (gridHolderExtension (M n) (F n) K x.1)
      (gridHolderExtension (M n) (F n) K y.1) ≤ K*quarterRoot (dist x.1 y.1)
    simpa only [Real.dist_eq] using gridHolderExtension_modulus (M n) (F n) K x.1 y.1 hK
  have hc := BoundedContinuousFunction.arzela_ascoli (Icc (-K) K)
    isCompact_Icc (Set.range A) hb heq
  obtain ⟨u,hu,s,hs,hlim⟩ := hc.tendsto_subseq
    (fun n => subset_closure (Set.mem_range_self n))
  have hU : TendstoUniformly (fun n x => A (s n) x) u atTop :=
    BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hlim
  have hu0 : u gridUnitZero = 0 := by
    have h := hU.tendsto_at gridUnitZero
    simp only [hzero] at h
    exact tendsto_nhds_unique h tendsto_const_nhds
  have hu1 : u gridUnitOne = 0 := by
    have h := hU.tendsto_at gridUnitOne
    simp only [hone] at h
    exact tendsto_nhds_unique h tendsto_const_nhds
  have hN : Tendsto (fun n : ℕ => ((M (s n):ℕ):ℝ)) atTop atTop :=
    matchedScale_nat_tendsto.comp (hM.comp hs.tendsto_atTop)
  have hsmall : Tendsto (fun n : ℕ => 1/((M (s n):ℕ):ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hN
  have herror := (quarterRoot_scaled_tendsto_zero K).comp hsmall
  refine ⟨u,s,hs,?_,hu0,hu1⟩
  apply Metric.tendstoUniformly_iff.2
  intro ε hε
  filter_upwards [Metric.tendstoUniformly_iff.1 hU (ε/2) (by positivity),
    Metric.tendsto_nhds.1 herror (ε/2) (by positivity)] with n hn herr
  intro x
  have he := gridHolderExtension_floor_error (M (s n)) (F (s n)) K
    (hpos (s n)) hK (hmod (s n)) x
  change |A (s n) x-F (s n) (conductanceFloor (M (s n)) x.1)| ≤ _ at he
  have herr' : K*quarterRoot (1/((M (s n):ℕ):ℝ)) < ε/2 := by
    simpa only [Function.comp_apply,Real.dist_eq,sub_zero,
      abs_of_nonneg (mul_nonneg hK (quarterRoot_nonneg _))] using herr
  have hdist : dist (A (s n) x) (F (s n) (conductanceFloor (M (s n)) x.1)) < ε/2 := by
    rw [Real.dist_eq]
    exact he.trans_lt herr'
  exact (dist_triangle (u x) (A (s n) x) _).trans_lt (by linarith [hn x])


theorem concretePoisson_uniform_subseq (h : ℕ → ℕ → ℝ)
    (B : ℝ) (hB : 0≤B) (hbound : ∀ n a,|h n a|≤B)
    (M : ℕ → ℕ) (hM : Tendsto M atTop atTop) :
    ∃ u : BoundedContinuousFunction PC631UnitInterval ℝ, ∃ s : ℕ → ℕ, StrictMono s ∧
      TendstoUniformly (fun n (x : PC631UnitInterval) =>
        concretePoissonExtension (M (s n)) (fun a => h (s n) a.val)
          (conductanceFloor (M (s n)+1) x.val)) u atTop ∧
      u gridUnitZero=0 ∧ u gridUnitOne=0 := by
  let A : ℕ → ℕ := fun n => M n+1
  let F : ℕ → ℕ → ℝ := fun n => concretePoissonExtension (M n) (fun a => h n a.val)
  let C := (480*B)^2/concreteConductanceLowerConstant
  have hA : Tendsto A atTop atTop := by
    apply tendsto_atTop_mono' atTop _ hM
    exact Eventually.of_forall (fun n => Nat.le_succ (M n))
  have hC : 0≤C := div_nonneg (sq_nonneg _) concreteConductanceLowerConstant_pos.le
  exact concreteGrid_zero_boundary_uniform_subseq_mesh A F C
    (fun n => Nat.succ_pos _) hA hC
    (fun n => concretePoisson_uniform_energy (M n) (fun a => h n a.val) B hB (fun a => hbound n a.val))
    (fun n => concretePoissonExtension_zero (M n) (fun a => h n a.val))
    (fun n => concretePoissonExtension_right (M n) (fun a => h n a.val))

end
end PC631
