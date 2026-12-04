import PC631.GridHolderExtension
import PC631.ConcreteConductanceContinuum
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

/-!
# Compactness for bounded-energy physical grid profiles

The uniform quarter-power modulus gives compactness via Arzela-Ascoli
on the closed unit interval. The continuous extension agrees exactly
with every grid node. The associated piecewise-constant floor grid is
uniformly close to this extension, including at both endpoints.
-/

open Filter Set
open scoped Topology

namespace PC631
noncomputable section

abbrev PC631UnitInterval := Set.Icc (0:ℝ) 1

def gridUnitZero : PC631UnitInterval := ⟨0,by norm_num⟩
def gridUnitOne : PC631UnitInterval := ⟨1,by norm_num⟩

def gridHolderMap (N : ℕ) (f : ℕ → ℝ) (K : ℝ) (hK : 0 ≤ K) :
    BoundedContinuousFunction PC631UnitInterval ℝ := by
  letI : CompactSpace PC631UnitInterval :=
    isCompact_iff_compactSpace.mp isCompact_Icc
  exact BoundedContinuousFunction.mkOfCompact
    ⟨fun x => gridHolderExtension N f K x.1,
      (gridHolderExtension_continuous N f K hK).comp continuous_subtype_val⟩

theorem gridHolderMap_apply (N : ℕ) (f : ℕ → ℝ) (K : ℝ) (hK : 0 ≤ K)
    (x : PC631UnitInterval) :
    gridHolderMap N f K hK x = gridHolderExtension N f K x.1 := rfl

theorem quarterRoot_one : quarterRoot 1 = 1 := by simp [quarterRoot]

theorem quarterRoot_scaled_tendsto_zero (K : ℝ) :
    Tendsto (fun x : ℝ => K*quarterRoot x) (𝓝 0) (𝓝 0) := by
  have h : Continuous (fun x : ℝ => K*quarterRoot x) :=
    continuous_const.mul continuous_quarterRoot
  simpa [ContinuousAt,quarterRoot_zero] using h.continuousAt (x := (0:ℝ))

theorem conductanceFloor_sample_error (N : ℕ) (x : ℝ)
    (hN : 0 < N) (hx : 0 ≤ x) :
    |(conductanceFloor N x:ℝ)/(N:ℝ)-x| ≤ 1/(N:ℝ) := by
  have hNR : 0 < (N:ℝ) := by exact_mod_cast hN
  have he : (conductanceFloor N x:ℝ)/(N:ℝ)-x =
      ((conductanceFloor N x:ℝ)-(N:ℝ)*x)/(N:ℝ) := by
    field_simp
  rw [he,abs_div,abs_of_pos hNR]
  exact div_le_div_of_nonneg_right
    (Nat.abs_floor_sub_le (mul_nonneg (Nat.cast_nonneg N) hx)) hNR.le

theorem gridHolderExtension_floor_error (N : ℕ) (f : ℕ → ℝ) (K : ℝ)
    (hN : 0 < N) (hK : 0 ≤ K)
    (hmod : ∀ a b : ℕ, a ≤ N → b ≤ N →
      |f a-f b| ≤ K*quarterRoot |(a:ℝ)/(N:ℝ)-(b:ℝ)/(N:ℝ)|)
    (x : PC631UnitInterval) :
    |gridHolderExtension N f K x.1-f (conductanceFloor N x.1)| ≤
      K*quarterRoot (1/(N:ℝ)) := by
  let a := conductanceFloor N x.1
  have ha : a ≤ N := conductanceFloor_le N x.1 x.2.2
  have he := gridHolderExtension_at_node N f K hmod a ha
  have h := gridHolderExtension_modulus N f K x.1 ((a:ℝ)/(N:ℝ)) hK
  rw [he,abs_sub_comm x.1 ((a:ℝ)/(N:ℝ))] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (quarterRoot_mono (conductanceFloor_sample_error N x.1 hN x.2.1)) hK)

/-- Compactness of the actual floor-grid profiles under a common
rescaled physical energy bound. Every subsequential limit produced
here is continuous and retains the prescribed endpoint values. -/
theorem concreteGrid_uniform_subseq (F : ℕ → ℕ → ℝ) (C : ℝ)
    (hC : 0 ≤ C)
    (hE : ∀ n, concreteFullGridEnergy (n+1) (F n) ≤ C)
    (hleft : ∀ n, F n 0 = 1) (hright : ∀ n, F n (n+1) = 0) :
    ∃ u : BoundedContinuousFunction PC631UnitInterval ℝ, ∃ s : ℕ → ℕ, StrictMono s ∧
      TendstoUniformly (fun n (x : PC631UnitInterval) => F (s n) (conductanceFloor (s n+1) x.1)) u atTop ∧
      u gridUnitZero = 1 ∧ u gridUnitOne = 0 := by
  letI : CompactSpace PC631UnitInterval :=
    isCompact_iff_compactSpace.mp isCompact_Icc
  let K := 240*Real.sqrt (C/concreteConductanceLowerConstant)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  let A : ℕ → BoundedContinuousFunction PC631UnitInterval ℝ := fun n =>
    gridHolderMap (n+1) (F n) K hK
  have hmod (n : ℕ) := concreteGrid_morrey_bound (n+1) (F n) C
    (by omega) hC (hE n)
  have hzero (n : ℕ) : A n gridUnitZero = 1 := by
    have h := gridHolderExtension_at_node (n+1) (F n) K (hmod n) 0 (by omega)
    change gridHolderExtension (n+1) (F n) K 0 = 1
    simpa only [Nat.cast_zero,zero_div,hleft] using h
  have hone (n : ℕ) : A n gridUnitOne = 0 := by
    have hn : ((n+1:ℕ):ℝ) ≠ 0 := by positivity
    have h := gridHolderExtension_at_node (n+1) (F n) K (hmod n) (n+1) le_rfl
    change gridHolderExtension (n+1) (F n) K 1 = 0
    simpa only [div_self hn,hright] using h
  have hb : ∀ (g : BoundedContinuousFunction PC631UnitInterval ℝ) (x : PC631UnitInterval),
      g ∈ Set.range A → g x ∈ Icc (1-K) (1+K) := by
    intro g x hg
    obtain ⟨n,rfl⟩ := hg
    have h := gridHolderExtension_modulus (n+1) (F n) K x.1 0 hK
    change |A n x-A n gridUnitZero| ≤ K*quarterRoot |x.1-0| at h
    rw [hzero,sub_zero,abs_of_nonneg x.2.1] at h
    have hq : quarterRoot x.1 ≤ 1 := by
      simpa only [quarterRoot_one] using quarterRoot_mono x.2.2
    have h' : |A n x-1| ≤ K := h.trans (by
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
    change dist (gridHolderExtension (n+1) (F n) K x.1)
      (gridHolderExtension (n+1) (F n) K y.1) ≤ K*quarterRoot (dist x.1 y.1)
    simpa only [Real.dist_eq] using gridHolderExtension_modulus (n+1) (F n) K x.1 y.1 hK
  have hc := BoundedContinuousFunction.arzela_ascoli (Icc (1-K) (1+K))
    isCompact_Icc (Set.range A) hb heq
  obtain ⟨u,hu,s,hs,hlim⟩ := hc.tendsto_subseq
    (fun n => subset_closure (Set.mem_range_self n))
  have hU : TendstoUniformly (fun n x => A (s n) x) u atTop :=
    BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hlim
  have hu0 : u gridUnitZero = 1 := by
    have h := hU.tendsto_at gridUnitZero
    simp only [hzero] at h
    exact tendsto_nhds_unique h tendsto_const_nhds
  have hu1 : u gridUnitOne = 0 := by
    have h := hU.tendsto_at gridUnitOne
    simp only [hone] at h
    exact tendsto_nhds_unique h tendsto_const_nhds
  have hN : Tendsto (fun n : ℕ => ((s n+1:ℕ):ℝ)) atTop atTop := by
    apply tendsto_atTop_mono' atTop _ (matchedScale_nat_tendsto.comp hs.tendsto_atTop)
    filter_upwards [] with n
    change (s n:ℝ) ≤ ((s n+1:ℕ):ℝ)
    exact_mod_cast Nat.le_succ (s n)
  have hsmall : Tendsto (fun n : ℕ => 1/((s n+1:ℕ):ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hN
  have herror := (quarterRoot_scaled_tendsto_zero K).comp hsmall
  refine ⟨u,s,hs,?_,hu0,hu1⟩
  apply Metric.tendstoUniformly_iff.2
  intro ε hε
  filter_upwards [Metric.tendstoUniformly_iff.1 hU (ε/2) (by positivity),
    Metric.tendsto_nhds.1 herror (ε/2) (by positivity)] with n hn herr
  intro x
  have he := gridHolderExtension_floor_error (s n+1) (F (s n)) K
    (by omega) hK (hmod (s n)) x
  change |A (s n) x-F (s n) (conductanceFloor (s n+1) x.1)| ≤ _ at he
  have herr' : K*quarterRoot (1/((s n+1:ℕ):ℝ)) < ε/2 := by
    simpa only [Function.comp_apply,Real.dist_eq,sub_zero,
      abs_of_nonneg (mul_nonneg hK (quarterRoot_nonneg _))] using herr
  have hdist : dist (A (s n) x) (F (s n) (conductanceFloor (s n+1) x.1)) < ε/2 := by
    rw [Real.dist_eq]
    exact he.trans_lt herr'
  exact (dist_triangle (u x) (A (s n) x) _).trans_lt (by linarith [hn x])

end
end PC631
