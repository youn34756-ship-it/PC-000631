import PC631.ConcreteMorrey
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

/-!
# A continuous quarter-Hölder extension of the physical grid

Use the minimum of finitely many cones in the snowflake metric
|x-y|^(1/4). It reproduces the node values and preserves the discrete
modulus. This replaces linear interpolation for compactness purposes;
it does not change the discrete energy or the sampled profiles.
-/

open Filter Set
open scoped Topology

namespace PC631
noncomputable section

theorem pc631_sqrt_add_le (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a+b) ≤ Real.sqrt a+Real.sqrt b := by
  apply (Real.sqrt_le_left (by positivity)).2
  nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb,
    mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)]

theorem quarterRoot_add_le (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    quarterRoot (a+b) ≤ quarterRoot a+quarterRoot b := by
  unfold quarterRoot
  exact (Real.sqrt_le_sqrt (pc631_sqrt_add_le a b ha hb)).trans
    (pc631_sqrt_add_le _ _ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

theorem quarterRoot_dist_triangle (x y z : ℝ) :
    quarterRoot |x-z| ≤ quarterRoot |x-y|+quarterRoot |y-z| :=
  (quarterRoot_mono (abs_sub_le x y z)).trans
    (quarterRoot_add_le _ _ (abs_nonneg _) (abs_nonneg _))

theorem continuous_quarterRoot : Continuous quarterRoot := by
  unfold quarterRoot
  fun_prop

def gridNodeSet (N : ℕ) : Finset ℕ := Finset.range (N+1)

theorem gridNodeSet_nonempty (N : ℕ) : (gridNodeSet N).Nonempty :=
  ⟨0, by simp [gridNodeSet]⟩

theorem mem_gridNodeSet (N a : ℕ) : a ∈ gridNodeSet N ↔ a ≤ N := by
  simp [gridNodeSet, Nat.lt_succ_iff]

def gridHolderExtension (N : ℕ) (f : ℕ → ℝ) (K x : ℝ) : ℝ :=
  (gridNodeSet N).inf' (gridNodeSet_nonempty N) (fun a =>
    f a+K*quarterRoot |x-(a:ℝ)/(N:ℝ)|)

theorem gridHolderExtension_le_node (N : ℕ) (f : ℕ → ℝ) (K x : ℝ)
    (a : ℕ) (ha : a ≤ N) :
    gridHolderExtension N f K x ≤ f a+K*quarterRoot |x-(a:ℝ)/(N:ℝ)| := by
  unfold gridHolderExtension
  exact Finset.inf'_le _ ((mem_gridNodeSet N a).2 ha)

theorem gridHolderExtension_at_node (N : ℕ) (f : ℕ → ℝ) (K : ℝ)
    (hmod : ∀ a b : ℕ, a ≤ N → b ≤ N →
      |f a-f b| ≤ K*quarterRoot |(a:ℝ)/(N:ℝ)-(b:ℝ)/(N:ℝ)|)
    (a : ℕ) (ha : a ≤ N) :
    gridHolderExtension N f K ((a:ℝ)/(N:ℝ)) = f a := by
  apply le_antisymm
  · simpa [quarterRoot_zero] using
      gridHolderExtension_le_node N f K ((a:ℝ)/(N:ℝ)) a ha
  · unfold gridHolderExtension
    apply Finset.le_inf'
    intro b hb
    have h := (le_abs_self (f a-f b)).trans (hmod a b ha ((mem_gridNodeSet N b).1 hb))
    linarith

theorem gridHolderExtension_one_sided (N : ℕ) (f : ℕ → ℝ) (K x y : ℝ)
    (hK : 0 ≤ K) :
    gridHolderExtension N f K x ≤
      gridHolderExtension N f K y+K*quarterRoot |x-y| := by
  obtain ⟨a,ha,he⟩ := Finset.exists_mem_eq_inf' (gridNodeSet_nonempty N)
    (fun a => f a+K*quarterRoot |y-(a:ℝ)/(N:ℝ)|)
  have hx := gridHolderExtension_le_node N f K x a ((mem_gridNodeSet N a).1 ha)
  change gridHolderExtension N f K y =
    f a+K*quarterRoot |y-(a:ℝ)/(N:ℝ)| at he
  rw [he]
  have htri := mul_le_mul_of_nonneg_left
    (quarterRoot_dist_triangle x y ((a:ℝ)/(N:ℝ))) hK
  linarith

theorem gridHolderExtension_modulus (N : ℕ) (f : ℕ → ℝ) (K x y : ℝ)
    (hK : 0 ≤ K) :
    |gridHolderExtension N f K x-gridHolderExtension N f K y| ≤
      K*quarterRoot |x-y| := by
  have h1 := gridHolderExtension_one_sided N f K x y hK
  have h2 := gridHolderExtension_one_sided N f K y x hK
  rw [abs_sub_comm y x] at h2
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem gridHolderExtension_continuous (N : ℕ) (f : ℕ → ℝ) (K : ℝ)
    (hK : 0 ≤ K) : Continuous (gridHolderExtension N f K) := by
  apply continuous_iff_continuousAt.2
  intro x
  apply Metric.continuousAt_iff.2
  intro ε hε
  have hlim : Tendsto (fun r : ℝ => K*quarterRoot r) (𝓝 0) (𝓝 0) := by
    have hc : Continuous (fun r : ℝ => K*quarterRoot r) :=
      continuous_const.mul continuous_quarterRoot
    simpa [ContinuousAt,quarterRoot_zero] using hc.continuousAt (x := (0:ℝ))
  obtain ⟨δ,hδ,hb⟩ := Metric.tendsto_nhds_nhds.1 hlim ε hε
  refine ⟨δ,hδ,?_⟩
  intro y hy
  have hdist : dist (|y-x|) 0 < δ := by
    simpa [Real.dist_eq,abs_of_nonneg (abs_nonneg (y-x))] using hy
  have hz := hb hdist
  have hnon : 0 ≤ K*quarterRoot |y-x| := mul_nonneg hK (quarterRoot_nonneg _)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg hnon] at hz
  rw [Real.dist_eq]
  exact (gridHolderExtension_modulus N f K y x hK).trans_lt hz

/-- Exact node reproduction for physical energy-bounded data, with a
common global quarter-Hölder modulus. -/
theorem concreteGrid_extension_at_node (N : ℕ) (f : ℕ → ℝ) (C : ℝ)
    (hN : 0 < N) (hC : 0 ≤ C) (hE : concreteFullGridEnergy N f ≤ C)
    (a : ℕ) (ha : a ≤ N) :
    gridHolderExtension N f (240*Real.sqrt (C/concreteConductanceLowerConstant))
      ((a:ℝ)/(N:ℝ)) = f a := by
  exact gridHolderExtension_at_node N f _
    (concreteGrid_morrey_bound N f C hN hC hE) a ha

end
end PC631
