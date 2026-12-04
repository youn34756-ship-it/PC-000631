import Mathlib

/-!
# Baire localization of the microscopic grid limit (PROOF.md, Section 8)

Pointwise convergence alone does not permit exchanging a limit with
a Lebesgue integral. The grid functions are locally constant on the
irrational-coordinate subspace of the off-diagonal interior square.
Baire category gives a dense open union of sets with a common bound.

The subsequent dominated-convergence and weak-measure identification
are separate steps; this file does not assert the physical covariance
has any limit.
-/

open Set Filter
open scoped Topology

namespace PC631

section Abstract
variable {X : Type*} [TopologicalSpace X]

/-- The common bound set is closed for a sequence of continuous functions. -/
def commonBoundSet (f : ℕ → X → ℝ) (m : ℕ) : Set X :=
  ⋂ n : ℕ, {x | |f n x| ≤ (m : ℝ)}

theorem commonBoundSet_closed (f : ℕ → X → ℝ) (hf : ∀ n, Continuous (f n))
    (m : ℕ) : IsClosed (commonBoundSet f m) := by
  exact isClosed_iInter fun n => isClosed_le (hf n).abs continuous_const

theorem commonBoundSet_cover (f : ℕ → X → ℝ) (g : X → ℝ)
    (hlim : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x))) :
    (⋃ m : ℕ, commonBoundSet f m) = univ := by
  apply eq_univ_of_forall
  intro x
  obtain ⟨r, hr⟩ := (Metric.isBounded_range_of_tendsto
    (fun n => f n x) (hlim x)).subset_closedBall (0 : ℝ)
  obtain ⟨m, hm⟩ := exists_nat_gt r
  refine mem_iUnion.mpr ⟨m, ?_⟩
  apply mem_iInter.mpr
  intro n
  have hn := hr (mem_range_self n)
  have hh : |f n x| ≤ r := by
    simpa [Metric.mem_closedBall, Real.dist_eq] using hn
  exact hh.trans hm.le

/-- Dense union of open sets on which the whole sequence, not only
its pointwise limit, is bounded by a single integer. -/
theorem dense_commonBound_interiors [BaireSpace X] (f : ℕ → X → ℝ)
    (g : X → ℝ) (hf : ∀ n, Continuous (f n))
    (hlim : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x))) :
    Dense (⋃ m : ℕ, interior (commonBoundSet f m)) :=
  dense_iUnion_interior_of_closed (commonBoundSet_closed f hf)
    (commonBoundSet_cover f g hlim)

theorem bound_on_commonBound_interior (f : ℕ → X → ℝ)
    (m : ℕ) (x : X) (hx : x ∈ interior (commonBoundSet f m)) (n : ℕ) :
    |f n x| ≤ (m : ℝ) :=
  mem_iInter.mp (interior_subset hx) n

end Abstract

def irrPairSet : Set (ℝ × ℝ) :=
  {z | Irrational z.1 ∧ Irrational z.2}

abbrev IrrPair := ↥irrPairSet

theorem irrPairSet_dense : Dense irrPairSet :=
  dense_irrational.prod dense_irrational

theorem irrPairSet_gdelta : IsGδ irrPairSet := by
  change IsGδ ((Prod.fst ⁻¹' {x : ℝ | Irrational x}) ∩
    (Prod.snd ⁻¹' {x : ℝ | Irrational x}))
  exact (IsGδ.preimage continuous_fst IsGδ.setOfPred_irrational).inter
    (IsGδ.preimage continuous_snd IsGδ.setOfPred_irrational)

def offDiagonalInterior : Set IrrPair :=
  {z | z.1.1 ∈ Ioo (0 : ℝ) 1 ∧ z.1.2 ∈ Ioo (0 : ℝ) 1 ∧
    z.1.1 ≠ z.1.2}

abbrev IrrInteriorPair := ↥offDiagonalInterior

theorem offDiagonalInterior_open : IsOpen offDiagonalInterior := by
  have h1 : Continuous (fun z : IrrPair => z.1.1) :=
    continuous_fst.comp continuous_subtype_val
  have h2 : Continuous (fun z : IrrPair => z.1.2) :=
    continuous_snd.comp continuous_subtype_val
  exact (isOpen_Ioo.preimage h1).inter
    ((isOpen_Ioo.preimage h2).inter (isClosed_eq h1 h2).isOpen_compl)

theorem irrInteriorPair_baire : BaireSpace IrrInteriorPair := by
  letI : BaireSpace IrrPair := irrPairSet_gdelta.baireSpace_of_dense irrPairSet_dense
  exact offDiagonalInterior_open.baireSpace

def interiorPairPoint (z : IrrInteriorPair) : ℝ × ℝ := z.1.1

theorem interiorPairPoint_continuous : Continuous interiorPairPoint :=
  continuous_subtype_val.comp continuous_subtype_val

/-- A finite-grid coordinate is constant in a neighborhood of each
positive irrational coordinate. No regularity of the sampled values
is required. The zero grid size is harmless. -/
theorem gridIndex_eventually_constant (N : ℕ) (x : ℝ)
    (hx : 0 < x) (hirr : Irrational x) :
    (fun y : ℝ => ⌊(N : ℝ)*y⌋₊) =ᶠ[𝓝 x] fun _ => ⌊(N : ℝ)*x⌋₊ := by
  by_cases hN : N = 0
  · subst N
    simp
  · let m := ⌊(N : ℝ)*x⌋₊
    have hn : 0 < (N : ℝ)*x := by positivity [Nat.pos_of_ne_zero hN]
    have hi : Irrational ((N : ℝ)*x) := hirr.natCast_mul hN
    have hlo : (m : ℝ) < (N : ℝ)*x :=
      lt_of_le_of_ne (Nat.floor_le hn.le) (fun he => hi.ne_nat m he.symm)
    have hup : (N : ℝ)*x < (m : ℝ)+1 := Nat.lt_floor_add_one _
    have hcont : ContinuousAt (fun y : ℝ => (N : ℝ)*y) x :=
      (continuous_const.mul continuous_id).continuousAt
    filter_upwards [hcont.eventually_mem (Ioo_mem_nhds hlo hup)] with y hy
    have hy0 : 0 ≤ (N : ℝ)*y := (Nat.cast_nonneg m).trans hy.1.le
    exact (Nat.floor_eq_iff hy0).2 ⟨hy.1.le, hy.2⟩

/-- Arbitrary arrays of microscopic covariances, including the factor N
if desired, are continuous grid functions on the irrational domain. -/
noncomputable def covarianceGrid (A : ℕ → ℕ → ℕ → ℝ) (N : ℕ) (z : IrrInteriorPair) : ℝ :=
  A N ⌊(N : ℝ)*(interiorPairPoint z).1⌋₊
    ⌊(N : ℝ)*(interiorPairPoint z).2⌋₊

theorem covarianceGrid_continuous (A : ℕ → ℕ → ℕ → ℝ) (N : ℕ) :
    Continuous (covarianceGrid A N) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  have hp1 : ContinuousAt (fun w : IrrInteriorPair => (interiorPairPoint w).1) z :=
    (continuous_fst.comp interiorPairPoint_continuous).continuousAt
  have hp2 : ContinuousAt (fun w : IrrInteriorPair => (interiorPairPoint w).2) z :=
    (continuous_snd.comp interiorPairPoint_continuous).continuousAt
  have hx : (interiorPairPoint z).1 ∈ Ioo (0 : ℝ) 1 := z.2.1
  have hy : (interiorPairPoint z).2 ∈ Ioo (0 : ℝ) 1 := z.2.2.1
  have hi : Irrational (interiorPairPoint z).1 ∧
      Irrational (interiorPairPoint z).2 := z.1.2
  have h1 := (gridIndex_eventually_constant N _ hx.1 hi.1).comp_tendsto hp1
  have h2 := (gridIndex_eventually_constant N _ hy.1 hi.2).comp_tendsto hp2
  apply continuousAt_const.congr_of_eventuallyEq
  show covarianceGrid A N =ᶠ[𝓝 z] fun _ => covarianceGrid A N z
  filter_upwards [h1, h2] with w hw1 hw2
  simpa only [covarianceGrid, Function.comp_apply] using
    congrArg₂ (A N) hw1 hw2

/-- This is the dense-open local boundedness step for the actual
floor-indexed grid functions in the pointwise conjecture. -/
theorem covarianceGrid_dense_local_bound (A : ℕ → ℕ → ℕ → ℝ)
    (g : IrrInteriorPair → ℝ)
    (hlim : ∀ z, Tendsto (fun N => covarianceGrid A N z) atTop (𝓝 (g z))) :
    Dense (⋃ m : ℕ, interior (commonBoundSet (covarianceGrid A) m)) := by
  letI : BaireSpace IrrInteriorPair := irrInteriorPair_baire
  exact dense_commonBound_interiors (covarianceGrid A) g
    (covarianceGrid_continuous A) hlim

end PC631
