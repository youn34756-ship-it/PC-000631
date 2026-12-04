import PC631.ConcreteChain
import PC631.DirichletUniqueness

/-!
# Coordinate identification of the incidence and Dirichlet operator

The adjoint of the concrete gradient is explicitly the difference of
the zero-padded momentum at the two sides of each stretch. Consequently
C†C is exactly the Dirichlet tridiagonal Laplacian, not an abstract
positive operator. The endpoint convention uses momentum sites 1..n.
-/

open scoped BigOperators ComplexInnerProductSpace
open InnerProductSpace

set_option maxHeartbeats 2000000

namespace PC631
noncomputable section

/-- Physical momentum on integer sites, extended by zero outside 1..n. -/
def chainZeroPad {n : ℕ} (p : ChainMomentum n) (k : ℤ) : ℂ :=
  if h : 0 < k ∧ k ≤ (n : ℤ) then
    p ⟨(k-1).toNat, by omega⟩
  else 0

theorem chainZeroPad_left {n : ℕ} (p : ChainMomentum n) :
    chainZeroPad p 0 = 0 := by simp [chainZeroPad]

theorem chainZeroPad_right {n : ℕ} (p : ChainMomentum n) :
    chainZeroPad p ((n : ℤ)+1) = 0 := by
  have h : ¬ (0 < (n : ℤ)+1 ∧ (n : ℤ)+1 ≤ (n : ℤ)) := by omega
  unfold chainZeroPad
  rw [dif_neg h]

theorem chainZeroPad_site {n : ℕ} (p : ChainMomentum n) (i : Fin n) :
    chainZeroPad p ((i.val : ℤ)+1) = p i := by
  have h : 0 < (i.val : ℤ)+1 ∧ (i.val : ℤ)+1 ≤ (n : ℤ) := by omega
  unfold chainZeroPad
  rw [dif_pos h]
  have hi : (⟨((i.val : ℤ)+1-1).toNat, by omega⟩ : Fin n) = i := by
    apply Fin.ext
    simp
  exact congrArg (fun j : Fin n => p j) hi

/-- Explicit incidence coordinate vector. Its sum telescopes to zero. -/
def chainIncidenceCoordinates {n : ℕ} (p : ChainMomentum n) : ChainStretch n := by
  let r : EuclideanSpace ℂ (Fin (n+1)) := WithLp.toLp 2
    (fun j => chainZeroPad p (j.val : ℤ) - chainZeroPad p ((j.val : ℤ)+1))
  refine ⟨r, ?_⟩
  change (∑ j : Fin (n+1), (chainZeroPad p (j.val : ℤ) -
    chainZeroPad p ((j.val : ℤ)+1))) = 0
  rw [Finset.sum_sub_distrib]
  have hL : (∑ j : Fin (n+1), chainZeroPad p (j.val : ℤ)) = ∑ i : Fin n, p i := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Nat.cast_zero, chainZeroPad_left, zero_add, Fin.val_succ, Nat.cast_succ]
    exact Finset.sum_congr rfl (fun i _ => chainZeroPad_site p i)
  have hR : (∑ j : Fin (n+1), chainZeroPad p ((j.val : ℤ)+1)) = ∑ i : Fin n, p i := by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_last, Fin.val_castSucc, chainZeroPad_right, add_zero]
    exact Finset.sum_congr rfl (fun i _ => chainZeroPad_site p i)
  rw [hL, hR, sub_self]

theorem chainIncidenceCoordinates_apply {n : ℕ} (p : ChainMomentum n)
    (j : Fin (n+1)) : (chainIncidenceCoordinates p).val j =
      chainZeroPad p (j.val : ℤ) - chainZeroPad p ((j.val : ℤ)+1) := rfl

/-- Discrete summation by parts in the physical energy inner product. -/
theorem chainIncidenceCoordinates_inner {n : ℕ} (r : ChainStretch n)
    (p : ChainMomentum n) :
    inner ℂ r (chainIncidenceCoordinates p) = inner ℂ (chainGradient n r) p := by
  rw [Submodule.coe_inner, PiLp.inner_apply, PiLp.inner_apply]
  simp only [chainIncidenceCoordinates_apply, chainGradient_apply,
    inner_sub_right, inner_sub_left, Finset.sum_sub_distrib]
  have hL : (∑ j : Fin (n+1), inner ℂ (r.val j) (chainZeroPad p (j.val : ℤ))) =
      ∑ i : Fin n, inner ℂ (r.val i.succ) (p i) := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Nat.cast_zero, chainZeroPad_left, inner_zero_right, zero_add,
      Fin.val_succ, Nat.cast_succ]
    exact Finset.sum_congr rfl (fun i _ => by rw [chainZeroPad_site])
  have hR : (∑ j : Fin (n+1), inner ℂ (r.val j) (chainZeroPad p ((j.val : ℤ)+1))) =
      ∑ i : Fin n, inner ℂ (r.val i.castSucc) (p i) := by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_last, Fin.val_castSucc, chainZeroPad_right, inner_zero_right, add_zero]
    exact Finset.sum_congr rfl (fun i _ => by rw [chainZeroPad_site])
  rw [hL, hR]

theorem chainIncidence_eq_coordinates {n : ℕ} (p : ChainMomentum n) :
    chainIncidence n p = chainIncidenceCoordinates p := by
  apply ext_inner_left ℂ
  intro r
  calc
    inner ℂ r (chainIncidence n p) = inner ℂ (chainGradient n r) p :=
      ContinuousLinearMap.adjoint_inner_right (chainGradient n) r p
    _ = _ := (chainIncidenceCoordinates_inner r p).symm

/-- Exact coordinate realization of the Laplacian in the manuscript. -/
theorem chainIncidence_laplacian {n : ℕ} (p : ChainMomentum n) (i : Fin n) :
    ((chainIncidence n).adjoint (chainIncidence n p)) i =
      scalarDirichletLaplacian (chainZeroPad p) ((i.val : ℤ)+1) := by
  rw [chainIncidence_adjoint, chainGradient_apply, chainIncidence_eq_coordinates]
  simp only [chainIncidenceCoordinates_apply, Fin.val_succ, Fin.val_castSucc,
    Nat.cast_succ, scalarDirichletLaplacian]
  rw [show (i.val : ℤ)+1-1 = (i.val : ℤ) by omega]
  ring

end
end PC631
