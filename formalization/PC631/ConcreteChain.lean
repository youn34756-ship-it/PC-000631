import PC631.ComplexMatchedBlock

/-!
# Concrete zero-sum stretch space of the fixed-end chain

The complex stretch coordinates lie in the actual zero-sum subspace
of the N+1-dimensional Euclidean energy space. The adjacent-difference
map onto N momentum coordinates is bijective: its kernel consists of
constants, and a primitive of any momentum vector can be centered
without changing its differences. Its adjoint is the signed incidence
map used in the matched-friction generator.
-/

open scoped BigOperators ComplexInnerProductSpace
open InnerProductSpace NormedSpace

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 2000
set_option backward.isDefEq.respectTransparency false

namespace PC631
noncomputable section

section AbstractAdjoints

variable {S V : Type*}
  [NormedAddCommGroup S] [InnerProductSpace ℂ S] [CompleteSpace S]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [FiniteDimensional ℂ S] [FiniteDimensional ℂ V]

/-- Isolate the adjoint argument from the coordinate subspace's instance
search. The adjoint of a bijection is again a bijection. -/
theorem adjoint_bijective_of_bijective (A : S →L[ℂ] V)
    (hA : Function.Bijective A) : Function.Bijective A.adjoint := by
  have hi : Function.Injective A.adjoint := by
    intro p q he
    have hz : A.adjoint (p-q) = 0 := by rw [map_sub, he, sub_self]
    obtain ⟨r, hr⟩ := hA.2 (p-q)
    have hinner : inner ℂ (p-q) (p-q) = 0 := by
      calc
        _ = inner ℂ (p-q) (A r) := by rw [hr]
        _ = inner ℂ (A.adjoint (p-q)) r :=
          (ContinuousLinearMap.adjoint_inner_left A r (p-q)).symm
        _ = 0 := by rw [hz, inner_zero_left]
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hinner)
  let e : S ≃ₗ[ℂ] V := LinearEquiv.ofBijective A.toLinearMap hA
  have hd : Module.finrank ℂ V = Module.finrank ℂ S := e.finrank_eq.symm
  exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd
    (f := A.adjoint.toLinearMap)).mp hi⟩

end AbstractAdjoints

abbrev ChainMomentum (n : ℕ) := EuclideanSpace ℂ (Fin n)

-- Cache the canonical instances at the named coordinate type, rather
-- than repeatedly reconstructing PiLp's topology during elaboration.
instance (priority := 1100) chainMomentumNormed (n : ℕ) : NormedAddCommGroup (ChainMomentum n) :=
  inferInstanceAs (NormedAddCommGroup (EuclideanSpace ℂ (Fin n)))

instance (priority := 1100) chainMomentumInner (n : ℕ) : InnerProductSpace ℂ (ChainMomentum n) :=
  inferInstanceAs (InnerProductSpace ℂ (EuclideanSpace ℂ (Fin n)))

instance (priority := 1100) chainMomentumComplete (n : ℕ) : CompleteSpace (ChainMomentum n) :=
  FiniteDimensional.complete ℂ (ChainMomentum n)

def chainStretchSpace (n : ℕ) : Submodule ℂ (EuclideanSpace ℂ (Fin (n+1))) where
  carrier := {r | ∑ j, r j = 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    change (∑ j, x j) = 0 at hx
    change (∑ j, y j) = 0 at hy
    change (∑ j, (x j + y j)) = 0
    rw [Finset.sum_add_distrib, hx, hy, add_zero]
  smul_mem' := by
    intro a x hx
    change (∑ j, x j) = 0 at hx
    change (∑ j, a * x j) = 0
    rw [← Finset.mul_sum, hx, mul_zero]

abbrev ChainStretch (n : ℕ) := ↥(chainStretchSpace n)

instance (priority := 1100) chainStretchNormed (n : ℕ) : NormedAddCommGroup (ChainStretch n) :=
  inferInstanceAs (NormedAddCommGroup ↥(chainStretchSpace n))

instance (priority := 1100) chainStretchInner (n : ℕ) : InnerProductSpace ℂ (ChainStretch n) :=
  Submodule.innerProductSpace (chainStretchSpace n)

instance (priority := 1100) chainStretchComplete (n : ℕ) : CompleteSpace (ChainStretch n) :=
  FiniteDimensional.complete ℂ (ChainStretch n)

theorem chainStretch_sum_zero {n : ℕ} (r : ChainStretch n) :
    ∑ j, r.val j = 0 := r.property

def chainGradientLinear (n : ℕ) : ChainStretch n →ₗ[ℂ] ChainMomentum n where
  toFun r := WithLp.toLp 2 (fun i => r.val i.succ - r.val i.castSucc)
  map_add' r s := by
    apply PiLp.ext
    intro i
    change (r.val i.succ + s.val i.succ) -
      (r.val i.castSucc + s.val i.castSucc) =
        (r.val i.succ - r.val i.castSucc) + (s.val i.succ - s.val i.castSucc)
    ring
  map_smul' a r := by
    apply PiLp.ext
    intro i
    change a * r.val i.succ - a * r.val i.castSucc =
      a * (r.val i.succ - r.val i.castSucc)
    ring

def chainGradient (n : ℕ) : ChainStretch n →L[ℂ] ChainMomentum n :=
  (chainGradientLinear n).toContinuousLinearMap

theorem chainGradient_apply {n : ℕ} (r : ChainStretch n) (i : Fin n) :
    chainGradient n r i = r.val i.succ - r.val i.castSucc := rfl

theorem chainGradient_zero_kernel {n : ℕ} (r : ChainStretch n)
    (h : chainGradient n r = 0) : r = 0 := by
  have hd (i : Fin n) : r.val i.succ = r.val i.castSucc := by
    have he := congrArg (fun p : ChainMomentum n => p i) h
    change r.val i.succ - r.val i.castSucc = 0 at he
    exact sub_eq_zero.mp he
  have hc (j : Fin (n+1)) : r.val j = r.val 0 := by
    induction j using Fin.induction with
    | zero => rfl
    | succ i hi => exact (hd i).trans hi
  have ht : (∑ j : Fin (n+1), r.val j) = ((n+1 : ℕ) : ℂ) * r.val 0 := by
    calc
      _ = ∑ _j : Fin (n+1), r.val 0 := Finset.sum_congr rfl (fun j _ => hc j)
      _ = _ := by simp [nsmul_eq_mul]
  rw [chainStretch_sum_zero r] at ht
  have hn : ((n+1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hz : r.val 0 = 0 := (mul_eq_zero.mp ht.symm).resolve_left hn
  apply Subtype.ext
  apply PiLp.ext
  intro j
  exact (hc j).trans hz

theorem chainGradient_injective (n : ℕ) : Function.Injective (chainGradient n) := by
  intro r s hrs
  apply sub_eq_zero.mp
  apply chainGradient_zero_kernel
  rw [map_sub, hrs, sub_self]

/-- Center the discrete primitive of an arbitrary prescribed momentum
vector. This proves surjectivity without a dimension assumption. -/
theorem chainGradient_surjective (n : ℕ) : Function.Surjective (chainGradient n) := by
  intro p
  let pad : ℕ → ℂ := fun k => if h : k < n then p ⟨k,h⟩ else 0
  let raw : Fin (n+1) → ℂ := fun j => ∑ k ∈ Finset.range j.val, pad k
  let avg : ℂ := (∑ j, raw j) / ((n+1 : ℕ) : ℂ)
  have hn : ((n+1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hcenter : (∑ j, (raw j - avg)) = 0 := by
    rw [Finset.sum_sub_distrib]
    have hconst : (∑ _j : Fin (n+1), avg) = ((n+1 : ℕ) : ℂ) * avg := by
      simp [nsmul_eq_mul]
    rw [hconst]
    dsimp [avg]
    rw [mul_div_cancel₀ _ hn, sub_self]
  let r : ChainStretch n := ⟨WithLp.toLp 2 (fun j => raw j - avg), hcenter⟩
  refine ⟨r, ?_⟩
  apply PiLp.ext
  intro i
  rw [chainGradient_apply]
  change (raw i.succ - avg) - (raw i.castSucc - avg) = p i
  have hr : raw i.succ = raw i.castSucc + p i := by
    change (∑ k ∈ Finset.range (i.val+1), pad k) =
      (∑ k ∈ Finset.range i.val, pad k) + p i
    rw [Finset.sum_range_succ]
    simp [pad, i.isLt]
  rw [hr]
  ring

theorem chainGradient_bijective (n : ℕ) : Function.Bijective (chainGradient n) :=
  ⟨chainGradient_injective n, chainGradient_surjective n⟩

-- Subsequent arguments depend only on the submodule structure, not its carrier formula.
attribute [local irreducible] chainGradient

/-- Choosing the overall sign of the incidence map as in the block
generator, its adjoint is the concrete discrete gradient. -/
def chainIncidence (n : ℕ) : ChainMomentum n →L[ℂ] ChainStretch n :=
  ContinuousLinearMap.adjoint (𝕜 := ℂ) (E := ChainStretch n)
    (F := ChainMomentum n) (chainGradient n)

theorem chainIncidence_adjoint (n : ℕ) :
    ContinuousLinearMap.adjoint (𝕜 := ℂ) (E := ChainMomentum n)
      (F := ChainStretch n) (chainIncidence n) = chainGradient n := by
  unfold chainIncidence
  exact ContinuousLinearMap.adjoint_adjoint (𝕜 := ℂ)
    (E := ChainStretch n) (F := ChainMomentum n) (chainGradient n)

theorem chainIncidence_bijective (n : ℕ) : Function.Bijective (chainIncidence n) :=
  adjoint_bijective_of_bijective (S := ChainStretch n) (V := ChainMomentum n)
    (chainGradient n) (chainGradient_bijective n)

theorem chainIncidence_injective (n : ℕ) : Function.Injective (chainIncidence n) :=
  (chainIncidence_bijective n).1

abbrev ChainEnergySpace (n : ℕ) := WithLp 2 (ChainStretch n × ChainMomentum n)

instance (priority := 1100) chainEnergyNormed (n : ℕ) : NormedAddCommGroup (ChainEnergySpace n) :=
  inferInstanceAs (NormedAddCommGroup (WithLp 2 (ChainStretch n × ChainMomentum n)))

instance (priority := 1100) chainEnergyInner (n : ℕ) : InnerProductSpace ℂ (ChainEnergySpace n) :=
  inferInstanceAs (InnerProductSpace ℂ (WithLp 2 (ChainStretch n × ChainMomentum n)))

instance (priority := 1100) chainEnergyComplete (n : ℕ) : CompleteSpace (ChainEnergySpace n) :=
  FiniteDimensional.complete ℂ (ChainEnergySpace n)

def concreteMatchedGenerator (n : ℕ) : ChainEnergySpace n →L[ℂ] ChainEnergySpace n :=
  matchedBlockGenerator (S := ChainStretch n) (V := ChainMomentum n) (chainIncidence n)

/-- The finite-chain generator is strictly contractive on its actual
energy space, with no remaining abstract injectivity assumption. -/
theorem concreteMatchedGenerator_exp_contraction (n : ℕ) :
    ‖NormedSpace.exp (concreteMatchedGenerator n)‖ < 1 :=
  matchedBlock_exp_contraction (S := ChainStretch n) (V := ChainMomentum n)
    (chainIncidence n) (chainIncidence_bijective n)

end
end PC631
