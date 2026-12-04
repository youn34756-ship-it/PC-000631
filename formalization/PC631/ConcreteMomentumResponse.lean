import PC631.ConcreteLaplacian
import PC631.MatchedBlockResponse
import PC631.IntegratedGramian

/-!
# Physical momentum resolvent in the finite fixed-end chain

Use the actual matched-friction generator on the zero-sum energy
space. The projected response to one momentum site satisfies the
scalar Dirichlet recurrence, so uniqueness identifies it with the
explicit Green function. The zero-frequency case is handled directly.
The chain has n+1 momentum sites and Dirichlet length n+2.
-/

open NormedSpace InnerProductSpace
open scoped ComplexInnerProductSpace

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 2000
set_option backward.isDefEq.respectTransparency false

namespace PC631
noncomputable section

def concreteMomentumResponse (n : ℕ) (w : ℝ) (b : ChainMomentum (n+1)) :
    ChainMomentum (n+1) :=
  (WithLp.ofLp (matchedBlockResponse (chainIncidence (n+1)) w b)).2

theorem concreteMomentumResponse_recurrence (n : ℕ) (w : ℝ)
    (j : Fin (n+1)) (k : ℤ) (hk : 0 < k) (hk' : k < ((n+2 : ℕ) : ℤ)) :
    let p := chainZeroPad (concreteMomentumResponse n w (EuclideanSpace.single j 1))
    ((matchedZ w)^2 + 2*matchedA w)*p k -
      matchedA w*p (k-1) - matchedA w*p (k+1) =
        if k = ((j.val : ℤ)+1) then matchedZ w else 0 := by
  dsimp only
  let b : ChainMomentum (n+1) := EuclideanSpace.single j 1
  let p := concreteMomentumResponse n w b
  let i : Fin (n+1) := ⟨(k-1).toNat, by omega⟩
  have hik : (i.val : ℤ)+1 = k := by dsimp [i]; omega
  have h := matchedBlockResponse_momentum (chainIncidence (n+1))
    (chainIncidence_bijective (n+1)) w b
  change (matchedZ w)^2 • p + matchedA w •
    (chainIncidence (n+1)).adjoint (chainIncidence (n+1) p) = matchedZ w • b at h
  have hi := congrArg (fun v : ChainMomentum (n+1) => v i) h
  change (matchedZ w)^2*p i + matchedA w*
    ((chainIncidence (n+1)).adjoint (chainIncidence (n+1) p)) i = matchedZ w*b i at hi
  rw [chainIncidence_laplacian] at hi
  have hpad := chainZeroPad_site p i
  rw [hik] at hpad hi
  rw [← hpad] at hi
  have he : i = j ↔ k = ((j.val : ℤ)+1) := by
    constructor
    · intro hij
      rw [← hik, hij]
    · intro hkj
      apply Fin.ext
      omega
  have hb : b i = if i = j then (1:ℂ) else 0 := by
    exact PiLp.single_apply 2 j 1 i
  rw [hb, if_congr he (fun _ => rfl) (fun _ => rfl)] at hi
  change ((matchedZ w)^2+2*matchedA w)*chainZeroPad p k -
    matchedA w*chainZeroPad p (k-1) - matchedA w*chainZeroPad p (k+1) =
    if k = (j.val : ℤ)+1 then matchedZ w else 0
  calc
    _ = (matchedZ w)^2*chainZeroPad p k +
        matchedA w*scalarDirichletLaplacian (chainZeroPad p) k := by
      unfold scalarDirichletLaplacian
      ring
    _ = matchedZ w*(if k = (j.val : ℤ)+1 then (1:ℂ) else 0) := hi
    _ = _ := by split_ifs <;> simp

/-- The actual momentum matrix entry equals the scalar Green function
at every real frequency. No transfer equality is an input hypothesis. -/
theorem concreteMomentumResponse_eq_green (n : ℕ) (w : ℝ)
    (i j : Fin (n+1)) :
    concreteMomentumResponse n w (EuclideanSpace.single j 1) i =
      matchedMomentumTransfer w ((n+2 : ℕ) : ℤ)
        ((i.val : ℤ)+1) ((j.val : ℤ)+1) := by
  by_cases hw : w = 0
  · subst w
    have h := matchedBlockResponse_momentum_zero (chainIncidence (n+1))
      (chainIncidence_bijective (n+1)) (EuclideanSpace.single j 1)
    change concreteMomentumResponse n 0 (EuclideanSpace.single j 1) = 0 at h
    rw [h]
    simp [matchedMomentumTransfer, matchedZ]
  · let p := concreteMomentumResponse n w (EuclideanSpace.single j 1)
    have hEnd : chainZeroPad p ((n+2 : ℕ) : ℤ) = 0 := by
      have h := chainZeroPad_right p
      convert h using 1 <;> push_cast <;> ring
    have hrec (k : ℤ) (hk : 0 < k) (hk' : k < ((n+2 : ℕ) : ℤ)) :
        ((matchedZ w)^2+2*matchedA w)*chainZeroPad p k -
        matchedA w*chainZeroPad p (k-1) - matchedA w*chainZeroPad p (k+1) =
          if k = ((j.val+1 : ℕ) : ℤ) then matchedZ w else 0 := by
      simpa only [Nat.cast_succ] using concreteMomentumResponse_recurrence n w j k hk hk'
    have h := matchedMomentum_unique w (n+2) (j.val+1) (chainZeroPad p)
      hw (by omega) (by omega) (chainZeroPad_left p) hEnd hrec
      (i.val+1) (by omega)
    simpa only [Nat.cast_succ, chainZeroPad_site] using h

def chainMomentumSite (n : ℕ) (i : Fin (n+1)) : ChainEnergySpace (n+1) :=
  WithLp.toLp 2 (0, EuclideanSpace.single i 1)

/-- Physical site-to-site frequency response, stated in the same
channel functional used to measure the actual integrated Gramian. -/
theorem concreteSite_transfer (n : ℕ) (w : ℝ) (i j : Fin (n+1)) :
    channelFunctional (chainMomentumSite n i) (chainMomentumSite n j)
      (causalResolvent (concreteMatchedGenerator (n+1)) w) =
        matchedMomentumTransfer w ((n+2 : ℕ) : ℤ)
          ((i.val : ℤ)+1) ((j.val : ℤ)+1) := by
  rw [channelFunctional_apply, WithLp.prod_inner_apply]
  change inner ℂ (0 : ChainStretch (n+1)) _ +
    inner ℂ (EuclideanSpace.single i (1 : ℂ))
      (concreteMomentumResponse n w (EuclideanSpace.single j 1)) = _
  rw [inner_zero_left, zero_add, EuclideanSpace.inner_single_left]
  simpa using concreteMomentumResponse_eq_green n w i j

end
end PC631
