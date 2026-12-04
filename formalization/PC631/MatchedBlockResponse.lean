import PC631.ComplexMatchedBlock
import PC631.CausalResolvent

/-!
# Exact matched-block causal resolvent

Apply the already proved two-sided causal resolvent to a pure momentum
source. Projecting its defining equation gives the two physical block
equations. Eliminate the stretch variable by applying C†, without
dividing by the frequency. In particular zero frequency has zero
momentum response. This module is independent of the concrete
coordinate-subspace elaboration and uses the verified strict
contraction theorem.
-/

open NormedSpace InnerProductSpace
open scoped ComplexInnerProductSpace

namespace PC631
noncomputable section

variable {S V : Type*}
  [NormedAddCommGroup S] [InnerProductSpace ℂ S] [CompleteSpace S]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [FiniteDimensional ℂ S] [FiniteDimensional ℂ V]
  [Nontrivial (WithLp 2 (S × V))]

def matchedBlockResponse (C : V →L[ℂ] S) (w : ℝ) (b : V) :
    WithLp 2 (S × V) :=
  causalResolvent (matchedBlockGenerator C) w (WithLp.toLp 2 (0,b))

/-- The time-integrated causal inverse, applied to a pure momentum
source, satisfies the exact two-block equation. -/
theorem matchedBlockResponse_equations (C : V →L[ℂ] S)
    (hC : Function.Bijective C) (w : ℝ) (b : V) :
    let x := matchedBlockResponse C w b
    let q := (WithLp.ofLp x).1
    let p := (WithLp.ofLp x).2
    matchedZ w • q = C p ∧
      matchedZ w • p + C.adjoint q + C.adjoint (C p) = b := by
  dsimp only
  let E := WithLp 2 (S × V)
  let F := matchedBlockGenerator C
  let u : E := WithLp.toLp 2 (0,b)
  let x := matchedBlockResponse C w b
  let z := matchedZ w
  have hc : ‖NormedSpace.exp F‖ < 1 := matchedBlock_exp_contraction C hC
  have h := (causalResolvent_two_sided F w hc).1
  have hx := congrArg (fun A : E →L[ℂ] E => A u) h
  change (algebraMap ℂ (E →L[ℂ] E) z-F) x = u at hx
  rw [Algebra.algebraMap_eq_smul_one] at hx
  change z • x - F x = u at hx
  have hq := congrArg (fun y : E => (WithLp.ofLp y).1) hx
  have hp := congrArg (fun y : E => (WithLp.ofLp y).2) hx
  change z • (WithLp.ofLp x).1 - (WithLp.ofLp (F x)).1 = 0 at hq
  change z • (WithLp.ofLp x).2 - (WithLp.ofLp (F x)).2 = b at hp
  change z • (WithLp.ofLp x).1 - (WithLp.ofLp (matchedBlockGenerator C x)).1 = 0 at hq
  change z • (WithLp.ofLp x).2 - (WithLp.ofLp (matchedBlockGenerator C x)).2 = b at hp
  rw [matchedBlockGenerator_fst] at hq
  rw [matchedBlockGenerator_snd] at hp
  constructor
  · exact sub_eq_zero.mp hq
  · change z • (WithLp.ofLp x).2 + C.adjoint (WithLp.ofLp x).1 +
      C.adjoint (C (WithLp.ofLp x).2) = b
    calc
      _ = z • (WithLp.ofLp x).2 -
          (-C.adjoint (WithLp.ofLp x).1 - C.adjoint (C (WithLp.ofLp x).2)) := by abel
      _ = b := hp

/-- Eliminating the stretch block gives the momentum equation
z² p+(1+z) C†C p=z b, also at zero frequency. -/
theorem matchedBlockResponse_momentum (C : V →L[ℂ] S)
    (hC : Function.Bijective C) (w : ℝ) (b : V) :
    let p := (WithLp.ofLp (matchedBlockResponse C w b)).2
    (matchedZ w)^2 • p + matchedA w • C.adjoint (C p) = matchedZ w • b := by
  dsimp only
  let x := matchedBlockResponse C w b
  let q := (WithLp.ofLp x).1
  let p := (WithLp.ofLp x).2
  let z := matchedZ w
  obtain ⟨hq,hp⟩ := matchedBlockResponse_equations C hC w b
  change z • q = C p at hq
  change z • p + C.adjoint q + C.adjoint (C p) = b at hp
  have hq' := congrArg (fun s : S => C.adjoint s) hq
  rw [map_smul] at hq'
  change z^2 • p + (1+z) • C.adjoint (C p) = z • b
  calc
    _ = (z*z) • p + C.adjoint (C p) + z • C.adjoint (C p) := by
      rw [pow_two, add_smul, one_smul, add_assoc]
    _ = z • (z • p + C.adjoint q + C.adjoint (C p)) := by
      rw [smul_add, smul_add, smul_smul, hq']
    _ = z • b := congrArg (fun v : V => z • v) hp

/-- No spurious zero-frequency pole is introduced by elimination. -/
theorem matchedBlockResponse_momentum_zero (C : V →L[ℂ] S)
    (hC : Function.Bijective C) (b : V) :
    (WithLp.ofLp (matchedBlockResponse C 0 b)).2 = 0 := by
  have h := (matchedBlockResponse_equations C hC 0 b).1
  have hz : matchedZ 0 = 0 := by simp [matchedZ]
  rw [hz, zero_smul] at h
  apply hC.1
  rw [← h, map_zero]

end
end PC631
