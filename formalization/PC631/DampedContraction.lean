import Mathlib

/-!
# Strict dissipative contraction

The deterministic damped-chain argument uses the energy dissipation
inequality and observability of the position variables through the
momentum equation. We prove this general contraction criterion here,
including the uniform operator-norm step via compactness. The original
boundary-only damping requires higher-order observability and is not
covered by the two-observation special case.
-/

open Filter Set NormedSpace
open scoped Topology RealInnerProductSpace

namespace PC631
noncomputable section

variable {E V S : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup S] [NormedSpace ℝ S]

def dampedFlow (F : E →L[ℝ] E) (x : E) (t : ℝ) : E :=
  NormedSpace.exp (t • F) x

theorem dampedFlow_zero (F : E →L[ℝ] E) (x : E) :
    dampedFlow F x 0 = x := by
  simp [dampedFlow, NormedSpace.exp_zero]

theorem dampedFlow_deriv (F : E →L[ℝ] E) (x : E) (t : ℝ) :
    HasDerivAt (dampedFlow F x) (F (dampedFlow F x t)) t := by
  have h := (hasDerivAt_exp_smul_const' F t).clm_apply
    (hasDerivAt_const t x)
  change HasDerivAt (fun s : ℝ => NormedSpace.exp (s • F) x)
    (F (NormedSpace.exp (t • F) x)) t
  simpa using h

/-- A dissipative trajectory cannot preserve a nonzero initial norm
over a unit interval if two observations determine the state. -/
theorem dissipative_flow_strict (F : E →L[ℝ] E) (D : E →L[ℝ] V)
    (henergy : ∀ y : E, 2 * inner ℝ y (F y) ≤ -‖D y‖ ^ 2)
    (hobs : ∀ y : E, D y = 0 → D (F y) = 0 → y = 0)
    (x : E) (hx : x ≠ 0) :
    ‖dampedFlow F x 1‖ < ‖x‖ := by
  let u := dampedFlow F x
  let e : ℝ → ℝ := fun t => ‖u t‖ ^ 2
  have h0 : u 0 = x := dampedFlow_zero F x
  have he (t : ℝ) : HasDerivAt e (2 * inner ℝ (u t) (F (u t))) t :=
    (dampedFlow_deriv F x t).norm_sq
  have hanti : Antitone e := by
    apply antitone_of_deriv_nonpos (fun t => (he t).differentiableAt)
    intro t
    rw [(he t).deriv]
    exact (henergy (u t)).trans (neg_nonpos.mpr (sq_nonneg _))
  by_contra hnot
  have hge : ‖x‖ ≤ ‖u 1‖ := le_of_not_gt hnot
  have hrev : e 0 ≤ e 1 := by
    change ‖u 0‖ ^ 2 ≤ ‖u 1‖ ^ 2
    rw [h0]
    gcongr
  have hconst (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : e t = e 0 :=
    le_antisymm (hanti ht.1) (hrev.trans (hanti ht.2))
  have hlocal (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      e =ᶠ[𝓝 t] fun _ => e 0 := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    exact hconst s ⟨hs.1.le, hs.2.le⟩
  have hD (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : D (u t) = 0 := by
    have hzero : HasDerivAt e 0 t :=
      (hasDerivAt_const t (e 0)).congr_of_eventuallyEq (hlocal t ht)
    have he0 := (he t).unique hzero
    have hd := henergy (u t)
    rw [he0] at hd
    by_contra hne
    have hp : 0 < ‖D (u t)‖ := norm_pos_iff.mpr hne
    nlinarith [mul_pos hp hp]
  let m : ℝ := 1 / 2
  have hm : m ∈ Ioo (0 : ℝ) 1 := by
    constructor <;> norm_num [m]
  have hDloc : (fun t => D (u t)) =ᶠ[𝓝 m] fun _ => (0 : V) := by
    filter_upwards [Ioo_mem_nhds hm.1 hm.2] with s hs
    exact hD s hs
  have hDder : HasDerivAt (fun t => D (u t)) (D (F (u m))) m := by
    simpa using (hasDerivAt_const m D).clm_apply (dampedFlow_deriv F x m)
  have hDz : HasDerivAt (fun t => D (u t)) 0 m :=
    (hasDerivAt_const m (0 : V)).congr_of_eventuallyEq hDloc
  have huz : u m = 0 := hobs (u m) (hD m hm) (hDder.unique hDz)
  have hnorm := hconst m ⟨hm.1.le, hm.2.le⟩
  change ‖u m‖ ^ 2 = ‖u 0‖ ^ 2 at hnorm
  rw [huz, h0, norm_zero] at hnorm
  have hp : 0 < ‖x‖ := norm_pos_iff.mpr hx
  nlinarith [mul_pos hp hp]

/-- Normalize a nonzero vector without making any nontriviality
assumption on the ambient space. -/
theorem inverse_norm_smul_unit (x : E) (hx : ‖x‖ ≠ 0) :
    ‖‖x‖⁻¹ • x‖ = 1 := by
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (norm_nonneg x)]
  exact inv_mul_cancel₀ hx

/-- Pointwise strict energy loss becomes uniform strict contraction
in a finite-dimensional Hilbert space. -/
theorem dissipative_exp_strict_contraction [FiniteDimensional ℝ E]
    (F : E →L[ℝ] E) (D : E →L[ℝ] V)
    (henergy : ∀ y : E, 2 * inner ℝ y (F y) ≤ -‖D y‖ ^ 2)
    (hobs : ∀ y : E, D y = 0 → D (F y) = 0 → y = 0) :
    ‖NormedSpace.exp F‖ < 1 := by
  let U : E →L[ℝ] E := NormedSpace.exp F
  have hpoint (x : E) (hx : x ≠ 0) : ‖U x‖ < ‖x‖ := by
    simpa [U, dampedFlow] using dissipative_flow_strict F D henergy hobs x hx
  have hb : (Metric.closedBall (0 : E) 1).Nonempty :=
    ⟨0, by simp⟩
  obtain ⟨z, hz, hmax⟩ := (isCompact_closedBall (0 : E) 1).exists_isMaxOn
    hb U.continuous.norm.continuousOn
  have hz1 : ‖z‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
  have hzlt : ‖U z‖ < 1 := by
    by_cases hz0 : z = 0
    · simp [hz0]
    · exact (hpoint z hz0).trans_le hz1
  have hup : ‖U‖ ≤ ‖U z‖ := by
    apply U.opNorm_le_bound' (norm_nonneg _)
    intro x hx
    let y : E := ‖x‖⁻¹ • x
    have hy1 : ‖y‖ = 1 := inverse_norm_smul_unit x hx
    have hy : y ∈ Metric.closedBall (0 : E) 1 := by
      simp [Metric.mem_closedBall, dist_eq_norm, hy1]
    have hle : ‖U y‖ ≤ ‖U z‖ := hmax hy
    have hyU : ‖U y‖ = ‖x‖⁻¹ * ‖U x‖ := by
      simp [y, norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg x)]
    rw [hyU] at hle
    calc
      ‖U x‖ = ‖x‖ * (‖x‖⁻¹ * ‖U x‖) := by field_simp
      _ ≤ ‖x‖ * ‖U z‖ := mul_le_mul_of_nonneg_left hle (norm_nonneg x)
      _ = ‖U z‖ * ‖x‖ := mul_comm _ _
  exact hup.trans_lt hzlt

/-- In the two-block chain the momentum equation is
p' = -C q - B p. If C is injective, vanishing momentum and its first
derivative force both position and momentum to vanish. -/
theorem block_momentum_observable (F : E →L[ℝ] E)
    (Q : E →L[ℝ] S) (P : E →L[ℝ] V)
    (C : S →L[ℝ] V) (B : V →L[ℝ] V)
    (hC : Function.Injective C)
    (hjoint : ∀ x : E, Q x = 0 → P x = 0 → x = 0)
    (hblock : ∀ x : E, P (F x) = -C (Q x) - B (P x)) :
    ∀ x : E, P x = 0 → P (F x) = 0 → x = 0 := by
  intro x hp hpf
  have hc := hblock x
  rw [hp, hpf, map_zero, sub_zero] at hc
  have hq : C (Q x) = 0 := by
    have h := congrArg Neg.neg hc
    simpa using h.symm
  apply hjoint x _ hp
  apply hC
  simpa using hq

/-- Strict contraction criterion for the actual block geometry needed
in the deterministic damped-chain Gramian construction. The damping
inequality and block identities must still be proved for the specific
HCME matrices on the physical stretch subspace. -/
theorem block_damped_exp_contraction [FiniteDimensional ℝ E]
    (F : E →L[ℝ] E) (Q : E →L[ℝ] S) (P : E →L[ℝ] V)
    (C : S →L[ℝ] V) (B : V →L[ℝ] V)
    (henergy : ∀ y : E, 2 * inner ℝ y (F y) ≤ -‖P y‖ ^ 2)
    (hC : Function.Injective C)
    (hjoint : ∀ x : E, Q x = 0 → P x = 0 → x = 0)
    (hblock : ∀ x : E, P (F x) = -C (Q x) - B (P x)) :
    ‖NormedSpace.exp F‖ < 1 :=
  dissipative_exp_strict_contraction F P henergy
    (block_momentum_observable F Q P C B hC hjoint hblock)

end
end PC631
