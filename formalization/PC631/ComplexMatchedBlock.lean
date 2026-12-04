import PC631.DampedContraction

/-!
# Complex matched-friction block dynamics

The complex Hilbert-space exponential is strictly contractive under
dissipation and two-observation injectivity. We then construct the
energy-coordinate operator with blocks C, -C†, -C†C and prove its
strict contraction for every bijective incidence map C.

The finite-chain coordinate incidence and its resolvent identification
remain to be instantiated. This is not an asymptotic theorem.
-/

open Filter Set NormedSpace InnerProductSpace
open scoped Topology ComplexInnerProductSpace

namespace PC631
noncomputable section

section ComplexFlow
variable {E V : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup V] [NormedSpace ℂ V]

def complexDampedFlow (F : E →L[ℂ] E) (x : E) (t : ℝ) : E :=
  NormedSpace.exp (t • F) x

theorem complexDampedFlow_zero (F : E →L[ℂ] E) (x : E) :
    complexDampedFlow F x 0 = x := by
  simp [complexDampedFlow, NormedSpace.exp_zero]

theorem complexDampedFlow_deriv (F : E →L[ℂ] E) (x : E) (t : ℝ) :
    HasDerivAt (complexDampedFlow F x) (F (complexDampedFlow F x t)) t := by
  let L := (ContinuousLinearMap.apply ℂ E x).restrictScalars ℝ
  exact L.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const' F t)

/-- A dissipative trajectory cannot preserve a nonzero initial norm
over a unit interval if two observations determine the state. -/
theorem complex_dissipative_flow_strict (F : E →L[ℂ] E) (D : E →L[ℂ] V)
    (henergy : ∀ y : E, 2 * (inner ℂ y (F y)).re ≤ -‖D y‖ ^ 2)
    (hobs : ∀ y : E, D y = 0 → D (F y) = 0 → y = 0)
    (x : E) (hx : x ≠ 0) :
    ‖complexDampedFlow F x 1‖ < ‖x‖ := by
  letI : InnerProductSpace ℝ E := InnerProductSpace.rclikeToReal ℂ E
  let u := complexDampedFlow F x
  let e : ℝ → ℝ := fun t => ‖u t‖ ^ 2
  have h0 : u 0 = x := complexDampedFlow_zero F x
  have he (t : ℝ) : HasDerivAt e (2 * (inner ℂ (u t) (F (u t))).re) t :=
    (complexDampedFlow_deriv F x t).norm_sq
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
    exact (D.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt m (complexDampedFlow_deriv F x m)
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
theorem complex_inverse_norm_smul_unit (x : E) (hx : ‖x‖ ≠ 0) :
    ‖‖x‖⁻¹ • x‖ = 1 := by
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (norm_nonneg x)]
  exact inv_mul_cancel₀ hx

/-- Pointwise strict energy loss becomes uniform strict contraction
in a finite-dimensional Hilbert space. -/
theorem complex_dissipative_exp_strict_contraction [FiniteDimensional ℂ E]
    (F : E →L[ℂ] E) (D : E →L[ℂ] V)
    (henergy : ∀ y : E, 2 * (inner ℂ y (F y)).re ≤ -‖D y‖ ^ 2)
    (hobs : ∀ y : E, D y = 0 → D (F y) = 0 → y = 0) :
    ‖NormedSpace.exp F‖ < 1 := by
  let U : E →L[ℂ] E := NormedSpace.exp F
  have hpoint (x : E) (hx : x ≠ 0) : ‖U x‖ < ‖x‖ := by
    simpa [U, complexDampedFlow] using complex_dissipative_flow_strict F D henergy hobs x hx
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
    have hy1 : ‖y‖ = 1 := complex_inverse_norm_smul_unit x hx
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


end ComplexFlow

section MatchedBlock
variable {S V : Type*}
  [NormedAddCommGroup S] [InnerProductSpace ℂ S] [CompleteSpace S]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

/-- The deterministic matched-friction generator on the Hilbert
direct sum of stretch and momentum coordinates. -/
def matchedBlockGenerator (C : V →L[ℂ] S) :
    WithLp 2 (S × V) →L[ℂ] WithLp 2 (S × V) :=
  let Q := WithLp.fstL 2 ℂ S V
  let P := WithLp.sndL 2 ℂ S V
  (WithLp.prodContinuousLinearEquiv 2 ℂ S V).symm.toContinuousLinearMap.comp
    ((C.comp P).prod (-(C.adjoint.comp Q) - C.adjoint.comp (C.comp P)))

theorem matchedBlockGenerator_fst (C : V →L[ℂ] S) (x : WithLp 2 (S × V)) :
    (WithLp.ofLp (matchedBlockGenerator C x)).1 = C (WithLp.ofLp x).2 := rfl

theorem matchedBlockGenerator_snd (C : V →L[ℂ] S) (x : WithLp 2 (S × V)) :
    (WithLp.ofLp (matchedBlockGenerator C x)).2 =
      -C.adjoint (WithLp.ofLp x).1 - C.adjoint (C (WithLp.ofLp x).2) := rfl

/-- Exact energy dissipation, not an assumed dissipative bound. -/
theorem matchedBlock_energy (C : V →L[ℂ] S) (x : WithLp 2 (S × V)) :
    (inner ℂ x (matchedBlockGenerator C x)).re =
      -‖C (WithLp.ofLp x).2‖^2 := by
  rw [WithLp.prod_inner_apply, matchedBlockGenerator_fst, matchedBlockGenerator_snd]
  let q := (WithLp.ofLp x).1
  let p := (WithLp.ofLp x).2
  change (inner ℂ q (C p) + inner ℂ p (-C.adjoint q - C.adjoint (C p))).re =
    -‖C p‖^2
  simp only [inner_sub_right, inner_neg_right, ContinuousLinearMap.adjoint_inner_right,
    Complex.add_re, Complex.sub_re, Complex.neg_re]
  have hs : (inner ℂ q (C p)).re = (inner ℂ (C p) q).re :=
    inner_re_symm (𝕜 := ℂ) q (C p)
  have hn : (inner ℂ (C p) (C p)).re = ‖C p‖^2 :=
    inner_self_eq_norm_sq (𝕜 := ℂ) (C p)
  rw [hs, hn]
  ring

/-- Bijectivity of the incidence map implies observability by the
dissipative momentum channels and their first derivative. -/
theorem matchedBlock_observable (C : V →L[ℂ] S) (hC : Function.Bijective C)
    (x : WithLp 2 (S × V)) (hp : C (WithLp.ofLp x).2 = 0)
    (hfp : C (WithLp.ofLp (matchedBlockGenerator C x)).2 = 0) : x = 0 := by
  have hp0 : (WithLp.ofLp x).2 = 0 := hC.1 (by simpa using hp)
  have hfp0 : (WithLp.ofLp (matchedBlockGenerator C x)).2 = 0 :=
    hC.1 (by simpa using hfp)
  rw [matchedBlockGenerator_snd, hp0, map_zero, map_zero, sub_zero] at hfp0
  have hq0' : C.adjoint (WithLp.ofLp x).1 = 0 := neg_eq_zero.mp hfp0
  obtain ⟨v, hv⟩ := hC.2 (WithLp.ofLp x).1
  have hinner : inner ℂ (WithLp.ofLp x).1 (WithLp.ofLp x).1 = 0 := by
    calc
      _ = inner ℂ (WithLp.ofLp x).1 (C v) := by rw [hv]
      _ = inner ℂ (C.adjoint (WithLp.ofLp x).1) v :=
        (ContinuousLinearMap.adjoint_inner_left C v _).symm
      _ = 0 := by rw [hq0', inner_zero_left]
  have hq0 : (WithLp.ofLp x).1 = 0 := inner_self_eq_zero.mp hinner
  apply (WithLp.equiv 2 (S × V)).injective
  exact Prod.ext hq0 hp0

/-- Strict contraction of the actual constructed two-block operator
for every bijective incidence map. -/
theorem matchedBlock_exp_contraction [FiniteDimensional ℂ S] [FiniteDimensional ℂ V]
    (C : V →L[ℂ] S) (hC : Function.Bijective C) :
    ‖NormedSpace.exp (matchedBlockGenerator C)‖ < 1 := by
  let D := C.comp (WithLp.sndL 2 ℂ S V)
  apply complex_dissipative_exp_strict_contraction (matchedBlockGenerator C) D
  · intro x
    rw [matchedBlock_energy]
    change 2 * (-‖C (WithLp.ofLp x).2‖^2) ≤ -‖C (WithLp.ofLp x).2‖^2
    nlinarith [sq_nonneg ‖C (WithLp.ofLp x).2‖]
  · intro x hp hfp
    exact matchedBlock_observable C hC x hp hfp

end MatchedBlock
end
end PC631
