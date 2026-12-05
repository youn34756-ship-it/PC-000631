import PC631.OfficialGeneratorLocality

/-!
Actual cutoff derivative estimates. The one-dimensional slice is exactly
the scalar bump evaluated at (sum of all other coordinate squares+t²)/R².
The support of the derivatives is essential: bounding the drift term
without it would incorrectly require moments above order four.
-/

open MeasureTheory Set Filter
open scoped Topology BigOperators ContDiff

namespace PC631
noncomputable section

def pc631Bump : ℝ → ℝ := officialScalarBump

theorem pc631Bump_smooth : ContDiff ℝ ∞ pc631Bump :=
  officialScalarBump.contDiff

theorem pc631Bump_deriv_smooth : ContDiff ℝ ∞ (deriv pc631Bump) :=
  (contDiff_infty_iff_deriv.mp pc631Bump_smooth).2

theorem pc631Bump_derivs_zero_outside (t : ℝ) (ht : 2 < |t|) :
    deriv pc631Bump t = 0 ∧ deriv (deriv pc631Bump) t = 0 := by
  have he : pc631Bump =ᶠ[𝓝 t] (fun _ : ℝ => 0) := by
    filter_upwards [continuous_abs.continuousAt.eventually (Ioi_mem_nhds ht)] with s hs
    apply officialScalarBump.zero_of_le_dist
    simpa [officialScalarBump, Real.dist_eq] using (show 2 ≤ |s| from le_of_lt hs)
  constructor
  · simpa only [deriv_const] using he.deriv_eq
  · simpa only [deriv_const',deriv_const] using he.deriv.deriv_eq

/-- A single finite constant bounds both derivatives, independently of
the phase dimension and of the cutoff radius. -/
theorem pc631Bump_derivative_bound :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ,
      |deriv pc631Bump t| ≤ M ∧ |deriv (deriv pc631Bump) t| ≤ M := by
  have h1 : Continuous (deriv pc631Bump) := pc631Bump_deriv_smooth.continuous
  have h2 : Continuous (deriv (deriv pc631Bump)) :=
    (contDiff_infty_iff_deriv.mp pc631Bump_deriv_smooth).2.continuous
  let g : ℝ → ℝ := fun t => |deriv pc631Bump t| + |deriv (deriv pc631Bump) t|
  have hg : Continuous g := h1.abs.add h2.abs
  obtain ⟨t, ht, hm⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc (-2 : ℝ) 2).Nonempty from ⟨0, by norm_num⟩) hg.continuousOn
  refine ⟨g t, by dsimp [g]; positivity, ?_⟩
  intro x
  by_cases hx : |x| ≤ 2
  · have hx' : x ∈ Icc (-2 : ℝ) 2 := abs_le.mp hx
    have h := hm hx'
    change |deriv pc631Bump x| + |deriv (deriv pc631Bump) x| ≤ g t at h
    exact ⟨le_trans (le_add_of_nonneg_right (abs_nonneg _)) h,
      le_trans (le_add_of_nonneg_left (abs_nonneg _)) h⟩
  · obtain ⟨h1, h2⟩ := pc631Bump_derivs_zero_outside x (lt_of_not_ge hx)
    rw [h1,h2,abs_zero]
    exact ⟨by dsimp [g]; positivity, by dsimp [g]; positivity⟩

def pc631BumpSlice (a R : ℝ) : ℝ → ℝ :=
  fun t => pc631Bump ((a+t^2)/R^2)

theorem pc631BumpInner_deriv (a R t : ℝ) :
    HasDerivAt (fun s : ℝ => (a+s^2)/R^2) (2*t/R^2) t := by
  convert ((hasDerivAt_const t a).add ((hasDerivAt_id' t).pow 2)).div_const (R^2) using 1
  · funext s
    simp [id,Pi.add_apply,Pi.pow_apply] <;> ring
  · simp [id] <;> ring

theorem pc631BumpSlice_deriv (a R t : ℝ) :
    deriv (pc631BumpSlice a R) t =
      deriv pc631Bump ((a+t^2)/R^2)*(2*t/R^2) := by
  have h := ((contDiff_infty_iff_deriv.mp pc631Bump_smooth).1
    ((a+t^2)/R^2)).hasDerivAt
  exact (h.comp t (pc631BumpInner_deriv a R t)).deriv

theorem pc631BumpSlice_deriv2 (a R t : ℝ) :
    deriv (deriv (pc631BumpSlice a R)) t =
      deriv (deriv pc631Bump) ((a+t^2)/R^2)*(2*t/R^2)^2 +
        deriv pc631Bump ((a+t^2)/R^2)*(2/R^2) := by
  have hfun : deriv (pc631BumpSlice a R) =
      fun s => deriv pc631Bump ((a+s^2)/R^2)*(2*s/R^2) :=
    funext (pc631BumpSlice_deriv a R)
  rw [hfun]
  have h := ((contDiff_infty_iff_deriv.mp pc631Bump_deriv_smooth).1
    ((a+t^2)/R^2)).hasDerivAt.comp t (pc631BumpInner_deriv a R t)
  have hlin : HasDerivAt (fun s : ℝ => 2*s/R^2) (2/R^2) t := by
    convert (((hasDerivAt_id' t).const_mul (2:ℝ)).div_const (R^2)) using 1
    · funext s
      simp [id] <;> ring
  have hd := (h.mul hlin).deriv
  have he : (deriv pc631Bump ∘ fun s : ℝ => (a+s^2)/R^2) * (fun s => 2*s/R^2) =
      (fun s => deriv pc631Bump ((a+s^2)/R^2)*(2*s/R^2)) := by
    funext s
    rfl
  rw [he] at hd
  rw [hd]
  simp only [Function.comp_apply]
  ring

theorem pc631BumpSlice_uniform_bounds (M a R t w : ℝ)
    (hM : 0 ≤ M)
    (hbound : ∀ s : ℝ, |deriv pc631Bump s| ≤ M ∧
      |deriv (deriv pc631Bump) s| ≤ M)
    (ha : 0 ≤ a) (hR : 1 ≤ R) (hw : 0 ≤ w) (hw2 : w^2 ≤ a+t^2) :
    |deriv (pc631BumpSlice a R) t| ≤ 3*M ∧
      w* |deriv (pc631BumpSlice a R) t| ≤ 4*M ∧
      |deriv (deriv (pc631BumpSlice a R)) t| ≤ 11*M := by
  have hR2 : 0 < R^2 := by positivity
  have hR2ge : 1 ≤ R^2 := by nlinarith
  let u := (a+t^2)/R^2
  have hu0 : 0 ≤ u := div_nonneg (by positivity) hR2.le
  rw [pc631BumpSlice_deriv, pc631BumpSlice_deriv2]
  change |deriv pc631Bump u*(2*t/R^2)| ≤ 3*M ∧
    w* |deriv pc631Bump u*(2*t/R^2)| ≤ 4*M ∧
    |deriv (deriv pc631Bump) u*(2*t/R^2)^2 +
      deriv pc631Bump u*(2/R^2)| ≤ 11*M
  by_cases hu : u ≤ 2
  · have hS : a+t^2 ≤ 2*R^2 := (div_le_iff₀ hR2).mp hu
    have ht : t^2 ≤ 2*R^2 := by linarith
    have hW : w^2 ≤ 2*R^2 := hw2.trans hS
    have hab : |2*t/R^2| ≤ 3 := by
      rw [abs_div,abs_of_nonneg hR2.le,abs_mul,abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ))]
      apply (div_le_iff₀ hR2).2
      nlinarith [sq_nonneg (|t|-1),sq_abs t]
    have hwb : w* |2*t/R^2| ≤ 4 := by
      rw [abs_div,abs_of_nonneg hR2.le,abs_mul,abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ)),
        ← mul_div_assoc]
      apply (div_le_iff₀ hR2).2
      nlinarith [sq_nonneg (w-|t|),sq_abs t]
    have hc : |2/R^2| ≤ 2 := by
      rw [abs_of_nonneg (by positivity)]
      exact (div_le_iff₀ hR2).2 (by linarith)
    have hsq : |2*t/R^2| ^ 2 ≤ 9 := by
      nlinarith [sq_nonneg (|2*t/R^2|-3),mul_nonneg (abs_nonneg (2*t/R^2)) (sub_nonneg.mpr hab)]
    obtain ⟨h1,h2⟩ := hbound u
    constructor
    · rw [abs_mul]
      simpa only [mul_comm M 3] using mul_le_mul h1 hab (abs_nonneg _) hM
    constructor
    · rw [abs_mul,show w*(|deriv pc631Bump u| * |2*t/R^2|) =
        |deriv pc631Bump u| * (w* |2*t/R^2|) by ring]
      calc
        _ ≤ M*4 := mul_le_mul h1 hwb (mul_nonneg hw (abs_nonneg _)) hM
        _ = 4*M := by ring
    · calc
        _ ≤ |deriv (deriv pc631Bump) u*(2*t/R^2)^2| +
              |deriv pc631Bump u*(2/R^2)| := abs_add_le _ _
        _ = |deriv (deriv pc631Bump) u| * |2*t/R^2| ^ 2 +
              |deriv pc631Bump u| * |2/R^2| := by rw [abs_mul,abs_mul,abs_pow]
        _ ≤ M*9 + M*2 := add_le_add
          (mul_le_mul h2 hsq (sq_nonneg _) hM)
          (mul_le_mul h1 hc (abs_nonneg _) hM)
        _ = 11*M := by ring
  · have hu' : 2 < |u| := by rw [abs_of_nonneg hu0]; exact lt_of_not_ge hu
    obtain ⟨h1,h2⟩ := pc631Bump_derivs_zero_outside u hu'
    rw [h1,h2]
    simp only [zero_mul,add_zero,abs_zero,mul_zero]
    exact ⟨by positivity,by positivity,by positivity⟩

/-- Exact decomposition of the squared phase norm along a coordinate slice. -/
theorem pc631_sum_update_sq {N : ℕ} (p : Fin N → ℝ) (k : Fin N) (t : ℝ) :
    (∑ i, (Function.update p k t) i^2) =
      (∑ i ∈ Finset.univ.erase k, p i^2)+t^2 := by
  calc
    _ = (∑ i ∈ Finset.univ.erase k, (Function.update p k t) i^2) +
        (Function.update p k t) k^2 :=
      (Finset.sum_erase_add _ _ (Finset.mem_univ k)).symm
    _ = _ := by
      rw [Function.update_self]
      congr 1
      apply Finset.sum_congr rfl
      intro i hi
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]

def pc631QSliceBase {N : ℕ} (z : Official.PhaseSpace N) (k : Fin N) : ℝ :=
  (∑ i ∈ Finset.univ.erase k,z.1 i^2)+(∑ i,z.2 i^2)

def pc631PSliceBase {N : ℕ} (z : Official.PhaseSpace N) (k : Fin N) : ℝ :=
  (∑ i,z.1 i^2)+(∑ i ∈ Finset.univ.erase k,z.2 i^2)

theorem pc631QSliceBase_nonneg {N : ℕ} (z : Official.PhaseSpace N) (k : Fin N) :
    0 ≤ pc631QSliceBase z k := by
  unfold pc631QSliceBase
  positivity

theorem pc631PSliceBase_nonneg {N : ℕ} (z : Official.PhaseSpace N) (k : Fin N) :
    0 ≤ pc631PSliceBase z k := by
  unfold pc631PSliceBase
  positivity

theorem pc631QSlice_square {N : ℕ} (z : Official.PhaseSpace N) (k : Fin N) (t : ℝ) :
    officialPhaseSquare (Function.update z.1 k t,z.2) = pc631QSliceBase z k+t^2 := by
  unfold officialPhaseSquare pc631QSliceBase
  dsimp only
  rw [pc631_sum_update_sq] <;> ring

theorem pc631PSlice_square {N : ℕ} (z : Official.PhaseSpace N) (k : Fin N) (t : ℝ) :
    officialPhaseSquare (z.1,Function.update z.2 k t) = pc631PSliceBase z k+t^2 := by
  unfold officialPhaseSquare pc631PSliceBase
  dsimp only
  rw [pc631_sum_update_sq] <;> ring

theorem pc631QSlice_eq {N : ℕ} (z : Official.PhaseSpace N) (k : Fin N) (R : ℝ) :
    (fun t => officialPhaseCutoff R (Function.update z.1 k t,z.2)) =
      pc631BumpSlice (pc631QSliceBase z k) R := by
  funext t
  unfold officialPhaseCutoff pc631BumpSlice pc631Bump
  rw [pc631QSlice_square]

theorem pc631PSlice_eq {N : ℕ} (z : Official.PhaseSpace N) (k : Fin N) (R : ℝ) :
    (fun t => officialPhaseCutoff R (z.1,Function.update z.2 k t)) =
      pc631BumpSlice (pc631PSliceBase z k) R := by
  funext t
  unfold officialPhaseCutoff pc631BumpSlice pc631Bump
  rw [pc631PSlice_square]

/-- Radius-independent bounds on the exact partial derivatives of the
actual phase cutoff, including the weighted first derivatives needed by
the linear drift. -/
theorem official_cutoff_partial_bounds (N : ℕ) (hN : 0 < N) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (R : ℝ), 1 ≤ R →
      ∀ (z : Official.PhaseSpace N) (k : Fin N),
        |Official.partialQ k (officialPhaseCutoff R) z| ≤ 3*M ∧
        ‖z‖* |Official.partialQ k (officialPhaseCutoff R) z| ≤ 4*M ∧
        |Official.partialP k (officialPhaseCutoff R) z| ≤ 3*M ∧
        ‖z‖* |Official.partialP k (officialPhaseCutoff R) z| ≤ 4*M ∧
        |Official.partialPP k (officialPhaseCutoff R) z| ≤ 11*M := by
  obtain ⟨M,hM,hb⟩ := pc631Bump_derivative_bound
  refine ⟨M,hM,?_⟩
  intro R hR z k
  have hq : ‖z‖^2 ≤ pc631QSliceBase z k+(z.1 k)^2 := by
    have h := pc631QSlice_square z k (z.1 k)
    rw [Function.update_eq_self] at h
    exact (officialPhaseSquare_norm_bound hN z).trans_eq h
  have hp : ‖z‖^2 ≤ pc631PSliceBase z k+(z.2 k)^2 := by
    have h := pc631PSlice_square z k (z.2 k)
    rw [Function.update_eq_self] at h
    exact (officialPhaseSquare_norm_bound hN z).trans_eq h
  obtain ⟨hq1,hq2,_⟩ := pc631BumpSlice_uniform_bounds M (pc631QSliceBase z k) R (z.1 k) ‖z‖
    hM hb (pc631QSliceBase_nonneg z k) hR (norm_nonneg _) hq
  obtain ⟨hp1,hp2,hpp⟩ := pc631BumpSlice_uniform_bounds M (pc631PSliceBase z k) R (z.2 k) ‖z‖
    hM hb (pc631PSliceBase_nonneg z k) hR (norm_nonneg _) hp
  unfold Official.partialQ Official.partialP Official.partialPP
  rw [pc631QSlice_eq,pc631PSlice_eq]
  exact ⟨hq1,hq2,hp1,hp2,hpp⟩

end
end PC631
