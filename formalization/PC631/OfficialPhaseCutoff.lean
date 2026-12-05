import PC631.OfficialPhaseMoments

/-! Smooth cutoffs on the exact official phase space. The cutoff uses
the sum of the squares of all position and momentum coordinates, so it
is exactly invariant under the momentum exchange jumps. -/

open MeasureTheory Set Filter
open scoped Topology BigOperators ContDiff

namespace PC631
noncomputable section

def officialPhaseSquare {N : ℕ} (z : Official.PhaseSpace N) : ℝ :=
  (∑ i,z.1 i^2)+(∑ i,z.2 i^2)

theorem officialPhaseSquare_nonneg {N : ℕ} (z : Official.PhaseSpace N) :
    0≤officialPhaseSquare z := by
  unfold officialPhaseSquare
  exact add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem officialPhaseSquare_smooth (N : ℕ) :
    ContDiff ℝ ∞ (@officialPhaseSquare N) := by
  unfold officialPhaseSquare
  fun_prop

theorem officialPhaseSquare_swap {N : ℕ} (z : Official.PhaseSpace N)
    (j : Fin (N-1)) :
    officialPhaseSquare (z.1,Official.swapAdjMomenta N j z.2)=officialPhaseSquare z := by
  unfold officialPhaseSquare Official.swapAdjMomenta
  dsimp only [Function.comp_apply]
  rw [Equiv.sum_comp _ (fun i : Fin N => z.2 i^2)]

theorem officialPhaseSquare_norm_bound {N : ℕ} (hN : 0<N)
    (z : Official.PhaseSpace N) : ‖z‖^2≤officialPhaseSquare z := by
  letI : Nonempty (Fin N) := ⟨⟨0,hN⟩⟩
  obtain ⟨i,hi⟩ := (IsGreatest.pi_norm z.1).1
  obtain ⟨j,hj⟩ := (IsGreatest.pi_norm z.2).1
  change ‖z.1 i‖ = ‖z.1‖ at hi
  change ‖z.2 j‖ = ‖z.2‖ at hj
  have hqi : ‖z.1‖^2=(z.1 i)^2 := by
    rw [← hi,Real.norm_eq_abs,sq_abs]
  have hpj : ‖z.2‖^2=(z.2 j)^2 := by
    rw [← hj,Real.norm_eq_abs,sq_abs]
  have hqa : (z.1 i)^2≤∑ k : Fin N,(z.1 k)^2 :=
    Finset.single_le_sum (fun k _ => sq_nonneg _) (Finset.mem_univ i)
  have hpa : (z.2 j)^2≤∑ k : Fin N,(z.2 k)^2 :=
    Finset.single_le_sum (fun k _ => sq_nonneg _) (Finset.mem_univ j)
  change (max ‖z.1‖ ‖z.2‖)^2≤_
  rw [max_def]
  split_ifs
  · rw [hpj]
    exact hpa.trans (le_add_of_nonneg_left (Finset.sum_nonneg (fun k _ => sq_nonneg _)))
  · rw [hqi]
    exact hqa.trans (le_add_of_nonneg_right (Finset.sum_nonneg (fun k _ => sq_nonneg _)))

def officialScalarBump : ContDiffBump (0:ℝ) :=
  ⟨1,2,by norm_num,by norm_num⟩

def officialPhaseCutoff {N : ℕ} (R : ℝ) (z : Official.PhaseSpace N) : ℝ :=
  officialScalarBump (officialPhaseSquare z/R^2)

theorem officialPhaseCutoff_smooth (N : ℕ) (R : ℝ) :
    ContDiff ℝ ∞ (@officialPhaseCutoff N R) := by
  exact officialScalarBump.contDiff.comp ((officialPhaseSquare_smooth N).div_const _)

theorem officialPhaseCutoff_nonneg {N : ℕ} (R : ℝ) (z : Official.PhaseSpace N) :
    0≤officialPhaseCutoff R z := officialScalarBump.nonneg

theorem officialPhaseCutoff_le_one {N : ℕ} (R : ℝ) (z : Official.PhaseSpace N) :
    officialPhaseCutoff R z≤1 := officialScalarBump.le_one

theorem officialPhaseCutoff_swap {N : ℕ} (R : ℝ) (z : Official.PhaseSpace N)
    (j : Fin (N-1)) :
    officialPhaseCutoff R (z.1,Official.swapAdjMomenta N j z.2)=officialPhaseCutoff R z := by
  unfold officialPhaseCutoff
  rw [officialPhaseSquare_swap]

theorem officialPhaseCutoff_one {N : ℕ} (R : ℝ) (hR : 0<R)
    (z : Official.PhaseSpace N) (hz : officialPhaseSquare z≤R^2) :
    officialPhaseCutoff R z=1 := by
  apply officialScalarBump.one_of_mem_closedBall
  rw [Metric.mem_closedBall,Real.dist_eq,sub_zero,abs_of_nonneg
    (div_nonneg (officialPhaseSquare_nonneg z) (sq_nonneg R))]
  change officialPhaseSquare z/R^2≤1
  exact (div_le_one (sq_pos_of_pos hR)).2 hz

theorem officialPhaseCutoff_zero {N : ℕ} (R : ℝ) (hR : 0<R)
    (z : Official.PhaseSpace N) (hz : 2*R^2≤officialPhaseSquare z) :
    officialPhaseCutoff R z=0 := by
  apply officialScalarBump.zero_of_le_dist
  rw [Real.dist_eq,sub_zero,abs_of_nonneg
    (div_nonneg (officialPhaseSquare_nonneg z) (sq_nonneg R))]
  change (2:ℝ)≤officialPhaseSquare z/R^2
  exact (le_div_iff₀ (sq_pos_of_pos hR)).2 hz

theorem officialPhaseCutoff_compactSupport (N : ℕ) (hN : 0<N)
    (R : ℝ) (hR : 0<R) :
    HasCompactSupport (@officialPhaseCutoff N R) := by
  apply HasCompactSupport.intro (isCompact_closedBall (0:Official.PhaseSpace N) (2*R))
  intro z hz
  have hd : 2*R<‖z‖ := by
    simpa only [Metric.mem_closedBall,dist_zero_right,not_le] using hz
  apply officialPhaseCutoff_zero R hR z
  have he := pow_le_pow_left₀ (show 0≤2*R by positivity) hd.le 2
  have h := officialPhaseSquare_norm_bound hN z
  nlinarith [sq_nonneg R]

theorem officialPhaseCutoff_local_one {N : ℕ} (z : Official.PhaseSpace N) :
    ∀ᶠ n : ℕ in atTop, (officialPhaseCutoff ((n:ℝ)+1)) =ᶠ[𝓝 z] (fun _ => 1) := by
  obtain ⟨m,hm⟩ := exists_nat_gt (officialPhaseSquare z)
  filter_upwards [eventually_ge_atTop m] with n hn
  have hr : 0<(n:ℝ)+1 := by positivity
  have hn' : (m:ℝ)≤n := by exact_mod_cast hn
  have hlt : officialPhaseSquare z<((n:ℝ)+1)^2 := by
    nlinarith [sq_nonneg (n:ℝ),Nat.cast_nonneg (α := ℝ) n]
  have hmem : {w : Official.PhaseSpace N | officialPhaseSquare w<((n:ℝ)+1)^2}∈𝓝 z :=
    (officialPhaseSquare_smooth N).continuous.continuousAt.eventually
      (Iio_mem_nhds hlt)
  filter_upwards [hmem] with w hw
  exact officialPhaseCutoff_one _ hr w hw.le

end
end PC631
