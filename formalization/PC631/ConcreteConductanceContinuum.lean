import PC631.MatchedContinuum

/-!
# Actual physical floor-grid continuum conductance

The scalar image theorem is instantiated at a=floor(N*x),
b=floor(N*y), ell=N+1 for the concrete matched-friction chain.
The finite physical Gramian identity supplies the exact conductance.
-/

open Filter Set
open scoped Topology

namespace PC631
noncomputable section

def conductanceFloor (N : ℕ) (x : ℝ) : ℕ := Nat.floor ((N:ℝ)*x)

theorem conductanceFloor_ratio (x : ℝ) (hx : 0 ≤ x) :
    Tendsto (fun N : ℕ => (conductanceFloor N x:ℝ)/(N:ℝ)) atTop (𝓝 x) := by
  have hbound : ∀ᶠ N : ℕ in atTop,
      ‖(conductanceFloor N x:ℝ)/(N:ℝ)-x‖ ≤ 1/(N:ℝ) := by
    filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
    have hNR : 0 < (N:ℝ) := by exact_mod_cast hN
    have he : (conductanceFloor N x:ℝ)/(N:ℝ)-x =
      ((conductanceFloor N x:ℝ)-(N:ℝ)*x)/(N:ℝ) := by field_simp
    rw [Real.norm_eq_abs, he, abs_div, abs_of_pos hNR]
    exact div_le_div_of_nonneg_right
      (Nat.abs_floor_sub_le (mul_nonneg (Nat.cast_nonneg N) hx)) hNR.le
  have hz : Tendsto (fun N : ℕ => 1/(N:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop matchedScale_nat_tendsto
  have h := (squeeze_zero_norm' hbound hz).add
    (tendsto_const_nhds (x := x))
  simpa only [sub_add_cancel, zero_add] using h

theorem conductanceFloor_le (N : ℕ) (x : ℝ) (hx : x ≤ 1) :
    conductanceFloor N x ≤ N := by
  unfold conductanceFloor
  apply Nat.floor_le_of_le
  have h := mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg N : 0 ≤ (N:ℝ))
  simpa using h

theorem conductanceFloor_mono (N : ℕ) {x y : ℝ} (h : x ≤ y) :
    conductanceFloor N x ≤ conductanceFloor N y := by
  unfold conductanceFloor
  exact Nat.floor_mono (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg N))

theorem conductanceFloor_difference_ratio (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) :
    Tendsto (fun N : ℕ => ((conductanceFloor N y-conductanceFloor N x:ℕ):ℝ)/(N:ℝ))
      atTop (𝓝 (y-x)) := by
  have h := (conductanceFloor_ratio y (hx.trans hxy)).sub (conductanceFloor_ratio x hx)
  convert h using 1
  funext N
  rw [Nat.cast_sub (conductanceFloor_mono N hxy),sub_div]

theorem conductanceFloor_eventually_lt (x y : ℝ) (hx : 0 ≤ x) (hxy : x < y) :
    ∀ᶠ N : ℕ in atTop, conductanceFloor N x < conductanceFloor N y := by
  have h := (conductanceFloor_difference_ratio x y hx hxy.le).eventually
    (Ioi_mem_nhds (sub_pos.mpr hxy))
  filter_upwards [h,eventually_gt_atTop (0:ℕ)] with N hn hN
  have hNR : 0 < (N:ℝ) := by exact_mod_cast hN
  have hp : 0 < ((conductanceFloor N y-conductanceFloor N x:ℕ):ℝ) :=
    (div_pos_iff_of_pos_right hNR).1 hn
  have hp' : 0 < conductanceFloor N y-conductanceFloor N x := by exact_mod_cast hp
  omega

theorem conductanceEll_ratio :
    Tendsto (fun N : ℕ => ((N+1:ℕ):ℝ)/(N:ℝ)) atTop (𝓝 1) := by
  have hz : Tendsto (fun N : ℕ => 1/(N:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop matchedScale_nat_tendsto
  have h := (tendsto_const_nhds (x := (1:ℝ))).add hz
  have he : (fun N : ℕ => 1+1/(N:ℝ)) =ᶠ[atTop]
      (fun N : ℕ => ((N+1:ℕ):ℝ)/(N:ℝ)) := by
    filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
    have hNR : 0 < (N:ℝ) := by exact_mod_cast hN
    push_cast
    field_simp
  exact Tendsto.congr' he (by simpa using h)

theorem conductanceLeftImage_ratio (x : ℝ) (hx : 0 ≤ x) :
    Tendsto (fun N : ℕ => ((2*conductanceFloor N x+1:ℕ):ℝ)/(N:ℝ))
      atTop (𝓝 (2*x)) := by
  have hz : Tendsto (fun N : ℕ => 1/(N:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop matchedScale_nat_tendsto
  have h := ((conductanceFloor_ratio x hx).const_mul 2).add hz
  convert h using 1
  · funext N
    push_cast
    ring
  · ring

theorem conductanceRightImage_ratio (y : ℝ) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    Tendsto (fun N : ℕ => ((2*(N+1-conductanceFloor N y)-1:ℕ):ℝ)/(N:ℝ))
      atTop (𝓝 (2*(1-y))) := by
  have hz : Tendsto (fun N : ℕ => 1/(N:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop matchedScale_nat_tendsto
  have h := (((tendsto_const_nhds (x := (1:ℝ))).sub
    (conductanceFloor_ratio y hy0)).const_mul 2).add hz
  have he : (fun N : ℕ => 2*(1-(conductanceFloor N y:ℝ)/(N:ℝ))+1/(N:ℝ)) =ᶠ[atTop]
      (fun N : ℕ => ((2*(N+1-conductanceFloor N y)-1:ℕ):ℝ)/(N:ℝ)) := by
    filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
    have hNR : 0 < (N:ℝ) := by exact_mod_cast hN
    have hb := conductanceFloor_le N y hy1
    rw [Nat.cast_sub (by omega),Nat.cast_mul,Nat.cast_sub (by omega)]
    push_cast
    field_simp <;> ring
  exact Tendsto.congr' he (by simpa using h)

/-- The actual physical weighted Gramian conductance has the
infinite reflected-image continuum limit at every ordered distinct
interior pair off the exceptional reflection line. -/
theorem concretePhysicalConductance_continuum (x y : ℝ)
    (hx : 0 < x) (hxy : x < y) (hy : y < 1) (hne : x+y ≠ 1) :
    Tendsto (fun N : ℕ => (N:ℝ)^2*Real.sqrt (N:ℝ)*
      concretePhysicalConductance (N-1) (conductanceFloor N x) (conductanceFloor N y))
      atTop (𝓝 (matchedContinuumImageKernel x y)) := by
  let ell : ℕ → ℕ := fun N => N+1
  let d : ℕ → ℕ := fun N => conductanceFloor N y-conductanceFloor N x
  let m : ℕ → ℕ := fun N => 2*conductanceFloor N x+1
  let n : ℕ → ℕ := fun N => 2*(N+1-conductanceFloor N y)-1
  have hy0 : 0 ≤ y := hx.le.trans hxy.le
  have hde : ∀ᶠ N in atTop, d N ≤ ell N := by
    filter_upwards [] with N
    have h := conductanceFloor_le N y hy.le
    dsimp [d,ell]
    omega
  have h := matchedScalarContinuum_limit ell d m n x y hx hxy hy hne hde
    conductanceEll_ratio
    (conductanceFloor_difference_ratio x y hx.le hxy.le)
    (conductanceLeftImage_ratio x hx.le)
    (conductanceRightImage_ratio y hy0 hy.le)
  apply Tendsto.congr' _ h
  filter_upwards [eventually_gt_atTop (0:ℕ),
    conductanceFloor_eventually_lt x y hx.le hxy] with N hN hab
  have hb := conductanceFloor_le N y hy.le
  have hN' : N-1+1=N := by omega
  have hN'' : N-1+2=N+1 := by omega
  have he := concretePhysicalConductance_scaled_integral N (N-1)
    (conductanceFloor N x) (conductanceFloor N y) hN hab (by omega)
  rw [hN''] at he
  exact he.symm

end
end PC631
