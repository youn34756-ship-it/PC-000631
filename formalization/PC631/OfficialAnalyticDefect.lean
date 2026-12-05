import PC631.OfficialTarget

/-!
# Refutation of the exact formal statement: analytic test-function defect

The pinned Mathlib interprets ContDiff ℝ ⊤ as analytic regularity
(omega), not merely infinitely differentiable regularity (infty).
On a connected noncompact phase space, analytic compactly supported
functions vanish identically. Thus the original stationary-measure
predicate admits Dirac measures. This is a defect of the supplied formal
statement, NOT a refutation of the intended physical conjecture with
all smooth compactly supported tests. No original definition is changed.
-/

open MeasureTheory Set Filter
open scoped Topology BigOperators ContDiff

namespace PC631
noncomputable section

theorem official_analytic_compact_zero (N : ℕ) (hN : 0 < N)
    (f : Official.PhaseSpace N → ℝ)
    (hf : ContDiff ℝ ⊤ f) (hs : HasCompactSupport f) :
    f = 0 := by
  letI : Nonempty (Fin N) := ⟨⟨0,hN⟩⟩
  have ha : AnalyticOnNhd ℝ f (univ : Set (Official.PhaseSpace N)) :=
    hf.analyticOnNhd
  obtain ⟨r,hr⟩ :=
    (Metric.isBounded_iff_subset_ball (0 : Official.PhaseSpace N)).1 hs.isBounded
  let z : Official.PhaseSpace N := (fun _ => |r|+1,0)
  have hz : z ∉ tsupport f := by
    intro hz'
    have hb := hr hz'
    rw [Metric.mem_ball,dist_zero_right] at hb
    have hn : ‖z.1‖ ≤ ‖z‖ := (norm_prod_le_iff.mp (le_refl ‖z‖)).1
    change ‖(fun _ : Fin N => |r|+1)‖ ≤ ‖z‖ at hn
    rw [pi_norm_const,Real.norm_eq_abs,abs_of_nonneg (by positivity)] at hn
    linarith [le_abs_self r]
  have hloc : f =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.mp hz
  have he := ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    isPreconnected_univ (mem_univ z) hloc
  funext x
  exact he (mem_univ x)

theorem official_zero_generator (N : ℕ) (K lam gam TL TR : ℝ)
    (z : Official.PhaseSpace N) :
    Official.hcmeGenerator N K lam gam TL TR 0 z = 0 := by
  by_cases h : 1 ≤ N
  · simp [Official.hcmeGenerator,Official.partialQ,Official.partialP,
      Official.partialPP,h]
  · simp [Official.hcmeGenerator,Official.partialQ,Official.partialP,
      Official.partialPP,h]

theorem official_dirac_stationary (N : ℕ) (hN : 0 < N)
    (K lam gam TL TR : ℝ) (z : Official.PhaseSpace N) :
    Official.IsHCMEStationaryMeasure N K lam gam TL TR (Measure.dirac z) := by
  refine ⟨inferInstance,?_,?_⟩
  · intro f hf hs
    rw [official_analytic_compact_zero N hN f hf hs]
    simp only [official_zero_generator,integral_zero]
  · intro i hi hj
    exact integrable_dirac (by simp)

theorem official_dirac_covariance {N : ℕ} (z : Official.PhaseSpace N)
    (X Y : Official.PhaseSpace N → ℝ) :
    Official.measureCov (Measure.dirac z) X Y = 0 := by
  unfold Official.measureCov
  simp [integral_dirac]

theorem official_cos_integer_integral (m : ℤ) (hm : m ≠ 0) :
    (∫ x in (0:ℝ)..1,Real.cos ((m:ℝ)*Real.pi*x)) = 0 := by
  have hc : (m:ℝ)*Real.pi ≠ 0 :=
    mul_ne_zero (by exact_mod_cast hm) Real.pi_ne_zero
  have h := intervalIntegral.mul_integral_comp_mul_left (f := Real.cos)
    (a := (0:ℝ)) (b := 1) ((m:ℝ)*Real.pi)
  rw [mul_zero,mul_one,integral_cos,Real.sin_int_mul_pi,Real.sin_zero,sub_zero] at h
  exact (mul_eq_zero.mp h).resolve_left hc

def officialWitness : ℝ → ℝ :=
  fun x => 1-Real.cos (2*Real.pi*x)

theorem officialWitness_continuous : Continuous officialWitness := by
  unfold officialWitness
  fun_prop

theorem officialWitness_integral :
    (∫ x in (0:ℝ)..1,officialWitness x) = 1 := by
  unfold officialWitness
  have hc : Continuous (fun x : ℝ => Real.cos (2*Real.pi*x)) := by fun_prop
  rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _)]
  have h : (∫ x in (0:ℝ)..1,Real.cos (2*Real.pi*x))=0 := by
    simpa only [Int.cast_ofNat] using official_cos_integer_integral 2 (by norm_num)
  rw [h]
  norm_num

theorem officialWitness_coeff_zero (m : ℕ) (hm : 2 < m) :
    Official.neumannCosCoeff m officialWitness = 0 := by
  let a : ℝ → ℝ := fun x => Real.cos ((m:ℝ)*Real.pi*x)
  let b : ℝ → ℝ := fun x => Real.cos (((m:ℤ)-2:ℤ)*Real.pi*x)
  let d : ℝ → ℝ := fun x => Real.cos (((m:ℤ)+2:ℤ)*Real.pi*x)
  have ha : Continuous a := by dsimp [a]; fun_prop
  have hb : Continuous b := by dsimp [b]; fun_prop
  have hd : Continuous d := by dsimp [d]; fun_prop
  have hia : (∫ x in (0:ℝ)..1,a x)=0 := by
    simpa only [a,Int.cast_natCast] using
      official_cos_integer_integral (m:ℤ) (by omega)
  have hib : (∫ x in (0:ℝ)..1,b x)=0 :=
    official_cos_integer_integral ((m:ℤ)-2) (by omega)
  have hid : (∫ x in (0:ℝ)..1,d x)=0 :=
    official_cos_integer_integral ((m:ℤ)+2) (by omega)
  unfold Official.neumannCosCoeff
  have he (x : ℝ) : officialWitness x*(Real.sqrt 2*Real.cos ((m:ℝ)*Real.pi*x))=
      Real.sqrt 2*(a x-(b x+d x)/2) := by
    dsimp [officialWitness,a,b,d]
    push_cast
    rw [show ((m:ℝ)-2)*Real.pi*x=(m:ℝ)*Real.pi*x-2*Real.pi*x by ring,
      show ((m:ℝ)+2)*Real.pi*x=(m:ℝ)*Real.pi*x+2*Real.pi*x by ring,
      ← Real.two_mul_cos_mul_cos]
    ring
  have hbd : Continuous (fun x => (b x+d x)/2) := by fun_prop
  have hi : IntervalIntegrable (fun x => (b x+d x)/2) volume 0 1 :=
    hbd.intervalIntegrable _ _
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (ha.intervalIntegrable _ _) hi,
    intervalIntegral.integral_div,
    intervalIntegral.integral_add (hb.intervalIntegrable _ _) (hd.intervalIntegrable _ _),
    hia,hib,hid]
  ring

theorem officialWitness_dirichlet : Official.InDirichletH34 officialWitness := by
  refine ⟨officialWitness_continuous.continuousOn,?_,?_,?_⟩
  · simp [officialWitness]
  · simp [officialWitness,Real.cos_two_pi]
  let F : ℕ → ℝ := fun m =>
    (((m+1:ℕ):ℝ)*Real.pi)^(3/2:ℝ)*(Official.neumannCosCoeff (m+1) officialWitness)^2
  change Summable F
  apply summable_of_ne_finset_zero (s := Finset.range 2)
  intro m hm
  have h : 2 < m+1 := by
    have hn : ¬m<2 := fun hn => hm (Finset.mem_range.mpr hn)
    omega
  simp [F,officialWitness_coeff_zero _ h]

theorem official_inverse_not_zero_offdiag (G : ℝ → ℝ → ℝ)
    (hG : Official.IsInvFracKernel G)
    (hz : ∀ x y : ℝ,x∈Ioo 0 1 → y∈Ioo 0 1 → x≠y → G x y=0) :
    False := by
  let u : ℝ → ℝ := fun x => ∫ y in (0:ℝ)..1,G x y
  have h := hG.2 (fun _ => 1) continuousOn_const
  simp only [mul_one,one_mul] at h
  change Official.InDirichletH34 u ∧
    ∀ v : ℝ → ℝ,Official.InDirichletH34 v →
      Official.neumannFracForm u v=∫ x in (0:ℝ)..1,v x at h
  obtain ⟨hu,hform⟩ := h
  have hui (x : ℝ) (hx : x∈Ioo (0:ℝ) 1) : u x=0 := by
    unfold u
    rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1),
      ← restrict_Ioo_eq_restrict_Ioc]
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ))
      (s := Ioo (0:ℝ) 1) measurableSet_Ioo,
      ((volume : Measure ℝ).ae_ne x).filter_mono ae_restrict_le] with y hy hxy
    exact hz x y hx hy hxy.symm
  have hcoeff (m : ℕ) : Official.neumannCosCoeff m u=0 := by
    unfold Official.neumannCosCoeff
    rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1),
      ← restrict_Ioo_eq_restrict_Ioc]
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ))
      (s := Ioo (0:ℝ) 1) measurableSet_Ioo] with x hx
    rw [hui x hx,zero_mul]
    rfl
  have ht := hform officialWitness officialWitness_dirichlet
  rw [officialWitness_integral] at ht
  unfold Official.neumannFracForm at ht
  simp only [hcoeff,mul_zero,zero_mul,tsum_zero] at ht
  norm_num at ht

/-- Exact negation of the supplied Lean proposition, using its analytic
test-function defect. This is not the intended physical disproof. -/
theorem official_formal_conjecture_false : ¬Official.HCMEConjecture := by
  intro hc
  obtain ⟨c,hcpos,⟨G,hG⟩,hm⟩ := Official.official_conjecture_matched_case hc
  let μ : (N : ℕ) → Measure (Official.PhaseSpace N) := fun N => Measure.dirac 0
  have hμ (N : ℕ) (hN : 2 ≤ N) :
      Official.IsHCMEStationaryMeasure N 1 1 1 2 1 (μ N) :=
    official_dirac_stationary N (by omega) 1 1 1 2 1 0
  apply official_inverse_not_zero_offdiag G hG
  intro x y hx hy hxy
  have hlim := hm.2 μ hμ G hG x y hx hy hxy
  have he : (fun N : ℕ => (N:ℝ)*Official.measureCov (μ N)
      (Official.localEnergy N 1 ⌊(N:ℝ)*x⌋₊)
      (Official.localEnergy N 1 ⌊(N:ℝ)*y⌋₊)) = fun _ => (0:ℝ) := by
    funext N
    simp [μ,official_dirac_covariance]
  rw [he] at hlim
  have hzero : c*G x y=0 := tendsto_nhds_unique hlim tendsto_const_nhds
  exact (mul_eq_zero.mp hzero).resolve_left hcpos.ne'

end
end PC631
