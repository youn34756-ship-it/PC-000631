import PC631.OfficialFormVariation

/-! Identification of the forced continuum limit with the actual
inverse-kernel predicate in the original Challenge.lean. This is a
consequence conditional on that predicate, as is appropriate when
refuting the original existential conjecture. The finite Poisson
solutions themselves are constructed without such a hypothesis. -/

open MeasureTheory Filter Set
open scoped Topology ENNReal BigOperators

namespace PC631
noncomputable section

def physicalPoissonKappa : ℝ := physicalSpectralScale/(2*Real.pi^(3/2:ℝ))

theorem physicalPoissonKappa_pos : 0<physicalPoissonKappa := by
  unfold physicalPoissonKappa
  exact div_pos physicalSpectralScale_pos
    (mul_pos (by norm_num) (Real.rpow_pos_of_pos Real.pi_pos _))

theorem physicalPoissonKappa_factor :
    2*physicalPoissonKappa=physicalSpectralScale/Real.pi^(3/2:ℝ) := by
  unfold physicalPoissonKappa
  field_simp [(Real.rpow_pos_of_pos Real.pi_pos (3/2:ℝ)).ne'] <;> ring

theorem physicalForcing_interval_eq
    (u : BoundedContinuousFunction PC631UnitInterval ℝ) (h : ℝ → ℝ) :
    (∫ x in Ioo (0:ℝ) 1,h x*unitIntervalProfileExtension u x)=
      ∫ x in (0:ℝ)..1,h x*foldedUnitReal u x := by
  rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1),
    ← restrict_Ioo_eq_restrict_Ioc]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo] with x hx
  rw [foldedUnitReal_eq u x ⟨hx.1.le,hx.2.le⟩]

theorem physicalForcedFunctional_scaled_official
    (u : BoundedContinuousFunction PC631UnitInterval ℝ) (h : ℝ → ℝ)
    (hu : physicalIntervalEnergy u≠ ∞) :
    physicalForcedFunctional h u=2*physicalPoissonKappa*
      (Official.neumannFracForm (foldedUnitReal u) (foldedUnitReal u)-
        2*(∫ x in (0:ℝ)..1,(h x/physicalPoissonKappa)*foldedUnitReal u x)) := by
  unfold physicalForcedFunctional
  rw [physicalForcing_interval_eq,physicalIntervalEnergy_eq_official u hu,
    ← physicalPoissonKappa_factor,
    ENNReal.toReal_ofReal (mul_nonneg
      (mul_nonneg (by norm_num) physicalPoissonKappa_pos.le)
      (official_neumann_quadratic_nonneg _))]
  have he : (∫ x in (0:ℝ)..1,(h x/physicalPoissonKappa)*foldedUnitReal u x)=
      (1/physicalPoissonKappa)*(∫ x in (0:ℝ)..1,h x*foldedUnitReal u x) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x _
    change h x/physicalPoissonKappa*foldedUnitReal u x=
      (1/physicalPoissonKappa)*(h x*foldedUnitReal u x)
    ring
  rw [he]
  generalize Official.neumannFracForm (foldedUnitReal u) (foldedUnitReal u)=A
  generalize (∫ x in (0:ℝ)..1,h x*foldedUnitReal u x)=B
  field_simp [physicalPoissonKappa_pos.ne'] <;> ring

theorem physicalForcedFunctional_profile_official (h f : ℝ → ℝ)
    (hf : Official.InDirichletH34 f) :
    physicalForcedFunctional h (officialContinuousProfile f hf.1)=
      2*physicalPoissonKappa*(Official.neumannFracForm f f-
        2*(∫ x in (0:ℝ)..1,(h x/physicalPoissonKappa)*f x)) := by
  let v := officialContinuousProfile f hf.1
  have hu := officialContinuousProfile_finite f hf
  rw [physicalForcedFunctional_scaled_official v h hu]
  have hq : Official.neumannFracForm (foldedUnitReal v) (foldedUnitReal v)=
      Official.neumannFracForm f f := by
    unfold Official.neumannFracForm
    simp_rw [show ∀ n : ℕ,Official.neumannCosCoeff n (foldedUnitReal v)=
      Official.neumannCosCoeff n f from officialContinuousProfile_coeff f hf.1]
  have hi : (∫ x in (0:ℝ)..1,(h x/physicalPoissonKappa)*foldedUnitReal v x)=
      ∫ x in (0:ℝ)..1,(h x/physicalPoissonKappa)*f x := by
    apply intervalIntegral.integral_congr
    intro x hx
    have hx' : x∈Icc (0:ℝ) 1 := by
      simpa only [uIcc_of_le (by norm_num : (0:ℝ)≤1)] using hx
    change h x/physicalPoissonKappa*foldedUnitReal v x=h x/physicalPoissonKappa*f x
    rw [officialContinuousProfile_folded_eq f hf.1 x hx']
  rw [hq,hi]

def officialPhysicalInverse (G : ℝ → ℝ → ℝ) (h : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y in (0:ℝ)..1,G x y*(h y/physicalPoissonKappa)

theorem physicalForced_minimizer_eq_inverse
    (G : ℝ → ℝ → ℝ) (hG : Official.IsInvFracKernel G)
    (h : ℝ → ℝ) (hh : Continuous h)
    (u : BoundedContinuousFunction PC631UnitInterval ℝ)
    (hu : physicalIntervalEnergy u≠ ∞) (hu0 : u gridUnitZero=0) (hu1 : u gridUnitOne=0)
    (hmin : ∀ v : BoundedContinuousFunction PC631UnitInterval ℝ,
      physicalIntervalEnergy v≠ ∞ → v gridUnitZero=0 → v gridUnitOne=0 →
        physicalForcedFunctional h u≤physicalForcedFunctional h v) :
    ∀ x : PC631UnitInterval,u x=officialPhysicalInverse G h x.val := by
  let f : ℝ → ℝ := fun x => h x/physicalPoissonKappa
  let g := officialPhysicalInverse G h
  have hf : ContinuousOn f (Icc (0:ℝ) 1) := (hh.div_const _).continuousOn
  have hgsol := hG.2 f hf
  change Official.InDirichletH34 g ∧
    ∀ w : ℝ → ℝ,Official.InDirichletH34 w →
      Official.neumannFracForm g w=∫ x in (0:ℝ)..1,f x*w x at hgsol
  obtain ⟨hg,hsolve⟩ := hgsol
  let v := officialContinuousProfile g hg.1
  have hv := officialContinuousProfile_finite g hg
  have hu' := official_folded_dirichlet u (physicalIntervalEnergy_finite_circle u hu) hu0 hu1
  have hm := hmin v hv (officialContinuousProfile_zero g hg) (officialContinuousProfile_one g hg)
  rw [physicalForcedFunctional_scaled_official u h hu,
    physicalForcedFunctional_profile_official h g hg] at hm
  have he := official_inverse_completion f g (foldedUnitReal u) hf hg hu' hsolve
  let A := Official.neumannFracForm g g-2*(∫ x in (0:ℝ)..1,f x*g x)
  let D := Official.neumannFracForm (fun x => foldedUnitReal u x-g x)
    (fun x => foldedUnitReal u x-g x)
  change 2*physicalPoissonKappa*
      (Official.neumannFracForm (foldedUnitReal u) (foldedUnitReal u)-
        2*(∫ x in (0:ℝ)..1,f x*foldedUnitReal u x))≤2*physicalPoissonKappa*A at hm
  change _=A+D at he
  rw [he] at hm
  have hD : 0≤D := official_neumann_quadratic_nonneg _
  have hz : D=0 := by
    by_contra hne
    have hp : 0<D := lt_of_le_of_ne hD (Ne.symm hne)
    have hk : 0<2*physicalPoissonKappa := mul_pos (by norm_num) physicalPoissonKappa_pos
    exact (not_lt_of_ge hm) (mul_lt_mul_of_pos_left (by linarith only [hp] : A<A+D) hk)
  have hdiff := official_neumann_quadratic_zero _ (official_dirichlet_sub _ _ hu' hg) hz
  intro x
  have hx := hdiff x.val x.property
  rw [foldedUnitReal_eq u x.val x.property,unitIntervalProfileExtension_apply] at hx
  exact sub_eq_zero.mp hx

/-- Every diverging mesh sequence has a uniform subsequence with the
specific inverse-kernel limit prescribed by the original form. -/
theorem sampledPhysicalPoisson_inverse_subseq (G : ℝ → ℝ → ℝ)
    (hG : Official.IsInvFracKernel G)
    (M : ℕ → ℕ) (hM : Tendsto M atTop atTop)
    (h : ℝ → ℝ) (B : ℝ) (hh : Continuous h) (hB : 0≤B)
    (hb : ∀ x∈Icc (0:ℝ) 1,|h x|≤B) :
    ∃ s : ℕ → ℕ,StrictMono s ∧
      TendstoUniformly (fun n (x : PC631UnitInterval) =>
        sampledPhysicalPoisson (M (s n)) h (conductanceFloor (M (s n)+1) x.val))
        (fun x => officialPhysicalInverse G h x.val) atTop := by
  obtain ⟨u,s,hs,hU,hu0,hu1,hu,hcomp⟩ :=
    sampledPhysicalPoisson_variational_subseq M hM h B hh hB hb
  have hm : ∀ v : BoundedContinuousFunction PC631UnitInterval ℝ,
      physicalIntervalEnergy v≠ ∞ → v gridUnitZero=0 → v gridUnitOne=0 →
        physicalForcedFunctional h u≤physicalForcedFunctional h v := by
    intro v hv hv0 hv1
    exact physicalForced_all_finite_competitors h B hh hB hb u v hu hv hv0 hv1 hcomp
  have he : (⇑u)=(fun x : PC631UnitInterval => officialPhysicalInverse G h x.val) :=
    funext (physicalForced_minimizer_eq_inverse G hG h hh u hu hu0 hu1 hm)
  rw [he] at hU
  exact ⟨s,hs,hU⟩

theorem sampledPhysicalPoisson_inverse_limit (G : ℝ → ℝ → ℝ)
    (hG : Official.IsInvFracKernel G) (h : ℝ → ℝ) (B : ℝ)
    (hh : Continuous h) (hB : 0≤B)
    (hb : ∀ x∈Icc (0:ℝ) 1,|h x|≤B) :
    TendstoUniformly (fun n (x : PC631UnitInterval) =>
      sampledPhysicalPoisson n h (conductanceFloor (n+1) x.val))
      (fun x => officialPhysicalInverse G h x.val) atTop := by
  classical
  apply Metric.tendstoUniformly_iff.2
  intro ε hε
  by_contra hbad
  rw [Filter.eventually_atTop] at hbad
  push_neg at hbad
  have hbad' (n : ℕ) : ∃ m≥n,∃ x : PC631UnitInterval,
      ε≤dist (officialPhysicalInverse G h x.val)
        (sampledPhysicalPoisson m h (conductanceFloor (m+1) x.val)) := hbad n
  let s : ℕ → ℕ := Nat.rec (Classical.choose (hbad' 0))
    (fun _ k => Classical.choose (hbad' (k+1)))
  have hsstep (n : ℕ) : s n < s (n+1) := by
    change s n < Classical.choose (hbad' (s n+1))
    exact lt_of_lt_of_le (Nat.lt_succ_self _) (Classical.choose_spec (hbad' (s n+1))).1
  have hs : StrictMono s := strictMono_nat_of_lt_succ hsstep
  have hsbad (n : ℕ) : ∃ x : PC631UnitInterval,
      ε≤dist (officialPhysicalInverse G h x.val)
        (sampledPhysicalPoisson (s n) h (conductanceFloor (s n+1) x.val)) := by
    cases n with
    | zero => exact (Classical.choose_spec (hbad' 0)).2
    | succ n => exact (Classical.choose_spec (hbad' (s n+1))).2
  obtain ⟨t,ht,hU⟩ := sampledPhysicalPoisson_inverse_subseq G hG s hs.tendsto_atTop h B hh hB hb
  have hnear := Metric.tendstoUniformly_iff.1 hU ε hε
  rw [Filter.eventually_atTop] at hnear
  obtain ⟨k,hk⟩ := hnear
  obtain ⟨x,hx⟩ := hsbad (t k)
  exact (not_lt_of_ge hx) (hk k le_rfl x)

end
end PC631
