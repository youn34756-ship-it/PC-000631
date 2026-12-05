import Mathlib

/-!
Standalone negative certificate for the original PC-000631 formal target.
The global definitions below retain the original names and bodies. The
negative theorem is stated with the original affirmative quantified type
under negation, and has no dependency on the original admitted theorem.
This certificate concerns the analytic test-function specification defect,
not the intended smooth stationary-state physics conjecture.
-/

abbrev PhaseSpace (N : ℕ) : Type := (Fin N → ℝ) × (Fin N → ℝ)

def qFixed (N : ℕ) (q : Fin N → ℝ) (i : ℕ) : ℝ :=
  if h : 1 ≤ i ∧ i ≤ N then q ⟨i - 1, by omega⟩ else 0

noncomputable def localEnergy (N : ℕ) (K : ℝ) (i : ℕ) (z : PhaseSpace N) : ℝ :=
  if h : 1 ≤ i ∧ i ≤ N then
    (z.2 ⟨i - 1, by omega⟩) ^ 2 / 2 + K * (qFixed N z.1 (i + 1) - qFixed N z.1 i) ^ 2 / 2
  else 0

noncomputable def partialQ {N : ℕ} (k : Fin N) (f : PhaseSpace N → ℝ) (z : PhaseSpace N) : ℝ :=
  deriv (fun t : ℝ => f (Function.update z.1 k t, z.2)) (z.1 k)

noncomputable def partialP {N : ℕ} (k : Fin N) (f : PhaseSpace N → ℝ) (z : PhaseSpace N) : ℝ :=
  deriv (fun t : ℝ => f (z.1, Function.update z.2 k t)) (z.2 k)

noncomputable def partialPP {N : ℕ} (k : Fin N) (f : PhaseSpace N → ℝ) (z : PhaseSpace N) : ℝ :=
  deriv (deriv (fun t : ℝ => f (z.1, Function.update z.2 k t))) (z.2 k)

def swapAdjMomenta (N : ℕ) (j : Fin (N - 1)) (p : Fin N → ℝ) : Fin N → ℝ :=
  p ∘ Equiv.swap ⟨j.1, by omega⟩ ⟨j.1 + 1, by omega⟩

noncomputable def hcmeGenerator (N : ℕ) (K lam gam TL TR : ℝ)
    (f : PhaseSpace N → ℝ) (z : PhaseSpace N) : ℝ :=
  let hamPart := ∑ k : Fin N,
    (z.2 k * partialQ k f z +
      K * (qFixed N z.1 (k.1 + 2) - 2 * qFixed N z.1 (k.1 + 1) + qFixed N z.1 k.1) *
        partialP k f z)
  let bathPart := if h : 1 ≤ N then
    let kL : Fin N := ⟨0, by omega⟩
    let kR : Fin N := ⟨N - 1, by omega⟩
    lam * (-z.2 kL * partialP kL f z + TL * partialPP kL f z) +
    lam * (-z.2 kR * partialP kR f z + TR * partialPP kR f z)
  else 0
  let exchPart := gam * ∑ j : Fin (N - 1), (f (z.1, swapAdjMomenta N j z.2) - f z)
  hamPart + bathPart + exchPart

def IsHCMEStationaryMeasure (N : ℕ) (K lam gam TL TR : ℝ)
    (μ : MeasureTheory.Measure (PhaseSpace N)) : Prop :=
  MeasureTheory.IsProbabilityMeasure μ ∧
  (∀ f : PhaseSpace N → ℝ, ContDiff ℝ ⊤ f → HasCompactSupport f →
    ∫ z, hcmeGenerator N K lam gam TL TR f z ∂μ = 0) ∧
  (∀ i : ℕ, 1 ≤ i → i ≤ N →
    MeasureTheory.Integrable (fun z => (localEnergy N K i z) ^ 2) μ)

noncomputable def measureCov {α : Type*} [MeasurableSpace α]
    (μ : MeasureTheory.Measure α) (X Y : α → ℝ) : ℝ :=
  ∫ z, (X z - ∫ w, X w ∂μ) * (Y z - ∫ w, Y w ∂μ) ∂μ

noncomputable def neumannCosCoeff (m : ℕ) (u : ℝ → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, u t * (Real.sqrt 2 * Real.cos ((m : ℝ) * Real.pi * t))

def InDirichletH34 (u : ℝ → ℝ) : Prop :=
  ContinuousOn u (Set.Icc 0 1) ∧
  u 0 = 0 ∧
  u 1 = 0 ∧
  Summable (fun m : ℕ =>
    (((m + 1 : ℕ) : ℝ) * Real.pi) ^ ((3 : ℝ) / 2) * (neumannCosCoeff (m + 1) u) ^ 2)

noncomputable def neumannFracForm (u v : ℝ → ℝ) : ℝ :=
  ∑' m : ℕ,
    (((m + 1 : ℕ) : ℝ) * Real.pi) ^ ((3 : ℝ) / 2) *
      neumannCosCoeff (m + 1) u * neumannCosCoeff (m + 1) v

def IsInvFracKernel (G : ℝ → ℝ → ℝ) : Prop :=
  ContinuousOn (Function.uncurry G) (Set.Icc 0 1 ×ˢ Set.Icc 0 1) ∧
  ∀ f : ℝ → ℝ, ContinuousOn f (Set.Icc 0 1) →
    let u := fun x : ℝ => ∫ y in (0 : ℝ)..1, G x y * f y
    InDirichletH34 u ∧
      ∀ v : ℝ → ℝ, InDirichletH34 v → neumannFracForm u v = ∫ x in (0 : ℝ)..1, f x * v x

def HCMEConjecture : Prop :=
    ∃ c : ℝ, c > 0 ∧
      (∃ G : ℝ → ℝ → ℝ, IsInvFracKernel G) ∧
      ∀ (K lam gam TL TR : ℝ),
        K > 0 → lam > 0 → gam > 0 → TL > 0 → TR > 0 → TL ≠ TR →
        (∀ N : ℕ, 2 ≤ N → ∃ μ, IsHCMEStationaryMeasure N K lam gam TL TR μ) ∧
        ∀ (μ : (N : ℕ) → MeasureTheory.Measure (PhaseSpace N)),
          (∀ N : ℕ, 2 ≤ N → IsHCMEStationaryMeasure N K lam gam TL TR (μ N)) →
          ∀ (G : ℝ → ℝ → ℝ), IsInvFracKernel G →
            ∀ x y : ℝ, x ∈ Set.Ioo 0 1 → y ∈ Set.Ioo 0 1 → x ≠ y →
              Filter.Tendsto
                (fun N : ℕ =>
                  (N : ℝ) *
                    measureCov (μ N)
                      (localEnergy N K ⌊(N : ℝ) * x⌋₊)
                      (localEnergy N K ⌊(N : ℝ) * y⌋₊))
                Filter.atTop
                (nhds (c * (TL - TR) ^ 2 * G x y))

namespace PC631.Standalone

/-- The exact fixed-parameter consequence, retaining both existence
and the universal stationary-family and pointwise quantifiers. -/
def MatchedCaseClaim (c : ℝ) : Prop :=
  (∀ N : ℕ, 2 ≤ N → ∃ μ, IsHCMEStationaryMeasure N 1 1 1 2 1 μ) ∧
  ∀ (μ : (N : ℕ) → MeasureTheory.Measure (PhaseSpace N)),
    (∀ N : ℕ, 2 ≤ N → IsHCMEStationaryMeasure N 1 1 1 2 1 (μ N)) →
    ∀ (G : ℝ → ℝ → ℝ), IsInvFracKernel G →
      ∀ x y : ℝ, x ∈ Set.Ioo 0 1 → y ∈ Set.Ioo 0 1 → x ≠ y →
        Filter.Tendsto
          (fun N : ℕ => (N : ℝ)*measureCov (μ N)
            (localEnergy N 1 ⌊(N : ℝ)*x⌋₊) (localEnergy N 1 ⌊(N : ℝ)*y⌋₊))
          Filter.atTop (nhds (c*G x y))

theorem official_conjecture_matched_case (h : HCMEConjecture) :
    ∃ c : ℝ,0<c ∧ (∃ G : ℝ → ℝ → ℝ,IsInvFracKernel G) ∧ MatchedCaseClaim c := by
  obtain ⟨c,hc,hG,hall⟩ := h
  refine ⟨c,hc,hG,?_⟩
  have hm := hall 1 1 1 2 1 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  refine ⟨hm.1,?_⟩
  intro μ hμ G hG' x y hx hy hxy
  simpa only [show (2:ℝ)-1=1 by norm_num,one_pow,mul_one] using
    hm.2 μ hμ G hG' x y hx hy hxy

/-- A reduction of the original target, not an assertion of the
unproved fixed-case refutation. -/
theorem official_refutation_of_matched_refutation
    (h : ∀ c : ℝ,0<c → (∃ G : ℝ → ℝ → ℝ,IsInvFracKernel G) →
      ¬MatchedCaseClaim c) : ¬HCMEConjecture := by
  intro hc
  obtain ⟨c,hpos,hG,hm⟩ := official_conjecture_matched_case hc
  exact h c hpos hG hm

end PC631.Standalone

open MeasureTheory Set Filter
open scoped Topology BigOperators ContDiff

namespace PC631.Standalone
noncomputable section

theorem official_analytic_compact_zero (N : ℕ) (hN : 0 < N)
    (f : PhaseSpace N → ℝ)
    (hf : ContDiff ℝ ⊤ f) (hs : HasCompactSupport f) :
    f = 0 := by
  letI : Nonempty (Fin N) := ⟨⟨0,hN⟩⟩
  have ha : AnalyticOnNhd ℝ f (univ : Set (PhaseSpace N)) :=
    hf.analyticOnNhd
  obtain ⟨r,hr⟩ :=
    (Metric.isBounded_iff_subset_ball (0 : PhaseSpace N)).1 hs.isBounded
  let z : PhaseSpace N := (fun _ => |r|+1,0)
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
    (z : PhaseSpace N) :
    hcmeGenerator N K lam gam TL TR 0 z = 0 := by
  by_cases h : 1 ≤ N
  · simp [hcmeGenerator,partialQ,partialP,
      partialPP,h]
  · simp [hcmeGenerator,partialQ,partialP,
      partialPP,h]

theorem official_dirac_stationary (N : ℕ) (hN : 0 < N)
    (K lam gam TL TR : ℝ) (z : PhaseSpace N) :
    IsHCMEStationaryMeasure N K lam gam TL TR (Measure.dirac z) := by
  refine ⟨inferInstance,?_,?_⟩
  · intro f hf hs
    rw [official_analytic_compact_zero N hN f hf hs]
    simp only [official_zero_generator,integral_zero]
  · intro i hi hj
    exact integrable_dirac (by simp)

theorem official_dirac_covariance {N : ℕ} (z : PhaseSpace N)
    (X Y : PhaseSpace N → ℝ) :
    measureCov (Measure.dirac z) X Y = 0 := by
  unfold measureCov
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
    neumannCosCoeff m officialWitness = 0 := by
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
  unfold neumannCosCoeff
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

theorem officialWitness_dirichlet : InDirichletH34 officialWitness := by
  refine ⟨officialWitness_continuous.continuousOn,?_,?_,?_⟩
  · simp [officialWitness]
  · simp [officialWitness,Real.cos_two_pi]
  let F : ℕ → ℝ := fun m =>
    (((m+1:ℕ):ℝ)*Real.pi)^(3/2:ℝ)*(neumannCosCoeff (m+1) officialWitness)^2
  change Summable F
  apply summable_of_ne_finset_zero (s := Finset.range 2)
  intro m hm
  have h : 2 < m+1 := by
    have hn : ¬m<2 := fun hn => hm (Finset.mem_range.mpr hn)
    omega
  simp [F,officialWitness_coeff_zero _ h]

theorem official_inverse_not_zero_offdiag (G : ℝ → ℝ → ℝ)
    (hG : IsInvFracKernel G)
    (hz : ∀ x y : ℝ,x∈Ioo 0 1 → y∈Ioo 0 1 → x≠y → G x y=0) :
    False := by
  let u : ℝ → ℝ := fun x => ∫ y in (0:ℝ)..1,G x y
  have h := hG.2 (fun _ => 1) continuousOn_const
  simp only [mul_one,one_mul] at h
  change InDirichletH34 u ∧
    ∀ v : ℝ → ℝ,InDirichletH34 v →
      neumannFracForm u v=∫ x in (0:ℝ)..1,v x at h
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
  have hcoeff (m : ℕ) : neumannCosCoeff m u=0 := by
    unfold neumannCosCoeff
    rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1),
      ← restrict_Ioo_eq_restrict_Ioc]
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ))
      (s := Ioo (0:ℝ) 1) measurableSet_Ioo] with x hx
    rw [hui x hx,zero_mul]
    rfl
  have ht := hform officialWitness officialWitness_dirichlet
  rw [officialWitness_integral] at ht
  unfold neumannFracForm at ht
  simp only [hcoeff,mul_zero,zero_mul,tsum_zero] at ht
  norm_num at ht

/-- Exact negation of the supplied Lean proposition, using its analytic
test-function defect. This is not the intended physical disproof. -/
theorem official_formal_conjecture_false : ¬HCMEConjecture := by
  intro hc
  obtain ⟨c,hcpos,⟨G,hG⟩,hm⟩ := official_conjecture_matched_case hc
  let μ : (N : ℕ) → Measure (PhaseSpace N) := fun N => Measure.dirac 0
  have hμ (N : ℕ) (hN : 2 ≤ N) :
      IsHCMEStationaryMeasure N 1 1 1 2 1 (μ N) :=
    official_dirac_stationary N (by omega) 1 1 1 2 1 0
  apply official_inverse_not_zero_offdiag G hG
  intro x y hx hy hxy
  have hlim := hm.2 μ hμ G hG x y hx hy hxy
  have he : (fun N : ℕ => (N:ℝ)*measureCov (μ N)
      (localEnergy N 1 ⌊(N:ℝ)*x⌋₊)
      (localEnergy N 1 ⌊(N:ℝ)*y⌋₊)) = fun _ => (0:ℝ) := by
    funext N
    simp [μ,official_dirac_covariance]
  rw [he] at hlim
  have hzero : c*G x y=0 := tendsto_nhds_unique hlim tendsto_const_nhds
  exact (mul_eq_zero.mp hzero).resolve_left hcpos.ne'

end
end PC631.Standalone


/-- Exact negative target for a corrected negative-target verifier. -/
theorem hcme_stationary_energy_covariance_false :
    ¬ (∃ c : ℝ, c > 0 ∧
      (∃ G : ℝ → ℝ → ℝ, IsInvFracKernel G) ∧
      ∀ (K lam gam TL TR : ℝ),
        K > 0 → lam > 0 → gam > 0 → TL > 0 → TR > 0 → TL ≠ TR →
        (∀ N : ℕ, 2 ≤ N → ∃ μ, IsHCMEStationaryMeasure N K lam gam TL TR μ) ∧
        ∀ (μ : (N : ℕ) → MeasureTheory.Measure (PhaseSpace N)),
          (∀ N : ℕ, 2 ≤ N → IsHCMEStationaryMeasure N K lam gam TL TR (μ N)) →
          ∀ (G : ℝ → ℝ → ℝ), IsInvFracKernel G →
            ∀ x y : ℝ, x ∈ Set.Ioo 0 1 → y ∈ Set.Ioo 0 1 → x ≠ y →
              Filter.Tendsto
                (fun N : ℕ =>
                  (N : ℝ) *
                    measureCov (μ N)
                      (localEnergy N K ⌊(N : ℝ) * x⌋₊)
                      (localEnergy N K ⌊(N : ℝ) * y⌋₊))
                Filter.atTop
                (nhds (c * (TL - TR) ^ 2 * G x y))) :=
  PC631.Standalone.official_formal_conjecture_false

#print axioms hcme_stationary_energy_covariance_false
