import PC631.OfficialFormDomain
import PC631.PhysicalForcedRecovery

/-! Completion of squares for the exact original cosine form.
No smoothness or spectral-basis completeness assumption is added:
the domain is closed under subtraction by summability, and the
zero-energy case is handled by the already derived Fourier bridge. -/

open MeasureTheory Filter Set
open scoped Topology ENNReal BigOperators

namespace PC631
noncomputable section

def officialModeWeight (n : ℕ) : ℝ :=
  (((n+1:ℕ):ℝ)*Real.pi)^(3/2:ℝ)

def officialModeCoeff (f : ℝ → ℝ) (n : ℕ) : ℝ :=
  Official.neumannCosCoeff (n+1) f

theorem officialModeWeight_nonneg (n : ℕ) : 0≤officialModeWeight n := by
  unfold officialModeWeight
  positivity

theorem officialModeCoeff_sub (f g : ℝ → ℝ)
    (hf : ContinuousOn f (Icc (0:ℝ) 1)) (hg : ContinuousOn g (Icc (0:ℝ) 1))
    (n : ℕ) : officialModeCoeff (fun x => f x-g x) n=
      officialModeCoeff f n-officialModeCoeff g n := by
  let c : ℝ → ℝ := fun x => Real.sqrt 2*Real.cos (((n+1:ℕ):ℝ)*Real.pi*x)
  have hc : Continuous c := continuous_const.mul
    (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  have hi : IntervalIntegrable (fun x => f x*c x) volume 0 1 :=
    (hf.mul hc.continuousOn).intervalIntegrable_of_Icc (by norm_num)
  have hj : IntervalIntegrable (fun x => g x*c x) volume 0 1 :=
    (hg.mul hc.continuousOn).intervalIntegrable_of_Icc (by norm_num)
  unfold officialModeCoeff Official.neumannCosCoeff
  change (∫ x in (0:ℝ)..1,(f x-g x)*c x)=
    (∫ x in (0:ℝ)..1,f x*c x)-∫ x in (0:ℝ)..1,g x*c x
  simp_rw [sub_mul]
  exact intervalIntegral.integral_sub hi hj

theorem official_cross_summable (f g : ℝ → ℝ)
    (hf : Official.InDirichletH34 f) (hg : Official.InDirichletH34 g) :
    Summable (fun n => officialModeWeight n*officialModeCoeff f n*officialModeCoeff g n) := by
  let w := officialModeWeight
  let a := officialModeCoeff f
  let b := officialModeCoeff g
  have hs : Summable (fun n => w n*(a n)^2) := hf.2.2.2
  have ht : Summable (fun n => w n*(b n)^2) := hg.2.2.2
  apply Summable.of_norm_bounded ((hs.add ht).mul_left (1/2:ℝ))
  intro n
  change ‖w n*a n*b n‖≤(1/2:ℝ)*(w n*(a n)^2+w n*(b n)^2)
  have hw : 0≤w n := officialModeWeight_nonneg n
  rw [Real.norm_eq_abs,mul_assoc,abs_mul,abs_of_nonneg hw]
  have he : |a n*b n|≤((a n)^2+(b n)^2)/2 := by
    rw [abs_le]
    constructor <;> nlinarith only [sq_nonneg (a n+b n),sq_nonneg (a n-b n)]
  calc
    _ ≤ w n*(((a n)^2+(b n)^2)/2) := mul_le_mul_of_nonneg_left he hw
    _ = _ := by ring

theorem official_dirichlet_sub (f g : ℝ → ℝ)
    (hf : Official.InDirichletH34 f) (hg : Official.InDirichletH34 g) :
    Official.InDirichletH34 (fun x => f x-g x) := by
  refine ⟨hf.1.sub hg.1,?_,?_,?_⟩
  · change f 0-g 0=0
    rw [hf.2.1,hg.2.1,sub_self]
  · change f 1-g 1=0
    rw [hf.2.2.1,hg.2.2.1,sub_self]
  change Summable (fun n => officialModeWeight n*(officialModeCoeff (fun x => f x-g x) n)^2)
  simp_rw [officialModeCoeff_sub f g hf.1 hg.1]
  have hs : Summable (fun n => officialModeWeight n*(officialModeCoeff f n)^2) := hf.2.2.2
  have ht : Summable (fun n => officialModeWeight n*(officialModeCoeff g n)^2) := hg.2.2.2
  have h := (hs.add ht).sub ((official_cross_summable f g hf hg).mul_left (2:ℝ))
  apply h.congr
  intro n
  change _=officialModeWeight n*(officialModeCoeff f n-officialModeCoeff g n)^2
  ring

theorem official_neumann_quadratic_nonneg (f : ℝ → ℝ) :
    0≤Official.neumannFracForm f f := by
  unfold Official.neumannFracForm
  apply tsum_nonneg
  intro n
  change 0≤officialModeWeight n*officialModeCoeff f n*officialModeCoeff f n
  rw [mul_assoc,← pow_two]
  exact mul_nonneg (officialModeWeight_nonneg n) (sq_nonneg _)

theorem official_neumann_quadratic_expansion (f g : ℝ → ℝ)
    (hf : Official.InDirichletH34 f) (hg : Official.InDirichletH34 g) :
    Official.neumannFracForm f f =
      Official.neumannFracForm g g+2*Official.neumannFracForm g (fun x => f x-g x)+
        Official.neumannFracForm (fun x => f x-g x) (fun x => f x-g x) := by
  let v := fun x => f x-g x
  have hv : Official.InDirichletH34 v := official_dirichlet_sub f g hf hg
  have hgg := official_cross_summable g g hg hg
  have hgv := official_cross_summable g v hg hv
  have hvv := official_cross_summable v v hv hv
  have he (n : ℕ) : officialModeWeight n*officialModeCoeff f n*officialModeCoeff f n=
      officialModeWeight n*officialModeCoeff g n*officialModeCoeff g n+
        2*(officialModeWeight n*officialModeCoeff g n*officialModeCoeff v n)+
        officialModeWeight n*officialModeCoeff v n*officialModeCoeff v n := by
    rw [show officialModeCoeff v n=officialModeCoeff f n-officialModeCoeff g n from
      officialModeCoeff_sub f g hf.1 hg.1 n]
    ring
  change (∑' n,officialModeWeight n*officialModeCoeff f n*officialModeCoeff f n)=_
  simp_rw [he]
  rw [Summable.tsum_add (hgg.add (hgv.mul_left 2)) hvv,
    Summable.tsum_add hgg (hgv.mul_left 2),tsum_mul_left]
  rfl

theorem official_neumann_quadratic_zero (f : ℝ → ℝ)
    (hf : Official.InDirichletH34 f) (hzero : Official.neumannFracForm f f=0) :
    ∀ x∈Icc (0:ℝ) 1,f x=0 := by
  let u := officialContinuousProfile f hf.1
  have hu := officialContinuousProfile_finite f hf
  have hq : Official.neumannFracForm (foldedUnitReal u) (foldedUnitReal u)=0 := by
    unfold Official.neumannFracForm
    simp_rw [show ∀ n : ℕ,Official.neumannCosCoeff n (foldedUnitReal u)=
      Official.neumannCosCoeff n f from officialContinuousProfile_coeff f hf.1]
    exact hzero
  have he := physicalIntervalEnergy_eq_official u hu
  rw [hq,mul_zero,ENNReal.ofReal_zero] at he
  intro x hx
  exact physicalIntervalEnergy_zero_profile u (officialContinuousProfile_zero f hf) he
    ⟨x,hx⟩

/-- Exact strict minimization of the official quadratic form by any
of the original inverse-kernel solutions. The coercivity conclusion
is equality of profiles on the original interval. -/
theorem official_inverse_completion (f u v : ℝ → ℝ)
    (hf : ContinuousOn f (Icc (0:ℝ) 1))
    (hu : Official.InDirichletH34 u) (hv : Official.InDirichletH34 v)
    (hsolve : ∀ w : ℝ → ℝ,Official.InDirichletH34 w →
      Official.neumannFracForm u w=∫ x in (0:ℝ)..1,f x*w x) :
    Official.neumannFracForm v v-2*(∫ x in (0:ℝ)..1,f x*v x) =
      Official.neumannFracForm u u-2*(∫ x in (0:ℝ)..1,f x*u x)+
        Official.neumannFracForm (fun x => v x-u x) (fun x => v x-u x) := by
  have he := official_neumann_quadratic_expansion v u hv hu
  have hh := hsolve (fun x => v x-u x) (official_dirichlet_sub v u hv hu)
  have hi : IntervalIntegrable (fun x => f x*v x) volume 0 1 :=
    (hf.mul hv.1).intervalIntegrable_of_Icc (by norm_num)
  have hj : IntervalIntegrable (fun x => f x*u x) volume 0 1 :=
    (hf.mul hu.1).intervalIntegrable_of_Icc (by norm_num)
  have hp : (∫ x in (0:ℝ)..1,f x*(v x-u x))=
      (∫ x in (0:ℝ)..1,f x*v x)-∫ x in (0:ℝ)..1,f x*u x := by
    simp_rw [mul_sub]
    exact intervalIntegral.integral_sub hi hj
  rw [hh,hp] at he
  linarith only [he]

end
end PC631
