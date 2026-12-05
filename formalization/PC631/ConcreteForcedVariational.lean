import PC631.ConcretePoissonCompactness
import PC631.SourceMarginalConvergence

/-! Actual forcing integrals and variational comparison for every
uniform cluster point of the finite Poisson solutions. -/

open MeasureTheory Filter Set
open scoped Topology ENNReal BigOperators

namespace PC631
noncomputable section

def physicalGridForcing (N : ℕ) (h : ℝ → ℝ) (f : ℕ → ℝ) : ℝ :=
  (1/(N:ℝ))*∑ a ∈ Finset.range N,h ((a:ℝ)/(N:ℝ))*f a

theorem physicalGridForcing_eq_integral (N : ℕ) (h : ℝ → ℝ)
    (f : ℕ → ℝ) (hN : 0<N) :
    physicalGridForcing N h f =
      ∫ x in Ioo (0:ℝ) 1,
        h ((conductanceFloor N x:ℝ)/(N:ℝ))*f (conductanceFloor N x) :=
  (floorGridRow_integral N (fun a => h ((a:ℝ)/(N:ℝ))*f a) hN).symm

theorem physicalGridForcing_limit (M : ℕ → ℕ) (F : ℕ → ℕ → ℝ)
    (h u : ℝ → ℝ) (B C : ℝ)
    (hpos : ∀ n,0<M n) (hM : Tendsto M atTop atTop)
    (hh : Continuous h) (hB : 0≤B) (hC : 0≤C)
    (hbound : ∀ x∈Icc (0:ℝ) 1, |h x|≤B)
    (hF : ∀ x∈Ioo (0:ℝ) 1,
      Tendsto (fun n => F n (conductanceFloor (M n) x)) atTop (𝓝 (u x)))
    (hFb : ∀ᶠ n in atTop, ∀ x∈Ioo (0:ℝ) 1, |F n (conductanceFloor (M n) x)|≤C) :
    Tendsto (fun n => physicalGridForcing (M n) h (F n)) atTop
      (𝓝 (∫ x in Ioo (0:ℝ) 1,h x*u x)) := by
  have he (n : ℕ) := physicalGridForcing_eq_integral (M n) h (F n) (hpos n)
  simp_rw [he]
  apply tendsto_integral_filter_of_dominated_convergence (fun _ : ℝ => B*C)
  · filter_upwards [] with n
    exact (floorGridRow_integrable (M n)
      (fun a => h ((a:ℝ)/(M n:ℝ))*F n a) (hpos n)).aestronglyMeasurable
  · filter_upwards [hFb] with n hn
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo] with x hx
    have hm : 0<(M n:ℝ) := by exact_mod_cast hpos n
    have ha := conductanceFloor_lt_mesh (M n) x (hpos n) hx.1.le hx.2
    have hy : (conductanceFloor (M n) x:ℝ)/(M n:ℝ)∈Icc (0:ℝ) 1 :=
      ⟨by positivity,(div_le_iff₀ hm).2 (by simpa only [one_mul] using
        (show (conductanceFloor (M n) x:ℝ)≤(M n:ℝ) by exact_mod_cast ha.le))⟩
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul (hbound _ hy) (hn x hx) (abs_nonneg _) hB
  · exact integrable_const _
  · filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo] with x hx
    exact (hh.continuousAt.tendsto.comp ((conductanceFloor_ratio x hx.1.le).comp hM)).mul (hF x hx)

theorem physicalGridForcing_uniform_limit (M : ℕ → ℕ) (F : ℕ → ℕ → ℝ)
    (h : ℝ → ℝ) (B : ℝ) (u : BoundedContinuousFunction PC631UnitInterval ℝ)
    (hpos : ∀ n,0<M n) (hM : Tendsto M atTop atTop)
    (hh : Continuous h) (hB : 0≤B)
    (hbound : ∀ x∈Icc (0:ℝ) 1, |h x|≤B)
    (hU : TendstoUniformly (fun n (x : PC631UnitInterval) => F n (conductanceFloor (M n) x.val)) u atTop) :
    Tendsto (fun n => physicalGridForcing (M n) h (F n)) atTop
      (𝓝 (∫ x in Ioo (0:ℝ) 1,h x*unitIntervalProfileExtension u x)) := by
  apply physicalGridForcing_limit M F h (unitIntervalProfileExtension u) B (‖u‖+1)
    hpos hM hh hB (by positivity) hbound
  · intro x hx
    let a : PC631UnitInterval := ⟨x,⟨hx.1.le,hx.2.le⟩⟩
    have ht := hU.tendsto_at a
    have he : unitIntervalProfileExtension u x=u a := unitIntervalProfileExtension_apply u a
    rw [he]
    exact ht
  · filter_upwards [Metric.tendstoUniformly_iff.1 hU 1 zero_lt_one] with n hn
    intro x hx
    let a : PC631UnitInterval := ⟨x,⟨hx.1.le,hx.2.le⟩⟩
    have hd := hn a
    change dist (u a) (F n (conductanceFloor (M n) x))<1 at hd
    rw [Real.dist_eq,abs_sub_comm] at hd
    have hb : |u a|≤‖u‖ := by simpa only [Real.norm_eq_abs] using u.norm_coe_le_norm a
    calc
      |F n (conductanceFloor (M n) x)| =
          |(F n (conductanceFloor (M n) x)-u a)+u a| := by rw [sub_add_cancel]
      _ ≤ _ := abs_add_le _ _
      _ ≤ _ := by linarith only [hd,hb]

theorem physicalGridForcing_sampled_limit (M : ℕ → ℕ) (h v : ℝ → ℝ)
    (B : ℝ) (L : NNReal) (hpos : ∀ n,0<M n) (hM : Tendsto M atTop atTop)
    (hh : Continuous h) (hB : 0≤B)
    (hbound : ∀ x∈Icc (0:ℝ) 1, |h x|≤B)
    (hLip : LipschitzWith L v) (hv0 : v 0=0) :
    Tendsto (fun n => physicalGridForcing (M n) h (fun a => v ((a:ℝ)/(M n:ℝ))))
      atTop (𝓝 (∫ x in Ioo (0:ℝ) 1,h x*v x)) := by
  apply physicalGridForcing_limit M _ h v B (L:ℝ) hpos hM hh hB (NNReal.coe_nonneg L) hbound
  · intro x hx
    exact hLip.continuous.continuousAt.tendsto.comp ((conductanceFloor_ratio x hx.1.le).comp hM)
  · filter_upwards [] with n
    intro x hx
    have hm : 0<(M n:ℝ) := by exact_mod_cast hpos n
    have ha := conductanceFloor_lt_mesh (M n) x (hpos n) hx.1.le hx.2
    let y : ℝ := (conductanceFloor (M n) x:ℝ)/(M n:ℝ)
    have hy0 : 0≤y := by dsimp [y]; positivity
    have hy1 : y≤1 := (div_le_iff₀ hm).2 (by simpa only [one_mul] using
        (show (conductanceFloor (M n) x:ℝ)≤(M n:ℝ) by exact_mod_cast ha.le))
    have hd := hLip.dist_le_mul y 0
    rw [Real.dist_eq,Real.dist_eq,hv0,sub_zero,sub_zero,abs_of_nonneg hy0] at hd
    exact hd.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hy1 (NNReal.coe_nonneg L))

theorem concretePoisson_forcing_minimizes (n : ℕ) (h : ℝ → ℝ) (v : ℕ → ℝ)
    (hv0 : v 0=0) (hv1 : v (n+1)=0) :
    let f := concretePoissonExtension n (fun a => h ((a.val:ℝ)/((n+1:ℕ):ℝ)))
    concreteFullGridEnergy (n+1) f-2*physicalGridForcing (n+1) h f ≤
      concreteFullGridEnergy (n+1) v-2*physicalGridForcing (n+1) h v := by
  dsimp only
  let H : Fin (n+2) → ℝ := fun a => h ((a.val:ℝ)/((n+1:ℕ):ℝ))
  let f := concretePoissonExtension n H
  have hf : f (n+1)=0 := concretePoissonExtension_right n H
  have hsum (g : ℕ → ℝ) (hg : g (n+1)=0) :
      (∑ a : Fin (n+2),H a*g a.val)=
        ∑ a ∈ Finset.range (n+1),h ((a:ℝ)/((n+1:ℕ):ℝ))*g a := by
    change (∑ a : Fin (n+2),h ((a.val:ℝ)/((n+1:ℕ):ℝ))*g a.val)=_
    rw [pc631_sum_fin_eq_range (n+2) (fun a => h ((a:ℝ)/((n+1:ℕ):ℝ))*g a),
      Finset.sum_range_succ,hg,mul_zero,add_zero]
  have hm := concretePoissonExtension_minimizes n H v hv0 hv1
  change concreteFullGridEnergy (n+1) f-2/((n+1:ℕ):ℝ)*(∑ a,H a*f a.val) ≤
    concreteFullGridEnergy (n+1) v-2/((n+1:ℕ):ℝ)*(∑ a,H a*v a.val) at hm
  rw [hsum f hf,hsum v hv1] at hm
  change concreteFullGridEnergy (n+1) f-2*physicalGridForcing (n+1) h f ≤ _
  unfold physicalGridForcing
  convert hm using 1 <;> ring

theorem physicalForced_cluster_variational (M : ℕ → ℕ) (F : ℕ → ℕ → ℝ)
    (h : ℝ → ℝ) (B : ℝ) (u : BoundedContinuousFunction PC631UnitInterval ℝ)
    (hpos : ∀ n,0<M n) (hM : Tendsto M atTop atTop)
    (hh : Continuous h) (hB : 0≤B) (hbound : ∀ x∈Icc (0:ℝ) 1, |h x|≤B)
    (hU : TendstoUniformly (fun n (x : PC631UnitInterval) =>
      F n (conductanceFloor (M n) x.val)) u atTop)
    (hmin : ∀ n (v : ℕ → ℝ),v 0=0 → v (M n)=0 →
      concreteFullGridEnergy (M n) (F n)-2*physicalGridForcing (M n) h (F n) ≤
        concreteFullGridEnergy (M n) v-2*physicalGridForcing (M n) h v)
    (v : ℝ → ℝ) (L : NNReal) (hLip : LipschitzWith L v) (hv0 : v 0=0) (hv1 : v 1=0) :
    0 ≤ (∫ z, imageKernel matchedKernelPrefactor z.1 z.2*(v z.1-v z.2)^2 ∂rectangleMeasure 0 1 0 1) +
      4*((∫ x in Ioo (0:ℝ) 1,h x*unitIntervalProfileExtension u x)-
        ∫ x in Ioo (0:ℝ) 1,h x*v x) ∧
    physicalIntervalEnergy u ≤ ENNReal.ofReal (
      (∫ z, imageKernel matchedKernelPrefactor z.1 z.2*(v z.1-v z.2)^2 ∂rectangleMeasure 0 1 0 1) +
      4*((∫ x in Ioo (0:ℝ) 1,h x*unitIntervalProfileExtension u x)-
        ∫ x in Ioo (0:ℝ) 1,h x*v x)) := by
  let V : ℕ → ℕ → ℝ := fun n a => v ((a:ℝ)/(M n:ℝ))
  let I := ∫ z, imageKernel matchedKernelPrefactor z.1 z.2*(v z.1-v z.2)^2 ∂rectangleMeasure 0 1 0 1
  let A := ∫ x in Ioo (0:ℝ) 1,h x*unitIntervalProfileExtension u x
  let D := ∫ x in Ioo (0:ℝ) 1,h x*v x
  have hF (x : ℝ) (hx : x∈Ioo (0:ℝ) 1) :
      Tendsto (fun n => F n (conductanceFloor (M n) x)) atTop (𝓝 (unitIntervalProfileExtension u x)) := by
    let a : PC631UnitInterval := ⟨x,⟨hx.1.le,hx.2.le⟩⟩
    rw [show unitIntervalProfileExtension u x=u a from unitIntervalProfileExtension_apply u a]
    exact hU.tendsto_at a
  have hV0 (n : ℕ) : V n 0=0 := by simp [V,hv0]
  have hV1 (n : ℕ) : V n (M n)=0 := by
    have hn : (M n:ℝ)≠0 := by exact_mod_cast (hpos n).ne'
    simp [V,hn,hv1]
  have hb (n : ℕ) : 2*concreteFullGridEnergy (M n) (F n)≤
      2*concreteFullGridEnergy (M n) (V n)+
        4*(physicalGridForcing (M n) h (F n)-physicalGridForcing (M n) h (V n)) := by
    linarith only [hmin n (V n) (hV0 n) (hV1 n)]
  have hE := (concreteSampledFullGridEnergy_limit v L hLip).comp hM
  have hA := physicalGridForcing_uniform_limit M F h B u hpos hM hh hB hbound hU
  have hD := physicalGridForcing_sampled_limit M h v B L hpos hM hh hB hbound hLip hv0
  have hlim : Tendsto (fun n => 2*concreteFullGridEnergy (M n) (V n)+
        4*(physicalGridForcing (M n) h (F n)-physicalGridForcing (M n) h (V n)))
      atTop (𝓝 (I+4*(A-D))) := by
    have ht := ((tendsto_const_nhds (x := (2:ℝ))).mul hE).add
      ((tendsto_const_nhds (x := (4:ℝ))).mul (hA.sub hD))
    change Tendsto _ atTop (𝓝 (2*((1/2:ℝ)*I)+4*(A-D))) at ht
    rw [show (2:ℝ)*((1/2:ℝ)*I)=I by ring] at ht
    exact ht
  constructor
  · apply ge_of_tendsto' hlim
    intro n
    exact (mul_nonneg (by norm_num : (0:ℝ)≤2)
      (concreteFullGridEnergy_nonneg _ _)).trans (hb n)
  unfold physicalIntervalEnergy
  calc
    _ ≤ liminf (fun n => ENNReal.ofReal (2*concreteFullGridEnergy (M n) (F n))) atTop :=
      concreteGridEnergy_liminf M F (unitIntervalProfileExtension u) hpos hM hF
    _ ≤ liminf (fun n => ENNReal.ofReal (2*concreteFullGridEnergy (M n) (V n)+
        4*(physicalGridForcing (M n) h (F n)-physicalGridForcing (M n) h (V n)))) atTop := by
      rw [liminf_eq_iSup_iInf_of_nat,liminf_eq_iSup_iInf_of_nat]
      exact iSup_mono (fun j => iInf_mono (fun k => iInf_mono (fun _ =>
        ENNReal.ofReal_le_ofReal (hb k))))
    _ = _ := (ENNReal.tendsto_ofReal hlim).liminf_eq


def sampledPhysicalPoisson (n : ℕ) (h : ℝ → ℝ) : ℕ → ℝ :=
  concretePoissonExtension n (fun a => h ((a.val:ℝ)/((n+1:ℕ):ℝ)))

theorem sampledPhysicalPoisson_uniform_energy (n : ℕ) (h : ℝ → ℝ) (B : ℝ)
    (hB : 0≤B) (hb : ∀ x∈Icc (0:ℝ) 1,|h x|≤B) :
    concreteFullGridEnergy (n+1) (sampledPhysicalPoisson n h) ≤
      (480*B)^2/concreteConductanceLowerConstant := by
  unfold sampledPhysicalPoisson
  apply concretePoisson_uniform_energy _ _ B hB
  intro a
  apply hb
  have ha : a.val≤n+1 := by have := a.isLt; omega
  exact ⟨by positivity,(div_le_iff₀ (by positivity : (0:ℝ)<((n+1:ℕ):ℝ))).2
    (by simpa only [one_mul] using (show (a.val:ℝ)≤((n+1:ℕ):ℝ) by exact_mod_cast ha))⟩

/-- Every diverging sequence of actual sampled Poisson solutions has a
uniform cluster point of finite physical energy, satisfying the
continuum forced comparison. -/
theorem sampledPhysicalPoisson_variational_subseq (M : ℕ → ℕ) (hM : Tendsto M atTop atTop)
    (h : ℝ → ℝ) (B : ℝ) (hh : Continuous h) (hB : 0≤B)
    (hb : ∀ x∈Icc (0:ℝ) 1,|h x|≤B) :
    ∃ u : BoundedContinuousFunction PC631UnitInterval ℝ, ∃ s : ℕ → ℕ, StrictMono s ∧
      TendstoUniformly (fun n (x : PC631UnitInterval) =>
        sampledPhysicalPoisson (M (s n)) h (conductanceFloor (M (s n)+1) x.val)) u atTop ∧
      u gridUnitZero=0 ∧ u gridUnitOne=0 ∧ physicalIntervalEnergy u≠ ∞ ∧
      ∀ (v : ℝ → ℝ) (L : NNReal),LipschitzWith L v → v 0=0 → v 1=0 →
        0 ≤ (∫ z, imageKernel matchedKernelPrefactor z.1 z.2*(v z.1-v z.2)^2 ∂rectangleMeasure 0 1 0 1) +
          4*((∫ x in Ioo (0:ℝ) 1,h x*unitIntervalProfileExtension u x)-
            ∫ x in Ioo (0:ℝ) 1,h x*v x) ∧
        physicalIntervalEnergy u ≤ ENNReal.ofReal (
          (∫ z, imageKernel matchedKernelPrefactor z.1 z.2*(v z.1-v z.2)^2 ∂rectangleMeasure 0 1 0 1) +
          4*((∫ x in Ioo (0:ℝ) 1,h x*unitIntervalProfileExtension u x)-
            ∫ x in Ioo (0:ℝ) 1,h x*v x)) := by
  let A : ℕ → ℕ := fun n => M n+1
  let F : ℕ → ℕ → ℝ := fun n => sampledPhysicalPoisson (M n) h
  let C := (480*B)^2/concreteConductanceLowerConstant
  have hA : Tendsto A atTop atTop := by
    apply tendsto_atTop_mono' atTop _ hM
    exact Eventually.of_forall (fun n => Nat.le_succ (M n))
  have hC : 0≤C := div_nonneg (sq_nonneg _) concreteConductanceLowerConstant_pos.le
  have hE (n : ℕ) : concreteFullGridEnergy (A n) (F n)≤C :=
    sampledPhysicalPoisson_uniform_energy (M n) h B hB hb
  have h0 (n : ℕ) : F n 0=0 :=
    concretePoissonExtension_zero (M n) _
  have h1 (n : ℕ) : F n (A n)=0 :=
    concretePoissonExtension_right (M n) _
  obtain ⟨u,s,hs,hU,hu0,hu1⟩ :=
    concreteGrid_zero_boundary_uniform_subseq_mesh A F C (fun n => Nat.succ_pos _) hA hC hE h0 h1
  have hcomp (v : ℝ → ℝ) (L : NNReal) (hLip : LipschitzWith L v) (hv0 : v 0=0) (hv1 : v 1=0) :
      0 ≤ (∫ z, imageKernel matchedKernelPrefactor z.1 z.2*(v z.1-v z.2)^2 ∂rectangleMeasure 0 1 0 1) +
        4*((∫ x in Ioo (0:ℝ) 1,h x*unitIntervalProfileExtension u x)-
          ∫ x in Ioo (0:ℝ) 1,h x*v x) ∧
      physicalIntervalEnergy u ≤ ENNReal.ofReal (
        (∫ z, imageKernel matchedKernelPrefactor z.1 z.2*(v z.1-v z.2)^2 ∂rectangleMeasure 0 1 0 1) +
        4*((∫ x in Ioo (0:ℝ) 1,h x*unitIntervalProfileExtension u x)-
          ∫ x in Ioo (0:ℝ) 1,h x*v x)) := by
    apply physicalForced_cluster_variational (A ∘ s) (F ∘ s) h B u
      (fun n => Nat.succ_pos _) (hA.comp hs.tendsto_atTop) hh hB hb hU
    · intro n g hg0 hg1
      exact concretePoisson_forcing_minimizes (M (s n)) h g hg0 hg1
    · exact hLip
    · exact hv0
    · exact hv1
  have hz : LipschitzWith 0 (fun _ : ℝ => (0:ℝ)) := LipschitzWith.const _
  have hfin : physicalIntervalEnergy u≠ ∞ :=
    ne_of_lt ((hcomp (fun _ => 0) 0 hz rfl rfl).2.trans_lt ENNReal.ofReal_lt_top)
  exact ⟨u,s,hs,hU,hu0,hu1,hfin,hcomp⟩

end
end PC631
