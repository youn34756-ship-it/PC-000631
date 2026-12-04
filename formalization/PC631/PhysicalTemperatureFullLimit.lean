import PC631.PhysicalTemperatureLimit

/-!
# Convergence along arbitrary diverging meshes

Generalize the previously verified compactness and comparison
arguments from the canonical mesh n+1 to every diverging positive
mesh. The uniqueness of the variational cluster point then gives
full uniform convergence by the subsequence criterion.
-/

open MeasureTheory Filter Set
open scoped Topology ENNReal BigOperators

namespace PC631
noncomputable section

theorem concreteGrid_uniform_subseq_mesh (M : ℕ → ℕ) (F : ℕ → ℕ → ℝ) (C : ℝ)
    (hpos : ∀ n, 0 < M n) (hM : Tendsto M atTop atTop) (hC : 0 ≤ C)
    (hE : ∀ n, concreteFullGridEnergy (M n) (F n) ≤ C)
    (hleft : ∀ n, F n 0 = 1) (hright : ∀ n, F n (M n) = 0) :
    ∃ u : BoundedContinuousFunction PC631UnitInterval ℝ, ∃ s : ℕ → ℕ, StrictMono s ∧
      TendstoUniformly (fun n (x : PC631UnitInterval) => F (s n) (conductanceFloor (M (s n)) x.1)) u atTop ∧
      u gridUnitZero = 1 ∧ u gridUnitOne = 0 := by
  letI : CompactSpace PC631UnitInterval :=
    isCompact_iff_compactSpace.mp isCompact_Icc
  let K := 240*Real.sqrt (C/concreteConductanceLowerConstant)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  let A : ℕ → BoundedContinuousFunction PC631UnitInterval ℝ := fun n =>
    gridHolderMap (M n) (F n) K hK
  have hmod (n : ℕ) := concreteGrid_morrey_bound (M n) (F n) C
    (hpos n) hC (hE n)
  have hzero (n : ℕ) : A n gridUnitZero = 1 := by
    have h := gridHolderExtension_at_node (M n) (F n) K (hmod n) 0 (hpos n).le
    change gridHolderExtension (M n) (F n) K 0 = 1
    simpa only [Nat.cast_zero,zero_div,hleft] using h
  have hone (n : ℕ) : A n gridUnitOne = 0 := by
    have hn : ((M n:ℕ):ℝ) ≠ 0 := by exact_mod_cast (hpos n).ne'
    have h := gridHolderExtension_at_node (M n) (F n) K (hmod n) (M n) le_rfl
    change gridHolderExtension (M n) (F n) K 1 = 0
    simpa only [div_self hn,hright] using h
  have hb : ∀ (g : BoundedContinuousFunction PC631UnitInterval ℝ) (x : PC631UnitInterval),
      g ∈ Set.range A → g x ∈ Icc (1-K) (1+K) := by
    intro g x hg
    obtain ⟨n,rfl⟩ := hg
    have h := gridHolderExtension_modulus (M n) (F n) K x.1 0 hK
    change |A n x-A n gridUnitZero| ≤ K*quarterRoot |x.1-0| at h
    rw [hzero,sub_zero,abs_of_nonneg x.2.1] at h
    have hq : quarterRoot x.1 ≤ 1 := by
      simpa only [quarterRoot_one] using quarterRoot_mono x.2.2
    have h' : |A n x-1| ≤ K := h.trans (by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hq hK)
    have hab := abs_le.mp h'
    exact ⟨by linarith [hab.1],by linarith [hab.2]⟩
  have heq : Equicontinuous ((↑) : Set.range A → PC631UnitInterval → ℝ) := by
    apply Metric.equicontinuous_of_continuity_modulus
      (fun r => K*quarterRoot r) (quarterRoot_scaled_tendsto_zero K)
    intro x y g
    obtain ⟨n,hn⟩ := g.2
    change dist (g.1 x) (g.1 y) ≤ K*quarterRoot (dist x y)
    rw [← hn]
    change dist (gridHolderExtension (M n) (F n) K x.1)
      (gridHolderExtension (M n) (F n) K y.1) ≤ K*quarterRoot (dist x.1 y.1)
    simpa only [Real.dist_eq] using gridHolderExtension_modulus (M n) (F n) K x.1 y.1 hK
  have hc := BoundedContinuousFunction.arzela_ascoli (Icc (1-K) (1+K))
    isCompact_Icc (Set.range A) hb heq
  obtain ⟨u,hu,s,hs,hlim⟩ := hc.tendsto_subseq
    (fun n => subset_closure (Set.mem_range_self n))
  have hU : TendstoUniformly (fun n x => A (s n) x) u atTop :=
    BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hlim
  have hu0 : u gridUnitZero = 1 := by
    have h := hU.tendsto_at gridUnitZero
    simp only [hzero] at h
    exact tendsto_nhds_unique h tendsto_const_nhds
  have hu1 : u gridUnitOne = 0 := by
    have h := hU.tendsto_at gridUnitOne
    simp only [hone] at h
    exact tendsto_nhds_unique h tendsto_const_nhds
  have hN : Tendsto (fun n : ℕ => ((M (s n):ℕ):ℝ)) atTop atTop :=
    matchedScale_nat_tendsto.comp (hM.comp hs.tendsto_atTop)
  have hsmall : Tendsto (fun n : ℕ => 1/((M (s n):ℕ):ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hN
  have herror := (quarterRoot_scaled_tendsto_zero K).comp hsmall
  refine ⟨u,s,hs,?_,hu0,hu1⟩
  apply Metric.tendstoUniformly_iff.2
  intro ε hε
  filter_upwards [Metric.tendstoUniformly_iff.1 hU (ε/2) (by positivity),
    Metric.tendsto_nhds.1 herror (ε/2) (by positivity)] with n hn herr
  intro x
  have he := gridHolderExtension_floor_error (M (s n)) (F (s n)) K
    (hpos (s n)) hK (hmod (s n)) x
  change |A (s n) x-F (s n) (conductanceFloor (M (s n)) x.1)| ≤ _ at he
  have herr' : K*quarterRoot (1/((M (s n):ℕ):ℝ)) < ε/2 := by
    simpa only [Function.comp_apply,Real.dist_eq,sub_zero,
      abs_of_nonneg (mul_nonneg hK (quarterRoot_nonneg _))] using herr
  have hdist : dist (A (s n) x) (F (s n) (conductanceFloor (M (s n)) x.1)) < ε/2 := by
    rw [Real.dist_eq]
    exact he.trans_lt herr'
  exact (dist_triangle (u x) (A (s n) x) _).trans_lt (by linarith [hn x])


theorem concreteGrid_minimizer_subseq_mesh (N : ℕ → ℕ) (F : ℕ → ℕ → ℝ)
    (hpos : ∀ n,0<N n) (hNlim : Tendsto N atTop atTop)
    (hleft : ∀ n, F n 0 = 1) (hright : ∀ n, F n (N n) = 0)
    (hmin : ∀ n (g : ℕ → ℝ), g 0 = 1 → g (N n) = 0 →
      concreteFullGridEnergy (N n) (F n) ≤ concreteFullGridEnergy (N n) g) :
    ∃ u : BoundedContinuousFunction PC631UnitInterval ℝ, ∃ s : ℕ → ℕ, StrictMono s ∧
      TendstoUniformly (fun n (x : PC631UnitInterval) =>
        F (s n) (conductanceFloor (N (s n)) x.val)) u atTop ∧
      u gridUnitZero = 1 ∧ u gridUnitOne = 0 ∧
      ∀ (v : ℝ → ℝ) (L : NNReal), LipschitzWith L v → v 0 = 1 → v 1 = 0 →
        (∫⁻ z, ENNReal.ofReal (imageKernel matchedKernelPrefactor z.1 z.2*
          (unitIntervalProfileExtension u z.1-unitIntervalProfileExtension u z.2)^2)
          ∂rectangleMeasure 0 1 0 1) ≤
          ENNReal.ofReal (∫ z, imageKernel matchedKernelPrefactor z.1 z.2*
            (v z.1-v z.2)^2 ∂rectangleMeasure 0 1 0 1) := by
  let C := 2*physicalConductanceUpperConstant
  have hC : 0 ≤ C := mul_nonneg (by norm_num) physicalConductanceUpperConstant_nonneg
  have hE (n : ℕ) : concreteFullGridEnergy (N n) (F n) ≤ C :=
    concreteGrid_minimizer_uniform (N n) (F n) (hpos n) (hmin n)
  obtain ⟨u,s,hs,hU,hu0,hu1⟩ :=
    concreteGrid_uniform_subseq_mesh N F C hpos hNlim hC hE hleft hright
  refine ⟨u,s,hs,hU,hu0,hu1,?_⟩
  intro v L hLip hv0 hv1
  let M : ℕ → ℕ := fun n => N (s n)
  have hM : Tendsto M atTop atTop := hNlim.comp hs.tendsto_atTop
  have hMpos : ∀ n,0<M n := fun n => hpos (s n)
  have hF : ∀ x ∈ Ioo (0:ℝ) 1,
      Tendsto (fun n => F (s n) (conductanceFloor (M n) x)) atTop
        (𝓝 (unitIntervalProfileExtension u x)) := by
    intro x hx
    let a : PC631UnitInterval := ⟨x,⟨hx.1.le,hx.2.le⟩⟩
    have ht := hU.tendsto_at a
    have he := unitIntervalProfileExtension_apply u a
    change unitIntervalProfileExtension u x = u a at he
    rw [he]
    exact ht
  let G : ℕ → ℕ → ℝ := fun n a => v ((a:ℝ)/(M n:ℝ))
  have hG0 (n : ℕ) : G n 0 = 1 := by simp [G,hv0]
  have hGN (n : ℕ) : G n (M n) = 0 := by
    have hn : (M n:ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (hMpos n)
    simp [G,hn,hv1]
  have hb (n : ℕ) :
      concreteFullGridEnergy (M n) (F (s n)) ≤ concreteFullGridEnergy (M n) (G n) :=
    hmin (s n) (G n) (hG0 n) (hGN n)
  have hlim := (concreteSampledFullGridEnergy_limit v L hLip).comp hM
  have hdouble : Tendsto (fun n => 2*concreteFullGridEnergy (M n) (G n)) atTop
      (𝓝 (∫ z, imageKernel matchedKernelPrefactor z.1 z.2*
        (v z.1-v z.2)^2 ∂rectangleMeasure 0 1 0 1)) := by
    have h := (tendsto_const_nhds (x := (2:ℝ))).mul hlim
    change Tendsto (fun n => 2*concreteFullGridEnergy (M n) (G n)) atTop
      (𝓝 (2*((1/2:ℝ)*(∫ z, imageKernel matchedKernelPrefactor z.1 z.2*
        (v z.1-v z.2)^2 ∂rectangleMeasure 0 1 0 1)))) at h
    have he : ∀ q : ℝ, 2*((1/2:ℝ)*q)=q := by intro q; ring
    rwa [he] at h
  calc
    _ ≤ liminf (fun n => ENNReal.ofReal (2*concreteFullGridEnergy (M n) (F (s n)))) atTop :=
      concreteGridEnergy_liminf M (fun n => F (s n)) (unitIntervalProfileExtension u)
        hMpos hM hF
    _ ≤ liminf (fun n => ENNReal.ofReal (2*concreteFullGridEnergy (M n) (G n))) atTop := by
      rw [liminf_eq_iSup_iInf_of_nat,liminf_eq_iSup_iInf_of_nat]
      exact iSup_mono (fun j => iInf_mono (fun k => iInf_mono (fun _ =>
        ENNReal.ofReal_le_ofReal (by linarith [hb k]))))
    _ = _ := (ENNReal.tendsto_ofReal hdouble).liminf_eq



theorem concreteGrid_minimizer_temperature_subseq_mesh
    (M : ℕ → ℕ) (F : ℕ → ℕ → ℝ)
    (hpos : ∀ n,0<M n) (hM : Tendsto M atTop atTop)
    (hleft : ∀ n,F n 0=1) (hright : ∀ n,F n (M n)=0)
    (hmin : ∀ n (g : ℕ → ℝ),g 0=1 → g (M n)=0 →
      concreteFullGridEnergy (M n) (F n)≤concreteFullGridEnergy (M n) g) :
    ∃ s : ℕ → ℕ,StrictMono s ∧
      TendstoUniformly (fun n (x : PC631UnitInterval) =>
        F (s n) (conductanceFloor (M (s n)) x.val))
        (fun x => oddTemperature x.val) atTop := by
  obtain ⟨u,s,hs,hU,h0,h1,hcomp⟩ :=
    concreteGrid_minimizer_subseq_mesh M F hpos hM hleft hright hmin
  have he : (⇑u)=(fun x : PC631UnitInterval => oddTemperature x.val) :=
    funext (physicalVariationalCluster_temperature u h0 h1 hcomp)
  rw [he] at hU
  exact ⟨s,hs,hU⟩

/-- The entire sequence of physical finite-grid minimizers converges
uniformly, not merely a selected convergent subsequence. -/
theorem concreteGrid_minimizer_temperature_limit
    (M : ℕ → ℕ) (F : ℕ → ℕ → ℝ)
    (hpos : ∀ n,0<M n) (hM : Tendsto M atTop atTop)
    (hleft : ∀ n,F n 0=1) (hright : ∀ n,F n (M n)=0)
    (hmin : ∀ n (g : ℕ → ℝ),g 0=1 → g (M n)=0 →
      concreteFullGridEnergy (M n) (F n)≤concreteFullGridEnergy (M n) g) :
    TendstoUniformly (fun n (x : PC631UnitInterval) =>
      F n (conductanceFloor (M n) x.val))
      (fun x => oddTemperature x.val) atTop := by
  classical
  apply Metric.tendstoUniformly_iff.2
  intro ε hε
  by_contra hbad
  rw [Filter.eventually_atTop] at hbad
  push_neg at hbad
  have hbad' (n : ℕ) : ∃ m ≥ n, ∃ x : PC631UnitInterval,
      ε ≤ dist (oddTemperature x.val) (F m (conductanceFloor (M m) x.val)) := hbad n
  let s : ℕ → ℕ := Nat.rec (Classical.choose (hbad' 0))
    (fun _ k => Classical.choose (hbad' (k+1)))
  have hsstep (n : ℕ) : s n < s (n+1) := by
    change s n < Classical.choose (hbad' (s n+1))
    exact lt_of_lt_of_le (Nat.lt_succ_self _) (Classical.choose_spec (hbad' (s n+1))).1
  have hs : StrictMono s := strictMono_nat_of_lt_succ hsstep
  have hsbad (n : ℕ) : ∃ x : PC631UnitInterval,
      ε ≤ dist (oddTemperature x.val) (F (s n) (conductanceFloor (M (s n)) x.val)) := by
    cases n with
    | zero => exact (Classical.choose_spec (hbad' 0)).2
    | succ n => exact (Classical.choose_spec (hbad' (s n+1))).2
  obtain ⟨t,ht,hU⟩ := concreteGrid_minimizer_temperature_subseq_mesh
    (M ∘ s) (F ∘ s) (fun n => hpos (s n)) (hM.comp hs.tendsto_atTop)
    (fun n => hleft (s n)) (fun n => hright (s n)) (fun n => hmin (s n))
  have hnear := Metric.tendstoUniformly_iff.1 hU ε hε
  rw [Filter.eventually_atTop] at hnear
  obtain ⟨k,hk⟩ := hnear
  obtain ⟨x,hx⟩ := hsbad (t k)
  exact (not_lt_of_ge hx) (hk k le_rfl x)

end
end PC631
