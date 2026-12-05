import PC631.OfficialPhaseCutoff

/-! Locality of the exact official partial derivatives and eventual
agreement of cutoff generator tests. No stochastic semigroup, moment
identity or dominated convergence hypothesis is used for this step. -/

open MeasureTheory Filter
open scoped Topology BigOperators ContDiff

namespace PC631
noncomputable section

theorem official_update_continuous {N : ℕ} (p : Fin N → ℝ) (k : Fin N) :
    Continuous (fun t : ℝ => Function.update p k t) := by
  apply continuous_pi
  intro i
  by_cases hi : i=k
  · subst i
    simpa only [Function.update_self] using (continuous_id : Continuous (fun t : ℝ => t))
  · simpa only [Function.update_of_ne hi] using
      (continuous_const : Continuous (fun _ : ℝ => p i))

theorem official_qUpdate_tendsto {N : ℕ} (z : Official.PhaseSpace N) (k : Fin N) :
    Tendsto (fun t : ℝ => (Function.update z.1 k t,z.2)) (𝓝 (z.1 k)) (𝓝 z) := by
  have h : Continuous (fun t : ℝ => (Function.update z.1 k t,z.2)) :=
    (official_update_continuous z.1 k).prodMk continuous_const
  have ht := h.continuousAt (x := z.1 k)
  simpa only [ContinuousAt,Function.update_eq_self,Prod.eta] using ht

theorem official_pUpdate_tendsto {N : ℕ} (z : Official.PhaseSpace N) (k : Fin N) :
    Tendsto (fun t : ℝ => (z.1,Function.update z.2 k t)) (𝓝 (z.2 k)) (𝓝 z) := by
  have h : Continuous (fun t : ℝ => (z.1,Function.update z.2 k t)) :=
    continuous_const.prodMk (official_update_continuous z.2 k)
  have ht := h.continuousAt (x := z.2 k)
  simpa only [ContinuousAt,Function.update_eq_self,Prod.eta] using ht

theorem official_partialQ_local {N : ℕ} (k : Fin N)
    (f g : Official.PhaseSpace N → ℝ) (z : Official.PhaseSpace N)
    (h : f =ᶠ[𝓝 z] g) : Official.partialQ k f z=Official.partialQ k g z := by
  exact (h.comp_tendsto (official_qUpdate_tendsto z k)).deriv_eq

theorem official_partialP_local {N : ℕ} (k : Fin N)
    (f g : Official.PhaseSpace N → ℝ) (z : Official.PhaseSpace N)
    (h : f =ᶠ[𝓝 z] g) : Official.partialP k f z=Official.partialP k g z := by
  exact (h.comp_tendsto (official_pUpdate_tendsto z k)).deriv_eq

theorem official_partialPP_local {N : ℕ} (k : Fin N)
    (f g : Official.PhaseSpace N → ℝ) (z : Official.PhaseSpace N)
    (h : f =ᶠ[𝓝 z] g) : Official.partialPP k f z=Official.partialPP k g z := by
  exact (h.comp_tendsto (official_pUpdate_tendsto z k)).deriv.deriv_eq

def officialCutoffTest {N : ℕ} (R : ℝ) (f : Official.PhaseSpace N → ℝ)
    (z : Official.PhaseSpace N) : ℝ :=
  officialPhaseCutoff R z*f z

theorem officialCutoffTest_smooth {N : ℕ} (R : ℝ)
    (f : Official.PhaseSpace N → ℝ) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (officialCutoffTest R f) :=
  (officialPhaseCutoff_smooth N R).mul hf

theorem officialCutoffTest_compactSupport {N : ℕ} (hN : 0 < N)
    (R : ℝ) (hR : 0 < R) (f : Official.PhaseSpace N → ℝ) :
    HasCompactSupport (officialCutoffTest R f) :=
  (officialPhaseCutoff_compactSupport N hN R hR).mul_right

theorem officialCutoffTest_stationary (N : ℕ) (K lam gam TL TR : ℝ)
    (μ : Measure (Official.PhaseSpace N))
    (hμ : Smooth.IsSmoothHCMEStationaryMeasure N K lam gam TL TR μ)
    (hN : 0 < N) (R : ℝ) (hR : 0 < R)
    (f : Official.PhaseSpace N → ℝ) (hf : ContDiff ℝ ∞ f) :
    (∫ z,Official.hcmeGenerator N K lam gam TL TR (officialCutoffTest R f) z ∂μ)=0 :=
  hμ.2.1 _ (officialCutoffTest_smooth R f hf) (officialCutoffTest_compactSupport hN R hR f)

theorem official_cutoff_generator_eq_of_local_one {N : ℕ}
    (K lam gam TL TR R : ℝ) (f : Official.PhaseSpace N → ℝ)
    (z : Official.PhaseSpace N)
    (hcut : officialPhaseCutoff R =ᶠ[𝓝 z] (fun _ => 1)) :
    Official.hcmeGenerator N K lam gam TL TR (officialCutoffTest R f) z=
      Official.hcmeGenerator N K lam gam TL TR f z := by
  let g := officialCutoffTest R f
  have hlocal : g =ᶠ[𝓝 z] f := by
    filter_upwards [hcut] with w hw
    change officialPhaseCutoff R w*f w=f w
    rw [hw,one_mul]
  have hhere : officialPhaseCutoff R z=1 := hcut.self_of_nhds
  have hswap (j : Fin (N-1)) : g (z.1,Official.swapAdjMomenta N j z.2)=
      f (z.1,Official.swapAdjMomenta N j z.2) := by
    change officialPhaseCutoff R (z.1,Official.swapAdjMomenta N j z.2)*
      f (z.1,Official.swapAdjMomenta N j z.2)=_
    rw [officialPhaseCutoff_swap,hhere,one_mul]
  have hQ (k : Fin N) := official_partialQ_local k g f z hlocal
  have hP (k : Fin N) := official_partialP_local k g f z hlocal
  have hPP (k : Fin N) := official_partialPP_local k g f z hlocal
  change Official.hcmeGenerator N K lam gam TL TR g z=_
  unfold Official.hcmeGenerator
  simp only [hQ,hP,hPP,hswap,hlocal.self_of_nhds]

theorem official_cutoff_generator_eventually_eq {N : ℕ} (K lam gam TL TR : ℝ)
    (f : Official.PhaseSpace N → ℝ) (z : Official.PhaseSpace N) :
    ∀ᶠ n : ℕ in atTop,
      Official.hcmeGenerator N K lam gam TL TR (officialCutoffTest ((n:ℝ)+1) f) z=
        Official.hcmeGenerator N K lam gam TL TR f z := by
  filter_upwards [officialPhaseCutoff_local_one z] with n hn
  exact official_cutoff_generator_eq_of_local_one K lam gam TL TR _ f z hn

theorem official_cutoff_generator_pointwise_limit {N : ℕ} (K lam gam TL TR : ℝ)
    (f : Official.PhaseSpace N → ℝ) (z : Official.PhaseSpace N) :
    Tendsto (fun n : ℕ => Official.hcmeGenerator N K lam gam TL TR
      (officialCutoffTest ((n:ℝ)+1) f) z) atTop
      (𝓝 (Official.hcmeGenerator N K lam gam TL TR f z)) := by
  apply Tendsto.congr' _ tendsto_const_nhds
  filter_upwards [official_cutoff_generator_eventually_eq K lam gam TL TR f z] with n hn
  exact hn.symm

end
end PC631
