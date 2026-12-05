import PC631.OfficialGeneratorLocality

/-! The exact coordinate derivatives of the original generator are the
directional Fréchet derivatives on the original finite phase space.
This identifies the actual generator as a continuous function whenever
its test is smooth, rather than imposing measurability as an independent
assumption. The one-dimensional product identities are also explicit. -/

open MeasureTheory
open scoped ContDiff BigOperators

namespace PC631
noncomputable section

def pc631CoordinateUnit {N : ℕ} (k : Fin N) : Fin N → ℝ :=
  fun i => if i=k then 1 else 0

def pc631QUnit {N : ℕ} (k : Fin N) : Official.PhaseSpace N :=
  (pc631CoordinateUnit k,0)

def pc631PUnit {N : ℕ} (k : Fin N) : Official.PhaseSpace N :=
  (0,pc631CoordinateUnit k)

theorem pc631_update_hasDerivAt {N : ℕ} (p : Fin N → ℝ) (k : Fin N) (t : ℝ) :
    HasDerivAt (fun s : ℝ => Function.update p k s) (pc631CoordinateUnit k) t := by
  have h := (((hasDerivAt_id' t).sub_const (p k)).smul_const
    (pc631CoordinateUnit k)).add_const p
  have he : (fun s : ℝ => (s-p k) • pc631CoordinateUnit k+p) =
      fun s => Function.update p k s := by
    funext s i
    by_cases hi : i=k
    · subst i
      simp [pc631CoordinateUnit,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Function.update_self]
    · simp [pc631CoordinateUnit,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Function.update_of_ne hi,hi]
  simpa only [he,one_smul] using h

theorem pc631_qSlice_hasDerivAt {N : ℕ} (z : Official.PhaseSpace N) (k : Fin N) (t : ℝ) :
    HasDerivAt (fun s : ℝ => (Function.update z.1 k s,z.2)) (pc631QUnit k) t :=
  (pc631_update_hasDerivAt z.1 k t).prodMk (hasDerivAt_const t z.2)

theorem pc631_pSlice_hasDerivAt {N : ℕ} (z : Official.PhaseSpace N) (k : Fin N) (t : ℝ) :
    HasDerivAt (fun s : ℝ => (z.1,Function.update z.2 k s)) (pc631PUnit k) t :=
  (hasDerivAt_const t z.1).prodMk (pc631_update_hasDerivAt z.2 k t)

theorem official_partialQ_eq_fderiv {N : ℕ} (k : Fin N) (f : Official.PhaseSpace N → ℝ)
    (hf : Differentiable ℝ f) (z : Official.PhaseSpace N) :
    Official.partialQ k f z = (fderiv ℝ f z) (pc631QUnit k) := by
  have h := ((hf (Function.update z.1 k (z.1 k),z.2)).hasFDerivAt.comp_hasDerivAt
    (z.1 k) (pc631_qSlice_hasDerivAt z k (z.1 k))).deriv
  simpa only [Function.comp_def,Function.update_eq_self,Prod.eta,Official.partialQ] using h

theorem official_partialP_eq_fderiv {N : ℕ} (k : Fin N) (f : Official.PhaseSpace N → ℝ)
    (hf : Differentiable ℝ f) (z : Official.PhaseSpace N) :
    Official.partialP k f z = (fderiv ℝ f z) (pc631PUnit k) := by
  have h := ((hf (z.1,Function.update z.2 k (z.2 k))).hasFDerivAt.comp_hasDerivAt
    (z.2 k) (pc631_pSlice_hasDerivAt z k (z.2 k))).deriv
  simpa only [Function.comp_def,Function.update_eq_self,Prod.eta,Official.partialP] using h

theorem official_partialQ_smooth {N : ℕ} (k : Fin N) (f : Official.PhaseSpace N → ℝ)
    (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (Official.partialQ k f) := by
  have he : Official.partialQ k f = fun z => (fderiv ℝ f z) (pc631QUnit k) :=
    funext (official_partialQ_eq_fderiv k f (hf.differentiable (by simp)))
  rw [he]
  exact (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem official_partialP_smooth {N : ℕ} (k : Fin N) (f : Official.PhaseSpace N → ℝ)
    (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (Official.partialP k f) := by
  have he : Official.partialP k f = fun z => (fderiv ℝ f z) (pc631PUnit k) :=
    funext (official_partialP_eq_fderiv k f (hf.differentiable (by simp)))
  rw [he]
  exact (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem official_partialPP_eq_partialP {N : ℕ} (k : Fin N) (f : Official.PhaseSpace N → ℝ)
    (hf : Differentiable ℝ f) (z : Official.PhaseSpace N) :
    Official.partialPP k f z = Official.partialP k (Official.partialP k f) z := by
  have he : deriv (fun t : ℝ => f (z.1,Function.update z.2 k t)) =
      fun t => Official.partialP k f (z.1,Function.update z.2 k t) := by
    funext t
    rw [official_partialP_eq_fderiv k f hf]
    exact ((hf _).hasFDerivAt.comp_hasDerivAt t (pc631_pSlice_hasDerivAt z k t)).deriv
  unfold Official.partialPP Official.partialP
  change deriv (deriv (fun t : ℝ => f (z.1,Function.update z.2 k t))) (z.2 k) =
    deriv (fun t : ℝ => Official.partialP k f (z.1,Function.update z.2 k t)) (z.2 k)
  rw [he]

theorem official_partialPP_smooth {N : ℕ} (k : Fin N) (f : Official.PhaseSpace N → ℝ)
    (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (Official.partialPP k f) := by
  have he : Official.partialPP k f = Official.partialP k (Official.partialP k f) :=
    funext (official_partialPP_eq_partialP k f (hf.differentiable (by simp)))
  rw [he]
  exact official_partialP_smooth k _ (official_partialP_smooth k f hf)

theorem official_swap_continuous {N : ℕ} (j : Fin (N-1)) :
    Continuous (fun z : Official.PhaseSpace N => (z.1,Official.swapAdjMomenta N j z.2)) := by
  apply continuous_fst.prodMk
  apply continuous_pi
  intro i
  unfold Official.swapAdjMomenta
  exact (continuous_apply _).comp continuous_snd

theorem official_generator_continuous {N : ℕ} (K lam gam TL TR : ℝ)
    (f : Official.PhaseSpace N → ℝ) (hf : ContDiff ℝ ∞ f) :
    Continuous (Official.hcmeGenerator N K lam gam TL TR f) := by
  have hf' := hf.continuous
  have hQ (k : Fin N) := (official_partialQ_smooth k f hf).continuous
  have hP (k : Fin N) := (official_partialP_smooth k f hf).continuous
  have hPP (k : Fin N) := (official_partialPP_smooth k f hf).continuous
  have hq (i : ℕ) := official_qFixed_continuous N i
  have hexch : Continuous (fun z : Official.PhaseSpace N =>
      gam * ∑ j : Fin (N-1), (f (z.1,Official.swapAdjMomenta N j z.2)-f z)) := by
    apply continuous_const.mul
    apply continuous_finsetSum
    intro j hj
    exact (hf'.comp (official_swap_continuous j)).sub hf'
  have hham : Continuous (fun z : Official.PhaseSpace N => ∑ k : Fin N,
    z.2 k*Official.partialQ k f z+
      K*(Official.qFixed N z.1 (k.1+2)-2*Official.qFixed N z.1 (k.1+1)+
        Official.qFixed N z.1 k.1)*Official.partialP k f z) := by fun_prop
  unfold Official.hcmeGenerator
  by_cases hN : 1 ≤ N
  · simp only [dif_pos hN]
    apply Continuous.add _ hexch
    apply Continuous.add hham
    fun_prop
  · simp only [dif_neg hN]
    exact (hham.add continuous_const).add hexch

theorem pc631_update_smooth {N : ℕ} (p : Fin N → ℝ) (k : Fin N) :
    ContDiff ℝ ∞ (fun t : ℝ => Function.update p k t) :=
  contDiff_update (𝕜 := ℝ) ∞ p k

theorem pc631_qSlice_smooth {N : ℕ} (z : Official.PhaseSpace N) (k : Fin N)
    (f : Official.PhaseSpace N → ℝ) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun t : ℝ => f (Function.update z.1 k t,z.2)) :=
  hf.comp ((pc631_update_smooth z.1 k).prodMk contDiff_const)

theorem pc631_pSlice_smooth {N : ℕ} (z : Official.PhaseSpace N) (k : Fin N)
    (f : Official.PhaseSpace N → ℝ) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun t : ℝ => f (z.1,Function.update z.2 k t)) :=
  hf.comp (contDiff_const.prodMk (pc631_update_smooth z.2 k))

theorem pc631_deriv2_mul (u v : ℝ → ℝ) (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (t : ℝ) :
    deriv (deriv (fun s => u s*v s)) t =
      deriv (deriv u) t*v t+2*deriv u t*deriv v t+u t*deriv (deriv v) t := by
  obtain ⟨hU,hDU⟩ := contDiff_infty_iff_deriv.mp hu
  obtain ⟨hV,hDV⟩ := contDiff_infty_iff_deriv.mp hv
  have hDU' := (contDiff_infty_iff_deriv.mp hDU).1
  have hDV' := (contDiff_infty_iff_deriv.mp hDV).1
  have he : deriv (fun s => u s*v s) =
      fun s => deriv u s*v s+u s*deriv v s := by
    funext s
    exact deriv_mul (hU s) (hV s)
  rw [he]
  have h := (((hDU' t).hasDerivAt.mul (hV t).hasDerivAt).add
    ((hU t).hasDerivAt.mul (hDV' t).hasDerivAt)).deriv
  convert h using 1 <;> ring

theorem official_partialQ_mul {N : ℕ} (k : Fin N) (f g : Official.PhaseSpace N → ℝ)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (z : Official.PhaseSpace N) :
    Official.partialQ k (fun z => f z*g z) z =
      Official.partialQ k f z*g z+f z*Official.partialQ k g z := by
  have hu := (pc631_qSlice_smooth z k f hf).differentiable (by simp) (z.1 k)
  have hv := (pc631_qSlice_smooth z k g hg).differentiable (by simp) (z.1 k)
  simpa only [Official.partialQ,Function.update_eq_self,Prod.eta] using deriv_fun_mul hu hv

theorem official_partialP_mul {N : ℕ} (k : Fin N) (f g : Official.PhaseSpace N → ℝ)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (z : Official.PhaseSpace N) :
    Official.partialP k (fun z => f z*g z) z =
      Official.partialP k f z*g z+f z*Official.partialP k g z := by
  have hu := (pc631_pSlice_smooth z k f hf).differentiable (by simp) (z.2 k)
  have hv := (pc631_pSlice_smooth z k g hg).differentiable (by simp) (z.2 k)
  simpa only [Official.partialP,Function.update_eq_self,Prod.eta] using deriv_fun_mul hu hv

theorem official_partialPP_mul {N : ℕ} (k : Fin N) (f g : Official.PhaseSpace N → ℝ)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (z : Official.PhaseSpace N) :
    Official.partialPP k (fun z => f z*g z) z =
      Official.partialPP k f z*g z+2*Official.partialP k f z*Official.partialP k g z+
        f z*Official.partialPP k g z := by
  have hu := pc631_pSlice_smooth z k f hf
  have hv := pc631_pSlice_smooth z k g hg
  simpa only [Official.partialPP,Official.partialP,Function.update_eq_self,Prod.eta] using
    pc631_deriv2_mul _ _ hu hv (z.2 k)

theorem official_cutoff_generator_measurable {N : ℕ} (K lam gam TL TR R : ℝ)
    (f : Official.PhaseSpace N → ℝ) (hf : ContDiff ℝ ∞ f) :
    Measurable (Official.hcmeGenerator N K lam gam TL TR (officialCutoffTest R f)) :=
  (official_generator_continuous K lam gam TL TR _ (officialCutoffTest_smooth R f hf)).measurable

end
end PC631
