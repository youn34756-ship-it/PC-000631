import PC631.OfficialTarget

/-! Fourth moments of all phase coordinates follow from the exact
stationary-measure definition in the problem. In particular the missing
leftmost stretch in the one-sided local energies is not an extra moment
hypothesis. This is the integrability input for smooth cutoff arguments. -/

open MeasureTheory Set
open scoped BigOperators

namespace PC631
noncomputable section

theorem official_qFixed_continuous (N i : ℕ) :
    Continuous (fun z : Official.PhaseSpace N => Official.qFixed N z.1 i) := by
  by_cases h : 1 ≤ i ∧ i ≤ N
  · simp only [Official.qFixed,dif_pos h]
    exact (continuous_apply _).comp continuous_fst
  · simp only [Official.qFixed,dif_neg h]
    exact continuous_const

theorem official_stretch_continuous (N i : ℕ) :
    Continuous (fun z : Official.PhaseSpace N =>
      Official.qFixed N z.1 (i+1)-Official.qFixed N z.1 i) :=
  (official_qFixed_continuous N (i+1)).sub (official_qFixed_continuous N i)

theorem pc631_fourth_sub_le (a b : ℝ) : (a-b)^4 ≤ 8*(a^4+b^4) := by
  have h : (a-b)^2 ≤ 2*(a^2+b^2) := by nlinarith [sq_nonneg (a+b)]
  have h' : ((a-b)^2)^2 ≤ (2*(a^2+b^2))^2 := by
    exact pow_le_pow_left₀ (sq_nonneg _) h 2
  nlinarith [sq_nonneg (a^2-b^2)]

theorem official_momentum_fourth_integrable (N : ℕ) (K lam gam TL TR : ℝ)
    (μ : Measure (Official.PhaseSpace N))
    (hμ : Official.IsHCMEStationaryMeasure N K lam gam TL TR μ)
    (hK : 0 < K) (i : Fin N) :
    Integrable (fun z => (z.2 i)^4) μ := by
  have hiN := i.isLt
  have he := hμ.2.2 (i.val+1) (by omega) (by omega)
  apply (he.const_mul 4).mono' (((continuous_apply i).comp continuous_snd).pow 4).aestronglyMeasurable
  filter_upwards [] with z
  rw [Real.norm_eq_abs]
  change |(z.2 i)^4| ≤ 4*(Official.localEnergy N K (i.val+1) z)^2
  rw [abs_of_nonneg (by positivity)]
  have hi : 1 ≤ i.val+1 ∧ i.val+1 ≤ N := by omega
  have hidx : (⟨i.val+1-1,by omega⟩ : Fin N)=i := by
    apply Fin.ext
    simp
  unfold Official.localEnergy
  rw [dif_pos hi,hidx]
  have hk : 0 ≤ K*(Official.qFixed N z.1 (i.val+1+1)-Official.qFixed N z.1 (i.val+1))^2/2 := by positivity
  have h : (z.2 i)^2 ≤ 2*((z.2 i)^2/2+
      K*(Official.qFixed N z.1 (i.val+1+1)-Official.qFixed N z.1 (i.val+1))^2/2) := by linarith
  have hs := pow_le_pow_left₀ (sq_nonneg (z.2 i)) h 2
  nlinarith only [hs]

theorem official_stretch_fourth_integrable (N : ℕ) (K lam gam TL TR : ℝ)
    (μ : Measure (Official.PhaseSpace N))
    (hμ : Official.IsHCMEStationaryMeasure N K lam gam TL TR μ)
    (hK : 0 < K) (i : ℕ) (hi : 1 ≤ i) (hj : i ≤ N) :
    Integrable (fun z => (Official.qFixed N z.1 (i+1)-Official.qFixed N z.1 i)^4) μ := by
  have he := hμ.2.2 i hi hj
  apply (he.const_mul ((2/K)^2)).mono' ((official_stretch_continuous N i).pow 4).aestronglyMeasurable
  filter_upwards [] with z
  change |(Official.qFixed N z.1 (i+1)-Official.qFixed N z.1 i)^4| ≤ (2/K)^2*(Official.localEnergy N K i z)^2
  rw [abs_of_nonneg (by positivity)]
  let d := Official.qFixed N z.1 (i+1)-Official.qFixed N z.1 i
  let p := z.2 ⟨i-1,by omega⟩
  have heq : Official.localEnergy N K i z=p^2/2+K*d^2/2 := by
    unfold Official.localEnergy
    rw [dif_pos ⟨hi,hj⟩]
  rw [heq]
  change d^4 ≤ (2/K)^2*(p^2/2+K*d^2/2)^2
  have h : d^2 ≤ (2/K)*(p^2/2+K*d^2/2) := by
    have he : (2/K)*(p^2/2+K*d^2/2)=p^2/K+d^2 := by field_simp [hK.ne']; ring
    rw [he]
    have hp : 0 ≤ p^2/K := div_nonneg (sq_nonneg p) hK.le
    linarith
  have hs := pow_le_pow_left₀ (sq_nonneg d) h 2
  simpa only [mul_pow,pow_mul] using hs

theorem official_qFixed_fourth_integrable (N : ℕ) (K lam gam TL TR : ℝ)
    (μ : Measure (Official.PhaseSpace N))
    (hμ : Official.IsHCMEStationaryMeasure N K lam gam TL TR μ)
    (hK : 0 < K) (i : ℕ) (hi : 1 ≤ i) (hj : i ≤ N+1) :
    Integrable (fun z => (Official.qFixed N z.1 i)^4) μ := by
  letI : IsProbabilityMeasure μ := hμ.1
  have haux (d : ℕ) (hd : d ≤ N) :
      Integrable (fun z => (Official.qFixed N z.1 (N+1-d))^4) μ := by
    induction d with
    | zero =>
      have he : (fun z : Official.PhaseSpace N => (Official.qFixed N z.1 (N+1-0))^4)=
          (fun _ => (0:ℝ)) := by
        funext z
        simp [Official.qFixed,show ¬(1 ≤ N+1 ∧ N+1 ≤ N) by omega]
      rw [he]
      exact integrable_const 0
    | succ d ih =>
      let k := N+1-(d+1)
      have hk : 1 ≤ k ∧ k ≤ N := by dsimp [k]; omega
      have hk' : k+1=N+1-d := by dsimp [k]; omega
      have hn : Integrable (fun z => (Official.qFixed N z.1 (k+1))^4) μ := by
        rw [hk']
        exact ih (by omega)
      have hr := official_stretch_fourth_integrable N K lam gam TL TR μ hμ hK k hk.1 hk.2
      have hm := (hn.add hr).const_mul (8:ℝ)
      apply hm.mono' ((official_qFixed_continuous N k).pow 4).aestronglyMeasurable
      filter_upwards [] with z
      change |(Official.qFixed N z.1 k)^4| ≤ 8*((Official.qFixed N z.1 (k+1))^4+(Official.qFixed N z.1 (k+1)-Official.qFixed N z.1 k)^4)
      rw [abs_of_nonneg (by positivity)]
      change (Official.qFixed N z.1 k)^4 ≤ 8*((Official.qFixed N z.1 (k+1))^4+
        (Official.qFixed N z.1 (k+1)-Official.qFixed N z.1 k)^4)
      have hh := pc631_fourth_sub_le (Official.qFixed N z.1 (k+1))
        (Official.qFixed N z.1 (k+1)-Official.qFixed N z.1 k)
      simpa only [sub_sub_cancel] using hh
  have h := haux (N+1-i) (by omega)
  rwa [show N+1-(N+1-i)=i by omega] at h

theorem official_position_fourth_integrable (N : ℕ) (K lam gam TL TR : ℝ)
    (μ : Measure (Official.PhaseSpace N))
    (hμ : Official.IsHCMEStationaryMeasure N K lam gam TL TR μ)
    (hK : 0 < K) (i : Fin N) :
    Integrable (fun z => (z.1 i)^4) μ := by
  have hiN := i.isLt
  have h := official_qFixed_fourth_integrable N K lam gam TL TR μ hμ hK
    (i.val+1) (by omega) (by omega)
  have hi : 1 ≤ i.val+1 ∧ i.val+1 ≤ N := by omega
  have hidx : (⟨i.val+1-1,by omega⟩ : Fin N)=i := by
    apply Fin.ext
    simp
  simpa only [Official.qFixed,dif_pos hi,hidx] using h

theorem official_phase_norm_fourth_integrable (N : ℕ) (K lam gam TL TR : ℝ)
    (μ : Measure (Official.PhaseSpace N))
    (hμ : Official.IsHCMEStationaryMeasure N K lam gam TL TR μ)
    (hK : 0 < K) (hN : 0 < N) :
    Integrable (fun z => ‖z‖^4) μ := by
  letI : Nonempty (Fin N) := ⟨⟨0,hN⟩⟩
  have hq : Integrable (fun z : Official.PhaseSpace N => ∑ i : Fin N,(z.1 i)^4) μ :=
    integrable_finsetSum Finset.univ (fun i _ =>
      official_position_fourth_integrable N K lam gam TL TR μ hμ hK i)
  have hp : Integrable (fun z : Official.PhaseSpace N => ∑ i : Fin N,(z.2 i)^4) μ :=
    integrable_finsetSum Finset.univ (fun i _ =>
      official_momentum_fourth_integrable N K lam gam TL TR μ hμ hK i)
  apply (hq.add hp).mono' (continuous_norm.pow 4).aestronglyMeasurable
  filter_upwards [] with z
  change |‖z‖^4| ≤ (∑ k : Fin N,(z.1 k)^4)+(∑ k : Fin N,(z.2 k)^4)
  rw [abs_of_nonneg (by positivity)]
  obtain ⟨i,hi⟩ := (IsGreatest.pi_norm z.1).1
  obtain ⟨j,hj⟩ := (IsGreatest.pi_norm z.2).1
  change ‖z.1 i‖ = ‖z.1‖ at hi
  change ‖z.2 j‖ = ‖z.2‖ at hj
  have hqi : ‖z.1‖^4=(z.1 i)^4 := by
    rw [← hi,Real.norm_eq_abs,← abs_pow,abs_of_nonneg (by positivity)]
  have hpj : ‖z.2‖^4=(z.2 j)^4 := by
    rw [← hj,Real.norm_eq_abs,← abs_pow,abs_of_nonneg (by positivity)]
  have hqa : (z.1 i)^4 ≤ ∑ k : Fin N,(z.1 k)^4 :=
    Finset.single_le_sum (f := fun k : Fin N => (z.1 k)^4) (fun k _ => by positivity) (Finset.mem_univ i)
  have hpa : (z.2 j)^4 ≤ ∑ k : Fin N,(z.2 k)^4 :=
    Finset.single_le_sum (f := fun k : Fin N => (z.2 k)^4) (fun k _ => by positivity) (Finset.mem_univ j)
  change (max ‖z.1‖ ‖z.2‖)^4 ≤ (∑ k : Fin N,(z.1 k)^4)+(∑ k : Fin N,(z.2 k)^4)
  rw [max_def]
  split_ifs
  · rw [hpj]
    exact hpa.trans (le_add_of_nonneg_left (Finset.sum_nonneg (fun k _ => by positivity)))
  · rw [hqi]
    exact hqa.trans (le_add_of_nonneg_right (Finset.sum_nonneg (fun k _ => by positivity)))

end
end PC631
