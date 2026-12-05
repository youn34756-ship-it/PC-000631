import PC631.OfficialCutoffDerivativeBounds
import PC631.OfficialGeneratorProduct
import PC631.OfficialGeneratorDomination

/-! A concrete growth estimate for the original HCME generator. The
growth predicate keeps track of the drift-weighted first derivatives.
It must still be instantiated for the actual quadratic and quartic
coordinate polynomials; it is not a new physical assumption. -/

open MeasureTheory
open scoped BigOperators ContDiff

namespace PC631
noncomputable section

def pc631GrowthWeight {N : ℕ} (z : Official.PhaseSpace N) : ℝ :=
  1+‖z‖^4

theorem pc631GrowthWeight_nonneg {N : ℕ} (z : Official.PhaseSpace N) :
    0 ≤ pc631GrowthWeight z := by
  unfold pc631GrowthWeight
  positivity

def PC631QuarticControl {N : ℕ} (C : ℝ) (f : Official.PhaseSpace N → ℝ) : Prop :=
  0 ≤ C ∧ ∀ z, |f z| ≤ C*pc631GrowthWeight z ∧
    ∀ k : Fin N,
      |Official.partialQ k f z| ≤ C*pc631GrowthWeight z ∧
      ‖z‖* |Official.partialQ k f z| ≤ C*pc631GrowthWeight z ∧
      |Official.partialP k f z| ≤ C*pc631GrowthWeight z ∧
      ‖z‖* |Official.partialP k f z| ≤ C*pc631GrowthWeight z ∧
      |Official.partialPP k f z| ≤ C*pc631GrowthWeight z

theorem pc631_coordinate_abs_le_norm {N : ℕ} (z : Official.PhaseSpace N) (k : Fin N) :
    |z.1 k| ≤ ‖z‖ ∧ |z.2 k| ≤ ‖z‖ := by
  obtain ⟨hq,hp⟩ := norm_prod_le_iff.mp (le_refl ‖z‖)
  rw [← Real.norm_eq_abs,← Real.norm_eq_abs]
  exact ⟨(norm_le_pi_norm z.1 k).trans hq,(norm_le_pi_norm z.2 k).trans hp⟩

theorem pc631_qFixed_abs_le_norm {N : ℕ} (z : Official.PhaseSpace N) (i : ℕ) :
    |Official.qFixed N z.1 i| ≤ ‖z‖ := by
  by_cases hi : 1≤i ∧ i≤N
  · rw [Official.qFixed,dif_pos hi]
    exact (pc631_coordinate_abs_le_norm z _).1
  · simp [Official.qFixed,hi,norm_nonneg]

theorem pc631_force_abs_le_norm {N : ℕ} (z : Official.PhaseSpace N) (k : Fin N) :
    |Official.qFixed N z.1 (k.1+2)-2*Official.qFixed N z.1 (k.1+1)+
      Official.qFixed N z.1 k.1| ≤ 4*‖z‖ := by
  have h1 := pc631_qFixed_abs_le_norm z (k.1+2)
  have h2 := pc631_qFixed_abs_le_norm z (k.1+1)
  have h3 := pc631_qFixed_abs_le_norm z k.1
  calc
    _ ≤ |Official.qFixed N z.1 (k.1+2)-2*Official.qFixed N z.1 (k.1+1)| + 
        |Official.qFixed N z.1 k.1| := abs_add_le _ _
    _ ≤ (|Official.qFixed N z.1 (k.1+2)| + 
        |2*Official.qFixed N z.1 (k.1+1)|)+ |Official.qFixed N z.1 k.1| :=
      add_le_add_right (show |Official.qFixed N z.1 (k.1+2)-2*Official.qFixed N z.1 (k.1+1)| ≤
        |Official.qFixed N z.1 (k.1+2)| + |2*Official.qFixed N z.1 (k.1+1)| by
          simpa only [sub_eq_add_neg,abs_neg] using abs_add_le
            (Official.qFixed N z.1 (k.1+2)) (-(2*Official.qFixed N z.1 (k.1+1)))) _
    _ ≤ 4*‖z‖ := by
      rw [abs_mul,show |(2:ℝ)|=2 by norm_num]
      linarith

theorem pc631_swap_norm_le {N : ℕ} (z : Official.PhaseSpace N) (j : Fin (N-1)) :
    ‖(z.1,Official.swapAdjMomenta N j z.2)‖ ≤ ‖z‖ := by
  obtain ⟨hq,hp⟩ := norm_prod_le_iff.mp (le_refl ‖z‖)
  apply norm_prod_le_iff.mpr
  refine ⟨hq,?_⟩
  unfold Official.swapAdjMomenta
  exact (pi_norm_comp_le _ _).trans hp

theorem pc631_swap_growth_le {N : ℕ} (z : Official.PhaseSpace N) (j : Fin (N-1)) :
    pc631GrowthWeight (z.1,Official.swapAdjMomenta N j z.2) ≤ pc631GrowthWeight z := by
  unfold pc631GrowthWeight
  exact add_le_add_left (pow_le_pow_left₀ (norm_nonneg _) (pc631_swap_norm_le z j) 4) _

theorem pc631_cutoff_first_bound (a b x y D B : ℝ)
    (ha : |a| ≤ D) (hb : |b| ≤ 1) (hx : |x| ≤ B) (hy : |y| ≤ B)
    (hD : 0≤D) :
    |a*x+b*y| ≤ (D+1)*B := by
  calc
    _ ≤ |a*x| + |b*y| := abs_add_le _ _
    _ = |a| * |x| + |b| * |y| := by rw [abs_mul,abs_mul]
    _ ≤ D*B+1*B := add_le_add
      (mul_le_mul ha hx (abs_nonneg _) hD)
      (mul_le_mul hb hy (abs_nonneg _) (by norm_num))
    _ = _ := by ring

theorem pc631_cutoff_weighted_first_bound (a b x y w D B : ℝ)
    (hw : 0≤w) (ha : w* |a| ≤ D) (hb : |b| ≤ 1)
    (hx : |x| ≤ B) (hy : w* |y| ≤ B) (hD : 0≤D) :
    w* |a*x+b*y| ≤ (D+1)*B := by
  calc
    _ ≤ w*(|a*x| + |b*y|) := mul_le_mul_of_nonneg_left (abs_add_le _ _) hw
    _ = (w* |a|)* |x| + |b| * (w* |y|) := by rw [abs_mul,abs_mul]; ring
    _ ≤ D*B+1*B := add_le_add
      (mul_le_mul ha hx (abs_nonneg _) hD)
      (mul_le_mul hb hy (mul_nonneg hw (abs_nonneg _)) (by norm_num))
    _ = _ := by ring

theorem pc631_cutoff_second_bound (a b c x y z M B : ℝ)
    (hM : 0≤M) (ha : |a| ≤ 11*M) (hb : |b| ≤ 3*M) (hc : |c| ≤ 1)
    (hx : |x| ≤ B) (hy : |y| ≤ B) (hz : |z| ≤ B) :
    |a*x+2*b*y+c*z| ≤ (17*M+1)*B := by
  calc
    _ ≤ |a*x+2*b*y| + |c*z| := abs_add_le _ _
    _ ≤ |a*x| + |2*b*y| + |c*z| := add_le_add_right (abs_add_le _ _) _
    _ = |a| * |x| + 2* |b| * |y| + |c| * |z| := by
      simp only [abs_mul,show |(2:ℝ)|=2 by norm_num]
    _ ≤ (11*M)*B+(2*(3*M))*B+1*B := by
      exact add_le_add (add_le_add (mul_le_mul ha hx (abs_nonneg _) (by positivity))
        (mul_le_mul (mul_le_mul_of_nonneg_left hb (by norm_num)) hy
          (abs_nonneg _) (by positivity)))
        (mul_le_mul hc hz (abs_nonneg _) (by norm_num))
    _ = _ := by ring

theorem official_cutoff_quartic_control (N : ℕ) (hN : 0<N)
    (f : Official.PhaseSpace N → ℝ) (hf : ContDiff ℝ ∞ f)
    (C : ℝ) (hC : PC631QuarticControl C f) :
    ∃ D : ℝ, 0≤D ∧ ∀ R : ℝ, 1≤R → PC631QuarticControl D (officialCutoffTest R f) := by
  obtain ⟨M,hM,hm⟩ := official_cutoff_partial_bounds N hN
  let D := (17*M+1)*C
  have hD : 0≤D := by
    have := hC.1
    dsimp [D]
    positivity
  refine ⟨D,hD,?_⟩
  intro R hR
  refine ⟨hD,?_⟩
  intro z
  let B := C*pc631GrowthWeight z
  have hB : 0≤B := mul_nonneg hC.1 (pc631GrowthWeight_nonneg z)
  have hDweight : (17*M+1)*B=D*pc631GrowthWeight z := by dsimp [D,B]; ring
  have hBsmall : B≤D*pc631GrowthWeight z := by
    rw [← hDweight]
    nlinarith [mul_nonneg hM hB]
  have hB3 : (3*M+1)*B≤D*pc631GrowthWeight z := by
    rw [← hDweight]
    nlinarith [mul_nonneg hM hB]
  have hB4 : (4*M+1)*B≤D*pc631GrowthWeight z := by
    rw [← hDweight]
    nlinarith [mul_nonneg hM hB]
  have hχ : |officialPhaseCutoff R z| ≤ 1 := by
    rw [abs_of_nonneg (officialPhaseCutoff_nonneg R z)]
    exact officialPhaseCutoff_le_one R z
  have hfz : |f z| ≤ B := (hC.2 z).1
  constructor
  · change |officialPhaseCutoff R z*f z| ≤ D*pc631GrowthWeight z
    rw [abs_mul]
    exact (mul_le_mul hχ hfz (abs_nonneg _) (by norm_num)).trans
      (by simpa only [one_mul] using hBsmall)
  intro k
  obtain ⟨hQ,hQw,hP,hPw,hPP⟩ := (hC.2 z).2 k
  obtain ⟨cQ,cQw,cP,cPw,cPP⟩ := hm R hR z k
  have hs := officialPhaseCutoff_smooth N R
  have eQ := official_partialQ_mul k (officialPhaseCutoff R) f hs hf z
  have eP := official_partialP_mul k (officialPhaseCutoff R) f hs hf z
  have ePP := official_partialPP_mul k (officialPhaseCutoff R) f hs hf z
  change
    |Official.partialQ k (fun w => officialPhaseCutoff R w*f w) z| ≤ _ ∧
    ‖z‖* |Official.partialQ k (fun w => officialPhaseCutoff R w*f w) z| ≤ _ ∧
    |Official.partialP k (fun w => officialPhaseCutoff R w*f w) z| ≤ _ ∧
    ‖z‖* |Official.partialP k (fun w => officialPhaseCutoff R w*f w) z| ≤ _ ∧
    |Official.partialPP k (fun w => officialPhaseCutoff R w*f w) z| ≤ _
  rw [eQ,eP,ePP]
  exact ⟨(pc631_cutoff_first_bound _ _ _ _ _ B cQ hχ hfz hQ (by positivity)).trans hB3,
    (pc631_cutoff_weighted_first_bound _ _ _ _ _ _ B (norm_nonneg _) cQw hχ hfz hQw
      (by positivity)).trans hB4,
    (pc631_cutoff_first_bound _ _ _ _ _ B cP hχ hfz hP (by positivity)).trans hB3,
    (pc631_cutoff_weighted_first_bound _ _ _ _ _ _ B (norm_nonneg _) cPw hχ hfz hPw
      (by positivity)).trans hB4,
    (pc631_cutoff_second_bound _ _ _ _ _ _ M B hM cPP cP hχ hfz hP hPP).trans_eq hDweight⟩

def pc631GeneratorGrowthFactor (N : ℕ) (K lam gam TL TR : ℝ) : ℝ :=
  (N:ℝ)*(1+4* |K|)+ |lam| * (2+ |TL| + |TR|)+2* |gam| * ((N-1:ℕ):ℝ)

theorem pc631GeneratorGrowthFactor_nonneg (N : ℕ) (K lam gam TL TR : ℝ) :
    0≤pc631GeneratorGrowthFactor N K lam gam TL TR := by
  unfold pc631GeneratorGrowthFactor
  positivity

theorem official_generator_growth_bound (N : ℕ) (hN : 0<N)
    (K lam gam TL TR D : ℝ) (g : Official.PhaseSpace N → ℝ)
    (hD : PC631QuarticControl D g) (z : Official.PhaseSpace N) :
    |Official.hcmeGenerator N K lam gam TL TR g z| ≤
      pc631GeneratorGrowthFactor N K lam gam TL TR*D*pc631GrowthWeight z := by
  let B := D*pc631GrowthWeight z
  let F (k : Fin N) := Official.qFixed N z.1 (k.1+2)-
    2*Official.qFixed N z.1 (k.1+1)+Official.qFixed N z.1 k.1
  have hB : 0≤B := mul_nonneg hD.1 (pc631GrowthWeight_nonneg z)
  have hham (k : Fin N) :
      |z.2 k*Official.partialQ k g z + K*F k*Official.partialP k g z| ≤
      (1+4* |K|)*B := by
    obtain ⟨hQ,hQw,hP,hPw,hPP⟩ := (hD.2 z).2 k
    have hp : |z.2 k*Official.partialQ k g z| ≤ B := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_right (pc631_coordinate_abs_le_norm z k).2
        (abs_nonneg _)).trans hQw
    have hF : |K*F k*Official.partialP k g z| ≤ 4* |K| * B := by
      calc
        _ = |K| * (|F k| * |Official.partialP k g z|) := by rw [abs_mul,abs_mul]; ring
        _ ≤ |K| * ((4*‖z‖)* |Official.partialP k g z|) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (pc631_force_abs_le_norm z k) (abs_nonneg _))
            (abs_nonneg _)
        _ = (4* |K|)*(‖z‖* |Official.partialP k g z|) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hPw (by positivity)
    calc
      _ ≤ |z.2 k*Official.partialQ k g z| + |K*F k*Official.partialP k g z| := abs_add_le _ _
      _ ≤ B+4* |K| * B := add_le_add hp hF
      _ = _ := by ring
  let A := ∑ k : Fin N, z.2 k*Official.partialQ k g z+K*F k*Official.partialP k g z
  have hA : |A| ≤ (N:ℝ)*((1+4* |K|)*B) := by
    dsimp [A]
    calc
      _ ≤ ∑ k : Fin N, |z.2 k*Official.partialQ k g z+K*F k*Official.partialP k g z| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Fin N, (1+4* |K|)*B := Finset.sum_le_sum (fun k _ => hham k)
      _ = _ := by simp
  let L : Fin N := ⟨0,hN⟩
  let R : Fin N := ⟨N-1,by omega⟩
  let H (k : Fin N) (T : ℝ) :=
    -z.2 k*Official.partialP k g z+T*Official.partialPP k g z
  have hbath (k : Fin N) (T : ℝ) : |H k T| ≤ (1+ |T|)*B := by
    obtain ⟨hQ,hQw,hP,hPw,hPP⟩ := (hD.2 z).2 k
    have hp : |-z.2 k*Official.partialP k g z| ≤ B := by
      rw [abs_mul,abs_neg]
      exact (mul_le_mul_of_nonneg_right (pc631_coordinate_abs_le_norm z k).2
        (abs_nonneg _)).trans hPw
    have hT : |T*Official.partialPP k g z| ≤ |T| * B := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left hPP (abs_nonneg _)
    calc
      _ ≤ |-z.2 k*Official.partialP k g z| + |T*Official.partialPP k g z| := abs_add_le _ _
      _ ≤ B+ |T| * B := add_le_add hp hT
      _ = _ := by ring
  let Bath := lam*H L TL+lam*H R TR
  have hBath : |Bath| ≤ |lam| * (2+ |TL| + |TR|)*B := by
    calc
      _ ≤ |lam*H L TL| + |lam*H R TR| := abs_add_le _ _
      _ = |lam| * |H L TL| + |lam| * |H R TR| := by rw [abs_mul,abs_mul]
      _ ≤ |lam| * ((1+ |TL|)*B)+ |lam| * ((1+ |TR|)*B) :=
        add_le_add (mul_le_mul_of_nonneg_left (hbath L TL) (abs_nonneg _))
          (mul_le_mul_of_nonneg_left (hbath R TR) (abs_nonneg _))
      _ = _ := by ring
  let J (j : Fin (N-1)) := g (z.1,Official.swapAdjMomenta N j z.2)-g z
  have hJ (j : Fin (N-1)) : |J j| ≤ 2*B := by
    have hswap : |g (z.1,Official.swapAdjMomenta N j z.2)| ≤ B :=
      ((hD.2 (z.1,Official.swapAdjMomenta N j z.2)).1).trans
        (mul_le_mul_of_nonneg_left (pc631_swap_growth_le z j) hD.1)
    calc
      _ ≤ |g (z.1,Official.swapAdjMomenta N j z.2)| + |g z| := by
        simpa only [sub_eq_add_neg,abs_neg] using abs_add_le
          (g (z.1,Official.swapAdjMomenta N j z.2)) (-g z)
      _ ≤ B+B := add_le_add hswap (hD.2 z).1
      _ = _ := by ring
  have hJs : |∑ j : Fin (N-1), J j| ≤ ((N-1:ℕ):ℝ)*(2*B) := by
    calc
      _ ≤ ∑ j : Fin (N-1), |J j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Fin (N-1), 2*B := Finset.sum_le_sum (fun j _ => hJ j)
      _ = _ := by simp
  have hEx : |gam*(∑ j : Fin (N-1), J j)| ≤ 
      2* |gam| * ((N-1:ℕ):ℝ)*B := by
    rw [abs_mul]
    calc
      _ ≤ |gam| * (((N-1:ℕ):ℝ)*(2*B)) :=
        mul_le_mul_of_nonneg_left hJs (abs_nonneg _)
      _ = _ := by ring
  unfold Official.hcmeGenerator
  simp only [dif_pos (show 1≤N by omega)]
  change |A+Bath+gam*(∑ j : Fin (N-1), J j)| ≤ _
  calc
    _ ≤ |A+Bath| + |gam*(∑ j : Fin (N-1), J j)| := abs_add_le _ _
    _ ≤ |A| + |Bath| + |gam*(∑ j : Fin (N-1), J j)| :=
      add_le_add_right (abs_add_le _ _) _
    _ ≤ (N:ℝ)*((1+4* |K|)*B)+ |lam| * (2+ |TL| + |TR|)*B+
        2* |gam| * ((N-1:ℕ):ℝ)*B := add_le_add (add_le_add hA hBath) hEx
    _ = _ := by unfold pc631GeneratorGrowthFactor; dsimp [B]; ring

/-- The exact generator stationarity identity extends to every smooth
test for which the quartic control has actually been established. -/
theorem official_generator_mean_of_quartic_control (N : ℕ)
    (K lam gam TL TR C : ℝ) (μ : Measure (Official.PhaseSpace N))
    (hμ : Smooth.IsSmoothHCMEStationaryMeasure N K lam gam TL TR μ)
    (hK : 0<K) (hN : 0<N)
    (f : Official.PhaseSpace N → ℝ) (hf : ContDiff ℝ ∞ f)
    (hC : PC631QuarticControl C f) :
    (∫ z, Official.hcmeGenerator N K lam gam TL TR f z ∂μ)=0 := by
  obtain ⟨D,hD,hd⟩ := official_cutoff_quartic_control N hN f hf C hC
  apply official_generator_mean_of_cutoff_domination N K lam gam TL TR
    (pc631GeneratorGrowthFactor N K lam gam TL TR*D) μ hμ hK hN f hf
  · intro n
    exact (official_cutoff_generator_measurable K lam gam TL TR ((n:ℝ)+1) f hf).aestronglyMeasurable
  · intro n
    filter_upwards [] with z
    rw [Real.norm_eq_abs]
    exact official_generator_growth_bound N hN K lam gam TL TR D _
      (hd ((n:ℝ)+1) (by positivity)) z

end
end PC631
