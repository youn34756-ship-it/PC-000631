import PC631.OfficialQuarticControl

/-! Weighted degree bounds for actual phase-space coordinate polynomials.
First derivatives lose one power and second derivatives lose two powers.
A polynomial expression of degree at most four therefore satisfies the
quartic control needed by the corrected smooth stationary predicate. -/

open MeasureTheory
open scoped ContDiff

namespace PC631
noncomputable section

def pc631DegreeWeight {N : ℕ} (z : Official.PhaseSpace N) : ℝ := 1+‖z‖

theorem pc631DegreeWeight_one_le {N : ℕ} (z : Official.PhaseSpace N) :
    1≤pc631DegreeWeight z := by
  unfold pc631DegreeWeight
  linarith [norm_nonneg z]

theorem pc631DegreeWeight_nonneg {N : ℕ} (z : Official.PhaseSpace N) :
    0≤pc631DegreeWeight z := by
  unfold pc631DegreeWeight
  positivity

def PC631DegreeBound {N : ℕ} (d : ℕ) (C : ℝ)
    (f : Official.PhaseSpace N → ℝ) : Prop :=
  0≤C ∧ ContDiff ℝ ∞ f ∧ ∀ z,
    |f z| ≤ C*(pc631DegreeWeight z)^d ∧
    ∀ k : Fin N,
      pc631DegreeWeight z* |Official.partialQ k f z| ≤ C*(pc631DegreeWeight z)^d ∧
      pc631DegreeWeight z* |Official.partialP k f z| ≤ C*(pc631DegreeWeight z)^d ∧
      (pc631DegreeWeight z)^2* |Official.partialPP k f z| ≤ C*(pc631DegreeWeight z)^d

theorem pc631_degree_mono {N d e : ℕ} {C : ℝ} {f : Official.PhaseSpace N → ℝ}
    (hde : d≤e) (h : PC631DegreeBound d C f) : PC631DegreeBound e C f := by
  refine ⟨h.1,h.2.1,?_⟩
  intro z
  have hw : (pc631DegreeWeight z)^d≤(pc631DegreeWeight z)^e :=
    pow_le_pow_right₀ (pc631DegreeWeight_one_le z) hde
  have hB := mul_le_mul_of_nonneg_left hw h.1
  refine ⟨(h.2.2 z).1.trans hB,?_⟩
  intro k
  obtain ⟨hq,hp,hpp⟩ := (h.2.2 z).2 k
  exact ⟨hq.trans hB,hp.trans hB,hpp.trans hB⟩

theorem pc631_degree_const {N : ℕ} (c : ℝ) :
    PC631DegreeBound 0 |c| (fun _ : Official.PhaseSpace N => c) := by
  refine ⟨abs_nonneg _,contDiff_const,?_⟩
  intro z
  constructor
  · simp
  intro k
  simp [Official.partialQ,Official.partialP,Official.partialPP,abs_nonneg]

theorem pc631_q_coordinate_partials {N : ℕ} (i k : Fin N) (z : Official.PhaseSpace N) :
    Official.partialQ k (fun w => w.1 i) z=(if i=k then 1 else 0) ∧
    Official.partialP k (fun w => w.1 i) z=0 ∧
    Official.partialPP k (fun w => w.1 i) z=0 := by
  constructor
  · by_cases hi : i=k
    · subst i
      simp [Official.partialQ,Function.update_self,deriv_id]
    · simp [Official.partialQ,Function.update_of_ne hi,hi]
  · simp [Official.partialP,Official.partialPP]

theorem pc631_p_coordinate_partials {N : ℕ} (i k : Fin N) (z : Official.PhaseSpace N) :
    Official.partialQ k (fun w => w.2 i) z=0 ∧
    Official.partialP k (fun w => w.2 i) z=(if i=k then 1 else 0) ∧
    Official.partialPP k (fun w => w.2 i) z=0 := by
  constructor
  · simp [Official.partialQ]
  by_cases hi : i=k
  · subst i
    have he : deriv (fun t : ℝ => Function.update z.2 k t k) = fun _ => 1 := by
      funext t
      simp [Function.update_self,deriv_id]
    constructor
    · simp [Official.partialP,he]
    · simp [Official.partialPP,he]
  · simp [Official.partialP,Official.partialPP,Function.update_of_ne hi,hi]

theorem pc631_degree_q {N : ℕ} (i : Fin N) :
    PC631DegreeBound 1 1 (fun z : Official.PhaseSpace N => z.1 i) := by
  refine ⟨by norm_num,by fun_prop,?_⟩
  intro z
  have hW := pc631DegreeWeight_nonneg z
  refine ⟨?_,?_⟩
  · simp only [pow_one,one_mul]
    exact (pc631_coordinate_abs_le_norm z i).1.trans (by unfold pc631DegreeWeight; linarith)
  intro k
  obtain ⟨hq,hp,hpp⟩ := pc631_q_coordinate_partials i k z
  rw [hq,hp,hpp]
  by_cases hi : i=k <;> simp [hi,hW]

theorem pc631_degree_p {N : ℕ} (i : Fin N) :
    PC631DegreeBound 1 1 (fun z : Official.PhaseSpace N => z.2 i) := by
  refine ⟨by norm_num,by fun_prop,?_⟩
  intro z
  have hW := pc631DegreeWeight_nonneg z
  refine ⟨?_,?_⟩
  · simp only [pow_one,one_mul]
    exact (pc631_coordinate_abs_le_norm z i).2.trans (by unfold pc631DegreeWeight; linarith)
  intro k
  obtain ⟨hq,hp,hpp⟩ := pc631_p_coordinate_partials i k z
  rw [hq,hp,hpp]
  by_cases hi : i=k <;> simp [hi,hW]

theorem pc631_deriv2_add (u v : ℝ → ℝ) (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (t : ℝ) : deriv (deriv (fun s => u s+v s)) t =
      deriv (deriv u) t+deriv (deriv v) t := by
  obtain ⟨hU,hDU⟩ := contDiff_infty_iff_deriv.mp hu
  obtain ⟨hV,hDV⟩ := contDiff_infty_iff_deriv.mp hv
  have he : deriv (fun s => u s+v s) = fun s => deriv u s+deriv v s := by
    funext s
    exact deriv_fun_add (hU s) (hV s)
  rw [he]
  exact deriv_fun_add ((contDiff_infty_iff_deriv.mp hDU).1 t)
    ((contDiff_infty_iff_deriv.mp hDV).1 t)

theorem pc631_partialQ_add {N : ℕ} (k : Fin N) (f g : Official.PhaseSpace N → ℝ)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (z : Official.PhaseSpace N) :
    Official.partialQ k (fun w => f w+g w) z =
      Official.partialQ k f z+Official.partialQ k g z := by
  have hu := (pc631_qSlice_smooth z k f hf).differentiable (by simp) (z.1 k)
  have hv := (pc631_qSlice_smooth z k g hg).differentiable (by simp) (z.1 k)
  exact deriv_fun_add hu hv

theorem pc631_partialP_add {N : ℕ} (k : Fin N) (f g : Official.PhaseSpace N → ℝ)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (z : Official.PhaseSpace N) :
    Official.partialP k (fun w => f w+g w) z =
      Official.partialP k f z+Official.partialP k g z := by
  have hu := (pc631_pSlice_smooth z k f hf).differentiable (by simp) (z.2 k)
  have hv := (pc631_pSlice_smooth z k g hg).differentiable (by simp) (z.2 k)
  exact deriv_fun_add hu hv

theorem pc631_partialPP_add {N : ℕ} (k : Fin N) (f g : Official.PhaseSpace N → ℝ)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (z : Official.PhaseSpace N) :
    Official.partialPP k (fun w => f w+g w) z =
      Official.partialPP k f z+Official.partialPP k g z :=
  pc631_deriv2_add _ _ (pc631_pSlice_smooth z k f hf) (pc631_pSlice_smooth z k g hg) (z.2 k)

theorem pc631_weighted_add_bound (w a b A B : ℝ) (hw : 0≤w)
    (ha : w* |a| ≤ A) (hb : w* |b| ≤ B) : w* |a+b| ≤ A+B := by
  calc
    _ ≤ w*(|a| + |b|) := mul_le_mul_of_nonneg_left (abs_add_le _ _) hw
    _ = w* |a| + w* |b| := by ring
    _ ≤ _ := add_le_add ha hb

theorem pc631_degree_add {N d : ℕ} {C D : ℝ} {f g : Official.PhaseSpace N → ℝ}
    (hf : PC631DegreeBound d C f) (hg : PC631DegreeBound d D g) :
    PC631DegreeBound d (C+D) (fun z => f z+g z) := by
  refine ⟨add_nonneg hf.1 hg.1,hf.2.1.add hg.2.1,?_⟩
  intro z
  let w := pc631DegreeWeight z
  have hw := pc631DegreeWeight_nonneg z
  have he : C*w^d+D*w^d=(C+D)*w^d := by ring
  refine ⟨?_,?_⟩
  · exact ((abs_add_le _ _).trans (add_le_add (hf.2.2 z).1 (hg.2.2 z).1)).trans_eq he
  intro k
  obtain ⟨fq,fp,fpp⟩ := (hf.2.2 z).2 k
  obtain ⟨gq,gp,gpp⟩ := (hg.2.2 z).2 k
  rw [pc631_partialQ_add k f g hf.2.1 hg.2.1,
    pc631_partialP_add k f g hf.2.1 hg.2.1,
    pc631_partialPP_add k f g hf.2.1 hg.2.1]
  exact ⟨(pc631_weighted_add_bound _ _ _ _ _ hw fq gq).trans_eq he,
    (pc631_weighted_add_bound _ _ _ _ _ hw fp gp).trans_eq he,
    (pc631_weighted_add_bound _ _ _ _ _ (sq_nonneg w) fpp gpp).trans_eq he⟩

theorem pc631_weighted_first_mul_bound (w a a' b b' A B : ℝ)
    (hw : 0≤w) (hA : 0≤A) (hB : 0≤B)
    (ha : |a| ≤ A) (ha' : w* |a'| ≤ A) (hb : |b| ≤ B) (hb' : w* |b'| ≤ B) :
    w* |a'*b+a*b'| ≤ 2*(A*B) := by
  calc
    _ ≤ w*(|a'*b| + |a*b'|) := mul_le_mul_of_nonneg_left (abs_add_le _ _) hw
    _ = (w* |a'|)* |b| + |a| * (w* |b'|) := by rw [abs_mul,abs_mul]; ring
    _ ≤ A*B+A*B := add_le_add
      (mul_le_mul ha' hb (abs_nonneg _) hA)
      (mul_le_mul ha hb' (mul_nonneg hw (abs_nonneg _)) hA)
    _ = _ := by ring

theorem pc631_weighted_second_mul_bound (w a a' a'' b b' b'' A B : ℝ)
    (hw : 0≤w) (hA : 0≤A) (hB : 0≤B)
    (ha : |a| ≤ A) (ha' : w* |a'| ≤ A) (ha'' : w^2* |a''| ≤ A)
    (hb : |b| ≤ B) (hb' : w* |b'| ≤ B) (hb'' : w^2* |b''| ≤ B) :
    w^2* |a''*b+2*a'*b'+a*b''| ≤ 4*(A*B) := by
  calc
    _ ≤ w^2*(|a''*b| + |2*a'*b'| + |a*b''|) :=
      mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans
        (add_le_add_right (abs_add_le _ _) _)) (sq_nonneg w)
    _ = (w^2* |a''|)* |b| + 2*((w* |a'|)*(w* |b'|))+ |a| * (w^2* |b''|) := by
      simp only [abs_mul,show |(2:ℝ)|=2 by norm_num]
      ring
    _ ≤ A*B+2*(A*B)+A*B := add_le_add (add_le_add
      (mul_le_mul ha'' hb (abs_nonneg _) hA)
      (mul_le_mul_of_nonneg_left
        (mul_le_mul ha' hb' (mul_nonneg hw (abs_nonneg _)) hA) (by norm_num)))
      (mul_le_mul ha hb'' (mul_nonneg (sq_nonneg _) (abs_nonneg _)) hA)
    _ = _ := by ring

theorem pc631_degree_mul {N d e : ℕ} {C D : ℝ} {f g : Official.PhaseSpace N → ℝ}
    (hf : PC631DegreeBound d C f) (hg : PC631DegreeBound e D g) :
    PC631DegreeBound (d+e) (4*C*D) (fun z => f z*g z) := by
  refine ⟨by have := hf.1; have := hg.1; positivity,hf.2.1.mul hg.2.1,?_⟩
  intro z
  let w := pc631DegreeWeight z
  let A := C*w^d
  let B := D*w^e
  have hw : 0≤w := pc631DegreeWeight_nonneg z
  have hA : 0≤A := mul_nonneg hf.1 (pow_nonneg hw _)
  have hB : 0≤B := mul_nonneg hg.1 (pow_nonneg hw _)
  have hAB := mul_nonneg hA hB
  have he : 4*(A*B)=(4*C*D)*w^(d+e) := by dsimp [A,B]; rw [pow_add]; ring
  have hsmall : A*B≤4*(A*B) := by linarith
  have hsmall2 : 2*(A*B)≤4*(A*B) := by linarith
  have hvf : |f z| ≤ A := (hf.2.2 z).1
  have hvg : |g z| ≤ B := (hg.2.2 z).1
  refine ⟨?_,?_⟩
  · rw [abs_mul]
    exact ((mul_le_mul hvf hvg (abs_nonneg _) hA).trans hsmall).trans_eq he
  intro k
  obtain ⟨fq,fp,fpp⟩ := (hf.2.2 z).2 k
  obtain ⟨gq,gp,gpp⟩ := (hg.2.2 z).2 k
  rw [official_partialQ_mul k f g hf.2.1 hg.2.1,
    official_partialP_mul k f g hf.2.1 hg.2.1,
    official_partialPP_mul k f g hf.2.1 hg.2.1]
  exact ⟨((pc631_weighted_first_mul_bound w _ _ _ _ A B hw hA hB
      hvf fq hvg gq).trans hsmall2).trans_eq he,
    ((pc631_weighted_first_mul_bound w _ _ _ _ A B hw hA hB
      hvf fp hvg gp).trans hsmall2).trans_eq he,
    (pc631_weighted_second_mul_bound w _ _ _ _ _ _ A B hw hA hB
      hvf fp fpp hvg gp gpp).trans_eq he⟩

theorem pc631_degree_weight_four_le {N : ℕ} (z : Official.PhaseSpace N) :
    (pc631DegreeWeight z)^4≤8*pc631GrowthWeight z := by
  let w := ‖z‖
  have h1 : (1+w)^2≤2*(1+w^2) := by nlinarith [sq_nonneg (1-w)]
  have h2 := pow_le_pow_left₀ (sq_nonneg (1+w)) h1 2
  change (1+w)^4≤8*(1+w^4)
  nlinarith [sq_nonneg (1-w^2)]

theorem pc631_degree_to_quartic {N d : ℕ} {C : ℝ} {f : Official.PhaseSpace N → ℝ}
    (hd : d≤4) (h : PC631DegreeBound d C f) : PC631QuarticControl (8*C) f := by
  have h' := pc631_degree_mono hd h
  refine ⟨by have := h.1; positivity,?_⟩
  intro z
  let w := pc631DegreeWeight z
  have hw : 1≤w := pc631DegreeWeight_one_le z
  have hw0 : 0≤w := pc631DegreeWeight_nonneg z
  have hnorm : ‖z‖≤w := by unfold w pc631DegreeWeight; linarith
  have hsq : 1≤w^2 := by nlinarith
  have hb : C*w^4≤(8*C)*pc631GrowthWeight z := by
    calc
      _ ≤ C*(8*pc631GrowthWeight z) :=
        mul_le_mul_of_nonneg_left (pc631_degree_weight_four_le z) h.1
      _ = _ := by ring
  refine ⟨(h'.2.2 z).1.trans hb,?_⟩
  intro k
  obtain ⟨hq,hp,hpp⟩ := (h'.2.2 z).2 k
  have hQ0 : |Official.partialQ k f z| ≤ w* |Official.partialQ k f z| := by
    calc
      _ = 1* |Official.partialQ k f z| := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hw (abs_nonneg _)
  have hP0 : |Official.partialP k f z| ≤ w* |Official.partialP k f z| := by
    calc
      _ = 1* |Official.partialP k f z| := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hw (abs_nonneg _)
  have hPP0 : |Official.partialPP k f z| ≤ w^2* |Official.partialPP k f z| := by
    calc
      _ = 1* |Official.partialPP k f z| := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hsq (abs_nonneg _)
  exact ⟨hQ0.trans (hq.trans hb),
    (mul_le_mul_of_nonneg_right hnorm (abs_nonneg _)).trans (hq.trans hb),
    hP0.trans (hp.trans hb),
    (mul_le_mul_of_nonneg_right hnorm (abs_nonneg _)).trans (hp.trans hb),
    hPP0.trans (hpp.trans hb)⟩

inductive PhasePolynomial (N : ℕ) : Type
  | constant (c : ℝ)
  | position (i : Fin N)
  | momentum (i : Fin N)
  | add (p q : PhasePolynomial N)
  | mul (p q : PhasePolynomial N)

namespace PhasePolynomial

def degree {N : ℕ} : PhasePolynomial N → ℕ
  | .constant _ => 0
  | .position _ => 1
  | .momentum _ => 1
  | .add p q => max p.degree q.degree
  | .mul p q => p.degree+q.degree

noncomputable def eval {N : ℕ} : PhasePolynomial N → Official.PhaseSpace N → ℝ
  | .constant c => fun _ => c
  | .position i => fun z => z.1 i
  | .momentum i => fun z => z.2 i
  | .add p q => fun z => p.eval z+q.eval z
  | .mul p q => fun z => p.eval z*q.eval z

theorem degree_bound {N : ℕ} (p : PhasePolynomial N) :
    ∃ C : ℝ, PC631DegreeBound p.degree C p.eval := by
  induction p with
  | constant c => exact ⟨|c|,pc631_degree_const c⟩
  | position i => exact ⟨1,pc631_degree_q i⟩
  | momentum i => exact ⟨1,pc631_degree_p i⟩
  | add p q hp hq =>
    obtain ⟨C,hC⟩ := hp
    obtain ⟨D,hD⟩ := hq
    exact ⟨C+D,pc631_degree_add
      (pc631_degree_mono (Nat.le_max_left _ _) hC)
      (pc631_degree_mono (Nat.le_max_right _ _) hD)⟩
  | mul p q hp hq =>
    obtain ⟨C,hC⟩ := hp
    obtain ⟨D,hD⟩ := hq
    exact ⟨4*C*D,pc631_degree_mul hC hD⟩

/-- Stationarity of every actual coordinate polynomial of degree at most
four under the corrected smooth stationary-law predicate. No sixth
moment, uniform cutoff bound or measurability assumption is added. -/
theorem stationary_mean {N : ℕ} (K lam gam TL TR : ℝ)
    (μ : Measure (Official.PhaseSpace N))
    (hμ : Smooth.IsSmoothHCMEStationaryMeasure N K lam gam TL TR μ)
    (hK : 0<K) (hN : 0<N) (p : PhasePolynomial N) (hd : p.degree≤4) :
    (∫ z,Official.hcmeGenerator N K lam gam TL TR p.eval z ∂μ)=0 := by
  obtain ⟨C,hC⟩ := p.degree_bound
  exact official_generator_mean_of_quartic_control N K lam gam TL TR (8*C)
    μ hμ hK hN p.eval hC.2.1 (pc631_degree_to_quartic hd hC)

end PhasePolynomial
end
end PC631
