import PC631.FoldedSpectralApproximation

/-! Exact Fourier coefficients of the corrected finite spectral
approximants. The endpoint correction affects only modes 0 and ±1.
-/

open MeasureTheory Filter Set ContinuousMap
open scoped Topology ENNReal BigOperators ComplexConjugate

namespace PC631
noncomputable section

local instance : Fact (0 < (2:ℝ)) := ⟨by norm_num⟩

def circleCosineTerm (k : ℤ) (c : ℝ) (x : PhysicalCircle) : ℂ :=
  ((c/2:ℝ):ℂ)*(fourier k x+fourier (-k) x)

theorem circleCosineTerm_continuous (k : ℤ) (c : ℝ) : Continuous (circleCosineTerm k c) :=
  continuous_const.mul (((fourier k : C(PhysicalCircle,ℂ)).continuous).add
    ((fourier (-k) : C(PhysicalCircle,ℂ)).continuous))

theorem circleCosineTerm_coe (k : ℤ) (c x : ℝ) :
    circleCosineTerm k c (x:PhysicalCircle)=((c*Real.cos (Real.pi*(k:ℝ)*x):ℝ):ℂ) := by
  let z := fourier k (x:PhysicalCircle)
  have hz : z.re=Real.cos (Real.pi*(k:ℝ)*x) := circleFourier_coe_real k x
  unfold circleCosineTerm
  rw [fourier_neg]
  change ((c/2:ℝ):ℂ)*(z+conj z)=_
  apply Complex.ext
  · simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.add_re,
      Complex.conj_re,zero_mul,sub_zero,hz]
    ring
  · simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.add_im,Complex.conj_im]
    ring

theorem circleCosineTerm_coeff (k m : ℤ) (c : ℝ) :
    fourierCoeff (circleCosineTerm k c) m =
      ((c/2:ℝ):ℂ)*((if m=k then 1 else 0)+(if m= -k then 1 else 0)) := by
  let μ : Measure PhysicalCircle := AddCircle.haarAddCircle
  let f : PhysicalCircle → ℂ := fourier k
  let g : PhysicalCircle → ℂ := fourier (-k)
  have hf : Integrable f μ := (fourier k).continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hg : Integrable g μ := (fourier (-k)).continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  change fourierCoeff (fun x => ((c/2:ℝ):ℂ)*(f+g) x) m=_
  rw [fourierCoeff.const_mul,fourierCoeff.add hf hg]
  change ((c/2:ℝ):ℂ)*(fourierCoeff (fourier k) m+fourierCoeff (fourier (-k)) m)=_
  rw [fourierCoeff_fourier,fourierCoeff_fourier]
  simp only [Pi.single_apply] <;> rfl

def foldedTruncationCircle (u : BoundedContinuousFunction PC631UnitInterval ℝ) (N : ℕ) :
    PhysicalCircle → ℂ :=
  ∑ k ∈ Finset.Icc (-(N:ℤ)) (N:ℤ),circleCosineTerm k (foldedRealCoeff u k)

theorem foldedTruncationCircle_continuous (u : BoundedContinuousFunction PC631UnitInterval ℝ)
    (N : ℕ) : Continuous (foldedTruncationCircle u N) := by
  unfold foldedTruncationCircle
  change Continuous (fun x => (∑ k ∈ Finset.Icc (-(N:ℤ)) (N:ℤ),circleCosineTerm k (foldedRealCoeff u k)) x)
  simp_rw [Finset.sum_apply]
  exact continuous_finsetSum _ (fun k _ => circleCosineTerm_continuous k _)

theorem foldedTruncationCircle_coe (u : BoundedContinuousFunction PC631UnitInterval ℝ)
    (N : ℕ) (x : ℝ) :
    foldedTruncationCircle u N (x:PhysicalCircle)=(foldedSpectralTruncation u N x:ℂ) := by
  unfold foldedTruncationCircle foldedSpectralTruncation
  simp only [Finset.sum_apply,circleCosineTerm_coe,foldedRealSeriesTerm]
  push_cast <;> rfl

theorem foldedTruncationCircle_coeff (u : BoundedContinuousFunction PC631UnitInterval ℝ)
    (N : ℕ) (m : ℤ) :
    fourierCoeff (foldedTruncationCircle u N) m =
      if m ∈ Finset.Icc (-(N:ℤ)) (N:ℤ) then (foldedRealCoeff u m:ℂ) else 0 := by
  classical
  let S := Finset.Icc (-(N:ℤ)) (N:ℤ)
  let a := foldedRealCoeff u
  have hi (k : ℤ) : Integrable (circleCosineTerm k (a k))
      (AddCircle.haarAddCircle : Measure PhysicalCircle) :=
    (circleCosineTerm_continuous k (a k)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hs := congrArg (fun q : ℤ → ℂ => q m)
    (fourierCoeff.sum S (fun k => circleCosineTerm k (a k)) (fun k _ => hi k))
  simp only [Finset.sum_apply] at hs
  change fourierCoeff (foldedTruncationCircle u N) m = (∑ k ∈ S,
    fourierCoeff (circleCosineTerm k (a k)) m) at hs
  rw [hs]
  have ht (k : ℤ) : fourierCoeff (circleCosineTerm k (a k)) m =
      (if k=m then ((a k/2:ℝ):ℂ) else 0)+(if k= -m then ((a k/2:ℝ):ℂ) else 0) := by
    rw [circleCosineTerm_coeff]
    have h1 : (m=k) ↔ (k=m) := eq_comm
    have h2 : (m= -k) ↔ (k= -m) := by constructor <;> intro h <;> omega
    simp only [h1,h2]
    split_ifs <;> ring
  simp_rw [ht]
  rw [Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.sum_ite_eq']
  have hm : -m∈S ↔ m∈S := by dsimp [S]; simp only [Finset.mem_Icc]; omega
  simp only [hm]
  have he : a (-m)=a m := congrArg Complex.re (foldedCircleCoeff_even u m)
  rw [he]
  change _=if m∈S then (a m:ℂ) else 0
  split_ifs <;> push_cast <;> ring

def foldedCorrectedProfile (u : BoundedContinuousFunction PC631UnitInterval ℝ) (N : ℕ) :
    BoundedContinuousFunction PC631UnitInterval ℝ := by
  letI : CompactSpace PC631UnitInterval := isCompact_iff_compactSpace.mp isCompact_Icc
  have h : Continuous (foldedCorrectedTruncation u N) := by
    unfold foldedCorrectedTruncation
    exact ((foldedSpectralTruncation_continuous u N).sub continuous_const).sub
      (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id)))
  exact BoundedContinuousFunction.mkOfCompact
    ⟨fun x => foldedCorrectedTruncation u N x.val,h.comp continuous_subtype_val⟩

theorem foldedCorrectedProfile_apply (u : BoundedContinuousFunction PC631UnitInterval ℝ)
    (N : ℕ) (x : PC631UnitInterval) :
    foldedCorrectedProfile u N x=foldedCorrectedTruncation u N x.val := rfl

def correctedConstant (u : BoundedContinuousFunction PC631UnitInterval ℝ) (N : ℕ) : ℝ :=
  (foldedSpectralTruncation u N 0+foldedSpectralTruncation u N 1)/2

def correctedFirstMode (u : BoundedContinuousFunction PC631UnitInterval ℝ) (N : ℕ) : ℝ :=
  (foldedSpectralTruncation u N 0-foldedSpectralTruncation u N 1)/2

def foldedCorrectedCircle (u : BoundedContinuousFunction PC631UnitInterval ℝ) (N : ℕ) :
    PhysicalCircle → ℂ :=
  foldedTruncationCircle u N-circleCosineTerm 0 (correctedConstant u N)-
    circleCosineTerm 1 (correctedFirstMode u N)

theorem foldedCorrectedCircle_coe (u : BoundedContinuousFunction PC631UnitInterval ℝ)
    (N : ℕ) (x : ℝ) :
    foldedCorrectedCircle u N (x:PhysicalCircle)=(foldedCorrectedTruncation u N x:ℂ) := by
  unfold foldedCorrectedCircle foldedCorrectedTruncation correctedConstant correctedFirstMode
  change foldedTruncationCircle u N (x:PhysicalCircle)-
    circleCosineTerm 0 _ (x:PhysicalCircle)-circleCosineTerm 1 _ (x:PhysicalCircle)=_
  rw [foldedTruncationCircle_coe,circleCosineTerm_coe,circleCosineTerm_coe]
  norm_num only [Int.cast_zero,Int.cast_one,mul_zero,zero_mul,mul_one,Real.cos_zero]
  push_cast <;> rfl

theorem foldedCorrectedTruncation_even (u : BoundedContinuousFunction PC631UnitInterval ℝ)
    (N : ℕ) (x : ℝ) :
    foldedCorrectedTruncation u N (-x)=foldedCorrectedTruncation u N x := by
  unfold foldedCorrectedTruncation
  dsimp only
  rw [foldedSpectralTruncation_even,show Real.pi*(-x)=-(Real.pi*x) by ring,Real.cos_neg]

theorem foldedCorrectedCircle_eq (u : BoundedContinuousFunction PC631UnitInterval ℝ)
    (N : ℕ) :
    (⇑(foldedCircle (foldedCorrectedProfile u N)))=foldedCorrectedCircle u N := by
  funext x
  obtain ⟨t,ht,htx⟩ := foldedCircle_real_representative x
  rw [← htx,foldedCircle_coe_closed _ _ ht,foldedCorrectedCircle_coe]
  congr 1
  unfold foldedUnitReal
  rw [foldedCorrectedProfile_apply]
  have ha : |t|≤1 := abs_le.mpr ⟨ht.1,ht.2⟩
  change foldedCorrectedTruncation u N (min |t| 1)=foldedCorrectedTruncation u N t
  rw [min_eq_left ha]
  rcases le_or_gt 0 t with hp | hn
  · rw [abs_of_nonneg hp]
  · rw [abs_of_neg hn,foldedCorrectedTruncation_even]

theorem pc631_fourierCoeff_sub {f g : PhysicalCircle → ℂ}
    (hf : Integrable f (AddCircle.haarAddCircle : Measure PhysicalCircle))
    (hg : Integrable g (AddCircle.haarAddCircle : Measure PhysicalCircle)) (m : ℤ) :
    fourierCoeff (f-g) m=fourierCoeff f m-fourierCoeff g m := by
  simpa [fourierCoeff, -fourier_apply, mul_sub] using
    integral_sub (hf.fourier_smul (-m)) (hg.fourier_smul (-m))

theorem foldedCorrectedProfile_coeff (u : BoundedContinuousFunction PC631UnitInterval ℝ)
    (N : ℕ) (m : ℤ) :
    foldedRealCoeff (foldedCorrectedProfile u N) m =
      (if m∈Finset.Icc (-(N:ℤ)) (N:ℤ) then foldedRealCoeff u m else 0)-
      (if m=0 then correctedConstant u N else 0)-
      (if m=1 ∨ m= -1 then correctedFirstMode u N/2 else 0) := by
  let μ : Measure PhysicalCircle := AddCircle.haarAddCircle
  let f := foldedTruncationCircle u N
  let g := circleCosineTerm 0 (correctedConstant u N)
  let h := circleCosineTerm 1 (correctedFirstMode u N)
  have hf : Integrable f μ := (foldedTruncationCircle_continuous u N).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hg : Integrable g μ := (circleCosineTerm_continuous 0 _).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hh : Integrable h μ := (circleCosineTerm_continuous 1 _).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  unfold foldedRealCoeff
  rw [foldedCorrectedCircle_eq]
  change (fourierCoeff (f-g-h) m).re=_
  rw [pc631_fourierCoeff_sub (hf.sub hg) hh m,pc631_fourierCoeff_sub hf hg m]
  change (fourierCoeff (foldedTruncationCircle u N) m-
    fourierCoeff (circleCosineTerm 0 (correctedConstant u N)) m-
    fourierCoeff (circleCosineTerm 1 (correctedFirstMode u N)) m).re=_
  rw [foldedTruncationCircle_coeff,circleCosineTerm_coeff,circleCosineTerm_coeff]
  by_cases hm0 : m=0
  · subst m
    simp [foldedRealCoeff] <;> (try split_ifs) <;> (try simp) <;> ring
  by_cases hm1 : m=1
  · subst m
    simp [foldedRealCoeff] <;> (try split_ifs) <;> (try simp) <;> ring
  by_cases hmn : m= -1
  · subst m
    simp [foldedRealCoeff] <;> (try split_ifs) <;> (try simp) <;> ring
  simp only [hm0,hm1,hmn,neg_zero,or_self,if_false,Complex.sub_re,Complex.mul_re]
  split_ifs <;> simp [foldedRealCoeff] <;> ring

end
end PC631
