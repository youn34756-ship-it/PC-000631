import PC631.MatchedPathCross
import PC631.MatchedTailUniform

/-!
# Assembly of a finite collection of physical image paths

Expand the squared path sum into its exact complex cross terms.
Dominated convergence handles each diagonal term and the
Riemann--Lebesgue theorem eliminates all distinct limiting lengths.
-/

open Filter MeasureTheory
open scoped Topology BigOperators

namespace PC631
noncomputable section

def scaledFinitePathDensity {ι : Type*} [Fintype ι] (N : ℕ)
    (L : ι → ℕ) (s : ℝ) : ℝ :=
  let w := s/Real.sqrt (N:ℝ)
  (N:ℝ)^2*‖matchedBondPrefactor w‖^2 *
    ‖∑ i, matchedR w^(L i)‖^2

theorem scaledPathCross_diag (N L : ℕ) (s : ℝ) :
    scaledPathCross N L L s = (scaledPathDiagonal N L s:ℂ) := by
  let z := matchedR (s/Real.sqrt (N:ℝ))^L
  let p : ℝ := (N:ℝ)^2*‖matchedBondPrefactor (s/Real.sqrt (N:ℝ))‖^2
  change (p:ℂ)*z*star z = ((p*‖z‖^2:ℝ):ℂ)
  have hz : z*star z = ((‖z‖^2:ℝ):ℂ) := by
    change z*(starRingEnd ℂ) z = _
    simpa only [Complex.ofReal_pow] using Complex.mul_conj' z
  rw [mul_assoc,hz]
  change (p:ℂ)*((‖z‖^2:ℝ):ℂ) = ((p*‖z‖^2:ℝ):ℂ)
  exact (Complex.ofReal_mul p (‖z‖^2)).symm

theorem scaledFinitePathDensity_eq_cross {ι : Type*} [Fintype ι]
    (N : ℕ) (L : ι → ℕ) (s : ℝ) :
    (scaledFinitePathDensity N L s:ℂ) =
      ∑ i, ∑ j, scaledPathCross N (L i) (L j) s := by
  let w := s/Real.sqrt (N:ℝ)
  let p : ℝ := (N:ℝ)^2*‖matchedBondPrefactor w‖^2
  let z : ι → ℂ := fun i => matchedR w^(L i)
  change ((p*‖∑ i, z i‖^2:ℝ):ℂ) =
    ∑ i, ∑ j, (p:ℂ)*z i*star (z j)
  have hz : ((‖∑ i, z i‖^2:ℝ):ℂ) = (∑ i, z i)*(starRingEnd ℂ) (∑ j, z j) := by
    simpa only [Complex.ofReal_pow] using (Complex.mul_conj' (∑ i, z i)).symm
  rw [Complex.ofReal_mul,hz]
  change (p:ℂ)*((∑ i, z i)*(starRingEnd ℂ) (∑ j, z j)) = _
  simp only [map_sum, Finset.sum_mul, Finset.mul_sum, mul_assoc, starRingEnd_apply]
  rw [Finset.sum_comm]

theorem scaledPathCross_integrable (N L M : ℕ) (δ : ℝ)
    (hN : 0 < N) (hδ : 0 < δ)
    (hL : δ*(N:ℝ) ≤ (L:ℝ)) (hM : δ*(N:ℝ) ≤ (M:ℝ)) :
    Integrable (scaledPathCross N L M) := by
  have h : Integrable (scaledPathCrossAmplitude N L M) := by
    apply (scaledMatchedDensity_majorant_integrable δ hδ).mono'
      (scaledPathCrossAmplitude_measurable N L M).aestronglyMeasurable
    filter_upwards [] with s
    exact scaledPathCrossAmplitude_upper N L M s δ hN hδ hL hM
  have he : scaledPathCross N L M =
      fun s => angularPhase s ((L:ℝ)/Real.sqrt (N:ℝ)-(M:ℝ)/Real.sqrt (N:ℝ)) *
        scaledPathCrossAmplitude N L M s :=
    funext (scaledPathCross_factor N L M)
  rw [he]
  exact angularPhase_mul_integrable _ h _

theorem scaledFinitePathDensity_integral_eq_cross {ι : Type*} [Fintype ι]
    (N : ℕ) (L : ι → ℕ) (δ : ℝ)
    (hN : 0 < N) (hδ : 0 < δ) (hL : ∀ i, δ*(N:ℝ) ≤ (L i:ℝ)) :
    ((∫ s : ℝ, scaledFinitePathDensity N L s : ℝ):ℂ) =
      ∑ i, ∑ j, ∫ s : ℝ, scaledPathCross N (L i) (L j) s := by
  calc
    _ = ∫ s : ℝ, (scaledFinitePathDensity N L s:ℂ) :=
      (integral_ofReal (f := scaledFinitePathDensity N L)).symm
    _ = _ := by
      simp_rw [scaledFinitePathDensity_eq_cross]
      rw [integral_finsetSum]
      · apply Finset.sum_congr rfl
        intro i hi
        rw [integral_finsetSum]
        intro j hj
        exact scaledPathCross_integrable N (L i) (L j) δ hN hδ (hL i) (hL j)
      · intro i hi
        apply integrable_finsetSum
        intro j hj
        exact scaledPathCross_integrable N (L i) (L j) δ hN hδ (hL i) (hL j)

def matchedImageCoefficient (b : ℝ) : ℝ :=
  3/(16*Real.sqrt Real.pi*b^2*Real.sqrt b)

theorem pc631_finset_sum_tendsto {ι : Type*} (S : Finset ι)
    (F : ι → ℕ → ℂ) (a : ι → ℂ)
    (h : ∀ i ∈ S, Tendsto (F i) atTop (𝓝 (a i))) :
    Tendsto (fun N => ∑ i ∈ S, F i N) atTop (𝓝 (∑ i ∈ S, a i)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (tendsto_const_nhds (x := (0:ℂ)))
  | @insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i S)).add
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

/-- Finite image limit for pairwise distinct positive macroscopic
lengths. All hypotheses concern lengths, not the desired limit. -/
theorem scaledFinitePathDensity_integral_tendsto {ι : Type*} [Fintype ι]
    (L : ℕ → ι → ℕ) (b : ι → ℝ) (C δ : ℝ)
    (hC : 0 ≤ C) (hδ : 0 < δ) (hbpos : ∀ i, 0 < b i)
    (hbInj : Function.Injective b)
    (hlo : ∀ᶠ N : ℕ in atTop, ∀ i, δ*(N:ℝ) ≤ (L N i:ℝ))
    (hhi : ∀ᶠ N : ℕ in atTop, ∀ i, (L N i:ℝ) ≤ C*(N:ℝ))
    (hb : ∀ i, Tendsto (fun N : ℕ => (L N i:ℝ)/(N:ℝ)) atTop (𝓝 (b i))) :
    Tendsto (fun N => (4/Real.pi)*(∫ s : ℝ, scaledFinitePathDensity N (L N) s))
      atTop (𝓝 (∑ i, matchedImageCoefficient (b i))) := by
  classical
  let F : ι → ι → ℕ → ℂ := fun i j N =>
    ((4/Real.pi:ℝ):ℂ)*(∫ s : ℝ, scaledPathCross N (L N i) (L N j) s)
  let A : ι → ι → ℂ := fun i j =>
    if i=j then (matchedImageCoefficient (b i):ℂ) else 0
  have hpair (i j : ι) : Tendsto (F i j) atTop (𝓝 (A i j)) := by
    by_cases hij : i=j
    · subst j
      have h := scaledPathDiagonal_integral_tendsto (fun N => L N i)
        (b i) C δ (hbpos i) hC hδ
        (hlo.mono fun N hN => hN i) (hhi.mono fun N hN => hN i) (hb i)
      have hc := tendsto_ofReal_iff.mpr h
      unfold F A
      rw [if_pos rfl]
      have he (N : ℕ) : (∫ s : ℝ, scaledPathCross N (L N i) (L N i) s) =
          ((∫ s : ℝ, scaledPathDiagonal N (L N i) s : ℝ):ℂ) := by
        simp_rw [scaledPathCross_diag]
        exact integral_ofReal
      simp_rw [he]
      simpa only [Complex.ofReal_mul,matchedImageCoefficient] using hc
    · have h := scaledPathCross_integral_tendsto_zero
        (fun N => L N i) (fun N => L N j) (b i) (b j) C δ
        (hbpos i) (hbpos j) hC hδ
        (hlo.mono fun N hN => hN i) (hlo.mono fun N hN => hN j)
        (hhi.mono fun N hN => hN i) (hhi.mono fun N hN => hN j)
        (hb i) (hb j) (fun h => hij (hbInj h))
      unfold F A
      rw [if_neg hij]
      simpa using h.const_mul ((4/Real.pi:ℝ):ℂ)
  have hsum := pc631_finset_sum_tendsto (Finset.univ : Finset ι)
    (fun i N => ∑ j, F i j N) (fun i => ∑ j, A i j)
    (fun i _ => pc631_finset_sum_tendsto (Finset.univ : Finset ι)
      (F i) (A i) (fun j _ => hpair i j))
  have hdiag : (∑ i, ∑ j, A i j) = ((∑ i, matchedImageCoefficient (b i) : ℝ):ℂ) := by
    simp [A, Complex.ofReal_sum]
  rw [hdiag] at hsum
  have he : (fun N => ∑ i, ∑ j, F i j N) =ᶠ[atTop]
      (fun N => (((4/Real.pi)*(∫ s : ℝ, scaledFinitePathDensity N (L N) s):ℝ):ℂ)) := by
    filter_upwards [hlo,eventually_gt_atTop (0:ℕ)] with N hLN hN
    simp only [F, Complex.ofReal_mul]
    rw [scaledFinitePathDensity_integral_eq_cross N (L N) δ hN hδ hLN]
    simp only [Finset.mul_sum]
  exact tendsto_ofReal_iff.mp (Tendsto.congr' he hsum)

end
end PC631
