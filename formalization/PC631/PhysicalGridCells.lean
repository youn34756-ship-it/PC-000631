import PC631.ConcreteGridIntegral

/-!
# Exact integration over the physical floor grid

The square uses the product of Lebesgue measures restricted to (0,1).
Every half-open mesh cell has mass 1/N, including the first cell
because the singleton endpoint is null. Thus the integral of an
arbitrary finite grid table is exactly its normalized double sum.
-/

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace PC631
noncomputable section

def conductanceCell (N a : ℕ) : Set ℝ :=
  Ico ((a:ℝ)/(N:ℝ)) (((a:ℝ)+1)/(N:ℝ))

theorem conductanceCell_measurable (N a : ℕ) :
    MeasurableSet (conductanceCell N a) := measurableSet_Ico

theorem conductanceFloor_mem_cell_iff (N a : ℕ) (x : ℝ)
    (hN : 0 < N) (hx : 0 ≤ x) :
    conductanceFloor N x = a ↔ x ∈ conductanceCell N a := by
  have hNR : 0 < (N:ℝ) := by exact_mod_cast hN
  unfold conductanceFloor conductanceCell
  rw [Nat.floor_eq_iff (mul_nonneg hNR.le hx)]
  constructor
  · rintro ⟨h1,h2⟩
    exact ⟨(div_le_iff₀ hNR).2 (by simpa only [mul_comm] using h1),
      (lt_div_iff₀ hNR).2 (by simpa only [mul_comm] using h2)⟩
  · rintro ⟨h1,h2⟩
    exact ⟨by simpa only [mul_comm] using (div_le_iff₀ hNR).1 h1,
      by simpa only [mul_comm] using (lt_div_iff₀ hNR).1 h2⟩

theorem conductanceFloor_lt_mesh (N : ℕ) (x : ℝ)
    (hN : 0 < N) (hx : 0 ≤ x) (hx1 : x < 1) :
    conductanceFloor N x < N := by
  have hNR : 0 < (N:ℝ) := by exact_mod_cast hN
  unfold conductanceFloor
  apply (Nat.floor_lt (mul_nonneg hNR.le hx)).2
  nlinarith

theorem conductanceCell_subset_unit_halfopen (N a : ℕ)
    (hN : 0 < N) (ha : a < N) :
    conductanceCell N a ⊆ Ico (0:ℝ) 1 := by
  have hNR : 0 < (N:ℝ) := by exact_mod_cast hN
  have haR : (a:ℝ)+1 ≤ (N:ℝ) := by exact_mod_cast Nat.succ_le_of_lt ha
  intro x hx
  exact ⟨(by positivity : 0 ≤ (a:ℝ)/(N:ℝ)).trans hx.1,
    hx.2.trans_le ((div_le_one₀ hNR).2 haR)⟩

theorem conductanceCell_restricted_mass (N a : ℕ) (hN : 0 < N) (ha : a < N) :
    ((volume : Measure ℝ).restrict (Ioo (0:ℝ) 1)) (conductanceCell N a) =
      ENNReal.ofReal (1/(N:ℝ)) := by
  have hNR : 0 < (N:ℝ) := by exact_mod_cast hN
  have hsub := conductanceCell_subset_unit_halfopen N a hN ha
  have hae : conductanceCell N a ∩ Ioo (0:ℝ) 1 =ᵐ[(volume : Measure ℝ)]
      conductanceCell N a := by
    filter_upwards [ae_ne_singleton_real 0] with x hx
    change (x ∈ conductanceCell N a ∩ Ioo (0:ℝ) 1) = (x ∈ conductanceCell N a)
    apply propext
    constructor
    · exact fun h => h.1
    · intro h
      have hu := hsub h
      exact ⟨h, lt_of_le_of_ne hu.1 (Ne.symm hx),hu.2⟩
  rw [Measure.restrict_apply (conductanceCell_measurable N a), measure_congr hae]
  unfold conductanceCell
  rw [Real.volume_Ico]
  congr 1
  ring

def conductancePairCell (N : ℕ) (p : ℕ × ℕ) : Set (ℝ × ℝ) :=
  conductanceCell N p.1 ×ˢ conductanceCell N p.2

theorem conductancePairCell_measurable (N : ℕ) (p : ℕ × ℕ) :
    MeasurableSet (conductancePairCell N p) :=
  (conductanceCell_measurable N p.1).prod (conductanceCell_measurable N p.2)

theorem conductancePairCell_real_mass (N : ℕ) (p : ℕ × ℕ)
    (hN : 0 < N) (hp1 : p.1 < N) (hp2 : p.2 < N) :
    (rectangleMeasure 0 1 0 1).real (conductancePairCell N p) =
      (1/(N:ℝ))^2 := by
  have hNR : 0 < (N:ℝ) := by exact_mod_cast hN
  unfold conductancePairCell rectangleMeasure
  rw [measureReal_def, Measure.prod_prod,
    conductanceCell_restricted_mass N p.1 hN hp1,
    conductanceCell_restricted_mass N p.2 hN hp2,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity : 0 ≤ 1/(N:ℝ))]
  ring

def floorGridTable (N : ℕ) (A : ℕ → ℕ → ℝ) (z : ℝ × ℝ) : ℝ :=
  A (conductanceFloor N z.1) (conductanceFloor N z.2)

def floorGridCellTerm (N : ℕ) (A : ℕ → ℕ → ℝ) (p : ℕ × ℕ) :
    ℝ × ℝ → ℝ :=
  (conductancePairCell N p).indicator (fun _ => A p.1 p.2)

theorem floorGridTable_cell_expansion (N : ℕ) (A : ℕ → ℕ → ℝ) (hN : 0 < N) :
    floorGridTable N A =ᵐ[rectangleMeasure 0 1 0 1]
      (fun z => ∑ p ∈ (Finset.range N ×ˢ Finset.range N), floorGridCellTerm N A p z) := by
  classical
  filter_upwards [rectangleMeasure_ae_mem 0 1 0 1] with z hz
  have hx : z.1 ∈ Ioo (0:ℝ) 1 := hz.1
  have hy : z.2 ∈ Ioo (0:ℝ) 1 := hz.2
  let p0 := (conductanceFloor N z.1, conductanceFloor N z.2)
  have hp0 : p0 ∈ Finset.range N ×ˢ Finset.range N :=
    Finset.mem_product.mpr ⟨Finset.mem_range.mpr
      (conductanceFloor_lt_mesh N z.1 hN hx.1.le hx.2),
      Finset.mem_range.mpr (conductanceFloor_lt_mesh N z.2 hN hy.1.le hy.2)⟩
  have hz0 : z ∈ conductancePairCell N p0 := by
    exact ⟨(conductanceFloor_mem_cell_iff N p0.1 z.1 hN hx.1.le).1 rfl,
      (conductanceFloor_mem_cell_iff N p0.2 z.2 hN hy.1.le).1 rfl⟩
  rw [Finset.sum_eq_single p0]
  · simp only [floorGridCellTerm, Set.indicator_of_mem hz0]
    rfl
  · intro p hp hne
    apply Set.indicator_of_notMem
    intro hm
    have h1 := (conductanceFloor_mem_cell_iff N p.1 z.1 hN hx.1.le).2 hm.1
    have h2 := (conductanceFloor_mem_cell_iff N p.2 z.2 hN hy.1.le).2 hm.2
    exact hne (Prod.ext h1.symm h2.symm)
  · intro h
    exact (h hp0).elim

theorem floorGridTable_integrable (N : ℕ) (A : ℕ → ℕ → ℝ) (hN : 0 < N) :
    Integrable (floorGridTable N A) (rectangleMeasure 0 1 0 1) := by
  have hi (p : ℕ × ℕ) :
      Integrable (floorGridCellTerm N A p) (rectangleMeasure 0 1 0 1) :=
    (integrable_const _).indicator (conductancePairCell_measurable N p)
  have h := integrable_finsetSum (Finset.range N ×ˢ Finset.range N)
    (fun p _ => hi p)
  exact h.congr (floorGridTable_cell_expansion N A hN).symm

/-- The integral of the exact floor grid equals its finite sum,
with the correct mesh-area factor. -/
theorem floorGridTable_integral (N : ℕ) (A : ℕ → ℕ → ℝ) (hN : 0 < N) :
    (∫ z, floorGridTable N A z ∂rectangleMeasure 0 1 0 1) =
      (1/(N:ℝ))^2 * ∑ a ∈ Finset.range N, ∑ b ∈ Finset.range N, A a b := by
  have hi (p : ℕ × ℕ) :
      Integrable (floorGridCellTerm N A p) (rectangleMeasure 0 1 0 1) :=
    (integrable_const _).indicator (conductancePairCell_measurable N p)
  calc
    _ = ∫ z, ∑ p ∈ (Finset.range N ×ˢ Finset.range N), floorGridCellTerm N A p z
        ∂rectangleMeasure 0 1 0 1 :=
      integral_congr_ae (floorGridTable_cell_expansion N A hN)
    _ = ∑ p ∈ (Finset.range N ×ˢ Finset.range N),
        ∫ z, floorGridCellTerm N A p z ∂rectangleMeasure 0 1 0 1 := by
      rw [integral_finsetSum]
      exact fun p _ => hi p
    _ = _ := by
      rw [← Finset.sum_product (Finset.range N) (Finset.range N) (fun p : ℕ × ℕ => A p.1 p.2),Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p hp
      obtain ⟨hp1,hp2⟩ := Finset.mem_product.mp hp
      unfold floorGridCellTerm
      rw [integral_indicator_const _ (conductancePairCell_measurable N p),
        conductancePairCell_real_mass N p hN (Finset.mem_range.mp hp1)
          (Finset.mem_range.mp hp2), smul_eq_mul]

end
end PC631
