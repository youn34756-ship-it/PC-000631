import PC631.PhysicalGridCells
import PC631.ConcreteCoercivity
import PC631.ConcreteReservoirEnergy

/-!
# Exact physical energy and the floor-grid integral

The distance-indexed unordered edge sum is reindexed into the
ordered half of the square. Reciprocity converts the double sum into
twice this energy. A floor-grid integral omits precisely the rightmost
bath node, whose nonnegative contribution is controlled separately.
-/

open MeasureTheory Set
open scoped BigOperators

namespace PC631
noncomputable section

theorem distanceIndexed_sum_eq_ordered (N : ℕ) (H : ℕ → ℕ → ℝ) :
    (∑ d ∈ Finset.range N, ∑ a ∈ Finset.range (N-d), H a (a+d+1)) =
      ∑ p ∈ ((Finset.range (N+1) ×ˢ Finset.range (N+1)).filter
        (fun p : ℕ × ℕ => p.1<p.2)), H p.1 p.2 := by
  classical
  rw [Finset.sum_sigma' (Finset.range N) (fun d => Finset.range (N-d)) (fun d a => H a (a+d+1))]
  let V := (Finset.range N).sigma (fun d => Finset.range (N-d))
  let U := (Finset.range (N+1) ×ˢ Finset.range (N+1)).filter
    (fun p : ℕ × ℕ => p.1<p.2)
  let e : Sigma (fun _ : ℕ => ℕ) → ℕ × ℕ :=
    fun p => (p.2,p.2+p.1+1)
  change (∑ p ∈ V, H p.2 (p.2+p.1+1)) = ∑ p ∈ U, H p.1 p.2
  apply Finset.sum_nbij e
  · intro p hp
    have h := Finset.mem_sigma.mp hp
    have h1 := Finset.mem_range.mp h.1
    have h2 := Finset.mem_range.mp h.2
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by dsimp [e]; omega),
      Finset.mem_range.mpr (by dsimp [e]; omega)⟩, by dsimp [e]; omega⟩
  · intro p hp q hq h
    have h1 : p.2=q.2 := congrArg Prod.fst h
    have h2 : p.2+p.1+1=q.2+q.1+1 := congrArg Prod.snd h
    have h3 : p.1=q.1 := by omega
    cases p
    cases q
    simp_all
  · intro p hp
    have h := Finset.mem_filter.mp hp
    have h1 := Finset.mem_range.mp (Finset.mem_product.mp h.1).1
    have h2 := Finset.mem_range.mp (Finset.mem_product.mp h.1).2
    have h3 := h.2
    refine ⟨⟨p.2-p.1-1,p.1⟩,?_,?_⟩
    · apply Finset.mem_sigma.mpr
      constructor
      · apply Finset.mem_range.mpr
        change p.2 - p.1 - 1 < N
        omega
      · apply Finset.mem_range.mpr
        change p.1 < N - (p.2 - p.1 - 1)
        omega
    · apply Prod.ext
      · rfl
      · dsimp [e]; omega
  · intro p hp
    rfl

theorem symmetric_pair_sum_twice_ordered (S : Finset ℕ) (H : ℕ → ℕ → ℝ)
    (hsym : ∀ a ∈ S, ∀ b ∈ S, H a b=H b a)
    (hdiag : ∀ a ∈ S, H a a=0) :
    (∑ a ∈ S, ∑ b ∈ S, H a b) =
      2*(∑ p ∈ ((S ×ˢ S).filter (fun p : ℕ × ℕ => p.1<p.2)), H p.1 p.2) := by
  classical
  let V := S ×ˢ S
  let U := V.filter (fun p : ℕ × ℕ => p.1<p.2)
  let W := V.filter (fun p : ℕ × ℕ => p.2<p.1)
  let D := V.filter (fun p : ℕ × ℕ => p.1=p.2)
  have hswap : (∑ p ∈ W, H p.1 p.2) = ∑ p ∈ U, H p.1 p.2 := by
    apply Finset.sum_nbij Prod.swap
    · intro p hp
      have h := Finset.mem_filter.mp hp
      have hp' := Finset.mem_product.mp h.1
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp'.2,hp'.1⟩,h.2⟩
    · intro p hp q hq he
      exact Prod.ext (congrArg Prod.snd he) (congrArg Prod.fst he)
    · intro p hp
      have h := Finset.mem_filter.mp hp
      have hp' := Finset.mem_product.mp h.1
      exact ⟨p.swap,Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hp'.2,hp'.1⟩,h.2⟩,by cases p; rfl⟩
    · intro p hp
      have h := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
      exact hsym p.1 h.1 p.2 h.2
  have hD : (∑ p ∈ D, H p.1 p.2) = 0 := by
    apply Finset.sum_eq_zero
    intro p hp
    have h := Finset.mem_filter.mp hp
    rw [h.2]
    exact hdiag p.2 (Finset.mem_product.mp h.1).2
  have hUW : Disjoint U W := by
    apply Finset.disjoint_left.mpr
    intro p hp hq
    exact lt_asymm (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hq).2
  have hUWD : Disjoint (U ∪ W) D := by
    apply Finset.disjoint_left.mpr
    intro p hp hq
    have he := (Finset.mem_filter.mp hq).2
    rcases Finset.mem_union.mp hp with hp | hp
    · exact (ne_of_lt (Finset.mem_filter.mp hp).2) he
    · exact (ne_of_gt (Finset.mem_filter.mp hp).2) he
  have hcover : U ∪ W ∪ D = V := by
    ext p
    simp only [U,W,D,Finset.mem_union,Finset.mem_filter]
    constructor
    · tauto
    · intro hp
      rcases lt_trichotomy p.1 p.2 with h | h | h
      · exact Or.inl (Or.inl ⟨hp,h⟩)
      · exact Or.inr ⟨hp,h⟩
      · exact Or.inl (Or.inr ⟨hp,h⟩)
  calc
    _ = ∑ p ∈ V, H p.1 p.2 :=
      (Finset.sum_product S S (fun p : ℕ × ℕ => H p.1 p.2)).symm
    _ = ∑ p ∈ U ∪ W ∪ D, H p.1 p.2 := by rw [hcover]
    _ = _ := by
      rw [Finset.sum_union hUWD,Finset.sum_union hUW,hD,hswap]
      change (∑ p ∈ U, H p.1 p.2)+(∑ p ∈ U, H p.1 p.2)+0 = _
      ring

def concreteEdgeEnergy (N : ℕ) (f : ℕ → ℝ) (a b : ℕ) : ℝ :=
  concretePhysicalConductance (N-1) a b*(f a-f b)^2

theorem concreteEdgeEnergy_symm (N : ℕ) (f : ℕ → ℝ) (a b : ℕ)
    (hN : 0 < N) (ha : a ≤ N) (hb : b ≤ N) :
    concreteEdgeEnergy N f a b=concreteEdgeEnergy N f b a := by
  unfold concreteEdgeEnergy
  rw [concretePhysicalConductance_symm (N-1) a b (by omega) (by omega)]
  ring

theorem concreteFullGridEnergy_eq_double_sum (N : ℕ) (f : ℕ → ℝ)
    (hN : 0 < N) :
    concreteFullGridEnergy N f =
      Real.sqrt (N:ℝ)/2*
        (∑ a ∈ Finset.range (N+1), ∑ b ∈ Finset.range (N+1),
          concreteEdgeEnergy N f a b) := by
  have h := symmetric_pair_sum_twice_ordered (Finset.range (N+1))
    (concreteEdgeEnergy N f) (by
      intro a ha b hb
      exact concreteEdgeEnergy_symm N f a b hN
        (by have := Finset.mem_range.mp ha; omega)
        (by have := Finset.mem_range.mp hb; omega)) (by
      intro a ha
      simp [concreteEdgeEnergy])
  unfold concreteFullGridEnergy shortBondEnergy
  change Real.sqrt (N:ℝ)*(∑ d ∈ Finset.range N, ∑ a ∈ Finset.range (N-d),
      concreteEdgeEnergy N f a (a+d+1)) = _
  rw [distanceIndexed_sum_eq_ordered N _,h]
  ring

def actualFloorEnergyDensity (N : ℕ) (f : ℕ → ℝ) (z : ℝ × ℝ) : ℝ :=
  (N:ℝ)^2*Real.sqrt (N:ℝ)*concreteEdgeEnergy N f
    (conductanceFloor N z.1) (conductanceFloor N z.2)

theorem actualFloorEnergyDensity_integral (N : ℕ) (f : ℕ → ℝ)
    (hN : 0 < N) :
    (∫ z, actualFloorEnergyDensity N f z ∂rectangleMeasure 0 1 0 1) =
      Real.sqrt (N:ℝ)*(∑ a ∈ Finset.range N, ∑ b ∈ Finset.range N,
        concreteEdgeEnergy N f a b) := by
  have hNR : 0 < (N:ℝ) := by exact_mod_cast hN
  have h := floorGridTable_integral N (concreteEdgeEnergy N f) hN
  have he : actualFloorEnergyDensity N f = fun z =>
      ((N:ℝ)^2*Real.sqrt (N:ℝ))*floorGridTable N (concreteEdgeEnergy N f) z := rfl
  rw [he,integral_const_mul,h]
  field_simp
  <;> ring

theorem concreteFullGridEnergy_eq_integral_plus_bath (N : ℕ) (f : ℕ → ℝ)
    (hN : 0 < N) :
    concreteFullGridEnergy N f =
      (1/2:ℝ)*(∫ z, actualFloorEnergyDensity N f z ∂rectangleMeasure 0 1 0 1) +
      Real.sqrt (N:ℝ)*(∑ a ∈ Finset.range N, concreteEdgeEnergy N f a N) := by
  rw [concreteFullGridEnergy_eq_double_sum N f hN,
    actualFloorEnergyDensity_integral N f hN, Finset.sum_range_succ]
  simp_rw [Finset.sum_range_succ (f := fun b => concreteEdgeEnergy N f _ b)]
  rw [Finset.sum_add_distrib]
  have hsym : (∑ b ∈ Finset.range N, concreteEdgeEnergy N f N b) =
      ∑ b ∈ Finset.range N, concreteEdgeEnergy N f b N := by
    apply Finset.sum_congr rfl
    intro b hb
    exact concreteEdgeEnergy_symm N f N b hN le_rfl (Finset.mem_range.mp hb).le
  rw [hsym]
  simp only [concreteEdgeEnergy, sub_self, zero_pow, mul_zero, add_zero]
  ring

end
end PC631
