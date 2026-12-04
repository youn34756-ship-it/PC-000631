import PC631.ConcreteCoercivity

/-!
# Block-average control directly from the discrete fractional energy

A rectangle of ordered pairs injects into the exact distance-indexed
energy sum. Cauchy--Schwarz then bounds differences between block
averages. This is the first step of a discrete Morrey estimate, avoiding
an assumed continuum Sobolev embedding or interpolation estimate.
-/

open scoped BigOperators

namespace PC631
noncomputable section

def unscaledFractionalGridEnergy (N : ℕ) (f : ℕ → ℝ) : ℝ :=
  ∑ d ∈ Finset.range N, ∑ a ∈ Finset.range (N-d),
    (1/(((a+d+1-a:ℕ):ℝ)^(5/2:ℝ)))*(f a-f (a+d+1))^2

theorem unscaledFractionalGridEnergy_nonneg (N : ℕ) (f : ℕ → ℝ) :
    0 ≤ unscaledFractionalGridEnergy N f := by
  unfold unscaledFractionalGridEnergy
  exact Finset.sum_nonneg (fun d _ => Finset.sum_nonneg (fun a _ => by positivity))

theorem fractionalGridEnergy_eq_unscaled (N : ℕ) (f : ℕ → ℝ) :
    fractionalGridEnergy N f = Real.sqrt (N:ℝ)*unscaledFractionalGridEnergy N f := rfl

theorem blockPairSquares_le_fractional (N : ℕ) (f : ℕ → ℝ)
    (S T : Finset ℕ) (D : ℝ) (hD : 0 ≤ D)
    (hord : ∀ i ∈ S, ∀ j ∈ T, i < j ∧ j ≤ N ∧ ((j-i:ℕ):ℝ) ≤ D) :
    (∑ i ∈ S, ∑ j ∈ T, (f i-f j)^2) ≤
      D^2*Real.sqrt D*unscaledFractionalGridEnergy N f := by
  classical
  let U := S ×ˢ T
  let V := (Finset.range N).sigma (fun d => Finset.range (N-d))
  let e : ℕ × ℕ → Sigma (fun _ : ℕ => ℕ) :=
    fun p => ⟨p.2-p.1-1,p.1⟩
  let G : Sigma (fun _ : ℕ => ℕ) → ℝ := fun p =>
    D^2*Real.sqrt D*((1/(((p.2+p.1+1-p.2:ℕ):ℝ)^(5/2:ℝ)))*
      (f p.2-f (p.2+p.1+1))^2)
  have hm (p : ℕ × ℕ) (hp : p ∈ U) :
      p.1 < p.2 ∧ p.2 ≤ N ∧ ((p.2-p.1:ℕ):ℝ) ≤ D := by
    have h := Finset.mem_product.mp hp
    exact hord p.1 h.1 p.2 h.2
  have he : Set.InjOn e (↑U : Set (ℕ × ℕ)) := by
    intro p hp q hq heq
    have hp' := (hm p hp).1
    have hq' := (hm q hq).1
    have h1 : p.2-p.1-1 = q.2-q.1-1 := congrArg Sigma.fst heq
    have h2 : p.1 = q.1 := congrArg (fun t : Sigma (fun _ : ℕ => ℕ) => t.2) heq
    exact Prod.ext h2 (by omega)
  have hsub : U.image e ⊆ V := by
    intro v hv
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨hp1,hp2,hp3⟩ := hm p hp
    apply Finset.mem_sigma.mpr
    change (p.2-p.1-1) ∈ Finset.range N ∧ p.1 ∈ Finset.range (N-(p.2-p.1-1))
    simp only [Finset.mem_range]
    omega
  have hpoint : ∀ p ∈ U, (f p.1-f p.2)^2 ≤ G (e p) := by
    intro p hp
    obtain ⟨hp1,hp2,hp3⟩ := hm p hp
    let d : ℝ := ((p.2-p.1:ℕ):ℝ)
    have hd : 0 < d := by
      dsimp [d]
      exact_mod_cast Nat.sub_pos_of_lt hp1
    have hden : d^2*Real.sqrt d ≤ D^2*Real.sqrt D := by
      change d ≤ D at hp3
      gcongr
    have hpos : 0 < d^2*Real.sqrt d := by positivity
    have hidx : p.1+(p.2-p.1-1)+1 = p.2 := by omega
    dsimp [G,e]
    rw [hidx]
    change (f p.1-f p.2)^2 ≤
      D^2*Real.sqrt D*((1/(d^(5/2:ℝ)))*(f p.1-f p.2)^2)
    rw [fractional_distance_power d hd]
    have hrat : 1 ≤ (D^2*Real.sqrt D)/(d^2*Real.sqrt d) :=
      (one_le_div hpos).2 hden
    calc
      _ = 1*(f p.1-f p.2)^2 := by ring
      _ ≤ (D^2*Real.sqrt D)/(d^2*Real.sqrt d)*(f p.1-f p.2)^2 :=
        mul_le_mul_of_nonneg_right hrat (sq_nonneg _)
      _ = _ := by ring
  have hsum : (∑ p ∈ U, (f p.1-f p.2)^2) ≤ ∑ v ∈ V, G v :=
    Finset.sum_le_sum_of_injOn e he hsub hpoint (fun v _ _ => by
      dsimp [G]
      positivity)
  calc
    _ = ∑ p ∈ U, (f p.1-f p.2)^2 := (Finset.sum_product S T _).symm
    _ ≤ ∑ v ∈ V, G v := hsum
    _ = _ := by
      dsimp [V,G]
      rw [Finset.sum_sigma, unscaledFractionalGridEnergy, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d hd
      rw [Finset.mul_sum]

def finiteBlockMean (f : ℕ → ℝ) (S : Finset ℕ) : ℝ :=
  (∑ i ∈ S, f i)/(S.card:ℝ)

theorem finiteBlockMean_cross_square (f : ℕ → ℝ) (S T : Finset ℕ)
    (hS : S.Nonempty) (hT : T.Nonempty) :
    (finiteBlockMean f S-finiteBlockMean f T)^2 ≤
      (∑ i ∈ S, ∑ j ∈ T, (f i-f j)^2)/((S.card:ℝ)*(T.card:ℝ)) := by
  classical
  have hs : 0 < (S.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hS
  have ht : 0 < (T.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hT
  let m : ℝ := (S.card:ℝ)*(T.card:ℝ)
  have hm : 0 < m := mul_pos hs ht
  let z : ℕ × ℕ → ℝ := fun p => f p.1-f p.2
  have hsum : (∑ p ∈ S ×ˢ T, z p) =
      m*(finiteBlockMean f S-finiteBlockMean f T) := by
    rw [Finset.sum_product]
    dsimp [z,m,finiteBlockMean]
    simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    field_simp
    <;> ring
  have hsq : (∑ p ∈ S ×ˢ T, z p^2) =
      ∑ i ∈ S, ∑ j ∈ T, (f i-f j)^2 := Finset.sum_product S T _
  have hc := Finset.sum_mul_sq_le_sq_mul_sq (S ×ˢ T) (fun _ => (1:ℝ)) z
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one,
    Finset.card_product, Nat.cast_mul] at hc
  change (∑ p ∈ S ×ˢ T, z p)^2 ≤ m*(∑ p ∈ S ×ˢ T, z p^2) at hc
  rw [hsum, hsq, mul_pow] at hc
  apply (le_div_iff₀ hm).2
  apply (mul_le_mul_left₀ hm).1
  calc
    _ = m^2*(finiteBlockMean f S-finiteBlockMean f T)^2 := by ring
    _ ≤ m*(∑ i ∈ S, ∑ j ∈ T, (f i-f j)^2) := hc

theorem finiteBlockMean_ordered_square_bound (N : ℕ) (f : ℕ → ℝ)
    (S T : Finset ℕ) (hS : S.Nonempty) (hT : T.Nonempty)
    (D : ℝ) (hD : 0 ≤ D)
    (hord : ∀ i ∈ S, ∀ j ∈ T, i < j ∧ j ≤ N ∧ ((j-i:ℕ):ℝ) ≤ D) :
    (finiteBlockMean f S-finiteBlockMean f T)^2 ≤
      D^2*Real.sqrt D*unscaledFractionalGridEnergy N f /
        ((S.card:ℝ)*(T.card:ℝ)) := by
  exact (finiteBlockMean_cross_square f S T hS hT).trans
    (div_le_div_of_nonneg_right (blockPairSquares_le_fractional N f S T D hD hord)
      (by positivity))

end
end PC631
