import PC631.DiscreteBlockMean

/-!
# Discrete Morrey estimate on the physical grid

Split every finite interval into two balanced consecutive halves.
The exact cross-block energy controls the difference of their means.
Recursive descent to a singleton yields a quarter-power oscillation
bound. No continuum Sobolev embedding is assumed.
-/

open scoped BigOperators

namespace PC631
noncomputable section

def fractionalBlockRadius (E : ℝ) (n : ℕ) : ℝ :=
  Real.sqrt E * Real.sqrt (Real.sqrt (n:ℝ))

theorem fractionalBlockRadius_nonneg (E : ℝ) (n : ℕ) :
    0 ≤ fractionalBlockRadius E n := by
  unfold fractionalBlockRadius
  positivity

theorem fractionalBlockRadius_sq (E : ℝ) (n : ℕ) (hE : 0 ≤ E) :
    (fractionalBlockRadius E n)^2 = E*Real.sqrt (n:ℝ) := by
  unfold fractionalBlockRadius
  rw [mul_pow, Real.sq_sqrt hE, Real.sq_sqrt (Real.sqrt_nonneg _)]

theorem fractionalBlockRadius_shrink (E : ℝ) (m n : ℕ)
    (hm : (m:ℝ) ≤ (2/3:ℝ)*(n:ℝ)) :
    fractionalBlockRadius E m ≤ (19/20:ℝ)*fractionalBlockRadius E n := by
  have h1 : Real.sqrt (m:ℝ) ≤ (19/20:ℝ)^2*Real.sqrt (n:ℝ) := by
    apply (Real.sqrt_le_left (by positivity)).2
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    have hn : 0 ≤ (n:ℝ) := Nat.cast_nonneg n
    nlinarith
  have h2 : Real.sqrt (Real.sqrt (m:ℝ)) ≤
      (19/20:ℝ)*Real.sqrt (Real.sqrt (n:ℝ)) := by
    apply (Real.sqrt_le_left (by positivity)).2
    rw [mul_pow, Real.sq_sqrt (Real.sqrt_nonneg _)]
    exact h1
  unfold fractionalBlockRadius
  calc
    _ ≤ Real.sqrt E*((19/20:ℝ)*Real.sqrt (Real.sqrt (n:ℝ))) :=
      mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)
    _ = _ := by ring

theorem finiteBlockMean_balanced_difference (N : ℕ) (f : ℕ → ℝ)
    (S T : Finset ℕ) (n : ℕ) (hn : 0 < n)
    (hS : S.Nonempty) (hT : T.Nonempty)
    (hs : (n:ℝ)/3 ≤ (S.card:ℝ))
    (ht : (n:ℝ)/3 ≤ (T.card:ℝ))
    (hord : ∀ i ∈ S, ∀ j ∈ T, i < j ∧ j ≤ N ∧ ((j-i:ℕ):ℝ) ≤ (n:ℝ)) :
    |finiteBlockMean f S-finiteBlockMean f T| ≤
      3*fractionalBlockRadius (unscaledFractionalGridEnergy N f) n := by
  let E := unscaledFractionalGridEnergy N f
  let P : ℝ := (S.card:ℝ)*(T.card:ℝ)
  have hE : 0 ≤ E := unscaledFractionalGridEnergy_nonneg N f
  have hnR : 0 < (n:ℝ) := by exact_mod_cast hn
  have hP : 0 < P := by
    dsimp [P]
    exact mul_pos ((by positivity : 0 < (n:ℝ)/3).trans_le hs)
      ((by positivity : 0 < (n:ℝ)/3).trans_le ht)
  have hprod : (n:ℝ)^2 ≤ 9*P := by
    have h := mul_le_mul hs ht (by positivity : 0 ≤ (n:ℝ)/3)
      (Nat.cast_nonneg S.card)
    dsimp [P]
    nlinarith
  have h := finiteBlockMean_ordered_square_bound N f S T hS hT
    (n:ℝ) hnR.le hord
  change (finiteBlockMean f S-finiteBlockMean f T)^2 ≤
    (n:ℝ)^2*Real.sqrt (n:ℝ)*E/P at h
  have hsq : (finiteBlockMean f S-finiteBlockMean f T)^2 ≤
      9*(E*Real.sqrt (n:ℝ)) := by
    apply h.trans
    apply (div_le_iff₀ hP).2
    have hh := mul_le_mul_of_nonneg_right hprod
      (show 0 ≤ Real.sqrt (n:ℝ)*E by positivity)
    nlinarith only [hh]
  have hrad : (3*fractionalBlockRadius E n)^2 =
      9*(E*Real.sqrt (n:ℝ)) := by
    rw [mul_pow, fractionalBlockRadius_sq E n hE]
    ring
  rw [← hrad] at hsq
  have hr : 0 ≤ 3*fractionalBlockRadius E n :=
    mul_nonneg (by norm_num) (fractionalBlockRadius_nonneg E n)
  have hsq' : |finiteBlockMean f S-finiteBlockMean f T|^2 ≤
      (3*fractionalBlockRadius E n)^2 := by simpa only [sq_abs] using hsq
  have hroot := Real.le_sqrt_of_sq_le hsq'
  rw [Real.sqrt_sq hr] at hroot
  exact hroot

theorem finiteBlockMean_union (f : ℕ → ℝ) (S T : Finset ℕ)
    (hS : S.Nonempty) (hT : T.Nonempty) (hd : Disjoint S T) :
    finiteBlockMean f (S ∪ T) =
      ((S.card:ℝ)*finiteBlockMean f S+(T.card:ℝ)*finiteBlockMean f T)/
        ((S.card:ℝ)+(T.card:ℝ)) := by
  have hs : 0 < (S.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hS
  have ht : 0 < (T.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hT
  unfold finiteBlockMean
  rw [Finset.sum_union hd, Finset.card_union_of_disjoint hd, Nat.cast_add]
  field_simp
  <;> ring

theorem finiteBlockMean_left_to_union (f : ℕ → ℝ) (S T : Finset ℕ)
    (hS : S.Nonempty) (hT : T.Nonempty) (hd : Disjoint S T) :
    |finiteBlockMean f S-finiteBlockMean f (S ∪ T)| ≤
      |finiteBlockMean f S-finiteBlockMean f T| := by
  have hs : 0 < (S.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hS
  have ht : 0 < (T.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hT
  have hp := add_pos hs ht
  rw [finiteBlockMean_union f S T hS hT hd]
  have he : finiteBlockMean f S-
      ((S.card:ℝ)*finiteBlockMean f S+(T.card:ℝ)*finiteBlockMean f T)/
        ((S.card:ℝ)+(T.card:ℝ)) =
      ((T.card:ℝ)/((S.card:ℝ)+(T.card:ℝ)))*
        (finiteBlockMean f S-finiteBlockMean f T) := by
    field_simp
    <;> ring
  rw [he,abs_mul,abs_of_nonneg (by positivity)]
  have hratio : (T.card:ℝ)/((S.card:ℝ)+(T.card:ℝ)) ≤ 1 :=
    (div_le_one₀ hp).2 (by linarith)
  calc
    _ ≤ 1*|finiteBlockMean f S-finiteBlockMean f T| :=
      mul_le_mul_of_nonneg_right hratio (abs_nonneg _)
    _ = _ := one_mul _

theorem finiteBlockMean_right_to_union (f : ℕ → ℝ) (S T : Finset ℕ)
    (hS : S.Nonempty) (hT : T.Nonempty) (hd : Disjoint S T) :
    |finiteBlockMean f T-finiteBlockMean f (S ∪ T)| ≤
      |finiteBlockMean f S-finiteBlockMean f T| := by
  simpa only [Finset.union_comm T S, abs_sub_comm (finiteBlockMean f T) (finiteBlockMean f S)]
    using finiteBlockMean_left_to_union f T S hT hS hd.symm

theorem finiteBlockMean_interval_point_bound (N : ℕ) (f : ℕ → ℝ)
    (n a x : ℕ) (hn : 0 < n) (htop : a+n ≤ N+1)
    (hx : a ≤ x) (hx' : x < a+n) :
    |f x-finiteBlockMean f (Finset.Ico a (a+n))| ≤
      60*fractionalBlockRadius (unscaledFractionalGridEnergy N f) n := by
  let E := unscaledFractionalGridEnergy N f
  induction n using Nat.strong_induction_on generalizing a x with
  | h n ih =>
    by_cases h1 : n=1
    · subst n
      have he : x=a := by omega
      subst x
      have hset : Finset.Ico a (a+1) = {a} := by
        ext i
        simp only [Finset.mem_Ico, Finset.mem_singleton]
        omega
      rw [hset]
      simp only [finiteBlockMean,Finset.sum_singleton,Finset.card_singleton,
        Nat.cast_one,div_one,sub_self,abs_zero]
      exact mul_nonneg (by norm_num) (fractionalBlockRadius_nonneg _ _)
    · let m := n/2
      let k := n-m
      have hm : 0 < m := by dsimp [m]; omega
      have hk : 0 < k := by dsimp [k,m]; omega
      have hmlt : m < n := by dsimp [m]; omega
      have hklt : k < n := by dsimp [k,m]; omega
      have hmk : m+k=n := by dsimp [k]; omega
      have hml : (n:ℝ)/3 ≤ (m:ℝ) := by
        have h : n ≤ 3*m := by dsimp [m]; omega
        have hr : (n:ℝ) ≤ 3*(m:ℝ) := by exact_mod_cast h
        linarith
      have hkl : (n:ℝ)/3 ≤ (k:ℝ) := by
        have h : n ≤ 3*k := by dsimp [k,m]; omega
        have hr : (n:ℝ) ≤ 3*(k:ℝ) := by exact_mod_cast h
        linarith
      have hmu : (m:ℝ) ≤ (2/3:ℝ)*(n:ℝ) := by
        have h : 3*m ≤ 2*n := by dsimp [m]; omega
        have hr : 3*(m:ℝ) ≤ 2*(n:ℝ) := by exact_mod_cast h
        linarith
      have hku : (k:ℝ) ≤ (2/3:ℝ)*(n:ℝ) := by
        have h : 3*k ≤ 2*n := by dsimp [k,m]; omega
        have hr : 3*(k:ℝ) ≤ 2*(n:ℝ) := by exact_mod_cast h
        linarith
      let S := Finset.Ico a (a+m)
      let T := Finset.Ico (a+m) (a+n)
      have hSc : S.card=m := by dsimp [S]; rw [Nat.card_Ico]; omega
      have hTc : T.card=k := by dsimp [T]; rw [Nat.card_Ico]; omega
      have hS : S.Nonempty := Finset.card_pos.mp (by rw [hSc]; exact hm)
      have hT : T.Nonempty := Finset.card_pos.mp (by rw [hTc]; exact hk)
      have hd : Disjoint S T := Finset.Ico_disjoint_Ico_consecutive a (a+m) (a+n)
      have hu : S ∪ T = Finset.Ico a (a+n) :=
        Finset.Ico_union_Ico_eq_Ico (by omega) (by omega)
      have hb := finiteBlockMean_balanced_difference N f S T n hn hS hT
        (by rw [hSc]; exact hml) (by rw [hTc]; exact hkl) (by
          intro i hi j hj
          have hi' := Finset.mem_Ico.mp hi
          have hj' := Finset.mem_Ico.mp hj
          refine ⟨by omega,by omega,?_⟩
          exact_mod_cast (by omega : j-i ≤ n))
      change |finiteBlockMean f S-finiteBlockMean f T| ≤
        3*fractionalBlockRadius E n at hb
      by_cases hxS : x < a+m
      · have hchild := ih m hmlt a x hm (by omega) hx hxS
        change |f x-finiteBlockMean f S| ≤ 60*fractionalBlockRadius E m at hchild
        have hparent := (finiteBlockMean_left_to_union f S T hS hT hd).trans hb
        rw [hu] at hparent
        have hs := fractionalBlockRadius_shrink E m n hmu
        calc
          _ ≤ |f x-finiteBlockMean f S|+
              |finiteBlockMean f S-finiteBlockMean f (Finset.Ico a (a+n))| :=
            abs_sub_le _ _ _
          _ ≤ 60*fractionalBlockRadius E m+3*fractionalBlockRadius E n :=
            add_le_add hchild hparent
          _ ≤ _ := by linarith
      · have htop' : a+m+k ≤ N+1 := by omega
        have hxk : x < a+m+k := by omega
        have hchild := ih k hklt (a+m) x hk htop' (by omega) hxk
        have he : a+m+k=a+n := by omega
        rw [he] at hchild
        change |f x-finiteBlockMean f T| ≤ 60*fractionalBlockRadius E k at hchild
        have hparent := (finiteBlockMean_right_to_union f S T hS hT hd).trans hb
        rw [hu] at hparent
        have hs := fractionalBlockRadius_shrink E k n hku
        calc
          _ ≤ |f x-finiteBlockMean f T|+
              |finiteBlockMean f T-finiteBlockMean f (Finset.Ico a (a+n))| :=
            abs_sub_le _ _ _
          _ ≤ 60*fractionalBlockRadius E k+3*fractionalBlockRadius E n :=
            add_le_add hchild hparent
          _ ≤ _ := by linarith

/-- Discrete quarter-power oscillation, including the endpoints. -/
theorem fractionalGrid_pointwise_morrey (N : ℕ) (f : ℕ → ℝ) (a b : ℕ)
    (hab : a ≤ b) (hb : b ≤ N) :
    |f a-f b| ≤ 120*fractionalBlockRadius (unscaledFractionalGridEnergy N f) (b-a+1) := by
  let n := b-a+1
  let S := Finset.Ico a (a+n)
  have h1 := finiteBlockMean_interval_point_bound N f n a a
    (by omega) (by omega) le_rfl (by omega)
  have h2 := finiteBlockMean_interval_point_bound N f n a b
    (by omega) (by omega) hab (by omega)
  change |f a-finiteBlockMean f S| ≤ _ at h1
  change |f b-finiteBlockMean f S| ≤ _ at h2
  have htri := abs_sub_le (f a) (finiteBlockMean f S) (f b)
  rw [abs_sub_comm (finiteBlockMean f S) (f b)] at htri
  exact htri.trans (by linarith)

end
end PC631
