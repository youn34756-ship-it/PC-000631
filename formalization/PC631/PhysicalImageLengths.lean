import PC631.MatchedPathLimit
import PC631.MatchedPaths

/-!
# The four physical macroscopic image lengths

For 0<x<y<1 the limiting lengths in one reflection period are
y-x, x+y, 2-x-y, 2-y+x. They all lie strictly between zero
and two. Only the middle pair can coincide, precisely on x+y=1.
This proves the geometric distinctness needed by the cross-term
limit for the actual image formula, not an assumed separation.
-/

open Filter
open scoped Topology BigOperators

namespace PC631
noncomputable section

def physicalImageOffset (m n : ℕ) (j : Fin 4) : ℕ :=
  if j=0 then 0 else if j=1 then m else if j=2 then n else m+n

def physicalImageLength (ell d m n k : ℕ) (j : Fin 4) : ℕ :=
  d+2*ell*k+physicalImageOffset m n j

def physicalImageBase (x y : ℝ) (j : Fin 4) : ℝ :=
  if j=0 then y-x else if j=1 then x+y else if j=2 then 2-x-y else 2-y+x

def physicalImageLimitLength (x y : ℝ) (k : ℕ) (j : Fin 4) : ℝ :=
  2*(k:ℝ)+physicalImageBase x y j

theorem physicalImageBase_bounds (x y : ℝ) (hx : 0 < x) (hxy : x < y) (hy : y < 1)
    (j : Fin 4) : 0 < physicalImageBase x y j ∧ physicalImageBase x y j < 2 := by
  fin_cases j <;> norm_num [physicalImageBase] <;> constructor <;> linarith

theorem physicalImageBase_injective (x y : ℝ) (hx : 0 < x) (hxy : x < y)
    (hy : y < 1) (hne : x+y ≠ 1) :
    Function.Injective (physicalImageBase x y) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> norm_num [physicalImageBase] at h ⊢
  all_goals first | rfl | (exfalso; apply hne; linarith) | linarith

theorem physicalImageLimitLength_positive (x y : ℝ)
    (hx : 0 < x) (hxy : x < y) (hy : y < 1) (k : ℕ) (j : Fin 4) :
    0 < physicalImageLimitLength x y k j := by
  unfold physicalImageLimitLength
  exact add_pos_of_nonneg_of_pos (by positivity) (physicalImageBase_bounds x y hx hxy hy j).1

theorem physicalImageLimitLength_injective (x y : ℝ)
    (hx : 0 < x) (hxy : x < y) (hy : y < 1) (hne : x+y ≠ 1) :
    Function.Injective (fun p : ℕ × Fin 4 => physicalImageLimitLength x y p.1 p.2) := by
  rintro ⟨k,i⟩ ⟨l,j⟩ h
  have hi := physicalImageBase_bounds x y hx hxy hy i
  have hj := physicalImageBase_bounds x y hx hxy hy j
  change 2*(k:ℝ)+physicalImageBase x y i =
    2*(l:ℝ)+physicalImageBase x y j at h
  have hk : k=l := by
    rcases lt_trichotomy k l with hkl | he | hlk
    · have hcast : (k:ℝ)+1 ≤ (l:ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hkl)
      exfalso
      linarith [hi.2,hj.1]
    · exact he
    · have hcast : (l:ℝ)+1 ≤ (k:ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hlk)
      exfalso
      linarith [hj.2,hi.1]
  subst l
  have hij : physicalImageBase x y i = physicalImageBase x y j := by linarith
  have he := physicalImageBase_injective x y hx hxy hy hne hij
  subst j
  rfl

theorem physicalImageLength_ge_direct (ell d m n k : ℕ) (j : Fin 4) :
    d ≤ physicalImageLength ell d m n k j := by
  unfold physicalImageLength
  omega

theorem physicalImageLengthRatio_tendsto (ell d m n : ℕ → ℕ) (x y : ℝ)
    (he : Tendsto (fun N : ℕ => (ell N:ℝ)/(N:ℝ)) atTop (𝓝 1))
    (hd : Tendsto (fun N : ℕ => (d N:ℝ)/(N:ℝ)) atTop (𝓝 (y-x)))
    (hm : Tendsto (fun N : ℕ => (m N:ℝ)/(N:ℝ)) atTop (𝓝 (2*x)))
    (hn : Tendsto (fun N : ℕ => (n N:ℝ)/(N:ℝ)) atTop (𝓝 (2*(1-y))))
    (k : ℕ) (j : Fin 4) :
    Tendsto (fun N : ℕ => (physicalImageLength (ell N) (d N) (m N) (n N) k j:ℝ)/(N:ℝ))
      atTop (𝓝 (physicalImageLimitLength x y k j)) := by
  have hp := he.const_mul (2*(k:ℝ))
  have h0 := hd.add hp
  have h1 := h0.add hm
  have h2 := h0.add hn
  have h3 := h1.add hn
  fin_cases j
  · convert h0 using 1
    · funext N
      norm_num [physicalImageLength,physicalImageOffset]
      ring
    · norm_num [physicalImageLimitLength,physicalImageBase]
      <;> ring
  · convert h1 using 1
    · funext N
      norm_num [physicalImageLength,physicalImageOffset]
      ring
    · norm_num [physicalImageLimitLength,physicalImageBase]
      <;> ring
  · convert h2 using 1
    · funext N
      norm_num [physicalImageLength,physicalImageOffset]
      ring
    · norm_num [physicalImageLimitLength,physicalImageBase]
      <;> ring
  · convert h3 using 1
    · funext N
      norm_num [physicalImageLength,physicalImageOffset]
      ring
    · norm_num [physicalImageLimitLength,physicalImageBase]
      <;> ring

theorem physicalImageLength_sum_eq (r : ℂ) (ell d m n K : ℕ) :
    (∑ k : Fin K, ∑ j : Fin 4, r^(physicalImageLength ell d m n k j)) =
      matchedPathSum r ell d m n K := by
  let f : ℕ → ℂ := fun k => ∑ j : Fin 4, r^(physicalImageLength ell d m n k j)
  unfold matchedPathSum
  change (∑ k : Fin K, f (k:ℕ)) = _
  rw [Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro k hk
  dsimp only [f]
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ]
  simp [physicalImageLength,physicalImageOffset,add_assoc,add_comm,add_left_comm]

end
end PC631
