import Mathlib

/-!
# Odd cosine-series boundary estimate

Use the dimensionless weights (2n+1)^(-3/2); the factor π^(-3/2)
cancels between the numerator and denominator of the temperature
profile in Section 2.2 of PROOF.md. The estimates here use a finite
band with nonpositive cosine and an explicit p-series tail bound.
No exact oscillatory integral asymptotic is required for these bounds.
-/

open Set MeasureTheory
open scoped BigOperators

namespace PC631
noncomputable section

def oddMode (n : ℕ) : ℝ := 2 * (n : ℝ) + 1

def oddWeight (n : ℕ) : ℝ := 1 / (oddMode n * Real.sqrt (oddMode n))

def oddTerm (x : ℝ) (n : ℕ) : ℝ :=
  (1 - Real.cos (Real.pi * oddMode n * x)) * oddWeight n

def oddDeficit (x : ℝ) : ℝ := ∑' n, oddTerm x n

def oddWeightSum : ℝ := ∑' n, oddWeight n

def oddTemperature (x : ℝ) : ℝ :=
  1 - oddDeficit x / (2 * oddWeightSum)

theorem oddMode_pos (n : ℕ) : 0 < oddMode n := by
  unfold oddMode
  positivity

theorem oddWeight_nonneg (n : ℕ) : 0 ≤ oddWeight n := by
  unfold oddWeight
  positivity [oddMode_pos n]

theorem oddTerm_nonneg (x : ℝ) (n : ℕ) : 0 ≤ oddTerm x n :=
  mul_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) (oddWeight_nonneg n)

theorem rpow_neg_three_halves (q : ℝ) (hq : 0 < q) :
    q ^ (-3/2 : ℝ) = 1 / (q * Real.sqrt q) := by
  rw [show (-3/2 : ℝ) = -(1 + 1/2) by norm_num,
    Real.rpow_neg hq.le, Real.rpow_add hq, Real.rpow_one,
    ← Real.sqrt_eq_rpow, one_div]

theorem oddWeight_le_shifted_pseries (n : ℕ) :
    oddWeight n ≤ ((n : ℝ) + 1) ^ (-3/2 : ℝ) := by
  rw [oddWeight, ← rpow_neg_three_halves _ (oddMode_pos n)]
  apply Real.rpow_le_rpow_of_nonpos (by positivity) _ (by norm_num)
  unfold oddMode
  linarith [Nat.cast_nonneg (α := ℝ) n]

theorem shifted_pseries_summable :
    Summable (fun n : ℕ => ((n : ℝ) + 1) ^ (-3/2 : ℝ)) := by
  have h : Summable (fun n : ℕ => (n : ℝ) ^ (-3/2 : ℝ)) :=
    Real.summable_nat_rpow.mpr (by norm_num)
  simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).2 h

theorem oddWeight_summable : Summable oddWeight :=
  Summable.of_nonneg_of_le oddWeight_nonneg oddWeight_le_shifted_pseries
    shifted_pseries_summable

theorem oddTerm_le_twice_pseries (x : ℝ) (n : ℕ) :
    oddTerm x n ≤ 2 * (((n : ℝ) + 1) ^ (-3/2 : ℝ)) := by
  unfold oddTerm
  have hcos := Real.neg_one_le_cos (Real.pi * oddMode n * x)
  calc
    _ ≤ 2 * oddWeight n := mul_le_mul_of_nonneg_right (by linarith)
      (oddWeight_nonneg n)
    _ ≤ _ := mul_le_mul_of_nonneg_left (oddWeight_le_shifted_pseries n) (by norm_num)

theorem oddTerm_summable (x : ℝ) : Summable (oddTerm x) :=
  Summable.of_nonneg_of_le (oddTerm_nonneg x) (oddTerm_le_twice_pseries x)
    (shifted_pseries_summable.mul_left 2)

theorem oddWeightSum_pos : 0 < oddWeightSum := by
  have h := oddWeight_summable.sum_le_tsum ({0} : Finset ℕ)
    (fun n _ => oddWeight_nonneg n)
  have h0 : oddWeight 0 = 1 := by norm_num [oddWeight, oddMode]
  have h1 : 1 ≤ oddWeightSum := by
    simpa only [Finset.sum_singleton, h0, oddWeightSum] using h
  exact zero_lt_one.trans_le h1

/-- Every sufficiently small x has a frequency scale m with
1/4 ≤ m*x ≤ 1/3. -/
theorem odd_frequency_scale (x : ℝ) (hx : 0 < x) (hxsmall : x ≤ 1/12) :
    ∃ m : ℕ, 0 < m ∧ 1/4 ≤ (m : ℝ)*x ∧ (m : ℝ)*x ≤ 1/3 := by
  let m := ⌊1/(3*x)⌋₊
  have hmle : (m : ℝ) ≤ 1/(3*x) := Nat.floor_le (by positivity)
  have hmlt : 1/(3*x) < (m : ℝ) + 1 := Nat.lt_floor_add_one _
  have hup : (m : ℝ)*x ≤ 1/3 := by
    have h := (le_div_iff₀ (show 0 < 3*x by positivity)).mp hmle
    nlinarith
  have hlow : 1/4 ≤ (m : ℝ)*x := by
    have h := (div_lt_iff₀ (show 0 < 3*x by positivity)).mp hmlt
    nlinarith
  have hm : 0 < m := by
    by_contra hn
    have hz : m = 0 := Nat.eq_zero_of_not_pos hn
    rw [hz, Nat.cast_zero, zero_mul] at hlow
    norm_num at hlow
  exact ⟨m, hm, hlow, hup⟩

/-- A complete band of m terms yields a nonzero lower square-root bound. -/
theorem oddDeficit_lower_at_scale (x : ℝ) (m : ℕ) (hx : 0 < x)
    (hm : 0 < m) (hlow : 1/4 ≤ (m : ℝ)*x)
    (hup : (m : ℝ)*x ≤ 1/3) :
    Real.sqrt x / 8 ≤ oddDeficit x := by
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have hs : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.2 hmR
  let d : ℝ := 1/(8*(m : ℝ)*Real.sqrt (m : ℝ))
  have hterm (n : ℕ) (hn : n ∈ Finset.Ico m (2*m)) : d ≤ oddTerm x n := by
    have hnm : m ≤ n := (Finset.mem_Ico.mp hn).1
    have hnt : n < 2*m := (Finset.mem_Ico.mp hn).2
    have hnr : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnm
    have hn4 : oddMode n ≤ 4*(m : ℝ) := by
      have hh : n+1 ≤ 2*m := by omega
      have hhR : (n : ℝ)+1 ≤ 2*(m : ℝ) := by exact_mod_cast hh
      unfold oddMode
      linarith
    have hnlo : 2*(m : ℝ) ≤ oddMode n := by unfold oddMode; linarith
    have hθlo : Real.pi/2 ≤ Real.pi*oddMode n*x := by
      have h := mul_le_mul_of_nonneg_right hnlo hx.le
      nlinarith [mul_le_mul_of_nonneg_left (show 1/2 ≤ oddMode n*x by linarith) Real.pi_pos.le]
    have hθhi : Real.pi*oddMode n*x ≤ Real.pi+Real.pi/2 := by
      have h := mul_le_mul_of_nonneg_right hn4 hx.le
      have hh : oddMode n*x ≤ 3/2 := by linarith
      have hh' := mul_le_mul_of_nonneg_left hh Real.pi_pos.le
      linarith [show Real.pi*oddMode n*x = Real.pi*(oddMode n*x) by ring]
    have hc := Real.cos_nonpos_of_pi_div_two_le_of_le hθlo hθhi
    have hsle : Real.sqrt (oddMode n) ≤ 2*Real.sqrt (m : ℝ) := by
      have h := Real.sqrt_le_sqrt hn4
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)] at h
      simpa only [show Real.sqrt (4 : ℝ) = 2 by norm_num] using h
    have hprod : oddMode n * Real.sqrt (oddMode n) ≤
        8*(m : ℝ)*Real.sqrt (m : ℝ) := by
      calc
        _ ≤ (4*(m : ℝ))*(2*Real.sqrt (m : ℝ)) :=
          mul_le_mul hn4 hsle (Real.sqrt_nonneg _) (by positivity)
        _ = _ := by ring
    have hd : d ≤ oddWeight n := by
      unfold oddWeight
      dsimp [d]
      exact one_div_le_one_div_of_le (by positivity [oddMode_pos n]) hprod
    exact hd.trans (by
      unfold oddTerm
      simpa only [one_mul] using mul_le_mul_of_nonneg_right
        (show 1 ≤ 1-Real.cos (Real.pi*oddMode n*x) by linarith)
        (oddWeight_nonneg n))
  have hsum : (m : ℝ)*d ≤ oddDeficit x := by
    calc
      _ = ∑ _n ∈ Finset.Ico m (2*m), d := by
        simp [Nat.card_Ico, show 2*m-m=m by omega, nsmul_eq_mul]
      _ ≤ ∑ n ∈ Finset.Ico m (2*m), oddTerm x n :=
        Finset.sum_le_sum (fun n hn => hterm n hn)
      _ ≤ _ := (oddTerm_summable x).sum_le_tsum _
        (fun n _ => oddTerm_nonneg x n)
  have hsprod : Real.sqrt x * Real.sqrt (m : ℝ) ≤ 1 := by
    rw [← Real.sqrt_mul hx.le]
    apply le_trans (Real.sqrt_le_sqrt (show x*(m : ℝ) ≤ 1 by linarith))
    norm_num
  have hfactor : (m : ℝ)*d = 1/(8*Real.sqrt (m : ℝ)) := by
    dsimp [d]
    field_simp
  rw [hfactor] at hsum
  apply le_trans _ hsum
  apply (le_div_iff₀ (by positivity : 0 < 8*Real.sqrt (m : ℝ))).2
  nlinarith [show Real.sqrt x / 8 * (8 * Real.sqrt (m : ℝ)) =
    Real.sqrt x * Real.sqrt (m : ℝ) by ring]

theorem oddDeficit_lower (x : ℝ) (hx : 0 < x) (hxsmall : x ≤ 1/12) :
    Real.sqrt x / 8 ≤ oddDeficit x := by
  obtain ⟨m, hm, hlo, hhi⟩ := odd_frequency_scale x hx hxsmall
  exact oddDeficit_lower_at_scale x m hx hm hlo hhi

/-- Elementary upper bound of the low-frequency summands. -/
theorem oddTerm_quadratic_bound (x : ℝ) (n : ℕ) :
    oddTerm x n ≤ 8*x^2*Real.sqrt (oddMode n) := by
  have hq := oddMode_pos n
  have hs := Real.sqrt_pos.2 hq
  have hs2 := Real.sq_sqrt hq.le
  have hc := Real.one_sub_sq_div_two_le_cos (x := Real.pi * oddMode n * x)
  have hp : Real.pi^2 ≤ 16 := by nlinarith [Real.pi_pos, Real.pi_lt_four]
  have hb : 1 - Real.cos (Real.pi * oddMode n * x) ≤
      8 * (oddMode n)^2 * x^2 := by
    calc
      _ ≤ (Real.pi * oddMode n * x)^2 / 2 := by linarith
      _ = (Real.pi^2 / 2) * ((oddMode n)^2*x^2) := by ring
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_right (show Real.pi^2/2 ≤ 8 by linarith)
          (show 0 ≤ (oddMode n)^2*x^2 by positivity)
        nlinarith
  calc
    oddTerm x n ≤ (8 * (oddMode n)^2 * x^2) * oddWeight n :=
      mul_le_mul_of_nonneg_right hb (oddWeight_nonneg n)
    _ = _ := by
      unfold oddWeight
      field_simp
      nlinarith [show 8 * x^2 * oddMode n * (Real.sqrt (oddMode n))^2 =
        8*x^2*(oddMode n)^2 by rw [hs2]; ring]

/-- An actual p-series tail estimate via the integral comparison theorem. -/
theorem shifted_pseries_tail (m : ℕ) (hm : 0 < m) :
    (∑' n : ℕ, (((n+m : ℕ) : ℝ)+1) ^ (-3/2 : ℝ)) ≤
      2 / Real.sqrt (m : ℝ) := by
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have hanti : AntitoneOn (fun y : ℝ => y ^ (-3/2 : ℝ)) (Ici (m : ℝ)) := by
    intro a ha b hb hab
    exact Real.rpow_le_rpow_of_nonpos (hmR.trans_le ha) hab (by norm_num)
  have hi := integrableOn_Ioi_rpow_of_lt (a := (-3/2 : ℝ)) (by norm_num) hmR
  have h := hanti.tsum_comp_add_le_integral m hi (fun y hy => Real.rpow_nonneg (hmR.le.trans (show (m : ℝ) < y from hy).le) _)
  rw [integral_Ioi_rpow_of_lt (by norm_num) hmR] at h
  have he : (-3/2 : ℝ)+1 = -(1/2 : ℝ) := by norm_num
  rw [he, Real.rpow_neg hmR.le, ← Real.sqrt_eq_rpow] at h
  have hh : -(Real.sqrt (m : ℝ))⁻¹ / (-(1/2 : ℝ)) =
      2 / Real.sqrt (m : ℝ) := by ring
  rw [hh] at h
  simpa only [Nat.cast_add, Nat.cast_one] using h

theorem oddDeficit_upper_at_scale (x : ℝ) (m : ℕ) (hx : 0 < x)
    (hm : 0 < m) (hlow : 1/4 ≤ (m : ℝ)*x)
    (hup : (m : ℝ)*x ≤ 1/3) :
    oddDeficit x ≤ 16*Real.sqrt x := by
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have hsx := Real.sqrt_pos.2 hx
  have hsm := Real.sqrt_pos.2 hmR
  have hfront : (∑ n ∈ Finset.range m, oddTerm x n) ≤ 8*Real.sqrt x := by
    have hpoint (n : ℕ) (hn : n ∈ Finset.range m) :
        oddTerm x n ≤ 8*x*Real.sqrt x := by
      have hq : oddMode n*x ≤ 1 := by
        have hn1 : n+1 ≤ m := by exact Nat.succ_le_of_lt (Finset.mem_range.mp hn)
        have hnR : (n : ℝ)+1 ≤ (m : ℝ) := by exact_mod_cast hn1
        have hq' : oddMode n ≤ 2*(m : ℝ) := by unfold oddMode; linarith
        have h := mul_le_mul_of_nonneg_right hq' hx.le
        linarith
      have hsr : Real.sqrt (oddMode n) * Real.sqrt x ≤ 1 := by
        rw [← Real.sqrt_mul (oddMode_pos n).le]
        simpa using Real.sqrt_le_sqrt hq
      have hmul : x*Real.sqrt (oddMode n) ≤ Real.sqrt x := by
        have h := mul_le_mul_of_nonneg_right hsr hsx.le
        rw [one_mul, mul_assoc, ← pow_two, Real.sq_sqrt hx.le] at h
        linarith [mul_comm x (Real.sqrt (oddMode n))]
      calc
        _ ≤ _ := oddTerm_quadratic_bound x n
        _ = (8*x)*(x*Real.sqrt (oddMode n)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hmul (by positivity)
    calc
      _ ≤ ∑ _n ∈ Finset.range m, (8*x*Real.sqrt x) :=
        Finset.sum_le_sum (fun n hn => hpoint n hn)
      _ = (8*((m : ℝ)*x))*Real.sqrt x := by simp [nsmul_eq_mul]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hsx.le
  have hp : Summable (fun n : ℕ => (((n+m : ℕ) : ℝ)+1)^(-3/2 : ℝ)) :=
    (summable_nat_add_iff m).2 shifted_pseries_summable
  have htail : (∑' n : ℕ, oddTerm x (n+m)) ≤ 8*Real.sqrt x := by
    calc
      _ ≤ ∑' n : ℕ, 2*((((n+m : ℕ) : ℝ)+1)^(-3/2 : ℝ)) :=
        ((summable_nat_add_iff m).2 (oddTerm_summable x)).tsum_le_tsum
          (fun n => oddTerm_le_twice_pseries x (n+m)) (hp.mul_left 2)
      _ = 2*(∑' n : ℕ, (((n+m : ℕ) : ℝ)+1)^(-3/2 : ℝ)) := by rw [tsum_mul_left]
      _ ≤ 2*(2/Real.sqrt (m : ℝ)) :=
        mul_le_mul_of_nonneg_left (shifted_pseries_tail m hm) (by norm_num)
      _ ≤ _ := by
        have hh : (1/2 : ℝ) ≤ Real.sqrt (m : ℝ)*Real.sqrt x := by
          rw [← Real.sqrt_mul hmR.le]
          have h := Real.sqrt_le_sqrt hlow
          simpa only [show Real.sqrt (1/4 : ℝ) = 1/2 by norm_num] using h
        rw [show 2*(2/Real.sqrt (m : ℝ)) = 4/Real.sqrt (m : ℝ) by ring]
        apply (div_le_iff₀ hsm).2
        nlinarith [show 8*Real.sqrt x*Real.sqrt (m : ℝ) =
          8*(Real.sqrt (m : ℝ)*Real.sqrt x) by ring]
  have hsplit := (oddTerm_summable x).sum_add_tsum_nat_add m
  unfold oddDeficit
  rw [← hsplit]
  linarith

theorem oddDeficit_upper (x : ℝ) (hx : 0 < x) (hxsmall : x ≤ 1/12) :
    oddDeficit x ≤ 16*Real.sqrt x := by
  obtain ⟨m, hm, hlo, hhi⟩ := odd_frequency_scale x hx hxsmall
  exact oddDeficit_upper_at_scale x m hx hm hlo hhi

/-- A genuine two-sided estimate of the normalized odd cosine series. -/
theorem oddTemperature_boundary_bounds (x : ℝ) (hx : 0 < x) (hxsmall : x ≤ 1/12) :
    (1/(16*oddWeightSum))*Real.sqrt x ≤ 1-oddTemperature x ∧
      1-oddTemperature x ≤ (8/oddWeightSum)*Real.sqrt x := by
  have hs := oddWeightSum_pos
  have hden : 0 < 2*oddWeightSum := by positivity
  unfold oddTemperature
  rw [show 1 - (1 - oddDeficit x/(2*oddWeightSum)) =
    oddDeficit x/(2*oddWeightSum) by ring]
  constructor
  · apply (le_div_iff₀ hden).2
    have h := oddDeficit_lower x hx hxsmall
    convert h using 1 <;> field_simp <;> ring
  · apply (div_le_iff₀ hden).2
    have h := oddDeficit_upper x hx hxsmall
    convert h using 1 <;> field_simp <;> ring

end
end PC631
