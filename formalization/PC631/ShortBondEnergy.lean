import PC631.BoundarySource

/-!
# Uniform small-distance energy control (Section 2.2)

For N+1 channels numbered 0,...,N, each positive distance d+1
occurs N-d times among unordered pairs. The hypothesis is precisely
the upper bound in (8), together with the sampled Lipschitz bound.
The result proves the rescaled near-diagonal energy is bounded by
2 C L² sqrt(M/N). No actual transfer asymptotic (8) is proved here.
-/

open scoped BigOperators

namespace PC631
noncomputable section

theorem inverseSqrt_step (n : ℕ) :
    1 / Real.sqrt ((n : ℝ)+1) ≤
      2*(Real.sqrt ((n : ℝ)+1)-Real.sqrt (n : ℝ)) := by
  have hn : 0 ≤ (n : ℝ) := by positivity
  have hp : 0 < Real.sqrt ((n : ℝ)+1) := by positivity
  apply (div_le_iff₀ hp).2
  have h1 := Real.sq_sqrt hn
  have h2 := Real.sq_sqrt (show 0 ≤ (n : ℝ)+1 by positivity)
  nlinarith [sq_nonneg (Real.sqrt ((n : ℝ)+1)-Real.sqrt (n : ℝ))]

theorem inverseSqrt_sum_le (M : ℕ) :
    (∑ d ∈ Finset.range M, 1 / Real.sqrt ((d : ℝ)+1)) ≤
      2*Real.sqrt (M : ℝ) := by
  induction M with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ]
    linarith [inverseSqrt_step m]

/-- A single sampled Lipschitz edge times a fractional conductance. -/
theorem fractional_edge_energy_le (C L N d g z : ℝ)
    (hC : 0 ≤ C) (hL : 0 ≤ L) (hN : 0 < N) (hd : 0 < d)
    (hg : g ≤ C/d^(5/2 : ℝ)) (hz : |z| ≤ L*d/N) :
    g*z^2 ≤ (C*L^2/N^2) / Real.sqrt d := by
  have hdS := Real.sqrt_pos.2 hd
  have hpos : 0 ≤ L*d/N := by positivity
  have hsq : z^2 ≤ (L*d/N)^2 := by
    have hh : |z|^2 ≤ (L*d/N)^2 := by gcongr
    simpa only [sq_abs] using hh
  rw [fractional_distance_power d hd] at hg
  calc
    _ ≤ (C/(d^2*Real.sqrt d)) * (L*d/N)^2 :=
      mul_le_mul hg hsq (sq_nonneg _) (by positivity)
    _ = _ := by field_simp <;> ring

/-- Exact enumeration of the short unordered bonds on the discrete
interval. No diagonal term and no double counting. -/
def shortBondEnergy (N M : ℕ) (g : ℕ → ℕ → ℝ) (f : ℕ → ℝ) : ℝ :=
  Real.sqrt (N : ℝ) *
    ∑ d ∈ Finset.range M, ∑ a ∈ Finset.range (N-d),
      g a (a+d+1) * (f a-f (a+d+1))^2

theorem shortBondEnergy_bound (N M : ℕ)
    (g : ℕ → ℕ → ℝ) (f : ℕ → ℝ) (C L : ℝ)
    (hN : 0 < N) (hC : 0 ≤ C) (hL : 0 ≤ L)
    (hg : ∀ a d : ℕ, a+d+1 ≤ N →
      g a (a+d+1) ≤ C / (((d : ℝ)+1)^(5/2 : ℝ)))
    (hf : ∀ a d : ℕ, a+d+1 ≤ N →
      |f a-f (a+d+1)| ≤ L*((d : ℝ)+1)/(N : ℝ)) :
    shortBondEnergy N M g f ≤
      2*C*L^2*Real.sqrt (M : ℝ)/Real.sqrt (N : ℝ) := by
  have hNR : 0 < (N : ℝ) := by exact_mod_cast hN
  have hsN : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.2 hNR
  let k : ℝ := C*L^2/(N : ℝ)^2
  have hk : 0 ≤ k := by dsimp [k]; positivity
  have hrow (d : ℕ) :
      (∑ a ∈ Finset.range (N-d), g a (a+d+1)*(f a-f (a+d+1))^2) ≤
        (N : ℝ)*(k/Real.sqrt ((d : ℝ)+1)) := by
    calc
      _ ≤ ∑ _a ∈ Finset.range (N-d), k/Real.sqrt ((d : ℝ)+1) := by
        apply Finset.sum_le_sum
        intro a ha
        have ha' := Finset.mem_range.mp ha
        have hd' : a+d+1 ≤ N := by omega
        exact fractional_edge_energy_le C L (N : ℝ) ((d : ℝ)+1)
          (g a (a+d+1)) (f a-f (a+d+1)) hC hL hNR (by positivity)
          (hg a d hd') (hf a d hd')
      _ = ((N-d : ℕ) : ℝ)*(k/Real.sqrt ((d : ℝ)+1)) := by
        simp [nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (by exact_mod_cast Nat.sub_le N d) (by positivity)
  have hsum :
      (∑ d ∈ Finset.range M, (N : ℝ)*(k/Real.sqrt ((d : ℝ)+1))) =
      (N : ℝ)*k*(∑ d ∈ Finset.range M, 1/Real.sqrt ((d : ℝ)+1)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d _
    ring
  unfold shortBondEnergy
  calc
    _ ≤ Real.sqrt (N : ℝ) *
      ∑ d ∈ Finset.range M, (N : ℝ)*(k/Real.sqrt ((d : ℝ)+1)) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun d _ => hrow d))
        hsN.le
    _ = Real.sqrt (N : ℝ)*((N : ℝ)*k)*
        (∑ d ∈ Finset.range M, 1/Real.sqrt ((d : ℝ)+1)) := by
      rw [hsum]
      ring
    _ ≤ Real.sqrt (N : ℝ)*((N : ℝ)*k)*(2*Real.sqrt (M : ℝ)) :=
      mul_le_mul_of_nonneg_left (inverseSqrt_sum_le M) (by positivity)
    _ = _ := by
      have he : Real.sqrt (N : ℝ)/(N : ℝ) =
          1/Real.sqrt (N : ℝ) := by
        apply (div_eq_div_iff (ne_of_gt hNR) (ne_of_gt hsN)).2
        simpa only [← pow_two, Real.sq_sqrt hNR.le, one_mul]
      dsimp [k]
      calc
        _ = (2*C*L^2*Real.sqrt (M : ℝ)) *
            (Real.sqrt (N : ℝ)/(N : ℝ)) := by field_simp <;> ring
        _ = _ := by rw [he]; ring

/-- Bath-incident edges cost O(1/N) after rescaling. A single
boundary has only one edge per positive distance, not N-d edges. -/
theorem boundaryBondEnergy_bound (N : ℕ) (g : ℕ → ℝ) (f : ℕ → ℝ)
    (C L : ℝ) (hN : 0 < N) (hC : 0 ≤ C) (hL : 0 ≤ L)
    (hg : ∀ d ∈ Finset.range N,
      g d ≤ C/(((d : ℝ)+1)^(5/2 : ℝ)))
    (hf : ∀ d ∈ Finset.range N,
      |f 0-f (d+1)| ≤ L*((d : ℝ)+1)/(N : ℝ)) :
    Real.sqrt (N : ℝ) * (∑ d ∈ Finset.range N,
      g d*(f 0-f (d+1))^2) ≤ 2*C*L^2/(N : ℝ) := by
  have hNR : 0 < (N : ℝ) := by exact_mod_cast hN
  have hsN : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.2 hNR
  let k : ℝ := C*L^2/(N : ℝ)^2
  have hk : 0 ≤ k := by dsimp [k]; positivity
  calc
    _ ≤ Real.sqrt (N : ℝ) *
      (∑ d ∈ Finset.range N, k/Real.sqrt ((d : ℝ)+1)) := by
        apply mul_le_mul_of_nonneg_left _ hsN.le
        apply Finset.sum_le_sum
        intro d hd
        exact fractional_edge_energy_le C L (N : ℝ) ((d : ℝ)+1)
          (g d) (f 0-f (d+1)) hC hL hNR (by positivity) (hg d hd) (hf d hd)
    _ = Real.sqrt (N : ℝ)*k*
      (∑ d ∈ Finset.range N, 1/Real.sqrt ((d : ℝ)+1)) := by
        rw [mul_assoc, Finset.mul_sum]
        congr 1
        apply Finset.sum_congr rfl
        intro d _
        ring
    _ ≤ Real.sqrt (N : ℝ)*k*(2*Real.sqrt (N : ℝ)) :=
      mul_le_mul_of_nonneg_left (inverseSqrt_sum_le N) (by positivity)
    _ = _ := by
      dsimp [k]
      calc
        _ = (2*C*L^2/(N : ℝ)^2)*(Real.sqrt (N : ℝ))^2 := by ring
        _ = _ := by rw [Real.sq_sqrt hNR.le]; field_simp

end
end PC631
