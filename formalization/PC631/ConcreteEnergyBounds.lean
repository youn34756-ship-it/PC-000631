import PC631.ConcreteBoundaryConductance
import PC631.ShortBondEnergy

/-!
# Actual short-bond and reservoir energy estimates

The exact physical conductance upper bound implies the d^(-5/2)
majorant required by the discrete variational argument. Consequently
the energy near the diagonal is O(sqrt(M/N)) for sampled Lipschitz
profiles, while either reservoir strip costs O(1/N).
-/

open scoped BigOperators

namespace PC631
noncomputable section

def physicalConductanceUpperConstant : ℝ := 144*Real.sqrt 3

theorem physicalConductanceUpperConstant_nonneg :
    0 ≤ physicalConductanceUpperConstant := by
  unfold physicalConductanceUpperConstant
  positivity

theorem concretePhysicalConductance_upper_rpow (N a b : ℕ)
    (hN : 0 < N) (hab : a < b) (hb : b ≤ N) :
    concretePhysicalConductance (N-1) a b ≤
      physicalConductanceUpperConstant/(((b-a:ℕ):ℝ)^(5/2:ℝ)) := by
  have h := concretePhysicalConductance_upper (N-1) a b hab (by omega)
  let r : ℝ := ((b-a:ℕ):ℝ)
  have hr : 0 < r := by dsimp [r]; exact_mod_cast (Nat.sub_pos_of_lt hab)
  have hs : Real.sqrt (r/3)*Real.sqrt 3 = Real.sqrt r := by
    rw [← Real.sqrt_mul (by positivity : 0 ≤ r/3)]
    congr 1
    ring
  have hs' : Real.sqrt (r/3) = Real.sqrt r/Real.sqrt 3 := by
    apply (eq_div_iff (ne_of_gt (Real.sqrt_pos.2 (by norm_num : (0:ℝ)<3)))).2
    exact hs
  have h' : concretePhysicalConductance (N-1) a b ≤
      144/(r^2*Real.sqrt (r/3)) := by
    simpa [r] using h
  calc
    _ ≤ 144/(r^2*Real.sqrt (r/3)) := h'
    _ = physicalConductanceUpperConstant/(r^(5/2:ℝ)) := by
      rw [hs', fractional_distance_power r hr]
      unfold physicalConductanceUpperConstant
      field_simp
      <;> ring

theorem concreteShortBondEnergy_bound (N M : ℕ)
    (f : ℕ → ℝ) (L : ℝ) (hN : 0 < N) (hL : 0 ≤ L)
    (hf : ∀ a d : ℕ, a+d+1 ≤ N →
      |f a-f (a+d+1)| ≤ L*((d:ℝ)+1)/(N:ℝ)) :
    shortBondEnergy N M
      (fun a b => concretePhysicalConductance (N-1) a b) f ≤
      2*physicalConductanceUpperConstant*L^2*
        Real.sqrt (M:ℝ)/Real.sqrt (N:ℝ) := by
  apply shortBondEnergy_bound N M
    (fun a b => concretePhysicalConductance (N-1) a b) f
    physicalConductanceUpperConstant L hN
    physicalConductanceUpperConstant_nonneg hL
  · intro a d hab
    have h := concretePhysicalConductance_upper_rpow N a (a+d+1) hN
      (by omega) hab
    have hdist : a+d+1-a = d+1 := by omega
    rw [hdist] at h
    simpa [physicalConductanceUpperConstant,Nat.cast_add] using h
  · exact hf

theorem concreteLeftBathEnergy_bound (N : ℕ) (f : ℕ → ℝ) (L : ℝ)
    (hN : 0 < N) (hL : 0 ≤ L)
    (hf : ∀ d ∈ Finset.range N,
      |f 0-f (d+1)| ≤ L*((d:ℝ)+1)/(N:ℝ)) :
    Real.sqrt (N:ℝ)*
      (∑ d ∈ Finset.range N,
        concretePhysicalConductance (N-1) 0 (d+1)*
          (f 0-f (d+1))^2) ≤
      2*physicalConductanceUpperConstant*L^2/(N:ℝ) := by
  apply boundaryBondEnergy_bound N
    (fun d => concretePhysicalConductance (N-1) 0 (d+1)) f
    physicalConductanceUpperConstant L hN
    physicalConductanceUpperConstant_nonneg hL
  · intro d hd
    have hdlt : d < N := Finset.mem_range.mp hd
    have h := concretePhysicalConductance_upper_rpow N 0 (d+1) hN
      (by omega) (by omega)
    simpa [physicalConductanceUpperConstant,Nat.cast_add] using h
  · exact hf

theorem concreteRightBathEnergy_bound (N : ℕ) (f : ℕ → ℝ) (L : ℝ)
    (hN : 0 < N) (hL : 0 ≤ L)
    (hf : ∀ d ∈ Finset.range N,
      |f N-f (N-(d+1))| ≤ L*((d:ℝ)+1)/(N:ℝ)) :
    Real.sqrt (N:ℝ)*
      (∑ d ∈ Finset.range N,
        concretePhysicalConductance (N-1) (N-(d+1)) N*
          (f N-f (N-(d+1)))^2) ≤
      2*physicalConductanceUpperConstant*L^2/(N:ℝ) := by
  apply boundaryBondEnergy_bound N
    (fun d => concretePhysicalConductance (N-1) (N-(d+1)) N)
    (fun a => f (N-a)) physicalConductanceUpperConstant L hN
    physicalConductanceUpperConstant_nonneg hL
  · intro d hd
    have hdlt : d < N := Finset.mem_range.mp hd
    have ha : N-(d+1) < N := by omega
    have h := concretePhysicalConductance_upper_rpow N (N-(d+1)) N
      hN ha (by omega)
    have hdist : N-(N-(d+1)) = d+1 := by omega
    rw [hdist] at h
    simpa [physicalConductanceUpperConstant,Nat.cast_add] using h
  · intro d hd
    simpa using hf d hd

/-- The actual physical energy in a strip of width M≤δN is O(sqrt δ),
uniformly in N, for sampled Lipschitz profiles. -/
theorem concreteShortBondEnergy_small_fraction (N M : ℕ)
    (f : ℕ → ℝ) (L δ : ℝ) (hN : 0 < N) (hL : 0 ≤ L)
    (hδ : 0 ≤ δ) (hM : (M:ℝ) ≤ δ*(N:ℝ))
    (hf : ∀ a d : ℕ, a+d+1 ≤ N →
      |f a-f (a+d+1)| ≤ L*((d:ℝ)+1)/(N:ℝ)) :
    shortBondEnergy N M
      (fun a b => concretePhysicalConductance (N-1) a b) f ≤
      2*physicalConductanceUpperConstant*L^2*Real.sqrt δ := by
  have hbase := concreteShortBondEnergy_bound N M f L hN hL hf
  have hNR : 0 < (N:ℝ) := by exact_mod_cast hN
  have hsN : 0 < Real.sqrt (N:ℝ) := Real.sqrt_pos.2 hNR
  have hsM : Real.sqrt (M:ℝ) ≤ Real.sqrt (δ*(N:ℝ)) :=
    Real.sqrt_le_sqrt hM
  have hsprod : Real.sqrt (δ*(N:ℝ)) =
      Real.sqrt δ*Real.sqrt (N:ℝ) := by
    rw [Real.sqrt_mul hδ]
  have hratio : Real.sqrt (M:ℝ)/Real.sqrt (N:ℝ) ≤ Real.sqrt δ :=
    (div_le_iff₀ hsN).2 (by rw [← hsprod]; exact hsM)
  have hc : 0 ≤ 2*physicalConductanceUpperConstant*L^2 :=
    mul_nonneg (mul_nonneg (by norm_num) physicalConductanceUpperConstant_nonneg)
      (sq_nonneg L)
  calc
    _ ≤ 2*physicalConductanceUpperConstant*L^2*
        (Real.sqrt (M:ℝ)/Real.sqrt (N:ℝ)) := by
      simpa [div_eq_mul_inv, mul_assoc] using hbase
    _ ≤ _ := mul_le_mul_of_nonneg_left hratio hc

/-- The discrete short-bond estimate applies directly to samples of a
continuum Lipschitz profile, with no extra regularity assumptions. -/
theorem concreteSampledShortBondEnergy_small_fraction (N M : ℕ)
    (F : ℝ → ℝ) (L : NNReal) (δ : ℝ) (hN : 0 < N)
    (hδ : 0 ≤ δ) (hM : (M:ℝ) ≤ δ*(N:ℝ))
    (hLip : LipschitzWith L F) :
    shortBondEnergy N M
      (fun a b => concretePhysicalConductance (N-1) a b)
      (fun a => F ((a:ℝ)/(N:ℝ))) ≤
      2*physicalConductanceUpperConstant*(L:ℝ)^2*Real.sqrt δ := by
  have hNR : 0 < (N:ℝ) := by exact_mod_cast hN
  apply concreteShortBondEnergy_small_fraction N M
    (fun a => F ((a:ℝ)/(N:ℝ))) (L:ℝ) δ hN L.property hδ hM
  intro a d hab
  have hnum : (a:ℝ) ≤ ((a+d+1:ℕ):ℝ) := by
    exact_mod_cast (by omega : a ≤ a+d+1)
  have hle : (a:ℝ)/(N:ℝ) ≤ ((a+d+1:ℕ):ℝ)/(N:ℝ) :=
    div_le_div_of_nonneg_right hnum hNR.le
  have hdist : dist ((a:ℝ)/(N:ℝ))
      (((a+d+1:ℕ):ℝ)/(N:ℝ)) = ((d:ℝ)+1)/(N:ℝ) := by
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hle)]
    push_cast
    ring
  have h := hLip.dist_le_mul ((a:ℝ)/(N:ℝ))
    (((a+d+1:ℕ):ℝ)/(N:ℝ))
  rw [hdist, Real.dist_eq] at h
  simpa only [mul_div_assoc] using h

end
end PC631
