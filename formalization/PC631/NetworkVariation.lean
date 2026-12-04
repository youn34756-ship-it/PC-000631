import Mathlib

/-! Finite reciprocal network variational identity (Sections 2 and 4).
The finite Poisson equation implies the exact energy-minimizer identity.
The construction and asymptotic estimates of the physical conductances
and convergence of the interpolants remain to be proved. -/

open scoped BigOperators

namespace PC631
noncomputable section

variable {ι : Type*} [Fintype ι]

def networkLaplacian (g : ι → ι → ℝ) (f : ι → ℝ) (a : ι) : ℝ :=
  ∑ b, g a b * (f a - f b)

def networkEnergy (g : ι → ι → ℝ) (f : ι → ℝ) : ℝ :=
  (1/2 : ℝ) * ∑ a, ∑ b, g a b * (f a - f b)^2

theorem network_green (g : ι → ι → ℝ) (f v : ι → ℝ)
    (hsym : ∀ a b, g a b = g b a) :
    (∑ a, v a * networkLaplacian g f a) =
      (1/2 : ℝ) * ∑ a, ∑ b, g a b * (v a-v b) * (f a-f b) := by
  have hswap :
      (∑ a, ∑ b, g a b * v b * (f a - f b)) =
      -(∑ a, ∑ b, g a b * v a * (f a - f b)) := by
    calc
      _ = ∑ a, ∑ b, g b a * v a * (f b-f a) := Finset.sum_comm
      _ = ∑ a, ∑ b, -(g a b * v a * (f a-f b)) := by
        apply Finset.sum_congr rfl
        intro a _
        apply Finset.sum_congr rfl
        intro b _
        rw [hsym b a]
        ring
      _ = _ := by simp only [Finset.sum_neg_distrib]
  have he :
      (∑ a, ∑ b, g a b * (v a-v b) * (f a-f b)) =
      (∑ a, ∑ b, g a b * v a * (f a-f b)) -
      (∑ a, ∑ b, g a b * v b * (f a-f b)) := by
    simp only [mul_sub, sub_mul, Finset.sum_sub_distrib]
    abel
  have hl :
      (∑ a, v a * networkLaplacian g f a) =
      (∑ a, ∑ b, g a b * v a * (f a-f b)) := by
    simp only [networkLaplacian, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    ring
  rw [he, hswap, hl]
  ring

theorem network_energy_pairing (g : ι → ι → ℝ) (f : ι → ℝ)
    (hsym : ∀ a b, g a b = g b a) :
    networkEnergy g f = ∑ a, f a * networkLaplacian g f a := by
  rw [network_green g f f hsym]
  unfold networkEnergy
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem network_energy_nonneg (g : ι → ι → ℝ) (f : ι → ℝ)
    (hg : ∀ a b, 0 ≤ g a b) : 0 ≤ networkEnergy g f := by
  unfold networkEnergy
  exact mul_nonneg (by norm_num)
    (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
      mul_nonneg (hg a b) (sq_nonneg _))

theorem network_energy_expand (g : ι → ι → ℝ) (f v : ι → ℝ)
    (hsym : ∀ a b, g a b = g b a) :
    networkEnergy g (f+v) =
      networkEnergy g f + 2*(∑ a, v a * networkLaplacian g f a) +
      networkEnergy g v := by
  rw [network_green g f v hsym]
  unfold networkEnergy
  have he :
      (∑ a, ∑ b, g a b * ((f+v) a-(f+v) b)^2) =
      (∑ a, ∑ b, g a b*(f a-f b)^2) +
      2*(∑ a, ∑ b, g a b*(v a-v b)*(f a-f b)) +
      (∑ a, ∑ b, g a b*(v a-v b)^2) := by
    calc
      _ = ∑ a, ∑ b, (g a b*(f a-f b)^2 +
          2*(g a b*(v a-v b)*(f a-f b)) +
          g a b*(v a-v b)^2) := by
        apply Finset.sum_congr rfl
        intro a _
        apply Finset.sum_congr rfl
        intro b _
        simp only [Pi.add_apply]
        ring
      _ = _ := by simp only [Finset.sum_add_distrib, Finset.mul_sum]
  rw [he]
  ring

/-- The exact finite-dimensional Poisson variational identity.
The perturbation vanishes outside the internal channels. -/
theorem network_poisson_variation (g : ι → ι → ℝ) (f v h : ι → ℝ)
    (internal : Finset ι) (scale : ℝ)
    (hsym : ∀ a b, g a b = g b a)
    (hpoisson : ∀ a ∈ internal, scale * networkLaplacian g f a = h a)
    (hboundary : ∀ a ∉ internal, v a = 0) :
    scale * networkEnergy g (f+v) - 2*(∑ a, h a*(f+v) a) =
      (scale * networkEnergy g f - 2*(∑ a, h a*f a)) +
        scale * networkEnergy g v := by
  classical
  have hcross :
      scale*(∑ a, v a*networkLaplacian g f a) = ∑ a, h a*v a := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    by_cases ha : a ∈ internal
    · calc
        _ = (scale * networkLaplacian g f a)*v a := by ring
        _ = _ := by rw [hpoisson a ha]
    · simp [hboundary a ha]
  rw [network_energy_expand g f v hsym]
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  linarith

theorem network_poisson_minimizes (g : ι → ι → ℝ) (f v h : ι → ℝ)
    (internal : Finset ι) (scale : ℝ)
    (hs : 0 ≤ scale) (hg : ∀ a b, 0 ≤ g a b)
    (hsym : ∀ a b, g a b = g b a)
    (hpoisson : ∀ a ∈ internal, scale * networkLaplacian g f a = h a)
    (hboundary : ∀ a ∉ internal, v a = 0) :
    scale * networkEnergy g f - 2*(∑ a, h a*f a) ≤
      scale * networkEnergy g (f+v) - 2*(∑ a, h a*(f+v) a) := by
  rw [network_poisson_variation g f v h internal scale hsym hpoisson hboundary]
  exact le_add_of_nonneg_right (mul_nonneg hs (network_energy_nonneg g v hg))

end
end PC631
