import PC631.ConcreteGridExistence

/-! The actual finite Dirichlet Poisson equation is solvable and unique
for every forcing. The corrected drift and its thermodynamic limit
will use this construction rather than assuming a finite solution. -/

open scoped BigOperators

namespace PC631
noncomputable section

section Finite
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem networkLaplacian_add (g : ι → ι → ℝ) (f v : ι → ℝ) (a : ι) :
    networkLaplacian g (f+v) a=networkLaplacian g f a+networkLaplacian g v a := by
  unfold networkLaplacian
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro b _
  simp only [Pi.add_apply]
  ring

theorem networkLaplacian_smul (g : ι → ι → ℝ) (f : ι → ℝ) (s : ℝ) (a : ι) :
    networkLaplacian g (s • f) a=s*networkLaplacian g f a := by
  unfold networkLaplacian
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  simp only [Pi.smul_apply,smul_eq_mul]
  ring

def dirichletNetworkMap (g : ι → ι → ℝ) (L R : ι) (s : ℝ) :
    (ι → ℝ) →ₗ[ℝ] (ι → ℝ) where
  toFun f a := if a=L ∨ a=R then f a else s*networkLaplacian g f a
  map_add' f v := by
    funext a
    change (if a=L ∨ a=R then (f+v) a else s*networkLaplacian g (f+v) a)=
      (if a=L ∨ a=R then f a else s*networkLaplacian g f a)+
      (if a=L ∨ a=R then v a else s*networkLaplacian g v a)
    split_ifs <;> simp only [Pi.add_apply,networkLaplacian_add] <;> ring
  map_smul' c f := by
    funext a
    change (if a=L ∨ a=R then (c • f) a else s*networkLaplacian g (c • f) a)=
      c*(if a=L ∨ a=R then f a else s*networkLaplacian g f a)
    split_ifs <;> simp only [Pi.smul_apply,smul_eq_mul,networkLaplacian_smul] <;> ring

theorem dirichletNetworkMap_injective (g : ι → ι → ℝ) (L R : ι) (s : ℝ)
    (hs : s≠0) (hg : ∀ a b,0≤g a b) (hsym : ∀ a b,g a b=g b a)
    (hconn : ∀ a,a≠L → 0<g L a) :
    Function.Injective (dirichletNetworkMap g L R s) := by
  intro f v hf
  let w := f-v
  have hl := congrFun hf L
  have hr := congrFun hf R
  change (if L=L ∨ L=R then f L else s*networkLaplacian g f L)=
    (if L=L ∨ L=R then v L else s*networkLaplacian g v L) at hl
  change (if R=L ∨ R=R then f R else s*networkLaplacian g f R)=
    (if R=L ∨ R=R then v R else s*networkLaplacian g v R) at hr
  simp only [if_pos (show L=L ∨ L=R from Or.inl rfl)] at hl
  simp only [if_pos (show R=L ∨ R=R from Or.inr rfl)] at hr
  have hw : w=(0:ι→ℝ) := by
    apply network_dirichlet_harmonic_unique g w 0 L R hg hsym hconn
    · exact sub_eq_zero.mpr hl
    · exact sub_eq_zero.mpr hr
    · intro a ha hb
      have he := congrFun hf a
      change (if a=L ∨ a=R then f a else s*networkLaplacian g f a)=
        (if a=L ∨ a=R then v a else s*networkLaplacian g v a) at he
      simp only [if_neg (not_or.mpr ⟨ha,hb⟩)] at he
      unfold w
      rw [networkLaplacian_sub,mul_left_cancel₀ hs he,sub_self]
    · intro a _ _
      simp [networkLaplacian]
  exact sub_eq_zero.mp hw

theorem dirichletNetworkMap_surjective (g : ι → ι → ℝ) (L R : ι) (s : ℝ)
    (hs : s≠0) (hg : ∀ a b,0≤g a b) (hsym : ∀ a b,g a b=g b a)
    (hconn : ∀ a,a≠L → 0<g L a) :
    Function.Surjective (dirichletNetworkMap g L R s) :=
  LinearMap.surjective_of_injective (dirichletNetworkMap_injective g L R s hs hg hsym hconn)

theorem network_poisson_exists (g : ι → ι → ℝ) (L R : ι) (s : ℝ)
    (h : ι → ℝ) (hs : s≠0) (hg : ∀ a b,0≤g a b)
    (hsym : ∀ a b,g a b=g b a) (hconn : ∀ a,a≠L → 0<g L a) :
    ∃ f : ι → ℝ,f L=0 ∧ f R=0 ∧
      ∀ a,a≠L → a≠R → s*networkLaplacian g f a=h a := by
  obtain ⟨f,hf⟩ := dirichletNetworkMap_surjective g L R s hs hg hsym hconn
    (fun a => if a=L ∨ a=R then 0 else h a)
  refine ⟨f,?_,?_,?_⟩
  · have he := congrFun hf L
    change (if L=L ∨ L=R then f L else s*networkLaplacian g f L)=
      (if L=L ∨ L=R then 0 else h L) at he
    simpa only [if_pos (show L=L ∨ L=R from Or.inl rfl)] using he
  · have he := congrFun hf R
    change (if R=L ∨ R=R then f R else s*networkLaplacian g f R)=
      (if R=L ∨ R=R then 0 else h R) at he
    simpa only [if_pos (show R=L ∨ R=R from Or.inr rfl)] using he
  · intro a ha hb
    have he := congrFun hf a
    change (if a=L ∨ a=R then f a else s*networkLaplacian g f a)=
      (if a=L ∨ a=R then 0 else h a) at he
    simpa only [if_neg (not_or.mpr ⟨ha,hb⟩)] using he

end Finite

def physicalPoissonScale (n : ℕ) : ℝ := ((n+1:ℕ):ℝ)*Real.sqrt ((n+1:ℕ):ℝ)

theorem physicalPoissonScale_pos (n : ℕ) : 0<physicalPoissonScale n := by
  unfold physicalPoissonScale
  positivity

theorem concretePoisson_exists (n : ℕ) (h : Fin (n+2) → ℝ) :
    ∃ f : Fin (n+2) → ℝ,f 0=0 ∧ f (Fin.last (n+1))=0 ∧
      ∀ a : Fin (n+2),0 < a.val → a.val < n+1 →
        physicalPoissonScale n*networkLaplacian (physicalGridConductance (n+1)) f a=h a := by
  obtain ⟨f,h0,h1,hf⟩ := network_poisson_exists
    (physicalGridConductance (n+1)) 0 (Fin.last (n+1)) (physicalPoissonScale n) h
    (physicalPoissonScale_pos n).ne'
    (physicalGridConductance_nonneg (n+1))
    (physicalGridConductance_symm (n+1) (by omega))
    (physicalGridConductance_left_pos (n+1) (by omega))
  refine ⟨f,h0,h1,?_⟩
  intro a ha hb
  apply hf a
  · intro he
    rw [he] at ha
    change 0<0 at ha
    omega
  · intro he
    rw [he,Fin.val_last] at hb
    omega

def canonicalConcretePoisson (n : ℕ) (h : Fin (n+2) → ℝ) : Fin (n+2) → ℝ :=
  Classical.choose (concretePoisson_exists n h)

theorem canonicalConcretePoisson_spec (n : ℕ) (h : Fin (n+2) → ℝ) :
    canonicalConcretePoisson n h 0=0 ∧
    canonicalConcretePoisson n h (Fin.last (n+1))=0 ∧
    ∀ a : Fin (n+2),0 < a.val → a.val < n+1 →
      physicalPoissonScale n*networkLaplacian (physicalGridConductance (n+1))
        (canonicalConcretePoisson n h) a=h a :=
  Classical.choose_spec (concretePoisson_exists n h)

end
end PC631
