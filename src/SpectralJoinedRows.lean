import SpectralPrimed

/-!
# Join the original and auxiliary signals with either ordering of the letters
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Tree.Polar
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.Beal.ProbeCalculus
open NumberField OAI.NumberTheory.Transcendence.Arith Filter Finset
open scoped Classical
open Sweep Discount WindowPrice
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
  {L : ScaledModel v κ} {I : Sector} {R : Type} [Fintype R]
  {α m : Type} [Fintype α] [Fintype m]
  {U : Type} [Fintype U] [Nonempty U] {E : Env U}
  {xa : α → m → R → U → 𝓞 K} {V₀ : Reading L.series E}
  {d : α → ℝ} {h : R → ℝ} {H t : ℝ} {Y₀ : Test K E}
  (hx : ∀ a k i, E.Typed I (xa a k i))

variable {X : Type} [Fintype X] [Nonempty X] {A₀ : Env X} {Y₁ : Test K A₀}
  {ya : α → m → R → X → 𝓞 K}
  (hy : ∀ a k i, A₀.Typed I (ya a k i))
  (M N : Matrix R R (𝓞 K))


variable (e : R ⊕ R ≃ R ⊕ R)

def joinRows (xa : α → m → R → U → 𝓞 K) (ya : α → m → R → X → 𝓞 K) (a : α) (k : m)
    (i : R ⊕ R) := Sum.elim (fromLeft X (xa a k)) (fromRight U (ya a k)) (e.symm i)

omit [NumberField K] [Fintype U] [Fintype X] [Nonempty U] [Nonempty X]
  [Fintype α] [Fintype m] [Fintype R] in
include hx hy in
theorem join_typed (a : α) (k : m) (i : R ⊕ R) :
    (E.prod A₀).Typed I (joinRows e xa ya a k i) := by
  unfold joinRows
  cases e.symm i with
  | inl i => exact (hx a k i).comp Env.local_fst
  | inr i => exact (hy a k i).comp Env.local_snd

omit [NumberField K] [Fintype U] [Fintype X] [Nonempty U] [Nonempty X] in
theorem posts_pull {g : X → U} (hg : A₀.Local E g)
    (he : ∀ a k i, ya a k i = xa a k i ∘ g) :
    posts hy d h = (posts hx d h).pull hg := by
  simp only [posts,map_sum]
  refine sum_congr rfl fun a _ => sum_congr rfl fun k _ => sum_congr rfl fun i _ => ?_
  simp only [Test.tap]
  congr 2
  apply Tap.ext
  · rfl
  · exact he a k i
  · rfl

omit [NumberField K] [Fintype U] [Nonempty U] in
theorem posts_split {x : α → m → (R ⊕ R) → U → 𝓞 K}
    (ht : ∀ a k i, E.Typed I (x a k i)) (h₀ : R ⊕ R → ℝ) :
    posts ht d h₀ =
      posts (fun a k i => ht a k (e (.inl i))) d (fun i => h₀ (e (.inl i))) +
        posts (fun a k i => ht a k (e (.inr i))) d (fun i => h₀ (e (.inr i))) := by
  unfold posts
  rw [←sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [←sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [←e.sum_comp,Fintype.sum_sum_type]

omit [NumberField K] [Fintype U] [Fintype X] [Nonempty U] [Nonempty X] in
theorem separate_initial :
    posts (join_typed hx hy e) d 0 = separate (posts hx d 0) (posts hy d 0) := by
  rw [posts_split e,separate]
  congr 1
  · exact posts_pull hx _ Env.local_fst (fun a k i => by simp [joinRows];rfl)
  · exact posts_pull hy _ Env.local_snd (fun a k i => by simp [joinRows];rfl)

#print axioms separate_initial

end ErdosWoods.Comparison.Orders.Tree.Polar
