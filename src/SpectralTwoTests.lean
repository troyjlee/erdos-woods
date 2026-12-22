import SpectralPosts

/-!
# Separate tests and the mixed reverse test on the product alphabet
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

def separate (Y₀ : Test K E) (Y₁ : Test K A₀) : Test K (E.prod A₀) :=
  Y₀.pull Env.local_fst + Y₁.pull Env.local_snd

theorem separate_read :
    (separate Y₀ Y₁).read L =
      (Y₀.read L).left (fun _ => A₀) ⊔ (Y₁.read L).right (fun _ => E) := by
  rw [separate,Test.read_add,Test.read_pull,Test.read_pull]
omit [NumberField K] [Fintype U] [Nonempty U] [Fintype X] [Nonempty X] in
theorem pure_pull {g : X → U} (hg : A₀.Local E g) (h₀ : Y₀.Pure) : (Y₀.pull hg).Pure := by
  induction Y₀ using Test.induct2 <;> simp_all [Test.Pure]

omit [NumberField K] [Fintype U] [Nonempty U] [Fintype X] [Nonempty X] in
theorem pure_pair (h₀ : Y₀.Pure) (h₁ : Y₁.Pure) : (separate Y₀ Y₁).Pure := by
  rw [separate,Test.Pure,Test.all_add]
  exact ⟨pure_pull _ h₀,pure_pull _ h₁⟩

def turn (M N : Matrix R R (𝓞 K)) (xa : α → m → R → U → 𝓞 K)
    (ya : α → m → R → X → 𝓞 K) (a : α) (k : m) :=
  coupled N (applyRows M (fromLeft X (xa a k))) (fromRight U (ya a k))

omit [NumberField K] [Fintype α] [Fintype m] [Fintype U] [Nonempty U] [Fintype X] [Nonempty X] in
include hx hy in
theorem turn_typed (a : α) (k : m) (i : R) :
    (E.prod A₀).Typed I (turn M N xa ya a k i) := by
  have he := applyRows_typed (applyRows_typed (E:=E.prod A₀)
    (x:=fromLeft X (xa a k)) (fun i => (hx a k i).comp Env.local_fst) M) N i
  have hf : (E.prod A₀).Typed I (fromRight U (ya a k) i) := (hy a k i).comp Env.local_snd
  intro x y hxy
  simp only [turn,coupled,Pi.add_apply,he hxy,hf hxy]

def outbound (Y₀ : Test K E) (d : α → ℝ) (h : R → ℝ) :=
  Y₀ + posts (fun a k => applyRows_typed (hx a k) M) d h

def paired (Y₀ : Test K E) (Y₁ : Test K A₀) (d : α → ℝ) (h : R → ℝ) (H : ℝ) :=
  separate (outbound hx M Y₀ d h) (raised hy Y₁ d H)

def reverseTest (Y₀ : Test K E) (Y₁ : Test K A₀) (d : α → ℝ) (h : R → ℝ) (H : ℝ) :=
  separate Y₀ Y₁ + posts (turn_typed hx hy M N) d (fun i => H-h i)

#print axioms turn_typed
#print axioms pure_pair

end ErdosWoods.Comparison.Orders.Tree.Polar
