import SpectralCurrentOrders

/-!
# Literal tests of a batch of signals with row-dependent increments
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

def posts (d : α → ℝ) (h : R → ℝ) : Test K E :=
  ∑ a, ∑ k, ∑ i, Test.tap ⟨.full I,xa a k i,hx a k i,0⟩ (d a + h i)

omit [NumberField K] [Fintype U] [Nonempty U] in
theorem post_taps : (posts hx d h).Taps := by simp [posts,Test.Taps]

theorem read_literal {f : U → 𝓞 K} (hf : E.Typed I f) :
    (Test.tap (K:=K) ⟨.full I,f,hf,0⟩ t).read L = see L.series E t f := by
  refine Read.ext fun W w hw => ?_
  rw [Test.read_tap,Tap.sees_read,World.sees_tap]
  simp only [hw,true_and]
  exact World.hasTapMod_iff_at (c:=.full I)
    (hw.typed (f:=fun _ => f) (.of_forall fun _ => hf)) (hw.zero.map _)

theorem read_posts :
    (posts hx d h).read L =
      univ.sup fun a => univ.sup fun k => univ.sup fun i =>
        see L.series E (d a + h i) (xa a k i) := by
  simp only [posts,Test.read_sum,read_literal]

theorem posted :
    (posts hx d h).read L ≤ V₀ ↔
    ∀ a k i, xa a k i ∈ visible (𝓞 K) V₀ (d a + h i) := by
  simp only [read_posts,Finset.sup_le_iff,mem_univ,forall_const,mem_visible]

def raised (Y₀ : Test K E) (d : α → ℝ) (H : ℝ) :=
  Y₀ + posts hx d (fun _ => H)

theorem read_raised : (raised hx Y₀ d H).read L = Y₀.read L ⊔ lights L E d H xa := by
  rw [raised,Test.read_add,read_posts]
  rfl

omit [NumberField K] [Fintype U] [Nonempty U] in
theorem pure_raised (h₀ : Y₀.Pure) : (raised hx Y₀ d H).Pure := by
  rw [raised,Test.Pure,Test.all_add]
  exact ⟨h₀,(post_taps hx).pure⟩

#print axioms read_raised

end ErdosWoods.Comparison.Orders.Tree.Polar
