import SpectralTwoTests
import SpectralMiddleRecover

/-!
# Adding the initial readings to any invertible face preserves its price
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


def primeTest (Y₀ : Test K E) (d : α → ℝ) := Y₀ + posts hx d 0

omit [NumberField K] [Fintype U] [Nonempty U] in
theorem pure_prime (h₀ : Y₀.Pure) : (primeTest hx Y₀ d).Pure := by
  rw [primeTest,Test.Pure,Test.all_add]
  exact ⟨h₀,(post_taps hx).pure⟩

variable (P : System K) (Y : Test K E)

theorem prime_outbound [DecidableEq R] (hm : M.det ≠ 0) (hh : ∀ i, 0 ≤ h i) :
    P.C.cost (outbound hx M (primeTest hx Y d) d h) =
      P.C.cost (outbound hx M Y d h) := by
  refine P.C_transfer.cost_congr fun L => ?_
  let hy := fun a k => applyRows_typed (hx a k) M
  have he : (posts hx d 0).read L ≤ (posts hy d h).read L := by
    apply (posted hx).mpr
    intro a k i
    apply invertible_visible hm _ i
    intro j
    apply visible_anti (show d a + (0 : R → ℝ) i ≤ d a + h j from add_le_add le_rfl (hh _))
    exact (posted hy).mp le_rfl a k j
  simp only [outbound,primeTest,Test.read_add,sup_assoc,sup_eq_right.mpr he]

theorem prime_raised (hH : 0 ≤ H) :
    P.C.cost (raised hx (primeTest hx Y d) d H) =
      P.C.cost (raised hx Y d H) := by
  refine P.C_transfer.cost_congr fun L => ?_
  have he : (posts hx d 0).read L ≤ (posts hx d (fun _ => H)).read L := by
    apply (posted hx).mpr
    intro a k i
    apply visible_anti (show d a + (0 : R → ℝ) i ≤ d a + H from add_le_add le_rfl hH)
    exact (posted hx).mp le_rfl a k i
  rw [raised,raised,primeTest,Test.read_add,Test.read_add,Test.read_add,sup_assoc,sup_eq_right.mpr he]

#print axioms prime_outbound
#print axioms prime_raised

end ErdosWoods.Comparison.Orders.Tree.Polar
