import SpectralCompletedRows

/-!
# The second half of a completed test repeats the initial readings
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

open ErdosWoods.Comparison.Orders.Metric
variable [LinearOrder R] (d : α → ℝ)
   (P : System K) (Y₀ : Test K E) (Y₁ : Test K A₀)

omit [LinearOrder R] [NumberField K] [Fintype U] [Fintype X] [Nonempty U] [Nonempty X] in
theorem prime_separate :
    primeTest (join_typed hx hy e) (separate Y₀ Y₁) d =
      separate (primeTest hx Y₀ d) (primeTest hy Y₁ d) := by
  rw [primeTest,separate_initial hx hy]
  simp only [primeTest,separate,map_add]
  ac_rfl

variable {first last : α → m → R → U × X → 𝓞 K}
    (hf : ∀ a k i, (E.prod A₀).Typed I (first a k i))
    (hl : ∀ a k i, (E.prod A₀).Typed I (last a k i))

theorem completed_price (F : Matrix (R ⊕ R) (R ⊕ R) (𝓞 K)) (hF : F.det ≠ 0)
    (h₁ : ∀ a k, applyRows F (joinRows e xa ya a k) = Sum.elim (first a k) (last a k))
    (hh : ∀ i, 0 ≤ h i)
    (ht : posts hl d 0 ≤ separate (primeTest hx Y₀ d) (primeTest hy Y₁ d)) :
    P.C.cost (outbound (join_typed hx hy e) F (separate Y₀ Y₁) d (Sum.elim h 0)) =
      P.C.cost (separate (primeTest hx Y₀ d) (primeTest hy Y₁ d) + posts hf d h) := by
  have h₀ : ∀ i, 0 ≤ Sum.elim h (0:R → ℝ) i := by
    rintro (i|i)
    · exact hh _
    · exact le_rfl
  have hp : posts (fun a k => applyRows_typed (join_typed hx hy e a k) F) d (Sum.elim h 0) =
      posts hf d h + posts hl d 0 := by
    rw [posts_split (Equiv.refl _)]
    simp only [posts,Equiv.refl_apply,h₁,Sum.elim_inl,Sum.elim_inr]
  rw [←prime_outbound _ _ _ _ hF h₀,prime_separate hx hy,outbound,hp]
  obtain ⟨Q,hQ⟩ := exists_add_of_le ht
  refine P.C_transfer.cost_congr fun L => ?_
  rw [hQ]
  simp only [Test.read_add]
  ac_rfl

#print axioms completed_price

end ErdosWoods.Comparison.Orders.Tree.Polar
