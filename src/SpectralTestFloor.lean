import SpectralTwoTests

/-!
# Purity and base readings of the two tests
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

omit [NumberField K] [Fintype U] [Nonempty U] in
theorem outbound_pure (h₀ : Y₀.Pure) : (outbound hx M Y₀ d h).Pure := by
  rw [outbound,Test.Pure,Test.all_add]
  exact ⟨h₀,(post_taps _).pure⟩

omit [NumberField K] [Fintype U] [Nonempty U] [Fintype X] [Nonempty X] in
theorem paired_pure (h₀ : Y₀.Pure) (h₁ : Y₁.Pure) :
    (paired hx hy M Y₀ Y₁ d h H).Pure :=
  pure_pair (outbound_pure hx M h₀) (pure_raised hy h₁)

omit [NumberField K] [Fintype U] [Nonempty U] [Fintype X] [Nonempty X] in
theorem reverse_pure (h₀ : Y₀.Pure) (h₁ : Y₁.Pure) :
    (reverseTest hx hy M N Y₀ Y₁ d h H).Pure := by
  rw [reverseTest,Test.Pure,Test.all_add]
  exact ⟨pure_pair h₀ h₁,(post_taps _).pure⟩

theorem paired_floor (Y₀ : Test K E) (Y₁ : Test K A₀) :
    (separate Y₀ Y₁).read L ≤ (paired hx hy M Y₀ Y₁ d h H).read L := by
  rw [paired,separate_read,separate_read,outbound,raised,Test.read_add,Test.read_add,
    Read.left,Read.left,Read.right,Read.right,
    Read.comap_sup (.of_forall fun _ => Env.local_fst),
    Read.comap_sup (.of_forall fun _ => Env.local_snd)]
  exact sup_le_sup le_sup_left le_sup_left

theorem reverse_floor (Y₀ : Test K E) (Y₁ : Test K A₀) :
    (separate Y₀ Y₁).read L ≤ (reverseTest hx hy M N Y₀ Y₁ d h H).read L := by
  rw [reverseTest,Test.read_add]
  exact le_sup_left

theorem test_floor :
    Middle ((paired hx hy M Y₀ Y₁ d h H).read L) ((reverseTest hx hy M N Y₀ Y₁ d h H).read L)
      ((Y₀.read L).left (fun _ => A₀) ⊔ (Y₁.read L).right (fun _ => E)) := by
  rw [←separate_read]
  exact Middle.same (paired_floor hx hy M _ _) (reverse_floor hx hy M N _ _)

#print axioms test_floor

end ErdosWoods.Comparison.Orders.Tree.Polar
