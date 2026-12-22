import OrdersD5Shift

/-! # Raising a residual digit only above its own observed depth -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Tree.PacketBatch
open NumberField Module Finset OAI.NumberTheory.Transcendence.Arith Filter OAI.NumberTheory.Beal
open Cone WindowPrice ProbeCalculus Discount Real Schedule Sweep Sweep.Bands Implementation
open scoped Classical Matrix BigOperators

variable {K : Type} [Field K] [NumberField K] {η ε : ℝ} {s : Shape} {I : Sector}
  {q : Direction η s I} {m : Type} [Fintype m]
  {χ Ω R : Type} [Fintype Ω] [Fintype R]
  (B : PacketBatch K m q χ Ω) (T : PanelTime K s χ) (P : System K)

variable {κ : ℝ} {v : FinPlace K} (L : ScaledModel v κ)
    (W : Matrix R Ω (𝓞 K)) (d : R → ℝ) (ℓ ξ : ℕ)
    [NeZero ℓ] [NeZero ξ]


theorem quotient_price {X : Type} [Fintype X] [Nonempty X] {A : Env X}
    {y : X → 𝓞 K} {u h : ℝ} (hy : A.Typed I y) (hu : h ≤ u) :
    (see L.series A u (modO (ℓ*ξ) ∘ y)).UB
      (see L.series A h y ⊔ see L.series A u (modO ℓ ∘ y))
      (Asymptotic.const L.U (I.mass*(u-h)*(finrank ℚ K*log ξ))) := by
  have hr : ∀ x z : 𝓞 K, modO (ℓ*ξ) x = modO (ℓ*ξ) z → modO ℓ x = modO ℓ z := by
    intro x z hx
    rw [←sub_eq_zero,←map_sub,modO_eq_zero,Nat.cast_mul] at hx
    rw [←sub_eq_zero,←map_sub,modO_eq_zero]
    exact dvd_trans (dvd_mul_right _ _) hx
  have he := Fiber.increment (L:=L.series) (p:=(modO (ℓ*ξ)).toAddMonoidHom)
    (r:=(modO ℓ).toAddMonoidHom) hy hu hr modO_surjective
  have ha : (ℓ:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne ℓ
  have hb : (ξ:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne ξ
  rw [ModO.card,ModO.card,Nat.cast_pow,Nat.cast_pow,log_pow,log_pow,
    Nat.cast_mul,log_mul ha hb,mul_add,add_sub_cancel_left] at he
  exact he

#print axioms quotient_price
end ErdosWoods.Comparison.Orders.Tree.PacketBatch
