import SpectralCompanionPrice

/-!
# Realization of all offered and residual packet estimates on one tree
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Radicals
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Jets hiding Slot
open OAI.NumberTheory.Transcendence.Arith
open ErdosWoods.Comparison.Four.Spectral
open ErdosWoods.Comparison.Orders.Symmetric (J rank Rows)
open Selected Relative Descent Discount Filtration Filtration.Clip
open scoped Classical
variable {q : Ratio} {E : Type} [Field E] [NumberField E]
  (r : Radicals q.value E) {s : Size} (A F : Layout s)
  (t : A.Piece → ℕ) {n m K d Z C : ℕ}

namespace Settings
variable {A t} (V : Settings A t m K d Z C)
variable [IsGalois ℚ E] (S : Finset ℕ) (Q : ∀ v : FinPlace E, Prism v.resPrime E)
    {cuts : FinPlace E → Finset ℝ}
    (Y : ∀ v : FinPlace E, Haar.Division (Haar.base v.resPrime) (cuts v))

open Null

theorem construct {D H N : ℕ} {δ : ℝ} (o : Outer F D H N)
    (hl : A.domain.hi ≤ H) (hpos : 0 < d)
    (L : Ledger (unitCost F S Q Y) (stamp r F V.B) (r.pointsAt A F).core (cushion E D H) δ)
    {k a l : ℕ} (hk : 1 ≤ k) (hs : Z = (2^k - 1)*2^l)
    (hm : (↑(2*m*C:ℕ):ℝ) ≤ allowance C m)
    (hz : (Z:ℝ) ≤ allowance C m) (hd : (K:ℝ)*d ≤ allowance C m)
    (hn : (2*m*C) * Fintype.card V.B.Label ≤ 2^a * 2^l) :
    Nonempty (V.Split r F S Q Y (allowance C m^2 * mainRate (cushion E D H) δ K k a)
      (allowance C m^2 * auxRate (cushion E D H) δ K k a)) := by
  obtain ⟨b,hb,hu⟩ := depth_for hpos
  have h₁ := V.source_rows r F S Q Y L hk hs hm hz hn b
  have h₂ := V.companion_rows r F S Q Y L hk hs hz hn hb hu
  obtain ⟨leaf,small,total,main,aux⟩ := Realized.select
    (a:=fun f => unitCost F S Q Y f + (allowance C m^2 * mainRate (cushion E D H) δ K k a +
      (V.extension r F).charge f * (allowance C m^2 * mainRate (cushion E D H) δ K k a)))
    (b:=fun _ => extraCost (cushion E D H) δ C m k a d) h₁ h₂
  refine ⟨⟨twoDepth a l b k,leaf,small,total,?_,?_⟩⟩
  · intro f hf
    exact sub_le_iff_le_add'.mpr (main f hf)
  · intro x z h
    exact V.companion_price r F S Q Y o hl L hm hd x z h (aux z h.second)

theorem stamp_depth {k : ℕ} (C : ℕ) (B : Book A.Label) :
    ∃ a : ℕ, ∀ m Z l, Z = (2^k - 1)*2^l → m ≤ Z →
      (2*m*C) * Fintype.card B.Label ≤ 2^a * 2^l := by
  let a := 2*(2^k-1)*C * Fintype.card B.Label
  have h : a < 2^a := Nat.lt_two_pow_self
  refine ⟨a,fun m Z l hs hm => ?_⟩
  calc
    _ ≤ (2*Z*C) * Fintype.card B.Label := by gcongr
    _ = a * 2^l := by rw [hs]; unfold a;ring
    _ ≤ _ := Nat.mul_le_mul_right _ h.le

#print axioms construct
end Settings
end ErdosWoods.Comparison.Orders.Radicals
