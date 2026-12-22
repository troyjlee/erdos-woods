import OrdersEvent

/-!
# Phase, separation and completion for all marker translates
-/
set_option autoImplicit false
set_option maxHeartbeats 620000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Tree.Tiling
open Real Finset OAI.NumberTheory.Beal
open scoped Classical

variable {ε δ L C t w x y : ℝ} {F : Finset Band}


variable {ι J : Type} [Fintype ι]
    {M : Mesh ι} {U : Finset ι} {Z : J → Band} {W : Finset J}

open NumberField Module
open OAI.NumberTheory.Transcendence.Arith
variable {K : Type} [Field K] [NumberField K] {D q k : ℕ}
  {P : Fin (k+1) → Finset ι} {r : Fin (k+1) → ℝ}



variable {s : Shape}


namespace Palette
variable {A : Pattern K s k ι} (V : Palette D M A δ)

variable {n c : ℕ}

variable {H g : ℝ}

abbrev Display (n c : ℕ) (H g : ℝ) :=
  V.clock.Locations (V.position (n:=n) (c:=c)) V.targets H g

theorem display [IsGalois ℚ K] (hd : δ ≤ 1) (hH : 0 ≤ H)
    (hV : V.clock.level (Fin.last k) ≤ H)
    (h : (H+2) * (n * ((c:ℝ) + Fintype.card s.Leaf *
      (finrank ℚ K * (Fintype.card ι + H/log 2)))) ≤ V.clock.peak)
    (g : ℝ) : Nonempty (V.Display n c H g) := by
  refine V.clock.place (V.position (n:=n) (c:=c)) V.targets hH hd ?_ g
  refine le_trans ?_ h
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_sum,Fintype.card_fin,
    Nat.cast_mul,Nat.cast_add]
  gcongr
  apply V.total_count.trans
  gcongr

namespace Display
variable {V} (Z : V.Display n c H g)
theorem monotone {i j : V.Event n c} (h : V.position i < V.position j) :
    Z.time i + g ≤ Z.time j := Z.gap _ _ h

def cand (a : Fin n) (b : Fin c) := Z.time (a,.inl b)
def filler (a : Fin n) (x : V.Item) := Z.time (a,.inr x)

/-- A matching collection of physical bands at a fixed leaf and label.
We allow arbitrary supersets of the required markers. -/
theorem covered (a : Fin n) (b : Fin c) (i : Fin (k+1)) (j : s.Leaf) (τ : Gal(K/ℚ))
    {d : ℝ} (ha : 0 < d) (he : 0 ≤ ε) (hd : 0 ≤ δ) (hw : 2*((k:ℝ)+1)*δ ≤ ε)
    (hp : ∀ x ∈ A j τ i, displayed (M.band x) (Z.cand a b) d ha he ∈ F)
    (ht : ∀ x ∈ V.needed i, x.1 = j → x.2.1 = τ →
      displayed (V.band x) (Z.filler a x) d ha he ∈ F) :
    Profile.Covers ((V.clock.site (some i)).resPrime.val:ℝ) (Digits.bands F) := by
  have hk : (i.val:ℝ) ≤ (k:ℝ)+1 := by exact_mod_cast i.isLt.le
  have hw' : 2*(((k:ℝ)+1)*δ) ≤ ε := by linarith only [hw]
  have hk' : δ ≤ ((k:ℝ)+1)*δ := by nlinarith only [hd,Nat.cast_nonneg (α:=ℝ) k]
  have halign (x : V.Event n c) :
      Align (V.clock.level i) (((k:ℝ)+1)*δ) (Z.time x) (V.targets x i) := by
    obtain ⟨m,h⟩ := Z.phase x i
    exact ⟨m,h.trans hk'⟩
  refine (V.obey j τ i).covers
    (p:=fun x => Z.filler a ⟨j,τ,.inl x⟩)
    (r:=fun x => Z.filler a ⟨j,τ,.inr x⟩)
    (by exact_mod_cast (V.clock.site (some i)).resPrime.property.one_lt)
    ha he (hd.trans hk') hw' (((V.tape j τ).bounds i).2.trans
      (add_le_add_right (mul_le_mul_of_nonneg_right hk hd) _))
    (halign (a,.inl b)) (fun x => halign (a,.inr ⟨j,τ,.inl x⟩))
    (fun x _ => halign (a,.inr ⟨j,τ,.inr x⟩)) hp
    (fun x => ht _ (V.head_mem i j τ x) rfl rfl)
    (fun x hx => ht _ ((V.tail_mem i j τ x).2 hx) rfl rfl)

#print axioms covered
end Display
end Palette
end ErdosWoods.Comparison.Orders.Tree.Tiling
