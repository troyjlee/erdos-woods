import OrdersMarkerLine

/-!
# Delivery of all jets prescribed by marked leaves

The two supply statements use the same integral alphabets as the price
theorem. At a candidate one gets the full order, and at each of the
common filler positions one gets the individual first-order reading.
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

open Schedule Width

variable (a : Fin n) (b : Fin c) (i : Fin (k+1))
  {d : Type} [Fintype d] (β : Basis d ℤ (𝓞 K))

open Cone WindowPrice
open Filter

variable {N U ℓ ρ η : ℝ} {I : Sector}
  {dir : Direction η s I} {α m : Type} [Fintype α] [Fintype m]

open Discount
variable {X : Type} [Finite X] [Nonempty X] {E : Env X}
  (x : α → Raw K m E dir) (p : α → Track n c k)
  (Z : V.Display n c H g) (he : 0 ≤ ε)
  {T : Test K E} {j : α} {u κ : ℝ} {r : ℕ}
  {τ : Gal(K/ℚ)} {y : ι}


def markedLeaves (A : Pattern K s k ι) (i : Fin (k+1)) (τ : Gal(K/ℚ)) (y : ι) :=
  univ.filter fun j => y ∈ A j τ i

def rawTest (t : ℝ) :=
  marks x ((Book.join (V.histories β p)).family V.scheme Z.timeAt he) t

omit [Finite X] [Nonempty X] in
theorem available {z : V.Index n c} (hz : (V.history β (p j)).Has () z) :
    (x j).line (V.scheme.leaf z) (V.scheme.label z)
      (V.scheme.physical Z.timeAt he z) t ≤ V.rawTest β x p Z he t :=
  Book.line _ V.scheme Z.timeAt he x t (Book.has_join _ hz)

theorem core_delivery (h : Pitch η) (hk : 0 < κ)
    (hpad : 2*s.height*η ≤ ε) (hu : 0 ≤ u) (ht : 3^s.height * u ≤ t)
    (hT : V.rawTest β x p Z he t ≤ T)
    {C : Circuit K m E dir} {M₀ : s.Leaf → m → m → 𝓞 K}
    (hc : (x j).Uses M₀ C) (hb : C.background t ≤ T)
    (hleg : (a,b,i) ∈ p j) (hn : r ≤ (markedLeaves A i τ y).card) (k' : m) :
    C.out k' ∈ deliveries T I κ τ
      ((M.band y).scale (exp (Z.cand a b)) (exp_pos _)) r u := by
  apply hc.orders h hk hu ht hb _ hn
  intro l hl
  have hs := (V.present_core a b i β b l τ y).mpr ⟨rfl,(mem_filter.mp hl).2⟩
  have hx := V.available β x p Z he (t:=t) (j:=j) (z:=V.core a b l τ y)
    ((V.history_iff β).mpr ⟨(a,b,i),hleg,hs⟩)
  refine ⟨V.scheme.physical Z.timeAt he (V.core a b l τ y),?_,hx.trans hT⟩
  exact h.path_sub _ _ he ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (s.depth_le l)) zero_le_two)
    h.pos.le).trans hpad)

theorem filler_delivery (h : Pitch η) (hk : 0 < κ)
    (hpad : 2*s.height*η ≤ ε) (hu : 0 ≤ u) (ht : 3^s.height * u ≤ t)
    (hT : V.rawTest β x p Z he t ≤ T)
    {C : Circuit K m E dir} {M₀ : s.Leaf → m → m → 𝓞 K}
    (hc : (x j).Uses M₀ C) (hb : C.background t ≤ T)
    (hleg : (a,b,i) ∈ p j) (z : V.Item) (k' : m) :
    C.out k' ∈ deliveries T I κ z.2.1
      ((V.band z).scale (exp (Z.filler a z)) (exp_pos _)) 1 u := by
  apply hc.orders (B:={z.1}) h hk hu ht hb _ (by simp)
  intro l hl
  rw [mem_singleton.mp hl]
  have hx := V.available β x p Z he (t:=t) (j:=j) (z:=V.aux a z)
    ((V.history_iff β).mpr ⟨(a,b,i),hleg,V.present_aux a b i β z⟩)
  refine ⟨V.scheme.physical Z.timeAt he (V.aux a z),?_,hx.trans hT⟩
  exact h.path_sub _ _ he ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (s.depth_le z.1)) zero_le_two)
    h.pos.le).trans hpad)

#print axioms core_delivery
#print axioms filler_delivery
end Palette
end ErdosWoods.Comparison.Orders.Tree.Tiling
