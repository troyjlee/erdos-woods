import OrdersSweepPredict
import OrdersTrackDelivery
import OrdersPlacement

/-! # Placing all the code bands inside one fresh fibre -/
set_option autoImplicit false
set_option maxHeartbeats 950000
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


open Sweep
/-- One physical strip per candidate and piece, or one common filler strip. -/
abbrev Spot (n c : ℕ) := Fin n × ((Fin c × ι) ⊕ V.Item)

def groupAt (x : V.Spot n c) : V.Event n c :=
  (x.1,x.2.map Prod.fst id)

def pieceAt (x : V.Spot n c) : Band :=
  x.2.elim (fun i => M.band i.2) V.band

/-- The mesh assumptions enter the predictor only through this separated display. -/
structure Clear (H : ℝ) : Prop where
  bounded : InBounds M
  apart : ∀ a b (x : ℝ), x ∈ M.band a → x ∈ M.band b → a = b
  level : V.clock.level (Fin.last k) ≤ H
  high : M.high ≤ H

variable {V}
theorem Clear.bounds (h : V.Clear H) (x : V.Spot n c) :
    1 ≤ (V.pieceAt x).lo ∧ log (V.pieceAt x).hi ≤ H := by
  rcases x with ⟨a,⟨b,y⟩|z⟩
  · exact ⟨(h.bounded y).1,(h.bounded y).2.trans h.high⟩
  · exact V.filler_range h.bounded h.level z

theorem Clear.injective (h : V.Clear H) (a b : V.Spot n c)
    (he : V.groupAt a = V.groupAt b) (x : ℝ) (ha : x ∈ V.pieceAt a) (hb : x ∈ V.pieceAt b) :
    a = b := by
  rcases a with ⟨a,⟨u,y⟩|z⟩ <;> rcases b with ⟨b,⟨v,w⟩|q⟩ <;>
    simp [groupAt] at he
  · rw [he.1,he.2,h.apart y w x ha hb]
  · rw [he.1,he.2]

namespace Display
variable (Z : V.Display n c H g)
theorem simple : Simple (V.clock.site none).resPrime Z.time H := ⟨Z.unique⟩

def seam : Seam (V.clock.site none).resPrime Z.time H := Z.simple.seam.some

def folded (h : V.Clear H) : Bands (V.clock.site none).resPrime (V.Spot n c) :=
  Z.seam.bands V.groupAt V.pieceAt h.bounds Z.simple h.injective

theorem show_spot (h : V.Clear H) (a : V.Spot n c) :
    (Z.folded h).visible a =
      (V.pieceAt a).scale (exp (Z.time (V.groupAt a))) (exp_pos _) :=
  Z.seam.visible V.groupAt V.pieceAt h.bounds Z.simple h.injective a

theorem spot_length (h : V.Clear H) (a : V.Spot n c) :
    ((Z.folded h).band a).len = (V.pieceAt a).len := Band.len_scale _ _ (exp_pos _)

#print axioms show_spot
end Display
end Palette
end ErdosWoods.Comparison.Orders.Tree.Tiling
