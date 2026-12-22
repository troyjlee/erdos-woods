import OrdersExponentialTail
import OrdersReserveCost
import OrdersInference
import OrdersAuxiliary

/-! # Fixed number field data and the finite program at a single level -/
set_option maxRecDepth 40000
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Tree.Tuning
open NumberField Module IsDedekindDomain OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Width
open scoped Classical BigOperators
open Real Filter Finset Circuit WindowPrice ProbeCalculus Cone Tiling
variable {G l : ℕ}

open Residue
variable {K : Type} [Field K] [NumberField K] {D m k : ℕ}
   {s : Shape} {B ε : ℝ} {ι : Type} [Fintype ι] {M : Mesh ι} {A : Pattern K s k ι}


/-- Choose the algebraic data before the number of stages. -/
structure Setup (K : Type) [Field K] [NumberField K] (D : ℕ)
    (s : Shape) (m : ℕ) (B ε : ℝ) where
  β : Basis (K →+* ℂ) ℤ (𝓞 K)
  c : ℝ
  cost : 0 ≤ c
  convert : Family.Converts β c
  low : Low K D
  v : FinPlace K
  R : Rig low v
  C : ℝ
  pos : 0 ≤ C
  size : ℕ
  size_pos : 0 < size
  height : s.height ≤ m
  good : ∀ a : ℕ, 0 < a →
    ∃ F : Family v D (a*(2^m*(2*size))) (a*size) s m, F.Good (ModO.repConstant β+B) C ε

theorem setup (K : Type) [Field K] [NumberField K] (hD : 1 < D)
    (hm : s.height ≤ m) (hB : 0 ≤ B) (hε : 0 < ε) :
    Nonempty (Setup K D s m B ε) := by
  obtain ⟨β,c,hc,hβ⟩ := Family.calibrated_basis K
  obtain ⟨L⟩ := low_exists (K:=K) hD
  obtain ⟨v,R,C,hC,size,hs,hf⟩ := Family.exists_family L s m
    (add_nonneg (ModO.repConstant_nonneg β) hB) hε
  exact ⟨β,c,hc,hβ,L,v,R,C,hC,size,hs,hm,hf⟩

variable (S : Setup K D s m B ε)

def Setup.batch (G : ℕ) := G^720*(2^m*(2*S.size))
def Setup.base (G : ℕ) := width₀ S.v m D G
include S in
theorem Setup.base_bounds : ∀ᶠ G : ℕ in atTop, (G:ℝ)^99 ≤ S.base G ∧ S.base G ≤ (G:ℝ)^104 :=
  width₀_bounds S.v m S.low.gt

def Decay (G l : ℕ) := (G:ℝ)^5700 ≤ exp (l/4)

/-- This data is chosen before the program, gap, and polarizing operators. -/
structure Program (S : Setup K D s m B ε) (M : Mesh ι) (A : Pattern K s k ι)
    (G l : ℕ) where
  eq : G = l^8
  large : (12:ℝ) ≤ l
  strong : (12:ℝ) ≤ G
  ranks : (finrank ℚ K : ℝ) ≤ G
  power : Decay G l
  low : (G:ℝ)^99 ≤ S.base G
  high : S.base G ≤ (G:ℝ)^104
  cut : whole m D l ≤ G
  num : (G:ℝ)^720 ≤ S.batch G
  den : (S.batch G:ℝ) ≤ G^721
  packet : Family S.v D (S.batch G) (G^720*S.size) s m
  good : packet.Good (ModO.repConstant S.β+B) S.C ε
  V : Palette D M A (tolerance G)
  tile : Tile V
  I : Sector
  dir : Direction (pitch G) s I
  pad : 2*s.height*pitch G ≤ slack G
  fit : 2*((k:ℝ)+1)*tolerance G ≤ slack G
  count : (Fintype.card (V.Index G (G^2)):ℝ) ≤ (G:ℝ)^7
  runs : ∀ L : Palette.Track G (G^2) k, L.legal → (L.length:ℝ) *
    (V.clock.level (Fin.last k) + M.high + k*tolerance G) ≤ (G:ℝ)^3
  length : Family.initialCost (s:=s) (b:=S.batch G) S.β S.R S.C S.c l +
    Palette.Instructions.excess G s k (tolerance G) ≤ margin l
  error : span G*(G * (Fintype.card s.Leaf *
        (finrank ℚ K * ((k:ℝ)*tolerance G)))) +
      time G * (Fintype.card (V.Index G (G^2))*(2*slack G)) ≤ 1
  time : 3^s.height*span G ≤ Tuning.time G
  ready : ∀ a (ha : 0<a), a ≤ G^100 →
    (S.R.deck (packet.widths a ha) m).Budget (pitch G) (cap G) (span G) (upper m G)
  lag : ∀ a, a ≤ G^100 → finrank ℚ K * (3*Deck.lag m (pitch G) (cap G) (span G) *
    Family.width (v:=S.v) (m:=m) (D:=D) a) ≤ 1/4
  waste : ∀ a (ha : 0<a), a ≤ G^100 →
    4*Deck.Wires.waste (S.R.deck (packet.widths a ha) m) (pitch G) I (span G) ≤
      I.mass*S.batch G/4
  tail : ∀ a, a ≤ G^100 →
    Family.tailCost (m:=m) (s:=s) (b:=S.batch G) S.β S.R a S.C S.c l
      (G^3) (Tuning.high G) ≤ unit G

#print axioms setup
end ErdosWoods.Comparison.Orders.Tree.Tuning
