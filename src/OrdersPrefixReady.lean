import OrdersD5Tune
import SpectralPoolReady

/-! # Prefix progression and the data available for every displayed modulus -/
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


def modulus (D i : ℕ) := D^(i+1)
def extension (D G : ℕ) := D^(G^8)
def positions (D G : ℕ) (i : Fin (G^40)) := modulus D i.val
def more (D G : ℕ) (i : Fin (G^40+G^8)) := modulus D i.val

theorem modulus_shift (D G i : ℕ) :
    modulus D (i+G^8) = modulus D i * extension D G := by
  rw [modulus,modulus,extension,show i+G^8+1 = i+1+G^8 by omega,pow_add]

theorem count_pos (s : Shape) : 1 ≤ Fintype.card s.Leaf := by
  suffices Nonempty s.Leaf from Fintype.card_pos
  induction s with
  | leaf => exact ⟨()⟩
  | fork l r h _ => exact ⟨Sum.inl h.some⟩

namespace Program
open Palette Sweep.Bands
variable {S : Setup K D s m B ε} (P : Program S M A G l)
    {R : Type} [Fintype R] (Y : Auxiliary.Pool R G)

def floor := Fintype.card s.Leaf * log (P.V.clock.site none).resPrime.val +
  (G:ℝ)^6 + Auxiliary.overhead K

structure PrefixReady : Prop where
  hj : 1 ≤ Fintype.card s.Leaf
  hg : (G:ℝ)^6 < log (P.V.clock.site none).resPrime.val
  h₁ : P.floor ≤ G^95
  hℓ : ∀ i, 0 < positions D G i
  hp : ∀ i, log (positions D G i) ≤ G^95
  hr : ∀ i, positions D G i ∣ D^(G^98)
  rdy : ∀ i, ReadyAt (P.V.clock.site none) (Y.reduce K) (positions D G i)
    (Fintype.card s.Leaf) P.floor
  small : ∀ i, log (positions D G i) ≤ G^45

#print axioms modulus_shift
#print axioms count_pos
end Program
end ErdosWoods.Comparison.Orders.Tree.Tuning
