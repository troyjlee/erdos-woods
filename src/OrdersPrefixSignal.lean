import OrdersResidualTap
import OrdersStartingBand

/-!
# The finite projection corresponding to a full raw packet

Modulo M the output is read literally. The other quotient records
each local projection into its entire finite ring.
-/


set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Tree
open NumberField OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open Cone WindowPrice ProbeCalculus Discount
open scoped Classical Matrix

variable {K : Type} [Field K] [NumberField K] {X : Type} [Finite X] [Nonempty X]
variable {b : Type} [Fintype b] {A : Env X}
variable {η : ℝ} {s : Shape} {I : Sector} {q : Direction η s I}
variable {κ t u : ℝ} {S T : Test K A} {τ : Gal(K/ℚ)} {D : Band}

open Filter Profile ScaledModel Width
variable {v : FinPlace K} {L : ScaledModel v κ}
  {W : World L.series} {w : Signal W X}

open Real
variable {m M : ℕ} {V : Type} [Fintype V] {U : Deck V m}
variable {C : Circuit K b A q}


theorem Deck.cap (U : Deck V m) (I : Sector) :
    I.mass * log (Nat.card (∀ v, U.D v)) ≤ Deck.Wires.capacity U I := by
  have cap (v : V) : Nat.card (U.D v) ≤ Nat.card (U.F v) ^ U.n v := by
    let r (x : U.D v) (i : Fin (U.n v)) := (U.p v).readDigit x i
    have hr : Function.Injective r := by
      intro x y h
      rw [(U.p v).read_all x,(U.p v).read_all y]
      exact Finset.sum_congr rfl fun i hi =>
        congrArg ((U.p v).term i) (congrFun h ⟨i,Finset.mem_range.mp hi⟩)
    simpa only [Nat.card_fun,Nat.card_fin] using Nat.card_le_card_of_injective r hr
  rw [Nat.card_pi,Nat.cast_prod,Real.log_prod,Finset.mul_sum]
  · refine Finset.sum_le_sum fun v _ => ?_
    rw [mul_assoc,←log_pow,←Nat.cast_pow]
    have : 0 < Nat.card (U.D v) := Nat.card_pos
    exact mul_le_mul_of_nonneg_left (log_le_log (by positivity) (Nat.cast_le.mpr (cap v)))
      I.mass_pos.le
  · intro v _
    have : 0 < Nat.card (U.D v) := Nat.card_pos
    positivity

namespace Circuit

def bundle (C : Circuit K b A q) (x : X) (i : b) := C.out i x

omit [Finite X] [Nonempty X] [Fintype b] [NumberField K] in
theorem typed_bundle (C : Circuit K b A q) : A.Typed I C.bundle :=
  fun _ _ h => funext fun i => C.typed i h

def frontTap (C : Circuit K b A q) (M : ℕ) (t : ℝ) : Test K A :=
  ∑ i, Test.tap ⟨.full I,C.out i,C.typed i,M⟩ t

def bothTaps (C : Circuit K b A q) (M : ℕ) (t u : ℝ) := C.frontTap M t + C.literal u

def Encoding.all (e : Encoding C U) : (b → 𝓞 K) →+ (∀ v, U.D v) where
  toFun x v := ∑ i, e.φ v i (x i)
  map_zero' := funext fun _ => by simp
  map_add' _ _ := funext fun _ => by simp only [Pi.add_apply,map_add,Finset.sum_add_distrib]

def low (K b : Type) [Field K] [NumberField K] (M : ℕ) :
    (b → 𝓞 K) →+ (b → ModO K M) where
  toFun x i := modO M (x i)
  map_zero' := funext fun _ => by simp
  map_add' _ _ := funext fun _ => by simp

omit [Fintype b] in
theorem onto [NeZero M] : Function.Surjective (low K b M) := by
  intro y
  exact ⟨fun i => ModO.rep (RingOfIntegers.basis K) (y i),
    funext fun _ => ModO.modO_rep _ _⟩

def Encoding.Includes (e : Encoding C U) (M : ℕ) : Prop :=
  ∀ x y, e.all x = e.all y → low K b M x = low K b M y

#print axioms Deck.cap
end Circuit
end ErdosWoods.Comparison.Orders.Tree
