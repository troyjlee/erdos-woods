import SelectedCascadeShrink
/-! Lifting a calculus of finite linear expressions to reduced readings. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Cascade
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith Cone WindowPrice
open scoped Classical ComplexConjugate BigOperators Matrix


open ProbeCalculus Sensor Profile Filter Topology
namespace Ledger

variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
  {L : ScaledModel v κ} {X : L.I → Type} {A : ∀ k : L.ι, Env (X k.1)}
  {I : Sector} {W : World L.series} {x : W.Val (fun k => X k.1)}


abbrev Raw (L : ScaledModel v κ) (X : L.I → Type) := ∀ m, X m → L.B

def amplify (L : ScaledModel v κ) {X : L.I → Type} (u : L.I → L.B) (a : Raw L X) : Raw L X :=
  fun m y => u m * a m y

def reduce (L : ScaledModel v κ) {X : L.I → Type} (a : Raw L X) : ∀ k : L.ι, X k.1 → L.R k :=
  fun k y => L.red k (a k.1 y)

structure Clean (L : ScaledModel v κ) {X : L.I → Type}
    (A : ∀ k : L.ι, Env (X k.1)) (I : Sector) (a : Raw L X) : Prop where
  safe : ∀ m y, a m y ∈ (L.lab m).O
  typed : ∀ k, (A k).Typed I (a k.1)

namespace Clean
variable {a b : Raw L X}

theorem reduced (ha : Clean L A I a) :
    ∀ᶠ k : L.ι in L.U, (A k).Typed I (reduce (L := L) (X := X) a k) :=
  .of_forall fun k _ _ h => congrArg (L.red k) (ha.typed k h)

theorem add (ha : Clean L A I a) (hb : Clean L A I b) :
    Clean L A I (a+b) :=
  ⟨fun _ _ => add_mem (ha.safe ..) (hb.safe ..),
    fun k _ _ h => congrArg₂ (·+·) (ha.typed k h) (hb.typed k h)⟩

theorem zero : Clean L A I 0 :=
  ⟨fun _ _ => zero_mem _, fun _ _ _ _ => rfl⟩

theorem scale {u : L.I → L.B} {d : ℝ} (hu : Tiny L u d) (hd : 0 < d)
    (ha : Clean L A I a) : Clean L A I (amplify L u a) :=
  ⟨fun m _ => mul_mem (hu.safe hd m) (ha.safe ..),
    fun k _ _ h => congrArg (u k.1 * ·) (ha.typed k h)⟩

theorem code [∀ m, Finite (X m)] (ha : Clean L A I a) :
    ∀ᶠ k : L.ι in L.U, ∀ y, a k.1 y ∈ (L.lab k.1).S k.2 := by
  rw [L.eventually_iff]
  exact .of_forall fun m =>
    eventually_all.mpr fun y => (L.lab m).eventually_mem_S (ha.safe m y)

theorem sum {α : Type} {s : Finset α} {f : α → Raw L X}
    (ha : ∀ i ∈ s, Clean L A I (f i)) : Clean L A I (∑ i ∈ s, f i) :=
  sum_induction _ _ (fun _ _ => add) zero ha

#print axioms code
end Clean
end Ledger
end ErdosWoods.Comparison.Orders.Cascade
