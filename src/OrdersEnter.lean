import OrdersCredit
import OrdersShadowUniform

/-!
# Multiplication of packets with dependent data

The two children may now use the same underlying alphabet. Only
the registers are fresh. This permits reuse of the constructed gates
after reindexing old and new digit alphabets on a common space.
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

open Filter
variable {G : Type} [CommRing G] [Finite G]
variable {v : FinPlace K} {L : ScaledModel v κ}
variable {W : World L.series} {w : Signal W X}

namespace Circuit
variable {C : Circuit K b A q}

variable {m : ℕ} {V : Type} [Fintype V] {U : Deck V m}
variable {H M ε : ℝ}


variable {Y : Type} [Finite Y] [Nonempty Y] {B : Env Y}
variable {a : Angle} {l r : Shape} {q₁ : Direction η l a.left} {q₂ : Direction η r a.right}
variable {p : Y → X}

open SectorTap
variable {d : Type} [Finite d] {β : Module.Basis d ℤ (𝓞 K)} {r₀ : b → ℝ}
variable {x : Circuit K b A q₁} {y : Circuit K b B q₂}
variable {m₀ : b → b → b → 𝓞 K} {ha : a.η = η}

variable {Z : Type} [Finite Z] [Nonempty Z] {F : Env Z}
variable {γ θ α α' R ℓ : ℝ}

def bilinear (x : Circuit K b A q₁) (y : Circuit K b A q₂)
    (m₀ : b → b → b → 𝓞 K) (z : X) (i : b) :=
  ∑ j : b × b, m₀ i j.1 j.2 * x.out j.1 z * y.out j.2 z

omit [NumberField K] [Finite X] [Nonempty X] in
theorem bilinear_typed (x : Circuit K b A q₁) (y : Circuit K b A q₂)
    (m₀ : b → b → b → 𝓞 K) :
    A.Typed a.all (bilinear x y m₀) := by
  intro w z h
  exact funext fun i => Finset.sum_congr rfl fun j _ => by
    rw [(x.typed j.1).mono a.left_le h, (y.typed j.2).mono a.right_le h]

def enter (ha : a.η = η) (x : Circuit K b A q₁) (y : Circuit K b A q₂)
    (m₀ : b → b → b → 𝓞 K) (β : Module.Basis d ℤ (𝓞 K)) (r₀ : b → ℝ) :
    Circuit K b (Shadow.shadowEnv A (Jets.output a) d r₀) (.fork a ha q₁ q₂) :=
  .fork (x.pull Env.local_fst) (y.pull Env.local_fst) (fun i z => Box.val β z.2 i)
    (fun _ _ _ h => congrFun (congrArg (Box.val β) (h.2 le_rfl)) _) m₀

theorem enter_background (L : ScaledModel v κ)
    (x : Circuit K b A q₁) (y : Circuit K b A q₂) :
    ((enter ha x y m₀ β r₀).background H).read L =
    Shadow.record (((x.background H).read L) ⊔ ((y.background H).read L))
      (Jets.output a) β (bilinear x y m₀) r₀ H := by
  simp only [enter,background,Test.read_add,background_pull,Test.read_pull,Test.read_sum]
  rw [read_record (L:=L) (A:=Shadow.shadowEnv A (Jets.output a) d r₀) (I:=a.mid)
    (z:=fun i z => Box.val β z.2 i)
    (fun _ _ _ h => congrFun (congrArg (Box.val β) (h.2 le_rfl)) _),sup_bot_eq]
  unfold Shadow.record Read.left
  rw [Read.comap_sup (.of_forall fun _ => Env.local_fst)]
  congr 1
  unfold Shadow.signal
  refine Finset.sup_congr rfl fun i _ => ?_
  simp only [Test.read_tap,residual,out_pull]
  rfl

omit [NumberField K] [Finite X] [Nonempty X] [Finite G] in
theorem checks_enter {x : Circuit K b A q₁} {y : Circuit K b A q₂} {φ : b → 𝓞 K →+ G}
    (hx : x.Checks φ) (hy : y.Checks φ) (hm : Correct φ m₀) :
    (enter ha x y m₀ β r₀).Checks φ := by
  exact ⟨x.checks_pull _ φ hx,y.checks_pull _ φ hy,hm⟩

end Circuit
end ErdosWoods.Comparison.Orders.Tree
