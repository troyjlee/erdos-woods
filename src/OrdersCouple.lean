import OrdersCircuitPull

/-!
# A gate on two independent packets and a middle register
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

def target (x : Circuit K b A q₁) (y : Circuit K b B q₂)
    (m₀ : b → b → b → 𝓞 K) (z : X × Y) (i : b) :=
  ∑ j : b × b, m₀ i j.1 j.2 * x.out j.1 z.1 * y.out j.2 z.2

omit [NumberField K] [Finite X] [Nonempty X] [Finite Y] [Nonempty Y] in
theorem target_typed (x : Circuit K b A q₁) (y : Circuit K b B q₂)
    (m₀ : b → b → b → 𝓞 K) :
    (A.prod B).Typed a.all (target x y m₀) := by
  intro w z h
  exact funext fun i => Finset.sum_congr rfl fun j _ => by
    rw [(x.typed j.1).mono a.left_le h.1,(y.typed j.2).mono a.right_le h.2]

abbrev joined (A : Env X) (B : Env Y) (a : Angle) (d : Type) [Finite d] (r₀ : b → ℝ) :=
  Shadow.shadowEnv (A.prod B) (Jets.output a) d r₀

def couple (ha : a.η = η) (x : Circuit K b A q₁) (y : Circuit K b B q₂)
    (m₀ : b → b → b → 𝓞 K) (β : Module.Basis d ℤ (𝓞 K)) (r₀ : b → ℝ) :
    Circuit K b (joined A B a d r₀) (.fork a ha q₁ q₂) :=
  .fork (x.pull (Env.local_fst.comp Env.local_fst)) (y.pull (Env.local_snd.comp Env.local_fst))
    (fun i z => Box.val β z.2 i)
    (fun _ _ _ h => congrFun (congrArg (Box.val β) (h.2 le_rfl)) _) m₀

theorem couple_background (L : ScaledModel v κ) :
    ((couple ha x y m₀ β r₀).background H).read L =
    Shadow.record (((x.background H).read L).left (fun _ => B) ⊔
      ((y.background H).read L).right (fun _ => A)) (Jets.output a) β (target x y m₀) r₀ H := by
  simp only [couple,background,Test.read_add,
    background_pull, Test.read_pull,Test.read_sum]
  rw [read_record (L:=L) (A:=joined A B a d r₀) (I:=a.mid)
    (z:=fun i z => Box.val β z.2 i)
    (fun _ _ _ h => congrFun (congrArg (Box.val β) (h.2 le_rfl)) _),sup_bot_eq]
  unfold Shadow.record Read.left Read.right
  rw [Read.comap_sup (.of_forall fun _ => Env.local_fst),
    Read.comap_comap (.of_forall fun _ => Env.local_fst) (.of_forall fun _ => Env.local_fst),
    Read.comap_comap (.of_forall fun _ => Env.local_snd) (.of_forall fun _ => Env.local_fst)]
  congr 1
  unfold Shadow.signal
  refine Finset.sup_congr rfl fun i _ => ?_
  simp only [Test.read_tap,residual,out_pull]
  rfl

def source (C : Circuit K b A q) (L : ScaledModel v κ) (H : ℝ) : Reading L.series A :=
  Read.tap (up H) (fun _ x j i => C.terminal j i x)

omit [Fintype V] in
theorem source_eq (e : C.Encoding U) :
    C.source L H = e.wires.tap L.series H := by
  apply le_antisymm
  · refine Read.le_iff.mpr fun W w h => ?_
    exact World.sees_tap.mpr ⟨h.assigns,World.at_pi.mpr fun j =>
      World.at_pi.mpr fun i => e.input h j i⟩
  · refine Read.le_iff.mpr fun W w h => ?_
    refine World.sees_tap.mpr ⟨h.assigns,(World.sees_tap.mp h).2.of_factors
      (.of_forall fun _ _ _ he => ?_)⟩
    change (fun v j => U.seed v j (reduce (e.φ v) (C.terminal j) _)) =
      (fun v j => U.seed v j (reduce (e.φ v) (C.terminal j) _))
    exact funext fun v => funext fun j => congrArg (U.seed v j) (Finset.sum_congr rfl
      fun i _ => congrArg (e.φ v i) (congrFun (congrFun he j) i))

end Circuit
end ErdosWoods.Comparison.Orders.Tree
