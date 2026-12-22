import OrdersRegisterMaps

/-!
# An alphabet extension that restores the entire digit alphabet

One finite injectivity condition suffices for the whole fresh factor.
No hypothesis concerns costs or limiting models.
-/

set_option autoImplicit false
set_option maxHeartbeats 580000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Tree.Shadow
open Real NumberField OAI.NumberTheory.Transcendence.Arith Filter
open OAI.NumberTheory.Beal Cone ProbeCalculus SectorTap
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
variable {D X : Type} [Finite D] [Nonempty D] [Finite X] [Nonempty X]
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {A : Env X} {B : Env D}
variable {c : Cut} {J S : Type} [Fintype J] [Finite S]
variable {H ℓ ε : ℝ}
variable {b : Type} [Fintype b] {α μ ν : Type} [Fintype α] [Fintype μ] [Fintype ν]
variable {f : X → J → 𝓞 K}

variable {Y Z : Type} [Finite Y] [Nonempty Y] [Finite Z] [Nonempty Z]
variable {E : Env Y} {F : Env Z} {p γ θ : ℝ}

open WindowPrice
variable {v : FinPlace K} {κ : ℝ}
  {T V : Test K (A.prod B)} {Q U : Test K ((A.prod E).prod F)}
  {f₀ f₁ δ w : ℝ}

variable {s : Shape} {I : Sector} {η : ℝ} {q : Direction η s I}
  {r : s.Leaf → 𝓞 K} {t d e : ℝ}
  {R Y' : α → Raw K b (pool A B E F) q}
  {C C' : α → Circuit K b (pool A B E F) q}
  {M : μ → Mark K α s} {O : ν → Output.Request K (α × b)}

def joint (T : Test K (A.prod B)) (U : Test K ((A.prod E).prod F)) :=
  U.pull (recent B) + T.pull (prior E F)

structure Step (v : FinPlace K) (κ t d e : ℝ) (r : s.Leaf → 𝓞 K)
    (R Y' : α → Raw K b (pool A B E F) q)
    (C C' : α → Circuit K b (pool A B E F) q)
    (T V : Test K (A.prod B)) (Q U : Test K ((A.prod E).prod F))
    (M : μ → Mark K α s) (O : ν → Output.Request K (α × b)) where
  move : Transition v κ t d r R Y' C C' (joint T U)
  separate (z z' : ((X × D) × Y) × Z) :
    (∀ a j i, (Y' a).val j i z - r j * (R a).val j i z =
      (Y' a).val j i z' - r j * (R a).val j i z') → z.1.2 = z'.1.2
  time : 0 ≤ e
  shift : Shift v κ e r M
  permits (i : ν) : Output.Permits (∏ j, r j) (O i).m
  height (i : ν) : (O i).level ≤ d
  target : V.pull (prior E F) = marks R M t + Output.requests C O + T.pull (prior E F)
  keeps : marks Y' M t ≤ joint T U
  asks : Output.requests C' O ≤ joint T U
  pays : Q ≤ U

namespace Step
variable (P : Step v κ t d e r R Y' C C' T V Q U M O)
include P

theorem digits [Profiles] (L : ScaledModel v κ) [L.WindowLaws] :
    (total L.series E t).comap (B:=fun _ => pool A B E F) (fun _ z => z.1.2)
      ≤ (joint T U).read L := by
  refine Read.le_iff.mpr fun W w hw => (World.sees_comap
    (.of_forall fun _ => digit A B F)).mpr ⟨hw.assigns,World.sees_tap.mpr
      ⟨hw.assigns.map (.of_forall fun _ => digit A B F),?_⟩⟩
  have h : W.At (up t) (fun k p a j i => (Y' a).val j i (w k p) -
      r j * (R a).val j i (w k p)) :=
    World.at_pi.mpr fun a => World.at_pi.mpr fun j => World.at_pi.mpr
      fun i => P.move.receive hw a j i
  exact h.of_factors (.of_forall fun _ _ _ h =>
    P.separate _ _ (fun a j i => congrFun (congrFun (congrFun h a) j) i))

theorem compare [Profiles] (L : ScaledModel v κ) [L.WindowLaws] :
    (before (V.read L) (total L.series E t) (Q.read L)).cost ≤
      (after (T.read L) (U.read L)).cost + Asymptotic.const L.U (budget q b M e) := by
  rw [before_price,after_price,P.target]
  have h := P.move.restore (L:=L) P.time P.shift P.keeps P.permits P.height P.asks
    (U:=T.pull (prior E F)) (fun hw _ => by
      rw [joint,Test.read_add,World.sees_sup] at hw
      exact hw.2)
  have h₁ := P.digits L
  have h₂ : (Q.pull (recent B)).read L ≤ (joint T U).read L := by
    obtain ⟨Q',e⟩ := exists_add_of_le P.pays
    rw [joint,e,map_add,Test.read_add,Test.read_add]
    exact le_sup_of_le_left le_sup_left
  exact (((h.sup_right _).sup_right _).mono le_rfl
    (sup_le (sup_le le_rfl h₁) h₂)).cost

#print axioms compare
end Step
end ErdosWoods.Comparison.Orders.Tree.Shadow
