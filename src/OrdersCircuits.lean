import OrdersExpansion
import OrdersConvolution

/-!
# Batch circuits

A finite integral alphabet can be bilinearly combined with another
at each internal node, with arbitrary integral coefficients between
input and output coordinates. A residual tap at the gate accounts for
the discrepancy between the bilinear expression and the next node.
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

variable (K b A) in
inductive Circuit : {s : Shape} → {I : Sector} → Direction η s I → Type
  | leaf {I : Sector} {hm : I.mass = η^2/100}
      (u : b → X → 𝓞 K) (tu : ∀ i, A.Typed I (u i)) :
      Circuit (.leaf I hm)
  | fork {a : Angle} {ha : a.η = η} {l r : Shape}
      {L : Direction η l a.left} {R : Direction η r a.right}
      (x : Circuit L) (y : Circuit R)
      (z : b → X → 𝓞 K) (typed : ∀ i, A.Typed a.mid (z i))
      (m : b → b → b → 𝓞 K) :
      Circuit (.fork a ha L R)

namespace Circuit

def out : ∀ {s I} {q : Direction η s I}, Circuit K b A q → b → X → 𝓞 K
  | _,_,_,.leaf u _ => u
  | _,_,_,.fork _ _ z _ _ => z

omit [NumberField K] [Finite X] [Nonempty X] [Fintype b] in
theorem typed (C : Circuit K b A q) (i : b) : A.Typed I (C.out i) := by
  cases C with
  | leaf _ tu => exact tu i
  | fork _ _ _ tz _ => exact tz i

def terminal : ∀ {s I} {q : Direction η s I}, Circuit K b A q → s.Leaf → b → X → 𝓞 K
  | _,_,_,.leaf u _,_ => u
  | _,_,_,.fork x y _ _ _, j => Sum.elim x.terminal y.terminal j

omit [NumberField K] [Finite X] [Nonempty X] [Fintype b] in
theorem terminal_typed (C : Circuit K b A q) (j : s.Leaf) (i : b) :
    A.Typed (q.sector j) (C.terminal j i) := by
  induction C with
  | leaf _ tu => exact tu i
  | @fork a ha l r L R x y z tz m X Y =>
    rcases (show l.Leaf ⊕ r.Leaf from j) with k|k
    · exact X k
    · exact Y k

def record (f : b → X → 𝓞 K) (tf : ∀ i, A.Typed I (f i)) : Test K A :=
  ∑ i, Test.tap ⟨.full I,f i,tf i,0⟩ 0

variable {a : Angle} {l r : Shape} {L : Direction η l a.left} {R : Direction η r a.right}

def residual (x : Circuit K b A L) (y : Circuit K b A R)
    (z : b → X → 𝓞 K) (tz : ∀ i, A.Typed a.mid (z i))
    (m : b → b → b → 𝓞 K) (i : b) : Tap K A :=
  ⟨Jets.output a, fun w => z i w - ∑ k : b × b, m i k.1 k.2 * x.out k.1 w * y.out k.2 w, by
    intro u v huv
    dsimp only
    rw [(tz i).mono a.mid_le huv]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [(x.typed _).mono a.left_le huv, (y.typed _).mono a.right_le huv],0⟩

def background : ∀ {s I} {q : Direction η s I}, Circuit K b A q → ℝ → Test K A
  | _,_,_,.leaf u tu,_ => record u tu
  | _,_,_,.fork x y z tz m,t =>
      (x.background t + y.background t) + record z tz +
      ∑ i, Test.tap (residual x y z tz m i) t

theorem read_le {f : X → 𝓞 K} {c : Cut} (h : A.Typed c.I f) (hu : u ≤ t)
    (ht : Test.tap ⟨c,f,h,0⟩ t ≤ S) : Tapped S c κ u f := by
  obtain ⟨R,rfl⟩ := exists_add_of_le ht
  intro v α ha _ Z W w hw
  rw [map_add,Test.read_add,World.sees_sup] at hw
  have h₀ := hw.1
  rw [Test.tap, Test.scale_run, ← Test.tap, Test.read_tap, Tap.sees_read] at h₀
  exact h₀.2.mono (mul_le_mul_of_nonneg_left hu ha.le)

theorem record_read {f : b → X → 𝓞 K} {tf : ∀ i, A.Typed I (f i)}
    (h : record f tf ≤ S) (i : b) : Tapped S (.full I) κ 0 (f i) := by
  refine read_le (tf i) le_rfl (le_trans ?_ h)
  exact Finset.single_le_sum (f:=fun i => Test.tap ⟨.full I,f i,tf i,0⟩ 0)
    (fun _ _ => zero_le) (Finset.mem_univ i)

theorem output_zero (C : Circuit K b A q) (h : C.background t ≤ S) (i : b) :
    Tapped S (.full I) κ 0 (C.out i) := by
  cases C with
  | leaf u tu => exact record_read (tf:=tu) h i
  | fork x y z tz m =>
    exact record_read (tf:=tz) (le_trans (le_trans le_add_self le_self_add) h) i

end Circuit
end ErdosWoods.Comparison.Orders.Tree
