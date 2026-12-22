import OrdersReactivation

/-!
# Reading an arbitrary older output tap

Exact taps admit cancellation of any nonzero multiplier. A tap
modulo a positive integer only requires that the multiplier and
the target modulus generate the unit ideal. No depth is lost.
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
variable {r : s.Leaf → 𝓞 K} {x y : Raw K b A q} {labels : s.Leaf → Finset Gal(K/ℚ)}
  {j : s.Leaf} {i : b}

namespace Output
variable {c : Cut} {m : ℕ} {a : 𝓞 K} {z : Signal W (𝓞 K)}

def Permits (a : 𝓞 K) (m : ℕ) : Prop :=
  a ≠ 0 ∧ (m = 0 ∨ IsCoprime a (m:𝓞 K))

theorem cancel (h : Permits a m)
    (hx : W.HasTapMod c t m (fun i p => a * z i p)) : W.HasTapMod c t m z := by
  obtain ⟨ha, rfl|⟨u,v',e⟩⟩ := h
  · exact hx.of_mul ha
  refine ⟨hx.typed.of_factors (.of_forall fun _ _ _ => mul_left_cancel₀ ha),
    hx.floor.of_factors (.of_forall fun _ _ _ => mul_left_cancel₀ ha),?_⟩
  intro G hG hA φ hφ
  refine ((hx.mul_left u).send φ hφ).congr (.of_forall fun i => funext fun p => ?_)
  have h' : u * (a * z i p) + m • (v' * z i p) = z i p := by
    rw [nsmul_eq_mul]
    convert congrArg (fun x => x * z i p) e using 1 <;> dsimp <;> ring
  simpa only [map_add,hφ,add_zero] using congrArg (φ i) h'

theorem transmit (h : Permits a m)
    {f g : X → 𝓞 K} (hf : A.Typed c.I f) (hg : A.Typed c.I g)
    (hw : W.Sees (T.read L) w)
    (ht : Test.tap ⟨c,g,hg,m⟩ t ≤ T)
    (hd : W.At (up u) (fun i p => g (w i p) - a * f (w i p))) (hu : t ≤ u) :
    W.Sees ((Test.tap ⟨c,f,hf,m⟩ t).read L) w := by
  obtain ⟨_,rfl⟩ := exists_add_of_le ht
  rw [Test.read_add,World.sees_sup,Test.read_tap,Tap.sees_read] at hw
  rw [Test.read_tap,Tap.sees_read]
  obtain ⟨⟨H,hg'⟩,_⟩ := hw
  refine ⟨H,cancel (z:=fun i p => f (w i p)) h ?_⟩
  have ht' : A.Typed c.I (fun y => g y - a*f y) := by
    intro x y h
    dsimp only
    rw [hf h,hg h]
  have h₀ : W.HasTapMod c u m (fun i p => g (w i p) - a*f (w i p)) :=
    World.hasTapMod_of_at (c:=c) (H.typed (.of_forall fun _ => ht'))
      (H.zero.map (fun _ x => g x - a*f x)) hd (by simp)
  refine (hg'.sub (h₀.mono hu)).congr (.of_forall fun i => funext fun p => ?_)
  exact sub_sub_cancel (g (w i p)) (a * f (w i p))

#print axioms transmit
end Output
end ErdosWoods.Comparison.Orders.Tree
