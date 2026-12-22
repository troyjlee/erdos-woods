import OrdersTransit
import OrdersTakeBack

/-!
# Propagating the active digits through a packet

The packet matrices multiply the raw digits over the ring of integers.
No invertibility or norm hypothesis on those matrices is used here.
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

namespace Raw

variable {C Y : Circuit K b A q} {H M : ℝ} {m₀ : b → b → b → 𝓞 K}
  {E : s.Leaf → b → b → 𝓞 K}

omit [Finite X] [Nonempty X] in
theorem Uses.transfer (hx : x.Uses E C) (hy : y.Uses E Y)
    (h : ∀ j k, W.At (up t)
      (fun i p => y.val j k (w i p) - r j * x.val j k (w i p))) (j : s.Leaf) (i : b) :
    W.At (up t) (fun a p => Y.terminal j i (w a p) - r j * C.terminal j i (w a p)) := by
  convert (World.at_sum (d:=Finset.univ) fun k _ =>
    (h j k).map fun _ z => E j i k * z) using 1
  funext a p
  simp only [hy j i,hx j i,inputs,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,
    ←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem recover [L.WindowLaws] [Profiles] {δ : 𝓞 K}
    (h : Fresh v κ t labels y T) (hd : Residue.Uniform v δ) (ht : 0 ≤ t)
    (hw : W.Sees (T.read L) w) (hs : Separates v labels r x y)
    (hx : x.Uses E C) (hy : y.Uses E Y)
    (hc : C.SameTable m₀) (he : Y.SameTable m₀)
    (ho : C.background H ≤ T) (hn : Y.background M ≤ T)
    (hT : t ≤ H) (hM : t ≤ M) (hu : 0 ≤ u) (ht' : 3^s.height * u ≤ t)
    (k : b) :
    W.At (up u) (fun i ω => Y.out k (w i ω) - (∏ j, r j) * C.out k (w i ω)) :=
  by
  have grab (T' : Test K A) (hT : T' ≤ T) : W.Sees (T'.read L) w := by
    obtain ⟨_,rfl⟩ := exists_add_of_le hT
    rw [Test.read_add,World.sees_sup] at hw
    exact hw.1
  exact Circuit.recover hc he (grab _ ho) (grab _ hn) hT hM hu ht' r
    (hx.transfer hy (h.advance hd ht hw hs)) k

#print axioms recover
end Raw
end ErdosWoods.Comparison.Orders.Tree
