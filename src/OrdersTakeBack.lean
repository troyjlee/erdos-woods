import OrdersRestoration

/-!
# Restoring the integral output and every linear image at once
-/

set_option autoImplicit false
set_option maxHeartbeats 1250000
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

variable {f : 𝓞 K →+* G}
variable {a : Angle} {l r : Shape} {q₁ : Direction η l a.left} {q₂ : Direction η r a.right}
variable {Y : Type} [Finite Y] [Nonempty Y] {B : Env Y}
variable {y : Signal W Y} {m₀ : b → b → b → 𝓞 K}
variable {E : Circuit K b B q}

/-- The entire literal output difference is supplied on the original
integral coordinates. Choose a sufficiently large finite quotient only
for the internal calculation. -/
theorem recover (hc : C.SameTable m₀) (he : E.SameTable m₀)
    (ho : W.Sees ((C.background H).read L) w) (hn : W.Sees ((E.background M).read L) y)
    (hT : t ≤ H) (hM : t ≤ M) (hu : 0 ≤ u) (ht : 3^s.height * u ≤ t)
    (r : s.Leaf → 𝓞 K) (h : ∀ j k, W.At (up t)
      (fun i ω => E.terminal j k (y i ω) - r j * C.terminal j k (w i ω))) (k : b) :
    W.At (up u) (fun i ω => E.out k (y i ω) - (∏ j, r j) * C.out k (w i ω)) := by
  let diff (z : X × Y) := E.out k z.2 - (∏ j, r j) * C.out k z.1
  obtain ⟨n,hp,hi⟩ := ((eventually_gt_atTop 0).and
    (SectorTap.eventually_injOn_modO (Set.finite_range diff))).exists
  let : NeZero n := ⟨hp.ne'⟩
  let f : 𝓞 K →+* ModO K n := modO n
  have hread (j : s.Leaf) (i : b) : Warm W (q.sector j) t
      (E.front f y j i - dye W (f (r j)) * C.front f w j i) := by
    have h₁ := hn.assigns
    have h₂ := ho.assigns
    refine ⟨(h₁.typed (.of_forall fun _ => (E.terminal_typed j i).post f)).sub
      (h₂.typed (.of_forall fun _ =>
        (C.terminal_typed j i).post (fun z => f (r j) * f z))),
      (h₁.zero.map (fun _ => f ∘ E.terminal j i)).sub
        (h₂.zero.map (fun _ x => f (r j) * f (C.terminal j i x))),?_⟩
    convert (h j i).map (fun _ => f) using 1
    funext _ _
    simp [front,dye,Pi.sub_apply]
  have hm := (transfer f C E hc he ho hn hT hM hu ht r hread k).high
  refine hm.of_factors (Eventually.of_forall fun i a b hab => ?_)
  refine hi (Set.mem_range_self (f:=diff) (w i a,y i a))
    (Set.mem_range_self (f:=diff) (w i b,y i b)) ?_
  simpa only [ink,Pi.mul_apply,Pi.sub_apply,dye,diff,map_sub,map_mul,f] using hab

#print axioms recover
end Circuit
end ErdosWoods.Comparison.Orders.Tree
