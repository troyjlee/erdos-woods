import OrdersLocalLabels

/-!
# Recovering literal residue-field labels through the requested depth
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
namespace Digits
variable {v : FinPlace K} {L : ScaledModel v κ}
  {W : World L.series} {w : Signal W X} [L.WindowLaws]

open Residue
variable {δ : 𝓞 K} {R : Set ℝ}

omit [Nonempty X] in
/-- A floor congruence suffices when all frequencies are low. -/
theorem recover {f : X → 𝓞 K} (h : Uniform v δ)
    (hs : IsBand R) (hc : Covers (Fintype.card (Res v)) R)
    (hl : ∀ r ∈ R, r * t ≤ κ * (-Real.log (v.abv δ)))
    (hx : L.RealizesProfile W (.full I) (Profile.rise 0 t R) (fun i a => f (w i a))) :
    W.At (up t) (fun i a => Res.red v (f (w i a))) := by
  let g (j : L.ι) (a : 𝓞 K) := L.glob j (rep v (Res.red v a))
  have hd : ∀ᶠ j in L.U, ∀ x, L.glob j δ ∣ g j (f x) - L.glob j (f x) :=
    eventually_all.mpr fun x => divisible L h (f x)
  apply representatives (I:=I) hs hc
  rw [←ScaledModel.view_full]
  have hs' := L.val_glob (uniform_ne h)
  refine has_view_congr (hs.window_rise 0 t).toRadial hs' ?_ hx.has
    (hx.typed.map g) ?_ (hd.mono fun i hi a => hi _)
  · intro r hr
    rw [sub_zero]
    by_cases hR : r ∈ R
    · rw [rise_of_mem _ _ hR,mul_max_of_nonneg _ _ hr.le,mul_zero]
      exact max_le hs'.nonneg (hl r hR)
    rw [rise_of_notMem _ _ hR,mul_zero]
    exact hs'.nonneg
  · rw [up_zero]
    exact hx.floor.map g

open scoped Classical
theorem union (h : IsBand R) {R' : Set ℝ} (h' : IsBand R') {x : Signal W (𝓞 K)}
    (hx : L.RealizesProfile W (.full I) (Profile.rise 0 t R) x)
    (hy : L.RealizesProfile W (.full I) (Profile.rise 0 t R') x) :
    L.RealizesProfile W (.full I) (Profile.rise 0 t (R ∪ R')) x := by
  have he : Profile.rise 0 t (R ∪ R') =
      fun r => max (Profile.rise 0 t R r) (Profile.rise 0 t R' r) := by
    funext r
    simp only [Profile.rise,Set.mem_union]
    split_ifs <;> simp_all
  refine ⟨hx.typed,hx.floor,?_⟩
  rw [he,←view_sup (h.window_rise 0 t).toRadial (h'.window_rise 0 t).toRadial]
  exact World.has_sup.mpr ⟨hx.has,hy.has⟩

#print axioms recover
#print axioms union
end Digits
end ErdosWoods.Comparison.Orders.Tree
