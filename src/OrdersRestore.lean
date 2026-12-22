import OrdersTransit

/-!
# Restoring an older conjugate window

After a digit has been read, the cost in top depends only on the new
multiplier and on the lower endpoint of the older frequency band.
-/

set_option autoImplicit false
set_option maxHeartbeats 850000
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

variable [L.WindowLaws]
namespace Raw
variable {e : ℝ}

private theorem displaced {a : 𝓞 K} (h : a ≠ 0)
    (hv : κ * (-Real.log (v.abv a)) ≤ D.lo*e) (he : 0 ≤ e) :
    L.view (.full I) .id 0 (D.up 0 (t-e)) ≤
      (L.view (.full I) .id 0 (D.up 0 t)).pull (up 0) (fun j =>
        Profile.Shape.id.scale (L.glob j a)) := by
  have hv' := L.val_glob h
  rw [view_pull_scale (D.window_up 0 t).toRadial hv']
  apply view_mono (D.window_up 0 _).toRadial
    ((D.window_up 0 _).toRadial.tilt hv'.nonneg)
  intro r hr
  by_cases hm : r ∈ D
  · rw [D.up_of_mem _ _ hm,D.up_of_mem _ _ hm]
    exact max_le_max le_rfl <| sub_le_sub (le_max_right _ _) <|
      (div_le_iff₀' hr).mpr (hv.trans (mul_le_mul_of_nonneg_right hm.1 he))
  rw [D.up_of_notMem _ _ hm]
  exact le_max_left _ _

private theorem restore {z d z' : Signal W (𝓞 K)} {a : 𝓞 K}
    (h : a ≠ 0) (hv : κ * (-Real.log (v.abv a)) ≤ D.lo*e) (he : 0 ≤ e)
    (hz : W.At 0 z) (tz : W.Typed I z)
    (hd : W.At 0 d) (td : W.Typed I d) (hd' : W.At (up t) d)
    (hx : L.RealizesProfile W (.full I) (D.up 0 t) z')
    (hrel : ∀ i p, z' i p - d i p = a * z i p) :
    L.RealizesProfile W (.full I) (D.up 0 (t-e)) z := by
  have ht : L.RealizesProfile W (.full I) (D.up 0 t) d :=
    RealizesProfile.up_of_exact (World.hasTapMod_of_at (c:=.full I) td hd hd' (by simp)) D
  refine ⟨tz,hz,World.Has.mono ?_ (displaced (I:=I) (L:=L) (t:=t) h hv he)⟩
  rw [World.has_pull,up_zero]
  refine ⟨World.has_tap.mpr ⟨tz.map fun j => L.glob j,hz.map fun j => L.glob j⟩,?_⟩
  refine (hx.sub ht).has.congr (.of_forall fun j => funext fun p => ?_)
  change L.glob j (z' j p - d j p) = L.glob j a * L.glob j (z j p)
  rw [hrel,map_mul]

omit [Finite X] [Nonempty X] in
private theorem restoreSignal {f g : X → 𝓞 K} {a : 𝓞 K}
    (h : a ≠ 0) (hv : κ * (-Real.log (v.abv a)) ≤ D.lo*e) (he : 0 ≤ e)
    (hf : A.Typed I f) (hg : A.Typed I g) (hw : W.Assigns (fun _ => A) w)
    (hd : W.At (up t) (fun i p => g (w i p) - a * f (w i p)))
    (hx : L.RealizesProfile W (.full I) (D.up 0 t) (fun i p => g (w i p))) :
    L.RealizesProfile W (.full I) (D.up 0 (t-e)) (fun i p => f (w i p)) := by
  have td : A.Typed I (fun y => g y - a*f y) := by
    intro y z e
    dsimp only
    rw [hf e,hg e]
  exact restore (I:=I) (L:=L) (W:=W) (z:=fun i p => f (w i p)) (t:=t) (D:=D)
    (d:=fun i p => g (w i p) - a * f (w i p)) (z':=fun i p => g (w i p))
    h hv he (hw.zero.map (fun _ => f)) (hw.typed (f:=fun _ => f) (.of_forall fun _ => hf))
    (hw.zero.map (fun _ y => g y - a*f y)) (hw.typed (f:=fun _ y => g y - a*f y) (.of_forall fun _ => td)) hd hx
    (fun _ _ => sub_sub_cancel _ _)

omit [Fintype b] in
theorem displaced_marker [Profiles] (he : 0 ≤ e)
    (hr : r j ≠ 0)
    (hm : κ * (-Real.log (v.abv (τ⁻¹ • r j : 𝓞 K))) ≤ D.lo*e)
    (hw : W.Sees (S.read L) w)
    (hy : Jet.leaf τ (y.typed j i) D t ≤ S)
    (hd : W.At (up t) (fun a p => y.val j i (w a p) - r j * x.val j i (w a p))) :
    W.Sees ((Jet.leaf τ (x.typed j i) D (t-e)).read L) w := by
  rw [Jet.leaf, Test.read_win, Win.slope_one (w:=Win.marker _ _ _) rfl,Win.sees_read,
    Band.lid_zero]
  have ne : (τ⁻¹ • r j : 𝓞 K) ≠ 0 := by
    intro e
    exact hr ((MulAction.injective τ⁻¹) (e.trans (smul_zero τ⁻¹).symm))
  refine ⟨hw.assigns,restoreSignal (I:=q.sector j) (L:=L) (W:=W)
    (f:=fun a => τ⁻¹ • x.val j i a) (g:=fun a => τ⁻¹ • y.val j i a) (t:=t)
    ne hm he ((x.typed j i).post (τ⁻¹ • ·)) ((y.typed j i).post (τ⁻¹ • ·))
      hw.assigns ?_ (Digits.from_marker (y.typed j i) hw hy)⟩
  convert hd.map (fun _ a => τ⁻¹ • a) using 1
  funext a p
  rw [smul_sub,smul_mul']

#print axioms displaced_marker
end Raw
end ErdosWoods.Comparison.Orders.Tree
