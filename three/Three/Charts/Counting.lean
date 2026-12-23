import Three.Charts.Expansion

/-! # Counting leaves on the 22 coordinates of the two-level box -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
open scoped NNReal
namespace ErdosWoods.Three.Charts
open w357961 w439130 w439130.E w439130.w873140
open w357961.w560388 (w689164 w816080)
open w357961.w560388.w779380 (w756867 w935253)
open Volume (Scale)
open Arithmetic (Bounded Allowed Atom LatticeData)
variable {T : w673368} {s : Scale} {k m w D : ℕ} {ε J : ℝ}
variable {dp : T.V → T.ι → ℝ} {a₀ : T.V → ℝ}


private theorem paired {α β : Type} (u : w689164 α) (l : List β)
    (f : β → w689164 α) (h : ∀ b, w756867 (f b) = 2) :
    w756867 (.v978533 u (l.map f)) = w756867 u + 2*l.length := by
  induction l with
  | nil => simp [w689164.v978533]
  | cons b l ih =>
    change w756867 (f b) + w756867 (.v978533 u (l.map f)) = _
    rw [h,ih,List.length_cons]
    omega

private theorem singles {α β : Type} (a : α) (l : List β) (f : β → α) :
    w756867 (.v350108 (.atom a) (l.map fun b => .atom (f b))) = 1+l.length := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    change 1 + w756867 (.v350108 (.atom a) (l.map fun b => .atom (f b))) = _
    rw [ih,List.length_cons]
    omega

theorem blocks (hc : Fintype.card (G.w036615 T.dep) = 22) (s : Scale) :
    w756867 (G.w816080.M T.dep s.base : w689164 (Atom T)) = 44 := by
  have hl := Finset.length_toList (Finset.univ : Finset (G.w036615 T.dep))
  rw [Finset.card_univ,hc] at hl
  unfold G.w816080.M
  split
  · next e => simp [e] at hl
  · next β l e =>
    rw [e,List.length_cons] at hl
    rw [paired _ _ _ (fun _ => rfl)]
    change 2 + 2*l.length = 44
    omega

theorem boundary (hc : Fintype.card (G.w036615 T.dep) = 22) (s : Scale) :
    w756867 (Scale.v129527 T.dep s : w689164 (Atom T)) = 67 := by
  rw [Scale.v129527]
  change w756867 (G.w816080.M T.dep s.base : w689164 (Atom T)) +
    w756867 (.v350108 _ _) = 67
  rw [blocks hc, singles, Finset.length_toList, Finset.card_univ, hc]

theorem per_atom (hc : Fintype.card (G.w036615 T.dep) = 22) (s : Scale)
    (a : w667447 T.ι (w541061.w300491 T)) :
    w756867 (Scale.S T.dep s a) = 112 := by
  have h : w756867 (Scale.S T.dep s a) =
      w756867 (G.w816080.M T.dep s.base : w689164 (Atom T)) + 1 +
        w756867 (Scale.v129527 T.dep s : w689164 (Atom T)) := by
    cases a <;> rfl
  rw [h,blocks hc,boundary hc]

theorem count (hc : Fintype.card (G.w036615 T.dep) = 22) (s : Scale)
    (b : Bool) (x : Expr T) :
    w756867 (expand T s b x) = 112*w756867 x := by
  induction x with
  | atom a => exact (per_atom hc s _).trans (Nat.mul_one _).symm
  | sup x y ih jh | inf x y ih jh =>
    change w756867 (expand T s b x) + w756867 (expand T s b y) =
      112*(w756867 x+w756867 y)
    rw [ih,jh,Nat.mul_add]

#print axioms count
end ErdosWoods.Three.Charts
