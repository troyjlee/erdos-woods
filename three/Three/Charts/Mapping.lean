import Three.Charts.Relative

/-! # Realization commutes with expanding a chart and reducing its coordinates -/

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


private theorem map_all {α β : Type} (f : α → β) (x : w689164 α) (l : List (w689164 α)) :
    (w689164.v978533 x l).map f = .v978533 (x.map f) (l.map (w689164.map f)) ∧
    (w689164.v350108 x l).map f = .v350108 (x.map f) (l.map (w689164.map f)) := by
  induction l with
  | nil => exact ⟨rfl,rfl⟩
  | cons b l ih =>
    exact ⟨congrArg (w689164.inf (b.map f)) ih.1,congrArg (w689164.sup (b.map f)) ih.2⟩

private theorem map_composite {α β γ : Type} (u : α → w689164 β) (f : β → γ) (x : w689164 α) :
    (x.v011456 u).map f = x.v011456 fun a => (u a).map f :=
  w689164.w426254 _ _ _

private theorem map_meet {α β : Type} (f : α → β) (x y : w689164 α) :
    (x ⊓ y).map f = x.map f ⊓ y.map f := rfl

private theorem map_join {α β : Type} (f : α → β) (x y : w689164 α) :
    (x ⊔ y).map f = x.map f ⊔ y.map f := rfl

private theorem map_atom {α β : Type} (f : α → β) (x : α) :
    (w689164.atom x).map f = .atom (f x) := rfl

section
variable {ι V V' : Type} [Fintype ι] [DecidableEq ι] [Zero V] [Zero V']
  (dep : ι → ℕ) (s : Scale) (f : V → V') (hf : f 0 = 0)
include hf

private theorem map_box :
    (G.w816080.M dep s.base (V:=V)).map (G.v995607.map f) = G.w816080.M dep s.base := by
  have pair (β : G.w036615 dep) :
      (G.w816080.w142726 dep s.base β (V:=V)).map (G.v995607.map f) =
        G.w816080.w142726 dep s.base β := by
    change w689164.atom (G.v995607.map f (G.w816080.w907786 dep β s.base.A)) ⊓
      w689164.atom (G.v995607.map f ⟨0,0,Pi.single β 1,0⟩) = _
    simp only [G.w816080.w142726,G.w816080.w907786,G.v995607.map,hf]
  unfold G.w816080.M
  generalize (Finset.univ : Finset (G.w036615 dep)).toList = l
  cases l with
  | nil =>
    change w689164.atom (G.v995607.map f ⟨0,0,0,s.base.A⟩) = _
    simp only [G.v995607.map,hf]
  | cons b l =>
    rw [(map_all ..).1,pair,List.map_map]
    exact congrArg _ (List.map_congr_left fun i _ => pair i)

private theorem map_boundary :
    (Scale.v129527 dep s (V:=V)).map (G.v995607.map f) = Scale.v129527 dep s := by
  unfold Scale.v129527
  rw [map_meet,map_box dep s f hf,(map_all ..).2,List.map_map]
  simp only [Function.comp_def,map_atom,G.w816080.v036057,G.w816080.w907786,G.v995607.map,hf]

private theorem map_chart {U : Type} (g : U → V) (a : w667447 ι U) :
    (Scale.S dep s (G.w984794 g a)).map (G.v995607.map f) =
      Scale.S dep s (G.w984794 (f ∘ g) a) := by
  cases a <;>
    simp only [Scale.S,G.w984794,map_join,map_meet,map_box dep s f hf,map_boundary dep s f hf,
      map_atom,G.w816080.v036057,G.w816080.w305471,G.v995607.map,hf,Function.comp_apply]

end

open Arithmetic (sites)
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : w080701.w630197 p}
  {ζ : w075803.w745122 W T.n} {σ : ℝ}
  {X : G.w536022 T.dep → w080701.w131897 → ZMod (p ^ T.n)}
  {y' : T.V → T.ι → ℤ}

theorem realized (hy : ∀ l, ((y' T.o l : ℤ) : ZMod (p ^ T.n)) = 0)
    (b : Bool) (x : Expr T) :
    Volume.realize s (@ζ) X σ y' x =
      ((expand T s b x).map (G.v995607.map fun v : w541061.w300491 T => sites T p y' v.1)).eval
        (G.w616971 (@ζ) X σ) := by
  unfold Volume.realize expand
  rw [map_composite]
  apply congrArg (w689164.eval _)
  apply congrArg (fun g => w689164.v011456 g x)
  exact funext fun a => (map_chart T.dep s (fun v : w541061.w300491 T => sites T p y' v.1)
    (funext hy) (fun v => ((v,b) : w541061.w300491 T)) a).symm

#print axioms realized
end ErdosWoods.Three.Charts
