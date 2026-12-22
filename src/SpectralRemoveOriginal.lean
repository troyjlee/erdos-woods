import SpectralDecouple
import SpectralJetVisible

/-!
# Remove the original summands from literal and jet readings
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Tree.Polar
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.Beal.ProbeCalculus Filter Finset
open scoped Classical
open Sweep (see)
variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
  {X Y : Type} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
  {A : Env X} {B : Env Y}
  {F G U : Reading L (A.prod B)} {V W : Reading L B}

def joined {D : Type} [Add D] (x : X → D) (y : Y → D) :=
  fun z : X × Y => x z.1 + y z.2

theorem Earned.literal {D : Type} [CommRing D] {x : X → D} {y : Y → D} {t : ℝ}
    (h : Middle F G (see L (A.prod B) t (joined x y))) :
    Earned F G (see L B t y) := by
  let U := see L (A.prod B) t (joined x y)
  refine ⟨U,h,see L A t x,?_⟩
  rw [Read.left,Read.right,see,see,Read.comap_tap (.of_forall fun _ => Env.local_fst),
    Read.comap_tap (.of_forall fun _ => Env.local_snd)]
  refine Read.le_iff.mpr fun W z hz => World.sees_tap.mpr ⟨hz.assigns,?_⟩
  obtain ⟨ha,hb⟩ := World.sees_sup.mp hz
  exact ((World.sees_tap.mp ha).2.sub (World.sees_tap.mp hb).2).congr
    (.of_forall fun i => funext fun ω => add_sub_cancel_left _ _)

open OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Transcendence.Arith NumberField
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
  {L' : ScaledModel v κ} {b : Budget v.resPrime} {P : Prism v.resPrime K}
  {I : Sector} {s : Jets.Slot v.resPrime K} {j : ℕ} {g : Band} {t : ℝ}
  {T : Frame L'.series P b}
  {F' G' : Reading L'.series (A.prod B)}

theorem Earned.jet {x : X → 𝓞 K} {y : Y → 𝓞 K}
    (hx : A.Typed I x) (hy : B.Typed I y)
    (h : Middle F' G' (watch T I s j g (A.prod B) t (joined x y))) :
    Earned F' G' (watch T I s j g B t y) := by
  let R := watch T I s j g (A.prod B) t
  refine ⟨_,h,watch T I s j g A t x,?_⟩
  have hl : (watch T I s j g A t x).left (fun _ => B) = R (x ∘ Prod.fst) :=
    Read.comap_read (.of_forall fun _ => Env.local_fst)
      (.of_forall fun i => hx.post (T.global i)) _
  have hr : (watch T I s j g B t y).right (fun _ => A) = R (y ∘ Prod.snd) :=
    Read.comap_read (.of_forall fun _ => Env.local_snd)
      (.of_forall fun i => hy.post (T.global i)) _
  rw [hl,hr]
  have hx' := hx.comp (Env.local_fst (B:=B))
  have hy' := hy.comp (Env.local_snd (A:=A))
  have hp : (A.prod B).Typed I (joined x y) :=
    fun _ _ h => congrArg₂ (· + ·) (hx' h) (hy' h)
  apply (mem_jet T s j hy').mp
  have he : y ∘ Prod.snd = joined x y - x ∘ Prod.fst := by
    ext a
    simp [joined]
  rw [he]
  exact Submodule.sub_mem _
    ((mem_jet T s j hp).mpr le_sup_left) ((mem_jet T s j hx').mpr le_sup_right)

#print axioms Earned.jet

end ErdosWoods.Comparison.Orders.Tree.Polar
