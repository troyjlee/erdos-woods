import OrdersShadowRate

/-!
# Exact recovery of a fresh finite register

Only values on the old assignment and its literal difference mask are
required to determine the whole register at the masking temperature.
The argument uses a finite reduction separating its range.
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
variable {H R ℓ ε : ℝ} {r : J → ℝ}
variable {b : Module.Basis S ℤ (𝓞 K)}
variable {f : X → J → 𝓞 K}


omit [Nonempty X] in
theorem resolve {w : Signal W X} {g h : X → 𝓞 K} (ht : 0 ≤ H)
    (ha : W.Assigns (fun _ => A) w) (tg : A.Typed c.I g) (th : A.Typed c.J h)
    (hd : W.HasTapMod c H 0 (fun i y => h (w i y) - g (w i y)))
    (hg : W.At (up H) (fun i y => g (w i y))) :
    W.At (up H) (fun i y => h (w i y)) := by
  obtain ⟨n,hn,hj⟩ := ((eventually_gt_atTop (0:ℕ)).and (eventually_injOn_modO
    (Set.finite_range h))).exists
  let : NeZero n := ⟨hn.ne'⟩
  let G := ModO K n
  let x i y := modO n (g (w i y))
  let z i y := modO n (h (w i y))
  have dx := hd.neg.send_exact (fun _ => (modO (K:=K) n).toAddMonoidHom)
  have hm : W.Has (Probe.mask (I:=c.I) c.J 0 (up H)) (x-z) := by
    apply dx.congr
    exact Eventually.of_forall fun i => funext fun u => by simp [map_sub,x,z]
  have hx := (ha.typed (Eventually.of_forall fun _ => tg)).map fun _ => modO n
  have hy := (ha.typed (Eventually.of_forall fun _ => th)).map fun _ => modO n
  have hp : (Probe.tap (up H) : Probe L c.J (fun _ => G)) ≤ Probe.tap (up H) := le_rfl
  have hz : W.At (up H) z :=
    (World.has_tap.mp ((World.has_focus_iff c.le hp hy hm).mp <|
      (World.has_tap.mpr ⟨hx,hg.map fun _ => modO n⟩).mono
        (Probe.mask_le_tap c.le (fun _ _ => by simpa using ht)))).2
  exact hz.of_factors (Eventually.of_forall fun _ _ _ he =>
    hj (Set.mem_range_self _) (Set.mem_range_self _) he)

variable [Fact (¬ CountableInterFilter u.toFilter)]

def total (L : Series u) (A : Env X) (H : ℝ) : Reading L A := Read.tap (up H) (fun _ => id)

theorem reveals (L : Series u) (b : Module.Basis S ℤ (𝓞 K)) (ht : 0 ≤ H)
    (tf : A.Typed c.I f) :
    (total L (Env.atom c.J (Box S r)) H).right (fun _ => A) ≤
      signal (shadowEnv A c S r) L c H (gap b f) ⊔
        (total L A H).left (fun _ => Env.atom c.J (Box S r)) := by
  unfold total Read.right Read.left
  rw [Read.comap_tap (.of_forall fun _ => Env.local_snd),
    Read.comap_tap (.of_forall fun _ => Env.local_fst)]
  refine Read.le_iff.mpr fun W w => ?_
  rw [World.sees_sup,sees_signal (gap_typed b tf),World.sees_tap,World.sees_tap]
  rintro ⟨⟨ha,hm⟩, -, hx⟩
  have ht' : W.At (up H) (fun i y => Box.val b (w i y).2) := by
    refine World.at_pi.mpr fun j => ?_
    have tg : (shadowEnv A c S r).Typed c.I (fun z => f z.1 j) :=
      fun _ _ h => congrFun (tf h.1) j
    have th : (shadowEnv A c S r).Typed c.J (fun z => Box.val b z.2 j) :=
      fun _ _ h => congrFun (congrArg (Box.val b) (h.2 le_rfl)) j
    exact resolve (w:=w) (g:=fun z => f z.1 j) (h:=fun z => Box.val b z.2 j) ht ha tg th (hm j) (hx.map fun _ u => f u j)
  exact ⟨ha,ht'.of_factors (Eventually.of_forall fun _ _ _ h => Box.val_injective b h)⟩

end ErdosWoods.Comparison.Orders.Tree.Shadow
