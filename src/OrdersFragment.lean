import OrdersExchange

/-!
# Exact finite fragments

An independent variable on a smaller sector can realize a fragment of
a finite abelian group signal there. The extra masked difference has
zero net charge. Its capacity is recovered by decoupling the independent
variable, even over an arbitrary list of readings in the original context.
-/

set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Tree
open Filter OAI.NumberTheory.Beal Cone ProbeCalculus
open scoped Classical

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {X Y : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
variable {A : Env X} {B : Env Y} {I : Sector} {a : Angle} {t : ℝ}
variable {F : Type} [Field F] [Finite F] {n : ℕ}

namespace Fragment
variable {G : Type} [Finite G] [AddCommGroup G] {J : Sector} {f : X → G} {H : ℝ}
variable {W : World L}

abbrev extend (A : Env X) (J : Sector) (G : Type) : Env (X × G) :=
  A.prod (Env.atom J G)

def mask (L : Series u) (I J : Sector) (H : ℝ) :
    Probe L I (fun _ => G) :=
  Probe.mask J 0 (up H)

def residual (L : Series u) (A : Env X) (I J : Sector) (H : ℝ) (f : X → G) :
    Reading L (extend A J G) :=
  (mask L I J H).read (fun _ z => f z.1 - z.2)

def take (L : Series u) (A : Env X) (I J : Sector) (H : ℝ) (f : X → G) :
    Reading L A := (mask L I J H).read (fun _ => f)

def high (L : Series u) (A : Env X) (J : Sector) (G : Type) [Finite G] [Nonempty G] (t : ℝ) :
    Reading L (extend A J G) := Read.tap (up t) (fun _ => Prod.snd)

omit [Finite X] [Nonempty X] [Finite G] in
theorem diff_typed (h : J ≤ I) (hf : A.Typed I f) :
    (extend A J G).Typed I (fun z => f z.1 - z.2) :=
  fun _ _ hxy => congrArg₂ (· - ·) (hf hxy.1) (hxy.2 h)

theorem sees_residual (h : J ≤ I) (hf : A.Typed I f)
    {w : W.Val (fun _ => X × G)} :
    W.Sees (residual L A I J H f) w ↔ W.Assigns (fun _ => extend A J G) w ∧
      W.Has (mask L I J H) (fun i y => f (w i y).1 - (w i y).2) :=
  World.sees_read (Eventually.of_forall fun _ => diff_typed h hf)

theorem residual_cost (h : J ≤ I) (hf : A.Typed I f) (hH : 0 ≤ H) :
    (residual L A I J H f).UB ⊥
      (Asymptotic.const u (J.mass*H*Real.log (Nat.card G))) := by
  have h₀ := Probe.read_ub_bot (L:=L) (A:=fun _ => extend A J G)
    (Y:=fun _ => G) (f:=fun _ z => f z.1-z.2)
    (Eventually.of_forall fun _ => diff_typed h hf) (mask L I J H)
  have he : (mask L I J H (G:=G)).defect (Probe.tap 0) =
      Asymptotic.const u (J.mass*H*Real.log (Nat.card G)) := by
    rw [mask, Probe.mask, ← Probe.focus_tap 0 h,Probe.defect_focus _ _ _ h]
    simp [Probe.defect_tap,Asymptotic.mk_const,max_eq_left hH]
  rw [he] at h₀
  exact h₀

theorem reveals (h : J ≤ I) (hf : A.Typed I f) (ht : t ≤ H) :
    residual L A I J H f ⊔ high L A J G t =
    residual L A I J H f ⊔ (take L A I J t f).left (fun _ => Env.atom J G) := by
  apply Read.ext
  intro W w hw
  rw [World.sees_sup,World.sees_sup]
  apply and_congr_right
  intro h₀
  have hd := ((sees_residual h hf).mp h₀).2
  obtain ⟨ha,hb⟩ := World.assigns_prod.mp hw
  have hy := (World.assigns_atom.mp hb).1
  rw [high,World.sees_tap,Read.left,World.sees_comap (Eventually.of_forall fun _ => Env.local_fst),
    take, World.sees_read (Eventually.of_forall fun _ => hf),and_iff_right hw,and_iff_right hw,
    and_iff_right ha]
  have hp : (Probe.tap (up t) : Probe L J (fun _ => G)) ≤ Probe.tap (up H) :=
    Probe.tap_mono (fun _ _ => by simpa using ht)
  have H₀ := World.has_focus_iff (x:=fun i z => f (w i z).1) h hp hy hd
  rw [World.has_tap,and_iff_right hy] at H₀
  exact H₀.symm

#print axioms reveals
end Fragment
end ErdosWoods.Comparison.Orders.Tree
