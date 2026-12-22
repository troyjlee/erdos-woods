import OrdersCircuitUpper
import OAI.NumberTheory.Beal.SectorTap.Casting

/-!
# Integral gate shadows

The intended shadow is a fresh box on the middle sector. A second,
smaller box used only in the proof bounds the price of the integral
mask on the difference. The link to that smaller shadow is an ordinary
vertical tap, so the range estimate applies despite the nonlinear lift.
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


def amount (c : Cut) (H : ℝ) (D : Type) := c.J.mass*H*log (Nat.card D)

def charge (J S : Type) (c : Cut) (H R ℓ : ℝ) :=
  c.J.mass*H*(Nat.card (J × S)*(4*exp (-ℓ))) +
    2*fee (Nat.card (J × S)) H (c.I.hi - c.I.lo) R ℓ

def signal (A : Env X) (L : Series u) (c : Cut) (H : ℝ)
    (f : X → J → 𝓞 K) : Reading L A :=
  Finset.univ.sup fun j => Read.tapMod c H 0 (fun x => f x j)

theorem sees_signal [Fact (¬ CountableInterFilter u.toFilter)]
    {w : Signal W X} (tf : A.Typed c.I f) :
    W.Sees (signal A L c H f) w ↔ W.Assigns (fun _ => A) w ∧
      ∀ j, W.HasTapMod c H 0 (fun i y => f (w i y) j) := by
  rw [signal,World.sees_finset_sup]
  refine and_congr_right fun ha => forall_congr' fun j => ?_
  simp only [Finset.mem_univ,forall_true_left]
  exact (World.sees_tapMod (tf.post (fun y => y j))).trans (and_iff_right ha)

abbrev shadowEnv (A : Env X) (c : Cut) (S : Type) [Finite S] (r : J → ℝ) :=
  A.prod (Env.atom c.J (Box S r))

def gap (b : Module.Basis S ℤ (𝓞 K)) (f : X → J → 𝓞 K)
    (z : X × Box S r) := Box.val b z.2 - f z.1

omit [NumberField K] [Finite X] [Nonempty X] [Fintype J] in
theorem gap_typed (b : Module.Basis S ℤ (𝓞 K)) (tf : A.Typed c.I f) :
    (shadowEnv A c S r).Typed c.I (gap b f) :=
  fun _ _ h => congrArg₂ (· - ·) (congrArg (Box.val b) (h.2 c.le)) (tf h.1)

omit [NumberField K] [Fintype J] in
theorem price (hf : A.Typed c.J f) (ht : 0 ≤ H) :
    (Read.tap (up H) (fun _ => f) : Reading L A).UB ⊥
      (Asymptotic.const u (c.J.mass*H*log (Set.range f).ncard)) := by
  have h := Read.tap_ub (L:=L) (up H) 0 (f:=fun _ => f)
    (A:=fun _ => A) (Eventually.of_forall fun _ => hf)
  have z : (Read.tap 0 (fun _ => f) : Reading L A) ≤ ⊥ := by
    apply Read.le_iff.mpr
    intro W w hw
    exact World.sees_tap.mpr ⟨hw.assigns, hw.assigns.zero.map _⟩
  simpa [ht,Asymptotic.mk_const] using h.mono le_rfl z

omit [NumberField K] [Finite X] [Nonempty X] in
theorem narrow_bound {Y : Type} [Finite Y] [Nonempty Y] {E : Env Y}
    {p : Y → X × Box S (fun j => r j+ℓ)}
    {g : Y → J → 𝓞 K} (b : Module.Basis S ℤ (𝓞 K))
    (hr : ∀ j, 0 ≤ r j) (hℓ : 0 ≤ ℓ) (ht : 0 ≤ H)
    (hb : ∀ y j i, |(b.equivFun (g y j) i:ℝ)| ≤ exp (r j))
    (ha : E.Typed c.J (fun y => g y - Box.val b (p y).2)) :
    (Read.tap (up H) (fun _ y => g y - Box.val b (p y).2) : Reading L E).UB ⊥
      (Asymptotic.const u (amount c H (Box S (fun j => r j+ℓ)) +
        c.J.mass*H*(Nat.card (J × S)*(4*exp (-ℓ))))) := by
  apply (price ha ht).weaken
  apply Asymptotic.const_le.mpr
  unfold amount
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg c.J.mass_pos.le ht)
  apply le_trans _ (log_range_sub b g hr hb hℓ)
  apply Real.log_le_log
  · exact_mod_cast Set.ncard_pos (Set.finite_range _) |>.mpr (Set.range_nonempty _)
  · apply Nat.cast_le.mpr
    exact Set.ncard_le_ncard (fun _ ⟨y,hy⟩ => ⟨(y,(p y).2),hy⟩) (Set.finite_range _)

end ErdosWoods.Comparison.Orders.Tree.Shadow
