import OrdersPlaybackCost

/-!
# Joint interpolation on a field tree

The two coordinates of a drive are the height at the zeroth
coefficient and the decrement per index at the root.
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

variable {W : World L} {H c d b α β γ : ℝ}
namespace Batch
variable {P : Batch L I n F}

variable {d₀ d₁ d₂ b₀ b₁ b₂ : ℝ}

namespace Walk

theorem interp (T : Walk H P) (hd : d₀+d₂=2*d₁) (hb : b₀+b₂=2*b₁) :
    Read.Interp (1/2) (T.tune c d₀ b₀) (T.tune c d₂ b₂) (T.tune c d₁ b₁) := by
  induction T generalizing b₀ b₁ b₂ with
  | leaf =>
    rw [tune,tune,tune]
    exact Read.interp_finset_sup fun i _ => Read.interp_tap _
      (Width.up_mid (by linear_combination hd - (i.val:ℝ)*hb))
  | @fork a n P Q l r il ir =>
    have e : 2*b₀+2*b₂=2*(2*b₁) := by linarith
    have ls := (il e).comap (B:=fun _ => P.env.prod Q.env)
      (Eventually.of_forall fun _ => Env.local_fst)
    have rs := (ir e).comap (B:=fun _ => P.env.prod Q.env)
      (Eventually.of_forall fun _ => Env.local_snd)
    have st := (ls.sup rs).comap (B:=fun _ => (pair P Q H).env)
      (Eventually.of_forall fun _ => Env.local_fst)
    rw [tune,tune,tune]
    exact st.sup (Read.interp_refl _ _)

end Walk

def chords (A : Env X) (L : Series u) (d b : ℝ) (f : X → Fin n → Y) :
    Reading L A :=
  Finset.univ.sup fun j => Read.tap (up (d-b*j.val)) fun _ x => f x j

omit [Finite Y] [Nonempty Y] in
theorem chords_iff {w : Signal W X} (hw : W.Assigns (fun _ => A) w) (f : X → Fin n → Y) :
    W.Sees (chords A L d b f) w ↔
      ∀ j, W.At (up (d-b*j.val)) (fun i z => f (w i z) j) := by
  simp only [chords,World.sees_finset_sup,Finset.mem_univ,forall_true_left,
    World.sees_tap,hw,true_and]

omit [Finite Y] [Nonempty Y] in
theorem chords_interp (f : X → Fin n → Y) (hd : d₀+d₂=2*d₁) (hb : b₀+b₂=2*b₁) :
    Read.Interp (1/2) (chords A L d₀ b₀ f) (chords A L d₂ b₂ f) (chords A L d₁ b₁ f) :=
  Read.interp_finset_sup fun i _ => Read.interp_tap _
    (Width.up_mid (by linear_combination hd - (i.val:ℝ)*hb))

def play (T : Walk H P) (c d b t : ℝ) : Reading L P.env :=
  T.tune c d b ⊔ chords P.env L (d+t) b P.signal

theorem play_interp (T : Walk H P) (hd : d₀+d₂=2*d₁) (hb : b₀+b₂=2*b₁) :
    Read.Interp (1/2) (play T c d₀ b₀ t) (play T c d₂ b₂ t) (play T c d₁ b₁ t) :=
  (T.interp hd hb).sup (chords_interp _ (by linarith) hb)

theorem play_center (T : Walk H P) (hh : 0 ≤ H) (hc : 0 ≤ c) :
    play T c c 0 t = (P.floor ⊔ P.ask t).raise c := by
  rw [play,T.raised hh hc]
  apply Read.ext
  intro W w hw
  rw [World.sees_sup, World.sees_raise hc, chords_iff hw,
    World.sees_raise hc, World.sees_sup, ask, World.sees_tap, World.shift_at]
  refine and_congr_right fun hf => ?_
  simp only [zero_mul,sub_zero,sub_neg_eq_add,← up_add,hf.assigns,true_and,add_comm t c]
  exact World.at_pi.symm

theorem play_cost (T : Walk H P) (hh : 0 ≤ H) (hc : 0 ≤ c) :
    (play T c c 0 t).cost =
      (T.tune c 0 0).cost + Asymptotic.const u (c*Walk.rate I F n) + P.charge t := by
  have h := Read.cost_raise_sub (P.floor ⊔ P.ask t) P.floor hc
  rw [← play_center T hh hc, ← T.raised hh hc,
    T.cost (add_nonneg hh hc) hc (by simpa using hc),zero_mul,sub_zero] at h
  rw [charge,← h,add_sub_cancel]

#print axioms play_cost
end Batch
end ErdosWoods.Comparison.Orders.Tree
