import OrdersTether

/-!
# Two secants from the field computations to the raw reading

The high-temperature bounds use complementary drives, increasing or
decreasing along a leaf. All readings in the interpolation use nonnegative
temperatures. The coefficient of the affine input cost cancels exactly.
-/

set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Tree
open Filter OAI.NumberTheory.Beal Cone ProbeCalculus
open scoped Classical

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {X : Type} [Finite X] [Nonempty X] {A : Env X}
variable {I : Sector} {H c z d t h b d₀ d₁ d₂ b₀ b₁ b₂ : ℝ}
variable {V : Type} [Fintype V]

namespace Spectrum
variable (P : Spectrum L I H V)


structure Raw (P : Spectrum L I H V) (X : Type) where
  D : V → Type
  [ring : ∀ v, CommRing (D v)]
  p : ∀ v, Digit (D v) (P.F v) (P.n v)
  out : ∀ v, X → D v

attribute [instance] Raw.ring

namespace Raw

variable {P} (r : Raw P X)

def ask (A : Env X) (d b t : ℝ) : Reading L A :=
  Finset.univ.sup fun v =>
    Batch.chords A L (d+t) (b/P.n v)
      (fun x (j : Fin (P.n v)) => (r.p v).front j.val (r.out v x))

def joint (R : Tether P A) (c z t : ℝ) : Reading L (A.prod P.env) :=
  R.includeBoth (P.tune c z z) ⊔ (r.ask A z z t).left (fun _ => P.env)

theorem ask_interp (hd : d₀+d₂=2*d₁) (hb : b₀+b₂=2*b₁) :
    Read.Interp (1/2) (r.ask A d₀ b₀ t) (r.ask A d₂ b₂ t) (r.ask A d₁ b₁ t) := by
  refine Read.interp_finset_sup fun v _ =>
    Batch.chords_interp _ (by linarith) ?_
  rw [← add_div,hb,mul_div_assoc]

variable (R : Tether P A)

theorem middle :
    Read.Interp (1/2) (r.joint R c 0 t) (r.joint R c (2*z) t) (r.joint R c z t) := by
  exact (R.interp (P.tune_interp (by ring) (by ring))).sup
    ((r.ask_interp (by ring) (by ring)).comap (Eventually.of_forall fun _ => Env.local_fst))

structure Claims (c h t : ℝ) (S : Reading L A) (ε : Asymptotic u) : Prop where
  bottom : R.Decodes c t ε
  start : r.joint R c 0 t ≤ S.prod (P.tune c 0 0) ⊔ R.link
  first : R.includeBoth (P.play c (2*c) (2*c) t) ≤ r.joint R c (2*c) t
  last : r.joint R c (2*(2*c)) t ≤ R.includeBoth (P.tune c (2*(2*c)+h) (2*(2*c)))
  dual : R.includeBoth (P.play c 0 (-(2*c)) t) ≤ R.includeBoth (P.tune c h (-(2*c)))

theorem secants {ε : Asymptotic u} {S : Reading L A}
    (hh : 0 ≤ H) (hc : 0 ≤ c) (hp : 0 ≤ h) (cert : r.Claims R c h t S ε) :
    let y := P.debit t - ε
    y+y+(y+y) ≤ S.cost - R.ground.cost + Asymptotic.const u (3*h*P.rate) := by
  have est := add_nonneg hh hc
  have mid := twice_cost (r.middle (R:=R) (z:=2*c) (c:=c) (t:=t))
  have lo : Read.Interp (1/2) (P.play c (2*c) (2*c) t) (P.play c 0 (-(2*c)) t)
      (P.play c c 0 t) := P.play_interp (by ring) (by ring)
  have lo' := (twice_cost (R.interp lo)).trans
    (add_le_add (Read.cost_mono cert.first) le_rfl)
  have a := (Read.cost_mono cert.last).trans
    (R.drive_cost est (by positivity) (by linarith))
  have b := (Read.cost_mono cert.dual).trans
    (R.drive_cost est hp (by linarith))
  have x := (Read.cost_mono cert.start).trans (R.heard_cost S)
  exact (four_prices mid lo' (R.bottom hh hc cert.bottom) a b).trans
    (add_le_add (by rw [sub_le_iff_le_add]; simpa [add_comm] using x) le_rfl)

#print axioms secants
end Raw
end Spectrum
end ErdosWoods.Comparison.Orders.Tree
