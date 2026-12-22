import OrdersScalarPrefix

/-! # Reading a residue digit conditional on a scalar packet -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Jet
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.Beal.ProbeCalculus OAI.NumberTheory.Beal.ProbeCalculus.BProbe
open NumberField

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K]
variable {b : Budget p} {P : Prism p K}
variable (T : Frame L P b) (I : Sector)
variable {j : ℕ} {s : Jets.Slot p K} {g : Strip b}
open Transport ErdosWoods.Comparison.Orders.Symmetric
open scoped Matrix Classical
open Finset Filter OAI.NumberTheory.Transcendence.Arith

namespace Scalar
variable {q N : ℕ} [NeZero q] [NeZero N] {t : ℝ}

open WindowPrice
variable {X : Type} [Finite X] [Nonempty X] {A : Env X} {x : X → 𝓞 K}
    {v : FinPlace K} {κ : ℝ} {Z : ScaledModel v κ} {S : Test K A}
    {R : BProbe L I (fun _ => ModO K N)}


def reading (A : Env X) (x : X → 𝓞 K) (R : BProbe L I (fun _ => ModO K N)) : Read L (fun _ => A) :=
  R.raw.read (fun _ z => modO N (x z))

theorem sees {W : World L} {z : W.Val (fun _ => X)} (hx : A.Typed I x) :
    W.Sees (reading I A x R) z ↔ W.Assigns (fun _ => A) z ∧
      W.Has R.raw (fun i a => modO N (x (z i a))) :=
  World.sees_read (Eventually.of_forall fun _ => hx.post (modO N))

theorem reading_fine (hx : A.Typed I x) (q : ℕ) [NeZero q] :
    reading I A x (fine I q R) = reading I A x R := by
  refine Read.ext fun W z hz => ?_
  rw [sees I hx,sees I hx,fine,raw_pull,World.has_pull]
  simp only [down_modO]
  have ht := hz.typed (f:=fun _ => x) (Eventually.of_forall fun _ => hx)
  have hh := hz.zero.map (fun _ z => modO (q*N) (x z))
  simp only [World.has_tap,ht.map (fun _ => modO (q*N)),hh,true_and]

theorem reading_prefix (hx : A.Typed I x) (ht : 0 ≤ t) (q N : ℕ) [NeZero q] [NeZero N] :
    reading I A x (hear (L:=L) I K q N t) =
      Read.tap (up t) (fun _ z => modO q (x z)) := by
  refine Read.ext fun W z hz => ?_
  rw [sees I hx,hear,raw_pull,World.has_pull,raw_tap ht,World.sees_tap]
  simp only [down_modO,World.has_tap]
  have ht' := hz.typed (f:=fun _ => x) (Eventually.of_forall fun _ => hx)
  have hh := hz.zero.map (fun _ z => modO (q*N) (x z))
  simp only [ht'.map (fun _ => modO (q*N)),ht'.map (fun _ => modO q),hh,true_and]

theorem reading_price (hx : A.Typed I x) (R : BProbe L I (fun _ => ModO K N)) :
    (reading I A x R).UB ⊥ (Asymptotic.const u (I.mass * R.cap)) := by
  have h := Probe.read_ub_bot (.of_forall fun _ => hx.post (modO N)) R.raw
  rw [← raw_bot,← scale_defect,defect_bot] at h
  exact h

theorem prefix_price (hx : A.Typed I x) (ht : 0 ≤ t) (h : R.Ceil t)
    (q : ℕ) [NeZero q] :
    (Read.tap (up t) (fun _ z => modO q (x z))).UB (reading I A x R)
      (Asymptotic.const u (I.mass * (t * Real.log (Nat.card (ModO K q)) -
        (R.cap - (R.pull (fun _ => AddMonoidHom.mulLeft (modO N (q:𝓞 K)))).cap)))) := by
  have ha := Probe.read_ub (.of_forall fun _ => hx.post (modO (q*N)))
    (hear (L:=L) I K q N t).raw (fine I q R).raw
  change (reading I A x (hear (L:=L) I K q N t)).UB (reading I A x (fine I q R)) _ at ha
  rw [reading_prefix I hx ht,reading_fine I hx,← scale_defect] at ha
  exact ha.weaken ((scale_strictMono (u:=u) (I:=I)).monotone (defect_le I q R ht h))

#print axioms prefix_price
end Scalar
end ErdosWoods.Comparison.Orders.Jet
