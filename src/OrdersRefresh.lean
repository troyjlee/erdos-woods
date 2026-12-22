import OrdersGraph

/-!
# Monotonicity as auxiliary modulus factors are added

The low and high readings can be made modulo any multiple of the
arithmetic frame precision. An additional assertion handles the
fixed number of extra digits in the overlap.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Jet
open NumberField OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open Cone ProbeCalculus Jets WindowPrice
open ErdosWoods.Comparison.Orders.Symmetric
open scoped Matrix Classical
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
variable {Z : ScaledModel v κ} {P : Prism v.resPrime K} {b : Budget v.resPrime}
variable {T : Frame Z.series P b} {W : World Z.series}
variable {X : Type} [Finite X] [Nonempty X] {A : Env X}
open ProbeCalculus.BProbe Transport
variable {α γ J : Type} {R : Panels (v := v) P α}
variable {n : ℕ}
open Filter
variable {M N q : ℕ} {r ι : Type} {u : Ultrafilter ι}
variable {L : Series u} {I : Sector}
variable [Fintype γ] [Fintype r] [NeZero q] [NeZero N]
variable [NeZero M]

theorem listen_lower (A : Matrix r r (𝓞 K)) (d : r → ℝ)
    (hd : ∀ i, 0 ≤ d i) (h : M ∣ N) :
    (listen (L:=L) I r M A d).pull (FlagOverlap.lower h) ≤ listen I r N A d := by
  rw [listen,pull_finset_sup,listen]
  refine Finset.sup_mono_fun fun j _ => ?_
  rw [pull_pull]
  have hp : (BProbe.tap (L:=L) (I:=I) (d j)).pull (down (K:=K) h) ≤ BProbe.tap (d j) :=
    (le_tap (hd j)).mpr ((ceil_tap (hd j)).pull (hd j) _)
  refine le_trans ?_ (pull_mono (fun _ => form N (A j)) hp)
  rw [pull_pull]
  exact (pull_congr _ (Eventually.of_forall fun i x => (form_down h i (A j) x).symm)).le

theorem attend_lower (A : Matrix r r (𝓞 K)) (d : r → ℝ)
    (hd : ∀ i, 0 ≤ d i) {D : ℝ} (hD : 0 ≤ D) (h : M ∣ N) :
    (attend (L:=L) I γ M A d D).pull (shrink h) ≤ attend I γ N A d D := by
  rw [attend,linked,pull_sup,attend,linked]
  apply sup_le_sup
  · rw [pull_pull]
    have hp : (BProbe.tap (L:=L) (I:=I) D).pull (FlagOverlap.lower (K:=K) (α:=γ) h)
        ≤ BProbe.tap D := (le_tap hD).mpr ((ceil_tap hD).pull hD _)
    refine le_trans ?_ (pull_mono (left (fun _ : ι => γ → ModO K N)
      (fun _ => r → ModO K N)) hp)
    rw [pull_pull]
    exact le_rfl
  · rw [pull_pull]
    refine le_trans ?_ (pull_mono (right (fun _ : ι => γ → ModO K N)
      (fun _ => r → ModO K N)) (listen_lower (I:=I) (L:=L) A d hd h))
    rw [pull_pull]
    exact le_rfl

theorem hear_lower {m : ℕ} [NeZero m] {D : ℝ} {U : BProbe L I (fun _ => Operands K γ r M)}
    (h : M ∣ N) (e : m ∣ M) (hU : U ≤ hear I K γ r e D) :
    U.pull (shrink h) ≤ hear I K γ r (e.trans h) D := by
  refine (pull_mono _ hU).trans ?_
  rw [hear,pull_pull,hear]
  refine (pull_congr _ (Eventually.of_forall fun i x => ?_)).le
  have aux (y : ModO K N) : down e i (down h i y) = down (e.trans h) i y := by
    obtain ⟨z,rfl⟩ := modO_surjective y
    rw [down_modO,down_modO,down_modO]
  exact Prod.ext (funext fun _ => aux _) (funext fun _ => aux _)

#print axioms attend_lower
#print axioms hear_lower
end ErdosWoods.Comparison.Orders.Jet
