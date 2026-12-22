import OrdersInclusion

/-!
# Flag readings at the two resolutions

The marker coordinates z and the integral flag forms on y are read
with the same depths before and after taking a prefix.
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

def attend (I : Sector) (γ : Type) [Fintype γ] (N : ℕ) [NeZero N]
    (A : Matrix r r (𝓞 K)) (d : r → ℝ) (D : ℝ) :
    BProbe L I (fun _ => Operands K γ r N) :=
  linked (BProbe.tap D) (listen I r N A d)

theorem attend_ceil {A : Matrix r r (𝓞 K)} {d : r → ℝ} {D H : ℝ}
    (hh : 0 ≤ H) (hD : 0 ≤ D) (hu : D ≤ H)
    (hd : ∀ j, 0 ≤ d j) (he : ∀ j, d j ≤ H) :
    (attend (L:=L) I γ N A d D).Ceil H := by
  refine Ceil.sup (((ceil_tap hD).mono hu).pull hh _) (Ceil.pull ?_ hh _)
  exact ceil_finset_sup hh fun j _ => ((ceil_tap (hd j)).mono (he j)).pull hh _

theorem listen_stretch {q : ℕ} [NeZero q] (A : Matrix r r (𝓞 K)) (d : r → ℝ)
    (hd : ∀ j, 0 ≤ d j) :
    (listen (L:=L) I r (q*N) A d).pull (stretch q N) = listen I r N A d := by
  rw [listen,pull_finset_sup,listen]
  refine Finset.sup_congr rfl fun j _ => ?_
  have hq := Nat.pos_of_ne_zero (NeZero.ne q)
  have ht : (BProbe.tap (L:=L) (I:=I) (d j)).pull (fun _ => inflate (K:=K) q N) =
      BProbe.tap (d j) :=
    preserve_tap (hd j) (Eventually.of_forall fun _ => inflate_inj hq N)
  conv => rhs; rw [← ht,pull_pull]
  rw [pull_pull]
  exact pull_congr _ (Eventually.of_forall fun i x => stretch_form q N i (A j) x)

theorem attend_extend {q : ℕ} [NeZero q] (A : Matrix r r (𝓞 K)) (d : r → ℝ)
    (hd : ∀ j, 0 ≤ d j) {D : ℝ} (hD : 0 ≤ D) :
    (attend (L:=L) I γ (q*N) A d D).pull (extend q N) = attend I γ N A d D := by
  have hq := Nat.pos_of_ne_zero (NeZero.ne q)
  have ht : (BProbe.tap (L:=L) (I:=I) D).pull (stretch (K:=K) (r:=γ) q N) =
      BProbe.tap D :=
    preserve_tap hD (Eventually.of_forall fun i => stretch_inj hq N i)
  rw [attend,linked,pull_sup,pull_pull,pull_pull,attend,linked]
  conv => rhs; rw [← ht,← listen_stretch (q:=q) A d hd,pull_pull,pull_pull]
  rfl

#print axioms attend_extend
end ErdosWoods.Comparison.Orders.Jet
