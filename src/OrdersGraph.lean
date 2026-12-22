import OrdersBase
import OrdersListening

/-!
# Pullback laws for the packet test

We use the independent alphabet (z,y). At every precision the marked
coordinates are x = z + E y. This makes the graph map compatible
with both reduction and multiplication by the prefix.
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
open Filter
variable {M N q : ℕ} {r ι : Type} {u : Ultrafilter ι}
variable {L : Series u} {I : Sector}
variable [Fintype γ] [Fintype r] [NeZero q] [NeZero N]
open FlagOverlap

omit [NumberField K] [NeZero N] in
theorem form_down (h : M ∣ N) (i : ι) (c : r → 𝓞 K) (x : r → ModO K N) :
    down h i (form N c x) = form M c (FlagOverlap.lower h i x) := by
  change reduce h (∑ j, modO _ (c j) * x j) = ∑ j, modO _ (c j) * reduce h (x j)
  simp only [map_sum,map_mul,reduce_modO]

omit [NumberField K] [NeZero N] [Fintype γ] in
theorem graph_down (h : M ∣ N) (i : ι) (E : γ → r → 𝓞 K) (x : Operands K γ r N) :
    FlagOverlap.lower h i (graph (packet N E) i x) =
      graph (packet M E) i (shrink h i x) := by
  ext j
  change down h i (x.1 j + form N (E j) x.2) =
    down h i (x.1 j) + form M (E j) (FlagOverlap.lower h i x.2)
  rw [map_add,form_down]

variable [NeZero M]

def signal (h : M ∣ N) (E : γ → r → 𝓞 K)
    (A : BProbe L I (fun _ => γ → ModO K M)) : BProbe L I (fun _ => Operands K γ r N) :=
  (A.pull (FlagOverlap.lower h)).pull (graph (packet N E))

theorem signal_lower (h : M ∣ N) (E : γ → r → 𝓞 K)
    (A : BProbe L I (fun _ => γ → ModO K M)) :
    signal h E A = (A.pull (graph (packet M E))).pull (shrink h) := by
  rw [signal,pull_pull,pull_pull]
  exact pull_congr _ (Eventually.of_forall fun i x => graph_down h i E x)

theorem signal_extend (h : M ∣ N) (E : γ → r → 𝓞 K)
    (A : BProbe L I (fun _ => γ → ModO K M)) :
    (signal (h.trans (dvd_mul_left N q)) E A).pull (extend q N) =
      signal h E (A.pull (times γ M (q : 𝓞 K))) := by
  rw [signal,pull_pull,pull_pull,signal,pull_pull,pull_pull]
  refine pull_congr _ (Eventually.of_forall fun i x => ?_)
  ext j
  change down (h.trans (dvd_mul_left N q)) i (inflate q N (x.1 j) + form _ (E j) (stretch q N i x.2)) =
    modO M (q : 𝓞 K) * down h i (x.1 j + form N (E j) x.2)
  rw [stretch_form,←map_add]
  exact congrFun (stretch_lower q h i (graph (packet N E) i x)) j

theorem further {D : ℝ} (hd : 0 ≤ D) (h : M ∣ N) :
    (hear (L:=L) I K γ r (Nat.mul_dvd_mul_left q h) D).pull (extend q N) =
      hear I K γ r h D := by
  have hq := Nat.pos_of_ne_zero (NeZero.ne q)
  rw [hear,pull_pull,hear]
  conv => rhs; rw [←preserve_tap hd (extend_inj hq M),pull_pull]
  exact pull_congr _ (Eventually.of_forall fun i x => extend_lower q h i x)

#print axioms signal_extend
#print axioms further
end ErdosWoods.Comparison.Orders.Jet
