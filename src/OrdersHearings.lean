import OrdersSignals

/-!
# Reading the three auxiliary tests in a local model

Explicit reduction to observations by individual forms allows the
auxiliary test at scale zero to supply all coordinates of every block.
-/

set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Discount
open Real NumberField OAI.NumberTheory.Transcendence.Arith Filter
open OAI.NumberTheory.Beal
open Cone ProbeCalculus WindowPrice Profile
open scoped Matrix Classical

variable {K : Type} [Field K] [NumberField K]
variable {r : Type} [Fintype r]
variable {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
variable {W : World L.series} {c : Cut} {D : Band} {t : ℝ}
open NeutralSubstitution

variable {J X : Type} {A : Env X} {I : J → Type} [∀ j, Fintype (I j)]
variable {p : Nat.Primes}
variable [Finite X] [Nonempty X] [Fintype J]
namespace Family
variable (Y : Family K A I) (R : AuxRows K I p) {d : J → ℝ} (hd : ∀ j, 0 ≤ d j)
variable (hk : 0 < κ)

section
variable {κ₀ : ℝ} {L : ScaledModel v κ₀} {W : World L.series} {x : W.Val (fun _ => X)}

def channel (x : W.Val (fun _ => X)) (j : J) (k : I j) : W.Val (fun _ => 𝓞 K) :=
  fun i ω => Y.signal j (x i ω) k

theorem known (ha : W.Assigns (fun _ => A) x) (d : J → ℝ) :
    W.Sees ((Y.direct d).read L) x ↔
      ∀ j k, W.HasTapMod Y.cut (Y.depth j - d j) 0 (Y.channel x j k) := by
  simp only [direct, Test.read_sum, World.sees_finset_sup, Finset.mem_univ, forall_true_left,
    Test.read_tap, Tap.sees_read, ha, true_and]
  rfl

theorem scaled (ha : W.Assigns (fun _ => A) x) (s : ℝ) :
    W.Sees (((Y.direct 0).scale s).read L) x ↔
      ∀ j k, W.HasTapMod Y.cut (s*Y.depth j) 0 (Y.channel x j k) := by
  simp only [direct, map_sum, Test.tap, Test.scale_run, Pi.zero_apply, sub_zero, Test.read_sum,
    World.sees_finset_sup, Finset.mem_univ, forall_true_left, Test.read_run, Cmd.read,
    Tap.sees_read, ha, true_and]
  rfl

theorem native (ha : W.Assigns (fun _ => A) x) (F : ∀ j, Flag K (I j)) :
    W.Sees ((Y.localTest F).read L) x ↔
      ∀ j k, W.HasTapMod Y.cut (Y.depth j + (F j).weight k) 0
        (fun i ω => ∑ m, (F j).basis k m * Y.channel x j m i ω) := by
  simp only [localTest,Test.read_sum,World.sees_finset_sup,Finset.mem_univ,forall_true_left,
    Test.read_tap, Tap.sees_read, ha, true_and]
  rfl

theorem reading (ha : W.Assigns (fun _ => A) x) (t : J → ℝ) :
    W.Sees ((Y.phased R hd hk t).read L) x ↔
      ∀ j σ i k, (R.row j σ i k).reads W Y.cut ((R.part j σ i).scale κ hk)
        (t j) (σ • Y.channel x j) := by
  simp only [phased,Test.read_sum,World.sees_finset_sup,Finset.mem_univ,forall_true_left,
    Test.read_win,Win.sees_read,ha,true_and]
  rfl

end

theorem recover_all {L : ScaledModel v 0} [L.WindowLaws]
    {W : World L.series} {x : W.Val (fun _ => X)}
    (hx : W.Sees ((Y.star R hd hk).read L) x)
    (j : J) (σ : Gal(K/ℚ)) (i : Fin R.m) (k : I j) :
    L.RealizesProfile W Y.cut (((R.part j σ i).scale κ hk).up 0 (Y.depth j))
      (σ • Y.channel x j k) := by
  obtain ⟨g,hg⟩ := R.span j σ i
  exact recover rfl (R.row j σ i) g hg ((Y.reading R hd hk hx.assigns _).mp hx j σ i) k

end Family
#print axioms Family.recover_all
end ErdosWoods.Comparison.Orders.Discount
