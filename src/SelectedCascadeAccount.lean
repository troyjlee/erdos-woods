import SelectedCascadeUnveil
import SelectedCascadeLimit

/-! A one-sided version of multiplexing for altered sensors. The phases
    supplied by the laboratory need only realize the emitted root values. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Cascade
open NumberField Finset OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith Cone WindowPrice
open scoped Classical ComplexConjugate BigOperators Matrix


open ProbeCalculus Sensor Profile Filter
namespace Ledger

variable {K : Type} [Field K] [NumberField K] {X : Type} {A : Env X}
  {J D : Type} {N : ℕ} {P : Mux K A J D N}
  {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
  {S : Mux.Schedule P v κ} {T : ℝ}
  [Fintype J] [Fintype D] [Finite X] [Nonempty X]
  {R : S.Run T L} {Δ : Finset D}

open Asymptotic

namespace Ladder
variable (C : Ladder R Δ)

structure Lift (E : C.Emission) where
  x : D → ∀ m : L.I, P.Assign (R.b m) → L.B
  typed : ∀ i, ∀ᶠ k in L.U, (R.env k).Typed (P.sector i) (x i k.1)
  reduced : ∀ i, ∀ᶠ k in L.U, ∀ y, x i k.1 y ∈ (L.lab k.1).S k.2 ∧
    L.red k (x i k.1 y) = E.y i k y

variable {C} {E : C.Emission} (M : C.Lift E)

namespace Lift
def tip (m : L.I) (i : D) : P.Assign (R.b m) → L.B :=
  fun y => R.gauge i m * M.x i m y

def burst (m : L.I) :=
  Body.view (L.lab m).toPriceAt.lab (R.hardware m).tap +
    ∑ i, (Leg.power (L.lab m).toPriceAt.lab (M.tip m i)).atSite (up (Mux.height S.h T))

def rate : Asymptotic L.u :=
  Asymptotic.mk L.u (fun m => (M.burst m).cost (R.hardware m).env)

variable [Profiles] [Bose]

theorem realizes (i : D) :
    (C.heard E i).Realizes (fun k =>
      (Leg.power (L.series.lab k) (M.tip k.1 i)).atSite (up (Mux.height S.h T))) := by
  have hl := (M.reduced i).mono fun k hk =>
    show E.y i k = fun y => L.red k (M.x i k.1 y) from funext fun y => (hk y).2.symm
  rw [heard, Probe.read_congr (E.typed i) hl]
  have hx := ((M.typed i).and (M.reduced i)).mono fun k hk =>
    And.intro hk.1 (fun y => (hk.2 y).1)
  exact L.realizes_hinge (t := Mux.height S.h T) (P.floorScore_pos S.pos R.ok.t_pos i)
    (Eventually.of_forall (R.av_gauge i)) hx

theorem total :
    (C.feed E).cost = outer L.u (LocalModel.U L.B) M.rate := by
  have h := R.realizes_base.sup (Read.realizes_finset_sup
    (d := Finset.univ) (fun i _ => M.realizes i))
  rw [feed, h.cost, rate, outer_mk]
  congr 1
  funext k
  rw [← add_assoc, add_comm (Body.tap ..), PowerPrice.Rig.absorb_tap]
  rfl

omit [Profiles] [Bose] in
private theorem arithmetic {H : Type} [AddCommGroup H] [PartialOrder H] [IsOrderedAddMonoid H]
    {m a b x y c d e u v : H} (hm : m ≤ a+x+y) (ha : a-b-u ≤ c)
    (hc : b+x+y+c ≤ d+(e-v)) : m-d-(u-v) ≤ e := by
  calc
    m-d-(u-v) ≤ a+x+y-d-(u-v) := by gcongr
    _ = (a-b-u) + (b+x+y) - d + v := by abel
    _ ≤ c + (b+x+y) - d + v := by gcongr
    _ = (b+x+y+c) - d + v := by abel
    _ ≤ (d+(e-v)) - d + v := by gcongr
    _ = e := by abel

theorem bound [Costs] (h : C.supplied) {ε : ℝ} (he : settled S T ε) :
    M.rate - P.baseline S.h T L R.b - const L.u (R.protocol - P.correction v κ S.β) ≤
      const L.u ε := by
  have h₁ := C.feed_cost h E
  rw [M.total] at h₁
  have h₂ := (abs_le.mp (R.pages_cost false)).2
  have h₃ := (outer_le (v := LocalModel.U L.B)).mpr (he.2 R)
  rw [map_add,map_add,outer_const,outer_const,R.outer_backing,map_sub] at h₃
  rw [← outer_le (v := LocalModel.U L.B), map_sub,map_sub,outer_const,outer_const,map_sub]
  exact arithmetic h₁ h₂ h₃

#print axioms bound
end Lift
end Ladder
end Ledger
end ErdosWoods.Comparison.Orders.Cascade
