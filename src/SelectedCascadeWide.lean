import SelectedCascadeCoverage
/-! All margins for strict triangular interactions are simultaneous. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Cascade
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith Cone WindowPrice
open scoped Classical ComplexConjugate BigOperators Matrix




open ProbeCalculus Sensor Profile Filter Topology
namespace Ledger

variable {K : Type} [Field K] [NumberField K] {X : Type} {A : Env X}
  {J D : Type} {N : ℕ} {P : Mux K A J D N}
  {v : FinPlace K} {κ : ℝ} {S : Mux.Schedule P v κ} {T : ℝ}
  {Δ : Finset D} {W F : ℝ}

variable [Fintype D] {U : ℝ}


/-- Integer-valued ages, with a common arbitrary shift allowed. -/
def Separated (P : Mux K A J D N) (Δ : Finset D) : Prop :=
  ∀ (d e : Δ) i j, step P d i < step P e j → step P d i + 1 ≤ step P e j

namespace Plot

structure Wide (C : Plot S T Δ) : Prop where
  cover : C.Cover
  long : ∀ (d : Δ) j, 20*C.U ≤ (C.lead d).f.edge j
  rising : ∀ (d e : Δ) (i j : Fin N), (P.band d i).hi < (P.band e j).hi →
    (C.lead d).f.edge i.succ + 10*C.U ≤ (C.lead e).f.edge j.succ
  guest : ∀ (d e : Δ) (i : Fin N), (P.base d).lo < (P.band e i).hi →
    C.tax d + 10*C.U ≤ (C.lead e).f.edge i.succ
  carry : ∀ (d e : Δ) (i : Fin N), (P.base d).lo ≤ (P.band e i).hi →
    ∀ (u : Δ) (j : Fin N), C.tax d + 10*C.U ≤ (C.lead e).f.edge i.succ +
      (C.lead u).f.edge j.succ

variable (S : P.Schedule v κ) (F : ℝ)

theorem wide (hw : 0 ≤ W) (ho : Opened S Δ F) (hs : Separated P Δ) :
    ∀ᶠ T in atTop, ∃ C : Plot S T Δ, C.W = W ∧ C.Wide := by
  obtain ⟨g⟩ := Tips.exists_for P
  obtain ⟨a,ha⟩ := network S F hw
  filter_upwards [ha,
    eventually_all.mpr (fun d => g.high S d (10*a)),
    eventually_all.mpr (g.head S W F),
    eventually_all.mpr (fun d => eventually_all.mpr (fun j => edgeLarge S W F d j (20*a))),
    eventually_all.mpr (fun d => eventually_all.mpr (fun e =>
      eventually_all.mpr (fun i => eventually_all.mpr (fun j =>
        eventually_all.mpr (fun h => Ledger.gap S W F (d:=d) (e:=e) (i:=i) (j:=j) h (10*a)))))),
    eventually_all.mpr (fun d => eventually_all.mpr (fun e => eventually_all.mpr (fun i =>
      eventually_all.mpr (fun h => g.younger S W F (d:=d) (e:=e) (i:=i) h (10*a))))),
    eventually_all.mpr (fun d => eventually_all.mpr (fun e => eventually_all.mpr (fun i =>
      eventually_all.mpr (fun h => g.older S W F (d:=d) (e:=e) (i:=i) h (W+2*a))))),
    eventually_all.mpr (fun d => eventually_all.mpr (fun e => eventually_all.mpr (fun i =>
      eventually_all.mpr (fun h => eventually_all.mpr (fun u => eventually_all.mpr
        (fun j => g.carry S W F (d:=d) (e:=e) (i:=i) h u j (10*a)))))))]
    with t hnet htax hdeep hlong hgap hguest hold hcarry
  let C : Plot S t Δ := ⟨W,F,a,hw,ho,hnet,fun e => g.tax S t e,fun e => htax e,hs⟩
  refine ⟨C,rfl,⟨⟨fun e => C.deep e g rfl (hdeep e),?_⟩,fun d => hlong d,
    fun d e => hgap d e,fun d e => hguest d e,fun d e i h u => hcarry d e i h u⟩⟩
  intro d e j hj hlt hage
  obtain ⟨k,hk⟩ := Fin.exists_succ_eq_of_ne_zero hj
  have he : step P e k.succ = P.start d := by rw [hk]; exact hage.symm
  have h' : (P.band e k).hi < (P.base d).lo := by
    rw [Mux.band,← lo_succ]
    have : k.val+1 = j.val := congrArg Fin.val hk
    rw [this]
    exact hlt
  rw [← hk,C.join_lock e he]
  change (flow S W F t e).edge k.succ + 2*a ≤ g.tax S t d - W
  linarith only [hold d e k h']

end Plot
#print axioms Plot.wide
end Ledger
end ErdosWoods.Comparison.Orders.Cascade
