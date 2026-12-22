import SelectedCascadeSpan
/-! Uniform constants for the finite family of active paths. -/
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


variable [Fintype D]

structure Cushion (S : P.Schedule v κ) (W F t U : ℝ) : Prop where
  allowance : W + 1 ≤ U
  rank (d j) : weight P W d j ≤ U
  hearing (d j) : (flow S W F t d).Margin j U
  ready (d) : (flow S W F t d).Sound
  large (d j) : 0 ≤ (flow S W F t d).level j
  long (d j) : 2*U+1 ≤ (flow S W F t d).edge j
  safe (d r) : 0 < r → 0 < (flow S W F t d).curve.full r →
    (flow S W F t d).rank 0 / r ≤ (flow S W F t d).level 0
  pos : 0 < t

variable (S : P.Schedule v κ) (F : ℝ)
theorem uniform (hW : 0 ≤ W) :
    ∃ U, ∀ᶠ t in atTop, Cushion S W F t U := by
  have hw (d j) : 0 < weight P W d j := hW.trans_lt (spare hW d j)
  choose B hB using fun d i =>
    Tilt.eventually_margin (corePath S d) (S.γ d) (weight P W d) F (hw d) i
  obtain ⟨U,hU,hu,hb⟩ : ∃ U : ℝ, W + 1 ≤ U ∧ (∀ d j, weight P W d j ≤ U) ∧
      (∀ d j, B d j ≤ U) := by
    have h : ∀ᶠ U : ℝ in atTop, ∀ d j, weight P W d j ≤ U :=
      eventually_all.mpr fun _ => eventually_all.mpr fun _ => eventually_ge_atTop _
    have k : ∀ᶠ U : ℝ in atTop, ∀ d j, B d j ≤ U :=
      eventually_all.mpr fun _ => eventually_all.mpr fun _ => eventually_ge_atTop _
    exact ((eventually_ge_atTop _).and (h.and k)).exists
  refine ⟨U,?_⟩
  filter_upwards [eventually_all.mpr (fun d => eventually_all.mpr (hB d)),
    eventually_all.mpr (fun d => Tilt.eventually_sound
      (corePath S d) (S.γ d) (weight P W d) F (hw d)),
    eventually_all.mpr (fun d => eventually_all.mpr (fun j => large S W F d j 0)),
    eventually_all.mpr (fun d => eventually_all.mpr (fun j => edgeLarge S W F d j (2*U+1))),
    eventually_all.mpr (guarded S W F hW),eventually_gt_atTop 0]
    with t hm hs hl he hg ht
  refine ⟨hU,hu,?_,hs,hl,he,hg,ht⟩
  intro d j
  constructor
  · intro r hr
    exact ((hm d j).above r hr).trans
      (add_le_add le_rfl (div_le_div_of_nonneg_right (hb _ _) hr.le))
  · intro r hr
    exact ((hm d j).below r hr).trans
      (max_le_max le_rfl (add_le_add le_rfl (div_le_div_of_nonneg_right
        (add_le_add le_rfl (hb _ _)) hr.le)))

variable {S F}
structure Opened (S : P.Schedule v κ) (Δ : Finset D) (F : ℝ) : Prop where
  free : ∀ d ∈ Δ, (P.win d).cut.J = (P.win d).cut.I
  trivial : ∀ d ∈ Δ, (P.win d).slope v κ = 0
  full : ∀ d ∈ Δ, S.δ d = 0
  deep : room P F

def Cushion.pad {U} (h : Cushion S W F T U) (hot : Opened S Δ F)
    (hW : 0 ≤ W) (d : Δ) : Pad S T d where
  toGrant := grant S d (weight P W d) (hot.free _ d.property)
    (hot.trivial _ d.property) (hot.full _ d.property) hot.deep (h.ready d)
  w := W
  pos := hW
  spare := spare (P:=P) hW d _
  small := le_trans (by linarith [h.allowance]) (h.long d _)
  guard := h.safe d

#print axioms uniform
end Ledger
end ErdosWoods.Comparison.Orders.Cascade
