import SelectedCascadeCushion
/-! A newly entering row may receive a bounded projection of any
    earlier path at strictly smaller left endpoint, on that page. -/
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

def Bridge (S : P.Schedule v κ) (W F T U : ℝ) (d e : D) (i : Fin N) :=
  let g := flow S W F T e
  ∀ j : Fin N, j.succ = i.castSucc →
    ∀ c : Cushion S W F T U, ∀ Δ, ∀ o : Opened S Δ F,
    ∀ hw : 0 ≤ W, ∀ hd : d ∈ Δ, e ∈ Δ →
    Passage.Fits (c.pad o hw ⟨d,hd⟩).initial (g.high i.castSucc) (g.level i.castSucc)
      (g.level i.castSucc - S.h*T) (g.edge i.succ - 2*U)

variable (S : P.Schedule v κ) (W F U : ℝ)

theorem eventually_bridge {d e : D} {i : Fin N}
    (h : (P.band e i).lo < (P.base d).lo)
    (hs : P.start d = P.start e - i.val) :
    ∀ᶠ T in atTop, Bridge S W F T U d e i := by
  have hmid : (P.band e i).lo < min (P.base d).lo (P.band e i).hi :=
    lt_min h (P.band e i).lt
  obtain ⟨M,hmL,hmR⟩ := exists_between hmid
  obtain ⟨hd,he⟩ := lt_min_iff.mp hmR
  refine eventually_all.mpr fun j => eventually_all.mpr fun hj => ?_
  have hj' : (P.band e j).hi = (P.band e i).lo := by
    have hh : j.val + 1 = i.val := congrArg Fin.val hj
    rw [Mux.band,Mux.band,← hh,lo_succ]
  filter_upwards [(corePath S e).eventually_step (sub_pos.mpr he)
      (S.γ e i.castSucc - S.γ e i.succ + 2*U),
    (corePath S e).eventually_step (sub_pos.mpr hmL)
      (S.γ e j.succ - S.γ e j.castSucc + weight P W e j.castSucc + U+W)]
      with T h₁ h₂
  change _ ≤ _ * (S.h*T) at h₁ h₂
  intro c Δ o hw hmd hme
  · let H := c.pad o hw ⟨d,hmd⟩
    let G := c.pad o hw ⟨e,hme⟩
    have h₀ : H.f.level 0 = G.f.level i.castSucc := by
      change (flow S W F T d).level _ = (flow S W F T e).level _
      simp only [level,step,Fin.val_zero,Nat.cast_zero,sub_zero,Fin.val_castSucc,hs]
    have hg : G.f.level i.castSucc = G.f.level j.castSucc - S.h*T := by
      rw [← hj]
      exact next ..
    have ht := mul_pos S.pos c.pos
    have hi : 0 < N := Nat.zero_le i.val |>.trans_lt i.isLt
    have matchG : (flow S W F T e).high i.castSucc = G.high i.castSucc := by
      rw [← hj, G.high_succ];rfl
    rw [matchG]
    refine H.switch G j (B := U) (M := M) hj ?_ h₀ (c.large d _)
      (by linarith only [hg,ht]) (fun r hr hrm => below S W F d hr (hrm.trans hd.le)) ?_ ?_
    · have hm := c.hearing d ⟨0,hi⟩
      exact hm.above
    · intro r hr hrm
      rw [h₀,sub_add_eq_add_sub,le_sub_iff_add_le,add_le_add_iff_left]
      apply (le_div_iff₀ hr).mpr
      refine (mul_le_mul_of_nonneg_left hrm ht.le).trans ?_
      rw [flowEdge]
      linarith only [h₁]
    · rw [hg]
      change (flow S W F T e).edge _ + weight P W e j.castSucc + U + W ≤ _
      rw [← hj,flowEdge,hj']
      linarith only [h₂]

#print axioms eventually_bridge
end Ledger
end ErdosWoods.Comparison.Orders.Cascade
