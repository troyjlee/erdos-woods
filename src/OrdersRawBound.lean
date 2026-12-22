import OrdersCorrespondence

/-!
# Quantitative lower bound for the raw reading

The four copies of each error arise from the two midpoint arguments.
The term h−t is the total angular compensation paid along a path.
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

namespace Raw
variable {P} (r : Raw P X) (R : Tether P A) (p : Range P c t h)
variable [∀ v, Finite (r.D v)]


def Tapped (r : Raw P X) (R : Tether P A) (t : ℝ) (U : Reading L A) : Prop :=
  ∀ (W : World L) (w : Signal W X), W.Sees R.ground w → W.Sees U w →
    ∀ v, W.At (up t) (fun i z => r.out v (w i z))

omit [∀ v, Finite (r.D v)] in
theorem start {U : Reading L A} (ask : r.Tapped R t U) :
    r.joint R c 0 t ≤ (R.ground ⊔ U).prod (P.tune c 0 0) ⊔ R.link := by
  apply Read.le_iff.mpr
  intro W w hw
  rw [World.sees_sup,World.sees_prod,World.sees_sup] at hw
  refine World.sees_sup.mpr ⟨World.sees_sup.mpr
    ⟨World.sees_prod.mpr ⟨hw.1.1.1,hw.1.2⟩,hw.2⟩,World.sees_left.mpr ⟨hw.2.assigns,?_⟩⟩
  have ha := hw.1.1.1.assigns
  rw [Raw.ask,World.sees_finset_sup]
  refine ⟨ha,fun v _ => ?_⟩
  rw [Batch.chords_iff ha]
  intro j
  simp only [zero_add,zero_div,zero_mul,sub_zero]
  exact (ask W _ hw.1.1.1 hw.1.1.2 v).map (fun _ => (r.p v).front j.val)

theorem lower {ε : ℝ} {δ : V → ℝ} {U : Reading L A} (hh : 0 ≤ H)
    (sat : ∀ v, (P.group v).deficit t ≤ Asymptotic.const u (δ v))
    (att : r.Attached R p) (dec : R.Decodes c t (Asymptotic.const u ε))
    (ask : r.Tapped R t U) :
    Asymptotic.const u ((t-3*(h-t))*P.rate - 4*(ε + ∑ v, δ v)) ≤
      (R.ground ⊔ U).cost - R.ground.cost := by
  have cert : r.Claims R c h t (R.ground ⊔ U) (Asymptotic.const u ε) :=
    ⟨dec,r.start R ask,r.first R p att,r.last R p att,mono R p.dual⟩
  have h₀ := r.secants R hh p.C p.nonneg cert
  have h₁ : Asymptotic.const u (t*P.rate - ∑ v, δ v) ≤ P.debit t := by
    rw [rate,Finset.mul_sum,← Finset.sum_sub_distrib,map_sum]
    apply Finset.sum_le_sum
    intro v _
    have h := sat v
    rw [Batch.deficit,sub_le_iff_le_add,add_comm] at h
    rw [map_sub,sub_le_iff_le_add]
    convert h using 2
    unfold Batch.Walk.rate
    ring
  let val := t*P.rate - ∑ v, δ v - ε
  have h₂ : Asymptotic.const u val ≤ P.debit t - Asymptotic.const u ε := by
    unfold val
    rw [map_sub]
    exact sub_le_sub h₁ le_rfl
  have h₃ := (add_le_add (add_le_add h₂ h₂) (add_le_add h₂ h₂)).trans h₀
  rw [show (t-3*(h-t))*P.rate - 4*(ε + ∑ v,δ v) =
      (val+val+(val+val))-3*h*P.rate by unfold val; ring,map_sub,map_add,map_add]
  exact sub_le_iff_le_add.mpr h₃

#print axioms lower
end Raw
end Spectrum
end ErdosWoods.Comparison.Orders.Tree
