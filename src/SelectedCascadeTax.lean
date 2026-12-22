import SelectedCascadeLoaded
/-! A gap above each initial frequency, smaller than every positive edge and crossing. -/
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


structure Tips (P : Mux K A J D N) where
  a : D → ℝ
  above : ∀ d, (P.base d).lo < a d
  short : ∀ (d e : D) i, a d < (P.base d).lo + (P.band e i).hi
  first : ∀ (d e : D) i, (P.base d).lo < (P.band e i).hi → a d < (P.band e i).hi

namespace Tips

omit [NumberField K] in
theorem exists_for (P : Mux K A J D N) : Nonempty (Tips P) := by
  have h (d : D) : ∃ x, (P.base d).lo < x ∧
      (∀ e i, x < (P.base d).lo + (P.band e i).hi) ∧
      ∀ e i, (P.base d).lo < (P.band e i).hi → x < (P.band e i).hi := by
    have h₁ : ∀ᶠ x in 𝓝 (P.base d).lo, ∀ e i, x < (P.base d).lo + (P.band e i).hi :=
      eventually_all.mpr fun e => eventually_all.mpr fun i =>
        gt_mem_nhds (lt_add_of_pos_right _ (P.band e i).hi_pos)
    have h₂ : ∀ᶠ x in 𝓝 (P.base d).lo, ∀ e i, (P.base d).lo < (P.band e i).hi →
        x < (P.band e i).hi :=
      eventually_all.mpr fun _ => eventually_all.mpr fun _ => eventually_all.mpr gt_mem_nhds

    exact ((eventually_mem_nhdsWithin.and ((h₁.and h₂).filter_mono
      (nhdsWithin_le_nhds (s := Set.Ioi _))))).exists
  choose a ha hb hc using h
  exact ⟨⟨a,ha,hb,hc⟩⟩

variable (g : Tips P) (S : P.Schedule v κ) (W F : ℝ)
def tax (T : ℝ) (d : D) := g.a d * (S.h*T)

omit [NumberField K] [Fintype D] in
theorem high (d : D) (b : ℝ) : ∀ᶠ T in atTop, b ≤ g.tax S T d :=
  (corePath S d).eventually_step ((P.base d).pos.trans (g.above d)) b

theorem older {d e : D} {i : Fin N} (h : (P.band e i).hi < (P.base d).lo) (b : ℝ) :
    ∀ᶠ T in atTop, (flow S W F T e).edge i.succ + b ≤ g.tax S T d := by
  filter_upwards [(corePath S d).eventually_step (sub_pos.mpr (h.trans (g.above d)))
    (S.γ e i.succ - S.γ e i.castSucc + b)] with t ht
  change _ ≤ _ * (S.h*t) at ht
  rw [flowEdge,tax]
  linarith only [ht]

theorem younger {d e : D} {i : Fin N} (h : (P.base d).lo < (P.band e i).hi) (b : ℝ) :
    ∀ᶠ T in atTop, g.tax S T d + b ≤ (flow S W F T e).edge i.succ := by
  filter_upwards [(corePath S d).eventually_step (sub_pos.mpr (g.first d e i h))
    (b - S.γ e i.succ + S.γ e i.castSucc)] with t ht
  change _ ≤ _ * (S.h*t) at ht
  rw [flowEdge,tax]
  linarith only [ht]

theorem carry {d e : D} {i : Fin N} (h : (P.base d).lo ≤ (P.band e i).hi)
    (u : D) (j : Fin N) (b : ℝ) :
    ∀ᶠ T in atTop, g.tax S T d + b ≤ (flow S W F T e).edge i.succ +
      (flow S W F T u).edge j.succ := by
  have hs := (g.short d u j).trans_le (add_le_add h le_rfl)
  filter_upwards [(corePath S d).eventually_step (sub_pos.mpr hs)
      (b - S.γ e i.succ + S.γ e i.castSucc - S.γ u j.succ + S.γ u j.castSucc)] with t ht
  change _ ≤ _ * (S.h*t) at ht
  rw [flowEdge,flowEdge,tax]
  linarith only [ht]

end Tips
#print axioms Tips.exists_for
end Ledger
end ErdosWoods.Comparison.Orders.Cascade
