import SelectedArchiveReward

/-! # Choosing the mesh before the inter-level gap -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Tree.Archive
open OAI.NumberTheory.Beal NeutralSubstitution Real Filter Finset
open scoped Topology Classical
variable {ε κ t : ℝ} {n : ℕ} {I D : Band}

variable {χ β : Type} [Finite χ] [Finite β]

def Rich (D : Band) (hn : 0 < n) (ε : ℝ) (I : Band) : Prop :=
  D.len*((1-ε)*I.width) ≤
    ∑ i : Fin n, denLog I (segment D hn i) * (segment D hn i).width

theorem Rich.sum {U : Finset Nat.Primes} {B : Band} {hn : 0 < n}
    (h : Rich D hn ε I) (hi : I ≤ B) (hs : remote B D ⊆ U) :
    D.len*((1-ε)*I.width) ≤ ∑ p ∈ U, reward I D hn p := by
  rw [reward_sum hn hi hs]
  exact h

theorem rich_family (h : PrimeEstimate.Result) (I : β → Band) (D : χ → Band)
    (hε : 0 < ε) :
    ∃ n : ℕ, ∃ hn : 0 < n, ∃ M : ℝ, ∀ x : χ, ∀ D' : Band, D'.len = (D x).len →
      M ≤ D'.lo → ∀ i, Rich D' hn ε (I i) := by
  let E (x : χ) (i : β) := reward_limit h (I i) hε (D x).len (D x).len_pos
  obtain ⟨n,hn,he⟩ := ((eventually_gt_atTop 0).and
    (eventually_all.mpr (fun x => eventually_all.mpr (fun i => E x i)))).exists
  obtain ⟨M,hM⟩ := (eventually_all.mpr fun x => eventually_all.mpr fun i => he x i hn).exists
  exact ⟨n,hn,M,fun x D' hd hl i => by
    unfold Rich
    rw [hd]
    exact hM x i D' hd hl⟩

#print axioms rich_family
end ErdosWoods.Comparison.Orders.Tree.Archive
