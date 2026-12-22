import OrdersLayerDet

/-!
# Simultaneous changes of basis on a flag of row spaces

The source has all its rows measured to possibly different orders.
Every positive layer can use its own square matrix. The total cost is a
sum over these matrices, even when the layers have different ranks.
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Jet
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.Beal.ProbeCalculus OAI.NumberTheory.Beal.ProbeCalculus.BProbe
open NumberField

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K]
variable {b : Budget p} {P : Prism p K}
variable (T : Frame L P b) (I : Sector)
variable {j : ℕ} {s : Jets.Slot p K} {g : Strip b}
open ErdosWoods.Comparison.Orders.Filtration
open scoped Classical
variable {n : ℕ}
open Transport Filter
variable {r : Type} [Fintype r] {D : Band}
variable {Q : BProbe L I (fun i => r → T.X i)}
variable {α γ : Type} [Fintype α] [Fintype γ]
variable {V : α → r → 𝓞 K} {U : γ → r → 𝓞 K} {q : α → ℕ} {o : γ → ℕ}


def observations (s : Jets.Slot p K) (V : α → r → 𝓞 K) (q : α → ℕ) (g : Strip b) :=
  Finset.univ.sup fun i => read T I s (q i) (P.of ∘ V i) g

private theorem above_change (hs : s.1 ≤ b.shifts) (ho : ∀ i, 2*o i ≤ b.n)
    (c : Change V q o U (j+1)) (h : observations T I s U o g ≤ Q)
    (i : Active q (j+1)) :
    read T I s (j+1) (combine (P:=P) (c.C.map P.of i)
      (fun l => P.of ∘ V l.val)) g ≤ Q := by
  have he : combine (P:=P) (c.C.map P.of i) (fun l => P.of ∘ V l.val) =
      P.of ∘ U (c.e i).val := by
    funext a
    simp [combine,Finset.sum_apply,c.row]
  rw [he]
  refine le_trans ?_ ((Finset.le_sup (f:=fun a => read T I s (o a) (P.of ∘ U a) g)
    (Finset.mem_univ (c.e i).val)).trans h)
  exact pull_mono _ (depth_mono T I hs (ho _) (c.e i).property _)

private theorem observations_succ :
    observations T I s V (fun a => min (q a) (j+1)) g ≤
      (Finset.univ.sup fun i : Active q (j+1) =>
        read T I s (j+1) (P.of ∘ V i.val) g) ⊔
      observations T I s V (fun a => min (q a) j) g := by
  refine Finset.sup_le fun i _ => ?_
  dsimp only
  rcases le_or_gt (j+1) (q i) with h|h
  · rw [min_eq_right h]
    apply le_sup_of_le_left
    have hi := Finset.le_sup (f:=fun i : Active q (j+1) =>
      read T I s (j+1) (P.of ∘ V i.val) g) (Finset.mem_univ (⟨i,h⟩ : Active q (j+1)))
    exact hi
  · rw [min_eq_left h.le,← min_eq_left (by omega : q i ≤ j)]
    apply le_sup_of_le_right
    have hi := Finset.le_sup (f:=fun a => read T I s (min (q a) j) (P.of ∘ V a) g)
      (Finset.mem_univ i)
    exact hi

def determinantCharge (P : Prism p K) (s : Jets.Slot p K)
    (c : ∀ j, 0 < j → Change V q o U j) (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range n, P.w s (P.of (c (j+1) (Nat.zero_lt_succ _)).C.det)

private theorem filtration_cost (hs : s.1 ≤ b.shifts)
    (hn : 2*n ≤ b.n) (ho : ∀ i, 2*o i ≤ b.n)
    (hg : g.On D) (c : ∀ j, 0 < j → Change V q o U j)
    (h : observations T I s U o g ≤ Q) :
    (observations T I s V (fun a => min (q a) n) g).defect Q ≤
      determinantCharge P s c n * D.width := by
  induction n with
  | zero =>
    simp [determinantCharge,observations,read,T.jet_zero I hs,defect]
  | succ j ih =>
    let A := observations T I s V (fun a => min (q a) j) g
    let B := c (j+1) (Nat.zero_lt_succ _)
    have hm : (B.C.map P.of).det = P.of B.C.det := (RingHom.map_det P.of B.C).symm
    have hc : P.ev s (B.C.map P.of).det ≠ 0 := by
      rw [hm, P.ev_of,map_ne_zero_iff _ s.2.injective]
      exact_mod_cast B.ne
    have h0 : ∀ i : Active q (j+1), read T I s j (P.of ∘ V i.val) g ≤ Q ⊔ A := by
      intro i
      apply le_sup_of_le_right
      have hi := Finset.le_sup (f:=fun a => read T I s (min (q a) j) (P.of ∘ V a) g)
        (Finset.mem_univ i.val)
      rwa [min_eq_right (Nat.le_of_succ_le i.property)] at hi
    have h1 := above_change T I hs ho B (h.trans (show Q ≤ Q ⊔ A from le_sup_left))
    have he := change_cost T I hs hn hg (B.C.map P.of)
      (fun i => P.of ∘ V i.val) hc h0 h1
    rw [hm] at he
    unfold determinantCharge
    rw [Finset.sum_range_succ,add_mul,add_comm (_ * D.width)]
    exact stack_bound T I (observations_succ T I) he (ih (by omega))

theorem slot_cost (hs : s.1 ≤ b.shifts) (hn : 2*n ≤ b.n)
    (hq : ∀ i, q i ≤ n) (ho : ∀ i, 2*o i ≤ b.n)
    (hg : g.On D) (c : ∀ j, 0 < j → Change V q o U j) :
    (observations T I s V q g).defect (observations T I s U o g) ≤
      determinantCharge P s c n * D.width := by
  have he := filtration_cost T I hs hn ho hg c le_rfl
  rwa [show (fun a => min (q a) n) = q from funext fun i => min_eq_left (hq i)] at he

#print axioms slot_cost
end ErdosWoods.Comparison.Orders.Jet
