import OrdersRowArithmetic

/-!
# Cost of scaling a single jet layer

Even when the order is large, adjoining one extra layer behind a
nonzero multiplier costs only one copy of its valuation.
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

theorem layer_loss (hs : s.1 ≤ b.shifts) (hj : 2*(j+1) ≤ b.n)
    (hg : g.On D) {c : P.R} (hc : P.ev s c ≠ 0) :
    (T.jet I s (j+1) g).defect
        (T.jet I s j g ⊔ T.C.star c (T.jet I s (j+1) g)) ≤ P.w s c * D.width := by
  have hl : T.jet I s j g ⊔ T.C.star c (T.jet I s (j+1) g) ≤ T.jet I s (j+1) g :=
    sup_le (depth_mono T I hs hj (by omega) g) (T.C.star_le (T.stable_jet I _ _ _) _)
  have hk : T.C.ker (P.eta s ^ j) (T.F I g) ≤
      T.jet I s j g ⊔ T.C.star c (T.jet I s (j+1) g) :=
    (kernel T I hs (by omega : 2*j ≤ b.n) g).symm.le.trans le_sup_left
  rw [defect_of_ge hl, cap T I hs hj, ← T.C.cap_add (P.eta s ^ j),
    T.C.ker_interval hk (hl.trans (T.jet_le I _ _ g)), ← kernel T I hs (by omega : 2*j ≤ b.n),
    cap T I hs (by omega : 2*j ≤ b.n), Coeff.star_sup, kill T I hs (by omega : 2*j ≤ b.n),
    bot_sup_eq, Coeff.star_swap, reduce_top T I s (by omega), T.one_scalar I hs hc,
    T.cap_one I hs]
  push_cast
  linarith only [Strip.area_sub_tilt_le hg (P.w_nonneg s c)]

theorem read_cost (hs : s.1 ≤ b.shifts) (hj : 2*(j+1) ≤ b.n)
    (hg : g.On D) {c : P.R} (hc : P.ev s c ≠ 0)
    {x : r → P.R} (hx : read T I s j x g ≤ Q)
    (hm : read T I s (j+1) (c • x) g ≤ Q) :
    (read T I s (j+1) x g).defect Q ≤ P.w s c * D.width := by
  rw [read_smul] at hm
  refine le_trans ?_ ((defect_pull_le (row T.C x) _ _).trans (layer_loss T I hs hj hg hc))
  rw [pull_sup]
  exact defect_mono le_rfl (sup_le hx hm)

#print axioms read_cost
end ErdosWoods.Comparison.Orders.Jet
