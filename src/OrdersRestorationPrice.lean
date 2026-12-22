import OrdersRestore

/-!
# Uniform loss for restoring the old tops

The price is the top loss times the total marked log length, weighted
by the individual sector masses. All labels and all copies may be read
together in an arbitrary ambient test.
-/


set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Tree
open NumberField OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open Cone WindowPrice ProbeCalculus Discount
open scoped Classical Matrix

variable {K : Type} [Field K] [NumberField K] {X : Type} [Finite X] [Nonempty X]
variable {b : Type} [Fintype b] {A : Env X}
variable {η : ℝ} {s : Shape} {I : Sector} {q : Direction η s I}
variable {κ t u : ℝ} {S T : Test K A} {τ : Gal(K/ℚ)} {D : Band}

open Filter Profile ScaledModel Width
variable {v : FinPlace K} {L : ScaledModel v κ}
  {W : World L.series} {w : Signal W X}
variable {r : s.Leaf → 𝓞 K} {x y : Raw K b A q} {labels : s.Leaf → Finset Gal(K/ℚ)}
  {j : s.Leaf} {i : b}

namespace Raw
variable {e : ℝ} [L.WindowLaws]

theorem cap (L : ScaledModel v κ) [L.WindowLaws] (x : Raw K b A q) (j : s.Leaf)
    (τ : Gal(K/ℚ)) (D : Band) (t : ℝ) (he : 0 ≤ e) :
    ((x.line j τ D t).read L).UB ((x.line j τ D (t-e)).read L)
      (Asymptotic.const L.U (Fintype.card b * ((q.sector j).mass * D.len * e))) := by
  simp only [line,Test.read_sum]
  have h : ∀ i ∈ Finset.univ,
      ((Jet.leaf τ (x.typed j i) D t).read L).UB
        ((Jet.leaf τ (x.typed j i) D (t-e)).read L)
          (Asymptotic.const L.U ((q.sector j).mass * D.len * e)) := by
    intro i _
    rw [Jet.leaf,Jet.leaf,Test.read_win,Test.read_win]
    exact Win.read_ub_top _ _ he (fun _ _ => by linarith)
  simpa only [←map_sum,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
    Read.ub_finset_sup (e:=fun _ => Asymptotic.const L.U ((q.sector j).mass * D.len * e)) h

theorem line_ub [Profiles] (he : 0 ≤ e)
    (hr : r j ≠ 0)
    (hm : κ * (-Real.log (v.abv (τ⁻¹ • r j : 𝓞 K))) ≤ D.lo*e)
    (hy : y.line j τ D t ≤ S)
    (hd : ∀ {W : World L.series} {w : Signal W X}, W.Sees (S.read L) w →
      ∀ i, W.At (up t) (fun a p => y.val j i (w a p) - r j * x.val j i (w a p))) :
    ((x.line j τ D t).read L).UB (S.read L)
      (Asymptotic.const L.U (Fintype.card b * ((q.sector j).mass * D.len * e))) := by
  refine (cap L x j τ D t he).mono le_rfl ?_
  rw [line,Test.read_sum]
  exact Finset.sup_le fun i _ => Read.le_iff.mpr fun _ _ hw =>
    displaced_marker he hr hm hw ((y.one_le _ i).trans hy) (hd hw i)

#print axioms line_ub
end Raw
end ErdosWoods.Comparison.Orders.Tree
