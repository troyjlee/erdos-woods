import OrdersRestorationPrice

/-!
# Restoring a full list of leaf bands

Lists are indexed by arbitrary finite types and may contain repetitions
of both real bands and Galois labels. The individual sector masses are
kept separate.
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

variable {α μ : Type} [Fintype α] [Fintype μ]
  {R Y : α → Raw K b A q} {C E : α → Circuit K b A q} {e H M : ℝ}

structure Mark (K : Type) [Field K] [NumberField K] (α : Type) (s : Shape) where
  packet : α
  leaf : s.Leaf
  label : Gal(K/ℚ)
  band : Band

variable {F : μ → Mark K α s}

def marks (R : α → Raw K b A q) (F : μ → Mark K α s) (t : ℝ) : Test K A :=
  ∑ l, (R (F l).packet).line (F l).leaf (F l).label (F l).band t

def budget (q : Direction η s I) (b : Type) [Fintype b] (F : μ → Mark K α s) (t : ℝ) : ℝ :=
  ∑ l, Fintype.card b * ((q.sector (F l).leaf).mass * (F l).band.len * t)

def Shift (v : FinPlace K) (κ e : ℝ) (r : s.Leaf → 𝓞 K)
    (F : μ → Mark K α s) : Prop := ∀ l,
  κ * (-Real.log (v.abv ((F l).label⁻¹ • r (F l).leaf : 𝓞 K))) ≤ (F l).band.lo*e

omit [Fintype α] in
theorem marks_ub [L.WindowLaws] [Profiles] (he : 0 ≤ e) (hr : ∀ j, r j ≠ 0)
    (hm : Shift v κ e r F) (hy : marks Y F t ≤ T)
    (hd : ∀ {W : World L.series} {w : Signal W X}, W.Sees (T.read L) w →
      ∀ a j i, W.At (up t) (fun k p =>
        (Y a).val j i (w k p) - r j * (R a).val j i (w k p))) :
    ((marks R F t).read L).UB (T.read L)
      (Asymptotic.const L.U (budget q b F e)) := by
  rw [marks,Test.read_sum,budget,map_sum]
  refine (Read.ub_finset_sup (S:=fun _ => T.read L) ?_).mono le_rfl
    (Finset.sup_le fun _ _ => le_rfl)
  intro l _
  apply Raw.line_ub he (hr _) (hm l) _ (fun hw => hd hw _ _)
  exact le_trans (Finset.single_le_sum
    (f:=fun l => (Y (F l).packet).line (F l).leaf (F l).label (F l).band t)
      (fun _ _ => zero_le) (Finset.mem_univ l)) hy

#print axioms marks_ub
end ErdosWoods.Comparison.Orders.Tree
