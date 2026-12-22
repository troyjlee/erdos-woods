import OrdersBook

/-! # The old marker costs under arbitrary frequency translations -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Tree
open NumberField OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open Cone WindowPrice ProbeCalculus Discount Real
open scoped Classical Matrix

variable {K : Type} [Field K] [NumberField K] {X : Type} [Finite X] [Nonempty X]
variable {b : Type} [Fintype b] {A : Env X}
variable {η : ℝ} {s : Shape} {I : Sector} {q : Direction η s I}
variable {κ t u : ℝ} {v : FinPlace K} {τ : Gal(K/ℚ)} {D : ℕ}
variable {α μ ν χ : Type} [Fintype α] [Fintype μ] [Fintype ν]
variable {Y Z : Type} [Finite Y] [Nonempty Y] [Finite Z] [Nonempty Z]
  {E : Env Y} {F : Env Z}
open Schedule

variable {P : Operation K D s χ} {L R : Steps K D s χ}
variable {r : Type} [Fintype r] {β : Module.Basis r ℤ (𝓞 K)}

namespace Book
variable (B : Book α χ) (S : Cells K s χ) (w : χ → ℝ)
  {ε : ℝ} (he : 0 ≤ ε)


def neutral (z : χ) := Circuit.markerBand (S.band z) (S.leaf z) he

theorem translated (z : χ) : S.physical w he z =
    (neutral S he z).scale (exp (w z)) (exp_pos _) := by
  ext <;> simp only [Cells.physical,Circuit.markerBand,pad,neutral,Band.lo_scale,
    Band.hi_scale] <;> ring

def padded := B.length S + Fintype.card B.Index * (2*ε)

omit [Fintype α] in
theorem budget_eq (q : Direction η s I) (d : ℝ) :
    budget q b (B.family S w he) d =
      Fintype.card b * (I.mass * d * B.padded S (ε:=ε)) := by
  simp only [budget,family,q.same_mass,S.physical_len,padded,length]
  rw [← Finset.mul_sum]
  congr 1
  have h : (∑ i, ((S.band (B.spot i)).len + 2*ε)) =
      (∑ i, (S.band (B.spot i)).len) + Fintype.card B.Index * (2*ε) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← h, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

omit [Nonempty X] in
theorem line_fee (x : Raw K b A q) (j : s.Leaf) (τ : Gal(K/ℚ))
    (d : Band) {a : ℝ} (ha : 0 < a) (t : ℝ) :
    (x.line j τ (d.scale a ha) t).fee = (x.line j τ d t).fee / a := by
  simp only [Raw.line,Jet.leaf,map_sum,Test.win,Test.fee_run,Cmd.fee,Band.width_scale,
    Band.lo_scale,Band.hi_scale,mul_div_mul_left _ _ ha.ne',Finset.sum_div]
  exact Finset.sum_congr rfl fun _ _ => by ring

def cellFee (R : α → Raw K b A q) (t : ℝ) (i : B.Index) :=
  ((R (B.entry i).1).line (S.leaf (B.spot i)) (S.label (B.spot i))
    (neutral S he (B.spot i)) t).fee

omit [Nonempty X] [Fintype α] in
theorem fee_eq (R : α → Raw K b A q) (t : ℝ) :
    (marks R (B.family S w he) t).fee =
      ∑ i, B.cellFee S he R t i / exp (w (B.spot i)) := by
  simp only [marks,family,map_sum,cellFee,translated,line_fee]

#print axioms fee_eq
end Book
end ErdosWoods.Comparison.Orders.Tree
