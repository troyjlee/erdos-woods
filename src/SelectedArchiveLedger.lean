import SelectedArchiveTariff

/-! # The terminal bill on a single batch -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Tree
open NumberField OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open Cone WindowPrice ProbeCalculus Discount Jets Real
open scoped Classical Matrix
variable {K : Type} [Field K] [NumberField K] {X : Type} [Finite X] [Nonempty X]
variable {b : Type} [Fintype b] {A : Env X}
variable {η : ℝ} {s : Shape} {I : Sector} {q : Direction η s I}
variable {κ t u : ℝ} {S T : Test K A} {τ σ : Gal(K/ℚ)} {D B : Band}
open Filter Profile ScaledModel Width
variable {v : FinPlace K} {L : ScaledModel v κ}
  {W : World L.series} {w : Signal W X}
  {j : s.Leaf} {i : b}

namespace Archive
open Finset
variable {α μ : Type} [Fintype μ]

def lines (R : α → Raw K b A q) (F : μ → Mark K α s) (d : Finset μ) (t : ℝ) : Test K A :=
  ∑ i ∈ d, (R (F i).packet).line (F i).leaf (F i).label (F i).band t

omit [Finite X] [Nonempty X] in
lemma split_lines (R : α → Raw K b A q) (F : μ → Mark K α s) (d : Finset μ) (t : ℝ) :
    marks R F t = lines R F d t + lines R F dᶜ t :=
  (sum_add_sum_compl d _).symm

variable [IsGalois ℚ K] [Profiles] [L.WindowLaws]
variable {R : α → Raw K b A q} {F : μ → Mark K α s} {d : Finset μ}
    {r : μ → ℝ}

def Arrived (v : FinPlace K) (κ t : ℝ) (R : α → Raw K b A q) (F : μ → Mark K α s)
    (d : Finset μ) (r : μ → ℝ) : Prop :=
  ∀ i ∈ d, Earns v κ t (lines R F dᶜ t)
    (R (F i).packet) (F i).leaf (F i).label (F i).band (r i)

theorem Arrived.reduce (hr : Arrived v κ t R F d r)
    (hk : 0 < κ) (hu : v.abv (discr K) = 1) (ht : 0 ≤ t) :
    ((marks R F t).read L).UB ((lines R F dᶜ t).read L)
      (Asymptotic.const L.U
        (tariff t (lines R F d t) - I.mass * Fintype.card b * ∑ i ∈ d, r i)) := by
  have h : ∀ i ∈ d, ((R (F i).packet).line (F i).leaf (F i).label (F i).band t |>.read L).UB
      ((lines R F dᶜ t).read L) (Asymptotic.const L.U
        (Fintype.card b * (I.mass * ((F i).band.len * t - r i)))) := by
    intro i hi
    simpa only [q.same_mass] using (hr i hi).price (L:=L) hk hu ht
  have h' := (Read.ub_finset_sup (S:=fun _ => (lines R F dᶜ t).read L) h).mono le_rfl (Finset.sup_le fun _ _ => le_rfl)
  rw [split_lines R F d,Test.read_add,lines,Test.read_sum]
  refine Read.UB.weaken ((h'.sup_right _).mono le_rfl (sup_le le_rfl le_rfl)) ?_
  rw [← map_sum,Asymptotic.const_le,map_sum, Finset.mul_sum,← sum_sub_distrib]
  exact sum_le_sum fun i _ => by rw [tariff_line,q.same_mass]; exact le_of_eq (by ring)

theorem Arrived.far (hr : Arrived v κ t R F d r)
    (hk : 0 < κ) (hu : v.abv (discr K) = 1) (ht : 0 ≤ t) :
    ((marks R F t).read L).UB ⊥
      (Asymptotic.const L.U (budget q b F t - I.mass * Fintype.card b * ∑ i ∈ d, r i)) := by
  have hw : Windows t (lines R F dᶜ t) :=
    (marks_windows (R:=R) (F:=F) (t:=t)).mono (by rw [split_lines R F d]; exact le_add_self)
  rw [←tariff_marks (R:=R) (u:=t),split_lines R F d,map_add,add_sub_right_comm,map_add,
    ←split_lines R F d]
  exact (hr.reduce hk hu ht).trans (hw.afford ht)

#print axioms Arrived.far
end Archive
end ErdosWoods.Comparison.Orders.Tree
