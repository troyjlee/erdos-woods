import SelectedArchiveDividend
import SpectralBatchPrior

/-! # Nominal capacities and exact readings of an integral marker sublist -/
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

def tariff (t : ℝ) : Test K A →+ ℝ :=
  Multiset.sumAddMonoidHom.comp <| Multiset.mapAddMonoidHom fun a =>
    match a.1 with
    | .tap _ => 0
    | .win f D => f.cut.J.mass * D.len * t

omit [NumberField K] [Finite X] [Nonempty X] in
@[simp] lemma tariff_win (t h : ℝ) (f : Win K A) (D : Band) :
    tariff t (Test.win f D h) = f.cut.J.mass * D.len * t := by
  simp [tariff,Test.win,Test.run]

def Windows (t : ℝ) (S : Test K A) :=
  ∀ c h, (c,h) ∈ S → ∃ (w : Win K A) (D : Band), c = .win w D ∧ w.d = 1 ∧ h = t

variable {α μ : Type} {R : α → Raw K b A q} {F : μ → Mark K α s}

omit [NumberField K] [Finite X] [Nonempty X] in
lemma Windows.mono (h : Windows t S) (h' : T ≤ S) : Windows t T :=
  fun c r he => h c r (Multiset.mem_of_le h' he)

omit [NumberField K] [Finite X] [Nonempty X] in
lemma Windows.sum {d : Finset μ} {f : μ → Test K A}
    (h : ∀ i ∈ d, Windows t (f i)) : Windows t (∑ i ∈ d, f i) := by
  induction d using Finset.induction with
  | empty => simp [Windows]
  | insert i d hi ih =>
    intro c r hc
    rw [sum_insert hi, Multiset.mem_add] at hc
    exact hc.elim (h i (mem_insert_self ..) c r)
      (ih (fun j hj => h j (mem_insert_of_mem hj)) c r)

omit [Finite X] [Nonempty X] in
lemma marks_windows [Fintype μ] : Windows t (marks R F t) := by
  refine Windows.sum fun i _ => Windows.sum fun k _ => ?_
  intro c h hc
  rw [Jet.leaf,Test.win,Test.run,Multiset.mem_singleton] at hc
  exact ⟨_,_,(Prod.mk.inj hc).1,rfl,(Prod.mk.inj hc).2⟩

omit [Finite X] [Nonempty X] in
lemma tariff_line (z : Raw K b A q) (j : s.Leaf) (σ : Gal(K/ℚ)) (D : Band) (t h : ℝ) :
    tariff t (z.line j σ D h) = Fintype.card b * ((q.sector j).mass * D.len * t) := by
  simp only [Raw.line,Jet.leaf,map_sum,tariff_win,Win.marker,Cut.full,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

omit [Finite X] [Nonempty X] in
lemma tariff_marks [Fintype μ] :
    tariff t (marks R F u) = budget q b F t := by
  simp only [marks,map_sum,tariff_line,budget]

variable [L.WindowLaws]

lemma Windows.afford (hs : Windows t S) (ht : 0 ≤ t) :
    (S.read L).UB ⊥ (Asymptotic.const L.U (tariff t S)) := by
  induction S using Test.induct2 with
  | zero => simp only [Test.read_zero,map_zero]; exact Read.ub_refl _
  | tap x h =>
    obtain ⟨_,_,h',_⟩ := hs (.tap x) h (Multiset.mem_singleton_self _)
    contradiction
  | win w D h =>
    obtain ⟨_,_,e,he,rfl⟩ := hs (.win w D) h (Multiset.mem_singleton_self _)
    cases e
    rw [tariff_win,Test.read_win,Win.slope_one he]
    simpa only [zero_mul,add_zero,←mul_assoc] using w.read_ub_bot L (D:=D) ht (le_refl 0)
  | add S T ih jh =>
    rw [map_add,map_add,Test.read_add]
    simpa only [sup_bot_eq] using (ih (hs.mono le_self_add)).sup (jh (hs.mono le_add_self))

lemma extend {U : Discount.Local L A} {a : ℝ}
    (hs : Windows t S) (ht : 0 ≤ t) (hst : T ≤ S)
    (hf : (T.read L).UB U (Asymptotic.const L.U (tariff t T - a))) :
    (S.read L).UB U (Asymptotic.const L.U (tariff t S - a)) := by
  obtain ⟨V,rfl⟩ := exists_add_of_le hst
  rw [map_add,add_sub_right_comm,map_add,Test.read_add]
  simpa only [sup_bot_eq] using hf.sup ((hs.mono le_add_self).afford ht)

#print axioms extend
end Archive
end ErdosWoods.Comparison.Orders.Tree
