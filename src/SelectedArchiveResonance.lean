import SelectedArchivePast

/-! # Certifying the cost of every old mark against a single current test -/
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

/-- One current label pays the reciprocal mass of a visible old subband. -/
def Hit (v : FinPlace K) (κ t : ℝ) (S : Test K A) (z : Raw K b A q)
    (j : s.Leaf) (σ : Gal(K/ℚ)) (D : Band) : Prop :=
  ∃ τ B, twist v τ = σ ∧ z.line j τ B t ≤ S ∧
    (∀ w ∈ D, w / v.resPrime.val ∈ B) ∧ (∀ w ∈ D, κ*log v.resPrime.val / w ≤ t)

/-- The interval subdivision is only local to this charge. -/
def Earns (v : FinPlace K) (κ t : ℝ) (S : Test K A) (z : Raw K b A q)
    (j : s.Leaf) (σ : Gal(K/ℚ)) (D : Band) (r : ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (G : ι → Band) (f : ι → ℝ),
    Nonempty ι ∧ (∀ w ∈ D, ∃ i, w ∈ G i) ∧
    (∑ i, (G i).len) = D.len ∧
    (∀ i, f i = 0 ∨ (f i = κ*log v.resPrime.val*(G i).width ∧ Hit v κ t S z j σ (G i))) ∧
    r ≤ ∑ i, f i

omit [Finite X] [Nonempty X] in
theorem earns_zero (v : FinPlace K) (κ t : ℝ) (S : Test K A) (z : Raw K b A q)
    (j : s.Leaf) (σ : Gal(K/ℚ)) (D : Band) : Earns v κ t S z j σ D 0 := by
  exact ⟨Unit, inferInstance, fun _ => D, fun _ => 0, inferInstance, fun _ h => ⟨(),h⟩,
    by simp, fun _ => Or.inl rfl, by simp⟩

variable [IsGalois ℚ K] [Profiles] [L.WindowLaws] {z : Raw K b A q} {r : ℝ}

theorem Earns.price (h : Earns v κ t S z j σ D r) (hk : 0 < κ)
    (hu : v.abv (discr K) = 1) (ht : 0 ≤ t) :
    ((z.line j σ D t).read L).UB (S.read L)
      (Asymptotic.const L.U (Fintype.card b * ((q.sector j).mass * (D.len * t - r)))) := by
  rw [Raw.line,Test.read_sum]
  let a := (q.sector j).mass * (D.len * t - r)
  rw [←card_univ,←nsmul_eq_mul,←sum_const, map_sum]
  refine (Read.ub_finset_sup (S:=fun _ => S.read L) ?_).mono le_rfl
    (Finset.sup_le fun _ _ => le_rfl)
  intro i _
  obtain ⟨ι,F,G,f,hne,hc,hl,hm,hf⟩ := h
  refine (cut_old (z.typed j i) G univ f univ_nonempty
    (fun w hw => (hc w hw).imp fun _ hi => ⟨mem_univ _,hi⟩) hl ?_).weaken
      (Asymptotic.const_le.mpr (mul_le_mul_of_nonneg_left
        (sub_le_sub_left hf _) (q.sector j).mass_pos.le))
  intro k _
  rcases hm k with he|⟨he,τ,B,hτ,hs,hb,hd⟩
  · rw [he]
    exact no_discount _ ht
  rw [he]
  exact old_discount _ hk hu ht hb hd hτ ((z.one_le _ i).trans hs)

#print axioms Earns.price
end Archive
end ErdosWoods.Comparison.Orders.Tree
