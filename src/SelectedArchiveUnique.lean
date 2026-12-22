import SpectralBatchSetup
import OrdersMarkerLine
/-! # A legal track lists each selected marker exactly once -/
set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Tree
open NumberField Finset Real OAI.NumberTheory.Beal
open scoped Classical
open Schedule
namespace Book

variable {K : Type} [Field K] [NumberField K] {D : ℕ} {s : Shape}
    {α χ : Type} [Fintype α] {L : Steps K D s χ}
    {A : Cells K s χ} {B : Book α χ}

theorem distinct_run (h : B.Before A L) (ho : L.Pairwise A.before)
    (hb : Function.Injective B.entry) : Function.Injective (run L B).entry := by
  induction L generalizing B with
  | nil => exact hb
  | cons P L ih =>
    obtain ⟨h₀,h₁⟩ := List.pairwise_cons.mp ho
    refine ih (before_tail _ _ h h₀) h₁ ?_
    have hne (i : B.Index) (a : α) (x : P.cells) : B.entry i ≠ (a,(x:χ)) := by
      intro he
      have ht := h i P (by simp) _ x.property
      rw [spot,he] at ht
      exact (lt_irrefl _ ht)
    rintro (i | ⟨a,x⟩) (j | ⟨b,y⟩) he
    · exact congrArg Sum.inl (hb he)
    · exact (hne _ _ _ he).elim
    · exact (hne _ _ _ he.symm).elim
    · have h' : (a,(x:χ)) = (b,(y:χ)) := he
      exact congrArg Sum.inr (Prod.ext (Prod.mk.inj h').1 (Subtype.ext (Prod.mk.inj h').2))

theorem distinct_join (U : α → Book Unit χ)
    (h : ∀ i, Function.Injective (U i).entry) : Function.Injective (join U).entry := by
  rintro ⟨i,u⟩ ⟨j,v⟩ hv
  have he : (i,((U i).entry u).2) = (j,((U j).entry v).2) := hv
  obtain rfl := (Prod.mk.inj he).1
  exact congrArg (Sigma.mk i) (h _ (Prod.ext (Subsingleton.elim ..) (Prod.mk.inj he).2))

theorem sum_entry {M : Type} [AddCommMonoid M] (h : Function.Injective B.entry)
    (f : α → χ → M) {R : α → Finset χ}
    (hr : ∀ a x, B.Has a x ↔ x ∈ R a) :
    B.collect f = ∑ a, ∑ x ∈ R a, f a x := by
  rw [sum_sigma',collect]
  refine sum_bij (fun i _ => ⟨(B.entry i).1,(B.entry i).2⟩) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro i _
    exact mem_sigma.mpr ⟨mem_univ _,(hr _ _).mp ⟨i,rfl⟩⟩
  · intro i _ j _ he
    exact h (congrArg (fun k : Σ _ : α, χ => (k.1,k.2)) he)
  · rintro ⟨a,x⟩ hx
    obtain ⟨i,hi⟩ := (hr a x).mpr (mem_sigma.mp hx).2
    exact ⟨i,mem_univ _,by simp only [hi]⟩

end Book
end ErdosWoods.Comparison.Orders.Tree
