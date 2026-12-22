import SpectralIndex

/-!
# Enumerating absolute requests by interval and automorphism

Repeat every frequency in its own interval the specified number
of times. At the primary orders the enumeration is a permutation of
the actual lifted list. The same definition gives the offset requests
for the common trace.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Radicals
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Jets hiding Slot
open OAI.NumberTheory.Transcendence.Arith
open ErdosWoods.Comparison.Four.Spectral
open ErdosWoods.Comparison.Orders.Symmetric (Pairing Rows rho rho_map)
open Selected Relative Descent Discount
open scoped Classical
variable {q : Ratio} {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
  (r : Radicals q.value E) (v : FinPlace E) {s : Size} (A : Layout s)
  (D : DualPair v.resPrime r.coeff.val.toRingHom)
  {u : ℝ} {i : ℕ} (g : Gal(E/ℚ))

abbrev Weight (A : Layout s) (E : Type) [Field E] [NumberField E] := Gal(E/ℚ) → A.Piece → ℕ

def enumerate (f : Weight A E) (u : ℝ) : List (Jets.Slot v.resPrime E) :=
  (univ : Finset Gal(E/ℚ)).toList.flatMap fun g =>
    (univ : Finset A.Piece).toList.flatMap fun I =>
      (A.hits v.resPrime u I).toList.flatMap fun i => List.replicate (f g I) (location v i g)

theorem locate_eq {i j : ℕ} {g h : Gal(E/ℚ)} :
    location v i g = location v j h ↔ i = j ∧ g = h := by
  refine ⟨location_inj v,?_⟩
  rintro ⟨rfl,rfl⟩
  rfl

theorem enumerate_count (f : Weight A E) (u : ℝ) (i : ℕ) :
    (enumerate v A f u).count (location v i g) =
      ∑ I : A.Piece, if i ∈ A.hits v.resPrime u I then f g I else 0 := by
  unfold enumerate
  simp only [List.count_flatMap,Function.comp_def,Finset.sum_map_toList,
    List.count_replicate,beq_iff_eq,locate_eq]
  rw [sum_eq_single_of_mem g (mem_univ _) (by intro h _ hn; simp [hn])]
  simp [sum_ite_eq']

theorem enumerate_at (f : Weight A E) {I : A.Piece} (hi : i ∈ A.hits v.resPrime u I) :
    (enumerate v A f u).count (location v i g) = f g I := by
  rw [enumerate_count,sum_eq_single_of_mem I (mem_univ _) (fun J _ ne =>
    ite_eq_right (fun hj => ne (A.unique hj hi))),ite_eq_left hi]

theorem enumerate_index (f : Weight A E) (u : ℝ) {k} (hk : k ∈ enumerate v A f u) :
    k.1 < A.last := by
  obtain ⟨g,_,h⟩ := List.mem_flatMap.mp hk
  obtain ⟨I,_,h⟩ := List.mem_flatMap.mp h
  obtain ⟨i,hi,h⟩ := List.mem_flatMap.mp h
  rw [(List.mem_replicate.mp h).2]
  exact mem_range.mp (mem_filter.mp (mem_toList.mp hi)).1

private theorem map_flat_sum {B C : Type} (h : B → List C) (S : Finset B) (f : C → ℝ) :
    ((S.toList.flatMap h).map f).sum = ∑ i ∈ S, ((h i).map f).sum := by
  rw [← Finset.sum_map_toList]
  generalize S.toList = L
  induction L with
  | nil => rfl
  | cons i L ih => simp only [List.flatMap_cons,List.map_append,List.sum_append,
      ih,List.map_cons,List.sum_cons]

theorem enumerate_sum (f : Weight A E) (u : ℝ) (h : Jets.Slot v.resPrime E → ℝ) :
    ((enumerate v A f u).map h).sum =
      ∑ g, ∑ I : A.Piece, ∑ i ∈ A.hits v.resPrime u I, (f g I:ℝ) * h (location v i g) := by
  unfold enumerate
  simp only [map_flat_sum,List.map_replicate,List.sum_replicate,nsmul_eq_mul]

def primaries : Weight A E := fun g I => A.main (r.cellLabel A g I)
def offsets (t : A.Piece → ℕ) (n : ℕ) : Weight A E :=
  fun g I => A.offset t n (r.cellLabel A g I)

variable {y : ℕ} {j : Row} (R : Radicals (Row.ratio y j).value E)
theorem request_perm (hu : 1 ≤ u) :
    (R.requests v s u).Perm (enumerate v A (R.primaries A) u) := by
  rw [List.perm_iff_count]
  intro k
  obtain ⟨i,g,rfl⟩ := location_surj v k
  rw [R.count_location v g s hu,enumerate_count]
  exact (A.order_sum hu v.resPrime (R.col g) i).symm

#print axioms request_perm
end ErdosWoods.Comparison.Orders.Radicals
