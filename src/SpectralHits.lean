import SpectralMass

/-!
# Frequency indices for a global trace interval

At a prime p, a sample from [1,p) selects exactly those levels i for
which p^i times the sample lies in the given interval. These finite
index sets are pairwise disjoint. They cover every nonzero main order,
including the endpoints belonging to the interval on the right.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Discount
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith
open ErdosWoods.Comparison.Four.Spectral
open Haar Selected
open scoped Classical

namespace Layout
variable {s : Size} (A : Layout s) {p : Nat.Primes} {u w : ℝ} {i : ℕ}

theorem has_bound : ∃ n : ℕ, A.domain.hi ≤ (2:ℝ)^n := by
  have h : 1 < A.domain.hi := A.start ▸ A.domain.lt
  obtain ⟨n,_,hn⟩ := exists_nat_pow_near h.le (by norm_num : (1:ℝ) < 2)
  exact ⟨n+1,hn.le⟩

def last := A.has_bound.choose

theorem last_le (p : Nat.Primes) : A.domain.hi ≤ (p.val:ℝ)^A.last :=
  A.has_bound.choose_spec.trans
    (pow_le_pow_left₀ (by norm_num) (by exact_mod_cast p.property.two_le) _)

def hits (p : Nat.Primes) (u : ℝ) (I : A.Piece) : Finset ℕ :=
  (range A.last).filter fun i => (p.val:ℝ)^i*u ∈ I.val

theorem hits_iff (hu : 1 ≤ u) (I : A.Piece) :
    i ∈ A.hits p u I ↔ (p.val:ℝ)^i*u ∈ I.val := by
  rw [hits,mem_filter,mem_range]
  refine and_iff_right_of_imp fun h => ?_
  by_contra! hi
  have e := A.cells.under _ I.property h
  exact e.2.not_ge (((A.last_le p).trans
    (pow_le_pow_right₀ (by exact_mod_cast p.property.one_le) hi)).trans
      (le_mul_of_one_le_right (by positivity) hu))

theorem unique {I J : A.Piece} (hi : i ∈ A.hits p u I) (hj : i ∈ A.hits p u J) : I = J := by
  apply Subtype.ext
  by_contra e
  exact Set.disjoint_left.mp (A.cells.apart _ I.property _ J.property e)
    (mem_filter.mp hi).2 (mem_filter.mp hj).2

theorem hit_of_main (hu : 1 ≤ u) (b : Bool) (hm : Haar.multiplicity s p b i u ≠ 0) :
    ∃ I : A.Piece, i ∈ A.hits p u I := by
  have h0 : A.domain.lo ≤ (p.val:ℝ)^i*u := by
    rw [A.start]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by exact_mod_cast p.property.one_le)) hu
  have h1 : (p.val:ℝ)^i*u < A.domain.hi :=
    lt_of_not_ge fun h => hm (order_zero b (A.high.trans h))
  obtain ⟨I,hI,he⟩ := A.cells.cover _ ⟨h0,h1⟩
  exact ⟨⟨I,hI⟩,(A.hits_iff hu _).mpr he⟩

theorem main_hit {I : A.Piece} (hi : i ∈ A.hits p u I) (b : Bool) :
    A.main (b,I) = Haar.multiplicity s p b i u :=
  A.main_at _ (mem_filter.mp hi).2

theorem mark_hit {I : A.Piece} (hi : i ∈ A.hits p u I) (b : Bool) :
    A.mark (b,I) = active s p b i u :=
  A.mark_at _ (mem_filter.mp hi).2

theorem order_sum (hu : 1 ≤ u) (p : Nat.Primes) (b : Bool) (i : ℕ) :
    (∑ I : A.Piece, if i ∈ A.hits p u I then A.main (b,I) else 0) =
      Haar.multiplicity s p b i u := by
  by_cases h : ∃ I : A.Piece, i ∈ A.hits p u I
  · obtain ⟨I,hI⟩ := h
    rw [sum_eq_single_of_mem I (mem_univ _) (fun J _ ne =>
      ite_eq_right (fun hj => ne (A.unique hj hI))),ite_eq_left hI,A.main_hit hI]
  rw [sum_eq_zero (fun I _ => ite_eq_right (fun hi => h ⟨I,hi⟩))]
  exact (by_contra fun hn => h (A.hit_of_main hu b hn)).symm

def panelCuts (p : Nat.Primes) : Finset ℝ :=
  (range A.last).biUnion fun i => (univ : Finset A.Piece).biUnion fun I =>
    {I.val.lo / (p.val:ℝ)^i, I.val.hi / (p.val:ℝ)^i}

theorem hits_const {B : Band} {C : Finset ℝ} (clean : Clean C B)
    (sub : A.panelCuts p ⊆ C) (hu : u ∈ B) (hw : w ∈ B) (I : A.Piece) :
    A.hits p u I = A.hits p w I := by
  apply filter_congr
  intro i hi
  have hp : 0 < (p.val:ℝ)^i := pow_pos (by exact_mod_cast p.property.pos) i
  have h : u ∈ Set.Ico (I.val.lo / (p.val:ℝ)^i) (I.val.hi / (p.val:ℝ)^i) ↔
      w ∈ Set.Ico (I.val.lo / (p.val:ℝ)^i) (I.val.hi / (p.val:ℝ)^i) := by
    apply clean.segment hu hw <;> apply sub <;> apply mem_biUnion.mpr <;>
      exact ⟨i,hi,mem_biUnion.mpr ⟨I,mem_univ _,by simp⟩⟩
  rw [mul_comm _ u,mul_comm _ w]
  simp only [Set.mem_Ico,div_le_iff₀ hp,lt_div_iff₀ hp] at h
  exact h

#print axioms order_sum
#print axioms hits_const
end Layout
end ErdosWoods.Comparison.Orders.Discount
