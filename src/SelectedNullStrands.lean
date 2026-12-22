import SelectedNullSpectrum

/-!
# Enumerating orders dependent on the sign of i
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Radicals
open NumberField Finset OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith.Local (norm_p_lt_one)
open scoped Classical
open Descent Real
open ErdosWoods.Comparison.Orders.Symmetric (contact)
open Null (Mode)
variable {p : Nat.Primes} {E : Type} [Field E] [NumberField E] {t : ℚ}

open OAI.NumberTheory.Transcendence.Arith
open Selected Discount
variable [IsGalois ℚ E] (r : Radicals t E) (v : FinPlace E) (P : Prism v.resPrime E)
open ErdosWoods.Comparison.Four.Spectral (Size)
open ErdosWoods.Comparison.Orders.Symmetric (cross interaction prior)
variable {s : Size} (A : Layout s) (w : Bool → A.Piece → ℕ)


def strands : Weight A E := fun g => w (r.shade g)

def profileAt (z : ℝ) (b : Bool) : ℝ := (A.step (w b) z : ℕ)

def stripe (k : Mode) (I : A.Piece) : ℝ := component k fun b => (w b I : ℝ)

theorem stripe_step (k : Mode) (z : ℝ) :
    component k (profileAt A w z) = A.step (stripe A w k) z := by
  by_cases hz : z ∈ A.domain
  · obtain ⟨I,hI,hzI⟩ := A.cells.cover z hz
    let J : A.Piece := ⟨I,hI⟩
    simp only [component,profileAt,Layout.step_here A _ (I:=J) hzI]
    rfl
  have he {R : Type} [AddCommMonoid R] (g : A.Piece → R) : A.step g z = 0 :=
    sum_eq_zero fun I _ => ite_eq_right fun hi => hz (A.cells.under _ I.property hi)
  simp only [component,profileAt,he,Nat.cast_zero,mul_zero,add_zero,zero_div]

def coloredBatch (u : ℝ) (i : ℕ) : List (Slot v.resPrime E) :=
  (univ : Finset Gal(E/ℚ)).toList.flatMap fun g =>
    List.replicate (A.step (r.strands A w g) ((v.resPrime.val:ℝ)^i*u)) (location v i g)

theorem colored_count (u : ℝ) (i k : ℕ) (g : Gal(E/ℚ)) :
    (r.coloredBatch v A w u k).count (location v i g) =
      if k = i then A.step (r.strands A w g) ((v.resPrime.val:ℝ)^k*u) else 0 := by
  unfold coloredBatch
  simp only [List.count_flatMap,Function.comp_def,Finset.sum_map_toList,
    List.count_replicate,beq_iff_eq,locate_eq]
  rw [sum_eq_single_of_mem g (mem_univ _) (by intro h _ hn; simp [hn])]
  simp

theorem colored_nil {u : ℝ} (hu : 1 ≤ u) (i : ℕ) (hi : A.last ≤ i) :
    r.coloredBatch v A w u i = [] := by
  simp [coloredBatch,A.step_end _ hu hi]

theorem strands_perm {u : ℝ} (hu : 1 ≤ u) :
    (enumerate v A (r.strands A w) u).Perm (Haar.batches A.last (r.coloredBatch v A w u)) := by
  rw [List.perm_iff_count]
  intro j
  obtain ⟨i,g,rfl⟩ := location_surj v j
  rw [enumerate_count,← A.step_hits _ hu,Haar.batches_count]
  simp only [r.colored_count,sum_ite_eq',mem_range]
  split
  · rfl
  next h => exact A.step_end _ hu (not_lt.mp h)

theorem colored_sum (u : ℝ) (i : ℕ) (f : Slot v.resPrime E → ℝ) :
    ((r.coloredBatch v A w u i).map f).sum =
      ∑ g, profileAt A w ((v.resPrime.val:ℝ)^i*u) (r.shade g) * f (location v i g) := by
  rw [coloredBatch,List.map_flatMap,List.flatMap_def,List.sum_flatten,List.map_map,
    Finset.sum_map_toList]
  simp only [Function.comp_apply,List.map_replicate,List.sum_replicate,nsmul_eq_mul]
  rfl

theorem colored_cross (u : ℝ) (i k : ℕ) :
    cross P (r.coloredBatch v A w u i) (r.coloredBatch v A w u k) =
      r.levelPair v P i k (profileAt A w ((v.resPrime.val:ℝ)^i*u))
        (profileAt A w ((v.resPrime.val:ℝ)^k*u)) := by
  rw [cross,r.colored_sum]
  simp_rw [prior_sum,r.colored_sum,mul_sum]
  rfl

#print axioms strands_perm
#print axioms colored_cross
end ErdosWoods.Comparison.Orders.Radicals
