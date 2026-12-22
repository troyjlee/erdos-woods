import SpectralLevels

/-!
# The scalar step function of a common trace

The support and half-open endpoint convention agree with the
frequency sets used by the arithmetic panels. The multiplicity at
a fixed level does not depend on the automorphism.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Discount.Layout
open NumberField Finset Real OAI.NumberTheory.Beal
open ErdosWoods.Comparison.Four.Spectral
open Haar
open scoped Classical
variable {s : Size} (A : Layout s) (t : A.Piece → ℕ)
  {p : Nat.Primes} {u : ℝ} {i : ℕ}

def step {R : Type} [AddCommMonoid R] (f : A.Piece → R) (z : ℝ) :=
  ∑ I : A.Piece, if z ∈ I.val then f I else 0

theorem step_here {R : Type} [AddCommMonoid R] (f : A.Piece → R) {I : A.Piece}
    (hu : u ∈ I.val) : A.step f u = f I := by
  refine (sum_eq_single_of_mem I (mem_univ _) (fun J _ ne => ?_)).trans (ite_eq_left hu)
  exact ite_eq_right (fun hj => Set.disjoint_left.mp
    (A.cells.apart _ J.property _ I.property (fun e => ne (Subtype.ext e))) hj hu)

theorem step_zero {R : Type} [AddCommMonoid R] (f : A.Piece → R) (hu : A.domain.hi ≤ u) :
    A.step f u = 0 :=
  sum_eq_zero fun I _ => ite_eq_right fun hi =>
    (A.cells.under _ I.property hi).2.not_ge hu

theorem step_end {R : Type} [AddCommMonoid R] (f : A.Piece → R)
    (hu : 1 ≤ u) (hi : A.last ≤ i) : A.step f ((p.val:ℝ)^i*u) = 0 := by
  exact A.step_zero f (((A.last_le p).trans
    (pow_le_pow_right₀ (by exact_mod_cast p.prop.one_le) hi)).trans
    (le_mul_of_one_le_right (by positivity) hu))

theorem step_hits {R : Type} [AddCommMonoid R] (f : A.Piece → R) (hu : 1 ≤ u) :
    A.step f ((p.val:ℝ)^i*u) = ∑ I : A.Piece, if i ∈ A.hits p u I then f I else 0 := by
  simp only [step,A.hits_iff hu]

theorem step_cast (z : ℝ) :
    ((A.step t z:ℕ):ℝ) = A.step (fun I => (t I:ℝ)) z := by
  simp [step]

theorem step_const {B : Band} {C : Finset ℝ} (clean : Clean C B) (sub : A.panelCuts p ⊆ C)
    {x y : ℝ} (hx : x ∈ B) (hy : y ∈ B) (hx1 : 1 ≤ x) (hy1 : 1 ≤ y)
    {R : Type} [AddCommMonoid R] (f : A.Piece → R) (i : ℕ) :
    A.step f ((p.val:ℝ)^i*x) = A.step f ((p.val:ℝ)^i*y) := by
  rw [A.step_hits f hx1,A.step_hits f hy1]
  simp only [A.hits_const clean sub hx hy]

end ErdosWoods.Comparison.Orders.Discount.Layout
namespace ErdosWoods.Comparison.Orders.Radicals
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Jets hiding Slot
open OAI.NumberTheory.Transcendence.Arith
open ErdosWoods.Comparison.Four.Spectral
open ErdosWoods.Comparison.Orders.Symmetric (Pairing Rows rho rho_map)
open Selected Relative Descent Discount
open scoped Classical
variable {y : ℕ} {j : Row} {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
  (r : Radicals (Row.ratio y j).value E) (v : FinPlace E) {s : Size} (A : Layout s)
  (D : DualPair v.resPrime r.coeff.val.toRingHom)
  (t : A.Piece → ℕ) (n : ℕ) {C : Finset ℝ} (Y : Haar.Division (Haar.base v.resPrime) C)
  {u : ℝ} {i k : ℕ} (g : Gal(E/ℚ))
open ErdosWoods.Comparison.Orders.Symmetric (contact contact_comm interaction cross prior)


def batch (u : ℝ) (i : ℕ) : List (Jets.Slot v.resPrime E) :=
  (univ : Finset Gal(E/ℚ)).toList.flatMap fun g =>
    List.replicate (A.step t ((v.resPrime.val:ℝ)^i*u)) (location v i g)

theorem batch_count (u : ℝ) (i k : ℕ) :
    (batch v A t u k).count (location v i g) =
      if k = i then A.step t ((v.resPrime.val:ℝ)^k*u) else 0 := by
  unfold batch
  simp only [List.count_flatMap,Function.comp_def,Finset.sum_map_toList,
    List.count_replicate,beq_iff_eq,locate_eq]
  rw [sum_eq_single_of_mem g (mem_univ _) (by intro h _ hn; simp [hn])]
  simp

theorem batch_nil (hu : 1 ≤ u) (i : ℕ) (hi : A.last ≤ i) : batch v A t u i = [] := by
  simp [batch,A.step_end t hu hi]

theorem trace_perm (hu : 1 ≤ u) :
    (traces v A t u).Perm (Haar.batches A.last (batch v A t u)) := by
  rw [List.perm_iff_count]
  intro j
  obtain ⟨i,g,rfl⟩ := location_surj v j
  rw [traces,enumerate_count,← A.step_hits t hu,Haar.batches_count]
  simp only [batch_count,sum_ite_eq',mem_range]
  split
  · rfl
  next h => exact A.step_end _ hu (not_lt.mp h)

#print axioms trace_perm
end ErdosWoods.Comparison.Orders.Radicals
