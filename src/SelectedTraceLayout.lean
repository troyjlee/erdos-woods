import SpectralCarry
import SelectedTraceEnergy

/-!
# The archimedean trace on a refined frequency partition

For step functions, a sum of endpoint differences depends only on their
values on the half-open intervals, even when the primitive is discontinuous.
Apply this in both variables to the kernel in reciprocal frequency.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders
open Finset Real OAI.NumberTheory.Beal
open ErdosWoods.Comparison.Four.Spectral
open scoped Classical

namespace Trace

/-- Interpolate prescribed endpoint values by a sum of left steps. -/
theorem interpolate (S : Finset ℝ) (f : ℝ → ℝ) :
    ∃ u : ℝ → ℝ, ∀ x ∈ S, f x = ∑ y ∈ S, if x ≤ y then u y else 0 := by
  induction S using Finset.induction_on_min with
  | empty => exact ⟨f, by simp⟩
  | insert a S ha ih =>
    obtain ⟨u,hu⟩ := ih
    have h : a ∉ S := fun he => lt_irrefl a (ha a he)
    let v (y : ℝ) := if y = a then f a - ∑ z ∈ S, u z else u y
    have hv (y : ℝ) (hy : y ∈ S) : v y = u y := ite_eq_right (ha y hy).ne'
    refine ⟨v, fun x hx => ?_⟩
    rw [sum_insert h]
    rcases mem_insert.mp hx with rfl | hx
    · rw [ite_eq_left le_rfl, show v x = _ from ite_eq_left rfl]
      have hs : (∑ y ∈ S, if x ≤ y then v y else 0) = ∑ z ∈ S, u z :=
        sum_congr rfl fun y hy => (ite_eq_left (ha y hy).le).trans (hv y hy)
      rw [hs,sub_add_cancel]
    · rw [ite_eq_right (ha x hx).not_ge,zero_add,hu x hx]
      exact sum_congr rfl fun y hy => by rw [hv y hy]

theorem span_sum {ι : Type} (J : Finset ι) (a b t : ι → ℝ)
    {S : Finset ℝ} {f u : ℝ → ℝ}
    (hf : ∀ x ∈ S, f x = ∑ y ∈ S, if x ≤ y then u y else 0)
    (ha : ∀ i ∈ J, a i ∈ S) (hb : ∀ i ∈ J, b i ∈ S) (hab : ∀ i ∈ J, a i < b i) :
    (∑ i ∈ J, t i * (f (a i) - f (b i))) =
      ∑ y ∈ S, u y * ∑ i ∈ J, if y ∈ Set.Ico (a i) (b i) then t i else 0 := by
  simp only [mul_sum]
  rw [sum_comm (s := S)]
  refine sum_congr rfl fun i hi => ?_
  rw [hf _ (ha i hi), hf _ (hb i hi), ← sum_sub_distrib, mul_sum]
  refine sum_congr rfl fun y hy => ?_
  have h := hab i hi
  simp only [Set.mem_Ico]
  split_ifs <;> grind

theorem unit_hits {M : ℕ} {z : ℝ} (hz : (1:ℝ) ≤ z) (hz' : z < ↑(M+1:ℕ))
    (g : ℕ → ℝ) :
    (∑ i ∈ range M, if z ∈ Set.Ico (↑(i+1:ℕ):ℝ) ↑(i+1+1:ℕ) then g (i+1) else 0) =
      g ⌊z⌋₊ := by
  have h0 : 0 ≤ z := zero_le_one.trans hz
  have h1 : 1 ≤ ⌊z⌋₊ := Nat.le_floor (by simpa using hz)
  have h2 := (Nat.floor_lt h0).mpr hz'
  have h (i : ℕ) :
      z ∈ Set.Ico (↑(i+1:ℕ):ℝ) ↑(i+1+1:ℕ) ↔ ⌊z⌋₊ = i+1 := by
    rw [Nat.floor_eq_iff h0,Set.mem_Ico,Nat.cast_add_one (i+1)]
  rw [sum_eq_single_of_mem (⌊z⌋₊-1) (mem_range.mpr (by omega))]
  · rw [ite_eq_left ((h _).mpr (by omega)), Nat.sub_add_cancel h1]
  · intro i _ hi
    exact ite_eq_right (mt (h i).mp (by omega))

end Trace

namespace Discount.Layout

variable {s : Size} (A : Layout s) (t : A.Piece → ℕ)

/-- The gamma term for this multiplicity function, using reciprocal endpoints. -/
def arch : ℝ :=
  ∑ I : A.Piece, ∑ J : A.Piece, (t I:ℝ) * t J *
    Trace.rect Trace.kernel (1/I.val.hi) (1/I.val.lo) (1/J.val.hi) (1/J.val.lo)

variable {A t} {H N : ℕ}

private theorem Carries.unit_sum (h : A.Carries t H N) (z : ℝ) :
    (∑ I : A.Piece, if z ∈ Set.Ico I.val.lo I.val.hi then (t I:ℝ) else 0) =
      ∑ i ∈ range (H*N), if z ∈ Set.Ico (↑(i+1:ℕ):ℝ) ↑(i+1+1:ℕ)
        then Trace.carry H (i+1) else 0 := by
  by_cases hz : z ∈ A.domain
  · have hz' := hz
    rw [Band.mem_iff,A.start,h.1] at hz'
    rw [Trace.unit_hits hz'.1 hz'.2]
    simpa only [step,Band.mem_iff,Set.mem_Ico] using (A.step_cast t z).symm.trans (h.2 z hz)
  have hl : (∑ I : A.Piece, if z ∈ Set.Ico I.val.lo I.val.hi then (t I:ℝ) else 0) = 0 :=
    sum_eq_zero fun I _ => ite_eq_right (fun hi => hz (A.cells.under _ I.property hi))
  rw [hl]
  symm
  refine sum_eq_zero fun i hi => ite_eq_right fun he => hz ?_
  rw [Band.mem_iff,A.start,h.1]
  exact ⟨le_trans (by exact_mod_cast Nat.succ_pos i) he.1,
    lt_of_lt_of_le he.2 (by exact_mod_cast Nat.succ_le_succ (mem_range.mp hi))⟩

/-- Arbitrary endpoint differences are unchanged by the auxiliary cuts. -/
theorem Carries.span (h : A.Carries t H N) (f : ℝ → ℝ) :
    (∑ I : A.Piece, (t I:ℝ) * (f I.val.lo - f I.val.hi)) =
      Trace.rows (H*N) fun n => Trace.carry H n * (f n - f (n+1:ℕ)) := by
  let S := (univ.image fun I : A.Piece => I.val.lo) ∪
    (univ.image fun I : A.Piece => I.val.hi) ∪
    ((range (H*N+2)).image fun i : ℕ => (i:ℝ))
  obtain ⟨u,hu⟩ := Trace.interpolate S f
  rw [Trace.span_sum univ (fun I : A.Piece => I.val.lo) (fun I => I.val.hi) (fun I => ↑(t I))
    hu (fun I hI => mem_union_left _ (mem_union_left _ (mem_image_of_mem _ hI)))
      (fun I hI => mem_union_left _ (mem_union_right _ (mem_image_of_mem _ hI)))
      (fun I _ => I.val.lt)]
  unfold Trace.rows
  rw [Trace.span_sum (range (H*N)) (fun i => (↑(i+1:ℕ):ℝ)) (fun i => ↑(i+1+1:ℕ))
    (fun i => Trace.carry H (i+1)) hu
      (fun i hi => mem_union_right _ (mem_image_of_mem _ (mem_range.mpr
        (Nat.succ_lt_succ (Nat.lt_succ_of_lt (mem_range.mp hi))))))
      (fun i hi => mem_union_right _ (mem_image_of_mem _ (mem_range.mpr
        (Nat.succ_lt_succ (Nat.succ_lt_succ (mem_range.mp hi))))))
      (fun i _ => by exact_mod_cast Nat.lt_succ_self (i+1))]
  exact sum_congr rfl fun y _ => congrArg (u y * ·) (h.unit_sum y)

theorem Carries.arch_eq (h : A.Carries t H N) : A.arch t = Trace.arch H N := by
  let K (x y : ℝ) := Trace.kernel (1/x) (1/y)
  let f (x : ℝ) := ∑ J : A.Piece, (t J:ℝ) * (K x J.val.lo - K x J.val.hi)
  have hf : A.arch t = ∑ I : A.Piece, (t I:ℝ) * (f I.val.lo - f I.val.hi) := by
    refine sum_congr rfl fun I _ => ?_
    unfold f
    rw [←sum_sub_distrib, mul_sum]
    exact sum_congr rfl fun J _ => by unfold K Trace.rect; ring
  rw [hf,h.span,Trace.arch]
  refine Trace.rows_congr fun m _ _ => ?_
  let g (y : ℝ) := K m y - K (m+1:ℕ) y
  have hg : f m - f (m+1:ℕ) = ∑ J : A.Piece, (t J:ℝ) * (g J.val.lo - g J.val.hi) := by
    unfold f
    rw [←sum_sub_distrib]
    exact sum_congr rfl fun J _ => by unfold g; ring
  rw [hg,h.span,←Trace.rows_mul]
  exact Trace.rows_congr fun n _ _ => by unfold g K Trace.unitCost Trace.rect; ring

#print axioms Carries.arch_eq
end Discount.Layout
end ErdosWoods.Comparison.Orders
