import SpectralOutside

/-!
# Stability of the target inequality under adding auxiliary primes

Auxiliary primes can depend on the precision and the packet presentation.
Only the fixed set of primes occurs in the final statement.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Radicals
open NumberField Real Finset OAI.NumberTheory.Transcendence.Arith
open ErdosWoods.Comparison.Four.Spectral
open scoped Classical
open Selected
variable {s : Size} {y : ℕ} {j : Row}
  {E : Type} [Field E] [NumberField E] (r : Radicals (Row.ratio y j).value E)
  (v : FinPlace E) {x : Slot}

def gap (s : Size) (B : Finset ℕ) :=
  ∑ v ∈ points E B, v.place.weight *
    (r.volumeLog s (Local.reading j (Row.ratio y j)) v - r.flagLog B v) -
      ((∑ b, r.markHeight s b) + Infinity.total s + Finite.total s)

theorem gap_iff (s : Size) (B : Finset ℕ) :
    r.gap s B ≤ 0 ↔ r.EquationFour s B (Local.reading j (Row.ratio y j)) :=
  sub_nonpos

def surplus (s : Size) (v : FinPlace E) :=
  v.place.weight * ((Local.reading j (Row.ratio y j) v).net s v.resPrime.val
    ((Row.ratio y j).z.factorization v.resPrime.val) -
    r.movement s v - needed s y j v.resPrime.val)

theorem gap_eq (hy : 0 < y) {B : Finset ℕ} (sub : relevant s y ⊆ B)
    (pr : ∀ p ∈ B, Nat.Prime p) :
    r.gap s B = (∑ v ∈ points E B, r.surplus s v) +
      (gain s * log (Row.ratio y j).z + shared s - ∑ p ∈ support y, spent s y j p) -
      ((∑ b, r.markHeight s b) + Infinity.total s + Finite.total s) := by
  rw [← needed_sum hy j sub pr,← weight_sum E pr,← sum_add_distrib]
  unfold gap
  apply congrArg (· - _)
  refine sum_congr rfl fun v hv => ?_
  rw [surplus,r.log_balance s B _ hv]
  ring

theorem gap_le (hy : Row.Ready y s.cut) {B : Finset ℕ} (sub : Prices.primes s y ⊆ B)
    (pr : ∀ p ∈ B, Nat.Prime p) : r.gap s (Prices.primes s y) ≤ r.gap s B := by
  rw [r.gap_eq hy.positive (Prices.subset s y) (Prices.prime s y),
    r.gap_eq hy.positive ((Prices.subset s y).trans sub) pr]
  refine sub_le_sub (add_le_add ?_ (le_refl _)) (le_refl _)
  refine sum_le_sum_of_subset_of_nonneg (fun v h =>
    mem_points.mpr (sub (mem_points.mp h))) ?_
  intro v _ hv
  rw [surplus,r.movement_zero v hy (mt mem_points.mpr hv),sub_zero]
  exact mul_nonneg v.place.weight_pos.le (sub_nonneg.mpr
    ((Local.profile_valid s j _ _).bound v.resPrime.property))

theorem gap_close (hy : Row.Ready y s.cut)
    (h : ∀ ε : ℝ, 0 < ε → ∃ B, Prices.primes s y ⊆ B ∧
      (∀ p ∈ B, Nat.Prime p) ∧ r.gap s B ≤ ε) :
    r.EquationFour s (Prices.primes s y) (Local.reading j (Row.ratio y j)) := by
  apply (r.gap_iff s _).mp
  by_contra! hp
  obtain ⟨B,hB,hpr,hε⟩ := h _ (half_pos hp)
  exact (half_lt_self hp).not_ge ((r.gap_le hy hB hpr).trans hε)

#print axioms gap_close
end ErdosWoods.Comparison.Orders.Radicals
