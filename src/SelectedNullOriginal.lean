import SelectedNullStable

/-!
# Keeping the original finite trace fixed while the grid grows

Represent the old integer carry by sampling on the finer mesh.
Agreement of the actual integrals identifies the contact and energy
exactly, with no dependence on the new denominator.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Null
open Filter Finset
open scoped Classical Topology
open Trace



def original (D R L n : ℕ) :=
  if n/D < R*L then Trace.carry R (n/D) else 0

variable {D R L H N : ℕ}

theorem original_low {n : ℕ} (hn : n < D) : original D R L n = 0 := by
  simp [original,Nat.div_eq_of_lt hn]

theorem original_high (hD : 0 < D) {n : ℕ} (hn : D*R*L ≤ n) : original D R L n = 0 := by
  have h := (Nat.le_div_iff_mul_le hD).mpr (by simpa only [mul_comm _ D,mul_assoc] using hn :
    R*L*D ≤ n)
  exact ite_eq_right (not_lt.mpr h)

theorem original_at (hD : 0 < D) (x : ℝ) :
    original D R L ⌊(D:ℝ)*x⌋₊ =
      if ⌊x⌋₊ < R*L then Trace.carry R ⌊x⌋₊ else 0 := by
  rw [original,← Nat.floor_div_natCast,mul_div_cancel_left₀ _ (by positivity : (D:ℝ) ≠ 0)]

theorem original_grid (hD : 0 < D) (hL : R*L ≤ H*N) (x : ℝ) :
    grid D (D*H*N) (original D R L) x =
      if ⌊x⌋₊ < R*L then Trace.carry R ⌊x⌋₊ else 0 := by
  rw [grid,original_at hD]
  split
  · rfl
  next h =>
    symm
    split
    · next h' =>
      by_cases hx : x < 1
      · simp [Nat.floor_eq_zero.mpr hx]
      have hx₁ : 1 ≤ x := le_of_not_gt hx
      have hl := one_le_mul_of_one_le_of_one_le (show (1:ℝ) ≤ D by exact_mod_cast hD) hx₁
      have hr := (Nat.floor_lt (zero_le_one.trans hx₁)).mp (h'.trans_le hL)
      refine (h ⟨hl,?_⟩).elim
      have he := mul_lt_mul_of_pos_left hr (show 0 < (D:ℝ) by positivity)
      push_cast at *
      linarith
    rfl

end ErdosWoods.Comparison.Orders.Null

namespace ErdosWoods.Comparison.Orders.Discount.Layout.Carries

open Null Haar OAI.NumberTheory.Beal Finset
open ErdosWoods.Comparison.Four.Spectral
open scoped Classical
variable {s : Size} {A : Layout s} {D R L : ℕ} {t : A.Piece → ℕ}
  (h : A.Carries t R L)

include h

theorem regrid (hD : 0 < D) : A.Follows t D R L (original D R L) := by
  refine ⟨hD,h.1,fun _ => original_low,fun x => ?_⟩
  rw [original_grid hD le_rfl]
  by_cases hx : x ∈ A.domain
  · rw [h.2 x hx]
    have hm : ⌊x⌋₊ ≤ R*L := Nat.lt_succ_iff.mp ((Nat.floor_lt (A.domain.mem_pos hx).le).mpr
      (h.1 ▸ hx.2))
    rcases hm.eq_or_lt with e|e
    · simp [e]
    simp [e]
  have hz : A.step t x = 0 :=
    sum_eq_zero fun I _ => ite_eq_right fun hi => hx (A.cells.under _ I.property hi)
  rw [amplitude,hz,Nat.cast_zero]
  by_cases hx' : x < 1
  · simp [Nat.floor_eq_zero.mpr hx']
  have he : (R*L+1:ℕ) ≤ ⌊x⌋₊ := Nat.le_floor
    (h.1 ▸ (show A.domain.hi ≤ x from le_of_not_gt fun h' =>
      hx ⟨A.start.le.trans (le_of_not_gt hx'),h'⟩))
  rw [ite_eq_right (by omega : ¬⌊x⌋₊ < R*L)]

theorem energy_regrid (hD : 0 < D) :
    D * Null.energy .principal (D*R*L) (original D R L) = Trace.energy R L := by
  let B := (range (R*L+1)).filter Nat.Prime
  have hB : Trace.Covers B R L := ⟨fun _ h => (mem_filter.mp h).2,
    fun _ hp hl => mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hl),hp⟩⟩
  have hg := h.regrid hD
  rw [← h.charge_eq hB,← hg.charge_eq hB,gridCharge,charge]
  congr 1
  refine sum_congr rfl fun p hp => ?_
  rw [localContact,Trace.localContact]
  congr 1
  refine sum_congr rfl fun e _ => ?_
  let q : Nat.Primes := ⟨p,hB.1 p hp⟩
  exact (hg.correlation_total q (e+1)).value.symm.trans (h.correlation_total q (e+1)).value

end ErdosWoods.Comparison.Orders.Discount.Layout.Carries
