import SpectralBatches
import SelectedTraceFactorial

/-!
# Realizing the integer carry on the actual trace partition

Use complete periods through H N and retain the zero value on
the final unit interval. If H is at least the last endpoint, the
profile dominates both main orders wherever they are nonzero.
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

variable {H N : ℕ}

def Carries (H N : ℕ) : Prop :=
  A.domain.hi = (↑(H*N+1:ℕ):ℝ) ∧ ∀ z ∈ A.domain, A.amplitude t z = Trace.carry H ⌊z⌋₊

variable {A t}

theorem Carries.on_piece (h : A.Carries t H N) {I : A.Piece} {z : ℝ} (hz : z ∈ I.val) :
    (t I:ℝ) = Trace.carry H ⌊z⌋₊ := by
  have he := h.2 z (A.cells.under _ I.property hz)
  rw [amplitude,A.step_here t hz] at he
  exact he

theorem Carries.enough (h : A.Carries t H N) (hH : limit s ≤ H) : A.Enough t := by
  intro a
  let z : ℝ := sample a.2.val
  have hz : z ∈ a.2.val := sample_mem _
  by_cases he : (limit s:ℝ) ≤ z
  · have h0 : A.main a = 0 := order_zero a.1 he
    rw [h0]
    exact Nat.zero_le _
  have hh : ⌊z⌋₊ < H := (Nat.floor_lt (a.2.val.mem_pos hz).le).mpr
    ((not_le.mp he).trans_le (by exact_mod_cast hH))
  have h1 : (1:ℝ) ≤ z := A.start ▸ (A.cells.under _ a.2.property hz).1
  have ht : t a.2 = ⌊z⌋₊ := by
    have e := h.on_piece hz
    rw [Trace.carry,Nat.mod_eq_of_lt hh] at e
    exact_mod_cast e
  have h2 : 1 ≤ ⌊z⌋₊ := Nat.le_floor (by simpa using h1)
  have h3 := A.main_le a
  omega

theorem floor_const (h : integers A.domain.hi ⊆ A.extra) {I : A.Piece}
    {x y : ℝ} (hx : x ∈ I.val) (hy : y ∈ I.val) : ⌊x⌋₊ = ⌊y⌋₊ := by
  have le {x y : ℝ} (hx : x ∈ I.val) (hy : y ∈ I.val) : ⌊x⌋₊ ≤ ⌊y⌋₊ := by
    have hb : ⌊x⌋₊ ≤ ⌊A.domain.hi⌋₊ := Nat.floor_mono (A.cells.under _ I.property hx).2.le
    have he : (⌊x⌋₊:ℝ) ∈ Haar.endpoints s ∪ A.extra := mem_union_right _
      (h (mem_image_of_mem _ (mem_range.mpr (Nat.lt_succ_of_le hb))))
    exact Nat.le_floor (((A.cells.clean _ I.property).test hx hy he).mp
      (Nat.floor_le (I.val.mem_pos hx).le))
  exact le_antisymm (le hx hy) (le hy hx)

theorem carry_exists (hH : limit s ≤ H) (hN : 0 < N) (extra : Finset ℝ) :
    ∃ (A : Layout s) (t : A.Piece → ℕ),
      A.Carries t H N ∧ A.Narrow ∧ A.Enough t ∧ extra ⊆ A.extra := by
  let u := (↑(H*N+1:ℕ):ℝ)
  have hu : (limit s:ℝ) ≤ u := by
    unfold u
    exact_mod_cast hH.trans ((Nat.le_mul_of_pos_right H hN).trans (Nat.le_succ _))
  let A := make s u hu (integers u ∪ extra)
  let t (I : A.Piece) := ⌊(sample I.val:ℝ)⌋₊ % H
  have he : integers A.domain.hi ⊆ A.extra := subset_union_left
  have hc : A.Carries t H N := by
    refine ⟨rfl,fun z hz => ?_⟩
    obtain ⟨I,hI,hzI⟩ := A.cells.cover z hz
    let J : A.Piece := ⟨I,hI⟩
    rw [amplitude,A.step_here t (I:=J) hzI,Trace.carry,
      floor_const he (I:=J) hzI (sample_mem I)]
  exact ⟨A,t,hc,A.narrow he,hc.enough hH,subset_union_right⟩

#print axioms carry_exists
end ErdosWoods.Comparison.Orders.Discount.Layout
