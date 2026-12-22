import SelectedReadCommon

/-!
# Every credited shift has an earlier active request

The base frequency is in [1,p). If the high band is covered by a
p-power translate of an initial band, that power must already occur
among the preceding stages. No assertion about omitted wavelengths
or about endpoints of panels is needed.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Haar
open NumberField
open OAI.NumberTheory.Beal.Jets hiding Slot
open ErdosWoods.Comparison.Four.Spectral
open scoped Classical

variable {p : Nat.Primes} {s : Size} {u : ℝ} {x : Slot} {i : ℕ} {b : Bool}
  {w : Shift}

theorem active_shift (hu : u < p.val) (hx : active s p b i u = some x)
    (hw : w ∈ x.shifts) (hp : w.p = p.val) :
    ∃ (c : Bool) (n : ℕ), w.low = power c ∧ i = n + w.step ∧ n < i ∧
      active s p c n u = some ⟨power c,0⟩ := by
  obtain ⟨hm,_,lo,hi⟩ := active_some.mp hx
  have h := Shift.selected hm hw
  have hlow := h.2.2.2.1
  have pp : (1:ℝ) ≤ p.val := by exact_mod_cast p.property.one_le
  have pp' : (0:ℝ) < p.val := by linarith
  have eq : (w.q:ℝ) = (p.val:ℝ)^w.step := by rw [Shift.q,hp,Nat.cast_pow]
  obtain ⟨ha,hb⟩ := h.cover lo hi
  have hs : w.step ≤ i := by
    by_contra! lt
    have hh : (p.val:ℝ)^i * u < w.q := calc
      _ < (p.val:ℝ)^i * p.val := mul_lt_mul_of_pos_left hu (by positivity)
      _ = (p.val:ℝ)^(i+1) := (pow_succ _ _).symm
      _ ≤ w.q := by rw [eq]; exact pow_le_pow_right₀ pp lt
    have hh' : (p.val:ℝ)^i*u/w.q < 1 := (div_lt_one (by rw [eq]; positivity)).mpr hh
    have h1 : (1:ℝ) ≤ w.low := by exact_mod_cast (by omega : 1 ≤ w.low)
    exact hh'.not_ge (h1.trans ha)
  obtain ⟨c,hc⟩ : ∃ c, w.low = power c := by
    rcases hlow with a|a
    · exact ⟨false,a⟩
    exact ⟨true,a⟩
  let n := i-w.step
  have e : i = n+w.step := (Nat.sub_add_cancel hs).symm
  have st := h.2.2.1
  have hq : (p.val:ℝ)^i*u/w.q = (p.val:ℝ)^n*u := by
    rw [eq,e,pow_add]
    field_simp
  rw [hq,hc] at ha hb
  refine ⟨c,n,hc,e,by omega,active_some.mpr ⟨?_,rfl,?_,?_⟩⟩
  · cases c <;> simp [Size.slots,power]
  · simpa [Slot.a] using ha
  simpa [Slot.b,Nat.cast_sub (show power c ≤ 12 by cases c <;> decide)] using hb

theorem in_packet {K : Type} [Field K] (j : Bool ≃ (K →+* ℂ_[p]))
    (hu : 1 ≤ u) (hx : active s p b i u = some x) :
    (i,j b) ∈ packet s p j u := by
  rw [← List.count_pos_iff,packet_count s p j i hu,Nat.pos_iff_ne_zero,
    Ne,multiplicity_zero_iff,hx]
  simp

#print axioms active_shift
end ErdosWoods.Comparison.Orders.Haar
