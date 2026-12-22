import OrdersConvolutionDigits

/-!
# Shorter truncations of uniformizer rings

A single uniformizer ring yields all the digit lengths for packet
sizes, with the same coefficient representatives.
-/

set_option autoImplicit false
set_option maxHeartbeats 550000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Tree.Digit
open scoped Classical
variable {D F : Type} [CommRing D] [Field F] {N b n : ℕ} (p : Digit D F N)

include p in
theorem positive : 0 < N := by
  cases N with
  | zero => exact False.elim (p.live p.zero)
  | succ _ => exact Nat.succ_pos _

include p in
theorem distinct : Nontrivial D :=
  ⟨p.pi^(N-1),0,p.live⟩

include p in
theorem finite [Finite F] : Finite D := by
  refine Finite.of_injective (fun x i => p.readDigit x (i : Fin N).val) ?_
  intro x y h
  rw [p.read_all x,p.read_all y]
  exact Finset.sum_congr rfl fun j hj => congrArg (p.term j)
    (congrFun h ⟨j,Finset.mem_range.mp hj⟩)

theorem red_pi : p.red p.pi = 0 := (p.kernel _).mpr dvd_rfl

theorem alive {n : ℕ} (hn : n < N) : p.pi^n ≠ 0 := by
  intro h
  apply p.live
  exact pow_eq_zero_of_le (by omega : n ≤ N-1) h

theorem killed {n : ℕ} (hn : N ≤ n) : p.pi^n = 0 :=
  pow_eq_zero_of_le hn p.zero

theorem separation {n : ℕ} (hn : n < N) : ¬ p.pi^(n+1) ∣ p.pi^n := by
  intro h
  apply p.live
  have hh : p.pi^(n+1)*p.pi^(N-1-n) ∣ p.pi^n*p.pi^(N-1-n) :=
    mul_dvd_mul_right h _
  rw [←pow_add,←pow_add,show n+1+(N-1-n)=N by omega,show n+(N-1-n)=N-1 by omega,
    p.zero,zero_dvd_iff] at hh
  exact hh

def Cut (n : ℕ) := D ⧸ Ideal.span {p.pi^n}
  deriving CommRing

def trim (n : ℕ) : D →+* p.Cut n := Ideal.Quotient.mk _

theorem trim_surjective (n : ℕ) : Function.Surjective (p.trim n) := Ideal.Quotient.mk_surjective

@[simp] theorem trim_eq_zero {x : D} : p.trim n x = 0 ↔ p.pi^n ∣ x :=
  Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton

def truncate (hn : 0 < n) (hm : n ≤ N) : Digit (p.Cut n) F n where
  pi := p.trim n p.pi
  red := Ideal.Quotient.lift _ p.red (fun _ hx => (p.kernel _).mpr
    ((dvd_pow_self _ hn.ne').trans (Ideal.mem_span_singleton.mp hx)))
  lift := p.trim n ∘ p.lift
  lift_zero := by simp [p.lift_zero]
  section_eq x := p.section_eq x
  kernel z := by
    obtain ⟨x,rfl⟩ := p.trim_surjective n z
    change p.red x = 0 ↔ p.trim n p.pi ∣ p.trim n x
    constructor
    · intro hx
      exact map_dvd (p.trim n) ((p.kernel _).mp hx)
    · rintro ⟨y,hy⟩
      obtain ⟨u,rfl⟩ := p.trim_surjective n y
      have hd : p.pi^n ∣ (x-p.pi*u) := by rw [←p.trim_eq_zero,map_sub,map_mul,hy,sub_self]
      rw [p.kernel]
      exact (dvd_sub_left (dvd_mul_right p.pi u)).mp ((dvd_pow_self _ hn.ne').trans hd)
  zero := by rw [← map_pow,p.trim_eq_zero]
  live := by
    rw [← map_pow,Ne,p.trim_eq_zero]
    simpa [Nat.sub_add_cancel hn] using p.separation (show n-1 < N by omega)

#print axioms truncate
end ErdosWoods.Comparison.Orders.Tree.Digit
