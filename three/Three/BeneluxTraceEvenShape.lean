import Three.BeneluxTraceSupport

/-!
# Classification of even indices

The odd part cannot be composite. Otherwise its smallest prime p
would give a doubled stride r≥p, which the uniform approximation
excludes.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Vieta.Stride
open ErdosWoods.Three.Benelux.Vieta.Taylor
variable {z m : ℕ} (st : Stride z m)
include st

theorem double_cofactor {p r : ℕ} (hp : p.Prime) (ne : p≠2) (de : m=2*r*p) :
    41<p ∧ r < p/4+3 := by
  have dv : p∣m := by rw [de];exact dvd_mul_left _ _
  have large : 41<p := by
    by_contra! low
    apply (st.small_prime hp dv ne low).1
    rw [de];exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  refine ⟨large,?_⟩
  have od := Nat.odd_iff.mp (hp.odd_of_ne_two ne)
  by_cases md : p%4=1
  · have := st.prime_cofactor hp de md
    omega
  by_contra! hr
  let d := p/4
  have e : p=2*(2*d+1)+1 := by dsimp [d];omega
  have rp : 0<r := by omega
  have cost := st.basic_budget (d:=d) (r:=r)
    (by have := st.prime_high hp dv;omega) (by dsimp [d];omega)
  rw [e,mul_comm 2 r] at de
  rw [e] at hp
  obtain ⟨a,y,sg,eq⟩ := st.split_stride de hp
  rw [mul_comm r 2,trace_double,show traceU z r^2-2-2=traceU z r^2-4 by omega] at eq
  exact no_double (d:=d) (y:=y) st.toIndexTest.high (by have := st.ev;omega) sg
    (by omega) rp cost eq

theorem odd_part_prime {u : ℕ} (odd : Odd u) (lo : 1<u) (dv : 2*u∣m) : u.Prime := by
  by_contra bad
  have hp := Nat.minFac_prime lo.ne'
  have bound := Nat.minFac_sq_le_self (by omega : 0<u) bad
  have ne : u.minFac ≠ 2 := by
    intro e
    have := Nat.minFac_dvd u
    rw [e] at this
    have := Nat.odd_iff.mp odd
    omega
  obtain ⟨r,h⟩ := (mul_dvd_mul_left 2 (Nat.minFac_dvd u)).trans dv
  obtain ⟨big,t⟩ := st.double_cofactor (r:=r) hp ne (by rw [h];ring)
  have pos := st.mp
  have a : 2*u≤m := Nat.le_of_dvd pos dv
  rw [h] at a
  have b : r < u.minFac := by omega
  nlinarith only [bound,a,Nat.mul_lt_mul_of_pos_right b hp.pos]

theorem even_shape (big : 5≤m) (eight : ¬8∣m) (even : 2∣m) :
    ∃ p : ℕ, 41<p ∧ p.Prime ∧ p∣z ∧ (m=2*p ∨ m=4*p) := by
  have f : ∃ p : ℕ, Odd p ∧ 1<p ∧ (m=2*p ∨ m=4*p) := by
    by_cases d : 4∣m
    · exact ⟨m/4,Nat.odd_iff.mpr (by omega),by omega,.inr (by omega)⟩
    exact ⟨m/2,Nat.odd_iff.mpr (by omega),by omega,.inl (by omega)⟩
  obtain ⟨p,o,l,e⟩ := f
  have dv : 2*p∣m := by
    rcases e with a|a
    · exact ⟨1,by omega⟩
    exact ⟨2,by omega⟩
  have hp := st.odd_part_prime o l dv
  have a := (dvd_mul_left p 2).trans dv
  refine ⟨p,?_,hp,st.support hp a,e⟩
  by_contra! low
  have ne := Nat.odd_iff.mp o
  exact (st.small_prime hp a (by omega) low).1 even

#print axioms even_shape
end ErdosWoods.Three.Benelux.Vieta.Stride
