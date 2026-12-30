import Three.BeneluxTraceUniform

/-!
# The parameters contain every index prime

The cofactor of a prime p ≡ 1 (mod 4) dividing the index must be
smaller than p. Indeed taking that cofactor as the stride gives
a square factor of U(p), contrary to the uniform estimate at large
stride. This rules out the second ramification case p ∣ z+4.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Vieta

structure Stride (z m : ℕ) : Prop extends IndexTest (z:ℤ) m where
  mp : 0<m
  cl : IsSquare (z*m)
  stripped : ∃ Y : ℤ, (z:ℤ)*U z m=Y^2

theorem orbit_stride {z : ℕ} {X b : ℤ} {n : ℕ} (pos : 0<z) (even : 2∣z) (dx : 8∣X)
    (eq : X^2=z*U z (n+1)*(U z (n+1)-U z n))
    (sq : U z (n+1)-U z n = b^2) : Stride z (n+1) := by
  have p : 0<(z:ℤ) := by omega
  have e : (2:ℤ)∣z := by omega
  obtain ⟨Y,h⟩ := (orbit_chain p e dx eq sq (j:=0) (r:=n+1) (by simp)).1
  exact ⟨orbit_test p e dx eq sq,by omega,orbit_class pos even dx eq sq,
    Y,by simpa using h⟩

namespace Stride
open Taylor
variable {z m : ℕ} (st : Stride z m)
include st

theorem high : 16≤z := by have := st.toIndexTest.high;omega

theorem prime_high {p : ℕ} (hp : p.Prime) (dvd : p∣m) : p≤z+4 := by
  have pos := st.high
  rcases st.primes hp dvd with a|⟨a,_⟩
  · have u := Nat.le_of_dvd (show 0<z by omega) (by exact_mod_cast a : p∣z)
    omega
  exact Nat.le_of_dvd (by omega) (by exact_mod_cast a)

theorem change {r k : ℕ} (de : m = r*k) (odd : Odd k) :
    IsSquare (k*(U (traceU z r-2) k).toNat) := by
  obtain ⟨Y,h⟩ := st.stripped
  rw [de] at h
  have rp : 0<r := by
    by_contra! b
    rw [show r=0 by omega,zero_mul] at de
    exact st.mp.ne' de
  exact U.stride_factor st.pos (by have := st.ev;omega) rp odd h

theorem split_stride {r k : ℕ} (de : m = r*(2*k+1)) (hp : (2*k+1).Prime) :
    ∃ a y : ℤ, (a=1 ∨ a= -1) ∧
      U (traceU z r-2) (k+1)-a*U (traceU z r-2) k=y^2 := by
  have rp : 0<r := by
    by_contra! b
    rw [show r=0 by omega,zero_mul] at de
    exact st.mp.ne' de
  have ev := st.ev.trans (trace_dvd z r)
  have g := trace_grows st.pos r rp
  rcases U.prime_split (by have := st.pos;omega : 0<traceU z r-2) (by omega) hp
      (st.change de (by simp)) with ⟨_,u,h⟩|⟨_,_,u,h⟩
  · exact ⟨1,u,Or.inl rfl,by simpa using h⟩
  exact ⟨-1,u,Or.inr rfl,by simpa using h⟩

theorem basic_budget {d r : ℕ} (lo : 4*d+1≤z+4) (hi : 3+d≤r) :
    5*(d+1)*den d ≤ (z:ℤ).toNat^r := by
  rw [Int.toNat_natCast]
  have h := st.high
  apply budget (g:=1) h _ (by rw [pow_one];omega) (by omega)
  have t := Nat.pow_le_pow_right (by omega : 0<z) (by decide : 2≤3)
  nlinarith

theorem prime_cofactor {p r : ℕ} (hp : p.Prime) (de : m=r*p) (mod : p%4=1) :
    r < p/4+3 := by
  let d := p/4
  have e : p=2*(2*d)+1 := by dsimp [d];omega
  have hd : p∣m := de.symm ▸ dvd_mul_left p r
  have lo := st.prime_high hp hd
  have dp : 0<d := by have := hp.two_le;omega
  by_contra! hr
  rw [e] at de hp
  obtain ⟨a,y,sg,eq⟩ := st.split_stride de hp
  exact no_simple (y:=y) st.toIndexTest.high (by have := st.ev;omega) sg dp (by omega : 0<r)
    (st.basic_budget (by omega) (by dsimp [d];omega)) eq

theorem no_small {p : ℕ} (hp : p.Prime) (dv : p∣m) (mod : p%4=1) : m < p^2 := by
  obtain ⟨r,e⟩ := dv
  have h := st.prime_cofactor hp (e.trans (mul_comm _ _)) mod
  rw [e,sq]
  exact Nat.mul_lt_mul_of_pos_left (by have := hp.two_le;omega) hp.pos

theorem support {p : ℕ} (hp : p.Prime) (dv : p∣m) : p∣z := by
  by_contra miss
  obtain ⟨_,h⟩ := (st.primes hp dv).resolve_left (by exact_mod_cast miss)
  have bound := st.no_small hp dv (by omega)
  obtain ⟨u,e⟩ := st.cl
  have du := (hp.dvd_mul.mp (show p∣u*u by rw [←e];exact dvd_mul_of_dvd_right dv _)).elim id id
  have d : p^2 ∣ z*m := by rw [e,sq];exact mul_dvd_mul du du
  have q := ((hp.coprime_iff_not_dvd.mpr miss).pow_left 2).dvd_of_dvd_mul_left d
  exact (not_le.mpr bound) (Nat.le_of_dvd st.mp q)

#print axioms support
end Stride
end ErdosWoods.Three.Benelux.Vieta
