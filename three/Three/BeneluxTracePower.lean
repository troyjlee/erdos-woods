import Three.BeneluxTraceFar

/-!
# No repeated prime at the fourth-root scale of the second index

The complementary stride would supply a single copy of p in the
squarefree part of the factor at p². But both successive factors
at p contain exactly one copy, by reduction modulo p².
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Vieta

private theorem delta_exact {p k : ℕ} {c : ℤ} (hp : p.Prime) (idx : p=2*k+1)
    (ram : (p:ℤ)^2 ∣ c+4) : ∃ u : ℤ, deltaU c k=p*u ∧ ¬(p:ℤ)∣u := by
  have pe := Nat.prime_iff_prime_int.mp hp
  have ne := pe.ne_zero
  have h := (U.at_minus_four c k).2.of_dvd ram
  rw [←idx] at h
  have g := h.of_dvd (dvd_pow_self _ (by decide : 2≠0))
  have du := g.dvd_iff.mpr (dvd_refl _)
  have e : U c p=(U c (k+1)+U c k)*deltaU c k := by
    rw [idx,(U.doubling c k).2,sq_sub_sq];rfl
  rw [e] at du h
  have dv := (pe.dvd_mul.mp du).resolve_left (by
    intro d
    have l := (dvd_pow_self _ (by decide : 2≠0)).trans (ram.trans (U.sum_residue c k))
    have one : (p:ℤ)∣1 := by simpa using dvd_sub (dvd_pow d (by decide : 2≠0)) l
    exact hp.not_dvd_one (by exact_mod_cast one))
  obtain ⟨u,de⟩ := dv
  refine ⟨u,de,?_⟩
  intro bad
  have dr : (p:ℤ)^2∣deltaU c k := by rw [de,pow_two];exact mul_dvd_mul (dvd_refl _) bad
  have pw := h.dvd_iff.mp (dvd_mul_of_dvd_right dr _)
  rw [pow_two] at pw
  have one : (p:ℤ)∣1 := (mul_dvd_mul_iff_left ne).mp (by simpa using pw)
  exact hp.not_dvd_one (by exact_mod_cast one)

private theorem no_single {p : ℕ} {u v w : ℤ} (hp : p.Prime) (a : ¬(p:ℤ)∣u)
    (b : ¬(p:ℤ)∣v) (e : (p:ℤ)*u*(p*v)=w^2*p) : False := by
  have pe := Nat.prime_iff_prime_int.mp hp
  have h : (p:ℤ)*(u*v)=w^2 := by
    apply mul_left_cancel₀ pe.ne_zero
    linear_combination e
  obtain ⟨t,tv⟩ := pe.dvd_of_dvd_pow (show (p:ℤ)∣w^2 from ⟨_,h.symm⟩)
  rw [tv,mul_pow,pow_two (p:ℤ),mul_assoc] at h
  exact (pe.dvd_mul.mp (show (p:ℤ)∣u*v from ⟨_,mul_left_cancel₀ pe.ne_zero h⟩)).elim a b

theorem deltaU_square_rank {z w : ℤ} {p r : ℕ} (hp : p.Prime) (odd : Odd p)
    (pos : 0<z) (dv : (p:ℤ)∣deltaU z r)
    (eq : deltaU (traceU z (2*r+1)-2) (p^2/2)=w^2*p) : False := by
  let c := traceU z (2*r+1)-2
  have pc : 0<c := by have := trace_grows pos (2*r+1) (by omega);dsimp [c];omega
  have ram : (p:ℤ)^2∣c+4 := by
    rw [show c+4=traceU z (2*r+1)+2 by dsimp [c];omega,deltaU_trace]
    exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd dv 2) _
  obtain ⟨k,idx⟩ := odd
  obtain ⟨u,du,a⟩ := delta_exact hp idx ram
  have ram' : (p:ℤ)^2∣traceU c (2*k+1)-2+4 := by
    rw [show traceU c (2*k+1)-2+4=traceU c (2*k+1)+2 by omega,deltaU_trace]
    exact dvd_mul_of_dvd_left ram _
  obtain ⟨v,dv',b⟩ := delta_exact hp idx ram'
  have op : p^2%2=1 := Nat.odd_iff.mp ((show Odd p from ⟨k,idx⟩).pow)
  have dec : 2*(p^2/2)+1=(2*k+1)*(2*k+1) := by rw [←idx,←pow_two];omega
  change deltaU c (p^2/2)=w^2*p at eq
  rw [deltaU_compose pc dec,du,dv'] at eq
  exact no_single hp a b eq

namespace Stride
variable {z n : ℕ} {b : ℤ}

theorem no_small_square (st : Stride z (n+1)) (big : 5≤n+1) (eight : ¬8∣n+1)
    (eq : U z (n+1)-U z n=b^2) {p : ℕ} (hp : p.Prime)
    (dv : p^2∣2*n+1) (le : p^4≤2*n+1) : False := by
  have odd := hp.odd_of_ne_two (by rintro rfl;omega)
  have mod4 : p^2%4=1 := by
    have h := Nat.odd_iff.mp odd
    rw [pow_two,Nat.mul_mod]
    rcases (show p%4=1 ∨ p%4=3 by omega) with u|u <;> rw [u]
  obtain ⟨r,idx⟩ := dv
  have l : p^2 ≤ r := by
    rw [show p^4=p^2*p^2 by ring,idx] at le
    exact Nat.le_of_mul_le_mul_left le (Nat.pow_pos hp.pos)
  have lo : 5≤p^2 := by
    have a : 3≤p := by have := Nat.odd_iff.mp odd;have := hp.two_le;omega
    nlinarith
  obtain ⟨a,u,dv,_,sf,h,w,f⟩ := st.forced big eight eq (idx.trans (mul_comm _ _)) l lo mod4
  have d := (sf.dvd_pow_iff_dvd (by decide : 2≠0)).mp dv
  have e := ((Nat.dvd_prime hp).mp d).resolve_left u.ne'
  rw [e] at h f
  have op := Nat.odd_iff.mp (Nat.odd_mul.mp (show Odd (p^2*r) by rw [←idx];simp)).2
  apply deltaU_square_rank hp odd st.pos h (w:=w)
  rwa [show 2*(r/2)+1=r by omega]

theorem no_fourth (st : Stride z (n+1)) (big : 5≤n+1) (eight : ¬8∣n+1)
    (eq : U z (n+1)-U z n=b^2) {p : ℕ} (hp : p.Prime) : ¬p^4∣2*n+1 := by
  intro d
  exact st.no_small_square big eight eq hp ((pow_dvd_pow p (by decide : 2≤4)).trans d)
    (Nat.le_of_dvd (by omega) d)

#print axioms no_fourth
end Stride
end ErdosWoods.Three.Benelux.Vieta
