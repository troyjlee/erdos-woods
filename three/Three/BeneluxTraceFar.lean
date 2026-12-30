import Three.BeneluxTraceOddShape
import Three.BeneluxTraceRank

/-!
# Large complementary strides at the second index

The restriction to three index primes bounds m by z³. Thus every
divisor k ≡ 1 mod 4 of 2m−1 at or below the square root has a
large enough complementary stride for the uniform approximation.
A nontrivial squarefree part must be present at every such k.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Vieta.Stride
open Taylor

variable {z m n : ℕ} {b : ℤ}

theorem size (st : Stride z m) (big : 5≤m) (eight : ¬8∣m) : m≤z^3 := by
  have zh := st.high
  have top {p : ℕ} (hp : p.Prime) (d : p∣m) : p≤z :=
    Nat.le_of_dvd (by omega) (st.support hp d)
  have fin : z≤z^2 := by nlinarith
  have fin' : z^2≤z^3 := Nat.pow_le_pow_right (by omega) (by decide)
  rcases Nat.even_or_odd m with ev|od
  · obtain ⟨p,_,hp,pp,eq⟩ := st.even_shape big eight (even_iff_two_dvd.mp ev)
    have u := Nat.le_of_dvd (by omega : 0<z) pp
    nlinarith only [show m≤4*p by omega,u,fin',zh]
  rcases st.odd_shape (by omega) od with hp|⟨p,q,e,hp,hq,_⟩|⟨p,q,r,e,hp,hq,hr,_⟩
  · exact (top hp (dvd_refl _)).trans (fin.trans fin')
  · have a := top hp (by rw [e];exact dvd_mul_right _ _)
    have d := top hq (by rw [e];exact dvd_mul_left _ _)
    rw [e]
    exact (Nat.mul_le_mul a d).trans (by rwa [sq] at fin')
  have a := top hp (by rw [e,mul_assoc];exact dvd_mul_right _ _)
  have d := top hq (by rw [e,mul_comm p,mul_assoc];exact dvd_mul_right _ _)
  have f := top hr (by rw [e];exact dvd_mul_left _ _)
  rw [e,pow_succ,sq]
  exact Nat.mul_le_mul (Nat.mul_le_mul a d) f

theorem forced (st : Stride z (n+1)) (big : 5≤n+1) (eight : ¬8∣n+1)
    (sq : U z (n+1)-U z n=b^2) {k r : ℕ} (idx : 2*n+1=r*k)
    (le : k≤r) (lo : 5≤k) (md : k%4=1) :
    ∃ a : ℕ, 1<a ∧ a∣k ∧ a%8=1 ∧ Squarefree a ∧
       (a:ℤ)∣deltaU z (r/2) ∧ (∃ w : ℤ, deltaU (traceU z r-2) (k/2) = w^2*a) := by
  have h := st.size big eight
  have zh := st.high
  have h4 : k≤z^2 := by
    have w : 2*z^3≤z^4 := by
      rw [show z^4=z*z^3 by ring];exact Nat.mul_le_mul_right _ (by omega)
    have u : k^2≤(z^2)^2 := by
      rw [←pow_mul,show 2*2=4 by decide]
      exact (by rw [pow_two];exact Nat.mul_le_mul_right _ le : k^2≤r*k).trans (by omega)
    exact (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp u
  let d := k/4
  have t : k=4*d+1 := by dsimp [d];omega
  have pr : 0<r := by omega
  have op : Odd r := (Nat.odd_mul.mp (show Odd (r*k) by rw [←idx];simp)).1
  have er := Nat.odd_iff.mp op
  have hd : 0<d := by omega
  have c : 5*(d+1)≤z^3 := by
    have w : 2*z^2≤z^3 := by rw [show z^3=z*z^2 by ring];exact Nat.mul_le_mul_right _ (by omega)
    omega
  have cost := budget (d:=d) (g:=2) (r:=r) zh c (by omega) (by omega)
  have j : 2*n+1=(2*(r/2)+1)*(2*(2*d)+1) := by
    rw [show 2*(r/2)+1=r by omega,show 2*(2*d)+1=k by omega,idx]
  obtain ⟨a,w,dv,e,sf,u,f⟩ := deltaU_reduce st.pos (by have := st.ev;omega) j sq
  rw [show 2*(r/2)+1=r by omega] at f
  rw [show 2*(2*d)+1=k by omega] at dv
  refine ⟨a,?_,dv,e,sf,u,w,by rwa [show k/2=2*d by omega]⟩
  by_contra! small
  rw [show a=1 by omega,Nat.cast_one,mul_one] at f
  exact no_simple (a:=1) (y:=w) st.toIndexTest.high (by have := st.ev;omega)
    (.inl rfl) hd pr (by simpa using cost) (by simpa [deltaU] using f)

theorem other_prime (st : Stride z (n+1)) (big : 5≤n+1) (eight : ¬8∣n+1)
    (sq : U z (n+1)-U z n=b^2) {p r : ℕ} (idx : 2*n+1=r*p)
    (hp : p.Prime) (le : p≤r) (md : p%4=1) :
    p%8=1 ∧ ((p∣r ∧ p∣z+4) ∨ ¬r.Coprime (p-1) ∨ ¬r.Coprime (p+1)) := by
  have lo : 5≤p := by have := hp.two_le;omega
  obtain ⟨a,h,dv,e,_,dv',_⟩ := st.forced big eight sq idx le lo md
  have e' := (Nat.dvd_prime hp).mp dv
  rw [show a=p by omega] at dv'
  have f := deltaU_rank hp (by omega) dv'
  have op := Nat.odd_iff.mp (Nat.odd_mul.mp (show Odd (r*p) by rw [←idx];simp)).1
  rw [show 2*(r/2)+1=r by omega] at f
  exact ⟨by omega,by exact_mod_cast f⟩

#print axioms other_prime
end ErdosWoods.Three.Benelux.Vieta.Stride
