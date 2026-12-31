import Three.BeneluxLocator
import Three.BeneluxTenthNormalized

/-!
# Recovering the normalized gap from the center

For P=Dʲ and M=D P⁸, the congruence N ≡ (N+δ)X² modulo M
terminates after four substitutions because M divides X¹⁰.
-/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option exponentiation.threshold 2000
namespace ErdosWoods.Three.Benelux.Dividing.Tenth.Locator

private theorem locate {N M u δ : ℕ} (c : N≡(N+δ)*u [MOD M])
    (gone : M∣u^5) (sm : N<M) :
    δ*u*(u+1)*(u^2+1)%M=N := by
  have h : N≡N*u+δ*u [MOD M] := by rwa [←add_mul]
  have t : N≡N*u^2+δ*u*(u+1) [MOD M] := by
    refine h.trans (((h.mul_right u).add_right (δ*u)).trans ?_)
    ring_nf;exact Nat.ModEq.refl _
  have z : N≡δ*u*(u+1)*(u^2+1) [MOD M] := by
    calc
      N ≡ N*u^2+δ*u*(u+1) [MOD M] := t
      _ ≡ (N*u^2+δ*u*(u+1))*u^2+δ*u*(u+1) [MOD M] :=
        (t.mul_right _).add_right _
      _ ≡ ((N+δ)*u*u^2+δ*u*(u+1))*u^2+δ*u*(u+1) [MOD M] :=
        (((c.mul_right _).add_right _).mul_right _).add_right _
      _ = (N+δ)*u^5+δ*u*(u+1)*(u^2+1) := by ring
      _ ≡ _ [MOD M] := by
        simpa only [zero_add] using (Nat.modEq_zero_iff_dvd.mpr
          (dvd_mul_of_dvd_right gone (N+δ))).add_right (δ*u*(u+1)*(u^2+1))
  exact Eq.trans z.symm (Nat.mod_eq_of_lt sm)

def Passed (j D δ H k : ℕ) : Prop :=
  scan (clear (D^j) (D^(8*j+1)) D δ H) 1 (1000 / (D^j) + 1) k = true

theorem impossible {X V N h δ D j H k : ℕ} (large : 1000<X) (jp : 0<j)
    (dx : D^j∣X) (dv : D^(8*j+1)∣V) (vd : V∣D*N^4)
    (dp : 0<δ) (hn : N+δ=h) (form : δ*V+N=h*X^2)
    (np : 0<N) (fresh : ¬V∣X^8) (small : X≤D^j*2^(k+5))
    (low : N<H) (bound : H≤D^(8*j+1)) (ok : Passed j D δ H k) : False := by
  let M := D^(8*j+1)
  have gone : M∣(X^2)^5 := by
    rw [←pow_mul]
    exact (pow_dvd_pow D (show 8*j+1≤j*(2*5) by omega)).trans
      (by rw [pow_mul];exact pow_dvd_pow_of_dvd dx _)
  have c : N≡(N+δ)*X^2 [MOD M] := by
    rw [hn,←form]
    simpa only [zero_add] using ((Nat.modEq_zero_iff_dvd.mpr
      (dvd_mul_of_dvd_right dv δ)).add_right N).symm
  have r := locate c gone (low.trans_le bound)
  have ne : N≠δ*X^2 := by
    intro bad
    have f : V=X^4 := by
      apply Nat.eq_of_mul_eq_mul_left dp
      rw [←hn,bad] at form
      linarith only [form]
    exact fresh (by rw [f];exact pow_dvd_pow _ (by decide))
  have d : (N+δ)*X^2-N ∣ δ*D*N^4 := by
    rw [hn,←form,Nat.add_sub_cancel,mul_assoc]
    exact Nat.mul_dvd_mul (dvd_refl _) vd
  have pp : 0<D^j := Nat.pos_of_dvd_of_pos dx (by omega)
  obtain ⟨z,zx⟩ := dx
  have ll : 1000/D^j<z := (Nat.div_lt_iff_lt_mul pp).mpr
    (by rwa [mul_comm,←zx])
  have uu : z≤2^(k+5) := Nat.le_of_mul_le_mul_left (by rwa [←zx]) pp
  have pass := cover (i:=z-(1000/D^j+1)) (n:=z) (k:=k) (stride:=1) (base:=1000/D^j+1)
    (f:=clear (D^j) M D δ H) ok (by rw [one_mul,Nat.add_sub_of_le ll])
    (lt_of_lt_of_le (Nat.sub_lt (lt_of_le_of_lt (Nat.zero_le _) ll) (Nat.succ_pos _)) uu)
  rw [zx] at r ne d
  rw [hit np low ne r d] at pass
  contradiction

#print axioms impossible
end ErdosWoods.Three.Benelux.Dividing.Tenth.Locator
