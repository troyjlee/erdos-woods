import Three.BeneluxLocator
import Three.BeneluxLocatorRecover

/-!
# When the prime witnessing 19/2 is three

Here 3¹⁴ divides N and 3⁶⁰ divides V. Put N=3¹⁴n, V=3⁶⁰C.
An inverse w of δ modulo h gives C ≡ −3¹⁰(nw)⁵ (mod h).
The size bound C<h leaves just one candidate per n.
-/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 1000
namespace ErdosWoods.Three.Benelux.Dividing.Tenth.Locator

private def ternary (δ n : ℕ) : Bool :=
  let N := Nat.mul 4782969 n
  let h := Nat.add N δ
  let w := bif Nat.beq δ 1 then 1 else Nat.div (Nat.succ h) 2
  let c := Nat.sub h (Nat.mod (Nat.mul 59049 (Nat.pow (Nat.mul n w) 5)) h)
  let V := Nat.mul 42391158275216203514294433201 c
  !Nat.beq (Nat.mod (Nat.pow N 9) (Nat.pow V 2)) 0 ||
    Nat.beq (Nat.mod (Nat.pow N 4) V) 0

private theorem left : scan (ternary 1) 1 1 8 = true := by decide +kernel
private theorem right : scan (ternary 2) 1 1 8 = true := by decide +kernel

private theorem half_odd {h : ℕ} (odd : h%2=1) : 2*((h+1)/2)=h+1 := by omega

private theorem count {n h δ : ℕ} (np : 0<3^14*n) (hn : 3^14*n+δ=h)
    (sh : h<2^35) : 0<n ∧ n≤2^(8+5) := by omega

theorem three {X V N h δ : ℕ} (choice : δ=1 ∨ δ=2) (cp : h.Coprime δ)
    (form : δ*V+N=h*X^2) (hn : N+δ=h) (dv : 3^60∣V) (dx : 3^7∣X)
    (sq : V^2∣N^9) (fresh : ¬V∣N^4) (sx : X<2^43) (sh : h<2^35)
    (vp : 0<V) (np : 0<N) : False := by
  have dn : 3^14∣N := by
    apply (Nat.dvd_add_iff_right (dvd_mul_of_dvd_right
      ((pow_dvd_pow _ (by decide : 14≤60)).trans dv) δ)).mpr
    rw [form]
    exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd dx 2) _
  have co : h.Coprime (3^60) := by
    have cn : h.Coprime N := by
      rw [←hn,Nat.coprime_add_self_left] at cp
      rw [←hn,add_comm,Nat.coprime_add_self_left]
      exact cp.symm
    exact (cn.of_dvd_right ((show 3∣(3:ℕ)^14 by decide).trans dn)).pow_right _
  obtain ⟨n,rfl⟩ := dn
  obtain ⟨C,rfl⟩ := dv
  have pos : 0<C := Nat.pos_of_mul_pos_left vp
  have small : C<h := by
    by_contra! b
    have q : X^2≤3^60 := (Nat.pow_le_pow_left sx.le 2).trans (by decide +kernel)
    have t := (Nat.mul_le_mul b q).trans (Nat.le_mul_of_pos_left (C*3^60)
      (show 0<δ by omega))
    rw [mul_comm C] at t
    omega
  let w := bif Nat.beq δ 1 then 1 else Nat.div (Nat.succ h) 2
  have inv : δ*w≡1 [MOD h] := by
    rcases choice with rfl|rfl
    · exact Nat.ModEq.refl _
    have odd := Nat.odd_iff.mp (Nat.coprime_two_right.mp cp)
    have eq : 2*w=h+1 := by exact half_odd odd
    rw [eq];simp [Nat.ModEq]
  have power : h∣δ^5*C+3^10*n^5 := recover_power 2 hn
    (by rw [form];exact dvd_mul_right _ _) (M:=3^60) rfl (by ring) co
  have found : h-3^10*(n*w)^5%h=C := by
    apply recover_small _ pos small.le
    have c := ((inv.pow 5).mul_right C).add_right (3^10*(n*w)^5)
    rw [one_pow,one_mul] at c
    apply (c.dvd_iff (dvd_refl h)).mp
    rw [show (δ*w)^5*C+3^10*(n*w)^5=(δ^5*C+3^10*n^5)*w^5 by ring]
    exact dvd_mul_of_dvd_left power _
  have ck : scan (ternary δ) 1 1 8=true := by
    rcases choice with rfl|rfl;exact left;exact right
  have nb := count np hn sh
  have run := at_center (z:=n) ck nb.1 nb.2
  subst h
  change (!Nat.beq (((3^14*n)^9)%((3^60*((3^14*n+δ)-(3^10*(n*w)^5%(3^14*n+δ))))^2)) 0 ||
    Nat.beq (((3^14*n)^4)%(3^60*((3^14*n+δ)-(3^10*(n*w)^5%(3^14*n+δ))))) 0) = true at run
  rw [found,Nat.mod_eq_zero_of_dvd sq] at run
  apply fresh
  simp only [Nat.beq_refl,Bool.not_true,Bool.false_or,Nat.beq_eq] at run
  exact Nat.dvd_of_mod_eq_zero run

#print axioms three
end ErdosWoods.Three.Benelux.Dividing.Tenth.Locator
