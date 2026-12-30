import Three.BeneluxSeventhSmall
import Three.BeneluxSeventhLarge
import Three.BeneluxSeventhOffset

/-! # Coverage of both degree-seven divisor checks -/

set_option autoImplicit false
set_option maxHeartbeats 1750000
namespace ErdosWoods.Three.Benelux.Dividing.Nine.Seventh
open Fifth

private theorem checked {a u : ℕ} (ap : 129≤a) (r : a%8=1)
    (lo : 2156200 ≤ u+28114944/(a+13)) (hi : u+28114944/(a+13) ≤ 2169400)
    (sharp : 32769≤a → 2161450≤u ∧ u≤2163060) (par : u%4=1 ∨ u%4=2)
    (d : a∣u^2) : check u a = true := by
  let g := a.gcd u
  have gp : 0<g := Nat.gcd_pos_of_pos_left _ (by omega)
  have gd : g∣a := Nat.gcd_dvd_left _ _
  have gu : g∣u := Nat.gcd_dvd_right _ _
  have ag : a∣g^2 := by
    unfold g
    rw [←Nat.pow_gcd_pow]
    exact Nat.dvd_gcd (dvd_pow_self _ (by decide)) d
  by_cases al : a<32769
  · have h := small_checked (i:=(a-129)/8) (by omega)
    unfold small at h
    rw [show 129+8*((a-129)/8)=a by omega] at h
    have f := divides_at (by omega : 0<a) gd h
    simp only [multiples,Nat.mod_eq_zero_of_dvd ag,bne_self_eq_false,Bool.false_or] at f
    have l := Nat.div_le_div_right (show 2156200-28114944/(a+13)≤u by omega) (c:=g)
    have b := Nat.div_le_div_right (show u≤2169400-28114944/(a+13) by omega) (c:=g)
    have t := Sixth.block_at (i:=u/g) l (by omega) f
    rw [Nat.mul_div_cancel' gu] at t
    rcases par with p|p <;> simpa [p] using t
  obtain ⟨lb,hb⟩ := sharp (by omega)
  have t := large_checked lb (by omega)
  have f : dividesAll (inner u) u = true := by
    rcases par with p|p <;> simpa [large,p] using t
  have h := divides_at (by omega : 0<u) gu f
  have lg : 182≤g := by
    have n := Nat.le_of_dvd (Nat.pow_pos gp) ag
    by_contra! bad
    linarith only [show 32769≤a by omega,n,Nat.pow_le_pow_left (show g≤181 by omega) 2]
  have og : ¬g%2=0 := by
    intro v
    have := dvd_trans (show 2∣g by omega) gd
    omega
  simp [inner,og,lg.not_gt] at h
  obtain ⟨c,hc⟩ := gd
  rw [hc,sq] at ag
  have m := divides_at gp (Nat.dvd_of_mul_dvd_mul_left gp ag) h
  rw [←hc] at m
  simpa [al,r] using m

theorem near_square {A z k : ℤ} (ap : 129≤A) (res : A%8=1)
    (lim : |k|≤2900*A^6) (sharp : 32769≤A → |k|≤182*A^6)
    (dvd : k∣A^13) (eq : z^2=A^14+16*A^13-8*k*A) : False := by
  obtain ⟨u,h,d,par,lo,hi,tight⟩ := offset_bounds ap res lim sharp dvd eq
  have q : 28114944/(A+13) ≤ 200000 := by
    rw [Int.ediv_le_iff_le_mul (by omega)]
    omega
  have av : (A.toNat:ℤ)=A := Int.toNat_of_nonneg (by omega)
  have uv : (u.toNat:ℤ)=u := Int.toNat_of_nonneg (by omega)
  have f : ((28114944/(A.toNat+13):ℕ):ℤ)=28114944/(A+13) := by
    rw [Int.natCast_ediv];push_cast;rw [av]
  have m : A.toNat∣u.toNat^2 := by
    apply Int.ofNat_dvd.mp
    rw [Nat.cast_pow,av,uv]
    exact d
  have c := checked (by omega : 129≤A.toNat) (by omega) (u:=u.toNat) (by omega) (by omega)
    (fun a => by have := tight (by omega);omega) (by omega) m
  have e : A^14+16*A^13-(polynomial A+2*u)^2∣8*A^14 := by
    rw [←h,sq_abs,show A^14+16*A^13-z^2=8*(k*A) by linarith only [eq],pow_succ A 13]
    exact mul_dvd_mul_left 8 (mul_dvd_mul_right dvd A)
  unfold check at c
  rw [av,uv,Int.emod_eq_zero_of_dvd e] at c
  contradiction

#print axioms near_square
end ErdosWoods.Three.Benelux.Dividing.Nine.Seventh
