import Three.BeneluxSeventhBothSmall
import Three.BeneluxSeventhBothEstimate

/-! # Correctness of the offset sieve below 65537 -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace ErdosWoods.Three.Benelux.Dividing.Nine.Seventh.Both

private theorem multiple_at {a u h : ℕ} (ap : 129≤a) (r : a%8=1) (al : a<65537)
    (lo : 2156200≤u+28114944/(a+13)) (hi : u+28114944/(a+13)≤2169400)
    (par : u%4=1 ∨ u%4=2) (ha : h∣a^2) (hm : h∣172032*a-u) (big : a≤8*h) :
    check27 u a = true := by
  have test := small_at (i:=(a-129)/8) (by omega) (by omega)
  unfold small at test
  rw [show 129+8*((a-129)/8)=a by omega] at test
  have f := Turn.fourth_at (by omega : 0<a) ha test
  simp only [shortList,big.not_gt,decide_false,Bool.false_or] at f
  let t := 172032*a+28114944/(a+13)
  have l := Nat.div_le_div_right (show t-2169400≤172032*a-u by unfold t;omega) (c:=h)
  have r := Nat.div_le_div_right (show 172032*a-u≤t-2156200 by unfold t;omega) (c:=h)
  have hi' : (172032*a-u)/h < (t-2169400)/h+((t-2156200)/h+1-(t-2169400)/h) := by omega
  have x := Sixth.block_at (i:=(172032*a-u)/h) l hi' f
  have uh : u≤2169400 := (Nat.le_add_right _ _).trans hi
  have e : 172032*a - (172032*a-u)/h*h = u := by rw [Nat.div_mul_cancel hm];omega
  rcases par with p|p <;> simpa [e,p] using x

theorem below {A u k h : ℤ} (ap : 129≤A) (res : A%8=1) (al : A<65537)
    (lo : 2156200 ≤ u+28114944/(A+13)) (hi : u+28114944/(A+13) ≤ 2169400)
    (par : u%4=1 ∨ u%4=2) (ha : h∣A^2) (hm : h∣172032*A-u) (bound : A<8*h)
    (dvd : k∣A^14) (eq : (polynomial A+2*u)^2=A^14+16*A^13-8*k) : False := by
  have hp : 0≤h := by omega
  have aq : 0≤A := by omega
  have q : 0≤28114944/(A+13) := by positivity
  have v : 28114944/(A+13)≤2156200 := by
    apply Int.ediv_le_of_le_mul (by omega : 0<A+13)
    omega
  have up : 0≤u := by omega
  have cv : (↑(u.toNat+28114944/(A.toNat+13):ℕ):ℤ) = u+28114944/(A+13) := by
    rw [Nat.cast_add,Int.natCast_ediv,Int.toNat_of_nonneg up,Nat.cast_add,Int.toNat_of_nonneg aq]
    norm_num
  have m : h.toNat∣172032*A.toNat-u.toNat := by
    apply Int.ofNat_dvd.mp
    rw [Int.toNat_of_nonneg hp,Int.natCast_sub (by omega)]
    push_cast
    rw [Int.toNat_of_nonneg aq,Int.toNat_of_nonneg up]
    exact hm
  have d : h.toNat∣A.toNat^2 := by
    apply Int.ofNat_dvd.mp
    rw [Nat.cast_pow,Int.toNat_of_nonneg hp,Int.toNat_of_nonneg aq]
    exact ha
  have t := multiple_at (a:=A.toNat) (u:=u.toNat) (h:=h.toNat) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) d m (by omega)
  unfold check27 at t
  rw [Int.toNat_of_nonneg aq,Int.toNat_of_nonneg up] at t
  have d : A^14+16*A^13-(polynomial A+2*u)^2∣8*A^14 := by
    rw [eq,sub_sub_cancel]
    exact mul_dvd_mul_left _ dvd
  rw [Int.emod_eq_zero_of_dvd d] at t
  contradiction

#print axioms below
end ErdosWoods.Three.Benelux.Dividing.Nine.Seventh.Both
