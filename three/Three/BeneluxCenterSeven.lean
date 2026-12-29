import Three.BeneluxScoreGap

/-!
# An obstruction to small forward powers at a dividing center

Let X = x+1, Y = y+1, T = X²−1. If Y divides X⁷, set V = Y/X
and W = X⁷/Y. Then VW = (1+T)³. Since 2V = 2+sT, the complementary
factor has the form 2W = 2+tT. A large s forces t small. The gcd of
W and T+1 then bounds W by t³, leaving only the cases of equal powers.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Dividing
open Shared

/-- A divisor of a power is a divisor of the same power of the gcd. -/
theorem gcd_power {a b k : ℕ} (hk : 0 < k) (dvd : a ∣ b^k) :
    a ∣ (a.gcd b)^k := by
  rw [←Nat.pow_gcd_pow]
  exact Nat.dvd_gcd (dvd_pow_self _ hk.ne') dvd

private theorem cofactor {s T V W : ℕ} (ht : 0 < T)
    (v : 2*V = 2+T*s) (prod : V*W = (T+1)^3) :
    ∃ t : ℕ, 2*W = 2+T*t ∧ T*(s*t)+2*(s+t) = T*(4*T+12)+12 := by
  have wp : 0 < W := Nat.pos_of_mul_pos_left (prod.symm ▸ (by positivity : 0 < (T+1)^3))
  have bal : 2*W - 2 + T*(s*W) = T*(2*T^2+6*T+6) := by
    have h := Nat.sub_add_cancel (by omega : 2 ≤ 2*W)
    linarith only [h,prod,congrArg (fun z : ℕ => z*W) v]
  have dv : T ∣ 2*W-2 := by
    apply (Nat.dvd_add_iff_left (dvd_mul_right T (s*W))).mpr
    rw [bal]
    exact dvd_mul_right _ _
  obtain ⟨t,eq⟩ := dv
  have w : 2*W = 2+T*t := by omega
  refine ⟨t,w,?_⟩
  apply Nat.eq_of_mul_eq_mul_left ht
  have h : (2+T*s)*(2+T*t) = 4*(T+1)^3 := by rw [←w,←v,←prod];ring
  linarith only [h]

private theorem parameter {s t T : ℕ} (large : 80 ≤ s) (ht : 0 < T)
    (eq : T*(s*t)+2*(s+t) = T*(4*T+12)+12) :
    t ≤ 8 ∧ 16*t < T := by
  have hi : s*t < 4*T+12 := Nat.lt_of_mul_lt_mul_left (a:=T) (by omega)
  have h : T+12 ≤ 2*(s+t) := by
    have u := Nat.mul_le_mul_left T hi
    rw [Nat.mul_succ] at u
    omega
  constructor
  · by_contra! low
    nlinarith only [hi,h,large,low]
  have u := Nat.mul_le_mul_right t large
  by_cases z : t=0 <;> omega

private theorem small_factor {T W t : ℕ} (ne : t ≠ 2)
    (w : 2*W = 2+T*t) (dvd : W ∣ (T+1)^3) (wp : 1 < W) (small : t ≤ 8)
    (bound : 16*t < T) : False := by
  let g := W.gcd (T+1)
  have u : g ∣ 2+T*t := w ▸ dvd_mul_of_dvd_right (Nat.gcd_dvd_left W (T+1)) _
  have v : g ∣ T*t+t := by
    rw [←Nat.succ_mul]
    exact dvd_mul_of_dvd_left (Nat.gcd_dvd_right W (T+1)) _
  have tp : 0 < t := by by_contra! h; rw [show t=0 by omega,mul_zero] at w; omega
  have gl : g ≤ t := by
    rcases lt_or_gt_of_ne ne with h|h
    · have e := Nat.le_of_dvd (by omega) (Nat.dvd_sub u v)
      omega
    have e := Nat.le_of_dvd (by omega) (Nat.dvd_sub v u)
    omega
  have cap := (Nat.le_of_dvd (pow_pos (Nat.gcd_pos_of_pos_left _ (by omega : 0<W)) _)
    (gcd_power (by decide) dvd)).trans (Nat.pow_le_pow_left gl 3)
  have sq := Nat.mul_le_mul_right (t^2) small
  have lb := Nat.mul_lt_mul_of_pos_right bound tp
  nlinarith only [cap,sq,lb,w,Nat.zero_le (t^2)]


/-- The obstruction only needs the center congruence and independence. -/
theorem center_seven_of_gap {X Y s : ℕ} (hx : 1 < X)
    (ind : ∀ i j : ℕ, i ≠ 0 ∨ j ≠ 0 → X^i ≠ Y^j)
    (d : X ∣ Y) (large : 80 ≤ s) (eq : 2*Y = 2*X+(X^2-1)*X*s) :
    ¬ Y ∣ X^7 := by
  rintro ⟨W,hW⟩
  obtain ⟨V,hV⟩ := d
  have xp : 0 < X := by omega
  let T := X^2-1
  have big : 1 < X^2 := Nat.one_lt_pow (by decide) hx
  have ht : 0 < T := by unfold T; omega
  have tx : T+1=X^2 := Nat.sub_add_cancel big.le
  have v : 2*V = 2+T*s := by
    apply Nat.eq_of_mul_eq_mul_left xp
    unfold T
    linarith only [eq,hV]
  have prod : V*W = (T+1)^3 := by
    apply Nat.eq_of_mul_eq_mul_left xp
    rw [tx,←mul_assoc,←hV,←hW];ring
  obtain ⟨t,w,bal⟩ := cofactor ht v prod
  have wp : 0 < W := Nat.pos_of_mul_pos_left (hW ▸ (pow_pos xp 7))
  have one : W ≠ 1 := by
    intro e
    exact ind 7 1 (by decide) (by rw [pow_one,hW,e,mul_one])
  have ne : t ≠ 2 := by
    intro e
    subst t
    have p : W=X^2 := by omega
    apply ind 5 1 (by decide)
    rw [pow_one]
    exact Nat.eq_of_mul_eq_mul_right wp (by rw [←hW,p];ring)
  obtain ⟨h,k⟩ := parameter large ht bal
  exact small_factor ne w ⟨V,prod.symm.trans (mul_comm _ _)⟩ (by omega) h k

theorem center_seven {x y : ℕ} (hx : 1 < x) (lt : x < y)
    (same : ∀ i < 3, (x+i).primeFactors = (y+i).primeFactors)
    (l : x ∣ y) (m : x+1 ∣ y+1) (r : x+2 ∣ y+2) :
    ¬ y+1 ∣ (x+1)^7 := by
  obtain ⟨s,lo,eq⟩ := dividing_gap hx lt same l m r
  apply center_seven_of_gap (s:=s) (by omega)
    (fun _ _ => centre_ne (by omega) lt same) m (by omega)
  have z : (x+1)^2-1 = x*(x+2) := Nat.sub_eq_of_eq_add (by ring)
  rw [z]
  have e := Nat.sub_add_cancel lt.le
  linarith only [eq,e]

#print axioms center_seven_of_gap
#print axioms center_seven
end ErdosWoods.Three.Benelux.Dividing
