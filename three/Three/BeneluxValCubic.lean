import Three.BeneluxValLoss

/-!
# Simultaneous cubics, with a third congruence modulo the multiplier

Put D = s+1 and K = s−2. For the polynomial T = K³+(5s²+s+23)V,
the identity 2UW = 2V²+s(V+1) gives a third-order zero at D = V−1 = 0.
The sizes of T and of D³K³ alone save three powers of s. The sign of
the congruence of their ratio modulo s saves one further power.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000
namespace ErdosWoods.Three.Benelux.Shared.Val

def T (s V : ℕ) := (s-2)^3 + (5*s^2+s+23)*V

def ends (s U V W : ℕ) := (((s+1).gcd (V-1))^3).gcd (U*W)
def debt (s U V W : ℕ) := ((s+1)^3 / ends s U V W) * ((s-2)^3 / center s V)

private def err (D u : ℕ) := D^3 + 5*D^2*u + u*(D+2*u)*(2*D+6*u)

private theorem interpolate {s u r : ℕ} (lo : 2≤s)
    (eq : 2*r=2*(u+1)^2+s*(u+1+1)) :
    T s (u+1) + 2*r*(2*(s+1)+6*u) = 2*r*9 + err (s+1) u := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le lo
  rw [eq]
  unfold T err
  rw [show 2+t-2=t by omega]
  ring

private theorem err_dvd (D u : ℕ) : (D.gcd u)^3 ∣ err D u := by
  generalize ht : D.gcd u = t
  obtain ⟨a,da⟩ := (show t ∣ D by rw [←ht];exact Nat.gcd_dvd_left _ _)
  obtain ⟨b,db⟩ := (show t ∣ u by rw [←ht];exact Nat.gcd_dvd_right _ _)
  refine ⟨err a b,?_⟩
  rw [da,db]
  unfold err
  ring

theorem debt_eq (s U V W : ℕ) :
    debt s U V W * (ends s U V W * center s V) = (s+1)^3*(s-2)^3 := by
  have a : ends s U V W ∣ (s+1)^3 :=
    (Nat.gcd_dvd_left _ _).trans (pow_dvd_pow_of_dvd (Nat.gcd_dvd_left _ _) 3)
  have b : center s V ∣ (s-2)^3 := Nat.gcd_dvd_left _ _
  unfold debt
  rw [mul_mul_mul_comm,Nat.div_mul_cancel a,Nat.div_mul_cancel b]

namespace Frame
variable {x y s U V W : ℕ} (F : Frame x y s U V W)
include F

theorem cubic_dvd : ends s U V W * center s V ∣ T s V := by
  have lo := F.lower
  have vp := F.quotients.2.1
  apply (Nat.Coprime.of_dvd (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _) F.coprime).mul_dvd_of_dvd_of_dvd
  · have d : ends s U V W ∣ 2*(U*W) := dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) _
    have e : ends s U V W ∣ err (s+1) (V-1) :=
      (Nat.gcd_dvd_left _ _).trans (err_dvd _ _)
    have a := interpolate (u:=V-1) (r:=U*W) (by omega : 2≤s)
      (by rw [Nat.sub_add_cancel vp.le];exact F.identity)
    rw [Nat.sub_add_cancel vp.le] at a
    apply (Nat.dvd_add_iff_left (dvd_mul_of_dvd_left d (2*(s+1)+6*(V-1)))).mpr
    rw [a]
    exact dvd_add (dvd_mul_of_dvd_left d _) e
  exact dvd_add (Nat.gcd_dvd_left _ _) (dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) _)

theorem cubic_congruence {m L : ℕ} (eq : (s+1)^3*(s-2)^3*m = T s V * L) :
    s ∣ 16*m+30*L := by
  have lo := F.lower
  have a : s ∣ 2*((s+1)^3*(s-2)^3+8)*m := by
    apply dvd_mul_of_dvd_left
    apply dvd_mul_of_dvd_right
    rw [←mul_pow]
    generalize hp : (s+1)*(s-2) = P
    have pp : 2 ≤ P := by
      rw [←hp]
      exact Nat.le_trans (by decide : 2 ≤ 1*2) (Nat.mul_le_mul (by omega) (by omega))
    have e : P^3+8=(P+2)*(P*(P-2)+4) := by
      linarith only [congrArg (fun z => (P+2)*P*z) (Nat.sub_add_cancel pp)]
    rw [e]
    apply dvd_mul_of_dvd_left
    exact ⟨s-1,by
      rw [←hp]
      obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (by omega:2≤s)
      rw [show 2+t-1=1+t by omega,show 2+t-2=t by omega];ring⟩
  have b : 2*T s V = 30 + s*(2*((s-2)*(s-4)+4)+2*(5*s+1)*V+23*x*(x+2)) := by
    have z := F.positions.2.1
    unfold T
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (by omega:4≤s)
    rw [show 4+r-2=2+r by omega,show 4+r-4=r by omega]
    linarith only [z]
  have e : 2*((s+1)^3*(s-2)^3+8)*m =
      (16*m+30*L)+s*((2*((s-2)*(s-4)+4)+2*(5*s+1)*V+23*x*(x+2))*L) := by
    linarith only [eq,congrArg (· * L) b]
  rw [e] at a
  exact (Nat.dvd_add_iff_left (dvd_mul_right _ _)).mpr a

theorem small_quotient {m L : ℕ} (lp : 0<L) (eq : (s+1)^3*(s-2)^3*m = T s V * L) :
    10*s^3*m < 27*(x+1)^2*L := by
  have lo := F.lower
  have hx := F.hx
  have sp : 0<s := by omega
  have a : 576^3*s^6 ≤ 577^3*((s+1)^3*(s-2)^3) := by
    have h := Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.le_succ s) 3)
      (Nat.pow_le_pow_left (show 576*s≤577*(s-2) by omega) 3)
    linarith only [h]
  have b : 100*(5*s^2+s+23) ≤ 501*s^2 := by nlinarith only [lo]
  have c : 200*T s V ≤ s^3*(200+501*(x+1)^2) := by
    have v : 2*V≤s*(x+1)^2 := Nat.le_trans (Nat.le_add_right _ _) F.middle.le
    unfold T
    linarith only [Nat.mul_le_mul_right (2*V) b,Nat.mul_le_mul_left (501*s^2) v,
      Nat.pow_le_pow_left (Nat.sub_le s 2) 3]
  have d : 10*577^3*(200+501*(x+1)^2) < 27*200*576^3*(x+1)^2 := by
    have := Nat.pow_le_pow_left (show 3≤x+1 by omega) 2
    omega
  apply Nat.lt_of_mul_lt_mul_left (a:=200*576^3*s^3)
  have p := Nat.mul_le_mul_right m a
  rw [mul_assoc (577^3),eq] at p
  linarith only [p,Nat.mul_le_mul_right L c,Nat.mul_lt_mul_of_pos_right d
    (by positivity : 0<s^3*L)]

theorem debt_bound :
    ∃ m : ℕ, (s+1)^3*(s-2)^3*m = T s V * debt s U V W ∧
      s ∣ 16*m+30*debt s U V W ∧ 10*s^3*m < 27*(x+1)^2*debt s U V W := by
  obtain ⟨m,eq⟩ := F.cubic_dvd
  have lo := F.lower
  have dp : 0 < debt s U V W := by
    apply Nat.pos_of_mul_pos_right (b:=ends s U V W * center s V)
    rw [debt_eq]
    exact Nat.mul_pos (by positivity) (Nat.pow_pos (by omega))
  have q : (s+1)^3*(s-2)^3*m = T s V * debt s U V W := by
    rw [←debt_eq s U V W,mul_assoc,←eq,mul_comm]
  exact ⟨m,q,F.cubic_congruence q,F.small_quotient dp q⟩

end Frame
end ErdosWoods.Three.Benelux.Shared.Val
