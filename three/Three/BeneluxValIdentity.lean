import Three.BeneluxDividing

/-!
# A simultaneous congruence at the two multiplier roots

Put D = s+1, u = V−1. The identity
2UW = 2u² + (D+3)u + 2D makes it possible to interpolate at D=u=0.
The polynomial Q below is divisible by the fifth power of any common
factor of D and u whose fifth power divides UW. At the other root it
is divisible by every common factor of (s−2)³ and V. The coprimality
of UW and V allows both divisibilities to be used at once.
-/

set_option autoImplicit false
set_option maxHeartbeats 900000
namespace ErdosWoods.Three.Benelux.Shared.Val

def Q (s V : ℕ) : ℕ :=
  (208*s-17)*(s-2)^3 + ((415*s-1752)*s^2+(2892*s-1016))*V

def endpoint (s U V W : ℕ) : ℕ :=
  Nat.gcd ((Nat.gcd (s+1) (V-1))^5) (U*W)

def center (s V : ℕ) : ℕ := Nat.gcd ((s-2)^3) V

private def cubic (D u : ℕ) : ℕ :=
  104*D^3 + 472*D^2*u + 832*D*u^2 + 600*u^3

private def pos (D u : ℕ) : ℕ :=
  2322*D + 1350*u + cubic D u

private def neg (D u : ℕ) : ℕ :=
  2025 + 841*D^2 + 1398*D*u + 900*u^2

private def error (D u : ℕ) : ℕ := u*(D+2*u)*cubic D u

private theorem error_dvd (D u : ℕ) : (D.gcd u)^5 ∣ error D u := by
  generalize ht : D.gcd u = t
  obtain ⟨a,da⟩ := (show t ∣ D by rw [←ht];exact Nat.gcd_dvd_left _ _)
  obtain ⟨b,db⟩ := (show t ∣ u by rw [←ht];exact Nat.gcd_dvd_right _ _)
  refine ⟨error a b,?_⟩
  rw [da,db]
  unfold error cubic
  ring

private theorem interpolate {s u r : ℕ} (lo : 5≤s)
    (eq : 2*r=2*(u+1)^2+s*(u+1+1)) :
    Q s (u+1) + (2*r*neg (s+1) u + error (s+1) u) = 2*r*pos (s+1) u := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le lo
  rw [eq]
  unfold Q pos neg error cubic
  rw [show 208*(5+t)-17 = 1023+208*t by omega,show 5+t-2 = 3+t by omega,
    show 415*(5+t)-1752=323+415*t by omega,show 2892*(5+t)-1016=13444+2892*t by omega]
  ring

theorem endpoint_dvd {s U V W : ℕ} (lo : 5≤s) (vp : 0<V)
    (eq : 2*(U*W)=2*V^2+s*(V+1)) :
    endpoint s U V W ∣ Q s V := by
  have d : endpoint s U V W ∣ 2*(U*W) :=
    dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) _
  have e : endpoint s U V W ∣ error (s+1) (V-1) :=
    (Nat.gcd_dvd_left _ _).trans (error_dvd _ _)
  have a := interpolate (u:=V-1) (r:=U*W) lo (by rw [Nat.sub_add_cancel vp];exact eq)
  rw [Nat.sub_add_cancel vp] at a
  apply (Nat.dvd_add_iff_left (dvd_add (dvd_mul_of_dvd_left d _) e)).mpr
  rw [a]
  exact dvd_mul_of_dvd_left d _

theorem center_dvd (s V : ℕ) : center s V ∣ Q s V :=
  dvd_add (dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) _)
    (dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) _)

theorem simultaneous {s U V W : ℕ} (lo : 5≤s) (vp : 0<V)
    (cop : (U*W).Coprime V) (eq : 2*(U*W)=2*V^2+s*(V+1)) :
    endpoint s U V W * center s V ∣ Q s V :=
  (Nat.Coprime.of_dvd (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _) cop).mul_dvd_of_dvd_of_dvd
    (endpoint_dvd lo vp eq) (center_dvd _ _)

theorem Q_pos {s : ℕ} (lo : 5≤s) (V : ℕ) : 0<Q s V := by
  unfold Q
  exact Nat.add_pos_left (Nat.mul_pos (by omega) (Nat.pow_pos (by omega))) _

theorem Q_upper {s V X : ℕ} (lo : 5≤s)
    (eq : 2*V+(s-2)=s*X^2) : 2*Q s V ≤ s^4*(416+415*X^2) := by
  have a := Nat.mul_le_mul (Nat.sub_le (208*s) 17)
    (Nat.pow_le_pow_left (Nat.sub_le s 2) 3)
  have b : (415*s-1752)*s^2+(2892*s-1016) ≤ 415*s^3 := by
    have f := congrArg (· *s^2) (Nat.sub_add_cancel (by omega : 1752≤415*s))
    have g := Nat.mul_le_mul_right s lo
    nlinarith only [f,g,Nat.sub_le (2892*s) 1016]
  unfold Q
  have v : 2*V≤s*X^2 := by omega
  linarith only [a,Nat.mul_le_mul_right V b,Nat.mul_le_mul_left (415*s^3) v]


/-- Reciprocal losses in the two interpolation orders. -/
def loss (s U V W : ℕ) : ℕ :=
  ((s+1)^5 / endpoint s U V W) * ((s-2)^3 / center s V)

theorem loss_eq (s U V W : ℕ) :
    loss s U V W * (endpoint s U V W * center s V) = (s+1)^5*(s-2)^3 := by
  have a : endpoint s U V W ∣ (s+1)^5 :=
    (Nat.gcd_dvd_left _ _).trans (pow_dvd_pow_of_dvd (Nat.gcd_dvd_left _ _) 5)
  have b : center s V ∣ (s-2)^3 := Nat.gcd_dvd_left _ _
  unfold loss
  rw [mul_mul_mul_comm,Nat.div_mul_cancel a,Nat.div_mul_cancel b]

theorem loss_bound {s U V W X : ℕ} (lo : 1154≤s) (large : 3≤X) (vp : 0<V)
    (cop : (U*W).Coprime V) (eq : 2*(U*W)=2*V^2+s*(V+1))
    (v : 2*V+(s-2)=s*X^2) :
    s^4 < 232 * X^2 * loss s U V W := by
  have q := Nat.le_of_dvd (Q_pos (by omega) _) (simultaneous (by omega) vp cop eq)
  have m := Nat.mul_le_mul_left (2*loss s U V W) q
  rw [mul_assoc,loss_eq] at m
  have r := Nat.mul_le_mul_left (loss s U V W) (Q_upper (by omega) v)
  have a : 576^3*s^8 ≤ 577^3*((s+1)^5*(s-2)^3) := by
    have h := Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.le_succ s) 5)
      (Nat.pow_le_pow_left (show 576*s≤577*(s-2) by omega) 3)
    linarith only [h]
  have sz := Nat.pow_le_pow_left large 2
  have pos : 0 < loss s U V W := by
    have h : 0 < loss s U V W * (endpoint s U V W * center s V) := by
      rw [loss_eq]
      exact Nat.mul_pos (by positivity) (Nat.pow_pos (by omega))
    exact Nat.pos_of_mul_pos_right h
  have sp : 0<s := by omega
  apply Nat.lt_of_mul_lt_mul_right (a:=s^4)
  have strict : 577^3*(416+415*X^2) < 2*576^3*232*X^2 := by omega
  have step := Nat.mul_lt_mul_of_pos_left strict (by positivity : 0 < s^4 * loss s U V W)
  linarith only [step,m,r,a]

end ErdosWoods.Three.Benelux.Shared.Val
