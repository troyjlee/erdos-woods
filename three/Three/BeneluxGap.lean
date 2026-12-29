import Three.Benelux
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two abc equations attached to a Benelux pair

For a < b, let U,V be the common factors at the two positions, in
either order, and let D = (b-a)/(UV). The two equations are
1 + b = b+1 and D + a(b+1)/(UV) = b(a+1)/(UV).
When D reaches the smaller odd radical and b > 2^4107, one equation
has quality strictly greater than 37/31. Both equations are primitive.
More generally this holds if K*D reaches the smaller full radical
and b exceeds K^4107.
-/

set_option autoImplicit false
set_option exponentiation.threshold 5000
set_option maxHeartbeats 1600000
namespace ErdosWoods.Three.Benelux

def rad (n : ℕ) : ℕ := n.primeFactors.prod id

private theorem rad_le {n m : ℕ} (pos : 0 < m)
    (hit : ∀ p : ℕ, p.Prime → p ∣ n → p ∣ m) : rad n ≤ m := by
  have sub : n.primeFactors ⊆ m.primeFactors := by
    intro p hp
    obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp hp
    exact Nat.mem_primeFactors.mpr ⟨pr, hit p pr dv, pos.ne'⟩
  exact Nat.le_of_dvd pos ((Finset.prod_dvd_prod_of_subset _ _ id sub).trans
    (Nat.prod_primeFactors_dvd _))

private theorem odd_le (n : ℕ) : rad n ≤ 2 * oddRad n := by
  unfold rad oddRad
  by_cases h : 2 ∈ n.primeFactors
  · rw [mul_comm]
    exact (Finset.prod_erase_mul n.primeFactors id h).symm.le
  · rw [Finset.erase_eq_of_notMem h]
    exact Nat.le_mul_of_pos_left _ (by decide)

/-- The numerical step. Here H and Q are the two radicals and C is
the sum in the second equation. -/
private theorem balance {a b C H Q U V D K : ℕ} (ha : 0 < a) (lt : a < b)
    (hu : 0 < U) (hv : 0 < V) (av : V ≤ a+1)
    (eq : D*U*V = b-a) (height : C*U*V = b*(a+1))
    (full : H ≤ U*V) (small : H ≤ K*D*V)
    (mix : Q*V^2 ≤ D*U*(a+1)*(b+1))
    (big : K^4107 < b) (high : b^31 ≤ H^37) :
    H ≤ K*C ∧ Q^37 < C^31 := by
  have bp : 0 < b := ha.trans lt
  have cp : 0 < C := by
    have h : 0 < C*U*V := height.symm ▸ Nat.mul_pos bp (Nat.succ_pos _)
    exact Nat.pos_of_mul_pos_right (Nat.pos_of_mul_pos_right h)
  have huH : U*H ≤ K*b := by
    calc U*H ≤ U*(K*D*V) := Nat.mul_le_mul_left _ small
         _ = K*(D*U*V) := by ring
         _ ≤ K*b := by rw [eq];exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have hh : H^2 ≤ K*b*V := by
    calc H^2 ≤ (U*V)*H := by rw [sq]; exact Nat.mul_le_mul_right _ full
         _ = U*H*V := by ring
         _ ≤ K*b*V := Nat.mul_le_mul_right _ huH
  have bc : b ≤ C*U := Nat.le_of_mul_le_mul_right
    ((Nat.mul_le_mul_left b av).trans_eq height.symm) hv
  refine ⟨Nat.le_of_mul_le_mul_left (huH.trans ((Nat.mul_le_mul_left K bc).trans_eq (by ring))) hu, ?_⟩
  have ch : C*H ≤ b^2 := by
    calc C*H ≤ C*(U*V) := Nat.mul_le_mul_left _ full
         _ = b*(a+1) := by rw [← mul_assoc, height]
         _ ≤ b^2 := by rw [sq]; exact Nat.mul_le_mul_left _ lt
  have qv : Q*V^2 ≤ b*C*U := by
    have fee : (b-a)*(b+1) ≤ b^2 := by
      have h := Nat.mul_le_mul_right (b+1) (show b-a+1 ≤ b by omega)
      nlinarith only [h]
    apply Nat.le_of_mul_le_mul_right _ hv
    calc Q*V^2*V ≤ D*U*(a+1)*(b+1)*V := Nat.mul_le_mul_right _ mix
         _ = D*U*V*(b+1)*(a+1) := by ring
         _ ≤ b^2*(a+1) := by rw [eq]; exact Nat.mul_le_mul_right _ fee
         _ = b*(C*U*V) := by rw [height]; ring
         _ = b*C*U*V := by ring
  have qh : Q*H^5 ≤ K^3*b^4*C := by
    calc Q*H^5 = Q*(H^2)^2*H := by ring
         _ ≤ Q*(K*b*V)^2*H := by gcongr
         _ = K^2*b^2*(Q*V^2)*H := by ring
         _ ≤ K^2*b^2*(b*C*U)*H := by gcongr
         _ = K^2*b^3*C*(U*H) := by ring
         _ ≤ K^2*b^3*C*(K*b) := by gcongr
         _ = K^3*b^4*C := by ring
  have room : K^111*b^5 < H^6 := by
    by_contra! h
    have bad : b^31 * (b^31)^5 ≤ (K^111*b^5)^37 := by
      calc b^31 * (b^31)^5 = (b^31)^6 := by ring
           _ ≤ (H^37)^6 := Nat.pow_le_pow_left high _
           _ = (H^6)^37 := by ring
           _ ≤ (K^111*b^5)^37 := Nat.pow_le_pow_left h _
    have rev : (K^111*b^5)^37 < b^31 * (b^31)^5 := by
      calc (K^111*b^5)^37 = K^4107*b^185 := by ring
           _ < b*b^185 := Nat.mul_lt_mul_of_pos_right big (by positivity)
           _ = b^31 * (b^31)^5 := by ring
    exact rev.not_ge bad
  apply Nat.lt_of_mul_lt_mul_right (a := H^191)
  calc Q^37*H^191 = (Q*H^5)^37*H^6 := by ring
       _ ≤ (K^3*b^4*C)^37*H^6 := by gcongr
       _ = K^111*b^148*(C*H)^6*C^31 := by ring
       _ ≤ K^111*b^148*(b^2)^6*C^31 := by gcongr
       _ = C^31*(b^31)^5*(K^111*b^5) := by ring
       _ < C^31*(b^31)^5*H^6 := Nat.mul_lt_mul_of_pos_left room (by positivity)
       _ ≤ C^31*(H^37)^5*H^6 := by gcongr
       _ = C^31*H^191 := by ring

private theorem column {m n : ℕ} (mn : 0 < m) (nn : 0 < n)
    (h : m.primeFactors = n.primeFactors) (p : ℕ) (pr : p.Prime)
    (d : p ∣ m ∨ p ∣ n) : p ∣ Nat.gcd m n := by
  have e : p ∣ m ↔ p ∣ n := by
    have eq : p ∈ m.primeFactors ↔ p ∈ n.primeFactors := by rw [h]
    simpa [Nat.mem_primeFactors, pr, mn.ne',nn.ne'] using eq
  exact Nat.dvd_gcd (d.elim id e.mpr) (d.elim e.mp id)

private theorem price {m n v f : ℕ} (hm : 0 < m) (hv : 0 < v)
    (hn : ∀ p : ℕ, p.Prime → p ∣ n → p ∣ v)
    (small : rad m ≤ f) : rad (m*n) ≤ f*v := by
  have pos : 0 < rad m := Nat.pos_of_dvd_of_pos (Nat.prod_primeFactors_dvd _) hm
  refine le_trans (b := rad m * v) (rad_le (by positivity) ?_) ?_
  · intro p pr hit
    rcases pr.dvd_mul.mp hit with l|r
    · have pd : p ∣ rad m := Finset.dvd_prod_of_mem id
        (Nat.mem_primeFactors.mpr ⟨pr,l,hm.ne'⟩)
      exact dvd_mul_of_dvd_left pd _
    · exact dvd_mul_of_dvd_right (hn p pr r) _
  · exact Nat.mul_le_mul_right _ small

private theorem reduced_rad {D U V r s t w J C i j : ℕ}
    (pd : 0 < D) (pu : 0 < U) (pt : 0 < t) (pw : 0 < w)
    (small : ∀ p : ℕ, p.Prime → (p ∣ r ∨ p ∣ s) → p ∣ U)
    (e : J*C = (r*s)*(t*w)) (ei : V*t = i) (ej : V*w = j) :
    rad (D*J*C)*V^2 ≤ D*U*i*j := by
  have h : rad (D*J*C) ≤ D*U*t*w := by
    apply rad_le (by positivity)
    intro p pr hit
    rw [mul_assoc D, e] at hit
    have d := pr.dvd_mul.mp hit
    simp only [pr.dvd_mul] at d ⊢
    rcases d with d | (dr | ds) | dt | dw
    · exact .inl (.inl (.inl d))
    · exact .inl (.inl (.inr (small p pr (.inl dr))))
    · exact .inl (.inl (.inr (small p pr (.inr ds))))
    · exact .inl (.inr dt)
    · exact .inr dw
  refine (Nat.mul_le_mul_right (V^2) h).trans_eq ?_
  rw [← ei, ← ej]
  ring

/-- The fresh product divides the quotient and therefore bounds it from below. -/
theorem fresh_le_gap {a b : ℕ} (lt : a < b) :
    fresh a b ≤ (b-a) / (Nat.gcd a b * Nat.gcd (a+1) (b+1)) := by
  have dv := dvd_trans (dvd_mul_right _ _) (gap_dvd a b)
  exact Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd (by omega) dv)
    (Nat.pos_of_dvd_of_pos dv (by omega))) (Nat.dvd_div_of_mul_dvd (gap_dvd a b))

/-- Keep the scale of the radical comparison in the height estimate. -/
theorem witness_scaled {a b K : ℕ} (hk : 0 < K) (ha : 0 < a) (lt : a < b) (hb : K^4107 < b)
    (left : a.primeFactors = b.primeFactors)
    (right : (a+1).primeFactors = (b+1).primeFactors)
    (bad : min (rad b) (rad (b+1)) ≤
      K * ((b-a) / (Nat.gcd a b * Nat.gcd (a+1) (b+1)))) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ x+y = z ∧ x.Coprime y ∧
      b^31 ≤ (K*z)^37 ∧ rad (x*y*z)^37 < z^31 := by
  let H := rad (b*(b+1))
  by_cases first : H^37 < (b+1)^31
  · refine ⟨1,b,b+1,by decide,ha.trans lt,Nat.add_comm 1 b,Nat.coprime_one_left _,?_,by simpa [H] using first⟩
    exact (Nat.pow_le_pow_left (show b ≤ K*(b+1) from (Nat.le_succ b).trans (Nat.le_mul_of_pos_left _ hk)) 31).trans
      (Nat.pow_le_pow_right (Nat.mul_pos hk (Nat.succ_pos b)) (by decide))
  have high : b^31 ≤ H^37 :=
    (Nat.pow_le_pow_left (Nat.le_succ b) 31).trans (le_of_not_gt first)
  let u := Nat.gcd a b
  let v := Nat.gcd (a+1) (b+1)
  let D := (b-a)/(u*v)
  have ua : u ∣ a := Nat.gcd_dvd_left _ _
  have ub : u ∣ b := Nat.gcd_dvd_right _ _
  have va : v ∣ a+1 := Nat.gcd_dvd_left _ _
  have vb : v ∣ b+1 := Nat.gcd_dvd_right _ _
  have pu := Nat.pos_of_dvd_of_pos ua ha
  have pv := Nat.pos_of_dvd_of_pos va (Nat.succ_pos _)
  have dv : u*v ∣ b-a := dvd_trans (dvd_mul_right _ _) (gap_dvd a b)
  have pd : 0 < D := Nat.div_pos (Nat.le_of_dvd (Nat.sub_pos_of_lt lt) dv) (Nat.mul_pos pu pv)
  have du : D*u*v = b-a := by
    rw [mul_assoc, mul_comm D]
    exact Nat.mul_div_cancel' dv
  let r := a/u
  let s := b/u
  let t := (a+1)/v
  let w := (b+1)/v
  let J := r*w
  let C := s*t
  have pr : 0 < r := Nat.div_pos (Nat.le_of_dvd ha ua) pu
  have ps : 0 < s := Nat.div_pos (Nat.le_of_dvd (ha.trans lt) ub) pu
  have pt : 0 < t := Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos a) va) pv
  have pw : 0 < w := Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos b) vb) pv
  have ur : u*r = a := Nat.mul_div_cancel' ua
  have us : u*s = b := Nat.mul_div_cancel' ub
  have vt : v*t = a+1 := Nat.mul_div_cancel' va
  have vw : v*w = b+1 := Nat.mul_div_cancel' vb
  have eq : D+J = C := by rw [Nat.add_comm]; exact (determinant lt).symm
  have cj : C*J = (r*s)*(t*w) := by unfold C J; ring
  have hc : C*u*v = b*(a+1) := by
    calc C*u*v = (u*s)*(v*t) := by unfold C; ring
         _ = b*(a+1) := by rw [us,vt]
  have cop : D.Coprime J := by
    have e : C.Coprime J := by
      apply Nat.coprime_mul_iff_left.mpr
      constructor <;> apply Nat.coprime_mul_iff_right.mpr
      · exact ⟨(Nat.coprime_div_gcd_div_gcd pu).symm, Nat.Coprime.of_dvd
          (Nat.div_dvd_of_dvd ub) (Nat.div_dvd_of_dvd vb) (by simp)⟩
      · exact ⟨Nat.Coprime.of_dvd (Nat.div_dvd_of_dvd va) (Nat.div_dvd_of_dvd ua) (by simp),
          Nat.coprime_div_gcd_div_gcd pv⟩
    exact Nat.coprime_add_self_left.mp (eq.symm ▸ e : (D+J).Coprime J)
  have cu := column ha (ha.trans lt) left
  have cv := column (Nat.succ_pos a) (Nat.succ_pos b) right
  have full : H ≤ u*v := by
    apply rad_le (Nat.mul_pos pu pv)
    intro p hp h
    rcases hp.dvd_mul.mp h with l|r
    · exact dvd_mul_of_dvd_left (cu p hp (.inr l)) _
    · exact dvd_mul_of_dvd_right (cv p hp (.inr r)) _
  have main : H ≤ K*C ∧ rad (D*J*C)^37 < C^31 := by
    rcases min_le_iff.mp bad with h|h
    · have h₁ : H ≤ K*D*v := price (ha.trans lt) pv
        (fun p hp d => cv p hp (.inr d)) h
      have sm : ∀ p : ℕ, p.Prime → (p ∣ r ∨ p ∣ s) → p ∣ u := by
        intro p hp hit
        exact cu p hp (hit.imp (fun d => d.trans (Nat.div_dvd_of_dvd ua))
          (fun d => d.trans (Nat.div_dvd_of_dvd ub)))
      have mix := reduced_rad pd pu pt pw sm ((mul_comm J C).trans cj) vt vw
      exact balance ha lt pu pv (Nat.le_of_dvd (Nat.succ_pos a) va) du hc full h₁ mix hb high
    · have h₁ : H ≤ K*D*u := by
        unfold H
        rw [Nat.mul_comm b (b+1)]
        exact price (Nat.succ_pos _) pu (fun p hp d => cu p hp (.inr d)) h
      have sm : ∀ p : ℕ, p.Prime → (p ∣ t ∨ p ∣ w) → p ∣ v := by
        intro p hp hit
        exact cv p hp (hit.imp (fun d => d.trans (Nat.div_dvd_of_dvd va))
          (fun d => d.trans (Nat.div_dvd_of_dvd vb)))
      have comm : J*C = (t*w)*(r*s) := by rw [mul_comm J,cj,mul_comm (r*s)]
      have mix := reduced_rad pd pv pr ps sm comm ur us
      have mix' := mix.trans (Nat.mul_le_mul (Nat.mul_le_mul_left (D*v) (Nat.le_succ a))
        (Nat.le_succ b))
      exact balance ha lt pv pu ((Nat.le_of_dvd ha ua).trans (Nat.le_succ a))
        (by rw [mul_right_comm]; exact du) (by rw [mul_right_comm]; exact hc)
        (by rw [mul_comm]; exact full) h₁ mix' hb high
  exact ⟨D,J,C,pd,Nat.mul_pos pr pw,eq,cop,high.trans (Nat.pow_le_pow_left main.1 _),main.2⟩

/-- If the reduced gap reaches the smaller odd radical, one of the two
primitive abc triples has quality strictly greater than 37/31. -/
theorem witness {a b : ℕ} (ha : 0 < a) (lt : a < b) (hb : 2^4107 < b)
    (left : a.primeFactors = b.primeFactors)
    (right : (a+1).primeFactors = (b+1).primeFactors)
    (bad : min (oddRad b) (oddRad (b+1)) ≤
      (b-a) / (Nat.gcd a b * Nat.gcd (a+1) (b+1))) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ x+y = z ∧ x.Coprime y ∧
      b^31 ≤ (2*z)^37 ∧ rad (x*y*z)^37 < z^31 := by
  apply witness_scaled (K:=2) (by decide) ha lt hb left right
  rcases min_le_iff.mp bad with l|r
  · exact min_le_iff.mpr (.inl ((odd_le _).trans (Nat.mul_le_mul_left 2 l)))
  · exact min_le_iff.mpr (.inr ((odd_le _).trans (Nat.mul_le_mul_left 2 r)))

#print axioms witness_scaled
#print axioms witness
end ErdosWoods.Three.Benelux
