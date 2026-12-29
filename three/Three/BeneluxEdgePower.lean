import Three.BeneluxEdgePell

/-!
# Powers on one side of the compressed identity

A modulus p^r+1 forces the full period 2r on p. When the even centre
has valuation v at p and r=2v, this turns the identity into a negative
Pell equation. Its only possible centre is the single prime power p^v.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Descent

private theorem period {p k r : ℕ} (hp : 1 < p) (hr : 0 < r) (hk : 0 < k)
    (h : p^r+1 ∣ p^k-1) : 2*r ∣ k := by
  have d : p^r+1 ∣ p^(2*r)-1 := by
    refine ⟨p^r-1,?_⟩
    rw [mul_comm 2, pow_mul]
    have f := Nat.sub_add_cancel (show 1 ≤ p^r from Nat.pow_pos (by omega))
    have := congrArg (fun n => (p^r+1)*n) f
    apply Nat.sub_eq_of_eq_add
    nlinarith only [this]
  have dd := Nat.dvd_gcd d h
  rw [Nat.pow_sub_one_gcd_pow_sub_one] at dd
  have n := Nat.gcd_pos_of_pos_right (2*r) hk
  have big : r < (2*r).gcd k := by
    have t := Nat.le_of_dvd (Nat.sub_pos_of_lt (one_lt_pow₀ hp n.ne')) dd
    by_contra! e
    have := Nat.pow_le_pow_right (show 0<p by omega) e
    omega
  obtain ⟨q,eq⟩ := Nat.gcd_dvd_left (2*r) k
  have one : q=1 := by
    by_contra! nq
    have t : 2 ≤ q := by
      by_contra! t
      rw [show q=0 by omega, mul_zero] at eq
      omega
    have := Nat.mul_le_mul_left ((2*r).gcd k) t
    omega
  rw [one,mul_one] at eq
  exact eq.dvd.trans (Nat.gcd_dvd_right _ _)

private theorem no_odd_base {p u v X : ℕ} (hp : ¬ 2 ∣ p) (he : 2 ∣ X)
    (eq : (p^u)^2 + (p^v)^2 = ((p^v)^2+1)*X^2) : False := by
  have div : 4 ∣ (p^u)^2 + (p^v)^2 := by
    rw [eq]
    exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd he 2) _
  have residue (k : ℕ) : (p^k)^2 % 4 = 1 := by
    have odd : ¬ 2 ∣ p^k := fun t => hp (Nat.prime_two.dvd_of_dvd_pow t)
    rw [Nat.pow_mod]
    rcases (show p^k % 4 = 1 ∨ p^k % 4 = 3 by omega) with e|e <;> rw [e]
  rw [Nat.dvd_iff_mod_eq_zero,Nat.add_mod,residue,residue] at div
  exact (by decide : (1+1)%4 ≠ 0) div

theorem even_centre_rigid {p k v x : ℕ} (hp : p.Prime)
    (hv : 0 < v) (hk : 0 < k) (hx : 0 < x) (he : 2 ∣ x) (dv : p^v ∣ x)
    (eq : p^k + (p^v)^2 = ((p^v)^2+1)*x^2) : x = p^v := by
  have per : 2 ∣ k := by
    have d : p^(v*2)+1 ∣ p^k-1 := by
      rw [pow_mul]
      refine ⟨x^2-1, ?_⟩
      have f := Nat.sub_add_cancel (show 1 ≤ x^2 from Nat.pow_pos hx)
      have := congrArg (fun n => ((p^v)^2+1)*n) f
      apply Nat.sub_eq_of_eq_add
      nlinarith only [eq,this]
    exact (dvd_mul_right _ _).trans (period hp.one_lt (by omega) hk d)
  obtain ⟨u,rfl⟩ := per
  rw [mul_comm 2, pow_mul] at eq
  have ep : 2 ∣ p := of_not_not (fun h => no_odd_base h he eq)
  by_contra neq
  have lt : p^v < x := lt_of_le_of_ne (Nat.le_of_dvd hx dv) (Ne.symm neq)
  have big : 2*v < u := by
    have t := Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left lt (by decide : 2≠0))
      (show 0<(p^v)^2+1 by omega)
    by_contra! h
    have pw := Nat.pow_le_pow_left (Nat.pow_le_pow_right hp.pos h) 2
    rw [mul_comm 2 v,pow_mul] at pw
    nlinarith only [eq,t,pw]
  obtain ⟨y,ey⟩ := dv
  have pu : p^u = p^v * p^(u-v) := by rw [←pow_add,Nat.add_sub_of_le (by omega)]
  have pell : (p^(u-v))^2+1 = ((p^v)^2+1)*y^2 := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (Nat.pow_pos hp.pos : 0<p^v) : 0<(p^v)^2)
    rw [ey,pu] at eq
    nlinarith only [eq]
  apply pell_excludes_double (Nat.pow_pos hp.pos) (Nat.pow_pos hp.pos) pell
  have de := mul_dvd_mul ep (dvd_refl (p^v))
  rw [←pow_succ'] at de
  exact de.trans (pow_dvd_pow _ (by omega))

#print axioms even_centre_rigid
end ErdosWoods.Three.Benelux.Descent
