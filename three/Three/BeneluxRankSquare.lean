import Three.BeneluxRankProjection

/-!
# The smaller reduced factor is a square

In a putative five-term relation the reduced parts of N and V are
powers of one base. If the exponents differ, the smaller power is a
coprime factor of the square X². This gives the square itself, including
its full multiplicity in X², and not just a constraint on its primes.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Shared.Five

/-- A square divisor together with a coprime complement. -/
def SquarePart (D X : ℕ) : Prop :=
  ∃ t z : ℕ, D=t^2 ∧ X=t*z ∧ t.Coprime z

theorem SquarePart.divides {D X : ℕ} (h : SquarePart D X) : D ∣ X^2 := by
  obtain ⟨t,z,rfl,rfl,_⟩ := h
  rw [mul_pow]
  exact dvd_mul_right _ _

private theorem extract_square {p i j a b N X : ℕ} (lt : i<j)
    (cp : (p^i).Coprime 3) (dn : p^i ∣ N) (xp : 0<X)
    (eq : 3^a*p^i+3^b*p^j=(N+1)*X^2) : SquarePart (p^i) X := by
  have dx : p^i ∣ X^2 := by
    have cop : (p^i).Coprime (N+1) := Nat.Coprime.of_dvd_left dn (by simp)
    apply cop.dvd_of_dvd_mul_left
    rw [←eq]
    exact dvd_add (dvd_mul_left _ _) (dvd_mul_of_dvd_right (Nat.pow_dvd_pow p lt.le) _)
  obtain ⟨z,hz⟩ := dx
  have pn : 0 < p^i := Nat.pos_of_mul_pos_right (hz ▸ (Nat.pow_pos xp : 0 < X^2))
  have cut : 3^a+3^b*p^(j-i)=(N+1)*z := by
    apply Nat.eq_of_mul_eq_mul_left pn
    calc
      _ = 3^a*p^i+3^b*(p^i*p^(j-i)) := by ring
      _ = _ := by rw [←pow_add,Nat.add_sub_of_le lt.le,eq,hz]; ring
  have co : (p^i).Coprime z := by
    apply Nat.coprime_of_dvd
    intro q hq di dz
    have dp := hq.dvd_of_dvd_pow di
    have da : q ∣ 3^a := by
      apply (Nat.dvd_add_iff_left (dvd_mul_of_dvd_right
        (dvd_pow dp (show j-i≠0 by omega)) (3^b))).mpr
      rw [cut]
      exact dvd_mul_of_dvd_right dz _
    have h := Nat.dvd_gcd di (hq.dvd_of_dvd_pow da)
    rw [cp.gcd_eq_one] at h
    exact hq.not_dvd_one h
  obtain ⟨t,he⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr co.gcd_eq_one) hz.symm
  obtain ⟨u,hu⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr co.symm.gcd_eq_one)
    ((mul_comm z (p^i)).trans hz.symm)
  refine ⟨t,u,he,(Nat.pow_left_inj (by decide : 2≠0)).mp ?_,?_⟩
  · rw [hz,mul_pow,←he,←hu]
  exact Nat.Coprime.of_dvd ((dvd_pow_self t (by decide : 2≠0)).trans he.symm.dvd)
    ((dvd_pow_self u (by decide : 2≠0)).trans hu.symm.dvd) co

namespace Frame
variable {x y U V W N : ℕ} (F : Frame x y U V W N)
include F

theorem square_or_equal {m n : ℕ} (mp : 0<m)
    (pow : away V ^ m = away N ^ n) :
    (away N < away V ∧ SquarePart (away N) (x+1)) ∨
    (away V < away N ∧ SquarePart (away V) (x+1)) ∨ away V = away N := by
  obtain ⟨p,pv,pn⟩ := Nat.exists_eq_pow_of_pow_eq_pow (Or.inl mp.ne') pow
  let i := n / m.gcd n
  let j := m / m.gcd n
  change away V=p^i at pv
  change away N=p^j at pn
  have pp : 0<p := by
    by_contra! h
    have v := Nat.pow_le_pow_left (show p≤1 by omega) j
    rw [←pn,one_pow] at v
    exact F.nontrivial.not_ge v
  have va := split V
  have na := split N
  rw [pv] at va
  rw [pn] at na
  have eq := F.center
  conv_lhs at eq => rw [←va,←na]
  obtain ⟨_,vp,_⟩ := F.uvw
  have np := F.hn
  have dn : p^j ∣ N := pn ▸ away_dvd N
  rcases lt_trichotomy (away N) (away V) with h|h|h
  · have ji : j < i := by
      by_contra! bad
      exact h.not_ge (by rw [pn,pv];exact Nat.pow_le_pow_right pp bad)
    refine .inl ⟨h,?_⟩
    rw [pn]
    rw [add_comm] at eq
    exact extract_square ji (by rw [←pn];exact away_coprime (by omega)) dn (by omega) eq
  · exact .inr (.inr h.symm)
  have ij : i < j := by
    by_contra! bad
    exact h.not_ge (by rw [pn,pv];exact Nat.pow_le_pow_right pp bad)
  refine .inr (.inl ⟨h,?_⟩)
  rw [pv]
  exact extract_square ij (by rw [←pv];exact away_coprime (by omega))
    ((Nat.pow_dvd_pow p ij.le).trans dn) (by omega) eq

end Frame
end ErdosWoods.Three.Benelux.Shared.Five
