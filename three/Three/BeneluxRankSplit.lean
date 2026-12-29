import Three.BeneluxQuotRank
import Three.BeneluxCenterDependence

/-!
# Separating the center from both endpoint supports

At s = 2 (N+1), the center quotient V is supported on N, and the
endpoint quotients on M = 2 N + 3. Removing the factors of 3 splits
any equality of power products into two equalities on disjoint supports.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Shared
namespace Five

/-- The largest divisor of n prime to three. -/
def away (n : ℕ) : ℕ := n / 3 ^ n.factorization 3

theorem split (n : ℕ) : 3^n.factorization 3 * away n = n :=
  Nat.ordProj_mul_ordCompl_eq_self _ _

theorem away_dvd (n : ℕ) : away n ∣ n := Nat.ordCompl_dvd _ _

theorem away_pos {n : ℕ} (h : 0<n) : 0 < away n := Nat.ordCompl_pos _ h.ne'

theorem away_coprime {n : ℕ} (h : 0<n) : (away n).Coprime 3 :=
  (Nat.coprime_ordCompl Nat.prime_three h.ne').symm

theorem away_eq {n : ℕ} (h : ¬3 ∣ n) : away n = n := by
  simp [away,Nat.factorization_eq_zero_of_not_dvd h]

theorem away_mul (a b : ℕ) : away (a*b) = away a * away b := Nat.ordCompl_mul _ _ _

theorem away_pow (a i : ℕ) : away (a^i) = away a ^ i := by
  induction i with
  | zero => rw [pow_zero,pow_zero,away_eq (by decide)]
  | succ i ih => rw [pow_succ,away_mul,ih,pow_succ]

theorem away_subset {a b : ℕ} (ha : 0<a) {p : ℕ} (hp : p.Prime) (d : p ∣ away a)
    (h : ∀ q : ℕ, q.Prime → q ∣ a → q ∣ b) : p ∣ away b := by
  have f := h p hp (d.trans (away_dvd a))
  rw [←split b] at f
  exact (hp.dvd_mul.mp f).resolve_left (fun e =>
    hp.not_dvd_one (by
      have g := Nat.dvd_gcd d (hp.dvd_of_dvd_pow e)
      rwa [(away_coprime ha).gcd_eq_one] at g))

/-- The support relation for the three quotients, together with the
center identity. -/
structure Frame (x y U V W N : ℕ) : Prop where
  hx : 1 < x
  lt : x < y
  same : ∀ i < 3, (x+i).primeFactors=(y+i).primeFactors
  left : y=x*U
  mid : y+1=(x+1)*V
  right : y+2=(x+2)*W
  hn : 1 < N
  gap : y-x=x*(x+1)*(x+2)*(N+1)

namespace Frame
variable {x y U V W N : ℕ} (F : Frame x y U V W N)
include F

theorem uvw : 1<U ∧ 1<V ∧ 1<W := by
  have := F.lt
  exact ⟨Nat.lt_of_mul_lt_mul_left (a:=x) (by rw [mul_one,←F.left];omega),
    Nat.lt_of_mul_lt_mul_left (a:=x+1) (by rw [mul_one,←F.mid];omega),
    Nat.lt_of_mul_lt_mul_left (a:=x+2) (by rw [mul_one,←F.right];omega)⟩

theorem eq : 2*(y-x)=x*(x+1)*(x+2)*(2*(N+1)) := by rw [F.gap];ring

theorem center : V+N=(N+1)*(x+1)^2 := by
  apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < x+1)
  linarith only [F.mid,F.gap,Nat.sub_add_cancel F.lt.le]

theorem center_support {p : ℕ} (hp : p.Prime) (dv : p ∣ V) : p ∣ N := by
  have dx := Nat.dvd_of_mem_primeFactors ((F.same 1 (by decide)).symm.subset
    (hp.mem_primeFactors (show p ∣ y+1 by rw [F.mid];exact dvd_mul_of_dvd_right dv _) (by omega)))
  apply (Nat.dvd_add_iff_right dv).mpr
  rw [F.center]
  exact dvd_mul_of_dvd_right (dvd_pow dx (by decide)) _

theorem outer_support {p : ℕ} (hp : p.Prime) (du : p ∣ U*W) : p ∣ 2*N+3 := by
  have h := (endpoint_support (Nat.zero_lt_of_lt F.hx) F.lt
    (F.same 0 (by decide)).symm.subset (F.same 2 (by decide)).symm.subset
    F.left F.right F.eq).2.2.2 p hp du
  rw [show 2*N+3=2*(N+1)+1 by ring]; exact h.1

theorem separated :
    (away V * away N).Coprime (U*W*(2*N+3)) := by
  obtain ⟨_,vp,_⟩ := F.uvw
  have hn := F.hn
  apply Nat.coprime_of_dvd
  intro p hp dc de
  have dn : p ∣ away N := (hp.dvd_mul.mp dc).elim
    (fun d => away_subset (by omega) hp d (fun _ => F.center_support)) id
  have dm : p ∣ 2*N+3 := (hp.dvd_mul.mp de).elim (F.outer_support hp) id
  have three := (Nat.dvd_add_iff_right
    (dvd_mul_of_dvd_right (dn.trans (away_dvd N)) 2)).mpr dm
  have one := Nat.dvd_gcd dn three
  rw [(away_coprime (show 0<N by omega)).gcd_eq_one] at one
  exact hp.not_dvd_one one

end Frame

end Five
end ErdosWoods.Three.Benelux.Shared
