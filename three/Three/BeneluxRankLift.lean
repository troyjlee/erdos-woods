import Three.BeneluxRankRare
import Mathlib.NumberTheory.Multiplicity

/-!
# The valuation-one obstruction at three

If N=3T², removing the whole common square leaves the possibility
X=3ʰT. An equality of reduced powers would force
Pᵐ+1 = (3Pˡ+1)3^(2h−1), m>2l. Lifting the exponent at three
bounds the last factor by m(P+1), too small.
-/

set_option autoImplicit false
set_option maxHeartbeats 750000

namespace ErdosWoods.Three.Benelux.Shared.Five

private theorem power_cost {P d : ℕ} (hp : 5≤P) (hd : 3≤d) :
    (P+1)*4*(2*d-1) ≤ P^d := by
  induction d,hd using Nat.le_induction with
  | base =>
    have t := Nat.pow_le_pow_left hp 2
    nlinarith [Nat.mul_le_mul_left P t]
  | succ d hd ih =>
    rw [pow_succ]
    have h := Nat.mul_le_mul ih hp
    rw [show 2*(d+1)-1=(2*d-1)+2 by omega]
    nlinarith [Nat.mul_le_mul_left (P+1) (by omega : 1≤2*d-1)]

theorem impossible_lift {P m l h : ℕ} (hp : 1<P)
    (lp : 0<l) (gt : 2*l < m) (hp3 : 0<h)
    (eq : P^m+1=(3*P^l+1)*3^h) (red : P^l%3=1) (oh : Odd h) : False := by
  have three : 3 ∣ P^m+1 := by
    rw [eq];exact dvd_mul_of_dvd_right (dvd_pow_self _ hp3.ne') _
  have two : P%3=2 := by
    by_contra bad
    rcases (by omega : P%3=0 ∨ P%3=1) with t|t
    · have d : 3∣P^m := dvd_pow (by omega) (by omega)
      omega
    have z := (show P ≡ 1 [MOD 3] from t).pow m
    rw [one_pow,Nat.ModEq] at z
    omega
  have val : P^2 ≡ 1 [MOD 3] := by rw [Nat.ModEq,Nat.pow_mod,two]
  have odd : Odd m := by
    rcases Nat.even_or_odd m with ⟨r,hr⟩|odd
    · have t := val.pow r
      rw [←pow_mul,show 2*r=m by omega,one_pow,Nat.ModEq] at t
      omega
    exact odd
  have l2 : 2≤l := by
    by_contra! t
    rw [show l=1 by omega,pow_one] at red
    omega
  have big : 5≤P := by
    by_contra! bad
    have e := (Nat.pow_dvd_pow 2 l2)
    have u := (Nat.pow_dvd_pow 2 (show 2 ≤ m by omega))
    rw [show P=2 by omega] at eq
    obtain ⟨r,hr⟩ := oh
    have a := (show (3:ℕ)^2 ≡ 1 [MOD 4] by decide).pow r
    have b := a.mul_right 3
    rw [←pow_mul,←pow_succ,←hr,one_pow,one_mul,Nat.ModEq] at b
    have q := congrArg (·%4) eq
    rw [Nat.mul_mod (3*2^l+1),b] at q
    rw [show (3*2^l+1)%4=1 by omega] at q
    omega
  have lift : 3^h ≤ (P+1)*m := by
    have t := Nat.emultiplicity_pow_add_pow Nat.prime_three (by decide)
      (show 3 ∣ P+1 by omega) (by omega) odd
    rw [one_pow,←emultiplicity_mul Nat.prime_three.prime] at t
    have d : 3^h ∣ (P+1)*m := by
      rw [pow_dvd_iff_le_emultiplicity,←t,←pow_dvd_iff_le_emultiplicity,eq]
      exact dvd_mul_left _ _
    exact Nat.le_of_dvd (Nat.mul_pos (by omega) (by omega)) d
  let d := m-l
  have dl : l+d=m := by unfold d;omega
  have low : (P+1)*4*m ≤ P^d :=
    (Nat.mul_le_mul_left _ (show m ≤ 2*d-1 by omega)).trans (power_cost big (by omega))
  have u : 3*P^l+1 ≤ 4*P^l := by have := Nat.one_le_pow l P (by omega);omega
  have t := Nat.mul_le_mul u lift
  have t' := Nat.mul_le_mul_left (P^l) low
  rw [←dl,pow_add] at eq
  linarith only [eq,t,t']

namespace Frame
variable {x y U V W N : ℕ} (F : Frame x y U V W N)
include F

theorem no_small_complement {m n : ℕ} (mp : 0<m)
    (pow : away V ^ m = away N ^ n) (gt : away N^3<away V)
    (sq : IsSquare (away N)) (dx : 3 ∣ x+1) (d9 : ¬9 ∣ N) :
    away (x+1)^2 ≠ away N := by
  intro bad
  have n3 := F.need_three mp pow
  have np := Nat.zero_lt_of_lt F.hn
  have vp := Nat.zero_lt_of_lt F.uvw.2.1
  have ord : N.factorization 3=1 := by
    have l := (Nat.prime_three.pow_dvd_iff_le_factorization np.ne' (k:=1)).mp (by rw [pow_one];exact n3)
    have u := mt (Nat.prime_three.pow_dvd_iff_le_factorization np.ne' (k:=2)).mpr d9
    omega
  have nine : 9 ∣ V+N := by
    rw [F.center]
    exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd dx 2) _
  have vord : V.factorization 3=1 := by
    have l := (Nat.prime_three.pow_dvd_iff_le_factorization vp.ne' (k:=1)).mp (by rw [pow_one];omega)
    have u := mt (Nat.prime_three.pow_dvd_iff_le_factorization vp.ne' (k:=2)).mpr (by omega)
    omega
  obtain ⟨P,hv,hn⟩ := Nat.exists_eq_pow_of_pow_eq_pow (Or.inl mp.ne') pow
  let k := n / m.gcd n
  let l := m / m.gcd n
  change away V=P^k at hv
  change away N=P^l at hn
  have g := F.nontrivial
  have pp : 1<P := by
    by_contra! h
    have t := Nat.pow_le_pow_left h l
    rw [←hn,one_pow] at t
    omega
  have lp : 0<l := by by_contra! lz;rw [Nat.eq_zero_of_le_zero lz,pow_zero] at hn;omega
  rw [hv,hn,←pow_mul] at gt
  have lt := (Nat.pow_lt_pow_iff_right pp).mp gt
  have on := split N
  have ov := split V
  rw [ord,pow_one,hn] at on
  rw [vord,pow_one,hv] at ov
  have red : P^l%3=1 := by
    obtain ⟨t,ht⟩ := sq
    rw [←hn,ht,Nat.mul_mod]
    have co := Nat.prime_three.coprime_iff_not_dvd.mp (away_coprime np).symm
    have nd : ¬3 ∣ t := fun d => co (by rw [ht];exact dvd_mul_of_dvd_left d t)
    rcases (show t%3=1 ∨ t%3=2 by omega) with e|e <;> rw [e]
  let r := (x+1).factorization 3
  have rp : 1≤r := (Nat.prime_three.pow_dvd_iff_le_factorization (by omega : x+1≠0) (k:=1)).mp
    (by rw [pow_one];exact dx)
  have eq : (x+1)^2=3^(2*r)*P^l := by
    rw [mul_comm 2 r,pow_mul,←hn,←bad,←mul_pow]
    exact congrArg (·^2) (split (x+1)).symm
  apply impossible_lift pp lp (show 2*l < k-l by omega) (show 0<2*r-1 by omega) _ red
    ⟨r-1,by omega⟩
  have h := F.center
  rw [eq,←on,←ov] at h
  apply Nat.eq_of_mul_eq_mul_left (by positivity : 0<3*P^l)
  calc
    _ = 3*(P^l*P^(k-l))+3*P^l := by ring
    _ = _ := by
      rw [←pow_add,Nat.add_sub_of_le (by omega : l≤k),h]
      conv_rhs => rw [mul_assoc 3, mul_comm (P^l),←mul_assoc]
      have ht : 3^(2*r-1)*3=3^(2*r) := by rw [←pow_succ,Nat.sub_add_cancel (by omega)]
      rw [←ht]
      ring

end Frame
#print axioms Frame.no_small_complement
end ErdosWoods.Three.Benelux.Shared.Five
