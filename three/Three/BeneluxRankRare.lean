import Three.BeneluxRankGap
import Three.BeneluxTripleParity

/-!
# A sparse class of possible dependencies

Apart from a square or three times a square for N, the part of N
prime to three must be an odd power of order at least five of an
even integer. In that case 2¹⁰ · 3² divides N and V is a square.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
namespace ErdosWoods.Three.Benelux.Shared.Five

/-- Necessary arithmetic restrictions in the nonsquare branch. -/
structure Rare (X V N : ℕ) : Prop where
  jump : Jump X V N
  modulus : 2^10 * 3^2 ∣ N
  center : 24 ∣ X
  square : IsSquare V
  powers : ∃ P i j : ℕ, 2 ∣ P ∧ P % 3=1 ∧ 0 < i ∧ 5 ≤ j ∧ Odd j ∧ 3*i < j ∧
    8 ∣ P^i ∧ away V=(P^i)^2 ∧ away N=P^j

private theorem three_residue {P j : ℕ} (odd : Odd j) (res : P^j % 3=1) : P%3=1 := by
  obtain ⟨r,hr⟩ := odd
  rw [hr,pow_succ,pow_mul] at res
  rcases (show P%3=0 ∨ P%3=1 ∨ P%3=2 by omega) with h|h|h
  · rw [Nat.mul_mod,h,mul_zero] at res
    contradiction
  · exact h
  have t : P^2 ≡ 1 [MOD 3] := by rw [Nat.ModEq,Nat.pow_mod,h]
  have u := (t.pow r).mul_right P
  rw [one_pow,one_mul,Nat.ModEq,h,res] at u
  contradiction

private theorem square_of_eight {V t z D : ℕ} (ht : 8 ∣ t) (hz : t.Coprime z)
    (hd : 8 ∣ D) (eq : away V=t^2)
    (e : V+t^2*D=(t^2*D+1)*(t*z)^2) (tp : 0<t) : IsSquare V := by
  have no : ¬2 ∣ z := fun dz => Nat.prime_two.not_dvd_one (by
    rw [←hz.gcd_eq_one];exact Nat.dvd_gcd (by omega) dz)
  have r : z^2%8=1 := by
    rw [Nat.pow_mod]
    rcases (by omega : z%8=1 ∨ z%8=3 ∨ z%8=5 ∨ z%8=7) with h|h|h|h <;> rw [h]
  have s := split V
  rw [eq] at s
  have cut : 3^V.factorization 3 + D = (t^2*D+1)*z^2 := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos tp : 0<t^2)
    rw [mul_pow] at e
    linarith only [s,e]
  have one : 3^V.factorization 3 %8=1 := by
    have u := congrArg (·%8) cut
    have q : 8 ∣ t^2*D := dvd_mul_of_dvd_right hd _
    rw [Nat.mul_mod (t^2*D+1), r,show (t^2*D+1)%8=1 by omega] at u
    omega
  rcases Nat.even_or_odd (V.factorization 3) with ⟨k,hk⟩|⟨k,hk⟩
  · rw [hk,pow_add] at s
    exact ⟨3^k*t,by linarith only [s]⟩
  have u := ((show (3:ℕ)^2 ≡ 1 [MOD 8] by decide).pow k).mul_right 3
  rw [hk,pow_succ,pow_mul] at one
  rw [Nat.ModEq,one,one_pow,one_mul] at u
  contradiction

namespace Frame
variable {x y U V W N : ℕ} (F : Frame x y U V W N)
include F

private theorem rare_of_bounds {m n t z : ℕ} (jump : Jump (x+1) V N) (even : Even N)
    (ns : ¬ IsSquare (away N)) (eq : away V=t^2) (dx : x+1=t*z) (cz : t.Coprime z)
    (small : t^3 < away N) (mp : 0<m) (np : 0<n) (pow : away V^m=away N^n) :
    Rare (x+1) V N := by
  rw [eq,←pow_mul] at pow
  obtain ⟨P,a,b⟩ := Nat.exists_eq_pow_of_pow_eq_pow (Or.inl (Nat.mul_pos (by decide : 0<2) mp).ne') pow
  let i := n / (2*m).gcd n
  let j := 2*m / (2*m).gcd n
  change t=P^i at a
  change away N=P^j at b
  have np' := F.nontrivial
  have pp : 1<P := by
    by_contra! h
    have g := Nat.pow_le_pow_left h j
    rw [←b,one_pow] at g
    omega
  have ip : 0 < i := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,pow_zero] at a
    rw [a,one_pow] at pow
    exact (Nat.one_lt_pow np.ne' np').ne pow
  have tp : 0<t := by rw [a];exact Nat.pow_pos (by omega)
  have large : 3*i < j := by
    rw [a,b,←pow_mul,mul_comm i 3] at small
    exact (Nat.pow_lt_pow_iff_right pp).mp small
  have odd : Odd j := by
    rcases Nat.even_or_odd j with ⟨k,hk⟩|h
    · exact (ns ⟨P^k,by rw [b,hk,pow_add]⟩).elim
    exact h
  have high : 5≤j := by obtain ⟨_,_⟩ := odd;omega
  have ep : 2∣P := by
    have h := even.two_dvd
    rw [←split N,b] at h
    exact Nat.prime_two.dvd_of_dvd_pow
      ((Nat.prime_two.dvd_mul.mp h).resolve_left
        (fun d => (by decide : ¬2 ∣ 3) (Nat.prime_two.dvd_of_dvd_pow d)))
  have et : 2∣t := a.symm ▸ dvd_pow ep ip.ne'
  have ex : 2∣x+1 := dx.symm ▸ dvd_mul_of_dvd_left et z
  have ev : 4∣V := by
    have d := pow_dvd_pow_of_dvd et 2
    rw [←eq] at d
    exact d.trans (away_dvd V)
  have ey : 8∣y+1 := by rw [F.mid];exact Nat.mul_dvd_mul ex ev
  have tr := triple_mod_eight (Nat.zero_lt_of_lt F.hx)
    ((Nat.zero_lt_of_lt F.hx).trans F.lt) F.same
  have bx : 8∣x+1 := by omega
  have bt : 8∣t := by
    have q := Nat.prime_two.coprime_iff_not_dvd.mpr (show ¬2∣z from
      fun u => Nat.prime_two.not_dvd_one (by rw [←cz.gcd_eq_one];exact Nat.dvd_gcd et u))
    exact (q.pow_left 3).dvd_of_dvd_mul_right (by rw [←dx];exact bx)
  have pn : t^3 * P ∣ away N := by
    rw [a,b,←pow_mul,mul_comm i 3,←pow_succ]
    exact Nat.pow_dvd_pow P large
  have ten : 2^10 ∣ N := (Nat.mul_dvd_mul (pow_dvd_pow_of_dvd bt 3) ep).trans
    (pn.trans (away_dvd N))
  have red := jump.2.2.2
  rw [b] at red
  refine ⟨jump,(by decide : Nat.Coprime (2^10) (3^2)).mul_dvd_of_dvd_of_dvd
    ten (F.jump_divides jump),by have := jump.1;omega,?_,
    ⟨P,i,j,ep,three_residue odd red,ip,high,odd,large,by rw [←a];exact bt,
      by rw [←a];exact eq,b⟩⟩
  obtain ⟨r,hr⟩ := pn.trans (away_dvd N)
  let D := t*P*r
  have nd : N=t^2*D := by unfold D; rw [hr];ring
  exact square_of_eight bt cz (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left bt _) _) eq
    (by rw [←nd,←dx];exact F.center) tp

/-- All failures of independence have the stated sparse forms. -/
theorem sparse_alternative {i j k l r a b c d e : ℕ}
    (h : U^i*V^j*W^k*(2*N+3)^l*N^r = U^a*V^b*W^c*(2*N+3)^d*N^e) :
    (i=a ∧ j=b ∧ k=c ∧ l=d ∧ r=e) ∨
    (3 ∣ N ∧ (IsSquare (away N) ∨ Rare (x+1) V N)) := by
  rcases F.alternative h with ok|⟨m,n,mp,np,pow⟩
  · exact .inl ok
  by_cases ns : IsSquare (away N)
  · exact .inr ⟨F.need_three mp pow,.inl ns⟩
  rcases Nat.even_or_odd N with even|odd
  · rcases F.reduced_shape mp np pow with ⟨d,⟨⟨t,_,eq,_⟩,_⟩|⟨hi,hb⟩⟩
    · exact (ns ⟨t,by rw [eq,pow_two]⟩).elim
    rcases hb with ⟨t,_,eq,_⟩|⟨t,z,eq,dx,cp⟩|same
    · exact (ns ⟨t,by rw [eq,pow_two]⟩).elim
    · rcases le_total (away V) (away N) with le|le
      · have dv := powers_divide F.nontrivial mp pow le
        rcases F.jump_gap hi eq (show t ∣ x+1 from ⟨z,dx⟩) dv h with ok|small
        · exact .inl ok
        exact .inr ⟨d,.inr (F.rare_of_bounds hi even ns eq dx cp small mp np pow)⟩
      have dv := powers_divide (F.nontrivial.trans_le le) np pow.symm le
      exact .inl (F.jump_independent_of_divides hi
        (dv.trans (SquarePart.divides ⟨t,z,eq,dx,cp⟩)) h)
    have dn : away N ∣ (x+1)^2 := by
      apply (Nat.Coprime.of_dvd_left (away_dvd N) (by simp : N.Coprime (N+1))).dvd_of_dvd_mul_left
      rw [←F.center]
      exact dvd_add (by rw [←same];exact away_dvd V) (away_dvd N)
    exact .inl (F.jump_independent_of_divides hi dn h)
  exact .inl (F.independent_of_odd odd ns h)

/-- A multiplier-only test. Every exceptional nonsquare reduced
parameter is divisible by 2¹⁰ and is itself a proper odd power. -/
theorem independent_of_shape (ns : ¬ IsSquare (away N))
    (test : ¬ 2^10 * 3^2 ∣ N ∨
      ¬ ∃ P j : ℕ, 2 ∣ P ∧ P % 3 = 1 ∧ 5 ≤ j ∧ Odd j ∧ away N=P^j)
    {i j k l r a b c d e : ℕ}
    (h : U^i*V^j*W^k*(2*N+3)^l*N^r = U^a*V^b*W^c*(2*N+3)^d*N^e) :
    i=a ∧ j=b ∧ k=c ∧ l=d ∧ r=e := by
  rcases F.sparse_alternative h with ok|⟨_,sq|rare⟩
  · exact ok
  · exact (ns sq).elim
  obtain ⟨P,i,j,ev,res,_,hi,odd,_,_,_,eq⟩ := rare.powers
  exact (test.elim (· rare.modulus) (· ⟨P,j,ev,res,hi,odd,eq⟩)).elim

end Frame
#print axioms Frame.sparse_alternative
#print axioms Frame.independent_of_shape
end ErdosWoods.Three.Benelux.Shared.Five
