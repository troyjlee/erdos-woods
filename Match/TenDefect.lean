import Match.Ten

/-! # Size of the prime powers attaining the tenfold bound -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace ErdosWoods.Three
open Benelux

theorem match_center_ten_defect {x y : ℕ} (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (cap : y+1∣(x+1)^10) :
    let X := x+1
    let Y := y+1
    let D := X / X.gcd (X^10/Y)
    1<D ∧ D≤23170 ∧
    ∀ p : ℕ, p.Prime → p∣X → Y.factorization p=10*X.factorization p →
      p^(X.factorization p)∣D := by
  let X := x+1
  have xp : 0<X := by unfold X;omega
  obtain ⟨s,V,B,lo,form,prod,fresh,_,_,_,_,gap⟩ := center_data_gap lt same div
    (by decide : 0<1) (by decide : 9≤9*1) (by simpa using cap)
  have v : y+1=X*V := by
    unfold X
    linarith only [gap,Nat.sub_add_cancel lt.le,congrArg (fun n => (x+1)*n) form,
      congrArg (fun n => (x+1)*n) (Nat.sub_add_cancel (show 2≤s by omega))]
  have b : X^10/(y+1)=B := by
    have id : X^10=(y+1)*B := by rw [v,mul_assoc,prod,←pow_succ']
    rw [id,Nat.mul_div_cancel_left _ (by omega)]
  let D := X/X.gcd B
  let N := Dividing.Tenth.reducedGap s
  have ns : N<s := by unfold N Dividing.Tenth.reducedGap;split <;> omega
  have np : 0<N := by unfold N Dividing.Tenth.reducedGap;split <;> omega
  obtain ⟨dp,_,dn,R,_,co,rd,nr⟩ :=
    Dividing.Tenth.normalized_gap xp (by omega) form prod fresh
  change 1<D at dp
  change D.Coprime R at co
  have mass : D^8*R∣N^4 := (co.pow_left 8).mul_dvd_of_dvd_of_dvd
    (by rw [show 8=2*4 by decide,pow_mul];exact pow_dvd_pow_of_dvd dn _) rd
  have d8 : D^8<N^3 := by
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le N)
    calc
      _ < D^8*R := Nat.mul_lt_mul_of_pos_left nr (by positivity)
      _ ≤ N^4 := Nat.le_of_dvd (by positivity) mass
      _ = _ := by ring
  obtain ⟨sx,lim⟩ := gap_unital lt same div cap gap
  have upper : D^8<2^116 := ((d8.trans_le (Nat.pow_le_pow_left ns.le 3)).trans lim).trans_le
    ((Nat.mul_le_mul_left (2^69) sx.le).trans (by decide +kernel))
  have du : D≤23170 := by
    by_contra! ge
    exact upper.not_ge ((by decide +kernel : (2:ℕ)^116≤23171^8).trans
      (Nat.pow_le_pow_left (show 23171≤D by omega) _))
  change 1<X/X.gcd (X^10/(y+1)) ∧ X/X.gcd (X^10/(y+1))≤23170 ∧
    ∀ p : ℕ, p.Prime → p∣X → (y+1).factorization p=10*X.factorization p →
      p^(X.factorization p)∣X/X.gcd (X^10/(y+1))
  simp only [b]
  refine ⟨dp,du,?_⟩
  intro p pr _ pair
  have vp := Nat.pos_of_mul_pos_right (prod.symm ▸ (by positivity : 0<X^9))
  have gp := Nat.gcd_pos_of_pos_left B xp
  have vd : V∣D*X^8 := by
    refine Dvd.intro (B/X.gcd B) ?_
    have d : D*X.gcd B=X := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
    apply Nat.eq_of_mul_eq_mul_right gp
    rw [mul_assoc,Nat.div_mul_cancel (Nat.gcd_dvd_right _ _),prod,mul_right_comm D,d,←pow_succ']
  have pos : 0<D := by omega
  have le := (Nat.factorization_le_iff_dvd vp.ne' (by positivity)).mpr vd p
  rw [Nat.factorization_mul pos.ne' (by positivity),Nat.factorization_pow,
    Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul] at le
  change (y+1).factorization p=10*X.factorization p at pair
  rw [v,Nat.factorization_mul xp.ne' vp.ne',Finsupp.add_apply] at pair
  exact (pr.pow_dvd_iff_le_factorization pos.ne').mpr (show X.factorization p≤D.factorization p by omega)

#print axioms match_center_ten_defect
end ErdosWoods.Three
