import Match.QuotientRecords
import Match.ConcentrationRange

/-! # Counting all matches with divisibility at all three positions -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace ErdosWoods.Three
open QuotientCode SinglePrime Real Comparison.Orders

private theorem record_height {x y n : ℕ} (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (div : ∀ i<3, x+i∣y+i) (lim : x+1<2^n) :
    ∃ s V : ℕ, Record (x,y) s V ∧ s<2^(9328*n/15625+32) := by
  have xp : 0<x+1 := by omega
  have yp : 0<y+1 := by omega
  obtain ⟨s,lo,gap,_⟩ := high_data lt same div
  obtain ⟨V,v⟩ := div 1 (by decide)
  have vp : 0<V := Nat.pos_of_mul_pos_left (v ▸ yp)
  have form : 2*V+(s-2)=s*(x+1)^2 := by
    apply Nat.eq_of_mul_eq_mul_left xp
    linarith only [v,gap,Nat.sub_add_cancel lt.le,
      congrArg (fun n => (x+1)*n) (Nat.sub_add_cancel (show 2≤s by omega))]
  refine ⟨s,V,⟨by omega,vp,v,form,?_⟩,?_⟩
  · intro p pr d
    have dy : p∣y+1 := by rw [v];exact dvd_mul_of_dvd_right d _
    exact Nat.dvd_of_mem_primeFactors ((same 1 (by decide)).symm ▸ pr.mem_primeFactors dy yp.ne')
  have h := (heights lt same div gap).2.2
  have l := log_lt_log (by positivity : (0:ℝ)<(x:ℝ)+1)
    (show (x:ℝ)+1<2^n by exact_mod_cast lim)
  rw [log_pow,←level_def] at l
  have w := level_le (show 9328*n≤15625*(9328*n/15625)+15624 by omega)
  rw [level_mul,level_add,level_mul,level_def 15624] at w
  have sp : 0<s := by omega
  have goal : (s:ℝ)<2^(9328*n/15625+32) := by
    apply (log_lt_log_iff (by positivity) (by positivity)).mp
    rw [log_pow,←level_def,level_add,level_def 32]
    norm_num only [Nat.cast_ofNat] at w ⊢
    linarith only [h,l,w,log_two_gt_d9]
  exact_mod_cast goal

/-- Vary r and T to minimize the exponent. The prime support of the
excess is unrestricted, and all larger partners are counted together. -/
theorem match_dividing_count {S : Finset (ℕ × ℕ)} {n r T : ℕ}
    (members : ∀ a∈S, let x := a.1; let y := a.2;
      x<y ∧ (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) ∧
      (∀ i<3, x+i∣y+i) ∧ x+1<2^n)
    (cap : 9328*n/15625+32+2*n≤(r+2)*T) :
    let B := 9328*n/15625+32
    S.card≤B*2^(B+T+r) := by
  apply count_records (n:=n) cap
  rintro ⟨x,y⟩ h
  obtain ⟨lt,same,div,lim⟩ := members (x,y) h
  exact ⟨lim,record_height lt same div lim⟩

#print axioms match_dividing_count
end ErdosWoods.Three
