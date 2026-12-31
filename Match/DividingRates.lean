import Match.DividingCount

/-! # Uniform bounds for the number of all-dividing pairs -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 1200
namespace ErdosWoods.Three

private theorem linear_exp {t k K : ℕ} (base : (K+1)*t≤2^K) (high : K≤k) :
    (k+1)*t≤2^k := by
  induction k,high using Nat.le_induction with
  | base => exact base
  | succ k _ ih =>
    rw [pow_succ,Nat.succ_mul]
    have a : t≤(k+1)*t := Nat.le_mul_of_pos_left _ (by omega)
    omega

private theorem compress {S : Finset (ℕ × ℕ)} {n r t K k : ℕ}
    (members : ∀ a∈S, let x := a.1; let y := a.2;
      x<y ∧ (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) ∧
      (∀ i<3, x+i∣y+i) ∧ x+1<2^n)
    (base : (K+1)*t≤2^K) (tp : 0<t) (high : K≤n/t)
    (cover : let B := 9328*n/15625+32; B≤n ∧ n/t+B+(B+2*n+(r+1))/(r+2)+r≤k) :
    S.card≤2^k := by
  let B := 9328*n/15625+32
  let T := (B+2*n+(r+1))/(r+2)
  have q : B+2*n≤(r+2)*T := by
    have a := Nat.mod_add_div (B+2*n+(r+1)) (r+2)
    have b := Nat.mod_lt (B+2*n+(r+1)) (by omega : 0<r+2)
    unfold T
    omega
  have f := match_dividing_count members q
  have le : B≤2^(n/t) := by
    have gt : n<(n/t+1)*t := (Nat.div_lt_iff_lt_mul tp).mp (by omega)
    exact cover.1.trans (gt.le.trans (linear_exp base high))
  calc
    _ ≤ B*2^(B+T+r) := f
    _ ≤ 2^(n/t)*2^(B+T+r) := Nat.mul_le_mul_right _ le
    _ ≤ 2^k := by
      rw [←pow_add,←add_assoc,←add_assoc]
      exact Nat.pow_le_pow_right (by decide) cover.2

theorem match_dividing_rates {S : Finset (ℕ × ℕ)} {n : ℕ}
    (members : ∀ a∈S, let x := a.1; let y := a.2;
      x<y ∧ (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) ∧
      (∀ i<3, x+i∣y+i) ∧ x+1<2^n) :
    (220≤n → S.card≤2^(n-1)) ∧
    (1000≤n → S.card≤2^(3*n/4)) ∧
    (4096≤n → S.card≤2^(2*n/3)) ∧
    (1200000≤n → S.card≤2^(3*n/5)) := by
  refine ⟨fun l => ?_,fun l => ?_,fun l => ?_,fun l => ?_⟩
  · apply compress (K:=8) (t:=27) (r:=22) members (by decide) (by decide) (by omega)
    dsimp;omega
  · apply compress (K:=11) (t:=90) (r:=49) members (by decide) (by decide) (by omega)
    dsimp;omega
  · apply compress (K:=13) (t:=300) (r:=101) members (by decide) (by decide) (by omega)
    dsimp;omega
  · apply compress (K:=24) (t:=50000) (r:=1763) members (by decide) (by decide) (by omega)
    dsimp;omega

theorem match_dividing_sample {S : Finset (ℕ × ℕ)}
    (members : ∀ a∈S, let x := a.1; let y := a.2;
      x<y ∧ (∀ i<3, (x+i).primeFactors=(y+i).primeFactors) ∧
      (∀ i<3, x+i∣y+i) ∧ x+1<2^1000) : S.card≤2^739 := by
  exact le_trans (match_dividing_count (n:=1000) (r:=49) (T:=52) members (by decide))
    (by decide +kernel)

#print axioms match_dividing_sample
#print axioms match_dividing_rates
end ErdosWoods.Three
