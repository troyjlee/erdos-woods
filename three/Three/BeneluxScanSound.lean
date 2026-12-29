import Three.BeneluxScanNarrow
import Three.BeneluxScanBounds
import Three.BeneluxScanBands
import Three.BeneluxScanRows

/-!
# Completeness of the interval tests at reverse exponent 43

The two inequalities in narrow restrict the square quotient for a
whole interval of cube bases. Combining them with bounds on K from
the square base lets the kernel skip some square lists altogether.
-/

set_option autoImplicit false
set_option exponentiation.threshold 3264000
set_option maxHeartbeats 2000000
namespace ErdosWoods.Three.Benelux.Search43
namespace Scan

private theorem base_lower {lo A K : ℕ} (a : 2 ≤ A)
    (loK : A^525*lo^700 ≤ 2^1112*K^17) (up : K ≤ 4*A^85) :
    lo^700 ≤ 2^1146*A^920 := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (by omega : 0 < A) (n:=525))
  calc
    _ ≤ 2^1112*K^17 := loK
    _ ≤ 2^1112*(2^2*A^85)^17 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left up _)
    _ = A^525*(2^1146*A^920) := by
      rw [mul_pow,←pow_mul,←pow_mul,←mul_assoc,←pow_add,mul_left_comm (A^525),←pow_add]

private theorem base_upper {hi A K R I : ℕ} (pi : 0 < I)
    (id : (A*I)^85 = K*R^2)
    (save : K*R^8 < 2^710 ∨ (K < 2^193 ∧ R < 2^91))
    (bound : K^9*A^75 ≤ 2^151*hi^540) :
    A ≤ 21 ∨ A^1095 ≤ 2^2281*hi^540 := by
  have u := Nat.pow_le_pow_left (Nat.le_mul_of_pos_right A pi) 85
  rw [id] at u
  rcases save with full|⟨k,r⟩
  · right
    have h : A^340 ≤ K^3*2^710 := by
      calc
        _ = (A^85)^4 := by rw [←pow_mul]
        _ ≤ (K*R^2)^4 := Nat.pow_le_pow_left u _
        _ = K^3*(K*R^8) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ full.le
    calc
      _ = (A^340)^3*A^75 := by rw [←pow_mul,←pow_add]
      _ ≤ (K^3*2^710)^3*A^75 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h _)
      _ = 2^2130*(K^9*A^75) := by rw [mul_pow,←pow_mul,←pow_mul,mul_comm (K^_),mul_assoc]
      _ ≤ 2^2130*(2^151*hi^540) := Nat.mul_le_mul_left _ bound
      _ = _ := by rw [←mul_assoc,←pow_add]
  · left
    have t : A^85 < 22^85 := lt_of_le_of_lt
      (u.trans (Nat.mul_le_mul k.le (Nat.pow_le_pow_left r.le 2))) (by decide)
    exact Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_left (by decide : 85 ≠ 0)).mp t)

theorem filters {lo hi A C I K R : ℕ} (a : 2 ≤ A) (pi : 0 < I)
    (id : (A*I)^85 = K*R^2) (up : K ≤ 4*A^85)
    (save : K*R^8 < 2^710 ∨ (K < 2^193 ∧ R < 2^91))
    (l : lo ≤ C) (h : C ≤ hi)
    (n : (C ≤ 28 ∨ A^525*C^700 ≤ 2^1112*K^17) ∧ K^9*A^75 ≤ 2^151*C^540) :
    possible lo hi A = true ∧ window lo hi A K = true := by
  have upper := n.2.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 540))
  have u := base_upper pi id save upper
  simp only [possible,window,Bool.and_eq_true,Bool.or_eq_true,Nat.ble_eq]
  rcases n.1 with low|low
  · exact ⟨⟨.inl (l.trans low),u⟩,.inl (l.trans low),upper⟩
  have loK := le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left l 700)) low
  exact ⟨⟨.inr (base_lower a loK up),u⟩,.inr loK,upper⟩

private theorem reject {lo hi A C M K L d : ℕ} (l : lo ≤ C) (h : C ≤ hi)
    (a : 2 ≤ A) (aa : A ≤ 232)
    (hs : (M,K) ∈ squares A) (hc : L ∈ cubes C)
    (ok : block lo hi = true)
    (wins : possible lo hi A = true ∧ window lo hi A K = true)
    (dd : d=1 ∨ d=2) (cop : A.Coprime C) (one : d*L % A = d^3 % A)
    (two : d*K % C = d^2 % C ∨ (d*K+d^2) % C = 0)
    (close : K^2 ≤ 4*L) (rem : (L/K+7) % M ≤ 14) : False := by
  let ks := (squares A).filter fun u => window lo hi A u.2
  have row : (M,K) ∈ ks := List.mem_filter.mpr ⟨hs,wins.2⟩
  have ne : ks.isEmpty = false := List.isEmpty_eq_false_iff.mpr
    (List.ne_nil_of_mem row)
  have b := List.all_eq_true.mp ok (A-2) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel a] at b
  change (!possible lo hi A || ks.isEmpty ||
    (List.range (hi+1-lo)).all fun t => pair A (lo+t) ks) = true at b
  simp only [wins.1,ne,Bool.not_true,Bool.false_or] at b
  have c := List.all_eq_true.mp b (C-lo) (List.mem_range.mpr (by omega))
  rw [Nat.add_sub_of_le l] at c
  have valid : atGap A C d ks (cubes C) = true := by
    simp only [pair,cop.gcd_eq_one,Nat.beq_refl,Bool.not_true,Bool.false_or,Bool.and_eq_true] at c
    rcases dd with rfl|rfl
    · exact c.1
    · exact c.2
  have good := List.all_eq_true.mp valid (M,K) row
  have yes : second C d K = true := by
    simpa only [second,Bool.or_eq_true,Nat.beq_eq] using two
  simp only [yes,Bool.not_true,Bool.false_or] at good
  have pass : first A d L = true := by simpa only [first,Nat.beq_eq] using one
  have result := List.all_eq_true.mp good L (List.mem_filter.mpr ⟨hc,pass⟩)
  simp only [clear,Bool.or_eq_true,Nat.ble_eq] at result
  rw [pow_two] at close
  omega

/-- Every counterexample survives all filters in a checked interval. -/
theorem exhaust {x y i j k : ℕ} (hx : 0 < x) (lt : x < y)
    (same : ∀ n < 3, (x+n).primeFactors = (y+n).primeFactors)
    (hi : i < 3) (hj : j < 3) (hk : k < 3)
    (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k)
    (sq : y+i ∣ (x+i)^2) (cube : y+j ∣ (x+j)^3) (seven : y+k ∣ (x+k)^7)
    (ok : ∀ {c : ℕ}, 2 ≤ c → c < 3531 → ∃ lo hi, lo ≤ c ∧ c ≤ hi ∧ block lo hi = true) :
    ¬ (x+i ∣ (y+i)^43 ∧ x+j ∣ (y+j)^43 ∧ x+k ∣ (y+k)^43) := by
  intro back
  obtain ⟨A,C,D,E,I,J,d,K,L,a,aa,c,cc,pi,pj,dv,ev,k,l,sk,cl,kl,ku,ll,lu,ks,ls,both,idK,idL,
    dd,cop,one,two,close,rem⟩ := joint_boxes hx lt same hi hj hk ij jk ik sq cube seven back
  have pd := Nat.pos_of_dvd_of_pos dv (Nat.pow_pos (by omega : 0 < A))
  have pe := Nat.pos_of_dvd_of_pos ev (Nat.pow_pos (by omega : 0 < C))
  have pr : 0 < D*I^42 := Nat.mul_pos pd (Nat.pow_pos pi)
  have ps : 0 < E^2*J^42 := Nat.mul_pos (Nat.pow_pos pe) (Nat.pow_pos pj)
  have joint := lt_of_le_of_lt (Nat.le_mul_of_pos_right _
    (Nat.mul_pos (Nat.pow_pos (n:=38400) pr) (Nat.pow_pos (n:=25500) ps))) both
  have high := (Tight.height hx lt same hi hj hk ij jk ik sq cube seven).1
  have low := Tight.square_cube_sharp hx lt high.le hi hj ij sq cube
  have split := Tight.uniform_height hx lt hi hj ij sq cube
  have bounds := sizes hx lt hi hj sk cl kl joint low split
  have le := (Nat.pow_le_pow_left (Nat.le_mul_of_pos_right A pi) 85).trans_eq idK
  have pay := pressure hx lt hi hj sk cl kl both le idL
  have zu : L ≤ C^128*J := by
    rw [l,show C^128=C^2*(C^42)^3 by ring]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.div_le_self _ _) _))
  have narrowK := narrow c pj kl zu idL ls bounds.2.2 pay
  have divK : A^42=A^42/D*D := (Nat.div_mul_cancel
      (dv.trans (pow_dvd_pow _ (by decide : 41 ≤ 42)))).symm
  have ip := (cap_square a pi pd divK k kl ks).1
  have up : K ≤ 4*A^85 := by
    rw [k,show A^85=A*(A^42)^2 by ring,mul_comm 4]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.div_le_self _ _) _)) ip
  obtain ⟨lo,hi,lower,upper,pass⟩ := ok c (Nat.lt_succ_of_le cc)
  have wins := filters a pi idK up ks lower upper narrowK
  exact reject lower upper a aa (mem_square a aa pi dv k kl ku ks)
    (mem_cube c cc pj ev l ll lu ls) pass wins dd cop one two close rem

#print axioms exhaust
end Scan
end ErdosWoods.Three.Benelux.Search43
