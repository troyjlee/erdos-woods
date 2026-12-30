import Match.CappedLoss

/-! # Recovering the common divisor of the two complementary center factors

Write Y = XV and assume YZ divides X^(h+1), with Z dividing V^k.
When 5(k+1) ≤ h, the first row pays the additional charge of log Z.
This includes Z = gcd(V^k, X^h/V). For h ≥ 15 we may take k = 2.
-/

set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section
namespace ErdosWoods.Three.SquareRate.Extra
open Comparison Comparison.Four Comparison.Four.Spectral Comparison.Orders Real Finset

variable {x y p g h k V Z n : ℕ}

private theorem extra_term {a b e u z : ℕ} (pr : p.Prime) (hh : 5*(k+1)≤h) (hg : g≤4)
    (dis : a=0 ∨ b=0) (exp : 0<a → 0<e) (two : p=2 → 0<a → g≤e)
    (hu : 0<b → 0<u) (div : z≤k*(b-u)) (cap : b+z≤(h+1)*u) :
    h * row.loss p .first (a,2*b) + 42625745960*b + 42625745960*z +
      h*(3600000000*Rates.repeats 7 p a) ≤
    h*(47271092065*e) + 42625745960*(h+1)*u +
      h*(if p=2 then extra g else 0) + h*(if p=3 then 188113127154 else 0) := by
  by_cases hb : b=0
  · have hz : z=0 := by simp [hb] at div;exact div
    simp only [hz,mul_zero,add_zero]
    exact site pr (by omega) hg dis exp two (by omega)
  have bu := hu (by omega)
  have q : h*(4262574596*(12-2*b))+42625745960*b+42625745960*z ≤
      42625745960*(h+1)*u := by
    by_cases large : 6≤b
    · rw [show 12-2*b=0 by omega]
      linarith only [cap]
    have a : 12-2*b+2*b=12 := by omega
    have c : b-1+1=b := by omega
    have less := div.trans (Nat.mul_le_mul_left k (show b-u≤b-1 by omega))
    linarith only [Nat.mul_le_mul_left (h+1) bu,less,Nat.mul_le_mul_right (b-1) hh,
      congrArg (fun n:ℕ => h*n) a,congrArg (fun n:ℕ => h*n) c,c]
  have part : p=2 ∨ p=3 ∨ 5≤p := by
    have := pr.two_le
    have n4 : p≠4 := by rintro rfl; exact (by decide : ¬Nat.Prime 4) pr
    omega
  have ha := dis.resolve_right hb
  subst a
  have d : row.loss p .first (0,2*b) ≤ 4262574596*(12-2*b) +
      ((if p=2 then extra g else 0)+(if p=3 then 188113127154 else 0)) := by
    rcases part with rfl|rfl|big
    · simp [row,Thousand.catalog,Thousand.shape50,Calibration.loss,Calibration.special,
        Row.square,hb]
    · simp [row,Thousand.catalog,Thousand.shape50,Calibration.loss,Calibration.special,hb]
      omega
    simp [row,Thousand.catalog,Thousand.shape50,Calibration.loss,Calibration.L,Calibration.V,big,hb]
  rw [show Rates.repeats 7 p 0=0 by simp [Rates.repeats]]
  linarith only [q,Nat.mul_le_mul_left h d,Nat.zero_le (h*e)]

private theorem value_sum (hn : 0<n) (cover : n.primeFactors ⊆ support y) :
    (∑ p ∈ support y, (n.factorization p:ℝ)*log p) = log n := by
  rw [log_sum hn]
  symm
  apply sum_subset cover
  intro p hp miss
  have pr := Nat.prime_of_mem_primeFactors hp
  have e := Nat.factorization_eq_zero_of_not_dvd (show ¬p∣n from
    fun h => miss (pr.mem_primeFactors h hn.ne'))
  simp [e]

private theorem no_overlap (pr : p.Prime) :
    (y*(y+2)).factorization p=0 ∨ (y+1).factorization p=0 := by
  by_cases e : (y*(y+2)).factorization p=0
  · exact .inl e
  right
  apply Nat.factorization_eq_zero_of_not_dvd
  intro a
  have c := dvd_pow a (by decide : 2≠0)
  rw [show (y+1)^2=y*(y+2)+1 by ring] at c
  exact pr.not_dvd_one ((Nat.dvd_add_right (Nat.dvd_of_factorization_pos e)).mp c)

private theorem sum_site (hx : 0<x) (hy : 0<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (mid : y+1=(x+1)*V) (zp : 0<Z) (div : Z∣V^k)
    (cap : (y+1)*Z∣(x+1)^(h+1)) (hh : 5*(k+1)≤h)
    (hg : g≤4) (dt : 2∣x → 2^g∣x*(x+2)) :
    h*(∑ p ∈ support y, (row.term y p .first:ℝ)*log p) +
      42625745960*log (y+1:ℕ) + 42625745960*log Z + h*3600000000*repeated 7 (y*(y+2)) ≤
    h*47271092065*log (x*(x+2):ℕ) + 42625745960*(h+1:ℝ)*log (x+1:ℕ) +
      h*(extra g:ℝ)*log 2 + h*188113127154*log 3 := by
  have be : block y ≠ 0 := by unfold block;positivity
  have d : y*(y+2)∣block y := ⟨(y+1)*(y+3),by unfold block;ring⟩
  have m : y+1∣block y := term_dvd_block y (by decide : 1<4)
  have ends : (x*(x+2)).primeFactors=(y*(y+2)).primeFactors := by
    rw [Nat.primeFactors_mul (by positivity) (by positivity),
      Nat.primeFactors_mul (by positivity) (by positivity),same 2 (by decide)]
    rw [show x.primeFactors=y.primeFactors from same 0 (by decide)]
  have left : (x*(x+2)).primeFactors ⊆ support y := by
    rw [ends]
    exact Nat.primeFactors_mono d be
  have right : (x+1).primeFactors ⊆ support y := by
    rw [same 1 (by decide)]
    exact Nat.primeFactors_mono m be
  have atY : (y+1).primeFactors ⊆ support y := Nat.primeFactors_mono m be
  have vp : 0<V := Nat.pos_of_mul_pos_left (mid ▸ (by omega : 0<y+1))
  have zsub : Z.primeFactors ⊆ support y := by
    intro p hp
    obtain ⟨pr,pd,_⟩ := Nat.mem_primeFactors.mp hp
    have f := pr.dvd_of_dvd_pow (pd.trans div)
    exact atY (pr.mem_primeFactors (by rw [mid];exact dvd_mul_of_dvd_right f _) (by positivity))
  obtain ⟨_,_,h₂⟩ := at_two hy
  obtain ⟨_,_,h₃⟩ := at_three hy
  have two : 2∈support y := small_mem hy Nat.prime_two h₂
  have three : 3∈support y := small_mem hy Nat.prime_three h₃
  have localCost (p : ℕ) (hp : p∈support y) := by
    have pr := Nat.prime_of_mem_primeFactors hp
    have exp (ha : 0<(y*(y+2)).factorization p) :
        0<(x*(x+2)).factorization p := by
      have e := pr.mem_primeFactors (Nat.dvd_of_factorization_pos ha.ne') (by positivity)
      exact pr.factorization_pos_of_dvd (by positivity) (Nat.dvd_of_mem_primeFactors
        (ends.symm.subset e))
    have f (eq : p=2) (ha : 0<(y*(y+2)).factorization p) :
        g≤(x*(x+2)).factorization p := by
      subst p
      have dv := Nat.dvd_of_factorization_pos (exp ha).ne'
      exact (Nat.prime_two.pow_dvd_iff_le_factorization (by positivity)).mp
        (dt (by rcases Nat.prime_two.dvd_mul.mp dv with a|a <;> omega))
    have le := (Nat.factorization_le_iff_dvd (by positivity) (by positivity)).mpr cap p
    rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul] at le
    rw [Nat.factorization_mul (by positivity) zp.ne',Finsupp.add_apply] at le
    have hu (b : 0<(y+1).factorization p) : 0<(x+1).factorization p := by
      have z := pr.mem_primeFactors (Nat.dvd_of_factorization_pos b.ne') (by positivity)
      exact pr.factorization_pos_of_dvd (by positivity)
        (Nat.dvd_of_mem_primeFactors ((same 1 (by decide)).symm.subset z))
    have dv := (Nat.factorization_le_iff_dvd zp.ne' (pow_ne_zero k vp.ne')).mpr div p
    rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul] at dv
    have diff : (y+1).factorization p - (x+1).factorization p = V.factorization p := by
      rw [mid,Nat.factorization_mul (by positivity) vp.ne',Finsupp.add_apply, Nat.add_sub_cancel_left]
    rw [←diff] at dv
    have cost := extra_term pr hh hg (no_overlap pr) exp f hu dv le
    have eq : row.term y p .first = row.loss p .first
        ((y*(y+2)).factorization p,2*(y+1).factorization p) := by
      simp [Calibration.term,Row.ratio,Ratio.exponents,Nat.factorization_pow]
    rw [←eq] at cost
    exact mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr cost)
      (log_nonneg (by exact_mod_cast pr.one_le : (1:ℝ) ≤ p))
  have tot := sum_le_sum localCost
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ite,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat,
    add_mul,mul_assoc,sum_add_distrib,←mul_sum,ite_mul,zero_mul,sum_ite_eq',two,three,ite_true] at tot
  rw [value_sum (by positivity) atY,value_sum zp zsub,value_sum (by positivity) left,
    value_sum (by positivity) right,sum_repeated hy d] at tot
  linarith only [tot]

private theorem first_row (big : 3*2^72 ≤ y) :
    38134087880 * log ((y:ℝ)+1) ≤ 708267687684 +
      ∑ p ∈ support y, (row.term y p .first:ℝ)*log p := by
  have ready : Row.Ready y row.cut := ⟨le_trans (by decide) big,big⟩
  obtain ⟨R,nn,rf,law⟩ := rowTransfer.height.rows.six .n50 y ready
  have bound := law .first
  have z : (∑ p ∈ support y, (refundAt y p .first:ℝ)*R p) ≤
      ∑ p ∈ support y, R p := by
    refine sum_le_sum (fun p _ => ?_)
    unfold refundAt measured
    split <;> simp [nn p]
  have e : log (Row.ratio y .first).b = 2*log ((y:ℝ)+1) := by
    change log (((y+1)^2:ℕ):ℝ) = _
    rw [Nat.cast_pow,log_pow,Nat.cast_ofNat,Nat.cast_succ]
  rw [e,sum_add_distrib] at bound
  change (19067043940:ℕ)* (2*log ((y:ℝ)+1)) ≤ (574422591872:ℕ) +
    ((∑ p ∈ support y, (row.term y p .first:ℝ)*log p) +
    (∑ p ∈ support y, (refundAt y p .first:ℝ)*R p)) at bound
  change (∑ p ∈ support y, R p) ≤ (133845095812:ℕ) at rf
  norm_num only [Nat.cast_ofNat] at bound rf
  linarith only [bound,z,rf]

theorem sum_first (hx : 0<x) (big : 3*2^72≤y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (mid : y+1=(x+1)*V) (zp : 0<Z) (div : Z∣V^k)
    (cap : (y+1)*Z∣(x+1)^(h+1)) (hh : 5*(k+1)≤h)
    (hg : g≤4) (dt : 2∣x → 2^g∣x*(x+2)) :
    (38134087880*h+42625745960) * log ((y:ℝ)+1) + 42625745960*log Z ≤
      (137167930090*h+42625745960) * log ((x:ℝ)+1) +
      h*(708267687684 + (extra g:ℝ)*log 2 + 188113127154*log 3
        - 3600000000*repeated 7 (y*(y+2))) := by
  have a := sum_site hx (by omega) same mid zp div cap hh hg dt
  rw [Nat.cast_succ,Nat.cast_succ] at a
  have nn := Nat.cast_nonneg (α:=ℝ) h
  linarith only [a,mul_le_mul_of_nonneg_left (first_row big) nn,
    mul_le_mul_of_nonneg_left (upper_end hx) nn]

#print axioms sum_first
end ErdosWoods.Three.SquareRate.Extra
