import Match.CappedSite

/-!
# Summing the local charges of the positive square row
-/

set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section
namespace ErdosWoods.Three.SquareRate
open Comparison Comparison.Four Comparison.Four.Spectral Comparison.Orders Real Finset

variable {x y p g h n : ℕ}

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
    (cap : y+1∣(x+1)^(h+1)) (hh : 5≤h)
    (hg : g≤4) (dt : 2∣x → 2^g∣x*(x+2)) :
    h*(∑ p ∈ support y, (row.term y p .first:ℝ)*log p) +
      42625745960*log (y+1:ℕ) + h*3600000000*repeated 7 (y*(y+2)) ≤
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
    have cost := site pr hh hg (no_overlap pr) exp f le
    have eq : row.term y p .first = row.loss p .first
        ((y*(y+2)).factorization p,2*(y+1).factorization p) := by
      simp [Calibration.term,Row.ratio,Ratio.exponents,Nat.factorization_pow]
    rw [←eq] at cost
    exact mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr cost)
      (log_nonneg (by exact_mod_cast pr.one_le : (1:ℝ) ≤ p))
  have tot := sum_le_sum localCost
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ite,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat,
    add_mul,mul_assoc,sum_add_distrib,←mul_sum,ite_mul,zero_mul,sum_ite_eq',two,three,ite_true] at tot
  rw [value_sum (by positivity) atY,value_sum (by positivity) left,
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
    (cap : y+1∣(x+1)^(h+1)) (hh : 5≤h)
    (hg : g≤4) (dt : 2∣x → 2^g∣x*(x+2)) :
    (38134087880*h+42625745960) * log ((y:ℝ)+1) ≤
      (137167930090*h+42625745960) * log ((x:ℝ)+1) +
      h*(708267687684 + (extra g:ℝ)*log 2 + 188113127154*log 3
        - 3600000000*repeated 7 (y*(y+2))) := by
  have a := sum_site hx (by omega) same cap hh hg dt
  rw [Nat.cast_succ,Nat.cast_succ] at a
  have nn := Nat.cast_nonneg (α:=ℝ) h
  linarith only [a,mul_le_mul_of_nonneg_left (first_row big) nn,
    mul_le_mul_of_nonneg_left (upper_end hx) nn]

#print axioms sum_first
end ErdosWoods.Three.SquareRate
