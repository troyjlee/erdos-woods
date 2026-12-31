import Match.FinePair

/-! # Recovering eleven excess powers at each endpoint

For each endpoint, either a single prime gives the full credit or no
truncation occurs and the entire quotient is counted. At the shared
prime 2 one of the endpoints has valuation exactly one, so its credit
is zero and adding the credits never overcounts.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace ErdosWoods.Three.FinePair
open Comparison.Four Comparison.Four.Spectral Comparison.Orders Real Finset

variable {m n p x y : ℕ}

private theorem growth_all (hn : 0 < n) (same : n.primeFactors=m.primeFactors)
    (lo : 0 < p) (pr : ∀ q : ℕ, q.Prime → q∣m → p≤q)
    (big : p^11*n≤m) : 11*log p ≤ allRepeated 11 m := by
  have hm := lt_of_lt_of_le (by positivity : 0<p^11*n) big
  by_cases high : ∃ q ∈ m.primeFactors, 12≤m.factorization q
  · obtain ⟨q,hq,hk⟩ := high
    have up := pr q (Nat.prime_of_mem_primeFactors hq) (Nat.dvd_of_mem_primeFactors hq)
    have l := log_le_log (by positivity : (0:ℝ)<p) (show (p:ℝ)≤q by exact_mod_cast up)
    have le : (min (m.factorization q-1) 11:ℕ) * log q ≤ allRepeated 11 m :=
      single_le_sum (f := fun t => (min (m.factorization t-1) 11:ℕ)*log t)
        (fun _ ht => mul_nonneg (Nat.cast_nonneg _)
          (log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors ht).one_le))) hq
    rw [min_eq_right (by omega : 11≤m.factorization q-1),Nat.cast_ofNat] at le
    linarith
  have low (q : ℕ) (hq : q∈m.primeFactors) :
      (m.factorization q:ℝ)*log q ≤ log q + (min (m.factorization q-1) 11:ℕ)*log q := by
    obtain ⟨prime,dv,ne⟩ := Nat.mem_primeFactors.mp hq
    have pos := prime.factorization_pos_of_dvd ne dv
    have u : m.factorization q<12 :=
      lt_of_not_ge fun h => high ⟨q,prime.mem_primeFactors dv ne,h⟩
    have eq : m.factorization q = 1+min (m.factorization q-1) 11 := by omega
    conv_lhs => rw [eq,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
  have total := sum_le_sum low
  rw [sum_add_distrib,←log_sum hm,←log_rad_sum,show rad m = rad n by simp [rad,same]] at total
  have goal := log_le_log (by positivity : (0:ℝ)<(p:ℝ)^11*n)
    (show (p:ℝ)^11*n≤m by exact_mod_cast big)
  rw [log_mul (by positivity) (by positivity),log_pow,Nat.cast_ofNat] at goal
  unfold allRepeated
  linarith only [total,goal,log_rad_le hn]

private theorem extended (d : m∣n) (hn : 0<n) :
    allRepeated 11 m =
      ∑ p∈n.primeFactors, (min (m.factorization p-1) 11:ℕ)*log p := by
  apply sum_subset (Nat.primeFactors_mono d hn.ne')
  intro p hp miss
  have z : m.factorization p=0 := by
    by_contra bad
    exact miss ((Nat.prime_of_mem_primeFactors hp).mem_primeFactors
      (Nat.dvd_of_factorization_pos bad) (Nat.pos_of_dvd_of_pos d hn).ne')
  simp [z]

private theorem add_end (hy : 0<y) :
    allRepeated 11 y + allRepeated 11 (y+2) ≤ allRepeated 11 (y*(y+2)) := by
  rw [extended (dvd_mul_right _ (y+2)) (by positivity),
    extended (dvd_mul_left (y+2) y) (by positivity),←sum_add_distrib]
  refine sum_le_sum fun p hp => ?_
  have pv := Nat.prime_of_mem_primeFactors hp
  have either : y.factorization p≤1 ∨ (y+2).factorization p≤1 := by
    by_contra! b
    have d₁ := (pv.pow_dvd_iff_le_factorization hy.ne').mpr (show 2≤y.factorization p from b.1)
    have d₂ := (pv.pow_dvd_iff_le_factorization (by omega : y+2≠0)).mpr
      (show 2≤(y+2).factorization p from b.2)
    have u := Nat.le_of_dvd (by decide : 0<2) ((Nat.dvd_add_right d₁).mp d₂)
    have z := Nat.pow_le_pow_left pv.two_le 2
    omega
  rw [Nat.factorization_mul hy.ne' (by omega),Finsupp.add_apply,←add_mul,←Nat.cast_add]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega))
    (log_nonneg (by exact_mod_cast pv.one_le))

theorem ends (hx : 0<x) (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (wide : 5^11*(x+2)≤y) :
    (log (rad (x*(x+2))) ≤ 2*log ((x:ℝ)+1) ∧
      11*(log 3+log 5)≤allRepeated 11 (y*(y+2))) ∨
    (log (rad (x*(x+2)))+2*log 2 ≤ 2*log ((x:ℝ)+1) ∧
      22*log 2≤allRepeated 11 (y*(y+2))) := by
  have hy : 0<y := by omega
  have eq : x.primeFactors=y.primeFactors := same 0 (by decide)
  have l (p : ℕ) (lo : 0<p) (hi : p≤5) (pr : ∀ q : ℕ, q.Prime → q∣y → p≤q) :=
    growth_all hx eq lo pr (le_trans (Nat.mul_le_mul (Nat.pow_le_pow_left hi 11)
      (show x≤x+2 by omega)) wide)
  have r (p : ℕ) (lo : 0<p) (hi : p≤5) (pr : ∀ q : ℕ, q.Prime → q∣y+2 → p≤q) :=
    growth_all (by omega : 0<x+2) (same 2 (by decide)) lo pr
      (le_trans (Nat.mul_le_mul_right (x+2) (Nat.pow_le_pow_left hi 11))
      (show 5^11*(x+2)≤y+2 by omega))
  have both := add_end hy
  by_cases even : 2 ∣ y
  · right
    have ex : 2∣x := Nat.dvd_of_mem_primeFactors
      (eq.symm.subset (Nat.prime_two.mem_primeFactors even hy.ne'))
    have dx : 8∣x*(x+2) := by
      rcases (show 4∣x ∨ 4∣x+2 by omega) with h|h
      · exact Nat.mul_dvd_mul h (by omega : 2∣x+2)
      exact Nat.mul_dvd_mul (by omega : 2∣x) h
    refine ⟨(log_rad_eight (by positivity) dx).trans (upper_end hx),?_⟩
    have left := l 2 (by decide) (by decide) (fun _ h _ => h.two_le)
    have right := r 2 (by decide) (by decide) (fun _ h _ => h.two_le)
    norm_num only [Nat.cast_ofNat] at left right
    linarith only [left,right,both]
  left
  refine ⟨(log_rad_le (by positivity : 0<x*(x+2))).trans (upper_end hx),?_⟩
  have three {n : ℕ} (o : ¬2∣n) (q : ℕ) (hq : q.Prime) (d : q∣n) : 3≤q := by
    have := hq.two_le
    by_contra! a
    exact o ((show q=2 by omega) ▸ d)
  have five {n : ℕ} (o : ¬2∣n) (t : ¬3∣n) (q : ℕ) (hq : q.Prime) (d : q∣n) : 5≤q := by
    have a := three o q hq d
    have b : q≠4 := by rintro rfl;exact (by decide : ¬Nat.Prime 4) hq
    by_contra! low
    exact t ((show q=3 by omega) ▸ d)
  rcases (show ¬3∣y ∨ ¬3∣y+2 by omega) with h|h
  · have left := l 5 (by decide) (by decide) (five even h)
    have right := r 3 (by decide) (by decide) (three (by omega))
    norm_num only [Nat.cast_ofNat] at left right
    linarith only [left,right,both]
  have left := l 3 (by decide) (by decide) (three even)
  have right := r 5 (by decide) (by decide) (five (by omega) h)
  norm_num only [Nat.cast_ofNat] at left right
  linarith only [left,right,both]

#print axioms ends
end ErdosWoods.Three.FinePair
