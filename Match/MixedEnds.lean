import Match.MixedParity

/-! # Endpoint cost when the centre contains a tenfold prime
A contributor to the full eleven layers must divide the endpoint to
at least the twelfth power. The two contributors cannot coincide and
neither can be a divisor of the centre. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace ErdosWoods.Three.Mixed
open Benelux Comparison Comparison.Four Comparison.Four.Spectral Comparison.Orders Real Finset
open private add_end from Match.FineRepeats

variable {x y n m p : ℕ}

private theorem growth_at (hn : 0 < n) (same : n.primeFactors=m.primeFactors)
    (lo : 0 < p) (pr : ∀ q : ℕ, q.Prime → q^2∣m → p≤q)
    (big : p^11*n≤m) : 11*log p ≤ allRepeated 11 m := by
  have hm := lt_of_lt_of_le (by positivity : 0<p^11*n) big
  by_cases high : ∃ q ∈ m.primeFactors, 12≤m.factorization q
  · obtain ⟨q,hq,hk⟩ := high
    have up := pr q (Nat.prime_of_mem_primeFactors hq) (((Nat.prime_of_mem_primeFactors hq).pow_dvd_iff_le_factorization hm.ne').mpr (by omega))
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


private theorem endpoint (hn : 0<n) (same : n.primeFactors=m.primeFactors)
    (wide : 7^11*n ≤ m) :
    ∃ t : ℕ, (t=2 ∧ 4∣m ∨ t=3 ∧ 9∣m ∨ t=5 ∧ 25∣m ∨ t=7) ∧
      11*log t ≤ allRepeated 11 m := by
  have pay (p : ℕ) (lp : 0<p) (up : p≤7) (pr : ∀ q : ℕ, q.Prime → q^2∣m → p≤q) :=
    growth_at hn same lp pr ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_left up 11)).trans wide)
  by_cases a : 4∣m
  · exact ⟨2,Or.inl ⟨rfl,a⟩,pay 2 (by decide) (by decide) (fun _ pr _ => pr.two_le)⟩
  have c3 (q : ℕ) (pr : q.Prime) (h : q^2∣m) : 3≤q := by
    have := pr.two_le
    by_contra! low
    exact a (by rw [show q=2 by omega] at h; exact h)
  by_cases b : 9∣m
  · exact ⟨3,Or.inr (Or.inl ⟨rfl,b⟩),pay 3 (by decide) (by decide) c3⟩
  have c5 (q : ℕ) (pr : q.Prime) (h : q^2∣m) : 5≤q := by
    have := c3 q pr h
    have ne : q≠4 := by intro eq;subst q;exact (by decide : ¬Nat.Prime 4) pr
    by_contra! low
    exact b (by rw [show q=3 by omega] at h; exact h)
  by_cases c : 25∣m
  · exact ⟨5,Or.inr (Or.inr (Or.inl ⟨rfl,c⟩)),pay 5 (by decide) (by decide) c5⟩
  refine ⟨7,Or.inr (Or.inr (Or.inr rfl)),pay 7 (by decide) (by decide) ?_⟩
  intro q pr h
  have := c5 q pr h
  have ne : q≠6 := by intro eq;subst q;exact (by decide : ¬Nat.Prime 6) pr
  by_contra! low
  exact c (by rw [show q=5 by omega] at h; exact h)

private theorem low_log {a b n : ℕ} (bp : 0<b) (pay : 2^a≤n^b) :
    (a:ℝ)*log 2≤(b:ℝ)*log n := by
  have np := Nat.pos_of_ne_zero (show n≠0 by
    intro eq;rw [eq,zero_pow bp.ne'] at pay;exact (by positivity : 0<(2:ℕ)^a).not_ge pay)
  have e := log_le_log (by positivity : (0:ℝ)<2^a)
    (show (2:ℝ)^a≤(n:ℝ)^b by exact_mod_cast pay)
  rwa [log_pow,log_pow] at e

theorem endpoint_gain (hx : 0<x) (lt : x<y)
    (same : ∀ i<3, (x+i).primeFactors=(y+i).primeFactors)
    (wide : 7^11*(x+2)≤y) {P : ℕ} (pp : 3≤P)
    (pe : 2∣P → 8∣P) (pd : P∣y+1) :
    let A := allRepeated 11 (y*(y+2))
    (¬2∣y → 46650000000000*log 2 ≤ 708079193093*A + 4936061382018*log P +
       2468030691009*log 2) ∧
    (2∣y → 46650000000000*log 2 ≤ 708079193093*A + 4936061382018*log P +
       18170087235290*log 2) := by
  obtain ⟨p,a,u⟩ := endpoint hx (show x.primeFactors=y.primeFactors from same 0 (by decide))
    (by omega)
  obtain ⟨q,b,v⟩ := endpoint (by omega : 0<x+2) (same 2 (by decide)) (by omega)
  have add := add_end (hx.trans lt)
  have pp3 : 2.8*log 2≤log 7 := by
    have := low_log (by decide : 0<5) (by decide : (2:ℕ)^14≤7^5)
    norm_num only [Nat.cast_ofNat] at this
    linarith
  have base (n : ℕ) (l : 0<n) (h : n≤P) := log_le_log (by exact_mod_cast l : (0:ℝ)<n)
    (show (n:ℝ)≤P by exact_mod_cast h)
  have combine (n i j : ℕ) (power : 2^i≤n^j) (jp : 0<j) (sm : n≤p*q) :
      11*(i:ℝ)*log 2 ≤ (j:ℝ)*allRepeated 11 (y*(y+2)) := by
    have lo := low_log jp power
    have np : 0<n := by
      by_contra! e
      rw [show n=0 by omega,zero_pow jp.ne'] at power
      exact (by positivity : 0<(2:ℕ)^i).not_ge power
    have ps : 0<p := by omega
    have qs : 0<q := by omega
    have h := log_le_log (by exact_mod_cast np : (0:ℝ)<n)
      (show (n:ℝ)≤(p:ℝ)*q by exact_mod_cast sm)
    rw [log_mul (by positivity) (by positivity)] at h
    have e := mul_le_mul_of_nonneg_left (show 11*log n≤allRepeated 11 (y*(y+2)) by
      linarith only [u,v,h,add]) (Nat.cast_nonneg (α:=ℝ) j)
    linarith only [e,lo]
  dsimp only
  constructor
  · intro par
    by_cases eq : P=3
    · have avoid : 3∣y+1 := eq ▸ pd
      have h := combine 35 5 1 (by decide) (by decide) (by
        rcases a with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|rfl <;>
          rcases b with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|rfl <;> first | decide | omega)
      have r := base 3 (by decide) (by omega)
      norm_num only [Nat.cast_ofNat] at h r
      linarith only [r,h,pp3,log_three_gt_d9,log_five_gt_d9,log_two_gt_d9,log_two_lt_d9]
    by_cases eq : P=5
    · have avoid : 5∣y+1 := eq ▸ pd
      have h := combine 21 13 3 (by decide) (by decide) (by
        rcases a with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|rfl <;>
          rcases b with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|rfl <;> first | decide | omega)
      have r := base 5 (by decide) (by omega)
      norm_num only [Nat.cast_ofNat] at h r
      linarith only [r,h,pp3,log_three_gt_d9,log_five_gt_d9,log_two_gt_d9,log_two_lt_d9]
    have h := combine 15 39 10 (by decide) (by decide) (by
      rcases a with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|rfl <;>
        rcases b with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|rfl <;> first | decide | omega)
    have r := base 7 (by decide) (by omega)
    norm_num only [Nat.cast_ofNat] at h r
    linarith only [r,h,pp3,log_three_gt_d9,log_five_gt_d9,log_two_gt_d9,log_two_lt_d9]
  · intro par
    by_cases eq : P=3
    · have avoid : 3∣y+1 := eq ▸ pd
      have h := combine 10 3 1 (by decide) (by decide) (by
        rcases a with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|rfl <;>
          rcases b with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|rfl <;> first | decide | omega)
      have r := base 3 (by decide) (by omega)
      norm_num only [Nat.cast_ofNat] at h r
      linarith only [r,h,pp3,log_three_gt_d9,log_five_gt_d9,log_two_gt_d9,log_two_lt_d9]
    have h := combine 6 5 2 (by decide) (by decide) (by
      rcases a with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|rfl <;>
        rcases b with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|rfl <;> first | decide | omega)
    have r := base 5 (by decide) (by omega)
    norm_num only [Nat.cast_ofNat] at h r
    linarith only [r,h,pp3,log_three_gt_d9,log_five_gt_d9,log_two_gt_d9,log_two_lt_d9]

end ErdosWoods.Three.Mixed
