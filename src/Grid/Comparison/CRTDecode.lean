module

public import Grid.Comparison.CRTPrimes

/-!
# Recovering the prime powers and verifying the inverse witnesses

A successful decoding splits the prefix root into factors `f`.
Each `f^g` is known to divide a term of the block. Its coefficient
is zero modulo the complementary product and minus one modulo `f^g`.
At the same time the decoder constructs the squarefree support for
the leaf calculation.
-/

@[expose] public section
namespace ErdosWoods.Comparison.Four.CRT

/-- An ordered factorization, with the congruences needed by the CRT sweep. -/
inductive Splits (g M y : ℕ) : ℕ → List ℕ → Prop
  | nil : Splits g M y 1 []
  | step {f m c : ℕ} {cs : List ℕ}
      (positive : 0 < f)
      (site : ∃ i < 4, f^g ∣ y+i)
      (other : M / f^g ∣ c)
      (inverse : f^g ∣ c+1)
      (rest : Splits g M y m cs) :
      Splits g M y (f*m) (c :: cs)

private theorem place {g y a p q f : ℕ} (pf : Prefix g y a p)
    (hq : q.Prime) (lo : 2 ≤ f) (dvd : f ∣ a*p) (power : f ∣ q^32) :
    ∃ i < 4, f^g ∣ y+i := by
  obtain ⟨k,_,rfl⟩ := (Nat.dvd_prime_pow hq).mp power
  have kp : k ≠ 0 := fun e => by rw [e,pow_zero] at lo; omega
  have sub : q ∣ a*p := (dvd_pow_self q kp).trans dvd
  obtain ⟨i,hi,di⟩ := pf.places q hq sub
  have ap : a*p ≠ 0 := Nat.mul_ne_zero (by have := pf.lower; omega) pf.prime.ne_zero
  have kf := (hq.pow_dvd_iff_le_factorization ap).mp dvd
  refine ⟨i,hi, dvd_trans ?_ di⟩
  rw [← pow_mul, mul_comm k g]
  exact pow_dvd_pow _ (Nat.mul_le_mul_left _ kf)

theorem unpack_sound {g M w y a p m z fuel : ℕ} (pf : Prefix g y a p)
    (hw : Squarefree w) (dm : m ∣ a*p)
    (ok : 0 < (unpack g M w fuel m z).1) :
    Splits g M y m (unpack g M w fuel m z).2 ∧
    Squarefree (unpack g M w fuel m z).1 ∧ w ∣ (unpack g M w fuel m z).1 ∧
    ∀ q : ℕ, q.Prime → q ∣ m → q ∣ (unpack g M w fuel m z).1 := by
  induction fuel generalizing m z with
  | zero => exact False.elim ((lt_irrefl 0) ok)
  | succ n ih =>
    by_cases hm : m = 1
    · subst m
      simp only [unpack, Nat.beq_refl, Bool.cond_true]
      exact ⟨.nil, hw, dvd_rfl, fun q hq d => (hq.not_dvd_one d).elim⟩
    have notone : Nat.beq m 1 = false := by rw [← Bool.not_eq_true,Nat.beq_eq]; exact hm
    let q := z % 131072
    let f := Nat.gcd m (q^32)
    let t := f^g
    let h := z >>> 17
    let c := (M/t) * (h%t)
    let u := unpack g M w n (m/f) (h/t)
    have step : (prime q && Nat.ble 2 f && Nat.beq ((c+1)%t) 0) = true ∧
        unpack g M w (n+1) m z = (Nat.lcm q u.1, c :: u.2) := by
      cases b : (prime q && Nat.ble 2 f && Nat.beq ((c+1)%t) 0) with
      | false =>
        rw [unpack,notone,Bool.cond_false] at ok
        change 0 < (bif prime q && Nat.ble 2 f && Nat.beq ((c+1)%t) 0 then
          (Nat.lcm q u.1, c :: u.2) else (0, [])).1 at ok
        rw [b,Bool.cond_false] at ok
        exact False.elim ((lt_irrefl 0) ok)
      | true =>
        refine ⟨rfl,?_⟩
        rw [unpack,notone,Bool.cond_false]
        change (bif prime q && Nat.ble 2 f && Nat.beq ((c+1)%t) 0 then
          (Nat.lcm q u.1, c :: u.2) else (0, [])) = _
        rw [b,Bool.cond_true]
    obtain ⟨test,eq⟩ := step
    rw [eq] at ok ⊢
    have up : 0 < u.1 := Nat.pos_of_ne_zero fun e => by
      change 0 < Nat.lcm q u.1 at ok
      rw [e,Nat.lcm_zero_right] at ok
      exact (lt_irrefl 0) ok
    have df : f ∣ m := Nat.gcd_dvd_left _ _
    have power : f ∣ q^32 := Nat.gcd_dvd_right _ _
    obtain ⟨split,sq,dw,dd⟩ := ih ((Nat.div_dvd_of_dvd df).trans dm) up
    simp only [Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq] at test
    have hq := (prime_iff.mp test.1.1).1
    have loc := place pf hq test.1.2 (df.trans dm) power
    refine ⟨?_, lcm_squarefree (Nat.prime_iff.mp hq).squarefree sq,
      dw.trans (Nat.dvd_lcm_right _ _), ?_⟩
    · have hs := Splits.step (M := M) (c := c)
        (by have := test.1.2; omega : 0 < f) loc (dvd_mul_right _ _) (Nat.dvd_of_mod_eq_zero test.2) split
      rw [Nat.mul_div_cancel' df] at hs
      exact hs
    · intro r hr dr
      rw [← Nat.mul_div_cancel' df] at dr
      rcases hr.dvd_mul.mp dr with left | right
      · exact (hr.dvd_of_dvd_pow (left.trans power)).trans (Nat.dvd_lcm_left _ _)
      · exact (dd _ hr right).trans (Nat.dvd_lcm_right _ _)

end ErdosWoods.Comparison.Four.CRT
