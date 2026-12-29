import Three.BeneluxTightGap

/-!
# Local restrictions on the remaining prime multiplicities

The exponent of p in the joint residual is exactly
40(e a − b) when a ≤ b and (e−1)(41 b − a) when b ≤ a,
where a and b are its multiplicities on the smaller and larger side.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 2048
namespace ErdosWoods.Three.Benelux.Tight.Residual

private theorem account {X Y e : ℕ} (H : Residual X Y e)
    (hx : 0 < X) (hy : 0 < Y) (p : ℕ) :
    ∃ r, p^r < 2^(e*41-1) ∧
      (e*41-1)*min (X.factorization p) (Y.factorization p) =
      (e-1)*X.factorization p + 40*Y.factorization p + r := by
  obtain ⟨R,hr,eq⟩ := H
  have pos : 0 < R := Nat.pos_of_dvd_of_pos
    (show R ∣ (X.gcd Y)^(e*41-1) by rw [eq]; exact dvd_mul_left _ _)
    (Nat.pow_pos (Nat.gcd_pos_of_pos_left Y hx))
  refine ⟨R.factorization p,(Nat.le_of_dvd pos (Nat.ordProj_dvd R p)).trans_lt hr,?_⟩
  have t := congrArg (fun m : ℕ => m.factorization p) eq
  simp only [Nat.factorization_mul (show X^(e-1)*Y^40 ≠ 0 by positivity) pos.ne',
    Nat.factorization_mul (show X^(e-1) ≠ 0 by positivity) (show Y^40 ≠ 0 by positivity),
    Nat.factorization_pow,Nat.factorization_gcd hx.ne' hy.ne',Finsupp.add_apply,
    Finsupp.smul_apply,Finsupp.inf_apply,smul_eq_mul] at t
  exact t

/-- Upper bound at a prime whose multiplicity is increasing. -/
theorem up {X Y e : ℕ} (H : Residual X Y e)
    (hx : 0 < X) (hy : 0 < Y) (he : e=2 ∨ e=3 ∨ e=7)
    {p : ℕ} (inc : X.factorization p ≤ Y.factorization p) :
    p^(40*(e*X.factorization p-Y.factorization p)) < 2^(e*41-1) ∧
      Y.factorization p ≤ e*X.factorization p := by
  obtain ⟨r,hr,t⟩ := account H hx hy p
  rw [min_eq_left inc] at t
  have eq : 40*(e*X.factorization p-Y.factorization p) = r := by
    rcases he with rfl|rfl|rfl <;> omega
  exact ⟨eq.symm ▸ hr,by rcases he with rfl|rfl|rfl <;> omega⟩

/-- Upper bound at a prime whose multiplicity is decreasing. -/
theorem down {X Y e : ℕ} (H : Residual X Y e)
    (hx : 0 < X) (hy : 0 < Y) (he : e=2 ∨ e=3 ∨ e=7)
    {p : ℕ} (dec : Y.factorization p ≤ X.factorization p) :
    p^((e-1)*(41*Y.factorization p-X.factorization p)) < 2^(e*41-1) ∧
      X.factorization p ≤ 41*Y.factorization p := by
  obtain ⟨r,hr,t⟩ := account H hx hy p
  rw [min_eq_right dec] at t
  have eq : (e-1)*(41*Y.factorization p-X.factorization p) = r := by
    rcases he with rfl|rfl|rfl <;> omega
  exact ⟨eq.symm ▸ hr,by rcases he with rfl|rfl|rfl <;> omega⟩

theorem neutral {X Y e : ℕ} (H : Residual X Y e)
    (hx : 0 < X) (hy : 0 < Y) (he : e=2 ∨ e=3 ∨ e=7)
    {p : ℕ} (hit : p ∈ X.primeFactors) (eq : X.factorization p = Y.factorization p) :
    p=2 ∨ p=3 ∧ e=2 := by
  have lower := (Nat.prime_of_mem_primeFactors hit).two_le
  have pr := Nat.prime_of_mem_primeFactors hit
  have not4 : p ≠ 4 := by rintro rfl; exact (by decide : ¬ Nat.Prime 4) pr
  rw [←Nat.support_factorization,Finsupp.mem_support_iff] at hit
  have bad := (H.up hx hy he eq.le).1
  by_contra no
  apply bad.not_ge
  rcases he with rfl|rfl|rfl
  · exact (show 2^(2*41-1) ≤ 5^40 by decide).trans
      ((Nat.pow_le_pow_left (by omega : 5 ≤ p) _).trans (Nat.pow_le_pow_right (by omega) (by omega)))
  · exact (show 2^(3*41-1) ≤ 3^80 by decide).trans
      ((Nat.pow_le_pow_left (by omega : 3 ≤ p) _).trans (Nat.pow_le_pow_right (by omega) (by omega)))
  · exact (show 2^(7*41-1) ≤ 3^240 by decide).trans
      ((Nat.pow_le_pow_left (by omega : 3 ≤ p) _).trans (Nat.pow_le_pow_right (by omega) (by omega)))

theorem saturated {X Y e : ℕ} (H : Residual X Y e)
    (hx : 0 < X) (hy : 0 < Y) (he : e=2 ∨ e=3 ∨ e=7)
    {p : ℕ} (hp : 143 ≤ p) (inc : X.factorization p ≤ Y.factorization p) :
    Y.factorization p = e*X.factorization p := by
  obtain ⟨bad,le⟩ := H.up hx hy he inc
  by_contra no
  apply bad.not_ge
  have large : 2^(e*41-1) ≤ 143^40 := by rcases he with rfl|rfl|rfl <;> decide
  exact large.trans ((Nat.pow_le_pow_left hp _).trans (Nat.pow_le_pow_right (by omega) (by omega)))

#print axioms up
#print axioms down
#print axioms neutral
#print axioms saturated
end ErdosWoods.Three.Benelux.Tight.Residual
