import Three.BeneluxReducedOrientation

/-!
# Valuation determinants and exterior primes

For a prime p of a column X,Y, cancel p exactly by taking the primitive
ratio of valuations as exponents. The product of the numerator and
denominator left in lowest terms depends only on the normalized absolute
two-by-two minors of the valuation matrix. The p-column makes no
contribution and is removed from the product.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Reduced

def slope (X Y p : ℕ) := low (X.factorization p) (Y.factorization p)

def minor (X Y p q : ℕ) :=
  spread (slope Y X p * X.factorization q) (slope X Y p * Y.factorization q)

def volume (X Y p : ℕ) :=
  ∏ q ∈ X.primeFactors.erase p, q ^ minor X Y p q

theorem val_pos {X p : ℕ} (hp : p ∈ X.primeFactors) : 0 < X.factorization p := by
  obtain ⟨pr,dv,pos⟩ := Nat.mem_primeFactors.mp hp
  exact Nat.pos_of_ne_zero (fun h => by simpa [pr,dv,pos] using (Nat.factorization_eq_zero_iff X p).mp h)

theorem slope_pos {X Y p : ℕ} (hp : p ∈ X.primeFactors) : 0 < slope X Y p :=
  low_pos (val_pos hp)

theorem minor_self (X Y p : ℕ) : minor X Y p p = 0 := by
  have eq : slope Y X p * X.factorization p = slope X Y p * Y.factorization p := by
    have e := low_mul (X.factorization p) (Y.factorization p)
    have f := low_mul (Y.factorization p) (X.factorization p)
    rw [Nat.gcd_comm] at f
    change (X.factorization p).gcd (Y.factorization p) * slope X Y p = X.factorization p at e
    change (X.factorization p).gcd (Y.factorization p) * slope Y X p = Y.factorization p at f
    calc slope Y X p * X.factorization p = slope Y X p *
            ((X.factorization p).gcd (Y.factorization p) * slope X Y p) := by rw [e]
         _ = slope X Y p *
            ((X.factorization p).gcd (Y.factorization p) * slope Y X p) := by ac_rfl
         _ = _ := by rw [f]
  simp [minor,spread,eq]

theorem normalized_minor (X Y p q : ℕ) :
    (X.factorization p).gcd (Y.factorization p) * minor X Y p q =
      spread (Y.factorization p * X.factorization q) (X.factorization p * Y.factorization q) := by
  have h : (X.factorization p).gcd (Y.factorization p) * slope Y X p = Y.factorization p := by
    rw [Nat.gcd_comm]
    exact low_mul _ _
  have g : (X.factorization p).gcd (Y.factorization p) * slope X Y p = X.factorization p :=
    low_mul _ _
  unfold minor spread
  rw [mul_add,Nat.mul_sub,Nat.mul_sub,← mul_assoc,← mul_assoc,h,g]

private theorem prod_over {V X : ℕ} (hv : 0 < V) (sub : V.primeFactors ⊆ X.primeFactors) :
    V = ∏ q ∈ X.primeFactors, q ^ V.factorization q := by
  refine (Nat.prod_primeFactors_pow_factorization hv.ne').trans (Finset.prod_subset sub ?_)
  intro q hq h
  have dv : ¬ q ∣ V := fun d => h (Nat.mem_primeFactors.mpr
    ⟨Nat.prime_of_mem_primeFactors hq,d,hv.ne'⟩)
  rw [Nat.factorization_eq_zero_of_not_dvd dv,pow_zero]

theorem width_product {X Y m n : ℕ} (hx : 0 < X) (hy : 0 < Y)
    (eq : X.primeFactors = Y.primeFactors) (hm : 0 < m) (hn : 0 < n) :
    low (X^m) (Y^n) * high (X^m) (Y^n) =
    ∏ q ∈ X.primeFactors, q ^ spread (m * X.factorization q) (n * Y.factorization q) := by
  have hp := pow_pos hx m
  have hq := pow_pos hy n
  have dl : low (X^m) (Y^n) ∣ X^m := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)
  have dh : high (X^m) (Y^n) ∣ Y^n := Nat.div_dvd_of_dvd (Nat.gcd_dvd_right _ _)
  have sl := Nat.primeFactors_mono dl hp.ne'
  have sh := Nat.primeFactors_mono dh hq.ne'
  rw [Nat.primeFactors_pow X hm.ne'] at sl
  rw [Nat.primeFactors_pow Y hn.ne',←eq] at sh
  rw [prod_over (Nat.pos_of_dvd_of_pos dl hp) sl,
      prod_over (Nat.pos_of_dvd_of_pos dh hq) sh, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro q _
  rw [← pow_add]
  congr 1
  unfold low high spread
  rw [Nat.factorization_div (Nat.gcd_dvd_left _ _),Nat.factorization_div (Nat.gcd_dvd_right _ _),
      Nat.factorization_gcd hp.ne' hq.ne',Nat.factorization_pow,Nat.factorization_pow]
  simp only [Finsupp.tsub_apply,Finsupp.inf_apply,Finsupp.smul_apply,smul_eq_mul]
  omega

theorem volume_eq {X Y p : ℕ} (hx : 0 < X) (hy : 0 < Y)
    (eq : X.primeFactors = Y.primeFactors) (hp : p ∈ X.primeFactors) :
    volume X Y p =
      low (X^slope Y X p) (Y^slope X Y p) * high (X^slope Y X p) (Y^slope X Y p) := by
  rw [width_product hx hy eq (slope_pos (eq.subset hp)) (slope_pos hp)]
  unfold volume
  apply Finset.prod_subset (Finset.erase_subset _ _)
  intro q hq no
  have h : q = p := by_contra fun ne => no (Finset.mem_erase.mpr ⟨ne,hq⟩)
  subst q
  rw [minor_self,pow_zero]

#print axioms normalized_minor
#print axioms volume_eq
end ErdosWoods.Three.Benelux.Reduced
