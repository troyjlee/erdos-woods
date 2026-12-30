import Three.BeneluxValTriple

/-!
# The endpoint loss at a used prime

Away from 3 the order of the endpoint gcd is exactly the smaller
of the order of UW and five times the order of s+1. At three
an extra truncation to five times the order of V−1 suffices.
-/

set_option autoImplicit false
set_option maxHeartbeats 650000
namespace ErdosWoods.Three.Benelux.Shared.Val.Frame
variable {x y s U V W : ℕ} (F : Frame x y s U V W)
include F

theorem end_support {p : ℕ} (hp : p.Prime) (d : p ∣ U*W) :
    p ∣ x ∨ p ∣ x+2 := by
  have lt := F.lt
  rcases hp.dvd_mul.mp d with l|r
  · exact .inl (Nat.dvd_of_mem_primeFactors ((F.same 0 (by decide)).symm.subset
      (hp.mem_primeFactors (show p ∣ y+0 by rw [F.left,add_zero];exact dvd_mul_of_dvd_right l _) (by omega))))
  exact .inr (Nat.dvd_of_mem_primeFactors ((F.same 2 (by decide)).symm.subset
      (hp.mem_primeFactors (show p ∣ y+2 by rw [F.right];exact dvd_mul_of_dvd_right r _) (by omega))))

theorem end_dvd {p : ℕ} (hp : p.Prime) (d : p ∣ U*W) :
    p ∣ V-1 := by
  have vp := F.quotients.2.1
  have eq : 2*(V-1)=x*(x+2)*s := by
    linarith only [F.positions.2.1,Nat.sub_add_cancel vp.le]
  have a := F.end_support hp d
  by_cases two : p=2
  · subst p
    have u := Nat.mul_dvd_mul (by omega : 2 ∣ x) (by omega : 2 ∣ x+2)
    apply Nat.dvd_of_mul_dvd_mul_left (by decide : 0<2)
    rw [eq]
    exact dvd_mul_of_dvd_left u _
  have u : p ∣ x*(x+2)*s := dvd_mul_of_dvd_left (hp.dvd_mul.mpr a) _
  rw [←eq] at u
  exact (hp.dvd_mul.mp u).resolve_left
    (fun t => two (((Nat.dvd_prime Nat.prime_two).mp t).resolve_left hp.ne_one))

theorem common_dvd {D : ℕ} (d : D ∣ s+1) (u : D ∣ U*W) (three : ¬3 ∣ D) :
    D ∣ V-1 := by
  have cop : D.Coprime (2*V+1) := by
    apply Nat.coprime_of_dvd
    intro p hp pd pv
    have t := F.end_dvd hp (pd.trans u)
    have vp := F.quotients.2.1
    have p3 : p ∣ 3 :=
      (Nat.dvd_add_iff_right (dvd_mul_of_dvd_right t 2)).mpr
        (by rwa [show 2*(V-1)+3=2*V+1 by omega])
    exact three ((((Nat.dvd_prime Nat.prime_three).mp p3).resolve_left hp.ne_one) ▸ pd)
  apply cop.dvd_of_dvd_mul_right
  apply (Nat.dvd_add_iff_left (dvd_mul_of_dvd_left d (V+1))).mpr
  have vp := F.quotients.2.1
  have f : (V-1)*(2*V+1)+(s+1)*(V+1)=2*(U*W) := by
    linarith only [F.identity,congrArg (·*(2*V+1)) (Nat.sub_add_cancel vp.le)]
  rw [f]
  exact dvd_mul_of_dvd_right u _

theorem endpoint_five {G : ℕ} (g : G ∣ (s+1)^5) (d : G ∣ U*W) (nt : ¬3 ∣ G) :
    G ∣ endpoint s U V W := by
  have u := F.common_dvd (Nat.gcd_dvd_right G (s+1)) ((Nat.gcd_dvd_left _ _).trans d)
    (fun e => nt (e.trans (Nat.gcd_dvd_left _ _)))
  have t : G ∣ G.gcd (s+1) ^ 5 := by
    rw [←Nat.pow_gcd_pow]
    exact Nat.dvd_gcd (dvd_pow_self G (by decide)) g
  exact Nat.dvd_gcd (t.trans (pow_dvd_pow_of_dvd (Nat.dvd_gcd (Nat.gcd_dvd_right _ _) u) _)) d

theorem prime_endpoint {p : ℕ} (hp : p.Prime) (nt : p≠3) :
    (endpoint s U V W).factorization p =
      min (5*(s+1).factorization p) ((U*W).factorization p) := by
  obtain ⟨up,vp,wp⟩ := F.quotients
  have uw := Nat.mul_pos (Nat.zero_lt_of_lt up) (Nat.zero_lt_of_lt wp)
  have e : 0 < endpoint s U V W := Nat.gcd_pos_of_pos_right (((s+1).gcd (V-1))^5) uw
  apply Nat.le_antisymm
  · have l : endpoint s U V W ∣ (s+1)^5 :=
      (Nat.gcd_dvd_left _ _).trans (pow_dvd_pow_of_dvd (Nat.gcd_dvd_left _ _) _)
    have a := (Nat.factorization_le_iff_dvd e.ne' (by positivity)).mpr l p
    rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul] at a
    exact le_min a ((Nat.factorization_le_iff_dvd e.ne' uw.ne').mpr (Nat.gcd_dvd_right _ _) p)
  rw [←hp.pow_dvd_iff_le_factorization e.ne']
  apply F.endpoint_five
  · rw [hp.pow_dvd_iff_le_factorization (by positivity),Nat.factorization_pow,
      Finsupp.smul_apply,smul_eq_mul]
    exact min_le_left _ _
  · exact (hp.pow_dvd_iff_le_factorization uw.ne').mpr (min_le_right _ _)
  exact fun t => nt ((Nat.dvd_prime hp).mp
    (Nat.prime_three.dvd_of_dvd_pow t) |>.resolve_left Nat.prime_three.ne_one).symm

theorem prime_center (p : ℕ) :
    (center s V).factorization p = min (3*(s-2).factorization p) (V.factorization p) := by
  have vp := F.quotients.2.1
  have lo := F.lower
  rw [center,Nat.factorization_gcd (pow_ne_zero _ (by omega)) (by omega),
    Finsupp.inf_apply,Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]

end ErdosWoods.Three.Benelux.Shared.Val.Frame
