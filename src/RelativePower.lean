import RelativeReduction

/-!
# Frobenius on the real cyclotomic field

The two conjugates of √3 are z + z⁻¹ and z⁵ + z⁻⁵, for z primitive of
order twelve. A power q coprime to twelve fixes their labels for q ≡ ±1
and exchanges them for q ≡ ±5.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Relative
open NumberField OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open ErdosWoods.Comparison.Four.Spectral (twelfth_reduce)
variable {p : Nat.Primes}

theorem pow_residue (hp : 3 < p.val) (n : ℕ) :
    p.val^n % 12 = 1 ∨ p.val^n % 12 = 5 ∨ p.val^n % 12 = 7 ∨ p.val^n % 12 = 11 := by
  have hc : Nat.Coprime p.val 12 := by
    rw [p.prop.coprime_iff_not_dvd,show 12 = 2*2*3 by decide,p.prop.dvd_mul,p.prop.dvd_mul]
    have h2 : ¬ p.val ∣ 2 := Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
    have h3 : ¬ p.val ∣ 3 := Nat.not_dvd_of_pos_of_lt (by decide) hp
    tauto
  have hm : (p.val^n % 12).gcd 12 = 1 := by
    rw [← Nat.gcd_rec]
    exact (hc.pow_left n).symm
  have hl := Nat.mod_lt (p.val^n) (by decide : 0 < 12)
  generalize p.val^n % 12 = j at *
  interval_cases j <;> first | decide | contradiction

theorem branch_power {q : ℕ} (b c : Bool)
    (h : q%12 = 1 ∨ q%12 = 5 ∨ q%12 = 7 ∨ q%12 = 11)
    (hm : (q%12=1 ∨ q%12=11) ↔ b=c) :
    (power c*q)%12 = power b ∨ (power c*q)%12 = 12 - power b := by
  rw [Nat.mul_mod]
  generalize q%12 = j at *
  rcases h with rfl|rfl|rfl|rfl <;> cases b <;> cases c <;> first | decide | simp at hm

def conjugate {R : Type*} [CommRing R] (z : R) (d : ℕ) : R := z^d + (z^11)^d

theorem conjugate_eq {R : Type*} [CommRing R] {z : R} (hz : z^12=1) {d : ℕ}
    (b : Bool) (hd : d%12 = power b ∨ d%12 = 12 - power b) :
    conjugate z d = conjugate z (power b) := by
  have h11 : (z^11)^12 = 1 := by rw [← pow_mul,mul_comm,pow_mul,hz,one_pow]
  unfold conjugate
  rw [twelfth_reduce hz d,twelfth_reduce h11 d]
  rcases hd with hd|hd
  · rw [hd]
  rw [hd,add_comm,← pow_mul,← pow_mul,twelfth_reduce hz (11*(12-power b)),
    twelfth_reduce hz (11*power b)]
  cases b <;> rfl

theorem red_conjugate (z : OC p) (hz : z^12 = 1) (n : ℕ) (b c : Bool)
    (hp : 3 < p.val) (hm : (p.val^n%12=1 ∨ p.val^n%12=11) ↔ b=c) :
    red p (conjugate z (power b)) = red p (conjugate z (power c))^(p.val^n) := by
  rw [← conjugate_eq hz b (branch_power b c (pow_residue hp n) hm)]
  simp only [conjugate,map_add,map_pow,pow_mul,add_pow_char_pow _ _ p.val n]

variable {t : ℚ} {E : Type} [Field E] [NumberField E] (r : Radicals t E) (ι : E →+* ℂ_[p])

theorem z_power : (ι r.z)^12 = 1 := by rw [← map_pow,r.prim.pow_eq_one,map_one]

def root : OC p := ⟨ι r.z,by
  change ‖ι r.z‖ ≤ 1
  by_contra! h
  have e := one_lt_pow₀ h (by decide : 12 ≠ 0)
  rw [← norm_pow,z_power r ι,norm_one] at e
  exact lt_irrefl _ e⟩

theorem root_power : (root r ι)^12 = 1 := by
  apply Subtype.ext
  exact z_power r ι

theorem coe_conjugate (b : Bool) :
    (conjugate (root r ι) (power b) : ℂ_[p]) = r.branch ι b r.alpha := by
  have hi : (ι r.z)^11 = (ι r.z)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← pow_succ,z_power]
  change (ι r.z)^power b + ((ι r.z)^11)^power b = _
  rw [hi,inv_pow,r.branch_apply,map_add,map_inv₀,map_pow]

theorem branch_bound (n : ℕ) (b c : Bool) (hp : 3 < p.val)
    (hm : (p.val^n%12=1 ∨ p.val^n%12=11) ↔ b=c) :
    ‖r.branch ι b r.alpha - (r.branch ι c r.alpha)^(p.val^n)‖ ≤ ‖(p.val:ℂ_[p])‖ := by
  have h := red_conjugate _ (root_power r ι) n b c hp hm
  rw [← map_pow,red_eq] at h
  rw [← coe_conjugate r ι b,← coe_conjugate r ι c]
  exact h

#print axioms branch_bound
end ErdosWoods.Comparison.Orders.Relative
