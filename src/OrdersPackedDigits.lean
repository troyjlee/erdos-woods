import OrdersRamifiedPrefix

/-!
# Recovery of the coefficient blocks in truncated alphabets
-/

set_option autoImplicit false
set_option maxHeartbeats 550000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Tree.Digit
open scoped Classical
variable {D F : Type} [CommRing D] [Field F] {N b n : ℕ} (p : Digit D F N)

theorem low_divides (x y : D)
    (h : ∀ j < n, p.readDigit x j = p.readDigit y j) : p.pi ^ n ∣ x-y := by
  rw [p.read_all x,p.read_all y,←Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun i _ => ?_
  rcases lt_or_ge i n with hi|hi
  · rw [h i hi,sub_self]
    exact dvd_zero _
  · exact dvd_sub ((pow_dvd_pow _ hi).trans (dvd_mul_right _ _))
      ((pow_dvd_pow _ hi).trans (dvd_mul_right _ _))

theorem trimmed_divides {m : ℕ} (hn : 0 < n) (hm : n ≤ N) (hl : m ≤ n)
    (x y : D) (h : ∀ j < m, (p.truncate hn hm).readDigit (p.trim n x) j =
      (p.truncate hn hm).readDigit (p.trim n y) j) : p.pi^m ∣ x-y := by
  have hd := (p.truncate hn hm).low_divides _ _ h
  obtain ⟨z,hz⟩ := hd
  obtain ⟨t,rfl⟩ := p.trim_surjective n z
  have he : p.pi^n ∣ x-y-p.pi^m*t := by
    rw [←p.trim_eq_zero,map_sub,map_sub,map_mul,map_pow]
    exact sub_eq_zero.mpr hz
  exact (dvd_sub_left (dvd_mul_right _ _)).mp ((pow_dvd_pow _ hl).trans he)

def truncateRamified (hb : 0 < b) (n : ℕ) := (p.ramify hb).trim n

theorem pack_sub (x y : Fin b → D) : p.pack b (x-y) = p.pack b x - p.pack b y := by
  simp only [pack,Pi.sub_apply,map_sub,sub_mul,Finset.sum_sub_distrib]

theorem decode (hb : 0 < b) (hn : 0 < n) (hm : n ≤ b*N) {t r : ℕ}
    (hl : b*t+r ≤ n) (x y : Fin b → D)
    (h : ∀ j < b*t+r, ((p.ramify hb).truncate hn hm).readDigit
      (p.truncateRamified hb n (p.pack b x)) j = ((p.ramify hb).truncate hn hm).readDigit
      (p.truncateRamified hb n (p.pack b y)) j) (i : Fin b) :
    p.pi ^ (t+if i.val<r then 1 else 0) ∣ x i - y i := by
  have hd := (p.ramify hb).trimmed_divides hn hm hl (p.pack b x) (p.pack b y) h
  rw [←p.pack_sub] at hd
  exact p.prefix_coeff hb hd i

#print axioms decode
end ErdosWoods.Comparison.Orders.Tree.Digit
