import RelativePower

/-!
# Exact contacts for the two coefficient embeddings

For an unramified p the two values of √3 differ by a unit. Thus the
nonmatching factor of ξ has valuation zero, and its matching factor
has valuation one. The computation also yields a congruence for every
input of the relative prism, used to share a lower marked row.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Relative
open NumberField OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith.Local (norm_p_lt_one)
variable {p : Nat.Primes} {t : ℚ} {E : Type} [Field E] [NumberField E]

def contactVal (p q : ℕ) (b c : Bool) : ℝ :=
  if p ≤ 3 then 1/2 else if ((q%12=1 ∨ q%12=11) ↔ b=c) then 1 else 0

theorem norm_other {a : ℕ} (ha : a.Prime) (hp : a < p.val) :
    ‖(a:ℂ_[p])‖ = 1 := by
  have h := (VExact.prime (p:=p.val) ha).coe
  simpa [VExact,PadicComplex.coe_eq,hp.ne'] using h

variable (r : Radicals t E) (P : Prism p r.coeff) (ι : E →+* ℂ_[p])

theorem branch_distance (hp : 3 < p.val) (b : Bool) :
    ‖r.branch ι b r.alpha - r.branch ι (!b) r.alpha‖ = 1 := by
  have he := r.coeff_opposite (σ:=r.branch ι (!b)) (τ:=r.branch ι b)
    (fun h => by have := (r.branch ι).injective h; cases b <;> contradiction)
  have h2 : ‖(2:ℂ_[p])‖ = 1 := by simpa using norm_other Nat.prime_two (by omega : 2 < p.val)
  have h3 : ‖(3:ℂ_[p])‖ = 1 := by simpa using norm_other Nat.prime_three hp
  rw [he,sub_neg_eq_add,← two_mul,norm_mul,h2,one_mul]
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [← norm_pow,← map_pow,r.alpha_sq_coeff,map_ofNat,h3,one_pow]

theorem toggle {q : ℕ} {b c : Bool} (h : ¬ ((q%12=1 ∨ q%12=11) ↔ b=c)) :
    (q%12=1 ∨ q%12=11) ↔ (!b)=c := by
  cases b <;> cases c <;> simp_all <;> tauto

theorem nonmatching (s n : ℕ) (b c : Bool) (hp : 3 < p.val)
    (hm : ¬ ((p.val^n%12=1 ∨ p.val^n%12=11) ↔ b=c)) :
    ‖P.ev (s+n,r.branch ι b) (P.eta (s,r.branch ι c))‖ = 1 := by
  have h := branch_bound r ι n (!b) c hp (toggle hm)
  have less := lt_of_le_of_lt h (norm_p_lt_one p.val ℂ_[p])
  rw [← branch_distance r ι hp b] at less
  have hnorm := Fontaine.norm_sub_of_lt (by rwa [norm_sub_rev ((r.branch ι c r.alpha)^(p.val^n))] :
    ‖(r.branch ι c r.alpha)^(p.val^n) - r.branch ι (!b) r.alpha‖ <
    ‖r.branch ι b r.alpha - r.branch ι (!b) r.alpha‖)
  rw [sub_sub_sub_cancel_right,branch_distance r ι hp b] at hnorm
  exact le_antisymm (P.norm_ev_le_one ..)
    (hnorm ▸ integral_bound P s n (r.branch ι c) (r.branch ι b) r.alpha)

theorem matching (s n : ℕ) (b c : Bool) (hn : 0 < n) (hp : 3 < p.val)
    (hm : (p.val^n%12=1 ∨ p.val^n%12=11) ↔ b=c) :
    VExact p.val (P.ev (s+n,r.branch ι b) (P.eta (s,r.branch ι c))) 1 := by
  have hne : ¬ ((p.val^n%12=1 ∨ p.val^n%12=11) ↔ b=(!c)) := by
    rw [hm]
    cases b <;> cases c <;> decide
  have hu := nonmatching r P ι s n b (!c) hp hne
  have pair := pair_product P s n (r.branch ι b) (r.branch ι) hn
  unfold VExact
  cases c
  · change ‖P.ev (s+n,r.branch ι b) (P.eta (s,r.branch ι true))‖ = 1 at hu
    rw [hu,mul_one] at pair
    exact pair.trans (exact_prime p)
  change ‖P.ev (s+n,r.branch ι b) (P.eta (s,r.branch ι false))‖ = 1 at hu
  rw [hu,one_mul] at pair
  exact pair.trans (exact_prime p)

theorem contact (s n : ℕ) (b c : Bool) (hn : 0 < n) :
    VExact p.val (P.ev (s+n,r.branch ι b) (P.eta (s,r.branch ι c)))
      (contactVal p.val (p.val^n) b c) := by
  unfold contactVal
  split
  · exact small_contact r P ι s n b c hn ‹_›
  next hp =>
    split
    · exact matching r P ι s n b c hn (by omega) ‹_›
    next hm =>
      rw [VExact,nonmatching r P ι s n b c (by omega) hm,neg_zero,Real.rpow_zero]

theorem congruence (s n : ℕ) (b c : Bool) (hn : 0 < n) (hp : 3 < p.val)
    (hm : (p.val^n%12=1 ∨ p.val^n%12=11) ↔ b=c) (x : P.R) :
    red p (integral P (s+n,r.branch ι b) x) =
      red p (integral P (s,r.branch ι c) x)^(p.val^n) :=
  frobenius P s n _ _ (matching r P ι s n b c hn hp hm).bound x

#print axioms contact
#print axioms congruence
end ErdosWoods.Comparison.Orders.Relative
