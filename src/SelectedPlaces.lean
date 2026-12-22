import SelectedRoot
import OAI.NumberTheory.Transcendence.Arith.Place.Below

/-!
# Valuations and total weights above a finite set of rational primes
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Selected
open NumberField Real Finset OAI.NumberTheory.Transcendence.Arith
open scoped Classical

variable (E : Type*) [Field E] [NumberField E]

def points (A : Finset ℕ) : Finset (FinPlace E) := A.biUnion (pPlaces E)

variable {E} {A : Finset ℕ} {p : ℕ}

@[simp] theorem mem_points {v : FinPlace E} :
    v ∈ points E A ↔ v.resPrime.val ∈ A := by
  simp [points]

theorem points_sum (A : Finset ℕ) (f : FinPlace E → ℝ) :
    ∑ v ∈ points E A, f v = ∑ p ∈ A, ∑ v ∈ pPlaces E p, f v := by
  apply sum_biUnion
  intro a _ b _ ne
  refine disjoint_left.mpr fun v ha hb => ne ?_
  exact (mem_pPlaces.mp ha).symm.trans (mem_pPlaces.mp hb)

theorem prime_mass (E : Type*) [Field E] [NumberField E] (hp : p.Prime) :
    ∑ v ∈ pPlaces E p, v.place.weight = 1 := by
  let f := fun w : Place E => if w.base = some ⟨p,hp⟩ then w.weight else 0
  have support : Function.HasFiniteSupport f :=
    (Place.finite_base E (some ⟨p,hp⟩)).subset fun w hw =>
      of_not_not fun h => hw (ite_eq_right h)
  have eq : ∑ᶠ w, f w = 1 := Place.sum_weight_base E (some ⟨p,hp⟩)
  have sub : Function.support (fun v : FinPlace E => f v.place) ⊆
      (pPlaces E p : Set (FinPlace E)) := by
    intro v hv
    apply mem_pPlaces.mpr
    by_contra ne
    apply hv
    exact ite_eq_right fun e => ne (congrArg Subtype.val (Option.some.inj e))
  rw [Place.finsum_split support, finsum_eq_sum_of_support_subset _ sub] at eq
  have z : ∀ u : InfinitePlace E, f (.inf u) = 0 := by
    intro u
    exact ite_eq_right (by simp [Place.base])
  rw [sum_eq_zero (fun u _ => z u), zero_add] at eq
  refine Eq.trans ?_ eq
  exact sum_congr rfl fun v hv =>
    (ite_eq_left (congrArg some (Subtype.ext (mem_pPlaces.mp hv)))).symm

theorem weight_sum (E : Type*) [Field E] [NumberField E] (hA : ∀ p ∈ A, Nat.Prime p)
    (f : ℕ → ℝ) :
    ∑ v ∈ points E A, v.place.weight * f v.resPrime.val = ∑ p ∈ A, f p := by
  rw [points_sum]
  refine sum_congr rfl fun p hp => ?_
  calc
    _ = ∑ v ∈ pPlaces E p, v.place.weight * f p :=
      sum_congr rfl fun v hv => by rw [mem_pPlaces.mp hv]
    _ = _ := by rw [← sum_mul,prime_mass E (hA p hp),one_mul]

theorem nat_unit (v : FinPlace E) {n : ℕ} (hn : ¬v.resPrime.val ∣ n) :
    v.abv (n:E) = 1 := by
  simpa using (v.abv_eq_one_iff (n:𝓞 E)).mpr (fun h => hn ((v.natCast_mem n).mp h))

theorem nat_abv (v : FinPlace E) {n : ℕ} (hn : n ≠ 0) :
    v.abv (n:E) = ((v.resPrime.val : ℝ)⁻¹)^n.factorization v.resPrime.val := by
  have pr := v.resPrime.property
  let c := n / v.resPrime.val ^ n.factorization v.resPrime.val
  have h : ¬ v.resPrime.val ∣ c := Nat.not_dvd_ordCompl pr hn
  have eq : (v.resPrime.val:E)^n.factorization v.resPrime.val * (c:E) = (n:E) :=
    by exact_mod_cast Nat.ordProj_mul_ordCompl_eq_self n v.resPrime.val
  rw [← eq,map_mul,map_pow,v.abv_resPrime,nat_unit v h,mul_one]

theorem nat_log (v : FinPlace E) {n : ℕ} (hn : n ≠ 0) :
    -log (v.abv (n:E)) = (n.factorization v.resPrime.val:ℝ) * log v.resPrime.val := by
  rw [nat_abv v hn,log_pow,log_inv,mul_neg,neg_neg]

#print axioms weight_sum
#print axioms nat_log
end ErdosWoods.Comparison.Orders.Selected
