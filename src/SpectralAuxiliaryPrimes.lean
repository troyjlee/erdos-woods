import Mathlib.NumberTheory.Bertrand
import SpectralShortLift

/-!
# Distinct auxiliary primes for any finite list of residue savings

The auxiliary reductions can use every place above a rational prime.
Disjoint dyadic intervals therefore suffice without a splitting hypothesis.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Auxiliary
open Finset Filter Real
open scoped Classical
variable {I : Type} [Fintype I]

theorem dyadic (n : ℕ) (hn : 0 < n) :
    ∃ Q : I ↪ Nat.Primes, ∀ i, n < (Q i).val ∧
      (Q i).val ≤ n * 2^(Fintype.card I) := by
  let a (k : ℕ) := n * 2^k
  have ha (k : ℕ) : 0 < a k := by unfold a; positivity
  choose q hq hl hu using fun k => Nat.exists_prime_lt_and_le_two_mul (a k) (ha k).ne'
  have he (k : ℕ) : q k ≤ a (k+1) := by
    rw [show a (k+1) = 2*a k by unfold a; ring]
    exact hu k
  have hm : StrictMono a := strictMono_nat_of_lt_succ (fun k => (hl k).trans_le (he k))
  have hi : StrictMono q := by
    intro k l h
    exact (he k).trans_lt ((hm.monotone (Nat.succ_le_of_lt h)).trans_lt (hl l))
  let e := Fintype.equivFin I
  let p (i : I) : Nat.Primes := ⟨q (e i).val,hq _⟩
  have hp : Function.Injective p :=
    fun _ _ h => e.injective (Fin.ext (hi.injective (congrArg Subtype.val h)))
  refine ⟨⟨p,hp⟩,fun i => ?_⟩
  change n < q (e i).val ∧ q (e i).val ≤ a (Fintype.card I)
  exact ⟨(show n = a 0 by simp [a]).trans_lt
    ((hm.monotone (Nat.zero_le _)).trans_lt (hl _)),
    (he _).trans (hm.monotone (e i).isLt)⟩

theorem many_primes (G : ℝ) :
    ∃ Q : I ↪ Nat.Primes, ∀ i, G < ((Q i).val:ℝ) ∧
      log (Q i).val ≤ max G 0 + 2 + Fintype.card I := by
  let n := ⌈max G 0⌉₊ + 1
  obtain ⟨Q,hQ⟩ := dyadic (I:=I) n (by positivity)
  refine ⟨Q,fun i => ?_⟩
  obtain ⟨hl,hu⟩ := hQ i
  constructor
  · refine lt_trans ?_ (show (n:ℝ) < (Q i).val by exact_mod_cast hl)
    simp only [n,Nat.cast_add,Nat.cast_one]
    linarith [Nat.le_ceil (max G 0),le_max_left G 0]
  · have hp := (Q i).property.pos
    refine (log_le_log (by positivity) (show ((Q i).val:ℝ) ≤ (n:ℝ) * 2^(Fintype.card I) by
      exact_mod_cast hu)).trans ?_
    rw [log_mul (by positivity) (by positivity),log_pow]
    refine add_le_add ?_ ?_
    · have hh := log_le_sub_one_of_pos (by positivity : 0 < (n:ℝ))
      simp only [n,Nat.cast_add,Nat.cast_one] at hh ⊢
      linarith [Nat.ceil_lt_add_one (le_max_right G 0)]
    · exact mul_le_of_le_one_right (by positivity)
        (by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)])

#print axioms many_primes

end ErdosWoods.Comparison.Orders.Auxiliary
