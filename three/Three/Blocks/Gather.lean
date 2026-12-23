import Three.Blocks.BinaryUnit

/-!
# Regrouping the seven subset products

Each prime occurrence goes to one or more of three input factors.
For the three cofactors we use only one further number per factor,
formed by the complementary occurrences. No division in the base
ring is needed, even at a prime dividing the repeated part.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Three.Grouped
open Finset

variable {N q : ℕ} {R : Type*} [CommSemiring R]

def face (j : Slot) : Coin → ℕ := fun i => mask i j
def back (j : Slot) : Coin → ℕ := fun i => 1 - mask i j

def remove (w : Slot → ℕ) (j : Slot) : Slot → ℕ :=
  fun l => w l - if j = l then 1 else 0

def gather (x : Coin → R) (j : Slot) := monomial (face j) x
def extra (x : Coin → R) (j : Slot) := monomial (back j) x

theorem gather_eq (x : Coin → R) (v : Slot → ℕ) :
    monomial v (gather x) = monomial (fun i => ∑ j, v j * mask i j) x := by
  simp only [monomial,gather,face,← Finset.prod_pow,← pow_mul]
  rw [prod_comm]
  refine prod_congr rfl fun i _ => ?_
  rw [prod_pow_eq_pow_sum]
  congr 1
  exact sum_congr rfl fun j _ => mul_comm _ _

theorem gather_full (k : Row) (x : Coin → R) :
    monomial (weight k) (gather x) = monomial (coins k) x := by
  rw [gather_eq,funext (covered k)]

theorem gather_remove (k : Row) (x : Coin → R) (j : Slot) :
    monomial (remove (weight k) j) (gather x) =
      monomial (fun i => coins k i - 1) x * extra x j := by
  rw [gather_eq, show (fun i => ∑ l, remove (weight k) j l * mask i l) =
    fun i => coins k i - 1 + (1 - mask i j) from funext fun i => omitted k i j]
  simp only [monomial,extra,back,pow_add,prod_mul_distrib]

variable (a : Data N)

def X (q : ℕ) (t : R) := gather (a.X q t)
def Z (q : ℕ) (t : R) := extra (a.X q t)

theorem primary_eq (hq : 1 < q) (hn : 2 ≤ N) (t : R) :
    Data.Y q N t ^ 3 = Data.Y q N t * Data.S q N t ^ 110 +
      monomial (weight a.row) (X a q t) := by
  exact (a.primary_eq hq hn t).trans (congrArg (_ + ·) (gather_full a.row (a.X q t)).symm)

theorem remove_eq (q : ℕ) (t : R) (j : Slot) :
    monomial (remove (weight a.row) j) (X a q t) = a.W q t * Z a q t j := by
  exact (gather_remove a.row (a.X q t) j).trans (congrArg (· * extra (a.X q t) j) (a.repeated_eq q t))

def raw (v : Coin → ℕ) := monomial v a.B
def exponent (q : ℕ) (v : Coin → ℕ) := moment v (a.exponent q)

theorem raw_eq (v : Coin → ℕ) (q : ℕ) (t : R) :
    monomial v (a.X q t) = (raw a v:R) * t^exponent a q v :=
  change_base t v _ _

theorem raw_fits (hq : 1 < q) (v : Coin → ℕ) : raw a v ≤ q^exponent a q v := by
  unfold raw monomial exponent moment
  rw [← prod_pow_eq_pow_sum]
  exact prod_le_prod fun i _ => by rw [Nat.mul_comm,pow_mul]; exact Nat.pow_le_pow_left (a.fits hq i) _

theorem exponent_cap (hq : 1 < q) (hn : 2 ≤ N) (v : Coin → ℕ)
    (hv : ∀ i, v i ≤ 1) : exponent a q v ≤ Data.target q N := by
  rw [← a.full hq hn]
  exact sum_le_sum (s:=univ) fun i _ => Nat.mul_le_mul_right (a.exponent q i)
    ((hv i).trans (bucket.positive a.row i))

theorem face_one : ∀ j i, face j i ≤ 1 := by decide +kernel
theorem back_one : ∀ j i, back j i ≤ 1 := fun _ _ => Nat.sub_le _ _

#print axioms primary_eq
#print axioms remove_eq
end ErdosWoods.Three.Grouped
