import Three.Blocks.Weight
import Mathlib.Data.Nat.Log

/-!
# Integral numerator and denominator scales for the six blocks

The denominator prime q is arbitrary here. The first block absorbs
the surplus needed for the cubic degree without affecting the
repeated part. This implements the scaling in Section 4 of
[Hexagon 2612.05329v1](https://hexagonmath.org/2612.05329v1).
-/

set_option autoImplicit false
set_option maxHeartbeats 500000
namespace ErdosWoods.Three.Blocks
open Finset

variable {N q : ℕ}

def level (q N : ℕ) := Nat.log q N / 55 + 2

theorem lower_level (hq : 1 < q) (N : ℕ) :
    N * q^55 ≤ q^(55*level q N) := by
  calc
    _ ≤ q^(Nat.log q N + 1) * q^55 :=
      Nat.mul_le_mul_right _ (Nat.lt_pow_succ_log_self hq N).le
    _ ≤ _ := by rw [← pow_add]; exact Nat.pow_le_pow_right (by omega) (by unfold level; omega)

theorem upper_level (hq : 1 < q) (hn : 0 < N) :
    q^(55*level q N) ≤ N * q^110 := by
  calc
    _ ≤ q^(Nat.log q N + 110) :=
      Nat.pow_le_pow_right (by omega) (by unfold level; omega)
    _ ≤ _ := by rw [pow_add]; exact Nat.mul_le_mul_right _ (Nat.pow_log_le_self _ hn.ne')

def moment {n : ℕ} (w b : Fin n → ℕ) := ∑ i, w i * b i

private theorem envelope {n : ℕ} {B w b : Fin n → ℕ} (hq : 1 < q)
    {u : ℕ} (budget : (∑ i, w i) ≤ u)
    (fit : ∀ i, B i ≤ q^(b i) ∧ q^(b i) ≤ B i*q) :
    (∏ i, (B i)^(w i)) ≤ q^moment w b ∧
    q^moment w b ≤ (∏ i, (B i)^(w i)) * q^u := by
  have eq : q^moment w b = ∏ i, (q^(b i))^(w i) := by
    rw [moment,← prod_pow_eq_pow_sum]
    exact prod_congr rfl fun i _ => by rw [mul_comm,pow_mul]
  rw [eq]
  refine ⟨prod_le_prod fun i _ => Nat.pow_le_pow_left (fit i).1 _,?_⟩
  calc
    _ ≤ ∏ i, (B i * q)^(w i) := prod_le_prod fun i _ => Nat.pow_le_pow_left (fit i).2 _
    _ = (∏ i, (B i)^(w i)) * q^(∑ i, w i) := by
      simp only [mul_pow,prod_mul_distrib,prod_pow_eq_pow_sum]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) budget)

namespace Data

variable {T : Catalogue} (a : Data N T)

def base (q : ℕ) (i : T.SlotAt) := Nat.log q (a.B i)+1

def target (q N : ℕ) := 3 * (55 * level q N)

def exponent (q : ℕ) (i : T.SlotAt) :=
  a.base q i + if i=0 then target q N - moment (T.weight a.row) (a.base q) else 0

def mass (q : ℕ) := moment (fun i => T.weight a.row i - 1) (a.exponent q)

theorem base_bounds (hq : 1 < q) (i : T.SlotAt) :
    a.B i ≤ q^(a.base q i) ∧ q^(a.base q i) ≤ a.B i * q := by
  refine ⟨(Nat.lt_pow_succ_log_self hq _).le,?_⟩
  rw [base,pow_succ]
  exact Nat.mul_le_mul_right _ (Nat.pow_log_le_self q (a.pos i).ne')

theorem within (hq : 1 < q) (hn : 2 ≤ N) :
    moment (T.weight a.row) (a.base q) ≤ target q N := by
  apply (Nat.pow_le_pow_iff_right hq).mp
  have s := envelope hq (T.valid a.row).2.2 (a.base_bounds hq)
  calc
    _ ≤ T.primary a.row a.B * q^T.budget := s.2
    _ ≤ N^3 * q^(55*3) := Nat.mul_le_mul (a.prod.le.trans (cubic_le hn))
      (Nat.pow_le_pow_right (by omega) T.cap)
    _ = (N*q^55)^3 := by rw [mul_pow,← pow_mul]
    _ ≤ (q^(55*level q N))^3 := Nat.pow_le_pow_left (lower_level hq N) _
    _ = _ := by rw [← pow_mul,target,mul_comm _ 3]

theorem full (hq : 1 < q) (hn : 2 ≤ N) :
    moment (T.weight a.row) (a.exponent q) = target q N := by
  have e := a.within hq hn
  simp only [exponent,moment,Nat.mul_add,mul_ite,mul_zero,sum_add_distrib,
    sum_ite_eq',mem_univ,ite_true,(T.valid a.row).1,one_mul]
  exact Nat.add_sub_of_le e

theorem fits (hq : 1 < q) (i : T.SlotAt) : a.B i ≤ q^(a.exponent q i) :=
  (a.base_bounds hq i).1.trans (Nat.pow_le_pow_right (by omega) (by unfold exponent; omega))

theorem cap (hq : 1 < q) (hn : 2 ≤ N) (i : T.SlotAt) :
    a.exponent q i ≤ target q N := by
  rw [← a.full hq hn]
  exact (Nat.le_mul_of_pos_left _ (T.positive a.row i)).trans
    (single_le_sum (f:=fun j => T.weight a.row j * a.exponent q j) (fun j _ => Nat.zero_le _)
      (mem_univ i))

theorem repeated_bounds (hq : 1 < q) :
    a.U ≤ q ^ a.mass q ∧ q ^ a.mass q ≤ a.U * q^T.budget := by
  have b : (∑ i, (T.weight a.row i - 1)) ≤ T.budget :=
    le_trans (sum_le_sum fun _ _ => Nat.sub_le _ _) (T.valid a.row).2.2
  have e : a.mass q = moment (fun i => T.weight a.row i - 1) (a.base q) := by
    simp only [mass,exponent,moment,Nat.mul_add,mul_ite,mul_zero,sum_add_distrib,
      sum_ite_eq',mem_univ,ite_true,(T.valid a.row).1,Nat.sub_self,zero_mul,add_zero]
  rw [e]
  exact envelope hq b (a.base_bounds hq)

theorem mass_le (hq : 1 < q) (hn : 2 ≤ N) : a.mass q ≤ target q N := by
  rw [← a.full hq hn]
  unfold mass moment
  apply sum_le_sum
  intro i _
  exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)

end Data

#print axioms Data.full
#print axioms Data.repeated_bounds
end ErdosWoods.Three.Blocks
