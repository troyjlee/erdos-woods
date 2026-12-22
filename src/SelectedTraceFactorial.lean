import SelectedTracePeriod
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

/-!
# The trace contact as a factorial sum

At integral frequency n, summing the discounts from all smaller
frequencies is the von Mangoldt transform of the integer profile. A
divisor sum identifies this transform exactly, before taking limits.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Trace
open Filter Finset
open scoped Classical Topology

open Real
open scoped ArithmeticFunction.vonMangoldt

def fac (n : ℕ) := log (n.factorial:ℝ)

@[simp] theorem fac_zero : fac 0 = 0 := by simp [fac]

theorem fac_succ (n : ℕ) : fac (n+1) = fac n + log (n+1:ℕ) := by
  rw [fac,fac,Nat.factorial_succ,Nat.cast_mul,log_mul (by positivity) (by positivity),add_comm]

theorem fac_rows (n : ℕ) : rows n (fun i => log i) = fac n := by
  induction n with
  | zero => simp
  | succ n ih => rw [rows_succ,ih,fac_succ]

theorem mangoldt_floor {n M : ℕ} (hm : n ≤ M) :
    (∑ d ∈ range (M+1), Λ d * ((n/d:ℕ):ℝ)) = fac n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hs : (∑ d ∈ range (M+1), if d ∣ n+1 then Λ d else 0) = log ↑(n+1) := by
      rw [← sum_filter]
      have eq : {d ∈ range (M+1) | d ∣ n+1} = (n+1).divisors := by
        ext d
        rw [mem_filter,mem_range,Nat.mem_divisors]
        exact ⟨fun h => ⟨h.2,by omega⟩,fun h =>
          ⟨by have := Nat.le_of_dvd (Nat.succ_pos n) h.1;omega,h.1⟩⟩
      rw [eq,ArithmeticFunction.vonMangoldt_sum]
    rw [fac_succ,← ih (by omega),← hs,← sum_add_distrib]
    refine sum_congr rfl fun d _ => ?_
    rw [Nat.succ_div]
    split <;> push_cast <;> ring

def price (H n : ℕ) := fac n - H * fac (n/H)
def centered (H n : ℕ) := price H n - n * log H

theorem price_eq {n M : ℕ} (hm : n ≤ M) (H : ℕ) :
    (∑ d ∈ range (M+1), Λ d * carry H (n/d)) = price H n := by
  rw [price,← mangoldt_floor hm,← mangoldt_floor ((Nat.div_le_self n H).trans hm),
    mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun d _ => ?_
  rw [carry_sub,Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul,mul_comm d H]
  ring

variable {H : ℕ} [NeZero H]

theorem price_succ (H n : ℕ) [NeZero H] :
    price H (n+1) = price H n +
      (log H + jump H (n+1) * (log (n+1:ℕ) - log H)) := by
  rw [price,price,fac_succ,Nat.succ_div,jump]
  split
  next h =>
    have he : (n+1:ℕ) = H * (n/H+1) := by
      have e := Nat.mul_div_cancel' h
      simp only [Nat.succ_div,h,↓reduceIte] at e
      exact e.symm
    rw [fac_succ,he,Nat.cast_mul,log_mul (NeZero.ne (H:ℝ)) (by exact_mod_cast Nat.succ_ne_zero (n/H))]
    ring
  next => rw [Nat.add_zero]; ring

theorem centered_jump {n : ℕ} (hn : 1 ≤ n) :
    centered H n - centered H (n-1) = jump H n * (log n - log H) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [centered,centered,Nat.succ_sub_one,price_succ]
  push_cast
  ring

def thick (n : ℕ) : ℝ := 1 / (n:ℝ) - 1 / (n+1:ℕ)
def mass (H N : ℕ) := rows (H*N) (fun n => carry H n * thick n)
def squares (H N : ℕ) := rows (H*N) (fun n => (carry H n)^2 * thick n)
def length (H N : ℕ) :=
  rows (H*N) (fun n => carry H n * (log (n+1:ℕ) - log n))
def contact (H N : ℕ) :=
  rows (H*N) (fun n => carry H n * price H n * thick n)

theorem mass_jump (H N : ℕ) :
    mass H N = rows (H*N) (fun n => jump H n * (1 / n)) :=
  (carry_abel H N (fun n => (1:ℝ)/n)).symm

theorem length_jump (H N : ℕ) :
    length H N = -rows (H*N) (fun n => jump H n * log n) := by
  rw [carry_abel,length]
  simp only [rows,← sum_neg_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem squares_jump (H N : ℕ) :
    squares H N = rows (H*N) (fun n =>
      ((carry H n)^2 - (carry H (n-1))^2) * (1 / n)) := by
  rw [abel (H*N) (fun n => (carry H n)^2) (fun n => (1:ℝ)/n)]
  simp only [carry_multiple,carry_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_pow,zero_mul,add_zero,sub_zero]
  rfl

theorem contact_jump (H N : ℕ) :
    contact H N = rows (H*N) (fun n =>
      (carry H n * price H n - carry H (n-1) * price H (n-1)) * (1 / n)) := by
  rw [abel (H*N) (fun n => carry H n * price H n) (fun n => (1:ℝ)/n)]
  simp only [carry_multiple,carry_zero,zero_mul,add_zero,sub_zero]
  rfl

end ErdosWoods.Comparison.Orders.Trace
