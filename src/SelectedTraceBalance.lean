import SelectedTraceFactorial

/-!
# Exact balance of the scalar trace

After summing a row of the real kernel to infinity, each column gives
a factorial term, an odd residue, and elementary harmonic terms.
Summation by parts cancels the factorials from the finite contact.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Trace
open Filter Finset
open scoped Classical Topology

open Real
variable {H : ℕ} [NeZero H]

/-- Value of the completed row, before multiplying by the jump. -/
def rowValue (H : ℕ) [NeZero H] (n : ℕ) : ℝ :=
  2 * centered H n -
    if H ∣ n then 0 else (H:ℝ) * (slope (n:ZMod H) + (log n - log H))

def restored (H : ℕ) [NeZero H] (N : ℕ) :=
  rows (H*N) (fun n => jump H n * rowValue H n / n) - G * squares H N +
    2 * length H N * mass H N - 2 * contact H N

def harm (n : ℕ) := rows n (fun i => (1:ℝ)/i)
def logHarm (n : ℕ) := rows n (fun i => log i / i)

theorem price_prev {n : ℕ} (hn : 1 ≤ n) (H : ℕ) [NeZero H] :
    price H (n-1) = price H n -
      (log H + jump H n * (log n - log H)) := by
  have e := price_succ H (n-1)
  rw [Nat.sub_add_cancel hn] at e
  exact eq_sub_of_add_eq e.symm

theorem balance_term {n : ℕ} (hn : 1 ≤ n) (H : ℕ) [NeZero H] :
    jump H n * rowValue H n / n -
      G * (((carry H n)^2 - (carry H (n-1))^2) * (1 / n)) -
      2 * ((carry H n * price H n - carry H (n-1) * price H (n-1)) * (1 / n)) =
    oddTerm H n + (log H - G * (H-1)) * (jump H n * (1/n)) -
      (H-1) * log H * (1/n) -
      2 * (H-1) * (jump H n * ((log n - log H) / n)) -
      2 * log H * jump H n := by
  have hp : carry H (n-1) = carry H n - jump H n := by rw [jump_prev hn]; ring
  have h : (n:ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  rw [price_prev hn,hp,rowValue,oddTerm,centered,jump]
  split
  next hd =>
    rw [(cast_eq_zero n).mpr hd,oddWeight_zero,slope_zero,
      show carry H n = 0 by rw [carry,Nat.mod_eq_zero_of_dvd hd,Nat.cast_zero]]
    field_simp
    ring
  next hd =>
    rw [mul_sub (H:ℝ) (oddWeight (n:ZMod H) * _) _,← mul_assoc (H:ℝ) (oddWeight _),
      gap_nat hd]
    field_simp
    ring

theorem mass_eq (H : ℕ) [NeZero H] (N : ℕ) :
    mass H N = harm (H*N) - harm N := by
  rw [mass_jump,rows_jump,Nat.mul_div_cancel_left N (NeZero.pos H),← rows_mul]
  congr 1
  refine rows_congr fun n hn _ => ?_
  rw [Nat.cast_mul]
  field_simp [NeZero.ne (H:ℝ)]

theorem length_eq (H : ℕ) [NeZero H] (N : ℕ) :
    length H N = H * (N * log H + fac N) - fac (H*N) := by
  rw [length_jump,rows_jump,Nat.mul_div_cancel_left N (NeZero.pos H),fac_rows,neg_sub]
  have e : rows N (fun n => log (H*n:ℕ)) = N * log H + fac N := by
    refine (rows_congr (g:=fun n => log H + log n) fun n hn _ => by
      rw [Nat.cast_mul,log_mul (NeZero.ne _) (by positivity)]).trans ?_
    rw [rows_add,fac_rows]
    simp [rows]
  rw [e]

theorem logHarm_jump (H : ℕ) [NeZero H] (N : ℕ) :
    rows (H*N) (fun n => jump H n * ((log n - log H)/n)) =
      logHarm (H*N) - log H * harm (H*N) - logHarm N := by
  rw [rows_jump,Nat.mul_div_cancel_left N (NeZero.pos H),← rows_mul]
  unfold logHarm harm
  rw [← rows_mul,← rows_sub]
  congr 1
  · exact rows_congr fun _ _ _ => by ring
  refine rows_congr fun n hn _ => ?_
  rw [Nat.cast_mul,log_mul (NeZero.ne _) (by positivity)]
  field_simp [NeZero.ne (H:ℝ)]
  ring

def remainder (H N : ℕ) : ℝ :=
  (2 * length H N + log H - G * (H-1)) * (harm (H*N) - harm N) +
    (H-1) * (log H * harm (H*N) - 2 * (logHarm (H*N) - logHarm N))

theorem balance (H : ℕ) [NeZero H] (N : ℕ) :
    restored H N = rows (H*N) (oddTerm H) + remainder H N := by
  have he := rows_congr (N:=H*N) (fun n hn _ => balance_term hn H)
  simp only [rows_sub,rows_add,rows_mul,← contact_jump,← squares_jump,← mass_jump,
    jump_total,logHarm_jump,mass_eq] at he
  rw [restored,mass_eq,remainder]
  unfold harm at *
  linear_combination he

#print axioms balance
end ErdosWoods.Comparison.Orders.Trace
