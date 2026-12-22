import OrdersGallery

/-!
# Handling the integral clearing cost

The real energy spent at a pivot is nonnegative. It is the sum of the
centered charge and the energy needed to make both coordinates integral.
These identities keep the latter term explicit until the height sum.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Jet
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.Beal.ProbeCalculus OAI.NumberTheory.Beal.ProbeCalculus.BProbe
open NumberField

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K]
variable {b : Budget p} {P : Prism p K}
variable (T : Frame L P b) (I : Sector)
variable {j : ℕ} {s : Jets.Slot p K} {g : Strip b}
open Transport ErdosWoods.Comparison.Orders.Symmetric
open scoped Matrix Classical

variable {n : ℕ} {D : Band} {c : ℝ}
variable {F : Jets.Slot p K → Pairing P.R} {N M A B : Pairing P.R}
variable {l h : List (Jets.Slot p K)}

def volumeWeight (l h : List (Jets.Slot p K)) (n : ℕ) : ℝ :=
  rank n * ((n/2:ℝ) * l.length + h.length)

def clearance (P : Prism p K) (F : Jets.Slot p K → Pairing P.R)
    (l h : List (Jets.Slot p K)) (n : ℕ) : ℝ :=
  rank n * n * ((n/2:ℝ) * (l.map (depthShift P F)).sum + (h.map (depthShift P F)).sum)

theorem charge_main (P : Prism p K) (F : Jets.Slot p K → Pairing P.R)
    (s : Jets.Slot p K) (N : Pairing P.R) (n : ℕ) :
    bill P s (reduced P s N [] n) Fin.val =
      charge P F s N n + rank n * n * (n/2:ℝ) * depthShift P F s := by
  unfold bill charge diagonalValue
  simp only [reduced, others, List.map_nil, List.prod_nil, one_smul,
    mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, row_sum]
  ring

theorem charge_shift (P : Prism p K) (F : Jets.Slot p K → Pairing P.R)
    (s : Jets.Slot p K) (N : Pairing P.R) (h : List (Jets.Slot p K)) (n : ℕ) :
    bill P s (reduced P s N h n) (fun _ => 1) =
      listCharge P F h s N n + rank n * n * depthShift P F s := by
  simp only [bill, reduced, listCharge, Matrix.smul_apply, smul_eq_mul, Nat.cast_one, one_mul,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ErdosWoods.Comparison.Orders.Symmetric.Rows, Fintype.card_fin,
    nsmul_eq_mul, rank, Nat.cast_add, Nat.cast_one]
  ring

omit [NumberField K] in
theorem weight_main (s : Jets.Slot p K) (l : List (Jets.Slot p K)) (n : ℕ) :
    volumeWeight (s::l) [] n = volumeWeight l [] n + (∑ a : Rows n, a.val : ℕ) := by
  rw [Nat.cast_sum,row_sum]
  simp only [volumeWeight,List.length_cons,Nat.cast_add,Nat.cast_one]
  ring

omit [NumberField K] in
theorem weight_shift (s : Jets.Slot p K) (l h : List (Jets.Slot p K)) (n : ℕ) :
    volumeWeight l (s::h) n = volumeWeight l h n + (∑ _a : Rows n, 1 : ℕ) := by
  simp only [volumeWeight, List.length_cons, Finset.sum_const, Finset.card_univ,
    ErdosWoods.Comparison.Orders.Symmetric.Rows, Fintype.card_fin, rank, smul_eq_mul]
  push_cast
  ring

theorem chart_main (P : Prism p K) (N A : Pairing P.R) (s : Jets.Slot p K) (n : ℕ) :
    chart P (N * A * raise P s 1) [] n = chart P N [] n * rho n A * shifts P s Fin.val := by
  simp only [chart,markers,List.map_nil,List.prod_nil,one_smul,rho_mul,raise,rho_diag,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    pow_one, one_pow, mul_one, shifts]

theorem chart_shift (P : Prism p K) (N A : Pairing P.R) (s : Jets.Slot p K)
    (h : List (Jets.Slot p K)) (n : ℕ) :
    chart P N (s::h) n * rho n A = chart P N h n * rho n A *
      shifts P s (fun _ => 1) := by
  have he : shifts P s (fun _ : Rows n => 1) = P.eta s • (1 : Matrix (Rows n) (Rows n) P.R) := by
    ext i j
    simp [shifts,Matrix.diagonal_apply,Matrix.one_apply,mul_ite]
  rw [he, Matrix.mul_smul, Matrix.mul_one, chart, chart, Matrix.smul_mul, Matrix.smul_mul,
    smul_smul]
  rfl

omit [NumberField K] in
theorem limit_order (l h : List (Jets.Slot p K)) (s : Jets.Slot p K)
    (hb : 2*(n*l.length + h.length) ≤ b.n) (a : Rows n) : 2*order l h s a ≤ b.n := by
  have ha : a.val ≤ n := by omega
  exact le_trans (Nat.mul_le_mul_left 2
    (Nat.add_le_add (Nat.mul_le_mul ha (List.count_le_length ..)) (List.count_le_length ..))) hb

#print axioms charge_main
#print axioms chart_shift
end ErdosWoods.Comparison.Orders.Jet
