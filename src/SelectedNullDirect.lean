import SelectedNullCalculus
import SelectedNullMean

/-!
# One column of twice the polarized energy

Collect all interactions except the reverse prime dilations into the
increment of a continuous primitive. Its derivative is expanded into
a prefix, a logarithmic transform and the two scalar moments.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Null
open Filter Finset
open scoped Classical Topology
open Trace


open Real
open scoped ArithmeticFunction.vonMangoldt

def jumpAt (f : ℕ → ℝ) (m : ℕ) := f m - f (m-1)
def low (k : Mode) (f : ℕ → ℝ) (n : ℕ) :=
  rows n (fun q => Λ q * k.char q * f (n/q))
def band (n : ℕ) := Set.Ioo (n:ℝ) (↑(n+1:ℕ):ℝ)
def hit (f : ℕ → ℝ) (n : ℕ) (z : ℝ) :=
  rows n fun m => jumpAt f m * log |1-z/m|
def transform (k : Mode) (N : ℕ) (f : ℕ → ℝ) (z : ℝ) :=
  rows N fun m => jumpAt f m * part k m z
def direct (k : Mode) (N : ℕ) (f : ℕ → ℝ) (n : ℕ) (z : ℝ) :=
  (k.disc-G)*f n - low k f n - hit f n z + transform k N f z/2 +
    k.pole * (length N f + mass N f*z)

def raw (k : Mode) (N : ℕ) (f : ℕ → ℝ) (n : ℕ) (z : ℝ) :=
  rows N (fun m => -2*jumpAt f m * kernel k (1/m) (1/z)) -
    (k.disc*f n - low k f n + k.pole * length N f) / z +
    k.pole * mass N f * log z

variable {f : ℕ → ℝ} {n N : ℕ} {z : ℝ} (k : Mode)

theorem band_lt (hz : z ∈ band n) (m : ℕ) : ((m:ℝ) < z) ↔ m ≤ n := by
  refine ⟨fun h => ?_,fun h => lt_of_le_of_lt (by exact_mod_cast h) hz.1⟩
  exact Nat.le_of_lt_succ (by exact_mod_cast h.trans hz.2)

theorem band_ne (hz : z ∈ band n) (m : ℕ) : (m:ℝ) ≠ z := by
  intro he;subst z
  exact (band_lt hz m).not.mp (lt_irrefl _) (Nat.le_of_lt_succ (by exact_mod_cast hz.2))

theorem band_pos (hz : z ∈ band n) : 0 < z :=
  (Nat.cast_nonneg n).trans_lt hz.1

theorem jump_total (f : ℕ → ℝ) (n : ℕ) :
    rows n (jumpAt f) = f n - f 0 := rows_delta n f

theorem raw_cont (N n : ℕ) (f : ℕ → ℝ) :
    ContinuousOn (raw k N f n) (Set.Ioi 0) := by
  intro x hx
  have hn : x ≠ 0 := ne_of_gt hx
  have h (m : ℕ) : ContinuousAt (fun z => kernel k (1/m) (1/z)) x :=
    (kernel_cont _ _).continuousAt.comp (continuousAt_const.div continuousAt_id hn)
  unfold raw rows
  apply ContinuousAt.continuousWithinAt
  have hs : ContinuousAt (fun z => ∑ m ∈ range N,
      -2 * jumpAt f (m+1) * kernel k (1/↑(m+1:ℕ)) (1/z)) x :=
    tendsto_finsetSum _ (fun m _ => (continuousAt_const.mul (h (m+1))).tendsto)
  exact (hs.sub
    (continuousAt_const.div continuousAt_id hn)).add
      (continuousAt_const.mul (Real.continuousAt_log hn))

theorem rate_sum (hz : z ∈ band n) (hn : n ≤ N) (h0 : f 0 = 0) (hN : f N = 0) :
    rows N (fun m => jumpAt f m * rate k m z) =
      transform k N f z/2 - (G*f n + hit f n z) := by
  let C := (1-k.sign)/2*(1+log (1/z))
  have he (m : ℕ) : jumpAt f m * rate k m z =
      C*jumpAt f m + (1/2)*(jumpAt f m * part k m z) -
      if m ≤ n then G * jumpAt f m + jumpAt f m * log |1-z/m| else 0 := by
    simp only [rate,band_lt hz,C]
    split <;> ring
  simp only [he,rows_sub,rows_add,rows_mul,rows_cut,min_eq_right hn,
    jump_total,hN,h0,hit,transform]
  ring

theorem raw_deriv (hz : z ∈ band n) (hn : n ≤ N) (h0 : f 0 = 0) (hN : f N = 0) :
    HasDerivAt (raw k N f n) (direct k N f n z / z^2) z := by
  have hp := (band_pos hz).ne'
  have hd (m : ℕ) (hm : 0 < m) : HasDerivAt
      (fun x => -2*jumpAt f m * kernel k (1/m) (1/x))
      ((1/z^2) * (jumpAt f m * rate k m z)) z := by
    have h := (kernel_deriv k (by exact_mod_cast hm) (band_pos hz) (band_ne hz m)).comp z
      ((hasDerivAt_const z (1:ℝ)).div (hasDerivAt_id' z) hp)
    apply (h.const_mul (-2*jumpAt f m)).congr_deriv
    ring
  have hs : HasDerivAt (fun x => rows N (fun m => -2*jumpAt f m * kernel k (1/m) (1/x)))
      ((1/z^2)*rows N (fun m => jumpAt f m * rate k m z)) z := by
    rw [← rows_mul]
    exact HasDerivAt.fun_sum fun m _ => hd (m+1) (Nat.succ_pos m)
  rw [rate_sum k hz hn h0 hN] at hs
  have h := (hs.sub ((hasDerivAt_const z (k.disc*f n - low k f n + k.pole * length N f)).div
      (hasDerivAt_id' z) hp)).add ((Real.hasDerivAt_log hp).const_mul (k.pole * mass N f))
  apply h.congr_deriv
  rw [direct]
  field_simp
  ring
end ErdosWoods.Comparison.Orders.Null
