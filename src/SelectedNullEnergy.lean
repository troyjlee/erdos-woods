import SelectedTraceKernel

/-!
# Two scalar modes on a uniform grid

The columns indexed by i and −i give the average (principal mode) and
the half-difference (twisted mode). Integral cell n represents [n,n+1).
For an original mesh of step 1/D multiply all energies by D.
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

inductive Mode | principal | twisted
  deriving DecidableEq

def Mode.sign : Mode → ℝ
  | .principal => 1
  | .twisted => -1

def Mode.char : Mode → ℕ → ℝ
  | .principal => fun _ => 1
  | .twisted => fun n => if n%4=1 then 1 else if n%4=3 then -1 else 0

def Mode.disc : Mode → ℝ
  | .principal => 0
  | .twisted => log 4

def Mode.pole : Mode → ℝ
  | .principal => 1
  | .twisted => 0

def kernel (k : Mode) (x y : ℝ) :=
  (-2*G*min x y + entropy |x-y| - k.sign * entropy (x+y) + 2*entropy (min x y))/4

def arch (k : Mode) (N : ℕ) (f g : ℕ → ℝ) :=
  rows N fun m => rows N fun n => f m * g n * unitCost (kernel k) m n

def mass (N : ℕ) (f : ℕ → ℝ) := rows N fun n => f n * thick n

def length (N : ℕ) (f : ℕ → ℝ) :=
  rows N fun n => f n * (log (n+1:ℕ) - log n)

def pair (N : ℕ) (f g : ℕ → ℝ) (q : ℕ) :=
  rows N fun n => f n * g (n/q) * thick n

def contact (k : Mode) (N : ℕ) (f g : ℕ → ℝ) :=
  rows N fun q => Λ q * k.char q * pair N f g q

def energy (k : Mode) (N : ℕ) (f : ℕ → ℝ) :=
  arch k N f f + k.disc/2 * pair N f f 1 +
    k.pole * (length N f * mass N f) - contact k N f f

/-- Twice the polarized energy. The first argument is the profile to be extended. -/
def cross (k : Mode) (N : ℕ) (f g : ℕ → ℝ) :=
  2 * arch k N f g + k.disc * pair N f g 1 +
    k.pole * (length N f * mass N g + length N g * mass N f) -
      contact k N g f - contact k N f g

variable (k : Mode) (N : ℕ) (f g h : ℕ → ℝ)

theorem principal_kernel : kernel .principal = Trace.kernel := by
  ext x y
  simp only [kernel,Mode.sign,one_mul,Trace.kernel]

theorem kernel_symm (x y : ℝ) : kernel k x y = kernel k y x := by
  rw [kernel,kernel,min_comm,abs_sub_comm,add_comm x]

theorem arch_symm : arch k N f g = arch k N g f := by
  rw [arch,arch,rows_swap]
  refine rows_congr fun m _ _ => rows_congr fun n _ _ => ?_
  unfold unitCost rect
  rw [kernel_symm k (1/↑n) (1/↑m),kernel_symm k (1/↑n) (1/↑(m+1:ℕ)),
    kernel_symm k (1/↑(n+1:ℕ)) (1/↑m),kernel_symm k (1/↑(n+1:ℕ)) (1/↑(m+1:ℕ))]
  ring

theorem pair_one : pair N f g 1 = pair N g f 1 := by
  simp only [pair,Nat.div_one,mul_comm (f _) (g _)]

theorem cross_symm : cross k N f g = cross k N g f := by
  rw [cross,cross,arch_symm k N f g,pair_one N f g]
  ring

theorem cross_self : cross k N f f = 2 * energy k N f := by
  unfold cross energy;ring

theorem energy_add : energy k N (f + g) =
    energy k N f + energy k N g + cross k N f g := by
  have ha : arch k N (f+g) (f+g) =
      arch k N f f + arch k N f g + (arch k N g f + arch k N g g) := by
    simp only [arch,Pi.add_apply,add_mul,mul_add,rows_add];ring
  rw [arch_symm k N g f] at ha
  have hb : pair N (f+g) (f+g) 1 =
      pair N f f 1 + pair N f g 1 + (pair N g f 1 + pair N g g 1) := by
    simp only [pair,Pi.add_apply,add_mul,mul_add,rows_add];ring
  rw [pair_one N g f] at hb
  unfold energy cross
  rw [ha,hb]
  simp only [mass,length,contact,pair,Pi.add_apply,add_mul,mul_add,rows_add]
  ring

theorem cross_add : cross k N (f+g) h = cross k N f h + cross k N g h := by
  simp only [cross,mass,length,arch,contact,pair,Pi.add_apply,add_mul,mul_add,rows_add]
  ring

theorem cross_smul (c : ℝ) : cross k N (c • f) h = c * cross k N f h := by
  simp only [cross,mass,length,arch,contact,pair,Pi.smul_apply,smul_eq_mul,mul_left_comm _ c,
    rows_mul,mul_assoc c]
  ring

theorem kernel_scale {D : ℝ} (hD : 0 < D) (x y : ℝ) :
    kernel k (D*x) (D*y) =
      D * kernel k x y + D * log D * ((1-k.sign)*(x+y))/4 := by
  have he (z : ℝ) : entropy (D*z) = D * entropy z + D*z*log D := by
    by_cases hz : z=0
    · simp [hz,entropy]
    rw [entropy,entropy,log_mul hD.ne' hz]
    ring
  rw [kernel,kernel,← mul_sub,abs_mul,abs_of_pos hD,← mul_add,← mul_min_of_nonneg _ _ hD.le,
    he,he,he]
  rcases le_total x y with h|h
  · rw [min_eq_left h,abs_of_nonpos (sub_nonpos.mpr h)];ring
  rw [min_eq_right h,abs_of_nonneg (sub_nonneg.mpr h)];ring

theorem rect_scale {D : ℝ} (hD : 0 < D) (a b c d : ℝ) :
    rect (kernel k) (D*a) (D*b) (D*c) (D*d) = D * rect (kernel k) a b c d := by
  simp only [rect,kernel_scale k hD];ring
end ErdosWoods.Comparison.Orders.Null
