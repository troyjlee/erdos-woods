import Three.BeneluxTraceOdd
import Three.BeneluxTraceTaylor

/-!
# Powers of a characteristic root

Trace terms are integers approximating powers of the larger root.
This remains true at every new stride.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Vieta.Taylor

structure Root (z : ℤ) (t : ℝ) : Prop where
  high : 2 ≤ t
  trace : t+t⁻¹ = (z:ℝ)+2

theorem exists_root {z : ℤ} (high : 16≤z) : ∃ t : ℝ, Root z t := by
  have zh : (16:ℝ) ≤ z := by exact_mod_cast high
  let w := Real.sqrt ((z:ℝ)*(z+4))
  have sq : w^2=(z:ℝ)*(z+4) := Real.sq_sqrt (by nlinarith)
  let t := ((z:ℝ)+2+w)/2
  have h : 2≤t := by dsimp [t,w];linarith only [zh,Real.sqrt_nonneg ((z:ℝ)*(z+4))]
  refine ⟨t,h,?_⟩
  have p : 0<t := by linarith
  apply mul_left_cancel₀ p.ne'
  rw [mul_add,mul_inv_cancel₀ p.ne']
  dsimp [t]
  linear_combination sq/4

namespace Root
variable {z : ℤ} {t : ℝ} (e : Root z t)
include e

theorem pos : 0<t := by linarith [e.high]

theorem inv_le : t⁻¹≤1/2 := by
  rw [inv_eq_one_div];exact one_div_le_one_div_of_le (by norm_num) e.high

theorem ge : (z:ℝ)+1 ≤ t := by linarith only [e.trace,e.inv_le]

theorem powers (k : ℕ) :
    (U z (k+1):ℝ)-t⁻¹*U z k=t^k ∧ (U z (k+1):ℝ)-t*U z k=(t⁻¹)^k := by
  induction k with
  | zero => simp [U]
  | succ k ih =>
    change (U z (k+2):ℝ)-t⁻¹*U z (k+1)=t^(k+1) ∧
      (U z (k+2):ℝ)-t*U z (k+1)=(t⁻¹)^(k+1)
    rw [U.eq_3 z k,pow_succ,pow_succ]
    push_cast
    rw [←e.trace,←ih.1,←ih.2]
    have p := e.pos
    constructor <;> field_simp <;> ring

theorem trace_power (k : ℕ) : (traceU z k:ℝ)=t^k+(t⁻¹)^k := by
  unfold traceU
  push_cast
  rw [←e.trace,←(e.powers k).1,←(e.powers k).2];ring

theorem stride {r : ℕ} (rp : 0<r) : Root (traceU z r-2) (t^r) := by
  constructor
  · exact e.high.trans (le_self_pow₀ (by linarith [e.high]) rp.ne')
  · push_cast
    rw [e.trace_power,inv_pow];ring

theorem factor {a : ℤ} (sign : a=1 ∨ a= -1) (k : ℕ) :
    ((U z (k+1):ℝ)-a*U z k)*(1+a*t⁻¹)=t^k+a*(t⁻¹)^(k+1) := by
  have p := e.pos
  rw [pow_succ,←(e.powers k).1,←(e.powers k).2]
  rcases sign with rfl|rfl <;> norm_num <;> field_simp <;> ring

def integer (z : ℤ) (h : ℕ) := if h=0 then (1:ℤ) else traceU z h

theorem close (h : ℕ) : |(integer z h:ℝ)-t^h| ≤ t⁻¹ := by
  have p := e.pos
  unfold integer
  split
  · subst h;simp;positivity
  · rw [e.trace_power,add_sub_cancel_left,abs_of_pos (by positivity)]
    exact pow_le_of_le_one (by positivity) (by linarith [e.inv_le]) (by assumption)

end Root

theorem trace_parity {z : ℤ} (ev : 4∣z) (k : ℕ) (p : k≠0) :
    Root.integer z k%4=2 := by
  have d := ev.trans (trace_dvd z k)
  rw [Root.integer,ite_eq_right p]
  omega

#print axioms Root.close
end ErdosWoods.Three.Benelux.Vieta.Taylor
