import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Quadratic tests for one seventh-power endpoint

A large integral root forces a bound on the leading coefficient.
For the remaining quadratics, test the discriminant and both possible
numerators, using only integer arithmetic.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace ErdosWoods.Three.Benelux.Dividing.Edge

private def miss (a z : ℤ) : Bool :=
  decide (z % a ≠ 0 ∨ z.natAbs < 1000*a.natAbs)

private theorem hit {u a z : ℤ} (hi : 1000 ≤ |u|) (e : z = a*u) :
    miss a z = false := by
  have ab : 1000 ≤ u.natAbs := by rw [←Int.natCast_natAbs] at hi;omega
  have m := Nat.mul_le_mul_right a.natAbs ab
  rw [e,miss,decide_eq_false_iff_not,Int.mul_emod_right,Int.natAbs_mul,mul_comm a.natAbs]
  exact not_or.mpr ⟨by simp,not_lt.mpr m⟩

private def reject (a b c : ℤ) : Bool :=
  if a == 0 then
    if b == 0 then c != 0 else miss b (-c)
  else if 1000000*a.natAbs > 1000*b.natAbs+c.natAbs then true
  else
    let d := b*b-4*a*c
    let r := (d.natAbs.sqrt:ℤ)
    if r*r == d then miss (2*a) (r-b) && miss (2*a) (-r-b) else true

private theorem leading {u a b c : ℤ} (hi : 1000 ≤ |u|)
    (e : a*u^2+b*u+c=0) : 1000000*a.natAbs ≤ 1000*b.natAbs+c.natAbs := by
  have h : |a| * |u| * |u| ≤ |b| * |u|+|c| := by
    rw [← abs_mul,← abs_mul,←abs_mul,
      show a*u*u = -(b*u+c) by linarith only [e],abs_neg]
    exact abs_add_le _ _
  have m := mul_le_mul_of_nonneg_left hi (abs_nonneg a)
  have n := mul_le_mul_of_nonneg_left hi (abs_nonneg c)
  have l : 1000000 * |a| ≤ 1000 * |b|+|c| := by
    apply le_of_mul_le_mul_right _ (by omega : 0 < |u|)
    linarith only [h,n,mul_le_mul_of_nonneg_right m (abs_nonneg u)]
  rw [←Int.natCast_natAbs,←Int.natCast_natAbs,←Int.natCast_natAbs] at l
  omega

private theorem reject_false {u a b c : ℤ} (hi : 1000 ≤ |u|)
    (e : a*u^2+b*u+c=0) : reject a b c = false := by
  unfold reject
  split
  · rename_i h
    rw [beq_iff_eq] at h
    split
    · rename_i hb
      rw [beq_iff_eq] at hb
      have : c=0 := by simpa [h,hb] using e
      simp [this]
    exact hit hi (by simp [h] at e;linarith only [e])
  rw [ite_eq_right (not_lt.mpr (leading hi e))]
  have disc : b*b-4*a*c=(2*a*u+b)^2 := by
    linarith only [congrArg (fun w : ℤ => 4*a*w) e]
  dsimp only
  rw [disc, Int.natAbs_pow,Nat.sqrt_eq', Int.natCast_natAbs]
  rcases le_total 0 (2*a*u+b) with h|h
  · rw [abs_of_nonneg h,←sq,beq_self_eq_true,ite_eq_left rfl,hit hi (by ring : 2*a*u+b-b=2*a*u)]
    rfl
  rw [abs_of_nonpos h,←sq,neg_sq,beq_self_eq_true,ite_eq_left rfl,
    hit hi (by ring : - -(2*a*u+b)-b=2*a*u),Bool.and_false]

/-- Fixing F and the deviation D = 63F−G determines a quadratic in u. -/
def checkFD (F D : ℤ) : Bool :=
  let G := 63*F-D
  let p := 14076-D-F
  (F == -8 && D == -203) ||
    reject (63504-D*G) (-508032+(G-D)*p-14364*G) (p*(p-14364)+(120+D)*15876)

/-- For small t the analogous pair is (t,G). -/
def checkTG (t G : ℤ) : Bool :=
  (t == 62) || reject (512-G*t) (126*t*t-14076*t-4096+G*(126-t))
    (128*t*t-30468*t+1788936-2*G)

theorem checkedFD {u t F D G : ℤ} (hi : 1000 ≤ |u|) (chk : checkFD F D = true)
    (g : G=63*F-D) (a : G*(u+1)=64*F+126*t-14076)
    (b : 8*u^2-(64+F*t)*u+2*t^2-228*t+240+2*D=0) :
    F= -8 ∧ D= -203 := by
  unfold checkFD at chk
  dsimp only at chk
  have h : (63*F-D)*u+(14076-D-F)=126*t := by rw [g] at a;linarith only [a]
  rw [reject_false hi, Bool.or_false, Bool.and_eq_true,beq_iff_eq,beq_iff_eq] at chk
  · exact chk
  linarith only [congrArg (fun x : ℤ => 7938*x) b,
    congrArg (fun x : ℤ => x*x-(63*F*u+14364)*x) h]

theorem checkedTG {u t F D G : ℤ} (hi : 1000 ≤ |u|) (chk : checkTG t G = true)
    (g : G=63*F-D) (a : G*(u+1)=64*F+126*t-14076)
    (b : 8*u^2-(64+F*t)*u+2*t^2-228*t+240+2*D=0) :
    t=62 := by
  unfold checkTG at chk
  rw [reject_false hi, Bool.or_false,beq_iff_eq] at chk
  · exact chk
  have m : G*u+G-126*t+14076=64*F := by linarith only [a]
  linarith only [b,g,congrArg (fun x : ℤ => x*(126-t*u)) m]


/- A necessary condition for either fallback test to fail. These
Horner forms let the first pass use only natural-number arithmetic. -/
private theorem require_square {a b c : ℤ} (h : reject a b c = false) :
    ∃ r : ℤ, b*b-4*a*c=r*r := by
  by_cases z : a=0
  · exact ⟨b,by simp [z]⟩
  unfold reject at h
  simp only [beq_iff_eq,z,ite_false] at h
  split at h
  · contradiction
  split at h
  · rename_i eq
    exact ⟨_,eq.symm⟩
  contradiction

theorem fd_square {F D : ℤ} (h : checkFD F D=false) :
    ∃ r : ℤ, 3969*((((F+552)*F+49488-16*D)*D+(((2*F+120)*F+5120)*F+3396096))*D+
      ((((F+576)*F+99008)*F+5527296)*F+202549248))=r*r := by
  unfold checkFD at h
  dsimp only at h
  obtain ⟨r,hr⟩ := require_square (Bool.or_eq_false_iff.mp h).2
  exact ⟨r,by rw [←hr];ring⟩

theorem tg_square {t G : ℤ} (h : checkTG t G=false) :
    ∃ r : ℤ, ((t*t-260*t+15876)*G+
      (260*t*t*t-61968*t*t+3616784*t-1028096))*G+
      (15876*t^4-3547152*t^3+196839440*t^2+177709056*t-3646963712)=r*r := by
  unfold checkTG at h
  obtain ⟨r,hr⟩ := require_square (Bool.or_eq_false_iff.mp h).2
  exact ⟨r,by rw [←hr];ring⟩

end ErdosWoods.Three.Benelux.Dividing.Edge
