import RelativeFirst
import SelectedContact

/-!
# First two layer estimates in a single weighted chart

Let the transverse coordinate have valuation c, and let q be half
of the flag shift. For a first pivot of reference value d=min(q,c−q),
the first kernel gains q−d on the second input. A derivative with
valuation ≥ b therefore contributes at least b−d. The sum of the
two lower bounds is min(2d,b), including when the second input is
the cheaper first pivot.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Relative
open NumberField OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
variable {p : Nat.Primes}

def base (c q : ℝ) := min q (c-q)
def next (c q b : ℝ) := min (base c q) (b-base c q)

theorem combined (c q b : ℝ) : base c q + next c q b = min (2*base c q) b := by
  rw [next,add_min,add_sub_cancel, two_mul]

/-- The first-order correction from the coefficients plus that from
the two integral inputs. -/
def second {K : Type*} [Field K] (A B DA DB T a d a' d' : K) :=
  weighted A B T a' d' + weighted DA DB T a d

variable {A B DA DB T a d a' d' : ℂ_[p]} {q c b : ℝ}

theorem transverse (hA : VBound p.val A 0) (hB : VExact p.val B c)
    (hT : VExact p.val T q) (ha : VBound p.val a 0) (hd : VBound p.val d 0)
    (low : weighted A B T a d = 0) :
    VBound p.val d (q-base c q) := by
  unfold base
  rcases le_total q (c-q) with h|h
  · rwa [min_eq_left h,sub_self]
  rw [min_eq_right h]
  have hi := ((hA.mul hT.bound).mul ha).neg
  rw [add_zero,zero_add,← eq_neg_of_add_eq_zero_right low] at hi
  apply (hB.div hT).cancel_left
  rwa [add_sub_cancel]

theorem two_layer (hA : VBound p.val A 0) (hB : VExact p.val B c)
    (hDA : VBound p.val DA 0) (hDB : VBound p.val DB b)
    (hT : VExact p.val T q) (ha : VBound p.val a 0) (hd : VBound p.val d 0)
    (ha' : VBound p.val a' 0) (hd' : VBound p.val d' 0)
    (low : weighted A B T a d = 0) :
    VBound p.val (second A B DA DB T a d a' d') (next c q b) := by
  have hd₁ := transverse hA hB hT ha hd low
  have left : VBound p.val (weighted A B T a' d') (base c q) := by
    simpa only [zero_add,add_zero,base] using first_bound hA hB.bound hT ha' hd'
  have right₁ := (hDA.mul hT.bound).mul ha
  have right₂ := (hDB.div hT).mul hd₁
  rw [zero_add,add_zero] at right₁
  rw [show b - q + (q-base c q) = b-base c q by ring] at right₂
  refine (left.mono (min_le_left ..)).add ?_
  exact (right₁.mono ((min_le_left ..).trans (min_le_left ..))).add
    (right₂.mono (min_le_right ..))

theorem two_unweighted (hA : VBound p.val A 0) (hB : VBound p.val B 0)
    (hDA : VBound p.val DA (min 0 b)) (hDB : VBound p.val DB (min 0 b))
    (hT : VExact p.val T 0) (ha : VBound p.val a 0) (hd : VBound p.val d 0)
    (ha' : VBound p.val a' 0) (hd' : VBound p.val d' 0) :
    VBound p.val (second A B DA DB T a d a' d') (min 0 b) := by
  have h1 := first_bound hA hB hT ha' hd'
  have h2 := first_bound hDA hDB hT ha hd
  simp only [add_zero,sub_zero,min_self] at h1 h2
  exact (h1.mono (min_le_left ..)).add h2

#print axioms two_layer
#print axioms two_unweighted
end ErdosWoods.Comparison.Orders.Relative
