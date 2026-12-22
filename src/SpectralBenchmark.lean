import LocalMainJet
import SpectralTarget

/-!
# A single explicit reading for the entire comparison

Use the reference one-layer pivot and the truncated two-layer pivot.
The common extraction and the extra Frobenius unit contribute on disjoint
sets of primes. The main slot needs neither. This fixes the reading once
and for all, independently of any precision or frequency subdivision.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Local
open NumberField Real OAI.NumberTheory.Transcendence.Arith
open ErdosWoods.Comparison.Four.Spectral
open Selected Relative

def profile (j : Row) (p : ℕ) (a : Site) : Reading where
  one := benchmark (effWeight p a.1) (fun x => Local.saved p a.1 x + shiftCredit p a.1 x)
  two z := min (2*effWeight p a.1*pivot 0 z) (floorAt j p a)

theorem profile_integrable (s : Size) (j : Row) (p : ℕ) (a : Site) :
    s.Integrable (profile j p a).one (profile j p a).two := by
  apply Size.Integrable.of_continuous
  · dsimp only [profile]
    exact fun x _ => continuous_benchmark _ _ x
  dsimp only [profile]
  exact (continuous_const.mul (continuous_pivot 0)).min continuous_const

theorem profile_valid (s : Size) (j : Row) (p : ℕ) (a : Site) :
    (profile j p a).Valid s p j a := by
  have hi := profile_integrable s j p a
  unfold Reading.Valid
  by_cases he : a.1 = 0
  · rw [ite_eq_left he]
    refine ⟨hi,fun x _ z _ => ?_,fun z _ => ?_⟩ <;>
      simp [profile,benchmark,he,effWeight_zero,Local.saved,shiftCredit_main,floorAt]
  rw [ite_eq_right he]
  by_cases hl : 5 ≤ p
  · rw [ite_eq_left hl]
    refine ⟨hi,fun x _ z _ => ?_,fun z _ => ?_⟩ <;>
      simp [profile,benchmark,effWeight_large hl,Local.saved,hl,shiftCredit_main,
        floorAt,he,measuredFloor]
  rw [ite_eq_right hl]
  refine ⟨hi,fun x hx z _ => ?_,fun z _ => ?_⟩
  · simp [profile,benchmark,Local.saved,he,hl,shiftCredit_small hx (lt_of_not_ge hl)]
  have hs : extraction Size.mainSlot.mark p a.1 = 0 := by
    have h := saved_main p a.1
    simpa [Local.saved,he,hl] using h
  simp [profile,floorAt,he,measuredFloor,hl,hs]

def reading (j : Row) (q : Ratio) {E : Type} [Field E] [NumberField E]
    (v : FinPlace E) := profile j v.resPrime.val (q.exponents v.resPrime.val)

theorem reading_valid (s : Size) (y : ℕ) (j : Row) :
    LocalReadings s y j (reading j (Row.ratio y j)) :=
  fun _ _ => profile_valid _ _ _ _

theorem reading_one (j : Row) (q : Ratio) {E : Type} [Field E] [NumberField E]
    (v : FinPlace E) (x : Slot) (z : ℝ) :
    (reading j q v).one x z = rate q v.resPrime.val * pivot x.i z +
      (Local.saved v.resPrime.val (q.z.factorization v.resPrime.val) x +
        shiftCredit v.resPrime.val (q.z.factorization v.resPrime.val) x) := rfl

theorem reading_two (j : Row) (q : Ratio) {E : Type} [Field E] [NumberField E]
    (v : FinPlace E) (z : ℝ) :
    (reading j q v).two z = min (2 * rate q v.resPrime.val * pivot 0 z)
      (floorAt j v.resPrime.val (q.exponents v.resPrime.val)) := rfl

theorem reading_still (j : Row) (q : Ratio) {E : Type} [Field E] [NumberField E]
    (v : FinPlace E) (hw : rate q v.resPrime.val = 0) (z : ℝ) :
    (reading j q v).two z = min 0 (floorAt j v.resPrime.val (q.exponents v.resPrime.val)) := by
  rw [reading_two,hw,mul_zero,zero_mul]

end ErdosWoods.Comparison.Orders.Local

namespace ErdosWoods.Comparison.Orders
open NumberField ErdosWoods.Comparison.Four.Spectral Selected

def BenchmarkBound : Prop :=
  ∀ (s : Size) (y : ℕ) (hy : Row.Ready y s.cut) (j : Row),
    letI : IsGalois ℚ (FieldOf y j) := row_galois hy.positive j
    let r := radicals hy.positive j
    let A := Prices.primes s y
    r.Stable (r.selectedFlags A) (r.selectedMarks s) →
      r.EquationFour s A (Local.reading j (Row.ratio y j))

theorem BenchmarkBound.height (upper : BenchmarkBound) : SpectralHeight := by
  intro s y hy j
  let _ : IsGalois ℚ (FieldOf y j) := row_galois hy.positive j
  dsimp only
  intro hs
  exact ⟨_,Local.reading_valid s y j,upper s y hy j hs⟩

#print axioms Local.reading_valid
#print axioms BenchmarkBound.height
end ErdosWoods.Comparison.Orders
