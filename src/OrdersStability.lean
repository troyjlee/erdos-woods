import OrdersProduct

/-!
# Strict stability for the four-term spectral data

The sum of the two column masses is M. In the stability comparison the
marks have mass M/2, even if the degrees of the auxiliary radicals drop.
We prove the strict inequality for every nonzero vector of the splitting
field, including the vertical line.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders
open NumberField Real Finset OAI.NumberTheory.Transcendence.Arith
open scoped Classical

structure Flags (E : Type*) [Field E] [NumberField E] where
  places : Finset (FinPlace E)
  root : FinPlace E → E
  weight : FinPlace E → ℝ
  nonneg : ∀ v ∈ places, 0 ≤ weight v
  twelfth : ∀ v ∈ places, root v ^ 12 = 1

structure Marks (E : Type*) [Field E] (I : Type*) where
  slots : Bool → Finset I
  row : Bool → I → Fin 2 → E
  mass : Bool → I → ℝ
  nonneg : ∀ b i, i ∈ slots b → 0 ≤ mass b i

variable {E : Type*} [Field E] [NumberField E] {t : ℚ} {I : Type*}
variable (f : Flags E) (m : Marks E I)

def Flags.total : ℝ := ∑ v ∈ f.places, v.place.weight * f.weight v

def Flags.part (z : E) (u : Fin 2 → E) : ℝ :=
  ∑ v ∈ f.places with aligned u (flag z (f.root v)), v.place.weight * f.weight v

def Marks.column (b : Bool) : ℝ := ∑ i ∈ m.slots b, m.mass b i

def Marks.total := ∑ b, m.column b

def Marks.part (l : Lifts Gal(E/ℚ)) (u : Fin 2 → E) : ℝ :=
  (∑ g : Gal(E/ℚ), ∑ i ∈ m.slots (l.col g) with
    aligned u (fun j => g.symm (m.row (l.col g) i j)), m.mass (l.col g) i) /
       Fintype.card Gal(E/ℚ)

theorem Marks.part_le (l : Lifts Gal(E/ℚ)) (u : Fin 2 → E) :
    m.part l u ≤ m.total / 2 := by
  rw [Marks.part, l.card]
  have hd : 0 < (l.degree:ℝ) := Nat.cast_pos.mpr l.pos
  apply (div_le_iff₀ (by positivity : (0:ℝ) < 2 * l.degree)).mpr
  rw [show m.total / 2 * (2 * l.degree) = l.degree * m.total by ring,
      Marks.total,← l.sum m.column]
  refine sum_le_sum fun g _ => ?_
  exact sum_le_sum_of_subset_of_nonneg (filter_subset ..)
    fun i hi _ => m.nonneg (l.col g) i hi

namespace Radicals
variable (r : Radicals t E)

theorem unique_flag {u : Fin 2 → E} (hu : u ≠ 0) {w v : E}
    (hw : aligned u (flag r.z w)) (hv : aligned u (flag r.z v)) : w = v := by
  rw [← r.distinct]
  unfold aligned at *
  by_cases ha : u 0 = 0
  · have hb : u 1 ≠ 0 := by
      intro he
      apply hu
      funext i
      rcases show i = 0 ∨ i = 1 by omega with rfl|rfl
      · exact ha
      · exact he
    apply mul_left_cancel₀ hb
    linear_combination flag r.z w 1 * hv - flag r.z v 1 * hw
  · apply mul_left_cancel₀ ha
    linear_combination flag r.z w 0 * hv - flag r.z v 0 * hw

theorem part_le {a : ℤ} {b : ℕ} (ht : |(t:ℝ)| < 1) (hb : 0 < b)
    (rat : b * t = (a:ℚ))
    (close : ∀ v ∈ f.places, 6 * f.weight v ≤ -log (v.abv (r.U-f.root v)))
    (u : Fin 2 → E) (hu : u ≠ 0) :
    f.part r.z u ≤ (log b / 12 + log 2) / 6 := by
  let s := f.places.filter (fun v => aligned u (flag r.z (f.root v)))
  by_cases he : s.Nonempty
  · obtain ⟨v,hv⟩ := he
    obtain ⟨hp,hf⟩ := mem_filter.mp hv
    apply r.flag_bound ht hb rat (f.twelfth v hp) s f.weight
    intro w hw
    obtain ⟨hw',h⟩ := mem_filter.mp hw
    rw [r.unique_flag hu hf h]
    exact close w hw'
  · change (∑ v ∈ s, v.place.weight * f.weight v) ≤ _
    rw [not_nonempty_iff_eq_empty.mp he,sum_empty]
    have h1 : 1 ≤ (b:ℝ) := by exact_mod_cast hb
    exact div_nonneg (add_nonneg (div_nonneg (log_nonneg h1) (by norm_num))
      (log_nonneg (by norm_num))) (by norm_num)

variable [IsGalois ℚ E]

def Stable : Prop := ∀ u : Fin 2 → E, u ≠ 0 →
  2 * (f.part r.z u + m.part r.lifts u) < f.total + m.total / 2

/-- The numerical certificate only needs to bound M, the sum of both
column masses. No condition on the positions of the marks is needed. -/
theorem stable {a : ℤ} {b : ℕ} (ht : |(t:ℝ)| < 1) (hb : 0 < b)
    (rat : b * t = (a:ℚ))
    (close : ∀ v ∈ f.places, 6 * f.weight v ≤ -log (v.abv (r.U-f.root v)))
    (large : 28 ≤ log b)
    (flags : (log b - 0.01 - 3 * log 2 - 3/2 * log 3) / 6 ≤ f.total)
    (cert : 0.01 + 5 * log 2 + 3/2 * log 3 + 3*m.total < 28 * 5/6) :
    r.Stable f m := by
  intro u hu
  linarith only [large, flags, cert, r.part_le f ht hb rat close u hu, m.part_le r.lifts u]

end Radicals

#print axioms Radicals.stable
end ErdosWoods.Comparison.Orders
