import OrdersBinary
import OAI.NumberTheory.Beal.Packet

/-!
# Sector assignment and frequency bands for iterated products
-/

set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Tree
open OAI.NumberTheory.Beal Cone
open scoped Classical

variable {η : ℝ}

open WindowPrice

/-- Every fork uses exactly the two sectors attached to its children. -/
inductive Direction (η : ℝ) : Shape → Sector → Type
  | leaf (I : Sector) (hm : I.mass = η^2/100) : Direction η .leaf I
  | fork {l r : Shape} (a : Angle) (h : a.η = η)
      (L : Direction η l a.left) (R : Direction η r a.right) :
      Direction η (.fork l r) a.mid

namespace Direction

variable {s : Shape} {I : Sector}

theorem mass (q : Direction η s I) : I.mass = η^2/100 := by
  cases q with
  | leaf I hm => exact hm
  | fork a h _ _ => rw [a.mass_mid,a.omega_eq,h]

def sector : ∀ {s I}, Direction η s I → s.Leaf → Sector
  | _, _, leaf I _, _ => I
  | _, _, fork _ _ L R, i => Sum.elim L.sector R.sector i

theorem same_mass (q : Direction η s I) (i : s.Leaf) : (q.sector i).mass = I.mass := by
  induction q with
  | leaf => rfl
  | @fork l r a h L R hl hr =>
    rcases (show l.Leaf ⊕ r.Leaf from i) with i|i
    · exact (hl i).trans (a.mass_left.trans a.mass_mid.symm)
    · exact (hr i).trans (a.mass_right.trans a.mass_mid.symm)

theorem at_centre (h : Pitch η) (s : Shape) (x : ℝ)
    (hx : |x| + s.height * (η/8) ≤ Real.sqrt η/8) :
    Nonempty (Direction η s (h.sector x
      (le_trans (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (by
        have := h.pos; positivity))) hx))) := by
  induction s generalizing x with
  | leaf => exact ⟨.leaf _ h.sector_spec.2.2⟩
  | fork l r il ir =>
    rw [Shape.height, Nat.cast_add, Nat.cast_one] at hx
    have he := h.pos
    have hdim (i : ℕ) (hi : i ≤ max l.height r.height) :
        |x| + η/8 + i * (η/8) ≤ Real.sqrt η/8 := by
      have hh : (i:ℝ) ≤ ↑(max l.height r.height) := by exact_mod_cast hi
      linarith [mul_le_mul_of_nonneg_right hh (show 0 ≤ η/8 by positivity)]
    have hl : |x-η/8| + l.height * (η/8) ≤ Real.sqrt η/8 := by
      have := abs_sub x (η/8)
      rw [abs_of_pos (by positivity : 0 < η/8)] at this
      linarith [hdim _ (le_max_left _ _)]
    have hr : |x+η/8| + r.height * (η/8) ≤ Real.sqrt η/8 := by
      have := abs_add_le x (η/8)
      rw [abs_of_pos (by positivity : 0 < η/8)] at this
      linarith [hdim _ (le_max_right _ _)]
    obtain ⟨L⟩ := il _ hl
    obtain ⟨R⟩ := ir _ hr
    let a := h.fork x
      (le_trans (le_add_of_nonneg_right (by positivity)) hl)
      (le_trans (le_add_of_nonneg_right (by positivity)) hr)
      (by linarith [hdim 0 (Nat.zero_le _)])
    exact ⟨.fork a rfl L R⟩

theorem exists_direction (h : Pitch η) (s : Shape) (hs : (s.height:ℝ)^2 * η ≤ 1) :
    ∃ I, Nonempty (Direction η s I) := by
  have h₀ := h.pos
  apply Exists.intro _
  apply at_centre h s 0
  rw [abs_zero,zero_add,← mul_div_assoc,div_le_div_iff_of_pos_right (show (0:ℝ)<8 by norm_num)]
  rw [Real.le_sqrt (by positivity) h₀.le,mul_pow]
  linarith [mul_le_mul_of_nonneg_right hs h₀.le]

end Direction
end ErdosWoods.Comparison.Orders.Tree
