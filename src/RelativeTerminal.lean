import RelativeAbsolute

/-!
# Summing the actual packet readings over slots and columns

Unfold the cumulative value at the terminal multiplicity. After
discounting by the shift powers, its sum is the benchmark in logarithm
units less the polar normalization.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Radicals
open NumberField Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Jets hiding Slot
open OAI.NumberTheory.Transcendence.Arith
open ErdosWoods.Comparison.Four.Spectral
open ErdosWoods.Comparison.Orders.Symmetric (Pairing)
open Selected Relative Descent Local Haar
open scoped Classical
variable {y : ℕ} {j : Row} {E : Type} [Field E] [NumberField E]
  (r : Radicals (Row.ratio y j).value E) (v : FinPlace E)
  {s : Size} {u : ℝ} {x : Slot} {b : Bool} {i n : ℕ}
  (D : DualPair v.resPrime r.coeff.val.toRingHom)
  (T : ShiftAt (Row.ratio y j) v.resPrime u)

open Finset

def readSum (s : Size) (j : Row) (q : Ratio) (v : FinPlace E) (u : ℝ) :=
  ∑ i ∈ range 10, ∑ b : Bool, readAt s v.resPrime b i u (reading j q v).one
    (reading j q v).two / (v.resPrime.val:ℝ)^i

def commonSum (s : Size) (v : FinPlace E) (C : Slot → ℝ) (u : ℝ) :=
  ∑ i ∈ range 10, ∑ b : Bool, commonAt s v.resPrime b i u C / (v.resPrime.val:ℝ)^i

theorem request_terminal (s : Size) (hu : 1 ≤ u) (i : ℕ) (b : Bool) :
    let p := v.resPrime
    let q := Row.ratio y j
    let m := multiplicity s p b i u
    let L := reading j q v
    r.requestCost v s u (r.indexAt v i b) m * log p.val =
      log p.val * readAt s p b i u L.one L.two - commonAt s p b i u (pole q v) := by
  have hl : 0 < log v.resPrime.val := log_pos (by exact_mod_cast v.resPrime.property.one_lt)
  dsimp only
  cases ha : active s v.resPrime b i u with
  | none =>
    have he := multiplicity_zero_iff.mpr ha
    rw [readAt_zero _ _ he,he,r.request_zero,commonAt,he]
    simp
  | some x =>
    have hm := multiplicity_le_two s v.resPrime b i u
    have hn : multiplicity s v.resPrime b i u ≠ 0 := by rw [Ne,multiplicity_zero_iff,ha]; simp
    have hlevel : level j (Row.ratio y j) v x ((v.resPrime.val:ℝ)^i*u)
        (multiplicity s v.resPrime b i u) (multiplicity s v.resPrime b i u) =
          readAt s v.resPrime b i u (reading j (Row.ratio y j) v).one
            (reading j (Row.ratio y j) v).two := by
      rcases show multiplicity s v.resPrime b i u = 1 ∨ multiplicity s v.resPrime b i u = 2
          by omega with he|he
      · rw [readAt_one _ _ ha he,he]
        simp [level]
      rw [readAt_two _ _ he,he]
      simp [level]
    rw [r.request_at v hu ha,hlevel,commonAt,ha]
    simp only [Option.elim_some]
    field_simp

theorem rawSum_eq (s : Size) (hu : 1 ≤ u) :
    r.rawSum v s u = log v.resPrime.val * readSum s j (Row.ratio y j) v u -
      commonSum s v (pole (Row.ratio y j) v) u := by
  let f := fun k n => Relative.discount k (r.requestCost v s u k n)
  have h := packet_sum s (r.branch (extend v.embedding)) hu f
    (by intro k; simp [f,r.request_zero,Relative.discount])
  refine h.trans ?_
  rw [sum_comm]
  unfold readSum commonSum
  simp only [mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro b _
  have he := r.request_terminal v s hu i b
  unfold f Relative.discount
  dsimp only at he
  rw [indexAt] at he
  rw [he,sub_div,mul_div_assoc]

#print axioms rawSum_eq
end ErdosWoods.Comparison.Orders.Radicals
