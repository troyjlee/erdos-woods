import SpectralTaps

/-!
# Lower bound for the actual charge in a sampled band

Choose the Teichmüller displacement independently of the offset
profile. Each sampled history gives the primary term with its
different correction, the common contact, the determinant cost of
the integral representatives, and a linear shift in the mean order.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Radicals
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Jets hiding Slot
open OAI.NumberTheory.Transcendence.Arith
open ErdosWoods.Comparison.Four.Spectral
open ErdosWoods.Comparison.Orders.Symmetric (Pairing Rows rho rho_map)
open Selected Relative Descent Discount
open scoped Classical
variable {y : ℕ} {j : Row} {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
  (r : Radicals (Row.ratio y j).value E) (v : FinPlace E) {s : Size} (A : Layout s)
  (D : DualPair v.resPrime r.coeff.val.toRingHom)
  (t : A.Piece → ℕ) (n : ℕ) {C : Finset ℝ} (Y : Haar.Division (Haar.base v.resPrime) C)
  {u : ℝ} {i : ℕ} (g : Gal(E/ℚ))


open ErdosWoods.Comparison.Orders.Symmetric (J History depthShift interaction)
open Haar (sample sampleShift)

def basic (u : ℝ) :=
  r.packetFloor v D s u - Haar.fee D.Q (r.requests v s u)

def residue (u : ℝ) := Haar.different D.Q (r.requests v s u) / 4

def determinant (u : ℝ) :=
  ((traces v A t u).map (depthShift D.Q (r.plainAt v D s u))).sum

def traceValue (u : ℝ) :=
  interaction D.Q (traces v A t u) + r.determinant v A D t u +
    (traces v A t u).length * (u * flagRate (Row.ratio y j) v.resPrime.val / 2)

def panelValue (u : ℝ) :=
  J n * (r.basic v D (s:=s) u + r.residue v D (s:=s) u) +
    Symmetric.rank n * (n:ℝ)^2 * r.traceValue v A D t u

theorem depth_total (T : ShiftAt (Row.ratio y j) v.resPrime u)
    (L : List (Jets.Slot v.resPrime E)) :
    (L.map (depthShift D.Q (r.tappedAt v D T s))).sum =
      (L.map (depthShift D.Q (r.plainAt v D s u))).sum +
        L.length * (u * flagRate (Row.ratio y j) v.resPrime.val / 2) := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,List.length_cons,
      r.tapped_depth v D,ih,Nat.cast_succ]
    ring

theorem panel_le (h : A.Enough t) (hn : Even n) (hu : 1 ≤ u)
    (T : ShiftAt (Row.ratio y j) v.resPrime u) {x : ℝ} (hx : r.packetFloor v D s u ≤ x) :
    r.panelValue v A D t n u ≤ Jet.expense D.Q (r.tappedAt v D T s) (r.requests v s u)
      (enumerate v A (r.offsets A t n) u) x n := by
  rw [r.expense v A t n h hn hu, r.depth_total v D]
  unfold panelValue basic residue Haar.fee traceValue determinant
  have hp : 0 ≤ J n := by unfold J; positivity
  linarith only [mul_le_mul_of_nonneg_left hx hp]

def actualCharge (x : Band → ℝ) (B : Band) :=
  Jet.expense D.Q (r.tappedAt v D (sampleShift (Row.ratio y j) v.resPrime B) s)
    (r.requests v s (sample B)) (enumerate v A (r.offsets A t n) (sample B)) (x B) n

theorem histories (hy : Row.Ready y s.cut) (h : A.Enough t) (hn : Even n) :
    ∃ x : Band → ℝ, ∀ B ∈ Y.parts,
      (∃ M g, History D.Q (r.tappedAt v D (sampleShift (Row.ratio y j) v.resPrime B) s)
        (r.requests v s (sample B)) M (x B) g) ∧
      r.panelValue v A D t n (sample B) ≤ r.actualCharge v A D t n x B := by
  have H (B : Band) : ∃ x : ℝ, B ∈ Y.parts →
      (∃ M g, History D.Q (r.tappedAt v D (sampleShift (Row.ratio y j) v.resPrime B) s)
        (r.requests v s (sample B)) M x g) ∧ r.packetFloor v D s (sample B) ≤ x := by
    by_cases hB : B ∈ Y.parts
    · obtain ⟨M,x,g,hg,hx⟩ := r.absolute_exists v D (sampleShift (Row.ratio y j) v.resPrime B)
        hy (Y.under B hB (Haar.sample_mem B))
      exact ⟨x,fun _ => ⟨⟨M,g,hg⟩,hx⟩⟩
    exact ⟨0,fun he => (hB he).elim⟩
  choose x hx using H
  exact ⟨x,fun B hB => ⟨(hx B hB).1,r.panel_le v A D t n h hn (one_sample v Y hB)
    (sampleShift _ _ B) (hx B hB).2⟩⟩

#print axioms histories
end ErdosWoods.Comparison.Orders.Radicals
