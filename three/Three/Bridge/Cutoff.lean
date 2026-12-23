import Three.Bridge.Interpolate
import Three.Bridge.Lift

/-!
# From the length comparison in §5 to the three-term cutoff

This isolates the comparison as the only remaining hypothesis.
In particular there is no additional hypothesis on interpolation,
the graph, the two Witt polynomials or the auxiliary witness.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace ErdosWoods.Three.Bridge
open MvPolynomial Simultaneous Threshold Ambient
open ErdosWoods.Three.Compact (Slot Row)

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {P : RingAt K} {L : ℝ}

open ErdosWoods.Three.Compact.Data ErdosWoods.Three.Witt
open ErdosWoods.Three.Compact (Data level weight)
variable {N q : ℕ} {t : ℤ}


def scale : ℕ := 2^345

abbrev Closed (p : ℕ) [Fact p.Prime] := AlgebraicClosure (ZMod p)

abbrev Lengths (p : ℕ) [Fact p.Prime] (L : ℝ) (a : Data N) (q : ℕ) (t : ℤ) :=
  Comparison p L (density a) (tests (nodes p (Closed p) (graph (weight a.row))))
    (cost (Closed p) (tau p)) (translated flagSet (lift p (Closed p) (special a q t)))
    (atPoint (lift p (Closed p) (special a q t)))

/-- The part of the fixed-scale length comparison needed by the construction. -/
def Fixed : Prop :=
  ∀ (N : ℕ), 2 ≤ N → cutoff ≤ Real.log N → ∀ a : Data N,
    ∃ (q p : ℕ) (_ : Fact p.Prime) (L : ℝ), 1 < q ∧ scale < p ∧ scale ≤ L ∧
      ¬p ∣ q ∧ ¬p ∣ Compact.cubic N ∧ ∀ t, Inverse q p t → Nonempty (Lengths p L a q t)

theorem grid_upper (a : Data N) (hn : 2 ≤ N) (hq : 1 < q) (hp : scale < p)
    (hl : 0 < L) (avoid : ¬p ∣ Compact.cubic N) (ht : Inverse q p t) [CharP K p] [IsAlgClosed K] :
    UpperTest p L (32*e) (tests (nodes p K (graph (weight a.row)))).deg
      (tests (nodes p K (graph (weight a.row)))).grid (atPoint (lift p K (special a q t))) := by
  obtain ⟨z,hz⟩ := exists_lift (K:=K) a hq hn avoid ht
  exact grid_test _ (graph_slices a.row)
    ((grid_small.trans_le (by decide +kernel : 2^64 ≤ scale)).trans hp) hl z hz

theorem exclude (a : Data N) (hn : 2 ≤ N) (hq : 1 < q) (hp : scale < p)
    (hl : scale ≤ L) (avoid : ¬p ∣ Compact.cubic N) (ht : Inverse q p t)
    (cmp : Lengths p L a q t) : False := by
  have big : (1099511627776:ℝ) ≤ L := by
    apply le_trans _ hl
    exact_mod_cast (show 1099511627776 ≤ scale by decide +kernel)
  have large : 32768 ≤ p := le_trans (by decide +kernel : 32768 ≤ scale) hp.le
  exact exclude_at a hn big large avoid (on_nodes _ (Compact.valid a.row).1) (low_s a ht) (ratio a q t)
    (grid_upper a hn hq hp (by linarith only [big]) avoid ht) cmp

theorem estimate (fixed : Fixed) : Estimate cutoff := by
  apply estimate_of_exclusion cutoff_large
  intro n hn high a
  obtain ⟨q,p,hp,L,hq,big,hl,cop,avoid,cmp⟩ := fixed n hn high a
  obtain ⟨t,ht⟩ := has_inverse cop
  obtain ⟨len⟩ := cmp t ht
  exact exclude a hn hq big hl avoid ht len

theorem bound (fixed : Fixed) {x y : ℕ} (lt : x < y)
    (same : ∀ i < 3, (x+i).primeFactors = (y+i).primeFactors) :
    Real.log (y+1:ℕ) < (2:ℝ)^31403743 ∧
      ((y+1:ℕ):ℝ) < Real.exp ((2:ℝ)^31403743) :=
  counterexample (estimate fixed) lt same

#print axioms grid_upper
#print axioms exclude
#print axioms estimate
#print axioms bound
end ErdosWoods.Three.Bridge
