import Three.Simultaneous.Common
import Three.Simultaneous.Clear

/-!
# Simultaneous order after extraction of the repeated factor

The 1000000 choices of Witt coordinate are all multiplied before any
unpaid residue of the common factor is discarded.
-/

set_option autoImplicit false
set_option exponentiation.threshold 6000
set_option maxHeartbeats 800000
noncomputable section
namespace ErdosWoods.Three.Simultaneous
open Finset

variable {R : Type*} [CommRing R] {a b c d i j n k p : ℕ} {x y : R}

open Polynomial Orders ErdosWoods.Three.Witt
open scoped Polynomial.Bivariate
variable {K : Type*} [Field K] {P : K[X][Y]} {f : K →+* R}
variable [Fact p.Prime] {s y₀ : WittVector p R}

variable {E : Tests R} {D : R} {m : ℕ}

omit [Fact p.Prime] in
theorem high_product {A B Z : R} (ha : Reserve E D m (166*p) p A)
    (hb : Reserve E D m (166*p) p B) (hz : E.deg.le (95604152*p) Z)
    (le : i ≤ 1000000) : Reserve E D m (261604152*p) (1000000*p) (Z * A^(1000000-i) * B^i) := by
  have h := ((Reserve.small (E:=E) (D:=D) (m:=m) hz).mul (ha.pow (1000000-i))).mul (hb.pow i)
  rw [Nat.zero_add,← Nat.add_mul,Nat.sub_add_cancel le,Nat.add_assoc,← Nat.add_mul,
    Nat.sub_add_cancel le,← Nat.mul_assoc,← Nat.add_mul] at h
  exact h

theorem simultaneous [IsDomain R] [CharP R p] (nz : lo s ≠ 0)
    (base : ∀ z, E.deg.le 0 (f z))
    (hs : E.deg.le 1 (lo s)) (hs' : E.deg.le p (hi s))
    (hy : E.deg.le 1 (lo y₀)) (hy' : E.deg.le p (hi y₀))
    (ok : CanClear p (96126358*p) P)
    (rep : Expansion p (1707217*p) 1000000 (Cubic.first K p) (Cubic.second K p) P)
    (ha : Reserve E D m (166*p) p (top₀ s y₀))
    (hb : Reserve E D m (166*p) p (top₁ s y₀))
    (size : E.deg.le m D) (extract : Pieces E (p*m) p (D^p)) :
    Pieces E (261604152*p) (999999*p) (lo s^(165477794*p) * body (96126358*p) f s y₀ P) := by
  obtain ⟨T,t,u⟩ := common f nz y₀ ok rep
  rw [u]
  apply Pieces.sum
  intro i le
  have b := body_plain (rest_bill (t i)) E.deg base hs hs' hy hy'
  exact (high_product ha hb b (Nat.le_of_lt_succ (mem_range.mp le))).collect
    (Fact.out : p.Prime).pos size extract (by omega)

omit [Fact p.Prime] in
/-- The slack variables turn an expansion after multiplication by S
into an expansion of the original polynomial. -/
theorem inverse_step {S T V w v : R} (hs : E.deg.le 10 S) (ht : E.deg.le p T)
    (hv : E.deg.le p V) (hw : E.deg.le p w) (flag : E.flag.ge p w)
    (low : E.deg.le p v) (orig : E.origin.ge p v)
    (eq : E.grid.ge p (S^p*T+w*V-1-v)) :
    Pieces E (11*p) p (1 - S^p*T) := by
  have a := (Pieces.flag (E:=E) hw flag).mul (Pieces.small hv)
  have b : E.deg.le (11*p) (S^p*T+w*V-1-v) := by
    have t := E.deg.mul (E.deg.pow hs p) ht
    exact E.deg.sub (E.deg.sub
      (E.deg.add (E.deg.mono t (by omega)) (E.deg.mono (E.deg.mul hw hv) (by omega)))
      (E.deg.mono E.deg.one (by omega))) (E.deg.mono low (by omega))
  rw [show 1 - S^p*T = w*V - (S^p*T+w*V-1-v) - v by ring]
  exact ((a.mono (by omega) le_rfl).sub (.grid b eq)).sub
    ((Pieces.origin low orig).mono (by omega) le_rfl)

#print axioms simultaneous
#print axioms inverse_step
end ErdosWoods.Three.Simultaneous
