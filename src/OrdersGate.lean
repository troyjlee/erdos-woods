import OrdersJets
import OAI.NumberTheory.Beal.JetBounds.Bridge

/-!
# Products supply the sum of the independent orders

The product argument takes place in a scaled lab. The error in the
left input is divisible by the j-th power of the parameter. The error
in the right input is divisible by its k-th power. Their product is
invisible to the jet of order j+k.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Jet
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.Beal.ProbeCalculus OAI.NumberTheory.Beal.ProbeCalculus.BProbe
open NumberField

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K]
variable {b : Budget p} {P : Prism p K}
variable (T : Frame L P b) (I : Sector)
variable {j : ℕ} {s : Jets.Slot p K} {g : Strip b}

variable {W : World L} {x y : W.Val T.X} {f h : Strip b} {a : Angle} {k : ℕ}

def coeff (W : World L) (z : P.R) : W.Val T.X := fun i _ => T.C.rep z i

theorem correct (hs : s.1 ≤ b.shifts) (hj : 2*j ≤ b.n)
    (hx : W.Has (T.jet I s j f).raw x) :
    ∃ x' e, W.Has (T.F I f).raw x' ∧ W.Has (Probe.tap 0 : Probe L I _) e ∧
      x = x' + coeff T W (P.eta s ^ j) * e := by
  rw [kernel T I hs hj, Coeff.has_ker] at hx
  obtain ⟨e,h₁,h₂⟩ := hx
  exact ⟨x - coeff T W (P.eta s ^ j) * e, e, h₂, h₁, (sub_add_cancel ..).symm⟩

theorem image {c : Cut} {A : BProbe L c.J T.X} (z : P.R)
    (h : W.Supplies c (T.C.star z A) x) :
    W.Supplies c A (coeff T W z * x) :=
  World.Supplies.image h

theorem gate (hs : s.1 ≤ b.shifts) (sum : 2*(j+k) ≤ b.n)
    (hf : Strip.Gate a f ⊥ h) (hg : Strip.Gate a ⊥ g h)
    (hx : W.Has (T.jet a.left s j f).raw x)
    (hy : W.Has (T.jet a.right s k g).raw y) :
    W.Supplies (output a) (T.jet a.mid s (j+k) h) (x*y) := by
  obtain ⟨x₀,e,hx₀,he,ex⟩ := correct T _ hs (by omega : 2*j ≤ b.n) hx
  obtain ⟨y₀,d,hy₀,hd,ey⟩ := correct T _ hs (by omega : 2*k ≤ b.n) hy
  have h₁ : W.Has (T.F a.right ⊥).raw y := by
    rw [Frame.F_bot]
    exact hy.mono (floor _)
  have h₂ : W.Has (T.F a.left ⊥).raw e := by
    rw [Frame.F_bot]
    exact he
  have eprod :
      x*y = x₀*y + coeff T W (P.eta s ^ j) * (e*y₀) +
        coeff T W (P.eta s ^ k) * (coeff T W (P.eta s ^ j) * (e*d)) := by
    rw [ex,ey]
    ring
  rw [eprod]
  have le := T.jet_le a.mid s (j+k) h
  refine (((T.gate_F hf hx₀ h₁).mono le).add
    (((T.gate_F hg h₂ hy₀).mul_const (T.stable_F _ _) (T.C.rep (P.eta s ^ j))).mono le)).add ?_
  refine image T (P.eta s ^ k) (image T (P.eta s ^ j) ?_)
  rw [← Coeff.star_mul, ← pow_add, Nat.add_comm k, kill T a.mid hs sum]
  exact World.supplies_bot_mul a.left_le a.right_le he hd

#print axioms gate
end ErdosWoods.Comparison.Orders.Jet
