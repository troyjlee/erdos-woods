import OrdersPrefixLog

/-! # Supplying sections for arbitrary auxiliary pools and the full extended progression -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Tree.Tuning
open NumberField Module IsDedekindDomain OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Width
open scoped Classical BigOperators
open Real Filter Finset Circuit WindowPrice ProbeCalculus Cone Tiling
variable {G l : ℕ}

open Residue
variable {K : Type} [Field K] [NumberField K] {D m k : ℕ}
   {s : Shape} {B ε : ℝ} {ι : Type} [Fintype ι] {M : Mesh ι} {A : Pattern K s k ι}

open Sweep.Bands
variable {S : Setup K D s m B ε}
    {R : Type} [Fintype R]

namespace Program
variable (P : Program S M A G l) (Y : Auxiliary.Pool R G)


theorem modulus_ready (h : S.PrefixRoom G) (i : ℕ) :
    ReadyAt (P.V.clock.site none) (Y.reduce K) (modulus D i) (Fintype.card s.Leaf) P.floor := by
  refine Y.prepared P.pos P.log_gt (h.free _ P.res_gt)
    ((P.V.clock.safe none).pow_right (i+1)).symm ?_
  intro j h'
  have hd := (Y.Q j).property.dvd_of_dvd_pow h'
  have he : (Y.Q j).val ≤ D := Nat.le_of_dvd (zero_lt_one.trans S.low.gt) hd
  exact not_le.mpr (Y.large j) (he.trans h.large)

theorem prefix_ready (h : S.PrefixRoom G) : P.PrefixReady Y := by
  have he (i : Fin (G^40)) := P.prefix_size h (i.isLt.trans_le (Nat.le_add_right _ _))
  exact {
    hj := count_pos s
    hg := P.log_gt
    h₁ := P.floor_le h
    hℓ := fun i => (he i).1
    hp := fun i => (he i).2.2.trans (power_le P.one (by decide))
    hr := fun i => (he i).2.1
    rdy := fun i => P.modulus_ready Y h i
    small := fun i => (he i).2.2
  }

#print axioms prefix_ready
end Program
end ErdosWoods.Comparison.Orders.Tree.Tuning
