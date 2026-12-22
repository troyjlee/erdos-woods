import OrdersPrefixRoom

/-! # Numerical room for all nominal and extended prefix choices -/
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


include P
theorem log_gt : (G:ℝ)^6 < log (P.V.clock.site none).resPrime.val := by
  have hx := P.pos
  have hp : 0 < (G:ℝ)^6 := by positivity
  exact lt_of_lt_of_le (by unfold depth; linarith : (G:ℝ)^6 < 2*depth G) P.tile.low

theorem res_gt : G < (P.V.clock.site none).resPrime.val := by
  have h := P.log_gt
  have hp : (0:ℝ) < (P.V.clock.site none).resPrime.val :=
    by exact_mod_cast (P.V.clock.site none).resPrime.property.pos
  exact_mod_cast lt_of_le_of_lt
    (by simpa using power_le P.one (by decide : 1 ≤ 6) : (G:ℝ) ≤ G^6)
    (h.trans_le (Real.log_le_self hp.le))

theorem floor_le (h : S.PrefixRoom G) : P.floor ≤ G^95 := by
  have hi : (24:ℝ) ≤ G^2 := by nlinarith only [P.strong]
  have ht : (Fintype.card s.Leaf:ℝ)*log (P.V.clock.site none).resPrime.val ≤
      (G:ℝ)^10 := by
    have hu : log (P.V.clock.site none).resPrime.val ≤ 24*finrank ℚ K*(G:ℝ)^6 :=
      P.tile.high
    refine le_trans (mul_le_mul_of_nonneg_left hu (by positivity)) ?_

    calc
      _ ≤ (G:ℝ) * (G^2*G*G^6) := by
        gcongr
        · exact_mod_cast h.range.2
        · exact_mod_cast P.ranks
      _ = _ := by ring
  unfold floor
  linarith only [ht,h.extra,power_le P.one (by decide : 6 ≤ 10),
    power_le P.one (by decide : 1 ≤ 10),absorb P.one (by decide : 10 + 1 ≤ 95) P.strong,
    show (0:ℝ) ≤ G^10 by positivity]

theorem prefix_size (h : S.PrefixRoom G) {i : ℕ} (hi : i < G^40+G^8) :
    0 < modulus D i ∧ modulus D i ∣ D^(G^98) ∧ log (modulus D i) ≤ G^45 := by
  have hd : 0 < D := zero_lt_one.trans S.low.gt
  have hu : i+1 ≤ G^41 := by
    have he := Nat.pow_le_pow_right P.pos (by decide : 8 ≤ 40)
    rw [show (41:ℕ) = 40 + 1 from rfl,pow_succ']
    exact le_trans (by omega : i+1 ≤ 2*G^40) (Nat.mul_le_mul_right _ P.two)
  refine ⟨pow_pos hd _,pow_dvd_pow D (hu.trans (Nat.pow_le_pow_right P.pos (by decide))),?_⟩
  rw [modulus,Nat.cast_pow,Real.log_pow,mul_comm]
  have hlo : log (D:ℝ) ≤ G := (log_le_self (by positivity)).trans (by exact_mod_cast h.large)
  have hnn := log_nonneg (show (1:ℝ) ≤ D by exact_mod_cast S.low.gt.le)
  exact (mul_le_mul_of_nonneg_left (show ((i+1:ℕ):ℝ) ≤ (G:ℝ)^41 by exact_mod_cast hu) hnn).trans
    (absorb P.one (by decide) hlo)

#print axioms prefix_size
#print axioms floor_le
end Program
end ErdosWoods.Comparison.Orders.Tree.Tuning
