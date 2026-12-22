import SelectedNullPairing

/-!
# Exact finite partition of the two projected correlations
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Null
open Filter Finset
open scoped Classical Topology
open Trace


open Haar Discount Radicals OAI.NumberTheory.Beal Real
open ErdosWoods.Comparison.Four.Spectral (Size)
variable {s : Size} {F : Layout s} {D H N : ℕ}
  {Y : Type} [Fintype Y] {B : Book Y}

namespace Paired
variable {w : Bool → F.Piece → ℕ} {f : Mode → ℕ → ℝ} (h : Paired F w D H N f) (k : Mode)
include h

theorem pair_total {q : ℕ} {b : ℝ} (hq : 0 < q)
    (hb : (q:ℝ) < b) (hM : F.domain.hi ≤ b) :
    Total q b (fun z => F.step (stripe F w k) z * F.step (stripe F w k) (z/q)) (D * Null.pair (D*H*N) (f k) (f k) q) := by
  simp_rw [h.hits]
  apply grid_pair_total h.outer.resolution hq hb _ (h.low k)
  rw [h.outer.finish] at hM
  have h₁ := mul_le_mul_of_nonneg_left hM (Nat.cast_nonneg (α:=ℝ) D)
  refine le_trans ?_ h₁
  exact_mod_cast (show D*H*N+1 ≤ D*(H*N+1) by
    rw [mul_add,mul_one,← mul_assoc]
    exact Nat.add_le_add_left h.outer.resolution _)

theorem correlation_total (p : Nat.Primes) (e : ℕ) :
    Total 1 p.val (reading F w k p e) (D * Null.pair (D*H*N) (f k) (f k) (p.val^e)) := by
  have hp : 1 < (p.val:ℝ) := by exact_mod_cast p.prop.one_lt
  have hb : (p.val:ℝ)^e < (p.val:ℝ)^(F.last+e) :=
    pow_lt_pow_right₀ hp (Nat.lt_add_of_pos_left F.last_pos)
  have hM := (F.last_le p).trans (pow_le_pow_right₀ hp.le (Nat.le_add_right F.last e))
  have Hf := h.pair_total k (pow_pos p.prop.pos e) (by rw [Nat.cast_pow];exact hb) hM
  rw [Nat.cast_pow] at Hf
  apply (Total.fold hp.le e F.last Hf).replace
  intro u
  refine sum_congr rfl fun i _ => ?_
  have hu : ((p.val:ℝ)^(i+e)*u)/(p.val:ℝ)^e = (p.val:ℝ)^i*u := by
    rw [pow_add,mul_right_comm,mul_div_cancel_right₀ _ (pow_pos (zero_lt_one.trans hp) e).ne']
  rw [hu]
  rfl

theorem correlation_estimate (p : Nat.Primes) (e : ℕ)
    {C : Finset ℝ} (Y : Division (base p) C) (sub : F.panelCuts p ⊆ C) :
    Y.estimate (reading F w k p e) = D * Null.pair (D*H*N) (f k) (f k) (p.val^e) := by
  refine Y.estimate_exact (h.correlation_total k p e) ?_
  intro B hB x hx y hy
  have eq := F.step_const (Y.clean B hB) sub hx hy (Y.under _ hB hx).1 (Y.under _ hB hy).1 (stripe F w k)
  simp only [reading,readingPair,link,eq]

end Paired
#print axioms Paired.correlation_estimate
end ErdosWoods.Comparison.Orders.Null
