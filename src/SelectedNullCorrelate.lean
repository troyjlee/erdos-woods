import SelectedNullPlan
import SpectralCorrelation

/-!
# Exact integrals of the higher and lower scalar profiles

Both profiles can be signed and unrelated. The dilation q is integral,
so the lower index is the floor quotient of the higher index.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Null
open Filter Finset
open scoped Classical Topology
open Trace



open Haar OAI.NumberTheory.Beal
variable {D M q : ℕ} {b : ℝ} {f g : ℕ → ℝ}

theorem grid_pair {z : ℝ} (hD : 0 < D) (hq : 0 < q) (hz : (q:ℝ) ≤ z) :
    grid D M f z * grid D M g (z/q) =
      if ⌊(D:ℝ)*z⌋₊ ≤ M then f ⌊D*z⌋₊ * g (⌊D*z⌋₊/q) else 0 := by
  have hq' : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hd' : (1:ℝ) ≤ D := by exact_mod_cast hD
  have hz' := hq'.trans hz
  have hp : 0 ≤ z := zero_le_one.trans hz'
  have hq₀ := zero_lt_one.trans_le hq'
  have hi := one_le_mul_of_one_le_of_one_le hd' hz'
  have hj := one_le_mul_of_one_le_of_one_le hd' ((one_le_div hq₀).mpr hz)
  have hl : (D:ℝ)*(z/q) ≤ D*z :=
    mul_le_mul_of_nonneg_left (div_le_self hp hq') (Nat.cast_nonneg _)
  have he : ⌊(D:ℝ)*z⌋₊ ≤ M ↔ (D:ℝ)*z < ↑(M+1:ℕ) :=
    (Nat.lt_succ_iff.symm.trans (Nat.floor_lt (by positivity)))
  simp only [grid,hi,hj,true_and,he]
  split
  · next h =>
    rw [ite_eq_left (hl.trans_lt h),← mul_div_assoc,Nat.floor_div_natCast]
  rw [zero_mul]

theorem grid_pair_total (hD : 0 < D) (hq : 0 < q) (hb : (q:ℝ) < b)
    (hM : (↑(M+1:ℕ):ℝ) ≤ D*b) (hzero : ∀ n < D, g n = 0) :
    Total q b (fun z => grid D M f z * grid D M g (z/q)) (D * pair M f g q) := by
  let v (n : ℕ) := f n * g (n/q)
  let F (x : ℝ) := if ⌊x⌋₊ ≤ M then v ⌊x⌋₊ else 0
  have hd : (0:ℝ) < D := by positivity
  have hu := unit_total (Nat.mul_pos hD hq) (b:=D*b)
    (by rw [Nat.cast_mul];exact mul_lt_mul_of_pos_left hb hd) hM v
    (fun n hn => by simp [v,hzero _ ((Nat.div_lt_iff_lt_mul hq).mpr hn)]) F
    (fun _ _ => rfl)
  rw [Nat.cast_mul] at hu
  have hw := (hu.rescale hd).scale D
  let I : Band := ⟨q,b,by positivity,hb⟩
  refine Total.onPanel (I:=I) hw fun z hz => ?_
  rw [grid_pair hD hq hz.1,mul_div_cancel₀ _ hd.ne']

end ErdosWoods.Comparison.Orders.Null
namespace ErdosWoods.Comparison.Orders.Discount.Layout

open Null Haar OAI.NumberTheory.Beal Finset
open ErdosWoods.Comparison.Four.Spectral
open scoped Classical
variable {s : Size} (A : Layout s)

structure Follows (t : A.Piece → ℕ) (D H N : ℕ) (f : ℕ → ℝ) : Prop where
  resolution : 0 < D
  endpoint : A.domain.hi = (↑(H*N+1:ℕ):ℝ)
  low : ∀ n < D, f n = 0
  hits : ∀ z : ℝ, A.amplitude t z = Null.grid D (D*H*N) f z

namespace Follows
variable {A} {t : A.Piece → ℕ} {D H N : ℕ} {f : ℕ → ℝ} (h : A.Follows t D H N f)

include h
theorem large : H*N < 2^A.last := by
  have e : A.domain.hi ≤ (2:ℝ)^A.last := A.has_bound.choose_spec
  rw [h.endpoint] at e
  exact_mod_cast e

theorem pair_total {q : ℕ} {b : ℝ} (hq : 0 < q)
    (hb : (q:ℝ) < b) (hM : A.domain.hi ≤ b) :
    Total q b (fun z => A.amplitude t z * A.amplitude t (z/q)) (D * Null.pair (D*H*N) f f q) := by
  simp_rw [h.hits]
  apply grid_pair_total h.resolution hq hb _ h.low
  rw [h.endpoint] at hM
  have h₁ := mul_le_mul_of_nonneg_left hM (Nat.cast_nonneg (α:=ℝ) D)
  refine le_trans ?_ h₁
  exact_mod_cast (show D*H*N+1 ≤ D*(H*N+1) by
    rw [mul_add,mul_one,← mul_assoc]
    exact Nat.add_le_add_left h.resolution _)

theorem correlation_total (p : Nat.Primes) (e : ℕ) :
    Total 1 p.val (A.correlation t p e) (D * Null.pair (D*H*N) f f (p.val^e)) := by
  have hp : 1 < (p.val:ℝ) := by exact_mod_cast p.prop.one_lt
  have hb : (p.val:ℝ)^e < (p.val:ℝ)^(A.last+e) :=
    pow_lt_pow_right₀ hp (Nat.lt_add_of_pos_left A.last_pos)
  have hM := (A.last_le p).trans (pow_le_pow_right₀ hp.le (Nat.le_add_right A.last e))
  have Hf := h.pair_total (pow_pos p.prop.pos e) (by rw [Nat.cast_pow];exact hb) hM
  rw [Nat.cast_pow] at Hf
  apply (Total.fold hp.le e A.last Hf).replace
  intro u
  refine sum_congr rfl fun i _ => ?_
  have hu : ((p.val:ℝ)^(i+e)*u)/(p.val:ℝ)^e = (p.val:ℝ)^i*u := by
    rw [pow_add,mul_right_comm,mul_div_cancel_right₀ _ (pow_pos (zero_lt_one.trans hp) e).ne']
  rw [hu]
  rfl

theorem correlation_estimate (p : Nat.Primes) (e : ℕ)
    {C : Finset ℝ} (Y : Division (base p) C) (sub : A.panelCuts p ⊆ C) :
    Y.estimate (A.correlation t p e) = D * Null.pair (D*H*N) f f (p.val^e) := by
  refine Y.estimate_exact (h.correlation_total p e) ?_
  intro B hB x hx y hy
  have eq := A.step_const (Y.clean B hB) sub hx hy (Y.under _ hB hx).1 (Y.under _ hB hy).1 t
  simp only [correlation,atLevel,amplitude,eq]

end Follows
end ErdosWoods.Comparison.Orders.Discount.Layout
