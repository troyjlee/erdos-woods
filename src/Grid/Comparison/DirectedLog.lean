module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Directed logarithm estimates using natural numbers

Scale by 10^26 and sum the first 32 odd powers of (x-1)/(x+1).
On the unit interval 1 ≤ x ≤ 2, flooring each summand loses at most
32 units and the remaining tail loses at most one more.
-/

@[expose] public section
namespace ErdosWoods.Comparison.Four.Directed
open Finset Real

def scale : ℕ := 10^26

def oddTerm (a b i : ℕ) : ℕ :=
  let k := 2*i+1
  (2*scale*a^k) / (k*b^k)

def oddSum (a b : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => oddSum a b i + oddTerm a b i

def unit (a b : ℕ) : ℕ := oddSum (a-b) (a+b) 32

theorem scale_pos : 0 < (scale:ℝ) := by unfold scale; positivity

theorem floor_bounds (a b : ℕ) (hb : 0 < b) :
    ((a/b : ℕ) : ℝ) ≤ a/(b:ℝ) ∧ a/(b:ℝ) ≤ ((a/b : ℕ) : ℝ)+1 := by
  have pos : 0 < (b:ℝ) := by positivity
  constructor
  · apply (le_div_iff₀ pos).mpr
    exact_mod_cast Nat.div_mul_le_self a b
  apply (div_le_iff₀ pos).mpr
  have up : a < (a/b + 1) * b := by
    rw [Nat.add_mul, Nat.one_mul,Nat.mul_comm (a/b)]
    exact Nat.lt_mul_div_succ a hb
  exact_mod_cast up.le

private theorem oddTerm_bounds (a b i : ℕ) (hb : 0 < b) :
    (oddTerm a b i : ℝ) ≤ 2*scale*((a/(b:ℝ))^(2*i+1) / (2*i+1)) ∧
    2*scale*((a/(b:ℝ))^(2*i+1) / (2*i+1)) ≤ (oddTerm a b i : ℝ) + 1 := by
  have h := floor_bounds (2*scale*a^(2*i+1)) ((2*i+1)*b^(2*i+1)) (by positivity)
  change ((oddTerm a b i : ℝ) ≤ _) ∧ _ ≤ (oddTerm a b i : ℝ)+1 at h
  push_cast at h
  rw [show (2:ℝ)*scale*((a/(b:ℝ))^(2*i+1) / (2*i+1)) =
    2*scale*(a:ℝ)^(2*i+1) / ((2*i+1)*(b:ℝ)^(2*i+1)) by
    simp only [div_eq_mul_inv, mul_inv_rev]; ring]
  exact h

private theorem oddSum_bounds (a b n : ℕ) (hb : 0 < b) :
    let x : ℝ := a/(b:ℝ)
    let approx := 2*scale*∑ i ∈ range n, x^(2*i+1) / (2*i+1)
    (oddSum a b n : ℝ) ≤ approx ∧ approx ≤ (oddSum a b n : ℝ)+n := by
  dsimp only
  induction n with
  | zero => simp [oddSum]
  | succ i ih =>
    rw [oddSum, Nat.cast_add, sum_range_succ, mul_add, Nat.cast_succ]
    obtain ⟨l,u⟩ := oddTerm_bounds a b i hb
    exact ⟨add_le_add ih.1 l, by linarith only [u,ih.2]⟩

private theorem tail {x : ℝ} (hx : 0 ≤ x) (small : x ≤ 1/3) :
    2*scale*(x^(2*32+1) / (1-x^2)) ≤ (1:ℝ) := by
  have a := pow_le_pow_left₀ hx small 65
  have b := pow_le_pow_left₀ hx small 2
  rw [← mul_div_assoc,div_le_iff₀ (by linarith only [b] : (0:ℝ) < 1-x^2)]
  unfold scale
  push_cast
  linarith only [a,b]

theorem unit_bounds {a b : ℕ} (hb : 0 < b) (ha : b ≤ a) (hi : a ≤ 2*b) :
    (unit a b : ℝ) ≤ scale * log (a/(b:ℝ)) ∧
      scale * log (a/(b:ℝ)) ≤ (unit a b : ℝ)+33 := by
  have pp : 0 < (a:ℝ) := by exact_mod_cast hb.trans_le ha
  have pb : 0 < (b:ℝ) := by positivity
  let x : ℝ := ((a-b:ℕ):ℝ) / (a+b:ℕ)
  have nn : 0 ≤ x := by unfold x; positivity
  have sm : x ≤ 1/3 := by
    unfold x
    rw [div_le_iff₀ (by positivity),Nat.cast_sub ha,Nat.cast_add]
    have : (a:ℝ) ≤ 2*b := by exact_mod_cast hi
    linarith
  have low : x < 1 := by linarith
  have id : (1+x)/(1-x) = a/(b:ℝ) := by
    rw [div_eq_div_iff (by linarith : 1-x ≠ 0) pb.ne']
    unfold x
    rw [Nat.cast_sub ha,Nat.cast_add]
    field_simp
    ring
  have l := Real.sum_range_le_log_div nn low 32
  have u := Real.log_div_le_sum_range_add nn low 32
  rw [id] at l u
  have l' := mul_le_mul_of_nonneg_left l (by have := scale_pos; positivity : (0:ℝ) ≤ 2*scale)
  have u' := mul_le_mul_of_nonneg_left u (by have := scale_pos; positivity : (0:ℝ) ≤ 2*scale)
  have h := oddSum_bounds (a-b) (a+b) 32 (by omega)
  dsimp only at h
  norm_num only [Nat.cast_ofNat] at h
  unfold x at l' u'
  unfold unit
  constructor
  · linarith only [h.1,l']
  have last := tail nn sm
  unfold x at last
  linarith only [h.2,u',last]

def natLo (n : ℕ) : ℕ := unit n (2^n.log2) + n.log2 * unit 2 1

def natHi (n : ℕ) : ℕ := natLo n + 33*(n.log2+1)

theorem nat_bounds {n : ℕ} (hn : 0 < n) :
    (natLo n : ℝ) ≤ scale * log n ∧ scale * log n ≤ (natHi n : ℝ) := by
  have low := Nat.log2_self_le hn.ne'
  have up : n ≤ 2 * 2^n.log2 := by
    rw [Nat.mul_comm, ← pow_succ]
    exact Nat.lt_log2_self.le
  have hh := unit_bounds (by positivity) low up
  rw [log_div (by positivity) (by positivity), Nat.cast_pow, Nat.cast_ofNat, log_pow] at hh
  have two := unit_bounds (by decide : 0 < 1) (by decide : 1 ≤ 2) (by decide)
  rw [Nat.cast_one,div_one,Nat.cast_ofNat] at two
  have l := mul_le_mul_of_nonneg_left two.1 (Nat.cast_nonneg (α:=ℝ) n.log2)
  have h := mul_le_mul_of_nonneg_left two.2 (Nat.cast_nonneg (α:=ℝ) n.log2)
  unfold natHi natLo
  push_cast
  constructor
  · linarith only [l,hh.1]
  linarith only [h,hh.2]

def lo (x : ℚ) : ℚ :=
  if x = 0 then 0 else ((natLo x.num.natAbs:ℚ) - natHi x.den)/scale

def hi (x : ℚ) : ℚ :=
  if x = 0 then 0 else ((natHi x.num.natAbs:ℚ) - natLo x.den)/scale

theorem bounds (x : ℚ) : (lo x:ℝ) ≤ log x ∧ log x ≤ (hi x:ℝ) := by
  by_cases h : x = 0
  · simp [h,lo,hi]
  have hn : 0 < x.num.natAbs := Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr h)
  have dn := x.den_pos
  have a := nat_bounds hn
  have b := nat_bounds dn
  have eq : |(x:ℝ)| = ((x.num.natAbs : ℕ):ℝ) / x.den := by
    rw [Rat.cast_def,abs_div,abs_of_nonneg (by positivity : (0:ℝ) ≤ x.den),
      Nat.cast_natAbs, Int.cast_abs]
  have ln : log (x:ℝ) = log (x.num.natAbs:ℝ) - log x.den := by
    rw [← log_abs,eq,log_div (by positivity) (by positivity)]
  simp only [lo,hi,ite_eq_right h, Rat.cast_div, Rat.cast_sub, Rat.cast_natCast, ln]
  rw [div_le_iff₀ scale_pos,le_div_iff₀ scale_pos]
  constructor
  · linarith only [a.1,b.2]
  linarith only [a.2,b.1]

#print axioms bounds
end ErdosWoods.Comparison.Four.Directed
