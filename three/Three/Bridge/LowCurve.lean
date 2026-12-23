import Three.Bridge.ClearCurve

/-!
# Interpolation in a reciprocal coordinate

The long Witt coordinates stay fixed. The first coordinates of the other
variables have the form A/x + B + C x. Each positive order θ at a nonzero
sample gives an ordinary zero of multiplicity at least ⌊θ⌋ + 1.
-/

set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace ErdosWoods.Three.Bridge.Curve
open Finset Polynomial Ambient Threshold ErdosWoods.Three.Witt
open WittVector (truncate coeff_truncate)

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

def mask (j : Index) : ℕ := if depth j.val.1 = 1 then 1 else 0

private theorem index_zero (j : Index) (hj : depth j.val.1 = 1) : j.val.2 = 0 := by
  have h := j.2
  change j.val.2 < depth j.val.1 at h
  omega

private theorem shift_bound (j : Index) :
    p * mask j ≤ standard p j ∧ standard p j ≤ p := by
  have hp := (Fact.out : p.Prime).pos
  unfold mask standard
  split_ifs <;> simp <;> omega

private theorem low_bound {f : RingAt K} {t : ℝ}
    (h : Below (cost K (standard p)) (t*p) f) :
    ∀ d ∈ f.support, Finsupp.weight mask d ≤ ⌊t⌋₊ := by
  obtain ⟨n,hn,lt⟩ := h
  intro d hd
  have u : p * Finsupp.weight mask d ≤ Finsupp.weight (standard p) d := by
    rw [Finsupp.weight_apply,Finsupp.weight_apply,Finsupp.sum,Finsupp.sum,mul_sum]
    exact sum_le_sum fun i _ => by
      rw [smul_eq_mul,smul_eq_mul,mul_left_comm]
      exact Nat.mul_le_mul_left _ (shift_bound (p:=p) i).1
  refine Nat.le_floor ?_
  apply le_of_lt
  have hp : 0 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  apply (mul_lt_mul_iff_right₀ hp).mp
  rw [mul_comm (p:ℝ) t,← Nat.cast_mul]
  exact lt_of_le_of_lt (Nat.cast_le.mpr (u.trans (hn d hd))) lt

private theorem high_bound {f : RingAt K} {t : ℝ} (ht : 0 ≤ t) {b : Point p K}
    (h : Above (translated univ b) (t*p) f) :
    ∀ d ∈ (translate b f).support, ⌊t⌋₊ + 1 ≤ ∑ i ∈ d.support, d i := by
  obtain ⟨n,hn,lt⟩ := h
  intro d hd
  have u : Finsupp.weight (onSet p univ) d ≤ p * (∑ i ∈ d.support, d i) := by
    rw [Finsupp.weight_apply,Finsupp.sum,mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [smul_eq_mul,mul_comm p,onSet,ite_eq_left (mem_univ _)]
    exact Nat.mul_le_mul_left _ (shift_bound (p:=p) i).2
  have hp : 0 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have l : t < ((∑ i ∈ d.support, d i : ℕ) : ℝ) := by
    apply (mul_lt_mul_iff_left₀ hp).mp
    rw [← Nat.cast_mul]
    exact lt_of_lt_of_le lt (by rw [mul_comm]; exact Nat.cast_le.mpr ((hn d hd).trans u))
  exact Nat.succ_le_of_lt ((Nat.floor_lt ht).mpr l)

def numerator (a : Point p K) (R : Axis → K[X]) (i : Index) : K[X] :=
  if depth i.val.1 = 1 then R i.val.1 else C (value a i)

def action (R : Axis → K[X]) (u : K) : Point p K :=
  fun i => if depth i = 1 then WittVector.mk p (fun _ => (R i).eval u / u) else 0

def shifted (b : Point p K) (R : Axis → K[X]) (i : Axis) :=
  R i - X * C (lo (b i))

omit [Fact p.Prime] in
private theorem weighted_degree {a : Point p K} {R : Axis → K[X]}
    (h : ∀ i, depth i = 1 → (R i).natDegree ≤ 2) :
    ∀ i, (numerator a R i).natDegree ≤ 2*mask i := by
  intro i
  by_cases hi : depth i.val.1 = 1
  · simpa only [numerator,mask,hi,ite_true,mul_one] using h _ hi
  simp [numerator,mask,hi]

private theorem along (a : Point p K) (R : Axis → K[X]) {u : K} (hu : u ≠ 0)
    (b : Point p K) (h : ∀ i, depth i ≠ 1 → truncate (depth i) (a i) = truncate (depth i) (b i)) :
    ∀ i, (numerator a R i).eval u =
      u ^ mask i * value (b + action (shifted b R) u) i := by
  intro i
  by_cases hi : depth i.val.1 = 1
  · simp only [numerator,mask,hi,ite_true,pow_one,value,index_zero i hi,
      Pi.add_apply,←lo_eq,map_add,action]
    rw [lo_eq (WittVector.mk _ _),WittVector.coeff_mk,shifted,eval_sub,eval_mul,eval_X,eval_C]
    field_simp
    ring
  simp only [numerator,mask,hi,ite_false,pow_zero,one_mul,eval_C,value,
    Pi.add_apply,action,add_zero]
  rw [← coeff_truncate _ (⟨_,i.property⟩ : Fin (depth i.val.1)), h _ hi,coeff_truncate]

private theorem on_action (R : Axis → K[X]) (u : K) (hu : u ≠ 0) :
    ∀ i, (numerator (0 : Point p K) R i).eval u =
      u ^ mask i * value (action R u : Point p K) i := by
  intro i
  by_cases hi : depth i.val.1 = 1
  · simp only [numerator,mask,hi,ite_true,pow_one,value,index_zero i hi,action,
      WittVector.coeff_mk,mul_div_cancel₀ _ hu]
  simp [numerator,mask,hi,value,action]


theorem interpolate [Infinite K] {f : RingAt K} (a : Point p K) (R : Axis → K[X])
    {M : ℕ} {L θ : ℝ} (hl : 0 < L) (ht : 0 < θ) (room : 2*L ≤ M*θ)
    (deg : Below (cost K (standard p)) (L*p) f)
    (hr : ∀ i, depth i = 1 → (R i).natDegree ≤ 2)
    (x : Fin (M+1) → K) (hx : ∀ j, x j ≠ 0) (inj : Function.Injective x)
    (b : Fin (M+1) → Point p K)
    (hh : ∀ j i, depth i ≠ 1 → truncate (depth i) (a i) = truncate (depth i) (b j i))
    (hb : ∀ j i, depth i = 1 → (R i).eval (x j) = x j * lo (b j i))
    (ord : ∀ j, Above (translated univ (b j)) (θ*p) f)
    {z : K} (hz : z ≠ 0) (ha : ∀ i, depth i = 1 → (R i).eval z = z * lo (a i)) :
    atPoint a f = 0 := by
  let n := ⌊L⌋₊
  have hf : ∀ d ∈ f.support, Finsupp.weight mask d ≤ n :=
    low_bound deg
  let P := clear mask n (numerator a R) f
  have small : P.natDegree < (M+1)*(⌊θ⌋₊+1) := by
    have u := bound mask n (numerator a R) f hf (weighted_degree hr)
    refine lt_of_le_of_lt u ?_
    apply (Nat.cast_lt (α:=ℝ)).mp
    have s := Nat.cast_nonneg (α:=ℝ) ⌊θ⌋₊
    have r := Nat.lt_floor_add_one θ
    have sl := Nat.floor_le hl.le
    have m : (0:ℝ) < M := pos_of_mul_pos_left ((by positivity : 0 < 2*L).trans_le room) ht.le
    have w := mul_lt_mul_of_pos_left r m
    unfold n
    push_cast
    linarith
  have hp : P = 0 := by
    refine count x inj P small ?_
    intro j
    let Q := shifted (b j) R
    refine transport mask n (numerator 0 Q) (translate (b j) f)
      P (fun u => value (action Q u : Point p K))
      (on_action Q) ?_ (x j) (hx j) _ ?_ (high_bound ht.le (ord j))
    · intro u hu
      change P.eval u = u^n * atPoint (action Q u) (translate (b j) f)
      rw [translated_at]
      exact eval_clear mask n _ f hf _ _ (along a R hu (b j) (hh j))
    intro i
    by_cases hi : depth i.val.1 = 1
    · simp [numerator,hi,Q,shifted,hb j _ hi]
      ring
    simp [numerator,hi,value,WittVector.zero_coeff]
  have h : P.eval z = z^n * atPoint a f := by
    refine eval_clear mask n _ f hf z (value a) ?_
    intro i
    by_cases hi : depth i.val.1 = 1
    · simp [numerator,mask,hi,ha _ hi,value,index_zero i hi,lo_eq]
    simp [numerator,mask,hi]
  rw [hp,eval_zero] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ hz)

#print axioms interpolate

end ErdosWoods.Three.Bridge.Curve
