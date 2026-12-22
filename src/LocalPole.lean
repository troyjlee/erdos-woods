import LocalMeasuredZero

/-!
# The first coefficient at unmeasured places

The square-denominator rows are positive. Even after inverting at
a pole their argument is a rational square, so the sixth power of
the integral root is rational. This is used only at 2.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Local
open OAI.NumberTheory.Beal
open ErdosWoods.Comparison.Four.Spectral
variable {p y : ℕ} [hp : Fact p.Prime] {q : Ratio} {u : PadicAlgCl p} {j : Row}

theorem square_orient (hs : j.square = true) (y p : ℕ) :
    ∃ v : ℚ, orient p (Row.ratio y j) = v^2 := by
  obtain ⟨b,ha,hb⟩ := Row.square_denominator y j hs
  have hn : (Row.ratio y j).neg = false := by cases j <;> simp_all [Row.ratio,Row.square]
  have eq : (Row.ratio y j).value = ((b:ℚ)⁻¹)^2 := by
    simp [Ratio.value,hn,ha,hb,inv_pow]
  unfold orient
  split
  · exact ⟨b,by rw [eq,← inv_pow,inv_inv]⟩
  exact ⟨(b:ℚ)⁻¹,eq⟩

theorem sixth_rational (hs : j.square = true)
    (ht : u^12 = (orient p (Row.ratio y j):PadicAlgCl p)) :
    ∃ v : ℚ, u^6 = (v:PadicAlgCl p) := by
  obtain ⟨v,hv⟩ := square_orient hs y p
  rw [hv,Rat.cast_pow,show 12=6*2 by decide,pow_mul] at ht
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp ht with h|h
  · exact ⟨v,h⟩
  exact ⟨-v,by rw [Rat.cast_neg,h]⟩

theorem two_occurs (hy : 0 < y) (j : Row) :
    0 < ((Row.ratio y j).exponents 2).1 ∨ 0 < ((Row.ratio y j).exponents 2).2 := by
  have even (i : ℕ) (h : 2 ∣ y+i) : 0 < vals y 2 i :=
    Nat.prime_two.factorization_pos_of_dvd (by omega) h
  have h : (0 < vals y 2 0 ∧ 0 < vals y 2 2) ∨
      (0 < vals y 2 1 ∧ 0 < vals y 2 3) := by
    by_cases t : 2 ∣ y
    · exact .inl ⟨even _ (by omega),even _ (by omega)⟩
    exact .inr ⟨even _ (by omega),even _ (by omega)⟩
  rw [Row.exponents hy Nat.prime_two]
  cases j <;> simp [places,removed,remaining] <;> omega

theorem base_power (h : q.Primitive) (ht : u^12 = (orient p q:PadicAlgCl p)) :
    let f := (q.a*q.b).factorization p
    JExact u ((f:ℝ)/12)
      ((f:ℝ)/12 - (if f=0 then 0 else 1) - padicValNat p 12) := by
  simpa using exact_power (by decide : 12 ≠ 0) ht (oriented h)

theorem square_power (hs : j.square = true) (hy : 0 < y)
    (ht : u^12 = (orient p (Row.ratio y j):PadicAlgCl p)) :
    let f := ((Row.ratio y j).exponents p).2
    JExact u ((f:ℝ)/12)
      ((f:ℝ)/12 - (if f=0 then 0 else 1) - padicValNat p 6) := by
  obtain ⟨v,hv⟩ := sixth_rational hs ht
  let f := ((Row.ratio y j).exponents p).2
  have h : VExact p u ((f:ℝ)/12) := oriented_root (Row.primitive hy j) ht
  have h6 := h.pow 6
  rw [hv,Nat.cast_ofNat] at h6
  have h' := exact_power (by decide : 6 ≠ 0) hv h6
  rw [Nat.cast_ofNat,show 6*((f:ℝ)/12)/6 = (f:ℝ)/12 by ring] at h'
  simpa [f] using h'

theorem unmeasured (hy : 0 < y) (he : ((Row.ratio y j).exponents p).1 = 0)
    (ht : u^12 = (orient p (Row.ratio y j):PadicAlgCl p)) :
    let f := ((Row.ratio y j).exponents p).2
    JExact u ((f:ℝ)/12) (unmeasuredFloor j p f - delta p) := by
  let f := ((Row.ratio y j).exponents p).2
  have h : JExact u ((f:ℝ)/12) ((f:ℝ)/12 - (if f=0 then 0 else 1) - padicValNat p 12) :=
    base_power (Row.primitive hy j) ht
  change JExact u ((f:ℝ)/12) (unmeasuredFloor j p f - delta p)
  by_cases hf : f = 0
  · refine h.mono ?_
    have hn : p ≠ 2 := by
      intro hp2
      have t := two_occurs hy j
      unfold f at hf
      rw [hp2] at he hf
      omega
    rcases small_or_large hp.out with l|l|l
    · exact absurd l hn
    · norm_num [unmeasuredFloor,delta,l,hf,twelve]
    norm_num [unmeasuredFloor,delta,hf,twelve,l,hn,show p ≠ 3 by omega]
  rcases small_or_large hp.out with h2|h3|hl
  · by_cases hs : j.square = true
    · apply (square_power hs hy ht).mono
      change unmeasuredFloor j p f - delta p ≤
        (f:ℝ)/12 - (if f=0 then 0 else 1) - padicValNat p 6
      norm_num [unmeasuredFloor,delta,cap,hf,hs,six,h2]
      linarith
    apply h.mono
    norm_num [unmeasuredFloor,delta,cap,hf,hs,twelve,h2]
    linarith
  · apply h.mono
    norm_num [unmeasuredFloor,delta,cap,hf,twelve,h3]
    linarith
  apply h.mono
  norm_num [unmeasuredFloor,delta,cap,hf,twelve,hl,show p ≠ 2 by omega,show p ≠ 3 by omega]
  linarith

#print axioms unmeasured
end ErdosWoods.Comparison.Orders.Local
