import Three.BeneluxTraceEvenPrime

/-!
# Polynomial brackets for the two ramified factors

For Z = h + at, optionally transformed to Z²−4, check the square
obstruction for U(k+1) ± U(k). The coefficients of both strict
inequalities are checked after expansion in the nonnegative variable t.
-/

set_option autoImplicit false
namespace ErdosWoods.Three.Benelux.Vieta.Bracket

def shape (doubled : Bool) (z : ℤ) : ℤ := if doubled then z^2-4 else z

def factor (doubled : Bool) (k : ℕ) (s z : ℤ) : ℤ :=
  U (shape doubled z) (k+1)+s*U (shape doubled z) k

def verify (doubled : Bool) (k : ℕ) (s h a j : ℤ) (q : List ℤ) : Bool :=
  let z := [h,a]
  let c := if doubled then sub (times z z) [4] else z
  let f := pair c k
  let p := (plus f.2 (f.1.map (s * ·))).map (j^2 * ·)
  let b := plus q [1]
  positive (sub p (times q q)) && positive (sub (times b b) p)

theorem nonsquare {doubled : Bool} {k : ℕ} {s h a j z x : ℤ} {q : List ℤ}
    (ok : verify doubled k s h a j q) (ha : 0<a) (lo : h≤z) (step : a∣z-h)
    (sq : factor doubled k s z=x^2) : False := by
  obtain ⟨t,e⟩ := step
  have ht : 0≤t := nonneg_of_mul_nonneg_right (by omega : 0≤a*t) ha
  let c := if doubled then sub (times [h,a] [h,a]) [4] else [h,a]
  have arg : val t c = shape doubled z := by
    have v : val t [h,a]=z := by simp [val];linarith
    unfold c shape
    split
    · rw [val_sub,val_times,v]
      simp [val]
      ring
    exact v
  have me : val t (plus (pair c k).2 ((pair c k).1.map (s * ·))) = x^2 := by
    rw [val_plus,val_scale,(val_pair t c k).1,(val_pair t c k).2,arg]
    exact sq
  simp only [verify,Bool.and_eq_true] at ok
  have l := val_positive t ht _ ok.1
  have r := val_positive t ht _ ok.2
  rw [val_sub,val_times,val_scale,me] at l r
  rw [val_plus,show val t [1]=1 by simp [val]] at r
  have b : (val t q)^2 < (j*x)^2 := by linarith only [l]
  have f : (j*x)^2 < (val t q+1)^2 := by linarith only [r]
  rcases le_or_gt |j*x| (val t q) with u|u
  · linarith only [b,sq_abs (j*x),pow_le_pow_left₀ (abs_nonneg _) u 2]
  have g : 0≤val t q+1 := by nlinarith only [b,f]
  have w : val t q+1 ≤ |j*x| := by omega
  linarith only [f,sq_abs (j*x),pow_le_pow_left₀ g w 2]

#print axioms nonsquare
end ErdosWoods.Three.Benelux.Vieta.Bracket
