import RelativeBracket

/-!
# Removing the derivative of a common row multiplier

For a nonzero scalar λ, the normalized correction subtracts a fixed
multiple of the first reading. On its kernel the second reading is
unchanged. Off the kernel the adjustment removes the term D(λ) from
the Leibniz estimate, including at primes dividing the clearing integer.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Relative
open NumberField OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open Descent
variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K] {P : Prism p K}
  (U : Dual P) (i : Slot p K) (κ : ℂ_[p]) {a b c d m : ℝ} {x y : P.R}

def adjusted (x : P.R) : ℂ_[p] := correction U i x - κ * P.ev i x

theorem adjusted_add (hx : VBound p.val (P.ev i x) a) (hy : VBound p.val (P.ev i y) a)
    (dx : VBound p.val (adjusted U i κ x) c) (dy : VBound p.val (adjusted U i κ y) c)
    (hc : c ≤ a) : VBound p.val (adjusted U i κ (x+y)) c := by
  have h := (((correction_add U i hx hy).mono hc).add dx).add dy
  unfold adjusted at *
  rw [map_add]
  apply h.congr
  ring

theorem adjusted_mul (hx : VBound p.val (P.ev i x) a)
    (hy : VBound p.val (P.ev i y) b)
    (dx : VBound p.val (adjusted U i κ x) c) (dy : VBound p.val (correction U i y) d)
    (h₀ : m ≤ a+b) (h₁ : m ≤ a+d) (h₂ : m ≤ b+c) :
    VBound p.val (adjusted U i κ (x*y)) m := by
  have h := (((correction_mul U i hx hy).mono h₀).add ((hy.mul dx).mono h₂)).add
    ((hx.mul dy).mono h₁)
  unfold adjusted at *
  rw [map_mul]
  apply h.congr
  ring

theorem adjusted_quotient {A B l r y : P.R} {f g h k : ℝ}
    (hA : VBound p.val (P.ev i A) f) (hB : VBound p.val (P.ev i B) f)
    (dA : VBound p.val (adjusted U i κ A) g) (dB : VBound p.val (adjusted U i κ B) h)
    (hl : VBound p.val (P.ev i l) 0) (hr : VBound p.val (P.ev i r) k)
    (hk : 0 ≤ k) (hm : m ≤ f) (hg : m ≤ g) (hb : m ≤ k+h)
    (he : A*l+B*r = P.eta i * y) : VBound p.val (P.ev i y) m := by
  have el : VBound p.val (P.ev i (A*l)) f := by
    rw [map_mul]
    simpa using hA.mul hl
  have er : VBound p.val (P.ev i (B*r)) f := by
    rw [map_mul]
    simpa using hB.mul (hr.mono hk)
  have dl := adjusted_mul U i κ hA hl dA (integral_correction U i l)
    (m:=m) (by linarith) (by linarith) (by linarith)
  have dr := adjusted_mul U i κ hB hr dB (integral_correction U i r)
    (m:=m) (by linarith) (by linarith) hb
  have h := adjusted_add U i κ el er dl dr hm
  rwa [adjusted,on_kernel U i _ _ he,he,map_mul,ev_eta,zero_mul,mul_zero,sub_zero] at h

def offset (P : Prism p K) (i : Slot p K) (l : ℂ_[p]) :=
  P.ev i (P.coeta i) * P.D l / l

theorem adjusted_lift {l : ℂ_[p]} {u : PadicAlgCl p} {δ : ℝ}
    (hl : VExact p.val l a) (hz : VExact p.val (P.ev i (P.coeta i)) δ)
    (hu : JBound u c d) (le : d ≤ c)
    (he : U.ev2 i x = ⟨l*(u:ℂ_[p]),0⟩) :
    VBound p.val (adjusted U i (offset P i l) x) (a+(δ+d)) := by
  have hm : VBound p.val (P.D (l*(u:ℂ_[p])) - l*P.D u - (u:ℂ_[p])*P.D l) (a+c) :=
    (hl.bound.mul hu.val.coe).of_norm_le (by rw [norm_mul]; exact P.D_mul ..)
  have hd : VBound p.val (P.D u) d := hu.der (derivation P)
  have h := hz.bound.mul ((hm.mono (add_le_add_right le a)).add (hl.bound.mul hd))
  rw [← add_assoc,add_comm δ a,add_assoc] at h
  rw [adjusted,correction_const U i he,ev_const U i he,offset]
  apply h.congr
  have hn := hl.ne
  field_simp
  ring

#print axioms adjusted_lift
#print axioms adjusted_quotient
end ErdosWoods.Comparison.Orders.Relative
