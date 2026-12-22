import OrdersTreeReverse

/-!
# Uniform angular room for the two secants
-/

set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Tree
open Filter OAI.NumberTheory.Beal Cone ProbeCalculus
open scoped Classical

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {X : Type} [Finite X] [Nonempty X] {A : Env X}
variable {I : Sector} {H c z d t h b d₀ d₁ d₂ b₀ b₁ b₂ : ℝ}
variable {V : Type} [Fintype V]

namespace Spectrum
variable (P : Spectrum L I H V)

variable {T : Spectrum L I H V}


structure Range (P : Spectrum L I H V) (c t h : ℝ) where
  m : ℕ
  η : ℝ
  γ : ℝ
  M : ℝ
  B : ℝ
  within : ∀ v, (P.walk v).Within η m
  ne : ∀ v, P.n v ≠ 0
  C : 0 ≤ c
  top : M ≤ H+c
  turn : 2*η*M ≤ γ
  pen : 0 ≤ γ
  heat : 0 ≤ t
  extra : h = t+m*γ
  max_boost : 2^m*h ≤ B
  min_gradient : ∀ v, B ≤ 2*c/P.n v
  direct : 2*(2*c)+2*B ≤ M
  reverse : h+2^m*(2*c) ≤ M

namespace Range
variable (p : Range T c t h)
include p

omit [Fintype V] in
theorem addback : t ≤ h := by
  rw [p.extra]
  exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) p.pen)

omit [Fintype V] in
theorem nonneg : 0 ≤ h := p.heat.trans p.addback

omit [Fintype V] in
theorem boost : h ≤ p.B := (le_mul_of_one_le_left p.nonneg
  (one_le_pow₀ (n:=p.m) (show (1:ℝ) ≤ 2 by norm_num))).trans p.max_boost

theorem dual : T.play c 0 (-(2*c)) t ≤ T.tune c h (-(2*c)) := by
  apply Read.le_iff.mpr
  intro W w hw
  rw [play,World.sees_pi]
  intro v
  have h₁ : h ≤ p.M := le_trans (le_add_of_nonneg_right
    (show 0 ≤ 2^p.m*(2*c) by have := p.C; positivity)) p.reverse
  have h₂ : h+2^p.m*(-(-(2*c) / T.n v))*T.n v ≤ p.M := by
    rw [← neg_div,neg_neg,mul_assoc,div_mul_cancel₀ _ (by exact_mod_cast p.ne v :
      (T.n v:ℝ) ≠ 0)]
    exact p.reverse
  exact ((World.sees_pi.mp hw) v).mono ((T.walk v).play_le (p.within v) p.turn p.pen
    p.extra.ge h₁ h₂ p.top p.nonneg)

variable (v : V) {w : Signal W (T.group v).X}
variable {D : Type} [CommRing D] [Finite D]
variable {q : Digit D (T.F v) (T.n v)} {x : Signal W D}

omit [Fintype V] in
theorem discrepancy (att : (T.walk v).Attests q p.B (H+c) w x)
    (low : 2*c ≤ z) (high : z ≤ 2*(2*c))
    (hw : W.Sees ((T.walk v).tune c z (z/T.n v)) w) (j : Fin (T.n v)) :
    W.At (up (z+t-(z/T.n v)*j.val))
      ((fun i y => q.front j.val (x i y)) -
        (fun i y => q.embed ((T.group v).signal (w i y) j))) := by
  have ht : h ≤ z/T.n v :=
    p.boost.trans ((p.min_gradient v).trans (div_le_div_of_nonneg_right low (by positivity)))
  have hc := (T.walk v).steep (p.within v) att hw le_rfl p.turn p.pen
    (show z - p.m*p.γ + p.m*p.γ ≤ z by linarith)
    (by rw [div_mul_cancel₀ _ (by exact_mod_cast p.ne v : (T.n v:ℝ) ≠ 0)])
    (by linarith [p.direct]) p.top p.nonneg ht p.max_boost
  have hv := (hc.error j.val j.isLt).high
  rw [show z - p.m*p.γ - (z/T.n v)*j.val + h = z+t-(z/T.n v)*j.val by
    linarith [p.extra]] at hv
  simp only [Digit.residual,Digit.word,vector_lo,Batch.response] at hv
  exact hv

omit [Fintype V] in
theorem right (hw : W.Sees ((T.walk v).tune c (2*(2*c)+h) (2*(2*c)/T.n v)) w)
    (j : Fin (T.n v)) :
    W.At (up (2*(2*c)+t-(2*(2*c)/T.n v)*j.val))
      (fun i y => (T.group v).signal (w i y) j) := by
  have ht := p.boost
  have hn := p.nonneg
  have hc := p.C
  have h₁ : 2*(2*c)+h ≤ p.M := by linarith [p.direct]
  have h₂ : 2*(2*c)+h + 2^p.m*(-(2*(2*c)/T.n v))*↑(T.n v) ≤ p.M := by
    have hz : 0 ≤ 2^p.m*(2*(2*c)/T.n v)*↑(T.n v) := by positivity
    linarith
  have hy := (T.walk v).rising (p.within v) hw le_rfl p.turn p.pen
    (show 2*(2*c)+t+p.m*p.γ ≤ 2*(2*c)+h by linarith [p.extra])
    h₁ h₂ p.top j j.isLt
  rw [vector_lo] at hy
  exact hy.high

#print axioms discrepancy
end Range
end Spectrum
end ErdosWoods.Comparison.Orders.Tree
