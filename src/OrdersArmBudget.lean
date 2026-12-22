import OrdersLinkTransmission

/-!
# Sufficient numerical conditions on the depth and the gradient

K is a common upper bound on local ring lengths. The loss `lag` is
linear in the angular width parameter times K at fixed tree depth.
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

variable {s : Shape} {m : ℕ} {η : ℝ}
variable {q : Direction η s I} {hs : s.height ≤ m}

namespace Deck
variable (U : Deck V m)


def bias (m : ℕ) (K t : ℝ) := (2:ℝ)^m*t*K
def ceiling (m : ℕ) (K t : ℝ) := (2:ℝ)^m*(8*bias m K t)
def lag (m : ℕ) (η K t : ℝ) := (m:ℝ)*(2*η*ceiling m K t)

variable {K : ℝ}

structure Budget (U : Deck V m) (η K t H : ℝ) : Prop where
  pitch : Pitch η
  ht : 0 ≤ t
  base : 1 ≤ K
  room : ∀ v, U.n v ≤ K
  small : lag m η K t ≤ t
  high : ceiling m K t ≤ H
  segre : 3^m*t ≤ H

namespace Budget
variable {U} (p : U.Budget η K t H)
include p

omit [Fintype V] in
theorem basic :
    0 ≤ t ∧ t ≤ bias m K t ∧ 8*bias m K t ≤ ceiling m K t ∧ 0 ≤ H := by
  have h := p.ht
  have hb : t ≤ bias m K t := (le_mul_of_one_le_left h
    (one_le_pow₀ (n:=m) (show (1:ℝ) ≤ 2 by norm_num))).trans
      (le_mul_of_one_le_right (by positivity) p.base)
  have hc : 8*bias m K t ≤ ceiling m K t := le_mul_of_one_le_left
    (by linarith) (one_le_pow₀ (n:=m) (show (1:ℝ) ≤ 2 by norm_num))
  exact ⟨h,hb,hc,by linarith [p.high]⟩

omit [Fintype V] in
theorem ok : 0 ≤ H+bias m K t := by
  obtain ⟨a,b,_,d⟩ := p.basic
  linarith

def span (L : Series u) (q : Direction η s I) (hs : s.height ≤ m) :
    Spectrum.Range (U.pack L H q hs) (bias m K t) t (t + lag m η K t) where
  m := m
  η := η
  γ := 2*η*ceiling m K t
  M := ceiling m K t
  B := (2:ℝ)^m*(t+lag m η K t)
  within _ := Batch.track_within
  ne := U.nonzero
  C := p.ht.trans p.basic.2.1
  top := p.high.trans (le_add_of_nonneg_right (p.ht.trans p.basic.2.1))
  turn := le_rfl
  pen := by
    obtain ⟨a,b,e,_⟩ := p.basic
    exact mul_nonneg (by have := p.pitch.pos; positivity) (by linarith)
  heat := p.ht
  extra := rfl
  max_boost := le_rfl
  min_gradient v := by
    apply (le_div_iff₀ (show 0 < (U.n v:ℝ) by exact_mod_cast Nat.pos_of_ne_zero (U.nonzero v))).mpr
    unfold bias
    have hh := mul_le_mul_of_nonneg_left
      (add_le_add (le_refl t) p.small) (show 0 ≤ (2:ℝ)^m by positivity)
    have := p.ht
    exact (mul_le_mul hh (p.room v) (by positivity) (by positivity)).trans_eq (by ring)
  direct := by
    have hh := mul_le_mul_of_nonneg_left
      (add_le_add (le_refl t) p.small) (show 0 ≤ (2:ℝ)^m by positivity)
    have ht := le_mul_of_one_le_right (a:=(2:ℝ)^m*t)
      (by have := p.ht; positivity) p.base
    change _ ≤ bias m K t at ht
    linarith [p.basic.2.2.1]
  reverse := by
    obtain ⟨a,b,e,_⟩ := p.basic
    have he : (2:ℝ)^m * (2*bias m K t) = ceiling m K t / 4 := by unfold ceiling; ring
    linarith [p.small]

end Budget
end Deck
end ErdosWoods.Comparison.Orders.Tree
