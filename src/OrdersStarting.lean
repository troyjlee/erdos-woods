import OrdersTwistBound

/-!
# Starting estimate with actual simultaneous alphabets

Together with `Family.exists_family` and `Family.energy`, the theorem
works for every width, with one auxiliary place, one uniformizer, one
set of leaf matrices and one choice of coefficient basis.
-/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Tree.Residue
open NumberField Module IsDedekindDomain OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Width
open scoped Classical Matrix
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {a b d m n D : ℕ}
  {L : Low K D} {s : Tree.Shape}
variable {ι : Type} [Fintype ι] (β : Basis ι ℤ (𝓞 K))
open Real (exp log)
open scoped BigOperators
variable {B C ε : ℝ}
open Rig
namespace Family

variable (R : Rig L v) (F : Family v D b d s m) (a : ℕ) (ha : 0 < a)
variable {t : ℝ}
open Circuit WindowPrice ProbeCalculus Cone
variable {η c ℓ : ℝ} {I : Cone.Sector}

/-- Explicit bound on the output, separating all width dependence. -/
def tail (C c ℓ : ℝ) :=
  Fintype.card s.Leaf*(log b + fixed β C c) +
    gates s * (2*log b + scale β R.δ + 3*ℓ)

theorem starting (ha : 0 < a) (hf : F.Good B C ε) (hC : 0 ≤ C) (hc : Converts β c)
    (hc' : 0 ≤ c) (q : Direction η s I) (hℓ : 0 ≤ ℓ) (hm : s.height ≤ m) :
    let U := R.deck (F.widths a ha) m
    let Len := ((2^m*a:ℕ):ℝ)*log D + tail (s:=s) (b:=b) β R C c ℓ
    ∃ (Y : Type) (_ : Finite Y) (_ : Nonempty Y) (A : Env Y)
      (E : Circuit K (Fin b) ((alphabet U q).prod A) q),
      Prepared E (F.code β R a ha hf hc).data β (Digit.twist R.δ) Len ℓ Len ∧
      ∀ (P : WindowPrice.System K) {M t H : ℝ}, U.Budget η M t H →
      let z := H+Deck.bias m M t
      let cost := E.changeAt P.C z t
      let charge := gates s * tariff (Fin b) ι z Len ℓ
      let shape := I.mass*b * finrank ℚ K * width (v:=v) (m:=m) (D:=D) a
      (t-3*Deck.lag m η M t)*shape -
        4*(charge+Deck.Wires.waste U η I t) ≤ cost ∧ cost ≤ t*shape := by
  have h := (F.code β R a ha hf hc).packet q
    (F.growth_nonneg a (zero_lt_one.trans L.gt)
      (add_nonneg (mul_nonneg hC (add_nonneg hC (ModO.repConstant_nonneg _))) hc'))
    (twist_growth β R.δ F.hb) hℓ hm
  dsimp only [runLength] at h
  rw [summed _ hm,add_assoc] at h
  obtain ⟨Y,hy,hn,A,E,he,hp⟩ := h
  refine ⟨Y,hy,hn,A,E,he,fun P M t H hU => ?_⟩
  have hs := hp P hU
  rw [R.capacity (F.widths a ha) m I (F.balanced _ _)] at hs
  exact hs

#print axioms starting
end Family
end ErdosWoods.Comparison.Orders.Tree.Residue
