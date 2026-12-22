import OrdersStarting
import OrdersPrefixDebit

/-!
# All allowable prefix lengths on a single family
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
variable {η c ℓ : ℝ} {I : Cone.Sector} {q : Direction η s I}
  {Y : Type} [Finite Y] [Nonempty Y] {A : Env Y}

theorem mixed_lower
    (hf : F.Good B C ε) (hc : Converts β c) (hm : s.height ≤ m)
    {E : Circuit K (Fin b) ((alphabet (R.deck (F.widths a ha) m) q).prod A) q}
    {len z : ℝ}
    (he : Prepared E (F.code β R a ha hf hc).data β (Digit.twist R.δ) len ℓ z)
    (P : WindowPrice.System K) {M H u : ℝ}
    (hU : (R.deck (F.widths a ha) m).Budget η M t H)
    (hu : u ≤ t) (hn : n ∣ D^(2^m*a)) :
    let U := R.deck (F.widths a ha) m
    let d' := H+Deck.bias m M t
    let charge := gates s * tariff (Fin b) ι d' len ℓ
    let w := width (v:=v) (m:=m) (D:=D) a
    I.mass*b*finrank ℚ K * ((u-3*Deck.lag m η M t)*w + (t-u)*log n) -
      4*(charge+Deck.Wires.waste U η I t) ≤ E.mixed P.C n d' t u := by
  have hn' : 0 < n := Nat.pos_of_dvd_of_pos hn (pow_pos (zero_lt_one.trans L.gt) _)
  let : NeZero n := ⟨hn'.ne'⟩
  have hb : (((F.code β R a ha hf hc).encoding he).Includes n) := by
    intro x y h
    funext i
    change modO n (x i) = modO n (y i)
    rw [←sub_eq_zero,←map_sub,modO_eq_zero]
    have e := R.root_low (F.widths a ha) m x y (fun i => congrFun h i) i
    apply dvd_trans _ e
    have h' : (n : 𝓞 K) ∣ ((D^(2^m*a) : ℕ) : 𝓞 K) := map_dvd (Nat.castRingHom _) hn
    rw [Nat.cast_pow] at h'
    exact h'
  have h := (F.code β R a ha hf hc).lower he P hm hU hb hu
  dsimp only at h ⊢
  rw [R.capacity (F.widths a ha) m I (F.balanced _ _),headRate,Fintype.card_fin] at h
  refine le_trans (le_of_eq ?_) h
  dsimp only [widths, width, Widths.width]
  ring

#print axioms mixed_lower
end Family
end ErdosWoods.Comparison.Orders.Tree.Residue
