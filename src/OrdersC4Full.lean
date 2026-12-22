import OrdersFullOutput

/-!
# The finite C4 full-output estimate

The two errors are shown separately. The lower error depends on the
starting construction and the intermediate shadow debits. The upper
error has only the period approximation and the final padding costs.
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
open Tiling Filter
variable {ρ δ e t' H M : ℝ} {k z c' : ℕ} {ι' : Type} [Fintype ι']
  {mesh : Mesh ι'} {A' : Pattern K s k ι'}
  (V : Palette D mesh A' δ) (p : Palette.Track z c' k)
  (hℓ : 0 ≤ ℓ)


def reference (I : Sector) (n : ℕ) (t u : ℝ) (w : ℝ) (K : Type) [Field K] [NumberField K]
    (b : ℕ) := I.mass*b*finrank ℚ K * (u*w + (t-u)*log n)

theorem calibration [IsGalois ℚ K] (q : Direction η s I)
    (hp : p.legal) (he : 0 ≤ e) (hd : 0 ≤ δ) (hw : 2*((k:ℝ)+1)*δ ≤ e)
    (hf : F.Good B C ε) (hc : Converts β c) (hm : s.height ≤ m)
    (hU : (R.deck (F.widths a ha) m).Budget η M t H)
    (ht : 3^s.height * t ≤ t') (hN : t' ≤ H+Deck.bias m M t) (hρ : 0 < ρ) :
    let U := R.deck (F.widths a ha) m
    let w := width (v:=v) (m:=m) (D:=D) a
    let x := F.seed β R a ha q
    let A₀ := F.compiler β R hℓ
    let N := H+Deck.bias m M t
    ∀ᶠ g : ℝ in atTop, ∀ {B' : ℝ} (Z : V.Display z c' B' g) (W : System K)
      {n : ℕ} {u : ℝ}, 0 ≤ u → u ≤ t → n ∣ D^(2^m*a) →
        let y := V.full β A₀ x p he Z W t' N t u n
        let y₀ := reference I n t u w K b
        y₀ - y ≤
          I.mass*b*finrank ℚ K * (3*Deck.lag m η M t*w) +
          4*(A₀.loss x N + Deck.Wires.waste U η I t) +
          A₀.debit N (V.path β p) (fun _ : Unit => x) + ρ ∧
        y - y₀ ≤ I.mass*b * (t *
          (p.length * (Fintype.card s.Leaf * (finrank ℚ K * ((k:ℝ)*δ)))) +
          t' * (Fintype.card (V.Index z c') * (2*e))) := by
  let x := F.seed β R a ha q
  let A₀ := F.compiler β R hℓ
  dsimp only
  filter_upwards [V.full_lower β A₀ x p he hp hd hw hU.ht ht hN hρ] with g hg
  intro B' Z W n u hu hu' hn
  have hv : t ≤ t' := (le_mul_of_one_le_left hU.ht (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 3))).trans ht
  have : NeZero n := ⟨(Nat.pos_of_dvd_of_pos hn (pow_pos (lt_trans Nat.zero_lt_one L.gt) _)).ne'⟩
  constructor
  · have l := F.seed_lower β R a ha q hℓ hf hc hm W hU hu' hn
    dsimp only at l
    have l' := hg Z W hu' ⟨_,hn⟩
    dsimp only [A₀,x] at l'
    unfold reference
    linarith only [l,l']
  · have h := V.full_upper β A₀ x p he Z W hu (hu'.trans (hv.trans hN)) hu' (hu'.trans hv)
      (r:=n)
    rw [Circuit.headRate,Fintype.card_fin] at h
    have h₁ := mul_le_mul_of_nonneg_left (F.rate_le β R a ha q hm) hu
    let cost : ℝ := p.length * (Fintype.card s.Leaf * (finrank ℚ K * ((k:ℝ)*δ)))
    have hu₁ := (mul_le_mul_of_nonneg_left (V.path_error β p hd) hu).trans
      (mul_le_mul_of_nonneg_right hu' (show 0 ≤ cost by unfold cost;positivity))
    have hu₂ := mul_le_mul (sub_le_self t' hu)
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (V.path_count β hp).2)
        (show 0 ≤ 2*e by positivity)) (by positivity) (hU.ht.trans hv)
    have hr := mul_le_mul_of_nonneg_left (add_le_add hu₁ hu₂)
      (mul_nonneg I.mass_pos.le (Nat.cast_nonneg (α:=ℝ) b))
    dsimp only [x,A₀] at h
    unfold reference
    linarith only [h,h₁,hr]

#print axioms calibration
end Family
end ErdosWoods.Comparison.Orders.Tree.Residue
