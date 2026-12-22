import SelectedNullAssess
import SpectralPairPrice
import SpectralJoinLeaves
import SpectralPairNet

/-!
# Uniform source and companion estimates on the frequency board
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Radicals
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Jets hiding Slot
open OAI.NumberTheory.Transcendence.Arith
open ErdosWoods.Comparison.Four.Spectral
open ErdosWoods.Comparison.Orders.Symmetric (J rank Rows)
open Selected Relative Descent Discount Filtration Filtration.Clip
open scoped Classical
variable {q : Ratio} {E : Type} [Field E] [NumberField E]
  (r : Radicals q.value E) {s : Size} (A F : Layout s)
  (t : A.Piece → ℕ) {n m K d Z C : ℕ}

namespace Settings
variable {A t} (V : Settings A t m K d Z C)
variable [IsGalois ℚ E] (S : Finset ℕ) (Q : ∀ v : FinPlace E, Prism v.resPrime E)
    {cuts : FinPlace E → Finset ℝ}
    (Y : ∀ v : FinPlace E, Haar.Division (Haar.base v.resPrime) (cuts v))

open Null

variable {T δ : ℝ} {k a l b : ℕ}
  (L : Ledger (unitCost F S Q Y) (stamp r F V.B) (r.pointsAt A F).core T δ)
  (hk : 1 ≤ k) (hs : Z = (2^k - 1)*2^l)
  (hm : (↑(2*m*C:ℕ):ℝ) ≤ allowance C m)
  (hz : (Z:ℝ) ≤ allowance C m) (hd : (K:ℝ)*d ≤ allowance C m)
  (hn : (2*m*C) * Fintype.card V.B.Label ≤ 2^a * 2^l)

omit [IsGalois ℚ E] in
theorem plain_sum {f : Board E F → ℕ} (h : (V.extension r F).Plain f) :
    ∃ q : V.B.Label → ℕ, (∀ i, q i ≤ 2*m*C) ∧ f = sample (stamp r F V.B) q := by
  obtain ⟨g,i,hg,he⟩ := h
  have hp (y) := (hg y i).trans V.large
  refine ⟨_,V.B.copies_le (q:=fun y => g y i) hp,?_⟩
  funext x
  rw [he]
  exact (V.B.expand (q:=fun y => g y i) hp _ ((r.pointsAt A F).pos x)).symm

include L hk hs hz hn
include hm in
theorem source_rows (b : ℕ) (f : Board E F → ℕ) (h : (V.extension r F).Offered f) :
    let price := allowance C m ^ 2 * mainRate T δ K k a
    Realized (unitCost F S Q Y) (twoDepth a l b k) f
      (unitCost F S Q Y f + (price + (V.extension r F).charge f * price)) := by
  dsimp only [Extension.charge]
  split
  next hf =>
    obtain ⟨q,hq,hf⟩ := V.plain_sum r F hf
    have hh := L.main_rows (u:=0) (f:=f) hq (fun _ => Nat.zero_le _) (fun _ _ => rfl)
      le_rfl L.zero.le (by simpa only [smul_zero,add_zero] using hf) hm hk hs hz hn b
    rw [zero_mul,add_zero]
    exact hh.mono (add_le_add_right (pure_price L.bound) _)
  next =>
    obtain ⟨q,U,hq,he⟩ :=
      V.fits.offered (r.pointsAt A F) (2*m*C) V.steps V.space h V.large
    let u : Board E F → ℕ := fun x => if x ∈ (r.pointsAt A F).core ∧ U x then 1 else 0
    have h₀ (x) (hx : x ∉ (r.pointsAt A F).core) : u x = 0 := by simp [u,hx]
    have hu (x) : u x ≤ 1 := by unfold u; split <;> decide
    have hw : unitCost F S Q Y u ≤ T := by simpa using L.basic u h₀ 1 hu
    have hf : f = sample (stamp r F V.B) q + Z • u := by
      funext x
      rw [he]
      change sample (stamp r F V.B) q x + _ = sample (stamp r F V.B) q x + Z*u x
      simp [u]
    exact (L.main_rows hq hu h₀ L.bound hw hf hm hk hs hz hn b).mono
      (add_le_add_right (full_price V.steps L.tolerance L.bound) _)

theorem companion_rows (hb : d ≤ 2^b) (hu : 2^b ≤ 2*d)
    (f : Board E F → ℕ) (h : (V.extension r F).Residual f) :
    Realized (unitCost F S Q Y) (twoDepth a l b k) f (extraCost T δ C m k a d) := by
  obtain ⟨q,e,hq,he,h₀,hf⟩ :=
    V.fits.residual (r.pointsAt A F) (2*m*C) V.steps V.space h V.large
  exact L.extra_rows hq he h₀ hf hk hs hz hn hb hu

#print axioms source_rows
end Settings
end ErdosWoods.Comparison.Orders.Radicals
