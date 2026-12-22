import SpectralPole
import SpectralBudget

/-!
# Choosing the low test before the multiplier and model

For each place fix the sample ordinates and a single lower
aperture covering the charges and taps. Its reading precision is
chosen before the prefix. All sufficiently large upper apertures
then work simultaneously on the whole family of channels.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Radicals
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Jets hiding Slot
open OAI.NumberTheory.Transcendence.Arith
open ErdosWoods.Comparison.Four.Spectral
open ErdosWoods.Comparison.Orders.Symmetric (Pairing Rows rho rho_map)
open Selected Relative Descent Discount
open scoped Classical
variable {y : ℕ} {j : Row} {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
  (r : Radicals (Row.ratio y j).value E) (v : FinPlace E) {s : Size} (A : Layout s)
  (D : DualPair v.resPrime r.coeff.val.toRingHom)
  (t : A.Piece → ℕ) (n : ℕ) {C : Finset ℝ} (Y : Haar.Division (Haar.base v.resPrime) C)
  {u : ℝ} {i : ℕ} (g : Gal(E/ℚ))


open Cone ProbeCalculus WindowPrice Filter
open ErdosWoods.Comparison.Orders.Symmetric (J History depthShift interaction)
open Haar (sample sampleShift)
variable {κ : ℝ} {Z : ScaledModel v κ} {b : Budget v.resPrime}
  {w : ℝ} {d H : ℝ} {q N : ℕ}

structure LowTest (w : ℝ) where
  x : Band → ℝ
  d : ℝ
  ℓ : ℕ
  nonneg : 0 ≤ d
  weight : 0 ≤ w
  ratio : ∀ B ∈ Y.parts, (sample B:ℝ)/B.lo ≤ w
  depth : ∀ k : Rows n, taps (Row.ratio y j) v.resPrime w k ≤ d
  history : ∀ B ∈ Y.parts,
    ∃ M g, History D.Q (r.tappedAt v D (sampleShift (Row.ratio y j) v.resPrime B) s)
      (r.requests v s (sample B)) M (x B) g
  bound : ∀ B ∈ Y.parts,
    r.panelValue v A D t n (sample B) ≤ r.actualCharge v A D t n x B
  cost : ∀ B ∈ Y.parts, r.actualCharge v A D t n x B ≤ B.lo * d
  reads : (r.channels v A D t n Y).Reads (fun _ => d) ℓ

theorem low_exists (hy : Row.Ready y s.cut) (h : A.Enough t) (hn : Even n)
    (hw : 0 ≤ w) (hY : ∀ B ∈ Y.parts, (sample B:ℝ)/B.lo ≤ w) :
    Nonempty (LowTest r v A D t n Y w) := by
  obtain ⟨x,hx⟩ := r.histories v A D t n Y hy h hn
  have hc : ∀ᶠ d : ℝ in atTop, ∀ B ∈ Y.parts, r.actualCharge v A D t n x B ≤ B.lo*d := by
    refine Y.parts.eventually_all.mpr fun B _ => ?_
    filter_upwards [eventually_ge_atTop (r.actualCharge v A D t n x B / B.lo)] with d hd
    exact (div_le_iff₀' B.pos).mp hd
  have ht : ∀ᶠ d : ℝ in atTop, ∀ k : Rows n, taps (Row.ratio y j) v.resPrime w k ≤ d :=
    eventually_all.mpr fun _ => eventually_ge_atTop _
  obtain ⟨d,hd,hc,ht⟩ := ((eventually_ge_atTop 0).and (hc.and ht)).exists
  obtain ⟨ℓ,hℓ⟩ := (r.channels v A D t n Y).finite_precision (fun _ => d)
  exact ⟨x,d,ℓ,hd,hw,hY,ht,fun B hB => (hx B hB).1,fun B hB => (hx B hB).2,hc,hℓ⟩

namespace LowTest
variable {r v A D t n Y} (L : LowTest r v A D t n Y w)

def Upper (q : ℕ) (H : ℝ) : Prop :=
  L.d ≤ H ∧ (r.channels v A D t n Y).Fits (q:𝓞 E) (fun _ => L.d) (fun _ => H)

theorem upper (q : ℕ) [NeZero q] : ∀ᶠ H in atTop, L.Upper q H :=
  (eventually_ge_atTop _).and ((r.channels v A D t n Y).fits_large
    (Nat.cast_ne_zero.mpr (NeZero.ne q)) _)

structure Fits (b : Budget v.resPrime) (h : ℝ) : Prop where
  room : (r.testAt v A D t n Y).Room n b
  small : L.ℓ ≤ b.n
  flat : ∀ B ∈ Y.parts, ∀ z : ℝ, 0 ≤ z → z ≤ h → (Strip.rect b B z).Flat B z

theorem frame (Z : ScaledModel v κ) (hk : 0 < κ) (h : ℝ) :
    ∃ (b : Budget v.resPrime) (T : Frame Z.series D.Q b), Ready T ∧ L.Fits b h := by
  have := Cone.costs
  have := bose
  have := profiles
  obtain ⟨b,T,hr,hu,hm,hf⟩ := (r.testAt v A D t n Y).frame_room n
    (Jet.of_lifts D.large) Z hk h L.ℓ
  exact ⟨b,T,hr,hu,hm,hf⟩

#print axioms frame
#print axioms upper
end LowTest
#print axioms low_exists
end ErdosWoods.Comparison.Orders.Radicals
