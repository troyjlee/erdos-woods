import SelectedNullMix
import SelectedNullEconomy

/-!
# Uniform mixed bound against moving bounded core tests
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Radicals
open NumberField Finset OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith.Local (norm_p_lt_one)
open scoped Classical
open Descent Real
open ErdosWoods.Comparison.Orders.Symmetric (contact)
open Null (Mode)
variable {p : Nat.Primes} {E : Type} [Field E] [NumberField E] {t : ℚ}

open OAI.NumberTheory.Transcendence.Arith
open Selected Discount
variable [IsGalois ℚ E] (r : Radicals t E)
open ErdosWoods.Comparison.Four.Spectral (Size)
open ErdosWoods.Comparison.Orders.Symmetric (cross interaction prior)
variable {s : Size} (A : Layout s) (w : Bool → A.Piece → ℕ)
variable {D H N : ℕ} {f : Mode → ℕ → ℝ}

open Filtration
variable (S : Finset ℕ) (Q : ∀ v : FinPlace E, Prism v.resPrime E)
    {cuts : FinPlace E → Finset ℝ}
    (Y : ∀ v : FinPlace E, Haar.Division (Haar.base v.resPrime) (cuts v))

open Filter
open scoped Topology
variable {I : Type} [Fintype I] {B : Null.Book I} {ε : ℝ}


def MixedAt (r : Radicals t E) (B : Null.Book I) (D H N : ℕ) (s : Size) (ε : ℝ) : Prop :=
  ∀ (A : Layout s), Null.Outer A D H N →
    ∀ S, Trace.Covers S H N →
    ∀ (Q : ∀ v : FinPlace E, Prism v.resPrime E), (∀ v, Homogeneous (Q v)) →
    ∀ {cuts : FinPlace E → Finset ℝ}
      (Y : ∀ v : FinPlace E, Haar.Division (Haar.base v.resPrime) (cuts v)),
      (∀ v, A.panelCuts v.resPrime ⊆ cuts v) →
    ∀ m : ℕ, ∀ q : B.Label → ℕ, (∀ l, q l ≤ m) →
    ∀ z : Weight A E, ∀ L, TestCore A z L → 2*L ≤ (↑(H*N:ℕ):ℝ) →
    ∀ k : ℕ, (∀ g i, z g i ≤ k) →
      |delta (frequencyEnergy A S Q Y) (r.strands A (B.colors A q)) z| ≤ ε * m * k

theorem eventually_mixed (s : Size) (p : Null.Plan B D H) (he : 0 < ε) :
    ∀ᶠ N in atTop, r.MixedAt B D H N s ε := by
  have hd := p.resolution
  have he' : 0 < ε/(4*(D:ℝ)*Fintype.card Gal(E/ℚ)) := by positivity
  filter_upwards [p.cross_small .principal he',p.cross_small .twisted he'] with N hu ht
  intro F o S hs Q hh cuts Y hy m q hq z L hz hl k hk
  rw [r.exact_test F _ S Q Y z (p.paired o q) hz hl hs hh hy,abs_mul,Nat.abs_cast]
  have hm : ∀ l, |(q l:ℝ)| ≤ (m:ℝ) := fun l => by
    rw [Nat.abs_cast];exact_mod_cast hq l
  have h₀ (b : Mode) : Null.tap F (r.flatten F z) D b 0 = 0 :=
    (Null.tapped F _ o (r.test_empty F z hz hl)).low b 0 hd
  have h₁ (b : Mode) : Null.tap F (r.flatten F z) D b (D*H*N) = 0 :=
    Null.tap_end F _ o (r.test_empty F z hz hl) b
  have hb (b : Mode) : ∀ n, |Null.tap F (r.flatten F z) D b n| ≤
      Fintype.card Gal(E/ℚ)*(2*(k:ℝ)) :=
    Null.tap_small F _ b (by positivity) (fun i j => by exact_mod_cast r.flatten_bound F z hk i j)
  refine (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans
    (add_le_add (hu m (by positivity) _ hm _ (h₀ _) (h₁ _) _ (hb _))
      (ht m (by positivity) _ hm _ (h₀ _) (h₁ _) _ (hb _)))) (Nat.cast_nonneg _)).trans ?_
  exact le_of_eq (by field_simp; ring)

#print axioms eventually_mixed
end ErdosWoods.Comparison.Orders.Radicals
