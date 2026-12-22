import SelectedNullProfile
import SelectedNullUniformCost

/-!
# Uniform cost of a translated null line

Choose the truncation before the symmetric degree, finite places,
partition samples and multiplicities. The error is quadratic in the
allowed multiplicity of a single leaf.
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

def SmallAt (r : Radicals t E) (B : Null.Book I) (D H N : ℕ) (s : Size) (ε : ℝ) : Prop :=
  ∀ (A : Layout s), Null.Outer A D H N →
    ∀ S, Trace.Covers S H N →
    ∀ (Q : ∀ v : FinPlace E, Prism v.resPrime E), (∀ v, Homogeneous (Q v)) →
    ∀ {cuts : FinPlace E → Finset ℝ}
      (Y : ∀ v : FinPlace E, Haar.Division (Haar.base v.resPrime) (cuts v)),
      (∀ v, A.panelCuts v.resPrime ⊆ cuts v) →
    ∀ m : ℕ, ∀ q : B.Label → ℕ, (∀ l, q l ≤ m) →
      |(frequencyProfile A S Q Y (Function.uncurry
        (r.strands A (B.colors A q)))).energy (localDifferent E S)| ≤ ε * (m:ℝ)^2

theorem eventually_small (s : Size) (p : Null.Plan B D H) (he : 0 < ε) :
    ∀ᶠ N in atTop, r.SmallAt B D H N s ε := by
  let R := Fintype.card Gal(E/ℚ) * (D:ℝ)
  have hd := p.resolution
  have hR : 0 < R := by unfold R;positivity
  have he' : 0 < ε/(2*R) := by positivity
  filter_upwards [p.tiny .principal he',p.tiny .twisted he'] with N hu ht
  intro F o S hs Q hh cuts Y hy m q hq
  rw [r.recipe_exact F S Q Y p o q hs hh hy,abs_mul,abs_of_pos hR]
  have hm : ∀ l, |(q l:ℝ)| ≤ (m:ℝ) := fun l => by
    rw [Nat.abs_cast];exact_mod_cast hq l
  refine (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans
    (add_le_add (hu m (by positivity) _ hm) (ht m (by positivity) _ hm))) hR.le).trans ?_
  change R*((m:ℝ)^2*(ε/(2*R)) + m^2*(ε/(2*R))) ≤ _
  exact le_of_eq (by field_simp;ring)

namespace Settings
open ErdosWoods.Comparison.Four.Spectral (Ratio)
variable {q : Ratio} (r : Radicals q.value E)
  {A : Layout s} (F : Layout s) {u : A.Piece → ℕ} {m K d Z C : ℕ}
  (V : Settings A u m K d Z C)

theorem pure_eq (a : A.Label → ℕ) (ha : ∀ y, a y ≤ 2*Z) :
    (fun x : Board E F =>
      (V.extension r F).base x + (V.extension r F).D (fun y _ => a y) x 0) =
    Function.uncurry (r.strands F (V.B.colors F (V.B.copies (2*m*C) a))) := by
  funext x
  exact (V.B.expand (m:=2*m*C) (q:=a) (fun y => (ha y).trans V.large)
    (r.shade x.1) x.2.val.pos.le).symm

end Settings

#print axioms eventually_small
#print axioms Settings.pure_eq
end ErdosWoods.Comparison.Orders.Radicals
