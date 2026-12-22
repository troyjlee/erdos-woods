import SpectralOpposite
import SpectralPoolSection
import SpectralResidueMatch

/-!
# Match the same reverse rows at every auxiliary residue place
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Metric
open Finset NumberField Real Matrix Filter
open scoped Classical ComplexConjugate
variable {E R : Type} [Field E] [NumberField E] [Fintype R] [LinearOrder R]
  (M : Matrix R R (𝓞 E)) (S : R → ℝ) (σ : E →+* ℂ)

variable {A : Type} [Fintype A] (q : A → R → ℕ) (f : A → R ≃ R)
  (B : A → Matrix R R (𝓞 E)) (h : R → ℝ) (H ε G : ℝ)

open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal Width
variable {M S q f B h H ε G} {Q : R → ℕ}
  {N : ℕ} (P : Auxiliary.Pool R N) (c : Fin (N^2))

structure MatchPrime (T : Matrix R R (𝓞 E)) (w : FinPlace E) (j : R)
    (h : R → ℝ) (H : ℝ) where
  p : R ≃ R
  C : Matrix R R (Res w)
  first : C.IsUpperTriangular
  diag : ∀ i, C i i ≠ 0
  active : ∀ i k, h k < promote h H {j} (p i) →
    (C * (Res.red w).mapMatrix T) i k = 0
  rebate : (H-h j)/2 ≤ ∑ i, gain h (promote h H {j}) p i

omit [Fintype A] in
theorem Opposite.residue (d : Opposite M S q f B h H ε G Q)
    (hh : Antitone h) (hi : Function.Injective Q) (hp : ∀ i, (Q i).Prime)
    (j : R) (w : FinPlace E) (hw : w.resPrime.val = Q j) :
    Nonempty (MatchPrime d.T w j h H) := by
  let T := (Res.red w).mapMatrix d.T
  have hl : T.IsLowerTriangular := by
    intro i k hik
    change Res.red w (d.T i k) = 0
    rw [d.lower hik,map_zero]
  have hz (k : R) : T k k = 0 ↔ j = k := by
    change Res.red w (d.T k k) = 0 ↔ _
    rw [d.diagonal,Auxiliary.red_nat,hw,Nat.dvd_prime (hp k),or_iff_right (hp j).ne_one]
    exact hi.eq_iff
  obtain ⟨C,p,h1,h2,h3,h4⟩ := residue_match hh H hl ((hz j).mpr rfl)
    (fun k hk => mt (hz k).mp hk.symm)
  exact ⟨p,C,h1,h2,h3,h4⟩

def Opposite.reductions (d : Opposite M S q f B h H ε G (fun i => (P.Q (c,i)).val))
    (hh : Antitone h) (j : R) (u : (P.factors E (c,j)).ι) :
    MatchPrime d.T (P.atPlace E ⟨(c,j),u⟩) j h H :=
  (d.residue hh (fun _ _ he =>
    (Prod.mk.inj (P.Q.injective (Subtype.ext he))).2) (fun i => (P.Q (c,i)).property)
    j _ (P.rational E ⟨(c,j),u⟩)).some

#print axioms Opposite.residue

end ErdosWoods.Comparison.Orders.Metric
