import OrdersSeedRate

/-!
# Both directions of the full-output calibration for finite tracks

There is just one gap threshold for all prefixes supported on the fixed
primes and for all literal depths below the prefix depth.
-/
set_option autoImplicit false
set_option maxHeartbeats 620000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Tree.Tiling
open Real Finset OAI.NumberTheory.Beal
open scoped Classical

variable {ε δ L C t w x y : ℝ} {F : Finset Band}


variable {ι J : Type} [Fintype ι]
    {M : Mesh ι} {U : Finset ι} {Z : J → Band} {W : Finset J}

open NumberField Module
open OAI.NumberTheory.Transcendence.Arith
variable {K : Type} [Field K] [NumberField K] {D q k : ℕ}
  {P : Fin (k+1) → Finset ι} {r : Fin (k+1) → ℝ}



variable {s : Shape}


namespace Palette
variable {A : Pattern K s k ι} (V : Palette D M A δ)

variable {n c : ℕ}
variable {H g : ℝ}

open Schedule Width

variable (a : Fin n) (b : Fin c) (i : Fin (k+1))
  {d : Type} [Fintype d] (β : Basis d ℤ (𝓞 K))

open Cone WindowPrice
open Filter

variable {N U ℓ ρ η : ℝ} {I : Sector}
  {dir : Direction η s I} {α m : Type} [Fintype α] [Fintype m]

variable (A₀ : Method β m s) (x : Source K m dir) (p : Track n c k) (he : 0 ≤ ε)
  (Z : V.Display n c H g) (W : System K) {u : ℝ}
open Implementation


def full (t N ℓ u : ℝ) (r : ℕ) :=
  individual V.scheme Z.timeAt he r
    (A₀.plan (Source.run (V.path β p) x)) (V.history β p) W t N ℓ u

theorem full_eq (t N ℓ u : ℝ) (r : ℕ) :
    V.full β A₀ x p he Z W t N ℓ u r =
    V.price β A₀ (fun _ : Unit => x) (fun _ => p) he
      (sample Unit m K r ℓ (fun _ => u)) Z W t N := by
  exact (Implementation.singleton (Source.run (V.path β p) x) V.scheme Z.timeAt he r W
    A₀ (V.history β p) N t ℓ u).symm

theorem full_initial (t N ℓ u : ℝ) (r : ℕ) :
    V.full β A₀ x [] he Z W t N ℓ u r =
      (A₀.plan x).C.mixed W.C r N ℓ u :=
  initial _ _ _ _ _ _ _ _ _ _ _

theorem full_lower [IsGalois ℚ K] (hp : p.legal)
    (hd : 0 ≤ δ) (hw : 2*((k:ℝ)+1)*δ ≤ ε)
    (h₀ : 0 ≤ ℓ) (ht : 3^s.height * ℓ ≤ t) (hN : t ≤ N) (hρ : 0 < ρ) :
    ∀ᶠ g : ℝ in atTop, ∀ {H : ℝ} (Z : V.Display n c H g) (W : System K),
      ∀ {r : ℕ} {u : ℝ}, u ≤ ℓ → (∃ n, r ∣ D^n) →
        (A₀.plan x).C.mixed W.C r N ℓ u ≤
          V.full β A₀ x p he Z W t N ℓ u r +
            A₀.debit N (V.path β p) (fun _ : Unit => x) + ρ := by
  filter_upwards [V.level_comparison β A₀ (fun _ : Unit => x) (fun _ => []) he p hp
    (by simp) hd hw h₀ ht hN hρ] with g hg
  intro H Z W r u hu hr
  have h := hg Z (sample Unit m K r ℓ (fun _ => u)) (sample_names (fun _ => hu) hr) W
  rw [← V.full_initial β A₀ x he Z W t,full_eq,full_eq]
  exact h

theorem full_upper {r : ℕ} [NeZero r] (hu : 0 ≤ u) (hh : u ≤ N)
    (hu' : u ≤ ℓ) (ht : u ≤ t) :
    V.full β A₀ x p he Z W t N ℓ u r ≤
      u*x.rate + (ℓ-u)*Circuit.headRate I K m r +
        I.mass * Fintype.card m *
          (u * V.scheme.excess (V.path β p) +
           (t-u) * (Fintype.card (V.history β p).Index * (2*ε))) :=
  ending _ _ _ _ _ _ _ _ hu hh hu' ht

#print axioms full_lower
#print axioms full_upper
end Palette
end ErdosWoods.Comparison.Orders.Tree.Tiling
