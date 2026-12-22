import SpectralAdmissibleTests

/-!
# Handle every translated test at the same large clock value
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Metric
open Finset NumberField Real Matrix Filter
open scoped Classical
variable {E R : Type} [Field E] [NumberField E] [Fintype R] [LinearOrder R]
  {q : R → ℕ} {M C : Matrix R R (𝓞 E)} {i k : R} {s : Finset R} {t : ℝ}

variable (σ : Gal(E/ℚ)) (W : Matrix R R (𝓞 E)) (S : R → ℝ)

variable {L : Type} [Fintype L] (req : L → R → ℕ)
    (f : L → R ≃ R) (D : L → Matrix R R (𝓞 E))
    (a : R → ℝ) (H ε : ℝ)

theorem admissible_translates (hm : W.det = 1) (hs : ∀ i, 0 < S i)
    (hb : ∀ x, PivotBasis W (req x) (f x) (D x)) (ha : Antitone a) (hε : 0 < ε) :
    ∀ᶠ G : ℕ in atTop, ∀ σ : Gal(E/ℚ),
      Admissible (σ • W) S req f (fun x => σ • D x) a H ε G :=
  eventually_all.mpr fun τ => admissible_eventually _ _ _ _ _ _ H ε
    (translated_det τ W hm) hs (fun x => (hb x).translated τ) ha hε

variable {W S req f D a H ε} {G : ℕ}
    (T : Admissible W S req f D a H ε G)

include T
omit [Fintype L]
theorem Admissible.witness {p : Nat.Primes} (hp : (G:ℝ)^6 < log p.val) (x : L) :
    Tree.Sweep.Tensor.Witness p W earlier (req x) (req x ∘ f x) := by
  exact (T.basis x).witness (fun i =>
    (T.diagonal x i).trans ((lt_log_iff_exp_lt (by exact_mod_cast p.property.pos)).mp hp))

theorem Admissible.rows : Fintype.card R ≤ (G:ℝ) := by
  have ht := T.size
  rw [Fintype.card_sum,Nat.cast_add] at ht
  exact (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans ht

#print axioms admissible_translates
#print axioms Admissible.witness

end ErdosWoods.Comparison.Orders.Metric
