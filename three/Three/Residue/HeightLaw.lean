import P.M40786

/-!
Adapted from Project 11, P.M40786, under the Apache License 2.0.
The height loss in these statements is 4 / t.
-/
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w439130.w181769
open w357961 w357961.w080701 w357961.w560388 w903466

open Classical in
def TightResidues {A : v746865} (d : v622112 A)
    (Q : ∀ (p : Nat.Primes) (n : ℕ) (η : ℝ) (Λ : Finset ℝ), w090445 (p := p) (A.res p) n η Λ → Prop)
    (n C₀ : ℕ) (C₁ : ℝ) (b C : ℕ) (J t : ℝ) : Prop :=
    ∀ Λ : Finset ℝ, (∀ l ∈ Λ, t ^ b / 2 ≤ l ∧ l ≤ t ^ b) →
    (∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → v579514 (t⁻¹ ^ 2) l ≤ lo (t⁻¹ ^ 2) l') →
    ∃ 𝒥 : ∀ p : Nat.Primes, J ^ C₀ ≤ (p : ℕ) → (p : ℕ) ≤ 2 * J ^ C₀ →
        w090445 (p := p) (A.res p) n (t⁻¹ ^ 2) Λ,
      (∀ p h h', (𝒥 p h h').w576916 ∧ Q p _ _ _ (𝒥 p h h')) ∧
      ∀ (l : Λ) (j : Fin n) (z : ℝ) (L : w131897 → ℤ), C * t ≤ z → z ≤ C₁ * J → v322820 J z L →
        ∃ (y : A.M.F) (w757149 : Finset ℕ), A.w152852 y ∧ y.v463997 = 0 ∧
          y.step (t + 2) = ⊥ ∧ y.step (-(t + 2)) = ⊤ ∧
          d.D y ≤ (1 + 4 / t) * (j + 1) * lo (t⁻¹ ^ 2) l * v489123 (t⁻¹ ^ 2) * z +
            t ^ C / 4 ∧
          (w757149.card : ℝ) ≤ t⁻¹ ^ 5 *
            ((Finset.Icc ⌈J ^ C₀⌉₊ ⌊2 * J ^ C₀⌋₊).filter Nat.Prime).card ∧
          ∀ (p : Nat.Primes) h h', p.1 ∉ w757149 → ∀ (E : w131897 → ZMod ((p : ℕ) ^ n)) (I : Finset v642603), w369767 E →
            v973332.w662836 (Setoid.ker E) I → v973332.w662836 (Setoid.ker L) I →
            w631387 I (fun ω => E ω ≠ L ω) ≤ J⁻¹ ^ 4 →
            dist (A.w420401 p y) ((𝒥 p h h').comb (fun _ : Unit => E) fun q => if q.2 = (l, j) then 1 else 0) ≤
              2 * t⁻¹ ^ 5

/- The variant for the frequencies near t^b divided by √2. -/
open Classical in
def SingleResidues {A : v746865} (d : v622112 A)
    (Q : ∀ (p : Nat.Primes) (n : ℕ) (η : ℝ) (Λ : Finset ℝ), w090445 (p := p) (A.res p) n η Λ → Prop)
    (n C₀ : ℕ) (C₁ : ℝ) (b C : ℕ) (J t : ℝ) : Prop :=
    ∀ Λ : Finset ℝ, (∀ l ∈ Λ, 7/10 * t ^ b ≤ l ∧ l ≤ 71/100 * t ^ b) →
    (∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → v579514 (t⁻¹ ^ 2) l ≤ lo (t⁻¹ ^ 2) l') →
    ∃ 𝒥 : ∀ p : Nat.Primes, J ^ C₀ ≤ (p : ℕ) → (p : ℕ) ≤ 2 * J ^ C₀ →
        w090445 (p := p) (A.res p) n (t⁻¹ ^ 2) Λ,
      (∀ p h h', (𝒥 p h h').w576916 ∧ Q p _ _ _ (𝒥 p h h')) ∧
      ∀ (l : Λ) (j : Fin n) (z : ℝ) (L : w131897 → ℤ), C * t ≤ z → z ≤ C₁ * J → v322820 J z L →
        ∃ (y : A.M.F) (w757149 : Finset ℕ), A.w152852 y ∧ y.v463997 = 0 ∧
          y.step (t + 2) = ⊥ ∧ y.step (-(t + 2)) = ⊤ ∧
          d.D y ≤ (1 + 4 / t) * (j + 1) * lo (t⁻¹ ^ 2) l * v489123 (t⁻¹ ^ 2) * z +
            t ^ C * (22 * 10^23 * (2 * Real.log J + 4)^5) / 4 ∧
          (w757149.card : ℝ) ≤ 10 * t⁻¹ ^ 4 *
            ((Finset.Icc ⌈J ^ C₀⌉₊ ⌊2 * J ^ C₀⌋₊).filter Nat.Prime).card ∧
          ∀ (p : Nat.Primes) h h', p.1 ∉ w757149 → ∀ (E : w131897 → ZMod ((p : ℕ) ^ n)) (I : Finset v642603), w369767 E →
            v973332.w662836 (Setoid.ker E) I → v973332.w662836 (Setoid.ker L) I →
            w631387 I (fun ω => E ω ≠ L ω) ≤ J⁻¹ ^ 4 →
            dist (A.w420401 p y) ((𝒥 p h h').comb (fun _ : Unit => E) fun q => if q.2 = (l, j) then 1 else 0) ≤
              10 * t⁻¹ ^ 4

end w439130.w181769
