import OrdersPeriod

/-!
# Cold, local and auxiliary tests for a family of blocks

The signal rank may vary with the block and the basis may vary with
the place. Every Galois conjugate has its own basis of short rows.
This is the arbitrary-rank counterpart of the signal and star tests in
`OAI.NumberTheory.Beal.NeutralSubstitution`.
-/

set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Discount
open Real NumberField OAI.NumberTheory.Transcendence.Arith Filter
open OAI.NumberTheory.Beal
open Cone ProbeCalculus WindowPrice Profile
open scoped Matrix Classical

variable {K : Type} [Field K] [NumberField K]
variable {r : Type} [Fintype r]
variable {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
variable {W : World L.series} {c : Cut} {D : Band} {t : ℝ}
open NeutralSubstitution

variable {J X : Type} {A : Env X} {I : J → Type} [∀ j, Fintype (I j)]
variable {p : Nat.Primes}

structure Family (K : Type) [Field K] [NumberField K] {X : Type} (A : Env X)
    {J : Type} (I : J → Type) where
  cut : Cut
  signal : ∀ j, X → I j → 𝓞 K
  typed (j : J) : A.Typed cut.I (signal j)
  depth : J → ℝ

structure AuxRows (K : Type) [Field K] [NumberField K] {J : Type} (I : J → Type)
    [∀ j, Fintype (I j)] (p : Nat.Primes) where
  m : ℕ
  part : J → Gal(K/ℚ) → Fin m → Band
  cover : ∀ j σ, Cycle p (Fintype.card Gal(K/ℚ)) (part j σ)
  row : (j : J) → Gal(K/ℚ) → Fin m → I j → Form K (I j)
  span : ∀ j σ i, ∃ g : Matrix (I j) (I j) K, g * Matrix.of (fun k => (row j σ i k).value) = 1

namespace Family
variable (Y : Family K A I) (R : AuxRows K I p)

def exactArg (j : J) (k : I j) : Tap K A where
  cut := Y.cut
  x a := Y.signal j a k
  typed := (Y.typed j).post (fun z => z k)
  m := 0

def basisArg (j : J) (F : Flag K (I j)) (k : I j) : Tap K A where
  cut := Y.cut
  x a := ∑ i, F.basis k i * Y.signal j a i
  typed := (Y.typed j).post (fun z => ∑ i, F.basis k i * z i)
  m := 0

def auxiliary (j : J) (σ : Gal(K/ℚ)) (f : Form K (I j)) (τ : ℝ) (hτ : 0 ≤ τ) : Win K A where
  cut := Y.cut
  x a := ∑ i, f.num i * (σ • Y.signal j a i)
  typed := (Y.typed j).post (fun z => ∑ i, f.num i * (σ • z i))
  d := f.den
  ne := f.ne
  tau := τ
  nonneg := hτ

def observe {d : J → ℝ} (hd : ∀ j, 0 ≤ d j) (j : J) (σ : Gal(K/ℚ))
    (i : Fin R.m) (k : I j) :=
  Y.auxiliary j σ (R.row j σ i k) ((R.part j σ i).hi * d j)
    (mul_nonneg (R.part j σ i).hi_pos.le (hd j))

variable [Fintype J]

def direct (d : J → ℝ) : Test K A :=
  ∑ j, ∑ k, Test.tap (Y.exactArg j k) (Y.depth j - d j)

def localTest (F : ∀ j, Flag K (I j)) : Test K A :=
  ∑ j, ∑ k, Test.tap (Y.basisArg j (F j) k) (Y.depth j + (F j).weight k)

def phased {d : J → ℝ} (hd : ∀ j, 0 ≤ d j) (hk : 0 < κ) (t : J → ℝ) : Test K A :=
  ∑ j, ∑ σ, ∑ i, ∑ k, Test.win (Y.observe R hd j σ i k) ((R.part j σ i).scale κ hk) (t j)

abbrev star {d : J → ℝ} (hd : ∀ j, 0 ≤ d j) (hk : 0 < κ) : Test K A :=
  Y.phased R hd hk Y.depth

theorem direct_pure (d : J → ℝ) : (Y.direct d).Pure :=
  (show (Y.direct d).Taps by simp [Test.Taps,direct]).pure

theorem discount {d : J → ℝ} (hd : ∀ j, 0 ≤ d j) (hk : 0 < κ) :
    (Y.star R hd hk).discount κ = Y.phased R hd hk (Y.depth - d) := by
  have h (i : Fin R.m) (j : J) (σ : Gal(K/ℚ)) : κ * ((R.part j σ i).hi * d j / (κ * (R.part j σ i).hi)) = d j := by
    have := (R.part j σ i).hi_pos
    field_simp
  simp [star,phased,Test.win,observe,auxiliary,h]

end Family
#print axioms Family.discount
end ErdosWoods.Comparison.Orders.Discount
