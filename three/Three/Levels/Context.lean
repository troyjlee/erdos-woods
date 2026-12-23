import Three.Levels.Joint
import Three.Levels.Budget
import P.M77876
import Three.Residue.Sizes

/-!
# Root and level data at the reduced height

This is the level construction of Project 11, P.M23956 and P.M36416,
with the weaker lower bound t^(2b + 18) ≤ J in place of t^(10(b+30)).
It suffices for every scale comparison up to degree 2b+14 with four
powers of t to absorb constants.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace ErdosWoods.Three.Levels
open w357961 w357961.w075803 w903466
open w357961.w075803.w700974 hiding v066965 w682037 w556548 w927159 w394330
open w439130 w439130.E w439130.E.w790156

structure Scales (n b C : ℕ) (c₀ J t : ℝ) : Prop where
  w115411 : Real.log J ≤ t
  w310904 : 20 ≤ J
  w376248 : 20 ≤ b
  w959163 : (C : ℝ) ≤ t ∧ 11 * (n : ℝ) + 100 ≤ t ∧ c₀ ≤ t ^ 2
  /-- A unit interpolation cost is charged with one factor of the
  coefficient. The target height carries two, yielding the gain b−3. -/
  allowance : t ^ 3 * t ^ C ≤ t ^ b * J
  w845750 : t ^ (2 * b + 18) ≤ J

structure Lift {A : v746865} (d : v622112 A) (n : ℕ) where
  b : ℕ
  C : ℕ
  c₀ : ℝ
  J : ℝ
  t : ℝ
  hA : d.w339979 c₀
  scales : Scales n b C c₀ J t
  ζ : ∀ P : Nat.Primes, w745122 (p := P) (A.res P) n
  ζ' : ∀ P : Nat.Primes, w745122 (p := P) (A.res P) n
  w647818 : TightLevel d b C J t (w757148 (1 / 2) (v066965 t) (t ^ b)) ζ
  w453731 : ∀ P : Nat.Primes, J ^ 10 ≤ (P : ℕ) → (P : ℕ) ≤ 2 * J ^ 10 →
    w560388.w480668.w703644 (v066965 t) (w757148 (1 / 2) (v066965 t) (t ^ b)) (w682037 b t) (ζ' P) (ζ P)

def Lift.Λ {A : v746865} {d : v622112 A} {n : ℕ} (W : Lift d n) : Finset ℝ := w757148 (1 / 2) (v066965 W.t) (W.t ^ W.b)

def CanChoose : Prop := ∀ {A : v746865} {d : v622112 A} {n : ℕ} (W : Lift d n) (j : Fin n) (z : ℝ),
  W.t ^ 2 ≤ z → z ≤ 2 * W.J → ∃ (y : A.M.F) (w757149 : Finset ℕ) (err : Nat.Primes → ℝ),
    (A.w152852 y ∧ w904492.w327685 y ⌊W.t ^ (W.b + 5)⌋₊) ∧ JointBounds d W.c₀ W.b W.C W.J W.t (w927159 W.t W.Λ) W.ζ j z (w080701.v339805 z 0) y w757149 err

def Covariance : Prop := ∀ {A : v746865} {d : v622112 A} {n : ℕ} (W : Lift d n),
  ((w682037 W.b W.t : ℕ) : ℝ) ^ 2 / 3 ≤ w927159 W.t W.Λ ∧ w927159 W.t W.Λ ≤ w560388.w262536 (v066965 W.t) W.Λ ∧
  w560388.w262536 (v066965 W.t) W.Λ ≤ (1 + 3 / W.t ^ 2) * w927159 W.t W.Λ ∧
  w560388.w262536 (v066965 W.t) W.Λ ≤ 2 / 5 * ((w682037 W.b W.t : ℕ) : ℝ) ^ 2

namespace Lift
variable {A : v746865} {d : v622112 A} {n : ℕ} (W : Lift d n)
def w690414 : ℕ := ⌊W.t ^ (W.b + 5)⌋₊
def w676101 : ℝ := 100 / W.t
def w513643 : ℝ := 2 * W.t ^ 2 * (W.t ^ (W.b + W.C) / 4 + 2 * W.c₀ * W.t ^ (2 * W.b + 10))
def w302694 : ℝ := 2 * W.t ^ 2 * (3 + 2 * W.t ^ (W.b - 5))
def w721885 : ℝ := √(2 * n) * v066965 W.t * (w682037 W.b W.t : ℝ)
def w832852 (k : ℕ) (s : ℝ) : ℝ := v066965 W.t * (n * w927159 W.t W.Λ) +
  2 * n * k * (2 + 2 * n + n * s) * (W.Λ.card + 1) ^ 2 * (w682037 W.b W.t : ℝ) ^ 2 / ⌈W.J ^ 10⌉₊
end Lift

def CanLift : Prop := ∀ {A : v746865} {d : v622112 A} {n : ℕ} (W : Lift d n) (j : Fin n) (z : ℝ),
  W.t ^ 2 ≤ z → z ≤ 2 * W.J → ∃ (y : A.M.F) (B : Finset Nat.Primes),
    A.w152852 y ∧ w904492.w327685 y W.w690414 ∧ d.D y ≤ (1 + W.w676101) * ((j : ℕ) + 1) * w927159 W.t W.Λ * z + W.w513643 ∧
    (B.card : ℝ) ≤ 2 * W.t⁻¹ ^ 3 * w473136 W.J + 2 * W.J ^ 4 ∧
    ∀ P ∈ w403962.w515762 W.J, P ∉ B → ∃ E, w403962.w239044 ((P : ℕ) ^ n) (fun _ : Unit => w080701.v339805 z 0) E (W.J⁻¹ ^ 4) ∧
      dist (A.w420401 P y) (W.ζ P E (Pi.single ((), j) 1)) ≤ W.w302694
def Simultaneous : Prop := CanChoose → CanLift

def Accuracy : Prop := ∀ {A : v746865} {d : v622112 A} {n : ℕ} (W : Lift d n),
  (∀ P ∈ w403962.w515762 W.J, ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (α γ : σ) (a : σ × Fin n → ℝ≥0) (k : ℕ), α ≠ γ →
    w004246 (fun j => a (α, j)) (fun j => a (γ, j)) → 2 * k + 8 ≤ ⌈W.J ^ 10⌉₊ →
    w151421 (W.ζ P) (w927159 W.t W.Λ) α γ a k (W.w832852 k (∑ q, (a q : ℝ)))) ∧
  ∀ (k : ℕ) (s : ℝ), (k : ℝ) ≤ W.J → 0 ≤ s → s ≤ W.J →
    0 ≤ W.w832852 k s ∧ W.w832852 k s ≤ n * ((w682037 W.b W.t : ℕ) : ℝ) ^ 2 / (2 * W.t ^ 2)
def AccuracyStep : Prop := w403962.w530430 → Accuracy

def Counted : Prop := ∀ {A : v746865} {d : v622112 A} {n : ℕ} (W : Lift d n), ∀ P ∈ w403962.w515762 W.J,
  w216828 (W.ζ P) (w927159 W.t W.Λ) (w394330 W.t W.Λ) (w682037 W.b W.t) ∧
  w560388.v307400 (W.ζ' P) (w560388.w262536 (v066965 W.t) W.Λ) ∧
  (∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → w131897 → ZMod ((P : ℕ) ^ n)) (a : σ × Fin n → ℝ≥0),
    w369767 (fun ω α => E α ω) → dist (W.ζ' P E a) (W.ζ P E a) ≤ W.w721885 * ∑ q, (a q : ℝ)) ∧
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → w131897 → ZMod ((P : ℕ) ^ n)) a (β : σ → (ZMod ((P : ℕ) ^ n))ˣ),
    w369767 (fun ω α => E α ω) → W.ζ P (fun α ω => β α * E α ω) a = W.ζ P E a

def AllLevels : Prop := ∀ {A : v746865} {d : v622112 A} {n : ℕ} (W : Lift d n) (𝔖 : Finset ℝ),
  (∀ z ∈ 𝔖, W.t ^ 2 ≤ z ∧ z ≤ 2 * W.J) → 100 * (n : ℝ) * 𝔖.card ≤ W.t ^ 3 →
  ∃ S : w403962.w361980 d n, Budget S W.b W.J W.t ∧ S.sizes = 𝔖 ∧ S.w888671 = W.c₀ ∧ S.w515110 = W.ζ ∧ S.w530544 = W.ζ'

def FinalStep : Prop := w403962.w134399 → CanLift → Accuracy → Counted → Covariance → AllLevels

end ErdosWoods.Three.Levels
