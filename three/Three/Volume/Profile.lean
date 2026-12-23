import Three.Volume.Calibration

/-!
# The two-scale comparison and its intermediate estimates

The chart is the one in Project 11 (P.M31216 and P.M57609) with the
parameters of §8 of Hexagon 2612.05329v1. The length and margin
scales are now independent. We keep track of the Gaussian factor
exp(1/2) and allow three quarters of the box to be discarded.
-/

set_option autoImplicit false
open Filter MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ErdosWoods.Three.Volume.Two
open w439130 w439130.w873140
open w357961 w357961.w322504 w357961.v747052
open w357961.w560388 (w689164)
open w357961.w560388.w779380 (w646443 v080436 w733344 w420888 v501792 w207321 w478944 w704127 w592318 w957165 v834982 w756867)
open w357961.w560388.w846893 (v174850 v973332 v129527 w722469 w664217 w935783 v411299 w271546 w240864 w084218 w502878 ev)

def lengthScale (b n : ℕ) (a : ℝ) : ℝ := 1/(8*b*(n*a))

def radius (b n : ℕ) (a e : ℝ) : ℝ := e/(2*b)*lengthScale b n a

def parameters (b n : ℕ) (a e σ : ℝ) : w478944 :=
  ⟨n*a*σ, lengthScale b n a*σ, radius b n a e*σ, σ^2, e/(2*b), 1, (a-1/100)*σ⟩

def quarter {ι : Type} [Fintype ι] (dep : ι → ℕ) (n : ℕ) (a e : ℝ) : ℝ :=
  (∏ β : v973332 dep, Real.exp (-(n*a)^2/(2*(β.1.2+1))) *
    radius (Fintype.card (v973332 dep)) n a e ^ 2 / (8*(β.1.2+1))) / 4

def Geometry (b n : ℕ) (e σ : ℝ) (P : w478944) : Prop :=
  80 * b ≤ P.Δ ∧ 8 * P.Δ ≤ P.N ∧ 2 * b * P.Δ = e * P.N ∧ 24 * P.N ≤ σ ∧
    3 * σ ≤ P.A ∧ 8 * b * (P.A * P.N) ≤ σ ^ 2 ∧
    1000 * b * n ≤ σ ∧ b * (P.R + P.Δ + 2) < σ ^ 3

structure Admissible (b n : ℕ) (a e σ : ℝ) : Prop where
  blocks : 1 ≤ b
  order : 1 ≤ n
  tolerance : 0 < e ∧ e ≤ 1 / 4
  tail : 3 ≤ a ∧ (b:ℝ) * (Real.exp (-(a-1/100)^2/4) * Real.exp (1/2)) ≤ 3/4
  large : 320 * (b : ℝ) ^ 3 * n * a / e ^ 2 ≤ σ
  geometry : Geometry b n e σ (parameters b n a e σ)
  gap : 4*(parameters b n a e σ).Δ + (parameters b n a e σ).N + 24 ≤ σ/100

structure Chart (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (n : ℕ)
    (a e σ : ℝ) where
  depth : ∀ l, 0 < dep l ∧ dep l ≤ n
  sizes : Admissible (Fintype.card (v973332 dep)) n a e σ
  prime : σ ^ 3 ≤ p
  Ω : w322504.{0} (w646443 p)
  X : v868193 p Ω (w957165 dep) (σ ^ 2)
  E : (ι → ℤ) → v129527 (w646443 p) dep
  dist : ∃ π, v411299 p dep (w646443 p) π E
  Z : w128386 X.tow207321 (parameters (Fintype.card (v973332 dep)) n a e σ) (1 / (4 * σ)) E

def EveryChart (Q : ∀ (p : ℕ) [Fact p.Prime] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (n : ℕ)
    (a e σ : ℝ), Chart p dep n a e σ → ℝ → w478944 → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (n : ℕ) (a e σ : ℝ)
    (S : Chart p dep n a e σ), Q p ι dep n a e σ S (Fintype.card (v973332 dep)) (parameters (Fintype.card (v973332 dep)) n a e σ)

def Bounds : Prop := ∀ (b n : ℕ) (a e σ : ℝ) (P : w478944), Admissible b n a e σ → P = parameters b n a e σ →
  80 * b ≤ P.Δ ∧ 8 * P.Δ ≤ P.N ∧ 2 * b * P.Δ = e * P.N ∧ 24 * P.N ≤ σ ∧ 3 * σ ≤ P.A ∧ 8 * b * (P.A * P.N) ≤ σ ^ 2 ∧
    1000 * b * n ≤ σ ∧ b * (P.R + P.Δ + 2) < σ ^ 3

theorem bounds : Bounds := by
  rintro b n a e σ _ h rfl
  exact h.geometry

def Gaussian : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (n : ℕ) (a e σ : ℝ) (P : w478944),
  (∀ l, dep l ≤ n) → Admissible (Fintype.card (v973332 dep)) n a e σ → P = parameters (Fintype.card (v973332 dep)) n a e σ →
  ∃ v : ℝ, 4 * quarter dep n a e ≤ v ∧
    v ≤ (w733344 (w957165 dep) (σ ^ 2)).real (P.w682062 ∩ {ω | ∀ β, P.Δ + 6 ≤ P.y ω β ∧ P.y ω β < 2 * P.Δ}) ∧
    (∀ I : Finset (v973332 dep), (w733344 (w957165 dep) (σ ^ 2)).real (P.w682062 ∩ {ω | ∀ β,
      P.y ω β - (if β ∈ I then (⌈P.N⌉₊ : ℝ) else 0) ∈ Set.Icc P.Δ (2 * P.Δ + 6)}) ≤ Real.exp (1/2) * v) ∧
    (w733344 (w957165 dep) (σ ^ 2)).real {ω | ∃ β, P.R ≤ (ω β).2} ≤ 1 / σ
def Movement : Prop := EveryChart fun p _ ι _ _ _ _ _ e _ S _ P => S.X.v436134 P ≤ S.X.v129527 P ∧ S.X.v129527 P ≤ S.X.M P ∧
  S.Z.G.v121055 {t | (1 + e) * P.N ≤ w404436 p 1 t} ≤ S.Z.L.lift (S.X.v129527 P) ∧
  S.Z.L.lift (S.X.v129527 P) ≤ S.Z.G.v121055 {t | (1 - e) * P.N ≤ w404436 p 1 t} ∧
  ∀ (ω : ι → ℝ≥0) (γ : ℝ), (∀ l, ω l ≤ 1) → S.Z.L.lift (w185648 S.X.tow207321 P (.c ω γ)) ≤
    S.Z.G.v121055 {t | (γ - e) * P.N ≤ w404436 p (fun l => ω l) t ∨ (1 - e) * P.N ≤ w404436 p 1 t}
def FirstLift : Prop := EveryChart fun _ _ _ _ _ _ _ _ _ σ S b P => ∀ z T (θ : ℝ), T.Nonempty →
  S.Z.v452872 (.t z T θ) ≤ S.Z.L.lift (w185648 S.X.tow207321 P (.t z T θ)) ∧
    w919496.rel (S.Z.L.lift (w185648 S.X.tow207321 P (.t z T θ))) (S.Z.v452872 (.t z T θ)) ≤ (18 / 5 * b + 3 / 4) / σ
def WordLift : Prop := EveryChart fun _ _ ι _ _ _ _ _ _ σ S b P => ∀ K : w689164 (w667447 ι (ι → ℤ)), K.v783589 v732368 →
  (S.X.v129527 P ≤ K.eval (w185648 S.X.tow207321 P) ∧ K.eval (w185648 S.X.tow207321 P) ≤ S.X.M P) ∧
  K.eval S.Z.v452872 ≤ S.Z.L.lift (K.eval (w185648 S.X.tow207321 P)) ∧
    w919496.rel (S.Z.L.lift (K.eval (w185648 S.X.tow207321 P))) (K.eval S.Z.v452872) ≤ w756867 K * (5 * b / σ)
def LocalTail : Prop := EveryChart fun p _ _ _ _ dep _ a _ σ S _ P => ∀ (I : Finset (v973332 dep)), ∀ β ∉ I,
  w553964 (S.Z.G.v121055 {t | ∀ β', w614340 p t β' - (if β' ∈ I then (⌈P.N⌉₊ : ℝ) else 0) ∈ Set.Ico (P.Δ + 3) (2 * P.Δ + 3)} ⊓
           Sub.w884235 (S.Z.ν β ^ (p ^ β.1.2 * ⌈P.N⌉₊)) ⊥) ≤
    Real.exp (-(a - 1/100) ^ 2 / 4) * (w733344 (w957165 dep) (σ ^ 2)).real (P.w682062 ∩ {ω | ∀ β',
      P.y ω β' - (if β' ∈ I then (⌈P.N⌉₊ : ℝ) else 0) ∈ Set.Icc P.Δ (2 * P.Δ + 6)}) +
    (w733344 (w957165 dep) (σ ^ 2)).real {ω | ∃ β', P.R ≤ (ω β').2} + 1 / (2 * σ)
def Retained : Prop := EveryChart fun _ _ _ _ _ dep n a e σ S b P => quarter dep n a e - 3 / 2 * b / σ ≤
  w553964 (S.Z.box (P.Δ + 3) (2 * P.Δ + 3)) - w553964 (S.Z.box (P.Δ + 3) (2 * P.Δ + 3) ⊓ S.Z.kernel ⌈P.N⌉₊)
def Coefficients : Prop := EveryChart fun p _ ι _ _ dep _ _ e _ S _ P => ∀ (ρ : S.Z.w507421 ⌈P.N⌉₊) z
  (K : w689164 (w667447 ι (ι → ℤ))) (U : S.Z.N.Sub Unit), K.v783589 v732368 → w240864 p dep (w646443 p) 1 ((1 - e) * P.N) ≤
    w451021 p dep P.N ((1 - e) * P.N) (K.map (w124723 e) ⊓ .atom (.t z Finset.univ (2 * e))) →
  U ≤ S.Z.G.v121055 {t | w404436 p 1 t ≤ 2 * e * P.N} → U.v945542 (S.Z.ϱ (S.E z)) ≤ K.eval S.Z.v452872 →
  ∀ a : v174850 dep, w935783 p 1 a < (1 - e) * P.N → U.v945542 (ρ.π a) = ⊥
def Upper : Prop := EveryChart fun p _ _ _ _ dep _ _ e σ S b P => ∀ z w ws T T' (x x' : ℝ), T.Nonempty → T ⊆ T' →
  (∀ F ∈ w240864 p dep (w646443 p) 1 ((1 + e) * P.N), (∀ v ∈ w :: ws, F ∈ w084218 dep (w646443 p) (w664217 p (w646443 p) v) (w502878 T) (x * P.N)) →
    ev (w646443 p) dep (w664217 p (w646443 p) z) F = 0) →
  w919496.rel (w185648 S.X.tow207321 P (.t z T' x')) ((w213154 w ws T (x + x' + e)).eval (w185648 S.X.tow207321 P)) ≤ 5 * b / σ
def Lower : Prop := EveryChart fun p _ ι _ _ dep n a e σ S b P => ∀ z T (x : ℝ) (K : w689164 (w667447 ι (ι → ℤ))),
  T.Nonempty → e ≤ x → K.v783589 v732368 → w240864 p dep (w646443 p) 1 ((1 - e) * P.N) ≤
    w451021 p dep P.N ((1 - e) * P.N) (K.map (w124723 e) ⊓ .atom (.t z Finset.univ (2 * e))) →
  quarter dep n a e - (w756867 K + 1) * (5 * b / σ) ≤
    w919496.rel (w185648 S.X.tow207321 P (.t z T x)) (K.eval (w185648 S.X.tow207321 P))

def GaussianStep : Prop := Bounds → Gaussian
def MovementStep : Prop := Bounds → Movement
def FirstStep : Prop := Bounds → w556306 → w093435 → w735663 → Movement → FirstLift
def WordStep : Prop := Bounds → w093435 → Movement → FirstLift → WordLift
def TailStep : Prop := Bounds → w093435 → LocalTail
def RetentionStep : Prop := Bounds → Gaussian → LocalTail → Retained
def CoefficientStep : Prop := Bounds → Movement → Coefficients
def UpperStep : Prop :=
  Bounds → w556306 → w093435 → Movement → FirstLift → WordLift → w823176 → Upper
def LowerStep : Prop := Bounds → w556306 → w093435 → Movement → w239211 → FirstLift → WordLift →
  Retained → Coefficients → Lower

end ErdosWoods.Three.Volume.Two
