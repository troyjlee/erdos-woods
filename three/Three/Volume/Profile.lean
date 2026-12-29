import Three.Volume.Calibration

/-!
# The two-scale comparison and its intermediate estimates

The chart is the one in Project 11 (P.M31216 and P.M57609) with the
parameters of §8 of Hexagon 2612.05329v1. The length and margin
scales are now independent. The pair of widths `(N / σ, Δ / N)`
defaults to the setting in §8. The
uniform translated Gaussian estimate only applies at that default.
A chart with another width instead supplies its own estimate for the
retained measure.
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

def radius (b n : ℕ) (a e : ℝ) (w : ℝ × ℝ := (lengthScale b n a,e/(2*b))) : ℝ := w.2*w.1

def parameters (b n : ℕ) (a e σ : ℝ) (w : ℝ × ℝ := (lengthScale b n a,e/(2*b))) : w478944 :=
  ⟨n*a*σ, w.1*σ, radius b n a e w*σ, σ^2, w.2, 1, (a-1/100)*σ⟩

def quarter {ι : Type} [Fintype ι] (dep : ι → ℕ) (n : ℕ) (a e : ℝ)
    (w : ℝ × ℝ := (lengthScale (Fintype.card (v973332 dep)) n a,
      e/(2*Fintype.card (v973332 dep)))) : ℝ :=
  (∏ β : v973332 dep, Real.exp (-(n*a)^2/(2*(β.1.2+1))) *
    radius (Fintype.card (v973332 dep)) n a e w ^ 2 / (8*(β.1.2+1))) / 4

def Geometry (b n : ℕ) (e σ : ℝ) (P : w478944) : Prop :=
  3000000 * b ≤ P.Δ ∧ 32 * P.Δ ≤ P.N ∧ b * (P.Δ + 9) ≤ e * P.N ∧ 6 * P.N ≤ σ ∧
    2 * σ ≤ P.A ∧ 0 ≤ P.N ∧
    1000 * b * n ≤ σ ∧ b * (P.R + P.Δ + 2) < σ ^ 3

def TailBudget (b : ℕ) (a : ℝ) : Prop :=
  (b:ℝ) * (Real.exp (-(a-1/100)^2/4) * Real.exp (1/2)) ≤ 3/4

/-- Geometry is independent of the particular bound on the sum of the
one-coordinate kernel losses. The default is the uniform bound. -/
structure Admissible (b n : ℕ) (a e σ : ℝ) (control : Prop := TailBudget b a)
    (w : ℝ × ℝ := (lengthScale b n a,e/(2*b))) : Prop where
  blocks : 1 ≤ b
  order : 1 ≤ n
  tolerance : 0 < e ∧ e ≤ 1 / 4
  tail : 1 ≤ a ∧ control
  large : 320 * (b : ℝ) ^ 3 * n * a / e ^ 2 ≤ σ
  geometry : Geometry b n e σ (parameters b n a e σ w)
  gap : w = (lengthScale b n a,e/(2*b)) → 4*(parameters b n a e σ w).Δ + (parameters b n a e σ w).N + 24 ≤ σ/100

theorem Admissible.geometryOnly {b n : ℕ} {a e σ : ℝ} (h : Admissible b n a e σ) :
    Admissible b n a e σ True :=
  ⟨h.blocks,h.order,h.tolerance,⟨h.tail.1,trivial⟩,h.large,h.geometry,h.gap⟩

structure Chart (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (n : ℕ)
    (a e σ : ℝ) (w : ℝ × ℝ := (lengthScale (Fintype.card (v973332 dep)) n a,
      e/(2*Fintype.card (v973332 dep)))) where
  depth : ∀ l, 0 < dep l ∧ dep l ≤ n
  sizes : Admissible (Fintype.card (v973332 dep)) n a e σ True w
  prime : σ ^ 3 ≤ p
  Ω : w322504.{0} (w646443 p)
  X : v868193 p Ω (w957165 dep) (σ ^ 2)
  E : (ι → ℤ) → v129527 (w646443 p) dep
  dist : ∃ π, v411299 p dep (w646443 p) π E
  Z : w128386 X.tow207321 (parameters (Fintype.card (v973332 dep)) n a e σ w) (1 / (4 * σ)) E

def EveryChart (Q : ∀ (p : ℕ) [Fact p.Prime] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (n : ℕ)
    (a e σ : ℝ) (w : ℝ × ℝ), Chart p dep n a e σ w → ℝ → w478944 → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (n : ℕ) (a e σ : ℝ)
    {w : ℝ × ℝ} (S : Chart p dep n a e σ w), Q p ι dep n a e σ w S (Fintype.card (v973332 dep)) (parameters (Fintype.card (v973332 dep)) n a e σ w)

def OriginalChart (Q : ∀ (p : ℕ) [Fact p.Prime] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (n : ℕ)
    (a e σ : ℝ), Chart p dep n a e σ → ℝ → w478944 → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (n : ℕ) (a e σ : ℝ)
    (S : Chart p dep n a e σ), Q p ι dep n a e σ S (Fintype.card (v973332 dep)) (parameters (Fintype.card (v973332 dep)) n a e σ)

def Bounds : Prop := ∀ (b n : ℕ) (a e σ : ℝ) (P : w478944) {w : ℝ × ℝ},
  Admissible b n a e σ True w → P = parameters b n a e σ w →
  80 * b ≤ P.Δ ∧ 32 * P.Δ ≤ P.N ∧ b * (P.Δ + 9) ≤ e * P.N ∧ 6 * P.N ≤ σ ∧ 2 * σ ≤ P.A ∧ 0 ≤ P.N ∧
    1000 * b * n ≤ σ ∧ b * (P.R + P.Δ + 2) < σ ^ 3

theorem bounds : Bounds := by
  rintro b n a e σ _ _ h rfl
  exact ⟨le_trans (mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg b))
    h.geometry.1, h.geometry.2⟩

def Gaussian : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (n : ℕ) (a e σ : ℝ) (P : w478944) {w : ℝ × ℝ},
  (∀ l, dep l ≤ n) → Admissible (Fintype.card (v973332 dep)) n a e σ True w → P = parameters (Fintype.card (v973332 dep)) n a e σ w →
  ∃ v : ℝ, 4 * quarter dep n a e w ≤ v ∧
    v ≤ (w733344 (w957165 dep) (σ ^ 2)).real (P.w682062 ∩ {ω | ∀ β, P.Δ + 6 ≤ P.y ω β ∧ P.y ω β < 2 * P.Δ}) ∧
    (w = (lengthScale (Fintype.card (v973332 dep)) n a,e/(2*Fintype.card (v973332 dep))) → ∀ I : Finset (v973332 dep), (w733344 (w957165 dep) (σ ^ 2)).real (P.w682062 ∩ {ω | ∀ β,
      P.y ω β - (if β ∈ I then (⌈P.N⌉₊ : ℝ) else 0) ∈ Set.Icc P.Δ (2 * P.Δ + 6)}) ≤ Real.exp (1/2) * v) ∧
    (w733344 (w957165 dep) (σ ^ 2)).real {ω | ∃ β, P.R ≤ (ω β).2} ≤ 1 / σ
def Movement : Prop := EveryChart fun p _ ι _ _ _ _ _ e _ _ S _ P => S.X.v436134 P ≤ S.X.v129527 P ∧ S.X.v129527 P ≤ S.X.M P ∧
  S.Z.G.v121055 {t | (1 + e) * P.N ≤ w404436 p 1 t} ≤ S.Z.L.lift (S.X.v129527 P) ∧
  S.Z.L.lift (S.X.v129527 P) ≤ S.Z.G.v121055 {t | (1 - e) * P.N ≤ w404436 p 1 t} ∧
  ∀ (ω : ι → ℝ≥0) (γ : ℝ), (∀ l, ω l ≤ 1) → S.Z.L.lift (w185648 S.X.tow207321 P (.c ω γ)) ≤
    S.Z.G.v121055 {t | (γ - e/1000000) * P.N ≤ w404436 p (fun l => ω l) t ∨ (1 - e) * P.N ≤ w404436 p 1 t}
def FirstLift : Prop := EveryChart fun _ _ _ _ _ _ _ _ _ σ _ S b P => ∀ z T (θ : ℝ), T.Nonempty →
  S.Z.v452872 (.t z T θ) ≤ S.Z.L.lift (w185648 S.X.tow207321 P (.t z T θ)) ∧
    w919496.rel (S.Z.L.lift (w185648 S.X.tow207321 P (.t z T θ))) (S.Z.v452872 (.t z T θ)) ≤ (18 / 5 * b + 3 / 4) / σ
def WordLift : Prop := EveryChart fun _ _ ι _ _ _ _ _ _ σ _ S b P => ∀ K : w689164 (w667447 ι (ι → ℤ)), K.v783589 v732368 →
  (S.X.v129527 P ≤ K.eval (w185648 S.X.tow207321 P) ∧ K.eval (w185648 S.X.tow207321 P) ≤ S.X.M P) ∧
  K.eval S.Z.v452872 ≤ S.Z.L.lift (K.eval (w185648 S.X.tow207321 P)) ∧
    w919496.rel (S.Z.L.lift (K.eval (w185648 S.X.tow207321 P))) (K.eval S.Z.v452872) ≤ w756867 K * (5 * b / σ)
def LocalTail : Prop := OriginalChart fun p _ _ _ _ dep _ a _ σ S _ P => ∀ (I : Finset (v973332 dep)), ∀ β ∉ I,
  w553964 (S.Z.G.v121055 {t | ∀ β', w614340 p t β' - (if β' ∈ I then (⌈P.N⌉₊ : ℝ) else 0) ∈ Set.Ico (P.Δ + 3) (2 * P.Δ + 3)} ⊓
           Sub.w884235 (S.Z.ν β ^ (p ^ β.1.2 * ⌈P.N⌉₊)) ⊥) ≤
    Real.exp (-(a - 1/100) ^ 2 / 4) * (w733344 (w957165 dep) (σ ^ 2)).real (P.w682062 ∩ {ω | ∀ β',
      P.y ω β' - (if β' ∈ I then (⌈P.N⌉₊ : ℝ) else 0) ∈ Set.Icc P.Δ (2 * P.Δ + 6)}) +
    (w733344 (w957165 dep) (σ ^ 2)).real {ω | ∃ β', P.R ≤ (ω β').2} + 1 / (2 * σ)
def Chart.retains {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
    {dep : ι → ℕ} {n : ℕ} {a e σ : ℝ} {w : ℝ × ℝ} (S : Chart p dep n a e σ w) (v : ℝ) : Prop :=
  let b := Fintype.card (v973332 dep)
  let P := parameters b n a e σ w
  v - 3 / 2 * b / σ ≤ w553964 (S.Z.box (P.Δ + 3) (2 * P.Δ + 3)) -
    w553964 (S.Z.box (P.Δ + 3) (2 * P.Δ + 3) ⊓ S.Z.kernel ⌈P.N⌉₊)
def Retained : Prop := OriginalChart fun _ _ _ _ _ dep n a e _ S _ _ =>
  TailBudget (Fintype.card (v973332 dep)) a → S.retains (quarter dep n a e)
def Coefficients : Prop := EveryChart fun p _ ι _ _ dep _ _ e _ _ S _ P => ∀ (r : ℝ) (cuts : List (Finset ι × ℝ)) (ρ : S.Z.w507421 ⌈P.N⌉₊) z
  (K : w689164 (w667447 ι (ι → ℤ))) (U : S.Z.N.Sub Unit), K.v783589 v732368 → w240864 p dep (w646443 p) 1 ((1 - e) * P.N) ≤
    w451021 p dep P.N ((1 - e) * P.N) (K.map (loosen dep e) ⊓ jets z r e cuts) →
  U ≤ S.Z.G.v121055 {t | w404436 p 1 t ≤ r * e * P.N} →
  (∀ d ∈ cuts, U ≤ S.Z.G.v121055 {t | w404436 p (w502878 d.1) t ≤ d.2 * e * P.N}) →
  U.v945542 (S.Z.ϱ (S.E z)) ≤ K.eval S.Z.v452872 →
  ∀ a : v174850 dep, w935783 p 1 a < (1 - e) * P.N → U.v945542 (ρ.π a) = ⊥
def Upper : Prop := EveryChart fun p _ _ _ _ dep _ _ e σ _ S b P => ∀ z w ws T T' (x x' : ℝ), T.Nonempty → T ⊆ T' →
  (∀ F ∈ w240864 p dep (w646443 p) 1 ((1 + e) * P.N), (∀ v ∈ w :: ws, F ∈ w084218 dep (w646443 p) (w664217 p (w646443 p) v) (w502878 T) (x * P.N)) →
    ev (w646443 p) dep (w664217 p (w646443 p) z) F = 0) →
  w919496.rel (w185648 S.X.tow207321 P (.t z T' x')) ((w213154 w ws T (x + x' + gap dep e T T')).eval (w185648 S.X.tow207321 P)) ≤ 5 * b / σ
def Lower : Prop := EveryChart fun p _ ι _ _ dep _ _ e σ _ S b P => ∀ v, S.retains v → ∀ z T (x : ℝ) (K : w689164 (w667447 ι (ι → ℤ))),
  T.Nonempty → e ≤ x → K.v783589 v732368 → w240864 p dep (w646443 p) 1 ((1 - e) * P.N) ≤
    w451021 p dep P.N ((1 - e) * P.N) (K.map (loosen dep e) ⊓ .atom (.t z Finset.univ (2 * e))) →
  v - (w756867 K + 1) * (5 * b / σ) ≤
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
  Coefficients → Lower

end ErdosWoods.Three.Volume.Two
