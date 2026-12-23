import Three.Residue.FlatThin
import P.M74285

/-! # Exact versions of the splitting and translation bounds of P.M74285 -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace ErdosWoods.Three.Residue
open w439130 w439130.E.w999802 w357961 w357961.w080701 w357961.w080701.w849039 w903466
open scoped NNReal BigOperators

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p} {j : ℕ}

structure ExactSplit (l θ R : ℝ≥0) (t : ℝ) (x : w583508 W (j + 1)) (x' : w583508 W j) (q : w583508 W (j + 1)) : Prop where
  w228972 : w762319 x ∧ w762319 x' ∧ w762319 q
  le : Le x (w851296 W) ∧ Le x' (w851296 W) ∧ Le q fun E => R • w851296 W E
  split : ∀ {Δ : Type} A₁ A₂ (Z : w131897 → Δ) (c : Fin 3 → W.M.F), w369767 (v908891 A₁ A₂) → Indep (v908891 A₁ A₂) Z → (∀ v, v050344 Z (c v)) →
    dist (w136360 θ fun v => (l • x (v642264 A₁ A₂ (w074350 v)) ⊞₂ l • x'.up (j + 1) A₂) ⊞₂ c v)
      ((q (v642264 A₁ A₂ 6) ⊞₂ R • x'.up (j + 1) A₂) ⊞₂ w136360 θ c) ^ 2 ≤ 0

def ExactHigh : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p} [W.IsDense] {n j : ℕ} {l ρ : ℝ≥0}
  {t J η : ℝ} {D : v873289 W} (L : w057328 D η l), w626514 p n l (w938979 η l) (w999028 η l) t J → w080701.w478944 p η l → j < n →
  1 ≤ ρ → ExactSplit l (w938979 η l) (w999028 η l) t (w419586 (L.G j)) (L.G j) (L.q j) ∧
    w762319 (v551651 W l fun E => ρ • L.q j E) ∧ Le (v551651 W l fun E => ρ • L.q j E) fun E => l • L.G (j + 1) E

def ExactLow : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p} [W.IsDense] {n j : ℕ} {l ρ : ℝ≥0}
  {t J η η' : ℝ} {D : v873289 W} (L : w057328 D η' l), w626514 p n l (w938979 η l) (w999028 η l) t J → w080701.w478944 p η l →
  w080701.w478944 p η' l → 1 ≤ ρ → η = η' + 2 / ρ → j < n →
  ∃ q, ExactSplit l (w938979 η l) (w999028 η l) t (L.G (j + 1)) (L.G j) q ∧ Le (fun E => l • L.G (j + 1) E) fun E => ρ • q E

def ExactPre : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p} [W.IsDense] {j : ℕ} {l θ R : ℝ≥0} {t : ℝ}
  {x q : w583508 W (j + 1)} {x' : w583508 W j}, 7 ≤ p → θ + R = 3 * l → ExactSplit l θ R t x x' q →
  ExactSplit l θ R t (w419586 x) (w419586 x') (pre R q)

def ExactSteps : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p} [W.IsDense] {n i j : ℕ} {l ρ : ℝ≥0}
  {t J η : ℝ} {D : v873289 W} (L : w057328 D η l), w626514 p n l (w938979 η l) (w999028 η l) t J → w080701.w478944 p η l → 1 ≤ ρ →
  i ≤ j → j < n → ∃ q, ExactSplit l (w938979 η l) (w999028 η l) t (v645221 L (i + 1) (j + 1)) (v645221 L i j) q ∧
    w762319 (v551651 W l fun E => ρ • q E) ∧ Le (v551651 W l fun E => ρ • q E) fun E => l • v645221 L i (j + 1) E

def ExactMove : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p} [W.IsDense] {j : ℕ} {l θ R : ℝ≥0} {t d : ℝ}
  {x y q y₄ : w583508 W (j + 1)} {x' y' : w583508 W j}, 7 ≤ p → ExactSplit l θ R t x x' q → Eqv y → Eqv y' → w122050 θ y y' y₄ →
  (w838105 d (fun E => l • x E) y → w838105 d (fun E => l • x' E) y' → w838105 (6 * d) q y₄) ∧
  (w838105 d y (fun E => l • x E) → w838105 d y' (fun E => l • x' E) → w838105 (6 * d) y₄ q)

def ExactSource : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p} [W.IsDense] {n j Q : ℕ} [NeZero Q] {Δ : Type}
  {l θ R : ℝ≥0} {t J m d : ℝ} {Z : w131897 → Δ} {x : Δ → ZMod Q} {a : W.M.F} {Y q : w583508 W j}, w626514 p n l θ R t J →
  j ≤ n → v214822 Z x a j m J → w462865 Z x a l Y → w762319 q →
  w762319 (v551651 W l q) → w573637 Z x a q m J d →
  w838105 (d + 1) Y (v551651 W l q)

end ErdosWoods.Three.Residue
