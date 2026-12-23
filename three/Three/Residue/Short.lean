import Three.Residue.Precision
import P.M78262

/-!
# The initial short interval

Specialize the Project 11 internal interfaces (P.M78262) to two levels.
The precision is δ, the amplification is 4096 δ⁻² and the error entering
the tower induction is δ¹²/(10²⁴t). The logarithmic height budget is λ⁵t⁹⁴.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Three.Residue
open w439130 w357961 w357961.w080701 w903466
open w439130.w181769 (v080436 v594492 v066965 w485201 v739766)
open scoped NNReal BigOperators
open w439130.E.w999802

variable [v080436] {A : v746865} (d : v622112 A)

def rho (s : Sc) : ℝ≥0 := (16 * (accuracy s)⁻¹ ^ 2).toNNReal
def shadow (s : Sc) : ℝ := v066965 s + 2 / rho s
def boost (s : Sc) : ℝ := 4096 * (accuracy s)⁻¹ ^ 2
def slender (s : Sc) : ℝ := accuracy s ^ 12 / (10^24 * v594492 s)
def depth (s : Sc) : ℝ := slender s * s.lam / v594492 s
def fund (s : Sc) : ℝ := s.lam ^ 5 * v594492 s ^ 94

structure Towers {s : Sc} (𝒮 : w181769.w889322 A 2 10 s) where
  D : ∀ p, v873289 (𝒮 p).W
  low : ∀ p, w057328 (D p) (v066965 s) s.w900349
  high : ∀ p, w057328 (D p) (shadow s) s.w900349
  link : ∀ p j, (𝒮 p).T.G j = ((low p).G j).up 2
variable {s : Sc} {𝒮 : w181769.w889322 A 2 10 s} (T : Towers 𝒮)
structure At (c : v887503 2 (size 2 s)) (I : Finset v642603) (u : A.M.F) (uo : ∀ p, (𝒮 p).W.M.F) (R B ς e δ : ℝ) : Prop where
  rat : IsRat d u R B
  mem : ∀ i < 2, c.name i ∈ I
  fix : ∀ p, v050344 (w886509 I) (uo p)
  good : w953472 ς fun p => dist (A.w420401 p.1 u) ((𝒮 p).v133105 (uo p)) ≤ e ∧ w652623 (T.low p) c I δ (uo p)
def Lifted (k j : ℕ) : Prop := ∃ y : ∀ p, w583508 (𝒮 p).W j, (∀ p, Eqv (y p)) ∧
  (w953472 (9 * boost s ^ k * slender s) fun p =>
    w838105 (boost s ^ k * √(v594492 s * slender s) * s.lam) (fun E => s.w900349 • (T.low p).G j E) (y p) ∧
    w838105 (boost s ^ k * √(v594492 s * slender s) * s.lam) (y p) (fun E => s.w900349 • v645221 (T.high p) (j - k) j E) ∧
    ∀ E, w369767 E → w225675 (w962033 (y p E)) ≤ 2 * (boost s ^ k * slender s * s.lam)) ∧
  ∀ V, w323743 s 2 10 V → (∀ ω, |(V ω : ℝ)| ≤ s.v115716 2 10 (2 * 2 + 50 - k)) →
    ∃ u, IsRat d u (6 * boost s ^ k * s.lam * v594492 s ^ 2) (3 * boost s ^ k * fund s) ∧
      w181769.w076961 𝒮 (9 * boost s ^ k * slender s) (boost s ^ k * slender s * s.lam) u (fun p => (y p).up 2) V

end ErdosWoods.Three.Residue
