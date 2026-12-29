import Three.Residue.Precision
import P.M78262
import Three.Residue.Quiet

/-!
# The initial short interval

Specialize the Project 11 internal interfaces (P.M78262) to two levels.
Each diagonal row chooses its own upper tower. The precision is δ for
that row and the amplification is 65 δ⁻². The error relative to the low tower uses a factor 5/4, and the
upper estimate uses 5/2. Both towers use the
same coarser seed precision based on the final row. The logarithmic height budget is `3 * credit s`.
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Three.Residue
open w439130 w357961 w357961.w080701 w903466
open w439130.w181769 (v080436 v594492 v066965 w485201 v739766)
open scoped NNReal BigOperators
open w439130.E.w999802

variable [v080436] {A : v746865} (d : v622112 A)

def slender (s : Sc) : ℝ := (4/3 * v594492 s ^ 20)⁻¹
def depth (s : Sc) : ℝ := slender s * s.lam / 6
/-- After each shear the signal error grows more slowly than the two
comparison errors. Allocate the spare factors at the earlier stages. -/
def signal (k : ℕ) : ℝ := if k = 0 then 3 else if k = 1 then 7/4 else 1

theorem signal_bounds (k : ℕ) : 1 ≤ signal k ∧ signal k ≤ 3 := by
  unfold signal
  split_ifs <;> norm_num

theorem signal_step (k : ℕ) : 7 * signal k + 3/5 ≤ 13 * signal (k+1) := by
  unfold signal
  split_ifs <;> first | omega | norm_num
  all_goals omega

def fund (s : Sc) : ℝ := 3 * credit s

/-- The high tower is private to the row being approximated. Its low
tower agrees exactly with the given scale, independently of the row. -/
class TowerRow where
  index : ℕ

variable [row : TowerRow]

def target (s : Sc) : ℝ := initialAcc s row.index
def rho (s : Sc) : ℝ≥0 := (5 * (target s)⁻¹ ^ 2).toNNReal
def shadow (s : Sc) : ℝ := v066965 s + 2 / rho s
def boost (s : Sc) : ℝ := 65 * (target s)⁻¹ ^ 2

/-- Only a factor of ten times the interpolation order is needed for
the size and degree of a lift. Angular errors use the larger boost. -/
def price (s : Sc) : ℝ := 50 * (target s)⁻¹ ^ 2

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
def Lifted (k j : ℕ) : Prop := ∃ y : ∀ p, w583508 (𝒮 p).W j, (∀ p, Eqv (y p)) ∧ (∀ p, Quiet s.J (y p)) ∧
  (w953472 (9 * boost s ^ k * slender s) fun p =>
    w838105 (5/4 * (boost s ^ k * slender s * s.lam)) (fun E => s.w900349 • (T.low p).G j E) (y p) ∧
    w838105 (5/2 * (boost s ^ k * slender s * s.lam)) (y p) (fun E => s.w900349 • v645221 (T.high p) (j - k) j E) ∧
    ∀ E, w369767 E → w225675 (w962033 (y p E)) ≤ signal k * (boost s ^ k * slender s * s.lam)) ∧
  ∀ V, w323743 s 2 10 V → (∀ ω, |(V ω : ℝ)| ≤ s.v115716 2 10 (2 * 2 + 50 - k)) →
    ∃ u, IsRat d u (6 * price s ^ k * s.lam * v594492 s ^ 2) (3 * price s ^ k * fund s) ∧
      w181769.w076961 𝒮 (9 * boost s ^ k * slender s) (signal k * (boost s ^ k * slender s * s.lam)) u (fun p => (y p).up 2) V

end ErdosWoods.Three.Residue
