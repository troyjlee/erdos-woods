import SpectralDigitsEnergy
import OrdersStarting

/-!
# Source coordinates for both the prepared gates and the mean-square estimate
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Tree.Residue.Family
open NumberField Module IsDedekindDomain OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Width
open Cone Circuit WindowPrice Rig Real
open scoped Classical Matrix BigOperators
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {a b d m n D : ℕ}
  {L : Low K D} {s : Tree.Shape} {ι : Type} [Fintype ι] (β : Basis ι ℤ (𝓞 K))
  (R : Rig L v) (F : Family v D b d s m) (ha : 0 < a)
  {B C c ε η Y : ℝ} {I : Cone.Sector} {q : Direction η s I}
  {X : Type} {A : Env X}
abbrev SourceLetters := Circuit.Letters (R.deck (F.widths a ha) m) s

variable {p : X → F.SourceLetters R ha} (hp : A.Local (alphabet (R.deck (F.widths a ha) m) q) p)

def sourceVector : Raw K (Fin b) A q where
  val j i x := F.signal β R a ha j (fun v => p x v j) i
  typed j i := by
    intro x y h
    have e : (fun v => p x v j) = (fun v => p y v j) := funext fun v => (hp h) v j le_rfl
    exact congrArg (fun w => F.signal β R a ha j w i) e

theorem source_energy [Fintype X] (l : s.Leaf) (hu : UniformMap p) (hm : s.height ≤ m)
    (hC : 0 ≤ C) (hg : F.Good (ModO.repConstant β + 2*C) B ε)
    (z : Raw K (Fin b) A q) (hn : 0 < n)
    (h : ∀ x i (σ : K →+* ℂ),
      ‖σ (z.val l i x:K) - (n:ℂ)*σ ((F.sourceVector β R ha hp).val l i x:K)‖ ≤
        2 * ((n:ℝ)-1) * C)
    (hY : s.share l * width (v:=v) (m:=m) (D:=D) a + sphereTerm K + ε + log n ≤ Y) :
    Radicals.Active.Energy l z Y := by
  let := Fintype.ofFinite (F.Letters R a ha l)
  have hc := (UniformMap.column
    (fun v (j : s.Leaf) => (R.deck (F.widths a ha) m).digits v j) l).comp hu
  exact Radicals.Active.after_digits z l (F.signal β R a ha l) hc hn hC h
    (F.energy β R a ha l hm (by positivity) hg) hY

#print axioms source_energy
end ErdosWoods.Comparison.Orders.Tree.Residue.Family
