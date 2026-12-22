import SpectralSourceEnergy
import OrdersDrift

/-!
# Connect digit control and the prepared circuit to the same raw signal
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

variable {p : X → F.SourceLetters R ha} (hp : A.Local (alphabet (R.deck (F.widths a ha) m) q) p)

def margin (β : Basis ι ℤ (𝓞 K)) := ModO.repConstant β +
  2 * (finrank ℚ K * ModO.repConstant β)

theorem margin_nonneg : 0 ≤ margin β := by
  have := ModO.repConstant_nonneg β
  unfold margin
  positivity

theorem drift_energy [Fintype X] (l : s.Leaf) (hu : UniformMap p) (hm : s.height ≤ m)
    (hg : F.Good (margin β) B ε) (z : Raw K (Fin b) A q) (hn : 0 < n)
    (h : ∀ x i, Drift β n ((F.sourceVector β R ha hp).val l i x) (z.val l i x))
    (hY : s.share l * width (v:=v) (m:=m) (D:=D) a + sphereTerm K + ε + log n ≤ Y) :
    Radicals.Active.Energy l z Y :=
  F.source_energy β R ha hp l hu hm
    (mul_nonneg (Nat.cast_nonneg _) (ModO.repConstant_nonneg β)) hg z hn h hY

variable {Z : Type} [Finite Z] [Nonempty Z] {H : Env Z}
    {f : X → F.SourceLetters R ha × Z}
    {G : Circuit K (Fin b) ((alphabet (R.deck (F.widths a ha) m) q).prod H) q}
    {h₀ h₁ h₂ : ℝ}

theorem source_uses (hf : A.Local ((alphabet (R.deck (F.widths a ha) m) q).prod H) f)
    (hg : F.Good B C ε) (hc : Converts β c)
    (ht : G.Prepared (F.code β R a ha hg hc).data β (Digit.twist R.δ) h₀ h₁ h₂) :
    (F.sourceVector β R ha (Env.local_fst.comp hf)).Uses (fun j i k => (F.matrix j).M i k)
      (G.pull hf) := by
  intro j i
  funext x
  simp only [terminal_pull,Function.comp_apply,ht.terminals,Code.data,code,image,sourceVector,Raw.inputs,Finset.sum_apply,Pi.smul_apply,
    smul_eq_mul,Matrix.mulVec,dotProduct,Function.comp_apply]

#print axioms drift_energy
#print axioms source_uses
end ErdosWoods.Comparison.Orders.Tree.Residue.Family
