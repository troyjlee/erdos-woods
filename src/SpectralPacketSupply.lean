import SpectralAllocation
import OrdersRouting

/-!
# All mixed copies receive every order in the integral row filtration
-/

set_option autoImplicit false
noncomputable section
namespace ErdosWoods.Comparison.Orders.Radicals
open NumberField Finset Real OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Jets hiding Slot
open OAI.NumberTheory.Transcendence.Arith
open ErdosWoods.Comparison.Four.Spectral
open ErdosWoods.Comparison.Orders.Symmetric (Pairing Rows rho rho_map)
open Selected Relative Descent Discount
open scoped Classical
variable {y : ℕ} {j : Row} {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
  (r : Radicals (Row.ratio y j).value E) (v : FinPlace E) {s : Size} (A F : Layout s)
  (t : A.Piece → ℕ) (n : ℕ)
open ErdosWoods.Comparison.Orders.Symmetric (J rank)
open Filtration Filtration.Clip
open Filter
open scoped Topology
variable {L H N m K d Z C : ℕ} {f : ℕ → ℝ} {B : Finset ℕ}

variable {A t} {p : ℕ}
namespace Settings
variable (V : Settings A t m K d Z C)
namespace Presentation
variable {V r F n}
variable (P : V.Presentation r F (frequencyCost F) n p)
  {S : Finset ℕ} {Q : ∀ v : FinPlace E, Prism v.resPrime E}
  {cuts : FinPlace E → Finset ℝ}
  {Y : ∀ v : FinPlace E, Haar.Division (Haar.base v.resPrime) (cuts v)}
  {a b : ℝ} (R : V.Split r F S Q Y a b)

open Cone WindowPrice Cascade
open ErdosWoods.Comparison.Orders.Tree (Direction Raw Circuit Pitch)
variable {α b₀ J X : Type} [Fintype α] [Fintype b₀] [Fintype J]
  {A₀ : Env X} {η κ ε T : ℝ}
abbrev Dimensions := Index.degree P.plan.process.grade (2*m)

variable (M : Machine E A₀ J P.Packets P.Dimensions)
  {q : Direction η R.shape M.cut.J}
  (z : α → P.Packets → Raw E b₀ A₀ q)
  (G : α → P.Packets → Circuit E b₀ A₀ q)
  (hk : 0 < κ) (he : 0 ≤ ε)

def current (T : ℝ) :=
  ∑ a, ∑ i, (z a i).solo (Radicals.Active.tag (P.allocation R i) hk he) T

omit [Fintype J] in
theorem current_pure : (P.current R M z hk he T).Pure := by
  simp only [current,Test.Pure,Test.all_sum]
  exact fun a _ i _ => Radicals.Active.pure _ (z a i) hk he T

variable [Finite X] [Nonempty X]

theorem served {b' : P.plan.In → ℝ} (Z : P.Rigged b')
    (h : Pitch η) (hp : 2*R.shape.height*η ≤ ε)
    (hu : ∀ j, 0 ≤ M.d j + M.U) (ht : ∀ j, 3^R.shape.height * (M.d j+M.U) ≤ T)
    (hz : ∀ a i, ∃ O, (z a i).Uses O (G a i))
    (hb : ∀ a i, (G a i).background T ≤ M.T)
    (hm : P.current R M z hk he T ≤ M.T)
    (L : J → α → b₀ → 𝓞 E)
    (hf : ∀ j i, M.original Z.Y j i = ∑ a, ∑ k, L j a k • (G a i).out k)
    (x : Board E F) : M.Served Z.Y hk x.1⁻¹ x.2.val (P.loadAt x) := by
  intro j i l hl
  rw [hf]
  refine Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun k _ =>
    Submodule.smul_mem _ _ ?_
  obtain ⟨O,ho⟩ := hz a i
  apply Radicals.Active.delivers (P.allocation R i) (z a i) hk he (P.allocation_small R i)
    ho h hp (hu j) (ht j) (hb a i) _ x (hl.trans_eq (P.allocated R x i).symm) k
  let marks := fun a i => (z a i).solo (Radicals.Active.tag (P.allocation R i) hk he) T
  exact (single_le_sum (f:=marks a) (fun _ _ => zero_le) (mem_univ i)).trans
    ((single_le_sum (f:=fun a => ∑ i, marks a i) (fun _ _ => zero_le) (mem_univ a)).trans hm)

#print axioms served

end Presentation
end Settings
end ErdosWoods.Comparison.Orders.Radicals
