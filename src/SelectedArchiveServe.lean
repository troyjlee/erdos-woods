import SelectedArchiveRotate
import SpectralPacketSupply

/-! # Serving every prescribed position independently of the rotation -/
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
namespace Active
open ErdosWoods.Comparison.Orders.Tree Cone WindowPrice
variable {F} {L : Shape} (U : L.Leaf → Board E F → ℕ)
    {X β : Type} [Fintype β] {A₁ : Env X} {η : ℝ} {I : Sector} {q : Direction η L I}
    (z : Raw E β A₁ q) {κ e u t₀ : ℝ} (hk : 0 < κ) (he : 0 ≤ e)
    [Finite X] [Nonempty X] {T : Test E A₁} {C₀ : Circuit E β A₁ q}
    {M : L.Leaf → β → β → 𝓞 E}

omit [IsGalois ℚ E] in
theorem delivers_rotate (σ : Gal(E/ℚ)) (hu : ∀ l x, U l x ≤ 1) (hz : z.Uses M C₀) (h : Pitch η)
    (hp : 2*L.height*η ≤ e) (hd : 0 ≤ u) (ht : 3^L.height * u ≤ t₀)
    (hb : C₀.background t₀ ≤ T) (hm : (z.rotate σ).solo (tag U hk he) t₀ ≤ T)
    (x : Board E F) {n : ℕ} (hn : n ≤ ∑ l, U l x) (k : β) :
    σ⁻¹ • C₀.out k ∈ deliveries T I κ x.1⁻¹ (x.2.val.scale κ hk) n u := by
  apply hz.turned σ (B:=leaves U x) h hk hd ht hb _ (hn.trans_eq (card_leaves U hu x).symm)
  intro l hl
  refine ⟨_,?_,(line_le U (z.rotate σ) hk he (mem_filter.mp hl).2 t₀).trans hm⟩
  exact h.path_sub _ _ he (le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (L.depth_le l)) (by norm_num)) h.pos.le) hp)


end Active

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


variable (M : Machine E A₀ J P.Packets P.Dimensions)
  {q : Direction η R.shape M.cut.J}
  (z : α → P.Packets → Raw E b₀ A₀ q)
  (G : α → P.Packets → Circuit E b₀ A₀ q)
  (hk : 0 < κ) (he : 0 ≤ ε)

variable [Finite X] [Nonempty X]

theorem served_rotate (σ : Gal(E/ℚ)) {b' : P.plan.In → ℝ} (Z : P.Rigged b')
    (h : Pitch η) (hp : 2*R.shape.height*η ≤ ε)
    (hu : ∀ j, 0 ≤ M.d j + M.U) (ht : ∀ j, 3^R.shape.height * (M.d j+M.U) ≤ T)
    (hz : ∀ a i, ∃ O, (z a i).Uses O (G a i))
    (hb : ∀ a i, (G a i).background T ≤ M.T)
    (hm : P.current R M (fun a i => (z a i).rotate σ) hk he T ≤ M.T)
    (L : J → α → b₀ → 𝓞 E)
    (hf : ∀ j i, M.original Z.Y j i = ∑ a, ∑ k, L j a k • (σ⁻¹ • (G a i).out k))
    (x : Board E F) : M.Served Z.Y hk x.1⁻¹ x.2.val (P.loadAt x) := by
  intro j i l hl
  rw [hf]
  refine Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun k _ =>
    Submodule.smul_mem _ _ ?_
  obtain ⟨O,ho⟩ := hz a i
  apply Radicals.Active.delivers_rotate (P.allocation R i) (z a i) hk he σ (P.allocation_small R i)
    ho h hp (hu j) (ht j) (hb a i) _ x (hl.trans_eq (P.allocated R x i).symm) k
  let marks := fun a i => ((z a i).rotate σ).solo (Radicals.Active.tag (P.allocation R i) hk he) T
  exact (single_le_sum (f:=marks a) (fun _ _ => zero_le) (mem_univ i)).trans
    ((single_le_sum (f:=fun a => ∑ i, marks a i) (fun _ _ => zero_le) (mem_univ a)).trans hm)

#print axioms served_rotate

end Presentation
end Settings
end ErdosWoods.Comparison.Orders.Radicals
