import OrdersPowerCells

/-! # Summation of the leaf costs in the unrotated history -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace ErdosWoods.Comparison.Orders.Tree.Tiling.Palette
open ErdosWoods.Comparison.Four.Spectral (Size)
open Real Finset NumberField Module
open OAI.NumberTheory.Beal Cone Sweep
open scoped Classical BigOperators

variable {w₀ : Size} {F₀ : Discount.Layout w₀} {K : Type} [Field K] [NumberField K]
    {s : Shape} {k : ℕ} {A : Pattern K s k F₀.Piece}
    {α : Type} [Fintype α] [DecidableEq α] {P : Nat.Primes}
    {symbol : α → Fin (k+1)} {penalty : α → ℝ} {H B : ℝ}

variable {n c h : ℕ} {a : Fin n} {pick : Fin n → Fin c}
    {row : Fin n → α} {d : Fin c}

namespace Instructions
variable (D : Instructions F₀.mesh A P symbol penalty H B n c)
    (h : ℕ) (p : Fin n) (b : Fin c) (F : Face F₀.mesh A P symbol penalty H B)
variable {w z : ℝ} {ℓ : ℕ}

open Schedule OAI.NumberTheory.Transcendence.Arith
variable {q : ℕ} {δ : ℝ} (V : Palette q F₀.mesh A δ)
    {d : Type} [Fintype d] (β : Basis d ℤ (𝓞 K))

open OAI.NumberTheory.Beal.Cone WindowPrice ProbeCalculus Discount Filter
open Sweep.Bands
variable {η : ℝ} {I : Sector} {dir : Direction η s I}
    {m : Type} [Fintype m] [Nonempty m]
    (A₀ : Method β m s) (x : (Fin n → α) → Source K m dir)

variable {R : Type} [Fintype R] (r : R → α)
  {ε : ℝ} (hh : 0 ≤ ε) {U g : ℝ} (Z : V.Display n c U g)
open ErdosWoods.Comparison.Orders.Tree.Archive

open ErdosWoods.Comparison.Orders.Radicals
variable (J : R → s.Leaf → Board K F₀ → ℕ)
  (ρ : Gal(K/ℚ)) (t : ℝ)



omit [Fintype α] [DecidableEq α] in
theorem remembers (row : Fin n → α) (h : ℕ) (a : Fin n) (x : V.Address c) :
    (V.history β (timeline symbol pick h row)).Has () (a,x) ↔
      a ∈ active n h ∧ V.Present a (pick a) (symbol (row a)) β (a,x) := by
  rw [V.history_iff]
  constructor
  · rintro ⟨u,hu,P,hp,hx⟩
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hu
    have eq : a = j := V.within _ _ _ β hp hx
    subst j
    exact ⟨mem_active.mpr (mem_levels.mp hj),P,hp,hx⟩
  · exact fun h => ⟨_,scheduled h.1,h.2⟩

include b in
omit [Fintype R] in
theorem layer_sum (i : slices p α × R) (l : s.Leaf) :
    D.elapsed p V β i.1 l + marked F₀.mesh A l (symbol (r i.2)) =
      ∑ a ∈ active n (p.val+1), layerWidth V (symbol (insertAt p r i a)) l := by
  have hc : ∑ z ∈ current p b V (symbol (r i.2)), spanAt V l z =
      marked F₀.mesh A l (symbol (r i.2)) := by
    rw [←sum_cells]
    rw [sum_eq_single l]
    · simp only [spanAt,scheme,core,Sum.elim_inl,ite_true,marked,Mesh.payment]
    · exact fun a _ ha => sum_eq_zero fun _ _ => sum_eq_zero fun _ _ => by
        simp [spanAt,scheme,core,ha]
    · simp
  rw [←hc]
  change (∑ z ∈ D.pastCells p V β i.1, spanAt V l z) + _ = _
  rw [←sum_union (D.disjoint_cells p b V β i.1 _)]
  conv_lhs =>
    rw [←show univ.filter (fun z => z ∈ D.pastCells p V β i.1 ∪ current p b V
      (symbol (r i.2))) = D.pastCells p V β i.1 ∪ current p b V (symbol (r i.2)) by ext;simp, sum_filter,Fintype.sum_prod_type]
  conv_rhs => rw [active,sum_filter]
  refine sum_congr rfl fun a _ => ?_
  have hax (x : V.Address c) := (D.earlier_history p b V β r i (a,x)).symm
  simp_rw [D.itinerary_eq, remembers,mem_active,mem_union] at hax
  by_cases ha : a.val < p.val+1
  · rw [ite_eq_left ha,←present_amount a (Function.update D.pick p b a) V β]
    refine sum_congr rfl fun x _ => ?_
    apply if_congr _ rfl rfl
    rw [mem_union]
    exact (hax x).trans (and_iff_right ha)
  · rw [ite_eq_right ha]
    refine sum_eq_zero fun x _ => ?_
    apply ite_eq_right
    rw [mem_union]
    exact fun hx => ha ((hax x).mp hx).1

#print axioms layer_sum
end Instructions
end ErdosWoods.Comparison.Orders.Tree.Tiling.Palette
