import OrdersSweepDemand

/-! # The full credit of a prescribed stage demand -/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Tree.Tiling
open Real Finset OAI.NumberTheory.Beal
open scoped Classical

variable {ε δ L C t w x y : ℝ} {F : Finset Band}


variable {ι J : Type} [Fintype ι]
    {M : Mesh ι} {U : Finset ι} {Z : J → Band} {W : Finset J}

open NumberField Module
open OAI.NumberTheory.Transcendence.Arith
variable {K : Type} [Field K] [NumberField K] {D q k : ℕ}
  {P : Fin (k+1) → Finset ι} {r : Fin (k+1) → ℝ}



variable {s : Shape}


namespace Palette
variable {A : Pattern K s k ι} (V : Palette D M A δ)

variable {n c : ℕ}
variable {H g : ℝ}

open Schedule Width


open Sweep

open Cone WindowPrice Discount
variable {U₀ : Finset (Fin n)} {pick : Fin n → Fin c}
    {η : ℝ} {I : Sector} {dir : Direction η s I} {α m : Type} [Fintype α] [Fintype m]
    {X : Type} [Fintype X] [Nonempty X] {E : Env X}
    {d : Type} [Fintype d] {β : Basis d ℤ (𝓞 K)}
    {xx : α → Raw K m E dir} {p : α → Track n c k}
    {hh : 0 ≤ ε} {bb : V.Clear H}
    {S : Test K E} {Z : V.Display n c H g} {u : ℝ}
    {sym : α → Fin n → Fin (k+1)}
    {cost : Fin n → ι → Gal(K/ℚ) → α → ℕ}

def totalWidth := ∑ j, V.width j

def weight (M : Mesh ι) (cost : Fin n → ι → Gal(K/ℚ) → α → ℕ) (a : Fin n) (i : α) :=
  ∑ z, ∑ l, (M.band z).len * cost a z l i

theorem item_width : ∑ y, (V.band y).len = V.totalWidth := by
  simp only [Item,totalWidth,width,Fintype.sum_sigma,Fintype.sum_sum_type]
  refine sum_congr rfl fun j _ => sum_congr rfl fun l _ => ?_
  exact congrArg (· + (V.tape j l).size) M.length

variable {V}
omit [Fintype α] in
theorem fixed_credit (h : V.Clear H) (i : α) :
    (Z.folded h).Credit (fun z l => V.demand U₀ pick cost z l i) =
      ∑ a ∈ U₀, (weight M cost a i + V.totalWidth) := by
  simp only [Bands.Credit,Z.spot_length,Spot,Fintype.sum_prod_type,
    Fintype.sum_sum_type]
  conv_rhs => rw [←show univ.filter (fun a => a ∈ U₀) = U₀ by simp,sum_filter]
  refine sum_congr rfl fun a _ => ?_
  by_cases ha : a ∈ U₀
  · simp only [demand,pieceAt,ha,ite_true,Sum.elim_inl,Sum.elim_inr]
    congr 1
    · rw [sum_eq_single_of_mem (pick a) (mem_univ _)]
      · simp only [ite_true,weight]
      · intro b _ hb
        simp [Ne.symm hb]
    · rw [←V.item_width]
      exact sum_congr rfl fun z _ => by simp
  · simp [demand,ha]

omit [Fintype α] in
theorem load_weight (a : Fin n) (i : α) :
    weight M (load A sym) a i = ∑ j, marked M A j (sym i a) := by
  simp only [weight,load,markedLeaves,←sum_boole,marked,Mesh.payment,
    Finset.mul_sum]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun l _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  simp only [mul_ite,mul_one,mul_zero,←sum_filter]
  simp

#print axioms fixed_credit
#print axioms load_weight
end Palette
end ErdosWoods.Comparison.Orders.Tree.Tiling
