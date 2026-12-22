import OrdersTrainArray

/-! # A uniform allowance for shadow losses, including the initial packet -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

namespace ErdosWoods.Comparison.Orders.Tree.Residue
open NumberField Module IsDedekindDomain OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Width
open scoped Classical Matrix
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {a b d m n D : ℕ}
  {L : Low K D} {s : Tree.Shape}
variable {ι : Type} [Fintype ι] (β : Basis ι ℤ (𝓞 K))
open Real (exp log)
open scoped BigOperators
variable {B C ε : ℝ}
open Rig
namespace Family

variable (R : Rig L v) (F : Family v D b d s m) (a : ℕ) (ha : 0 < a)
variable {t : ℝ}
open Circuit WindowPrice ProbeCalculus Cone
variable {η c ℓ : ℝ} {I : Cone.Sector} {q : Direction η s I}
  {Y : Type} [Finite Y] [Nonempty Y] {A : Env Y}
open Tiling Filter
variable {ρ δ e t' H M : ℝ} {k z c' : ℕ} {ι' : Type} [Fintype ι']
  {mesh : Mesh ι'} {A' : Pattern K s k ι'}
  (V : Palette D mesh A' δ) (p : Palette.Track z c' k)
  (hℓ : 0 ≤ ℓ)

open Schedule
variable {χ : Type} {J J' : Steps K D s χ}


open Tiling.Palette
variable {α : Type} {u : (Fin z → α) → ℕ} (hu : ∀ i, 0 < u i)
  {w r N : ℝ} {penalty : α → ℝ} {V}

variable {W : ℝ} [IsGalois ℚ K] (q : Direction η s I)
  (hf : F.Good B C ε) (hC : 0 ≤ C) (hc : Converts β c)
  (hc' : 0 ≤ c) (hm : s.height ≤ m) (hd : 0 ≤ δ)
  (hρ : 0 < ρ)
  (hp : ∀ l : Palette.Track z c' k, l.legal →
    (l.length:ℝ)*(V.clock.level (Fin.last k) + mesh.high + k*δ) ≤ W)
  (htail : ∀ i, tailCost (m:=m) (s:=s) (b:=b) β R (u i) C c ℓ W N ≤ ρ)
include hf hC hc hc' hm hd hρ hp htail

theorem small_array (hN : 0 ≤ N) :
    Instructions.SmallSteps (c:=c') V β (F.compiler β R hℓ) (F.array β R hu q)
      N (2*Fintype.card (V.Index z c')*ρ) :=
  fun i l y h =>
    F.debit_array β R _ hℓ hu q hf hC hc hc' hm hd hN h hp l [y] rfl i hρ.le (htail i)

theorem debit_total (hN : 0 ≤ N) (hl : p.legal) (i : Fin z → α) :
    4*(F.compiler β R hℓ).loss (F.array β R hu q i) N +
      (F.compiler β R hℓ).debit N (V.path β p)
        (fun _ : Unit => F.array β R hu q i) + ρ ≤
      4*ρ + 2*Fintype.card (V.Index z c')*ρ + ρ := by
  have h := F.debit_array β R _ hℓ hu q hf hC hc hc' hm hd hN hl hp [] p
    (List.nil_append p) i hρ.le (htail i)
  have hu' : (F.compiler β R hℓ).loss (F.array β R hu q i) N ≤ ρ := by
    have hzero : (0:ℝ) ≤ W := by simpa using hp [] (by simp [Track.legal])
    refine le_trans ?_ (htail i)
    have hj := F.train_loss (q:=q) β R _ (hu i) hℓ hf hC hc hc' hm
      (V.path_stable β ([] : Track z c' k))
      (w:=W) (fun j => by simpa [path,factor] using hzero) hN
    exact hj
  exact add_le_add_left (add_le_add (by gcongr) h) _

#print axioms debit_total
end Family
end ErdosWoods.Comparison.Orders.Tree.Residue
