import OrdersLegalTracks

/-! # Individual integer widths on a common tensor palette -/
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


def array (q : Direction η s I) (i : Fin z → α) : Tree.Source K (Fin b) q :=
  F.seed β R (u i) (hu i) q

theorem array_eq (q : Direction η s I) {i j : Fin z → α} (h : u i = u j) :
    F.array β R hu q i = F.array β R hu q j := by
  unfold array
  congr 1

def initialCost (C c ℓ : ℝ) :=
  Fintype.card s.Leaf*(log b + headroom β C c) +
    gates s * (2*log b + scale β R.δ + 3*ℓ) - start v + log (ModO.repConstant β + 1)

theorem startup_array (q : Direction η s I)
    (hf : F.Good B C ε) (hC : 0 ≤ C) (hc : Converts β c)
    (hc' : 0 ≤ c) (hm : s.height ≤ m)
    (hw : ∀ i, width (v:=v) (m:=m) (D:=D) (u i) = Instructions.width penalty w i)
    (hr : initialCost (s:=s) (b:=b) β R C c ℓ + Instructions.excess z s k δ ≤ r) :
    Instructions.Startup (c:=c') β (F.compiler β R hℓ) (F.array β R hu q) V penalty w r := by
  intro i l _
  rw [←hw]
  have h := F.train_length (q:=q) β R _ (hu i) hℓ hf hC hc hc' hm (V.path_stable β l)
  unfold width array
  unfold initialCost at hr
  unfold startup at h
  linarith only [hr,h]

theorem debit_array [IsGalois ℚ K] (q : Direction η s I)
    (hf : F.Good B C ε) (hC : 0 ≤ C) (hc : Converts β c)
    (hc' : 0 ≤ c) (hm : s.height ≤ m) (hd : 0 ≤ δ) (hN : 0 ≤ N)
    (hp : p.legal)
    (hw : ∀ l : Palette.Track z c' k, l.legal →
      (l.length:ℝ)*(V.clock.level (Fin.last k) + mesh.high + k*δ) ≤ w)
    (l l' : Palette.Track z c' k) (hl : l ++ l' = p) (i : Fin z → α)
    (he : 0 ≤ ρ)
    (htail : tailCost (m:=m) (s:=s) (b:=b) β R (u i) C c ℓ w N ≤ ρ) :
    (F.compiler β R hℓ).debit N (V.path β l')
      (fun _ : Unit => Tree.Source.run (V.path β l) (F.array β R hu q i)) ≤
      2*Fintype.card (V.Index z c')*ρ := by
  subst p
  have h := F.train_debit β R (u i) (hu i) V hℓ (fun _ : Unit => l) l' q
    hf hC hc hc' hm hd (fun _ => hw _ hp) hN
  simp only [Fintype.card_unit,Nat.cast_one,one_mul] at h
  refine h.trans ((mul_le_mul_of_nonneg_left htail (by positivity)).trans ?_)
  have hx := V.path_count β hp
  rw [path_append,List.length_append] at hx
  gcongr
  exact (Nat.le_add_left _ _).trans (hx.1.trans hx.2)

#print axioms startup_array
#print axioms debit_array
end Family
end ErdosWoods.Comparison.Orders.Tree.Residue
